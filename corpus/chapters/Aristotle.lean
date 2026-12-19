/-!
Aristotle. Local interpretations of predicates, scientific explanation,
causal roles and ends. The names of syllogistic moods are later conventions.
All relations on terms in the first section run from predicate to subject.
-/

namespace Roundtrip.Aristotle

/-- P is said of its subject. I is present in its subject. -/
def Primary {X : Type} (P I : X → X → Prop) (x : X) : Prop :=
  (¬ ∃ y, P x y) ∧ (¬ ∃ y, I x y)

/-- The two distinctions need not coincide. A thing can be said of one
subject and be in another. No pair needs to bear both relations. -/
theorem fourPositions :
    ∃ P I : (Bool × Bool) → (Bool × Bool) → Prop,
      (∀ x y, P x y → ¬ I x y) ∧
      ∀ a b : Bool, ∃ x, ((∃ y, P x y) ↔ a = true) ∧ ((∃ y, I x y) ↔ b = true) := by
  refine ⟨fun x y => x.1 = true ∧ y = (false,false),
    fun x y => x.2 = true ∧ y = (true,false), ?_, ?_⟩
  · rintro _ _ ⟨_,rfl⟩ ⟨_,bad⟩
    cases bad
  · intro a b
    exact ⟨(a,b), ⟨fun ⟨_,h,_⟩ => h, fun h => ⟨_, h, rfl⟩⟩,
      ⟨fun ⟨_,h,_⟩ => h, fun h => ⟨_, h, rfl⟩⟩⟩

theorem definitionBarrier {X : Type} (P I D : X → X → Prop)
    (said : ∀ a x, P a x → D a x) (inhering : ∀ a x, I a x → ¬ D a x)
    (a x : X) (h : I a x) : ¬ P a x ∧ ¬ Primary P I a :=
  ⟨fun p => inhering a x h (said a x p), fun q => q.2 ⟨x,h⟩⟩

/-- E records the items actually present in the domain under consideration. -/
theorem dependence {X : Type} (P I : X → X → Prop) (E : X → Prop)
    (ground : ∀ a, E a → ¬ Primary P I a →
      ∃ x, E x ∧ Primary P I x ∧ (P a x ∨ I a x))
    (missing : ¬ ∃ x, E x ∧ Primary P I x) : ¬ ∃ x, E x := by
  rintro ⟨a,ha⟩
  obtain ⟨x,hx,px,_⟩ := ground a ha (fun p => missing ⟨a,ha,p⟩)
  exact missing ⟨x,hx,px⟩

theorem genusAndSubject {X : Type} (P I : X → X → Prop)
    (chain : ∀ a b c, P a b → P b c → P a c)
    (g s x : X) (gs : P g s) (sx : P s x) (base : Primary P I x) :
    P g x ∧ g ≠ x ∧ s ≠ x := by
  have gx := chain g s x gs sx
  exact ⟨gx, fun e => base.1 ⟨x,e ▸ gx⟩, fun e => base.1 ⟨x,e ▸ sx⟩⟩

/-- A test of the peculiarity condition in Metaphysics Ζ.13.
This use of substance-of is kept separate from secondary substance. -/
theorem commonAndPeculiar {X : Type} (B S : X → X → Prop)
    (peculiar : ∀ u x, S u x → ∀ y, B u y → y = x)
    (u a b : X) (ua : B u a) (ub : B u b) (ab : a ≠ b) : ¬ ∃ x, S u x := by
  rintro ⟨x,hx⟩
  exact ab ((peculiar u x hx a ua).trans (peculiar u x hx b ub).symm)

/- Assertoric predication. Each and Apart do not entail a witness. -/
def Each {X : Type} (S P : X → Prop) : Prop := ∀ x, S x → P x
def Apart {X : Type} (S P : X → Prop) : Prop := ∀ x, S x → ¬ P x
def Meet {X : Type} (S P : X → Prop) : Prop := ∃ x, S x ∧ P x
def Miss {X : Type} (S P : X → Prop) : Prop := ∃ x, S x ∧ ¬ P x

theorem convertE {X : Type} {S P : X → Prop} (h : Apart S P) : Apart P S :=
  fun x p s => h x s p

theorem convertI {X : Type} {S P : X → Prop} (h : Meet S P) : Meet P S := by
  obtain ⟨x,s,p⟩ := h
  exact ⟨x,p,s⟩

theorem convertA {X : Type} {S P : X → Prop} (h : Each S P) (w : ∃ x, S x) :
    Meet P S := by
  obtain ⟨x,s⟩ := w
  exact convertI ⟨x,s,h x s⟩

theorem noOConversion :
    ∃ S P : Bool → Prop, (∃ x, P x) ∧ Miss S P ∧ ¬ Miss P S := by
  refine ⟨fun _ => True, fun x => x = true, ⟨true,rfl⟩,
    ⟨false,trivial,Bool.false_ne_true⟩, ?_⟩
  rintro ⟨_,_,hn⟩
  exact hn trivial

theorem barbara {X : Type} {S M P : X → Prop} (major : Each M P) (minor : Each S M) :
    Each S P := fun x s => major x (minor x s)

theorem celarent {X : Type} {S M P : X → Prop} (major : Apart M P) (minor : Each S M) :
    Apart S P := fun x s => major x (minor x s)

theorem darii {X : Type} {S M P : X → Prop} (major : Each M P) (minor : Meet S M) :
    Meet S P := by
  obtain ⟨x,s,m⟩ := minor
  exact ⟨x,s,major x m⟩

theorem ferio {X : Type} {S M P : X → Prop} (major : Apart M P) (minor : Meet S M) :
    Miss S P := by
  obtain ⟨x,s,m⟩ := minor
  exact ⟨x,s,major x m⟩

theorem cesare {X : Type} {S M P : X → Prop} (major : Apart P M) (minor : Each S M) :
    Apart S P := celarent (convertE major) minor

theorem camestres {X : Type} {S M P : X → Prop} (major : Each P M) (minor : Apart S M) :
    Apart S P := convertE (celarent (convertE minor) major)

theorem festino {X : Type} {S M P : X → Prop} (major : Apart P M) (minor : Meet S M) :
    Miss S P := ferio (convertE major) minor

/-- Reductio to the first figure, reading the particular as existential. -/
theorem baroco {X : Type} {S M P : X → Prop} (major : Each P M) (minor : Miss S M) :
    Miss S P := by
  apply Classical.byContradiction
  intro denied
  have allP : Each S P := by
    intro x sx
    exact Classical.byContradiction (fun np => denied ⟨x,sx,np⟩)
  obtain ⟨x,s,nm⟩ := minor
  exact nm (barbara major allP x s)

theorem middleTooWide :
    ∃ S M P Q : Bool → Prop, (∃ x, S x) ∧ (∃ x, Q x) ∧
    Each S M ∧ Each P M ∧ Each Q M ∧ Each S P ∧ Apart S Q := by
  refine ⟨fun b => b = true, fun _ => True, fun b => b = true, fun b => b = false,
    ⟨true,rfl⟩, ⟨false,rfl⟩, fun _ _ => trivial, fun _ _ => trivial,
    fun _ _ => trivial, fun _ h => h, ?_⟩
  rintro _ rfl
  exact Ne.symm Bool.false_ne_true

theorem darapti {X : Type} {S M P : X → Prop} (major : Each M P) (minor : Each M S)
    (w : ∃ x, M x) : Meet S P := darii major (convertA minor w)

theorem felapton {X : Type} {S M P : X → Prop} (major : Apart M P) (minor : Each M S)
    (w : ∃ x, M x) : Miss S P := ferio major (convertA minor w)

theorem emptyMiddle :
    ∃ S M P : Bool → Prop, (∃ x, S x) ∧ (∃ x, P x) ∧
      Each M S ∧ Each M P ∧ ¬ Meet S P ∧ ¬ ∃ x, M x := by
  refine ⟨fun b => b = false, fun _ => False, fun b => b = true,
    ⟨false,rfl⟩, ⟨true,rfl⟩, fun _ h => h.elim, fun _ h => h.elim, ?_, ?_⟩
  · rintro ⟨_,rfl,bad⟩
    cases bad
  · rintro ⟨_,bad⟩
    exact bad

theorem disamis {X : Type} {S M P : X → Prop} (major : Meet M P) (minor : Each M S) :
    Meet S P := convertI (darii minor (convertI major))

theorem datisi {X : Type} {S M P : X → Prop} (major : Each M P) (minor : Meet M S) :
    Meet S P := darii major (convertI minor)

theorem bocardo {X : Type} {S M P : X → Prop} (major : Miss M P) (minor : Each M S) :
    Miss S P := by
  obtain ⟨x,m,np⟩ := major
  exact ⟨x,minor x m,np⟩

theorem ferison {X : Type} {S M P : X → Prop} (major : Apart M P) (minor : Meet M S) :
    Miss S P := ferio major (convertI minor)

inductive SkyTerm where
  | near
  | steady
  deriving DecidableEq

structure Scene (X : Type) where
  planet : X → Prop
  holds : SkyTerm → X → Prop

def Converts {X : Type} (s : Scene X) : Prop :=
  ∀ x, s.holds SkyTerm.steady x ↔ s.holds SkyTerm.near x

/-- The two premises of the first-figure inference with middle m and major a. -/
def Via {X : Type} (s : Scene X) (m a : SkyTerm) : Prop :=
  Each s.planet (s.holds m) ∧ Each (s.holds m) (s.holds a)

theorem syllogism {X : Type} {s : Scene X} {m a : SkyTerm} (h : Via s m a) :
    Each s.planet (s.holds a) :=
  barbara h.2 h.1

/-- Each inference starts with its own minor premise. -/
theorem exchange {X : Type} {s : Scene X} (h : Converts s) :
    (Each s.planet (s.holds SkyTerm.steady) → Each s.planet (s.holds SkyTerm.near)) ∧
    (Each s.planet (s.holds SkyTerm.near) → Each s.planet (s.holds SkyTerm.steady)) :=
  ⟨fun p => syllogism (s := s) (m := SkyTerm.steady) ⟨p,fun x => (h x).mp⟩,
   fun p => syllogism (s := s) (m := SkyTerm.near) ⟨p,fun x => (h x).mpr⟩⟩

/-- Only the first universal major is granted. The planet class is inhabited. -/
theorem oneWayOnly :
    ∃ s : Scene Bool, (∃ x, s.planet x) ∧ Via s SkyTerm.steady SkyTerm.near ∧
      Each s.planet (s.holds SkyTerm.near) ∧ ¬ Via s SkyTerm.near SkyTerm.steady := by
  let s : Scene Bool := ⟨fun x => x = true,
    fun term x => match term with
      | SkyTerm.near => True
      | SkyTerm.steady => x = true⟩
  have v : Via s SkyTerm.steady SkyTerm.near := ⟨fun _ hx => hx, fun _ _ => trivial⟩
  refine ⟨s, ⟨true,rfl⟩, v, syllogism v, ?_⟩
  intro rev
  exact Bool.false_ne_true (rev.2 false trivial)

/-- A local test for an explanatory candidate, restricted to this pair of terms.
    These conditions do not define scientific explanation in general. -/
abbrev Reason := SkyTerm → SkyTerm → Prop

def Fits {X : Type} (s : Scene X) (r : Reason) : Prop :=
  (∀ m a, r m a → Each (s.holds m) (s.holds a)) ∧
  (∀ m a, r m a → ¬ r a m) ∧
  (r SkyTerm.near SkyTerm.steady ∨ r SkyTerm.steady SkyTerm.near)

def Why {X : Type} (s : Scene X) (r : Reason) (m a : SkyTerm) : Prop :=
  Via s m a ∧ r m a

/-- For one and the same interpretation of all three predicates, even the
    requirements in Fits leave two incompatible choices of direction. -/
theorem oppositeReadings {X : Type} {s : Scene X} (h : Converts s)
    (obs : Each s.planet (s.holds SkyTerm.steady)) :
    ∃ r t : Reason, Fits s r ∧ Fits s t ∧
      Why s r SkyTerm.near SkyTerm.steady ∧ ¬ Why s r SkyTerm.steady SkyTerm.near ∧
      Why s t SkyTerm.steady SkyTerm.near ∧ ¬ Why s t SkyTerm.near SkyTerm.steady := by
  let r : Reason := fun x y => x = SkyTerm.near ∧ y = SkyTerm.steady
  let t : Reason := fun x y => x = SkyTerm.steady ∧ y = SkyTerm.near
  have rn : r SkyTerm.near SkyTerm.steady := ⟨rfl,rfl⟩
  have ts : t SkyTerm.steady SkyTerm.near := ⟨rfl,rfl⟩
  have fr : Fits s r := by
    refine ⟨?_,?_,Or.inl rn⟩
    · rintro _ _ ⟨rfl,rfl⟩ x
      exact (h x).mpr
    · rintro _ _ ⟨rfl,rfl⟩ ⟨bad,_⟩
      cases bad
  have ft : Fits s t := by
    refine ⟨?_,?_,Or.inr ts⟩
    · rintro _ _ ⟨rfl,rfl⟩ x
      exact (h x).mp
    · rintro _ _ ⟨rfl,rfl⟩ ⟨bad,_⟩
      cases bad
  exact ⟨r,t,fr,ft,⟨⟨(exchange h).1 obs, fr.1 _ _ rn⟩,rn⟩,
    fun w => fr.2.1 _ _ rn w.2, ⟨⟨obs,ft.1 _ _ ts⟩,ts⟩,
    fun w => ft.2.1 _ _ ts w.2⟩

/-- Holding fixed Aristotle's priority claim makes the two middle terms
    yield different explanatory assessments despite both valid inferences. -/
theorem priorityTest {X : Type} {s : Scene X} (h : Converts s)
    (obs : Each s.planet (s.holds SkyTerm.steady)) {r : Reason}
    (fit : Fits s r) (priority : r SkyTerm.near SkyTerm.steady) :
    Via s SkyTerm.steady SkyTerm.near ∧ Why s r SkyTerm.near SkyTerm.steady ∧ ¬ Why s r SkyTerm.steady SkyTerm.near :=
  ⟨⟨obs,fun x => (h x).mp⟩, ⟨⟨(exchange h).1 obs,fit.1 _ _ priority⟩,priority⟩,
    fun w => fit.2.1 _ _ priority w.2⟩

/-- No fixed relation on the two predicate extensions alone can realize
    an asymmetric explanatory priority between coextensive terms. -/
theorem noExtensionalReason {X : Type} {s : Scene X} (h : Converts s)
    {r : Reason} (fit : Fits s r) :
    ¬ ∃ d : (X → Prop) → (X → Prop) → Prop,
      ∀ m a, r m a ↔ d (s.holds m) (s.holds a) := by
  have eq : s.holds SkyTerm.steady = s.holds SkyTerm.near := funext fun x => propext (h x)
  rintro ⟨d,read⟩
  have swap : r SkyTerm.near SkyTerm.steady ↔ r SkyTerm.steady SkyTerm.near := by
    rw [read SkyTerm.near SkyTerm.steady, read SkyTerm.steady SkyTerm.near, eq]
  rcases fit.2.2 with yes | yes
  · exact fit.2.1 _ _ yes (swap.mp yes)
  · exact fit.2.1 _ _ yes (swap.mpr yes)

/-- Mutual derivability fails to give explanatory priority in both
directions. The two orders of acquaintance must be kept distinct. -/
theorem priorityInOneOrder {X : Type} (earlier : X → X → Prop) (x y : X)
    (strict : ∀ a, ¬ earlier a a)
    (compose : ∀ a b c, earlier a b → earlier b c → earlier a c)
    (forward : earlier x y) : ¬ earlier y x :=
  fun back => strict x (compose x y x forward back)

/-- Physics II.3. Consider only motion and end in the exercise example.
The four tags are distinct answers to a request for a cause. -/
inductive Role where
  | matter
  | form
  | source
  | goal

def OneSense {X : Type} (C : Role → X → X → Prop) : Prop :=
  ∀ k x y, C k x y → ¬ C k y x

theorem crossedCauses :
    ∃ C : Role → Bool → Bool → Prop, OneSense C ∧
    C Role.source false true ∧ C Role.goal true false := by
  let C : Role → Bool → Bool → Prop := fun k x y =>
    match k with
    | Role.source => x = false ∧ y = true
    | Role.goal => x = true ∧ y = false
    | _ => False
  refine ⟨C, ?_, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩⟩
  intro k x y h g
  cases k <;> simp [C] at h g
  · exact Bool.false_ne_true (h.1.symm.trans g.2)
  · exact Bool.false_ne_true (g.2.symm.trans h.1)

theorem eraseRoles :
    ∃ C : Role → Bool → Bool → Prop, OneSense C ∧
    ¬ ∃ e : Bool → Bool → Prop, (∀ k x y, C k x y → e x y) ∧
      (∀ x, ¬ e x x) ∧ (∀ x y z, e x y → e y z → e x z) := by
  obtain ⟨C,h,f,g⟩ := crossedCauses
  refine ⟨C,h,?_⟩
  rintro ⟨e,embed,ir,tr⟩
  exact priorityInOneOrder e false true ir tr (embed _ _ _ f) (embed _ _ _ g)

/-- Metaphysics Γ.3. Affirming and denying are recorded independently.
Compatibility under a change of index is distinct from co-assertion. -/
def Qualified {T R : Type} (A D : T → R → Prop) : Prop :=
  ∀ t r, A t r → ¬ D t r

theorem scopeOfOpposition {T R : Type} (A D : T → R → Prop) (q : Qualified A D)
    (t u : T) (r s : R) (yes : A t r) (no : D u s) : ¬ (t = u ∧ r = s) := by
  rintro ⟨rfl,rfl⟩
  exact q _ _ yes no

theorem changeOfIndex :
    ∃ A D : Bool → Bool → Prop, Qualified A D ∧ A false false ∧
      D true false ∧ D false true := by
  refine ⟨fun t r => t = false ∧ r = false,
    fun t r => t = true ∨ r = true, ?_, ⟨rfl,rfl⟩, Or.inl rfl, Or.inr rfl⟩
  rintro _ _ ⟨rfl,rfl⟩ (h | h) <;> cases h

/-- A missed exercise of a retained art refutes the restriction of
capacity to the very times at which the corresponding act occurs. -/
theorem idleBuilder {T : Type} (craft work : T → Prop) (later lost : T → T → Prop)
    (retain : ∀ s t, later s t → craft s → ¬ lost s t → craft t)
    (s t : T) (after : later s t) (trained : craft s) (unlost : ¬ lost s t) (pause : ¬ work t) :
    craft t ∧ ¬ Each craft work := by
  have ht := retain s t after trained unlost
  exact ⟨ht,fun h => pause (h t ht)⟩

/-- A quantifier test for Λ.6. Two phases recur. No single agent is
active at all times, although motion always has an active cause. -/
theorem alternatingMovers :
    ∃ active : Bool → Nat → Prop,
      (∀ t, ∃ x, active x t) ∧ ¬ (∃ x, ∀ t, active x t) := by
  let phase : Nat → Bool := fun t => decide (t % 2 = 0)
  refine ⟨fun x t => x = phase t, fun t => ⟨phase t,rfl⟩, ?_⟩
  rintro ⟨x,h⟩
  exact Bool.false_ne_true ((h 1).symm.trans (h 0))

/-- T ranges over admissible circumstances. An invariant source across
this range is a separate modal premise. Actual times alone would not suffice. -/
theorem uniformSource {X T : Type} (active : X → T → Prop) (potency : X → Prop)
    (constantSource : ∃ x, ∀ t, active x t)
    (interrupt : ∀ x, potency x → ∃ t, ¬ active x t) :
    ∃ x, (∀ t, active x t) ∧ ¬ potency x := by
  obtain ⟨x,h⟩ := constantSource
  refine ⟨x,h,?_⟩
  intro p
  obtain ⟨t,idle⟩ := interrupt x p
  exact idle (h t)

/-- Nicomachean Ethics I.1–2 and I.7. F x y reads "x is pursued for
the sake of y" with y a further end. Terminality alone leaves open
whether x is chosen for itself. -/
def Terminal {X : Type} (F : X → X → Prop) (x : X) : Prop := ∀ y, ¬ F x y
def Reaches {X : Type} (F : X → X → Prop) (x y : X) : Prop := x = y ∨ F x y

theorem distinctEnds :
    ∃ F : (Bool × Bool) → (Bool × Bool) → Prop,
      (∀ x y, F x y → Terminal F y) ∧ (∃ x y, F x y) ∧
      (∀ x, ∃ y, Reaches F x y ∧ Terminal F y) ∧ ¬ ∃ y, ∀ x, Reaches F x y := by
  let F : (Bool × Bool) → (Bool × Bool) → Prop :=
    fun x y => x.1 = false ∧ y = (true,x.2)
  have stop : ∀ b, Terminal F (true,b) := fun _ _ h => Bool.false_ne_true h.1.symm
  refine ⟨F,?_,⟨(false,false),(true,false),rfl,rfl⟩,?_,?_⟩
  · rintro x _ ⟨_,rfl⟩
    exact stop x.2
  · rintro ⟨a,b⟩
    refine ⟨(true,b),?_,stop b⟩
    cases a
    · exact Or.inr ⟨rfl,rfl⟩
    · exact Or.inl rfl
  · rintro ⟨y,h⟩
    have left := (h (true,false)).resolve_right (stop false y)
    have right := (h (true,true)).resolve_right (stop true y)
    exact Bool.false_ne_true (congrArg Prod.snd (left.trans right.symm))

theorem ultimateEnd {X : Type} (F : X → X → Prop) (itself : X → Prop) (g : X)
    (own : itself g) (finality : Terminal F g) (ordered : ∀ x, Reaches F x g) :
    ∀ x, (itself x ∧ Terminal F x) ↔ x = g := by
  intro x
  constructor
  · intro h
    exact (ordered x).resolve_right (h.2 g)
  · rintro rfl
    exact ⟨own,finality⟩

theorem subordinateGood {X : Type} (F : X → X → Prop) (itself : X → Prop)
    (g h : X) (own : itself g) (finality : Terminal F g) (ordered : ∀ x, Reaches F x g)
    (intrinsic : itself h) (different : h ≠ g) : F h g ∧ ¬ Terminal F h :=
  ⟨(ordered h).resolve_left different,
    fun hterm => different ((ultimateEnd F itself g own finality ordered h).mp ⟨intrinsic,hterm⟩)⟩

end Roundtrip.Aristotle
