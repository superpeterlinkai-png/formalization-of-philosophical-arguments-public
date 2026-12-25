/-!
Aristotle. Local interpretations of predicates, scientific explanation,
causal roles and ends. The names of syllogistic moods are later conventions.
All relations on terms in the first section run from predicate to subject.
-/

namespace Roundtrip.Aristotle

/-- P is said of its subject. I is present in its subject. -/
def Primary {X : Type} (P I : X → X → Prop) (x : X) : Prop :=
  (¬ ∃ y, P x y) ∧ (¬ ∃ y, I x y)

/-- Categories 2 gives these examples. The two subjects of knowledge
    are grammar and the soul. We record just the relations at issue. -/
inductive Item where
  | man
  | individual
  | skill
  | soul
  | knowledge
  | grammar

def predicated : Item → Item → Prop
  | .man, y => y = .individual
  | .knowledge, y => y = .grammar
  | _, _ => False

def inheres : Item → Item → Prop
  | .skill, y => y = .soul
  | .knowledge, y => y = .soul
  | _, _ => False

theorem fourPositions :
    (predicated Item.man Item.individual ∧ ¬ ∃ y, inheres Item.man y) ∧
    (inheres Item.skill Item.soul ∧ ¬ ∃ y, predicated Item.skill y) ∧
    (predicated Item.knowledge Item.grammar ∧ inheres Item.knowledge Item.soul) ∧
    Primary predicated inheres Item.individual :=
  ⟨⟨rfl, fun ⟨_,h⟩ => h⟩, ⟨rfl, fun ⟨_,h⟩ => h⟩, ⟨rfl,rfl⟩,
    ⟨fun ⟨_,h⟩ => h, fun ⟨_,h⟩ => h⟩⟩

/-- At 2a27–34 the name may apply in a particular case, as when a body
    is called white. The definition of the colour does not apply to it. -/
theorem definitionBarrier {X : Type} (P I D name : X → X → Prop)
    (said : ∀ a x, P a x → D a x) (inhering : ∀ a x, I a x → ¬ D a x)
    (a x : X) (h : I a x) (called : name a x) :
    name a x ∧ ¬ D a x ∧ ¬ P a x ∧ ¬ Primary P I a :=
  ⟨called, inhering a x h, fun p => inhering a x h (said a x p), fun q => q.2 ⟨x,h⟩⟩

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

/-- 27a18–20 keeps substance and animal fixed, varying the last
    term between man and number. The second animal is a model choice. -/
inductive Instance where
  | human
  | otherAnimal
  | number

theorem middleTooWide :
    ∃ S M P Q : Instance → Prop, (∃ x, S x) ∧ (∃ x, Q x) ∧ Miss P S ∧
    Each S M ∧ Each P M ∧ Each Q M ∧ Each S P ∧ Apart Q P := by
  refine ⟨fun x => x = .human, fun _ => True, fun x => x ≠ .number,
    fun x => x = .number, ⟨.human,rfl⟩, ⟨.number,rfl⟩,
    ⟨.otherAnimal, (by intro h; cases h), (by intro h; cases h)⟩,
    fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial, ?_, ?_⟩
  · rintro _ rfl h
    cases h
  · rintro _ rfl h
    exact h rfl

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
    A candidate may leave the pair without an assigned priority. -/
abbrev Reason := SkyTerm → SkyTerm → Prop

def Fits {X : Type} (s : Scene X) (r : Reason) : Prop :=
  (∀ m a, r m a → Each (s.holds m) (s.holds a)) ∧
  (∀ m a, r m a → ¬ r a m)

def Why {X : Type} (s : Scene X) (r : Reason) (m a : SkyTerm) : Prop :=
  Via s m a ∧ r m a

/-- For one and the same interpretation of all three predicates, even the
    requirements in Fits permit either direction and a suspension of judgment. -/
theorem oppositeReadings {X : Type} {s : Scene X} (h : Converts s)
    (obs : Each s.planet (s.holds SkyTerm.steady)) :
    ∃ r t u : Reason, Fits s r ∧ Fits s t ∧ Fits s u ∧
      Why s r SkyTerm.near SkyTerm.steady ∧ ¬ Why s r SkyTerm.steady SkyTerm.near ∧
      Why s t SkyTerm.steady SkyTerm.near ∧ ¬ Why s t SkyTerm.near SkyTerm.steady ∧
      (∀ m a, ¬ u m a) := by
  let r : Reason := fun x y => x = SkyTerm.near ∧ y = SkyTerm.steady
  let t : Reason := fun x y => x = SkyTerm.steady ∧ y = SkyTerm.near
  have rn : r SkyTerm.near SkyTerm.steady := ⟨rfl,rfl⟩
  have ts : t SkyTerm.steady SkyTerm.near := ⟨rfl,rfl⟩
  have fr : Fits s r := by
    refine ⟨?_,?_⟩
    · rintro _ _ ⟨rfl,rfl⟩ x
      exact (h x).mpr
    · rintro _ _ ⟨rfl,rfl⟩ ⟨bad,_⟩
      cases bad
  have ft : Fits s t := by
    refine ⟨?_,?_⟩
    · rintro _ _ ⟨rfl,rfl⟩ x
      exact (h x).mp
    · rintro _ _ ⟨rfl,rfl⟩ ⟨bad,_⟩
      cases bad
  let u : Reason := fun _ _ => False
  have fu : Fits s u := ⟨fun _ _ h => h.elim, fun _ _ h => h.elim⟩
  exact ⟨r,t,u,fr,ft,fu,⟨⟨(exchange h).1 obs, fr.1 _ _ rn⟩,rn⟩,
    fun w => fr.2 _ _ rn w.2, ⟨⟨obs,ft.1 _ _ ts⟩,ts⟩,
    fun w => ft.2 _ _ ts w.2, fun _ _ h => h⟩

/-- Holding fixed Aristotle's priority claim makes the two middle terms
    yield different explanatory assessments despite both valid inferences. -/
theorem priorityTest {X : Type} {s : Scene X} (h : Converts s)
    (obs : Each s.planet (s.holds SkyTerm.steady)) {r : Reason}
    (fit : Fits s r) (priority : r SkyTerm.near SkyTerm.steady) :
    Via s SkyTerm.steady SkyTerm.near ∧ Why s r SkyTerm.near SkyTerm.steady ∧ ¬ Why s r SkyTerm.steady SkyTerm.near :=
  ⟨⟨obs,fun x => (h x).mp⟩, ⟨⟨(exchange h).1 obs,fit.1 _ _ priority⟩,priority⟩,
    fun w => fit.2 _ _ priority w.2⟩

/-- No fixed relation on the two predicate extensions alone can realize
    an asymmetric explanatory priority between coextensive terms. -/
theorem noExtensionalReason {X : Type} {s : Scene X} (h : Converts s)
    {r : Reason} (fit : Fits s r) (priority : r SkyTerm.near SkyTerm.steady) :
    ¬ ∃ d : (X → Prop) → (X → Prop) → Prop,
      ∀ m a, r m a ↔ d (s.holds m) (s.holds a) := by
  have eq : s.holds SkyTerm.steady = s.holds SkyTerm.near := funext fun x => propext (h x)
  rintro ⟨d,read⟩
  have swap : r SkyTerm.near SkyTerm.steady ↔ r SkyTerm.steady SkyTerm.near := by
    rw [read SkyTerm.near SkyTerm.steady, read SkyTerm.steady SkyTerm.near, eq]
  exact fit.2 _ _ priority (swap.mp priority)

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

inductive Example where
  | exertion
  | fitness

theorem crossedCauses :
    ∃ C : Role → Example → Example → Prop, OneSense C ∧
    C Role.source Example.exertion Example.fitness ∧ C Role.goal Example.fitness Example.exertion := by
  let C : Role → Example → Example → Prop := fun k x y =>
    match k with
    | Role.source => x = .exertion ∧ y = .fitness
    | Role.goal => x = .fitness ∧ y = .exertion
    | _ => False
  refine ⟨C, ?_, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩⟩
  intro k x y h g
  cases k <;> simp [C] at h g
  · cases h.1.symm.trans g.2
  · cases g.2.symm.trans h.1

theorem eraseRoles :
    ∃ C : Role → Example → Example → Prop, OneSense C ∧
    C Role.source Example.exertion Example.fitness ∧ C Role.goal Example.fitness Example.exertion ∧
    ¬ ∃ e : Example → Example → Prop, (∀ k x y, C k x y → e x y) ∧
      (∀ x, ¬ e x x) ∧ (∀ x y z, e x y → e y z → e x z) := by
  obtain ⟨C,h,f,g⟩ := crossedCauses
  refine ⟨C,h,f,g,?_⟩
  rintro ⟨e,embed,ir,tr⟩
  exact priorityInOneOrder e .exertion .fitness ir tr (embed _ _ _ f) (embed _ _ _ g)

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

/- Posterior Analytics I.4–6. P stands for having an angle sum of
   two right angles. The geometrical claims enter as premises. -/

/-- Only a comparison of adjacent levels in a specified classification.
    This test leaves essential predication and necessity open. -/
def LimitAt {X : Type} (S G P : X → Prop) : Prop :=
  Each S P ∧ Each S G ∧ ¬ Each G P

theorem removeQualifications {X : Type} {B I T F P : X → Prop}
    (bronze : Each B I) (isosceles : Each I T) (figure : Each T F)
    (angleSum : Each T P) (square : Miss F P) :
    Each B P ∧ ¬ LimitAt B I P ∧ ¬ LimitAt I T P ∧ LimitAt T F P := by
  have iso := barbara angleSum isosceles
  obtain ⟨q,f,n⟩ := square
  exact ⟨barbara iso bronze, fun b => b.2.2 iso, fun i => i.2.2 angleSum,
    angleSum, figure, fun allF => n (allF q f)⟩

/-- K indexes species and J a specified stock of candidate middle terms.
    Different species may use different terms. -/
def BySpecies {X K J : Type} (S : K → X → Prop) (M : J → X → Prop)
    (P : X → Prop) : Prop :=
  ∀ k, ∃ j, Each (S k) (M j) ∧ Each (M j) P

theorem eachBySpecies {X K J : Type} {S : K → X → Prop} {M : J → X → Prop}
    {T P : X → Prop} (cover : ∀ x, T x → ∃ k, S k x) (proofs : BySpecies S M P) :
    Each T P := by
  intro x tx
  obtain ⟨k,sx⟩ := cover x tx
  obtain ⟨_,minor,major⟩ := proofs k
  exact barbara major minor x sx

/-- The same middle has to serve all the species to lift these premises.
    This equivalence tests the scope of the minor premise alone. -/
theorem oneMiddleBySpecies {X K J : Type} {S : K → X → Prop} {M : J → X → Prop}
    {T P : X → Prop} (cover : ∀ x, T x → ∃ k, S k x) (within : ∀ k, Each (S k) T) :
    (∃ j, Each T (M j) ∧ Each (M j) P) ↔
    (∃ j, (∀ k, Each (S k) (M j)) ∧ Each (M j) P) := by
  constructor
  · rintro ⟨j,a,b⟩
    exact ⟨j, fun k => barbara a (within k), b⟩
  · rintro ⟨j,a,b⟩
    refine ⟨j,?_,b⟩
    intro x tx
    obtain ⟨k,sx⟩ := cover x tx
    exact a k x sx

inductive Species where
  | equilateral
  | scalene
  | isosceles

/-- Each proposed middle covers two of the three species, omitting the
    one that indexes it. The second coordinate also allows non-triangles. -/
theorem separateMiddles :
    ∃ (S M : Species → Species × Bool → Prop) (T P : Species × Bool → Prop),
      (∀ k, ∃ x, S k x) ∧ (∀ x, T x ↔ ∃ k, S k x) ∧
      BySpecies S M P ∧ Each T P ∧ (∃ x, ¬ P x) ∧
      ¬ ∃ j, Each T (M j) ∧ Each (M j) P := by
  let T : Species × Bool → Prop := fun x => x.2 = true
  let P : Species × Bool → Prop := fun x => x.2 = true
  let S : Species → Species × Bool → Prop := fun k x => x.1 = k ∧ T x
  let M : Species → Species × Bool → Prop := fun k x => x.1 ≠ k ∧ T x
  have covers : ∀ x, T x → ∃ k, S k x := fun x t => ⟨x.1,rfl,t⟩
  have inside : ∀ k, Each (S k) T := fun _ _ h => h.2
  have different : ∀ k : Species, ∃ j, k ≠ j := by
    intro k
    cases k with
    | equilateral => exact ⟨.scalene, by intro h; cases h⟩
    | scalene => exact ⟨.isosceles, by intro h; cases h⟩
    | isosceles => exact ⟨.equilateral, by intro h; cases h⟩
  have byKind : BySpecies S M P := by
    intro k
    obtain ⟨j,ne⟩ := different k
    exact ⟨j, fun _ h => ⟨fun eq => ne (h.1.symm.trans eq),h.2⟩, fun _ h => h.2⟩
  refine ⟨S,M,T,P,fun k => ⟨(k,true),rfl,rfl⟩,
    fun x => ⟨covers x,fun ⟨k,h⟩ => inside k x h⟩,byKind,eachBySpecies covers byKind,
    ⟨(.scalene,false),Bool.false_ne_true⟩,?_⟩
  intro common
  obtain ⟨j,allKinds,_⟩ := (oneMiddleBySpecies covers inside).mp common
  exact (allKinds j (j,true) ⟨rfl,rfl⟩).1 rfl

/-- II.17, 99a16–29. The closure premise says that the species taken
    together exhaust the bearers of P. This recovers the range of the
    proposed middle, leaving its status as a definition to be justified. -/
theorem commensurateMiddle {X K J : Type} {S : K → X → Prop} {M : J → X → Prop}
    {T P : X → Prop} (cover : ∀ x, T x → ∃ k, S k x) (within : ∀ k, Each (S k) T)
    (proper : ∀ k, Miss T (S k)) (closure : Each P T)
    (shared : ∃ j, (∀ k, Each (S k) (M j)) ∧ Each (M j) P) :
    ∃ j, (∀ x, T x ↔ M j x) ∧ (∀ x, M j x ↔ P x) ∧
      (∀ k, Miss (M j) (S k) ∧ Miss P (S k)) := by
  obtain ⟨j,minor,major⟩ := (oneMiddleBySpecies cover within).mpr shared
  have allP := barbara major minor
  refine ⟨j,fun x => ⟨minor x,barbara closure major x⟩,
    fun x => ⟨major x,barbara minor closure x⟩,?_⟩
  intro k
  obtain ⟨x,t,n⟩ := proper k
  exact ⟨⟨x,minor x t,n⟩,⟨x,allP x t,n⟩⟩

/- I.6 and I.13. W indexes admitted circumstances. A fixed term may
   have different extensions in different circumstances. -/
def StableVia {X W : Type} (s : W → Scene X) (m a : SkyTerm) : Prop :=
  ∀ w, Via (s w) m a

theorem stableConclusion {X W : Type} {s : W → Scene X} {m a : SkyTerm}
    (h : StableVia s m a) : ∀ w, Each (s w).planet ((s w).holds a) :=
  fun w => syllogism (h w)

/-- A two-circumstance test of I.6 using the vocabulary of I.13.
    The subject and the conclusion stay fixed. The minor can fail
    even while the middle remains instantiated and the major holds. -/
theorem contingentMiddle :
    ∃ s : Bool → Scene Bool,
      (∀ w, ∃ x, (s w).planet x) ∧ (∀ w, ∃ x, (s w).holds SkyTerm.steady x) ∧
      (∀ w, Each ((s w).holds SkyTerm.steady) ((s w).holds SkyTerm.near)) ∧
      (∀ w, Each (s w).planet ((s w).holds SkyTerm.near)) ∧
      Via (s true) SkyTerm.steady SkyTerm.near ∧ ¬ StableVia s SkyTerm.steady SkyTerm.near := by
  let s : Bool → Scene Bool := fun w => ⟨fun x => x = true,
    fun term x => match term with
      | SkyTerm.near => True
      | SkyTerm.steady => x = w⟩
  have major : ∀ w, Each ((s w).holds SkyTerm.steady) ((s w).holds SkyTerm.near) :=
    fun _ _ _ => trivial
  have actual : Via (s true) SkyTerm.steady SkyTerm.near := ⟨fun _ h => h,major true⟩
  refine ⟨s,fun _ => ⟨true,rfl⟩,fun w => ⟨w,rfl⟩,major,?_,actual,?_⟩
  · intro w
    cases w
    · exact fun _ _ => trivial
    · exact syllogism actual
  · intro stable
    exact Bool.false_ne_true ((stable false).1 true rfl).symm

/-- Even after strengthening the planetary example to stable premises,
    the priority of proximity is a distinct input to the explanation. -/
theorem stablePriority {X W : Type} {s : W → Scene X} (actual : W)
    (conversion : ∀ w, Converts (s w))
    (obs : ∀ w, Each (s w).planet ((s w).holds SkyTerm.steady))
    {r : Reason} (fit : Fits (s actual) r) (priority : r SkyTerm.near SkyTerm.steady) :
    StableVia s SkyTerm.steady SkyTerm.near ∧ StableVia s SkyTerm.near SkyTerm.steady ∧
    (∀ w, Each (s w).planet ((s w).holds SkyTerm.near)) ∧
    Why (s actual) r SkyTerm.near SkyTerm.steady ∧
    ¬ Why (s actual) r SkyTerm.steady SkyTerm.near := by
  have fact : StableVia s SkyTerm.steady SkyTerm.near :=
    fun w => ⟨obs w, fun x => (conversion w x).mp⟩
  have near := stableConclusion fact
  exact ⟨fact,fun w => ⟨near w,fun x => (conversion w x).mpr⟩,near,
    (priorityTest (conversion actual) (obs actual) fit priority).2⟩

end Roundtrip.Aristotle
