namespace Read.Frege

/- Begriffsschrift §9. The mark that remains written in an argument
   place is distinguished from the place to be filled. Both open
   occurrences take the same argument. No facts about killings enter. -/
inductive Place (A : Type) where
  | fixed (a : A)
  | gap

def supply {A : Type} (x : A) : Place A → A
  | .fixed a => a
  | .gap => x

def fill {A T : Type} (verb : A → A → T) (form : Place A × Place A) (x : A) :=
  verb (supply x form.1) (supply x form.2)

def subjectGap {A : Type} (c : A) : Place A × Place A := (.gap, .fixed c)
def objectGap {A : Type} (c : A) : Place A × Place A := (.fixed c, .gap)
def bothGaps (A : Type) : Place A × Place A := (.gap, .gap)

theorem cato {A T : Type} (verb : A → A → T) (c : A) :
    (subjectGap c ≠ objectGap c ∧ subjectGap c ≠ bothGaps A ∧ objectGap c ≠ bothGaps A) ∧
    (∀ x, fill verb (subjectGap c) x = verb x c ∧
      fill verb (objectGap c) x = verb c x ∧ fill verb (bothGaps A) x = verb x x) ∧
    (fill verb (subjectGap c) c = verb c c ∧ fill verb (objectGap c) c = verb c c ∧
      fill verb (bothGaps A) c = verb c c) := by
  refine ⟨?_,fun _ => ⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  simp [subjectGap,objectGap,bothGaps]

/- Über Begriff und Gegenstand, pp. 199–200. The two constructors
   record forms of wording. A title is a complete expression. Its
   criterion here records which concept the title was formed from.
   We do not identify a Fregean object with a predicate. -/
inductive Wording (A : Type) where
  | conceptWord (criterion : A → Prop)
  | conceptTitle (criterion : A → Prop)

def thereIs {A : Type} : Wording A → Option Prop
  | .conceptWord p => some (∃ x, p x)
  | .conceptTitle _ => none

def isFulfilled {A : Type} : Wording A → Option Prop
  | .conceptTitle p => some (∃ x, p x)
  | .conceptWord _ => none

def rootOf (n x : Int) := x*x = n
def isSquare (n : Int) := ∃ x : Int, n = x*x

theorem roots :
    (∃ x, rootOf 4 x) ∧
    (∀ n, thereIs (.conceptWord (rootOf n)) = isFulfilled (.conceptTitle (rootOf n)) ∧
      ((∃ x, rootOf n x) ↔ isSquare n)) ∧
    thereIs (.conceptTitle (rootOf 4)) = none := by
  refine ⟨⟨2,rfl⟩,?_,rfl⟩
  intro n
  exact ⟨rfl,fun ⟨x,h⟩ => ⟨x,Eq.symm h⟩,fun ⟨x,h⟩ => ⟨x,Eq.symm h⟩⟩

/- Über Sinn und Bedeutung, pp. 27, 32. Frege appeals to a possible
   difference in assent to the two complete sentences. 'illumination'
   maps each wording to the thought expressed by the sentence. -/
theorem morning {S A T : Type} (denote : S → A) (illumination : S → T)
    (morningName eveningName : S) (same : denote morningName = denote eveningName)
    (accept reject : T → Prop) (consistent : ∀ t, accept t → ¬ reject t)
    (yes : accept (illumination morningName)) (no : reject (illumination eveningName)) :
    (∀ p : A → Prop, p (denote morningName) ↔ p (denote eveningName)) ∧
    illumination morningName ≠ illumination eveningName ∧
    ¬ (∀ x y, denote x = denote y → illumination x = illumination y) := by
  have distinct : illumination morningName ≠ illumination eveningName := by
    intro h
    exact consistent _ (h ▸ yes) no
  exact ⟨fun _ => by rw [same],distinct,fun f => distinct (f _ _ same)⟩

/- pp. 32–33. A fixed thought and the possible ordinary reference
   of a predication. A missing denotation is represented by none.
   When present, the second component records a truth condition. -/
def ordinary {A T : Type} (thought : T) (predicate : A → Prop) (name : Option A) :=
  (thought, name.map predicate)

theorem odysseus {A T : Type} (thought : T) (p : A → Prop) (name : Option A) :
    (ordinary thought p name).1 = (ordinary thought p none).1 ∧
    ((ordinary thought p name).2 = none ↔ name = none) ∧
    ((ordinary thought p name).2 = some True ↔ ∃ x, name = some x ∧ p x) ∧
    ((ordinary thought p name).2 = some False ↔ ∃ x, name = some x ∧ ¬ p x) := by
  cases name <;> simp [ordinary]

/- pp. 36–37. For an indirect report of belief, the thought ordinarily
   expressed by the clause is what the belief is about. -/
def reported {C T : Type} (thought : C → T) (believes : T → Prop) (p : C) :=
  believes (thought p)

theorem copernicus {C T : Type} (thought : C → T) (believes trueOf : T → Prop)
    (orbits motion : C)
    (first : reported thought believes orbits) (second : reported thought believes motion)
    (circlesFalse : ¬ trueOf (thought orbits)) (motionTrue : trueOf (thought motion)) :
    (reported thought believes orbits ↔ reported thought believes motion) ∧
    (¬ ∀ r, reported thought believes r → trueOf (thought r)) ∧
    (¬ ∀ r, reported thought believes r → ¬ trueOf (thought r)) ∧
    (∀ r s, thought r = thought s → (reported thought believes r ↔ reported thought believes s)) := by
  refine ⟨⟨fun _ => second,fun _ => first⟩,fun h => circlesFalse (h orbits first),
    fun h => h motion second motionTrue,?_⟩
  intro r s eq
  unfold reported
  rw [eq]

/- The first question about inclusion in the Afterword, p. 253.
   The argument needs only the passage from P to Q at one point. -/
theorem collision {A : Type} (ext : (A → Prop) → A) :
    ¬ ∀ P Q, ext P = ext Q → ∀ x, P x → Q x := by
  intro agree
  let d := fun x => ∃ Q, ext Q = x ∧ ¬ Q x
  have h : ¬ d (ext d) := by
    rintro ⟨Q, eq, n⟩
    exact n (agree d Q eq.symm (ext d) ⟨Q,eq,n⟩)
  exact h ⟨d,rfl,h⟩

/-- Our displaced diagonal. The exception allowed by the 1903 repair is avoided. -/
theorem displaced {A : Type} (s : A → A) (inj : ∀ a b, s a = s b → a = b)
    (moves : ∀ a, s a ≠ a) (ext : (A → Prop) → A) :
    ¬ ∀ P Q, ext P = ext Q → ∀ x, x ≠ ext P → P x → Q x := by
  intro agree
  let d := fun x => ∃ Q, s (ext Q) = x ∧ ¬ Q x
  have h : ¬ d (s (ext d)) := by
    rintro ⟨Q, eq, n⟩
    have e := inj _ _ eq
    exact n (agree d Q e.symm _ (moves (ext d)) ⟨Q,eq,n⟩)
  exact h ⟨d,rfl,h⟩

/- Grundgesetze II, §§162–164. The objects may be points of a line.
   R a b means that b is at a specified distance and direction from a.
   Only the claim about going out and back needs uniqueness of origin. -/
def converse {A : Type} (R : A → A → Prop) (b a : A) := R a b
def follow {A : Type} (R S : A → A → Prop) (a c : A) := ∃ b, R a b ∧ S b c
def inhabitedRel {A : Type} (R : A → A → Prop) := ∃ a b, R a b

theorem distances {A : Type} (R S : A → A → Prop) :
    (∀ a c, converse (follow R S) c a ↔ follow (converse S) (converse R) c a) ∧
    (inhabitedRel (follow R S) ↔ ∃ b, (∃ a, R a b) ∧ ∃ c, S b c) ∧
    (¬ inhabitedRel R → ¬ inhabitedRel (converse R) ∧
      ¬ inhabitedRel (follow R (converse R))) ∧
    ((∀ a c b, R a b → R c b → a = c) →
     ∀ a c, follow R (converse R) a c ↔ a = c ∧ ∃ b, R a b) := by
  refine ⟨fun _ _ => ⟨?_,?_⟩, ⟨?_,?_⟩, ?_, ?_⟩
  · exact fun ⟨b,r,s⟩ => ⟨b,s,r⟩
  · exact fun ⟨b,s,r⟩ => ⟨b,r,s⟩
  · exact fun ⟨a,c,b,r,s⟩ => ⟨b,⟨a,r⟩,c,s⟩
  · exact fun ⟨b,⟨a,r⟩,c,s⟩ => ⟨a,c,b,r,s⟩
  · intro empty
    exact ⟨fun ⟨b,a,r⟩ => empty ⟨a,b,r⟩,fun ⟨a,_,b,r,_⟩ => empty ⟨a,b,r⟩⟩
  · intro unique a c
    constructor
    · exact fun ⟨b,r,s⟩ => ⟨unique a c b r s,b,r⟩
    · rintro ⟨rfl,b,r⟩
      exact ⟨b,r,r⟩

/- Über die Grundlagen der Geometrie (1903), pp. 322–323.
   Retain the concept used as subject and the mark predicated
   of its instances, then ask whether the generalization holds. -/
structure Generalization (D : Type) where
  subject : D → Prop
  mark : D → Prop

def obtained {D : Type} (c : Generalization D) := ∀ x, c.subject x → c.mark x
def fullRectangle {D : Type} (par right : D → Prop) (x : D) := par x ∧ right x

theorem rectangle {D : Type} (par right : D → Prop) :
    obtained ⟨fullRectangle par right,par⟩ ∧
    obtained ⟨fullRectangle par right,right⟩ ∧ obtained ⟨right,right⟩ ∧
    ((∃ x, right x ∧ ¬ par x) →
      (⟨fullRectangle par right,right⟩ : Generalization D) ≠ ⟨right,right⟩) := by
  refine ⟨fun _ h => h.1,fun _ h => h.2,fun _ h => h,?_⟩
  rintro ⟨x,angled,notPar⟩ eq
  have e : fullRectangle par right = right := congrArg Generalization.subject eq
  have both : fullRectangle par right x := by rw [e]; exact angled
  exact notPar both.1

/- Der Gedanke, pp. 64 and 76. Once tree and indicated time are
   supplied, the content is independent of the date of the verdict. -/
theorem foliage {Tree Day Thought : Type} (leafy : Tree → Day → Thought)
    (trueOf : Thought → Prop) (tree : Tree) (yesterday : Day → Day)
    (today tomorrow later : Day) (sameDate : yesterday tomorrow = today)
    (green : trueOf (leafy tree today)) (bare : ¬ trueOf (leafy tree later)) :
    leafy tree (yesterday tomorrow) = leafy tree today ∧
    trueOf (leafy tree (yesterday tomorrow)) ∧
    leafy tree (yesterday tomorrow) ≠ leafy tree later := by
  have same := congrArg (leafy tree) sameDate
  have thenGreen : trueOf (leafy tree (yesterday tomorrow)) := same.symm ▸ green
  exact ⟨same,thenGreen,fun eq => bare (eq ▸ thenGreen)⟩

/- A new Attempt at a Foundation for Arithmetic, English translation,
   pp. 280–281, F.1–9. Use only the forward directions printed there.
   A reflection is represented by its action on a point. -/
section BasePlane
variable {P L : Type} (mirror : L → P → P)

def onAxis (x : P) (l : L) := mirror l x = x
def atCrossing (x : P) (l m : L) := onAxis mirror x l ∧ onAxis mirror x m ∧ l ≠ m
def viaThree (l m : L) :=
  ∃ (u v w : P) (k : L), mirror l u = v ∧ mirror m v = w ∧
    onAxis mirror u k ∧ onAxis mirror v k ∧ onAxis mirror w k

def twiceReflected (a b c p q r : P) :=
  ∃ i j : L, mirror j (mirror i a) = p ∧ mirror j (mirror i b) = q ∧
    mirror j (mirror i c) = r

def ratioAt (o a b p q r : P) :=
  ∃ (i j l m : L) (c d : P),
    atCrossing mirror a i l ∧ atCrossing mirror c i m ∧
    atCrossing mirror b j l ∧ atCrossing mirror d j m ∧
    viaThree mirror l m ∧ atCrossing mirror o i j ∧
    o ≠ a ∧ o ≠ b ∧ o ≠ c ∧ twiceReflected mirror o c d p q r

/- Consequence of allowing the first two auxiliary points in F.6
   to coincide. With O,A,C,D fixed in F.8, each point B on the
   second line off the first then passes the test for OC:OD.
   This is our conditional examination of F.10, not a proof in the MS. -/
theorem basePlane (twice : ∀ l x, mirror l (mirror l x) = x)
    (join : ∀ x y, ∃ l, onAxis mirror x l ∧ onAxis mirror y l)
    (o a c d : P) (i j m : L) (origin : atCrossing mirror o i j)
    (ai : onAxis mirror a i) (aj : ¬ onAxis mirror a j)
    (ci : atCrossing mirror c i m) (dj : atCrossing mirror d j m) (oc : o ≠ c) :
    (∀ b, onAxis mirror b j → ¬ onAxis mirror b i → ratioAt mirror o a b o c d) ∧
    ((∃ b b', onAxis mirror b j ∧ ¬ onAxis mirror b i ∧
        onAxis mirror b' j ∧ ¬ onAxis mirror b' i ∧ b ≠ b') →
      ¬ ∀ b b', ratioAt mirror o a b o c d → ratioAt mirror o a b' o c d → b = b') := by
  have result (b : P) (bj : onAxis mirror b j) (bi : ¬ onAxis mirror b i) :
      ratioAt mirror o a b o c d := by
    obtain ⟨l,al,bl⟩ := join a b
    have il : i ≠ l := fun h => bi (h.symm ▸ bl)
    have jl : j ≠ l := fun h => aj (h.symm ▸ al)
    obtain ⟨k,ak,image⟩ := join a (mirror m a)
    have through : viaThree mirror l m :=
      ⟨a,a,mirror m a,k,al,rfl,ak,ak,image⟩
    have self : twiceReflected mirror o c d o c d :=
      ⟨i,i,twice i o,twice i c,twice i d⟩
    exact ⟨i,j,l,m,c,d,⟨ai,al,il⟩,ci,⟨bj,bl,jl⟩,dj,through,origin,
      fun h => aj (h ▸ origin.2.1),fun h => bi (h ▸ origin.1),oc,self⟩
  refine ⟨result,?_⟩
  rintro ⟨b,b',bj,bi,bj',bi',ne⟩ unique
  exact ne (unique b b' (result b bj bi) (result b' bj' bi'))

end BasePlane

/- Dissertation (1873), pp. 4–6. The algebraic transfers need not
   preserve inequalities. Record just the order properties used in
   ruling out negative squares. -/
theorem squareNonneg {K : Type} (mul : K → K → K) (neg : K → K)
    (nonneg : K → Prop) (sign : ∀ x, nonneg x ∨ nonneg (neg x))
    (closed : ∀ x y, nonneg x → nonneg y → nonneg (mul x y))
    (signs : ∀ x, mul (neg x) (neg x) = mul x x) :
    (∀ x, nonneg (mul x x)) ∧ ∀ b, ¬ nonneg b → ¬ ∃ x, mul x x = b := by
  have sq (x : K) : nonneg (mul x x) := by
    rcases sign x with h | h
    · exact closed _ _ h h
    · rw [← signs x]
      exact closed _ _ h h
  refine ⟨sq,?_⟩
  rintro b notNonneg ⟨x,rfl⟩
  exact notNonneg (sq x)

/- Our algebra for the circle and line of pp. 4 and 46–47.
   These are the elementary identities used on the real and imaginary
   components. We work with a given d rather than assume that square
   roots have already been constructed in the coefficient domain. -/
structure Components (R : Type) where
  zero : R
  neg : R → R
  mul : R → R → R
  sub : R → R → R
  nonneg : R → Prop
  sign : ∀ x, nonneg x ∨ nonneg (neg x)
  bothSigns : ∀ x, nonneg x → nonneg (neg x) → x = zero
  closed : ∀ x y, nonneg x → nonneg y → nonneg (mul x y)
  together : ∀ x, mul (neg x) (neg x) = mul x x
  zeroProduct : ∀ x y, mul x y = zero ↔ x = zero ∨ y = zero
  zeroSub : ∀ x, sub zero x = neg x
  subZero : ∀ x, sub x zero = x
  equal : ∀ x y, sub x y = zero ↔ x = y
  reverse : ∀ x y, sub y x = neg (sub x y)
  difference : ∀ x d, sub (mul x x) (mul d d) = mul (sub x d) (sub x (neg d))

def squared {R : Type} (s : Components R) (x : R) := s.mul x x

/- Write gap for the squared radius minus the squared height of the
   centre. For a+bi on the line, 2ab=0 is reduced to ab=0. -/
def onSection {R : Type} (s : Components R) (gap a b : R) :=
  s.sub (squared s a) (squared s b) = gap ∧ s.mul a b = s.zero

theorem imaginary {R : Type} (s : Components R) (d : R) :
    (∀ a b, onSection s (s.neg (squared s d)) a b ↔
      a = s.zero ∧ (b = d ∨ b = s.neg d)) ∧
    (∀ a b, onSection s s.zero a b ↔ a = s.zero ∧ b = s.zero) ∧
    (∀ a b, onSection s (squared s d) a b ↔
      b = s.zero ∧ (a = d ∨ a = s.neg d)) ∧
    (d ≠ s.zero → d ≠ s.neg d ∧ ∀ a, ¬ onSection s (s.neg (squared s d)) a s.zero) := by
  have nonnegative : ∀ x, s.nonneg (squared s x) :=
    (squareNonneg s.mul s.neg s.nonneg s.sign s.closed s.together).1
  have vanishes (x : R) : squared s x = s.zero ↔ x = s.zero :=
    ⟨fun h => ((s.zeroProduct x x).mp h).elim id id,
     fun h => (s.zeroProduct x x).mpr (Or.inl h)⟩
  have z := (vanishes s.zero).mpr rfl
  have opposite (x : R) : s.neg (s.neg x) = x := by
    have h := s.reverse s.zero x
    rw [s.subZero,s.zeroSub] at h
    exact h.symm
  have roots (x : R) : squared s x = squared s d ↔ x = d ∨ x = s.neg d := by
    rw [← s.equal]
    unfold squared
    rw [s.difference,s.zeroProduct,s.equal,s.equal]
  have realPair (a b : R) : onSection s (squared s d) a b ↔
      b = s.zero ∧ (a = d ∨ a = s.neg d) := by
    constructor
    · rintro ⟨eq,prod⟩
      have bz : b = s.zero := by
        rcases (s.zeroProduct _ _).mp prod with az|bz
        · rw [az,z,s.zeroSub] at eq
          exact (vanishes b).mp (s.bothSigns _ (nonnegative b) (eq.symm ▸ nonnegative d))
        · exact bz
      rw [bz,z,s.subZero] at eq
      exact ⟨bz,(roots a).mp eq⟩
    · rintro ⟨rfl,r⟩
      refine ⟨?_, (s.zeroProduct _ _).mpr (Or.inr rfl)⟩
      rw [z,s.subZero]
      exact (roots a).mpr r
  have complexPair (a b : R) : onSection s (s.neg (squared s d)) a b ↔
      a = s.zero ∧ (b = d ∨ b = s.neg d) := by
    rw [← realPair b a]
    unfold onSection
    rw [s.reverse (squared s a) (squared s b),s.zeroProduct,s.zeroProduct]
    constructor
    · rintro ⟨e,h⟩
      rw [e,opposite]
      exact ⟨rfl,h.symm⟩
    · rintro ⟨e,h⟩
      rw [← e,opposite]
      exact ⟨rfl,h.symm⟩
  refine ⟨complexPair,?_,realPair,?_⟩
  · intro a b
    unfold onSection
    rw [s.equal,s.zeroProduct]
    constructor
    · rintro ⟨e,ha|hb⟩
      · exact ⟨ha,(vanishes b).mp (e.symm.trans ((vanishes a).mpr ha))⟩
      · exact ⟨(vanishes a).mp (e.trans ((vanishes b).mpr hb)),hb⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,Or.inl rfl⟩
  · intro nz
    constructor
    · intro eq
      have n : s.nonneg d := (s.sign d).elim id (fun h => eq.symm ▸ h)
      exact nz (s.bothSigns d n (eq ▸ n))
    · intro a h
      obtain ⟨_,e⟩ := (complexPair a s.zero).mp h
      exact nz ((vanishes d).mp (((roots s.zero).mpr e).symm.trans z))

/- Begriffsschrift §5, pp. 5–7. A denotes the upper branch and B
   the lower. The three permitted combinations are numbered 1, 2, 4.
   The two nestings on p. 7 put B→A above and below respectively.
   In the second case the combination said to be excluded in the
   explanatory sentence actually makes the outer conditional true. -/
theorem quadrature (A B Γ : Prop) :
    ((B → A) ↔ (A ∧ B) ∨ (A ∧ ¬ B) ∨ (¬ A ∧ ¬ B)) ∧
    (¬ (B → A) ↔ ¬ A ∧ B) ∧
    (¬ (Γ → B → A) ↔ (¬ A ∧ B) ∧ Γ) ∧
    (¬ ((B → A) → Γ) ↔ ¬ Γ ∧ (B → A)) ∧
    ((B ∧ ¬ A ∧ ¬ Γ) → ((B → A) → Γ)) := by
  have excluded (p q : Prop) : (¬ (p → q) ↔ ¬ q ∧ p) := by
    constructor
    · intro h
      exact ⟨fun a => h (fun _ => a),
        Classical.byContradiction fun nb => h (fun b => (nb b).elim)⟩
    · exact fun h k => h.1 (k h.2)
  refine ⟨?_,excluded B A,?_,excluded (B → A) Γ,?_⟩
  · constructor
    · intro conditional
      by_cases b : B
      · exact Or.inl ⟨conditional b,b⟩
      · by_cases a : A
        · exact Or.inr (Or.inl ⟨a,b⟩)
        · exact Or.inr (Or.inr ⟨a,b⟩)
    · rintro (h|h|h) b
      · exact h.1
      · exact h.1
      · exact (h.2 b).elim
  · exact (excluded Γ (B → A)).trans (and_congr (excluded B A) Iff.rfl)
  · exact fun h ba => (h.2.1 (ba h.1)).elim

def fourth (x : Int) := (x*x)*(x*x)

/-- 1882, Über den Zweck der Begriffsschrift, pp. 104–105. -/
theorem powers :
    (∀ x : Int, x*x = 9 → fourth x = 81) ∧
    ((1:Int)*1 ≠ 9 ∧ fourth 1 ≠ 81 ∧ (1*1 = (9:Int) → fourth 1 = 81)) := by
  refine ⟨fun x eq => ?_,by decide⟩
  rw [fourth, eq]; decide

/-- The inner generality belongs to the antecedent. m = 17, x = 3. -/
theorem gothic :
    (∀ m : Int, (∀ x : Int, x*x = 4 → fourth x = m) → m = 16) ∧
    ¬ (∀ m x : Int, (x*x = 4 → fourth x = m) → m = 16) ∧
    (((3:Int)*3 = 4 → fourth 3 = 17) ∧ (17:Int) ≠ 16) := by
  refine ⟨fun m h => (h 2 rfl).symm,?_,by decide⟩
  intro h
  exact (by decide : (17:Int) ≠ 16) (h 17 3 (by decide))

/- Über den Zweck der Begriffsschrift, pp. 105–106. The author's two
   scopes are compared in a number system admitting square roots
   and opposites. The second formula can be tested at a=x. -/
theorem emptyRadical {N : Type} (square neg : N → N) (zero : N)
    (rootsExist : ∀ x, ∃ a, square a = x)
    (opposite : ∀ a, square (neg a) = square a)
    (fixed : ∀ a, neg a = a → a = zero)
    (nontrivial : ∃ x, x ≠ zero) :
    (∀ x, (∀ a, square a = x → a = x) → x = zero) ∧
    ¬ (∀ x a, (square a = x → a = x) → x = zero) := by
  constructor
  · intro x each
    obtain ⟨a,r⟩ := rootsExist x
    have h := each a r
    have k := each (neg a) ((opposite a).trans r)
    exact h.symm.trans (fixed a (k.trans h.symm))
  · intro outer
    obtain ⟨x,nz⟩ := nontrivial
    exact nz (outer x x (fun _ => rfl))

/- Dialogue with Pünjer, continuation, English ed. pp. 65–66.
   Frege applies the proposed restriction to the concept of not-being. -/
theorem being {A : Type} (hasBeing : A → Prop) :
    ((∀ f : A → Prop, (∃ x, f x) ↔ ∃ x, hasBeing x ∧ f x) ↔
       ∀ x, hasBeing x) ∧
    ((∃ x, ¬ hasBeing x) →
       ¬ ((∃ x, ¬ hasBeing x) ↔ ∃ x, hasBeing x ∧ ¬ hasBeing x)) := by
  have test (missing : ∃ x, ¬ hasBeing x) :
      ¬ ((∃ x, ¬ hasBeing x) ↔ ∃ x, hasBeing x ∧ ¬ hasBeing x) := by
    intro eq
    obtain ⟨_,b,n⟩ := eq.mp missing
    exact n b
  refine ⟨⟨?_,?_⟩,test⟩
  · intro explain x
    exact Classical.byContradiction (fun counter =>
      test ⟨x,counter⟩ (explain (fun t => ¬ hasBeing t)))
  · intro all f
    exact ⟨fun ⟨x,h⟩ => ⟨x,all x,h⟩,fun ⟨x,_,h⟩ => ⟨x,h⟩⟩

/- Grundlagen §22. The very same work can be counted as a poem or
   by its songs. A count attached just to the work would have to
   reproduce both results. -/
theorem divided {W U : Type} (count : W → U → Nat) (iliad : W) (poem song : U)
    (whole : count iliad poem = 1) (songs : count iliad song = 24) :
    poem ≠ song ∧ ¬ ∃ intrinsic : W → Nat, ∀ unit, count iliad unit = intrinsic iliad := by
  have apart : count iliad poem ≠ count iliad song := by omega
  constructor
  · exact fun e => apart (congrArg (count iliad) e)
  · rintro ⟨_,same⟩
    exact apart ((same poem).trans (same song).symm)

/- Grundgesetze I, §§5–6. Both functions take arbitrary objects.
   The assertion stroke is a separate sign. -/
def horizontal {A : Type} [DecidableEq A] (t f x : A) := if x = t then t else f
def stroke {A : Type} [DecidableEq A] (t f x : A) := if x = t then f else t

theorem horizontalLaw {A : Type} [DecidableEq A] (t f x two : A)
    (different : f ≠ t) (a : two ≠ t) (b : two ≠ f) :
    (horizontal t f x = x ↔ x = t ∨ x = f) ∧
    horizontal t f (horizontal t f x) = horizontal t f x ∧
    stroke t f (stroke t f x) = horizontal t f x ∧
    stroke t f (horizontal t f x) = stroke t f x ∧
    horizontal t f two = f ∧ stroke t f two = t ∧ stroke t f (stroke t f two) ≠ two := by
  by_cases eq : x = t
  · simp [horizontal,stroke,eq,different,a,Ne.symm b]
  · simp [horizontal,stroke,eq,different,a,Ne.symm b,eq_comm (a := f) (b := x)]

/- §10, pp. 16–17. First interchange the first course and the True.
   Interchange the new image of the second course and the False.
   This also works when the old and new pairs overlap. -/
def exchange {A : Type} [DecidableEq A] (a b x : A) :=
  if x = a then b else if x = b then a else x

theorem rename {F O : Type} [DecidableEq O] (e : F → O) (p q : F) (t f : O)
    (distinct : e p ≠ e q) (tf : t ≠ f) :
    ∃ s : O → O, s (e p) = t ∧ s (e q) = f ∧
       (∀ u v, s (e u) = s (e v) ↔ e u = e v) ∧
       (e p ≠ t → s (e p) ≠ e p) := by
  have twice : ∀ a b x : O, exchange a b (exchange a b x) = x := by
    intro a b x
    by_cases h : x = a
    · subst x
      by_cases z : b = a <;> simp [exchange,z]
    · by_cases k : x = b <;> simp [exchange,h,k]
  have faithful (a b x y : O) : exchange a b x = exchange a b y ↔ x = y :=
    ⟨fun h => (twice a b x).symm.trans
      ((congrArg (exchange a b) h).trans (twice a b y)),congrArg _⟩
  let first := exchange (e p) t
  have firstP : first (e p) = t := by simp [first,exchange]
  have away : t ≠ first (e q) := fun h =>
    distinct ((faithful (e p) t _ _).mp (firstP.trans h))
  let s := fun x => exchange (first (e q)) f (first x)
  have sp : s (e p) = t := by simp [s,firstP,exchange,away,tf]
  exact ⟨s,sp,by simp [s,exchange],fun u v => (faithful _ _ _ _).trans
    (faithful _ _ _ _),fun n h => n (h.symm.trans sp)⟩

/- §10 note 1. Only use the consequence of V for concepts which
   actually have a given object as their extension. -/
theorem singleton {A : Type} (rep : A → (A → Prop) → Prop)
    (agreement : ∀ a P Q, rep a P → rep a Q → ∀ x, P x ↔ Q x) :
    ((∀ a, rep a (fun x => x = a)) → ∀ a P, rep a P → ∀ x, P x ↔ x = a) ∧
    ((∃ a P, rep a P ∧ ¬ ∃ b, ∀ x, P x ↔ x = b) →
      ¬ ∀ a, rep a (fun x => x = a)) := by
  have forced (all : ∀ a, rep a (fun x => x = a)) (a P) (h : rep a P) :=
    agreement a P _ h (all a)
  refine ⟨forced,?_⟩
  rintro ⟨a,P,h,notOne⟩ all
  exact notOne ⟨a,forced all a P h⟩

/- §11. Distinguish the numerical values of ξ+3 from the truth
   values of predicates on integers. The denotations of all courses
   and numerals belong to the very same object domain O. -/
inductive Output where
  | truth | falsity | number (n : Int)

def test (p : Prop) [Decidable p] : Output := if p then .truth else .falsity
def onlyAt (g : Int → Output) (a : Int) := ∀ x, g x = test (x = a)
def plusThreeEqFive (x : Int) := test (x+3 = 5)
def squareEqOne (x : Int) := test (x*x = 1)
def unlikeItself (x : Int) := test (x ≠ x)
def addThree (x : Int) := Output.number (x+3)

theorem article {O : Type} (course : (Int → Output) → O) (num : Int → O) (theOf : O → O)
    (selects : ∀ g a, onlyAt g a → theOf (course g) = num a)
    (keeps : ∀ g, (¬ ∃ a, onlyAt g a) → theOf (course g) = course g) :
    theOf (course plusThreeEqFive) = num 2 ∧
    theOf (course squareEqOne) = course squareEqOne ∧
    theOf (course unlikeItself) = course unlikeItself ∧
    theOf (course addThree) = course addThree := by
  refine ⟨selects _ 2 ?_, keeps _ ?_, keeps _ ?_, keeps _ ?_⟩
  · intro x
    have h : x + 3 = 5 ↔ x = 2 := by omega
    simp [plusThreeEqFive,test,h]
  · rintro ⟨a,h⟩
    have both (x : Int) (eq : x*x = 1) : x = a := by
      by_cases e : x = a
      · exact e
      · have bad := h x
        simp [squareEqOne,test,eq,e] at bad
    exact (by decide : (1 : Int) ≠ -1)
      ((both 1 (by decide)).trans (both (-1) (by decide)).symm)
  · rintro ⟨a,h⟩
    have bad := h a
    simp [unlikeItself,test] at bad
  · rintro ⟨a,h⟩
    have bad := h a
    simp [addThree,test] at bad

/- §31. For represented functions only, reduce comparison of two
   courses and comparison with either truth value to pointwise tests.
   The horizontal and the negation stroke follow by §§5–6. -/
def equalsOne {A : Type} [DecidableEq A] (t f a x : A) := if x = a then t else f

def conditional {A : Type} [DecidableEq A] (t f u v : A) :=
  if v = t then horizontal t f u else t

theorem enlarged {A : Type} [DecidableEq A] (rep : (A → A) → A → Prop)
    (same : ∀ F G u v, rep F u → rep G v → (u = v ↔ ∀ x, F x = G x))
    (t f : A) (tf : f ≠ t) (rt : rep (equalsOne t f t) t) (rf : rep (equalsOne t f f) f)
    (F G : A → A) (u v : A) (hu : rep F u) (hv : rep G v) :
    (u = v ↔ ∀ x, F x = G x) ∧ (u = f ↔ ∀ x, F x = equalsOne t f f x) ∧
    (horizontal t f u = t ↔ ∀ x, F x = equalsOne t f t x) ∧
    (stroke t f u = t ↔ ¬ ∀ x, F x = equalsOne t f t x) ∧
    (conditional t f u v = t ↔ ((∀ x, G x = equalsOne t f t x) →
                                ∀ x, F x = equalsOne t f t x)) := by
  have ht := same F _ _ _ hu rt
  refine ⟨same F G _ _ hu hv,same F _ _ _ hu rf,?_,?_,?_⟩
  · rw [← ht]
    by_cases h : u = t <;> simp [horizontal,h,tf]
  · rw [← ht]
    by_cases h : u = t <;> simp [stroke,h,tf]
  · rw [← ht,← same G _ _ _ hv rt]
    by_cases g : v = t <;> by_cases h : u = t <;> simp [conditional,horizontal,h,g,tf]

/- Über die Grundlagen der Geometrie (1906), II, pp. 400–401.
   The four numbers and both pairs of open sentences occur in the
   argument. Only transitivity, irreflexivity and their order matter. -/
def subordinate {A : Type} (P Q : A → Prop) := ∀ x, P x → Q x

theorem thresholds {A : Type} (less : A → A → Prop)
    (strict : ∀ x, ¬ less x x) (trans : ∀ x y z, less x y → less y z → less x z)
    (zero one two three : A) (zo : less zero one) (ot : less one two) (th : less two three) :
    (less one two ∧ less zero two) ∧ (less one three ∧ less zero three) ∧
    (¬ less one one ∧ less zero one) ∧ (¬ less one zero ∧ ¬ less zero zero) ∧
    subordinate (less one) (less zero) ∧ ¬ subordinate (less zero) (less one) ∧
    ¬ subordinate (less zero) (fun x => less x one) ∧
    ¬ subordinate (fun x => less x one) (less zero) := by
  have zt := trans _ _ _ zo ot
  exact ⟨⟨ot,zt⟩,⟨trans _ _ _ ot th,trans _ _ _ zt th⟩,⟨strict _,zo⟩,
    ⟨fun oz => strict zero (trans _ _ _ zo oz),strict _⟩,
    fun x h => trans _ _ x zo h,fun h => strict one (h one zo),
    fun h => strict one (h one zo),fun h => strict zero (h zero zo)⟩

/- Die Verneinung, p. 149. Both deductions instantiate the same
   rule. Neither answer is needed to perform the other deduction. -/
theorem berlin (inBerlin inRome guilty : Prop) :
    (((¬ inBerlin → ¬ guilty) ∧ ¬ inBerlin) → ¬ guilty) ∧
    (((inRome → ¬ guilty) ∧ inRome) → ¬ guilty) := by
  have applyRule (p q : Prop) (premises : (p → q) ∧ p) : q :=
    premises.1 premises.2
  exact ⟨applyRule (¬ inBerlin) (¬ guilty),applyRule inRome (¬ guilty)⟩

/- Gedankengefüge, p. 38. The question concerns intention in each
   clause. If intention is established for the woodpile, a negative
   verdict on the whole no longer leaves the second clause open. -/
theorem jury (intentWood intentForest : Prop) :
    ((intentWood ∧ ¬ intentForest) → ¬ (intentWood ∧ intentForest)) ∧
    (intentWood → (¬ (intentWood ∧ intentForest) ↔ ¬ intentForest)) ∧
    (¬ (intentWood ∧ intentForest) ↔ ¬ intentWood ∨ ¬ intentForest) := by
  refine ⟨fun h both => h.2 both.2,fun fire =>
    ⟨fun no spread => no ⟨fire,spread⟩,fun no both => no both.2⟩,⟨?_,?_⟩⟩
  · intro no
    by_cases fire : intentWood
    · exact Or.inr (fun spread => no ⟨fire,spread⟩)
    · exact Or.inl fire
  · exact fun either both => either.elim (fun n => n both.1) (fun n => n both.2)

/- The six constructions in the author's order, pp. 43–48.
   In VI the first argument supplies the consequent. -/
inductive Kind where
  | first | second | third | fourth | fifth | sixth

def joined : Kind → Prop → Prop → Prop
  | .first, p, q => p ∧ q
  | .second, p, q => ¬ (p ∧ q)
  | .third, p, q => ¬ p ∧ ¬ q
  | .fourth, p, q => ¬ (¬ p ∧ ¬ q)
  | .fifth, p, q => ¬ p ∧ q
  | .sixth, p, q => ¬ (¬ p ∧ q)

/- pp. 48–51. The index fixes the only binary construction that
   may occur in a compound. A is the type of its component thoughts. -/
inductive Compound (A : Type) (k : Kind) where
  | part (p : A)
  | neg (t : Compound A k)
  | pair (t u : Compound A k)

def holds {A : Type} {k : Kind} (v : A → Prop) : Compound A k → Prop
  | .part p => v p
  | .neg t => ¬ holds v t
  | .pair t u => joined k (holds v t) (holds v u)

/- Recover conjunction using any one construction and negation.
   The last clause negates "if B, then not A" (pp. 48–49). -/
def conjunction {A : Type} (k : Kind) (p q : Compound A k) : Compound A k :=
  match k with
  | .first => .pair p q
  | .second => .neg (.pair p q)
  | .third => .pair (.neg p) (.neg q)
  | .fourth => .neg (.pair (.neg p) (.neg q))
  | .fifth => .pair (.neg p) q
  | .sixth => .neg (.pair (.neg p) q)

def express {A : Type} (k : Kind) : Compound A .first → Compound A k
  | .part p => .part p
  | .neg t => .neg (express k t)
  | .pair t u => conjunction k (express k t) (express k u)

theorem six {A : Type} :
    (∀ p q : Prop, (joined .fourth p q ↔ p ∨ q) ∧ (joined .sixth p q ↔ (q → p))) ∧
    (∀ (k : Kind) (v : A → Prop) (t : Compound A .first),
       holds v (express k t) ↔ holds v t) ∧
    (∀ (k : Kind) (v w : A → Prop), (∀ p, v p ↔ w p) →
      ∀ t : Compound A k, holds v t ↔ holds w t) := by
  have cancel (p : Prop) : (¬ ¬ p) ↔ p := ⟨Classical.byContradiction, fun h n => n h⟩
  have both (k : Kind) (v : A → Prop) (p q : Compound A k) :
      holds v (conjunction k p q) ↔ holds v p ∧ holds v q := by
    cases k <;> simp [conjunction,holds,joined,cancel]
  refine ⟨?_,?_,?_⟩
  · intro p q
    by_cases hp : p <;> by_cases hq : q <;> simp [joined,hp,hq]
  · intro k v t
    induction t with
    | part p => exact Iff.rfl
    | neg t ih => exact not_congr ih
    | pair t u left right => exact (both k v _ _).trans (and_congr left right)
  · intro k v w agree t
    induction t with
    | part p => exact agree p
    | neg t ih => exact not_congr ih
    | pair t u left right =>
      cases k <;> simp only [holds,joined,left,right]

/- pp. 46–47. "Jemand" and "er" refer back to each other.
   First fill both open positions with the same argument.
   Generality applies to what results from linking them. -/
def linked {A : Type} (condition consequence : A → Prop) :=
  ∀ x, joined .sixth (consequence x) (condition x)

theorem someone {A : Type} (murderer criminal : A → Prop) :
    (linked murderer criminal ↔ ∀ x, murderer x → criminal x) ∧
    (linked murderer criminal ↔ ¬ ∃ x, murderer x ∧ ¬ criminal x) := by
  constructor
  · constructor
    · intro h x m
      exact Classical.byContradiction (fun n => h x ⟨n,m⟩)
    · exact fun h x bad => bad.1 (h x bad.2)
  · exact ⟨fun h ⟨x,m,n⟩ => h x ⟨n,m⟩,fun no x bad => no ⟨x,bad.2,bad.1⟩⟩

/-- Remove the extra map in displaced. From two distinguishable
    objects and the proposed coding itself, manufacture a moving
    injection. This is a reconstruction, not a proof from Frege's text. -/
theorem movingCode {A : Type} (u v : A) (diff : u ≠ v) (ext : (A → Prop) → A)
    (same : ∀ p q, (∀ t, p t ↔ q t) → ext p = ext q) :
    ¬ ∀ P Q, ext P = ext Q → ∀ x, x ≠ ext P → (P x ↔ Q x) := by
  intro agree
  let a := ext (fun _ => True)
  let h := fun x => ext (fun t => t = x)
  have off : h a ≠ a := by
    intro fixed
    have all : ∀ t, ¬¬t = a := by
      intro t neq
      exact neq ((agree (fun _ => True) (fun z => z = a)
        fixed.symm t neq).mp trivial)
    exact all u (fun hu => all v (fun hv => diff (hu.trans hv.symm)))
  let code := fun x t => t = x ∨ (h x = x ∧ t = a)
  let s := fun x => ext (code x)
  have move : ∀ x, s x ≠ x := by
    intro x fx
    have notfixed : h x ≠ x := by
      intro hx
      have ne : a ≠ x := fun eq => off (by rw [eq]; exact hx)
      have eq : ext (code x) = ext (fun z => z = x) := fx.trans hx.symm
      exact ne ((agree _ _ eq a (fun t => ne (t.trans fx))).mp (Or.inr ⟨hx,rfl⟩))
    have eq : s x = h x := same (code x) (fun z => z = x) (fun _ =>
      ⟨fun h' => h'.elim id (fun k => False.elim (notfixed k.1)),Or.inl⟩)
    exact notfixed (eq.symm.trans fx)
  have recover : ∀ x y, s x = s y → x = y ∨ x = a := by
    intro x y eq
    have m : code y x := (agree (code x) (code y) eq x
      (fun hx => move x hx.symm)).mp (Or.inl rfl)
    exact m.elim Or.inl (fun k => Or.inr k.2)
  have inj : ∀ x y, s x = s y → x = y := by
    intro x y e
    rcases recover x y e with hxy|hx
    · exact hxy
    rcases recover y x e.symm with hyx|hy
    · exact hyx.symm
    · exact hx.trans hy.symm
  exact displaced s inj move ext fun P Q e x ne => (agree P Q e x ne).mp

/- Project reconstruction. Ordered pairs of concepts suffice for
   restating the one-way inclusion as agreement off the exception.
   Lean's own extensionality supplies the other hypothesis. -/
theorem twoObjects {A : Type} (u v : A) (diff : u ≠ v) (ext : (A → Prop) → A) :
    ¬ ∀ P Q, ext P = ext Q → ∀ x, x ≠ ext P → P x → Q x := by
  intro includes
  apply movingCode u v diff ext (fun _ _ h => congrArg ext (funext fun x => propext (h x)))
  intro P Q eq x away
  exact ⟨includes P Q eq x away, includes Q P eq.symm x (fun h => away (h.trans eq.symm))⟩

/-- Concept fragment of the displayed V′, p. 262. Keep the two
    exceptions separate until identity has actually been given. -/
def pairLaw {A : Type} (P Q : A → Prop) (p q : A) :=
  p = q ↔ ∀ x, x ≠ p → x ≠ q → (P x ↔ Q x)

def revised {A : Type} (e : (A → Prop) → A) :=
  ∀ P Q, pairLaw P Q (e P) (e Q)

theorem bound {A : Type} (e : (A → Prop) → A) (law : revised e) :
    ∀ u v : A, ¬ u ≠ v := by
  intro u v ne
  apply movingCode u v ne e (fun p q eq => (law p q).mpr (fun x _ _ => eq x))
  intro p q eq x away
  exact (law p q).mp eq x away (fun eq' => away (eq'.trans eq.symm))

/- Project reconstruction. The concept fragment for a full family
   of predicates has a realization exactly on one-element domains.
   The passage from the previous double negation uses classical logic. -/
theorem oneObject (A : Type) :
    (∃ e : (A → Prop) → A, revised e) ↔ ∃ a : A, ∀ b, b = a := by
  constructor
  · rintro ⟨e,law⟩
    exact ⟨e (fun _ => True), fun b => Classical.byContradiction (bound e law b _)⟩
  · rintro ⟨a,unique⟩
    exact ⟨fun _ => a, fun _ _ => ⟨fun _ x h _ => False.elim (h (unique x)),fun _ => rfl⟩⟩

/- Printed V′, p. 262. Extract Va, V′b and V′c for a single pair.
   The last inference is our application to the retained assignments
   for the True and the False on p. 263. No other extensions are used. -/
theorem direction {A : Type} (P Q : A → Prop) (p q : A) (law : pairLaw P Q p q) :
    ((∀ x, P x ↔ Q x) → p = q) ∧
    (p = q → ∀ x, x ≠ p → (P x ↔ Q x)) ∧
    (p = q → ∀ x, x ≠ q → (P x ↔ Q x)) ∧
    ((∀ x, P x ↔ x = p) → (∀ x, Q x ↔ x = q) → p = q) := by
  refine ⟨fun h => law.mpr (fun x _ _ => h x),?_,?_,?_⟩
  · exact fun eq x n => law.mp eq x n (fun h => n (h.trans eq.symm))
  · exact fun eq x n => law.mp eq x (fun h => n (h.trans eq)) n
  · intro first second
    apply law.mpr
    intro x np nq
    exact ⟨fun h => False.elim (np ((first x).mp h)),
           fun h => False.elim (nq ((second x).mp h))⟩

end Read.Frege

namespace Scope.Frege
open Read.Frege

/-- 把「四的平方根这个概念」直接放进「至少有一个……」的空位。 -/
theorem altered_roots : ¬ (
    (∃ (x : Int), rootOf 4 x) ∧ (∀ (n : Int), thereIs (Wording.conceptWord (rootOf n)) = isFulfilled (Wording.conceptTitle (rootOf n)) ∧ ((∃ (x : Int), rootOf n x) ↔ isSquare n)) ∧ thereIs (Wording.conceptTitle (rootOf 4)) = some (∃ x, rootOf 4 x)) := by
  intro h
  have bad : (none : Option Prop) = some (∃ x, rootOf 4 x) := h.2.2
  cases bad

/-- 把信念报告的真转给它所报告的思想。 -/
theorem altered_copernicus : ¬ (
    ∀ {C T : Type} (thought : C → T) (believes trueOf : T → Prop) (orbits motion : C), reported thought believes orbits → reported thought believes motion → ¬trueOf (thought orbits) → trueOf (thought motion) → (reported thought believes orbits ↔ reported thought believes motion) ∧ (∀ (r : C), reported thought believes r → trueOf (thought r)) ∧ (¬∀ (r : C), reported thought believes r → ¬trueOf (thought r)) ∧ ∀ (r s : C), thought r = thought s → (reported thought believes r ↔ reported thought believes s)) := by
  intro h
  let circles := "行星轨道是圆的"
  let solar := "太阳的视运动来自地球的实际运动"
  let agrees := fun p : String => p = circles ∨ p = solar
  let trueOf := fun p : String => p = solar
  have opposite : circles ≠ solar := by decide
  have test := h (id : String → String) agrees trueOf circles solar (Or.inl rfl) (Or.inr rfl) opposite rfl
  exact opposite (test.2.1 circles (Or.inl rfl))

end Scope.Frege
