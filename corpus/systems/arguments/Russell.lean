namespace Read.Russell

def theAuthor {D : Type} (wrote p : D → Prop) :=
  ∃ x, (∀ y, wrote y ↔ y = x) ∧ p x

/-- A tiny model of an open question: two answers differ over the cases under consideration. -/
def openQuestion (p : Bool → Prop) := p true ∧ ¬ p false
def wroteIn (w x : Bool) := x = w

theorem scott :
    openQuestion (fun w => theAuthor (wroteIn w) (fun x => true = x)) ∧
    ¬ theAuthor (wroteIn true) (fun x => openQuestion (fun _ => true = x)) := by
  refine ⟨⟨⟨true, fun _ => Iff.rfl, rfl⟩, ?_⟩, ?_⟩
  · rintro ⟨x,u,rfl⟩
    exact Bool.noConfusion ((u true).mpr rfl : true = false)
  · rintro ⟨x,_,hp,hn⟩
    exact hn hp

/-- Order constraints placed on definitions propagate along finite chains. -/
inductive Needs {D : Type} (uses : D → D → Prop) : D → D → Prop where
  | direct {x y} : uses x y → Needs uses x y
  | further {x y z} : uses x y → Needs uses y z → Needs uses x z

theorem orders {D : Type} (uses : D → D → Prop) (level : D → Nat)
    (rule : ∀ x y, uses x y → level y < level x) :
    ∀ a, ¬ Needs uses a a := by
  have step : ∀ x y, Needs uses x y → level y < level x := by
    intro x y p
    induction p with
    | direct h => exact rule _ _ h
    | further h _ ih => exact Nat.lt_trans ih (rule _ _ h)
  exact fun a n => Nat.lt_irrefl _ (step _ _ n)

/-- The two role assignments can draw on exactly the same people. -/
theorem directed {D : Type} (loves : D → D → Prop) (d c : D)
    (one : loves d c) (other : ¬ loves c d) :
    ¬ ∃ reads : (D → Prop) → Prop, ∀ x y, reads (fun z => z = x ∨ z = y) ↔ loves x y := by
  rintro ⟨reads,h⟩
  have e : (fun z => z = d ∨ z = c) = (fun z => z = c ∨ z = d) :=
    funext fun z => propext or_comm
  have t := (h d c).mpr one
  rw [e] at t
  exact other ((h c d).mp t)

/-- Any given number of favourable cases leaves a continuation open. -/
theorem fed (n : Nat) :
    ∃ f g : Nat → Prop, (∀ i, i < n → f i ∧ g i) ∧
      (∀ i, f i) ∧ ¬ g n := by
  exact ⟨fun _ => True, fun i => i < n, fun _ hi => ⟨trivial,hi⟩,
    fun _ => trivial, Nat.lt_irrefl n⟩

/-- A visible cross-section of aspects need not determine their full grouping. -/
def fits {S : Type} (seen : S → Prop) (f g : S → Bool) :=
  ∀ s, seen s → f s = g s

theorem unobserved {S : Type} (seen : S → Prop) (f : S → Bool) :
    (∀ g, fits seen f g → ∀ s, f s = g s) ↔ ∀ s, seen s := by
  constructor
  · intro h s
    by_cases hs : seen s
    · exact hs
    · letI := Classical.typeDecidableEq S
      let g := fun x => if x = s then !(f s) else f x
      have fit : fits seen f g := by
        intro x hx
        have d : x ≠ s := by intro e; exact hs (e ▸ hx)
        simp [g,d]
      have bad := h g fit s
      simp [g] at bad
  · exact fun h g k s => k s (h s)

/-- In a toy motion with constant second difference, any two adjacent places give the third. -/
def law (a x y z : Int) := z - y = (y - x) + a

theorem twoTimes (a x y z : Int) :
    (law a x y z ↔ z = 2*y-x+a) ∧ (law a x y z ↔ x = 2*y-z+a) ∧
    ∃ u v, law a u y v ∧ v ≠ z := by
  unfold law
  refine ⟨?_,?_,⟨2*y-z+a+1,z-1,?_⟩⟩ <;> omega

/-- A complete inventory contributes a generality of its own. -/
theorem inventory {D : Type} (listed : D → Prop) :
    (∀ P : D → Prop, (∀ x, listed x → P x) → ∀ x, P x) ↔ ∀ x, listed x := by
  exact ⟨fun h => h listed (fun _ t => t), fun h P check x => check x (h x)⟩

/-- Do past circumstances make an observable difference with the present stimulus held fixed? -/
theorem history {H S Y : Type} (response : H → S → Y) (h₀ : H) :
    (∃ f : S → Y, ∀ h s, response h s = f s) ↔
      ∀ h k s, response h s = response k s := by
  constructor
  · rintro ⟨f,e⟩ h k s
    exact (e h s).trans (e k s).symm
  · intro eq
    exact ⟨response h₀, fun h s => eq h h₀ s⟩

/-- The sole cause condition has to range beyond the cases inspected. -/
theorem analogy {X : Type} (observed sign : X → Prop) :
    (∀ cause : X → Prop, (∀ x, observed x → (cause x ↔ sign x)) →
      ∀ x, sign x → cause x) ↔ ∀ x, sign x → observed x := by
  constructor
  · intro h x sx
    have eq : ∀ t, observed t → ((observed t ∧ sign t) ↔ sign t) :=
      fun _ t => ⟨And.right, fun s => ⟨t,s⟩⟩
    exact (h _ eq x sx).1
  · exact fun h _ eq x sx => (eq x (h x sx)).mpr sx

/-- A floor independent of work does not require equal payments. -/
theorem floorPay (base bonus : Nat) (pos : 0 < bonus) :
    ∃ pay : Bool → Nat, (∀ w, base ≤ pay w) ∧ pay true = pay false + bonus ∧
      pay false < pay true := by
  refine ⟨fun w => if w then base + bonus else base, ?_, rfl, ?_⟩
  · intro w
    cases w <;> simp <;> omega
  · change base < base + bonus
    omega

def freeOn {B : Type} (access civil work : B → Prop) :=
  ∀ b, access b ∧ civil b ∧ work b

theorem competition {B : Type} (access civil work : B → Prop)
    (noBan : ∀ b, civil b) :
    freeOn access civil work ↔ (∀ b, access b) ∧ (∀ b, work b) := by
  exact ⟨fun h => ⟨fun b => (h b).1,fun b => (h b).2.2⟩,
    fun h b => ⟨h.1 b,noBan b,h.2 b⟩⟩

/-- A threat in one war case and no extinction in a second, consistent with use in both. -/
theorem threat :
    ∃ war used lost : Nat → Prop, (∀ n, war n → used n) ∧
      (∃ n, war n ∧ used n ∧ lost n) ∧ ¬ (∀ n, war n → lost n) ∧
      (∃ n, ¬ war n ∧ ¬ lost n) := by
  refine ⟨fun n => n < 2, fun n => n < 2, fun n => n = 0, fun _ h => h,
    ⟨0, by decide⟩, ?_, ⟨2, by decide⟩⟩
  exact fun h => Nat.noConfusion (h 1 (by decide))

/-- A sufficient representation of all coarse distinctions need not recover all fine ones. -/
theorem microscope {A B C : Type} (eye : A → B) (lens : A → C) :
    (∀ x y, lens x = lens y → eye x = eye y) ↔
    (∀ p : B → Prop, ∃ q : C → Prop, ∀ x, p (eye x) ↔ q (lens x)) := by
  constructor
  · intro h p
    refine ⟨fun c => ∃ y, lens y = c ∧ p (eye y), fun x => ⟨fun hp => ⟨x,rfl,hp⟩, ?_⟩⟩
    rintro ⟨y,e,t⟩
    rw [← h y x e]
    exact t
  · intro lift x y eq
    obtain ⟨q,k⟩ := lift (fun b => eye x = b)
    exact (k y).mpr (eq ▸ (k x).mp rfl : q (lens y))

/-- A backward chain with a cause at each stage and no first cause. -/
theorem regress :
    ∃ before : Nat → Nat → Prop, (∀ a b c, before a b → before b c → before a c) ∧
      (∀ x, ¬ before x x) ∧ (∀ x, ∃ y, before y x) ∧ ¬ ∃ x, ∀ y, ¬ before y x := by
  refine ⟨fun a b => b < a, ?_, fun x => Nat.lt_irrefl x,
    fun x => ⟨x+1, Nat.lt_succ_self _⟩, ?_⟩
  · intro a b c p q
    exact Nat.lt_trans q p
  · rintro ⟨x,n⟩
    exact n (x+1) (Nat.lt_succ_self x)


/-- 丢掉次序的整体无法单独给出有方向的比较。 -/
theorem orderLoss {A B : Type} (pair : A → A → B) (r : A → A → Prop)
    (a b : A) (swap : pair a b = pair b a) (yes : r a b) (no : ¬ r b a) :
    ¬ ∃ p : B → Prop, ∀ x y, r x y ↔ p (pair x y) := by
  rintro ⟨p,k⟩
  apply no
  apply (k b a).mpr
  rw [← swap]
  exact (k a b).mp yes

/-- 可实际列出的名单。空选、个别化和有限析取均由假设提供。 -/
theorem generals {D F : Type} (holds : F → D → Prop)
    (zero : ∃ q, ∀ x, ¬ holds q x)
    (unit : ∀ x, ∃ q, ∀ y, holds q y ↔ y = x)
    (join : ∀ p q, ∃ r, ∀ y, holds r y ↔ holds p y ∨ holds q y)
    (xs : List D) : ∃ p, ∀ y, holds p y ↔ y ∈ xs := by
  induction xs with
  | nil =>
    obtain ⟨q,h⟩ := zero
    exact ⟨q,fun y => ⟨fun yes => absurd yes (h y),fun empty => nomatch empty⟩⟩
  | cons x xs ih =>
    obtain ⟨p,h⟩ := unit x
    obtain ⟨q,i⟩ := ih
    obtain ⟨r,k⟩ := join p q
    exact ⟨r, fun y => by rw [k y,h y,i y,List.mem_cons]⟩

def derived {F D : Type} (holds : F → D → Prop) (low : F → Prop) (ctx : F → Prop) (f : F) :=
  ∃ p, low p ∧ (∀ x, holds p x ↔ holds f x) ∧ ctx p

theorem coextension {F D : Type} (holds : F → D → Prop) (low ctx : F → Prop)
    (f g : F) (e : ∀ x, holds f x ↔ holds g x) :
    derived holds low ctx f ↔ derived holds low ctx g := by
  constructor
  · rintro ⟨p,l,k,c⟩
    exact ⟨p,l,fun x => (k x).trans (e x),c⟩
  · rintro ⟨p,l,k,c⟩
    exact ⟨p,l,fun x => (k x).trans (e x).symm,c⟩

theorem regain {F D : Type} (holds : F → D → Prop) (low : F → Prop) :
    (∀ f, ∃ p, low p ∧ ∀ x, holds p x ↔ holds f x) ↔
    (∀ ctx : F → Prop, (∀ p q, (∀ x, holds p x ↔ holds q x) → (ctx p ↔ ctx q)) →
      ∀ f, derived holds low ctx f ↔ ctx f) := by
  constructor
  · intro lower ctx ext f
    constructor
    · rintro ⟨p,_,e,c⟩
      exact (ext p f e).mp c
    · intro c
      obtain ⟨p,l,e⟩ := lower f
      exact ⟨p,l,e,(ext p f e).mpr c⟩
  · intro all f
    obtain ⟨p,l,e,_⟩ := (all (fun _ => True) (fun _ _ _ => Iff.rfl) f).mpr trivial
    exact ⟨p,l,e⟩

theorem wording :
    ∃ holds : Bool → Unit → Prop, ∃ ctx : Bool → Prop,
      (∀ x, holds true x ↔ holds false x) ∧
      derived holds (fun _ => True) ctx false ∧ ¬ ctx false := by
  exact ⟨fun _ _ => True, fun p => p = true, fun _ => Iff.rfl,
    ⟨true,trivial,fun _ => Iff.rfl,rfl⟩, by decide⟩

/-- 见到某个人的内容可在不同辨认之间保留。 -/
theorem moor {D : Type} (a b : D) (ab : a ≠ b) :
    ∃ met : Bool → D → Prop, (∀ w, ∃ x, met w x ∧ ∀ y, met w y → y = x) ∧
      ¬ ∃ x, ∀ w, met w x := by
  refine ⟨fun w x => x = (if w then a else b),
    fun w => ⟨_,rfl,fun _ h => h⟩, ?_⟩
  rintro ⟨x,h⟩
  exact ab ((h true).symm.trans (h false))

theorem shades {A B : Type} (near : A → A → Prop) (x y z : A)
    (xy : near x y) (yz : near y z) (xz : ¬ near x z) :
    ¬ ∃ code : A → B, ∀ a b, near a b ↔ code a = code b := by
  rintro ⟨c,k⟩
  exact xz ((k x z).mpr (((k x y).mp xy).trans ((k y z).mp yz)))

theorem empiricism {P : Type} (actual know experiential : P → Prop) (e : P)
    (scope : actual e → ∀ x, know x → experiential x)
    (gap : ¬ experiential e) (factive : know e → actual e) : ¬ know e :=
  fun k => gap (scope (factive k) e k)

theorem stillTrue :
    ∃ actual know experiential : Bool → Prop,
      actual true ∧ know false ∧ ¬ experiential true ∧
      (∀ p, know p → actual p) ∧ (actual true ↔ ∀ p, know p → experiential p) := by
  exact ⟨fun _ => True, fun p => p = false, fun p => p = false, trivial,rfl,
    by decide,fun _ _ => trivial,fun _ _ h => h,fun _ => trivial⟩

/-- 相邻复现可以逐步偏移，不能保证远端近似。 -/
theorem drift (n : Nat) (h : 1 < n) :
    ∃ value : Nat → Nat, (∀ t, value t ≤ value (t+1) ∧ value (t+1) ≤ value t + 1) ∧
      value 0 + 1 < value n := by
  exact ⟨id,fun t => ⟨Nat.le_succ t,Nat.le_refl _⟩,h⟩

/-- 把细分条件误加到所有联系，会排除自然数时刻上的一切联系。 -/
theorem gaps (r : Nat → Nat → Prop) (middle : ∀ x z, r x z →
    ∃ y, x < y ∧ y < z ∧ r x y) : ∀ x z, ¬ r x z := by
  intro x z
  induction z using Nat.strongInductionOn with
  | ind z smaller =>
    intro hz
    obtain ⟨y,_,yz,hy⟩ := middle x z hz
    exact smaller y yz hy

/-- 来源有别仍可有相同的结构记号。 -/
theorem broadcast :
    ∃ origin : Bool → Bool, ∃ shape : Bool → Nat,
      (∀ i j, shape (origin i) = shape (origin j)) ∧ ¬ ∃ c, ∀ i, origin i = c := by
  refine ⟨id,fun _ => 1, fun _ _ => rfl,?_⟩
  rintro ⟨c,k⟩
  exact (by decide : true ≠ false) ((k true).trans (k false).symm)

/-- 同一证据、同一分母下计数。 -/
theorem joint (allThree onlyA rest : Nat) :
    allThree ≤ allThree + onlyA ∧ allThree + onlyA ≤ allThree + onlyA + rest := by
  omega

def atLeast {G : Type} (a b : G → Prop) := ∀ g, b g → a g

theorem painters {G : Type} (a b : G → Prop) :
    (¬ atLeast a b ∧ ¬ atLeast b a) ↔
      (∃ g, b g ∧ ¬ a g) ∧ (∃ g, a g ∧ ¬ b g) := by
  have witness : ∀ p q : G → Prop, ¬ atLeast p q ↔ ∃ g, q g ∧ ¬ p g := by
    intro p q
    constructor
    · intro no
      exact Classical.byContradiction (fun h =>
        no (fun g hq => Classical.byContradiction (fun hp => h ⟨g,hq,hp⟩)))
    · rintro ⟨g,hq,hp⟩ k
      exact hp (k g hq)
  rw [witness a b,witness b a]

theorem scale (p q : Nat) (high : p < q) :
    ∃ value : Bool → Bool → Nat,
      value true false < value true true ∧ value false true < value false false ∧
      (∀ w, value w true + value w false = p + q) := by
  refine ⟨fun w g => if g = w then q else p,high,high,?_⟩
  intro w
  cases w
  · exact rfl
  · exact Nat.add_comm _ _

theorem interference {D : Type} (technical order limit : D → Prop)
    (rule : ∀ x, ¬ technical x → limit x → order x)
    (x : D) (free : ¬ technical x) (peace : ¬ order x) : ¬ limit x :=
  fun h => peace (rule x free h)


/-- 四种格子中的计数。固定共同背景，获得两条相伴信息前后的分母有别。 -/
theorem givenTwo (both aOnly bcOnly neither : Nat) :
    (both + aOnly) * (both + bcOnly) < both * (both + aOnly + bcOnly + neither) ↔
      aOnly * bcOnly < both * neither := by
  simp only [Nat.add_mul,Nat.mul_add]
  rw [Nat.mul_comm aOnly both]
  omega


/-- false 取外否，或只在已指到对象后以相反断定为假。 -/
theorem failedUse {D : Type} (king wise : D → Prop)
    (empty : ∀ x, ¬ king x) :
    ¬ theAuthor king wise ∧ ¬ theAuthor king (fun x => ¬ wise x) := by
  have miss (p : D → Prop) : ¬ theAuthor king p := by
    rintro ⟨x,h,_⟩
    exact empty x ((h x).mpr rfl)
  exact ⟨miss _,miss _⟩

theorem recoveredUse {D : Type} (king wise : D → Prop)
    (a : D) (ok : ∀ x, king x ↔ x = a) :
    ¬ theAuthor king wise ↔ theAuthor king (fun x => ¬ wise x) := by
  refine ⟨fun n => ⟨a,ok,fun w => n ⟨a,ok,w⟩⟩,?_⟩
  rintro ⟨x,h,n⟩ ⟨y,k,w⟩
  exact n (((k x).mp ((h x).mpr rfl)).symm ▸ w)

/-- Analysis of Matter, 255. Pairing letters as in the surrounding prose.
    The printed antecedents are checked separately below. -/
theorem stimulus {D : Type} (S : D → D → Prop)
    (unique : ∀ a b c, S a b → S a c → b = c) (x x' y y' : D)
    (h : S x y) (g : S x' y') (d : y ≠ y') : x ≠ x' := by
  rintro rfl
  exact d (unique x _ _ h g)

theorem frown :
    ∃ S : Bool → Bool → Prop,
      (∀ a b c, S a b → S a c → b = c) ∧
      S true false ∧ S false false ∧ (true : Bool) ≠ false :=
  ⟨fun _ b => b = false, fun _ _ _ h g => h.trans g.symm,rfl,rfl,by decide⟩

/-- 〈论时间的经验〉第 227 页第 9 条、第 233 页 b–d。若现在之内有先后，早于其中一部分的仍可在现在。另须问哪些过去的事实际被记起。 -/
theorem pastAll :
    let now := fun x : Nat => x = 2 ∨ x = 3; let past := fun x => ∀ y, now y → x < y; let recalled := fun x : Nat => x = 0; (∀ x, recalled x → past x) ∧ (∃ x, past x ∧ ¬recalled x) ∧ ∃ x y, now x ∧ now y ∧ x < y ∧ ¬past x := by
  dsimp
  refine ⟨?_,⟨1,?_,by decide⟩,2,3,Or.inl rfl,Or.inr rfl,by decide,?_⟩
  · intro x h y k
    omega
  · intro y k
    omega
  · exact fun h => Nat.lt_irrefl 2 (h 2 (Or.inl rfl))

/-- 〈论时间的经验〉第 229–230 页。若有先后的两次全由同一批成员组成，仅用成员类无法同时保留这次先后和无自环的要求。 -/
theorem wholeReturn :
    ∀ (T E : Type) (atTime : T → E → Prop) (earlier : T → T → Prop), (∃ R : (E → Prop) → (E → Prop) → Prop, (∀ I, ¬R I I) ∧ ∀ s t, earlier s t → R (atTime s) (atTime t)) ↔ ∀ s t, earlier s t → ∃ x, ¬(atTime s x ↔ atTime t x) := by
  intro T E F B
  constructor
  · rintro ⟨R,i,h⟩ s t p
    apply Classical.byContradiction
    intro n
    have e : F s = F t := funext fun x => propext (Classical.byContradiction fun m => n ⟨x,m⟩)
    exact i (F t) (e ▸ h s t p : R (F t) (F t))
  · intro h
    refine ⟨fun u v => u ≠ v,fun _ p => p rfl,?_⟩
    intro s t p e
    obtain ⟨x,m⟩ := h s t p
    exact m (by rw [e])

end Read.Russell

namespace Scope.Russell
open Read.Russell

/-- 把各个备选情形的唯一作者都固定成实际作者。 -/
theorem altered_scott : ¬ (
    openQuestion (fun _ => theAuthor (wroteIn true) (fun a => true = a)) ∧ ¬ theAuthor (wroteIn true) (fun a => openQuestion (fun _ => true = a))) := by
  intro h
  exact h.1.2 h.1.1

/-- 先前的位置没有给定，仍要求一个中间位置和一项加速度唯一钉住所指定的末位置。 -/
theorem altered_twoTimes : ¬ (
    ∀ a u v w : Int, (law a u v w ↔ w = 2*v-u+a) ∧ (law a u v w ↔ u = 2*v-w+a) ∧ ∀ p q, law a p v q → q = w) := by
  intro h
  have bad := (h 0 0 0 0).2.2 (-1) 1 (by unfold law; decide)
  exact (by decide : (1 : Int) ≠ 0) bad

/-- 照 1927 年印本第 255 页连接字母，保留下文两对不等式。 -/
theorem altered_stimulus : ¬ (
    ∀ {D : Type} (S : D → D → Prop), (∀ a b c, S a b → S a c → b = c) → ∀ x x' y y', S x x' → S y y' → y ≠ y' → x ≠ x') := by
  intro h
  obtain ⟨S,k,a,b,d⟩ := frown
  exact h S k false false true false b a d rfl

end Scope.Russell
