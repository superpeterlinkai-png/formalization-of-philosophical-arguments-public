namespace Read.Wittgenstein

/-- Repeating a conjunct is not how to represent twice the brightness. -/
def hasDegree (level observation : Nat) := observation = level

theorem twice (n : Nat) (pos : 0 < n) :
    (∀ x, (hasDegree n x ∧ hasDegree n x) ↔ hasDegree n x) ∧
    (∃ x, hasDegree (2*n) x ∧ ¬ (hasDegree n x ∧ hasDegree n x)) ∧
    (∃ x, hasDegree n x ∧ hasDegree n x ∧ ¬ hasDegree (2*n) x) := by
  unfold hasDegree
  exact ⟨fun x => ⟨And.left,fun e => ⟨e,e⟩⟩,⟨2*n,rfl,by omega⟩,⟨n,rfl,rfl,by omega⟩⟩

inductive Shade where
  | red | blue | other
  deriving DecidableEq

def row (s : Shade) := (decide (s = .red), decide (s = .blue))

theorem rows (r b : Bool) :
    (∃ s, row s = (r,b)) ↔ ¬ (r = true ∧ b = true) := by
  constructor
  · rintro ⟨s,e⟩ ⟨rfl,rfl⟩
    cases s <;> contradiction
  · cases r <;> cases b
    · exact fun _ => ⟨.other,rfl⟩
    · exact fun _ => ⟨.blue,rfl⟩
    · exact fun _ => ⟨.red,rfl⟩
    · exact fun h => False.elim (h ⟨rfl,rfl⟩)

/-- Lecture on Ethics. The destination and the aim of reaching it in
    the shortest time fix what counts as the right way in this use. -/
def quickestWay {R : Type} (leadsThere : R → Prop) (time : R → Nat) (r : R) :=
  leadsThere r ∧ ∀ q, leadsThere q → time r ≤ time q

theorem routes {R : Type} (leadsThere : R → Prop) (time : R → Nat) (r : R) :
    quickestWay leadsThere time r ↔
    leadsThere r ∧ ¬ ∃ q, leadsThere q ∧ time q < time r := by
  constructor
  · rintro ⟨arrives, minimum⟩
    exact ⟨arrives, fun ⟨q, there, faster⟩ => Nat.not_lt_of_ge (minimum q there) faster⟩
  · rintro ⟨arrives, none⟩
    exact ⟨arrives, fun q there => Nat.le_of_not_lt (fun h => none ⟨q, there, h⟩)⟩

/-- A local consumer of tokens. The game specifies a separate item per successor. -/
def pack {A : Type} : Nat → List A → Option (List A)
  | 0,_ => some []
  | _+1,[] => none
  | n+1,x::xs => (pack n xs).map (fun rest => x::rest)

theorem slabs {A : Type} (n : Nat) (stock : List A) :
    (∃ items, pack n stock = some items ∧ items.length = n) ↔ n ≤ stock.length := by
  induction n generalizing stock with
  | zero => exact ⟨fun _ => Nat.zero_le _,fun _ => ⟨[],rfl,rfl⟩⟩
  | succ n ih =>
    cases stock with
    | nil => simp [pack]
    | cons x xs =>
      simp only [List.length_cons,Nat.succ_le_succ_iff,← ih]
      cases h : pack n xs with
      | none => simp [pack,h]
      | some ys => simp [pack,h]

inductive Tile where
  | R | S | G | W
  deriving DecidableEq

open Tile
def code := [R,R,S,G,G,G,R,W,W]
def grid (i j : Nat) := code.get? (i*3+j)
theorem squares :
    (List.range 3).map (fun i => (List.range 3).map (grid i)) =
      [[some R,some R,some S],[some G,some G,some G],[some R,some W,some W]] ∧
    grid 0 1 ≠ grid 1 0 := by decide

/-- An artificial family of three: each is missing just its own indexed feature. -/
def feature (i j : Fin 3) := i ≠ j

theorem family :
    (∀ i j, ∃ k, feature i k ∧ feature j k) ∧ ¬ (∃ k, ∀ i, feature i k) := by
  unfold feature
  constructor
  · intro i j
    by_cases a : i ≠ 0 ∧ j ≠ 0
    · exact ⟨0,a⟩
    by_cases b : i ≠ 1 ∧ j ≠ 1
    · exact ⟨1,b⟩
    exact ⟨2, by omega⟩
  · rintro ⟨k,h⟩
    exact h k rfl

/-- A continuation agreeing at every exercised step through 1000. -/
def next (x : Nat) := x + (x/1000 + 1)*2
def run : Nat → Nat
  | 0 => 0
  | n+1 => next (run n)

theorem pupil :
    (∀ n, n ≤ 500 → run n = 2*n) ∧
    (∀ k, k ≤ 250 → run (500 + k) = 1000 + 4*k) ∧ run 751 = 2006 := by
  have early (n : Nat) (hn : n ≤ 500) : run n = 2*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [run, next, ih (by omega)]
      omega
  have later (k : Nat) (hk : k ≤ 250) : run (500+k) = 1000 + 4*k := by
    induction k with
    | zero => exact early 500 (by decide)
    | succ k ih =>
      rw [← Nat.add_assoc,run,next,ih (by omega)]
      omega
  refine ⟨early,later,?_⟩
  have h : run 750 = 2000 := later 250 (by decide)
  rw [run,h]
  rfl

/-- Same diary, same blood-pressure forecasts, different alleged recognitions. -/
def reliable {D : Type} (record rise : D → Prop) := ∀ d, record d → rise d

theorem diary {D : Type} (record rise : D → Prop) (ok : reliable record rise)
    (entry : ∃ d, record d) :
    (∃ reidentified : D → Prop, ∀ d, record d → reidentified d ∧ rise d) ∧
    (∃ reidentified : D → Prop, ∀ d, record d → ¬ reidentified d ∧ rise d) ∧
    (∃ d, record d ∧ rise d) := by
  obtain ⟨day,e⟩ := entry
  exact ⟨⟨fun _ => True, fun d h => ⟨trivial,ok d h⟩⟩,
    ⟨fun _ => False, fun d h => ⟨id,ok d h⟩⟩, ⟨day,e,ok day e⟩⟩

/-- The proposed use is invariant under any change in the contents, including empty boxes. -/
theorem boxes {I B A Y : Type} (play : (I → Option B) → A → Y)
    (unchanged : ∀ u v a, play u a = play v a) :
    ∃ f : A → Y, (∀ u a, play u a = f a) ∧
      ∀ g : A → Y, (∀ u a, play u a = g a) → ∀ a, g a = f a := by
  let empty : I → Option B := fun _ => none
  exact ⟨play empty, fun u => unchanged u empty,fun _ h a => (h empty a).symm⟩

/-- Same stock in two stacks. One price follows the footprint, one the amount. -/
theorem wood (base height : Nat) (b : 0 < base) (h : 1 < height) :
    base * height = (base * height) * 1 ∧ base < base * height := by
  constructor
  · rw [Nat.mul_one]
  · have e := Nat.mul_lt_mul_of_pos_left h b
    simpa using e

def rect (rowsN : Nat) (across : Nat) := rowsN * across

theorem floorTiles :
    rect 15 18 = 270 ∧ rect 18 15 = 270 ∧
      ∃ width length, rect width length = 270 ∧ width ≠ 15 ∧ width ≠ 18 := by
  exact ⟨rfl,rfl,⟨10,27,by decide⟩⟩

/-- A report is a test of a colour when a shared code is held fixed. -/
theorem report :
    (∀ speak : Bool → Bool, (∀ x y, speak x = speak y → x = y) →
      ∀ r x y, speak x = r → speak y = r → x = y) ∧
    (∃ a b : Bool, id a = (!b) ∧ a ≠ b) := by
  exact ⟨fun _ key _ x y h k => key x y (h.trans k.symm),
    ⟨true,false,rfl,by decide⟩⟩


/-- 故意只收录占有什么书，复原不了它们的摆法。 -/
theorem shelf :
    ∃ left right : Bool → Nat, (∀ book, (left book < 2 ↔ right book < 2)) ∧
    left true < left false ∧ right false < right true := by
  refine ⟨fun b => if b then 0 else 1,fun b => if b then 1 else 0,?_,by decide,by decide⟩
  intro b
  cases b <;> decide

def distinction {W : Type} (p : W → Bool) (v w : W) := p v ≠ p w

theorem poles {W : Type} (p : W → Bool) (x y : W) :
    (distinction (fun w => !(p w)) x y ↔ distinction p x y) ∧
    p x ≠ !(p x) := by
  simp only [distinction]
  cases p x <;> cases p y <;> decide

/-- 能在每个给定的指派下按诸极选出一个极的函数。 -/
theorem discriminate {A W : Type} (p : A → W → Bool)
    (mix : (A → Bool) → Bool) (x y : W) :
    distinction (fun w => mix (fun i => p i w)) x y → ∃ i, distinction (p i) x y := by
  intro sep
  apply Classical.byContradiction
  intro no
  apply sep
  apply congrArg mix
  apply funext
  intro i
  exact Classical.byContradiction (fun ne => no ⟨i,ne⟩)

def twoPlaces {A : Type} (r : A → A → Prop) := ∃ x y, x ≠ y ∧ r x y

theorem diagonal {A : Type} (r : A → A → Prop) :
    (∃ x y, r x y) ↔ twoPlaces r ∨ ∃ x, r x x := by
  constructor
  · rintro ⟨x,y,k⟩
    by_cases eq : x = y
    · exact .inr ⟨x,eq.symm ▸ k⟩
    · exact .inl ⟨x,y,eq,k⟩
  · rintro (⟨x,y,_,k⟩|⟨x,k⟩)
    · exact ⟨x,y,k⟩
    · exact ⟨x,x,k⟩

theorem onePlace :
    (∃ x y : Unit, x = y) ∧ ¬ twoPlaces (fun x y : Unit => x = y) :=
  ⟨⟨(),(),rfl⟩,fun ⟨_,_,h,k⟩ => h k⟩

theorem noneOrJust {A : Type} (p : A → Prop) (a : A) :
    (∀ x, p x → x = a) ↔
    (((∃ x, p x) → p a) ∧ ¬ twoPlaces (fun x y => p x ∧ p y)) := by
  constructor
  · intro k
    exact ⟨fun ⟨x,h⟩ => k x h ▸ h,
      fun ⟨x,y,ne,h,j⟩ => ne ((k x h).trans (k y j).symm)⟩
  · rintro ⟨ifAny,one⟩ x h
    exact Classical.byContradiction (fun ne => one ⟨x,a,ne,h,ifAny ⟨x,h⟩⟩)

theorem exactlyOne {A : Type} (p : A → Prop) :
    (∃ a, p a ∧ ∀ b, p b → b = a) ↔
    ((∃ x, p x) ∧ ¬ twoPlaces (fun x y => p x ∧ p y)) := by
  constructor
  · rintro ⟨a,t,k⟩
    exact ⟨⟨a,t⟩, ((noneOrJust p a).mp k).2⟩
  · rintro ⟨⟨a,t⟩,k⟩
    exact ⟨a,t,(noneOrJust p a).mpr ⟨fun _ => t,k⟩⟩

theorem shared {D : Type} (a b : D) (diff : a ≠ b) :
    (∃ tests : (D → Prop) → Prop, (∃ f, tests f) ∧ ∀ f, tests f → (f a ↔ f b)) ∧
    ¬ (∀ f : D → Prop, f a ↔ f b) := by
  exact ⟨⟨fun f => ∀ x, f x,⟨fun _ => True,fun _ => trivial⟩,
      fun _ h => iff_of_true (h a) (h b)⟩,
    fun h => diff ((h (fun x => a = x)).mp rfl)⟩

/-- 四项的三种简化次序。词形索引 0 alt, 1 Altar, 2 Alter, 3 Altertum。 -/
def indexA (i : Nat) := [0,1,2,3].get? i
def indexF (i : Nat) := [0,2,3,1].get? i
def indexW (i : Nat) := [0,2,1,3].get? i

theorem dictionary :
    indexA 1 = some 1 ∧ indexF 1 = some 2 ∧ indexF 2 = some 3 ∧
    indexW 1 = some 2 ∧ indexW 2 = some 1 ∧ indexW 3 = some 3 ∧
    ¬ ∃ order : Nat → Option Nat, order 1 = some 1 ∧ order 1 = some 2 := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  rintro ⟨o,x,y⟩
  exact (by decide : some 1 ≠ some 2) (x.symm.trans y)

/-- 互改后相同的成绩可能覆盖每人截然不同的初稿。 -/
theorem school :
    ∃ correct fix : Bool → Bool → Bool,
      (∀ w i, (correct w i || fix w (!i)) = true) ∧
      (∀ i, correct true i ≠ correct false i) ∧
      (∀ w i, fix w i = correct w i) := by
  refine ⟨fun w i => w == i,fun w i => w == i,?_,?_,fun _ _ => rfl⟩
  · intro w i
    cases w <;> cases i <;> decide
  · intro i
    cases i <;> decide

/-- 看仪式以后总下雨，与仪式对天气有无差异是两问。 -/
theorem rain :
    ∃ wet : Bool → Nat → Prop, (∀ t, ∃ s, t < s ∧ wet true s) ∧
      (∀ s, wet true s ↔ wet false s) ∧ ¬ wet true 0 := by
  exact ⟨fun _ n => 0 < n,fun t => ⟨t+1,Nat.lt_succ_self _,Nat.zero_lt_succ _⟩,
    fun _ => Iff.rfl,Nat.lt_irrefl _⟩

/-- 辅助线按形状排列，未指定时间上的先后。 -/
theorem intermediates (n : Nat) (pos : 0 < n) :
    ∃ axes : Nat → Nat × Nat, axes 0 = (1,1) ∧ axes n = (n+1,1) ∧
      (∀ i, (axes (i+1)).1 = (axes i).1 + 1) ∧
      ∃ time : Bool → Nat → Nat, time true 0 < time true n ∧ time false n < time false 0 := by
  refine ⟨fun i => (i+1,1),rfl,rfl,fun _ => rfl,fun w i => if w then i else n-i,?_⟩
  simp
  omega

/-- 每次可以指定要逃开的一行。 -/
def evade (a : Nat → Nat → Bool) (i : Nat) := !(a i i)

theorem escape (a : Nat → Nat → Bool) :
    ∀ i, evade a i ≠ a i i ∧ evade a ≠ a i := by
  intro i
  have d : evade a i ≠ a i i := by
    unfold evade
    cases a i i <;> decide
  exact ⟨d,fun e => d (congrFun e i)⟩

theorem unfinished :
    ∃ a : Nat → Nat → Bool, (∀ i, evade a ≠ a i) ∧
      ∀ n, ∃ j, n ≤ j ∧ ∀ k, k < n → evade a k = a j k := by
  refine ⟨fun i k => decide (k < i),fun i => (escape _ i).2,fun n => ⟨n,Nat.le_refl _,?_⟩⟩
  intro k h
  simp [evade,h]

theorem visible {X Y : Type} (form : X → Y) (read : Y → X) :
    (∀ x, read (form x) = x) →
    (∀ x z, form x = form z → x = z) := by
  intro inverse x z eq
  exact (inverse x).symm.trans ((congrArg read eq).trans (inverse z))

/-- 允许同一信息由不同表达来传达。 -/
theorem phrase :
    ∃ content : Bool → Nat, ∃ recite : Bool → Bool,
      content true = content false ∧ recite true ≠ recite false ∧
      ¬ ∃ f : Nat → Bool, ∀ x, f (content x) = recite x := by
  refine ⟨fun _ => 0,id,rfl,by decide,?_⟩
  rintro ⟨f,k⟩
  exact (by decide : true ≠ false) ((k true).symm.trans (k false))

theorem signal :
    ∃ symptom intended : Bool → Bool, symptom true = symptom false ∧
      intended true ≠ intended false ∧
      ¬ ∃ test : Bool → Bool → Prop, ∀ w s, test (symptom w) s ↔ s = intended w := by
  refine ⟨fun _ => true,id,rfl,by decide,?_⟩
  rintro ⟨t,k⟩
  exact Bool.noConfusion ((k false true).mp ((k true true).mpr rfl) : true = false)

inductive Paint where
  | white | black | blue | grey
  deriving DecidableEq
open Paint

theorem sky :
    ∃ palette scene : Paint → Nat, palette blue < palette white ∧
    scene white < scene blue ∧ ¬ ∃ f : Nat → Nat,
      (∀ i j, i ≤ j → f i ≤ f j) ∧ (∀ c, scene c = f (palette c)) := by
  refine ⟨fun c => if c = white then 2 else 1, fun c => if c = blue then 2 else 1,
    by decide,by decide,?_⟩
  rintro ⟨f,g,h⟩
  have k := g 1 2 (by decide)
  have w : 1 = f 2 := h white
  have b : 2 = f 1 := h blue
  omega

def wash : Paint → Paint
  | blue => grey
  | c => c

theorem glass :
    (∀ c : Paint, c = white ∨ c = black → wash c = c) ∧
      (∀ c, wash c = white ∨ wash c = black ∨ wash c = grey) ∧
      (∃ c, wash c ≠ c) := by
  refine ⟨?_,?_,⟨blue,by decide⟩⟩
  · rintro _ (rfl|rfl) <;> rfl
  · intro c
    cases c <;> decide

theorem contextLevels (n : Nat) (bright : 0 < n) :
    ∃ w g sun shade : Nat, g < w ∧ shade < sun ∧ g * sun = w * shade ∧ g = n ∧ 0 < shade := by
  exact ⟨n+1,n,n+1,n,Nat.lt_succ_self _,Nat.lt_succ_self _, Nat.mul_comm _ _,rfl,bright⟩


/-- 允许同一场雨引出两次措辞相同的发声，仅有一次用于报告。 -/
theorem sleeping :
    ∃ wet says reports : Bool → Prop,
      (∀ w, wet w ↔ says w) ∧ wet true ∧ wet false ∧ reports true ∧ ¬ reports false ∧
      ¬ ∃ check : Prop → Prop → Prop, ∀ w, check (wet w) (says w) ↔ reports w := by
  refine ⟨fun _ => True,fun _ => True,fun w => w = true,fun _ => Iff.rfl,
    trivial,trivial,rfl,by decide,?_⟩
  rintro ⟨q,h⟩
  exact Bool.noConfusion ((h false).mp ((h true).mpr rfl) : false = true)

/-- Four spatial coordinates. Zero in the last place marks the original space. -/
abbrev Point4 := Int × Int × Int × Int
def turn4 (p : Point4) : Point4 := (p.1,p.2.1,-p.2.2.2,p.2.2.1)
def gap (x y : Int) := (x-y)*(x-y)
def distance4 (p q : Point4) :=
  gap p.1 q.1 + gap p.2.1 q.2.1 + (gap p.2.2.1 q.2.2.1 + gap p.2.2.2 q.2.2.2)

/-- 《逻辑哲学论》6.36111，德文第 178 页。线段的两端用圆圈和交叉标明。紧接着，作者请人设想在四维空间翻转手套。 -/
theorem glove :
    (∀ p q : Point4, distance4 (turn4 p) (turn4 q) = distance4 p q) ∧ (∀ x y z : Int, turn4 (turn4 (x,y,z,0)) = (x,y,-z,0) ∧ (z ≠ 0 → (turn4 (x,y,z,0)).2.2.2 ≠ 0)) := by
  constructor
  · intro p q
    have flip (x y : Int) : gap (-x) (-y) = gap x y := by
      unfold gap
      rw [show -x - -y = -(x-y) by omega, Int.neg_mul_neg]
    simp only [distance4,turn4,flip]
    rw [Int.add_comm (gap p.2.2.2 q.2.2.2)]
  · intro x y z
    exact ⟨rfl,id⟩

end Read.Wittgenstein

namespace Scope.Wittgenstein
open Read.Wittgenstein

/-- 把一千以后接写的几步都加四，延长到两千后的一步仍加四。 -/
theorem altered_pupil : ¬ (
    (∀ i, i ≤ 500 → run i = 2*i) ∧ (∀ j, j ≤ 250 → run (500+j) = 1000 + 4*j) ∧ run 751 = 2004) := by
  intro h
  exact (by decide : (2006 : Nat) ≠ 2004) (pupil.2.2.symm.trans h.2.2)

/-- 由记录总与血压上升相符，认定任何与记录相容的认对标记都只能是成功。 -/
theorem altered_diary : ¬ (
    ∀ {T : Type} (e b : T → Prop), reliable e b → (∃ i, e i) → (∀ r : T → Prop, ∀ i, e i → r i ∧ b i) ∧ (∃ r : T → Prop, ∀ i, e i → ¬ r i ∧ b i) ∧ ∃ i, e i ∧ b i) := by
  intro h
  have t := h (fun _ : Unit => True) (fun _ => True)
    (fun _ => id) ⟨(),trivial⟩
  exact (t.1 (fun _ => False) () trivial).1

end Scope.Wittgenstein
