import PhilosophyLean.FregeRussellBooks

namespace Recheck.Russell
open PhilosophyLean.Frege PhilosophyLean.Frege.Book PhilosophyLean.Russell.Book
universe u
variable {A : Type u}

namespace Peano

/-- Peano 1898 P002·5 and 1908 II §1 *1·3 quantify the step over members
of the test class. Russell I speaks of every number having the property. -/
def classInd (N : A → Prop) (z : A) (s : A → A) :=
  ∀ P : A → Prop, P z → (∀ x, P x → P (s x)) → ∀ x, N x → P x

def onNumbers (N : A → Prop) (z : A) (s : A → A) :=
  ∀ P : A → Prop, P z → (∀ x, N x → P x → P (s x)) → ∀ x, N x → P x

-- @2365 首项属于数域、数域对后继封闭时，两种归纳条款等值。|在较宽的传递条款上取数域与测试类的交。证明可直接构造。
theorem inductionScope (N : A → Prop) (z : A) (s : A → A) (h : N z)
    (closed : ∀ x, N x → N (s x)) :
    classInd N z s ↔ onNumbers N z s := by
  constructor
  · intro hi P h0 step x hx
    exact (hi (fun a => N a ∧ P a) ⟨h,h0⟩
      (fun a ha => ⟨closed a ha.1,step a ha.1 ha.2⟩) x hx).2
  · intro hi P h0 step
    exact hi P h0 (fun x _ => step x)

-- @2365 删去零，仍令后继为加一。按测试类中每一项来传递，除零属于数域外其余四条成立。只对数传递则归纳也失效。|皮亚诺 1908 年第 28 页第五个试验。测试类只收零即能看出差别。
theorem omitZero :
    let N := fun n : Nat => 0 < n
    ¬N 0 ∧ (∀ n, N n → N (n+1)) ∧
    (∀ n m, N n → N m → n+1 = m+1 → n = m) ∧
    (∀ n, N n → n+1 ≠ 0) ∧ classInd N 0 Nat.succ ∧ ¬onNumbers N 0 Nat.succ := by
  refine ⟨Nat.lt_irrefl 0,fun _ _ => Nat.succ_pos _,
    fun _ _ _ _ => Nat.succ.inj,fun n _ => Nat.succ_ne_zero n,?_,?_⟩
  · intro P h0 step n _
    exact Nat.rec h0 step n
  · intro hi
    exact Nat.succ_ne_zero 0 (hi (fun n => n = 0) rfl
      (fun _ pos e => False.elim (Nat.ne_of_gt pos e)) 1 (by decide))

-- @2365 零、一、二的域保留起点、后继单射、首项不在像中和两种归纳。只有后继封闭失败。|令二的后继仍取域外的三，故环境不能只用三元型。
theorem missingThree :
    let N := fun n : Nat => n < 3
    N 0 ∧ ¬(∀ n, N n → N (n+1)) ∧
    (∀ n m, N n → N m → n+1 = m+1 → n = m) ∧
    (∀ n, N n → n+1 ≠ 0) ∧ classInd N 0 Nat.succ ∧ onNumbers N 0 Nat.succ := by
  refine ⟨by decide,fun h => Nat.lt_irrefl 3 (h 2 (by decide)),
    fun _ _ _ _ => Nat.succ.inj,fun n _ => Nat.succ_ne_zero n,
    fun _ h0 step n _ => Nat.rec h0 step n,?_⟩
  intro P h0 step n hn
  induction n with
  | zero => exact h0
  | succ m ih =>
    have sm : m < 3 := Nat.lt_trans (Nat.lt_succ_self m) hn
    exact step m sm (ih sm)

/-- Peano 1898, p. 2. The components stand for n and i+n. -/
def next (p : Bool × Nat) := (p.1, p.2 + 1)

-- @2365 并排放两条自然进列，给定第一列的零。前四条成立，归纳失败。|1898 年所举 N₀ 与 i＋N₀。只用到两列不交和逐列取后继。
theorem addedCopy :
    let N := fun _ : Bool × Nat => True
    let z := (false,0)
    N z ∧ (∀ x, N x → N (next x)) ∧
    (∀ x y, N x → N y → next x = next y → x = y) ∧
    (∀ x, N x → next x ≠ z) ∧ ¬classInd N z next := by
  refine ⟨True.intro,fun _ h => h,?_,
    fun x _ e => Nat.succ_ne_zero x.2 (congrArg Prod.snd e),?_⟩
  · rintro ⟨x,m⟩ ⟨y,n⟩ _ _ h
    simpa [next] using h
  · intro hi
    exact (by decide : true ≠ false) (hi (fun x => x.1 = false) rfl
      (fun _ e => e) (true,0) True.intro)

def one (_ : Bool) := true

-- @2365 零、一、一、……用两项和常值后继实现。起点、封闭、不回到零、归纳均保留，后继不能消去。|把两次出现的一算同一项。若每个位置另算一项就失去这个反例。
theorem repeats :
    let N := fun _ : Bool => True
    N false ∧ (∀ x, N x → N (one x)) ∧
    ¬(∀ x y, N x → N y → one x = one y → x = y) ∧
    (∀ x, N x → one x ≠ false) ∧ classInd N false one := by
  refine ⟨True.intro,fun _ h => h,
    fun h => Bool.false_ne_true (h false true True.intro True.intro rfl),?_,?_⟩
  · intro _ _
    exact (by decide : true ≠ false)
  · intro P h step x _
    cases x
    · exact h
    · exact step false h

def tick (n : Nat) := if n = 23 then 0 else n+1

-- @2365 二十四小时按钟面循环，只破坏零不是后继这一条。|证明归纳时只走到给定时刻，未把钟面拉成一条不重复的无尽序列。
theorem clock :
    let N := fun n : Nat => n < 24
    N 0 ∧ (∀ x, N x → N (tick x)) ∧
    (∀ x y, N x → N y → tick x = tick y → x = y) ∧
    ¬(∀ x, N x → tick x ≠ 0) ∧ classInd N 0 tick := by
  refine ⟨by decide,?_,?_,fun h => h 23 (by decide) rfl,?_⟩
  · intro x hx
    change tick x < 24
    unfold tick
    split <;> omega
  · intro x y _ _ h
    unfold tick at h
    split at h <;> split at h <;> first | contradiction | omega
  · intro P h0 step n hn
    change n < 24 at hn
    induction n with
    | zero => exact h0
    | succ k ih =>
      have a := step k (ih (by omega))
      simpa [tick,show k ≠ 23 by omega] using a

-- @2365 数域只取零和二，后继仍为加一。零是数，数的后继相同便是同一个数，且数的后继不会是零。从零出发并要求性质在全域随取后继保持，能推出所有数都有该性质。若只要求以数为起点时保持，这条归纳就不成立。|这个反例保留零和后继的两条不相混条件，缺少数域的封闭。与删去零的例子分开。
theorem skipOne :
    let N := fun n : Nat => n = 0 ∨ n = 2
    N 0 ∧ (∀ n m, N n → N m → n+1 = m+1 → n = m) ∧ (∀ n, N n → n+1 ≠ 0) ∧
    classInd N 0 Nat.succ ∧ ¬onNumbers N 0 Nat.succ := by
  refine ⟨Or.inl rfl,fun _ _ _ _ => Nat.succ.inj,fun n _ => Nat.succ_ne_zero n,
    fun _ h0 step n _ => Nat.rec h0 step n,?_⟩
  intro hi
  have h := hi (fun n => n < 2) (by decide) (by intros; omega) 2 (Or.inr rfl)
  exact Nat.lt_irrefl 2 h

open Signed NewNumbers

/-- Nonnegative rational points in the model of bounded lower segments. -/
def nonnegativeRat (x : M) := ∃ p, magnitude p = x

-- @2365 用非负有理数和加一，只有归纳失败。|皮亚诺 1908 年第三例。在开下段模型里按值辨认分数，测试类收所有自然数的像，漏掉二分之一。
theorem half :
    nonnegativeRat 0 ∧ (∀ x, nonnegativeRat x → nonnegativeRat (x+1)) ∧
    (∀ x y, nonnegativeRat x → nonnegativeRat y → x+1 = y+1 → x = y) ∧
    (∀ x, nonnegativeRat x → x+1 ≠ 0) ∧
    ¬ classInd nonnegativeRat 0 (fun x => x+1) := by
  refine ⟨⟨(0,0),wholeNull⟩,?_,fun _ _ _ _ => cancel,?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact ⟨add p (1,0),(addChange p (1,0)).trans (congrArg (magnitude p + ·) wholeUnit)⟩
  · rintro _ ⟨p,rfl⟩ h
    rw [← wholeNull,← wholeUnit,whole,whole,← addChange,magnitudeEq] at h
    simp [add,den] at h
    omega
  · intro hi
    have h := hi (fun x => ∃ n, whole n = x) ⟨0,wholeNull⟩
      (by
        rintro _ ⟨k,rfl⟩
        exact ⟨k+1,(wholePlus k 1).symm.trans (congrArg (whole k + ·) wholeUnit)⟩)
      _ ⟨(1,1),rfl⟩
    obtain ⟨n,e⟩ := h
    simp [whole,magnitudeEq,den] at e
    omega

def evenSlot (n : Nat) := ∃ i, 2*i = n
def listed (P : Nat → Prop) := P ≠ evenSlot

-- @2365 把偶自然数当作数，后继取加二。偶数谓词本身不在所列类中。零是数，数的后继是数，数的后继相同则原数相同，且后继不为零。凡列出的类，若含零并对加二封闭，就含全部这样的数，且确有列出的类含零并对加二封闭。|第六例。这里改变「类」这个谓词，保留「是数」的解释。若论理系统已规定每个谓词都给一类，便不可照搬。
theorem omittedClass :
    ¬ listed evenSlot ∧
    evenSlot 0 ∧
    (∀ x, evenSlot x → evenSlot (x+2)) ∧
    (∀ P, listed P → P 0 → (∀ x, P x → P (x+2)) → ∀ x, evenSlot x → P x) ∧
    (∀ x y, evenSlot x → evenSlot y → x+2 = y+2 → x = y) ∧
    (∀ x, evenSlot x → x+2 ≠ 0) ∧
    (∃ P, listed P ∧ P 0 ∧ ∀ x, P x → P (x+2)) := by
  refine ⟨fun h => h rfl,⟨0,rfl⟩,?_,?_,fun _ _ _ _ => Nat.add_right_cancel,
    fun _ _ => Nat.succ_ne_zero _,⟨fun _ => True,?_,True.intro,fun _ h => h⟩⟩
  · rintro _ ⟨n,rfl⟩
    exact ⟨n+1,Nat.mul_succ 2 n⟩
  · rintro P _ h0 step _ ⟨n,rfl⟩
    induction n with
    | zero => exact h0
    | succ k ih =>
      rw [Nat.mul_succ]
      exact step _ ih
  · intro e
    obtain ⟨i,eq⟩ := (Iff.of_eq (congrFun e 1)).mp True.intro
    omega

-- @2365 在只从数传递的归纳下，若零不是数，数域只能是空的。反过来空数域满足这条归纳。|与罗素《数学的原理》§§120–121 对读。零外置时用单元素测试类，未用其他三条。
theorem mustBeEmpty (N : A → Prop) (z : A) (s : A → A) (h : ¬ N z) :
    onNumbers N z s ↔ ∀ x, ¬N x := by
  constructor
  · intro hi x hx
    have xz := hi (fun y => y = z) rfl
      (fun _ hy e => False.elim (h (e ▸ hy))) x hx
    exact h (xz ▸ hx)
  · exact fun none _ _ _ x hx => False.elim (none x hx)

-- @2365 任取正整数 k，只以小于 k 者作数域，后继仍加一，则恰好丢掉封闭。|皮亚诺 1899 年第二例 k＝10，罗素 §121 允许换界。须留意 k＝0 会连首项也排掉。
theorem shortList (k : Nat) (hk : 0 < k) :
    let N := fun x => x < k
    N 0 ∧ ¬(∀ x, N x → N (x+1)) ∧
    (∀ x y, N x → N y → x+1 = y+1 → x = y) ∧
    (∀ x, N x → x+1 ≠ 0) ∧ classInd N 0 Nat.succ ∧ onNumbers N 0 Nat.succ := by
  refine ⟨hk,?_,fun _ _ _ _ => Nat.succ.inj,fun x _ => Nat.succ_ne_zero x,
    fun _ h0 step n _ => Nat.rec h0 step n,?_⟩
  · intro h
    have p := h (k-1) (by omega)
    omega
  · intro P h0 step n hn
    induction n with
    | zero => exact h0
    | succ i ih =>
      have t := Nat.lt_trans (Nat.lt_succ_self i) hn
      exact step i t (ih t)

-- @2365 保留从零起的全体自然数，每次加二，则归纳失效，其余条件全成立。|1899 年第五例。若连数域也换成偶数，主库的步幅二进列说明五条一同恢复。
theorem stepTwo :
    let N := fun _ : Nat => True
    let s := fun n : Nat => n+2
    N 0 ∧ (∀ n, N n → N (s n)) ∧
    (∀ n m, N n → N m → s n = s m → n = m) ∧
    (∀ n, N n → s n ≠ 0) ∧ ¬classInd N 0 s ∧ ¬onNumbers N 0 s := by
  have no : ¬classInd (fun _ : Nat => True) 0 (fun n => n+2) := by
    intro hi
    have even := hi evenSlot ⟨0,rfl⟩ (by
      rintro _ ⟨i,rfl⟩
      exact ⟨i+1,Nat.mul_succ 2 i⟩) 1 True.intro
    obtain ⟨i,h⟩ := even
    omega
  exact ⟨True.intro,fun _ hx => hx,fun _ _ _ _ => Nat.add_right_cancel,
    fun _ _ => Nat.succ_ne_zero _,no,
    fun h => no (fun P p step => h P p (fun x _ => step x))⟩

def shift (H : Arithmetic A) (k : Nat) : Arithmetic A where
  first := H.term k
  numbers x := ∃ n, H.term (k+n) = x
  succ := H.succ
  start := ⟨0,rfl⟩
  closed := by
    rintro _ ⟨n,rfl⟩
    exact ⟨n+1,rfl⟩
  cancel := by
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact H.cancel _ _ (H.termNumber _) (H.termNumber _)
  firstMissed := by
    rintro _ ⟨i,rfl⟩ e
    have h := H.termInj (i:=k+i+1) (j:=k) e
    omega
  induction := by
    rintro P p step _ ⟨n,rfl⟩
    induction n with
    | zero => exact p
    | succ n ih => exact step _ ⟨n,rfl⟩ ih

-- @2365 任一进列去掉首项，保留后继，用下一项作新首项，又得到满足五条的系统。|罗素《数学的原理》§122 的做法。只删掉零而不改零的解释，结果不同。
theorem dropOne (H : Arithmetic A) (x : A) :
    (shift H 1).numbers x ↔ H.numbers x ∧ x ≠ H.first := by
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨H.termNumber _,fun e => by
      have d := H.termInj (j:=0) e
      omega⟩
  · rintro ⟨hx,ne⟩
    obtain ⟨i,rfl⟩ := H.termOnto x hx
    cases i with
    | zero => exact False.elim (ne rfl)
    | succ n => exact ⟨n,congrArg H.term (Nat.add_comm 1 n)⟩

-- @2365 只要给一个进列，背景里就能找出一列首项互异的进列，后继函数保持原样。|索引在现代自然数里。罗素自己指出，在要说明数的意义时仍得把「无穷多个」改写。
theorem many (H : Arithmetic A) :
    ∃ f : Nat → Arithmetic A, (∀ i, (f i).succ = H.succ) ∧
      ∀ i j, (f i).first = (f j).first → i = j :=
  ⟨shift H,fun _ => rfl,fun _ _ => H.termInj⟩

end Peano

namespace Heredity

def closed (P : Nat → Prop) := ∀ n, P n → P (n+1)
def containsTail (P : Nat → Prop) := ∃ k, ∀ n, k ≤ n → P n

-- @2373 补回校订本所记的不小于一千，该例对后继封闭。|只判断该实例，未据此认定概括句等值。
theorem emended : closed (fun n => 1000 ≤ n) :=
  fun n h => Nat.le_trans h (Nat.le_succ n)

-- @2373 把「等于零或至少为一百」看作自然数的性质。零有此性质，某一项起的整个尾段也有此性质，它却不随取后继而保持。|令它在零以及一百起的全体上成立。在零到一这一步断掉。
theorem loose :
    let P := fun n : Nat => n = 0 ∨ 100 ≤ n
    P 0 ∧ containsTail P ∧ ¬ closed P :=
  ⟨Or.inl rfl,⟨100,fun _ h => Or.inr h⟩,
    fun h => (by decide : ¬(1 = 0 ∨ 100 ≤ 1)) (h 0 (Or.inl rfl))⟩

-- @2373 自然数性质遗传，当且仅当它处处不成立或它的外延恰为一个含首项的尾段。|现代补足。把「恰为」改成「包含」或去掉空项都会失效。对任意后继系统不能径用自然数的序。
theorem tails (P : Nat → Prop) :
    closed P ↔ (∀ n, ¬P n) ∨ (∃ k, ∀ n, P n ↔ k ≤ n) := by
  constructor
  · intro h
    by_cases he : ∃ n, P n
    · obtain ⟨n,p⟩ := he
      obtain ⟨k,pk,minimal⟩ := ObjectModel.leastWitness (P := P) ⟨n,p⟩
      refine Or.inr ⟨k,fun m => ⟨minimal m,?_⟩⟩
      intro ge
      induction ge with
      | refl => exact pk
      | step _ ih => exact h _ ih
    · exact Or.inl (fun n hn => he ⟨n,hn⟩)
  · rintro (empty | ⟨k,h⟩) n pn
    · exact False.elim (empty n pn)
    · exact (h (n+1)).mpr (Nat.le_trans ((h n).mp pn) (Nat.le_succ n))

end Heredity

namespace Dyadic
abbrev Point := Bool × Nat

/-- First 1 read as positive and identified with the final 1 at the level of values. -/
def value (p : Point) : Point := if p.2 = 0 then (true,0) else p

def viaValues (a b : Point) := ∃ x y, value x = a ∧ value y = b ∧ dyadicStep x y

-- @2377 按印本，正八分之一也到不了负八分之一。|与主库的正向不达合用，得到两个方向都分开。
theorem reversePrint : ¬ancestorOf dyadicStep (true,3) (false,3) := by
  refine separatedBranches (x := (true,3)) (y := (false,3)) dyadicStep
    (fun z => z.1 = true) ?_ rfl (by decide)
  rintro x y hx (h|h)
  · exact False.elim (Bool.false_ne_true (h.1.symm.trans hx))
  · exact h.2.1

-- @2377 若照漏负号的电子本并按数值合并两个一，负八分之一仍到不了正八分之一。|负数且指数为正这一性质沿边保留。若按位置读，根本无需合并。
theorem sameAnswer : ¬ancestorOf viaValues (false,3) (true,3) := by
  refine separatedBranches (x := (false,3)) (y := (true,3)) viaValues
    (fun z => z.1 = false ∧ 0 < z.2) ?_ ⟨rfl,by decide⟩ (by decide)
  rintro _ _ ha ⟨x,y,rfl,rfl,e⟩
  by_cases hx : x.2 = 0
  · simp [value,hx] at ha
  · simp only [value,if_neg hx] at ha
    rcases e with e|e
    · have pos : 0 < y.2 := e.2.2.symm ▸ Nat.succ_pos x.2
      rw [value,if_neg (Nat.ne_of_gt pos)]
      exact ⟨e.2.1,pos⟩
    · exact False.elim (Bool.false_ne_true (ha.1.symm.trans e.1))

-- @2377 按这一数值合并读法，正八分之一反倒能到负八分之一。|六步穿过同一个正一。原书提出的单向试题不能识别这个转录错误。
theorem changedConverse : ancestorOf viaValues (true,3) (false,3) := by
  have up (i : Nat) : viaValues (true,i+1) (true,i) := by
    exact ⟨(true,i+1),(true,i),rfl,by cases i <;> rfl,Or.inr ⟨rfl,rfl,rfl⟩⟩
  have down (i : Nat) : viaValues (value (false,i)) (false,i+1) :=
    ⟨(false,i),(false,i+1),rfl,rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩
  refine ⟨Or.inl ⟨_,up 2⟩,?_⟩
  intro P s p
  have h : P (true,0) := s _ _ (s _ _ (s _ _ p (up 2)) (up 1)) (up 0)
  exact s _ _ (s _ _ (s _ _ h (down 0)) (down 1)) (down 2)

end Dyadic

namespace Line
open PhilosophyLean.Russell.Book.Orders
variable {B : A → A → A → Prop} {a b c d x y z : A}

-- @2392 若居间关系 B 满足所列六条公理，c 在 a 与 d 之间，b 在 a 与 c 之间，则 c 在 b 与 d 之间。|皮亚诺 1894 年第 59 页的推论。用中段比较排掉另两种情形。
theorem tighten (T : SixLaws B) (p : B a c d) (q : B a b c) : B b c d := by
  rcases T.inside p (T.inner p q) with e|h|h
  · exact False.elim (T.near (T.turn q) e.symm)
  · exact False.elim (clash T q h)
  · exact h

-- @2399 设介于关系满足所列各律。若 b 介于 a 和 c 之间，c 介于 b 和 d 之间，则 b 和 c 各自介于 a 和 d 之间。|用到第 5 条。这里不要求点间另有新点。
theorem splice (T : BetweenLaws B) (p : B a b c) (q : B b c d) : B a b d ∧ B a c d :=
  ⟨T.turn (T.extend (T.turn q) (T.turn p)),T.extend p q⟩

-- @2401 若居间关系 B 在交换两端时保持，则任取两点 a 和 b，按 B 定义的直线不因交换 a 和 b 而改变。|只要求介于关系允许交换两端，所生的方向尚未比较。
theorem swapAnchors (turn : ∀ {r s t}, B r s t → B t s r) (a b : A) :
    line B a b = line B b a := by
  have h {u v : A} : ∀ w, line B u v w → line B v u w := by
    rintro w ⟨_,p⟩
    cases p with
    | west p => exact ⟨4,.east p⟩
    | east p => exact ⟨0,.west p⟩
    | atA p => exact ⟨3,.atB p⟩
    | atB p => exact ⟨1,.atA p⟩
    | middle p => exact ⟨2,.middle (turn p)⟩
  exact funext (fun _ => propext ⟨h _,h _⟩)

-- @2401 两点之间若有第三点，可以用这个中间点替换第二点，整条线不变。|皮亚诺 1894 年第 61 页。由分段及相邻三项的接合证明，仍未假定一定能找到中间点。
theorem shorter (T : BetweenLaws B) (p : B a b c) : line B a c = line B a b := by
  funext x
  apply propext
  constructor
  · rintro ⟨_,h⟩
    cases h with
    | west e => exact ⟨0,.west (tighten T.toSixLaws e (T.turn p))⟩
    | atA e => exact ⟨1,.atA e⟩
    | middle e =>
      rcases T.inside e p with he|he|he
      · exact ⟨3,.atB he⟩
      · exact ⟨2,.middle he⟩
      · exact ⟨4,.east (T.turn (tighten T.toSixLaws (T.turn p) (T.turn he)))⟩
    | atB e => exact ⟨4,.east (e.symm ▸ p)⟩
    | east e => exact ⟨4,.east (T.inner e p)⟩
  · rintro ⟨_,h⟩
    cases h with
    | west e => exact ⟨0,.west (T.extend (T.turn p) e)⟩
    | atA e => exact ⟨1,.atA e⟩
    | middle e => exact ⟨2,.middle (T.inner p e)⟩
    | atB e => exact ⟨2,.middle (e.symm ▸ p)⟩
    | east e =>
      rcases T.ray e p with he|he|he
      · exact ⟨3,.atB he⟩
      · exact ⟨2,.middle (T.extend e he)⟩
      · exact ⟨4,.east (T.extend p he)⟩

-- @2401 若 B 满足居间公理，x 在由 a、b 定出的直线上且 x 不同于 a，则 a、b 和 a、x 所定出的直线相同。|两点在原来线上的相对方向没有限制。
theorem slide (T : BetweenLaws B) (ax : a ≠ x)
    (onLine : line B a b x) : line B a b = line B a x := by
  rcases onLine with ⟨_,h⟩
  cases h with
  | west h =>
    rw [swapAnchors (B := B) T.turn a b,← shorter T h,swapAnchors (B := B) T.turn b x,
      shorter T (T.turn h),swapAnchors (B := B) T.turn x a]
  | atA e => exact False.elim (ax e.symm)
  | middle h => exact shorter T h
  | atB e => rw [e]
  | east h => exact (shorter T h).symm

-- @2401 只用七条，直线上任意一对相异点都能重新定出整条线。|复原皮亚诺 1894 年第 61 页的断言。若去掉第 5 条，主库四点例表明这一步不再稳妥。
theorem anyPair (T : BetweenLaws B)
    (hx : line B a b x) (hy : line B a b y) (xy : x ≠ y) :
    line B a b = line B x y := by
  by_cases ax : a = x
  · subst x
    exact slide T xy hy
  · have e := (slide T ax hx).trans (swapAnchors (B := B) T.turn a x)
    exact e.trans (slide T xy (e ▸ hy))

def Relative (B : A → A → A → Prop) (a x y : A) (i j : Nat) :=
  (j = 0 → B x y a) ∧
  (2 ≤ i → B a x y) ∧
  (i = 0 → 2 ≤ j → B x a y)

-- @2398 若 B 满足居间公理，x、y 按同一对基点 a、b 分别在第 i、j 区，且 i<j 或同区内 x 居左，则 j=0 时 y 在 x 与 a 之间，i≥2 时 x 在 a 与 y 之间，i=0 且 j≥2 时 a 在 x 与 y 之间。|按五区的原定义逐区推出。a 本身为所取一点时三项条件均不触发。
theorem relativeTo (T : BetweenLaws B) {i j : Nat}
    (p : Zone B a b x i) (q : Zone B a b y j)
    (lt : i < j ∨ (i = j ∧ localLeft B a b i x y)) :
    Relative B a x y i j := by
  rcases lt with lt|⟨rfl,h⟩
  · cases p <;> cases q <;> try (exfalso; omega)
    all_goals simp [Relative]
    · rename_i u v
      exact T.turn (tighten T.toSixLaws u (T.turn v))
    · rename_i u v
      exact v.symm ▸ T.turn u
    · rename_i u v
      exact (outerSpan T u v).1
    · rename_i u v
      exact v.symm ▸ u
    · rename_i u v
      exact T.inner v u
    · rename_i u v
      exact u.symm ▸ v
  · cases p <;> simp [Relative]
    · exact h
    · rename_i u
      exact T.turn (tighten T.toSixLaws (T.turn u) (T.turn h))
    · exact False.elim h
    · rename_i u
      exact T.extend u h

-- @2398 若 B 满足居间公理，且定线的两点 a、b 不同，在这条线上 l 在 m 左边、m 在 r 左边，就有 m 在 l 和 r 之间。|将两对点相对 a 的位置拼接。第五条用于跨段。
theorem orderedTriple (T : BetweenLaws B) (ab : a ≠ b)
    {l m r : Subtype (line B a b)}
    (h : leftOf B a b l m) (g : leftOf B a b m r) :
    B l.val m.val r.val := by
  obtain ⟨i,j,u,v,e⟩ := h
  obtain ⟨j',k,v',w,f⟩ := g
  have jj := uniqueRegion T.toSixLaws ab v v'
  subst j'
  obtain ⟨p,q,s⟩ := relativeTo T u v e
  obtain ⟨t,d,cross⟩ := relativeTo T v w f
  have ij : i ≤ j := e.elim Nat.le_of_lt (fun d => Nat.le_of_eq d.1)
  have jk : j ≤ k := f.elim Nat.le_of_lt (fun d => Nat.le_of_eq d.1)
  rcases Nat.lt_trichotomy j 1 with lo|mid|hi
  · have hj : j = 0 := by omega
    rcases Nat.lt_trichotomy k 1 with small|eq|big
    · exact T.turn (tighten T.toSixLaws (T.turn (p hj)) (T.turn (t (by omega))))
    · subst k
      cases w with
      | atA hw => rw [hw]; exact p hj
    · exact (splice T (p hj) (cross hj big)).1
  · subst j
    have ii : i = 0 := by
      rcases e with h | ⟨h,k⟩
      · omega
      · subst i
        exact False.elim k
    have kk : 2 ≤ k := by
      rcases f with h | ⟨_,k⟩
      · exact h
      · exact False.elim k
    cases v with
    | atA hv =>
      rw [hv]
      exact (relativeTo T u w (Or.inl (show i < k by omega))).2.2 ii kk
  · rcases Nat.lt_trichotomy i 1 with small|eq|big
    · exact (splice T (s (by omega) hi) (d hi)).2
    · subst i
      cases u with
      | atA hu => rw [hu]; exact d hi
    · exact tighten T.toSixLaws (d hi) (q big)

-- @2398 对任意三个线上点，介于关系恰好是所生次序中先后夹住的两种方向。|一边由相邻位置推出。另一边排掉把 x 或 z 放在中间的排列。与只收回两起始点之间的开段有别。
theorem recoverAll (T : BetweenLaws B) (ab : a ≠ b) (l m r : Subtype (line B a b)) :
    B l.val m.val r.val ↔
      (leftOf B a b l m ∧ leftOf B a b m r) ∨
      (leftOf B a b r m ∧ leftOf B a b m l) := by
  have L := lineSerial T.toSixLaws ab
  have advance {x y z : Subtype (line B a b)}
      (h : B x.val y.val z.val) (p : leftOf B a b x y) : leftOf B a b y z := by
    have yz : y ≠ z := fun e => T.near (T.turn h) (congrArg Subtype.val e)
    have xz : x ≠ z := fun e => T.ends h (congrArg Subtype.val e)
    rcases L.connected y z yz with q|q
    · exact q
    · rcases L.connected x z xz with t|t
      · exact False.elim (clash T.toSixLaws h (orderedTriple T ab t q))
      · exact False.elim (clash T.toSixLaws (T.turn h) (orderedTriple T ab t p))
  constructor
  · intro h
    have lr : l ≠ m := fun e => T.near h (congrArg Subtype.val e.symm)
    rcases L.connected l m lr with p|p
    · exact Or.inl ⟨p,advance h p⟩
    · have mr : m ≠ r := fun e => T.near (T.turn h) (congrArg Subtype.val e)
      rcases L.connected m r mr with t|t
      · have d : l ≠ r := fun e => T.ends h (congrArg Subtype.val e)
        rcases L.connected l r d with q|q
        · exact False.elim (clash T.toSixLaws (T.turn h) (T.turn (orderedTriple T ab p q)))
        · exact False.elim (clash T.toSixLaws h (T.turn (orderedTriple T ab t q)))
      · exact Or.inr ⟨t,p⟩
  · rintro (⟨p,q⟩|⟨p,q⟩)
    · exact orderedTriple T ab p q
    · exact T.turn (orderedTriple T ab p q)

-- @2400 在六条之上，要求每次定向后，线上按序的任意三点都能读回原介于关系，正好等于补上第 5 条。|来回的必要性只需试取最外各一点和其中一个初始点。
theorem fifthExactly (T : SixLaws B) :
    BetweenLaws B ↔
      ∀ a b, a ≠ b → ∀ l m r : Subtype (line B a b),
        leftOf B a b l m → leftOf B a b m r → B l.val m.val r.val := by
  constructor
  · exact fun h _ _ dab _ _ _ => orderedTriple h dab
  · intro h
    refine ⟨T,?_⟩
    intro u a b v p q
    have ab : a ≠ b := T.near (T.turn p)
    let l : Subtype (line B a b) := ⟨u,0,.west (T.turn p)⟩
    let r : Subtype (line B a b) := ⟨v,4,.east q⟩
    exact h a b ab l (anchorB B a b) r
      ⟨0,3,.west (T.turn p),.atB rfl,Or.inl (by decide)⟩
      ⟨3,4,.atB rfl,.east q,Or.inl (by decide)⟩

end Line

namespace Circle
open PhilosophyLean.Russell.Book.Orders
variable {S : A → A → A → A → Prop} {a b c d e p x y z : A}

/-- Principles of Mathematics §§203–205. S a b c d means a,c separated by b,d.
Use a strict convention for a pair and restrict the three-way choice to distinct points. -/
structure Laws (S : A → A → A → A → Prop) : Prop where
  strict : ∀ {a b c d}, S a b c d → a ≠ c
  swap : ∀ {a b c d}, S a b c d → S b a d c
  rev : ∀ {a b c d}, S a b c d → S a d c b
  exclude : ∀ {a b c d}, S a b c d → ¬ S a c b d
  split : ∀ {a b c d}, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    S a b c d ∨ S a c d b ∨ S a d b c
  five : ∀ {a b c d e}, S a b c d → S a c d e → S a b d e

namespace Laws
-- @2395 分隔的四个点可将第一点转到末尾。|把交换两对与倒向各用一次。
theorem rot (t : Laws S) (h : S a b c d) : S b c d a := t.rev (t.swap h)

-- @2395 分隔的四个点可将末点转到开头。|上述两步交换次序。
theorem back (t : Laws S) (h : S a b c d) : S d a b c := t.swap (t.rev h)

-- @2395 若 S 满足分隔公理且 S(a,b,c,d) 成立，则 S(c,d,a,b) 也成立。|保留的仍是第一、三项与第二、四项分隔。
theorem half (t : Laws S) (h : S a b c d) : S c d a b := t.rot (t.rot h)

-- @2395 分隔式里相邻的两点也必须相异。|若重合，第 3 条会把同一判断排掉。对角两点相异另有明文假设。
theorem near (t : Laws S) (h : S a b c d) : b ≠ c := by
  rintro rfl
  exact t.exclude h h

-- @2395 设 S 满足分隔公理。若 a、b、c、d 以及 a、c、d、e 各成分隔式，则 a、b、d、e 和 a、b、c、e 以及 b、c、d、e 也各成分隔式。|§204 省去的中间推演。保留原排列，五种分别由两前提和三个结论给出。
theorem omit (t : Laws S) (l : S a b c d) (r : S a c d e) :
    S a b d e ∧ S a b c e ∧ S b c d e := by
  have h := t.five l r
  exact ⟨h,t.rev (t.five (t.rev r) (t.rev l)),t.half (t.five (t.half h) (t.back l))⟩

end Laws

abbrev Rest (p : A) := {x : A // x ≠ p}
def cut (S : A → A → A → A → Prop) (p : A) (x y z : Rest p) := S p x.val y.val z.val

-- @2395 若 S 满足分隔公理，固定一点 p 后，对 p 以外任意三个相异点 x、y、z，切开所得的三项关系至少在 (x,y,z)、(y,z,x)、(z,x,y) 之一成立。|这条先给出至少一种，排他性由紧接的推演取得。
theorem three (T : Laws S) {x y z : Rest p} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    cut S p x y z ∨ cut S p y z x ∨ cut S p z x y :=
  T.split (Ne.symm x.property) (Ne.symm y.property) (Ne.symm z.property)
    (fun h => xy (subEquality h)) (fun h => xz (subEquality h)) (fun h => yz (subEquality h))

-- @2395 从分隔式固定第一点，剩下三点的中项关系满足罗素七条。|这是一个剪开圆周的办法。区分点对内部相异与另外五条公理。尚未选定方向。
theorem openAt (T : Laws S) (p : A) : BetweenLaws (cut S p) where
  ends := fun h e => T.strict (T.rot h) (congrArg Subtype.val e)
  turn := fun h => T.rev h
  near := fun h e => T.near h (congrArg Subtype.val e.symm)
  extend := fun h q => T.five h q
  inner := fun h q => T.back (T.five (T.half (T.five (T.half h) (T.back q))) (T.rot h))
  inside := by
    intro a b x y h q
    by_cases d : x = y
    · exact Or.inl d
    have ax : a ≠ x := fun f => T.near h (congrArg Subtype.val f)
    have ay : a ≠ y := fun f => T.near q (congrArg Subtype.val f)
    rcases three T ax ay d with e|e|e
    · exact Or.inr (Or.inl e)
    · have r := T.rev e
      exact Or.inr (Or.inr (T.half (T.rev (T.five (T.rot (T.rev r)) (T.half (T.rev h))))))
    · exact False.elim (T.exclude q (T.rev (T.five (T.rev h) (T.rev e))))
  ray := by
    intro a b x y h q
    by_cases d : x = y
    · exact Or.inl d
    have ax : a ≠ x := fun f => T.strict (T.rot h) (congrArg Subtype.val f)
    have ay : a ≠ y := fun f => T.strict (T.rot q) (congrArg Subtype.val f)
    rcases three T ax ay d with e|e|e
    · exact Or.inr (Or.inl (T.half (T.rev (T.five (T.rot (T.rev h)) (T.half (T.rev e))))))
    · exact Or.inr (Or.inr (T.half (T.rev (T.five (T.rot (T.rev q)) (T.half e)))))
    · exact False.elim (T.exclude q (T.half (T.rev (T.five (T.rot h) (T.half e)))))

variable {D : Type u} {R : D → D → Prop} {i j k l : D}

/-- Read the four points from the chosen start, allowing rotation and reversal. -/
def order4 (R : D → D → Prop) (i j k l : D) := R i j ∧ R j k ∧ R k l

def round4 (R : D → D → Prop) (i j k l : D) :=
  order4 R i j k l ∨ order4 R j k l i ∨ order4 R k l i j ∨ order4 R l i j k ∨
  order4 R i l k j ∨ order4 R l k j i ∨ order4 R k j i l ∨ order4 R j i l k

-- @2395 只按四点从小到大、轮转及逆向来认的分隔不受起读位置影响。|把序列写下后，循环移动一次，八种排列只是改换所在格。
theorem rotate (h : round4 R j k l i) : round4 R i j k l := by
  unfold round4 at *
  rcases h with h|h|h|h|h|h|h|h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))

def front (R : D → D → Prop) (i j k l : D) := R i j ∧ R i k ∧ R i l

-- @2395 严格全序中任取四个互异的点，其中必有一个点先于其余三个。|逐对比较，未使用良序或选择。
theorem earliest (L : Serial R)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    front R i j k l ∨ front R j k l i ∨ front R k l i j ∨ front R l i j k := by
  rcases L.connected _ _ ij with a|a <;> rcases L.connected _ _ kl with b|b
  · rcases L.connected _ _ ik with c|c
    · exact Or.inl ⟨a,c,L.trans c b⟩
    · exact Or.inr (Or.inr (Or.inl ⟨b,c,L.trans c a⟩))
  · rcases L.connected _ _ il with c|c
    · exact Or.inl ⟨a,L.trans c b,c⟩
    · exact Or.inr (Or.inr (Or.inr ⟨c,L.trans c a,b⟩))
  · rcases L.connected _ _ jk with c|c
    · exact Or.inr (Or.inl ⟨c,L.trans c b,a⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨b,L.trans c a,c⟩))
  · rcases L.connected _ _ jl with c|c
    · exact Or.inr (Or.inl ⟨L.trans c b,c,a⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨L.trans c a,c,b⟩))

variable (f : D → A)

-- @2395 若 S 满足分隔公理、R 是严格全序且每组严格递增四项的像满足 S，给定四项 i、j、k、l 的像满足 S 且 i 最早，则四项按 R 构成圆周交错排列。|选定起点后，第三项必须在第二、第四项之间，否则与分隔的排他性冲突。
theorem fromFront (t : Laws S) (s : Serial R)
    (sound : ∀ a b c d, order4 R a b c d → S (f a) (f b) (f c) (f d))
    (h : S (f i) (f j) (f k) (f l)) (start : front R i j k l) :
    round4 R i j k l := by
  have jk : j ≠ k := fun e => t.near h (congrArg f e)
  have kl : k ≠ l := fun e => t.near (t.rev h) (congrArg f e.symm)
  have jl : j ≠ l := fun e => t.strict (t.rot h) (congrArg f e)
  obtain ⟨a,b,c⟩ := start
  rcases s.connected _ _ jk with d|d <;> rcases s.connected _ _ kl with g|g
  · exact Or.inl ⟨a,d,g⟩
  · rcases s.connected _ _ jl with e|e
    · exact False.elim (t.exclude (t.rev h) (t.rev (sound _ _ _ _ ⟨a,e,g⟩)))
    · exact False.elim (t.exclude h (t.rev (sound _ _ _ _ ⟨c,e,d⟩)))
  · rcases s.connected _ _ jl with e|e
    · exact False.elim (t.exclude h (sound _ _ _ _ ⟨b,d,e⟩))
    · exact False.elim (t.exclude (t.rev h) (sound _ _ _ _ ⟨b,g,e⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c,g,d⟩))))

-- @2395 设 S 满足分隔公理，R 是严格全序。若每组严格递增的四项经 f 映到满足 S 的四项，则任意四项的像满足 S，当且仅当原四项具备由 R 定出的八种圆周排列之一。|译回分隔式要准许转动次序和反过来读。单向兼容配上排他及对称条件才有这里的等价。
theorem exactOn (t : Laws S) (s : Serial R)
    (sound : ∀ a b c d, order4 R a b c d → S (f a) (f b) (f c) (f d)) (i j k l : D) :
    S (f i) (f j) (f k) (f l) ↔ round4 R i j k l := by
  constructor
  · intro h
    have ij : i ≠ j := fun e => t.near (t.back h) (congrArg f e)
    have ik : i ≠ k := fun e => t.strict h (congrArg f e)
    have il : i ≠ l := fun e => t.near (t.half h) (congrArg f e.symm)
    have jk : j ≠ k := fun e => t.near h (congrArg f e)
    have jl : j ≠ l := fun e => t.strict (t.rot h) (congrArg f e)
    have kl : k ≠ l := fun e => t.near (t.rev h) (congrArg f e.symm)
    rcases earliest s ij ik il jk jl kl with a|a|a|a
    · exact fromFront f t s sound h a
    · exact rotate (fromFront f t s sound (t.rot h) a)
    · exact rotate (rotate (fromFront f t s sound (t.half h) a))
    · exact rotate (rotate (rotate (fromFront f t s sound (t.back h) a)))
  · rintro (h|h|h|h|h|h|h|h)
    · exact sound _ _ _ _ h
    · exact t.back (sound _ _ _ _ h)
    · exact t.half (sound _ _ _ _ h)
    · exact t.rot (sound _ _ _ _ h)
    · exact t.rev (sound _ _ _ _ h)
    · exact t.rev (t.back (sound _ _ _ _ h))
    · exact t.rev (t.half (sound _ _ _ _ h))
    · exact t.rev (t.rot (sound _ _ _ _ h))

variable {b₀ c₀ : Rest p}

-- @2395 若分隔关系满足所列各律，固定起点 p，在其余各点中取两个异点，沿 p 切开后由这两个点生成的直线就含 p 以外的每一点。|一般直线七条未必使别处的点也在线上，此处还用了分隔三分。
theorem covers (t : Laws S) (h : b₀ ≠ c₀) (x : Rest p) :
    line (cut S p) b₀ c₀ x := by
  by_cases xb : x = b₀
  · exact ⟨1,.atA xb⟩
  by_cases xc : x = c₀
  · exact ⟨3,.atB xc⟩
  rcases three t h (Ne.symm xb) (Ne.symm xc) with e|e|e
  · exact ⟨4,.east e⟩
  · exact ⟨2,.middle (t.rev e)⟩
  · exact ⟨0,.west (t.rev e)⟩

abbrev LineAt (S : A → A → A → A → Prop) (p : A) (a b : Rest p) :=
  Subtype (line (cut S p) a b)

abbrev View (S : A → A → A → A → Prop) (p : A) (a b : Rest p) :=
  Option (LineAt S p a b)

def read : View S p b₀ c₀ → A
  | none => p
  | some x => x.val.val

def before : View S p b₀ c₀ → View S p b₀ c₀ → Prop
  | none, some _ => True
  | some x, some y => leftOf (cut S p) b₀ c₀ x y
  | _, _ => False

-- @2395 若 S 满足分隔公理，且在切点 p 之外另取两点 b₀、c₀ 彼此不同，则从剪开并将 p 放回开头所得的域读回原域的映射是单射也是满射。|用空位编码起点，其余编码只取与它相异的点。
theorem faithful (t : Laws S) (h : b₀ ≠ c₀) :
    (∀ x y : View S p b₀ c₀, read x = read y → x = y) ∧
    (∀ a, ∃ x : View S p b₀ c₀, read x = a) := by
  constructor
  · rintro (_|x) (_|y) e
    · rfl
    · exact False.elim (y.val.property e.symm)
    · exact False.elim (x.val.property e)
    · exact congrArg some (subEquality (subEquality e))
  · intro a
    by_cases e : a = p
    · exact ⟨none,e.symm⟩
    · exact ⟨some ⟨⟨a,e⟩,covers t h _⟩,rfl⟩

-- @2395 设分隔关系满足所列各律。固定起点 p，在余下各点中取两个异点定向，依五区的规则排序，把 p 放在最前，所得先后关系是严格全序。|三点必须预先指定。后两点的位置只规定其相对方向，不要求紧邻。
theorem ordered (t : Laws S) (h : b₀ ≠ c₀) :
    Serial (@before A S p b₀ c₀) := by
  have L := lineSerial (openAt t p).toSixLaws h
  constructor
  · rintro (_|x)
    · exact id
    · exact L.diverse x
  · rintro (_|x) (_|y) (_|z) e d <;> simp only [before] at e d ⊢ <;>
      first | contradiction | exact True.intro | exact L.trans e d
  · rintro (_|x) (_|y) e
    · exact False.elim (e rfl)
    · exact Or.inl True.intro
    · exact Or.inr True.intro
    · exact L.connected _ _ (fun d => e (congrArg some d))

-- @2395 任取四个位置，原分隔关系恰好等于三参照点所生的序给出的交错。|含起点时用三点介于，不含时用五项删一。复原分隔不依赖哪一处被指定为起点或哪个方向被选中。
theorem recover (t : Laws S) (h : b₀ ≠ c₀) (i j k l : View S p b₀ c₀) :
    S (read i) (read j) (read k) (read l) ↔ round4 before i j k l := by
  apply exactOn read t (ordered t h)
  rintro x y z w ⟨m,n,r⟩
  have line := openAt t p
  cases w with
  | none => cases z <;> exact False.elim r
  | some w =>
    cases z with
    | none => cases y <;> exact False.elim n
    | some z =>
      cases y with
      | none => cases x <;> exact False.elim m
      | some y =>
        have q := Line.orderedTriple line h (l:=y) (m:=z) (r:=w) n r
        cases x with
        | none => exact q
        | some x =>
          have v := Line.orderedTriple line h (l:=x) (m:=y) (r:=z) m n
          exact (t.omit v q).2.2

-- @2395 若不区别重合，把三分条件也套到四个同一点，立即同排他条件抵牾。|以有一点为前提。四点相异是解释公式时须标出的限定。
theorem coincident (t : Laws S) (x : A) :
    ¬ (S x x x x ∨ S x x x x ∨ S x x x x) := by
  rintro (h|h|h) <;> exact t.exclude h h

def sees (R : D → D → Prop) (i j k : D) :=
  (R i j ∧ R j k) ∨ (R j k ∧ R k i) ∨ (R k i ∧ R i j)

def direct (R : D → D → Prop) (i j k l : D) :=
  order4 R i j k l ∨ order4 R j k l i ∨ order4 R k l i j ∨ order4 R l i j k

-- @2395 设 R 为严格全序。从 i 看依次见到 j、k，同时从 i 看也依次见到 k、l，当且仅当 i、j、k、l 按 R 形成同向的四种轮转之一。|起点落在原序的哪一段不固定。
theorem together (s : Serial R) :
    sees R i j k ∧ sees R i k l ↔ direct R i j k l := by
  constructor
  · rintro ⟨(⟨a,b⟩|⟨a,b⟩|⟨a,b⟩),(⟨c,d⟩|⟨c,d⟩|⟨c,d⟩)⟩
    · exact Or.inl ⟨a,b,d⟩
    · exact False.elim (s.asymmetric _ _ (s.trans a b) (s.trans c d))
    · exact Or.inr (Or.inr (Or.inr ⟨c,a,b⟩))
    · exact False.elim (s.asymmetric _ _ b c)
    · exact Or.inr (Or.inl ⟨a,c,d⟩)
    · exact False.elim (s.asymmetric _ _ b d)
    · exact False.elim (s.asymmetric _ _ a c)
    · exact Or.inr (Or.inr (Or.inl ⟨c,d,b⟩))
    · exact False.elim (s.asymmetric _ _ a d)
  · rintro (⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩)
    · exact ⟨Or.inl ⟨a,b⟩,Or.inl ⟨s.trans a b,c⟩⟩
    · exact ⟨Or.inr (Or.inl ⟨a,s.trans b c⟩),Or.inr (Or.inl ⟨b,c⟩)⟩
    · exact ⟨Or.inr (Or.inr ⟨s.trans a b,c⟩),Or.inr (Or.inl ⟨a,b⟩)⟩
    · exact ⟨Or.inl ⟨b,c⟩,Or.inr (Or.inr ⟨a,s.trans b c⟩)⟩

-- @2395 从固定起点沿同一方向的先后关系可传递。|分四种起读位置检查。起点不需要是原序中的最小项。
theorem onward (s : Serial R) (h : sees R i j k) (g : sees R i k l) :
    sees R i j l := by
  rcases (together s).mp ⟨h,g⟩ with ⟨a,b,c⟩|⟨a,b,c⟩|⟨_,b,c⟩|⟨a,b,_⟩
  · exact Or.inl ⟨a,s.trans b c⟩
  · exact Or.inr (Or.inl ⟨s.trans a b,c⟩)
  · exact Or.inr (Or.inr ⟨b,c⟩)
  · exact Or.inr (Or.inr ⟨a,b⟩)

-- @2395 已选方向时，固定起点后不能同时先见 j 后见 k 和先见 k 后见 j。|这里的方向来自给定严格序。
theorem cannot (s : Serial R) (h : sees R i j k) (g : sees R i k j) : False := by
  rcases onward s h g with ⟨_,a⟩|⟨a,_⟩|⟨a,b⟩
  · exact s.diverse _ a
  · exact s.diverse _ a
  · exact s.asymmetric _ _ a b

-- @2395 若 R 是严格全序且三点 i、j、k 两两相异，则从 i 出发按给定的循环方向看，或先见 j 再见 k，或先见 k 再见 j。|六种线性排列归成两种定向。
theorem oneWay (s : Serial R) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    sees R i j k ∨ sees R i k j := by
  rcases s.connected _ _ ij with a|a <;> rcases s.connected _ _ ik with b|b
  · rcases s.connected _ _ jk with c|c
    · exact Or.inl (Or.inl ⟨a,c⟩)
    · exact Or.inr (Or.inl ⟨b,c⟩)
  · exact Or.inl (Or.inr (Or.inr ⟨b,a⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a,b⟩))
  · rcases s.connected _ _ jk with c|c
    · exact Or.inl (Or.inr (Or.inl ⟨c,b⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨c,a⟩))

-- @2395 若 R 是严格全序，则 i、j、k、l 满足四项分隔，当且仅当从 i 看依次见到 j、k 且见到 k、l，或依次见到 l、k 且见到 k、j。|可沿两个方向读，合起来是八种排列。
theorem eitherWay (s : Serial R) :
    round4 R i j k l ↔
      (sees R i j k ∧ sees R i k l) ∨ (sees R i l k ∧ sees R i k j) := by
  rw [together s, together s]
  simp only [direct,round4,or_assoc]

-- @2395 若 R 是严格全序，则由此序的四项交错排列所定义的圆周关系满足全部分隔公理。|§§203–204 的一个充分条件。若点少于四个，三分条件没有实例可试。
theorem produces (s : Serial R) : Laws (round4 R) where
  strict := by
    intro a b c d h eq
    subst c
    have no (x : D) : ¬ sees R a x a := by
      rintro (⟨k,l⟩|⟨_,l⟩|⟨l,_⟩)
      · exact s.asymmetric _ _ k l
      · exact s.diverse _ l
      · exact s.diverse _ l
    rcases (eitherWay s).mp h with p|p <;> exact no _ p.1
  rev := fun h => (eitherWay s).mpr ((eitherWay s).mp h).symm
  swap := fun h => rotate ((eitherWay s).mpr ((eitherWay s).mp h).symm)
  exclude := by
    intro a b c d h e
    rcases (eitherWay s).mp h with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
      rcases (eitherWay s).mp e with ⟨e1,e2⟩|⟨e1,e2⟩
    · exact cannot s h1 e1
    · exact cannot s (onward s h1 h2) e1
    · exact cannot s (onward s h1 h2) e2
    · exact cannot s h2 e2
  split := by
    intro a b c d ab ac ad bc bd cd
    rcases oneWay s ab ac bc with p|p
    · rcases oneWay s ac ad cd with r|r
      · exact Or.inl ((eitherWay s).mpr (Or.inl ⟨p,r⟩))
      · rcases oneWay s ab ad bd with q|q
        · exact Or.inr (Or.inl ((eitherWay s).mpr (Or.inr ⟨q,r⟩)))
        · exact Or.inr (Or.inr ((eitherWay s).mpr (Or.inl ⟨q,p⟩)))
    · rcases oneWay s ab ad bd with q|q
      · exact Or.inr (Or.inr ((eitherWay s).mpr (Or.inr ⟨p,q⟩)))
      · rcases oneWay s ac ad cd with r|r
        · exact Or.inr (Or.inl ((eitherWay s).mpr (Or.inl ⟨r,q⟩)))
        · exact Or.inl ((eitherWay s).mpr (Or.inr ⟨r,p⟩))
  five := by
    intro a b c d e h g
    apply (eitherWay s).mpr
    rcases (eitherWay s).mp h with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
      rcases (eitherWay s).mp g with ⟨g1,g2⟩|⟨g1,g2⟩
    · exact Or.inl ⟨onward s h1 h2,g2⟩
    · exact False.elim (cannot s h2 g2)
    · exact False.elim (cannot s h1 g1)
    · exact Or.inr ⟨g1,onward s h1 h2⟩

def sep (S : A → A → A → A → Prop) (a b c d : A) := S a c b d

-- @2395 把成对记法送回交错记法，两处的第五条在反转条件下等值。|§194 的 ab 与 cd 分隔，在 §203 须写成 acbd。按四个字母照抄会换掉配对。
theorem letterOrder (turn : ∀ a b c d, S a b c d → S a d c b) :
    (∀ a b c d e, sep S a b c d → sep S a c b e → sep S a c d e) ↔
    (∀ a b c d e, S a b c d → S a c d e → S a b d e) :=
  ⟨fun h a b c d e p q => h a c d b e (turn _ _ _ _ p) q,
    fun h a b c d e p q => h a d b c e (turn _ _ _ _ p) q⟩

-- @2395 把给定次序整个倒过来，四项交错完全不变。|只由所选读法推出，不用严格序前提。
theorem reversed (R : D → D → Prop) (i j k l : D) :
    round4 (fun a b => R b a) i j k l ↔ round4 R i j k l := by
  simp only [round4, order4]
  simp only [and_left_comm,and_comm,and_assoc,or_left_comm,or_comm,or_assoc]

-- @2395 令 0 到 3 依次为英国、苏伊士、新西兰、旧金山。按自然数顺序，英国与新西兰由另两地分隔，英国与苏伊士却不由另两地分隔。反序下前一分隔仍成立。从英国依次见到苏伊士、旧金山，在原序成立，在反序不成立。|用四个位置标记一次周游。反方向保持这一分隔，却改变从英国先到哪里。
theorem journey :
    let R := fun i j : Nat => i < j
    let Q := fun i j : Nat => j < i
    sep (round4 R) 0 2 1 3 ∧ ¬ sep (round4 R) 0 1 2 3 ∧
    sep (round4 Q) 0 2 1 3 ∧ sees R 0 1 3 ∧ ¬ sees Q 0 1 3 := by
  simp (config := { decide := true }) [sep,round4,order4,sees]

end Circle

namespace Predicates
open PhilosophyLean.Russell.Book.Kinds

/-- P x denotes the predicate attributed to x. Its extension may live on a
separate set D of possible bearers. Incompatibility means absence of a joint instance. -/
def apart {D : Type u} (P : A → D → Prop) (x y : A) := ¬∃ d, P x d ∧ P y d

-- @2408 对域 A 上任意对称且无自环的关系 R，都可给每个 x 配一个在 A×A 上的谓词 P(x)，使 (x,x) 满足 P(x)，并使 R(x,y) 成立当且仅当 P(x)、P(y) 没有共同实例。|把任意相容的一对作为一个可能的承载者。这里只按外延解释不相容。
theorem allSymmetric (R : A → A → Prop) (sym : ∀ x y, R x y → R y x)
    (none : ∀ x, ¬R x x) :
    ∃ P : A → A × A → Prop, (∀ x, P x (x,x)) ∧ ∀ x y, R x y ↔ apart P x y := by
  let P := fun x (d : A × A) => ¬R d.1 d.2 ∧ (x = d.1 ∨ x = d.2)
  refine ⟨P,fun x => ⟨none x,Or.inl rfl⟩,?_⟩
  intro x y
  constructor
  · rintro h ⟨d,⟨safe,(rfl|rfl)⟩,_,(rfl|rfl)⟩
    · exact none _ h
    · exact safe h
    · exact safe (sym _ _ h)
    · exact none _ h
  · intro dis
    exact Classical.byContradiction (fun nr =>
      dis ⟨(x,y),⟨nr,Or.inl rfl⟩,nr,Or.inr rfl⟩)

-- @2409 只由两谓词不能在同一项上成立来判断关系，必然得到对称关系。|即使任意扩展实例域也不能靠这一项判据表达有边的非对称关系。
theorem noDirection {D : Type u} (P : A → D → Prop) (x y : A) :
    apart P x y ↔ apart P y x :=
  ⟨fun h ⟨d,hy,hx⟩ => h ⟨d,hx,hy⟩,fun h ⟨d,hx,hy⟩ => h ⟨d,hy,hx⟩⟩

-- @2408 有限域全体到自身的单射满射。|复用主库归纳数的严格部分不等数性质。下条用来计算所需实例数目。
theorem coverFinite {k : Nat} (f : Fin k → Fin k)
    (inj : ∀ x y, f x = f y → x = y) (z : Fin k) : ∃ i, f i = z := by
  let U := fun _ : Fin k => True
  have full : numeral (Fin k) k U := by
    rw [initialFinite k k (Nat.le_refl _),classTest]
    apply congrArg numberExtension
    funext i
    exact propext ⟨fun _ => i.isLt,fun _ => True.intro⟩
  have h := (table U f (fun x y _ _ => inj x y)).2.2.2
  have rigid := inductiveRigid (numeralInductive (Fin k) k)
  have sim := rigid.1 U (entries U f) full (by
    exact equinumerousOfEqualNumberExtensions (equalNumberExtensions h).symm)
  obtain ⟨i,_,e⟩ := rigid.2 (entries U f) U sim full (fun _ _ => True.intro) z True.intro
  exact ⟨i,e⟩

/-- Split five objects into two blocks of sizes 2 and 3. Only distinct
members of the same block are incompatible. -/
def conflict (x y : Fin 5) := (x.val < 2 ↔ y.val < 2) ∧ x ≠ y

-- @2408 指定的五点冲突关系对称且无自环。若实例也限于这五点，就无法给各点配上谓词，使任意两点冲突恰好等于两谓词没有共同实例。|两组各二点、三点，组内异点不相容。跨组的六种相容各需不同见证。此处甚至没有要求每点满足分给自己的谓词。
theorem fiveObjects :
    (∀ x y, conflict x y → conflict y x) ∧ (∀ x, ¬conflict x x) ∧
    ¬∃ P : Fin 5 → Fin 5 → Prop, ∀ x y, conflict x y ↔ apart P x y := by
  refine ⟨fun x y h => ⟨h.1.symm,Ne.symm h.2⟩,fun _ h => h.2 rfl,?_⟩
  rintro ⟨P,test⟩
  let a := fun i : Fin 6 => (⟨i.val/3,by omega⟩ : Fin 5)
  let b := fun i : Fin 6 => (⟨2+i.val%3,by omega⟩ : Fin 5)
  have small (i) : (a i).val < 2 := by simp [a]; omega
  have big (i) : ¬ (b i).val < 2 := by simp [b]; omega
  have joint (i) : ∃ d, P (a i) d ∧ P (b i) d := by
    apply Classical.byContradiction
    intro bad
    exact big i (((test _ _).mpr bad).1.mp (small i))
  let pick := fun i => Classical.choose (joint i)
  have spec (i) : P (a i) (pick i) ∧ P (b i) (pick i) := Classical.choose_spec (joint i)
  have unique (i j) (eq : pick i = pick j) : i = j := by
    have p := spec i
    rw [eq] at p
    have aa : a i = a j := Classical.byContradiction (fun ne =>
      (test _ _).mp ⟨⟨fun _ => small j,fun _ => small i⟩,ne⟩ ⟨_,p.1,(spec j).1⟩)
    have bb : b i = b j := Classical.byContradiction (fun ne =>
      (test _ _).mp ⟨⟨fun h => False.elim (big i h),fun h => False.elim (big j h)⟩,ne⟩
        ⟨_,p.2,(spec j).2⟩)
    have ha : i.val/3 = j.val/3 := congrArg Fin.val aa
    have hb : 2+i.val%3 = 2+j.val%3 := congrArg Fin.val bb
    omega
  let up := fun i : Fin 5 => (⟨i.val,by omega⟩ : Fin 6)
  obtain ⟨i,e⟩ := coverFinite (fun i => pick (up i))
    (fun x y h => by
      have same := congrArg Fin.val (unique (up x) (up y) h)
      exact Fin.ext same) (pick 5)
  have g : i.val = 5 := congrArg Fin.val (unique (up i) 5 e)
  omega

-- @2417 如果兄弟关系总把给定亲子关系带到另一个孩子身上，先亲子后兄弟所得恰是亲子关系的充要条件是每个孩子都有同一亲长的兄弟作见证。|换正第 48 页的次序后仍缺存在条件。这里「兄弟」从兄弟指向其同胞。
theorem family (parent brother : A → A → Prop)
    (share : ∀ x y z, parent x y → brother y z → parent x z) :
    product parent brother = parent ↔
    ∀ x z, parent x z → ∃ y, parent x y ∧ brother y z := by
  constructor
  · intro e x z h
    exact (Iff.of_eq (congrFun (congrFun e x) z)).mpr h
  · intro existsBrother
    funext x z
    apply propext
    exact ⟨fun ⟨y,h,k⟩ => share x y z h k,existsBrother x z⟩

-- @2417 若只给一个亲子对，没有兄弟边，两种次序的积都空，亲子关系却不空。|只把两个亲属名对调还不能使关于亲子关系的等式普遍成立。
theorem onlyChild :
    let p := fun x y : Bool => x = false ∧ y = true
    let b := fun _ _ : Bool => False
    product p b = b ∧ product b p = b ∧ p ≠ b := by
  refine ⟨?_,?_,fun e => (Iff.of_eq (congrFun (congrFun e false) true)).mp ⟨rfl,rfl⟩⟩
  · funext x y
    apply propext
    exact ⟨fun ⟨_,_,h⟩ => h,False.elim⟩
  · funext x y
    apply propext
    exact ⟨fun ⟨_,h,_⟩ => h,False.elim⟩

end Predicates

namespace Maps
open PhilosophyLean.Russell.Book.Likeness PhilosophyLean.Russell.Book.Infinite
universe v w x
variable {B : Type v} {C : Type w} {D : Type x}
variable {P : A → A → Prop} {Q : B → B → Prop}

/-- Each variable can name a member. This includes open formulas. -/
def Carries (P : A → A → Prop) (Q : B → B → Prop) (f : A → B) :=
  ∀ (p : SentencePart) (e : Nat → A), readAs P e p → readAs Q (f ∘ e) p

-- @2436 对固定的满射，所有带赋值的式子都向前保真，当且仅当映射单射且逐对保持和反映关系。|必要方向只用关系原子、它的否定和不等式。未从无自由变元的句子推出同构。
theorem allFormulas (f : A → B) (onto : Onto f) :
    Carries P Q f ↔ Inj f ∧ ∀ i j, P i j ↔ Q (f i) (f j) := by
  constructor
  · intro h
    let env (i j : A) := bindAt i (fun _ => j)
    constructor
    · intro i j e
      exact Classical.byContradiction fun ne =>
        h (.neg (.same 0 1)) (env i j) ne e
    · intro i j
      exact ⟨h (.edge 0 1) (env i j),fun q => Classical.byContradiction fun np =>
        h (.neg (.edge 0 1)) (env i j) np q⟩
  · rintro ⟨inj,align⟩ p e
    let link : Correlator P Q := ⟨f,fun h => inj h,onto,align⟩
    exact (translation link p e).mp

-- @2454 已给左边的关系，右边的关系可随意挑选。能使两个全底域同构，恰须底域等势。|构造取左边各有向对的像。若右边已有待考察的物理关系，这个量词次序不适用。
theorem freeRelation (P : A → A → Prop) (B : Type v) :
    (∃ Q : B → B → Prop, Nonempty (Correlator P Q)) ↔ Same A B := by
  constructor
  · rintro ⟨_,⟨m⟩⟩
    exact ⟨m.map,fun _ _ h => m.inj h,m.onto⟩
  · rintro ⟨f,inj,onto⟩
    refine ⟨fun b c => ∃ i j, f i = b ∧ f j = c ∧ P i j,⟨f,fun h => inj h,onto,?_⟩⟩
    intro i j
    constructor
    · exact fun p => ⟨i,j,rfl,rfl,p⟩
    · rintro ⟨k,l,h,g,p⟩
      cases inj h
      cases inj g
      exact p

-- @2454 只要求罗素意义下的相似时，右边有地方单射地容下左边每个参关系项便够了，反过来也必要。|允许右边未被用到的项保持孤立。左边的关系域也可以为空。
theorem freeField (P : A → A → Prop) (B : Type v) :
    (∃ Q : B → B → Prop, Like P Q) ↔ ∃ f : Subtype (inField P) → B, Inj f := by
  constructor
  · rintro ⟨Q,h⟩
    obtain ⟨m⟩ := fieldBridge.mp h
    exact ⟨fun a => (m.map a).val,fun _ _ e => m.inj (subEquality e)⟩
  · rintro ⟨f,inj⟩
    let T := fun a b => ∃ h : inField P a, f ⟨a,h⟩ = b
    let R := fun b c => ∃ i j, T i b ∧ T j c ∧ P i j
    have left : OneMany T := by
      rintro i j b ⟨h,e⟩ ⟨k,g⟩
      exact congrArg Subtype.val (inj (e.trans g.symm))
    refine ⟨R,T,figureOne.mpr ⟨⟨⟨left,?_⟩,?_,?_⟩,pairTest.mpr ?_⟩⟩
    · rintro _ _ _ ⟨_,e⟩ ⟨_,g⟩
      exact e.symm.trans g
    · exact fun _ => ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨_,h,rfl⟩⟩
    · intro b
      constructor
      · rintro ⟨i,h,rfl⟩
        have sing : T i (f ⟨i,h⟩) := ⟨h,rfl⟩
        rcases h with ⟨j,p⟩|⟨j,p⟩
        · exact Or.inl ⟨_,i,j,sing,⟨Or.inr ⟨i,p⟩,rfl⟩,p⟩
        · exact Or.inr ⟨_,j,i,⟨Or.inl ⟨i,p⟩,rfl⟩,sing,p⟩
      · rintro (⟨_,i,_,u,_,_⟩|⟨_,_,j,_,v,_⟩)
        · exact ⟨i,u⟩
        · exact ⟨j,v⟩
    · intro i j b c ib jc
      constructor
      · exact fun p => ⟨i,j,ib,jc,p⟩
      · rintro ⟨k,l,kb,lc,p⟩
        cases left kb ib
        cases left lc jc
        exact p

-- @2445 两对相似关系先分别限到实际关系域，再作有向和，两和有全底域同构。|两边类型可不同。和中允许保留因另一块为空而没有跨块箭头的情形。
theorem fieldSum {R : C → C → Prop} {S : D → D → Prop}
    (h : Like P R) (k : Like Q S) :
    Nonempty (Correlator (join True (onField P) (onField Q))
      (join True (onField R) (onField S))) := by
  obtain ⟨f⟩ := fieldBridge.mp h
  obtain ⟨g⟩ := fieldBridge.mp k
  exact ⟨mappedJoin f g⟩

-- @2441 若关系 P 无自环，则对每个属于 P 的关系场的 i，都还有一个也在该场内且异于 i 的 j。|这解释了单项系列为什么需要指定载体。只使用非自返性。
theorem noSingleton (asym : ∀ i, ¬ P i i) {i : A} (h : inField P i) :
    ∃ j, inField P j ∧ j ≠ i := by
  rcases h with ⟨j,h⟩|⟨j,h⟩
  · exact ⟨j,Or.inr ⟨i,h⟩,fun e => asym i (e ▸ h)⟩
  · exact ⟨j,Or.inl ⟨i,h⟩,fun e => asym i (e ▸ h)⟩

def blank (A : Type u) (_ _ : A) := False

-- @2445 若把新箭头从整个背景连到另一块，左块的一项和两项空关系本来相似，各加一项后却不再相似。|随意保留旧孤立点会使它们参与关系，不能照搬按关系域给的加法。
theorem joiningIsolated :
    Like (blank Unit) (blank Bool) ∧
      ¬ Like (join True (blank Unit) (blank Unit)) (join True (blank Bool) (blank Unit)) := by
  refine ⟨isolatedMatter.1,fun h => ?_⟩
  have full (A : Type) (i : A) : ∀ z, inField (join True (blank A) (blank Unit)) z := by
    rintro (z|z)
    · exact Or.inl ⟨.inr (),True.intro⟩
    · exact Or.inr ⟨.inl i,True.intro⟩
  have one : Serial (blank Unit) :=
    ⟨fun _ => id,fun h _ => h,fun _ _ ne => False.elim (ne rfl)⟩
  obtain ⟨f⟩ := fieldBridge.mp h
  have t := (((fullLift (full Unit ())).compose f).compose (fullLift (full Bool true)).reverse).transfer
    (orderedSum one one)
  exact (t.connected (.inl true) (.inl false) (by intro e; cases e)).elim id id

def Agrees (U R Q : B → B → Prop) := ∀ i j, U i j → (R i j ↔ Q i j)

-- @2454 若指定一批有序对 U 的真值，存在满足记录又同构的关系，恰当存在一套双射在这些位置上已符合记录。|其余对仍可依同构填写。只固定观测范围，未解答人怎样认识外界。
theorem withRecord (P : A → A → Prop) (U R : B → B → Prop) :
    (∃ Q, Agrees U R Q ∧ Nonempty (Correlator P Q)) ↔
      ∃ f : A → B, Inj f ∧ Onto f ∧ ∀ i j, U (f i) (f j) → (R (f i) (f j) ↔ P i j) := by
  constructor
  · rintro ⟨_,agree,⟨m⟩⟩
    exact ⟨m.map,fun _ _ e => m.inj e,m.onto,
      fun i j h => (agree _ _ h).trans (m.respects i j).symm⟩
  · rintro ⟨f,inj,onto,align⟩
    let R' := fun b c => ∃ i j, f i = b ∧ f j = c ∧ P i j
    have edges : ∀ i j, P i j ↔ R' (f i) (f j) := by
      intro i j
      constructor
      · exact fun p => ⟨i,j,rfl,rfl,p⟩
      · rintro ⟨k,l,h,g,p⟩
        cases inj h
        cases inj g
        exact p
    refine ⟨R',?_,⟨f,fun e => inj e,onto,edges⟩⟩
    intro a b
    obtain ⟨i,rfl⟩ := onto a
    obtain ⟨j,rfl⟩ := onto b
    exact fun h => (align i j h).trans (edges i j)

/-- Newman's a, α, β, γ are numbered 0 through 3. -/
def star (a b : Fin 4) := a = 0 ∧ b ≠ 0
def latin (a : Fin 4) : Bool := decide (a = 0)
def different (a b : Fin 4) := latin a ≠ latin b

-- @2454 纽曼的四个名字中，异字母表恰好给出星形图的无向边。若照式一只从 a 连出去，纵使改名也不可能同构。|1928 年论文第 145–146 页。图一没有箭头，式一却指定两端的次序。保留两种读法。
theorem twoAlphabets :
    (∀ a b, different a b ↔ (star a b ∨ star b a)) ∧ ¬ Like star different := by
  have all : ∀ i, inField star i := by
    intro i
    by_cases e : i = 0
    · exact Or.inl ⟨1,e,by decide⟩
    · exact Or.inr ⟨0,rfl,e⟩
  constructor
  · unfold different star latin
    decide
  · intro h
    obtain ⟨f⟩ := fieldBridge.mp h
    let a : Subtype (inField star) := ⟨0,all 0⟩
    let b : Subtype (inField star) := ⟨1,all 1⟩
    have t : different (f.map a).val (f.map b).val := (f.respects a b).mp (show star 0 1 from ⟨rfl,by decide⟩)
    have g : star 1 0 := (f.respects b a).mpr (Ne.symm t)
    exact g.2 rfl

-- @2454 要求目标全体恰为关系域，能赋予它与 P 相似的关系，当且仅当它同 P 的实际关系域等势。|纽曼第 140 页明写 with A as field。这里验一个二元谓词，容许按配对指定关系的外延。
theorem wholeField (P : A → A → Prop) (B : Type v) :
    (∃ Q : B → B → Prop, (∀ b, inField Q b) ∧ Like P Q) ↔ Same (Subtype (inField P)) B := by
  rw [← freeRelation (onField P) B]
  constructor
  · rintro ⟨Q,h,k⟩
    obtain ⟨m⟩ := fieldBridge.mp k
    exact ⟨Q,⟨m.compose (fullLift h).reverse⟩⟩
  · rintro ⟨Q,⟨m⟩⟩
    have h : ∀ b, inField Q b := by
      intro b
      obtain ⟨⟨a,h⟩,rfl⟩ := m.onto b
      rcases h with ⟨c,g⟩ | ⟨c,g⟩
      · let t : Subtype (inField P) := ⟨c,Or.inr ⟨_,g⟩⟩
        exact Or.inl ⟨m.map t,(m.respects _ _).mp g⟩
      · let t : Subtype (inField P) := ⟨c,Or.inl ⟨_,g⟩⟩
        exact Or.inr ⟨m.map t,(m.respects _ _).mp g⟩
    exact ⟨Q,h,fieldBridge.mpr ⟨m.compose (fullLift h)⟩⟩

-- 只从句法中去掉同一号，不删否定、合取或任意全称量词。
def withoutSame : SentencePart → Prop
  | .same _ _ => False
  | .edge _ _ => True
  | .neg p => withoutSame p
  | .both p q => withoutSame p ∧ withoutSame q
  | .every p => withoutSame p

def Stable (P : A → A → Prop) (f : A → B) :=
  ∀ a b c d, f a = f c → f b = f d → (P a b ↔ P c d)

-- @2454 要在记录 f 上读回关系 P，恰须两端各自记录相同的两对，总给出同一判断。|f 可把多项合一。目标域中未实际取得的记录不受限制。
theorem descends (P : A → A → Prop) (f : A → B) :
    (∃ Q : B → B → Prop, ∀ a b, P a b ↔ Q (f a) (f b)) ↔ Stable P f := by
  constructor
  · rintro ⟨Q,h⟩ a b c d i j
    rw [h,h,i,j]
  · intro k
    refine ⟨fun x y => ∃ a b, f a = x ∧ f b = y ∧ P a b,?_⟩
    intro a b
    constructor
    · exact fun p => ⟨_,_,rfl,rfl,p⟩
    · rintro ⟨i,j,e,g,p⟩
      exact (k _ _ _ _ e g).mp p

-- @2454 把各项映到全部实际取得的记录，假定关系实例双向相合。未写同一号的每个式子，按相应赋值保真也保假。|这是一种具体的半相似读法，正反都用到关系条件，量词用到满射。未说任一观测都有这一性质。
theorem coarseTranslation (f : A → B) (onto : Onto f)
    (h : ∀ i j, P i j ↔ Q (f i) (f j)) (p : SentencePart) (b : withoutSame p) (e : Nat → A) :
    readAs P e p ↔ readAs Q (f ∘ e) p := by
  induction p generalizing e with
  | edge i j => exact h _ _
  | same i j => exact False.elim b
  | neg p ih => exact not_congr (ih b e)
  | both p q ih jh => exact and_congr (ih b.1 e) (jh b.2 e)
  | every p ih =>
    have step (x : A) : readAs P (bindAt x e) p ↔ readAs Q (bindAt (f x) (f ∘ e)) p := by
      have same : f ∘ bindAt x e = bindAt (f x) (f ∘ e) := by
        funext i
        cases i <;> rfl
      rw [ih b,same]
    constructor
    · intro r y
      obtain ⟨x,rfl⟩ := onto y
      exact (step x).mp (r x)
    · exact fun r x => (step x).mpr (r (f x))

-- @2454 对满射，所有不含同一号的式子能向前传，恰当关系在各对上双向一致。|必要性只需检验关系原子及否定。允许全称量词与自由变量，仍不强迫单射。
theorem withoutEquality (f : A → B) (onto : Onto f) :
    (∀ (p : SentencePart), withoutSame p → ∀ e, readAs P e p → readAs Q (f ∘ e) p) ↔
      ∀ i j, P i j ↔ Q (f i) (f j) := by
  constructor
  · intro h i j
    let e := bindAt i (fun _ => j)
    exact ⟨h (.edge 0 1) True.intro e,fun g => Classical.byContradiction fun n =>
      h (.neg (.edge 0 1)) True.intro e n g⟩
  · exact fun h p b e => (coarseTranslation f onto h p b e).mp

def atMostOne := SentencePart.every (.every (.same 0 1))

-- @2454 把两项都映到唯一项。即使所有有序对的关系都成立，闭句「至多一项」在两边仍有不同的真值。|原子关系及其否定在两边一致。结论只保证这套语言里确有受损的式子。
theorem collapsed :
    let P := fun _ _ : Bool => True
    let Q := fun _ _ : Unit => True
    let f := fun _ : Bool => ()
    Onto f ∧ (∀ i j, P i j ↔ Q (f i) (f j)) ∧
      ∀ e, ¬ readAs P e atMostOne ∧ readAs Q (f ∘ e) atMostOne := by
  refine ⟨fun _ => ⟨true,rfl⟩,fun _ _ => Iff.rfl,?_⟩
  intro e
  exact ⟨fun h => Bool.noConfusion (h true false), fun _ _ => rfl⟩

end Maps

end Recheck.Russell
