import PhilosophyLean.FregeRussellBooks

namespace Recheck.Dedekind

open PhilosophyLean.Frege PhilosophyLean.Frege.Book PhilosophyLean.Russell.Book
open PhilosophyLean.Russell.Book.Expansion PhilosophyLean.Russell.Book.Kinds

/- R. Dedekind, Stetigkeit und irrationale Zahlen (1892), §§4–6.
   All numbers used for the descent are natural. Fractions called Pos in this
   model have both numerator and denominator strictly positive. -/

namespace Roots

variable {D l t u : Nat}

-- @2473 每个自然数 D 都落在相邻两平方之间，可与左边相等。|用归纳找到戴德金第 13 页的整数 λ，未先定义实数的平方根。
theorem bracketNat (D : Nat) : ∃ k : Nat, k*k ≤ D ∧ D < (k+1)*(k+1) := by
  induction D with
  | zero => exact ⟨0,by decide,by decide⟩
  | succ D ih =>
    obtain ⟨k,h,s⟩ := ih
    rcases Nat.lt_or_eq_of_le s with a|a
    · exact ⟨k,by omega,a⟩
    · change D+1 = _ at a
      refine ⟨k+1,by omega,?_⟩
      rw [a]
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
      omega

-- @2473 若自然数 D 严格介于 l² 和 (l+1)² 之间，且自然数 t、u 满足 u>0、t²=Du²，令 v=t−lu、s=Du−lt，则 0<v<u、s>0、tv=us 且 s²=Dv²。|沿用原式 t′ = Du − λt 与 u′ = t − λu。用无减法的交叉积核对数值不变。
theorem shorter (lo : l*l < D) (hi : D < (l+1)*(l+1)) (pos : 0 < u)
    (e : t*t = D*(u*u)) :
    let v := t-l*u
    let s := D*u-l*t
    0 < v ∧ v < u ∧ 0 < s ∧ t*v = u*s ∧ s*s = D*(v*v) := by
  have uu := Nat.mul_pos pos pos
  have b : l*u < t := by
    apply Nat.lt_of_not_ge
    intro le
    have j := Nat.mul_le_mul le le
    rw [e,show l*u*(l*u) = l*l*(u*u) by ac_rfl] at j
    exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right lo uu) j
  have c : t < (l+1)*u := by
    apply Nat.lt_of_not_ge
    intro le
    have j := Nat.mul_le_mul le le
    rw [e,show (l+1)*u*((l+1)*u) = (l+1)*(l+1)*(u*u) by ac_rfl] at j
    exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right hi uu) j
  rw [Nat.add_mul,Nat.one_mul] at c
  have h : t*(t-l*u) = u*(D*u-l*t) := by
    rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib,e]
    congr 1 <;> ac_rfl
  refine ⟨by omega,by omega,?_,h,?_⟩
  · have hn : 0 < t*(t-l*u) := Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) b) (by omega)
    rw [h] at hn
    exact Nat.pos_of_ne_zero (fun z => by rw [z,Nat.mul_zero] at hn; exact Nat.lt_irrefl _ hn)
  · let s := D*u-l*t
    let v := t-l*u
    apply Nat.mul_left_cancel uu
    calc
      u*u*(s*s) = (u*s)*(u*s) := by ac_rfl
      _ = (t*v)*(t*v) := by rw [h]
      _ = t*t*(v*v) := by ac_rfl
      _ = D*(u*u)*(v*v) := by rw [e]
      _ = _ := by ac_rfl

-- @2473 正分母的有理数的平方若是自然数 D，D 本身就有自然数平方根。|在分母上作强归纳，与原文先取最小分母的反证对应。
theorem rationalIntegral (pos : 0 < u) (e : t*t = D*(u*u)) :
    ∃ l, l*l = D := by
  induction u using Nat.strongInductionOn generalizing t with
  | ind u ih =>
    obtain ⟨l,lo,hi⟩ := bracketNat D
    rcases Nat.lt_or_eq_of_le lo with k|k
    · obtain ⟨h,s,_,_,j⟩ := shorter k hi pos e
      exact ih _ s h j
    · exact ⟨l,k⟩

-- @2473 自然数 D 能写成两个正整数之比的平方，恰当它是正整数的平方。|正数的域内，D 为零的一种边界情形也没有漏掉。
theorem squareCriterion (D : Nat) :
    (∃ p : Pos, p.m*p.m = D*(p.n*p.n)) ↔ ∃ k : Nat, 0 < k ∧ k*k = D := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨k,rfl⟩ := rationalIntegral p.pn h
    refine ⟨k,?_,rfl⟩
    have m := Nat.mul_pos p.pm p.pm
    rw [h] at m
    cases k
    · simp at m
    · exact Nat.succ_pos _
  · rintro ⟨k,h,rfl⟩
    exact ⟨⟨k,1,h,by decide⟩,(Nat.mul_one _).symm⟩

def weight (a b : Nat) := a+(b+(b+b))

-- @2476 清去分母后，变换前两平方相关的两个整数相差 d，变换后恰差 d 的立方。|第 14 页第三个分式，先以较大者在右写出无负号恒等式。交换 a、b 也可用。
theorem cube (a b d : Nat) (e : b = a+d) :
    b*(weight b a * weight b a) = a*(weight a b * weight a b) + d*d*d := by
  rw [e]
  simp only [weight,Nat.mul_add,Nat.add_mul,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  ac_rfl

-- @2476 严格大小在清分母后的这对新数上保留。|误差为正时它的立方仍为正。
theorem preserve {a b : Nat} (h : a < b) :
    a*(weight a b * weight a b) < b*(weight b a * weight b a) := by
  have p : 0 < b-a := by omega
  rw [cube a b (b-a) (by omega)]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.mul_pos p p) p)

def jump (D : Nat) (p : Pos) : Pos :=
  let a := p.m*p.m
  let b := D*(p.n*p.n)
  ⟨p.m * weight a b, p.n * weight b a,
    Nat.mul_pos p.pm (Nat.add_pos_left (Nat.mul_pos p.pm p.pm) _),
    Nat.mul_pos p.pn (Nat.add_pos_right _
      (Nat.add_pos_left (Nat.mul_pos p.pm p.pm) _))⟩

-- @2476 将戴德金的分式作用于一个正比，向上走恰当原来平方小于 D，向下走恰当原来平方大于 D。|只比较方向，尚未说会不会跨过分界。
theorem direction (D : Nat) (p : Pos) :
    (lt (atRatio p) (atRatio (jump D p)) ↔ p.m*p.m < D*(p.n*p.n)) ∧
    (lt (atRatio (jump D p)) (atRatio p) ↔ D*(p.n*p.n) < p.m*p.m) := by
  simp only [pointLt,jump]
  have test (i j : Nat) :
      (p.m * (p.n * weight j i) < p.m * weight i j * p.n ↔ i < j) ∧
      (p.m * weight i j * p.n < p.m * (p.n * weight j i) ↔ j < i) := by
    have pos := Nat.mul_pos p.pm p.pn
    rw [show p.m * weight i j * p.n = p.m * p.n * weight i j by ac_rfl,
      ← Nat.mul_assoc p.m p.n,Nat.mul_lt_mul_left pos,Nat.mul_lt_mul_left pos]
    unfold weight
    omega
  exact test _ _

-- @2476 变换在原来分界的哪一边，就仍留在哪一边。|不预设 D 的平方根已经是一个数。这一条对完全平方数的两侧也能用。
theorem stays (D : Nat) (p : Pos) :
    let x := p.m*p.m
    let y := D*(p.n*p.n)
    let q := jump D p
    (x < y → q.m*q.m < D*(q.n*q.n)) ∧ (y < x → D*(q.n*q.n) < q.m*q.m) := by
  dsimp only [jump]
  have t (k a : Nat) : k*a*(k*a) = k*k*(a*a) := by ac_rfl
  rw [t,t p.n,← Nat.mul_assoc D (p.n*p.n)]
  exact ⟨preserve,preserve⟩

def below (D : Nat) (x : Point) :=
  ∃ p : Pos, x = atRatio p ∧ p.m*p.m < D*(p.n*p.n)

-- @2476 正比的平方小于 D，换成更小或相等的正比后仍小于 D。|只把正数乘到不等式两边。这里的输入还是两种分数写法。
theorem down {p q : Pos} (h : p.m*q.n ≤ q.m*p.n) (s : q.m*q.m < D*(q.n*q.n)) :
    p.m*p.m < D*(p.n*p.n) := by
  apply Nat.lt_of_mul_lt_mul_right (a:=q.n*q.n)
  calc
    _ = (p.m*q.n)*(p.m*q.n) := by ac_rfl
    _ ≤ (q.m*p.n)*(q.m*p.n) := Nat.mul_le_mul h h
    _ = (q.m*q.m)*(p.n*p.n) := by ac_rfl
    _ < D*(q.n*q.n)*(p.n*p.n) := Nat.mul_lt_mul_of_pos_right s (Nat.mul_pos p.pn p.pn)
    _ = _ := by ac_rfl

-- @2476 平方条件与给定正比的表示无关。|允许同一点有无数种分数写法。
theorem check {p : Pos} : below D (atRatio p) ↔ p.m*p.m < D*(p.n*p.n) :=
  ⟨fun ⟨_,h,s⟩ => down (Nat.le_of_eq (pointEq.mp h)) s,fun s => ⟨p,rfl,s⟩⟩

-- @2476 对任何自然数 D，平方小于 D 的正比组成无最大项的下段。|D 是零也成立，这时下段为空。要得戴德金两边都有项的切分还须排除它。
theorem segment (D : Nat) : Segment lt (below D) := by
  constructor
  · intro x y h u
    obtain ⟨p,rfl⟩ := writePoint x
    obtain ⟨q,rfl⟩ := writePoint y
    exact check.mpr (down (Nat.le_of_lt (pointLt.mp h)) (check.mp u))
  · intro x h
    obtain ⟨p,rfl⟩ := writePoint x
    have s := check.mp h
    exact ⟨_,check.mpr ((stays D p).1 s),(direction D p).1.mpr s⟩

def root (D : Nat) : Cut lt := ⟨_,segment D⟩

-- @2480 若 D 并非自然数平方，分界在正比的序列中两向都没有界点。|戴德金将负数与零放入下类。这里只把正的部分同罗素的两侧比照。
theorem gap (irr : ¬ ∃ k, k*k = D) :
    (¬ ∃ z, Boundary lt (below D) z) ∧
    (¬ ∃ z, Boundary (rev lt) (fun x => ¬ below D x) z) := by
  have k (x : Point) (h : ¬ below D x) : ∃ y, ¬ below D y ∧ lt y x := by
    obtain ⟨p,rfl⟩ := writePoint x
    have s : D*(p.n*p.n) < p.m*p.m :=
      Nat.lt_of_le_of_ne (Nat.le_of_not_gt (mt check.mpr h))
        (fun e => irr (rationalIntegral p.pn e.symm))
    exact ⟨_,mt check.mp (Nat.not_lt_of_ge (Nat.le_of_lt ((stays D p).2 s))),
      (direction D p).2.mpr s⟩
  refine ⟨gapCriterion pointSerial (segment D) k,
    gapCriterion (afterReversal pointSerial) ⟨?_,k⟩ ?_⟩
  · exact fun x y yx ny fx => ny ((segment D).1 y x yx fx)
  · intro x h
    obtain ⟨y,hy,xy⟩ := (segment D).2 x (Classical.byContradiction h)
    exact ⟨y,fun ny => ny hy,xy⟩

-- @2480 界点恰是平方等于 D 的正比。|反查必要性同时检验分界左右，D 为零时正比中仍无界点。
theorem boundary (D : Nat) (p : Pos) :
    Boundary lt (below D) (atRatio p) ↔ p.m*p.m = D*(p.n*p.n) := by
  rw [segmentBorder (segment D)]
  constructor
  · intro h
    rcases Nat.lt_trichotomy (p.m*p.m) (D*(p.n*p.n)) with l|e|r
    · exact False.elim (pointSerial.diverse _ ((h _).mpr (check.mpr l)))
    · exact e
    · have k := (stays D p).2 r
      exact False.elim (Nat.lt_asymm k (check.mp ((h _).mp ((direction D p).2.mpr r))))
  · intro e x
    obtain ⟨q,rfl⟩ := writePoint x
    rw [pointLt,check]
    have s : q.m*q.m*(p.n*p.n) < D*(q.n*q.n)*(p.n*p.n) ↔ q.m*q.m < D*(q.n*q.n) :=
      Nat.mul_lt_mul_right (Nat.mul_pos p.pn p.pn)
    rw [← s,show q.m*q.m*(p.n*p.n) = q.m*p.n*(q.m*p.n) by ac_rfl,
      show D*(q.n*q.n)*(p.n*p.n) = D*(p.n*p.n)*(q.n*q.n) by ac_rfl,← e,
      show p.m*p.m*(q.n*q.n) = p.m*q.n*(p.m*q.n) by ac_rfl]
    exact ⟨fun h => Nat.mul_lt_mul_of_lt_of_lt h h,fun h =>
      Nat.lt_of_not_ge (fun k => Nat.not_le_of_lt h (Nat.mul_le_mul k k))⟩

-- @2487 设正比 z 的分子小于自然数 D 乘以 z 的分母。只要自然数 n 大于 z 的分母乘以 (2D+1)，都存在以 n 为分母的正比 p，使 z 小于 p 的平方且 p 的平方小于 D。|这是补出的网格估计。平方差的分子至多是两个相邻平方之差。
theorem grid (z : Pos) (h : z.m < D*z.n) {n : Nat} (hn : (D+D+1)*z.n < n) :
    ∃ p : Pos, p.n = n ∧ p.m*p.m < D*(p.n*p.n) ∧
      z.m*(p.n*p.n) < p.m*p.m*z.n := by
  have dp : 0 < D := Nat.pos_of_ne_zero fun e => by rw [e,Nat.zero_mul] at h; omega
  have np : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hn
  have pos := Nat.mul_pos dp (Nat.mul_pos np np)
  obtain ⟨a,small,large⟩ := bracketNat (D*(n*n)-1)
  have less : a*a < D*(n*n) := by omega
  have bd : a < D*n := by
    apply Nat.lt_of_not_ge
    intro g
    have t := Nat.mul_le_mul g g
    have k := Nat.mul_le_mul_right (n*n) (Nat.le_mul_of_pos_left D dp)
    rw [show D*D*(n*n) = D*n*(D*n) by ac_rfl] at k
    exact Nat.not_le_of_lt less (Nat.le_trans k t)
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at large
  have e : D*(n*n) ≤ a*a+((D+D+1)*n) := by
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    omega
  have s := Nat.mul_le_mul_right z.n e
  rw [Nat.add_mul,show (D+D+1)*n*z.n = (D+D+1)*z.n*n by ac_rfl,
    show D*(n*n)*z.n = D*z.n*(n*n) by ac_rfl] at s
  have l := Nat.mul_lt_mul_of_pos_right hn np
  have k : (z.m+1)*(n*n) ≤ D*z.n*(n*n) := Nat.mul_le_mul_right _ h
  rw [Nat.add_mul,Nat.one_mul] at k
  have g : z.m*(n*n) < a*a*z.n := by omega
  have ap : 0 < a := Nat.pos_of_ne_zero fun e => by rw [e,Nat.zero_mul] at g; exact Nat.not_lt_zero _ g
  exact ⟨⟨a,n,ap,np⟩,rfl,less,g⟩

-- @2487 以平方小于 D 的正比作开下段。和自身逐对相乘，恰得所有小于 D 的正比。|先构造下段再证明乘积，D 不限于二。这里未曾把实数域或开根函数当作前提。
theorem reconstructed (D : Nat) :
    values times (root D) (root D) =
      (fun x => ∃ z : Pos, x = atRatio z ∧ z.m < D*z.n) := by
  have cap (p q : Pos) (h : (root D).val (atRatio q)) (l : p.m*q.n ≤ q.m*p.n) :
      (times p q).m < D*(times p q).n := by
    apply Nat.lt_of_mul_lt_mul_right (a:=q.n)
    calc
      _ = p.m*q.n*q.m := by simp only [times]; ac_rfl
      _ ≤ q.m*p.n*q.m := Nat.mul_le_mul_right _ l
      _ = q.m*q.m*p.n := by ac_rfl
      _ < D*(q.n*q.n)*p.n := Nat.mul_lt_mul_of_pos_right (check.mp h) p.pn
      _ = _ := by simp only [times]; ac_rfl
  funext x
  apply propext
  constructor
  · rintro ⟨p,q,h,k,rfl⟩
    rcases Nat.le_total (p.m*q.n) (q.m*p.n) with e | e
    · exact ⟨_,rfl,cap p q k e⟩
    · rw [timesComm]
      exact ⟨_,rfl,cap q p h e⟩
  · rintro ⟨z,rfl,h⟩
    obtain ⟨p,_,s,e⟩ := grid z h (Nat.lt_succ_self _)
    have u : (root D).val (atRatio p) := check.mpr s
    exact (cutOperations (root D) (root D)).2.1 _ (atRatio (times p p))
      (pointLt.mpr e) ⟨p,p,u,u,rfl⟩

end Roots

namespace Sections

universe u
variable {A : Type u} {R : A → A → Prop} {F G : A → Prop}

/-- A lower class with both parts inhabited. Either ownership of the
rational endpoint is permitted. -/
def Proper (R : A → A → Prop) (F : A → Prop) :=
  (∀ ⦃x y⦄, R x y → F y → F x) ∧ (∃ x, F x) ∧ ∃ x, ¬ F x

structure Line (R : A → A → Prop) extends Serial R : Prop where
  between : ∀ ⦃x y⦄, R x y → ∃ z, R x z ∧ R z y
  before : ∀ x, ∃ y, R y x
  after : ∀ x, ∃ y, R x y

def inner (R : A → A → Prop) (F : A → Prop) (x : A) := ∃ z, F z ∧ R x z
def onePlace (F G : A → Prop) :=
  ∀ x y, ¬ (F x ↔ G x) → ¬ (F y ↔ G y) → x = y

-- @2478 设 R 是无端点的稠密严格全序，F 向下封闭且内外都有项。取所有严格先于某个 F 成员的项，所得下类也向下封闭、内外都有项，且没有最大项。|在两头都无端点的稠密序上，原下类即便有最大项也能这样处理。
theorem openSide (l : Line R) (p : Proper R F) :
    Proper R (inner R F) ∧ Segment R (inner R F) := by
  have down : ∀ ⦃x y⦄, R x y → inner R F y → inner R F x :=
    fun _ _ r ⟨z,h,k⟩ => ⟨z,h,l.trans r k⟩
  obtain ⟨x,h⟩ := p.2.1
  obtain ⟨a,k⟩ := l.before x
  obtain ⟨y,b⟩ := p.2.2
  refine ⟨⟨down,⟨a,x,h,k⟩,⟨y,fun ⟨_,u,v⟩ => b (p.1 v u)⟩⟩,fun _ _ h => down h,?_⟩
  rintro i ⟨j,h,r⟩
  obtain ⟨z,t,v⟩ := l.between r
  exact ⟨z,⟨j,h,v⟩,t⟩

-- @2478 设底序稠密、两端开放且为严格全序。若 F、G 各向下封闭且内外都有项，则二者严格内部相同，当且仅当 F 与 G 至多在一项上不同。|第 15–16 页同一个有理数产生两种切分的统一判准。稠密性用在反向，保证不同的两项之间还有一项。
theorem identify (l : Line R) (f : Proper R F) (g : Proper R G) :
    inner R F = inner R G ↔ onePlace F G := by
  have agree (h : inner R F = inner R G) (x y : A) (r : R x y) (k : ¬ (F y ↔ G y)) :
      F x ↔ G x := by
    have i : inner R F x ↔ inner R G x := by rw [h]
    have s : F y ∨ G y := Classical.byContradiction fun a => k
      ⟨fun t => False.elim (a (.inl t)),fun t => False.elim (a (.inr t))⟩
    have u := s.elim (fun v => (show inner R F x from ⟨y,v,r⟩))
      (fun v => i.mpr ⟨y,v,r⟩)
    obtain ⟨_,t,d⟩ := i.mp u
    obtain ⟨_,e,c⟩ := u
    exact ⟨fun _ => g.1 d t,fun _ => f.1 c e⟩
  constructor
  · intro h x y a b
    exact Classical.byContradiction fun n => (l.connected x y n).elim
      (fun r => a (agree h x y r b)) (fun r => b (agree h y x r a))
  · intro c
    funext x
    apply propext
    have some (y : A) (r : R x y) : ∃ z, R x z ∧ (z = y ∨ R z y) ∧ (F z ↔ G z) := by
      by_cases k : F y ↔ G y
      · exact ⟨y,r,.inl rfl,k⟩
      obtain ⟨z,a,b⟩ := l.between r
      exact ⟨z,a,.inr b,Classical.byContradiction fun n =>
        l.diverse y (c z y n k ▸ b)⟩
    constructor
    · rintro ⟨y,h,r⟩
      obtain ⟨z,a,b,i⟩ := some y r
      exact ⟨z,i.mp (b.elim (fun e => e.symm ▸ h) (fun k => f.1 k h)),a⟩
    · rintro ⟨y,h,r⟩
      obtain ⟨z,a,b,i⟩ := some y r
      exact ⟨z,i.mpr (b.elim (fun e => e.symm ▸ h) (fun k => g.1 k h)),a⟩

abbrev RealOf (R : A → A → Prop) := {X : Cut R // Proper R X.val}
def earlier (X Y : RealOf R) := part X.val Y.val

def normalized (l : Line R) (p : Proper R F) : RealOf R :=
  ⟨⟨inner R F,(openSide l p).2⟩,(openSide l p).1⟩

def base (l : Line R) (x : A) : RealOf R :=
  ⟨⟨fun y => R y x,fun _ _ => l.trans,by
      intro z h
      obtain ⟨a,u,v⟩ := l.between h
      exact ⟨a,v,u⟩⟩,
    fun _ _ => l.trans,l.before x,⟨x,l.diverse x⟩⟩

-- @2482 若底序 R 是无端点的稠密严格全序，则由 x 构成的下段先于由 y 构成的下段，当且仅当 x 在 R 中先于 y。|这里把空段与全段都排除了。
theorem baseOrder (l : Line R) {x y : A} : earlier (base l x) (base l y) ↔ R x y := by
  constructor
  · intro h
    have n : x ≠ y := by rintro rfl; exact h.2 h.1
    exact (l.connected x y n).resolve_right (fun b => h.2 (fun _ k => l.trans k b))
  · exact fun k => ⟨fun _ h => l.trans h k,fun i => l.diverse x (i x k)⟩

-- @2482 一个原项落在某个下段中，恰当它代表的数严格先于该下段。|从右向左用真包含给出的差异项。
theorem member (l : Line R) (x : A) (X : RealOf R) :
    earlier (base l x) X ↔ X.val.val x := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro n
    apply h.2
    intro y k
    exact (l.connected y x (fun e => n (e ▸ k))).resolve_right
      (fun r => n (X.property.1 r k))
  · exact fun h => ⟨fun _ r => X.property.1 r h,fun k => l.diverse x (k x h)⟩

-- @2483 任意两个不同且有先后的数之间还有一个由原项代表的数。|在较大段取一个不属较小段的项，再在较大段里前进一步。后一项能严格分开两数。
theorem interpolate (l : Line R) {X Y : RealOf R} (h : earlier X Y) :
    ∃ x, earlier X (base l x) ∧ earlier (base l x) Y := by
  obtain ⟨z,b,a⟩ : ∃ z, Y.val.val z ∧ ¬ X.val.val z :=
    Classical.byContradiction fun n => h.2 (fun z b =>
      Classical.byContradiction fun a => n ⟨z,b,a⟩)
  obtain ⟨x,r,k⟩ := Y.val.property.2 z b
  refine ⟨x,⟨?_,fun incl => a (incl z k)⟩,(member l x Y).mpr r⟩
  intro y t
  exact l.trans ((l.connected y z (fun e => a (e ▸ t))).resolve_right
    (fun g => a (X.property.1 g t))) k

-- @2483 不收空段和全段，所得严格序仍然稠密且两头没有端点。|更小或更大的数总可从原序列取得，稠密性也有原项作见证。
theorem completion (l : Line R) : Line (earlier (R:=R)) := by
  have h := partSerial l.toSerial
  refine ⟨⟨fun a => h.diverse a.val,fun p q => h.trans p q,fun x y n =>
    h.connected _ _ (fun e => n (Subtype.eq e))⟩,?_,?_,?_⟩
  · intro X Y k
    obtain ⟨x,s⟩ := interpolate l k
    exact ⟨_,s⟩
  · intro X
    obtain ⟨x,s⟩ := X.property.2.1
    exact ⟨_,(member l x X).mpr s⟩
  · intro X
    obtain ⟨x,n⟩ := X.property.2.2
    obtain ⟨y,r⟩ := l.after x
    refine ⟨base l y,?_,fun u => n (u x r)⟩
    intro z t
    exact l.trans ((l.connected z x (fun e => n (e ▸ t))).resolve_right
      (fun g => n (X.property.1 g t))) r

def trace (l : Line R) (H : RealOf R → Prop) (x : A) := H (base l x)

-- @2483 设原序为无端点的稠密严格全序。若在其上构成的实数中，H 向下封闭且内外都有项，则沿原序的嵌入限制 H，所得下类仍向下封闭且内外都有项。|下侧取一个原项，上侧从不在某段里的原项出发。没有预设上下两类已有共同边界。
theorem onBase (l : Line R) {H : RealOf R → Prop} (p : Proper earlier H) :
    Proper R (trace l H) := by
  obtain ⟨X,x⟩ := p.2.1
  obtain ⟨Y,y⟩ := p.2.2
  obtain ⟨a,h⟩ := X.property.2.1
  obtain ⟨b,n⟩ := Y.property.2.2
  obtain ⟨c,t⟩ := l.after b
  have le : earlier Y (base l c) := by
    refine ⟨?_,fun i => n (i b t)⟩
    intro z u
    exact l.trans ((l.connected z b (fun e => n (e ▸ u))).resolve_right
      (fun g => n (Y.property.1 g u))) t
  exact ⟨fun _ _ r h => p.1 ((baseOrder l).mpr r) h,
    ⟨a,p.1 ((member l a X).mpr h) x⟩,⟨c,fun k => y (p.1 le k)⟩⟩

-- @2483 戴德金第 18–19 页的构造。取回原项上的切分，再按它造出数 α。比 α 小的数全落下侧，比它大的全落上侧。|两次都在待查的数与 α 之间取原项。α 自己落哪一侧，由原有切分决定。
theorem fourth (l : Line R) {H : RealOf R → Prop} (p : Proper earlier H) :
    let B := normalized l (onBase l p)
    (∀ X, earlier X B → H X) ∧ (∀ X, earlier B X → ¬ H X) := by
  let B := normalized l (onBase l p)
  constructor
  · intro X h
    obtain ⟨x,k,u⟩ := interpolate l h
    obtain ⟨y,t,r⟩ := (member l x B).mp u
    exact p.1 k (p.1 ((baseOrder l).mpr r) t)
  · intro X h x
    obtain ⟨a,j,u⟩ := interpolate l h
    obtain ⟨b,s,v⟩ := interpolate l u
    have ab := (baseOrder l).mp s
    have aa := (member l a B).mpr ⟨b,p.1 v x,ab⟩
    exact j.2 aa.1

-- @2483 若底序是两端开放的稠密严格全序，在其上构成的数域中，每一个向下封闭且内外都有数的下类恰有一个边界数。|把分隔的两句话同项目按严格前项定义的 Boundary 接合，唯一性只用序的性质。
theorem uniqueSeparator (l : Line R) {H : RealOf R → Prop} (p : Proper earlier H) :
    ∃ B, Boundary earlier H B ∧ ∀ C, Boundary earlier H C → C = B := by
  let B := normalized l (onBase l p)
  obtain ⟨low,high⟩ := fourth l p
  have s := completion l
  have cut : Boundary earlier H B := by
    intro X
    constructor
    · intro k
      obtain ⟨Y,a,b⟩ := s.between k
      exact ⟨Y,low _ b,a⟩
    · rintro ⟨Y,y,t⟩
      by_cases e : Y = B
      · exact e ▸ t
      exact s.trans t ((s.connected Y B e).resolve_right (fun r => high Y r y))
  exact ⟨B,cut,fun _ u => boundaryUnique s.toSerial u cut⟩

def positive : Line lt :=
  ⟨pointSerial,fun _ _ h => pointDense h,fun x => (pointOpen x).1,fun x => (pointOpen x).2⟩

-- @2481 任给正比 r，取全体严格小于 r 的项作为下类，或再加入 r 本身，两种下类的严格内部都恰为全体严格小于 r 的项。|只对正比操作，不把原文含负数、零的有理数域偷换成正比全体。
theorem twoLocations (r : Point) :
    inner lt (fun x => lt x r ∨ x = r) = (rationalCut r).val ∧
    inner lt (fun x => lt x r) = (rationalCut r).val := by
  constructor
  · funext x
    apply propext
    constructor
    · rintro ⟨y,h|rfl,k⟩
      · exact pointSerial.trans k h
      · exact k
    · exact fun h => ⟨r,Or.inr rfl,h⟩
  · funext x
    apply propext
    constructor
    · exact fun ⟨_,h,k⟩ => pointSerial.trans k h
    · intro h
      obtain ⟨z,t,u⟩ := pointDense h
      exact ⟨z,u,t⟩

/- §6 on positive ratios. weakSum includes every c ≤ a+b.
   The terms a,b may still belong to lower classes with a last term. -/
def weakSum (L M : Point → Prop) (z : Point) :=
  ∃ a b, L (atRatio a) ∧ M (atRatio b) ∧
    (lt z (atRatio (plus a b)) ∨ z = atRatio (plus a b))

def openCut {L : Point → Prop} (p : Proper lt L) : Cut lt := (normalized positive p).val

-- @2485 只要 z 比两个正比之和小，就能把两项都严格缩小，还使新和恰等于 z。|原库所述允许第二项不变。这里用同一个缩小倍数，核对两项都不取端点。
theorem splitBoth (p q z : Pos) (h : lt (atRatio z) (atRatio (plus p q))) :
    ∃ u v, lt (atRatio u) (atRatio p) ∧ lt (atRatio v) (atRatio q) ∧
      atRatio z = atRatio (plus u v) := by
  exact ⟨_,_,scaleLess h p,scaleLess h q,
    ((distribute (over z (plus p q)) p q).trans (cancelOver z (plus p q))).symm⟩

-- @2486 依戴德金第 19 页先收小于等于某个两项和的数，再只留严格内部，与先将两下类都取严格内部再按罗素的规则逐对求和，结果一致。|比较限于正比。两边的输入各容许端点在下侧，等号只在约好端点的处理方式后给出。
theorem sumComparison {L M : Point → Prop} (l : Proper lt L) (m : Proper lt M) :
    inner lt (weakSum L M) = values plus (openCut l) (openCut m) := by
  funext x
  apply propext
  constructor
  · rintro ⟨y,⟨p,q,h,k,r⟩,s⟩
    obtain ⟨z,rfl⟩ := writePoint x
    have j : lt (atRatio z) (atRatio (plus p q)) :=
      r.elim (fun t => pointSerial.trans s t) (fun e => e ▸ s)
    obtain ⟨u,v,a,b,c⟩ := splitBoth p q z j
    exact ⟨u,v,⟨_,h,a⟩,⟨_,k,b⟩,c⟩
  · rintro ⟨u,v,⟨a,h,i⟩,⟨b,k,j⟩,rfl⟩
    obtain ⟨p,rfl⟩ := writePoint a
    obtain ⟨q,rfl⟩ := writePoint b
    refine ⟨_,⟨p,q,h,k,.inr rfl⟩,pointSerial.trans ((addComparison u p v).mpr i) ?_⟩
    rw [plusComm p v,plusComm p q]
    exact (addComparison v q p).mpr j

-- @2486 令两个下类都恰由所有不大于一的正比组成，则二属于按弱和规则形成的和类，却不属于这个和类的严格内部。|这一项的差别会被前条的正规化消除，不能提前把两个结果当作同一集合。
theorem closedEndpoint :
    let L := fun x => lt x unity ∨ x = unity
    let two := atRatio (plus onePos onePos)
    weakSum L L two ∧ ¬ inner lt (weakSum L L) two := by
  refine ⟨⟨onePos,onePos,Or.inr rfl,Or.inr rfl,.inr rfl⟩,?_⟩
  rintro ⟨y,⟨p,q,h,k,g⟩,w⟩
  have b (a : Pos) (u : lt (atRatio a) unity ∨ atRatio a = unity) :
      a.m ≤ a.n := by
    change (lt (atRatio a) (atRatio onePos) ∨ atRatio a = atRatio onePos) at u
    exact u.elim (fun h => Nat.le_of_lt (by simpa [onePos] using pointLt.mp h))
      (fun h => Nat.le_of_eq (by simpa [onePos] using pointEq.mp h))
  have e : lt (atRatio (plus onePos onePos)) (atRatio (plus p q)) :=
    g.elim (fun t => pointSerial.trans w t) (fun s => s ▸ w)
  have a := Nat.mul_le_mul_right q.n (b p h)
  have c := Nat.mul_le_mul_right p.n (b q k)
  rw [Nat.mul_comm q.n] at c
  rw [pointLt] at e
  simp only [plus,onePos,Nat.mul_one,Nat.one_mul,Nat.add_mul] at e
  omega

end Sections

namespace Product

open PhilosophyLean.Frege.Book.Signed

-- @2487 非负有界段里，p 在该段中，恰当 p 的平方在该段的平方中。|若 p 不在段中，段中任何两个数都严格小于 p，相乘也就不可能恰是它的平方。
theorem test (X : M) (p : Pos) :
    has (X*X) (times p p) ↔ has X p := by
  refine ⟨?_,fun h => prodIn h h⟩
  intro h
  obtain ⟨a,b,u,v,e⟩ := prodMem.mp h
  apply Classical.byContradiction
  intro n
  have t := both (op:=times) ⟨timesComm,productComparison⟩ (outside u n) (outside v n)
  rw [e] at t
  exact pointSerial.diverse _ t

-- @2487 两个非负有界段的平方相等，则两段相同。|不用于全体带符号数。
theorem injective {X Y : M} (e : X*X = Y*Y) : X = Y := by
  apply equal
  intro a
  rw [← test X,← test Y,e]

def radical (D : Nat) : M :=
  ⟨Roots.root D,by
    let q : Pos := ⟨D+1,1,Nat.succ_pos _,Nat.zero_lt_one⟩
    refine ⟨q,?_⟩
    intro p h
    apply pointLt.mpr
    apply Nat.lt_of_not_ge
    intro e
    have bad := Roots.down (p:=q) (q:=p) e ((Roots.check (D:=D) (p:=p)).mp h)
    simp only [q,Nat.mul_one,Nat.add_mul,Nat.mul_add,Nat.one_mul] at bad
    have nn := Nat.zero_le (D*D)
    omega⟩

-- @2487 给自然数 D 取上述根段再平方，得到由项目的非负整数嵌入给出的 D。|空段表示零。正整数用分母一的有理下段。
theorem recovers (D : Nat) : radical D * radical D = whole D := by
  apply equal
  intro p
  change values times (Roots.root D) (Roots.root D) (atRatio p) ↔ _
  rw [Roots.reconstructed]
  cases D with
  | zero =>
    rw [wholeNull]
    exact ⟨fun ⟨_,_,h⟩ => False.elim (Nat.not_lt_zero _ ((Nat.zero_mul _) ▸ h)),
      fun h => False.elim h⟩
  | succ k =>
    let q : Pos := ⟨k+1,1,Nat.succ_pos _,by decide⟩
    unfold whole
    rw [magnitudePos (p:=(k+1,0)) (Nat.succ_pos k)]
    change _ ↔ lt (atRatio p) (atRatio q)
    constructor
    · rintro ⟨z,e,g⟩
      rw [e,pointLt]
      simpa only [q,Nat.mul_one] using g
    · intro h
      exact ⟨p,rfl,by simpa only [q,Nat.mul_one] using pointLt.mp h⟩

-- @2487 任意两个自然数的非负根之积是两数之积的非负根。|用乘法结合、交换和本节的平方单射性，未调用实数开方库。
theorem combine (D E : Nat) : radical D * radical E = radical (D*E) := by
  apply injective
  rw [productAssoc,← productAssoc (radical E),prodComm (radical E) (radical D),
    productAssoc (radical D) (radical E),← productAssoc,recovers,recovers,recovers,wholeTimes]

-- @2487 在下段算术中，√2 × √3 = √6。对 2、3、6 中每一个 D，由平方小于 D 的正比组成的下段在正比中都没有边界点。|书中举例提出证明的需要。这里给出一份现代推导。
theorem exampleOnPageTwenty :
    radical 2 * radical 3 = radical 6 ∧
    ∀ D : Nat, D = 2 ∨ D = 3 ∨ D = 6 → ¬ ∃ x, Boundary lt (Roots.below D) x := by
  refine ⟨combine 2 3,fun D h => (Roots.gap ?_).1⟩
  rintro ⟨a,rfl⟩
  by_cases k : a < 3
  · have c : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases c with rfl|rfl|rfl <;> simp at h
  · have b := Nat.mul_le_mul (Nat.le_of_not_gt k) (Nat.le_of_not_gt k)
    omega

end Product

namespace Missing

/- Russell VII, p. 72. A gap produces a segment missed by the
   prescribed map. Does this force strict cardinal inequality? -/
open Sections PhilosophyLean.Russell.Book.Infinite

abbrev Term := {X : RealOf lt // X.val ≠ rootCut}
def rel (x y : Term) := earlier x.val y.val
def point (r : Point) : Term :=
  ⟨base positive r,fun e => rootAsLimit.2 ⟨r,e.symm⟩⟩

def gap (x : Term) := part x.val.val rootCut

-- @2482 从非空真段中去掉平方小于二的那一段，任意有先后的两个剩余项之间仍可插进一个有理项。|去掉的段不由正比产生，因此所有正比原有的代表都留着。
theorem room {x y : Term} (h : rel x y) :
    ∃ p, rel x (point p) ∧ rel (point p) y := interpolate positive h

-- @2482 去掉这一项后，在剩余的序中仍无端点且稠密。|在原序中先找一个更早或更迟的项，再向内插入一个有理项，保证没有取到被删项。
theorem line : Line rel := by
  have s := completion positive
  refine ⟨⟨fun x => s.diverse x.val,fun a b => s.trans a b,
    fun x y n => s.connected _ _ (fun e => n (Subtype.eq e))⟩,?_,?_,?_⟩
  · intro x y h
    obtain ⟨p,t⟩ := room h
    exact ⟨point p,t⟩
  · intro x
    obtain ⟨y,t⟩ := s.before x.val
    obtain ⟨p,_,h⟩ := interpolate positive t
    exact ⟨point p,h⟩
  · intro x
    obtain ⟨y,t⟩ := s.after x.val
    obtain ⟨p,h,_⟩ := interpolate positive t
    exact ⟨point p,h⟩

-- @2482 删去的那一处确实成为分界。两侧有项，下方无最大项，上方无最小项。|不仅仅是空段或全段在原来的域中找不到端点。
theorem missing :
    Proper rel gap ∧ Segment rel gap ∧
      ∀ x, ¬ gap x → ∃ y, ¬ gap y ∧ rel y x := by
  have s := partSerial pointSerial
  have low : lower unity := lowerTest.mpr (by decide)
  have high : ¬ lower (atRatio twoPos) := upperTest.mpr (by decide)
  have small : gap (point unity) :=
    ⟨fun z h => squareCut.1.1 z _ h low,fun k => pointSerial.diverse unity (k _ low)⟩
  have big : ¬ gap (point (atRatio twoPos)) := by
    intro bad
    apply bad.2
    intro z h
    exact (pointSerial.connected z (atRatio twoPos) (fun e => high (e ▸ h))).resolve_right
      (fun r => high (squareCut.1.1 _ _ r h))
  have down : ∀ x y, rel x y → gap y → gap x := fun _ _ h k => s.trans h k
  refine ⟨⟨fun x y => down x y,⟨_,small⟩,⟨_,big⟩⟩,⟨down,?_⟩,?_⟩
  · intro x h
    obtain ⟨_,⟨p,rfl⟩,a,b⟩ := rationalMedian h
    exact ⟨point p,b,a⟩
  · intro x h
    have u := (s.connected _ _ x.property).resolve_left h
    obtain ⟨_,⟨p,rfl⟩,a,b⟩ := rationalMedian u
    exact ⟨point p,fun k => s.diverse _ (s.trans a k),b⟩

def lowerOf (x : Term) : Cut rel := base line x |>.val

-- @2482 把每项配给它严格下方的段所成的映射 lowerOf 是单射，且不是满射。|非满射特指这一次配法。
theorem naturalMap : Inj lowerOf ∧ ¬ Onto lowerOf := by
  constructor
  · intro x y e
    apply Classical.byContradiction
    intro n
    have no (x y : Term) (e : lowerOf x = lowerOf y) (h : rel x y) : False := by
      have t : (lowerOf y).val x := h
      rw [← e] at t
      exact line.diverse x t
    exact (line.connected x y n).elim (no x y e) (no y x e.symm)
  · intro onto
    obtain ⟨x,h⟩ := onto ⟨gap,missing.2.1⟩
    exact gapCriterion line.toSerial missing.2.1 missing.2.2
      ⟨x,(segmentBorder missing.2.1 x).mpr
        (fun i => Iff.of_eq (congrFun (congrArg Subtype.val h) i))⟩

def restriction (Y : Cut rel) : Cut lt :=
  ⟨fun p => Y.val (point p),by
    refine ⟨fun i j h k => Y.property.1 (point i) (point j) ((baseOrder positive).mpr h) k,?_⟩
    intro p h
    obtain ⟨z,t,u⟩ := Y.property.2 _ h
    obtain ⟨q,a,b⟩ := room u
    exact ⟨q,Y.property.1 _ _ b t,(baseOrder positive).mp a⟩⟩

-- @2482 每个剩余序列的段，由落在其中的有理项完全确定。|下段无最大项，因而收进任何一项时，仍有更大的有理项在段内。
theorem traceInj : Inj restriction := by
  have step {X Y : Cut rel} (h : restriction X = restriction Y) : Included X.val Y.val := by
    intro x t
    obtain ⟨z,r,u⟩ := X.property.2 _ t
    obtain ⟨p,a,b⟩ := room u
    have e : (restriction X).val p := X.property.1 _ _ b r
    rw [h] at e
    exact Y.property.1 _ _ a e
  exact fun _ _ e => Subtype.eq (funext fun _ => propext ⟨step e _,step e.symm _⟩)

-- @2482 删去一项的序列和它的全体开下段却可以另作双射。|正比二以上的一小段已能容下全部二值序列。反向只需数出一个下段所含的有理项。故有额外段与基数严格增加必须分说。
theorem equallyMany : Same Term (Cut rel) := by
  let two := atRatio twoPos
  obtain ⟨b,h⟩ := (pointOpen two).2
  obtain ⟨inside,i,_⟩ := strictInterval h
  obtain ⟨read,j⟩ := cutsIntoBits
  have lift (P : Nat → Prop) : Proper lt (inside P).val.val ∧ (inside P).val ≠ rootCut := by
    have left := (inside P).property.1
    have right := (inside P).property.2
    have s : (inside P).val.val two := (member positive two
      ⟨(inside P).val,by
        refine ⟨fun x y => (inside P).val.property.1 x y,?_,?_⟩
        · obtain ⟨a,k⟩ := (pointOpen two).1
          exact ⟨a,left.1 _ k⟩
        · exact ⟨b,fun k => pointSerial.diverse _ (right.1 _ k)⟩⟩).mp left
    refine ⟨⟨fun x y => (inside P).val.property.1 x y,⟨two,s⟩,
      ⟨b,fun k => pointSerial.diverse _ (right.1 _ k)⟩⟩,?_⟩
    intro e
    rw [e] at s
    exact (upperTest (p:=twoPos)).mpr (by decide) s
  let decode := fun P => (⟨⟨(inside P).val,(lift P).1⟩,(lift P).2⟩ : Term)
  have k : Inj decode :=
    fun _ _ e => i (Subtype.eq (congrArg (fun t : Term => t.val.val) e))
  exact twoInjections naturalMap.1 (g:=fun X => decode (read (restriction X)))
    (fun _ _ e => traceInj (j (k e)))


-- @2482 即使只比较非空、非全的开下段，删点序列也与它们等势。|从全体段的双射取逆向注入。正向仍用每个项给出它的严格下段。
theorem sameProper : Same Term (RealOf rel) := by
  obtain ⟨f,_,o⟩ := equallyMany
  let g (X : RealOf rel) := Classical.choose (o X.val)
  have h (X : RealOf rel) : f (g X) = X.val := Classical.choose_spec (o X.val)
  have j : Inj g := by
    intro X Y e
    exact Subtype.eq ((h X).symm.trans ((congrArg f e).trans (h Y)))
  have t : Inj (base line) := fun _ _ e => naturalMap.1 (congrArg Subtype.val e)
  exact twoInjections t j

end Missing

end Recheck.Dedekind
