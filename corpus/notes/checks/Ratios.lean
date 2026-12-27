import PhilosophyLean.FregeRussellBooks

namespace Recheck.Ratios

open PhilosophyLean.Frege PhilosophyLean.Frege.Book PhilosophyLean.Russell.Book
open PhilosophyLean.Russell.Book.Infinite PhilosophyLean.Russell.Book.Expansion

universe u
variable {A : Type u}
variable {a b c d m n p q : Nat}

-- @2458 一类同它的某个真部等势，当且仅当加一关系把它的数送回自身。|只对确有代表的数作断言，逐项使用去掉一项的定义。
theorem fixedOnce (F : A → Prop) :
    Reflects F ↔ forward 1 (numberExtension F) (numberExtension F) := by
  rw [reflectionTest,signedUnit,← incrementTest]
  constructor
  · intro e
    exact e.symm ▸ (classTest F F).mpr rfl
  · intro step
    funext G
    apply propext
    rw [classTest,incrementTest]
    have h := (incrementTest _ _).mp step
    exact ⟨fun next => (extensionCounting A).nextUnique next h,fun e => e.symm ▸ h⟩

-- @2458 同真部等势恰好让每个有限的正向步数都能走完且终值就是起值。|把「有该终值」和「没有别的终值」一起写出。底域不必预先给出无穷余项。
theorem fixedAll (F : A → Prop) : Reflects F ↔
    ∀ (k : Nat) (y : Bundle A), forward k y (numberExtension F) ↔ y = numberExtension F := by
  constructor
  · intro h k y
    have fixi : forward k (numberExtension F) (numberExtension F) := by
      induction k with
      | zero => exact ⟨⟨F,rfl⟩,rfl⟩
      | succ k ih => exact ⟨_,ih,signedUnit.mp ((fixedOnce F).mp h)⟩
    exact ⟨fun t => (signedPairing k).1 t fixi, by rintro rfl; exact fixi⟩
  · exact fun h => (fixedOnce F).mpr ((h 1 _).mpr rfl)

/- Whitehead & Russell, Principia Mathematica III, *301, *302·01–03, *303·01.
   Powers are indexed by all natural numbers. No claim here about existence
   at a particular type in the ramified hierarchy. -/
def power (R : A → A → Prop) : Nat → A → A → Prop
  | 0, x, y => inField R x ∧ x = y
  | i+1, x, y => ∃ z, power R i x z ∧ R z y

def Reduced (p q m n : Nat) :=
  Nat.gcd p q = 1 ∧ ∃ k, 0 < k ∧ m = k*p ∧ n = k*q

def measures (m n : Nat) (R S : A → A → Prop) :=
  ∃ p q, Reduced p q m n ∧ ∃ x y, power R q x y ∧ power S p x y

-- @2465 两数的最大公因数是一，恰好表示共同因子只能是一。|把 *302·01 的互素条件转成交给自然数库计算的形式。零未被预先删去。
theorem common : Nat.gcd m n = 1 ↔ ∀ t : Nat, t ∣ m → t ∣ n → t = 1 := by
  refine ⟨fun e _ h k => Nat.dvd_one.mp (e ▸ Nat.dvd_gcd h k),?_⟩
  exact fun h => h _ (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)

-- @2465 从互素对和正因子还原原数，因子必为原数的最大公因数。|用到非零因子，因此零零没有最简项。
theorem factor (r : Reduced p q m n) :
    0 < Nat.gcd m n ∧ m = Nat.gcd m n * p ∧ n = Nat.gcd m n * q := by
  obtain ⟨h,k,hk,rfl,rfl⟩ := r
  rw [Nat.gcd_mul_left,h,Nat.mul_one]
  exact ⟨hk,rfl,rfl⟩

-- @2465 存在最简项，当且仅当原来至少有一个数为正。|只一项为零可以约成零比一或一比零。
theorem reducible : (∃ p q, Reduced p q m n) ↔ Valid m n := by
  constructor
  · rintro ⟨p,q,r⟩
    have h := (factor r).1
    cases m <;> cases n <;> first | exact Or.inl (Nat.succ_pos _) | exact Or.inr (Nat.succ_pos _) | exact False.elim (Nat.lt_irrefl 0 h)
  · intro v
    have pos := v.elim (Nat.gcd_pos_of_pos_left n) (Nat.gcd_pos_of_pos_right m)
    obtain ⟨p,h⟩ := Nat.gcd_dvd_left m n
    obtain ⟨q,k⟩ := Nat.gcd_dvd_right m n
    refine ⟨p,q,?_,_,pos,h,k⟩
    have e := Nat.gcd_mul_left (Nat.gcd m n) p q
    rw [← h,← k] at e
    exact Nat.mul_left_cancel pos (e.symm.trans (Nat.mul_one _).symm)

-- @2465 同一原数对的任意两个最简项逐项相同。|取公共因子再消去它，不用给「约分」指定算法。
theorem only (r : Reduced p q m n) (s : Reduced a b m n) : p = a ∧ q = b := by
  obtain ⟨pos,h,k⟩ := factor r
  exact ⟨Nat.mul_left_cancel pos (h.symm.trans (factor s).2.1),
    Nat.mul_left_cancel pos (k.symm.trans (factor s).2.2)⟩

-- @2463 按卷三的约分条款，零比零不联系任何两个关系。|这与把第七章的整数等式用于零零所得的全关系分别成立。
theorem empty (R S : A → A → Prop) : ¬ measures 0 0 R S := by
  rintro ⟨p,q,r,_⟩
  exact Nat.lt_irrefl 0 (factor r).1

-- @2465 已给一个最简项后，只需检验两种幂是否有一个共同的有序对。|保留某一对即可的存在量词。分母数左边关系的步数。
theorem bySteps (r : Reduced p q m n) (R S : A → A → Prop) :
    measures m n R S ↔ ∃ x y, power R q x y ∧ power S p x y := by
  constructor
  · rintro ⟨i,j,s,h⟩
    obtain ⟨rfl,rfl⟩ := only s r
    exact h
  · exact fun h => ⟨p,q,r,h⟩

def move (t x y : Nat) := y = x+t

-- @2465 每步加 t，在任一起点走 i 步就多出 i 乘 t。|以自然数作单向轨道，包括步长为零。所有点都在关系的场中。
theorem repeatMove (t i x y : Nat) : power (move t) i x y ↔ y = x+i*t := by
  induction i generalizing y with
  | zero =>
    rw [power,Nat.zero_mul,Nat.add_zero]
    exact ⟨fun h => h.2.symm,fun h => ⟨Or.inl ⟨_,rfl⟩,h.symm⟩⟩
  | succ i ih =>
    rw [power,Nat.succ_mul,← Nat.add_assoc]
    constructor
    · rintro ⟨z,h,k⟩
      exact k.trans (congrArg (· + t) ((ih z).mp h))
    · exact fun h => ⟨_,(ih _).mpr rfl,h⟩

-- @2465 固定两种步长时，卷三的测量关系恰好等于先剔除零零再用《导论》的整数等式。|本例只看自然数上反复加定数。无需假定所有关系都可以这样度量。
theorem measured (m n a b : Nat) :
    measures m n (move a) (move b) ↔ Valid m n ∧ ratio m n a b := by
  by_cases v : Valid m n
  · obtain ⟨p,q,r⟩ := reducible.mpr v
    rw [bySteps r,and_iff_right v]
    obtain ⟨_,k,hk,rfl,rfl⟩ := r
    unfold ratio
    rw [Nat.mul_assoc,Nat.mul_assoc]
    constructor
    · rintro ⟨x,y,h,g⟩
      exact congrArg (k*·) (Nat.add_left_cancel (((repeatMove ..).mp h).symm.trans
        ((repeatMove ..).mp g)))
    · intro e
      exact ⟨0,_,(repeatMove ..).mpr rfl,(repeatMove ..).mpr
        (congrArg (0+·) (Nat.mul_left_cancel hk e))⟩
  · exact ⟨fun ⟨i,j,r,_⟩ => False.elim (v (reducible.mp ⟨i,j,r⟩)),fun h => False.elim (v h.1)⟩

-- @2465 把原来两数同乘一个正数，原有最简项仍是最简项。|只用正数，不能借乘零把任意两对变成同一对。
theorem scale (r : Reduced p q m n) {k : Nat} (hk : 0 < k) :
    Reduced p q (k*m) (k*n) := by
  obtain ⟨h,l,hl,rfl,rfl⟩ := r
  exact ⟨h,k*l,Nat.mul_pos hk hl,(Nat.mul_assoc ..).symm,(Nat.mul_assoc ..).symm⟩

-- @2465 有效的两对若交叉积相同，一对的最简项也可用于另一对。|先放大成完全相同的数对再用唯一性。单零的情形也包括在内。
theorem transfer (r : Reduced p q a b) (w : Valid c d) (e : a*d = c*b) :
    Reduced p q c d := by
  have v : Valid a b := reducible.mp ⟨p,q,r⟩
  obtain ⟨i,j,s⟩ := reducible.mpr w
  have t : p = i ∧ q = j := by
    by_cases h : 0 < a
    · have l : 0 < c := by
        by_cases g : c = 0
        · rw [g,Nat.zero_mul] at e
          exact False.elim ((Nat.ne_of_gt (Nat.mul_pos h (w.resolve_left
            (by rw [g]; exact Nat.lt_irrefl _)))) e)
        · omega
      have h₁ := scale r l
      rw [Nat.mul_comm c a,← e] at h₁
      exact only h₁ (scale s h)
    · have g : a = 0 := by omega
      have hb := v.resolve_left h
      rw [g,Nat.zero_mul] at e
      have hc := (Nat.mul_eq_zero.mp e.symm).resolve_right (Nat.ne_of_gt hb)
      have hd := w.resolve_left (by rw [hc]; exact Nat.lt_irrefl _)
      rw [g] at r
      rw [hc] at s
      have h₁ := scale r hd
      rw [Nat.mul_zero,Nat.mul_comm d b] at h₁
      have h₂ := scale s hb
      rw [Nat.mul_zero] at h₂
      exact only h₁ h₂
  rw [t.1,t.2]
  exact s

-- @2465 设自然数对 (a,b)、(c,d) 各至少有一个正项。以自然数为关系的载体，两对数所定的测量比谓词相等，当且仅当 ad=cb。|Lean 原声明的 measures (A := Nat) 固定了关系的载体。必要方向使用自然数平移作试验，充分方向另有适用于任意载体的证明。
theorem measuredSame (v : Valid a b) (w : Valid c d) :
    measures (A := Nat) a b = measures c d ↔ a*d = c*b := by
  constructor
  · intro h
    apply (sameRatio v w).mp
    funext i j
    apply propext
    have e := measured a b i j
    rw [h,measured,and_iff_right v,and_iff_right w] at e
    exact e.symm
  · intro h
    obtain ⟨p,q,r⟩ := reducible.mpr v
    funext R S
    exact propext ((bySteps r R S).trans (bySteps (transfer r w h) R S).symm)

-- @2465 《导论》的等式对任意两对原数给同一关系，当且仅当交叉积相等且两对在是否同为零上相合。|一对双零时只验交叉积会把所有关系误合在一起。
theorem completeTest (a b c d : Nat) :
    ratio a b = ratio c d ↔ a*d = c*b ∧ (Valid a b ↔ Valid c d) := by
  have test (i j : Nat) : Valid i j ↔ ¬ (ratio i j 1 0 ∧ ratio i j 0 1) := by
    simp only [Valid,ratio,Nat.mul_zero,Nat.mul_one]
    omega
  constructor
  · intro e
    have h : ratio a b a b := Nat.mul_comm ..
    rw [e] at h
    exact ⟨(Nat.mul_comm _ _).trans h,by rw [test,test c d,e]⟩
  · rintro ⟨h,t⟩
    by_cases v : Valid a b
    · exact (sameRatio v (t.mp v)).mpr h
    · have w := mt t.mpr v
      unfold Valid at v w
      rw [show a = 0 by omega,show b = 0 by omega,show c = 0 by omega,show d = 0 by omega]

-- @2471 两个有效比通分求和，所得数对有效恰当至少一个分母为正。|这给出双无穷这一算式失败的全部条件。只谈原来的公式。
theorem sumValid (v : Valid a b) (w : Valid c d) :
    Valid (a*d+c*b) (b*d) ↔ 0 < b ∨ 0 < d := by
  constructor
  · intro ok
    cases b <;> cases d <;> first | exact Or.inl (Nat.succ_pos _) | exact Or.inr (Nat.succ_pos _) | simp [Valid] at ok
  · rintro (h|h)
    · exact w.elim (fun k => Or.inl (Nat.add_pos_right _ (Nat.mul_pos k h)))
        (fun k => Or.inr (Nat.mul_pos h k))
    · exact v.elim (fun k => Or.inl (Nat.add_pos_left (Nat.mul_pos k h) _))
        (fun k => Or.inr (Nat.mul_pos k h))

-- @2471 给分母正的任何比加上一个无穷比，照通分式所得关系总是同一个无穷比。|连零和一的和也无法区分，故以无穷比作增量不保单射。
theorem addingTop (h : 0 < b) (k : 0 < c) :
    ratio (a*0+c*b) (b*0) = ratio 1 0 := by
  exact (sameRatio ((sumValid (a:=a) (d:=0) (Or.inr h) (Or.inl k)).mpr (Or.inl h))
    (Or.inl (by decide))).mpr (by simp)

namespace Crossings

/-- Infinite series numbered from index 0, so f 0 is the book's first term.
In our model every term of the series has an immediate successor. -/
def next (f : Nat → A) (x y : A) := ∃ i, f i = x ∧ f (i+1) = y

-- @2465 沿无重复序列的相邻关系走 k 步，首尾恰在下标相差 k 的两处。|零步也只联系场中各项和它自身。取 0 作第 1 项的下标。
theorem along (f : Nat → A) (inj : ∀ {i j}, f i = f j → i = j)
    (k : Nat) (x y : A) :
    power (next f) k x y ↔ ∃ i, f i = x ∧ f (i+k) = y := by
  induction k generalizing y with
  | zero =>
    rw [power]
    constructor
    · rintro ⟨(⟨_,i,rfl,_⟩|⟨_,i,_,rfl⟩),rfl⟩
      · exact ⟨i,rfl,rfl⟩
      · exact ⟨i+1,rfl,rfl⟩
    · rintro ⟨i,rfl,rfl⟩
      exact ⟨Or.inl ⟨_,i,rfl,rfl⟩,rfl⟩
  | succ k ih =>
    rw [power]
    constructor
    · rintro ⟨z,u,j,b,c⟩
      obtain ⟨i,a,h⟩ := (ih _).mp u
      have e := inj (b.trans h.symm)
      subst j
      exact ⟨i,a,c⟩
    · rintro ⟨i,rfl,rfl⟩
      exact ⟨_,(ih _).mpr ⟨i,rfl,rfl⟩,i+k,rfl,rfl⟩

def P (i : Nat) := (i,0)
def Q (j : Nat) : Nat × Nat :=
  if j = 0 then P 0 else if j = 5 then P 4 else if j = 8 then P 10
    else if j = 24 then P 12 else (j,1)

-- @2465 第二条序列的不同位置都有不同的项。|把非公共项标成 1，公共项标成 0。
theorem injQ {i j : Nat} (e : Q i = Q j) : i = j := by
  unfold Q P at e
  repeat' split at e
  all_goals simp at e <;> omega

-- @2465 依卷三第 261 页，两序列恰在各自第 (1,1)、(5,6)、(11,9)、(13,25) 项会合。|式子里的两个下标都从 0 数起，故每一坐标比印数少一。
theorem shared (i j : Nat) :
    P i = Q j ↔
    (i = 0 ∧ j = 0) ∨ (i = 4 ∧ j = 5) ∨ (i = 10 ∧ j = 8) ∨ (i = 12 ∧ j = 24) := by
  unfold Q P
  repeat' split
  all_goals simp_all

def Gap (p q : Nat) := ∃ x y, power (next P) q x y ∧ power (next Q) p x y

-- @2465 从同一项出发又落在同一项，两列的步数 (p,q) 恰有以下可能，(0,0)、(5,4)、(8,10)、(24,12)、(3,6)、(19,8)、(16,2)。|各组先写第二条序列的步数。尚未要求互素。
theorem gaps (p q : Nat) : Gap p q ↔
    (p = 0 ∧ q = 0) ∨ (p = 5 ∧ q = 4) ∨ (p = 8 ∧ q = 10) ∨ (p = 24 ∧ q = 12) ∨
    (p = 3 ∧ q = 6) ∨ (p = 19 ∧ q = 8) ∨ (p = 16 ∧ q = 2) := by
  have t := along P (fun h => congrArg Prod.fst h)
  have u := along Q injQ
  have existsGap (i j : Nat) (h : P i = Q j) (k : P (i+q) = Q (j+p)) : Gap p q :=
    ⟨P i,P (i+q),(t ..).mpr ⟨i,rfl,rfl⟩,(u ..).mpr ⟨j,h.symm,k.symm⟩⟩
  constructor
  · rintro ⟨x,y,g,h⟩
    obtain ⟨i,rfl,rfl⟩ := (t ..).mp g
    obtain ⟨j,b,c⟩ := (u ..).mp h
    have st := (shared ..).mp b.symm
    have en := (shared ..).mp c.symm
    rcases st with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases en with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩
    all_goals
      have remove (i j k : Nat) (h : i+j = k) : j = k-i := by omega
      have e₁ := remove _ _ _ h₁
      have e₂ := remove _ _ _ h₂
      rw [e₁,e₂]
      first | decide | exfalso; omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact existsGap 0 0 rfl rfl
    · exact existsGap 0 0 rfl rfl
    · exact existsGap 0 0 rfl rfl
    · exact existsGap 0 0 rfl rfl
    · exact existsGap 4 5 rfl rfl
    · exact existsGap 4 5 rfl rfl
    · exact existsGap 10 8 rfl rfl

-- @2465 逐一检验交点，互素步数只有五比四与十九比八两组。|后一组从第一条序列的第 5 项走到第 13 项，第二条从第 6 项走到第 25 项。
theorem primeGaps (p q : Nat) : Nat.gcd p q = 1 ∧ Gap p q ↔
    (p = 5 ∧ q = 4) ∨ (p = 19 ∧ q = 8) := by
  rw [gaps]
  constructor
  · rintro ⟨h,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    all_goals first | decide | exact False.elim (absurd h (by decide))
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide

-- @2465 这个交点模型确能同时给出五比四与十九比八。八步对十步和二十四步对十二步虽能会合，按 *303·01 约分检验都失败。|重查卷三第 261–262 页的例子。保留「有多个比」这一论点。
theorem printed :
    let R := next P
    let S := next Q
    measures 5 4 R S ∧ measures 19 8 R S ∧
    (Gap 8 10 ∧ ¬ measures 8 10 R S) ∧ (Gap 24 12 ∧ ¬ measures 24 12 R S) := by
  dsimp only
  have a : Reduced 5 4 5 4 := ⟨by decide,1,by decide,rfl,rfl⟩
  have b : Reduced 19 8 19 8 := ⟨by decide,1,by decide,rfl,rfl⟩
  have c : Reduced 4 5 8 10 := ⟨by decide,2,by decide,rfl,rfl⟩
  have d : Reduced 2 1 24 12 := ⟨by decide,12,by decide,rfl,rfl⟩
  rw [bySteps a,bySteps b,bySteps c,bySteps d]
  change Gap 5 4 ∧ Gap 19 8 ∧ (Gap 8 10 ∧ ¬ Gap 4 5) ∧ (Gap 24 12 ∧ ¬ Gap 2 1)
  exact ⟨(gaps ..).mpr (by decide),(gaps ..).mpr (by decide),
    ⟨(gaps ..).mpr (by decide),mt (gaps ..).mp (by decide)⟩,
    ⟨(gaps ..).mpr (by decide),mt (gaps ..).mp (by decide)⟩⟩

end Crossings

namespace Marked

open PhilosophyLean.Frege.Book.Signed

/- Compare a singleton {zero-ratio} as in PM III *310, *311, *313
   with the empty lower segment used for 0 in Signed.M.
   none represents the zero ratio only here. Option Pos are written
   fractions; the sets being compared are sets of Option Point. -/
def Live (X : Cut lt) := ∃ a : Pos, X.val (atRatio a)
def mark (X : Cut lt) : Option Point → Prop
  | none => ¬ Live X
  | some x => X.val x

def add : Option Pos → Option Pos → Option Pos
  | none, b => b
  | some a, none => some a
  | some a, some b => some (plus a b)

def mul : Option Pos → Option Pos → Option Pos
  | some a, some b => some (times a b)
  | _, _ => none

def value : Option Pos → Option Point := Option.map atRatio

def paired (op : Option Pos → Option Pos → Option Pos) (X Y : Cut lt)
    (z : Option Point) :=
  ∃ a b, mark X (value a) ∧ mark Y (value b) ∧ z = value (op a b)

-- @2488 空段的标记只有一项，即零比。每段至少有一个可写出的标记项。|一元类在空段的位置上使用。正数保留原先的正比，没有添零。
theorem present (X : Cut lt) :
    (∀ z, mark emptyCut z ↔ z = none) ∧ ∃ a, mark X (value a) := by
  constructor
  · intro z
    cases z with
    | none => exact ⟨fun _ => rfl,fun _ ⟨_,h⟩ => h⟩
    | some p => exact ⟨fun h => False.elim h,fun h => nomatch h⟩
  · by_cases s : Live X
    · obtain ⟨a,h⟩ := s
      exact ⟨some a,h⟩
    · exact ⟨none,s⟩

-- @2488 标记后的集合相同恰当两个下段相同。|从正比部分即可读回原段，明写的零仅用来参加算术。
theorem faithful (X Y : Cut lt) : mark X = mark Y ↔ X = Y := by
  constructor
  · intro e
    exact Subtype.eq (funext fun p => congrFun e (some p))
  · exact congrArg mark

-- @2488 和段有正比恰当至少一个原段有正比。积段有正比恰当两个原段都有正比。|这里取扩充到零的两种非负数运算。
theorem signs (X Y : Cut lt) :
    (Live (sumCut X Y) ↔ Live X ∨ Live Y) ∧
    (Live (prodCut X Y) ↔ Live X ∧ Live Y) := by
  constructor
  · constructor
    · rintro ⟨p,h|h|⟨a,b,h,_,_⟩⟩
      · exact Or.inl ⟨p,h⟩
      · exact Or.inr ⟨p,h⟩
      · exact Or.inl ⟨a,h⟩
    · rintro (⟨p,h⟩|⟨p,h⟩)
      · exact ⟨p,Or.inl h⟩
      · exact ⟨p,Or.inr (Or.inl h)⟩
  · constructor
    · rintro ⟨_,a,b,h,k,_⟩
      exact ⟨⟨a,h⟩,⟨b,k⟩⟩
    · rintro ⟨⟨a,h⟩,⟨b,k⟩⟩
      exact ⟨_,a,b,h,k,rfl⟩

-- @2488 用一元类作零，所有标记逐对相加，所得集合恰为另一种表示的和段加上应有的标记。|原段非空时只取各自的正比。某项为零时靠零比给出另一项，包括零加零。
theorem addition (X Y : Cut lt) : paired add X Y = mark (sumCut X Y) := by
  funext z
  apply propext
  constructor
  · rintro ⟨a,b,h,k,rfl⟩
    match a,b with
    | none,none =>
      exact fun s => ((signs X Y).1.mp s).elim h k
    | some _,none => exact Or.inl h
    | none,some _ => exact Or.inr (Or.inl k)
    | some a,some b => exact Or.inr (Or.inr ⟨a,b,h,k,rfl⟩)
  · cases z with
    | none =>
      intro h
      exact ⟨none,none,fun p => h ((signs X Y).1.mpr (Or.inl p)),
        fun p => h ((signs X Y).1.mpr (Or.inr p)),rfl⟩
    | some x =>
      obtain ⟨p,rfl⟩ := writePoint x
      rintro (a|a|⟨i,j,u,v,e⟩)
      · by_cases hy : Live Y
        · obtain ⟨q,b⟩ := hy
          obtain ⟨i,j,u,v,e⟩ := (cutOperations X Y).1.1 _ _ (larger p q) ⟨p,q,a,b,rfl⟩
          exact ⟨some i,some j,u,v,congrArg some e⟩
        · exact ⟨some p,none,a,hy,rfl⟩
      · by_cases hx : Live X
        · obtain ⟨q,b⟩ := hx
          have l := larger p q
          rw [plusComm] at l
          obtain ⟨i,j,u,v,e⟩ := (cutOperations X Y).1.1 _ _ l ⟨q,p,b,a,rfl⟩
          exact ⟨some i,some j,u,v,congrArg some e⟩
        · exact ⟨none,some p,hx,a,rfl⟩
      · exact ⟨some i,some j,u,v,congrArg some e⟩

-- @2488 用一元类作零，逐对相乘也给出另一种表示的积段加上应有的标记。|有零因子便只有零比，不能把这句话误读为没有项。
theorem multiplication (X Y : Cut lt) : paired mul X Y = mark (prodCut X Y) := by
  funext z
  apply propext
  constructor
  · rintro ⟨a,b,h,k,rfl⟩
    match a,b with
    | none,_ => exact fun s => h (((signs X Y).2.mp s).1)
    | some _,none => exact fun s => k (((signs X Y).2.mp s).2)
    | some a,some b => exact ⟨a,b,h,k,rfl⟩
  · cases z with
    | none =>
      intro h
      by_cases x : Live X
      · obtain ⟨a,u⟩ := present X |>.2
        refine ⟨a,none,u,fun k => h ((signs X Y).2.mpr ⟨x,k⟩),?_⟩
        cases a <;> rfl
      · obtain ⟨a,u⟩ := present Y |>.2
        exact ⟨none,a,x,u,rfl⟩
    | some x =>
      rintro ⟨a,b,h,k,e⟩
      exact ⟨some a,some b,h,k,congrArg some e⟩

end Marked

-- @2521 正整数对若约成互素的一对，约后两数仍为正，且所得比不变。|复用卷三 *302 的约分标准，作为解释第 84 页排法的旁证。
theorem alsoPositive (x : Pos) (r : Reduced p q x.m x.n) :
    ∃ y : Pos, y.m = p ∧ y.n = q ∧ atRatio x = atRatio y := by
  obtain ⟨_,k,_,e,f⟩ := r
  have hp : 0 < p := Nat.pos_of_ne_zero (by
    intro z
    rw [z,Nat.mul_zero] at e
    exact Nat.ne_of_gt x.pm e)
  have hq : 0 < q := Nat.pos_of_ne_zero (by
    intro z
    rw [z,Nat.mul_zero] at f
    exact Nat.ne_of_gt x.pn f)
  refine ⟨⟨p,q,hp,hq⟩,rfl,rfl,pointEq.mpr ?_⟩
  change x.m * q = p * x.n
  rw [e,f,Nat.mul_assoc,Nat.mul_left_comm p]

-- @2521 每个正比的第一次出现恰为分子分母互素的写法。|用较小的分子分母和优先，其次分子小者优先。不再需要另外假定每个比只写一次。
theorem reducedCode (x : Pos) :
    rank (atRatio x) = pairCode x.m x.n ↔ Nat.gcd x.m x.n = 1 := by
  obtain ⟨⟨u,e,c⟩,least⟩ := Classical.choose_spec (firstOccurrence (atRatio x))
  change pairCode u.m u.n = rank (atRatio x) at c
  change ∀ l, occurs (atRatio x) l → rank (atRatio x) ≤ l at least
  constructor
  · intro h
    obtain ⟨i,j,r⟩ := reducible.mpr (show Valid x.m x.n from Or.inl x.pm)
    obtain ⟨y,rfl,rfl,eq⟩ := alsoPositive x r
    obtain ⟨cop,k,pos,f,g⟩ := r
    have cmp := h ▸ least _ (show occurs (atRatio x) (pairCode y.m y.n) from ⟨y,eq,rfl⟩)
    have lm : y.m ≤ x.m := by rw [f]; exact Nat.le_mul_of_pos_left _ pos
    have ln : y.n ≤ x.n := by rw [g]; exact Nat.le_mul_of_pos_left _ pos
    have bound := mt (codeOrder y.m y.n x.m x.n).mpr (Nat.not_lt_of_ge cmp)
    have a : x.m = y.m := by omega
    have b : x.n = y.n := by omega
    rw [a,b]
    exact cop
  · intro cop
    have r : Reduced x.m x.n x.m x.n :=
      ⟨cop,1,Nat.zero_lt_one,(Nat.one_mul _).symm,(Nat.one_mul _).symm⟩
    obtain ⟨_,k,pos,f,g⟩ := transfer r (Or.inl u.pm) (pointEq.mp e)
    have lm : x.m ≤ u.m := by rw [f]; exact Nat.le_mul_of_pos_left _ pos
    have ln : x.n ≤ u.n := by rw [g]; exact Nat.le_mul_of_pos_left _ pos
    refine Nat.le_antisymm (least _ ⟨x,rfl,rfl⟩) ?_
    rw [← c]
    exact Nat.le_of_not_lt (mt (codeOrder u.m u.n x.m x.n).mp (by omega))

-- @2521 一比一与二比二的首见码都是五，二比二自己的码却是十八。|这是带空档的序码，五也不是罗素数列中的第五个位置。
theorem duplicateOne :
    let x : Pos := ⟨1,1,by decide,by decide⟩
    let y : Pos := ⟨2,2,by decide,by decide⟩
    rank (atRatio x) = 5 ∧ rank (atRatio y) = 5 ∧ pairCode 2 2 = 18 := by
  intro x y
  have h : rank (atRatio x) = 5 := (reducedCode x).mpr (by decide)
  have eq : atRatio y = atRatio x := pointEq.mpr (by decide)
  exact ⟨h,(congrArg rank eq).trans h,rfl⟩

end Recheck.Ratios
