import PhilosophyLean.HegelLogicSystem
import PhilosophyLean.HegelSyllogism

namespace Recheck.WdL
open PhilosophyLean.HegelLogic

variable {X F I : Type}

-- @1446 能取一种读法逐项恢复来源，且读法不分辨等内容结果，恰在凡否定结果逐项相同则来源也逐项相同时。|反向把所有相符来源的规定汇集起来。可逆性因而要求不许合并任何两个有差别的来源，强于仅仅留下痕迹。
theorem retainingExactly (neg : (F → Prop) → I → Prop) :
    (∃ read, RetainsSource neg read) ↔
      (∀ p q, SameContent (neg p) (neg q) → SameContent p q) := by
  constructor
  · rintro ⟨read,restore,respect⟩ p q e i
    exact ((restore p i).symm.trans (respect _ _ e i)).trans (restore q i)
  · intro h
    refine ⟨fun r i => ∃ p, SameContent (neg p) r ∧ p i,?_,?_⟩
    · intro p i
      constructor
      · rintro ⟨q,e,v⟩
        exact (h q p e i).mp v
      · exact fun v => ⟨p,fun _ => Iff.rfl,v⟩
    · intro r s e i
      constructor
      · rintro ⟨p,d,v⟩
        exact ⟨p,fun j => (d j).trans (e j),v⟩
      · rintro ⟨p,d,v⟩
        exact ⟨p,fun j => (d j).trans (e j).symm,v⟩

-- @1452 若有与无在已列规定上相同，则可作两幅图。两图都使每个出发项恰有一个去处，每一步都保全已列规定，其中一图让有与无双向互过，另一图不满足双向互过。|对给定的任何两组等内容成立。若另禁止自返，只有两个位置时，反向去处已被强制，参 RevisitHegel.twoPositions。
theorem twoCompletions (v : Pole → F → Prop)
    (same : SameContent (v .being) (v .nothing)) :
    let ok := fun r : Pole → Pole → Prop =>
      (∀ x, ∃ y, r x y ∧ ∀ z, r x z → z = y) ∧
      (∀ x y, r x y → SameContent (v x) (v y))
    ∃ r s, ok r ∧ ok s ∧ BothWays r ∧ ¬ BothWays s := by
  intro ok
  let other : Pole → Pole := fun x => match x with
    | .being => .nothing
    | .nothing => .being
  refine ⟨fun x y => y = other x,fun x y => y = x,⟨?_,?_⟩,⟨?_,?_⟩,⟨rfl,rfl⟩,?_⟩
  · exact fun x => ⟨other x,rfl,fun _ h => h⟩
  · rintro x _ rfl
    cases x
    · exact same
    · exact fun i => (same i).symm
  · exact fun x => ⟨x,rfl,fun _ h => h⟩
  · rintro x _ rfl i
    exact Iff.rfl
  · intro h
    cases h.1

-- @1469 锁定发生和消逝这两个方向，能从保留下来的环节回读一项判断，恰在换一个方向不改变判断时。|判断只须在确为方向的有序对上读对。刻画去掉方向的代价，未从环节集合中推出定有。
theorem survives {r : Pole → Pole → Prop} (both : BothWays r)
    (p : Pole × Pole → Prop) :
    (∃ read : (Pole → Prop) → Prop,
      ∀ d, IsDirection r d → (read (MomentsOf d) ↔ p d)) ↔
    (p (.being,.nothing) ↔ p (.nothing,.being)) := by
  constructor
  · rintro ⟨read,h⟩
    have e : MomentsOf (.being,.nothing) = MomentsOf (.nothing,.being) :=
      funext (fun _ => propext or_comm)
    have a := h (.being,.nothing) ⟨both.2,by decide⟩
    rw [e] at a
    exact a.symm.trans (h (.nothing,.being) ⟨both.1,by decide⟩)
  · intro e
    refine ⟨fun _ => p (.being,.nothing),?_⟩
    rintro ⟨(_|_),(_|_)⟩ h
    · exact (h.2 rfl).elim
    · exact Iff.rfl
    · exact e
    · exact (h.2 rfl).elim

open PureQuantity

-- @1517 若一个判断在给定全无标记的历程上正确地判为处处无标记，无论查到第几项，它都不能仅根据这份有限记录保证对所有相同记录的历程判对。|这里的全无标记不是关于一切可能直观的模态断定。反例只让一个未检查的位置出现标记。
theorem silenceAtAnyDepth (x : Trace) (hx : ∀ i, x i = false) (n : Nat) :
    ∃ y, record n y = record n x ∧ (∃ j, y j = true) ∧
      ¬(∀ z : Trace, record n z = record n x → ∀ j, z j = false) := by
  have eq := beforeChange x (Nat.le_refl n)
  have on : changeAt x n n = true := by simp [changeAt,hx]
  exact ⟨changeAt x n,eq,⟨n,on⟩,fun h => Bool.false_ne_true ((h _ eq n).symm.trans on)⟩

-- @1526 任取一组标志，固定一份已有记录，对每个标志都有仍在原支内且以它为下一项的延续。两条这样的延续到下一层仍同支，恰在下一项相同。|分支数由标志类型给出。这里将二分推广到任意标志，每个标志均能使用仍是模型的许可。
theorem anyAlphabet {A : Type} (x : Nat → A) (n : Nat) :
    let agree := fun (m : Nat) (u v : Nat → A) => ∀ i, i < m → u i = v i
    (∀ a, ∃ y, agree n y x ∧ y n = a) ∧
    (∀ y z, agree n y x → agree n z x → (agree (n+1) y z ↔ y n = z n)) := by
  intro agree
  constructor
  · intro a
    refine ⟨fun i => if i = n then a else x i,?_,if_pos rfl⟩
    exact fun _ h => if_neg (Nat.ne_of_lt h)
  · intro y z l r
    refine ⟨fun e => e n (Nat.lt_succ_self _),?_⟩
    intro e i hi
    by_cases ie : i = n
    · exact ie.symm ▸ e
    · exact (l i (by omega)).trans (r i (by omega)).symm

-- @1535 若第一套自然数读数 d 取遍所有自然数，每个在 d 下成立的加法关系在读数 e 下也成立，且有一项在两套读数中同为一，则两套读数逐项相等。|这里只要求和式沿一个方向保持，不需另给单射性。充足的可实现量和共同的单位都另行说明。
theorem normalizedScale (d e : X → Nat)
    (full : ∀ n, ∃ x, d x = n)
    (respects : ∀ x y z, d z = d x + d y → e z = e x + e y)
    (u : X) (one : d u = 1) (fixed : e u = 1) :
    ∀ x, d x = e x := by
  have step : ∀ n, ∀ x, d x = n → e x = n := by
    intro n
    induction n with
    | zero =>
      intro x h
      have eq := respects x x x (by omega)
      omega
    | succ k ih =>
      intro x h
      obtain ⟨y,hy⟩ := full k
      rw [respects y u x (by omega),ih y hy,fixed]
  exact fun x => (step _ x rfl).symm

-- @1542 两种编号的严格比较一致，且每个已有的正编号之前都有紧邻的前一级，便逐处同号。|不要求无穷多个等级，也不预设每级只有一个对象。补上每一个已有正编号的前一级才保证从零起不跳级。
theorem finiteOrOpenRank (i j : X → Nat)
    (agrees : ∀ a b, i a < i b ↔ j a < j b)
    (left : ∀ x n, i x = n+1 → ∃ y, i y = n)
    (right : ∀ x n, j x = n+1 → ∃ y, j y = n) :
    ∀ x, i x = j x := by
  have lower : ∀ r s : X → Nat, (∀ a b, r a < r b → s a < s b) →
      (∀ x n, r x = n+1 → ∃ y, r y = n) → ∀ x, r x ≤ s x := by
    intro r s inc prev
    suffices aux : ∀ n x, r x = n → n ≤ s x from fun x => aux _ x rfl
    intro n
    induction n with
    | zero => exact fun _ _ => Nat.zero_le _
    | succ n ih =>
      intro x hx
      obtain ⟨y,hy⟩ := prev x n hx
      exact Nat.lt_of_le_of_lt (ih y hy) (inc y x (by omega))
  exact fun x => Nat.le_antisymm (lower i j (fun a b => (agrees a b).mp) left x)
    (lower j i (fun a b => (agrees a b).mpr) right x)

-- @1549 指标随自然数度数不减时，相邻两度的读数总不同，等价于较低和较高度数读数总不同。|单调性用在从相邻比较到跨级比较的方向。若用奇偶交替的指标，相邻可分而隔一级便相同。
theorem checkingNeighbours (read : Nat → Nat)
    (ordered : ∀ n, read n ≤ read (n+1)) :
    (∀ n, read n ≠ read (n+1)) ↔ (∀ a b, a < b → read a ≠ read b) := by
  constructor
  · intro step a b h
    have inc : ∀ n, read n < read (n+1) :=
      fun n => Nat.lt_of_le_of_ne (ordered n) (step n)
    apply Nat.ne_of_lt
    induction b with
    | zero => omega
    | succ k ih =>
      by_cases eq : a = k
      · subst a
        exact inc k
      · exact Nat.lt_trans (ih (by omega)) (inc k)
  exact fun h n => h _ _ (Nat.lt_succ_self _)

open Quantum InfiniteMath

-- @1579 七分之二的除法余数每六步复原，并且一至五步都不能使所有余数复原。|后一断定只需看初始余数。这里求的是余数序列的最小正周期。
theorem leastReturn :
    (∀ n, rest (n+6) = rest n) ∧
    (∀ k, 0 < k → (∀ n, rest (n+k) = rest n) → 6 ≤ k) := by
  refine ⟨fun n => (decimalCycle n).2.1,?_⟩
  intro k pos per
  have h := per 0
  have reject : ∀ k : Fin 6, 0 < k.val → rest (0+k.val) ≠ rest 0 := by decide
  exact Nat.le_of_not_lt (fun small => reject ⟨k,small⟩ pos h)

-- @1594 只要中间比的分母为正，交叉相乘的相等就能沿它传递。|把零对放在中间时，这个消去步骤失去前提。两端也需正分母才能普遍作分数比较。
theorem middleDenominator {p q r : Nat × Nat} (pos : 0 < q.2)
    (h : sameRatio p q) (k : sameRatio q r) : sameRatio p r := by
  unfold sameRatio at *
  apply Nat.mul_left_cancel pos
  calc
    _ = (p.1*q.2)*r.2 := by rw [Nat.mul_comm p.1 q.2,Nat.mul_assoc]
    _ = (q.1*p.2)*r.2 := congrArg (· * r.2) h
    _ = (q.1*r.2)*p.2 := Nat.mul_right_comm _ _ _
    _ = (r.1*q.2)*p.2 := congrArg (· * p.2) k
    _ = _ := by rw [Nat.mul_comm r.1 q.2,Nat.mul_assoc]

-- @1600 如以同一对端点计算，把中点写作起点加半个增量，则对称差与从起点向前所取的差恒等。|两倍中点为 2x+a、2y+b，等式同乘四避免取整。原反例在同一字母下改用了不同端点。
theorem sameEndpoints (x y a b : Int) :
    let X := 2*x+a
    let Y := 2*y+b
    (X+a)*(Y+b) - (X-a)*(Y-b) = 4*((x+a)*(y+b)-x*y) := by
  dsimp only
  rw [show 2*x+a+a = 2*(x+a) by omega,show 2*y+b+b = 2*(y+b) by omega,
    Int.add_sub_cancel,Int.add_sub_cancel,Int.mul_sub]
  have scale : ∀ p q : Int, (2*p)*(2*q) = 4*(p*q) := by
    intro p q
    rw [Int.mul_assoc,Int.mul_left_comm p 2,← Int.mul_assoc, show (2:Int)*2 = 4 by decide]
  rw [scale,scale]

/- 斯宾诺莎第 12 信。取外圆心 (4,0) 半径 4，内圆心 (6,0) 半径 1。
沿由内圆心到外圆周的射线取宽度，其中 D 是外端点到内圆心的距离。
把 (x/d,y/d) 记为分子对与正分母。下面只对不等式两边的非负量平方。 -/
def outer (x y d : Nat) := 0 < d ∧ x*x + y*y = 8*x*d
def distance2 (x y d : Nat) := x*x + y*y + 36*(d*d) - 12*x*d

-- @1585 对满足 d>0、x²+y²=8xd 的自然数 x、y、d，有 12xd ≤ x²+y²+36d²，且去分母后的距离平方 x²+y²+36d²−12xd 介于 4d² 与 36d² 之间，含两端。(0,0,1) 和 (8,0,1) 都满足外圆条件，距离平方分别为 36、4。|坐标原点向左平移过。Lean 验证去分母后距离平方的双侧界和取到这两个界的点。沿射线的解释与扣去半径的步骤在图解中列出。
theorem widthBounds :
    (∀ x y d, outer x y d →
      12*x*d ≤ x*x+y*y+36*(d*d) ∧
      4*(d*d) ≤ distance2 x y d ∧ distance2 x y d ≤ 36*(d*d)) ∧
    outer 0 0 1 ∧ outer 8 0 1 ∧ distance2 0 0 1 = 36 ∧ distance2 8 0 1 = 4 := by
  refine ⟨?_,⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide,by decide⟩
  intro x y d h
  have eq := h.2
  rw [Nat.mul_assoc 8, Nat.mul_left_comm 8] at eq
  have le : x ≤ 8*d := by
    by_cases hx : x = 0
    · omega
    · exact Nat.le_of_mul_le_mul_left (show x*x ≤ x*(8*d) by exact eq ▸ (Nat.le_add_right _ _)) (by omega)
  have hi := Nat.mul_le_mul_right d le
  rw [← Nat.mul_left_comm 8] at eq
  rw [Nat.mul_assoc 8] at hi
  unfold distance2
  rw [Nat.mul_assoc 12]
  have nonneg := Nat.zero_le (d*d)
  have prod := Nat.zero_le (x*d)
  omega

-- @1585 任给自然数 n，分母取 n²+1，两个坐标的分子取 8n² 和 8n，便在外圆上，并且到内圆心的距离平方为 4+32/(n²+1)。|直接用圆方程，补上原来只检验内圆点到外圆心读数的部分。此族不必走遍圆周。
theorem outerFamily (n : Nat) :
    let d := n*n+1
    let x := 8*(n*n)
    let y := 8*n
    outer x y d ∧ distance2 x y d = (4*d+32)*d := by
  intro d x y
  have eq : x*x+y*y = 8*x*d := by
    have h : 8*n*(8*n) = 8*x := by
      dsimp only [x]
      rw [Nat.mul_assoc 8 n,Nat.mul_left_comm n 8]
    change x*x+(8*n)*(8*n) = 8*x*(n*n+1)
    rw [h,Nat.mul_add,Nat.mul_one]
    have prod : x*x = 8*x*(n*n) := by rw [Nat.mul_assoc 8 x,Nat.mul_left_comm 8 x]
    rw [prod]
  refine ⟨⟨Nat.succ_pos _,eq⟩,?_⟩
  have xd : x*d = 8*(n*n*d) := Nat.mul_assoc _ _ _
  have dd : d*d = n*n*d + d := Nat.succ_mul _ _
  unfold distance2
  rw [eq,Nat.mul_assoc 8,Nat.mul_assoc 12,Nat.add_mul (4*d),Nat.mul_assoc 4]
  have nonneg := Nat.zero_le (n*n*d)
  have square := Nat.zero_le (n*n)
  omega

def widerThan (n p q : Nat) : Prop :=
  let d := n*n+1
  (p+q)*(p+q)*d < (4*d+32)*(q*q)

-- @1586 任意 m 小于 n，第 m 条射线上的间距严格超过某个正有理数，第 n 条不超过同一数。|直接给分界值 1+8/(m²+3)，用平方比较。即使只保留从任意序号开始的尾段，仍有无穷多种不同间距。
theorem separateWidths {m n : Nat} (h : m < n) :
    ∃ p q, 0 < p ∧ 0 < q ∧ widerThan m p q ∧ ¬widerThan n p q := by
  let d := m*m+1
  let q := d+2
  have crit : ∀ t, widerThan t (q+8) q ↔ (q+2)*(t*t+1) < q*q := by
    intro t
    have eq : (q+8+q)*(q+8+q) = 4*(q*q) + 32*(q+2) := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm q 8]
      omega
    unfold widerThan
    dsimp only
    rw [eq,Nat.add_mul,Nat.add_mul (4*_),
      Nat.mul_assoc 4,Nat.mul_assoc 4,Nat.mul_comm (q*q) (t*t+1),Nat.mul_assoc 32]
    omega
  refine ⟨q+8,q,Nat.succ_pos _,Nat.succ_pos _,(crit m).mpr ?_,fun f => ?_⟩
  · change (d+2+2)*d < (d+2)*(d+2)
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm d 2]
    omega
  · have larger := (crit n).mp f
    have sq := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right m (Nat.le_of_lt h))
      (Nat.mul_lt_mul_of_pos_left h (Nat.lt_of_le_of_lt (Nat.zero_le _) h))
    have le := Nat.mul_le_mul_left (q+2) (show d+1 ≤ n*n+1 by omega)
    have nneg := Nat.zero_le (m*m)
    have limit : q*q ≤ (q+2)*(d+1) := by
      change (d+2)*(d+2) ≤ (d+2+2)*(d+1)
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm d 2,Nat.mul_one]
      omega
    exact Nat.not_lt_of_ge (Nat.le_trans limit le) larger

-- @1586 任取自然数 n、p、q，令 d=n²+1。则 (p+q)²d² 严格小于 distance2(8n²,8n,d) 乘 q²，当且仅当判据 widerThan(n,p,q) 成立。|按去分母后的不等式比较，q 取零时仍有意义。要把 p/q 当作宽度试值还须 q 为正。
theorem widthTest (n p q : Nat) :
    let d := n*n+1
    (p+q)*(p+q)*(d*d) < distance2 (8*(n*n)) (8*n) d * (q*q) ↔
      widerThan n p q := by
  intro d
  have eq : distance2 (8*(n*n)) (8*n) d = (4*d+32)*d := (outerFamily n).2
  rw [eq,← Nat.mul_assoc,Nat.mul_right_comm (4*d+32)]
  exact ⟨Nat.lt_of_mul_lt_mul_right,fun h => Nat.mul_lt_mul_of_pos_right h (Nat.succ_pos _)⟩

-- @1586 任给自然数 k，都可取 N，使对每一对 N ≤ m < n，m²+1 和 n²+1 都大于 64k，且有正整数 p、q，使第 m 条射线的间距大于 p/q，第 n 条的间距却不大于它。|取 k 为正时，以外圆周端点到 (8,0) 的距离平方小于 1/k 为邻近条件。只断言任意小的这一段内有无穷多种，不声称枚举了连续统。
theorem nearNarrowEnd (k : Nat) :
    ∃ N, ∀ m n, N ≤ m → m < n →
      64*k < m*m+1 ∧ 64*k < n*n+1 ∧
      ∃ p q, 0 < p ∧ 0 < q ∧ widerThan m p q ∧ ¬widerThan n p q := by
  have sq : ∀ t : Nat, t ≤ t*t := by
    intro t
    cases t with
    | zero => exact Nat.le_refl _
    | succ t =>
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (t+1) (Nat.succ_le_succ (Nat.zero_le t))
  exact ⟨64*k,fun _ _ l h =>
    ⟨Nat.lt_succ_of_le (Nat.le_trans l (sq _)),
      Nat.lt_succ_of_le (Nat.le_trans (Nat.le_trans l (Nat.le_of_lt h)) (sq _)),separateWidths h⟩⟩

-- @1586 任取自然数 n，令 d=n²+1、x=8n²、y=8n，则 x ≤ 8d 且 (8d−x)²+y²=64d。|把等式除以 d² 得第 n 点到 (8,0) 的距离平方为 64/(n²+1)。前一不等式保证自然数的减法没有截去负值。
theorem endDistance (n : Nat) :
    let d := n*n+1
    let x := 8*(n*n)
    let y := 8*n
    x ≤ 8*d ∧ (8*d-x)*(8*d-x)+y*y = 64*d := by
  dsimp only
  have h : 8*n*(8*n) = 64*(n*n) := by
    rw [Nat.mul_assoc 8 n,Nat.mul_left_comm n 8,← Nat.mul_assoc,show 8*8=64 by decide]
  rw [h,Nat.mul_add 8,Nat.mul_add 64, Nat.add_sub_cancel_left]
  omega

-- @1612 任取自然数 a、b、c、d、k、m。若 c、b、d、k 为正且 acm=kbd，则 a、m 也为正。此时 am 小于 kb 等价于 d 小于 c，am 等于 kb 等价于 c=d，am 大于 kb 等价于 c 小于 d。|把第二版的积、极大和零都暂按数值来读。与乘积相等的条件并不要求第二项归零。
theorem productBoundary (a b c d k m : Nat) (hc : 0 < c) (hb : 0 < b) (hd : 0 < d)
    (hk : 0 < k) (h : a*c*m = k*b*d) :
    0 < a ∧ 0 < m ∧ (a*m < k*b ↔ d < c) ∧ (a*m = k*b ↔ c = d) ∧ (k*b < a*m ↔ c < d) := by
  have p := Nat.mul_pos hk hb
  rw [Nat.mul_right_comm a c] at h
  have pa : 0 < a := by
    cases a with
    | zero => simp at h; have := Nat.mul_pos p hd; omega
    | succ n => exact Nat.succ_pos n
  have u : (a*m < k*b ↔ d < c) := by
    rw [← Nat.mul_lt_mul_right hc,h,Nat.mul_lt_mul_left p]
  have v : (k*b < a*m ↔ c < d) := by
    rw [← Nat.mul_lt_mul_right hc,h,Nat.mul_lt_mul_left p]
  have pm : 0 < m := by
    cases m with
    | zero => simp at h; have := Nat.mul_pos p hd; omega
    | succ n => exact Nat.succ_pos n
  exact ⟨pa,pm,u,by omega,v⟩

-- @1615 对任何正整数积 q 和任意自然数上界 n，一边可取 q(n+2)，另一边取 1/(n+2)，前者同时大于 n 和 q。|分母为正，并用交叉相乘检验定积。要以积作上界，必须限制容许的因数。
theorem noProductCeiling (q n : Nat) (hq : 0 < q) :
    ∃ a b c d : Nat, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a*c = q*b*d ∧ n*b < a ∧ q*b < a := by
  have h := Nat.mul_le_mul_right (n+2) hq
  have t := Nat.mul_lt_mul_of_pos_left (show 1 < n+2 by omega) hq
  simp only [Nat.one_mul,Nat.mul_one] at h t
  exact ⟨q*(n+2),1,1,n+2,by omega,Nat.zero_lt_one,Nat.zero_lt_one,by omega,by simp,by simp;omega,by simp;omega⟩

-- @1615 任给正自然数 q。对每个自然数 n，取第一项 q(n+1)/(n+2)，它小于 q，与 q/(n+2) 相加得 q，与 (n+2)/(n+1) 相乘也得 q。这里 n+2 等于 (n+1)+1，对每个给定正分数都有一道界，往后所有 n 的 1/(n+1) 都小于它。|两种补足方法对任意正整数 q 可逐项并列。第一项与定和余项的逼近见原检验。
theorem differentRemainders (q : Nat) (hq : 0 < q) :
    (∀ n : Nat, q*(n+1)+q=q*(n+2) ∧
      q*(n+1)*(n+2)=q*(n+2)*(n+1) ∧
      q*(n+1)*(n+1) < q*(n+2)*(n+1) ∧
      (n+2) = (n+1)+1) ∧
    (∀ e : Nat × Nat, proper e → ∃ N, ∀ n, N ≤ n → below (1, n+1) e) := by
  constructor
  · intro n
    have l := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self (n+1)) hq
    exact ⟨(Nat.mul_succ q (n+1)).symm, Nat.mul_right_comm _ _ _,
      Nat.mul_lt_mul_of_pos_right l (Nat.succ_pos _),rfl⟩
  · rintro ⟨x,y⟩ ⟨px,_⟩
    refine ⟨y,?_⟩
    intro n h
    have l := Nat.mul_le_mul_right (n+1) px
    simp only [below,Nat.one_mul] at l ⊢
    omega

open RealMeasure
variable {A B : Type}

/-- 不论取哪一项判断，只要它跨每一条可比较的边都保持真假，便在全体内保持真假。 -/
def spanning (R : B → B → Prop) :=
  ∀ P : B → Prop, (∀ x y, R x y → (P x ↔ P y)) → ∀ x y, P x ↔ P y

-- @1642 给定两行自然数 f、g，且 g 各列为正。若沿每条允许比较的边保持的判断在所有列都相同，且沿每条边 f 与 g 的比例相同，则任意两列上 f 与 g 的比例相同。|固定一列作参照，问其余各列能否给出同一比例。用中间列消去一个正因数。
theorem propagateRatio (f g : B → Nat) (pg : ∀ j, 0 < g j)
    (R : B → B → Prop) (links : spanning R)
    (edge : ∀ j l, R j l → f j * g l = f l * g j) :
    ∀ j l, f j * g l = f l * g j := by
  intro j l
  let P := fun v => f j * g v = f v * g j
  have step (x y) (h : f x * g y = f y * g x) (p : P x) : P y := by
    apply Nat.mul_right_cancel (pg x)
    change f j * g x = f x * g j at p
    rw [Nat.mul_right_comm (f j),p,Nat.mul_right_comm (f x),h,Nat.mul_right_comm (f y)]
  exact (links P (fun x y e =>
    ⟨step x y (edge x y e),step y x (edge x y e).symm⟩) j l).mp rfl

-- @1642 表中各格为正。可比较的列对连通，每个这样的列对所能比较的行对也连通。只在这些交叉上作全量交换检验，已经等价于全表有共同的比例。|各列对可借不同的行接起来。量词仍要求每个选中交叉对所有满足第一份中和的正用量都有效。
theorem linkedTests (t : A → B → Nat) (pos : ∀ i j, 0 < t i j)
    (cols : B → B → Prop) (rows : B → B → A → A → Prop)
    (hc : spanning cols) (hr : ∀ j l, cols j l → spanning (rows j l)) :
    (∀ j l, cols j l → ∀ i k, rows j l i k → exchangeAt t i k j l) ↔ commonSeries t := by
  constructor
  · intro all i k j l
    change t i j*t k l = t k j*t i l
    rw [Nat.mul_comm (t k j)]
    refine propagateRatio (t i) (t k) (pos k) cols hc ?_ j l
    intro x y c
    rw [Nat.mul_comm (t i y)]
    refine propagateRatio (fun a => t a x) (fun a => t a y) (fun a => pos a y)
      (rows x y) (hr x y c) ?_ i k
    intro a b e
    exact (Nat.mul_comm _ _).trans
      (all x y c a b e _ _ (pos a y) (pos a x) (Nat.mul_comm _ _))
  · exact fun law j l _ i k _ => (exchangeTest t pos).mpr law i k j l

-- @1643 若每个列对一旦入选便比较全部行，那么列的连通性也是必要的。它恰等价于所有两行正表只要通过已选检验便全表成比例。|若存在沿边不变却分出两块的判断，取一行为一，另一行在两块取二和三。便得到一张能通过现有检查的反例表。
theorem exactlyEnough (R : B → B → Prop) :
    spanning R ↔ ∀ t : Bool → B → Nat, (∀ i j, 0 < t i j) →
      (∀ j l, R j l → ∀ i k, exchangeAt t i k j l) → commonSeries t := by
  constructor
  · intro h t pt checks
    exact (linkedTests t pt R (fun _ _ _ _ => True) h
      (fun _ _ _ _ e i k => e i k trivial)).mp (fun j l c i k _ => checks j l c i k)
  · intro enough P eq x y
    let _ : DecidablePred P := fun j => Classical.propDecidable (P j)
    let t : Bool → B → Nat := fun b j => if b then (if P j then 2 else 3) else 1
    have pos (b j) : 0 < t b j := by cases b <;> simp [t] <;> split <;> decide
    have h := enough t pos (by
      intro j l r i k u v _ _ h
      have e (b) : t b j = t b l := by simp [t,eq j l r]
      rw [e i] at h
      rw [e k,Nat.mul_left_cancel (pos i l) h]) false true x y
    change t false x * t true y = t true x * t false y at h
    by_cases a : P x <;> by_cases b : P y <;> simp_all [t]

-- @1642 若系数表各项都是正自然数，则固定任意两行两列，该交叉满足交换的全称条件，当且仅当能找到同一对正自然数用量，使两行各自配平。|用同一格值乘任意份数，另用精确相等而无舍入，才可由一次配平推广。没有从一次有误差的读数推出普遍性。
theorem oneBalance (t : A → B → Nat) (pos : ∀ i j, 0 < t i j)
    (i k : A) (j l : B) :
    exchangeAt t i k j l ↔ ∃ u v : Nat, 0 < u ∧ 0 < v ∧
      t i j * u = t i l * v ∧ t k l * v = t k j * u := by
  constructor
  · intro h
    exact ⟨_,_,pos i l,pos i j,Nat.mul_comm _ _,h _ _ (pos i l) (pos i j) (Nat.mul_comm _ _)⟩
  · rintro ⟨a,b,pa,_,s,r⟩ u v _ _ e
    have m : a*v = u*b := by
      apply Nat.mul_left_cancel (pos i j)
      rw [← Nat.mul_assoc,← Nat.mul_assoc,s,e,Nat.mul_right_comm (t i l)]
    apply Nat.mul_right_cancel pa
    rw [Nat.mul_assoc,Nat.mul_comm v, m,Nat.mul_comm u,← Nat.mul_assoc,r,
        Nat.mul_right_comm (t k j)]

inductive Chain (R : B → B → Prop) (x : B) : B → Prop where
  | start : Chain R x x
  | next {y z} : Chain R x y → R y z → Chain R x z
  | prev {y z} : Chain R x y → R z y → Chain R x z

-- @1643 一切沿可比对保持的判断处处一致，恰在从任一点都可以正向或反向沿这些对走有限步到任一点时。|把表的覆盖条件落实为能否接出比较链。单独一点用零步。
theorem spanningChains (R : B → B → Prop) :
    spanning R ↔ ∀ x y, Chain R x y := by
  constructor
  · intro s x y
    exact (s (Chain R x) (fun _ _ h => ⟨fun p => p.next h,fun p => p.prev h⟩)
      x y).mp .start
  · intro all P keep x y
    have route := all x y
    induction route with
    | start => exact Iff.rfl
    | next _ h ih => exact ih.trans (keep _ _ h)
    | prev _ h ih => exact ih.trans (keep _ _ h).symm

-- @1642 在给定的正数表内，同一交叉把两列颠倒来验，与原来的检验等价。|只交换正份数的次序。费舍尔还有一个经验性的主张，反过来作比较总是可行。这个等价式没有断定可行性。
theorem reversedPair (t : A → B → Nat) (pos : ∀ i j, 0 < t i j)
    (i k : A) (j l : B) : exchangeAt t i k j l ↔ exchangeAt t i k l j := by
  rw [oneBalance t pos,oneBalance t pos]
  exact ⟨fun ⟨u,v,p,q,e,h⟩ => ⟨v,u,q,p,e.symm,h.symm⟩,
         fun ⟨u,v,p,q,e,h⟩ => ⟨v,u,q,p,e.symm,h.symm⟩⟩

-- @1639 有基准行列的正整数表处处成比例，恰在可以给每行一个正数、每列一个正数和一个公共正倍数，让每格乘该倍数等于相应行列两数相乘时。|两串数可同时带有单位选择，表示不保证唯一。由两串数重算出来的表依构造便满足比例，不能拿来独立证实规则。
theorem twoLists (t : A → B → Nat) (pos : ∀ i j, 0 < t i j) (a : A) (b : B) :
    commonSeries t ↔
      ∃ (r : A → Nat) (c : B → Nat) (m : Nat), 0 < m ∧
        (∀ i, 0 < r i) ∧ (∀ j, 0 < c j) ∧ ∀ i j, t i j * m = r i * c j := by
  constructor
  · intro h
    exact ⟨fun i => t i b,t a,t a b,pos a b,fun i => pos i b,pos a,
      fun i j => ((referenceSeries t pos a b).2.2.mp h i j).trans (Nat.mul_comm _ _)⟩
  · rintro ⟨r,c,m,p,_,_,e⟩ i k j l
    change t i j * t k l = t k j * t i l
    have rearrange (x y : Nat) : x*y*(m*m) = x*m*(y*m) := by
      rw [← Nat.mul_assoc, Nat.mul_right_comm x y m, Nat.mul_assoc (x*m)]
    apply Nat.mul_right_cancel (Nat.mul_pos p p)
    rw [rearrange,rearrange,e,e,e,e]
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

-- @1642 任给正自然数 a、b、c，(bc,a) 表示正比。自然数对 (d,e) 与它等比当且仅当 ad=bce。存在自然数 d 使 ad=bc，当且仅当 a 整除 bc，且任意两个满足此式的自然数都相等。|表的排列为第一行 a、b，第二行 c、所求。交叉相乘使分数和任意同值表示都能检验。
theorem fourthEntry (a b c : Nat) (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) :
    proper (b*c,a) ∧ (∀ d e : Nat, sameRatio (d,e) (b*c,a) ↔ a*d=b*c*e) ∧
    ((∃ d : Nat, a*d = b*c) ↔ a ∣ b*c) ∧
    (∀ d f, a*d = b*c → a*f = b*c → d=f) := by
  refine ⟨⟨Nat.mul_pos pb pc,pa⟩,fun d e => ?_,?_,fun _ _ h l => Nat.mul_left_cancel pa (h.trans l.symm)⟩
  · change d*a=b*c*e ↔ _
    rw [Nat.mul_comm d]
  · exact ⟨fun ⟨d,h⟩ => ⟨d,h.symm⟩,fun ⟨d,h⟩ => ⟨d,h.symm⟩⟩

/-- 依 1802 年德文注 232 页、1803 年法文注 136 页的印行次序。Kali 的数再据表下例句核定。 -/
def baseColumn : List Nat := [525,615,672,793,859,1329,1605,2222]
def germanColumn : List Nat := [427,577,706,712,755,979,988,1000,1209,1405,1480,1583,1694]
def frenchColumn : List Nat := [427,577,706,712,755,979,988,1000,1209,1405,1480,1683,1694]

-- @1639 碱列八项，德本和法本的酸列各十三项，三列各项皆为正。两份酸列前十一项相同，第十二项德本为 1583、法本为 1683，其余项相同。|这里验证的是抄入的数字。两处字形和栏题须另查影印。没有把两版本中的一个指定为正确测量。
theorem entriesDiffer :
    baseColumn.length = 8 ∧ germanColumn.length = 13 ∧ frenchColumn.length = 13 ∧
    (baseColumn ++ germanColumn ++ frenchColumn).all (fun x => 0 < x) = true ∧
    germanColumn.take 11 = frenchColumn.take 11 ∧
    germanColumn.drop 12 = frenchColumn.drop 12 ∧
    germanColumn.get? 11 = some 1583 ∧ frenchColumn.get? 11 = some 1683 := by
  decide

-- @1639 对任意正自然数 a、b、c、d，(ad)/(ba) 和 (cd)/(bc) 都是正比，二者相等，且前一个等于 d/b。|把两个正分数相除写成分子分母交叉相乘。比为 d 比 b，次序与表中选出的 b、d 相反。
theorem columnRatio (a b c d : Nat) (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) (pd : 0 < d) :
    proper (a*d,b*a) ∧ proper (c*d,b*c) ∧
    sameRatio (a*d,b*a) (c*d,b*c) ∧ sameRatio (a*d,b*a) (d,b) := by
  refine ⟨⟨Nat.mul_pos pa pd,Nat.mul_pos pb pa⟩,
    ⟨Nat.mul_pos pc pd,Nat.mul_pos pb pc⟩,?_,?_⟩ <;>
    simp only [sameRatio,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

-- @1639 两个版本都能给出 859 比 1605。逐格比较时，任何正的碱列数为分母，1583 与 1683 所给的值都不同，法文本的读数较大。|校勘可以检出一项数值差异，内部同比例检验并不检测这种变化。
theorem sameCheckDistinctReadings :
    (∀ n, n = 1583 ∨ n = (1683 : Nat) → sameRatio (n*859,1605*n) (859,1605)) ∧
    (∀ b : Nat, 0 < b → below (1583,b) (1683,b) ∧ ¬sameRatio (1583,b) (1683,b)) := by
  constructor
  · intro n h
    exact (columnRatio n 1605 1000 859 (by omega) (by decide) (by decide) (by decide)).2.2.2
  · intro b p
    have h := Nat.mul_lt_mul_of_pos_right (show 1583 < 1683 by decide) p
    exact ⟨h, Nat.ne_of_lt h⟩

-- @1683 若 p 恰由经 r 通到 q 的项组成，q 恰由 p 经 r 通到的项组成，且两类相斥，则对每个属于 q 的 y，都有异于 y 的 x 属于 p 且 r(x,y) 成立。|用定义的另一半，保留有向次序，不要求关系可以倒转。
theorem otherEndpoint {r : X → X → Prop} {p q : X → Prop}
    (link : Relational r p q) (apart : Excludes p q) (y : X) (hy : q y) :
    ∃ x, p x ∧ x ≠ y ∧ r x y := by
  obtain ⟨x,hx,px⟩ := (link.2 y).mp hy
  exact ⟨x,px,fun e => apart y (e ▸ px) hy,hx⟩

-- @1683 两端各由与另一端相联来规定，恰在所取第一端都有出边、第二端都有入边，并且沿每条边，起点入选第一端与终点入选第二端等价。|这样写能看清，定义没有要求每一条边的两端都入选。
theorem selectedLinks (r : X → X → Prop) (p q : X → Prop) :
    Relational r p q ↔
      (∀ x, p x → ∃ y, r x y) ∧ (∀ y, q y → ∃ x, r x y) ∧
      (∀ x y, r x y → (p x ↔ q y)) := by
  constructor
  · rintro ⟨u,v⟩
    exact ⟨fun x h => let ⟨y,e,_⟩ := (u x).mp h; ⟨y,e⟩,
      fun y h => let ⟨x,e,_⟩ := (v y).mp h; ⟨x,e⟩,
      fun x y e => ⟨fun a => (v y).mpr ⟨x,e,a⟩,fun b => (u x).mpr ⟨y,e,b⟩⟩⟩
  · rintro ⟨u,v,c⟩
    constructor
    · intro x
      exact ⟨fun a => let ⟨y,e⟩ := u x a; ⟨y,e,(c x y e).mp a⟩,
        fun ⟨y,e,b⟩ => (c x y e).mpr b⟩
    · intro y
      exact ⟨fun b => let ⟨x,e⟩ := v y b; ⟨x,e,(c x y e).mpr b⟩,
        fun ⟨x,e,a⟩ => (c x y e).mp a⟩

-- @1684 还可以固定全部配对，改变两端入选的范围。每个编号从左端指向同号的右端，任意选一批编号，两端同时只取它们，定义与相斥都成立。|既可取一个编号也可全取，甚至可全不取。要由给定关系唯一取回两端，还需说明应收进全部端点或有其他选择条件。
theorem someFamilies (take : X → Prop) :
    let r := fun x y : X × Bool => x.2 = false ∧ y.2 = true ∧ x.1 = y.1
    let p := fun x : X × Bool => x.2 = false ∧ take x.1
    let q := fun y : X × Bool => y.2 = true ∧ take y.1
    Relational r p q ∧ Excludes p q := by
  dsimp only
  constructor
  · apply (selectedLinks _ _ _).mpr
    refine ⟨fun x h => ⟨(x.1,true),h.1,rfl,rfl⟩,
      fun y h => ⟨(y.1,false),rfl,h.1,rfl⟩,?_⟩
    rintro x y ⟨u,v,e⟩
    simp [u,v,e]
  · intro x a b
    exact Bool.false_ne_true (a.1.symm.trans b.1)

-- @1709 若手段满足四个既定条件，则每个合格起点至少有一条两步路，并且从那里出发的每一条两步路都达标。|原命题只陈述一条成功路，实际前提还排除了所列关系内的一切失败路。若要讨论工具误用，需要放松后两段中的全称条件。
theorem noFailure {r s : X → X → Prop} {p m g : X → Prop} (good : Means r s p m g)
    (x : X) (start : p x) :
    (∃ z, Through r s x z) ∧ ∀ z, Through r s x z → g z := by
  obtain ⟨z,path,_⟩ := realized good start
  exact ⟨⟨z,path⟩,fun y way => communication good.suitable good.produces x y start way⟩

-- @1709 在两个值上可选取两步关系及起点、合用中项和目标条件，使每个起点都能迈出第一步，所得中项都合用，每个合用中项都能继续。每个起点都有一条经合用中项到目标的路，却有一个起点能经同一个合用中项既到达目标又走到目标之外，因而不满足手段的全部条件。|即使两条路径取同一中项、每个中项都能行动也如此。成功与不成功只在末项分开。
theorem fallibleUse :
    ∃ (r s : Bool → Bool → Prop) (p m g : Bool → Prop),
      Enabled r p ∧ Carries r p m ∧ Enabled s m ∧
      (∀ x, p x → ∃ y z, r x y ∧ m y ∧ s y z ∧ g z) ∧
      (∃ x y z u, p x ∧ r x y ∧ m y ∧ s y z ∧ s y u ∧ g z ∧ ¬g u) ∧
      ¬Means r s p m g := by
  refine ⟨Eq,fun _ _ => True,fun _ => True,fun _ => True,fun z => z=true,
    fun x _ => ⟨x,rfl⟩,fun _ _ _ _ => trivial,fun x _ => ⟨x,trivial⟩,
    fun x _ => ⟨x,true,rfl,trivial,trivial,rfl⟩,?_,?_⟩
  · exact ⟨false,false,true,false,trivial,rfl,trivial,trivial,trivial,rfl,Bool.false_ne_true⟩
  · exact fun h => Bool.false_ne_true (h.produces true false trivial trivial)

-- @1710 满足原手段条件且以原规定为目标，所有从合格处开始的有限路径都在合格处结束。即便每次只在原地停留，所有先决条件也能成立。|任意轮数的可继续性及其对全部路径的保证都不充分刻画生物繁殖。末句单列静止模型。
theorem standstill {r s : X → X → Prop} {p m : X → Prop}
    (h : Means r s p m p) :
    (∀ n x y, p x → Rounds (Through r s) n x y → p y) ∧
    Means Eq Eq p p p := by
  constructor
  · intro n
    induction n with
    | zero =>
      intro x y a b
      exact (show x = y from b) ▸ a
    | succ n ih =>
      rintro x y a ⟨z,b,c⟩
      exact (noFailure h z (ih x z a b)).2 y c
  · exact ⟨fun x _ => ⟨x,rfl⟩,fun _ _ a e => e ▸ a,fun x _ => ⟨x,rfl⟩,fun _ _ a e => e ▸ a⟩

def useOnce (a b : Nat) := a = b+1

-- @1710 把工具尚可使用的次数记在状态中。一次使用耗去一次机会，则经过 n 次由 a 到 b，恰须 a 等于 b 加 n。|把耗损作等量计数，既无维修也未换新。这个额外假设只用于检查使用后仍留下工具与可无限再用的区别。
theorem countedWear (n a b : Nat) :
    Rounds useOnce n a b ↔ a = b + n := by
  induction n generalizing b with
  | zero => exact Iff.rfl
  | succ n ih =>
    constructor
    · rintro ⟨t,h,e⟩
      change t = b+1 at e
      have := (ih t).mp h
      omega
    · intro eq
      exact ⟨b+1,(ih _).mpr (by omega),rfl⟩

-- @1710 即使一件工具起初能用多次，第一次用完还可再用，末一次也可成功，沿这条使用关系却不能再走一步。|列出仍能继续和最后停下的两个具体场合。若加上修复或更换，须另给相应关系。
theorem laterExhaustion (a : Nat) (p : 1 < a) :
    (∃ b c, useOnce a b ∧ useOnce b c) ∧
    Rounds useOnce a a 0 ∧ ¬∃ c, Rounds useOnce (a+1) a c := by
  refine ⟨⟨a-1,a-2,by unfold useOnce; omega,by unfold useOnce; omega⟩,
    (countedWear _ _ _).mpr (by omega),?_⟩
  rintro ⟨c,h⟩
  have := (countedWear _ _ _).mp h
  omega

-- @1742 仍把「人」限定在原来的论域内。既有幸福者又有不幸福者，恰等于有人幸福且并非人人都幸福。|从「并非人人」得到一人不幸福用经典反证。已有一位幸福者并不能承担这一步。两式都不把人以外的项算作反例。
theorem properSome (person happy : X → Prop) :
    ((∃ x, person x ∧ happy x) ∧ (∃ y, person y ∧ ¬happy y)) ↔
    ((∃ x, person x ∧ happy x) ∧ ¬(∀ y, person y → happy y)) := by
  constructor
  · rintro ⟨yes,y,p,h⟩
    exact ⟨yes,fun all => h (all y p)⟩
  · rintro ⟨yes,no⟩
    exact ⟨yes,Classical.byContradiction (fun none => no (fun y p =>
      Classical.byContradiction (fun nh => none ⟨y,p,nh⟩)))⟩

-- @1742 给定一位幸福者，存在一位不幸福的人恰在能够列出他和另一位有别于他的、不幸福的人时。|对两位不作大小、比例和人数多寡的要求。幸福之外的谓词没有被赋给第二个人。
theorem twoSubjects (person happy : X → Prop) (x : X) (p : person x) (h : happy x) :
    (∃ y, person y ∧ ¬happy y) ↔
      ∃ y, x ≠ y ∧ person x ∧ person y ∧ happy x ∧ ¬happy y := by
  exact ⟨fun ⟨y,py,nh⟩ => ⟨y,fun e => nh (e ▸ h),p,py,h,nh⟩,
    fun ⟨y,_,_,py,_,nh⟩ => ⟨y,py,nh⟩⟩

-- @1749 若小类全在人中，另一类与小类不交，则属于小类等价于是人且在小类中。对后一类逐项由不属「在小类中的人」推得不是人，当且仅当后一类本已与人不交。|删去谓词内的范围条件，需要把待证的排除加到前提中。第一项还检查了原来的限定谓词确实等于小类。
theorem qualification (group person other : X → Prop)
    (part : ∀ x, group x → person x) (out : ∀ x, other x → ¬group x) :
    (∀ x, group x ↔ (person x ∧ group x)) ∧
    ((∀ x, other x → ¬(person x ∧ group x) → ¬person x) ↔
      ∀ x, other x → ¬person x) := by
  exact ⟨fun x => ⟨fun h => ⟨part x h,h⟩,And.right⟩,
    fun f x h => f x h (fun b => out x h b.2),fun f x h _ => f x h⟩

-- @1742 人按零起编号排好，每人是否符合都可判定。若前 n 位并非人人都符合，就能找到在这 n 人中第一位不符合者。|归纳检查到每一个编号，只用给出的可判定性，没有对无限人群作穷举。
theorem firstMissing (p : Nat → Prop) [DecidablePred p] (n : Nat)
    (notAll : ¬∀ i, i < n → p i) :
    ∃ k, k < n ∧ ¬p k ∧ ∀ j, j < k → p j := by
  have scan : ∀ m : Nat, (∀ i, i < m → p i) ∨
      ∃ k, k < m ∧ ¬p k ∧ ∀ j, j < k → p j := by
    intro m
    induction m with
    | zero => exact Or.inl (fun _ h => absurd h (Nat.not_lt_zero _))
    | succ m ih =>
      rcases ih with h | ⟨k,l,a,b⟩
      · by_cases u : p m
        · apply Or.inl
          intro i b
          by_cases c : i = m
          · exact c.symm ▸ u
          · exact h i (by omega)
        · exact Or.inr ⟨m,Nat.lt_succ_self _,u,h⟩
      · exact Or.inr ⟨k,Nat.lt_succ_of_lt l,a,b⟩
  exact (scan n).resolve_left notAll

-- @1742 若对任意两项的任意谓词都可由否定全称举出反例，就能对任一命题给出「其否定或其双重否定」。|取第一项为该命题、第二项为其否定。这一步只说明不加判定条件的取见证规则已有怎样的逻辑强度。
theorem strengthOfWitness
    (witness : ∀ p : Bool → Prop, (¬∀ i, p i) → ∃ j, ¬p j) (q : Prop) :
    ¬q ∨ ¬¬q := by
  let p := fun i : Bool => if i then ¬q else q
  obtain ⟨j,h⟩ := witness p (fun all => (show ¬q from all true) (all false))
  cases j with
  | false => exact Or.inl h
  | true => exact Or.inr h

open Mediation

/-- 初次可挑任意自然数，其后每步只能倒数，数到零便停。 -/
def countdown : Option Nat → Option Nat → Prop
  | none, some _ => True
  | some a, some b => a=b+1
  | _, none => False

-- @1781 每种有限长度都有实例，却有一个走一步即可到达、此后无路可走的终点。|这张图反驳「每个可达点都可再走」是任意长路径的必要条件。初次选择每次可不同。
theorem arbitraryLengths :
    (∀ n, ∃ y, Rounds countdown n none y ∧ Arises countdown none y) ∧
    (∃ y, Arises countdown none y ∧ ¬∃ z, countdown y z) := by
  have route : ∀ n k, Rounds countdown (n+1) none (some k) := by
    intro n
    induction n with
    | zero => exact fun k => ⟨none,rfl,trivial⟩
    | succ n ih => exact fun k => ⟨some (k+1),ih _,rfl⟩
  constructor
  · intro n
    cases n with
    | zero => exact ⟨none,rfl,.first⟩
    | succ n => exact ⟨some 0,route n 0,.follows .first trivial⟩
  · refine ⟨some 0,.follows .first trivial,?_⟩
    rintro ⟨_|k,h⟩
    · exact h
    · exact Nat.zero_ne_add_one k h

-- @1781 同一倒数图上没有从起点出发的无穷路径。|第一次选出的数已经给了这一条路的上界。任给长度再选一路，同先选定一路再走任给长度，次序不同。
theorem noEndlessRoute :
    ¬∃ f : Nat → Option Nat, f 0 = none ∧ ∀ n, countdown (f n) (f (n+1)) := by
  rintro ⟨f,e,h⟩
  have b := h 0
  rw [e] at b
  cases h₁ : f 1 with
  | none => rw [h₁] at b; exact b
  | some k =>
    have step : ∀ n, ∃ m, f (n+1) = some m ∧ m+n=k := by
      intro n
      induction n with
      | zero => exact ⟨k,h₁,rfl⟩
      | succ n ih =>
        obtain ⟨m,old,sum⟩ := ih
        have fwd := h (n+1)
        rw [old] at fwd
        cases hn : f (n+1+1) with
        | none => rw [hn] at fwd; exact False.elim fwd
        | some u =>
          rw [hn] at fwd
          change m = u+1 at fwd
          exact ⟨u,rfl,by omega⟩
    obtain ⟨m,_,sum⟩ := step (k+1)
    omega

-- @1781 若每个可达状态都准许再走一步，借助选择，可从任何可达状态选定一条能一直走下去的路。反过来，这样的路在每个可达状态都有，自然也各有第一步。|这才是与原前提等强的一种表述。无穷路的构造用经典选择，未给出计算下一步的算法。
theorem restartEverywhere (r : X → X → Prop) (x : X) :
    (∀ y, Arises r x y → ∃ z, r y z) ↔
    (∀ y, Arises r x y → ∃ f : Nat → X, f 0 = y ∧
      (∀ n, Arises r x (f n)) ∧ ∀ n, r (f n) (f (n+1))) := by
  constructor
  · intro extend y a
    let Y := {z : X // Arises r x z}
    have next : ∀ z : Y, ∃ t : Y, r z.val t.val := by
      intro z
      obtain ⟨u,e⟩ := extend z.val z.property
      exact ⟨⟨u,.follows z.property e⟩,e⟩
    let walk : Nat → Y := Nat.rec (motive := fun _ => Y) ⟨y,a⟩
      (fun _ z => Classical.choose (next z))
    exact ⟨fun n => (walk n).val,by dsimp only [walk]; rfl,fun n => (walk n).property,
      fun n => Classical.choose_spec (next (walk n))⟩
  · intro routes y a
    obtain ⟨f,first,_,step⟩ := routes y a
    exact ⟨f 1,first ▸ step 0⟩


/-- Wissenschaft der Logik, quantitative infinity, note 2, A645–646.
    Complete the square without dividing by two. A common integer root
    of the equation and its formal derivative fixes the constant term. -/
theorem constantAtDoubleRoot (a b x : Int) (stationary : 2*x-a = 0) :
    (x*x = a*x+b ↔ b = -(x*x)) ∧
    (b = -(x*x) → ∀ t : Int, t*t = a*t+b ↔ t = x) := by
  have e : a = x+x := by omega
  rw [e, Int.add_mul]
  refine ⟨by omega,?_⟩
  intro value t
  constructor
  · intro h
    rw [Int.add_mul] at h
    have square : (t-x)*(t-x) = 0 := by
      rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm t x]
      omega
    rcases Int.mul_eq_zero.mp square with z|z <;> omega
  · intro same
    rw [same, Int.add_mul]
    omega

/-- Editorial calculation for the remark on the constant at A646. -/
theorem constantExample :
    (∀ t : Int, t*t = 6*t-9 ↔ t = 3) ∧
    (∀ t : Int, t*t = 6*t-8 ↔ t = 2 ∨ t = 4) ∧
    2*(3:Int)-6 = 0 ∧ (3:Int)*3 ≠ 6*3-8 := by
  refine ⟨?_,?_,by decide,by decide⟩
  · exact (constantAtDoubleRoot 6 (-9) 3 (by decide)).2 (by decide)
  · intro t
    constructor
    · intro h
      have zero : (t-2)*(t-4) = 0 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        omega
      rcases Int.mul_eq_zero.mp zero with z|z <;> omega
    · rintro (rfl|rfl) <;> decide

end Recheck.WdL
