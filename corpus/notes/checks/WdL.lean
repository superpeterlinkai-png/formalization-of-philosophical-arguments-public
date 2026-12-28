import PhilosophyLean.HegelLogicSystem
import PhilosophyLean.HegelSyllogism

namespace Recheck.WdL
open PhilosophyLean.HegelLogic

variable {X F I : Type}

-- @1446 若规定的否定含有所否定的规定及其对立面，而原先的规定尚不包含这一对立面，就有一项规定只在较丰富的结果中作为环节出现。|第 25 页说新概念比先前的多出其否定或对立面。这里把多出解释为从前尚未列作环节。
theorem theOppositeIncludedInTheRicherConcept (contains : X → X → Prop)
    (first opposite result : X) (original : contains result first)
    (added : contains result opposite) (new : ¬contains first opposite) :
    contains result first ∧ result ≠ first ∧
      ∃ d, contains result d ∧ ¬contains first d := by
  exact ⟨original,fun h => new (h ▸ added),opposite,added,new⟩

-- @1452 给定纯有与纯无彼此有别，各自都没有规定，又都已消逝在对方之中。从任一项出发，都有一个与它有别的对方，它已消逝在其中，双方的内容同样空无规定。|第 44 页分别给出双方的无规定性和彼此消逝。证明从两句共同出发，保留「对方」所含的区别。
theorem vanishingInTheOther (v : X → F → Prop) (vanishesIn : X → X → Prop)
    (being nothing : X) (different : being ≠ nothing)
    (none : EmptyContent (v being)) (also : EmptyContent (v nothing))
    (intoNothing : vanishesIn being nothing) (intoBeing : vanishesIn nothing being) :
    ∀ x, x = being ∨ x = nothing →
      ∃ y, x ≠ y ∧ vanishesIn x y ∧ EmptyContent (v y) ∧ SameContent (v x) (v y) := by
  have same := (noCriterion none also).1
  rintro _ (rfl|rfl)
  · exact ⟨nothing,different,intoNothing,also,same⟩
  · exact ⟨being,different.symm,intoBeing,none,fun f => (same f).symm⟩

-- @1469 若扬弃使环节失去其原有的直接性而保存它，有、无又一同被扬弃，且所得的统一本身具有直接性，则这一统一既有直接性，又保存两个环节，而两环节各自原有的独立直接性都已失去。|按第 57 页末和第 58 页附注，把结果的直接性系于统一，把曾经独立的直接性系于各个环节。
theorem immediacyOfTheUnity (keptIn sublatedIn : X → X → Prop)
    (immediateOnItsOwn immediateUnity : X → Prop)
    (being nothing result : X)
    (sublation : ∀ m r, sublatedIn m r → keptIn m r ∧ ¬immediateOnItsOwn m)
    (b : sublatedIn being result) (n : sublatedIn nothing result)
    (unity : immediateUnity result) :
    immediateUnity result ∧ keptIn being result ∧ keptIn nothing result ∧
      ¬(immediateOnItsOwn being ∨ immediateOnItsOwn nothing) := by
  obtain ⟨savedB,goneB⟩ := sublation _ _ b
  obtain ⟨savedN,goneN⟩ := sublation _ _ n
  exact ⟨unity,savedB,savedN,fun h => h.elim goneB goneN⟩

-- @1517 若能据某一知觉判定绝对单纯，就须排除对象在任何可能直观中的杂多。若还有一种直观容许杂多，眼前一次未意识到杂多便不能承担该判定。|从康德反题第二句补出所说的「不可能」所及的范围，见 AA III 303，第 3–22 行。
theorem manifoldInAnyAdmissibleIntuition
    (perceptionOf possibleIntuitionOf : I → X → Prop)
    (manifold awareOfManifold certifies : I → Prop)
    (required : ∀ p x, perceptionOf p x → certifies p →
      ∀ i, possibleIntuitionOf i x → ¬manifold i)
    (p : I) (x : X) (observed : perceptionOf p x) (unnoticed : ¬awareOfManifold p)
    (possible : ∃ i, possibleIntuitionOf i x ∧ manifold i) :
    ¬awareOfManifold p ∧ ¬certifies p := by
  obtain ⟨i,admissible,parts⟩ := possible
  exact ⟨unnoticed,fun h => required p x observed h i admissible parts⟩

-- @1526 令同一个一重复 n 次。再把这一整个数作为一个单位时，外层只数一次。展开这一个单位，所得的一仍为 n 个。|以两层有限列举分别写第 126 页「一个十」中的一个整体和十个一。
theorem oneNumberAndItsUnits (u : X) (n : Nat) :
    let units := List.replicate n u
    [units].length = 1 ∧ [units].join.length = n := by
  intro units
  simp [units, List.join]

-- @1535 只要各圆周点离中心等距，把所有距离同乘一个正整数后仍等距。若再从所得的等距回读，正倍数可以约去。|第 128 页先举圆的等距，再讲边数。这里计算等距在共同换单位时的保持。
theorem equidistanceWhenTheUnitChanges
    (onCircle : X → Prop) (distanceFromCentre : X → Nat)
    (k : Nat) (positive : 0 < k) :
    (∀ x y, onCircle x → onCircle y → k * distanceFromCentre x = k * distanceFromCentre y) ↔
      (∀ x y, onCircle x → onCircle y → distanceFromCentre x = distanceFromCentre y) := by
  exact ⟨fun scaled x y a b => Nat.mul_left_cancel positive (scaled x y a b),
    fun equal x y a b => congrArg (fun n => k * n) (equal x y a b)⟩

-- @1542 第十度、第二十度各是一个度。若把十和二十写成相应个数的单位，列出的单位总数各不同于指明一个度时所数的项数。|第 133 页以第十度和第二十度说明怎样用数指明一个度。此处先任取一个度，分别数单项表和单位表中的项数。阶次与该度的对应由读法给定。
theorem namingADegreeAndCountingItsUnits (degree : X) (u : F) (n : Nat)
    (given : n = 10 ∨ n = 20) :
    [degree].length = 1 ∧ (List.replicate n u).length = n ∧
      [degree].length < (List.replicate n u).length := by
  rw [List.length_replicate]
  exact ⟨rfl,rfl,show 1 < n by omega⟩

-- @1549 原文接着分别说高音有更多振动，响声能传到更远处。按前一关系，振动次数相同排除音高严格较高。按后一关系，可听范围相同排除严格较响。|取第 137 页的两个比较，各用各的外延表现。次数按同长时段计。
theorem pitchAndLoudness (higher louder : X → X → Prop)
    (vibrations range : X → Nat)
    (pitch : ∀ a b, higher a b → vibrations b < vibrations a)
    (sound : ∀ a b, louder a b → range b < range a) (a b : X) :
    (vibrations a = vibrations b → ¬higher a b) ∧
      (range a = range b → ¬louder a b) := by
  exact ⟨fun h hi => Nat.ne_of_lt (pitch a b hi) h.symm,
    fun h more => Nat.ne_of_lt (sound a b more) h.symm⟩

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

-- @1600 如以同一对端点计算，把中点写作起点加半个增量，则对称差与从起点向前所取的差恒等。|两倍中点为 2x+a、2y+b，等式同乘四避免取整。第 172–173 页所质疑的等式在同一字母下改用了不同端点。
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

-- @1642 给定两行自然数 f、g，且 g 各列为正。若沿每条允许比较的边保持的判断在所有列都相同，且沿每条边 f 与 g 的比例相同，则任意两列上 f 与 g 的比例相同。|固定一列作参照，用中间列消去一个正因数，把比例传递到其余各列。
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

-- @1643 取若干可以把各列接起来的列对。每一对上若任意不同的两行都有一次以正量发生的分离，且各次都给出完全换配的两条中和等式，正数表的任两行就在全体列上成比例。|第 213 页原有「若发生分离」的限制。同一行与自身的比例由乘法等式直接给出。此处把不同行实际分离的范围列作条件，先用同一次分离推出比例，再经共同列传递。
theorem commonSeriesThroughActualSeparations
    (t : A → B → Nat) (pos : ∀ i j, 0 < t i j) (cols : B → B → Prop)
    (connected : spanning cols) (separates : A → A → B → B → Nat → Nat → Prop)
    (balance : ∀ i k j l u v, separates i k j l u v →
      t i j * u = t i l * v ∧ t k l * v = t k j * u)
    (casesFound : ∀ j l, cols j l → ∀ i k, i ≠ k →
      ∃ u v, 0 < u ∧ 0 < v ∧ separates i k j l u v) :
    commonSeries t := by
  intro i k j l
  change t i j * t k l = t k j * t i l
  rw [Nat.mul_comm (t k j)]
  refine propagateRatio (t i) (t k) (pos k) cols connected ?_ j l
  intro b c h
  by_cases same : i = k
  · subst k
    exact Nat.mul_comm _ _
  have row := separationAndBothProducts A B t separates balance i k b c (casesFound b c h i k same)
  exact row.trans (Nat.mul_comm _ _)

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

-- @1683 给定发生排除的反思。若它在排除中总设定某个否定者，又扬弃所设的这个否定者，且这样的设定和扬弃使它返回自身，则能指出同一规定既被设定又被扬弃，并得出这一反思返回自身。|取 GW 11 第 281 页「它设定自己为否定者」与「这个否定者正是它所扬弃的」两处的同一指称。模型只跟踪这两项关系中的同一规定。
theorem theNegativeItPositsAndSublates
    (excluding : X → Prop) (positsAsNegative cancels : X → F → Prop)
    (returns : X → Prop)
    (own : ∀ x, excluding x → ∃ d, positsAsNegative x d)
    (same : ∀ x d, excluding x → positsAsNegative x d → cancels x d)
    (back : ∀ x d, positsAsNegative x d → cancels x d → returns x)
    (x : X) (h : excluding x) :
    (∃ d, positsAsNegative x d ∧ cancels x d) ∧ returns x := by
  obtain ⟨d,p⟩ := own x h
  have gone := same x d h p
  exact ⟨⟨d,p,gone⟩,back x d p gone⟩

-- @1683 若对立的两项在反思中都降为被设定的规定，彼此分离的独立性也就各自失效。若这种回到自身的统一是根据，便有同一个根据以这两项为被扬弃的环节。|第 282 页先分别说肯定者和否定者，继而把恢复了的本质称为根据。环节归属仍予保留。
theorem bothDeterminationsInTheReturnToGround
    (opposition : X → F → F → Prop) (posited independent : X → F → Prop)
    (ground : X → Prop)
    (lowered : ∀ x a b, opposition x a b → posited x a ∧ posited x b)
    (lost : ∀ x d, posited x d → ¬independent x d)
    (unity : ∀ x a b, opposition x a b → posited x a → posited x b → ground x)
    (x : X) (a b : F) (h : opposition x a b) :
    ground x ∧ (posited x a ∧ ¬independent x a) ∧ (posited x b ∧ ¬independent x b) := by
  obtain ⟨l,r⟩ := lowered x a b h
  exact ⟨unity x a b h l r,⟨l,lost x a l⟩,r,lost x b r⟩

-- @1684 设上与下互为逆关系，且一项在另一项之上就排除反向也在上。从上位可得一个与它有别的下位，后者不在前者之上。从下位也可得一个与它有别的上位，后者不在前者之下。|第 288 页先说上与下，继而说父与子。各项先作为一个位置出现，角色在关系中定出。
theorem aboveAndBelowInOneRelation (above below : X → X → Prop)
    (converse : ∀ x y, above x y ↔ below y x) (asymmetric : ∀ x y, above x y → ¬above y x) :
    (∀ x, (∃ y, above x y) → ∃ y, x ≠ y ∧ below y x ∧ ¬above y x) ∧
    (∀ y, (∃ x, below y x) → ∃ x, y ≠ x ∧ above x y ∧ ¬below x y) := by
  constructor
  · rintro x ⟨y,h⟩
    have no := asymmetric _ _ h
    exact ⟨y,fun e => by subst y; exact no h,(converse x y).mp h,no⟩
  · rintro y ⟨x,h⟩
    have a := (converse x y).mpr h
    have no := asymmetric _ _ a
    exact ⟨x,fun e => by subst y; exact no a,a,fun b => no ((converse y x).mpr b)⟩

-- @1709 目的在自己与对象之间置入工具，工具据此进入机械过程，目的本身免于直接承受机械的作用。若工具一经工作就承受磨损，则目的不直接受力，并有同一工具被置入、工作且承受磨损。|GW 12 第 166 页的「机巧」先涉及谁进入机械过程。此处按这次劳动分别标出目的和客体的位置。
theorem theImplementBearsTheMechanicalAction
    (interposed : X → F → Prop) (directlyExposed : X → Prop)
    (works enduresWear : F → Prop)
    (delegation : ∀ p m, interposed p m → works m ∧ ¬directlyExposed p)
    (wear : ∀ m, works m → enduresWear m)
    (p : X) (h : ∃ m, interposed p m) :
    ¬directlyExposed p ∧ ∃ m, interposed p m ∧ works m ∧ enduresWear m := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨act,f⟩ := delegation p m hm
  exact ⟨f,m,hm,act,wear m act⟩

-- @1709 给定为某一目的制成且实现了自身规定的成品。若它只有经使用和磨损才实现规定，使用又把它作为手段，则可以指出同一成品为某一目的制成，已实现规定，且在使用中既承受磨损又充当手段。|据第 168–169 页，分开工具所针对的制作和成品的使用。黑格尔举房屋和钟表，写到石料、梁木、轮轴所受的压力或摩擦。式中分别记制作所向和使用所向，未要求两者相异。
theorem finishedPurposeServingAFurtherPurpose
    (producedFor usedFor meansFor : X → F → Prop)
    (fulfils wearsDown : X → Prop)
    (throughUse : ∀ x, fulfils x → ∃ q, usedFor x q ∧ wearsDown x)
    (asMeans : ∀ x q, usedFor x q → meansFor x q)
    (p : F) (produced : ∃ x, producedFor x p ∧ fulfils x) :
    ∃ x q, producedFor x p ∧ fulfils x ∧ usedFor x q ∧ wearsDown x ∧ meansFor x q := by
  obtain ⟨x,h,doneWith⟩ := produced
  obtain ⟨q,use,wear⟩ := throughUse x doneWith
  exact ⟨x,q,h,doneWith,use,wear,asMeans x q use⟩

-- @1710 若活物占有外物就把它同化、用作手段，同化又使外物失去原有的特殊规定，则活物占有一件原有这类规定的外物时，既同化它又用它作手段，并能指出它失去的一项规定。|第 189 页关于占有和同化的同一主词与宾词。特取外物在此过程中丧失的规定。
theorem appropriationTransformsTheObject
    (appropriates assimilates uses : X → F → Prop) (former : F → I → Prop)
    (remains : X → F → I → Prop)
    (takes : ∀ l o, appropriates l o → assimilates l o ∧ uses l o)
    (loss : ∀ l o d, assimilates l o → former o d → ¬remains l o d)
    (l : X) (o : F) (h : appropriates l o) (before : ∃ d, former o d) :
    uses l o ∧ assimilates l o ∧ ∃ d, former o d ∧ ¬remains l o d := by
  obtain ⟨a,u⟩ := takes l o h
  obtain ⟨d,p⟩ := before
  exact ⟨u,a,d,p,loss l o d a p⟩

-- @1710 设有机体与外物的作用进入它的内部过程，这次作用的产物由该个体规定，凡由它这样规定的产物都维持这个体。给定这种作用及其产物，即可指出有机体同外物发生作用、规定此次作用的产物并借之维持自身。|第 189 页把肢体与外物的冲突称为再生产的客观环节，把产物系于起初活动的个体。由规定产物达到维持自身，在式中另列为前提。
theorem externalConflictInTheInternalProcess
    (interacts incorporates : X → F → Prop)
    (productOf : X → F → I → Prop) (determines maintains : X → I → Prop)
    (inner : ∀ l o, interacts l o → incorporates l o)
    (life : ∀ l o p, incorporates l o → productOf l o p → determines l p)
    (result : ∀ l p, determines l p → maintains l p)
    (l : X) (given : ∃ o p, interacts l o ∧ productOf l o p) :
    ∃ o p, interacts l o ∧ productOf l o p ∧ determines l p ∧ maintains l p := by
  obtain ⟨o,p,h,out⟩ := given
  have made := life l o p (inner l o h) out
  exact ⟨o,p,h,out,made,result l p made⟩

-- @1710 若作对方的个体同属一类，独立于某个体又要求与它有别，那么给定一个独立于这个体的对方，就有一个与它有别、与它同类且独立于它的对方。|据第 189–190 页，从自我维持接到类的关系。这里只写对方独立于该个体这一方向。第 190 页所说在另一独立个体中与自己相联系，尚未在此表达。
theorem anotherLivingIndividualAsObject
    (kind : X → F) (other independentOf : X → X → Prop)
    (same : ∀ x y, other x y → kind y = kind x)
    (distinct : ∀ x y, independentOf y x → y ≠ x)
    (x : X) (given : ∃ y, other x y ∧ independentOf y x) :
    ∃ y, y ≠ x ∧ kind y = kind x ∧ other x y ∧ independentOf y x := by
  obtain ⟨y,r,i⟩ := given
  exact ⟨y,distinct x y i,same x y r,r,i⟩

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

-- @1781 化学过程消失在中性产物中。若中性产物的静止只表示过程中尚缺的一环，过程在其中保存自身的静止又须包含这一环，就不能把产物的静止直接当作过程的自我维持。|附稿第 273 页把静止的两处用法接在一起。这里以是否具有那项返回自身的规定来说明区别。
theorem theRestOfTheNeutralProduct
    (neutralProduct bearsReturn maintainsProcess : X → Prop)
    (missing : ∀ x, neutralProduct x → ¬bearsReturn x)
    (condition : ∀ x, maintainsProcess x → bearsReturn x)
    (x : X) (p : neutralProduct x) : ¬maintainsProcess x :=
  fun h => missing x p (condition x h)

-- @1781 若过程中的规定在静止中仍被保存，并保有相互对立的力量，那么同一个规定既被保存又仍能参与运动。|第 273 页写到这种静止中各规定并未失去对立的力量。这里沿用原文中同一组规定作为两个谓词的对象。
theorem oppositionPreservedInRest
    (inProcess kept activeOpposition : X → F → Prop)
    (persists : ∀ x d, inProcess x d → kept x d)
    (power : ∀ x d, inProcess x d → kept x d → activeOpposition x d)
    (x : X) (h : ∃ d, inProcess x d) :
    ∃ d, inProcess x d ∧ kept x d ∧ activeOpposition x d := by
  obtain ⟨d,a⟩ := h
  have b := persists x d a
  exact ⟨d,a,b,power x d a b⟩

-- @1781 当有机体向外的活动包含机械和化学过程，而它同这些过程的关系又是返回自身时，便有一种自我维持的活动包含这些过程。|附稿第 274–275 页从过程的重新开始进到有机形态。同一活动兼有机械、化学的环节，这些环节在有机体中的地位由后两项前提给出。
theorem returnWithinTheOrganicShape
    (outward mechanical chemical returns maintains : X → Prop)
    (moments : ∀ x, outward x → mechanical x ∧ chemical x)
    (returning : ∀ x, outward x → returns x)
    (self : ∀ x, returns x → maintains x)
    (existsOutward : ∃ x, outward x) :
    ∃ x, mechanical x ∧ chemical x ∧ returns x ∧ maintains x := by
  obtain ⟨x,h⟩ := existsOutward
  obtain ⟨m,c⟩ := moments x h
  have back := returning x h
  exact ⟨x,m,c,back,self x back⟩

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
