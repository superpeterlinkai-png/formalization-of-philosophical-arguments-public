import PhilosophyLean.HegelLogicSystem
import PhilosophyLean.HegelSyllogism

namespace Recheck.Enz
open PhilosophyLean.HegelEncyclopedia Introduction LogicEntry

-- @939 可以有全部三位且两项规定互斥，仍有第四项与起始位同类却不等于三位中任何一项。|取二值的有序对。只按两项规定分类确实没有区分同类中多个成员的力量。
theorem fourthPlace :
    ∃ (outside returned : Bool × Bool → Prop) (l n s z : Bool × Bool),
      (¬outside l ∧ ¬returned l) ∧ outside n ∧ returned s ∧
      (∀ x, outside x → ¬returned x) ∧ Profile outside returned z l ∧
      z ≠ l ∧ z ≠ n ∧ z ≠ s := by
  refine ⟨(· = (true,false)), (· = (true,true)), (false,false),
    (true,false), (true,true), (false,true), ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · rintro _ rfl
    decide
  · unfold Profile
    decide
  all_goals decide

-- @972 只说每一项都有条件，仍可每一项都只以自己为条件。|“后退”若要求新项，就得约束关系。原证明所选后继例满足更强条件。
theorem selfDependency :
    ∃ r : Bool → Bool → Prop, (∀ i, ∃ j, r i j) ∧
      (∀ i j, r i j → i = j) ∧ ¬ ∃ i, ∀ j, ¬ r i j := by
  exact ⟨Eq, fun i => ⟨i,rfl⟩, fun _ _ h => h, fun ⟨i,h⟩ => h i rfl⟩

-- @980 可让在场的两项一真一假。从在场读数不能恢复其真假。|增加的真例排除了一律为假的常值解释。
theorem oneTrueOneFalse :
    ∃ p t : Bool → Prop, (∀ i, p i) ∧ t true ∧ ¬t false ∧
      ¬∃ read : Prop → Prop, ∀ i, read (p i) ↔ t i := by
  refine ⟨fun _ => True, (· = true), fun _ => trivial, rfl, by decide, ?_⟩
  rintro ⟨r, h⟩
  exact Bool.false_ne_true ((h false).mp ((h true).mpr rfl))

-- @985 对每个布尔输入 x，重复写 x 的记录首位保留输入，第二位不与它相反，整对能辨认输入。固定写成 (假,真) 的记录不能据此认出 x，重复写 x 的反值则首位不保留 x。|三项检验分别施于同一记录。有些失败联合发生，未断言三者相互独立。
theorem deficientRecords (x : Bool) :
    sideIn (fun i => (i,i)) x .abstract ∧
    ¬sideIn (fun i => (i,i)) x .dialectical ∧
    sideIn (fun i => (i,i)) x .speculative ∧
    ¬sideIn (fun _ => (false,true)) x .speculative ∧
    ¬sideIn (fun i => (!i,!i)) x .abstract := by
  refine ⟨rfl, fun h => h rfl, fun _ h => congrArg Prod.fst h, fun h => ?_, ?_⟩
  · have he := h (!x) rfl
    cases x <;> cases he
  · intro h
    cases x <;> cases h

-- @987 若完全遵照原项和其反转成对的编码，仅给出第一项就能复原整对。任意配对上办不到。|“由知性记录读不出结果”需留下不同的后续可能。当前二值例把后续固定了。
theorem recoverPair :
    (∃ read : Bool → Bool × Bool, ∀ x, read (understandingOnly x) = determinateResult x) ∧
    ¬∃ read : Bool → Bool × Bool, ∀ p : Bool × Bool, read p.1 = p := by
  refine ⟨⟨determinateResult,fun _ => rfl⟩,?_⟩
  rintro ⟨r,h⟩
  have e := (h (false,false)).symm.trans (h (false,true))
  exact Bool.false_ne_true (congrArg Prod.snd e)

-- @989 可有一次外展而无相应内入，也可有一次内入而无相应外展，两方向还可同在。|关系分别给定时三种组合都可构造，若从同一运动定义二者，需另查相互约束。
theorem separateDirections :
    ∃ out back : Nat → Nat → Prop,
      (out 0 1 ∧ ¬back 1 0) ∧ (back 2 1 ∧ ¬out 1 2) ∧
      (out 2 3 ∧ back 3 2) := by
  refine ⟨fun i j => j = i+1 ∧ i ≠ 1, fun j i => j = i+1 ∧ i ≠ 0, ?_⟩
  decide

-- @990 有三个不同位置且沿一步关系可从第一到第二再到第三，仍可没有从第三到第一的一步。|原先的空关系见证可以替换为严格递增的实路。
theorem threeOnARoute :
    ∃ (r : Nat → Nat → Prop) (a b c : Nat),
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ r a b ∧ r b c ∧ ¬r c a := by
  refine ⟨(· < ·), 0, 1, 2, ?_⟩
  decide

-- @991 任给先后关系和 x，若有两步通到 x，就不能说没有任何项先于 x。「若不能说没有任何项先于 x，就有两步通到 x」成立，当且仅当「若确有一项先于 x，就有两步通到 x」成立。|先后只取一个给定关系。这里把是否有前驱和是否不同明确分开。
theorem mediatedHasAPrior {X : Type} (precedes : X → X → Prop) (x : X) :
    ((∃ a b, precedes a b ∧ precedes b x) → ¬ (∀ t, ¬precedes t x)) ∧
    ((¬ (∀ t, ¬precedes t x) → ∃ a b, precedes a b ∧ precedes b x) ↔
      ((∃ t, precedes t x) → ∃ a b, precedes a b ∧ precedes b x)) := by
  constructor
  · rintro ⟨_,b,_,h⟩ hp
    exact hp b h
  · constructor
    · rintro h ⟨t,ht⟩
      exact h (fun hp => hp t ht)
    · intro h hn
      apply h
      exact Classical.byContradiction (fun n => hn (fun t ht => n ⟨t,ht⟩))

-- @995 若过渡仅依起点所具有的规定且没有到自己的过渡，则两个同样空的起点之间无论哪个方向都走不通。|这标明了试图单凭空规定表给出有向过渡的代价。没有排除通过别的规定发生的运动。
theorem emptyHasNoArrow {P X : Type} {d : P → X → Prop} {r : X → X → Prop} {x y : X}
    (ex : ∀ p, ¬d p x) (ey : ∀ p, ¬d p y)
    (stable : ∀ a b c, (∀ p, d p a ↔ d p b) → r a c → r b c)
    (irreflexive : ∀ a, ¬r a a) :
    ¬r x y ∧ ¬r y x := by
  have h := DeterminateBeing.emptyOrigin d r ex ey stable
  exact ⟨fun e => irreflexive y (h.1 e), fun e => irreflexive x (h.2 e)⟩

-- @1058 正重量不变且初始体积为正时，严格扩张使新体积也为正，并使新比重严格较小。|正分母时用交叉积比较新旧两个比值。这个推断没有假设加热必然使体积增大。
theorem lowerAfterExpansion {w v z : Nat} (hw : 0 < w) (hv : 0 < v) (h : v < z) :
    0 < z ∧ w * v < w * z ∧ ¬ EqualDensity w v w z := by
  exact ⟨Nat.lt_trans hv h,Nat.mul_lt_mul_of_pos_left h hw,expansionAltersDensity hw h⟩

-- @1076 就两个人和一件事可以安排权利与义务，使任意一方对另一方有权利当且仅当对方对他负有同项义务。甲（false）对乙（true）有此权利，乙对甲负有此义务，甲却不对任何人负同项义务。|同一主体如何既享有这项权利又负有义务，需要另写主体与自由意志内容的关系。
theorem whoIsBound :
    ∃ (right duty : Bool → Bool → Unit → Prop),
      (∀ a b i, right a b i ↔ duty b a i) ∧ right false true () ∧
      (∀ b, ¬duty false b ()) ∧ duty true false () := by
  refine ⟨fun a b _ => a = false ∧ b = true, fun b a _ => a = false ∧ b = true,
    fun _ _ _ => Iff.rfl, ⟨rfl,rfl⟩, fun _ h => Bool.false_ne_true h.2, rfl, rfl⟩

-- @1086 可以两项权利同样有保障，福利却一项有一项缺。|这个反例保留了有福利的正例，仍未给出福利怎样由制度提供。
theorem unevenWelfare :
    ∃ right welfare : Bool → Prop, (∀ x, right x) ∧ welfare true ∧ ¬ welfare false ∧
      ¬ ThroughTheSystem.Determined right welfare := by
  refine ⟨fun _ => True, (· = true), fun _ => trivial, rfl, by decide, ?_⟩
  rintro ⟨r,h⟩
  exact Bool.false_ne_true ((h false).mp ((h true).mpr rfl))

-- @1104 限定在非负整数时刻的同一条平方轨迹上，只给当前位置就可唯一确定下一位置。|此时位置已足以恢复时刻。原反例允许同一位置配上不同步差，不在这条轨迹之内。
theorem alongSquares :
    ∃ move : Nat → Option Nat, ∀ t : Nat,
      move (t*t) = some ((t+1)*(t+1)) := by
  refine (ThroughTheSystem.stepByStep (fun t : Nat => t*t) Nat.succ).mpr ?_
  intro s t eq
  have inc : ∀ a b : Nat, a < b → a*a < b*b :=
    fun _ _ h => Nat.mul_lt_mul_of_lt_of_le h (Nat.le_of_lt h)
      (Nat.lt_of_le_of_lt (Nat.zero_le _) h)
  rcases Nat.lt_trichotomy s t with h | h | h
  · exact False.elim ((Nat.ne_of_lt (inc s t h)) eq)
  · cases h
    rfl
  · exact False.elim ((Nat.ne_of_lt (inc t s h)) eq.symm)

-- @1132 同以一年若干等份计，能精确写出半、四分之三和五分之四时，份数必为二十的倍数，反之也成立。原例的四个年数在二十分格上依次为五十、五十五、五十六、六十。|分格是为逐项复核原例所选的度量。把金额从年数中分开，未作罚金与刑期的换算。
theorem originalFractions (n : Nat) :
    ((∃ a b c : Nat, 2*a = n ∧ 4*b = 3*n ∧ 5*c = 4*n) ↔ 20 ∣ n) ∧
    (2*50 = (2*2+1)*20 ∧ 4*55 = (4*2+3)*20 ∧ 5*56 = (5*2+4)*20 ∧ 60 = 3*20) := by
  constructor
  · constructor
    · rintro ⟨a,b,c,ha,hb,hc⟩
      omega
    · rintro ⟨k,rfl⟩
      exact ⟨10*k,15*k,16*k,by omega⟩
  · decide

-- @1132 同在原书给出的四个备选年数中取值，刑期随等级严格增加、最低最高两端又固定，中等刑期仍有两种不同选法。|两种选法只差二十分之一年。轻、中、重三级为强于原例的附加约束。
theorem middleUnderdetermined :
    ∃ f g : Fin 3 → Nat,
      (∀ i, (f i = 50 ∨ f i = 55 ∨ f i = 56 ∨ f i = 60) ∧
            (g i = 50 ∨ g i = 55 ∨ g i = 56 ∨ g i = 60)) ∧
      (∀ i j, i < j → f i < f j ∧ g i < g j) ∧
      f 0 = g 0 ∧ f 2 = g 2 ∧ f 1 + 1 = g 1 := by
  refine ⟨fun i => if i = 0 then 50 else if i = 1 then 55 else 60,
    fun i => if i = 0 then 50 else if i = 1 then 56 else 60, ?_⟩
  decide

-- @1148 先让所说的内容可以随主项和谓项而定。恰当固定谓项、换主项总不改内容时，才可只凭谓项表达它。|可取拥有这种内容的某个主项作存在判准，主项域为空也相容。是否可略去主项成了待验的条件。
theorem whenSubjectCanBeOmitted {A P : Type} (c : A → P → Prop) :
    (∃ f : P → Prop, ∀ a p, c a p ↔ f p) ↔
      (∀ p a b, c a p ↔ c b p) := by
  constructor
  · rintro ⟨f,h⟩ p a b
    exact (h a p).trans (h b p).symm
  · intro h
    refine ⟨fun p => ∃ a, c a p, fun a p => ⟨fun ha => ⟨a,ha⟩, ?_⟩⟩
    rintro ⟨b,hb⟩
    exact (h p b a).mp hb

open PhilosophyLean.HegelSyllogism

def unproved : Grounding → Nat
  | .immediate => 1
  | .inference l r => unproved l + unproved r

def inferences : Grounding → Nat
  | .immediate => 0
  | .inference l r => 1 + inferences l + inferences r

-- @1155 在这种双前提的有限根据树中，未再推证的直接前提出现次数总比推论次数多一。|相同前提若在两支出现要数两次。若允许共享子证的图，应另行计算。
theorem immediateLeaves (t : Grounding) :
    unproved t = inferences t + 1 := by
  induction t with
  | immediate => rfl
  | inference _ _ ih jh =>
    simp only [unproved,inferences,ih,jh]
    omega

end Recheck.Enz

namespace Recheck.Enz.Orbit

-- X, B are full axes. L is the full latus rectum. T is the period.
-- The squared area relation used in I.XV is an input here.
def areaRelation (x b l t y d m u : Nat) : Prop :=
  (x*b)*(x*b)*(m*(u*u)) = (y*d)*(y*d)*(l*(t*t))

-- @1055 两椭圆的长轴、短轴、通径、周期分别以自然数 x、b、l、t 和 y、d、m、u 表示。若 l、m 为正且 b²=xl、d²=ym，则面积比例式 (xb)²mu²=(yd)²lt² 等价于 x³u²=y³t²。|通径与面积速度的关系来自命题十四及等时扫过面积的比较。这里只算最后一步。
theorem periodLaw {x b l t y d m u : Nat} (hl : 0 < l) (hm : 0 < m)
    (hb : b*b = x*l) (hd : d*d = y*m) :
    areaRelation x b l t y d m u ↔ x*x*x*(u*u) = y*y*y*(t*t) := by
  have factor (a c h k v : Nat) (e : c*c = a*h) :
      (a*c)*(a*c)*(k*(v*v)) = a*a*a*(v*v)*(h*k) := by
    calc
      _ = (a*a)*(c*c)*(k*(v*v)) := by ac_rfl
      _ = _ := by rw [e]; ac_rfl
  unfold areaRelation
  rw [factor x b l m u hb, factor y d m l t hd, Nat.mul_comm m l]
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hl hm), fun h => congrArg (· * (l*m)) h⟩

-- Positive rational distance u/v, written without truncated subtraction or division.
def solution (q a b : Nat) : Prop :=
  ∃ u v : Nat, 0 < u ∧ 0 < v ∧ a*u + q*v = b*u

theorem scale {q a b : Nat} (hq : 0 < q) : solution q a b ↔ a < b := by
  constructor
  · rintro ⟨u,v,_,hv,h⟩
    have e : a*u < b*u := by
      rw [← h]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos hq hv)
    exact Nat.lt_of_mul_lt_mul_right e
  · intro h
    refine ⟨q,b-a,hq,Nat.sub_pos_of_lt h,?_⟩
    rw [Nat.mul_comm q, ← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt h)]

-- @1055 设自然数 p、l 均为正，令通径为 l，临界值为 c。方程 lu+lpv=cu 有正整数解当且仅当 l<c，方程 cu+lpv=lu 有正整数解当且仅当 c<l。两式都无正整数解当且仅当 l=c。|牛顿判定圆锥曲线种类还用焦点的位置以及极限图形。缺少有限解本身没有构造抛物线。
theorem conics {p l c : Nat} (hp : 0 < p) (hl : 0 < l) :
    (solution (l*p) l c ↔ l < c) ∧ (solution (l*p) c l ↔ c < l) ∧
    (¬solution (l*p) l c ∧ ¬solution (l*p) c l ↔ l = c) := by
  have q := Nat.mul_pos hl hp
  refine ⟨scale q,scale q,?_⟩
  rw [scale q, scale q]
  omega

-- @1055 设自然数 p、w 为正，通径 l 满足 lw²=2pv²。则 l 小于 4p 当且仅当 v² 小于 2w²，l 大于 4p 当且仅当 v² 大于 2w²。|已假定推论二的速度比，取非零距离和非零参照速度。没有把平方律直接用于瞬时半径。
theorem speed {p l w v : Nat} (hp : 0 < p) (hw : 0 < w)
    (h : l*(w*w) = 2*p*(v*v)) :
    (l < 4*p ↔ v*v < 2*(w*w)) ∧ (4*p < l ↔ 2*(w*w) < v*v) := by
  have e : 4*p*(w*w) = 2*p*(2*(w*w)) := by
    change (2*2)*p*(w*w) = _
    ac_rfl
  have h₂ : 0 < 2*p := by omega
  constructor
  · rw [← Nat.mul_lt_mul_right (Nat.mul_pos hw hw), h,e,Nat.mul_lt_mul_left h₂]
  · rw [← Nat.mul_lt_mul_right (Nat.mul_pos hw hw), h,e,Nat.mul_lt_mul_left h₂]

-- @1055 在圆周速度给出通径二倍于距离的情形，取正确的四倍，解的距离正等于原距离。若只取二倍就没有正的有限解。|检验 1687 年初版第 60 页推论一第一行比例中的漏项。该页紧接着的顶点比例已用四倍。
theorem vertex {p : Nat} (hp : 0 < p) :
    solution (2*p*p) (2*p) (4*p) ∧ ¬ solution (2*p*p) (2*p) (2*p) ∧
    (∀ u v : Nat, 2*p*u + 2*p*p*v = 4*p*u → u = p*v) := by
  have h₂ : 0 < 2*p := by omega
  refine ⟨⟨p,1,hp,by decide,?_⟩,?_,?_⟩
  · rw [Nat.mul_one, ← Nat.add_mul]
    exact congrArg (· * p) (by omega)
  · rw [scale (Nat.mul_pos h₂ hp)]
    omega
  · intro u v h
    have hi : 4*p = 2*p + 2*p := by omega
    rw [hi,Nat.add_mul, Nat.mul_assoc (2*p) p v] at h
    exact (Nat.mul_left_cancel h₂ (Nat.add_left_cancel h)).symm

-- @1055 任给自然数 v，有 v²×2²=2×2×v²。另对方程 au+qw=bu，取 (q,a,b) 为 (2,1,8)、(8,4,8)、(18,8,9) 时各有正整数解 (u,w)，取 (16,8,8) 时无正整数解。|这三例只检验严格不等式。速度平方为圆周速度平方两倍时的等号由上式核对。
theorem threeSpeeds :
    (∀ v : Nat, (v*v)*(2*2) = 2*2*(v*v)) ∧
    solution (1*2) 1 8 ∧ solution (4*2) 4 8 ∧ solution (9*2) 8 9 ∧
    ¬solution (8*2) 8 8 := by
  exact ⟨fun _ => Nat.mul_comm _ _, (scale (by decide)).mpr (by decide),
    (scale (by decide)).mpr (by decide), (scale (by decide)).mpr (by decide),
    fun h => Nat.lt_irrefl 8 ((scale (by decide)).mp h)⟩

end Recheck.Enz.Orbit
