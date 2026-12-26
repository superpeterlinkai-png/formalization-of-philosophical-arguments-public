import PhilosophyLean.FregeRussellBooks

/- 《数学哲学导论》IX，第 93–94 页。本文的整数从一数起。
   .0012 的有效部分 m = 12，d = 1，前面有 z = 2 个零。写作
   m / 10^(d+1+z)，删去小数点并把开头的零移到末尾，得到 m·10^z。-/
namespace Recheck.Decimals
open PhilosophyLean.Russell.Book PhilosophyLean.Russell.Book.Infinite
open PhilosophyLean.Frege.Book.ObjectModel

structure Decimal where
  m : Nat
  d : Nat
  z : Nat
  short : 10^d ≤ m
  long : m < 10^(d+1)
  trimmed : m%10 ≠ 0

def width (a : Decimal) := a.d + 1 + a.z
def code (a : Decimal) := a.m * 10^a.z
def sooner (a b : Decimal) := a.m * 10^(width b) < b.m * 10^(width a)

variable {m n k i j : Nat}

-- @2561 在正整数后添若干零，若原来末位非零，所得数能唯一确定原数和零的个数。|两边还保留着零就一起去掉。只剩一边有零与末位条件矛盾。
theorem splitCode (a : m%10 ≠ 0) (b : n%10 ≠ 0) (e : m*10^i = n*10^j) :
    m=n ∧ i=j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simpa using e
    | succ j =>
      rw [Nat.pow_succ,← Nat.mul_assoc, Nat.pow_zero,Nat.mul_one] at e
      exact (a (e.symm ▸ Nat.mul_mod_left (n*10^j) 10)).elim
  | succ i ih =>
    cases j with
    | zero =>
      rw [Nat.pow_succ,← Nat.mul_assoc,Nat.pow_zero,Nat.mul_one] at e
      exact (b (e ▸ Nat.mul_mod_left (m*10^i) 10)).elim
    | succ j =>
      rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc] at e
      obtain ⟨u,v⟩ := ih (Nat.mul_right_cancel (by decide) e)
      exact ⟨u,congrArg Nat.succ v⟩

-- @2561 每个正整数都能分为一个末位非零的数和若干个尾零。|零单独留下。它不能以这条规则还原成正小数。
theorem strip (h : 0<n) : ∃ m z : Nat, m%10 ≠ 0 ∧ m*10^z = n := by
  induction n using Nat.strongInductionOn with
  | ind n ih =>
    by_cases b : n%10 = 0
    · obtain ⟨m,z,e,u⟩ := ih (n/10) (Nat.div_lt_self h (by decide)) (by omega)
      refine ⟨m,z+1,e,?_⟩
      rw [Nat.pow_succ,← Nat.mul_assoc,u]
      omega
    · exact ⟨n,0,b,by simp⟩

-- @2561 末位非零的自然数能放入某一十进位范围（低端含，高端不含）。|这里证明存在性。界定有效数字的总位数要把 d 加一。
theorem rangeExists (t : m%10 ≠ 0) : ∃ d : Nat, 10^d ≤ m ∧ m < 10^(d+1) := by
  have large (n : Nat) : n < 10^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ]; omega
  obtain ⟨d,h,u⟩ := leastWitness (P := fun x => m < 10^(x+1))
    ⟨m,Nat.lt_trans (Nat.lt_succ_self m) (large (m+1))⟩
  refine ⟨d,?_,h⟩
  cases d with
  | zero => simp; omega
  | succ i => exact Nat.le_of_not_gt (fun l => Nat.not_succ_le_self i (u i l))

-- @2561 若有限小数 a 的有效部分 m 小于十的 k+1 次方，则记录的有效位数减一所得的 d 至多为 k。|保留「距小数点几位」这个参数，不能只看删掉前导零以后的整数。
theorem sameRange (a : Decimal) (h : a.m < 10^(k+1)) : a.d ≤ k := by
  apply Nat.le_of_not_gt
  intro d
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right (by decide) d) a.short) h

-- @2561 有效部分与开头零的个数相同就给出同一小数记录。|先用范围的唯一性消去位数这项冗余资料。
theorem equal (a b : Decimal) (h : a.m = b.m) (z : a.z=b.z) : a=b := by
  have d := Nat.le_antisymm (sameRange a (k:=b.d) (h.symm ▸ b.long))
    (sameRange b (k:=a.d) (h ▸ a.long))
  cases a
  cases b
  congr

-- @2561 将开头的零移到末尾给出无重复的整数编号，且编号全为正数。|末位非零排除了 .12 和 .120 被当成两项的可能。
theorem assigned : Inj code ∧ ∀ a, 0 < code a := by
  constructor
  · intro a b e
    obtain ⟨u,v⟩ := splitCode a.trimmed b.trimmed e
    exact equal a b u v
  · exact fun a => Nat.mul_pos (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) a.short)
      (Nat.pow_pos (by decide))

abbrev Positive := {n : Nat // 0<n}
def place (a : Decimal) : Positive := ⟨code a,assigned.2 a⟩

-- @2561 删点并转移前导零后恰好把所有正整数都编号一次。|正数 n 的尾零要全部移回开头，再把小数点写到最前面。
theorem both : Inj place ∧ Onto place := by
  refine ⟨fun a b h => assigned.1 (congrArg Subtype.val h),?_⟩
  rintro ⟨n,h⟩
  obtain ⟨m,z,t,rfl⟩ := strip h
  obtain ⟨d,u,v⟩ := rangeExists t
  exact ⟨⟨m,d,z,u,v,t⟩,rfl⟩

-- @2561 前导零个数为零的这类有限小数，和除以十余数非零的自然数之间存在双射。|下界是 .1，上界不含 1。先做这一步才能看清原文后来增加了什么。
theorem restricted : Same {a : Decimal // a.z=0} {n : Nat // n%10 ≠ 0} := by
  refine ⟨fun a => ⟨a.val.m,a.val.trimmed⟩,?_,?_⟩
  · rintro ⟨x,h⟩ ⟨y,k⟩ e
    exact Subtype.eq (equal x y (congrArg Subtype.val e) (h.trans k.symm))
  · rintro ⟨m,t⟩
    obtain ⟨d,l,u⟩ := rangeExists t
    exact ⟨⟨⟨m,d,0,l,u,t⟩,rfl⟩,rfl⟩

-- @2561 所有记录都代表严格小于一的数。|用有效位数加前导零数得到分母的指数。
theorem below (x : Decimal) : x.m < 10^(width x) :=
  Nat.lt_of_lt_of_le x.long (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))

-- @2561 末位非零且小于分母的正整数分子，可在指定小数位数写成记录。|给定分母为十的幂。有效位数以外的位置都补在前面。
theorem writeAt (t : m%10 ≠ 0) (l : m < 10^k) :
    ∃ x : Decimal, x.m=m ∧ width x=k := by
  obtain ⟨d,u,v⟩ := rangeExists t
  have h : d<k := Nat.lt_of_not_le (fun z =>
    Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right (by decide) z) u) l)
  exact ⟨⟨m,d,k-(d+1),u,v,t⟩,rfl,Nat.add_sub_of_le h⟩

-- @2561 以大小比较这些小数，得到一个严格全序。|两个值相等时，共同分母下分子的尾零个数相等，因而小数位数也相等。
theorem ordered : Serial sooner := by
  constructor
  · exact fun x => Nat.lt_irrefl _
  · intro x y z h k
    apply Nat.lt_of_mul_lt_mul_right (a:=10^(width y))
    have l := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (n:=width z) (a:=10) (by decide))
    have r := Nat.mul_lt_mul_of_pos_right k (Nat.pow_pos (n:=width x) (a:=10) (by decide))
    rw [Nat.mul_right_comm y.m] at l
    rw [Nat.mul_right_comm x.m,Nat.mul_right_comm z.m]
    exact Nat.lt_trans l r
  · intro x y d
    rcases Nat.lt_trichotomy (x.m*10^(width y)) (y.m*10^(width x)) with h|h|h
    · exact Or.inl h
    · obtain ⟨e,u⟩ := splitCode x.trimmed y.trimmed h
      have v := Nat.le_antisymm (sameRange x (k:=y.d) (e.symm ▸ y.long))
        (sameRange y (k:=x.d) (e ▸ x.long))
      unfold width at u
      exact (d (equal _ _ e (by omega))).elim
    · exact Or.inr h

-- @2562 任取两个大小不同的记录，能在其间写出另一个记录。|通分到十的幂，再细分一位，所得新分子特意不以零收尾。
theorem between : Dense sooner := by
  intro x y h
  let k := width x + width y
  let a := x.m*10^(width y)
  let b := y.m*10^(width x)
  have b1 : b ≤ 10^k := by
    dsimp only [k,b]
    rw [Nat.add_comm,Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt (below y))
  obtain ⟨m,t,u,l,r⟩ := decimalBetween (a:=a) (b:=b) (k:=k) h b1
  obtain ⟨z,e,v⟩ := writeAt t u
  refine ⟨z,?_,?_⟩
  · unfold sooner
    rw [e,v]
    apply Nat.lt_of_mul_lt_mul_right (a:=10^(width y))
    rw [Nat.mul_right_comm x.m,Nat.mul_assoc m,← Nat.pow_add]
    exact l
  · unfold sooner
    rw [e,v]
    apply Nat.lt_of_mul_lt_mul_right (a:=10^(width x))
    rw [Nat.mul_right_comm y.m,Nat.mul_assoc m,← Nat.pow_add,Nat.add_comm (width y)]
    exact r

-- @2562 这些有限小数和正整数间存在双射。按数值先后排列小数，得到稠密的严格全序，且此序不是良序。|不借另一条用所有正比来数的证明。取 .1 和 .2 已足以排除良序。
theorem original : Same Decimal {n : Nat // 0<n} ∧ Serial sooner ∧ Dense sooner ∧ ¬ WellOrdered sooner :=
  ⟨⟨place,both⟩,ordered,between,fun w => noDenseWell w
    (x:=⟨1,0,0,by decide,by decide,by decide⟩)
    (y:=⟨2,0,0,by decide,by decide,by decide⟩) (by unfold sooner width; decide) between⟩

-- @2561 小数至少是十分之一恰好是没有前导零的情形。|左端可以取到。删去小数点以后，原来的位值次序不随整数自身的大小决定。
theorem endpoint (x : Decimal) : 10^(width x) ≤ x.m*10 ↔ x.z = 0 := by
  constructor
  · intro h
    by_cases z : x.z=0
    · exact z
    have lower : 10^(x.d+1+1) ≤ 10^(width x) :=
      Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (by omega) _)
    rw [Nat.pow_succ] at lower
    exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right x.long (show 0<10 by decide))
      (Nat.le_trans lower h)).elim
  · intro z
    unfold width
    rw [z,Nat.add_zero,Nat.pow_succ]
    exact Nat.mul_le_mul_right 10 x.short

-- @2561 .0012 配给 1200，.12 配给 12，.2 配给 2，小数按这个次序递增。|若删点后照所得整数的普通大小来排，三项的顺序恰好倒转。
theorem exampleOrder :
    let x : Decimal := ⟨12,1,2,by decide,by decide,by decide⟩
    let y : Decimal := ⟨12,1,0,by decide,by decide,by decide⟩
    let z : Decimal := ⟨2,0,0,by decide,by decide,by decide⟩
    code x=1200 ∧ code y=12 ∧ code z=2 ∧ sooner x y ∧ sooner y z := by
  simp only [sooner,code,width]
  decide

-- @2562 在任意两个不同的小数之间可写出一条严格上升的无穷进列。|一次插入不能直接当作无穷多项。逐次保留右端，以上回插入点作新的左端。
theorem infinitelyBetween (a b : Decimal) (h : sooner a b) :
    ∃ f : Nat → Decimal, Inj f ∧ (∀ n, sooner a (f n) ∧ sooner (f n) b) ∧
      (∀ i j, i < j → sooner (f i) (f j)) := by
  let L := {z // sooner z b}
  let step := fun t : L => (⟨_,(Classical.choose_spec (between t.property)).2⟩ : L)
  have strict (t : L) : sooner t.val (step t).val := (Classical.choose_spec (between t.property)).1
  let g : Nat → L := fun n => Nat.rec ⟨a,h⟩ (fun _ x => step x) n
  have rise {i j : Nat} (k : i<j) : sooner (g i).val (g j).val := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases e : i=j
      · subst i
        exact strict (g j)
      · exact ordered.trans (ih (by omega)) (strict (g j))
  refine ⟨fun n => (g (n+1)).val,?_,fun n => ⟨rise (i:=0) (Nat.zero_lt_succ n), (g (n+1)).property⟩,
    fun _ _ u => rise (Nat.succ_lt_succ u)⟩
  intro i j e
  change (g (i+1)).val = (g (j+1)).val at e
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact (ordered.diverse _ (e ▸ rise (Nat.succ_lt_succ l) :
      sooner (g (j+1)).val (g (j+1)).val)).elim
  · exact l
  · exact (ordered.diverse _ (e ▸ rise (Nat.succ_lt_succ l) :
      sooner (g (j+1)).val (g (j+1)).val)).elim

def precedes (m n : Positive) := ∃ x y, place x=m ∧ place y=n ∧ sooner x y

def arrangement : Correlator sooner precedes where
  map := place
  inj := fun e => both.1 e
  onto := both.2
  respects x y := by
    constructor
    · exact fun h => ⟨x,y,rfl,rfl,h⟩
    · rintro ⟨v,w,e,f,h⟩
      exact both.1 e ▸ both.1 f ▸ h

-- @2562 所有正整数按其原来的正小数比较，成稠密的严格全序，且没有良序。|关系直接定义在整数上。用无尾零的小数回填，所引入的先后关系因唯一性而确定。
theorem onNumbers : Serial precedes ∧ Dense precedes ∧ ¬ WellOrdered precedes := by
  refine ⟨arrangement.transfer ordered,?_,fun w =>
    original.2.2.2 (transferWell arrangement.reverse w)⟩
  rintro a b ⟨x,y,rfl,rfl,h⟩
  obtain ⟨z,l,r⟩ := between h
  exact ⟨place z,(arrangement.respects x z).mp l,(arrangement.respects z y).mp r⟩

end Recheck.Decimals
