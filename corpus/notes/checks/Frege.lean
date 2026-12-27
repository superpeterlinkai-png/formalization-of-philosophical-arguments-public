import PhilosophyLean.FregeRussellBooks

namespace Recheck.Frege
open PhilosophyLean.Frege PhilosophyLean.Frege.Book
open PhilosophyLean.Frege.Book.Admission

def permissive : Calculus Bool := { twoSources with
  licenses := fun p q => p = true ∧ q = false }

-- @1788 只在旧演算增许从第一判断转写成第二判断，第二判断就获得分析证明，原演算里没有。|两处的逻辑原理、专门律和事实表都相同。此处专门用一条未经审查的许可试探分类。
theorem unchecked :
    Analytic permissive false ∧ ¬Analytic twoSources false :=
  ⟨⟨.define (p := true) ⟨rfl,rfl⟩ (.logic rfl), True.intro⟩, Discovery.stimulusTest.2.2.2.2⟩

universe u
variable {P : Type u} {S : Calculus P} {p : P}

def hasFact {p : P} : ProofTree S p → Prop
  | .logic _ | .special _ => False
  | .observed _ => True
  | .define _ t => hasFact t
  | .infer _ t w => hasFact t ∨ hasFact w

-- @1789 一棵证明树可作先天证明，恰好当它的所有支路都不含个别事实叶。|旧演算以外的许可理由须先写进证明树，才会接受这项检查。
theorem factTest (t : ProofTree S p) : GeneralProof false t ↔ ¬hasFact t := by
  induction t with
  | logic _ | special _ | observed _ => simp [GeneralProof, hasFact]
  | define _ _ ih => exact ih
  | infer _ _ _ ih jh => simp only [GeneralProof, hasFact, ih, jh, not_or]

-- @1789 对已有证明的判断，先天性失败恰好要求每一棵证明树用到个别事实。|从双重否定回到肯定用了经典逻辑。有证明的限制用于避免把无证明者误读成后天真理。
theorem factRequired (_t : ProofTree S p) :
    ¬Apriori S p ↔ ∀ t : ProofTree S p, hasFact t := by
  constructor
  · intro h t
    exact Classical.byContradiction fun h' => h ⟨t,(factTest t).mpr h'⟩
  · rintro h ⟨t, ht⟩
    exact (factTest t).mp ht (h t)

/- 格拉斯曼《算术教本》柏林 1861 年本 3–5 页第 7–17 条。
   以整数及独立给定的后继实现双向基本列，e 对应 1。-/
def moves (f : Int → Int → Int) := ∀ a b, f a (b+1) = f a b + 1

-- @1795 双向整数列上，单取递推式恰把每一行限制成平移。平移量为该行在 1 处的值减 1。|对右参数在零的两边分别归纳。此时尚未用到第 8 条。
theorem translation (f : Int → Int → Int) :
    moves f ↔ ∀ a b, f a b = f a 1 + b - 1 := by
  constructor
  · intro h a b
    have z : f a 0 = f a 1 - 1 := by
      have h0 : f a 1 = f a 0 + 1 := h a 0
      omega
    cases b with
    | ofNat n =>
      induction n with
      | zero => simpa using z
      | succ n ih =>
        have i : Int.ofNat (n+1) = Int.ofNat n + 1 := rfl
        rw [i, h, ih]
        omega
    | negSucc n =>
      induction n with
      | zero =>
        have i := h a (.negSucc 0)
        rw [show Int.negSucc 0 + 1 = 0 by decide] at i
        simp only [Int.negSucc_eq] at i ⊢
        omega
      | succ n ih =>
        have i := h a (.negSucc (n+1))
        rw [show Int.negSucc (n+1) + 1 = Int.negSucc n by simp only [Int.negSucc_eq]; omega] at i
        simp only [Int.negSucc_eq] at i ih ⊢
        omega
  · intro h a b
    rw [h a (b+1), h a b]
    omega

-- @1796 整数上的二元运算 f 逐项等于整数加法，当且仅当任意 a、b 都满足 f(a,b+1)=f(a,b)+1，且任意 a 都有 f(a,1)=a+1。|以标准整数列作模型，给出存在性与唯一性。从这一重建不能断定作者在第 15 条已经写下证明。
theorem unitFixes (f : Int → Int → Int) :
    (moves f ∧ ∀ a, f a 1 = a+1) ↔ f = fun a b => a+b := by
  constructor
  · rintro ⟨h,u⟩
    funext a b
    rw [(translation f).mp h a b, u]
    omega
  · intro e
    rw [e]
    exact ⟨fun a b => (Int.add_assoc a b 1).symm, fun _ => rfl⟩

-- @1796 若整数运算满足 f(a,b+1)=f(a,b)+1，且 f(a,1)=a+1，则对任意整数 a 有 f(a,0)=a 和 f(a,−1)=a−1。对任意自然数 a、b，把正整数写成下标加一，就有 f(a+1,b+1)=(a+1+b)+1。|此处的 0 是整数零，旧式中的下标 0 对应正单位。
theorem bothDirections (f : Int → Int → Int) (h : moves f) (u : ∀ a, f a 1 = a+1) :
    (∀ a, f a 0 = a ∧ f a (-1) = a-1) ∧
    (∀ a b : Nat, f (a+1) (b+1) = ↑(a+1+b : Nat) + 1) := by
  rw [(unitFixes f).mp ⟨h,u⟩]
  constructor <;> intros <;> dsimp only <;> omega

/-- 凡含正单位，且对向前一步和从后一步退回都封闭的部分，已包括整列。 -/
def oneLine {A : Type u} (s : A → A) (e : A) :=
  ∀ C : A → Prop, C e → (∀ x, C x ↔ C (s x)) → ∀ x, C x

-- @1796 后继单射且整列由一个单位向两边生成时，同意单位条款和递推的两个运算相等。|只证唯一性。证明沿列传播各行相同这一性质，无需先规定整数加法。
theorem lineUnique {A : Type u} {s : A → A} {e : A}
    (all : oneLine s e) (inj : ∀ x y, s x = s y → x = y)
    {f g : A → A → A}
    (u : ∀ x, f x e = s x) (v : ∀ x, g x e = s x)
    (hf : ∀ x y, f x (s y) = s (f x y)) (hg : ∀ x y, g x (s y) = s (g x y)) :
    f = g := by
  funext x y
  apply all (fun z => f x z = g x z) ((u x).trans (v x).symm) _ y
  intro z
  dsimp only
  rw [hf, hg]
  exact ⟨congrArg s, inj _ _⟩

-- @1796 两列并排，各自向前向后都无尽头。两种运算同意单位、后继和递推，在另一列上可以不同。|这一改动撤去从一个单位生成全列的条件。格拉斯曼第 7 条按生成过程只取一列。
theorem extraLine :
    let s : Bool × Int → Bool × Int := fun x => (x.1,x.2+1)
    let e : Bool × Int := (true,1)
    (∀ x y, s x = s y → x = y) ∧ (∀ x, ∃ y, s y = x) ∧
    ∃ f g : Bool × Int → Bool × Int → Bool × Int,
      (∀ x, f x e = s x) ∧ (∀ x, g x e = s x) ∧
      (∀ x y, f x (s y) = s (f x y)) ∧ (∀ x y, g x (s y) = s (g x y)) ∧ f ≠ g := by
  refine ⟨?_,?_,(fun x y => (x.1,x.2+y.2)),(fun x y => (if y.1 then x.1 else !x.1,x.2+y.2)),
    fun _ => rfl,fun _ => rfl,?_,?_,?_⟩
  · intro x y h
    have c := congrArg Prod.fst h
    have d := congrArg Prod.snd h
    dsimp only at c d
    exact Prod.ext c (by omega)
  · rintro ⟨b,x⟩
    exact ⟨(b,x-1),Prod.ext rfl (show x - 1 + 1 = x by omega)⟩
  · exact fun x y => Prod.ext rfl (Int.add_assoc _ _ _).symm
  · exact fun x y => Prod.ext rfl (Int.add_assoc _ _ _).symm
  · intro h
    have eq := congrFun (congrFun h (true,0)) (false,0)
    exact Bool.false_ne_true (congrArg Prod.fst eq.symm)

open PhilosophyLean.Frege.Book.Concepts
open PhilosophyLean.Frege.Book.Context

-- @1833 比较一千项需列四十九万九千五百个不重复对。|从总公式取值，对应原书第 57 页分数式。
theorem thousand : pairChecks 1000 = 499500 := by
  have get (k : Nat) (e : k = 999) : pairChecks (k+1) = 499500 := by
    have h := pairFormula k
    have eq : (k+1)*k = 999000 := e.symm ▸ (show (999+1)*999 = 999000 by decide)
    omega
  exact get 999 rfl

-- @1834 若已知至少有两项，给出全部有名的不同对便足以恢复原概念的实例范围。|把差异事实两端所指的对象保留下来才有这一结论。若只剩抽象差别的形式，输入已经改变。
theorem recoverPairs {A : Type u} {F : A → Prop} {a b : A} (fa : F a) (fb : F b) (ab : a ≠ b) :
    (fun x => ∃ y, distinctPairs F x y) = F := by
  funext x
  apply propext
  constructor
  · rintro ⟨y,h⟩
    exact h.1
  · intro h
    by_cases e : x = a
    · exact ⟨b,h,fb,e.symm ▸ ab⟩
    · exact ⟨a,h,fa,e⟩

-- @1841 在给定的计数规则下，设平面三角形的三角和为 180 度，平面等边三角形的三个角都相等。则平面等边三角形中至少有一个角为 90 度的个数是零。|角和定理与等边推出等角是明列前提。这里用整度数验算。
theorem straight {A B : Type u} (C : Counting A B) (plane equilateral : A → Prop)
    (p q r : A → Nat) (sum : ∀ x, plane x → p x + q x + r x = 180)
    (angles : ∀ x, plane x → equilateral x → p x = q x ∧ q x = r x) :
    C.count (fun x => plane x ∧ equilateral x ∧ (p x = 90 ∨ q x = 90 ∨ r x = 90)) =
      C.zero := by
  apply (C.zeroIff _).mpr
  rintro x ⟨t,eq,h⟩
  have k := sum x t
  have a := angles x t eq
  omega

-- @1841 只给角和而不给等边与等角的关系，给一例贴上等边标签仍可令三角为九十、六十、三十度。|反例只试孤立谓词的效力，不把这些角的三角形当作欧氏等边三角形。
theorem noBridge :
    ∃ (E : Unit → Prop) (p q r : Unit → Nat), (∀ x, p x + q x + r x = 180) ∧
      ∃ x, E x ∧ p x = 90 ∧ p x ≠ q x :=
  ⟨fun _ => True,fun _ => 90,fun _ => 60,fun _ => 30,fun _ => rfl,(),True.intro,rfl,by decide⟩

def markAt (i : Fin 4) : Fin 4 → Prop := fun j => j = i
def marks : (Fin 4 → Prop) → Prop := fun F => ∃ i, F = markAt i

-- @1846 把 Zahl 的四个字母位置各自成组，依次删去所指的四组，按第 55 节的整句规则能说四。|在已有「两个划分都覆盖全词而字母组不数为一」之外，明确给出四个不同的见证。没有假定字形等同于位置。
theorem fourMarks : says 4 marks := by
  have ne (i j : Fin 4) (h : i ≠ j) : markAt i ≠ markAt j := by
    intro e
    exact h ((Iff.of_eq (congrFun e i)).mp rfl)
  refine ⟨markAt 0,⟨0,rfl⟩,markAt 1,⟨⟨1,rfl⟩,ne 1 0 (by decide)⟩,markAt 2,
    ⟨⟨⟨2,rfl⟩,ne 2 0 (by decide)⟩,ne 2 1 (by decide)⟩,markAt 3,
    ⟨⟨⟨⟨3,rfl⟩,ne 3 0 (by decide)⟩,ne 3 1 (by decide)⟩,ne 3 2 (by decide)⟩,?_⟩
  rintro F ⟨⟨⟨⟨⟨i,rfl⟩,a⟩,b⟩,c⟩,d⟩
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with e|e|e|e
  · exact a (congrArg markAt e)
  · exact b (congrArg markAt e)
  · exact c (congrArg markAt e)
  · exact d (congrArg markAt e)

open PhilosophyLean.Frege.Book.Series

-- @1857 第一组名字以自然数为标记且各指自身，第二组只有一个名字，指零。若改让两组名字都只在两个布尔值中取所指，则无论分别怎样取，都不能保持每一个句子的原有真值。|证明只用第一组里零、一、二的相等句，第二组的赋值任意。
theorem threePictures (i : Nat → Bool) (j : Unit → Bool) :
    ¬ ∀ p : Sentence Nat Unit, truth id (fun _ => 0) p ↔ truth i j p := by
  intro h
  have inj (a b : Nat) (e : i a = i b) : a = b := (h (.eq (.inl a) (.inl b))).mpr e
  have p : i 0 ≠ i 1 := fun h => Nat.zero_ne_one (inj _ _ h)
  have q : i 0 ≠ i 2 := fun h => (by decide : 0 ≠ (2 : Nat)) (inj _ _ h)
  have r : i 1 ≠ i 2 := fun h => (by decide : 1 ≠ (2 : Nat)) (inj _ _ h)
  cases a : i 0 <;> cases b : i 1 <;> cases c : i 2 <;> simp_all

-- @1890 把条件放宽到正分母、任意整数分子，只要分数小于一，就能找出仍小于一而更大的分数。|分子分母各加一，比较按交叉相乘。连零和负数也准许代入。
theorem allBelowOne (a b : Int) (hb : 0 < b) (h : a < b) :
    ∃ c d : Int, 0 < d ∧ c < d ∧ a*d < c*b := by
  refine ⟨a+1,b+1,by omega,by omega,?_⟩
  rw [Int.mul_add,Int.add_mul,Int.one_mul,Int.mul_one]
  omega

-- @1915 从 k（零或一）起，取开头两数中的偶数 t。所有不小于 k 的数按奇数在前、偶数在后、同类按大小排列。没有从自然数到自然数的函数既列尽这些数，又使指标的严格先后和相应函数值的新次序双向相符。|下界可为零或一。若首个偶数出现在某一编号，它既不能是首项，也不可能有编号所给的直接前项。
theorem noEnumeration (k t : Nat) (low : k ≤ 1) (first : k ≤ t) (even : t%2 = 0)
    (small : t ≤ k+1) :
    ¬ ∃ f : Nat → Nat, (∀ x, k ≤ x → ∃ i, f i = x) ∧
      (∀ i j, i < j ↔ oddFirst k (f i) (f j)) := by
  rintro ⟨f,full,ord⟩
  have a := firstEven k t low first even small
  obtain ⟨i,e⟩ := full t first
  obtain ⟨j,b⟩ := full 13 (by omega)
  have ji := (ord j i).mpr (b.symm ▸ e.symm ▸ a.1)
  cases i with
  | zero => exact Nat.not_lt_zero j ji
  | succ n =>
    have none := a.2.1 (f n)
    rw [← e] at none
    apply none
    refine ⟨(ord n _).mp (Nat.lt_succ_self n),?_⟩
    rintro ⟨z,l,r⟩
    obtain ⟨m,em⟩ := full z r.1
    subst z
    have nm := (ord n m).mpr l
    have mn := (ord m _).mpr r
    omega

open PhilosophyLean.Russell.Book PhilosophyLean.Russell.Book.Infinite

-- @1915 罗素第九章的 i 号指 i＋1。换回正整数后，先列奇数再列偶数的两份定义逐对相合。|罗素表中偶数下标指奇数，移到末尾的是奇数下标。这里和弗雷格例子的正整数读法比较。
theorem labelConvention (i j : Nat) :
    oddBlock i j ↔ oddFirst 1 (i+1) (j+1) := by
  unfold oddBlock oddFirst
  omega

-- @2540 从零起编号时，第 n 步把第 i 号对象移到末段，当且仅当它的标号 i+1 为偶数且不超过 2n。|本式逐个还原被移走的数，不从序型相同推断标签相同。
theorem detachedLabel (n i : Nat) :
    detached n i ↔ (i+1)%2 = 0 ∧ i+1 ≤ 2*n := by
  unfold detached
  omega

-- @2828 两个正数都不超过 2n 时，第 n 步的相对次序已同奇数在前的次序一致。|使用从零起的下标比较。每一对各有足够的阶段，不保证存在一个全体通用的阶段。
theorem agreementAfter (i j n : Nat) (a : i+1 ≤ 2*n) (b : j+1 ≤ 2*n) :
    moved n i j ↔ oddFirst 1 (i+1) (j+1) :=
  (stabilizes i j n a b).trans (labelConvention i j)

-- @2828 每一个有限阶段里，仍有一对数的次序与最终排列相反。|取还没移走的下一偶数和紧随它的奇数，两个见证随 n 改变。
theorem noFinalStage (n : Nat) :
    ∃ i j, moved n i j ∧ ¬ oddFirst 1 (i+1) (j+1) := by
  refine ⟨2*n+1,2*n+2,?_⟩
  unfold moved detached oddFirst
  omega

-- @2549 这个次序是良序。给定任意一批位置，只要有排在这一批全体之后的位置，就有最靠前的这种位置。|用第九章两列相接的证明，核康托尔 1883 年第 548–549 页所说对任意选集的条件。
theorem afterAny :
    WellOrdered oddBlock ∧
    ∀ D, (∃ z, After oddBlock D z) → ∃ z, Immediately oddBlock D z := by
  obtain ⟨m⟩ := allMoves
  have w := transferWell m (sumWell natWell natWell)
  exact ⟨w, nextOfSelection w⟩

-- @1915 在含零的读法下，零是全体奇数之后的第一项，却不是任意单个奇数的直接后项。|一整类后面的第一项未必直接挨着类中哪一项，这正是两种问题的差别。
theorem afterTheOdds :
    Immediately (oddFirst 0) (fun i => i%2 = 1) 0 ∧ ∀ x, ¬adjacent (oddFirst 0) x 0 := by
  refine ⟨⟨?_,?_⟩,(firstEven 0 0 (by decide) (Nat.le_refl _) rfl (by decide)).2.1⟩
  · intro y h
    unfold oddFirst
    omega
  · intro z hz e
    have odd : z%2 = 1 := by unfold oddFirst at e; omega
    have bad := hz z odd
    unfold oddFirst at bad
    omega

-- @1915 常序与含零的奇数在前之序具有同一批项，二者都良序，却不能保序一一配对。|恒等映射足以保持个数。康托尔 1883 年比较良序集合所用的还包括次序。
theorem wellOrderedDifference :
    WellOrdered usual ∧ WellOrdered (oddFirst 0) ∧
    Equinumerous (fun _ : Nat => True) (fun _ => True) ∧
    ¬Nonempty (Correlator usual (oddFirst 0)) := by
  have w : WellOrdered (oddFirst 0) := by
    have m : Correlator twiceOmega (oddFirst 0) := {
      map := fun i => match i with | .inl x => 2*x+1 | .inr x => 2*x
      inj := by
        rintro (x|x) (y|y) h <;> dsimp only at h
        · exact congrArg Sum.inl (by omega)
        · omega
        · omega
        · exact congrArg Sum.inr (by omega)
      onto := by
        intro x
        by_cases p : x%2 = 1
        · exact ⟨.inl (x/2),show 2*(x/2)+1 = x by omega⟩
        · exact ⟨.inr (x/2),show 2*(x/2) = x by omega⟩
      respects := by
        rintro (x|x) (y|y) <;> simp only [twiceOmega,PhilosophyLean.Russell.Book.Likeness.join,usual,
          oddFirst,true_iff,false_iff] <;> omega }
    exact transferWell m (sumWell natWell natWell)
  refine ⟨natWell,w,Independent.reflMatch _,?_⟩
  rintro ⟨m⟩
  exact noEnumeration 0 0 (by decide) (Nat.le_refl _) rfl (by decide) ⟨m.map,fun x _ => m.onto x,m.respects⟩

-- @1931 旧的 D 标在 Lean 命题上。允许从外部用命题外延性改写时，D p 与 p 等价。|这不说明书中各式用了这条捷径，只说明由结论的类型本身读不出推演历史。另见 Replay.lean 逐行重演。
theorem extensionalShortcut (p : Prop) : Original133.D p ↔ p := by
  refine ⟨Original133.sound,?_⟩
  intro hp
  have e : (True → True) = p := propext ⟨fun _ => hp, fun _ x => x⟩
  exact e ▸ (Original133.n27 (a := True))

end Recheck.Frege

namespace Recheck.Frege
open PhilosophyLean.Frege.Book.Original133
open PhilosophyLean.Frege.Book.Begriffsschrift

def painted (x : Bool) : Prop := x = true
def wipe (_ y : Bool) : Prop := y = false
def dot (x y : Bool) : Prop := x = false ∧ y = false

-- @2165 若硬把外置的 d 当作另给的参数，75 印本条件可以成立，而遗传性失败。|原来的德文字母离开辖域本无此用法。这里用二元小模型检查把它另当参数的后果。
theorem outsideHollow :
    ∃ t : Bool, (∀ a, painted t → ∀ d, wipe d a → painted a) ∧ ¬H wipe painted := by
  refine ⟨false, ?_, ?_⟩
  · intro _ h
    exact False.elim (Bool.false_ne_true h)
  · intro h
    exact Bool.false_ne_true (h true rfl false rfl)

-- @2165 把两个全称全移到前面、又把两处 d 一起约束，所得判断和第 69 式规定的遗传性等价。|这是带有辖域改动的另一种修补。不能凭全称交换解释原图中游离的 d。
theorem closeBoth {X : Type} (r : X → X → Prop) (q : X → Prop) :
    (∀ a d, q d → r d a → q a) ↔ H r q :=
  ⟨fun h d p a => h a d p, fun h a d p => h d p a⟩

-- @2171 若把 74 的末项误抄为 F(x)，只取末一段概括，所得断定可真而第一层不满足 F。|这里单独检查 64 页正文所指的子式。前面完整判断另有遗传性条件。
theorem wrongArgument :
    (∀ y, wipe true y → painted true) ∧ ¬Y wipe true painted :=
  ⟨fun _ _ => rfl, fun h => Bool.false_ne_true (h false rfl)⟩

-- @2195 若 106 的换字实例上支用 v 下支用 y，y 跟随 z 无法保证 v 属于始于 z 的系列。|取只有从假回到假的一条边。印本 74 页旁注的换字和 107 所用的条件都要求这两处同为 v。
theorem mismatchedEndpoint :
    S dot false false ∧ ¬ W dot false true := by
  refine ⟨sound n91 ⟨rfl,rfl⟩,?_⟩
  intro h
  have neg : ¬ S dot false true := by
    intro step
    have hit := step (fun z => z = false) (fun _ _ _ e => e.2) (fun _ e => e.2)
    exact Bool.false_ne_true hit.symm
  exact Bool.false_ne_true (h neg).symm

def flip (a b : Bool) := b = !a

-- @1941 真与假互换的关系是单值的。真跟随假，假跟随自身，也跟随真。真与假有别，并满足如下条件，若彼此均不跟随对方，假就等于真。|末一条件 C 在这里由已经成立的跟随关系保证。由单值性推到严格的先后次序，仍需排除这类环。
theorem twoWays :
    U flip ∧ S flip false true ∧ S flip false false ∧ S flip true false ∧
    true ≠ false ∧ C flip true false := by
  have u : U flip := fun _ _ h _ e => e.trans h.symm
  have ab : S flip false true := sound n91 rfl
  have ba : S flip true false := sound n91 rfl
  have aa : S flip false false := sound n98 ab ba
  exact ⟨u,ab,aa,ba,Ne.symm Bool.false_ne_true,sound n133 u ab aa⟩

-- @2202 在两个布尔值上恒假的关系 r 是单值的。每个输入都没有输出，且任意 x、y 都不满足由 r 定义的严格后继关系 S。|同时给出没有一步可走就没有任何跟随者的证明。全称式 115 没有给出总性。
theorem noneOut :
    let r := fun (_ _ : Bool) => False
    U r ∧ (∀ x, ¬∃ y, r x y) ∧ ∀ x y, ¬ S r x y :=
  ⟨fun _ _ h => False.elim h, fun _ h => h.elim fun _ p => p,
   fun _ _ h => h (fun _ => False) (fun _ p => False.elim p) (fun _ p => p)⟩

end Recheck.Frege

namespace Recheck.Frege.Hankel
open PhilosophyLean.Frege.Book PhilosophyLean.Frege.Book.Other
universe u
variable {A : Type u}

/- 1867 年第 18–19 页。把两种「总是可能且单义」理解为两张全函数表。 -/
-- @1959 表一给自变量加一，表二取前驱。先作表一再作表二处处还原，颠倒次序就在零处失败。|这里单看汉克尔式 (1) 加上全域单值。若「单义」已指每道逆问题恰有一解，就得改用紧接的加强读法。
theorem twoTables :
    (∀ a _b : Nat, Nat.pred (Nat.succ a) = a) ∧
    ¬(∀ a _b : Nat, Nat.succ (Nat.pred a) = a) :=
  ⟨fun _ _ => rfl,fun h => Nat.noConfusion (h 0 0)⟩

-- @1959 已有第一式，第二式恰好等价于固定第二项时正运算对第一项单射。|补上的是逆问题的唯一性，不能只说选定的一张逆运算表给出一个答案。
theorem secondLaw (t l : A → A → A) (one : ∀ a b, t (l a b) b = a) :
    (∀ a b, l (t a b) b = a) ↔ (∀ a c b, t a b = t c b → a = c) := by
  constructor
  · intro two a c b e
    exact (two a b).symm.trans ((congrArg (fun x => l x b) e).trans (two c b))
  · exact fun inj a b => inj _ _ b (one _ _)

def neutral (t : A → A → A) (n : A) := ∀ a, t a n = a ∧ t n a = a

-- @1959 给定 a。若对任意 x、b 有 t(l(x,b),b)=x 和 l(t(x,b),b)=x，且 t 可结合，固定第一项时可由结果确定第二项，则 l(a,a) 是双侧单位元，对每个 b 都有 l(b,b)=l(a,a)，每个右单位也都等于 l(a,a)。|汉克尔 23 页另设一个单位。这里从更早给出的两式与「完全单义」读法补出存在和唯一，完全没有用交换律。
theorem modulus (a : A) (t l : A → A → A)
    (one : ∀ x b, t (l x b) b = x)
    (two : ∀ x b, l (t x b) b = x)
    (assoc : ∀ x y z, t (t x y) z = t x (t y z))
    (left : ∀ x y z, t x y = t x z → y = z) :
    neutral t (l a a) ∧ (∀ b, l b b = l a a) ∧
    ∀ n, (∀ x, t x n = x) → n = l a a := by
  have right := (secondLaw t l one).mp two
  have eq (x : A) : t x (l a a) = x :=
    right _ _ a (by rw [assoc,one])
  have eq' (x : A) : t (l a a) x = x :=
    left a _ _ (by rw [← assoc,eq])
  exact ⟨fun x => ⟨eq x,eq' x⟩, fun b => right _ _ b ((one b b).trans (eq' b).symm),
    fun n e => (eq' n).symm.trans (e (l a a))⟩

-- @1959 在空域令 t(x,b)=x。则 t(t(x,b),b)=x 普遍成立，t 可结合，同一第一参数下可消去它来确定第二参数，且没有双侧单位元。|上条至少取出一个 a 确有用处。
theorem empty :
    let t := fun (x _ : Empty) => x
    (∀ x b, t (t x b) b = x) ∧ (∀ x y z, t (t x y) z = t x (t y z)) ∧
    (∀ x y z, t x y = t x z → y = z) ∧ ¬∃ n, neutral t n :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, (fun x => nomatch x), fun ⟨x,_⟩ => nomatch x⟩

-- @1959 在布尔域取 t(x,b)=x。则 t(t(x,b),b)=x，t 可结合，每项都是右单位，但没有双侧单位元。|少了汉克尔 22–23 页对第二位置的要求，不能直接从第一位置移过去。
theorem lopsided :
    let t := fun (x _ : Bool) => x
    (∀ x b, t (t x b) b = x) ∧ (∀ x y z, t (t x y) z = t x (t y z)) ∧
    (∀ n x, t x n = x) ∧ ¬∃ n, neutral t n :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun ⟨_,p⟩ =>
    Bool.false_ne_true ((p false).2.symm.trans (p true).2)⟩

def swap56 (n : Int) := if n = 5 then 6 else if n = 6 then 5 else n
theorem twice (n : Int) : swap56 (swap56 n) = n := by
  by_cases a : n = 5
  · rw [a]; rfl
  by_cases b : n = 6
  · rw [b]; rfl
  simp [swap56,a,b]
def changed (x y : Int) := swap56 (swap56 x + swap56 y)
theorem law (x y : Int) : swap56 (changed x y) = swap56 x + swap56 y := twice _

-- @1959 通常的整数加法和改过的运算 changed 都可结合、可交换、能唯一逆求第一项，都以零为双侧单位元。按 changed 算，1 加 1 得 2，1 加 2 得 3，2 加 3 得 6，4 加 1 不等于 5。按通常加法 2 加 3 得 5。|第二张表由对调 5、6 搬运而来。若要求每项加一都给旧后继，这张表就不合格。
theorem sharedZero :
    additionTest Int.add ∧ additionTest changed ∧ neutral Int.add 0 ∧ neutral changed 0 ∧
    changed 1 1 = 2 ∧ changed 1 2 = 3 ∧ Int.add 2 3 = 5 ∧ changed 2 3 = 6 ∧
    changed 4 1 ≠ 5 := by
  refine ⟨?_,⟨?_,?_,?_⟩,?_,?_,rfl,rfl,rfl,rfl,by decide⟩
  · exact ⟨Int.add_assoc,Int.add_comm,fun b c => ⟨c-b,by change c-b+b=c; omega,
      fun y h => by change y+b=c at h; omega⟩⟩
  · intro a b c
    change swap56 (swap56 (changed a b) + swap56 c) = swap56 (swap56 a + swap56 (changed b c))
    rw [law,law,Int.add_assoc]
  · intro a b
    unfold changed
    rw [Int.add_comm]
  · intro b c
    refine ⟨swap56 (swap56 c - swap56 b),?_,?_⟩
    · simp [changed,twice]
    · intro y h
      have e := law y b
      rw [h] at e
      have a : swap56 c - swap56 b = swap56 y := by omega
      rw [a,twice]
  · exact fun x => ⟨Int.add_zero _,Int.zero_add _⟩
  · intro x
    simp [changed, show swap56 0 = 0 from rfl,twice]

end Recheck.Frege.Hankel

namespace Recheck.Frege.Kossak
open PhilosophyLean.Frege.Book
abbrev Grid := Int × Int
def plus (p q : Grid) : Grid := (p.1+q.1,p.2+q.2)
def reflect (p : Grid) : Grid := (p.1,-p.2)

-- @1960 整数对上的反射 reflect 连做两次回到原项，固定每个 (a,0)，保持加法与复数乘法。它把 (0,1) 和 (0,−1) 相互交换，这两项各自的平方都是负一。|对应科萨克 27 页改变转向的自由。这里用整坐标格检验，未把格点当成除法总能做的数域。
theorem swap :
    (∀ p, reflect (reflect p) = p) ∧ (∀ a, reflect (a,0) = (a,0)) ∧
    (∀ p q, reflect (plus p q) = plus (reflect p) (reflect q)) ∧
    (∀ p q, reflect (complexTimes p q) = complexTimes (reflect p) (reflect q)) ∧
    reflect (0,1) = (0,-1) ∧ reflect (0,-1) = (0,1) ∧
    rootMinusOne (0,1) ∧ rootMinusOne (0,-1) := by
  refine ⟨?_,fun _ => rfl,?_,?_,rfl,rfl,rfl,rfl⟩
  · rintro ⟨a,b⟩; simp [reflect]
  · intro p q
    apply Prod.ext <;> simp [plus,reflect] <;> omega
  · intro p q
    apply Prod.ext <;> simp [reflect,complexTimes,Int.neg_mul,Int.mul_neg] <;> omega

-- @1958 只要挑选条件随共轭保留，就不可能在根中挑出唯一的一个。|保留性在这里是明列的条件。若另加「在指定正半轴一边」，条件已经变了。
theorem noChoice (P : Grid → Prop) (inv : ∀ x, P x → P (reflect x)) :
    ¬∃ x, rootMinusOne x ∧ P x ∧ ∀ y, rootMinusOne y → P y → y = x := by
  rintro ⟨⟨a,b⟩,r,p,uniq⟩
  have hr : rootMinusOne (reflect (a,b)) := by
    unfold rootMinusOne
    rw [← swap.2.2.2.1,r]
    rfl
  have e : -b = b := congrArg Prod.snd (uniq _ hr (inv _ p))
  have z : b = 0 := by omega
  have sq : a*a - b*b = -1 := congrArg Prod.fst r
  rw [z,Int.mul_zero,Int.sub_zero] at sq
  have nn : 0 ≤ a*a := by
    by_cases h : 0 ≤ a
    · exact Int.mul_nonneg h h
    · rw [← Int.neg_mul_neg]
      exact Int.mul_nonneg (by omega) (by omega)
  omega

-- @1961 在整格中，若编码区分任意两个实整数，保留加法、乘法，它就区分任意两个点。|以下直接把两个不同虚部的等值假设化成两个不同实整数的等值。并不要求目标是环。
theorem compareCodes {B : Type} (f : Grid → B) (s m : B → B → B)
    (plusLaw : ∀ x y, f (plus x y) = s (f x) (f y))
    (mulLaw : ∀ x y, f (complexTimes x y) = m (f x) (f y))
    (real : ∀ a b, f (a,0) = f (b,0) → a = b) :
    ∀ p q, f p = f q → p = q := by
  rintro ⟨a,b⟩ ⟨c,d⟩ e
  have z : f (a-c,b-d) = f (0,0) := by
    have h : f (plus (a,b) (-c,-d)) = f (plus (c,d) (-c,-d)) := by
      rw [plusLaw,plusLaw,e]
    have r : plus (c,d) (-c,-d) = (0,0) := Prod.ext (by simp [plus];omega) (by simp [plus];omega)
    rw [r] at h
    simpa [plus,Int.sub_eq_add_neg] using h
  have norm : ∀ u v : Int, f (u,v) = f (0,0) → u = 0 ∧ v = 0 := by
    intro u v hc
    have h : f (complexTimes (u,v) (u,-v)) = f (complexTimes (0,0) (u,-v)) := by
      rw [mulLaw,mulLaw,hc]
    have hm : u * -v + v * u = 0 := by rw [Int.mul_neg,Int.mul_comm v u];omega
    have n : complexTimes (u,v) (u,-v) = (u*u+v*v,0) :=
      Prod.ext (by simp [complexTimes,Int.mul_neg];omega) hm
    rw [n, show complexTimes (0,0) (u,-v) = (0,0) by simp [complexTimes]] at h
    have he : u*u + v*v = 0 := real _ _ h
    have nn (x : Int) : 0 ≤ x*x := by
      by_cases hn : 0 ≤ x
      · exact Int.mul_nonneg hn hn
      · rw [← Int.neg_mul_neg]
        exact Int.mul_nonneg (by omega) (by omega)
    have a1 := nn u
    have a2 := nn v
    exact ⟨(Int.mul_eq_zero.mp (show u*u = 0 by omega)).elim id id,
      (Int.mul_eq_zero.mp (show v*v = 0 by omega)).elim id id⟩
  obtain ⟨e1,e2⟩ := norm _ _ z
  exact Prod.ext (by dsimp;omega) (by dsimp;omega)

end Recheck.Frege.Kossak

namespace Recheck.Frege.CrossTerms
open PhilosophyLean.Russell.Book.Expansion PhilosophyLean.Frege.Book.NewNumbers
variable {A B : Type} (D : ScalarRules A)

-- @1961 在所列标量运算规则下，若零是加法左单位，则两种有序对乘积对任意输入都相等，当且仅当标量乘法可交换。|前一方向不要求这个额外的加法条件。后一方向取纯虚数乘纯实数。
theorem orderTest (zero : ∀ a, D.add D.zero a = a) :
    (∀ p q, fregeProduct D p q = pairProduct D p q) ↔ ∀ a b, D.mul a b = D.mul b a := by
  constructor
  · intro agree a b
    have h := congrArg Prod.snd (agree (D.zero,a) (b,D.zero))
    simpa only [fregeProduct,pairProduct,D.mulZero,zero] using h
  · intro comm p q
    unfold fregeProduct pairProduct
    rw [comm p.2 q.1]

-- @1961 给定标量规则，另设右乘单位元不变，且连续两次用零减去所得数可复原。若编码 f 把有序对的乘积送到两码的运算结果，且同码的第一坐标相同，则同码当且仅当两坐标都相同，并且 p 与实数副本 a 同码当且仅当 p 的第一坐标是 a、第二坐标为零。|验证保留旧证的条件。证明只取右乘 i 后的第一项，不能由此声称两种乘法在任意这类标量上一样。
theorem russellOrder (right : ∀ x, D.mul x D.unit = x)
    (neg : ∀ x, D.sub D.zero (D.sub D.zero x) = x)
    (f : A × A → B) (m : B → B → B)
    (prod : ∀ x y, f (pairProduct D x y) = m (f x) (f y))
    (real : ∀ x y, f x = f y → x.1 = y.1) :
    (∀ x y, f x = f y ↔ x = y) ∧
    (∀ p a, f p = f (realCopy D a) ↔ p.1 = a ∧ p.2 = D.zero) := by
  have both (x y : A × A) (e : f x = f y) : x = y := by
    let i := imagCopy D D.unit
    have h := real (pairProduct D x i) (pairProduct D y i) (by rw [prod,prod,e])
    simp only [i,imagCopy,pairProduct,D.mulZero,right] at h
    exact Prod.ext (real _ _ e) ((neg _).symm.trans ((congrArg (D.sub D.zero) h).trans (neg _)))
  exact ⟨fun x y => ⟨both x y,congrArg f⟩,
    fun p a => ⟨fun e => ⟨congrArg Prod.fst (both _ _ e),congrArg Prod.snd (both _ _ e)⟩,
      fun e => congrArg f (Prod.ext e.1 e.2)⟩⟩

def skew : ScalarRules Int where
  zero := 0
  unit := 1
  add := Int.add
  sub := (· - ·)
  mul := fun x y => if y = 0 then 0 else x
  zeroSum := rfl
  subZero := Int.sub_zero
  mulZero := fun _ => rfl
  zeroMul := by intro y; simp
  unitSq := rfl

-- @1961 即便再有右单位、负负还原和乘法结合律，(0,2) 乘 (3,0) 在两式下也能分别算出 (0,2) 和 (0,3)。|乘法在第二项非零时只取第一项。模型用来检查未要求交换的抽象版本。两位作者实际使用的实数都不会这样算。
theorem orderMatters :
    (∀ x, skew.mul x skew.unit = x) ∧ (∀ x, skew.sub skew.zero (skew.sub skew.zero x) = x) ∧
    (∀ x y z, skew.mul (skew.mul x y) z = skew.mul x (skew.mul y z)) ∧
    fregeProduct skew (0,2) (3,0) = (0,2) ∧ pairProduct skew (0,2) (3,0) = (0,3) := by
  refine ⟨fun _ => rfl,?_,?_,rfl,rfl⟩
  · intro x; change (0:Int) - (0 - x) = x; omega
  · intro x y z; by_cases e : z = 0 <;> simp [skew,e]

end Recheck.Frege.CrossTerms

namespace Recheck.Frege.Cuts
open PhilosophyLean.Frege.Book.NewNumbers PhilosophyLean.Frege.Book.Signed
open PhilosophyLean.Russell.Book PhilosophyLean.Russell.Book.Expansion

def everything : Cut lt :=
  ⟨fun _ => True, fun _ _ _ _ => trivial, fun x _ =>
    (pointOpen x).2.elim fun y h => ⟨y,trivial,h⟩⟩

-- @1973 若去掉上界，全体正有理数也是开下段。给空段和全段各加一次全段，结果相同，两项自己却不同。|和中计入原来的两段。被消去的共同一项若没有界，正有理增量永远也走不出去。
theorem boundNeeded :
    sumCut emptyCut everything = sumCut everything everything ∧
    emptyCut ≠ everything ∧ ¬ (∃ p : Pos, ∀ a : Pos, everything.val (atRatio a) → lt (atRatio a) (atRatio p)) := by
  refine ⟨PhilosophyLean.Frege.Book.subEquality (funext fun _ => propext ⟨fun _ => .inl trivial,fun _ => .inr (.inl trivial)⟩),
     ?_,?_⟩
  · intro eq
    have h : everything.val unity := trivial
    rw [← eq] at h
    exact h
  · rintro ⟨p,h⟩
    exact pointSerial.diverse _ (h p trivial)

-- @1984 在由有界下段的差做成的标量上，两书的乘积给同一对坐标。|此处调用已证的乘法交换律。这样可以使用共用的求逆证明。
theorem agree (x y : Complex) : fregeProduct rules x y = pairProduct rules x y :=
  (CrossTerms.orderTest rules (fun a => (commS 0 a).trans (sumNull _))).mpr commP _ _

-- @2009 改用弗雷格的第二项次序，任一非零复数对给定的积仍有且仅有一个商。|换序的根据在上一行，未由抽象标量参数直接获得。
theorem directed (b c : Complex) (nz : b ≠ real 0) :
    ∃ q, fregeProduct rules b q = c ∧ ∀ p, fregeProduct rules b p = c → p = q := by
  simp only [agree]
  exact complexDivision b c nz

end Recheck.Frege.Cuts

namespace Recheck.Frege.TwoSums
open PhilosophyLean.Frege.Book.Signed PhilosophyLean.Russell.Book
open PhilosophyLean.Russell.Book.Expansion

def live (X : Cut lt) := ∃ a, X.val (atRatio a)
def pairs (X Y : Cut lt) : Cut lt := ⟨values plus X Y,(cutOperations X Y).1⟩

-- @2250 将成员逐对相加，和另收两原段的做法，所得下段相同恰在两段同为空或同为非空时。|量化到所有开下段。罗素第 73 页的逐对定义若直接带进含零的表示，恰少掉一个加数是空段时的情形。
theorem whenEqual (X Y : Cut lt) :
    pairs X Y = sumCut X Y ↔ (live X ↔ live Y) := by
  constructor
  · intro e
    constructor
    · rintro ⟨a,h⟩
      have t : (sumCut X Y).val (atRatio a) := .inl h
      rw [← e] at t
      obtain ⟨_,b,_,k,_⟩ := t
      exact ⟨b,k⟩
    · rintro ⟨b,h⟩
      have t : (sumCut X Y).val (atRatio b) := .inr (.inl h)
      rw [← e] at t
      obtain ⟨a,_,k,_,_⟩ := t
      exact ⟨a,k⟩
  · intro e
    apply Subtype.eq
    funext x
    obtain ⟨p,rfl⟩ := writePoint x
    apply propext
    refine ⟨fun h => .inr (.inr h),?_⟩
    rintro (h|h|h)
    · obtain ⟨q,k⟩ := e.mp ⟨p,h⟩
      exact (cutOperations X Y).1.1 _ _ (larger p q) ⟨p,q,h,k,rfl⟩
    · obtain ⟨q,k⟩ := e.mpr ⟨p,h⟩
      have l := larger p q
      rw [plusComm] at l
      exact (cutOperations X Y).1.1 _ _ l ⟨q,p,k,h,rfl⟩
    · exact h

-- @2260 与空段逐对相加永远得到空段，另收两原段则得到原来的左段。|同一个空段在前一条规则下吸收整个加法，在后一条规则下才作零元。这与比值列是否含有零这个点还要分开。
theorem zeroTest (X : Cut lt) :
    pairs X emptyCut = emptyCut ∧ sumCut X emptyCut = X := by
  constructor
  · exact Subtype.eq (funext fun _ => propext ⟨fun ⟨_,_,_,k,_⟩ => k,fun h => False.elim h⟩)
  · apply Subtype.eq
    funext x
    apply propext
    refine ⟨?_, Or.inl⟩
    rintro (h|h|⟨_,_,_,k,_⟩)
    · exact h
    · exact False.elim h
    · exact False.elim k
end Recheck.Frege.TwoSums

namespace Recheck.Frege.NoReciprocal
open PhilosophyLean.Frege.Book.Signed PhilosophyLean.Russell.Book
open PhilosophyLean.Russell.Book.Expansion

-- @2315 把倒数段的入段条件直接用于零，所有正比都通过，没有一个有上界的段与此条件相符。|单给下闭和无最大点两条，可能做出过大的段。非零输入为倒数提供一个上界。
theorem unboundedAtZero : (∀ p, inverseEntry 0 p) ∧
    ¬ ∃ Y, ∀ p, has Y p ↔ inverseEntry 0 p := by
  have all (p : Pos) : inverseEntry 0 p := by
    obtain ⟨x,hx⟩ := (pointOpen (atRatio (over onePos p))).1
    obtain ⟨q,rfl⟩ := writePoint x
    exact ⟨q,fun e => e,by rw [timesComm]; exact (reciprocalTest p q).mpr hx⟩
  refine ⟨all,?_⟩
  rintro ⟨Y,eq⟩
  obtain ⟨p,hp⟩ := Y.bound
  exact pointSerial.diverse _ (hp p ((eq p).mpr (all p)))

-- @2308 余段为空恰当 X 包含在 Y 内。因此若 Y 严格大于 X，从这个定义也读不出负差。|在非负段里求解 Y 加 Z 等于 X 要求包含方向倒转。负数用段对的平衡类另造。
theorem truncated (X Y : M) :
    residue X Y = 0 ↔ ∀ p, has X p → has Y p := by
  constructor
  · intro e p hp
    apply Classical.byContradiction
    intro n
    obtain ⟨q,k,t⟩ := room hp
    obtain ⟨d,j⟩ := gap t
    have g := residueMem.mpr (show remainder X Y d from ⟨p,n,move j k⟩)
    rw [e] at g
    exact g
  · intro h
    apply equal
    intro p
    refine ⟨?_,fun e => False.elim e⟩
    intro r
    obtain ⟨a,na,hp⟩ := residueMem.mp r
    exact (na (h _ (less (larger a p) hp))).elim

end Recheck.Frege.NoReciprocal
