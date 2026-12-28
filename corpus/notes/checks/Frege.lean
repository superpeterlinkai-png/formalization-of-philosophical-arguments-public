import PhilosophyLean.FregeRussellBooks

namespace Recheck.Frege
open PhilosophyLean.Frege PhilosophyLean.Frege.Book
universe u
variable {P : Type u} {S : Calculus P} {p : P}

-- @1788 一份证明的每个起点都真，推理和按定义转写都保持真，结论就真。|《算术基础》§3 的追溯从已成立的推理出发。这里将保真列作前提。转写时还须给出定义本身所需的根据。
theorem fromInitialTruths (holds : P → Prop)
    (definition : ∀ b w a, S.introduces b w a → holds b → holds w → holds a)
    (inference : ∀ b c a, S.combines b c a → holds b → holds c → holds a)
    (t : ProofTree S p) (h : restsOn holds t) : holds p := by
  induction t with
  | root _ => exact h _ rfl
  | define e _ _ ih jh =>
    exact definition _ _ _ e (ih fun x c => h x (Or.inl c)) (jh fun x c => h x (Or.inr c))
  | infer e _ _ ih jh =>
    exact inference _ _ _ e (ih fun x c => h x (Or.inl c)) (jh fun x c => h x (Or.inr c))

def hasFact {p : P} : ProofTree S p → Prop
  | .root (k := k) _ => k = Origin.fact
  | .define _ l r => hasFact l ∨ hasFact r
  | .infer _ l r => hasFact l ∨ hasFact r

-- @1789 沿一份证明的支路回查，至少有一条能查到个别事实，恰好就是所引的初始真理中至少有一项记作个别事实。|由末步回查时，用以说明一项定义可以成立的证明也有一条支路。
theorem factInTrace (t : ProofTree S p) :
    hasFact t ↔ ∃ q, cited t q ∧ S.initial q = some Origin.fact := by
  induction t with
  | @root p k e =>
    change k = Origin.fact ↔ ∃ q, q = p ∧ S.initial q = some Origin.fact
    simp only [exists_eq_left,e,Option.some.injEq]
  | define _ _ _ ih jh | infer _ _ _ ih jh =>
    simp only [hasFact, cited, ih, jh, or_and_right, exists_or]

-- @1789 按这里所记的分类，一个判断是后天真理，恰好在它有证明且每一份证明都能沿某条支路查到个别事实时。|§3 第 3–4 页所说「不能」不用个别事实，涉及这个判断可有的各个证明。不同证明所用的个别事实可以不同。
theorem factsOnEachRoute :
    Aposteriori S p ↔ Nonempty (ProofTree S p) ∧ ∀ t : ProofTree S p, hasFact t := by
  exact ⟨fun h => ⟨h.1,fun t => (factInTrace t).mpr (h.2 t)⟩,
    fun h => ⟨h.1,fun t => (factInTrace t).mp (h.2 t)⟩⟩

/- 格拉斯曼《算术教本》柏林 1861 年本 2–5 页第 7–17 条。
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

-- @1796 整数上的二元运算 f 逐项等于整数加法，当且仅当任意 a、b 都满足 f(a,b+1)=f(a,b)+1，且任意 a 都有 f(a,1)=a+1。|以标准整数列作模型，给出存在性与唯一性。第 3 页在「8–9. Erklärung」下列式 (8) b＝a＋e，规定加正单位就是取紧邻后项。第 15 条用前进一个单位给出一般加法的递推式。这里令 e 表示 1。存在和唯一是这里补的证明。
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

-- @1796 若整数运算满足 f(a,b+1)=f(a,b)+1，且 f(a,1)=a+1，则对任意整数 a 有 f(a,0)=a 和 f(a,−1)=a−1。对任意自然数 a、b，把正整数写成下标加一，就有 f(a+1,b+1)=(a+1+b)+1。|此处的 0 是整数零，正文正数段中的下标 0 对应正单位。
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

-- @1796 前进后退两步彼此抵消。若给第二个加项加正单位，同给和加正单位所得相同，那么给第二个加项加负单位，也同给和加负单位所得相同。|格拉斯曼 1861 年本第 5 页第 17 条。先照第 13 条在和后添前进一步和后退一步，再用第 15 条把前进的一步移入第二加项，最后用第 14 条。
theorem addingNegativeUnit {A : Type u} (next prev : A → A) (add : A → A → A)
    (back : ∀ x, prev (next x) = x) (forward : ∀ x, next (prev x) = x)
    (step : ∀ a b, add a (next b) = next (add a b)) (a b : A) :
    add a (prev b) = prev (add a b) := by
  calc
    add a (prev b) = prev (next (add a (prev b))) := (back _).symm
    _ = prev (add a (next (prev b))) := congrArg prev (step a (prev b)).symm
    _ = prev (add a b) := by rw [forward]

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

-- @1841 落在「直角三角形」概念下的每个三角形都是直角的。「直角、直线边、等边三角形」这整个概念所得为零，恰当每个直线边的等边三角形都没有直角。|§53 第 64 页先举直角为标志，随即把零述说于合起来的概念。此式展开所说的两件事。上一式另列了使后一句成立的几何根据。
theorem rightAngleAndZero {A B : Type u} (C : Counting A B)
    (triangle right straightSides equilateral : A → Prop) :
    (∀ x, triangle x ∧ right x → right x) ∧
    (C.count (fun x => triangle x ∧ right x ∧ straightSides x ∧ equilateral x) = C.zero ↔
      ∀ x, triangle x → straightSides x → equilateral x → ¬right x) := by
  refine ⟨fun _ h => h.2,?_⟩
  rw [C.zeroIff]
  exact ⟨fun h x t s e r => h x ⟨t,r,s,e⟩,fun h x k => h x k.1 k.2.2.1 k.2.2.2 k.2.1⟩

def markAt (i : Fin 4) : Fin 4 → Prop := fun j => j = i
def marks : (Fin 4 → Prop) → Prop := fun F => ∃ i, F = markAt i

-- @1846 把 Zahl 的四个字母位置各自成组，依次删去所指的四组，按第 55 节的整句规则能说四。|§54 第 66 页用词与字母说明所数的单位。这里按四个位置逐一给出只含该处的一组。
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

-- @1856 「Gold」的字母数是四，骰子有四点的一面上每一点都能和一个字母配对，每个字母也恰有一点相配。|§58 第 70 页把这两个例子接连举出。这里用 §72 所讲的对应把它们联起来，依次取 G、o、l、d，四个字形在这个词里各出现一次。
theorem goldAndFourPips :
    says 4 (Concepts.entries "Gold".toList) ∧
    ∃ letter : Fin 4 → Char, (∀ i j, letter i = letter j → i = j) ∧
      (∀ c, Concepts.entries "Gold".toList c ↔ ∃ i, letter i = c) := by
  let letter (i : Fin 4) := ['G','o','l','d'].get i
  have cases4 (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  refine ⟨fourLettersInGold.2.2,letter,?_,?_⟩
  · intro i j
    rcases cases4 i with rfl|rfl|rfl|rfl <;> rcases cases4 j with rfl|rfl|rfl|rfl <;> dsimp only [letter] <;> decide
  · intro c
    change Concepts.entries ['G','o','l','d'] c ↔ _
    constructor
    · rintro (rfl|rfl|rfl|rfl|e)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
      · exact e.elim
    · rintro ⟨i,rfl⟩
      rcases cases4 i with rfl|rfl|rfl|rfl <;>
        simp only [Concepts.entries,letter] <;> decide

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

-- @1931 以命题为参数的 D 若容许从外部用命题外延性改写，就有 D p 与 p 等价。|由结论的类型本身读不出推演历史。另见 Replay.lean 以构式逐行重演。
theorem extensionalShortcut (p : Prop) : Original133.D p ↔ p := by
  refine ⟨Original133.sound,?_⟩
  intro hp
  have e : (True → True) = p := propext ⟨fun _ => hp, fun _ x => x⟩
  exact e ▸ (Original133.n27 (a := True))

end Recheck.Frege

namespace Recheck.Frege
open PhilosophyLean.Frege.Book.Original133
open PhilosophyLean.Frege.Book.Begriffsschrift

-- @2165 一种性质 q 沿 r 遗传，恰当对每个已有 q 的 d，从 d 经一步 r 所到的每个 a 也有 q。|初印第 60 页第 75 式的两处凹口印作外 a、内 d，据第 69 式读为外 d、内 a。由遗传性到任给的 d 用第 70 式，反过来用校读的第 75 式。
theorem scopeOf75 {X : Type} (r : X → X → Prop) (q : X → Prop) :
    H r q ↔ ∀ d, q d → ∀ a, r d a → q a :=
  ⟨fun h d => sound (n70 (x := d)) h, sound n75⟩

-- @2165 若把两个全称移到句首，仍让两处 d 受同一全称约束，所得判断同第 69 式规定的遗传性等价。|将上式改写为全称在前的形式，所以在这里可以先取 a，再取 d。初印凹处的位置见上式。
theorem closeBoth {X : Type} (r : X → X → Prop) (q : X → Prop) :
    (∀ a d, q d → r d a → q a) ↔ H r q :=
  ⟨fun h d p a => h a d p, fun h a d p => h d p a⟩

-- @2171 第 74 式给定 x、q(x) 和遗传性后，直接接在 x 后的每一项都有 q。用这一结果补足第 80 式所需的条件，得到第 81 式，跟随 x 的每个 y 都有 q。|第 81 式初见于第 63 页下端。第 64 页首行的小图说明怎样概括第 74 式中的 y。图中终项印作 F(x)，对照第 60 页读作 F(y)，同 f(x,y) 中的 y 一起换成受约束的字母。
theorem generalizing74 {X : Type} (r : X → X → Prop) (q : X → Prop) (x : X) :
    (q x → H r q → Y r x q) ∧ (∀ y, q x → H r q → S r x y → q y) := by
  have first : q x → H r q → Y r x q := fun p h a => sound n74 p h
  exact ⟨first,fun _ => sound n80 first⟩

-- @2195 若 v 跟随 z，v 就属于始于 z 的系列。若 y 已属于这个系列，r 又把 y 一步引到 v，则 v 跟随 z，也属于这个系列。|第 74 页将第 106 式换字后，上下两支都须落在 v。第 107 式以第 102 式的判断为条件，y 仍作中间一项。
theorem endpointOf107 {X : Type} (r : X → X → Prop) (z y v : X) :
    (S r z v → W r z v) ∧ (W r z y → r y v → S r z v ∧ W r z v) :=
  ⟨sound n106,fun h e => ⟨sound n102 h e,sound n107 (sound n102) h e⟩⟩

-- @1941 在单值关系中，若 x 一步到 y 且两者不同，x 跟随自身恰好在 y 跟随 x 而且 x 也跟随 y 时成立。|初印第 62 页注把成环回转列入系列的可能情形。这里取有一条从 x 到另一项的边，以第 124 式将环上起点移至 y，再用第 98 式合接两段。
theorem cycleThroughNext {X : Type} (r : X → X → Prop) (x y : X)
    (u : U r) (edge : r x y) (diff : x ≠ y) :
    S r x x ↔ S r x y ∧ S r y x := by
  refine ⟨fun self => ⟨sound n91 edge,?_⟩,fun h => sound n98 h.1 h.2⟩
  have h : W r y x := sound n124 u edge self
  exact Classical.byContradiction fun n => diff (sound n100 h n)

-- @2202 任给关系 r，若从 x 出发连一步都走不出，便没有任何项跟随 x，反过来也成立。|第 115 式的单值性只比较给出的两项结果。这里直用第 76 式的定义和第 91 式。没有第一步时，「没有对象满足」的性质既遗传又及于全部直接后项。
theorem noFirstStep {X : Type} (r : X → X → Prop) (x : X) :
    (¬∃ y, r x y) ↔ ¬∃ y, S r x y := by
  constructor
  · rintro h ⟨_,s⟩
    exact s (fun _ => False) (fun _ p => p.elim) (fun z e => h ⟨z,e⟩)
  · rintro h ⟨y,e⟩
    exact h ⟨y,sound n91 e⟩

end Recheck.Frege

namespace Recheck.Frege.Hankel
open PhilosophyLean.Frege.Book PhilosophyLean.Frege.Book.Other
universe u
variable {A : Type u}

/- 汉克尔 1867 年 §4，18–23 页。t、l 分别记 Θ、λ。 -/
-- @1959 设 Θ(λ(x,b),b)=x。固定 b，由 λ(a,b)=λ(c,b) 可得 a=c。方程 λ(x,b)=a 的每个解都等于 Θ(a,b)，故这方程有解当且仅当 λ(Θ(a,b),b)=a。|汉克尔第 19 页按第 1 式解方程。把唯一可能的值代回方程成立，恰好说该方程有解。末项把这一条件同第 2 式的关系写明。
theorem solutionOfLambda (t l : A → A → A) (one : ∀ x b, t (l x b) b = x) :
    (∀ a c b, l a b = l c b → a = c) ∧ (∀ x a b, l x b = a → x = t a b) ∧
    (∀ a b, (∃ x, l x b = a) ↔ l (t a b) b = a) := by
  have solve (x a b : A) (e : l x b = a) : x = t a b :=
    (one x b).symm.trans (congrArg (fun y => t y b) e)
  refine ⟨fun a c b e => ?_,solve,fun a b => ⟨?_,fun h => ⟨t a b,h⟩⟩⟩
  · exact (solve _ _ _ e).trans (one c b)
  · rintro ⟨x, h⟩
    exact (congrArg (fun z => l z b) (solve _ _ _ h)).symm.trans h


-- @1959 已有第一式，第二式恰好等价于固定第二项时正运算对第一项单射。|补上的是逆问题的唯一性，不能只说选定的一张逆运算表给出一个答案。
theorem secondLaw (t l : A → A → A) (one : ∀ a b, t (l a b) b = a) :
    (∀ a b, l (t a b) b = a) ↔ (∀ a c b, t a b = t c b → a = c) := by
  constructor
  · intro two a c b e
    exact (two a b).symm.trans ((congrArg (fun x => l x b) e).trans (two c b))
  · exact fun inj a b => inj _ _ b (one _ _)

def neutral (t : A → A → A) (n : A) := ∀ a, t a n = a ∧ t n a = a

-- @1959 给定 a。若对任意 x、b 有 t(l(x,b),b)=x 和 l(t(x,b),b)=x，且 t 可结合，固定第一项时可由结果确定第二项，则 l(a,a) 是双侧单位元，对每个 b 都有 l(b,b)=l(a,a)，每个右单位也都等于 l(a,a)。|汉克尔 23 页另设一个单位。这里用前文的两式、结合律和「完全单义」补出存在和唯一。给定 a 保证域非空。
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

-- @1959 承认第 1–3 式，且 Θ 固定第一项时可消去它。若对每个 a 都有 Θ(a,n)=a，则每个 c 都满足 Θ(n,c)=c、λ(c,n)=c、λ(c,c)=n。|第 23 页第 7–10 式。这里由作者所设的右单位出发。第 29 页用加减重写时，n 就写成 0。
theorem consequencesOfModulus (t l : A → A → A) (n : A)
    (one : ∀ a b, t (l a b) b = a) (two : ∀ a b, l (t a b) b = a)
    (assoc : ∀ a b c, t a (t b c) = t (t a b) c)
    (cancel : ∀ a b c, t a b = t a c → b = c) (seven : ∀ a, t a n = a) (c : A) :
    t n c = c ∧ l c n = c ∧ l c c = n := by
  have eight : t n c = c := cancel c _ _ (by rw [assoc,seven])
  have nine : l c n = c := (seven (l c n)).symm.trans (one c n)
  have ten := two n c
  rw [eight] at ten
  exact ⟨eight,nine,ten⟩

-- @1959 乘零总得零，故若有一个数 u 不为零，便没有能给所有乘积解出第一因子的全域逆运算。积为 u 时无解，积为零时每个数都是解。|第 20 页从乘法的这个例外说明逆求的单义性何时失效。这里把存在和唯一分开验算。
theorem zeroMultiplier (times : A → A → A) (z u : A) (nz : u ≠ z)
    (absorb : ∀ a, times a z = z) :
    (¬∃ l : A → A → A, ∀ a b, times (l a b) b = a) ∧
    (¬∃ a, times a z = u) ∧ (∀ a, times a z = z) ∧
    (∃ a b, a ≠ b ∧ times a z = times b z) := by
  refine ⟨?_,?_,absorb,u,z,nz,(absorb u).trans (absorb z).symm⟩
  · rintro ⟨l,h⟩
    exact nz ((h u z).symm.trans (absorb _))
  · rintro ⟨a,h⟩
    exact nz (h.symm.trans (absorb a))

/-- §4 第 4 式，21–22 页。给两项再同配 c，按第 3、1 式求值，再用第 2 式。 -/
theorem addDifference (t l : A → A → A)
    (one : ∀ a b, t (l a b) b = a) (two : ∀ a b, l (t a b) b = a)
    (assoc : ∀ a b c, t a (t b c) = t (t a b) c) (a b c : A) :
    t a (l b c) = l (t a b) c := by
  let x := t a (l b c)
  have h : t x c = t a b := by dsimp only [x]; rw [← assoc,one]
  exact (two x c).symm.trans (congrArg (fun y => l y c) h)

/-- §4 第 5 式。两次逆求对应的正运算先配 c，再配 b。 -/
theorem successiveDifferences (t l : A → A → A)
    (one : ∀ a b, t (l a b) b = a) (two : ∀ a b, l (t a b) b = a)
    (assoc : ∀ a b c, t a (t b c) = t (t a b) c) (a b c : A) :
    l (l a b) c = l a (t c b) := by
  let x := l (l a b) c
  have h : t x (t c b) = a := by dsimp only [x]; rw [assoc,one,one]
  exact (two x (t c b)).symm.trans (congrArg (fun y => l y (t c b)) h)

-- @1959 承认两式互逆且 Θ 可结合，所得第 6 式用加减号写就是 a−(b−c)=(a+c)−b。|第 22 页先取右边的值，依次用第 1、2、4 式得出它与 b−c 合起来得 a。再用第 2 式。第 29 页沿用原编号，未调换任何因子的次序。
theorem subtractDifference (t l : A → A → A)
    (one : ∀ a b, t (l a b) b = a) (two : ∀ a b, l (t a b) b = a)
    (assoc : ∀ a b c, t a (t b c) = t (t a b) c) (a b c : A) :
    l a (l b c) = l (t a c) b := by
  let x := l (t a c) b
  have h : t x (l b c) = a := by rw [addDifference t l one two assoc]; dsimp only [x]; rw [one,two]
  exact (congrArg (fun y => l y (l b c)) h).symm.trans (two x (l b c))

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

-- @1961 在所列标量运算规则下，若零是加法左单位，则两种有序对乘积对任意输入都相等，当且仅当标量乘法可交换。|由两式相等推出交换律，取纯虚数乘纯实数，需用加法左单位。由交换律推出两式相等时只须调换两个因子。
theorem orderTest (zero : ∀ a, D.add D.zero a = a) :
    (∀ p q, fregeProduct D p q = pairProduct D p q) ↔ ∀ a b, D.mul a b = D.mul b a := by
  constructor
  · intro agree a b
    have h := congrArg Prod.snd (agree (D.zero,a) (b,D.zero))
    simpa only [fregeProduct,pairProduct,D.mulZero,zero] using h
  · intro comm p q
    unfold fregeProduct pairProduct
    rw [comm p.2 q.1]

-- @1961 给定标量规则，另设右乘单位元不变，且连续两次用零减去所得数可复原。若编码 f 把有序对的乘积送到两码的运算结果，且同码的第一坐标相同，则同码当且仅当两坐标都相同，并且 p 与实数副本 a 同码当且仅当 p 的第一坐标是 a、第二坐标为零。|改依罗素的次序，右乘 i 后的第一项仍为零减去原来的虚部。两种写法的差异只出现在第二项。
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

-- @1961 取两纯虚数相乘，按弗雷格和罗素各自的次序，结果都在实轴上，坐标为 (0−bd,0)。|《算术基础》§100 第 111 页与《数学哲学导论》第七章第 75 页。第二坐标中的两项各有一个零因子。这次代入只用零的运算律。
theorem twoImaginaryFactors (b d : A) :
    fregeProduct D (imagCopy D b) (imagCopy D d) = realCopy D (D.sub D.zero (D.mul b d)) ∧
    pairProduct D (imagCopy D b) (imagCopy D d) = realCopy D (D.sub D.zero (D.mul b d)) := by
  simp only [fregeProduct,pairProduct,imagCopy,realCopy,D.mulZero,D.zeroMul,D.zeroSum,and_self]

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
