import PhilosophyLean.FregeRussellBooks

/- 罗素《数学哲学导论》X 第 102–104 页。沿康托尔《论稿》第一篇
   §§9–11 的次序，先按最小可用号码匹配，再从两边的中介类扩到全序。
   空选集、首末项和删去端点的后果另行检验。-/
namespace Recheck.Cantor
open PhilosophyLean.Russell.Book PhilosophyLean.Russell.Book.Infinite
open PhilosophyLean.Russell.Book.Expansion PhilosophyLean.Russell.Book.Kinds
open PhilosophyLean.Frege.Book.ObjectModel PhilosophyLean.Russell.Book.Likeness

universe u v
variable {A : Type u} {B : Type v} {R : A → A → Prop} {S : B → B → Prop}
variable {a : Nat → A} {b : Nat → B} {n : Nat}

/- 先按大小比较，再用列举的号码解开可以任取之处。两个先后不可混用。
   为处理从中介类删去端点的情形，允许不同号码标记同一内部点。 -/
structure Samples (R : A → A → Prop) (a : Nat → A) : Prop where
  between : ∀ {x y}, R x y → ∃ k, R x (a k) ∧ R (a k) y
  inside : ∀ n, (∃ x, R x (a n)) ∧ (∃ y, R (a n) y)

-- @2595 在严格全序中，若有可列的中介类，就能找到一张按自然数列举且只列内点的表，每一对先后项之间都有表上某项。|康托尔第 511 页先删掉中介类可能含有的端点。这里改以同一内点补空格，允许重号，保持原来的列举位置。
theorem samples (r : Serial R) (m : CountedMedian R) : ∃ a, Samples R a := by
  letI := Classical.propDecidable
  obtain ⟨D,⟨e,i,o⟩,d⟩ := m
  have u : ∃ x y, R x y := by
    have ne : (e 0).val ≠ (e 1).val := fun h => Nat.zero_ne_one (i (Subtype.eq h))
    exact (r.connected _ _ ne).elim (fun h => ⟨_,_,h⟩) (fun h => ⟨_,_,h⟩)
  obtain ⟨x,y,h⟩ := u
  obtain ⟨q,_,l,t⟩ := d h
  let I := fun z => (∃ x, R x z) ∧ (∃ y, R z y)
  let a := fun k => if I (e k).val then (e k).val else q
  refine ⟨a,?_,?_⟩
  · intro v w g
    obtain ⟨z,dz,vz,zw⟩ := d g
    obtain ⟨k,kz⟩ := o ⟨z,dz⟩
    have eq : (e k).val = z := congrArg Subtype.val kz
    have ok : I z := ⟨⟨v,vz⟩,⟨w,zw⟩⟩
    exact ⟨k,by simp only [a,eq,if_pos ok];exact ⟨vz,zw⟩⟩
  · intro k
    change I (a k)
    by_cases p : I (e k).val
    · simpa only [a,if_pos p] using p
    · simp only [a,if_neg p]
      exact ⟨⟨_,l⟩,⟨_,t⟩⟩

-- @2595 在严格全序中，若 y 不先于 x，且 y 先于 z，则 x 先于 z。|在有限表里选最大下邻时容许同值项。
theorem left (r : Serial R) {x y z} (h : ¬R y x) (t : R y z) : R x z := by
  by_cases d : x=y
  · exact d.symm ▸ t
  · exact r.trans ((r.connected x y d).resolve_right h) t

-- @2595 在严格全序里，若 x 先于 y 且 z 不先于 y，则 x 先于 z。|反转上一步即可供上邻使用。
theorem right (r : Serial R) {x y z} (t : R x y) (h : ¬R z y) : R x z :=
  left (afterReversal r) h t

-- @2595 若 R 是严格全序，且表 a 的前 n 个位置有满足 P 的位置，则能选出其中一个满足 P 的位置 i，使前 n 个位置中由合格位置给出的值没有一个按 R 排在 a(i) 之后。|比较用表项的次序。取号小的规则留到找出空位以后才用。
theorem lastFinite (r : Serial R) (a : Nat → A) (P : Nat → Prop)
    (ex : ∃ i, i<n ∧ P i) :
    ∃ i, i<n ∧ P i ∧ ∀ j, j<n → P j → ¬R (a i) (a j) := by
  induction n with
  | zero =>
    obtain ⟨i,h,_⟩ := ex
    exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    by_cases e : ∃ i, i<n ∧ P i
    · obtain ⟨k,l,u,t⟩ := ih e
      by_cases h : P n ∧ R (a k) (a n)
      · refine ⟨n,Nat.lt_succ_self _,h.1,?_⟩
        intro j jn p
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ jn) with d|d
        · exact fun x => t j d p (r.trans h.2 x)
        · subst j; exact r.diverse _
      · refine ⟨k,Nat.lt_succ_of_lt l,u,?_⟩
        intro j jn p
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ jn) with d|d
        · exact t j d p
        · subst j; exact fun v => h ⟨p,v⟩
    · have eq (i) (l : i<n+1) (t : P i) : i=n :=
        Nat.le_antisymm (Nat.le_of_lt_succ l) (Nat.le_of_not_gt (fun h => e ⟨_,h,t⟩))
      obtain ⟨i,l,t⟩ := ex
      refine ⟨i,l,t,?_⟩
      intro j w p
      rw [eq i l t,eq j w p]
      exact r.diverse _

-- @2595 设右边是严格全序，表 b 的各项都有前项和后项，且每一对先后项之间都有表中项。序列 y 的前 n 项也都有前项和后项。给这些位置指定两组 L、U，若每个 L 项都先于每个 U 项，就能在表 b 中找到一项，后于所有 L 项且先于所有 U 项。|一批为空时利用另一批最外一点仍为内部点。两批都空可直接取表首。
theorem room (s : Serial S) (g : Samples S b) (y : Nat → B)
    (within : ∀ i, i<n → (∃ x, S x (y i)) ∧ ∃ z, S (y i) z)
    (L U : Nat → Prop) (gap : ∀ i j, i<n → j<n → L i → U j → S (y i) (y j)) :
    ∃ j, (∀ i, i<n → L i → S (y i) (b j)) ∧ (∀ i, i<n → U i → S (b j) (y i)) := by
  by_cases lo : ∃ i, i<n ∧ L i
  · obtain ⟨p,hp,lp,largest⟩ := lastFinite s y L lo
    have lower (j : Nat) (h : S (y p) (b j)) (i) (l : i<n) (u : L i) :=
      left s (largest i l u) h
    by_cases hi : ∃ i, i<n ∧ U i
    · obtain ⟨q,hq,uq,smallest⟩ := lastFinite (afterReversal s) y U hi
      obtain ⟨j,u,v⟩ := g.between (gap _ _ hp hq lp uq)
      exact ⟨j,lower j u,fun i l t => right s v (smallest i l t)⟩
    · obtain ⟨t,l⟩ := (within p hp).2
      obtain ⟨j,u,_⟩ := g.between l
      exact ⟨j,lower j u,fun i r h => (hi ⟨i,r,h⟩).elim⟩
  · have lower (j i) (h : i<n) (t : L i) : S (y i) (b j) := (lo ⟨i,h,t⟩).elim
    by_cases hi : ∃ i, i<n ∧ U i
    · obtain ⟨q,hq,_,smallest⟩ := lastFinite (afterReversal s) y U hi
      obtain ⟨t,l⟩ := (within q hq).1
      obtain ⟨j,_,v⟩ := g.between l
      exact ⟨j,lower j,fun i l t => right s v (smallest i l t)⟩
    · exact ⟨0,lower 0,fun i r h => (hi ⟨i,r,h⟩).elim⟩

def Agrees (R : A → A → Prop) (S : B → B → Prop) (a : Nat → A) (b : Nat → B) (n : Nat) :=
  ∀ i j, i<n → j<n → (R (a i) (a j) ↔ S (b i) (b j))

def Fits (R : A → A → Prop) (S : B → B → Prop) (a : Nat → A) (b : Nat → B)
    (n : Nat) (x : A) (y : B) :=
  ∀ i, i<n → (R (a i) x ↔ S (b i) y) ∧ (R x (a i) ↔ S y (b i))

-- @2595 设两边都是严格全序，右表由内点组成且在每一对先后项之间都有表中项。若前 n 对保持并反映先后关系，且已配的每个右项都出现在右表中，则任给左项 x，都有一个右表号码使它与 x 在这 n 对面前相合。|若新项同旧项相等，照用原像。否则在已配项之间插入。
theorem available (r : Serial R) (s : Serial S) (g : Samples S b)
    {u : Nat → A} {v : Nat → B} (a : Agrees R S u v n)
    (marked : ∀ i, i<n → ∃ j, b j = v i) (x : A) : ∃ j, Fits R S u v n x (b j) := by
  by_cases old : ∃ i, i<n ∧ u i=x
  · obtain ⟨k,h,rfl⟩ := old
    obtain ⟨j,e⟩ := marked k h
    refine ⟨j,?_⟩
    rw [e]
    exact fun i l => ⟨a i k l h,a k i h l⟩
  · have inner (i) (l : i<n) : (∃ t, S t (v i)) ∧ ∃ t, S (v i) t := by
      obtain ⟨k,e⟩ := marked i l
      exact e ▸ g.inside k
    obtain ⟨j,d,e⟩ := room s g v inner (fun i => R (u i) x) (fun i => R x (u i))
      (fun i k h l p q => (a i k h l).mp (r.trans p q))
    refine ⟨j,?_⟩
    intro i l
    rcases r.connected (u i) x (fun h => old ⟨i,l,h⟩) with p|p
    · exact ⟨⟨d i l,fun _ => p⟩,iff_of_false (r.asymmetric _ _ p) (s.asymmetric _ _ (d i l p))⟩
    · exact ⟨iff_of_false (r.asymmetric _ _ p) (s.asymmetric _ _ (e i l p)),e i l,fun _ => p⟩

/- h 只记所取号码，值由 b 给。第 n 步只允许看 h 在 n 以前的值。 -/
def Greedy (R : A → A → Prop) (S : B → B → Prop) (a : Nat → A) (b : Nat → B)
    (h : Nat → Nat) :=
  ∀ n, Fits R S a (b ∘ h) n (a n) (b (h n)) ∧
    ∀ j, Fits R S a (b ∘ h) n (a n) (b j) → h n ≤ j

variable {h : Nat → Nat}

-- @2595 遴选第 n 个号码时，只要前 n 个号码都相同，整张表的其余部分怎样填都不影响判断。|这是把逐步构造的局部条件用于最后一列的依据。
theorem samePast {h k : Nat → Nat} (u : ∀ i, i<n → h i=k i) (x : A) (y : B) :
    Fits R S a (b ∘ h) n x y ↔ Fits R S a (b ∘ k) n x y := by
  constructor <;> intro p i l <;> simpa only [Function.comp_apply,u i l] using p i l

-- @2595 给定两边的严格全序及左表。若右表中每一项都有前项和后项，且右侧任意两项一先一后就有表中某项介于其间，则存在逐步取右表最小合格号码的配法。|这里只需右表在每个间隔有项且每项都有左右余地。以号码的自然顺序选第一项，尚待检查右表是否配尽。
theorem makeGreedy (r : Serial R) (s : Serial S) (a : Nat → A) (g : Samples S b) :
    ∃ h, Greedy R S a b h := by
  let Table := fun n => {h : Nat → Nat // Agrees R S a (b ∘ h) n}
  have next (m : Nat) (t : Table m) :
      ∃ u : Table (m+1), (∀ i, i<m → u.val i = t.val i) ∧
      Fits R S a (b ∘ t.val) m (a m) (b (u.val m)) ∧
        ∀ j, Fits R S a (b ∘ t.val) m (a m) (b j) → u.val m ≤ j := by
    obtain ⟨k,d,l⟩ := leastWitness (available r s g t.property (fun i _ => ⟨_,rfl⟩) (a m))
    let f := fun i => if i=m then k else t.val i
    have before (i) (p : i<m) : f i=t.val i := if_neg (Nat.ne_of_lt p)
    have atM : f m=k := if_pos rfl
    have ag : Agrees R S a (b ∘ f) (m+1) := by
      intro i j p q
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ p) with x|rfl
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ q) with y|rfl
        · simpa only [Function.comp_apply,before _ x,before _ y] using t.property i j x y
        · simpa only [Function.comp_apply,before _ x,atM] using (d i x).1
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ q) with y|y
        · simpa only [Function.comp_apply,before _ y,atM] using (d j y).2
        · subst j;exact iff_of_false (r.diverse _) (s.diverse _)
    refine ⟨⟨f,ag⟩,before,?_,?_⟩
    · change Fits _ _ _ _ _ _ (b (f m))
      rw [atM];exact d
    · change ∀ j, _ → f m ≤ j
      rw [atM];exact l
  let first : Table 0 := ⟨fun _ => 0,fun i _ l => (Nat.not_lt_zero i l).elim⟩
  let T : ∀ n, Table n := fun n =>
    Nat.rec (motive:=Table) first (fun m t => Classical.choose (next m t)) n
  have keep (m i) (d : i<m) : (T (m+1)).val i=(T m).val i :=
    (Classical.choose_spec (next m (T m))).1 i d
  let h := fun i => (T (i+1)).val i
  have stable (m i) (d : i<m) : h i=(T m).val i := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases z : i=m
      · subst i; rfl
      · have l : i<m := by omega
        exact (ih l).trans (keep m i l).symm
  refine ⟨h,?_⟩
  intro m
  have step := (Classical.choose_spec (next m (T m))).2
  exact ⟨(samePast (stable m) _ _).mpr step.1,fun j f =>
    step.2 _ ((samePast (stable m) _ _).mp f)⟩

-- @2595 设两边都是严格全序，h 按最小合格号码逐步配对。则左表第 i 项先于第 j 项，当且仅当右表第 h(i) 项先于第 h(j) 项。|两号码不同时，查看较晚填写的那一行。
theorem agrees (r : Serial R) (s : Serial S) (p : Greedy R S a b h)
    (i j : Nat) : R (a i) (a j) ↔ S (b (h i)) (b (h j)) := by
  rcases Nat.lt_trichotomy i j with l|rfl|l
  · exact ((p j).1 i l).1
  · exact iff_of_false (r.diverse _) (s.diverse _)
  · exact ((p i).1 j l).2

-- @2595 设 R、S 各为严格全序，同一阶段 x 合于 y，t 合于 z。若在左边 t 不先于 x，且在右边 y 不先于 z，则 x 也合于 z。|只比较同一批旧项。某一旧项若能把两项隔开，这种倒置便不会出现。
theorem slide (r : Serial R) (s : Serial S) {x t : A} {y z : B}
    (p : Fits R S a b n x y) (q : Fits R S a b n t z)
    (l : ¬ R t x) (k : ¬ S y z) : Fits R S a b n x z := by
  intro i d
  obtain ⟨a₁,a₂⟩ := p i d
  obtain ⟨b₁,b₂⟩ := q i d
  exact ⟨⟨fun h => b₁.mp (right r h l),fun h => a₁.mpr (right s h k)⟩,
    fun h => left s k (a₂.mp h),fun h => left r l (b₂.mpr h)⟩

-- @2595 设两边都是严格全序。若在同一配对阶段 x 合于 y、t 合于 z，且 x 不合于 z，那么 x 先于 t 当且仅当 y 先于 z，t 先于 x 当且仅当 z 先于 y。|两个方向分别检验，包含同值的边界情形。这里的「早出」专指编号。
theorem separated (r : Serial R) (s : Serial S) {x t : A} {y z : B}
    (p : Fits R S a b n x y) (q : Fits R S a b n t z)
    (bad : ¬Fits R S a b n x z) :
    (R x t ↔ S y z) ∧ (R t x ↔ S z y) := by
  have u : ¬R t x → ¬S y z → False := fun l k => bad (slide r s p q l k)
  have v : ¬R x t → ¬S z y → False :=
    fun l k => bad (fun i d => (slide (afterReversal r) (afterReversal s)
      (a:=a) (b:=b) (n:=n) (fun i d => (p i d).symm) (fun i d => (q i d).symm) l k i d).symm)
  exact ⟨⟨fun e => Classical.byContradiction (u (r.asymmetric _ _ e)),
    fun e => Classical.byContradiction fun k => v k (s.asymmetric _ _ e)⟩,
    fun e => Classical.byContradiction (v (r.asymmetric _ _ e)),
    fun e => Classical.byContradiction fun k => u k (s.asymmetric _ _ e)⟩

-- @2595 设两边都是严格全序，左表各项都有前项和后项且表中有项介于每一对先后项之间。若按最小合格号码逐步配对，且右表第 j 号以前每一项的值都已在前 n 步配到，则某一步会配到右表第 j 号的值。|按康托尔第 506 页，在左表中取与这时空位相合的最小号码，检查直到轮到它，旧位置都不会挡路。
theorem getsTurn (r : Serial R) (s : Serial S) (f : Samples R a)
    (p : Greedy R S a b h) (n j : Nat)
    (done : ∀ k, k<j → ∃ i, i<n ∧ b (h i)=b k) :
    ∃ i, b (h i)=b j := by
  have c := agrees r s p
  have earlier : Agrees S R (b ∘ h) a n := fun u v _ _ => (c u v).symm
  obtain ⟨i,t,m⟩ := leastWitness (available s r f earlier (fun _ _ => ⟨_,rfl⟩) (b j))
  have fits : Fits R S a (b ∘ h) n (a i) (b j) :=
    fun v l => ⟨(t v l).1.symm,(t v l).2.symm⟩
  have same (u) (l : u<n) (e : b (h i)=b (h u)) : b (h i)=b j := by
    apply Classical.byContradiction
    intro ne
    rcases s.connected _ _ ne with v|v
    · have w : S (b (h u)) (b j) := e ▸ v
      have z := (c u i).mp ((fits u l).1.mpr w)
      exact s.diverse _ (e ▸ z : S (b (h u)) (b (h u)))
    · have w : S (b j) (b (h u)) := e ▸ v
      have z := (c i u).mp ((fits u l).2.mpr w)
      exact s.diverse _ (e ▸ z : S (b (h u)) (b (h u)))
  refine ⟨i,?_⟩
  have atI : Fits R S a (b ∘ h) i (a i) (b j) := by
    intro v l
    have hit : Fits R S a (b ∘ h) n (a v) (b (h v)) := fun t _ => ⟨c t v,c v t⟩
    apply separated r s hit fits
    intro other
    exact Nat.not_le_of_gt l (m v (fun t d => ⟨(other t d).1.symm,(other t d).2.symm⟩))
  rcases Nat.lt_or_eq_of_le ((p i).2 j atI) with lt|e
  · obtain ⟨k,d,z⟩ := done _ lt
    exact same k d z.symm
  · exact congrArg b e

-- @2595 设两边都是严格全序，左表所列均为内点，每一对先后项之间都有左表所列的一项。若按右表最小合格号码逐次配入，则右表每个位置上的值都在配成的列中出现。|此处列满是按值说。若列举无重号，即得到康托尔的号码置换。
theorem covers (r : Serial R) (s : Serial S) (f : Samples R a)
    (p : Greedy R S a b h) (j : Nat) : ∃ i, b (h i)=b j := by
  have all (m : Nat) : ∃ n : Nat, ∀ k, k<m → ∃ i, i<n ∧ b (h i)=b k := by
    induction m with
    | zero => exact ⟨0,fun k l => (Nat.not_lt_zero k l).elim⟩
    | succ m ih =>
      obtain ⟨n,d⟩ := ih
      obtain ⟨i,e⟩ := getsTurn r s f p n m d
      refine ⟨n+i+1,?_⟩
      intro k t
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ t) with l|l
      · obtain ⟨v,hv,u⟩ := d k l
        exact ⟨v,by omega,u⟩
      · exact ⟨i,by omega,l.symm ▸ e⟩
  obtain ⟨n,d⟩ := all j
  exact getsTurn r s f p n j d

-- @2595 设两边都是严格全序，左表只列内点，每一对先后项之间都有左表所列的一项。若两表各自无重复且 h 逐次取右表最小合格号码，则 h 是自然数到自然数的双射。|保序使左表不同值不会用到相同的号。满射另用第 506 页的归纳。
theorem permutation (r : Serial R) (s : Serial S) (f : Samples R a)
    (p : Greedy R S a b h) (i : Inj a) (j : Inj b) : Inj h ∧ Onto h := by
  constructor
  · intro m n e
    apply i
    apply Classical.byContradiction
    intro d
    rcases r.connected _ _ d with l|l
    · have v := (agrees r s p m n).mp l
      rw [e] at v
      exact s.diverse _ v
    · have v := (agrees r s p n m).mp l
      rw [e] at v
      exact s.diverse _ v
  · intro n
    obtain ⟨k,w⟩ := covers r s f p n
    exact ⟨k,j w⟩

-- @2595 对于固定的两边次序和两张列举表，若 h 和 k 都逐步按规则取最小可用号码，那么 h 与 k 是同一个函数。|这规定了选取的方式。改动列举后所得同序配法可以随之改变。
theorem deterministic {k : Nat → Nat} (p : Greedy R S a b h) (q : Greedy R S a b k) : h=k := by
  funext n
  induction n using Nat.strongInductionOn with
  | ind n old =>
    have eq := @samePast A B R S a b n h k old
    exact Nat.le_antisymm ((p n).2 _ ((eq _ _).mpr (q n).1)) ((q n).2 _ ((eq _ _).mp (p n).1))

/- 把右列按已配号码重写，往后两边的同号就表示已配对。
   位置相同由所有较低的表项共同判定，表中的点和两端都使用同一公式。-/
def Position (R : A → A → Prop) (S : B → B → Prop) (a : Nat → A) (b : Nat → B)
    (x : A) (y : B) := ∀ n, R (a n) x ↔ S (b n) y

-- @2595 设两边是严格全序，两表各只列内点，且每侧每一对先后项之间都有该侧表中项。若 h 逐步取合格的最小号码，则按 h 改写后的右表仍只列内点，且右侧每一对先后项之间都有改写后的表中项。|用到配尽，单有保序不能保证这一步。
theorem reindex (r : Serial R) (s : Serial S) (f : Samples R a) (g : Samples S b)
    (p : Greedy R S a b h) : Samples S (b ∘ h) := by
  refine ⟨?_,fun k => g.inside _⟩
  intro x y l
  obtain ⟨j,t,u⟩ := g.between l
  obtain ⟨i,d⟩ := covers r s f p j
  exact ⟨i,by simp only [Function.comp_apply,d];exact ⟨t,u⟩⟩

-- @2595 在严格全序中，设表 a 的各项都是内点且任意两先后项之间都有表中项。则 x 先于 y 当且仅当表上有一项先于 y 却不先于 x。|表中不必直接列出这两个点，首末两项也不例外。
theorem test (r : Serial R) (f : Samples R a) (x y : A) :
    R x y ↔ ∃ i, R (a i) y ∧ ¬ R (a i) x := by
  constructor
  · intro h
    obtain ⟨k,l,t⟩ := f.between h
    exact ⟨k,t,r.asymmetric _ _ l⟩
  · rintro ⟨i,p,q⟩
    exact left r q p

-- @2595 设两边都是严格全序，两表各只列内点，且在每一对先后项之间都有表中项。若 x 与 y、z 与 w 各自有相同的前方表项编号，则 x 先于 z 当且仅当 y 先于 w。|这里先假定对应点有着落，下条才用完备性使它落在给定的序列内。
theorem compare (r : Serial R) (s : Serial S) (f : Samples R a) (g : Samples S b)
    {x z y w} (p : Position R S a b x y) (q : Position R S a b z w) : R x z ↔ S y w := by
  rw [test r f,test s g]
  exact ⟨fun ⟨i,l,d⟩ => ⟨i,(q i).mp l,fun h => d ((p i).mpr h)⟩,
    fun ⟨i,l,d⟩ => ⟨i,(q i).mpr l,fun h => d ((p i).mp h)⟩⟩

-- @2595 若左边成严格全序，左表所列均为内点且任意两先后项之间都有表中项，右侧每个子类都有边界，两表各编号间的先后双向相符，则任给左项 x 都存在右项 y，使左表先于 x 的编号恰是右表先于 y 的编号。|左边表项可以空，也可全取。用稠密性保证对严格以前的判定不会把其中最后一项误删。
theorem extendOne (r : Serial R) (f : Samples R a) (k : Complete S)
    (c : ∀ i j, R (a i) (a j) ↔ S (b i) (b j)) (x : A) :
    ∃ y, Position R S a b x y := by
  obtain ⟨y,u⟩ := k (fun z => ∃ i, z=b i ∧ R (a i) x)
  refine ⟨y,?_⟩
  intro i
  rw [u]
  constructor
  · intro l
    obtain ⟨j,v,w⟩ := f.between l
    exact ⟨_,⟨j,rfl,w⟩,(c _ _).mp v⟩
  · rintro ⟨_,⟨j,rfl,h⟩,t⟩
    exact r.trans ((c _ _).mpr t) h

-- @2595 设右侧为严格全序，右表 b 每项有前项和后项，且每一对先后项之间都有表中项。若左表中先于 x 的那些编号，既恰是右表中先于 y 的编号，又恰是右表中先于 z 的编号，则 y 等于 z。|两个右点若不同，夹在它们之间的表项会暴露分歧。
theorem only {x : A} {y z : B} (s : Serial S) (g : Samples S b)
    (p : Position R S a b x y) (q : Position R S a b x z) : y=z := by
  apply Classical.byContradiction
  intro d
  rcases s.connected y z d with l|l
  · obtain ⟨k,h,u⟩ := (test s g _ _).mp l
    exact u ((p k).mp ((q k).mpr h))
  · obtain ⟨k,h,u⟩ := (test s g _ _).mp l
    exact u ((q k).mp ((p k).mpr h))

-- @2595 设两个严格全序中每个子类都有边界，两表各只列内点且在各自任意两先后项间都有表中项。若任意两个编号在两表的先后双向相符，则有一个保持并反映次序的双射把左表每项送到右表同号项，任意两个这样的映射相等。|先分别证明任一点的像和原像存在，再由位置唯一性得单值与满射。唯一性相对于指定的两张表。
theorem extend (r : Serial R) (s : Serial S) (f : Samples R a) (g : Samples S b)
    (v : Complete R) (w : Complete S) (c : ∀ i j, R (a i) (a j) ↔ S (b i) (b j)) :
    ∃ k : Correlator R S, (∀ n, k.map (a n)=b n) ∧
      ∀ d : Correlator R S, (∀ n, d.map (a n)=b n) → d.map=k.map := by
  let m := fun x => Classical.choose (extendOne r f w c x)
  have pos (x) : Position R S a b x (m x) := Classical.choose_spec (extendOne r f w c x)
  have inj {x y} (e : m x=m y) : x=y := by
    have p : Position S R b a (m x) x := fun i => (pos x i).symm
    have q : Position S R b a (m y) y := fun i => (pos y i).symm
    exact only r f (e ▸ p : Position S R b a (m y) x) q
  have sur (y) : ∃ x, m x=y := by
    obtain ⟨x,hx⟩ := extendOne s g v (a:=b) (b:=a) (fun i j => (c i j).symm) y
    exact ⟨x,only s g (pos x) (fun k => (hx k).symm)⟩
  refine ⟨⟨m,inj,sur,fun x y => compare r s f g (pos x) (pos y)⟩,?_,?_⟩
  · exact fun n => only s g (pos (a n)) (fun i => c i n)
  · intro d u
    funext x
    refine only s g ?_ (pos x)
    intro i
    rw [← u i]
    exact d.respects _ _

-- @2595 任意两个按第 104 页定义连续的严格全序都有保持且反映先后的双射。|补足「所有这类序列相似」。用到可列中介类和每一子类都有边界，包含空类、全类。指明顺序关系，没有要求两个载集来自同一类型层级。
theorem allSimilar (r : Serial R) (s : Serial S) (p : Cantorian R) (q : Cantorian S) :
    Nonempty (Correlator R S) := by
  obtain ⟨a,f⟩ := samples r p.2
  obtain ⟨b,g⟩ := samples s q.2
  obtain ⟨h,k⟩ := makeGreedy r s a g
  have z := agrees r s k
  obtain ⟨u,_⟩ := extend r s f (reindex r s f g k) p.1 q.1 z
  exact ⟨u⟩

-- @2591 具有第 104 页两条件的任一严格全序都与本项目的全部有理下段同序。|这里包括空段和全段。去掉它们后另说。
theorem asCuts (r : Serial R) (p : Cantorian R) :
    Nonempty (Correlator R before) := allSimilar r realSerial p allCutsCantorian

-- @2591 完备性和可列中介类随同序配对一起传过去。|将每个待取界的子类拉回原域。中介类则沿配对直接送过去。
theorem transfer (k : Correlator R S) (p : Cantorian R) : Cantorian S := by
  constructor
  · intro F
    obtain ⟨u,w⟩ := p.1 (fun x => F (k.map x))
    refine ⟨k.map u,?_⟩
    intro y
    obtain ⟨x,rfl⟩ := k.onto y
    rw [← k.respects,w]
    constructor
    · exact fun ⟨a,h,l⟩ => ⟨_,h,(k.respects _ _).mp l⟩
    · rintro ⟨b,h,v⟩
      obtain ⟨a,rfl⟩ := k.onto b
      exact ⟨_,h,(k.respects _ _).mpr v⟩
  · obtain ⟨D,⟨a,i,o⟩,m⟩ := p.2
    let b := fun n => k.map (a n).val
    have inj : Inj b := fun _ _ e => i (Subtype.eq (k.inj e))
    refine ⟨fun y => ∃ n, b n=y,countedPart inj,?_⟩
    intro x y l
    obtain ⟨u,rfl⟩ := k.onto x
    obtain ⟨v,rfl⟩ := k.onto y
    obtain ⟨w,h,d,t⟩ := m ((k.respects _ _).mpr l)
    obtain ⟨n,e⟩ := o ⟨w,h⟩
    exact ⟨k.map w,⟨n,congrArg k.map (congrArg Subtype.val e)⟩,
      (k.respects _ _).mp d,(k.respects _ _).mp t⟩

-- @2595 罗素此处的连续性连同成序，恰好从全部有理下段中刻画出一个序型。|卷三 *275·32 的一项重构。代表序使用正比，含首末两端。
theorem exactly : Serial R ∧ Cantorian R ↔ Nonempty (Correlator R before) :=
  ⟨fun h => asCuts h.1 h.2,fun ⟨k⟩ =>
    ⟨k.reverse.transfer realSerial,transfer k.reverse allCutsCantorian⟩⟩

-- @2591 若严格全序中每个子类都有边界，则存在没有前项的首项，也存在没有后项的末项。|空类要求首项，全类要求末项。普通无界实直线不满足这个条件。
theorem ends (r : Serial R) (p : Complete R) :
    (∃ x, ∀ y, ¬ R y x) ∧ (∃ x, ∀ y, ¬ R x y) := by
  obtain ⟨x,u⟩ := p (fun _ => False)
  obtain ⟨y,v⟩ := p (fun _ => True)
  exact ⟨⟨x,fun z h => by obtain ⟨_,w,_⟩ := (u z).mp h;exact w⟩,
    ⟨y,fun z h => r.diverse y ((v _).mpr ⟨z,True.intro,h⟩)⟩⟩

-- @2586 在严格全序里，对全体子类要求有界点，恰是对非空有界子类作要求再加上两端。|给定良序总能为有上界的子类取界。全称读法还要检查两个端点。
theorem endpointTest (r : Serial R) :
    Complete R ↔ Oscillation.BoundedComplete R ∧
      (∃ x, ∀ y, ¬ R y x) ∧ (∃ x, ∀ y, ¬ R x y) := by
  constructor
  · exact fun p => ⟨fun F _ _ => p F,ends r p⟩
  · rintro ⟨b,⟨l,u⟩,⟨v,h⟩⟩ F
    by_cases p : ∃ x, F x
    · exact b F p ⟨v,fun x _ => (Oscillation.weakOr r x v).resolve_right (h x)⟩
    · exact ⟨l,fun y => ⟨fun d => (u y d).elim,fun ⟨z,f,_⟩ => (p ⟨z,f⟩).elim⟩⟩

-- @2586 设 R 是良序。所有子类都有边界，当且仅当有一项在 R 中没有后项。|有末项已经保证非空。原书第 101 页宽说的良序需保留这一条件或改为只问有界子类。
theorem top (w : WellOrdered R) : Complete R ↔ ∃ x, ∀ y, ¬ R x y :=
  ⟨fun c => (ends w.1 c).2,fun ⟨x,h⟩ _ => wellBoundedClass w ⟨x,fun y _ => h y⟩⟩

open PhilosophyLean.Frege.Book

-- @2583 若 R 是严格全序且每项都属于它的关系场，则 x 满足空类的上极限判准，当且仅当 x 没有前项。|对偶地末项是空类的下极限。这里保留第 98 页的场条件。
theorem empty (r : Serial R) (full : ∀ x, inField R x) (x : A) :
    upper R (fun _ => False) x ↔ ∀ y, ¬R y x := by
  rw [upperBoundary r full]
  exact ⟨fun h y u => by obtain ⟨_,k,_⟩ := (h.1 y).mp u;exact k,
    fun h => ⟨fun y => ⟨fun l => (h y l).elim,fun ⟨_,t,_⟩ => t.elim⟩,id⟩⟩

-- @2583 两项良序的首项是全体的上极限点，末项是全体的下极限点。|见证子类两次均为空。若排除空类，须两端同时改。
theorem edges :
    let R := finOrder 2
    WellOrdered R ∧ derived R (fun _ => True) 0 ∧ derived (rev R) (fun _ => True) 1 := by
  have all (x : Fin 2) : inField (finOrder 2) x := by
    by_cases d : x=0
    · subst x
      exact Or.inl ⟨1,by unfold finOrder;decide⟩
    · exact Or.inr ⟨0,by unfold finOrder; omega⟩
  have r := (finWell 2).1
  exact ⟨finWell _,⟨fun _ => False,fun _ _ => True.intro,
    (empty r all 0).mpr (fun y => Nat.not_lt_zero _)⟩,
    ⟨fun _ => False,fun _ _ => True.intro,
      (empty (afterReversal r) (fun x => (all x).symm) 1).mpr
        (fun y => by unfold rev finOrder;omega)⟩⟩

def Actual (R : A → A → Prop) (D : A → Prop) (z : A) :=
  ∃ F, (∃ a, F a) ∧ Included F D ∧ upper R F z

-- @2583 设 R 是严格全序，每项都在它的关系场内。给定子类 D 和点 x，有非空见证的上极限点判准成立，当且仅当 x 通过 D 的原上极限点判准且确有前项。|区分无前项与有前项却没有紧邻前项。换为逆序可判断下极限点。
theorem witness (r : Serial R) (full : ∀ x, inField R x) (D : A → Prop) (x : A) :
    Actual R D x ↔ derived R D x ∧ (∃ y, R y x) := by
  constructor
  · rintro ⟨F,⟨y,hy⟩,s,k⟩
    exact ⟨⟨F,s,k⟩,y,k.2.1.2 y hy (full _)⟩
  · rintro ⟨⟨F,s,k⟩,⟨y,l⟩⟩
    obtain ⟨z,d,_⟩ := ((sequentLimit r full _).mp k).2.2 _ (full y) l
    exact ⟨F,⟨_,d⟩,s,k⟩

-- @2583 若 R 是良序且每项都属于它的关系场，则在全域中没有一点是由非空子类见证的下极限点。|第 100 页文句若照这个约定读，那一页用数列首项作上极限点的地方也须修改。
theorem noLower (w : WellOrdered R) (full : ∀ x, inField R x) (x : A) :
    ¬ Actual (rev R) (fun _ => True) x := by
  intro h
  obtain ⟨d,⟨y,l⟩⟩ := (witness (afterReversal w.1) (fun x => (full x).symm) _ _).mp h
  exact (noLowerExceptEnd w full x).mp d y l

def Limit (R : A → A → Prop) (a : Nat → A) (x : A) :=
  (∀ n, R (a n) x) ∧ ∀ y, R y x → ∃ k, ∀ n, k≤n → R y (a n)

-- @2589 设 R 是严格全序，每项都在它的关系场内，a 是一条严格上升列。任给 x，该列依康托尔的判准以 x 为极限，当且仅当它的值域依罗素的判准以 x 为上极限。|以任意早于 x 的 y 为准，须给一个号码，从该号起的每一项都越过 y。下行列照逆序读。
theorem agreesWithLimit (r : Serial R) (full : ∀ x, inField R x)
    (p : Ascends R a) (x : A) : Limit R a x ↔ upper R (values a) x := by
  rw [upperBoundary r full]
  constructor
  · rintro ⟨d,t⟩
    constructor
    · refine fun y => ⟨fun l => ?_,?_⟩
      · obtain ⟨k,w⟩ := t y l
        exact ⟨_,⟨k,rfl⟩,w _ (Nat.le_refl k)⟩
      · rintro ⟨_,⟨k,rfl⟩,h⟩
        exact r.trans h (d k)
    · rintro ⟨n,e⟩
      exact r.diverse x (e ▸ d n)
  · rintro ⟨b,_⟩
    constructor
    · exact fun k => (b _).mpr ⟨_,⟨k+1,rfl⟩,p k⟩
    · intro y l
      obtain ⟨_,⟨k,rfl⟩,v⟩ := (b _).mp l
      exact ⟨k+1,fun n d => r.trans v (ascendsAll r p d)⟩

-- @2595 可以在一列和前后拼接的两列上各取一张无重复的表，使各自任意两先后项之间都有表中项。给左表逐项配上右表号码，虽每一步都与先前各对的两个方向的比较相合，仍可能把右边的后一整列漏掉。|以正比为左表，把右表取作前后两份正比，始终只填第一份。两张表仍无端点且在开间隔内都有项。
theorem notLeast :
    ∃ (a : Nat → Point) (b : Nat → Sum Point Point) (h : Nat → Nat),
      Samples lt a ∧ Samples (join True lt lt) b ∧ Inj a ∧ Inj b ∧
      (∀ n, Fits lt (join True lt lt) a (b ∘ h) n (a n) (b (h n))) ∧
      (∀ z, ¬ ∃ n, b (h n) = .inr z) := by
  obtain ⟨a,i,o⟩ := ratiosCounted
  let b : Nat → Sum Point Point := fun n =>
    if n%2=0 then .inl (a (n/2)) else .inr (a (n/2))
  have even (n) : b (2*n) = .inl (a n) := by
    simp only [b,if_pos (show 2*n%2=0 by omega),show (2*n)/2=n by omega]
  have odd (n) : b (2*n+1) = .inr (a n) := by
    simp only [b,if_neg (show ¬(2*n+1)%2=0 by omega),show (2*n+1)/2=n by omega]
  have u : Onto b := by
    rintro (x|x)
    · obtain ⟨n,rfl⟩ := o x
      exact ⟨_,even n⟩
    · obtain ⟨n,rfl⟩ := o x
      exact ⟨_,odd n⟩
  have v : Inj b := by
    intro x y e
    dsimp only [b] at e
    split at e <;> split at e
    · have k := i (Sum.inl.inj e)
      omega
    · contradiction
    · contradiction
    · have k := i (Sum.inr.inj e)
      omega
  have mid : Dense (join True lt lt) := by
    rintro (x|x) (y|y) l
    · obtain ⟨a,t,d⟩ := pointDense l
      exact ⟨.inl a,t,d⟩
    · obtain ⟨a,t⟩ := (pointOpen x).2
      exact ⟨.inl a,t,True.intro⟩
    · exact False.elim l
    · obtain ⟨a,t,d⟩ := pointDense l
      exact ⟨.inr a,t,d⟩
  refine ⟨a,b,fun n => 2*n,⟨?_,fun k => pointOpen (a k)⟩,⟨?_,?_⟩,i,v,?_,?_⟩
  · intro x y l
    obtain ⟨z,vx,vy⟩ := pointDense l
    obtain ⟨k,rfl⟩ := o z
    exact ⟨k,vx,vy⟩
  · intro x y l
    obtain ⟨z,vx,vy⟩ := mid l
    obtain ⟨k,rfl⟩ := u z
    exact ⟨k,vx,vy⟩
  · intro n
    cases b n with
    | inl x =>
      obtain ⟨⟨z,l⟩,⟨w,k⟩⟩ := pointOpen x
      exact ⟨⟨.inl z,l⟩,⟨.inl w,k⟩⟩
    | inr x =>
      obtain ⟨⟨z,l⟩,⟨w,k⟩⟩ := pointOpen x
      exact ⟨⟨.inr z,l⟩,⟨.inr w,k⟩⟩
  · intro n j _
    simp only [Function.comp_apply,even,join,iff_self,and_self]
  · rintro z ⟨n,k⟩
    rw [even] at k
    contradiction

def Principal (R : A → A → Prop) (x : A) :=
  ∃ a, Ascends R a ∧ Limit R a x

def AllLimits (R : A → A → Prop) :=
  ∀ a, Ascends R a → ∃ x, Limit R a x

def Perfect1895 (R : A → A → Prop) :=
  (∀ x, Principal R x ∨ Principal (rev R) x) ∧ AllLimits R ∧ AllLimits (rev R)

-- @2589 有序列中每一点都在关系的域内时，康托尔一阶基本列所定的主元素就是罗素所用的进列极限。|只检查上行，逆序调用即为下行。量词中的号码从零起。
theorem principal (r : Serial R) (full : ∀ x, inField R x) (x : A) :
    Principal R x ↔ SeqLimit R x :=
  ⟨fun ⟨a,h,t⟩ => ⟨a,h,(agreesWithLimit r full h x).mp t⟩,
   fun ⟨a,h,t⟩ => ⟨a,h,(agreesWithLimit r full h x).mpr t⟩⟩

-- @2589 若 R 是严格全序且每项都属于关系场，则每一条上升的一阶基本列都有极限元素，当且仅当进列的单侧封闭条件成立。|前后都从列本身取极限，未把它嵌入一个更大的有序集合。
theorem closure (r : Serial R) (full : ∀ x, inField R x) :
    AllLimits R ↔ ClosedSide R := by
  constructor
  · intro t a p
    obtain ⟨x,h⟩ := t a p
    exact ⟨x,(agreesWithLimit r full p x).mp h⟩
  · intro t a p
    obtain ⟨x,h⟩ := t a p
    exact ⟨x,(agreesWithLimit r full p x).mpr h⟩

-- @2595 若 R 是严格全序，且每一项都在它的关系场内，按 1895 年的两侧条件取得的完美性 Perfect1895 与按进列和退列所定的完美性 Perfect 等价。|上行或下行有一边逼近即可。封闭则要逐边对所有这样的基本列检查。
theorem perfectMatch (r : Serial R) (full : ∀ x, inField R x) :
    Perfect1895 R ↔ Perfect R := by
  have u : ∀ x, inField (rev R) x := fun x => (full x).symm
  simp only [Perfect1895,Perfect,principal r full,principal (afterReversal r) u,
    closure r full,closure (afterReversal r) u]

-- @2595 对于严格全序，康托尔第 511 页的完美性和可列中介类合在一起，等价于和全部正比下段同序。|第 104 页两种读法之间的等价由正文 cantorTest 给出。这里从德文极限元素的条件接上去，再做序型刻画。
theorem sectionEleven (r : Serial R) :
    Perfect1895 R ∧ CountedMedian R ↔ Nonempty (Correlator R before) := by
  rw [← exactly, and_iff_right r, cantorTest r]
  constructor
  · rintro ⟨p,c⟩
    exact ⟨(perfectMatch r (fullMedian r c)).mp p,c⟩
  · rintro ⟨p,c⟩
    exact ⟨(perfectMatch r (fullMedian r c)).mpr p,c⟩

/- 对读第 70 页和第 98 页的一般定义。这里暂不假定全序。 -/
variable {F : A → Prop} {z : A}

-- @2573 第七章的三个条件再给候选项在关系场中，便能推出第十章的极小后项条件，只须没有双向的边。|若 F 中有一项在场，候选项自然在场。另有反例检查空情形。
theorem earlier (no : ∀ x y, R x y → ¬ R y x) (f : inField R z)
    (h : upperLimit R F z) : upper R F z := by
  refine ⟨h.1,⟨f,h.2.1⟩,f.symm,?_⟩
  intro x q e
  obtain ⟨y,u,v⟩ := h.2.2 _ q.1 e
  exact no _ _ v (q.2 _ u (.inr ⟨x,v⟩))

-- @2573 假定排中律，且 z 前任意两个相异的项可比。若 F 无末项，z 又是它的极小后项，则 z 是 F 的上极限。|用排中律找出那一个被选中而在 x 以后的项。z 以后的分支怎样伸展不影响结论。
theorem later (em : ∀ p : Prop, p ∨ ¬ p)
    (line : ∀ x y, R x z → R y z → x ≠ y → R x y ∨ R y x)
    (h : upper R F z) : upperLimit R F z := by
  obtain ⟨n,⟨_,all⟩,_,low⟩ := h
  refine ⟨n,all,?_⟩
  intro x f e
  apply (em _).resolve_right
  intro bad
  refine low x ⟨f,?_⟩ e
  intro y u g
  rcases em (x = y) with eq|ne
  · subst y
    exact False.elim (n ⟨x,u,f,fun a b c => bad ⟨a,b,c⟩⟩)
  exact (line x y e (all y u g) ne).resolve_left (fun r => bad ⟨y,u,r⟩)

-- @2573 在只有一个孤立点的底域，空类以它为第七章字面三条件的上极限，却没有第十章意义的上极限。|底域取一个点而关系没有任何一对。若「项」已限于场内，这个例子就不适用。
theorem isolated :
    let E := fun _ _ : Unit => False
    let P := fun _ : Unit => False
    Serial E ∧ upperLimit E P () ∧ ¬ upper E P () := by
  refine ⟨⟨fun _ h => h, fun h _ => h,fun _ _ n => (n rfl).elim⟩,
    ⟨fun ⟨_,h,_,_⟩ => h,fun _ h _ => h,fun _ _ h => h.elim⟩,?_⟩
  rintro ⟨_,⟨f,_⟩,_⟩
  rcases f with ⟨_,b⟩|⟨_,b⟩ <;> exact b

inductive Branch
  | term (n : Nat)
  | side
  | cap
open Branch

def joins : Branch → Branch → Prop
  | term m,term n => m < n
  | term _,cap | Branch.side,cap => True
  | _,_ => False

def trunk : Branch → Prop
  | term _ => True
  | _ => False

-- @2573 一列自然数同另一点各自早于顶点。关系传递、无自环，各项都在场。|第十章允许用这样的偏序，另一个点同自然数之间不加边。
theorem branched :
    (∀ x, ¬ joins x x) ∧ (∀ x y z, joins x y → joins y z → joins x z) ∧
    (∀ x, inField joins x) ∧ (∃ x, trunk x) := by
  refine ⟨?_,?_,?_,⟨term 0,trivial⟩⟩
  · intro x; cases x <;> simp [joins]
  · intro x y z; cases x <;> cases y <;> cases z <;>
      simp [joins] <;> exact Nat.lt_trans
  intro x
  cases x with
  | term _ | side => exact .inl ⟨cap,trivial⟩
  | cap => exact .inr ⟨side,trivial⟩

-- @2573 顶点是自然数这部分的唯一极小共同后项，却不合第七章的逼近条件。|旁支上的那一点也早于顶点，却不早于任何自然数。这次排除了空类和孤立项两种解释。
theorem fork :
    (∀ x, upper joins trunk x ↔ x = cap) ∧ ¬ upperLimit joins trunk cap := by
  have t : ∀ x, successors joins trunk x → x = cap := by
    intro x e
    cases x with
    | cap => rfl
    | term i => exact (Nat.lt_irrefl i (e.2 _ (show trunk (term i) from trivial)
        (branched.2.2.1 _))).elim
    | side => exact (show False from e.2 _ (show trunk (term 0) from trivial)
        (branched.2.2.1 _)).elim
  constructor
  · intro x
    constructor
    · exact fun h => t _ h.2.1
    rintro rfl
    refine ⟨?_,⟨branched.2.2.1 _,?_⟩,(branched.2.2.1 _).symm,?_⟩
    · rintro ⟨(i|_|_),u,_,v⟩
      · exact v (term (i+1)) trivial (Nat.lt_succ_self _)
      · exact u
      · exact u
    · rintro (_|_|_) u _ <;> simp [trunk,joins] at *
    · intro y k
      rw [t y k]
      exact branched.1 _
  intro h
  obtain ⟨y,k,r⟩ := h.2.2 side (branched.2.2.1 _) trivial
  cases y <;> simp [trunk,joins] at *

end Recheck.Cantor
