namespace Read.Carnap

/-- §112。c 是交集大小，a、b 是两圈大小。只取交集非空而双方都有余部的场合。
    以 a 圈为候选，c = a 表示该圈已整个落入 b 圈。 -/
theorem smallerSide (c a b : Nat) (overlap : 0 < c ∧ c < a ∧ c < b) :
    ((2*c ≥ a ∨ 2*c ≥ b) ↔ 2*c ≥ min a b) ∧
    (((2*c ≥ a ∨ 2*c ≥ b) ∧ (2*c ≥ a → c = a)) ↔ b ≤ 2*c ∧ 2*c < a) ∧
    (((2*c > a → c = a) ∧ ¬ (2*c ≥ a → c = a)) ↔ 2*c = a) := by
  omega

/- In a family of circles the intersection of containing circles is
   calculated relative to the whole domain. -/
def Envelope {X : Type} (ring : (X → Prop) → Prop) (k : X → Prop) (x : X) :=
  ∀ r, ring r → (∀ y, k y → r y) → r x

theorem outsideTest {X : Type} (ring : (X → Prop) → Prop) (k : X → Prop) :
    (∀ x, ¬ k x → ∃ r, ring r ∧ (∀ y, k y → r y) ∧ ¬ r x) ↔
    ∀ x, k x ↔ Envelope ring k x := by
  constructor
  · intro h x
    refine ⟨fun kx _ _ sub => sub x kx, fun hx => ?_⟩
    apply Classical.byContradiction
    intro out
    obtain ⟨r,c,s,n⟩ := h x out
    exact n (hx r c s)
  · intro h x out
    apply Classical.byContradiction
    intro none
    apply out
    apply (h x).mpr
    intro r hr sub
    exact Classical.byContradiction (fun n => none ⟨r,hr,sub,n⟩)

/-- 第二版序。p 限于感官正常、无色盲者。h 是这位观察者在世界中
    所走的路径。good 列出观察条件不特别不利的路径。 -/
theorem allSamples {P H S : Type} (good : P → H → Prop)
    (vision : P → S) (dim : P → H → S → Nat) :
    (∀ p h, good p h → ∀ s, dim p h s = 5 ↔ s = vision p) ↔
    (∀ p h, good p h → dim p h (vision p) = 5) ∧
    (∀ p h k, good p h → good p k →
      ∀ s t, dim p h s = 5 → dim p k t = 5 → s = t) := by
  constructor
  · intro same
    exact ⟨fun p h ok => (same p h ok _).mpr rfl,
      fun p h k a b s t hs ht => ((same p h a s).mp hs).trans ((same p k b t).mp ht).symm⟩
  · rintro ⟨has,only⟩ p h ok s
    exact ⟨fun hs => only p h h ok ok s _ hs (has p h ok),
      fun eq => eq.symm ▸ has p h ok⟩

/-- 〈论记录句〉P4。钟面读到秒，周期及差额以百分之一秒计。 -/
def atClock (hour minute second : Nat) : Nat := 3600*hour + 60*minute + second

theorem pendulum (elapsed observed predicted : Nat)
    (p₄ : atClock 5 38 7 = atClock 5 37 4 + elapsed)
    (periods : 20*observed = 100*elapsed) (fromLaw : predicted = 314) :
    elapsed = 63 ∧ observed = 315 ∧ observed = predicted + 1 ∧
      100*elapsed = 20*predicted + 20 := by
  unfold atClock at p₄
  omega

/-- 《可检验性与意义》§§7–9。暂把物体的可溶性视作不随时间变。 -/
def Trial {T : Type} (setup effect : T → Prop) (d : Prop) :=
  ∀ t, setup t → (d ↔ effect t)

/-- §9 新增的经验定律使可溶性只依物质种类而定。
    soluble 现在把可溶性赋给各种物质，mat 给出物体的材料。 -/
def Trials {X T S : Type} (dip dissolves : X → T → Prop)
    (mat : X → S) (soluble : S → Prop) :=
  ∀ x, Trial (dip x) (dissolves x) (soluble (mat x))

theorem burnt {X T S : Type} (dip dissolves : X → T → Prop)
    (mat : X → S) (stick : X) (dry : ∀ t, ¬ dip stick t) :
    (∀ t, dip stick t → dissolves stick t) ∧
    (∀ d : Prop, Trial (dip stick) (dissolves stick) d) ∧
    (∀ soluble, Trials dip dissolves mat soluble →
      (∃ y t, mat y = mat stick ∧ dip y t ∧ ¬ dissolves y t) → ¬ soluble (mat stick)) ∧
    ((∃ p, Trials dip dissolves mat p) → ∀ x,
      (∀ y, mat y = mat x → ∀ t, ¬ dip y t) ↔
        ∀ d : Prop, ∃ p, Trials dip dissolves mat p ∧ (p (mat x) ↔ d)) := by
  refine ⟨fun t h => False.elim (dry t h),fun _ t h => False.elim (dry t h),?_,?_⟩
  · rintro p trial ⟨y,t,alike,wet,insoluble⟩ yes
    exact insoluble ((trial y t wet).mp (alike.symm ▸ yes))
  · rintro ⟨p,trial⟩ x
    constructor
    · intro none d
      let _ := Classical.propDecidable
      refine ⟨fun s => if s = mat x then d else p s,?_,by simp⟩
      intro y t wet
      have other : mat y ≠ mat x := fun eq => none y eq t wet
      simp only [other,if_false]
      exact trial y t wet
    · intro all y eq t wet
      obtain ⟨yes,hy,yx⟩ := all True
      obtain ⟨no,hn,nx⟩ := all False
      have dissolved := (hy y t wet).mp (eq.symm ▸ yx.mpr trivial)
      exact nx.mp (eq ▸ (hn y t wet).mpr dissolved)

/-- §9。就同一电流状态，reading 将各法的观察量换算到共同量纲。 -/
def Gauges {I V : Type} (run : I → Prop) (reading : I → V) (amperage : V) :=
  ∀ i, run i → ∀ v, amperage = v ↔ reading i = v

theorem linked {I V : Type} (available : Nonempty V) (run : I → Prop) (reading : I → V) :
    ((∃ a, Gauges run reading a) ↔ ∀ i j, run i → run j → reading i = reading j) ∧
    ((∃ i, run i) → ∀ a b, Gauges run reading a → Gauges run reading b → a = b) := by
  constructor
  · constructor
    · rintro ⟨a,h⟩ i j hi hj
      exact ((h i hi a).mp rfl).trans ((h j hj a).mp rfl).symm
    · intro agree
      by_cases any : ∃ i, run i
      · obtain ⟨i,hi⟩ := any
        exact ⟨reading i,fun j hj v => by rw [agree i j hi hj]⟩
      · obtain ⟨a⟩ := available
        exact ⟨a,fun i hi => False.elim (any ⟨i,hi⟩)⟩
  · rintro ⟨i,hi⟩ a b ha hb
    exact (ha i hi b).mpr ((hb i hi b).mp rfl)

/-- 〈意义公设〉(3)、(4)、P₁、P₂、(6) 与 (11)。先按 (5c) 让描述词的值变动。
    末项是关系谓词「比……暖」在传递性和反自反性两公设下的不对称性。 -/
theorem jack {X : Type} (fido jack : X) :
    (∀ black : X → Prop, black fido ∨ ¬ black fido) ∧
    ¬ (∀ b m : X → Prop, b jack → ¬ m jack) ∧
    (∀ b m : X → Prop, (∀ x, b x → ¬ m x) → b jack → ¬ m jack) ∧
    (∀ raven black : X → Prop, (∀ x, raven x → black x) →
      (raven fido → black fido) ∧ (raven fido ∧ black fido ↔ raven fido)) ∧
    (∀ warmer : X → X → Prop, (∀ x y z, warmer x y → warmer y z → warmer x z) →
      (∀ x, ¬ warmer x x) → ∀ x y, warmer x y → ¬ warmer y x) :=
  ⟨fun _ => Classical.em _,fun h => h (fun x => x = jack) (fun x => x = jack) rfl rfl,
    fun _ _ p => p jack,
    fun _ _ p => ⟨p fido,And.left,fun h => ⟨h,p fido h⟩⟩,
    fun _ trans irrefl x y xy yx => irrefl x (trans x y x xy yx)⟩

/-- 〈论信念句〉(iii)–(vi)。只用同义替换的正向推论。
    indicates x s 表示 x 对 s 的这次应答足以据实判明其所信。 -/
theorem responses {X S : Type} (syn : S → S → Prop)
    (believes yes no indicates : X → S → Prop)
    (substitute : ∀ s t, syn s t → ∀ x, believes x s ↔ believes x t)
    (affirm : ∀ x s, yes x s → indicates x s → believes x s)
    (deny : ∀ x s, no x s → indicates x s → ¬ believes x s)
    (d e : S) (same : syn d e) :
    (∀ x, believes x d → believes x e) ∧
    (∀ x, yes x d → no x e → ¬ indicates x d ∨ ¬ indicates x e) := by
  have iv := fun x => (substitute d e same x).mp
  refine ⟨iv,?_⟩
  intro x y n
  by_cases sign : indicates x d
  · exact Or.inr fun z => deny x e n z (iv x (affirm x d y sign))
  · exact Or.inl sign

/-- 1956 年 D1(c)–(e)。bg 表示 Sₖ、T、C。 -/
def Contributes {W : Type} (bg m o : W → Prop) :=
  (∃ w, bg w ∧ m w) ∧ (∀ w, bg w → m w → o w) ∧ ¬ (∀ w, bg w → o w)

/-- 第 54 页条件 (1) 在第 55 页所用的方向。r 只用 V₂ 中的描述词，
    u 只用 V₁ 和观察词。若 r 蕴涵 u，则 r 逻辑假或 u 逻辑真。 -/
def Separate {W : Type} (r u : W → Prop) :=
  (∀ w, r w → u w) → (¬ ∃ w, r w) ∨ ∀ w, u w

/-- 第 55 页 (2)–(6) 中，a 表示 Sₖ、T′₁、C，b 表示 T′₂。
    末项取第 56–57 页的 A₂、C₁、Sₖ、Sₘ 在同一地点的值。 -/
theorem addsEvidence {W : Type} (bg m o : W → Prop) :
    (Contributes bg m o ↔ (∀ w, bg w → m w → o w) ∧
      ∃ u v, (bg u ∧ m u ∧ o u) ∧ (bg v ∧ ¬ m v ∧ ¬ o v)) ∧
    (∀ a b : W → Prop, (∀ w, bg w ↔ a w ∧ b w) →
      Separate (fun w => m w ∧ b w) (fun w => a w → o w) → ¬ Contributes bg m o) ∧
    (∀ m₁ m₂ m₂' : Int, ∀ s : Prop, m₂' = m₂+1 → (m₁ = 5 → s) →
      m₁ = m₂' → m₂ = 4 → s) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro ⟨⟨u,bu,mu⟩,h,n⟩
    have e : ∃ v, bg v ∧ ¬ o v := by
      apply Classical.byContradiction
      intro ne
      exact n fun v bv => Classical.byContradiction fun nv => ne ⟨v,bv,nv⟩
    obtain ⟨v,bv,nv⟩ := e
    exact ⟨h,u,v,⟨bu,mu,h u bu mu⟩,bv,fun mv => nv (h v bv mv),nv⟩
  · rintro ⟨h,u,v,⟨bu,mu,_⟩,bv,_,nv⟩
    exact ⟨⟨u,bu,mu⟩,h,fun p => nv (p v bv)⟩
  · rintro a b split disjoint ⟨⟨w,bgW,mW⟩,implies,fresh⟩
    have four : ∀ i, m i ∧ b i → a i → o i :=
      fun i pair ai => implies i ((split i).mpr ⟨ai,pair.2⟩) pair.1
    rcases disjoint four with five|six
    · exact five ⟨w,mW,((split w).mp bgW).2⟩
    · exact fresh (fun i bgI => six i ((split i).mp bgI).1)
  · intro m₁ m₂ m₂' s a₂ c₁ sk sm
    exact c₁ (by omega)

/- 1959. o parametrizes an observation interpretation and t the entire
   package of theoretical interpretations. An admissible extension is
   any t satisfying TC. Sentences without T terms depend only on o. -/
def Ramsey {O T : Type} (tc : O → T → Prop) (o : O) := ∃ t, tc o t
def Bridge {O T : Type} (tc : O → T → Prop) (o : O) (t : T) :=
  Ramsey tc o → tc o t

theorem project {O T : Type} (tc : O → T → Prop) (p : O → Prop) :
    (∀ o t, tc o t → p o) ↔ (∀ o, Ramsey tc o → p o) :=
  ⟨fun h o ⟨t,u⟩ => h o t u, fun h o t u => h o ⟨t,u⟩⟩

theorem rebuild {O T : Type} (tc : O → T → Prop) (o : O) (t : T) :
    (Ramsey tc o ∧ Bridge tc o t) ↔ tc o t :=
  ⟨fun h => h.2 h.1, fun h => ⟨⟨t,h⟩,fun _ => h⟩⟩

theorem conservative {O T : Type} [Nonempty T] (tc : O → T → Prop) (p : O → Prop) :
    (∀ o t, Bridge tc o t → p o) ↔ ∀ o, p o := by
  constructor
  · intro h o
    by_cases e : Ramsey tc o
    · obtain ⟨t,u⟩ := e
      exact h o t (fun _ => u)
    · obtain ⟨t⟩ := ‹Nonempty T›
      exact h o t (fun a => False.elim (e a))
  · exact fun h o _ _ => h o

/-- 《归纳方法的连续统》(9–8)。λ = a/b。分数记作分子、分母，避免整除。 -/
def weighted (K w s m a b : Nat) : Nat × Nat :=
  (K*m*b + w*a, K*(s*b + a))

theorem pull (K w s m a b n d : Nat)
    (cells : 0 < K) (sample : 0 < s) (denom : 0 < b)
    (forecast : weighted K w s m a b = (n,d)) :
    0 < d ∧
    (m*d < s*n ↔ m*K < s*w ∧ 0 < a) ∧
    (s*n < m*d ↔ s*w < m*K ∧ 0 < a) ∧
    (K*n < w*d ↔ m*K < s*w) ∧ (w*d < K*n ↔ s*w < m*K) := by
  unfold weighted at forecast
  cases forecast
  have part : m * (K * (s*b + a)) = s * (K*m*b) + (m*K)*a := by
    simp only [Nat.mul_add]
    ac_rfl
  have whole : w * (K * (s*b + a)) = (s*w)*(K*b) + K * (w*a) := by
    simp only [Nat.mul_add]
    ac_rfl
  rw [part,whole,Nat.mul_add s,Nat.mul_add K (K*m*b),
    show s * (w*a) = (s*w)*a from (Nat.mul_assoc _ _ _).symm,
    show K * (K*m*b) = (m*K)*(K*b) by ac_rfl]
  have compare : ∀ x y : Nat, x*a < y*a ↔ x < y ∧ 0 < a := by
    intro x y
    by_cases zero : a = 0
    · simp [zero]
    · have p := Nat.pos_of_ne_zero zero
      simp [Nat.mul_lt_mul_right p,p]
  refine ⟨Nat.mul_pos cells (Nat.add_pos_left (Nat.mul_pos sample denom) _),?_⟩
  simp only [Nat.add_lt_add_iff_left,Nat.add_lt_add_iff_right,compare,
    Nat.mul_lt_mul_right (Nat.mul_pos cells denom),and_self_iff]

/-- 〈归纳逻辑中的多样性、类比与周期性〉(1) 取 (A)(B) 时，
    检验报告各项的确证度为 s!/(s+1)!。(3) 取两项乘积的倒数为确证度之比。 -/
def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*factorial n

/-- 式 (4)。 -/
def ratio (s₁ s₂ : Nat) : Nat := (s₁+1)*(s₂+1)

/-- §4 的三个原始谓词。以各自肯定的谓词列出 Q₁、Q₂、Q₄、Q₈。 -/
inductive Feature where
  | p₁ | p₂ | p₃

def q₁ (_i : Feature) := True
def q₂ (i : Feature) := i ≠ Feature.p₃
def q₄ (i : Feature) := i = Feature.p₁
def q₈ (_i : Feature) := False

def fewer (x y : Feature → Prop) :=
  (∀ i, x i → y i) ∧ ∃ i, y i ∧ ¬ x i

/-- 将 (9–8) 用于一项观察，预测下一项具备 Q₁。 -/
noncomputable def predictQ₁ (a b : Nat) (q : Feature → Prop) : Nat × Nat := by
  let _ := Classical.propDecidable
  exact weighted 8 1 1 (if ∀ i, q i then 1 else 0) a b

theorem analogy (a b : Nat) (denom : 0 < b) :
    (∀ s t n d : Nat, 0 < d →
      (n * (factorial s * factorial t) = d * (factorial (s+1) * factorial (t+1)) ↔
        n = d * ratio s t)) ∧
    ratio 50 50 = 2601 ∧ ratio 100 0 = 101 ∧ ratio 100 0 < ratio 50 50 ∧
    (∀ u r m, 0 < r → 0 < m → ratio (u+r+m) u < ratio (u+r) (u+m)) ∧
    fewer q₈ q₄ ∧ fewer q₄ q₂ ∧ fewer q₂ q₁ ∧
    0 < 8*(b+a) ∧
    ∀ q, (q = q₂ ∨ q = q₄ ∨ q = q₈) → predictQ₁ a b q = (a,8*(b+a)) := by
  have positive : ∀ s, 0 < factorial s := by
    intro s
    induction s with
    | zero => exact Nat.zero_lt_one
    | succ s ih => exact Nat.mul_pos (Nat.succ_pos s) ih
  have cancel : ∀ s t n d : Nat, 0 < d →
      (n * (factorial s * factorial t) = d * (factorial (s+1) * factorial (t+1)) ↔
        n = d * ratio s t) := by
    intro s t n d _
    rw [show d * (factorial (s+1) * factorial (t+1)) =
        d * ratio s t * (factorial s * factorial t) by
      simp only [factorial]
      unfold ratio
      ac_rfl]
    exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (positive s) (positive t)),
      fun h => congrArg (fun v => v * (factorial s * factorial t)) h⟩
  have improved : ∀ u r m, 0 < r → 0 < m → ratio (u+r+m) u < ratio (u+r) (u+m) := by
    intro u r m hr hm
    have eq : ratio (u+r) (u+m) = ratio (u+r+m) u + r*m := by
      unfold ratio
      rw [Nat.add_right_comm u m 1, Nat.add_right_comm (u+r) m 1, Nat.mul_add _ (u+1) m,
        Nat.add_mul (u+r+1) m, Nat.add_right_comm u r 1, Nat.add_mul (u+1) r m]
      ac_rfl
    rw [eq]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos hr hm)
  refine ⟨cancel,by decide,by decide,improved 0 50 50 (by decide) (by decide),improved,
    ⟨fun _ h => False.elim h,Feature.p₁,rfl,id⟩,
    ⟨fun i h => by unfold q₄ at h; rw [h]; exact Feature.noConfusion,
      Feature.p₂,Feature.noConfusion,Feature.noConfusion⟩,
    ⟨fun _ _ => trivial,Feature.p₃,trivial,fun z => z rfl⟩,by omega,?_⟩
  intro q casesQ
  have lacks : ¬ ∀ i, q i := by
    intro h
    rcases casesQ with rfl|rfl|rfl
    · exact h Feature.p₃ rfl
    · exact Feature.noConfusion (h Feature.p₃)
    · exact h Feature.p₃
  simp [predictQ₁,lacks,weighted]

/-- 〈概率札记〉B。p、x、y、p' 都是同一分母下的整数分子。
    末项在 p 为正时按同一先验作商，以交叉乘积比较。 -/
theorem firmness (p x y p' : Int) :
    (0 < x - p ↔ p < x) ∧
    (x - p > y - p ↔ x > y) ∧
    (x - p > y - p' ↔ x - y > p - p') ∧
    (0 < p → (x*p > y*p ↔ x > y)) := by
  refine ⟨by omega,by omega,by omega,?_⟩
  exact fun h => ⟨fun k => Int.lt_of_mul_lt_mul_right k (Int.le_of_lt h),
    fun k => Int.mul_lt_mul_of_pos_right k h⟩

/-- 一个点 E 的自由类。free n 表示有经过 E、在 E 处为 n 维的自由类。 -/
def LargestFree (free : Nat → Prop) (p : Nat) := free p ∧ ∀ n, free n → n ≤ p

/-- 1924 年第四部分。g 在 E 处给出一个下界，齐次性使该点的
    决定度可用作全域的决定度 k。写 D = p+k 以免自然数截断减法。 -/
theorem dimensions (free : Nat → Prop) (g p D k : Nat)
    (given : free g) (size : 3 ≤ g) (largest : LargestFree free p)
    (degree : D = p+k) :
    3 ≤ p ∧ k+3 ≤ D ∧ (k = 1 → 4 ≤ D ∧ (D = 4 ↔ p = 3)) := by
  have gp := largest.2 g given
  omega

theorem moreSpace (free : Nat → Prop) (g p space k : Nat)
    (given : free g) (size : 3 ≤ g) (largest : LargestFree free p)
    (oneTime : space+1 = p+k) :
    (k = 1 → 3 ≤ space) ∧ (space ≤ 3 → k ≤ 1) := by
  have result := dimensions free g p (space+1) k given size largest oneTime
  omega

/-- 命题冲突时，至少有一句不再保留。 -/
theorem conflict {S W : Type} (trueAt : S → W → Prop) (old keep : S → Prop) (a : S)
    (clash : ¬ ∃ w, trueAt a w ∧ ∀ b, old b → trueAt b w)
    (ok : ∃ w, ∀ b, keep b → trueAt b w) :
    ¬ keep a ∨ ∃ b, old b ∧ ¬ keep b := by
  obtain ⟨w,h⟩ := ok
  by_cases retain : keep a
  · right
    apply Classical.byContradiction
    intro no
    exact clash ⟨w,h a retain,fun b hb => h b (Classical.byContradiction
      (fun n => no ⟨b,hb,n⟩))⟩
  · exact Or.inl retain

/-- 《语义学笔记》V (1)–(4)。新行放在表头。每一步所据的有限项
    须全部出现在此前的行中。一步关系可取不同数目的前行。 -/
inductive Steps {S : Type} (ax prem : S → Prop) (rule : List S → S → Prop) :
    List S → Prop where
  | empty : Steps ax prem rule []
  | add {s prior} : Steps ax prem rule prior →
      (ax s ∨ prem s ∨ ∃ xs, rule xs s ∧ ∀ t, t ∈ xs → t ∈ prior) →
      Steps ax prem rule (s :: prior)

def Derivable {S : Type} (ax prem : S → Prop) (rule : List S → S → Prop) (q : S) :=
  ∃ prior, Steps ax prem rule (q :: prior)

/-- 同节 (5)–(8)。用线性推导的末句构成一个封闭类。 -/
theorem closure {S : Type} (ax prem : S → Prop) (rule : List S → S → Prop) (q : S) :
    Derivable ax prem rule q ↔
    ∀ v : S → Prop, (∀ s, ax s → v s) → (∀ s, prem s → v s) →
      (∀ xs s, rule xs s → (∀ t, t ∈ xs → v t) → v s) → v q := by
  constructor
  · rintro ⟨prior,proof⟩ v a b r
    have sound : ∀ lines, Steps ax prem rule lines → ∀ t, t ∈ lines → v t := by
      intro lines chain
      induction chain with
      | empty => simp
      | add _ why ih =>
        intro t ht
        rcases List.mem_cons.mp ht with eq|old
        · subst t
          rcases why with h|h|⟨xs,h,m⟩
          · exact a _ h
          · exact b _ h
          · exact r xs _ h (fun u hu => ih u (m u hu))
        · exact ih t old
    exact sound _ proof _ (.head _)
  · intro closed
    have join : ∀ xs ys, Steps ax prem rule xs → Steps ax prem rule ys →
        Steps ax prem rule (xs ++ ys) := by
      intro xs ys hx hy
      induction hx with
      | empty => exact hy
      | add _ why ih =>
        refine Steps.add ih ?_
        rcases why with h|h|⟨zs,h,m⟩
        · exact Or.inl h
        · exact Or.inr (.inl h)
        · exact Or.inr (.inr ⟨zs,h,fun t ht => List.mem_append_of_mem_left _ (m t ht)⟩)
    have collect : ∀ xs : List S, (∀ t, t ∈ xs → Derivable ax prem rule t) →
        ∃ lines, Steps ax prem rule lines ∧ ∀ t, t ∈ xs → t ∈ lines := by
      intro xs
      induction xs with
      | nil => exact fun _ => ⟨[],.empty,fun _ h => h⟩
      | cons u rest ih =>
        intro each
        obtain ⟨ls,left⟩ := each u (.head _)
        obtain ⟨rs,right,mem⟩ := ih fun t ht => each t (.tail _ ht)
        refine ⟨_,join _ _ left right,?_⟩
        intro t ht
        rcases List.mem_cons.mp ht with eq|old
        · exact List.mem_append_of_mem_left _ (List.mem_cons.mpr (.inl eq))
        · exact List.mem_append_of_mem_right _ (mem _ old)
    apply closed (Derivable ax prem rule)
      (fun _ h => ⟨[],.add .empty (.inl h)⟩) (fun _ h => ⟨[],.add .empty (.inr (.inl h))⟩)
    intro xs s h all
    obtain ⟨ls,proof,mem⟩ := collect xs all
    exact ⟨ls,.add proof (.inr (.inr ⟨xs,h,mem⟩))⟩

/-- 将特定科学定律从前提移到演算的公理栏。 -/
theorem switchLaw {S : Type} (math law data : S → Prop) (r : List S → S → Prop) (q : S) :
    Derivable math (fun s => data s ∨ law s) r q ↔
    Derivable (fun s => math s ∨ law s) data r q := by
  rw [closure,closure]
  exact ⟨fun h v a b step => h v (fun s x => a s (.inl x))
      (fun s x => x.elim (b s) (fun z => a s (.inr z))) step,
    fun h v a b step => h v (fun s x => x.elim (a s) (fun z => b s (.inr z)))
      (fun s x => b s (.inl x)) step⟩

/-- D2（6）（10）。初末两时相隔六百秒。以毫米计长，温度用绝对温标，
    系数 k 以百万分之一为单位。只实例化 A₁ 在这两个时刻的正向关系。 -/
def expansion {X : Type} (solid : X → Prop) (temp len : X → Nat → Int) (k : X → Int)
    (t u : Nat) :=
  ∀ x, solid x →
    1000000 * len x u = len x t * (1000000 + k x * (temp x u - temp x t))

theorem rod {X : Type} (solid iron : X → Prop) (temp len : X → Nat → Int) (k : X → Int)
    (a₁ : expansion solid temp len k 0 600) (a₂ : ∀ x, solid x → iron x → k x = 12)
    (c : X) (s : solid c) (f : iron c)
    (t₀ : temp c 0 = 300) (t₁ : temp c 600 = 350) (five : len c 0 = 10000) :
    k c = 12 ∧ len c 600 - len c 0 = 6 := by
  have law := a₁ c s
  have coeff := a₂ c s f
  rw [coeff,t₀,t₁,five] at law
  exact ⟨coeff,by omega⟩

theorem withoutFive {X : Type} (solid iron : X → Prop) (temp len : X → Nat → Int) (k : X → Int)
    (a₁ : expansion solid temp len k 0 600) (a₂ : ∀ x, solid x → iron x → k x = 12)
    (c : X) (s : solid c) (f : iron c)
    (t₀ : temp c 0 = 300) (t₁ : temp c 600 = 350) :
    len c 600 - len c 0 = 6 ↔ len c 0 = 10000 := by
  constructor
  · intro delta
    have law := a₁ c s
    rw [a₂ c s f,t₀,t₁] at law
    omega
  · exact fun five => (rod solid iron temp len k a₁ a₂ c s f t₀ t₁ five).2

/-- 〈自然语言中的意义与同义〉。只记某一次应答是否符合某条词典释义的预期。
    肯定与否定分记，以便保留未作答的可能。 -/
def supportsEntry (yes no applies : Prop) := (yes ∧ applies) ∨ (no ∧ ¬ applies)

theorem horse {D : Type} (actual horseP unicorn goblin : D → Prop)
    (noneU : ∀ x, actual x → ¬ unicorn x) (noneG : ∀ x, actual x → ¬ goblin x) :
    ∀ x, actual x → ∀ yes no : Prop,
      (supportsEntry yes no (horseP x) ↔ supportsEntry yes no (horseP x ∨ unicorn x)) ∧
      (supportsEntry yes no (unicorn x) ↔ supportsEntry yes no (goblin x)) := by
  intro x real y n
  simp [noneU x real,noneG x real]

theorem drawings {D : Type} (actual horseP unicorn : D → Prop)
    (noneU : ∀ x, actual x → ¬ unicorn x)
    (pictured : D) (horn : unicorn pictured) (outside : ¬ horseP pictured) :
    ¬ actual pictured ∧
    ∀ yes no : Prop,
      (supportsEntry yes no (horseP pictured ∨ unicorn pictured) ↔ yes) ∧
      (supportsEntry yes no (horseP pictured) ↔ no) := by
  refine ⟨fun real => noneU pictured real horn,?_⟩
  intro y n
  simp [supportsEntry,horn,outside]

theorem vague {D : Type} (yes no : D → Prop)
    (exclusive : ∀ x, yes x → ¬ no x) :
    (∀ x, no x ↔ ¬ yes x) ↔ ¬ ∃ x, ¬ yes x ∧ ¬ no x := by
  constructor
  · rintro f ⟨x,y,n⟩
    exact n ((f x).mpr y)
  · intro empty x
    exact ⟨fun n y => exclusive x y n, fun y => Classical.byContradiction
      (fun n => empty ⟨x,y,n⟩)⟩

/-- 一个解释下的定义与所有允许解释共同决定的东西。 -/
def Selects {T : Type} (eps : (T → Prop) → T) :=
  (∀ p : T → Prop, (∃ x, p x) → p (eps p)) ∧ (∀ p q : T → Prop, (∀ x, p x ↔ q x) → eps p = eps q)

theorem selected {O T : Type} (tc : O → T → Prop)
    (eps : (T → Prop) → T) (ok : Selects eps) (o : O) :
    Ramsey tc o ↔ tc o (eps (tc o)) :=
  ⟨ok.1 _,fun h => ⟨_,h⟩⟩

/-- 为证明 ε 的解释可以怎样变动，让任意指定的成员 a 在可取时入选。
    其余非空外延用经典选择给出代表。 -/
noncomputable def pick {T : Type} (a : T) (p : T → Prop) : T := by
  let _ := Classical.propDecidable
  exact if p a then a else if ex : ∃ x, p x then Classical.choose ex else a

theorem admissible {T : Type} (a : T) :
    Selects (pick a) ∧ ∀ p : T → Prop, p a → pick a p = a := by
  let _ := Classical.propDecidable
  refine ⟨⟨?_,?_⟩,fun p h => by simp [pick,h]⟩
  · intro p ex
    unfold pick
    split
    · assumption
    · exact Classical.choose_spec ex
  · intro p q eq
    exact congrArg (pick a) (funext (fun x => propext (eq x)))

def oneTwoThree (n : Nat) := n = 1 ∨ n = 2 ∨ n = 3

theorem room (n : Nat) :
    (∃ eps : (Nat → Prop) → Nat, Selects eps ∧ eps oneTwoThree = n) ↔
    n = 1 ∨ n = 2 ∨ n = 3 := by
  constructor
  · rintro ⟨eps,ok,rfl⟩
    exact ok.1 oneTwoThree ⟨1,.inl rfl⟩
  · intro member
    exact ⟨pick n,(admissible n).1,(admissible n).2 oneTwoThree member⟩

/-- 式（16）。先有式（15）所取的整组 t，才规定各坐标。
    V i 可随 i 而异。 -/
def components {n : Nat} {V : Fin n → Type}
    (get : ∀ i, (V i → Prop) → V i) (t : ∀ i, V i) (i : Fin n) :=
  get i (fun x => ∃ u : ∀ j, V j, t = u ∧ x = u i)

theorem crossed {O : Type} {n : Nat} {V : Fin n → Type}
    (tc : O → (∀ i, V i) → Prop) (o : O)
    (eps : ((∀ i, V i) → Prop) → (∀ i, V i)) (ok : Selects eps)
    (get : ∀ i, (V i → Prop) → V i) (part : ∀ i, Selects (get i)) :
    components get (eps (tc o)) = eps (tc o) ∧
    (Ramsey tc o ↔ tc o (components get (eps (tc o)))) := by
  have together : ∀ t, components get t = t := by
    intro t
    funext i
    obtain ⟨u,eq,h⟩ := (part i).1 (fun x => ∃ u : ∀ j, V j, t = u ∧ x = u i)
      ⟨t i,t,rfl,rfl⟩
    exact h.trans (congrFun eq.symm i)
  refine ⟨together _,?_⟩
  rw [together]
  exact selected tc eps ok o

def excludes {W : Type} (p : W → Prop) (w : W) := ¬ p w

theorem stronger {W : Type} (p q : W → Prop) :
    (∀ w, p w → q w) ↔ ∀ w, excludes q w → excludes p w :=
  ⟨fun h w nq hp => nq (h w hp), fun h w hp => Classical.byContradiction (fun nq => h w nq hp)⟩

/-- D4-1 与 T6-6。只用不相交两份内容相加时的计量规则。 -/
theorem added {W A : Type} (i j : W → Prop) (measure : (W → Prop) → A)
    (plus : A → A → A)
    (sum : ∀ p q : W → Prop, (∀ w, p w → ¬ q w) →
      measure (fun w => p w ∨ q w) = plus (measure p) (measure q)) :
    (∀ w, (excludes (fun x => i x ∧ j x) w ∧ ¬ excludes i w) ↔
      excludes (fun x => i x → j x) w) ∧
    measure (excludes (fun x => i x ∧ j x)) =
      plus (measure (excludes i)) (measure (excludes (fun x => i x → j x))) := by
  have disj : ∀ w, excludes i w → ¬ excludes (fun x => i x → j x) w :=
    fun _ ni nimp => nimp fun hi => False.elim (ni hi)
  have eq : excludes (fun x => i x ∧ j x) =
      fun w => excludes i w ∨ excludes (fun x => i x → j x) w := by
    funext w
    apply propext
    constructor
    · intro h
      by_cases hi : i w
      · exact Or.inr fun imp => h ⟨hi,imp hi⟩
      · exact Or.inl hi
    · rintro (a|b) ⟨hi,hj⟩
      · exact a hi
      · exact b fun _ => hj
  rw [eq]
  exact ⟨fun w => ⟨fun h => h.1.resolve_left h.2,
    fun n => ⟨Or.inr n,fun ni => disj w ni n⟩⟩,sum _ _ disj⟩

/-- 表五。把状态按其被排除的先后依次编号 0 到 63。
    units a b n 在前 n 项中逐项数 a ≤ i < b 的状态。 -/
def units (a b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => units a b n + if a ≤ n ∧ n < b then 1 else 0

theorem tableFive (m : Nat) (index : 1 ≤ m ∧ m ≤ 64) :
    units 0 m 64 = m ∧ units (m-1) m 64 = 1 ∧ units m 64 64 = 64-m ∧
    (units 0 m 64 = units (m-1) m 64 ↔ m = 1) := by
  have count : ∀ a b n, units a b n = min b n - a := by
    intro a b n
    induction n with
    | zero => simp [units]
    | succ n ih =>
      rw [units,ih]
      split <;> omega
  rw [count,count,count]
  omega

/-- 若连续两次排除后还余 r 个状态，两个比为 (r+2)/(r+1) 和 (r+1)/r。
    交叉相乘，后一项恰多一。另按表五复算最后两个整幂及矛盾情形。 -/
theorem lastUnit :
    (∀ m, m+2 < 64 → 0 < units (m+2) 64 64 ∧
      units m 64 64 * units (m+2) 64 64 + 1 = units (m+1) 64 64 * units (m+1) 64 64) ∧
    units 60 64 64 = 4 ∧ units 61 64 64 = 3 ∧
    64 = 2^5 * units 62 64 64 ∧ 64 = 2^6 * units 63 64 64 ∧
    units 64 64 64 = 0 ∧ ¬ ∃ n : Nat, 64 = 2^n * units 64 64 64 := by
  have left : ∀ m, m ≤ 64 → units m 64 64 = 64-m := by
    intro m hm
    by_cases z : m = 0
    · subst m
      decide
    · exact (tableFive m ⟨by omega,hm⟩).2.2.1
  constructor
  · intro m hm
    rw [left _ (by omega),left _ (by omega),left _ (by omega)]
    have identity : ∀ r : Nat, (r+2)*r+1 = (r+1)*(r+1) := by
      intro r
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
      simp only [Nat.one_mul,Nat.mul_one]
      omega
    refine ⟨by omega,?_⟩
    rw [show 64-m = 64-(m+2)+2 by omega, show 64-(m+1) = 64-(m+2)+1 by omega]
    exact identity _
  · rw [left 60 (by decide),left 61 (by decide),left 62 (by decide),
        left 63 (by decide),left 64 (by decide)]
    exact ⟨rfl,rfl,rfl,rfl,rfl,by simp⟩

/-- 〈概率与内容度量〉表一。当前概率按表中的整百分数近似值记。 -/
structure Forecast where
  lower : Nat
  upper : Nat
  percent : Nat

def h₁ : Forecast := ⟨70,71,4⟩
def h₂ : Forecast := ⟨69,72,12⟩
def h₃ : Forecast := ⟨86,87,1⟩
def h₄ : Forecast := ⟨84,89,5⟩
def width (h : Forecast) := h.upper - h.lower

theorem weather :
    (width h₂ < width h₄ ∧ h₂.percent > h₄.percent) ∧
    (width h₁ = width h₃ ∧ h₁.percent > h₃.percent) ∧
    (width h₃ < width h₂ ∧ h₃.percent * width h₂ < h₂.percent * width h₃) ∧
    (h₁.percent < h₄.percent ∧ h₄.percent * width h₁ < h₁.percent * width h₄) := by
  decide

/-- 外部积分把表一的四项和表二的首项夹在有理端点之间。
    以一百万乘 u 为公分母，允许范围中的任意有理近似。 -/
theorem rounding (u a b c d e : Nat) (pos : 0 < u)
    (first : 39827*u ≤ a ∧ a ≤ 39828*u) (second : 119087*u ≤ b ∧ b ≤ 119088*u)
    (third : 10233*u ≤ c ∧ c ≤ 10234*u) (fourth : 52040*u ≤ d ∧ d ≤ 52041*u)
    (thirteen : 483783*u ≤ e ∧ e ≤ 483784*u) :
    c < a ∧ a < d ∧ d < b ∧ 3*c < b ∧ d < 5*a ∧ 3*d < 5*b ∧ 2*e < 1000000*u := by
  omega

/-- 表二约定，区间宽度为奇数时把多出的一度放在右边。 -/
def window (w : Nat) : Int × Int :=
  (70 - Int.ofNat (w / 2), 70 + Int.ofNat ((w+1)/2))

theorem nested (u v : Nat) (order : u ≤ v) :
    (window u).2 - (window u).1 = (u : Int) ∧
    (window v).1 ≤ (window u).1 ∧ (window u).2 ≤ (window v).2 ∧
    ((0 ≤ (window v).1 ∧ (window v).2 ≤ 100) ↔ v ≤ 60) := by
  unfold window
  dsimp
  omega

/-- 表二。以整度为端点的区间，采用关于七十度对称、离中心越远
    单位区间概率越低的分布。距离用各单位区间中点到 70 的距离的两倍。
    只抽取所需的加法与次序性质。 -/
structure Temperature (V : Type) where
  mass : Int → Int → V
  add : V → V → V
  less : V → V → Prop
  irrefl : ∀ a, ¬ less a a
  trans : ∀ a b c, less a b → less b c → less a c
  comm : ∀ a b, add a b = add b a
  strict : ∀ a b c, less a b → less (add a c) (add b c)
  split : ∀ i j k, i ≤ j → j ≤ k → mass i k = add (mass i j) (mass j k)
  mirror : ∀ i j, mass i j = mass (140-j) (140-i)
  peak : ∀ i j : Int, (2*j+1-140).natAbs < (2*i+1-140).natAbs →
    less (mass i (i+1)) (mass j (j+1))

/-- 同宽时按现有概率择取。 -/
def best {V : Type} (t : Temperature V) (w l : Int) :=
  ∀ j, ¬ t.less (t.mass l (l+w)) (t.mass j (j+w))

theorem pairOfChoices {V : Type} (t : Temperature V) (w : Nat) (positive : 0 < w) :
    (∀ l, best t (w:Int) l ↔
      l = (window w).1 ∨ (w%2 = 1 ∧ l = (window w).1-1)) ∧
    (w%2 = 1 → t.mass (window w).1 (window w).2 =
      t.mass ((window w).1-1) ((window w).2-1)) := by
  let a := (window w).1
  let f := fun l => t.mass l (l+(w:Int))
  have edge : (window w).2 = a+w := by
    have len := (nested w w (Nat.le_refl w)).1
    omega
  have centre : 2*a+(w:Int) = 140+((w%2 : Nat):Int) := by
    change 2*(70-((w/2:Nat):Int))+(w:Int) = 140+((w%2:Nat):Int)
    omega
  have reflect : ∀ l, f l = f (140-l-w) := by
    intro l
    simp only [f]
    rw [t.mirror l (l+w),show 140-(l+(w:Int)) = 140-l-w by omega,
        show 140-l-(w:Int)+w = 140-l by omega]
  let b := 140-a-w
  have tied : f a = f b := reflect a
  have step : ∀ l, l < b → t.less (f l) (f (l+1)) := by
    intro l left
    have gain := t.peak l (l+w) (by simp only [b] at left; omega)
    simp only [f]
    rw [show l+1+(w:Int) = l+w+1 by omega,t.split l (l+1) (l+w) (by omega) (by omega),
        t.split (l+1) (l+w) (l+w+1) (by omega) (by omega),t.comm (t.mass (l+1) (l+w))]
    exact t.strict _ _ _ gain
  have up : ∀ n : Nat, ∀ l, l+(n:Int)+1 = b → t.less (f l) (f b) := by
    intro n
    induction n with
    | zero =>
      intro l eq
      rw [show b = l+1 by omega]
      exact step l (by omega)
    | succ n ih =>
      intro l eq
      exact t.trans _ _ _ (step l (by omega)) (ih (l+1) (by omega))
  have left : ∀ l, l < b → t.less (f l) (f b) :=
    fun l h => up (b-l-1).toNat l (by rw [Int.toNat_of_nonneg (by omega)]; omega)
  have rest : ∀ l, l ≠ a → l ≠ b → t.less (f l) (f a) := by
    intro l la lb
    rw [tied]
    by_cases low : l < b
    · exact left l low
    · rw [reflect l]
      apply left
      simp only [b] at *
      omega
  have maxA : best t (w:Int) a := by
    intro l
    change ¬ t.less (f a) (f l)
    by_cases ha : l=a
    · rw [ha]; exact t.irrefl _
    by_cases hb : l=b
    · rw [hb,← tied]; exact t.irrefl _
    exact fun h => t.irrefl _ (t.trans _ _ _ h (rest l ha hb))
  constructor
  · intro l
    have choice : l=a ∨ l=b ↔
        l = (window w).1 ∨ (w%2 = 1 ∧ l = (window w).1-1) := by
      change l=a ∨ l=b ↔ l=a ∨ (w%2 = 1 ∧ l=a-1)
      simp only [b]
      omega
    rw [← choice]
    constructor
    · intro opt
      by_cases ha : l=a
      · exact .inl ha
      by_cases hb : l=b
      · exact .inr hb
      exact False.elim (opt a (rest l ha hb))
    · rintro (rfl|rfl)
      · exact maxA
      · intro j
        change ¬ t.less (f b) (f j)
        rw [← tied]
        exact maxA j
  · intro odd
    have eq : b = a - 1 := by simp only [b]; omega
    rw [edge]
    change t.mass a (a+w) = t.mass (a-1) (a+w-1)
    rw [show a+(w:Int)-1 = a-1+w by omega,← eq]
    exact tied

/-- 第 258 页火险例。w、v 为同分母下火灾与未失火的概率分子。
    a、b 为投保时两结果的效用，c、d 为不投保时两结果的效用。 -/
theorem fireCover (w v : Nat) (a b c d : Int) :
    (w:Int)*a + (v:Int)*b > (w:Int)*c + (v:Int)*d ↔
    (w:Int)*(a-c) > (v:Int)*(d-b) := by
  rw [Int.mul_sub,Int.mul_sub]
  omega

/-- 〈归纳逻辑的目的〉(1)、(15)。states 把互斥、穷尽的状态各列一次。
    权重和效用各用共同单位表示，比较期望时约去的因子对所有行动相同。 -/
def expectation {S : Type} (utility weight : S → Int) : List S → Int
  | [] => 0
  | s :: ss => utility s * weight s + expectation utility weight ss

def actValue {W A S : Type} (states : List S) (utility : A → S → Int)
    (cred : S → (W → Prop) → Int) (knowledge : W → Prop) (a : A) :=
  expectation (utility a) (fun s => cred s knowledge) states

def assumingAct {W A : Type} (knowledge : W → Prop) (act : A → W → Prop) (a : A) (w : W) :=
  knowledge w ∧ act a w

/-- R3(b)。p 和 q 分别以同一分母记下更新前后的概率分子。
    旧分母在条件化时约去，新的公分母为 d。 -/
def update {W : Type} (p q : (W → Prop) → Nat) (d : Nat) (e : W → Prop) :=
  0 < p e ∧ 0 < d ∧ ∀ h, q h * p e = p (fun w => e w ∧ h w) * d

/-- 文末 (18) 取下雨概率为 0.8。按第 4 页给出的下注办法，
    X 出 u，对方出 v，下雨时 X 净得 v，否则净失 u。 -/
inductive Morning where
  | rain | dry

def bet (u v : Nat) : Morning → Int
  | .rain => v
  | .dry => -(u:Int)

def forecastWeight : Morning → Int
  | .rain => 4
  | .dry => 1

theorem conditionalAct {W A S : Type} (states : List S) (utility : A → S → Int)
    (cred : S → (W → Prop) → Int) (knowledge : W → Prop) (act : A → W → Prop) :
    (∀ p q r d f (e g : W → Prop), update p q d e → update q r f g →
      update p r f (fun w => e w ∧ g w)) ∧
    (∀ a, actValue states utility cred (assumingAct knowledge act a) a -
      actValue states utility cred knowledge a =
      expectation (utility a) (fun s => cred s (assumingAct knowledge act a) - cred s knowledge) states) ∧
    ((∀ a s, s ∈ states → cred s (assumingAct knowledge act a) = cred s knowledge) →
      ∀ a, (∀ b, actValue states utility cred (assumingAct knowledge act b) b ≤
        actValue states utility cred (assumingAct knowledge act a) a) ↔
        ∀ b, actValue states utility cred knowledge b ≤ actValue states utility cred knowledge a) ∧
    (∀ u v : Nat, 0 < v → 0 < u+v ∧
      (0 ≤ expectation (bet u v) forecastWeight [.rain,.dry] ↔ u ≤ 4*v) ∧
      (u ≤ 4*v ↔ 5*u ≤ 4*(u+v))) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro p q r d f e g ⟨before,denom,pq⟩ ⟨after,denom',qr⟩
    refine ⟨?_,denom',?_⟩
    · have pos := Nat.mul_pos after before
      rw [pq g] at pos
      apply Nat.pos_of_ne_zero
      intro zero
      rw [zero,Nat.zero_mul] at pos
      exact Nat.lt_irrefl _ pos
    · intro h
      have eq : (fun w => (e w ∧ g w) ∧ h w) = (fun w => e w ∧ g w ∧ h w) :=
        funext (fun _ => propext and_assoc)
      apply Nat.eq_of_mul_eq_mul_right denom
      rw [Nat.mul_assoc,←pq g,←Nat.mul_assoc,qr,Nat.mul_right_comm, pq,eq]
      ac_rfl
  · intro a
    unfold actValue
    induction states with
    | nil => rfl
    | cons s ss ih =>
      simp only [expectation,Int.mul_sub]
      omega
  · intro unchanged
    have equal : ∀ a, actValue states utility cred (assumingAct knowledge act a) a =
        actValue states utility cred knowledge a := by
      intro a
      unfold actValue
      induction states with
      | nil => rfl
      | cons s ss ih =>
        simp only [expectation,unchanged a s (.head _),ih (fun b t ht => unchanged b t (.tail s ht))]
    intro a
    simp only [equal]
  · intro u v positive
    simp only [expectation,bet,forecastWeight]
    omega

/-- 报告 T5-1、T5-2。只需 R5-1 的单调性及数值次序的反对称性。 -/
theorem differentClaims {W S V : Type} (holds : S → W → Prop)
    (amount : S → V) (le : V → V → Prop)
    (antisym : ∀ x y, le x y → le y x → x = y)
    (monotone : ∀ i j, (∀ w, excludes (holds j) w → excludes (holds i) w) →
      le (amount j) (amount i)) :
    (∀ i j, (∀ w, excludes (holds i) w ↔ excludes (holds j) w) → amount i = amount j) ∧
    (∀ i, (∀ w, ¬ holds i w) → ∀ j, le (amount j) (amount i)) := by
  constructor
  · intro i j same
    exact antisym _ _ (monotone j i (fun w => (same w).mp))
      (monotone i j (fun w => (same w).mpr))
  · intro i impossible j
    exact monotone i j ((stronger _ _).mp fun w h => False.elim (impossible w h))

end Read.Carnap

namespace Scope.Carnap
open Read.Carnap

/-- 把虚拟构造「至少占其中一圈的一半」在以较小圈计算时收紧为「超过一半」。 -/
theorem altered_smallerSide : ¬ (
    ∀ (c a b : Nat), (0 < c ∧ c < a ∧ c < b) → (((2*c ≥ a ∨ 2*c ≥ b) ↔ 2*c > min a b) ∧ (((2*c ≥ a ∨ 2*c ≥ b) ∧ (2*c ≥ a → c = a)) ↔ b ≤ 2*c ∧ 2*c < a) ∧ (((2*c > a → c = a) ∧ ¬ (2*c ≥ a → c = a)) ↔ 2*c = a))) := by
  intro h
  have split := (h 1 2 2 (by decide)).1.mp (Or.inl (by decide))
  exact (by decide : ¬ (2*1 > min (2 : Nat) 2)) split

/-- 把对理论词的存在量化改成全称量化，要求每一种理论解释都满足公设。 -/
theorem altered_project : ¬ (
    ∀ {B F : Type} (theory : B → F → Prop) (q : B → Prop), (∀ b f, theory b f → q b) ↔ ∀ b, (∀ f, theory b f) → q b) := by
  intro h
  have eq := h (fun (observation : Prop) (value : Nat) => value = 5 → observation)
    (fun observation => observation)
  have forces := eq.mpr (fun _ all => all 5 rfl)
  exact forces False 4 (fun bad => (by decide : (4 : Nat) ≠ 5) bad)

end Scope.Carnap
