namespace Recheck.BrandomStudy

/- 〈莱布尼茨与知觉的程度〉第 468–470 页。G 表示产生，C x 表示从知觉 x
   能推出的内容。每次发展须兼有产生和内容包含。 -/
def Develop {P F : Type} (G : P → P → Prop) (C : P → F → Prop) (x y : P) :=
  G x y ∧ ∀ f, C x f → C y f

/-- 对每一种表达范围，发展关系都可传递，恰好需要产生关系可传递。
    反向把所有表达范围取成同一个非空集合，只查来历。 -/
theorem developmentLaw {P : Type} (G : P → P → Prop) :
    (∀ x y z, G x y → G y z → G x z) ↔
    ∀ {F : Type} (C : P → F → Prop) x y z, Develop G C x y → Develop G C y z →
      Develop G C x z := by
  constructor
  · exact fun h _ C x y z a b =>
      ⟨h x y z a.1 b.1,fun f hf => b.2 f (a.2 f hf)⟩
  · intro h x y z a b
    exact (h (F := Unit) (fun _ _ => True) x y z ⟨a,fun _ => id⟩ ⟨b,fun _ => id⟩).1

/-- 让有同一来历的知觉按代编号。一项细节在中间 n+1 代中始终未能辨出，
    到第 n+2 代方才重现。每一代都还保留另一项内容。 -/
theorem lateNotice (n : Nat) :
    ∃ C : Nat → Bool → Prop, (∀ i, C i false) ∧
      (∀ k, 0 < k → k < n + 2 → ¬Develop Nat.lt C 0 k) ∧
      Develop Nat.lt C 0 (n + 2) := by
  refine ⟨fun i f => f = false ∨ i = 0 ∨ n + 2 ≤ i,fun _ => Or.inl rfl,?_,?_⟩
  · intro k start stop h
    have detail := h.2 true (Or.inr (Or.inl rfl))
    simp only [Bool.true_eq_false, false_or] at detail
    omega
  · exact ⟨by change 0 < n + 2; omega,fun _ _ => Or.inr (Or.inr (Nat.le_refl _))⟩

/-- 另让每代各有自己才有的一项。产生仍可传递，首项却始终没有发展。 -/
theorem noReturn :
    ∃ C : Nat → Nat → Prop, (∀ i, C i i) ∧ ∀ i j, ¬Develop Nat.lt C i j := by
  refine ⟨fun i f => i = f,fun _ => rfl,?_⟩
  intro i j h
  exact (Nat.ne_of_lt h.1) (h.2 i rfl).symm

/- 《使之明晰》第三章第 189–194 页。X 限于原先承认的条目。
   S 是一组固定的前提集，每一套都足以带来目标承诺。K 是改口后保留的条目。
   点出某个 S 项仍然凑得齐，表示目标仍要记在说话人名下。 -/
abbrev Family (X : Type) := (X → Prop) → Prop
variable {X : Type}

def Owed (S : Family X) (K : X → Prop) : Prop :=
  ∃ A, S A ∧ ∀ q, A q → K q

def Withdrawn (S : Family X) (K : X → Prop) : Prop := ¬Owed S K

theorem allSupports (S : Family X) (K : X → Prop) :
    Withdrawn S K ↔ ∀ A, S A → ∃ q, A q ∧ ¬K q := by
  constructor
  · intro ok A h
    apply Classical.byContradiction
    intro none
    apply ok
    refine ⟨A,h,?_⟩
    intro q hq
    exact Classical.byContradiction fun absent => none ⟨q,hq,absent⟩
  · rintro each ⟨A,h,kept⟩
    obtain ⟨q,hq,n⟩ := each A h
    exact n (kept q hq)

def Greatest (S : Family X) (K : X → Prop) :=
  Withdrawn S K ∧ ∀ H, Withdrawn S H → ∀ q, H q → K q

/-- 各次成功撤回所能保留的条目，何时可以一次全保留？
    当且仅当每套前提中都含有一条单独就使目标成立的条目。 -/
theorem greatestCriterion (S : Family X) :
    (∃ K, Greatest S K) ↔
    ∀ A, S A → ∃ q, A q ∧ Owed S (fun t => t = q) := by
  constructor
  · rintro ⟨K,h,largest⟩ A a
    obtain ⟨q,hq,n⟩ := (allSupports S K).mp h A a
    exact ⟨q,hq,Classical.byContradiction fun ok =>
      n (largest (fun t => t = q) ok q rfl)⟩
  · intro every
    refine ⟨fun q => ¬Owed S (fun t => t = q),?_,?_⟩
    · apply (allSupports ..).mpr
      intro A a
      obtain ⟨q,hq,alone⟩ := every A a
      exact ⟨q,hq,fun no => no alone⟩
    · rintro H h q k ⟨A,a,single⟩
      exact h ⟨A,a,fun t ht => (single t ht).symm ▸ k⟩

/- 延伸第 194 页的城市例。另加哈里斯堡，将两段方位合用作为第三条来路。 -/
inductive Entry where | east | west | firstLeg | lastLeg
  deriving DecidableEq
open Entry

def citySupports : Family Entry := fun A =>
  A = (fun q => q = east) ∨ A = (fun q => q = west) ∨
  A = (fun q => q = firstLeg ∨ q = lastLeg)

theorem cityTest (K : Entry → Prop) :
    Withdrawn citySupports K ↔ ¬K east ∧ ¬K west ∧ ¬(K firstLeg ∧ K lastLeg) := by
  constructor
  · intro ok
    refine ⟨fun h => ok ⟨_,Or.inl rfl,?_⟩,fun h => ok ⟨_,Or.inr (Or.inl rfl),?_⟩,?_⟩
    · rintro _ rfl
      exact h
    · rintro _ rfl
      exact h
    · rintro ⟨a,b⟩
      apply ok
      refine ⟨_,Or.inr (Or.inr rfl),?_⟩
      rintro _ (rfl|rfl)
      · exact a
      · exact b
  · rintro ⟨e,w,legs⟩ ⟨A,h,kept⟩
    rcases h with rfl|rfl|rfl
    · exact e (kept _ rfl)
    · exact w (kept _ rfl)
    · exact legs ⟨kept _ (Or.inl rfl),kept _ (Or.inr rfl)⟩

theorem noGreatest : ¬∃ K, Greatest citySupports K := by
  rintro ⟨K,h,largest⟩
  have f : Withdrawn citySupports (fun q => q = firstLeg) := (cityTest _).mpr (by decide)
  have l : Withdrawn citySupports (fun q => q = lastLeg) := (cityTest _).mpr (by decide)
  exact ((cityTest K).mp h).2.2 ⟨largest _ f _ rfl,largest _ l _ rfl⟩

/- 《在说与做之间》附录一第 141–142 页。右边为空，检验集不受限制。 -/
def EmptyRight (inc : Family X) (A : X → Prop) :=
  ∀ Z : X → Prop, inc (fun q => Z q ∨ A q)

/-- 第 142 页括号中的等价式若对任意前提集成立，它本身就蕴涵普遍持续性。 -/
theorem emptyRightLaw (inc : Family X) :
    (∀ A, EmptyRight inc A ↔ inc A) ↔
    ∀ A B, (∀ q, A q → B q) → inc A → inc B := by
  constructor
  · intro h A B sub bad
    have same : (fun q => B q ∨ A q) = B :=
      funext fun q => propext ⟨fun d => d.elim id (sub q), Or.inl⟩
    exact same ▸ ((h A).mpr bad B)
  · intro up A
    constructor
    · intro test
      exact up _ A (fun _ d => d.elim id id) (test A)
    · exact fun bad Z => up A _ (fun _ d => Or.inr d) bad

/-- 一个方向的有限见证条件即便配上有限持续性也还不够。
    仅当集合有界并且含 0 时判作不融贯。 -/
def Bounded (A : Nat → Prop) := ∃ n, ∀ i, A i → i ≤ n
def limited (A : Nat → Prop) := Bounded A ∧ A 0

theorem finiteWitnessAlone :
    (∀ A B, Bounded A → Bounded B → (∀ q, A q → B q) → limited A → limited B) ∧
    (∀ A, limited A → ∃ Y, Bounded Y ∧ (∀ i, Y i → A i) ∧ limited Y) ∧
    limited (fun q => q = 0) ∧ ¬EmptyRight limited (fun q => q = 0) := by
  refine ⟨fun _ _ _ fin sub h => ⟨fin,sub 0 h.2⟩,
    fun A h => ⟨A,h.1,fun _ => id,h⟩,⟨⟨0,by rintro _ rfl; exact Nat.le_refl _⟩,rfl⟩,?_⟩
  intro h
  obtain ⟨n,b⟩ := (h (fun _ => True)).1
  exact Nat.not_succ_le_self n (b (n+1) (Or.inl trivial))

/- 《逻辑的理由，理由的逻辑》第五章第 244 页。固定赋值，L 是前提所需的状态，
   R 是结论可接受的状态。只问一个项目能否从所有相应位置删去。 -/
def Good (L R Γ Δ : X → Prop) :=
  (∀ q, Γ q → L q) → ∃ q, Δ q ∧ R q

def WithItem (Γ : X → Prop) (a q : X) := Γ q ∨ q = a

theorem deletion (L R : X → Prop) (a : X) :
    ((∀ Γ Δ, Good L R Γ (WithItem Δ a) → Good L R Γ Δ) ↔ ¬R a) ∧
    ((∀ Γ Δ, Good L R (WithItem Γ a) Δ → Good L R Γ Δ) ↔ L a) := by
  let empty : X → Prop := fun _ => False
  have fails : ¬Good L R empty empty := by
    intro h
    obtain ⟨_,no,_⟩ := h (fun _ e => False.elim e)
    exact no
  constructor
  · constructor
    · exact fun drop ra => fails (drop empty empty (fun _ => ⟨a,Or.inr rfl,ra⟩))
    · intro no Γ Δ h ok
      obtain ⟨q,hq,rq⟩ := h ok
      exact ⟨q,hq.resolve_right (fun eq => no (eq ▸ rq)),rq⟩
  · constructor
    · intro drop
      exact Classical.byContradiction fun n =>
        fails (drop empty empty (fun h => False.elim (n (h a (Or.inr rfl)))))
    · intro la Γ Δ h ok
      apply h
      rintro q (hq|rfl)
      · exact ok q hq
      · exact la

/- 先依原有的 roles 允许切的两步各有自己的前提和结论背景。 -/
def CutAt (L R : X → Prop) (a : X) :=
  ∀ Γ Δ Θ Φ, Good L R Γ (WithItem Δ a) → Good L R (WithItem Θ a) Φ →
    Good L R (fun q => Γ q ∨ Θ q) (fun q => Δ q ∨ Φ q)

/-- 固定一份赋值。一个结论若能通过右侧标准，就得能在下一步当合格前提。 -/
theorem cutCriterion (L R : X → Prop) (a : X) :
    CutAt L R a ↔ (R a → L a) := by
  constructor
  · intro cut ra
    apply Classical.byContradiction
    intro nla
    let e : X → Prop := fun _ => False
    have f : Good L R e (WithItem e a) := fun _ => ⟨a,Or.inr rfl,ra⟩
    have g : Good L R (WithItem e a) e := fun h => False.elim (nla (h _ (Or.inr rfl)))
    obtain ⟨_,absurd,_⟩ := cut e e e e f g (fun _ h => False.elim (h.elim id id))
    exact absurd.elim id id
  · intro rl Γ Δ Θ Φ first second ok
    obtain ⟨q,hq,rq⟩ := first (fun t ht => ok t (Or.inl ht))
    rcases hq with hq | rfl
    · exact ⟨q,Or.inl hq,rq⟩
    · have good : ∀ t, WithItem Θ q t → L t := by
        rintro t (ht|rfl)
        · exact ok t (Or.inr ht)
        · exact rl rq
      obtain ⟨t,ht,rt⟩ := second good
      exact ⟨t,Or.inr ht,rt⟩

/-- 矛盾式 c、排中式 d 只须满足它们在各自位置上的取值条件。
    强克莱尼表配严格至宽容后承符合这两个条件。 -/
theorem cutAndDeletion (L R : X → Prop) (a c d : X)
    (conj : R c ↔ R a ∧ ¬L a) (disj : L d ↔ L a ∨ ¬R a) :
    (CutAt L R a ↔ ∀ Γ Δ, Good L R Γ (WithItem Δ c) → Good L R Γ Δ) ∧
    (CutAt L R a ↔ ∀ Γ Δ, Good L R (WithItem Γ d) Δ → Good L R Γ Δ) := by
  rw [cutCriterion, (deletion L R c).1, (deletion L R d).2, conj, disj]
  constructor
  · constructor
    · exact fun h bad => bad.2 (h bad.1)
    · exact fun h r => Classical.byContradiction fun n => h ⟨r,n⟩
  · constructor
    · intro h
      exact (Classical.em (R a)).imp h id
    · exact fun h r => h.resolve_right (fun n => n r)

/-- 第 239、244 页所用的切，两次添加都从同一候选推论出发。
    在固定赋值的 Good 检验下，两种切条件相同。 -/
def CommonCut (L R : X → Prop) (a : X) :=
  ∀ Γ Δ, Good L R Γ (WithItem Δ a) → Good L R (WithItem Γ a) Δ → Good L R Γ Δ

theorem sameBackground (L R : X → Prop) (a : X) :
    CommonCut L R a ↔ CutAt L R a := by
  constructor
  · intro cut
    apply (cutCriterion ..).mpr
    intro ra
    apply Classical.byContradiction
    intro nla
    let e : X → Prop := fun _ => False
    have f : Good L R e (WithItem e a) := fun _ => ⟨a,Or.inr rfl,ra⟩
    have g : Good L R (WithItem e a) e := fun h => False.elim (nla (h _ (Or.inr rfl)))
    obtain ⟨_,absurd,_⟩ := cut e e f g (fun _ h => False.elim h)
    exact absurd
  · intro mix Γ Δ f g ok
    obtain ⟨q,hq,rq⟩ := mix Γ Δ Γ Δ f g (fun t h => ok t (h.elim id id))
    exact ⟨q,hq.elim id id,rq⟩

end Recheck.BrandomStudy
