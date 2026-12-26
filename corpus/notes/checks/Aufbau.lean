import PhilosophyLean.LanguageConstruction

/-!
# 《世界的逻辑构造》§§81、88、112、114、119、121、155

逐处读法和页图见 ../Aufbau.md。这里沿用原库里的圈、质类、相似链及六点例。
-/

namespace Recheck.Aufbau

open PhilosophyLean.Aufbau PhilosophyLean.AufbauObjects PhilosophyLean.AufbauBasis

variable {E : Type} {r : Rel E} {c : Census E} {m : Threshold}

/-- §112 排除外项。a 是圈必须包含的类，z 是据以判断外项的类。
两者在 §112 相同，§119 式 (3) 末段却仍写 α ⊂ δ。 -/
def excludes (r : Rel E) (a z : ClassOf E) :=
  ∀ x, ¬ z x → ∃ d, Circle r d ∧ Included a d ∧ ¬ d x

/-- 连一个圈都未覆盖 a 时，右端对每个 x 都空真。 -/
theorem intersectionCriterion (a : ClassOf E) :
    excludes r a a ↔
      ∀ x, a x ↔ ∀ d, Circle r d → Included a d → d x := by
  constructor
  · intro h x
    refine ⟨fun hx _ _ i => i x hx, ?_⟩
    intro u
    apply Classical.byContradiction
    intro n
    obtain ⟨d,hd,i,v⟩ := h x n
    exact v (u d hd i)
  · intro h x n
    apply Classical.byContradiction
    intro no
    apply n
    apply (h x).mpr
    intro d hd i
    exact Classical.byContradiction (fun v => no ⟨d,hd,i,v⟩)

/-- 若原本能从 a 逐点排除外项，用 a 去排除 z 之外的项，恰好要求 a 包含于 z。 -/
theorem mixedExclusion (a z : ClassOf E) (ha : excludes r a a) :
    excludes r a z ↔ Included a z := by
  constructor
  · intro h x hx
    apply Classical.byContradiction
    intro n
    obtain ⟨d,_,i,v⟩ := h x n
    exact v (i x hx)
  · exact fun i x n => ha x (fun hx => n (i x hx))

/-- 把 §112 的前件和末项分开，暂不加入原库 Quality 另加的非空和覆盖。 -/
def checkWith (m : Threshold) (c : Census E) (r : Rel E) (a z : ClassOf E) :=
  (∀ g, Circle r g → significant m c z g → Included z g) ∧ excludes r a z

theorem localBinding (a : ClassOf E) :
    checkWith m c r a a ↔ QualityTest m c r a :=
  ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.intact,h.separate⟩⟩

/-- 式 (3)、(5) 把 a 和 b 都代入候选类 ζ，圈 δ 须包含的仍是 a。
相似检验按 §114 取所有交叉对。 -/
def printed (m : Threshold) (c : Census E) (r : Rel E) (a b : ClassOf E) :=
  checkWith m c r a a ∧ checkWith m c r a b ∧
    ∀ x y, a x → b y → r x y

theorem printedTest (a b : ClassOf E) :
    printed m c r a b ↔ QualityTest m c r a ∧
      (∀ g, Circle r g → significant m c b g → Included b g) ∧
      Included a b ∧ (∀ x y, a x → b y → r x y) := by
  constructor
  · rintro ⟨h,⟨i,x⟩,t⟩
    exact ⟨(localBinding _).mp h, i, (mixedExclusion a b h.2).mp x, t⟩
  · rintro ⟨h,i,x,t⟩
    exact ⟨(localBinding _).mpr h, ⟨i,(mixedExclusion a b h.separate).mpr x⟩, t⟩

def asPrinted (a b : Quality m c r) := printed m c r a.members b.members

/-- 在已有质类上，依印字得到包含。覆盖由 b 自身提供。 -/
theorem printedOnQualities (a b : Quality m c r) :
    asPrinted a b ↔ Included a.members b.members := by
  rw [asPrinted,printedTest]
  exact ⟨fun h => h.2.2.1,fun i => ⟨a.test,b.test.intact,i,
    fun x y hx hy => qualityReflexive b x y (i x hx) hy⟩⟩

/-- §115 中取链也无法恢复原来的无向联系。 -/
theorem printedChain (a b : Quality m c r) :
    Chain asPrinted a b ↔ Included a.members b.members := by
  constructor
  · intro h
    induction h with
    | one e => exact (printedOnQualities _ _).mp e
    | join _ _ u v => exact fun x h => v x (u x h)
  · exact fun h => .one ((printedOnQualities _ _).mpr h)

/-- 只要保持 α、β 代入时的局部约束，两次检查各随自己的候选类，
就逐对得到主库的 Aq。 -/
theorem restored (a b : Quality m c r) :
    (checkWith m c r a.members a.members ∧ checkWith m c r b.members b.members ∧
      (∀ x y, a.members x → b.members y → r x y)) ↔ Aq a b :=
  ⟨fun h => h.2.2, fun h => ⟨(localBinding _).mpr a.test,(localBinding _).mpr b.test,h⟩⟩

/-- 六点例。左圈与交集按 §114 相似，按印字只从交集走得到左圈。
证据在两种半数门槛下都成立。 -/
theorem asymmetricReading (mode : Threshold) :
    ∃ left core : Sample mode, left.members = leftSet ∧ core.members = coreSet ∧
      Aq left core ∧ Aq core left ∧
      asPrinted core left ∧ ¬ Chain asPrinted left core := by
  obtain ⟨left,_,core,l,_,d⟩ := sampleClasses mode
  have sub : Included core.members left.members := by
    rw [l,d]
    exact nestedTests.2.2.2.1
  have n : ¬ Included left.members core.members := by
    rw [l,d]
    exact nestedTests.2.2.2.2
  exact ⟨left,core,l,d,fun x y hx hy => qualityReflexive left x y hx (sub y hy),
    fun x y hx hy => qualityReflexive left x y (sub x hx) hy,
    (printedOnQualities _ _).mpr sub, fun h => n ((printedChain _ _).mp h)⟩
/-! §88 的 Fre 圈与所求位置类。先在有限域中证明每对 Fre 项都能收入一个圈。 -/

variable {A T S : Type}

/-- 用清单每次试加一点。被拒的点在以后的扩张里仍然进不来。 -/
theorem enlarge (p : Rel A) (sym : ∀ x y, p x y → p y x)
    (refl : ∀ x, p x x) (xs : List A) (a : ClassOf A) (ha : clique p a) :
    ∃ b, Included a b ∧ clique p b ∧
      ∀ x, x ∈ xs → (∀ y, b y → p x y) → b x := by
  induction xs generalizing a with
  | nil => exact ⟨a,fun _ h => h,ha,fun _ h => False.elim (List.not_mem_nil _ h)⟩
  | cons x xs ih =>
    by_cases add : ∀ y, a y → p x y
    · let a' := fun y => a y ∨ y = x
      have full : clique p a' := by
        intro u v hu hv
        rcases hu with hu|rfl <;> rcases hv with hv|rfl
        · exact ha u v hu hv
        · exact sym _ _ (add u hu)
        · exact add _ hv
        · exact refl _
      obtain ⟨b,i,l,h⟩ := ih a' full
      refine ⟨b,fun y u => i y (Or.inl u),l,?_⟩
      intro y mem fit
      rcases List.mem_cons.mp mem with rfl|q
      · exact i _ (Or.inr rfl)
      · exact h y q fit
    · obtain ⟨b,i,l,h⟩ := ih a ha
      refine ⟨b,i,l,?_⟩
      intro y mem fit
      rcases List.mem_cons.mp mem with rfl|q
      · exact False.elim (add (fun v t => fit v (i v t)))
      · exact h y q fit

theorem pairInCircle (xs : List A) (all : ∀ x, x ∈ xs) (seen : A → T → Prop)
    (x y : A) (pair : SeparateOrSame seen x y) :
    ∃ k, Circle (SeparateOrSame seen) k ∧ k x ∧ k y := by
  have sym : ∀ a b, SeparateOrSame seen a b → SeparateOrSame seen b a := by
    rintro a b (h|h)
    · exact Or.inl h.symm
    · exact Or.inr (fun t u v => h t v u)
  have init : clique (SeparateOrSame seen) (fun u => u = x ∨ u = y) := by
    rintro u v (rfl|rfl) (rfl|rfl)
    · exact Or.inl rfl
    · exact pair
    · exact sym _ _ pair
    · exact Or.inl rfl
  obtain ⟨k,i,h,d⟩ := enlarge _ sym (fun _ => Or.inl rfl) xs _ init
  exact ⟨k,⟨h,fun u => d u (all u)⟩,i x (Or.inl rfl),i y (Or.inr rfl)⟩

/-- loc 表示待认回的实际位置。每个 Fre 圈各项在同一位置，恰好要求
不同位置的每对质至少一次共现。此处未要求同位互斥。 -/
theorem circlesWithinPlaces (xs : List A) (all : ∀ x, x ∈ xs)
    (seen : A → T → Prop) (loc : A → S) :
    (∀ k, Circle (SeparateOrSame seen) k → ∀ a b, k a → k b → loc a = loc b) ↔
    (∀ a b, loc a ≠ loc b → ∃ t, seen a t ∧ seen b t) := by
  constructor
  · intro h a b n
    apply Classical.byContradiction
    intro no
    obtain ⟨k,r,u,v⟩ := pairInCircle xs all seen a b (Or.inr (fun t x y => no ⟨t,x,y⟩))
    exact n (h k r a b u v)
  · intro h k r a b u v
    rcases r.paired _ _ u v with eq|apart
    · exact congrArg loc eq
    · apply Classical.byContradiction
      intro n
      obtain ⟨t,x,y⟩ := h a b n
      exact apart t x y

/-- 同位异质互斥时，只要一个圈完全落在一个位置内，圈就已占满那个类。 -/
theorem noProperSubcircle (seen : A → T → Prop) (loc : A → S)
    (excl : ∀ x y, loc x = loc y → SeparateOrSame seen x y)
    (k : ClassOf A) (h : Circle (SeparateOrSame seen) k) (s : S)
    (sub : ∀ x, k x → loc x = s) : ∀ x, k x ↔ loc x = s := by
  intro x
  exact ⟨sub x,fun hx => h.closed x (fun y hy => excl _ _ (hx.trans (sub y hy).symm))⟩

/-- 中间项和 false 同位，true 在另一处。三个质都实际出现过。
前一位置一直有质出现，后一位置允许误纳中间项。 -/
def seatOf (x : Option Bool) : Bool := x.getD false

theorem mixedCircle :
    (∀ a, ∃ t, observed a t) ∧
    (∀ a b, seatOf a = seatOf b → SeparateOrSame observed a b) ∧
    (∀ t, ∃ a, seatOf a = false ∧ observed a t) ∧
    (∃ k, Circle (SeparateOrSame observed) k ∧ k none ∧ k (some true) ∧
      seatOf none ≠ seatOf (some true)) ∧
    ¬ (∃ p : Place (SeparateOrSame observed), AtPlace p none) := by
  refine ⟨ambiguousSeat.1,?_,?_,?_,ambiguousSeat.2.2⟩
  · rw [observationGraph]
    rintro (_|a) (_|b) <;> simp [seatOf,harmony]
  · intro t
    cases t
    · exact ⟨some false,rfl,rfl⟩
    · exact ⟨none,rfl,rfl⟩
  · rw [observationGraph]
    exact ⟨fun x => x = none ∨ x = some true,
      (chordCircles true _).mpr ⟨true,fun _ => Iff.rfl⟩,
      Or.inl rfl,Or.inr rfl,Bool.false_ne_true⟩

/-- §114 L4 的自反性若只要求 §112 两条，则唯一需要另查的是全域。
两条条件下，凡合格的类都内部两两相关，恰当全域若也合格，
其上原关系已是全关系。 -/
theorem onlyUniversalCase (m : Threshold) (c : Census E) (r : Rel E) :
    (∀ a, QualityTest m c r a → clique r a) ↔
    (QualityTest m c r (fun _ => True) → ∀ x y, r x y) := by
  constructor
  · exact fun h t x y => h _ t x y trivial trivial
  · intro u a h
    by_cases e : ∃ x, ¬ a x
    · obtain ⟨d,l,i⟩ := coverOfOutsider h e
      exact fun x y p q => l.paired x y (i x p) (i y q)
    · have eq : a = fun _ => True :=
        funext fun x => propext ⟨fun _ => trivial,fun _ =>
          Classical.byContradiction (fun n => e ⟨x,n⟩)⟩
      rw [eq] at h
      exact fun x y _ _ => u h x y

/-- 若全域中有两项不相似，则全域通过 §112 恰当没有一个圈占到所需比例。
第一项检验的分母是全域，不是各圈自身。 -/
theorem noLargeCircle (m : Threshold) (c : Census E) (r : Rel E)
    (x y : E) (gap : ¬ r x y) :
    QualityTest m c r (fun _ => True) ↔
    ∀ g, Circle r g → ¬ significant m c (fun _ => True) g := by
  constructor
  · intro h g l n
    have all := h.intact g l n
    exact gap (l.paired x y (all x trivial) (all y trivial))
  · intro h
    exact ⟨fun g l n => False.elim (h g l n), fun _ n => False.elim (n trivial)⟩

end Recheck.Aufbau
