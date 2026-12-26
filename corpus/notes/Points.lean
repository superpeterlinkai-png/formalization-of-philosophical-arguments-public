/- 《物的分析》1927，第二十八章第 299–302 页。
五元组每一项都是不同的事件。K 接受由这些事件组成的无序组。
区别五项的条件、任意四项的可加性、极大性和包含的方向。
不假定底层时空有坐标。反例的有限位置只是定义 K 的材料。 -/
namespace Recheck.Points
universe u

abbrev Group (A : Type u) := A → Prop
abbrev Five (A : Type u) := Fin 5 → A
variable {A : Type u} {F G L : Group A} {K : Group A → Prop}

def Sub (F G : Group A) := ∀ ⦃x⦄, F x → G x
local infix:50 " ⊑ " => Sub
def distinct (t : Five A) := ∀ ⦃i j⦄, t i = t j → i = j
def members (t : Five A) (x : A) := ∃ i, t i = x
def enough (F : Group A) := ∃ t, distinct t ∧ members t ⊑ F

-- 299 页。co-punctual 只称至少有五项的组。先把全称条件单列。
def compatible (K : Group A → Prop) (F : Group A) :=
  ∀ t, distinct t → members t ⊑ F → K (members t)
def co (K : Group A → Prop) (F : Group A) := enough F ∧ compatible K F
def point (K : Group A → Prop) (F : Group A) :=
  co K F ∧ ∀ G, F ⊑ G → co K G → G ⊑ F

-- 301–302 页。R(F) 按「与 F 的每个四项组配得上」读。
def R (K : Group A → Prop) (F : Group A) (x : A) :=
  ∀ t, distinct t → members t x → (∀ y, members t y → y ≠ x → F y) → K (members t)

theorem Sub.trans (h : F ⊑ G) (g : G ⊑ L) : F ⊑ L := fun _ f => g (h f)

theorem enough.larger (h : enough F) (g : F ⊑ G) : enough G := by
  obtain ⟨t,d,m⟩ := h
  exact ⟨t,d,m.trans g⟩

theorem compatible.smaller (h : compatible K G) (g : F ⊑ G) : compatible K F :=
  fun t d m => h t d (m.trans g)

theorem decreasing (s : F ⊑ G) : R K G ⊑ R K F :=
  fun _ r t d h g => r t d h (fun y m n => s (g y m n))

theorem test : compatible K F ↔ F ⊑ R K F := by
  constructor
  · intro h x fx t d _ g
    apply h t d
    intro y m
    by_cases e : y = x
    · exact e.symm ▸ fx
    · exact g y m e
  · exact fun h t d s => h (s ⟨0,rfl⟩) t d ⟨0,rfl⟩ (fun _ m _ => s m)

theorem add {x : A} (c : compatible K F) (r : R K F x) :
    compatible K (fun y => F y ∨ y = x) := by
  intro t d s
  by_cases h : members t x
  · exact r t d h (fun _ m n => (s m).resolve_right n)
  · apply c t d
    exact fun _ m => (s m).resolve_right (fun e => h (e ▸ m))

theorem fixed : point K F ↔ enough F ∧ R K F = F := by
  constructor
  · rintro ⟨⟨b,c⟩,p⟩
    refine ⟨b,?_⟩
    funext x
    apply propext
    refine ⟨fun r => ?_,fun f => test.mp c f⟩
    have i : F ⊑ (fun y => F y ∨ y = x) := fun _ h => Or.inl h
    exact p _ i ⟨b.larger i,add c r⟩ (Or.inr rfl)
  · rintro ⟨b,w⟩
    refine ⟨⟨b,test.mpr ?_⟩,?_⟩
    · rw [w]
      exact fun _ h => h
    · intro G s h
      have g : G ⊑ R K F := (test.mp h.2).trans (decreasing s)
      rwa [w] at g

theorem incomparable (p : point K F) (q : point K G) (s : F ⊑ G) : F = G := by
  funext x
  exact propext ⟨fun h => s h, fun h => p.2 G s q.1 h⟩

theorem insidePoint (p : point K G) (s : F ⊑ G) (n : enough F) : co K F :=
  ⟨n,p.1.2.smaller s⟩

theorem containsPoint (p : point K G) (s : G ⊑ F) : R K F ⊑ F := by
  have j : R K F ⊑ R K G := decreasing s
  rw [(fixed.mp p).2] at j
  exact j.trans s

theorem withBoth (c : co K F) (r : R K F ⊑ F) : point K F := by
  refine fixed.mpr ⟨c.1,?_⟩
  funext x
  exact propext ⟨fun h => r h,fun h => test.mp c.2 h⟩

/- 给定以候选项为域的良序。域外的比较可以都不成立。
若只假定起始五项组的可添项能良序，可令 D 就是那一组的 R 值。 -/
structure Scan (D : Group A) where
  before : A → A → Prop
  wf : WellFounded before
  chain : ∀ {x y z}, before x y → before y z → before x z
  compare : ∀ {x y}, D x → D y → x ≠ y → before x y ∨ before y x

namespace Scan
variable {D : Group A} (s : Scan D)

-- 以下用于排除出现在某一极限阶段的第一个坏五项组。
-- 有限组若非全在初始组中，必有一项在所有新增者中最迟。
theorem lastAdded (F : Group A) (n : Nat) (t : Fin n → A) (ad : ∀ i, D (t i)) :
    (∀ i, F (t i)) ∨ ∃ i, ¬ F (t i) ∧
      ∀ j, t j ≠ t i → F (t j) ∨ s.before (t j) (t i) := by
  induction n with
  | zero => exact Or.inl fun i => False.elim (Nat.not_lt_zero _ i.isLt)
  | succ n ih =>
    rcases ih (fun i => t i.succ) (fun _ => ad _) with h|⟨i,h,last⟩
    · by_cases e : F (t 0)
      · exact Or.inl (Fin.cases e h)
      · refine Or.inr ⟨0,e,?_⟩
        intro j
        cases j using Fin.cases with
        | zero => exact fun neq => False.elim (neq rfl)
        | succ j => exact fun _ => Or.inl (h j)
    · by_cases first : F (t 0) ∨ t 0 = t i.succ ∨ s.before (t 0) (t i.succ)
      · refine Or.inr ⟨i.succ,h,?_⟩
        intro j
        cases j using Fin.cases with
        | zero => exact fun ne => first.imp id (fun k => k.resolve_left ne)
        | succ j => exact last j
      · have g : s.before (t i.succ) (t 0) :=
          (s.compare (ad 0) (ad i.succ) (fun e => first (Or.inr (Or.inl e)))).resolve_left
            (fun l => first (Or.inr (Or.inr l)))
        refine Or.inr ⟨0,fun e => first (Or.inl e),?_⟩
        intro j
        cases j using Fin.cases with
        | zero => exact fun neq => False.elim (neq rfl)
        | succ j =>
          intro _
          by_cases e : t j.succ = t i.succ
          · exact Or.inr (e.symm ▸ g)
          · exact (last j e).imp id (fun l => s.chain l g)

-- 按序逐一检验。先收全部 F。在到达某事件时只查已经入组的较早候选。
def step (K : Group A → Prop) (F : Group A) (x : A) (g : ∀ y, s.before y x → Prop) :=
  F x ∨ (D x ∧ R K (fun y => F y ∨ ∃ h, g y h) x)

noncomputable def build (K : Group A → Prop) (F : Group A) : Group A :=
  s.wf.fix (C := fun _ => Prop) (s.step K F)

def past (K : Group A → Prop) (F : Group A) (x y : A) :=
  F y ∨ s.before y x ∧ s.build K F y

theorem rule (x : A) : s.build K F x ↔ F x ∨ (D x ∧ R K (s.past K F x) x) := by
  have e : s.build K F x =
      s.step K F x (fun y _ => s.build K F y) :=
    WellFounded.fix_eq s.wf (C := fun _ => Prop) (s.step K F) _
  rw [e]
  have w : (fun y => F y ∨ ∃ _ : s.before y x, s.build K F y) = s.past K F x := by
    funext y
    exact propext (or_congr Iff.rfl ⟨fun ⟨h,g⟩ => ⟨h,g⟩,fun ⟨h,g⟩ => ⟨h,g⟩⟩)
  unfold step
  rw [w]

theorem starts : F ⊑ s.build K F := fun _ h => (s.rule _).mpr (Or.inl h)
theorem earlier (x : A) : s.past K F x ⊑ s.build K F :=
  fun _ h => h.elim (fun g => s.starts g) And.right

theorem within (b : F ⊑ D) : s.build K F ⊑ D :=
  fun _ h => ((s.rule _).mp h).elim (fun g => b g) And.left

theorem noBadFive (b : F ⊑ D) (c : compatible K F) : compatible K (s.build K F) := by
  intro t d m
  rcases s.lastAdded F 5 t (fun i => s.within b (m ⟨i,rfl⟩)) with h|⟨i,h,last⟩
  · apply c t d
    rintro _ ⟨j,rfl⟩
    exact h j
  · have r := (((s.rule (t i)).mp (m ⟨i,rfl⟩)).resolve_left h).2
    apply r t d ⟨i,rfl⟩
    rintro _ ⟨j,rfl⟩ ne
    exact (last j ne).imp id (fun z => ⟨z,m ⟨j,rfl⟩⟩)

theorem noMore (candidates : R K F ⊑ D) : R K (s.build K F) ⊑ s.build K F := by
  intro x h
  exact (s.rule x).mpr (Or.inr ⟨candidates (decreasing s.starts h),decreasing (s.earlier x) h⟩)

theorem reachesPoint (candidates : R K F ⊑ D) (c : co K F) : point K (s.build K F) :=
  withBoth ⟨c.1.larger s.starts, s.noBadFive ((test.mp c.2).trans candidates) c.2⟩
    (s.noMore candidates)
end Scan

/-- 301 页末句。只有候选者所在的局部类需要排好。 -/
def localOrder (K : Group A → Prop) :=
  ∀ t, distinct t → K (members t) → Nonempty (Scan (R K (members t)))

theorem restrictOrder (e : Scan (fun _ : A => True)) : localOrder K :=
  fun _ _ _ => ⟨⟨e.before,e.wf,e.chain,fun _ _ => e.compare True.intro True.intro⟩⟩

theorem commonPoint (w : localOrder K) (b : enough F) :
    F ⊑ R K F ↔ ∃ G, point K G ∧ F ⊑ G := by
  constructor
  · intro r
    have c := test.mpr r
    obtain ⟨t,d,h⟩ := b
    obtain ⟨s⟩ := w t d (c t d h)
    exact ⟨s.build K F,s.reachesPoint (decreasing h) ⟨⟨t,d,h⟩,c⟩,s.starts⟩
  · rintro ⟨G,p,g⟩
    exact test.mp (insidePoint p g b).2

theorem throughEvent (w : localOrder K) (x : A) :
    (∃ G, point K G ∧ G x) ↔ ∃ F, co K F ∧ F x := by
  constructor
  · rintro ⟨G,p,h⟩
    exact ⟨G,p.1,h⟩
  · rintro ⟨F,c,h⟩
    obtain ⟨G,p,r⟩ := (commonPoint w c.1).mp (test.mp c.2)
    exact ⟨G,p,r h⟩

-- 同为五项时，相含即相等。先把第一项的像换到零让其余项降阶。
theorem exhaust (k : Nat) (f : Fin k → Fin k) (d : ∀ i j, f i = f j → i = j) (z : Fin k) :
    ∃ i, f i = z := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_zero _ z.isLt)
  | succ n ih =>
    let swap := fun x : Fin (n+1) => if x = f 0 then 0 else if x = 0 then f 0 else x
    have twice (x) : swap (swap x) = x := by
      by_cases e : x = f 0
      · rw [e]
        simp [swap]
      · by_cases g : x = 0
        · rw [g]
          simp [swap]
        · simp [swap,g,e]
    have h {i j} (e : swap i = swap j) : i = j :=
      (twice i).symm.trans ((congrArg swap e).trans (twice j))
    have w : swap (f 0) = 0 := by simp [swap]
    have nz (i : Fin n) : swap (f i.succ) ≠ 0 :=
      fun e => Fin.succ_ne_zero _ (d _ _ (h (e.trans w.symm)))
    let g := fun i => (swap (f (Fin.succ i))).pred (nz i)
    have eq (i) : (g i).succ = swap (f i.succ) := Fin.succ_pred _ _
    have ig (i j) (e : g i = g j) : i = j := by
      have p := eq i
      rw [e,eq] at p
      exact Fin.succ_inj.mp (d _ _ (h p.symm))
    rcases Fin.eq_zero_or_eq_succ (swap z) with e|⟨j,e⟩
    · exact ⟨0,h (w.trans e.symm)⟩
    · obtain ⟨i,rfl⟩ := ih g ig j
      exact ⟨i.succ,h ((eq i).symm.trans e.symm)⟩

theorem sameFive {q t : Five A} (d : distinct q) (s : members q ⊑ members t) :
    members q = members t := by
  have pick (i) : ∃ j, t j = q i := s ⟨i,rfl⟩
  let f := fun i => Classical.choose (pick i)
  have g (i) : t (f i) = q i := Classical.choose_spec (pick i)
  have df (i j) (e : f i = f j) : i = j :=
    d ((g i).symm.trans ((congrArg t e).trans (g j)))
  funext x
  apply propext
  refine ⟨fun h => s h,?_⟩
  rintro ⟨i,rfl⟩
  obtain ⟨j,rfl⟩ := exhaust 5 f df i
  exact ⟨j,(g j).symm⟩

theorem covers (w : localOrder K) (x : A) :
    (∃ G, point K G ∧ G x) ↔ ∃ t, distinct t ∧ K (members t) ∧ members t x := by
  constructor
  · rintro ⟨G,p,h⟩
    obtain ⟨t,d,m⟩ := p.1.1
    by_cases k : members t x
    · exact ⟨t,d,p.1.2 t d m,k⟩
    · let q := fun i : Fin 5 => if i = 0 then x else t i
      have a : distinct q := by
        intro i j e
        simp only [q] at e
        split at e <;> split at e
        · exact Eq.trans (by assumption) (Eq.symm (by assumption))
        · exact False.elim (k ⟨j,e.symm⟩)
        · exact False.elim (k ⟨i,e⟩)
        · exact d e
      have b : members q ⊑ G := by
        rintro _ ⟨i,rfl⟩
        simp only [q]
        split
        · exact h
        · exact m ⟨i,rfl⟩
      exact ⟨q,a,p.1.2 q a b,0,rfl⟩
  · rintro ⟨t,d,h,g⟩
    refine (throughEvent w x).mpr ⟨members t,⟨⟨t,d,fun _ f => f⟩,?_⟩,g⟩
    intro q a m
    rw [sameFive a m]
    exact h

/- 以下有限例中有五个位置。事件 o（none）遍及所有位置。
每个 i 另有两件只缺位置 i 的事件 (i,false)、(i,true)。
五件事共区，恰在某个位置上都发生。 -/
namespace Sites
abbrev I := Fin 5
abbrev E := Option (I × Bool)
def allAt (i : I) (x : E) := ∀ b, x ≠ some (i,b)
def meet (F : Group E) := ∃ i, F ⊑ allAt i
def oneEach (x : E) := ∀ i, x ≠ some (i,true)

-- 任取一组。若五个位置都被其中某件漏掉，逐处选这样的事件就得到一组坏五项。
theorem shared {F : Group E} : compatible meet F ↔ meet F := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have miss (i : I) : ∃ b, F (some (i,b)) := by
      apply Classical.byContradiction
      intro bad
      apply no
      exact ⟨i,fun _ m b e => bad ⟨b,e ▸ m⟩⟩
    let t := fun i => some (i,Classical.choose (miss i))
    have sub : members t ⊑ F := by
      rintro _ ⟨i,rfl⟩
      exact Classical.choose_spec (miss i)
    have d : distinct t :=
      fun _ _ e => congrArg Prod.fst (Option.some.inj e)
    obtain ⟨i,s⟩ := h t d sub
    exact s ⟨i,rfl⟩ _ rfl
  · rintro ⟨i,s⟩ _ _ m
    exact ⟨i,m.trans s⟩

def quintet (i j : I) : E := if j = i then none else some (j,false)

theorem five (i : I) :
    distinct (quintet i) ∧ members (quintet i) ⊑ allAt i ∧ members (quintet i) ⊑ oneEach := by
  refine ⟨?_,?_,?_⟩
  · intro a b e
    unfold quintet at e
    split at e <;> split at e
    · exact Eq.trans (by assumption) (Eq.symm (by assumption))
    · cases e
    · cases e
    · exact congrArg Prod.fst (Option.some.inj e)
  · rintro _ ⟨j,rfl⟩ b e
    unfold quintet at e
    split at e
    · cases e
    · rename_i ne
      exact ne (congrArg Prod.fst (Option.some.inj e))
  · rintro _ ⟨j,rfl⟩ k e
    unfold quintet at e
    split at e <;> cases e

theorem site (i : I) : point meet (allAt i) := by
  obtain ⟨d,s,_⟩ := five i
  refine ⟨⟨⟨_,d,s⟩,shared.mpr ⟨i,fun _ h => h⟩⟩,?_⟩
  intro F m c
  obtain ⟨j,g⟩ := shared.mp c.2
  by_cases e : i = j
  · exact e.symm ▸ g
  · have a : allAt i (some (j,false)) := fun b h =>
      e (congrArg Prod.fst (Option.some.inj h.symm))
    exact False.elim (g (m a) false rfl)

theorem allSites (F : Group E) : point meet F ↔ ∃ i, F = allAt i := by
  constructor
  · intro p
    obtain ⟨i,g⟩ := shared.mp p.1.2
    exact ⟨i,incomparable p (site i) g⟩
  · rintro ⟨i,rfl⟩
    exact site i

theorem everywhere (x : E) : ∃ F, point meet F ∧ F x := by
  cases x with
  | none => exact ⟨_,site 0,fun b e => by cases e⟩
  | some p =>
    obtain ⟨i,b⟩ := p
    have other : ∃ j : I, i ≠ j := by
      by_cases h : i = 0
      · exact ⟨1,fun e => (by decide : (0 : I) ≠ 1) (h.symm.trans e)⟩
      · exact ⟨0,h⟩
    obtain ⟨j,h⟩ := other
    exact ⟨_,site j,fun _ e => h (congrArg Prod.fst (Option.some.inj e))⟩

-- oneEach 有六项，含有合格的五项。R(oneEach) 恰有一项，仍在组内。
theorem residual (x : E) : R meet oneEach x ↔ x = none := by
  constructor
  · intro r
    cases x with
    | none => rfl
    | some p =>
      obtain ⟨i,b⟩ := p
      let t := fun j => some (j,if j = i then b else false)
      have d : distinct t := fun _ _ e => congrArg Prod.fst (Option.some.inj e)
      have h : members t (some (i,b)) := ⟨i,by simp [t]⟩
      have s : ∀ y, members t y → y ≠ some (i,b) → oneEach y := by
        rintro _ ⟨j,rfl⟩ n k e
        by_cases w : j = i
        · exact n (by simp [t,w])
        · simp [t,w] at e
      obtain ⟨j,g⟩ := r t d h s
      exact False.elim (g ⟨j,rfl⟩ _ rfl)
  · rintro rfl t _ ⟨i,hi⟩ _
    apply Classical.byContradiction
    intro no
    have a (j : I) : ∃ k b, t k = some (j,b) := by
      apply Classical.byContradiction
      intro bad
      apply no
      refine ⟨j,?_⟩
      rintro _ ⟨k,rfl⟩ b e
      exact bad ⟨k,b,e⟩
    let f := fun j => Classical.choose (a j)
    have q (j) : ∃ b, t (f j) = some (j,b) := Classical.choose_spec (a j)
    have df (j k) (e : f j = f k) : j = k := by
      obtain ⟨_,h⟩ := q j
      obtain ⟨_,g⟩ := q k
      exact congrArg Prod.fst (Option.some.inj (h.symm.trans ((congrArg t e).trans g)))
    obtain ⟨j,rfl⟩ := exhaust 5 f df i
    obtain ⟨_,g⟩ := q j
    exact Option.noConfusion (hi.symm.trans g)

theorem noInner : ¬∃ F, point meet F ∧ F ⊑ oneEach := by
  rintro ⟨F,p,h⟩
  obtain ⟨i,rfl⟩ := (allSites F).mp p
  have e : ∃ j : I, j ≠ i := by
    by_cases w : i = 0
    · exact ⟨1,by rw [w]; decide⟩
    · exact ⟨0,Ne.symm w⟩
  obtain ⟨j,n⟩ := e
  have a : allAt i (some (j,true)) := fun b g => n (congrArg Prod.fst (Option.some.inj g))
  exact h a j rfl

def rank : E → Nat
  | none => 0
  | some (i,false) => i.val + 1
  | some (i,true) => i.val + 6

theorem finiteOrder : localOrder meet := by
  apply restrictOrder
  refine ⟨fun x y => rank x < rank y,InvImage.wf rank Nat.lt_wfRel.wf,
    fun a b => Nat.lt_trans a b,?_⟩
  intro x y _ _ ne
  have h : rank x ≠ rank y := by
    intro e
    apply ne
    rcases x with _|⟨i,(_|_)⟩ <;> rcases y with _|⟨j,(_|_)⟩ <;> simp [rank] at e ⊢
    all_goals first | exact Fin.ext e | omega
  omega

theorem conditionNotSufficient :
    localOrder meet ∧ (∀ x, ∃ t, distinct t ∧ meet (members t) ∧ members t x) ∧
    enough oneEach ∧ (∃ x, R meet oneEach x) ∧ R meet oneEach ⊑ oneEach ∧
    ¬ (∃ F, point meet F ∧ F ⊑ oneEach) := by
  obtain ⟨d,_,s⟩ := five 0
  refine ⟨finiteOrder,fun x => (covers finiteOrder x).mp (everywhere x),⟨_,d,s⟩,
    ⟨none,(residual none).mpr rfl⟩,?_,noInner⟩
  intro x h
  rw [(residual x).mp h]
  exact fun _ e => by cases e

theorem reversedConclusion (i : I) :
    co meet (members (quintet i)) ∧
    (∃ F, point meet F ∧ members (quintet i) ⊑ F) ∧
    ¬ (∃ F, point meet F ∧ F ⊑ members (quintet i)) := by
  obtain ⟨d,a,s⟩ := five i
  refine ⟨⟨⟨_,d,fun _ h => h⟩,shared.mpr ⟨i,a⟩⟩,⟨_,site i,a⟩,?_⟩
  rintro ⟨_,p,g⟩
  exact noInner ⟨_,p,g.trans s⟩
end Sites

-- 把 302 页的必要条件加强为等价式。只须内部找到一个合格的种子，
-- 而其可能的扩充全都留在原组内。
theorem innerCriterion (w : localOrder K) (F : Group A) :
    (∃ G, point K G ∧ G ⊑ F) ↔ ∃ L, co K L ∧ L ⊑ F ∧ R K L ⊑ F := by
  constructor
  · rintro ⟨G,p,s⟩
    exact ⟨G,p.1,s,containsPoint p (fun _ h => h) |>.trans s⟩
  · rintro ⟨L,c,_,g⟩
    obtain ⟨G,p,s⟩ := (commonPoint w c.1).mp (test.mp c.2)
    exact ⟨G,p,((test.mp p.1.2).trans (decreasing s)).trans g⟩

-- 对不规定大小的组，先找到能同时容纳它和五个异项的合格组。
theorem commonAny (w : localOrder K) (F : Group A) :
    (∃ G, point K G ∧ F ⊑ G) ↔
      ∃ t, distinct t ∧ compatible K (fun x => F x ∨ members t x) := by
  constructor
  · rintro ⟨G,p,g⟩
    obtain ⟨t,d,f⟩ := p.1.1
    exact ⟨t,d,p.1.2.smaller (fun _ h => h.elim (fun k => g k) (fun k => f k))⟩
  · rintro ⟨t,d,c⟩
    obtain ⟨G,p,h⟩ := (commonPoint w ⟨t,d,fun _ g => Or.inr g⟩).mp (test.mp c)
    exact ⟨G,p,fun _ k => h (Or.inl k)⟩

namespace Pair
abbrev E := Bool × Fin 5
def oneSide (F : Group E) := ∃ b, ∀ x, F x → x.1 = b
def row (b : Bool) (i : Fin 5) : E := (b,i)
def two (x : E) := x.2 = 0

theorem order : localOrder oneSide := by
  let index := fun x : E => x.2.val + if x.1 then 5 else 0
  apply restrictOrder
  refine ⟨fun x y => index x < index y,InvImage.wf index Nat.lt_wfRel.wf,
    fun a b => Nat.lt_trans a b,?_⟩
  intro x y _ _ ne
  have h : index x ≠ index y := by
    intro e
    apply ne
    rcases x with ⟨(_|_),i⟩ <;> rcases y with ⟨(_|_),j⟩ <;> simp [index] at e ⊢
    all_goals first | exact Fin.ext e | omega
  omega

theorem allEvents (x : E) : ∃ G, point oneSide G ∧ G x := by
  refine (covers order x).mpr ⟨row x.1,fun _ _ e => congrArg Prod.snd e,⟨x.1,?_⟩,x.2,rfl⟩
  rintro _ ⟨_,rfl⟩
  rfl

theorem together (G : Group E) (p : point oneSide G) : oneSide G := by
  obtain ⟨t,d,s⟩ := p.1.1
  obtain ⟨b,h⟩ := p.1.2 t d s
  refine ⟨b,?_⟩
  intro x m
  by_cases a : members t x
  · exact h _ a
  · let q := fun i : Fin 5 => if i = 0 then x else t i
    have u : distinct q := by
      intro i j e
      simp only [q] at e
      split at e <;> split at e
      · exact Eq.trans (by assumption) (Eq.symm (by assumption))
      · exact False.elim (a ⟨j,e.symm⟩)
      · exact False.elim (a ⟨i,e⟩)
      · exact d e
    have r : members q ⊑ G := by
      rintro _ ⟨i,rfl⟩
      simp only [q]
      split
      · exact m
      · exact s ⟨i,rfl⟩
    obtain ⟨c,k⟩ := p.1.2 q u r
    have eq : c = b := (k (t 1) ⟨1,rfl⟩).symm.trans (h _ ⟨1,rfl⟩)
    exact (k x ⟨0,rfl⟩).trans eq

theorem tooSmall :
    (∀ x, ∃ G, point oneSide G ∧ G x) ∧ two ⊑ R oneSide two ∧
      ¬ (∃ G, point oneSide G ∧ two ⊑ G) := by
  refine ⟨allEvents,test.mp ?_,?_⟩
  · intro t d m
    have a (i) : (t i).2 = 0 := m ⟨i,rfl⟩
    have ne (i j) (e : i ≠ j) : (t i).1 ≠ (t j).1 :=
      fun g => e (d (Prod.ext g ((a i).trans (a j).symm)))
    have u := ne 0 1 (by decide)
    have v := ne 0 2 (by decide)
    have w := ne 1 2 (by decide)
    cases h : (t 0).1 <;> cases g : (t 1).1 <;> cases l : (t 2).1 <;> simp_all
  · rintro ⟨G,p,s⟩
    obtain ⟨b,h⟩ := together G p
    have e : false = true := (h (false,0) (s rfl)).trans (h (true,0) (s rfl)).symm
    cases e
end Pair

/- 此处允许比抽象的 K 更强的几何约束。共同区域须是所有事件
覆盖范围的交。只要两件事覆盖的区域分离，另外三件怎样选都不行。 -/
universe v
def share {X : Type v} (atSite : A → X → Prop) (F : Group A) :=
  ∃ p, ∀ x, F x → atSite x p

theorem separated {X : Type v} (atSite : A → X → Prop) (t : Five A) (d : distinct t)
    (apart : ∀ p, atSite (t 0) p → ¬ atSite (t 1) p) :
    enough (members t) ∧ (∀ x, ¬ R (share atSite) (members t) x) ∧
    ¬ (∃ G, point (share atSite) G ∧ G ⊑ members t) := by
  have miss : ¬ share atSite (members t) :=
    fun ⟨p,k⟩ => apart p (k _ ⟨0,rfl⟩) (k _ ⟨1,rfl⟩)
  refine ⟨⟨_,d,fun _ h => h⟩,?_,?_⟩
  · intro x h
    by_cases a : members t x
    · exact miss (h t d a (fun _ k _ => k))
    let q := fun i : Fin 5 => if i = 4 then x else t i
    have u : distinct q := by
      intro i j e
      simp only [q] at e
      split at e <;> split at e
      · exact Eq.trans (by assumption) (Eq.symm (by assumption))
      · exact False.elim (a ⟨j,e.symm⟩)
      · exact False.elim (a ⟨i,e⟩)
      · exact d e
    have g : ∀ y, members q y → y ≠ x → members t y := by
      rintro _ ⟨i,rfl⟩
      simp only [q]
      split
      · exact fun ne => False.elim (ne rfl)
      · exact fun _ => ⟨i,rfl⟩
    obtain ⟨p,k⟩ := h q u ⟨4,rfl⟩ g
    exact apart p (k _ ⟨0,rfl⟩) (k _ ⟨1,rfl⟩)
  · rintro ⟨G,p,s⟩
    obtain ⟨q,u,m⟩ := p.1.1
    apply miss
    rw [← sameFive u (m.trans s)]
    exact p.1.2 _ u m

end Recheck.Points
