import PhilosophyLean.Assessment

namespace Recheck.MacFarlaneStudy

open PhilosophyLean.Assessment
open PhilosophyLean.Assessment.Applications

variable {W X : Type}

/-- 《评估敏感性》页 226。把书中的分段定义换成取交集，对所有历史给出相同范围，
恰须两个范围可以按包含关系比较。任意两个集合有公共元素还不够。 -/
theorem comparable (u a : W → Prop) :
    (∀ w, horizons u a w ↔ u w ∧ a w) ↔
    ((∀ w, a w → u w) ∨ (∀ w, u w → a w)) := by
  constructor
  · intro eq
    by_cases n : narrows u a
    · exact Or.inl n.1
    · exact Or.inr (fun w h => ((eq w).mp (.inr ⟨n,h⟩)).2)
  · intro sub w
    by_cases n : narrows u a
    · exact ⟨fun h => h.elim (fun z => ⟨n.1 w z.2,z.2⟩)
          (fun z => False.elim (z.1 n)),
        fun h => .inl ⟨n,h.2⟩⟩
    · have ua : ∀ v, u v → a v := by
        cases sub with
        | inr h => exact h
        | inl h =>
          intro v uv
          exact Classical.byContradiction (fun av => n ⟨h,v,uv,av⟩)
      exact ⟨fun h => h.elim (fun z => False.elim (n z.1))
          (fun z => ⟨z.2,ua w z.2⟩),
        fun h => .inr ⟨n,h.1⟩⟩

/-- 页 203–204、226–227。逐时记录相同到 t 构成等价关系，较晚重合蕴涵较早重合。
若两节点共享历史 z，则沿 z 的较晚等价类包含在较早等价类中。 -/
theorem commonHistory (trace : W → Nat → X) (s t : Nat) (x y : W)
    (live : ∃ z, access trace s x z ∧ access trace t y z) :
    ∀ w, horizons (access trace s x) (access trace t y) w ↔
          access trace s x w ∧ access trace t y w := by
  obtain ⟨z,xz,yz⟩ := live
  apply (comparable _ _).mpr
  cases Nat.le_total s t with
  | inl st =>
    obtain ⟨eq,earlier⟩ := history_equivalence trace s t st
    exact .inl (fun w yw d ds => (xz d ds).trans
      (earlier z w (eq.trans (eq.symm yz) yw) d ds))
  | inr ts =>
    obtain ⟨eq,earlier⟩ := history_equivalence trace t s ts
    exact .inr (fun w xw d dt => (yz d dt).trans
      (earlier z w (eq.trans (eq.symm xz) xw) d dt))

/-- 《词与计划》页 40–41。原有身高与门槛自由配对，单位为厘米。
与第 66 页式 (16) 一致，身高达到门槛即算高。 -/
abbrev height (h : Nat) := 190 ≤ h ∧ h ≤ 195
abbrev threshold (t : Nat) := 185 ≤ t ∧ t ≤ 195
abbrev together (h t : Nat) := height h ∧ threshold t ∧ t ≤ h
def everyReading (h : Nat) := height h ∧ ∀ t, threshold t → t ≤ h

/-- 对所有读法同时负责会锁定最高身高。保留搭配时，两边各自的范围都不变。 -/
theorem beforeMeasurement (h t : Nat) :
    (everyReading h ↔ h = 195) ∧
    ((∃ r, together h r) ↔ height h) ∧
    ((∃ x, together x t) ↔ threshold t) := by
  refine ⟨⟨fun e => Nat.le_antisymm e.1.2 (e.2 195 (by decide)), ?_⟩,
    ⟨fun ⟨_,p⟩ => p.1,fun p => ⟨185,p,by decide,Nat.le_trans (by decide) p.1⟩⟩,
    ⟨fun ⟨_,p⟩ => p.2.1,fun p => ⟨195,by decide,p,p.2⟩⟩⟩
  rintro rfl
  exact ⟨by decide,fun _ e => e.2⟩

/-- 在更新后得知身高恰为 m。自由重配前一步仍各自可能的两张清单，
恰在 m 等于原最高门槛时才不多放入搭配。在另一个方向，给定门槛也能收紧身高。 -/
def recombine (h t : Nat) := (∃ r, together h r) ∧ ∃ x, together x t

theorem afterMeasurement (m : Nat) (ok : height m) :
    (∀ t, together m t ↔ 185 ≤ t ∧ t ≤ m) ∧
    ((∀ t, recombine m t ↔ together m t) ↔ m = 195) ∧
    (∀ h, together h 194 ↔ 194 ≤ h ∧ h ≤ 195) := by
  have maxH := ok.2
  refine ⟨fun t => ?_,⟨fun e => ?_,fun e t => ?_⟩, fun h => ?_⟩
  · unfold together threshold
    exact ⟨fun h => ⟨h.2.1.1,h.2.2⟩,
      fun h => ⟨ok,⟨h.1,Nat.le_trans h.2 maxH⟩,h.2⟩⟩
  · have bad := (e 195).mp ⟨((beforeMeasurement m 195).2.1).mpr ok,
                             ((beforeMeasurement m 195).2.2).mpr (by decide)⟩
    exact Nat.le_antisymm maxH bad.2.2
  · obtain ⟨_,a,b⟩ := beforeMeasurement m t
    exact ⟨fun h => ⟨ok,b.mp h.2,by rw [e]; exact (b.mp h.2).2⟩,
      fun h => ⟨a.mpr ok,b.mpr h.2.1⟩⟩
  · unfold together height threshold
    omega

theorem measured193 :
    ¬ everyReading 193 ∧ (∀ t, together 193 t ↔ 185 ≤ t ∧ t ≤ 193) ∧
    recombine 193 195 ∧ ¬together 193 195 := by
  exact ⟨fun h => (by decide : 193 ≠ 195) ((beforeMeasurement 193 195).1.mp h),
    (afterMeasurement 193 (by decide)).1,
    ⟨⟨185,by decide⟩,⟨195,by decide⟩⟩,by decide⟩

/-- 页 69–71。每个计划是一组许可的门槛。一组计划表示尚保留的选择。
lo、hi 为两道门槛。另可只留一份同时许可两道门槛的计划。 -/
abbrev Plan := Nat → Prop
abbrev Options := Plan → Prop
def precise (t : Nat) : Plan := fun x => x = t
def both (lo hi : Nat) : Plan := fun x => x = lo ∨ x = hi
def undecided (lo hi : Nat) : Options :=
  fun p => p = precise lo ∨ p = precise hi
def indifferent (lo hi : Nat) : Options := fun p => p = both lo hi
def available (g : Options) (t : Nat) := ∃ p, g p ∧ p t
def positive (h : Nat) (p : Plan) := ∀ t, p t → t ≤ h
def negative (h : Nat) (p : Plan) := ∀ t, p t → h < t
def accepts (g : Options) (q : Plan → Prop) := ∀ p, g p → q p

/-- 不记每道门槛出自哪一份计划，两种安排留下同一张表。
但若追加一项要求，只准低门槛，第二种安排没有计划可留下。 -/
theorem permittedCuts (lo hi : Nat) (lt : lo < hi) :
    (∀ t, available (undecided lo hi) t ↔ available (indifferent lo hi) t) ∧
    undecided lo hi (precise lo) ∧ ¬indifferent lo hi (precise lo) := by
  refine ⟨fun t => ?_,.inl rfl,?_⟩
  · constructor
    · rintro ⟨p,rfl|rfl,cut⟩
      · exact ⟨_,rfl,.inl cut⟩
      · exact ⟨_,rfl,.inr cut⟩
    · rintro ⟨p,rfl,cut⟩
      exact cut.elim (fun h => ⟨_,.inl rfl,h⟩) (fun h => ⟨_,.inr rfl,h⟩)
  · intro e
    change precise lo = both lo hi at e
    have bad : precise lo hi := e.symm ▸ (show both lo hi hi from .inr rfl)
    exact Nat.ne_of_lt lt (Eq.symm bad)

/-- 式 (22)。同一完整计划许可跨界的两道门槛时，正负两项都未通过。
如用强克林尼的否定与析取，排中句取得真值 1 恰须正项或负项通过。
两种计划安排在正句上都不作共同肯定，在这个析取上才分开。 -/
theorem levelOfChoice (lo h hi : Nat) (lower : lo ≤ h) (upper : h < hi) :
    ¬ accepts (undecided lo hi) (positive h) ∧
    ¬ accepts (undecided lo hi) (negative h) ∧
    accepts (undecided lo hi) (fun p => positive h p ∨ negative h p) ∧
    ¬ accepts (indifferent lo hi) (fun p => positive h p ∨ negative h p) := by
  refine ⟨fun a => Nat.not_le_of_gt upper (a (precise hi) (.inr rfl) hi rfl),
    fun a => Nat.not_lt_of_ge lower (a (precise lo) (.inl rfl) lo rfl),?_,?_⟩
  · rintro p (rfl|rfl)
    · exact .inl (fun t e => (show t = lo from e).symm ▸ lower)
    · exact .inr (fun t e => (show t = hi from e).symm ▸ upper)
  · intro a
    exact (a (both lo hi) rfl).elim
      (fun pos => Nat.not_le_of_gt upper (pos hi (.inr rfl)))
      (fun neg => Nat.not_lt_of_ge lower (neg lo (.inl rfl)))

/-- 页 71 注 24。以英寸计，六英尺是 72。给定 73 英寸这一个门槛，
“不高”在所有保留计划中成立，而注末照印的“计划算高”不成立。 -/
theorem sixFeet :
    let g : Options := fun p => p = precise 73
    accepts g (negative 72) ∧ ¬accepts g (positive 72) := by
  intro g
  constructor
  · rintro p rfl t e
    rw [show t = 73 from e]
    decide
  · intro h
    exact (by decide : ¬73 ≤ 72) (h (precise 73) rfl 73 rfl)

/-- 页 132–133，例 (67)。固定人名，只让「那位」的赋值变化。
配对的第一项为隔壁说话人，第二项为赋给「那位」的人。 -/
inductive Person where
  | gabor | anscombe | cox
  deriving DecidableEq

abbrev eitherName (p : Person) := p = .gabor ∨ p = .anscombe

theorem nextRoom (w v : Person) :
    (∃ a, eitherName a) ∧
    ((v = w ∧ eitherName v) ↔
       (w = .gabor ∧ v = .gabor) ∨ (w = .anscombe ∧ v = .anscombe)) ∧
    ((∃ a, a = w ∧ eitherName a) ↔ eitherName w) ∧
    (∃ a, .cox ≠ a ∧ eitherName a) := by
  refine ⟨⟨.gabor,.inl rfl⟩,?_,?_,⟨.anscombe,by decide,.inr rfl⟩⟩
  · cases w <;> cases v <;> decide
  · exact ⟨fun ⟨_,e,h⟩ => e ▸ h,fun h => ⟨w,rfl,h⟩⟩

/- 〈Belief: What is it Good for?〉§2, Family shame，PDF 第 7 页。
n 份等权机会中 x 份赢 gain，其余输 loss。若 n > 0，除以 n 不改变期望净收益的符号。
先不加文中的 0.99 上界，比较总赢额与总输额。-/
theorem stakes (gain loss x n : Nat) (hx : x ≤ n) :
    (gain*x > loss*(n-x) ↔ loss*n < (gain+loss)*x) ∧
    (gain*x = loss*(n-x) ↔ loss*n = (gain+loss)*x) ∧
    (gain*x < loss*(n-x) ↔ (gain+loss)*x < loss*n) := by
  have total : loss*(n-x) + loss*x = loss*n := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hx]
  rw [Nat.add_mul]
  omega

/-- 原例的赔率。门槛在 100/101。把 99/100 放回去后还可给出亏损下界。 -/
theorem familyScale (x n : Nat) (h : x ≤ n) :
    (x > 100*(n-x) ↔ 100*n < 101*x) ∧
    (x = 100*(n-x) ↔ 100*n = 101*x) ∧
    (100*x ≤ 99*n → 100*x + n ≤ 100*(100*(n-x))) := by
  omega

/-- 同一赔率下的三种局面，依次是亏一、持平、赢一。列的是各份加总的差额。 -/
theorem aboutTheLimit :
    (100*(100-99) = 99+1) ∧ (100*(101-100) = 100) ∧ (100*(102-101)+1 = 101) := by
  decide

end Recheck.MacFarlaneStudy
