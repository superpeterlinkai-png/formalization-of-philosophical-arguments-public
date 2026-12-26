namespace Recheck.DescartesStudy

/-- 《气象学》第八讲，Cousin V，278–279 页。以角分计，保留带符号的差值。
    9500 行 ONP 在该扫描上残缺，依网络录文，另核 AT VI 339 页。 -/
structure Ray where
  hf : Nat
  fg : Int
  fk : Int
  onp : Int
  sqr : Int
  deriving DecidableEq

def dm (d m : Int) : Int := d * 60 + m

def grid : List Ray :=
  [⟨8000, dm 73 44, dm 106 30, dm 40 44, dm 65 46⟩,
   ⟨8100, dm 71 48, dm 105 25, dm 40 58, dm 64 37⟩,
   ⟨8200, dm 69 50, dm 104 20, dm 41 10, dm 63 10⟩,
   ⟨8300, dm 67 48, dm 103 14, dm 41 20, dm 62 54⟩,
   ⟨8400, dm 65 44, dm 102  9, dm 41 26, dm 61 43⟩,
   ⟨8500, dm 63 34, dm 101  2, dm 41 30, dm 60 32⟩,
   ⟨8600, dm 61 22, dm  99 56, dm 41 30, dm 58 26⟩,
   ⟨8700, dm 59  4, dm  98 48, dm 41 28, dm 57 20⟩,
   ⟨8800, dm 56 42, dm  97 40, dm 41 22, dm 56 18⟩,
   ⟨8900, dm 54 16, dm  96 32, dm 41 12, dm 55 20⟩,
   ⟨9000, dm 51 41, dm  95 22, dm 40 57, dm 54 25⟩,
   ⟨9100, dm 49  0, dm  94 12, dm 40 36, dm 53 36⟩,
   ⟨9200, dm 46  8, dm  93  2, dm 40  4, dm 52 58⟩,
   ⟨9300, dm 43  8, dm  91 51, dm 39 26, dm 52 25⟩,
   ⟨9400, dm 39 54, dm  90 38, dm 38 38, dm 52  0⟩,
   ⟨9500, dm 36 24, dm  89 26, dm 37 32, dm 51 54⟩,
   ⟨9600, dm 32 30, dm  88 12, dm 36  6, dm 52  6⟩,
   ⟨9700, dm 28  8, dm  86 58, dm 34 12, dm 52 46⟩,
   ⟨9800, dm 22 57, dm  85 43, dm 31 31, dm 54 12⟩]

def Ray.inner (x : Ray) := x.fg + 180 * 60 - 2 * x.fk
def Ray.outer (x : Ray) := x.fk - x.onp

/-- 逐行按正文的两次减法核算。右项只列 SQR 表值与复算值不等的 HF 及差额。 -/
theorem printedResiduals :
    grid.map Ray.hf = (List.range 19).map (fun j => 8000 + 100*j) ∧
    grid.map Ray.inner = grid.map Ray.onp ∧
    grid.filterMap (fun x =>
      if x.sqr = x.outer then none else some (x.hf, x.sqr - x.outer)) =
      [(8100, 10), (8300, 60), (8400, 60), (8500, 60)] := by
  decide

/-- 只取该行可见的 FG、FK、SQR，分别从两条等式求 ONP。 -/
theorem fadedEntry (u : Int) :
    (u = dm 36 24 + 180 * 60 - 2 * dm 89 26 ↔ u = dm 37 32) ∧
    (dm 89 26 - u = dm 51 54 ↔ u = dm 37 32) := by
  unfold dm
  omega

/-- 可逐行选择用印表值或由 FK 和 ONP 作差复得的值。 -/
def outerAt (recompute : Nat → Bool) (x : Ray) :=
  if recompute x.hf then x.outer else x.sqr

theorem endpoints (x : Ray) (hx : x ∈ grid) :
    x.onp ≤ 2490 ∧ 3114 ≤ x.sqr ∧ 3114 ≤ x.outer := by
  have checked : grid.all (fun y =>
    decide (y.onp ≤ 2490 ∧ 3114 ≤ y.sqr ∧ 3114 ≤ y.outer)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp checked x hx)

/-- 逐行任取一种读数。两弧各向间隙伸展 r 分后，所有行对仍相隔至少 g 分，
    当且仅当两次改正和这个下界之和不超过原来两极值之差。 -/
theorem gapCriterion (recompute : Nat → Bool) (r g : Nat) :
    (∀ x ∈ grid, ∀ y ∈ grid, x.onp + r + g ≤ outerAt recompute y - r)
      ↔ 2*r + g ≤ 624 := by
  constructor
  · intro gap
    let a : Ray := ⟨8500, dm 63 34, dm 101 2, dm 41 30, dm 60 32⟩
    let b : Ray := ⟨9500, dm 36 24, dm 89 26, dm 37 32, dm 51 54⟩
    have ha : a ∈ grid := by decide
    have hb : b ∈ grid := by decide
    have h := gap a ha b hb
    have h₁ : a.onp = 2490 := by decide
    have h₂ : outerAt recompute b = 3114 := by
      unfold outerAt
      split <;> decide
    rw [h₁, h₂] at h
    omega
  · intro hc x hx y hy
    have h₁ := (endpoints x hx).1
    obtain ⟨_, h₂, h₃⟩ := endpoints y hy
    unfold outerAt
    split <;> omega

theorem sharpGap (recompute : Nat → Bool) :
    (∀ x ∈ grid, ∀ y ∈ grid, x.onp + 17 + 590 ≤ outerAt recompute y - 17) ∧
    ¬ (∀ x ∈ grid, ∀ y ∈ grid, x.onp + 17 + 591 ≤ outerAt recompute y - 17) :=
  ⟨(gapCriterion recompute 17 590).mpr (by decide),
   fun h => (by decide : ¬ (2 * 17 + 591 ≤ (624 : Nat)))
     ((gapCriterion recompute 17 591).mp h)⟩

/-- 《第一答辩》，Cousin I 391–393 页。下为编辑的坐标计算。
    三顶点按横坐标排列，相邻横距为 p、q，纵坐标为 a、b、c。
    从中间点的两条边作有向面积计算，结果是三角形有向面积的两倍。 -/
def twiceArea (p q a b c : Int) := p * (c - b) + q * (a - b)

/-- 用整数格点表示顶点。只要在边长 n 的方形内，无须三点都在边上。 -/
theorem inscribedTriangle (n p q a b c : Int)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : p + q ≤ n)
    (ha : 0 ≤ a ∧ a ≤ n) (hb : 0 ≤ b ∧ b ≤ n) (hc : 0 ≤ c ∧ c ≤ n) :
    -(n*n) ≤ twiceArea p q a b c ∧ twiceArea p q a b c ≤ n*n := by
  have hn : 0 ≤ n := by omega
  have span := Int.mul_le_mul_of_nonneg_right hw hn
  rw [Int.add_mul] at span
  have h₁ := Int.mul_le_mul_of_nonneg_left (show -n ≤ c - b by omega) hp
  have h₂ := Int.mul_le_mul_of_nonneg_left (show -n ≤ a - b by omega) hq
  have h₃ := Int.mul_le_mul_of_nonneg_left (show c - b ≤ n by omega) hp
  have h₄ := Int.mul_le_mul_of_nonneg_left (show a - b ≤ n by omega) hq
  rw [Int.mul_neg] at h₁ h₂
  unfold twiceArea
  omega

/-- 取方形三个角即取到界，正方形面积恰等于两倍三角形面积。 -/
theorem cornerTriangle (n : Int) : twiceArea n 0 0 0 n = n*n := by
  simp [twiceArea]

end Recheck.DescartesStudy
