namespace Recheck.MarxStudy

/-- 第一部类的 c、v、m 与第二部类的 d、w、n 均为年额。
a、b、h 和 x、y、k 分别是各部类追加的不变资本、追加工资与资本家消费。
先分两份剩余价值，再分别对生产资料、消费资料列出实物类别内的价值平衡。 -/
def clears (c v m d w n a b h x y k : Nat) : Prop :=
  m = a + b + h ∧ n = x + y + k ∧
  c + v + m = c + a + (d + x) ∧
  d + w + n = (v + b + h) + (w + y + k)

/-- MEW 24，505–508、515–516。两种产品都能按给定年额配合时，
第二部类追加生产资料同第一部类追加工资的大小次序取决于原有的差额。 -/
theorem additions (c v m d w n a b h x y k : Nat)
    (first : m = a + b + h) (second : n = x + y + k) :
    (clears c v m d w n a b h x y k ↔ d + x = v + h + b) ∧
    (clears c v m d w n a b h x y k →
      (x = b ↔ d = v + h) ∧ (b < x ↔ d < v + h) ∧ (x < b ↔ v + h < d)) := by
  unfold clears
  omega

/-- 第二部类沿用二比一的追加构成。逐轮求 x、y、k，不从上轮复制两项相等。
第三轮按全年合数计，27½ 与 60½ 合为 88。 -/
theorem schemeB (x y k : Nat) :
    ((clears 4000 1000 1000 1500 750 750 400 100 500 x y k ∧ x = 2*y)
       ↔ x = 100 ∧ y = 50 ∧ k = 600) ∧
    ((clears 4400 1100 1100 1600 800 800 440 110 550 x y k ∧ x = 2*y)
       ↔ x = 160 ∧ y = 80 ∧ k = 560) ∧
    ((clears 4840 1210 1210 1760 880 880 484 121 605 x y k ∧ x = 2*y)
       ↔ x = 176 ∧ y = 88 ∧ k = 616) ∧
    1600 + 50 + 110 = 1760 ∧ 800 + 25 + 55 = 880 ∧ 1760 + 88 ≠ 2640 := by
  unfold clears
  omega

/-- 仅就本期价值额。把第二部类的新增工资固定为 y，另保留至少 reserve 的资本家消费。
与 MEW 24，516 的消费限额对读。其余分配不受二比一假设约束。 -/
theorem feasible (c v m d w n a b h y reserve : Nat) (first : m = a + b + h) :
    (∃ x k, clears c v m d w n a b h x y k ∧ reserve ≤ k) ↔
      d ≤ v + h + b ∧ v + h + b + y + reserve ≤ d + n := by
  constructor
  · rintro ⟨x,k,hc,hk⟩
    unfold clears at hc
    omega
  · intro bounds
    refine ⟨v + h + b - d, n - ((v + h + b - d) + y), ?_⟩
    unfold clears
    omega

/-- MEW 25，167–168、175。使用同一期间的正利润率时，
按预付资本和按耗用成本计得相同的利润，当且仅当两个基数相等。 -/
theorem profitBase (cost advance rate : Nat) (positive : 0 < rate) :
    (100*cost + rate*advance = 100*cost + rate*cost ↔ advance = cost) ∧
    100*410 + 10*500 = 100*460 ∧ 100*410 + 10*410 = 100*451 := by
  refine ⟨⟨fun e => Nat.eq_of_mul_eq_mul_left positive (Nat.add_left_cancel e), ?_⟩,
          by decide, by decide⟩
  intro h
  rw [h]

/-- MEW 25，654–655、659。r 为半镑数。第一式让租金也进入按 15% 计的基数。
第二式只从售价扣除未计租的个别生产价格。两种算法取自同章的不同步骤。 -/
theorem waterfallBases (r : Nat) :
    (100*230 = 100*(180+r) + 15*(180+r) ↔ r = 20) ∧
    (100*230 = 100*(180+r) + 15*180 ↔ r = 23) ∧
    100*207 = 115*180 ∧ 207 + 23 = 230 ∧ 20 ≠ 23 := by
  omega

/-- MEW 24, 505–508. In I the surplus m equals v. Half is spent and half
    invested at four to one. Once both kinds of goods clear, the new IIc
    stands to the new Iv as 16 to 11. With this proportion already in force
    both grow by exactly one tenth, before integer rounding. -/
theorem nextProportion (c v m d w n a b h x y k : Nat)
    (equalRate : m = v) (half : h = a + b) (mix : a = 4 * b)
    (balance : clears c v m d w n a b h x y k) :
    10 * b = v ∧
    11 * (d + x) = 16 * (v + b) ∧
    (10 * x = d ↔ 11 * d = 16 * v) ∧
    (11 * d = 16 * v → c = 4 * v → d = 2 * w → x = 2 * y →
      10 * (a + b) = c + v ∧ 10 * (x + y) = d + w) := by
  unfold clears at balance
  omega

/-- MEW 24, 506–508. Compare additions with last year's additions and
    with capital at the beginning of the respective year. -/
theorem growthBases :
    10 * 500 = 5000 ∧ 10 * 150 < 2250 ∧
    10 * 550 = 5500 ∧ 10 * 240 = 2400 ∧
    240 * 500 > 550 * 150 ∧ 264 * 550 = 605 * 240 ∧
    11 * 1936 = 16 * 1331 ∧
    11 * 2129 + 5 = 16 * 1464 ∧ 11 * 2342 = 16 * 1610 + 2 := by
  decide

end Recheck.MarxStudy
