namespace Recheck.CarnapStudy

/-- 1924 年原刊第 126 页。先从感觉 a 逆查物理条件，按 P 算出结果，
    再看结果配到哪一种感觉。条件和结果允许分属两类。 -/
def sensoryLink {I J X Y : Type} (z : I → X) (p : I → J) (r : J → Y)
    (a : X) (b : Y) : Prop :=
  ∃ i, z i = a ∧ r (p i) = b

theorem sensoryDetermination {I J X Y : Type} (z : I → X) (p : I → J) (r : J → Y) :
    (∀ a b c, sensoryLink z p r a b → sensoryLink z p r a c → b = c) ↔
    ∀ i j, z i = z j → r (p i) = r (p j) := by
  constructor
  · intro unique i j same
    exact unique (z j) _ _ ⟨i, same, rfl⟩ ⟨j, rfl, rfl⟩
  · rintro stable _ _ _ ⟨i, ia, rfl⟩ ⟨j, ja, rfl⟩
    exact stable i j (ia.trans ja.symm)

/-- 物理条件和结果各用一份布尔对记号。两种决定律都可逐项倒推。
    一种代入后仍有决定作用，另一种让所有感觉组合都可能。 -/
theorem sameAssignment :
    let z : Bool × Bool → Bool := Prod.fst
    let p : Bool × Bool → Bool × Bool := fun x => (!x.1, x.2)
    let q : Bool × Bool → Bool × Bool := fun x => (x.2, x.1)
    (∃ i j, i ≠ j ∧ z i = z j) ∧
      (∀ i, p (p i) = i ∧ q (q i) = i) ∧
      (∀ a b, sensoryLink z p z a b ↔ b = !a) ∧
      (∀ a b, sensoryLink z q z a b) := by
  dsimp
  refine ⟨⟨(false,false), (false,true), by decide, rfl⟩, ?_, ?_, ?_⟩
  · rintro ⟨a,b⟩
    cases a <;> exact ⟨rfl, rfl⟩
  · intro a b
    constructor
    · rintro ⟨⟨u,v⟩, rfl, rfl⟩
      rfl
    · rintro rfl
      exact ⟨(a,false), rfl, rfl⟩
  · intro a b
    exact ⟨(a,b), rfl, rfl⟩

/-- 1956 年第 48、51–52 页。第一位记掂起来甲更重，第二位记甲质量更大。
    只保留同比较对象上单向的对应规则，检验 D1 与另议的加强条件。 -/
def weightComparison (w : Bool × Bool) : Prop := w.1 = true → w.2 = true

theorem massAndWeight :
    ((∃ w, weightComparison w ∧ w.2 ≠ true) ∧
     (∀ w, weightComparison w → w.2 ≠ true → w.1 ≠ true) ∧
      ¬ (∀ w, weightComparison w → w.1 ≠ true)) ∧
    ∀ a b : Bool → Prop, (∃ m, a m) → (∃ m, b m) →
      ¬ ∃ o : Bool → Prop,
        (∀ w, weightComparison w → a w.2 → o w.1) ∧
        (∀ w, weightComparison w → b w.2 → ¬ o w.1) := by
  constructor
  · exact ⟨⟨(false,false), fun h => h, by decide⟩, fun _ h n t => n (h t),
           fun h => h (true,true) (fun t => t) rfl⟩
  · rintro a b ⟨m, am⟩ ⟨n, bn⟩ ⟨o, pos, neg⟩
    exact neg (false,n) (fun h => False.elim (Bool.false_ne_true h)) bn
      (pos (false,m) (fun h => False.elim (Bool.false_ne_true h)) am)

/-- 芝加哥例。将估计的比例写在共同分母 100N 下，只核对合并样本的算术。
    对未调查者沿用 0.73，全体估计比它多 160/(100N)，且仍低于 0.75。 -/
theorem chicagoEstimate (n : Nat) (more : 80 < n) :
    let all := 100 * 60 + 73 * (n - 80)
    all = 73 * n + 160 ∧ 73 * n < all ∧ all < 75 * n := by
  dsimp
  omega

end Recheck.CarnapStudy
