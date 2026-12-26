namespace Recheck.HegelStudy

/- 《哲学全书》§462 附释。把两篇文字依次系到同一幅图的同一列位置。
   i 是图上的位置，c 是回想时另有的提示。这里只查两篇能否同时读回。 -/
theorem pictureTable {I C W : Type} (first second : I → W) (a b : I → C) :
    (∃ read : I → C → W, (∀ i, read i (a i) = first i) ∧
      (∀ i, read i (b i) = second i)) ↔
      ∀ i, a i = b i → first i = second i := by
  constructor
  · rintro ⟨read, left, right⟩ i same
    exact (left i).symm.trans ((congrArg (read i) same).trans (right i))
  · intro consistent
    let _ := Classical.propDecidable
    refine ⟨fun i c => if c = a i then first i else second i, ?_, ?_⟩
    · intro i
      simp
    · intro i
      by_cases h : b i = a i
      · simp [h, consistent i h.symm]
      · simp [h]

/- §463 及附释。用 some w 表示念到名称 w，none 表示已背完。
   下式要求只凭刚念的名称，就能决定接下来念哪个名字或就此停下。 -/
def FollowsName {W : Type} (s : Nat → Option W) : Prop :=
  ∃ next : W → Option W, ∀ i w, s i = some w → next w = s (i + 1)

/-- 有限词列的停止处给出一项检验。两次念到相同的词，若此后单凭
    刚念的词接续，就得在同样多的步数后停下。 -/
theorem recitation {W : Type} (s : Nat → Option W) (n : Nat)
    (stop : ∀ i, s i = none ↔ n ≤ i) :
    FollowsName s ↔ ∀ i j, i < n → j < n → s i = s j → i = j := by
  constructor
  · rintro ⟨next,step⟩
    have advance : ∀ i j, s i = s j → s (i+1) = s (j+1) := by
      intro i j h
      cases e : s j with
      | none =>
        have x := (stop i).mp (h.trans e)
        have y := (stop j).mp e
        exact ((stop _).mpr (by omega)).trans ((stop _).mpr (by omega)).symm
      | some w =>
        exact (step i w (h.trans e)).symm.trans (step j w e)
    intro i j hi hj eq
    have later (k : Nat) : s (i+k) = s (j+k) := by
      induction k with
      | zero => exact eq
      | succ k ih => exact advance _ _ ih
    have ends (k : Nat) : n ≤ i+k ↔ n ≤ j+k := by
      rw [← stop, ← stop, later k]
    have a := ends (n-i)
    have b := ends (n-j)
    omega
  · intro single
    let _ := Classical.propDecidable
    refine ⟨fun w => if h : ∃ i, s i = some w then
      s (Classical.choose h + 1) else none, ?_⟩
    intro i w e
    have found : ∃ j, s j = some w := ⟨i,e⟩
    simp only [dif_pos found]
    have live (j : Nat) (h : s j = some w) : j < n := by
      apply Nat.lt_of_not_ge
      intro le
      cases h.symm.trans ((stop j).mpr le)
    have e' := Classical.choose_spec found
    rw [single _ _ (live _ e') (live _ e) (e'.trans e.symm)]

/-- 甲、乙、甲、乙。两次甲后接的都是乙，第二次乙后却须停止。 -/
theorem repeatedPair :
    let s : Nat → Option Bool := fun i =>
      if i < 4 then some (i % 2 == 0) else none
    s 0 = s 2 ∧ s 1 = s 3 ∧ ¬ FollowsName s := by
  intro s
  refine ⟨rfl, rfl, ?_⟩
  have stop : ∀ i, s i = none ↔ 4 ≤ i := by
    intro i
    simp [s]
  intro h
  exact (by decide : (0 : Nat) ≠ 2)
    ((recitation s 4 stop).mp h 0 2 (by decide) (by decide) rfl)

/-- 取消停止要求，交替重复的两词便可只凭前词接续。 -/
theorem withoutStop :
    ∃ s : Nat → Option Bool, FollowsName s ∧
      ∀ i, s i ≠ none ∧ s (i+2) = s i ∧ s (i+1) ≠ s i := by
  let s : Nat → Option Bool := fun i => some (i % 2 == 0)
  refine ⟨s, ⟨fun b => some (!b), ?_⟩, ?_⟩
  · intro i w eq
    have h := Option.some.inj eq
    change (i % 2 == 0) = w at h
    subst w
    by_cases ev : i % 2 = 0
    · simp [s,ev,show (i+1)%2 = 1 by omega]
    · simp [s,show i%2 = 1 by omega,show (i+1)%2 = 0 by omega]
  · intro i
    have h : (i + 2) % 2 = i % 2 := by omega
    by_cases ev : i % 2 = 0
    · simp [s,h,ev,show (i+1)%2 = 1 by omega]
    · simp [s,h,show i%2 = 1 by omega,show (i+1)%2 = 0 by omega]

/-- 若提示也靠当前状态接续，恰须把同一词的不同次出现区分开。
    直接附上位置便够了。提示的实际形式不在这里规定。 -/
theorem withCues {W C : Type} (s : Nat → Option W) (n : Nat)
    (stop : ∀ i, s i = none ↔ n ≤ i) (cue : Nat → C) :
    (FollowsName (fun i => (s i).map (fun w => (w, cue i))) ↔
      ∀ i j, i < n → j < n → s i = s j → cue i = cue j → i = j) ∧
    FollowsName (fun i => (s i).map (fun w => (w, i))) := by
  have decorated {D : Type} (tag : Nat → D) :
      FollowsName (fun i => (s i).map (fun w => (w, tag i))) ↔
      ∀ i j, i < n → j < n → s i = s j → tag i = tag j → i = j := by
    rw [recitation _ n]
    · constructor
      · intro h i j hi hj eq t
        apply h i j hi hj
        rw [eq,t]
      · intro h i j hi hj eq
        cases x : s i with
        | none => exact (Nat.not_le.mpr hi ((stop i).mp x)).elim
        | some u =>
          cases y : s j with
          | none => exact (Nat.not_le.mpr hj ((stop j).mp y)).elim
          | some v =>
            simp [x,y] at eq
            exact h i j hi hj (by rw [x,y,eq.1]) eq.2
    · intro i
      rw [← stop]
      cases s i <;> simp
  exact ⟨decorated cue,(decorated id).mpr fun _ _ _ _ _ eq => eq⟩

/- Wissenschaft der Logik, TWA 5, 338–339. P = (x,y) lies on px = y².
   The line from (-a,0) to P meets the parabola at a point of ordinate
   u/v if (x+a)p (u/v) = y ((u/v)² + pa). Clear the denominator. -/
def onCut (p x y a u v : Nat) :=
  (p * x + p * a) * (u * v) = y * (u * u + p * a * (v * v))

theorem unequalSides (s t : Nat) (h : s < t) :
    s * t + s * t < s * s + t * t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [Nat.add_assoc s k 1]
  generalize e : k + 1 = z
  have pos : 0 < z := by omega
  have sq := Nat.mul_pos pos pos
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm z s]
  omega

/-- The abscissa of the intercept, measured leftwards from zero, is a.
    A second ordinate pa/y is available even if pa is not divisible by y.
    It equals y just when a = x. At that intercept the unique intersection
    condition gives p : 2y = y : (x+a). -/
theorem subtangent (p x y a : Nat) (hp : 0 < p) (hy : 0 < y)
    (curve : p * x = y * y) :
    onCut p x y a y 1 ∧ onCut p x y a (p * a) y ∧
    ((∀ u v, 0 < v → onCut p x y a u v → u = y * v) ↔ a = x) ∧
    (p * (x + a) = (2 * y) * y ↔ a = x) := by
  have hit : onCut p x y a (p * a) y := by
    unfold onCut
    rw [curve, Nat.add_mul, Nat.mul_add, Nat.add_comm]
    congr 1 <;> ac_rfl
  refine ⟨?_, hit, ⟨?_, ?_⟩, ?_⟩
  · simp [onCut, curve, Nat.mul_comm y]
  · intro only
    exact Nat.eq_of_mul_eq_mul_left hp ((only _ _ hy hit).trans curve.symm)
  · rintro rfl u v _ cut
    unfold onCut at cut
    rw [curve, Nat.add_mul] at cut
    have x1 : y * y * (u * v) = y * (u * (y * v)) := by ac_rfl
    have x2 : y * y * (v * v) = y * v * (y * v) := by ac_rfl
    rw [x1, x2, ← Nat.mul_add] at cut
    have eq := Nat.eq_of_mul_eq_mul_left hy cut
    rcases Nat.lt_trichotomy u (y * v) with s|s|s
    · exact False.elim ((Nat.ne_of_lt (unequalSides _ _ s)) eq)
    · exact s
    · rw [Nat.mul_comm u (y * v), Nat.add_comm (u * u)] at eq
      exact False.elim ((Nat.ne_of_lt (unequalSides _ _ s)) eq)
  · rw [Nat.mul_add, Nat.mul_assoc, Nat.two_mul, ← curve]
    exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel h),
           fun h => by rw [h]⟩

end Recheck.HegelStudy
