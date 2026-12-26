namespace Recheck.LeibnizStudy

/-- 莱布尼茨答阿尔诺，Janet I，第 594–596 页。表的两列分别从 A 进到 B。
    allowed 限定 A 时可配的一对物体状态和心灵状态。只问能否在 B 时的
    心灵状态上标出与这次针刺正好相应的痛。将两者按有无双向配准是
    本次检验的约定，不能从信中推出凡痛皆因针刺。 -/
theorem needleCriterion {BodyA MindA BodyB MindB : Type}
    (allowed : BodyA → MindA → Prop)
    (move : BodyA → BodyB) (perceive : MindA → MindB) (prick : BodyB → Prop) :
    (∃ pain : MindB → Prop, ∀ b s, allowed b s → (pain (perceive s) ↔ prick (move b))) ↔
    ∀ b s c t, allowed b s → allowed c t → perceive s = perceive t →
      (prick (move b) ↔ prick (move c)) := by
  constructor
  · rintro ⟨pain,agree⟩ b s c t left right eq
    exact (agree b s left).symm.trans ((iff_of_eq (congrArg pain eq)).trans (agree c t right))
  · intro consistent
    refine ⟨fun y => ∃ b s, allowed b s ∧ perceive s = y ∧ prick (move b), ?_⟩
    intro b s h
    constructor
    · rintro ⟨c,t,k,e,p⟩
      exact (consistent c t b s k h e).mp p
    · exact fun p => ⟨b,s,h,rfl,p⟩

/-- 若 A 时可分明察觉的内容相同，而 B 时就此针刺有别，则任何忠实相应
    的安排都要求此前心灵状态有别。所说的差别不能仅由此前的觉察读出。 -/
theorem antecedentDifference {BodyA MindA BodyB MindB Notice : Type}
    (allowed : BodyA → MindA → Prop)
    (move : BodyA → BodyB) (perceive : MindA → MindB)
    (prick : BodyB → Prop) (pain : MindB → Prop) (noticed : MindA → Notice)
    (agree : ∀ b s, allowed b s → (pain (perceive s) ↔ prick (move b)))
    (b c : BodyA) (s t : MindA) (left : allowed b s) (right : allowed c t)
    (same : noticed s = noticed t) (hit : prick (move b)) (miss : ¬ prick (move c)) :
    s ≠ t ∧ perceive s ≠ perceive t ∧
      ¬ ∃ forecast : Notice → Prop, ∀ u, pain (perceive u) ↔ forecast (noticed u) := by
  have differs : perceive s ≠ perceive t := fun e =>
    miss (((needleCriterion allowed move perceive prick).mp ⟨pain,agree⟩ b s c t left right e).mp hit)
  refine ⟨fun e => differs (congrArg perceive e), differs, ?_⟩
  rintro ⟨forecast,h⟩
  have present := (h s).mp ((agree b s left).mpr hit)
  rw [same] at present
  exact miss ((agree c t right).mp ((h t).mpr present))

/-- 两列各自依同一条规则前进。只把原有配对放宽成任意搭配，就不再
    能满足相应条件。两种状态都可以尚未察觉针的接近。 -/
theorem sleepingCases :
    ∃ (allowed : Bool → Bool → Prop) (move perceive : Bool → Bool)
      (prick pain : Bool → Prop) (noticed : Bool → Bool),
      allowed true true ∧ allowed false false ∧
      noticed true = false ∧ noticed false = false ∧
      prick (move true) ∧ ¬ prick (move false) ∧
      (∀ b s, allowed b s → (pain (perceive s) ↔ prick (move b))) ∧
      ¬ (∃ p : Bool → Prop, ∀ b s, p (perceive s) ↔ prick (move b)) := by
  refine ⟨Eq, Bool.not, Bool.not, (· = false), (· = false), fun _ => false,
    rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_⟩
  · rintro _ _ rfl
    exact Iff.rfl
  · rintro ⟨p,h⟩
    exact (by decide : Bool.not false ≠ false) ((h false true).mp ((h true true).mpr rfl))

/-- 《自然与恩典的原则》§12。若保持其余安排时，局部变好也会使整体
    更好，最优安排就不容许这种替换。两种比较都无需设为数值。 -/
theorem bestWithRestFixed {X Y : Type} (allowed : X → Y → Prop)
    (betterPart : X → X → Prop) (betterWhole : X → Y → X → Y → Prop)
    (a : X) (b : Y) (chosen : allowed a b)
    (optimal : ∀ x y, allowed x y → ¬ betterWhole x y a b)
    (improves : ∀ x, allowed x b → betterPart x a → betterWhole x b a b) :
    (allowed a b ∧ ∀ x, allowed x b → ¬ betterPart x a) ∧
      ∀ x y, allowed x y → betterPart x a → y ≠ b := by
  have localMax : ∀ x, allowed x b → ¬ betterPart x a :=
    fun x hx h => optimal x b hx (improves x hx h)
  refine ⟨⟨chosen, localMax⟩, ?_⟩
  rintro x _ h gain rfl
  exact localMax x h gain

/-- 沿用 connectedGoods 的两种安排，检查反向推理。两项各自单改都
    无从改善，仍可能有一道改动两项的办法使总和更大。 -/
theorem jointImprovement :
    ∃ allowed : Nat → Nat → Prop,
      allowed 3 3 ∧ (∀ x, allowed x 3 → x ≤ 3) ∧ (∀ y, allowed 3 y → y ≤ 3) ∧
      allowed 2 5 ∧ 3+3 < 2+5 ∧ (∀ x y, allowed x y → x+y ≤ 2+5) ∧
      ¬ allowed 3 5 := by
  refine ⟨fun x y => (x = 2 ∧ y = 5) ∨ (x = 3 ∧ y = 3),
    Or.inr ⟨rfl,rfl⟩, ?_, ?_, Or.inl ⟨rfl,rfl⟩, by decide, ?_, by decide⟩
  · intro x h
    omega
  · intro y h
    omega
  · intro x y h
    omega

end Recheck.LeibnizStudy
