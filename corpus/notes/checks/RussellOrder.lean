namespace Recheck.RussellStudy

/-- 以原先的先后关系作核对标准。所用记号既可以是一组成员，也可以是观察记录。
    同一记号若对应几次出现，替换任何一端的出现都得保全原来的判断。 -/
theorem recoverOrder {T D : Type} (record : T → D) (before : T → T → Prop)
    (irr : ∀ i, ¬before i i)
    (tr : ∀ i j k, before i j → before j k → before i k) :
    (∃ R : D → D → Prop, (∀ a, ¬R a a) ∧
      (∀ a b c, R a b → R b c → R a c) ∧
      ∀ i j, R (record i) (record j) ↔ before i j) ↔
    ∀ i i' j j', record i = record i' → record j = record j' →
      (before i j ↔ before i' j') := by
  constructor
  · rintro ⟨R,_,_,h⟩ i i' j j' hi hj
    rw [← h i j, ← h i' j', hi, hj]
  · intro stable
    let R := fun a b => ∃ i j, record i = a ∧ record j = b ∧ before i j
    refine ⟨R, ?_, ?_, ?_⟩
    · rintro a ⟨i,j,hi,hj,h⟩
      exact irr i ((stable i i j i rfl (hj.trans hi.symm)).mp h)
    · rintro a b c ⟨i,j,hi,hj,h⟩ ⟨k,l,hk,hl,g⟩
      have jl := (stable k j l l (hk.trans hj.symm) rfl).mp g
      exact ⟨i,l,hi,hl,tr i j l h jl⟩
    · intro i j
      constructor
      · rintro ⟨k,l,hk,hl,h⟩
        exact (stable k i l j hk hl).mp h
      · exact fun h => ⟨i,j,rfl,rfl,h⟩

/-- 只给一条先后判断。记录区分这一对，但把第三项与首项合在一起。
    若还要求由记录读出的每条判断在原关系中都成立，便无解。 -/
theorem noReflection :
    let before := fun i j : Nat => i = 0 ∧ j = 1
    let record := fun i : Nat => decide (i = 1)
    (∀ i j, before i j → record i ≠ record j) ∧
    ¬ ∃ R : Bool → Bool → Prop, ∀ i j, R (record i) (record j) ↔ before i j := by
  dsimp
  constructor
  · rintro i j ⟨rfl,rfl⟩
    decide
  · rintro ⟨R,h⟩
    have bad := (h 2 1).mp ((h 0 1).mpr ⟨rfl,rfl⟩)
    exact (by decide : (2 : Nat) ≠ 0) bad.1

/-- 钟声若已按严格全序排列，区分任意有先后的两声就足以逐次辨认。
    此处不对经验本身能否给出这个次序作假定以外的推断。 -/
theorem orderedStrokes {T D : Type} (record : T → D) (before : T → T → Prop)
    (irr : ∀ i, ¬before i i)
    (tr : ∀ i j k, before i j → before j k → before i k)
    (compare : ∀ i j, before i j ∨ i = j ∨ before j i) :
    (∃ R : D → D → Prop, (∀ a, ¬R a a) ∧
      (∀ a b c, R a b → R b c → R a c) ∧
      ∀ i j, R (record i) (record j) ↔ before i j) ↔
    ∀ i j, before i j → record i ≠ record j := by
  constructor
  · rintro ⟨R,noLoop,_,h⟩ i j b e
    have loop := (h i j).mpr b
    rw [e] at loop
    exact noLoop _ loop
  · intro separates
    have same : ∀ i j, record i = record j → i = j := by
      intro i j e
      rcases compare i j with h | h | h
      · exact absurd e (separates i j h)
      · exact h
      · exact absurd e.symm (separates j i h)
    apply (recoverOrder record before irr tr).mpr
    intro i i' j j' hi hj
    rw [same i i' hi, same j j' hj]

end Recheck.RussellStudy
