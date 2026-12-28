/-!
# 卡尔纳普《世界的逻辑构造》§§11–12

CMU 德文重排本第一份 PDF 第 24–26 页对应书页 13–15。§11 的自环和双箭头
分别记录一项与自身的关系和两项之间的双向关系。§12 用编号后的有序对清单
重画箭头图，说明更换编号时保留的结构。
原文：https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=24

在卡尔纳普的箭头图中，点取自实际参加关系的元素。本模块将重新编号写作点集间的双射，
每对点之间是否有箭头在双射下保持一致。
`symmetry_iff` 从此推出对称性在重新编号时保持。
`renumberingField` 说明从两份清单可以复原相互对应的关系项范围。
-/

namespace PhilosophyLean.Carnap

universe u v

variable {α : Type u} {β : Type v}

/-- 图中的每一条有向边都有一条反向边。 -/
def IsSymmetric (R : α → α → Prop) : Prop :=
  ∀ x y, R x y → R y x

/-- 重新编号可以撤销；它保留并反映全部有向边（含自环）。 -/
structure RelationIso (R : α → α → Prop) (S : β → β → Prop) where
  forward : α → β
  backward : β → α
  leftInverse : ∀ x, backward (forward x) = x
  rightInverse : ∀ y, forward (backward y) = y
  edge_iff : ∀ x y, R x y ↔ S (forward x) (forward y)

theorem symmetry_iff {R : α → α → Prop} {S : β → β → Prop}
    (iso : RelationIso R S) : IsSymmetric R ↔ IsSymmetric S := by
  constructor
  · intro symmetricR x y edgeS
    have originalEdge : R (iso.backward x) (iso.backward y) := by
      apply (iso.edge_iff _ _).mpr
      simpa only [iso.rightInverse] using edgeS
    have reversedEdge := (iso.edge_iff _ _).mp (symmetricR _ _ originalEdge)
    simpa only [iso.rightInverse] using reversedEdge
  · intro symmetricS x y edgeR
    apply (iso.edge_iff y x).mpr
    exact symmetricS _ _ ((iso.edge_iff x y).mp edgeR)

/-- §§11–12，书页 13–15。由有序对清单认出实际参加关系的各项。 -/
theorem renumberingField {R : α → α → Prop} {S : β → β → Prop}
    (iso : RelationIso R S) (x : α) :
    (∃ y, R x y ∨ R y x) ↔
    (∃ z, S (iso.forward x) z ∨ S z (iso.forward x)) := by
  constructor
  · rintro ⟨y,h⟩
    exact ⟨iso.forward y, (or_congr (iso.edge_iff x y) (iso.edge_iff y x)).mp h⟩
  · rintro ⟨z,h⟩
    refine ⟨iso.backward z, ?_⟩
    rw [iso.edge_iff, iso.edge_iff, iso.rightInverse]
    exact h

end PhilosophyLean.Carnap
