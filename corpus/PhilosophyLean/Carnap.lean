/-!
# 卡尔纳普《世界的逻辑构造》§§11–12

德文初版由 Weltkreis-Verlag 于 1928 年出版。CMU 项目重排本第一份 PDF 的第 24–25 页
对应书页 13–14。§11 用箭头图说明关系的同构。§12 说明何以更换编号后仍能从
有序对清单重画同一个图，又以图中每一条箭头都有反向箭头说明关系的对称性。
原文：https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%201-109.pdf#page=24

在卡尔纳普的箭头图中，点取自实际参加关系的元素。本模块将重新编号写作点集间的双射，
每对点之间是否有箭头在双射下保持一致。
`symmetry_iff` 从此条件推出对称性在两边同时成立。卡尔纳普还问，哪些形式性质
合起来足以确定一个结构。第二条定理给出一个两点反例：在同样两个点上，
只画自环和只画两个点间的双向箭头都得到对称关系，但两者的图形不同。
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

/-- 同为对称关系不足以确定结构。相等关系在每一点有自环，不等关系没有自环。 -/
theorem symmetry_alone_does_not_fix_structure :
    IsSymmetric (fun x y : Bool => x = y) ∧
    IsSymmetric (fun x y : Bool => x ≠ y) ∧
    ¬ Nonempty (RelationIso (fun x y : Bool => x = y) (fun x y : Bool => x ≠ y)) := by
  refine ⟨fun _ _ edge => edge.symm, fun _ _ edge rev => edge rev.symm, ?_⟩
  intro ⟨iso⟩
  have different := (iso.edge_iff false false).mp rfl
  exact different rfl

end PhilosophyLean.Carnap
