/-!
# Kant, Kritik der reinen Vernunft, Einleitung IV

《纯粹理性批判》导论 IV。A6–7/B10–11 的例子，另读 B12，学院版 AA III 33.13–35.13。
https://www.korpora.org/kant/aa03/033.html
https://www.korpora.org/kant/aa03/034.html 和 https://www.korpora.org/kant/aa03/035.html

康德以广延与重量举例。AA III 35 还列出不可入性、形状等概念标志。
bodyConcept 先放入广延，省去其余标志。广延随概念而有在这里已由定义给出。
重量来自回看经验时发现的联系。weight_left_open 中缺少重量的描述仅限于
概念分析。RevisitKant.empiricalAddition 另用一批经验记录表出增加谓词的一步。
-/

namespace PhilosophyLean.Kant

/-- A description meets every mark in the conceptual specification. -/
def Realizes {Mark : Type} (description concept : Mark → Prop) : Prop :=
  ∀ feature, concept feature → description feature

/-- Quantification over freely extensible descriptions, including the minimal one. -/
theorem forced_iff_contained {Mark : Type} (concept : Mark → Prop) (feature : Mark) :
    (∀ description, Realizes description concept → description feature) ↔ concept feature := by
  constructor
  · intro forced
    exact forced concept (fun _ h => h)
  · intro contained description realizes
    exact realizes feature contained

/-- Two marks selected for comparison. Kant also names impenetrability and shape. -/
inductive Mark where
  | extension
  | weight
  deriving DecidableEq

def bodyConcept (feature : Mark) : Prop := feature = .extension

theorem extension_follows_from_body (description : Mark → Prop)
    (body : Realizes description bodyConcept) : description .extension :=
  body .extension rfl

/-- Descriptions can differ on weight under this projection. Neither is a physical observation. -/
theorem weight_left_open :
    (∃ description, Realizes description bodyConcept ∧ description .weight) ∧
    (∃ description, Realizes description bodyConcept ∧ ¬ description .weight) := by
  constructor
  · exact ⟨fun _ => True, fun _ _ => True.intro, True.intro⟩
  · refine ⟨bodyConcept, fun _ h => h, ?_⟩
    change Mark.weight ≠ Mark.extension
    decide

/-- The single record in this example has weight by construction. -/
theorem universal_agreement_without_containment :
    ∃ population : Unit → Mark → Prop,
      (∀ x, Realizes (population x) bodyConcept) ∧
      (∀ x, population x .weight) ∧ ¬ bodyConcept .weight := by
  refine ⟨fun _ _ => True, fun _ _ _ => True.intro, fun _ => True.intro, ?_⟩
  change Mark.weight ≠ Mark.extension
  decide

end PhilosophyLean.Kant
