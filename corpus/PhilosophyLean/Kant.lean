/-!
# Kant, Kritik der reinen Vernunft, Einleitung IV

原文 A6–7/B10–11，学院版 AA III 33.13–34.25。
https://www.korpora.org/kant/aa03/033.html
https://www.korpora.org/kant/aa03/034.html

康德先问在主词概念中已经想到了什么，随后用广延与重量举例。
这里把概念分析已经揭示的标志记录为谓词 C；描述 v 可以再给出别的标志。
两者都取 Mark → Prop 方便比较，但在论证中作用不同。模型把标志之间
的依赖视为已经展开；如何从隐含的概念内容分析出这些标志，须由文本解释。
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

/-- The two features discussed in the example; other features are outside this projection. -/
inductive Mark where
  | extension
  | weight
  deriving DecidableEq

def bodyConcept (feature : Mark) : Prop := feature = .extension

theorem extension_follows_from_body (description : Mark → Prop)
    (body : Realizes description bodyConcept) : description .extension :=
  body .extension rfl

/-- Two completions of the same conceptual marks differ on weight. -/
theorem weight_left_open :
    (∃ description, Realizes description bodyConcept ∧ description .weight) ∧
    (∃ description, Realizes description bodyConcept ∧ ¬ description .weight) := by
  constructor
  · exact ⟨fun _ => True, fun _ _ => True.intro, True.intro⟩
  · refine ⟨bodyConcept, fun _ h => h, ?_⟩
    change Mark.weight ≠ Mark.extension
    decide

/-- In a population every body can satisfy a predicate that lies outside its concept. -/
theorem universal_agreement_without_containment :
    ∃ population : Unit → Mark → Prop,
      (∀ x, Realizes (population x) bodyConcept) ∧
      (∀ x, population x .weight) ∧ ¬ bodyConcept .weight := by
  refine ⟨fun _ _ => True, fun _ _ _ => True.intro, fun _ => True.intro, ?_⟩
  change Mark.weight ≠ Mark.extension
  decide

end PhilosophyLean.Kant
