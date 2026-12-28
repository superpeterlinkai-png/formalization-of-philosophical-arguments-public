/-!
# Kant, Kritik der reinen Vernunft, Einleitung IV

《纯粹理性批判》导论 IV。A6–7/B10–11 的例子，另读 B12，学院版 AA III 33.13–35.13。
https://www.korpora.org/kant/aa03/033.html
https://www.korpora.org/kant/aa03/034.html 和 https://www.korpora.org/kant/aa03/035.html

康德以广延与重量举例。AA III 35 还列出不可入性、形状等概念标志。
bodyConcept 收入原文在此明举的广延、不可入性和形状。重量来自康德
回看自己从中抽取物体概念的那一经验。RevisitKant.empiricalAddition
还把同一条件应用在一组非空的经验记录上。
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

/-- Kant lists three marks and then turns to weight as an empirical addition. -/
inductive Mark where
  | extension
  | impenetrability
  | shape
  | weight
  deriving DecidableEq

def bodyConcept (feature : Mark) : Prop :=
  feature = .extension ∨ feature = .impenetrability ∨ feature = .shape

theorem extension_follows_from_body (description : Mark → Prop)
    (body : Realizes description bodyConcept) : description .extension :=
  body .extension (Or.inl rfl)

open Mark

/-- AA III 34–35. These three marks are explicitly named in the introduction. The list is open
in Kant’s text. -/
theorem marksOfBody :
    ∀ (description : Mark → Prop), (Realizes description bodyConcept) → (description extension) ∧
      (description impenetrability) ∧ (description shape) := by
  intro description body
  exact ⟨body .extension (Or.inl rfl),body .impenetrability (Or.inr (Or.inl rfl)),body .shape (Or.inr (Or.inr rfl))⟩

/-- AA III 34–35. The attribution of weight is an empirical premise. The definition of the
selected marks is the same as in the preceding theorem. -/
theorem weightAddedFromExperience :
    ∀ (description : Mark → Prop), (Realizes description bodyConcept) → (description weight) →
      ((description extension) ∧ (description impenetrability) ∧ (description shape)) ∧
      (description weight) ∧ ¬bodyConcept weight := by
  intro description body observed
  exact ⟨marksOfBody description body,observed,by unfold bodyConcept; decide⟩

end PhilosophyLean.Kant
