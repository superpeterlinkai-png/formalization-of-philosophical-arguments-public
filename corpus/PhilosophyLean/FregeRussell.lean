/-!
# 弗雷格的等数关系与罗素对定摹状词的分析

弗雷格用对应说明怎样重认一个数。罗素考察以描述替换名字时整句说了什么。
-/

namespace PhilosophyLean.Frege

universe u

/-- 《算术基础》§§71–73。把两端限于概念的子类型，再要求双向覆盖、双向唯一。
§72 对给定关系的唯一性遍及全域。两种存在断言的关系见 Correspondence.unrestricted。 -/
structure Matching (X Y : Type u) where
  relates : X → Y → Prop
  hasRight (x : X) : ∃ y, relates x y
  hasLeft (y : Y) : ∃ x, relates x y
  uniqueRight {x y z} : relates x y → relates x z → y = z
  uniqueLeft {x y z} : relates x z → relates y z → x = y

variable {X Y Z : Type u}

def Matching.reverse (m : Matching X Y) : Matching Y X where
  relates y x := m.relates x y
  hasRight := m.hasLeft
  hasLeft := m.hasRight
  uniqueRight := m.uniqueLeft
  uniqueLeft := m.uniqueRight

/-- §73 第 86 页。子类型使中项落在中间概念之下。原书未限制合成公式里的中项，见 Correspondence.middle。 -/
def Matching.compose (first : Matching X Y) (second : Matching Y Z) : Matching X Z where
  relates x z := ∃ y, first.relates x y ∧ second.relates y z
  hasRight x := by
    obtain ⟨y, hxy⟩ := first.hasRight x
    obtain ⟨z, hyz⟩ := second.hasRight y
    exact ⟨z, y, hxy, hyz⟩
  hasLeft z := by
    obtain ⟨y, hyz⟩ := second.hasLeft z
    obtain ⟨x, hxy⟩ := first.hasLeft y
    exact ⟨x, y, hxy, hyz⟩
  uniqueRight := by
    intro x z₁ z₂ h₁ h₂
    obtain ⟨y₁, hxy₁, hy₁z⟩ := h₁
    obtain ⟨y₂, hxy₂, hy₂z⟩ := h₂
    cases first.uniqueRight hxy₁ hxy₂
    exact second.uniqueRight hy₁z hy₂z
  uniqueLeft := by
    intro x₁ x₂ z h₁ h₂
    obtain ⟨y₁, hxy₁, hy₁z⟩ := h₁
    obtain ⟨y₂, hxy₂, hy₂z⟩ := h₂
    cases second.uniqueLeft hy₁z hy₂z
    exact first.uniqueLeft hxy₁ hxy₂

variable {α : Type u}

def Equinumerous (F G : α → Prop) : Prop := Nonempty (Matching (Subtype F) (Subtype G))

/-- §§68、72。以二阶谓词表示数外延。§68 注 88 暂以“外延”已获理解为前提。 -/
def numberExtension (F : α → Prop) : (α → Prop) → Prop := fun H => Equinumerous H F

/-- 弗雷格，Die Grundlagen der Arithmetik (1884)，§73 末，原书第 85–86 页。
第一方向将 H→F 和 F→G 的对应复合。第二方向将 H→G 和 G→F 的对应复合。
§73 陈述两个方向，勾画第一方向的合成。这里补足唯一性和反向证明。
https://www.gutenberg.org/files/48312/48312-h/48312-h.htm -/
theorem sameMembersOfNumberExtension {F G : α → Prop} (h : Equinumerous F G) (H : α → Prop) :
    numberExtension F H ↔ numberExtension G H := by
  obtain ⟨fg⟩ := h
  constructor
  · intro hf
    obtain ⟨hf⟩ := hf
    exact ⟨hf.compose fg⟩
  · intro hg
    obtain ⟨hg⟩ := hg
    exact ⟨hg.compose fg.reverse⟩

/-- 成员条件相同，用 Lean 的函数外延性与命题外延性得到谓词相等。
此处的结果属于谓词类型。把数当作原对象域中的对象还需另作解释。 -/
theorem equalNumberExtensions {F G : α → Prop} (h : Equinumerous F G) :
    numberExtension F = numberExtension G := by
  apply funext
  intro H
  exact propext (sameMembersOfNumberExtension h H)

/-- 第 86 页脚注还提出逆命题。恒等关系给出 F 与自身的对应；将相等外延
代入这条成员断言，就得到 F 与 G 等数。这个具体证明补足脚注省略的步骤。 -/
theorem equinumerousOfEqualNumberExtensions {F G : α → Prop}
    (equal : numberExtension F = numberExtension G) : Equinumerous F G := by
  have identityMatch : Matching (Subtype F) (Subtype F) := {
    relates := Eq
    hasRight := fun x => ⟨x, rfl⟩
    hasLeft := fun y => ⟨y, rfl⟩
    uniqueRight := fun h₁ h₂ => h₁.symm.trans h₂
    uniqueLeft := fun h₁ h₂ => h₁.trans h₂.symm
  }
  have self : numberExtension F F := ⟨identityMatch⟩
  rw [equal] at self
  exact self

end PhilosophyLean.Frege

namespace PhilosophyLean.Russell

universe u
variable {α : Type u}

/-- 《数学哲学导论》XVI，第 173–176 页。直接用名字和说“《威弗利》的作者”有何差别？
后者要求确有作者、至多一位作者，且凡作者都满足述谓。例中 G 为“是苏格兰人”。 -/
def threeClauses (F G : α → Prop) : Prop :=
  (∃ x, F x) ∧ (∀ x y, F x → F y → x = y) ∧ (∀ x, F x → G x)

/-- 第 176–177 页的简式。定摹状词在整句中消去，以同一见证同时满足刻画与述谓。 -/
def descriptionHolds (F G : α → Prop) : Prop :=
  ∃ c, (∀ x, F x ↔ x = c) ∧ G c

/-- 第 176 页还说任取两项均不够。此处合并三项，删去各项的检验见 RevisitLanguage.eachClauseMatters。
https://www.gutenberg.org/files/41654/41654-h/41654-h.htm -/
theorem threeClausesIffDescription (F G : α → Prop) : threeClauses F G ↔ descriptionHolds F G := by
  constructor
  · intro h
    obtain ⟨⟨c, hc⟩, unique, predication⟩ := h
    refine ⟨c, ?_, predication c hc⟩
    intro x
    exact ⟨fun hx => unique x c hx hc, fun equal => equal ▸ hc⟩
  · intro h
    obtain ⟨c, only, gc⟩ := h
    refine ⟨⟨c, (only c).mpr rfl⟩, ?_, ?_⟩
    · intro x y hx hy
      exact ((only x).mp hx).trans ((only y).mp hy).symm
    · intro x hx
      exact ((only x).mp hx) ▸ gc

/-- 第 175、178 页。空描述在主出现时使整句为假。整句外再加否定时见 Book.kingScope。 -/
theorem emptyDescription {F : α → Prop} (noInstance : ∀ x, ¬ F x) (G : α → Prop) :
    ¬ descriptionHolds F G := by
  intro h
  obtain ⟨c, only, _⟩ := h
  exact noInstance c ((only c).mpr rfl)

end PhilosophyLean.Russell
