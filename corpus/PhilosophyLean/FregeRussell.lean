/-!
# 弗雷格的等数关系与罗素对定摹状词的分析

两个命名空间分别重建一处文本。两处所用的谓词类型各自承担不同的解释工作。
-/

namespace PhilosophyLean.Frege

universe u

/-- 《算术基础》§§71–73 的“双向唯一对应”。两端使用概念的子类型，
因此关系的输入已经满足所论概念。对应关系本身可以是任意关系。 -/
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

/-- §73 原书第 86 页给出的关系合成，见证是落在中间概念下的对象。 -/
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

/-- 以固定对象域上的二阶谓词表示“与 F 等数”的外延。 -/
def numberExtension (F : α → Prop) : (α → Prop) → Prop := fun H => Equinumerous H F

/-- 弗雷格，Die Grundlagen der Arithmetik (1884)，§73 末，原书第 85–86 页。
第一方向将 H→F 和 F→G 的对应复合。第二方向将 H→G 和 G→F 的对应复合。
本定理重建 §73 明写的两个方向，量化范围限于给定对象域上的概念。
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

/-- 《数学哲学导论》第 XVI 章，1920 年版第 175–176 页。
三项条件依原书次序排列。以 F 表示“写了《威弗利》”，以 G 表示“是苏格兰人”。 -/
def threeClauses (F G : α → Prop) : Prop :=
  (∃ x, F x) ∧ (∀ x y, F x → F y → x = y) ∧ (∀ x, F x → G x)

/-- 第 176–177 页的简式。定摹状词在整句中消去，以同一见证同时满足刻画与述谓。 -/
def descriptionHolds (F G : α → Prop) : Prop :=
  ∃ c, (∀ x, F x ↔ x = c) ∧ G c

/-- 原书先分出存在、唯一与述谓，再把三项合并。这里检验两个写法何以等价。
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

/-- 第 175 页。描述没有实例时，单称述谓句为假，包括把“与自身相同”作为述谓。 -/
theorem emptyDescription {F : α → Prop} (noInstance : ∀ x, ¬ F x) (G : α → Prop) :
    ¬ descriptionHolds F G := by
  intro h
  obtain ⟨c, only, _⟩ := h
  exact noInstance c ((only c).mpr rfl)

end PhilosophyLean.Russell
