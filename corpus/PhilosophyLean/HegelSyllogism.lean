/-!
# 黑格尔，《哲学全书》1830，§§ 183–185（GW 20, 193–195）

《小逻辑》论质的推论：E 为 Einzelnes，B 为作为中项的 Besonderes，
A 为 Allgemeines。§ 183 给出 E–B–A。这里把 E 写作个体 x，把质与
普遍规定写作个体上的谓词；从“大前提涵摄所有 B”取出它对 x 的实例。
§ 184 说明具体事物有多个方面可选作中项；同一中项本身也可归于
多个普遍规定。代码分别重建这两句话。两条路线所得规定可以相容。
若给出相反的结论，经典或直觉主义的通常谓词读法都会将冲突追溯到
所给前提。这里未从“有多个中项”推出矛盾。

§ 185 转向前提自身的根据。若坚持每个前提都要再由两个前提中介，
有限的展开必有未经下一次中介的端点。末项定理只用推论的二叉结构，
省略命题内容；它检验这项条件要求，与选择哪类前提可作根据分属两问。

原文定位：sources/Hegel/GW20_Enzyklopaedie_1830.xml；访问官网：
https://hegel.idealismedition.com/text.html?work=gw-20
-/

namespace PhilosophyLean.HegelSyllogism

variable {Entity : Type} {x : Entity} {M N U V : Entity → Prop}

/-- § 183. The singular falls under a universal through a particular quality. -/
theorem firstFigure (minor : M x) (major : ∀ a, M a → U a) : U x :=
  major x minor

/-- § 184, first route: the same individual has two available middle terms. -/
theorem twoMiddles (mx : M x) (nx : N x)
    (mu : ∀ a, M a → U a) (nv : ∀ a, N a → V a) : U x ∧ V x :=
  ⟨firstFigure mx mu, firstFigure nx nv⟩

/-- § 184, second route: even one middle term can lead to two universals. -/
theorem oneMiddleTwoUniversals (mx : M x)
    (mu : ∀ a, M a → U a) (mv : ∀ a, M a → V a) : U x ∧ V x :=
  ⟨firstFigure mx mu, firstFigure mx mv⟩

/-- § 184 Anmerkung, test of reading "Entgegengesetzten" as pointwise negation. -/
theorem opposedMajorsExcludeJointMinors
    (mu : ∀ a, M a → U a) (nNotU : ∀ a, N a → ¬ U a) : ¬ (M x ∧ N x) :=
  fun both => nNotU x both.2 (firstFigure both.1 mu)

/-- § 185. A finite outline of grounds, with a major and a minor at each inference. -/
inductive Grounding where
  | immediate
  | inference (major minor : Grounding)

def HasImmediatePremise : Grounding → Prop
  | .immediate => True
  | .inference major minor => HasImmediatePremise major ∨ HasImmediatePremise minor

theorem finiteGroundingHasImmediatePremise (tree : Grounding) : HasImmediatePremise tree := by
  induction tree with
  | immediate => exact True.intro
  | inference _ _ majorIH _ => exact Or.inl majorIH

end PhilosophyLean.HegelSyllogism
