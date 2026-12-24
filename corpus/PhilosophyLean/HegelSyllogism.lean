/-!
# 黑格尔，《哲学全书》1830，§§ 183–185（GW 20, 193–195）

《小逻辑》§183 使个别 E 通过一个特殊的质 B 与普遍规定 A 相联。
这里把 E 写作个体 x，将 B、A 解释为谓词。firstFigure 取出大前提
对 x 的实例。§184 接着问为何偏偏选取这个方面作为中项。
twoMiddles 改换中项，oneMiddleTwoUniversals 保留中项而改变普遍项。
两次推论可以同时成立。§184 附释还说选取另一中项会走到相反的规定。
将“相反”暂读成谓词及其否定时，冲突已见于前提的合取。
原文追问哪一方面更为本质。这一步还需要比较选取中项的根据。

§185 附释追问每个前提本身怎样得到证明。若都要再由两个前提中介，
所需的证明数目在每一步翻倍。Grounding 只收有限树，并已把直接前提
设作叶子。末项定理只说明在任何这样的有限树里总能找到一个叶子。
§189 又转到推论各格互相预设的圆圈。树形展开没有处理这种相互关系。
德文正文及附释可按 GW 20 节号核读。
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
