/-!
# MacFarlane：使用时间与评估时间

John MacFarlane, *Assessment Sensitivity* (Oxford, 2014)，第三章，书页 63，
式 (21)–(22)；书页 64，注 29；书页 66，例 (25)–(26)。
作者授权下载页：https://www.johnmacfarlane.net/books.html 。

作者用 now 和为比较而造的词 noy 考察两个时间指示词。例 (25) 和 (26) 共用
“苏格拉底坐着”这个谓词。此处固定世界、对象和赋值，只保留原语义条款里的三个
时间位置：使用时间、评估时间与求值索引的时间。`atUse` 与 `atAssessment`
把第三个位置分别换成前两个位置之一。

`useTimeVaries` 等是这个模型的检验条件。每次检验只改变一个输入。原书注 29
要求对实际语境中的依赖给出解释；此例的解释来自两条算子的求值规则。
最后一条引理是本项目的推论：只在使用与评估同时发生的场景中比较两句，
两句总会同真同假。要区分它们，须让两个时间分开，且基础谓词的真值随时间改变。
-/

namespace PhilosophyLean.MacFarlane

abbrev TemporalFormula (Time : Type) := Time → Time → Time → Bool

def atUse {Time : Type} (φ : TemporalFormula Time) : TemporalFormula Time :=
  fun useTime assessmentTime _ => φ useTime assessmentTime useTime

def atAssessment {Time : Type} (φ : TemporalFormula Time) : TemporalFormula Time :=
  fun useTime assessmentTime _ => φ useTime assessmentTime assessmentTime

def temporalAtom {Time : Type} (sitting : Time → Bool) : TemporalFormula Time :=
  fun _ _ indexTime => sitting indexTime

def useTimeVaries {Time : Type} (φ : TemporalFormula Time) : Prop :=
  ∃ u₁ u₂ a i, φ u₁ a i ≠ φ u₂ a i

def assessmentTimeVaries {Time : Type} (φ : TemporalFormula Time) : Prop :=
  ∃ u a₁ a₂ i, φ u a₁ i ≠ φ u a₂ i

/-- 例 (25) 和 (26)：苏格拉底在两个时刻的姿势有异，足以区分两种时间依赖。 -/
theorem sitting_time_sensitivity {Time : Type} (sitting : Time → Bool)
    (changes : ∃ t₁ t₂, sitting t₁ ≠ sitting t₂) :
    (useTimeVaries (atUse (temporalAtom sitting)) ∧
      ¬ assessmentTimeVaries (atUse (temporalAtom sitting))) ∧
    (assessmentTimeVaries (atAssessment (temporalAtom sitting)) ∧
      ¬ useTimeVaries (atAssessment (temporalAtom sitting))) := by
  obtain ⟨t₁, t₂, differ⟩ := changes
  constructor
  · constructor
    · exact ⟨t₁, t₂, t₁, t₁, differ⟩
    · rintro ⟨_, _, _, _, unequal⟩
      exact unequal rfl
  · constructor
    · exact ⟨t₁, t₁, t₂, t₁, differ⟩
    · rintro ⟨_, _, _, _, unequal⟩
      exact unequal rfl

/-- 两个语境取同一时间时，两种算子对任一公式给出相同的值。 -/
theorem agree_on_coincident_times {Time : Type} (φ : TemporalFormula Time) (t i : Time) :
    atUse φ t t i = atAssessment φ t t i := rfl

/-- 单看同时评估的结果不足以识别该算子：两句在每个对角点都同值，却能在对角线外分开。 -/
theorem diagonal_agreement_with_off_diagonal_difference {Time : Type} (sitting : Time → Bool)
    (changes : ∃ t₁ t₂, sitting t₁ ≠ sitting t₂) :
    (∀ t i, atUse (temporalAtom sitting) t t i = atAssessment (temporalAtom sitting) t t i) ∧
    (∃ u a i, atUse (temporalAtom sitting) u a i ≠ atAssessment (temporalAtom sitting) u a i) := by
  constructor
  · exact agree_on_coincident_times (temporalAtom sitting)
  · obtain ⟨t₁, t₂, differ⟩ := changes
    exact ⟨t₁, t₂, t₁, differ⟩

end PhilosophyLean.MacFarlane
