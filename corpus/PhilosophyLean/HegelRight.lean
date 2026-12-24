/-!
# Hegel, Grundlinien der Philosophie des Rechts, §§36–38

§36 把尊重他人为人格说成法的命令。§38 考察抽象法在具体行动中规定什么：
权利给予 Erlaubniß 或 Befugniß，抽象法要求不得侵害人格及由人格而来者。
本文据初印本按段号引用，可与 https://www.grundlinien.de/ 或
https://www.hegel-system.de/de/werke/07/07-01.htm 的 §§36–38 对读。

§37 暂且撇开行使权利能给我什么好处。§38 把人格不得受侵犯列作约束。
这里用合规方案的存在解释许可，用所有合规方案都如此解释必须。
optional_exercise 另给一个不行使权利仍合规的见证。若只知道可以行使，
还没有这个见证。Course 的三个例子说明具体选择怎样满足这些前提。
-/

namespace PhilosophyLean.HegelRight

def Permitted {Course : Type} (lawful action : Course → Prop) : Prop :=
  ∃ choice, lawful choice ∧ action choice

def Required {Course : Type} (lawful action : Course → Prop) : Prop :=
  ∀ choice, lawful choice → action choice

/-- Non-exercise as a lawful alternative defeats an obligation to exercise. -/
theorem optional_exercise {Course : Type} {lawful exercise : Course → Prop}
    (mayExercise : Permitted lawful exercise)
    (mayForgo : Permitted lawful (fun choice => ¬ exercise choice)) :
    Permitted lawful exercise ∧ ¬ Required lawful exercise := by
  refine ⟨mayExercise, ?_⟩
  obtain ⟨choice, allowed, forgone⟩ := mayForgo
  exact fun compulsory => forgone (compulsory choice allowed)

inductive Course where
  | exerciseOwnRight
  | forgoThisExercise
  | violateAnothersRight
  deriving DecidableEq

/-- A local interpretation of the negative legal constraint of §38. -/
def lawfulHere (choice : Course) := choice ≠ .violateAnothersRight

def exerciseHere (choice : Course) := choice = .exerciseOwnRight

theorem exercise_optional_and_violation_excluded :
    (Permitted lawfulHere exerciseHere ∧ ¬ Required lawfulHere exerciseHere) ∧
    ¬ Permitted lawfulHere (fun choice => choice = .violateAnothersRight) := by
  constructor
  · apply optional_exercise
    · refine ⟨.exerciseOwnRight, ?_, rfl⟩
      change Course.exerciseOwnRight ≠ Course.violateAnothersRight
      decide
    · refine ⟨.forgoThisExercise, ?_, ?_⟩
      · change Course.forgoThisExercise ≠ Course.violateAnothersRight
        decide
      · change Course.forgoThisExercise ≠ Course.exerciseOwnRight
        decide
  · rintro ⟨_, allowed, injury⟩
    exact allowed injury

end PhilosophyLean.HegelRight
