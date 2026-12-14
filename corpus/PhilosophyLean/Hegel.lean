/-!
# Hegel, Phänomenologie des Geistes, I. Die sinnliche Gewißheit

GW 9, 64–65，夜里写下“现在是夜晚”，到中午重读。
https://www.hegel-system.de/de/werke/03/03-01.htm
https://hegel.idealismedition.com/de

“保存”如何理解影响论证。下面区分重新用“现在”指示阅读时刻与追溯
书写时刻两种操作。两种模型的差异用于检查解释；黑格尔原文从日夜之
消逝转向“现在”在否定中的维持，再把这种规定称为普遍者。这里检验
书写实验及两种读法各自的后果。代码中的时刻类型不充当“普遍者”的证明。
-/

namespace PhilosophyLean.Hegel

inductive Moment where
  | night
  | noon
  deriving DecidableEq

def isNight (moment : Moment) : Prop := moment = .night

/-- Apply the same expression to the occasion on which it is read. -/
def reapplied (reading : Moment) : Prop := isNight reading

/-- Recall what was asserted on the occasion on which the words were written. -/
def recorded (writing _reading : Moment) : Prop := isNight writing

theorem night_assertion : reapplied .night := rfl

theorem noon_rereading : ¬ reapplied .noon := by
  change Moment.noon ≠ Moment.night
  decide

/-- No single truth value can agree with every reapplication in this experiment. -/
theorem no_constant_truth_of_reapplication :
    ¬ ∃ fixed : Prop, ∀ reading, reapplied reading ↔ fixed := by
  rintro ⟨fixed, agrees⟩
  have nightTrue : fixed := (agrees .night).mp night_assertion
  exact noon_rereading ((agrees .noon).mpr nightTrue)

/-- Recalling the written assertion preserves its truth across reading occasions. -/
theorem recorded_content_stable (writing first second : Moment) :
    recorded writing first ↔ recorded writing second := Iff.rfl

theorem readings_diverge_at_noon :
    recorded .night .noon ∧ ¬ reapplied .noon :=
  ⟨rfl, noon_rereading⟩

end PhilosophyLean.Hegel
