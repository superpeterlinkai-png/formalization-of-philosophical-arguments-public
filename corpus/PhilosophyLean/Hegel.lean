/-!
# Hegel, Phänomenologie des Geistes, I. Die sinnliche Gewißheit

GW 9, 64–65，夜里写下“现在是夜晚”，到中午重读。
https://www.hegel-system.de/de/werke/03/03-01.htm
https://hegel.idealismedition.com/de

原文把写下的“现在”留到中午再看。日夜相继消逝，“现在”却在这次否定中
维持自身。黑格尔由此谈普遍者。reapplied 只检查重读时的真假。
另加的 recorded 把所指固定在写下这句话的时刻，稳定性随定义而来。
两个时刻取自这次实验。什么使“现在”在否定中维持自身，仍须解释。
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
