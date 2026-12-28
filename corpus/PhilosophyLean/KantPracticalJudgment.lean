/-!
# 康德论实践原则的效力范围与鉴赏判断的普遍性

## 《实践理性批判》§1

1788 年初版第 [35]–36 页（影像 0043–0044），学院版 AA 5:19.7–23。
https://www.korpora.org/kant/aa05/019.html

§1 的例子是受辱必报。一个人可以采纳这项准则，同时明白它不能成为实践法则。
采纳和认定准则能否普遍适用都以原例中的主体为主词。

## 《判断力批判》§8

1790 年初版第 22–26 页（影像 0086–0090），学院版 AA 5:214–216。
https://www.korpora.org/kant/aa05/215.html 和 https://www.korpora.org/kant/aa05/216.html

康德称眼前这朵玫瑰美，向每个人要求赞同。全称量词作用于判断者，所评判的仍是这朵玫瑰。
由比较许多单称判断形成的类判断，见 AA V 215。同意要求和实际赞同的区分，见 AA V 216。
-/

namespace PhilosophyLean.KantPracticalJudgment

inductive Person where
  | speaker
  | listener
  deriving DecidableEq

namespace Practical

/-- AA V 19. The adoption and the recognition belong to the very same subject in Kant’s
example. -/
theorem revengeAsAPersonalMaxim :
    ∀ (X : Type) (adoptsRevenge recognizesConflict regardsAsLaw : X → Prop), (∀ (x : X),
      (recognizesConflict x) → ¬regardsAsLaw x) → (∃ (x : X), (adoptsRevenge x) ∧
      (recognizesConflict x)) → ∃ (x : X), (adoptsRevenge x) ∧ ¬regardsAsLaw x := by
  intro X adoptsRevenge recognizesConflict regardsAsLaw criterion ex
  obtain ⟨x,a,b⟩ := ex
  exact ⟨x,a,criterion x b⟩

end Practical

namespace Taste

inductive Verdict where
  | beautiful
  | rejectsBeauty
  | unjudged
  deriving DecidableEq

/-- AA V 215–216. If calling an object beautiful lays claim to every judge’s assent and this
rose is called beautiful, the claim addresses every judge concerning this rose. -/
theorem assentForThisRose :
    ∀ (A X : Type) (beautiful : X → Prop) (claims : X → A → Prop) (rose : X), (∀ (x : X),
      (beautiful x) → (∀ (a : A), (claims x a))) → (beautiful rose) → (∀ (a : A), (claims rose a)) := by
  intro A X beautiful claims rose h b
  exact h rose b

end Taste
end PhilosophyLean.KantPracticalJudgment
