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

眼前这朵玫瑰的例子见 AA V 215.21–30。对许多朵作比较才另有一般的逻辑判断。
AA V 216.9–22 区分普遍声音的理念与别人实际赞同。称一物为美，向每个人
期待赞同。例中把此项期待写进 claimsAssent 的取值。听者反对、另一朵未评，
是为检查范围另设的情形。此构造只显示提出要求与遇到异议可以并行。
这次要求是否正当，还要看判断者能否把对象恰当地归摄于共有的主观条件。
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

inductive Rose where
  | inView
  | another
  deriving DecidableEq

inductive Verdict where
  | beautiful
  | rejectsBeauty
  | unjudged
  deriving DecidableEq

structure Judgments (Agent Object : Type) where
  verdict : Agent → Object → Verdict
  claimsAssent : Agent → Object → Agent → Prop

/-- §8, scope of the claim made in calling a particular object beautiful. -/
def AddressesEveryone {Agent Object : Type} (j : Judgments Agent Object) : Prop :=
  ∀ judge object, j.verdict judge object = .beautiful →
    ∀ listener, j.claimsAssent judge object listener

private def roseVerdict : Person → Rose → Verdict
  | .speaker, .inView => .beautiful
  | .listener, .inView => .rejectsBeauty
  | _, .another => .unjudged

/-- Everyone is addressed about this rose. One hearer dissents, and the second rose is open. -/
theorem particular_rose_and_dissent :
    ∃ j : Judgments Person Rose, AddressesEveryone j ∧
      j.verdict .speaker .inView = .beautiful ∧
      (∀ hearer, j.claimsAssent .speaker .inView hearer) ∧
      j.verdict .listener .inView = .rejectsBeauty ∧
      (∀ judge, j.verdict judge .another = .unjudged) ∧
      ¬ j.claimsAssent .speaker .another .listener := by
  let j : Judgments Person Rose := {
    verdict := roseVerdict
    claimsAssent := fun judge rose _ => roseVerdict judge rose = .beautiful }
  refine ⟨j, fun _ _ verdict _ => verdict, rfl, fun _ => rfl, rfl, ?_, ?_⟩
  · intro judge
    cases judge <;> rfl
  · intro claim
    exact Verdict.noConfusion claim

end Taste
end PhilosophyLean.KantPracticalJudgment
