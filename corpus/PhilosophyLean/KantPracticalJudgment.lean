/-!
# 康德论实践原则的效力范围与鉴赏判断的普遍性

## 《实践理性批判》§1

1788 年初版第 [35]–36 页（影像 0043–0044），学院版 AA 5:19.7–23。
https://korpora.org/kant/aa05/019.html

固定一条实践原则。`takesAsBinding a b` 记录 a 把这条原则的条件看作对 b 的意志有效。
形式化比较两种量词结构：每个人都把规则用于自己，以及某个人承认规则对每个
理性存在者的意志都有效。§1 的「只」限定主体如何看待有效性的范围。下面的
反例让两人各自只承认对自己的约束，检验由人人如此看待自己推到承认普遍效力
的步骤。该关系只表征被承认的范围；一个人作出承认的客观根据须另行说明。

## 《判断力批判》§8

1790 年初版第 22–26 页（影像 0086–0090），学院版 AA 5:214–216。
https://www.korpora.org/kant/aa05/216.html

康德举眼前这朵玫瑰为例，把评判者的范围同对象的范围分开，又谈到别人可以
拒绝对某一具体判断表示赞同。代码把说某一对象美、向谁要求赞同分别记下；
他人自己也说该对象美，才在例中记作实际赞同。把这三者联系起来的文本前提是：
说这一对象美时，评判者向每个人要求对这一对象的赞同。此处检验这项要求
在有分歧时能否成立。对要求本身的正当性，康德另有论证。
-/

namespace PhilosophyLean.KantPracticalJudgment

inductive Person where
  | speaker
  | listener
  deriving DecidableEq

namespace Practical

/-- The subject treats the condition as binding for their own will alone. -/
def OwnWillOnly {Agent : Type} (takesAsBinding : Agent → Agent → Prop) (a : Agent) : Prop :=
  ∀ b, takesAsBinding a b ↔ b = a

/-- The scope of validity that this subject recognizes extends to every rational agent. -/
def RecognizesUniversalScope {Agent : Type} (takesAsBinding : Agent → Agent → Prop)
    (a : Agent) : Prop :=
  ∀ b, takesAsBinding a b

/-- Everyone can regard the same rule as privately binding without recognizing universal scope. -/
theorem shared_private_rule :
    ∃ takesAsBinding : Person → Person → Prop,
      (∀ a, OwnWillOnly takesAsBinding a) ∧ (∀ a, takesAsBinding a a) ∧
      (∀ a, ¬ RecognizesUniversalScope takesAsBinding a) := by
  refine ⟨fun a b => b = a, fun _ _ => Iff.rfl, fun _ => rfl, ?_⟩
  intro a universal
  cases a with
  | speaker => exact Person.noConfusion (universal .listener)
  | listener => exact Person.noConfusion (universal .speaker)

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
