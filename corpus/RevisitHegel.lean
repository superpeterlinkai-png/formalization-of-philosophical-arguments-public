import PhilosophyLean

/-!
# 黑格尔四书的补充检验

原文页码与段号沿用各书。下列各节解释原文中的哪一步引出一项检验，
并标明为运行检验而加入的条件。C13–C24 仍可按原编号回查。
-/
set_option autoImplicit false
namespace PhilosophyLean.RevisitHegel

section Recognition

/- 《精神现象学》第 184 段，GW 9, 110。每一方都是另一方的中项。
   middle x y 读作 x 是 y 的中项。joins x y z 的次序为经 y 把 x 与 z 连接起来。 -/
variable {A : Type}

/-- 每一方所中介的两端都是另一方本身。取同一对自我意识，
    还可以记下各方以中项的身份出现于对方的返回中。 -/
theorem eachIsTheOthersMiddle (a b : A) (middle : A → A → Prop)
    (joins : A → A → A → Prop)
    (first : middle a b) (second : middle b a)
    (returns : ∀ x y, middle x y → joins y x y) :
    (middle a b ∧ joins a b a) ∧ (middle b a ∧ joins b a b) :=
  ⟨⟨first, returns b a second⟩, second, returns a b first⟩

/-- 第 188 段，GW 9, 112。黑格尔说意识的否定将所扬弃的保持下来，
    意识经受这次扬弃仍能存续。把这一存续要求用于因争斗而死的意识。 -/
theorem survivalThroughNegation {N : Type} (trial : N)
    (naturalDeath preserves : N → A → Prop) (persists : A → N → Prop)
    (fallen : ∃ x, naturalDeath trial x)
    (lost : ∀ n x, naturalDeath n x → ¬ persists x n)
    (kept : ∀ n x, preserves n x → persists x n) :
    ∃ x, naturalDeath trial x ∧ ¬ preserves trial x := by
  obtain ⟨x, death⟩ := fallen
  exact ⟨x, death, fun h => lost trial x death (kept trial x h)⟩

end Recognition

section Syllogisms

/- 1817 年初版 §477（第 287–288 页）。页末的 jenen 指精神。
接下文「使之为前提」，先说精神在推论中的位置。下一句改就精神自身来
说，称之为已经回到自身的总体。1830 年版 §577 对这一位置另有展开。 -/

/-- premise 指精神在此推论中的位置。merelyPresupposed 指就精神本身
仍只是一项预设。两处限定分别取自第 287 页末到第 288 页的两句。 -/
theorem spiritAsPresupposition {T : Type} (premise returnedTotality
    merelyPresupposed : T → Prop) (spirit : T)
    (place : premise spirit) (status : returnedTotality spirit)
    (returned : ∀ t, returnedTotality t → ¬merelyPresupposed t) :
    ∃ s, premise s ∧ returnedTotality s ∧ ¬merelyPresupposed s :=
  ⟨spirit,place,status,returned spirit status⟩

end Syllogisms

section Subsistence

/- 《法哲学原理》§§244–246。C19 取第 245 节中有关产品过剩的一句。
同一种使人能以劳动维生的安排 w，可以同时改变产量和吸收量。
C20 的两种救济依第 245 节限定。C21 取第 246 节寻求消费者的去向。 -/
variable {W : Type}

def ByWork (p d : Nat) (subsistenceByWork : W → Prop) (output absorbed : W → Nat) :=
  ∃ w, subsistenceByWork w ∧ p + output w - (d + absorbed w) ≤ p - d

/-- 用各项工作的产出与吸收量说明过剩如何加重时，两项量要同属一项安排。 -/
theorem workAndConsumption {p d : Nat} (prior : d ≤ p)
    (subsistenceByWork : W → Prop) (output absorbed : W → Nat) :
    ¬ ByWork p d subsistenceByWork output absorbed ↔
      ∀ w, subsistenceByWork w → absorbed w < output w := by
  constructor
  · intro none w livelihood
    apply (RightDevelopment.PublicCare.excess_grows prior (output w) (absorbed w)).mp
    exact Nat.lt_of_not_ge fun bound => none ⟨w, livelihood, bound⟩
  · rintro short ⟨w, livelihood, bound⟩
    have worse := (RightDevelopment.PublicCare.excess_grows prior (output w)
      (absorbed w)).mpr (short w livelihood)
    exact Nat.not_lt_of_ge bound worse

/-- §245。要在所说的两种办法中保持靠劳动维生的独立与荣誉，又不加重
生产上的困难，还得有一种办法免于该节所说的后果。这里逐项使用 C20，
量词不扩大到市民社会所特有的财力和能力的全部运用。 -/
theorem consequencesForTheExpedients
    (direct byWork secured withoutWork conflicts moreGoods worsens : W → Prop)
    (support : ∀ m, direct m → secured m ∧ withoutWork m)
    (honour : ∀ m, secured m → withoutWork m → conflicts m)
    (production : ∀ m, byWork m → moreGoods m)
    (aggravation : ∀ m, byWork m → moreGoods m → worsens m) :
    ¬ ∃ m, (direct m ∨ byWork m) ∧ ¬ conflicts m ∧ ¬ worsens m := by
  rintro ⟨m, proposal, independent, noWorse⟩
  have consequence := RightDevelopment.PublicCare.provisionAndItsConsequences
    W direct byWork secured withoutWork conflicts moreGoods worsens
    support honour production aggravation m proposal
  rcases consequence with s | w
  · exact independent s.2.2
  · exact noWorse w.2.2
end Subsistence

section Opening

/- 《逻辑学》GW 11, 33、36–38、43–45。C22 的内部区分和对外区分见纯有一节。
开端论证需要哪些前提，可以在区分方式的范围 M 尚未指定时检验。 -/
variable {F M X : Type}

/-- 每项规定引入某种区分、这种区分需要中介、开端排除相应中介。
只对实际引入的区分索取理由，无需预列所有可能的区分方式。 -/
theorem beginningWithOpenModes {p : F → Prop} {divides : F → M → Prop}
    {mediated : M → Prop} (marks : ∀ i, p i → ∃ m, divides i m)
    (requires : ∀ i m, divides i m → mediated m)
    (excludes : ∀ i m, divides i m → ¬ mediated m) : HegelLogic.EmptyContent p := by
  intro i present
  obtain ⟨m, h⟩ := marks i present
  exact excludes i m h (requires i m h)

/- C24 的两个位置由命名给出。GW 11, 44 写到各自消逝于对方。
把这里的消逝暂读成须有去处、不能留在原位、所列内容不变。
这三项都是解释假设。试问在任意多个位置中，它们何时能指定去处。 -/
def AllowedAt (v : X → F → Prop) (x : X) (r : X → X → Prop) :=
  (∃ z, r x z) ∧ ∀ z, r x z → x ≠ z ∧ HegelLogic.SameContent (v x) (v z)

/-- 给定一个同内容的他项 y。每个合条件的关系都指向 y，恰好要求
不存在另一个同内容的他项。证明选择一个已有候选作去处，不预设只有两项。 -/
theorem forcedDestination {v : X → F → Prop} {x y : X} (apart : x ≠ y)
    (agrees : HegelLogic.SameContent (v x) (v y)) :
    ((∃ r, AllowedAt v x r) ∧ ∀ r, AllowedAt v x r → r x y) ↔
      ∀ z, x ≠ z → HegelLogic.SameContent (v x) (v z) → z = y := by
  have single : ∀ z, x ≠ z → HegelLogic.SameContent (v x) (v z) →
      AllowedAt v x (fun _ t => t = z) := by
    intro z ne same
    exact ⟨⟨z, rfl⟩, fun t eq => eq.symm ▸ And.intro ne same⟩
  constructor
  · rintro ⟨_, forced⟩ z ne same
    exact (forced _ (single z ne same)).symm
  · intro unique
    refine ⟨⟨_, single y apart agrees⟩, ?_⟩
    rintro r ⟨⟨z, arrow⟩, test⟩
    obtain ⟨ne, same⟩ := test z arrow
    exact unique z ne same ▸ arrow

/-- 当位置只剩有与无时，有去处且不能停留，已足以给出两条箭头。
此步完全不用两项的内容。原文如何从每项自身说明消逝仍待论证。 -/
theorem twoPositions {r : HegelLogic.Pole → HegelLogic.Pole → Prop}
    (moves : ∀ x, ∃ y, r x y) (noRest : ∀ x, ¬ r x x) : HegelLogic.BothWays r := by
  obtain ⟨x, hx⟩ := moves .nothing
  obtain ⟨y, hy⟩ := moves .being
  constructor
  · cases x with
    | nothing => exact (noRest _ hx).elim
    | being => exact hx
  · cases y with
    | being => exact (noRest _ hy).elim
    | nothing => exact hy

end Opening
end PhilosophyLean.RevisitHegel
