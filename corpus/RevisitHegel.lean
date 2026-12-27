import PhilosophyLean

/-!
# 黑格尔四书的补充检验

原文页码与段号沿用各书。下列各节解释原文中的哪一步引出一项检验，
并标明为运行检验而加入的条件。C13–C24 仍可按原编号回查。
-/
set_option autoImplicit false
namespace PhilosophyLean.RevisitHegel

section Recognition

/- 《精神现象学》GW 9, 109–110、113。每一方都看见另一方做同样的事。
C13 的 Mutual 记两项行动，C14 记谁在行动。若再问行动者能看出什么，
需要给出各自所见。这里以能否排除对方并未回应的场合作为最低检验。
尚须解释各方的行动如何彼此制约，特别是主人对自己与对他人的不同做法。 -/
variable {A W O : Type}

def SeesResponse (act : W → A → A → Prop) (view : A → W → O)
    (w : W) (a b : A) : Prop :=
  ∀ v, view a v = view a w → act v b a

/-- 沿用原有行动和同一对参与者。若关于自己的行动没有疑问，
新增的辨别要求恰好落在对方没有回应的单向场合。 -/
theorem responseAtIssue {act : W → A → A → Prop} {view : A → W → O}
    {w : W} {a b : A} (actual : Spirit.Mutual (act w) a b)
    (own : ∀ v, view a v = view a w → (act v a b ↔ act w a b)) :
    SeesResponse act view w a b ↔
      ∀ v, act v a b → ¬ act v b a → view a v ≠ view a w := by
  constructor
  · exact fun sees v _ missing same => missing (sees v same)
  · intro distinguishes v same
    apply Classical.byContradiction
    exact fun missing => distinguishes v ((own v same).mpr actual.1) missing same

/-- GW 9, 111–112。C15 限定在同一时刻。早先的相互承认仍可由过去的行动见证，
死亡阻断的是在所考察时刻由双方继续给出承认。先前有过承认是本例的附加条件。 -/
theorem pastAndPresent {Time : Type} {act : Time → A → A → Prop}
    {alive : Time → A → Prop} {a b : A} {earlier now : Time}
    (acts : ∀ t x y, act t x y → alive t x)
    (past : Spirit.Mutual (act earlier) a b) (dead : ¬ alive now b) :
    earlier ≠ now ∧ (∃ t, Spirit.Mutual (act t) a b) ∧ ¬ Spirit.Mutual (act now) a b := by
  have lost := Spirit.death_breaks_recognition (a := a) (acts now) dead
  exact ⟨fun eq => lost (eq ▸ past), ⟨earlier, past⟩, lost⟩

end Recognition

section Syllogisms

/- 《哲学全书》§574 的逻辑已在具体内容中得到证实。§§575–577 三处中项各有作用。
C16–C18 把每一项带回原位，因而须有双射。这里另试一项较弱的解释。
让同一规定通过多种自然形态得到表现。每项都有位置，沿着一组三项可从任一处
回到自身。仅有这项要求时，能否用单值函数列出所有这样的中介？ -/
variable {U K : Type}

/-- u 表示所考察的规定，k 表示在自然中的呈现差别。
任意两种不同的呈现已经足以使单值函数遗漏一种。 -/
theorem severalPresentations (u : U) {k j : K} (two : k ≠ j) :
    ∃ mediates : U → U × K → U → Prop,
      (∀ l, ∃ n s, mediates l n s) ∧
      (∀ n, ∃ s l, mediates l n s) ∧
      (∀ s, ∃ l n, mediates l n s) ∧
      (∀ l n s, mediates l n s → l = n.1 ∧ n.1 = s) ∧
      ¬ ∃ f : U → U × K, ∀ l n s, mediates l n s → f l = n := by
  refine ⟨fun l n s => l = n.1 ∧ n.1 = s,
    fun l => ⟨(l,k), l, rfl, rfl⟩, fun n => ⟨n.1, n.1, rfl, rfl⟩,
    fun s => ⟨s, (s,k), rfl, rfl⟩, fun _ _ _ h => h, ?_⟩
  rintro ⟨f, covers⟩
  have first := covers u (u,k) u ⟨rfl,rfl⟩
  have other := covers u (u,j) u ⟨rfl,rfl⟩
  exact two (congrArg Prod.snd (first.symm.trans other))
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
