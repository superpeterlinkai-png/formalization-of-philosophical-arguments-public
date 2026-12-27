namespace Recheck.LeibnizStudy

/-- 答阿尔诺，Janet I，第 594–596 页。运动传到身体，本身就有相应
    的知觉。经由身体表达别的运动，是把两步接起来的理由。 -/
theorem throughBody {U B M : Type} (reaches : U → B → Prop)
    (corresponds : B → M → Prop) (expresses : M → U → Prop)
    (passes : ∀ u, ∃ b, reaches u b)
    (perceived : ∀ b, ∃ m, corresponds b m)
    (connection : ∀ u b m, reaches u b → corresponds b m → expresses m u) :
    ∀ u, ∃ b m, reaches u b ∧ corresponds b m ∧ expresses m u := by
  intro u
  obtain ⟨b,hb⟩ := passes u
  obtain ⟨m,hm⟩ := perceived b
  exact ⟨b,m,hb,hm,connection u b m hb hm⟩

/-- 第 596 页。前后两刻各有物体和灵魂的状态。只取表中这一次针刺。
    matching 是两列按各自规律变化时仍保持相应的根据。 -/
theorem prickAtB {B S : Type} (b : B) (s : S)
    (motion : B → B) (succession : S → S) (expr : S → B → Prop)
    (prick : B → Prop) (pain : S → Prop)
    (atA : expr s b)
    (matching : ∀ x y, expr y x → expr (succession y) (motion x))
    (part : prick (motion b))
    (thisPain : ∀ y, expr y (motion b) → prick (motion b) → pain y) :
    expr (succession s) (motion b) ∧ pain (succession s) := by
  have atB := matching b s atA
  exact ⟨atB, thisPain _ atB part⟩

/-- 第 596–597 页。针在接近时给睡者的印象很轻。
    A 时所表达的是将要造成针刺的运动，所论原因是随后痛感的原因。 -/
theorem beforeThePrick {S : Type} (affected represented distinct ground : S → Prop)
    (sleep : ∃ s, affected s ∧ ¬ distinct s)
    (express : ∀ s, affected s → represented s)
    (internal : ∀ s, represented s → ground s) :
    ∃ s, represented s ∧ ¬ distinct s ∧ ground s := by
  obtain ⟨s,affectedAt,hidden⟩ := sleep
  have image := express s affectedAt
  exact ⟨s,image,hidden,internal s image⟩

/-- 《自然与恩典的原则》§12。若保持其余安排时，局部变好也会使整体
    更好，最优安排就不容许这种替换。两种比较都无需设为数值。 -/
theorem bestWithRestFixed {X Y : Type} (allowed : X → Y → Prop)
    (betterPart : X → X → Prop) (betterWhole : X → Y → X → Y → Prop)
    (a : X) (b : Y) (chosen : allowed a b)
    (optimal : ∀ x y, allowed x y → ¬ betterWhole x y a b)
    (improves : ∀ x, allowed x b → betterPart x a → betterWhole x b a b) :
    (allowed a b ∧ ∀ x, allowed x b → ¬ betterPart x a) ∧
      ∀ x y, allowed x y → betterPart x a → y ≠ b := by
  have localMax : ∀ x, allowed x b → ¬ betterPart x a :=
    fun x hx h => optimal x b hx (improves x hx h)
  refine ⟨⟨chosen, localMax⟩, ?_⟩
  rintro x _ h gain rfl
  exact localMax x h gain

/-- 《神义论》第一部 §§8–10。指定已受造的世界，依智慧选择最好者，
    再说明为什么称另一个世界较差还须用到偏取的理由。 -/
theorem fromTheChoice {W : Type} (made : W → Prop) (asGood ground : W → W → Prop)
    (wisdom : ∀ x, made x → ∀ y, asGood x y)
    (reason : ∀ x, made x → ∀ y, y ≠ x → ground x y)
    (fitness : ∀ x y, asGood x y → asGood y x → ¬ ground x y)
    (a : W) (created : made a) :
    ∀ y, y ≠ a → asGood a y ∧ ¬ asGood y a := by
  intro y diff
  have superior := wisdom a created y
  exact ⟨superior, fun reverse => fitness a y superior reverse (reason a created y diff)⟩

end Recheck.LeibnizStudy
