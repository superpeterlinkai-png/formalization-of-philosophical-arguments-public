/- Excerpt of corpus/PhilosophyLean/KantCritiques.lean, commit 89e63c74cff8a2f6351a5f0ebb9caed0ac3f601b.
   Lines 785-810 and 838-875. Page numbers in these source comments are first-edition pages. -/
namespace PhilosophyLean.KantCritiques.KpV
/- 1788 年初版第 5 页注与第 29–32 页。自由是道德律的存在根据，
道德律是我们认识自由的根据。刻意分开立法条件与我们承认该条件的理由。
第 35–49 页 §§1–4。固定一个行动处境，A 是理性者，I 仅变化
好恶等主观条件，不改变义务所系的事实。valid 记效力，非实际服从。 -/
variable {A I W : Type}

def Universal (valid : A → I → Prop) := ∀ a i, valid a i

def Material (valid : A → I → Prop) : Prop :=
  ∃ (desires : A → I → Prop), (∀ a i, valid a i → desires a i) ∧
    ∃ a i, ¬ desires a i

theorem materialCannotLegislate {valid : A → I → Prop} (m : Material valid) :
    ¬ Universal valid := by
  obtain ⟨_,needs,a,i,no⟩ := m
  exact fun law => no (needs a i (law a i))

/- 该推理用到了可无此欲求的条件。若结论仅从欲求事实的普遍性
引出，下面的两个效力函数在实际条件上相同，在条件变化后却分离。 -/
theorem actualAgreement (a : A) :
    ∃ v w : A → Bool → Prop, (∀ x, v x true ↔ w x true) ∧
      Universal v ∧ Material w ∧ ¬ Universal w := by
  let w : A → Bool → Prop := fun _ i => i = true
  have mat : Material w := ⟨w,fun _ _ h => h,a,false,Bool.noConfusion⟩
  exact ⟨fun _ _ => True,w,fun _ => ⟨fun _ => rfl,fun _ => True.intro⟩,
    fun _ _ => True.intro,mat,materialCannotLegislate mat⟩

/- §§5–8，第 51–59 页。把充分决定意志的理由分为质料或立法形式。
以下只证明在这个穷尽二分下，排除质料后只剩形式。把对质料理由的独立
解释为超验自由还需 §5 所说的感性因果论。 -/
inductive Ground where
  | matter | form

def Independent (determines : Ground → Prop) := ¬ determines .matter
def FormAlone (determines : Ground → Prop) := ∀ g, determines g ↔ g = .form

theorem reciprocal {d : Ground → Prop} (determinate : ∃ g, d g) :
    FormAlone d ↔ Independent d := by
  constructor
  · intro form matter
    exact Ground.noConfusion ((form .matter).mp matter)
  · intro free g
    have f : d .form := by
      obtain ⟨g,h⟩ := determinate
      cases g with
      | matter => exact False.elim (free h)
      | form => exact h
    cases g with
    | matter => exact ⟨fun h => False.elim (free h),fun e => Ground.noConfusion e⟩
    | form => exact ⟨fun _ => rfl,fun _ => f⟩

/- §7 的 Factum（第 54–56 页）在证明中是 conscious 输入。
第 72–87 页的演绎方向由法则到自由。第 159–175 页再用第一批判中
经验与理知两种考察的区分。正面说明理知因果如何作用仍欠缺。 -/
structure Legislation (A I : Type) where
  valid : A → I → Prop
  determines : Ground → Prop
  determinate : ∃ g, determines g
  byDesire : determines .matter → Material valid

theorem autonomy (l : Legislation A I) (conscious : Universal l.valid) :
    FormAlone l.determines ∧ Independent l.determines := by
  have free : Independent l.determines :=
    fun m => materialCannotLegislate (l.byDesire m) conscious
  exact ⟨(reciprocal l.determinate).mpr free,free⟩

end PhilosophyLean.KantCritiques.KpV
