namespace Recheck.AristotleStudy

/-- 《分析后篇》I.13，78b13–27。第二格排除墙。
    再取一件呼吸者和一件不呼吸的动物，检验单凭是否为动物能辨认什么。
    后两件的存在由原文和《动物志》I.1 的例子提供，非由第二格推出。 -/
theorem wallAndBreath {X : Type} (animal breath wall : X → Prop)
    (belongs : ∀ x, breath x → animal x)
    (apart : ∀ x, wall x → ¬ animal x)
    (someBreath : ∃ x, breath x)
    (exceptional : ∃ y, animal y ∧ ¬ breath y) :
    (∀ x, wall x → ¬ breath x) ∧
    ¬ (∀ x, animal x → breath x) ∧
    ¬ ∃ f : Prop → Prop, ∀ x, f (animal x) ↔ breath x := by
  obtain ⟨x,b⟩ := someBreath
  obtain ⟨y,a,n⟩ := exceptional
  refine ⟨fun z w h => apart z w (belongs z h), fun all => n (all y a), ?_⟩
  rintro ⟨f,test⟩
  have eq : animal x = animal y := propext ⟨fun _ => a, fun _ => belongs x b⟩
  have yes := (test x).mpr b
  rw [eq] at yes
  exact n ((test y).mp yes)

/-- 《气象学》III.5，376b12–377a11。给定圆和一对直径端点后，
    两端相对地平面的有向高度之和等于圆心高度的两倍。
    这里只验地平面的截取。用整数记录高度，不由算术推出虹形或视线怎样折回。 -/
theorem horizon {X : Type} (height : X → Int) (opposite : X → X) (center : Int)
    (diameter : ∀ x, height x + height (opposite x) = 2 * center)
    (level : ∃ x, height x = center) :
    (center = 0 → ∀ x, (0 ≤ height x ↔ height (opposite x) ≤ 0)) ∧
    (center < 0 → (∀ x, 0 ≤ height x → height (opposite x) < 0) ∧
      ∃ x, height x < 0 ∧ height (opposite x) < 0) ∧
    ((∀ x, 0 ≤ height x ∨ 0 ≤ height (opposite x)) ↔ 0 ≤ center) := by
  obtain ⟨p,hp⟩ := level
  have flat := diameter p
  refine ⟨?_,?_,⟨?_,?_⟩⟩
  · intro h x
    have pair := diameter x
    omega
  · intro h
    refine ⟨?_,p,by omega,by omega⟩
    intro x hx
    have pair := diameter x
    omega
  · intro h
    have atP := h p
    omega
  · intro h x
    have pair := diameter x
    omega

/-- 《物理学》II.9，200a10–15、200b4–8。将锯的工作、齿形、材料
    依次写成必要条件。材料何时也足够，取决于反向两步是否都能成立。 -/
theorem saw {X : Type} (cuts teeth iron : X → Prop)
    (needsTeeth : ∀ x, cuts x → teeth x)
    (needsIron : ∀ x, teeth x → iron x) :
    (∀ x, ¬ iron x → ¬ cuts x) ∧
    ((∀ x, iron x → cuts x) ↔
      (∀ x, iron x → teeth x) ∧ (∀ x, teeth x → cuts x)) ∧
    ((∃ x, iron x ∧ ¬ teeth x) → ¬ (∀ x, iron x → cuts x)) := by
  refine ⟨fun x lack work => lack (needsIron x (needsTeeth x work)), ⟨?_,?_⟩,?_⟩
  · intro reverse
    exact ⟨fun x h => needsTeeth x (reverse x h),fun x h => reverse x (needsIron x h)⟩
  · rintro ⟨a,b⟩ x h
    exact b x (a x h)
  · rintro ⟨x,h,n⟩ reverse
    exact n (needsTeeth x (reverse x h))


/- 《诗学》14，1453b27–1454a8。行动限定为行将伤害亲属的情形。
   后两项分别在行动后与动手前认出。这里只列本段比较的四种，
   「临事认出」专指因认出而没有下手。 -/
namespace Drama

inductive Plot where
  | knowsStops
  | knowsActs
  | learnsAfter
  | learnsInTime

open Plot

def knew : Plot → Bool
  | knowsStops | knowsActs => true
  | learnsAfter | learnsInTime => false

def did : Plot → Bool
  | knowsActs | learnsAfter => true
  | knowsStops | learnsInTime => false

/-- 只列本段相邻的三次比较。用一个不对称的关系来读「较好」。 -/
def Comparisons (better : Plot → Plot → Prop) :=
  better knowsActs knowsStops ∧
  better learnsAfter knowsActs ∧
  better learnsInTime learnsAfter

/-- 三处比较可以同时满足。其余比较取相邻三项的传递结果。 -/
def order : Plot → Plot → Prop
  | knowsActs, knowsStops => True
  | learnsAfter, knowsActs | learnsAfter, knowsStops => True
  | learnsInTime, learnsAfter | learnsInTime, knowsActs | learnsInTime, knowsStops => True
  | _, _ => False

theorem consistent :
    Comparisons order ∧ (∀ x y, order x y → ¬ order y x) ∧
    (∀ x y z, order x y → order y z → order x z) := by
  refine ⟨⟨True.intro, True.intro, True.intro⟩, ?_, ?_⟩
  · intro x y; cases x <;> cases y <;> simp [order]
  · intro x y z; cases x <;> cases y <;> cases z <;> simp [order]

/-- 换成行动之前才认出这一路情节，动手与停手的次序倒过来。 -/
theorem switches (better : Plot → Plot → Prop)
    (asym : ∀ x y, better x y → ¬ better y x)
    (reading : Comparisons better) :
    better knowsActs knowsStops ∧ ¬ better learnsAfter learnsInTime ∧
    better learnsInTime learnsAfter ∧ ¬ better knowsStops knowsActs :=
  ⟨reading.1, asym _ _ reading.2.2, reading.2.2, asym _ _ reading.1⟩

/-- 只比较做与未做，无从在两种知情次序下都复现原判断。
    此处不先规定「做」较好或「未做」较好。 -/
theorem omission (better : Plot → Plot → Prop)
    (asym : ∀ x y, better x y → ¬ better y x)
    (reading : Comparisons better) :
    ¬ ∃ compare : Bool → Bool → Prop,
      ∀ p q, knew p = knew q → (better p q ↔ compare (did p) (did q)) := by
  rintro ⟨compare,matchup⟩
  have yes : compare true false := (matchup knowsActs knowsStops rfl).mp reading.1
  exact (switches better asym reading).2.1
    ((matchup learnsAfter learnsInTime rfl).mpr yes)

/-- 明知时，加害与停手这两种情形已有高下，只记动念时是否知情亦不够。 -/
theorem knowledgeAlone (better : Plot → Plot → Prop)
    (asym : ∀ x y, better x y → ¬ better y x)
    (reading : Comparisons better) :
    ¬ ∃ compare : Bool → Bool → Prop, ∀ p q, better p q ↔ compare (knew p) (knew q) := by
  rintro ⟨compare,matchup⟩
  have yes := (matchup knowsActs knowsStops).mp reading.1
  exact asym _ _ reading.1 ((matchup knowsStops knowsActs).mpr yes)

/-- 保留两栏时能无歧义地读回段中所列的一种情节。 -/
def reconstruct : Bool → Bool → Plot
  | true, true => knowsActs
  | true, false => knowsStops
  | false, true => learnsAfter
  | false, false => learnsInTime

theorem recover :
    (∀ p, reconstruct (knew p) (did p) = p) ∧
    ∀ k d, knew (reconstruct k d) = k ∧ did (reconstruct k d) = d := by
  constructor
  · intro p; cases p <;> rfl
  · intro k d; cases k <;> cases d <;> exact ⟨rfl,rfl⟩

theorem preserves (better : Plot → Plot → Prop) :
    ∃ compare : (Bool × Bool) → (Bool × Bool) → Prop,
      ∀ p q, better p q ↔ compare (knew p, did p) (knew q, did q) := by
  refine ⟨fun x y => better (reconstruct x.1 x.2) (reconstruct y.1 y.2), ?_⟩
  intro p q
  simp only [recover.1]

end Drama

end Recheck.AristotleStudy
