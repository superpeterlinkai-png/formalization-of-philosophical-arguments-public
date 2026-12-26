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

end Recheck.AristotleStudy
