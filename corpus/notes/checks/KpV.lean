import PhilosophyLean.KantCritiques
import PhilosophyLean.KantPracticalJudgment

namespace Recheck.KpV
open PhilosophyLean.KantCritiques.KpV

-- @343 把这项劝告的适用范围规定为同时具有免于晚年匮乏的目的和须自己预备的条件。二者具备时便适用年轻时工作储蓄的劝告。无须自备时就不能沿用这项理由。|AA V 20–21、25。advised 限于以须自备为由的这项劝告。
theorem adviceAndMeans {A : Type} (aim mustProvide advised : A → Prop)
    (scope : ∀ a, advised a ↔ aim a ∧ mustProvide a) :
    (∀ a, aim a → mustProvide a → advised a) ∧
    (∀ a, ¬mustProvide a → ¬advised a) := by
  exact ⟨fun a h p => (scope a).mpr ⟨h,p⟩,fun a n h => n ((scope a).mp h).2⟩

-- @353 若凡无人能举证的寄存都可否认，且否认的许可使返还预期消失，则任何一笔依赖返还预期的寄存都不可能同时无人能举证。|AA V 27。许可对预期的作用和寄存对预期的依赖是为说明寄存消失而列出的两个前提。
theorem expectationOfReturn {D : Type} (entrusted unprovable mayDeny expects : D → Prop)
    (rule : ∀ d, unprovable d → mayDeny d)
    (effect : ∀ d, mayDeny d → ¬expects d)
    (condition : ∀ d, entrusted d → expects d) :
    ¬∃ d, entrusted d ∧ unprovable d := by
  rintro ⟨d,g,u⟩
  exact effect d (rule d u) (condition d g)

-- @354 康德所举寄存使增加财产的准则在这里取得一项可用的手段。若普遍化使这种手段的使用条件消失，就不能既实际使用这项手段，又把该准则当作普遍法则。|AA V 27。这里只检验这种以寄存为条件的手段。
theorem meansPresupposeDeposit (usesDeposit depositViable asLaw : Prop)
    (useRequires : usesDeposit → depositViable) (destroys : asLaw → ¬depositViable) :
    ¬(usesDeposit ∧ asLaw) := fun h => destroys h.2 (useRequires h.1)

-- @453 在这个模型中，持续追求与始终在场等价。而且可以一直在场，只达到第一项，始终没有达到第二项。|第一半反读原证明，第二半保留第零项和成果不失，用不进展的情形检验第 456 项的额外前提。
theorem remainingIsNotAdvancing (r : Progress Unit) :
    (Pursuit r () ↔ Continuance r ()) ∧
    (∃ (s : Progress Unit) (met : Nat → Nat → Prop), Pursuit s () ∧ met 0 0 ∧
      (∀ i n m, met i n → n ≤ m → met i m) ∧ (∀ n, ¬met 1 n) ∧
      ¬ Progression.EventuallyAll met) := by
  refine ⟨⟨fun h => endless h, fun h => ⟨h 0,fun n _ _ => h (n+1)⟩⟩,
    ⟨fun _ _ => True,fun _ _ => False,fun _ _ _ => id⟩,fun i _ => i = 0,
    ⟨True.intro,fun _ _ _ => True.intro⟩,rfl,fun _ _ _ h _ => h,fun _ => Nat.noConfusion,?_⟩
  intro all
  obtain ⟨k,h⟩ := all 1
  exact Nat.noConfusion (h k (Nat.le_refl _))

-- @474 在考察的行为全都合规的条件下，没有一件具有道德价值，当且仅当每件都由求福动机规定。|反向用经典逻辑消去双重否定，并沿用模型仅列两类根据的限制。仍不能指认具体是怕受罚或求报偿。
theorem incentiveCoverage {X : Type} (scene : X → Deed)
    (lawful : ∀ x, (scene x).conforms) :
    (¬ ∃ x, Worth (scene x)) ↔ ∀ x, HappinessMotive (scene x) := by
  constructor
  · intro no x
    have hh : ¬ ¬ HappinessMotive (scene x) :=
      fun h => no ⟨x,(Incentive.letterAndSpirit _ (lawful x)).mpr h⟩
    exact Classical.byContradiction hh
  · rintro h ⟨x,w⟩
    exact noVirtueFromHappiness (h x) w

-- @485 听者想成为有这种品格的人，却不愿处在他遭受痛苦的境地。因此在这次效法愿望中可区分品格和境况。|AA V 156 的括注。两个对象都依同一听者的愿望来区别。
theorem characterAndPlight {X : Type} (wishes : X → Prop) (character situation : X)
    (wants : wishes character) (reluctant : ¬wishes situation) :
    character ≠ situation := fun h => reluctant (h ▸ wants)

-- @516 若一项准则作为人人的规则会自相冲突，而实践法则须能作为人人的规则，则虽已采纳这项准则，它也不具备实践法则的效力。|AA V 19。这里在同一条复仇准则上说明冲突对法则地位的影响。
theorem theMaximOfRevenge (adopted coherentForAll isLaw : Prop)
    (condition : isLaw → coherentForAll) (adoption : adopted) (conflict : ¬coherentForAll) :
    adopted ∧ ¬isLaw := ⟨adoption,fun law => conflict (condition law)⟩

/-- AA V 66–67. The entry for duty and the role of modality in the transition. -/
theorem categoriesOfModality {X : Type} (duty modality problematic : X → Prop)
    (place : ∀ x, duty x → modality x)
    (role : ∀ x, modality x → problematic x) :
    ∀ x, duty x → modality x ∧ problematic x := by
  intro x d
  have m := place x d
  exact ⟨m, role x m⟩

end Recheck.KpV
