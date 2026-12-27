import PhilosophyLean.KantCritiques
import PhilosophyLean.KantPracticalJudgment

namespace Recheck.KpV
open PhilosophyLean.KantCritiques.KpV
open PhilosophyLean.KantPracticalJudgment
open Practical

-- @343 同一条劝告可以准确适用于有该目的且须自备的所有人，同时有人符合这两个条件却没照办，也有人有该目的、无需自备、未受此要求。|把劝告的适用与照办分别记录。这里故意只保留无须自备与须自备两种处境，未声称储蓄能保证免于贫乏。
theorem counsel :
    ∃ aim needsOwn advised saves : Person → Prop,
      (∀ a, advised a ↔ aim a ∧ needsOwn a) ∧
      (∃ a, aim a ∧ needsOwn a ∧ advised a ∧ ¬ saves a) ∧
      (∃ b, aim b ∧ ¬ needsOwn b ∧ ¬ advised b) :=
  ⟨fun _ => True, fun a => a = .speaker, fun a => a = .speaker, fun _ => False,
   fun _ => ⟨fun h => ⟨True.intro,h⟩,fun h => h.2⟩,
   ⟨.speaker,True.intro,rfl,rfl,id⟩,
   ⟨.listener,True.intro,Person.noConfusion,Person.noConfusion⟩⟩

-- @353 可以给二人安排寄存与知情关系，使每人都获准抵赖，每人都恰好知道所有获准者有此许可，人人向他人寄存，无人向自己寄存，而且并非凡获准抵赖者都无人期待他返还寄存物。|知道许可按如实通报填写。保留返还预期以检验“众所周知”是否已经包含 Public 所要求的预期消失。
theorem knownToEach :
    ∃ (d : Deposit Person) (knows : Person → Person → Prop),
      (∀ a b, knows a b ↔ d.mayDeny b) ∧ (∀ b, d.mayDeny b) ∧
      (∀ a, ¬ d.entrusts a a) ∧ (∀ a, ∃ b, d.entrusts a b) ∧ ¬ Public d := by
  let d : Deposit Person := ⟨Ne,Ne,fun _ => True,fun _ _ h => h⟩
  refine ⟨d, fun _ _ => True, fun _ _ => Iff.rfl, fun _ => True.intro,
    fun _ h => h rfl, ?_, fun pub => pub .speaker .listener True.intro Person.noConfusion⟩
  intro a
  cases a with
  | speaker => exact ⟨.listener, Person.noConfusion⟩
  | listener => exact ⟨.speaker, Person.noConfusion⟩

-- @354 若每个保管人都可抵赖，可抵赖而无凭据时返还预期消失，且有无凭据可判，就有每一笔寄存都有凭据。另有一种安排，确有寄存，每笔寄存都有凭据，仍有相异的甲、乙，乙可抵赖、甲对乙无凭据却预期乙返还。|“有据”可以随一对当事人而变。后半举一例仍有预期但没有相应交付，并保留另一笔有据的交付。
theorem proofOfDeposit (d : Deposit Person) (recorded : Person → Person → Prop)
    (allow : ∀ b, d.mayDeny b)
    (noTrust : ∀ a b, d.mayDeny b → ¬ recorded a b → ¬ d.expectsReturn a b)
    [dRec : ∀ a b, Decidable (recorded a b)] :
    (∀ a b, d.entrusts a b → recorded a b) ∧
    (∃ (e : Deposit Person) (doc : Person → Person → Prop),
      Viable e ∧ (∀ a b, e.entrusts a b → doc a b) ∧
      (∃ a b, a ≠ b ∧ e.mayDeny b ∧ ¬ doc a b ∧ e.expectsReturn a b)) := by
  constructor
  · intro a b h
    exact Decidable.byContradiction (fun no => noTrust a b (allow b) no (d.reliance a b h))
  · let doc := fun a b : Person => a = .speaker ∧ b = .listener
    let e : Deposit Person := ⟨doc,Ne,fun _ => True,by
      rintro a b ⟨rfl,rfl⟩
      exact Person.noConfusion⟩
    exact ⟨e, doc, ⟨.speaker,.listener,rfl,rfl⟩,fun _ _ h => h,
      .listener,.speaker,Person.noConfusion,True.intro,fun h => Person.noConfusion h.1,
      Person.noConfusion⟩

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

open Examples

-- @485 在每一私利都有独立候选解释的表里，筛选对全部候选都等价于有道德价值，恰好当每个利益都已排除。|必要性逐个用只依赖这一项的解释来测试。若几个利益须联合作用或没有对应的候选解释，整表都须排除的结论便须重审。
theorem completeTable (lost : Interest → Prop) :
    (∀ x, Survives singleStake lost x ↔ Worth (refusal x)) ↔ ∀ i, lost i := by
  constructor
  · intro test i
    apply Classical.byContradiction
    intro remains
    have survives : Survives singleStake lost (some i) := by
      intro j eq
      exact (Option.some.inj eq) ▸ remains
    exact noVirtueFromHappiness (x := refusal (some i)) rfl ((test (some i)).mp survives)
  · intro all x
    exact Iff.trans ⟨fun h j q _ => h j q (all j),fun h j q _ => h j q True.intro⟩
      (allStakesRemoved x)

-- @516 可安排两条要求和两种行动。说话者采纳报复（true），只承认它约束自己，报复并无普遍效力，另一条（false）有普遍效力。两条中，说话者承认它对所有人有效当且仅当它有普遍效力。两条各有行动可满足，却没有同一行动能兼顾两条。|把采纳和承认效力分成两个关系。冲突由这一次必须报复和必须克制的行动条件构成。另一个要求的具体内容是为显示相容性而设的。
theorem conflicted :
    ∃ (adopted lawful : Bool → Prop) (recognizes : Bool → Person → Person → Prop)
      (fulfills : Bool → Bool → Prop),
      adopted true ∧ ¬ lawful true ∧
      (∀ k, RecognizesUniversalScope (recognizes k) .speaker ↔ lawful k) ∧
      OwnWillOnly (recognizes true) .speaker ∧ lawful false ∧
      (∀ k, ∃ act, fulfills k act) ∧
      ¬ ∃ act, fulfills true act ∧ fulfills false act := by
  obtain ⟨r,own,_,no⟩ := shared_private_rule
  refine ⟨fun k => k = true,fun k => k = false,fun k => if k then r else fun _ _ => True,
    Eq,rfl,Bool.noConfusion,?_,own _,rfl,fun k => ⟨k,rfl⟩,?_⟩
  · intro k
    cases k with
    | false => exact ⟨fun _ => rfl,fun _ _ => True.intro⟩
    | true => exact ⟨fun h => False.elim (no .speaker h),fun h => Bool.noConfusion h⟩
  · rintro ⟨_,rfl,bad⟩
    exact Bool.noConfusion bad

-- Reading exercise.

open PhilosophyLean.KantCritiques.KpV.Reading

/-- 0393. Fix the only subject with this preference and vary the
    circumstances. The quantified coverage conditions still separate. -/
theorem oneSubject :
    ∃ likes v w : Bool → Bool → Prop,
      likes true true ∧ v true true ∧ ¬ Shared likes v ∧
      Shared likes w ∧ ¬ Universal w ∧
      (∀ a i, likes a i → a = true) ∧ likes true false ∧ ¬ v true false := by
  let likes := fun (a _ : Bool) => a = true
  exact ⟨likes,fun _ i => i = true,likes,rfl,rfl,
    fun h => Bool.noConfusion (h true false rfl),fun _ _ h => h,
    fun all => Bool.noConfusion (all false true),fun _ _ h => h,rfl,
    fun h => Bool.noConfusion h⟩

end Recheck.KpV
