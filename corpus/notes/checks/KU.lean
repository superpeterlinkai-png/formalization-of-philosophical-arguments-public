import PhilosophyLean.KantCritiques

namespace Recheck.KU
open PhilosophyLean.KantCritiques
open PhilosophyLean.KantCritiques.KU
open Proportion Finality

structure Pleasure where
  form : Bool → Prop
  gain : Bool → Prop
  occurs : Bool → Prop
  alternatives : ∀ i, occurs i ↔ form i ∨ gain i
  atStake : ∀ i, gain i → i = true

def unchanged (p : Pleasure) := p.occurs true ↔ p.occurs false
def formAlone (p : Pleasure) := ∀ i, p.form i ∧ ¬ p.gain i

-- @536 两种解释可以对有无利害时的愉快作出完全相同的肯定报告，一种两次都只靠形式，另一种却在有利害时仅靠获益。|固定整套反应记录，改变其根据。第一项在两次都要求形式成立且获益无效，比只检查是否满意更强。
theorem matchedPleasures :
    ∃ p q : Pleasure, (∀ i, p.occurs i ↔ q.occurs i) ∧ unchanged p ∧ unchanged q ∧
    formAlone p ∧ q.gain true ∧ ¬ q.form true ∧ ¬formAlone q := by
  let p : Pleasure := ⟨fun _ => True,fun _ => False,fun _ => True,
    fun _ => ⟨Or.inl,fun _ => True.intro⟩, fun _ h => False.elim h⟩
  let q : Pleasure := ⟨fun i => i = false,fun i => i = true,fun _ => True,by
    intro i
    cases i with
    | false => exact ⟨fun _ => Or.inl rfl, fun _ => True.intro⟩
    | true => exact ⟨fun _ => Or.inr rfl, fun _ => True.intro⟩, fun _ h => h⟩
  exact ⟨p,q,fun _ => Iff.rfl,Iff.rfl,Iff.rfl,fun _ => ⟨True.intro,id⟩,
    rfl,Bool.noConfusion,fun h => (h true).2 rfl⟩

-- @536 若无利害时有愉快，且无利害时形式起作用就意味着有利害时形式仍起作用，则两种情形下愉快的有无相同。此时，两次均只靠形式，当且仅当有利害时也没有获益参与。|即使形式的作用不变也须排除混合动机。模型只有两种可能根据，且任何获益参与只发生在有利害时。
theorem mixedInterest (p : Pleasure) (known : p.occurs false)
    (stable : p.form false → p.form true) :
    unchanged p ∧ (formAlone p ↔ ¬p.gain true) := by
  have free : ¬ p.gain false := fun h => Bool.noConfusion (p.atStake false h)
  have f := ((p.alternatives false).mp known).resolve_right free
  refine ⟨⟨fun _ => known,fun _ => (p.alternatives true).mpr (Or.inl (stable f))⟩,
    fun h => (h true).2, ?_⟩
  intro no i
  cases i with
  | false => exact ⟨f,free⟩
  | true => exact ⟨stable f,no⟩

-- @568 给定两种高度，凡频数和为正，均值等式至多有一个自然数解。频数都为零则任意数都满足。|唯一性不保证存在整数解。交叉相乘的空样本必须排除，才可以由方程读出测量的均数。
theorem sampleSize (lo hi m n : Nat) :
    ((∀ a b, MechanicalMean lo hi m n a → MechanicalMean lo hi m n b → a = b) ↔
       0 < m+n) ∧ (∀ a, MechanicalMean lo hi 0 0 a) := by
  have empty : ∀ a, MechanicalMean lo hi 0 0 a := by
    intro a
    unfold MechanicalMean
    rw [Nat.zero_mul,Nat.zero_mul,Nat.zero_add,Nat.zero_mul]
  refine ⟨⟨?_,fun h _ _ a b => Nat.eq_of_mul_eq_mul_left h (a.symm.trans b)⟩,empty⟩
  intro unique
  cases m with
  | succ m => exact Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_right _ _)
  | zero =>
    cases n with
    | succ n => rw [Nat.zero_add]; exact Nat.succ_pos _
    | zero => exact False.elim (Nat.noConfusion (unique 0 1 (empty 0) (empty 1)))

-- @581 可给两个可行比例同一套排序，使 true 是唯一的最优项。又可安排两人的感受，使每人对任意两项最优比例的感受相符，而对 true 这一比例，标为 true 的人有该感受，标为 false 的人没有。|在同一最优比例上改变两人的感受，排除了用并列最佳来说明分歧。两个比例的等级也都固定。
theorem differentHearers :
    ∃ (rank : Bool → Nat) (felt : Bool → Bool → Prop),
      (∀ p, Best (fun _ => True) rank p ↔ p = true) ∧
      (∀ a p q, Best (fun _ => True) rank p → Best (fun _ => True) rank q →
         (felt a p ↔ felt a q)) ∧
      felt true true ∧ ¬felt false true := by
  let rank := fun i : Bool => if i then 1 else 0
  have top : ∀ p, Best (fun _ => True) rank p ↔ p = true := by
    intro p
    cases p with
    | false => exact ⟨fun h => False.elim (Nat.not_succ_le_zero _ (h.2 true True.intro)),
        fun h => Bool.noConfusion h⟩
    | true =>
      refine ⟨fun _ => rfl,fun _ => ⟨True.intro,?_⟩⟩
      intro q _
      cases q
      · exact Nat.zero_le _
      · exact Nat.le_refl _
  exact ⟨rank,fun a _ => a = true,top,fun _ _ _ _ _ => Iff.rfl,rfl,Bool.noConfusion⟩

-- @581 若有一个人人最优的配合，且对每个人来说各自所有最优项都给他相同感受，那么所选最优项上的人际一致，恰好取决于那一个共同最优项上的人际一致。|只在一个共同位置比较人与人，允许别处各人感受不同。共同最优可用第 583 项的次序条件取得。
theorem comparisonAtOnePoint {S A : Type} (fit : A → S → Prop) (rank : A → S → Nat)
    (felt : A → S → Prop) (chosen : A → S) (common : S)
    (picked : ∀ a, Best (fit a) (rank a) (chosen a))
    (top : ∀ a, Best (fit a) (rank a) common)
    (ties : ∀ a p q, Best (fit a) (rank a) p → Best (fit a) (rank a) q →
      (felt a p ↔ felt a q)) :
    (∀ a b, felt a (chosen a) ↔ felt b (chosen b)) ↔ (∀ a b, felt a common ↔ felt b common) := by
  have k := fun a => ties a _ _ (picked a) (top a)
  exact ⟨fun h a b => (k a).symm.trans ((h a b).trans (k b)),
    fun h a b => (k a).trans ((h a b).trans (k b).symm)⟩

open Estimate Discord

-- @614 任给自然数容量，都可令两种情形的容量同为此数。每处都以不能一次统摄所有大小为不快的充要条件，以不快并承认法则为愉快的充要条件。两处均有不快，真值为真的一处承认法则且有愉快，另一处两者皆无。|补上原结论缺少的参数等式。把愉快与不快及承认法则相联系是一种读法，仍无从靠容量选择版本异文。
theorem fixedCapacity (s : Nat) :
    ∃ (cap : Bool → Nat) (pain law joy : Bool → Prop),
      (∀ w, cap w = s ∧ (pain w ↔ Inadequate (Together (cap w))) ∧
        (joy w ↔ pain w ∧ law w) ∧ pain w) ∧
      law true ∧ ¬law false ∧ joy true ∧ ¬joy false :=
  ⟨fun _ => s,fun _ => Inadequate (Together s),fun w => w = true,
    fun w => Inadequate (Together s) ∧ w = true,
    fun _ => ⟨rfl,Iff.rfl,Iff.rfl,(cannotMeetDemand s).2.1⟩,rfl,Bool.noConfusion,
    ⟨(cannotMeetDemand s).2.1,rfl⟩,fun h => Bool.noConfusion h.2⟩

-- @672 可以在三个相关域各有一项的鉴赏模型中同时满足共同条件、纯鉴赏、四项解说和示范性的要求。示范性要求蕴涵有根据，凡可规定者都能在某一情形下澄清，且根据若在当前情形 false 中澄清，便会有概念参与。唯一的候选项在情形 true 中能澄清，且没有哪个根据不可规定。|只排除当前的概念规定，放开“别处澄清就已规定当前判断”。这时连有根据也不保证有不可规定的根据。
theorem possibleClarification :
    ∃ (t : Taste Unit Unit Unit) (g spec : Unit → Prop) (clear : Unit → Bool → Prop),
      Common t ∧ Pure t () () ∧ Accounted t () () ∧ Exemplary t () ∧
      (Exemplary t () → ∃ x, g x) ∧ (∀ x, spec x → ∃ w, clear x w) ∧
      (∀ x, g x → clear x false → t.concept () ()) ∧
      clear () true ∧ ¬ ∃ x, g x ∧ ¬spec x := by
  let t : Taste Unit Unit Unit :=
    ⟨fun _ _ _ => True,fun _ => (),fun _ _ => True,
      fun _ _ => False,fun _ _ => False,fun _ _ => False⟩
  exact ⟨t,fun _ => True,fun _ => True,fun _ w => w = true,fun _ _ => rfl,
    ⟨True.intro,Iff.rfl,id,id,id⟩,Or.inr (Or.inr (Or.inr True.intro)),fun _ => True.intro,
    fun _ => ⟨(),True.intro⟩,fun _ _ => ⟨true,rfl⟩,fun _ _ h => Bool.noConfusion h,
    rfl,fun ⟨_,_,no⟩ => no True.intro⟩

-- @712 所有不同部分彼此有正长形成路径，恰好当没有一个非空又不含全部部分的集合能对形成关系封闭。|逆向从一部分出发收集所有能到达的部分。与服务整体、彼此产生具体如何发生等条件分开检验。
theorem connectedParts {X : Type} (p : Product X) :
    Teleology.Together p ↔
      (∀ U : X → Prop, (∃ x, U x) → (∃ y, ¬ U y) →
        ¬ (∀ a b, U a → p.forms a b → U b)) := by
  refine ⟨fun h => NaturalEnds.crossing p h,?_⟩
  intro noCut a b different
  let U := fun y => ∃ n, KrV.Steps p.forms a n y
  have reachable : U b := by
    apply Classical.byContradiction
    intro no
    refine noCut U ⟨a,0,.beginAt⟩ ⟨b,no⟩ ?_
    rintro _ _ ⟨n,walk⟩ edge
    exact ⟨n+1,.more walk edge⟩
  obtain ⟨n,walk⟩ := reachable
  cases n with
  | zero =>
    cases walk
    exact False.elim (different rfl)
  | succ n => exact ⟨n,walk⟩

-- @712 两部分彼此形成的例子符合这个整体连通条件。钟不符合。即使旧的组织条件成立，两对分离的部分也构成一个直接反例。|在旧定义自己的例子上同时检验新旧要求。没有把路径连通当作生命的充分条件。
theorem examplesOfUnity :
    Teleology.Together reciprocalParts ∧ ¬ Teleology.Together watch ∧
      Organized Teleology.pairs ∧ ¬ Teleology.Together Teleology.pairs := by
  refine ⟨fun _ _ ne => ⟨0,.more .beginAt ne⟩,?_,Teleology.separated⟩
  intro h
  have more : ∀ x : Bool, ∃ y, y ≠ x := by
    intro x
    cases x with
    | false => exact ⟨true,Bool.noConfusion⟩
    | true => exact ⟨false,Bool.noConfusion⟩
  exact watchIsNotOrganized.2.2.2
    (Teleology.strengthened watchIsNotOrganized.1 more h).1

open KpV

/-- 这里只说行动者还把哪些情况看作可能，免得将所信直接写成所是。 -/
def excludes {W : Type} (openTo author laterLife : W → Prop) : Prop :=
  (∃ w, openTo w) ∧ ∀ w, openTo w → ¬ author w ∧ ¬ laterLife w

-- @729 可取一项合规、有道德价值且不以幸福为动机的行动，并在两个情形上作如下安排。所考虑的情形都排除神和来世，有的有局部帮助，有的没有。按两种读法，在任何情形下，终极目的实现都须有局部帮助。第一种（true）在所考虑的情形中有实现的例子，第二种（false）没有。|《判断力批判》§87。若要从局部助益的不可靠推到终极目的的不可能，须检查两种读法的具体条件。这里记录所考虑的可能性。
theorem honestAndUncertain :
    ∃ (d : Deed) (openTo author laterLife help : Bool → Prop)
      (fulfillment : Bool → Bool → Prop),
      d.conforms ∧ Worth d ∧ ¬ HappinessMotive d ∧ excludes openTo author laterLife ∧
      (∃ w, openTo w ∧ help w) ∧ (∃ w, openTo w ∧ ¬help w) ∧
      (∀ reading w, fulfillment reading w → help w) ∧
      (∃ w, openTo w ∧ fulfillment true w) ∧ ¬ (∃ w, openTo w ∧ fulfillment false w) := by
  refine ⟨Education.forDuty,fun _ => True,fun _ => False,fun _ => False,fun w => w = true,
    fun reading w => reading = true ∧ w = true,
    True.intro,⟨True.intro,fun _ => Iff.rfl⟩,Ground.noConfusion,
    ⟨⟨true,True.intro⟩,fun _ _ => ⟨id,id⟩⟩,⟨true,True.intro,rfl⟩,
    ⟨false,True.intro,Bool.noConfusion⟩,fun _ _ h => h.2,⟨true,True.intro,rfl,rfl⟩,?_⟩
  rintro ⟨_,_,h,_⟩
  exact Bool.noConfusion h

-- @729 若在考虑范围内，终极目的实现须有规律的配合，而这种配合又须有道德世界原因，则有以下两项结论。只要所考虑的情形非空且其中处处排除神与来世，就没有一种这样的情形能实现终极目的。若范围内有实现情形，便至少有一种实现情形也容许这个原因。|第二步的因果要求比偶尔受惠强。证明没有使用排除来世这一半，所需条件可从证明体看出。后一句是另起的条件句，不要求同时维持矛盾信念。
theorem hopeAndOrder {W : Type} (openTo author laterLife fulfills regular : W → Prop)
    (order : ∀ w, openTo w → fulfills w → regular w)
    (source : ∀ w, openTo w → regular w → author w) :
    (excludes openTo author laterLife → ¬∃ w, openTo w ∧ fulfills w) ∧
    ((∃ w, openTo w ∧ fulfills w) → ∃ w, openTo w ∧ fulfills w ∧ author w) := by
  have need := fun w h k => source w h (order w h k)
  exact ⟨fun no ⟨w,h,k⟩ => (no.2 w h).1 (need w h k),
    fun ⟨w,h,k⟩ => ⟨w,h,k,need w h k⟩⟩

-- @733 即使确有一条非空传报链，亲见者均会报告，传报也不漏，仍可人人有报告而无人亲见。|在无人亲见时第一条空真。要把报告追溯到有经验来源的见证，须限制报告怎样生成。
theorem rootlessReport :
    ∃ (first reports : Bool → Prop) (relays : Bool → Bool → Prop),
      (∀ x, first x → reports x) ∧ (∀ x y, relays x y → reports x → reports y) ∧
      relays false true ∧ (∀ x, reports x) ∧ ¬∃ x, first x :=
  ⟨fun _ => False,fun _ => True,Ne,fun _ _ => True.intro,fun _ _ _ h => h,
    Bool.noConfusion,fun _ => True.intro,fun ⟨_,h⟩ => h⟩

inductive Passed {S : Type} (first : S → Prop) (relays : S → S → Prop) : S → Prop where
  | eyewitness {x} : first x → Passed first relays x
  | relay {x y} : Passed first relays x → relays x y → Passed first relays y

-- @733 若报告只由亲见和有限转述生成，某人有这种报告恰好当有一名亲见者经若干次转述通到他。|承认亲见者本人可作零次传递。生成方式防止无根的互传，但真伪仍须另查。
theorem testimony {S : Type} (first : S → Prop) (relays : S → S → Prop) (y : S) :
    Passed first relays y ↔ ∃ x n, first x ∧ KrV.Steps relays x n y := by
  constructor
  · intro given
    induction given with
    | @eyewitness x seen => exact ⟨x,0,seen,.beginAt⟩
    | relay _ next ih =>
      obtain ⟨x,n,f,path⟩ := ih
      exact ⟨x,n+1,f,.more path next⟩
  · rintro ⟨x,n,seen,chain⟩
    exact (Teleology.historical first (Passed first relays) relays
      (fun _ h => .eyewitness h) (fun _ _ n p => .relay p n) chain seen).1

end Recheck.KU
