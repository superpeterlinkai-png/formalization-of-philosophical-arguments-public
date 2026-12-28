import PhilosophyLean.KantCritiques

namespace Recheck.KU
open PhilosophyLean.KantCritiques
open PhilosophyLean.KantCritiques.KU
open Proportion Finality

-- @536 若观看者对宫殿的表象满意而无意得到它，便不能从他的满意推出他想得到宫殿。|AA V 204–205。康德论及对象存在与否，取得宫殿只取这一例中的一面。此处的观看者既满意又无意获得宫殿，两项均列作条件。
theorem palaceAndPossession (delighted seeksPossession : Prop)
    (looks : delighted) (indifferent : ¬seeksPossession) :
    ¬ (delighted → seeksPossession) := fun h => indifferent (h looks)

-- @536 若任何掺入利害的美的判断都偏私，偏私就排除纯粹性，那么纯粹的美的判断不掺入利害。|AA V 205。指利害参与规定这次判断。
theorem impartialAppraisal {J : Type} (interested partiality pure : J → Prop)
    (biased : ∀ j, interested j → partiality j)
    (condition : ∀ j, partiality j → ¬pure j) :
    ∀ j, pure j → ¬interested j := fun j p i => condition j (biased j i) p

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

-- @581 若有一种最有利于一般认识的调谐，每种这样的调谐又只能由感受确定，就有一种能由感受确定的最有利的调谐。|AA V 238–239。byFeeling 在这里指只由感受、无须借助概念来确定。康德断定有这种调谐。下项另以等级重建最适条件。
theorem attunementByFeeling {S : Type} (optimal byFeeling : S → Prop)
    (attuned : ∃ s, optimal s) (mode : ∀ s, optimal s → byFeeling s) :
    ∃ s, optimal s ∧ byFeeling s := by
  obtain ⟨s,b⟩ := attuned
  exact ⟨s,b,mode s b⟩

-- @581 若有一个人人最优的配合，且对每个人来说各自所有最优项都给他相同感受，那么所选最优项上的人际一致，恰好取决于那一个共同最优项上的人际一致。|这里只比较各人是否有指定的感受。只在一个共同位置比较人与人，允许别处各人感受不同。共同最优可用第 579 项的次序条件取得。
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

-- @614 若觉察感性尺度不足引起不快，这种不快唤起超感性使命之感，而据此觉察不足又合目的而令人愉快，则在已觉察这种不足时，既有不快也有愉快。|AA V 258 第 4–9 行。不快与愉快所据关系各有前提。
theorem vocationAndPleasure (seen discomfort vocation pleasure : Prop)
    (pain : seen → discomfort) (awakens : discomfort → vocation)
    (purpose : seen → vocation → pleasure) (perceived : seen) :
    discomfort ∧ pleasure :=
  ⟨pain perceived,purpose perceived (awakens (pain perceived))⟩

-- @672 若概念根据能有相应的直观就可以由直观规定，可这样规定的概念根据又会使证明成为可能，则排除证明的可能也排除了有相应直观的概念根据。|AA V 339–340。把感性直观是否相应列为条件，不涉及对当前判断的心理澄清。
theorem correspondenceToIntuition {C I : Type} (grounds determinable : C → Prop)
    (corresponds : I → C → Prop) (possibleProof : Prop)
    (specify : ∀ i c, corresponds i c → determinable c)
    (permits : ∀ c, grounds c → determinable c → possibleProof)
    (excluded : ¬possibleProof) :
    ¬∃ c i, grounds c ∧ corresponds i c := by
  rintro ⟨c,i,g,a⟩
  exact excluded (permits c g (specify i c a))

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


/-- 这里只说行动者还把哪些情况看作可能，免得将所信直接写成所是。 -/
def excludes {W : Type} (openTo author laterLife : W → Prop) : Prop :=
  (∃ w, openTo w) ∧ ∀ w, openTo w → ¬ author w ∧ ¬ laterLife w

-- @729 若这位正直者排除神与来世，仍愿促成善且不求个人好处，那么无此信念而愿意无私地为善者确实在康德的设想中出现。|AA V 452。同一个行动者同时承担当下的信念和意向。
theorem moralResolve {A : Type} (deniesGod deniesFuture intendsGood seeksGain : A → Prop)
    (a : A) (beliefs : deniesGod a ∧ deniesFuture a)
    (intention : intendsGood a ∧ ¬seeksGain a) :
    ∃ x, deniesGod x ∧ deniesFuture x ∧ intendsGood x ∧ ¬seeksGain x :=
  ⟨a,beliefs.1,beliefs.2,intention⟩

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
