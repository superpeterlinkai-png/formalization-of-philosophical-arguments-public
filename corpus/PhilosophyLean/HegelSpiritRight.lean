/-!
# 黑格尔《精神现象学》《法哲学原理》

《精神现象学》用 GW 9 印刷页，《法哲学原理》用题名页署 1821 年的初印本节号。
复核承认与贫困两段时，以正文和作者附释为限。工作用的 XML 未随库分发。
正文的论据和模型加入的假设写在各段。关系对称性、恢复条件和算术约束来自模型。
RevisitHegel.lean 对照了行动者各自所见、当下承认的时点与就业改变消费的情形。
-/

namespace PhilosophyLean.Spirit

variable {X Y Z A : Type}

/-! 序言，GW 9, 9–11, 18–20。结果与结果的生成。
称一种展示足以判定某内容，意指在该展示上可重建其真假。
这项检验可逐个内容实施，故不预设两段经历的全部内容相等。 -/
def Expresses (showing : X → Y) (content : X → Prop) : Prop :=
  ∃ read : Y → Prop, ∀ x, read (showing x) ↔ content x

theorem expresses_iff {s : X → Y} {p : X → Prop} :
    Expresses s p ↔ ∀ x y, s x = s y → p x → p y := by
  constructor
  · rintro ⟨read, h⟩ x y eq hx
    apply (h y).mp
    rw [← eq]
    exact (h x).mpr hx
  · intro h
    refine ⟨fun y => ∃ x, s x = y ∧ p x, fun x => ⟨?_, fun hx => ⟨x, rfl, hx⟩⟩⟩
    rintro ⟨z, same, hz⟩
    exact h z x same hz

theorem lost_distinction {s : X → Y} {p : X → Prop} {a b : X}
    (same : s a = s b) (yes : p a) (no : ¬ p b) : ¬ Expresses s p :=
  fun e => no (expresses_iff.mp e a b same yes)

-- 历程取为非空序列，区分已过环节与末项。结尾将再次用到同一表示。
structure History (X : Type) where
  earlier : List X
  result : X

def Retains (p : X → Prop) (h : History X) : Prop :=
  p h.result ∨ ∃ x, x ∈ h.earlier ∧ p x

theorem result_without_becoming {p : X → Prop} {a b : X}
    (ha : p a) (hb : ¬ p b) :
    ¬ Expresses History.result (Retains p) := by
  apply lost_distinction (a := ⟨[a], b⟩) (b := ⟨[], b⟩) rfl
  · exact Or.inr ⟨a, List.Mem.head [], ha⟩
  · rintro (h | ⟨_, mem, _⟩)
    · exact hb h
    · cases mem


/-! 序言 18–21。活的实体、分化、在异在中回复自身。

前例把历程任意交给观察者。这里先给出一项规定能从自身引出哪些规定的关系 n。
它可以非对称，也可以完全没有后继。下文分别检验发展、返回和结果的同一。
“内在”是对 n 的解释条件，唯有逐项重建原著的过渡才能为具体对象辩护。
以可以从何处展开哪些规定，取代一个先在的主体标记。 -/
inductive Develops (n : X → X → Prop) (a : X) : X → Prop where
  | start : Develops n a a
  | advance {b c} : Develops n a b → n b c → Develops n a c

def ClosedUnder (n : X → X → Prop) (whole : X → Prop) :=
  ∀ b c, whole b → n b c → whole c

-- “目的”取为能囊括全部内生转化的要求。实际展开恰为满足此要求、
-- 包含开端而又没有外加环节的最小整体。因而抽象规定目的不需要列尽诸环节。
def ImpliedByPurpose (n : X → X → Prop) (a b : X) :=
  ∀ whole : X → Prop, whole a → ClosedUnder n whole → whole b

theorem execution_and_purpose {n : X → X → Prop} {a b : X} :
    Develops n a b ↔ ImpliedByPurpose n a b := by
  constructor
  · intro path whole first closed
    induction path with
    | start => exact first
    | advance _ step ih => exact closed _ _ ih step
  · intro h
    exact h (Develops n a) .start (fun _ _ prev step => .advance prev step)

theorem follow_path {n : X → X → Prop} {a b c : X}
    (ab : Develops n a b) (bc : Develops n b c) : Develops n a c :=
  execution_and_purpose.mp bc (Develops n a) ab
    (fun _ _ prev step => .advance prev step)

-- 18–19。只向前展开，所得范围可能缩小。由异在重新展开仍是同一整体，
-- 恰好要求从异在经内生过程回到开端。这里的“返回”容许任意有限步。
theorem reflection_iff {n : X → X → Prop} {a b : X} (ab : Develops n a b) :
    (∀ c, Develops n a c ↔ Develops n b c) ↔ Develops n b a := by
  constructor
  · intro same
    exact (same a).mp .start
  · intro back c
    exact ⟨fun ac => follow_path back ac, fun bc => follow_path ab bc⟩

-- 对所有已展开环节都能返回，恰好等于整体内部任意两项均可互相通达。
-- 排除从外面搬来一个“合一”的终点来替代内部回复。
theorem self_mediation {n : X → X → Prop} {a : X} :
    (∀ b, Develops n a b → Develops n b a) ↔
    ∀ b c, Develops n a b → Develops n a c → Develops n b c := by
  constructor
  · intro back b c ab ac
    exact ((reflection_iff ab).mpr (back b ab) c).mp ac
  · intro linked b ab
    exact linked b a ab .start

-- 18、20。要求分化切实发生。只把同一关系施于开端会得到静止的单点。
theorem resting_substance {n : X → X → Prop} {a : X}
    (fixed : ∀ b, n a b → b = a) : ∀ b, Develops n a b ↔ b = a := by
  intro b
  constructor
  · intro path
    apply execution_and_purpose.mp path (fun x => x = a) rfl
    intro x y eq step
    subst x
    exact fixed y step
  · intro eq
    subst b
    exact .start

-- 同一整体包含相异规定，返回后不把差异遗弃在外。与前文的历程检验相连：
-- 裸末项无法判定 b 曾否出现，内生展开却从 a 与 b 两端都能恢复包含二者的整体。
theorem restored_equality {n : X → X → Prop} {a b : X}
    (other : n a b) (diff : b ≠ a)
    (back : ∀ z, Develops n a z → Develops n z a) :
    (∀ c, ImpliedByPurpose n a c ↔ Develops n b c) ∧
    (∃ c, Develops n a c ∧ c ≠ a) ∧
    (¬ Expresses History.result (Retains (fun x => x = b))) := by
  have ab : Develops n a b := .advance .start other
  exact ⟨fun c => execution_and_purpose.symm.trans
    ((reflection_iff ab).mpr (back b ab) c), ⟨b,ab,diff⟩,
    result_without_becoming (a := b) (b := a) rfl (Ne.symm diff)⟩

-- 若有一项一经取得便永不丧失的规定，而开端缺少它，则即便发生分化，
-- 这种强返回也不可能。这个反例限定了把逻辑反思理解为状态回返的解释。
theorem irreversible_difference {n : X → X → Prop} {a b : X} {p : X → Prop}
    (ab : Develops n a b) (persists : ClosedUnder n p) (newAtB : p b) (absent : ¬ p a) :
    ¬ ∀ c, Develops n a c ↔ Develops n b c := by
  intro same
  exact absent (execution_and_purpose.mp ((reflection_iff ab).mp same) p newAtB persists)

-- 19–20。“回到简单性”还有一项较弱且可检验的读法。具体状态不倒退，
-- 只要求结果能重认开端的目的。中间状态若抹去了不同目的的区别，
-- 不管后面怎样展开都不能恢复它。反向的读取方式见 expresses_iff。
theorem purpose_through_other {other : A → X} {purpose : A → Prop} :
    (∃ finish : X → Y, Expresses (fun i => finish (other i)) purpose) →
    ∀ i j, other i = other j → purpose i → purpose j := by
  rintro ⟨finish,ok⟩ i j same
  exact expresses_iff.mp ok i j (congrArg finish same)


theorem irreversible_yet_recognisable {n : X → X → Prop} {a b : X}
    {p purpose : X → Prop} (ab : Develops n a b)
    (persists : ClosedUnder n p) (newAtB : p b) (absent : ¬ p a)
    (invariant : ∀ x y, n x y → (purpose x ↔ purpose y)) :
    (purpose a ↔ purpose b) ∧ ¬ Develops n b a := by
  have keep : ClosedUnder n (fun y => purpose a ↔ purpose y) :=
    fun x y h step => h.trans (invariant x y step)
  exact ⟨execution_and_purpose.mp ab _ Iff.rfl keep,
    fun back => irreversible_difference ab persists newAtB absent
      ((reflection_iff ab).mpr back)⟩


-- 反例。取同一目的下尚未和已经完成的两个状态，后者不能再变回尚未完成。
-- 用有两个不同目的的空间，避免“目的恒真”造成的空洞满足。
def Fulfil (u v : Bool × Bool) :=
  u.1 = v.1 ∧ u.2 = false ∧ v.2 = true

theorem fulfilled_without_reversal (goal : Bool) :
    Develops Fulfil (goal,false) (goal,true) ∧
    (∀ z, Develops Fulfil (goal,false) z → z.1 = goal) ∧
    ¬ Develops Fulfil (goal,true) (goal,false) := by
  have step : Develops Fulfil (goal,false) (goal,true) :=
    .advance .start ⟨rfl,rfl,rfl⟩
  have goalKept : ClosedUnder Fulfil (fun z => z.1 = goal) :=
    fun _ _ before e => e.1.symm.trans before
  have complete : ClosedUnder Fulfil (fun z => z.2 = true) :=
    fun _ _ _ e => e.2.2
  refine ⟨step, fun z h => execution_and_purpose.mp h (fun v => v.1 = goal) rfl goalKept, ?_⟩
  intro back
  have eq : false = true := execution_and_purpose.mp back (fun v => v.2 = true) rfl complete
  cases eq

-- 20–21。给一个固定点外加谓词。若相同开端能由外部叙述者添上不同谓词，
-- 没有任何仅由开端生成的中介过程能重建该区别。是否有这样的内在过程
-- 不能单凭语法主语判定。这里未从纯否定性推出具体 n 及其返回方式。
theorem external_predication {point : A → X} {predicate : A → Prop} {i j : A}
    (fixed : point i = point j) (yes : predicate i) (no : ¬ predicate j)
    (develop : X → Y) :
    ¬ Expresses (fun t => develop (point t)) predicate :=
  lost_distinction (s := fun t => develop (point t)) (a := i) (b := j)
    (congrArg develop fixed) yes no

/-! 导论，GW 9, 57–61。意识自己区别其知与对象之自在。
失败发生在旧的比较内部。单纯纠正知能否奏效，依赖于尺度对知的依存关系。 -/
structure Trial (X : Type) where
  knows : X → Prop
  measure : X → Prop

def Fits (t : Trial X) := ∀ x, t.knows x ↔ t.measure x

theorem repair_changes_object {t u : Trial X} (fail : ¬ Fits t) (ok : Fits u)
    (depends : (∀ x, t.measure x ↔ u.measure x) → ∀ x, t.knows x ↔ u.knows x) :
    ¬ ∀ x, t.measure x ↔ u.measure x := by
  intro same
  exact fail fun x => ((depends same x).trans (ok x)).trans (same x).symm

-- 缺口（60–61）：失败本身推不出 depends，更未选定由旧对象生成的第二对象。
theorem stable_measure_repair (t : Trial X) :
    ∃ u : Trial X, Fits u ∧ u.measure = t.measure :=
  ⟨⟨t.measure, t.measure⟩, fun _ => Iff.rfl, rfl⟩

/-! I. 感性确定性，64–70。固定指示词与随处境而异的所指。
在同一词形上恢复全部指认若可行，它就必须区分每一对不同的所指。 -/
theorem pointing {word : X → Y} {referent : X → Z} {a b : X}
    (fixed : word a = word b) (diff : referent a ≠ referent b) :
    ¬ Expresses word (fun x => referent x = referent a) :=
  lost_distinction (p := fun x => referent x = referent a) fixed rfl (Ne.symm diff)

theorem variable_now {night : X → Prop} {atNight noon : X}
    (hn : night atNight) (hd : ¬ night noon) :
    ¬ Expresses (fun _ : X => ()) night ∧
    ¬ Expresses History.result (Retains night) :=
  ⟨lost_distinction (s := fun _ : X => ()) (a := atNight) (b := noon) rfl hn hd,
   result_without_becoming hn hd⟩

-- 65–71：同一词形适用于多个所指。由否定中的自持推出普遍者，仍缺“否定”的规定。
/-! II. 知觉，72–76，79–82。盐的白与辛共处，白与黑却相斥。
若把“一”误解为每物仅一个属性，则“亦”所要求的共存已经足以反驳它。 -/
def Excludes (has : X → Y → Prop) (p q : Y) := ∀ x, has x p → ¬ has x q

theorem one_and_also {has : X → Y → Prop} {salt : X} {white sharp black : Y}
    (w : has salt white) (s : has salt sharp) (diff : white ≠ sharp)
    (opp : Excludes has white black) :
    ¬ has salt black ∧ ¬ Excludes has white sharp ∧
    ¬ (∀ x p q, has x p → has x q → p = q) :=
  ⟨opp salt w, fun h => h salt w s, fun h => diff (h salt white sharp w s)⟩

/-! III. 力与知性，85–87，91–93。将激发者与被激发者放回同一交换。
交换前后两个承担者不变，角色发生变化。若一项内容不依赖角色，可以经交换保存。 -/
def flip (q : A × A) := (q.2, q.1)
def UnorderedView (q : A × A) : A → Prop := fun x => x = q.1 ∨ x = q.2

theorem exchange_obscures_role {a b : A} (ne : a ≠ b) :
    ¬ Expresses UnorderedView (fun q : A × A => q.1 = a) := by
  apply pointing (referent := Prod.fst) (a := (a,b)) (b := (b,a)) _ ne
  funext x
  exact propext or_comm

theorem survives_exchange (r : A → A → Prop) (q : A × A) :
    (r q.1 q.2 ∧ r q.2 q.1) ↔
    (r (flip q).1 (flip q).2 ∧ r (flip q).2 (flip q).1) := and_comm

-- 99–102：角色互换未导出内在差异与无限性，尤其未使“对我们”的自我意识成为“对它”的。
/-! IV A. GW 9, 109–110。双方各自看见对方做同样的事。Mutual 只记两项行动。
若每一方要把对方看作也在承认自己，还须知道各方在当时能辨认什么。 -/
def Mutual (r : A → A → Prop) (a b : A) := r a b ∧ r b a

theorem mutual_maximal {r d : A → A → Prop}
    (inside : ∀ a b, d a b → r a b) (sym : ∀ a b, d a b → d b a) :
    ∀ a b, d a b → Mutual r a b :=
  fun a b h => ⟨inside a b h, inside b a (sym a b h)⟩

theorem mutual_exchange (r : A → A → Prop) (a b : A) :
    Mutual r a b ↔ Mutual r b a := survives_exchange r (a,b)
-- GW 9, 110、113。主奴关系中分开的角色在这里由 ab 和 ba 给出。证明追问删去顺序会丢掉什么。
theorem one_sided {r : A → A → Prop} {a b : A} (ab : r a b) (ba : ¬ r b a) :
    ¬ Mutual r a b ∧ ¬ Expresses UnorderedView (fun q : A × A => r q.1 q.2) := by
  refine ⟨fun h => ba h.2, ?_⟩
  apply lost_distinction (a := (a,b)) (b := (b,a)) _ ab ba
  funext x
  exact propext or_comm
-- GW 9, 111–112。acts 限定承认发生的时刻。冒生命之险与实际死亡之间的关系需另作说明。
theorem death_breaks_recognition {alive : A → Prop} {r : A → A → Prop}
    (acts : ∀ a b, r a b → alive a) {a b : A} (dead : ¬ alive b) :
    ¬ Mutual r a b := fun m => dead (acts b a m.2)

-- ¶¶195–196。活动赋予对象的形式，在活动过去后仍能显现。
-- 只跟踪该形式及其被劳动者认作自己所为的条件。
theorem labour_preserves_form (gives : A → X → Prop) (remains : X → Prop)
    (own : A → X → Prop) (a : A) (x : X) (made : gives a x)
    (lasts : ∀ y, gives a y → remains y)
    (finds : ∀ y, gives a y → remains y → own a y) :
    ∃ y, gives a y ∧ remains y ∧ own a y :=
  ⟨x, made, lasts x made, finds x made (lasts x made)⟩

-- ¶199。「在王座上如在锁链中」。以思维为自由的活动在两种处境中都发生。
theorem stoic_freedom (thinking dependent : A → Prop) (a b : A)
    (inChains : dependent a) (onThrone : ¬ dependent b)
    (thoughtA : thinking a) (thoughtB : thinking b) :
    (∃ x, thinking x ∧ dependent x) ∧ (∃ x, thinking x ∧ ¬ dependent x) ∧
    ¬ (∀ x, thinking x → ¬ dependent x) :=
  ⟨⟨a,thoughtA,inChains⟩,⟨b,thoughtB,onThrone⟩,fun free => free a thoughtA inChains⟩

/-- IV B, ¶205, GW 9, 121. Hegel shifts from speaking, seeing and hearing to ethical powers.
To reconstruct his verdict of contradiction, the premise about agreement concerns the very
determination that governs the act and the attitude the same subject takes towards it. -/
theorem whatMovesTheSceptic :
    ∀ (A D E : Type) (denies : A → D → Prop) (acts : A → E → Prop) (moves : D → E → Prop)
      (inAccord : A → Prop) (a : A), (∃ (e : E) (d : D), (acts a e) ∧ (moves d e) ∧ (denies a d))
      → (∀ (x : A) (e : E) (d : D), (inAccord x) → (acts x e) → (moves d e) → ¬denies x d) →
      ¬inAccord a := by
  intro A D E denies acts moves inAccord a instanceOfAction agreement fits
  obtain ⟨e,d,done,ground,verdict⟩ := instanceOfAction
  exact agreement a e d fits done ground verdict

/-- V A a, ¶¶249–250, GW 9, 142–143. The observer does not demand an experiment on every
stone. Analogy is offered as a justification that would yield only probability. Hegel locates
the observer's actual acceptance of the law in its appearance together with its character as
concept. -/
theorem validityOfTheLawOfFalling :
    ∀ (O : Type) (stone tried : O → Prop) (accepted appears concept probabilityAlone : Prop),
      accepted → (∃ (x : O), (stone x) ∧ ¬tried x) → (accepted → appears ∧ concept) →
      (probabilityAlone → ¬concept) → appears ∧ concept ∧ ¬probabilityAlone ∧ ¬(accepted → (∀ (x :
      O), (stone x) → (tried x))) := by
  intro O stone tried accepted appears concept probabilityAlone assent untested law merely
  obtain ⟨x,h,missing⟩ := untested
  obtain ⟨shown,universal⟩ := law assent
  exact ⟨shown,universal,fun only => merely only universal,fun all => missing (all assent x h)⟩

/-- V A c, ¶322, GW 9, 178–179. After citing Lichtenberg on physiognomy, Hegel identifies the
deed as the actuality of individuality. A completed deed is determinately murder, theft,
beneficence or a courageous deed. Such determination brings the indefinite possibilities of
what was merely meant to an end. -/
theorem actualityInTheDeed :
    ∀ (A D K : Type) (done actualIn : A → D → Prop) (isKind : D → K → Prop) (sayable ineffable : D
      → Prop) (a : A), (∃ (d : D), (done a d)) → (∀ (d : D), (done a d) → (actualIn a d) ∧ (∃ (k :
      K), (isKind d k))) → (∀ (d : D) (k : K), (isKind d k) → (sayable d)) → (∀ (d : D), (sayable
      d) → ¬ineffable d) → (∃ (d : D) (k : K), (done a d) ∧ (actualIn a d) ∧ (isKind d k) ∧
      (sayable d) ∧ ¬ineffable d) := by
  intro A D K done actualIn isKind sayable ineffable a exampleOf actuality speaks limit
  obtain ⟨d,act⟩ := exampleOf
  obtain ⟨real,k,h⟩ := actuality d act
  have expressed := speaks d k h
  exact ⟨d,k,act,real,h,expressed,limit d expressed⟩

/-- V B b, ¶¶373–374, GW 9, 204–205. Hegel specifies the content raised to the rank of law.
Each heart must recognize itself in what is law. It is by this very demand that the other
hearts oppose what they experience as the realization of another's law. -/
theorem oppositionOfTheOtherHearts :
    ∀ (A L : Type) (enacts findsOwn resists : A → L → Prop) (universal : L → Prop) (a b : A) (l :
      L), a ≠ b → (enacts a l) → (∀ (x : A), (enacts a l) → (findsOwn x l) → x = a) → ((universal
      l) → (∀ (x : A), (findsOwn x l))) → (∀ (x : A), ¬findsOwn x l → (resists x l)) → ¬findsOwn b
      l ∧ (resists b l) ∧ ¬universal l := by
  intro A L enacts findsOwn resists universal a b l distinct act only requirement reaction
  have alien : ¬ findsOwn b l := fun h => distinct (only b act h).symm
  exact ⟨alien,reaction b alien,fun all => alien (requirement all b)⟩


-- V B，211–213。若普遍善只有通过个体活动才现实，以去除一切个体活动为手段
-- 会连目标的现实性一起取消。
theorem virtue_and_world {active : A → Prop} {good : Prop}
    (mediated : good → ∃ i, active i) (sacrifice : ∀ i, ¬ active i) :
    ¬ good := by
  intro realised
  obtain ⟨i,h⟩ := mediated realised
  exact sacrifice i h

/-- V C b, ¶424, GW 9, 229–230. Hegel first applies the command to the act of proclaiming it.
Common reason replies that it meant the condition all along. That very reply lets Hegel say
that it spoke otherwise than it meant. He then considers the corrected wording. -/
theorem truthfulnessOfTheCommand :
    ∀ (U C : Type) (utters : U → C → Prop) (intends : U → C → Prop) (speaksTruly conforms : U →
      Prop) (u : U) (unqualified qualified : C), unqualified ≠ qualified → (utters u unqualified)
      → (intends u qualified) → (∀ (x : U) (c d : C), (speaksTruly x) → (utters x c) → (intends x
      d) → c = d) → (∀ (x : U), (conforms x) → (speaksTruly x)) → ¬speaksTruly u ∧ ¬conforms u := by
  intro U C utters intends speaksTruly conforms u unqualified qualified different spoken meant truth duty
  have failure : ¬ speaksTruly u := fun h => different (truth u unqualified qualified h spoken meant)
  exact ⟨failure,fun h => failure (duty u h)⟩

-- V C，233–234。以存在一个满足规则的占有分配解释“孤立地无矛盾”。
-- 每一物用 Option 表示唯一所有人或者无主，选定一物即可区分两个制度。
def Private (title : X → Option A) := ∀ x, ∃ a, title x = some a
def Ownerless (title : X → Option A) := ∀ x, title x = none

theorem law_test_underdetermines (person : A) (thing : X) :
    (∃ title : X → Option A, Private title) ∧
    (∃ title : X → Option A, Ownerless title) ∧
    ¬ ∃ title : X → Option A, Private title ∧ Ownerless title := by
  refine ⟨⟨fun _ => some person, fun _ => ⟨person,rfl⟩⟩,
    ⟨fun _ => none, fun _ => rfl⟩, ?_⟩
  rintro ⟨title,owns,noneHeld⟩
  obtain ⟨a,ha⟩ := owns thing
  have eq := ha.symm.trans (noneHeld thing)
  cases eq

/-- VI A b, ¶¶468–469, GW 9, 253–255. Hegel describes the deed that carries out one law
against the other. What makes the fulfilment of one call forth the other as an injured power
demanding vengeance is their connection in the ethical essence. The opposition is specified
for this deed. -/
theorem theOtherLawRousedByTheDeed :
    ∀ (D L : Type) (united : L → L → Prop) (executesAgainst : D → L → L → Prop) (fulfils injures
      rouses : D → L → Prop) (d : D) (l m : L), (united l m) → (executesAgainst d l m) → (∀ (x :
      D) (a b : L), (executesAgainst x a b) → (fulfils x a) ∧ (injures x b)) → (∀ (x : D) (a b :
      L), (united a b) → (fulfils x a) → (injures x b) → (rouses x b)) → (fulfils d l) ∧ (injures
      d m) ∧ (rouses d m) := by
  intro D L united executesAgainst fulfils injures rouses d l m bond act effect returnOf
  obtain ⟨done,hurt⟩ := effect d l m act
  exact ⟨done,hurt,returnOf d l m bond done hurt⟩

/-- VI A c, ¶¶477–480, GW 9, 260–262. Paragraph 477 describes the universal standing of
persons. In paragraph 480 Hegel distinguishes the universal form impressed upon possession
from what each person happens to possess. The premise that the latter falls within the power
of contingency and arbitrary choice is specific to his account of this legal condition. -/
theorem possessionInTheWorldOfPersons :
    ∀ (A O : Type) (member person : A → Prop) (possesses givenContent receivesForm property
      determinedByForm contingent : A → O → Prop), (∀ (a : A), (member a) → (person a)) → (∀ (a :
      A) (x : O), (person a) → (possesses a x) → (givenContent a x) ∧ (receivesForm a x)) → (∀ (a
      : A) (x : O), (possesses a x) → (receivesForm a x) → (property a x)) → (∀ (a : A) (x : O),
      (givenContent a x) → ¬determinedByForm a x) → (∀ (a : A) (x : O), (possesses a x) →
      ¬determinedByForm a x → (contingent a x)) → (∀ (a : A), (member a) → (person a) ∧ (∀ (x :
      O), (possesses a x) → (property a x) ∧ ¬determinedByForm a x ∧ (contingent a x))) := by
  intro A O member person possesses givenContent receivesForm property determinedByForm contingent all persons title empty chance a here
  have standing := all a here
  refine ⟨standing,?_⟩
  intro x has
  obtain ⟨contents,form⟩ := persons a x standing has
  have openContent := empty a x contents
  exact ⟨title a x has form,openContent,chance a x has openContent⟩

/-- VI B II a, ¶¶552–553, GW 9, 299–300. Hegel allows that the devotee too knows the object is
also wood or stone. He places this also outside adoration. This restriction on the relevance
of the material character within worship is a separate premise from the devotee's knowledge of
it. -/
theorem theMaterialOutsideWorship :
    ∀ (O : Type) (material knowsMaterial outsideWorship adorersView ascribedView : O → Prop) (o :
      O), (material o) → (∀ (x : O), (material x) → (knowsMaterial x) ∧ (outsideWorship x)) → (∀
      (x : O), (material x) → (ascribedView x)) → (∀ (x : O), (adorersView x) → ¬outsideWorship x)
      → (knowsMaterial o) ∧ (ascribedView o) ∧ ¬adorersView o ∧ ¬(∀ (x : O), (ascribedView x) →
      (adorersView x)) := by
  intro O material knowsMaterial outsideWorship adorersView ascribedView o matter also attributes worship
  obtain ⟨knows,outside⟩ := also o matter
  have attributed := attributes o matter
  have denied : ¬adorersView o := fun h => worship o h outside
  exact ⟨knows,attributed,denied,fun all => denied (all o attributed)⟩

/-- VI B III, ¶¶584–589, GW 9, 317–319. In paragraph 584 universal will is the will of all the
individuals as such. Paragraph 589 argues that for the universal to act it must concentrate
itself in an individual. Others still have a part, but a restricted one. -/
theorem theUniversalWillInAParticularDeed :
    ∀ (A D : Type) (member : A → Prop) (positive whole : D → Prop) (heads restricted actsEntirely
      : A → D → Prop), (∀ (d : D), (positive d) → (∃ (a : A), (member a) ∧ (heads a d))) → (∀ (a :
      A), (member a) → (∃ (b : A), (member b) ∧ b ≠ a)) → (∀ (a b : A) (d : D), (heads a d) →
      (member b) → b ≠ a → (restricted b d)) → (∀ (b : A) (d : D), (restricted b d) →
      ¬actsEntirely b d) → (∀ (d : D) (a : A), (whole d) → (member a) → (actsEntirely a d)) → (∀
      (d : D), (positive d) → (∃ (b : A), (member b) ∧ (restricted b d)) ∧ ¬whole d) := by
  intro A D member positive whole heads restricted actsEntirely head plurality limit partialAct demand d deed
  obtain ⟨a,one,leads⟩ := head d deed
  obtain ⟨b,other,different⟩ := plurality a one
  have part := limit a b d leads other different
  exact ⟨⟨b,other,part⟩,fun all => partialAct b d part (demand d b all other)⟩

/-- VI C a, ¶603, GW 9, 326–328. The nature at issue is the acting self's own sensibility. The
same consciousness that is to bring it into harmony with duty exists as moral consciousness in
the opposition of the two. Hegel describes completion as a task pushed to infinity. -/
theorem harmonyAndMoralConsciousness :
    ∀ (A : Type) (moralConsciousness opposition harmony required completed : A → Prop), (∀ (a :
      A), (moralConsciousness a) → (opposition a) ∧ (required a)) → (∀ (a : A), (harmony a) →
      ¬opposition a) → (∀ (a : A), (completed a) → (harmony a)) → (∀ (a : A), (moralConsciousness
      a) → (required a) ∧ ¬completed a) ∧ (∀ (a : A), (completed a) → ¬moralConsciousness a) := by
  intro A moralConsciousness opposition harmony required completed moral unity finish
  have excludes : ∀ a, completed a → ¬ moralConsciousness a :=
    fun a h m => unity a (finish a h) (moral a m).1
  exact ⟨fun a m => ⟨(moral a m).2,fun h => excludes a h m⟩,excludes⟩

/-- VI C c, ¶¶669–671, GW 9, 360–362. Hegel describes a return into self on each side. In
paragraph 670 he qualifies the thought of recognizing the other as good by saying more
precisely that the judge releases the determining distinction. The distinct movements of agent
and judge enter the same word of reconciliation. -/
theorem theWordOfReconciliation :
    ∀ (A : Type) (confesses givesUpDeed pardons givesUpJudgment recognizes : A → A → Prop), (∀ (a
      b : A), (confesses a b) → (givesUpDeed a b)) → (∀ (b a : A), (pardons b a) →
      (givesUpJudgment b a)) → (∀ (a b : A), (givesUpDeed a b) → (givesUpJudgment b a) →
      (recognizes a b) ∧ (recognizes b a)) → (∀ (a b : A), (confesses a b) → (pardons b a) →
      (givesUpDeed a b) ∧ (givesUpJudgment b a) ∧ (recognizes a b) ∧ (recognizes b a)) := by
  intro A confesses givesUpDeed pardons givesUpJudgment recognizes confession forgiveness reconciliation a b avow pardon
  have deed := confession a b avow
  have judgment := forgiveness b a pardon
  exact ⟨deed,judgment,reconciliation a b deed judgment⟩

/-- 登记关系的直接像，供下文《法哲学原理》中的登记证明使用。 -/
def Presented (s : X → Y) (p : X → Prop) (y : Y) := ∃ x, s x = y ∧ p x

/-- VII, ¶¶678–679, GW 9, 364–366. Hegel distinguishes spirit in its actual world and spirit
conscious of itself as spirit. He says that for us they are one. Their equality for spirit
itself requires that its object enjoy a free actuality in which spirit remains conscious of
itself. -/
theorem actualityAsTheGarmentOfRepresentation :
    ∀ (F : Type) (represents garmentOnly freeActuality expressesSpirit complete : F → Prop), (∃ (f
      : F), (represents f) ∧ (garmentOnly f)) → (∀ (f : F), (garmentOnly f) → ¬freeActuality f) →
      (∀ (f : F), (expressesSpirit f) → (freeActuality f)) → (∀ (f : F), (complete f) →
      (expressesSpirit f)) → (∃ (f : F), (represents f) ∧ ¬freeActuality f ∧ ¬expressesSpirit f ∧
      ¬complete f) := by
  intro F represents garmentOnly freeActuality expressesSpirit complete initial clothing expression perfection
  obtain ⟨f,rep,image⟩ := initial
  have lacks := clothing f image
  have fallsShort : ¬ expressesSpirit f := fun h => lacks (expression f h)
  exact ⟨f,rep,lacks,fallsShort,fun h => fallsShort (perfection f h)⟩

/-- VII A c, ¶¶695–697, GW 9, 374–375. The work bears the figure of self-consciousness. Hegel
says that the sound generated by light shows only an outer self. In paragraph 697 he specifies
that the soul of this human-shaped statue does not yet come from within. -/
theorem theSoundOfTheStatue :
    ∀ (W : Type) (humanShape needsSun sounds externalSound speaks innerVoice : W → Prop), (∃ (w :
      W), (humanShape w) ∧ (needsSun w) ∧ (sounds w)) → (∀ (w : W), (needsSun w) → (sounds w) →
      (externalSound w)) → (∀ (w : W), (externalSound w) → ¬innerVoice w) → (∀ (w : W), (speaks w)
      → (innerVoice w)) → (∃ (w : W), (humanShape w) ∧ (sounds w) ∧ (externalSound w) ∧ ¬speaks w) := by
  intro W humanShape needsSun sounds externalSound speaks innerVoice statue light outside language
  obtain ⟨w,human,sun,tone⟩ := statue
  have external := light w sun tone
  exact ⟨w,human,tone,external,fun h => outside w external (language w h)⟩

/-- VII B c, ¶¶742–743, GW 9, 397. In paragraph 742 the distinction of actual self-
consciousness from substance and fate is traced both in the audience and in those who take
part in the action. The actor and mask come apart before that very audience. Paragraph 743
calls for the heroes' self-consciousness to emerge from its mask. -/
theorem theTragicHeroOnStage :
    ∀ (S A R : Type) (stillDivided : Prop) (spectator fears pities : S → Prop) (watches : S → R →
      Prop) (plays joinedOutwardly : A → R → Prop) (seesActor : S → A → Prop) (seesMask : S → R →
      Prop), stillDivided → (∃ (s : S) (a : A) (r : R), (spectator s) ∧ (watches s r) ∧ (plays a
      r)) → (∀ (s : S), stillDivided → (spectator s) → (fears s) ∨ (pities s)) → (∀ (a : A) (r :
      R), stillDivided → (plays a r) → (joinedOutwardly a r)) → (∀ (s : S) (a : A) (r : R),
      (watches s r) → (joinedOutwardly a r) → (seesActor s a) ∧ (seesMask s r)) → (∃ (s : S) (a :
      A) (r : R), ((fears s) ∨ (pities s)) ∧ (plays a r) ∧ (joinedOutwardly a r) ∧ (seesActor s a)
      ∧ (seesMask s r)) := by
  intro S A R stillDivided spectator fears pities watches plays joinedOutwardly seesActor seesMask separation play audience acting divides
  obtain ⟨s,a,r,present,looks,role⟩ := play
  have outward := acting a r separation role
  exact ⟨s,a,r,audience s separation present,role,outward,divides s a r looks outward⟩

/-- VII B c, ¶¶744–747, GW 9, 397–400. The actor can play with the mask and come forward again
in ordinary actuality. In paragraph 747 Hegel describes the singular self as the power through
which the gods disappear and which maintains itself in that very disappearance. -/
theorem theSelfPlaysWithTheMask :
    ∀ (A M : Type) (assumes laysAside outlives mocks : A → M → Prop) (claimsIndependence
      losesIndependence : M → Prop) (a : A), (∃ (m : M), (assumes a m) ∧ (claimsIndependence m) ∧
      (laysAside a m)) → (∀ (m : M), (assumes a m) → (claimsIndependence m) → (mocks a m)) → (∀ (m
      : M), (mocks a m) → (laysAside a m) → (losesIndependence m) ∧ (outlives a m)) → (∃ (m : M),
      (assumes a m) ∧ (mocks a m) ∧ (losesIndependence m) ∧ (outlives a m)) := by
  intro A M assumes laysAside outlives mocks claimsIndependence losesIndependence a play irony result
  obtain ⟨m,wears,claim,drops⟩ := play
  have mockery := irony m wears claim
  exact ⟨m,wears,mockery,result m mockery drops⟩

/-- VII C, ¶¶784–785, GW 9, 418–419. Hegel describes how the natural meaning of the death of
this individual is transformed in the spiritual self-consciousness of the community. He then
stresses that the abstraction of the divine essence also dies. The premise of apprehending
this event in spirit governs the inference. -/
theorem theDeathOfTheMediator :
    ∀ (E C : Type) (death endsSeparateSelf endsAbstractEssence : E → Prop) (grasps universalSelf
      actualityOfSpirit : C → E → Prop) (c : C) (e : E), (death e) → (grasps c e) → (∀ (x : E),
      (death x) → (grasps c x) → (endsSeparateSelf x) ∧ (endsAbstractEssence x)) → (∀ (x : E),
      (grasps c x) → (endsSeparateSelf x) → (universalSelf c x)) → (∀ (x : E), (universalSelf c x)
      → (endsAbstractEssence x) → (actualityOfSpirit c x)) → (endsSeparateSelf e) ∧
      (endsAbstractEssence e) ∧ (universalSelf c e) ∧ (actualityOfSpirit c e) := by
  intro E C death endsSeparateSelf endsAbstractEssence grasps universalSelf actualityOfSpirit c e died understood twoSides universal actual
  obtain ⟨individual,abstraction⟩ := twoSides e died understood
  have shared := universal e understood individual
  exact ⟨individual,abstraction,shared,actual e shared abstraction⟩

/-- VIII, ¶¶794–798, GW 9, 425–428. Paragraph 796 returns to confession and to the
relinquishing of a hardened universality. The inference carries forward the mutual recognition
of paragraph 670. The further identification of this activity with the content of religion
belongs to paragraph 797 and enters as a separate premise. Paragraph 798 names the resulting
form of knowing. -/
theorem theContentInTheFormOfTheSelf :
    ∀ (A C : Type) (confesses givesUpDeed pardons givesUpJudgment recognizes : A → A → Prop)
      (religiousContent representedAsOther formOfSelf conceptuallyKnown : C → Prop) (ownActivity :
      A → A → C → Prop) (a b : A), (∀ (x y : A), (confesses x y) → (givesUpDeed x y)) → (∀ (y x :
      A), (pardons y x) → (givesUpJudgment y x)) → (∀ (x y : A), (givesUpDeed x y) →
      (givesUpJudgment y x) → (recognizes x y) ∧ (recognizes y x)) → (confesses a b) → (pardons b
      a) → (∃ (c : C), (religiousContent c) ∧ (representedAsOther c)) → (∀ (c : C),
      (religiousContent c) → (representedAsOther c) → (recognizes a b) → (recognizes b a) →
      (ownActivity a b c)) → (∀ (c : C), (ownActivity a b c) → (formOfSelf c)) → (∀ (c : C),
      (religiousContent c) → (formOfSelf c) → (conceptuallyKnown c)) → (∃ (c : C),
      (religiousContent c) ∧ (representedAsOther c) ∧ (ownActivity a b c) ∧ (formOfSelf c) ∧
      (conceptuallyKnown c)) := by
  intro A C confesses givesUpDeed pardons givesUpJudgment recognizes religiousContent representedAsOther formOfSelf conceptuallyKnown ownActivity a b release forgive together avow pardon represented identity shape concept
  have accord := theWordOfReconciliation A confesses givesUpDeed pardons givesUpJudgment recognizes release forgive together a b avow pardon
  obtain ⟨c,content,other⟩ := represented
  have own := identity c content other accord.2.2.1 accord.2.2.2
  have form := shape c own
  exact ⟨c,content,other,own,form,concept c content form⟩

/-- VIII, ¶808, GW 9, 433. The opening movement of paragraph 808 is a going into self. Spirit
leaves its existence, which is preserved in the night of its self-consciousness. What is
preserved is this vanished existence, now sublated. -/
theorem theVanishedExistencePreserved :
    ∀ (S F : Type) (knowsSubstance returns : S → Prop) (inhabits leaves entrusts preserved : S → F
      → Prop), (∀ (s : S), (knowsSubstance s) → (returns s)) → (∀ (s : S) (f : F), (returns s) →
      (inhabits s f) → (leaves s f) ∧ (entrusts s f)) → (∀ (s : S) (f : F), (entrusts s f) →
      (preserved s f)) → (∀ (s : S) (f : F), (knowsSubstance s) → (inhabits s f) → (leaves s f) ∧
      (preserved s f)) := by
  intro S F knowsSubstance returns inhabits leaves entrusts preserved knowing movement memory s f attained inForm
  obtain ⟨left,committed⟩ := movement s f (knowing s attained) inForm
  exact ⟨left,memory s f committed⟩

/-- VIII, ¶808, GW 9, 433–434. The two clauses at the close of paragraph 808 qualify one and
the same preservation of the spirits. Both range over the spirits whose world and formation
pass into the new beginning. The identification of their union with comprehended history and
thus with recollection is taken from Hegel's closing sentence. -/
theorem historyAndTheScienceOfAppearingKnowledge :
    ∀ (S R : Type) (spirit : S → Prop) (preserves contingentExistence conceptualOrganization : R →
      S → Prop) (history science comprehendedHistory recollection : R → Prop), (∀ (r : R), (∀ (s :
      S), (spirit s) → (preserves r s) ∧ (contingentExistence r s)) → (history r)) → (∀ (r : R),
      (∀ (s : S), (spirit s) → (preserves r s) ∧ (conceptualOrganization r s)) → (science r)) → (∀
      (r : R), (history r) → (science r) → (comprehendedHistory r)) → (∀ (r : R),
      (comprehendedHistory r) → (recollection r)) → (∀ (r : R), (∀ (s : S), (spirit s) →
      (preserves r s) ∧ (contingentExistence r s) ∧ (conceptualOrganization r s)) → (history r) ∧
      (science r) ∧ (comprehendedHistory r) ∧ (recollection r)) := by
  intro S R spirit preserves contingentExistence conceptualOrganization history science comprehendedHistory recollection freeSide organizedSide joint memory r keeps
  have historical := freeSide r (fun s h => ⟨(keeps s h).1,(keeps s h).2.1⟩)
  have scientific := organizedSide r (fun s h => ⟨(keeps s h).1,(keeps s h).2.2⟩)
  have concept := joint r historical scientific
  exact ⟨historical,scientific,concept,memory r concept⟩

end PhilosophyLean.Spirit


namespace PhilosophyLean.RightDevelopment

open PhilosophyLean.Spirit
variable {A X Y Z : Type}

/-! 序言 XXIII–XXIV，§§1–3、32。哲学把握已经成熟的形态。将完成一次
形成过程的时间与理解它的时间列为不同函数。概念先后也不等于历时先后。 -/
def Retrospective (formed grasped : X → Nat) := ∀ x, formed x ≤ grasped x

theorem later_understanding {formed grasped : X → Nat}
    (after : Retrospective formed grasped) {a b : X}
    (reversed : grasped a < formed b) :
    formed a < formed b ∧ grasped a < grasped b :=
  ⟨Nat.lt_of_le_of_lt (after a) reversed, Nat.lt_of_lt_of_le reversed (after b)⟩

-- §§3、212 在公开法律处重返。理念的对象包括概念与实现，§2 明列法概念的演绎为先决。
-- §§5–7：抽去规定和重新规定。保存主体只表达自我规定的一个约束。
structure Will (A X : Type) where
  self : A
  content : Option X

def abstractFrom (w : Will A X) : Will A X := ⟨w.self, none⟩
def determine (w : Will A X) (x : X) : Will A X := ⟨w.self, some x⟩

theorem remains_itself (w : Will A X) (x : X) :
    let u := determine (abstractFrom w) x
    u.self = w.self ∧ u.content ≠ (abstractFrom w).content ∧
    abstractFrom u = abstractFrom w := by
  exact ⟨rfl, (fun h => nomatch h), rfl⟩


/-! §§5–7，特别是 §7 附释，初印本 19–20 页。
为避免把同一主体标签误当作意志的现实统一，另考察能否通过意志活动再取回
已经扬弃的规定。给定哪些内容可由这个人自己设定。允许撤回，即使该内容当初
来自外部。只有能重新设定的内容，撤回后才有可能由自身活动取回。 -/
inductive Volition (canSet : A → X → Prop) : Will A X → Will A X → Prop where
  | withdraw (w : Will A X) : Volition canSet w (abstractFrom w)
  | posit (a : A) (x : X) : canSet a x → Volition canSet ⟨a,none⟩ ⟨a,some x⟩

def Ownable (canSet : A → X → Prop) (w : Will A X) :=
  ∀ x, w.content = some x → canSet w.self x

-- 从无规定状态出发，能到达的恰是仍属同一人、且其内容可以由此人设定的状态。
theorem free_determinations {canSet : A → X → Prop} {a : A} {u : Will A X} :
    Develops (Volition canSet) ⟨a,none⟩ u ↔ u.self = a ∧ Ownable canSet u := by
  constructor
  · intro path
    induction path with
    | start => exact ⟨rfl, fun _ eq => nomatch eq⟩
    | advance _ step ih =>
      cases step with
      | withdraw w => exact ⟨ih.1, fun _ eq => nomatch eq⟩
      | posit i x h =>
        refine ⟨ih.1, ?_⟩
        intro y same
        exact Option.some.inj same ▸ h
  · rintro ⟨eq,h⟩
    cases u with
    | mk i content =>
      change i = a at eq
      subst i
      cases content with
      | none => exact .start
      | some x => exact .advance .start (.posit a x (h x rfl))

-- 若初始规定只能由别的力量施加，主体标签虽保持，回复自身的强条件仍失败。
theorem freely_recovered {canSet : A → X → Prop} {w : Will A X} :
    (∀ v, Develops (Volition canSet) w v ↔
      Develops (Volition canSet) (abstractFrom w) v) ↔ Ownable canSet w := by
  have cut : Develops (Volition canSet) w (abstractFrom w) :=
    .advance .start (.withdraw w)
  refine (reflection_iff cut).trans ?_
  exact ⟨fun h => (free_determinations.mp h).2,
    fun h => free_determinations.mpr ⟨rfl,h⟩⟩


theorem imposed_content {canSet : A → X → Prop} {a : A} {x : X}
    (external : ¬ canSet a x) :
    let w : Will A X := ⟨a,some x⟩
    (abstractFrom w).self = w.self ∧
    ¬ Develops (Volition canSet) (abstractFrom w) w := by
  exact ⟨rfl, fun h => external ((free_determinations.mp h).2 x rfl)⟩

-- 有可自设的内容时，抽象与特殊化真正产生相异规定，且每一可达状态都能返回。
theorem willing_as_mediation {canSet : A → X → Prop} {a : A} {x : X}
    (may : canSet a x) :
    (∀ v, ImpliedByPurpose (Volition canSet) ⟨a,none⟩ v ↔
      Develops (Volition canSet) ⟨a,some x⟩ v) ∧
    (∃ v, Develops (Volition canSet) ⟨a,none⟩ v ∧ v ≠ ⟨a,none⟩) ∧
    (¬ Expresses History.result (Retains (fun v : Will A X => v = ⟨a,some x⟩))) := by
  apply restored_equality (Volition.posit a x may)
  · intro eq
    exact nomatch (congrArg Will.content eq : some x = none)
  · intro z reach
    have same := (free_determinations.mp reach).1
    have returns : abstractFrom z = (⟨a,none⟩ : Will A X) :=
      congrArg (fun i => Will.mk i (none : Option X)) same
    rw [← returns]
    exact .advance .start (.withdraw z)

-- §7 附释把自我相关的否定性的证明交给逻辑学。本模型从可自设的条件出发，
-- 不把 canSet 当作已经从无规定性推出的能力。

-- §§15、21、27、29–33。任意选择虽可替换内容，若给定素材排除自由这个目的，
-- 只在其间选择便不能以自由本身为对象。未从选择演绎意志以自身为内容。
theorem arbitrary_choice_limit (given : X → Prop) (freedom : X)
    (excluded : ¬ given freedom) (w : Will A X) :
    ¬ ∃ x, given x ∧ determine w x = determine w freedom := by
  rintro ⟨x, available, eq⟩
  have h : some x = some freedom := congrArg Will.content eq
  exact excluded (Option.some.inj h ▸ available)

/-! I. 抽象法。§§34–41、45–46、50–54。只追踪一件可分离的外物。
title 是承认的所有权，hands 是实际占有。无主、将意志置于此物和可辨识的占有行动
是此处原始取得的条件。人的能力本身不能进入物品交易。 -/
structure Holding (A : Type) where
  title : Option A
  hands : Option A

def FreeToTake (h : Holding A) (w : Will A X) (thing : X) (visible : Prop) :=
  h.title = none ∧ w.content = some thing ∧ visible

def possess (w : Will A X) : Holding A := ⟨some w.self, some w.self⟩

inductive Acquisition (h : Holding A) (w : Will A X) (x : X) (visible : Prop) :
    Holding A → Prop where
  | take : FreeToTake h w x visible → Acquisition h w x visible (possess w)

theorem initial_acquisition (h : Holding A) (w : Will A X) (x : X)
    {visible : Prop} (vacant : h.title = none) (publicAct : visible) :
    let u := determine (abstractFrom w) x
    Acquisition h u x visible (possess u) ∧
    (possess u).title = some w.self ∧
    ∀ v : Will A X, ¬ FreeToTake (possess u) v x visible := by
  refine ⟨.take ⟨vacant, rfl, publicAct⟩, congrArg some (remains_itself w x).1, ?_⟩
  intro _ next
  exact nomatch next.1

-- §§59–62：全体用途若归甲，而乙仍享有其中一项排他的用途，就有冲突。
theorem all_use {entitled : A → X → Prop} {a b : A}
    (exclusive : ∀ i j x, entitled i x → entitled j x → i = j)
    (all : ∀ x, entitled a x) (part : ∃ x, entitled b x) : a = b := by
  obtain ⟨x, h⟩ := part
  exact exclusive a b x (all x) h

-- §§65–67。若限期只让出若干产品或服务，期限外仍有可自行支配的活动。
theorem limited_service {sold : X → Prop} {person : X → Prop}
    (outside : ∃ x, person x ∧ ¬ sold x) : ¬ ∀ x, person x → sold x := by
  obtain ⟨x, mine, free⟩ := outside
  exact fun h => free (h x mine)

/-! §§71、74–75、78–81。共同意思只及缔约双方。以双方同意、意思已经表示、
物可让渡、让与人有权为此模型的订约条件。初印本 §79 印刷页 82（PDF 107）。 -/
structure Pact (A : Type) where
  seller : A
  buyer : A
  consents : A → Prop
  declared : Prop
  alienable : Prop

def Agreed (d : Pact A) := d.consents d.seller ∧ d.consents d.buyer ∧ d.declared
def Valid (h : Holding A) (d : Pact A) :=
  h.title = some d.seller ∧ Agreed d ∧ d.alienable

def stipulate (h : Holding A) (d : Pact A) : Holding A := ⟨some d.buyer, h.hands⟩
def deliver (h : Holding A) : Holding A := ⟨h.title, h.title⟩

inductive Transfer (h : Holding A) (d : Pact A) : Holding A → Prop where
  | contract : Valid h d → Transfer h d (stipulate h d)

theorem agreement_is_particular {d : Pact A} {third : A}
    (yes : Agreed d) (no : ¬ d.consents third) :
    third ≠ d.seller ∧ third ≠ d.buyer ∧ ¬ ∀ a, d.consents a := by
  exact ⟨fun e => no (e.symm ▸ yes.1), fun e => no (e.symm ▸ yes.2.1), fun h => no (h third)⟩

theorem title_before_delivery {h k : Holding A} {d : Pact A} (tr : Transfer h d k)
    (held : h.hands = some d.seller) (two : d.seller ≠ d.buyer) :
    k.title = some d.buyer ∧ k.hands ≠ k.title ∧
    (deliver k).title = k.title ∧ (deliver k).hands = some d.buyer := by
  cases tr
  refine ⟨rfl, ?_, rfl, rfl⟩
  intro eq
  exact two (Option.some.inj (held.symm.trans eq))

-- §§84–86。旧占有与新权原可同时被主张。两人无法同为该物唯一的权利人。
def Claim (h : Holding A) (a : A) := h.hands = some a ∨ h.title = some a
def Resolves (h : Holding A) (verdict : A → Prop) :=
  ∀ a, verdict a ↔ h.title = some a

theorem competing_grounds {h k : Holding A} {d : Pact A} (tr : Transfer h d k)
    (held : h.hands = some d.seller) (two : d.seller ≠ d.buyer) :
    Claim k d.seller ∧ Claim k d.buyer ∧ ¬ Resolves k (Claim k) := by
  obtain ⟨buyer, split, _⟩ := title_before_delivery tr held two
  have still : k.hands = some d.seller := by cases tr; exact held
  exact ⟨Or.inl still, Or.inr buyer,
    fun h => split (still.trans ((h _).mp (Or.inl still)).symm)⟩

-- §§87–89。让与人以他人物品冒充自己的。双方合意仍不足以成立这里的转移。
theorem apparent_title {h : Holding A} {d : Pact A} {other : A}
    (assent : Agreed d) (actual : h.title = some other) (falseClaim : other ≠ d.seller) :
    Agreed d ∧ ¬ ∃ k, Transfer h d k := by
  refine ⟨assent, ?_⟩
  rintro ⟨k,tr⟩
  cases tr with
  | contract valid => exact falseClaim (Option.some.inj (actual.symm.trans valid.1))

-- §§90–99。只讨论恢复外在占有，§98 的民事补偿与 §99 的犯罪扬弃分开。
def dispossess (h : Holding A) (a : A) : Holding A := ⟨h.title, some a⟩

theorem civil_repair (h : Holding A) (a : A) (held : h.hands = h.title) :
    deliver (dispossess h a) = h := by
  cases h with
  | mk title hands =>
    change hands = title at held
    cases held
    rfl

-- §§102–104。若双方把对方的报复都当作新的侵害，每一轮之后还有下一轮。
def grievance (pair : A × A) : Nat → A × A
  | 0 => pair
  | n+1 => flip (grievance pair n)

theorem repeated_revenge {injury : A → A → Prop} {a b : A}
    (first : injury a b) (returning : ∀ i j, injury i j → injury j i) :
    ∀ n, injury (grievance (a,b) n).1 (grievance (a,b) n).2 := by
  intro n
  induction n with
  | zero => exact first
  | succ _ ih => exact returning _ _ ih

-- 缺口：外在恢复或循环都没有演绎惩罚的正当性，也未推出 §104 的主观意志。
/-! II. 道德，§§105、113、115–120。Tat 的改变、所知的情况、内在的后果。
本模型先作归责的最低筛选。对有思维能力的行动者应当归知哪些普遍性质，另列条件。 -/
structure Deed (X : Type) where
  changed : X → Prop
  inherent : X → Prop
  knew : X → Prop

def Imputed (d : Deed X) (x : X) := d.changed x ∧ d.inherent x ∧ d.knew x

theorem imputability_limits (d : Deed X)
    (accidental : ∃ x, d.changed x ∧ ¬ d.inherent x)
    (own : ∃ x, Imputed d x) :
    (¬ ∀ x, d.changed x → Imputed d x) ∧ ¬ ∀ x, ¬ Imputed d x := by
  obtain ⟨i,act,other⟩ := accidental
  obtain ⟨j,h⟩ := own
  exact ⟨fun all => other (all i act).2.1, fun none => none j h⟩

theorem intentional_kind (d : Deed X) (kind : X → Y) (understood : Y → Prop)
    (reflective : ∀ x, d.changed x → d.inherent x → understood (kind x) → d.knew x)
    {x y : X} (same : kind x = kind y) (intent : understood (kind x))
    (real : d.changed y) (own : d.inherent y) : Imputed d y :=
  ⟨real, own, reflective y real own (same ▸ intent)⟩

-- §§124–129。福利动机与危及整个生命时的紧急权利分开。
-- 此处只比较所有权异议，没有概括一切正当理由。
def PropertyDefence (titleRespected lifeAtStake limitedLoss : Prop) :=
  titleRespected ∨ (lifeAtStake ∧ limitedLoss)

theorem necessity_boundary {title life loss : Prop} (infringed : ¬ title)
    (partialLoss : loss) : PropertyDefence title life loss ↔ life := by
  constructor
  · intro h
    exact (h.resolve_left infringed).1
  · exact fun h => Or.inr ⟨h, partialLoss⟩


-- §§134–135、137、139。形式检验孤立地容许无主制。若先规定对他人既有私产的尊重，
-- 未经同意把他人之物转为己有就发生具体冲突。沿用 V C 的两种分配。
def RespectsOthers (a : A) (before after : X → Option A) (consent : X → Prop) :=
  ∀ x b, before x = some b → b ≠ a → ¬ consent x → after x = some b

theorem formal_duty {before after : X → Option A} {a b : A} {x : X}
    {consent : X → Prop} (owned : before x = some b) (other : b ≠ a)
    (without : ¬ consent x) (taken : after x = some a) :
    (∃ title : X → Option A, Ownerless title) ∧
    (∃ title : X → Option A, Private title) ∧
    ¬ RespectsOthers a before after consent := by
  obtain ⟨yes,no,_⟩ := law_test_underdetermines a x
  exact ⟨no, yes, fun h => other (Option.some.inj
    ((h x b owned other without).symm.trans taken))⟩

-- §§141–142。主观确信与客观善的一致还要在行动中实现。
def Realised (d : Deed X) (good : X → Prop) := ∀ x, Imputed d x ↔ good x

theorem practice_required {d : Deed X} {good : X → Prop}
    (agrees : ∀ x, d.knew x ↔ good x) :
    Realised d good ↔ ∀ x, good x → d.changed x ∧ d.inherent x := by
  constructor
  · intro h x hx
    exact ⟨((h x).mpr hx).1, ((h x).mpr hx).2.1⟩
  · intro h x
    exact ⟨fun imp => (agrees x).mp imp.2.2, fun hx =>
      ⟨(h x hx).1, (h x hx).2, (agrees x).mpr hx⟩⟩

-- 未从善或良心演绎制度。以下改问：哪些制度安排能使相互依赖的权利与义务落实？
/-! III. 伦理，§§148–155。以受益者与履行者间的一项关系记录特定义务。
有权要求别人做什么与有义务为别人做什么，只有在附加条件下才有同一主体范围。 -/
def HasRight (owes : A → A → Prop) (a : A) := ∃ b, owes b a
def HasDuty (owes : A → A → Prop) (a : A) := ∃ b, owes a b

theorem common_membership {owes : A → A → Prop} {member : A → Prop}
    (parties : ∀ a b, owes a b → member a ∧ member b)
    (claims : ∀ a, member a → HasRight owes a)
    (serves : ∀ a, member a → HasDuty owes a) :
    ∀ a, HasRight owes a ↔ HasDuty owes a := by
  intro a
  constructor
  · rintro ⟨b,h⟩
    exact serves a (parties b a h).2
  · rintro ⟨b,h⟩
    exact claims a (parties a b h).1

-- A. §§158、161–163、170–175。以家庭这一法人与个别成员分别作为所有权主体。
-- 共同财产可对所有成员产生请求权，无人因此取得其私人所有权。
inductive Owner (A : Type) where
  | person (a : A)
  | household (members : A → Prop)

def Share (h : Holding (Owner A)) (a : A) :=
  ∃ m, h.title = some (.household m) ∧ m a

theorem family_estate {m : A → Prop} {h : Holding (Owner A)}
    (shared : h.title = some (.household m)) {a : A} (kin : m a) :
    Share h a ∧ h.title ≠ some (.person a) := by
  refine ⟨⟨m,shared,kin⟩, ?_⟩
  intro mine
  have e := Option.some.inj (shared.symm.trans mine)
  cases e

-- §§175–181。成年成员能够另行取得私产，家庭原有财产并不因这一能力而分割。
theorem emancipation {m : A → Prop} {h : Holding (Owner A)}
    (shared : h.title = some (.household m)) {a : A} (kin : m a)
    (w : Will (Owner A) X) (independent : w.self = .person a)
    (newThing : Holding (Owner A)) (vacant : newThing.title = none) (x : X) :
    Share h a ∧ h.title ≠ some (.person a) ∧
    ∃ k, Acquisition newThing (determine (abstractFrom w) x) x True k ∧
      k.title = some (.person a) := by
  obtain ⟨share,notMine⟩ := family_estate shared kin
  obtain ⟨takes,title,_⟩ := initial_acquisition newThing w x vacant True.intro
  exact ⟨share, notMine, _, takes, title.trans (congrArg some independent)⟩

-- B. §§182–183、198–199。分工下某需要只有别人能供应。由满足条件推出他人劳动。
def Supplied (needs makes : A → X → Prop) (a : A) :=
  ∀ x, needs a x → ∃ b, makes b x

theorem division_of_labour {needs makes : A → X → Prop} {a : A}
    (specialised : ∃ x, needs a x ∧ ¬ makes a x)
    (met : Supplied needs makes a) :
    ∃ b, b ≠ a ∧ ∃ x, needs a x ∧ makes b x := by
  obtain ⟨x,hx,notOwn⟩ := specialised
  obtain ⟨b,hb⟩ := met x hx
  exact ⟨b, fun eq => notOwn (eq ▸ hb), x, hx, hb⟩

-- §§209–212、215、217、219–221、228。将可公开判定的权原与当事人眼见的占有区别。
def PublicTitle (register : Holding A → Y) :=
  ∀ a : A, Expresses register (fun k => k.title = some a)

theorem possession_insufficient {h k : Holding A} {d : Pact A}
    (tr : Transfer h d k) (held : h.hands = some d.seller) (two : d.seller ≠ d.buyer) :
    ¬ PublicTitle (Holding.hands : Holding A → Option A) := by
  have buyer := (title_before_delivery tr held two).1
  cases tr with
  | contract valid =>
    intro public
    apply lost_distinction (a := h) (b := stipulate h d)
      (s := Holding.hands) (p := fun t => t.title = some d.seller) rfl valid.1 _ (public d.seller)
    exact fun eq => two (Option.some.inj (eq.symm.trans buyer))

def Adjudicates (register : Holding A → Y) :=
  ∃ court : Y → A → Prop, ∀ h, Resolves h (court (register h))

theorem public_adjudication {register : Holding A → Y} :
    Adjudicates register ↔ PublicTitle register := by
  constructor
  · rintro ⟨court,h⟩ a
    exact ⟨fun y => court y a, fun k => h k a⟩
  · intro public
    refine ⟨fun y a => Presented register (fun k => k.title = some a) y, ?_⟩
    intro k a
    constructor
    · rintro ⟨j,same,hj⟩
      exact expresses_iff.mp (public a) j k same hj
    · exact fun hk => ⟨k,rfl,hk⟩


-- §212。制定程序能使一条规则以实在法形式出现；它的内容可能偏离自在的法。
-- 若前一节的占有证据被当作判决准则，给出具体可执行而误判的案件。
theorem positive_rule_can_err {h k : Holding A} {d : Pact A}
    (tr : Transfer h d k) (held : h.hands = some d.seller) (two : d.seller ≠ d.buyer) :
    ∃ decideTitle : Option A → A → Prop,
    Resolves h (decideTitle h.hands) ∧ ¬ Resolves k (decideTitle k.hands) := by
  obtain ⟨buyer,split,_⟩ := title_before_delivery tr held two
  cases tr with
  | contract v =>
    refine ⟨fun observed a => observed = some a, ?_, ?_⟩
    · intro a
      rw [held, v.1]
    · intro h
      exact split (held.trans ((h d.seller).mp held).symm)

-- §245。只看原文对工作的第二种设想。需求吸收量不变且已有过剩时，
-- 再增加正产出会严格增加未被吸收的部分。
theorem poverty_by_more_output {output demand extra : Nat}
    (surplus : demand ≤ output) (newWork : 0 < extra) :
    output - demand < output + extra - demand := by
  apply Nat.lt_of_add_lt_add_right (n := demand)
  have enlarged := Nat.le_trans surplus (Nat.le_add_right output extra)
  rw [Nat.sub_add_cancel surplus, Nat.sub_add_cancel enlarged]
  exact Nat.lt_add_of_pos_right newWork

-- §§230、241–245、252、255–256。法人团体关照成员仍可能留下无保障的外人。
def ProtectedBy (belongs : A → X → Prop) (helps : X → A → Prop) (a : A) :=
  ∃ guild, belongs a guild ∧ helps guild a

theorem corporate_limit {belongs : A → X → Prop} {helps : X → A → Prop}
    (care : ∀ a g, belongs a g → helps g a)
    (outside : ∃ a, ∀ g, ¬ belongs a g) :
    (∀ a, (∃ g, belongs a g) → ProtectedBy belongs helps a) ∧
    ¬ ∀ a, ProtectedBy belongs helps a := by
  constructor
  · rintro a ⟨g,h⟩
    exact ⟨g,h,care a g h⟩
  · intro all
    obtain ⟨a,absent⟩ := outside
    obtain ⟨g,h,_⟩ := all a
    exact absent g h

-- C. §§257–261、268。普遍目的与特殊权利。以人人都能请求和承担义务为成员条件，
-- 再以机构的实际履行衔接 §§141–142。这里未推出服从国家的义务。
theorem enacted_rights {owes : A → A → Prop} {members : A → Prop} {d : Deed A}
    (parties : ∀ a b, owes a b → members a ∧ members b)
    (claims : ∀ a, members a → HasRight owes a)
    (serves : ∀ a, members a → HasDuty owes a)
    (knows : ∀ a, d.knew a ↔ HasDuty owes a)
    (acts : ∀ a, HasDuty owes a → d.changed a ∧ d.inherent a) :
    Realised d (HasRight owes) := by
  have h := (practice_required knows).mpr acts
  exact fun a => (h a).trans ((common_membership parties claims serves a).symm)

-- §§272–275、287、298–299。立法、归摄、最后决定须彼此配合。模型只考察
-- 一种权限配置：若原始案情被归类时漏掉有法律意义的差别，最后决定无法补回。
def Governs (classify : X → Y) (decideCase : Y → Z) (law : X → Prop) :=
  Expresses (fun x => decideCase (classify x)) law

theorem powers_coordinate {classify : X → Y} {decideCase : Y → Z} {law : X → Prop}
    (effective : Governs classify decideCase law) : Expresses classify law := by
  apply expresses_iff.mpr
  intro a b eq
  exact expresses_iff.mp effective a b (congrArg decideCase eq)

-- 将 §§50–51、79、85 的具体案件带入 §219 的法院和 §287 的归摄。
theorem constitutional_case {h k : Holding A} {d : Pact A}
    (tr : Transfer h d k) (held : h.hands = some d.seller) (two : d.seller ≠ d.buyer)
    (decideCase : Option A → Z) :
    (Claim k d.seller ∧ Claim k d.buyer) ∧
    (¬ ∀ a : A, Governs Holding.hands decideCase (fun j => j.title = some a)) ∧
    Adjudicates (Holding.title : Holding A → Option A) := by
  obtain ⟨s,b,_⟩ := competing_grounds tr held two
  refine ⟨⟨s,b⟩, fun all => possession_insufficient tr held two
    (fun a => powers_coordinate (all a)), ?_⟩
  exact public_adjudication.mpr fun a => ⟨fun y => y = some a, fun _ => Iff.rfl⟩


-- 贯通意志、取得、合意、占有与法院。买方尚未收物时，
-- 旧占有仍能构成主张，法院若只看旧占有则不可能在两次审理中都判对。
theorem acquired_then_contracted {start : Holding A} (vacant : start.title = none)
    (w : Will A X) (thing : X) {visible : Prop} (publicAct : visible)
    (d : Pact A) (owner : w.self = d.seller) (consent : Agreed d)
    (external : d.alienable) (different : d.seller ≠ d.buyer) :
    ∃ h k, Acquisition start (determine (abstractFrom w) thing) thing visible h ∧
      Transfer h d k ∧ Claim k d.seller ∧ Claim k d.buyer ∧
      (¬ Adjudicates (Holding.hands : Holding A → Option A)) ∧
      Adjudicates (Holding.title : Holding A → Option A) := by
  obtain ⟨get,title,_⟩ := initial_acquisition start w thing vacant publicAct
  have sell := title.trans (congrArg some owner)
  have valid : Valid (possess (determine (abstractFrom w) thing)) d :=
    ⟨sell,consent,external⟩
  have tr := Transfer.contract valid
  have caseLaw := constitutional_case tr sell different id
  exact ⟨_, _, get, tr, caseLaw.1.1, caseLaw.1.2,
    fun known => possession_insufficient tr sell different (public_adjudication.mp known),
    caseLaw.2.2⟩

/-- §333. The general prescription can remain in force while
    the relation conforming to the treaties gives way. -/
theorem treaty (ought conforms : X → Prop) (before after : X)
    (rule : ∀ x, ought x) (observed : conforms before)
    (lapse : ¬ conforms after) :
    (ought before ∧ conforms before) ∧ (ought after ∧ ¬ conforms after) :=
  ⟨⟨rule before, observed⟩,rule after,lapse⟩

/-- §347. The right in question is the one Hegel claims on
    behalf of a people as bearer of the present stage. -/
theorem stage_bearer (carries entitled : A → Prop)
    (standing : ∀ a, carries a → entitled a)
    (exclusion : ∀ a, carries a → ∀ b, b ≠ a → ¬ entitled b) :
    ∀ a b, carries a → carries b → b = a := by
  intro a b h k
  apply Classical.byContradiction
  intro other
  exact exclusion a h b other (standing b k)

/-- §§342–343. Spirit makes its earlier grasp of itself an object. -/
theorem grasping_anew (completed : X → Prop) (grasps higher : X → X → Prop)
    (again : ∀ x, completed x → ∃ y, grasps y x)
    (advance : ∀ y x, grasps y x → higher y x) :
    ∀ x, completed x → ∃ y, grasps y x ∧ higher y x := by
  intro x h
  obtain ⟨y,k⟩ := again x h
  exact ⟨y,k,advance y x k⟩

-- §360。以下分别检验国家和宗教的呈现能否保留同一内容。
-- §360（初印本 354–355，PDF 379–380）。若国家与宗教各自呈现同一内容，
-- 沿各自呈现交替连接的事例，不能改变该内容。给出反向构造以检验这一强假设。
inductive Connected (state : X → Y) (faith : X → Z) : X → X → Prop where
  | civil {a b : X} : state a = state b → Connected state faith a b
  | religious {a b : X} : faith a = faith b → Connected state faith a b
  | chain {a b c : X} : Connected state faith a b → Connected state faith b c →
      Connected state faith a c

theorem common_truth {state : X → Y} {faith : X → Z} {truth : X → Prop} :
    (Expresses state truth ∧ Expresses faith truth) ↔
    ∀ a b, Connected state faith a b → truth a → truth b := by
  constructor
  · rintro ⟨s,f⟩ a b e
    induction e with
    | civil eq => exact expresses_iff.mp s _ _ eq
    | religious eq => exact expresses_iff.mp f _ _ eq
    | chain _ _ ih jh => exact fun h => jh (ih h)
  · intro h
    exact ⟨expresses_iff.mpr fun a b eq => h a b (.civil eq),
           expresses_iff.mpr fun a b eq => h a b (.religious eq)⟩

/-- §§359–360. The temporal realm comes to rational law, the spiritual
    realm moves into worldly existence. Hegel takes this process to
    yield objective reconciliation and the state as actuality of reason. -/
theorem reconciliation (worldly lawful reconciled actual : X → Prop)
    (overcome : ∀ x, worldly x → lawful x → reconciled x)
    (state : ∀ x, reconciled x → actual x) :
    ∀ x, worldly x → lawful x → reconciled x ∧ actual x := by
  intro x h k
  have r := overcome x h k
  have a := state x r
  exact ⟨r,a⟩

end PhilosophyLean.RightDevelopment




namespace PhilosophyLean.Spirit.Immanent

variable {X : Type} {n : X → X → Prop} {a b : X} {s t : X → Prop}

/-! GW 9，16–21、27–31。补设：n x y 是考察 x 的规定时必须一并辨明的对项 y。
s 记录已经纳入考察的环节，绝非一组同时断言为真的命题。把对项辨认出来
不等于认可其单独的有效性。n 的内容须另行论证。这里从 n 构造展示的步骤，
不把任意的状态转移再称作自身分化。 -/
def OpenOne (n : X → X → Prop) (s t : X → Prop) : Prop :=
  ∃ x y, s x ∧ n x y ∧ ¬ s y ∧ ∀ z, t z ↔ s z ∨ z = y

def Begun (a : X) : X → Prop := fun z => z = a

-- 页 21–22。若就原则自己要求考察的内容来看尚有缺项，指出缺项本身
-- 就给出一项确定的扩展。反过来，没有这样的扩展恰好就是闭合。
theorem exhaustion :
    (¬ ∃ u, OpenOne n s u) ↔ ClosedUnder n s := by
  constructor
  · intro done x y sx xy
    exact Classical.byContradiction fun missing =>
      done ⟨fun z => s z ∨ z = y, x,y,sx,xy,missing,fun _ => Iff.rfl⟩
  · rintro closed ⟨_,x,y,sx,xy,missing,_⟩
    exact missing (closed x y sx xy)

-- 页 18–21。旧的规定仍可被考察，已经作出的区分不会因再展开而抹掉。
theorem inherited (run : Develops (OpenOne n) s t) : ∀ x, s x → t x := by
  induction run with
  | start => exact fun _ h => h
  | advance _ one ih =>
    obtain ⟨_,_,_,_,_,extend⟩ := one
    exact fun x hx => (extend x).mpr (.inl (ih x hx))

-- 页 18–21、27。每次增加的内容都可沿已展开的对项关系追溯到原初规定。
theorem justified (run : Develops (OpenOne n) (Begun a) s) :
    ∀ z, s z → Develops n a z := by
  induction run with
  | start =>
    intro z single
    have eq : z = a := single
    exact eq.symm ▸ Develops.start
  | advance _ one ih =>
    obtain ⟨x,y,present,xy,_,extend⟩ := one
    intro z hz
    rcases (extend z).mp hz with old | rfl
    · exact ih z old
    · exact .advance (ih x present) xy

-- 任意有限展开都能继续到某个指定的必要环节，无需规定唯一的展开次序。
theorem attainable (run : Develops (OpenOne n) (Begun a) s)
    (required : ImpliedByPurpose n a b) :
    ∃ t, Develops (OpenOne n) s t ∧ t b := by
  apply required (fun z => ∃ t, Develops (OpenOne n) s t ∧ t z)
  · exact ⟨s,.start,inherited run a rfl⟩
  · rintro x y ⟨u,path,ux⟩ xy
    by_cases uy : u y
    · exact ⟨u,path,uy⟩
    · exact ⟨fun z => u z ∨ z = y,
        .advance path ⟨x,y,ux,xy,uy,fun _ => Iff.rfl⟩, Or.inr rfl⟩

-- 页 19–22、25。凡已走到无缺项处的展示，逐项恰好给出原初原则所要求的内容。
-- 这里没有假定每条路径终止，也没有从一个对项推出系统的全部具体规定。
theorem completed (run : Develops (OpenOne n) (Begun a) s)
    (done : ¬ ∃ u, OpenOne n s u) :
    ∀ z, s z ↔ ImpliedByPurpose n a z := by
  intro z
  exact ⟨fun hz => execution_and_purpose.mp (justified run z hz),
    fun need => need s (inherited run a rfl) (exhaustion.mp done)⟩

-- 页 18–21。非平凡分化的充要条件取自规定的对项关系。即便不能倒回
-- 只有开端的状态，所有按此法完成的展示仍会保有该对项和最初的规定。
theorem differentiation :
    (∃ s, OpenOne n (Begun a) s ∧ ¬ Develops (OpenOne n) s (Begun a)) ↔
      ∃ b, n a b ∧ b ≠ a := by
  constructor
  · rintro ⟨_,⟨x,y,hx,hxy,hy,_⟩,_⟩
    have eq : x = a := hx
    exact ⟨y,eq ▸ hxy,hy⟩
  · rintro ⟨b,ab,diff⟩
    exact ⟨fun z => Begun a z ∨ z = b,
      ⟨a,b,rfl,ab,diff,fun _ => Iff.rfl⟩,
      fun back => diff (inherited back b (.inr rfl))⟩

-- 页 16–18、20–21。若外加一项 c，而 c 在任何涉及开端的内在展开中
-- 都无根据，保有开端的展示仍可闭合，却不可能由上面的过程产生。
theorem external_addition {c : X} (outside : ¬ ImpliedByPurpose n a c) :
    ∃ s, s a ∧ s c ∧ (¬ ∃ u, OpenOne n s u) ∧
      ¬ Develops (OpenOne n) (Begun a) s := by
  refine ⟨fun _ => True, trivial, trivial, exhaustion.mpr (fun _ _ _ _ => trivial), ?_⟩
  exact fun run => outside (execution_and_purpose.mp (justified run c trivial))

-- 页 10、25。把“不可省去”严格解成即使选择别的路线也绕不开。
-- b 和终点 c 均可到达仍不够，须检查绕开 b 的全部路线。
def Avoid (n : X → X → Prop) (b : X) : X → X → Prop :=
  fun x y => n x y ∧ y ≠ b

theorem indispensable {c : X} (startDiff : a ≠ b) :
    (¬ Develops (Avoid n b) a c) ↔
    ∃ before : X → Prop, before a ∧ ¬ before c ∧
      ∀ x y, before x → n x y → ¬ before y → y = b := by
  constructor
  · intro blocked
    refine ⟨Develops (Avoid n b) a, .start, blocked, ?_⟩
    intro x y hx xy no
    exact Classical.byContradiction fun diff => no (.advance hx ⟨xy,diff⟩)
  · rintro ⟨before,first,last,gate⟩ path
    have invariant : ClosedUnder (Avoid n b) (fun x => before x ∧ x ≠ b) := by
      rintro x y ⟨hx,_⟩ ⟨xy,diff⟩
      exact ⟨Classical.byContradiction fun no => diff (gate x y hx xy no), diff⟩
    exact last ((execution_and_purpose.mp path _ ⟨first,startDiff⟩ invariant).1)

/-! 页 29–31 回读 18、21。这里以意识同时给出的知与对象两项规定来具体化 n，
沿用导论的 Trial。none 是尚未分析的整体，some x 是把某处不相符单独提出来。
挑出所有失配作为必须处理的对项是解释补设。无需从外界另选要指摘的谓词。 -/
def Contrast (t : Trial X) : Option X → Option X → Prop
  | none, some x => ¬ (t.knows x ↔ t.measure x)
  | _, _ => False

theorem discrepancy (trial : Trial X) :
    (∃ u, OpenOne (Contrast trial) (Begun none) u ∧
      ¬ Develops (OpenOne (Contrast trial)) u (Begun none)) ↔ ¬ Fits trial := by
  rw [differentiation]
  constructor
  · rintro ⟨_ | x,miss,_⟩ matchAll
    · exact miss
    · exact miss (matchAll x)
  · intro failure
    apply Classical.byContradiction
    intro no
    apply failure
    intro x
    exact Classical.byContradiction fun miss => no ⟨some x,miss,by simp⟩

-- 页 29–31。即使对照次序不同，已完成的分析也只会留下全部失配处。
-- 保留的是失配发生在哪里，这个判断不要求继续肯定原来错误的内容。
theorem exact_differences {trial : Trial X} {u : Option X → Prop}
    (run : Develops (OpenOne (Contrast trial)) (Begun none) u)
    (done : ¬ ∃ v, OpenOne (Contrast trial) u v) (x : X) :
    u (some x) ↔ ¬ (trial.knows x ↔ trial.measure x) := by
  rw [completed run done]
  constructor
  · intro needed
    apply needed (fun y => y = none ∨ Contrast trial none y) (Or.inl rfl) (by
      intro y z _ yz
      cases y with
      | none => exact Or.inr yz
      | some w => cases z <;> cases yz) |>.resolve_left (by simp)
  · intro miss
    exact execution_and_purpose.mp (.advance .start miss)

-- 页 30–31、导论 60–61。单就“消除失配”而言，对原来的知与原来的尺度
-- 分别作保留都可造出相符的结果。若原先失配，两种结果在尺度上确实有别。
theorem two_repairs {trial : Trial X} (failure : ¬ Fits trial) :
    ∃ left right : Trial X, Fits left ∧ Fits right ∧
      left.measure = trial.measure ∧ right.knows = trial.knows ∧
      left.measure ≠ right.measure := by
  obtain ⟨left,ok,kept⟩ := stable_measure_repair trial
  refine ⟨left,⟨trial.knows,trial.knows⟩,ok,fun _ => Iff.rfl,kept,rfl,?_⟩
  intro same
  have h : trial.knows = trial.measure := same.symm.trans kept
  exact failure fun x => by rw [h]

-- 页 21–22、25。对一张有限的待考察清单，逐项使用“可继续到达”。
-- 途中引入的中间环节由 justified 检查，不要求每项都与起点直接相关。
theorem finite_list (xs : List X) (run : Develops (OpenOne n) (Begun a) s) :
    ∃ u, Develops (OpenOne n) s u ∧
      ∀ x, x ∈ xs → ImpliedByPurpose n a x → u x := by
  induction xs generalizing s with
  | nil => exact ⟨s,.start,fun _ h => by cases h⟩
  | cons x xs ih =>
    obtain ⟨v,sv,vx⟩ : ∃ v, Develops (OpenOne n) s v ∧ (ImpliedByPurpose n a x → v x) := by
      by_cases need : ImpliedByPurpose n a x
      · obtain ⟨v,sv,vx⟩ := attainable run need
        exact ⟨v,sv,fun _ => vx⟩
      · exact ⟨s,.start,fun h => False.elim (need h)⟩
    obtain ⟨u,vu,rest⟩ := ih (follow_path run sv)
    refine ⟨u,follow_path sv vu,?_⟩
    intro y mem hy
    cases mem with
    | head => exact inherited vu _ (vx hy)
    | tail _ h => exact rest y h hy

-- 只需从开端能展开的内容有有限覆盖，整个对象域可以是无限的。
theorem finite_completion (xs : List X) (cover : ∀ x, Develops n a x → x ∈ xs) :
    ∃ u, Develops (OpenOne n) (Begun a) u ∧ ¬ ∃ t, OpenOne n u t := by
  obtain ⟨u,path,all⟩ := finite_list (a := a) (n := n) xs .start
  refine ⟨u,path,exhaustion.mpr ?_⟩
  intro x y hx xy
  have reachable : Develops n a y := .advance (justified path x hx) xy
  exact all y (cover y reachable) (execution_and_purpose.mp reachable)

end PhilosophyLean.Spirit.Immanent


namespace PhilosophyLean.RightDevelopment.Execution

open PhilosophyLean.Spirit
variable {A X W M : Type}

/-! 初印本 §3 附释，第 8–9 页（PDF 33–34）。修院开垦、传抄等旧日功用
若充当继续维持制度的全部根据，今天须仍有某项功用有待它承担。把每一功用
是否仍需该制度分别记录。这里检验把旧根据当成充足根据的推理，其他理由另计。 -/
def HistoricalGround (served needed : X → Prop) : Prop :=
  ∃ x, served x ∧ needed x

theorem changed_circumstances {served thenNeeded nowNeeded : X → Prop}
    (past : HistoricalGround served thenNeeded)
    (expired : ∀ x, served x → ¬ nowNeeded x) :
    ¬ Expresses (fun _ : X → Prop => served) (HistoricalGround served) := by
  apply lost_distinction (s := fun _ : X → Prop => served) (a := thenNeeded) (b := nowNeeded) rfl past
  rintro ⟨x,h,n⟩
  exact expired x h n

/-! §5 附释，第 16–17 页（PDF 41–42）。设某个积极目的的每一实现
都产生至少一种有规定的组织。若对一切此类组织一概排斥，目的就没有
同时符合这项排斥的实现。政治、宗教史上的例证并未由此前提演绎。 -/
theorem empty_freedom {aim : W → Prop} {organized : W → X → Prop}
    (needsOrder : ∀ w, aim w → ∃ x, organized w x) :
    ¬ ∃ w, aim w ∧ ∀ x, ¬ organized w x := by
  rintro ⟨w,h,reject⟩
  obtain ⟨x,hx⟩ := needsOrder w h
  exact reject x hx

/-! §§7–9，第 19–21 页（PDF 44–46）。已有意志模型说明目的如何由主体
设定。§8 的形式意志面对既有外界，所需手段及其效果不能由设定活动代填。
§9 的同一内容先是表象中的目的，后是已执行的目的。补设内容可分为有限多项
要求。操作 use a g w m v 表示主体 a 为 g 在 w 实际使用手段 m 得到 v，
容许失败。这里只问是否存在一次成功历程，不预言主体将采用它。 -/
def Act (use : A → List X → W → M → W → Prop)
    (a : A) (goal : List X) (w v : W) : Prop :=
  ∃ m, use a goal w m v

def Meets (holds : W → X → Prop) (goal : List X) (w : W) : Prop :=
  ∀ x, x ∈ goal → holds w x

-- 起点已有目标状态时，零步可达不算执行，故第一步单列。
def Executable (use : A → List X → W → M → W → Prop)
    (holds : W → X → Prop) (a : A) (goal : List X) (w : W) : Prop :=
  ∃ m u v, use a goal w m u ∧ Develops (Act use a goal) u v ∧ Meets holds goal v

theorem first_means {step : W → W → Prop} {w v : W}
    (path : Develops step w v) :
    w = v ∨ ∃ u, step w u ∧ Develops step u v := by
  induction path with
  | start => exact .inl rfl
  | advance _ last ih =>
    rcases ih with eq | ⟨u,first,rest⟩
    · subst w
      exact .inr ⟨_,last,.start⟩
    · exact .inr ⟨u,first,.advance rest last⟩

-- 局部手段条件只述一次操作，且只须保留目标内已成立的项目。归纳时，
-- 对子清单操作仍须服务于原先设定的整个目的，不能暗中更换目的。
theorem assemble {step : W → W → Prop} {holds : W → X → Prop} {goal : List X}
    (localMeans : ∀ w x, x ∈ goal → ∃ v, step w v ∧ holds v x ∧
      ∀ y, y ∈ goal → holds w y → holds v y)
    (w : W) (part : List X) (incl : ∀ x, x ∈ part → x ∈ goal) :
    ∃ v, Develops step w v ∧ Meets holds part v := by
  induction part with
  | nil => exact ⟨w,.start,fun _ h => nomatch h⟩
  | cons x xs ih =>
    have sub : ∀ y, y ∈ xs → y ∈ goal := fun y h => incl y (.tail _ h)
    obtain ⟨u,path,done⟩ := ih sub
    obtain ⟨v,act,hit,keep⟩ := localMeans u x (incl x (.head _))
    refine ⟨v,.advance path act,?_⟩
    intro y hy
    cases hy with
    | head => exact hit
    | tail _ h => exact keep y (sub y h) (done y h)

theorem subjective_to_objective
    {canSet : A → List X → Prop} {use : A → List X → W → M → W → Prop}
    {holds : W → X → Prop} {a : A} {goal : List X} {w : W}
    (chosen : Develops (Volition canSet) ⟨a,none⟩ ⟨a,some goal⟩)
    (openTask : ¬ Meets holds goal w)
    (tools : ∀ g, canSet a g → ∀ u x, x ∈ g → ∃ v, Act use a g u v ∧ holds v x ∧
      ∀ y, y ∈ g → holds u y → holds v y) :
    Executable use holds a goal w := by
  have own : canSet a goal := (free_determinations.mp chosen).2 goal rfl
  obtain ⟨v,path,done⟩ := assemble (tools goal own) w goal (fun _ h => h)
  rcases first_means path with eq | ⟨u,⟨m,act⟩,rest⟩
  · exact False.elim (openTask (eq.symm ▸ done))
  · exact ⟨m,u,v,act,rest,done⟩

-- 反例（补设）。两个灯位的要求可分别做到。
-- 世界允许两灯齐亮，但装置每次只能点亮一灯，同时熄灭另一灯。
def switchLamp (_ : Unit) (_ : List Bool) (_ : Bool × Bool)
    (m : Bool) (v : Bool × Bool) : Prop := v = (m, !m)

def lit (w : Bool × Bool) (x : Bool) : Prop :=
  (if x then w.1 else w.2) = true

theorem separate_means_fail :
    let g := [true,false]
    let w := (false,false)
    Develops (Volition (fun (_ : Unit) (_ : List Bool) => True)) ⟨(),none⟩ ⟨(),some g⟩ ∧
    Meets lit g (true,true) ∧
    (∀ u x, ∃ v, Act switchLamp () g u v ∧ lit v x) ∧
    ¬ Executable switchLamp lit () g w := by
  intro g w
  refine ⟨.advance .start (.posit () g trivial),?_,?_,?_⟩
  · intro x _
    cases x <;> rfl
  · intro u x
    refine ⟨(x,!x),⟨x,rfl⟩,?_⟩
    cases x <;> rfl
  · rintro ⟨m,u,v,first,rest,done⟩
    have inv : ClosedUnder (Act switchLamp () g) (fun z => z.1 ≠ z.2) := by
      rintro s t _ ⟨k,h⟩
      change t = (k,!k) at h
      subst t
      cases k <;> decide
    have start : u.1 ≠ u.2 := by
      change u = (m,!m) at first
      subst u
      cases m <;> decide
    have different := execution_and_purpose.mp rest _ start inv
    have l : v.1 = true := done true (.head _)
    have r : v.2 = true := done false (.tail _ (.head _))
    exact different (l.trans r.symm)

end PhilosophyLean.RightDevelopment.Execution


namespace PhilosophyLean.Spirit.Exposition

open PhilosophyLean.Spirit.Immanent

/-! GW 9，31–33。黑格尔没有列出具体作图。以下取两种面积分解作检验，
只在自然数长度上核算代数部分。两条射影关系和拼方的面积关系分别须由
构造给出。若两条路线都能完成，事后成功没有选定其中之一。 -/
def Projection (a b c : Nat) : Prop :=
  ∃ p q, p + q = c ∧ a*a = p*c ∧ b*b = q*c

def Assembly (a b c : Nat) : Prop :=
  (a+b)*(a+b) = c*c + (a*b + b*a)

theorem two_constructions {a b c : Nat} :
    (Projection a b c → a*a + b*b = c*c) ∧
    (Assembly a b c → a*a + b*b = c*c) := by
  constructor
  · rintro ⟨p,q,split,one,two⟩
    rw [one,two,← Nat.add_mul,split]
  · intro area
    unfold Assembly at area
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add] at area
    apply Nat.add_right_cancel (m := a*b + b*a)
    exact Eq.trans (by simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]) area

-- 页 32–33。以同一个三边数据作证。路线由构造的种类区分，绝非
-- 对所有几何证明的分类。避免把“可画别的线”直接当作“另有成功证明”。
inductive Phase where
  | problem | foot | square | result
  deriving DecidableEq

open Phase

def Pass (a b c : Nat) : Phase → Phase → Prop
  | problem, foot => Projection a b c
  | problem, square => Assembly a b c
  | foot, result => a*a + b*b = c*c
  | square, result => a*a + b*b = c*c
  | _, _ => False

theorem dispensable_choice :
    Develops (Avoid (Pass 15 20 25) foot) problem result ∧
    Develops (Avoid (Pass 15 20 25) square) problem result := by
  have p : Projection 15 20 25 := ⟨9,16,rfl,rfl,rfl⟩
  have s : Assembly 15 20 25 := rfl
  constructor
  · exact .advance (.advance (b := problem) (c := square) .start ⟨s,by decide⟩)
      ⟨two_constructions.2 s,by decide⟩
  · exact .advance (.advance (b := problem) (c := foot) .start ⟨p,by decide⟩)
      ⟨two_constructions.1 p,by decide⟩

/-! GW 9，18、21、29–31、34–35、38–42、57、59–61、64–71。
以指示的运动检验“把自身的展开收回为简单规定”。I 是一次指示中可辨的
位置或时位，r 记录在这一指示中可以接着展示什么，v 记录每一处所示的规定。
把这些规定读作一个对象的各环节，是对第 68、71 页的局部重建。
不能把前后都曾呈现误作同一瞬间同时成立。 -/
variable {I X : Type} {r : I → I → Prop} {v : I → X} {i j : I}

def Shown (r : I → I → Prop) (v : I → X) (i : I) (x : X) : Prop :=
  ∃ j, Develops r i j ∧ v j = x

-- 页 64–65，最初拿某一个所示规定穷尽“现在”或“这里”。
def Immediate (r : I → I → Prop) (v : I → X) (i : I) : Trial X :=
  ⟨Shown r v i, Begun (v i)⟩

theorem test_immediate :
    Fits (Immediate r v i) ↔ ∀ j, Develops r i j → v j = v i := by
  constructor
  · exact fun h j path => (h (v j)).mp ⟨j,path,rfl⟩
  · intro all x
    constructor
    · rintro ⟨j,path,rfl⟩
      exact all j path
    · intro eq
      exact ⟨i,.start,Eq.symm eq⟩

-- 页 60、64–68。改知后只要求保住这个异项作为经历过的环节。
-- 没有预定新尺度，也不需要假定同一尺度能唯一决定全部旧知。
theorem revision_required (path : Develops r i j) (other : v j ≠ v i) :
    (¬ Fits (Immediate r v i)) ∧
    ∀ u : Trial X, Fits u → u.knows (v j) → u.measure ≠ (Immediate r v i).measure := by
  refine ⟨fun good => other (test_immediate.mp good j path), ?_⟩
  intro u ok remember eq
  have h := (ok (v j)).mp remember
  rw [eq] at h
  exact other h

-- 页 38–39、68、71。让每个包含开端且容纳指示进程的范围各自列出
-- 所示的内容。取这些清单全都具有的规定，避免从外部加上任意谓词。
def Collected (r : I → I → Prop) (v : I → X) (i : I) (x : X) : Prop :=
  ∀ s : I → Prop, s i → ClosedUnder r s → ∃ j, s j ∧ v j = x

theorem movement_and_object :
    Fits (⟨Shown r v i, Collected r v i⟩ : Trial X) := by
  intro x
  constructor
  · rintro ⟨j,path,eq⟩ s first closed
    exact ⟨j,execution_and_purpose.mp path s first closed,eq⟩
  · intro all
    exact all (Develops r i) .start (fun _ _ h step => .advance h step)

-- 页 21、29–31、42、57、60–61。完成旧知与旧尺度的逐项比较后，
-- 把首项和逐一发现的异项合起来，恰得按指示进程独立刻画的对象。
theorem determinate_result {s : Option X → Prop}
    (run : Develops (OpenOne (Contrast (Immediate r v i))) (Begun none) s)
    (done : ¬ ∃ t, OpenOne (Contrast (Immediate r v i)) s t) (x : X) :
    Collected r v i x ↔ x = v i ∨ s (some x) := by
  rw [exact_differences run done x]
  have h : Shown r v i x ↔ Collected r v i x := movement_and_object x
  rw [← h]
  change Shown r v i x ↔ x = v i ∨ ¬ (Shown r v i x ↔ x = v i)
  have initial : x = v i → Shown r v i x := fun eq => ⟨i,.start,eq.symm⟩
  constructor
  · intro seen
    by_cases eq : x = v i
    · exact .inl eq
    · exact .inr (fun agree => eq (agree.mp seen))
  · rintro (eq | miss)
    · exact initial eq
    · exact Classical.byContradiction fun no => miss ⟨fun hx => False.elim (no hx),initial⟩

-- 页 65、68。两处起点之间能够彼此折返时，汇合的范围
-- 与从何处进入无关。这是充分条件，单向时间没有被设定为可以倒流。
theorem same_collection (outward : Develops r i j) (back : Develops r j i) (x : X) :
    Collected r v i x ↔ Collected r v j x := by
  have left : Shown r v i x ↔ Collected r v i x := movement_and_object x
  have right : Shown r v j x ↔ Collected r v j x := movement_and_object x
  rw [← left,← right]
  exact ⟨fun ⟨k,path,h⟩ => ⟨k,follow_path back path,h⟩,
    fun ⟨k,path,h⟩ => ⟨k,follow_path outward path,h⟩⟩

-- 页 65、68。改变观察起点，旧的各项是否还可显现，取决于规定
-- 能否再现，而非时位本身能否倒回。此处容许同一规定出现于不同时位。
theorem remains_through_change (step : Develops r i j) :
    (∀ x, Collected r v i x ↔ Collected r v j x) ↔
    ∀ k, Develops r i k → ∃ l, Develops r j l ∧ v l = v k := by
  constructor
  · intro same k path
    have before : Shown r v i (v k) ↔ Collected r v i (v k) := movement_and_object _
    have after : Shown r v j (v k) ↔ Collected r v j (v k) := movement_and_object _
    exact after.mpr ((same _).mp (before.mp ⟨k,path,rfl⟩))
  · intro repeats x
    have before : Shown r v i x ↔ Collected r v i x := movement_and_object x
    have after : Shown r v j x ↔ Collected r v j x := movement_and_object x
    rw [← before, ← after]
    constructor
    · rintro ⟨k,path,rfl⟩
      exact repeats k path
    · rintro ⟨l,path,eq⟩
      exact ⟨l,follow_path step path,eq⟩

-- 页 64–65、68。昼夜轮替的简化例，第一坐标逐次增加，第二坐标翻转。
def Turn (s t : Nat × Bool) := t = (s.1 + 1, !s.2)

theorem successive_now (s : Nat × Bool) :
    let t := (s.1 + 1, !s.2)
    ¬ Fits (Immediate Turn Prod.snd s) ∧ ¬ Develops Turn t s ∧
      ∀ x, Collected Turn Prod.snd s x ↔ Collected Turn Prod.snd t x := by
  intro t
  have path : Develops Turn s t := .advance .start rfl
  refine ⟨(revision_required (v := Prod.snd) path (by
    change (!s.2) ≠ s.2
    cases s.2 <;> decide)).1, ?_, (remains_through_change path).mpr ?_⟩
  · intro back
    have later : ClosedUnder Turn (fun k => s.1 < k.1) := by
      intro k l h eq
      unfold Turn at eq
      subst l
      exact Nat.lt.step h
    exact Nat.lt_irrefl _ (execution_and_purpose.mp back _ (Nat.lt_succ_self _) later)
  · intro k _
    by_cases eq : t.2 = k.2
    · exact ⟨t,.start,eq⟩
    · refine ⟨(t.1+1,!t.2),.advance .start rfl,?_⟩
      change (!t.2) = k.2
      exact (show ∀ a b : Bool, a ≠ b → (!a) = b by decide) _ _ eq

end PhilosophyLean.Spirit.Exposition

namespace PhilosophyLean.Spirit.Perception

open PhilosophyLean.Spirit.Exposition
variable {I P D S : Type}

/-! GW 9，67–68、70–73。点出纸张的不同“这里”，与盐的诸规定处处
同在，是两项不同的要求。I 为指示的起点，D 为所指部位，P 为感性规定。
补设每个部位上可考察的谓词 h。把指示过程已经汇集的部位保留下来。 -/
def Somewhere (region : D → Prop) (h : D → P → Prop) (p : P) : Prop :=
  ∃ d, region d ∧ h d p

def Throughout (region : D → Prop) (h : D → P → Prop) (p : P) : Prop :=
  ∀ d, region d → h d p

-- 原来的指示过程究竟保留哪些内容，可独立用对象的范围读出。
theorem retained_content (r : I → I → Prop) (v : I → D) (i : I)
    (h : D → P → Prop) (p : P) :
    Somewhere (Collected r v i) h p ↔ ∃ j, Develops r i j ∧ h (v j) p := by
  have agree : Fits ⟨Shown r v i,Collected r v i⟩ := movement_and_object
  constructor
  · rintro ⟨d,here,hp⟩
    obtain ⟨j,path,rfl⟩ := (agree d).mpr here
    exact ⟨j,path,hp⟩
  · rintro ⟨j,path,hp⟩
    exact ⟨v j,(agree _).mp ⟨j,path,rfl⟩,hp⟩

-- 即使可以从每一处折返、从哪一处看都汇集到同样的规定，
-- 也可以只有两处各自的规定，找不到一处具有两项。
theorem separated_parts :
    let r : Bool → Bool → Prop := fun _ _ => True
    let h : Bool → Bool → Prop := fun d p => d = p
    (∀ i j p, Collected r id i p ↔ Collected r id j p) ∧
    (∀ i p, Somewhere (Collected r id i) h p) ∧
    ¬ ∃ d, h d true ∧ h d false := by
  intro r h
  have visit : ∀ i j, Develops r i j := fun _ _ => .advance .start trivial
  refine ⟨fun i j p => same_collection (visit i j) (visit j i) p,
    fun i p => (retained_content r id i h p).mpr ⟨p,visit i p,rfl⟩,?_⟩
  rintro ⟨_,a,b⟩
  exact Bool.noConfusion (Eq.trans (Eq.symm a) b)

-- 72 页。补入可以往返与每一次移动保存规定。后者比“不互相改变”强，
-- 只是使处处同在成立的一组充分条件。反方向不要求折返。
theorem distributed {r : I → I → Prop} {v : I → D} {i : I}
    {h : D → P → Prop} {p : P}
    (back : ∀ j, Develops r i j → Develops r j i)
    (stable : ClosedUnder r (fun j => h (v j) p)) :
    Somewhere (Collected r v i) h p ↔ Throughout (Collected r v i) h p := by
  have agree : Fits ⟨Shown r v i,Collected r v i⟩ := movement_and_object
  constructor
  · intro seen d hd
    obtain ⟨j,ij,hj⟩ := (retained_content r v i h p).mp seen
    obtain ⟨k,ik,rfl⟩ := (agree d).mpr hd
    exact execution_and_purpose.mp (follow_path (back j ij) ik) _ hj stable
  · intro all
    have first : Collected r v i (v i) := (agree _).mp ⟨i,.start,rfl⟩
    exact ⟨v i,first,all _ first⟩

-- 72–73、76 页。只需白遍及整个区域，即使辛仅在一处见到，
-- 也已足以反驳“不同就排斥”。白与黑的排斥则从部位推至整个区域。
-- 76 页才明举白黑。此处没有从两个词语不同便推出排斥。
theorem salt {region : D → Prop} {h : D → P → Prop} {white sharp black : P}
    (w : Throughout region h white) (s : Somewhere region h sharp)
    (diff : white ≠ sharp) (opp : Excludes h white black) :
    ¬ Somewhere region h black ∧ ¬ Excludes h white sharp ∧
    ¬ (∀ d p q, h d p → h d q → p = q) := by
  obtain ⟨d,hd,hs⟩ := s
  have pair := one_and_also (w d hd) hs diff opp
  exact ⟨fun ⟨e,he,b⟩ => opp e (w e he) b,pair.2⟩

/-! 74–77 页。两次把不同方面判归自己。用 report d s 表示在物 d 和
感官 s 的关系中作出的某一判断。以下检验“只看感官”与“只看物”两种
还原。所有物与感官可交叉考察是补设。 -/
def Report (report : D → S → Prop) (x : D × S) : Prop := report x.1 x.2

theorem two_attributions (report : D → S → Prop) :
    (Expresses Prod.fst (Report report) ∧ Expresses Prod.snd (Report report)) ↔
    ∀ d e s t, report d s → report e t := by
  constructor
  · rintro ⟨obj,sense⟩ d e s t h
    have middle := expresses_iff.mp obj (d,s) (d,t) rfl h
    exact expresses_iff.mp sense (d,t) (e,t) rfl middle
  · intro h
    exact ⟨expresses_iff.mpr (fun x y _ => h x.1 y.1 x.2 y.2),
      expresses_iff.mpr (fun x y _ => h x.1 y.1 x.2 y.2)⟩

-- 同一感官分辨两物，同一物又因感官不同而只在一项下显出这项规定。
-- 把这两组记录归给同一个有序对却没有困难，故尚未推出物自身矛盾。
theorem crossed_tests {report : D → S → Prop} {d e : D} {s t : S}
    (yes : report d s) (other : ¬ report e s) (elsewhere : ¬ report d t) :
    ¬ Expresses Prod.snd (Report report) ∧ ¬ Expresses Prod.fst (Report report) ∧
      Expresses id (Report report) := by
  refine ⟨?_,?_,⟨Report report,fun _ => Iff.rfl⟩⟩
  · exact fun h => other (expresses_iff.mp h (d,s) (e,s) rfl yes)
  · exact fun h => elsewhere (expresses_iff.mp h (d,s) (d,t) rfl yes)

/-! 77–79 页。若一物与别物的区别确由它的特征承担，
限制比较范围后，同一特征还在，唯独“有别于另一物”的凭据可以消失。
把自立解释成完全不需要关系，才同这种区分冲突。 -/
def Opposed (scope : D → Prop) (h : D → P → Prop) (d : D) (p : P) : Prop :=
  h d p ∧ ∃ e, scope e ∧ ¬ h e p

theorem character_and_relation {h : D → P → Prop} {d e : D} {p : P}
    (has : h d p) (lacks : ¬ h e p) :
    Opposed (fun _ => True) h d p ∧ ¬ Opposed (fun x => x = d) h d p ∧
    ¬ Expresses (fun _ : D → Prop => h d) (fun scope => Opposed scope h d p) := by
  have both : Opposed (fun _ => True) h d p := ⟨has,e,trivial,lacks⟩
  have alone : ¬ Opposed (fun x => x = d) h d p := by
    rintro ⟨_,x,rfl,no⟩
    exact no has
  refine ⟨both,alone,?_⟩
  exact fun read => alone (expresses_iff.mp read (fun _ => True) (fun x => x = d) rfl both)

-- 78–81 页。“必要但非本质”的一种可满足读法。第一坐标足以识别类别，
-- 第二项在此类中必然成立，却也见于别类，不能独自识别它。
-- 若非本质只指不足以判别，必要性并不造成矛盾。
theorem necessary_without_characterising :
    ∃ kind detail : Bool × Bool → Prop,
      (∃ x, kind x) ∧ (∀ x, kind x → detail x) ∧
      Expresses Prod.fst kind ∧ ¬ Expresses detail kind := by
  let kind := fun x : Bool × Bool => x.1 = true
  let detail := fun x : Bool × Bool => x.1 = true ∨ x.2 = true
  refine ⟨kind,detail,⟨(true,false),rfl⟩,fun _ h => Or.inl h,
    ⟨fun b => b = true,fun _ => Iff.rfl⟩,?_⟩
  intro read
  have eq : detail (true,false) = detail (false,true) :=
    propext ⟨fun _ => Or.inr rfl,fun _ => Or.inl rfl⟩
  exact Bool.noConfusion (expresses_iff.mp read (true,false) (false,true) eq rfl)

-- 80–82 页。末项相同，一段经历里判断曾经更改，另一段没有。
-- 只知当前对象在逻辑上不足以掌握它的生成，更不能由此推出主体自知。
theorem return_to_object {r : I → I → Prop} {v : I → D} {i j : I}
    (path : Develops r i j) (other : v j ≠ v i) :
    ¬ Fits (Immediate r v i) ∧
    ¬ Expresses History.result (Retains (fun x => x = v j)) := by
  exact ⟨(revision_required path other).1,
    result_without_becoming (a := v j) (b := v i) rfl (Ne.symm other)⟩

end PhilosophyLean.Spirit.Perception

namespace PhilosophyLean.Spirit.Force

open PhilosophyLean.Spirit.Exposition
open PhilosophyLean.Spirit.Perception
variable {I A X : Type}

/-! GW 9，82–85。回读 71–73 页。以 true 记展开为诸质的媒介，
false 记退回自身的一。模型只问同一运动能否包含两个环节。
箭头表示可转到另一规定，不表示一段物理时间。补设两项穷尽所考察的形态，
且每一位置都有转入反面的一步。后者是对“必须外现”的弱化。 -/
def Moves (r : I → I → Prop) (phase : I → Bool) : Prop :=
  ∀ i, ∃ j, r i j ∧ phase j ≠ phase i

theorem both_moments {r : I → I → Prop} {phase : I → Bool} (moves : Moves r phase)
    (i : I) :
    ¬ Fits (Immediate r phase i) ∧ ∀ b, Collected r phase i b := by
  obtain ⟨j,step,diff⟩ := moves i
  have path : Develops r i j := .advance .start step
  have read : Fits ⟨Shown r phase i,Collected r phase i⟩ := movement_and_object
  refine ⟨(revision_required path diff).1,?_⟩
  intro b
  apply (read b).mp
  by_cases eq : phase i = b
  · exact ⟨i,.start,eq⟩
  · exact ⟨j,path,(show ∀ x y z : Bool, y ≠ x → x ≠ z → y = z by decide) _ _ _ diff eq⟩

-- 83–84 页。“不能有任何特殊内容逃出这一回归”的条件性读法。
-- 若某项规定在运动中保持，且仅由这两面之一确定，那么便不可能只属
-- 一个起点。是否所有特殊内容都这样由两面穷尽，正是不能代填的一步。
theorem no_private_invariant {r : I → I → Prop} {phase : I → Bool}
    {P : I → Prop} (moves : Moves r phase) (keep : ClosedUnder r P)
    (complete : Expresses phase P) : ∀ i j, P i → P j := by
  intro i j hi
  have read : Fits ⟨Shown r phase i,Collected r phase i⟩ := movement_and_object
  obtain ⟨k,path,eq⟩ := (read (phase j)).mpr ((both_moments moves i).2 _)
  exact expresses_iff.mp complete k j eq (execution_and_purpose.mp path P hi keep)

-- 83–85、87 页。即便每个位置都能转到另一面，仍可附有一个不变的
-- 标志。若这个标志也算内容，汇集两面不足以消除一切独立的区别。
def Tagged (u v : Bool × Bool) : Prop := v = (u.1,!u.2)

theorem residue :
    Moves Tagged Prod.snd ∧
    (∀ i b, Collected Tagged Prod.snd i b) ∧
    ¬ Expresses (Collected Tagged Prod.snd) (fun i => i.1 = true) ∧
    ¬ Develops Tagged (true,false) (false,false) := by
  have moves : Moves Tagged Prod.snd := by
    intro i
    exact ⟨(i.1,!i.2),rfl,(show ∀ b : Bool, (!b) ≠ b by decide) i.2⟩
  have all := fun i => (both_moments moves i).2
  refine ⟨moves,all,?_,?_⟩
  · have eq : Collected Tagged Prod.snd (true,false) = Collected Tagged Prod.snd (false,false) :=
      funext fun b => propext ⟨fun _ => all _ b,fun _ => all _ b⟩
    exact lost_distinction (p := fun i => i.1 = true) eq rfl (by decide)
  · intro path
    have keep : ClosedUnder Tagged (fun i => i.1 = true) := by
      rintro i j h e
      rw [show j = (i.1,!i.2) from e]
      exact h
    exact Bool.noConfusion (execution_and_purpose.mp path (fun i => i.1 = true) rfl keep)

-- 85–86 页。若相对的一方在每项呈现中都占据相反位置，
-- 它也会展开和退回。这里要求对方在两次规定之间仍能指认为同一方。
theorem counterpart {r : I → I → Prop} {p q : I → Bool}
    (moves : Moves r p) (opposed : ∀ i, q i ≠ p i) :
    Moves r q ∧ ∀ i b, Collected r q i b := by
  have other : Moves r q := by
    intro i
    obtain ⟨j,step,change⟩ := moves i
    refine ⟨j,step,?_⟩
    exact (show ∀ a b c d : Bool, b ≠ a → d ≠ c → c ≠ a → d ≠ b by decide)
      _ _ _ _ (opposed i) (opposed j) change
  exact ⟨other,fun i => (both_moments other i).2⟩

-- 85 页。每一面都有某个外来对应项，不保证同一对应项兼有两面。
-- 给展开与退回分别指定一个不变的对方，便还没有第二个可交替的力。
theorem two_separate_sources :
    (∀ i : Bool, ∃ k : Bool, k ≠ i) ∧
    ¬ ∃ k : Bool, ∀ i : Bool, k ≠ i := by decide

-- 86 页。激发者本身也须被对方激发。把“须”限为双方在同一关系中
-- 互相规定，求出原关系中可保留的最大部分。严格在先的单向因果读法
-- 会使这个部分为空。此处借用相互关系引理，不把力解释为人的承认。
theorem reciprocal_support (r : A → A → Prop) :
    (∀ d : A → A → Prop, (∀ a b, d a b → r a b) →
      (∀ a b, d a b → d b a) → ∀ a b, d a b → Mutual r a b) ∧
    (∀ a b, Mutual r a b → Mutual r b a) ∧
    ((∀ a b, r a b → ¬ r b a) → ∀ a b, ¬ Mutual r a b) := by
  refine ⟨fun _ inc sym => mutual_maximal inc sym,
    fun a b => (mutual_exchange r a b).mp,?_⟩
  exact fun strict a b m => strict a b m.1 m.2

/-! 86–87、90–91 页。固定一端。第一坐标 true 表示内容上是媒介，
第二坐标 true 表示形式上是激发者。第86页从主动的媒介示例入手，
第87、91页则把主动与否定统一相配。交换两端与改换配法须区分。
两项同时翻转时，留下的正是两种规定是否配在同一端。 -/
def Reverse (q : Bool × Bool) : Bool × Bool := (!q.1,!q.2)
def Aligned (q : Bool × Bool) : Bool := q.1 == q.2

theorem exact_invariant (P : Bool × Bool → Prop) :
    (∀ q, P q → P (Reverse q)) ↔ Expresses Aligned P := by
  constructor
  · intro inv
    apply expresses_iff.mpr
    intro x y eq hx
    have cases2 : ∀ s t : Bool × Bool, Aligned s = Aligned t → t = s ∨ t = Reverse s := by
      rintro ⟨a,b⟩ ⟨c,d⟩
      cases a <;> cases b <;> cases c <;> cases d <;> decide
    rcases cases2 x y eq with rfl | rfl
    · exact hx
    · exact inv x hx
  · intro seen x
    apply expresses_iff.mp seen x (Reverse x)
    rcases x with ⟨a,b⟩
    cases a <;> cases b <;> decide

-- 同时换位任意多次也不会把主动媒介配成主动的一。
-- 若关系上再许可仅调换主动与被动，两种配法即互通。
def ChangeForm (q : Bool × Bool) : Bool × Bool := (q.1,!q.2)

theorem two_pairings :
    ¬ Develops (fun x y => y = Reverse x) (true,true) (false,true) ∧
    ∀ P : Bool × Bool → Prop, (∀ q, P q → P (Reverse q)) →
      (∀ q, P q → P (ChangeForm q)) → ∀ x y, P x → P y := by
  constructor
  · intro path
    have keep : ClosedUnder (fun x y => y = Reverse x) (fun x => Aligned x = true) := by
      rintro ⟨a,b⟩ _ h rfl
      cases a <;> cases b <;> exact h
    exact Bool.noConfusion (execution_and_purpose.mp path (fun x => Aligned x = true) rfl keep)
  · intro P both form x y hx
    have same := expresses_iff.mp ((exact_invariant P).mp both)
    by_cases eq : Aligned x = Aligned y
    · exact same x y eq hx
    · apply same (ChangeForm x) y _ (form x hx)
      rcases x with ⟨a,b⟩
      rcases y with ⟨c,d⟩
      revert eq
      cases a <;> cases b <;> cases c <;> cases d <;> decide

-- 88–90 页。辨不出规定可能在呈现端，也可能在读出端。
-- 两种分解给出相同的最终报告，一种在中项中已无区别，另一种仍保有区别。
theorem empty_and_unseen {P : X → Prop} {a b : X} (yes : P a) (no : ¬ P b) :
    ∃ empty full sight blind : X → X,
      (∀ x, sight (empty x) = blind (full x)) ∧
      ¬ Expresses empty P ∧ Expresses full P ∧ Expresses sight P ∧ ¬ Expresses blind P := by
  have blank : ¬ Expresses (fun _ : X => a) P :=
    lost_distinction (s := fun _ => a) (a := a) (b := b) rfl yes no
  have seen : Expresses id P := ⟨P,fun _ => Iff.rfl⟩
  exact ⟨fun _ => a,id,id,fun _ => a,fun _ => rfl,blank,seen,seen,blank⟩

-- 90–91 页。即使两端各自的规定都不足以读出关系，关系仍可在换位中保持。
-- 这个稳定差异不能恢复具体出现在哪一端，符合本段所说规律未穷尽现象的限制。
theorem law_and_instance :
    let same := fun q => Aligned q = true
    (∀ q, same q ↔ same (Reverse q)) ∧
    ¬ Expresses Prod.fst same ∧ ¬ Expresses Prod.snd same ∧
    ¬ Expresses Aligned (fun q => q.1 = true) := by
  intro same
  have h := crossed_tests (report := fun d s => (d == s) = true)
    (d := true) (e := false) (s := true) (t := false) rfl (by decide) (by decide)
  refine ⟨?_,h.2.1,h.1,?_⟩
  · rintro ⟨a,b⟩
    cases a <;> cases b <;> decide
  · exact lost_distinction (s := Aligned) (p := fun q => q.1 = true)
      (a := (true,true)) (b := (false,false)) rfl rfl (by decide)

end PhilosophyLean.Spirit.Force

namespace PhilosophyLean.RightDevelopment.Choice

open PhilosophyLean.Spirit
open PhilosophyLean.RightDevelopment.Execution
variable {A X : Type}

/-! 初印本 21–26 页（PDF 46–51），§§10–16。
§12 的对象和满足方式可作为同一 X 的不同坐标。第 n 次可选的内容用
offer n 表示。为了给任性以尽可能大的余地，甚至容许在任何一步
选取任何一次给出的内容。这里的 Volition 只表示撤回和选定的形式能力。
它不担保被选的内容来自自由本身。 -/
def Pool (offer : Nat → A → X → Prop) (a : A) (x : X) : Prop :=
  ∃ n, offer n a x

-- 允许任意多次撤回、更换和跨次取用，仍不能获得从未给出的规定。
-- 反过来，末项若是一项决断，单次给出的某个范围就足够。
theorem one_offer_suffices (offer : Nat → A → X → Prop) (a : A) (x : X) :
    Develops (Volition (Pool offer)) ⟨a,none⟩ ⟨a,some x⟩ ↔
    ∃ n, Develops (Volition (offer n)) ⟨a,none⟩ ⟨a,some x⟩ := by
  constructor
  · intro path
    obtain ⟨n,h⟩ := (free_determinations.mp path).2 x rfl
    exact ⟨n,.advance .start (.posit a x h)⟩
  · rintro ⟨n,path⟩
    exact .advance .start (.posit a x ⟨n,(free_determinations.mp path).2 x rfl⟩)

-- “未决”用外层 none。“以自身为对象”暂以另一个类型中的 selfAim
-- 标出，避免把它等同于没有内容。这个区分还没有给出自由的概念。
inductive End where
  | offered : Nat → End
  | selfAim : End

def More (n : Nat) (_ : Unit) (x : End) : Prop :=
  ∃ k, k ≤ n ∧ x = .offered k

-- §16。每次增添一个此前不能决定的新内容。对每个给定对象，
-- 可以由任何决断撤回再取到它，但全部选项合起来也到不了另一种目的。
theorem unbounded_replacement :
    (∀ n, (∀ x, More n () x → More (n+1) () x) ∧
      ¬ Develops (Volition (More n)) ⟨(),none⟩ ⟨(),some (.offered (n+1))⟩ ∧
      ∀ w : Will Unit End, Develops (Volition (More (n+1))) w
        ⟨(),some (.offered (n+1))⟩) ∧
    ¬ Develops (Volition (Pool More)) ⟨(),none⟩ ⟨(),some .selfAim⟩ := by
  constructor
  · intro n
    refine ⟨fun _ ⟨k,h,e⟩ => ⟨k,Nat.le.step h,e⟩,?_,?_⟩
    · intro path
      obtain ⟨k,h,e⟩ := (free_determinations.mp path).2 (.offered (n+1)) rfl
      cases e
      exact Nat.not_succ_le_self n h
    · rintro ⟨⟨⟩,old⟩
      exact .advance (.advance .start (.withdraw _)) (.posit () _ ⟨_,Nat.le_refl _,rfl⟩)
  · intro path
    obtain ⟨n,p⟩ := (one_offer_suffices More () .selfAim).mp path
    obtain ⟨k,_,bad⟩ := (free_determinations.mp p).2 .selfAim rfl
    cases bad

-- §§13–15、21。把一句“我要自由”也列入选项仍有问题。补设两个情境
-- 的选择范围和主体相同，但这项内容可否从主体的原则得到有别。
-- 这里用 own 表示后一来源，不能仅由选择的整个可达范围倒推出它。
def Reach (menu : A → X → Prop) (a : A) (w : Will A X) : Prop :=
  Develops (Volition menu) ⟨a,none⟩ w

theorem origin_not_read_off_choice (menu : A → X → Prop) (a : A) (x : X)
    (listed : menu a x) :
    Reach menu a ⟨a,some x⟩ ∧
    ¬ Expresses (fun _ : A → X → Prop => Reach menu a)
      (fun own => Develops (Volition own) ⟨a,none⟩ ⟨a,some x⟩) := by
  have h : Reach menu a ⟨a,some x⟩ := .advance .start (.posit a x listed)
  refine ⟨h,?_⟩
  apply lost_distinction (s := fun _ : A → X → Prop => Reach menu a)
    (p := fun own => Develops (Volition own) ⟨a,none⟩ ⟨a,some x⟩) (a := menu) (b := fun _ _ => False) rfl h
  intro p
  exact (free_determinations.mp p).2 x rfl

/-! §§17–20，初印本 26–28 页。两种冲动各有能充分满足它的选项，
但不能同时充分满足。补设评分只取满足或未满足，给优先者两分、次者一分。
两种权重都正，计算都把双方计入，差别在计算所凭的尺度。 -/
def Score (p q : X → Bool) (x : X) : Nat :=
  (if p x then 2 else 0) + (if q x then 1 else 0)

def Best (allowed : X → Prop) (s : X → Nat) (x : X) : Prop :=
  allowed x ∧ ∀ y, allowed y → s y ≤ s x

theorem rival_measures {p q : X → Bool} {allowed : X → Prop} {x y : X}
    (hx : allowed x) (hy : allowed y) (px : p x = true) (qy : q y = true)
    (conflict : ∀ z, allowed z → p z = true → q z = false) :
    Best allowed (Score p q) x ∧ Best allowed (Score q p) y ∧
      ¬ ∃ z, Best allowed (Score p q) z ∧ Best allowed (Score q p) z := by
  have qx := conflict x hx px
  have py : p y = false := by
    cases h : p y with
    | false => rfl
    | true => exact False.elim (Bool.noConfusion (qy.symm.trans (conflict y hy h)))
  have bound : ∀ z, allowed z → Score p q z ≤ 2 ∧ Score q p z ≤ 2 ∧
      ¬ (2 ≤ Score p q z ∧ 2 ≤ Score q p z) := by
    intro z hz
    have c : p z = true → q z = false := conflict z hz
    unfold Score
    revert c
    cases p z <;> cases q z <;> decide
  have a : Score p q x = 2 := by simp [Score,px,qx]
  have b : Score q p y = 2 := by simp [Score,py,qy]
  refine ⟨⟨hx,fun z hz => a.symm ▸ (bound z hz).1⟩,
    ⟨hy,fun z hz => b.symm ▸ (bound z hz).2.1⟩,?_⟩
  rintro ⟨z,first,second⟩
  exact (bound z first.1).2.2 ⟨a ▸ first.2 x hx,b ▸ second.2 y hy⟩

/-! §§25–27，初印本 32–33 页。§26 的 γ 指目的是经执行才有外在存在。
沿用 §§8–9 的两灯装置。增加一种能同时点亮的手段，全部形式决断保持原样，
而同一要求的可执行性已变。可执行性只是执行所需的可能条件。
这并未把 §26 的 α（意志符合其概念）还原为世界中的成功。 -/
def Both (_ : Unit) (_ : List Bool) (_ : Bool × Bool)
    (_ : Bool) (v : Bool × Bool) : Prop := v = (true,true)

theorem execution_varies :
    let g := [true,false]
    let w := (false,false)
    Develops (Volition (fun (_ : Unit) (_ : List Bool) => True)) ⟨(),none⟩ ⟨(),some g⟩ ∧
    Executable Both lit () g w ∧ ¬ Executable switchLamp lit () g w := by
  intro g w
  exact ⟨separate_means_fail.1,⟨false,(true,true),(true,true),rfl,.start,
    separate_means_fail.2.1⟩,separate_means_fail.2.2.2⟩

/-! §§21–24、27–29，第 28–35 页。把维护自我规定的条件本身作为目的。
补设有限清单 g 列尽一个人依原则能设定的内容，世界 w 中的能力由 can w 给出。
只检验从无规定状态出发，目的实现后是否仍能实际选定每一项。不给原则清单
赋予规范上的自明性，也不把能力集合当作具体普遍性的完整规定。 -/
theorem preserve_self_determination {W : Type} {a : A} {principle : A → X → Prop}
    {can : W → A → X → Prop} {step : W → W → Prop} {g : List X}
    (inventory : ∀ x, principle a x ↔ x ∈ g)
    (enable : ∀ w x, x ∈ g → ∃ v, step w v ∧ can v a x ∧
      ∀ y, y ∈ g → can w a y → can v a y)
    (w : W) :
    ∃ v, Develops step w v ∧ ∀ u, Reach principle a u → Reach (can v) a u := by
  obtain ⟨v,path,done⟩ := assemble (holds := fun z => can z a) (goal := g)
    enable w g (fun _ h => h)
  refine ⟨v,path,?_⟩
  intro u h
  obtain ⟨e,own⟩ := free_determinations.mp h
  refine free_determinations.mpr ⟨e,?_⟩
  intro x hx
  have h1 := own x hx
  rw [e] at h1 ⊢
  exact done x ((inventory x).mp h1)

-- §§31–33，第 36–40 页。将一项概念前提和以它为前提的形态各取一项。
-- 即使对每一项都只能在其形成后把握它，也不保证把握次序复制形成次序。
-- 这组自然数是反例，不是家庭及契约的历史年表。
theorem formation_order :
    ∃ formed grasped : Bool → Nat, Retrospective formed grasped ∧
      grasped false < grasped true ∧ formed true < formed false ∧
      ¬ grasped false < formed true := by
  let f : Bool → Nat := fun b => if b then 0 else 1
  let g : Bool → Nat := fun b => if b then 3 else 2
  have after : Retrospective f g := by intro b; cases b <;> decide
  have early : f true < f false := by decide
  exact ⟨f,g,after,by decide,early,fun h => Nat.lt_asymm early (later_understanding after h).1⟩

end PhilosophyLean.RightDevelopment.Choice

namespace PhilosophyLean.RightDevelopment.Personality

open PhilosophyLean.Spirit
variable {A X : Type}

/-! 初印本第41–43页（PDF 66–68），§§34–37。以行动者的同一性
追踪跨越不同决断的判断。J 是关于意志状态的一个判断，暂按 §37
抽去个别利益、目的等内容。只检验能由主体自设的那些状态。
这不把主体标记当作 §35 所说的自知，亦没有认定谁已经是人。 -/
def FormalOn (can : A → X → Prop) (J : Will A X → Prop) : Prop :=
  ∀ w u, Develops (Volition can) w u → Develops (Volition can) u w → (J w ↔ J u)

theorem remove_particular_purposes (can : A → X → Prop) (J : Will A X → Prop) :
    FormalOn can J ↔
      ∃ status : A → Prop, ∀ w, Ownable can w → (J w ↔ status w.self) := by
  constructor
  · intro inv
    refine ⟨fun a => J ⟨a,none⟩,?_⟩
    intro w hw
    exact inv w (abstractFrom w) (.advance .start (.withdraw w))
      (free_determinations.mpr ⟨rfl,hw⟩)
  · rintro ⟨status,h⟩ w u path back
    have same : u.self = w.self := by
      apply execution_and_purpose.mp path (fun v => v.self = w.self) rfl
      intro i j e step
      cases step <;> exact e
    by_cases yes : Ownable can w
    · have start : Develops (Volition can) (abstractFrom w) w :=
        free_determinations.mpr ⟨rfl,yes⟩
      have hu := (free_determinations.mp (follow_path start path)).2
      exact (h _ yes).trans ((iff_of_eq (congrArg status same.symm)).trans (h _ hu).symm)
    · have fixed : u = w := by
        cases back with
        | start => rfl
        | advance _ step =>
          exfalso
          apply yes
          cases step with
          | withdraw => exact fun _ e => nomatch e
          | posit a x hx => exact fun _ e => Option.some.inj e ▸ hx
      rw [fixed]

-- §§35–37。抽掉目的不等于抽掉主体。即使双方有相同且非空的
-- 决断范围，对主体区别待遇的规则仍可以满足上面的形式条件。
theorem status_difference (x : X) :
    let can := fun (_ : Bool) (_ : X) => True
    let status := fun w : Will Bool X => w.self = true
    (∀ a, Develops (Volition can) ⟨a,none⟩ ⟨a,some x⟩) ∧
    FormalOn can status ∧ status ⟨true,some x⟩ ∧ ¬ status ⟨false,some x⟩ := by
  intro can status
  exact ⟨fun a => .advance .start (.posit a x trivial),
    (remove_particular_purposes can status).mpr ⟨fun a => a = true,fun _ _ => Iff.rfl⟩,
    rfl,fun e => Bool.noConfusion e⟩

/-! §§36、38，第42–43页。A 的取值已限定为具有同等权利能力的人。
一次行为只记录哪些人作为权利主体受到侵害，记录 h 不表示损益大小。
rule a h 表示在行为人 a 的位置上容许这一记录。将“不侵害”用作规范
约束来自 §38，不能从一个人能作多少种决断直接读出。 -/
def Protected (rule : A → (A → Prop) → Prop) (a b : A) : Prop :=
  ∀ h, rule a h → ¬ h b

def SelfOnly (a : A) (h : A → Prop) : Prop := ¬ h a
def Unharmed (_ : A) (h : A → Prop) : Prop := ∀ b, ¬ h b

-- 一起改换行动者和受影响人的名字，规则完全不变。仍容许每个人
-- 侵害别人。连反向的尊重也失败，故“正好对称”仍不足够。
theorem simultaneous_renaming {a b : A} (different : a ≠ b) :
    (∀ i : A, Protected SelfOnly i i) ∧
    (∀ (f : A → A) (i : A) h, SelfOnly (f i) h ↔ SelfOnly i (fun j => h (f j))) ∧
    (∀ i j : A, Protected SelfOnly i j ↔ Protected SelfOnly j i) ∧
    ¬ Mutual (Protected SelfOnly) a b := by
  have diag : ∀ i j : A, Protected SelfOnly i j ↔ i = j := by
    intro i j
    constructor
    · intro protect
      exact Classical.byContradiction fun ne => protect (fun k => k = j) ne rfl
    · rintro rfl h safe
      exact safe
  refine ⟨fun i => (diag i i).mpr rfl,fun _ _ _ => Iff.rfl,?_,?_⟩
  · intro i j
    rw [diag,diag,eq_comm]
  · exact fun pair => different ((diag a b).mp pair.1)

-- 更强的补设。固定行动者，交换受侵害位置的记录，许可仍须有效。
-- 以下先构造交换，再证明两条局部要求相容，并找出满足要求的最大许可。
def Exchange [DecidableEq A] (i j k : A) : A :=
  if k = i then j else if k = j then i else k

def Impartial [DecidableEq A] (rule : A → (A → Prop) → Prop) : Prop :=
  ∀ a i j h, rule a h → rule a (fun k => h (Exchange i j k))

theorem greatest_permission [DecidableEq A] :
    ((∀ a : A, Protected Unharmed a a) ∧ Impartial (Unharmed (A := A))) ∧
    ∀ rule : A → (A → Prop) → Prop,
      (∀ a, Protected rule a a) → Impartial rule →
      (∀ a h, rule a h → Unharmed a h) ∧ ∀ a b, Mutual (Protected rule) a b := by
  refine ⟨⟨fun a _ safe => safe a,fun _ i j _ safe k => safe (Exchange i j k)⟩,?_⟩
  intro rule own exchange
  have protect : ∀ a b, Protected rule a b := by
    intro a b h ok
    have forbidden := own a _ (exchange a a b h ok)
    simpa [Exchange] using forbidden
  exact ⟨fun a h ok b => protect a b h ok,fun a b => ⟨protect a b,protect b a⟩⟩

/-! §§37–40，第43–46页。以下限制到单件外物，借后文的取占和契约
模型检验禁止与许可。权原的变动不等于权利能力本身消失。补设未经同意
变更他人权原属于 §38 所谓由人格而来的权利受侵害的一种情形。 -/
def Injury (a : A) (before after : X → Option A) (consent : X → Prop) (b : A) : Prop :=
  ∃ x, before x = some b ∧ b ≠ a ∧ ¬ consent x ∧ after x ≠ some b

theorem noninjury_of_title (a : A) (before after : X → Option A) (consent : X → Prop) :
    Unharmed a (Injury a before after consent) ↔ RespectsOthers a before after consent := by
  constructor
  · intro safe x b owned other no
    exact Classical.byContradiction fun changed => safe b ⟨x,owned,other,no,changed⟩
  · rintro respect b ⟨x,owned,other,no,changed⟩
    exact changed (respect x b owned other no)

-- 同一空缺和公示条件下，甲、乙分别有取得的可能。两个结果
-- 都合乎不侵害的要求，维持原状也是如此。不能把两种可能合成各自独占同物的现实。
theorem distinct_possibilities {a b : A} (different : a ≠ b) (thing : X)
    {visible : Prop} (showing : visible) :
    let vacant : Holding A := ⟨none,none⟩
    let ok := fun i h => Unharmed i (Injury i (fun _ : Unit => vacant.title)
      (fun _ => Holding.title h) (fun _ => False))
    (∀ i : A, ok i vacant ∧
      ∃ h, Acquisition vacant ⟨i,some thing⟩ thing visible h ∧ ok i h ∧ h.title = some i) ∧
    ¬ ∃ h : Holding A, h.title = some a ∧ h.title = some b := by
  intro vacant ok
  have safe : ∀ i h, ok i h := by
    intro i h
    apply (noninjury_of_title _ _ _ _).mpr
    intro x j e
    exact nomatch e
  refine ⟨?_,?_⟩
  · intro i
    obtain ⟨act,title,_⟩ := initial_acquisition vacant ⟨i,none⟩ thing rfl showing
    exact ⟨safe i _,_,act,safe i _,title⟩
  · rintro ⟨_,ha,hb⟩
    exact different (Option.some.inj (ha.symm.trans hb))

-- §40 b、c。转移给买受人，旧权原人是与他不同的人。就这一种
-- 侵害而言，是否避开禁令恰取决于让与人同意。此事仍不够成立契约。
theorem owner_consent {h : Holding A} {d : Pact A}
    (owns : h.title = some d.seller) (different : d.seller ≠ d.buyer) :
    let safe := Unharmed d.buyer (Injury d.buyer (fun _ : Unit => h.title)
      (fun _ => (stipulate h d).title) (fun _ => d.consents d.seller))
    (safe ↔ d.consents d.seller) ∧ (Valid h d → safe) := by
  intro safe
  have iff : safe ↔ d.consents d.seller := by
    refine (noninjury_of_title d.buyer (fun _ : Unit => h.title)
      (fun _ => (stipulate h d).title) (fun _ => d.consents d.seller)).trans ?_
    constructor
    · intro protectedTitle
      apply Classical.byContradiction
      intro no
      exact (formal_duty (before := fun _ : Unit => h.title)
        (after := fun _ => (stipulate h d).title) (consent := fun _ => d.consents d.seller)
        (x := ()) owns different no rfl).2.2 protectedTitle
    · exact fun yes _ _ _ _ no => False.elim (no yes)
  exact ⟨iff,fun valid => iff.mpr valid.2.1.1⟩

-- §40 b、附释，第44–46页。在双方仍为同两个人时，原权原、标的可让渡、
-- 意思已表示和让与人同意都不变。单改买受人同意与否，前项消极检验
-- 仍通过，按后文的共同意思要求却只有一项能转移权原。
theorem common_will_needed {a b : A} (different : a ≠ b) :
    let h : Holding A := ⟨some a,some a⟩
    let unilateral : Pact A := ⟨a,b,fun i => i = a,True,True⟩
    let joint : Pact A := ⟨a,b,fun i => i = a ∨ i = b,True,True⟩
    Unharmed b (Injury b (fun _ : Unit => h.title) (fun _ => (stipulate h unilateral).title)
      (fun _ => unilateral.consents a)) ∧
    stipulate h unilateral = stipulate h joint ∧
    ¬ (∃ k, Transfer h unilateral k) ∧ Transfer h joint (stipulate h joint) := by
  intro h unilateral joint
  refine ⟨(owner_consent (h := h) (d := unilateral) rfl different).1.mpr rfl,rfl,?_,
    .contract ⟨rfl,⟨Or.inl rfl,Or.inr rfl,trivial⟩,trivial⟩⟩
  rintro ⟨k,t⟩
  cases t with
  | contract valid => exact different (Eq.symm valid.2.1.2.1)

-- 第45–46页 §40 附释。同一给付人能够履行不同的给付。对约定内容的
-- 请求可以区分，单独指出给付人却无法决定究竟是哪一项外在行为。
-- 这里只考察一次指定一项给付的契约，未从主体同一推出整个人可以让渡。
theorem same_debtor {x y : X} (different : x ≠ y) (a : A) :
    ¬ Expresses (Prod.fst : A × X → A) (fun e => e.2 = x) ∧
    ¬ ∀ z, (z = x ∨ z = y) → z = x := by
  constructor
  · exact pointing (word := Prod.fst) (referent := Prod.snd)
      (a := (a,x)) (b := (a,y)) rfl different
  · exact limited_service (sold := fun z => z = x) (person := fun z => z = x ∨ z = y)
      ⟨y,Or.inr rfl,Ne.symm different⟩

end PhilosophyLean.RightDevelopment.Personality

namespace PhilosophyLean.RightDevelopment.Property

open PhilosophyLean.Spirit
open PhilosophyLean.RightDevelopment.Personality
variable {A X Y S : Type}

/-! 初印本第47–49页（PDF 72–74），§§41–43，回接 §§34–39。
以“同一人的一个目的已获得可辨认的定在”为检验。补设它在外部情况中
能够与撤回后的情形区分。记录只是外在领域的一个弱模型。 -/
def Embodied (outward : Will A X → Y → Prop) (x : X) : Prop :=
  Expresses outward (fun w => w.content = some x)

-- 不事先指定是哪件东西。若差别真的可以在外面读到，必有一项记录改变。
theorem outward_difference {outward : Will A X → Y → Prop} {x : X}
    (readable : Embodied outward x) (w : Will A X) :
    let u := determine (abstractFrom w) x
    u.self = w.self ∧ ∃ y, ¬ (outward u y ↔ outward (abstractFrom w) y) := by
  intro u
  refine ⟨(remains_itself w x).1,?_⟩
  apply Classical.byContradiction
  intro no
  have eq : outward u = outward (abstractFrom w) := by
    funext y
    exact propext (Classical.byContradiction fun ne => no ⟨y,ne⟩)
  have bad := expresses_iff.mp readable u (abstractFrom w) eq rfl
  exact nomatch bad

-- 即使一切决断均能公开辨认，仍可没有任何排他权原。
-- record 取为公开表达，标题栏完全空白。它不是 §41 要求的完整现实性。
theorem public_without_property (A X : Type) :
    ∃ record : Will A X → X → Prop, (∀ x, Embodied record x) ∧
      ∃ title : Will A X → X → Option A,
        (∀ w, Ownerless (title w)) ∧ ∀ a w u, RespectsOthers a (title w) (title u) (fun _ => False) := by
  refine ⟨fun w x => w.content = some x,fun x => ⟨fun r => r x,fun _ => Iff.rfl⟩,
    fun _ _ => none,fun _ _ => rfl,?_⟩
  exact fun _ _ _ _ _ e => nomatch e

-- §43附释，第48–49页。可约定的是一次外化的给付。一个人同一能力
-- 可有不同运用，约定一次不意味着以后每一次都已给出。
-- 此处只用两次相异的给付，不承诺一切精神活动都可合法出售。
theorem one_performance {x y : X} (diff : x ≠ y) (a : A) :
    let delivered := fun pair : A × X => pair.2 = x
    Expresses Prod.snd delivered ∧ ¬ Expresses Prod.fst delivered ∧
      ¬ ∀ z, (z = x ∨ z = y) → z = x := by
  exact ⟨⟨fun e => e = x,fun _ => Iff.rfl⟩,same_debtor diff a⟩

-- §§42–43、47–48、57。罗马法下儿童的例子与精神产品不同。
-- 将某人置于可任意处置的物的地位，若含有损害该人人格的许可，
-- 则同 §36 的保护冲突。把这项后果列作补设，不将历史称谓当成证据。
theorem protected_even_without_command [DecidableEq A]
    {rule : A → (A → Prop) → Prop} (own : ∀ a, Protected rule a a)
    (fixed : Impartial rule) {a b : A} {mayDispose : Prop}
    (exposure : mayDispose → ∃ h, rule a h ∧ h b) : ¬ mayDispose := by
  intro granted
  obtain ⟨h,allowed,hurt⟩ := exposure granted
  exact (greatest_permission.2 rule own fixed).2 a b |>.1 h allowed hurt

/-! §§44–46、49–51，第50–55页。区分逐物有取得可能、实际分配和当下控制。
每件无主物均可由任何人依同一公示条件原始取得。例中每人最后都有
某种财产，数量却有差别。第一坐标和第二坐标只用来编号四件物。 -/
def Allocation (x : Bool × Bool) : Bool := x.1 && x.2

theorem equal_capacity_unequal_shares :
    let start : Holding Bool := ⟨none,none⟩
    let claim := fun i x => Acquisition start ⟨i,some x⟩ x True ⟨some i,some i⟩
    (∀ i (x : Bool × Bool), claim i x) ∧
    (∀ x, claim (Allocation x) x) ∧ (∀ a, ∃ x, Allocation x = a) ∧
    (∀ x y, Allocation x = true → Allocation y = true → x = y) ∧
    (∃ x y, Allocation x = false ∧ Allocation y = false ∧ x ≠ y) := by
  intro start claim
  have available : ∀ i (x : Bool × Bool), claim i x :=
    fun i x => (initial_acquisition start ⟨i,none⟩ x rfl trivial).1
  refine ⟨available,fun x => available _ x,?_,?_,⟨(false,false),(true,false),rfl,rfl,by decide⟩⟩
  · intro a
    exact ⟨(a,a),by cases a <;> rfl⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩
    cases i <;> cases j <;> cases k <;> cases l <;> decide

-- §46及附释，第51–52页。家庭共同财产与个人另得私产可以并存。
-- 这里只排除个人有私产能力就必须分割这件共同财产的推断。
theorem private_and_shared {a : A} {kin : A → Prop} (member : kin a) (x : X) :
    ∃ family privateHolding : Holding (Owner A),
      Share family a ∧ family.title ≠ some (.person a) ∧
      privateHolding.title = some (.person a) := by
  let f : Holding (Owner A) := ⟨some (.household kin),none⟩
  obtain ⟨shared,notMine,h,_,mine⟩ := emancipation (h := f) rfl member
    (⟨.person a,none⟩ : Will (Owner A) X) rfl ⟨none,none⟩ rfl x
  exact ⟨f,h,shared,notMine,mine⟩

-- §§47–48、57、70，第52–53、59–61、74–75页。补设身体作为
-- 全部进一步活动的实际条件。以某项原先可行的活动说明，即使内在决断
-- 在前后相同，丧失这一条件仍改变实际可能。没有从身体的训练推出人格资格。
theorem bodily_condition {can : S → X → Prop} {embodied : S → Prop}
    {intent : S → Y} {before after : S} {x : X}
    (requiresBody : ∀ s y, can s y → embodied s)
    (was : can before x) (loss : ¬ embodied after)
    (inward : intent before = intent after) :
    (∀ y, ¬ can after y) ∧ ¬ Expresses intent (fun s => can s x) := by
  have noneLeft := fun y (h : can after y) => loss (requiresBody after y h)
  exact ⟨noneLeft,lost_distinction (p := fun s => can s x) inward was (noneLeft x)⟩

/-! §§45、50–52，第50、55–57页。一个尚无约定转让、放弃和时效的
取占过程。每步是一次原始取得或事实占有的变动。先取占后，另一个人
能把物拿到手，但只靠这些步骤无法使它重新满足无主条件。 -/
inductive Occupy (thing : X) : Holding A → Holding A → Prop where
  | take {h k : Holding A} {w : Will A X} {visible : Prop} :
      Acquisition h w thing visible k → Occupy thing h k
  | move (h : Holding A) (a : A) : Occupy thing h (dispossess h a)

theorem first_possession {thing : X} {h k : Holding A} {a : A} (old : h.title = some a)
    (path : Develops (Occupy thing) h k) :
    k.title = some a ∧ ∀ (w : Will A X) (p : Prop), ¬ FreeToTake k w thing p := by
  have keep : ClosedUnder (Occupy thing) (fun z : Holding A => z.title = some a) := by
    intro u v current step
    cases step with
    | move => exact current
    | take act =>
      cases act with
      | take free => exact nomatch current.symm.trans free.1
  have held := execution_and_purpose.mp path _ old keep
  exact ⟨held,fun _ _ free => nomatch held.symm.trans free.1⟩

theorem control_can_change {a b : A} (ne : a ≠ b) (thing : X) :
    let empty : Holding A := ⟨none,none⟩
    ∃ k, Develops (Occupy thing) empty k ∧ k.hands = some b ∧ k.title = some a ∧
      k.hands ≠ k.title ∧ ∀ (w : Will A X) (p : Prop), ¬ FreeToTake k w thing p := by
  intro empty
  obtain ⟨first,owned,_⟩ := initial_acquisition empty ⟨a,none⟩ thing rfl trivial
  let h : Holding A := ⟨some a,some a⟩
  have move : Develops (Occupy thing) h (dispossess h b) := .advance .start (.move h b)
  obtain ⟨title,blocked⟩ := first_possession (h := h) owned move
  exact ⟨_,follow_path (.advance .start (.take first)) move,rfl,title,
    fun eq => ne (Option.some.inj eq.symm),blocked⟩

-- §§51、54–56、58，第55、57–59、61页。公示行为要能区分主体与范围。
-- 外在标记可延续到人离开以后，是否足以独自判定权原则另须检验。
def Notice (mark : S → Y) (who : S → A) (scope : S → X → Prop) : Prop :=
  (∀ a, Expresses mark (fun s => who s = a)) ∧ (∀ x, Expresses mark (fun s => scope s x))

theorem notice_test (mark : S → Y) (who : S → A) (scope : S → X → Prop) :
    Notice mark who scope ↔
      ∀ s t, mark s = mark t → who s = who t ∧ ∀ x, scope s x ↔ scope t x := by
  constructor
  · rintro ⟨person,land⟩ s t eq
    refine ⟨(expresses_iff.mp (person (who s)) s t eq rfl).symm,?_⟩
    intro x
    exact ⟨expresses_iff.mp (land x) s t eq,expresses_iff.mp (land x) t s eq.symm⟩
  · intro test
    exact ⟨fun _ => expresses_iff.mpr (fun s t eq yes => (test s t eq).1.symm.trans yes),
      fun x => expresses_iff.mpr (fun s t eq => ((test s t eq).2 x).mp)⟩

-- 取相同的界标，甲地范围是否还及于相邻的乙地有两种理解。
-- 即使都能辨认放置者，标记本身仍不能代替关于归属范围的判断。
theorem disputed_extent (a : A) :
    let mark := fun _ : Bool => a
    let who := fun _ : Bool => a
    let extent := fun beyond lot : Bool => lot = false ∨ beyond = true
    (∀ i, Expresses mark (fun s => who s = i)) ∧ ¬ Notice mark who extent := by
  intro mark who extent
  refine ⟨fun i => ⟨fun y => y = i,fun _ => Iff.rfl⟩,?_⟩
  intro n
  have out := ((notice_test mark who extent).mp n true false rfl).2 true
  rcases out.mp (Or.inr rfl) with bad | bad <;> cases bad

/-! §§59–62，第62–65页。对用途另标时段。占有人的一次使用可以
不及于其他用途，也可以仅及于某一期。即使暂时支配了每种用途，
只要届满后另有人能使用，就不构成涵盖整个期间的全部用益。 -/
theorem reversion {right : A → (Nat × X) → Prop} {a b : A} (different : a ≠ b)
    (exclusive : ∀ i j x, right i x → right j x → i = j)
    {limitTime : Nat} (temporary : ∀ t, t < limitTime → ∀ x, right a (t,x))
    {t : Nat} {x : X} (returns : right b (t,x)) :
    limitTime ≤ t ∧ ¬ ∀ u, right a u := by
  constructor
  · exact Nat.le_of_not_lt (fun early =>
      different (exclusive _ _ _ (temporary t early x) returns))
  · exact fun all => different (all_use exclusive all ⟨_,returns⟩)

-- §61 对“所有权人”的进一步要求。若每位有权原者至少有一项实际权能，
-- 则全用益人排除另一权原人。还要有权原人存在，才能断定他本人有权原。
theorem entire_use {right : A → X → Prop} {title : A → Prop} {a : A}
    (exclusive : ∀ i j x, right i x → right j x → i = j)
    (all : ∀ x, right a x) (substantial : ∀ i, title i → ∃ x, right i x)
    (existsOwner : ∃ i, title i) : ∀ b, title b ↔ b = a := by
  have unique : ∀ i, title i → i = a :=
    fun i holds => (all_use exclusive all (substantial i holds)).symm
  obtain ⟨i,hi⟩ := existsOwner
  have ha : title a := unique i hi ▸ hi
  exact fun b => ⟨unique b,fun eq => eq.symm ▸ ha⟩

-- 仅有排他使用制度，可以另挂一个没有任何用益的名义权原。
-- 这正是 §62 所批评的空支配。形式上一致不等于符合黑格尔的所有权概念。
theorem empty_title {a b : A} (different : a ≠ b) :
    ∃ (right : A → Unit → Prop) (title : A → Prop),
      (∀ i j x, right i x → right j x → i = j) ∧ (∀ x, right a x) ∧
      title b ∧ ¬ title a ∧ ¬ ∃ x, right b x := by
  exact ⟨fun i _ => i = a,fun i => i = b,fun _ _ _ h k => h.trans k.symm,
    fun _ => rfl,rfl,different,fun ⟨_,e⟩ => different e.symm⟩

-- §63，第66页。不同需要项下的数量次序，即使全都保留，
-- 也不能唯一规定跨需要的价值比较。补设两种需要及自然数计量。
def Scale (preferred : Bool) (good : Bool × Nat) : Nat :=
  if good.1 = preferred then good.2 + good.2 else good.2

theorem comparison_needs_scale :
    (∀ p k m n, m ≤ n → Scale p (k,m) ≤ Scale p (k,n)) ∧
    Scale true (false,1) < Scale true (true,1) ∧
    Scale false (true,1) < Scale false (false,1) := by
  refine ⟨?_,by decide,by decide⟩
  intro p k m n h
  by_cases eq : k = p
  · simpa [Scale,eq] using Nat.add_le_add h h
  · simpa [Scale,eq] using h

/-! §§59、64–66，第62、66–69页。所有者的使用只是意志表现的一种。
这里只为区分“一次不用”和“持续没有表现”设观察窗口，绝不是初印本给出
任何具体期限。人格本身不进入仅凭时间决定的处分项目。 -/
def Evidence (use sign : Nat → Prop) (since now : Nat) : Prop :=
  ∃ t, since ≤ t ∧ t ≤ now ∧ (use t ∨ sign t)

theorem disuse (n : Nat) :
    let never := fun _ : Nat => False
    let atN := fun t => t = n
    ¬ never (n+1) ∧ Evidence never atN n (n+1) ∧
      ¬ Evidence never atN (n+1) (n+1) ∧
      ¬ Expresses (fun u : Nat → Prop => u (n+1))
        (fun u => Evidence u never n (n+1)) := by
  intro never atN
  refine ⟨fun h => h,⟨n,Nat.le_refl _,Nat.le_succ _,.inr rfl⟩,?_,?_⟩
  · rintro ⟨t,lo,_,h | h⟩
    · exact h
    · exact Nat.not_succ_le_self n (h ▸ lo)
  · have eq : atN (n+1) = never (n+1) :=
      propext ⟨Nat.succ_ne_self n,fun f => False.elim f⟩
    intro read
    obtain ⟨_,_,_,bad⟩ := expresses_iff.mp read atN never eq
      ⟨n,Nat.le_refl _,Nat.le_succ _,.inl rfl⟩
    exact bad.elim id id

-- §§43、65–67，第48–49、67–70页。对若干有限期的约定求共同上界。
-- 若人在界外仍有可支配的时段，则这些约定合在一起仍未转移其全部活动。
def Bound (grants : List (Nat → Prop)) (t : Nat) : Prop :=
  ∃ c, c ∈ grants ∧ c t

theorem finite_terms (grants : List (Nat → Prop))
    (limited : ∀ c, c ∈ grants → ∃ n, ∀ t, n ≤ t → ¬ c t) :
    ∃ n, ∀ t, n ≤ t → ¬ Bound grants t := by
  induction grants with
  | nil =>
    exact ⟨0,fun _ _ ⟨_,h,_⟩ => nomatch h⟩
  | cons c rest ih =>
    obtain ⟨p,stop⟩ := limited c (.head _)
    obtain ⟨q,later⟩ := ih (fun d h => limited d (.tail _ h))
    refine ⟨max p q,?_⟩
    rintro t le ⟨d,mem,sold⟩
    cases mem with
    | head => exact stop t (Nat.le_trans (Nat.le_max_left _ _) le) sold
    | tail _ h => exact later t (Nat.le_trans (Nat.le_max_right _ _) le) ⟨d,h,sold⟩

theorem finite_and_total :
    (∀ grants : List (Nat → Prop),
      (∀ c, c ∈ grants → ∃ n, ∀ t, n ≤ t → ¬ c t) →
      ∀ work : Nat → Prop, (∀ n, ∃ t, n ≤ t ∧ work t) →
        ¬ ∀ t, work t → Bound grants t) ∧
    (∃ grant : Nat → Nat → Prop,
      (∀ i, ∃ n, ∀ t, n ≤ t → ¬ grant i t) ∧ ∀ t, ∃ i, grant i t) := by
  constructor
  · intro grants limits work openTime
    obtain ⟨n,free⟩ := finite_terms grants limits
    obtain ⟨t,le,active⟩ := openTime n
    exact limited_service ⟨t,active,free t le⟩
  · refine ⟨fun i t => t = i,fun i => ⟨i+1,?_⟩,fun t => ⟨t,rfl⟩⟩
    rintro t le rfl
    exact Nat.not_succ_le_self _ le

-- 人的实际劳动时间可以有限。若只有两个可支配时段，各让出一个，
-- 每次都保留一项，合起来仍会让出全部。有限约定本身也不是充分条件。
theorem bounded_life :
    ∃ x y : Bool → Prop, (∃ t, ¬ x t) ∧ (∃ t, ¬ y t) ∧ ∀ t, x t ∨ y t := by
  exact ⟨fun t => t = true,fun t => t = false,⟨false,by decide⟩,
    ⟨true,by decide⟩,by decide⟩

/-! §§68–69，第70–74页，接 §§61–62。把一本书的直接使用同复制能力
的运用区别开来。use 是对某个单本的用益范围，copy 是另保留的复制行为。
以排他权作检验。若一项行为属于两个范围，就无法把这两个范围各自全部
排他地给两个人。反向构造只给范围内的行为授权，不预设复制本应归谁。 -/
theorem specimen_and_reproduction {reader author : A} (diff : reader ≠ author)
    (use copy : X → Prop) :
    (∃ grant : A → X → Prop,
      (∀ i j x, grant i x → grant j x → i = j) ∧
      (∀ x, use x → grant reader x) ∧ (∀ x, copy x → grant author x)) ↔
    ∀ x, use x → ¬ copy x := by
  constructor
  · rintro ⟨_,exclusive,read,reproduce⟩ x u c
    exact diff (exclusive _ _ x (read x u) (reproduce x c))
  · intro separate
    refine ⟨fun i x => (i = reader ∧ use x) ∨ (i = author ∧ copy x),?_,
      fun _ u => Or.inl ⟨rfl,u⟩,fun _ c => Or.inr ⟨rfl,c⟩⟩
    rintro i j x (⟨rfl,u⟩ | ⟨rfl,c⟩) (⟨eq,v⟩ | ⟨eq,d⟩)
    · exact eq.symm
    · exact False.elim (separate x u d)
    · exact False.elim (separate x v c)
    · exact eq.symm

-- §69附释，第72–74页。教材中保留同样的内容可能另有教学上的根据。
-- 若获准的重复和冒称己有使用同一措辞，单看措辞便不可能恢复归属判断。
theorem repetition {words : S → Y} {claimed : S → Prop} {lesson imitation : S}
    (same : words lesson = words imitation)
    (attributed : ¬ claimed lesson) (appropriated : claimed imitation) :
    ¬ Expresses words claimed :=
  lost_distinction same.symm appropriated attributed

/-! §§57、71，第59–61、75–76页。契约预设互认为人和所有权人。
旧 Valid 模型只记权原、同意、声明和标的可让渡。保持这些因素不变，
在一方拒绝承认另一方时，这些因素仍可能成立。故另列原文的前提。 -/
def ContractWithRecognition (ack : A → A → Prop) (h : Holding A) (d : Pact A) : Prop :=
  Valid h d ∧ Mutual ack d.seller d.buyer

theorem consent_and_recognition {h : Holding A} {d : Pact A}
    (valid : Valid h d) (different : d.seller ≠ d.buyer) :
    Transfer h d (stipulate h d) ∧
    (∃ ack, ContractWithRecognition ack h d) ∧
    (∃ ack, ack d.seller d.buyer ∧ ¬ ack d.buyer d.seller ∧
      ¬ ContractWithRecognition ack h d) := by
  have no : ¬ Mutual (fun i _ => i = d.seller) d.seller d.buyer :=
    (one_sided (r := fun i _ => i = d.seller) (a := d.seller) (b := d.buyer)
      rfl (Ne.symm different)).1
  exact ⟨.contract valid,⟨fun _ _ => True,valid,trivial,trivial⟩,
    ⟨fun i _ => i = d.seller,rfl,Ne.symm different,fun c => no c.2⟩⟩

end PhilosophyLean.RightDevelopment.Property

namespace PhilosophyLean.Spirit.ForceLaw

open PhilosophyLean.Spirit.Exposition
open PhilosophyLean.Spirit.Force

variable {I X : Type}

/-! GW 9，92。第91页已经留下在换位中保持的差异；这里转而问许多
规律怎样被知性收进一个规律。`Bundle` 是保留索引及各项内容的强读法。
它确实可逐项取回原规律，但这不是黑格尔批评的普遍引力：后者恰好舍弃
了落体与天体运动的特殊规定。 -/
def Bundle (law : I → X → Prop) (x : X) : Prop :=
  ∀ i, law i x

theorem bundled_laws_retain_each (law : I → X → Prop) (x : X) :
    Bundle law x ↔ ∀ i, law i x := by
  rfl

/-! 第92页。“一切都与别的东西有恒定差异”在此用非同一对象间有
正强度的关系作一个极弱的形式类比；自然数不是黑格尔的物理量理论。
两个处处满足这项一般要求的规律，仍可在每一对对象上给出不同规定。
所以一般合法性并不恢复第91页所说的具体稳定差异。 -/
def GeneralAttraction (law : X → X → Nat) : Prop :=
  ∀ x y, x ≠ y → 0 < law x y

theorem general_attraction_does_not_fix_determinate_law :
    ∃ first second : Bool → Bool → Nat,
      GeneralAttraction first ∧ GeneralAttraction second ∧ first ≠ second := by
  refine ⟨fun _ _ => 1, fun _ _ => 2, ?_, ?_, ?_⟩
  · intro x y _different
    exact Nat.zero_lt_succ 0
  · intro x y _different
    exact Nat.zero_lt_succ 1
  · intro equal
    have value := congrFun (congrFun equal false) false
    omega

/-! GW 9，93。正、负两端一旦有一端出现，关系定义可要求另一端也
出现；但这项条件并不令任何一端实际出现。前半是黑格尔承认的条件必然，
后半是从“电自身”到实际分裂仍未给出的过渡。 -/
def PairedAppearance (appears : Bool → Prop) : Prop :=
  ∀ pole, appears pole → appears (!pole)

theorem opposite_is_necessary_only_conditionally :
    (∀ appears : Bool → Prop, PairedAppearance appears →
      appears true → appears false) ∧
    (∃ appears : Bool → Prop, PairedAppearance appears ∧
      ¬ ∃ pole, appears pole) := by
  constructor
  · intro appears paired positive
    simpa using paired true positive
  · refine ⟨fun _ => False, ?_, ?_⟩
    · intro _pole impossible
      contradiction
    · rintro ⟨_pole, impossible⟩
      contradiction

/-! GW 9，93–94。把有规定的两端抽象成一个简单的“力”会遗失配法。
这复用第86–91页已经分出的内容面与形式面：这里的 `Unit` 只标记二者
属于同一简单力。若还要从简单力推出正负、电或时空的具体关系，必须另加
桥接条件；原文正说“必然”在此仍是空词。 -/
def SimpleForce (_ : Bool × Bool) : Unit := ()

theorem simple_force_does_not_determine_internal_pairing :
    (¬ Expresses Aligned (fun q : Bool × Bool => q.1 = true)) ∧
    (¬ Expresses SimpleForce
      (fun q : Bool × Bool => Aligned q = true)) := by
  constructor
  · exact law_and_instance.2.2.2
  · exact lost_distinction (s := SimpleForce)
      (p := fun q : Bool × Bool => Aligned q = true)
      (a := (true,true)) (b := (true,false)) rfl (by decide) (by decide)

/-! GW 9，94。说运动分成时间与空间，尚未给出二者的确定关系。
这里用两个布尔坐标只检验“有两项”与“这两项满足某一关系”的逻辑差别，
不把布尔相等当作原文的速度、距离或平方关系。 -/
def TwoMoments (_ : Bool × Bool) : Unit := ()

theorem mere_division_does_not_fix_relation :
    ¬ Expresses TwoMoments
      (fun q : Bool × Bool => q.1 = q.2) := by
  exact lost_distinction (s := TwoMoments)
    (p := fun q : Bool × Bool => q.1 = q.2)
    (a := (false,false)) (b := (false,true)) rfl rfl (by decide)

/-! GW 9，95。若所谓根据之“力”逐点恰好具有规律的内容，外延上便
没有新增解释项；从规律到力、再由力回到规律，只是重命名同一内容。
这一定理刻画原文明说的同义反复。它不把随后“差异被设定又取消”的运动
直接当成对象自身的运动；该过渡仍留待第96页继续检验。 -/
def SameContent (law force : X → Prop) : Prop :=
  ∀ x, force x ↔ law x

theorem tautological_explanation_adds_no_content
    (law force : X → Prop) (same : SameContent law force) :
    force = law := by
  funext x
  exact propext (same x)

end PhilosophyLean.Spirit.ForceLaw

namespace PhilosophyLean.RightDevelopment.Contract

open PhilosophyLean.Spirit
open PhilosophyLean.RightDevelopment.Property
open PhilosophyLean.RightDevelopment.Personality

variable {A X T : Type}

/-! 初印本 §§40 b、71–74，第44、75–78页。只在特定的外物上考察相合。
give、take 分别列出愿意让与和愿意受领的对象。旧 Pact 的 seller、buyer
在赠与中也仅指这两个位置。这里只说契约上的决断，未把意向本身
说成须由对方产生。沿用 §71 的双向承认，不从两项意向中推得它。 -/
def proposal (a b : A) (give take : X → Prop) (x : X) : Pact A :=
  ⟨a,b,fun i => (i = a ∧ give x) ∨ (i = b ∧ take x),True,True⟩

def Settled (ack : A → A → Prop) (h : Holding A) (d : Pact A) (k : Holding A) :=
  ContractWithRecognition ack h d ∧ Transfer h d k

theorem range_of_settlement {a b : A} (different : a ≠ b)
    {ack : A → A → Prop} (recognition : Mutual ack a b)
    (h : X → Holding A) (give take : X → Prop) (x : X) :
    (∃ k, Settled ack (h x) (proposal a b give take x) k ∧
      k.title = some b ∧ k.title ≠ (h x).title) ↔
    (h x).title = some a ∧ give x ∧ take x := by
  constructor
  · rintro ⟨_,⟨⟨⟨own,⟨left,right,_⟩,_⟩,_⟩,_⟩,_,_⟩
    exact ⟨own,left.elim And.right (fun r => (different r.1).elim),
      right.elim (fun l => (different l.1.symm).elim) And.right⟩
  · rintro ⟨own,g,t⟩
    have ok : Valid (h x) (proposal a b give take x) :=
      ⟨own,⟨Or.inl ⟨rfl,g⟩,Or.inr ⟨rfl,t⟩,trivial⟩,trivial⟩
    exact ⟨_,⟨⟨ok,recognition⟩,.contract ok⟩,rfl,
      fun eq => different (Option.some.inj (own.symm.trans eq.symm))⟩

-- 同意的范围各有对方不取的项目，仍只有一项能成约。
theorem distinct_wills {a b : A} (different : a ≠ b)
    {ack : A → A → Prop} (recognition : Mutual ack a b) :
    let h := fun _ : Option Bool => (⟨some a,some a⟩ : Holding A)
    ∃ give take : Option Bool → Prop, (∃ x, give x ∧ ¬ take x) ∧
      (∃ y, take y ∧ ¬ give y) ∧ ∀ x,
      ((∃ k, Settled ack (h x) (proposal a b give take x) k ∧
        k.title = some b ∧ k.title ≠ (h x).title) ↔ x = none) := by
  intro h
  refine ⟨fun x => x ≠ some false,fun x => x ≠ some true,
    ⟨some true,by decide,fun n => n rfl⟩,⟨some false,by decide,fun n => n rfl⟩,?_⟩
  intro x
  rw [range_of_settlement different recognition]
  cases x with
  | none => exact ⟨fun _ => rfl,fun _ => ⟨rfl,by decide,by decide⟩⟩
  | some v => cases v <;> simp

/-! §§67、71、75，第69–70、75–79页。外物的界限是对同意内容的检验。
借 §67 两个时段的例子。补设其余条件均满足，保留一个时段就允许
单项让与。每次从原状独立审查，并不许把两次审查当作合并后的许可。
让所有人都同意，排除“只因还有人没同意”的解释。 -/
def service (a b : A) (part : Bool → Prop) : Pact A :=
  ⟨a,b,fun _ => True,True,∃ t, ¬ part t⟩

theorem unanimity_and_scope {a b : A} {ack : A → A → Prop}
    (recognition : Mutual ack a b) :
    let h : Holding A := ⟨some a,some a⟩
    ∃ u v : Bool → Prop,
      (∃ k, Settled ack h (service a b u) k) ∧
      (∃ k, Settled ack h (service a b v) k) ∧
      let both := service a b (fun t => u t ∨ v t)
      (∀ i, both.consents i) ∧ Agreed both ∧ ¬ ∃ k, Transfer h both k := by
  intro h
  obtain ⟨u,v,left,right,total⟩ := bounded_life
  have single : ∀ w : Bool → Prop, (∃ t, ¬ w t) →
      ∃ k, Settled ack h (service a b w) k := by
    intro w part
    have ok : Valid h (service a b w) := ⟨rfl,⟨trivial,trivial,trivial⟩,part⟩
    exact ⟨_,⟨ok,recognition⟩,.contract ok⟩
  refine ⟨u,v,single u left,single v right,fun _ => trivial,⟨trivial,trivial,trivial⟩,?_⟩
  rintro ⟨_,tr⟩
  cases tr with
  | contract valid =>
    obtain ⟨t,no⟩ := valid.2.2
    exact no (total t)

/-! §§72、74、76–77，第77–80页。一次交换含两个方向。反向的标的也须
归该让与人所有且可让渡，不能仅从正向的有效性推出。以下按已成立的两个
给付环节检验所有者身份及价值，不主张两份独立赠与就构成一个交换。 -/
def balance [DecidableEq A] (a : A) (h k : Holding A) (v w : Nat) : Nat :=
  (if h.title = some a then v else 0) + (if k.title = some a then w else 0)

theorem barter [DecidableEq A] {d e : Pact A} {ack : A → A → Prop}
    {before after : X → Holding A} {x y : X}
    (forward : Settled ack (before x) d (after x))
    (back : Settled ack (before y) e (after y))
    (two : d.seller ≠ d.buyer) (fromB : e.seller = d.buyer) (toA : e.buyer = d.seller)
    (value : X → Nat) (rest : A → Nat) :
    x ≠ y ∧ (after x).title ≠ some d.seller ∧ (after y).title = some d.seller ∧
    (after y).title ≠ some d.buyer ∧ (after x).title = some d.buyer ∧
    ((∀ i, rest i + balance i (before x) (before y) (value x) (value y) =
           rest i + balance i (after x) (after y) (value x) (value y)) ↔ value x = value y) := by
  have bx := forward.1.1.1
  have by' := back.1.1.1.trans (congrArg some fromB)
  have changed : ∀ {h k : Holding A} {p : Pact A},
      Transfer h p k → k.title = some p.buyer := by
    intro h k p tr
    cases tr
    rfl
  have ax := changed forward.2
  have ay := (changed back.2).trans (congrArg some toA)
  refine ⟨?_,fun eq => two (Option.some.inj (eq.symm.trans ax)),ay,
    fun eq => two (Option.some.inj (ay.symm.trans eq)),ax,?_⟩
  · rintro rfl
    exact two (Option.some.inj (bx.symm.trans by'))
  · constructor
    · intro preserve
      have same := Nat.add_left_cancel (preserve d.seller)
      simpa [balance,bx,by',ax,ay,Ne.symm two] using same
    · intro eq i
      simp only [balance,bx,by',ax,ay,eq,Nat.add_comm]

-- §77附释。以让出的价值为基数。损失严格超过一半和不等价并不等价。
def BeyondHalf (outgoing incoming : Nat) := 2 * (outgoing - incoming) > outgoing

theorem loss_boundary (v w n : Nat) :
    (BeyondHalf v w ↔ w + w < v) ∧
    (¬ BeyondHalf (2 * (n+1)) (n+1) ∧ 2 * (n+1) ≠ n+1) ∧
    BeyondHalf (2 * (n+1) + 1) (n+1) := by
  unfold BeyondHalf
  omega

/-! §§78–79，第81–83页。订约时已让出的处分权。以 §40 所用的不侵害
原则检验反悔。还未交付时，让与人已经不能独自把权原改回自己名下。
买受人另行同意只消除这一种侵害，不保证解除契约的全部条件。 -/
theorem reversal_requires_recipient {h k : Holding A} {d : Pact A}
    {ack : A → A → Prop} (done : Settled ack h d k)
    (held : h.hands = some d.seller) (different : d.seller ≠ d.buyer)
    (agrees : Prop) :
    k.hands = some d.seller ∧ k.hands ≠ k.title ∧
    ∀ s, s = k ∨ s = deliver k →
      (Unharmed d.seller (Injury d.seller (fun _ : Unit => s.title)
         (fun _ => h.title) (fun _ => agrees)) ↔ agrees) := by
  obtain ⟨newTitle,gap,stable,_⟩ := title_before_delivery done.2 held different
  have same : k.hands = h.hands := by cases done.2; rfl
  refine ⟨same.trans held,gap,?_⟩
  intro s stage
  have recipient : s.title = some d.buyer := by
    rcases stage with rfl | rfl
    · exact newTitle
    · exact stable.trans newTitle
  rw [noninjury_of_title]
  constructor
  · intro safe
    apply Classical.byContradiction
    intro no
    exact different (Option.some.inj (done.1.1.1.symm.trans
      (safe () d.buyer recipient (Ne.symm different) no)))
  · exact fun yes _ _ _ _ no => (no yes).elim

/-! §79附释。黑格尔以无限可分批评把约束置于开始给付之说。检验一种
较强答辩。若开始后的每个时点前还有更早的已开始时点，就没有第一个
这样的时点。仍可以规定一项一经开始就持续成立的条件。它能否作为
法律约束的根据另须说明。before 为时间先后，start 为边界。 -/
theorem no_first_installment (before : T → T → Prop) (start : T)
    (strict : ¬ before start start)
    (trans : ∀ i j k, before i j → before j k → before i k)
    (later : ∃ t, before start t)
    (divide : ∀ t, before start t → ∃ u, before start u ∧ before u t) :
    ∃ due : T → Prop, ¬ due start ∧ (∃ t, due t) ∧
      (∀ t, due t ↔ before start t) ∧ (∀ i j, due i → before i j → due j) ∧
      ¬ ∃ t, due t ∧ ∀ u, before u t → ¬ due u := by
  refine ⟨before start,strict,later,fun _ => Iff.rfl,trans start,?_⟩
  rintro ⟨t,ht,first⟩
  obtain ⟨u,hu,early⟩ := divide t ht
  exact first u early hu

/-! §80 C，第86页。质物的特性仍属出质人。这里只算价值。补设双方
所得恰好分完质值，受质人不能取得超过债额的价值，出质人只能在足额
担保后保有余额。给定债额和质值，得出可担保的限额及余额。 -/
def Pledged (debt asset cover rest : Nat) :=
  cover + rest = asset ∧ cover ≤ debt ∧ (0 < rest → debt ≤ cover)

theorem security_and_surplus (debt asset : Nat) :
    (∃ c r, Pledged debt asset c r) ∧
    (∀ c r, Pledged debt asset c r →
      c = min debt asset ∧ (c = debt ↔ debt ≤ asset) ∧
      r = asset - debt ∧ (0 < r ↔ debt < asset)) := by
  unfold Pledged
  constructor
  · exact ⟨min debt asset,asset-debt,by omega⟩
  · rintro c r ⟨eq,lo,hi⟩
    omega

end PhilosophyLean.RightDevelopment.Contract

namespace PhilosophyLean.RightDevelopment.Wrong

open PhilosophyLean.Spirit
open PhilosophyLean.RightDevelopment.Contract
open PhilosophyLean.RightDevelopment.Property
open PhilosophyLean.RightDevelopment.Personality

variable {A X : Type}

/-! §§79、81–82，初印本82–83、86–88页。限定为已到期且能一次交付的情形。
补设选择交付就交付成功，暂不作为则维持现状。检验成约后特殊意志的
活动范围。§7 的撤回只作用于当前决断，不随之撤销已经成立的权原。 -/
def outcome (k : Holding A) (w : Will A Bool) :=
  if w.content = some true then deliver k else k

theorem compliance_after_stipulation {h k : Holding A} {d : Pact A}
    {ack : A → A → Prop} (done : Settled ack h d k) (held : h.hands = some d.seller)
    (diff : d.seller ≠ d.buyer) (can : A → Bool → Prop) :
    let w : Will A Bool := ⟨d.seller,none⟩
    let acts := fun s => Develops (Volition can) w s
    ((∃ s, acts s ∧ (outcome k s).hands = some d.buyer) ↔ can d.seller true) ∧
    (∀ s, (outcome k s).title = some d.buyer) ∧
    (∀ s, acts s → acts (abstractFrom s) ∧
      (outcome k (abstractFrom s)).hands ≠ (outcome k (abstractFrom s)).title) := by
  intro w acts
  dsimp only [acts,w]
  obtain ⟨title,gap,stable,delivered⟩ := title_before_delivery done.2 held diff
  refine ⟨⟨?_,fun yes => ⟨_,.advance .start (.posit _ _ yes),delivered⟩⟩,?_,?_⟩
  · rintro ⟨s,path,receipt⟩
    obtain ⟨owner,possible⟩ := free_determinations.mp path
    unfold outcome at receipt
    split at receipt
    · next chosen => exact owner ▸ possible _ chosen
    · exact (gap (receipt.trans title.symm)).elim
  · intro s
    unfold outcome
    split
    · exact stable.trans title
    · exact title
  · exact fun s path => ⟨.advance path (.withdraw _),gap⟩

/-! §§81–86，初印本86–90页，回接 §§40、50–54、71、79。甲公然取占，
在相互承认下让给乙，尚未交付。保留两个权利根据的先后，避免把裸的
占有直接当作有权原。这里考察双方尚各据一项理由主张权利的可能，
不从资料冲突中推断当事人是否善意。 -/
def HistoryOfClaim (a b : A) (x : X) (k : Holding A) :=
  ∃ (h : Holding A) (d : Pact A) (ack : A → A → Prop),
    Acquisition ⟨none,none⟩ ⟨a,some x⟩ x True h ∧
    d.seller = a ∧ d.buyer = b ∧ Settled ack h d k

theorem two_grounds {a b : A} (two : a ≠ b) (x : X) :
    ∃ k, HistoryOfClaim a b x k ∧ k.hands = some a ∧ k.title = some b ∧
      Claim k a ∧ Claim k b ∧ ¬ Resolves k (Claim k) := by
  let d : Pact A := ⟨a,b,fun _ => True,True,True⟩
  let h : Holding A := ⟨some a,some a⟩
  obtain ⟨took,owns,_⟩ := initial_acquisition ⟨none,none⟩ (⟨a,none⟩ : Will A X) x rfl trivial
  have ok : Valid h d := ⟨owns,⟨trivial,trivial,trivial⟩,trivial⟩
  have tr := Transfer.contract ok
  exact ⟨_,⟨h,d,fun _ _ => True,took,rfl,rfl,⟨ok,trivial,trivial⟩,tr⟩,
    rfl,rfl,competing_grounds tr rfl two⟩

-- 连所有主张人的名单也不能代替理由的审查。交换取占和受让两人的
-- 位置，名单逐项相同，所有者不同。只要保留有效转移的方向便能区别。
theorem parties_alone_inconclusive {a b : A} (two : a ≠ b) (x : X) :
    ∃ h k, HistoryOfClaim a b x h ∧ HistoryOfClaim b a x k ∧
      Claim h = Claim k ∧ h.title ≠ k.title ∧
      ¬ Expresses (Claim : Holding A → A → Prop) (fun s => s.title = some b) := by
  obtain ⟨h,one,ha,hb,_⟩ := two_grounds two x
  obtain ⟨k,other,kb,ka,_⟩ := two_grounds (Ne.symm two) x
  have same : Claim h = Claim k := by
    funext i
    apply propext
    simp only [Claim,ha,hb,ka,kb,or_comm]
  have different : h.title ≠ k.title :=
    fun e => two (Option.some.inj (ka.symm.trans (e.symm.trans hb)))
  exact ⟨h,k,one,other,same,different,
    lost_distinction (p := fun s => s.title = some b) same hb (fun e => different (hb.trans e.symm))⟩

/-! §§87–89，第90–91页。即使对这一个对象的表示及出价一致，仍须分辨
它是否属于让与人、所称的价值是否相符。沿用单物的旧 Valid。后者没有
估值字段，所以通过它不保证关于价值的陈述是真的。 -/
theorem two_defects {d : Pact A} (yes : Agreed d) (free : d.alienable)
    (diff : d.seller ≠ d.buyer) (v : Nat) :
    let own : Holding A := ⟨some d.seller,some d.seller⟩
    let other : Holding A := ⟨some d.buyer,some d.seller⟩
    own.hands = other.hands ∧ Transfer own d (stipulate own d) ∧
    (¬ ∃ k, Transfer other d k) ∧
    ¬ Expresses (fun s : Holding A × Nat => (s.1,d,v)) (fun s => Valid s.1 d ∧ s.2 = v) := by
  intro own other
  have ok : Valid own d := ⟨rfl,yes,free⟩
  exact ⟨rfl,.contract ok,(apparent_title (h := other) yes rfl (Ne.symm diff)).2,
    lost_distinction (s := fun s : Holding A × Nat => (s.1,d,v))
      (p := fun s => Valid s.1 d ∧ s.2 = v) (a := (own,v)) (b := (own,v+1))
      rfl ⟨ok,rfl⟩ (fun h => Nat.succ_ne_self _ h.2)⟩

/-! §§90–92，第91–92页，参 §§5、7、48。形式上的撤回和重新决定与
从外部处境中恢复原有行动能力分开。前者始终可行，后者在本例中失败。
这里不从可撤回一个决断推出受强制者自愿承受其处境。 -/
theorem withdrawal_and_action (a : A) (x : X) :
    let w : Will A X := ⟨a,some x⟩
    let canSet := fun (_ : A) (_ : X) => True
    let act := fun (s : Bool) (_ : X) => s = true
    Develops (Volition canSet) w (abstractFrom w) ∧
    Develops (Volition canSet) (abstractFrom w) w ∧
    (∀ y, ¬ act false y) ∧
    ¬ Expresses (fun _ : Bool => w) (fun s => act s x) := by
  intro w canSet act
  exact ⟨.advance .start (.withdraw _),.advance .start (.posit a x trivial),
    bodily_condition (can := act) (embodied := fun s => s = true)
      (intent := fun _ : Bool => w) (before := true) (after := false) (x := x)
      (fun _ _ h => h) rfl (by decide) rfl⟩

-- §§79、93–94。未履行时权原与占有已经分离。任何达到交付结果的
-- 有限程序至少要有一步实际改变占有。不指定这一步是否出于强制。
theorem external_step {h k : Holding A} {d : Pact A} {ack : A → A → Prop}
    (done : Settled ack h d k) (held : h.hands = some d.seller)
    (diff : d.seller ≠ d.buyer) {step : Holding A → Holding A → Prop}
    {z : Holding A} (run : Develops step k z) (received : z.hands = some d.buyer) :
    ∃ u v, Develops step k u ∧ step u v ∧ u.hands ≠ v.hands ∧ Develops step v z := by
  obtain ⟨title,gap,_⟩ := title_before_delivery done.2 held diff
  have change : k.hands ≠ z.hands := fun eq => gap (eq.trans (received.trans title.symm))
  clear received
  induction run with
  | start => exact (change rfl).elim
  | @advance u v path last ih =>
    by_cases same : u.hands = v.hands
    · obtain ⟨i,j,early,act,changed,rest⟩ := ih (fun e => change (e.trans same))
      exact ⟨i,j,early,act,changed,.advance rest last⟩
    · exact ⟨u,v,path,last,same,.start⟩

/-! §§81–82、93–94、97–98，第86–88、92–96页。针对单纯占有的改变，
在保留权原且最终占有须符合权原的条件下，结果唯一。该结果可能只
是第一次完成给付，未必回到事发前的状态。未说明谁有实施恢复的权力。 -/
theorem adjustment_or_return (h : Holding A) (a : A) :
    (∀ k, k.title = (dispossess h a).title → k.hands = k.title →
      k = deliver (dispossess h a)) ∧
    (deliver (dispossess h a) = h ↔ h.hands = h.title) := by
  constructor
  · rintro ⟨t,o⟩ title hands
    change t = h.title at title
    change o = t at hands
    subst o t
    rfl
  · exact ⟨fun eq => (congrArg Holding.hands eq).symm,civil_repair h a⟩

-- §§95–96。对于同一物，两项判断都排除甲的特定主张。一项仍使甲有
-- 可能取得另一物，另一项在本模型的所有分配中一概排除甲。此处只给
-- 权利能力一个可检验的必要条件，拒绝一次主张不能决定这一条件。
def CanHold (permitted : (X → Option A) → Prop) (a : A) :=
  ∃ f, permitted f ∧ ∃ x, f x = some a

theorem denial_and_capacity {a b : A} (diff : a ≠ b) :
    ∃ narrow wide : (Bool → Option A) → Prop,
      (∀ f, narrow f → f false ≠ some a) ∧ (∀ f, wide f → f false ≠ some a) ∧
      CanHold narrow a ∧ ¬ CanHold wide a ∧ CanHold wide b := by
  refine ⟨fun f => f false = some b,fun f => ∀ i, f i = some b,
    fun f e h => diff (Option.some.inj (h.symm.trans e)),
    fun f e h => diff (Option.some.inj (h.symm.trans (e false))),
    ⟨fun i => if i then some a else some b,rfl,true,rfl⟩,?_,
    ⟨fun _ => some b,fun _ => rfl,true,rfl⟩⟩
  rintro ⟨f,all,i,mine⟩
  exact diff (Option.some.inj (mine.symm.trans (all i)))

/-! §§63、77、98。所毁之物不复存在。同类量的顺序在两种尺度下相同，
替代物是否足值仍会变化。这里赋两类物以不同权重，不从可计价推出
一切损失都有等值替代品。 -/
theorem value_replacement :
    let destroyed := (true,1)
    let stock := fun x : Bool × Nat => x = (false,2)
    (¬ stock destroyed) ∧
    (∀ p k m n, m ≤ n → Scale p (k,m) ≤ Scale p (k,n)) ∧
    (∃ x, stock x ∧ Scale true x = Scale true destroyed) ∧
    ¬ ∃ x, stock x ∧ Scale false x = Scale false destroyed := by
  intro destroyed stock
  refine ⟨by decide,comparison_needs_scale.1,⟨_,rfl,by decide⟩,?_⟩
  rintro ⟨_,rfl,eq⟩
  exact (by decide : Scale false (false,2) ≠ Scale false (true,1)) eq

/-! §§99–100。设两种处置的预防效果完全一样，只问承受者是否做过
该行为。效果不能挑出负责者。这是按本人的行为归责的必要检验，
不表明对做过该行为的人施加某项处分就正当。 -/
theorem effects_and_attribution {effect : A → X} {actor other : A}
    (different : actor ≠ other) (same : effect actor = effect other) :
    ¬ Expresses effect (fun i => i = actor) ∧
    ¬ ∃ choose : X → A, ∀ i, choose (effect i) = i := by
  refine ⟨lost_distinction (p := fun i => i = actor) same rfl (Ne.symm different),?_⟩
  rintro ⟨choose,correct⟩
  exact different ((correct actor).symm.trans ((congrArg choose same).trans (correct other)))

/-! §100。把行为中所立的法则暂读成一条经互换人名仍适用的关系。
这项补设能把行为人也置于对象位置，却决定不了法则的全部适用范围。
更未证明行为人本人承认这种法则或特定刑罚。 -/
def NameIndependent [DecidableEq A] (law : A → A → Prop) :=
  ∀ a b i j, law i j → law (Exchange a b i) (Exchange a b j)

theorem inverse_application [DecidableEq A] {a b : A} (diff : a ≠ b) :
    (∀ law : A → A → Prop, NameIndependent law → law a b → law b a) ∧
    (∃ r s : A → A → Prop, NameIndependent r ∧ NameIndependent s ∧
      r a b ∧ s a b ∧ ¬ r a a ∧ s a a) := by
  constructor
  · intro law rename act
    simpa [Exchange,Ne.symm diff] using rename a b a b act
  · refine ⟨fun i j => i ≠ j,fun _ _ => True,?_,fun _ _ _ _ _ => trivial,
      diff,trivial,fun h => h rfl,trivial⟩
    intro u v i j different equal
    have twice : ∀ z, Exchange u v (Exchange u v z) = z := by
      intro z
      unfold Exchange
      split <;> split <;> simp_all
    exact different ((twice i).symm.trans ((congrArg (Exchange u v) equal).trans (twice j)))

-- §101附释。用离散尺度检验“逼近”能否确定唯一结果。可选量限于非负偶数。
-- 任意正奇数都有两个不同的最近项，连采取最近项的补设也不能唯一选定。
def distance (x y : Nat) := (x - y) + (y - x)

theorem two_best_approximations (n : Nat) :
    let target := 2*n + 1
    (∀ i, 2*i ≠ target) ∧ 2*n ≠ 2*(n+1) ∧
      ∀ i, distance target (2*n) ≤ distance target (2*i) ∧
        distance target (2*(n+1)) ≤ distance target (2*i) := by
  intro target
  unfold distance
  refine ⟨fun i => ?_,?_,fun i => ?_⟩ <;> omega

-- §§102–103。旧结论只说每一轮都有侵害主张。两方的位置互换
-- 两次就返回原状，故若只按双方位置评价，不可能每次报复都严格减少未结事项。
theorem retaliation_cycle {a b : A} (diff : a ≠ b)
    {injury : A → A → Prop} (first : injury a b)
    (recurs : ∀ i j, injury i j → injury j i) :
    (∀ n, injury (grievance (a,b) n).1 (grievance (a,b) n).2) ∧
    (∀ n, grievance (a,b) (n+2) = grievance (a,b) n) ∧
    grievance (a,b) 0 ≠ grievance (a,b) 1 ∧
    ¬ ∃ rank : A × A → Nat, ∀ n, rank (grievance (a,b) (n+1)) < rank (grievance (a,b) n) := by
  refine ⟨repeated_revenge first recurs,fun _ => rfl,
    fun eq => diff (congrArg Prod.fst eq),?_⟩
  rintro ⟨rank,lower⟩
  exact Nat.lt_irrefl _ (Nat.lt_trans (lower 1) (lower 0))

/-! §§103–104，第102–104页，回读 §§7、21、35。把“使自己的人格成为
对象”暂写成可对自己的人格作一项决断，与在个案中恢复某人权原区别。
两种可设定范围在每项恢复行动上完全相同，连从撤回到重作这项决断
的历程也都有。只观察此类决断仍不能确认前一种能力。 -/
inductive Aim (A : Type) where
  | restore (owner : A)
  | personality (person : A)

def Available (can : A → Aim A → Prop) (i : A) (x : Aim A) :=
  Develops (Volition can) ⟨i,none⟩ ⟨i,some x⟩

theorem judgment_and_self_relation (a : A) :
    ∃ broad narrow : A → Aim A → Prop,
      (∀ i j, Available broad i (.restore j) ∧ Available narrow i (.restore j)) ∧
      Available broad a (.personality a) ∧ ¬ Available narrow a (.personality a) ∧
      ¬ Expresses (fun rule : A → Aim A → Prop => fun i j => Available rule i (.restore j))
        (fun rule => Available rule a (.personality a)) := by
  let broad := fun (_ : A) (_ : Aim A) => True
  let narrow := fun (_ : A) (x : Aim A) => ∃ j, x = Aim.restore j
  have both : ∀ i j, Available broad i (.restore j) ∧ Available narrow i (.restore j) :=
    fun i j => ⟨.advance .start (.posit i _ trivial),.advance .start (.posit i _ ⟨j,rfl⟩)⟩
  have pos : Available broad a (.personality a) := .advance .start (.posit a _ trivial)
  have neg : ¬ Available narrow a (.personality a) := by
    intro path
    obtain ⟨_,eq⟩ := (free_determinations.mp path).2 _ rfl
    cases eq
  refine ⟨broad,narrow,both,pos,neg,lost_distinction
    (p := fun rule => Available rule a (.personality a)) ?_ pos neg⟩
  funext i j
  exact propext ⟨fun _ => (both i j).2,fun _ => (both i j).1⟩

end PhilosophyLean.RightDevelopment.Wrong

namespace PhilosophyLean.Spirit.InvertedWorld

open PhilosophyLean.Spirit.Exposition

/-! GW 9，96–97。第二规律不只是保存既有差异，而把同名者的排斥和
异名者的结合写成同一个变换。布尔反转只检验这两步相互回返的形式；
它不是磁、电或颜色本身，也没有从第一规律推导第二规律。 -/
def opposite (b : Bool) : Bool := !b

def SecondLaw (turn : Bool → Bool) : Prop :=
  ∀ b, turn b = opposite b

theorem same_becomes_unequal (b : Bool) : opposite b ≠ b := by
  cases b <;> decide

theorem unequal_becomes_same (b : Bool) : opposite (opposite b) = b := by
  cases b <;> rfl

theorem second_law_reverses_and_returns {turn : Bool → Bool}
    (law : SecondLaw turn) (b : Bool) :
    turn b ≠ b ∧ turn (turn b) = b := by
  constructor
  · simpa [law b] using same_becomes_unequal b
  · rw [law b, law (opposite b), unequal_becomes_same]

/-! GW 9，97–98。甜/酸、南/北和惩罚/赦免是倒置关系的例子。
单有反转律并不指定哪一侧属于哪一个“世界”。下式给两种相反的世界
标记；它们共享同一个反转律。故把两侧重新实体化为两个独立世界，是
超过这条规律的附加结构。 -/
def CompatiblePresentation (_world : Bool → Bool) (turn : Bool → Bool) : Prop :=
  SecondLaw turn

theorem inversion_does_not_choose_two_worlds :
    ∃ turn : Bool → Bool, ∃ first second : Bool → Bool,
      CompatiblePresentation first turn ∧
      CompatiblePresentation second turn ∧ first ≠ second := by
  refine ⟨opposite, fun _ => false, fun _ => true, ?_, ?_, ?_⟩
  · intro b
    rfl
  · intro b
    rfl
  · intro equal
    have h := congrFun equal false
    exact Bool.noConfusion h

/-! GW 9，98。刑罚的倒置不被写成另一处隐藏着的善行，而是违法活动
在现实惩罚中止息，法律由活动状态回到安静有效。`settle` 只保存这一
程序结构，不对具体刑罚的正当性作判断。 -/
inductive LegalMotion where
  | opposed
  | settled
  deriving DecidableEq

def settle (_ : LegalMotion) : LegalMotion := .settled

theorem punishment_restores_and_ends_its_own_motion (s : LegalMotion) :
    settle s = .settled ∧ settle (settle s) = settle s := by
  constructor <;> rfl

/-! GW 9，98–100。内在差异不是两个各自独立的承载者，而是每一端
在同一关系中带着另一端；反转两次回到原项。`InternalDifference` 是
这两项形式条件。它没有证明黑格尔从“同一”取得差异的发生史。 -/
def InternalDifference {X : Type} (turn : X → X) : Prop :=
  (∀ x, turn x ≠ x) ∧ (∀ x, turn (turn x) = x)

theorem bool_internal_difference : InternalDifference opposite := by
  exact ⟨same_becomes_unequal, unequal_becomes_same⟩

/-! GW 9，99–100。若只把同一载体记成 `Unit`，两端的方向便不可恢复。
这检验“简单统一”若同差异相对立，就已成为对立的一侧。 -/
def bareUnity (_ : Bool) : Unit := ()

theorem bare_unity_loses_which_opposite :
    ¬ Expresses bareUnity (fun b : Bool => b = true) := by
  exact lost_distinction (s := bareUnity)
    (p := fun b : Bool => b = true)
    (a := true) (b := false) rfl rfl (by decide)

/-! GW 9，100–101。分裂与复归在反转模型中是同一运动的两个读法；
从任一端出发，一步到另一端，两步回到原端。 -/
theorem division_and_return_are_one_cycle (b : Bool) :
    opposite b ≠ b ∧ opposite (opposite b) = b :=
  ⟨same_becomes_unequal b, unequal_becomes_same b⟩

/-! GW 9，101–102。解释活动虽然反复设定和取消差异，知性仍可能只把
正负、电、距离等当作对象，而不把自己的运动当作对象。给同一反转结构
配上两个不同的“知悉”标记，说明结构本身尚未决定这项反思。 -/
def ReflectiveReading (_aware : Bool) (turn : Bool → Bool) : Prop :=
  SecondLaw turn

theorem internal_difference_does_not_yet_give_reflection :
    ReflectiveReading false opposite ∧
    ReflectiveReading true opposite ∧ false ≠ true := by
  exact ⟨fun _ => rfl, fun _ => rfl, by decide⟩

/-! GW 9，102–103。章末把“区分而不分离”转写为自我意识的形式。
同一主体的两个位置可以有不同标记，却在主体投影下相同。这里只重建
该描述；从知性的规律意识到这种主体投影的必然过渡仍未给出。 -/
structure SelfPosition where
  pole : Bool

def subject (_ : SelfPosition) : Unit := ()

theorem distinguished_positions_same_subject :
    ∃ a b : SelfPosition,
      a ≠ b ∧ subject a = subject b := by
  refine ⟨⟨false⟩, ⟨true⟩, ?_, rfl⟩
  intro equal
  have h := congrArg SelfPosition.pole equal
  exact Bool.noConfusion h

end PhilosophyLean.Spirit.InvertedWorld

namespace PhilosophyLean.RightDevelopment.Morality

open PhilosophyLean.Spirit
open PhilosophyLean.RightDevelopment.Wrong
open PhilosophyLean.RightDevelopment.Contract
open PhilosophyLean.RightDevelopment.Personality
open PhilosophyLean.RightDevelopment.Execution

variable {A X Y W M : Type}

/-! 题名页署 1821 的初印本。§§105–108，第105–107页。回读 §§21、75、
81、86、89、103–104。先限定在一物的归属。把 §104 的自我关系沿用为
本人能将自己的人格作为决断对象。另要求同一判断办法在每个案件中
都按权原给出裁决，且每项肯定裁决都能成为本人的决断。两项是解释
所加的检验，仍弱于以普遍者本身为目的，更不把读到权原等同于承认法。 -/
def Adjudicable (can : A → Aim A → Prop) (i : A) (view : Holding A → Y) :=
  Available can i (.personality i) ∧
    ∃ judge : Y → A → Prop, ∀ h b,
      (judge (view h) b ↔ h.title = some b) ∧
      (judge (view h) b → Available can i (.restore b))

theorem adjudication_conditions (can : A → Aim A → Prop) (i : A)
    (view : Holding A → Y) :
    Adjudicable can i view ↔ Available can i (.personality i) ∧
      (∀ b, Available can i (.restore b)) ∧
      ∀ h k, view h = view k → h.title = k.title := by
  constructor
  · rintro ⟨self,judge,ok⟩
    have exactOwner : ∀ h k, view h = view k → ∀ b, h.title = some b → k.title = some b := by
      intro h k same b own
      apply (ok k b).1.mp
      rw [← same]
      exact (ok h b).1.mpr own
    refine ⟨self,fun b => (ok ⟨some b,none⟩ b).2 ((ok _ _).1.mpr rfl),?_⟩
    intro h k eq
    cases e : h.title with
    | some b => exact (exactOwner h k eq b e).symm
    | none =>
      cases f : k.title with
      | none => rfl
      | some b => exact e.symm.trans (exactOwner k h eq.symm b f)
  · rintro ⟨self,canRestore,info⟩
    refine ⟨self,fun v b => ∃ h, view h = v ∧ h.title = some b,?_⟩
    intro h b
    exact ⟨⟨fun ⟨k,eq,has⟩ => (info h k eq.symm).trans has,
      fun has => ⟨h,rfl,has⟩⟩,fun _ => canRestore b⟩

-- §86 的争讼例。两个失败各自成立。主体的范围再广也不能让主张名单
-- 补足信息。把权原直接给他也不能从所有个案裁决推出自我关系。
theorem two_limits {a b : A} (diff : a ≠ b) (x : X) :
    ∃ u v : A → Aim A → Prop, (∀ j, Available v a (.restore j)) ∧
      Adjudicable u a Holding.title ∧ ¬ Adjudicable v a Holding.title ∧
      ¬ Adjudicable u a Claim := by
  obtain ⟨u,v,both,self,no,_⟩ := judgment_and_self_relation a
  obtain ⟨h,k,_,_,same,ne,_⟩ := parties_alone_inconclusive diff x
  exact ⟨u,v,fun j => (both a j).2,(adjudication_conditions _ _ _).mpr
    ⟨self,fun j => (both a j).1,fun _ _ e => e⟩,fun trial => no trial.1,
    fun trial => ne (((adjudication_conditions _ _ _).mp trial).2.2 h k same)⟩

/-! §§109–110，第107–108页。回接 §§8–9。原有执行关系固定同一张
目标清单。增列历史记录 h，记录行动者通过手段达到该目的，与只读出
终局是否符合清单区分。知道它出自自己这项要求，此处仅检验能否区分
两种来历。发生过的事件能否被行动者本人所知还待 §117。 -/
def DoneBy (use : A → List X → W → M → W → Prop) (holds : W → X → Prop)
    (a : A) (g : List X) (w : W) (h : History W) : Prop :=
  ∃ u m, u ∈ h.earlier ∧ use a g w m u ∧ Develops (Act use a g) u h.result ∧
    Meets holds g h.result

theorem purpose_and_origin {can : A → List X → Prop}
    {use : A → List X → W → M → W → Prop} {holds : W → X → Prop}
    {a : A} {g : List X} {w : W}
    (decision : Develops (Volition can) ⟨a,none⟩ ⟨a,some g⟩)
    (openTask : ¬ Meets holds g w)
    (means : ∀ goal, can a goal → ∀ u x, x ∈ goal →
      ∃ v, Act use a goal u v ∧ holds v x ∧ ∀ y, y ∈ goal → holds u y → holds v y) :
    (∃ h, DoneBy use holds a g w h ∧ Meets holds g h.result) ∧
    ¬ Expresses History.result (DoneBy use holds a g w) := by
  obtain ⟨m,u,v,first,rest,hit⟩ := subjective_to_objective decision openTask means
  have done : DoneBy use holds a g w ⟨[u],v⟩ :=
    ⟨u,m,.head _,first,rest,hit⟩
  refine ⟨⟨_,done,hit⟩,lost_distinction (a := ⟨[u],v⟩) (b := ⟨[],v⟩) rfl done ?_⟩
  rintro ⟨_,_,mem,_⟩
  cases mem

/-! §§111–113，第108–111页。§112 附释的三义。以让渡活动检验前两义
和合意的限度。按 §75 的限制，即使每个人都同意且实际交付，连能否
让渡也还有待审查。只比较§67两项服务。勿把普遍主体性解成人人签字。 -/
theorem delivery_and_approval {a b : A} {ack : A → A → Prop}
    (recognition : Mutual ack a b) :
    let h : Holding A := ⟨some a,some a⟩
    ∃ u v : Bool → Prop, (∃ k, Settled ack h (service a b u) k) ∧
      (∃ k, Settled ack h (service a b v) k) ∧
      let d := service a b (fun t => u t ∨ v t)
      let seen := dispossess h b
      (∀ i, d.consents i) ∧ seen.hands = some b ∧
      ¬ ∃ k, Transfer h d k ∧ (deliver k).hands = seen.hands := by
  intro h
  obtain ⟨u,v,l,r,all,_,no⟩ := unanimity_and_scope recognition
  exact ⟨u,v,l,r,all,rfl,fun ⟨k,t,_⟩ => no ⟨k,t⟩⟩

-- 从 §38 的禁止到 §113 的积极关系。合约已成立，§81 的让与人
-- 仍能撤回交付的决断。取对方实际取得占有为此例中的积极目的。
-- 所有决断都满足只管权原的消极限制，只有一部分使人得到物。
theorem abstention_and_performance {h k : Holding A} {d : Pact A}
    {ack : A → A → Prop} (done : Settled ack h d k) (held : h.hands = some d.seller)
    (diff : d.seller ≠ d.buyer) (can : A → Bool → Prop) (able : can d.seller true) :
    let acts := fun s => Develops (Volition can) ⟨d.seller,none⟩ s
    let respects := fun s => RespectsOthers d.seller (fun _ : Unit => k.title)
      (fun _ => (outcome k s).title) (fun _ => False)
    (∀ s, respects s) ∧ ∃ s, acts s ∧ (outcome k s).hands = some d.buyer ∧
      acts (abstractFrom s) ∧ (outcome k (abstractFrom s)).hands ≠ some d.buyer := by
  intro acts respects
  obtain ⟨reach,secure,revocable⟩ := compliance_after_stipulation done held diff can
  obtain ⟨s,path,got⟩ := reach.mpr able
  obtain ⟨back,missing⟩ := revocable s path
  have owner := (title_before_delivery done.2 held diff).1
  exact ⟨fun t _ _ eq _ _ => ((secure t).trans owner.symm).trans eq,
    s,path,got,back,fun eq => missing (eq.trans (secure _).symm)⟩

/-! §§115–117，第112–113页。§115 的抽象 Schuld 可说到每个有贡献的
条件。用一组共同必要的条件作例，不从中选定意志主体。§116 物致损
的负担另论。以可支配或可留意的方面的包含次序读“较多或较少”，
不用它定赔偿量，也不把所有者本人列为直接行事者。 -/
def Needed (event : (X → Prop) → Prop) (x : X) :=
  event (fun _ => True) ∧ ¬ event (fun y => y ≠ x)

theorem plural_conditions {i j : X} (diff : i ≠ j) :
    ∃ event : (X → Prop) → Prop, (∀ x, Needed event x) ∧
      ¬ ∃ unique, ∀ x, Needed event x → x = unique := by
  let event := fun p : X → Prop => ∀ y, p y
  have all : ∀ x, Needed event x := fun x => ⟨fun _ => trivial,fun h => h x rfl⟩
  exact ⟨event,all,fun ⟨_,only⟩ => diff ((only _ (all i)).trans (only _ (all j)).symm)⟩

def Burden (h : Holding A) (a : A) (control damage : X → Prop) (x : X) :=
  h.title = some a ∧ control x ∧ damage x

theorem liability_for_things {h : Holding A} {a : A} (owns : h.title = some a)
    (u v : X → Prop) :
    (∀ damage x, Burden h a u damage x → Burden h a v damage x) ↔ ∀ x, u x → v x := by
  constructor
  · intro incl x ux
    exact (incl (fun _ => True) x ⟨owns,ux,trivial⟩).2.1
  · rintro incl _ x ⟨owner,ctrl,loss⟩
    exact ⟨owner,incl x ctrl,loss⟩

/-! §§117–118，第113–115页。用一批未被当事人的表象排除的处境刻画
知其前提。真实处境须在内。requires x c 记录把改变 x 按某一描述归给
意志所需的事实。不同的可能处境可以让同一实际结果取得不同描述。
不将“凡事先预见的都该归责”放进定义，仍需 §118 的内在联系。 -/
def FactsKnown (possible : W → Prop) (fact : W → X → Prop) (requires : Y → X → Prop)
    (y : Y) := ∀ w, possible w → ∀ x, requires y x → fact w x

def AsDeed (change intrinsic : Y → Prop) (possible : W → Prop)
    (fact : W → X → Prop) (requires : Y → X → Prop) : Deed Y :=
  ⟨change,intrinsic,FactsKnown possible fact requires⟩

theorem what_was_known {change intrinsic : Y → Prop} {possible : W → Prop}
    {fact : W → X → Prop} {requires : Y → X → Prop} {w : W} (actual : possible w)
    {y : Y} (occurs : change y) (own : intrinsic y) :
    (Imputed (AsDeed change intrinsic possible fact requires) y →
      ∀ x, requires y x → fact w x) ∧
    (¬ Imputed (AsDeed change intrinsic possible fact requires) y ↔
      ∃ v x, possible v ∧ requires y x ∧ ¬ fact v x) := by
  refine ⟨fun attributed => attributed.2.2 w actual, ?_⟩
  constructor
  · intro no
    apply Classical.byContradiction
    intro none
    exact no ⟨occurs,own,fun v hv x hx =>
      Classical.byContradiction fun missing => none ⟨v,x,hv,hx,missing⟩⟩
  · rintro ⟨v,x,hv,hx,missing⟩ h
    exact missing (h.2.2 v hv x hx)

-- §89 与 §117。出让人有权与否不见于物在谁手上。把真实的权原
-- 连同占有纳入受让人所知的范围，才会排除这里的另一种处境。
theorem circumstances_of_purchase {d : Pact A} (yes : Agreed d) (free : d.alienable)
    (diff : d.seller ≠ d.buyer) :
    let h : Holding A := ⟨some d.seller,some d.seller⟩
    let fact := fun k (_ : Unit) => ∃ v, Transfer k d v
    let act := fun view : Holding A → Prop =>
      AsDeed (fun _ : Unit => True) (fun _ => True) view fact (fun _ _ => True)
    (∃ v, Transfer h d v) ∧ Imputed (act (fun k => k.title = h.title)) () ∧
      ¬ Imputed (act (fun k => k.hands = h.hands)) () := by
  intro h fact act
  obtain ⟨same,ok,defect,_⟩ := two_defects yes free diff 0
  exact ⟨⟨_,ok⟩,⟨trivial,trivial,fun _ eq _ _ => ⟨_,.contract ⟨eq,yes,free⟩⟩⟩,
    fun attr => defect (attr.2.2 _ same.symm () trivial)⟩

/-! §118及附释。后果的“内在”与“外加”无法仅按时间先后划分。
补设内在展开只能沿 r，外来干预另由 s 给出。凡自起点可经 r 或 s
到达的改变，若非内在展开，则途中一定有一次外来干预越出内在范围。
反向不要求有过干预就不能由行动本身达到。 -/
def Consequences (r s : X → X → Prop) (x : X) (knew : X → Prop) : Deed X :=
  ⟨Develops (fun u v => r u v ∨ s u v) x, Develops r x, knew⟩

theorem external_intervention {r s : X → X → Prop} {x y : X} {knew : X → Prop}
    (occurs : (Consequences r s x knew).changed y)
    (outside : ¬ (Consequences r s x knew).inherent y) :
    ∃ u v, Develops r x u ∧ s u v ∧ ¬ Develops r x v ∧
      Develops (fun a b => r a b ∨ s a b) v y := by
  change Develops (fun a b => r a b ∨ s a b) x y at occurs
  change ¬ Develops r x y at outside
  induction occurs with
  | start => exact (outside .start).elim
  | @advance u v _path step ih =>
    by_cases inside : Develops r x u
    · rcases step with origin | extra
      · exact (outside (.advance inside origin)).elim
      · exact ⟨u,v,inside,extra,outside,.start⟩
    · obtain ⟨a,b,h,k,d,rest⟩ := ih inside
      exact ⟨a,b,h,k,d,.advance rest step⟩

-- 同一切已发生且所知的改变，两种内在联系各自保留一项不可拒认的
-- 直接改变，却对另一项给出相反判定。此处不从“内在”推出“发生”。
theorem consequences_alone :
    ∃ d e : Deed Bool, d.changed = e.changed ∧ d.knew = e.knew ∧
      Imputed d false ∧ Imputed e false ∧ Imputed d true ∧ ¬ Imputed e true ∧
      ¬ Expresses (fun a : Deed Bool => (a.changed,a.knew)) (fun a => Imputed a true) := by
  let d : Deed Bool := ⟨fun _ => True,fun _ => True,fun _ => True⟩
  let e : Deed Bool := ⟨d.changed,fun i => i = false,d.knew⟩
  have yes : Imputed d true := ⟨trivial,trivial,trivial⟩
  have no : ¬ Imputed e true := fun h => nomatch h.2.1
  exact ⟨d,e,rfl,rfl,⟨trivial,trivial,trivial⟩,⟨trivial,rfl,trivial⟩,yes,no,
    lost_distinction (a := d) (b := e) rfl yes no⟩

end PhilosophyLean.RightDevelopment.Morality

namespace PhilosophyLean.RightDevelopment.Intention

open PhilosophyLean.Spirit
open PhilosophyLean.RightDevelopment.Morality
open PhilosophyLean.RightDevelopment.Wrong

variable {X Y A C : Type}

/-! §§119–120，第116–118页。Vorsatz 中一般的一面为 Absicht。
原先的 intentional_kind 假定凡理解某一性质，就知道该性质下全部
已经出现的内在改变。现在只在实际且内在的改变上检验这个假定。
当且仅当认识在同类中不随个别项而变，才可按此强读法归责。
防止以一个过粗的分类或事后所知代替行动者的认识。 -/
def Core (d : Deed X) (x : X) := d.changed x ∧ d.inherent x
def Understood (d : Deed X) (kind : X → Y) (k : Y) :=
  ∃ x, Imputed d x ∧ kind x = k

theorem scope_of_kind (d : Deed X) (kind : X → Y) :
    (∀ y, d.changed y → d.inherent y → Understood d kind (kind y) → d.knew y) ↔
      ∀ x y, Core d x → Core d y → kind x = kind y → (d.knew x ↔ d.knew y) := by
  constructor
  · intro reflect x y hx hy same
    have forward : ∀ u v, Core d u → Core d v → kind u = kind v → d.knew u → d.knew v := by
      intro u v hu hv e knew
      exact (intentional_kind d kind (Understood d kind) reflect e
        ⟨u,⟨hu.1,hu.2,knew⟩,rfl⟩ hv.1 hv.2).2.2
    exact ⟨forward x y hx hy same,forward y x hy hx same.symm⟩
  · rintro all y real own ⟨x,known,e⟩
    exact (all x y ⟨known.1,known.2.1⟩ ⟨real,own⟩ e).mp known.2.2

-- §117 与 §120。凡仍被考虑的处境都有同一行动种类，某项个别前提
-- 却在两者间变动。知道一般性质不意味着已知其下每个细节。
theorem known_kind_variable_detail :
    ∃ (d : Deed Bool) (kind : Bool → Unit), (∀ x, Core d x) ∧
      (∀ k, Understood d kind k) ∧ ¬ Imputed d true ∧
      ¬ (∀ y, d.changed y → d.inherent y → Understood d kind (kind y) → d.knew y) := by
  let d := AsDeed (fun _ : Bool => True) (fun _ => True) (fun _ : Bool => True)
    (fun w x => x = false ∨ w = true) (fun y x => x = y)
  let kind := fun _ : Bool => ()
  have known : Imputed d false :=
    ⟨trivial,trivial,fun _ _ _ e => Or.inl e⟩
  have unknown : ¬ d.knew true := by
    intro h
    rcases h false trivial true rfl with wrong | wrong <;> cases wrong
  have core : ∀ x, Core d x := fun _ => ⟨trivial,trivial⟩
  exact ⟨d,kind,core,fun _ => ⟨false,known,rfl⟩,fun h => unknown h.2.2,
    fun h => unknown (((scope_of_kind d kind).mp h false true (core _) (core _) rfl).mp known.2.2)⟩

/-! §§121–123，第118–119页。若每个有限目的又供下一项意图使用，
证明每个有限次序都可继续。另加严格层次标记才排除循环。
可无限继续并未选出福利作目的。 -/
theorem further_ends {means : X → X → Prop} {x : X}
    (further : ∀ y, Develops means x y → ∃ z, means y z)
    {level : X → Nat} (higher : ∀ y z, means y z → level y < level z) :
    (∀ n : Nat, ∃ y, Develops means x y ∧ level x + n ≤ level y) ∧
      ¬ ∃ bound, ∀ y, Develops means x y → level y ≤ bound := by
  have extend : ∀ n : Nat, ∃ y, Develops means x y ∧ level x + n ≤ level y := by
    intro n
    induction n with
    | zero => exact ⟨x,.start,Nat.le_refl _⟩
    | succ n ih =>
      obtain ⟨y,path,h⟩ := ih
      obtain ⟨z,advance⟩ := further _ path
      exact ⟨z,.advance path advance,Nat.succ_le_of_lt (Nat.lt_of_le_of_lt h (higher _ _ advance))⟩
  refine ⟨extend,?_⟩
  rintro ⟨b,upper⟩
  obtain ⟨y,path,h⟩ := extend (b+1)
  have limit := upper y path
  omega

/-! §124及附释，第119–121页。用“若无名誉回报还会不会做”试读
“唯一目的”，只作必要反事实检验。保留一整系列有回报时所做的事，
让两种取舍仅在撤去回报后有别。以下不是由反事实直接断定内心价值。 -/
def Mercenary (wouldAct : Nat → Bool → Prop) :=
  ∀ t, wouldAct t true → ¬ wouldAct t false

theorem series_and_motive :
    let history := fun p : Nat → Bool → Prop => fun t => p t true
    (∃ p q, (∀ n, history p n ∧ history q n) ∧
       (∀ n, p n false ∧ ¬ q n false)) ∧ ¬ Expresses history Mercenary := by
  intro history
  let p := fun (_ : Nat) (_ : Bool) => True
  let q := fun (_ : Nat) (reward : Bool) => reward = true
  refine ⟨⟨p,q,fun _ => ⟨trivial,rfl⟩,fun _ => ⟨trivial,fun z => nomatch z⟩⟩,?_⟩
  apply lost_distinction (a := q) (b := p)
  · funext t
    exact propext ⟨fun _ => trivial,fun _ => rfl⟩
  · exact fun _ _ h => nomatch h
  · exact fun h => h 0 trivial trivial

/-! §§125–126，第121–123页。把为任意多个别人谋福利和保住他人既有
权原放在一起检验。这里没有国家整体的利益，也没有 §127 的生命危急。
用两种转移结果，固定受益范围，连实际受益也相同。 -/
theorem benefit_and_right {a b : A} (other : b ≠ a)
    (benefit : A → Prop) (x : X) :
    let before := fun _ : X => some b
    let ok := fun after => RespectsOthers a before after (fun _ => False)
    ∃ keep take : X → Option A, ok keep ∧ ¬ ok take ∧
      ¬ Expresses (fun _ : X → Option A => benefit) ok := by
  intro before ok
  let take := fun _ : X => some a
  have yes : ok before := fun _ _ same _ _ => same
  have no : ¬ ok take :=
    (formal_duty (before := before) (after := take) (x := x)
      (consent := fun _ => False) rfl other (fun h => h) rfl).2.2
  exact ⟨before,take,yes,no,lost_distinction (a := before) (b := take) rfl yes no⟩

/-! §127，第123–124页。旧 PropertyDefence 的 lifeAtStake 太简略。
把真实冲突补写成一切能保全生命的可行办法都碰到同一权原。另需
确有保全生命的办法。以 CanHold 作被侵害者仍有权利能力的弱检验，
不把“有限”换算成损失的具体金额。 -/
def Collision (feasible saves respects : C → Prop) :=
  ∀ c, feasible c → saves c → ¬ respects c

def Relief (feasible saves respects limited : C → Prop) (danger : Prop) (c : C) :=
  feasible c ∧ saves c ∧ PropertyDefence (respects c)
    (danger ∧ Collision feasible saves respects) (limited c)

theorem last_resort {feasible saves respects limited : C → Prop} {danger : Prop}
    {c : C} (can : feasible c) (rescue : saves c) (injury : ¬ respects c) :
    Relief feasible saves respects limited danger c ↔ danger ∧ limited c ∧
      ¬ ∃ alternative, feasible alternative ∧ saves alternative ∧ respects alternative := by
  have collision : Collision feasible saves respects ↔
      ¬ ∃ v, feasible v ∧ saves v ∧ respects v :=
    ⟨fun h ⟨v,f,s,r⟩ => h v f s r,fun h v f s r => h ⟨v,f,s,r⟩⟩
  constructor
  · rintro ⟨_,_,ok⟩
    have small := (ok.resolve_left injury).2
    obtain ⟨dangerous,clash⟩ := (necessity_boundary injury small).mp ok
    exact ⟨dangerous,small,collision.mp clash⟩
  · rintro ⟨dangerous,small,sole⟩
    exact ⟨can,rescue,(necessity_boundary injury small).mpr ⟨dangerous,collision.mpr sole⟩⟩

theorem limited_injury {a b : A} (diff : a ≠ b) :
    ∃ u v : (Bool → Option A) → Prop,
      (∀ f, u f → f false ≠ some a) ∧ (∀ f, v f → f false ≠ some a) ∧
      let permitted := fun rule => Relief (fun _ : Unit => True) (fun _ => True)
        (fun _ => False) (fun _ => CanHold rule a) True ()
      permitted u ∧ ¬ permitted v := by
  obtain ⟨u,v,l,r,yes,no,_⟩ := denial_and_capacity diff
  exact ⟨u,v,l,r,⟨trivial,trivial,.inr ⟨⟨trivial,fun _ _ _ h => h⟩,yes⟩⟩,
    fun relief => no ((relief.2.2.resolve_left (fun h => h)).2)⟩

-- §127附释。以同质财产、最低生计与债额的数量作补设。保留至少所需
-- 时，给付的最大量为债额同扣除生计后余量之较小者。若财产不足，
-- 没有一项给付能使债务人仍保有最低生计，包括零给付。
def Collectible (assets need debt paid : Nat) :=
  paid ≤ debt ∧ need + paid ≤ assets

theorem debtor_reserve (assets need debt : Nat) :
    ((∃ paid, Collectible assets need debt paid) ↔ need ≤ assets) ∧
    (need ≤ assets →
      let most := min debt (assets - need)
      Collectible assets need debt most ∧
      (∀ paid, Collectible assets need debt paid → paid ≤ most) ∧
      (most = debt ↔ need + debt ≤ assets)) := by
  unfold Collectible
  constructor
  · exact ⟨fun ⟨_,_,h⟩ => Nat.le_trans (Nat.le_add_right _ _) h,fun h => ⟨0,Nat.zero_le _,h⟩⟩
  · intro h most
    dsimp only [most]
    refine ⟨⟨?_,?_⟩,fun paid ok => ?_,?_⟩ <;> omega

end PhilosophyLean.RightDevelopment.Intention

namespace PhilosophyLean.RightDevelopment.Conscience

open PhilosophyLean.Spirit
open PhilosophyLean.RightDevelopment.Morality
open PhilosophyLean.RightDevelopment.Intention
open PhilosophyLean.RightDevelopment.Wrong
open PhilosophyLean.RightDevelopment.Personality
open PhilosophyLean.RightDevelopment.Contract

variable {A X Y I : Type}

/-! §§128–131，第124–126页。若机械地令两项独立要求都绝对有效，
生活必需额和足额清偿就可能无解。以受限执行给出一个具体替代。
保留生计并尽量清偿的判准取自对 §127 附释的一种解释，不是
从“善”的概念推出。第130节的一般福利也不能等同于这项保留额。 -/
theorem collision_and_priority {assets need debt : Nat} (enough : need ≤ assets)
    (shortage : assets < need + debt) :
    (¬ ∃ paid, Collectible assets need debt paid ∧ paid = debt) ∧
    ∃ maxPay, Collectible assets need debt maxPay ∧ maxPay < debt ∧
      ∀ paid, Collectible assets need debt paid →
        ((∀ other, Collectible assets need debt other → other ≤ paid) ↔ paid = maxPay) := by
  obtain ⟨ok,largest,full⟩ := (debtor_reserve assets need debt).2 enough
  refine ⟨fun ⟨_,ok,rfl⟩ => Nat.not_le_of_gt shortage ok.2,_,ok,
    Nat.lt_of_le_of_ne ok.1 (fun e => Nat.not_le_of_gt shortage (full.mp e)),?_⟩
  intro paid feasible
  exact ⟨fun maxed => Nat.le_antisymm (largest _ feasible) (maxed _ ok),
    fun eq => eq.symm ▸ largest⟩

/-! §132及附释，第126–129页。预读 §§209–212、215、219。
以同一信息既要供本人决断，又要支持公开裁判。以下的许可只指
按权原作出判断，不代表获得公职。判准正确也不等于本人已知此判准。 -/
theorem judgment_and_publicity (i : A) (can : A → Aim A → Prop)
    (view : Holding A → Y) :
    Adjudicable can i view ↔
    Available can i (.personality i) ∧ (∀ b, Available can i (.restore b)) ∧
    PublicTitle view := by
  constructor
  · intro h
    obtain ⟨own,each,_⟩ := (adjudication_conditions _ _ _).mp h
    obtain ⟨_,judge,ok⟩ := h
    exact ⟨own,each,public_adjudication.mp ⟨judge,fun k b => (ok k b).1⟩⟩
  · rintro ⟨own,each,public⟩
    obtain ⟨judge,ok⟩ := public_adjudication.mpr public
    exact ⟨own,judge,fun k b => ⟨ok k b,fun _ => each b⟩⟩

-- 先公布“归当前占有人”，每人也都知道这条公开规则，仍可在有效
-- 合同前后一次判对一次判错。对规则的熟知不能裁定内容是否合理。
theorem familiarity_and_validity {h k : Holding A} {d : Pact A}
    (tr : Transfer h d k) (held : h.hands = some d.seller) (diff : d.seller ≠ d.buyer) :
    ∃ rule : Option A → A → Prop,
      (∀ f b, rule f b ↔ f = some b) ∧
      Resolves h (rule h.hands) ∧ ¬ Resolves k (rule k.hands) ∧
      ¬ Expresses Holding.hands (fun v : Holding A => Resolves v (rule v.hands)) := by
  let rule := fun f (b : A) => f = some b
  have same : k.hands = h.hands := by cases tr; rfl
  have correct : Resolves h (rule h.hands) := by
    cases tr with
    | contract valid =>
      intro a
      dsimp only [rule]
      rw [held,valid.1]
  have incorrect : ¬ Resolves k (rule k.hands) := fun accurate =>
    (title_before_delivery tr held diff).2.1
      ((same.trans held).trans ((accurate _) |>.mp (same.trans held)).symm)
  exact ⟨rule,fun _ _ => Iff.rfl,correct,incorrect,
    lost_distinction (a := h) (b := k) same.symm correct incorrect⟩

/-! §§133–135，第129–132页。在批评形式检验前加强异议。若一项
普遍化的要求真是任意两人都唯一拥有同一物，它本身不可满足。
若行动形式只说“无论谁都不擅改他人的既有权原”，则两种相斥
制度都能满足。后者的欠决定不能扩大为一切形式检验都无所排除。
这里单独提出的检验不代表康德全部论证。 -/
def ForAllActors (before after : X → Option A) :=
  ∀ a, RespectsOthers a before after (fun _ => False)

theorem two_tests {a b : A} (diff : a ≠ b) (x : X) :
    (¬ ∃ f : X → Option A, ∀ i, f x = some i) ∧
    (∃ f : X → Option A, Private f ∧ ForAllActors f f) ∧
    (∃ f : X → Option A, Ownerless f ∧ ForAllActors f f) ∧
    ∀ f g : X → Option A, ForAllActors f g ↔ ∀ y i, f y = some i → g y = some i := by
  obtain ⟨⟨f,p⟩,⟨g,o⟩,_⟩ := law_test_underdetermines a x
  have universal : ∀ v : X → Option A, ForAllActors v v := fun _ _ _ _ e _ _ => e
  refine ⟨fun ⟨_,all⟩ => diff (Option.some.inj ((all a).symm.trans (all b))),
    ⟨f,p,universal _⟩,⟨g,o,universal _⟩,?_⟩
  intro before after
  constructor
  · intro respect y i own
    by_cases ia : i = a
    · exact respect b y i own (fun e => diff (ia.symm.trans e)) (fun e => e)
    · exact respect a y i own ia (fun e => e)
  · exact fun same _ y i own _ _ => same y i own

/-! §§136–139，第132–137页。给主观确信以相当强的解释：面对每一
请求都明确答复，而且每项所承认的内容都可由本人设定。若把它当作
真正良心的充分条件，结论不成立。以 §86 的两个主张作例。 -/
def Endorsable (can : A → Aim A → Prop) (a : A) (j : A → Prop) :=
  ∀ i, j i → Available can a (.restore i)

theorem shared_capacity {a b : A} (diff : a ≠ b) (x : X) :
    ∃ (h : Holding A) (can : A → Aim A → Prop) (u v : A → Prop),
      HistoryOfClaim a b x h ∧ Available can a (.personality a) ∧
      Endorsable can a u ∧ Endorsable can a v ∧
      (∀ j, u j → Claim h j) ∧ (∀ j, v j → Claim h j) ∧
      Resolves h u ∧ ¬ Resolves h v ∧ v a ∧ ¬ u a := by
  obtain ⟨h,hist,_,own,l,_,_⟩ := two_grounds diff x
  obtain ⟨can,_,both,self,_⟩ := judgment_and_self_relation a
  let u := fun j => h.title = some j
  let v := fun j => j = a
  have no : ¬ u a := fun h' => diff (Option.some.inj (h'.symm.trans own))
  exact ⟨h,can,u,v,hist,self,fun j _ => (both a j).1,fun j _ => (both a j).1,
    fun _ h' => .inr h',fun _ e => e.symm ▸ l,fun _ => Iff.rfl,
    fun ok => no ((ok a).mp rfl),rfl,no⟩

/-! §140正文及附释 a、b，第137–140页。取已知的禁止与特定行为
作比较，区别按所知仍选择去做、明知而向别人自称正当、诚实误认。
心中知其不合先用一个明确判断表示，未把这种明白程度当作归责前提。 -/
structure Avowal where
  acts : Prop
  prohibited : Prop
  knowsRule : Prop
  compares : Prop
  praises : Prop

def BadConscience (d : Avowal) := d.acts ∧ d.prohibited ∧ d.knowsRule ∧ d.compares
def Hypocrisy (d : Avowal) := BadConscience d ∧ d.praises

theorem pretense_limits :
    (∀ d, Hypocrisy d → BadConscience d) ∧
    (∃ d, BadConscience d ∧ ¬ Hypocrisy d) ∧
    ¬ Expresses (fun d : Avowal => (d.acts,d.prohibited,d.praises)) Hypocrisy := by
  let openWrong : Avowal := ⟨True,True,True,True,False⟩
  let mask : Avowal := ⟨True,True,True,True,True⟩
  let unclear : Avowal := ⟨True,True,True,False,True⟩
  exact ⟨fun _ h => h.1,⟨openWrong,⟨trivial,trivial,trivial,trivial⟩,fun h => h.2⟩,
    lost_distinction (a := mask) (b := unclear) rfl
      ⟨⟨trivial,trivial,trivial,trivial⟩,trivial⟩ (fun h => h.1.2.2.2)⟩

-- §140 c。容有一个理由就算有根据。给任一主张与其相反项各找一项
-- 可援引的理由，两者都能得到辩护。能给出唯一裁断的确切条件是
-- 至少有一项答复，且没有两项可援引的理由赞成相反答复。
def Defensible (evidence : I → Bool → Prop) (answer : Bool) :=
  ∃ i, evidence i answer

theorem rival_authorities (evidence : I → Bool → Prop) :
    (∃ b, Defensible evidence b ∧ ∀ c, Defensible evidence c → c = b) ↔
      (∃ i b, evidence i b) ∧ ¬ ∃ i j, evidence i true ∧ evidence j false := by
  constructor
  · rintro ⟨b,⟨i,yes⟩,only⟩
    refine ⟨⟨i,b,yes⟩,?_⟩
    rintro ⟨u,v,p,q⟩
    exact Bool.noConfusion ((only _ ⟨u,p⟩).trans (only _ ⟨v,q⟩).symm)
  · rintro ⟨⟨i,b,yes⟩,no⟩
    refine ⟨b,⟨i,yes⟩,?_⟩
    rintro c ⟨j,other⟩
    cases b <;> cases c
    · rfl
    · exact (no ⟨j,i,other,yes⟩).elim
    · exact (no ⟨i,j,yes,other⟩).elim
    · rfl

-- §140 d。把找到正面一项当成充足条件。若每件具体行动都包含这样的
-- 一面，按此条件宣布“善”就不排除任何行动。若另有客观禁止，挑出
-- 一个可辩护方面也不能使这项调整与原来的一概许可等价。
theorem favorable_aspect {aspect : X → Y → Prop} {positive : Y → Prop}
    {forbidden : X → Prop} (each : ∀ x, ∃ y, aspect x y ∧ positive y)
    (limit : ∃ x, forbidden x) :
    let passes := fun x => ∃ y, aspect x y ∧ positive y
    (∀ x, passes x) ∧ ¬ (∀ x, passes x → ¬ forbidden x) ∧
      ∀ restriction : X → Prop, (∀ x, (passes x ∧ restriction x) ↔ restriction x) := by
  intro passes
  obtain ⟨x,no⟩ := limit
  exact ⟨each,fun all => all x (each x) no,fun _ y => ⟨And.right,fun h => ⟨each y,h⟩⟩⟩

-- §140 d 末，第143–145页。与 §127 对读。让同一救命目的保持相同，
-- 只改变是否还有不侵害该物的办法。目的成立不能代替手段条件。
theorem same_end_different_means :
    let available := fun spare (c : Bool) => c = false ∨ spare = true
    let assessment := fun spare => Relief (available spare) (fun _ => True)
      (fun b => b = true) (fun _ => True) True false
    assessment false ∧ ¬ assessment true := by
  intro available assessment
  have iff : ∀ spare, assessment spare ↔ True ∧ True ∧
      ¬ ∃ c, available spare c ∧ True ∧ c = true := fun spare =>
    last_resort (feasible := available spare) (saves := fun _ => True)
      (respects := fun c => c = true) (limited := fun _ => True) (c := false)
      (Or.inl rfl) trivial (by decide)
  refine ⟨(iff false).mpr ⟨trivial,trivial,?_⟩,
    fun h => ((iff true).mp h).2.2 ⟨true,Or.inr rfl,trivial,rfl⟩⟩
  rintro ⟨c,h,_,rfl⟩
  rcases h with e | e <;> cases e

/-! §140 e，第145–149页。把每个人的确信对他所论的行为都看成
唯一裁判。若既要保留每个人的裁断，又要一条独立于人名的共同裁断，
要求恰为逐案相合。即使逐案相合，共同确信仍可能错。 -/
theorem conviction_and_error (a : A) (opinion : A → X → Prop) :
    (∃ standard : X → Prop, ∀ i x, opinion i x ↔ standard x) ↔
      ∀ i j x, opinion i x → opinion j x := by
  constructor
  · rintro ⟨_,h⟩ i j x yes
    exact (h j x).mpr ((h i x).mp yes)
  · intro shared
    exact ⟨opinion a,fun i x => ⟨shared i a x,shared a i x⟩⟩

theorem unanimous_mistake {a b : A} (diff : a ≠ b) (x : X) :
    ∃ (h : Holding A) (opinion : A → A → Prop),
      HistoryOfClaim a b x h ∧
      (∃ common : A → Prop, ∀ i j, opinion i j ↔ common j) ∧
      ∀ i, ¬ Resolves h (opinion i) := by
  obtain ⟨h,way,held,owner,_⟩ := two_grounds diff x
  let opinion := fun (_ : A) j => h.hands = some j
  exact ⟨h,opinion,way,(conviction_and_error a opinion).mpr (fun _ _ _ p => p),
    fun i valid => diff (Option.some.inj (((valid a).mp held).symm.trans owner))⟩

-- §140 f，第149–153页。若主体声称任何决断均可自行撤回并另作相反
-- 决断，则没有一项既始终约束其后续选择又能排除其中一个可选项的
-- 规则。区分做得到和自认有权做。只有另行把一切可做当成许可才有
-- 这个归谬。它不否定 §§5–7 的形式撤回能力。
theorem reversal_and_authority {can : A → X → Prop} {a : A} {x y : X}
    (possible : can a y) (rule : X → Prop) (excluded : ¬ rule y) :
    let start : Will A X := ⟨a,some x⟩
    (∃ w, Develops (Volition can) start w ∧ w.content = some y) ∧
      ¬ ∀ w, Develops (Volition can) start w → ∀ z, w.content = some z → rule z := by
  intro start
  have path : Develops (Volition can) start ⟨a,some y⟩ :=
    .advance (.advance .start (.withdraw _)) (.posit _ _ possible)
  exact ⟨⟨_,path,rfl⟩,fun all => excluded (all _ path y rfl)⟩

/-! §141，第153–155页。给定双方能提出的具体规定。把“未规定”先
弱读成各自不排除任何内容。即使同时要求善与良心，也不能从同样
的空缺选出唯一解。反向检验一种较强读法：同一内容需由主观意志
实际执行，执行中又能独立判断其正当归属，见下条。 -/
theorem empty_agreement {a b : A} (diff : a ≠ b) :
    ∃ good certainty : A → Prop, (∀ i, good i ↔ certainty i) ∧
      good a ∧ certainty a ∧ good b ∧ certainty b ∧
      ¬ ∃ only, ∀ i, good i → certainty i → i = only :=
  ⟨fun _ => True,fun _ => True,fun _ => Iff.rfl,trivial,trivial,trivial,trivial,
    fun ⟨_,unique⟩ => diff ((unique a trivial trivial).trans (unique b trivial trivial).symm)⟩

-- 所知与权原在每件事上一致，且每一项正当内容都能实现。若有两件
-- 终局占有相同而权原不同的事，只据占有就不能识别所有已实现内容。
-- 权原是对“善”的局部替身，不是伦理的完整概念。
theorem realized_and_public {act : Holding A → Deed A} {view : Holding A → Y}
    (rightlyKnown : ∀ h b, (act h).knew b ↔ h.title = some b)
    (enacted : ∀ h b, h.title = some b → (act h).changed b ∧ (act h).inherent b) :
    (∀ b, Expresses view (fun h => Imputed (act h) b)) ↔ Adjudicates view := by
  have completed : ∀ h, Realised (act h) (fun b => h.title = some b) :=
    fun h => (practice_required (rightlyKnown h)).mpr (enacted h)
  rw [public_adjudication]
  constructor
  · intro all b
    obtain ⟨read,correct⟩ := all b
    exact ⟨read,fun h => (correct h).trans (completed h b)⟩
  · intro all b
    obtain ⟨read,correct⟩ := all b
    exact ⟨read,fun h => (correct h).trans (completed h b).symm⟩

end PhilosophyLean.RightDevelopment.Conscience

namespace PhilosophyLean.Spirit.SelfConsciousness

variable {A O : Type}

/-! Hegel, *Phänomenologie des Geistes*, GW 9, pp. 103–116.

The reconstruction separates what the text attributes to consciousness from what is
available only “for us.”  In particular, the existence of another self-consciousness
does not yet supply recognition.  Reciprocity, survival through negation, and the
servant's fear/service/formative labour are represented as explicit premises.
-/

/-- IV, ¶167, GW 9, 104. Hegel describes what is missing if the I merely distinguishes itself
from itself. Its difference vanishes as soon as it arises. He invokes the movement of return
from otherness to explain why a difference must also be there for consciousness. -/
theorem returnFromOtherness :
    ∀ (S D : Type) (selfAware returns : S → Prop) (distinguishes subsists : S → D → Prop) (s : S),
      (∀ (x : S), (selfAware x) → (returns x)) → (∀ (x : S), (returns x) → (∃ (d : D),
      (distinguishes x d) ∧ (subsists x d))) → (∀ (d : D), (distinguishes s d) → ¬subsists s d) →
      ¬returns s ∧ ¬selfAware s := by
  intro S D selfAware returns distinguishes subsists s movement needs vanishes
  have noReturn : ¬returns s := by
    intro h
    obtain ⟨d,diff,there⟩ := needs s h
    exact vanishes d diff there
  exact ⟨noReturn,fun h => noReturn (movement s h)⟩

/-- IV, ¶167, GW 9, 103–104. Hegel names the being of what is meant, the singularity and
universality of perception, and the empty inner of understanding. They persist in self-
consciousness as its own distinctions. The change concerns their status for consciousness. -/
theorem preservedAsMoments :
    ∀ (D : Type) (earlier retained moment essential : D → Prop), (∀ (d : D), (earlier d) →
      (retained d)) → (∀ (d : D), (earlier d) → (retained d) → (moment d)) → (∀ (d : D), (moment
      d) → ¬essential d) → (∀ (d : D), (earlier d) → (retained d) ∧ ¬essential d) := by
  intro D earlier retained moment essential keep status change d old
  have present := keep d old
  exact ⟨present,change d (status d old present)⟩

/-- IV, ¶¶167–168, GW 9, 104–105. At the end of paragraph 167 the first object is contrasted
with the self as essence. Paragraph 168 follows that first object. Its reflection into itself
is initially for us. The subject will experience its independence in satisfaction. -/
theorem objectOfDesireIsLiving :
    ∀ (A O : Type) (immediate negativeFor : A → O → Prop) (reflects living independent : O → Prop)
      (a : A), (∃ (o : O), (immediate a o)) → (∀ (o : O), (immediate a o) → (negativeFor a o) ∧
      (reflects o)) → (∀ (o : O), (reflects o) → (living o)) → (∀ (o : O), (living o) →
      (independent o)) → (∃ (o : O), (immediate a o) ∧ (negativeFor a o) ∧ (living o) ∧
      (independent o)) := by
  intro A O immediate negativeFor reflects living independent a givenObject account life stands
  obtain ⟨o,here⟩ := givenObject
  obtain ⟨marked,reflected⟩ := account o here
  have alive := life o reflected
  exact ⟨o,here,marked,alive,stands o alive⟩

/-- IV, ¶¶169–172, GW 9, 105–107. The individual sustains itself by consuming what it
excludes. It thereby removes the opposition through which it was for itself. Hegel's further
step is that dissolution is itself a differentiation of the living substance. Both claims
concern one life-process. -/
theorem lifeArticulatesItself :
    ∀ (P F : Type) (maintains consumesOther dissolves takesShape : P → F → Prop) (divides : P →
      Prop) (p : P), (∃ (f : F), (maintains p f)) → (∀ (f : F), (maintains p f) → (consumesOther p
      f)) → (∀ (f : F), (consumesOther p f) → (dissolves p f)) → (∀ (f : F), (dissolves p f) →
      (divides p)) → (∀ (q : P), (divides q) → (∃ (g : F), (takesShape q g))) → (∃ (f g : F),
      (maintains p f) ∧ (dissolves p f) ∧ (takesShape p g)) := by
  intro P F maintains consumesOther dissolves takesShape divides p kept use endOpp divide form
  obtain ⟨f,here⟩ := kept
  have dissolved := endOpp f (use f here)
  obtain ⟨g,shaped⟩ := form p (divide f dissolved)
  exact ⟨f,g,here,dissolved,shaped⟩

/-- ¶¶174–175. Satisfaction depends on the object it cancels. -/
def Satisfaction (present cancelled : O → Prop) :=
  ∃ o, present o ∧ cancelled o

theorem desire_depends_on_its_object (present cancelled : O → Prop)
    (through : ∀ o, cancelled o → present o) :
    Satisfaction present cancelled ↔ ∃ o, cancelled o :=
  ⟨fun ⟨x,_,h⟩ => ⟨x,h⟩, fun ⟨x,h⟩ => ⟨x,through x h,h⟩⟩

/-- ¶175. Both the object and desire recur. No identity of tokens is assumed. -/
theorem independent_object_regenerates {present cancelled later : O → Prop}
    (desire : Prop) (s : Satisfaction present cancelled)
    (renew : ∀ o, cancelled o → desire ∧ ∃ y, later y) :
    desire ∧ ∃ x y, present x ∧ cancelled x ∧ later y := by
  obtain ⟨x,h,c⟩ := s
  obtain ⟨d,y,hy⟩ := renew x c
  exact ⟨d,x,y,h,c,hy⟩

/-- IV, ¶176, GW 9, 108. Hegel grants that even a merely living shape cancels its independence
in the life-process. What ceases with the difference is the shape as this independent shape.
His argument turns on what continues in negation. -/
theorem disappearanceOfTheLivingShape :
    ∀ (O : Type) (merelyLiving cancels remains adequate : O → Prop), (∀ (x : O), (merelyLiving x)
      → (cancels x) → ¬remains x) → (∀ (x : O), (adequate x) → (cancels x) ∧ (remains x)) → (∃ (x
      : O), (merelyLiving x) ∧ (cancels x)) → (∃ (x : O), (cancels x) ∧ ¬remains x) ∧ (∀ (x : O),
      (adequate x) → ¬merelyLiving x) := by
  intro O merelyLiving cancels remains adequate lost need actual
  obtain ⟨x,shape,act⟩ := actual
  refine ⟨⟨x,act,lost x shape act⟩,?_⟩
  intro y h live
  exact lost y live (need y h).1 (need y h).2

/-- IV, ¶¶175–177, GW 9, 108–109. Desire has experienced its dependence on the object. Hegel
now requires negation by the object itself with independence retained in negation. He calls
such an object a living self-consciousness. The two have yet to undergo the movement of
recognition. -/
theorem satisfactionInAnotherSelf :
    ∀ (A : Type) (satisfiedIn otherFor : A → A → Prop) (negatesItself independentInNegation
      selfConscious : A → Prop) (a : A), (∀ (x : A), (satisfiedIn a x) → (otherFor a x) ∧
      (negatesItself x)) → (∀ (x : A), (satisfiedIn a x) → (negatesItself x) →
      (independentInNegation x)) → (∀ (x : A), (negatesItself x) → (independentInNegation x) →
      (selfConscious x)) → (∀ (x : A), (satisfiedIn a x) → (otherFor a x) ∧ (selfConscious x)) := by
  intro A satisfiedIn otherFor negatesItself independentInNegation selfConscious a need stay account x h
  obtain ⟨other,neg⟩ := need x h
  exact ⟨other,account x neg (stay x h neg)⟩

/-- IV A, ¶¶182–184, GW 9, 110. Hegel first narrates the movement as the act of one side. He
then specifies what each does, what it asks of the other and what it sees the other do. The
same action description connects these three clauses. -/
theorem actionAskedOfTheOther :
    ∀ (A D : Type) (enacted : A → A → Prop) (asks sees : A → A → D → Prop) (does : A → D → Prop),
      (∀ (x y : A) (d : D), (enacted x y) → (asks x y d) → (does x d)) → (∀ (x y : A) (d : D),
      (enacted x y) → (does x d) → (sees x y d)) → (∀ (x y : A) (d : D), (sees x y d) → (does y
      d)) → (∀ (a b : A) (d : D), (enacted a b) → (asks a b d) → (does a d) ∧ (does b d) ∧ (sees a
      b d)) := by
  intro A D enacted asks sees does own attends fact a b d joint demand
  have performed := own a b d joint demand
  have observed := attends a b d joint performed
  exact ⟨performed,fact a b d observed,observed⟩

/-- IV A, ¶¶182–183, GW 9, 110. Hegel calls a unilateral action futile because the other is
independently for itself. The first side can do what it asks and still lacks the other side's
act. The conclusion concerns completion of the shared movement. -/
theorem onePartyCannotPerformForBoth :
    ∀ (A D : Type) (enacted : A → A → Prop) (asks sees : A → A → D → Prop) (does : A → D → Prop)
      (a b : A) (d : D), (∀ (x y : A) (u : D), (enacted x y) → (asks x y u) → (does x u)) → (∀ (x
      y : A) (u : D), (enacted x y) → (does x u) → (sees x y u)) → (∀ (x y : A) (u : D), (sees x y
      u) → (does y u)) → (asks a b d) → (does a d) → ¬does b d → (does a d) ∧ ¬enacted a b ∧ ¬sees
      a b d := by
  intro A D enacted asks sees does a b d own attends fact demand did missing
  have required := actionAskedOfTheOther A D enacted asks sees does own attends fact
  exact ⟨did,fun h => missing (required a b d h demand).2.1,fun h => missing (fact a b d h)⟩

/-- IV A, ¶¶179–181, 184, GW 9, 109–110. Hegel explains the double meaning of return before
redescribing the movement as the action of both. The first gets itself back and gives the
other self-consciousness back to itself because it cancels its own being in the other. -/
theorem returnAlsoReleasesTheOther :
    ∀ (A : Type) (findsSelfIn cancelsOtherness cancelsBeingIn returnsThrough releases : A → A →
      Prop), (∀ (x y : A), (findsSelfIn x y) → (cancelsOtherness x y) → (cancelsBeingIn x y)) → (∀
      (x y : A), (cancelsOtherness x y) → (returnsThrough x y)) → (∀ (x y : A), (cancelsBeingIn x
      y) → (releases x y)) → (∀ (a b : A), (findsSelfIn a b) → (cancelsOtherness a b) →
      (returnsThrough a b) ∧ (releases a b)) := by
  intro A findsSelfIn cancelsOtherness cancelsBeingIn returnsThrough releases inOther returns free a b finds act
  exact ⟨returns a b act,free a b (inOther a b finds act)⟩

/-- IV A, ¶¶185–186, GW 9, 110–111. Paragraph 185 announces the appearance of inequality.
Hegel begins his account of the encounter with a condition shared by the two individuals. Each
is sunk in life for the other and has yet to exhibit itself to the other as pure being-for-
self. -/
theorem certaintyBeforeTheTest :
    ∀ (A : Type) (certain : A → Prop) (appearsAsThing showsIndependence verified : A → A → Prop)
      (a b : A), (certain a) → (certain b) → (appearsAsThing a b) → (appearsAsThing b a) → (∀ (x y
      : A), (appearsAsThing x y) → ¬showsIndependence x y) → (∀ (x y : A), (verified x y) →
      (showsIndependence y x)) → ((certain a) ∧ ¬verified a b) ∧ ((certain b) ∧ ¬verified b a) := by
  intro A certain appearsAsThing showsIndependence verified a b ca cb ab ba immediate needs
  exact ⟨⟨ca,fun h => immediate b a ba (needs a b h)⟩,
    ⟨cb,fun h => immediate a b ab (needs b a h)⟩⟩

/-- IV A, ¶¶187–189, GW 9, 111–112. Death is a natural negation. It destroys the independence
that the negation of consciousness would preserve. Hegel describes the failure as a breakdown
of the exchange in which each gives the other back to itself. -/
theorem deathEndsTheExchange :
    ∀ (A : Type) (falls survives : A → Prop) (returnsThrough achieved : A → A → Prop) (a b : A),
      (∀ (x : A), (falls x) → ¬survives x) → (∀ (x y : A), (returnsThrough x y) → (survives x) ∧
      (survives y)) → (∀ (x y : A), (achieved x y) → (returnsThrough x y)) → ((falls a) ∨ (falls
      b)) → ¬returnsThrough a b ∧ ¬returnsThrough b a ∧ ¬achieved a b ∧ ¬achieved b a := by
  intro A falls survives returnsThrough achieved a b death needs exchange fatal
  have lost : ¬(survives a ∧ survives b) :=
    fun h => fatal.elim (fun f => death a f h.1) (fun f => death b f h.2)
  have left : ¬returnsThrough a b := fun h => lost (needs a b h)
  have right : ¬returnsThrough b a := fun h => lost (needs b a h).symm
  exact ⟨left,right,fun h => left (exchange a b h),fun h => right (exchange b a h)⟩

/-- IV A, ¶¶186–188, GW 9, 111–112. Hegel explicitly allows that an individual who has not
risked life may be recognized as a person. His qualification concerns the truth of that
recognition as recognition of an independent self-consciousness. The domain here includes the
case he allows. -/
theorem riskingLifeAndBeingRecognizedAsAPerson :
    ∀ (A : Type) (asPerson asIndependent provedFreedom risked : A → Prop), (∀ (x : A),
      (asIndependent x) → (provedFreedom x)) → (∀ (x : A), (provedFreedom x) → (risked x)) → (∃ (x
      : A), (asPerson x) ∧ ¬risked x) → (∃ (x : A), (asPerson x) ∧ ¬asIndependent x) ∧ (∀ (x : A),
      (asIndependent x) → (risked x)) := by
  intro A asPerson asIndependent provedFreedom risked recognition test possible
  obtain ⟨x,person,safe⟩ := possible
  have must := fun y h => test y (recognition y h)
  exact ⟨⟨x,person,fun h => safe (must x h)⟩,must⟩

/-- IV A, ¶¶190–192, GW 9, 113–114. Hegel finds a moment of recognition in the servant's own
action on himself. The missing moment concerns what the lord does to himself and what the
servant does to the lord. The action here is the setting aside of a claim to independent
being-for-self. -/
theorem unequalActionInLordship :
    ∀ (A : Type) (setsAside proper : A → A → Prop) (lord servant : A), (setsAside lord servant) →
      (setsAside servant servant) → (∀ (x y : A), (proper x y) → (setsAside x y) → (setsAside x
      x)) → (∀ (x y : A), (proper x y) → (setsAside y y) → (setsAside y x)) → ((proper lord
      servant) → (setsAside lord lord) ∧ (setsAside servant lord)) ∧ (¬setsAside lord lord ∨
      ¬setsAside servant lord → ¬proper lord servant) := by
  intro A setsAside proper lord servant ls ss first second
  have both : proper lord servant → setsAside lord lord ∧ setsAside servant lord :=
    fun h => ⟨first lord servant h ls,second lord servant h ss⟩
  exact ⟨both,fun missing h => missing.elim (fun no => no (both h).1) (fun no => no (both h).2)⟩

/-- ¶190. In enjoyment mediated by service, the servant works on what
    still has independence for him. The mediating relation is explicit. -/
theorem mediated_enjoyment (enjoys works resists : O → Prop)
    (via : O → O → Prop) (o : O) (use : enjoys o)
    (middle : ∀ x, enjoys x → ∃ y, via x y ∧ works y)
    (stands : ∀ y, works y → resists y) :
    ∃ y, via o y ∧ works y ∧ resists y := by
  obtain ⟨y,m,w⟩ := middle o use
  exact ⟨y,m,w,stands y w⟩

/-- ¶192. The very consciousness from which the lord's certainty comes
    is dependent. This is a claim about the relation just described. -/
theorem dependent_confirmation (confirms independent : A → Prop)
    (actual : ∃ s, confirms s) (bound : ∀ s, confirms s → ¬ independent s) :
    (∃ s, confirms s ∧ ¬ independent s) ∧ ¬ ∃ s, confirms s ∧ independent s := by
  obtain ⟨s,h⟩ := actual
  exact ⟨⟨s,h,bound s h⟩,fun ⟨t,q,i⟩ => bound t q i⟩

/-- IV A, ¶¶190, 195, GW 9, 113–115. The side of the thing's independence fell to the servant
in the account of enjoyment. Hegel now appeals to this very independence to explain why the
negative relation takes objective form and persists. -/
theorem labourHoldsBackDisappearance :
    ∀ (A O F : Type) (works negates stands : A → O → Prop) (gives : A → O → F → Prop) (lasts : O →
      F → Prop) (a : A), (∃ (o : O), (works a o)) → (∀ (o : O), (works a o) → (negates a o) ∧
      (stands a o)) → (∀ (o : O), (negates a o) → (stands a o) → (∃ (f : F), (gives a o f))) → (∀
      (o : O) (f : F), (stands a o) → (gives a o f) → (lasts o f)) → (∃ (o : O) (f : F), (works a
      o) ∧ (negates a o) ∧ (stands a o) ∧ (gives a o f) ∧ (lasts o f)) := by
  intro A O F works negates stands gives lasts a labour relation shapes endures
  obtain ⟨o,worked⟩ := labour
  obtain ⟨negative,independent⟩ := relation o worked
  obtain ⟨f,form⟩ := shapes o negative independent
  exact ⟨o,f,worked,negative,independent,form,endures o f independent form⟩

/-- ¶¶194–196. Fear concerns the whole being of this consciousness.
    In service its attachments are worked through. In shaping the thing
    it comes to see its own activity in an enduring form. -/
theorem fear_service_formation_are_jointly_required
    (reflection fear service forming lived visible : Prop)
    (depth : reflection → fear) (actual : reflection → lived)
    (object : reflection → visible) (throughService : lived → service)
    (throughForm : visible → forming) :
    reflection → fear ∧ service ∧ forming :=
  fun h => ⟨depth h,throughService (actual h),throughForm (object h)⟩

theorem fear_alone_is_formal (fear service lived : Prop) (felt : fear)
    (requiresService : lived → service) (absent : ¬ service) : fear ∧ ¬ lived :=
  ⟨felt,fun h => absent (requiresService h)⟩

theorem fear_without_formation (fear forming visible : Prop) (felt : fear)
    (requiresForm : visible → forming) (absent : ¬ forming) : fear ∧ ¬ visible :=
  ⟨felt,fun h => absent (requiresForm h)⟩

end PhilosophyLean.Spirit.SelfConsciousness

namespace PhilosophyLean.RightDevelopment.EthicalLife

open PhilosophyLean.Spirit
open PhilosophyLean.RightDevelopment.Choice
open PhilosophyLean.RightDevelopment.Conscience

variable {A X W : Type}

/-! 第三篇，初印本第156–165页。§§141–145 的“活的善”。
前篇的 Deed 只列所知和可归责的改变，故另列意愿。不同人可分担
不同内容。“有人做成”要求同一人在该项上兼有三个条件，不能凑数。 -/
def Practised (d : A → Deed X) (wills : A → X → Prop) (x : X) :=
  ∃ i, wills i x ∧ Imputed (d i) x

theorem shared_actuality {d : A → Deed X} {wills : A → X → Prop} {good : X → Prop}
    (agreement : ∀ i x, wills i x → ((d i).knew x ↔ good x)) :
    (∀ x, Practised d wills x ↔ good x) ↔
    ∀ x, good x → ∃ i, wills i x ∧ (d i).changed x ∧ (d i).inherent x := by
  constructor
  · intro all x hx
    obtain ⟨i,w,c,u,_⟩ := (all x).mpr hx
    exact ⟨i,w,c,u⟩
  · intro acts x
    constructor
    · rintro ⟨i,wi,_,_,k⟩
      exact (agreement i x wi).mp k
    · intro hx
      obtain ⟨i,w,c,u⟩ := acts x hx
      exact ⟨i,w,c,u,(agreement i x w).mpr hx⟩

theorem separate_witnesses_fail (x : X) :
    ∃ (d : Bool → Deed X) (wills : Bool → X → Prop),
      (∀ i, (d i).knew x) ∧ (∃ i, wills i x) ∧ (∃ i, Imputed (d i) x) ∧
      ¬ Practised d wills x := by
  refine ⟨fun i => ⟨fun _ => i = true,fun _ => True,fun _ => True⟩,
    fun i _ => i = false,fun _ => trivial,⟨false,rfl⟩,⟨true,rfl,trivial,trivial⟩,?_⟩
  rintro ⟨i,rfl,h,_⟩
  cases h

-- §§144–147。区分规范的效力与事实上的持续。固定一项实践，
-- 即使任一人退出，余者仍有实行者，恰有至少两个相异的实行者。
-- 这只是固定分工下的强检验。没有把可替代性当成权威的根据。
theorem survives_one_absence [DecidableEq A] (i₀ : A)
    (d : A → Deed X) (wills : A → X → Prop) (x : X) :
    (∀ absent, Practised d (fun i y => wills i y ∧ i ≠ absent) x) ↔
      ∃ i j, i ≠ j ∧ (wills i x ∧ Imputed (d i) x) ∧
                        (wills j x ∧ Imputed (d j) x) := by
  constructor
  · intro all
    obtain ⟨i,⟨wi,_⟩,di⟩ := all i₀
    obtain ⟨j,⟨wj,ne⟩,dj⟩ := all i
    exact ⟨i,j,Ne.symm ne,⟨wi,di⟩,wj,dj⟩
  · rintro ⟨i,j,diff,⟨wi,di⟩,wj,dj⟩ a
    by_cases h : i = a
    · exact ⟨j,⟨wj,h ▸ Ne.symm diff⟩,dj⟩
    · exact ⟨i,⟨wi,h⟩,di⟩

/-! §§148–149。限于彼此排他的使用。每人有一件相应的物，允许的
行为可分别选定。可保障的使用，要求能由自己选取且不会被别人的
任何许可行为阻断。法秩序若不能实际限制行为，此解释即不适用。 -/
def Secure (allowed : A → A → Prop) (a : A) :=
  Reach allowed a ⟨a,some a⟩ ∧ ∀ b, b ≠ a → ¬ Reach allowed b ⟨b,some a⟩

theorem secure_uses [DecidableEq A] (allowed : A → A → Prop) :
    (∀ a, Secure allowed a) ↔ ∀ i x, allowed i x ↔ i = x := by
  have choose : ∀ a x, Reach allowed a ⟨a,some x⟩ ↔ allowed a x :=
    fun a x => ⟨fun p => (free_determinations.mp p).2 x rfl,
      fun h => .advance .start (.posit a x h)⟩
  constructor
  · intro free i x
    constructor
    · intro h
      by_cases eq : i = x
      · exact eq
      · exact ((free x).2 i eq ((choose i x).mpr h)).elim
    · rintro rfl
      exact (choose i i).mp (free i).1
  · intro rule a
    exact ⟨(choose a a).mpr ((rule a a).mpr rfl),
      fun b diff p => diff ((rule b a).mp ((choose b a).mp p))⟩

theorem restriction_and_freedom [DecidableEq A] {a b : A} (diff : a ≠ b) :
    let openUse := fun (_ _ : A) => True
    let restricted := fun (i x : A) => i = x
    (∀ i v, Reach restricted i v → Reach openUse i v) ∧
    (Reach openUse b ⟨b,some a⟩ ∧ ¬ Reach restricted b ⟨b,some a⟩) ∧
    (∀ i, Secure restricted i) ∧ ¬ Secure openUse a := by
  intro openUse restricted
  have take : Reach openUse b ⟨b,some a⟩ := .advance .start (.posit b a trivial)
  have free := (secure_uses restricted).mpr (fun _ _ => Iff.rfl)
  exact ⟨fun _ _ path => free_determinations.mpr
    ⟨(free_determinations.mp path).1,fun _ _ => trivial⟩,
    ⟨take,(free a).2 b (Ne.symm diff)⟩,free,fun h => h.2 b (Ne.symm diff) take⟩

-- §150。一个人能分别履行所处关系的两项要求，仍须检查它们能否同时履行。
-- 沿用 §§8–9 的两个目标。
theorem ordinary_collision :
    let goals := [true,false]
    let start := (false,false)
    (∀ x, x ∈ goals → Execution.Executable Execution.switchLamp Execution.lit
      () [x] start) ∧
    ¬ Execution.Executable Execution.switchLamp Execution.lit () goals start ∧
      Execution.Executable Both Execution.lit () goals start := by
  intro goals start
  refine ⟨?_,execution_varies.2.2,execution_varies.2.1⟩
  intro x _
  refine ⟨x,(x,!x),(x,!x),rfl,.start,?_⟩
  intro y mem
  cases mem with
  | head => cases x <;> rfl
  | tail _ h => cases h

/-! §§151–154。以经过若干次行为后能在继续的实践中维持合规为
“习惯”的一个弱检验。过去的次数与下一步的稳定性不是同一条件。 -/
def After (step : W → W → Prop) (proper : W → Prop) (w : W) :=
  ∀ v, Develops step w v → proper v

theorem stable_practice (step : W → W → Prop) (proper : W → Prop) (w : W) :
    After step proper w ↔ ∃ disposition : W → Prop,
      disposition w ∧ ClosedUnder step disposition ∧ ∀ v, disposition v → proper v := by
  constructor
  · intro good
    exact ⟨Develops step w,.start,fun _ _ old next => .advance old next,good⟩
  · rintro ⟨p,first,closed,sound⟩ v path
    exact sound v (execution_and_purpose.mp path p first closed)

theorem no_finite_test (n : Nat) :
    let advance := fun i j : Nat => j = i + 1
    ∃ p q : Nat → Prop, (∀ t, t ≤ n → p t ∧ q t) ∧
      After advance p n ∧ ¬ After advance q n := by
  intro advance
  exact ⟨fun _ => True,fun t => t ≤ n,fun _ h => ⟨trivial,h⟩,fun _ _ => trivial,
    fun h => Nat.not_succ_le_self n (h _ (.advance .start rfl))⟩

-- §§151–154。外在行为始终合乎要求，也不足以只据以往或未来的
-- 行为认定行为人把该要求当作自己的目的。这个反例把动机留作变量。
theorem conformity_not_endorsement (x : X) :
    let d := fun (_ : Unit) => Deed.mk (fun y => y = x) (fun _ => True) (fun y => y = x)
    let series := fun (_ : Unit → X → Prop) (_ : Nat) => d
    (∀ w t, Realised (series w t ()) (fun y => y = x)) ∧
    ¬ Expresses series (fun w => Practised d w x) := by
  intro d series
  have known : ∀ y, (d ()).knew y ↔ y = x := fun _ => Iff.rfl
  refine ⟨fun _ _ => (practice_required known).mpr (fun _ e => ⟨e,trivial⟩),?_⟩
  apply lost_distinction (s := series) (a := fun _ _ => True) (b := fun _ _ => False) rfl
  · exact ⟨(),trivial,rfl,trivial,rfl⟩
  · exact fun ⟨_,no,_⟩ => no

/-! §155。把义务取为有向关系。先检验一个较强的充分条件，
即每一项都有通过任意多个中介的返回路径。由此得到同一主体范围，
不必逐笔对称。随后检验这个充分条件的逆。 -/
def Returnable (r : A → A → Prop) := ∀ i j, r i j → Develops r j i

theorem circulation {r : A → A → Prop} (returns : Returnable r) :
    ∀ a, HasRight r a ↔ HasDuty r a := by
  have benefits : ∀ a, HasDuty r a → HasRight r a := by
    rintro a ⟨b,ab⟩
    have path := returns a b ab
    have keep : ClosedUnder r (HasRight r) := fun i _ _ ij => ⟨i,ij⟩
    exact execution_and_purpose.mp path _ ⟨a,ab⟩ keep
  have serves : ∀ a, HasRight r a → HasDuty r a := by
    rintro a ⟨b,ba⟩
    rcases Execution.first_means (returns b a ba) with e | ⟨u,s,_⟩
    · exact ⟨a,e.symm ▸ ba⟩
    · exact ⟨u,s⟩
  exact common_membership (member := HasDuty r)
    (fun i j ij => ⟨⟨j,ij⟩,serves j ⟨i,ij⟩⟩) benefits (fun _ h => h)

inductive Three where | first | second | third

def next : Three → Three
  | .first => .second
  | .second => .third
  | .third => .first

theorem indirect_return :
    let r := fun i j => next i = j
    Returnable r ∧ (∀ i, HasRight r i ↔ HasDuty r i) ∧
      ∀ i j, r i j → ¬ r j i := by
  intro r
  have ret : Returnable r := by
    rintro i j h
    change next i = j at h
    subst j
    exact .advance (.advance .start (show r (next i) (next (next i)) from rfl))
      (show next (next (next i)) = i by cases i <;> rfl)
  refine ⟨ret,circulation ret,?_⟩
  intro i j h
  change next i = j at h
  subst j
  cases i <;> intro eq <;> cases eq

theorem scope_without_return :
    let r := fun (i j : Bool × Bool) => j = (i.1,!i.2) ∨ (i.1 = false ∧ j.1 = true)
    (∀ i, HasRight r i ↔ HasDuty r i) ∧ ¬ Returnable r := by
  intro r
  constructor
  · rintro ⟨i,b⟩
    exact ⟨fun _ => ⟨(i,!b),Or.inl rfl⟩,
      fun _ => ⟨(i,!b),Or.inl (by cases b <;> rfl)⟩⟩
  · intro back
    have path := back (false,false) (true,false) (Or.inr ⟨rfl,rfl⟩)
    have keep : ClosedUnder r (fun i => i.1 = true) := by
      rintro i j hi (eq | pair)
      · exact eq.symm ▸ hi
      · exact pair.2
    exact Bool.noConfusion (execution_and_purpose.mp path (fun i => i.1 = true) rfl keep)

end PhilosophyLean.RightDevelopment.EthicalLife

namespace PhilosophyLean.RightDevelopment.Family

open PhilosophyLean.Spirit
open PhilosophyLean.RightDevelopment.EthicalLife

variable {A X F : Type}

/-! §§158–160，第166–167页。将共同生活中已经有的地位与可分离
地提出的请求分开。用一项有数额的给付代替 §159 举的生活费等。 -/
def SeparateClaim (h : Holding (Owner A)) (a : A) (separating : Prop)
    (due : Nat) := Share h a ∧ separating ∧ 0 < due

theorem member_and_claim {h : Holding (Owner A)} {kin : A → Prop} {a : A}
    (whole : h.title = some (.household kin)) (yes : kin a) {due : Nat} (pos : 0 < due) :
    Share h a ∧ h.title ≠ some (.person a) ∧
    ¬ SeparateClaim h a False due ∧ SeparateClaim h a True due := by
  obtain ⟨share,other⟩ := family_estate whole yes
  exact ⟨share,other,fun x => x.2.1,share,trivial,pos⟩

/-! §§161–164。用一个可观察的结果检验契约类比。若原有财物均
归个人，且每步只在以个人为受领人的契约内让与，即使经历任意多步
也造不出作为新权利主体的家庭。没有说家庭一旦成立就不能受赠。 -/
def BetweenPersons (h k : Holding (Owner A)) :=
  ∃ d : Pact (Owner A), (∃ s b, d.seller = .person s ∧ d.buyer = .person b) ∧
    Transfer h d k

def PersonallyOwned (h : Holding (Owner A)) := ∃ i, h.title = some (.person i)

theorem no_household_by_exchange {h k : Holding (Owner A)} (start : PersonallyOwned h)
    (path : Develops BetweenPersons h k) :
    PersonallyOwned k ∧ ∀ i, ¬ Share k i := by
  have keep : ClosedUnder BetweenPersons (PersonallyOwned (A := A)) := by
    rintro _ _ _ ⟨d,⟨_,b,_,bought⟩,tr⟩
    cases tr
    exact ⟨b,congrArg some bought⟩
  have own := execution_and_purpose.mp path PersonallyOwned start keep
  refine ⟨own,?_⟩
  rintro i ⟨m,whole,_⟩
  obtain ⟨j,personal⟩ := own
  cases Option.some.inj (personal.symm.trans whole)

-- §164 以 §79 的 Stipulation 为比照。把两人自由同意且已郑重
-- 宣告压入 Agreed，仅借其形式。亲属及共同体的承认条件分别保留。
structure Ceremony (A : Type) where
  pair : Pact A
  family : Prop
  community : Prop

def Solemn (c : Ceremony A) := Agreed c.pair ∧ c.family ∧ c.community

theorem declaration_and_confirmation {h k : Holding A} {d : Pact A}
    (tr : Transfer h d k) (holds : h.hands = some d.seller) (two : d.seller ≠ d.buyer) :
    k.title = some d.buyer ∧ k.hands ≠ k.title ∧
      (∃ c : Ceremony A, c.pair = d ∧ Solemn c) ∧
      ¬ Expresses Ceremony.pair (Solemn (A := A)) := by
  obtain ⟨title,split,_⟩ := title_before_delivery tr holds two
  have yes : Agreed d := by cases tr with | contract ok => exact ok.2.1
  have bound : Solemn ⟨d,True,True⟩ := ⟨yes,trivial,trivial⟩
  exact ⟨title,split,⟨⟨d,True,True⟩,rfl,bound⟩,
    lost_distinction (a := ⟨d,True,True⟩) (b := ⟨d,True,False⟩)
      (s := Ceremony.pair) rfl bound (fun s => s.2.2)⟩

-- §§165–166、171、177。检验从两个相异职分配给两个性别的推论。
-- 固定两性标签及两职分互补的要求，交换承担者。互补本身不选取方向。
def Complementary (role : Bool → Bool) := role false ≠ role true

theorem roles_not_assigned :
    (∀ r : Bool → Bool, Complementary r →
      (∀ b, r b = b) ∨ (∀ b, r b = !b)) ∧
    (∃ r, Complementary r ∧ r false = false) ∧
    ∃ r, Complementary r ∧ r false = true := by
  refine ⟨?_,⟨id,by unfold Complementary; decide,rfl⟩,⟨Bool.not,by unfold Complementary; decide,rfl⟩⟩
  intro r ne
  unfold Complementary at ne
  cases f : r false <;> cases t : r true <;> rw [f,t] at ne
  · exact (ne rfl).elim
  · exact Or.inl (fun b => by cases b <;> assumption)
  · exact Or.inr (fun b => by cases b <;> assumption)
  · exact (ne rfl).elim

/-! §167。onePart 是一个不可同时向多人给出的环节，entire 表示
对方在该关系取得全部环节。借 §§59–62 的排他证明，仅检验这个
形式推断。人的献身不作财物转让。 -/
def Entire (gives : A → A → X → Prop) (a b : A) := ∀ x, gives a b x

theorem exclusive_moment {gives : A → A → X → Prop} {a b c : A}
    (onePart : ∃ x, ∀ i j, gives a i x → gives a j x → i = j)
    (ab : Entire gives a b) (ac : Entire gives a c) : b = c := by
  obtain ⟨x,sole⟩ := onePart
  exact all_use (entitled := fun i (_ : Unit) => gives a i x)
    (fun i j _ => sole i j) (fun _ => ab x) ⟨(),ac x⟩

theorem reciprocity_without_exclusivity {a b c : A} (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) (x : X) :
    ∃ gives : A → A → X → Prop,
      (∀ i j, Entire gives i j → Entire gives j i) ∧
      Entire gives a b ∧ Entire gives a c ∧
      (∀ i, ¬ Entire gives i i) ∧
      ¬ ∃ y, ∀ i j, gives a i y → gives a j y → i = j := by
  let gives := fun (i j : A) (_ : X) => i ≠ j
  have left : Entire gives a b := fun _ => ab
  have right : Entire gives a c := fun _ => ac
  exact ⟨gives,fun _ _ h y => Ne.symm (h y),left,right,fun _ h => h x rfl,
    fun only => bc (exclusive_moment only left right)⟩

-- §§168、172。把“出自不同的家庭”和“非血亲”分列。
-- 何种亲等落在同一家庭范围，不能从家庭标签本身推出。
theorem origins_and_kinship (home : A → F) (kin : A → A → Prop) [DecidableEq F] :
    (∀ i j, home i ≠ home j →
      ¬ ∃ z, Develops kin i z ∧ Develops kin j z) ↔
    ∀ i j, kin i j → home i = home j := by
  constructor
  · intro apart i j ij
    by_cases same : home i = home j
    · exact same
    · exact (apart i j same ⟨j,.advance .start ij,.start⟩).elim
  · intro linked i j apart
    have preserve : ∀ a b, Develops kin a b → home a = home b := by
      intro a b path
      induction path with
      | start => rfl
      | advance _ edge ih => exact ih.trans (linked _ _ edge)
    rintro ⟨z,iz,jz⟩
    exact apart ((preserve i z iz).trans (preserve j z jz).symm)

theorem separate_but_related {f g : F} (diff : f ≠ g) :
    ∃ (home : Bool → F) (parent : Bool → Nat),
      home false ≠ home true ∧ parent false = parent true ∧
      ¬ ∀ i j, home i ≠ home j → ¬ parent i = parent j := by
  let home := fun i : Bool => if i then g else f
  exact ⟨home,fun _ => 0,diff,rfl,fun rule => rule false true diff rfl⟩

/-! §§169–174。成员对共同物有权，管理人未成为私人所有者。
补设以自然数计算同一收支期内抚养、教育和其余支出。所需额是外给的。
§174 明列的两种给付在此用来检验 §171 的冲突。 -/
def Provides (estate support schooling spent : Nat) :=
  ∃ food tuition, support ≤ food ∧ schooling ≤ tuition ∧ food + tuition + spent ≤ estate

theorem provision_boundary (estate support schooling spent : Nat) :
    Provides estate support schooling spent ↔
    support + schooling ≤ estate ∧ spent ≤ estate - (support + schooling) := by
  unfold Provides
  constructor
  · rintro ⟨food,tuition,_,_,_⟩
    omega
  · intro limits
    exact ⟨support,schooling,by omega⟩

theorem power_and_claim {h : Holding (Owner A)} {kin : A → Prop} {head child : A}
    (whole : h.title = some (.household kin)) (heads : kin head) (dependent : kin child)
    {estate support schooling : Nat} (enough : support + schooling ≤ estate)
    (need : 0 < support + schooling) :
    Share h child ∧ h.title ≠ some (.person head) ∧
    (∃ paid, paid ≤ estate ∧ Provides estate support schooling paid) ∧
    (∃ paid, paid ≤ estate ∧ ¬ Provides estate support schooling paid) := by
  have bound := provision_boundary estate support schooling
  exact ⟨(family_estate whole dependent).1,(family_estate whole heads).2,
    ⟨0,Nat.zero_le _,(bound 0).mpr ⟨enough,Nat.zero_le _⟩⟩,
    ⟨estate,Nat.le_refl _,fun h => by have lim := (bound estate).mp h; omega⟩⟩

-- §§172–175。服务只为共同照料而有根据。对某一项服务的授权
-- 最多许可一个子范围。并不因设有此限制就能证明教育目的正当。
theorem care_limited {due common : X → Prop} (limit : ∀ x, due x → common x)
    {able : X → Prop} (outside : ∃ x, able x ∧ ¬ common x) :
    ¬ ∀ x, able x → due x := by
  obtain ⟨x,possible,no⟩ := outside
  exact limited_service ⟨x,possible,fun demand => no (limit x demand)⟩

-- §175。比较在家庭中形成一种可持续的实践与获得独立行动的能力。
-- 即使保留原有习惯，成长可以扩展独立者自己能决定的内容。
theorem formation_and_departure {step : X → X → Prop} {ready : X → Prop}
    {a : A} {x y : X} (care : After step ready x) (grown : Develops step x y)
    {can : X → A → F → Prop} {goal : F}
    (early : ¬ can x a goal) (late : can y a goal) :
    After step ready y ∧
    ¬ Develops (Volition (can x)) ⟨a,none⟩ ⟨a,some goal⟩ ∧
    Develops (Volition (can y)) ⟨a,none⟩ ⟨a,some goal⟩ :=
  ⟨fun _ onwards => care _ (follow_path grown onwards),
    fun path => early ((free_determinations.mp path).2 _ rfl),
    .advance .start (.posit a goal late)⟩

/-! §§163、176。原文不按天数规定完全疏离。故意采用更强的解释，
假定从现在起敌意一直持续才算，测试任意固定长度的观察是否够用。
这也不允许从模型推出经验上不能裁断离婚。 -/
def Complete (upset : Nat → Prop) := ∀ t, upset t
def Temporary (upset : Nat → Prop) := ∃ n, ∀ t, n < t → ¬ upset t

theorem estrangement_test (n : Nat) :
    ∃ p q, (∀ t, t ≤ n → p t ∧ q t) ∧ Complete p ∧ Temporary q ∧
      ¬ ∃ judge : (Nat → Prop) → Prop,
        (∀ u v, (∀ t, t ≤ n → (u t ↔ v t)) → judge u → judge v) ∧
        (∀ u, Complete u → judge u) ∧ (∀ v, Temporary v → ¬ judge v) := by
  let p := fun (_ : Nat) => True
  let q := fun t => t ≤ n
  have again : Temporary q := ⟨n,fun _ lt le => Nat.not_le_of_gt lt le⟩
  have endures : Complete p := fun _ => trivial
  refine ⟨p,q,fun _ le => ⟨trivial,le⟩,endures,again,?_⟩
  rintro ⟨judge,same,yes,no⟩
  exact no q again (same p q (fun _ le => ⟨fun _ => le,fun _ => trivial⟩) (yes p endures))

-- §177。成年是一种获得承认的能力，允许在同一初始条件下分别有
-- 保持原状或取得新物的历程。没有把能力写成必然已有的财产。
theorem possible_new_estate {h : Holding (Owner A)} {kin : A → Prop} {a : A}
    (whole : h.title = some (.household kin)) (member : kin a) (x : X) :
    let free : Holding (Owner A) := ⟨none,none⟩
    let step := Acquisition free ⟨.person a,some x⟩ x True
    Share h a ∧ (∃ k, step k ∧ k.title = some (.person a)) ∧
    (∃ k, Develops (fun u v => u = free ∧ step v) free k ∧ k.title = none) := by
  intro free step
  obtain ⟨share,_,k,act,mine⟩ := emancipation whole member
    (⟨.person a,none⟩ : Will (Owner A) X) rfl free rfl x
  exact ⟨share,⟨k,act,mine⟩,free,.start,rfl⟩

/-! §§178–180。所有人死亡与财物成为无主不是同一命题。直到
共同权原被消灭，不论谁到得最早，无主物的先占规则均不能适用。 -/
theorem shared_or_vacant {h : Holding (Owner A)} {a : A} (claim : Share h a)
    (stranger : A) (x : X) :
    (¬ ∃ k, Acquisition h ⟨.person stranger,some x⟩ x True k) ∧
    (∃ k, Acquisition ⟨none,h.hands⟩ ⟨.person stranger,some x⟩ x True k ∧
      k.title = some (.person stranger)) := by
  obtain ⟨m,whole,_⟩ := claim
  constructor
  · rintro ⟨k,take⟩
    cases take with
    | take free => cases whole.symm.trans free.1
  · obtain ⟨take,mine,_⟩ := initial_acquisition ⟨none,h.hands⟩
      (⟨.person stranger,none⟩ : Will (Owner A) X) x rfl trivial
    exact ⟨_,take,mine⟩

-- 以两个自然继承人、每人保留相同最低份额，检验遗嘱的任性
-- 还能有多大范围。这个数量化的下限不见于原文，也不等于平等继承。
def PermittedDivision (estate floor left : Nat) :=
  ∃ right, left + right = estate ∧ floor ≤ left ∧ floor ≤ right

theorem room_for_discretion (estate floor : Nat) :
    (∃ x, PermittedDivision estate floor x) ↔ 2 * floor ≤ estate := by
  unfold PermittedDivision
  constructor
  · rintro ⟨x,y,_,_,_⟩
    omega
  · intro enough
    exact ⟨floor,estate-floor,by omega⟩

theorem different_bequests (estate floor : Nat) :
    (∃ x y, PermittedDivision estate floor x ∧ PermittedDivision estate floor y ∧ x ≠ y)
      ↔ 2 * floor < estate := by
  unfold PermittedDivision
  constructor
  · rintro ⟨x,y,⟨r,_,_,_⟩,⟨s,_,_,_⟩,_⟩
    omega
  · intro room
    exact ⟨floor,estate-floor,⟨estate-floor,by omega⟩,⟨floor,by omega⟩,by omega⟩

theorem excluded_heir {floor : Nat} (positive : 0 < floor) (estate : Nat) :
    ¬ PermittedDivision estate floor estate ∧ ¬ PermittedDivision estate floor 0 := by
  unfold PermittedDivision
  constructor <;> rintro ⟨r,_,_,_⟩ <;> omega

-- §180。有两人地位相同，交换姓名不改变准许的分法，仍可同时
-- 准许两项不均分的方案。要由这个对称性推出均分，须例外地只有
-- 一个方案获准。原文的平等继承权也不直接给出数额。
theorem equality_and_unique_choice (estate : Nat) (allowed : Nat → Nat → Prop)
    (balanced : ∀ x y, allowed x y → x + y = estate)
    (symmetric : ∀ x y, allowed x y → allowed y x) :
    (∀ x y u v, allowed x y → allowed u v → x = u ∧ y = v) ↔
    ∀ x y, allowed x y → x = y := by
  constructor
  · exact fun only x y xy => (only x y y x xy (symmetric x y xy)).1
  · intro equal x y u v xy uv
    have one := balanced x y xy
    have two := balanced u v uv
    have e := equal x y xy
    have f := equal u v uv
    omega

-- §§177、181。个人独立与另组家庭的能力尚未造出多个家庭。
-- 要有两个家庭，还得有两次实际成立，且两者至少有一个成员不同。
theorem distinct_households {first second : A → Prop} {a : A}
    (member : first a) (left : ¬ second a) (old new : Holding (Owner A))
    (one : old.title = some (.household first)) (two : new.title = some (.household second)) :
    old.title ≠ new.title ∧ Share old a ∧ ¬ Share new a := by
  have no : ¬ Share new a := by
    rintro ⟨m,other,yes⟩
    have e := Option.some.inj (two.symm.trans other)
    cases e
    exact left yes
  exact ⟨fun e => no ⟨first,e.symm.trans one,member⟩,(family_estate one member).1,no⟩

end PhilosophyLean.RightDevelopment.Family

namespace PhilosophyLean.RightDevelopment.CivilSociety

open PhilosophyLean.Spirit
open PhilosophyLean.RightDevelopment.EthicalLife

variable {A X : Type}

/-! 第二章，初印本第187–193页。先给“全面依赖”一个偏强的读法。
从需者到可能的供者画边，暂且略去价格和权利。封闭的一群人把其成员
的所有外部供者都包括在内。人人都能间接到达每位他人，当且仅当不存在
较小的非空封闭群。这项连通性也还不保证任何单个供者不可替代。 -/
def Source (need make : A → X → Prop) (i j : A) :=
  ∃ x, need i x ∧ ¬ make i x ∧ make j x

theorem extent_of_dependence (need make : A → X → Prop) :
    (∀ i j, Develops (Source need make) i j) ↔
    ∀ s, (∃ i, s i) → ClosedUnder (Source need make) s → ∀ j, s j := by
  constructor
  · rintro paths s ⟨i,hi⟩ closed j
    exact execution_and_purpose.mp (paths i j) s hi closed
  · intro whole i
    exact whole (Develops (Source need make) i) ⟨i,.start⟩
      (fun _ _ prev step => .advance prev step)

def partner (a : Bool × Bool) := (a.1,!a.2)

theorem two_markets :
    let need := fun i x => partner i = x
    let make := fun i x : Bool × Bool => i = x
    (∀ i, Supplied need make i ∧ ∃ x, need i x ∧ ¬ make i x) ∧
    Returnable (Source need make) ∧ ¬ ∀ i j, Develops (Source need make) i j := by
  intro need make
  have diff : ∀ i, i ≠ partner i := by
    rintro ⟨_,b⟩ eq
    have e : b = !b := congrArg Prod.snd eq
    cases b <;> cases e
  have one : ∀ i j, Source need make i j → j = partner i :=
    fun _ _ ⟨_,hx,_,hy⟩ => hy.trans hx.symm
  refine ⟨fun i => ⟨fun x _ => ⟨x,rfl⟩,_,rfl,diff i⟩,?_,?_⟩
  · intro i j ij
    have rev : partner j = i := by
      rw [one i j ij]
      rcases i with ⟨a,b⟩
      cases b <;> rfl
    exact .advance .start ⟨_,rfl,diff j,rev.symm⟩
  · intro paths
    have closed : ClosedUnder (Source need make) (fun i => i.1 = false) := by
      intro i j hi ij
      rw [one i j ij]
      exact hi
    exact Bool.noConfusion ((extent_of_dependence need make).mp paths (fun i => i.1 = false)
      ⟨(false,false),rfl⟩ closed (true,false))

-- §§185–187。若需要被限于已生产的种类，就把匮乏排除在模型之外。
-- 以零代表一种必需品，其余代表可接连得到的奢侈品。
theorem plenty_with_want (n : Nat) :
    ∃ need make : Bool → Nat → Prop,
      Supplied need make true ∧ (∀ k, k < n → need true (k+1) ∧ make false (k+1)) ∧
      need false 0 ∧ ¬ Supplied need make false := by
  refine ⟨fun i k => (i = false ∧ k = 0) ∨ (i = true ∧ 0 < k ∧ k ≤ n),
    fun i k => i = false ∧ 0 < k ∧ k ≤ n, ?_,
    fun k h => ⟨Or.inr ⟨rfl,Nat.succ_pos _,h⟩,rfl,Nat.succ_pos _,h⟩, Or.inl ⟨rfl,rfl⟩,?_⟩
  · rintro k (⟨e,_⟩ | ⟨_,h⟩)
    · cases e
    · exact ⟨false,rfl,h⟩
  · intro h
    obtain ⟨_,_,lt,_⟩ := h 0 (Or.inl ⟨rfl,rfl⟩)
    exact Nat.lt_irrefl _ lt

/-! §§189–195，第194–198页。用一对“谁需要什么”区分两种生成。
仿效只改人，手段被追求时可改物。仅有仿效，不会多出新种类。
新旧需要可由不同的人提出，保留任意多次转变。 -/
inductive Demand (copies : A → A → Prop) (means : X → X → Prop) :
    A × X → A × X → Prop where
  | imitate {a b x} : copies b a → Demand copies means (a,x) (b,x)
  | refine {a x y} : means x y → Demand copies means (a,x) (a,y)

theorem need_and_imitation {copies : A → A → Prop} {means : X → X → Prop}
    (a b : A) (x y : X) :
    Develops (Demand copies means) (a,x) (b,y) ↔
      Develops (fun i j => copies j i) a b ∧ Develops means x y := by
  constructor
  · intro path
    have closed : ClosedUnder (Demand copies means) (fun z =>
        Develops (fun i j => copies j i) a z.1 ∧ Develops means x z.2) := by
      rintro _ _ ⟨pe,ob⟩ step
      cases step with
      | imitate h => exact ⟨.advance pe h,ob⟩
      | refine h => exact ⟨pe,.advance ob h⟩
    exact execution_and_purpose.mp path _ ⟨.start,.start⟩ closed
  · rintro ⟨people,things⟩
    have first := execution_and_purpose.mp people
      (fun i => Develops (Demand copies means) (a,x) (i,x)) Develops.start
      (fun _ _ prior step => Develops.advance prior (Demand.imitate step))
    exact execution_and_purpose.mp things
      (fun z => Develops (Demand copies means) (a,x) (b,z)) first
      (fun _ _ prior step => Develops.advance prior (Demand.refine step))

theorem new_kinds (copies : A → A → Prop) (a : A) (n : Nat) :
    Develops (Demand copies (fun x y : Nat => y = x+1)) (a,0) (a,n+1) ∧
    ¬ ∃ b, Develops (Demand copies (fun _ _ : Nat => False)) (a,0) (b,n+1) := by
  have all : ∀ k, Develops (fun x y : Nat => y = x+1) 0 k := by
    intro k
    induction k with
    | zero => exact .start
    | succ _ ih => exact .advance ih rfl
  refine ⟨(need_and_imitation _ _ _ _).mpr ⟨.start,all _⟩,?_⟩
  rintro ⟨b,chain⟩
  have path := ((need_and_imitation _ _ _ _).mp chain).2
  exact Nat.succ_ne_zero _ (execution_and_purpose.mp path (fun k => k = 0) rfl
    (fun _ _ _ h => False.elim h))

-- §§189、195。把有此物与有权取得此物分列。release i j x 意指
-- 供者 j 处的 x 可合法供 i 使用。阻绝某一物要挡住所有备选供者。
def Accessible (need make : A → X → Prop) (release : A → A → X → Prop) (i : A) :=
  ∀ x, need i x → ∃ j, make j x ∧ release i j x

theorem blocked_item {need make : A → X → Prop} {i : A} (met : Supplied need make i)
    (release : A → A → X → Prop) :
    ¬ Accessible need make release i ↔
    ∃ x, need i x ∧ (∃ j, make j x) ∧ ∀ j, make j x → ¬ release i j x := by
  constructor
  · intro absent
    apply Classical.byContradiction
    intro no
    apply absent
    intro x hx
    apply Classical.byContradiction
    intro none
    exact no ⟨x,hx,met x hx,fun j hj ok => none ⟨j,hj,ok⟩⟩
  · rintro ⟨x,hx,_,none⟩ all
    obtain ⟨j,hj,ok⟩ := all x hx
    exact none j hj ok


/-! §§196–199，第198–200页。以产出能否由别人取得检验机器替代。
保留原有供者集中的其余各人，替代者只须补上原来没有第二来源之处。
将机器归入原供者名下，所以这里还没有计算被替下的工人的生计。 -/
def Substitute [DecidableEq A] (make : A → X → Prop) (i : A) (machine : X → Prop)
    (j : A) (x : X) := if j = i then machine x else make j x

theorem machine_and_access [DecidableEq A] {need make : A → X → Prop}
    {release : A → A → X → Prop} {a : A} (was : Accessible need make release a)
    (i : A) (machine : X → Prop) :
    Accessible need (Substitute make i machine) release a ↔
      ∀ x, need a x → (∀ j, make j x → release a j x → j = i) → machine x := by
  constructor
  · intro now x hx only
    obtain ⟨j,hj,ok⟩ := now x hx
    by_cases eq : j = i
    · simpa only [Substitute,if_pos eq] using hj
    · exact False.elim (eq (only j (by simpa only [Substitute,if_neg eq] using hj) ok))
  · intro fills x hx
    by_cases another : ∃ j, j ≠ i ∧ make j x ∧ release a j x
    · obtain ⟨j,diff,hj,ok⟩ := another
      exact ⟨j,by simpa only [Substitute,if_neg diff] using hj,ok⟩
    · have only : ∀ j, make j x → release a j x → j = i := by
        intro j hj ok
        by_cases eq : j = i
        · exact eq
        · exact False.elim (another ⟨j,eq,hj,ok⟩)
      obtain ⟨j,hj,ok⟩ := was x hx
      have eq := only j hj ok
      exact ⟨i,by simpa only [Substitute,if_pos rfl] using fills x hx only,eq ▸ ok⟩

-- §199。若由每一需者通向其供者的边都能沿别的需要绕回，
-- 分工的需者也有一种别人需要而不能自产的产品。沿用§155的关系定理，
-- 这里只借用它的有向关系结构，未把买卖需要当成义务。
theorem contribution {need make : A → X → Prop} {i : A}
    (met : Supplied need make i) (depends : ∃ x, need i x ∧ ¬ make i x)
    (back : Returnable (Source need make)) :
    ∃ j, j ≠ i ∧ ∃ x, need j x ∧ ¬ make j x ∧ make i x := by
  obtain ⟨x,hx,absent⟩ := depends
  obtain ⟨j,hj⟩ := met x hx
  obtain ⟨k,y,hy,none,mine⟩ := (circulation back i).mpr ⟨j,x,hx,absent,hj⟩
  exact ⟨k,fun e => none (e.symm ▸ mine),y,hy,none,mine⟩

-- §200。把部分享有总资财的可能性简化为两道门槛。
-- 比较两人的全部可能事业，只要一项门槛能分开他们，可能性才严格不同。
def OpenTo (capital skill : Nat) (cost training : X → Nat) (x : X) :=
  cost x ≤ capital ∧ training x ≤ skill

theorem unequal_opportunities {c d s t : Nat} (funds : c ≤ d) (trained : s ≤ t)
    (cost training : X → Nat) :
    (∀ x, OpenTo c s cost training x → OpenTo d t cost training x) ∧
    ((∃ x, OpenTo d t cost training x ∧ ¬ OpenTo c s cost training x) ↔
      ∃ x, cost x ≤ d ∧ training x ≤ t ∧ (c < cost x ∨ s < training x)) := by
  refine ⟨fun _ h => ⟨Nat.le_trans h.1 funds,Nat.le_trans h.2 trained⟩,?_⟩
  constructor
  · rintro ⟨x,⟨paid,ready⟩,no⟩
    refine ⟨x,paid,ready,?_⟩
    by_cases h : cost x ≤ c
    · exact Or.inr (Nat.lt_of_not_ge (fun y => no ⟨h,y⟩))
    · exact Or.inl (Nat.lt_of_not_ge h)
  · rintro ⟨x,paid,ready,h⟩
    exact ⟨x,⟨paid,ready⟩,fun low => h.elim
      (fun z => Nat.not_le_of_lt z low.1) (fun z => Nat.not_le_of_lt z low.2)⟩

theorem unequal_means_equal_access :
    let cost := fun x : Bool => if x then 5 else 1
    (∀ x, OpenTo 1 1 cost cost x ↔ OpenTo 4 4 cost cost x) ∧
      OpenTo 4 4 cost cost false ∧ ¬ OpenTo 4 4 cost cost true := by
  intro cost
  unfold OpenTo
  refine ⟨?_,by decide,by decide⟩
  intro x
  cases x <;> decide

/-! §§201–207，第201–206页。把职业领域分组，暂不从职业本身
推导三分。对普遍等级单问哪一种供养可令其免于另谋生计。 -/
inductive Estate where | landed | trades | general

def FreedForOffice (need own salary : Nat) := need ≤ own + salary

theorem supplement (need own salary : Nat) :
    (FreedForOffice need own salary ↔ need - own ≤ salary) ∧
    ((FreedForOffice need own salary ∧ own < need ∧ salary < need) ↔
      0 < need - own ∧ need - own ≤ salary ∧ salary < need) := by
  unfold FreedForOffice
  omega

-- 自愿、能力和位置相容这一弱条件不要求每一等级只有一人。
-- 一个愿意加入两个等级的人，仍不能同时填补二者。
def Placement (willing : A → Estate → Prop) :=
  ∃ assign : A → Estate, (∀ i, willing i (assign i)) ∧ ∀ e, ∃ i, assign i = e

def options (i : Three) (e : Estate) := e = .landed ∨ i = .third

theorem no_joint_placement :
    (∀ i, ∃ e, options i e) ∧ (∀ e, ∃ i, options i e) ∧ ¬ Placement options := by
  refine ⟨fun i => ⟨.landed,Or.inl rfl⟩,fun _ => ⟨.third,Or.inr rfl⟩,?_⟩
  rintro ⟨assign,ok,covers⟩
  obtain ⟨i,hi⟩ := covers .trades
  obtain ⟨j,hj⟩ := covers .general
  have one := ok i
  have two := ok j
  rw [hi] at one
  rw [hj] at two
  rcases one with h | rfl
  · cases h
  rcases two with h | rfl
  · cases h
  cases hi.symm.trans hj

theorem opening_a_choice {willing : Three → Estate → Prop}
    (old : ∀ i e, options i e → willing i e) :
    Placement willing ↔ ∃ i, i ≠ .third ∧ (willing i .trades ∨ willing i .general) := by
  constructor
  · rintro ⟨assign,ok,covers⟩
    obtain ⟨i,hi⟩ := covers .trades
    obtain ⟨j,hj⟩ := covers .general
    have one : willing i .trades := hi ▸ ok i
    have two : willing j .general := hj ▸ ok j
    cases i with
    | first => exact ⟨.first,(by intro e; cases e),Or.inl one⟩
    | second => exact ⟨.second,(by intro e; cases e),Or.inl one⟩
    | third =>
      refine ⟨j,?_,Or.inr two⟩
      intro h
      subst j
      cases hi.symm.trans hj
  · rintro ⟨i,diff,offer⟩
    have land := fun i => old i .landed (Or.inl rfl)
    have any := fun e => old .third e (Or.inr rfl)
    let fill := fun x y z : Estate => fun i : Three => match i with
      | .first => x | .second => y | .third => z
    have plan : ∀ x y z, willing .first x → willing .second y →
        (∀ e : Estate, x = e ∨ y = e ∨ z = e) → Placement willing := by
      intro x y z hx hy all
      refine ⟨fill x y z,?_,?_⟩
      · intro j
        cases j
        · exact hx
        · exact hy
        · exact any z
      · intro e
        rcases all e with h | h | h
        · exact ⟨.first,h⟩
        · exact ⟨.second,h⟩
        · exact ⟨.third,h⟩
    cases i with
    | third => exact False.elim (diff rfl)
    | first =>
      rcases offer with h | h
      · exact plan _ _ .general h (land _) (by intro e; cases e <;> simp)
      · exact plan _ _ .trades h (land _) (by intro e; cases e <;> simp)
    | second =>
      rcases offer with h | h
      · exact plan _ _ .general (land _) h (by intro e; cases e <;> simp)
      · exact plan _ _ .trades (land _) h (by intro e; cases e <;> simp)


-- §208。若只问供需双方是否自愿供给，权原甚至不是问题的一个参数。
-- 固定同一产品、同一供者、同一占有者，只让有效契约改变权原。
theorem supply_and_title {h k : Holding A} {d : Pact A}
    (tr : Transfer h d k) (held : h.hands = some d.seller) (two : d.seller ≠ d.buyer)
    (x : X) :
    let need := fun i y => i = d.buyer ∧ y = x
    let make := fun (u : Holding A) i y => u.hands = some i ∧ y = x
    Source need (make h) d.buyer d.seller ∧ Source need (make k) d.buyer d.seller ∧
      ¬ Expresses (fun u => (u.hands, make u)) (fun u => u.title = some d.buyer) := by
  intro need make
  have still : k.hands = h.hands := by cases tr; rfl
  have witness : ∀ u : Holding A, u.hands = some d.seller → Source need (make u) d.buyer d.seller :=
    fun _ e => ⟨x,⟨rfl,rfl⟩,fun eq => two (Option.some.inj (e.symm.trans eq.1)),e,rfl⟩
  have no : h.title ≠ some d.buyer := by
    cases tr with
    | contract valid => exact fun eq => two (Option.some.inj (valid.1.symm.trans eq))
  refine ⟨witness h held,witness k (still.trans held),
    lost_distinction (a := k) (b := h) ?_ (title_before_delivery tr held two).1 no⟩
  exact congrArg (fun o => (o,fun i y => o = some i ∧ y = x)) still

end PhilosophyLean.RightDevelopment.CivilSociety


namespace PhilosophyLean.RightDevelopment.Justice

open PhilosophyLean.Spirit
open PhilosophyLean.RightDevelopment.Family
open PhilosophyLean.RightDevelopment.CivilSociety

variable {A X Y Z : Type}

/-! §§209–212，第207–211页。先把不因信仰或籍贯而剥夺人格
限于持有权利的资格。允许更名，要求合法分配经更名仍合法。 -/
def Relabel (swap : A → A) (f : X → Option A) (x : X) := (f x).map swap

theorem equal_capacity {permitted : (X → Option A) → Prop}
    (closed : ∀ swap : A → A, (∀ i, swap (swap i) = i) →
      ∀ f, permitted f → permitted (Relabel swap f))
    [DecidableEq A] {a : A} (somebody : Wrong.CanHold permitted a) (b : A) :
    Wrong.CanHold permitted b := by
  let swap := fun i => if i = a then b else if i = b then a else i
  have twice : ∀ i, swap (swap i) = i := by
    intro i
    by_cases ea : i = a
    · subst i
      by_cases e : b = a <;> simp [swap,e]
    · by_cases eb : i = b
      · subst i
        simp [swap,ea]
      · simp [swap,ea,eb]
  obtain ⟨f,h,x,fx⟩ := somebody
  exact ⟨_,closed swap twice _ h,x,by simp [Relabel,fx,swap]⟩

-- §§211–212。记载过往判例与给出一条普遍规则之别。
-- 以一种已知规则 r 为准，能由旧记录排除所有与它不合的规则，
-- 恰须每个尚缺的个案被其他限制排除。这里容许任意规则，故须全覆盖。
def Matches (record r s : X → Prop) :=
  ∀ x, record x → (r x ↔ s x)

theorem precedents (record r : X → Prop) :
    (∀ s, Matches record r s → ∀ x, r x ↔ s x) ↔ ∀ x, record x := by
  constructor
  · intro force x
    have h := force (fun y => record y ∧ r y) (fun _ seen =>
      ⟨fun yes => ⟨seen,yes⟩,And.right⟩) x
    have k := force (fun y => r y ∨ ¬ record y) (fun _ seen =>
      ⟨Or.inl,fun q => q.elim id (fun no => False.elim (no seen))⟩) x
    exact Classical.byContradiction (fun absent => absent (h.mp (k.mpr (Or.inr absent))).1)
  · exact fun full _ known x => known x (full x)

-- §213。只保留家庭财产权、是否已经分立以及生活费数额。再给
-- 一个不可由上述项目读出的情感参数。判定请求不等于判定爱。
theorem limits_of_legislation (h : Holding (Owner A)) (a : A) :
    let outward := fun z : (Prop × Nat) × Bool => z.1
    Expresses outward (fun z => SeparateClaim h a z.1.1 z.1.2) ∧
    ¬ Expresses outward (fun z => z.2 = true) := by
  intro outward
  exact ⟨⟨fun data => SeparateClaim h a data.1 data.2,fun _ => Iff.rfl⟩,
    lost_distinction (a := ((True,1),true)) (b := ((True,1),false)) rfl rfl
      (fun e => Bool.noConfusion e)⟩

-- §214。即便上下界均已定，给每个个案选出唯一量仍是另一回事。
def Between (lo hi : X → Nat) (choice : X → Nat) :=
  ∀ x, lo x ≤ choice x ∧ choice x ≤ hi x

theorem bounds_and_decision {lo hi : X → Nat} (consistent : ∀ x, lo x ≤ hi x) :
    (∃ choice, Between lo hi choice) ∧
    ((∀ f g, Between lo hi f → Between lo hi g → ∀ x, f x = g x) ↔
      ∀ x, lo x = hi x) := by
  have low : Between lo hi lo := fun x => ⟨Nat.le_refl _,consistent x⟩
  have high : Between lo hi hi := fun x => ⟨consistent x,Nat.le_refl _⟩
  refine ⟨⟨_,low⟩,fun unique => unique lo hi low high,?_⟩
  intro collapse f g hf hg x
  have upper : hi x ≤ lo x := Nat.le_of_eq (collapse x).symm
  exact Nat.le_antisymm (Nat.le_trans (hf x).2 (Nat.le_trans upper (hg x).1))
    (Nat.le_trans (hg x).2 (Nat.le_trans upper (hf x).1))

-- §§215–216。一部法典在给定范围内完备，既可以处理新事项，
-- 又可保持既有裁定。应用领域用逐次纳入的编号示意。
theorem continuing_code (n : Nat) (r : Nat → Prop) :
    ∃ s t : Nat → Prop, Matches (fun x => x ≤ n) s r ∧
      Matches (fun x => x ≤ n) t r ∧ s (n+1) ∧ ¬ t (n+1) := by
  refine ⟨fun x => r x ∨ n < x,fun x => r x ∧ x ≤ n,?_,?_,
    Or.inr (Nat.lt_succ_self _),fun h => Nat.not_succ_le_self n h.2⟩
  · intro x old
    exact ⟨fun h => h.elim id (fun e => False.elim (Nat.not_lt_of_ge old e)),Or.inl⟩
  · exact fun x old => ⟨And.left,fun yes => ⟨yes,old⟩⟩

-- §217。将“足资证明”限制为按人辨别权原。要增订何种形式，
-- 恰看旧手续尚不能区别的案件。无需把全部私人细节公之于世。
theorem adequate_form (old : Holding A → Y) (extra : Holding A → Z) :
    Adjudicates (fun h => (old h,extra h)) ↔
    ∀ h k, old h = old k → h.title ≠ k.title → extra h ≠ extra k := by
  rw [public_adjudication]
  constructor
  · intro public h k same diff added
    have eq : (old h,extra h) = (old k,extra k) := Prod.ext same added
    apply diff
    cases a : h.title with
    | some i => exact (expresses_iff.mp (public i) h k eq a).symm
    | none =>
      cases b : k.title with
      | none => rfl
      | some i =>
        have e := expresses_iff.mp (public i) k h eq.symm b
        rw [a] at e
        cases e
  · intro separates a
    apply expresses_iff.mpr
    intro h k eq yes
    have same : h.title = k.title := Classical.byContradiction
      (fun diff => separates h k (congrArg Prod.fst eq) diff (congrArg Prod.snd eq))
    exact same.symm.trans yes

-- §218。保持行为外观不变，允许它造成的公共风险随社会的自保能力变化。
-- 若依据只记行为，何时仍能判定某行为在特定处境中有公共风险？
theorem danger_in_context (base : Y) (danger : X → Y → Prop) :
    Expresses (Prod.fst : X × Y → X) (fun z => danger z.1 z.2) ↔
      ∀ x context, danger x context ↔ danger x base := by
  constructor
  · intro known x context
    exact ⟨expresses_iff.mp known (x,context) (x,base) rfl,
      expresses_iff.mp known (x,base) (x,context) rfl⟩
  · exact fun stable => ⟨fun x => danger x base,fun z => (stable z.1 z.2).symm⟩

-- §§219–220。仅将报复中的同一决定改由新的主体署名，
-- 私人报复的反复结构仍可完整照搬。
def Official (court : Z) (p : A × A) := (court,p)

theorem office_alone {a b : A} (diff : a ≠ b) (court : Z)
    {injury : A → A → Prop} (first : injury a b)
    (recurs : ∀ i j, injury i j → injury j i) :
    ¬ ∃ rank : Z × (A × A) → Nat, ∀ n,
      rank (Official court (grievance (a,b) (n+1))) <
      rank (Official court (grievance (a,b) n)) := by
  rintro ⟨rank,h⟩
  exact (Wrong.retaliation_cycle diff first recurs).2.2.2
    ⟨fun p => rank (Official court p),h⟩

-- §§219–221。仅限于返还财物。固定法院裁判后的下一步为依判决交付，
-- 在先前的权原规则下，它消除占有争议，并且重复执行不再改变归属。
theorem executed_order {h k : Holding A} {d : Pact A}
    (tr : Transfer h d k) (held : h.hands = some d.seller) (two : d.seller ≠ d.buyer)
    {view : Holding A → Y} (public : PublicTitle view) :
    ∃ court : Y → A → Prop, (∀ u, Resolves u (court (view u))) ∧
      court (view k) d.buyer ∧ ¬ court (view k) d.seller ∧
      ¬ Resolves k (Claim k) ∧ Resolves (deliver k) (Claim (deliver k)) ∧
      deliver (deliver k) = deliver k := by
  obtain ⟨court,right⟩ := public_adjudication.mpr public
  have buyer := (title_before_delivery tr held two).1
  refine ⟨court,right,(right k d.buyer).mpr buyer,
    fun says => two (Option.some.inj (((right k _).mp says).symm.trans buyer)),
    (competing_grounds tr held two).2.2,?_,rfl⟩
  exact fun _ => ⟨fun claimed => claimed.elim id id,Or.inr⟩

-- §§221–223。程序可以提交证据，仍可无限延期。用严格递减的
-- 期限限制延期的次数。若每次未结都还可继续，终将到达可结案处。
theorem procedural_end {move : X → X → Prop} {done : X → Prop}
    (nextStep : ∀ x, done x ∨ ∃ y, move x y)
    (limit : X → Nat) (decreases : ∀ x y, move x y → limit y < limit x)
    (x : X) : ∃ y, Develops move x y ∧ done y := by
  suffices h : ∀ n z, limit z ≤ n → ∃ y, Develops move z y ∧ done y from
    h _ x (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro z le
    rcases nextStep z with ok | ⟨v,step⟩
    · exact ⟨z,.start,ok⟩
    · exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (decreases _ _ step) le))
  | succ n ih =>
    intro z le
    rcases nextStep z with ok | ⟨v,step⟩
    · exact ⟨z,.start,ok⟩
    · obtain ⟨y,steps,ok⟩ := ih v
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (decreases _ _ step) le))
      exact ⟨y,follow_path (.advance .start step) steps,ok⟩

theorem no_endless_process {move : X → X → Prop}
    (limit : X → Nat) (decreases : ∀ x y, move x y → limit y < limit x) :
    ¬ ∃ path : Nat → X, ∀ i, move (path i) (path (i+1)) := by
  rintro ⟨path,next⟩
  have bound : ∀ n, limit (path n) + n ≤ limit (path 0) := by
    intro n
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      have step := decreases _ _ (next n)
      omega
  have bad := bound (limit (path 0) + 1)
  omega

-- 将未结程序记为 some n，将调解成功记为 none。每一阶段都能
-- 尝试成功，仍不排除每次拖到下一阶段。
def Hearing (x y : Option Nat) :=
  ∃ n, x = some n ∧ (y = none ∨ y = some (n+1))

theorem possible_settlement :
    (∀ n, Develops Hearing (some n) none) ∧
    (∃ path : Nat → Option Nat, ∀ i, Hearing (path i) (path (i+1))) ∧
    ¬ ∃ limit : Option Nat → Nat, ∀ x y, Hearing x y → limit y < limit x := by
  have path : ∀ i, Hearing (some i) (some (i+1)) :=
    fun i => ⟨i,rfl,Or.inr rfl⟩
  exact ⟨fun n => .advance .start ⟨n,rfl,Or.inl rfl⟩,⟨some,path⟩,
    fun ⟨limit,dec⟩ => no_endless_process limit dec ⟨some,path⟩⟩

theorem preliminary_hearing :
    let move := fun x y : Nat => y = x+1
    (∀ x, ∃ y, move x y) ∧
      (∀ y, Develops move 0 y) ∧
      ¬ ∃ y, Develops move 0 y ∧ ¬ ∃ z, move y z := by
  intro move
  refine ⟨fun x => ⟨x+1,rfl⟩,?_,fun ⟨y,_,h⟩ => h ⟨y+1,rfl⟩⟩
  intro y
  induction y with
  | zero => exact .start
  | succ _ ih => exact .advance ih rfl

/-! §§224–228。案件 x 通过证据 view 被认定为一种事实和性质 fact，
再由 law 给出法的结果。公开结果弱于看得出事实认定的过程。
一般函数的可辨别性以判别各值的命题表达，不要求逆推所见的一切。 -/
def Discerns (view : X → Y) (fact : X → Z) :=
  ∀ z, Expresses view (fun x => fact x = z)

theorem discerning_iff (view : X → Y) (fact : X → Z) :
    Discerns view fact ↔ ∀ x y, view x = view y → fact x = fact y := by
  constructor
  · intro see x y same
    exact (expresses_iff.mp (see (fact x)) x y same rfl).symm
  · intro separate z
    exact expresses_iff.mpr (fun x y same ok => (separate x y same).symm.trans ok)

theorem subsumption {view : X → Y} {fact : X → Z} (law : Z → Prop)
    (enough : Discerns view fact) : Expresses view (fun x => law (fact x)) := by
  apply expresses_iff.mpr
  intro x y same yes
  rw [← (discerning_iff view fact).mp enough x y same]
  exact yes

theorem same_result_different_facts :
    let fact := fun x : Bool × Bool => x
    let law := fun z : Bool × Bool => z.1 = true
    Expresses Prod.fst (fun x => law (fact x)) ∧ ¬ Discerns Prod.fst fact := by
  intro fact law
  refine ⟨⟨fun b => b = true,fun _ => Iff.rfl⟩,?_⟩
  intro seen
  have e := (discerning_iff _ _).mp seen (true,true) (true,false) rfl
  exact Bool.noConfusion (congrArg Prod.snd e)

-- §227。案件的报告可完全一致而所据行为不同。若取共同报告为依据，
-- 法律适用仍可能一致，分别认定行为则不可能。
theorem testimony {fact : X → Z} {report : X → A → Y} {x y : X}
    (agree : ∀ i, report x i = report y i) (diff : fact x ≠ fact y) :
    ¬ Discerns report fact ∧ ∀ rule : (A → Y) → Z,
      ¬ (rule (report x) = fact x ∧ rule (report y) = fact y) := by
  have same := funext agree
  exact ⟨fun seen => diff ((discerning_iff _ _).mp seen x y same),fun rule h =>
    diff (h.1.symm.trans ((congrArg rule same).trans h.2))⟩

-- §§224、228。若局外人只看到记录的一种译写，是否仍能知道据以
-- 裁判的事实，恰须译写过程不再合并造成不同认定的记录。
theorem public_understanding {W : Type} {view : X → Y} {fact : X → Z}
    (read : Y → W) (enough : Discerns view fact) :
    Discerns (fun x => read (view x)) fact ↔
    ∀ x y, view x ≠ view y → fact x ≠ fact y → read (view x) ≠ read (view y) := by
  rw [discerning_iff]
  constructor
  · exact fun all x y _ diff eq => diff (all x y eq)
  · intro noLoss x y same
    apply Classical.byContradiction
    intro diff
    exact noLoss x y (fun eq => diff ((discerning_iff _ _).mp enough x y eq)) diff same

-- §229。即使每个权原争议都有正确裁判，仍可能有一件确有生产的
-- 必需品无法合法取得。将§195的抗拒与此处个案司法放在同一物上。
theorem judgment_and_need {a b : A} (diff : a ≠ b) (x : X) :
    let need := fun i y => i = a ∧ y = x
    let make := fun i y => i = b ∧ y = x
    let h : Holding A := ⟨some b,some b⟩
    let permitted := fun (i _ : A) (_ : X) => h.title = some i
    Adjudicates (Holding.title : Holding A → Option A) ∧ Supplied need make a ∧
      ¬ Accessible need make permitted a := by
  intro need make h permitted
  have met : Supplied need make a := fun _ hx => ⟨b,rfl,hx.2⟩
  refine ⟨⟨fun o i => o = some i,fun _ _ => Iff.rfl⟩,met,(blocked_item met permitted).mpr ?_⟩
  exact ⟨x,⟨rfl,rfl⟩,⟨b,rfl,rfl⟩,fun _ _ eq => diff (Option.some.inj eq.symm)⟩

end PhilosophyLean.RightDevelopment.Justice

namespace PhilosophyLean.Spirit.SelfConsciousness

variable {A O C : Type}

/-! GW 9, pp. 116–124.  The following reconstruction keeps apart (i) what the
servile consciousness has achieved, (ii) what is only available “for us,” and
(iii) the additional identifications needed for the transitions to Stoicism,
Scepticism, and the unhappy consciousness. -/

/-- ¶196. Skill extends to some objects and fails on others. -/
theorem skill_over_some_is_not_universal (masters : A → O → Prop) (a : A)
    (someSkill : ∃ o, masters a o) (limit : ∃ o, ¬ masters a o) :
    (∃ x y, masters a x ∧ ¬ masters a y ∧ x ≠ y) ∧ ¬ ∀ o, masters a o := by
  obtain ⟨x,h⟩ := someSkill
  obtain ⟨y,k⟩ := limit
  exact ⟨⟨x,y,h,k,fun e => k (e ▸ h)⟩,fun all => k (all y)⟩

/-- ¶¶194, 196. What trembles is whatever was fixed in consciousness.
    A remaining attachment limits the scope of this experience. -/
theorem partial_fear {D : Type} (fixed shaken : A → D → Prop) (a : A)
    (whole : A → Prop) (depth : ∀ p, whole p → ∀ d, fixed p d → shaken p d)
    (someFear : ∃ d, fixed a d ∧ shaken a d)
    (persists : ∃ d, fixed a d ∧ ¬ shaken a d) :
    (∃ d, fixed a d ∧ shaken a d) ∧ ¬ whole a := by
  obtain ⟨d,h,k⟩ := persists
  exact ⟨someFear,fun w => k (depth a w d h)⟩

/-- ¶197. The servant encounters his own form in the thing and being
    for itself in the lord. The text identifies the two 'for us'.
    A common description follows under that identification. -/
theorem form_for_us (form self : C) (inThing inLord : C → Prop)
    (labour : inThing form) (lordship : inLord self)
    (forUs : form = self) :
    (∃ c, inThing c ∧ inLord c) ∧
      (∀ description : C → Prop, description form ↔ description self) := by
  cases forUs
  exact ⟨⟨_,labour,lordship⟩,fun _ => Iff.rfl⟩

/-- IV B, ¶197, GW 9, 116–117. A concept has determinate content. Hegel locates freedom in
being immediately at one with the content as grasped. In the case of a representation one
would still need to recall separately that it is one's representation. -/
theorem atHomeInTheConcept :
    ∀ (A O C : Type) (thinks atHome freeIn : A → O → Prop) (content : O → C → Prop) (grasps
      immediatelyOwn : A → C → Prop), (∀ (a : A) (o : O), (thinks a o) → (∃ (c : C), (content o c)
      ∧ (grasps a c))) → (∀ (a : A) (c : C), (grasps a c) → (immediatelyOwn a c)) → (∀ (a : A) (o
      : O) (c : C), (content o c) → (immediatelyOwn a c) → (atHome a o)) → (∀ (a : A) (o : O),
      (thinks a o) → (atHome a o) → (freeIn a o)) → (∀ (a : A) (o : O), (thinks a o) → (freeIn a
      o) ∧ (∃ (c : C), (content o c) ∧ (grasps a c) ∧ (immediatelyOwn a c))) := by
  intro A O C thinks atHome freeIn content grasps immediatelyOwn thinking mine together free a o h
  obtain ⟨c,specific,known⟩ := thinking a o h
  have own := mine a c known
  exact ⟨free a o h (together a o c specific own),c,specific,known,own⟩

/-- IV B, ¶200, GW 9, 118. Hegel distinguishes the tasks of the acting and the thinking
individual. When asked for a criterion the Stoic appeals to rationality. Thought abstracted
from the manifold has its determinacy given to it. This is the premise on which Hegel
criticizes the reply. -/
theorem contentForActionAndThought :
    ∀ (C : Type) (suppliedByThought givenFromOutside good trueContent : C → Prop) (guidesAction
      graspsWorld : Prop), (guidesAction → (∃ (c : C), (good c) ∧ (suppliedByThought c))) →
      (graspsWorld → (∃ (c : C), (trueContent c) ∧ (suppliedByThought c))) → (∀ (c : C), (good c)
      ∨ (trueContent c) → (givenFromOutside c)) → (∀ (c : C), (givenFromOutside c) →
      ¬suppliedByThought c) → ¬guidesAction ∧ ¬graspsWorld := by
  intro C suppliedByThought givenFromOutside good trueContent guidesAction graspsWorld action world givenContent external
  constructor
  · intro h
    obtain ⟨c,worth,origin⟩ := action h
    exact external c (givenContent c (Or.inl worth)) origin
  · intro h
    obtain ⟨c,truth,origin⟩ := world h
    exact external c (givenContent c (Or.inr truth)) origin

/-- IV B, ¶¶200–201, GW 9, 118–119. The expression “alien” shifts its application in paragraph
200. A content ceases to stand over against consciousness as an alien being when thought. The
determinate concept retains as alien the very determinacy that it receives. This supplies the
premise about the source of content in the preceding argument. -/
theorem determinacyOfTheGivenConcept :
    ∀ (C D : Type) (thought alienBeing good trueContent suppliedByThought : C → Prop)
      (determinedBy : C → D → Prop) (given : D → Prop) (guidesAction graspsWorld : Prop), (∀ (c :
      C), (good c) ∨ (trueContent c) → (thought c)) → (∀ (c : C), (thought c) → ¬alienBeing c) →
      (∀ (c : C), (thought c) → (∃ (d : D), (determinedBy c d))) → (∀ (c : C) (d : D), (thought c)
      → (determinedBy c d) → (given d)) → (∀ (c : C) (d : D), (determinedBy c d) → (given d) →
      ¬suppliedByThought c) → (guidesAction → (∃ (c : C), (good c) ∧ (suppliedByThought c))) →
      (graspsWorld → (∃ (c : C), (trueContent c) ∧ (suppliedByThought c))) → (∀ (c : C), (thought
      c) → ¬alienBeing c ∧ (∃ (d : D), (determinedBy c d) ∧ (given d))) ∧ ¬guidesAction ∧
      ¬graspsWorld := by
  intro C D thought alienBeing good trueContent suppliedByThought determinedBy given guidesAction graspsWorld considers remove determinate source external action world
  have receives : ∀ c, thought c → ¬alienBeing c ∧ ∃ d, determinedBy c d ∧ given d := by
    intro c h
    obtain ⟨d,specific⟩ := determinate c h
    exact ⟨remove c h,d,specific,source c d h specific⟩
  refine ⟨receives,contentForActionAndThought C suppliedByThought
    (fun c => ∃ d, determinedBy c d ∧ given d) good trueContent guidesAction graspsWorld
    action world (fun c h => (receives c (considers c h)).2) ?_⟩
  intro c h
  obtain ⟨d,specific,received⟩ := h
  exact external c d specific received

/-- IV B, ¶¶202–204, GW 9, 119–120. Hegel names perception and the attempts to hold fast to a
truth in danger of being lost. In scepticism consciousness itself carries out the negative
movement. That movement concerns its own comportment towards what passes for real. -/
theorem negatingHowTheObjectCounts :
    ∀ (A O R : Type) (questions : A → O → Prop) (takesAsReal : A → O → R → Prop) (setsAside : A →
      R → Prop) (a : A), (∀ (o : O), (questions a o) → (∃ (r : R), (takesAsReal a o r))) → (∀ (o :
      O) (r : R), (questions a o) → (takesAsReal a o r) → (setsAside a r)) → (∀ (o : O),
      (questions a o) → (∃ (r : R), (takesAsReal a o r) ∧ (setsAside a r))) := by
  intro A O R questions takesAsReal setsAside a attitude scope o h
  obtain ⟨r,how⟩ := attitude o h
  exact ⟨r,how,scope o r h how⟩

/-- IV B, ¶205, GW 9, 121. Hegel begins with the existence of the utterance that pronounces
absolute vanishing. In the examples that follow, seeing and hearing are activities the speaker
actually engages in. Declaring them null is a judgment of the subject concerning them. -/
theorem speakingAndSeeing :
    ∀ (A E K : Type) (proclaimsVanishing : A → E → Prop) (declaresNull : A → K → Prop) (engages :
      A → K → Prop) (does : A → E → Prop) (occurs : E → Prop) (a : A) (seeing hearing : K), (∃ (e
      : E), (proclaimsVanishing a e)) → (∀ (e : E), (proclaimsVanishing a e) → (does a e)) → (∀ (e
      : E), (does a e) → (occurs e)) → ((declaresNull a seeing) ∧ (declaresNull a hearing)) →
      ((engages a seeing) ∧ (engages a hearing)) → (∃ (e : E), (proclaimsVanishing a e) ∧ (does a
      e) ∧ (occurs e)) ∧ (∀ (k : K), k = seeing ∨ k = hearing → (declaresNull a k) ∧ (engages a
      k)) := by
  intro A E K proclaimsVanishing declaresNull engages does occurs a seeing hearing saying deed actual denial practice
  obtain ⟨e,says⟩ := saying
  have speaks := deed e says
  refine ⟨⟨e,says,speaks,actual e speaks⟩,?_⟩
  intro k casesOf
  rcases casesOf with rfl | rfl
  · exact ⟨denial.1,practice.1⟩
  · exact ⟨denial.2,practice.2⟩

/-- IV B, ¶¶204–205, GW 9, 120–121. The sceptic's tranquillity is sustained in the movement
that makes fixed determinations vanish. Hegel traces the return to contingency to the fact
that this activity of negating always has particular things to deal with. -/
theorem tranquillityInNegation :
    ∀ (A D : Type) (assured : A → Prop) (negates occupiedWith : A → D → Prop) (contingent : D →
      Prop), (∀ (a : A), (assured a) → (∃ (d : D), (contingent d) ∧ (negates a d))) → (∀ (a : A)
      (d : D), (negates a d) → (occupiedWith a d)) → (∀ (a : A), (assured a) → (∃ (d : D),
      (contingent d) ∧ (negates a d) ∧ (occupiedWith a d))) := by
  intro A D assured negates occupiedWith contingent movement concerns a calm
  obtain ⟨d,detail,act⟩ := movement a calm
  exact ⟨d,detail,act,concerns a d act⟩

/-- IV B, ¶205, GW 9, 121. Hegel's second turn is prompted by confronting the sceptic with the
inequality just asserted. The connection between the turns is the particular assertion taken
up again. What returns is the assertion of equality. -/
theorem answeringWhatWasJustSaid :
    ∀ (U : Type) (equalClaim unequalClaim putToSceptic : U → Prop) (answer : U → U → Prop) (u :
      U), (equalClaim u) → (putToSceptic u) → (∀ (x : U), (equalClaim x) → (putToSceptic x) → (∃
      (y : U), (answer y x) ∧ (unequalClaim y))) → (∀ (y : U), (answer y u) → (unequalClaim y) →
      (putToSceptic y)) → (∀ (y : U), (unequalClaim y) → (putToSceptic y) → (∃ (z : U), (answer z
      y) ∧ (equalClaim z))) → (∃ (v w : U), (answer v u) ∧ (unequalClaim v) ∧ (putToSceptic v) ∧
      (answer w v) ∧ (equalClaim w)) := by
  intro U equalClaim unequalClaim putToSceptic answer u given shown first confront second
  obtain ⟨v,vu,inequality⟩ := first u given shown
  have challenge := confront v vu inequality
  obtain ⟨w,wv,equality⟩ := second v inequality challenge
  exact ⟨v,w,vu,inequality,challenge,wv,equality⟩

/-- IV B, ¶¶207–209, GW 9, 122–123. Victory turns into defeat because the ascent is itself the
act of this consciousness. The individual it seeks to be rid of reappears in its very
consciousness of the unchangeable. The quantifiers range over the experience Hegel is
describing. -/
theorem individualityInTheAscent :
    ∀ (A E : Type) (rises consciousOfSelf : A → E → Prop) (presentTo asIndividual : A → E → Prop)
      (a : A), (∀ (e : E), (rises a e) → (consciousOfSelf a e)) → (∀ (e : E), (rises a e) →
      (consciousOfSelf a e) → (asIndividual a e)) → (∀ (e : E), (presentTo a e) → (rises a e)) →
      (∃ (e : E), (presentTo a e)) → (∃ (e : E), (presentTo a e) ∧ (asIndividual a e)) ∧ ¬(∃ (e :
      E), (presentTo a e) ∧ ¬asIndividual a e) := by
  intro A E rises consciousOfSelf presentTo asIndividual a own individual ascent experienced
  have both : ∀ e, presentTo a e → asIndividual a e :=
    fun e h => individual e (ascent e h) (own e (ascent e h))
  obtain ⟨e,h⟩ := experienced
  exact ⟨⟨e,h,both e h⟩,fun ⟨f,p,missing⟩ => missing (both f p)⟩

/-- IV B, ¶¶210–211, GW 9, 123. In the second of Hegel's three descriptions the unchangeable
appears as an individual like the one seeking it. The third says that this individual finds
itself in the unchangeable. Paragraph 211 explicitly limits what has so far emerged to
appearances for the divided consciousness. -/
theorem thisIndividualInTheUnchangeable :
    ∀ (A E : Type) (appearsIn : E → A → Prop) (findsSelf reconciled : A → E → Prop) (a : A) (u v :
      E), (∃ (b : A), (appearsIn u b)) → ¬appearsIn u a → (findsSelf a v) → (∀ (x : A) (e : E),
      (findsSelf x e) → (appearsIn e x) ∧ (reconciled x e)) → (∃ (b : A), b ≠ a ∧ (appearsIn u b))
      ∧ ¬findsSelf a u ∧ u ≠ v ∧ (appearsIn v a) ∧ (reconciled a v) := by
  intro A E appearsIn findsSelf reconciled a u v embodied other found meaning
  obtain ⟨b,there⟩ := embodied
  obtain ⟨own,peace⟩ := meaning a v found
  have notYet : ¬findsSelf a u := fun h => other (meaning a u h).1
  exact ⟨⟨b,fun eq => other (eq ▸ there),there⟩,notYet,fun eq => other (eq.symm ▸ own),own,peace⟩

/-- IV B, ¶¶212–213, GW 9, 123–124. In paragraph 212 taking a sensible individual shape seems
to bring the unchangeable nearer. Hegel locates the obstacle to present union in the very
shape that gave rise to the hope. The restriction concerns the attempt to possess this
sensible individual. -/
theorem hopeAndDistanceInOneShape :
    ∀ (F : Type) (shape groundsHope contingent fulfils : F → Prop), (∃ (f : F), (shape f)) → (∀ (f
      : F), (shape f) → (groundsHope f) ∧ (contingent f)) → (∀ (f : F), (contingent f) → ¬fulfils
      f) → (∃ (f : F), (shape f) ∧ (groundsHope f) ∧ ¬fulfils f) ∧ ¬(∃ (f : F), (shape f) ∧
      (fulfils f)) := by
  intro F shape groundsHope contingent fulfils appears twoSides barrier
  obtain ⟨f,shown⟩ := appears
  obtain ⟨hope,actual⟩ := twoSides f shown
  exact ⟨⟨f,shown,hope,barrier f actual⟩,fun ⟨g,h,done⟩ => barrier g (twoSides g h).2 done⟩

/-- IV B, ¶212, GW 9, 124. Hegel specifies a temporal loss and a continuing spatial distance.
The domain is restricted to the individual manifestation sought by this consciousness. Both
determinations are taken from his account of that relation. -/
theorem distanceOfTheSensibleIndividual :
    ∀ (O T : Type) (sensible : O → Prop) (appeared vanished remote presentHere presentNow : O → T
      → Prop) (before : T → T → Prop) (now : T), (∀ (x : O), (sensible x) → (∃ (t : T), (before t
      now) ∧ (appeared x t) ∧ (remote x t))) → (∀ (x : O) (t : T), (sensible x) → (before t now) →
      (appeared x t) → (vanished x now)) → (∀ (x : O) (t : T), (sensible x) → (before t now) →
      (remote x t) → (remote x now)) → (∀ (x : O), (presentHere x now) → ¬remote x now) → (∀ (x :
      O), (presentNow x now) → ¬vanished x now) → (∀ (x : O), (sensible x) → (∃ (t : T), (before t
      now) ∧ (appeared x t)) ∧ (vanished x now) ∧ (remote x now) ∧ ¬presentHere x now ∧
      ¬presentNow x now) := by
  intro O T sensible appeared vanished remote presentHere presentNow before now past gone persists here current x actual
  obtain ⟨t,earlier,was,far⟩ := past x actual
  have lost := gone x t actual earlier was
  have still := persists x t actual earlier far
  exact ⟨⟨t,earlier,was⟩,lost,still,fun h => here x h still,fun h => current x h lost⟩

end PhilosophyLean.Spirit.SelfConsciousness

namespace PhilosophyLean.RightDevelopment.PublicCare

open PhilosophyLean.Spirit
open PhilosophyLean.RightDevelopment.CivilSociety
open PhilosophyLean.RightDevelopment.EthicalLife
open PhilosophyLean.RightDevelopment.Family

variable {A X W Y : Type}

/-! §230，第226页。承 §229 的 Accessible。把偶然性暂限为任意
一位供者退出。留给需者的另一路供应必须既能生产又准予取得。
题设未计存货、总量、价格，也未把这一条件等同于福利作为权利。 -/
theorem spare_source [DecidableEq A] (need make : A → X → Prop)
    (release : A → A → X → Prop) (a : A) :
    (∀ out, Accessible need (fun j x => make j x ∧ j ≠ out) release a) ↔
    ∀ x, need a x → ∃ i j, i ≠ j ∧ (make i x ∧ release a i x) ∧
                                          make j x ∧ release a j x := by
  constructor
  · intro all x hx
    obtain ⟨i,⟨mi,_⟩,ri⟩ := all a x hx
    obtain ⟨j,⟨mj,diff⟩,rj⟩ := all i x hx
    exact ⟨i,j,Ne.symm diff,⟨mi,ri⟩,mj,rj⟩
  · intro two out x hx
    obtain ⟨i,j,diff,⟨mi,ri⟩,mj,rj⟩ := two x hx
    by_cases h : i = out
    · exact ⟨j,⟨mj,h ▸ Ne.symm diff⟩,rj⟩
    · exact ⟨i,⟨mi,h⟩,ri⟩

-- §§231–234。只问在同一可见条件下统一许可，怎样在所有相容情境
-- 中避免伤害。零容许是解释者的强标准，并非黑格尔给定的处罚界限。
def Cautious (view : W → Y) (harm : W → Prop) (y : Y) :=
  ∀ w, view w = y → ¬ harm w

theorem greatest_safe_rule (view : W → Y) (harm : W → Prop) (allow : Y → Prop) :
    (∀ w, allow (view w) → ¬ harm w) ↔ ∀ y, allow y → Cautious view harm y :=
  ⟨fun safe _ ok w eq => safe w (eq.symm ▸ ok),
   fun all w ok => all _ ok w rfl⟩

-- §233。伤害可能发生，也可能不发生。若不查情境，宁可不误放
-- 便不能放过每一无害情形。较细的记录何时恰能弥补，交给下节。
theorem contingent_effect {view : W → Y} {harm : W → Prop} {u v : W}
    (same : view u = view v) (bad : harm u) (fine : ¬ harm v) :
    (¬ Cautious view harm (view v)) ∧
    ¬ ∃ allow : Y → Prop, (∀ w, allow (view w) → ¬ harm w) ∧
      (∀ w, ¬ harm w → allow (view w)) := by
  have blocked : ¬ Cautious view harm (view v) := fun ok => ok u same bad
  exact ⟨blocked,fun ⟨allow,safe,all⟩ =>
    blocked ((greatest_safe_rule _ _ allow).mp safe _ (all v fine))⟩

-- §§234–236。加上共同调查取得的另一项资料，准确区分有害与
-- 无害恰须它能把原先混在一起的两类情境区分开。
theorem joint_inquiry {Z : Type} (view : W → Y) (extra : W → Z) (harm : W → Prop) :
    (∀ w, ¬ harm w → Cautious (fun v => (view v,extra v)) harm (view w,extra w)) ↔
    ∀ u v, view u = view v → harm u → ¬ harm v → extra u ≠ extra v := by
  constructor
  · intro all u v same hu hv eq
    exact all v hv u (Prod.ext same eq) hu
  · intro test v hv u eq hu
    exact test u v (congrArg Prod.fst eq) hu hv (congrArg Prod.snd eq)

-- §236。举同一批货的标示和实情。任一项单独可知都不够。
theorem label_and_goods :
    let wrong := fun w : Bool × Bool => w.1 ≠ w.2
    ¬ Expresses Prod.fst wrong ∧ ¬ Expresses Prod.snd wrong ∧
      ∀ w, ¬ wrong w → Cautious (fun v : Bool × Bool => (v.1,v.2)) wrong (w.1,w.2) := by
  intro wrong
  refine ⟨lost_distinction (a := (true,false)) (b := (true,true)) rfl
      (by decide) (fun h => h rfl),
    lost_distinction (a := (true,false)) (b := (false,false)) rfl
      (by decide) (fun h => h rfl), (joint_inquiry Prod.fst Prod.snd wrong).mpr ?_⟩
  intro u v eq bad good e
  exact good (Prod.ext eq e ▸ bad)

-- §236 附释。最终达致平衡，仍可给出长于任一既定期限的缺口。
-- 假定自行恢复和动用公共储备都足以终止短缺。
def Lack (recovery reserve t : Nat) := t < recovery ∧ t < reserve

theorem duration (deadline : Nat) :
    ∃ r, (∀ s t, r ≤ t → ¬ Lack r s t) ∧ Lack r r deadline ∧
      (∀ t, Lack r deadline t → Lack r r t) ∧ ¬ Lack r deadline deadline := by
  exact ⟨deadline+1,by unfold Lack; omega,by unfold Lack; omega,
    by unfold Lack; omega,by unfold Lack; omega⟩

-- §§237–239。假定资本、训练、健康是全部门槛，
-- 尚须多少培训才有至少一种可行职业。健康另列，无法由培训补足。
theorem training (capital skill budget : Nat) (cost level : X → Nat)
    (fit : X → Prop) :
    (∃ x n, n ≤ budget ∧ fit x ∧ OpenTo capital (skill+n) cost level x) ↔
    ∃ x, fit x ∧ cost x ≤ capital ∧ level x - skill ≤ budget := by
  unfold OpenTo
  constructor
  · rintro ⟨x,n,h,hx,c,t⟩
    exact ⟨x,hx,c,by omega⟩
  · rintro ⟨x,hx,c,h⟩
    exact ⟨x,level x - skill,h,hx,c,by omega⟩

-- §§240–241。接 §174。若单凭削减其他开支求得供养，
-- 充要条件是资源本来足够。下一步给出至少须削减的量，保留教育和抚养。
theorem saving (estate food school spent : Nat) :
    (∃ cut, cut ≤ spent ∧ Provides estate food school (spent - cut)) ↔
    food + school ≤ estate := by
  constructor
  · rintro ⟨cut,_,ok⟩
    exact ((provision_boundary _ _ _ _).mp ok).1
  · intro adequate
    exact ⟨spent,Nat.le_refl _,(provision_boundary _ _ _ _).mpr ⟨adequate,by omega⟩⟩

theorem least_cut {estate food school spent cut : Nat} (within : cut ≤ spent)
    (adequate : food + school ≤ estate) :
    Provides estate food school (spent - cut) ↔ food + school + spent - estate ≤ cut := by
  rw [provision_boundary]
  omega

-- §242。每个需要分别有可能得不到捐助，无须假定所有人同时停捐。
-- 用同一个缺额衡量救济，未把关爱本身折价。
theorem common_relief (need grant : A → Nat) (gift : W → A → Nat)
    (uncertain : ∀ i, ∃ w, gift w i = 0) :
    (∀ w i, need i ≤ grant i + gift w i) ↔ ∀ i, need i ≤ grant i := by
  constructor
  · intro sure i
    obtain ⟨w,empty⟩ := uncertain i
    have paid := sure w i
    rw [empty,Nat.add_zero] at paid
    exact paid
  · exact fun all w i => Nat.le_trans (all i) (Nat.le_add_right _ _)

-- §§243–244。把新增收益和社会所需的改变分开。用统一的
-- 开始收入考察一群人的共同处境。没有从行业发展演绎工资差额。
theorem unequal_growth (ordinary gain wage rise : Nat)
    (lags : wage < rise) (leads : rise < gain) :
    let earning := fun i : Bool => ordinary + if i then gain else wage
    earning false < ordinary + rise ∧ ordinary + rise < earning true ∧
    ordinary + ordinary < earning false + earning true ∧
    earning true - earning false = gain - wage := by
  intro earning
  simp [earning]
  omega

-- §244。即使保留整个收入分布及必要生活水平，同一资料也可伴随
-- 不同的权利感及荣誉感。此例只检验仅凭收入作出的归类。
theorem honour_and_income (earning : A → Nat) (floor : Nat) (group : A → Prop)
    (many : ∃ i, group i) (below : ∀ i, group i → earning i < floor) :
    ¬ Expresses (fun _ : A → Prop => (earning,floor))
       (fun lost => ∀ i, group i → earning i < floor ∧ lost i) := by
  obtain ⟨i,hi⟩ := many
  exact lost_distinction (a := fun _ => True) (b := fun _ => False) rfl
    (fun j hj => ⟨below j hj,trivial⟩) (fun all => (all i hi).2)

-- §245 说消费不足的那些人本身也从事生产。这里先分别给出新增产量和
-- 新增消费，检验两者相差多少才会增加过剩。二者如何随就业而变仍待给定。
theorem excess_grows {output demand : Nat} (prior : demand ≤ output)
    (extra absorbed : Nat) :
    output - demand < output + extra - (demand + absorbed) ↔ absorbed < extra := by
  omega

-- §245 论直接供养时还问以自己的活动维持生活所关涉的独立感与荣誉。
-- Plan 只核算缺口与过剩，另试两法并用。每单位报酬恰增一单位产品是本例的假定。
def Plan (gap output demand absorbed cap gift earned : Nat) :=
  gift ≤ cap ∧ gap ≤ gift + earned ∧
  output + earned - (demand + absorbed) ≤ output - demand

theorem relief_condition {output demand : Nat} (prior : demand ≤ output)
    (gap absorbed cap : Nat) :
    (∃ gift earned, Plan gap output demand absorbed cap gift earned) ↔
      gap - absorbed ≤ cap := by
  unfold Plan
  constructor
  · rintro ⟨gift,earned,h,meet,stays⟩
    omega
  · intro room
    exact ⟨gap-absorbed,absorbed,room,by omega⟩

-- §245。把新增吸收设为零或缺口本身，只选两个数作检验。前一例不能补足缺口，
-- 后一例可取报酬等于缺口。其他数值可用 relief_condition 逐一判断。
theorem work_alone {output demand gap : Nat} (prior : demand ≤ output) (want : 0 < gap) :
    (¬ ∃ gift earned, Plan gap output demand 0 0 gift earned) ∧
      ∃ earned, Plan gap output demand gap 0 0 earned := by
  refine ⟨fun ok => ?_,gap,?_⟩
  · have h := (relief_condition prior gap 0 0).mp ok
    omega
  · unfold Plan
    omega

-- §§246–248。两地各有过剩。若转出量都成为对方的流入量，且
-- 总吸收未变，交互外销不能使双方的未吸收量同时下降。
theorem reciprocal_exports (s₁ s₂ x y : Nat) :
    s₁ + y - x < s₁ → s₂ ≤ s₂ + x - y := by
  omega

end PhilosophyLean.RightDevelopment.PublicCare

namespace PhilosophyLean.RightDevelopment.Incorporation

open PhilosophyLean.Spirit
open PhilosophyLean.RightDevelopment.EthicalLife

variable {A G X : Type}

/-! §§249–251。只在一种共同事务上区分外在结果与置为自己的目的。
各人各做相同的工作，同时改变的是对所从事事务的意愿。 -/
theorem outward_order (x : X) :
    let d := fun (_ : Bool) => Deed.mk (fun y => y = x) (fun _ => True) (fun y => y = x)
    (∀ i, Realised (d i) (fun y => y = x)) ∧
      Practised d (fun _ y => y = x) x ∧
      ¬ Practised d (fun _ y => y ≠ x) x := by
  intro d
  exact ⟨fun _ => (practice_required (fun _ => Iff.rfl)).mpr
    (fun _ eq => ⟨eq,trivial⟩),⟨true,rfl,rfl,trivial,rfl⟩,fun ⟨_,no,_⟩ => no rfl⟩

-- §252。两人各有合格的行业，各行业仅余一席。只有当两人
-- 合起来能去两个不同的行业，才不必争同一席。未设人人有入会权。
theorem two_vacancies (fit : Bool → G → Prop) (ready : ∀ a, ∃ g, fit a g) :
    (∃ choose : Bool → G, (∀ a, fit a (choose a)) ∧ choose false ≠ choose true) ↔
    ∃ g h, g ≠ h ∧ (∃ i, fit i g) ∧ ∃ j, fit j h := by
  have assign : ∀ g h, g ≠ h → fit false g → fit true h →
      ∃ choose : Bool → G, (∀ a, fit a (choose a)) ∧ choose false ≠ choose true := by
    intro g h ne a b
    refine ⟨fun i => if i then h else g,?_,ne⟩
    intro i
    cases i
    · exact a
    · exact b
  constructor
  · rintro ⟨choose,ok,diff⟩
    exact ⟨_,_,diff,⟨_,ok false⟩,_,ok true⟩
  · rintro ⟨g,h,ne,⟨i,hg⟩,j,hh⟩
    obtain ⟨a,ha⟩ := ready false
    obtain ⟨b,hb⟩ := ready true
    by_cases ab : a = b
    · subst b
      have use : ∀ u, u ≠ a → ∀ k, fit k u →
          ∃ choose : Bool → G, (∀ t, fit t (choose t)) ∧ choose false ≠ choose true := by
        intro u diff k hu
        cases k
        · exact assign u a diff hu hb
        · exact assign a u (Ne.symm diff) ha hu
      by_cases ga : g = a
      · exact use h (fun e => ne (ga.trans e.symm)) j hh
      · exact use g ga i hg
    · exact assign a b ab ha hb

-- §§252–254。固定行业，只看合格者的能力是否可从会籍辨出。
-- 不合格者不能入会。只要还有不合格者，名额限制就可能使落选
-- 不能成为不胜任的证据。入会者的肯定证明仍然有效。
theorem credential {member fit : A → Prop} (screen : ∀ i, member i → fit i)
    (untrained : ∃ j, ¬ fit j) :
    Expresses member fit ↔ ∀ i, fit i → member i := by
  constructor
  · intro seen i hi
    by_cases inGuild : member i
    · exact inGuild
    obtain ⟨j,hj⟩ := untrained
    have eq : member i = member j :=
      propext ⟨fun h => False.elim (inGuild h),fun h => False.elim (hj (screen j h))⟩
    exact False.elim (hj (expresses_iff.mp seen i j eq hi))
  · intro all
    exact ⟨id,fun i => ⟨screen i,all i⟩⟩

-- §§251、255–256。沿行业内部共同关系检验一项局部共识
-- 能否普遍化。行业交叠时，同一人的判断须仍是同一个判断。
def Fellow (member : A → G → Prop) (i j : A) :=
  ∃ g, member i g ∧ member j g

theorem purpose_across_branches (member : A → G → Prop) :
    (∀ p : A → Prop, (∀ g i j, member i g → member j g → p i → p j) →
      ∀ i j, p i → p j) ↔ ∀ i j, Develops (Fellow member) i j := by
  constructor
  · intro all i j
    exact all (Develops (Fellow member) i)
      (fun g _ _ ha hb path => .advance path ⟨g,ha,hb⟩) i j .start
  · intro paths p agrees i j hi
    exact execution_and_purpose.mp (paths i j) p hi
      (fun a b ha ⟨g,x,y⟩ => agrees g a b x y ha)

-- 没有局外人，且每个团体至少有两人，仍可彼此隔离。
-- 这是对 corporate_limit 的加强，反例不依赖任何一人被遗漏。
theorem all_assisted :
    let member := fun (i : Bool × Bool) (g : Bool) => i.1 = g
    let helps := fun (g : Bool) (i : Bool × Bool) => i.1 = g
    (∀ i, ProtectedBy member helps i) ∧
      (∀ g, ∃ i j, i ≠ j ∧ member i g ∧ member j g) ∧
      ¬ ∀ i j, Develops (Fellow member) i j := by
  intro member helps
  refine ⟨fun i => ⟨i.1,rfl,rfl⟩, fun g => ⟨(g,false),(g,true),?_,rfl,rfl⟩,?_⟩
  · exact fun eq => Bool.noConfusion (congrArg Prod.snd eq)
  · intro paths
    have across := (purpose_across_branches member).mpr paths (fun i => i.1 = false)
      (fun _ _ _ ig jg h => jg.trans (ig.symm.trans h))
    exact Bool.noConfusion (across (false,false) (true,true) rfl)

end PhilosophyLean.RightDevelopment.Incorporation

namespace PhilosophyLean.RightDevelopment.StateIdea

open PhilosophyLean.Spirit
open PhilosophyLean.RightDevelopment.EthicalLife

variable {A X W : Type}

/-! §§257–258、260。每一共同事务都由某人明知而意愿并实际做成，
和每一成员都如此参与某项共同事务，量词次序有别。再限制后一项
须与本人的特殊利益相连。下面两个反例都不靠无人或无事成立。 -/
def Engaged (d : A → Deed X) (wants interest : A → X → Prop) (common : X → Prop) (a : A) :=
  ∃ x, common x ∧ interest a x ∧ wants a x ∧ Imputed (d a) x

theorem projects_without_participation :
    let act := fun a : Bool => Deed.mk (fun _ : Bool => a = true)
      (fun _ => True) (fun _ => True)
    let all := fun (_ _ : Bool) => True
    let end₁ := fun (_ : Bool) => True
    (∀ x, Practised act all x ↔ end₁ x) ∧ Engaged act all all end₁ true ∧
      ¬ Engaged act all all end₁ false := by
  intro act all end₁
  exact ⟨fun x => ⟨fun _ => trivial, fun _ => ⟨true,trivial,rfl,trivial,trivial⟩⟩,
    ⟨true,trivial,trivial,trivial,rfl,trivial,trivial⟩,
    fun ⟨_,_,_,_,no,_⟩ => Bool.noConfusion no⟩

theorem participation_without_projects :
    let act := fun _ : Bool => Deed.mk (fun x : Bool => x = true)
      (fun _ => True) (fun _ => True)
    let all := fun (_ _ : Bool) => True
    let common := fun (_ : Bool) => True
    (∀ i, Engaged act all all common i) ∧ ¬ Practised act all false := by
  intro act all common
  exact ⟨fun _ => ⟨true,trivial,trivial,trivial,rfl,trivial,trivial⟩,
    fun ⟨_,_,no,_⟩ => Bool.noConfusion no⟩

-- §258 附释。对已订约而尚未交付的物，所有人都赞同沿用当前
-- 占有者，且他比买方更强。即使将两项合用，也无法应付订约前后。
-- 对同一权原争议的检验不等同于判定国家的正当性。
theorem consent_and_force [DecidableEq A] {h k : Holding A} {d : Pact A} (tr : Transfer h d k)
    (held : h.hands = some d.seller) (two : d.seller ≠ d.buyer) :
    ∃ (vote : A → Option A) (rank : A → Nat),
      (∀ a, vote a = some d.seller) ∧ rank d.buyer < rank d.seller ∧
      ¬ ∃ rule : Option A → (A → Option A) → (A → Nat) → A → Prop,
        Resolves h (rule h.hands vote rank) ∧ Resolves k (rule k.hands vote rank) := by
  refine ⟨fun _ => h.hands, fun a => if a = d.seller then 1 else 0,
    fun _ => held,by simp [Ne.symm two],?_⟩
  rintro ⟨rule,before,after⟩
  cases tr with
  | contract valid =>
    have now : (stipulate h d).title = some d.seller :=
      (after d.seller).mp ((before d.seller).mpr valid.1)
    exact two (Option.some.inj now.symm)

-- §258 脚注第248页。不得索取他人不欠的东西，究竟可以索取
-- 什么，还须有独立确定的债务。容许范围越窄，满足格言越容易。
theorem natural_maxim (claim : A → X → Prop) (i : A) (x : X) (spared : ¬ claim i x) :
    ∃ debt₁ debt₂ : A → X → Prop,
      (∀ j y, claim j y → debt₁ j y) ∧ (∀ j y, claim j y → debt₂ j y) ∧
      ¬ debt₁ i x ∧ debt₂ i x := by
  exact ⟨claim,fun j y => claim j y ∨ (j = i ∧ y = x),
    fun _ _ => id,fun _ _ => Or.inl,spared,Or.inr ⟨rfl,rfl⟩⟩

-- §258 脚注第249页。以给付额检验只要存在征收权就不再有任何
-- 私产的推论。两种税基，同一应缴额，余额不同。税率不预设。
theorem same_levy (due : Nat) :
    ∃ exhausted retained : Nat, due ≤ exhausted ∧ due ≤ retained ∧
      exhausted - due = 0 ∧ 0 < retained - due ∧
      ¬ Expresses (fun stock => Nat.min due stock) (fun stock => 0 < stock - due) := by
  refine ⟨due,due+1,by omega,by omega,by omega,by omega,?_⟩
  exact lost_distinction (a := due+1) (b := due) (by simp [Nat.min_eq_left (Nat.le_succ due)]) (by omega) (by omega)

-- §§155、261。同一主体总有权利也总有义务，与二者在同一关系
-- 中相合有别。若每一领域的义务链都能在本领域折回，即可得到后者。
def Within (due : X → A → A → Prop) :=
  ∀ x i, HasRight (due x) i ↔ HasDuty (due x) i

theorem local_reciprocity {due : X → A → A → Prop}
    (cycles : ∀ x, Returnable (due x)) :
    Within due ∧
      ∀ i, HasRight (fun a b => ∃ x, due x a b) i ↔
           HasDuty (fun a b => ∃ x, due x a b) i := by
  have same : Within due := fun x => circulation (cycles x)
  refine ⟨same, fun i => ⟨?_,?_⟩⟩
  · rintro ⟨j,x,h⟩
    obtain ⟨k,r⟩ := (same x i).mp ⟨j,h⟩
    exact ⟨k,x,r⟩
  · rintro ⟨j,x,h⟩
    obtain ⟨k,r⟩ := (same x i).mpr ⟨j,h⟩
    exact ⟨k,x,r⟩

theorem cross_sphere :
    let due := fun x i j : Bool => i = x ∧ j = !x
    let total := fun a b => ∃ x, due x a b
    (∀ i, HasRight total i ∧ HasDuty total i) ∧ ¬ Within due := by
  intro due total
  refine ⟨fun i => ⟨⟨!i,!i,rfl,by cases i <;> rfl⟩,⟨!i,i,rfl,rfl⟩⟩,?_⟩
  intro same
  obtain ⟨_,_,eq⟩ := (same false false).mpr ⟨true,rfl,rfl⟩
  exact Bool.noConfusion eq

-- 同一关系中的相互义务可有不同内容，例取给付与保护两种事项。
theorem unlike_performances :
    let gives := fun i j x : Bool => j = !i ∧ x = i
    let due := fun i j => ∃ x, gives i j x
    (∀ i, HasRight due i ∧ HasDuty due i) ∧
      ∀ i j x, gives i j x → ¬ gives j i x := by
  intro gives due
  refine ⟨fun i => ⟨⟨!i,!i,by cases i <;> rfl,rfl⟩,⟨!i,i,rfl,rfl⟩⟩,?_⟩
  rintro i j x ⟨ji,xi⟩ ⟨_,xj⟩
  exact (Bool.not_eq_self i).mp (ji.symm.trans (xj.symm.trans xi))

-- §§264–268。把可信赖理解为所有正常的后继场合都兼顾两方面
-- 的利益。有限记录里再加一次非日常的表态，仍无法判定此条件。
def Trustworthy (step : W → W → Prop) (privateEnd common : W → Prop) (w : W) :=
  After step (fun v => privateEnd v ∧ common v) w

theorem two_interests (step : W → W → Prop) (own publicEnd : W → Prop) (w : W) :
    Trustworthy step own publicEnd w ↔
      (∃ keep, keep w ∧ ClosedUnder step keep ∧ ∀ v, keep v → own v) ∧
      (∃ keep, keep w ∧ ClosedUnder step keep ∧ ∀ v, keep v → publicEnd v) := by
  rw [← stable_practice,← stable_practice]
  exact ⟨fun h => ⟨fun v p => (h v p).1, fun v p => (h v p).2⟩,
    fun h v p => ⟨h.1 v p,h.2 v p⟩⟩

theorem exceptional_pledge (n : Nat) :
    let nextDay := fun i j : Nat => j = i+1
    let record := fun (w : Bool × (Nat → Prop)) => (w.1,fun t => t ≤ n ∧ w.2 t)
    ¬ Expresses record (fun w => Trustworthy nextDay w.2 (fun _ => True) n) := by
  intro nextDay record
  obtain ⟨p,q,both,ok,bad⟩ := no_finite_test n
  apply lost_distinction (a := (true,p)) (b := (true,q))
  · refine Prod.ext rfl ?_
    funext t
    exact propext ⟨fun h => ⟨h.1,(both t h.1).2⟩,fun h => ⟨h.1,(both t h.1).1⟩⟩
  · exact fun v path => ⟨ok v path,trivial⟩
  · exact fun h => bad (fun v path => (h v path).1)

end PhilosophyLean.RightDevelopment.StateIdea

namespace PhilosophyLean.RightDevelopment.PublicFaith

open PhilosophyLean.Spirit

variable {C S F A W : Type}

/-! §270 附释，第258–273页，对读 §360。假设共同的原则 c
不随两个领域的特殊事项 s、f 变化，而且这些事项可以独立变化。
在这项补设下，两种形式都足以表达的恰为只关乎共同原则的内容。
没有从两个三元组的投影推出原则的真假或两种意识形式的生成。 -/
def civilView (w : C × S × F) := (w.1,w.2.1)
def faithView (w : C × S × F) := (w.1,w.2.2)

theorem shared_principle (content : C × S × F → Prop) :
    (Expresses civilView content ∧ Expresses faithView content) ↔
      Expresses Prod.fst content := by
  constructor
  · intro both
    apply expresses_iff.mpr
    rintro ⟨c,s,f⟩ ⟨d,t,g⟩ (eq : c = d) yes
    subst d
    have through : Connected civilView faithView (c,s,f) (c,t,g) :=
      .chain (.civil (b := (c,s,g)) rfl) (.religious rfl)
    exact common_truth.mp both _ _ through yes
  · intro one
    exact ⟨expresses_iff.mpr (fun a b same => expresses_iff.mp one a b
      (congrArg (Prod.fst : C × S → C) same)), expresses_iff.mpr (fun a b same =>
      expresses_iff.mp one a b (congrArg (Prod.fst : C × F → C) same))⟩

-- 宗教确信能确认一条共同原则，尚不必能裁定据以执行的个案。
-- 国家可区分个案，未必能据此判断个人内心。取三项能分别变化的情形。
theorem distinct_matters :
    let principle := fun w : Bool × Bool × Bool => w.1 = true
    let order := fun w => principle w ∧ w.2.1 = true
    let conviction := fun w => principle w ∧ w.2.2 = true
    (Expresses civilView principle ∧ Expresses faithView principle) ∧
    Expresses civilView order ∧ ¬ Expresses faithView order ∧
    Expresses faithView conviction ∧ ¬ Expresses civilView conviction := by
  intro principle order conviction
  exact ⟨(shared_principle principle).mpr ⟨fun c => c = true,fun _ => Iff.rfl⟩,
    ⟨fun z => z.1 = true ∧ z.2 = true,fun _ => Iff.rfl⟩,
    lost_distinction (a := (true,true,true)) (b := (true,false,true)) rfl
      ⟨rfl,rfl⟩ (fun h => Bool.noConfusion h.2),
    ⟨fun z => z.1 = true ∧ z.2 = true,fun _ => Iff.rfl⟩,
    lost_distinction (a := (true,true,true)) (b := (true,true,false)) rfl
      ⟨rfl,rfl⟩ (fun h => Bool.noConfusion h.2)⟩

-- 第263–264页。只就给付考察以他项代偿。每人原负担一份，
-- 有 excused 份改以另一方式给付。另有可补位的容量，公共需要
-- 可小于总数。数量界限并未给出成员资格或宽容义务的界限。
theorem substitutions {total excused need reserve : Nat}
    (within : excused ≤ total) (feasible : need ≤ total) :
    (∃ replacements, replacements ≤ reserve ∧ replacements ≤ excused ∧
      need ≤ total - excused + replacements) ↔ excused ≤ total - need + reserve := by
  constructor
  · rintro ⟨n,_,_,_⟩
    omega
  · intro bound
    exact ⟨need - (total-excused),by omega⟩

/-! 第264–265页脚注。分别表示公民权利获承认和形成相应的
自我理解。只模拟经由前者到后者的一条路径，存在权利之外的
独立路径时，封闭结论需重查。第二条规则只许转变，未规定必变。 -/
inductive Recognition (prior : Bool) : Bool × Bool → Bool × Bool → Prop where
  | grant (b : Bool) : (prior = false ∨ b = true) →
      Recognition prior (false,b) (true,b)
  | acquire : Recognition prior (true,false) (true,true)
  | wait (s) : Recognition prior s s

theorem conditions_of_inclusion (prior : Bool) :
    Develops (Recognition prior) (false,false) (true,true) ↔ prior = false := by
  constructor
  · intro path
    cases prior
    · rfl
    · have stuck : ClosedUnder (Recognition true) (fun s => s = (false,false)) := by
        intro i j start transition
        subst i
        cases transition with
        | grant _ ok => rcases ok with a | b <;> contradiction
        | wait => rfl
      have eq := execution_and_purpose.mp path (fun s => s = (false,false)) rfl stuck
      exact Bool.noConfusion (congrArg Prod.fst eq)
  · intro ok
    exact .advance (.advance .start (.grant false (Or.inl ok))) .acquire

-- 教义作为内心确信与同一教义的公开宣讲不是同一层次。
-- 将公开事项作为国家规则的全部输入，规则可执行恰在它不因
-- 未进入公开事项的内心差别而改变时。
theorem inward_limit (rule : S × F → Prop) :
    Expresses Prod.fst rule ↔ ∀ s f g, rule (s,f) → rule (s,g) := by
  rw [expresses_iff]
  constructor
  · exact fun all s f g => all (s,f) (s,g) rfl
  · rintro all ⟨s,f⟩ ⟨t,g⟩ (h : s = t)
    subst t
    exact all s f g

-- 所教内容、是否公开、是否涉及公共规范。此处只借用前述两个投影，
-- 它们各略去一项。课税及司法等管辖权
-- 另论。公开与涉及公共规范缺一时，不把教义本身归为公共争议。
theorem teaching_is_expression :
    let dispute := fun w : Bool × Bool × Bool => w.2.1 = true ∧ w.2.2 = true
    Expresses Prod.snd dispute ∧ ¬ Expresses Prod.fst dispute ∧
    ¬ Expresses civilView dispute ∧ ¬ Expresses faithView dispute := by
  intro dispute
  exact ⟨⟨fun z => z.1 = true ∧ z.2 = true,fun _ => Iff.rfl⟩,
    lost_distinction (a := (true,true,true)) (b := (true,false,true)) rfl
      ⟨rfl,rfl⟩ (fun h => Bool.noConfusion h.1),
    lost_distinction (a := (true,true,true)) (b := (true,true,false)) rfl
      ⟨rfl,rfl⟩ (fun h => Bool.noConfusion h.2),
    lost_distinction (a := (true,true,true)) (b := (true,false,true)) rfl
      ⟨rfl,rfl⟩ (fun h => Bool.noConfusion h.1)⟩

-- 第272–273页。若不同教会的人同属一个政治共同体，任一教会
-- 的会籍均不能充当该共同体的充分必要标志。这是共时的判别。
theorem no_single_church {citizen : A → Prop} {church : A → F} {i j : A}
    (a : citizen i) (b : citizen j) (different : church i ≠ church j) :
    ¬ ∃ c, ∀ k, citizen k ↔ church k = c := by
  rintro ⟨_,all⟩
  exact different (((all i).mp a).trans ((all j).mp b).symm)

-- 另造只有一个教会、法律按公共情形分别处置的例子。职权可区分，
-- 没有写进实现这种分工的历史条件，故不能由此裁断历史必要性。
theorem one_community :
    let church := fun _ : Bool => ()
    let entitled := fun x : Bool => x = true
    (∀ i j, church i = church j) ∧ Expresses id entitled ∧ ¬ Expresses church entitled :=
  ⟨fun _ _ => rfl,⟨fun x => x = true,fun _ => Iff.rfl⟩,
    lost_distinction (a := true) (b := false) rfl rfl (fun h => Bool.noConfusion h)⟩

end PhilosophyLean.RightDevelopment.PublicFaith

namespace PhilosophyLean.RightDevelopment.Constitution

open PhilosophyLean.Spirit
open PhilosophyLean.RightDevelopment.EthicalLife
open PhilosophyLean.RightDevelopment.Justice

variable {A I X Y Z : Type}

/-! §§269、271–272、285–286。i 依赖 j，意指 i 要继续运作，
前一轮须有 j 提供的条件。can 仅记录本部门自己的能力。对每个
有限轮次均能维持，比在某一时刻所有部门恰都存在强。 -/
def Running (needs : I → I → Prop) (can : I → Prop) : Nat → I → Prop
  | 0, i => can i
  | n+1, i => can i ∧ ∀ j, needs i j → Running needs can n j

def Lasting (needs : I → I → Prop) (can : I → Prop) (i : I) :=
  ∀ n, Running needs can n i

theorem continuous_operation (needs : I → I → Prop) (can : I → Prop) (i : I) :
    Lasting needs can i ↔ ∀ j, Develops needs i j → can j := by
  constructor
  · intro alive j path
    have closed : ClosedUnder needs (Lasting needs can) :=
      fun _ b h edge n => (h (n+1)).2 b edge
    exact (execution_and_purpose.mp path _ alive closed) 0
  · intro all n
    have inductionStep : ∀ j, Develops needs i j → Running needs can n j := by
      induction n with
      | zero => exact all
      | succ n ih =>
        exact fun j path => ⟨all j path,fun _ edge => ih _ (.advance path edge)⟩
    exact inductionStep i .start

-- 检验“一个环节的维持保证另一个环节的维持”。允许各部门的
-- 独立能力任意变化。这一量化是从保证反推依赖路径的关键。
theorem guarantees (needs : I → I → Prop) (i j : I) :
    (∀ can, Lasting needs can i → Lasting needs can j) ↔ Develops needs i j := by
  constructor
  · intro all
    have atI := (continuous_operation needs (Develops needs i) i).mpr (fun _ => id)
    exact all (Develops needs i) atI 0
  · intro ij can alive
    exact (continuous_operation _ _ _).mpr fun k jk =>
      (continuous_operation _ _ _).mp alive k (follow_path ij jk)

-- 三个环节组成循环。各部门没有对称的直接依赖，仍能相互保证。
theorem circle_of_offices :
    let r := fun i j => EthicalLife.next i = j
    (∀ i j, r i j → ¬ r j i) ∧ ∀ can i j, Lasting r can i → Lasting r can j := by
  intro r
  refine ⟨indirect_return.2.2,fun can i j => (guarantees r i j).mpr ?_ can⟩
  have path : j = i ∨ j = EthicalLife.next i ∨ j = EthicalLife.next (EthicalLife.next i) := by
    cases i <;> cases j <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
      exact Or.inr (Or.inr rfl)
  rcases path with rfl | rfl | rfl
  · exact .start
  · exact .advance .start rfl
  · exact .advance (.advance .start (show r i (EthicalLife.next i) from rfl)) rfl

-- §§272–273。若共同决定必须得到两个方面同意，它们都有阻止
-- 单独决定的能力。仍不能仅凭这种相互否决推断已经停摆或必将停摆。
theorem mutual_veto :
    let approve := fun (a b : Bool) (x : Bool) => a = x ∧ b = x
    (∀ a x, ∃ b, ¬ approve a b x) ∧ (∀ b x, ∃ a, ¬ approve a b x) ∧
      (∀ a b, (∃ x, approve a b x) ↔ a = b) := by
  intro approve
  exact ⟨fun _ x => ⟨!x,fun h => (Bool.not_eq_self x).mp h.2⟩,
    fun _ x => ⟨!x,fun h => (Bool.not_eq_self x).mp h.1⟩,
    fun a _ => ⟨fun ⟨_,ax,bx⟩ => ax.trans bx.symm,fun eq => ⟨a,rfl,eq.symm⟩⟩⟩

-- §§273–274。修宪程序可使某一安排合法到达，仍可能得不到承认。
-- 从一开始就获承认的安排出发，检验承认能否在每次修宪中保持。
theorem accepted_revisions (amend : X → X → Prop) (accepted : X → Prop) (x : X)
    (recognised : accepted x) :
    (∀ y, Develops amend x y → accepted y) ↔
    ∀ u v, Develops amend x u → accepted u → amend u v → accepted v := by
  constructor
  · exact fun h _ _ path _ step => h _ (.advance path step)
  · intro extend y path
    induction path with
    | start => exact recognised
    | advance p step ih => exact extend _ _ p ih step

-- §§275–277。职权有客观资格条件。若有人不合格，而且任意指定
-- 受让人都能取得职权，就会抵触这一条件。只适用于可任意让渡的
-- 所有权读法，并未穷尽各类私权。
theorem office_and_sale {h : Holding A} {fit : A → Prop} {a b : A}
    (holds : h.title = some a) (skilled : fit a) (bar : ¬ fit b) :
    a ≠ b ∧ ∃ d : Pact A, d.buyer = b ∧ Agreed d ∧ d.alienable ∧
      (∃ k, Transfer h d k) ∧
      ¬ ∀ k, Transfer h d k → ∀ i, k.title = some i → fit i := by
  let d : Pact A := ⟨a,b,fun _ => True,True,True⟩
  have tr : Transfer h d (stipulate h d) := .contract ⟨holds,⟨trivial,trivial,trivial⟩,trivial⟩
  exact ⟨fun eq => bar (eq ▸ skilled),d,rfl,⟨trivial,trivial,trivial⟩,trivial,
    ⟨_,tr⟩,fun all => bar (all _ tr b rfl)⟩

/-- §278. The dependence of an office on the whole is at stake even
    when its concrete exercise has been assigned to an individual.
    The two exclusions in this description concern the standing of
    the office, not an official's discretion on a particular occasion. -/
def InternalSovereignty (office : A → Prop)
    (independent privateWill : A → Prop) :=
  ∀ i, office i → ¬ independent i ∧ ¬ privateWill i

theorem public_functions (office independent privateWill : A → Prop) :
    InternalSovereignty office independent privateWill ↔
    (∀ i, office i → ¬ independent i) ∧ (∀ i, office i → ¬ privateWill i) := by
  constructor
  · intro h
    constructor
    · exact fun i u => (h i u).1
    · exact fun i u => (h i u).2
  · rintro ⟨h,k⟩ i u
    constructor
    · exact h i u
    · exact k i u

/-- §279. The subjectivity of the final decision and its separate,
    personal embodiment are two steps. The latter is a premise Hegel
    uses in identifying the individual monarch. -/
theorem decisive_subject (decisive personal : X → Prop)
    (embodies : A → X → Prop)
    (decision : ∃ m, decisive m)
    (subjectivity : ∀ m, decisive m → personal m)
    (individual : ∀ m, personal m → ∃ a, embodies a m) :
    ∃ a m, decisive m ∧ personal m ∧ embodies a m := by
  obtain ⟨m,h⟩ := decision
  have s := subjectivity m h
  obtain ⟨a,k⟩ := individual m s
  exact ⟨a,m,h,s,k⟩

/-- §280. Hegel describes this transition as speculative.
    The last step records his specification of natural immediacy
    as determination by birth. -/
theorem birth (monarch immediate natural byBirth : A → Prop)
    (simple : ∀ a, monarch a → immediate a)
    (nature : ∀ a, immediate a → natural a)
    (designation : ∀ a, natural a → byBirth a) :
    ∀ a, monarch a → byBirth a := by
  intro a h
  have i := simple a h
  have n := nature a i
  have b := designation a n
  exact b

/-- §281. A vacancy, a fixed succession, and the resulting exclusion
    of factional competition for the throne. The implication in the
    second premise is Hegel's claim about this consequence. -/
theorem vacancy (vacant fixed rivalry : X → Prop)
    (succession : ∀ x, vacant x → fixed x)
    (effect : ∀ x, vacant x → fixed x → ¬ rivalry x) :
    ¬ ∃ x, vacant x ∧ rivalry x := by
  rintro ⟨x,v,r⟩
  exact effect x v (succession x v) r

/-- §281 remark. For an argument invoking public welfare, Hegel
    distinguishes the end invoked from the middle terms by which
    a particular conclusion is reached. The alternative middle
    terms and their results are given, not generated by the proof. -/
def Consequence (admissible : X → Prop)
    (yields : X → A → Prop) (a : A) :=
  ∃ m, admissible m ∧ yields m a

theorem different_consequences (admissible : X → Prop)
    (yields : X → A → Prop)
    (heredity : A)
    (caseFor : Consequence admissible yields heredity)
    (other : ∃ m a, admissible m ∧ yields m a ∧ a ≠ heredity) :
    Consequence admissible yields heredity ∧
    ¬ ∀ a, Consequence admissible yields a → a = heredity := by
  obtain ⟨m,a,h,k,d⟩ := other
  refine ⟨caseFor,?_⟩
  intro unique
  exact d (unique a ⟨m,h,k⟩)

/-- §282. Trace the attribution of the power of pardon.
    The premise about undoing names the power of spirit as
    exercised through forgiving and forgetting. -/
theorem right_of_pardon (sovereign undo pardon : A → Prop)
    (manifest : ∀ a, sovereign a → undo a)
    (exercise : ∀ a, undo a → pardon a)
    (prerogative : ∀ a, undo a → sovereign a) :
    (∀ a, sovereign a → pardon a) ∧
    (∀ a, ¬ sovereign a → ¬ undo a) := by
  constructor
  · intro a h
    exact exercise a (manifest a h)
  · intro a h u
    exact h (prerogative a u)

/-- §§283–284. Advisers lay before the monarch the matter for
    decision together with its objective grounds. Here the relation
    'submitted' records a particular officer and a particular case.
    The responsibility in question attaches to the objective part. -/
theorem advice (submitted objective accountable : A → X → Prop)
    (brief : ∀ a x, submitted a x → objective a x)
    (answer : ∀ a x, objective a x → accountable a x) :
    ∀ x, (∃ a, submitted a x) →
      ∃ a, submitted a x ∧ objective a x ∧ accountable a x := by
  intro x reports
  obtain ⟨a,h⟩ := reports
  have o := brief a x h
  exact ⟨a,h,o,answer a x o⟩

/-- §284. Hegel restricts this accountability to the advisory
    bodies and persons. The role of making the final decision as
    such is outside the advisory role. The formula is about those
    capacities, even where the same person does other things.
    It records the constitutional argument as Hegel gives it. -/
theorem final_capacity (advisory accountable : A → Prop)
    (finalRole : A)
    (limit : ∀ a, accountable a → advisory a)
    (distinct : ¬ advisory finalRole) :
    ¬ accountable finalRole ∧
    ∀ a, accountable a → a ≠ finalRole := by
  have exempt : ¬ accountable finalRole := by
    intro h
    exact distinct (limit finalRole h)
  refine ⟨exempt,?_⟩
  intro a h equal
  exact exempt (equal ▸ h)

end PhilosophyLean.RightDevelopment.Constitution

namespace PhilosophyLean.Spirit.Passage

/-- IV B, ¶¶222–223, GW 9, 128–129. Paragraph 222 calls giving thanks the individual's own
doing. The two occurrences of agency belong to the deed and to the act of thanking for it. The
movement thus returns to individuality even in the acknowledgment meant to set it aside. -/
theorem givingThanksIsAnAct :
    ∀ (A E : Type) (thanksFor : A → A → E → E → Prop) (performed credited feelsOwnActivity : A → E
      → Prop) (a u : A), (∀ (e t : E), (thanksFor a u e t) → (credited u e) ∧ (performed a t)) →
      (∀ (e : E), (performed a e) → (feelsOwnActivity a e)) → (∃ (e t : E), (performed a e) ∧
      (thanksFor a u e t)) → (∃ (e t : E), (performed a e) ∧ (credited u e) ∧ (thanksFor a u e t)
      ∧ (performed a t) ∧ (feelsOwnActivity a t)) := by
  intro A E thanksFor performed credited feelsOwnActivity a u meaning feels offered
  obtain ⟨e,t,done,gives⟩ := offered
  obtain ⟨credit,act⟩ := meaning e t gives
  exact ⟨e,t,done,credit,gives,act,feels t act⟩

/-- IV B, ¶¶227–229, GW 9, 129–130. Hegel speaks of relinquishing the freedom of decision and
with it the guilt of the action. The inference records the standpoint of this consciousness.
The objective side of action is discussed separately. -/
theorem decisionAndResponsibility :
    ∀ (A E : Type) (follows entrusts shiftsGuilt : A → A → E → Prop) (decidesForItself : A → E →
      Prop) (i : A), (∀ (m : A) (e : E), (follows i m e) → (entrusts i m e)) → (∀ (m : A) (e : E),
      (entrusts i m e) → ¬decidesForItself i e ∧ (shiftsGuilt i m e)) → (∀ (e : E), (∃ (m : A),
      (follows i m e)) → ¬decidesForItself i e ∧ (∃ (m : A), (follows i m e) ∧ (shiftsGuilt i m
      e))) := by
  intro A E follows entrusts shiftsGuilt decidesForItself i obeys decision e counsel
  obtain ⟨m,acts⟩ := counsel
  obtain ⟨notOwn,responsible⟩ := decision m e (obeys m e acts)
  exact ⟨notOwn,m,acts,responsible⟩

/-- IV B–V, ¶¶230–231, GW 9, 131–132. In paragraph 230 the positive significance of
relinquishing the individual will is explicit at the level of the concept. For this
consciousness it is the will of the other extreme conveyed as counsel. Universal here concerns
the will posited in the act of renunciation. -/
theorem universalWillAsCounsel :
    ∀ (E M : Type) (sacrifices givesUpWill universalInItself takenAsAnothers seesAsOwn : E → Prop)
      (advises : M → E → Prop), (∀ (e : E), (sacrifices e) → (givesUpWill e)) → (∀ (e : E),
      (givesUpWill e) → (universalInItself e) ∧ (takenAsAnothers e)) → (∀ (e : E),
      (takenAsAnothers e) → ¬seesAsOwn e ∧ (∃ (m : M), (advises m e))) → (∀ (e : E), (sacrifices
      e) → (universalInItself e) ∧ ¬seesAsOwn e ∧ (∃ (m : M), (advises m e))) := by
  intro E M sacrifices givesUpWill universalInItself takenAsAnothers seesAsOwn advises sacrifice meaning mediation e act
  obtain ⟨positive,other⟩ := meaning e (sacrifice e act)
  exact ⟨positive,mediation e other⟩

/-- V A a, ¶¶251–252, GW 9, 143–144. After the example of electricity Hegel turns to acid and
base. The point of the neutral product is that their relation belongs to their very being.
Separation cannot give them the standing of a tooth or claw that one can point out on its own. -/
theorem acidAndBaseInTheProcess :
    ∀ (M P : Type) (opposed : M → M → Prop) (enters : M → P → Prop) (neutralProduct : P → Prop)
      (remainsSeparate : M → P → Prop) (acid base : M), (opposed acid base) → (∀ (a b : M),
      (opposed a b) → (∃ (p : P), (enters a p) ∧ (enters b p) ∧ (neutralProduct p))) → (∀ (x : M)
      (p : P), (enters x p) → (neutralProduct p) → ¬remainsSeparate x p) → (∃ (p : P), (enters
      acid p) ∧ (enters base p) ∧ (neutralProduct p) ∧ ¬remainsSeparate acid p ∧ ¬remainsSeparate
      base p) := by
  intro M P opposed enters neutralProduct remainsSeparate acid base pair common change
  obtain ⟨p,a,b,product⟩ := common acid base pair
  exact ⟨p,a,b,product,change acid p a product,change base p b product⟩

/-- V A a, ¶¶267–271, GW 9, 151–153. Paragraph 270 argues for the inseparability of reflection
and reaction. Paragraph 271 compares the enlargement of a hole with the increase in what has
been removed. Treating both magnitudes as the magnitude of one and the same reality is the
additional premise for Hegel's quantitative conclusion. -/
theorem reflectionAndReaction :
    ∀ (E M : Type) (sensitive irritable reflects reacts organic : E → Prop) (sensitivity
      irritability magnitude : E → M) (grows : M → M → Prop), (∀ (e : E), (sensitive e) →
      (reflects e) ∧ (reacts e)) → (∀ (e : E), (irritable e) → (reacts e) ∧ (reflects e)) → (∀ (e
      : E), (reflects e) → (reacts e) → (organic e)) → (∀ (e : E), (organic e) → (sensitivity e) =
      (magnitude e)) → (∀ (e : E), (organic e) → (irritability e) = (magnitude e)) → (∀ (e : E),
      (sensitive e) ∨ (irritable e) → (organic e) ∧ (sensitivity e) = (irritability e)) ∧ (∀ (e f
      : E), (organic e) → (organic f) → ((grows ((sensitivity e)) ((sensitivity f))) ↔ (grows
      ((irritability e)) ((irritability f))))) := by
  intro E M sensitive irritable reflects reacts organic sensitivity irritability magnitude grows first second unity measureS measureI
  have same : ∀ e, organic e → sensitivity e = irritability e :=
    fun e h => (measureS e h).trans (measureI e h).symm
  constructor
  · intro e h
    have both : reflects e ∧ reacts e := h.elim (first e) (fun i => (second e i).symm)
    have active := unity e both.1 both.2
    exact ⟨active,same e active⟩
  · intro e f left right
    rw [same e left,same f right]

/-- V A c, ¶335, GW 9, 185–186. The murderer in Hegel's example also has other traits and
other elevations and depressions. In paragraph 335 the arbitrary choice runs both from the
disposition to the sites and back from a site to the traits. Eligibility records only this
choice under the stated rule. -/
theorem freedomOfPairingSitesAndTraits :
    ∀ (A S T : Type) (hasSite : A → S → Prop) (hasTrait : A → T → Prop) (eligible : T → S → Prop)
      (a : A) (s r : S) (murderous other : T), s ≠ r → murderous ≠ other → (hasSite a s) →
      (hasSite a r) → (hasTrait a murderous) → (hasTrait a other) → (∀ (t : T) (p : S), (hasTrait
      a t) → (hasSite a p) → (eligible t p)) → ¬(∀ (p : S), (eligible murderous p) → p = s) ∧ ¬(∀
      (t : T), (eligible t s) → t = murderous) := by
  intro A S T hasSite hasTrait eligible a s r murderous other sites traits first second urge another pair
  exact ⟨fun unique => sites (unique r (pair murderous r urge second)).symm,
    fun unique => traits (unique other (pair other s another first)).symm⟩

/-- V A c, ¶¶337–338, GW 9, 186–187. Hegel recalls that actual occurrences provided the
observer with the ground for the law. In the conflicting observation a mere possibility now
counts for as much. The proof keeps the proposed mark fixed and distinguishes what the
observer reports from the explanation supplied after the fact. -/
theorem unfulfilledDispositionAndTheLaw :
    ∀ (A M : Type) (marked : A → M → Prop) (actual disposition undeveloped : A → Prop) (m : M), (∃
      (a : A), (marked a m) ∧ (actual a)) → (∃ (a : A), (marked a m) ∧ ¬actual a) → (∀ (a : A),
      (marked a m) → ¬actual a → (disposition a) ∧ (undeveloped a)) → (∃ (a b : A), a ≠ b ∧
      (marked a m) ∧ (marked b m) ∧ (actual a) ∧ (disposition b) ∧ (undeveloped b) ∧ ¬actual b) ∧
      ¬(∀ (a : A), (marked a m) → (actual a)) := by
  intro A M marked actual disposition undeveloped m original conflicting excuse
  obtain ⟨a,first,trait⟩ := original
  obtain ⟨b,second,absent⟩ := conflicting
  obtain ⟨possible,latent⟩ := excuse b second absent
  have different : a ≠ b := fun eq => absent (eq ▸ trait)
  exact ⟨⟨a,b,different,first,second,trait,possible,latent,absent⟩,fun law => absent (law b second)⟩

/-- V B a, ¶¶362–363, GW 9, 199–200. Hegel specifies the end as the realization of this
individual self in an other. What actually becomes an object for the self is the unity of both
independent self-consciousnesses. This is the sense in which attaining the end sublates it. -/
theorem theEndAttainedInEnjoyment :
    ∀ (A E : Type) (enjoysWith united : A → A → E → Prop) (realized appearsAlone universal : A → E
      → Prop), (∀ (a b : A) (e : E), (enjoysWith a b e) → (realized a e) ∧ (united a b e)) → (∀ (a
      b : A) (e : E), (united a b e) → ¬appearsAlone a e ∧ (universal a e)) → (∀ (a b : A) (e :
      E), (enjoysWith a b e) → (realized a e) ∧ ¬appearsAlone a e ∧ (universal a e)) := by
  intro A E enjoysWith united realized appearsAlone universal pleasure content a b e h
  obtain ⟨achieved,both⟩ := pleasure a b e h
  exact ⟨achieved,content a b e both⟩

/-- V C a, ¶¶413–414, GW 9, 224–225. For the consciousness Hegel calls honest, the
disappearance of the work itself can count as its doing. The individual provoked others to
bring it about. Hegel compares the satisfaction with a naughty child's pleasure at being the
cause of the slap received. -/
theorem satisfactionInTheVanishingWork :
    ∀ (A W : Type) (produces provokesOthers countsAsOwn satisfied : A → W → Prop) (destroyed : W →
      Prop) (a : A), (∃ (w : W), (produces a w) ∧ (destroyed w) ∧ (provokesOthers a w)) → (∀ (w :
      W), (destroyed w) → (provokesOthers a w) → (countsAsOwn a w)) → (∀ (w : W), (countsAsOwn a
      w) → (satisfied a w)) → (∃ (w : W), (produces a w) ∧ (destroyed w) ∧ (countsAsOwn a w) ∧
      (satisfied a w)) := by
  intro A W produces provokesOthers countsAsOwn satisfied destroyed a loss prompted pleasure
  obtain ⟨w,made,gone,caused⟩ := loss
  have own := prompted w gone caused
  exact ⟨w,made,gone,own,pleasure w own⟩

/-- V C c, ¶430, GW 9, 233. Hegel considers the community of goods as a way to make provision
general and lasting. What is at issue is the share each needs. The incompatibility is
conditional on needs requiring different shares. Equality here concerns shares under the
proposed principle of division. -/
theorem divisionInTheCommunityOfGoods :
    ∀ (A S : Type) (fits : A → S → Prop) (share : A → S) (a b : A), (∀ (s : S), (fits a s) → ¬fits
      b s) → ((∀ (x : A), (fits x ((share x)))) → (share a) ≠ (share b)) ∧ ((share a) = (share b)
      → ¬(∀ (x : A), (fits x ((share x))))) := by
  intro A S fits share a b differ
  have unequal : (∀ x, fits x (share x)) → share a ≠ share b := by
    intro exactNeed same
    have h := exactNeed b
    rw [← same] at h
    exact differ (share a) (exactNeed a) h
  exact ⟨unequal,fun same all => unequal all same⟩

/-- V C c, ¶431, GW 9, 233–234. Hegel says that equality with all is contained in my being
recognized and calls it the opposite of exclusion. The last conditional isolates the step from
equal standing in recognition to the exclusion of another from this particular thing. -/
theorem recognitionAndExclusionInProperty :
    ∀ (A O : Type) (owns excluded : A → O → Prop) (acknowledges : A → A → O → Prop) (equalStanding
      : A → A → Prop) (a b : A) (o : O), a ≠ b → (owns a o) → (∀ (x : A), x ≠ a → (owns a o) →
      (acknowledges x a o) ∧ (excluded x o)) → (∀ (x : A), (acknowledges x a o) → (equalStanding a
      x)) → ((equalStanding a b) ∧ (excluded b o)) ∧ ((∀ (x : A), (equalStanding a x) → ¬excluded
      x o) → False) := by
  intro A O owns excluded acknowledges equalStanding a b o distinct title property parity
  obtain ⟨recognition,out⟩ := property b (Ne.symm distinct) title
  have equal := parity b recognition
  exact ⟨⟨equal,out⟩,fun opposite => opposite b equal out⟩

/-- V C c, ¶437, GW 9, 236–237. Hegel calls a change of view free of contradiction and
compares it with the shift involved in making a gift. The other's title is already the basis
of the relation of deposit. The two claims apply to the custodian's changed view and to the
deposit respectively. -/
theorem changeOfViewAboutADeposit :
    ∀ (D : Type) (deposit belongsToOther treatsAsOthers keeps consistentWithView respectsTitle : D
      → Prop), (∀ (x : D), (deposit x) → (belongsToOther x)) → (∀ (x : D), (keeps x) →
      ¬treatsAsOthers x → (consistentWithView x)) → (∀ (x : D), (belongsToOther x) → (keeps x) →
      ¬respectsTitle x) → (∃ (x : D), (deposit x) ∧ (keeps x) ∧ ¬treatsAsOthers x) → (∃ (x : D),
      (belongsToOther x) ∧ (consistentWithView x) ∧ ¬respectsTitle x) ∧ ¬(∀ (x : D),
      (consistentWithView x) → (respectsTitle x)) := by
  intro D deposit belongsToOther treatsAsOthers keeps consistentWithView respectsTitle basis coherent violation instanceOf
  obtain ⟨x,held,retained,revised⟩ := instanceOf
  have owner := basis x held
  have fits := coherent x retained revised
  have breach := violation x owner retained
  exact ⟨⟨x,owner,fits,breach⟩,fun all => breach (all x fits)⟩

/-- VI A a, ¶¶452–453, GW 9, 244–245. Hegel corrects his own wording in paragraph 452. The
family snatches its member from destruction, or more precisely takes the deed of destruction
upon itself, since the dissolution is necessary. The dead individual is thereby raised to
universal individuality. -/
theorem theFamilyTakesOverTheDeed :
    ∀ (A E : Type) (kin : A → A → Prop) (naturalEnd necessaryDissolution raised : A → E → Prop)
      (buries takesOver : A → A → E → Prop) (consciousAct : A → E → Prop) (r d : A) (e : E), (kin
      r d) → (naturalEnd d e) → (necessaryDissolution d e) → (buries r d e) → (∀ (x y : A) (t :
      E), (kin x y) → (buries x y t) → (necessaryDissolution y t) → (takesOver x y t)) → (∀ (x y :
      A) (t : E), (takesOver x y t) → (consciousAct x t)) → (∀ (x y : A) (t : E), (naturalEnd y t)
      → (takesOver x y t) → (consciousAct x t) → (raised y t)) → (naturalEnd d e) ∧ (takesOver r d
      e) ∧ (consciousAct r e) ∧ (raised d e) := by
  intro A E kin naturalEnd necessaryDissolution raised buries takesOver consciousAct r d e relation endOfLife necessity burial assumes action elevates
  have deed := assumes r d e relation burial necessity
  have aware := action r d e deed
  exact ⟨endOfLife,deed,aware,elevates r d e endOfLife deed aware⟩

/-- VI A b, ¶¶469–471, GW 9, 255–256. Hegel distinguishes a right that lay hidden from what
happens with Antigone. She already knows the opposing power and takes it to be force and
wrong. The accomplished deed reverses this estimate. Acknowledgment is of a power in her own
ethical essence. -/
theorem acknowledgingTheInjuredLaw :
    ∀ (A L D : Type) (knowsBefore regardsAsForce ownsAsLaw : A → L → Prop) (does acknowledgesGuilt
      : A → D → Prop) (injures revealsPower : D → L → Prop) (a : A) (l : L) (d : D), (knowsBefore
      a l) → (regardsAsForce a l) → (does a d) → (injures d l) → (∀ (x : D) (m : L), (injures x m)
      → (revealsPower x m)) → (∀ (b : A) (x : D) (m : L), (does b x) → (revealsPower x m) →
      (ownsAsLaw b m)) → (∀ (b : A) (x : D) (m : L), (does b x) → (injures x m) → (ownsAsLaw b m)
      → (acknowledgesGuilt b x)) → (knowsBefore a l) ∧ (regardsAsForce a l) ∧ (ownsAsLaw a l) ∧
      (acknowledgesGuilt a d) := by
  intro A L D knowsBefore regardsAsForce ownsAsLaw does acknowledgesGuilt injures revealsPower a l d knew estimate act hurt shows reverses guilt
  have owned := reverses a d l act (shows d l hurt)
  exact ⟨knew,estimate,owned,guilt a d l act hurt owned⟩

/-- VI A b, ¶473, GW 9, 256–257. Paragraph 473 characterizes the government as the simple self
of the spirit of the people and explicitly excludes a doubling of its individuality. Birth
order supplies a natural difference which has no force as a distinction of right for the
brothers. -/
theorem equalRightOfTheBrothers :
    ∀ (A : Type) (brothers earlier equalRight : A → A → Prop) (claims governs : A → Prop) (a b :
      A), (brothers a b) → (earlier a b) → (claims a) → (∀ (x y : A), (earlier x y) → x ≠ y) → (∀
      (x y : A), (brothers x y) → (earlier x y) → (equalRight x y)) → (∀ (x y : A), (equalRight x
      y) → (claims x) → (claims y)) → (∀ (x y : A), (governs x) → (governs y) → x = y) →
      (equalRight a b) ∧ (claims b) ∧ ¬(∀ (x : A), (claims x) → (governs x)) := by
  intro A brothers earlier equalRight claims governs a b kin order first distinct parity same unity
  have right := parity a b kin order
  have second := same a b right first
  exact ⟨right,second,fun all => distinct a b order (unity a b (all a first) (all b second))⟩

/-- VI A b, ¶¶473–474, GW 9, 257–258. The brothers have destroyed each other when the
government distinguishes the defender from the attacker. Paragraph 474 locates the root of the
public spirit's strength in what the public law has dishonoured. The punishment is taken from
this narrative. -/
theorem denialOfTheLastHonour :
    ∀ (C A : Type) (attacks : A → C → Prop) (deniesHonour violatesPiety : C → A → Prop)
      (restsOnPiety underminesItself : C → Prop) (city : C) (brother : A), (attacks brother city)
      → (restsOnPiety city) → (∀ (a : A), (attacks a city) → (deniesHonour city a)) → (∀ (a : A),
      (deniesHonour city a) → (violatesPiety city a)) → (∀ (a : A), (restsOnPiety city) →
      (violatesPiety city a) → (underminesItself city)) → (deniesHonour city brother) ∧
      (violatesPiety city brother) ∧ (underminesItself city) := by
  intro C A attacks deniesHonour violatesPiety restsOnPiety underminesItself city brother attack root punishment breach loss
  have refusal := punishment brother attack
  have wrong := breach brother refusal
  exact ⟨refusal,wrong,loss brother root wrong⟩

/-- VI B I a, ¶¶496–498, GW 9, 271–272. Individual action is subjected to obedience, while
wealth affords enjoyment. Assessed in terms of universal essence, state power organizes and
sustains common action, while enjoyment of wealth is transient and individual. Both modes of
judgment employ the principle given in paragraph 496. -/
theorem twoJudgmentsOfStateAndWealth :
    ∀ (P S : Type) (findsSelf findsOpposite good bad : S → P → Prop) (individual substantial : S)
      (state wealth : P), (findsOpposite individual state) → (findsSelf individual wealth) →
      (findsSelf substantial state) → (findsOpposite substantial wealth) → (∀ (s : S) (p : P),
      (findsSelf s p) → (good s p)) → (∀ (s : S) (p : P), (findsOpposite s p) → (bad s p)) → ((bad
      individual state) ∧ (good individual wealth)) ∧ ((good substantial state) ∧ (bad substantial
      wealth)) := by
  intro P S findsSelf findsOpposite good bad individual substantial state wealth obeys enjoys organized passing positive negative
  exact ⟨⟨negative individual state obeys,positive individual wealth enjoys⟩,
    ⟨positive substantial state organized,negative substantial wealth passing⟩⟩

/-- VI B I a, ¶¶499–501, GW 9, 272–273. In paragraph 499 the modes of judging are themselves
judged. Both measures are moments of actual consciousness. Hegel now distinguishes the shapes
according to how each relates to both powers and spells out their conduct in paragraphs 500
and 501. -/
theorem judgingTheRelationItself :
    ∀ (A P : Type) (findsSelf findsOpposite serves thanks hates despises : A → P → Prop) (noble
      base : A → Prop) (state wealth : P), (∀ (a : A), (noble a) → (findsSelf a state) ∧
      (findsSelf a wealth)) → (∀ (a : A), (base a) → (findsOpposite a state) ∧ (findsOpposite a
      wealth)) → (∀ (a : A), (findsSelf a state) → (serves a state)) → (∀ (a : A), (findsSelf a
      wealth) → (thanks a wealth)) → (∀ (a : A), (findsOpposite a state) → (hates a state)) → (∀
      (a : A), (findsOpposite a wealth) → (despises a wealth)) → (∀ (a : A), (noble a) → (serves a
      state) ∧ (thanks a wealth)) ∧ (∀ (a : A), (base a) → (hates a state) ∧ (despises a wealth)) := by
  intro A P findsSelf findsOpposite serves thanks hates despises noble base state wealth first second obey grateful enemy contempt
  constructor
  · intro a h
    obtain ⟨s,w⟩ := first a h
    exact ⟨obey a s,grateful a w⟩
  · intro a h
    obtain ⟨s,w⟩ := second a h
    exact ⟨enemy a s,contempt a w⟩

/-- VI B II a, ¶549, GW 9, 297–298. Hegel qualifies “only through” with “or rather, not
without.” The activity of the community is an essential moment of the spirit of the community.
The correction explicitly concerns whether this activity can be made the only ground of the
essence. -/
theorem activityOfTheCommunity :
    ∀ (E A : Type) (asSpirit : E → Prop) (produces acts soleGround : A → E → Prop) (alsoInItself :
      E → Prop) (community : A), (∀ (e : E), (asSpirit e) → (produces community e) ∧ (alsoInItself
      e)) → (∀ (e : E), (produces community e) → (acts community e)) → (∀ (e : E), (alsoInItself
      e) → ¬soleGround community e) → (∀ (e : E), (asSpirit e) → (acts community e) ∧ ¬soleGround
      community e) ∧ (∀ (e : E), ¬acts community e → ¬asSpirit e) := by
  intro E A asSpirit produces acts soleGround alsoInItself community spirit activity further
  have both := fun e h => And.intro (activity e (spirit e h).1) (further e (spirit e h).2)
  exact ⟨both,fun e absent h => absent (both e h).1⟩

/-- VI B II a, ¶¶569–571, GW 9, 308–310. In paragraph 570 enlightenment criticizes the
disproportion between a single fast and the intended liberation from enjoyment as such.
Paragraph 571 turns to enlightenment's emphasis on the inner intention. Hegel observes that
this leaves out the actual accomplishment. The proof applies both considerations to the stated
aim of showing oneself free. -/
theorem theScopeOfRenunciation :
    ∀ (A E : Type) (renounces merelyParticular : A → E → Prop) (aims remainsAttached showsFreedom
      intentionAlone carriedOut : A → Prop), (∀ (a : A) (e : E), (renounces a e) →
      (merelyParticular a e) → (remainsAttached a)) → (∀ (a : A), (showsFreedom a) →
      ¬remainsAttached a ∧ (carriedOut a)) → (∀ (a : A), (intentionAlone a) → ¬carriedOut a) → (∀
      (a : A) (e : E), (aims a) → (renounces a e) → (merelyParticular a e) → (aims a) ∧
      (remainsAttached a) ∧ ¬showsFreedom a) ∧ (∀ (a : A), (aims a) → (intentionAlone a) → (aims
      a) ∧ ¬carriedOut a ∧ ¬showsFreedom a) := by
  intro A E renounces merelyParticular aims remainsAttached showsFreedom intentionAlone carriedOut partialAct freedom inward
  constructor
  · intro a e goal abstains limited
    have still := partialAct a e abstains limited
    exact ⟨goal,still,fun h => (freedom a h).1 still⟩
  · intro a goal only
    have omitted := inward a only
    exact ⟨goal,omitted,fun h => omitted (freedom a h).2⟩

/-- VI B III, ¶591, GW 9, 320. In paragraph 591 the government appears as the victorious
faction through what it actually does. The will confronting it has yet to act. Hegel goes on
to describe the effect of suspicion. The premise about that effect is specific to this
relation under absolute freedom and does not follow from the particularity of a decision
alone. -/
theorem governmentAsTheVictoriousFaction :
    ∀ (G D A : Type) (governs faction : G → Prop) (orders excludes particularWill : G → D → Prop)
      (opposes intentionOnly outwardGround suspected treatedAsGuilty : G → A → Prop), (∀ (g : G),
      (governs g) → (∃ (d : D), (orders g d))) → (∀ (g : G) (d : D), (orders g d) → (excludes g d)
      ∧ (particularWill g d)) → (∀ (g : G) (d : D), (excludes g d) → (particularWill g d) →
      (faction g)) → (∀ (g : G) (a : A), (governs g) → (opposes g a) → (intentionOnly g a)) → (∀
      (g : G) (a : A), (intentionOnly g a) → ¬outwardGround g a) → (∀ (g : G) (a : A), (faction g)
      → (opposes g a) → ¬outwardGround g a → (suspected g a) → (treatedAsGuilty g a)) → (∀ (g :
      G), (governs g) → (faction g) ∧ (∃ (d : D), (orders g d) ∧ (excludes g d) ∧ (particularWill
      g d)) ∧ (∀ (a : A), (opposes g a) → (suspected g a) → ¬outwardGround g a ∧ (treatedAsGuilty
      g a))) := by
  intro G D A governs faction orders excludes particularWill opposes intentionOnly outwardGround suspected treatedAsGuilty decision effects division opposition intention suspicion g rules
  obtain ⟨d,act⟩ := decision g rules
  obtain ⟨excluded,particular⟩ := effects g d act
  have party := division g d excluded particular
  refine ⟨party,⟨d,act,excluded,particular⟩,?_⟩
  intro a opposed underSuspicion
  have absent := intention g a (opposition g a rules opposed)
  exact ⟨absent,suspicion g a party opposed absent underSuspicion⟩

/-- VI C a, ¶¶612–615, GW 9, 331–332. Paragraph 613 moves from the absence of moral perfection
to the absence of moral actuality by requiring conformity with unmixed duty. The first
proposition in paragraph 612 asserted an actual moral consciousness. Its restoration in
paragraph 615 is qualified by representation. -/
theorem actualityAndTheDemandForPerfection :
    ∀ (A : Type) (actual moral perfect harmonious : A → Prop), (∀ (a : A), (actual a) →
      ¬harmonious a) → (∀ (a : A), (perfect a) → (harmonious a)) → ¬(∃ (a : A), (actual a) ∧
      (perfect a)) ∧ ((∀ (a : A), (moral a) → (perfect a)) → ¬(∃ (a : A), (actual a) ∧ (moral a))) := by
  intro A actual moral perfect harmonious disharmony complete
  have first : ¬ ∃ a, actual a ∧ perfect a := by
    rintro ⟨a,real,p⟩
    exact disharmony a real (complete a p)
  refine ⟨first,?_⟩
  rintro strict ⟨a,real,m⟩
  exact first ⟨a,real,strict a m⟩

/-- VI C b, ¶¶618–621, GW 9, 333–335. Hegel begins with the unity achieved in a particular
deed. He then considers the highest good as a state in which nature already accords with the
moral law. The inference about the disappearance of action concerns that latter state. -/
theorem actionAndTheHighestGood :
    ∀ (D S : Type) (accomplished presentHarmony : D → Prop) (highestGood requiresChange
      moralAction : S → Prop), (∃ (d : D), (accomplished d)) → (∀ (d : D), (accomplished d) →
      (presentHarmony d)) → (∀ (s : S), (moralAction s) → (requiresChange s)) → (∀ (s : S),
      (highestGood s) → ¬requiresChange s) → (∃ (d : D), (accomplished d) ∧ (presentHarmony d)) ∧
      (∀ (s : S), (highestGood s) → ¬moralAction s) := by
  intro D S accomplished presentHarmony highestGood requiresChange moralAction deed present needs complete
  obtain ⟨d,done⟩ := deed
  exact ⟨⟨d,done,present d done⟩,fun s good acting => complete s good (needs s acting)⟩

/-- VI C c, ¶¶665–666, GW 9, 358–359. Hegel says that the judging consciousness cannot deny
the aspect under which the action is taken as duty. It singles out the individual's share and
interprets this as an inner motive. The result concerns what the moral valet ascribes. It
leaves the actor's actual motives open. -/
theorem theValetOfMorality :
    ∀ (D A : Type) (acts : A → D → Prop) (dutyAspect particular selfEnjoyment fame
      ascribedHappiness ascribedAmbition : D → Prop), (∀ (a : A) (d : D), (acts a d) → (dutyAspect
      d) ∧ (particular d)) → (∀ (a : A) (d : D), (acts a d) → (particular d) → (selfEnjoyment d))
      → (∀ (d : D), (selfEnjoyment d) → (ascribedHappiness d)) → (∀ (d : D), (particular d) →
      (fame d) → (ascribedAmbition d)) → (∀ (a : A) (d : D), (acts a d) → (dutyAspect d) ∧
      (selfEnjoyment d) ∧ (ascribedHappiness d) ∧ ((fame d) → (ascribedAmbition d))) := by
  intro D A acts dutyAspect particular selfEnjoyment fame ascribedHappiness ascribedAmbition aspects feeling interest reputation a d deed
  obtain ⟨duty,own⟩ := aspects a d deed
  have enjoyment := feeling a d deed own
  exact ⟨duty,enjoyment,interest d enjoyment,reputation d own⟩

/-- VI C c, ¶¶666–667, GW 9, 359–360. The confessing consciousness has already given up its
isolated being for self in speech. Hegel locates the contradiction of the hard heart in
withholding from the other's speech the standing it assigns to the speech of its own judgment. -/
theorem refusalOfTheConfession :
    ∀ (A U : Type) (confession judgment : A → U → Prop) (acknowledges : A → U → Prop)
      (relinquishes : A → U → Prop) (sameMeasure : A → Prop) (a b : A) (u v : U), (confession a u)
      → (judgment b v) → (acknowledges b v) → ¬acknowledges b u → (∀ (x : A) (w : U), (confession
      x w) → (relinquishes x w)) → (∀ (x y : A) (w z : U), (sameMeasure y) → (judgment y z) →
      (acknowledges y z) → (relinquishes x w) → (acknowledges y w)) → (relinquishes a u) ∧
      ¬acknowledges b u ∧ ¬sameMeasure b := by
  intro A U confession judgment acknowledges relinquishes sameMeasure a b u v said judged accepted refused releases consistency
  have givenUp := releases a u said
  exact ⟨givenUp,refused,fun h => refused (consistency a b u v h judged accepted givenUp)⟩

/-- VI C c, ¶¶669–670, GW 9, 360–361. The necessity of the breaking of the hard heart is
explained in paragraph 670. The actor presents itself as universal in relinquishing its
particular actuality, so the universal consciousness sees itself there. The premises specify
this transition beyond the earlier refusal. -/
theorem theJudgeRecognizesItself :
    ∀ (A : Type) (confesses givesUpDeed pardons givesUpJudgment recognizes seesSelfIn : A → A →
      Prop) (a b : A), (∀ (x y : A), (confesses x y) → (givesUpDeed x y)) → (∀ (y x : A), (pardons
      y x) → (givesUpJudgment y x)) → (∀ (x y : A), (givesUpDeed x y) → (givesUpJudgment y x) →
      (recognizes x y) ∧ (recognizes y x)) → (∀ (x y : A), (givesUpDeed x y) → (seesSelfIn y x)) →
      (∀ (y x : A), (seesSelfIn y x) → (pardons y x)) → (confesses a b) → (seesSelfIn b a) ∧
      (pardons b a) ∧ (givesUpJudgment b a) ∧ (recognizes a b) ∧ (recognizes b a) := by
  intro A confesses givesUpDeed pardons givesUpJudgment recognizes seesSelfIn a b release forgive together reflection change avow
  have seen := reflection a b (release a b avow)
  have pardon := change b a seen
  have accord := theWordOfReconciliation A confesses givesUpDeed pardons givesUpJudgment recognizes release forgive together a b avow pardon
  exact ⟨seen,pardon,accord.2⟩

/-- VII–VII A, ¶¶681–684, GW 9, 366–370. Hegel distinguishes the forms contained in spirit for
us from the determination in which spirit knows itself. In paragraph 684 he invokes his own
characterization of a religion in which incarnation is represented while the corresponding
reconciliation is absent. The inference takes that characterization as a premise. -/
theorem religionAndItsDeterminingShape :
    ∀ (R F : Type) (occurs enacted principle borneOut : R → F → Prop), (∀ (r : R) (f : F),
      (principle r f) → (borneOut r f)) → (∀ (r : R) (f : F), (borneOut r f) → (enacted r f)) → (∃
      (r : R) (f : F), (occurs r f) ∧ ¬enacted r f) → (∃ (r : R) (f : F), (occurs r f) ∧ ¬borneOut
      r f ∧ ¬principle r f) ∧ ¬(∀ (r : R) (f : F), (occurs r f) → (principle r f)) := by
  intro R F occurs enacted principle borneOut ground actual instanceOf
  obtain ⟨r,f,seen,absent⟩ := instanceOf
  have unsupported : ¬ borneOut r f := fun h => absent (actual r f h)
  have secondary : ¬ principle r f := fun h => unsupported (ground r f h)
  exact ⟨⟨r,f,seen,unsupported,secondary⟩,fun rule => secondary (rule r f seen)⟩

/-- VII A c–VII B, ¶¶696–699, GW 9, 375–376. The two presentations in paragraphs 695 and 696
distribute inwardness and existence differently. The mixed figures of paragraph 697 speak a
difficult wisdom. Paragraph 698 describes spirit meeting spirit when a self-expressing
interior answers the artificer's activity. -/
theorem theArtificerMeetsAnExpressiveInterior :
    ∀ (A W : Type) (makes encounters : A → W → Prop) (combines expressesItself : W → Prop) (artist
      : A → Prop) (a : A), (∃ (w : W), (makes a w) ∧ (combines w)) → (∀ (w : W), (combines w) →
      (expressesItself w)) → (∀ (x : A) (w : W), (makes x w) → (expressesItself w) → (encounters x
      w)) → (∀ (x : A) (w : W), (encounters x w) → (artist x)) → (artist a) ∧ (∃ (w : W), (makes a
      w) ∧ (expressesItself w) ∧ (encounters a w)) := by
  intro A W makes encounters combines expressesItself artist a work speech meet transition
  obtain ⟨w,made,joined⟩ := work
  have speaks := speech w joined
  have answer := meet a w made speaks
  exact ⟨transition a w answer,w,made,speaks,answer⟩

/-- VII B a, ¶¶717–718, GW 9, 383–384. Hegel first describes the owner's relinquishment and
the prior self-offering of the essence in animal or fruit. He then distinguishes the offering
wholly assigned to the underworld from the one prepared for the feast. The conclusion concerns
the latter. -/
theorem offeringAndTheSacrificialMeal :
    ∀ (A O : Type) (offers relinquishes prepares enjoys knowsUnity : A → O → Prop) (embodied : O →
      Prop) (a : A), (∃ (x : O), (offers a x) ∧ (prepares a x)) → (∀ (x : O), (offers a x) →
      (relinquishes a x) ∧ (embodied x)) → (∀ (x : O), (prepares a x) → (enjoys a x)) → (∀ (x :
      O), (embodied x) → (enjoys a x) → (knowsUnity a x)) → (∃ (x : O), (offers a x) ∧
      (relinquishes a x) ∧ (embodied x) ∧ (enjoys a x) ∧ (knowsUnity a x)) := by
  intro A O offers relinquishes prepares enjoys knowsUnity embodied a feast offering meal unity
  obtain ⟨x,given,prepared⟩ := feast
  obtain ⟨released,present⟩ := offering x given
  have enjoyed := meal x prepared
  exact ⟨x,given,released,present,enjoyed,unity x present enjoyed⟩

/-- VII B c, ¶¶729–731, GW 9, 389–391. In Hegel's account the substantial powers acquire
individual shape and hence the principle of action. The epic can then assign one and the same
deed to gods and to mortals. The apparent redundancy belongs to this distribution of the unity
of acting in representation. -/
theorem oneDeedOfGodsAndMortals :
    ∀ (D : Type) (epic undertakenByMortals directedByGods ownHumanAct ownDivineAct
      humanEffortRedundant divineEffortRedundant : D → Prop), (∀ (d : D), (epic d) →
      (undertakenByMortals d) ∧ (directedByGods d)) → (∀ (d : D), (undertakenByMortals d) →
      (ownHumanAct d)) → (∀ (d : D), (directedByGods d) → (ownDivineAct d)) → (∀ (d : D),
      (ownHumanAct d) → (divineEffortRedundant d)) → (∀ (d : D), (ownDivineAct d) →
      (humanEffortRedundant d)) → (∀ (d : D), (epic d) → (ownHumanAct d) ∧ (ownDivineAct d) ∧
      (divineEffortRedundant d) ∧ (humanEffortRedundant d)) := by
  intro D epic undertakenByMortals directedByGods ownHumanAct ownDivineAct humanEffortRedundant divineEffortRedundant story human divine first second d narrated
  obtain ⟨undertaken,directed⟩ := story d narrated
  have people := human d undertaken
  have gods := divine d directed
  exact ⟨people,gods,first d people,second d gods⟩

/-- VII B c, ¶¶736–738, GW 9, 393–395. Paragraph 736 explicitly returns to the account of
ethical substance. Its powers are those of family and state. Hegel adds the distinction in
respect of knowledge. In paragraph 738 the deed turns the right of the character into the
right of the opposed power. -/
theorem disclosureInTragicAction :
    ∀ (D L : Type) (united : L → L → Prop) (executesAgainst : D → L → L → Prop) (fulfils injures
      rouses known hidden revealed : D → L → Prop) (d : D) (l m : L), (united l m) →
      (executesAgainst d l m) → (∀ (x : D) (a b : L), (executesAgainst x a b) → (fulfils x a) ∧
      (injures x b)) → (∀ (x : D) (a b : L), (united a b) → (fulfils x a) → (injures x b) →
      (rouses x b)) → (known d l) → (hidden d m) → (∀ (x : D) (b : L), (rouses x b) → (revealed x
      b)) → ((known d l) ∧ (fulfils d l)) ∧ ((hidden d m) ∧ (injures d m) ∧ (revealed d m)) := by
  intro D L united executesAgainst fulfils injures rouses known hidden revealed d l m bond act effect rebound aware unseen disclosure
  obtain ⟨done,hurt,awake⟩ := theOtherLawRousedByTheDeed D L united executesAgainst fulfils injures rouses d l m bond act effect rebound
  exact ⟨⟨aware,done⟩,⟨unseen,hurt,disclosure d m awake⟩⟩

/-- VII C, ¶¶763–766, GW 9, 407–409. Paragraph 766 distinguishes the simplicity of the concept
from the beginning as first historical appearance. The reduction that Hegel criticizes strips
away the representations of the community and its activity toward them, whereas the spirit's
becoming subject takes place in that community. -/
theorem theFirstAppearanceAndTheLifeOfSpirit :
    ∀ (A : Type) (reducesToOrigin retainsCommunityActivity graspsLife graspsConcept : A → Prop),
      (∀ (a : A), (reducesToOrigin a) → ¬retainsCommunityActivity a) → (∀ (a : A), (graspsLife a)
      → (retainsCommunityActivity a)) → (∀ (a : A), (graspsConcept a) → (graspsLife a)) → (∀ (a :
      A), (reducesToOrigin a) → ¬graspsLife a ∧ ¬graspsConcept a) := by
  intro A reducesToOrigin retainsCommunityActivity graspsLife graspsConcept reduction life concept a first
  have lacks : ¬ graspsLife a := fun understood => reduction a first (life a understood)
  exact ⟨lacks,fun h => lacks (concept a h)⟩

/-- VII C, ¶¶777, 782–783, GW 9, 413–418. In representation the turning inward of the natural
self was the actuality of evil. Paragraph 783 takes up this movement in the element of self-
consciousness as the thought of evil. Hegel qualifies the departure from nature as a departure
from natural existence known as evil. -/
theorem knowingEvilAsTheFirstMoment :
    ∀ (E : Type) (turnsInward knowsNaturalAsEvil leavesImmediacy dyingToSin firstMoment : E →
      Prop), (∀ (e : E), (turnsInward e) → (knowsNaturalAsEvil e)) → (∀ (e : E), (turnsInward e) →
      (knowsNaturalAsEvil e) → (leavesImmediacy e)) → (∀ (e : E), (leavesImmediacy e) →
      (dyingToSin e)) → (∀ (e : E), (dyingToSin e) → (firstMoment e)) → (∀ (e : E), (turnsInward
      e) → (knowsNaturalAsEvil e) ∧ (dyingToSin e) ∧ (firstMoment e)) := by
  intro E turnsInward knowsNaturalAsEvil leavesImmediacy dyingToSin firstMoment thought departure dying beginning e inward
  have known := thought e inward
  have death := dying e (departure e inward known)
  exact ⟨known,death,beginning e death⟩

/-- VII C, ¶787, GW 9, 420–421. Hegel says that the community feels eternal love and that
reconciliation is in its heart. In its consciousness the positive significance of its activity
is still the deed of another. The two temporal distances articulate this division. -/
theorem reconciliationAsDistant :
    ∀ (C : Type) (reconciledInItself ascribesToOther recognizesInOwnAct otherInPast ownInFuture
      presentAsSpirit : C → Prop), (∀ (c : C), (ascribesToOther c) → ¬recognizesInOwnAct c ∧
      (otherInPast c)) → (∀ (c : C), (reconciledInItself c) → ¬recognizesInOwnAct c → (ownInFuture
      c)) → (∀ (c : C), (ownInFuture c) → ¬presentAsSpirit c) → (∀ (c : C), (reconciledInItself c)
      → (ascribesToOther c) → (otherInPast c) ∧ (ownInFuture c) ∧ ¬presentAsSpirit c) := by
  intro C reconciledInItself ascribesToOther recognizesInOwnAct otherInPast ownInFuture presentAsSpirit attribution prospect present c unity other
  obtain ⟨missed,past⟩ := attribution c other
  have future := prospect c unity missed
  exact ⟨past,future,present c future⟩

/-- VIII, ¶¶789–793, GW 9, 422–425. Hegel recalls the object as immediate thing, as relation
and as essence. In paragraph 793 these determinations recur within reconciliation. The
transition from recognizing another to knowing the individual self in the other, and the
further significance of this knowing for both, are separate premises in this reading. -/
theorem forgivenessAndTheUnityOfTheMoments :
    ∀ (A : Type) (confesses givesUpDeed pardons givesUpJudgment recognizes knowsSelf
      knowsUniversal existenceAsKnowing : A → A → Prop) (a b : A), (∀ (x y : A), (confesses x y) →
      (givesUpDeed x y)) → (∀ (y x : A), (pardons y x) → (givesUpJudgment y x)) → (∀ (x y : A),
      (givesUpDeed x y) → (givesUpJudgment y x) → (recognizes x y) ∧ (recognizes y x)) → (∀ (x y :
      A), (givesUpDeed x y) → (givesUpJudgment y x) → (existenceAsKnowing x y)) → (∀ (x y : A),
      (recognizes x y) → (knowsSelf x y)) → (∀ (x y : A), (knowsSelf x y) → (knowsSelf y x) →
      (knowsUniversal x y)) → (confesses a b) → (pardons b a) → (existenceAsKnowing a b) ∧
      ((knowsSelf a b) ∧ (knowsSelf b a)) ∧ ((knowsUniversal a b) ∧ (knowsUniversal b a)) := by
  intro A confesses givesUpDeed pardons givesUpJudgment recognizes knowsSelf knowsUniversal existenceAsKnowing a b release forgive together immediate individual universal avow pardon
  have accord := theWordOfReconciliation A confesses givesUpDeed pardons givesUpJudgment recognizes release forgive together a b avow pardon
  obtain ⟨one,other,forward,backward⟩ := accord
  have x := individual a b forward
  have y := individual b a backward
  exact ⟨immediate a b one other,⟨x,y⟩,universal a b x y,universal b a y x⟩

/-- VIII, ¶¶805–806, GW 9, 431–433. Hegel says that existing spirit is neither richer nor
poorer in content than science. Each abstract moment has a corresponding shape of appearing
spirit. The inference isolates the direction from the moments of science to those shapes. -/
theorem aShapeForEachMomentOfScience :
    ∀ (M F C : Type) (moment : M → Prop) (corresponds : M → F → Prop) (content : M → C → Prop)
      (appears : F → C → Prop), (∀ (m : M), (moment m) → (∃ (f : F), (corresponds m f))) → (∀ (m :
      M) (f : F) (c : C), (corresponds m f) → (content m c) → (appears f c)) → (∀ (c : C), (∃ (m :
      M), (moment m) ∧ (content m c)) → (∃ (f : F), (appears f c))) := by
  intro M F C moment corresponds content appears shape expression c h
  obtain ⟨m,part,has⟩ := h
  obtain ⟨f,relation⟩ := shape m part
  exact ⟨f,expression m f c relation has⟩

/-- VIII, ¶808, GW 9, 433–434. The previous existence, born anew out of knowing, is a new
world and shape of spirit. The appearance of beginning entirely afresh is compatible with
inheriting the world of one's predecessor. The premise about the higher beginning follows
Hegel's description of recollection as the higher form of substance. -/
theorem beginningAnewInRecollection :
    ∀ (S F : Type) (knowsSubstance returns : S → Prop) (inhabits leaves entrusts preserved : S → F
      → Prop) (succeeds inherits : S → S → Prop) (startsAnew higher : S → Prop), (∀ (s : S),
      (knowsSubstance s) → (returns s)) → (∀ (s : S) (f : F), (returns s) → (inhabits s f) →
      (leaves s f) ∧ (entrusts s f)) → (∀ (s : S) (f : F), (entrusts s f) → (preserved s f)) → (∀
      (s t : S) (f : F), (succeeds t s) → (leaves s f) → (preserved s f) → (inherits t s) ∧
      (startsAnew t)) → (∀ (s t : S), (inherits t s) → (startsAnew t) → (higher t)) → (∀ (s t : S)
      (f : F), (knowsSubstance s) → (inhabits s f) → (succeeds t s) → (inherits t s) ∧ (startsAnew
      t) ∧ (higher t)) := by
  intro S F knowsSubstance returns inhabits leaves entrusts preserved succeeds inherits startsAnew higher knowing movement memory successor formation s t f complete here after
  obtain ⟨left,kept⟩ := theVanishedExistencePreserved S F knowsSubstance returns inhabits leaves entrusts preserved knowing movement memory s f complete here
  obtain ⟨received,fresh⟩ := successor s t f after left kept
  exact ⟨received,fresh,formation s t received fresh⟩

end PhilosophyLean.Spirit.Passage

namespace PhilosophyLean.RightDevelopment.LastPart

/-- §§291–292. The proof of fitness can qualify more than one candidate
    for the same office. Fix the person appointed to that office. -/
theorem another_qualified {A : Type} (fit : A → Prop) (named : A)
    (several : ∃ x y, fit x ∧ fit y ∧ x ≠ y) : ∃ z, fit z ∧ z ≠ named := by
  obtain ⟨x,y,h,k,d⟩ := several
  by_cases e : x = named
  · exact ⟨y,k,fun f => d (e.trans f.symm)⟩
  · exact ⟨x,h,e⟩

/-- The information test used below concerns a specified act of an official. -/
def Determines {W A B : Type} (record : W → A) (fact : W → B) :=
  ∀ x y, record x = record y → fact x = fact y

/-- §295. Here the question of coverage is restricted to one fact about conduct. -/
theorem local_check {W A B C : Type} (up : W → A) (localView : W → B) (fact : W → C) :
    Determines (fun x => (up x, localView x)) fact ↔
      ∀ x y, up x = up y → fact x ≠ fact y → localView x ≠ localView y := by
  constructor
  · intro h x y u n l; exact n (h x y (Prod.ext u l))
  · intro h x y e
    apply Classical.byContradiction
    intro n
    exact h x y (congrArg Prod.fst e) n (congrArg Prod.snd e)

/-- §295. What a local body must distinguish when supervision misses a detail. -/
theorem individual_conduct {W A B C : Type} (up : W → A) (town : W → B) (act : W → C)
    (cover : Determines (fun w => (up w, town w)) act)
    (gap : ∃ x y, up x = up y ∧ act x ≠ act y) :
    ∃ x y, up x = up y ∧ act x ≠ act y ∧ town x ≠ town y := by
  obtain ⟨x,y,e,d⟩ := gap
  exact ⟨x,y,e,d,(local_check up town act).mp cover x y e d⟩

/-- §§309–311. The same deputy brings knowledge of the particular sphere
    and is charged with deliberating on the common interest. -/
theorem deputy {S A : Type} (sent familiar : S → A → Prop) (common : A → Prop)
    (seats : ∀ s, ∃ a, sent s a)
    (knowledge : ∀ s a, sent s a → familiar s a)
    (task : ∀ s a, sent s a → common a) :
    ∀ s, ∃ a, sent s a ∧ familiar s a ∧ common a := by
  intro s
  obtain ⟨a,h⟩ := seats s
  exact ⟨a,h,knowledge s a h,task s a h⟩

/-- §319 remark. The ground on which the spark falls affects its danger. -/
theorem spark {G D : Type} (danger : G → D) (powder earth : G)
    (differs : danger powder ≠ danger earth) : ¬ ∃ d, ∀ g, danger g = d := by
  rintro ⟨d,h⟩
  exact differs ((h powder).trans (h earth).symm)

/-- §324 remark. The particular thing sacrificed is itself at issue. -/
theorem sacrifice {A : Type} (atStake taken kept : A → Prop)
    (cost : ∀ x, taken x → ¬ kept x) (loss : ∃ x, atStake x ∧ taken x) :
    ¬ ∀ x, atStake x → kept x := by
  obtain ⟨x,h,k⟩ := loss
  exact fun all => cost x k (all x h)

/-- §§333–334. Consent to arbitration is a particular accord.
    The restriction on ways of deciding the dispute is stated separately. -/
theorem means_of_decision {O : Type} (openTo agreed decided war : O → Prop)
    (consent arbitration : Prop) (requiresConsent : arbitration → consent)
    (refusal : ¬ consent)
    (only : ∀ o, openTo o → ¬ agreed o → decided o → war o)
    (possible : ∃ o, openTo o ∧ ¬ agreed o ∧ decided o) :
    ¬ arbitration ∧ ∃ o, openTo o ∧ ¬ agreed o ∧ decided o ∧ war o := by
  obtain ⟨o,h,k,d⟩ := possible
  exact ⟨fun a => refusal (requiresConsent a),o,h,k,d,only o h k d⟩

/-- §§346–347. This reading takes distinct epochs to have distinct principles. -/
theorem once_in_history {N E P : Type} (carries : N → E → Prop) (p : E → P)
    (single : ∀ n i j, carries n i → carries n j → p i = p j)
    (stages : ∀ i j, p i = p j → i = j) :
    ∀ n i j, carries n i → carries n j → i = j :=
  fun n i j h k => stages i j (single n i j h k)

/-- §353. The fourth principle presupposes an opposition from which spirit returns. -/
theorem fourth_principle {S : Type} (fourth : S → Prop) (returns : S → S → Prop)
    (opposition : S → Prop) (x : S)
    (path : ∀ s, fourth s → ∃ t, returns s t)
    (fromWhere : ∀ s t, returns s t → opposition t) (h : fourth x) :
    ∃ t, opposition t ∧ returns x t := by
  obtain ⟨t,k⟩ := path x h
  exact ⟨t,fromWhere x t k,k⟩

/-- §360. The one truth is presented in distinct forms. -/
theorem forms_of_truth {T : Type} (actual represented understood : T → Prop)
    (t : T) (state : actual t) (religion : represented t) (science : understood t) :
    ∃ u, actual u ∧ represented u ∧ understood u :=
  ⟨t,state,religion,science⟩

end PhilosophyLean.RightDevelopment.LastPart

namespace PhilosophyLean.Spirit.Devotion

open SelfConsciousness
variable {A X Y Z : Type}

/-- IV B, ¶¶216–218, GW 9, 125–126. Hegel extends the difficulty to the grave itself. What is
given up is seeking the individual as an actual sensible object or holding on to it as
vanished. Only then is consciousness capable of finding individuality as universal. -/
theorem relinquishingTheGrave :
    ∀ (O : Type) (present sensible lasting : O → Prop) (grave : O) (relinquishes canFindUniversal
      : Prop), (present grave) → (sensible grave) → (∀ (x : O), (sensible x) → ¬lasting x) →
      ((present grave) → ¬lasting grave → relinquishes) → (relinquishes → canFindUniversal) →
      ((present grave) ∧ ¬lasting grave) ∧ relinquishes ∧ canFindUniversal := by
  intro O present sensible lasting grave relinquishes canFindUniversal here actual passing learns capable
  have loss := passing grave actual
  have letsGo := learns here loss
  exact ⟨⟨here,loss⟩,letsGo,capable letsGo⟩

/-- IV B, ¶¶219–221, GW 9, 127–128. The world is sacred to this consciousness as a shape of
the unchangeable. On the active side the change is the individual's doing, but the powers at
work count for it as a gift. This prepares the attribution of the whole movement to the other
extreme. -/
theorem powersAndWorldAsGifts :
    ∀ (A O K : Type) (changes : A → O → Prop) (uses : A → O → K → Prop) (relinquished : O → Prop)
      (granted : A → K → Prop) (a : A), (∀ (x : O), (changes a x) → (relinquished x)) → (∀ (x :
      O), (changes a x) → (∃ (k : K), (uses a x k))) → (∀ (x : O) (k : K), (uses a x k) → (granted
      a k)) → (∀ (x : O), (changes a x) → (relinquished x) ∧ (∃ (k : K), (uses a x k) ∧ (granted a
      k))) := by
  intro A O K changes uses relinquished granted a world power gift x act
  obtain ⟨k,employed⟩ := power x act
  exact ⟨world x act,k,employed,gift x k employed⟩

/-- IV B, ¶¶224–226, GW 9, 129. In paragraph 225 the struggle itself gives the animal
functions a central place in the individual's concern. Paragraph 226 takes up this very effort
to annihilate its actual existence and specifies what mediates it. The relation thus
established is positive in itself. -/
theorem absorbedInCombatingItself :
    ∀ (F : Type) (bodily seesEnemy combats dwellsOn important thinksOfUnchangeable related : F →
      Prop), (∃ (f : F), (bodily f) ∧ (seesEnemy f)) → (∀ (f : F), (bodily f) → (seesEnemy f) →
      (combats f)) → (∀ (f : F), (combats f) → (dwellsOn f) ∧ (thinksOfUnchangeable f)) → (∀ (f :
      F), (dwellsOn f) → (important f)) → (∀ (f : F), (thinksOfUnchangeable f) → (related f)) → (∃
      (f : F), (bodily f) ∧ (combats f) ∧ (dwellsOn f) ∧ (important f) ∧ (related f)) := by
  intro F bodily seesEnemy combats dwellsOn important thinksOfUnchangeable related encounter fight effort matters relation
  obtain ⟨f,physical,enemy⟩ := encounter
  have struggle := fight f physical enemy
  obtain ⟨attention,thought⟩ := effort f struggle
  exact ⟨f,physical,struggle,attention,matters f attention,relation f thought⟩

/-- IV B, ¶¶228–229, GW 9, 130. Paragraph 228 follows the deed from the willing of the agent
to what is still the agent's own on the side of the object. Paragraph 229 lists a positive
undertaking along with the three renunciations and says that only actual sacrifice verifies
self-renunciation. -/
theorem renouncingMoreThanDecision :
    ∀ (E : Type) (obeys yieldsDecision keepsFruit yieldsPossession forgoesEnjoyment unfamiliarWork
      complete relinquished : E → Prop), (∀ (e : E), (obeys e) → (yieldsDecision e)) → (∀ (e : E),
      (keepsFruit e) → ¬yieldsPossession e) → (∀ (e : E), (complete e) → (yieldsDecision e) ∧
      (yieldsPossession e) ∧ (forgoesEnjoyment e) ∧ (unfamiliarWork e)) → (∀ (e : E),
      (relinquished e) → (complete e)) → (∀ (e : E), (obeys e) → (keepsFruit e) → (yieldsDecision
      e) ∧ ¬relinquished e) ∧ (∀ (e : E), (relinquished e) → (yieldsDecision e) ∧
      (yieldsPossession e) ∧ (forgoesEnjoyment e) ∧ (unfamiliarWork e)) := by
  intro E obeys yieldsDecision keepsFruit yieldsPossession forgoesEnjoyment unfamiliarWork complete relinquished follow retain moments requiresSacrifice
  have allMoments := fun e h => moments e (requiresSacrifice e h)
  exact ⟨fun e h k => ⟨follow e h,fun r => retain e k (allMoments e r).2.1⟩,allMoments⟩

/-- IV B–V, ¶¶227, 230–231, GW 9, 129–132. At the opening of chapter V the middle that knows
both extremes relates them. The content it expresses differs with the addressee. Hegel
identifies the unity conscious of both in the middle of the syllogism. -/
theorem whatTheMiddleSaysToEach :
    ∀ (A C : Type) (speaksTo : A → A → C → Prop) (knows : A → A → Prop) (mediates : A → A → A →
      Prop) (i u : A) (renunciation reconciliation : C), (∃ (m : A), (mediates m i u)) → (∀ (m :
      A), (mediates m i u) → (speaksTo m u renunciation) ∧ (speaksTo m i reconciliation)) → (∀ (m
      a : A) (c : C), (mediates m i u) → (speaksTo m a c) → (knows m a)) → (∃ (m : A), (mediates m
      i u) ∧ (speaksTo m u renunciation) ∧ (speaksTo m i reconciliation) ∧ (knows m i) ∧ (knows m
      u)) := by
  intro A C speaksTo knows mediates i u renunciation reconciliation middle message insight
  obtain ⟨m,h⟩ := middle
  obtain ⟨toU,toI⟩ := message m h
  exact ⟨m,h,toU,toI,insight m i reconciliation h toI,insight m u renunciation h toU⟩

/-- V, ¶¶233–234, GW 9, 133–134. Reason appeals to the self-consciousness of each
consciousness. Hegel points out that the appeal also sanctions the certainty of an other. The
reflection out of this opposed certainty is precisely the path omitted when idealism begins
with its assertion. -/
theorem immediacyOfTheTwoAssurances :
    ∀ (C : Type) (immediate warranted : C → Prop) (i other : C), i ≠ other → (immediate i) →
      (immediate other) → (∀ (c : C), (immediate c) → (warranted c)) → (warranted i) ∧ (warranted
      other) ∧ ¬(∀ (c : C), (warranted c) → c = i) := by
  intro C immediate warranted i other distinct own alien appeal
  have h := appeal other alien
  exact ⟨appeal i own,h,fun only => distinct (only other h).symm⟩

/-- V, ¶¶238–239, GW 9, 136–137. The empty idealism of paragraph 238 claims to have exhibited
complete reality by calling things sensations or representations. Their manifold first enters
through an alien impulse. Hegel uses that dependence to explain why this idealism must also be
absolute empiricism. -/
theorem contentOfTheEmptyMine :
    ∀ (C S : Type) (differentiated derivesFromI : C → Prop) (requires : C → S → Prop) (foreign : S
      → Prop), (∃ (c : C), (differentiated c)) → (∀ (c : C), (differentiated c) → (∃ (s : S),
      (requires c s) ∧ (foreign s))) → (∀ (c : C) (s : S), (derivesFromI c) → (requires c s) →
      ¬foreign s) → (∃ (c : C) (s : S), (differentiated c) ∧ (requires c s) ∧ (foreign s) ∧
      ¬derivesFromI c) ∧ ¬(∀ (c : C), (differentiated c) → (derivesFromI c)) := by
  intro C S differentiated derivesFromI requires foreign someContent impulse alone
  obtain ⟨c,h⟩ := someContent
  obtain ⟨s,needs,alien⟩ := impulse c h
  have limit : ¬ derivesFromI c := fun origin => alone c s origin needs alien
  exact ⟨⟨c,s,h,needs,alien,limit⟩,fun all => limit (all c h)⟩

/-- V A a, ¶¶246–248, GW 9, 140–142. Hegel asks what distinguishes things in their own right.
In the transitions encountered in the natural kinds, observation finds joined what it had
taken to be separate and separate what it had reckoned together. Both reports concern the
classification already made. -/
theorem transitionsAmongMarks :
    ∀ (M O : Type) (separated grouped : M → M → Prop) (bears : O → M → Prop) (fixed : Prop), (∃ (a
      b : M) (x : O), (separated a b) ∧ (bears x a) ∧ (bears x b)) → (∃ (c d : M) (y : O),
      (grouped c d) ∧ (bears y c) ∧ ¬bears y d) → (fixed → (∀ (a b : M) (x : O), (separated a b) →
      (bears x a) → ¬bears x b) ∧ (∀ (c d : M) (y : O), (grouped c d) → (bears y c) → (bears y
      d))) → ¬(∀ (a b : M) (x : O), (separated a b) → (bears x a) → ¬bears x b) ∧ ¬(∀ (c d : M) (y
      : O), (grouped c d) → (bears y c) → (bears y d)) ∧ ¬fixed := by
  intro M O separated grouped bears fixed together apart full
  obtain ⟨a,b,x,h,ha,hb⟩ := together
  obtain ⟨c,d,y,k,hc,hd⟩ := apart
  have clash := fun (f : ∀ a b x, separated a b → bears x a → ¬ bears x b) => f a b x h ha hb
  have gap := fun (g : ∀ c d y, grouped c d → bears y c → bears y d) => hd (g c d y k hc)
  exact ⟨clash,gap,fun valid => clash (full valid).1⟩

/-- V A a, ¶251, GW 9, 143–144. The observation of what happens under varying circumstances
has the inner significance of finding the pure conditions of the law. The names glass
electricity and resin electricity record an initial appearance from which Hegel says the two
moments are freed. -/
theorem electricityReleasedFromItsMaterial :
    ∀ (P K : Type) (moment purified : P → Prop) (firstAppearsIn tiedTo : P → K → Prop) (positive
      negative : P) (glass resin : K), (moment positive) → (moment negative) → (firstAppearsIn
      positive glass) → (firstAppearsIn negative resin) → (∀ (p : P), (moment p) → (purified p)) →
      (∀ (p : P) (k : K), (purified p) → ¬tiedTo p k) → ((firstAppearsIn positive glass) ∧ ¬tiedTo
      positive glass) ∧ ((firstAppearsIn negative resin) ∧ ¬tiedTo negative resin) ∧ ¬(∃ (k : K),
      (tiedTo positive k) ∨ (tiedTo negative k)) := by
  intro P K moment purified firstAppearsIn tiedTo positive negative glass resin pos neg initialP initialN experiment free
  have p := fun k => free positive k (experiment positive pos)
  have n := fun k => free negative k (experiment negative neg)
  refine ⟨⟨initialP,p glass⟩,⟨initialN,n resin⟩,?_⟩
  rintro ⟨k,h⟩
  exact h.elim (p k) (n k)

/-- V A a, ¶¶254–257, GW 9, 145–147. Hegel distinguishes the organic unity that binds its
determinations from a thing that loses itself in its relation to the other. Self-maintenance
makes the result also the first term of the process. What the organism produces is already
there. -/
theorem organismAsItsOwnEnd :
    ∀ (O E : Type) (organic : O → Prop) (acts maintains begins results realizesItself : O → E →
      Prop), (∀ (x : O) (e : E), (organic x) → (acts x e) → (maintains x e)) → (∀ (x : O) (e : E),
      (maintains x e) → (begins x e) ∧ (results x e)) → (∀ (x : O) (e : E), (begins x e) →
      (results x e) → (realizesItself x e)) → (∀ (x : O) (e : E), (organic x) → (acts x e) →
      (begins x e) ∧ (results x e) ∧ (realizesItself x e)) := by
  intro O E organic acts maintains begins results realizesItself preservation terms purpose x e life act
  obtain ⟨first,last⟩ := terms x e (preservation x e life act)
  exact ⟨first,last,purpose x e first last⟩

/-- V A a, ¶¶258–260, GW 9, 147–149. Paragraph 259 says that the return into itself can be
observed. The observer separates what is seen from the concept of purpose and takes the
activity to be indifferent to its result. The first three premises retain the account of self-
maintenance. -/
theorem purposeInWhatIsObserved :
    ∀ (O E : Type) (organic : O → Prop) (acts maintains begins results realizesItself
      observesMaintenance putsEndOutside graspsEndWithin : O → E → Prop), (∀ (x : O) (e : E),
      (organic x) → (acts x e) → (maintains x e)) → (∀ (x : O) (e : E), (maintains x e) → (begins
      x e) ∧ (results x e)) → (∀ (x : O) (e : E), (begins x e) → (results x e) → (realizesItself x
      e)) → (∀ (x : O) (e : E), (observesMaintenance x e) → (putsEndOutside x e)) → (∀ (x : O) (e
      : E), (putsEndOutside x e) → ¬graspsEndWithin x e) → (∃ (x : O) (e : E), (organic x) ∧ (acts
      x e) ∧ (observesMaintenance x e)) → (∃ (x : O) (e : E), (observesMaintenance x e) ∧
      (realizesItself x e) ∧ ¬graspsEndWithin x e) := by
  intro O E organic acts maintains begins results realizesItself observesMaintenance putsEndOutside graspsEndWithin preservation terms purpose projects misses seen
  obtain ⟨x,e,life,act,observed⟩ := seen
  have reached := organismAsItsOwnEnd O E organic acts maintains begins results realizesItself preservation terms purpose x e life act
  exact ⟨x,e,observed,reached.2.2,misses x e (projects x e observed)⟩

end PhilosophyLean.Spirit.Devotion

namespace PhilosophyLean.RightDevelopment.Ministry
open PhilosophyLean.Spirit
open Constitution
variable {X A Y Z : Type}

/- §§288–289. Election and confirmation can each have candidates
yet fail to appoint. This tests a conjunctive reading of Mischung. -/
theorem localAndHigher (elected approved : A → Prop) :
    (¬ ∃ a, elected a ∧ approved a) ↔ ∀ a, elected a → ¬ approved a :=
  ⟨fun h a ha ok => h ⟨a,ha,ok⟩, fun h ⟨a,ha,ok⟩ => h a ha ok⟩

/- §§290, 295, 301. Local reports supply precisely those distinctions
that the upper level lacks for deciding whether an abuse occurred. -/
theorem complementaryReview (upper : X → Y) (localView : X → Z) (abuse : X → Prop) :
    Expresses (fun x => (upper x, localView x)) abuse ↔
    ∀ x y, upper x = upper y → abuse x → ¬ abuse y → localView x ≠ localView y := by
  rw [expresses_iff]
  constructor
  · exact fun h x y eq yes no e => no (h x y (Prod.ext eq e) yes)
  · intro h x y e yes
    exact Classical.byContradiction fun no =>
      h x y (congrArg Prod.fst e) yes no (congrArg Prod.snd e)

theorem aloneInsufficient :
    let bad := fun x : Bool × Bool => x.1 ≠ x.2
    ¬ Expresses Prod.fst bad ∧ ¬ Expresses Prod.snd bad ∧
      Expresses (fun x => (x.1,x.2)) bad := by
  intro bad
  exact ⟨lost_distinction (p := bad) (a := (false,true)) (b := (false,false))
      rfl (by decide) (by decide),
    lost_distinction (p := bad) (a := (false,true)) (b := (true,true))
      rfl (by decide) (by decide), ⟨bad,fun _ => Iff.rfl⟩⟩

/- §§291–294. The office continues to impose the same duties across
eligible incumbents. Qualification alone cannot identify the appointee. -/
theorem appointment (able : A → Prop) {a b : A}
    (ha : able a) (hb : able b) (ne : a ≠ b) (tasks : X → Prop) :
    ¬ Expresses able (fun c => c = a) ∧
    ∃ perform : A → X → Prop, (∀ c, able c → ∀ x, perform c x ↔ tasks x) ∧
      perform a = perform b := by
  have e : able a = able b := propext ⟨fun _ => hb,fun _ => ha⟩
  exact ⟨lost_distinction (a := a) (b := b) e rfl (Ne.symm ne),
    ⟨fun _ => tasks,fun _ _ _ => Iff.rfl,rfl⟩⟩

/- §299. Under a monetary demand the route to that value can vary
exactly when two different feasible services realize the same sum. -/
theorem equalBurden (price : X → Nat) (possible : X → Prop) :
    (∃ due x y, possible x ∧ possible y ∧ x ≠ y ∧ price x = due ∧ price y = due) ↔
      ¬ ∀ x y, possible x → possible y → price x = price y → x = y := by
  constructor
  · rintro ⟨_,x,y,h,k,ne,u,v⟩ rule
    exact ne (rule x y h k (u.trans v.symm))
  · intro fail
    apply Classical.byContradiction
    intro no
    exact fail fun x y h k eq =>
      Classical.byContradiction fun ne => no ⟨_,x,y,h,k,ne,eq,rfl⟩

/- §§302–304. Interdependence does not force direct reciprocal links. -/
theorem officesAndEstates (need : A → A → Prop) {a m b : A}
    (am : need a m) (mb : need m b) (ba : need b a) (can : A → Prop) :
    Lasting need can a ↔ Lasting need can b :=
  ⟨(guarantees need a b).mpr (.advance (.advance .start am) mb) can,
   (guarantees need b a).mpr (.advance .start ba) can⟩

end PhilosophyLean.RightDevelopment.Ministry



namespace PhilosophyLean.RightDevelopment.Deputation

open PhilosophyLean.Spirit
open Family Constitution EthicalLife Justice Ministry
variable {X A B C D : Type}

/- §§180, 305–307. Require a secure income for one household. Equal
division can secure it too. We have not taken indivisibility as a premise. -/
theorem estateAndSupport (income need : Nat) (positive : 0 < need) :
    ¬ PermittedDivision income need income ∧
    ((∃ share, share + share = income ∧ need ≤ share) ↔
      2 * need ≤ income ∧ ∃ k, k + k = income) := by
  refine ⟨(excluded_heir positive income).1,?_⟩
  constructor
  · rintro ⟨k,h,hk⟩
    exact ⟨by omega,k,h⟩
  · rintro ⟨_,k,h⟩
    exact ⟨k,h,by omega⟩

/- §§252, 308, 310–311. Two branches. Belonging, tested experience
and being delegated must meet in the same candidate. No double seat. -/
def qualified (belongs sent : Bool → A → Prop) (tested : A → Prop)
    (g : Bool) (a : A) := belongs g a ∧ sent g a ∧ tested a

theorem seats (belongs sent : Bool → A → Prop) (tested : A → Prop)
    (each : ∀ i, ∃ a, qualified belongs sent tested i a) :
    (∃ choose : Bool → A, (∀ i, qualified belongs sent tested i (choose i)) ∧
      choose false ≠ choose true) ↔
    ∃ a b, a ≠ b ∧ (∃ i, qualified belongs sent tested i a) ∧
      ∃ j, qualified belongs sent tested j b :=
  Incorporation.two_vacancies _ each

theorem oneInsider :
    ∃ belongs sent : Bool → Bool → Prop, ∃ tested : Bool → Prop,
      (∀ i, ∃ a, qualified belongs sent tested i a) ∧
      (∀ a, ∃ i, belongs i a) ∧
      ¬ (∃ choose : Bool → Bool, (∀ i, qualified belongs sent tested i (choose i)) ∧
        choose false ≠ choose true) := by
  refine ⟨fun _ _ => True,fun _ a => a = true,fun _ => True,
    fun _ => ⟨true,trivial,rfl,trivial⟩, fun _ => ⟨true,trivial⟩,?_⟩
  rintro ⟨c,h,ne⟩
  exact ne ((h false).2.1.trans (h true).2.1.symm)

/- §§309, 311. Authorization selects a speaker. A prior instruction fixes
a vote with no further input. Conditional rules are a different question. -/
theorem fixedVote (topic : X → A) (vote : X → Bool) :
    (∃ prior : A → Bool, ∀ x, prior (topic x) = vote x) ↔
    ∀ x y, topic x = topic y → vote x = vote y := by
  constructor
  · rintro ⟨prior,h⟩ x y eq
    exact (h x).symm.trans ((congrArg prior eq).trans (h y))
  · intro h
    let _ : DecidablePred (fun a => ∃ x, topic x = a ∧ vote x = true) := fun _ => Classical.propDecidable _
    let prior := fun a => decide (∃ x, topic x = a ∧ vote x = true)
    refine ⟨prior,?_⟩
    intro x
    cases hx : vote x with
    | true => exact decide_eq_true ⟨x,rfl,hx⟩
    | false =>
      apply decide_eq_false
      rintro ⟨y,eq,yes⟩
      exact Bool.noConfusion (yes.symm.trans ((h y x eq).trans hx))

theorem revisedVote :
    let earlier := Prod.fst (α := Bool) (β := Bool)
    let after := fun x : Bool × Bool => x.1 && x.2
    (∀ a, ∃ y z, earlier y = a ∧ earlier z = a ∧ y ≠ z) ∧
    ¬ (∃ prior : Bool → Bool, ∀ x, prior (earlier x) = after x) ∧
    ∃ rule : Bool → Bool → Bool, ∀ x, rule (earlier x) x.2 = after x := by
  intro earlier after
  refine ⟨fun a => ⟨(a,true),(a,false),rfl,rfl,fun e => Bool.noConfusion (congrArg Prod.snd e)⟩,?_,fun a b => a && b,fun _ => rfl⟩
  intro prior
  have bad : true = false := (fixedVote earlier after).mp prior (true,true) (true,false) rfl
  cases bad

/- §§308–311. A simultaneous test of membership, distinct seats, trust
and a genuinely revisable vote. The hearing is a stylized binary signal. -/
theorem authorizedRevision (belongs sent : Bool → A → Prop) (tested : A → Prop)
    (each : ∀ i, ∃ a, qualified belongs sent tested i a)
    (pool : ∃ a b, a ≠ b ∧ (∃ i, qualified belongs sent tested i a) ∧
      ∃ j, qualified belongs sent tested j b) :
    ∃ choose : Bool → A, (∀ i, belongs i (choose i) ∧ sent i (choose i) ∧ tested (choose i)) ∧
      choose false ≠ choose true ∧
      ∃ vote : A → Bool → Bool,
        (∀ evidence, vote (choose false) evidence = vote (choose true) evidence) ∧
        ¬ ∃ prior : Bool → Bool, ∀ i evidence, prior i = vote (choose i) evidence := by
  obtain ⟨choose,h,ne⟩ := (seats belongs sent tested each).mpr pool
  refine ⟨choose,h,ne,fun _ evidence => evidence,fun _ => rfl,?_⟩
  rintro ⟨prior,fix⟩
  exact Bool.noConfusion ((fix false false).symm.trans (fix false true))

/- §311. Winning among those present need not mean winning among
eligible voters. Restricted to two sides with one side fully mobilized. -/
theorem turnout (bloc other abstain : Nat) (feasible : abstain ≤ other) :
    (bloc < other ∧ other - abstain < bloc) ↔
    bloc < other ∧ other - bloc < abstain := by omega

/- §313. Testing unanimity *between* chambers as an extra assumption.
A second check helps exactly when it catches some first-chamber error. -/
def Mistake (accept sound : X → Prop) (x : X) := accept x ∧ ¬ sound x

theorem secondChamber (first second sound : X → Prop) :
    (∀ x, Mistake (fun y => first y ∧ second y) sound x → Mistake first sound x) ∧
    ((∃ x, Mistake first sound x ∧ ¬ Mistake (fun y => first y ∧ second y) sound x) ↔
      ∃ x, first x ∧ ¬ sound x ∧ ¬ second x) := by
  refine ⟨fun _ h => ⟨h.1.1,h.2⟩,?_⟩
  constructor
  · rintro ⟨x,⟨h,no⟩,stop⟩
    exact ⟨x,h,no,fun s => stop ⟨⟨h,s⟩,no⟩⟩
  · rintro ⟨x,h,no,veto⟩
    exact ⟨x,⟨h,no⟩,fun t => veto t.1.2⟩

/- §§295, 301, 314–315. Public access can add to a final tally. A
published summary of the proceedings may again collapse distinctions. -/
theorem publishedProceedings (outcome : X → A) (debate : X → B)
    (publish : B → C) (issue : X → Prop) :
    Expresses (fun x => (outcome x,publish (debate x))) issue ↔
      ∀ x y, outcome x = outcome y → issue x → ¬ issue y →
        publish (debate x) ≠ publish (debate y) :=
  complementaryReview outcome (fun x => publish (debate x)) issue

def Established (view : X → A) (p : X → Prop) (x : X) :=
  ∀ y, view x = view y → p y

theorem publicLearning (old : X → A) (debate : X → B)
    (p : X → Prop) (x : X) :
    (Established old p x → Established (fun y => (old y,debate y)) p x) ∧
    ((Established (fun y => (old y,debate y)) p x ∧ ¬ Established old p x) ↔
      (∃ y, old x = old y ∧ ¬ p y) ∧
      ∀ y, old x = old y → ¬ p y → debate x ≠ debate y) := by
  refine ⟨fun h y e => h y (congrArg Prod.fst e),?_⟩
  constructor
  · rintro ⟨now,before⟩
    refine ⟨?_,fun y same no eq => no (now y (Prod.ext same eq))⟩
    apply Classical.byContradiction
    intro miss
    exact before fun y e => Classical.byContradiction (fun no => miss ⟨y,e,no⟩)
  · rintro ⟨⟨y,e,no⟩,sep⟩
    exact ⟨fun z both => Classical.byContradiction (fun bad =>
      sep z (congrArg Prod.fst both) bad (congrArg Prod.snd both)),
      fun h => no (h y e)⟩

/- The same variation permits a public check only if publication retains
it. An edited report of the original request adds nothing in this case. -/
theorem recordAndMandate :
    let before := Prod.fst (α := Bool) (β := Bool)
    let evidence := Prod.snd (α := Bool) (β := Bool)
    let revise := fun x : Bool × Bool => x.1 = true ∧ x.2 = false
    Expresses (fun x => (before x,evidence x)) revise ∧
    ¬ Expresses (fun x => (before x,before x)) revise ∧
    Established (fun x => (before x,evidence x)) revise (true,false) ∧
    ¬ Established before revise (true,false) := by
  intro before evidence revise
  have learns := (publicLearning before evidence revise (true,false)).2
  refine ⟨⟨revise, fun _ => Iff.rfl⟩,
    lost_distinction (a := (true,false)) (b := (true,true)) rfl
      ⟨rfl,rfl⟩ (by decide),learns.mpr ?_⟩
  refine ⟨⟨(true,true),rfl,by decide⟩,?_⟩
  intro y e no eq
  exact no ⟨e.symm,eq.symm⟩

/- §§314–318. A need is known but an attribution of responsibility may
still be wrong. Coordinates stand for need and attribution respectively. -/
theorem publicMixture :
    let need := fun x : Bool × Bool => x.1 = true
    let responsible := fun x : Bool × Bool => x.2 = true
    let view := fun x : Bool × Bool => (x.1,true)
    (Established view need (true,false) ∧ ¬ Established (fun _ => ()) need (true,false)) ∧
    ¬ Expresses view responsible ∧
    (∃ allegation : Bool × Bool → Prop, ∀ x, need x → allegation (view x)) := by
  intro need responsible view
  refine ⟨⟨?_,fun all => Bool.noConfusion (all (false,false) rfl)⟩,
    lost_distinction (a := (true,true)) (b := (true,false)) rfl rfl (by decide),
    fun v => v.2 = true, fun _ _ => rfl⟩
  intro y eq
  exact (congrArg Prod.fst eq).symm

/- §319 explicitly recalls §218. What a speaker says and the audience's
uptake can vary independently in this test. -/
theorem reception (message : A) (receptive : B → Prop) {u v : B}
    (yes : receptive u) (no : ¬ receptive v) :
    ¬ Expresses (Prod.fst : A × B → A) (fun z => z.1 = message ∧ receptive z.2) := by
  intro read
  have h := (danger_in_context v (fun a b => a = message ∧ receptive b)).mp read
  exact no ((h message u).mp ⟨rfl,yes⟩).2

/-- §320 returns to §279. In the moment of final decision, the subjectivity
    identified with the substantial will takes a personal form. -/
theorem princely_power (united personal : X → Prop)
    (embodies : A → X → Prop)
    (decision : ∃ m, united m)
    (asSubject : ∀ m, united m → personal m)
    (asPerson : ∀ m, personal m → ∃ a, embodies a m) :
    ∃ a m, embodies a m ∧ united m := by
  obtain ⟨a,m,h,_,k⟩ :=
    decisive_subject united personal embodies decision asSubject asPerson
  exact ⟨a,m,k,h⟩

end PhilosophyLean.RightDevelopment.Deputation
