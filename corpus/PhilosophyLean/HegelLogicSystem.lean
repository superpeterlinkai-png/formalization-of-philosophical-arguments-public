/-!
# 黑格尔《逻辑学》与《哲学全书》两部书的论证重构

沿用德文版 GW 印刷页和原著段号。工作用的 TEI 和本地 HTML 未随库分发。
GW 11（1812、1813）及 GW 12（1816）以正文为限，GW 12 第 255 页后的附录另计。
GW 20 据 1830 年版。以下使用正文及作者附释，后编的 Zusätze 另有来源。

两部书分别立论。同一数学结构在第二部书再用时，重述该处的解释前提。
这里区分三件事。其一，规定如何表示。其二，采用这种表示后某个论证能走多远。
其三，为什么原文要求从一种规定转入下一种。标为「待证」的地方属于第三问。
下文各处存在量词的见证、反例及归纳均在 Lean 中构造。自然数只用于离散实例。
-/

namespace PhilosophyLean.HegelLogic

/-! ## 一　序言、导论与存在论（GW 11，1812）

第 7–8 页把产生规定的活动归于内容自身。第 15 页说明不能将有待奠定的
思维规则当作现成前提。第 20–21、33 页又回顾《精神现象学》向纯知的历程。
这涉及两种不同的「在先」。纯知有它的来历，不能因此就给逻辑学的首项
添加一个要先行证明它的逻辑命题。第 34–36 页明说同一开端有两面。

以下分三层。先检查什么可算开端中已有的规定。其次考察说它「无规定」时，
这种说法与其中的一项规定有何区别。最后检验在这两层上能否恢复变的两个方向。
-/

variable {X F I S : Type}

def EmptyContent (p : F → Prop) := ∀ f, ¬ p f

def SameContent (p q : F → Prop) := ∀ f, p f ↔ q f

def Difference (p q : F → Prop) := ∃ f, p f ∧ ¬ q f

/-- 「单凭内容」的一种最低要求。同一批规定逐项成立时，判断也须相同。
这只检验一种外延解释，后文将检验这种解释对思辨判断的限制。 -/
def ByContent (v : X → F → Prop) (judge : X → Prop) :=
  ∀ x y, SameContent (v x) (v y) → (judge x ↔ judge y)

-- GW 11, 7–8、15–16　序言与导论｜若某条规则把内容完全相同的两个场合分开，它就另用了所列内容以外的区别。
theorem ruleNeedsMore {v : X → F → Prop} {judge : X → Prop} {x y : X}
    (agree : SameContent (v x) (v y)) (yes : judge x) (no : ¬ judge y) :
    ¬ ByContent v judge := fun rule => no ((rule x y agree).mp yes)

/-- grounds 是回溯已有的论证，internal 只计入同一门科学之内的先行根据。
这一限制区分开端的展示顺序与其来历，不假设黑格尔已完成《现象学》的演绎。 -/
def PriorInside (internal : X → Prop) (grounds : X → X → Prop) (x : X) :=
  ∃ y, internal y ∧ grounds y x

-- GW 11, 15、20–21、33–36　纯知的来历与逻辑开端｜若开端有来历而在本科学中没有先行根据，那么给出其来历的每一项都在这一根据序列之外。
theorem recollectionOutside {internal : X → Prop} {grounds : X → X → Prop} {x : X}
    (origin : ∃ y, grounds y x) (first : ¬ PriorInside internal grounds x) :
    (∃ y, grounds y x ∧ ¬ internal y) ∧ ∀ y, grounds y x → ¬ internal y := by
  have outside : ∀ y, grounds y x → ¬ internal y :=
    fun y comes belongs => first ⟨y, belongs, comes⟩
  obtain ⟨y, comes⟩ := origin
  exact ⟨⟨y, comes, outside y comes⟩, outside⟩

/-- 第 25 页的 bestimmte Negation 指向特定来源，结果中还含有其所由出。
先按「从结果可找回来源的规定」检验一个较强的保存条件。 -/
def RetainsSource (neg : (F → Prop) → I → Prop)
    (read : (I → Prop) → F → Prop) :=
  (∀ p, SameContent (read (neg p)) p) ∧
  ∀ p q, SameContent p q → SameContent (read p) (read q)

-- GW 11, 24–25　规定的否定｜若能从结果找回来源的规定，且判读只看结果内容，两个有内容差异的来源就不能都消解成同一个空结果。
theorem determinateNegation {neg : (F → Prop) → I → Prop}
    {read : (I → Prop) → F → Prop} (retains : RetainsSource neg read)
    {p q : F → Prop} (distinguished : Difference p q) :
    ¬ SameContent (neg p) (neg q) := by
  intro collapsed
  obtain ⟨i, yes, no⟩ := distinguished
  have inResult := (retains.1 p i).mpr yes
  exact no ((retains.1 q i).mp ((retains.2 _ _ collapsed i).mp inResult))

/-- GW 11, 33、36–38。分析开端的表象会把内在关系当成现成的东西。
Contrast 列举两个方向。RevisitHegel.lean 让区分方式的范围保持开放。 -/
inductive Contrast where
  | outward
  | within

structure Analysis (p : F → Prop) where
  divides : F → Contrast → Prop
  mediated : Contrast → Prop
  marked : ∀ i, p i → ∃ mode, divides i mode
  relates : ∀ i mode, divides i mode → mediated mode

def Unmediated {p : F → Prop} (a : Analysis p) :=
  ¬ a.mediated .outward ∧ ¬ a.mediated .within

-- GW 11, 33、36–38。marked 要求每项规定有所区分，relates 要求对应中介。此处只谈开端的呈现，其来历见 recollectionOutside。
theorem unmediatedBeginning {p : F → Prop} (a : Analysis p) (first : Unmediated a) :
    EmptyContent p := by
  intro i hi
  obtain ⟨mode, cuts⟩ := a.marked i hi
  have med := a.relates i mode cuts
  cases mode with
  | outward => exact first.1 med
  | within => exact first.2 med

/- 第 36–37 页暂把「开端」理解为尚无而应当有，遂可在这一表象里析出
有与无。原文随即指出，这预先承认开端是含有关系的具体统一。
把开端叫作「我」或「绝对者」（第 38–40 页）也遇到同一问题。 -/
-- GW 11, 36–40　分析开端的表象｜若换名以后确能从某一项内容区分新旧开端，那个新开端就已经含有中介。
theorem richerName {p q : F → Prop} (a : Analysis p) (extra : Difference p q) :
    a.mediated .outward ∨ a.mediated .within := by
  obtain ⟨i, marked, _⟩ := extra
  obtain ⟨mode, why⟩ := a.marked i marked
  have med := a.relates i mode why
  cases mode with
  | outward => exact Or.inl med
  | within => exact Or.inr med

-- GW 11, 43–44　纯有与纯无｜两者若都无任何内容规定，就找不到使一方成立而另一方不成立的规定。
theorem noCriterion {being nothing : F → Prop}
    (b : EmptyContent being) (n : EmptyContent nothing) :
    SameContent being nothing ∧ ¬ Difference being nothing := by
  constructor
  · exact fun f => ⟨fun h => (b f h).elim, fun h => (n f h).elim⟩
  · rintro ⟨f, yes, _⟩
    exact b f yes

-- GW 11, 43–45。B 节另行描写纯无的空。empty 来自这一步。SameContent 只比较列出的规定，未涉及两项如何各自消逝。
theorem fromOpeningToSameness {being nothing : F → Prop}
    (a : Analysis being) (first : Unmediated a) (empty : EmptyContent nothing) :
    SameContent being nothing ∧ ¬ Difference nothing being :=
  ⟨(noCriterion (unmediatedBeginning a first) empty).1,
   (noCriterion empty (unmediatedBeginning a first)).2⟩

/- 第 45 页明分纯无、某物的无与已经涉及有的非有。如果把第 25 页的
规定否定直接等同于每次都产生纯无的操作，来源差异就不能保留。 -/
-- GW 11, 25、44–45　纯无与规定的否定｜如果否定的结果能保存来源的差别，否定一个已有规定的对象与否定无规定的开端便不能同样只剩纯无。
theorem pureNothingNotEveryNegation {neg : (F → Prop) → I → Prop}
    {read : (I → Prop) → F → Prop} (retain : RetainsSource neg read)
    {p q : F → Prop} (a : Analysis p) (first : Unmediated a)
    (marked : ∃ i, q i) (emptyResult : EmptyContent (neg p)) :
    ¬ EmptyContent (neg q) := by
  obtain ⟨i, yes⟩ := marked
  have diff : Difference q p := ⟨i, yes, unmediatedBeginning a first i⟩
  exact fun collapsed => determinateNegation retain diff (noCriterion collapsed emptyResult).1

/- GW 11, 44。原文先说已经过渡（übergegangen ist），又说双方各自消逝。
Pole 标识两处名称。两个不同的位置和允许画哪些关系均属这一试验的设置。 -/
inductive Pole where
  | being
  | nothing
  deriving DecidableEq

def BothWays (r : Pole → Pole → Prop) :=
  r .nothing .being ∧ r .being .nothing

-- GW 11, 44–45。两种关系都只连接内容相同的位置。允许留在原位与否由模型决定，详见 RevisitHegel.lean。
theorem transitionUnderdetermined :
    ∃ v : Pole → Bool → Prop, SameContent (v .being) (v .nothing) ∧
      ∃ r s, BothWays r ∧ ¬ BothWays s := by
  let v : Pole → Bool → Prop := fun _ _ => False
  have eqv : ∀ x y, SameContent (v x) (v y) :=
    fun _ _ => (noCriterion (fun _ h => h) (fun _ h => h)).1
  exact ⟨v, eqv .being .nothing, fun x y => SameContent (v x) (v y) ∧ x ≠ y,
    fun x y => SameContent (v x) (v y) ∧ x = y,
    ⟨⟨eqv .nothing .being, by decide⟩, ⟨eqv .being .nothing, by decide⟩⟩, fun h => by cases h.1.2⟩

-- GW 11, 47–50　被说出的区别｜句子可以指明哪一项叫作「有」，但这个指认无法只凭开端与纯无的内容作出。
theorem namedDifference {v : Pole → F → Prop} (a : Analysis (v .being))
    (first : Unmediated a) (empty : EmptyContent (v .nothing)) :
    ¬ ByContent v (fun slot => slot = .being) :=
  ruleNeedsMore (fromOpeningToSameness a first empty).1 rfl (by decide)

/- 第 43、51 页说，无规定性恰因与有规定者相对而有了规定性。
用两层语言检验。原有的可列举规定是 F。把「无任何原有规定」作为
关于整组规定的判断记作 none，原有各项则记作 some i。 -/
def reflectContent (p : F → Prop) : Option F → Prop
  | none => EmptyContent p
  | some i => p i

-- GW 11, 43、50–51　无规定性作为规定｜无规定性可把开端与任何已有规定的对象区别开来，但若把它当作开端原有的一项规定，便与原先的无规定性冲突。
theorem reflectiveContrast {p q : F → Prop} (a : Analysis p) (first : Unmediated a)
    (determined : ∃ i, q i) :
    Difference (reflectContent p) (reflectContent q) ∧
    ¬ ∃ i, p i ↔ EmptyContent p := by
  have empty := unmediatedBeginning a first
  obtain ⟨i, qi⟩ := determined
  refine ⟨⟨none, empty, fun e => e i qi⟩, ?_⟩
  rintro ⟨j, records⟩
  exact empty j (records.mpr empty)

-- GW 11, 50–51　反思的限度｜把无规定性说出来仍会同时适用于纯有和纯无。任一同值内容在增添这项反思规定后仍同值。
theorem reflectionRespectsSameness {p q : F → Prop} (same : SameContent p q) :
    SameContent (reflectContent p) (reflectContent q) := by
  intro slot
  cases slot with
  | some i => exact same i
  | none => exact ⟨fun e i h => e i ((same i).mpr h), fun e i h => e i ((same i).mp h)⟩

/-- 在第 49、52–53 页讨论的表达层次，作出一个判断和判断能说出哪一项
规定也须区别。这里采用最弱的语义条件，即一个真切的内容增量须有见证。 -/
def Adds (subject predicate : F → Prop) := Difference predicate subject

-- GW 11, 52–53　说出纯有与纯无｜重复「有是有」没有增加规定。若改述确实给空内容增加了一项，所得谓词便不再适合作无中介的开端。
theorem assertionDilemma {p q : F → Prop} (a : Analysis q) :
    ¬ Adds p p ∧ (Adds p q → ¬ Unmediated a) := by
  constructor
  · rintro ⟨i, h, no⟩
    exact no h
  · intro gain first
    exact (richerName a gain).elim first.1 first.2

/- 第 53 页讨论「无被思、被说」时特意论及一种异议，即这里存在的是
思维或表象。把出现的行为与它表达的内容分开，能在次一层精确地推出关系。 -/
-- GW 11, 53　无在思维中的有｜一个表达纯无的实际行为足以使纯无与某个存在着的行为相关，即使这个行为所表达的内容没有任何一项规定。
theorem thoughtOfNothing {uttered : X → Prop} {says : X → Pole → Prop}
    {v : Pole → F → Prop} (empty : EmptyContent (v .nothing))
    (thought : ∃ x, uttered x ∧ says x .nothing) :
    (∃ x, uttered x ∧ says x .nothing) ∧
    ¬ ∀ x p, uttered x → says x p → ∃ i, v p i := by
  refine ⟨thought, ?_⟩
  intro all
  obtain ⟨x, existsAct, speaks⟩ := thought
  obtain ⟨i, mark⟩ := all x .nothing existsAct speaks
  exact empty i mark

/-- 第 54–55 页提醒不能先把有和无拆成两个已独立的条件，再求外力使之
相联。下面只检验把过渡当作普通严格二元关系的读法。若过渡真由所列内容
决定，固定出发项后能否通向某一项，必须在目标内容相同处给出同一判断。 -/
def TargetFromContent (v : Pole → F → Prop) (r : Pole → Pole → Prop) :=
  ∀ fromPole, ByContent v (r fromPole)

-- GW 11, 49–55　严格过渡的困难｜若过渡只看反思后列出的目标内容，两向过渡亦会分别成为向自身的过渡，因而与严格排除自返的读法不相容。
theorem reflectedPassage {v : Pole → F → Prop} (a : Analysis (v .being))
    (first : Unmediated a) (empty : EmptyContent (v .nothing))
    {r : Pole → Pole → Prop}
    (byTarget : TargetFromContent (fun slot => reflectContent (v slot)) r)
    (cross : BothWays r) : r .being .being ∧ r .nothing .nothing := by
  have reflected := reflectionRespectsSameness (fromOpeningToSameness a first empty).1
  exact ⟨(byTarget .being _ _ reflected).mpr cross.2,
         (byTarget .nothing _ _ reflected).mp cross.1⟩

-- 待证 GW 11, 44、50–55　已经过渡｜无规定性可以反思为对有规定者的否定。若要按第 51 页把这种否定认作有本身的纯否定性，还须解释这个对立如何由有自身产生，以及它为何表现为向无的过渡。

/- 第 56–58 页把 Entstehen、Vergehen 分作双向，又提出每一方向本身
包含反向。给定双向运动后，考察将双方作为环节保存、放弃方向的结果。
这里可以证明保留了什么和舍弃了什么，不能由静态投影替代运动自行停止。 -/
def MomentsOf (d : Pole × Pole) (p : Pole) := p = d.1 ∨ p = d.2

def IsDirection (r : Pole → Pole → Prop) (d : Pole × Pole) :=
  r d.1 d.2 ∧ d.1 ≠ d.2

-- GW 11, 56–57　发生与消逝｜给定双向过渡，每个方向都可反转成另一方向，且两者逐项保留同一对环节。
theorem oppositeDirections {r : Pole → Pole → Prop} (both : BothWays r)
    {d : Pole × Pole} (valid : IsDirection r d) :
    IsDirection r (d.2, d.1) ∧ d ≠ (d.2, d.1) ∧
    SameContent (MomentsOf d) (MomentsOf (d.2,d.1)) := by
  refine ⟨⟨?_, valid.2.symm⟩, fun eq => valid.2 (congrArg Prod.fst eq), ?_⟩
  · obtain ⟨x,y⟩ := d
    cases x <;> cases y
    · exact (valid.2 rfl).elim
    · exact both.1
    · exact both.2
    · exact (valid.2 rfl).elim
  · exact fun _ => ⟨fun h => h.elim Or.inr Or.inl, fun h => h.elim Or.inr Or.inl⟩

-- GW 11, 57–59　保存环节与方向的消失｜若结果只保留发生、消逝共有的环节，按保留内容便无法重构原先朝哪个方向运动。
theorem retainedMomentsLoseOrientation {r : Pole → Pole → Prop} (both : BothWays r) :
    ¬ ∃ startsWithBeing : Pole × Pole → Prop,
      ByContent MomentsOf startsWithBeing ∧
      ∀ d, IsDirection r d → (startsWithBeing d ↔ d.1 = .being) := by
  rintro ⟨distinguish, rule, reads⟩
  have forward : IsDirection r (.being, .nothing) := ⟨both.2, by decide⟩
  obtain ⟨reverse, _, same⟩ := oppositeDirections both forward
  have yes := (reads _ forward).mpr rfl
  have no : ¬ distinguish (.nothing, .being) := fun h =>
    (by decide : Pole.nothing ≠ Pole.being) ((reads _ reverse).mp h)
  exact ruleNeedsMore same yes no rule

-- 待证 GW 11, 57–59　变的扬弃｜把两方向共有的环节保留下来会失去原先的方向。变为何自行失去支撑它的区别，所得统一又为何具有直接存在的形式，仍待解释。

/-- 以某项规定为界。改变界线两侧的次序，正、反关系一同交换。 -/
def Limit (q : X → Prop) (x y : X) := q x ∧ ¬ q y

-- GW 11, 67–75、79–82　界限与有限｜使某物有别于他物的界限，也使它成为对方的他物。这里用相反规定交换两方。
theorem otherOfOther {q : X → Prop} {x y : X} (h : Limit q x y) :
    Limit (fun z => ¬ q z) y x ∧ x ≠ y := by
  exact ⟨⟨h.2, fun no => no h.1⟩, fun eq => h.2 (eq ▸ h.1)⟩

/-- 多个一就其排斥而相异，就计量单位而相同。标号只表示位置。 -/
def Copies (unit : F) (n : Nat) : Fin n → F := fun _ => unit

-- GW 11, 91–99、108、121–125　诸一与数｜两位置彼此排斥仍可共用一个单位。量的离散方面由位置给出。
theorem manyOnes (u : F) {n : Nat} {i j : Fin n} (d : i ≠ j) :
    Limit (fun k => k = i) i j ∧ Copies u n i = Copies u n j :=
  ⟨⟨rfl, fun h => d h.symm⟩, rfl⟩

/-- 把计量写成单位乘个数，固定单位就是正比的一种读法。 -/
def measured (unit count : Nat) := unit * count

-- GW 11, 124–127、179–182　单位、数目与正比｜把一组同单位的数目分为两部分再测量，所得的和等于合并测量值。
theorem sameUnit (u a b : Nat) :
    measured u (a+b) = measured u a + measured u b :=
  Nat.mul_add u a b

-- GW 11，182–187 页为定和到幂比。定积另见第二版 GW 21，313–316 页。第一式只验因子重排，第二式在单位与数目相同处验平方缩放。
theorem ratios (u n k : Nat) :
    measured (u*k) n = measured u (k*n) ∧
    measured (u*k) (u*k) = measured u u * (k*k) := by
  unfold measured
  constructor
  · exact Nat.mul_assoc _ _ _
  · rw [Nat.mul_assoc u k (u*k), ← Nat.mul_assoc k u k,
        Nat.mul_comm k u, Nat.mul_assoc u k k, ← Nat.mul_assoc u u (k*k)]

/-- 一条离散变化序列中，至少有一步使起初的质失效。归纳只用有限段上
规定的可判定性，不预设节点的位置、唯一性或临界值之后的单调性。 -/
def Knot (q : Nat → Prop) (n : Nat) := Limit q n (n+1)

-- GW 11, 192–198、215–220　尺度与节点线｜初项有某质而末项失去它，有限可判定序列中必有相邻两项跨过此界。
theorem aKnot (q : Nat → Prop) [DecidablePred q] (start : q 0)
    (n : Nat) (finish : ¬ q n) : ∃ k, k < n ∧ Knot q k := by
  induction n with
  | zero => exact (finish start).elim
  | succ n ih =>
    by_cases h : q n
    · exact ⟨n, Nat.lt_succ_self n, h, finish⟩
    · obtain ⟨k, lt, node⟩ := ih h
      exact ⟨k, Nat.lt_succ_of_lt lt, node⟩

-- GW 11, 217–224　原尺度的丧失｜同一数量步骤从旧质看是越界，从相反规定看取得新界。这里仅刻画相反规定。
theorem scaleCrossing (q : Nat → Prop) [DecidablePred q] (unit n : Nat)
    (start : q (measured unit 0)) (finish : ¬ q (measured unit n)) :
    ∃ k, k < n ∧ Limit (fun z => ¬ q z)
       (measured unit k + measured unit 1) (measured unit k) := by
  obtain ⟨k, lt, h⟩ := aKnot (fun i => q (measured unit i)) start n finish
  refine ⟨k, lt, ?_⟩
  rw [← sameUnit]
  exact ⟨h.2, fun no => no h.1⟩

-- 待证 GW 11, 224–231、241　向本质的过渡｜相反规定不能说明质与量何以同降为无差别的环节，更没有产生反思。

/-! ## 二　本质论（GW 11，1813）

第 249–257 页将反思自身与过渡到另一个直接者区别开来。以下只就一个
反思规定如何预设对方工作。依存表示成立所需的条件，排斥表示不容共同成立。
同一层面兼用两者会出现什么后果，可以先检验。 -/

def Requires (p q : X → Prop) := ∀ x, p x → q x
def Excludes (p q : X → Prop) := ∀ x, p x → ¬ q x

-- GW 11, 258–272、279–281　对立和矛盾｜若正、反互为成立条件，又在同一承载者上相斥，则两者都没有独立实例。
theorem neitherIsolated {p q : X → Prop} (pq : Requires p q)
    (qp : Requires q p) (ex : Excludes p q) : EmptyContent p ∧ EmptyContent q :=
  ⟨fun x h => ex x h (pq x h), fun x h => ex x (qp x h) h⟩

/- 第 281 页强调结果亦有肯定面。用「以对方为关系项」区别于「对方谓词也
适用于我」。给定关联后，从各自一端都能找到另一端。只给两组人还不能重建谁同谁关联，见 differentFamilies。 -/
def Relational (r : X → X → Prop) (p q : X → Prop) :=
  (∀ x, p x ↔ ∃ y, r x y ∧ q y) ∧ (∀ y, q y ↔ ∃ x, r x y ∧ p x)

-- GW 11，279–283、291 页　若两端相斥且各须有另一关系项，那么给出 p 的一例，就可找到与之相连而有别的 q 的一例。
theorem opposedTerms {r : X → X → Prop} {p q : X → Prop}
    (rel : Relational r p q) (ex : Excludes p q) (x : X) (px : p x) :
    ∃ y, q y ∧ x ≠ y ∧ r x y := by
  obtain ⟨y, edge, hy⟩ := (rel.1 x).mp px
  exact ⟨y, hy, (otherOfOther (q := q) (x := y) (y := x) ⟨hy, ex x px⟩).2.symm, edge⟩

-- 待证 GW 11, 281–294　矛盾的解决｜语义区分给出了正反相依的读法。反思规定自身的独立性如何消解为根据仍待重构。

/-- 形式根据和被说明者具有同样的适用范围。 -/
def FormalGround (g p : X → Prop) := SameContent g p

-- GW 11, 302–312　形式根据与实在根据｜若根据与结果在每一场合同值，单凭这层关系反向说明同样成立，无法选出解释方向。
theorem reversibleExplanation {g p : X → Prop} (h : FormalGround g p) :
    FormalGround p g := fun x => (h x).symm

/-- 第 319 页特别区分入口条件和混在其间的无关情状。need 选出所需项，
present 记录某情状中实有的项。充足性须另外给出。 -/
def Complete (need : I → Prop) (present : X → I → Prop) (x : X) :=
  ∀ i, need i → present x i

def SameRelevant (need : I → Prop) (present : X → I → Prop) (x y : X) :=
  ∀ i, need i → (present x i ↔ present y i)

variable {need : I → Prop} {present : X → I → Prop} {occurs : X → Prop}

-- GW 11, 314–321　条件与实存｜若两个场合在所需各项上一致，其中一处具足的条件可在另一处逐项重建。
theorem transferConditions {x y : X} (same : SameRelevant need present x y)
    (all : Complete need present x) : Complete need present y :=
  fun i hi => (same i hi).mp (all i hi)

/-- 可见性质由一组必要且合起来充足的条件刻画。 -/
structure ConditionLaw (need : I → Prop) (present : X → I → Prop)
    (occurs : X → Prop) : Prop where
  necessary : ∀ x, occurs x → Complete need present x
  sufficient : ∀ x, Complete need present x → occurs x

-- GW 11, 327–333、342–347　物的属性与现象的规律｜条件既各自必要又联合充分时，改变无关情状不改变性质是否显现。
theorem lawOfAppearance (law : ConditionLaw need present occurs)
    {x y : X} (same : SameRelevant need present x y) : occurs x ↔ occurs y :=
  ⟨fun h => law.sufficient y (transferConditions same (law.necessary x h)),
   fun h => law.sufficient x (transferConditions (fun i hi => (same i hi).symm)
     (law.necessary y h))⟩

-- GW 11, 354–359　整体与部分｜若某一必要部分缺席，其他部分即使齐备也不足以构成这个整体。
theorem missingPart (law : ConditionLaw need present occurs)
    {i : I} {x : X} (required : need i) (absent : ¬ present x i) : ¬ occurs x :=
  fun hx => absent (law.necessary x hx i required)

/-- 不同的外在表现若能经同一判读恢复内在规定，可由表现反推内在差异。 -/
-- GW 11, 359–369　力、表现与内外｜内在规定可从外部表现恢复时，内在规定不同的两个场合不可能具有相同的表现。
theorem manifestDifference {inside : X → I} {outside : X → F} {read : F → I}
    (recover : ∀ x, read (outside x) = inside x) {x y : X}
    (different : inside x ≠ inside y) : outside x ≠ outside y := by
  intro h
  exact different ((recover x).symm.trans ((congrArg read h).trans (recover y)))

-- 待证 GW 11, 370–381　绝对者、属性与样式｜可恢复的表象关系尚须说明为绝对者自己的显现。

def RelativeNecessity (need : I → Prop) (present : X → I → Prop)
    (p : X → Prop) (x : X) := ∀ y, SameRelevant need present x y → p y

-- GW 11, 381–389　实在可能与相对必然｜全体条件满足，恰好等于结果在保留相关条件的所有场合成立。缺项的其他场合仍可失败。
theorem realPossibility (law : ConditionLaw need present occurs) (x : X) :
    Complete need present x ↔ RelativeNecessity need present occurs x := by
  constructor
  · intro all y same
    exact (lawOfAppearance law same).mp (law.sufficient x all)
  · exact fun h => law.necessary x (h x (fun _ _ => Iff.rfl))

-- GW 11, 387–393　相对性的检验｜在一个条件有时具备、有时缺失的两场合模型中，相对必然与无条件成立分离。
theorem necessityStillRelative :
    ∃ (n : Unit → Prop) (p : Bool → Unit → Prop) (a : Bool → Prop),
      ConditionLaw n p a ∧ RelativeNecessity n p a true ∧ ¬ a false := by
  let n := fun _ : Unit => True
  let p := fun x : Bool => fun _ : Unit => x = true
  let a := fun x : Bool => x = true
  have law : ConditionLaw n p a :=
    ⟨fun _ h _ _ => h, fun _ h => h () True.intro⟩
  exact ⟨n, p, a, law, (realPossibility law true).mp (fun _ _ => rfl),
    missingPart (i := ()) law True.intro (by decide)⟩

def Through {A B C : Type} (r : A → B → Prop) (s : B → C → Prop) (a : A) (c : C) :=
  ∃ b, r a b ∧ s b c

-- GW 11, 394–409　原因、反作用与交互作用｜限定因果链只要求有后效，反作用另要求回到原项。两项互相作用时各自都经对方返回。
theorem reciprocal {r : X → X → Prop} {x y : X} (act : r x y) (react : r y x) :
    Through r r x x ∧ Through r r y y := ⟨⟨y, act, react⟩, ⟨x, react, act⟩⟩

-- GW 11, 407–409　无穷进展｜每一项都有后效和后效返回原因可以分离。自然数后继关系给出反例。
theorem serialWithoutReturn :
    ∃ r : Nat → Nat → Prop, (∀ x, ∃ y, r x y) ∧ ∀ x, ¬ Through r r x x := by
  refine ⟨fun x y => y = x+1, fun x => ⟨_, rfl⟩, ?_⟩
  rintro x ⟨y, a, b⟩
  change y = x+1 at a
  change x = y+1 at b
  omega

-- 待证 GW 11, 409 至 GW 12, 11–16　从实体到概念｜相互作用的回路没有说明必然性如何在显现自身时成为自由。

/-! ## 三　概念论（GW 12，1816）

主观性。保留某个具体个体、涵摄它的种、在其各个种中保持的属。
原文第 81 页区分「发现了这些种」和「再无其他种」。下列三项分别标出
总括、归属和排他，避免从枚举直接得到穷尽。 -/
structure Division (genus : X → Prop) (species : S → X → Prop) : Prop where
  total : ∀ x, genus x → ∃ s, species s x
  within : ∀ s x, species s x → genus x
  apart : ∀ s t x, species s x → species t x → s = t

variable {genus : X → Prop} {species : S → X → Prop}

-- GW 12, 32–52、80–83　普遍、特殊与个别｜属穷尽于种且种彼此排斥时，每个属内个体恰归入一个种。
theorem uniqueSpecies (d : Division genus species) {x : X} (g : genus x) :
    ∃ s, species s x ∧ ∀ t, species t x → t = s := by
  obtain ⟨s, h⟩ := d.total x g
  exact ⟨s, h, fun t ht => d.apart t s x ht h⟩

-- GW 12, 59–71　否定判断和无限判断｜在属内否定一种能推出另有一种，连属也否定时所有种一同排除。
theorem negationInSphere (d : Division genus species) (s : S) (x : X) :
    (genus x → ¬ species s x → ∃ t, t ≠ s ∧ species t x) ∧
    (¬ genus x → ∀ t, ¬ species t x) := by
  constructor
  · intro gx no
    obtain ⟨t, h, _⟩ := uniqueSpecies d gx
    exact ⟨t, fun eq => no (eq ▸ h), h⟩
  · exact fun no t h => no (d.within t x h)

-- GW 12, 71–81　从特称到全称｜一个个体有某规定，尚可有同属的另一对象不具此规定。
theorem oneSubjectDoesNotExhaust :
    ∃ (g q : Bool → Prop), (∃ x, g x ∧ q x) ∧ ¬ Requires g q :=
  ⟨fun _ => True, fun x => x = true, ⟨true, True.intro, rfl⟩,
    fun h => Bool.false_ne_true (h false True.intro)⟩

/-- 按第 87–88 页把评价谓词展开为对象的应有规定和实有性状的符合。
这里的符合限于所有要求得到满足，容许额外性质。 -/
def Adequate (norm : S → I → Prop) (actual : X → I → Prop) (s : S) (x : X) :=
  Complete (norm s) actual x

-- GW 12, 84–89　概念的判断｜若称某物合宜的标准由其种规定，性状中缺一必需项即排除此评价，不能靠另选一标准挽回。
theorem assessmentFails (d : Division genus species)
    {s : S} {x : X} (kind : species s x) {norm : S → I → Prop}
    {i : I} (required : norm s i) (absent : ¬ present x i) :
    ¬ ∃ t, species t x ∧ Adequate norm present t x := by
  rintro ⟨t, ht, fits⟩
  have eq := d.apart t s x ht kind
  subst t
  exact absent (fits i required)

-- GW 12, 90–99　第一格推论｜由个体属某种、该种诸个体皆有某规定，推出这个体有此规定。
theorem firstFigure {x : X} {s : S} {q : X → Prop}
    (minor : species s x) (major : Requires (species s) q) : q x := major x minor

-- GW 12, 99–105　格的变换｜两个谓词同属一个体只能给出交集有实例。反例将它与一个谓词普遍涵摄另一个区别开。
theorem singularMiddleFails :
    ∃ p q : Nat → Prop, (∃ x, p x ∧ q x) ∧ ¬ Requires p q ∧ ¬ Requires q p := by
  refine ⟨fun x => x ≤ 1, fun x => 1 ≤ x, ⟨1, by decide, by decide⟩, ?_, ?_⟩
  · exact fun h => (by decide : ¬ 1 ≤ 0) (h 0 (by decide))
  · exact fun h => (by decide : ¬ 2 ≤ 1) (h 2 (by decide))

-- GW 12, 104–106　数学推论｜两项与同一项等量即可推出彼此等量，质的同一并不在结论中。
theorem quantityOnly (size : X → Nat) {x y m : X}
    (a : size x = size m) (b : size y = size m) : size x = size y := a.trans b.symm

-- GW 12, 111–115　全体性与归纳｜若一切从已考察对象向整个属的推广都有效，取「已考察」自身作谓词便可推出考察已穷尽全属。
theorem inductionCriterion (seen g : X → Prop) :
    (∀ p : X → Prop, (∀ x, g x → seen x → p x) → Requires g p) ↔ Requires g seen := by
  constructor
  · exact fun h => h seen (fun _ _ hx => hx)
  · exact fun all _ tested x gx => tested x gx (all x gx)

-- GW 12, 115–121　类比与必然性｜若相同的是某性质的全部相关条件，本质论的条件规律才允许从一例转移到另一例。
theorem groundedAnalogy (law : ConditionLaw need present occurs)
    {x y : X} (like : SameRelevant need present x y) (hx : occurs x) : occurs y :=
  (lawOfAppearance law like).mp hx

-- GW 12, 121–126　假言与选言推论｜穷尽分类中排除其他种，可确定剩下的一种。用它作中项，再得此种的一项规定。
theorem disjunctive (d : Division genus species) {x : X} {s : S}
    [DecidableEq S] (gx : genus x) (exclude : ∀ t, t ≠ s → ¬ species t x)
    {q : X → Prop} (major : Requires (species s) q) : species s x ∧ q x := by
  obtain ⟨t, h, _⟩ := uniqueSpecies d gx
  have selected : species s x := by
    by_cases eq : t = s
    · exact eq ▸ h
    · exact (exclude t eq h).elim
  exact ⟨selected, firstFigure selected major⟩

-- 待证 GW 12, 126–133　从推论到客观性｜以上推论都要给出个体。由概念自身的中介如何产生客观性，尚未由这些规则解释。

/-! ### 客观性

机械过程考察传递，化学过程考察哪一种差异在产品中消失。用中介关系把
两者与目的论连接。特别区分存在一条成功路径和任意一条路径均达到目的。 -/

def Carries (r : X → X → Prop) (p q : X → Prop) :=
  ∀ x y, p x → r x y → q y

-- GW 12, 133–146　机械过程与中心｜通过一个共同中项传递的规定可分两段检验。中项的选取由关系给出。
theorem communication {r s : X → X → Prop} {p q t : X → Prop}
    (left : Carries r p q) (right : Carries s q t) :
    Carries (Through r s) p t := by
  rintro x z hx ⟨y, xy, yz⟩
  exact right y z (left x y hx xy) yz

-- GW 12, 148–153　化学过程｜相反规定在中性产物中消失。若某一过程要求保留原有的这项规定，它就不能同时完成这种中和。
theorem neutralization {r : X → X → Prop} {p : X → Prop}
    {x z : X} (before : p x) (edge : r x z) (neutral : ¬ p z) :
    ¬ Carries r p p := fun keep => neutral (keep x z before edge)

/-- 有目的的行动须能找到手段，手段还须能实际作用。只说凡有结果就合目的，
在没有可用手段时也会为真。 -/
def Enabled (r : X → X → Prop) (p : X → Prop) :=
  ∀ x, p x → ∃ y, r x y

structure Means (prepare act : X → X → Prop) (start tool goal : X → Prop) : Prop where
  available : Enabled prepare start
  suitable : Carries prepare start tool
  effective : Enabled act tool
  produces : Carries act tool goal

-- GW 12, 154–172　主观目的、手段与实现｜能选取适用手段且手段能起作用时，从每个合格起点都有通向目的的实际路径。
theorem realized {r s : X → X → Prop} {p m goal : X → Prop}
    (means : Means r s p m goal) {x : X} (hx : p x) :
    ∃ z, Through r s x z ∧ goal z := by
  obtain ⟨y, a⟩ := means.available x hx
  obtain ⟨z, b⟩ := means.effective y (means.suitable x y hx a)
  have link : Through r s x z := ⟨y, a, b⟩
  exact ⟨z, link, communication means.suitable means.produces x z hx link⟩

/-! ### 理念

第 182、187–190 页，生命过程把外在对象变为自己的手段，产品须能重新作
自身活动的起点。这里从个体出发，允许每一轮换取不同的手段。
有限轮数并不约定个体永生。 -/
def Rounds (r : X → X → Prop) : Nat → X → X → Prop
  | 0, x, y => x = y
  | n+1, x, y => ∃ z, Rounds r n x z ∧ r z y

-- GW 12, 173–189　生命、同化与再生产｜把已实现的规定重新用作活动条件，就能构造任意给定有限轮数的自我维持路径。
theorem reproduction {r s : X → X → Prop} {p m : X → Prop}
    (self : Means r s p m p) {x : X} (hx : p x) (n : Nat) :
    ∃ y, Rounds (Through r s) n x y ∧ p y := by
  induction n with
  | zero => exact ⟨x, rfl, hx⟩
  | succ n ih =>
    obtain ⟨z, partialRun, hz⟩ := ih
    obtain ⟨y, last, hy⟩ := realized self hz
    exact ⟨y, ⟨z, partialRun, last⟩, hy⟩

-- GW 12, 189–192　类与个体｜同属可以在别的个体上延续。若类中尚有另一成员，失去指定个体后这个类仍有实例。
theorem genusContinues (d : Division genus species) {s : S} {x y : X}
    (different : y ≠ x) (hy : species s y) : ∃ z, genus z ∧ z ≠ x :=
  ⟨y, firstFigure hy (d.within s), different⟩

-- 待证 GW 12, 191–199　从生命到认识｜类有别的实例，仍未说明类如何以自身为对象。

-- GW 12, 199–220　分析、定义、划分和定理｜定义和划分给定后，全属的断言等价于对每一种分别证明。正向用归属，反向用穷尽。
theorem byDivision (d : Division genus species) (p : X → Prop) :
    Requires genus p ↔ ∀ s, Requires (species s) p := by
  constructor
  · exact fun all s x hx => all x (d.within s x hx)
  · intro casesByKind x gx
    obtain ⟨s, hs, _⟩ := uniqueSpecies d gx
    exact firstFigure hs (casesByKind s)

/-- 理论活动从对象取出规定，实践活动把规定带到对象。特地让获知的规定与
实际具备的规定分开。能用同一内容说明二者需要认识的恰当性。 -/
def Accurate (known actual : X → I → Prop) :=
  ∀ x, SameContent (known x) (actual x)

-- GW 12, 220–235　真与善｜若从各个种的性状分别能证明目的所需的每一项，划分就给出整个属的适合性。
theorem fromKindsToGoal (d : Division genus species)
    (each : ∀ s i, need i → Requires (species s) (fun x => present x i)) :
    Requires genus (Complete need present) := by
  intro x gx i hi
  exact ((byDivision d (fun y => present y i)).mpr (fun s => each s i hi)) x gx

-- GW 12, 231–236　理论与实践的会合｜实践反复产出合格对象，对象按穷尽的种类满足要求，认识又逐项准确，则在结果上可认出全部目的规定。
theorem recognizedResult (d : Division genus species)
    {r s : X → X → Prop} {means : X → Prop} (cycle : Means r s genus means genus)
    (each : ∀ t i, need i → Requires (species t) (fun x => present x i))
    {known : X → I → Prop} (readout : Accurate known present)
    {x : X} (gx : genus x) (n : Nat) :
    ∃ y, Rounds (Through r s) n x y ∧ Complete need known y := by
  obtain ⟨y, path, gy⟩ := reproduction cycle gx n
  have full := fromKindsToGoal d each y gy
  exact ⟨y, path, fun i hi => (readout y i).mpr (full i hi)⟩

/-- 第 249–252 页，先前结果是新步骤的起点，开端又在结果中被恢复。
下面检验一种精确读法。若先前规定在每一步都逐项保留，「返回」就不能
解释成末项与首项的规定逐项无差别，否则展开中没有取得新的规定。 -/
def Preserves (v : X → F → Prop) (r : X → X → Prop) :=
  ∀ x y, r x y → ∀ f, v x f → v y f

-- GW 12, 242、249–251　方法与内容｜若每一步都保留已有规定，则此前任一阶段的规定沿有限展开一直保留。
theorem preservedAlong {v : X → F → Prop} {r : X → X → Prop}
    (keep : Preserves v r) {x y : X} {n : Nat} (path : Rounds r n x y) :
    ∀ f, v x f → v y f := by
  induction n generalizing y with
  | zero =>
    change x = y at path
    subst y
    exact fun _ h => h
  | succ n ih =>
    obtain ⟨z, prior, last⟩ := path
    exact fun f h => keep z y last f (ih prior f h)

-- GW 11, 35 与 GW 12, 249–253　返回开端｜有内容增长且逐步保留时，末项不可能在原有意义上恢复空内容。开端作为被中介的环节与原封复原须分开。
theorem returnCannotErase {v : X → F → Prop} {r : X → X → Prop}
    (keep : Preserves v r) {start middle finish : X} {m n : Nat}
    (before : Rounds r m start middle) (after : Rounds r n middle finish)
    (gain : Difference (v middle) (v start)) :
    (∀ f, v start f → v finish f) ∧ ¬ SameContent (v start) (v finish) := by
  obtain ⟨f, acquired, absent⟩ := gain
  have left := preservedAlong keep before
  have right := preservedAlong keep after
  exact ⟨fun i h => right i (left i h), fun eq => absent ((eq f).mpr (right f acquired))⟩

-- 待证 GW 12, 236–253　绝对理念｜末两项检验限定的「会合」与「返回」读法。概念自身如何产生方法及其内容、理念如何自由放出自然，仍未重构。

end PhilosophyLean.HegelLogic

namespace PhilosophyLean.HegelEncyclopedia
open PhilosophyLean.HegelLogic

/-! ## 《哲学全书》1830 年第三版（GW 20）

§§1–18 预示的三分法，到 §§574–577 要从结果回看。用三个可以不同的类型
表示逻辑、自然和精神中所考察的内容。返回要求在选定的内容层次恢复起点。
这个要求比三张箭头接成图形强。§189 再问哪些环节真正能充任中项。 -/
variable {A B C X I S : Type}

def Returns (f : A → B) (g : B → C) (h : C → A) := ∀ a, h (g (f a)) = a

-- §§1、6、8、12　经验与感性｜凡在意识中者都属于经验时，只要有非感性的意识内容，经验就超出感性范围。
theorem experienceWider {conscious experienced sensible : X → Prop}
    (enters : Requires conscious experienced) (case : ∃ x, conscious x ∧ ¬ sensible x) :
    Difference experienced sensible := by
  obtain ⟨x, aware, notSensed⟩ := case
  exact ⟨x, enters x aware, notSensed⟩

-- §§14–18　圆圈与开端｜若经后两种形式确能返回原来的内容，第一步就不能把两个不同起点合并。本条件在书末再用。
theorem firstLegFaithful {f : A → B} {g : B → C} {h : C → A}
    (back : Returns f g h) {x y : A} (eq : f x = f y) : x = y :=
  (back x).symm.trans ((congrArg (fun b => h (g b)) eq).trans (back y))

-- 待证 §§14–18　系统的分部｜可检验保持内容的条件。为何思想的自我规定恰要求逻辑、自然和精神三部，仍须解释。

/-! ### 第一部　逻辑学 -/

-- §§26–36　旧形而上学｜把一个谓词当作全部规定时，另有差异的两对象若共享此谓词，用它无法恢复其分别。
theorem onePredicateInsufficient (test : X → Bool) {x y : X}
    (distinct : x ≠ y) (same : test x = test y) :
    ¬ ∃ decode : Bool → X, ∀ z, decode (test z) = z := by
  rintro ⟨read, h⟩
  exact distinct (firstLegFaithful (f := test) (g := id) (h := read) h same)

-- §§37–40　经验论｜在已观察范围内任意多次相符，只要还有未观察的对象，便有一个在已观察范围成立、在全域失败的谓词。
theorem empiricalLimit {seen domain : X → Prop} {x : X}
    (inDomain : domain x) (unseen : ¬ seen x) :
    ¬ ∀ p : X → Prop, (∀ y, domain y → seen y → p y) → Requires domain p :=
  fun all => unseen ((inductionCriterion seen domain).mp all x inDomain)

-- §§41–44　批判哲学｜抽去一切意识规定得到空内容，所有如此处理的对象在这一描述下相同。
theorem abstraction {content : X → I → Prop}
    (strip : ∀ x, EmptyContent (content x)) (x y : X) :
    SameContent (content x) (content y) := (noCriterion (strip x) (strip y)).1

/-- 直接把握指当前无须重作推导。曾经由复杂推导获得是另一个谓词。 -/
-- §§61–78　直接知识｜只要有一个经学习而能直接把握的内容，将直接性与一切中介排斥的主张就失败。
theorem acquiredImmediacy {immediate learned : X → Prop}
    (familiar : ∃ x, immediate x ∧ learned x) : ¬ Excludes immediate learned := by
  obtain ⟨x, now, once⟩ := familiar
  exact fun excludes => excludes x now once

-- 待证 §§79–83　逻辑的三个方面｜知性、辩证和思辨是每一逻辑内容的三个方面。下面检验规定的转换，未证明其自我扬弃。

-- §§86–90　有、无与变｜若有和无分别不含规定，则借助任何一项内容规定也区分不了它们。
theorem pureBeginning {being nothing : I → Prop}
    (b : EmptyContent being) (n : EmptyContent nothing) :
    ¬ Difference being nothing ∧ ¬ Difference nothing being :=
  ⟨(noCriterion b n).2, (noCriterion n b).2⟩

-- §§91–100　某物与他物、诸一｜按相异定义为他者，同一对诸一互为他者。计量中同为一个单位这一点不消除相异。
theorem relatedOnes (u : I) {n : Nat} {a b : Fin n} (ne : a ≠ b) :
    Limit (fun i => i ≠ a) b a ∧ Copies u n a = Copies u n b := by
  have h := manyOnes u ne
  exact ⟨(otherOfOther h.1).1, h.2⟩

/-- 整数阈值只是 §§107–109 的一种实例，前两单位仍在原尺度之内，
下一单位越界，且越界之后又落在一个有自己上限的尺度之内。 -/
def Band (lo hi x : Nat) := lo ≤ x ∧ x < hi

-- §§102–109　量、数与尺度｜对任意起点，构造量增加而质仍保存的一步，再构造使其落入另一尺度的一步。
theorem twoMeasures (n : Nat) :
    Band n (n+2) n ∧ Band n (n+2) (n+1) ∧
    Knot (Band n (n+2)) (n+1) ∧ Band (n+2) (n+4) (n+2) := by
  unfold Knot Limit Band
  omega

-- §§115–122　同一、差异与对立｜把正反两项的互为条件写成同处共现，同时要求二者相斥，就无法保留任何一方的实例。
theorem clashOfReadings {p q : X → Prop} (pq : Requires p q) (qp : Requires q p)
    (apart : Excludes p q) : ¬ ∃ x, p x ∨ q x := by
  obtain ⟨np, nq⟩ := neitherIsolated pq qp apart
  rintro ⟨x, left | right⟩
  · exact np x left
  · exact nq x right

-- §§123–135　物、现象与部分｜若部分的条件由其在整体中的作用规定，完全移出这一关联便不再有据此意义成立的部分。
theorem partNeedsWhole {part : X → Prop} {whole : A → Prop}
    {inWhole : X → A → Prop} (depends : ∀ x, part x → ∃ a, whole a ∧ inWhole x a)
    {x : X} (detached : ∀ a, whole a → ¬ inWhole x a) : ¬ part x := by
  intro h
  obtain ⟨a, present, member⟩ := depends x h
  exact detached a present member

-- §§136–142　力、内外与现实性｜若内在与外在的内容逐项对应，同一外部表现就排除内部还藏有一项可区分的规定。
theorem outsideDeterminesInside {inside outside : X → I → Prop}
    (equiv : ∀ x, SameContent (inside x) (outside x))
    {x y : X} (same : SameContent (outside x) (outside y)) :
    SameContent (inside x) (inside y) :=
  fun i => (equiv x i).trans ((same i).trans (equiv y i).symm)

-- §§146–149　条件、事情与活动｜具足条件与活动相联才取得结果。用同一条件规律将行动的可能范围从一个场合移到另一个。
theorem conditionsAndActivity {n : I → Prop} {p : X → I → Prop}
    {available result : X → Prop} {act : X → X → Prop}
    (law : ConditionLaw n p available) (canAct : Enabled act available)
    (effect : Carries act available result) {x y : X}
    (ready : Complete n p x) (alike : SameRelevant n p x y) :
    ∃ z, act y z ∧ result z := by
  have hy := (realPossibility law x).mp ready y alike
  obtain ⟨z, a⟩ := canAct y hy
  exact ⟨z, a, effect y z hy a⟩

-- §§150–158　因果与交互作用｜当每次作用都受到原受作用者的反作用时，凡有作用的项也都处于受作用者位置。
theorem agentAlsoPatient {r : X → X → Prop} (react : ∀ x y, r x y → r y x)
    {x : X} (active : ∃ y, r x y) : (∃ y, r y x) ∧ Through r r x x := by
  obtain ⟨y, xy⟩ := active
  have yx := react x y xy
  exact ⟨⟨y, yx⟩, (reciprocal xy yx).1⟩

-- 待证 §§158–163　概念｜作用位置可以交换。必然性的真理是自由，仍需说明主体如何在区分中保持自身。

-- §§163–180　概念与判断｜划分穷尽且互斥时，个体同时属于共同的属与唯一的种。排除其余种所需的是穷尽性。
theorem judgmentByKind {g : X → Prop} {k : S → X → Prop} (d : Division g k)
    {s : S} {x : X} (gx : g x) (other : ∀ t, t ≠ s → ¬ k t x)
    [DecidableEq S] : k s x := by
  exact (disjunctive d gx other (d.within s)).1

/-- 另见本项目 HegelSyllogism 的 §§183–185。此处向后追问三个格中
前提相互依赖时，一条边是否能成为另外两条边的中介。
f、g、h 是各项之间的确定对应，不把一般谓词蕴涵擅自倒转。 -/
def Onto (f : A → B) := ∀ b, ∃ a, f a = b

-- §§183–189　三格的循环｜若从第一项出发能返回，且每个第二项都来自第一项，从第二项出发也能返回。
theorem rotateMiddle {f : A → B} {g : B → C} {h : C → A}
    (back : Returns f g h) (cover : Onto f) : Returns g h f := by
  intro b
  obtain ⟨a, rfl⟩ := cover b
  exact congrArg f (back a)

-- §§189–190　中介的完整性｜只要有第二项不在第一步的值域内，从这一项出发的循环就不可能返回。
theorem unmediatedTerm {f : A → B} {g : B → C} {h : C → A}
    {b : B} (omitted : ∀ a, f a ≠ b) : ¬ Returns g h f :=
  fun back => omitted (h (g b)) (back b)

-- §§190–191　全体性与必然推论｜要按各个种检查全属的性质，分类须覆盖全属。只考察每个种中的一部分还要分别检验覆盖范围。
theorem evidenceByKind {g : X → Prop} {k : S → X → Prop} (d : Division g k)
    (seen : X → Prop) :
    (∀ p : X → Prop, (∀ x, g x → seen x → p x) → Requires g p) ↔
     ∀ s, Requires (k s) seen := (inductionCriterion seen g).trans (byDivision d seen)

-- 待证 §§192–194　客体｜格的循环依赖已有的对应，不能从中读出概念向客体的实现。
-- §§195–199　机械性｜各项通过同一中心联结时，若关系可逆，就能经中心从任一项到另一项。
theorem commonCenter {r : X → X → Prop} {c : X}
    (center : ∀ x, r x c) (back : ∀ x y, r x y → r y x) (x y : X) :
    Through r r x y := ⟨c, center x, back y c (center y)⟩

-- §§200–203　化学性｜对立项经中和失去原差异，再分化到原差异时两段过程各自都无法保持相应输入状态。
theorem chemicalAlternation {join split : X → X → Prop} {tense : X → Prop}
    {x y z : X} (first : join x y) (next : split y z)
    (left : tense x) (middle : ¬ tense y) (right : tense z) :
    ¬ Carries join tense tense ∧ ¬ Carries split (fun w => ¬ tense w) (fun w => ¬ tense w) :=
  ⟨neutralization left first middle, neutralization middle next (fun no => no right)⟩

-- §§204–212　有限目的性｜前一目的的实现成为后一过程的条件时，合成两次手段活动可达后一目的。
theorem productBecomesMeans {r s t u : X → X → Prop} {p m q n goal : X → Prop}
    (one : Means r s p m q) (two : Means t u q n goal) {x : X} (hx : p x) :
    ∃ y, Through (Through r s) (Through t u) x y ∧ goal y := by
  obtain ⟨z, a, hz⟩ := realized one hx
  obtain ⟨y, b, hy⟩ := realized two hz
  exact ⟨y, ⟨z, a, b⟩, hy⟩

-- §§213–222　理念与生命｜使生命自身既为前提又为产品，借两轮中介重建能作起点的个体状态。
theorem lifeCycle {r s : X → X → Prop} {life organ : X → Prop}
    (self : Means r s life organ life) {x : X} (alive : life x) :
    ∃ y, Through (Through r s) (Through r s) x y ∧ life y :=
  productBecomesMeans self self alive

-- §§223–235　认识与意愿｜认识准确时，按目的检验已知规定与检验现实规定，对每个对象给出相同判断。
theorem thoughtAndAct {known actual : X → I → Prop}
    (faithful : Accurate known actual) (endSpec : I → Prop) (x : X) :
    Complete endSpec known x ↔ Complete endSpec actual x :=
  ⟨fun all i hi => (faithful x i).mp (all i hi),
   fun all i hi => (faithful x i).mpr (all i hi)⟩

-- 待证 §§236–244　绝对理念与自然｜目的判断的一致还没有解释自思的理念如何决意把自身作为自然自由放出。

/-! ### 第二部　自然哲学

§249 区分理念中诸阶段的次序与自然的生成。数值模型只检验原文用到的比例
关系。时间、长度、重量、体积均取同一单位下的整数读数，排除以零为分母的读法。
各项物理关系作为文本中给出的前提进入，不由思辨次序推导。 -/

-- §§245–252　自然的阶段｜概念次序可以有相继的阶段，而自然中的生成关系没有相应的一条边。两关系须分别规定。
theorem logicalOrderWithoutProduction :
    ∃ order birth : Nat → Nat → Prop, order 0 1 ∧ order 1 2 ∧
      Through order order 0 2 ∧ ¬ birth 0 1 :=
  ⟨fun a b => a < b, fun a b => a = b, by decide, by decide,
    ⟨1, by decide, by decide⟩, by decide⟩

def Moves (position : A → B) := ∃ t u, t ≠ u ∧ position t ≠ position u

-- §§254–261　空间、时间、地点与运动｜同一轨迹的两次定位若不同，既能分出两个时刻，也能排除一个对所有时刻不变的地点。
theorem changingPlace {atTime : A → B} {t u : A} (different : atTime t ≠ atTime u) :
    Moves atTime ∧ ¬ ∃ p, ∀ v, atTime v = p := by
  refine ⟨⟨t, u, fun eq => different (congrArg atTime eq), different⟩, ?_⟩
  rintro ⟨p, fixed⟩
  exact different ((fixed t).trans (fixed u).symm)

-- §§263–266　有限力学｜在同一速率下，两物体运动量之和等于合并质量的运动量。此处采用质量乘速率的标量式。
theorem sharedMotion (a b v : Nat) : a*v + b*v = (a+b)*v :=
  (Nat.add_mul a b v).symm

def FallLaw (distance : Nat → Nat) (c : Nat) := ∀ t, distance t = c * (t*t)

-- §§267–268　落体｜从路程与时间平方成比例，推出时间扩大 k 倍时路程扩大 k² 倍。
theorem fallScaling {d : Nat → Nat} {c : Nat} (law : FallLaw d c) (t k : Nat) :
    d (t*k) = d t * (k*k) := by
  rw [law, law]
  have square : t*k*(t*k) = t*t*(k*k) := (ratios t 0 k).2
  rw [square, Nat.mul_assoc c (t*t) (k*k)]

-- §§269–271　绝对力学｜在距离三次方与周期平方的比值固定时，距离乘 k²、周期乘 k³ 保持该关系。
theorem orbitScaling (d t c k : Nat) (law : d*d*d = c*(t*t)) :
    (d*(k*k))*(d*(k*k))*(d*(k*k)) = c*((t*(k*k*k))*(t*(k*k*k))) := by
  calc
    _ = (d*d*d)*((k*k*k)*(k*k*k)) := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ = _ := by
      rw [law]
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

-- 待证 §§271–289　物理学的普遍个体性｜比例关系没有生成质化的物质，光、物理元素与气象过程如何组成同一自然个体仍待重构。

/-- §293 的重量与体积比。用交叉乘积比较两个正体积的样本。 -/
def EqualDensity (w v u z : Nat) := 0 < v ∧ 0 < z ∧ w*z = u*v

-- §§290–294　比重｜重量与体积按同一正数放大，两个样本保持相等的比重。
theorem densityScaling (w : Nat) {v k : Nat} (hv : 0 < v) (hk : 0 < k) :
    EqualDensity w v (w*k) (v*k) := by
  refine ⟨hv, Nat.mul_pos hv hk, ?_⟩
  simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

-- §§294–303　凝聚与热｜按原文膨胀的描述，若重量为正且不变、体积增加，则原比重不能保持。
theorem expansionAltersDensity {w v z : Nat} (hw : 0 < w) (expand : v < z) :
    ¬ EqualDensity w v w z :=
  fun same => (Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left expand hw)) same.2.2.symm

-- 待证 §§300–325　声音、热、形态与电｜体积比的变化不能说明物体的振动及其向热的过渡，也没有从晶体形态推出电的差异。

/-- §328 明指 §200 以下。两次变化可以由不同条件促成。即使经历同类状态，
也不预设它们返回数值上同一的物体。 -/
-- §§326–336　化合与分解｜中和再分化给出经中介的过程，且第一段无法把输入的差异原样传给中性产物。
theorem physicalChemistry {join split : X → X → Prop} {tense : X → Prop}
    {x y z : X} (a : join x y) (b : split y z)
    (hx : tense x) (hy : ¬ tense y) (hz : tense z) :
    Through join split x z ∧ ¬ Carries join tense tense :=
  ⟨⟨y, a, b⟩, (chemicalAlternation a b hx hy hz).1⟩

-- §§337–342　地质自然｜若生命须能主动恢复自身，只有作为前提的地质组织、没有这种活动的场合便不属于活的个体。
theorem groundIsNotLiving {life organ : X → Prop} {r s : X → X → Prop}
    (self : Means r s life organ life) {x : X} (inert : ∀ y, ¬ Through r s x y) :
    ¬ life x := by
  intro h
  obtain ⟨y, route, _⟩ := realized self h
  exact inert y route

-- §§343–350　植物的部分与动物的肢体｜若芽能独立成为活的整体，便不满足只有依附于原来整体才可生存的条件。
theorem independentBud {living attached : X → Prop} {bud : X}
    (grows : living bud) (apart : ¬ attached bud) :
    ¬ Requires living attached := fun all => apart (all bud grows)

-- §§352–366　动物的形态与同化｜把内部活动和外部同化解释为两段自我维持活动。在同化恢复原有活动能力的条件下，每个有限轮次都有可延续的结果。
theorem renewedActivity {body ready : X → Prop} {form assimilate : X → X → Prop}
    (self : Means form assimilate body ready body) {x : X} (alive : body x)
    (n : Nat) : ∃ y, Rounds (Through form assimilate) n x y ∧ (∃ z, form y z) := by
  obtain ⟨y, path, hy⟩ := reproduction self alive n
  exact ⟨y, path, self.available y hy⟩

/-- 以一代有一个代表的简化模型检验「每一代皆有」与「有一个持续于
每一代的个体」的量词次序。 -/
-- §§367–376　类的延续和个体之死｜存在每代都有成员而没有任何成员贯穿所有世代的模型。
theorem successionWithoutImmortality :
    ∃ lives : Nat → Nat → Prop, (∀ t, ∃ x, lives x t) ∧
      (∀ x, ∃ t, lives x t ∧ ¬ lives x (t+1)) ∧ ¬ ∃ x, ∀ t, lives x t := by
  refine ⟨fun x t => x = t, fun t => ⟨t, rfl⟩, ?_, ?_⟩
  · exact fun x => ⟨x, rfl, Nat.ne_of_lt (Nat.lt_succ_self x)⟩
  · rintro ⟨x, all⟩
    exact (Nat.ne_of_lt (Nat.lt_succ_self x)) (all (x+1))

-- 待证 §§376–381　自然向精神｜个体消逝而类延续没有说明主体性何以成为自为的理念。

/-! ### 第三部　精神哲学

#### 主观精神。经验如何归属于主体，主体如何为他人存在，知识和意愿
怎样成为同一主体的活动，分别处理。§436 的承认关系将在 §§490、547 复用。 -/

-- §§387–410　灵魂、感觉与习惯｜若一项身体能力已能在没有专注时行使，「主体拥有它」就不能用「正在注意它」定义。
theorem habitBeyondAttention {has attends : X → Prop}
    (habit : Difference has attends) : ¬ SameContent has attends := by
  obtain ⟨x, possessed, free⟩ := habit
  exact fun eq => free ((eq x).mp possessed)

-- §§411–413　现实的灵魂与身体的表现｜若身体作为记号能传达被表达的内容，恢复得出的内容不同时，记号也必不同。
theorem expressiveBody {body : A → B} {meaning : A → C} {read : B → C}
    (sign : ∀ a, read (body a) = meaning a) {x y : A}
    (distinct : meaning x ≠ meaning y) : body x ≠ body y :=
  manifestDifference sign distinct

-- §§418–423　感性意识、知觉与知性｜可感对象发生变化时，只要规律的相关条件相同，知性取出的规定仍保持。
theorem lawAmidChange {q : I → Prop} {data : X → I → Prop}
    {p : X → Prop} (law : ConditionLaw q data p)
    {x y : X} (changed : Difference (data x) (data y))
    (same : SameRelevant q data x y) : (p x ↔ p y) ∧ ∃ i, ¬ q i := by
  obtain ⟨i, hx, hy⟩ := changed
  exact ⟨lawOfAppearance law same, i, fun hi => hy ((same i hi).mp hx)⟩

/-- 承认者的活动须以其有生命为条件。把双方各自承认对方记为互认。
§436 的「知道自己被承认」还需要自知层次，以下不把事实与自知等同。 -/
def Mutual (recognizes : X → X → Prop) (x y : X) :=
  recognizes x y ∧ recognizes y x

-- §§424–433　欲望与承认斗争｜若承认须由有生命的主体实施，一方死亡就排除互认。另一方尚在并不能补上缺失的方向。
theorem deathBlocksRecognition {alive : X → Prop} {r : X → X → Prop}
    (livingSubject : ∀ a b, r a b → alive a) {x y : X} (lost : ¬ alive y) :
    ¬ Mutual r x y := fun h => lost (livingSubject y x h.2)

-- §§433–436　主奴与互认｜只有单向承认时，交换主客位置也不能构成互认。反向承认一旦具备，双方各有经对方返回的关系。
theorem asymmetricRecognition {r : X → X → Prop} {x y : X} (xy : r x y) :
    (¬ r y x → ¬ Mutual r y x) ∧
    (r y x → Through r r x x ∧ Through r r y y) :=
  ⟨fun absent both => absent both.1, reciprocal xy⟩

-- 待证 §§435–445　从劳作到精神｜不对称关系的分析没有说明在服役中抑制直接欲望何以形成普遍自我意识。

/-- 直观同时带有地点等情境，表象可以只保留内容。以一对数据的投影
检验丢失了哪种区分。 -/
def imageOf (occasion : A × B) := occasion.1

-- §§445–455　直观、回忆与形象｜一项内容出现在不同情境时，去情境后的形象不足以反推出原来直观的全部规定。
theorem noRecoveryOfOccasion (a : A) {b c : B} (ne : b ≠ c) :
    ¬ ∃ restore : A → A × B, ∀ x : A × B, restore (imageOf x) = x := by
  rintro ⟨restore, back⟩
  have eq : (a,b) = (a,c) := (back (a,b)).symm.trans (back (a,c))
  exact ne (congrArg Prod.snd eq)

-- §§458–465　记号、名字与记忆｜在一个用名规则内若能从名字无歧义地再认内容，则不同内容不能被压成同一名字。
theorem stableName {name : A → B} {recall : B → A}
    (reads : ∀ a, recall (name a) = a) {x y : A} (ne : x ≠ y) : name x ≠ name y :=
  expressiveBody (meaning := id) (read := recall) reads ne

-- §§468–480　意志、冲动与幸福｜当两项冲动的满足条件互斥，单一行动不能同时完整满足两者，选择须涉及限制。
theorem incompatibleDrives {first second : X → Prop} (conflict : Excludes first second) :
    ¬ ∃ x, first x ∧ second x := by
  rintro ⟨x, a, b⟩
  exact conflict x a b

-- §§481–484　自由意志的对象化｜若意志的目的已由行动在世界中实现，又能逐项认识结果，它就能认出自身所求的规定。
theorem willRecognizesPurpose {r s : X → X → Prop} {start tool : X → Prop}
    {known actual : X → I → Prop} {purpose : I → Prop}
    (means : Means r s start tool (Complete purpose actual))
    (faithful : Accurate known actual) {x : X} (beginning : start x) :
    ∃ y, Through r s x y ∧ Complete purpose known y := by
  obtain ⟨y, path, done⟩ := realized means beginning
  exact ⟨y, path, (thoughtAndAct faithful purpose y).mpr done⟩

/-! #### 客观精神

§486 先谈同一自由规定的客观与主观两面，随后再论权利和义务分属不同的人。
§§488–493 把所有权让与中的任意决定与契约成立后的拘束分开。 -/

-- §§486–487　权利与义务｜在主体间的对应层次，把甲对乙的权利写作乙对甲的义务。双向权利恰对应双向义务。
theorem reciprocalDuties {right duty : X → X → Prop}
    (corr : ∀ a b, right a b ↔ duty b a) (x y : X) :
    Mutual right x y ↔ Mutual duty x y :=
  ⟨fun h => ⟨(corr y x).mp h.2, (corr x y).mp h.1⟩,
   fun h => ⟨(corr x y).mpr h.2, (corr y x).mpr h.1⟩⟩

/-- 单件财物，卖方甲与受让方乙。stipulate 是双方已经表达一致意志的事件。
履行另由 delivered 表示。 -/
structure Agreement (X : Type) where
  recognizes : X → X → Prop
  cedes : X → X → Prop
  accepts : X → X → Prop
  stipulate : X → X → Prop
  delivered : X → X → Prop

def Binding (a : Agreement X) (x y : X) :=
  Mutual a.recognizes x y ∧ a.cedes x y ∧ a.accepts y x ∧ a.stipulate x y

-- §§488–493　所有、承认和契约｜契约成立需双方意愿。结合承认斗争中对主体的要求，任一方向缺失都可阻断契约。
theorem bindingRequiresBoth (a : Agreement X) {alive : X → Prop}
    (recognizersLive : ∀ x y, a.recognizes x y → alive x)
    {x y : X} (bound : Binding a x y) :
    alive y ∧ Mutual a.recognizes y x ∧ a.cedes x y ∧ a.accepts y x :=
  ⟨recognizersLive y x bound.1.2,
   ⟨bound.1.2, bound.1.1⟩, bound.2.1, bound.2.2.1⟩

-- §§493–495　约定和履行｜构造一项双方已经约定、契约有效但尚未交付的转让。
theorem bindingBeforeDelivery :
    ∃ a : Agreement Bool, Binding a false true ∧ ¬ a.delivered false true := by
  let a : Agreement Bool :=
    ⟨fun x y => x ≠ y, fun x y => x = false ∧ y = true,
     fun y x => x = false ∧ y = true, fun x y => x ≠ y, fun _ _ => False⟩
  exact ⟨a, ⟨⟨by decide, by decide⟩, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, by decide⟩, fun h => h⟩

-- §§494–498　价值与欺诈｜若明知的允诺要求两物等值而交付物价值不同，保留外在约定也不能满足允诺的内容。
theorem unequalPerformance (value : X → Nat) {promised actual reference : X}
    (expected : value promised = value reference)
    (short : value actual < value reference) : value promised ≠ value actual := by
  intro eq
  exact (Nat.ne_of_lt short) (eq.symm.trans expected)

/-- §504 把行为者承认为自己所为的那部分写作行为中所知且所愿的内容。
这里考察 Vorsatz 的范围，Absicht 还涉及行为的普遍性质与目的。 -/
def OwnAction (deed known willed : I → Prop) (i : I) := deed i ∧ known i ∧ willed i

-- §§503–506　事情、行动与意图｜实际引起而不曾知晓的后果，构成事情与主体按预谋承认为自己的行动之间的差额。
theorem deedBeyondPurpose {deed known : I → Prop} (willed : I → Prop)
    (unforeseen : Difference deed known) : Difference deed (OwnAction deed known willed) := by
  obtain ⟨i, caused, unknown⟩ := unforeseen
  exact ⟨i, caused, fun h => unknown h.2.1⟩

-- §§507–512　抽象善与多项义务｜仅把两项相斥的要求都列作应当，无法给出兼行两者的行动。反例保留每项各自可行。
theorem individuallyPossibleDuties :
    ∃ p q : Bool → Prop, (∃ x, p x) ∧ (∃ x, q x) ∧ ¬ ∃ x, p x ∧ q x := by
  refine ⟨fun x => x = true, fun x => x = false, ⟨true, rfl⟩,
    ⟨false, rfl⟩, incompatibleDrives ?_⟩
  intro x a b
  exact Bool.false_ne_true (b.symm.trans a)

-- 待证 §§513–517　伦理｜个别义务的冲突没有生成伦理共同体。主观自由与客观制度的统一需要不同于合取诸义务的解释。

-- §§518–523　家庭与教育｜以养育、教育为两个环节，若每个家庭都能完成两步，便有从家庭到独立人格的中介路径。
theorem educatedChild {families : A → Prop} {child : A → B → Prop}
    {education : B → C → Prop} {independent : C → Prop}
    (children : ∀ a, families a → ∃ b, child a b)
    (schooling : ∀ a b, child a b → ∃ c, education b c ∧ independent c)
    {a : A} (family : families a) : ∃ c, Through child education a c ∧ independent c := by
  obtain ⟨b, raised⟩ := children a family
  obtain ⟨c, educated, free⟩ := schooling a b raised
  exact ⟨c, ⟨b, raised, educated⟩, free⟩

def Supplies (need : I → Prop) (makes : X → I → Prop) (x : X) :=
  ∀ i, need i → makes x i

-- §§523–528　需要体系与分工｜若社会能提供全部必需品，而个人缺少其中一项，必有另一人提供他缺少的那一项。
theorem dependentLabor {need : I → Prop} {makes : X → I → Prop}
    (joint : ∀ i, need i → ∃ y, makes y i) {x : X} (lacks : Difference need (makes x)) :
    ¬ Supplies need makes x ∧ ∃ y, y ≠ x ∧ ∃ i, need i ∧ makes y i ∧ ¬ makes x i := by
  obtain ⟨i, hi, absent⟩ := lacks
  obtain ⟨y, provides⟩ := joint i hi
  exact ⟨fun all => absent (all i hi), y, fun eq => absent (eq ▸ provides),
    i, hi, provides, absent⟩

-- §§529–532　成文法与司法｜若有一项权利真实成立而在法庭上无法证明，以可证明性为裁判条件就会遗漏它。
theorem unprovableRight {right proved adjudged : X → Prop}
    (needsProof : Requires adjudged proved) (gap : Difference right proved) :
    Difference right adjudged := by
  obtain ⟨x, valid, missing⟩ := gap
  exact ⟨x, valid, fun h => missing (needsProof x h)⟩

-- §§533–537　公共照管和国家的任务｜同样享有法律保障，仍可在需要的满足上有差异。只看法律保障无法恢复福利的分布。
theorem formalRightDoesNotSettleWelfare :
    ∃ rights welfare : Bool → Prop, (∀ x, rights x) ∧
      ¬ SameContent rights welfare ∧ Difference rights welfare := by
  have diff : Difference (fun _ : Bool => True) (fun x => x = true) :=
    ⟨false, True.intro, Bool.false_ne_true⟩
  exact ⟨fun _ => True, fun x => x = true, fun _ => True.intro, fun h => Bool.false_ne_true ((h false).mp True.intro), diff⟩

-- §§539–541　宪制与人民精神｜若宪制与对原则的自觉互为前提，任一项成立而另一项缺席的解释都会失败。
theorem constitutionInterdependence {constitution insight : X → Prop}
    (needsInsight : Requires constitution insight)
    (needsEmbodiment : Requires insight constitution) :
    ¬ Difference constitution insight ∧ ¬ Difference insight constitution := by
  constructor
  · rintro ⟨x, h, no⟩
    exact no (needsInsight x h)
  · rintro ⟨x, h, no⟩
    exact no (needsEmbodiment x h)

-- §§545–547　对外国家法｜若条约中的双边权利以相互承认为前提，一方拒绝承认便排除这种双边权利。
theorem internationalRecognition {right recognize : X → X → Prop}
    (basis : ∀ a b, right a b → recognize a b)
    {x y : X} (notReciprocated : ¬ recognize y x) : ¬ Mutual right x y :=
  fun h => notReciprocated (basis y x h.2)

-- §§548–551　世界历史｜若每一民族精神只承担一个阶段，则两个不同阶段的承担者不能是同一个。单一阶段的假设取自 §549。
theorem historicalBearers {bears : X → S → Prop}
    (oneStage : ∀ x s t, bears x s → bears x t → s = t)
    {a b : X} {s t : S} (left : bears a s) (right : bears b t) (ne : s ≠ t) : a ≠ b :=
  fun eq => ne (oneStage b s t (eq ▸ left) right)

-- 待证 §§549–553　世界历史与绝对精神｜阶段分配没有证明世界历史实现了自由的终极目的，亦未推出有限民族精神向绝对精神的过渡。


/-! #### 绝对精神

§§554–555 中的信仰与礼拜、§§556–563 中的艺术形象、§§564–571 中的
表象和哲学的把握有不同的主体与形式。以下只比较同一内容在这些形式中
能否被辨认。§§567–570 的三组中介与书末三个推论分开。 -/

-- §§554–555　信仰、礼拜与和解｜若某确信需要通过礼拜得到确证，能找到实际的礼拜且它确能实现和解，就有从信仰通向和解的中介。
theorem mediatedFaith {faith : A → Prop} {worship : A → B → Prop}
    {reconcile : B → C → Prop} {fulfilled : C → Prop}
    (practice : ∀ a, faith a → ∃ b, worship a b)
    (result : ∀ a b, worship a b → ∃ c, reconcile b c ∧ fulfilled c)
    {a : A} (trust : faith a) :
    ∃ c, Through worship reconcile a c ∧ fulfilled c := by
  obtain ⟨b, rite⟩ := practice a trust
  obtain ⟨c, link, achieved⟩ := result a b rite
  exact ⟨c, ⟨b, rite, link⟩, achieved⟩

/-- 从作品作出判读。只处理所选内容能否在直观中辨认，不以唯一解码
定义美，更不把象征、古典、浪漫三种艺术排列成解码效率的等级。 -/
def Expressible (shape : A → B) (meaning : A → C) :=
  ∃ see : B → C, ∀ a, see (shape a) = meaning a

-- §§556–563　艺术、形象和意义｜若相同外形呈现的两个对象在内在意义上有差异，单凭外形就无法恢复这项区别。这里复用 §411 的身体记号关系。
theorem moreThanShape {shape : A → B} {meaning : A → C} {x y : A}
    (identical : shape x = shape y) (diverge : meaning x ≠ meaning y) :
    ¬ Expressible shape meaning := by
  rintro ⟨see, reads⟩
  exact expressiveBody reads diverge identical

/-- §566 列举永恒内容、分化的显现、回返与和解。§§569–570 先在客观
方面谈这种统一，再谈有限主体将之认作自己的统一。分别写作二重中介。 -/
def Reconciliation (manifest : A → B → Prop) (reunite : B → C → Prop)
    (appropriate : C → X → Prop) (a : A) (x : X) :=
  Through (Through manifest reunite) appropriate a x

-- §§564–571　启示宗教｜从客观和解及主体对它的领受能重组为一条完整中介路径，任一完整路径也能析出两层中介。两种括分保存同一见证。
theorem mediationOfSpirit (manifest : A → B → Prop) (reunite : B → C → Prop)
    (appropriate : C → X → Prop) (a : A) (x : X) :
    Reconciliation manifest reunite appropriate a x ↔
    Through manifest (Through reunite appropriate) a x := by
  constructor
  · rintro ⟨c, ⟨b, ab, bc⟩, cx⟩
    exact ⟨b, ab, c, bc, cx⟩
  · rintro ⟨b, ab, c, bc, cx⟩
    exact ⟨c, ⟨b, ab, bc⟩, cx⟩

-- §§569–571　客观与主观的和解｜若有限主体未领受任何客观和解，单有客观环节仍没有完成对这个主体的中介。
theorem appropriationRequired {manifest : A → B → Prop} {reunite : B → C → Prop}
    {appropriate : C → X → Prop} {a : A} {x : X} (absent : ∀ c, ¬ appropriate c x) :
    ¬ Reconciliation manifest reunite appropriate a x := by
  intro h
  obtain ⟨_, _, c, _, taken⟩ := (mediationOfSpirit _ _ _ _ _).mp h
  exact absent c taken

-- 待证 §§564–571　启示的内容｜两层中介只及关系结构。永恒圣子的生成、进入时间、死亡和精神的现实临在为何具有内在必然性，仍待解释。

/-- §572 将形式有别的艺术和宗教作为同一思维认识的对象。下面在同一论域
上以作品形象和宗教表象的联合来辨别内容，检验只用其中一个投影所丢失的东西。 -/
-- §§572–573　艺术、宗教与哲学｜若两种形式结合后能把握所考察的内容，而艺术形象相同、内容有异，另一形式就必须保留区别。
theorem jointComprehension {art : X → A} {religion : X → B} {idea : X → C}
    (together : Expressible (fun x => (art x, religion x)) idea)
    {x y : X} (sameArt : art x = art y) (different : idea x ≠ idea y) :
    religion x ≠ religion y := by
  intro sameReligion
  apply moreThanShape (shape := fun z => (art z, religion z)) _ different together
  exact Prod.ext sameArt sameReligion

/- §574 所说的逻辑作为结果已经由具体内容证实。§575 以自然居中，§576 转到
精神自身的立场，§577 以自知的理性为中项，视前两种表现为自身的显现。
下列试验将自知的理性与 A 相接，轮换同一组三个函数，并要求逐项复原。
由此得到的双射要求依赖这些选择。RevisitHegel.lean 另试同一规定有多种呈现。 -/
structure ThreeInferences (f : A → B) (g : B → C) (h : C → A) : Prop where
  throughNature : Returns f g h
  throughSpirit : Returns g h f
  throughReason : Returns h f g

-- §§574–577。问在上述函数解释中怎样从第一条回路得到另两条，须检验前两步的像分别覆盖哪些规定。
theorem circleCriterion (f : A → B) (g : B → C) (h : C → A) :
    ThreeInferences f g h ↔ Returns f g h ∧ Onto f ∧ Onto g := by
  constructor
  · intro tri
    exact ⟨tri.throughNature, fun b => ⟨h (g b), tri.throughSpirit b⟩,
      fun c => ⟨f (h c), tri.throughReason c⟩⟩
  · rintro ⟨first, allNature, allSpirit⟩
    have second := rotateMiddle first allNature
    exact ⟨first, second, rotateMiddle second allSpirit⟩

-- §§15、189、574–577。§15 说各部分各成圆圈。这里在自然域保留第一步达不到的一个值，检查仅从逻辑出发的回路。
theorem oneReturnIsInsufficient :
    ∃ (f : Unit → Bool) (g : Bool → Unit) (h : Unit → Unit),
      Returns f g h ∧ ¬ ThreeInferences f g h := by
  refine ⟨fun _ => false, fun _ => (), id, fun _ => rfl, ?_⟩
  intro tri
  exact unmediatedTerm (b := true) (fun _ => Bool.false_ne_true) tri.throughSpirit

-- §§15、574–577。逐点复原会排除不同起点合并的情形。若只复原选定的规定，可对照下文 natureVariation。
theorem allLegsFaithful {f : A → B} {g : B → C} {h : C → A}
    (tri : ThreeInferences f g h) :
    (Onto f ∧ ∀ x y, f x = f y → x = y) ∧
    (Onto g ∧ ∀ x y, g x = g y → x = y) ∧
    (Onto h ∧ ∀ x y, h x = h y → x = y) := by
  obtain ⟨first, coverF, coverG⟩ := (circleCriterion f g h).mp tri
  exact ⟨⟨coverF, fun _ _ => firstLegFaithful first⟩,
    ⟨coverG, fun _ _ => firstLegFaithful tri.throughSpirit⟩,
    ⟨fun a => ⟨g (f a), first a⟩, fun _ _ => firstLegFaithful tri.throughReason⟩⟩

-- 待证 §§574–577　自知的理性｜把返回理解为逐项复原会要求每一步双射。原文中的自然外在性和偶然性如何容许这种要求，须先决定以哪些内容而非哪些单个对象作比较。

end PhilosophyLean.HegelEncyclopedia


namespace PhilosophyLean.HegelEncyclopedia.Introduction

variable {X A B C I J K : Type}

/- GW 20，页 8–12。第二版序把「神中没有善恶之分」解释为恶不在其中。
把同处一域的对举同两谓词同延区分开。以两处为见证检验能否由前者的
缺席取消人的区别。这里重建黑格尔所作的归属，不判定斯宾诺莎本义。 -/
def Opposition (domain good evil : X → Prop) :=
  (∃ x, domain x ∧ good x) ∧ (∃ y, domain y ∧ evil y)

theorem exclusionAndDistinction {divine human good evil : X → Prop}
    (positive : ∃ x, divine x ∧ good x)
    (excludes : ∀ x, divine x → ¬ evil x)
    (inMan : Opposition human good evil) :
    ¬ Opposition divine good evil ∧
    ¬ (∀ x, divine x → (good x ↔ evil x)) ∧
    ∃ y, human y ∧ evil y ∧ ¬ divine y := by
  obtain ⟨x, hx, gx⟩ := positive
  obtain ⟨y, hy, ey⟩ := inMan.2
  exact ⟨fun h => h.2.elim fun z hz => excludes z hz.1 hz.2,
    fun eq => excludes x hx ((eq x hx).mp gx), y, hy, ey, fun d => excludes y d ey⟩

/- GW 20，页 50–51，§10。把「先检验才可认识」的强读法落实到每次认识，
包括作出检验的那次。补设先后可用自然数编号，可有同一时刻的多项活动。
若只要求认识特定对象之前作检验，下述全称前提即不适用。 -/
theorem noPriorExamination {knows examines : Nat → Prop}
    (cognitive : ∀ t, examines t → knows t)
    (prior : ∀ t, knows t → ∃ s, s < t ∧ examines s) :
    ∀ t, ¬ knows t := by
  intro t
  induction t using Nat.strongInductionOn with
  | ind n ih =>
    intro h
    obtain ⟨s, lt, test⟩ := prior n h
    exact ih s lt (cognitive s test)

/- GW 20，页 56–60，§§14–18。「在他在中」与「已从他在返回」是两种
说明一个环节处于何种关系的规定。这里检验按关系区别环节的读法。
把纯粹开端、不脱离其外在性的他在、已经返回分别落实为有见证的三种情形。
同一理念由共同的内容项表示，见证是呈现位置，并非三个实体。 -/
def Profile (outside returned : X → Prop) (x y : X) :=
  (outside x ↔ outside y) ∧ (returned x ↔ returned y)

theorem threePositions {outside returned : X → Prop} {l n s : X}
    (atStart : ¬ outside l ∧ ¬ returned l) (alien : outside n)
    (home : returned s) (apart : ∀ x, outside x → ¬ returned x) :
    (l ≠ n ∧ n ≠ s ∧ l ≠ s) ∧
    ∀ x, Profile outside returned x l ∨
      Profile outside returned x n ∨ Profile outside returned x s := by
  have ns := apart n alien
  have so : ¬ outside s := fun h => apart s h home
  refine ⟨⟨fun e => atStart.1 (e.symm ▸ alien), fun e => ns (e.symm ▸ home),
    fun e => atStart.2 (e.symm ▸ home)⟩, ?_⟩
  intro x
  by_cases a : outside x
  · exact Or.inr (Or.inl ⟨iff_of_true a alien, iff_of_false (apart x a) ns⟩)
  by_cases b : returned x
  · exact Or.inr (Or.inr ⟨iff_of_false a so, iff_of_true b home⟩)
  exact Or.inl ⟨iff_of_false a atStart.1, iff_of_false b atStart.2⟩

/- 页 57、60。§16 尚未规定多少环节构成一门科学。由上面的穷尽性走到
恰好三个位置，须再问同一关系说明是否已足以辨认位置。正反两个方向分开。 -/
theorem exhaustsExactlyWhen {outside returned : X → Prop} {l n s : X}
    (atStart : ¬ outside l ∧ ¬ returned l) (alien : outside n)
    (home : returned s) (apart : ∀ x, outside x → ¬ returned x) :
    (∀ x, x = l ∨ x = n ∨ x = s) ↔
      (∀ x y, Profile outside returned x y → x = y) := by
  have ns := apart n alien
  have so : ¬ outside s := fun h => apart s h home
  constructor
  · intro all x y same
    rcases all x with rfl | rfl | rfl <;> rcases all y with rfl | rfl | rfl
    · rfl
    · exact (atStart.1 (same.1.mpr alien)).elim
    · exact (atStart.2 (same.2.mpr home)).elim
    · exact (atStart.1 (same.1.mp alien)).elim
    · rfl
    · exact (ns (same.2.mpr home)).elim
    · exact (atStart.2 (same.2.mp home)).elim
    · exact (so (same.1.mpr alien)).elim
    · rfl
  · intro separate x
    rcases (threePositions atStart alien home apart).2 x with h | h | h
    · exact Or.inl (separate _ _ h)
    · exact Or.inr (Or.inl (separate _ _ h))
    · exact Or.inr (Or.inr (separate _ _ h))

/- GW 20，页 57–60、569–571，§§16–18、574–577。§574 所说的返回涉及
经具体内容证实的普遍性。a、b、c 从每一部的呈现中取出拟比较的规定；
F、G、H 是在这些规定之间解释的过渡。三个相容条件均需就材料验证。
以下检验同一条具体路径能否只在选定规定上返回。 -/
def Preserves (f : A → B) (g : B → C) (h : C → A) (a : A → I) :=
  ∀ x, a (h (g (f x))) = a x

theorem selectedCriterion {f : A → B} {g : B → C} {h : C → A}
    {a : A → I} {b : B → J} {c : C → K} {F : I → J} {G : J → K} {H : K → I}
    (available : Onto a)
    (left : ∀ x, b (f x) = F (a x)) (middle : ∀ y, c (g y) = G (b y))
    (right : ∀ z, a (h z) = H (c z)) :
    ThreeInferences F G H ↔ Preserves f g h a ∧ Onto F ∧ Onto G := by
  have link : ∀ x, a (h (g (f x))) = H (G (F (a x))) := by
    intro x
    rw [right, middle, left]
  rw [circleCriterion]
  constructor
  · rintro ⟨r, u, v⟩
    exact ⟨fun x => (link x).trans (r _), u, v⟩
  · rintro ⟨r, u, v⟩
    refine ⟨?_, u, v⟩
    intro i
    obtain ⟨x, rfl⟩ := available i
    exact (link x).symm.trans (r x)

/- 页 58、569。若精神的把握已把两项自然呈现并作同一项，任何声称在
自然一端得以复原的规定必须对这两项取同一值。反过来，若每个精神项
都由自然项给出，上述不变性正好容许经精神项读出该规定。
反向构造读法需要选取原像，不保证读法正好就是原定的后两步。 -/
theorem recoverableCriterion {g : B → C} (covers : Onto g) (b : B → J) :
    Expressible g b ↔ ∀ y z, g y = g z → b y = b z := by
  constructor
  · rintro ⟨read, ok⟩ y z e
    exact (ok y).symm.trans ((congrArg read e).trans (ok z))
  · intro stable
    exact ⟨fun t => b (Classical.choose (covers t)),
      fun y => stable _ _ (Classical.choose_spec (covers (g y)))⟩

/- 页 58、60、569–570。以第一分量表示可辨别的普遍规定，第二分量表示
自然个别化的偶然差异。三个规定域均有两个值，排除删光内容的空例。
在此模型中还能精确刻画自然一端全部能返回的规定。 -/
theorem natureVariation :
    let f : Bool → Bool × Bool := fun x => (x, false)
    let g : Bool × Bool → Bool := Prod.fst
    ThreeInferences (id : Bool → Bool) id id ∧
      ¬ ThreeInferences f g id ∧
      ∀ q : Bool × Bool → J, Preserves g id f q ↔
        ∀ x, q (x, false) = q (x, true) := by
  intro f g
  refine ⟨(selectedCriterion (a := id) (b := g) (c := id) (f := f) (g := g)
    (h := id) (F := id) (G := id) (H := id) (fun i => ⟨i, rfl⟩)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).mpr
      ⟨fun _ => rfl, fun i => ⟨i, rfl⟩, fun i => ⟨i, rfl⟩⟩, ?_, ?_⟩
  · intro tri
    have collapsed := (allLegsFaithful tri).2.1.2 (true, false) (true, true) rfl
    exact Bool.false_ne_true (congrArg Prod.snd collapsed)
  · intro q
    constructor
    · exact fun r x => r (x, true)
    · rintro stable ⟨x, d⟩
      cases d
      · rfl
      · exact stable x

end PhilosophyLean.HegelEncyclopedia.Introduction


namespace PhilosophyLean.HegelLogic.Opening

open PhilosophyLean.HegelLogic

variable {F : Type}

/- GW 11, 43、50–51（尤其第 51 页第 12–23 行）
反思回指第一开端，所说的否定性应能在第一开端自身找到。沿用前文
Difference，暂把「与有规定者相对」读成每个对照项都有一项规定为开端所无。
tests 指可作对照的内容。允许任意一组规定构成一个内容，是这里的补设。
不先把纯无列入对照项，也不把反思所得当作一项原有规定。 -/
def OpposedTo (tests : (F → Prop) → Prop) (p : F → Prop) :=
  ∀ q, tests q → Difference q p

/-- GW 11, 43、51　对照能够刻画无规定性的确切条件。
每一对照项须有内容，且每一规定都要能单独拿来对照。必要性用只含 i
的内容检验。若这也通过所有对照，便会把它错判为空。此逆推用经典逻辑。 -/
theorem exactContrast (tests : (F → Prop) → Prop) :
    (∀ p, OpposedTo tests p ↔ reflectContent p none) ↔
    (∀ q, tests q → ∃ i, q i) ∧
    (∀ i : F, ∃ q, tests q ∧ SameContent q (fun j => j = i)) := by
  constructor
  · intro exactness
    constructor
    · intro q hq
      obtain ⟨i, hi, _⟩ := (exactness (fun _ => False)).mpr (fun _ h => h) q hq
      exact ⟨i, hi⟩
    · intro i
      let single := fun j : F => j = i
      have hi : single i := rfl
      have fail : ¬ OpposedTo tests single :=
        fun pass => (exactness single).mp pass i hi
      apply Classical.byContradiction
      intro missing
      apply fail
      intro q hq
      apply Classical.byContradiction
      intro noDiff
      have sub : ∀ j, q j → j = i := fun j hj =>
        Classical.byContradiction (fun neq => noDiff ⟨j, hj, neq⟩)
      obtain ⟨k, hk, _⟩ := (exactness (fun _ => False)).mpr (fun _ h => h) q hq
      have qi : q i := (sub k hk) ▸ hk
      exact missing ⟨q, hq, fun j => ⟨sub j, fun eq => eq.symm ▸ qi⟩⟩
  · rintro ⟨marked, isolates⟩ p
    constructor
    · intro pass i hi
      obtain ⟨q, hq, one⟩ := isolates i
      obtain ⟨j, hj, absent⟩ := pass q hq
      exact absent (((one j).mp hj).symm ▸ hi)
    · intro empty q hq
      obtain ⟨i, hi⟩ := marked q hq
      exact ⟨i, hi, empty i⟩

/-- GW 11, 43、51　若每一非空内容都可作对照，仅凭绝对开端的条件
即可得到这种反思规定。反过来，任何合格者都与第一开端逐项同值。 -/
theorem contrastFromBeginning {being : F → Prop} (a : Analysis being)
    (first : Unmediated a) (p : F → Prop) :
    OpposedTo (fun q => ∃ i, q i) p ↔ SameContent p being := by
  have criterion := (exactContrast (F := F) (fun q => ∃ i, q i)).mpr
    ⟨fun _ h => h, fun i => ⟨fun j => j = i, ⟨i, rfl⟩, fun _ => Iff.rfl⟩⟩
  have empty := unmediatedBeginning a first
  exact ⟨fun h => (noCriterion ((criterion p).mp h) empty).1,
    fun same => (criterion p).mpr (fun i hi => empty i ((same i).mp hi))⟩

/-- GW 11, 44、50–51　让第二次表述逐项忠实地报告第一项所缺的规定。
右侧对照项只含 i。read 是表述所选的位置，未规定它是否更换名称。 -/
def ReportsAbsence (v : Pole → F → Prop) (read : Pole → Pole) :=
  ∀ x i, ¬ v (read x) i ↔ Difference (fun j => j = i) (v x)

/-- GW 11, 51　逐项表述所缺的规定，即已确定每一项原有规定的真值。
这里的经典逆推适用于任意内容，尚未代入两端的空性。 -/
theorem reportDeterminesContent {v : Pole → F → Prop} {read : Pole → Pole}
    (reports : ReportsAbsence v read) (x : Pole) :
    SameContent (v (read x)) (v x) := by
  intro i
  constructor
  · intro marked
    apply Classical.byContradiction
    intro absent
    exact (reports x i).mpr ⟨i, rfl, absent⟩ marked
  · intro marked
    apply Classical.byContradiction
    intro absent
    obtain ⟨j, eq, missing⟩ := (reports x i).mp absent
    exact missing (eq.symm ▸ marked)

/-- GW 11, 44、51　第二次表述即使完全受第一项内容约束，仍有两种
相反的读法。保留原位与交换两位都逐项正确，交换时两次表述又回到原位。
两种读法都是模型的见证，交换在此没有被规定为变。 -/
theorem twoFaithfulReadings {v : Pole → F → Prop} (a : Analysis (v .being))
    (first : Unmediated a) (nothing : EmptyContent (v .nothing)) :
    ReportsAbsence v id ∧
    ∃ read, ReportsAbsence v read ∧ (∀ x, read x ≠ x) ∧ (∀ x, read (read x) = x) := by
  have empty : ∀ x, EmptyContent (v x) := by
    intro x
    cases x with
    | being => exact unmediatedBeginning a first
    | nothing => exact nothing
  have reports : ∀ read, ReportsAbsence v read := fun read x i =>
    ⟨fun _ => ⟨i, rfl, empty x i⟩, fun _ => empty (read x) i⟩
  let flip : Pole → Pole := fun x => match x with
    | .being => .nothing
    | .nothing => .being
  refine ⟨reports id, flip, reports flip, ?_, ?_⟩
  · intro x
    cases x <;> intro eq <;> cases eq
  · intro x
    cases x <;> rfl

/- 待证 GW 11, 44、51、53　反思能逐项说出第一开端的空，但在第 51 页
「本质的反思」中隐而未显的中介，何以在直接的展示中表现为一端消逝于另一端？
第 53 页还把纯无与相对于肯定者的否定者区分开。不能以名称交换代替这一步。 -/

end PhilosophyLean.HegelLogic.Opening


namespace PhilosophyLean.HegelEncyclopedia.Preliminary
open PhilosophyLean.HegelEncyclopedia.Introduction

variable {X S C V I : Type}

/-- GW 20, 64、71。逐个核谓词可同属一个主体，尚未核它们之间的必然联系。
取两个可容许情形，固定当下的共属，仅改变另一个情形中的后件。 -/
theorem conjunctionGap :
    ∃ p q r : Bool → Prop, p true ∧ q true ∧ r true ∧
      (∀ w, p w → q w) ∧ ¬ (∀ w, p w → r w) :=
  ⟨fun _ => True, fun _ => True, fun x => x = true,
    trivial,trivial,rfl,fun _ h => h,fun h => Bool.noConfusion (h false trivial)⟩

/-- GW 20, 65。“我”的公共形式和在某次发言中的指称。两个人用同一词形，
若另给说话位置，则有统一的取值规则。这个补设不将语境直接算入词形。 -/
theorem speaker (a b : S) (ne : a ≠ b) :
    ¬ Expressible (fun _ : S => ()) id ∧
    Expressible (fun x : S => ((),x)) id :=
  ⟨moreThanShape (x := a) (y := b) rfl ne, Prod.snd, fun _ => rfl⟩

/- §§21–25 页 65–68。把经验场合分解为对象与主体的特殊状态。经反思得到的
判断 tally 与独立给定的对象规定 fact 分列。区分两个检验：更换主体状态是否
保持判断，保持下来的判断有没有说中规定。pick 选取每个对象的一个校验场合。
这是判读“舍弃特殊性”的模型，§21 称反思可及真相为旧信念。 -/
def impartial (tally : X × S → V) :=
  ∀ x s t, tally (x,s) = tally (x,t)

theorem objectReading (s : S) (tally : X × S → V) :
    Expressible Prod.fst tally ↔ impartial tally := by
  rw [recoverableCriterion (g := Prod.fst) (fun x => ⟨(x,s),rfl⟩)]
  constructor
  · exact fun h x u v => h (x,u) (x,v) rfl
  · rintro h ⟨x,u⟩ ⟨y,v⟩ e
    change x = y at e
    subst y
    exact h x u v

/-- 对给定的对象规定，逐一改换主体特殊性与逐一核对对象，两个条件合起来
才足以从每一对象的一次校验推广到全部场合。 -/
theorem calibration (pick : X → S) (tally : X × S → V) (fact : X → V) :
    (∀ x s, tally (x,s) = fact x) ↔
    impartial tally ∧ ∀ x, tally (x,pick x) = fact x :=
  ⟨fun h => ⟨fun x u v => (h x u).trans (h x v).symm,fun x => h x _⟩,
   fun h x s => (h.1 x s (pick x)).trans (h.2 x)⟩

/-- 判断随对象而变且不依主体差异，甚至均能区分所有对象；
把真值标签颠倒仍会处处出错。 -/
theorem inversion :
    ∃ tally : Bool × Bool → Bool, impartial tally ∧
      (∀ p q, tally p = tally q → p.1 = q.1) ∧
      ∀ p, tally p ≠ p.1 := by
  refine ⟨fun p => !p.1, fun _ _ _ => rfl, ?_, ?_⟩
  · intro p q h
    simpa using congrArg Bool.not h
  · rintro ⟨x,y⟩
    cases x <;> cases y <;> decide

/-- §29 的众名。给每个名称一个可判定谓词。对任意（包括无限）名称族，
精确检验所要表达的内容能否由全体谓词共同给出。只需在有实例的描述上读出。 -/
def signatureOf (tests : I → X → Bool) (x : X) := fun i => tests i x

def actual (tests : I → X → Bool) (x : X) :
    {u : I → Bool // ∃ y, signatureOf tests y = u} :=
  ⟨signatureOf tests x, x, rfl⟩

theorem namesTest (tests : I → X → Bool) (meaning : X → C) :
    Expressible (actual tests) meaning ↔
    ∀ x y, meaning x ≠ meaning y → ∃ i, tests i x ≠ tests i y := by
  have onto : Onto (actual tests) := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  rw [recoverableCriterion onto]
  constructor
  · intro h x y diff
    apply Classical.byContradiction
    intro no
    apply diff
    apply h
    apply Subtype.eq
    exact funext (fun i => Classical.byContradiction (fun ne => no ⟨i,ne⟩))
  · intro h x y same
    apply Classical.byContradiction
    intro diff
    obtain ⟨i,ne⟩ := h x y diff
    exact ne (congrFun (congrArg Subtype.val same) i)

/-- 无限多个不同的名称，每项在某处适用，却都看不见同一差别。 -/
theorem manyNames :
    ∃ t : Nat → Nat × Bool → Bool,
      (∀ i j, t i = t j → i = j) ∧ (∀ i, ∃ x, t i x = true) ∧
      ¬ Expressible (actual t) Prod.snd := by
  let t := fun (i : Nat) (x : Nat × Bool) => decide (i = x.1)
  refine ⟨t, ?_, fun i => ⟨(i,true), by simp [t]⟩, ?_⟩
  · intro i j eq
    have h := congrFun eq (j,true)
    simpa [t] using h
  · intro h
    obtain ⟨i,ne⟩ := (namesTest t Prod.snd).mp h (0,true) (0,false) (by decide)
    exact ne rfl

/-- §§29、33、36。只保留没有任何反例的谓词，把否定一概排去。
这一补读以普遍肯定模拟无规定的纯实在性，不把属性自身解释成数量。 -/
theorem purePositive (tests : I → X → Bool) {meaning : X → C}
    {x y : X} (diff : meaning x ≠ meaning y) :
    ¬ Expressible (actual (fun i : {j // ∀ z, tests j z = true} => tests i.val)) meaning := by
  intro h
  obtain ⟨i,ne⟩ := (namesTest _ _).mp h x y diff
  exact ne ((i.property x).trans (i.property y).symm)

/-- §39。给每个自然数一次不同观察。即使序列没有末项，它仍可能在域中
漏掉一点。调用原有经验限度定理。 -/
theorem unlimitedObservations :
    (∀ i j : Nat, some i = some j → i = j) ∧
    ¬ ∀ p : Option Nat → Prop, (∀ x, True → (∃ i, x = some i) → p x) →
      PhilosophyLean.HegelLogic.Requires (fun _ => True) p :=
  ⟨fun _ _ h => Option.some.inj h, empiricalLimit (seen := fun x : Option Nat => ∃ i, x = some i) (domain := fun _ => True) (x := none) trivial
    (by rintro ⟨i,e⟩; cases e)⟩

end PhilosophyLean.HegelEncyclopedia.Preliminary

namespace PhilosophyLean.HegelEncyclopedia.Critical
open PhilosophyLean.HegelEncyclopedia.Introduction
open PhilosophyLean.HegelEncyclopedia.Preliminary
open PhilosophyLean.HegelLogic

variable {X S V Y I A B C : Type}

/- GW 20，78–80，§§40–43。黑格尔在经验内把普遍必然的关系称作
客观，再把经验整体放到相对于物自身的主体一侧。按前文，仅以主体变化
下不变检验第一层的一个必要条件。把先由材料取值再统一为规定，写作
一个确定的读法。若材料有同值处，这里精确列出该读法能够满足的条件。 -/
theorem synthesized (data : X × S → Y) (fact : X → V) (pick : X → S)
    (full : Onto data) :
    (∃ rule : Y → V, impartial (fun p => rule (data p)) ∧
        ∀ x, rule (data (x,pick x)) = fact x) ↔
      ∀ p q, data p = data q → fact p.1 = fact q.1 := by
  rw [← recoverableCriterion full (fun p => fact p.1)]
  constructor
  · rintro ⟨rule,stable,ok⟩
    have all := (calibration pick (fun p => rule (data p)) fact).mpr ⟨stable,ok⟩
    exact ⟨rule,fun p => all p.1 p.2⟩
  · rintro ⟨rule,ok⟩
    exact ⟨rule,(calibration pick (fun p => rule (data p)) fact).mp
      (fun x s => ok (x,s))⟩

/-- §40，页78。以材料不能独立给出某项普遍关系为前提。若另加的
统一方式仍可由材料完全读出，则合用也不能多给出那项关系。
因此若合用成功，必有同材料而统一方式不同的场合（经典逆推）。
把它归于思维自发性还要排除别的来源。 -/
theorem sourceDifference (data : X → Y) (organize : X → S) (law : X → V)
    (full : Onto data) (insufficient : ¬ Expressible data law)
    (together : Expressible (fun x => (data x,organize x)) law) :
    ∃ x y, data x = data y ∧ law x ≠ law y ∧ organize x ≠ organize y := by
  obtain ⟨rule,ok⟩ := together
  apply Classical.byContradiction
  intro none
  apply insufficient
  apply (recoverableCriterion full law).mpr
  intro x y e
  apply Classical.byContradiction
  intro ne
  apply none
  refine ⟨x,y,e,ne,?_⟩
  intro same
  have ee : (data x,organize x) = (data y,organize y) := by rw [e,same]
  exact ne ((ok x).symm.trans ((congrArg rule ee).trans (ok y)))

/-- §§42–43，页79–80。两个表象均归同一主体，在交换表象时结果相同，
同值输入也都复现原值。两个组合仍可对异值输入给出不同结果。 -/
theorem oneSubject :
    ∃ (owner : Bool → Unit) (f g : Bool → Bool → Bool),
      (∀ x y, owner x = owner y) ∧
      (∀ x y, f x y = f y x ∧ g x y = g y x) ∧
      (∀ x, f x x = x ∧ g x x = x) ∧ f true false ≠ g true false := by
  refine ⟨fun _ => (), Bool.and, Bool.or, fun _ _ => rfl, ?_, ?_, by decide⟩
  · intro x y; cases x <;> cases y <;> decide
  · intro x; cases x <;> decide

/-- §§44–46，页81–82。抽空后可以共同述说这种抽象的空性，
却不能凭这一结果辨认两个原先有别的内容。 -/
theorem emptyBeyond (content : X → I → Prop) (strip : ∀ x, EmptyContent (content x))
    {x y : X} (distinction : X → Prop) (yes : distinction x) (no : ¬ distinction y) :
    ByContent content (fun z => EmptyContent (content z)) ∧
    ¬ ByContent content distinction :=
  ⟨fun a b _ => iff_of_true (strip a) (strip b),
    ruleNeedsMore (abstraction strip x y) yes no⟩

/-- §47，页82–84。一次意识中的称谓不变。跨两时的同一有两种
实现，经验呈现逐次完全一样。给出某种从知觉到判断的有效转换，
也没有给出所有这样的转换。 -/
theorem subjectPersistence :
    ∃ (trace : Bool → Bool → Unit) (bearer : Bool → Bool → Bool),
      (∀ w t, trace w t = ()) ∧
      Expressible trace (fun w => trace w true) ∧
      ¬ Expressible trace (fun w => bearer w false = bearer w true) := by
  let b := fun w t : Bool => w && t
  refine ⟨fun _ _ => (),b,fun _ _ => rfl,⟨fun f => f true,fun _ => rfl⟩,?_⟩
  refine moreThanShape (x := false) (y := true) rfl ?_
  intro e
  have h : b false false = b false true := rfl
  exact Bool.false_ne_true (Eq.mp e h)

/-- §48，页84–85。对同一对象有两项相反的断言根据。把根据的一切
结论同时搬成真判断才有矛盾。若删除一切有冲突的对象便可确保一致，
保留了哪些内容仍须另查。只检验断言许可，不在对象中引入爆炸律。 -/
theorem opposedReasons (affirm deny : X → Prop) :
    (∃ truth : X → Prop, Requires affirm truth ∧ Excludes deny truth) ↔
      ¬ ∃ x, affirm x ∧ deny x := by
  constructor
  · rintro ⟨truth,a,d⟩ ⟨x,h,k⟩
    exact d x k (a x h)
  · intro no
    exact ⟨affirm, fun _ h => h, fun x k h => no ⟨x,h,k⟩⟩

/-- §§49–50，页86–90。抛去偶然形式后仍能判读所要内容的确切条件。
若原来的区分被抹去，便不可能把原来的经验形式也逐项读回。
这是对提升之否定环节的检验，不从抽象推演神。 -/
theorem ascent (form : X → Y) (content : X → V) (full : Onto form)
    {x y : X} (same : form x = form y) (diff : x ≠ y) :
    ¬ Expressible form id ∧
      (Expressible form content ↔ ∀ a b, form a = form b → content a = content b) :=
  ⟨moreThanShape (meaning := id) same diff,recoverableCriterion full content⟩

/-- §51，页90–92。概念同样包含直接自我关系，在两个解释中都以此为
抽象的有；有无一个满足指定内容的对象仍可不同。此处检验抽象规定的推力。 -/
theorem formalBeing :
    ∃ (spec : Bool → Bool → Prop) (immediate : Bool → Prop),
      (∀ w, immediate w) ∧ (∀ w x, spec w x → immediate w) ∧
      ¬ Expressible immediate (fun w => ∃ x, spec w x) := by
  refine ⟨fun w x => w = true ∧ x = true,fun _ => True,
    fun _ => trivial,fun _ _ _ => trivial,?_⟩
  refine moreThanShape (x := true) (y := false) rfl ?_
  intro h
  obtain ⟨_,bad,_⟩ := Eq.mp h (show ∃ x : Bool, true = true ∧ x = true from ⟨true,rfl,rfl⟩)
  exact Bool.false_ne_true bad

/-- GW 20，§§24、166、180–181、193，页182、191、200。
中项说明个体符合一般规定，也需说明它不会把符合与不符合者混在一起。
此处特意让中项可有多个，只要求每个符合者有适当的中项。 -/
theorem mediatingQuality (has : X → Y → Prop) (fits : X → Prop)
    :
    (∃ good : Y → Prop, ∀ x, fits x ↔ ∃ y, has x y ∧ good y) ↔
      ∀ x, fits x → ∃ y, has x y ∧ ∀ z, has z y → fits z := by
  constructor
  · rintro ⟨good,rule⟩ x h
    obtain ⟨y,k,g⟩ := (rule x).mp h
    exact ⟨y,k,fun z hz => (rule z).mpr ⟨y,hz,g⟩⟩
  · intro cover
    refine ⟨fun y => ∀ z, has z y → fits z, fun x => ⟨cover x,?_⟩⟩
    rintro ⟨y,h,k⟩
    exact k x h

/-- GW 20，§§236、244、247–250、376、381、575–577。
若精神对所选自然区别加以合并，即使逻辑一端返回，沿原路能保留的自然
规定也受限制。给定逻辑返回和自然到精神的满射，精神一端的复原仍须
另行检查。下式以精神复原为前提，将原路的保留条件精确化。 -/
theorem throughSpiritTest (f : A → B) (g : B → C) (h : C → A)
    (back : Returns h f g) (q : B → V) :
    Introduction.Preserves g h f q ↔ Expressible g q := by
  constructor
  · exact fun keep => ⟨fun z => q (f (h z)),keep⟩
  · rintro ⟨read,ok⟩ y
    exact (ok _).symm.trans ((congrArg read (back (g y))).trans (ok y))

end PhilosophyLean.HegelEncyclopedia.Critical

namespace PhilosophyLean.HegelEncyclopedia.Harmony
open PhilosophyLean.HegelLogic
open PhilosophyLean.HegelEncyclopedia.Critical
open PhilosophyLean.HegelEncyclopedia.Introduction

variable {X A I W : Type}

/- GW 20，页92–93，§§53–54。以行为的肯定与禁止为两个约束，考察
只要求不冲突时，何时唯一规定了行动范围。该二值化没有纳入义务程度、
动机及规范何以有效的问题。沿用§48的相容性检验。 -/
def conforms (demand forbid accept : X → Prop) :=
  Requires demand accept ∧ Excludes forbid accept

theorem determinateLaw (demand forbid : X → Prop)
    (coherent : ¬ ∃ x, demand x ∧ forbid x) :
    (∀ p q, conforms demand forbid p → conforms demand forbid q → SameContent p q) ↔
      ∀ x, demand x ∨ forbid x := by
  obtain ⟨p,yes,no⟩ := (opposedReasons demand forbid).mpr coherent
  constructor
  · intro unique x
    have least : conforms demand forbid demand :=
      ⟨fun _ h => h,fun y f d => no y f (yes y d)⟩
    have most : conforms demand forbid (fun z => ¬ forbid z) :=
      ⟨fun y d f => no y f (yes y d),fun _ f n => n f⟩
    by_cases f : forbid x
    · exact Or.inr f
    · exact Or.inl ((unique _ _ least most x).mpr f)
  · intro total p q hp hq x
    rcases total x with d | f
    · exact iff_of_true (hp.1 x d) (hq.1 x d)
    · exact iff_of_false (hp.2 x f) (hq.2 x f)

/-- GW 20，页93–94，§§55–56。艺术和生命提供有限的见证。
若要从这批见证推广关于统一的每一种判断，可只要求它们覆盖所选形式，
但先得限制判断只取决于形式。选取哪些形式是必须另证的解释前提。 -/
theorem finiteExhibits (form : X → I) (seen : X → Prop) :
    (∀ p : I → Prop, (∀ x, seen x → p (form x)) → ∀ x, p (form x)) ↔
      ∀ x, ∃ y, seen y ∧ form y = form x := by
  constructor
  · intro general
    exact general (fun i => ∃ y, seen y ∧ form y = i) (fun x h => ⟨x,h,rfl⟩)
  · intro all p h x
    obtain ⟨y,k,e⟩ := all x
    exact e ▸ h y k

/-- GW 20，页94–95，§§55–58。每种形式在展示中都有实例，
对形式的判断都能推广，但具体内容中仍有展示未及之处。 -/
theorem limitedContent :
    ∃ seen unity : Bool × Bool → Prop,
      (∀ p : Bool → Prop, (∀ x : Bool × Bool, seen x → p x.1) → ∀ x : Bool × Bool, p x.1) ∧
      Requires seen unity ∧ ¬ (∀ x, unity x) ∧ ¬ Expressible Prod.fst unity := by
  let seen := fun x : Bool × Bool => x.2 = true
  refine ⟨seen,seen,(finiteExhibits Prod.fst seen).mpr (fun x => ⟨(x.1,true),rfl,rfl⟩),
    fun _ h => h,fun all => Bool.false_ne_true (all (true,false)),?_⟩
  refine moreThanShape (x := (true,true)) (y := (true,false)) rfl ?_
  intro e
  exact Bool.false_ne_true (Eq.mp e (show seen (true,true) from rfl))

/- GW 20，页95，§§57–58。若器官以彼此为手段，某一器官运作须以
所赖器官运作为条件。在相互依赖下，任一项都不能单独运作。相互为条件
仍不足以产生运作，不能从判断的准则擅自得到生产原因。 -/
def supported (use : I → I → Prop) (active : I → Prop) :=
  ∀ i j, use i j → active i → active j

theorem mutualUse (use : I → I → Prop) {i j : I} (ij : use i j) (ji : use j i) :
    (∀ active, supported use active → (active i ↔ active j)) ∧
    ∃ p q, supported use p ∧ supported use q ∧ p i ∧ ¬ q i :=
  ⟨fun _ h => ⟨h i j ij,h j i ji⟩,fun _ => True,fun _ => False,
    fun _ _ _ h => h,fun _ _ _ h => h,trivial,fun h => h⟩

/- GW 20，页96，§§59–60 及注。对读康德《判断力批判》1790年版
§88，页427–428。把实践目的可实行、自然条件相合和诸要求同在一个
世界中实现分开。A 是拟取的行动域，W 是容许的自然状态域。
把相合分解为每项均由行动或自然条件满足，是所选模型的补设。 -/
def realizedAt (aim : I → Prop) (act : A → I → Prop) (nature : W → I → Prop)
    (a : A) (w : W) :=
  ∀ i, aim i → act a i ∨ nature w i

theorem natureNeeded (aim : I → Prop) (act : A → I → Prop) (nature : W → I → Prop)
    (a : A) (w : W) :
    realizedAt aim act nature a w ↔
      ∀ i, aim i → ¬ act a i → nature w i := by
  constructor
  · exact fun h i goal lack => (h i goal).resolve_left lack
  · intro h i goal
    by_cases does : act a i
    · exact Or.inl does
    · exact Or.inr (h i goal does)

theorem commonWorld (aim : I → Prop) (act : A → I → Prop) (nature : W → I → Prop) :
    (∃ w, ∀ a, realizedAt aim act nature a w) ↔
      ∃ w, ∀ i, aim i → (∃ a, ¬ act a i) → nature w i := by
  constructor
  · rintro ⟨w,h⟩
    refine ⟨w,?_⟩
    rintro i goal ⟨a,lack⟩
    exact (natureNeeded aim act nature a w).mp (h a) i goal lack
  · rintro ⟨w,h⟩
    exact ⟨w,fun a => (natureNeeded aim act nature a w).mpr
      (fun i goal lack => h i goal ⟨a,lack⟩)⟩

/-- GW 20，页94、96。两种行动各可在适合的自然状态下实现同一总目的。
不能由此得到一个与两者都相合的状态，更不能指定统一的实现者。 -/
theorem differentConditions :
    ∃ act nature : Bool → Bool → Prop,
      (∀ a, ∃ w, realizedAt (fun _ => True) act nature a w) ∧
      ¬ ∃ w, ∀ a, realizedAt (fun _ => True) act nature a w := by
  let f := fun a i : Bool => a = i
  refine ⟨f,f,?_,?_⟩
  · intro a
    refine ⟨!a,fun i _ => ?_⟩
    cases a <;> cases i <;> simp [f]
  · intro all
    obtain ⟨w,h⟩ := (commonWorld _ _ _).mp all
    have p := h false trivial ⟨true,by decide⟩
    have q := h true trivial ⟨false,by decide⟩
    exact Bool.false_ne_true (p.symm.trans q)

/-- GW 20，页96–97，§60。若每一要求在给定时刻后都持续满足，
共同实现恰需要一个统一上界。以每项首次满足的时间作检验，不把
黑格尔的理念规定成时间序列。 -/
theorem commonTime (due : I → Nat) (done : Nat → I → Prop)
    (threshold : ∀ n i, done n i ↔ due i ≤ n) :
    (∃ n, ∀ m, n ≤ m → ∀ i, done m i) ↔ ∃ n, ∀ i, due i ≤ n := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n,fun i => (threshold n i).mp (h n (Nat.le_refl n) i)⟩
  · rintro ⟨n,h⟩
    exact ⟨n,fun m le i => (threshold m i).mpr (Nat.le_trans (h i) le)⟩

theorem progressWithoutFulfilment :
    ∃ done : Nat → Nat → Prop, (∀ i, ∃ n, ∀ m, n ≤ m → done m i) ∧
      (∀ n, ∃ i, ¬ done n i ∧ done (n+1) i) ∧
      ¬ ∃ n, ∀ m, n ≤ m → ∀ i, done m i := by
  let done := fun n i : Nat => i ≤ n
  refine ⟨done, fun i => ⟨i,fun _ le => le⟩,
    fun n => ⟨n+1,Nat.not_succ_le_self n,Nat.le_refl _⟩,?_⟩
  intro yes
  obtain ⟨n,all⟩ := (commonTime id done (fun _ _ => Iff.rfl)).mp yes
  exact Nat.not_succ_le_self n (all (n+1))

/-- GW 20，页97–98，§60 附论。意识若能指出特定欠缺，则在现实所具
之外还使用了尺度。两个不同尺度却能给出相同的不完整判断。只知道
不完整未必能读出整个尺度。 -/
theorem missingStandard :
    ∃ measure : Bool → Bool → Prop,
      (∀ x, Difference (measure x) (fun _ => False)) ∧
      ¬ Expressible (fun x => Difference (measure x) (fun _ => False)) measure := by
  let m := fun x i : Bool => x = i
  have gap : ∀ x, Difference (m x) (fun _ => False) :=
    fun x => ⟨x,rfl,fun h => h⟩
  refine ⟨m,gap,?_⟩
  refine moreThanShape (x := false) (y := true) (propext (iff_of_true (gap _) (gap _))) ?_
  intro eq
  exact Bool.false_ne_true (Eq.mp (congrFun eq true).symm (show m true true from rfl))


/-- GW 20，页96–97，§60。若只有有限多项且每项一旦满足就保持，
可以归纳取共同的时刻。仅仅把实现放到将来和永远不实现不可混同。 -/
theorem finiteFulfilment (done : Nat → I → Prop)
    (later : ∀ n m, n ≤ m → ∀ i, done n i → done m i)
    (each : ∀ i, ∃ n, done n i) (items : List I) :
    ∃ n, ∀ m, n ≤ m → ∀ i, i ∈ items → done m i := by
  induction items with
  | nil => exact ⟨0,fun _ _ _ h => by cases h⟩
  | cons x xs ih =>
    obtain ⟨n,h⟩ := ih
    obtain ⟨k,p⟩ := each x
    refine ⟨max n k,?_⟩
    intro m le i mem
    rcases List.mem_cons.mp mem with eq | rest
    · subst i
      exact later k m (Nat.le_trans (Nat.le_max_right n k) le) x p
    · exact h m (Nat.le_trans (Nat.le_max_left n k) le) i rest

/-- GW 20，页96，§59 及§60 注。即便每个世界都具备实现终极目的所需
的自然条件，若只准依据这些条件判读，也未必能判定有无既设定该目的
又实现它的行动者。给出两个世界，同样的自然条件，分别由有意或无意
的行动实现。此处单独检验从已实现到有意设定的逆推。 -/
theorem purposeAndAuthor :
    ∃ (condition : Bool → Unit → Prop) (sets achieves : Bool → Unit → Prop),
      (∀ w, condition w () ∧ ∃ a, achieves w a) ∧
      ¬ Expressible condition (fun w => ∃ a, sets w a ∧ achieves w a) := by
  let sets := fun w : Bool => fun _ : Unit => w = true
  refine ⟨fun _ _ => True,sets,fun _ _ => True,
    fun _ => ⟨trivial,(),trivial⟩,?_⟩
  refine moreThanShape (x := true) (y := false) rfl ?_
  intro e
  obtain ⟨_,bad,_⟩ := Eq.mp e (show ∃ a, sets true a ∧ True from ⟨(),rfl,trivial⟩)
  exact Bool.false_ne_true bad

end PhilosophyLean.HegelEncyclopedia.Harmony

namespace PhilosophyLean.HegelLogic.ReturnAndLimit

variable {X Y I D : Type}

/- GW 11, 51、249–252。以运动 X 为原项。begin 是从该运动回读的出发点，
finish 是返回所得。若惟一根据是返回所得，则即使两条运动不同，同一所得
也不能要求两种起点。只在实际取得的结果上判读，无须给空域补一个起点。
以下是依存关系的检验，不把反思设作某个基体沿时间往返。 -/
def achieved (finish : X → Y) (x : X) : {y : Y // ∃ z, finish z = y} :=
  ⟨finish x, x, rfl⟩

theorem presupposedByReturn (finish : X → Y) (begin : X → D) :
    (∃ read : {y : Y // ∃ z, finish z = y} → D,
      ∀ x, read (achieved finish x) = begin x) ↔
      ∀ x z, finish x = finish z → begin x = begin z := by
  constructor
  · rintro ⟨read,ok⟩ x z e
    have same : achieved finish x = achieved finish z := Subtype.eq e
    exact (ok x).symm.trans ((congrArg read same).trans (ok z))
  · intro stable
    exact ⟨fun y => begin (Classical.choose y.property), fun x =>
      stable _ x (Classical.choose_spec (achieved finish x).property)⟩

/-- GW 11, 251–252。暂按同一类型考察预设和结果。若返回结果正好穷尽
预设，且重新按返回读一次不改变结果，则预设恰是那些不再改变的项。
反向仅由这一刻画即推出复读的稳定性。 -/
theorem producedAndStable (r : X → X) (initial : X → Prop) :
    ((∀ y, initial y ↔ ∃ x, r x = y) ∧ (∀ x, r (r x) = r x)) ↔
    (∀ y, initial y ↔ r y = y) ∧ (∀ x, initial (r x)) := by
  constructor
  · rintro ⟨produced, stable⟩
    refine ⟨fun y => ⟨?_, fun e => (produced y).mpr ⟨y,e⟩⟩,
      fun x => (produced _).mpr ⟨x,rfl⟩⟩
    intro h
    obtain ⟨x,rfl⟩ := (produced y).mp h
    exact stable x
  · rintro ⟨fixed,ok⟩
    refine ⟨fun y => ⟨fun h => ⟨y,(fixed y).mp h⟩, ?_⟩, fun x => (fixed _).mp (ok x)⟩
    rintro ⟨x,rfl⟩
    exact ok x

/-- GW 11, 44、51、251。两处互换也能两次返回原位，且每处都能成为
结果。若又要求上面的稳定性，任何这样的两次返回只能逐项原地不动。 -/
theorem exchangeFails :
    (∀ r : X → X, (∀ x, r (r x) = x) → (∀ x, r (r x) = r x) → ∀ x, r x = x) ∧
    ∃ flip : Pole → Pole, (∀ x, flip (flip x) = x) ∧
      (∀ x, ∃ y, flip y = x) ∧ ¬ (∀ x, flip (flip x) = flip x) := by
  let flip : Pole → Pole := fun x => match x with
    | .being => .nothing
    | .nothing => .being
  have back : ∀ x, flip (flip x) = x := by intro x; cases x <;> rfl
  exact ⟨fun _ h k x => (k x).symm.trans (h x), flip, back,
    fun x => ⟨flip x,back x⟩, fun h => (by decide : Pole.being ≠ Pole.nothing) (h .being)⟩

/- GW 11, 56–58。把一个方向内含的另一方向计入同一整体。此处的
封闭要求是对“每一方向在自身是其对方”的补读。保留两环节指仍可
在整体中找出见证，不把直接性或定有的存在藏进定义。 -/
def enclosed (r : Pole → Pole → Prop) (p : Pole × Pole → Prop) :=
  (∃ d, p d) ∧ (∀ d, p d → IsDirection r d) ∧ ∀ d, p d → p (d.2,d.1)

theorem onlyWhole {r : Pole → Pole → Prop} (both : BothWays r)
    (p : Pole × Pole → Prop) :
    enclosed r p ↔ SameContent p (IsDirection r) := by
  constructor
  · rintro ⟨⟨⟨x,y⟩,h⟩,valid,back⟩ d
    refine ⟨valid d, ?_⟩
    have diff : x ≠ y := (valid _ h).2
    have rev : p (y,x) := back _ h
    obtain ⟨u,v⟩ := d
    intro allowed
    have ne : u ≠ v := allowed.2
    cases x <;> cases y <;> cases u <;> cases v <;> first
      | exact (diff rfl).elim
      | exact (ne rfl).elim
      | exact h
      | exact rev
  · intro eq
    refine ⟨⟨(.being,.nothing), (eq _).mpr ⟨both.2,by decide⟩⟩,
      fun d => (eq d).mp, fun d h => (eq _).mpr ?_⟩
    exact (oppositeDirections both ((eq d).mp h)).1

/-- GW 11, 57–58。完整的方向整体保留两端，又没有统一的起始端。
这仍允许两向继续交替，不能代替“消逝的消逝”。 -/
theorem neitherOnePole {r : Pole → Pole → Prop} (both : BothWays r)
    {p : Pole × Pole → Prop} (closed : enclosed r p) :
    (∀ x, ∃ d, p d ∧ MomentsOf d x) ∧ ¬ ∃ x, ∀ d, p d → d.1 = x := by
  have eq := (onlyWhole both p).mp closed
  have a : p (.being,.nothing) := (eq _).mpr ⟨both.2,by decide⟩
  have b := closed.2.2 _ a
  constructor
  · intro x
    refine ⟨(.being,.nothing),a,?_⟩
    cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro ⟨x,h⟩
    exact (by decide : Pole.being ≠ Pole.nothing) ((h _ a).trans (h _ b).symm)

/-- GW 11, 67–70。对一条确实隔开双方的界限，所有有向分界关系足以
复原某物的这一规定；反之相同规定给出同一组关系。只以某一方是否成立
界定分界，尚未把界限解释成一个独立的空间部分。 -/
theorem boundaryRecovers {q t : X → Prop} {a b : X} (ab : Limit q a b) :
    (∀ x y, Limit q x y ↔ Limit t x y) ↔ SameContent q t := by
  constructor
  · intro h x
    have other := (otherOfOther ((h a b).mp ab)).1
    exact ⟨fun hx => ((h x b).mp ⟨hx,ab.2⟩).1,
      fun hx => ((h x b).mpr ⟨hx,other.1⟩).1⟩
  · intro h x y
    exact ⟨fun lim => ⟨(h x).mp lim.1, fun hy => lim.2 ((h y).mpr hy)⟩,
      fun lim => ⟨(h x).mpr lim.1, fun hy => lim.2 ((h y).mp hy)⟩⟩

-- GW 11, 68–69。外延全满和全空都不给出分界，不得删掉分界见证。
theorem noBoundary :
    (∀ x y : Bool, Limit (fun _ => True) x y ↔ Limit (fun _ => False) x y) ∧
    ¬ SameContent (fun _ : Bool => True) (fun _ => False) :=
  ⟨fun _ _ => ⟨fun h => (h.2 trivial).elim, fun h => h.1.elim⟩,fun h => (h true).mp trivial⟩

/-- GW 11, 70–73。借草药例，把内在规定暂读作面对不同作用时的整个
反应方式。某次性状的改变可能来自所受作用的改变，固定作用才能反推
方式有异。用反应方式作同一性标准是补设。 -/
theorem changeOfResponse (response : D → I → Y) {d e : D} {i j : I}
    (change : response d i ≠ response e j) :
    (d ≠ e ∨ i ≠ j) ∧ (i = j → d ≠ e) := by
  have h : i = j → d ≠ e := by
    rintro rfl rfl
    exact change rfl
  exact ⟨by by_cases eq : i = j; exact Or.inl (h eq); exact Or.inr eq,h⟩

theorem variableExposure :
    ∃ response : Bool → Bool → Bool,
      (∀ i, response true i ≠ response false i) ∧
      (∀ d, response d true ≠ response d false) ∧
      response true true = response false false := by
  refine ⟨fun d i => decide (d = i), ?_, ?_,rfl⟩
  · intro i; cases i <;> decide
  · intro d; cases d <;> decide

/- GW 11, 74–77。规定与未实现同指一项。保留指向规定的欠缺，超出限制
暂按能够到达弥补这项欠缺的情形来检验。原文并未把 Sollen 化约成这种
可能性，更没有把两层明确分作时间先后。 -/
def lack (norm real : I → Prop) (i : I) := norm i ∧ ¬ real i

theorem recoveryOfNorm (norm real : I → Prop) :
    (∀ i, real i → norm i) ↔
      SameContent norm (fun i => real i ∨ lack norm real i) := by
  constructor
  · intro h i
    constructor
    · intro n
      by_cases p : real i
      · exact Or.inl p
      · exact Or.inr ⟨n,p⟩
    · exact fun e => e.elim (h i) And.left
  · exact fun h i y => (h i).mpr (Or.inl y)

theorem twoAbilities :
    ∃ (real : Bool → Unit → Prop) (reach blocked : Bool → Bool → Prop),
      lack (fun _ => True) (real false) () ∧
      (∀ x, reach x x ∧ blocked x x) ∧
      (∃ y, reach false y ∧ real y ()) ∧ ¬ ∃ y, blocked false y ∧ real y () := by
  refine ⟨fun x _ => x = true, fun _ _ => True, Eq, ⟨trivial,by decide⟩,
    fun _ => ⟨trivial,rfl⟩, ⟨true,trivial,rfl⟩, ?_⟩
  rintro ⟨y,e,h⟩
  exact Bool.false_ne_true (e.trans h)

/- GW 11, 76–80。每项实有均为有界规定，未保证实体只一。
以下对一条可能的论证补入两项：不同实体可由某项规定分开，实体则
不得由另一实体限制。仅得至多一个，存在还要另给。 -/
theorem separateSubstances (sub : X → Prop) (mark : I → X → Prop)
    (discern : ∀ x y, sub x → sub y → x ≠ y → ∃ i, Limit (mark i) x y)
    (free : ∀ x y, sub x → sub y → ∀ i, ¬ Limit (mark i) y x)
    {x y : X} (sx : sub x) (sy : sub y) : x = y := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨i,h⟩ := discern x y sx sy ne
  exact free y x sy sx i h

theorem boundedPlurality :
    ∃ mark : Bool → Bool → Prop, (∀ i, ∃ x y, Limit (mark i) x y) ∧
      (∀ x y, x ≠ y → ∃ i, Limit (mark i) x y) ∧
      ∃ x y : Bool, x ≠ y := by
  refine ⟨fun i x => i = x,?_,fun x y ne => ⟨x,rfl,ne⟩,false,true,by decide⟩
  intro i
  exact ⟨i,!i,rfl,by cases i <;> decide⟩


/- GW 11, 79–85。坏无限里“新界限”可在数目上总是新的。在此补入每
次从彼岸折回就把界限编号增一的规则，分开考察位置与规定。此编号
是检验同一交替的手段，不是用量来奠定质。 -/
def advance : Nat × Bool → Nat × Bool
  | (n,false) => (n,true)
  | (n,true) => (n+1,false)

def walk : Nat → Nat × Bool → Nat × Bool
  | 0,x => x
  | n+1,x => advance (walk n x)

theorem endlessNewBounds (n k : Nat) (side : Bool) :
    walk (2*k) (n,side) = (n+k,side) ∧
    walk (2*k+1) (n,side) = advance (n+k,side) := by
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    have next : walk (2*(k+1)) (n,side) = (n+(k+1),side) := by
      rw [Nat.mul_succ,show 2*k+2 = 2*k+1+1 from rfl,walk,ih.2]
      cases side <;> rfl
    exact ⟨next, by rw [walk,next]⟩

/-- GW 11, 81–85。若一种判读须在每次越出与折返中都保持，
它连不同界限都不能分开。若只在两步之后不变，恰好可保留两种
方位。这检验两种不变性，并未证明真无限只是一个常值。 -/
theorem whatReturns (v : Nat × Bool → D) :
    ((∀ p, v (advance (advance p)) = v p) ↔
      ∀ n b, v (n,b) = v (0,b)) ∧
    ((∀ p, v (advance p) = v p) ↔ ∀ p, v p = v (0,false)) := by
  have two : (∀ p, v (advance (advance p)) = v p) ↔
      ∀ n b, v (n,b) = v (0,b) := by
    constructor
    · intro h n b
      induction n with
      | zero => rfl
      | succ n ih => cases b <;> exact (h (n,_)).trans ih
    · rintro h ⟨n,b⟩
      cases b
      · exact (h (n+1) false).trans (h n false).symm
      · exact (h (n+1) true).trans (h n true).symm
  refine ⟨two, ?_⟩
  constructor
  · rintro h ⟨n,b⟩
    have eq := two.mp (fun p => (h (advance p)).trans (h p)) n b
    cases b
    · exact eq
    · exact eq.trans (h (0,false))
  · exact fun h p => (h _).trans (h p).symm

end PhilosophyLean.HegelLogic.ReturnAndLimit

namespace PhilosophyLean.HegelLogic.OneAndMany
open PhilosophyLean.HegelLogic.ReturnAndLimit

variable {X D F Y : Type}

/- GW 11，86–90，兼看74、77、82、253。用每个环节所归的一体归整
各环节。u x 是环节所归的一体，和标记位置 x 采用同一类型只为能复用
前文的反思检验。先检验同一体内各环节的判读能否保持，
再检验原有位置可否恢复。并不先要求每一位置就是一独立存在的东西。 -/
theorem forOneReading (u : X → X) (whole : X → Prop)
    (produced : ∀ y, whole y ↔ ∃ x, u x = y)
    (stable : ∀ x, u (u x) = u x) (read : X → D) :
    (∀ x y, u x = u y → read x = read y) ↔
      ∀ x, read x = read (u x) := by
  have fixed := (producedAndStable u whole).mp ⟨produced,stable⟩
  constructor
  · intro h x
    exact h _ _ ((fixed.1 _).mp (fixed.2 x)).symm
  · intro h x y same
    exact (h x).trans ((congrArg read same).trans (h y).symm)

/-- GW 11，88–90。即使每个环节各归于某一整体，若又要求由所归的
整体逐个恢复环节的位置，结果会把不同环节混同。反向也成立。
这里所失只指位置，并非主张黑格尔抹去了环节的区分。 -/
theorem separatePositions (u : X → X) (stable : ∀ x, u (u x) = u x) :
    (∃ identify : {y : X // ∃ x, u x = y} → X,
      ∀ x, identify (achieved u x) = x) ↔ ∀ x, u x = x := by
  change (∃ identify : {y : X // ∃ x, u x = y} → X,
      ∀ x, identify (achieved u x) = id x) ↔ _
  rw [presupposedByReturn]
  constructor
  · exact fun h x => h (u x) x (stable x)
  · exact fun h x y same => (h x).symm.trans (same.trans (h y))

/-- GW 11，88–91、95。对照两种结构。一个整体内可有两个位置，
也可给每个位置一个独立整体。两种安排在原有规定下无从区分。
前者仍能另加关于环节的判断，故位置差异不等于多个独立的一。 -/
theorem sameMarksDifferentWholes :
    ∃ (v : Bool → Unit → Prop) (u w : Bool → Bool),
      (∀ x y, SameContent (v x) (v y)) ∧
      (∀ x, u (u x) = u x ∧ w (w x) = w x) ∧
      u true = u false ∧ w true ≠ w false ∧
      ¬ ByContent v (fun x => w x = w true) := by
  let v : Bool → Unit → Prop := fun _ _ => True
  refine ⟨v,fun _ => false,id,fun _ _ _ => Iff.rfl,fun _ => ⟨rfl,rfl⟩,
    rfl,by decide,?_⟩
  exact ruleNeedsMore (x := true) (y := false) (fun _ => Iff.rfl) rfl (by decide)

/- GW 11，92–93。空不是最初的纯无。附注另问，允许物移入的空
能否说明运动由何发生？用 entry 记有空位，用 moved 记实际移动。
把“根据”暂按足以产生该结果来检验，黑格尔说的自运动还强于此。 -/
theorem roomIsNotMotion :
    ∃ entry moved : Bool × Bool → Prop, Requires moved entry ∧
      (∃ x, moved x) ∧ (∃ x, ¬ entry x) ∧
      ¬ ByContent (fun x (_ : Unit) => entry x) moved := by
  let openPlace := fun x : Bool × Bool => x.1 = true
  let moving := fun x : Bool × Bool => openPlace x ∧ x.2 = true
  refine ⟨openPlace,moving,fun _ h => h.1,⟨(true,true),rfl,rfl⟩,
    ⟨(false,true),Bool.false_ne_true⟩,?_⟩
  exact ruleNeedsMore (x := (true,true)) (y := (true,false))
    (fun _ => Iff.rfl) ⟨rfl,rfl⟩ (fun h => Bool.false_ne_true h.2)

/- GW 11，94–97。一仍然成为一。暂令被排斥者与出发者具有同一组
质的规定，但占不同位置。仅当没有单独占据一组规定的位置，才处处
找得到这样的被排斥者。异位与规定相同分别是两个条件。 -/
def apart (v : X → F → Prop) (x y : X) :=
  x ≠ y ∧ SameContent (v x) (v y)

theorem outwardWhen (v : X → F → Prop) :
    (∀ x, ∃ y, apart v x y) ↔
    ¬ ∃ x, ∀ y, SameContent (v x) (v y) → x = y := by
  constructor
  · rintro h ⟨x,alone⟩
    obtain ⟨y,ne,eq⟩ := h x
    exact ne (alone y eq)
  · intro no x
    apply Classical.byContradiction
    intro none
    exact no ⟨x,fun y eq => Classical.byContradiction (fun ne => none ⟨y,ne,eq⟩)⟩

/-- GW 11，89、94–96。给定两个被排斥的位置，可以经对方返回，
却不能仅按规定判定哪一个是本位。另外，经对方返回也可能成立于
只有两项的结构，不能由此得到任意多个一。 -/
theorem returnWithoutName {v : X → F → Prop} {x y : X} (p : apart v x y) :
    (Through (apart v) (apart v) x x ∧ Through (apart v) (apart v) y y) ∧
      ¬ ByContent v (fun t => t = x) :=
  ⟨reciprocal p ⟨p.1.symm,fun i => (p.2 i).symm⟩,
    ruleNeedsMore p.2 rfl p.1.symm⟩

/-- GW 11，94–97。仅有一处时仍可有自相关。两处时即使每处能向外
排斥并回到自身，也没有第三处。无穷扩展的要求不能来自这些条件。 -/
theorem extentOfPlurality :
    (∃ v : Unit → Unit → Prop, ∀ x y, ¬ apart v x y) ∧
    ∃ v : Bool → Unit → Prop, (∀ x, Through (apart v) (apart v) x x) ∧
      ¬ ∃ a b c, apart v a b ∧ apart v b c ∧ apart v a c := by
  let v : Bool → Unit → Prop := fun _ _ => True
  refine ⟨⟨fun _ _ => True,fun x y p => p.1 (Subsingleton.elim x y)⟩,v,?_,?_⟩
  · intro x
    have p : apart v x (!x) := ⟨by cases x <;> decide,fun _ => Iff.rfl⟩
    exact (returnWithoutName p).1.1
  · rintro ⟨a,b,c,h,k,l⟩
    cases a <;> cases b <;> cases c <;> first
      | exact h.1 rfl
      | exact k.1 rfl
      | exact l.1 rfl

/- GW 11，96–98。r x y 说 x 把 y 置为只对别的一而有。把对方的
处置在本位仍有效，暂解释为没有由本位反向排斥。这一区分依第97页
第21–29行。并未把已发生的处置改作未发生。 -/
def leftStanding (r : X → X → Prop) (x y : X) := r y x ∧ ¬ r x y

theorem reciprocalCancellation (r : X → X → Prop) :
    (∀ x y, ¬ leftStanding r x y) ↔ ∀ x y, r x y → r y x := by
  constructor
  · intro h x y xy
    exact Classical.byContradiction (fun no => h y x ⟨xy,no⟩)
  · exact fun h x y witness => witness.2 (h y x witness.1)

/-- GW 11，97。若同一事态在同一关系中既必须发生又被排除，
则找不到任何排斥。分开“在别的一那里”与“在自己这里尚有效”
即可同时保留实际的排斥与对其效力的取消。 -/
theorem twoRespects (r : X → X → Prop) (returns : ∀ x y, r x y → r y x)
    {a b : X} (ab : r a b) :
    (∃ x y, r y x ∧ ¬ leftStanding r x y) ∧ ¬ (∀ x y, r y x → ¬ r x y) :=
  ⟨⟨b,a,ab,(reciprocalCancellation r).mpr returns b a⟩,
    fun h => h b a ab (returns a b ab)⟩

/- GW 11，98–102。诸一原无可据以优待其一的差别。
把理由不能只来自编号的要求加强为交换任意两个编号时判定不变。
只需有限次交换，不要求 X 有限。位置可判等是此处编写换位的方便。 -/
variable [DecidableEq X]

def switch (a b z : X) : X :=
  if z = a then b else if z = b then a else z

theorem switchBack (a b z : X) : switch a b (switch a b z) = z := by
  by_cases e : z = a
  · subst z
    by_cases h : b = a
    · subst b; simp [switch]
    · simp [switch,h]
  · by_cases h : z = b
    · subst z; simp [switch,e]
    · simp [switch,e,h]

theorem switchDistinct (a b : X) {x y : X} (ne : x ≠ y) :
    switch a b x ≠ switch a b y := by
  intro e
  apply ne
  exact (switchBack a b x).symm.trans
    ((congrArg (switch a b) e).trans (switchBack a b y))

def anonymous (p : X → Prop) := ∀ a b x, p x ↔ p (switch a b x)
def uniform (r : X → X → Prop) :=
  ∀ a b x y, r x y ↔ r (switch a b x) (switch a b y)

/-- GW 11，98–100。只要有一个吸引者且根据不随换名而变，每个
位置都如此。此处不给存在作担保，也没有挑出一个特殊位置。 -/
theorem allCenters {center : X → Prop} (equal : anonymous center)
    (existsOne : ∃ x, center x) : ∀ x, center x := by
  obtain ⟨x,hx⟩ := existsOne
  intro y
  have h := (equal x y x).mp hx
  simpa [switch] using h

/-- GW 11，98–100。若把“一个一”理解成有且仅有一个旧位置成为
中心，则在实际有多个一时，至少有一次换位会改变判定。 -/
theorem noPrivilegedCenter {center : X → Prop} {x y : X} (ne : x ≠ y)
    (unique : ∃ c, center c ∧ ∀ d, center d → d = c) : ¬ anonymous center := by
  intro equal
  obtain ⟨c,hc,alone⟩ := unique
  have h := allCenters equal ⟨c,hc⟩
  exact ne ((alone x (h x)).trans (alone y (h y)).symm)

/-- GW 11，96、100–102。先把起点换到目标起点，然后交换余下的
端点。第二换位保留第一结果。这就把一个异位见证推广到任意异位对，
无需另假设处处排斥。 -/
theorem allPairs {r : X → X → Prop} (symm : uniform r)
    {a b : X} (ne : a ≠ b) (h : r a b) {x y : X} (xy : x ≠ y) : r x y := by
  let z := switch a x b
  have xz : x ≠ z := by
    have d := switchDistinct a x ne
    simpa [z,switch] using d
  have one : r x z := by
    have s := (symm a x a b).mp h
    simpa [z,switch] using s
  have two := (symm z y x z).mp one
  simpa [switch,xz,xy] using two

/-- GW 11，96–102。若一项异位排斥有见证，不允许自身排斥同一位置，
则交换不变性恰足以得到排斥关系就是异位。此处相互排斥已在位置层面，
不能反过来解释94页何以自我排斥。 -/
theorem exclusionCriterion (r : X → X → Prop) (off : ∀ x, ¬ r x x)
    (witness : ∃ a b, r a b) :
    uniform r ↔ ∀ x y, r x y ↔ x ≠ y := by
  obtain ⟨a,b,h⟩ := witness
  have ne : a ≠ b := by rintro rfl; exact off a h
  constructor
  · intro eq x y
    exact ⟨fun k e => off y (e ▸ k),allPairs eq ne h⟩
  · intro rule a b x y
    rw [rule,rule]
    exact ⟨switchDistinct a b,fun k e => k (congrArg (switch a b) e)⟩

/-- GW 11，100–102。把吸引读成合并位置时，若合并结果中的“同组”
不随换名而变，只要确实合并过任意两个异位，就必须把所有位置归在
同一组。若没有这种见证，逐一保留也满足交换不变。 -/
theorem grouping (group : X → Y) (neutral : uniform (fun a b => group a = group b)) :
    (∀ x y, group x = group y → x = y) ∨ (∀ x y, group x = group y) := by
  by_cases merged : ∃ a b, a ≠ b ∧ group a = group b
  · obtain ⟨a,b,ne,h⟩ := merged
    right
    intro x y
    by_cases eq : x = y
    · exact congrArg group eq
    · exact allPairs neutral ne h eq
  · exact Or.inl (fun x y h => Classical.byContradiction (fun ne => merged ⟨x,y,ne,h⟩))

/-- GW 11，100–102。若把吸引也解释成一个异位关系，而且有与排斥
完全对称的限制，二者必然同延。另一方面，全同组的解释包含同位对，
虽一样不受位置标签影响，却与排斥异延。可见把吸引也当作严格异位
关系是实质补设。 -/
theorem identityCost {r s : X → X → Prop} (hr : uniform r) (hs : uniform s)
    (ir : ∀ x, ¬ r x x) (is : ∀ x, ¬ s x x)
    (er : ∃ a b, r a b) (es : ∃ a b, s a b) :
    (∀ x y, r x y ↔ s x y) ∧
    ∃ t : X → X → Prop, uniform t ∧ (∀ x y, t x y) ∧ ¬ ∀ x y, r x y ↔ t x y := by
  have a := (exclusionCriterion r ir er).mp hr
  have b := (exclusionCriterion s is es).mp hs
  obtain ⟨x,_,_⟩ := er
  exact ⟨fun i j => (a i j).trans (b i j).symm,
    fun _ _ => True,fun _ _ _ _ => Iff.rfl,fun _ _ => trivial,
    fun eq => ir x ((eq x x).mpr trivial)⟩


/- GW 11，102–104。以下按黑格尔在附注中转述的论证，不径作康德的
原句。若物质须有排斥，单有排斥又不能构成物质，则凡物质兼有吸引。
逆推物质的构成还要什么？先把缺失见证移到有两种力而无物质的场合。
这只检验共现条件，连充分条件也不会直接给出产生的理由。 -/
theorem analysisAndConstruction (matter repel draw : X → Prop)
    (touch : Requires matter repel)
    (alone : ∀ x, repel x → ¬ draw x → ¬ matter x) :
    Requires matter (fun x => repel x ∧ draw x) ∧
      (¬ SameContent matter (fun x => repel x ∧ draw x) ↔
        ∃ x, repel x ∧ draw x ∧ ¬ matter x) := by
  have both : Requires matter (fun x => repel x ∧ draw x) := fun x h =>
    ⟨touch x h,Classical.byContradiction (fun no => alone x (touch x h) no h)⟩
  refine ⟨both,?_⟩
  constructor
  · intro fail
    apply Classical.byContradiction
    intro none
    exact fail (fun x => ⟨both x,fun h =>
      Classical.byContradiction (fun no => none ⟨x,h.1,h.2,no⟩)⟩)
  · rintro ⟨x,r,d,no⟩ all
    exact no ((all x).mpr ⟨r,d⟩)

/-- GW 11，103–104。一例有物质，一例只有排斥，另有一例两项条件
齐备却没有物质。反例检验分析的推力，不断言存在这样的物理世界。 -/
theorem jointNecessity :
    ∃ m r d : Bool × Bool → Prop,
      (∃ x, m x) ∧ (∃ y, r y ∧ ¬ d y) ∧ Requires m r ∧
      (∀ x, r x → ¬ d x → ¬ m x) ∧ ¬ SameContent m (fun x => r x ∧ d x) := by
  let m := fun p : Bool × Bool => p.1 = true ∧ p.2 = true
  let r := fun p : Bool × Bool => p.1 = true ∨ p.2 = true
  let d := fun p : Bool × Bool => p.2 = true
  have must : Requires m r := fun _ h => Or.inl h.1
  have alone : ∀ x, r x → ¬ d x → ¬ m x := fun _ _ no h => no h.2
  exact ⟨m,r,d, ⟨(true,true),rfl,rfl⟩,⟨(true,false),Or.inl rfl,Bool.false_ne_true⟩,
    must,alone,(analysisAndConstruction m r d must alone).2.mpr
      ⟨(false,true),Or.inr rfl,rfl,fun h => Bool.false_ne_true h.1⟩⟩

/-- GW 11，105–106。接触处相隔，吸引区内仍有可分的部分。
若每一个未同中心重合的部分都只能由排斥而保持距离，内有排斥
当且仅当有一部分未并到中心。正反方向的前提分列。 -/
theorem distinctParts (inside repelled : X → Prop) (point : X → Y) (center : Y)
    (collapse : ∀ x, inside x → ¬ repelled x → point x = center)
    (keepsAway : ∀ x, inside x → repelled x → point x ≠ center) :
    (∃ x, inside x ∧ repelled x) ↔ ∃ x, inside x ∧ point x ≠ center := by
  constructor
  · rintro ⟨x,h,r⟩
    exact ⟨x,h,keepsAway x h r⟩
  · rintro ⟨x,h,ne⟩
    exact ⟨x,h,Classical.byContradiction (fun no => ne (collapse x h no))⟩

/-- GW 11，105–106。给定两处一直不同，向中心的联系可不变。
只改变“保持分离”的判读便足以使有无排斥不同。前证的塌缩假设
不能从空间异位本身取得。 -/
theorem distanceDoesNotNameForce :
    ∃ (point : Bool → Bool) (attracted r s : Bool → Prop),
      point false ≠ point true ∧ attracted true ∧
      (∀ x, r x → point x ≠ point false) ∧ (∀ x, s x → point x ≠ point false) ∧
      (∃ x, attracted x ∧ r x) ∧ ¬ ∃ x, attracted x ∧ s x := by
  refine ⟨id,fun x => x = true,fun x => x = true,fun _ => False,
    Bool.false_ne_true,rfl,?_,fun _ h => h.elim,⟨true,rfl,rfl⟩,?_⟩
  · rintro _ rfl; decide
  · rintro ⟨_,_,h⟩; exact h

/-- GW 11，107。若观测只取决于两种分量而且在交换分量后不变，
则相反的增减趋势都合乎同一组观测。交换不变是这里检验的充分条件，
没有把它当作行星运动规律。 -/
theorem opposingTrends (observe : Nat → Nat → D)
    (blind : ∀ a b, observe a b = observe b a)
    {a b c d : Nat} (up : a < c) (down : d < b) :
    ∃ a' b' c' d', observe a b = observe a' b' ∧ observe c d = observe c' d' ∧
      c' < a' ∧ b' < d' :=
  ⟨b,a,d,c,blind a b,blind c d,down,up⟩

/- GW 11，108–110。田的边界改变仍可为田，若变成林地便另当别论。
用 kind 表示所问的质；以 variations x y 表示获准的数量变化。不是
所有变化都预先算作数量变化。下面检验给定变化所能支持的结论。
不用“更多”或“更少”定义量。 -/
inductive Linked (variations : X → X → Prop) : X → X → Prop where
  | refl (x : X) : Linked variations x x
  | edge {x y} : variations x y → Linked variations x y
  | symm {x y} : Linked variations x y → Linked variations y x
  | join {x y z} : Linked variations x y → Linked variations y z → Linked variations x z

theorem preservedKind (variations : X → X → Prop) (kind : X → D) :
    (∀ x y, variations x y → kind x = kind y) ↔
    (∀ x y, Linked variations x y → kind x = kind y) := by
  constructor
  · intro law x y path
    induction path with
    | refl => rfl
    | edge h => exact law _ _ h
    | symm _ ih => exact ih.symm
    | join _ _ ih jk => exact ih.trans jk
  · exact fun law x y link => law x y (.edge link)

/-- GW 11，108–110。只靠给出的数量变化，能否迫使每种沿变化保持
的判断在两项处相同？充要条件是有一条可正反走的有限链。逆向以
“能从第一项到达”这一判断本身来检验。 -/
theorem indifferentBoundary (variations : X → X → Prop) (x y : X) :
    Linked variations x y ↔
    ∀ p : X → Prop, (∀ a b, variations a b → (p a ↔ p b)) → (p x ↔ p y) := by
  constructor
  · intro path p invariant
    have eq := (preservedKind variations p).mp
      (fun a b h => propext (invariant a b h)) x y path
    exact Iff.of_eq eq
  · intro all
    have keeps : ∀ a b, variations a b → (Linked variations x a ↔ Linked variations x b) :=
      fun _ _ h => ⟨fun p => .join p (.edge h),fun p => .join p (.symm (.edge h))⟩
    exact (all (Linked variations x) keeps).mp (.refl _)

/-- GW 11，100、108–110。每种数目内部都允许任意交换编号，且每一
份都是相同的单位。保留数目与忽略数目仍都符合这些要求。计数的读法
向后借用，不能用此证明纯粹量已是一确定数量。 -/
theorem labelOrNumber (u : F) :
    (∀ n (i j : Fin n), i ≠ j → Limit (fun k => k = i) i j ∧ Copies u n i = Copies u n j) ∧
    ∃ q : (n : Nat) → Fin (n+1) → Nat,
      (∀ n a b i, q n i = q n (switch a b i)) ∧
      (∀ n (i : Fin (n+1)) (j : Fin (n+2)),
        Copies u (n+1) i = Copies u (n+2) j ∧ q n i ≠ q (n+1) j) := by
  refine ⟨fun _ _ _ ne => manyOnes u ne,fun n _ => n+1,fun _ _ _ _ => rfl,?_⟩
  intro n i j
  exact ⟨rfl,Nat.ne_of_lt (Nat.lt_succ_self (n+1))⟩

/- GW 11，253–254 对照86–90。外在反思一面把直接者当作预先存在，
一面以普遍规则规定它为特殊。用“符合规则的特殊者”记录两者的
联结。如果同一给定者容许不等的规则，不能只由给定者读出这条规则。
即便可读回，它何以是给定者自己的本质仍待说明。 -/
theorem reflectedRule (given : X → Y) (rule : X → D) :
    (∃ read : {y : Y // ∃ x, given x = y} → D, ∀ x, read (achieved given x) = rule x) ↔
    ¬ ∃ a b, given a = given b ∧ rule a ≠ rule b := by
  rw [presupposedByReturn]
  constructor
  · rintro unique ⟨a,b,e,ne⟩
    exact ne (unique a b e)
  · exact fun none a b e => Classical.byContradiction (fun ne => none ⟨a,b,e,ne⟩)


/-- GW 11，255–257。反思规定看似不受相互吸引排斥的独立本质，
却在自身中有其关系。把后一条件弱读为从每个规定本身读出它的全部
对待关系。在诸一刚才的异位模型中，若原有规定等同，反求关系
便不可能；须在规定中保留足够的差异。用实际出现的规定作定义域。 -/
theorem internalRelation (mark : X → D) (r : X → X → Prop)
    (off : ∀ x, ¬ r x x) (distinct : ∀ x y, x ≠ y → r x y) :
    (∃ read : {y : D // ∃ x, mark x = y} → X → Prop,
      ∀ x, read (achieved mark x) = r x) ↔ ∀ x y, mark x = mark y → x = y := by
  rw [reflectedRule]
  constructor
  · intro none x y same
    by_cases eq : x = y
    · exact eq
    · exact (none ⟨x,y,same,fun h =>
        off y (Eq.mp (congrFun h y) (distinct x y eq))⟩).elim
  · rintro injective ⟨x,y,same,ne⟩
    exact ne (congrArg r (injective x y same))

/-- GW 11，89、95–96。两个位置的状态同时改变，既可各由自身
决定，也可每个都取决于对方。沿共同轨迹无从判明；偏离它以后
才出现可分的结果。这是对黑格尔所谓独立而同时发生的检验。 -/
def inStep (n : Nat) : Bool × Bool :=
  match n with
  | 0 => (false,false)
  | k+1 => (!(inStep k).1,!(inStep k).2)

theorem simultaneous :
    ∃ f g : Bool × Bool → Bool × Bool,
      (∀ n, f (inStep n) = inStep (n+1) ∧ g (inStep n) = inStep (n+1)) ∧
      (∀ x b c, (f (x,b)).1 = (f (x,c)).1) ∧
      (∀ x, (g (x,false)).1 ≠ (g (x,true)).1) := by
  refine ⟨fun p => (!p.1,!p.2),fun p => (!p.2,!p.1),?_,fun _ _ _ => rfl,
    fun _ => Ne.symm Bool.false_ne_true⟩
  intro n
  have h : (inStep n).1 = (inStep n).2 := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg Bool.not ih
  exact ⟨rfl,Prod.ext (congrArg Bool.not h.symm) (congrArg Bool.not h)⟩

end PhilosophyLean.HegelLogic.OneAndMany

namespace PhilosophyLean.HegelEncyclopedia.DirectKnowledge

open PhilosophyLean.HegelLogic
open PhilosophyLean.HegelEncyclopedia

variable {X : Type}

/-! GW 20，100–115，§§61–75。这里把“直接”分成两项：内容现在是否
无须重作推导，以及内容是否从未经过中介。黑格尔的批评只需反驳二者的
排斥关系，不把直接意识本身当作虚假。 -/

/-- §§61–62，页100–102。把认识限定为从一个有限条件走向另一个，
每一项都能再给出条件，但该结构本身没有产生一个无条件项。这个反模型
支持雅各比对“有限进程”的诊断，却不支持由诊断直接断定真理只能是不经
思维的直接知识。 -/
theorem conditionedRegress :
    ∃ condition : Nat → Nat → Prop,
      (∀ n, ∃ m, condition n m) ∧ ¬ ∃ n, ∀ m, ¬ condition n m := by
  refine ⟨fun n m => m = n + 1, fun n => ⟨n + 1, rfl⟩, ?_⟩
  rintro ⟨n, none⟩
  exact none (n + 1) rfl

/-- §63，页102–104。若这里所谓信仰与直接知识逐项同延，仅改换名称
不能给出二者在内容上的差别。普通心理用法或基督教信仰的制度与教义
内容并未因此被消去；它们需要另作规定。 -/
theorem renamedAttitude {faith knowledge : X → Prop}
    (same : ∀ x, faith x ↔ knowledge x) :
    ¬ ∃ x, (faith x ∧ ¬ knowledge x) ∨ (knowledge x ∧ ¬ faith x) := by
  rintro ⟨x, h⟩
  rcases h with h | h
  · exact h.2 ((same x).mp h.1)
  · exact h.2 ((same x).mpr h.1)

/-- §§64–65，页104–107。即使内容在意识中直接相连，也不能由此得到
“直接出现”排斥“一度经由中介”的结论。这个结论复用全书总模型的
`acquiredImmediacy`，不把直接把握改写成前提中的虚假。 -/
theorem presentAndAcquired {present acquired : X → Prop}
    (case : ∃ x, present x ∧ acquired x) :
    ¬ Excludes present acquired :=
  acquiredImmediacy case

/-- §§66–67，页107–109。熟练知识、技能、宗教与伦理教育都是相同
结构：若至少一项现在直接可用且其形成需要学习，当前直接性便没有抹去
形成史。定理只反驳排斥关系，不声称一切直接知识都由教育产生。 -/
theorem educationRemains {immediate educated : X → Prop}
    (formed : ∃ x, immediate x ∧ educated x) :
    ∃ x, immediate x ∧ educated x ∧ ¬ Excludes immediate educated := by
  obtain ⟨x, now, learned⟩ := formed
  exact ⟨x, now, learned, acquiredImmediacy ⟨x, now, learned⟩⟩

/-- §§68–70，页109–111。若真理被规定为理念与存在的统一，真理实例
分别要求两项；而有理念无存在、有存在无理念的反例又阻止把统一缩成
任一单项。这是文本所谓“每一项只通过另一项而为真”的最弱可检验形式。 -/
def IdeaBeing (idea being : X → Prop) (x : X) := idea x ∧ being x

theorem reciprocalMediation {idea being : X → Prop}
    (ideaOnly : ∃ x, idea x ∧ ¬ being x)
    (beingOnly : ∃ x, being x ∧ ¬ idea x) :
    Requires (IdeaBeing idea being) idea ∧
    Requires (IdeaBeing idea being) being ∧
    ¬ SameContent (IdeaBeing idea being) idea ∧
    ¬ SameContent (IdeaBeing idea being) being := by
  obtain ⟨a, ia, nba⟩ := ideaOnly
  obtain ⟨b, bb, nib⟩ := beingOnly
  refine ⟨fun _ h => h.1, fun _ h => h.2, ?_, ?_⟩
  · intro same
    exact nba ((same a).mpr ia).2
  · intro same
    exact nib ((same b).mpr bb).1

/-- §§71–72，页111–113。把“我发现自己确信”作为唯一形状时，两个
主体的相反取值具有同一形状，故不能从这种裸的直接性恢复其内容。
这正是文本从私人确信推到普遍真理以及同样认可相反内容的反例。 -/
theorem assuranceCannotChoose :
    ∃ immediate : Bool → Unit,
      (∀ x, immediate x = ()) ∧ ¬ Expressible immediate id := by
  refine ⟨fun _ => (), fun _ => rfl, ?_⟩
  exact moreThanShape (x := false) (y := true) rfl Bool.false_ne_true

/-- §§73–74，页113–115。“某物存在”的常量信息不能决定它是什么；
只以抽象直接性为判据同样不能区分内容。定理不否认真值为真的实例，
只定位从存在断言到内容规定之间缺少的判别条件。 -/
theorem existenceDoesNotDetermineContent :
    ∃ existsAt : Bool → Bool,
      (∀ x, existsAt x = true) ∧ ¬ Expressible existsAt id := by
  refine ⟨fun _ => true, fun _ => rfl, ?_⟩
  exact moreThanShape (x := false) (y := true) rfl Bool.false_ne_true

/-- §75，页115。上一组反例合并为文本的有限结论：存在至少一个当前
直接而有中介史的内容，也存在至少一组仅凭直接形状无法选择的内容。
这不足以推出黑格尔整个逻辑学，却足以否定两项被排他地分开。 -/
theorem factualCorrection {immediate mediated : X → Prop}
    (formed : ∃ x, immediate x ∧ mediated x) :
    ¬ Excludes immediate mediated ∧
      ∃ shape : Bool → Unit, ¬ Expressible shape id := by
  refine ⟨acquiredImmediacy formed, ⟨fun _ => (), ?_⟩⟩
  exact moreThanShape (x := false) (y := true) rfl Bool.false_ne_true

end PhilosophyLean.HegelEncyclopedia.DirectKnowledge

namespace PhilosophyLean.HegelLogic.PureQuantity

open PhilosophyLean.HegelLogic
open PhilosophyLean.HegelLogic.OneAndMany

/-! GW 11，1812 年《存在论》，第二篇第一章，111–123 页。
A 的 1–3 以连续和离散为环节，B 分别以其中一项为基本规定，
C 又说界限所包举的统一仍越出界限。下文先检验前章的异位解释，
再改问每一条已作出的区分能否在其内继续分。后一个问题得另给构造。
两种检验都没有把连续性预先规定为实数直线的性质。 -/

variable {X D S I : Type}

/-- GW 11，94、97–101、112 行8–14。试把“产生着的自身延续”读成
从每个位置转向唯一下一处。若这一步对任意换名都不变，一次异位转移
就排除了任何第三处。单值性是待检验的读法，不归给黑格尔。 -/
theorem uniqueNext [DecidableEq X] {r : X → X → Prop} (neutral : uniform r)
    (single : ∀ x y z, r x y → r x z → y = z)
    {a b : X} (different : a ≠ b) (move : r a b) :
    ∀ c, c = a ∨ c = b := by
  intro c
  by_cases eq : c = a
  · exact Or.inl eq
  · exact Or.inr (single a c b (allPairs neutral different move (Ne.symm eq)) move)

/-- GW 11，100、108、111 行5–28。把保留下来的诸一作为可区分的位置。
只给一对相异位置的关系与换名不变性，再由前章的换位和连通判据推出
每处均有别处，且任何沿关系保持的判断都不能拿这两处划界。 -/
theorem commonReading [DecidableEq X] {r : X → X → Prop} (neutral : uniform r)
    {a b : X} (different : a ≠ b) (move : r a b) :
    ∀ x, ∃ y, x ≠ y ∧ r x y ∧
      ∀ p : X → Prop, (∀ i j, r i j → (p i ↔ p j)) → ¬ Limit p x y := by
  intro x
  obtain ⟨y, ne⟩ : ∃ y, x ≠ y := by
    by_cases h : x = a
    · exact ⟨b, h ▸ different⟩
    · exact ⟨a,h⟩
  have xy := allPairs neutral different move ne
  exact ⟨y,ne,xy,fun p law cut =>
    cut.2 (((indifferentBoundary r x y).mp (.edge xy) p law).mp cut.1)⟩

/-- GW 11，111 行29 至 112 行31。相同单位、相异位置还不足以给出
无尽的再分。两位置之间可作真实区分，一经分开，两侧内部都不再
有异位可分。所用判断允许指认位置，故不属于上一条的不变判断。 -/
theorem twoPositionsStop :
    ∃ v : Bool → Unit → Prop, (∀ x, ∃ y, apart v x y) ∧
      ∃ p : Bool → Prop, Limit p true false ∧
        ∀ x y, (p x ↔ p y) → x = y := by
  refine ⟨fun _ _ => True,fun x => ⟨!x,by cases x <;> decide,fun _ => Iff.rfl⟩,
    fun x => x = true,⟨rfl,Bool.false_ne_true⟩,?_⟩
  intro x y
  cases x <;> cases y <;> decide

/- GW 11，112 行32 至 113 行5。引《伦理学》I 命题15附释时，想象中的
量与作为实体由理智把握的量分属两种考察。以 view 表示在后一考察中
保留的内容。仅检验某一划分能否由该内容读回。实际给出哪一种内容、
它是否唯一或无限，不能从判读条件推出。 -/
theorem cutSurvives (view : X → D) (p : X → Prop) :
    (∃ q : {d : D // ∃ x, view x = d} → Prop,
      ∀ x, q (ReturnAndLimit.achieved view x) = p x) ↔
      ¬ ∃ x y, view x = view y ∧ Limit p x y := by
  rw [reflectedRule]
  constructor
  · rintro no ⟨x,y,same,yes,absent⟩
    exact no ⟨x,y,same,fun eq => absent (eq ▸ yes)⟩
  · rintro no ⟨x,y,same,ne⟩
    apply ne
    exact propext ⟨fun h => Classical.byContradiction (fun k => no ⟨x,y,same,h,k⟩),
      fun h => Classical.byContradiction (fun k => no ⟨y,x,same.symm,h,k⟩)⟩

/-- GW 11，113 行18–24。引文的 non omnino improbabile 与黑格尔自己的
肯定判断须分开。这里另用一项标志记录思想规定与外在实存的差别。
同一规定可在两种方式中重现，却不能仅从这一规定读回标志。 -/
theorem oneFormTwoModes (d : D) :
    ∃ x y : D × Bool, x.1 = y.1 ∧ x.1 = d ∧
      Limit (fun z => z.2 = true) x y ∧
      ¬ ∃ q : {t : D // ∃ z : D × Bool, z.1 = t} → Prop,
        ∀ z : D × Bool, q (ReturnAndLimit.achieved Prod.fst z) = (z.2 = true) := by
  refine ⟨(d,true),(d,false),rfl,rfl,⟨rfl,Bool.false_ne_true⟩,?_⟩
  rw [cutSurvives Prod.fst (fun z : D × Bool => z.2 = true)]
  exact fun no => no ⟨(d,true),(d,false),rfl,rfl,Bool.false_ne_true⟩

/- GW 11，113 行34 至 120 行11。按第114页的方法先抽去物质、空间等
载体。part x y 表示 y 是 x 的真部分。把没有真部分叫作简单。
只有给定了何者算作部分，才可以用此定义。以下检验与康德的比读限于
同项目 A 版第434–441、523–526页的相关段落，不据此判定黑格尔所用版本。 -/
def Simple (part : X → X → Prop) (x : X) := ¬ ∃ y, part x y

/-- GW 11，115–116，墨水例。尝试让复合者一再分出别的复合者。
将进一步分出的两支分别记为在有限记录前加一标志。每一支都严格加长，
所以连循环也不必诉诸。若所问是对复合本身的最终解释，这仍未作答。 -/
def branches (x y : List Bool) := ∃ b : Bool, y = b :: x

theorem differentYetComposite :
    (∀ x y, branches x y → x.length < y.length) ∧
    (∀ x, ∃ y z, y ≠ z ∧ branches x y ∧ branches x z) ∧
    ¬ ∃ x, Simple branches x := by
  refine ⟨?_,fun x => ⟨false :: x,true :: x,by simp,⟨false,rfl⟩,⟨true,rfl⟩⟩,?_⟩
  · rintro x _ ⟨_,rfl⟩
    exact Nat.lt_succ_self _
  · rintro ⟨x,stop⟩
    exact stop ⟨true :: x,true,rfl⟩

/-- GW 11，116 行18 至 118 行7。先设想撤去所有联结，再要求
原来取作实体的承载者仍在，复合者若在则需有联结。最后一项仅约束
仍在者。直接推出每个这种承载者简单，未证明它们已穷尽原整体。 -/
theorem afterRemoval (part : X → X → Prop) (substance : X → Prop)
    (present : S → X → Prop) (bound : S → I → Prop)
    (strip : ∃ s, ∀ x, ¬ bound s x)
    (stays : ∀ s x, substance x → present s x)
    (needs : ∀ s x y, present s x → part x y → ∃ i, bound s i) :
    ∀ x, substance x → Simple part x := by
  obtain ⟨s,free⟩ := strip
  rintro x given ⟨y,sub⟩
  obtain ⟨i,bond⟩ := needs s x y (stays s x given) sub
  exact free i bond

/-- GW 11，117 行7–28。两条联结中每条都可单独撤去，撤去时另一条
仍在。承载者始终在且有真部分。若“偶然”只要求每条都可撤去，前一
证明所需的同时撤去就没有得到。这里用两条可相互替代的联结作反例。 -/
theorem jointRemovalMatters :
    ∃ (part : Bool → Bool → Prop) (present bound : Bool → Bool → Prop),
      (∀ s x, present s x) ∧
      (∀ s x y, present s x → part x y → ∃ i, bound s i) ∧
      (∀ i, ∃ s, ¬ bound s i) ∧ ¬ (∃ s, ∀ i, ¬ bound s i) ∧
      ¬ ∀ x, Simple part x := by
  refine ⟨fun x y => x = true ∧ y = false,fun _ _ => True,
    fun s i => s ≠ i,fun _ _ => trivial,
    fun s _ _ _ _ => ⟨!s,by cases s <;> decide⟩,fun i => ⟨i,fun h => h rfl⟩,?_,?_⟩
  · rintro ⟨s,none⟩
    exact none (!s) (by cases s <;> decide)
  · exact fun h => h true ⟨false,rfl,rfl⟩

/-- GW 11，118–119，反题第一句。占据一块空间与身体的部分能逐一
对应于该空间的真部分，是两项不同要求。模型假定每个真子区域有对应。
证明对每一占据者只用到一次对应，便可排除其简单性。 -/
theorem transferredDivision (part : X → X → Prop) (subregion : D → D → Prop)
    (place : X → D) (divides : ∀ d, ∃ e, subregion d e)
    (realized : ∀ x d, subregion (place x) d → ∃ y, part x y ∧ place y = d) :
    ∀ x, ¬ Simple part x := by
  intro x stop
  obtain ⟨d,smaller⟩ := divides (place x)
  obtain ⟨y,inside,_⟩ := realized x d smaller
  exact stop ⟨y,inside⟩

/-- GW 11，118 行32 至 119 行19。保留同一空间、占位和每个区域的
可分性，甚至保留给定复合者直接分出的两支。只改变下一层是否还把
子区域的占据者算作部分，一种判定处处可分，另一种已能分到简单项。 -/
theorem occupationAlone :
    ∃ (place : List Bool → List Bool) (p q : List Bool → List Bool → Prop),
      (∀ d, ∃ x, place x = d) ∧ (∀ d, ∃ e, branches d e) ∧
      (∀ y, p [] y ↔ q [] y) ∧ (∃ y, q [] y) ∧
      (∀ x, ¬ Simple p x) ∧ (∀ y, q [] y → Simple q y) := by
  have each : ∀ d, ∃ e, branches d e := fun d => ⟨false :: d,false,rfl⟩
  refine ⟨id,branches,fun x y => x = [] ∧ branches x y,fun d => ⟨d,rfl⟩,each,
    fun _ => ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩,⟨[false],rfl,false,rfl⟩,
    transferredDivision branches branches id each (fun _ d h => ⟨d,h,rfl⟩),?_⟩
  rintro _ ⟨_,b,rfl⟩ ⟨z,eq,_⟩
  cases eq

/-- GW 11，116–120。若同时把正题的承载者与反题的占位者放在一个域，
且至少有一个这样的实体，两条证明只要都保留其前提就相冲突。分别取
纯粹思想中的实体与空间中显现的物体时，尚缺这项同域要求。 -/
theorem conflictOnOneSubject (part : X → X → Prop) (substance : X → Prop)
    (present : S → X → Prop) (bound : S → I → Prop) (subregion : D → D → Prop) (place : X → D)
    (given : ∃ x, substance x) (stays : ∀ s x, substance x → present s x)
    (needs : ∀ s x y, present s x → part x y → ∃ i, bound s i)
    (divides : ∀ d, ∃ e, subregion d e)
    (realized : ∀ x d, subregion (place x) d → ∃ y, part x y ∧ place y = d) :
    ¬ ∃ s, ∀ x, ¬ bound s x := by
  obtain ⟨x,hx⟩ := given
  intro strip
  exact transferredDivision part subregion place divides realized x
    (afterRemoval part substance present bound strip stays needs x hx)

/- GW 11，119 行20 至 123。把分割操作接回上面的有限记录。
Trace 是对任意下一次查问怎样作答的规则。某一步已经作出的区分
只见于 record 的有限记录。并不把作答规则当作物体预成的组成部分。
此处补设每步可二分且各支都能再分，不用同单位推出这种分割法。 -/
abbrev Trace := Nat → Bool

def record : Nat → Trace → List Bool
  | 0, _ => []
  | n+1, x => x n :: record n x

def changeAt (x : Trace) (n : Nat) : Trace :=
  fun i => if i = n then !(x i) else x i

theorem beforeChange (x : Trace) {k n : Nat} (early : k ≤ n) :
    record k (changeAt x n) = record k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have lt : k < n := early
    rw [record,record,ih (Nat.le_of_lt lt)]
    simp [changeAt,Nat.ne_of_lt lt]

theorem differentNext (x : Trace) (n : Nat) :
    record (n+1) (changeAt x n) ≠ record (n+1) x := by
  intro eq
  have diff : !(x n) = x n := by
    simpa [changeAt] using (List.cons.inj eq).1
  cases e : x n <;> simp [e] at diff

/-- GW 11，119 行20–30。康德 A437 的第二句论证涉及从未觉察到
杂多推不出杂多绝无可能。把前 n 项全无标记当作一次检查，两条规则
给出完全同样的检查结果，其中一条此后仍可能出现标记。这里只检验
有限检查的效力，不从该例直接推出一切可能经验的界限。 -/
theorem silentInspection (n : Nat) :
    ∃ x y : Trace, record n x = record n y ∧ (∀ i, x i = false) ∧ (∃ j, y j = true) := by
  let x : Trace := fun _ => false
  exact ⟨x,changeAt x n,(beforeChange x (Nat.le_refl n)).symm,fun _ => rfl,
    n,by simp [changeAt,x]⟩

/-- GW 11，120 行1–11。任意有限步后仍不能只留下一个可能的延续。
但若对每一步已作区分的结果都相同，两种作答规则就相同。
交换“对每一步”与“存在另一者”的次序会改变真假。 -/
theorem noLastDivision (x : Trace) :
    (∀ n, ∃ y, y ≠ x ∧ record n y = record n x) ∧
    (∀ y, (∀ n, record n y = record n x) ↔ y = x) := by
  refine ⟨fun n => ⟨changeAt x n,fun eq => differentNext x n (congrArg (record (n+1)) eq),
    beforeChange x (Nat.le_refl n)⟩,?_⟩
  intro y
  constructor
  · intro all
    exact funext fun n => (List.cons.inj (all (n+1))).1
  · rintro rfl n
    rfl

/-- GW 11，120–122。第 n 步这一支的每种下一步区分都能从本支实现，
而每次实现都保留这一支完整的既有记录。这个充要条件只用原来
的分支操作。在石头原址换上一棵树的例子没有提供这条内在分割规则。 -/
theorem divisionWithin (x : Trace) (n : Nat) (ys : List Bool) :
    branches (record n x) ys ↔
      ∃ z, record n z = record n x ∧ record (n+1) z = ys := by
  constructor
  · rintro ⟨b,rfl⟩
    by_cases eq : x n = b
    · exact ⟨x,rfl,congrArg (fun u => u :: record n x) eq⟩
    have other : (!(x n)) = b := by
      cases h : x n <;> cases b <;> simp_all
    have same := beforeChange x (Nat.le_refl n)
    exact ⟨changeAt x n,same,by rw [record,same]; simp [changeAt,other]⟩
  · rintro ⟨z,same,rfl⟩
    exact ⟨z n,congrArg (List.cons (z n)) same⟩

/-- GW 11，121–122。以同一记录看，左右两支同属一个单位。
以一次新分看，任一旧支恰分为互不重合的两支，仍各可继续分。
这只说明两种考察可以同取一物，未从一种考察的优先性推出另一种。 -/
theorem twoAspects (x : Trace) (n : Nat) :
    ∃ y, record (n+1) x ≠ record (n+1) y ∧
      (∀ z, record n z = record n x ↔
        record (n+1) z = record (n+1) x ∨ record (n+1) z = record (n+1) y) ∧
      ∀ z, ∃ w, w ≠ z ∧ record (n+1) w = record (n+1) z := by
  refine ⟨changeAt x n,Ne.symm (differentNext x n),?_,fun z => (noLastDivision z).1 _⟩
  intro z
  have same := beforeChange x (Nat.le_refl n)
  simp only [record,same,List.cons.injEq]
  have other : changeAt x n n = !(x n) := by simp [changeAt]
  rw [other]
  cases x n <;> cases z n <;> simp

theorem earlierRecord {x y : Trace} {n m : Nat} (h : n ≤ m)
    (eq : record m x = record m y) : record n x = record n y := by
  induction h with
  | refl => exact eq
  | step _ ih => exact ih (List.cons.inj eq).2

/-- GW 11，122 行28 至 123 行21。固定一个界限，问在哪些阶段，仅凭
已经作出的区分就足以判定归属。取第 n 步的一整支，答案恰为 m ≥ n。
必要性由第 m 步仍可作一次不动此前记录的新分得到。 -/
theorem boundaryExactly (x : Trace) (n m : Nat) :
    (∃ q : {d : List Bool // ∃ z, record m z = d} → Prop,
      ∀ z, q (ReturnAndLimit.achieved (record m) z) = (record n z = record n x)) ↔
      n ≤ m := by
  rw [cutSurvives (record m) (fun z => record n z = record n x)]
  constructor
  · intro no
    apply Nat.le_of_not_lt
    intro lt
    exact no ⟨x,changeAt x m,(beforeChange x (Nat.le_refl m)).symm,rfl,
      fun eq => differentNext x m (earlierRecord lt eq)⟩
  · rintro h ⟨a,b,same,within,outside⟩
    exact outside ((earlierRecord h same).symm.trans within)

/-- GW 11，123 行10–35。界限作为一个规定，所包者仍容许别的延续，
并且有同出于原来这一支、却在界外的延续。构造没有给任何一步
以优先地位，也不把越界解释为离开一切量。 -/
theorem enclosingOne (x : Trace) (n : Nat) :
    ∃ u v, u ≠ x ∧ record (n+1) u = record (n+1) x ∧
      Limit (fun z => record (n+1) z = record (n+1) x) x v ∧
      record n u = record n v := by
  obtain ⟨u,ne,same⟩ := (noLastDivision x).1 (n+1)
  exact ⟨u,changeAt x n,ne,same,⟨rfl,differentNext x n⟩,
    (earlierRecord (Nat.le_succ n) same).trans (beforeChange x (Nat.le_refl n)).symm⟩

end PhilosophyLean.HegelLogic.PureQuantity

namespace PhilosophyLean.HegelEncyclopedia.LogicEntry

open PhilosophyLean.HegelEncyclopedia
open PhilosophyLean.HegelEncyclopedia.DirectKnowledge
open PhilosophyLean.HegelLogic

/-! GW 20，116，§76 末。外物当前被感知，只给出感知发生；它不决定
对象是否具有文本要求的非偶然真理。两项内容同样出现而真值相反，形成
最小反例。 -/
theorem sensory_presence_does_not_determine_truth :
    ∃ present trueOf : Bool → Prop,
      (∀ x, present x) ∧ ¬ SameContent present trueOf := by
  refine ⟨fun _ => True, fun x => x = true, fun _ => trivial, ?_⟩
  intro same
  have h : false = true := (same false).mp trivial
  exact Bool.noConfusion h

/-! GW 20，116–117，§77。笛卡尔从无证明的开端继续发展认识；现代
立场却可能把有限方法的限制变成停留于抽象信仰。裸的确信形状不能选择
两个相反内容，复用上一节的结果。 -/
theorem abstract_assurance_adds_no_determination :
    ∃ assurance : Bool → Unit, ¬ Expressible assurance id := by
  refine ⟨fun _ => (), ?_⟩
  exact moreThanShape (x := false) (y := true) rfl Bool.false_ne_true

/-! GW 20，117，§77。拒绝一种有限方法，并不自动给出另一种认识方法。
这里让两种候选方法具有同一“已拒绝”标记而给出不同结论；从该标记
无法恢复哪一种方法被采用。 -/
def RejectedShape (_ : Bool) : Unit := ()

theorem rejection_does_not_supply_an_alternative :
    ¬ Expressible RejectedShape id := by
  exact moreThanShape (x := false) (y := true) rfl Bool.false_ne_true

/-! GW 20，117–118，§78。内容当前直接可用与它经由形成史取得并非
两个互不相容的来源。只要有一个两者兼具的实例，排斥论便失败；这里
明确沿用 §§64–67 已经证明的结构。 -/
theorem immediacy_and_mediation_need_not_be_independent {X : Type}
    {immediate mediated : X → Prop}
    (case : ∃ x, immediate x ∧ mediated x) :
    ¬ Excludes immediate mediated :=
  presentAndAcquired case

/-! GW 20，118，§78。把一切预设逐项怀疑可以作为外在导论；文本改以
自由的纯思决断进入科学。该决断只撤去既有取值，还没有产生后续内容。
两个相反的后续同样符合“没有预给取值”。 -/
def PresuppositionFree (_ : Bool) : Unit := ()

theorem pure_decision_does_not_fix_later_content :
    ¬ Expressible PresuppositionFree id := by
  exact moreThanShape (x := false) (y := true) rfl Bool.false_ne_true

/-! GW 20，118–119，§§79–81。知性固定一项规定；辩证环节是这项有限
规定自身转到反面，而不是从外部任意换值。布尔反转只检验“无固定点且
二次回返”的形式，不能充当所有有限规定的实质论证。 -/
def ImmanentNegation (turn : Bool → Bool) : Prop :=
  (∀ x, turn x ≠ x) ∧ (∀ x, turn (turn x) = x)

theorem bool_dialectic_is_immanent :
    ImmanentNegation Bool.not := by
  constructor <;> intro x <;> cases x <;> decide

inductive LogicalSide where | abstract | dialectical | speculative deriving DecidableEq
def determinateResult (x : Bool) : Bool × Bool := (x,!x)
def sideIn (f : Bool → Bool × Bool) (x : Bool) : LogicalSide → Prop
  | .abstract => (f x).1 = x
  | .dialectical => (f x).2 ≠ x
  | .speculative => ∀ y, f y = f x → y = x
def sidePresent := sideIn determinateResult

theorem three_sides_belong_to_each_logical_instance (state : Bool) :
    sidePresent state .abstract ∧
    sidePresent state .dialectical ∧
    sidePresent state .speculative := by
  refine ⟨rfl, ?_, fun _ e => congrArg Prod.fst e⟩
  intro h; cases state <;> cases h

/-! GW 20，118–120，§§79–82。三种检验分别看一条记录的原规定、它的
对向项、合在一起是否保留了足以辨认起点的规定。逐项读回尚未说明
规定如何扬弃自身，也不把两项并列本身称为思辨统一。 -/

theorem speculative_result_retains_its_determination (x : Bool) :
    (determinateResult x).1 = x ∧
    (determinateResult x).2 = !x := by
  exact ⟨rfl,rfl⟩

/-! §82 附释。普通知性逻辑可由完整记录删去辩证与肯定结果而取得；
给定此处的反转规则可由首项重建全对。若记录未受限制，首项才不够。 -/
def understandingOnly (x : Bool) : Bool := (determinateResult x).1

theorem understanding_is_a_projection (x : Bool) :
    understandingOnly x = x := rfl

end PhilosophyLean.HegelEncyclopedia.LogicEntry

namespace PhilosophyLean.HegelLogic.Quantum

open PhilosophyLean.HegelLogic
open PhilosophyLean.HegelLogic.PureQuantity
open PhilosophyLean.HegelLogic.ReturnAndLimit
open PhilosophyLean.HegelLogic.OneAndMany

/-! GW 11，1812 年《存在论》第二篇第二章。A 数，124–131 页。
承接第123页的包举与越界。沿用前章逐次二分的例子，检查同一条
界限怎样既包举一个整体又由界内的诸一给出。二分、每一层等分、
按有限次出现计数都是解释中的选择。计数的唯一性须容许重排、
换代表以及更换分割过程，因而要比较任意两张合格的清单。 -/

variable {X D : Type}

def cell (x : Trace) (n : Nat) (y : Trace) := record n y = record n x

/-- GW 11，123–124。任意一步之后都能立一条分界。它可包举多个
延续；给出这条分界的全部有向关系能复原其界内。撤去这一步则连
何者在界内也不能判定。检验的是已立的界，不从中推出必须立界。 -/
theorem determinedCut (x : Trace) (n : Nat) :
    (∃ u v, u ≠ x ∧ cell x (n+1) u ∧ Limit (cell x (n+1)) x v ∧
      record n u = record n v) ∧
    (∀ p, (∀ a b, Limit (cell x (n+1)) a b ↔ Limit p a b) ↔
      SameContent (cell x (n+1)) p) ∧
    ¬ ∃ q : {d : List Bool // ∃ z, record n z = d} → Prop,
      ∀ z, q (achieved (record n) z) = cell x (n+1) z := by
  have h := enclosingOne x n
  obtain ⟨_,v,_,_,cut,_⟩ := enclosingOne x n
  exact ⟨h,fun _ => boundaryRecovers (b := v) cut,
    fun q => Nat.not_succ_le_self n ((boundaryExactly x (n+1) n).mp q)⟩

/-- GW 11，124 行14–30。任一分支都能在内部再分，且同一层的各支都
符合这个要求。连同“允许在内部续分”也不能从中选出特定的一支。 -/
theorem noPrivilegedCut (x : Trace) (n : Nat) :
    (∀ a, ∃ b, b ≠ a ∧ cell a (n+1) b) ∧
    (∃ y, cell x n y ∧ (∀ z, ¬ (cell x (n+1) z ∧ cell y (n+1) z)) ∧
      ∀ z, cell x n z ↔ cell x (n+1) z ∨ cell y (n+1) z) := by
  obtain ⟨y,ne,split,more⟩ := twoAspects x n
  exact ⟨more,y,(split y).mpr (.inr rfl),
    fun _ h => ne (h.1.symm.trans h.2),split⟩

/- 第125页的 Einheit 按各支同作一份来读，尚待决定以何层为单位。
同一层的不同记录各取一个代表。hits 检查一条延续所归的单位在清单中
出现几次，数的是同记录的代表，不是这条延续自身出现几次。 -/
def mark (x : Trace) (n : Nat) (z : Trace) : Nat :=
  if record n z = record n x then 1 else 0

def hits (m : Nat) (z : Trace) : List Trace → Nat
  | [] => 0
  | a :: as => mark a m z + hits m z as

def covers (x : Trace) (n m : Nat) (xs : List Trace) :=
  ∀ z, hits m z xs = mark x n z

theorem joinHits (m : Nat) (z : Trace) (xs ys : List Trace) :
    hits m z (xs ++ ys) = hits m z xs + hits m z ys := by
  induction xs with
  | nil => simp [hits]
  | cons x xs ih => simp [hits,ih,Nat.add_assoc]

/-- GW 11，125 行1–26。包举的一支分成另外两支，界内每条延续恰属
其中之一，界外者两支均不取。由此只在各支互不重叠时相加。 -/
theorem splitMark (x : Trace) (n : Nat) :
    ∃ y, ∀ z, mark x (n+1) z + mark y (n+1) z = mark x n z := by
  obtain ⟨y,_,disjoint,split⟩ := (noPrivilegedCut x n).2
  refine ⟨y,fun z => ?_⟩
  unfold cell at disjoint split
  unfold mark
  by_cases hx : record (n+1) z = record (n+1) x
  · have hy := fun h => disjoint z ⟨hx,h⟩
    rw [if_pos hx,if_neg hy,if_pos ((split z).mpr (.inl hx))]
  by_cases hy : record (n+1) z = record (n+1) y
  · rw [if_neg hx,if_pos hy,if_pos ((split z).mpr (.inr hy))]
  have no := fun h => ((split z).mp h).elim hx hy
  rw [if_neg hx,if_neg hy,if_neg no]

/-- GW 11，125 行27 至 126 行20。固定原界与等分深度。给出一张
无重复亦无遗漏的清单，证明二分了 k 层以后，它有 2^k 项。 -/
theorem divisionCount (x : Trace) (n k : Nat) :
    ∃ xs, covers x n (n+k) xs ∧ xs.length = 2^k := by
  induction k generalizing x n with
  | zero => exact ⟨[x],fun _ => rfl,rfl⟩
  | succ k ih =>
    obtain ⟨y,law⟩ := splitMark x n
    obtain ⟨a,ha,la⟩ := ih x (n+1)
    obtain ⟨b,hb,lb⟩ := ih y (n+1)
    rw [show n + k.succ = (n+1)+k from Nat.add_right_comm n k 1]
    refine ⟨a ++ b,fun z => ?_,?_⟩
    · rw [joinHits,ha z,hb z,law z]
    · rw [List.length_append,la,lb,Nat.pow_succ,Nat.mul_two]

/-- 交换两次计数的先后次序。先按第一张清单查第二张，再倒过来查。
两张表即使都不合格，重合的有序对总数也相同。 -/
def matchCount (m : Nat) (ys : List Trace) : List Trace → Nat
  | [] => 0
  | a :: as => hits m a ys + matchCount m ys as

theorem exchangeCount (m : Nat) (xs ys : List Trace) :
    matchCount m ys xs = matchCount m xs ys := by
  have empty : ∀ as', matchCount m [] as' = 0 := by
    intro as'
    induction as' with
    | nil => rfl
    | cons _ _ ih => simp [matchCount,hits,ih]
  have step : ∀ a as' bs, matchCount m (a :: as') bs =
      hits m a bs + matchCount m as' bs := by
    intro a as' bs
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      have symm : mark a m b = mark b m a := by
        unfold mark
        by_cases e : record m b = record m a
        · rw [if_pos e,if_pos e.symm]
        · rw [if_neg e,if_neg (Ne.symm e)]
      rw [matchCount,hits,ih,matchCount,hits,symm]
      omega
  induction xs with
  | nil => exact (empty ys).symm
  | cons a as' ih => rw [matchCount,step,ih]

/-- GW 11，126 行8–26。原有分界与每份所取的层次一起，已能决定
数目。没有给各份编定次序，也没有指定哪条延续才配代表它。 -/
theorem countUnique {x : Trace} {n m : Nat} {xs ys : List Trace}
    (a : covers x n m xs) (b : covers x n m ys) : xs.length = ys.length := by
  have once : ∀ vs ws, covers x n m vs → covers x n m ws →
      matchCount m ws vs = vs.length := by
    intro vs ws hv hw
    have mem : ∀ us z, z ∈ us → 0 < hits m z us := by
      intro us z hz
      induction hz with
      | head => simp [hits,mark]; omega
      | tail _ _ ih => rw [hits]; omega
    have every : ∀ z, z ∈ vs → hits m z ws = 1 := by
      intro z hz
      have pos := mem vs z hz
      rw [hv z] at pos
      rw [hw z]
      unfold mark at pos ⊢
      split at pos <;> simp_all
    clear hv
    induction vs with
    | nil => rfl
    | cons a vs ih =>
      rw [matchCount,every a (.head _),ih (fun _ h => every _ (.tail _ h))]
      simp [Nat.add_comm]
  exact (once xs ys a b).symm.trans ((exchangeCount m xs ys).trans (once ys xs b a))

/-- GW 11，125–126。若一个单位还横跨原界，任何由这类单位构成的
清单都无法恰好给出原界。反向由逐级二分构造。 -/
theorem countCriterion (x : Trace) (n m : Nat) :
    (∃ xs, covers x n m xs) ↔ n ≤ m := by
  constructor
  · rintro ⟨xs,ok⟩
    apply (boundaryExactly x n m).mp
    refine ⟨fun d => (xs.foldr (fun a t => (if d.val = record m a then 1 else 0) + t)
      (0 : Nat)) = 1,fun z => ?_⟩
    have val : xs.foldr (fun a t => (if record m z = record m a then 1 else 0) + t)
        (0 : Nat) = hits m z xs := by
      clear ok
      induction xs with
      | nil => rfl
      | cons _ _ ih => simp only [List.foldr,ih,hits,mark]
    change (_ = 1) = (record n z = record n x)
    simp only [achieved,val,ok z,mark]
    split <;> simp_all
  · intro le
    obtain ⟨k,rfl⟩ := Nat.le.dest le
    obtain ⟨xs,h,_⟩ := divisionCount x n k
    exact ⟨xs,h⟩

/-- GW 11，126–127。同一界限给出不同层的数目。沿用正比一节的
测量做法，旧单位换成新单位的两份时总量相同。选定某一层另需根据。 -/
theorem differentUnits (x : Trace) (n k u : Nat) :
    ∃ xs ys, covers x n (n+k) xs ∧ covers x n (n+(k+1)) ys ∧
      xs.length < ys.length ∧ measured (u+u) xs.length = measured u ys.length := by
  obtain ⟨xs,h,a⟩ := divisionCount x n k
  obtain ⟨ys,g,b⟩ := divisionCount x n (k+1)
  refine ⟨xs,ys,h,g,?_,?_⟩
  · rw [a,b,Nat.pow_succ,Nat.mul_two]
    exact Nat.lt_add_of_pos_right (Nat.two_pow_pos k)
  · rw [a,b,Nat.pow_succ,Nat.mul_two,sameUnit]
    exact Nat.add_mul _ _ _

/- GW 11，127 行24 至 128 行20，附注一。只保留一组距离间的等同
关系，把测得的数值另记。这里不假设空间由点合成，也不作圆的定义。 -/
def comparisons (d : X → Nat) (x y : X) := d x = d y

theorem sameComparisons (d : X → Nat) :
    ∀ e : X → Nat, (∀ x y, comparisons d x y ↔ comparisons e x y) ↔
      (∃ f : {u : Nat // ∃ x, d x = u} → Nat, ∀ x, f (achieved d x) = e x) ∧
      (∃ g : {u : Nat // ∃ x, e x = u} → Nat, ∀ x, g (achieved e x) = d x) := by
  intro e
  rw [reflectedRule,reflectedRule]
  constructor
  · intro agree
    exact ⟨fun ⟨a,b,h,ne⟩ => ne ((agree a b).mp h),
      fun ⟨a,b,h,ne⟩ => ne ((agree a b).mpr h)⟩
  · rintro ⟨left,right⟩ a b
    exact ⟨fun h => Classical.byContradiction (fun k => left ⟨a,b,h,k⟩),
      fun h => Classical.byContradiction (fun k => right ⟨a,b,h,k⟩)⟩

/-- 保留距离的全部相等和大小比较，甚至同时保留可加性，也可改变
每个非零读数。原文所举圆周等距只要求第一种比较。 -/
theorem comparisonsWithoutMeasure (d : X → Nat) :
    ∃ e : X → Nat,
      (∀ x y, comparisons d x y ↔ comparisons e x y) ∧
      (∀ x y, d x < d y ↔ e x < e y) ∧
      (∀ x y z, d z = d x + d y ↔ e z = e x + e y) ∧
      ∀ x, 0 < d x → d x ≠ e x := by
  refine ⟨fun x => measured 2 (d x),?_,?_,?_,?_⟩
  · exact fun _ _ => ⟨congrArg (measured 2),Nat.mul_left_cancel (by decide : 0 < 2)⟩
  · exact fun _ _ => ⟨fun lt => Nat.mul_lt_mul_of_pos_left lt (by decide),
      Nat.lt_of_mul_lt_mul_left⟩
  · intro x y z
    rw [← sameUnit]
    exact ⟨congrArg (measured 2),Nat.mul_left_cancel (by decide : 0 < 2)⟩
  · intro x pos
    change d x ≠ 2 * d x
    rw [Nat.two_mul]
    exact Nat.ne_of_lt (Nat.lt_add_of_pos_right pos)

/-- GW 11，128 行21 至 129 行17。任意选定的一对大于二的数，
可以相加也可相乘，两种规则都对称，都严格保序，却处处给出不同的值。
这检验选什么运算，不能推出一旦选定运算，结果也任意。 -/
theorem operationNotFixed :
    ∃ f g : Nat → Nat → Nat,
      (∀ x y, f x y = f y x ∧ g x y = g y x) ∧
      (∀ x y z, y < z → f x y < f x z ∧ g x y < g x z) ∧
      ∀ x y, f x y ≠ g x y := by
  refine ⟨fun x y => (x+3)+(y+3),fun x y => (x+3)*(y+3),
    fun _ _ => ⟨Nat.add_comm _ _,Nat.mul_comm _ _⟩,?_,?_⟩
  · intro x y z lt
    refine ⟨Nat.add_lt_add_left (Nat.add_lt_add_right lt 3) _,
      Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right lt 3) (by omega)⟩
  · intro x y
    change x + 3 + (y + 3) ≠ (x + 3) * (y + 3)
    rw [Nat.add_mul,Nat.mul_add x]
    have nonneg := Nat.zero_le (x * y)
    omega

/-- GW 11，129 行18 至 130 行24。用一个数记一次思想规定。只要
两个规定同号，连这两者对某项的关系都可能丢失。反向给定足以区分
各规定的记号，任一已知关系都可照搬；记号仍未指定该用哪种关系。 -/
theorem preserveRelations (code : X → Nat) :
    (∀ rel : X → X → Prop, ∃ r : Nat → Nat → Prop, ∀ a b,
      r (code a) (code b) ↔ rel a b) ↔
    ∀ a b, code a = code b → a = b := by
  constructor
  · intro all a b same
    obtain ⟨r,h⟩ := all Eq
    exact (h a b).mp (same ▸ ((h a a).mpr rfl) : r (code a) (code b))
  · intro inj rel
    refine ⟨fun i j => ∃ a b, code a = i ∧ code b = j ∧ rel a b,fun a b => ⟨?_,?_⟩⟩
    · rintro ⟨c,d,h,k,r⟩
      exact (inj c a h) ▸ (inj d b k) ▸ r
    · exact fun h => ⟨a,b,rfl,rfl,h⟩

/-- GW 11，130 行14–18。以固定数值相等解释“一是三”会失败。
若改作合并与展开，三个位置同属一个整体，但合并后只给这个整体，
不能复原原先选的是哪一项。这样的合并规则仍不是一自身的运动。 -/
theorem threeAsOne (unit : D) :
    (1 : Nat) ≠ 3 ∧ (∀ i j, Copies unit 3 i = Copies unit 3 j) ∧
    ¬ ∃ read : D → Fin 3, ∀ i, read (Copies unit 3 i) = i := by
  refine ⟨by decide,fun _ _ => rfl,?_⟩
  rintro ⟨read,ok⟩
  exact (by decide : (0 : Fin 3) ≠ 1) ((ok 0).symm.trans (ok 1))

/-- GW 11，130 行25 至 131 行14。对任意符号材料，若合并记录的
读数可相加，且每个单项同读为 u，则读数必为 u 乘项数。逐次加 u
的程序可实现它。只说明这套规定能机械地执行。 -/
def repeatUnit (u : Nat) : List X → Nat
  | [] => 0
  | _ :: xs => u + repeatUnit u xs

theorem repeatedCounting (u : Nat) (v : List X → Nat)
    (append : ∀ a b, v (a ++ b) = v a + v b)
    (each : ∀ x, v [x] = u) (xs : List X) :
    v xs = repeatUnit u xs ∧ repeatUnit u xs = measured u xs.length := by
  induction xs with
  | nil =>
    have e : v [] = v [] + v [] := append [] []
    exact ⟨show v [] = 0 by omega,(Nat.mul_zero u).symm⟩
  | cons x xs ih =>
    have e : v (x :: xs) = v [x] + v xs := append [x] xs
    rw [e,each,ih.1,repeatUnit,ih.2,List.length_cons,Nat.succ_eq_add_one,sameUnit]
    exact ⟨rfl,by unfold measured; rw [Nat.mul_one,Nat.add_comm]⟩

/- B 广延定量与强度定量，131–139 页。对有限清单取数即略去各项的
相互外在。若还保留层次与原界，这个读数与清单的选法无关。 -/
theorem extensiveReading {x : Trace} {n k : Nat} {xs : List Trace}
    (ok : covers x n (n+k) xs) (u : Nat) (v : List Trace → Nat)
    (append : ∀ a b, v (a ++ b) = v a + v b)
    (each : ∀ z, v [z] = u) : v xs = measured u (2^k) := by
  obtain ⟨ys,hy,ly⟩ := divisionCount x n k
  obtain ⟨a,b⟩ := repeatedCounting u v append each xs
  rw [a,b,countUnique ok hy,ly]

/-- GW 11，132 行14–39。只让清单中每项归到同一单位，任何非空清单
便给出同样的“有此单位”。取单一数值仍要保留多的规定。 -/
theorem presenceLosesCount (u : Nat) (pos : 0 < u) (x : X) :
    ∃ xs ys : List X, (∀ z, z ∈ xs ↔ z ∈ ys) ∧
      repeatUnit u xs ≠ repeatUnit u ys := by
  refine ⟨[x],[x,x],fun z => by simp,?_⟩
  simp only [repeatUnit,Nat.add_zero]
  exact Nat.ne_of_lt (Nat.lt_add_of_pos_right pos)

/- GW 11，133–136。先按有首项、无跳号的离散标尺读“第十、第二十”。
index d 是 d 之前的项数，刻度从一开始。这里只读取顺序；不把低于
本度的诸度解释为它的组成部分。 -/
def scale (lt : X → X → Prop) (index : X → Nat) :=
  (∀ d e, lt d e ↔ index d < index e) ∧ ∀ i, ∃ d, index d = i

/-- 标尺允许同级有多个对象。在同一严格比较关系下，只要两种编排都
逐级无缺，单凭顺序便可逐项证明刻度相同。 -/
theorem rankUnique {lt : X → X → Prop} {i j : X → Nat}
    (a : scale lt i) (b : scale lt j) : ∀ d, i d = j d := by
  have lower : ∀ r s : X → Nat, scale lt r → scale lt s → ∀ d, r d ≤ s d := by
    intro r s hr hs
    suffices aux : ∀ k d, r d = k → k ≤ s d from fun d => aux (r d) d rfl
    intro k
    induction k with
    | zero => exact fun _ _ => Nat.zero_le _
    | succ k ih =>
      intro d e
      obtain ⟨c,h⟩ := hr.2 k
      have lt' : r c < r d := by rw [h,e]; exact Nat.lt_succ_self _
      exact Nat.lt_of_le_of_lt (ih c h) ((hs.1 c d).mp ((hr.1 c d).mpr lt'))
  exact fun d => Nat.le_antisymm (lower i j a b d) (lower j i b a d)

/-- GW 11，133 行1–7、134 行35 至 135 行10。名次给出同一数；
若把所有较低级及本级的读数逐项相加，越过第一度就会多算。 -/
def totalRanks : Nat → Nat
  | 0 => 0
  | n+1 => totalRanks n + (n+1)

theorem degreeNotSum {lt : X → X → Prop} {i j : X → Nat}
    (a : scale lt i) (b : scale lt j) (d : X) (above : 0 < i d) :
    i d + 1 = j d + 1 ∧ j d + 1 < totalRanks (i d + 1) := by
  rw [← rankUnique a b d,totalRanks]
  refine ⟨rfl,Nat.lt_add_of_pos_left ?_⟩
  cases e : i d with
  | zero => exact (Nat.ne_of_lt above e.symm).elim
  | succ n => rw [totalRanks]; omega

/-- GW 11，134 行1–15。相同的比较关系可以容许整体平移。要从比较
中读出绝对数值，上一条的逐级无缺（包括第一项）不可无条件删除。 -/
theorem displacedScale (i : X → Nat) (k : Nat) (pos : 0 < k) :
    ∃ j : X → Nat, (∀ d e, i d < i e ↔ j d < j e) ∧
      (∀ d, i d ≠ j d) ∧ ¬ ∃ d, j d = 0 := by
  refine ⟨fun d => i d + k,fun _ _ => ?_,fun _ => ?_,?_⟩
  · dsimp only; omega
  · dsimp only; omega
  · rintro ⟨d,h⟩
    dsimp only at h
    omega

/-- GW 11，134 行1–15。若有两个严格相异的度，且任两度之间还能
插入一度，则任何把严格次序保留为自然数大小的刻度都不可能。
这是对“流动”的一种弱检验，稠密性自身还不是连续性。 -/
theorem noDiscreteScale (lt : X → X → Prop) (somePair : ∃ d e, lt d e)
    (between : ∀ d e, lt d e → ∃ c, lt d c ∧ lt c e) :
    ¬ ∃ i : X → Nat, ∀ d e, lt d e → i d < i e := by
  rintro ⟨i,strict⟩
  obtain ⟨d,e,rel⟩ := somePair
  have rise : ∀ n, ∃ c, lt c e ∧ n ≤ i c := by
    intro n
    induction n with
    | zero => exact ⟨d,rel,Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨c,h,le⟩ := ih
      obtain ⟨u,k,l⟩ := between c e h
      exact ⟨u,l,Nat.lt_of_le_of_lt le (strict c u k)⟩
  obtain ⟨c,r,le⟩ := rise (i e)
  exact Nat.not_lt_of_ge le (strict c e r)

/-- GW 11，134 行16 至 136 行30。若一个广延读数对每个正整数都有
实例，比较依此读数而定，那么该读数就是任一无缺标尺的名次。
把两种表示联系起来的比较条件明列为前提。 -/
theorem twoForms (many : X → Nat) (lt : X → X → Prop) (i : X → Nat)
    (positive : ∀ d, 0 < many d) (full : ∀ n, ∃ d, many d = n+1)
    (ordered : ∀ d e, lt d e ↔ many d < many e) (s : scale lt i) :
    ∀ d, many d = i d + 1 := by
  have t : scale lt (fun d => many d - 1) := by
    constructor
    · intro d e
      dsimp only
      rw [ordered]
      have hd := positive d
      have he := positive e
      omega
    · intro n
      obtain ⟨d,h⟩ := full n
      exact ⟨d,by dsimp only; rw [h]; rfl⟩
  intro d
  rw [← rankUnique t s d]
  exact (Nat.sub_add_cancel (positive d)).symm

/-- GW 11，135 行29 至 136 行19。即便两种量相互确定，数值本身
也未决定把材料解释作独立部分还是力的表现。用两种标志保留这项分歧。
相同的量有两种说明，不代表两种说明都真。 -/
theorem missingExplanation (d : X → Nat) (x : X) :
    ∃ e : X × Bool → Nat,
      (∀ a b, comparisons (fun z => d z.1) a b ↔ comparisons e a b) ∧
      ¬ ∃ recover : Nat → Nat → Bool, ∀ z : X × Bool, recover (d z.1) (e z) = z.2 := by
  obtain ⟨w,h,_⟩ := comparisonsWithoutMeasure d
  refine ⟨fun z => w z.1,fun a b => h _ _,?_⟩
  rintro ⟨read,ok⟩
  exact Bool.false_ne_true ((ok (x,false)).symm.trans (ok (x,true)))

/-- GW 11，136 行31 至 137 行24。弧的度数可按同单位相加。若
强度标尺改换零点，所有比较均不动，普通加法却不再保持。这里
只检验一种额外推论，不把黑格尔举的物理例子一概当作可加量。 -/
theorem offsetAndAddition (unit offset : Nat) (pos : 0 < offset) :
    ∃ v : Nat → Nat, (∀ a b, measured unit a < measured unit b ↔ v a < v b) ∧
      ∀ a b, measured unit (a+b) = measured unit a + measured unit b ∧
        v (a+b) ≠ v a + v b := by
  refine ⟨fun a => measured unit a + offset,?_,?_⟩
  · intro a b
    dsimp only
    omega
  · intro a b
    dsimp only
    rw [sameUnit]
    omega

/-- GW 11，137 行4–28。若强度一变，外在指示量必变，则在有实例的
读数上可反求强度。这容许指示量减小；也没有保证同强度处必同读数。
反向再加一项条件才是双向对应。 -/
theorem readIndicator (degree extent : X → Nat) :
    (∃ read : {e : Nat // ∃ x, extent x = e} → Nat,
      ∀ x, read (achieved extent x) = degree x) ↔
    ∀ x y, degree x < degree y → extent x ≠ extent y := by
  rw [reflectedRule]
  constructor
  · exact fun no x y h eq => no ⟨x,y,eq,Nat.ne_of_lt h⟩
  · rintro diff ⟨x,y,same,ne⟩
    rcases Nat.lt_trichotomy (degree x) (degree y) with lt|eq|gt
    · exact diff x y lt same
    · exact ne eq
    · exact diff y x gt same.symm

/-- GW 11，137 行29 至 138 行26。把“必须改变”试读成所有相容的
展开都得改变。同一标尺每处都有更高一级，各级也能由全部较低者区别开来。
即便每处都容许升高，仍有始终不变的展开。 -/
theorem dependenceAndChange :
    ∃ R : Nat → Nat → Prop,
      (∀ n m : Nat, (∀ k, k < n ↔ k < m) ↔ n = m) ∧
      (∀ n, ∃ m, n < m ∧ R n m) ∧
      (∀ n, ∃ path : Nat → Nat, path 0 = n ∧
        (∀ k, R (path k) (path (k+1))) ∧ ∀ k, path k = n) := by
  refine ⟨fun n m => m = n ∨ m = n+1,?_,fun n => ⟨n+1,Nat.lt_succ_self _,Or.inr rfl⟩,
    fun n => ⟨fun _ => n,rfl,fun _ => Or.inl rfl,fun _ => rfl⟩⟩
  intro n m
  constructor
  · intro all
    exact Nat.le_antisymm (Nat.le_of_not_lt (fun lt => Nat.lt_irrefl m ((all m).mp lt)))
      (Nat.le_of_not_lt (fun lt => Nat.lt_irrefl n ((all n).mpr lt)))
  · rintro rfl _
    exact Iff.rfl

/-- GW 11，94、138 行27 至 139 行6。把每次实际转移都变为另一定量
写作不等，仍可在两个数之间来回。若另要求越出先前达到的一切界限，
这种变化便不足。 -/
theorem alternatingLimits :
    ∃ f : Nat → Nat, (∀ n, f n ≠ f (n+1)) ∧
      (∀ n, f (n+2) = f n) ∧ (∀ n, f n ≤ 2) := by
  refine ⟨fun n => n % 2 + 1,?_,?_,?_⟩ <;> intro n <;> dsimp only <;> omega

/- C 量的无限，139–153 页。沿用第79–85页交替的两步记录。布尔值
仅指界与彼岸两种地位，不是两类数。每次返回得到不同数是本例的附加
规定。将它同“超出所有已给定的界”以及“有一个超出所有界的量”区分。 -/
theorem furtherAndFinal (n : Nat) :
    (∀ bound, ∃ k, bound < (walk (2*k) (n,false)).1 ∧
      (walk (2*k) (n,false)).2 = false) ∧
    ¬ ∃ k, ∀ bound, bound < (walk (2*k) (n,false)).1 := by
  constructor
  · intro b
    refine ⟨b+1,?_⟩
    rw [(endlessNewBounds n (b+1) false).1]
    exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self b) (Nat.le_add_left _ _),rfl⟩
  · rintro ⟨k,all⟩
    exact Nat.lt_irrefl _ (all _)

/-- GW 11，139 行30 至 141 行15。只要两步回来仍认作同样的定量形式，
哪怕用任意别的标志，彼岸也只能是另一种反复出现的地位。若要求单步
也不改变，连这一对分别都不能保持。 -/
theorem twoRoles (v : Nat × Bool → D)
    (same : ∀ p, v (advance (advance p)) = v p) :
    (∀ n k, v (walk (2*k+1) (n,false)) = v (0,true) ∧
      v (walk (2*k+2) (n,false)) = v (0,false)) ∧
    ((∀ p, v (advance p) = v p) ↔ v (0,true) = v (0,false)) := by
  have all := (whatReturns v).1.mp same
  constructor
  · intro n k
    rw [(endlessNewBounds n k false).2,← Nat.mul_succ,(endlessNewBounds n (k+1) false).1]
    exact ⟨all _ _,all _ _⟩
  · rw [(whatReturns v).2]
    constructor
    · exact fun h => h (0,true)
    · rintro eq ⟨n,b⟩
      cases b
      · exact all _ _
      · exact (all _ _).trans eq

/-- GW 11，141 行16 至 142 行10。用正分数 p/q 表示普通的有限比值。
任一给定值同时有更小与更大者。放大、缩小的每一项都仍是有定分母的比值，
此处未讨论后来数学中另定义的无穷小。 -/
def below (x y : Nat × Nat) := x.1 * y.2 < y.1 * x.2

def proper (x : Nat × Nat) := 0 < x.1 ∧ 0 < x.2

theorem neitherExtreme (x : Nat × Nat) (ok : proper x) :
    ∃ a b, proper a ∧ proper b ∧ below a x ∧ below x b := by
  exact ⟨(x.1,x.2+1),(x.1+1,x.2),⟨ok.1,Nat.succ_pos _⟩,⟨Nat.succ_pos _,ok.2⟩,
    Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) ok.1,
    Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) ok.2⟩

/-- “大些就离无限近些”的争点。若“尚有彼岸”是与有限值有别的
判定，两数无论相差多远都同属有限。与此同时，对于任何已给出的正比值，
1/(n+1) 终将比它小。这个检验明确区分有彼岸与作极限比较。 -/
theorem everSmaller :
    (∀ n, ∃ a, proper a ∧ below a (1,n+1)) ∧
    ∀ b, proper b → ∃ N, ∀ n, N ≤ n → below (1,n+1) b := by
  constructor
  · intro n
    obtain ⟨a,_,pa,_,lt,_⟩ := neitherExtreme (1,n+1) ⟨Nat.zero_lt_one,Nat.succ_pos _⟩
    exact ⟨a,pa,lt⟩
  · intro b pb
    refine ⟨b.2,fun n le => ?_⟩
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ pb.1)
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le le) pb.1)

/- GW 11，142 行11 至 147 行6，附注一。第142–144页引康德时，
对读《实践理性批判》1788 年第288–290页及《纯粹理性批判》A613。
对读范围只及项目中的相应文字。哈勒诗及费希特部分按本卷转述。 -/

/-- 第143–144页区分逐次放大与比例规律。两列数各自都不断增大，
本次与上次相比，既可维持一个比例，也可使之每次都变。 -/
def sameRatio (x y : Nat × Nat) := x.1 * y.2 = y.1 * x.2

theorem growthWithoutLaw :
    ∃ a b c : Nat → Nat,
      (∀ n, a n < a (n+1) ∧ b n < b (n+1) ∧ c n < c (n+1)) ∧
      (∀ n m, sameRatio (b n,a n) (b m,a m)) ∧
      (∀ n, ¬ sameRatio (c n,a n) (c (n+1),a (n+1))) := by
  refine ⟨fun n => n+1,fun n => 2*(n+1),fun n => (n+1)+1,?_,?_,?_⟩
  · intro n; dsimp only; omega
  · intro n m
    exact Nat.mul_right_comm 2 (n+1) (m+1)
  · intro n
    change (n+1+1)*(n+1+1) ≠ (n+1+1+1)*(n+1)
    rw [Nat.add_mul (n+1) 1,Nat.add_mul (n+1+1) 1,Nat.mul_comm (n+1) (n+1+1)]
    omega

/-- 第144–145页。设逐项满足的要求由有限步记下。可以每项终有
满足之日、此后始终保持，却从无一步同时满足所有要求。反向若按整个
序列作判断，不应偷加必须由某一步见证的要求。这个例子不把道德法则
化为可分的若干条，也没有证明康德的理智直观。 -/
theorem wholeAndMoment :
    ∃ done : Nat → Nat → Prop,
      (∀ k, ∃ n, ∀ m, n ≤ m → done m k) ∧
      (∀ n, ∃ k, ¬ done n k ∧ done (n+1) k) ∧
      ¬ ∃ n, ∀ k, done n k := by
  exact ⟨fun n k => k ≤ n,fun k => ⟨k,fun _ h => h⟩,
    fun n => ⟨n+1,Nat.not_succ_le_self _,Nat.le_refl _⟩,
    fun ⟨n,h⟩ => Nat.not_succ_le_self _ (h (n+1))⟩

/-- 第145–147页。两种成分的总量相同，而且每种都正，单凭总量
仍不能判定哪一成分占优。增加双方总量也无济于事。 -/
theorem oppositeDominance (k : Nat) :
    ∃ a b : Nat × Nat, proper a ∧ proper b ∧ k < a.1 + a.2 ∧
      a.1 + a.2 = b.1 + b.2 ∧ Limit (fun p => p.2 < p.1) a b ∧
      ¬ ∃ decideBySum : Nat → Prop, ∀ p : Nat × Nat, proper p →
        (decideBySum (p.1+p.2) ↔ p.2 < p.1) := by
  have h : 1 < k+2 := by omega
  have no : ¬ k+2 < 1 := Nat.not_lt_of_ge (Nat.le_of_lt h)
  refine ⟨(k+2,1),(1,k+2),⟨Nat.succ_pos _,Nat.zero_lt_one⟩,
    ⟨Nat.zero_lt_one,Nat.succ_pos _⟩,Nat.lt_trans (Nat.lt_succ_self _)
      (Nat.lt_succ_of_lt (Nat.lt_succ_self _)),Nat.add_comm _ _,⟨h,no⟩,?_⟩
  rintro ⟨f,reads⟩
  have left : f (k+2+1) := (reads (k+2,1) ⟨Nat.succ_pos _,Nat.zero_lt_one⟩).mpr h
  rw [Nat.add_comm] at left
  exact no ((reads (1,k+2) ⟨Nat.zero_lt_one,Nat.succ_pos _⟩).mp left)

/- GW 11，147 行7 至 150 行24，附注二。区分第一二律背反中正题的
两段证明、反题的两段证明和康德后来自己的解答。用整数检验现在的
双重位置，有限清单检验相继综合的完成，两者不能靠换名等同。 -/

/-- GW 11，147–149，康德 A426、432。每一给定的现在既是此前一段
的端点，又是以后这一段的起点；连同这一点仍可没有绝对第一项。 -/
theorem relativeNow (now : Int) :
    (∀ t, (t ≤ now ∧ now ≤ t) ↔ t = now) ∧
    (∀ t, t ≤ now ∨ now ≤ t) ∧ (∀ t, ∃ u : Int, u < t ∧ u ≤ now) ∧
    ¬ ∃ t : Int, ∀ u, t ≤ u := by
  refine ⟨fun _ => by omega,fun _ => by omega,?_,?_⟩
  · intro t
    by_cases e : t ≤ now
    · exact ⟨t-1,by omega,by omega⟩
    · exact ⟨now,by omega,by omega⟩
  · rintro ⟨t,h⟩
    have e := h (t-1)
    omega

/-- 把相继综合的完成读成一张已形成的有限清单。若每项都仍有在先项，
严格次序下，任意一张非空清单之外还有一项在它的所有项之前。
这里明设任意两项可比，不从时间相继推到一切条件都按此排列。 -/
theorem earlierOutside (lt : X → X → Prop)
    (trans : ∀ a b c, lt a b → lt b c → lt a c) (off : ∀ x, ¬ lt x x)
    (earlier : ∀ x, ∃ y, lt y x)
    (compare : ∀ x y, lt x y ∨ x = y ∨ lt y x) (x : X) (xs : List X) :
    ∃ y, (∀ z, z ∈ x :: xs → lt y z) ∧ ¬ y ∈ x :: xs := by
  have step : ∀ a : X, ∀ ys : List X, ∃ y, ∀ z, z ∈ a :: ys → lt y z := by
    intro a ys
    induction ys generalizing a with
    | nil =>
      obtain ⟨y,h⟩ := earlier a
      exact ⟨y,fun z hz => by simp at hz; exact hz ▸ h⟩
    | cons b ys ih =>
      rcases compare a b with ab|eq|ba
      · obtain ⟨y,h⟩ := ih a
        refine ⟨y,fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl|rest
        · exact h _ (.head _)
        rcases List.mem_cons.mp rest with rfl|tail
        · exact trans y a _ (h a (.head _)) ab
        · exact h z (.tail _ tail)
      · subst b
        obtain ⟨y,h⟩ := ih a
        exact ⟨y,fun z hz => h z (by simpa using hz)⟩
      · obtain ⟨y,h⟩ := ih b
        refine ⟨y,fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl|rest
        · exact trans y b _ (h b (.head _)) ba
        · exact h z rest
  obtain ⟨y,h⟩ := step x xs
  exact ⟨y,h,fun mem => off y (h y mem)⟩

/-- GW 11，147 行28 至 148 行7。若过去作为已过，必须能用这类
清单穷尽，则必有一项无先行项。关键就在怎样理解“已过”。 -/
theorem synthesisNeedsFirst (lt : X → X → Prop)
    (trans : ∀ a b c, lt a b → lt b c → lt a c) (off : ∀ x, ¬ lt x x)
    (compare : ∀ x y, lt x y ∨ x = y ∨ lt y x) (x : X)
    (complete : ∃ xs : List X, ∀ y, lt y x → y ∈ xs) :
    ∃ first, ¬ ∃ y, lt y first := by
  obtain ⟨xs,all⟩ := complete
  apply Classical.byContradiction
  intro no
  have earlier : ∀ z, ∃ y, lt y z := fun z => Classical.byContradiction (fun h => no ⟨z,h⟩)
  obtain ⟨y,h,out⟩ := earlierOutside lt trans off earlier compare x xs
  exact out (.tail x (all y (h x (.head _))))

/-- GW 11，148 行1–7，康德 A426、428、432。所有部分同时在场
本身没有给出一张穷尽全体的清单。沿用上条的严格次序检验。这里
的次序只表示综合的可能顺序，不能拿来解释空间方向。 -/
theorem coexistWithoutList :
    ∃ present : Nat → Prop, (∀ z, present z) ∧
      ¬ ∃ xs : List Nat, ∀ z, present z → z ∈ xs := by
  refine ⟨fun _ => True,fun _ => trivial,?_⟩
  rintro ⟨xs,h⟩
  obtain ⟨y,_,outside⟩ := earlierOutside (fun a b : Nat => b < a)
    (fun _ _ _ ab bc => Nat.lt_trans bc ab) Nat.lt_irrefl
    (fun z => ⟨z+1,Nat.lt_succ_self _⟩)
    (fun a b => by dsimp only; omega) 0 xs
  exact outside (.tail _ (h y trivial))

/-- GW 11，149 行8–33，康德 A427。若只能按空时刻内在的条件决定，
且两个时刻条件无别，就不能在其中择一作发生的时机。结论既未否定
同时全取，也没有给出一件更早实存的东西充当原因。 -/
theorem noSelection (facts : X → D → Prop) (arise : X → Prop)
    (same : ∀ a b, SameContent (facts a) (facts b)) (byFacts : ByContent facts arise)
    (two : ∃ a b : X, a ≠ b) :
    ¬ ∃ a, arise a ∧ ∀ b, arise b → b = a := by
  rintro ⟨a,h,only⟩
  obtain ⟨b,c,ne⟩ := two
  have all : ∀ d, arise d := fun d => (byFacts a d (same a d)).mp h
  exact ne ((only b (all b)).trans (only c (all c)).symm)

/-- GW 11，149 行34 至 150 行13，康德 A427、429。区域之间有邻接，
并不足以使外部区域中也有对象。即使要求邻接对称、异位，也可保留
一个空的邻区。若再要求每一关系项都为实存对象，即与空相冲突。 -/
theorem emptyNeighbour :
    ∃ (full : Bool → Prop) (r : Bool → Bool → Prop),
      Limit full true false ∧ r true false ∧
      (∀ a b, r a b ↔ r b a) ∧ (∀ a, ¬ r a a) ∧
      ¬ ∀ a b, full a → r a b → full b := by
  refine ⟨fun a => a = true,Ne,⟨rfl,Bool.false_ne_true⟩,Ne.symm Bool.false_ne_true,
    fun _ _ => ⟨Ne.symm,Ne.symm⟩,fun _ h => h rfl,?_⟩
  exact fun h => Bool.false_ne_true (h true false rfl (Ne.symm Bool.false_ne_true))

/-- GW 11，150 行19–24，对读 A506–507、518–523。对每个有限阶段
规定下一步，跟预先给定一张最终清单是两回事。甚至给定前 n 条结果，
也有一条此后封闭的候选序列和一条从不封闭的候选序列。 -/
theorem regressRule (n : Nat) :
    ∃ a b : Nat → Bool,
      (∀ k, k < n → a k = b k) ∧ (∀ k, a k = true) ∧
      (∀ k, n ≤ k → b k = false) ∧ ¬ ∃ last, ∀ k, a k = true → k ≤ last := by
  refine ⟨fun _ => true,fun k => decide (k < n),fun k h => by simp [h],
    fun _ => rfl,fun k le => by simp [Nat.not_lt_of_ge le],?_⟩
  rintro ⟨last,h⟩
  exact Nat.not_succ_le_self last (h (last+1) rfl)

/- GW 11，150 行25 至 153 行31。现在改问哪些规定在两个量一起变化
时仍能从外在关系中认出。为使过渡可检验，试加同比例伸缩。到第153页
原文才概括地说 das quantitative Verhältniß，未从本例引出的数值规则
推出正比相对于其他比的优先性。 -/
def enlarge (k : Nat) (x : Nat × Nat) := (k*x.1,k*x.2)

/-- GW 11，150–151。仅仅交替出现与越出，不能决定两次返回的数量
怎样相关。以下改为同比放大，可恢复同一比。 -/
theorem proportionalReturn (x : Nat × Nat) (ok : proper x) :
    ∀ k, 1 < k → proper (enlarge k x) ∧ x.1 < (enlarge k x).1 ∧
      x.2 < (enlarge k x).2 ∧ sameRatio x (enlarge k x) := by
  intro k big
  have pos := Nat.lt_trans Nat.zero_lt_one big
  refine ⟨⟨Nat.mul_pos pos ok.1,Nat.mul_pos pos ok.2⟩,?_,?_,?_⟩
  · simpa [enlarge] using Nat.mul_lt_mul_of_pos_right big ok.1
  · simpa [enlarge] using Nat.mul_lt_mul_of_pos_right big ok.2
  · unfold sameRatio enlarge
    dsimp only
    rw [Nat.mul_left_comm,Nat.mul_assoc]

/-- GW 11，151 行22 至 152 行34。若把相同的比读作两组数经分别
同比放大能得到同一对数，便恰好得到交叉相乘相等的条件。两个乘数
由原来的两组数自己给出。 -/
theorem commonExpansion {a b : Nat × Nat} (pa : proper a) (pb : proper b) :
    sameRatio a b ↔ ∃ k l : Nat, 0 < k ∧ 0 < l ∧ enlarge k a = enlarge l b := by
  constructor
  · intro h
    refine ⟨b.2,a.2,pb.2,pa.2,Prod.ext ?_ (Nat.mul_comm _ _)⟩
    exact (Nat.mul_comm _ _).trans (h.trans (Nat.mul_comm _ _))
  · rintro ⟨k,l,hk,_,eq⟩
    have p : k*a.1 = l*b.1 := congrArg Prod.fst eq
    have q : k*a.2 = l*b.2 := congrArg Prod.snd eq
    apply Nat.mul_left_cancel hk
    calc
      k * (a.1 * b.2) = k*a.1*b.2 := (Nat.mul_assoc _ _ _).symm
      _ = l*b.1*b.2 := by rw [p]
      _ = b.1*(l*b.2) := by rw [Nat.mul_assoc,Nat.mul_left_comm]
      _ = b.1*(k*a.2) := by rw [q]
      _ = k*(b.1*a.2) := Nat.mul_left_comm _ _ _

/-- GW 11，152–153。对正整数对的任一判读，保留每一次同比变化，
当且仅当它只分辨比的差别。因此同一比容许两个项都变化。下条再检验不同的比
能否被某一保持规则分开。 -/
theorem invariantReading (v : Nat × Nat → D) :
    (∀ x, proper x → ∀ k, 0 < k → v (enlarge k x) = v x) ↔
    (∀ a b, proper a → proper b → sameRatio a b → v a = v b) := by
  constructor
  · intro stay a b pa pb h
    obtain ⟨k,l,hk,hl,same⟩ := (commonExpansion pa pb).mp h
    exact (stay a pa k hk).symm.trans ((congrArg v same).trans (stay b pb l hl))
  · intro stable x px k pk
    have q : proper (enlarge k x) := ⟨Nat.mul_pos pk px.1,Nat.mul_pos pk px.2⟩
    exact stable _ _ q px ((commonExpansion q px).mpr
      ⟨1,k,Nat.zero_lt_one,pk,by simp [enlarge]⟩)

/-- 反向用“与第一对数同一比”作判据。两对数同一比，当且仅当
在一切同比放大中不变的判断都不能分开它们。 -/
theorem ratioDiscerned (a b : Nat × Nat) (pa : proper a) (pb : proper b) :
    sameRatio a b ↔ ∀ p : Nat × Nat → Prop,
      (∀ x, proper x → ∀ k, 0 < k → (p (enlarge k x) ↔ p x)) → (p a ↔ p b) := by
  constructor
  · intro h p stay
    exact Iff.of_eq ((invariantReading p).mp
      (fun x ok k pos => propext (stay x ok k pos)) a b pa pb h)
  · intro all
    have test : ∀ x, proper x → ∀ k, 0 < k →
        (sameRatio a (enlarge k x) ↔ sameRatio a x) := by
      intro x _ k pos
      unfold sameRatio enlarge
      dsimp only
      rw [Nat.mul_left_comm a.1 k,Nat.mul_assoc]
      exact ⟨Nat.mul_left_cancel pos,congrArg (k*·)⟩
    exact (all (sameRatio a) test).mp rfl

/-- GW 11，153 行9–31。单独改变一边，保持原比的充要条件是该边
根本没有改变。只有两项合在一起考察，才有上条的变化余地。 -/
theorem otherTermMatters (a b c : Nat) (pa : 0 < a) (pb : 0 < b) :
    (sameRatio (a,b) (a,c) ↔ b = c) ∧
    (sameRatio (a,b) (c,b) ↔ a = c) := by
  refine ⟨⟨fun h => (Nat.mul_left_cancel pa h).symm,?_⟩,
    ⟨fun h => Nat.mul_right_cancel pb h,?_⟩⟩
  · rintro rfl
    rfl
  · rintro rfl
    rfl

/-- 对第153页过渡的限制。即使同时要求每边从另一边唯一恢复，且两边
都能任意增大，仍可取恒差关系。额外明设可加性，才对每个正数得到
同一单位的正比关系。 -/
theorem relationNotYetProportion :
    ∃ f : Nat → Nat, (∀ n, n < f n) ∧ (∀ n m, f n = f m ↔ n = m) ∧
      (∀ k, ∃ n, k < n ∧ k < f n) ∧
      ¬ sameRatio (f 1,1) (f 2,2) := by
  exact ⟨fun n => n+1,Nat.lt_succ_self,fun _ _ => Nat.succ.injEq _ _ |>.to_iff,
    fun n => ⟨n+1,Nat.lt_succ_self _,Nat.lt_succ_of_lt (Nat.lt_succ_self _)⟩,
    by unfold sameRatio; decide⟩

theorem additiveRatio (f : Nat → Nat) :
    (∀ a b, f (a+b) = f a + f b) ↔ ∀ n, f n = measured (f 1) n := by
  constructor
  · intro add n
    induction n with
    | zero =>
      have h : f 0 = f 0 + f 0 := add 0 0
      rw [measured,Nat.mul_zero]
      omega
    | succ n ih =>
      rw [add,ih,sameUnit]
      unfold measured
      rw [Nat.mul_one]
  · intro rule a b
    rw [rule (a+b),sameUnit,rule a,rule b]

end PhilosophyLean.HegelLogic.Quantum

namespace PhilosophyLean.HegelEncyclopedia.BeingEntry

variable {A P : Type}

/-! Hegel, *Enzyklopädie* (1830), GW 20, pp. 121–126, §§84–88.

The reconstruction distinguishes Hegel's programmatic descriptions from what follows
under explicit formal premises.  In particular, transition, return, and concretion are
not silently inferred from the mere presence of two predicates.
-/

/-- §84.  A transition to another determination requires an actual distinct target;
calling a determination immediate does not supply one. -/
theorem transition_requires_another (step : A → A → Prop) {a b : A}
    (h : step a b) (different : ∀ {x y}, step x y → x ≠ y) : a ≠ b :=
  different h

/-- §84.  Outward articulation and inward return can be recorded together, but neither
direction follows from the other without a connecting premise. -/
theorem articulation_and_return {outward inward : A → A → Prop} {a b : A}
    (ho : outward a b) (hi : inward b a) :
    outward a b ∧ inward b a := ⟨ho, hi⟩

/-- §85.  If the second determination is the differentiated one and the third is a
return, the labels alone do not make first and third identical. -/
theorem position_labels_do_not_force_return (first _second third : A) :
    ∃ returnRelation : A → A → Prop, ¬ returnRelation third first :=
  ⟨fun _ _ => False, fun h => h⟩

/-- §85.  If all thought-content is placed in the predicate, changing an otherwise
unconstrained subject leaves that content unchanged. -/
theorem predicate_content_ignores_bare_subject (content : P → Prop)
    (_subject₁ _subject₂ : A) (p : P) :
    content p ↔ content p := Iff.rfl

/-- §86.  On Hegel's stated criterion, a first beginning excludes mediation by a
distinct prior item.  An identity already represented through two distinct positions
therefore fails that criterion. -/
theorem mediated_identity_is_not_first {prior current : A} (ne : prior ≠ current) :
    ¬ (prior = current) := ne

/-- §87.  Adding any concrete discriminator changes the stipulated pure
indeterminacy: two items separated by a predicate are no longer alike with respect to
all available determinations. -/
theorem discriminator_breaks_pure_indeterminacy (p : A → Prop) {a b : A}
    (ha : p a) (hb : ¬ p b) : ¬ (∀ q : A → Prop, q a ↔ q b) := by
  intro indistinguishable
  exact hb ((indistinguishable p).mp ha)

/-- §87.  Equal absence of every selected determination makes two positions
indistinguishable relative to that selected vocabulary; it does not prove numerical
identity. -/
theorem equal_emptiness_gives_relative_indiscernibility
    (vocabulary : P → A → Prop) {a b : A}
    (emptyA : ∀ p, ¬ vocabulary p a) (emptyB : ∀ p, ¬ vocabulary p b) :
    ∀ p, vocabulary p a ↔ vocabulary p b := by
  intro p
  constructor <;> intro h
  · exact False.elim (emptyA p h)
  · exact False.elim (emptyB p h)

/-- §88.  The thesis that pure being and pure nothing have the same selected
determinations is compatible with their being distinct positions.  Thus
indiscernibility and numerical identity must not be conflated. -/
theorem same_determinations_without_identity :
    ∃ (A : Type) (being nothing : A) (d : A → Prop),
      being ≠ nothing ∧ (d being ↔ d nothing) := by
  refine ⟨Bool, true, false, fun _ => False, ?_, Iff.rfl⟩
  decide

/-- §88.  A concrete example carrying an additional purpose can distinguish being
from non-being even when the initial empty vocabulary cannot. -/
theorem concrete_content_adds_a_distinction {a b : A}
    (purpose : A → Prop) (ha : purpose a) (hb : ¬ purpose b) :
    ∃ q : A → Prop, q a ∧ ¬ q b :=
  ⟨purpose, ha, hb⟩

end PhilosophyLean.HegelEncyclopedia.BeingEntry

namespace PhilosophyLean.HegelLogic.InfiniteMath

open PhilosophyLean.HegelLogic
open PhilosophyLean.HegelLogic.Quantum

/-! GW 11，1812 年《存在论》，第153页行32至第178页，数学无限附注。
下列各项区分有限步的算式、对所有步的判准和判准本身的选择。分数用
分子、分母表示，依前章的 sameRatio 和 below 交叉相乘。没有以自然数
除法定义分数。涉及牛顿等人的文字按本卷转述，不以算例代作史实验证。 -/

/-- 第154–155页。能用旧办法复核的题若漏掉一个输入，便有另一套
算法在每个已复核处都给出同样结果，在遗漏处却失效。即使穷尽结果，
也不能保证每个中间等式成立，见下条。 -/
theorem testsAndReach (tested : Nat → Prop) [DecidablePred tested] (f : Nat → Nat) :
    (∀ g : Nat → Nat, (∀ x, tested x → g x = f x) → ∀ x, g x = f x) ↔
    ∀ x, tested x := by
  constructor
  · intro all x
    have hit := all (fun y => if tested y then f y else f y + 1)
      (fun y ok => if_pos ok) x
    by_cases ok : tested x
    · exact ok
    · rw [if_neg ok] at hit
      exact (Nat.succ_ne_self _ hit).elim
  · exact fun full _ agree x => agree x (full x)

/-- 第155、169、174页。如果两次误差相反，最后的值对所有输入
都正确，中间的值依然错。此例检验「准确结果」到「步骤准确」的逆推，
不声称卡诺的误差补偿就是这种加减。 -/
theorem compensated (f : Nat → Nat) (k : Nat) (pos : 0 < k) :
    ∃ g : Nat → Nat, (∀ x, g x ≠ f x) ∧ ∀ x, g x - k = f x := by
  exact ⟨fun x => f x + k,fun x => Nat.ne_of_gt (Nat.lt_add_of_pos_right pos),
    fun x => Nat.add_sub_cancel _ _⟩

/-- 第155–156页。与前章同一有序域内的任意正有理量均非极值。
对照康德 A430、432 的换单位。以 u 或 v 为单位计出的有限倍数互相
越过，无须有超过所有数的某一项。 -/
theorem exchangeUnits (u v : Nat) (pu : 0 < u) (pv : 0 < v) :
    (∀ x, proper x → ¬ ((∀ y, proper y → ¬ below x y) ∨
      (∀ y, proper y → ¬ below y x))) ∧
    (∀ n, ∃ m, measured u n < measured v m) ∧
    (∀ m, ∃ n, measured v m < measured u n) ∧
    ¬ ∃ k, ∀ n, measured u n ≤ k := by
  have more (w : Nat) (p : 0 < w) (k : Nat) : ∃ n, k < measured w n :=
    ⟨k+1,Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ p)⟩
  refine ⟨?_,fun n => more v pv _,fun m => more u pu _,?_⟩
  · intro x px maxmin
    obtain ⟨a,b,pa,pb,lo,hi⟩ := neitherExtreme x px
    exact maxmin.elim (fun top => top b pb hi) (fun bot => bot a pa lo)
  · rintro ⟨k,bound⟩
    obtain ⟨n,big⟩ := more u pu k
    exact Nat.not_le_of_lt big (bound n)

/-- 第156–157页。只要求任一步之后尚可按单位续计，不能断言已经
给出一个完成的、由某数计尽的对象。也不能断言有一个特定对象永远
计不到。后一结论多换了一次量词。 -/
theorem scopeOfCounting (u : Nat) (pu : 0 < u) :
    (∀ n, ∃ i, measured u n < i) ∧
    ¬ ∃ i, ∀ n, measured u n < i := by
  refine ⟨fun n => ⟨_,Nat.lt_succ_self _⟩,?_⟩
  rintro ⟨i,never⟩
  exact (exchangeUnits u u pu pu).2.2.2 ⟨i,fun n => Nat.le_of_lt (never n)⟩

/-- 第157–158、163页。任选与 2/7 同值的正整数对。奇偶性先决定分子
必须为二的倍数，约去二便确定分母。这里从相等推得所有代表的形状。 -/
theorem seventhRepresentatives (a b : Nat) (pb : 0 < b) :
    sameRatio (a,b) (2,7) ↔ ∃ k, 0 < k ∧ a = 2*k ∧ b = 7*k := by
  change a*7 = 2*b ↔ _
  constructor
  · intro eq
    exact ⟨a/2,by omega,by omega,by omega⟩
  · rintro ⟨k,_,rfl,rfl⟩
    omega

/-- 第158–159页。保留同一比的判读既不能从单一分子恢复，也不能从
单一分母恢复。把字母换作任意正数，与把 2/7 换作任意一对同值代表不同。 -/
theorem lettersAndValue :
    let v := fun x => sameRatio x (2,7)
    (∀ n, ∃ x, proper x ∧ n < x.1 ∧ n < x.2 ∧ v x) ∧
    (¬ ∃ p : Nat → Prop, ∀ x, proper x → (p x.1 ↔ v x)) ∧
    (¬ ∃ q : Nat → Prop, ∀ x, proper x → (q x.2 ↔ v x)) := by
  dsimp only
  refine ⟨fun n => ⟨(2*(n+1),7*(n+1)),⟨by dsimp; omega,by dsimp; omega⟩,
    by dsimp; omega,by dsimp; omega,
    (seventhRepresentatives _ _ (by omega)).mpr ⟨n+1,Nat.succ_pos _,rfl,rfl⟩⟩,?_,?_⟩
  · rintro ⟨p,h⟩
    have atTwo := (h (2,7) ⟨by decide,by decide⟩).mpr rfl
    exact (by unfold sameRatio; decide : ¬ sameRatio (2,8) (2,7))
      ((h (2,8) ⟨by decide,by decide⟩).mp atTwo)
  · rintro ⟨p,h⟩
    have atSeven := (h (2,7) ⟨by decide,by decide⟩).mpr rfl
    exact (by unfold sameRatio; decide : ¬ sameRatio (3,7) (2,7))
      ((h (3,7) ⟨by decide,by decide⟩).mp atSeven)

/- 第159页小数的省略号。digits n 是前 n 位连写得到的整数。
rest n 是整数除法的余数，实际所差为 rest n / (7·10^n)。 -/
def digits (n : Nat) := (2*10^n)/7
def rest (n : Nat) := (2*10^n)%7

theorem decimalCycle (n : Nat) :
    digits 6 = 285714 ∧ rest (n+6) = rest n ∧
    digits (n+6) = 1000000*digits n + (1000000*rest n)/7 := by
  have eq : 2*10^(n+6) = 7*(1000000*digits n) + 1000000*rest n := by
    rw [Nat.pow_add,← Nat.mul_assoc,Nat.mul_comm (2 * 10^n),
      ← Nat.div_add_mod (2*10^n) 7,Nat.mul_add,Nat.mul_left_comm _ 7]
    rfl
  refine ⟨by decide,?_,?_⟩
  · unfold rest
    rw [Nat.pow_add,← Nat.mul_assoc,Nat.mul_mod _ (10^6),
      show 10^6%7 = 1 by decide,Nat.mul_one,Nat.mod_mod]
  · change (2*10^(n+6))/7 = _
    rw [eq,Nat.mul_add_div (by decide : 0 < 7)]

/-- 任意截断都严格不足。用余数的递推证明非零，不只核六位。 -/
theorem decimalShortfall (n : Nat) :
    7*digits n + rest n = 2*10^n ∧ 0 < rest n ∧ rest n < 7 ∧
    below (digits n,10^n) (2,7) := by
  have eq : 7*digits n + rest n = 2*10^n := Nat.div_add_mod _ _
  have small : rest n < 7 := Nat.mod_lt _ (by decide)
  have nonzero : 0 < rest n := by
    clear eq small
    induction n with
    | zero => decide
    | succ n ih =>
      have h : rest n < 7 := Nat.mod_lt _ (by decide)
      change 0 < 2*10^(n+1)%7
      rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_mod _ 10,show 10%7=3 by decide]
      change 0 < rest n * 3 % 7
      omega
  refine ⟨eq,nonzero,small,?_⟩
  change digits n * 7 < 2 * 10^n
  omega

/-- 第159–161页。给定任意正分数作容差，某位以后余项始终更小。
非零余项与这个全称判断可同时成立。 -/
theorem decimalPrecision (e : Nat × Nat) (pe : proper e) :
    ∃ N, ∀ n, N ≤ n → below (rest n,7*10^n) e ∧ ¬ sameRatio (digits n,10^n) (2,7) := by
  refine ⟨e.2,fun n hn => ?_⟩
  have grow : n < 10^n := by
    clear hn
    induction n with
    | zero => decide
    | succ m ih => rw [Nat.pow_succ]; omega
  obtain ⟨_,_,small,less⟩ := decimalShortfall n
  exact ⟨Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt hn grow)
      (decimalShortfall n).2.1)
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt small))
      (Nat.le_mul_of_pos_left _ pe.1)),Nat.ne_of_lt less⟩


/-- 第160–161页。片段永不等于 2/7，全部截断所给的相容条件却能
唯一规定这个正有理数。以每一位小数决定的左闭右开区间为条件。 -/
def fitsDigits (a b : Nat) :=
  ∀ n, b*digits n ≤ a*10^n ∧ a*10^n < b*(digits n + 1)

theorem allDigits (a b : Nat) (pb : 0 < b) :
    fitsDigits a b ↔ sameRatio (a,b) (2,7) := by
  have cell (n : Nat) : 7*(b*digits n) ≤ 2*(b*10^n) ∧
      2*(b*10^n) < 7*(b*digits n)+7*b := by
    obtain ⟨eq,_,small,_⟩ := decimalShortfall n
    have bounds := congrArg (b*·) eq
    dsimp only at bounds
    rw [Nat.mul_add,Nat.mul_left_comm b 7,Nat.mul_left_comm b 2] at bounds
    have rem := Nat.mul_lt_mul_of_pos_left small pb
    rw [Nat.mul_comm b 7] at rem
    have positive := Nat.zero_le (b*rest n)
    omega
  change fitsDigits a b ↔ a*7=2*b
  constructor
  · intro fits
    let n := 7*b
    have hn : n < 10^n := by
      suffices ∀ i : Nat, i < 10^i from this _
      intro i
      induction i with
      | zero => decide
      | succ i ih => rw [Nat.pow_succ]; omega
    obtain ⟨lo,hi⟩ := cell n
    obtain ⟨p,q⟩ := fits n
    rw [Nat.mul_add,Nat.mul_one] at q
    have step (x y : Nat) (h : x < y) : x*10^n + 10^n ≤ y*10^n := by
      simpa only [Nat.succ_mul] using Nat.mul_le_mul_right (10^n) h
    rcases Nat.lt_trichotomy (a*7) (2*b) with lt | eq | gt
    · have far := step _ _ lt
      rw [Nat.mul_comm a 7,Nat.mul_assoc 7,Nat.mul_assoc 2] at far
      omega
    · exact eq
    · have far := step _ _ gt
      rw [Nat.mul_comm a 7,Nat.mul_assoc 7,Nat.mul_assoc 2] at far
      omega
  · intro eq n
    obtain ⟨lo,hi⟩ := cell n
    have same := congrArg (· * 10^n) eq
    dsimp only at same
    rw [Nat.mul_comm a 7,Nat.mul_assoc 7,Nat.mul_assoc 2] at same
    rw [Nat.mul_add,Nat.mul_one]
    omega

/-- 第159、161页。1+a+⋯+a^(n−1) 的有限恒等式对 a 没有收敛要求。
取 a=2 时，部分和无界，不能把等式径直读成实数级数求和公式。 -/
def partialPowers (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => partialPowers a n + a^n

theorem finitePowers (a n : Nat) :
    partialPowers a n + a^n = 1 + a * partialPowers a n := by
  induction n with
  | zero => simp [partialPowers]
  | succ n ih =>
    rw [partialPowers,Nat.pow_succ,Nat.mul_add,← Nat.add_assoc,← ih,Nat.mul_comm (a^n)]

theorem summationLimit :
    (∀ n, partialPowers 2 n + 1 = 2^n) ∧
    (∀ b, ∃ n, b < partialPowers 2 n) ∧
    (∃ n, sameRatio ((1 * 10^n)/2,10^n) (1,2)) := by
  have form (n : Nat) : partialPowers 2 n + 1 = 2^n := by
    have h := finitePowers 2 n
    omega
  refine ⟨form,fun b => ⟨b+1,?_⟩,⟨1,by unfold sameRatio; decide⟩⟩
  have grow (n : Nat) : n < 2^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ]; omega
  have := grow (b+1)
  rw [← form] at this
  omega

/- 第162页。另取同一平面内两圆，圆心 (0,0)、(2,0)，半径 4、1。
以内圆上一点到外圆圆心的距离平方测其不齐。给出的有理点为
((n²+3)/(n²+1), 2n/(n²+1))。内圆方程移项，免用截断的自然数减法。
只构造无穷多个有界的径向读数，不给斯宾诺莎的“不等”立唯一定义。 -/
def innerPoint (x y d : Nat) :=
  x*x + y*y + 4*(d*d) = 4*x*d + d*d

def radial (n : Nat) := (n*n+9,n*n+1)

theorem twoCircles (n : Nat) :
    let x := n*n+3
    let y := 2*n
    let d := n*n+1
    innerPoint x y d ∧ sameRatio (x*x+y*y,d*d) (radial n) ∧
      below (1,1) (radial n) ∧ below (radial n) (16,1) := by
  dsimp only
  have norm : (n*n+3)*(n*n+3)+2*n*(2*n) = (n*n+9)*(n*n+1) := by
    rw [show 2*n*(2*n) = 4*(n*n) from (ratios 2 0 n).2]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  refine ⟨?_,?_,?_,?_⟩
  · unfold innerPoint
    rw [norm,Nat.mul_assoc 4]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  · change _ * (n*n+1) = (n*n+9) * _
    rw [norm,Nat.mul_assoc]
  · unfold below radial; dsimp; have := Nat.zero_le (n*n); omega
  · unfold below radial; dsimp; have := Nat.zero_le (n*n); omega

theorem unequalRadii {m n : Nat} (less : m < n) : below (radial n) (radial m) := by
  have sq := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right m (Nat.le_of_lt less))
    (Nat.mul_lt_mul_of_pos_left less (Nat.lt_of_le_of_lt (Nat.zero_le _) less))
  unfold below radial
  dsimp only
  rw [Nat.add_mul,Nat.add_mul (m*m),Nat.mul_add (n*n),Nat.mul_add (m*m),
    Nat.mul_comm (n*n) (m*m)]
  omega

/-- 第163–164页。x 与 y² 的商固定而 x 与 y 的商不能不变。
用同一对中给出的正整数 p，函数关系 y²=p·x 已足够。 -/
def parabola (p : Nat) (v : Nat × Nat) := v.2*v.2 = p*v.1

theorem changingRatio {p : Nat} {a b : Nat × Nat} (pa : proper a) (pb : proper b)
    (ha : parabola p a) (hb : parabola p b) :
    sameRatio a b ↔ a = b := by
  constructor
  · intro same
    unfold sameRatio at same
    unfold parabola at ha hb
    have scaled := congrArg (p*·) same
    dsimp only at scaled
    rw [← Nat.mul_assoc,← Nat.mul_assoc,← ha,← hb,Nat.mul_assoc,
      Nat.mul_assoc b.2,Nat.mul_comm b.2 a.2] at scaled
    have ey := Nat.mul_right_cancel (Nat.mul_pos pa.2 pb.2) scaled
    rw [ey] at same
    exact Prod.ext (Nat.mul_right_cancel pb.2 same) ey
  · rintro rfl
    rfl

/-- 每个正整数 p 都给出无穷多组解。固定 p 后任给一个 x 至多有
一个非负整数 y，但并非每个 x 都有解，改用有号数后还须选择支。 -/
theorem branchCondition (p : Nat) (pos : 0 < p) :
    (∀ n, 0 < n → proper (p*(n*n),p*n) ∧ parabola p (p*(n*n),p*n)) ∧
    (∀ x y z, parabola p (x,y) → parabola p (x,z) → y = z) ∧
    (¬ ∃ y, parabola 1 (2,y)) ∧
    (∃ y z : Int, y ≠ z ∧ y*y = 4 ∧ z*z = 4) := by
  have strict (a b : Nat) (lt : a < b) : a*a < b*b :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.le_of_lt lt))
      (Nat.mul_lt_mul_of_pos_left lt (Nat.lt_of_le_of_lt (Nat.zero_le _) lt))
  refine ⟨?_,?_,?_,⟨2,-2,by decide,by decide,by decide⟩⟩
  · intro n pn
    refine ⟨⟨Nat.mul_pos pos (Nat.mul_pos pn pn),Nat.mul_pos pos pn⟩,?_⟩
    exact ((ratios p 0 n).2).trans (Nat.mul_assoc _ _ _)
  · intro x y z hy hz
    have eq : y*y = z*z := Eq.trans hy (Eq.symm hz)
    rcases Nat.lt_trichotomy y z with h | h | h
    · exact (Nat.ne_of_lt (strict y z h) eq).elim
    · exact h
    · exact (Nat.ne_of_lt (strict z y h) eq.symm).elim
  · rintro ⟨y,hy⟩
    change y*y = 2 at hy
    by_cases small : y ≤ 1
    · have := Nat.mul_le_mul small small; omega
    · have big : 2 ≤ y := by omega
      have := Nat.mul_le_mul big big; omega

/-- 第164页。直线 y=ax 的任意两点保持同一比。以比是否变化来区分，
不能反推变化一定来自幂。回用第153页留下的恒差反例。 -/
theorem lineAndOffset (a : Nat) :
    (∀ x y, sameRatio (x,a*x) (y,a*y)) ∧
    (∃ f : Nat → Nat, (∀ n m, f n = f m ↔ n = m) ∧
      ¬ sameRatio (f 1,1) (f 2,2) ∧ ¬ ∃ p, ∀ n, 0<n → parabola p (n,f n)) := by
  refine ⟨fun x y => ?_,⟨fun n => n+1,fun _ _ => (Nat.succ.injEq _ _).to_iff,
    by unfold sameRatio; decide,?_⟩⟩
  · change x*(a*y)=y*(a*x)
    rw [Nat.mul_left_comm,Nat.mul_left_comm y,Nat.mul_comm x]
  · rintro ⟨p,h⟩
    have one : 4 = p*1 := h 1 (by decide)
    have two : 9 = p*2 := h 2 (by decide)
    omega


/- 第164–170页。保留原卷第165页行5、第171页行34写的 dx/dy。
用 x=y² 举例。第 n 步分母 D=n+1，令 Δy=1/D，Δx=(2yD+1)/D²。
下式写出一个从上方逼近的有理判准。e 是交叉乘积之差，正分母确保
e·k<分母之积表示误差小于 1/k（k>0）。它不要求有「最后」一个 n。 -/
def upperApproach (r : Nat → Nat × Nat) (p : Nat × Nat) :=
  0 < p.2 ∧ ∀ k : Nat, ∃ N, ∀ n, N ≤ n →
    ∃ e : Nat, (r n).1*p.2 = p.1*(r n).2+e ∧ e*k < (r n).2*p.2

def secant (y n : Nat) := (2*y*(n+1)+1,n+1)

/-- 从算式求差商。有限步上，割线给出的比始终不等于 2y。 -/
theorem squareSecant (y n : Nat) :
    let d := n+1
    (y*d+1)*(y*d+1) = (y*d)*(y*d)+(secant y n).1 ∧
    sameRatio ((secant y n).1*d,d*d) (secant y n) ∧
    below (2*y,1) (secant y n) ∧
    below (secant y (n+1)) (secant y n) := by
  unfold below secant
  dsimp only
  refine ⟨?_,Nat.mul_assoc _ _ _,?_,?_⟩
  · rw [Nat.add_mul,Nat.mul_add,Nat.mul_assoc 2]
    omega
  · omega
  · rw [Nat.add_mul,Nat.add_mul (2*y*(n+1)),Nat.mul_right_comm (2*y)]
    omega

/-- 两个增量都终将小于任意给定的正分数。差商则有上一判准所说的
终比。此处不把两个增量直接代成零。 -/
theorem disappearingPair (y : Nat) :
    upperApproach (secant y) (2*y,1) ∧
    ∀ b, proper b → ∃ N, ∀ n, N ≤ n →
      below (1,n+1) b ∧ below ((secant y n).1,(n+1)*(n+1)) b := by
  refine ⟨⟨Nat.zero_lt_one,fun k => ⟨k,fun n hn => ⟨1,by simp [secant],?_⟩⟩⟩,?_⟩
  · simp [secant, Nat.lt_succ_of_le hn]
  · intro b ok
    obtain ⟨M,small⟩ := everSmaller.2 b ok
    refine ⟨M+(2*y+1)*b.2,fun n hn => ⟨small n (Nat.le_trans (Nat.le_add_right _ _) hn),?_⟩⟩
    have top : 2*y*(n+1)+1 ≤ (2*y+1)*(n+1) := by
      rw [Nat.add_mul,Nat.one_mul]; omega
    have edge : (2*y+1)*b.2 < n+1 := by omega
    have large := Nat.mul_lt_mul_of_pos_right edge (Nat.succ_pos n)
    rw [Nat.mul_right_comm (2*y+1)] at large
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right b.2 top) large)
      (Nat.le_mul_of_pos_left _ ok.1)

/-- 第166–167页。没有终项也能有唯一的终比。若 p、q 两个候选
不同，取两分母之积作精度门槛，一个足够晚的公共项就会使两个
交叉乘积之差小于一个整数单位。 -/
theorem uniqueApproach {r : Nat → Nat × Nat} {p q : Nat × Nat}
    (hp : upperApproach r p) (hq : upperApproach r q) : sameRatio p q := by
  obtain ⟨m,hm⟩ := hp.2 (p.2*q.2)
  obtain ⟨n,hn⟩ := hq.2 (p.2*q.2)
  obtain ⟨a,ea,la⟩ := hm (m+n) (Nat.le_add_right _ _)
  obtain ⟨b,eb,lb⟩ := hn (m+n) (Nat.le_add_left _ _)
  rw [Nat.mul_comm p.2,← Nat.mul_assoc] at la
  rw [← Nat.mul_assoc] at lb
  have s := Nat.lt_of_mul_lt_mul_right la
  have t := Nat.lt_of_mul_lt_mul_right lb
  have close : p.1*q.2*(r (m+n)).2 + a*q.2 = q.1*p.2*(r (m+n)).2 + b*p.2 := by
    rw [Nat.mul_right_comm p.1,Nat.mul_right_comm q.1,← Nat.add_mul,← Nat.add_mul,
        ← ea,← eb,Nat.mul_right_comm]
  have sep (u v : Nat) (h : u < v) :
      u*(r (m+n)).2 + (r (m+n)).2 ≤ v*(r (m+n)).2 := by
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right (r (m+n)).2 h
  unfold sameRatio
  rcases Nat.lt_trichotomy (p.1*q.2) (q.1*p.2) with h | h | h
  · have := sep _ _ h
    have nonneg := Nat.zero_le (b*p.2)
    omega
  · exact h
  · have := sep _ _ h
    have nonneg := Nat.zero_le (a*q.2)
    omega

/-- 第165、169–170、177页。抹去两个量后得 (0,0)。交叉相乘会把它
同一切比相等同，却不能分开 2 和 4。用同一有限差法在两处所得的
终比恰可分开它们。 -/
theorem zeroAndMoment :
    (∀ p, sameRatio (0,0) p) ∧
    (¬ ∃ p, upperApproach (secant 1) p ∧ upperApproach (secant 2) p) ∧
    ¬ ∃ value : Nat × Nat → Nat, ∀ a b : Nat, 0<b → value (a*0,b*0)*b = a := by
  refine ⟨fun p => by simp [sameRatio],?_,?_⟩
  · rintro ⟨p,h,k⟩
    have h₁ : p.1*1=2*p.2 := uniqueApproach h (disappearingPair 1).1
    have h₂ : p.1*1=4*p.2 := uniqueApproach k (disappearingPair 2).1
    have := h.1
    omega
  · rintro ⟨v,h⟩
    have a := h 2 1 Nat.zero_lt_one
    have b := h 4 1 Nat.zero_lt_one
    simp only [Nat.mul_zero,Nat.mul_one] at a b
    omega

/-- 第168–169页。山与沙粒的比喻只能说明量测读数不变。分档时可
有任意高的山，减少一个单位会改变精确高度，有时还改变所报的档。 -/
theorem grainAtBoundary (k n : Nat) (more : 1 < k) :
    let base := k*(n+1)
    n < base ∧ base ≠ base+1 ∧ base/k = (base+1)/k ∧ (base-1)/k ≠ base/k := by
  have pk : 0 < k := by omega
  have bound : n+1 ≤ k*(n+1) := Nat.le_mul_of_pos_left _ pk
  dsimp only
  rw [Nat.mul_div_cancel_left _ pk,Nat.mul_add_div pk,Nat.div_eq_of_lt more,Nat.add_zero]
  refine ⟨by omega,by omega,rfl,Nat.ne_of_lt ((Nat.div_lt_iff_lt_mul pk).mpr ?_)⟩
  rw [Nat.mul_comm k] at bound ⊢
  omega

/- 第168–175页的另一种检验。不以“小到可以不计”定义一阶。对本节
的无负系数多项式，若每一个自然数步长 h 的增量都能分解成 h·d 加
h² 的整倍数，则称 d 为一阶系数。这是代数重建，与实函数可微性有别。
先证系数唯一，往后才检验乘积、复合、任意次幂的算法。 -/
def first (f : Nat → Nat) (x d : Nat) :=
  ∀ h, ∃ r : Nat, f (x+h) = f x + h*(d+h*r)

theorem firstUnique {f : Nat → Nat} {x d e : Nat} (fd : first f x d)
    (fe : first f x e) : d = e := by
  let h := d+e+1
  obtain ⟨u,hu⟩ := fd h
  obtain ⟨v,hv⟩ := fe h
  have same : d+h*u = e+h*v :=
    Nat.mul_left_cancel (Nat.succ_pos _) (Nat.add_left_cancel (hu.symm.trans hv))
  have rem := congrArg (· % h) same
  dsimp only at rem
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega : d<h),Nat.mod_eq_of_lt (by omega : e<h)] at rem
  exact rem

/-- 第170–171页。先分别取出两式的一阶项再相加，与先合成再取
相同。判准没有预设提取运算须保持加法。 -/
theorem firstSum {f g : Nat → Nat} {x d e : Nat} (fd : first f x d)
    (ge : first g x e) : first (fun u => f u + g u) x (d+e) := by
  intro h
  obtain ⟨a,ha⟩ := fd h
  obtain ⟨b,hb⟩ := ge h
  refine ⟨a+b,?_⟩
  dsimp only
  rw [ha,hb]
  simp only [Nat.mul_add,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]

/-- 第171–172页。把两个量的变化分开计算后，混合项随 h² 留在
完整等式里。乘积求导的式子由展开而来。 -/
theorem firstProduct {f g : Nat → Nat} {x d e : Nat} (fd : first f x d)
    (ge : first g x e) : first (fun u => f u * g u) x (g x*d + f x*e) := by
  intro h
  obtain ⟨a,ha⟩ := fd h
  obtain ⟨b,hb⟩ := ge h
  refine ⟨g x*a + f x*b + (d+h*a)*(e+h*b),?_⟩
  dsimp only
  rw [ha,hb]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
    Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]

/-- 可分开处理的限度。第二次变化必须接在第一次的值上。仅知两
个分离的系数而未检验中间值，不能直接把它们相乘。 -/
theorem firstComposition {f g : Nat → Nat} {x d e : Nat} (fd : first f x d)
    (ge : first g (f x) e) : first (fun u => g (f u)) x (d*e) := by
  intro h
  obtain ⟨a,ha⟩ := fd h
  obtain ⟨b,hb⟩ := ge (h*(d+h*a))
  refine ⟨a*e+(d+h*a)*(d+h*a)*b,?_⟩
  dsimp only
  rw [ha,hb]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
    Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]


/-- 第171页，朗登的「先异后同」。多项式 u+v 在两处不同的自变量
上给出平方的差商，合点时取 2u。另造一个函数，异点处完全相同，
合点处却恒为零。只给异点的等式没有选出延拓。 -/
theorem coincidingValues :
    (∀ u v : Nat, (u+v)*u + v*v = u*u + (u+v)*v) ∧
    (∃ q : Nat → Nat → Nat, (∀ u v, u ≠ v → q u v = u+v) ∧
      ∀ u, 0 < u → q u u ≠ u+u) := by
  refine ⟨fun u v => ?_,⟨fun u v => if u=v then 0 else u+v,
    fun _ _ ne => if_neg ne,fun u pos => ?_⟩⟩
  · rw [Nat.add_mul,Nat.add_mul,Nat.mul_comm v u]; omega
  · dsimp only; rw [if_pos rfl]; omega

/-- 第172页行26至第173页行6。令 a、b 分别为文中的 dx、dy。
用整数恒等式把两个带半增量的乘积同乘四后相减。向前差多出的
恰为 ab。相等的边界情形是至少一个增量为零。 -/
theorem centeredProduct (x y a b : Int) :
    let mid := (2*x+a)*(2*y+b) - (2*x-a)*(2*y-b)
    let forward := (x+a)*(y+b) - x*y
    mid = 4*(y*a+x*b) ∧ 4*forward = mid + 4*(a*b) ∧
      (mid = 4*forward ↔ a = 0 ∨ b = 0) := by
  dsimp only
  rw [← Int.mul_eq_zero]
  simp only [Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub,Int.mul_assoc,
    Int.mul_left_comm a 2 y,Int.mul_comm a y]
  omega

/-- 以上反驳只针对把两个有限差当成相等。若两增量都随 h 线性变化，
在 h=0 取一阶系数，保留混合项与不保留混合项会给出同一结果。
第一式从完整乘积求，第二式从中心差的线性部分求。 -/
theorem sameLinearPart (x y a b : Nat) :
    let k := y*a + x*b
    first (fun h => (x+h*a)*(y+h*b)) 0 k ∧
    first (fun h => h*k) 0 k ∧
    (∀ h, (x+h*a)*(y+h*b) = x*y+h*k+h*h*(a*b)) := by
  have linear (u v : Nat) : first (fun h => u+h*v) 0 v := by
    intro h; exact ⟨0,by simp⟩
  refine ⟨?_,fun h => ⟨0,by simp⟩,fun h => ?_⟩
  · simpa using firstProduct (linear x a) (linear y b)
  · simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm,
      Nat.mul_comm,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

/-- 第173页。给定任意位置、速度读数，可以有两个二次式同时
保留它们。若指定还要取二阶项，则二者不能互代。 -/
theorem anotherOrder (x v : Nat) :
    ∃ f g : Nat → Nat, f 0 = x ∧ g 0 = x ∧ first f 0 v ∧ first g 0 v ∧
      (∀ h, g h = f h+h*h) ∧ (∀ h, 0 < h → f h < g h) := by
  refine ⟨fun h => x+h*v,fun h => x+h*v+h*h,by simp,by simp,
    fun h => ⟨0,by simp⟩,fun h => ⟨1,?_⟩,fun _ => rfl,
    fun h pos => Nat.lt_add_of_pos_right (Nat.mul_pos pos pos)⟩
  simp [Nat.mul_add,Nat.add_assoc]

/-- 第174页行1–15。由乘积规则归纳，任意正整数次幂的一阶系数
恰为 (n+1)·x^n。反向不预设幂的微分公式。 -/
theorem powerCoefficient (n x d : Nat) :
    first (fun u => u^(n+1)) x d ↔ d = (n+1)*x^n := by
  have idFirst : first (fun u => u) x 1 := fun h => ⟨0,by simp⟩
  have formula (m : Nat) : first (fun u => u^(m+1)) x ((m+1)*x^m) := by
    induction m with
    | zero => simpa using idFirst
    | succ m ih =>
      have step := firstProduct ih idFirst
      have eq : x*((m+1)*x^m) + x^(m+1)*1 = (m+1+1)*x^(m+1) := by
        rw [Nat.mul_left_comm x,Nat.mul_comm x (x^m),← Nat.pow_succ,
          Nat.mul_one,Nat.succ_mul (m+1)]
      rw [eq] at step
      exact step
  exact ⟨fun fd => firstUnique fd (formula n),fun eq => eq.symm ▸ formula n⟩

/-- 第174–175页。取 h=1/k，k>1。平移 x² 到 x=1，首阶项
大于余下的二阶项，二阶项仍严格为正。移到 x=0 时首阶项为零，
无论 h 多小都不能严格压过二阶项。只反驳无条件的逐项读法。 -/
theorem dominantTerm (k : Nat) (large : 1 < k) :
    let h2 := (1,k*k)
    below h2 (2,k) ∧ below (0,k) h2 ∧
    first (fun u => u^2) 1 2 ∧ first (fun u => u^2) 0 0 := by
  refine ⟨?_,?_,(powerCoefficient 1 1 2).mpr rfl,(powerCoefficient 1 0 0).mpr rfl⟩
  · change 1*k < 2*(k*k)
    have pk : 0 < k := by omega
    have twice := Nat.mul_lt_mul_of_pos_right (by decide : 1 < 2) (Nat.mul_pos pk pk)
    rw [Nat.one_mul] at twice
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right large pk) twice
  · change 0*(k*k) < 1*k
    omega

/-- 第175–177页。取参数曲线 x=3t、y=4t+t²。同原点的连线与
切向量 (3,4) 在每个正步长上都不同。就一阶分量组成的直角三角形
而言，切线给出同样的两条边和斜边平方，互换两边却改变方向比。 -/
theorem tangentAndChord :
    let x := fun t : Nat => 3*t
    let y := fun t : Nat => 4*t+t*t
    let tangentY := fun t : Nat => 4*t
    first x 0 3 ∧ first y 0 4 ∧ first tangentY 0 4 ∧
      (∀ t, 0 < t → ¬ sameRatio (x t,y t) (3,4)) ∧
      (∀ a b, first x 0 a → first y 0 b →
        a*a+b*b=5*5 ∧ ¬ sameRatio (a,b) (b,a)) := by
  have lx : first (fun t => 3*t) 0 3 := fun h => ⟨0,by simp [Nat.mul_comm]⟩
  have cy : first (fun t => 4*t+t*t) 0 4 := fun h =>
    ⟨1,by simp [Nat.mul_add,Nat.mul_comm]⟩
  refine ⟨lx,cy,fun h => ⟨0,by simp [Nat.mul_comm]⟩,?_,?_⟩
  · intro t pt h
    change 3*t*4 = 3*(4*t+t*t) at h
    rw [Nat.mul_add,Nat.mul_assoc 3 t,Nat.mul_comm t 4] at h
    exact (Nat.ne_of_lt (Nat.lt_add_of_pos_right (Nat.mul_pos
      (by decide : 0 < 3) (Nat.mul_pos pt pt)))) h
  · intro a b ax by'
    rw [firstUnique ax lx,firstUnique by' cy]
    unfold sameRatio; decide

/-- 第177–178页。若容许从每一有序对换到 (0,0) 再换出，等同
的传递性使所有比均不可辨。一阶读数则没有这一后果。 -/
theorem indiscriminate (R : Nat × Nat → Nat × Nat → Prop)
    (closed : ∀ a b c, R a b → R b c → R a c)
    (permit : ∀ a b, sameRatio a b → R a b) : ∀ a b, R a b := by
  intro a b
  exact closed _ (0,0) _ (permit _ _ (by simp [sameRatio]))
    (permit _ _ (zeroAndMoment.1 _))

/-- 第178页。任给有限次数的行程观测，二次方律与一条随后失效
的规律可以完全吻合。即使候选二次方律的系数由一次测量唯一确定，
也没有由算术推出实际运动必从二次方律。 -/
theorem lawAndData (N c : Nat) :
    (∀ d : Nat, c*1^2=d*1^2 → c=d) ∧
    (∃ f : Nat → Nat, (∀ t, t ≤ N+1 → f t = c*t^2) ∧
      ¬ ∃ d, ∀ t, f t = d*t^2) := by
  refine ⟨by simp,⟨fun t => if t ≤ N+1 then c*t^2 else c*t^2+1,
    fun _ ok => if_pos ok,?_⟩⟩
  rintro ⟨d,h⟩
  dsimp only at h
  have one := h 1
  rw [if_pos (by omega)] at one
  simp only [Nat.one_pow,Nat.mul_one] at one
  have later := h (N+2)
  rw [if_neg (by omega),one] at later
  exact Nat.succ_ne_self _ later


/-! GW 11 第179–188页，第三章，量的关系。对照第153页的预读。
这里的 Exponent 指关系的规定。第184页行8–11、第185页行30都说
Summe。上文 ratios 的第一式是定积的对照例，不能说明本版的反比。 -/

/-- 第179–180页。共同的规定未必唯一取作一个商。和与积都对换位
不变，两项都逐一严格增大时也都增大。分别固定和与积，
两种规定各自都可以从一项唯一恢复另一项，给出的配对却不同。 -/
theorem twoCommonRules :
    (∀ a b c : Nat, a+b=a+c ↔ b=c) ∧
    (∀ a b c : Nat, 0<a → (a*b=a*c ↔ b=c)) ∧
    (∃ a b c d : Nat, proper (a,b) ∧ proper (c,d) ∧ a+b=c+d ∧ a*b ≠ c*d) ∧
    (∃ a b c d : Nat, proper (a,b) ∧ proper (c,d) ∧ a*b=c*d ∧ a+b ≠ c+d) := by
  refine ⟨fun a _ _ => ⟨Nat.add_left_cancel,congrArg (a+·)⟩,
    fun a _ _ pa => ⟨Nat.mul_left_cancel pa,congrArg (a*·)⟩,
    ⟨1,4,2,3,?_⟩,⟨1,6,2,3,?_⟩⟩ <;> unfold proper <;> decide

/-- 第180–181页。把所有正输入的输出与输入相除，要求商统一。
若空数目的测量值为零，这一要求等价于可加性。回接第125、153页
的数目模型，并指出没有空项规定时缺在哪一步。 -/
theorem directLaw (f : Nat → Nat) :
    (∀ a b, f (a+b) = f a + f b) ↔
      f 0=0 ∧ ∀ a b, 0 < a → 0 < b → sameRatio (f a,a) (f b,b) := by
  rw [additiveRatio]
  constructor
  · intro rule
    refine ⟨by rw [rule]; simp [measured],fun a b _ _ => ?_⟩
    rw [rule a,rule b]
    exact Nat.mul_right_comm _ _ _
  · rintro ⟨zero,rule⟩ n
    cases n with
    | zero => simp [measured,zero]
    | succ n =>
      have law : f (n+1)*1 = f 1*(n+1) := rule _ _ (Nat.succ_pos n) Nat.zero_lt_one
      rwa [Nat.mul_one] at law

/-- 第181页行1–11。把一端作数值一时，另一端等于指数。在整单位
的限制下，取 2/7 已不能给分母任取一。 -/
theorem numericalOne (m : Nat) :
    (∀ a, sameRatio (a,1) (m,1) ↔ a=m) ∧
    (∀ b, 0<b → ((∃ a, sameRatio (a,b) (2,7)) ↔ ∃ k, 0<k ∧ b=7*k)) ∧
    ¬ ∃ a, sameRatio (a,1) (2,7) := by
  refine ⟨fun a => by simp [sameRatio],?_,?_⟩
  · intro b pos
    constructor
    · rintro ⟨a,h⟩
      obtain ⟨k,p,_,r⟩ := (seventhRepresentatives a b pos).mp h
      exact ⟨k,p,r⟩
    · rintro ⟨k,p,r⟩
      exact ⟨2*k,(seventhRepresentatives _ b pos).mpr ⟨k,p,rfl,r⟩⟩
  · rintro ⟨a,h⟩
    obtain ⟨k,_,_,r⟩ := (seventhRepresentatives a 1 Nat.zero_lt_one).mp h
    omega

/-- 第181页行12–29。数目 m 不变，单位 u 增 k。总量的增量是 m·k，
恰在 m=1 时才同为 k（k 正）。两边同时乘 t 则始终保留商。 -/
theorem proportionalChange (u m k t : Nat) (pk : 0 < k) :
    measured (u+k) m = measured u m + k*m ∧
    (measured (u+k) m = measured u m + k ↔ m=1) ∧
    (0<u → 0<t → sameRatio (measured (t*u) m,t*u) (measured u m,u)) := by
  unfold measured
  refine ⟨Nat.add_mul _ _ _,?_,?_⟩
  · rw [Nat.add_mul]
    constructor
    · intro h
      exact Nat.mul_left_cancel pk ((Nat.add_left_cancel h).trans (Nat.mul_one k).symm)
    · rintro rfl; simp
  · intro _ _
    unfold sameRatio
    dsimp only
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

/-- 第181页行30至第182页行14。从一方取得更多到另一方失去一些，
尚未推出增量与减量相同。即使对称、从任一项可唯一恢复另一项，
并且一增一减，定积六就已是反例。 -/
theorem reverseOrder :
    let r := fun a b : Nat => a*b=6
    (∀ a b, r a b → r b a) ∧
    (∀ a b c, r a b → r a c → b=c) ∧
    (∀ a b c d, r a b → r c d → a<c → d<b) ∧
    ∃ a b c d, r a b ∧ r c d ∧ a<c ∧ a+b≠c+d := by
  dsimp only
  refine ⟨fun a b h => (Nat.mul_comm b a).trans h,?_,?_,⟨1,6,2,3,by decide⟩⟩
  · intro a b c hab hac
    have pa : 0<a := Nat.pos_of_ne_zero (fun h => by rw [h,Nat.zero_mul] at hab; contradiction)
    exact Nat.mul_left_cancel pa (hab.trans hac.symm)
  · intro a b c d hab hcd lt
    have pb : 0<b := Nat.pos_of_ne_zero (fun h => by rw [h,Nat.mul_zero] at hab; contradiction)
    apply Nat.lt_of_mul_lt_mul_left (a := c)
    rw [hcd,← hab]
    exact Nat.mul_lt_mul_of_pos_right lt pb

/-- 第182页行8–20。两次配对若能靠同额转移接通，和必相同。
反方向用第一边的差构造转移量，方向由大小决定。 -/
def transfer (a b c d : Nat) :=
  ∃ k : Nat, c=a+k ∧ b=d+k

theorem conservedSum (a b c d : Nat) :
    a+b=c+d ↔ transfer a b c d ∨ transfer c d a b := by
  constructor
  · intro h
    by_cases forward : a ≤ c
    · exact .inl ⟨c-a,by omega,by omega⟩
    · exact .inr ⟨a-c,by omega,by omega⟩
  · rintro (⟨k,first,second⟩|⟨k,first,second⟩) <;> omega

/-- 第182–184页。所有只在正的配对间作同额转移时不变的读数，
恰好是能从总和读回的读数。用 (1,s−1) 作总和 s 的代表。
回看正比所需的同比伸缩，改变许可的变换也改变了所能保留的量。 -/
theorem readsWhole {V : Type} (v : Nat → Nat → V) :
    (∀ a b c d, proper (a,b) → proper (c,d) → transfer a b c d → v a b=v c d) ↔
    ∃ f : Nat → V, ∀ a b, proper (a,b) → v a b=f (a+b) := by
  constructor
  · intro stay
    refine ⟨fun n => v 1 (n-1),fun a b ok => ?_⟩
    have pa : 0<a := ok.1
    have pb : 0<b := ok.2
    exact (stay 1 (a+b-1) a b ⟨Nat.zero_lt_one,show 0<a+b-1 by omega⟩
      ok ⟨a-1,by omega,by omega⟩).symm
  · rintro ⟨f,read⟩ a b c d pab pcd move
    rw [read _ _ pab,read _ _ pcd,(conservedSum a b c d).mpr (.inl move)]

/-- 第183页行9–29。正整数单位固定时余量至少一，不能任意接近。
总和 q 改分成 q(n+1)/(n+2) 与 q/(n+2)，两边始终为正且和已是 q。
任一给定的正分数最终大于后一份。 -/
theorem wholeAndApproach (q : Nat) (pq : 0<q) :
    (∀ a b : Nat, 0<b → a+b=q → a+1≤q) ∧
    (∀ n, q*(n+1)+q=q*(n+2) ∧ below (q*(n+1),n+2) (q,1) ∧
      below (q*(n+1),n+2) (q*(n+2),n+3)) ∧
    (∀ e, proper e → ∃ N, ∀ n, N≤n → below (q,n+2) e) ∧
    (∃ a b, a+b=q ∧ a=q) := by
  refine ⟨fun a b p eq => by omega,?_,?_,⟨q,0,rfl,rfl⟩⟩
  · intro n
    refine ⟨(Nat.mul_succ _ _).symm,?_,?_⟩
    · change q*(n+1)*1 < q*(n+2)
      rw [Nat.mul_one]
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) pq
    · change q*(n+1)*(n+3) < q*(n+2)*(n+2)
      rw [Nat.mul_assoc,Nat.mul_assoc]
      apply Nat.mul_lt_mul_of_pos_left _ pq
      rw [Nat.mul_succ (n+1) (n+2),Nat.succ_mul (n+1) (n+2)]
      omega
  · intro e pe
    refine ⟨q*e.2,fun n hn => ?_⟩
    exact Nat.lt_of_lt_of_le (show q*e.2<n+2 by omega) (Nat.le_mul_of_pos_left _ pe.1)

/-- 第183页行30至第184页行22。所谓「缺」须相对于同一整体说。
由 q 与其中一项可得另一项，连续作两次取补复原原项。不指定 q，
相同的这一项可有任意大的另一项。 -/
theorem twoDeficits (q a : Nat) (inside : a < q) :
    0 < q-a ∧ q-(q-a)=a ∧ a+(q-a)=q ∧
    (∀ b, a+b=q ↔ b=q-a) ∧
    ∀ n, ∃ r, a<r ∧ n<r-a := by
  exact ⟨by omega,by omega,by omega,fun b => by omega,
    fun n => ⟨a+n+1,by omega,by omega⟩⟩

/-- 第184页行23至第185页行15。每个正数 a 都可同自己，也可同
a+1 配成一个整体。两种配法都满足上一节的取补复原，只有前者
把数目与单位取成同一数。若整体事先已给定，这样的对角点还受奇偶限制。 -/
theorem diagonalChoice (a : Nat) (pa : 0<a) :
    (a+a-a=a ∧ a+a-(a+a-a)=a) ∧
    (a+(a+1)-a=a+1 ∧ a+(a+1)-(a+(a+1)-a)=a) ∧
    measured a (a+1) ≠ measured a a ∧
    ¬ ∃ b, b+b=a+(a+1) := by
  refine ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,
    fun eq => Nat.succ_ne_self _ (Nat.mul_left_cancel pa eq),?_⟩
  rintro ⟨b,h⟩; omega


/-- 第185–186页。若数目由单位给出为 g(u)，合量为 u·g(u)。
要求把单位放大 k 倍时合量放大 k² 倍，恰得 g(u)=u·g(1)
（u 正）。还需 g(1)=1 才得到数目即单位。 -/
theorem squareScaling (g : Nat → Nat) :
    (∀ u k, measured (u*k) (g (u*k)) = measured u (g u) * (k*k)) ↔
    ∀ u, 0<u → g u = u*g 1 := by
  constructor
  · intro law u pos
    have h := law 1 u
    unfold measured at h
    rw [Nat.one_mul,Nat.one_mul,Nat.mul_left_comm,Nat.mul_comm (g 1)] at h
    exact Nat.mul_left_cancel pos h
  · intro rule u k
    by_cases zero : u=0
    · simp [zero,measured]
    by_cases never : k=0
    · simp [never,measured]
    have pu := Nat.pos_of_ne_zero zero
    rw [rule u pu,rule (u*k) (Nat.mul_pos pu (Nat.pos_of_ne_zero never))]
    unfold measured
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

/-- 第185页行23至第186页行22。固定这个额外归一条件后，
一个单位所规定的合量为它的平方。取消归一条件，双倍平方也满足
相同的放大法且同样由输入唯一决定。 -/
theorem squareOrDouble (g : Nat → Nat) (one : g 1=1)
    (scale : ∀ u k, measured (u*k) (g (u*k)) = measured u (g u)*(k*k)) :
    (∀ u, measured u (g u)=u^2) ∧
    ∃ f : Nat → Nat, (∀ u k, measured (u*k) (f (u*k)) = measured u (f u)*(k*k)) ∧
      ∀ u, 0<u → measured u (f u) ≠ u^2 := by
  refine ⟨?_,⟨fun u => u*2,(squareScaling (fun u => u*2)).mpr (fun _ _ => rfl),?_⟩⟩
  · intro u
    by_cases z : u=0
    · simp [z,measured]
    rw [(squareScaling g).mp scale u (Nat.pos_of_ne_zero z),one,Nat.mul_one,
      Nat.pow_two]; rfl
  · intro u pu
    unfold measured
    rw [Nat.pow_two]
    intro eq
    have bad : u*2=u := Nat.mul_left_cancel pu eq
    omega

/-- 第187–188页附注，回用第129页的编码检验。以固定底数的幂
顺次作记号，底数大于一时能转写任意二元关系，底数为一时连数码的
同一都不能如实转写。因此即使转写无损，仍待说明某一种关系为何成立。 -/
theorem symbolicPowers (u : Nat) (pos : 0<u) :
    (∀ rel : Nat → Nat → Prop, ∃ r : Nat → Nat → Prop, ∀ a b,
      r (u^a) (u^b) ↔ rel a b) ↔ 1<u := by
  rw [preserveRelations (fun k => u^k)]
  constructor
  · intro inj
    by_cases hi : 1<u
    · exact hi
    have eq : u=1 := by omega
    have bad : 0=1 := inj 0 1 (by simp [eq])
    contradiction
  · intro hi i j eq
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact (Nat.ne_of_lt (Nat.pow_lt_pow_of_lt hi h) eq).elim
    · exact h
    · exact (Nat.ne_of_lt (Nat.pow_lt_pow_of_lt hi h) eq.symm).elim


/-! 第三篇，尺度，GW 11 第189–204页。先区分分别给定两方面与
一方足以规定另一方。再以单位和数目分开记录的模型，检查第203–204页
直接关系与特殊规定的关系可以怎样共存。 -/

/-- 第189–191页。只把质和量放在同一对象上，两面仍可各自变化。
反之若量的全体判据都可从质读出，则同质者的量就不能不同。后一个
条件比本章所说对同一个质容许有不同数量表现更强。 -/
theorem twoDescriptions {A Q : Type} (q : A → Q) (n : A → Nat) :
    ((∀ p : Nat → Prop, ∃ r : Q → Prop, ∀ a, r (q a) ↔ p (n a)) ↔
      ∀ a b, q a = q b → n a=n b) ∧
    (∃ a b c : Bool × Nat, a.1=b.1 ∧ a.2≠b.2 ∧ a.2=c.2 ∧ a.1≠c.1) := by
  refine ⟨⟨?_,?_⟩,⟨(false,0),(false,1),(true,0),by decide⟩⟩
  · intro all a b eq
    obtain ⟨r,h⟩ := all (fun k => n a=k)
    exact (h b).mp (eq ▸ (h a).mpr rfl : r (q b))
  · intro same p
    refine ⟨fun x => ∃ a, q a=x ∧ p (n a),fun b => ⟨?_,fun h => ⟨b,rfl,h⟩⟩⟩
    rintro ⟨a,eq,h⟩
    exact same a b eq ▸ h

/-- 第192–193页。把有一定尺度理解成在一段数值内仍保留原质，
超出即失去。任意一套起初保留、后来失去且不再恢复的离散记录
都给出唯一的上界。这里「不再恢复」另设，不从有变化推出来。 -/
theorem initialRange (q : Nat → Prop) [DecidablePred q] (start : q 0)
    (lost : ∃ n, ¬ q n) (closed : ∀ i j, i≤j → q j → q i) :
    ∃ k, (∀ n, q n ↔ n≤k) ∧ ∀ j, Knot q j ↔ j=k := by
  obtain ⟨n,last⟩ := lost
  obtain ⟨k,_,yes,no⟩ := aKnot q start n last
  have cut (m : Nat) : q m ↔ m≤k := by
    constructor
    · intro ok
      exact Nat.le_of_not_lt (fun gt => no (closed _ _ gt ok))
    · exact fun le => closed m k le yes
  refine ⟨k,cut,fun j => ?_⟩
  unfold Knot Limit
  rw [cut,cut]
  omega

/-- 第193页行1–20。比较两个量用同一正单位，换单位不改大小、
相等的判断。若原量为正，单位不同却不能给出同一读数。 -/
theorem measuringStick (a b u v : Nat) (pa : 0<a) (pu : 0<u) (pv : 0<v) :
    (below (a,u) (b,u) ↔ below (a,v) (b,v)) ∧
    (sameRatio (a,u) (b,u) ↔ sameRatio (a,v) (b,v)) ∧
    (sameRatio (a,u) (a,v) ↔ u=v) := by
  refine ⟨⟨fun h => Nat.mul_lt_mul_of_pos_right (Nat.lt_of_mul_lt_mul_right h) pv,
    fun h => Nat.mul_lt_mul_of_pos_right (Nat.lt_of_mul_lt_mul_right h) pu⟩,
    ⟨fun h => congrArg (· * v) (Nat.mul_right_cancel pu h),
     fun h => congrArg (· * u) (Nat.mul_right_cancel pv h)⟩,
    (otherTermMatters _ _ _ pa pu).1⟩

/-- 第193页行21至第194页行33。试把规则看成对外来量逐个作出
相同大小的反应。等差输入总得到同一增量，当且仅当输出是初值加
输入的固定倍数。仅有规则并不保证它是这种规则。 -/
theorem equalSteps (f : Nat → Nat) (v : Nat) :
    (∀ n, f (n+1)=f n+v) ↔ ∀ n, f n = f 0 + measured v n := by
  constructor
  · intro law n
    induction n with
    | zero => simp [measured]
    | succ n ih => rw [law,ih,sameUnit,Nat.add_assoc]; simp [measured]
  · intro form n
    rw [form (n+1),form n,sameUnit,Nat.add_assoc]; simp [measured]

/-- 第195页。等差增加一个单位时，平方这一例的相邻差是连续奇数。
因此同一规则仍可在相邻两次给出不同增量。它没有保持广延量和强度量
的同一读数，也没有按固定正比改变数目。 -/
theorem specifiedSteps (n : Nat) :
    (n+1)^2=n^2+(2*n+1) ∧
    (n+2)^2+(n^2)=(n+1)^2+(n+1)^2+2 ∧
    (¬ ∃ v, ∀ i : Nat, (i+1)^2=i^2+v) ∧
    (¬ ∃ k, ∀ i : Nat, i^2=measured k i) := by
  have step (i : Nat) : (i+1)^2=i^2+(2*i+1) := by
    rw [Nat.pow_two,Nat.pow_two,Nat.add_mul,Nat.mul_add]; omega
  refine ⟨step _,?_,?_,?_⟩
  · rw [step (n+1),step n]; omega
  · rintro ⟨v,h⟩
    have h₀ := h 0
    have h₁ := h 1
    rw [step 0] at h₀
    rw [step 1] at h₁
    omega
  · rintro ⟨k,h⟩
    have one : 1=k*1 := h 1
    have two : 4=k*2 := h 2
    omega

/-- 第195–197页。把一个质在不同外量上的反应看作记录。每个
关于质的判读都能从整张记录获得，当且仅当不同的质都能在记录上分开。
这是把质的全部意义放到它怎样规定量这一解释所需要的条件。 -/
theorem knownByRule {Q : Type} (respond : Q → Nat → Nat) :
    (∀ p : Q → Prop, ∃ read : (Nat → Nat) → Prop,
      ∀ q, read (respond q) ↔ p q) ↔
    ∀ a b, (∀ n, respond a n=respond b n) → a=b := by
  constructor
  · intro recover a b eq
    obtain ⟨read,h⟩ := recover (fun q => a=q)
    have same : respond a = respond b := funext eq
    exact (h b).mp (same ▸ (h a).mpr rfl : read (respond b))
  · intro sep p
    refine ⟨fun r => ∃ q, respond q=r ∧ p q,fun q => ⟨?_,fun h => ⟨q,rfl,h⟩⟩⟩
    rintro ⟨a,h,ha⟩
    exact sep a q (congrFun h) ▸ ha

/-- 第197页温度例。一处的相同读数可以来自不同规则。把两体都
取为幂反应，一体 u²，一体 u³，比较数随共同输入而变。这里的幂函数
只用来考察两张记录如何比较，经验比热定律不在证明范围之内。 -/
theorem unequalResponses (n : Nat) (pn : 0<n) :
    (1:Nat)^2=1^3 ∧ sameRatio (n^3,n^2) (n,1) ∧
      ¬ sameRatio (n^3,n^2) ((n+1)^3,(n+1)^2) := by
  have cube (k : Nat) : k^3=k*k^2 := by rw [Nat.pow_succ,Nat.mul_comm]
  refine ⟨rfl,?_,?_⟩
  · change n^3*1=n* n^2
    rw [Nat.mul_one,cube]
  · intro eq
    change n^3*(n+1)^2=(n+1)^3*n^2 at eq
    rw [cube,cube (n+1),Nat.mul_assoc,Nat.mul_assoc (n+1),Nat.mul_comm ((n+1)^2)] at eq
    exact Nat.ne_of_lt (Nat.lt_succ_self _) (Nat.mul_right_cancel
      (Nat.mul_pos (Nat.pow_pos pn) (Nat.pow_pos (Nat.succ_pos _))) eq)

/-- 第197页行34至第198页行35。若把所谓外来量也改成经过规定的
读数，究竟何时另一方仍由它决定？恰在前者读不出的差别也不引起后者
的差别时。只在实际出现的读数上定义关系，并单独检验其单值性。 -/
def jointlyRead {A : Type} (f g : A → Nat) (i j : Nat) :=
  ∃ x, f x=i ∧ g x=j

theorem twoResponses {A : Type} (f g : A → Nat) :
    (∀ i j k, jointlyRead f g i j → jointlyRead f g i k → j=k) ↔
    ∀ x y, f x=f y → g x=g y := by
  constructor
  · intro read x y eq
    exact read _ _ _ ⟨x,rfl,rfl⟩ ⟨y,eq.symm,rfl⟩
  · rintro compatible i j k ⟨x,hx,ex⟩ ⟨y,hy,ey⟩
    exact ex.symm.trans ((compatible x y (hx.trans hy.symm)).trans ey)

/-- 第199页。平方表在它实际出现的两轴读数上双向单值。
调换自变量的方向不会凭空补出没有出现的输入，如整数表右边的二。 -/
theorem rootOrSquare :
    let f := fun n : Nat => n
    let g := fun n : Nat => n^2
    (∀ i j k, jointlyRead f g i j → jointlyRead f g i k → j=k) ∧
    (∀ i j k, jointlyRead g f i j → jointlyRead g f i k → j=k) ∧
    ¬ ∃ j, jointlyRead g f 2 j := by
  dsimp only
  obtain ⟨_,unique,missing,_⟩ := branchCondition 1 Nat.zero_lt_one
  refine ⟨(twoResponses _ _).mpr (fun x y h => congrArg (· ^ 2) h),
    (twoResponses _ _).mpr ?_,?_⟩
  · intro x y eq
    exact unique (x^2) x y (by simp [parabola,Nat.pow_two])
      (by simpa [parabola,Nat.pow_two] using eq.symm)
  · rintro ⟨_,y,hy,_⟩
    exact missing ⟨y,by simpa [parabola,Nat.pow_two] using hy⟩


/-- 第199–201页。把同一正整数参数分别取二次与三次幂，所得
读数都随参数严格增加，也都在参数一处取一，却不是同一法则。
仅有先后、增减方向与单位值不足以决定采用哪种幂。 -/
theorem orderAndPower :
    ∃ f g : Nat → Nat, f 1=g 1 ∧ (∀ a b, a<b → f a<f b ∧ g a<g b) ∧
      (∀ k, f k=k*k ∧ g k=k*k*k) ∧ f 2 ≠ g 2 := by
  refine ⟨fun n => n*n,fun n => n*n*n,rfl,?_,fun _ => ⟨rfl,rfl⟩,by decide⟩
  intro a b h
  have pos : 0<b := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  have sq := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.le_of_lt h))
    (Nat.mul_lt_mul_of_pos_left h pos)
  exact ⟨sq,Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.le_of_lt sq))
    (Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos pos pos))⟩

/-- 第200页行16–35。与《哲学全书》§§267–271 中已核的换算对读。
若路程同比于时间平方，时间伸缩 k 倍使路程伸缩 k² 倍。另将距离
和周期分别放大 k²、k³ 倍，保持距离三次方和周期平方的比。两处都
先给关系，非从空间、时间的质推出指数。 -/
theorem twoLaws (s : Nat → Nat) (a b d t k : Nat)
    (fall : ∀ n, s n=a*(n*n)) (orbit : d*d*d=b*(t*t)) :
    s (t*k)=s t*(k*k) ∧
    (d*(k*k))*(d*(k*k))*(d*(k*k))=b*((t*(k*k*k))*(t*(k*k*k))) ∧
    (0<t → 0<d → 0<b ∧ sameRatio (d*d*d,t*t) (b,1) ∧
      (sameRatio (d*d*d,t*t) (1,b) ↔ b=1)) := by
  refine ⟨PhilosophyLean.HegelEncyclopedia.fallScaling fall t k,
    PhilosophyLean.HegelEncyclopedia.orbitScaling d t b k orbit,?_⟩
  intro pt pd
  have pb : 0<b := by
    have nonzero := Nat.mul_pos (Nat.mul_pos pd pd) pd
    rw [orbit] at nonzero
    exact Nat.pos_of_ne_zero (fun h => by rw [h,Nat.zero_mul] at nonzero; omega)
  refine ⟨pb,?_⟩
  unfold sameRatio
  dsimp only
  rw [Nat.mul_one,orbit,Nat.one_mul,Nat.mul_right_comm b]
  refine ⟨rfl,⟨?_,?_⟩⟩
  · intro eq
    have unit : b*b=1 := Nat.mul_right_cancel (Nat.mul_pos pt pt)
      (eq.trans (Nat.one_mul _).symm)
    have := Nat.le_mul_of_pos_left b pb
    omega
  · rintro rfl; simp

/-- 第202–203页。用单位 u、v 分别计量路程与时间。计数 n 取
平方时，合量之比随 n 改变，改以时间平方为分母得到的比由原来
两个单位决定。单位之间不随 n 改变的关系不等于每一时段走同样远。 -/
def pairOfMeasures (u v n : Nat) := (measured u (n*n),measured v n)

theorem countAndUnits (u v : Nat) (pu : 0<u) (pv : 0<v) :
    (∀ n, 0<n → sameRatio ((pairOfMeasures u v n).1,(pairOfMeasures u v n).2^2) (u,v*v)) ∧
    (∀ m n, 0<m → 0<n →
      (sameRatio (pairOfMeasures u v m) (pairOfMeasures u v n) ↔ m=n)) ∧
    (pairOfMeasures u v 2).1 ≠ (pairOfMeasures u v 1).1 * 2 := by
  refine ⟨?_,?_,?_⟩
  · intro n _
    change u*(n*n)*(v*v)=u*((v*n)^2)
    rw [Nat.pow_two,show v*n*(v*n)=v*v*(n*n) from (ratios v 0 n).2,Nat.mul_assoc,
      Nat.mul_comm (n*n)]
  · intro m n pm pn
    constructor
    · intro eq
      change u*(m*m)*(v*n)=u*(n*n)*(v*m) at eq
      have factor (i j : Nat) : u*(i*i)*(v*j)=i*((u*v)*(i*j)) := by
        simp only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]
      rw [factor m n,factor n m,Nat.mul_comm n m] at eq
      exact Nat.mul_right_cancel (Nat.mul_pos (Nat.mul_pos pu pv) (Nat.mul_pos pm pn)) eq
    · rintro rfl; rfl
  · change u*4 ≠ u*1*2
    omega

/-- 第203页。一个单位时刻的读数不足以说明后面的数目规则。
线性和平方两种数目在单位处一致，以后各个整数时刻却不同。 -/
theorem oneTimeUnit (u v : Nat) (pu : 0<u) :
    pairOfMeasures u v 1=(measured u 1,measured v 1) ∧
    ∀ n, 1<n → measured u n < (pairOfMeasures u v n).1 := by
  refine ⟨rfl,fun n big => ?_⟩
  have gt := Nat.mul_lt_mul_of_pos_right big (Nat.lt_trans Nat.zero_lt_one big)
  rw [Nat.one_mul] at gt
  exact Nat.mul_lt_mul_of_pos_left gt pu

/-- 第204页。若两套说明都以第一个时刻的数目为一，同一批全部
合量就能唯一反求单位与每一时刻的数目。无此约定，将倍数从一边
转移到另一边会保留全部读数。既证分解的条件，也检验取消条件的后果。 -/
theorem separateMeasures (u v : Nat) (pu : 0<u) (a b : Nat → Nat)
    (ha : a 1=1) (hb : b 1=1) :
    ((∀ n, measured u (a n)=measured v (b n)) ↔ (u=v ∧ ∀ n, a n=b n)) ∧
    (∃ w, w≠u ∧ ∀ n, measured w (a n)=measured u (2*a n)) := by
  refine ⟨⟨?_,?_⟩,⟨u*2,by omega,fun n => (ratios u (a n) 2).1⟩⟩
  · intro agree
    have eq := agree 1
    rw [ha,hb] at eq
    simp only [measured,Nat.mul_one] at eq
    refine ⟨eq,fun n => ?_⟩
    have all := agree n
    rw [← eq] at all
    exact Nat.mul_left_cancel pu all
  · rintro ⟨rfl,h⟩ n
    rw [h]

end PhilosophyLean.HegelLogic.InfiniteMath

namespace PhilosophyLean.HegelEncyclopedia.DeterminateBeing

/-! GW 20，§§84、87–111，页121、124–142。以第三版《哲学全书》自身的行文为限。
§88 的评注共有五项。第 3 项分析表象，第 4 项反省句式，第 5 项对读
“从无生无”。§89 评注才明说发生和消灭是变的两种方式。下文用 Bool 作
有、无两个位置的标记。它们的差别是读者据词项作的区分，不能倒用为纯有
自身已经包含的内容。所有涉及步数的构造只检验推移条件，不把逻辑推演
解释为事物在时间中的先后。 -/

variable {X P V Q : Type}

/-- §84、§§87–88，页121、124–125。若过渡的起点可以按内容任意替换，
两个空位置之间的过渡也能把目标自身当起点。于是排除自返的过渡无法
只由所列空规定认出。此处只要求在起点替换，并未预设目标由起点唯一决定。 -/
theorem emptyOrigin (d : P → X → Prop) (step : X → X → Prop) {x y : X}
    (ex : ∀ p, ¬ d p x) (ey : ∀ p, ¬ d p y)
    (byContent : ∀ a b c, (∀ p, d p a ↔ d p b) → step a c → step b c) :
    (step x y → step y y) ∧ (step y x → step x x) := by
  have same (p : P) : d p x ↔ d p y :=
    ⟨fun h => (ex p h).elim, fun h => (ey p h).elim⟩
  exact ⟨byContent x y y same, byContent y x x (fun p => (same p).symm)⟩

/-- §88 第 3 项，页126–127。要求分析同一个表象。分开找到两个例子还
得不到共同的例子。若已给出共同例子，人也可能只注意到别的表象，
因而错过眼前的例证。两项的共现只检验“同一个”，不穷尽“不可分”。 -/
theorem inOnePresentation :
    (∃ a b : Bool → Prop, (∃ x, a x) ∧ (∃ y, b y) ∧ ¬ ∃ z, a z ∧ b z) ∧
    (∃ a b seen : Bool → Prop, (∃ z, a z ∧ b z) ∧ (∃ t, seen t) ∧
        ¬ ∃ u, seen u ∧ a u ∧ b u) := by
  refine ⟨⟨(· = true), (· = false), ⟨true,rfl⟩, ⟨false,rfl⟩, ?_⟩,
    ⟨(· = true), fun _ => True, (· = false), ⟨true,rfl,trivial⟩, ⟨false,rfl⟩, ?_⟩⟩
  · rintro ⟨_,rfl,h⟩
    cases h
  · rintro ⟨_,rfl,h,_⟩
    cases h

/-- §88 第 3 项，页127行12–20。以一件事的有限分项作“开端”的例子。
把已经具备的和仍待具备的分项分开，则既已开始又未完成，恰要求现有
分项能作非空的真部分。只从这点看不出余下的分项以后会不会完成。
这个例子有意预设了具体分项，不能用来充当纯有向无过渡的根据。 -/
theorem notYet (done : X → Prop) :
    ((∃ x, done x) ∧ ¬ (∀ y, done y)) ↔
      ∃ x y, done x ∧ ¬ done y ∧ x ≠ y ∧
        ∃ finish stay : X → Prop, (∀ a, done a → finish a ∧ stay a) ∧
          (∀ a, finish a) ∧ ¬ stay y := by
  constructor
  · rintro ⟨⟨x,hx⟩,unfinished⟩
    have missing : ∃ y, ¬ done y := by
      apply Classical.byContradiction
      intro none
      exact unfinished fun y => Classical.byContradiction fun h => none ⟨y,h⟩
    obtain ⟨y,hy⟩ := missing
    exact ⟨x,y,hx,hy,fun eq => hy (eq ▸ hx),fun _ => True,done,
      fun _ h => ⟨trivial,h⟩,fun _ => trivial,hy⟩
  · rintro ⟨x,y,hx,hy,_⟩
    exact ⟨⟨x,hx⟩,fun finished => hy (finished y)⟩

/-- §88 第 4 项和 §89，页127–129。将一次有向推移留下的两个环节表为
无序取值。恰在两端能互换而不改变判读时，判读才可以只取决于这批环节。 -/
def occurs (a b x : X) : Prop := x = a ∨ x = b

theorem orderForgotten (test : X → X → Prop) :
    (∃ read : (X → Prop) → Prop, ∀ a b, read (occurs a b) ↔ test a b) ↔
      ∀ a b, test a b → test b a := by
  constructor
  · rintro ⟨read,ok⟩ a b h
    have rev : occurs a b = occurs b a :=
      funext fun _ => propext ⟨Or.symm,Or.symm⟩
    exact (ok b a).mp (rev ▸ (ok a b).mpr h)
  · intro sym
    refine ⟨fun s => ∃ a b, (∀ x, s x ↔ occurs a b x) ∧ test a b, ?_⟩
    intro a b
    constructor
    · rintro ⟨c,d,same,h⟩
      have ha := (same a).mp (Or.inl rfl)
      have hb := (same b).mp (Or.inr rfl)
      have hc := (same c).mpr (Or.inl rfl)
      have hd := (same d).mpr (Or.inr rfl)
      unfold occurs at ha hb hc hd
      rcases ha with hac | had <;> rcases hb with hbc | hbd
      · subst a; subst b
        rcases hd with rfl | rfl <;> exact h
      · exact hac.symm ▸ hbd.symm ▸ h
      · exact had.symm ▸ hbc.symm ▸ sym c d h
      · subst a; subst b
        rcases hc with rfl | rfl <;> exact h
    · exact fun h => ⟨a,b,fun _ => Iff.rfl,h⟩

/-- §88 第 5 项，页128行10–22。约定 false 为无，true 为有。
“从无只得无”与“有只能由有而来”同向，均未排除消灭。后文重述为
“从有只得有”时才补齐相反方向。此二值检验不排除两种具体事物的变化。 -/
theorem fromNothing :
    (∀ a b : Bool, (a = false → b = false) ↔ (b = true → a = true)) ∧
    (∃ a b : Bool, (a = false → b = false) ∧ (b = true → a = true) ∧ a ≠ b) ∧
    (∀ a b : Bool, ((a = false → b = false) ∧ (a = true → b = true)) ↔ a = b) := by
  refine ⟨?_,⟨true,false,by decide⟩,?_⟩ <;> intro a b <;> cases a <;> cases b <;> decide

/-- §§88–89。把向对方过渡写成交换时，没有一端能停在自身。若结果要
在交换前后不变，则两端在结果中必须同值。两端都出现的记录符合这一要求，
也与空记录不同。仅凭记录不能以尊重交换的方式特选其中一端。 -/
theorem restAndSelection :
    (∀ b : Bool, (!b) ≠ b) ∧
    (∀ f : Bool → V, (∀ b, f (!b) = f b) ↔ ∀ a b, f a = f b) ∧
    (∀ b x : Bool, occurs b (!b) x) ∧
    ¬ ∃ choose : (Bool → Prop) → Bool,
      ∀ p, choose (fun b => p (!b)) = !(choose p) := by
  refine ⟨fun b => by cases b <;> decide, ?_, ?_, ?_⟩
  · intro f
    constructor
    · intro stable a b
      cases a <;> cases b
      · rfl
      · exact stable true
      · exact stable false
      · rfl
    · exact fun same b => same _ _
  · intro b x
    cases b <;> cases x <;> unfold occurs <;> decide
  · rintro ⟨choose,equivariant⟩
    have h : choose (fun _ => True) = !(choose (fun _ => True)) := equivariant (fun _ => True)
    revert h; cases choose (fun _ => True) <;> decide

/-! 页129行19–26。黑格尔以简单的自身统一说明何以取“有”的形式。
前两条证明限于略去方向和保留两项的条件。它们既未由矛盾推出静止，
也未由不变性推出定在以有为形式。后一选择须说明何以打破交换的对称。
§90 称定在的直接规定性为质，反映到自身的定在为某物。 -/

/-- §§91–92，页130。把质的外部界限与实际变化分开。一个有限过程若从
具有某质的一端到达不具该质的一端，过程中必能找到一次直接越界。 -/
inductive Route (r : X → X → Prop) : X → X → Prop
  | stay (x) : Route r x x
  | more {x y z} : r x y → Route r y z → Route r x z

theorem aCrossing {r : X → X → Prop} (p : X → Prop) {x z : X}
    (path : Route r x z) (inside : p x) (outside : ¬ p z) :
    ∃ a b, Route r x a ∧ r a b ∧ Route r b z ∧ p a ∧ ¬ p b := by
  induction path with
  | stay _ => exact (outside inside).elim
  | @more x y z xy rest ih =>
    by_cases py : p y
    · obtain ⟨a,b,xa,ab,bz,pa,nb⟩ := ih py outside
      exact ⟨a,b,.more xy xa,ab,bz,pa,nb⟩
    · exact ⟨x,y,.stay x,xy,rest,inside,py⟩

/-- 即使处处都有异项可转向，同一质也可在每条路上一直保留。
第一分量给出内外，第二分量有真的变化。 -/
theorem boundedWithoutLoss :
    ∃ (p : Bool × Bool → Prop) (r : Bool × Bool → Bool × Bool → Prop),
      (∃ x, p x) ∧ (∃ z, ¬ p z) ∧ (∀ x, ∃ y, x ≠ y ∧ r x y) ∧
      ∀ x z, Route r x z → p x → p z := by
  refine ⟨fun x => x.1 = true,fun x y => x.1 = y.1 ∧ x.2 ≠ y.2,
    ⟨(true,false),rfl⟩,⟨(false,false),by decide⟩,?_,?_⟩
  · rintro ⟨a,b⟩
    refine ⟨(a,!b),?_⟩
    cases a <;> cases b <;> decide
  · intro x z path px
    induction path with
    | stay _ => exact px
    | more h _ ih => exact ih (h.1.symm.trans px)

/-- §§93–94，页130–131。只要求每次仍可从某物走向另一个某物。
由局部的存在条件构造任意给定长度的过程，尚不用选择一条无穷序列。 -/
def steps (r : X → X → Prop) : Nat → X → X → Prop
  | 0, x, z => x = z
  | n+1, x, z => ∃ y, r x y ∧ x ≠ y ∧ steps r n y z

theorem alwaysAnother (p : X → Prop) (r : X → X → Prop)
    (again : ∀ x, p x → ∃ y, r x y ∧ x ≠ y ∧ p y) (n : Nat) :
    ∀ x, p x → ∃ y, steps r n x y ∧ p y := by
  induction n with
  | zero => exact fun x h => ⟨x,rfl,h⟩
  | succ n ih =>
    intro x hx
    obtain ⟨y,hxy,d,hy⟩ := again x hx
    obtain ⟨z,go,hz⟩ := ih y hy
    exact ⟨z,⟨y,hxy,d,go⟩,hz⟩

/-- §§94–95。两项轮替已给出任意长度。相对于对方都作他者，不能保证
再取他者就回到原项。在对称关系上，二步必回原项恰要求每项至多有一个他者。 -/
theorem otherOfAnOther (r : X → X → Prop) (sym : ∀ a b, r a b → r b a) :
    ((∀ a b c, r a b → r b c → a = c) ↔ (∀ a b c, r a b → r a c → b = c)) ∧
    (∀ n, ∃ z, steps (fun x y : Bool => x ≠ y) n false z) ∧
    (∃ a b c : Nat, a ≠ b ∧ b ≠ c ∧ a ≠ c) := by
  refine ⟨⟨fun back a b c ab ac => back b a c (sym _ _ ab) ac,
    fun only a b c ab bc => only b a c (sym _ _ ab) bc⟩,?_,⟨0,1,2,by decide⟩⟩
  intro n
  have again (x : Bool) (_ : True) : ∃ y, x ≠ y ∧ x ≠ y ∧ True :=
    ⟨!x,by cases x <;> decide⟩
  obtain ⟨z,h,_⟩ := alwaysAnother (fun _ => True) (fun x y : Bool => x ≠ y) again n false trivial
  exact ⟨z,h⟩

/-- §95，页131–133。若两边各指互斥而非空的范围，各自就都能在另一边
找到界外者。这检验黑格尔所说“特殊者”的条件，不把有限解作元素数有限。 -/
def boundedBy (p q : X → Prop) := ∃ x y, p x ∧ q y ∧ ¬ p y

theorem dualLimit (p q : X → Prop) (disjoint : ∀ x, p x → ¬ q x) :
    ((∃ x, p x) ∧ (∃ y, q y)) ↔ boundedBy p q ∧ boundedBy q p := by
  constructor
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    exact ⟨⟨x,y,hx,hy,fun py => disjoint y py hy⟩,⟨y,x,hy,hx,disjoint x hx⟩⟩
  · rintro ⟨⟨x,y,hx,hy,_⟩,_⟩
    exact ⟨⟨x,hx⟩,⟨y,hy⟩⟩

/-- §95，页132–133。若交换两项不改变组合的结果，且交换也保留
“这一项在结果中维持原状”的判据，则两项同保同失。黑格尔反对用酸碱
中和说明真无限，要求只有有限被扬弃。要取得这种不对称须有不同的根据。 -/
theorem noNeutralisation (join : X → X → V) (kept : X → V → Prop)
    (comm : ∀ x y, join x y = join y x) (swap : X → X) {a b : X}
    (ab : swap a = b) (ba : swap b = a)
    (invariant : ∀ x y, kept x (join x y) ↔ kept (swap x) (join (swap x) (swap y))) :
    kept a (join a b) ↔ kept b (join a b) := by
  have h := invariant a b
  rw [ab,ba,comm b a] at h
  exact h

end PhilosophyLean.HegelEncyclopedia.DeterminateBeing

namespace PhilosophyLean.HegelEncyclopedia.QualityAndQuantity

/-! GW 20，页133–142。第133页行25（f0123）在本地 XML 中止于 und；
同源 HTML 也没有 §96 后半句。核 ETH-Bibliothek Zürich, Rar 41679，
Heidelberg 1830 年第三版原书第113页 §96 文字层（doi:10.3931/e-rara-91779），
并对照 hegel-system.de/de/werke/08/08-01.htm 的 §96 正文，不取 Zusatz。
两处均接出否定者的自身关系、一及排斥他者。转录缺文在此注明，未回填，
也不据 OCR 确定原刊逐字拼写。下文把“一”的规定和诸一所在位置分开。 -/

variable {X V Q : Type}

/-- §§96–98，页133–134。位置按相异互斥。若只看每个位置上的规定，
互斥关系在规定 q 上表现成自我关系，恰在有两个不同位置都具 q 时。 -/
def viewedExclusion (mark : X → Q) (a b : Q) :=
  ∃ x y, mark x = a ∧ mark y = b ∧ x ≠ y

theorem selfRelationOfMany (mark : X → Q) (q : Q) (x : X) (hx : mark x = q) :
    (viewedExclusion mark q q ↔ ∃ y, mark y = q ∧ y ≠ x) ∧
    ¬ viewedExclusion (fun _ : Unit => q) q q := by
  constructor
  · constructor
    · rintro ⟨u,v,hu,hv,ne⟩
      by_cases h : u = x
      · exact ⟨v,hv,fun e => ne (h.trans e.symm)⟩
      · exact ⟨u,hu,h⟩
    · rintro ⟨y,hy,ne⟩
      exact ⟨y,x,hy,hx,ne⟩
  · rintro ⟨⟨⟩,⟨⟩,_,_,ne⟩
    exact ne rfl

/-- §§98–99，页134–136。若任何两处相排斥的位置在某种判读中相同，
则无论取多少个位置，都可取同一个单位。反向证明把任意两个位置放到
同一个有限整体中。这里用自然数给位置编号，未由自为存在导出位置。 -/
theorem sharedUnit (kind : Nat → Q) :
    (∀ a b, a ≠ b → kind a = kind b) ↔
    ∀ n : Nat, ∃ q, ∀ i, i < n → kind i = q := by
  constructor
  · intro same n
    refine ⟨kind 0,fun a _ => ?_⟩
    by_cases h : a = 0
    · exact congrArg kind h
    · exact same _ _ h
  · intro together a b _
    obtain ⟨q,h⟩ := together (a+b+1)
    exact (h a (by omega)).trans (h b (by omega)).symm

/-- §§99–100，页135–136。一次改量不改质只在所取区间内有效。若每个
相邻量上都保持质，归纳便令这一质处处相同。若质量变化确有两端可比，
就能定位发生变化的某个相邻处。后者也将用于 §§108–109。 -/
theorem adjacentChange (quality : Nat → Q) (i k : Nat) :
    (∀ j, j < k → quality (i+j) = quality (i+j+1)) ↔
       ∀ j, j ≤ k → quality i = quality (i+j) := by
  constructor
  · intro same j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro lim
      exact (ih (Nat.le_of_succ_le lim)).trans (same j lim)
  · intro fixed j lt
    exact (fixed j (Nat.le_of_lt lt)).symm.trans (fixed (j+1) lt)

/-- §§100–102，页136–138。用同一单位的若干个数来记录一个整体。
每一层都能数出有限个单位，任选层数之后还可把每单位二分。这里的单位
是相对所选分法而言的。此例不主张已经构造了实数连续统或物理原子。 -/
def count : List Nat → Nat
  | [] => 0
  | x :: xs => x + count xs

theorem equalBlocks (n u : Nat) : count (List.replicate n u) = n*u := by
  induction n with
  | zero => exact (Nat.zero_mul u).symm
  | succ n ih =>
    change u + count (List.replicate n u) = (n+1)*u
    rw [ih,Nat.succ_mul,Nat.add_comm]

theorem finerWhole (n : Nat) (pn : 0 < n) (d : Nat) :
    n*2^d < n*2^(d+1) ∧
    count (List.replicate (n*2^d) 2) =
      count (List.replicate (n*2^(d+1)) 1) := by
  have pos : 0 < n*2^d := Nat.mul_pos pn (Nat.pow_pos (by decide))
  rw [equalBlocks,equalBlocks,Nat.mul_one,Nat.pow_succ,← Nat.mul_assoc]
  exact ⟨by omega,rfl⟩

/-- §102，页137行11至页138行24。对有限的非空数列按原次序检查，
先问各项是否相等，再问相等的项值是否等于项数。给出的三种形状
只穷尽这样的分类问题，尚未穷尽一切可能的算术运算。 -/
theorem rowsOfNumbers (row : List Nat) (nonempty : row ≠ []) :
    (∃ x y, x ∈ row ∧ y ∈ row ∧ x ≠ y) ∨
    (∃ u, row = List.replicate row.length u ∧ row.length ≠ u) ∨
    row = List.replicate row.length row.length := by
  cases row with
  | nil => exact (nonempty rfl).elim
  | cons a xs =>
    by_cases various : ∃ x y, x ∈ a::xs ∧ y ∈ a::xs ∧ x ≠ y
    · exact Or.inl various
    have uniform : ∀ x, x ∈ a::xs → x = a := fun x hx =>
      Classical.byContradiction (fun h => various ⟨x,a,hx,List.mem_cons_self _ _,h⟩)
    have flat (ys : List Nat) (h : ∀ x, x ∈ ys → x = a) :
        ys = List.replicate ys.length a := by
      induction ys with
      | nil => rfl
      | cons b bs ih =>
        change b::bs = a::List.replicate bs.length a
        have head := h b (List.mem_cons_self _ _)
        have tail := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
        exact (congrArg (fun c => c::bs) head).trans (congrArg (List.cons a) tail)
    have e := flat (a::xs) uniform
    by_cases square : (a::xs).length = a
    · exact Or.inr (Or.inr (e.trans (congrArg (List.replicate (a::xs).length) square.symm)))
    · exact Or.inr (Or.inl ⟨a,e,square⟩)

/-- §102。数一、交换单位和份数、二者相等而成平方均可在同一加法
定义下计算。反过来，即使总数是平方，原来的数列也不必具有平方形式。 -/
theorem arithmeticReadings (n u : Nat) :
    count (List.replicate n 1) = n ∧
    count (List.replicate n u) = count (List.replicate u n) ∧
    count (List.replicate n n) = n^2 ∧
    count [1,3] = count (List.replicate 2 2) ∧
    (∀ m a, [1,3] ≠ List.replicate m a) := by
  refine ⟨(equalBlocks n 1).trans (Nat.mul_one n),
    (equalBlocks n u).trans ((Nat.mul_comm n u).trans (equalBlocks u n).symm),
    (equalBlocks n n).trans (Nat.pow_two n).symm,rfl,?_⟩
  intro m a eq
  have len := congrArg List.length eq
  rw [List.length_replicate] at len
  change 2 = m at len
  subst m
  change [1,3] = [a,a] at eq
  have ha := List.cons.inj eq
  have impossible := ha.1.trans (List.cons.inj ha.2).1.symm
  cases impossible

/-- §102 末。按相同规定作逆运算有定义域条件。正单位的份数可唯一读回，
零单位丧失唯一性，而自然数二没有平方根。三种“负运算”不能一概当作
全域函数。作者此处只说有相应的分解，没有列举这些限制。 -/
theorem resolution (u : Nat) :
    ((∀ i j, count (List.replicate i u) = count (List.replicate j u) → i = j)
      ↔ 0 < u) ∧ ¬ ∃ n : Nat, n^2 = 2 := by
  constructor
  · constructor
    · intro cancel
      cases u with
      | zero => exact (Nat.zero_ne_one (cancel 0 1 rfl)).elim
      | succ u => exact Nat.succ_pos _
    · intro pos i j eq
      rw [equalBlocks,equalBlocks] at eq
      exact Nat.mul_right_cancel pos eq
  · rintro ⟨n,h⟩
    rw [Nat.pow_two] at h
    by_cases large : 2 ≤ n
    · have := Nat.mul_le_mul large large
      omega
    · have bound : n ≤ 1 := by omega
      have := Nat.mul_le_mul bound bound
      omega

end PhilosophyLean.HegelEncyclopedia.QualityAndQuantity

namespace PhilosophyLean.HegelEncyclopedia.QualityAndQuantity

variable {X Q : Type}

/-- §§103–104，页139。每一个广延的单位合计可读作一个度数。
若换了单位，每点的度数可以相同而广延合计不同。第二项只要一个正度，
不把“度”本身定义成各单位的集合。 -/
theorem degreesInUnits (u v : Nat) (pu : 0 < u) :
    (∀ i j, count (List.replicate i u) = count (List.replicate j u) ↔ i = j) ∧
    ((∀ i, count (List.replicate i u) = count (List.replicate i v)) ↔ u = v) := by
  constructor
  · intro i j
    exact ⟨(resolution u).1.mpr pu i j,fun e => congrArg (fun n => count (List.replicate n u)) e⟩
  · constructor
    · intro same
      have one := same 1
      rw [equalBlocks,equalBlocks,Nat.one_mul,Nat.one_mul] at one
      exact one
    · rintro rfl _
      rfl

/-- §104。外在参照与可以无穷超过并非同一条件。若每个读数都能被
另一个读数超过，归纳可超过任意自然数界。只要求能和另一个不同的读数
相比较时，上下两个相邻刻度已经够用。 -/
theorem moreThanComparison (read : X → Nat) (start : X)
    (larger : ∀ x, ∃ y, read x < read y) :
    (∀ n, ∃ y, n < read y) ∧
    (∃ f : Bool → Nat, (∀ a, ∃ b, f a ≠ f b) ∧ ∃ t, ∀ a, f a ≤ f t) := by
  constructor
  · intro n
    induction n with
    | zero =>
      obtain ⟨y,h⟩ := larger start
      exact ⟨y,Nat.lt_of_le_of_lt (Nat.zero_le _) h⟩
    | succ n ih =>
      obtain ⟨y,h⟩ := ih
      obtain ⟨z,k⟩ := larger y
      exact ⟨z,Nat.lt_of_le_of_lt h k⟩
  · exact ⟨fun a => if a then 1 else 0,fun a => ⟨!a,by cases a <;> decide⟩,
      true,fun a => by cases a <;> decide⟩

/-- §§105–106，页140。只比较分母为正的自然数对。若一个判读在两项
同比例放大时不变，则在任何等比的两对数上都相同。证明将两对放到共同
分母。反之只需证明放大前后等比。这个不变量还未指定哪一个比对应某质。 -/
theorem readByRatio (read : Nat → Nat → Q) :
    (∀ a b k, 0 < b → 0 < k → read (a*k) (b*k) = read a b) ↔
    (∀ a b c d, 0 < b → 0 < d → a*d = c*b → read a b = read c d) := by
  constructor
  · intro scale a b c d hb hd same
    calc
      read a b = read (a*d) (b*d) := (scale a b d hb hd).symm
      _ = read (c*b) (d*b) := by rw [same,Nat.mul_comm b d]
      _ = read c d := scale c d b hd hb
  · intro ratio a b k hb hk
    exact ratio _ _ _ _ (Nat.mul_pos hb hk) hb (by rw [Nat.mul_assoc,Nat.mul_comm k b])

/-- §§107–109，页141。若一段按单位增加的过程最后已经改变了质，可取
第一次失去原质的位置。此前每一步都在旧尺度内。质在每个位置都有判定
是此处用全函数作模型时所加的条件。 -/
theorem firstLoss (quality : Nat → Q) (i k : Nat)
    (lost : quality (i+k) ≠ quality i) :
    ∃ j, j < k ∧ (∀ h, h ≤ j → quality (i+h) = quality i) ∧
      quality (i+j+1) ≠ quality i := by
  have sub : ∃ n, n ≤ k ∧ quality (i+n) ≠ quality i := ⟨k,Nat.le_refl _,lost⟩
  clear lost
  induction k with
  | zero =>
    obtain ⟨n,h,ne⟩ := sub
    have e : n = 0 := by omega
    subst n
    exact (ne rfl).elim
  | succ k ih =>
    by_cases old : ∀ j, j < k → quality (i+j) = quality (i+j+1)
    · have same := (adjacentChange quality i k).mp old
      refine ⟨k,Nat.lt_succ_self _,fun h le => (same h le).symm,?_⟩
      obtain ⟨n,le,ne⟩ := sub
      by_cases early : n ≤ k
      · exact (ne (same n early).symm).elim
      · have e : n = k+1 := by omega
        subst n
        exact ne
    · have earlier : ∃ n, n ≤ k ∧ quality (i+n) ≠ quality i := by
        apply Classical.byContradiction
        intro no
        exact old ((adjacentChange quality i k).mpr
          (fun j hj => Classical.byContradiction (fun ne => no ⟨j,hj,Ne.symm ne⟩)))
      obtain ⟨j,jk,h,b⟩ := ih earlier
      exact ⟨j,Nat.lt.step jk,h,b⟩

/-- §§109–110，页141–142。以范围而非全函数表示各个尺度。在这些范围中，
“任一旧尺度之外总另有尺度”恰要求这些范围无遗漏。
只需先有一个已知尺度。反例中原尺度内仍容许增加，却留下了无尺度的量。 -/
theorem everyExcess (covers : Q → Nat → Prop) (start : Q) :
    ((∀ n, ∃ a, covers a n) ↔
      ∀ a n, ¬ covers a n → ∃ b, b ≠ a ∧ covers b n) ∧
    (∃ m : Unit → Nat → Prop, m () 0 ∧ m () 1 ∧ ¬ ∃ b, m b 2) := by
  refine ⟨⟨?_,?_⟩,⟨fun _ n => n < 2,by decide,by decide,?_⟩⟩
  · intro total a n out
    obtain ⟨b,h⟩ := total n
    exact ⟨b,fun e => out (e ▸ h),h⟩
  · intro beyond n
    by_cases h : covers start n
    · exact ⟨start,h⟩
    · obtain ⟨b,_,hb⟩ := beyond start n h
      exact ⟨b,hb⟩
  · rintro ⟨_,h⟩
    exact (Nat.lt_irrefl 2) h

/-- §111，页142。按“量受质规定、质在量上显现”检验一条中介路径。
把质经过一个量引回质。若每项质都能返回自身，并且没有通到别的质的
路径，恰好每项质都有实例且不同质的量域互不相交。这里检验一种解释，
原文称此前的直接性已扬弃，尚须说明为什么结果具有本质的反思形式。 -/
theorem throughQuantity (covers : Q → Nat → Prop) :
    (∀ a b, (∃ n, covers a n ∧ covers b n) ↔ a = b) ↔
      ((∀ a, ∃ n, covers a n) ∧ ∀ a b n, covers a n → covers b n → a = b) := by
  constructor
  · intro back
    constructor
    · intro a
      obtain ⟨n,h,_⟩ := (back a a).mpr rfl
      exact ⟨n,h⟩
    · exact fun a b n ha hb => (back a b).mp ⟨n,ha,hb⟩
  · rintro ⟨realized,disjoint⟩ a b
    constructor
    · rintro ⟨n,ha,hb⟩
      exact disjoint a b n ha hb
    · rintro rfl
      obtain ⟨n,h⟩ := realized a
      exact ⟨n,h,h⟩

/-- §§108–111。两种返回不能相混。任一质若容许两个不同量，依质便
无法回取原量。这与量域无遗漏、互不交叠、每个质均可经量返回相容。
实例用零、正数两个范围。所失的是量值的唯一性，不是质的规定。 -/
theorem unequalReturns :
    ∃ covers : Bool → Nat → Prop,
      (∀ n, ∃ q, covers q n) ∧
      (∀ a b, (∃ n, covers a n ∧ covers b n) ↔ a = b) ∧
      ¬ (∀ i j, (∃ q, covers q i ∧ covers q j) → i = j) := by
  let covers : Bool → Nat → Prop := fun q n => decide (0 < n) = q
  refine ⟨covers,fun n => ⟨_,rfl⟩,(throughQuantity covers).mpr ⟨?_,?_⟩,?_⟩
  · intro a
    cases a
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  · intro a b n ha hb
    exact ha.symm.trans hb
  · intro back
    exact (by decide : (1:Nat) ≠ 2) (back 1 2 ⟨true,rfl,rfl⟩)

end PhilosophyLean.HegelEncyclopedia.QualityAndQuantity

namespace PhilosophyLean.HegelLogic.RealMeasure

open PhilosophyLean.HegelLogic
open PhilosophyLean.HegelLogic.Quantum
open PhilosophyLean.HegelLogic.InfiniteMath

/-! GW 11，1812 年《存在论》末两章及 1813 年《本质论》开篇。

第205–215页。先比较同一物的读数如何保持，再比较它和不同对象
发生的实际关系。第213页的交换条件提供了反查第208页「共同单位」
的一条途径。下文只重构本卷所述前提，不作化学和力学的经验验证。
本节以正整数单位处理计量，比较分数沿用交叉相乘。 -/

variable {A B X : Type}

/-- 第206–207、214–215页。先暂取重量可加、体积可加。各物用
相同单位计一份体积的重量，分别取 u、v 份。若 a<b，合成的比在
两者之间。保持原来两份重量，改动合成体积，读数一定改变。 -/
theorem combinedWeight (a b u v : Nat) (lt : a < b) (pu : 0 < u) (pv : 0 < v) :
    let w := a*u+b*v
    sameRatio (a*u,u) (a,1) ∧ sameRatio (b*v,v) (b,1) ∧
    below (a,1) (w,u+v) ∧ below (w,u+v) (b,1) ∧
    ∀ d, 0<d → (sameRatio (w,d) (w,u+v) ↔ d=u+v) := by
  have pos : 0 < a*u+b*v := Nat.add_pos_right _
    (Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) lt) pv)
  dsimp only
  unfold sameRatio below
  dsimp only
  rw [Nat.mul_one,Nat.mul_one,Nat.mul_one,Nat.mul_add a,Nat.mul_add b]
  refine ⟨rfl,rfl,Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right lt pv) _,
    Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right lt pu) _,fun d _ => ?_⟩
  exact ⟨fun e => (Nat.mul_left_cancel pos e).symm,fun e => by rw [e]⟩

/-- 第207页。合成的读数连同两种用量和对方单位值足以找回本方。
只保留合量和体积，连两种先后有别的单位值也未必都能恢复。 -/
theorem contribution (u v : Nat) (pu : 0<u) (pv : 0<v) :
    (∀ a b c, sameRatio (a*u+b*v,u+v) (c*u+b*v,u+v) ↔ a=c) ∧
    ∃ a b c d : Nat, a<b ∧ c<d ∧ a≠c ∧ b≠d ∧
      sameRatio (a*u+b*v,u+v) (c*u+d*v,u+v) := by
  constructor
  · intro a b c
    constructor
    · intro eq
      exact Nat.mul_right_cancel pu (Nat.add_right_cancel
        (Nat.mul_right_cancel (Nat.add_pos_right u pv) eq))
    · rintro rfl; rfl
  · refine ⟨1,(v+2)+u,1+v,v+2,by omega,by omega,by omega,by omega,?_⟩
    unfold sameRatio
    dsimp only
    rw [Nat.add_mul (v+2),Nat.add_mul 1,Nat.mul_comm u v,Nat.add_comm ((v+2)*v),Nat.add_assoc]

/-- 第207页行26–33。保留参加者、允许两边共同决定合成量，并不
决定可结合的对象有几个。两套关系在人人实际有的配对上读数相同。 -/
theorem partners :
    let one := fun i j k : Nat => i=j ∧ k=(i+1)*(j+1)
    let many := fun i j k : Nat => k=(i+1)*(j+1)
    (∀ i, ∃ j k, one i j k) ∧
    (∀ i j k, one i j k → many i j k) ∧
    (∀ i j l k h, one i j k → one i l h → j=l) ∧
    (∀ i, ∃ j l k h, j≠l ∧ k≠h ∧ many i j k ∧ many i l h) := by
  exact ⟨fun i => ⟨i,_,rfl,rfl⟩,fun _ _ _ e => e.2,
    fun _ _ _ _ _ e f => e.1.symm.trans f.1,
    fun i => ⟨0,1,(i+1)*1,(i+1)*2,by decide,by omega,rfl,rfl⟩⟩

/-- 第208–209、213页。表 t i j 记中和一单位碱 j 所需的酸 i 的量。
固定两碱，换酸不改变所需酸量之比。若改取每份酸所需的碱量，两个
比同时取倒数。表中的数为正，以下等式没有分母为零的代表。 -/
def commonSeries (t : A → B → Nat) :=
  ∀ i k j l, sameRatio (t i j,t i l) (t k j,t k l)

/-- 第213页行13–25。原文有「如果发生分离」的限制。这里先设
能作完全交叉交换，酸、碱各自全数进入指定的一份新产物。u、v 为两份
碱量，原来两份酸量由表算出。第一份新产物恰好中和时，另一份也中和。
没有把比较数相等写进这个条件。 -/
def exchangeAt (t : A → B → Nat) (i k : A) (j l : B) :=
  ∀ u v : Nat, 0<u → 0<v → t i j*u=t i l*v → t k l*v=t k j*u

theorem exchangeTest (t : A → B → Nat) (pos : ∀ i j, 0<t i j) :
    (∀ i k j l, exchangeAt t i k j l) ↔ commonSeries t := by
  constructor
  · intro law i k j l
    have h := law i k j l (t i l) (t i j) (pos i l) (pos i j) (Nat.mul_comm _ _)
    exact (Nat.mul_comm (t i j) (t k l)).trans h
  · intro ratios i k j l u v _ _ first
    have e : t i j*t k l=t k j*t i l := ratios i k j l
    apply Nat.mul_left_cancel (pos i l)
    calc
      t i l*(t k l*v) = t k l*(t i l*v) := Nat.mul_left_comm _ _ _
      _ = t k l*(t i j*u) := by rw [first]
      _ = t k j*t i l*u := by rw [← Nat.mul_assoc,Nat.mul_comm (t k l),e]
      _ = t i l*(t k j*u) := by rw [Nat.mul_comm (t k j),Nat.mul_assoc]

/-- 第213页。一个非空的交换范围仍可能漏掉某一对。两行在所有
正编号的列上成比例，换到第零列才失效。故只在实际分离处要求
另一产物中和，尚不足以得到全表。 -/
theorem missingExchange :
    ∃ t : Bool → Nat → Nat, (∀ i j, 0<t i j) ∧
      (∀ i k j l, 0<j → 0<l → exchangeAt t i k j l) ∧
      ¬commonSeries t := by
  let t : Bool → Nat → Nat := fun i j => if i then if j=0 then 3 else 2 else 1
  refine ⟨t,?_,?_,?_⟩
  · intro i j; cases i <;> simp [t] <;> split <;> decide
  · intro i k j l pj pl u v _ _ h
    have hj : t i j=t i l := by simp [t,Nat.ne_of_gt pj,Nat.ne_of_gt pl]
    have hk : t k j=t k l := by simp [t,Nat.ne_of_gt pj,Nat.ne_of_gt pl]
    have pi : 0 < t i l := by cases i <;> simp [t,Nat.ne_of_gt pl]
    rw [hj] at h
    rw [hk,Nat.mul_left_cancel pi h]
  · intro all
    exact (by unfold sameRatio; decide : ¬sameRatio (1,1) (3,2)) (all false true 0 1)

/-- 第208页行23–39、第209页行1–22。任取一行、一列为参照。
只要涉及这两条参照的交叉式全成立，整表都随之确定。互换行列也
有共同的比。反过来，用第213页的检验只需测过这些参照的交换。 -/
theorem referenceSeries (t : A → B → Nat) (pos : ∀ i j, 0<t i j) (a : A) (b : B) :
    ((∀ i j, exchangeAt t i a j b) ↔ commonSeries t) ∧
    (commonSeries t → commonSeries (fun j i => t i j)) ∧
    (commonSeries t ↔ ∀ i j, t i j*t a b=t a j*t i b) := by
  have restore (h : ∀ i j, t i j*t a b=t a j*t i b) : commonSeries t := by
    intro i k j l
    change t i j*t k l = t k j*t i l
    apply Nat.mul_right_cancel (Nat.mul_pos (pos a b) (pos a b))
    have rearrange (x y d : Nat) : x*y*(d*d)=x*d*(y*d) := by
      simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    rw [rearrange,rearrange,h,h,h,h]
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  refine ⟨⟨?_,fun law i j => (exchangeTest t pos).mpr law i a j b⟩,
    ?_,⟨fun c i j => c i a j b,restore⟩⟩
  · intro localTest
    apply restore
    intro i j
    exact (Nat.mul_comm _ _).trans
      (localTest i j _ _ (pos i b) (pos i j) (Nat.mul_comm _ _))
  · intro c j l i k
    exact Eq.trans (c i k j l) (Nat.mul_comm _ _)

/-- 第208–209页。行内的比共同，行本身仍可不同。两行的等、大小
只须用同一列校对一次。否则每行各自随意取单位便看不到这个差别。 -/
theorem compareRows {t : A → B → Nat} (pos : ∀ i j, 0<t i j)
    (law : commonSeries t) (i k : A) (b : B) :
    (t i b=t k b ↔ ∀ j, t i j=t k j) ∧
    (t i b<t k b ↔ ∀ j, t i j<t k j) ∧
    (∀ j l, sameRatio (t i j,t k j) (t i l,t k l)) := by
  have h (j : B) : t i j*t k b=t k j*t i b := law i k j b
  refine ⟨⟨?_,fun all => all b⟩,⟨?_,fun all => all b⟩,
    fun j l => (referenceSeries t pos i b).2.1 law j l i k⟩
  · intro eq j
    apply Nat.mul_right_cancel (pos k b)
    rw [h,eq]
  · intro lt j
    apply Nat.lt_of_mul_lt_mul_right (a:=t k b)
    rw [h]
    exact Nat.mul_lt_mul_of_pos_left lt (pos k j)

/-- 第210–211页。指数不同不能决定排斥。a、b 暂表每份材料
所能中和的量，给定同一总量，单独使用任一材料或使两者共同奏效
均有整数解。若再要求用量最少，才从 a>b 推出排除第二种的唯一解。 -/
theorem priority (a b : Nat) (pa : b<a) (pb : 0<b) :
    let target := a*(2*b)
    target=b*(2*a) ∧ a*b+b*a=target ∧
    ∀ x y, a*x+b*y=target →
      2*b≤x+y ∧ (x+y=2*b ↔ y=0) ∧ (y=0 → x=2*b) := by
  have mult : a*(2*b)=a*b+b*a := by
    rw [Nat.two_mul,Nat.mul_add,Nat.mul_comm b]
  have pos := Nat.lt_trans pb pa
  refine ⟨by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm],
    mult.symm,fun x y h => ?_⟩
  by_cases z : y=0
  · rw [z,Nat.mul_zero,Nat.add_zero] at h
    have e := Nat.mul_left_cancel pos h
    exact ⟨by omega,by omega,fun _ => e⟩
  · have big : 2*b < x+y := by
      apply Nat.lt_of_mul_lt_mul_left (a:=a)
      rw [← h,Nat.mul_add]
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right pa (Nat.pos_of_ne_zero z)) _
    omega

/-- 第213–214页。为「量和饱和能力合成」补取乘积。即便一份
甲胜过一份乙，足量乙也能在合成比中占多数。另设障碍封住乙的作用，
同一张效力表与同一批原料就从共同作用转成排他。 -/
theorem availableMass (a b x : Nat) (more : b<a) (pb : 0<b) (px : 0<x) :
    let effective := fun y : Nat => fun blocked : Bool =>
      (a*x, a*x+(if blocked then 0 else b*y))
    ∃ y, 0<y ∧ below (0,1) (effective y false) ∧
      below (effective y false) (1,2) ∧ sameRatio (effective y true) (1,1) := by
  have pos := Nat.mul_pos (Nat.lt_trans pb more) px
  have gt := Nat.le_mul_of_pos_left (a*x+1) pb
  refine ⟨a*x+1,Nat.succ_pos _,?_,?_,?_⟩ <;> simp [below,sameRatio] <;> omega

/-- 第214页。即便要求随编号严格增加，任何给定的有限初段也可能
同时服从两条不同规则。若有无限多项的「谐和节点」法则，还要给出
选它的理由。这里没有把这个研究任务当成本卷已给出的定律。 -/
theorem orderedSamples (n : Nat) :
    ∃ f g : Nat → Nat, (∀ i, i≤n → f i=g i) ∧
      (∀ i, n<i → f i<g i) ∧ (∀ i j, i<j → f i<f j ∧ g i<g j) := by
  refine ⟨fun i => i+1,fun i => (i+1)+(i-n),?_,?_,?_⟩ <;> intros <;> dsimp only <;> omega

/-! 第215–220页。既有的 aKnot 保证出现某一步。这里另查范围、
第一个失效点和它以后的状况，再把整数步和稠密标度分开。 -/

/-- 第216–217页。只要还允许旧质重现，便不能把全域一刀划开。
若不再重现，原有的相邻跨越就唯一地决定整个旧质的区间。 -/
theorem exactRange (q : Nat → Prop) [DecidablePred q] (first : q 0)
    (n : Nat) (late : ¬q n) :
    (∀ i j, i≤j → q j → q i) ↔
      ∃ k, k<n ∧ (∀ i, q i ↔ i≤k) ∧ (∀ j, Knot q j ↔ j=k) := by
  constructor
  · intro down
    obtain ⟨k,lt,before,after⟩ := aKnot q first n late
    have shape (i : Nat) : q i ↔ i≤k :=
      ⟨fun ok => Nat.le_of_not_lt (fun e => after (down _ _ e ok)),fun e => down i k e before⟩
    refine ⟨k,lt,shape,?_⟩
    intro j
    unfold Knot Limit
    rw [shape,shape]; omega
  · rintro ⟨k,_,h,_⟩ i j le ok
    exact (h i).mpr (Nat.le_trans le ((h j).mp ok))

/-- 第217页行13–33。正有理数上给定界一，任给容差，都能在
小于容差的距离内找到分处两侧的两点。每个界下点之后仍有界下点。
故质的分界不以最后一对相邻数为条件。这里的判据取严格小于一。 -/
theorem closeToBoundary :
    (∀ e, proper e → ∃ n : Nat, 0<n ∧
      below (n,n+1) (1,1) ∧ below (1,1) (n+2,n+1) ∧ below (2,n+1) e) ∧
    (∀ x, proper x → below x (1,1) →
      ∃ z, proper z ∧ below x z ∧ below z (1,1)) := by
  constructor
  · intro e he
    refine ⟨2*e.2,Nat.mul_pos (by decide) he.2,?_,?_,?_⟩
    · simp [below]
    · simp [below]
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ he.1)
  · rintro ⟨a,b⟩ _ h
    have h' : a<b := by simpa [below] using h
    refine ⟨(a+1,b+1),⟨Nat.succ_pos _,Nat.succ_pos _⟩,?_,?_⟩
    · change a*(b+1)<(a+1)*b
      rw [Nat.mul_succ,Nat.succ_mul]; omega
    · simpa [below] using Nat.succ_lt_succ h'

/-- 第217–218页。用平方数检验自然数附注。相邻两平方之间
恰有 2n 个位置，不存在另一平方。另择一条规律，如只看偶数，
同一个加一进程所得节点又会改变。 -/
theorem squareGaps (n : Nat) :
    (n+1)^2=n^2+2*n+1 ∧
    (∀ i, n^2<i → i<(n+1)^2 → ¬∃ r : Nat, i=r^2) ∧
    (∃ i : Nat, (∃ k, i=2*k) ∧ ¬∃ r : Nat, i=r^2) := by
  have gap (m : Nat) : ∀ i, m^2<i → i<(m+1)^2 → ¬∃ r : Nat, i=r^2 := by
    rintro i low high ⟨r,rfl⟩
    rcases Nat.lt_or_ge m r with big | small
    · exact (Nat.not_le_of_lt high) (Nat.pow_le_pow_left big 2)
    · exact (Nat.not_le_of_lt low) (Nat.pow_le_pow_left small 2)
  exact ⟨by rw [(specifiedSteps n).1,Nat.add_assoc],gap n,
    ⟨2,⟨1,rfl⟩,gap 1 2 (by decide) (by decide)⟩⟩

/-- 第218–220页。专属产物只在两种规定比例取得，并不要求中间
状态已是弱的同种产物。若允许中间空位，失去一种便未必已取得另一种。 -/
theorem betweenProducts (a b : Nat) (apart : a+1<b) :
    let p := fun i : Nat => i=a
    let q := fun i : Nat => i=b
    Knot p a ∧ ¬ q (a+1) ∧
    (∀ i, a<i → i<b → ¬ p i ∧ ¬ q i) ∧ q b ∧ ¬ p b := by
  unfold Knot Limit
  dsimp only
  refine ⟨⟨rfl,by omega⟩,by omega,fun i _ _ => by omega,rfl,by omega⟩

/-- 第219页冰点例。静置、扰动两种场合若按原文给出不同判读，
相同温度便不可能决定判读。加强为已记录两种条件，才能在此例读出。 -/
theorem sameTemperature (point : Nat) :
    let hard := fun x : Nat × Bool => x.1<point ∨ (x.1=point ∧ x.2=true)
    (¬ ∃ f : Nat → Prop, ∀ x, f x.1 ↔ hard x) ∧
    (∀ x y, x.1=y.1 → x.2=y.2 → (hard x ↔ hard y)) := by
  dsimp only
  constructor
  · rintro ⟨f,h⟩
    have atRest := (h (point,false)).mp ((h (point,true)).mpr (.inr ⟨rfl,rfl⟩))
    simp at atRest
  · rintro ⟨a,b⟩ ⟨c,d⟩ rfl rfl; rfl

/-- 第219页行22–36。两种过程都在第 k+1 步可见。一个从开始就有，
另一个到那一步才有。相同的可见记录不决定原先是「已有而不显」还是
「尚无」。另把存在、可见、自在保留为不同问题。 -/
theorem hiddenOrNew (k : Nat) (pk : 0<k) :
    ∃ f g : Nat → Nat, (∀ n, (k<f n ↔ k<g n) ∧ (k<g n ↔ k<n)) ∧
      f 0>0 ∧ (∀ n, n≤k → g n=0) ∧ f (k+1)=g (k+1) := by
  refine ⟨fun n => if n≤k then 1 else n,fun n => if n≤k then 0 else n,
    ?_,by simp,fun _ h => if_pos h,by simp [Nat.not_succ_le_self]⟩
  intro n
  by_cases h : n≤k <;> simp [h] <;> omega

/-! 第220–225页。「无度」有相对于先前尺度越界、只剩量的进程、
这一进程又被尺度打断等不同作用。不把每次越界直接定义成新质到来。 -/

/-- 第220–221页。在平方数例上任给一个起点，都能在更远处找到
节点、一个不在节点的位置和再下一个节点。对照一种只在开头出现的
规定。即便两者曾同样中断，第二种规定也不会再出现。 -/
theorem interruption (n : Nat) :
    let hit := fun i : Nat => ∃ j : Nat, i=j^2
    ∃ l m r, n<l ∧ l<m ∧ m<r ∧ hit l ∧ ¬hit m ∧ hit r ∧
      ∃ h : Nat → Prop, (∀ i, i≤m → (h i ↔ hit i)) ∧ (∀ i, m≤i → ¬h i) := by
  let k := n+1
  let m := k^2+1
  have low : n<k^2 := by
    rw [Nat.pow_two]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
      (Nat.le_mul_of_pos_left k (Nat.succ_pos n))
  have high : m<(k+1)^2 := by
    rw [(squareGaps k).1]; dsimp only [m,k]; omega
  have gap := (squareGaps k).2.1 m (Nat.lt_succ_self _) high
  refine ⟨k^2,m,(k+1)^2,low,Nat.lt_succ_self _,high,⟨k,rfl⟩,gap,⟨k+1,rfl⟩,
    fun i => i≤m ∧ ∃ j : Nat, i=j^2,fun i le => ⟨And.right,fun ok => ⟨le,ok⟩⟩,?_⟩
  rintro i le ⟨back,ok⟩
  exact gap (Nat.le_antisymm le back ▸ ok)

/-- 第221–223页。只取由某一步到下一步仍能保持的判断。两项
在所有这些判断上都一样，当且仅当分别有限次前行以后可以相遇。
这给「只是状态改变」的读法一个可检验的条件，不设有先存基体。 -/
def advance (s : X → X) : Nat → X → X
  | 0, x => x
  | n+1, x => advance s n (s x)

def meet (s : X → X) (x y : X) :=
  ∃ m n, advance s m x = advance s n y

def preserved (s : X → X) (p : X → Prop) := ∀ x, p x ↔ p (s x)

theorem commonSubject (s : X → X) (x y : X) :
    (∀ p, preserved s p → (p x ↔ p y)) ↔ meet s x y := by
  constructor
  · intro all
    have stable : preserved s (fun z => meet s z y) := by
      intro z
      constructor
      · rintro ⟨m,n,e⟩
        cases m with
        | succ k => exact ⟨k,n,e⟩
        | zero =>
          refine ⟨0,n+1,?_⟩
          have shift (k : Nat) (w : X) :
              s (advance s k w)=advance s (k+1) w := by
            induction k generalizing w with
            | zero => rfl
            | succ _ ih => exact ih (s w)
          exact (congrArg s e).trans (shift n y)
      · rintro ⟨m,n,e⟩
        exact ⟨m+1,n,e⟩
    exact (all _ stable).mpr ⟨0,0,rfl⟩
  · rintro ⟨m,n,eq⟩ p keep
    have across (k : Nat) (z : X) : p z ↔ p (advance s k z) := by
      induction k generalizing z with
      | zero => exact Iff.rfl
      | succ k ih => exact (keep z).trans (ih (s z))
    exact (across m x).trans (eq ▸ (across n y).symm)

/-- 第222–224页。每项都变、次次都能返回，仍可有互不相通的两列。
「以前后为同一者的不同状态」不能只凭两种规定不断交替而推及所有项。 -/
theorem twoCourses :
    ∃ s : Bool × Bool → Bool × Bool,
      (∀ x, s x≠x ∧ s (s x)=x) ∧
      ¬meet s (false,false) (true,false) := by
  let s := fun x : Bool × Bool => (x.1,!x.2)
  refine ⟨s,?_,?_⟩
  · rintro ⟨i,j⟩; cases j <;> simp [s]
  · intro ok
    have h := (commonSubject s _ _).mpr ok (fun x => x.1=false) (fun _ => Iff.rfl)
    exact Bool.false_ne_true (h.mp rfl).symm

/-- 第224–225、229、241页。即使所有保持下来的判断都相同，
仍不能由它们恢复每一步朝哪一项去。用三项的两种循环次序检验。
这是从外在比较所得的一致到运动自身的缺口。 -/
theorem directionLost :
    ∃ s t : Fin 3 → Fin 3, (∀ x, s x≠t x) ∧
      (∀ p, preserved s p ↔ preserved t p) ∧
      (∀ x y, meet s x y ∧ meet t x y) := by
  let s := fun i : Fin 3 => (⟨(i.val+1)%3, Nat.mod_lt _ (by decide)⟩ : Fin 3)
  let t := fun i : Fin 3 => s (s i)
  have reverse : ∀ i, t (t i)=s i := by decide
  have same (p : Fin 3 → Prop) : preserved s p ↔ preserved t p := by
    refine ⟨fun h x => (h x).trans (h (s x)),?_⟩
    intro h x
    rw [← reverse]
    exact (h x).trans (h (t x))
  have reaches : ∀ x y, x=y ∨ s x=y ∨ t x=y := by decide
  refine ⟨s,t,by decide,same,?_⟩
  intro x y
  have eq (p : Fin 3 → Prop) (h : preserved s p) : p x ↔ p y := by
    rcases reaches x y with e|e|e
    · rw [e]
    · rw [← e]; exact h x
    · rw [← e]; exact (same p).mp h x
  exact ⟨(commonSubject _ _ _).mp eq,
    (commonSubject _ _ _).mp (fun p h => eq p ((same p).mpr h))⟩

/-! 第225–229页。第226页行28再用 Summe，回查第182–184页的
同额转移。要从彼此为条件推到相等，须区分「一方只有在对方存在时
才存在」与「一方的每部分都仅能延伸至另一方延伸之处」。 -/

/-- 第226–227页。从正量共存不能推出等量。若对每一层都要求
共同延伸，恰好得到等量。总和固定时，每次都等量便无法此消彼长。 -/
theorem sharedExtent (a b : Nat) :
    ((∀ k, k<a ↔ k<b) ↔ a=b) ∧
    (∀ c d, a+b=c+d → (∀ k, k<a ↔ k<b) → (∀ k, k<c ↔ k<d) →
      a=c ∧ b=d) ∧
    (∃ i j : Nat, (0<i ↔ 0<j) ∧ i≠j ∧ transfer i j j i) := by
  have levels (x y : Nat) : (∀ k, k<x ↔ k<y) ↔ x=y := by
    constructor
    · intro all; have hx := all x; have hy := all y; omega
    · rintro rfl _; exact Iff.rfl
  refine ⟨levels _ _,?_,⟨1,2,by decide,by decide,⟨1,rfl,rfl⟩⟩⟩
  intro c d eq h k
  have h₁ := (levels _ _).mp h
  have h₂ := (levels _ _).mp k
  omega

/-- 第227页行1–9。同额增减与两项之比不变又是两种要求。
正量时定和、定比并用，第二次读数只能等于第一次。 -/
theorem sumAndProportion (a b c d : Nat) (pb : 0<b) (whole : a+b=c+d) :
    sameRatio (a,b) (c,d) ↔ a=c ∧ b=d := by
  constructor
  · intro ratio
    have eq : a*(a+b)=c*(a+b) := by
      calc
        a*(a+b) = a*(c+d) := by rw [whole]
        _ = c*(a+b) := by
          rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm a c]
          exact congrArg (c*a+·) ratio
    have same := Nat.mul_right_cancel (Nat.add_pos_right a pb) eq
    omega
  · rintro ⟨rfl,rfl⟩; rfl

/-- 第227–229页。若先规定弱方每一步在仍有余量时都严格减少，
离散模型至多经过初值那么多步便会耗尽。维持总量时，另一方遂占全部。
量的有限步递减是另加的运动条件，等差每步减一就能满足，无须加速。 -/
theorem exhaustion (a b : Nat → Nat) (sum : ∀ i, a i+b i=a 0+b 0)
    (decrease : ∀ i, 0<b i → b (i+1)<b i) :
    (∃ k, k≤b 0 ∧ b k=0 ∧ a k=a 0+b 0) ∧
    (∃ g : Nat → Nat, g 0=b 0 ∧ ∀ i, 0<g i → g (i+1)+1=g i) := by
  have bound (n : Nat) : (∃ k, k≤n ∧ b k=0) ∨ n+b n≤b 0 := by
    induction n with
    | zero => exact .inr (by omega)
    | succ n ih =>
      rcases ih with ⟨k,le,z⟩ | h
      · exact .inl ⟨k,by omega,z⟩
      · by_cases z : b n=0
        · exact .inl ⟨n,by omega,z⟩
        · have := decrease n (Nat.pos_of_ne_zero z)
          exact .inr (by omega)
  refine ⟨?_,⟨fun i => b 0-i,by simp,fun i => by dsimp only; omega⟩⟩
  rcases bound (b 0) with ⟨k,le,z⟩ | h
  · exact ⟨k,le,z,by have := sum k; omega⟩
  · exact ⟨b 0,Nat.le_refl _,by omega,by have := sum (b 0); omega⟩

/-- 第228–229页附注。两段历程前 k 步一样，且全程两项正、和定。
接下来一段反向，一段仍按原方向。原有优势加定和没有选择下一步。
这里只比较假设中的因子，并不把这两段数列说成天体的运动方程。 -/
theorem possibleTurn (k : Nat) (pk : 0<k) :
    ∃ f g : Nat → Nat × Nat,
      (∀ i, i≤k → f i=g i) ∧
      (∀ i, i<k → (f i).1<(f (i+1)).1 ∧ (f (i+1)).2<(f i).2) ∧
      (∀ i, proper (f i) ∧ proper (g i) ∧
        (f i).1+(f i).2=k+6 ∧ (g i).1+(g i).2=k+6) ∧
      (f k).2<(f k).1 ∧ (f (k+1)).1<(f k).1 ∧ (g k).1<(g (k+1)).1 := by
  let start := fun i : Nat => (i+3,k+3-i)
  let f := fun i => if i≤k then start i else (k+2,4)
  let g := fun i => if i≤k then start i else (k+4,2)
  refine ⟨f,g,fun i h => by simp [f,g,h],?_,?_,?_,?_,?_⟩
  · intro i h
    simp only [f,if_pos (Nat.le_of_lt h),if_pos (show i+1≤k from h),start]; omega
  · intro i
    by_cases h : i≤k <;> simp only [f,g,h,if_true,if_false,proper,start,true_and,and_true] <;> omega
  all_goals simp [f,g,start,Nat.not_succ_le_self] <;> omega

/-! 第229–232页，第241–249页。考察「一个规定如何通过其否定
而获得自身」的一种读法。取关系 R a b 表示 a 与 b 不能相容。先列出
同原来各项都不相容的项，再返回原侧，取同第一列各项都不相容的项。
这要求规定可以由排斥关系表出，是解释上的补设。两次变换作用于两种
关系项，绝对否定性没有被当前提。 -/
def against (R : A → B → Prop) (p : A → Prop) (b : B) :=
  ∀ a, p a → R a b

def back (R : A → B → Prop) (p : A → Prop) (a : A) :=
  ∀ b, against R p b → R a b

/-- 第230–231页。每个起初有的规定在返回中仍有位置。
此外可以有新项，但不能因此改变第一步所得的排斥范围。再次返回
不再改变结果。这三项都由同一个关系推出。 -/
theorem mediatedResult (R : A → B → Prop) (p : A → Prop) :
    (∀ x, p x → back R p x) ∧
    SameContent (against R (back R p)) (against R p) ∧
    SameContent (back R (back R p)) (back R p) := by
  have incl (q : A → Prop) (x : A) (h : q x) : back R q x :=
    fun _ b => b x h
  have triple : SameContent (against R (back R p)) (against R p) :=
    fun b => ⟨fun h a ha => h a (incl p a ha), fun h a ha => ha b h⟩
  exact ⟨incl p,triple,fun a =>
    ⟨fun h b hb => h b ((triple b).mpr hb),incl (back R p) a⟩⟩

/-- 第231–232、242页。返回所得是含原内容而能经再度中介
保持不变的最小者。若只要求得到稳定的东西，还容许无关项任意加入。
这里的「最小」按逐项包含定义。 -/
theorem leastResult (R : A → B → Prop) (p : A → Prop) (a : A) :
    back R p a ↔
    ∀ q : A → Prop, (∀ x, p x → q x) → SameContent (back R q) q → q a := by
  constructor
  · intro h q sub stable
    exact (stable a).mp (fun b hb => h b (fun x hx => hb x (sub x hx)))
  · intro all
    have facts := mediatedResult R p
    exact all _ facts.1 facts.2.2

/-- 第231、241–242页。把第一项作成两条记录的共同规定，第二项
只在记录间有别。与什么不相容只看第一项时，返回正好去掉对第二项
的限制。原先那条记录仍在，但由返回的内容无法唯一指定它。 -/
def contrast (x : Bool × Bool) (b : Bool) := x.1≠b

theorem retainedMoment (x : Bool × Bool) :
    (∀ y, back contrast (fun z => z=x) y ↔ y.1=x.1) ∧
    (∃ y, y≠x ∧ back contrast (fun z => z=x) y) ∧
    ¬∃ recover : ((Bool × Bool) → Prop) → Bool × Bool,
      ∀ a, recover (back contrast (fun z => z=a))=a := by
  have shape (a y : Bool × Bool) : back contrast (fun z => z=a) y ↔ y.1=a.1 := by
    constructor
    · intro yes
      by_cases eq : y.1=a.1
      · exact eq
      · exact (yes y.1 (by rintro z rfl; exact Ne.symm eq) rfl).elim
    · intro eq b h
      exact fun e => h a rfl (eq.symm.trans e)
  refine ⟨shape x,⟨(x.1,!x.2),?_,(shape _ _).mpr rfl⟩,?_⟩
  · rcases x with ⟨a,b⟩; cases b <;> simp
  · rintro ⟨recover,all⟩
    have eq : back contrast (fun z => z=(true,true)) =
        back contrast (fun z => z=(true,false)) :=
      funext (fun y => propext ((shape (true,true) y).trans (shape (true,false) y).symm))
    have bad := congrArg recover eq
    rw [all,all] at bad
    contradiction

/-- 第232页行11–13。若把「不是其所是」扁平地写成命题与自身的
否定等值，不会产生任何实例。即使改成命题的两次否定，在可判定的
情形也不能给出上一条中新增的项。 -/
theorem negationScope (p : Prop) [Decidable p] :
    ¬ (p ↔ ¬p) ∧ (¬¬p ↔ p) ∧
      (∃ x y, back contrast (fun z => z=x) y ∧ ¬ (¬¬(y=x))) := by
  obtain ⟨y,diff,inside⟩ := (retainedMoment (true,true)).2.1
  refine ⟨?_,?_,⟨_,y,inside,fun h => h diff⟩⟩
  · intro h
    have no : ¬p := fun yes => h.mp yes yes
    exact no (h.mpr no)
  · by_cases h : p <;> simp [h]

/-- 第241–242页。把规定从结果中移走若只是在另一处原封保存，
结果本身相同的两种操作仍能在别处留下不同的规定。连同移出项全可
读回，只凭空的所得则不能读回。 -/
theorem externalRemoval :
    let move := fun p : Bool → Prop => ((fun _ : Bool => False),p)
    (∀ p, EmptyContent (move p).1 ∧ SameContent (move p).2 p) ∧
    (∃ read : ((Bool → Prop) × (Bool → Prop)) → Bool → Prop,
      ∀ p, SameContent (read (move p)) p) ∧
    ¬∃ read : (Bool → Prop) → Bool → Prop, ∀ p, SameContent (read (move p).1) p := by
  refine ⟨fun p => ⟨fun _ h => h,fun _ => Iff.rfl⟩,⟨Prod.snd,fun _ _ => Iff.rfl⟩,?_⟩
  rintro ⟨read,all⟩
  exact ((all (fun _ => False) true).mp ((all (fun _ => True) true).mpr trivial))

/-- 第242–244页。原内容不另借他处给定时，返回是否一定产生区别？
同样的非空起点，若没有一项能排斥它，就得全域。要从全域中划出
某一项，恰须有与起点全不相容而与该项相容者。 -/
theorem internalDistinction (R : A → B → Prop) (p : A → Prop)
    (a : A) :
    (¬back R p a ↔ ∃ b, against R p b ∧ ¬R a b) ∧
    ((∀ b, ¬against R p b) → ∀ x, back R p x) := by
  refine ⟨⟨?_,?_⟩,fun no x b h => (no b h).elim⟩
  · intro out
    exact Classical.byContradiction (fun no => out (fun b h =>
      Classical.byContradiction (fun bad => no ⟨b,h,bad⟩)))
  · rintro ⟨b,h,n⟩ yes
    exact n (yes b h)

/-- 第245页行3–30。对调两端保持给定的全部关系时，任何只凭
这些关系、且尊重对调的判准都无法独选一端为本质的。若另给一个
比较的立足点，两个不同立足点可以选出相反结果。 -/
theorem thirdStandpoint :
    let apart := fun a b : Bool => a≠b
    (∀ i j, apart i j ↔ apart (!i) (!j)) ∧
    (∀ p : Bool → Prop, (∀ i, p i ↔ p (!i)) → ¬(p true ∧ ¬p false)) ∧
    (∃ p : Bool → Bool → Prop, (∀ i j, p i j ↔ p (!i) (!j)) ∧
      p true true ∧ ¬p false true ∧ p false false ∧ ¬p true false) := by
  refine ⟨?_,fun _ keep h => h.2 ((keep true).mp h.1),
    ⟨fun i j => i=j,?_,rfl,by decide,rfl,by decide⟩⟩ <;>
    intro i j <;> cases i <;> cases j <;> decide

/-- 第246–247页。撤掉一项独立存在的标记既不消除给定内容的
丰富性，也不产生这些内容。分别考察由所显内容能否恢复标记、由标记
能否恢复所显内容。两个方向都用第251页返回检验右端的必要条件。 -/
theorem residualContent (u v : X) (diff : u≠v) :
    let showWhat := fun x : X × Bool => x.1
    let asThing := fun x : X × Bool => x.2
    (∀ a, ∃ x y, showWhat x=a ∧ showWhat y=a ∧ asThing x≠asThing y) ∧
    ¬(∀ x y, asThing x=asThing y → showWhat x=showWhat y) ∧
    ¬(∀ x y, showWhat x=showWhat y → asThing x=asThing y) := by
  exact ⟨fun a => ⟨(a,true),(a,false),rfl,rfl,(by decide : true≠false)⟩,
    fun h => diff (h (u,true) (v,true) rfl),
    fun h => Bool.false_ne_true (h (u,false) (u,true) rfl)⟩

/-- 第247页行24–30至第248页。把第一列当成依赖于返回整体的
显现。返回整体恰可充当这列的全部根据，反向也能由这列得到整体。
给定同一排斥规则，两个方向都不需再添独立的内容。 -/
theorem appearanceAndBasis (R : A → B → Prop) (p q : A → Prop) :
    SameContent (against R p) (against R q) ↔
      SameContent (back R p) (back R q) := by
  constructor
  · intro agree x
    exact ⟨fun h b hb => h b ((agree b).mpr hb),fun h b hb => h b ((agree b).mp hb)⟩
  · intro agree b
    rw [← (mediatedResult R p).2.1 b,← (mediatedResult R q).2.1 b]
    exact ⟨fun h x hx => h x ((agree x).mpr hx),fun h x hx => h x ((agree x).mp hx)⟩

/-- 第248–249、251页。完整的返回操作能否指定其第一步？
两种不同的关系产生同一返回操作，中间所得却彼此相反。前一条的
「给定关系」不能撤去。仍须解释为何否定、直接性是本质自身的运动。 -/
theorem twoMediations :
    let r := fun x y : Bool => x≠y
    let t := fun x y : Bool => x=y
    (∀ p, SameContent (back r p) (back t p)) ∧
    (∀ x y, against r (fun z => z=x) y ↔ ¬against t (fun z => z=x) y) := by
  have alt (x b : Bool) : x≠b ↔ x=(!b) := by cases x <;> cases b <;> decide
  refine ⟨?_,?_⟩
  · intro p x
    constructor
    · intro h b hb
      have key := h (!b) (fun a ha => by rw [hb a ha]; cases b <;> decide)
      have ret := (alt _ _).mp key
      simpa using ret
    · intro h b hb
      exact (alt x b).mpr (h (!b) (fun a ha => (alt a b).mp (hb a ha)))
  · intro x y
    exact ⟨fun h g => h _ rfl (g _ rfl),fun no a eq e => no (by
      rintro z rfl
      exact eq.symm.trans e)⟩

end PhilosophyLean.HegelLogic.RealMeasure

namespace PhilosophyLean.HegelEncyclopedia.ThroughTheSystem

/-! GW 20。以可反驳的较弱读法辨出原文过渡需要的条件。
原文说的环节、设定和扬弃不能一律代换成集合的包含、命题的否定。
后面用“还能否区分”作为反复出现的局部问题。 -/

variable {X Y Z : Type}

/-- 区分是否保存。一项规定能从留下的迹象读出，所需条件恰为
作用的结果在同一组迹象上相同。读法只对实际出现的迹象有义。 -/
def Determined (mark : X → Y) (p : X → Prop) : Prop :=
  ∃ read : Y → Prop, ∀ x, read (mark x) ↔ p x

theorem test (mark : X → Y) (p : X → Prop) :
    Determined mark p ↔ ∀ x y, mark x = mark y → (p x ↔ p y) := by
  constructor
  · rintro ⟨r,h⟩ x y e
    exact (h x).symm.trans (e ▸ h y : r (mark x) ↔ p y)
  · intro h
    exact ⟨fun v => ∃ x, mark x = v ∧ p x, fun y =>
      ⟨fun ⟨x,e,hp⟩ => (h x y e).mp hp, fun hp => ⟨y,rfl,hp⟩⟩⟩

/-- §§111–115。“抽掉一切规定”只留下一个值；这时恰好只有处处同值的
规定可以读回。若有中介和无中介都容许，结果不足以再判定有无中介。 -/
theorem abstraction (p : X → Prop) :
    Determined (fun _ : X => ()) p ↔ (∀ x, p x) ∨ (∀ x, ¬ p x) := by
  rw [test]
  constructor
  · intro h
    by_cases e : ∃ x, p x
    · obtain ⟨x,hx⟩ := e
      exact .inl (fun y => (h x y rfl).mp hx)
    · exact .inr (fun y hy => e ⟨y,hy⟩)
  · rintro (h|h) x y _
    · exact ⟨fun _ => h y, fun _ => h x⟩
    · exact ⟨fun a => (h x a).elim, fun a => (h y a).elim⟩

/-- §119。方向的互斥穷尽与抽去方向后留有同一个里数相容。
里数不是有向六里中的第三向，保留它也不能复原方向。 -/
theorem sixMiles :
    (∀ x : Bool × Nat, x.1 = true ∨ x.1 = false) ∧
    ¬ Determined (fun x : Bool × Nat => x.2) (fun x => x.1 = true) := by
  refine ⟨fun x => by cases x.1 <;> simp,fun h => ?_⟩
  have f := ((test _ _).mp h (true,6) (false,6) rfl).mp rfl
  cases f

/-- §§122、147–149。逐一有条件可用并不保证所有条件同时聚齐。
把活动所需的两种材料列为条件。
两个时机各有一种材料，任一时机都欠缺一种。 -/
theorem differentOccasions :
    ∃ ready : Bool → Bool → Prop, (∀ c, ∃ t, ready t c) ∧
    (∀ t, ∃ c, ready t c) ∧ ¬ ∃ t, ∀ c, ready t c := by
  refine ⟨Eq,fun c => ⟨c,rfl⟩,fun t => ⟨t,rfl⟩,?_⟩
  rintro ⟨t,h⟩
  cases (h false).symm.trans (h true)

/-- §§154–159。角色反转两次还原，只保证两次作用的结果。允许某规定
区别行动两端，它就不能读成整个交互过程的一项无方向规定。 -/
def orbit (r : X → X) (x z : X) := z = x ∨ z = r x

theorem reciprocity (r : X → X) (twice : ∀ x, r (r x) = x) (p : X → Prop) :
    Determined (orbit r) p ↔ ∀ x, p x → p (r x) := by
  rw [test]
  constructor
  · intro h x
    apply (h x (r x) ?_).mp
    funext z
    apply propext
    unfold orbit
    rw [twice, or_comm]
  · intro h x y e
    have mem : orbit r x y := by rw [e]; exact Or.inl rfl
    rcases mem with f|f
    · rw [f]
    · rw [f]
      exact ⟨h x,fun a => by rw [← twice x]; exact h _ a⟩

/-- §§167、172–173。限制在有确定颜色的项上，非红蕴涵有另一颜色。
取消这一适用条件，无色项就与异色项给出同一个否定。 -/
theorem rose (color : X → Option Y) (red : Y) (x : X) (neg : color x ≠ some red) :
    (∃ c, color x = some c ∧ c ≠ red) ↔ color x ≠ none := by
  constructor
  · rintro ⟨c,h,_⟩
    rw [h]; simp
  · intro h
    cases e : color x with
    | none => exact (h e).elim
    | some c => exact ⟨c,rfl,fun t => neg (t ▸ e)⟩

/-- §§184–185。若声称两个中项真能在同一解释下证明相反结论，
则两个归摄的有效范围没有共同实例。选取方面不同仍可导向不同判断。 -/
theorem rivalMiddles (a b c : X → Prop) (h : ∀ x, a x → c x)
    (k : ∀ x, b x → ¬ c x) : ¬ ∃ x, a x ∧ b x :=
  fun ⟨x,ha,hb⟩ => k x hb (h x ha)

/-- §193 引安瑟伦。以可想者为域。更大原则只推出“并非仅在理智中”。
若将“仅在理智中”定义成不实在，先得到的是双重否定。 -/
theorem anselm (greater : X → X → Prop) (real : X → Prop) (x : X)
    (top : ∀ y, ¬ greater y x) (rise : ¬ real x → ∃ y, greater y x) : ¬¬ real x :=
  fun h => let ⟨y,e⟩ := rise h; top y e

/-- §§193、215、238–244。仅给从一端到另一端的对应，还不能决定
怎样反向恢复起点。这里刻画每一项谓词规定都能保存的充要条件。 -/
theorem allMarks (m : X → Y) :
    (∀ p, Determined m p) ↔ ∀ x y, m x = m y → x = y := by
  constructor
  · intro h x y e
    exact ((test _ _).mp (h (fun z => x = z)) x y e).mp rfl
  · intro h p
    exact (test _ _).mpr fun x y e => by rw [h x y e]

end PhilosophyLean.HegelEncyclopedia.ThroughTheSystem

namespace PhilosophyLean.HegelEncyclopedia.ThroughTheSystem
variable {X Y Z : Type}

/-- §§246、250、275–276。由承担者可回取规定不蕴涵由规定选定承担者。
若两个候选者交换后保持同一组形式描述，任何只据该描述的判准都不能唯选一个。 -/
theorem empiricalMatch (m : X → Y) (a b : X) (same : m a = m b)
    (different : a ≠ b) :
    ¬ Determined m (fun q => q = a) ∧
    (∀ p, Determined m p → p a → ∃ q, p q ∧ q ≠ a) := by
  constructor
  · intro h
    exact different (((test _ _).mp h a b same).mp rfl).symm
  · intro p h hp
    exact ⟨b, ((test _ _).mp h a b same).mp hp, Ne.symm different⟩

/-- §§261、265。量值乘积相同不使两个因子就此同一，
也不能在乘积之外的任意比较中代换。 -/
theorem interchange :
    ∃ a b : Nat × Nat, a.1 * a.2 = b.1 * b.2 ∧
      a.1 ≠ b.1 ∧ a.2 ≠ b.2 ∧ a.1 * a.2 * a.2 ≠ b.1 * b.2 * b.2 :=
  ⟨(2,3),(3,2),by decide⟩

/-- §267（GW 20 页262–265）。用一步走过的距离记区间速度。
若 s(t)=t²，各步距离为奇数，和 t 本身成比例的是整段的平均量 s(t)/t。
这里只检验有限步的两个读法，不以一步距离代替瞬时速度。 -/
theorem equalSteps (t : Nat) :
    (t+1)*(t+1) - t*t = 2*t+1 ∧
    (t+1)*(t+1) - t*t ≠ t := by
  rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
  omega

/-- §§277–278。固定第一面以后，同向与垂直所给的两个端值仍不能决定
所有中间位置。这里的三级位置只检验可决定性，不是新的光学定律。 -/
theorem twoMirrors :
    ∃ f g : Nat → Nat, f 0 = 2 ∧ g 0 = 2 ∧ f 2 = 0 ∧ g 2 = 0 ∧
      (∀ i, f (i+1) ≤ f i ∧ g (i+1) ≤ g i) ∧ f 1 ≠ g 1 := by
  refine ⟨fun i => 2 - i,fun i => if i = 0 then 2 else 0,rfl,rfl,rfl,rfl,?_,by decide⟩
  intro i
  simp
  omega

/-- §§281–289。一个环节能在整体中反复生成，不要求它在每一时机
都以独立的东西存在。反例取三个位置依次转入下一位置。 -/
theorem cycleOfElements :
    ∃ f : Fin 3 → Fin 3, (∀ x, f (f (f x)) = x) ∧
      (∀ x, f x ≠ x) ∧ (∀ y, ∃ x, f x = y) :=
  by
    let f : Fin 3 → Fin 3 := fun i => i + 1
    have h (x : Fin 3) : f (f (f x)) = x ∧ f x ≠ x := by
      have e : x = 0 ∨ x = 1 ∨ x = 2 := by omega
      rcases e with rfl|rfl|rfl <;> dsimp only [f] <;> decide
    exact ⟨f,fun x => (h x).1,fun x => (h x).2,fun y => ⟨f (f y),(h y).1⟩⟩

/-- §§297–305。回到初态的交替不能独自保证还留下另一种变化。
两个系统可逐步同样地振动，只有其中一个保留另一个量的增量。 -/
def pulsing (gain : Nat) : Nat → Bool × Nat
  | 0 => (false,0)
  | n+1 => let s := pulsing gain n; (!s.1, s.2 + gain)

theorem samePulse (g h n : Nat) :
    (pulsing g n).1 = (pulsing h n).1 ∧ (pulsing g n).2 = n * g := by
  induction n with
  | zero => simp [pulsing]
  | succ n ih => simp [pulsing,ih.1,ih.2,Nat.succ_mul]

theorem pulseAlone :
    (∀ n, (pulsing 0 n).1 = (pulsing 1 n).1) ∧
    (pulsing 0 2).1 = (pulsing 0 0).1 ∧
    (pulsing 0 2).2 = 0 ∧ (pulsing 1 2).2 ≠ 0 :=
  ⟨fun n => (samePulse 0 1 n).1,rfl,rfl,by decide⟩

/-- §§312–314。就同一第三端判定同名，先验地不等于同名相斥。
若用两个名称编码，且与一给定端作用相同恰指同名，换了参考端是否还保名？ -/
theorem samePoles (act : X → X → Bool) (name : X → Bool)
    (uniform : ∀ x y z, act x z = act y z ↔ name x = name y)
    (x y a b : X) : act x a = act y a ↔ act x b = act y b :=
  (uniform x y a).trans (uniform x y b).symm

theorem contactRuleMissing :
    ∃ act : Bool → Bool → Bool,
      (∀ x y z, act x z = act y z ↔ x = y) ∧
      (∀ x y, act x y = act y x) ∧
      ¬ (∀ x y, x = y → act x y = true) := by
  refine ⟨fun x y => xor x y,by decide⟩

/-- §§323–330 及 §334 附论。若压到正负两种读数，同号内仍有一对能被
另一测试区分，读数就不能给出具体物体的全部关系。反过来，若任一对同号
物在任一项测试下结果相同，便能给每项测试一个按符号判读的方法。 -/
theorem electricSigns (sign : X → Bool) (trials : Y → X → Prop) :
    (∀ t, Determined sign (trials t)) ↔
    ∀ a b, sign a = sign b → ∀ t, trials t a ↔ trials t b := by
  constructor
  · exact fun h a b e t => (test _ _).mp (h t) a b e
  · exact fun h t => (test _ _).mpr fun a b e => h a b e t

/-- §§329、335–337。每个产物都可以作后续条件，同时每次继续仍要
外部启动。用“可参与”和“足以启动”两种关系，不把第二种偷放进第一种。 -/
theorem reignition :
    ∃ possible active : Bool → Bool → Prop,
      (∀ x y, active x y → possible x y) ∧
      (∀ x, ∃ y, possible x y ∧ possible y x) ∧
      (∃ x y, active x y ∧ ¬ ∃ z, active y z) := by
  refine ⟨Ne,fun x y => x = true ∧ y = false,?_⟩
  decide

/-- §§350–359。由单独观察到偏离，只能比较值，尚不知是否有内在尺度。
同一外界可对于两种不同的自我维持条件产生相反判读。 -/
theorem want (actual : X → Y) (standard : X → Y) :
    Determined actual (fun x => actual x ≠ standard x) ↔
    ∀ x y, actual x = actual y →
      (actual x = standard x ↔ actual y = standard y) := by
  rw [test]
  constructor
  · intro h x y e
    exact ⟨fun a => Classical.byContradiction fun b => ((h x y e).mpr b) a,
      fun b => Classical.byContradiction fun a => ((h x y e).mp a) b⟩
  · intro h x y e
    exact not_congr (h x y e)

/-- §§367–376。从没有一个体永存，到某个时刻再无个体，量词不交换。
自然数只标世代；此模型保留类的延续，却没有恢复同一个个体。 -/
theorem succession :
    ∃ here : Nat → Nat → Prop, (∀ i, ∃ t, here i t) ∧
    (∀ i, ∃ t, ∀ u, t ≤ u → ¬ here i u) ∧ (∀ t, ∃ i, here i t) ∧
    ¬ (∃ i, ∀ t, here i t) := by
  refine ⟨Eq,fun i => ⟨i,rfl⟩,fun i => ⟨i+1,fun u le => ?_⟩,fun t => ⟨t,rfl⟩,?_⟩
  · omega
  · rintro ⟨i,h⟩
    exact Nat.zero_ne_one ((h 0).symm.trans (h 1))

end PhilosophyLean.HegelEncyclopedia.ThroughTheSystem

namespace PhilosophyLean.HegelEncyclopedia.ThroughTheSystem
variable {X Y Z : Type}

/-- §§380、400、447、471。只要善恶两种内容都能以心感到，
即使它们都在后来才得到概念辨明，先出现于同一形式也不足以鉴别。
反过来，任一项内容在受教育后都可以再以感情出现，不损其真。 -/
theorem priorityOfFeeling (form : X → Y) (sound : X → Prop)
    (a b : X) (ha : sound a) (hb : ¬ sound b) (e : form a = form b) :
    ¬ Determined form sound ∧
    (∀ mark : X → Z, Determined mark sound → mark a ≠ mark b) := by
  refine ⟨fun h => hb (((test _ _).mp h a b e).mp ha), ?_⟩
  exact fun _ h k => hb (((test _ _).mp h a b k).mp ha)

/-- §§403、410、453。即使每个内容都可以在一种场合重现，
仍可能从来不能由主体随意唤起。若无需专注也能在任意指定场合唤起，
就不能只用一度复现来解释习惯所成的能力。 -/
theorem stored :
    ∃ (recall : Bool → Bool → Bool → Prop),
      (∀ c, ∃ cue, ∀ attention, recall c cue attention) ∧
      (∀ c cue, recall c cue true ↔ recall c cue false) ∧
      ¬ (∃ c, ∀ cue, recall c cue true) :=
  ⟨fun c cue _ => c = cue,by decide⟩

/-- §§418、448、452。从外在对象本身能否恢复“此时此地”？
同一对象若可以在两个位置被直观，位置就不是对象身份的函数。 -/
theorem hereNow (external : X → Y) (placeTime : X → Z) (a b : X)
    (e : external a = external b) (k : placeTime a ≠ placeTime b) :
    ¬ (∃ read : Y → Z, ∀ x, read (external x) = placeTime x) ∧
    (∃ read : Y × Z → Z, ∀ x, read (external x, placeTime x) = placeTime x) := by
  refine ⟨?_, Prod.snd,fun _ => rfl⟩
  rintro ⟨r,h⟩
  exact k ((h a).symm.trans ((congrArg r e).trans (h b)))

/-- §§434–436。共用工具每次都被修复可让双方不断满足需要。
另以可能情势表示某人凭已有经验仍不能排除的情况。
即便在当前状态双向承认已成立，若另有情势无反向承认，便不能
将“确已获得承认”与“知道自己获得承认”混为一谈。 -/
def certain (accessible : X → X → Prop) (x : X) (p : X → Prop) :=
  ∀ y, accessible x y → p y

theorem serviceAndKnowledge :
    ∃ (available : Bool → Nat → Prop) (sees : Bool → Bool → Prop)
      (recog : Bool → Bool → Bool → Prop),
       (∀ i, available i 0) ∧
       (∀ i j t, available i t → available j (t+1)) ∧
       (∀ i t, available i t) ∧
       (∀ w, sees w w) ∧
       (∀ i j, i ≠ j → recog true i j) ∧
       (recog false false true ∧ ¬ recog false true false) ∧
       ¬ certain sees true (fun w => recog w true false) := by
  refine ⟨fun _ _ => True, fun _ _ => True, fun w i j => i ≠ j ∧ (i = false ∨ w = true),
    fun _ => trivial,fun _ _ _ _ => trivial,fun _ _ => trivial,fun _ => trivial,
    fun _ _ h => ⟨h,Or.inr rfl⟩,by decide,?_⟩
  intro h
  have a := (h false trivial).2
  cases a with
  | inl k => cases k
  | inr k => cases k

/-- §§436、515。若当事人的判断只由所见标记决定，
能够在每一件确有承认的场合知道它，恰要求承认不因这些标记相同而有异。
这多出来的条件在劳作持久性上无从取得。 -/
theorem recognitionTest (visible : X → Y) (acknowledged : X → Prop) :
    (∀ x, acknowledged x → certain (fun a b => visible a = visible b) x acknowledged) ↔
    Determined visible acknowledged := by
  rw [test]
  exact ⟨fun h x y e => ⟨fun a => h x a y e,fun a => h y a x e.symm⟩,
    fun h x a y e => (h x y e).mp a⟩

/-- §§458–459。仅记录基本音节与一并记录区分声调，得出的可辨性不同。
这个二元例只检验省略信息的后果，不能判定任何语言或文字的优劣。 -/
theorem accent :
    ¬ Determined (fun w : Bool × Bool => w.1) (fun w => w.2 = true) ∧
    (∀ p, Determined (fun w : Bool × Bool => (w.1,w.2)) p) := by
  constructor
  · intro h
    cases ((test _ _).mp h (true,true) (true,false) rfl).mp rfl
  · exact (allMarks _).mpr fun _ _ e => e

/-- §§459–464。若先据字读音，再据音知义，两步可合为一步。
直接按字知义只在同音的字所给判断总相同时才必然能分解为上述两步。 -/
theorem soundAndSense (letter : X → Y) (voice : Y → Z) (meaning : X → Prop) :
    Determined (fun x => voice (letter x)) meaning ↔
    Determined letter meaning ∧
      ∀ x y, voice (letter x) = voice (letter y) → (meaning x ↔ meaning y) := by
  constructor
  · intro h
    have k := (test _ _).mp h
    exact ⟨(test _ _).mpr fun x y e => k x y (congrArg voice e),k⟩
  · exact fun h => (test _ _).mpr h.2

/-- §§462、493。“说出即作出”还须有共同承认的制度条件。
相同言辞在两种场合表达同一意思，授权不同，转移效力不同。
反之，若意思和授权共同足以判断效力，记号和授权也足够。 -/
theorem stipulation (words : X → Y) (meaning : Y → Z)
    (valid : X → Prop) (authorized : X → Bool)
    (rule : Determined (fun x => (meaning (words x), authorized x)) valid)
    (a b : X) (same : words a = words b) (ha : valid a) (hb : ¬ valid b) :
    ¬ Determined words valid ∧ authorized a ≠ authorized b ∧
    Determined (fun x => (words x,authorized x)) valid := by
  obtain ⟨read,h⟩ := rule
  refine ⟨(priorityOfFeeling (Z := Z) words valid a b ha hb same).1,?_,
    fun p => read (meaning p.1,p.2),h⟩
  intro e
  apply hb
  apply (h b).mp
  change read (meaning (words b),authorized b)
  rw [← same, ← e]
  exact (h a).mpr ha

/-- §§468、474、479–482。满足排序可以各有唯一最优，
随偏好翻转，最优项没有固定者，不足以给出以自由自身为目的。 -/
theorem happiness :
    ∃ rank : Bool → Bool → Nat,
      (∀ p, ∃ x, ∀ y, (rank p y ≤ rank p x) ∧ (rank p y = rank p x → y = x)) ∧
      ¬ ∃ x, ∀ p y, rank p y ≤ rank p x :=
  ⟨fun p x => if x = p then 1 else 0,by decide⟩

end PhilosophyLean.HegelEncyclopedia.ThroughTheSystem

namespace PhilosophyLean.HegelEncyclopedia.ThroughTheSystem
variable {X Y Z : Type}

/-- §§486、514–517。权利与义务在关系内容上可以一致，
仍不保证同一个人占同一个位置。亲子角色尤其不宜抹去。 -/
theorem differentiatedPersons (duty : X → X → Prop) (a b : X)
    (h : duty a b) (k : ¬ duty b a) :
    ∃ right : X → X → Prop, (∀ i j, right i j ↔ duty j i) ∧
      right b a ∧ ¬ right a b ∧ a ≠ b :=
  ⟨fun i j => duty j i,fun _ _ => Iff.rfl,h,k,fun e => k (by rw [e] at h ⊢; exact h)⟩

/-- §§500–501、531。报复要求每一次回应再成为另一方的根据。
若允许同一对人轮流回应，双方一再更换角色而没有最后一方。
引入第三者并未在数学上自动取消这条生成规则。 -/
def avenger : Nat → Bool
  | 0 => false
  | n+1 => !(avenger n)

theorem repercussion (n : Nat) :
    avenger n ≠ avenger (n+1) ∧ avenger n = avenger (n+2) ∧
    ¬ (∀ k, n ≤ k → avenger k = avenger n) := by
  have h : avenger n ≠ avenger (n+1) := by
    rw [avenger]; cases avenger n <;> decide
  exact ⟨h,by rw [avenger, avenger, Bool.not_not],fun e => h (e (n+1) (by omega)).symm⟩

/-- §§508–517。某一行动不可兼行两职，各职却可以由不同的人完成。
若每一人各有且仅有一个许可行动，分工能否落实到相应主体，
取决于所需职务是否都在这些行动的范围内。 -/
theorem roleCoverage (role : X → Y) (owns : X → Y → Prop)
    (actual : ∀ i, owns i (role i)) (only : ∀ i j, owns i j → role i = j) :
    (∀ j, ∃ i, owns i j) ↔ ∀ j, ∃ i, role i = j := by
  constructor
  · intro h j
    obtain ⟨i,e⟩ := h j
    exact ⟨i,only i j e⟩
  · intro h j
    obtain ⟨i,e⟩ := h j
    exact ⟨i,e ▸ actual i⟩

/-- 主体各自承认某项职责仍可能遗漏一职；另一分配覆盖两职，
却始终没有任何一个人能兼行两者。 -/
theorem differentDuties :
    ∃ p q : Bool → Bool → Prop,
      (∀ i, ∃ j, p i j) ∧ ¬ (∀ j, ∃ i, p i j) ∧
      (∀ j, ∃ i, q i j) ∧ ¬ (∃ i, ∀ j, q i j) :=
  ⟨fun _ j => j = true,Eq,by decide⟩

/-- §§523–527、533–534。甲乙各专一项，交换时能满足双方。
中断互通，生产并未减少、项目仍齐全，个人却可能缺失。 -/
theorem dependence :
    ∃ (make : Bool → Bool → Prop) (reach : Bool → Bool → Bool → Prop),
      (∀ x, ∃ i, make i x) ∧
      (∀ w i, reach w i i) ∧
      (∀ i x, ∃ j, reach true i j ∧ make j x) ∧
      (∀ i, ∃ x, ¬ ∃ j, reach false i j ∧ make j x) :=
  ⟨Eq,fun w i j => w = true ∨ i = j,by decide⟩

/-- §529。两年半到三年的例子。只规定此区间及严重性次序，
依十分之一年为单位，仍不足以选出唯一的实定方案。 -/
theorem determinationOfSentence :
    ∃ f g : Bool → Nat,
      (∀ i, 25 ≤ f i ∧ f i ≤ 30 ∧ 25 ≤ g i ∧ g i ≤ 30) ∧
      f false < f true ∧ g false < g true ∧ f true = g true ∧ f false ≠ g false :=
  ⟨fun i => if i then 30 else 25,fun i => if i then 30 else 28,by decide⟩

/-- §§529–532。事实认定与适用法律分职。如证据不能辨出事实的全部差别，
但这些差别不改变法律结论，结论仍可由同一证据决定。与原文要求证明事实有别。 -/
theorem trial :
    ∃ (evidence : Bool × Bool → Bool) (law : Bool × Bool → Prop),
      (¬ ∀ p, Determined evidence p) ∧ Determined evidence law ∧
      (∃ x, law x) ∧ (∃ x, ¬ law x) := by
  refine ⟨Prod.fst,fun x => x.1 = true,?_,⟨fun b => b = true,fun _ => Iff.rfl⟩,?_⟩
  · intro h
    have e := (allMarks _).mp h (false,false) (false,true) rfl
    cases e
  · exact ⟨⟨(true,false),rfl⟩,⟨(false,false),by decide⟩⟩

/-- §§539–544。多数决对每个输入给出一个决定，不必存在一个固定的人
支配每一次决定。此处只对“一个结果”与“一个实际决断者”作区分。
黑格尔在 §542 要求后者，才拒绝把多数决算作现实的个体性。 -/
def tally (x : Fin 3 → Bool) := (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)

theorem oneDecision :
    (∀ x, ∃ b, tally x = b ∧ ∀ c, tally x = c → c = b) ∧
    (∀ b, tally (fun _ => b) = b) ∧
    ¬ ∃ i, ∀ x, tally x = x i := by
  refine ⟨fun x => ⟨_,rfl,fun _ e => e.symm⟩,by decide,?_⟩
  rintro ⟨i,h⟩
  have e := h (fun j => decide (i = j))
  have k : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases k with rfl|rfl|rfl <;> simp [tally] at e

/-- §§545–547。条约保障“可能和平”，尚不决定和平持续。
在任意长的和平时期之后，仍可构造与前史相符却不延续和平的叙述。 -/
theorem treaty (duration : Nat) :
    ∃ p q : Nat → Bool,
      (∀ n, n ≤ duration → p n = q n) ∧ (∀ n, p n = true) ∧
      (q (duration+1) = false) ∧ (∀ n, ∃ m, n < m ∧ q m = true) := by
  refine ⟨fun _ => true,fun n => decide (n ≠ duration+1), ?_,fun _ => rfl, ?_, ?_⟩
  · intro n e
    simp; omega
  · simp
  · intro n
    exact ⟨n+duration+2,by omega, by simp; omega⟩

/-- §549。同一批事件可依两种对象取舍。各史都选择有关系的事，
乃至二者还有重叠、都保持事实无误，也不保证唯一的目的。 -/
theorem historyAsSelection :
    ∃ (trueEvent : Fin 4 → Prop) (relevant : Bool → Fin 4 → Prop),
      (∀ goal event, relevant goal event → trueEvent event) ∧
      (∃ event, relevant true event ∧ relevant false event) ∧
      (∀ goal, ∃ event, relevant goal event ∧ ¬ relevant (!goal) event) ∧
      (∃ e, ¬ trueEvent e) := by
  refine ⟨fun e => e.val < 3, fun g e => e = 0 ∨ if g then e = 1 else e = 2, ?_,
    ⟨0,?_⟩,?_⟩
  · intro g e h
    cases g <;> simp at h <;> rcases h with rfl|rfl <;> decide
  · exact ⟨Or.inl rfl,Or.inl rfl⟩
  · constructor
    · intro g
      cases g
      · exact ⟨2,by decide⟩
      · exact ⟨1,by decide⟩
    · exact ⟨3,by decide⟩

/-- §552。真宗教由伦理产生，又作为根据在先。若“在先”取为同一严格序，
便相互排斥；把呈现次序和证成根据分开后，不再有同一个序的环。 -/
theorem doublePriority :
    (¬ ∃ r : Bool → Bool → Prop, (∀ a b, r a b → ¬ r b a) ∧
          r false true ∧ r true false) ∧
    ∃ order ground : Bool → Bool → Prop,
      (∀ a b, order a b → ¬ order b a) ∧ (∀ a b, ground a b → ¬ ground b a) ∧
       order false true ∧ ground true false := by
  exact ⟨fun ⟨_,h,p,q⟩ => h _ _ p q,
    fun a b => a = false ∧ b = true,fun a b => a = true ∧ b = false,by decide⟩

/-- §552 的行政论证。纵使有人拒绝某法，若可由他人代行，整体还可继续。
若每种执行方案都须经一个拒绝此法的人，才由拒绝推出没有可行方案。 -/
theorem conscience (needs : X → Y → Prop) (will : Y → Prop) :
    (¬ ∃ plan, ∀ a, needs plan a → will a) ↔
      ∀ plan, ∃ a, needs plan a ∧ ¬ will a := by
  constructor
  · intro h p
    apply Classical.byContradiction
    intro k
    exact h ⟨p, fun a e => Classical.byContradiction fun n => k ⟨a,e,n⟩⟩
  · rintro h ⟨p,f⟩
    obtain ⟨a,e,n⟩ := h p
    exact n (f a e)

end PhilosophyLean.HegelEncyclopedia.ThroughTheSystem

namespace PhilosophyLean.HegelEncyclopedia.ThroughTheSystem
variable {X Y Z : Type}

/-- §§556、559–562。形义不相称有两种方向。仍向外寻找形象，
与内在内容已知而不再以外形为充分表现，不应由同一“未配合”谓词判定。
三个标记只表示本文相互比较的三个位置，不冒充艺术史分类的穷尽证明。 -/
inductive Presentation where
  | seeks
  | fitting
  | inward
  deriving DecidableEq

theorem artForms :
    ¬ Determined (fun x : Presentation => x = .fitting) (fun x => x = .inward) ∧
    (∀ p, Determined (fun x : Presentation => (decide (x = .fitting), decide (x = .inward))) p) := by
  constructor
  · intro h
    have e : (Presentation.inward = .fitting) = (Presentation.seeks = .fitting) := by simp
    cases ((test _ _).mp h .inward .seeks e).mp rfl
  · apply (allMarks _).mpr
    intro x y
    cases x <;> cases y <;> decide

/-- §§554–555、564。若自显须有接受者，宗教共同体里可以有人领受。
在这个意义下，“无人能知”与自显相斥；并不推出每个人已尽知。 -/
theorem manifest :
    (∀ (received : X → Prop), (∃ x, received x) → ¬ ∀ x, ¬ received x) ∧
    (∃ q : Bool → Prop, (∃ x, q x) ∧ ¬ ∀ x, q x) :=
  ⟨fun _ ⟨x,h⟩ deny => deny x h,fun x => x = true,by decide⟩

/-- §§565–571。同一中介的三个环节按时间排作先后，不能再把闭合
也当作严格时间的下一步。这个限制对叙述和对思维所知的关系意义有别。 -/
theorem timeOfReconciliation (before : X → X → Prop)
    (irrefl : ∀ x, ¬ before x x)
    (trans : ∀ x y z, before x y → before y z → before x z)
    (a b c : X) (ab : before a b) (bc : before b c) :
    ¬ before c a :=
  fun ca => irrefl a (trans _ _ _ (trans _ _ _ ab bc) ca)

/-- §§569–571。令 remember 表示共同体最终所认的和解，
route 表示一次经过具体中介的经历。由各人各有一条路径，
不能推出能回认同一个客观环节。反之，若任意两次见证同指，
给定一个人便足以固定其余人可以回认的共同内容。 -/
theorem sharedWitness (route : X → Y → Prop) (remember : Y → Z) (first : X)
    (each : ∀ i, ∃ w, route i w) :
    (∀ i j u v, route i u → route j v → remember u = remember v) ↔
    ∃ content, (∀ i, ∃ w, route i w ∧ remember w = content) ∧
      (∀ i w, route i w → remember w = content) := by
  constructor
  · intro same
    obtain ⟨w,h⟩ := each first
    refine ⟨remember w,?_,fun i u k => same i first u w k h⟩
    intro i
    obtain ⟨u,k⟩ := each i
    exact ⟨u,k,same i first u w k h⟩
  · rintro ⟨_,_,unique⟩ i j u v hu hv
    exact (unique i u hu).trans (unique j v hv).symm

theorem severalWitnesses :
    ∃ route : Bool → Bool → Prop,
      (∀ i, ∃ w, route i w) ∧ ¬ ∃ w, ∀ i, route i w :=
  ⟨Eq,by decide⟩

/-- §§572–573。说宗教和哲学的内容相同，须扣除哲学另论的外在自然和
有限精神。若共同问题域上彼此都不漏项，仍不推出全域相同。 -/
theorem commonRange (within faith speculative : X → Prop)
    (shared : ∀ x, within x → (faith x ↔ speculative x))
    (religious : ∀ x, faith x → within x)
    (extra : ∃ x, speculative x ∧ ¬ within x) :
    (∀ x, faith x → speculative x) ∧ ¬ (∀ x, speculative x → faith x) := by
  obtain ⟨x,h,n⟩ := extra
  exact ⟨fun y a => (shared y (religious y a)).mp a,fun back => n (religious x (back x h))⟩

/-- §573 附论，GW 20 页559–561。每一类都取其最卓越者，
只有在各类没有第二项时，才能由“唯最卓越者”得到“每一物”。
这里把各类视为互不混淆；原文的譬喻和实际的分类未必都服从此设定。 -/
theorem eminent (kind : X → Y) (best : Y → X) (inKind : ∀ y, kind (best y) = y) :
    (∀ x, ∃ y, best y = x) ↔ (∀ x z, kind x = kind z → x = z) := by
  constructor
  · intro all x z e
    obtain ⟨i,rfl⟩ := all x
    obtain ⟨j,rfl⟩ := all z
    rw [inKind,inKind] at e
    exact congrArg best e
  · intro single x
    exact ⟨kind x,single _ _ (inKind _)⟩

/-- §§573–574。以每一物依存于一者代替每一物与一者同一，
仍容许多个相异者和单一根据，不承诺独立自存。 -/
theorem dependenceOnOne :
    ∃ (rests : Bool → Bool → Prop) (one : Bool),
      (∀ x, rests x one) ∧ (∀ x y, rests x y → y = one) ∧
      (∃ x, x ≠ one ∧ ¬ rests x x) :=
  ⟨fun _ y => y = true,true,by decide⟩

/-- §§574–577。上文只问能否认回静止的规定。若还要求“事物的运动
就是认识活动”，至少要能按所认的规定逐步推进。
具体呈现合并后，这恰要求合并的两者在下一步仍能合并。
使用 Option 表示不对从未出现的规定凭空许诺后继。 -/
theorem stepByStep (know : X → Y) (step : X → X) :
    (∃ move : Y → Option Y, ∀ x, move (know x) = some (know (step x))) ↔
    ∀ x y, know x = know y → know (step x) = know (step y) := by
  constructor
  · rintro ⟨f,h⟩ x y e
    exact Option.some.inj ((h x).symm.trans ((congrArg f e).trans (h y)))
  · intro stable
    letI := Classical.propDecidable
    let f := fun y => if h : ∃ x, know x = y then
      some (know (step (Classical.choose h))) else none
    refine ⟨f,fun x => ?_⟩
    have h : ∃ z, know z = know x := ⟨x,rfl⟩
    dsimp only [f]
    rw [dif_pos h, stable _ x (Classical.choose_spec h)]

/-- §§250、267、574–577。一项具体检验。取平方位移序列的位置、
当前步差和个别标记。由位置与步差推出下一状态，不用个别标记。
位置本身若不附加单一轨道的限制，则同一位置仍可有两种后继。 -/
def advance (x : Nat × Nat × Bool) : Nat × Nat × Bool :=
  (x.1 + x.2.1,x.2.1 + 2,!x.2.2)

theorem movingContent :
    (∀ t flag, advance (t*t,2*t+1,flag) = ((t+1)*(t+1),2*(t+1)+1,!flag)) ∧
    (∃ move : Nat × Nat → Option (Nat × Nat), ∀ x : Nat × Nat × Bool,
      move (x.1,x.2.1) = some ((advance x).1,(advance x).2.1)) ∧
    (¬ ∃ move : Nat → Option Nat, ∀ x : Nat × Nat × Bool, move x.1 = some (advance x).1) := by
  refine ⟨?_,⟨fun p => some (p.1+p.2,p.2+2),fun _ => rfl⟩,?_⟩
  · intro t flag
    simp only [advance, Prod.mk.injEq, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
    exact ⟨by omega, trivial⟩
  · rintro ⟨f,h⟩
    have e := (h (0,1,false)).symm.trans (h (0,3,false))
    cases e

/-- 若把论域缩到同一平方轨道，步差由位置确定。核查前段反例的适用范围。 -/
theorem sameOrbit (a b : Nat) (e : a*a = b*b) : 2*a+1 = 2*b+1 := by
  have strict (m n : Nat) (lt : m < n) : m*m < n*n := by
    have h₁ := Nat.mul_le_mul_right m (Nat.le_of_lt lt)
    have h₂ := Nat.mul_lt_mul_of_pos_left lt (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)
    exact Nat.lt_of_le_of_lt h₁ h₂
  rcases Nat.lt_trichotomy a b with lt|eq|gt
  · exact (Nat.ne_of_lt (strict a b lt) e).elim
  · rw [eq]
  · exact (Nat.ne_of_lt (strict b a gt) e.symm).elim

end PhilosophyLean.HegelEncyclopedia.ThroughTheSystem

namespace PhilosophyLean.HegelLogic.Mediation
open PhilosophyLean.HegelLogic
variable {X I A B : Type}

/- GW 11。以下区分成对出现、同时断定和互相生成。先给出命题读法的边界，
再检验关系的保留。后续关于法则、概念和理念的检验复用这几项结构。 -/

-- 11 258–265 自同与相异 在两个位置上，逐项自同与不同位置取得不同规定可以并立。若说两律直接相斥，须将同一扩充为排斥一切差异的单独规定。
theorem twoLaws :
    ∃ f : Bool → Bool, (∀ x, f x = f x) ∧ (∀ x y, x ≠ y → f x ≠ f y) :=
  ⟨id, fun _ => rfl, fun _ _ h => h⟩

-- 11 266–272 两片叶子 规定须按同一方面比较。给两个不同的位置完全相同的属性表，数上为二尚不足以推出一个区别方面。宫廷故事仅据此处转述。
theorem twoLeaves (p : I → Prop) :
    ∃ (v : Bool → I → Prop) (x y : Bool),
      x ≠ y ∧ v x = p ∧ SameContent (v x) (v y) :=
  ⟨fun _ => p, true, false, by decide, rfl, fun _ => Iff.rfl⟩

-- 11 273–277 往返路程 两次走过同一路段，位移为零、路段长为一份、所走路程为两份。三式各有其对象，正距离时没有一个数同时等于三值。
theorem oneRoad (d : Nat) (h : 0 < d) :
    d-d=0 ∧ d+d=2*d ∧ d-d < d ∧ d < d+d := by omega

-- 11 278 翻转的非对称性 把正号作用解释成保持、负号作用解释成翻转，组合可交换且负负得正。两者若都作翻转，正乘正也变号，违背正号的单位作用。
theorem signAction :
    let f := fun x y : Bool => if x then y else !y
    (∀ x y, f x y = f y x) ∧ f false false = true ∧ (!true) ≠ true := by
  dsimp only
  exact ⟨fun x y => by cases x <;> cases y <;> rfl, rfl, by decide⟩

/-- 两端只保留能由另一端支承的角色。 -/
def pairCore (r : X → X → Prop) (p q : X → Prop) (x y : X) :=
  p x ∧ r x y ∧ q y

-- 11 279–283 撤去孤立独立性 规定的独立性若只意味着能单独成立，互相依赖便撤去了这项独立性。若改取有支承的关系为根据，把关系投影到两端再重建时，只要保留原联结，就恰好保留全部原来的成对实例。正面结果依赖原有联结及能配成对的实例。
theorem restorePairs (r : X → X → Prop) (p q : X → Prop) (x y : X) :
    pairCore r (fun a => ∃ b, pairCore r p q a b)
      (fun b => ∃ a, pairCore r p q a b) x y ↔ pairCore r p q x y := by
  constructor
  · rintro ⟨⟨_, h, _, _⟩, e, ⟨_, _, _, k⟩⟩
    exact ⟨h,e,k⟩
  · exact fun h => ⟨⟨y,h⟩,h.2.1,⟨x,h⟩⟩

-- 11 284–288 无辜与缺乏 倘若无辜既无德行又无恶行，德行与恶行便不是逻辑补集。承认某人无德行，不足以推出他有恶行。
theorem lackIsNotVice {virtue vice : X → Prop} {x : X}
    (innocent : ¬ virtue x ∧ ¬ vice x) : ¬ Requires (fun y => ¬ virtue y) vice :=
  fun h => innocent.2 (h x innocent.1)

-- 11 288–293 只保留角色会损失什么 两个关系可以有完全相同的两端，又有完全不同的配对。父子角色均有实例未给出谁是谁的父亲。与上项合读，必须保留联结，才能把消解读成有正面内容的根据。
theorem differentFamilies :
    let r := fun a b : Bool => a=b
    let s := fun a b : Bool => a≠b
    (∀ a, (∃ b, r a b) ∧ (∃ b, s a b)) ∧
    (∀ b, (∃ a, r a b) ∧ (∃ a, s a b)) ∧ ¬ (∃ a b, r a b ∧ s a b) := by
  dsimp only
  exact ⟨fun a => ⟨⟨a,rfl⟩,⟨!a,by cases a <;> decide⟩⟩,
         fun b => ⟨⟨b,rfl⟩,⟨!b,by cases b <;> decide⟩⟩,
         fun ⟨_,_,e,d⟩ => d e⟩

-- 11 294–308 形式和内容 若去掉形式只保留质料，同一质料能有不同形式便不容从中唯一恢复形式。反之能从内容同时还原两者的编码，必须区分形式。此为解释模型，不把抽象质料当作可感物。
theorem matterNeedsForm (encode : A → B → X) (read : X → B)
    (ok : ∀ a b, read (encode a b) = b) (a : A) {u v : B} (h : u ≠ v) :
    encode a u ≠ encode a v :=
  manifestDifference (inside := id) (outside := encode a) (read := read) (ok a) h

-- 11 309–313 从甲推乙 两物都有重量，第一物另有乙，单凭这些还可在第二物上缺乙。第313页说自在相联，不能弱读作同现。若将转移限定于同一类，则跨实例转移等价于该类中有甲概有乙，条件是该类至少有一个兼具二者的见证。
theorem realLink (p q : X → Prop) (exampleBoth : ∃ x, p x ∧ q x) :
    (∀ x y, p x → q x → p y → q y) ↔ Requires p q := by
  obtain ⟨x,h,k⟩ := exampleBoth
  exact ⟨fun f y => f x y h k,fun f _ y _ _ => f y⟩

-- 11 313–321 转移的反例 两个对象都具甲，只有第一个具乙。把支持范围扩为全部对象必须另给一个法则。
theorem coPresence :
    ∃ p q : Bool → Prop, p true ∧ q true ∧ p false ∧ ¬ q false :=
  ⟨fun _ => True,fun x => x=true,trivial,rfl,trivial,by decide⟩

-- 11 321–330 固有性与表现 固定物及其可接受的试验条件。两物在每种允许试验中的表现相同，只要存在一种适当条件，就可以恢复它们是否有该属性。若从来没有适当条件，任意不同属性也可同样不显现。
theorem testsRecover (tests : I → Prop) (p q : Prop) :
    (∀ i, (p ∧ tests i) ↔ (q ∧ tests i)) ↔ ((∃ i, tests i) → (p ↔ q)) := by
  constructor
  · rintro h ⟨i,hi⟩
    exact ⟨fun hp => ((h i).mp ⟨hp,hi⟩).1,fun hq => ((h i).mpr ⟨hq,hi⟩).1⟩
  · exact fun h i => ⟨fun ⟨hp,t⟩ => ⟨(h ⟨i,t⟩).mp hp,t⟩,
                         fun ⟨hq,t⟩ => ⟨(h ⟨i,t⟩).mpr hq,t⟩⟩

-- 11 331–340 同点互入 在同一物中分别有两种质料不矛盾。若每一质料所在的每一点必有另一质料，同时又要求点上相排斥，两者均无实例。把点改小不改变推导。
theorem noOccupiedPoint {p q : X → Prop} (together : SameContent p q)
    (exclusive : Excludes p q) : EmptyContent p ∧ EmptyContent q :=
  neitherIsolated (fun x => (together x).mp) (fun x => (together x).mpr) exclusive

-- 11 341–348 落体例 同一单位下用零和一两个时刻拟合，线性与平方关系完全相合，到二时刻出现分歧。这个算例检验观测与必然性的区别，未替代运动学证明。
theorem fallData :
    (∀ t : Nat, t ≤ 1 → t=t*t) ∧ (2:Nat) ≠ 2*2 := by
  refine ⟨fun t h => ?_, by decide⟩
  have : t = 0 ∨ t = 1 := by omega
  rcases this with rfl | rfl <;> rfl

-- 11 349–353 颠倒的世界 对换南北两极能无损地返回，且同一颠倒法在两端均成立，但逐点的规定全不同。由对称关系只能得到结构对应。
theorem invertedPoles (p : Bool) : (!(!p)) = p ∧ (!p) ≠ p := by cases p <;> decide

-- 11 354–359 整体和部分 同一物可既是上一个整体的部分，又是下一层的整体。用自然数标层次，若每层再分，任何截断都有下一层，单凭两种角色不推出最后的简单者。
theorem divisionDepth :
    ∃ part : Nat → Nat → Prop, (∀ n, ¬ part n n) ∧
      (∀ n, ∃ m, part m n ∧ ∃ k, part k m) :=
  ⟨fun m n => n<m, fun n => Nat.lt_irrefl n,
    fun n => ⟨n+1,Nat.lt_succ_self _,n+2,Nat.lt_succ_self _⟩⟩

/-- 表现与自显分开。给定一套内部变动，表现层能否按同一规则自行继续。 -/
def continueBy (showing : X → A) (move : X → X) (f : A → A) :=
  ∀ x, f (showing x) = showing (move x)

-- 11 360–375 显现是否能自行延续 在一切实际表现上，表现层有确定的后继规则，恰当且仅当同一表现的各种内部来源经变动后仍显现相同。可恢复内在者满足此条件，但还没有说明变动自身的来源。
theorem manifestation (s : X → A) (m : X → X) :
    (∃ f, continueBy s m f) ↔ (∀ x y, s x = s y → s (m x) = s (m y)) := by
  constructor
  · rintro ⟨f,h⟩ x y eq
    exact (h x).symm.trans ((congrArg f eq).trans (h y))
  · intro h
    let _ := Classical.propDecidable
    let f := fun a : A => if e : ∃ x, s x = a then s (m (Classical.choose e)) else a
    refine ⟨f,fun x => ?_⟩
    have e : ∃ z, s z = s x := ⟨x,rfl⟩
    dsimp only [f]
    rw [dif_pos e]
    exact h _ _ (Classical.choose_spec e)

-- 11 375–380 外在起点与自我显现 采用同一可逆表现，把内在过程分别取保持和翻转，产生两个不同的后继。判读无损只保证给定过程能在外面重现，不能生成那个过程。此处限定黑格尔对斯宾诺莎与莱布尼茨的批评所要求的起点。
theorem twoMovements :
    continueBy (id : Bool → Bool) id id ∧ continueBy (id : Bool → Bool) Bool.not Bool.not ∧
      (id : Bool → Bool) ≠ Bool.not :=
  ⟨fun _ => rfl, fun _ => rfl, fun h => by have := congrFun h true; contradiction⟩

-- 11 381–393 从相对必然到无条件 在每个场合都要结果成立，给定条件律后就等价于每项所需条件在每一场合出现。第390页把预设读作自身设定，不能以固定条件下别无结果代替这一过渡。
theorem allConditions {n : I → Prop} {p : X → I → Prop} {a : X → Prop}
    (law : ConditionLaw n p a) :
    (∀ x, a x) ↔ (∀ i, n i → ∀ x, p x i) :=
  ⟨fun h i hi x => law.necessary x (h x) i hi,
   fun h x => law.sufficient x (fun i hi => h i hi x)⟩

-- 11 394–404 有限因果的近因与远因 两段传递若各自保持某一内容，该内容也由起点传到终点。若中间另添一项，终点所需内容便不能只向最早一项索取。
theorem transmitted {r t : X → X → Prop} {p : X → I → Prop}
    (a : Preserves p r) (b : Preserves p t) : Preserves p (Through r t) := by
  rintro x y ⟨z,h,k⟩ i hi
  exact b z y k i (a x z h i hi)

-- 11 405–409 从回路到自我规定 取两端的互相作用分别为函数。若每项在另一端同样返回自身，对方的作用便被本方唯一决定。单有任一回路没有这个保证。这里只给出一种强于原文的解释条件，尚未由作用的存在推得自由。
theorem uniqueReturn (f : X → A) (g h : A → X)
    (fg : ∀ a, f (g a) = a) (hf : ∀ x, h (f x) = x) :
    ∀ a, g a = h a := fun a => ((hf (g a)).symm.trans (congrArg h (fg a)))

end PhilosophyLean.HegelLogic.Mediation

namespace PhilosophyLean.HegelLogic.Mediation
open PhilosophyLean.HegelLogic
variable {X I A B : Type}

-- 12 11–16 从实体到概念 对读第十一卷末。若“更高”要求保留旧说明的每一种可能进程，且有一项新进程确为旧说明所无，则不能反向还原。保留本身容许原地不动。此检验只说明何处要给出新规定，还没有从实体导出新进程。
theorem preserveAndExceed (old new : X → Prop) (keep : ∀ x, old x → new x) :
    (¬ ∀ x, new x → old x) ↔ ∃ x, new x ∧ ¬ old x ∧ (∀ y, old y → new y) := by
  constructor
  · intro h
    apply Classical.byContradiction
    exact fun no => h (fun x hx => Classical.byContradiction fun neg => no ⟨x,hx,neg,keep⟩)
  · rintro ⟨x,h,n,_⟩ r
    exact n (r x h)

-- 12 17–28 统觉与真理标准 把真理的最低条件取为判断值与对象值符合。保持判断值不变而改变对象，任何只读取前者的标准都会失效。这个检验针对抽掉内容的标准，不把康德的统觉直接当成这种标准。
theorem contentFreeCriterion :
    ¬ ∃ test : Bool → Prop, ∀ a b : Bool, test a ↔ a = b := by
  rintro ⟨t,h⟩
  have no := (h true false).mp ((h true true).mpr rfl)
  contradiction

-- 12 29–39 普遍自身作为一项 假若从普遍和特殊的区别直接得到两个互斥的种，把一方仍读作包含所有种的属，另一方只能是空的。须区分普遍作为两者的共同规定与它在这一区别中所占的地位。
theorem genusAsMember (g s : X → Prop) (sub : ∀ x, s x → g x)
    (apart : ∀ x, g x → ¬ s x) : ¬ ∃ x, s x := by
  rintro ⟨x,h⟩
  exact apart x (sub x h) h

-- 12 40–52 固定符号的限度 对读第47–48页的欧拉、兰伯特和第109页的莱布尼茨。任给状态编码，即使无损，若只输入当前符号，仍不能对所有可能过程预测下一状态。第十一卷的表现定理给出在指定过程内可用符号推演的条件。不能因此断言形式化本身不可能。
theorem noStaticCalculus (encode : Bool → A) :
    ¬ ∃ decode : A → Bool, ∀ (m : Bool → Bool) x, decode (encode x) = m x := by
  rintro ⟨d,h⟩
  exact twoMovements.2.2 (funext fun x => (h id x).symm.trans (h Bool.not x))

-- 12 53–64 从述说到判断 把“这朵玫瑰是红的”解释为对象落在谓词范围内，不能将其解释为该谓词恰好圈定此物。两个不同对象共有谓词便足以区分二者。这里尚未纳入第55页所说的言说情境。
theorem predicationNotIdentity {p : X → Prop} {x y : X} (a : p x) (b : p y) (d : x ≠ y) :
    p x ∧ ¬ ∀ z, p z ↔ z = x :=
  ⟨a,fun h => d ((h y).mp b).symm⟩

-- 12 65–70 否定与谓词范围 对仍在颜色领域内的对象，排除红色恰能推出另有一种颜色。仅仅排除红色容许完全没有颜色的对象，这也说明为何无限判断不能靠增加一个否定号辨认。
theorem otherColour (p : I → Prop) (red : I) (n : ¬ p red) :
    (∃ i, p i) ↔ (∃ i, p i ∧ i ≠ red) := by
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i,h,fun e => n (e ▸ h)⟩
  · rintro ⟨i,h,_⟩
    exact ⟨i,h⟩

-- 12 71–74 有些人的幸福 单凭有一位幸福者不能推出另有不幸福者。“有些”作为“仅有些”才负担这一步。后文第二格给出的特称结论也须分辨这两种读法。
theorem someAndOnlySome :
    ¬ ∀ p : Unit → Prop, (∃ x, p x) → ∃ x, ¬ p x := by
  intro h
  obtain ⟨_,n⟩ := h (fun _ => True) ⟨(),True.intro⟩
  exact n True.intro

-- 12 75–78 从所有到属 凡当前所遇者都有某性质，只要仍有一种允许而未遇的情形，就存在与全部记录相容却不能普遍化的取值。由“所有人”到“人”要求说明这种可能性为何已被排除。
theorem unseen {seen kind : X → Prop} {x : X} (hk : kind x) (hs : ¬ seen x) :
    ∃ p : X → Prop, (∀ y, seen y → p y) ∧ ¬ ∀ y, kind y → p y :=
  ⟨seen,fun _ h => h,fun h => hs (h x hk)⟩

-- 12 79–83 从假言到选言 前后件间的充分关系容许两者都不成立，不能给出封闭的选项。后文选言推论需要的穷尽性，必须来自属的划分原则，不能从这种弱读法获得。
theorem conditionalWithoutAlternatives :
    ∃ p q : Prop, (p → q) ∧ ¬ (p ∨ q) := ⟨False,False,id,fun h => h.elim id id⟩

-- 12 84–89 从房子好到以构造为根据 若构造和应然合起来能作中项，同样构造、同样标准的两例必有同样评价。反向也能从评价在这些条件下不变，构成一个只取两者的判准。它不决定哪一项标准应当采用。
theorem groundOfAssessment (shape : X → A) (norm : X → B) (good : X → Prop) :
    (∃ fits : A → B → Prop, ∀ x, good x ↔ fits (shape x) (norm x)) ↔
    (∀ x y, shape x = shape y → norm x = norm y → good x → good y) := by
  constructor
  · rintro ⟨f,h⟩ x y e t a
    apply (h y).mpr
    rw [← e,← t]
    exact (h x).mp a
  · intro h
    exact ⟨fun a b => ∃ z, shape z = a ∧ norm z = b ∧ good z,
      fun x => ⟨fun p => ⟨x,rfl,rfl,p⟩,fun ⟨z,e,t,p⟩ => h z x e t p⟩⟩

-- 12 90–97 墙上两层颜色 若两个中项都在同一对象上成立，又各自无条件地推出相反结果，前提便不能同真。蓝墙例要区分单独涂一种颜色时成立的规则和再覆一层后仍成立的规则。限制条件改变了大前提的效力。
theorem rivalMiddles (b y result : X → Prop) (x : X) (blue : b x) (yellow : y x) :
    ¬ ((∀ z, b z → result z) ∧ (∀ z, y z → ¬ result z)) :=
  fun ⟨h,k⟩ => k x yellow (h x blue)

-- 12 98–103 从第一格到第二格 同一个个别者具有两个谓词，给出二者相交的见证，不能转成全称包含。选共同个别作为中项时，第一格的全称前提并未由此得到证明。
theorem sharedSubject :
    ∃ p q : Bool → Prop, (∃ x, p x ∧ q x) ∧ ¬ ∀ x, p x → q x :=
  ⟨fun _ => True,fun x => x = true,⟨true,True.intro,rfl⟩,
    fun h => by have := h false True.intro; contradiction⟩

-- 12 104–109 定量相等与三项互换 通过第三物得出大小相等永远可行。要从同量还原对象本身，量值必须可以区分任意两个对象。第105页三角形与正方形说明何以不能默认这点。
theorem quantitativeMiddle (size : X → A) :
    (∀ x y z, size x = size z → size y = size z → x = y) ↔
    (∀ x y, size x = size y → x = y) :=
  ⟨fun h x y e => h x y y e rfl,fun h x y _ a b => h x y (a.trans b.symm)⟩

-- 12 110 普卢凯的谓词范围 在两位同属人的对象上，使一位在给定群体内，一位在外。后者不属于该群体中的人，却仍是人。引例的荒诞结论来自默默删去了谓词的范围限制。
theorem restrictedPredicate :
    ∃ group person : Bool → Prop, (∀ x, group x → person x) ∧
      (∃ x, group x) ∧ ∃ y, ¬ (person y ∧ group y) ∧ person y :=
  ⟨fun x => x = true,fun _ => True,fun _ _ => True.intro,⟨true,rfl⟩,
    false,fun h => by have := h.2; contradiction,True.intro⟩

-- 12 111–114 盖尤斯在大前提中 对指定的一人分解全称断言，恰得他的情况加上其余所有人的情况。这解释按逐例枚举证明大前提时的循环，对另有一般根据的证明没有同样后果。
theorem caseInMajor (human mortal : X → Prop) (c : X) (hc : human c) :
    (∀ x, human x → mortal x) ↔ (mortal c ∧ ∀ x, x ≠ c → human x → mortal x) := by
  constructor
  · exact fun h => ⟨h c hc,fun x _ => h x⟩
  · rintro ⟨a,b⟩ x hx
    exact Classical.byCases (fun e : x = c => e.symm ▸ a) (fun n => b x n hx)

-- 12 115–120 地球与月球 类比若在同类中总能传递某一性质，该性质就可完全按类来判定，反向亦然。地球有人这一个前提并没有给出这个判准，因而转入直言推论时还须交代属与种差的关联。
theorem analogy (kind : X → A) (p : X → Prop) :
    (∀ x y, kind x = kind y → p x → p y) ↔ (∃ f : A → Prop, ∀ x, p x ↔ f (kind x)) := by
  constructor
  · intro h
    obtain ⟨f,hf⟩ := (groundOfAssessment kind (fun _ => ()) p).mpr (fun x y e _ => h x y e)
    exact ⟨fun a => f a (),hf⟩
  · rintro ⟨f,h⟩ x y e hp
    exact (h y).mpr (e ▸ (h x).mp hp : f (kind y))

-- 12 121–123 甲既是直接的又作中介 对读本质论的条件律。若甲就是乙的全体必要且充分条件，甲与乙可以互推。只给“若甲则乙”，反推没有保证，条件转为现实的活动也未由此给出。
theorem hypotheticalMiddle {n : I → Prop} {p : X → I → Prop} {a : X → Prop}
    (law : ConditionLaw n p a) (x : X) : (∀ i, n i → p x i) ↔ a x :=
  ⟨law.sufficient x,law.necessary x⟩

-- 12 124–125 选言推论的两个方向 从认定一种到排除其余，用互斥。从排除其余到认定该种，用穷尽。把两条规则作用到每个选项，便可在该位置互相还原肯定和排除式的规定。
theorem disjunctiveMiddle (p : I → Prop) (cover : ∃ i, p i)
    (apart : ∀ i j, p i → p j → i = j) (i : I) :
    p i ↔ (∀ j, j ≠ i → ¬ p j) := by
  constructor
  · exact fun a j n b => n (apart j i b a)
  · intro h
    obtain ⟨j,b⟩ := cover
    have eq : j = i := Classical.byContradiction (fun n => h j n b)
    exact eq ▸ b

-- 12 125–126 扬弃中介后的直接性 若每个对象的各种规定已各自穷尽且互斥，全部选言推论便可由一个直接取值函数替代，原来的关系仍逐点可恢复。这里说明什么意义上中项可以隐去，范围限于已给的对象。
theorem immediateResult (p : X → I → Prop) (cover : ∀ x, ∃ i, p x i)
    (apart : ∀ x i j, p x i → p x j → i = j) :
    ∃ direct : X → I, ∀ x i, p x i ↔ direct x = i := by
  refine ⟨fun x => Classical.choose (cover x),fun x i => ?_⟩
  have a := Classical.choose_spec (cover x)
  exact ⟨fun b => apart x _ i a b,fun e => e ▸ a⟩

-- 12 126–133 客观性与本体论证明 在非空的候选域中给一个确定取值，选言关系能完全恢复，仍可能没有任何值进入另设的经验记录。第129页明拒把客观性限定为感官实存，故此反例只挡住较强的经验解释，也没有证明神的存在。
theorem noSensoryInstance :
    ∃ (p : Unit → Bool → Prop) (f : Unit → Bool) (recorded : Unit → Prop),
      (∀ x i, p x i ↔ f x = i) ∧ (∀ x, ∃ i, p x i) ∧ ¬ ∃ x, recorded x :=
  ⟨fun _ i => true = i,fun _ => true,fun _ => False,fun _ _ => Iff.rfl,
    fun _ => ⟨true,rfl⟩,fun ⟨_,n⟩ => n⟩

end PhilosophyLean.HegelLogic.Mediation

namespace PhilosophyLean.HegelLogic.Mediation
open PhilosophyLean.HegelLogic
variable {X I A B : Type}

-- 12 133–139 机械过程中的传达和反作用 规定从作用者转到受者，又循反方向传回。沿每一条交互边，两端因此对所传规定等值。两端仍能在此规定以外不同，也不能由等值反推有传达活动。
theorem exchange {r : X → X → Prop} {p : X → Prop}
    (transmit : Carries r p p) {x y : X} (a : r x y) (b : r y x) :
    p x ↔ p y := ⟨fun h => transmit _ _ h a,fun h => transmit _ _ h b⟩

-- 12 140–142 同一领域是可抵抗的前提 若有抵抗就须有传达，若有传达就须同处一个领域。即便两者都成立，无抵抗仍能来自不能传达。因而不能从无抵抗判定一方已压倒另一方。
theorem resistance (domain : X → A) (send resist : X → X → Prop)
    (same : ∀ x y, send x y → domain x = domain y)
    (needs : ∀ x y, resist x y → send x y) (x y : X)
    (apart : domain x ≠ domain y) : ¬ resist x y ∧ ¬ send x y :=
  ⟨fun h => apart (same x y (needs x y h)),fun h => apart (same x y h)⟩

-- 12 143–147 中心与法则 让各对象在每次运动中保持所属中心，只能推出任意有限步后仍属该中心。同一中心内即使反复运动，也未必趋至中心。后者须另述运动如何决定位置，不能用共同归属代替。
theorem centerInvariant (center : X → A) (r : X → X → Prop)
    (h : ∀ x y, r x y → center x = center y)
    {n : Nat} {x y : X} (path : Rounds r n x y) : center x = center y := by
  have keep : Preserves (fun z a => a = center z) r :=
    fun u v e _ a => a.trans (h u v e)
  exact preservedAlong keep path _ rfl

-- 12 147 从中心到特定对方 两对象同属一个中心，互不排斥且都只趋向中心，仍无从得出相互定向的张力。形式化中用归属相同和关系不连通明确这一差别。
theorem noPartner :
    ∃ (center : Bool → Bool) (go : Bool → Bool → Prop),
      (∀ x, go x (center x)) ∧ (∀ x y, center x = center y) ∧
      ¬ ∃ x y, x ≠ y ∧ go x y ∧ go y x := by
  refine ⟨fun _ => false,fun _ y => y = false,fun _ => rfl,fun _ _ => rfl,?_⟩
  rintro ⟨x,y,n,h,k⟩
  exact n (k.trans h.symm)

-- 12 148–151 中和之后的再启动 产物有恢复张力的可能与过程自动重来可以分开。以外加条件控制对中性态的逆转。控制未给时中性态维持，先前差别并未因此丧失可恢复性。
theorem restart :
    ∃ move : Bool → Bool → Bool,
      move false true = false ∧ move false false = false ∧ move true false = true :=
  ⟨fun trigger state => trigger && !state,rfl,rfl,rfl⟩

-- 12 152–153 自设条件 要从第一次调节走到在同一过程中再造条件，给出操作后又满足起点规定已足以重复任意有限次。借用生命章节的路径定理举出这一读法，黑格尔说化学的三项推论尚分开，因而此条件不能倒加给一切化学过程。
theorem renewedCondition {p m : X → Prop} {r s : X → X → Prop} (h : Means r s p m p)
    (x : X) (start : p x) (n : Nat) :
    ∃ y z, Rounds (Through r s) n x y ∧ p y ∧ r y z ∧ m z := by
  obtain ⟨y,a,b⟩ := reproduction h start n
  obtain ⟨z,c⟩ := h.available y b
  exact ⟨y,z,a,b,c,h.suitable y z b c⟩

-- 12 154–159 判断准则的相容性 检验黑格尔对康德的反问。处处寻求机械解释和有时寻求目的解释可以并行。若要重得互斥，须添上“处处只准机械解释”等排他要求。此例尚未裁决两种原则的真理地位。
theorem maxims :
    ∃ seekM seekT : Bool → Prop, (∀ x, seekM x) ∧ (∃ x, seekT x) ∧
      ¬ (∀ x, seekM x → ¬ seekT x) :=
  ⟨fun _ => True,fun x => x = true,fun _ => True.intro,⟨true,rfl⟩,
    fun h => h true True.intro rfl⟩

-- 12 160–166 手段如何充当中项 把手段规定为“所有可能后果都合目的、且确能发生作用”的对象。能对每个起点预备这种手段，等价于已有某个手段类使两条前提同时成立。目的可以不拘泥于哪件特定工具。
theorem adequateMeans (r s : X → X → Prop) (start goal : X → Prop) :
    (∃ m, Means r s start m goal) ↔
      (Enabled r start ∧ (∀ x y, start x → r x y →
          (∃ z, s y z) ∧ (∀ z, s y z → goal z))) := by
  constructor
  · rintro ⟨m,h⟩
    exact ⟨h.available,fun x y hx a =>
      ⟨h.effective y (h.suitable x y hx a),fun z => h.produces y z (h.suitable x y hx a)⟩⟩
  · rintro ⟨a,h⟩
    exact ⟨fun y => (∃ z, s y z) ∧ (∀ z, s y z → goal z),
      a,h,fun _ t => t.1,fun _ z t => t.2 z⟩

-- 12 167–172 目的实现与手段保留 若每一项合目的的产品都再能作起点，那么产出和再开始属于同一过程。第169页房屋和钟表的使用耗损说明仅满足外在目的不能保证这一附加条件。
theorem endAsBeginning {r s : X → X → Prop} {p m g : X → Prop}
    (h : Means r s p m g) (renew : ∀ z, g z → p z) : Means r s p m p :=
  ⟨h.available,h.suitable,h.effective,fun x y a b => renew y (h.produces x y a b)⟩

-- 12 173–178 最坏的国家 让两个标准都具约束力，其中一个维系整体、另一个尚未满足。尚能以整体存在与每个方面都符合概念可以分离。选哪一项作维系条件不能由这个例子裁定。
theorem leastAdequacy :
    ∃ havePart : Bool → Prop, havePart true ∧ ¬ (∀ i, havePart i) :=
  ⟨fun i => i = true,rfl,fun h => by have := h false; contradiction⟩

-- 12 179–186 肢体与可分部分 取仍可分离的材料与依赖整体的职能为两项规定。若某情形下整体不再存在而材料留存，则在该情形下材料和肢体职能不能等价。逻辑生命的分析不替代自然生命研究。
theorem organ (whole material role : X → Prop) (requires : ∀ x, role x → whole x)
    (x : X) (part : material x) (broken : ¬ whole x) :
    material x ∧ ¬ role x := ⟨part,fun h => broken (requires x h)⟩

-- 12 187–189 痛与自我维持 让同一个体在一项所需条件缺失时仍存续，经同化后重获所缺。模型能表达欠缺与自持同时存在，不能由欠缺本身推出这种分裂被感受到，更不能直接把痛还原为命题冲突。
theorem lackAndReturn {p : X → Prop} {x y : X} (self : X → A)
    (persist : self x = self y) (missing : ¬ p x) (restored : p y) :
    x ≠ y ∧ ¬ ∃ judge : A → Prop, ∀ z, p z ↔ judge (self z) := by
  constructor
  · exact fun e => missing (e.symm ▸ restored)
  · rintro ⟨judge,h⟩
    apply missing
    apply (h x).mpr
    rw [persist]
    exact (h y).mp restored

-- 12 189–192 繁衍的双重结果 将另一个个体作为对象，并保证代际同属，每一轮都能如此，仍可能完全没有以类自身为对象的活动。反例保留两个类和每类两个可交替的个体，区分成员之间的关系与对类的关系。
theorem repetitionWithoutSelfKnowledge :
    ∃ (kind : Bool × Bool → Bool) (other : Bool × Bool → Bool × Bool)
      (object : Bool → Bool → Prop),
      (∀ x, other x ≠ x ∧ kind (other x) = kind x) ∧
      (∀ a, ∃ x, kind x = a) ∧ (∀ a, ¬ object a a) := by
  refine ⟨Prod.fst,fun x => (x.1,!x.2),fun _ _ => False,?_,fun a => ⟨(a,true),rfl⟩,fun _ h => h⟩
  rintro ⟨a,b⟩
  cases a <;> cases b <;> exact ⟨by decide,rfl⟩

-- 12 191–199 作为对象的普遍者 一种可检验的补充读法。若对象化经同属替换保持不变，即它能在类上良定义，又确实把任一成员引向同属者，则类上的活动恰为自相关。旧证明只给出成员延续。此处还未由延续推出替换无关，更未把数学上的自相关当成精神。
theorem genusReflexivity (kind : X → A) (view : X → X) (act : A → A)
    (represented : ∀ a, ∃ x, kind x = a)
    (descend : ∀ x, act (kind x) = kind (view x)) :
    (∀ a, act a = a) ↔ (∀ x, kind (view x) = kind x) := by
  constructor
  · exact fun h x => (descend x).symm.trans (h _)
  · intro h a
    obtain ⟨x,rfl⟩ := represented a
    exact (descend x).trans (h x)

end PhilosophyLean.HegelLogic.Mediation

namespace PhilosophyLean.HegelLogic.Mediation
open PhilosophyLean.HegelLogic
variable {X I A B : Type}

-- 12 199–204 分析与关系 从整体转到部分，如果“整体”已经按有组成者来识别，关系就在前提中。只知道同一批东西各有组成者，还不能指定哪一个是它的部分。
theorem analysisLosesLink :
    ∃ a b : Bool → Bool → Prop,
      (∀ x, (∃ y, a x y) ↔ (∃ y, b x y)) ∧ a true true ∧ ¬ b true true :=
  ⟨fun x y => x = y,fun x y => (!x) = y,
    fun x => ⟨fun _ => ⟨!x,rfl⟩,fun _ => ⟨x,rfl⟩⟩,rfl,by decide⟩

def countOn (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => Nat.succ (countOn x n)

-- 12 205–208 五加七的续数 用同一后继操作从任意数续数，归纳证明与通常加法一致，再化简五加七。这支持黑格尔所说的操作连续性。用递归定义加法本身不能裁决康德问题中数的表象如何给出。
theorem countContinuously :
    (∀ x n, countOn x n = x + n) ∧ countOn 5 7 = 12 := by
  refine ⟨?_,rfl⟩
  intro x n
  induction n with
  | zero => rfl
  | succ n h => exact congrArg Nat.succ h

-- 12 209–214 耳垂、坏的样本和定义 一项标志可精确划分全部已观察者，同时在未观察的同类上缺失。类的判定若独立于该标志，坏样本就反驳以此作定义。这里取原文耳垂例的逻辑角色，不承认其为经验定律。
theorem badExemplar (kind tested : X → Prop) (x : X) (h : kind x) (n : ¬ tested x) :
    ∃ mark : X → Prop, (∀ y, tested y → (kind y ↔ mark y)) ∧
      (∀ y, mark y → kind y) ∧ kind x ∧ ¬ mark x :=
  ⟨fun y => kind y ∧ tested y,
    fun _ t => ⟨fun a => ⟨a,t⟩,And.left⟩,fun _ a => a.1,h,fun z => n z.2⟩

-- 12 215–219 同一属允许两套划分 依对象的两种规定分别划分，每套都能通过穷尽、归属与排他检验，却把同一对对象分别看成同种与异种。由形式规则还选不出与生命活动相关的那一项。
theorem rivalDivisions :
    ∃ p q : Bool → Bool × Bool → Prop,
      Division (fun _ => True) p ∧ Division (fun _ => True) q ∧
      ∃ x y, (∃ i, p i x ∧ p i y) ∧ ¬ ∃ i, q i x ∧ q i y := by
  have d (f : Bool × Bool → Bool) : Division (fun _ => True) (fun i x => f x = i) :=
    ⟨fun x _ => ⟨_,rfl⟩,fun _ _ _ => True.intro,fun _ _ _ a b => a.symm.trans b⟩
  refine ⟨_,_,d Prod.fst,d Prod.snd,(true,true),(true,false),⟨true,rfl,rfl⟩,?_⟩
  rintro ⟨i,a,b⟩
  have no : true = false := a.trans b.symm
  contradiction

-- 12 220–225 从全等到实在定义 已知一些要素足以确定其余要素，等价于存在从前者恢复后者的规则。这一等价不选定具体的边角方程，也不证明某种辅助作图是唯一的。这里只分析两种定理要求的区别。
theorem recovery (given : X → A) (remaining : X → B) (fallback : B) :
    (∀ x y, given x = given y → remaining x = remaining y) ↔
    (∃ recover : A → B, ∀ x, recover (given x) = remaining x) := by
  constructor
  · intro h
    let _ := Classical.propDecidable
    refine ⟨fun a => if e : ∃ x, given x = a then remaining (Classical.choose e) else fallback,?_⟩
    intro x
    have e : ∃ z, given z = given x := ⟨x,rfl⟩
    dsimp only
    rw [dif_pos e]
    exact h _ _ (Classical.choose_spec e)
  · rintro ⟨f,h⟩ x y e
    exact (h x).symm.trans ((congrArg f e).trans (h y))

-- 12 226–230 理论预选的经验 令被采纳的记录恰好是合乎理论的那些。此时全部入选者都支持理论，在逻辑上总能得到，同时仍可有实际反例。这样重新排列根据和后果不会证成理论。
theorem selectedEvidence (recorded fits : X → Prop) (x : X) (a : recorded x) (b : ¬ fits x) :
    (∀ y, recorded y ∧ fits y → fits y) ∧ ¬ (∀ y, recorded y → fits y) :=
  ⟨fun _ h => h.2,fun h => b (h x a)⟩

-- 12 231–233 善的冲突 两个特殊目的都各有一种能达成的结果，并非有一个结果可以兼得。此处不从形式上的冲突裁决应牺牲哪种善。
theorem conflictOfEnds :
    ∃ g : Bool → Bool → Prop, (∀ aim, ∃ x, g aim x) ∧ ¬ ∃ x, ∀ aim, g aim x := by
  refine ⟨Eq,fun a => ⟨a,rfl⟩,?_⟩
  rintro ⟨x,h⟩
  have no := (h false).trans (h true).symm
  contradiction

-- 12 233–236 执行后仍重复应当 若行动已经满足要求，事后仍判断有一项未实现，则对该项的认识必不准确。这是认识纠正意志立场的局部条件，未由应当预断行动已经成功。
theorem unacknowledged (need : I → Prop) (present known : X → I → Prop)
    (x : X) (done : Complete need present x) (doubt : ¬ Complete need known x) :
    ∃ i, need i ∧ present x i ∧ ¬ known x i := by
  apply Classical.byContradiction
  intro no
  exact doubt (fun i h => Classical.byContradiction fun n => no ⟨i,h,done i h,n⟩)

/-- 给出起点和内部承接规则。可导内容仅由起点和有限次承接生成。 -/
inductive Arises (rule : X → X → Prop) (start : X) : X → Prop
  | first : Arises rule start start
  | follows {x y : X} : Arises rule start x → rule x y → Arises rule start y

-- 12 236–242 从方法到内容 对给定承接规则，逐步产生的内容恰好是每个含起点且经承接仍封闭的范围都得包含的内容。如此可排除从某个预选结果表偷加内容。规则本身仍是参数，绝对方法所要求的自行规定尚多一步。
theorem internalContent (rule : X → X → Prop) (start y : X) :
    Arises rule start y ↔
      ∀ p : X → Prop, p start → (∀ a b, p a → rule a b → p b) → p y := by
  constructor
  · intro d p init step
    induction d with
    | first => exact init
    | follows _ t ih => exact step _ _ ih t
  · exact fun h => h (Arises rule start) .first (fun _ _ a b => .follows a b)

-- 12 242–245 第一个否定的内容 若能由“他者”确定它是谁的他者，那么两种不同的起点不能都落入同一空结果。反向也成立，只要起点可区分，便能在结果上恢复起点。恢复只关涉来源，不能代替原文关于否定的规定。
theorem determinateOther (neg : X → A) (base : X) :
    (∀ x y, neg x = neg y → x = y) ↔ (∃ fromWhat : A → X, ∀ x, fromWhat (neg x) = x) :=
  recovery neg id base

-- 12 245–248 两次否定与保留 如果把第二个否定严格读成第一个变换的逆向复原，且每次都保留所有规定，则第一步无从获得新规定。这使两次翻转的图式和有内容的返回分开，三或四的计数不改变问题。
theorem involutionStalls (neg : X → X) (p : X → I → Prop)
    (back : ∀ x, neg (neg x) = x) (keep : ∀ x i, p x i → p (neg x) i) :
    ∀ x, SameContent (p x) (p (neg x)) := by
  intro x i
  refine ⟨keep x i,fun h => ?_⟩
  have r := keep _ _ h
  rw [back] at r
  exact r

-- 12 248–250 结果可作新起点 由某一步已得结果另起一段，其每个可导项都属于原起点所展开的内容。若第二段还能推回起点，两处可导的范围便完全相同。这不要求各时点已经明说的内容相同。
theorem newBeginning {r : X → X → Prop} {x y : X} (forward : Arises r x y) :
    (∀ z, Arises r y z → Arises r x z) ∧
    ((∀ z, Arises r x z ↔ Arises r y z) ↔ Arises r y x) := by
  have expand {a b : X} (start : Arises r a b) (z : X) (d : Arises r b z) : Arises r a z :=
    (internalContent _ _ _).mp d _ start (fun _ _ u v => .follows u v)
  exact ⟨expand forward,fun h => (h x).mp .first,
    fun back z => ⟨expand back z,expand forward z⟩⟩

-- 12 250–252 奠基和充实可以同时成立 两个环节互可导出，都能导出同一范围，而第二处明说了第一处未说的规定。对读旧定理 returnCannotErase，这里把向后奠基与沿前进方向保留内容分成两种关系。
theorem foundedAndEnriched :
    ∃ (r : Bool → Bool → Prop) (p : Bool → Bool → Prop),
      Arises r false true ∧ Arises r true false ∧
      (∀ z, Arises r false z ↔ Arises r true z) ∧
      (∀ i, p false i → p true i) ∧ Difference (p true) (p false) := by
  let r := fun x y : Bool => x ≠ y
  have f : Arises r false true := .follows .first (by decide)
  have b : Arises r true false := .follows .first (by decide)
  exact ⟨r,fun x i => i = false ∨ x = true,f,b,(newBeginning f).2.mpr b,
    fun _ _ => Or.inr rfl, true,Or.inr rfl,by decide⟩

-- 12 252–253 自由放出与普通过渡 即使起点和终点互为根据，外在领域里仍可分别配以相同或不同的关系，两种配法都允许从外在者回到同一逻辑内容。因此从逻辑闭合及可回读性不能唯一得出时空如何规定。原文自己也把这里与通常的过渡分开。
theorem releaseUnderdetermined (r : X → X → Prop) (x y : X)
    (f : Arises r x y) (b : Arises r y x) :
    (∀ z, Arises r x z ↔ Arises r y z) ∧
      ∃ (emit : X → X × Bool) (readBack : X × Bool → X)
        (s t : X × Bool → X × Bool → Prop),
        (∀ a, readBack (emit a) = a) ∧
        (∀ a c, (∃ u v, readBack u = a ∧ readBack v = c ∧ s u v) ↔ Arises r a c) ∧
        (∀ a c, (∃ u v, readBack u = a ∧ readBack v = c ∧ t u v) ↔ Arises r a c) ∧ s ≠ t := by
  refine ⟨(newBeginning f).2.mpr b,fun a => (a,false),Prod.fst,
    fun u v => Arises r u.1 v.1,fun u v => Arises r u.1 v.1 ∧ u.2 = v.2,fun _ => rfl,?_,?_,?_⟩
  · intro a c
    exact ⟨fun ⟨_,_,e,d,h⟩ => e ▸ d ▸ h,fun h => ⟨(a,false),(c,false),rfl,rfl,h⟩⟩
  · intro a c
    exact ⟨fun ⟨_,_,e,d,h⟩ => e ▸ d ▸ h.1,fun h => ⟨(a,false),(c,false),rfl,rfl,h,rfl⟩⟩
  · intro e
    have d := congrFun (congrFun e (x,true)) (x,false)
    have h : Arises r x x ∧ true = false := d.mp Arises.first
    exact Bool.noConfusion h.2

end PhilosophyLean.HegelLogic.Mediation

namespace PhilosophyLean.HegelLogic.Mediation
open PhilosophyLean.HegelLogic
variable {X A : Type}

-- GW 12，271–280 页附稿。若每一可达状态皆有后继，就能走完任给的有限步数。这是充分条件。附稿 274 页以静止为重新开始，本文 150 页的中性产物可供对读。
theorem restAndRenewal {x : X} {r : X → X → Prop} (renew : ∀ y, Arises r x y → ∃ z, r y z) :
    ∀ n, ∃ y, Rounds r n x y ∧ Arises r x y := by
  intro n
  induction n with
  | zero => exact ⟨x,rfl,.first⟩
  | succ n h =>
    obtain ⟨y,path,a⟩ := h
    obtain ⟨z,b⟩ := renew y a
    exact ⟨z,⟨y,path,b⟩,.follows a b⟩

-- 12 299–309 附稿的玫瑰和彗星 限在给定主词范围内的普遍谓词确能和主词换位，删去这个范围便失效。玫瑰例中“有色”的范围和彗星例中“这个”担负的普遍性须分开。一个返回的彗星仍只给特称见证。
theorem limitedConversion (subject predicate : X → Prop) (h : ∀ x, subject x → predicate x)
    (wider : ∃ x, predicate x ∧ ¬ subject x) :
    (∀ x, subject x ↔ (predicate x ∧ subject x)) ∧ ¬ ∀ x, predicate x → subject x := by
  obtain ⟨x,a,b⟩ := wider
  exact ⟨fun y => ⟨fun p => ⟨h y p,p⟩,And.right⟩,fun k => b (k x a)⟩

end PhilosophyLean.HegelLogic.Mediation

namespace PhilosophyLean.HegelEncyclopedia.Essence

open HegelLogic.RealMeasure
variable {X Y Z : Type}

/- §§112–115. Re-use the 1812/13 exclusion test only as a model.
Removing every predicate cannot preserve a nonempty original content. -/
theorem residual (r : X → Y → Prop) (p : X → Prop) {a : X} (h : p a) :
    back r p ≠ (fun _ => False) ∧
    (∀ x, back r (back r p) x ↔ back r p x) := by
  obtain ⟨keep,_,stable⟩ := mediatedResult r p
  exact ⟨fun e => show False from (congrFun e a).mp (keep a h), stable⟩

/- §§115–118. A restricted family can lose a distinction. The converse
needs a separating predicate for each distinct pair. -/
theorem comparing (p : Y → X → Prop) :
    (∀ a b, (∀ y, p y a ↔ p y b) → a = b) ↔
    ∀ a b, a ≠ b → ∃ y, ¬ (p y a ↔ p y b) := by
  constructor
  · intro h a b ne
    apply Classical.byContradiction
    intro missing
    exact ne (h a b (fun y => Classical.byContradiction (fun bad => missing ⟨y,bad⟩)))
  · intro h a b same
    apply Classical.byContradiction
    intro ne
    obtain ⟨y,bad⟩ := h a b ne
    exact bad (same y)

/- §§119–120. Exclusive at each place, mutually dependent across places. -/
def reverse (x : Nat × Bool) := (x.1, !x.2)

theorem sixMiles (x : Nat × Bool) :
    reverse x ≠ x ∧ reverse (reverse x) = x ∧
    (reverse x).1 = x.1 ∧
    ¬ ∃ assign : Nat → Bool, ∀ y : Nat × Bool, assign y.1 = y.2 := by
  obtain ⟨n,b⟩ := x
  refine ⟨?_,?_,rfl,?_⟩
  · simp [reverse]
  · simp [reverse]
  · rintro ⟨f,h⟩
    have e : true = false := (h (6,true)).symm.trans (h (6,false))
    cases e

/- §§121–123. Endorsement of a reason is a separate operation. -/
theorem groundsAndWill (good : X → Prop) {x : X} (hx : good x) :
    ∃ take leave : X → Prop, (∀ y, take y → good y) ∧
      (∀ y, leave y → good y) ∧ take x ∧ ¬ leave x :=
  ⟨(· = x),fun _ => False, fun _ e => e.symm ▸ hx, fun _ h => False.elim h,rfl,id⟩

/- §§124–130. Rows (things) and columns (properties) of the same relation.
A list of which columns are nonempty does not recover their incidence. -/
theorem carriers :
    ∃ r s : Bool → Bool → Prop,
      (∀ p, (∃ x, r x p) ∧ (∃ x, s x p)) ∧
      (∀ x, (∃ p, r x p) ∧ (∃ p, s x p)) ∧
      (∀ x p, r x p ↔ ¬ s x p) :=
  ⟨(· = ·),(· ≠ ·),by decide⟩

/- §§131–133. Arbitrarily long mediation need not multiply bearers. -/
def iterateOther (f : X → X) (x : X) : Nat → X
  | 0 => x
  | n+1 => f (iterateOther f x n)

theorem noLast (x : Nat × Bool) (n : Nat) :
    iterateOther reverse x (n+1) ≠ iterateOther reverse x n ∧
    iterateOther reverse x (n+2) = iterateOther reverse x n := by
  have h := sixMiles (iterateOther reverse x n)
  exact ⟨h.1,h.2.1⟩

/- §§133–135. Holding the internal arrangement fixed, ignore variation
in the external presentation exactly for readings invariant under it. -/
theorem doubleForm (style : Y) (v : X × Y → Z) :
    (∃ read : X → Z, ∀ x y, v (x,y) = read x) ↔
      ∀ x y z, v (x,y) = v (x,z) := by
  constructor
  · rintro ⟨_,h⟩ x y z
    exact (h x y).trans (h x z).symm
  · exact fun h => ⟨fun x => v (x,style),fun x y => h x y style⟩

end PhilosophyLean.HegelEncyclopedia.Essence

namespace PhilosophyLean.HegelLogic.Comparison
open PhilosophyLean.HegelLogic.RealMeasure
universe u v w
variable {A B I : Type}

/- GW 11，258–260、270–271。若不许有两个完全相同的东西，所需的是
   比较的根据合起来足以分开任意两项。这与同一物等于自身可以同真。 -/
def Agrees (f : I → A → B) (x y : A) := ∀ i, f i x = f i y

theorem determined (f : I → A → B) :
    (∀ x, Agrees f x x) ∧
    ((∀ x y, Agrees f x y → x=y) ↔ (∀ x y, x≠y → ∃ i, f i x ≠ f i y)) := by
  refine ⟨fun _ _ => rfl,⟨?_,?_⟩⟩
  · intro h x y diff
    exact Classical.byContradiction fun no => diff (h x y fun i =>
      Classical.byContradiction fun ne => no ⟨i,ne⟩)
  · intro h x y same
    exact Classical.byContradiction fun ne => (h x y ne).elim (fun i k => k (same i))

/- 第260–262页。重用前章的关系性返回。以排斥列相同试释同一。
   这种同一对单项的返回恰有双向包含的内容，单向不足。 -/
def inside (R : A → B → Prop) (x y : A) := back R (fun z => z=x) y

theorem oneDirection (R : A → B → Prop) (x y : A) :
    inside R x y ↔ ∀ b, R x b → R y b := by
  constructor
  · intro h b p
    exact h b (by rintro _ rfl; exact p)
  · intro h b p
    exact h b (p x rfl)

theorem twoDirections (R : A → B → Prop) (x y : A) :
    (inside R x y ∧ inside R y x ↔ SameContent (R x) (R y)) ∧
    (SameContent (R x) (R y) ↔ SameContent (inside R x) (inside R y)) := by
  rw [oneDirection,oneDirection]
  constructor
  · exact ⟨fun h b => ⟨h.1 b,h.2 b⟩,fun h => ⟨fun b => (h b).mp,fun b => (h b).mpr⟩⟩
  · have e (u : A) : SameContent (R u) (against R (fun z => z=u)) :=
      fun b => ⟨fun p => by rintro _ rfl; exact p,fun q => q u rfl⟩
    have r := appearanceAndBasis R (fun z => z=x) (fun z => z=y)
    exact ⟨fun h => r.mp (fun b => (e x b).symm.trans ((h b).trans (e y b))),
      fun h b => (e x b).trans (((r.mpr h) b).trans (e y b).symm)⟩

theorem asymmetricReturn :
    ∃ R : Bool → Bool → Prop, (∀ x, ∃ b, R x b) ∧
      inside R false true ∧ ¬inside R true false := by
  refine ⟨fun x b => b=true ∨ x=true,fun _ => ⟨true,Or.inl rfl⟩,
    (oneDirection _ _ _).mpr (fun _ _ => Or.inr rfl),?_⟩
  intro h
  have k := (oneDirection _ _ _).mp h false (Or.inr rfl)
  exact k.elim Bool.false_ne_true Bool.false_ne_true

/- 第263–264页。将回答的信息作用限于能排除哪些原先可能的解释。
   指定对象是植物，另一个规定可以为真也可以为假。 -/
def settles (D : A → Prop) (p : A → Prop) :=
  ∀ x y, D x → D y → (p x ↔ p y)

theorem plantAnswer (D p : A → Prop) (a b : A) (ha : D a) (hb : D b)
    (yes : p a) (no : ¬p b) :
    SameContent (fun x => D x ∧ (D x → D x)) D ∧
    ¬settles (fun x => D x ∧ (D x → D x)) p ∧
    settles (fun x => D x ∧ p x) p := by
  exact ⟨fun _ => ⟨And.left,fun d => ⟨d,id⟩⟩,
    fun h => no ((h a b ⟨ha,id⟩ ⟨hb,id⟩).mp yes),
    fun _ _ h k => ⟨fun _ => k.2,fun _ => h.2⟩⟩

/- 第265–266页。若把同一规定根据删去，原本的相斥就失效。
   这里不把两个判断都成立当作否定之否定。 -/
theorem sameGround (p q : A → Prop) :
    (∀ a, ¬(p a ∧ ¬q a)) ↔ Requires p q := by
  exact ⟨fun h a u => Classical.byContradiction (fun v => h a ⟨u,v⟩),
    fun h a pair => pair.2 (h a pair.1)⟩

/- 第267–272页。对同一对对象，保留所有“就此而言”的比较结果。
   若两个比较方式给出相同的相等范围，也给出同样的不等范围，反之亦然。
   这并不要求在同一方面上既等又不等。 -/
def sameAt (f : I → A → B) (x y : A) (i : I) := f i x=f i y
def unlikeAt (f : I → A → B) (x y : A) (i : I) := f i x≠f i y

theorem completeComparison (f g : I → A → B) (x y : A) :
    (SameContent (sameAt f x y) (sameAt g x y) ↔
     SameContent (unlikeAt f x y) (unlikeAt g x y)) ∧
    Excludes (sameAt f x y) (unlikeAt f x y) := by
  refine ⟨⟨fun h i => not_congr (h i),?_⟩,fun _ e n => n e⟩
  intro h i
  exact ⟨fun e => Classical.byContradiction (fun n => (h i).mpr n e),
    fun e => Classical.byContradiction (fun n => (h i).mp n e)⟩

def leaf (i : Bool) (x : Bool × Bool) := if i then x.2 else x.1

theorem twoLeaves :
    let a := (false,false)
    let b := (false,true)
    a≠b ∧ Agrees (fun _ : Bool => Prod.fst) a b ∧
      (∀ x y, Agrees leaf x y → x=y) ∧
      sameAt leaf a b false ∧ unlikeAt leaf a b true ∧
      ¬Requires (sameAt leaf a b) (unlikeAt leaf a b) := by
  refine ⟨by decide,fun _ => rfl,fun _ _ e => Prod.ext (e false) (e true),
    rfl,Bool.false_ne_true,?_⟩
  intro req
  exact req false rfl rfl

/-- 若各有相等与不等的方面，共属一次比较能给出相异的关系项。
   指标间的联系只取“属于同一对对象的这次比较且方面不同”。 -/
theorem comparedTogether (f : I → A → B) (x y : A)
    (eq : ∃ i, sameAt f x y i) (ne : ∃ j, unlikeAt f x y j) :
    Relational (fun i j => sameAt f x y i ∧ unlikeAt f x y j ∧ i≠j)
      (sameAt f x y) (unlikeAt f x y) ∧
    ¬(Requires (sameAt f x y) (unlikeAt f x y) ∧
      Requires (unlikeAt f x y) (sameAt f x y)) := by
  obtain ⟨i,hi⟩ := eq
  obtain ⟨j,hj⟩ := ne
  refine ⟨⟨fun k => ⟨fun h => ⟨j,⟨h,hj,fun e => hj (e ▸ h)⟩,hj⟩,fun ⟨_,p,_⟩ => p.1⟩,
    fun l => ⟨fun h => ⟨i,⟨hi,h,fun e => h (e ▸ hi)⟩,hi⟩,fun ⟨_,p,_⟩ => p.2.1⟩⟩,?_⟩
  intro req
  exact (neitherIsolated req.1 req.2 (completeComparison f f x y).2).1 i hi

end PhilosophyLean.HegelLogic.Comparison
