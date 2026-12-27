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

按正文及作者附释给出过渡所据的各项规定。论证的范围取决于声明中的前提。
第 185 节的前提倍增另见 HegelSyllogism。第 189 节逐格说明中介，
第 575 至 577 节分别写到自然、精神和自知的理性。C16–C18 依次读 §17 和 §574、§189、§§575–577。 -/

variable {A B C X S : Type}

-- §8. 自由、精神、神属于意识的经验，感性经验不能尽其范围。
theorem experienceWider {conscious experienced sensible : X → Prop}
    (enters : Requires conscious experienced) (case : ∃ x, conscious x ∧ ¬ sensible x) :
    Difference experienced sensible := by
  obtain ⟨x, aware, notSensed⟩ := case
  exact ⟨x, enters x aware, notSensed⟩

/-- §14, GW 20, 56. Hegel connects the systematic character of science with the way concrete
truth unfolds within itself and holds itself together in unity. Reading the determination of
its own differences as part of this unfolding supplies the second premise. -/
theorem determinationsOfTheConcrete :
    ∀ (T D : Type) (concreteTruth unfolds holdsTogether : T → Prop) (difference determined : T → D
      → Prop), (∀ (t : T), (concreteTruth t) → (unfolds t) ∧ (holdsTogether t)) → (∀ (t : T),
      (unfolds t) → (∀ (d : D), (difference t d) → (determined t d))) → ∀ (t : T), (concreteTruth
      t) → (holdsTogether t) ∧ (∀ (d : D), (difference t d) → (determined t d)) := by
  intro T D concreteTruth unfolds holdsTogether difference determined whole develops t h
  exact ⟨(whole t h).2,develops t (whole t h).1⟩

/-- §§28–29, GW 20, 70–71. The omitted determination spells out Hegel's characterization of the
predicate as limited even in relation to the wealth of the representation. The claim concerns
the use of each predicate by itself. -/
theorem theLimitedContentOfAPredicate :
    ∀ (S P D : Type) (finitePredicate exhausts : P → S → Prop) (inRepresentation : S → D → Prop)
      (expresses : P → D → Prop), (∀ (p : P) (s : S), (finitePredicate p s) → (∃ (d : D),
      (inRepresentation s d) ∧ ¬expresses p d)) → (∀ (p : P) (s : S), (exhausts p s) → (∀ (d : D),
      (inRepresentation s d) → (expresses p d))) → (∀ (p : P) (s : S), (finitePredicate p s) →
      ¬exhausts p s) := by
  intro S P D finitePredicate exhausts inRepresentation expresses limited complete p s pred all
  obtain ⟨d,present,missing⟩ := limited p s pred
  exact missing (complete p s all d present)

/-- §§38–39, GW 20, 75–77. Hegel distinguishes a great multitude of similar perceptions from
universality and an observed succession from a necessary connection. The conclusion concerns the
proposed derivation of the form of a law from such perception alone. -/
theorem repeatedPerceptionsAndNecessity :
    ∀ (P : Type) (manyAlike observedSequence warrantsUniversality warrantsNecessity warrantsLaw :
      P → Prop), (∀ (p : P), (manyAlike p) → ¬warrantsUniversality p) → (∀ (p : P),
      (observedSequence p) → ¬warrantsNecessity p) → (∀ (p : P), (warrantsLaw p) →
      (warrantsUniversality p) ∧ (warrantsNecessity p)) → (∀ (p : P), (manyAlike p) ∨
      (observedSequence p) → ¬warrantsLaw p) := by
  intro P manyAlike observedSequence warrantsUniversality warrantsNecessity warrantsLaw multitude succession needs p basis law
  obtain ⟨all,necessary⟩ := needs p law
  rcases basis with alike | order
  · exact multitude p alike all
  · exact succession p order necessary

/-- §§43–44, GW 20, 80–81. The condition on the use of categories is taken from §43. The
exclusion of the absolute from what is given in perception is a separate premise stated in §44. -/
theorem theLimitOfTheUseOfCategories :
    ∀ (C O : Type) (category : C → Prop) (determines raisesToExperience : C → O → Prop)
      (givenInPerception : O → Prop) (absolute : O), (∀ (c : C) (x : O), (category c) →
      (determines c x) → (givenInPerception x)) → (∀ (c : C) (x : O), (category c) →
      (givenInPerception x) → (determines c x) → (raisesToExperience c x)) → ¬givenInPerception
      absolute → (∀ (c : C), (category c) → (∀ (x : O), (determines c x) → (raisesToExperience c
      x)) ∧ ¬determines c absolute) := by
  intro C O category determines raisesToExperience givenInPerception absolute requires objective absent c cat
  exact ⟨fun x h => objective c x cat (requires c x cat h) h,fun h => absent (requires c absolute cat h)⟩

/-- §§65–66, GW 20, 106–108. The central point of §66 is the production of this immediacy by the
mediated activity. The mediation concerns the knowledge now at hand. Both the activity and the
dependence on it are required. -/
theorem immediacyAsTheResultOfMediation :
    ∀ (K A : Type) (readilyPresent acquiredThroughMediation : K → Prop) (resultsFrom : K → A →
      Prop) (mediatedActivity : A → Prop), (∀ (k : K) (a : A), (resultsFrom k a) →
      (mediatedActivity a) → (acquiredThroughMediation k)) → (∀ (k : K), (readilyPresent k) → (∃
      (a : A), (resultsFrom k a) ∧ (mediatedActivity a)) → (readilyPresent k) ∧
      (acquiredThroughMediation k) ∧ ¬(∀ (x : K), (readilyPresent x) → ¬acquiredThroughMediation
      x)) := by
  intro K A readilyPresent acquiredThroughMediation resultsFrom mediatedActivity production k present history
  obtain ⟨a,result,activity⟩ := history
  have mediated := production k a result activity
  exact ⟨present,mediated,fun excludes => excludes k present mediated⟩

/-- §§89–90, GW 20, 128–130. The last condition is attached to the same determination. Hegel
specifies the moment of reflection in moving from determinate being to a determinate entity. -/
theorem theQualityOfDeterminateBeing :
    ∀ (X D : Type) (determinateBeing something : X → Prop) (hasImmediateDetermination quality
      reflectedIn : X → D → Prop), (∀ (x : X), (determinateBeing x) → (∃ (d : D),
      (hasImmediateDetermination x d))) → (∀ (x : X) (d : D), (hasImmediateDetermination x d) →
      (quality x d)) → (∀ (x : X) (d : D), (determinateBeing x) → (quality x d) → (reflectedIn x
      d) → (something x)) → (∀ (x : X), (determinateBeing x) → (∃ (d : D),
      (hasImmediateDetermination x d) ∧ (quality x d) ∧ ((reflectedIn x d) → (something x)))) := by
  intro X D determinateBeing something hasImmediateDetermination quality reflectedIn determined immediate reflected x h
  obtain ⟨d,present⟩ := determined x h
  have q := immediate x d present
  exact ⟨d,present,q,reflected x d h q⟩

/-- §100, GW 20, 136. The claim concerns the exclusive treatment of quantity leading to the
antinomy of divisibility in §100, remark 2. No mathematical theory of divisibility is assumed. -/
theorem theOneSidedDivisionOfSpaceAndTime :
    ∀ (Q : Type) (continuous discrete plurality commonUnit takenAsContinuousOnly
      takenAsDiscreteOnly adequate : Q → Prop), (∀ (q : Q), (continuous q) → (plurality q)) → (∀
      (q : Q), (plurality q) → (discrete q)) → (∀ (q : Q), (discrete q) → (commonUnit q)) → (∀ (q
      : Q), (commonUnit q) → (continuous q)) → (∀ (q : Q), (adequate q) → (takenAsContinuousOnly
      q) → (continuous q) ∧ ¬discrete q) → (∀ (q : Q), (adequate q) → (takenAsDiscreteOnly q) →
      (discrete q) ∧ ¬continuous q) → (∀ (q : Q), (takenAsContinuousOnly q) ∨ (takenAsDiscreteOnly
      q) → ¬adequate q) := by
  intro Q continuous discrete plurality commonUnit takenAsContinuousOnly takenAsDiscreteOnly adequate many separate unit continuity left right q h full
  have both : continuous q ↔ discrete q := ⟨fun c => separate q (many q c),fun d => continuity q (unit q d)⟩
  rcases h with c | d
  · obtain ⟨hc,hd⟩ := left q full c
    exact hd (both.mp hc)
  · obtain ⟨hd,hc⟩ := right q full d
    exact hc (both.mpr hd)

/-- §§107–109, GW 20, 141. The second premise reads the initial sense of the measureless in
§109. A change of quality is required in addition to a change of magnitude. The text supplies no
general numerical boundary. -/
theorem quantitativeAlterationAsAChangeOfQuality :
    ∀ (X Q M : Type) (quality : X → Q) (magnitude : X → M) (underRule : X → Prop) (boundQuality :
      Q) (beyondMeasure : X → X → Prop), (∀ (x : X), (underRule x) → (quality x) = boundQuality) →
      (∀ (x y : X), (underRule x) → (magnitude x) ≠ (magnitude y) → ¬underRule y → (beyondMeasure
      x y)) → (∀ (x y : X), (underRule x) → (magnitude x) ≠ (magnitude y) → (quality x) ≠ (quality
      y) → ¬underRule y ∧ (beyondMeasure x y)) := by
  intro X Q M quality magnitude underRule boundQuality beyondMeasure attached beyond x y hx quantity different
  have outside : ¬underRule y := fun hy => different ((attached x hx).trans (attached y hy).symm)
  exact ⟨outside,beyond x y hx quantity outside⟩

/-- §§119–121, GW 20, 149–152. The existential dependencies concern opposed terms, whereas
exclusion concerns a determination at one position. In §§120–121 the treatment of the two as
self-subsistent gives way to ground as the unity of identity and difference. -/
theorem eachOppositeHasItsOwnOther :
    ∀ (X : Type) (positive negative : X → Prop) (opposed : X → X → Prop), (∀ (x : X), (positive x)
      → ¬negative x) → (∀ (x : X), (positive x) → (∃ (y : X), (opposed x y) ∧ (negative y))) → (∀
      (y : X), (negative y) → (∃ (x : X), (opposed x y) ∧ (positive x))) → ((∃ (x : X), (positive
      x)) ↔ (∃ (y : X), (negative y))) ∧ (∀ (x : X), (positive x) → (∃ (y : X), (opposed x y) ∧
      (negative y) ∧ x ≠ y)) := by
  intro X positive negative opposed excludes needsNegative needsPositive
  constructor
  · constructor
    · rintro ⟨x,h⟩
      obtain ⟨y,_,n⟩ := needsNegative x h
      exact ⟨y,n⟩
    · rintro ⟨y,h⟩
      obtain ⟨x,_,p⟩ := needsPositive y h
      exact ⟨x,p⟩
  · intro x p
    obtain ⟨y,r,n⟩ := needsNegative x p
    exact ⟨y,r,n,fun e => excludes x p (e.symm ▸ n)⟩

/-- §§134–136, GW 20, 159–161. The premise takes the plurality of distinct parts in §135
seriously. The conclusion concerns something as a part, leaving open its subsistence when
considered separately as a whole. -/
theorem thePartsInTheirRelationToOneAnother :
    ∀ (X : Type) (whole : X → Prop) (partOf joins : X → X → Prop), (∀ (p w : X), (partOf p w) →
      (whole w)) → (∀ (p w : X), (partOf p w) → (∃ (q : X), (partOf q w) ∧ p ≠ q ∧ (joins p q))) →
      (∀ (p : X), (∃ (w : X), (partOf p w)) → (∃ (q w : X), (whole w) ∧ (partOf p w) ∧ (partOf q
      w) ∧ p ≠ q ∧ (joins p q))) ∧ (∀ (p : X), (∀ (q : X), ¬joins p q) → ¬(∃ (w : X), (partOf p
      w))) := by
  intro X whole partOf joins total related
  constructor
  · rintro p ⟨w,h⟩
    obtain ⟨q,k,d,j⟩ := related p w h
    exact ⟨q,w,total p w h,h,k,d,j⟩
  · rintro p alone ⟨w,h⟩
    obtain ⟨q,_,_,j⟩ := related p w h
    exact alone q j

/-- §§136–142, GW 20, 160–164. The equality of content is the step from §§137–138 to §139.
Manifestation concerns the developed relation. In §140 the corresponding outward existence in
the human example is action. -/
theorem theManifestationOfForce :
    ∀ (F E C : Type) (actualForce returns : F → Prop) (manifestation : E → F → Prop) (inner : F →
      C → Prop) (outer : E → C → Prop), (∀ (f : F), (actualForce f) → (∃ (e : E), (manifestation e
      f))) → (∀ (f : F) (e : E), (manifestation e f) → (returns f)) → (∀ (f : F) (e : E),
      (manifestation e f) → (∀ (c : C), (inner f c) ↔ (outer e c))) → (∀ (f : F), (actualForce f)
      → (returns f) ∧ (∃ (e : E), (manifestation e f) ∧ (∀ (c : C), (inner f c) ↔ (outer e c)))) ∧
      (∀ (f : F) (c : C), (actualForce f) → (inner f c) → (∃ (e : E), (manifestation e f) ∧ (outer
      e c))) := by
  intro F E C actualForce returns manifestation inner outer expressed mediation content
  constructor
  · intro f a
    obtain ⟨e,m⟩ := expressed f a
    exact ⟨mediation f e m,e,m,content f e m⟩
  · intro f c a h
    obtain ⟨e,m⟩ := expressed f a
    exact ⟨e,m,(content f e m c).mp h⟩

/-- §§146–149, GW 20, 166–169. The first premise takes activity to be actual given the complete
conditions in the necessity described in §§147–148. This is stronger than the availability of
isolated materials. The thing as initially internal is itself presupposed. -/
theorem theUseOfTheConditionsGivesTheThingExistence :
    ∀ (X C A : Type) (condition : C → X → Prop) (available : C → Prop) (atWork : A → X → Prop)
      (usesUp : A → C → Prop) (realized : X → Prop), (∀ (x : X), (∀ (c : C), (condition c x) →
      (available c)) → (∃ (a : A), (atWork a x))) → (∀ (x : X) (a : A), (atWork a x) → (∀ (c : C),
      (condition c x) → (usesUp a c))) → (∀ (x : X) (a : A), (atWork a x) → (∀ (c : C), (condition
      c x) → (usesUp a c)) → (realized x)) → (∀ (x : X), (∀ (c : C), (condition c x) → (available
      c)) → (∃ (a : A), (atWork a x) ∧ (∀ (c : C), (condition c x) → (usesUp a c))) ∧ (realized
      x)) := by
  intro X C A condition available atWork usesUp realized activity use external x all
  obtain ⟨a,h⟩ := activity x all
  have material := use x a h
  exact ⟨⟨a,h,material⟩,external x a h material⟩

/-- §§153–156, GW 20, 170–174. The premise connecting activity to reaction concerns the specific
account in §154. Both determinations apply in different respects in this interaction. -/
theorem reactingAsSubstance :
    ∀ (S : Type) (substance active passive : S → Prop) (actsOn reactsTo : S → S → Prop), (∀ (a b :
      S), (actsOn a b) → (passive b)) → (∀ (b : S), (substance b) → (active b)) → (∀ (a b : S),
      (actsOn a b) → (active b) → (reactsTo b a)) → (∀ (a b : S), (reactsTo b a) → (actsOn b a)) →
      (∀ (a b : S), (substance a) → (substance b) → (actsOn a b) → (passive b) ∧ (active b) ∧
      (reactsTo b a) ∧ (passive a) ∧ (active a)) := by
  intro S substance active passive actsOn reactsTo suffers acts reaction responds a b sa sb h
  have ab := acts b sb
  have back := reaction a b h ab
  exact ⟨suffers a b h,ab,back,suffers b a (responds a b back),acts a sa⟩

-- §§177、191. 属的诸种穷尽时，逐一排除其他各项可以定出所余的一种。
theorem judgmentByKind {g : X → Prop} {k : S → X → Prop} (d : Division g k)
    {s : S} {x : X} (gx : g x) (other : ∀ t, t ≠ s → ¬ k t x)
    [DecidableEq S] : k s x := by
  exact (disjunctive d gx other (d.within s)).1

namespace ThroughTheSystem

/-- §189. Each link is named for the pair of determinations it connects.
The orientation of a sentence is not recorded in the name of a link. -/
inductive ConceptLink where
  | EB
  | BA
  | EA

/-- The three forms in §§183, 186 and 187. -/
inductive MediatingFigure where
  | EBA
  | AEB
  | BAE

def firstPremise : MediatingFigure → ConceptLink
  | .EBA => .EB
  | .AEB => .EA
  | .BAE => .BA

def secondPremise : MediatingFigure → ConceptLink
  | .EBA => .BA
  | .AEB => .EB
  | .BAE => .EA

def mediatedLink : MediatingFigure → ConceptLink
  | .EBA => .EA
  | .AEB => .BA
  | .BAE => .EB

end ThroughTheSystem

open ThroughTheSystem

/-- §§183, 185–189, GW 20, 193–198. In E–B–A the link E–B is mediated in the third figure and
B–A in the second. The connection between two determinations is recorded without the order of
predication. The other figures have the corresponding dependencies. -/
theorem premiseMediationByAnotherFigure :
    ∀ (f g : MediatingFigure), ((mediatedLink g) = (firstPremise f) ∨ (mediatedLink g) =
      (secondPremise f)) ↔ g ≠ f := by
  intro f g
  cases f <;> cases g <;> simp [mediatedLink,firstPremise,secondPremise]

/-- §§183, 186–189, GW 20, 193, 195–198. E–B–A connects E with A, A–E–B connects A with B and
B–A–E connects B with E. Each of the three pairs occurs as the mediated link of just one
figure in this enumeration. -/
theorem identifyingTheMediatingFigure :
    ∀ (f g : MediatingFigure), (mediatedLink f) = (mediatedLink g) → f = g := by
  intro f g
  cases f <;> cases g <;> simp [mediatedLink]

/-- §§189–190, GW 20, 197–199. The premise concerns allness as described in §190. An empirical
warrant is supposed to rest on individual findings. The instances Hegel singles out are the
mortality of Gaius and the conductivity of copper. -/
theorem whatAnEmpiricalMajorPremisePresupposes :
    ∀ (X : Type) (kind ascertained : X → Prop) (warrantedMajor : Prop), (warrantedMajor → (∀ (a :
      X), (kind a) → (ascertained a))) → (∀ (x : X), (kind x) → (warrantedMajor → (ascertained x))
      ∧ (¬ascertained x → ¬warrantedMajor)) := by
  intro X kind ascertained warrantedMajor every x instanceOfKind
  have already := fun h => every h x instanceOfKind
  exact ⟨already,fun unknown h => unknown (already h)⟩

/-- §§197–198, GW 20, 206–207. The first mediation is stated in §197. In §198 Hegel gives both
the separating and the unifying aspect of the other two. The variables range over the three
determinations in absolute mechanism. The first argument is the middle. -/
theorem theThreeMiddlesOfAbsoluteMechanism :
    ∀ (O : Type) (central dependent universalGravity : O → Prop) (divides relates mediates : O → O
      → O → Prop) (absolute relative objects : O), (central absolute) → (universalGravity
      absolute) → (central relative) → (dependent relative) → (dependent objects) → (∀ (a r o :
      O), (central a) → (central r) → (dependent r) → (dependent o) → (mediates r a o)) → (∀ (a r
      o : O), (central a) → (central r) → (dependent o) → (divides o a r) ∧ (relates o a r)) → (∀
      (a r o : O), (universalGravity a) → (central r) → (dependent o) → (divides a r o) ∧ (relates
      a r o)) → (∀ (m x y : O), (divides m x y) → (relates m x y) → (mediates m x y)) → (mediates
      relative absolute objects) ∧ (mediates objects absolute relative) ∧ (mediates absolute
      relative objects) := by
  intro O central dependent universalGravity divides relates mediates absolute relative objects center gravity rel depRel depObj first second third middle
  obtain ⟨d₁,r₁⟩ := second absolute relative objects center rel depObj
  obtain ⟨d₂,r₂⟩ := third absolute relative objects gravity rel depObj
  exact ⟨first absolute relative objects center rel depRel depObj,middle objects absolute relative d₁ r₁,middle absolute relative objects d₂ r₂⟩

/-- §§200–203, GW 20, 207–208. The second premise expresses what it takes for a process to
separate the neutral product. Hegel stresses the externality of the two processes to each other
in §§202–203. -/
theorem separationIsExternalToNeutralization :
    ∀ (P O : Type) (neutralizes separates containsPrincipleOfSeparation : P → O → Prop) (neutral :
      O → Prop), (∀ (p : P) (x : O), (neutralizes p x) → (neutral x) ∧
      ¬containsPrincipleOfSeparation p x) → (∀ (q : P) (x : O), (separates q x) →
      (containsPrincipleOfSeparation q x)) → (∀ (p q : P) (x : O), (neutralizes p x) → (separates
      q x) → (neutral x) ∧ p ≠ q) := by
  intro P O neutralizes separates containsPrincipleOfSeparation neutral product division p q x h k
  obtain ⟨n,absent⟩ := product p x h
  have present := division q x k
  exact ⟨n,fun e => absent (e.symm ▸ present)⟩

/-- §§209–212, GW 20, 213–214. In §211 Hegel traces the continuing series of ends. The last
premise introduces his reading of it in §212. The object counts as merely ideal insofar as it
figures only as means or material. -/
theorem aRealizedFiniteEndIsAvailableForOtherEnds :
    ∀ (P O : Type) (finite : P → Prop) (realizedIn externallyFormed : P → O → Prop) (meansFor
      materialFor : O → P → Prop) (merelyIdeal : O → Prop), (∀ (p : P) (x : O), (finite p) →
      (realizedIn p x) → (externallyFormed p x)) → (∀ (p : P) (x : O), (externallyFormed p x) → (∃
      (q : P), p ≠ q ∧ ((meansFor x q) ∨ (materialFor x q)))) → (∀ (x : O) (q : P), ((meansFor x
      q) ∨ (materialFor x q)) → (merelyIdeal x)) → (∀ (p : P) (x : O), (finite p) → (realizedIn p
      x) → (∃ (q : P), p ≠ q ∧ ((meansFor x q) ∨ (materialFor x q)) ∧ (merelyIdeal x))) := by
  intro P O finite realizedIn externallyFormed meansFor materialFor merelyIdeal external available ideal p x f h
  obtain ⟨q,distinct,roles⟩ := available p x (external p x f h)
  exact ⟨q,distinct,roles,ideal x q roles⟩

/-- §§216–222, GW 20, 219–221. The last premise follows §218 on the unity of the members'
activities. Reproduction here means self-maintenance in the first process. The generation of a
living individual belongs to the process of the genus in §221. -/
theorem theLivingSubjectReproducesItself :
    ∀ (L M A : Type) (living : L → Prop) (memberOf : M → L → Prop) (performs : M → A → Prop)
      (belongsTo : A → L → Prop) (reproduces : L → L → Prop), (∀ (s : L), (living s) → (∃ (m : M)
      (a : A), (memberOf m s) ∧ (performs m a))) → (∀ (m : M) (a : A) (s : L), (memberOf m s) →
      (performs m a) → (belongsTo a s)) → (∀ (s : L), (living s) → (∀ (m : M) (a : A), (memberOf m
      s) → (performs m a) → (belongsTo a s)) → (reproduces s s)) → (∀ (s : L), (living s) → (∃ (m
      : M) (a : A), (memberOf m s) ∧ (performs m a) ∧ (belongsTo a s)) ∧ (reproduces s s)) := by
  intro L M A living memberOf performs belongsTo reproduces activity belongs unity s h
  obtain ⟨m,a,part,does⟩ := activity s h
  exact ⟨⟨m,a,part,does,belongs m a s part does⟩,unity s h (fun u v hu hv => belongs u v s hu hv)⟩

/-- §§223–225, 233–235, GW 20, 221–223, 227–228. The transition in §234 concerns the activity
through which the opposition itself falls away. The endlessly renewed ought describes the finite
stance from which this account departs. -/
theorem theGoodAndThePresuppositionOfKnowing :
    ∀ (A : Type) (realizesGood overcomesSubjectivity recallsObjectiveTruth practical
      theoreticalMoment unity : A → Prop), (∀ (a : A), (realizesGood a) → (practical a) ∧
      (overcomesSubjectivity a)) → (∀ (a : A), (overcomesSubjectivity a) → (recallsObjectiveTruth
      a)) → (∀ (a : A), (recallsObjectiveTruth a) → (theoreticalMoment a)) → (∀ (a : A),
      (practical a) → (theoreticalMoment a) → (unity a)) → (∀ (a : A), (realizesGood a) →
      (practical a) ∧ (theoreticalMoment a) ∧ (unity a)) := by
  intro A realizesGood overcomesSubjectivity recallsObjectiveTruth practical theoreticalMoment unity act returnTo know together a h
  obtain ⟨p,o⟩ := act a h
  have t := know a (returnTo a o)
  exact ⟨p,t,together a p t⟩

/-- §§247–249, GW 20, 237–239. The domain is the bearer of development in nature. The third
premise spells out the force of merely inward. Section 249 places the necessary sequence of the
stages in the idea, then limits the scope of existing metamorphosis. -/
theorem developmentAndExistingMetamorphosis :
    ∀ (X : Type) (metamorphosis developmentOfConcept merelyInward existingAsSuch livingIndividual
      : X → Prop), (∀ (x : X), (metamorphosis x) → (developmentOfConcept x)) → (∀ (x : X),
      (developmentOfConcept x) → (merelyInward x) ∨ (livingIndividual x)) → (∀ (x : X),
      (merelyInward x) → ¬existingAsSuch x) → (∀ (x : X), (metamorphosis x) → (existingAsSuch x) →
      (livingIndividual x)) := by
  intro X metamorphosis developmentOfConcept merelyInward existingAsSuch livingIndividual development forms inward x change existsAsSuch
  rcases forms x (development x change) with hidden | alive
  · exact False.elim (inward x hidden existsAsSuch)
  · exact alive

/-- §§258–261, GW 20, 247, 249, 251–252. The second premise is the passage from one place to
another in §261. The formula concerns place within Hegel's conceptual development and supplies
no kinematical law of a moving body. -/
theorem thePlaceAsASpatialNow :
    ∀ (P : Type) (place spatialNow vanishes : P → Prop) (renewedAt motion : P → P → Prop), (∀ (p :
      P), (place p) → (spatialNow p)) → (∀ (p : P), (spatialNow p) → (vanishes p) ∧ (∃ (q : P),
      (place q) ∧ p ≠ q ∧ (renewedAt p q))) → (∀ (p q : P), (vanishes p) → (renewedAt p q) →
      (motion p q)) → (∀ (p : P), (place p) → (∃ (q : P), p ≠ q ∧ (spatialNow q) ∧ (motion p q))) := by
  intro P place spatialNow vanishes renewedAt motion temporal passes movement p h
  obtain ⟨gone,q,there,diff,new⟩ := passes p (temporal p h)
  exact ⟨q,diff,temporal q there,movement p q gone new⟩

/-- §§263–265, GW 20, 256–258. The two grounds concern mass and bodily individuality
respectively. The common motion here is the moment of communication of motion, with no
assumption about velocities after impact. -/
theorem communicationOfMotionAndResistance :
    ∀ (B : Type) (individualBody : B → Prop) (inMovingContact onlyMassDifference momentaryWhole
      commonMotion resists : B → B → Prop), (∀ (a b : B), (inMovingContact a b) →
      (onlyMassDifference a b) ∧ (individualBody a) ∧ (individualBody b)) → (∀ (a b : B),
      (inMovingContact a b) → (onlyMassDifference a b) → (momentaryWhole a b)) → (∀ (a b : B),
      (momentaryWhole a b) → (commonMotion a b)) → (∀ (a b : B), (inMovingContact a b) →
      (individualBody a) → (individualBody b) → (resists a b) ∧ (resists b a)) → (∀ (a b : B),
      (inMovingContact a b) → (momentaryWhole a b) ∧ (commonMotion a b) ∧ (resists a b) ∧ (resists
      b a)) := by
  intro B individualBody inMovingContact onlyMassDifference momentaryWhole commonMotion resists bodies join share oppose a b h
  obtain ⟨quantity,one,other⟩ := bodies a b h
  have whole := join a b h quantity
  exact ⟨whole,share a b whole,oppose a b h one other⟩

def FallLaw (distance : Nat → Nat) (c : Nat) := ∀ t, distance t = c * (t*t)

-- §§267–268　落体｜从路程与时间平方成比例，推出时间扩大 k 倍时路程扩大 k² 倍。
theorem fallScaling {d : Nat → Nat} {c : Nat} (law : FallLaw d c) (t k : Nat) :
    d (t*k) = d t * (k*k) := by
  rw [law, law]
  have square : t*k*(t*k) = t*t*(k*k) := (ratios t 0 k).2
  rw [square, Nat.mul_assoc c (t*t) (k*k)]

-- §270. 距离与周期分别乘 k² 和 k³ 时，两边同乘 k⁶。
theorem orbitScaling (d t c k : Nat) (law : d*d*d = c*(t*t)) :
    (d*(k*k))*(d*(k*k))*(d*(k*k)) = c*((t*(k*k*k))*(t*(k*k*k))) := by
  calc
    _ = (d*d*d)*((k*k*k)*(k*k*k)) := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ = _ := by
      rw [law]
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- §293 的重量与体积比。用交叉乘积比较两个正体积的样本。 -/
def EqualDensity (w v u z : Nat) := 0 < v ∧ 0 < z ∧ w*z = u*v

-- §§290–294　比重｜重量与体积按同一正数放大，两个样本保持相等的比重。
theorem densityScaling (w : Nat) {v k : Nat} (hv : 0 < v) (hk : 0 < k) :
    EqualDensity w v (w*k) (v*k) := by
  refine ⟨hv, Nat.mul_pos hv hk, ?_⟩
  simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

-- §§293、303. 正重量保持不变而体积增加时，前后的比重不能相等。
theorem expansionAltersDensity {w v z : Nat} (hw : 0 < w) (expand : v < z) :
    ¬ EqualDensity w v w z :=
  fun same => (Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left expand hw)) same.2.2.symm

/-- §§202–203, 329, 335–337, GW 20, 208, 329–330, 342–345. The second premise specializes the
account of self-renewal to the proposed endpoint. It addresses the finite particular process as
such. Section 336 then reconsiders the whole process in which the presupposed conditions
themselves become products. -/
theorem theChemicalProcessAndSelfRenewal :
    ∀ (P B : Type) (finiteChemical organic : P → Prop) (neutralProduct resumesIn : P → B → Prop),
      (∀ (p : P), (finiteChemical p) → (∃ (b : B), (neutralProduct p b) ∧ ¬resumesIn p b)) → (∀ (p
      : P), (organic p) → (∀ (b : B), (neutralProduct p b) → (resumesIn p b))) → (∀ (p : P),
      (finiteChemical p) → ¬organic p) := by
  intro P B finiteChemical organic neutralProduct resumesIn extinguished restores p h living
  obtain ⟨b,n,cold⟩ := extinguished p h
  exact cold (restores p living b n)

/-- §§337–342, GW 20, 344–347. Immediate shape refers to the geological organism in §338.
Section 342 describes the powers of this nature as condition, stimulus and material of the
living organism's process. -/
theorem theEarthAsPresuppositionOfLivingActivity :
    ∀ (X : Type) (living selfMediating immediateShape : X → Prop) (presupposes drawsMaterialFrom :
      X → X → Prop) (earth subject : X), (immediateShape earth) → (living subject) → (∀ (x : X),
      (living x) → (selfMediating x)) → (∀ (x : X), (immediateShape x) → ¬selfMediating x) → (∀ (s
      : X), (living s) → (presupposes s earth) ∧ (drawsMaterialFrom s earth)) → (presupposes
      subject earth) ∧ (drawsMaterialFrom subject earth) ∧ ¬living earth ∧ subject ≠ earth := by
  intro X living selfMediating immediateShape presupposes drawsMaterialFrom earth subject ground alive process direct needs
  obtain ⟨p,m⟩ := needs subject alive
  have absent : ¬living earth := fun h => direct earth ground (process earth h)
  exact ⟨p,m,absent,fun e => absent (e ▸ alive)⟩

/-- §§343–344, GW 20, 348–349. The double status of the bud comes from §343. Section 344
connects the formation of the individual with the process of its genus. Survival after physical
detachment is not a premise. -/
theorem theBudIsAlsoAWholePlant :
    ∀ (P : Type) (plant developingBud : P → Prop) (partOf producedByGrowthOf : P → P → Prop)
      (producesIndividuals : P → Prop), (∀ (b p : P), (developingBud b) → (partOf b p) → (plant p)
      → (plant b) ∧ (producedByGrowthOf b p)) → (∀ (b p : P), (plant b) → (producedByGrowthOf b p)
      → (producesIndividuals p)) → (∀ (p : P), (plant p) → (∃ (b : P), (developingBud b) ∧ (partOf
      b p)) → (∃ (b : P), (partOf b p) ∧ (plant b) ∧ (producedByGrowthOf b p)) ∧
      (producesIndividuals p)) := by
  intro P plant developingBud partOf producedByGrowthOf producesIndividuals bud reproduction p h hasBud
  obtain ⟨b,g,k⟩ := hasBud
  obtain ⟨whole,grown⟩ := bud b p g k h
  exact ⟨⟨b,k,whole,grown⟩,reproduction b p whole grown⟩

/-- §§359–362, 366, GW 20, 358–362, 365–366. The inadequacy concerns the scope of this
particular realization. The link from that inadequacy to recurrent need is taken from §362.
Section 366 describes the animal's production of itself in this process as self-maintenance. -/
theorem needReturnsAfterParticularSatisfaction :
    ∀ (A S : Type) (satisfaction hereAndNow fallsShort : A → S → Prop) (need : A → S → Prop)
      (after : S → S → Prop), (∀ (a : A) (s : S), (satisfaction a s) → (hereAndNow a s)) → (∀ (a :
      A) (s : S), (hereAndNow a s) → (fallsShort a s)) → (∀ (a : A) (s : S), (satisfaction a s) →
      (fallsShort a s) → (∃ (t : S), (after t s) ∧ (need a t))) → (∀ (a : A) (s : S),
      (satisfaction a s) → (fallsShort a s) ∧ (∃ (t : S), (after t s) ∧ (need a t))) := by
  intro A S satisfaction hereAndNow fallsShort need after particular limited recurrent a s h
  have partialFit := limited a s (particular a s h)
  exact ⟨partialFit,recurrent a s h partialFit⟩

/-- §§367, 369–370, GW 20, 366, 369–370. The proof tracks one relation of offspring to parent.
Hegel calls the recurrence of immediate individuality in reproduction a bad infinity and adds
the qualification concerning individuals with no higher determination. -/
theorem theGenusInTheOffspring :
    ∀ (I G : Type) (offspringOf : I → I → Prop) (belongsTo : I → G → Prop) (immediateIndividual
      perishable : I → Prop), (∀ (p c : I) (g : G), (offspringOf c p) → (belongsTo p g) →
      (belongsTo c g) ∧ c ≠ p ∧ (immediateIndividual c)) → (∀ (c : I), (immediateIndividual c) →
      (perishable c)) → (∀ (p c : I) (g : G), (belongsTo p g) → (offspringOf c p) → (∃ (i : I), i
      ≠ p ∧ (belongsTo i g) ∧ (perishable i))) ∧ (∀ (p c : I) (g : G), (belongsTo p g) →
      (offspringOf c p) → (belongsTo c g) ∧ (perishable c)) := by
  intro I G offspringOf belongsTo immediateIndividual perishable generation finite
  constructor
  · intro p c g h born
    obtain ⟨same,diff,one⟩ := generation p c g born h
    exact ⟨c,diff,same,finite c one⟩
  · intro p c g h born
    obtain ⟨same,_,one⟩ := generation p c g born h
    exact ⟨same,finite c one⟩

/-- §§409–410, GW 20, 414–417. Not being absorbed is compatible with still feeling an affection,
as the example of cold makes clear. Openness is the freedom gained in relation to this
determination in §410. -/
theorem habitLeavesRoomForFurtherActivity :
    ∀ (S D : Type) (habitual possessed absorbs openToFurtherActivity : S → D → Prop), (∀ (s : S)
      (d : D), (habitual s d) → (possessed s d) ∧ ¬absorbs s d) → (∀ (s : S) (d : D), (possessed s
      d) → ¬absorbs s d → (openToFurtherActivity s d)) → (∀ (s : S) (d : D), (habitual s d) →
      (possessed s d) ∧ (openToFurtherActivity s d)) := by
  intro S D habitual possessed absorbs openToFurtherActivity secondNature available s d h
  obtain ⟨owns,free⟩ := secondNature s d h
  exact ⟨owns,available s d owns free⟩

/-- §§410–412, GW 20, 418–421. The two clauses follow the main text and the qualification in the
remark. Hegel calls language a more adequate expression of spirit after describing bodily
expression as its first appearance. -/
theorem theBodyAsTheSoulsFirstSign :
    ∀ (B : Type) (appropriatedBody naturalShape signOfSoul indefiniteSign
      expressesSpiritAsUniversal : B → Prop), (∀ (b : B), (appropriatedBody b) → (signOfSoul b) ∧
      (naturalShape b)) → (∀ (b : B), (signOfSoul b) → (naturalShape b) → (indefiniteSign b)) → (∀
      (b : B), (indefiniteSign b) → ¬expressesSpiritAsUniversal b) → (∀ (b : B), (appropriatedBody
      b) → (signOfSoul b) ∧ ¬expressesSpiritAsUniversal b) := by
  intro B appropriatedBody naturalShape signOfSoul indefiniteSign expressesSpiritAsUniversal body immediate limited b h
  obtain ⟨sign,nature⟩ := body b h
  exact ⟨sign,limited b (immediate b sign nature)⟩

/-- §§420–423, GW 20, 425–427. The domain is the appearance grasped by understanding in §422.
The content retained is its internal difference. Section 423 finds the necessity of the law in
the presence of one determination within the other. -/
theorem theInnerDifferenceOfTheLaw :
    ∀ (A D : Type) (variesInto : A → A → Prop) (contains innerDifference belongsToLaw : A → D →
      Prop), (∀ (a : A), (∃ (d : D), (innerDifference a d))) → (∀ (a : A) (d : D),
      (innerDifference a d) → (contains a d) ∧ (belongsToLaw a d)) → (∀ (a b : A) (d : D),
      (variesInto a b) → (innerDifference a d) → (innerDifference b d)) → (∀ (a b : A),
      (variesInto a b) → (∃ (d : D), (contains a d) ∧ (contains b d) ∧ (belongsToLaw a d) ∧
      (belongsToLaw b d))) := by
  intro A D variesInto contains innerDifference belongsToLaw has law constant a b h
  obtain ⟨d,i⟩ := has a
  obtain ⟨x,u⟩ := law a d i
  obtain ⟨y,v⟩ := law b d (constant a b d h i)
  exact ⟨d,x,y,u,v⟩

/-- 承认者的活动须以其有生命为条件。把双方各自承认对方记为互认。
§436 的「知道自己被承认」还需要自知层次，以下不把事实与自知等同。 -/
def Mutual (recognizes : X → X → Prop) (x y : X) :=
  recognizes x y ∧ recognizes y x

-- §432. 一方死亡使相互承认失去必要条件。
theorem deathBlocksRecognition {alive : X → Prop} {r : X → X → Prop}
    (livingSubject : ∀ a b, r a b → alive a) {x y : X} (lost : ¬ alive y) :
    ¬ Mutual r x y := fun h => lost (livingSubject y x h.2)

/-- §§432–434, GW 20, 431–432. One-sided recognition belongs to the account of submission in
§433. The last two premises follow §434, where preservation of the servant's life bears on
provision for needs. -/
theorem theOneSidedOutcomeOfTheStruggle :
    ∀ (S : Type) (yieldsTo recognizes serves mustPreserve commonCare : S → S → Prop) (remainsAlive
      : S → Prop), (∀ (a b : S), (yieldsTo a b) → (remainsAlive a) ∧ (recognizes a b) ∧
      ¬recognizes b a ∧ (serves a b)) → (∀ (a b : S), (serves a b) → (mustPreserve b a)) → (∀ (a b
      : S), (serves a b) → (mustPreserve b a) → (commonCare a b)) → (∀ (a b : S), (yieldsTo a b) →
      (remainsAlive a) ∧ (recognizes a b) ∧ ¬recognizes b a ∧ (mustPreserve b a) ∧ (commonCare a
      b)) := by
  intro S yieldsTo recognizes serves mustPreserve commonCare remainsAlive submit preserve care a b h
  obtain ⟨alive,one,unequal,service⟩ := submit a b h
  have needed := preserve a b service
  exact ⟨alive,one,unequal,needed,care a b service needed⟩

/-- §§451–455, GW 20, 445–449. The premises follow the distinction between Eigentum and Besitz
in §454. Subsumption is a separate premise. The last step anticipates the activity of
reproductive imagination in §455. -/
theorem theImageAndTheReturnedIntuition :
    ∀ (I V C : Type) (image : I → C → Prop) (intuits : V → C → Prop) (retained atDisposal
      reproducible : I → Prop) (subsumed recognizes confirms : V → I → Prop), (∀ (i : I) (v : V)
      (c : C), (retained i) → (image i c) → (intuits v c) → (subsumed v i) → (recognizes v i) ∧
      (confirms v i)) → (∀ (i : I) (v : V), (retained i) → (confirms v i) → (atDisposal i)) → (∀
      (i : I), (atDisposal i) → (reproducible i)) → (∀ (i : I), (retained i) → (∃ (c : C) (v : V),
      (image i c) ∧ (intuits v c) ∧ (subsumed v i)) → (∃ (v : V) (c : C), (recognizes v i) ∧
      (confirms v i) ∧ (image i c) ∧ (intuits v c)) ∧ (atDisposal i) ∧ (reproducible i)) := by
  intro I V C image intuits retained atDisposal reproducible subsumed recognizes confirms recollect possession reproduce i kept present
  obtain ⟨c,v,stored,seen,taken⟩ := present
  obtain ⟨known,verified⟩ := recollect i v c kept stored seen taken
  have ready := possession i v kept verified
  exact ⟨⟨v,c,known,verified,stored,seen⟩,ready,reproduce i ready⟩

/-- §§460–464, GW 20, 459–463. The name is taken as understood, as in Hegel's example of the
lion. The relation refers to a given learned connection and places no uniqueness condition on
the names in a language. -/
theorem theNameAsAnImagelessRepresentation :
    ∀ (N C : Type) (retains lastingConnection knowsContentByName : N → C → Prop) (recallsName : C
      → N → Prop) (requiresImage : N → C → Prop), (∀ (n : N) (c : C), (retains n c) →
      (lastingConnection n c)) → (∀ (n : N) (c : C), (lastingConnection n c) → (knowsContentByName
      n c) ∧ (recallsName c n)) → (∀ (n : N) (c : C), (knowsContentByName n c) → ¬requiresImage n
      c) → (∀ (n : N) (c : C), (retains n c) → (knowsContentByName n c) ∧ (recallsName c n) ∧
      ¬requiresImage n c) := by
  intro N C retains lastingConnection knowsContentByName recallsName requiresImage memory reproduce withoutImage n c h
  obtain ⟨knows,recalls⟩ := reproduce n c (memory n c h)
  exact ⟨knows,recalls,withoutImage n c knows⟩

/-- §§472–473, 475, GW 20, 469–470, 472–473. What is merely found may meet a need. The
restrictive condition concerns satisfaction of the will as self-determination, the point of
§473. -/
theorem willingTheAgreementOfPurposeAndExistence :
    ∀ (W E : Type) (satisfiedAsWill merelyFound broughtAbout inAgreement : W → E → Prop), (∀ (w :
      W) (e : E), (satisfiedAsWill w e) → (broughtAbout w e)) → (∀ (w : W) (e : E), (broughtAbout
      w e) → (inAgreement w e)) → (∀ (w : W) (e : E), (merelyFound w e) → ¬broughtAbout w e) → (∀
      (w : W) (e : E), (satisfiedAsWill w e) → (inAgreement w e) ∧ ¬merelyFound w e) ∧ (∀ (w : W)
      (e : E), (merelyFound w e) → ¬satisfiedAsWill w e) := by
  intro W E satisfiedAsWill merelyFound broughtAbout inAgreement selfDetermined achieves found
  constructor
  · intro w e h
    have act := selfDetermined w e h
    exact ⟨achieves w e act,fun f => found w e f act⟩
  · exact fun w e f h => found w e f (selfDetermined w e h)

/-- §§468, 480–484, GW 20, 465, 475–476, 478–479. The final premise concerns the purpose of the
will in §§483–484. The conclusion concerns its aim. The actual world of freedom requires the
determinations of objective spirit. -/
theorem freedomAsTheWillsOwnKnownEnd :
    ∀ (W : Type) (freedomAsEnd knowsFreedom theoretical practical aimsAtObjectiveWorld : W →
      Prop), (∀ (w : W), (freedomAsEnd w) → (knowsFreedom w)) → (∀ (w : W), (knowsFreedom w) →
      (theoretical w)) → (∀ (w : W), (freedomAsEnd w) → (practical w)) → (∀ (w : W), (practical w)
      → (freedomAsEnd w) → (aimsAtObjectiveWorld w)) → (∀ (w : W), (freedomAsEnd w) → (theoretical
      w) ∧ (practical w) ∧ (aimsAtObjectiveWorld w)) := by
  intro W freedomAsEnd knowsFreedom theoretical practical aimsAtObjectiveWorld concept knows willing objectivity w h
  have p := willing w h
  exact ⟨knows w (concept w h),p,objectivity w p h⟩

/-- §486, GW 20, 479–481. The premises identify the substantive content under each description.
Hegel's examples indicate the mediation by which the exercise of rights returns to those who
have discharged their duties. -/
theorem oneContentAsRightAndDuty :
    ∀ (P C : Type) (right duty freedomIn : P → C → Prop), (∀ (p : P) (c : C), (right p c) ↔
      (freedomIn p c)) → (∀ (p : P) (c : C), (duty p c) ↔ (freedomIn p c)) → (∀ (p : P), (∀ (c :
      C), (right p c) ↔ (duty p c)) ∧ (¬(∃ (c : C), (right p c)) ↔ ¬(∃ (c : C), (duty p c)))) := by
  intro P C right duty freedomIn existsAs toBeRealized p
  have same (c : C) := (existsAs p c).trans (toBeRealized p c).symm
  refine ⟨same,?_,?_⟩
  · rintro none ⟨c,h⟩
    exact none ⟨c,(same c).mpr h⟩
  · rintro none ⟨c,h⟩
    exact none ⟨c,(same c).mp h⟩

/-- §§489–492, GW 20, 482–483. The subject is transfer by contract. The premises distinguish
relinquishing from acquiring, each related to the same object. -/
theorem twoWillsInTheTransferOfProperty :
    ∀ (P X : Type) (transfer : P → P → X → Prop) (withdraws takesIn willsRelease willsAcquisition
      : P → X → Prop), (∀ (p q : P) (x : X), (transfer p q x) → (withdraws p x) ∧ (takesIn q x)) →
      (∀ (p : P) (x : X), (withdraws p x) → (willsRelease p x)) → (∀ (q : P) (x : X), (takesIn q
      x) → (willsAcquisition q x)) → (∀ (p q : P) (x : X), (transfer p q x) → (willsRelease p x) ∧
      (willsAcquisition q x)) := by
  intro P X transfer withdraws takesIn willsRelease willsAcquisition change out into p q x t
  obtain ⟨a,b⟩ := change p q x t
  exact ⟨out p x a,into q x b⟩

/-- §493, GW 20, 483–484. Priority as a ground is taken to be transitive and irreflexive. The
final premise is the supposition Hegel rejects in §493. The text also mentions infinite division
of the thing, labour and time. -/
theorem theRegressOfPerformanceAsGround :
    ∀ (E : Type) (before : E → E → Prop) (valid performance : E → Prop), (∀ (a : E), ¬before a a)
      → (∀ (a b c : E), (before a b) → (before b c) → (before a c)) → (∀ (e : E), (performance e)
      → (∃ (v : E), (before v e) ∧ (valid v))) → (∀ (v : E), (valid v) → (∃ (e : E), (before e v)
      ∧ (performance e))) → (∀ (e : E), (performance e) → (∃ (x : E), (performance x) ∧ (before x
      e) ∧ x ≠ e)) ∧ ¬(∃ (e : E), (performance e) ∧ (∀ (x : E), (performance x) → ¬before x e)) := by
  intro E before valid performance strict trans performanceNeeds validityNeeds
  have step : ∀ e, performance e → ∃ x, performance x ∧ before x e ∧ x ≠ e := by
    intro e he
    obtain ⟨v,vEarlier,hv⟩ := performanceNeeds e he
    obtain ⟨x,xEarlier,hx⟩ := validityNeeds v hv
    have prior := trans x v e xEarlier vEarlier
    refine ⟨x,hx,prior,?_⟩
    intro eq
    subst x
    exact strict e prior
  refine ⟨step,?_⟩
  rintro ⟨e,he,first⟩
  obtain ⟨x,hx,prior,_⟩ := step e he
  exact first x hx prior

/-- §§497–499, GW 20, 485–486. Respecting the content means affirming right in itself, even
where its application is disputed. Crime is used here in the restricted sense of §499. -/
theorem appearanceAndContentInFraud :
    ∀ (A : Type) (willsSemblance acknowledgesForm respectsContent innocentWrong crime : A → Prop),
      (∀ (a : A), (willsSemblance a) → (acknowledgesForm a) ∧ ¬respectsContent a) → (∀ (a : A),
      (innocentWrong a) → (respectsContent a)) → (∀ (a : A), (crime a) → ¬acknowledgesForm a) → (∀
      (a : A), (willsSemblance a) → (acknowledgesForm a) ∧ ¬respectsContent a ∧ ¬innocentWrong a ∧
      ¬crime a) := by
  intro A willsSemblance acknowledgesForm respectsContent innocentWrong crime fraud unintentional violent a h
  obtain ⟨form,denial⟩ := fraud a h
  exact ⟨form,denial,fun i => denial (unintentional a i),fun c => violent a c form⟩

/-- §§503–505, GW 20, 488–491. These predicates concern the immediate purpose in §504. The
essential determination of the act as a whole comes under intention in §505. -/
theorem theDeedAndWhatTheAgentAcknowledges :
    ∀ (E : Type) (broughtAbout deed acknowledged known willed : E → Prop), (∀ (e : E),
      (broughtAbout e) → (deed e)) → (∀ (e : E), (acknowledged e) → (known e) ∧ (willed e)) → (∀
      (e : E), (broughtAbout e) → (¬known e ∨ ¬willed e) → (deed e) ∧ ¬acknowledged e) := by
  intro E broughtAbout deed acknowledged known willed effects own e caused lacks
  refine ⟨effects e caused, fun h => ?_⟩
  obtain ⟨k,w⟩ := own e h
  exact lacks.elim (fun no => no k) (fun no => no w)

/-- §508, GW 20, 492. The quantifiers over resolutions concern the collision in §508. The
premise about absolute validity explicates what the exclusion undoes at this stage of morality. -/
theorem dutyExcludedInAResolution :
    ∀ (D A : Type) (duty : D → Prop) (resolution : A → Prop) (takesUp : A → D → Prop) (absolute :
      D → Prop), (∀ (d : D) (a : A), (absolute d) → (resolution a) → (takesUp a d)) → (∀ (a : A),
      (resolution a) → (∃ (d : D), (duty d) ∧ ¬takesUp a d)) → (∀ (a : A), (resolution a) → (∃ (d
      : D), (duty d) ∧ ¬takesUp a d ∧ ¬absolute d)) := by
  intro D A duty resolution takesUp absolute must excludes a r
  obtain ⟨d,h,out⟩ := excludes a r
  exact ⟨d,h,out,fun v => out (must d a v r)⟩

/-- §§521–522, GW 20, 497–498. The premise concerns education that has reached its end. The last
predicate records a vocation in Hegel's account, not the eventual establishment of a household. -/
theorem educationAndLeavingTheFamily :
    ∀ (P F : Type) (raisedToIndependence leaves : P → F → Prop) (independent calledToFoundAFamily
      : P → Prop), (∀ (p : P) (f : F), (raisedToIndependence p f) → (independent p)) → (∀ (p : P)
      (f : F), (raisedToIndependence p f) → (independent p) → (leaves p f)) → (∀ (p : P) (f : F),
      (independent p) → (leaves p f) → (calledToFoundAFamily p)) → (∀ (p : P) (f : F),
      (raisedToIndependence p f) → (leaves p f) ∧ (calledToFoundAFamily p)) := by
  intro P F raisedToIndependence leaves independent calledToFoundAFamily birth exit vocation p f h
  have i := birth p f h
  have l := exit p f h i
  exact ⟨l,vocation p f i l⟩

/-- §§525–526, GW 20, 499. The last predicate concerns the possibility of replacing this labour.
All causal premises belong to Hegel's account of the historical forms of labour he discusses. -/
theorem theNarrowingOfSkillInDividedLabour :
    ∀ (A : Type) (abstractLabour uniform singleSkill higherOutput dependence mechanical
      replaceable : A → Prop), (∀ (a : A), (abstractLabour a) → (uniform a) ∧ (singleSkill a)) →
      (∀ (a : A), (uniform a) → (higherOutput a)) → (∀ (a : A), (singleSkill a) → (dependence a) ∧
      (mechanical a)) → (∀ (a : A), (mechanical a) → (replaceable a)) → (∀ (a : A),
      (abstractLabour a) → (higherOutput a) ∧ (dependence a) ∧ (replaceable a)) := by
  intro A abstractLabour uniform singleSkill higherOutput dependence mechanical replaceable division ease limit machine a h
  obtain ⟨u,s⟩ := division a h
  obtain ⟨d,m⟩ := limit a s
  exact ⟨ease a u,d,machine a m⟩

/-- §§530–531, GW 20, 503–505. The divergence is conditional. It is limited to the evidence
available in the proceeding. Section 531 speaks of a possible difference between right in itself
and provable right. -/
theorem rightInItselfAndThePossibilityOfProof :
    ∀ (C E : Type) (rightInItself establishedInCourt : C → Prop) (available proves : E → C →
      Prop), (∀ (c : C), (establishedInCourt c) → (∃ (e : E), (available e c) ∧ (proves e c))) →
      (∀ (c : C), (rightInItself c) → (∀ (e : E), (available e c) → ¬proves e c) → (rightInItself
      c) ∧ ¬establishedInCourt c) := by
  intro C E rightInItself establishedInCourt available proves proof c valid none
  refine ⟨valid,fun h => ?_⟩
  obtain ⟨e,a,p⟩ := proof c h
  exact none e a p

/-- §§532–534, GW 20, 505–507. Hegel calls the purpose relatively universal. The premises
describe the corporation in this function and refer to the specific branch of activity in which
its members are engaged. -/
theorem securityThroughTheCorporation :
    ∀ (P B E : Type) (member securedBy : P → B → Prop) (commonAim : B → E → Prop) (actsFor : P → E
      → Prop) (beyondPrivate : P → Prop), (∀ (p : P) (b : B), (member p b) → (securedBy p b) ∧ (∃
      (e : E), (commonAim b e) ∧ (actsFor p e))) → (∀ (p : P) (b : B) (e : E), (member p b) →
      (commonAim b e) → (actsFor p e) → (beyondPrivate p)) → (∀ (p : P) (b : B), (member p b) →
      (securedBy p b) ∧ (beyondPrivate p) ∧ (∃ (e : E), (commonAim b e) ∧ (actsFor p e))) := by
  intro P B E member securedBy commonAim actsFor beyondPrivate role serves p b h
  obtain ⟨secured,e,goal,act⟩ := role p b h
  exact ⟨secured,serves p b e h goal act,e,goal,act⟩

/-- §§539–540, GW 20, 509, 513–514. The function gives each people its own principles taken
together. Consciousness is the definite self-consciousness of the spirit of a people in §540.
Both directions express presupposition. -/
theorem constitutionalLifeAndConsciousPrinciples :
    ∀ (P C R : Type) (constitutionOf : C → P → Prop) (principlesOf : P → R) (consciousOf : P → R →
      Prop) (embodiedIn : R → C → Prop), (∀ (p : P) (c : C), (constitutionOf c p) → (consciousOf p
      ((principlesOf p)))) → (∀ (p : P), (consciousOf p ((principlesOf p))) → (∃ (c : C),
      (constitutionOf c p) ∧ (embodiedIn ((principlesOf p)) c))) → (∀ (p : P), ((consciousOf p
      ((principlesOf p))) ↔ (∃ (c : C), (constitutionOf c p))) ∧ ((∃ (c : C), (constitutionOf c
      p)) → (∃ (c : C), (constitutionOf c p) ∧ (embodiedIn ((principlesOf p)) c)))) := by
  intro P C R constitutionOf principlesOf consciousOf embodiedIn requires actual p
  have spirit : (∃ c, constitutionOf c p) → consciousOf p (principlesOf p) := by
    rintro ⟨c,h⟩
    exact requires p c h
  refine ⟨⟨?_,spirit⟩,fun h => actual p (spirit h)⟩
  intro known
  obtain ⟨c,h,_⟩ := actual p known
  exact ⟨c,h⟩

/-- §§545–547, GW 20, 522–523. Both restrictions are Hegel's account of the effects of taking
the recognition of states as a principle. Possibility of peace is a constraint on conduct during
conflict. -/
theorem recognitionAndThePossibilityOfPeace :
    ∀ (A : Type) (withinLawOfNations presupposesRecognition leavesPeacePossible
      distinguishesPrivatePersons : A → Prop), (∀ (a : A), (withinLawOfNations a) →
      (presupposesRecognition a)) → (∀ (a : A), (presupposesRecognition a) → (leavesPeacePossible
      a) ∧ (distinguishesPrivatePersons a)) → (∀ (a : A), (¬leavesPeacePossible a ∨
      ¬distinguishesPrivatePersons a) → ¬withinLawOfNations a) := by
  intro A withinLawOfNations presupposesRecognition leavesPeacePossible distinguishesPrivatePersons principle respects a failure lawful
  obtain ⟨peace,privatePersons⟩ := respects a (principle a lawful)
  exact failure.elim (fun no => no peace) (fun no => no privatePersons)

/-- §§548–550, GW 20, 523–524, 529. The restriction to one stage belongs to §549. A bearer is a
particular national spirit taken in its qualitative determination. It is not a population
identified across historical changes. -/
theorem theStageBorneByAParticularPeople :
    ∀ (P S : Type) (bears : P → S → Prop) (passesBeyond : S → S → Prop), (∀ (p : P) (a b : S),
      (bears p a) → (bears p b) → a = b) → (∀ (a b : S), (passesBeyond a b) → a ≠ b) → (∀ (p q :
      P) (a b : S), (bears p a) → (passesBeyond a b) → (bears q b) → ¬bears p b ∧ p ≠ q) := by
  intro P S bears passesBeyond stage changes p q a b first movement next
  have passed : ¬bears p b := fun h => changes a b movement (stage p a b first h)
  exact ⟨passed,fun equal => passed (equal.symm ▸ next)⟩

/-- §§554–555, GW 20, 542–543. The premises refer to subjective consciousness of absolute
spirit. They characterize the purpose of worship and leave the realization of that purpose open. -/
theorem faithAndTheEndOfWorship :
    ∀ (F C W : Type) (certainty containsOpposition : F → C → Prop) (cultus : W → F → Prop)
      (aimsToConfirm aimsAtReconciliation : W → C → Prop), (∀ (f : F) (c : C), (certainty f c) →
      (containsOpposition f c)) → (∀ (w : W) (f : F) (c : C), (cultus w f) → (containsOpposition f
      c) → (aimsToConfirm w c)) → (∀ (w : W) (c : C), (aimsToConfirm w c) → (aimsAtReconciliation
      w c)) → (∀ (w : W) (f : F) (c : C), (cultus w f) → (certainty f c) → (aimsToConfirm w c) ∧
      (aimsAtReconciliation w c)) := by
  intro F C W certainty containsOpposition cultus aimsToConfirm aimsAtReconciliation relation confirm concrete w f c devotion belief
  have verifies := confirm w f c devotion (relation f c belief)
  exact ⟨verifies,concrete w c verifies⟩

/-- §§556–558, GW 20, 543–544. The restriction to spirit’s own body explains the priority of the
human figure in §558. The final premise applies to this figure Hegel’s broader account of the
meaning of natural forms for art. The remark takes up imitation. -/
theorem theHumanFigureAsTheBodilyExpressionOfSpirit :
    ∀ (F : Type) (humanFigure spiritsOwnBody intuitiveExpression naturalShape
      understoodInItsMeaning : F → Prop), (∀ (f : F), (intuitiveExpression f) → (spiritsOwnBody
      f)) → (∀ (f : F), (spiritsOwnBody f) → (humanFigure f)) → (∀ (f : F), (humanFigure f) →
      (naturalShape f)) → (∀ (f : F), (naturalShape f) → (intuitiveExpression f) →
      (understoodInItsMeaning f)) → (∀ (f : F), (intuitiveExpression f) → (humanFigure f) ∧
      (understoodInItsMeaning f)) := by
  intro F humanFigure spiritsOwnBody intuitiveExpression naturalShape understoodInItsMeaning requires embodied natural significance f h
  have figure := embodied f (requires f h)
  exact ⟨figure,significance f (natural f figure) h⟩

/-- §§566–569, GW 20, 551–552. The move from negativity to return is Hegel's account of the
process. The formula treats both death and self-identity in negativity as conditions in that
account. -/
theorem theObjectiveUnityOfUniversalAndIndividual :
    ∀ (C : Type) (sonInTime immediateUnity death identityInNegativity unityForItself
      objectiveReconciliation : C → Prop), (∀ (c : C), (sonInTime c) → (immediateUnity c)) → (∀ (c
      : C), (death c) → (identityInNegativity c) → (immediateUnity c) → (unityForItself c)) → (∀
      (c : C), (unityForItself c) → (objectiveReconciliation c)) → (∀ (c : C), (sonInTime c) →
      (death c) → (identityInNegativity c) → (immediateUnity c) ∧ (unityForItself c) ∧
      (objectiveReconciliation c)) := by
  intro C sonInTime immediateUnity death identityInNegativity unityForItself objectiveReconciliation first returns whole c incarnate dies remains
  have i := first c incarnate
  have u := returns c dies remains i
  exact ⟨i,u,whole c u⟩

/-- §§569–570, GW 20, 552–553. The first premise takes faith in its active sense in §570. The
relinquishment of one's immediate will remains a condition of the conclusion. -/
theorem theUnityBelievedAndKnownAsOnesOwn :
    ∀ (P U : Type) (initiallyOther believes followsExample knowsUnion : P → U → Prop)
      (relinquishesOwnWill : P → Prop) (accomplished : U → Prop), (∀ (p : P) (u : U), (believes p
      u) → (accomplished u) → (followsExample p u)) → (∀ (p : P) (u : U), (followsExample p u) →
      (relinquishesOwnWill p) → (knowsUnion p u)) → (∀ (p : P), (∃ (u : U), (initiallyOther p u) ∧
      (accomplished u) ∧ (believes p u)) → (relinquishesOwnWill p) → (∃ (u : U), (initiallyOther p
      u) ∧ (accomplished u) ∧ (followsExample p u) ∧ (knowsUnion p u))) := by
  intro P U initiallyOther believes followsExample knowsUnion relinquishesOwnWill accomplished pattern recognizes p h givesUp
  obtain ⟨u,other,done,faith⟩ := h
  have follows := pattern p u faith done
  exact ⟨u,other,done,follows,recognizes p u follows givesUp⟩

/-- §§572–573, GW 20, 554–555. The domain is restricted to the determinations of absolute spirit
in §572. The passage from necessity to freedom within conceptual knowledge is a substantive
premise, as it is in Hegel's logic. -/
theorem theConceptOfArtAndReligion :
    ∀ (D : Type) (artistic religious unitedInIntuition comprehended knownNecessary knownFree : D →
      Prop), (∀ (d : D), ((artistic d) ∨ (religious d)) → (unitedInIntuition d)) → (∀ (d : D),
      (unitedInIntuition d) → (comprehended d)) → (∀ (d : D), (comprehended d) → (knownNecessary
      d)) → (∀ (d : D), (comprehended d) → (knownNecessary d) → (knownFree d)) → (∀ (d : D),
      ((artistic d) ∨ (religious d)) → (comprehended d) ∧ (knownNecessary d) ∧ (knownFree d)) := by
  intro D artistic religious unitedInIntuition comprehended knownNecessary knownFree intuition thought necessary free d h
  have t := thought d (intuition d h)
  have n := necessary d t
  exact ⟨t,n,free d t n⟩

/-- §§17, 574, GW 20, 59, 569. Section 17 requires the standpoint that first appears immediate
to become the final result within science. Section 574 describes the logical as the
universality confirmed in concrete content as its actuality. Reading this as the fulfilment of
§17 gives the second premise. -/
theorem theStandpointRecoveredInScience :
    ∀ (P C : Type) (opening immediateAtFirst lastResult : P → Prop) (confirmedIn : P → C → Prop),
      (∀ (p : P), (opening p) → (immediateAtFirst p) ∧ (lastResult p)) → (∀ (p : P), (opening p) →
      (lastResult p) → (∃ (c : C), (confirmedIn p c))) → ∀ (p : P), (opening p) → (∃ (c : C),
      (immediateAtFirst p) ∧ (lastResult p) ∧ (confirmedIn p c)) := by
  intro P C opening immediateAtFirst lastResult confirmedIn position vindicated p start
  obtain ⟨initial,result⟩ := position p start
  obtain ⟨c,h⟩ := vindicated p start result
  exact ⟨c,initial,result,h⟩

/-- §189, GW 20, 197–198. In §189 each premise of the first figure receives its mediation in
one of the other two. They in turn presuppose the other figures. Following the mediation of
both premises, starting with any one figure, brings all three into consideration. -/
theorem theCircleOfMediations :
    ∀ (included : MediatingFigure → Prop), (∃ (f : MediatingFigure), (included f)) → (∀ (f :
      MediatingFigure), (included f) → (∃ (g h : MediatingFigure), (included g) ∧ (included h) ∧
      (mediatedLink g) = (firstPremise f) ∧ (mediatedLink h) = (secondPremise f))) → ∀ (j :
      MediatingFigure), (included j) := by
  intro included start closed j
  obtain ⟨f,hf⟩ := start
  obtain ⟨g,h,hg,hh,a,b⟩ := closed f hf
  have split : j = f ∨ j ≠ f := by
    cases j <;> cases f <;> simp
  rcases split with eq | ne
  · exact eq.symm ▸ hf
  · rcases (premiseMediationByAnotherFigure f j).mpr ne with e | e
    · exact (identifyingTheMediatingFigure g j (a.trans e.symm)) ▸ hg
    · exact (identifyingTheMediatingFigure h j (b.trans e.symm)) ▸ hh

/-- §§575–577, GW 20, 569–571. The first two appearances are the very ones to which §577
refers back. The third middle is self-knowing reason. The final premise spells out what the
third syllogism says about spirit, nature and the two appearances. -/
theorem natureAndSpiritInTheThreeSyllogisms :
    ∀ (S T : Type) (middle presupposed universalEnd manifestation : S → T → Prop) (one two three :
      S) (nature spirit reason : T), (middle one nature) → (middle two spirit) → (presupposed two
      nature) → (middle three reason) → (∀ (r : T), (middle three r) → (presupposed three spirit)
      ∧ (universalEnd three nature) ∧ (manifestation one r) ∧ (manifestation two r)) → (∃ (n s r :
      T), (middle one n) ∧ (presupposed two n) ∧ (universalEnd three n) ∧ (middle two s) ∧
      (presupposed three s) ∧ (middle three r) ∧ (manifestation one r) ∧ (manifestation two r)) := by
  intro S T middle presupposed universalEnd manifestation one two three nature spirit reason n s pres r roles
  obtain ⟨sp,na,a,b⟩ := roles reason r
  exact ⟨nature,spirit,reason,n,pres,na,s,sp,r,a,b⟩

end PhilosophyLean.HegelEncyclopedia


namespace PhilosophyLean.HegelEncyclopedia.Introduction

/-- Preface to the second edition, GW 20, 11–12. Hegel reads Spinoza here. The absence of a
distinction in God is traced to the exclusion of evil. To represent the charge against Spinoza
the last premise takes identifying good and evil in God to involve placing evil in God. -/
theorem evilOnlyInDivision :
    ∀ (X : Type) (unity goodItself divided evilPresent distinction identityOfGoodAndEvil : X →
      Prop) (god human : X), (unity god) → (distinction human) → (∀ (x : X), (unity x) →
      (goodItself x) ∧ ¬divided x) → (∀ (x : X), (evilPresent x) → (divided x)) → (∀ (x : X),
      (distinction x) → (evilPresent x)) → (∀ (x : X), (identityOfGoodAndEvil x) → (evilPresent
      x)) → (goodItself god) ∧ ¬evilPresent god ∧ ¬identityOfGoodAndEvil god ∧ ¬distinction god ∧
      (evilPresent human) ∧ (divided human) := by
  intro X unity goodItself divided evilPresent distinction identityOfGoodAndEvil god human divine humanDifference undivided evil difference identity
  obtain ⟨good,together⟩ := undivided god divine
  have excluded : ¬evilPresent god := fun e => together (evil god e)
  have present := difference human humanDifference
  exact ⟨good,excluded,fun h => excluded (identity god h),fun h => excluded (difference god h),present,evil human present⟩

/-- §10, GW 20, 50–51. The remark distinguishes this examination from inspection of an ordinary
instrument. The issue is priority over any exercise of cognition. Hegel allows that the capacity
of philosophical thinking must be justified within philosophy. -/
theorem examiningCognitionIsKnowing :
    ∀ (A : Type) (justifiesCapacity investigatesCognition knows beforeAllKnowing : A → Prop), (∀
      (a : A), (justifiesCapacity a) → (investigatesCognition a)) → (∀ (a : A),
      (investigatesCognition a) → (knows a)) → (∀ (a : A), (beforeAllKnowing a) → ¬knows a) → (∀
      (a : A), (justifiesCapacity a) → (knows a) ∧ ¬beforeAllKnowing a) := by
  intro A justifiesCapacity investigatesCognition knows beforeAllKnowing requires examining prior a justify
  have act := examining a (requires a justify)
  exact ⟨act,fun p => prior a p act⟩

/-- §§14–15, GW 20, 56. In §15 the reason for exceeding the limitation of the element is the
totality of the individual circle. The status of each circle as a necessary moment is another
explicit claim in the paragraph. -/
theorem theCircleOfCircles :
    ∀ (S E : Type) (part whole necessaryMoment : S → Prop) (inElement exceeds : S → E → Prop)
      (groundsWider : S → S → Prop), (∀ (s : S), (part s) → (whole s) ∧ (∃ (e : E), (inElement s
      e))) → (∀ (s : S) (e : E), (whole s) → (inElement s e) → (exceeds s e)) → (∀ (s : S) (e :
      E), (exceeds s e) → (∃ (t : S), (groundsWider s t))) → (∀ (s : S), (part s) →
      (necessaryMoment s)) → (∀ (s : S), (part s) → (whole s) ∧ (necessaryMoment s) ∧ (∃ (e : E)
      (t : S), (inElement s e) ∧ (exceeds s e) ∧ (groundsWider s t))) := by
  intro S E part whole necessaryMoment inElement exceeds groundsWider circle totality further needed s member
  obtain ⟨full,e,own⟩ := circle s member
  have beyond := totality s e full own
  obtain ⟨t,wider⟩ := further s e beyond
  exact ⟨full,needed s member,e,t,own,beyond,wider⟩

/-- §§17–18, GW 20, 59–60. In §17 the starting point must become the final result in science
itself. The opening of §18 marks the following division as anticipatory. Giving the division
here means exhibiting its necessity from the idea. -/
theorem theDivisionAsAnticipated :
    ∀ (W I : Type) (givesDivision exhibitsIdea : W → I → Prop) (wholeScience preliminary : W →
      Prop), (∀ (w : W) (i : I), (givesDivision w i) → (exhibitsIdea w i)) → (∀ (w : W) (i : I),
      (exhibitsIdea w i) → (wholeScience w)) → (∀ (w : W), (preliminary w) → ¬wholeScience w) → (∀
      (w : W) (i : I), (givesDivision w i) → (wholeScience w)) ∧ (∀ (w : W) (i : I), (preliminary
      w) → ¬givesDivision w i) := by
  intro W I givesDivision exhibitsIdea wholeScience preliminary grasp full initial
  have need : ∀ w i, givesDivision w i → wholeScience w := fun w i h => full w i (grasp w i h)
  exact ⟨need,fun w i first h => initial w first (need w i h)⟩

/-- §§17, 236, 574, GW 20, 59, 228, 569. The first premise concerns the self-thinking Idea at
the conclusion of the entire system. The second states how the demand of §17 is met. The
immediate form of the beginning has changed. -/
theorem theLogicalAsTheResultOfScience :
    ∀ (I C : Type) (initialLogical selfThinking resultOfScience : I → Prop) (actualIn confirmedIn
      : I → C → Prop), (∀ (i : I), (selfThinking i) → (∃ (c : C), (actualIn i c) ∧ (confirmedIn i
      c))) → (∀ (i : I) (c : C), (initialLogical i) → (actualIn i c) → (confirmedIn i c) →
      (resultOfScience i)) → (∀ (i : I), (initialLogical i) → (selfThinking i) → (resultOfScience
      i) ∧ (∃ (c : C), (actualIn i c) ∧ (confirmedIn i c))) := by
  intro I C initialLogical selfThinking resultOfScience actualIn confirmedIn concrete returns i first thought
  obtain ⟨c,a,b⟩ := concrete i thought
  exact ⟨returns i c first a b,c,a,b⟩

/-- §§18, 244, 247, 575, GW 20, 59–60, 231, 237, 569–570. The first two premises read §§18, 244
and 247 together with §575. The last premise follows the concluding clause in 1830. Hegel
specifies what is posited in one extreme without naming that extreme here. -/
theorem natureAsTheMiddleOfTheFirstSyllogism :
    ∀ (L N S : Type) (becomesNature : L → N → Prop) (becomesSpirit : N → S → Prop)
      (ideaInOtherness independentThird : N → Prop) (joins outwardTransition courseOfNecessity
      freedomPositedAtOneExtreme : L → N → S → Prop), (∀ (l : L) (n : N), (becomesNature l n) →
      (ideaInOtherness n)) → (∀ (n : N), (ideaInOtherness n) → ¬independentThird n) → (∀ (l : L)
      (n : N) (s : S), (becomesNature l n) → (becomesSpirit n s) → (joins l n s) ∧
      (outwardTransition l n s)) → (∀ (l : L) (n : N) (s : S), (outwardTransition l n s) →
      (courseOfNecessity l n s) ∧ (freedomPositedAtOneExtreme l n s)) → (∀ (l : L) (s : S), (∃ (n
      : N), (becomesNature l n) ∧ (becomesSpirit n s)) → (∃ (n : N), (joins l n s) ∧
      (ideaInOtherness n) ∧ ¬independentThird n ∧ (outwardTransition l n s) ∧ (courseOfNecessity l
      n s) ∧ (freedomPositedAtOneExtreme l n s))) := by
  intro L N S becomesNature becomesSpirit ideaInOtherness independentThird joins outwardTransition courseOfNecessity freedomPositedAtOneExtreme nature within first appears l s throughNature
  obtain ⟨n,ln,ns⟩ := throughNature
  have idea := nature l n ln
  obtain ⟨middle,form⟩ := first l n s ln ns
  exact ⟨n,middle,idea,within n idea,form,appears l n s form⟩

/-- §§381, 576, GW 20, 381–382, 570. Cognition is restricted to science as it appears in the
second syllogism. The two predicates concerning freedom come from the concluding clause of the
1830 text. -/
theorem spiritAsTheMiddleOfTheSecondSyllogism :
    ∀ (N S L K : Type) (presupposes : S → N → Prop) (joins : S → N → L → Prop) (cognitionOf : K →
      S → Prop) (aimsAtFreedom pathToFreedom : K → Prop), (∀ (s : S) (n : N) (l : L), (joins s n
      l) → (presupposes s n)) → (∀ (s : S) (n : N) (l : L), (joins s n l) → (∃ (k : K),
      (cognitionOf k s))) → (∀ (k : K) (s : S), (cognitionOf k s) → (aimsAtFreedom k) ∧
      (pathToFreedom k)) → (∀ (n : N) (l : L), (∃ (s : S), (joins s n l)) → (∃ (s : S) (k : K),
      (presupposes s n) ∧ (joins s n l) ∧ (cognitionOf k s) ∧ (aimsAtFreedom k) ∧ (pathToFreedom
      k))) := by
  intro N S L K presupposes joins cognitionOf aimsAtFreedom pathToFreedom nature science freedom n l h
  obtain ⟨s,m⟩ := h
  obtain ⟨k,c⟩ := science s n l m
  exact ⟨s,k,nature s n l m,m,c,freedom k s c⟩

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

/-- §20, GW 20, 62–65. Hegel calls the connection in representation a mere also. The absence of
an internal link concerns how these predicates are presented. The understanding goes on to
introduce relations of necessity among isolated determinations. -/
theorem connectedByTheBareAlso :
    ∀ (P S : Type) (ascribed : S → P → Prop) (merelyAdded shareSubject standApart
      internallyConnected : P → P → Prop) (god : S) (creator wise powerful : P), (ascribed god
      creator) → (ascribed god wise) → (ascribed god powerful) → (merelyAdded creator wise) →
      (merelyAdded wise powerful) → (∀ (s : S) (p q : P), (ascribed s p) → (ascribed s q) →
      (shareSubject p q)) → (∀ (p q : P), (merelyAdded p q) → (standApart p q)) → (∀ (p q : P),
      (standApart p q) → ¬internallyConnected p q) → (shareSubject creator wise) ∧ (shareSubject
      wise powerful) ∧ ¬internallyConnected creator wise ∧ ¬internallyConnected wise powerful := by
  intro P S ascribed merelyAdded shareSubject standApart internallyConnected god creator wise powerful a b c ab bc common separate external
  exact ⟨common god creator wise a b,common god wise powerful b c,external creator wise (separate creator wise ab),external wise powerful (separate wise powerful bc)⟩

/-- §20, GW 20, 62–65. The shared applicability of I is what Hegel calls an external form of
universality. The later account of I as pure relation to self requires abstraction from all
particularity as well. -/
theorem theUniversalityOfSayingI :
    ∀ (S : Type) (saysI : S → Prop) (means : S → S → Prop) (fallsUnderI : S → Prop), (∀ (s : S),
      (saysI s) → (means s s) ∧ (∀ (u : S), u ≠ s → ¬means s u)) → (∀ (s : S), (saysI s) →
      (fallsUnderI s)) → (∀ (a b : S), (saysI a) → (saysI b) → a ≠ b → (means a a) ∧ ¬means a b ∧
      (means b b) ∧ ¬means b a ∧ (fallsUnderI a) ∧ (fallsUnderI b)) := by
  intro S saysI means fallsUnderI intended everyone a b sa sb distinct
  obtain ⟨ownA,excludeA⟩ := intended a sa
  obtain ⟨ownB,excludeB⟩ := intended b sb
  exact ⟨ownA,excludeA b (Ne.symm distinct),ownB,excludeB a distinct,everyone a sa,everyone b sb⟩

/-- §§21–22, GW 20, 65–66. The modification in §22 concerns the manner in which the content was
first felt, intuited or represented. The requirement that its true nature comes to consciousness
through reflection is a substantive premise. -/
theorem reflectionChangesTheInitialForm :
    ∀ (O F : Type) (initial alteredByReflection : O → F → Prop) (natureAppears reflected : O →
      Prop), (∀ (x : O), (natureAppears x) → (reflected x)) → (∀ (x : O), (reflected x) → (∃ (f :
      F), (initial x f) ∧ (alteredByReflection x f))) → (∀ (x : O), (natureAppears x) → (∃ (f :
      F), (initial x f) ∧ (alteredByReflection x f))) ∧ (∀ (x : O), (∀ (f : F), (initial x f) →
      ¬alteredByReflection x f) → ¬natureAppears x) := by
  intro O F initial alteredByReflection natureAppears reflected requires change
  have mediation := fun x h => change x (requires x h)
  refine ⟨mediation,?_⟩
  intro x unchanged visible
  obtain ⟨f,original,altered⟩ := mediation x visible
  exact unchanged f original altered

/-- §§21–24, GW 20, 65–68. Hegel attributes the product to me in my simple universality. The
premise about freedom concerns the activity of the thinking I described in §23. The term
objective thought is introduced in §24. -/
theorem myThinkingAndTheNatureOfTheThing :
    ∀ (A O T : Type) (reflectionOn : A → O → Prop) (produces : A → T → Prop) (expressesNature : T
      → O → Prop) (mine freeActivity : A → Prop) (productOfMyThinking objectiveThought : T →
      Prop), (∀ (a : A) (x : O), (reflectionOn a x) → (∃ (t : T), (produces a t) ∧
      (expressesNature t x))) → (∀ (a : A), (mine a) → (freeActivity a)) → (∀ (a : A) (t : T),
      (freeActivity a) → (produces a t) → (productOfMyThinking t)) → (∀ (t : T) (x : O),
      (productOfMyThinking t) → (expressesNature t x) → (objectiveThought t)) → (∀ (a : A) (x :
      O), (reflectionOn a x) → (mine a) → (∃ (t : T), (productOfMyThinking t) ∧ (expressesNature t
      x) ∧ (objectiveThought t))) := by
  intro A O T reflectionOn produces expressesNature mine freeActivity productOfMyThinking objectiveThought result free own objective a x act me
  obtain ⟨t,made,nature⟩ := result a x act
  have product := own a t (free a me) made
  exact ⟨t,product,nature,objective t x product nature⟩

/-- §25, GW 20, 68–69. The two forms concern a lasting opposition to the objective and a
limitation of content which holds determinations apart from one another and from the absolute.
The adequacy requirement spells out the step to Hegel's conclusion. -/
theorem thoughtConfinedToFiniteDeterminations :
    ∀ (T D : Type) (uses : T → D → Prop) (subjectiveOnly limitedContent fixedOpposition
      adequateToTruth : D → Prop) (truthEnters : T → Prop), (∀ (d : D), (subjectiveOnly d) ∨
      (limitedContent d) → (fixedOpposition d)) → (∀ (d : D), (fixedOpposition d) →
      ¬adequateToTruth d) → (∀ (t : T), (truthEnters t) → (∃ (d : D), (uses t d) ∧
      (adequateToTruth d))) → (∀ (t : T), (∀ (d : D), (uses t d) → (subjectiveOnly d) ∨
      (limitedContent d)) → ¬truthEnters t) := by
  intro T D uses subjectiveOnly limitedContent fixedOpposition adequateToTruth truthEnters finite fails need t confined enters
  obtain ⟨d,used,adequate⟩ := need t enters
  exact fails d (finite d (confined d used)) adequate

/-- §§20, 29, GW 20, 62–65, 71. The remedy of many names addresses the limited content of a
single predicate. The inference instead draws on the further observation about the link among
these determinations. The remark's attribution of this remedy is Hegel's. -/
theorem manyNamesOfTheSameSubject :
    ∀ (S P : Type) (nameOf : P → S → Prop) (differsInContent linkedBySubject takenExternally : P →
      P → Prop), (∀ (s : S) (p q : P), (nameOf p s) → (nameOf q s) → (linkedBySubject p q)) → (∀
      (p q : P), (linkedBySubject p q) → (differsInContent p q) → (takenExternally p q)) → (∀ (s :
      S), (∃ (p q : P), (nameOf p s) ∧ (nameOf q s) ∧ (differsInContent p q)) → (∃ (p q : P),
      (nameOf p s) ∧ (nameOf q s) ∧ (linkedBySubject p q) ∧ (takenExternally p q))) := by
  intro S P nameOf differsInContent linkedBySubject takenExternally common external s pair
  obtain ⟨p,q,a,b,different⟩ := pair
  have joined := common s p q a b
  exact ⟨p,q,a,b,joined,external p q joined different⟩

/-- §§30–31, GW 20, 71–72. Hegel sets the use of ready-made subjects in §30 beside the work done
by the predicate in §31. The example is the statement that God is eternal. The conclusion
concerns what the initial representation supplies before this work is done. -/
theorem theSubjectDeterminedByItsPredicate :
    ∀ (S P : Type) (measures suppliesDetermination : S → P → Prop) (fixedBefore needsThought : S →
      Prop), (∀ (s : S) (p : P), (suppliesDetermination s p) → (needsThought s)) → (∀ (s : S),
      (needsThought s) → ¬fixedBefore s) → (∀ (s : S) (p : P), (measures s p) →
      (suppliesDetermination s p) → (measures s p) ∧ (needsThought s) ∧ ¬fixedBefore s) := by
  intro S P measures suppliesDetermination fixedBefore needsThought throughPredicate notYet s p criterion gives
  have need := throughPredicate s p gives
  exact ⟨criterion,need,notYet s need⟩

/-- §36, GW 20, 74. The remark on natural theology describes the quantitative raising of an
attribute to an eminent sense. That this procedure destroys its determinacy is Hegel's
assessment. The demand for infinity is distinct from the attribution of a finite relation. -/
theorem divineAttributesRaisedBeyondDetermination :
    ∀ (P : Type) (relatesToFinite finiteInKind requiredInfinite raisedWithoutLimit indeterminate
      keepsItsContent nameRemains : P → Prop), (∀ (p : P), (relatesToFinite p) → (finiteInKind p))
      → (∀ (p : P), (finiteInKind p) → (requiredInfinite p) → (raisedWithoutLimit p)) → (∀ (p :
      P), (raisedWithoutLimit p) → (indeterminate p)) → (∀ (p : P), (indeterminate p) →
      ¬keepsItsContent p ∧ (nameRemains p)) → (∀ (p : P), (relatesToFinite p) → (requiredInfinite
      p) → (finiteInKind p) ∧ ¬keepsItsContent p ∧ (nameRemains p)) := by
  intro P relatesToFinite finiteInKind requiredInfinite raisedWithoutLimit indeterminate keepsItsContent nameRemains relation reply raised empty p finite required
  have limited := relation p finite
  exact ⟨limited,empty p (raised p (reply p limited required))⟩

/-- §39, GW 20, 76–77. The last step follows the consequence Hegel draws for laws of right and
ethical life in the remark. It requires the further account of a merely subjective habit given
in the body of the paragraph. -/
theorem lawsReducedToHabit :
    ∀ (L : Type) (universalLaw justifiedInPerception validOnThisBasis merelyHabitual
      objectiveOnThisBasis : L → Prop), (∀ (l : L), (universalLaw l) → ¬justifiedInPerception l) →
      (∀ (l : L), (validOnThisBasis l) → (justifiedInPerception l)) → (∀ (l : L), (universalLaw l)
      → ¬validOnThisBasis l → (merelyHabitual l)) → (∀ (l : L), (merelyHabitual l) →
      ¬objectiveOnThisBasis l) → (∀ (l : L), (universalLaw l) → ¬validOnThisBasis l ∧
      (merelyHabitual l) ∧ ¬objectiveOnThisBasis l) := by
  intro L universalLaw justifiedInPerception validOnThisBasis merelyHabitual objectiveOnThisBasis limit criterion habit subjective l law
  have no : ¬validOnThisBasis l := fun h => limit l law (criterion l h)
  have custom := habit l law no
  exact ⟨no,custom,subjective l custom⟩

end PhilosophyLean.HegelEncyclopedia.Preliminary

namespace PhilosophyLean.HegelEncyclopedia.Critical

/-- §42, GW 20, 79–80. Hegel's account of pure apperception here concerns the unity effected by
the I. How the determinate categories are found is taken up separately in the remark. -/
theorem formsOfOriginalCombination :
    ∀ (M C W : Type) (manifold : M → Prop) (unifies : C → M → Prop) (modeOf : W → C → M → Prop)
      (originalConnection : C → M → Prop) (category : W → Prop), (∀ (c : C) (m : M), (manifold m)
      → (unifies c m) → (originalConnection c m)) → (∀ (c : C) (m : M), (originalConnection c m) →
      (∃ (w : W), (modeOf w c m))) → (∀ (w : W) (c : C) (m : M), (modeOf w c m) → (category w)) →
      (∀ (m : M) (c : C), (manifold m) → (unifies c m) → (originalConnection c m) ∧ (∃ (w : W),
      (modeOf w c m) ∧ (category w))) := by
  intro M C W manifold unifies modeOf originalConnection category apperception mode forms m c varied one
  have connected := apperception c m varied one
  obtain ⟨w,h⟩ := mode c m connected
  exact ⟨connected,w,h,forms w c m h⟩

/-- §§39–41, GW 20, 76–79. Hegel reports two scopes of the contrast between subjectivity and
objectivity in §41. The attribution to spontaneity uses the premise in §40 and concerns the
universal and necessary relations found in experience. -/
theorem spontaneityAndTheFormOfExperience :
    ∀ (D : Type) (formOfExperience fromPerception fromSpontaneity objectiveWithinExperience
      subjectiveAgainstThingInItself : D → Prop), (∀ (d : D), (formOfExperience d) →
      ¬fromPerception d) → (∀ (d : D), (formOfExperience d) → ¬fromPerception d → (fromSpontaneity
      d)) → (∀ (d : D), (formOfExperience d) → (fromSpontaneity d) → (objectiveWithinExperience
      d)) → (∀ (d : D), (formOfExperience d) → (subjectiveAgainstThingInItself d)) → (∀ (d : D),
      (formOfExperience d) → (fromSpontaneity d) ∧ (objectiveWithinExperience d) ∧
      (subjectiveAgainstThingInItself d)) := by
  intro D formOfExperience fromPerception fromSpontaneity objectiveWithinExperience subjectiveAgainstThingInItself perceptual origin within whole d form
  have source := origin d form (perceptual d form)
  exact ⟨source,within d form source,whole d form⟩

/-- §42, GW 20, 79–80. This is Hegel's criticism of the manner in which he takes Kant to have
found the categories. He credits Fichte with the demand to exhibit their necessity. The
empirical status of the list is an interpretive premise of that criticism. -/
theorem categoriesAndTheGivenFormsOfJudgment :
    ∀ (C J : Type) (borrowedFrom : C → J → Prop) (listed : J → Prop) (enumeratedOnly
      deducedFromThinking shownNecessary : C → Prop), (∀ (c : C) (j : J), (borrowedFrom c j) →
      (listed j) → (enumeratedOnly c)) → (∀ (c : C), (enumeratedOnly c) → ¬deducedFromThinking c)
      → (∀ (c : C), (shownNecessary c) → (deducedFromThinking c)) → (∀ (c : C), (∃ (j : J),
      (borrowedFrom c j) ∧ (listed j)) → (enumeratedOnly c) ∧ ¬shownNecessary c) := by
  intro C J borrowedFrom listed enumeratedOnly deducedFromThinking shownNecessary basis noDeduction requires c origin
  obtain ⟨j,fromTable,entry⟩ := origin
  have list := basis c j fromTable entry
  exact ⟨list,fun necessary => noDeduction c list (requires c necessary)⟩

/-- §§44–46, GW 20, 80–82. The negative characterization of the thing in itself is itself
familiar, according to the remark on §44. The demand in §46 instead concerns the determinate
connections of the object. The range of determinations here is restricted to what has been
removed. -/
theorem theBeyondAsAProductOfAbstraction :
    ∀ (O D : Type) (retains : O → D → Prop) (abstractedFromAll productOfThought knownAsBeyond
      knownInContent : O → Prop), (∀ (x : O), (abstractedFromAll x) → (∀ (d : D), ¬retains x d)) →
      (∀ (x : O), (abstractedFromAll x) → (productOfThought x)) → (∀ (x : O), (productOfThought x)
      → (∀ (d : D), ¬retains x d) → (knownAsBeyond x)) → (∀ (x : O), (knownInContent x) → (∃ (d :
      D), (retains x d))) → (∀ (x : O), (abstractedFromAll x) → (productOfThought x) ∧
      (knownAsBeyond x) ∧ ¬knownInContent x) := by
  intro O D retains abstractedFromAll productOfThought knownAsBeyond knownInContent remove thought negative cognition x abstracted
  have empty := remove x abstracted
  have formed := thought x abstracted
  refine ⟨formed,negative x formed empty,?_⟩
  intro known
  obtain ⟨d,content⟩ := cognition x known
  exact empty d content

/-- §47, GW 20, 82–84. The remark on §47 compares the third substitution with Hegel’s account of
Kantian experience. The inference identifies a shared difference between the determinations. It
leaves the legitimacy of the particular substitution open. -/
theorem theChangeOfDeterminationsInPsychologyAndExperience :
    ∀ (D : Type) (empirical thoughtDetermination : D → Prop) (substitutes experience converts : D
      → D → Prop) (sameI numericalIdentity : D), (empirical sameI) → (thoughtDetermination
      numericalIdentity) → (substitutes sameI numericalIdentity) → (∀ (p q : D), (empirical p) →
      (thoughtDetermination q) → p ≠ q) → (∀ (p q : D), (experience p q) → (empirical p) ∧
      (thoughtDetermination q) ∧ (converts p q)) → (∃ (p q : D), (experience p q)) → ((substitutes
      sameI numericalIdentity) ∧ sameI ≠ numericalIdentity) ∧ (∃ (p q : D), (experience p q) ∧
      (converts p q) ∧ p ≠ q) := by
  intro D empirical thoughtDetermination substitutes experience converts sameI numericalIdentity perceived thought substitution differ formation someExperience
  obtain ⟨p,q,occurs⟩ := someExperience
  obtain ⟨source,target,change⟩ := formation p q occurs
  exact ⟨⟨substitution,differ sameI numericalIdentity perceived thought⟩,p,q,occurs,change,differ p q source target⟩

/-- §§46, 48, GW 20, 82, 84–85. The opposed judgments are represented as assertions that reason
is required to make about the same object. In the remark Hegel argues that referring the
difficulty to the use of the categories leaves its necessity in place. -/
theorem reasonAndNecessaryAntinomy :
    ∀ (A J : Type) (thinksWorld usesCategories : A → Prop) (mustAssert : A → J → Prop) (opposed :
      J → J → Prop), (∀ (a : A), (thinksWorld a) → (usesCategories a)) → (∀ (a : A), (thinksWorld
      a) → (usesCategories a) → (∃ (p q : J), (opposed p q) ∧ (mustAssert a p) ∧ (mustAssert a
      q))) → (∀ (a : A), (thinksWorld a) → (∃ (p q : J), (opposed p q) ∧ (mustAssert a p) ∧
      (mustAssert a q))) ∧ (∀ (a : A), ¬usesCategories a → ¬thinksWorld a) := by
  intro A J thinksWorld usesCategories mustAssert opposed necessary antinomy
  exact ⟨fun a h => antinomy a h (necessary a h),fun a omit h => omit (necessary a h)⟩

/-- §§49–50, GW 20, 86–89. In the remark on §50 Hegel contrasts how the proofs present the point
of departure with what thinking does to the empirical form of that beginning. Cancelling the
mediation concerns the world as a supposedly abiding ground of God. -/
theorem theMediationOfTheAscent :
    ∀ (W : Type) (startingPoint contingent hasBeing trueBeing mediatesAsVanishing
      mediationCancelled : W → Prop), (∀ (w : W), (contingent w) → ¬trueBeing w) → (∀ (w : W),
      (startingPoint w) → (hasBeing w) → ¬trueBeing w → (mediatesAsVanishing w)) → (∀ (w : W),
      (mediatesAsVanishing w) → (mediationCancelled w)) → (∀ (w : W), (startingPoint w) →
      (hasBeing w) → (contingent w) → (hasBeing w) ∧ ¬trueBeing w ∧ (mediatesAsVanishing w) ∧
      (mediationCancelled w)) := by
  intro W startingPoint contingent hasBeing trueBeing mediatesAsVanishing mediationCancelled appearance link cancel world first being chance
  have untrue := appearance world chance
  have vanishing := link world first being untrue
  exact ⟨being,untrue,vanishing,cancel world vanishing⟩

/-- §51, GW 20, 90–92. The remark on §51 calls this a formal determination. The identification
with being is Hegel's own premise. Being here is distinguished from the sensible existence of
the sheet of paper he mentions. -/
theorem theConceptAndThePoorestDetermination :
    ∀ (C D : Type) (concept : C → Prop) (contains : C → D → Prop) (throughSublatedMediation
      immediateSelfRelation : D → Prop) (being : D), (∀ (c : C), (concept c) → (∃ (d : D),
      (contains c d) ∧ (throughSublatedMediation d))) → (∀ (d : D), (throughSublatedMediation d) →
      (immediateSelfRelation d)) → (∀ (d : D), (immediateSelfRelation d) → d = being) → (∀ (c :
      C), (concept c) → (contains c being)) := by
  intro C D concept contains throughSublatedMediation immediateSelfRelation being minimum immediate sense c given
  obtain ⟨d,within,emerges⟩ := minimum c given
  exact (sense d (immediate d emerges)) ▸ within

/-- §§178–180, GW 20, 189–191. The variable for constitution concerns the house as constituted
in the relevant respect. Hegel puts this specification in the subject in §179, then makes its
mediating role explicit in §180. This proof takes the affirmative branch. -/
theorem theConstitutionOfThisHouse :
    ∀ (H D G : Type) (ofKind : H → G → Prop) (constituted : H → D → Prop) (fits : D → G → Prop)
      (mediates : D → H → G → Prop) (goodAs : H → G → Prop) (house : H) (kind : G), (ofKind house
      kind) → (∀ (x : H) (g : G) (d : D), (ofKind x g) → (constituted x d) → (mediates d x g)) →
      (∀ (d : D) (x : H) (g : G), (mediates d x g) → (fits d g) → (goodAs x g)) → (∃ (d : D),
      (constituted house d) ∧ (fits d kind)) → (∃ (d : D), (constituted house d) ∧ (mediates d
      house kind) ∧ (fits d kind) ∧ (goodAs house kind)) := by
  intro H D G ofKind constituted fits mediates goodAs house kind isHouse link judge constitution
  obtain ⟨d,specific,agrees⟩ := constitution
  have m := link house kind d isHouse specific
  exact ⟨d,specific,m,agrees,judge d house kind m agrees⟩

/-- §§236, 243–244, 247–248, GW 20, 228, 231, 237–238. The resolve is taken from §244. The
passage to the natural sphere is articulated through §247, where externality is constitutive of
nature itself and goes beyond a relation to the idea or spirit. -/
theorem theIdeaReleasesItselfAsNature :
    ∀ (I N : Type) (selfThinking resolvesOnOtherness : I → Prop) (releasedAs ideaInOtherness : I →
      N → Prop) (essentiallyExternal : N → Prop), (∀ (i : I), (selfThinking i) →
      (resolvesOnOtherness i) → (∃ (n : N), (releasedAs i n))) → (∀ (i : I) (n : N), (releasedAs i
      n) → (ideaInOtherness i n)) → (∀ (i : I) (n : N), (ideaInOtherness i n) →
      (essentiallyExternal n)) → (∀ (i : I), (selfThinking i) → (resolvesOnOtherness i) → (∃ (n :
      N), (releasedAs i n) ∧ (ideaInOtherness i n) ∧ (essentiallyExternal n))) := by
  intro I N selfThinking resolvesOnOtherness releasedAs ideaInOtherness essentiallyExternal freedom form nature i thinks resolves
  obtain ⟨n,r⟩ := freedom i thinks resolves
  have o := form i n r
  exact ⟨n,r,o,nature i n o⟩

end PhilosophyLean.HegelEncyclopedia.Critical

namespace PhilosophyLean.HegelEncyclopedia.Harmony

/-- §§53–54, GW 20, 92–93. Hegel moves from the formal criterion of noncontradiction to what
makes this reason practical. Objectivity is demanded here. He returns to the postulate and its
relation to the state of the world in §§59–60. -/
theorem practicalReasonDemandsTheGoodInTheWorld :
    ∀ (A : Type) (practical setsGood demandsExternalExistence demandsObjectivity merelyInward : A
      → Prop), (∀ (a : A), (practical a) → (setsGood a) ∧ (demandsExternalExistence a)) → (∀ (a :
      A), (demandsExternalExistence a) → (demandsObjectivity a)) → (∀ (a : A), (merelyInward a) →
      ¬demandsObjectivity a) → (∀ (a : A), (practical a) → (setsGood a) ∧ (demandsObjectivity a) ∧
      ¬merelyInward a) := by
  intro A practical setsGood demandsExternalExistence demandsObjectivity merelyInward whatIsPractical external only a reason
  obtain ⟨good,world⟩ := whatIsPractical a reason
  have demand := external a world
  exact ⟨good,demand,fun h => only a h demand⟩

/-- §§55–56, GW 20, 93–95. The example is restricted to the unity described in §55. Hegel
remarks in §56 that finding such unity in finite appearances still leaves its status as truth
unrecognized. -/
theorem theParticularInAnIntuitiveUnderstanding :
    ∀ (U P : Type) (experiencedInArtOrLife : U → P → Prop) (determinesParticular : U → P → Prop)
      (abstractIdentity concreteUniversal : U → Prop), (∀ (u : U) (p : P), (experiencedInArtOrLife
      u p) → (determinesParticular u p)) → (∀ (u : U) (p : P), (abstractIdentity u) →
      ¬determinesParticular u p) → (∀ (u : U) (p : P), (determinesParticular u p) →
      (concreteUniversal u)) → (∀ (u : U), (∃ (p : P), (experiencedInArtOrLife u p)) →
      (concreteUniversal u) ∧ ¬abstractIdentity u) := by
  intro U P experiencedInArtOrLife determinesParticular abstractIdentity concreteUniversal principle abstract concrete u witnessed
  obtain ⟨p,seen⟩ := witnessed
  have determines := principle u p seen
  exact ⟨concrete u p determines,fun h => abstract u p h determines⟩

/-- §56, GW 20, 94–95. The premise concerns an actual exercise of the capacity for producing
aesthetic ideas. The qualification about conceptual expression belongs to the account of the
free imagination in §56. -/
theorem theGeniusAndTheAestheticIdea :
    ∀ (G R C : Type) (exercisesGenius : G → Prop) (produces : G → R → Prop) (aestheticIdea
      servesIdea givesThought : R → Prop) (expressesContent : C → R → Prop), (∀ (g : G),
      (exercisesGenius g) → (∃ (r : R), (produces g r) ∧ (aestheticIdea r))) → (∀ (r : R),
      (aestheticIdea r) → (servesIdea r) ∧ (givesThought r) ∧ (∀ (c : C), ¬expressesContent c r))
      → (∀ (g : G), (exercisesGenius g) → (∃ (r : R), (produces g r) ∧ (servesIdea r) ∧
      (givesThought r) ∧ ¬(∃ (c : C), (expressesContent c r)))) := by
  intro G R C exercisesGenius produces aestheticIdea servesIdea givesThought expressesContent create sense g active
  obtain ⟨r,made,idea⟩ := create g active
  obtain ⟨serves,thought,inexpressible⟩ := sense r idea
  exact ⟨r,made,serves,thought,fun ⟨c,says⟩ => inexpressible c says⟩

/-- §§57–58, GW 20, 95. The premise about distinct members belongs to Hegel's presentation of
internal purposiveness. In §58 he points out a tension with treating purpose solely as a
representation in the judging subject. -/
theorem theMembersOfALivingWhole :
    ∀ (L M : Type) (living immanentPurpose externalFormOnly : L → Prop) (memberOf : M → L → Prop)
      (meansFor endFor : M → M → Prop), (∀ (l : L), (living l) → (immanentPurpose l)) → (∀ (l :
      L), (externalFormOnly l) → ¬immanentPurpose l) → (∀ (l : L) (x y : M), (immanentPurpose l) →
      (memberOf x l) → (memberOf y l) → x ≠ y → (meansFor x y)) → (∀ (x y : M), (meansFor x y) →
      (endFor y x)) → (∀ (l : L) (x y : M), (living l) → (memberOf x l) → (memberOf y l) → x ≠ y →
      ¬externalFormOnly l ∧ (meansFor x y) ∧ (endFor x y) ∧ (meansFor y x) ∧ (endFor y x)) := by
  intro L M living immanentPurpose externalFormOnly memberOf meansFor endFor alive outside serves purpose l x y life a b distinct
  have within := alive l life
  have xy := serves l x y within a b distinct
  have yx := serves l y x within b a (Ne.symm distinct)
  exact ⟨fun h => outside l h within,xy,purpose y x yx,yx,purpose x y xy⟩

/-- §§54, 59, GW 20, 93, 96. The sentence in §59 is conditional. Hegel calls the power God.
Treating the two acts as acts of the same power is part of the description of the idea and
supplies no independent proof of its actuality. -/
theorem thePowerThatSetsAndRealizesTheEnd :
    ∀ (A E W : Type) (onTheUnrestrictedIdea : E → W → Prop) (sets : A → E → Prop) (realizes : A →
      E → W → Prop) (objectiveIn : E → W → Prop) (divinePower : A → Prop), (∀ (e : E) (w : W),
      (onTheUnrestrictedIdea e w) → (∃ (a : A), (divinePower a) ∧ (sets a e) ∧ (realizes a e w)))
      → (∀ (a : A) (e : E) (w : W), (realizes a e w) → (objectiveIn e w)) → (∀ (e : E) (w : W),
      (onTheUnrestrictedIdea e w) → (objectiveIn e w) ∧ (∃ (a : A), (divinePower a) ∧ (sets a e) ∧
      (realizes a e w))) := by
  intro A E W onTheUnrestrictedIdea sets realizes objectiveIn divinePower idea actual e w whole
  obtain ⟨a,divine,setsEnd,realizesEnd⟩ := idea e w whole
  exact ⟨actual a e w realizesEnd,a,divine,setsEnd,realizesEnd⟩

/-- §60, GW 20, 96–99. This is the Kant passage quoted by Hegel in the note to §60. Compare
Critique of Judgment §88, AA 5, 454.34–455.04. It sets a restriction on the employment of the
concept. -/
theorem thePracticalUseOfFinalEnd :
    ∀ (U E : Type) (useOf : U → E → Prop) (finalEnd : E → Prop) (moralUse
      theoreticalJudgmentOfNature : U → Prop), (∀ (u : U) (e : E), (finalEnd e) → (useOf u e) →
      (moralUse u)) → (∀ (u : U), (theoreticalJudgmentOfNature u) → ¬moralUse u) → (∀ (e : E),
      (finalEnd e) → ¬(∃ (u : U), (useOf u e) ∧ (theoreticalJudgmentOfNature u))) := by
  intro U E useOf finalEnd moralUse theoreticalJudgmentOfNature restriction distinct e endGiven
  rintro ⟨u,used,theory⟩
  exact distinct u theory (restriction u e endGiven used)

/-- §§59–60, GW 20, 96–99. The formula explicates the scope of agreement in the opening sentence
of §60. Quantification over the events of this world is the chosen rendering of the plural.
Realization of the agreement is not asserted. -/
theorem conformityToOurMorality :
    ∀ (E W V : Type) (ourGood : E → Prop) (inHarmonyWith stateConforms : W → E → Prop) (eventIn :
      V → W → Prop) (eventConforms : V → E → Prop), (∀ (w : W) (e : E), (ourGood e) →
      ((inHarmonyWith w e) ↔ (stateConforms w e) ∧ (∀ (v : V), (eventIn v w) → (eventConforms v
      e)))) → (∀ (w : W) (e : E), (ourGood e) → (inHarmonyWith w e) → (stateConforms w e) ∧ ¬(∃ (v
      : V), (eventIn v w) ∧ ¬eventConforms v e)) := by
  intro E W V ourGood inHarmonyWith stateConforms eventIn eventConforms sense w e moral harmony
  obtain ⟨state,events⟩ := (sense w e moral).mp harmony
  exact ⟨state,fun ⟨v,occurs,without⟩ => without (events v occurs)⟩

/-- §60, GW 20, 96–99. Hegel calls the infinite progress the contradiction perpetuated. The
first premise spells out the repeated deferral involved in this reading. The result is
conditional on deferral at every stage. -/
theorem postponingTheHarmony :
    ∀ (S : Type) (stage stillOught fulfilled tension : S → Prop) (later : S → S → Prop), (∀ (s :
      S), (stage s) → (stillOught s) ∧ ¬fulfilled s ∧ (∃ (t : S), (later s t) ∧ (stage t))) → (∀
      (s : S), (stillOught s) → ¬fulfilled s → (tension s)) → (∀ (s : S), (stage s) → (tension s)
      ∧ (∃ (t : S), (later s t) ∧ (tension t))) := by
  intro S stage stillOught fulfilled tension later progress conflict s here
  obtain ⟨ought,unreal,t,after,there⟩ := progress s here
  obtain ⟨again,openEnd,_⟩ := progress t there
  exact ⟨conflict s ought unreal,t,after,conflict t again openEnd⟩

/-- §60, GW 20, 96–99. The remark distinguishes a limit for us from a limit recognized by the
subject itself. Hegel understands the latter comparison to involve the idea of the universal,
the whole and the complete. -/
theorem knowingALimitationAsSuch :
    ∀ (C L I : Type) (knowsLimit : C → L → Prop) (comparesWith : C → L → I → Prop) (ideaOfWhole :
      I → Prop) (present : C → I → Prop) (beyondLimit : C → L → Prop), (∀ (c : C) (l : L),
      (knowsLimit c l) → (∃ (i : I), (comparesWith c l i) ∧ (ideaOfWhole i))) → (∀ (c : C) (l : L)
      (i : I), (comparesWith c l i) → (present c i)) → (∀ (c : C) (l : L) (i : I), (comparesWith c
      l i) → (ideaOfWhole i) → (beyondLimit c l)) → (∀ (c : C) (l : L), (knowsLimit c l) → (∃ (i :
      I), (ideaOfWhole i) ∧ (present c i) ∧ (comparesWith c l i)) ∧ (beyondLimit c l)) := by
  intro C L I knowsLimit comparesWith ideaOfWhole present beyondLimit compare available beyond c l recognized
  obtain ⟨i,relation,whole⟩ := compare c l recognized
  exact ⟨⟨i,whole,available c l i relation,relation⟩,beyond c l i relation whole⟩

/-- §60, GW 20, 96–99. The remark on §60 attributes to Kant the awakening of this consciousness
of inwardness. The conditional combines the limits of abstract inwardness with the refusal of
what remains external to reason. It leaves the positive source of determinate content open. -/
theorem theIndependenceOfReason :
    ∀ (D : Type) (knowledge moralLaw producedByAbstractReason external acceptedByReason : D →
      Prop), (∀ (d : D), (knowledge d) ∨ (moralLaw d) → ¬producedByAbstractReason d) → (∀ (d : D),
      (external d) → ¬acceptedByReason d) → (∀ (d : D), (knowledge d) ∨ (moralLaw d) →
      (acceptedByReason d) → ¬producedByAbstractReason d ∧ ¬external d) := by
  intro D knowledge moralLaw producedByAbstractReason external acceptedByReason abstract refusal d content accepts
  exact ⟨abstract d content,fun other => refusal d other accepts⟩

/-- §60, GW 20, 96–99. The remark on §60 uses pain to bring out the presence, in one subject, of
a universality extending beyond the particular determination felt as negative. The premises
apply to the self-maintenance of a living being in this context. -/
theorem painInTheLivingSubject :
    ∀ (S D : Type) (pain negativeParticular persistsIn : S → D → Prop) (senseOfLife : S → Prop)
      (tensionWithin : S → D → Prop), (∀ (s : S) (d : D), (pain s d) → (negativeParticular s d) ∧
      (persistsIn s d)) → (∀ (s : S) (d : D), (persistsIn s d) → (senseOfLife s)) → (∀ (s : S) (d
      : D), (senseOfLife s) → (negativeParticular s d) → (tensionWithin s d)) → (∀ (s : S), (∃ (d
      : D), (pain s d)) → (senseOfLife s) ∧ (∃ (d : D), (persistsIn s d) ∧ (negativeParticular s
      d) ∧ (tensionWithin s d))) := by
  intro S D pain negativeParticular persistsIn senseOfLife tensionWithin hurt living opposition s experienced
  obtain ⟨d,h⟩ := experienced
  obtain ⟨against,stays⟩ := hurt s d h
  have life := living s d stays
  exact ⟨life,d,stays,against,opposition s d life against⟩

/-- §60, GW 20, 96–99. The distinction between the content of the harmony and the status
assigned to it follows Hegel's formulation. The lack of reality is attached to what merely ought
to be in this passage. -/
theorem theHarmonyAsAnOught :
    ∀ (H : Type) (overcomesOpposition merelyOught merelyBelieved certainty objective
      oppositionReinstated : H → Prop), (∀ (h : H), (merelyOught h) → ¬objective h) → (∀ (h : H),
      (merelyBelieved h) → (certainty h)) → (∀ (h : H), (certainty h) → ¬objective h →
      (oppositionReinstated h)) → (∀ (h : H), (overcomesOpposition h) → (merelyOught h) →
      (merelyBelieved h) → (overcomesOpposition h) ∧ (certainty h) ∧ ¬objective h ∧
      (oppositionReinstated h)) := by
  intro H overcomesOpposition merelyOught merelyBelieved certainty objective oppositionReinstated ought belief divide h content duty faith
  have sure := belief h faith
  have unreal := ought h duty
  exact ⟨content,sure,unreal,divide h sure unreal⟩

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

/-- §§61–62, GW 20, 100–102. The remark on §62 reports the polemic Hegel attributes to Jacobi.
Mediation is restricted there to mediation by something else. The result concerns the content
supplied by explanation so restricted. -/
theorem conditionedConditions :
    ∀ (X : Type) (explained conditioned unconditioned : X → Prop) (conditionOf : X → X → Prop), (∀
      (x : X), (explained x) → (∃ (y : X), (conditionOf y x) ∧ y ≠ x)) → (∀ (x y : X),
      (conditionOf y x) → (conditioned y)) → (∀ (y : X), (unconditioned y) → ¬conditioned y) → (∀
      (x : X), (explained x) → (∃ (y : X), (conditionOf y x) ∧ y ≠ x ∧ (conditioned y)) ∧ ¬(∃ (z :
      X), (conditionOf z x) ∧ (unconditioned z))) := by
  intro X explained conditioned unconditioned conditionOf explanation depends excludes x known
  obtain ⟨y,link,other⟩ := explanation x known
  exact ⟨⟨y,link,other,depends x y link⟩,fun ⟨z,rel,u⟩ => excludes z u (depends x z rel)⟩

/-- §§62–63, GW 20, 100–103. The exclusion of mediation belongs to the position Hegel is
presenting. He later challenges this restriction. Faith here is the designation given to
immediate knowledge of God in §63. -/
theorem faithAsImmediateKnowledge :
    ∀ (K : Type) (knowsGod finiteContent mediated immediate faith knowledge : K → Prop), (∀ (k :
      K), (mediated k) → (finiteContent k)) → (∀ (k : K), (knowsGod k) → (knowledge k) ∧
      ¬finiteContent k) → (∀ (k : K), (knowledge k) → ¬mediated k → (immediate k)) → (∀ (k : K),
      (knowsGod k) → (immediate k) → (faith k)) → (∀ (k : K), (knowsGod k) → ¬mediated k ∧
      (immediate k) ∧ (faith k) ∧ (knowledge k)) := by
  intro K knowsGod finiteContent mediated immediate faith knowledge finite divine classify name k knows
  obtain ⟨cognition,infinite⟩ := divine k knows
  have no : ¬mediated k := fun h => infinite (finite k h)
  have direct := classify k cognition no
  exact ⟨no,direct,name k knows direct,cognition⟩

/-- §66, GW 20, 107–108. The example supplies the specific history required for the account of
acquired immediacy. No claim is made about the history of every possible solution. -/
theorem theMathematiciansReadySolution :
    ∀ (K A : Type) (readilyPresent acquiredThroughMediation familiarSolution : K → Prop)
      (resultsFrom : K → A → Prop) (analysis mediatedActivity : A → Prop), (∀ (k : K) (a : A),
      (resultsFrom k a) → (mediatedActivity a) → (acquiredThroughMediation k)) → (∀ (k : K),
      (familiarSolution k) → (readilyPresent k) ∧ (∃ (a : A), (resultsFrom k a) ∧ (analysis a))) →
      (∀ (a : A), (analysis a) → (mediatedActivity a)) → (∃ (k : K), (familiarSolution k)) → (∃ (k
      : K), (familiarSolution k) ∧ (readilyPresent k) ∧ (acquiredThroughMediation k)) ∧ ¬(∀ (x :
      K), (readilyPresent x) → ¬acquiredThroughMediation x) := by
  intro K A readilyPresent acquiredThroughMediation familiarSolution resultsFrom analysis mediatedActivity product familiar complex existsSolution
  obtain ⟨k,known⟩ := existsSolution
  obtain ⟨ready,a,fromAnalysis,process⟩ := familiar k known
  obtain ⟨direct,acquired,compatible⟩ := immediacyAsTheResultOfMediation K A readilyPresent acquiredThroughMediation resultsFrom mediatedActivity product k ready ⟨a,fromAnalysis,complex a process⟩
  exact ⟨⟨k,known,direct,acquired⟩,compatible⟩

/-- §§67–68, GW 20, 108–110. Hegel invokes education as a necessary condition and mentions the
continuing obligation attached to baptism. This premise goes beyond the claim that some
acquisition once preceded an immediate conviction. -/
theorem educationAndImmediateConviction :
    ∀ (K E : Type) (religiousOrEthical conscious immediate : K → Prop) (requiresFormation
      mediatedBy : K → E → Prop), (∀ (k : K), (religiousOrEthical k) → (conscious k) → (∃ (e : E),
      (requiresFormation k e))) → (∀ (k : K) (e : E), (requiresFormation k e) → (mediatedBy k e))
      → (∀ (k : K), (religiousOrEthical k) → (conscious k) → (immediate k) → (immediate k) ∧ (∃ (e
      : E), (requiresFormation k e) ∧ (mediatedBy k e))) := by
  intro K E religiousOrEthical conscious immediate requiresFormation mediatedBy education mediation k religious known direct
  obtain ⟨e,needed⟩ := education k religious known
  exact ⟨direct,e,needed,mediation k e needed⟩

/-- §§64, 69–70, GW 20, 104–106, 110–111. The two premises identifying the other term are
specific to this unity. The argument in §70 concerns the relation between the determinations
inside what is described as immediate knowledge. -/
theorem theIdeaAndBeingThroughOneAnother :
    ∀ (D : Type) (trueInUnity trueAlone : D → Prop) (needsOther mediatedThrough : D → D → Prop)
      (idea being : D), (trueInUnity idea) → (trueInUnity being) → ¬trueAlone idea → ¬trueAlone
      being → ((trueInUnity idea) → ¬trueAlone idea → (needsOther idea being)) → ((trueInUnity
      being) → ¬trueAlone being → (needsOther being idea)) → (∀ (x y : D), (needsOther x y) →
      (mediatedThrough x y)) → (mediatedThrough idea being) ∧ (mediatedThrough being idea) := by
  intro D trueInUnity trueAlone needsOther mediatedThrough idea being thought actual thoughtAlone beingAlone dependsI dependsB mediation
  exact ⟨mediation idea being (dependsI thought thoughtAlone),mediation being idea (dependsB actual beingAlone)⟩

/-- §71, GW 20, 111–113. The remark distinguishes agreement as a fact from comprehending why a
content is necessary. The antecedent grants universal agreement without taking Hegel's
historical examples as evidence for it. -/
theorem consensusAndNecessity :
    ∀ (P C : Type) (finds : P → C → Prop) (agreement presumption separatesContingent
      knowsNecessary : C → Prop), (∀ (c : C), (∀ (p : P), (finds p c)) → (agreement c)) → (∀ (c :
      C), (agreement c) → (presumption c)) → (∀ (c : C), (knowsNecessary c) → (separatesContingent
      c)) → (∀ (c : C), (∀ (p : P), (finds p c)) → ¬separatesContingent c → (presumption c) ∧
      ¬knowsNecessary c) := by
  intro P C finds agreement presumption separatesContingent knowsNecessary common weight reflection c all omitted
  exact ⟨weight c (common c all),fun h => omitted (reflection c h)⟩

/-- §§73–74, GW 20, 113–114. The exclusion of mediation is a condition of the restricted
position described in §73. Section 74 brings mediation into the content of knowledge of God as
spirit. -/
theorem knowingGodAsSpirit :
    ∀ (K : Type) (knowsAsSpirit knowsSelfMediation includesMediation knowsOnlyThatGodIs : K →
      Prop), (∀ (k : K), (knowsAsSpirit k) → (knowsSelfMediation k)) → (∀ (k : K),
      (knowsSelfMediation k) → (includesMediation k)) → (∀ (k : K), (knowsOnlyThatGodIs k) →
      ¬includesMediation k) → (∀ (k : K), (knowsAsSpirit k) → (includesMediation k)) ∧ (∀ (k : K),
      (knowsOnlyThatGodIs k) → ¬knowsAsSpirit k) := by
  intro K knowsAsSpirit knowsSelfMediation includesMediation knowsOnlyThatGodIs spirit content bare
  have needed := fun k h => content k (spirit k h)
  exact ⟨needed,fun k only h => bare k only (needed k h)⟩

/-- §§74–75, GW 20, 114–115. The transition to self-mediation requires the further premise taken
from the close of §74. This is the sense in which Hegel can speak of mediation cancelling itself
in §75. -/
theorem mediationThatSublatesItself :
    ∀ (C : Type) (trueContent finite mediatedByAnother selfMediating immediateSelfRelation : C →
      Prop), (∀ (c : C), (trueContent c) → ¬finite c) → (∀ (c : C), (mediatedByAnother c) →
      (finite c)) → (∀ (c : C), (trueContent c) → ¬mediatedByAnother c → (selfMediating c)) → (∀
      (c : C), (selfMediating c) → (immediateSelfRelation c)) → (∀ (c : C), (trueContent c) →
      ¬mediatedByAnother c ∧ (selfMediating c) ∧ (immediateSelfRelation c)) := by
  intro C trueContent finite mediatedByAnother selfMediating immediateSelfRelation infinite external inner immediate c truth
  have no : ¬mediatedByAnother c := fun h => infinite c truth (external c h)
  have self := inner c truth no
  exact ⟨no,self,immediate c self⟩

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

/-- §76, GW 20, 115–116. In §76 Hegel describes external things as transient and the existence
attributed to them as separable from their essence. The condition on necessary existence draws
on the preceding point about inseparability. -/
theorem theContingentExistenceOfExternalThings :
    ∀ (X : Type) (externalThing contingentExistence separableFromConcept necessaryExistence : X →
      Prop), (∀ (x : X), (externalThing x) → (contingentExistence x)) → (∀ (x : X),
      (contingentExistence x) → (separableFromConcept x)) → (∀ (x : X), (necessaryExistence x) →
      ¬separableFromConcept x) → (∀ (x : X), (externalThing x) → (contingentExistence x) ∧
      (separableFromConcept x) ∧ ¬necessaryExistence x) := by
  intro X externalThing contingentExistence separableFromConcept necessaryExistence transient contingent necessary x thing
  have chance := transient x thing
  have apart := contingent x chance
  exact ⟨chance,apart,fun h => necessary x h apart⟩

/-- §§76–77, GW 20, 115–117. The last two premises spell out the restriction Hegel reports in
§77, point 1. The limitation concerns knowledge of God. The second point expressly allows
ordinary scientific knowledge of finite things to continue. -/
theorem fromImmediateBeginningToFurtherKnowledge :
    ∀ (P S : Type) (startsFrom developsBeyond remainsAt : P → S → Prop)
      (restrictsMediationToFinite : P → Prop) (cartesian modern : P) (start : S), (startsFrom
      cartesian start) → (startsFrom modern start) → (developsBeyond cartesian start) →
      (restrictsMediationToFinite modern) → (∀ (p : P), (startsFrom p start) →
      (restrictsMediationToFinite p) → (remainsAt p start)) → (∀ (p : P), (remainsAt p start) →
      ¬developsBeyond p start) → (startsFrom cartesian start) ∧ (startsFrom modern start) ∧
      (developsBeyond cartesian start) ∧ (remainsAt modern start) ∧ ¬developsBeyond modern start := by
  intro P S startsFrom developsBeyond remainsAt restrictsMediationToFinite cartesian modern start a b further restriction require stay
  have modernRemains := require modern b restriction
  exact ⟨a,b,further,modernRemains,stay modern modernRemains⟩

/-- §77, GW 20, 116–117. The clause that this standpoint knows no other method is explicit in
§77. It is needed to move from the rejection of a particular method to the rejection of all
methods in that domain. -/
theorem theOnlyMethodKnown :
    ∀ (M : Type) (known usedForFinite admittedForInfinite : M → Prop) (ordinary : M),
      (usedForFinite ordinary) → ¬admittedForInfinite ordinary → (∀ (m : M), (admittedForInfinite
      m) → (known m)) → (∀ (m : M), (known m) → m = ordinary) → (∃ (m : M), (usedForFinite m)) ∧
      ¬(∃ (m : M), (admittedForInfinite m)) := by
  intro M known usedForFinite admittedForInfinite ordinary finite refuse knownIfAdmitted only
  refine ⟨⟨ordinary,finite⟩,?_⟩
  rintro ⟨m,suitable⟩
  exact refuse ((only m (knownIfAdmitted m suitable)) ▸ suitable)

/-- §§65, 78, GW 20, 106–107, 117–118. Hegel names the specific presupposition first and then
extends the requirement to presuppositions drawn from representation or thought. Setting it
aside here concerns its status at the entrance to science. -/
theorem settingAsideThePresupposedOpposition :
    ∀ (P : Type) (assumption mustBeExamined settledAtEntry setAside : P → Prop) (incompatibility :
      P), (assumption incompatibility) → (∀ (p : P), (assumption p) → (mustBeExamined p)) → (∀ (p
      : P), (mustBeExamined p) → ¬settledAtEntry p) → (∀ (p : P), (assumption p) → ¬settledAtEntry
      p → (setAside p)) → (mustBeExamined incompatibility) ∧ ¬settledAtEntry incompatibility ∧
      (setAside incompatibility) := by
  intro P assumption mustBeExamined settledAtEntry setAside incompatibility given examine openAtStart withhold
  have need := examine incompatibility given
  have start := openAtStart incompatibility need
  exact ⟨need,start,withhold incompatibility given start⟩

/-- §78, GW 20, 117–118. Hegel locates the freedom to abstract from everything in this resolve.
His example is the asserted incompatibility of an independent immediacy with an equally
independent mediation. -/
theorem settingAsideAssumptionsAtEntry :
    ∀ (D : Type) (assumed mustExamine setAside heldAsSettled : D → Prop) (resolvesToThinkPurely :
      Prop), (∀ (d : D), (assumed d) → (mustExamine d)) → (resolvesToThinkPurely → (∀ (d : D),
      (assumed d) → (setAside d))) → (∀ (d : D), (setAside d) → ¬heldAsSettled d) →
      resolvesToThinkPurely → (∀ (d : D), (assumed d) → (mustExamine d) ∧ ¬heldAsSettled d) := by
  intro D assumed mustExamine setAside heldAsSettled resolvesToThinkPurely pending freedom suspend resolve d h
  exact ⟨pending d h,suspend d (freedom resolve d h)⟩

/-- §§80–81, GW 20, 118–119. The decisive premise is Hegel's account of limitedness as the
negation belonging to the determination itself. The form of opposition and the particular
transition have to emerge in each sphere. -/
theorem theLimitAsTheDeterminationsOwnNegation :
    ∀ (D : Type) (finite limited selfNegating : D → Prop) (passesInto opposed : D → D → Prop), (∀
      (d : D), (finite d) → (limited d)) → (∀ (d : D), (limited d) → (selfNegating d)) → (∀ (d :
      D), (selfNegating d) → (∃ (e : D), (opposed d e) ∧ (passesInto d e))) → (∀ (d : D), (finite
      d) → (selfNegating d) ∧ (∃ (e : D), (opposed d e) ∧ (passesInto d e))) := by
  intro D finite limited selfNegating passesInto opposed limits negation transition d f
  have own := negation d (limits d f)
  exact ⟨own,transition d own⟩

/-- §§79–83, GW 20, 118–120. The division in §83 concerns thought as immediate, reflected and
mediated, and returned into itself. The claim that every logical reality has all three sides is
the anticipatory statement in §79. -/
theorem theMomentsAcrossTheDivisions :
    ∀ (C : Type) (immediate mediated returned logical understanding dialectical speculative : C →
      Prop), (∀ (c : C), (immediate c) ∨ (mediated c) ∨ (returned c) → (logical c)) → (∀ (c : C),
      (logical c) → (understanding c) ∧ (dialectical c) ∧ (speculative c)) → (∀ (sphere : C →
      Prop), (∀ (c : C), (sphere c) → (immediate c) ∨ (mediated c) ∨ (returned c)) → (∃ (c : C),
      (sphere c)) → (∃ (c : C), (sphere c) ∧ (understanding c) ∧ (dialectical c) ∧ (speculative
      c))) := by
  intro C immediate mediated returned logical understanding dialectical speculative division moments sphere part inhabited
  obtain ⟨c,inside⟩ := inhabited
  exact ⟨c,inside,moments c (division c (part c inside))⟩

/-- §§81–82, GW 20, 119–120. The retention premise articulates the force of result in §82. The
determination is retained in its negation. Its original claim to hold independently is not
reinstated. -/
theorem whatRemainsInDeterminateNegation :
    ∀ (R D : Type) (result emptyNothing hasContent : R → Prop) (negates contains : R → D → Prop),
      (∀ (r : R), (result r) → (∃ (d : D), (negates r d))) → (∀ (r : R) (d : D), (result r) →
      (negates r d) → (contains r d)) → (∀ (r : R) (d : D), (contains r d) → (hasContent r)) → (∀
      (r : R), (emptyNothing r) → ¬hasContent r) → (∀ (r : R), (result r) → (∃ (d : D), (negates r
      d) ∧ (contains r d)) ∧ (hasContent r) ∧ ¬emptyNothing r) := by
  intro R D result emptyNothing hasContent negates contains determined retained content empty r h
  obtain ⟨d,negative⟩ := determined r h
  have present := retained r d h negative
  have positive := content r d present
  exact ⟨⟨d,negative,present⟩,positive,fun e => empty r e positive⟩

/-- §§79–82, GW 20, 118–120. The predicates concern ways of grasping the result. The skeptical
treatment abstracts from its content. The result itself remains determinate in the account of
§82. -/
theorem isolatingTheDialecticalMoment :
    ∀ (R : Type) (isolatedDialectic merelyNegativeReading acknowledgesContent positiveResult : R →
      Prop), (∀ (r : R), (isolatedDialectic r) → (merelyNegativeReading r)) → (∀ (r : R),
      (merelyNegativeReading r) → ¬acknowledgesContent r) → (∀ (r : R), (positiveResult r) →
      (acknowledgesContent r)) → (∀ (r : R), (isolatedDialectic r) → ¬positiveResult r) ∧ (∀ (r :
      R), (positiveResult r) → ¬isolatedDialectic r) := by
  intro R isolatedDialectic merelyNegativeReading acknowledgesContent positiveResult skeptical abstracted recognizes
  have excludes := fun r h p => abstracted r (skeptical r h) (recognizes r p)
  exact ⟨excludes,fun r p h => excludes r h p⟩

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

/-- §§81, 84, GW 20, 119, 121. This combines the general characterization in §81 with the
specific form taken by difference in being. Reciprocal otherness does not require the transition
itself to reverse. -/
theorem theFormOfFurtherDeterminationInBeing :
    ∀ (D : Type) (inBeing : D → Prop) (unfoldsInto opposed other passesInto : D → D → Prop), (∀ (d
      e : D), (unfoldsInto d e) → (opposed d e) ∧ (passesInto d e)) → (∀ (d e : D), (inBeing d) →
      (inBeing e) → (opposed d e) → (other d e) ∧ (other e d)) → (∀ (d e : D), (inBeing d) →
      (inBeing e) → (unfoldsInto d e) → (passesInto d e) ∧ (other d e) ∧ (other e d)) := by
  intro D inBeing unfoldsInto opposed other passesInto dialectic difference d e hd he step
  obtain ⟨op,moves⟩ := dialectic d e step
  exact ⟨moves,difference d e hd he op⟩

/-- §84, GW 20, 121. The same advance is taken in both respects. The conditional on totality
follows the last sentence of §84, anticipating the transition in §§110–111. -/
theorem oneAdvanceDevelopsTheConceptAndDeepensBeing :
    ∀ (S : Type) (advanceInBeing explicitConcept unfoldsConcept deepensBeing totality
      immediacySublated : S → Prop), (∀ (s : S), (advanceInBeing s) → (explicitConcept s) ∧
      (deepensBeing s)) → (∀ (s : S), (explicitConcept s) → (unfoldsConcept s)) → (∀ (s : S),
      (unfoldsConcept s) → (totality s) → (immediacySublated s)) → (∀ (s : S), (advanceInBeing s)
      → (unfoldsConcept s) ∧ (deepensBeing s) ∧ ((totality s) → (immediacySublated s))) := by
  intro S advanceInBeing explicitConcept unfoldsConcept deepensBeing totality immediacySublated advance unfold culmination s h
  obtain ⟨explicit,deep⟩ := advance s h
  have u := unfold s explicit
  exact ⟨u,deep,culmination s u⟩

/-- §85, GW 20, 121–122. This reads Hegel's explanation of the third determination together with
the initial simplicity of the first. The predicates for positions concern the moments of a
logical sphere described in §85. -/
theorem theReturnToSimpleSelfRelation :
    ∀ (D : Type) (first second third simpleRelation returnsFromDifference sphereInDifference
      definesAbsolute definesFinite : D → Prop), (∀ (d : D), (first d) → (simpleRelation d)) → (∀
      (d : D), (third d) → (returnsFromDifference d)) → (∀ (d : D), (returnsFromDifference d) →
      (simpleRelation d)) → (∀ (d : D), (second d) → (sphereInDifference d)) → (∀ (d : D),
      (simpleRelation d) → (definesAbsolute d)) → (∀ (d : D), (sphereInDifference d) →
      (definesFinite d)) → (∀ (d : D), (first d) ∨ (third d) → (definesAbsolute d)) ∧ (∀ (d : D),
      (second d) → (definesFinite d)) := by
  intro D first second third simpleRelation returnsFromDifference sphereInDifference definesAbsolute definesFinite begins back simple difference absolute finite
  refine ⟨?_,fun d h => finite d (difference d h)⟩
  intro d h
  exact absolute d (h.elim (begins d) (fun endStep => simple d (back d endStep)))

/-- §§31, 85, GW 20, 71–72, 121–122. The premise on contributions explicates the restricted
treatment of the metaphysical definition in §85. It would need reconsideration for a judgment
whose subject is already determined. -/
theorem thePredicateExpressesTheMetaphysicalDefinition :
    ∀ (S P D : Type) (subjectContributes : S → D → Prop) (predicateExpresses : P → D → Prop)
      (judgmentExpresses : S → P → D → Prop) (indeterminate : S → Prop), (∀ (s : S) (p : P) (d :
      D), (judgmentExpresses s p d) ↔ (subjectContributes s d) ∨ (predicateExpresses p d)) → (∀ (s
      : S), (indeterminate s) → (∀ (d : D), ¬subjectContributes s d)) → (∀ (s : S), (indeterminate
      s) → (∀ (p : P) (d : D), (judgmentExpresses s p d) ↔ (predicateExpresses p d))) := by
  intro S P D subjectContributes predicateExpresses judgmentExpresses indeterminate content bare s h p d
  apply (content s p d).trans
  exact ⟨fun alternatives => alternatives.elim (fun first => (bare s h d first).elim) id, Or.inr⟩

/-- §86, GW 20, 122–123. The alternatives are the readings of I = I and intellectual intuition
considered in the remark. Treating them solely as immediate reduces them to being by an explicit
premise from §86. -/
theorem whyMediatedFormsPresupposeABeginning :
    ∀ (F : Type) (mediated firstBeginning takenImmediately pureBeing : F → Prop) (presupposes : F
      → F → Prop), (∀ (f : F), (mediated f) → (∃ (a : F), (presupposes f a))) → (∀ (f : F),
      (firstBeginning f) → (∀ (a : F), ¬presupposes f a)) → (∀ (f : F), (takenImmediately f) →
      (pureBeing f)) → (∀ (f : F), (mediated f) → ¬firstBeginning f) ∧ (∀ (f : F), ((mediated f) ∨
      (takenImmediately f)) → (firstBeginning f) → (pureBeing f)) := by
  intro F mediated firstBeginning takenImmediately pureBeing presupposes prior first immediate
  have excludes : ∀ f, mediated f → ¬firstBeginning f := by
    intro f m start
    obtain ⟨a,assumed⟩ := prior f m
    exact first f start a assumed
  exact ⟨excludes,fun f alternatives start => alternatives.elim (fun m => (excludes f m start).elim) (immediate f)⟩

/-- §§86–87, GW 20, 122–124. The remark describes both as attempts to find a fixed determination
of being against nothing. Determinability itself is already more specific than sheer
indeterminacy. -/
theorem fixingBeingChangesTheBeginning :
    ∀ (X D : Type) (constantInChange determinableMatter firstBeing : X → Prop) (further : X → D →
      Prop), (∀ (x : X), (constantInChange x) → (∃ (d : D), (further x d))) → (∀ (x : X),
      (determinableMatter x) → (∃ (d : D), (further x d))) → (∀ (x : X), (firstBeing x) → (∀ (d :
      D), ¬further x d)) → (∀ (x : X), (constantInChange x) ∨ (determinableMatter x) → ¬firstBeing
      x) := by
  intro X D constantInChange determinableMatter firstBeing further abiding matter pure x h beginning
  obtain ⟨d,more⟩ := h.elim (abiding x) (matter x)
  exact pure x beginning d more

/-- §§87–88, GW 20, 123–124. The two applications to a single determination represent the
analytical move described at the start of §88. The equivalence concerns the respects specified
here. Difference and becoming remain to be expressed. -/
theorem pureAbstractionAsImmediateNegativity :
    ∀ (D : Type) (being abstraction absoluteNegative immediate selfEqual nothing : D → Prop), (∀
      (d : D), (being d) → (abstraction d) ∧ (immediate d)) → (∀ (d : D), (abstraction d) →
      (absoluteNegative d)) → (∀ (d : D), (absoluteNegative d) → (immediate d) → (nothing d)) → (∀
      (d : D), (nothing d) → (immediate d) ∧ (selfEqual d)) → (∀ (d : D), (immediate d) →
      (selfEqual d) → (being d)) → (∀ (d : D), (being d) ↔ (nothing d)) := by
  intro D being abstraction absoluteNegative immediate selfEqual nothing pure negative forward equal backward d
  constructor
  · intro b
    obtain ⟨ab,i⟩ := pure d b
    exact forward d (negative d ab) i
  · intro n
    obtain ⟨i,s⟩ := equal d n
    exact backward d i s

/-- §§87–88, GW 20, 123–125. Opposition is Hegel's explicit second claim in §88, remark 1. The
class of determinations is restricted to those available in the immediate beginning. A further
concrete difference changes the subject. -/
theorem anUnexpressedDifferenceAtTheBeginning :
    ∀ (P : Type) (marksBeing marksNothing expressesDifference : P → Prop) (opposed : Prop),
      opposed → (∀ (p : P), (marksBeing p) ↔ (marksNothing p)) → (∀ (p : P), (expressesDifference
      p) → ((marksBeing p) ∧ ¬marksNothing p) ∨ ((marksNothing p) ∧ ¬marksBeing p)) → opposed ∧
      ¬(∃ (p : P), (expressesDifference p)) := by
  intro P marksBeing marksNothing expressesDifference opposed contrast shared distinguishes
  refine ⟨contrast,?_⟩
  rintro ⟨p,h⟩
  rcases distinguishes p h with ⟨b,n⟩ | ⟨n,b⟩
  · exact n ((shared p).mp b)
  · exact b ((shared p).mpr n)

/-- §88, GW 20, 125–126. The formula treats the first class of examples in §88, remark 2. The
second concerns ends and ideas essential in themselves, for which bare being and nonbeing are
inadequate. -/
theorem thePresupposedEndsOfAConcreteContent :
    ∀ (O E : Type) (useMatters purelyAbstract : O → Prop) (dependsOn : O → E → Prop) (presupposed
      : E → Prop), (∀ (o : O), (useMatters o) → (∃ (e : E), (dependsOn o e) ∧ (presupposed e))) →
      (∀ (o : O), (purelyAbstract o) → (∀ (e : E), (presupposed e) → ¬dependsOn o e)) → (∀ (o :
      O), (useMatters o) → ¬purelyAbstract o) ∧ (∀ (o : O), (∀ (e : E), (dependsOn o e) →
      ¬presupposed e) → ¬useMatters o) := by
  intro O E useMatters purelyAbstract dependsOn presupposed purpose abstractly
  constructor
  · intro o matters pure
    obtain ⟨e,depends,valid⟩ := purpose o matters
    exact abstractly o pure e valid depends
  · intro o none matters
    obtain ⟨e,depends,valid⟩ := purpose o matters
    exact none e depends valid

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

/-- §§87–88, GW 20, 123, 125–126. For §88 this concerns the same determination in being and
nothing. The premise gives Hegel's requirement on a necessary exposition. It supplies no
converse from mere inclusion to a necessary step. -/
theorem puttingWhatTheConceptContains :
    ∀ (C D : Type) (contains makesExplicit : C → D → Prop) (necessaryStep : C → C → Prop), (∀ (c e
      : C) (d : D), (necessaryStep c e) → (makesExplicit e d) → (contains c d)) → (∀ (a b r : C),
      (necessaryStep a r) → (necessaryStep b r) → (∀ (d : D), (makesExplicit r d) → (contains a d)
      ∧ (contains b d))) ∧ (∀ (a r : C), (∃ (d : D), (makesExplicit r d) ∧ ¬contains a d) →
      ¬necessaryStep a r) := by
  intro C D contains makesExplicit necessaryStep analysis
  refine ⟨fun a b r left right d h => ⟨analysis a r d left h,analysis b r d right h⟩,?_⟩
  rintro a r ⟨d,h,new⟩ step
  exact new (analysis a r d step h)

/-- §88, GW 20, 126–127. The objection is quoted in the third remark on §88. Hegel explains the
report by a failure to recognize an example in a representation one already possesses. -/
theorem beingAndNothingInTheRepresentationOfBecoming :
    ∀ (P : Type) (possessed becoming containsBeing containsNothing undivided presentsUnity : P →
      Prop), (∃ (p : P), (possessed p) ∧ (becoming p)) → (∀ (p : P), (becoming p) → (containsBeing
      p) ∧ (containsNothing p) ∧ (undivided p)) → (∀ (p : P), (containsBeing p) → (containsNothing
      p) → (undivided p) → (presentsUnity p)) → (∃ (p : P), (possessed p) ∧ (presentsUnity p)) ∧
      ¬(∀ (p : P), (possessed p) → ¬presentsUnity p) := by
  intro P possessed becoming containsBeing containsNothing undivided presentsUnity familiar analysis unity
  obtain ⟨p,haveIt,b⟩ := familiar
  obtain ⟨being,nothing,together⟩ := analysis p b
  have u := unity p being nothing together
  exact ⟨⟨p,haveIt,u⟩,fun lacks => lacks p haveIt u⟩

/-- §88, GW 20, 127. The two predicates on being keep the qualifications already and not yet
apart. The relation to the further course is the extra feature that the word beginning
expresses. -/
theorem beginningAlreadyContainsBeing :
    ∀ (B X : Type) (begins alreadyContainsBeing fullyThere merelyNothingOf pointsBeyond : B → X →
      Prop), (∀ (b : B) (x : X), (begins b x) → ¬fullyThere b x ∧ (alreadyContainsBeing b x) ∧
      (pointsBeyond b x)) → (∀ (b : B) (x : X), (merelyNothingOf b x) → ¬alreadyContainsBeing b x)
      → (∀ (b : B) (x : X), (begins b x) → ¬((fullyThere b x) ∨ (merelyNothingOf b x)) ∧
      (alreadyContainsBeing b x) ∧ (pointsBeyond b x)) := by
  intro B X begins alreadyContainsBeing fullyThere merelyNothingOf pointsBeyond opening empty b x h
  obtain ⟨notYet,already,next⟩ := opening b x h
  exact ⟨fun either => either.elim notYet (fun none => empty b x none already),already,next⟩

/-- §88, GW 20, 127–128. The criterion concerns the expression of this speculative result in
§88, remark 4. Hegel notes that difference is implied even in the sentence of identity. What is
missing there is its explicit acknowledgment. -/
theorem theExpressionBecoming :
    ∀ (E : Type) (expressesUnity expressesDifference unrest adequate : E → Prop) (sameness
      becoming : E), (expressesUnity sameness) → ¬expressesDifference sameness → (expressesUnity
      becoming) → (unrest becoming) → (∀ (e : E), (unrest e) → (expressesDifference e)) → (∀ (e :
      E), (adequate e) ↔ (expressesUnity e) ∧ (expressesDifference e)) → ¬adequate sameness ∧
      (adequate becoming) ∧ ¬(∀ (e : E), (expressesUnity e) → (adequate e)) := by
  intro E expressesUnity expressesDifference unrest adequate sameness becoming same missing one motion distinction criterion
  have lacks := fun h => missing (((criterion sameness).mp h).2)
  exact ⟨lacks,(criterion becoming).mpr ⟨one,distinction becoming motion⟩,fun enough => lacks (enough sameness same)⟩

/-- §88, GW 20, 128. Remark 5 varies the placement of only. The formula distinguishes the
directions of these claims and tests their effect on the two transitions without reducing
becoming to a truth table. -/
theorem theTwoDirectionsExcludedByPersistence :
    ∀ (X : Type) (isSomething isNothing : X → Prop) (becomes : X → X → Prop), (∀ (x : X),
      (isNothing x) → ¬isSomething x) → ((∀ (x y : X), (becomes x y) → (isNothing x) → (isNothing
      y)) ∨ (∀ (x y : X), (becomes x y) → (isSomething y) → (isSomething x))) → (∀ (x y : X),
      (becomes x y) → (isSomething x) → (isSomething y)) → (∀ (x y : X), (becomes x y) →
      ¬(((isNothing x) ∧ (isSomething y)) ∨ ((isSomething x) ∧ (isNothing y)))) := by
  intro X isSomething isNothing becomes excludes origin persists x y h
  rintro (⟨nothing,something⟩ | ⟨something,nothing⟩)
  · rcases origin with nothingFromNothing | somethingOnlyFromSomething
    · exact excludes y (nothingFromNothing x y h nothing) something
    · exact excludes x nothing (somethingOnlyFromSomething x y h something)
  · exact excludes y nothing (persists x y h something)

/-- §§82, 88–89, GW 20, 120, 124, 128–129. Negating refers to the loss of their immediacy.
Containment refers to their status as moments. The argument applies §82 as §89 directs, leaving
the form of being taken by the result to the next step. -/
theorem whatBecomingLeavesInDeterminateBeing :
    ∀ (R D : Type) (result emptyNothing hasContent : R → Prop) (negates contains : R → D → Prop)
      (being nothing : D) (determinate : R), (∀ (r : R), (result r) → (∃ (d : D), (negates r d)))
      → (∀ (r : R) (d : D), (result r) → (negates r d) → (contains r d)) → (∀ (r : R) (d : D),
      (contains r d) → (hasContent r)) → (∀ (r : R), (emptyNothing r) → ¬hasContent r) → (result
      determinate) → (negates determinate being) → (negates determinate nothing) → (contains
      determinate being) ∧ (contains determinate nothing) ∧ ¬emptyNothing determinate := by
  intro R D result emptyNothing hasContent negates contains being nothing determinate specific retains content empty h b n
  have conclusion := LogicEntry.whatRemainsInDeterminateNegation R D result emptyNothing hasContent negates contains specific retains content empty determinate h
  exact ⟨retains determinate being h b,retains determinate nothing h n,conclusion.2.2⟩

/-- §§90–92, GW 20, 129–130. The predicates concern the negation as a form of determinate being
in §91. Being-for-another here is distinct from the moment of being-in-itself. -/
theorem othernessBelongsToTheQuality :
    ∀ (X D : Type) (quality negativeMoment otherness ownDetermination : X → D → Prop) (forAnother
      : X → Prop), (∀ (x : X) (q : D), (quality x q) → (∃ (d : D), (negativeMoment x d) ∧
      (ownDetermination x d))) → (∀ (x : X) (d : D), (negativeMoment x d) → (otherness x d)) → (∀
      (x : X) (d : D), (otherness x d) → (ownDetermination x d) → (forAnother x)) → (∀ (x : X) (q
      : D), (quality x q) → (forAnother x) ∧ (∃ (d : D), (negativeMoment x d) ∧ (otherness x d) ∧
      (ownDetermination x d))) := by
  intro X D quality negativeMoment otherness ownDetermination forAnother included determinate relation x q h
  obtain ⟨d,neg,own⟩ := included x q h
  have other := determinate x d neg
  exact ⟨relation x d other own,d,neg,other,own⟩

/-- §§92–93, GW 20, 130. The premise relating the limit to quality reads determinacy as negation
in §92. The transition from having otherness as a moment to being alterable is a substantive
step in Hegel's text. -/
theorem finitudeAndChangeBelongToSomething :
    ∀ (X D : Type) (something finite alterable : X → Prop) (quality ownLimit ownOtherness : X → D
      → Prop), (∀ (x : X), (something x) → (∃ (d : D), (quality x d))) → (∀ (x : X) (d : D),
      (quality x d) → (ownLimit x d)) → (∀ (x : X) (d : D), (ownLimit x d) → (finite x) ∧
      (ownOtherness x d)) → (∀ (x : X) (d : D), (ownOtherness x d) → (alterable x)) → (∀ (x : X),
      (something x) → (finite x) ∧ (alterable x) ∧ (∃ (d : D), (quality x d) ∧ (ownLimit x d) ∧
      (ownOtherness x d))) := by
  intro X D something finite alterable quality ownLimit ownOtherness has bound limited change x h
  obtain ⟨d,q⟩ := has x h
  have limit := bound x d q
  obtain ⟨f,o⟩ := limited x d limit
  exact ⟨f,change x d o,d,q,limit,o⟩

variable {X : Type}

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

/-- §§93–95, GW 20, 130–133. Hegel restricts the comparison to this single determination. The
self-relation he identifies concerns being an other in the transition. The formula does not
identify the two individuals. -/
theorem otherToOneAnotherInThePassage :
    ∀ (X : Type) (passesInto otherTo : X → X → Prop) (other : X → Prop), (∀ (x y : X), (passesInto
      x y) → (otherTo y x)) → (∀ (x y : X), (otherTo x y) → (otherTo y x)) → (∀ (x : X), (other x)
      ↔ (∃ (y : X), (otherTo x y))) → (∀ (x y : X), (passesInto x y) → (otherTo x y) ∧ (otherTo y
      x) ∧ (other x) ∧ (other y)) := by
  intro X passesInto otherTo other passage reciprocal account x y h
  have right := passage x y h
  have left := reciprocal y x right
  exact ⟨left,right,(account x).mpr ⟨y,left⟩,(account y).mpr ⟨x,right⟩⟩

/-- §95, GW 20, 131–133. Beside designates the relation of mutually exclusive and independently
subsisting particulars in the dualism criticized by Hegel. Infinite denotes what would actually
meet the demand of infinity. -/
theorem theInfiniteBesideTheFiniteIsLimited :
    ∀ (X : Type) (finite infinite : X → Prop) (beside bounds : X → X → Prop), (∀ (x y : X),
      (beside x y) → (bounds y x)) → (∀ (x y : X), (bounds y x) → (finite x)) → (∀ (x : X),
      (infinite x) → ¬finite x) → (∀ (x y : X), (beside x y) → (finite x) ∧ ¬infinite x) ∧ (∀ (x :
      X), (infinite x) → ¬(∃ (y : X), (finite y) ∧ (beside x y))) := by
  intro X finite infinite beside bounds particular limited unlimited
  have constrained := fun x y h => limited x y (particular x y h)
  refine ⟨fun x y h => ⟨constrained x y h,fun i => unlimited x i (constrained x y h)⟩,?_⟩
  rintro x i ⟨y,_,h⟩
  exact unlimited x i (constrained x y h)

/-- §95, GW 20, 131–133. The premise on affirmation takes Hegel's account of the negation of
negation as the ground for self-maintenance. The chemical example illustrates loss on both
sides. Its scope is limited accordingly. -/
theorem whatIsSublatedInTrueInfinity :
    ∀ (X : Type) (oneSided maintainsItself losesIndependence affirmative : X → Prop) (finite
      trueInfinite : X), (oneSided finite) → (affirmative trueInfinite) → (∀ (x : X), (oneSided x)
      → (losesIndependence x)) → (∀ (x : X), (affirmative x) → (maintainsItself x)) → (∀ (x : X),
      (maintainsItself x) → ¬losesIndependence x) → (losesIndependence finite) ∧ (maintainsItself
      trueInfinite) ∧ ¬oneSided trueInfinite ∧ ¬((losesIndependence finite) ∧ (losesIndependence
      trueInfinite)) := by
  intro X oneSided maintainsItself losesIndependence affirmative finite trueInfinite limited positive sublated self stable
  have remains := self trueInfinite positive
  have intact := stable trueInfinite remains
  exact ⟨sublated finite limited,remains,fun h => intact (sublated trueInfinite h),fun h => intact h.2⟩

end PhilosophyLean.HegelEncyclopedia.DeterminateBeing

namespace PhilosophyLean.HegelEncyclopedia.QualityAndQuantity

/-- §§96–97, GW 20, 133–134. The production of plurality is contained in the second premise.
Hegel distinguishes this positing from the subsequent mutual exclusion of ones already there. -/
theorem repulsionPositsManyOnes :
    ∀ (X : Type) (one selfDifferentiating : X → Prop) (repels excludes : X → X → Prop), (∀ (x :
      X), (one x) → (selfDifferentiating x)) → (∀ (x : X), (selfDifferentiating x) → (∃ (y : X),
      (one y) ∧ x ≠ y ∧ (repels x y))) → (∀ (x y : X), (one x) → (one y) → (repels x y) →
      (excludes x y) ∧ (excludes y x)) → (∀ (x : X), (one x) → (∃ (y : X), (one y) ∧ x ≠ y ∧
      (excludes x y) ∧ (excludes y x))) := by
  intro X one selfDifferentiating repels excludes negative posits together x h
  obtain ⟨y,hy,diff,r⟩ := posits x (negative x h)
  exact ⟨y,hy,diff,together x y h hy r⟩

/-- §§97–98, GW 20, 134–135. The move from equal determination to self-relation belongs to the
argument of §98. Attraction and repulsion here are logical determinations. The remark later
considers atomistic accounts in physics and politics. -/
theorem attractionWithinRepulsion :
    ∀ (X : Type) (one relatedToItself attraction : X → Prop) (repels relates : X → X → Prop), (∀
      (x y : X), (repels x y) → (relates x y)) → (∀ (x y : X), (one x) → (one y) → (relates x y) →
      (relatedToItself x)) → (∀ (x : X), (relatedToItself x) → (attraction x)) → (∀ (x : X), (one
      x) → (∃ (y : X), (one y) ∧ (repels x y)) → (relatedToItself x) ∧ (attraction x)) := by
  intro X one relatedToItself attraction repels relates negative same attracts x h other
  obtain ⟨y,hy,r⟩ := other
  have self := same x y h hy (negative x y r)
  exact ⟨self,attracts x self⟩

/-- §§98–99, GW 20, 134–136. The predicate is restricted to increase or decrease indifferent to
the quality. The house and the color red in §99 illustrate this possibility. Measure in §108
introduces its qualification. -/
theorem quantityLeavesTheQualityIntact :
    ∀ (X Q M : Type) (quality : X → Q) (magnitude : X → M) (quantitativeChange : X → X → Prop), (∀
      (x y : X), (quantitativeChange x y) → (quality x) = (quality y) ∧ (magnitude x) ≠ (magnitude
      y)) → (∀ (x y : X), (quantitativeChange x y) → (∃ (q : Q), (quality x) = q ∧ (quality y) = q
      ∧ (∃ (m n : M), (magnitude x) = m ∧ (magnitude y) = n ∧ m ≠ n))) ∧ (∀ (x y : X), (quality x)
      ≠ (quality y) → ¬quantitativeChange x y) := by
  intro X Q M quality magnitude quantitativeChange indifferent
  constructor
  · intro x y h
    obtain ⟨same,diff⟩ := indifferent x y h
    exact ⟨quality x,rfl,same.symm,magnitude x,magnitude y,rfl,rfl,diff⟩
  · exact fun x y diff h => diff (indifferent x y h).1

/-- §102. 以自然数表示共同单位，把同一单位重复相加。 -/
def count : List Nat → Nat
  | [] => 0
  | x :: xs => x + count xs
theorem equalBlocks (n u : Nat) : count (List.replicate n u) = n*u := by
  induction n with
  | zero => exact (Nat.zero_mul u).symm
  | succ n ih =>
    change u + count (List.replicate n u) = (n+1)*u
    rw [ih,Nat.succ_mul,Nat.add_comm]

/-- §100, GW 20, 136. The predicates express determinations found in one whole, not competing
modern definitions of continuous and discrete mathematical spaces. -/
theorem continuityAndDiscretenessOfTheSameWhole :
    ∀ (Q : Type) (continuous discrete plurality commonUnit : Q → Prop), (∀ (q : Q), (continuous q)
      → (plurality q)) → (∀ (q : Q), (plurality q) → (discrete q)) → (∀ (q : Q), (discrete q) →
      (commonUnit q)) → (∀ (q : Q), (commonUnit q) → (continuous q)) → (∀ (q : Q), (continuous q)
      ↔ (discrete q)) ∧ (∀ (q : Q), (continuous q) ∨ (discrete q) → (plurality q) ∧ (commonUnit
      q)) := by
  intro Q continuous discrete plurality commonUnit many separated unit continuity
  have both : ∀ q, continuous q ↔ discrete q :=
    fun q => ⟨fun c => separated q (many q c),fun d => continuity q (unit q d)⟩
  refine ⟨both,?_⟩
  intro q h
  have c := h.elim id (both q).mpr
  exact ⟨many q c,unit q ((both q).mp c)⟩

-- §102. 先分加数相同或不同，再分相同加数与项数是否相等。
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

/-- §102, GW 20, 137–138. The final calculation expresses further raising to a power as repeated
multiplication. The representation of counting uses finite lists of natural numbers. -/
theorem countingTheUnitAndTheNumberOfUnits :
    ∀ (n u k : Nat), (count ((List.replicate n 1))) = n ∧ (count ((List.replicate n u))) = (count
      ((List.replicate u n))) ∧ (count ((List.replicate n n))) = n ^ 2 ∧ (count ((List.replicate n
      (n ^ k)))) = n ^ (k + 1) := by
  intro n u k
  refine ⟨(equalBlocks n 1).trans (Nat.mul_one n),(equalBlocks n u).trans ((Nat.mul_comm n u).trans (equalBlocks u n).symm),(equalBlocks n n).trans (Nat.pow_two n).symm,?_⟩
  exact (equalBlocks n (n^k)).trans ((Nat.mul_comm _ _).trans (Nat.pow_succ n k).symm)

/-- §102, GW 20, 137–138. Hegel indicates corresponding inverse operations. The three uniqueness
statements make the cases precise for natural numbers and include the positivity needed to
cancel a multiplicative unit. -/
theorem resolvingByTheSameDeterminations :
    ∀ (a b u : Nat), (∀ (i j : Nat), a + i = b → a + j = b → i = j) ∧ (0 < u → (∀ (i j : Nat),
      (count ((List.replicate i u))) = b → (count ((List.replicate j u))) = b → i = j)) ∧ (∀ (i j
      : Nat), (count ((List.replicate i i))) = b → (count ((List.replicate j j))) = b → i = j) := by
  intro a b u
  refine ⟨fun i j hi hj => Nat.add_left_cancel (hi.trans hj.symm),?_,?_⟩
  · intro positive i j hi hj
    have same := (equalBlocks i u).symm.trans ((hi.trans hj.symm).trans (equalBlocks j u))
    exact Nat.mul_right_cancel positive same
  · intro i j hi hj
    have same := (equalBlocks i i).symm.trans ((hi.trans hj.symm).trans (equalBlocks j j))
    have larger : ∀ x y : Nat, x < y → x*x < y*y := by
      intro x y h
      exact Nat.mul_lt_mul_of_lt_of_le h (Nat.le_of_lt h) (Nat.lt_of_le_of_lt (Nat.zero_le _) h)
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact ((Nat.ne_of_lt (larger i j h)) same).elim
    · exact h
    · exact ((Nat.ne_of_lt (larger j i h)) same.symm).elim

end PhilosophyLean.HegelEncyclopedia.QualityAndQuantity

namespace PhilosophyLean.HegelEncyclopedia.QualityAndQuantity

/-- §§100, 103, GW 20, 136, 139. The premise takes the two aspects of the limit together as §103
and its remark do. The multiplicity of the limit is not a choice of units on a measuring scale. -/
theorem theWholeQuantumAndItsLimit :
    ∀ (Q B : Type) (limitOf : B → Q → Prop) (asMany asSimple : B → Prop) (extensive intensive : Q
      → Prop), (∀ (q : Q), (∃ (b : B), (limitOf b q) ∧ (asMany b) ∧ (asSimple b))) → (∀ (q : Q) (b
      : B), (limitOf b q) → (asMany b) → (extensive q)) → (∀ (q : Q) (b : B), (limitOf b q) →
      (asSimple b) → (intensive q)) → (∀ (q : Q), (extensive q) ∧ (intensive q)) ∧ ¬(∃ (q : Q),
      ((extensive q) ∧ ¬intensive q) ∨ ((intensive q) ∧ ¬extensive q)) := by
  intro Q B limitOf asMany asSimple extensive intensive aspects extension degree
  have both : ∀ q, extensive q ∧ intensive q := by
    intro q
    obtain ⟨b,l,m,s⟩ := aspects q
    exact ⟨extension q b l m,degree q b l s⟩
  refine ⟨both,?_⟩
  rintro ⟨q,⟨_,noDegree⟩ | ⟨_,noExtent⟩⟩
  · exact noDegree (both q).2
  · exact noExtent (both q).1

/-- §104, GW 20, 139–140. The second application exhibits the recurrence of the same
determination described in §104. The claim concerns dependence on another magnitude. Hegel
mentions both increase and decrease. -/
theorem degreeAndItsDeterminationInOtherMagnitudes :
    ∀ (Q : Type) (quantum simpleLimit : Q → Prop) (determinedIn : Q → Q → Prop), (∀ (q : Q),
      (quantum q) → (simpleLimit q) ∧ (∃ (r : Q), q ≠ r ∧ (quantum r) ∧ (determinedIn q r))) → (∀
      (q : Q), (quantum q) → (∃ (r s : Q), (simpleLimit q) ∧ (determinedIn q r) ∧ q ≠ r ∧
      (simpleLimit r) ∧ (determinedIn r s) ∧ r ≠ s ∧ (quantum s))) ∧ ¬(∃ (q : Q), (quantum q) ∧ (∀
      (r : Q), (determinedIn q r) → q = r)) := by
  intro Q quantum simpleLimit determinedIn outside
  constructor
  · intro q h
    obtain ⟨l,r,d,hr,a⟩ := outside q h
    obtain ⟨m,s,e,hs,b⟩ := outside r hr
    exact ⟨r,s,l,a,d,m,b,e,hs⟩
  · rintro ⟨q,h,alone⟩
    obtain ⟨_,r,d,_,a⟩ := outside q h
    exact d (alone r a)

variable {Q : Type}

/-- §105. 以正分母的自然数对计算比。共同比例放大不改变取值，
便足以借通分证明等比取值相同。 -/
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

/-- §§107–108, GW 20, 141. The existential premise takes up the capacity for increase or
decrease in §108. The measure in its function as a rule is distinct from any one magnitude at
which it holds. -/
theorem increaseWithinAMeasure :
    ∀ (X Q M : Type) (quality : X → Q) (magnitude : X → M) (merelyQuantitative sameMeasure : X → X
      → Prop), (∀ (x y : X), (merelyQuantitative x y) → (quality x) = (quality y) ∧ (magnitude x)
      ≠ (magnitude y)) → (∀ (x y : X), (merelyQuantitative x y) → (sameMeasure x y)) → (∃ (x y :
      X), (merelyQuantitative x y)) → (∃ (x y : X), (sameMeasure x y) ∧ (quality x) = (quality y)
      ∧ (magnitude x) ≠ (magnitude y)) := by
  intro X Q M quality magnitude merelyQuantitative sameMeasure indifferent survives varies
  obtain ⟨x,y,h⟩ := varies
  obtain ⟨same,diff⟩ := indifferent x y h
  have unchanged := survives x y h
  exact ⟨x,y,unchanged,same,diff⟩

/-- §109, GW 20, 141. The decisive premise in §109 attributes quality to the other quantitative
relation itself. The relative phrase of the first is retained in the two-place predicate. -/
theorem theMeasurelessIsAgainAMeasure :
    ∀ (R : Type) (measure quantitativeRatio qualitative : R → Prop) (measurelessFor : R → R →
      Prop), (∀ (a b : R), (measure a) → (measurelessFor b a) → (quantitativeRatio b) ∧
      (qualitative b)) → (∀ (r : R), (quantitativeRatio r) → (qualitative r) → (measure r)) → (∀
      (a b : R), (measure a) → (measurelessFor b a) → (measure b)) ∧ (∀ (a : R), (measure a) → ¬(∃
      (b : R), (measurelessFor b a) ∧ ¬measure b)) := by
  intro R measure quantitativeRatio qualitative measurelessFor other definition
  have again : ∀ a b, measure a → measurelessFor b a → measure b := by
    intro a b h beyond
    obtain ⟨ratio,quality⟩ := other a b h beyond
    exact definition b ratio quality
  refine ⟨again,?_⟩
  rintro a h ⟨b,beyond,none⟩
  exact none (again a b h beyond)

/-- §§109–110, GW 20, 141–142. Section 110 takes this preservation in the negation to be the
sublation of the immediacy of the unity. What persists is the unity, not a particular magnitude
or quality. -/
theorem theImmediacySublatedInMeasure :
    ∀ (R : Type) (measure quantitativeRatio qualitative unity : R → Prop) (measurelessFor negates
      : R → R → Prop), (∀ (a b : R), (measure a) → (measurelessFor b a) → (quantitativeRatio b) ∧
      (qualitative b)) → (∀ (r : R), (quantitativeRatio r) → (qualitative r) → (measure r)) → (∀
      (r : R), (measure r) → (unity r)) → (∀ (a b : R), (measurelessFor b a) → (negates b a)) → (∀
      (a b : R), (measure a) → (measurelessFor b a) → (negates b a) ∧ (unity a) ∧ (unity b)) := by
  intro R measure quantitativeRatio qualitative unity measurelessFor negates other definition together negative a b h beyond
  have later := (theMeasurelessIsAgainAMeasure R measure quantitativeRatio qualitative measurelessFor other definition).1 a b h beyond
  exact ⟨negative a b beyond,together a h,together b later⟩

/-- §§110–111, GW 20, 141–142. The transitions from the restoration of measure to self-mediation
and from self-mediation to essence are interpretive premises drawn from the end of the doctrine
of being. The subject here is the unity of quality and quantity. -/
theorem immediacyMediatedWithItself :
    ∀ (U : Type) (immediateUnity restoredInNegation immediacySublated selfMediated essence : U →
      Prop), (∀ (u : U), (immediateUnity u) → (restoredInNegation u) → (immediacySublated u)) → (∀
      (u : U), (restoredInNegation u) → (immediacySublated u) → (selfMediated u)) → (∀ (u : U),
      (selfMediated u) → (essence u)) → (∀ (u : U), (immediateUnity u) → (restoredInNegation u) →
      (immediacySublated u) ∧ (selfMediated u) ∧ (essence u)) := by
  intro U immediateUnity restoredInNegation immediacySublated selfMediated essence loses mediates definition u first again
  have gone := loses u first again
  have self := mediates u again gone
  exact ⟨gone,self,definition u self⟩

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

/-- §§183, 185–189, GW 20, 193–198. The links record the pair of determinations joined. Their
names leave the order of predication aside, as in the description of mediation in §189. The
result identifies dependencies among the figures. -/
theorem theFiguresMediateOneAnothersPremises :
    ∀ (f : MediatingFigure), ∃ (g h : MediatingFigure), f ≠ g ∧ f ≠ h ∧ g ≠ h ∧ (firstPremise f) =
      (mediatedLink g) ∧ (secondPremise f) = (mediatedLink h) ∧ ((firstPremise g) = (mediatedLink
      f) ∨ (secondPremise g) = (mediatedLink f)) ∧ ((firstPremise h) = (mediatedLink f) ∨
      (secondPremise h) = (mediatedLink f)) := by
  intro f
  cases f with
  | EBA => exact ⟨.BAE,.AEB,(fun h => nomatch h),(fun h => nomatch h),(fun h => nomatch h),rfl,rfl,Or.inr rfl,Or.inl rfl⟩
  | AEB => exact ⟨.EBA,.BAE,(fun h => nomatch h),(fun h => nomatch h),(fun h => nomatch h),rfl,rfl,Or.inr rfl,Or.inl rfl⟩
  | BAE => exact ⟨.AEB,.EBA,(fun h => nomatch h),(fun h => nomatch h),(fun h => nomatch h),rfl,rfl,Or.inr rfl,Or.inl rfl⟩

/-- §§113, 115, GW 20, 144, 146–147. The comparison is between what is explicitly expressed in
the two positions of the sentence. The mark of difference is a further expressed determination.
Hegel illustrates this point with planets, magnetism and spirit. -/
theorem theSubjectAndPredicateOfAbstractIdentity :
    ∀ (S D : Type) (subject predicate : S → D → Prop) (mereRepetition givesDifference : S → Prop),
      (∀ (s : S), (mereRepetition s) → (∀ (d : D), (predicate s d) → (subject s d))) → (∀ (s : S),
      (givesDifference s) → (∃ (d : D), (predicate s d) ∧ ¬subject s d)) → (∀ (s : S),
      (mereRepetition s) → ¬givesDifference s) := by
  intro S D subject predicate mereRepetition givesDifference repeats difference s h distinct
  obtain ⟨d,p,n⟩ := difference s distinct
  exact n (repeats s h d p)

/-- §119, GW 20, 149–151. The example uses Hegel's sense of opposition between these
determinations. The formal argument does not replace either determination with the logical
negation of the other. -/
theorem centerAndCircumferenceInTheConceptOfACircle :
    ∀ (C D : Type) (essential belongs : C → D → Prop) (opposed : D → D → Prop) (circle : C)
      (center circumference : D), (essential circle center) → (essential circle circumference) →
      (opposed center circumference) → (∀ (c : C) (d : D), (essential c d) → (belongs c d)) → ¬(∀
      (c : C) (x y : D), (opposed x y) → (belongs c x) → ¬belongs c y) := by
  intro C D essential belongs opposed circle center circumference first second against has excludes
  exact excludes circle center circumference against (has circle center first) (has circle circumference second)

/-- §§147–149, GW 20, 167–169. The thing is presupposed as internal and possible. Its actuality
is the result. The same name in the formula marks the identity of the content across these
moments. -/
theorem theThingItselfAmongItsConditions :
    ∀ (X : Type) (condition : X → X → Prop) (presupposed actual : X → Prop) (thing : X),
      (condition thing thing) → ((∀ (c : X), (condition c thing) → (presupposed c)) → (actual
      thing)) → ((∀ (c : X), (condition c thing) → (presupposed c)) ↔ (presupposed thing) ∧ (∀ (c
      : X), (condition c thing) → c ≠ thing → (presupposed c))) ∧ ((presupposed thing) → (∀ (c :
      X), (condition c thing) → c ≠ thing → (presupposed c)) → (actual thing)) := by
  intro X condition presupposed actual thing included necessity
  have full : presupposed thing → (∀ c, condition c thing → c ≠ thing → presupposed c) → ∀ c, condition c thing → presupposed c := by
    intro inside rest c h
    by_cases eq : c = thing
    · exact eq.symm ▸ inside
    · exact rest c h eq
  exact ⟨⟨fun all => ⟨all thing included,fun c h _ => all c h⟩,fun h => full h.1 h.2⟩,fun inside rest => necessity (full inside rest)⟩

/-- §§155–159, GW 20, 173–176. Reciprocal action is taken in the developed sense of §§156–157.
The move to freedom is the stated identification of this independence with freedom. It is not a
property inferred from the symmetry of a relation. -/
theorem independenceInReciprocalAction :
    ∀ (R : Type) (reciprocalAction setsItsDifference remainsWithItself necessityRevealed
      freeSelfRelation : R → Prop), (∀ (r : R), (reciprocalAction r) → (setsItsDifference r)) → (∀
      (r : R), (reciprocalAction r) → (remainsWithItself r)) → (∀ (r : R), (setsItsDifference r) →
      (remainsWithItself r) → (necessityRevealed r)) → (∀ (r : R), (necessityRevealed r) →
      (remainsWithItself r) → (freeSelfRelation r)) → (∀ (r : R), (reciprocalAction r) →
      (necessityRevealed r) ∧ (freeSelfRelation r)) := by
  intro R reciprocalAction setsItsDifference remainsWithItself necessityRevealed freeSelfRelation posits remains reveals freedom r h
  have own := remains r h
  have clear := reveals r (posits r h) own
  exact ⟨clear,freedom r clear own⟩

variable {X Y : Type}

/-- §173. 「玫瑰不红」仍以颜色为范围。用可空的颜色值把这项条件列出来。 -/
theorem rose (color : X → Option Y) (red : Y) (x : X) (neg : color x ≠ some red) :
    (∃ c, color x = some c ∧ c ≠ red) ↔ color x ≠ none := by
  constructor
  · rintro ⟨c,h,_⟩
    rw [h]; simp
  · intro h
    cases e : color x with
    | none => exact (h e).elim
    | some c => exact ⟨c,rfl,fun t => neg (t ▸ e)⟩

/-- §184, GW 20, 194. The second condition repeats the demand at the supporting aspect. The
claim concerns the dependence of such justifications on particular determinations. Hegel does
not require an infinite stock of distinct aspects. -/
theorem groundingTheSelectionOfAMiddleTerm :
    ∀ (D : Type) (belongsToSubject claimedEssential : D → Prop) (supports : D → D → Prop), (∀ (d :
      D), (claimedEssential d) → (∃ (e : D), (belongsToSubject e) ∧ (supports e d))) → (∀ (d : D),
      (claimedEssential d) → (∀ (e : D), (belongsToSubject e) → (supports e d) → (claimedEssential
      e)) → (∃ (e f : D), (belongsToSubject e) ∧ (supports e d) ∧ (belongsToSubject f) ∧ (supports
      f e))) := by
  intro D belongsToSubject claimedEssential supports needs d h repeats
  obtain ⟨e,b,s⟩ := needs d h
  obtain ⟨f,c,t⟩ := needs e (repeats e b s)
  exact ⟨e,f,b,s,c,t⟩

/-- §193, GW 20, 201–203. The two conditional premises explicate the quoted argument, including
quod maius est. The proof records its reductio. Hegel's criticism concerns the unity of thought
and objectivity presupposed in the conception of perfection. -/
theorem anselmOnWhatCannotBeInThoughtAlone :
    ∀ (X : Type) (inThought inReality conceivableAsReal : X → Prop) (greaterConceivable : X → X →
      Prop) (greatest : X), (inThought greatest) → (∀ (y : X), ¬greaterConceivable y greatest) →
      (∀ (x : X), (inThought x) → ¬inReality x → (conceivableAsReal x)) → (∀ (x : X), (inThought
      x) → ¬inReality x → (conceivableAsReal x) → (∃ (y : X), (greaterConceivable y x))) →
      ¬((inThought greatest) ∧ ¬inReality greatest) ∧ ¬¬inReality greatest := by
  intro X inThought inReality conceivableAsReal greaterConceivable greatest thought highest possible greater
  have excluded : ¬(inThought greatest ∧ ¬inReality greatest) := by
    rintro ⟨h,n⟩
    obtain ⟨y,above⟩ := greater greatest h n (possible greatest h n)
    exact highest y above
  exact ⟨excluded,fun h => excluded ⟨thought,h⟩⟩

/-- §§237–243, GW 20, 228–231. The second premise follows the explicit gloss on aufgehoben in
§242. The force of the first depends on the double movement of §241, in which each side
overcomes its own one-sidedness. -/
theorem bothMomentsPreservedInTheEnd :
    ∀ (M U : Type) (opposed : M → M → Prop) (completes : U → M → M → Prop) (sublates preserves
      asMoment : U → M → Prop), (∀ (u : U) (a b : M), (completes u a b) → (opposed b a) →
      (sublates u a) ∧ (sublates u b)) → (∀ (u : U) (m : M), (sublates u m) → (preserves u m) ∧
      (asMoment u m)) → (∀ (u : U) (a b : M), (completes u a b) → (opposed b a) → (preserves u a)
      ∧ (preserves u b) ∧ (asMoment u a) ∧ (asMoment u b)) := by
  intro M U opposed completes sublates preserves asMoment result sense u a b h n
  obtain ⟨first,second⟩ := result u a b h n
  obtain ⟨ka,ma⟩ := sense u a first
  obtain ⟨kb,mb⟩ := sense u b second
  exact ⟨ka,kb,ma,mb⟩

end PhilosophyLean.HegelEncyclopedia.ThroughTheSystem

namespace PhilosophyLean.HegelEncyclopedia.ThroughTheSystem

/-- §246, GW 20, 236. The last premise follows the distinction in the remark to §246. Hegel
treats empirical physics as a condition of the formation of natural philosophy and assigns the
ground of necessity to the concept. -/
theorem empiricalPhysicsAndTheExpositionOfNature :
    ∀ (D E : Type) (expounded articulatedByConcept : D → Prop) (named shownToCorrespond
      groundOfNecessity : E → D → Prop), (∀ (d : D), (expounded d) → (articulatedByConcept d)) →
      (∀ (d : D), (expounded d) → (∃ (e : E), (named e d) ∧ (shownToCorrespond e d))) → (∀ (e : E)
      (d : D), (articulatedByConcept d) → (shownToCorrespond e d) → ¬groundOfNecessity e d) → (∀
      (d : D), (expounded d) → (∃ (e : E), (named e d) ∧ (shownToCorrespond e d) ∧
      ¬groundOfNecessity e d)) := by
  intro D E expounded articulatedByConcept named shownToCorrespond groundOfNecessity concept empirical ground d h
  obtain ⟨e,pointed,shown⟩ := empirical d h
  exact ⟨e,pointed,shown,ground e d (concept d h) shown⟩

/-- §§261, 265, GW 20, 252–253, 257–258. This gives the proportional substitution described in
§261 for positive integral data. The product represents the scalar magnitude of motion in §265. -/
theorem massAndSpeedInTheQuantityOfMotion :
    ∀ (m v w k : Nat), 0 < m → ((m * v = (m * k) * w) ↔ v = k * w) ∧ (0 < w → 1 < k → v = k * w →
      m < m * k ∧ w < v ∧ m * v = (m * k) * w) := by
  intro m v w k hm
  have same : m * v = m * k * w ↔ v = k * w := by
    constructor
    · exact fun e => Nat.mul_left_cancel hm (e.trans (Nat.mul_assoc m k w))
    · exact fun e => (congrArg (m * ·) e).trans (Nat.mul_assoc m k w).symm
  refine ⟨same,?_⟩
  intro hw hk e
  have mass := Nat.mul_lt_mul_of_pos_left hk hm
  have speed := Nat.mul_lt_mul_of_pos_right hk hw
  rw [Nat.mul_one] at mass
  rw [Nat.one_mul,← e] at speed
  exact ⟨mass,speed,same.mpr e⟩

/-- §267, GW 20, 261–264. The expansion illustrates the footnote on Lagrange in §267. The square
law is given before the calculation. The proof uses natural numbers and finite increments. -/
theorem theTwoTermsOfTheFallIncrement :
    ∀ (s : Nat → Nat) (b : Nat), (∀ (t : Nat), (s t) = b * (t * t)) → (∀ (t h : Nat), (s (t + h))
      = (s t) + (2 * b * t) * h + b * (h * h)) := by
  intro s b law t h
  rw [law,law,Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_add]
  have a : b * (h*t) = b * (t*h) := congrArg (b * ·) (Nat.mul_comm h t)
  have c : 2*b*t*h = b*(t*h) + b*(t*h) := by
    rw [Nat.mul_assoc 2 b t,Nat.mul_assoc 2 (b*t) h,Nat.mul_assoc b t h,Nat.two_mul]
  rw [a,c]
  omega

/-- §§277–278, GW 20, 280–282. The premises on brightness and darkness reproduce the historical
account in the remark. The calculation transmits plane relations through the two reflections. It
does not infer a general optical law from geometry. -/
theorem planesOfTwoReflections :
    ∀ (P : Type) (perpendicular : P → P → Prop) (fullBrightness darkness : Prop) (firstIn firstOut
      secondIn secondOut : P), firstIn = firstOut → secondIn = secondOut → (fullBrightness →
      firstOut = secondIn) → ((perpendicular firstOut secondIn) → darkness) → (∀ (p : P),
      ¬perpendicular p p) → (fullBrightness → firstIn = secondOut) ∧ ((perpendicular firstIn
      secondOut) → darkness ∧ ¬fullBrightness) := by
  intro P perpendicular fullBrightness darkness firstIn firstOut secondIn secondOut one two bright dark irreflexive
  subst firstIn
  subst secondOut
  exact ⟨bright,fun h => ⟨dark h,fun f => irreflexive secondIn (bright f ▸ h)⟩⟩

/-- §§281–286, GW 20, 285–288. The rule for moments concerns the elements treated in §286. The
account moves from their development as moments of the concept to their existence in the process
of the earth. -/
theorem theElementsWithinTheMeteorologicalProcess :
    ∀ (E P : Type) (element : E → Prop) (momentOf subsistsIn producedIn : E → P → Prop)
      (earthProcess : P), (∀ (e : E), (element e) → (momentOf e earthProcess)) → (∀ (e : E) (p :
      P), (momentOf e p) → (subsistsIn e p) ∧ (producedIn e p)) → (∀ (e f : E), (element e) →
      (element f) → (∃ (p : P), (momentOf e p) ∧ (momentOf f p) ∧ (subsistsIn e p) ∧ (producedIn e
      p) ∧ (subsistsIn f p) ∧ (producedIn f p))) := by
  intro E P element momentOf subsistsIn producedIn earthProcess moments existence e f he hf
  have a := moments e he
  have b := moments f hf
  obtain ⟨s,t⟩ := existence e earthProcess a
  exact ⟨earthProcess,a,b,s,t,existence f earthProcess b⟩

/-- §§293, 301, GW 20, 292–293, 299–300. Holding area and weight fixed is an added condition for
comparison. The 1830 printing on pages 298–299 reads von jener ... vermindert, von dieser
vermehrt. The linked modern transcription reverses the pronouns. The calculation concerns
specific gravity alone. -/
theorem densityOnTheTwoSidesOfABendingRod :
    ∀ (w a inner rest outer : Nat), 0 < w → 0 < a → 0 < inner → inner < rest → rest < outer → 0 <
      a * inner ∧ a * inner < a * rest ∧ a * rest < a * outer ∧ w * (a * inner) < w * (a * rest) ∧
      w * (a * rest) < w * (a * outer) := by
  intro w a inner rest outer weight area length shorter longer
  have small := Nat.mul_lt_mul_of_pos_left shorter area
  have large := Nat.mul_lt_mul_of_pos_left longer area
  exact ⟨Nat.mul_pos area length,small,large,Nat.mul_lt_mul_of_pos_left small weight,Nat.mul_lt_mul_of_pos_left large weight⟩

/-- §§298–302, GW 20, 295, 297–300. The second step states the decisive interpretation in §302.
The warming of sounding, struck or rubbed bodies is offered as its appearance. The text gives no
quantitative heat law here. -/
theorem theNegationInTheAlternationOfSound :
    ∀ (B : Type) (sounding alternation negatesSpecificSubsistence realIdealityOfDensityAndCohesion
      heat : B → Prop), (∀ (b : B), (sounding b) → (alternation b)) → (∀ (b : B), (alternation b)
      → (negatesSpecificSubsistence b)) → (∀ (b : B), (negatesSpecificSubsistence b) →
      (realIdealityOfDensityAndCohesion b)) → (∀ (b : B), (realIdealityOfDensityAndCohesion b) →
      (heat b)) → (∀ (b : B), (sounding b) → (negatesSpecificSubsistence b) ∧ (heat b)) := by
  intro B sounding alternation negatesSpecificSubsistence realIdealityOfDensityAndCohesion heat sound negation real warmth b h
  have change := negation b (sound b h)
  exact ⟨change,warmth b (real b change)⟩

/-- §§312–314, GW 20, 307–310. Section 314 presents this relation as the determination of
likeness and extends the same account to the pole used for comparison. The proof uses one common
pole as witness, as the text does. -/
theorem likePolesByTheirRelationToAThird :
    ∀ (P : Type) (attracts repels like : P → P → Prop) (determinedByInteraction : P → Prop), (∀ (x
      y : P), (like x y) → (∃ (z : P), ((attracts z x) ∧ (attracts z y)) ∨ ((repels z x) ∧ (repels
      z y)))) → (∀ (z p : P), ((attracts z p) ∨ (repels z p)) → (determinedByInteraction z)) → (∀
      (x y : P), (like x y) → (∃ (z : P), (((attracts z x) ∧ (attracts z y)) ∨ ((repels z x) ∧
      (repels z y))) ∧ (determinedByInteraction z))) := by
  intro P attracts repels like determinedByInteraction criterion relative x y h
  obtain ⟨z,common⟩ := criterion x y h
  have relation : attracts z x ∨ repels z x := common.elim (fun a => Or.inl a.1) (fun r => Or.inr r.1)
  exact ⟨z,common,relative z x relation⟩

/-- §§312–314, GW 20, 307–310. The main text describes the activity of the two ends on a third,
the remark the reverse direction. Reciprocity and the exclusion of simultaneous attraction and
repulsion in the same comparison are stated explicitly. -/
theorem theOppositeActionsOfTheTwoEnds :
    ∀ (P : Type) (attracts repels like : P → P → Prop) (x y z : P), ((like x y) → ((attracts z x)
      ∧ (attracts z y)) ∨ ((repels z x) ∧ (repels z y))) → (∀ (a b : P), (attracts a b) →
      (attracts b a)) → (∀ (a b : P), (repels a b) → (repels b a)) → (∀ (a b : P), (attracts a b)
      → ¬repels a b) → (attracts x z) → (repels y z) → ¬like x y ∧ x ≠ y := by
  intro P attracts repels like x y z similar mutualAttraction mutualRepulsion apart a r
  have ax := mutualAttraction x z a
  have ry := mutualRepulsion y z r
  constructor
  · intro same
    rcases similar same with ⟨_,ay⟩ | ⟨rx,_⟩
    · exact apart z y ay ry
    · exact apart z x ax rx
  · exact fun eq => apart x z a (eq.symm ▸ r)

/-- §§323–325, GW 20, 324–327. The restriction to the electrical relation is important in
§§323–325. Hegel cites the condition of the surfaces among the factors affecting the signs of
electricity. -/
theorem theSurfaceInElectricalTension :
    ∀ (B : Type) (electricalContact communicatesDifference remainsSeparate tension
      involvesWholeNature : B → B → Prop), (∀ (x y : B), (electricalContact x y) →
      (communicatesDifference x y) ∧ (remainsSeparate x y)) → (∀ (x y : B),
      (communicatesDifference x y) → (remainsSeparate x y) → (tension x y)) → (∀ (x y : B),
      (electricalContact x y) → (remainsSeparate x y) → ¬involvesWholeNature x y) → (∀ (x y : B),
      (electricalContact x y) → (tension x y) ∧ ¬involvesWholeNature x y) := by
  intro B electricalContact communicatesDifference remainsSeparate tension involvesWholeNature contact strained surface x y h
  obtain ⟨difference,separate⟩ := contact x y h
  exact ⟨strained x y difference separate,surface x y h separate⟩

/-- §§328–329, 335, GW 20, 328–330, 342–343. The two roles belong to the same body in distinct
processes. Section 329 describes each process as beginning from outside and expiring in its
product. -/
theorem productsAsConditionsOfAnotherProcess :
    ∀ (P B : Type) (conditionIn productOf : B → P → Prop) (takesBeginningFrom : P → B → Prop)
      (endsIn : P → B → Prop), (∀ (b : B) (p : P), (conditionIn b p) → (∃ (q : P), q ≠ p ∧
      (productOf b q))) → (∀ (b : B) (p : P), (conditionIn b p) → (takesBeginningFrom p b)) → (∀
      (b : B) (q : P), (productOf b q) → (endsIn q b)) → (∀ (b : B) (p : P), (conditionIn b p) →
      (∃ (q : P), q ≠ p ∧ (productOf b q) ∧ (endsIn q b) ∧ (takesBeginningFrom p b))) := by
  intro P B conditionIn productOf takesBeginningFrom endsIn complementary starts ends b p h
  obtain ⟨q,d,made⟩ := complementary b p h
  exact ⟨q,d,made,ends b q made,starts b p h⟩

/-- §§359–360, GW 20, 358–361. Going beyond is immanent in the subject in §359, whereas a mere
limit can be registered by an external comparison. Section 360 specifies the drive through the
content of the need. -/
theorem theFeelingOfLack :
    ∀ (X D : Type) (feelsLack limitedBy goesBeyond drivenToRemove : X → D → Prop) (living : X →
      Prop), (∀ (x : X) (d : D), (feelsLack x d) → (limitedBy x d) ∧ (goesBeyond x d)) → (∀ (x :
      X) (d : D), (limitedBy x d) → (goesBeyond x d) → (living x)) → (∀ (x : X) (d : D),
      (feelsLack x d) → (drivenToRemove x d)) → (∀ (x : X) (d : D), (feelsLack x d) → (living x) ∧
      (goesBeyond x d) ∧ (drivenToRemove x d)) ∧ (∀ (x : X), ¬living x → ¬(∃ (d : D), (feelsLack x
      d))) := by
  intro X D feelsLack limitedBy goesBeyond drivenToRemove living both subject drive
  have alive : ∀ x d, feelsLack x d → living x := by
    intro x d h
    exact subject x d (both x d h).1 (both x d h).2
  refine ⟨fun x d h => ⟨alive x d h,(both x d h).2,drive x d h⟩,?_⟩
  rintro x none ⟨d,h⟩
  exact none (alive x d h)

/-- §§375–376, 381, GW 20, 374–375, 381–382. The subject of the argument is subjectivity as
concept in the idea of life. Section 376 explicitly distinguishes this development from the
abstract side it calls the death of the natural. -/
theorem theConceptForItselfAtTheEndOfNature :
    ∀ (S : Type) (subjectivityOfLife immediacySublated unityWithItself conceptForItself spirit : S
      → Prop), (∀ (s : S), (subjectivityOfLife s) → (immediacySublated s) → (unityWithItself s)) →
      (∀ (s : S), (subjectivityOfLife s) → (unityWithItself s) → (conceptForItself s)) → (∀ (s :
      S), (conceptForItself s) → (unityWithItself s) → (spirit s)) → (∀ (s : S),
      (subjectivityOfLife s) → (immediacySublated s) → (unityWithItself s) ∧ (conceptForItself s)
      ∧ (spirit s)) := by
  intro S subjectivityOfLife immediacySublated unityWithItself conceptForItself spirit returnTo freeConcept truth s h gone
  have own := returnTo s h gone
  have free := freeConcept s h own
  exact ⟨own,free,truth s free own⟩

end PhilosophyLean.HegelEncyclopedia.ThroughTheSystem

namespace PhilosophyLean.HegelEncyclopedia.ThroughTheSystem

/-- §§380, 400, 447, GW 20, 381, 396–398, 443–444. First appearance is the sense Hegel gives to
source and origin in the remark. The example is his own appeal to the existence of bad feelings.
It does not deny the importance he attaches to the content being one's own. -/
theorem theFirstAppearanceOfAContentInFeeling :
    ∀ (C : Type) (appearsInFeeling firstAppearance evil good : C → Prop), (∀ (c : C),
      (appearsInFeeling c) → (firstAppearance c)) → (∃ (c : C), (appearsInFeeling c) ∧ (evil c)) →
      (∀ (c : C), (evil c) → ¬good c) → (∃ (c : C), (firstAppearance c) ∧ ¬good c) ∧ ¬(∀ (c : C),
      (appearsInFeeling c) → (good c)) := by
  intro C appearsInFeeling firstAppearance evil good first bad excludes
  obtain ⟨c,f,e⟩ := bad
  have n := excludes c e
  exact ⟨⟨c,first c f,n⟩,fun sufficient => n (sufficient c f)⟩

/-- §§403, 453–454, GW 20, 401–402, 446–448. The inference from recurrence to prior retention
follows Hegel's account in §403. He leaves open whether possession continues after this
recurrence. Section 454 returns to the distinction between property and possession in
recollection. -/
theorem forgottenRepresentationsCanReappear :
    ∀ (R : Type) (longForgotten recursInIllness retained presentBefore atDisposalBefore : R →
      Prop), (∃ (r : R), (longForgotten r) ∧ (recursInIllness r)) → (∀ (r : R), (longForgotten r)
      → ¬presentBefore r ∧ ¬atDisposalBefore r) → (∀ (r : R), (recursInIllness r) → (retained r))
      → (∃ (r : R), (retained r) ∧ ¬presentBefore r ∧ ¬atDisposalBefore r ∧ (recursInIllness r)) ∧
      ¬(∀ (r : R), (retained r) → (atDisposalBefore r)) := by
  intro R longForgotten recursInIllness retained presentBefore atDisposalBefore caseFound absent preserves
  obtain ⟨r,f,h⟩ := caseFound
  obtain ⟨unseen,unavailable⟩ := absent r f
  have kept := preserves r h
  exact ⟨⟨r,kept,unseen,unavailable,h⟩,fun accessible => unavailable (accessible r kept)⟩

/-- §§418, 448–449, GW 20, 424–425, 444–445. In §418 the first relation is relative externality.
Sections 448–449 treat space and time as forms in which intelligence intuits. The formula keeps
both determinations of the same content in view. -/
theorem hereAndNowBelongToIntuition :
    ∀ (C : Type) (asObjectForConsciousness externalToConsciousness inSpaceAndTime hereAndNow
      intuited : C → Prop), (∀ (c : C), (asObjectForConsciousness c) → (externalToConsciousness
      c)) → (∀ (c : C), (hereAndNow c) → (inSpaceAndTime c)) → (∀ (c : C), (inSpaceAndTime c) →
      (intuited c)) → (∀ (c : C), (asObjectForConsciousness c) → (hereAndNow c) →
      (externalToConsciousness c) ∧ (intuited c)) := by
  intro C asObjectForConsciousness externalToConsciousness inSpaceAndTime hereAndNow intuited relative particular forms c object location
  exact ⟨relative c object,forms c (particular c location)⟩

/-- §§434–435, GW 20, 431–432. The first line of argument concerns the provision for the future
in §434. The second takes the account of service in §435 as an additional premise. Hegel links
it with fear of the master in his discussion of the beginning of wisdom. -/
theorem durableMeansAndWorkInService :
    ∀ (S O : Type) (serves commonCare : S → S → Prop) (worksOn preserves lastingMeansFor : S → O →
      Prop) (overcomesImmediateDesire : S → Prop), (∀ (s m : S), (serves s m) → (commonCare s m))
      → (∀ (s m : S), (commonCare s m) → (∃ (o : O), (worksOn s o) ∧ (preserves s o))) → (∀ (s :
      S) (o : O), (worksOn s o) → (preserves s o) → (lastingMeansFor s o)) → (∀ (s m : S) (o : O),
      (serves s m) → (worksOn s o) → (overcomesImmediateDesire s)) → (∀ (s m : S), (serves s m) →
      (∃ (o : O), (worksOn s o) ∧ (preserves s o) ∧ (lastingMeansFor s o)) ∧
      (overcomesImmediateDesire s)) := by
  intro S O serves commonCare worksOn preserves lastingMeansFor overcomesImmediateDesire care provision endures works s m h
  obtain ⟨o,formed,saved⟩ := provision s m (care s m h)
  exact ⟨⟨o,formed,saved,endures s o formed saved⟩,works s m o h formed⟩

/-- §§436, 515, GW 20, 432–433, 495. The first premise uses knowledge in the factive sense. The
second is the qualification in the text. Knowing oneself recognized is stronger than the mere
occurrence of recognition. -/
theorem knowingOneselfRecognizedInAFreeOther :
    ∀ (S : Type) (knowsRecognition recognizes knowsFree : S → S → Prop), (∀ (x y : S),
      (knowsRecognition x y) → (recognizes y x)) → (∀ (x y : S), (knowsRecognition x y) →
      (recognizes x y) ∧ (knowsFree x y)) → (∀ (x y : S), (knowsRecognition x y) → (recognizes x
      y) ∧ (recognizes y x) ∧ (knowsFree x y)) ∧ (∀ (x y : S), ¬recognizes x y → ¬knowsRecognition
      x y) := by
  intro S knowsRecognition recognizes knowsFree factive condition
  constructor
  · intro x y h
    obtain ⟨own,free⟩ := condition x y h
    exact ⟨own,factive x y h,free⟩
  · exact fun x y absent h => absent (condition x y h).1

/-- §§458–459, GW 20, 451–452, 455–457. The condition on defining content applies to names
intended to function as definitions. Hegel uses changing chemical and mineralogical names when
discussing the demand for a complete written system of concepts. -/
theorem changingClassificationsAndChemicalNames :
    ∀ (O D N : Type) (accordingTo : O → D → N → Prop) (expresses : N → D → Prop), (∀ (x : O) (d :
      D) (n : N), (accordingTo x d n) → (expresses n d)) → (∀ (n : N) (d e : D), (expresses n d) →
      (expresses n e) → d = e) → (∀ (x : O) (d e : D) (n m : N), (accordingTo x d n) →
      (accordingTo x e m) → d ≠ e → n ≠ m) := by
  intro O D N accordingTo expresses names fixed x d e n m old new changed same
  subst m
  exact changed (fixed n d e (names x d n old) (names x e n new))

/-- §459, GW 20, 455–458. The premises come from two places in the remark on §459. The first
describes the organization of alphabetic writing. The second concerns the acquired habit of
reading. -/
theorem signsOfSignsAndFluentReading :
    ∀ (W S M : Type) (writtenWord : W → Prop) (marksSound : W → S → Prop) (soundSignifies : S → M
      → Prop) (fluent needsConsciousSound : W → Prop), (∀ (w : W), (writtenWord w) → (∃ (s : S),
      (marksSound w s) ∧ (∃ (m : M), (soundSignifies s m)))) → (∀ (w : W), (fluent w) →
      ¬needsConsciousSound w) → (∀ (w : W), (writtenWord w) → (fluent w) → (∃ (s : S) (m : M),
      (marksSound w s) ∧ (soundSignifies s m)) ∧ ¬needsConsciousSound w) := by
  intro W S M writtenWord marksSound soundSignifies fluent needsConsciousSound script habit w text reads
  obtain ⟨s,makes,m,refers⟩ := script w text
  exact ⟨⟨s,m,makes,refers⟩,habit w reads⟩

/-- §§462, 492–494, GW 20, 459–461, 483–484. Section 493 refers to §462 on the word in
representation. This example concerns the will directed to an external thing. Section 494
distinguishes performance as a consequence from the substantial act of stipulation. -/
theorem theWordAsDeedInStipulation :
    ∀ (C W : Type) (stipulated givesUp receives binding performanceOwed : C → Prop) (expressionOf
      complete countsAsDeed : W → C → Prop), (∀ (c : C), (stipulated c) → (givesUp c) ∧ (receives
      c) ∧ (∃ (w : W), (expressionOf w c))) → (∀ (w : W) (c : C), (expressionOf w c) → (givesUp c)
      → (receives c) → (complete w c)) → (∀ (w : W) (c : C), (complete w c) → (countsAsDeed w c))
      → (∀ (w : W) (c : C), (countsAsDeed w c) → (binding c)) → (∀ (c : C), (binding c) →
      (performanceOwed c)) → (∀ (c : C), (stipulated c) → (∃ (w : W), (expressionOf w c) ∧
      (complete w c) ∧ (countsAsDeed w c)) ∧ (binding c) ∧ (performanceOwed c)) := by
  intro C W stipulated givesUp receives binding performanceOwed expressionOf complete countsAsDeed agreement exhaustive word effective owed c h
  obtain ⟨outgoing,incoming,w,speech⟩ := agreement c h
  have stated := exhaustive w c speech outgoing incoming
  have act := word w c stated
  have valid := effective w c act
  exact ⟨⟨w,speech,stated,act⟩,valid,owed c valid⟩

/-- §§476–480, GW 20, 473–475. The second premise draws on the final clause of §479. Section 480
calls this universality of content abstract and represented as an ought. -/
theorem theContentOfHappinessInTheDrives :
    ∀ (W D C : Type) (countsAsHappiness : W → C → Prop) (driveOf : D → W → Prop) (supplies : D → C
      → Prop) (selectedByFeeling : W → D → Prop), (∀ (w : W) (c : C), (countsAsHappiness w c) → (∃
      (d : D), (driveOf d w) ∧ (supplies d c))) → (∀ (w : W) (c : C) (d : D), (countsAsHappiness w
      c) → (driveOf d w) → (supplies d c) → (selectedByFeeling w d)) → (∀ (w : W) (c : C),
      (countsAsHappiness w c) → (∃ (d : D), (driveOf d w) ∧ (selectedByFeeling w d) ∧ (supplies d
      c))) := by
  intro W D C countsAsHappiness driveOf supplies selectedByFeeling contents chooses w c h
  obtain ⟨d,p,s⟩ := contents w c h
  exact ⟨d,p,chooses w c d h p s,s⟩

end PhilosophyLean.HegelEncyclopedia.ThroughTheSystem

namespace PhilosophyLean.HegelEncyclopedia.ThroughTheSystem

/-- §§486, 489, GW 20, 479–482. The obligation of the owner is to possess as a person. The
particular thing in which to place one's will remains contingent. -/
theorem theOwnersDutyAndRespectByOthers :
    ∀ (P X : Type) (owns dutyAsPerson : P → X → Prop) (other : P → P → Prop) (mustRespect : P → P
      → X → Prop), (∀ (p : P) (x : X), (owns p x) → (dutyAsPerson p x)) → (∀ (p q : P) (x : X),
      (dutyAsPerson p x) → (other q p) → (mustRespect q p x)) → (∀ (p : P) (x : X), (owns p x) →
      (dutyAsPerson p x) ∧ (∀ (q : P), (other q p) → (mustRespect q p x))) := by
  intro P X owns dutyAsPerson other mustRespect own respect p x h
  have d := own p x h
  exact ⟨d,fun q o => respect p q x d o⟩

/-- §§500–501, 531, GW 20, 486–487, 504–505. Judicial response is restricted to the
disinterested third judgment in the passage. The premises describe what makes repetition
possible without predicting an actual sequence of reprisals. -/
theorem revengeAsARenewedInjury :
    ∀ (E : Type) (replyTo : E → E → Prop) (privateInterest injury revenge judicial punishment : E
      → Prop), (∀ (e : E), (revenge e) → (privateInterest e)) → (∀ (e x : E), (injury x) →
      (replyTo e x) → (privateInterest e) → (injury e)) → (∀ (e : E), (judicial e) →
      ¬privateInterest e ∧ (punishment e)) → (∀ (e x : E), (injury x) → (replyTo e x) → ((revenge
      e) → (injury e)) ∧ ((judicial e) → (punishment e) ∧ ¬revenge e)) := by
  intro E replyTo privateInterest injury revenge judicial punishment personal again court e x hurt response
  constructor
  · exact fun h => again e x hurt response (personal e h)
  · intro h
    obtain ⟨without,p⟩ := court e h
    exact ⟨p,fun r => without (personal e r)⟩

/-- §§514–517, GW 20, 495–496. Each person may stand in several relations. Duty concerns the
substantive requirements of these relations as described in §516. -/
theorem dutiesWithinEthicalRelations :
    ∀ (P R D : Type) (standsIn : P → R → Prop) (callsFor : R → D → Prop) (duty doesAsOwn : P → D →
      Prop) (ethicalDisposition : P → Prop), (∀ (p : P) (d : D), (duty p d) ↔ (∃ (r : R),
      (standsIn p r) ∧ (callsFor r d))) → (∀ (p : P) (d : D), (ethicalDisposition p) → (duty p d)
      → (doesAsOwn p d)) → (∀ (p : P) (r : R) (d : D), (ethicalDisposition p) → (standsIn p r) →
      (callsFor r d) → (duty p d) ∧ (doesAsOwn p d)) := by
  intro P R D standsIn callsFor duty doesAsOwn ethicalDisposition relation conduct p r d disposition part task
  have h := (relation p d).mpr ⟨r,part,task⟩
  exact ⟨h,conduct p d disposition h⟩

/-- §§514–515, GW 20, 495. The second premise carries Hegel's claim about the product. The
conclusion identifies the whole in the two relations to the same activity. -/
theorem provisionForOneselfAndTheCommonProduct :
    ∀ (P W A : Type) (activityForSelf : P → A → Prop) (presupposes contributesTo : A → W → Prop)
      (member : P → W → Prop), (∀ (p : P) (a : A), (activityForSelf p a) → (∃ (w : W), (member p
      w) ∧ (presupposes a w))) → (∀ (p : P) (a : A) (w : W), (activityForSelf p a) → (member p w)
      → (presupposes a w) → (contributesTo a w)) → (∀ (p : P) (a : A), (activityForSelf p a) → (∃
      (w : W), (member p w) ∧ (presupposes a w) ∧ (contributesTo a w))) := by
  intro P W A activityForSelf presupposes contributesTo member depends common p a h
  obtain ⟨w,m,b⟩ := depends p a h
  exact ⟨w,m,b,common p a w h m b⟩

/-- §§524, 533, GW 20, 498–499, 506. The scope is the exchange described in §524. The production
of a particular item of exchange stands for the recurrent supply of exchangeable means by
labour. -/
theorem acquiringTheMeansOfSatisfaction :
    ∀ (P G : Type) (acquires owns consentsToTransfer produces exchangeableFor : P → G → Prop)
      (offeredFor : G → G → Prop), (∀ (p : P) (x : G), (acquires p x) → (∃ (q : P), (owns q x) ∧
      (consentsToTransfer q x))) → (∀ (p : P) (x : G), (acquires p x) → (exchangeableFor p x)) →
      (∀ (p : P) (x : G), (exchangeableFor p x) → (∃ (y : G), (produces p y) ∧ (offeredFor y x)))
      → (∀ (p : P) (x : G), (acquires p x) → (∃ (q : P) (y : G), (owns q x) ∧ (consentsToTransfer
      q x) ∧ (produces p y) ∧ (offeredFor y x))) := by
  intro P G acquires owns consentsToTransfer produces exchangeableFor offeredFor consent means labour p x h
  obtain ⟨q,o,c⟩ := consent p x h
  obtain ⟨y,m,f⟩ := labour p x (means p x h)
  exact ⟨q,y,o,c,m,f⟩

/-- §529, GW 20, 501–503. Taking the midpoint makes the repeated subdivision in §529 explicit.
The legal thesis that the concept alone cannot settle the precise term, and that a decision is
essential, belongs to the text. Arithmetic concerns only the supply of finer distinctions. -/
theorem furtherSubdivisionOfTheTerm :
    ∀ (a b : Nat), 0 < b → a < 3 * b → (∃ (c d : Nat), 0 < d ∧ a * d < c * b ∧ c < 3 * d) := by
  intro a b pos lt
  refine ⟨a + 3*b,b + b,Nat.add_pos_left pos b,?_,?_⟩
  · rw [Nat.mul_add,Nat.add_mul]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right lt pos) _
  · rw [Nat.mul_add]
    exact Nat.add_lt_add_right lt _

/-- §531, GW 20, 504–505. The conclusion concerns a properly constituted judicial decision.
Section 531 gives the separation of the two functions greater importance than the further
institutional step of assigning them to separate panels. -/
theorem findingFactsAndApplyingLaw :
    ∀ (C F L J : Type) (verdict : C → L → Prop) (factFinding : J → C → F → Prop) (applies : J → L
      → F → Prop) (differentFunctions exercisedSeparately : J → J → Prop), (∀ (c : C) (l : L),
      (verdict c l) → (∃ (f : F) (a b : J), (factFinding a c f) ∧ (applies b l f))) → (∀ (f : F)
      (c : C) (l : L) (a b : J), (factFinding a c f) → (applies b l f) → (differentFunctions a b))
      → (∀ (a b : J), (differentFunctions a b) → (exercisedSeparately a b)) → (∀ (c : C) (l : L),
      (verdict c l) → (∃ (f : F) (a b : J), (factFinding a c f) ∧ (applies b l f) ∧
      (exercisedSeparately a b))) := by
  intro C F L J verdict factFinding applies differentFunctions exercisedSeparately components separateKinds duty c l v
  obtain ⟨f,a,b,found,applied⟩ := components c l v
  have kinds := separateKinds f c l a b found applied
  exact ⟨f,a,b,found,applied,duty a b kinds⟩

/-- §§541–542, GW 20, 514–516. The decisive premise about actual individuality is stated
independently of the unity of the state's will. The subsequent argument for hereditary
succession lies outside the conclusion. -/
theorem actualIndividualityOfTheDecidingWill :
    ∀ (S P : Type) (developed unifiedWill actualSubjectivity monarchy : S → Prop)
      (bearsFinalDecision : P → S → Prop), (∀ (s : S), (developed s) → (unifiedWill s)) → (∀ (s :
      S), (developed s) → (unifiedWill s) → (actualSubjectivity s)) → (∀ (s : S),
      (actualSubjectivity s) → (∃ (p : P), (bearsFinalDecision p s) ∧ (∀ (q : P),
      (bearsFinalDecision q s) → q = p))) → (∀ (s : S) (p : P), (bearsFinalDecision p s) → (∀ (q :
      P), (bearsFinalDecision q s) → q = p) → (monarchy s)) → (∀ (s : S), (developed s) →
      (monarchy s) ∧ (∃ (p : P), (bearsFinalDecision p s) ∧ (∀ (q : P), (bearsFinalDecision q s) →
      q = p))) := by
  intro S P developed unifiedWill actualSubjectivity monarchy bearsFinalDecision unity real individual monarchical s h
  obtain ⟨p,d,one⟩ := individual s (real s h (unity s h))
  exact ⟨monarchical s p d one,p,d,one⟩

/-- §§545, 547, GW 20, 522–523. The distinction concerns the normative duration of an agreement
and the ground of its efficacy. It predicts no breach. -/
theorem thePermanenceRequiredOfPeaceTreaties :
    ∀ (T R : Type) (peaceTreaty oughtToLast : T → Prop) (stipulates : T → R → Prop)
      (basedOnTreaties hasFullActuality : R → Prop), (∀ (t : T), (peaceTreaty t) → (oughtToLast
      t)) → (∀ (t : T) (r : R), (peaceTreaty t) → (stipulates t r) → (basedOnTreaties r)) → (∀ (r
      : R), (basedOnTreaties r) → ¬hasFullActuality r) → (∀ (t : T) (r : R), (peaceTreaty t) →
      (stipulates t r) → (oughtToLast t) ∧ ¬hasFullActuality r) := by
  intro T R peaceTreaty oughtToLast stipulates basedOnTreaties hasFullActuality durable positive limited t r accord specifies
  exact ⟨durable t accord,limited r (positive t r accord specifies)⟩

/-- §549, GW 20, 525–527. The object may be Rome or the decline of the empire. In this part of
the remark Hegel argues from the admitted subject of a history. The end of world history itself
calls for a philosophical argument. -/
theorem theObjectOfAHistoryAndItsSelectionOfEvents :
    ∀ (H O E : Type) (subjectOf guidingEnd : H → O → Prop) (importantIn : E → H → Prop) (bearsOn :
      E → O → Prop), (∀ (h : H), (∃ (o : O), (subjectOf h o))) → (∀ (h : H) (o : O), (subjectOf h
      o) → (guidingEnd h o)) → (∀ (h : H) (o : O) (e : E), (guidingEnd h o) → (importantIn e h) →
      (bearsOn e o)) → (∀ (h : H), (∃ (o : O), (subjectOf h o) ∧ (guidingEnd h o) ∧ (∀ (e : E),
      (importantIn e h) → (bearsOn e o)))) := by
  intro H O E subjectOf guidingEnd importantIn bearsOn object purpose relevant h
  obtain ⟨o,s⟩ := object h
  have g := purpose h o s
  exact ⟨o,s,g,fun e i => relevant h o e g i⟩

/-- §552, GW 20, 530–533. The second premise states the speculative sense of priority in §552.
The third draws on the state's relation to ethical life. True religion carries the condition
that its Idea of God is true. -/
theorem religionAsTheTruthOfEthicalLife :
    ∀ (R E S : Type) (trueReligion : R → Prop) (arisesFrom truthOf : R → E → Prop) (realizes : S →
      E → Prop) (substantialGround : R → S → Prop), (∀ (r : R), (trueReligion r) → (∃ (e : E),
      (arisesFrom r e))) → (∀ (r : R) (e : E), (trueReligion r) → (arisesFrom r e) → (truthOf r
      e)) → (∀ (r : R) (e : E) (s : S), (truthOf r e) → (realizes s e) → (substantialGround r s))
      → (∀ (r : R), (trueReligion r) → (∃ (e : E), (arisesFrom r e) ∧ (truthOf r e) ∧ (∀ (s : S),
      (realizes s e) → (substantialGround r s)))) := by
  intro R E S trueReligion arisesFrom truthOf realizes substantialGround source priority ground r h
  obtain ⟨e,out⟩ := source r h
  have content := priority r e h out
  exact ⟨e,out,content,fun s actual => ground r e s content actual⟩

/-- §552, GW 20, 535–537. The second and third premises state Hegel's strong assumptions in the
case he describes. The conclusion is about lasting application under those conditions. -/
theorem conscienceAndTheEnactmentOfLaws :
    ∀ (L P : Type) (endures conflictsWithReligion : L → Prop) (chargedWith canSustain
      conscienceOpposed : P → L → Prop), (∀ (l : L), (endures l) → (∃ (p : P), (chargedWith p l) ∧
      (canSustain p l))) → (∀ (p : P) (l : L), (chargedWith p l) → (conflictsWithReligion l) →
      (conscienceOpposed p l)) → (∀ (p : P) (l : L), (conscienceOpposed p l) → ¬canSustain p l) →
      (∀ (l : L), (conflictsWithReligion l) → ¬endures l) := by
  intro L P endures conflictsWithReligion chargedWith canSustain conscienceOpposed execution conflict constraint l h lasts
  obtain ⟨p,job,can⟩ := execution l lasts
  exact constraint p l (conflict p l job h) can

end PhilosophyLean.HegelEncyclopedia.ThroughTheSystem

namespace PhilosophyLean.HegelEncyclopedia.ThroughTheSystem

/-- §§561–562, GW 20, 546–548. Section 561 discusses classical reconciliation and symbolic
striving. Section 562 introduces another kind of inadequacy. The same limitation of external
shape has a different ground in the two cases. -/
theorem classicalBeautyAndTheTwoKindsOfInadequacy :
    ∀ (W : Type) (classical symbolic romantic immediateReconciliation beautyComplete stillSeeking
      adequateOnlyWithin outwardlyAdequate : W → Prop), (∀ (w : W), (classical w) →
      (immediateReconciliation w)) → (∀ (w : W), (classical w) → (immediateReconciliation w) →
      (beautyComplete w)) → (∀ (w : W), (symbolic w) → (stillSeeking w)) → (∀ (w : W),
      (stillSeeking w) → ¬outwardlyAdequate w) → (∀ (w : W), (romantic w) → (adequateOnlyWithin
      w)) → (∀ (w : W), (adequateOnlyWithin w) → ¬stillSeeking w ∧ ¬outwardlyAdequate w) → (∀ (c s
      r : W), (classical c) → (symbolic s) → (romantic r) → (beautyComplete c) ∧ ((stillSeeking s)
      ∧ ¬outwardlyAdequate s) ∧ ((adequateOnlyWithin r) ∧ ¬stillSeeking r ∧ ¬outwardlyAdequate r)) := by
  intro W classical symbolic romantic immediateReconciliation beautyComplete stillSeeking adequateOnlyWithin outwardlyAdequate peace complete search lacks inner inward c s r hc hs hr
  have seeks := search s hs
  have within := inner r hr
  exact ⟨complete c hc (peace c hc),⟨seeks,lacks s seeks⟩,within,inward r within⟩

/-- §§563–564, GW 20, 549–550. Self-manifestation is written with the same term as agent and
content. The first premise is the crucial step in Hegel's account of spirit as knowledge. -/
theorem spiritManifestsItselfToSpirit :
    ∀ (R S : Type) (hasAbsoluteContent revealedBy : R → S → Prop) (manifests : S → S → R → Prop),
      (∀ (r : R) (s : S), (hasAbsoluteContent r s) → (manifests s s r)) → (∀ (r : R) (s : S),
      (manifests s s r) → (revealedBy r s)) → (∀ (r : R), (∃ (s : S), (hasAbsoluteContent r s)) →
      (∃ (s : S), (hasAbsoluteContent r s) ∧ (manifests s s r) ∧ (revealedBy r s))) := by
  intro R S hasAbsoluteContent revealedBy manifests itself revelation r h
  obtain ⟨s,c⟩ := h
  have m := itself r s c
  exact ⟨s,c,m,revelation r s m⟩

/-- §§565–566, 571, GW 20, 551, 553–554. The domain consists of moments in the same mediation of
spirit with itself. The second and third premises distinguish retaining an articulation from
grasping its inner connection. -/
theorem successionInRepresentationAndConnectionInThought :
    ∀ (M W : Type) (inRepresentation inThought : M → W → Prop) (successive : M → M → W → Prop)
      (knownConnected : M → M → W → Prop), (∀ (a b : M) (w : W), (successive a b w) →
      (inRepresentation a w) ∧ (inRepresentation b w)) → (∀ (a : M) (w : W), (inRepresentation a
      w) → (inThought a w)) → (∀ (a b : M) (w : W), (inThought a w) → (inThought b w) →
      (knownConnected a b w)) → (∀ (a b : M) (w : W), (successive a b w) → (inThought a w) ∧
      (inThought b w) ∧ (knownConnected a b w)) := by
  intro M W inRepresentation inThought successive knownConnected appears retained connection a b w h
  obtain ⟨x,y⟩ := appears a b w h
  have first := retained a w x
  have second := retained b w y
  exact ⟨first,second,connection a b w first second⟩

/-- §§554–555, 573, GW 20, 542–543, 556–557. The finitude concerns the form of expression. The
remark goes on to describe how spirit holds fast to its speculative content even at the cost of
inconsistency with those categories. -/
theorem theWitnessOfSpiritInHumanUnderstanding :
    ∀ (C F : Type) (witnessed articulated : C → Prop) (uses : C → F → Prop) (ordinaryUnderstanding
      finite : F → Prop), (∀ (c : C), (witnessed c) → (articulated c) → (∃ (f : F), (uses c f) ∧
      (ordinaryUnderstanding f))) → (∀ (f : F), (ordinaryUnderstanding f) → (finite f)) → (∀ (c :
      C), (witnessed c) → (articulated c) → (∃ (f : F), (uses c f) ∧ (finite f))) := by
  intro C F witnessed articulated uses ordinaryUnderstanding finite first limit c h a
  obtain ⟨f,u,o⟩ := first c h a
  exact ⟨f,u,limit f o⟩

/-- §§570–571, GW 20, 553–554. The predicates concern interpretations of the result in the
remark on irony. The decisive premise identifies mastery over an arbitrarily chosen content with
arbitrariness of thinking. -/
theorem objectivityInTheResultOfMediation :
    ∀ (K : Type) (result knowsUnfolding merelyFormal disposableContent arbitrary freeThinking : K
      → Prop), (∀ (k : K), (result k) → ¬knowsUnfolding k → (merelyFormal k)) → (∀ (k : K),
      (merelyFormal k) → (disposableContent k)) → (∀ (k : K), (disposableContent k) → (arbitrary
      k)) → (∀ (k : K), (freeThinking k) → ¬arbitrary k) → (∀ (k : K), (result k) →
      ¬knowsUnfolding k → (arbitrary k) ∧ ¬freeThinking k) := by
  intro K result knowsUnfolding merelyFormal disposableContent arbitrary freeThinking vacuous controls caprice free k h lacks
  have a := caprice k (controls k (vacuous k h lacks))
  exact ⟨a,fun f => free k f a⟩

/-- §§572–573, GW 20, 554–557. This is a reading of the scope of the qualification in §573.
Further content refers only to what lies beyond religion in these fields. The distinct forms of
knowing the shared content remain to be explained. -/
theorem philosophicalContentBeyondTheReligiousSphere :
    ∀ (C : Type) (philosophical religious furtherNature furtherFiniteSpirit : C → Prop), (∀ (c :
      C), (religious c) → (philosophical c)) → (∀ (c : C), (philosophical c) → (religious c) ∨
      (furtherNature c) ∨ (furtherFiniteSpirit c)) → (∀ (c : C), ((furtherNature c) ∨
      (furtherFiniteSpirit c)) → (philosophical c) ∧ ¬religious c) → (∀ (c : C), ((philosophical
      c) ∧ ¬religious c ↔ (furtherNature c) ∨ (furtherFiniteSpirit c)) ∧ ((religious c) ↔
      (philosophical c) ∧ ¬furtherNature c ∧ ¬furtherFiniteSpirit c)) := by
  intro C philosophical religious furtherNature furtherFiniteSpirit shared range extra c
  constructor
  · constructor
    · rintro ⟨h,no⟩
      exact (range c h).elim (fun r => False.elim (no r)) id
    · exact extra c
  · constructor
    · exact fun r => ⟨shared c r,fun n => (extra c (.inl n)).2 r,fun s => (extra c (.inr s)).2 r⟩
    · rintro ⟨h,n,s⟩
      rcases range c h with r | m | f
      · exact r
      · exact False.elim (n m)
      · exact False.elim (s f)

/-- §573, GW 20, 559–560. The fourth and fifth premises spell out Hegel's construal of the
comparison with the sun in his quotation from the tenth lesson of the Bhagavad Gita. The next
clause separately names the moon. -/
theorem theSunAmongTheHeavenlyBodies :
    ∀ (X : Type) (heavenlyBody singledOut namedInThisComparison : X → Prop) (sun : X),
      (heavenlyBody sun) → (singledOut sun) → (∃ (x : X), (heavenlyBody x) ∧ x ≠ sun) → (∀ (x :
      X), (heavenlyBody x) → (singledOut x) → x = sun) → (∀ (x : X), (heavenlyBody x) →
      ((namedInThisComparison x) ↔ (singledOut x))) → (namedInThisComparison sun) ∧ (∃ (x : X),
      (heavenlyBody x) ∧ ¬namedInThisComparison x) ∧ ¬(∀ (x : X), (heavenlyBody x) →
      (namedInThisComparison x)) := by
  intro X heavenlyBody singledOut namedInThisComparison sun body selected another sole name
  obtain ⟨x,other,diff⟩ := another
  have notNamed : ¬namedInThisComparison x := fun h => diff (sole x other ((name x other).mp h))
  exact ⟨(name sun body).mpr selected,⟨x,other,notNamed⟩,fun all => notNamed (all x other)⟩

/-- §573, GW 20, 560–562. The distinction between the whole and the empirical multiplicity is
Hegel's interpretation of the passage he quotes from the seventh chapter of the Bhagavad Gita.
Dependence alone would leave out his premise about accidents. -/
theorem theOneAndTheManyInTheImageOfPearls :
    ∀ (X : Type) (finite accidental substantial divine : X → Prop) (dependsOn : X → X → Prop) (one
      : X), (divine one) → (∀ (x : X), (divine x) → (substantial x)) → (∀ (x : X), (finite x) →
      (accidental x) ∧ (dependsOn x one)) → (∀ (x : X), (accidental x) → ¬substantial x) → (∀ (x :
      X), (finite x) → (dependsOn x one) ∧ x ≠ one ∧ ¬divine x) := by
  intro X finite accidental substantial divine dependsOn one god substance many accident x h
  obtain ⟨a,d⟩ := many x h
  have no : ¬divine x := fun own => accident x a (substance x own)
  exact ⟨d,fun e => no (e.symm ▸ god),no⟩

/-- §§575–577, GW 20, 569–571. In §577 the two appearances are identified by the explicit
reference to §§575 and 576. The same spirit and nature that stand at the two extremes here serve
as middle terms in the two preceding syllogisms. The last premise states how Hegel reads the
Idea’s self-division. -/
theorem theTwoManifestationsOfSelfKnowingReason :
    ∀ (R S N F : Type) (selfKnowing : R → Prop) (middleOfThird : R → S → N → Prop)
      (spiritPresupposed subjectiveActivity : R → S → Prop) (natureAsExtreme objectiveProcess : R
      → N → Prop) (natureMediates : F → N → Prop) (spiritMediates : F → S → Prop) (dividesInto : R
      → F → F → Prop) (manifestationOf : F → R → Prop), (∀ (r : R), (selfKnowing r) → (∃ (s : S)
      (n : N), (middleOfThird r s n))) → (∀ (r : R) (s : S) (n : N), (middleOfThird r s n) →
      (spiritPresupposed r s) ∧ (natureAsExtreme r n)) → (∀ (r : R) (s : S) (n : N),
      (spiritPresupposed r s) → (natureAsExtreme r n) → (subjectiveActivity r s) ∧
      (objectiveProcess r n) ∧ (∃ (f g : F), (natureMediates f n) ∧ (spiritMediates g s) ∧
      (dividesInto r f g))) → (∀ (r : R) (f g : F), (dividesInto r f g) → (manifestationOf f r) ∧
      (manifestationOf g r)) → (∀ (r : R), (selfKnowing r) → (∃ (s : S) (n : N) (f g : F),
      (middleOfThird r s n) ∧ (spiritPresupposed r s) ∧ (subjectiveActivity r s) ∧
      (natureAsExtreme r n) ∧ (objectiveProcess r n) ∧ (natureMediates f n) ∧ (spiritMediates g s)
      ∧ (dividesInto r f g) ∧ (manifestationOf f r) ∧ (manifestationOf g r))) := by
  intro R S N F selfKnowing middleOfThird spiritPresupposed subjectiveActivity natureAsExtreme objectiveProcess natureMediates spiritMediates dividesInto manifestationOf middle roles division manifests r h
  obtain ⟨s,n,m⟩ := middle r h
  obtain ⟨p,e⟩ := roles r s n m
  obtain ⟨subjective,objective,f,g,first,second,d⟩ := division r s n p e
  obtain ⟨one,two⟩ := manifests r f g d
  exact ⟨s,n,f,g,m,p,subjective,e,objective,first,second,d,one,two⟩

/-- §§236–237, 243, 574, 577, GW 20, 228–229, 231, 569–571. The appeal to method is a reading of
§577 in light of §§237 and 243. The two premises that support the identity of the movement are
stated explicitly. The result concerns the self-thinking Idea of §§236 and 574. -/
theorem theMovementOfTheConceptAsKnowing :
    ∀ (I M : Type) (selfKnowingIdea : I → Prop) (movementOfContent immanentMethod
      activityOfKnowing : M → I → Prop), (∀ (i : I), (selfKnowingIdea i) → (∃ (m : M),
      (movementOfContent m i))) → (∀ (m : M) (i : I), (selfKnowingIdea i) → (movementOfContent m
      i) → (immanentMethod m i)) → (∀ (m : M) (i : I), (selfKnowingIdea i) → (immanentMethod m i)
      → (activityOfKnowing m i)) → (∀ (i : I), (selfKnowingIdea i) → (∃ (m : M),
      (movementOfContent m i) ∧ (immanentMethod m i) ∧ (activityOfKnowing m i))) := by
  intro I M selfKnowingIdea movementOfContent immanentMethod activityOfKnowing develops method knows i h
  obtain ⟨m,d⟩ := develops i h
  have f := method m i h d
  exact ⟨m,d,f,knows m i h f⟩

/-- §§267, 270, GW 20, 264, 268, 274–275. All ratios are compared by cross products. The
identification of A over T squared as a measure of gravity follows the argument in §270. This
rearrangement concerns orbital parameters and does not establish a law for the instantaneous
radius along an ellipse. -/
theorem keplersRatioAndTheInverseSquare :
    ∀ (a b t u : Nat), 0 < a → 0 < b → 0 < t → 0 < u → a * a * a * (u * u) = b * b * b * (t * t) →
      (a * (u * u)) * (a * a) = (b * (t * t)) * (b * b) ∧ (a < b → b * (t * t) < a * (u * u)) ∧ (b
      < a → a * (u * u) < b * (t * t)) := by
  intro a b t u ha hb ht hu law
  have comparison : a * (u*u) * (a*a) = b * (t*t) * (b*b) := by
    calc
      _ = a*a*a*(u*u) := by ac_rfl
      _ = b*b*b*(t*t) := law
      _ = _ := by ac_rfl
  have reverse : ∀ x y v w : Nat, 0 < y → 0 < v → x * (w*w) * (x*x) = y * (v*v) * (y*y) → x < y → y*(v*v) < x*(w*w) := by
    intro x y v w py pv cmp lt
    have squares : x*x < y*y := Nat.mul_lt_mul_of_lt_of_le lt (Nat.le_of_lt lt) py
    have pos := Nat.mul_pos py (Nat.mul_pos pv pv)
    have grows := Nat.mul_lt_mul_of_pos_left squares pos
    rw [← cmp] at grows
    exact Nat.lt_of_mul_lt_mul_right grows
  exact ⟨comparison,reverse a b t u hb ht comparison,reverse b a u t ha hu comparison.symm⟩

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

/-- §§112–114, GW 20, 143–145. The other is taken as posited and mediated within reflection. The
scope of the third premise is the determinations in this sphere. The remark contrasts their
immanent negativity with the result of external abstraction. -/
theorem relationToSelfThroughAMediatedOther :
    ∀ (X : Type) (essence selfRelated posited mediated : X → Prop) (relatedTo : X → X → Prop), (∀
      (x : X), (essence x) → (selfRelated x)) → (∀ (x : X), (essence x) → (selfRelated x) → (∃ (y
      : X), (relatedTo x y) ∧ (posited y))) → (∀ (y : X), (posited y) → (mediated y)) → (∀ (x :
      X), (essence x) → (selfRelated x) ∧ (∃ (y : X), (relatedTo x y) ∧ (mediated y))) ∧ (∀ (x :
      X), (∀ (y : X), (relatedTo x y) → ¬mediated y) → ¬essence x) := by
  intro X essence selfRelated posited mediated relatedTo self through other
  have reflected : ∀ x, essence x → selfRelated x ∧ ∃ y, relatedTo x y ∧ mediated y := by
    intro x e
    have s := self x e
    obtain ⟨y,r,p⟩ := through x e s
    exact ⟨s,y,r,other y p⟩
  refine ⟨reflected,?_⟩
  intro x removed e
  obtain ⟨y,r,m⟩ := (reflected x e).2
  exact removed y r m

/-- §§116–118, GW 20, 147–149. The universal attribution is the claim whose meaning Hegel
examines. The second premise follows his move from the thing's own determinacy to determinate
difference in his reading of Leibniz. -/
theorem comparisonAndDeterminateDifference :
    ∀ (X : Type) (merelyCompared belongsToThing determinateDifference : X → Prop), (∀ (x : X),
      (merelyCompared x) → ¬belongsToThing x) → (∀ (x : X), (belongsToThing x) →
      (determinateDifference x)) → (∀ (x : X), (belongsToThing x)) → (∀ (x : X),
      (determinateDifference x) ∧ ¬merelyCompared x) := by
  intro X merelyCompared belongsToThing determinateDifference external own universal x
  exact ⟨own x (universal x),fun c => external x c (universal x)⟩

/-- §119, GW 20, 149–151. Signed addition and taking the magnitude give different operations.
The common six miles in the text is the distance retained in either direction, not the distance
obtained by adding the two routes. -/
theorem sixMilesWithEitherDirection :
    ∀ (west east : Int), west = 6 → east = - 6 → west ≠ east ∧ west + east = 0 ∧ (Int.natAbs west)
      = 6 ∧ (Int.natAbs east) = 6 := by
  rintro _ _ rfl rfl
  decide

/-- §§121–122, GW 20, 152–153. The first premise takes good in Hegel’s expressly abstract sense.
His example with the will specifies a way a reason can become effective. The uptake of the
reason has to be given separately. -/
theorem aGroundBecomingAnActiveMotive :
    ∀ (R W : Type) (affirmative goodReason activeMotive cause effective : R → Prop) (takesUp : W →
      R → Prop), (∀ (r : R), (affirmative r) → (goodReason r)) → (∀ (w : W) (r : R), (goodReason
      r) → (takesUp w r) → (activeMotive r)) → (∀ (r : R), (activeMotive r) → (cause r)) → (∀ (r :
      R), (cause r) → (effective r)) → (∀ (r : R), (affirmative r) → (goodReason r) ∧ (∀ (w : W),
      (takesUp w r) → (activeMotive r) ∧ (cause r) ∧ (effective r))) := by
  intro R W affirmative goodReason activeMotive cause effective takesUp good adopted acts result r a
  have reason := good r a
  refine ⟨reason,?_⟩
  intro w uptake
  have motive := adopted w r reason uptake
  have productive := acts r motive
  exact ⟨motive,productive,result r productive⟩

/-- §§123–130, GW 20, 153–157. The transition to appearance is an explicit premise from §130.
The two descriptions of the matter mark the shift of the ground of subsistence between §§125 and
127, brought together in §130. -/
theorem theThingAndTheIndependenceOfItsMatters :
    ∀ (T M : Type) (thing appearance : T → Prop) (constitutes independentMatter reducedToProperty
      : M → T → Prop), (∀ (t : T), (thing t) → (∃ (m : M), (constitutes m t))) → (∀ (m : M) (t :
      T), (constitutes m t) → (independentMatter m t)) → (∀ (m : M) (t : T), (thing t) →
      (constitutes m t) → (reducedToProperty m t)) → (∀ (t : T) (m : M), (independentMatter m t) →
      (reducedToProperty m t) → (appearance t)) → (∀ (t : T), (thing t) → (∃ (m : M),
      (independentMatter m t) ∧ (reducedToProperty m t)) ∧ (appearance t)) := by
  intro T M thing appearance constitutes independentMatter reducedToProperty constituted independent unity transition t h
  obtain ⟨m,part⟩ := constituted t h
  have a := independent m t part
  have b := unity m t h part
  exact ⟨⟨m,a,b⟩,transition t m a b⟩

/-- §§131–132, GW 20, 157–158. The two applications expose the reason for the continuation of
mediation. Section 132 also collects this mediation into the unity of a world of appearance. -/
theorem appearanceHasItsGroundInAnotherAppearance :
    ∀ (X : Type) (appearance determinationOfForm : X → Prop) (groundOf : X → X → Prop), (∀ (x :
      X), (appearance x) → (∃ (y : X), (groundOf y x) ∧ (determinationOfForm y))) → (∀ (x y : X),
      (appearance x) → (groundOf y x) → (determinationOfForm y) → (appearance y)) → (∀ (x : X),
      (appearance x) → (∃ (y z : X), (groundOf y x) ∧ (appearance y) ∧ (groundOf z y) ∧
      (appearance z))) ∧ ¬(∃ (x : X), (appearance x) ∧ (∀ (y : X), (groundOf y x) → ¬appearance
      y)) := by
  intro X appearance determinationOfForm groundOf ground appears
  have again : ∀ x, appearance x → ∃ y, groundOf y x ∧ appearance y := by
    intro x h
    obtain ⟨y,g,f⟩ := ground x h
    exact ⟨y,g,appears x y h g f⟩
  constructor
  · intro x h
    obtain ⟨y,g,a⟩ := again x h
    obtain ⟨z,f,b⟩ := again y a
    exact ⟨y,z,g,a,f,b⟩
  · rintro ⟨x,h,apart⟩
    obtain ⟨y,g,a⟩ := again x h
    exact apart y g a

/-- §§133–134, GW 20, 158–159. The two quantifiers represent the two determinations of form in
§133. They impose no requirement that two independently existing forms be attached to the
content. -/
theorem theFormThatConstitutesContent :
    ∀ (C F : Type) (content : C → Prop) (reflectedForm internalTo externalTo : F → C → Prop), (∀
      (c : C), (content c) → (∃ (f : F), (reflectedForm f c))) → (∀ (f : F) (c : C),
      (reflectedForm f c) → (internalTo f c)) → (∀ (c : C), (content c) → (∃ (f : F), (externalTo
      f c))) → (∀ (c : C), (content c) → (∃ (f : F), (internalTo f c) ∧ (reflectedForm f c)) ∧ (∃
      (g : F), (externalTo g c))) ∧ ¬(∃ (c : C), (content c) ∧ (∀ (f : F), ¬internalTo f c)) := by
  intro C F content reflectedForm internalTo externalTo reflected inside outside
  have inner : ∀ c, content c → ∃ f, internalTo f c ∧ reflectedForm f c := by
    intro c h
    obtain ⟨f,r⟩ := reflected c h
    exact ⟨f,inside f c r,r⟩
  refine ⟨fun c h => ⟨inner c h,outside c h⟩,?_⟩
  rintro ⟨c,h,none⟩
  obtain ⟨f,i,_⟩ := inner c h
  exact none f i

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
