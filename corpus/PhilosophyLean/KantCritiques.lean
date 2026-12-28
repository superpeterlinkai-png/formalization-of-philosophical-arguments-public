/-!
# 康德三部批判的论证重建

原底稿使用 sources/Kant 的版本。A 依 1781 年版页码，B 的节名及旧行号依
KrV-B-1787.txt（Gutenberg #6343）。KpV、KU 原页码指 1788、1790 年初版。
标作 AA 的数字改指学院版卷页。可核对的原段和新增证明见 corpus/KANT.md。
下列模型重建原文中若干相互依赖的论证。符号和反模型属于重建者。
结构字段记录待辩护的文本前提，不能把构造一个条件证明当作消除了这些前提。
-/

namespace PhilosophyLean.KantCritiques

/-! ## 第一批判 -/
namespace KrV

/- 保持条件。下文使用的情形、可及关系和真值解释均为重建的工具。 -/
def Settled {W : Type} (access : W → W → Prop) (p : W → Prop) : Prop :=
  ∀ u v, access u v → p u → p v

theorem separates {W : Type} {r : W → W → Prop} {p : W → Prop} {u v : W}
    (same : r u v) (yes : p u) (no : ¬ p v) : ¬ Settled r p :=
  fun invariant => no (invariant u v same yes)

/- A1–2、B 导论 I（1139–1163 行）。时序上的开端、判断的根据、
所用概念的来源要各自交代。下列树记录一次实际给出的论证。
W 是认可的可能情形，w 是其中的实际情形。用可能情形刻画必然性属于
本重建的解释。可作先天原则使用的命题由条件 L 列出。
observation 专指其根据只有实际如此的经验判断，并把「尚容许别样」
明列为条件。观察一次必然真理的实例并不为该真理本身提供这种条件。 -/
def Necessary {W : Type} (p : W → Prop) := ∀ v, p v

inductive Ground {W : Type} (w : W) (L : (W → Prop) → Prop) : (W → Prop) → Type
  | observation {p : W → Prop} (actual : p w) (openCase : ∃ v, ¬ p v) : Ground w L p
  | principle {p : W → Prop} (license : L p) : Ground w L p
  | infer {p q : W → Prop} (minor : Ground w L p)
      (major : Ground w L (fun v => p v → q v)) : Ground w L q

namespace Ground
variable {W : Type} {w : W} {L : (W → Prop) → Prop} {p : W → Prop}

/-- 从结论追到叶端，检查是否在任何一支诉诸经验判断。 -/
def Independent : {q : W → Prop} → Ground w L q → Prop
  | _, .observation _ _ => False
  | _, .principle _ => True
  | _, .infer m h => Independent m ∧ Independent h

/-- B 导论 I，1179–1187 行。输入另记概念材料是否有经验成分。 -/
def Pure (t : Ground w L p) (empiricalConcept : Prop) :=
  Independent t ∧ ¬ empiricalConcept

/-- AA III 27. At B1 Kant presents the composite origin as a possibility for investigation. In
this conditional, supplied means contributed by the faculty itself on the occasion of
impressions. The premise that such a contribution occurs remains open here. -/
theorem contributionOfTheFaculty :
    ∀ (C : Type) (part supplied received : C → Prop) (begins : Prop), begins → (∃ (c : C), (part
      c) ∧ (supplied c)) → (∀ (c : C), (supplied c) → ¬received c) → begins ∧ ¬(∀ (c : C), (part
      c) → (received c)) := by
  intro C part supplied received begins onset extra own
  obtain ⟨c,h,k⟩ := extra
  exact ⟨onset,fun all => own c k (all c h)⟩

/- B 导论 I，1165–1177 行。掏空屋基例。两个布尔项分别记录
「失去支撑」「倒塌」。观察到前项，又以经验规则推出后项。
两项前提各有可错情形；预见倒塌不需要把本次倒塌本身当作观察前提。 -/
def Direct : {q : W → Prop} → Ground w L q → Prop
  | _, .observation _ _ => True
  | _, .principle _ => False
  | _, .infer _ _ => False

/-- Check every observational leaf. A difference at one evaluation suffices
to distinguish the content of a leaf from the predicted event. -/
def AvoidsObservation : {q : W → Prop} → Ground w L q → (W → Prop) → Prop
  | q, .observation _ _, target => ∃ v, ¬(q v ↔ target v)
  | _, .principle _, _ => True
  | _, .infer m h, target => AvoidsObservation m target ∧ AvoidsObservation h target

/-- AA III 28. The first coordinate records loss of support and the second collapse. The
empirical rule compresses the role of weight. Each observation is checked for a difference in
truth value from the prediction at some evaluation. -/
theorem collapseWithoutWaiting :
    ∃ (t : (Ground ((true , true)) (fun (_x : Bool × Bool → Prop) => False) (fun (b : Bool × Bool)
      => (Prod.snd b) = true))), (AvoidsObservation t (fun (b : Bool × Bool) => (Prod.snd b) =
      true)) ∧ ¬Independent t := by
  let m : Ground (true,true) (fun _ => False) (fun b => b.1 = true) :=
    .observation rfl ⟨(false,false),Bool.noConfusion⟩
  let h : Ground (true,true) (fun _ => False) (fun b => b.1 = true → b.2 = true) :=
    .observation (fun _ => rfl) ⟨(true,false),fun rule => Bool.noConfusion (rule rfl)⟩
  refine ⟨.infer m h,⟨⟨(true,false),?_⟩,⟨(false,false),?_⟩⟩,fun i => i.1⟩
  · intro eq
    exact Bool.noConfusion (eq.mp rfl)
  · intro eq
    exact Bool.noConfusion (eq.mp (fun a => a))

/- B 导论 II，1194–1200 行。「只由本身也必然有效的命题导出」
展开到所有层级。一个中间结论必然为真，尚不能回溯每个根据的来源。 -/
def RequiredThroughout : {q : W → Prop} → Ground w L q → Prop
  | q, .observation _ _ => Necessary q
  | q, .principle _ => Necessary q
  | q, .infer m h => Necessary q ∧ RequiredThroughout m ∧ RequiredThroughout h

/-- 双向证明所用的条件不同。排除经验根仅用经验判断的可错性；
从根据独立推出各级都必然则须另证获准的原则必然。 -/
theorem sourceCriterion (sound : ∀ q, L q → Necessary q) (t : Ground w L p) :
    RequiredThroughout t ↔ Independent t := by
  induction t with
  | observation _ openCase =>
    obtain ⟨v,no⟩ := openCase
    exact ⟨fun n => no (n v),fun bad => False.elim bad⟩
  | principle h => exact ⟨fun _ => True.intro,fun _ => sound _ h⟩
  | infer m h im ih =>
    constructor
    · intro all
      exact ⟨im.mp all.2.1,ih.mp all.2.2⟩
    · intro clean
      have nm := im.mpr clean.1
      have nh := ih.mpr clean.2
      have root : ∀ {q : W → Prop} (s : Ground w L q), RequiredThroughout s → Necessary q := by
        intro q s
        cases s with
        | observation _ _ => exact fun n => n
        | principle _ => exact fun n => n
        | infer _ _ => exact fun n => n.1
      exact ⟨fun v => root h nh v (root m nm v),nm,nh⟩

/-- AA III 28–29. The conditions at B3–4 are applied recursively to a derivation. Necessity
throughout excludes the kind of contingent observation used here, with no assumption about the
list of licensed principles. -/
theorem necessaryGroundsOfInference :
    ∀ (W : Type) (w : W) (L : (W → Prop) → Prop) (p q : W → Prop) (m : (Ground w L p)) (h :
      (Ground w L (fun (v : W) => (p v) → (q v)))), (RequiredThroughout ((infer m h))) →
      (Necessary q) ∧ (Independent m) ∧ (Independent h) := by
  intro W w L p q m h req
  have excludes : ∀ (r : W → Prop) (t : Ground w L r), RequiredThroughout t → Independent t := by
    intro r t
    induction t with
    | observation _ alt =>
      obtain ⟨v,bad⟩ := alt
      exact fun necessary => bad (necessary v)
    | principle _ => exact fun _ => True.intro
    | infer _ _ minor major => exact fun a => ⟨minor a.2.1,major a.2.2⟩
  exact ⟨req.1,excludes _ m req.2.1,excludes _ h req.2.2⟩

/-! B 导论 I，1183–1187 行；II，1223–1235 行。
把“每一变化都有原因”视为全称约束。Change 是按经验材料辨出
的事件类，Rule 是可应用因果原则的较宽事件类。这种一般式与应用式
的区分是对两节的一种解释，原文没有在这里另行写出这个分层。
下一条另记变化概念来自经验，按第一节给出的条件判定纯粹性。 -/
def applies {X : Type} (events caused : W → X → Prop) : W → Prop :=
  fun v => ∀ x, events v x → caused v x

/-- 限制适用范围可保留必然效力。只有当给定体系许可包含判断
时才沿这条证明得到独立根据。概念材料的来源另行输入。 -/
theorem restrictLaw {X : Type} {rule change caused : W → X → Prop}
    (law : Ground w L (applies rule caused))
    (inc : Ground w L (applies change rule))
    (logic : ∀ q, Necessary q → L q) :
    ∃ t : Ground w L (applies change caused),
      (Independent t ↔ Independent law ∧ Independent inc) ∧
      (∀ e : Prop, Pure t e ↔ (Independent law ∧ Independent inc) ∧ ¬ e) := by
  let k : Ground w L (fun v => applies rule caused v →
                         applies change rule v → applies change caused v) :=
    .principle (logic _ (fun v a b x hx => a x (b x hx)))
  let t : Ground w L (applies change caused) := .infer inc (.infer law k)
  have hi : Independent t ↔ Independent law ∧ Independent inc :=
    ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, True.intro⟩⟩
  exact ⟨t, hi, fun _ => and_congr hi Iff.rfl⟩

/-- AA III 28–29. At B3 Kant explicitly calls the judgment a priori but not pure. We use the
criterion of section I here. Section II also uses the example in a discussion of pure
judgments, stressing the necessity involved in the concept of cause. -/
theorem alterationIsEmpirical :
    ∀ (W X : Type) (w : W) (L : (W → Prop) → Prop) (change caused : W → X → Prop) (t : (Ground w L
      ((applies change caused)))) (empiricalChange : Prop), (Independent t) → empiricalChange →
      (Independent t) ∧ ¬Pure t empiricalChange := by
  intro W X w L change caused t empiricalChange independent fromExperience
  exact ⟨independent,fun pure => pure.2 fromExperience⟩

end Ground

/- A1–2，B 导论 II（1201–1221 行）。比较普遍性只量化所见事例，
严格普遍性不许有可能的例外。判断的必然性以一切许可情形都成立表示。
反向从「无可能反例」取得正面判断时显式要求逐例能消去双重否定。
这项逻辑条件来自构造性证明，非康德另提出的先验原则。 -/
def NoException {W X : Type} (given holds : W → X → Prop) :=
  ¬ ∃ v x, given v x ∧ ¬ holds v x

theorem strictGenerality {W X : Type} {given holds : W → X → Prop}
    (stable : ∀ v x, given v x → (¬ ¬ holds v x) → holds v x) :
    NoException given holds ↔ Necessary (fun v => ∀ x, given v x → holds v x) :=
  ⟨fun no v x g => stable v x g (fun neg => no ⟨v,x,g,neg⟩),
   fun all ⟨v,x,g,neg⟩ => neg (all v x g)⟩

/- A1–2，B 导论 I–II。任何有限样本都与一个在下一项失败的规律相容。
这只证明样本无法担保严格全称性。下一条说明可能例外与所观察范围的关系。 -/
theorem sampleLimit (n : Nat) :
    ∃ p : Nat → Prop, (∀ i, i ≤ n → p i) ∧ ¬ (∀ i, p i) :=
  ⟨fun i => i ≤ n,fun _ h => h,fun all => Nat.not_succ_le_self n (all (n+1))⟩

/-- AA III 29. The conditional locates a possible exception relative to the range of
observations. Kant's illustration concerns judgments about the weight of bodies. No exception
to that particular judgment is asserted here. -/
theorem comparativeGenerality :
    ∀ (X : Type) (observed possible holds : X → Prop), (∀ (x : X), (observed x) → (holds x)) → (∃
      (x : X), (possible x) ∧ ¬holds x) → (∃ (x : X), (possible x) ∧ ¬observed x ∧ ¬holds x) ∧ ¬(∀
      (x : X), (possible x) → (holds x)) := by
  intro X observed possible holds record exception
  obtain ⟨x,h,bad⟩ := exception
  exact ⟨⟨x,h,fun seen => bad (record x seen),bad⟩,fun all => bad (all x h)⟩

/- A2、B 1194–1221 行。把严格普遍性标志用于树根，并把每一层
前提也必然有效作为独立条件。结论和各项根据合起来，才给出证明树每一步
都必然这一条件。 -/
def GroundsNecessary {W : Type} {w : W} {L : (W → Prop) → Prop} :
    {p : W → Prop} → Ground w L p → Prop
  | _, .observation _ _ => True
  | _, .principle _ => True
  | _, .infer m h => m.RequiredThroughout ∧ h.RequiredThroughout

theorem strictSource {W X : Type} {w : W} {L : (W → Prop) → Prop}
    {given holds : W → X → Prop}
    (t : Ground w L (fun v => ∀ x, given v x → holds v x))
    (stable : ∀ v x, given v x → (¬ ¬ holds v x) → holds v x)
    (strict : NoException given holds) (subsidiary : GroundsNecessary t) :
    t.Independent := by
  cases t with
  | observation _ fail =>
    obtain ⟨v,notAll⟩ := fail
    -- 任意给定族从无反例到全称判断，须另有稳定性。见 strictGenerality。
    exact notAll ((strictGenerality stable).mp strict v)
  | principle _ => exact True.intro
  | infer m h =>
    have exclude : ∀ {q : W → Prop} (s : Ground w L q), s.RequiredThroughout → s.Independent := by
      intro q s
      induction s with
      | observation _ miss =>
        obtain ⟨v,no⟩ := miss
        exact fun yes => no (yes v)
      | principle _ => exact fun _ => True.intro
      | infer _ _ left right => exact fun all => ⟨left all.2.1,right all.2.2⟩
    exact ⟨exclude m subsidiary.1,exclude h subsidiary.2⟩

/- AA III 34–35。Fits c x 表示 c 所含标志在 x 中都可找到。 -/
def Fits {M : Type} (c x : M → Prop) : Prop := ∀ m, c m → x m

/-- AA III 34–35. The conjunction Kant finds on returning to the experience from which body
was taken enters as a premise. The quantifier ranges over that experience, leaving open the
different ground required for a priori synthesis. -/
theorem weightInExperience :
    ∀ (M E : Type) (body : M → Prop) (weight : M) (given : E → M → Prop), ¬body weight → (∃ (e :
      E), (Fits body ((given e)))) → (∀ (e : E), (Fits body ((given e))) → (given e weight)) → (∃
      (e : E), (Fits body ((given e))) ∧ (given e weight)) ∧ (∀ (e : E), (Fits body ((given e))) →
      ¬(Fits ((given e)) body)) := by
  intro M E body weight given absent someBody together
  obtain ⟨e,h⟩ := someBody
  exact ⟨⟨e,h,together e h⟩,fun x hx back => absent (back weight (together x hx))⟩

/- A22–34，B §§2–6。作为心灵的规定，外部表象也属内感官。
空间和时间的先天性、单一性与无限性尚未从形而上学阐明重建。 -/
structure Sensibility (R : Type) where
  given : R → Prop
  outer : R → Prop
  innerState : R → Prop
  spatial : R → Prop
  temporal : R → Prop
  affection : ∀ x, given x → innerState x
  innerForm : ∀ x, innerState x → temporal x
  outerForm : ∀ x, given x → outer x → spatial x

variable {R S : Type}

def Framed (s : Sensibility R) (x : R) :=
  s.temporal x ∧ (s.outer x → s.spatial x)

theorem forms (s : Sensibility R) {x : R} (hx : s.given x) : Framed s x :=
  ⟨s.innerForm x (s.affection x hx), s.outerForm x hx⟩

/- A24、31。可以设想没有外物的空间，不能设想外部显象没有空间。
在表象情境 W 上把这种可抽离的不对称写为条件的严格包含。
从这种不对称到先天直观的推论没有藏入定义。 -/
theorem asymmetry {W : Type} (object form : W → Prop)
    (required : ∀ w, object w → form w) (empty : ∃ w, form w ∧ ¬ object w) :
    ¬ (∃ w, object w ∧ ¬ form w) ∧ ¬ (∀ w, form w → object w) := by
  obtain ⟨v,f,no⟩ := empty
  exact ⟨fun ⟨w,o,n⟩ => n (required w o),fun reverse => no (reverse v f)⟩

/- A70–80，B §§9–10。保留判断表与范畴表的十二个对应位置。
以相同机能统一直观和判断是后文单列的解释前提，表的完备性未证。 -/
inductive Function where
  | universal | particular | singular
  | affirmative | negative | infinite
  | categorical | hypothetical | disjunctive
  | problematic | assertoric | apodictic

inductive Category where
  | unity | plurality | totality
  | reality | negation | limitation
  | substance | causality | community
  | possibility | existence | necessity

def category : Function → Category
  | .universal => .unity
  | .particular => .plurality
  | .singular => .totality
  | .affirmative => .reality
  | .negative => .negation
  | .infinite => .limitation
  | .categorical => .substance
  | .hypothetical => .causality
  | .disjunctive => .community
  | .problematic => .possibility
  | .assertoric => .existence
  | .apodictic => .necessity

/- A98–106 描画把一条线，一段时间或一个数逐次合起来的条件。
考察一段截止于 n 的把握。reproduces j i 说在 j 再生 i，
recognized 说该再生在同一综合行动 act j 中被认作先前所把握的内容。
S 表示综合的共同意识。这里取有限段，不把时间本身化约成离散序列。 -/
structure Stream (R S : Type) where
  sense : Sensibility R
  item : Nat → R
  received : ∀ i, sense.given (item i)
  accompanies : S → Nat → Prop

def Unified (t : Stream R S) (n : Nat) : Prop :=
  ∃ self : S, ∀ i, i ≤ n → t.accompanies self i

structure Threefold (t : Stream R S) where
  act : Nat → S
  reproduces : Nat → Nat → Prop
  recognized : Nat → Nat → Prop
  apprehend : ∀ j, t.sense.temporal (t.item j) → t.accompanies (act j) j
  retain : ∀ i j, i < j → t.sense.temporal (t.item i) →
    t.sense.temporal (t.item j) → reproduces j i
  identify : ∀ i j, i < j → reproduces j i → recognized j i
  oneAct : ∀ i j, recognized j i → t.accompanies (act j) i

theorem unityA {t : Stream R S} (a : Threefold t) (n : Nat) : Unified t n := by
  have time : ∀ i, t.sense.temporal (t.item i) :=
    fun i => (forms t.sense (t.received i)).1
  refine ⟨a.act n, ?_⟩
  intro i hi
  cases Nat.eq_or_lt_of_le hi with
  | inl e => exact e.symm ▸ a.apprehend n (time n)
  | inr lt => exact a.oneAct i n (a.identify i n lt (a.retain i n lt (time i) (time n)))

/-- AA III 108–110. Section 16 traces representation of the identity of consciousness in these
representations to the possibility of joining them in one consciousness. -/
theorem consciousOfSynthesis :
    ∀ (M : Type) (identity consciousSynthesis canCombine : M → Prop), (∀ (m : M), (identity m) →
      (consciousSynthesis m)) → (∀ (m : M), (consciousSynthesis m) → (canCombine m)) → (∀ (m : M),
      (identity m) → (canCombine m)) := by
  intro M identity consciousSynthesis canCombine synthesis capacity m h
  exact capacity m (synthesis m h)

structure Apperception (t : Stream R S) where
  oneIntuition : Nat → Prop
  formalUnity : ∀ n, (∀ i, i ≤ n → Framed t.sense (t.item i)) → oneIntuition n
  syntheticUnity : ∀ n, oneIntuition n → Unified t n

theorem unityB {t : Stream R S} (b : Apperception t) (n : Nat) : Unified t n :=
  b.syntheticUnity n (b.formalUnity n (fun i _ => forms t.sense (t.received i)))

/- A119–126 与 B §§19–20。只对按客观次序判断为事件的片段
选用假言机能。不把任何主观表象的先后都算作事件。
在 A 路线上，机能关联借用 A79 的共同线索。 -/
structure Understanding (t : Stream R S) where
  event : Nat → Prop
  judges : Function → Nat → Prop
  applies : Category → Nat → Prop
  relation : ∀ n, Unified t n → event n → judges .hypothetical n
  sameFunction : ∀ f n, judges f n → applies (category f) n

def Experience (t : Stream R S) (u : Understanding t) (n : Nat) : Prop :=
  Unified t n ∧ u.event n

theorem categoryOfEvent {t : Stream R S} (u : Understanding t) {n : Nat}
    (h : Experience t u n) : u.applies .causality n :=
  u.sameFunction .hypothetical n (u.relation n h.1 h.2)

/- A142–143、162–163。用等分单位表示一段量在把握中的累加。
推论对按单位作出的有限构造有效。A170 明说不能把空间由点拼成，
下列单位是小段，不是点，也不以离散化表示连续统的本体构成。 -/
def SumOfParts (segments : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => SumOfParts segments n + segments n

theorem extensive (parts : Nat → Nat) (start count : Nat) :
    SumOfParts parts (start + count) =
      SumOfParts parts start + SumOfParts (fun i => parts (start+i)) count := by
  induction count with
  | zero => rfl
  | succ n ih =>
    change SumOfParts parts (start+n) + parts (start+n) =
      SumOfParts parts start + (SumOfParts (fun i => parts (start+i)) n + parts (start+n))
    rw [ih,Nat.add_assoc]

/- A166–173。强度的先取只及可减弱的度，不会先取某种经验感质。
若每个非零度与零之间都还有一个度，就不存在最小正度。 -/
theorem noLeastIntensity {D : Type} (below : D → D → Prop) (zero : D)
    (asym : ∀ a b, below a b → ¬ below b a)
    (lessen : ∀ d, below zero d → ∃ c, below zero c ∧ below c d) :
    ¬ ∃ d, below zero d ∧ ∀ c, below zero c → c = d ∨ below d c := by
  intro ⟨d,pos,least⟩
  obtain ⟨c,positive,lower⟩ := lessen d pos
  cases least c positive with
  | inl e => subst c; exact asym d d lower lower
  | inr higher => exact asym c d lower higher

/- A144、182–189。共同的时间规定需要在比较的两种状态中都可辨认
的基底。这里先推出缺少任何共享基底便无共同时间规定。用在 B 的
驳斥中还须排除仅内在的常住者。 -/
def JointAnchor (appears : R → S → Prop) (x y : R) :=
  ∃ s, appears x s ∧ appears y s

theorem firstAnalogy {dated : R → R → Prop} {appears : R → S → Prop}
    (requires : ∀ x y, dated x y → JointAnchor appears x y) {x y : R}
    (isolated : ∀ s, appears x s → ¬ appears y s) : ¬ dated x y := by
  intro d
  obtain ⟨s,earlier,later⟩ := requires x y d
  exact isolated s earlier later

/- A137–147、189–193。因果图式要求一种规则固定先后。
order n a b 表示在该事件的一种容许把握次序中 a 在 b 前。
定序的规则不能同时允许从 b 到 a。先验论证中把「发生」联到规则
的关键一步保留在 schematize。这里专取有两个相异阶段的情形。 -/
structure Schema {t : Stream R S} (u : Understanding t) where
  order : Nat → R → R → Prop
  requiresBefore : R → R → Prop
  schematize : ∀ n, u.applies .causality n → t.sense.temporal (t.item n) →
    ∃ a, order n a (t.item n) ∧ requiresBefore a (t.item n)
  fixedOrder : ∀ a b, requiresBefore a b → ∀ n, ¬ order n b a

def ObjectiveOrder {t : Stream R S} {u : Understanding t} (k : Schema u) (n : Nat) :=
  ∃ a, k.order n a (t.item n) ∧ k.requiresBefore a (t.item n) ∧ ¬ k.order n (t.item n) a

theorem secondAnalogy {t : Stream R S} {u : Understanding t} (k : Schema u)
    {n : Nat} (h : Experience t u n) : ObjectiveOrder k n := by
  obtain ⟨a,seen,rule⟩ := k.schematize n (categoryOfEvent u h)
    (forms t.sense (t.received n)).1
  exact ⟨a, seen, rule, k.fixedOrder a _ rule n⟩

theorem bothDeductions {t : Stream R S} {u : Understanding t} (k : Schema u)
    (route : Nonempty (Threefold t) ∨ Nonempty (Apperception t))
    {n : Nat} (h : u.event n) : ObjectiveOrder k n := by
  apply secondAnalogy k
  refine ⟨?_, h⟩
  cases route with
  | inl a => obtain ⟨a⟩ := a; exact unityA a n
  | inr b => obtain ⟨b⟩ := b; exact unityB b n

/- A9、B 导论 I 第 1183–1187 行与 II 第 1223–1242 行，回到第二类比。
任取一族许可的经验材料，不固定每个事件何时发生、原因具体为何。
只要求每一份材料容许两种演绎中的至少一种，且具有上文的图式。
于是对整个族都排除无规则先后的事件。这是条件性的严格普遍性。
把变化概念来自经验另记，传入该条件便不能称判断为「纯粹」；
B 导论 II 又在谈纯粹先天判断时举此例，两个用法的解释问题仍在。 -/
theorem strictOrder {W : Type} {t : W → Stream R S}
    {u : ∀ w, Understanding (t w)} (k : ∀ w, Schema (u w))
    (route : ∀ w, Nonempty (Threefold (t w)) ∨ Nonempty (Apperception (t w))) :
    NoException (fun w => (u w).event) (fun w => ObjectiveOrder (k w)) ∧
    Necessary (fun w => ∀ n, (u w).event n → ObjectiveOrder (k w) n) := by
  have each : Necessary (fun w => ∀ n, (u w).event n → ObjectiveOrder (k w) n) :=
    fun w _ e => bothDeductions (k w) (route w) e
  exact ⟨fun ⟨w,n,e,no⟩ => no (each w n e),each⟩

theorem changeAndPurity {W : Type} {t : W → Stream R S}
    {u : ∀ w, Understanding (t w)} (k : ∀ w, Schema (u w))
    (route : ∀ w, Nonempty (Threefold (t w)) ∨ Nonempty (Apperception (t w)))
    (actual : W) {borrowedChange : Prop} (empirical : borrowedChange) :
    ∃ proof : Ground actual Necessary
        (fun w => ∀ n, (u w).event n → ObjectiveOrder (k w) n),
      proof.Independent ∧ ¬ proof.Pure borrowedChange := by
  -- 此处许可域取全体已证在这一族上必然有效的命题。
  -- 它不能反过来为选择这族可能经验提供根据。
  exact ⟨.principle (strictOrder k route).2,True.intro,fun pure => pure.2 empirical⟩

/-- A192–193，房屋的可逆把握。若所有可见的前后都可颠倒，就排除上述事件判定。 -/
theorem house {t : Stream R S} {u : Understanding t} (k : Schema u) {n : Nat}
    (reversible : ∀ a, k.order n a (t.item n) → k.order n (t.item n) a) :
    ¬ Experience t u n := by
  intro e
  obtain ⟨a,order,_,fixed⟩ := secondAnalogy k e
  exact fixed (reversible a order)

/- A211–214。要把共存认识为客观关系，经验综合既能从甲通向乙，
也能从乙通向甲。influence 包括间接作用。仅有可逆的主观巡看
如何要求客观相互作用这一环节由 connection 承担。 -/
theorem thirdAnalogy (coexist traverse influence : R → R → Prop)
    (exchange : ∀ x y, coexist x y → traverse x y ∧ traverse y x)
    (connection : ∀ x y, traverse x y → influence x y)
    {x y : R} (together : coexist x y) :
    influence x y ∧ influence y x := by
  obtain ⟨ab,ba⟩ := exchange x y together
  exact ⟨connection x y ab,connection y x ba⟩

/- A218–219，经验思维公设。此处对现实性采用知觉或与知觉的合法联系，
后者用关系 path 表示。B「驳斥唯心论」7433–7453 行另有论证。
A366–371 在第四谬误推理中把物质当作外部显象，直接诉诸外部知觉。
两种入口共用实际性判据，B 中常住者不能只是内在表象是一项独立前提。 -/
structure Perception (s : Sensibility R) where
  perceived : R → Prop
  path : R → R → Prop
  receives : ∀ x, perceived x → s.given x

def Actual {s : Sensibility R} (p : Perception s) (x : R) :=
  p.perceived x ∨ ∃ y, p.perceived y ∧ p.path y x

theorem externalA {s : Sensibility R} (p : Perception s)
    (h : ∃ x, p.perceived x ∧ s.outer x) :
    ∃ x, Actual p x ∧ s.spatial x ∧ s.temporal x := by
  obtain ⟨x,seen,out⟩ := h
  have f := forms s (p.receives x seen)
  exact ⟨x, Or.inl seen, f.2 out, f.1⟩

theorem refutationB {s : Sensibility R} (p : Perception s) (fixed : R → Prop)
    {datedSelf : Prop} (self : datedSelf)
    (persistence : datedSelf → ∃ x, p.perceived x ∧ fixed x)
    (outside : ∀ x, p.perceived x → fixed x → s.outer x) :
    ∃ x, p.perceived x ∧ fixed x ∧ s.outer x ∧ Actual p x ∧ s.spatial x ∧ s.temporal x := by
  obtain ⟨x,seen,stable⟩ := persistence self
  have out := outside x seen stable
  have f := forms s (p.receives x seen)
  exact ⟨x,seen,stable,out,Or.inl seen,f.2 out,f.1⟩

/- A260–264，反思概念的歧义。抽掉位置后水滴的其余所给标志
都相同，同一时刻的两个位置仍足以区分它们。 -/
theorem amphiboly {M Place : Type} (marks : M) {here there : Place} (diff : here ≠ there) :
    ∃ x y : M × Place, x.1 = marks ∧ y.1 = marks ∧ x.2 = here ∧ y.2 = there ∧ x.1 = y.1 ∧ x ≠ y :=
  ⟨(marks,here),(marks,there),rfl,rfl,rfl,rfl,rfl,fun e => diff (congrArg Prod.snd e)⟩

/- A235–260、348–350，B 谬误推理章 10769–10776 行。
思维的主词与作为对象被直观的主词分开记。范畴之对象性使用要求直观。
同一逻辑主词可以贯穿全段而不给出关于它作为实体的知识。 -/
def KnowsSubstance {t : Stream R S} (u : Understanding t) (intuited : S → Prop)
    (self : S) (n : Nat) := intuited self ∧ u.applies .substance n

theorem paralogism {t : Stream R S} (u : Understanding t) (intuited : S → Prop)
    (merelyLogical : ∀ s i, t.accompanies s i → ¬ intuited s)
    (n : Nat) (h : Unified t n) :
    ∃ s, (∀ i, i ≤ n → t.accompanies s i) ∧ ¬ KnowsSubstance u intuited s n := by
  obtain ⟨s,all⟩ := h
  exact ⟨s,all,fun known => merelyLogical s n (all n (Nat.le_refl n)) known.1⟩

/- A408–453，508–526。数学的两组二律背反。分别写「每次可再追问」
与「在给定整体之内可再分」。Steps 的见证都是一次有限操作的结果。
量词 ∀ n, ∃ y ... 不含已经给出的无穷总体，也未规定世界本身的大小。 -/
inductive Steps {X : Type} (back : X → X → Prop) (start : X) : Nat → X → Prop
  | beginAt : Steps back start 0 start
  | more {n x y} : Steps back start n x → back x y → Steps back start (n+1) y

theorem indefinite {X : Type} {back : X → X → Prop} {start : X}
    (extend : ∀ n x, Steps back start n x → ∃ y, back x y) :
    ∀ n, ∃ x, Steps back start n x := by
  intro n
  induction n with
  | zero => exact ⟨start,.beginAt⟩
  | succ n ih =>
    obtain ⟨x,h⟩ := ih
    obtain ⟨y,k⟩ := extend n x h
    exact ⟨y, .more h k⟩

theorem division {X : Type} (inside : X → Prop) {sub : X → X → Prop}
    {whole : X} (given : inside whole)
    (parts : ∀ x y, inside x → sub x y → inside y)
    (divisible : ∀ x, inside x → ∃ y, sub x y) :
    ∀ n, ∃ y, Steps sub whole n y ∧ inside y ∧ ∃ z, sub y z := by
  have contained : ∀ n y, Steps sub whole n y → inside y := by
    intro n y path
    induction path with
    | beginAt => exact given
    | more _ edge ih => exact parts _ _ ih edge
  intro n
  obtain ⟨y,path⟩ := indefinite (start := whole) (back := sub)
    (fun i x p => divisible x (contained i x p)) n
  have h := contained n y path
  exact ⟨y,path,h,divisible y h⟩

/- A532–560，动力的两组。要从第二类比走到可不断追溯的事件系列，
还需每个可追到的原因自身属于可定序的发生者，且在材料中另有它的表象。
coverage 明写这项附加条件。论证没有把时间序号倒排成自然数。 -/
def Prior {t : Stream R S} {u : Understanding t} (k : Schema u) (m n : Nat) :=
  k.requiresBefore (t.item n) (t.item m) ∧ u.event n

theorem causalRegress {t : Stream R S} {u : Understanding t} (k : Schema u)
    (route : Nonempty (Threefold t) ∨ Nonempty (Apperception t))
    (coverage : ∀ m a, u.event m → k.requiresBefore a (t.item m) →
      ∃ n, t.item n = a ∧ u.event n)
    {m : Nat} (e : u.event m) : ∀ d, ∃ n, Steps (Prior k) m d n := by
  apply indefinite
  intro d j path
  have current : u.event j := by
    cases path with
    | beginAt => exact e
    | more _ p => exact p.2
  obtain ⟨a,_,law,_⟩ := bothDeductions k route current
  obtain ⟨n,hn,ev⟩ := coverage j a current law
  exact ⟨n,hn.symm ▸ law,ev⟩

/-- AA III 378–379. The qualification about the whole series is a separate premise. Kant
withholds proof of a necessary being and of the real possibility of this intelligible
condition. -/
theorem empiricalConditionsAndTheSeriesAsAWhole :
    ∀ (searchForEmpiricalConditions positsIndependentMember excludesIntelligibleGroundOfWhole :
      Prop), (searchForEmpiricalConditions → ¬positsIndependentMember) →
      searchForEmpiricalConditions → (¬excludesIntelligibleGroundOfWhole) →
      searchForEmpiricalConditions ∧ ¬positsIndependentMember ∧ ¬excludesIntelligibleGroundOfWhole := by
  intro searchForEmpiricalConditions positsIndependentMember excludesIntelligibleGroundOfWhole internal search openGround
  exact ⟨search,internal search,openGround⟩

/-- AA III 376–377. The case is given as a premise. The conclusion concerns conflict with
natural necessity. Kant expressly leaves the actuality and real possibility of freedom
unproved here. -/
theorem natureAndFreedomInOneAction :
    ∀ (X : Type) (naturalNecessity differentKindOfCondition naturalLawPrecludesFreedom : X →
      Prop), (∀ (x : X), (naturalNecessity x) ∧ (differentKindOfCondition x) →
      ¬naturalLawPrecludesFreedom x) → (∃ (x : X), (naturalNecessity x) ∧
      (differentKindOfCondition x)) → ∃ (x : X), (naturalNecessity x) ∧ (differentKindOfCondition
      x) ∧ ¬naturalLawPrecludesFreedom x := by
  intro X naturalNecessity differentKindOfCondition naturalLawPrecludesFreedom compatible exampleGiven
  obtain ⟨a,h,q⟩ := exampleGiven
  exact ⟨a,h,q,compatible a ⟨h,q⟩⟩

/- 非空性检查。自然数在此编号一次向过去进行的查考，较大的编号
是较早的状态。全部事件具有确定的客观先后；认知者的查考次序
无需等同事件发生的次序。两个演绎入口都可在这一解释下使用。 -/
def recordOfPast : Stream Nat Unit where
  sense := {
    given := fun _ => True
    outer := fun _ => True
    innerState := fun _ => True
    spatial := fun _ => True
    temporal := fun _ => True
    affection := fun _ h => h
    innerForm := fun _ h => h
    outerForm := fun _ h _ => h }
  item := fun n => n
  received := fun _ => True.intro
  accompanies := fun _ _ => True

def recovery : Threefold recordOfPast where
  act := fun _ => ()
  reproduces := fun j i => i < j
  recognized := fun j i => i < j
  apprehend := fun _ _ => True.intro
  retain := fun _ _ earlier _ _ => earlier
  identify := fun _ _ _ h => h
  oneAct := fun _ _ _ => True.intro

def unifiedIntuition : Apperception recordOfPast where
  oneIntuition := fun n => ∀ i, i ≤ n → Framed recordOfPast.sense (recordOfPast.item i)
  formalUnity := fun _ each => each
  syntheticUnity := fun _ _ => ⟨(),fun _ _ => True.intro⟩

def history : Understanding recordOfPast where
  event := fun _ => True
  judges := fun f _ => f = .hypothetical
  applies := fun c _ => c = .causality
  relation := fun _ _ _ => rfl
  sameFunction := by
    intro f _ eq
    exact congrArg category eq

def earlierState : Schema history where
  order := fun _ a b => b < a
  requiresBefore := fun a b => b < a
  schematize := fun n _ _ => ⟨n+1,Nat.lt_succ_self n,Nat.lt_succ_self n⟩
  fixedOrder := fun _ _ lt _ rev => Nat.lt_asymm lt rev

theorem chronologyModel :
    (∀ n, Experience recordOfPast history n) ∧
    (∀ n, ObjectiveOrder earlierState n) ∧
    (∀ n d, ∃ j, Steps (Prior earlierState) n d j) := by
  have a : Nonempty (Threefold recordOfPast) := ⟨recovery⟩
  have b : Nonempty (Apperception recordOfPast) := ⟨unifiedIntuition⟩
  exact ⟨fun n => ⟨unityA recovery n,True.intro⟩,
    fun _ => bothDeductions earlierState (Or.inr b) True.intro,
    fun _ => causalRegress earlierState (Or.inl a)
      (fun _ x _ _ => ⟨x,rfl,True.intro⟩) True.intro⟩

/-- AA III 401. Kant gives the change in financial circumstances independently of the argument
about the completeness of the concept. -/
theorem aHundredThalers :
    ∀ (conceptAdequate additionalDetermination fortuneIncreased : Prop), (additionalDetermination
      → ¬conceptAdequate) → conceptAdequate → fortuneIncreased → ¬additionalDetermination ∧
      fortuneIncreased := by
  intro conceptAdequate additionalDetermination fortuneIncreased more adequate gain
  exact ⟨fun h => more h adequate,gain⟩

/-- A603–607。若必然者必属最实在者，而后者满足此概念者唯一，
则把一个必然者识别为它，已经承诺反向的全称命题。存在前提不可删。 -/
theorem cosmologicalConversion {X : Type} {necessary realissimum : X → Prop}
    (someNecessary : ∃ x, necessary x) (identify : ∀ x, necessary x → realissimum x)
    (unique : ∀ x y, realissimum x → realissimum y → x = y) :
    ∀ x, realissimum x → necessary x := by
  obtain ⟨a,h⟩ := someNecessary
  intro x hx
  exact (unique a x (identify a h) hx) ▸ h

/-- A626–627。unmade 已给出一项未造的材料。原文质疑从安排推到创造的根据，见 RevisitKant.sameOrder。 -/
theorem architectLimit {X : Type} (formed made : X → Prop) (material : X)
    (unmade : ¬ made material) (design : ∃ x, formed x) :
    (∃ x, formed x) ∧ ¬ (∀ x, made x) :=
  ⟨design,fun all => unmade (all material)⟩

/- A642–644、782–783。理念的规约运用和证明的训练。若由可给出的
根据起步，每一个推理保持证据下的不变性，则任意长推理也保持它。
这给上述两种超感性断言划出一条方法界限。 -/
inductive Argument {W : Type} (base : (W → Prop) → Prop) : (W → Prop) → Prop
  | premise {p} : base p → Argument base p
  | infer {p q} : Argument base p → Argument base (fun w => p w → q w) → Argument base q


theorem discipline {W : Type} {r : W → W → Prop} {base : (W → Prop) → Prop}
    (sound : ∀ p, base p → Settled r p) {w : W} (given : ∀ p, base p → p w)
    {q} (proof : Argument base q) : ∀ v, r w v → q v := by
  induction proof with
  | premise h => exact fun v same => sound _ h w v same (given _ h)
  | infer _ _ ihp ihf => exact fun v same => ihf v same (ihp v same)

/- A738–742，论战与证明的训练合看。若两个相容的设想对同一断言
意见相反，理论根据也不足以证明其否定。 -/
theorem polemic {W : Type} {r : W → W → Prop} {base : (W → Prop) → Prop}
    (sound : ∀ p, base p → Settled r p) {w : W} (given : ∀ p, base p → p w)
    {q : W → Prop} {u v : W} (ru : r w u) (rv : r w v) (pos : q u) (neg : ¬ q v) :
    ¬ Argument base q ∧ ¬ Argument base (fun x => ¬ q x) :=
  ⟨fun pf => neg (discipline sound given pf v rv),
   fun pf => discipline sound given pf u ru pos⟩

/- A795–822，法规。主观充分与客观充分是两个参数。此处只在
「可从给出的理论根据推出」意义下考察客观充分，主观充分由实践论证另给。 -/
def Faith (subjective objective : Prop) := subjective ∧ ¬ objective
def Knowledge (subjective objective : Prop) := subjective ∧ objective

theorem canon {W : Type} {r : W → W → Prop} {base : (W → Prop) → Prop}
    (sound : ∀ p, base p → Settled r p) {w : W} (given : ∀ p, base p → p w)
    {q : W → Prop} {other : W} (same : r w other) (refusal : ¬ q other)
    {practical : Prop} (motive : practical) :
    Faith practical (Argument base q) ∧ ¬ Knowledge practical (Argument base q) := by
  have blocked : ¬ Argument base q :=
    fun proof => refusal (discipline sound given proof other same)
  exact ⟨⟨motive, blocked⟩, fun k => blocked k.2⟩

/-- AA III 538–539. The determinations are a priori. The proof takes the two roles of the idea
as premises. -/
theorem extentAndPositionInASystem :
    ∀ (X : Type) (system underOneIdea extentDetermined positionsDetermined : X → Prop), (∀ (x :
      X), (system x) → (underOneIdea x)) → (∀ (x : X), (underOneIdea x) → (extentDetermined x)) →
      (∀ (x : X), (underOneIdea x) → (positionsDetermined x)) → ∀ (x : X), (system x) →
      (underOneIdea x) ∧ (extentDetermined x) ∧ (positionsDetermined x) := by
  intro X system underOneIdea extentDetermined positionsDetermined idea extent position x h
  have i := idea x h
  exact ⟨i,extent x i,position x i⟩

end KrV

/-! ## 第二批判 -/
namespace KpV

/- 1788 年初版第 5 页注与第 29–32 页。自由是道德律的存在根据，
道德律是我们认识自由的根据。刻意分开立法条件与我们承认该条件的理由。
§§1–4。AA V 21–22 追问对象引起的欲求何以先作采纳原则的条件。此处只比较效力。
A 为主体，I 为变化的主观条件。Material 恰等于某处无效，见 RevisitKant.materialRange。 -/
variable {A I W : Type}

def Universal (valid : A → I → Prop) := ∀ a i, valid a i

def Material (valid : A → I → Prop) : Prop :=
  ∃ (desires : A → I → Prop), (∀ a i, valid a i → desires a i) ∧
    ∃ a i, ¬ desires a i

theorem materialCannotLegislate {valid : A → I → Prop} (m : Material valid) :
    ¬ Universal valid := by
  obtain ⟨_,needs,a,i,no⟩ := m
  exact fun law => no (needs a i (law a i))

/-- AA V 26. The unanimity on both matters is Kant’s own supposition in section 3. -/
theorem contingentAgreementOnObjectsAndMeans :
    ∀ (agreeOnObjects agreeOnMeans contingentConcurrence givesNecessaryGround : Prop),
      (agreeOnObjects → agreeOnMeans → contingentConcurrence) → (contingentConcurrence →
      ¬givesNecessaryGround) → agreeOnObjects → agreeOnMeans → contingentConcurrence ∧
      ¬givesNecessaryGround := by
  intro agreeOnObjects agreeOnMeans contingentConcurrence givesNecessaryGround contingent limited objects means
  have c := contingent objects means
  exact ⟨c,limited c⟩

/- §4 注，AA V 27.23–32。物主已死且未留凭据。康德问允许人人否认
无人能举证的寄存，寄存本身还能否成立。publicity 加入许可即破坏返还预期，
reliance 加入寄存依赖这种预期。二者合用才有 selfDefeat 的结论。 -/
structure Deposit (A : Type) where
  entrusts : A → A → Prop
  expectsReturn : A → A → Prop
  mayDeny : A → Prop
  reliance : ∀ owner keeper, entrusts owner keeper → expectsReturn owner keeper

def Public (d : Deposit A) :=
  ∀ a b, d.mayDeny b → ¬ d.expectsReturn a b

def Viable (d : Deposit A) := ∃ a b, d.entrusts a b

theorem selfDefeat (d : Deposit A) (publicity : Public d)
    (permission : ∀ a, d.mayDeny a) : ¬ Viable d := by
  intro ⟨a,b,trust⟩
  exact publicity a b (permission b) (d.reliance a b trust)

/-- AA V 27. Unprovability in the stipulated situation is explicit. Death of the owner alone
would not supply this premise. -/
theorem aDepositNoOneCanProve :
    ∀ (X : Type) (deposit unprovable mayBeDenied : X → Prop), (∀ (x : X), (deposit x) →
      (unprovable x) → (mayBeDenied x)) → (∃ (x : X), (deposit x) ∧ (unprovable x)) → ∃ (x : X),
      (deposit x) ∧ (mayBeDenied x) := by
  intro X deposit unprovable mayBeDenied proposed instance1
  obtain ⟨x,d,u⟩ := instance1
  exact ⟨x,d,proposed x d u⟩

/- AA V 27.7–19、29.14–22。康德明说撇去质料作为决定根据后，法则只余立法形式。
把这一步写成 Ground 的两个构造子，再由 determinate 要求确有根据，才得到 reciprocal。
AA V 33.12–18 另说理性的自我立法。这里的 Independent 只排除质料决定。 -/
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

/- conscious 直接给出全部效力。byDesire 将质料决定连到一项无效情形。
autonomy 由此排除质料，再用上述分类。§7 的法则意识如何成为理性的事实，
以及理知因果如何作用，都未由这一证明说明。 -/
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

/-- 第 100–112 页，先以愉悦规定善再由它立法的次序，若以可变欲求为
必要条件，就不能产生无条件法则。 -/
theorem objectFirst {good : A → I → Prop} (l : Legislation A I)
    (basedOnGood : ∀ a i, l.valid a i → good a i)
    (byPleasure : Material good) : ¬ Universal l.valid := by
  obtain ⟨des,need,no⟩ := byPleasure
  exact materialCannotLegislate ⟨des,fun a i h => need a i (basedOnGood a i h),no⟩

/- 第 119–124 页，Typik。取自然法则的普遍形式，以自己也是成员
的秩序检验准则。可要求人人适用的许可，还须与所要的行为条件相容。
这里仅用此必要检验排除准则，不由通过这一项推出道德正当。 -/
def PassesDepositTest (a : A) :=
  ∃ d : Deposit A, Public d ∧ (∀ x, d.mayDeny x) ∧ ∃ owner, d.entrusts owner a

theorem typic (a : A) : ¬ PassesDepositTest a := by
  intro ⟨d,pub,permit,owner,h⟩
  exact selfDefeat d pub permit ⟨owner,a,h⟩

/- 第 126–134 页，行为合于法则和出于法则。敬重在这里记作
法则决定有限主体时的主观效果。用幸福作决定根据的行动即使合乎法则，
仍不能据此赋予它纯粹的道德价值。 -/
structure Deed where
  conforms : Prop
  motive : Ground → Prop
  determined : ∃ g, motive g

def Worth (x : Deed) := x.conforms ∧ FormAlone x.motive
def HappinessMotive (x : Deed) := x.motive .matter

theorem noVirtueFromHappiness {x : Deed} (h : HappinessMotive x) : ¬ Worth x :=
  fun merit => (reciprocal x.determined).mp merit.2 h

theorem respect {x : Deed} (l : Legislation A I) (law : Universal l.valid)
    (acts : x.motive = l.determines) (right : x.conforms)
    (felt : Prop) (effect : FormAlone x.motive → felt) :
    Worth x ∧ felt ∧ ¬ HappinessMotive x := by
  have form : FormAlone x.motive := acts.symm ▸ (autonomy l law).1
  exact ⟨⟨right,form⟩,effect form,(reciprocal x.determined).mp form⟩

/- 第 192–207 页，最高者与完满者。adequate 表示幸福与德性的配称，
不把配称压成幸福数量与德性数量的等式。演绎需要解释这种配称的来源。
第一个方向为上一节所排除。第二个方向若只靠自然机制，须能排除一切
德福失配。举出失配的可能状况只排除自然必然性，未推出理知作者。 -/
structure Order (W : Type) where
  virtuous : W → Prop
  adequate : W → Prop
  natural : W → Prop
  throughAuthor : W → Prop

def Complete (o : Order W) (w : W) := o.virtuous w ∧ o.adequate w
def NaturalNecessity (o : Order W) := ∀ w, o.natural w → o.virtuous w → o.adequate w

theorem antinomy (o : Order W) (mismatch : ∃ w, o.natural w ∧ o.virtuous w ∧ ¬ o.adequate w)
    (mediated : ∀ w, o.throughAuthor w → o.virtuous w → o.adequate w) :
    (∀ x, HappinessMotive x → ¬ Worth x) ∧ ¬ NaturalNecessity o ∧
    (∃ w, o.virtuous w ∧ ¬ Complete o w) ∧
    (∀ w, o.throughAuthor w → o.virtuous w → Complete o w) := by
  obtain ⟨w,n,v,h⟩ := mismatch
  exact ⟨fun _ m => noVirtueFromHappiness m,fun all => h (all w n v),
    ⟨w,v,fun c => h c.2⟩,fun u a virtue => ⟨virtue,mediated u a virtue⟩⟩

/- 第 215–226、238–241 页。用与实践目的相容的设想表示「须预设」；
范围须非空，且每一设想都留在理论尚容许的范围内。无从只靠形式逻辑
推出促进最高善的义务、从应当到可行、或只有理知作者能保证配称。
这些分别是 promote、possible、source 等字段。 -/
structure Project (W : Type) where
  admissible : W → Prop
  speculative : W → Prop
  consistent : ∃ w, admissible w
  noConflict : ∀ w, admissible w → speculative w

def Need (p : Project W) (q : W → Prop) := ∀ w, p.admissible w → q w

theorem primacy {p : Project W} {q : W → Prop} (required : Need p q) :
    ∃ w, p.speculative w ∧ q w := by
  obtain ⟨w,h⟩ := p.consistent
  exact ⟨w,p.noConflict w h,required w h⟩

/- 第 220 页，有限时点均不能完满符合，且每一未完成阶段都需要
同一主体的下一阶段。live w n 固定一个人格；自然数只编号进展阶段。
这不证明进展收敛到圣洁，亦不度量德性。 -/
structure Progress (W : Type) where
  live : W → Nat → Prop
  holy : W → Nat → Prop
  finite : ∀ w n, live w n → ¬ holy w n

def Pursuit (r : Progress W) (w : W) :=
  r.live w 0 ∧ ∀ n, r.live w n → ¬ r.holy w n → r.live w (n+1)

def Continuance (r : Progress W) (w : W) := ∀ n, r.live w n

theorem endless {r : Progress W} {w : W} (advance : Pursuit r w) : Continuance r w := by
  intro n
  induction n with
  | zero => exact advance.1
  | succ n ih => exact advance.2 n ih (r.finite w n ih)

/-- AA V 122. The subject of progress stays fixed in both conditions. -/
theorem oneAndTheSameRationalBeing :
    ∀ (X : Type) (progressesWithoutEnd continuesToExist personalityPersists : X → Prop), (∀ (x :
      X), (progressesWithoutEnd x) → (continuesToExist x)) → (∀ (x : X), (progressesWithoutEnd x)
      → (personalityPersists x)) → (∃ (x : X), (progressesWithoutEnd x)) → ∃ (x : X),
      (continuesToExist x) ∧ (personalityPersists x) := by
  intro X progressesWithoutEnd continuesToExist personalityPersists being identity ex
  obtain ⟨x,a⟩ := ex
  exact ⟨x,being x a,identity x a⟩

structure Highest (l : Legislation A I) (p : Project W) (o : Order W) (r : Progress W) where
  task : Prop
  promote : FormAlone l.determines → task
  possible : task → Need p (Complete o)
  advance : ∀ w, p.admissible w → o.virtuous w → Pursuit r w
  source : ∀ w, p.admissible w → o.adequate w → o.throughAuthor w

theorem postulates {l : Legislation A I} {p : Project W} {o : Order W} {r : Progress W}
    (h : Highest l p o r) (law : Universal l.valid) :
    Need p (Continuance r) ∧ Need p o.throughAuthor ∧
    ∃ w, p.speculative w ∧ Continuance r w ∧ o.throughAuthor w := by
  have good := h.possible (h.promote (autonomy l law).1)
  have life : Need p (Continuance r) :=
    fun w a => endless (h.advance w a (good w a).1)
  have author : Need p o.throughAuthor :=
    fun w a => h.source w a (good w a).2
  exact ⟨life,author,primacy (p := p) (q := fun w => Continuance r w ∧ o.throughAuthor w)
    (fun w a => ⟨life w a,author w a⟩)⟩

/- 一个非空解释检查以上条件能否同取。两个设想均为理论所容，
仅一者容纳德福配称；另一者有德而失配。此构造检验条件相容性，
不充当悬设的理由。 -/
def possibleOrders : Project Bool where
  admissible := fun w => w = true
  speculative := fun _ => True
  consistent := ⟨true,rfl⟩
  noConflict := fun _ _ => True.intro

def distribution : Order Bool where
  virtuous := fun _ => True
  adequate := fun w => w = true
  natural := fun _ => True
  throughAuthor := fun w => w = true

def progressModel : Progress Bool where
  live := fun w n => w = true ∨ n = 0
  holy := fun _ _ => False
  finite := fun _ _ _ h => h

def pureLaw : Legislation Unit Bool where
  valid := fun _ _ => True
  determines := fun g => g = .form
  determinate := ⟨.form,rfl⟩
  byDesire := fun h => Ground.noConfusion h

def highestModel : Highest pureLaw possibleOrders distribution progressModel where
  task := FormAlone pureLaw.determines
  promote := fun f => f
  possible := fun _ _ h => ⟨True.intro,h⟩
  advance := fun _ adm _ => ⟨Or.inr rfl,fun _ _ _ => Or.inl adm⟩
  source := fun _ _ good => good

/- 第 226、255–266 页。实践预设的需要与理论上的必然判定分开。
第 265 页若由恐惧或报偿推动行动，即使普遍守法仍可能完全缺乏道德价值。
第 284–287 页的方法论把第一道合规判断和第二道动机判断分开。 -/
theorem practicalFaith {p : Project W} {q : W → Prop} (need : Need p q)
    (alternative : ∃ w, p.speculative w ∧ ¬ q w) :
    KrV.Faith (Need p q) (∀ w, p.speculative w → q w) := by
  obtain ⟨w,s,no⟩ := alternative
  exact ⟨need,fun all => no (all w s)⟩

theorem exercises (right : Prop) (h : right) :
    ∃ x y : Deed, x.conforms = right ∧ y.conforms = right ∧ Worth x ∧ ¬ Worth y := by
  let x : Deed := ⟨right,fun g => g = .form,.form,rfl⟩
  let y : Deed := ⟨right,fun g => g = .matter,.matter,rfl⟩
  exact ⟨x,y,rfl,rfl,⟨h,fun _ => Iff.rfl⟩,noVirtueFromHappiness (x := y) rfl⟩

-- 第 288–292 页结语。对星空与道德律的敬畏和实际教育成效未给出演绎模型。
end KpV

/-! ## 第三批判 -/
namespace KU

variable {X A C W : Type}

/- AA V 179–180。下文用高一级的原则涵盖给定材料，表示一种简化的从属关系。 -/
def Systematic (covers : C → X → Prop) (laws : X → Prop) :=
  ∃ c, ∀ x, laws x → covers c x

/-- AA V 179–180. Where only the particular is given, a universal has to be sought. If seeking
it is the reflective use of judgment, such a case calls for that use. -/
theorem seekingTheUniversal :
    ∀ (X : Type) (onlyParticularGiven seekUniversal reflective : X → Prop), (∀ (x : X),
      (onlyParticularGiven x) → (seekUniversal x)) → (∀ (x : X), (seekUniversal x) → (reflective
      x)) → ∀ (x : X), (onlyParticularGiven x) → (seekUniversal x) ∧ (reflective x) := by
  intro X onlyParticularGiven seekUniversal reflective h j x a
  exact ⟨h x a,j x (h x a)⟩

/- §§1–5，固定一个具体表象。i 的两个值只改变对实存的利害关系。
harmony 记诸认识能力的比例适合自由活动，concept 和 aim 记规定
判断的根据，actual 记实际快感。这里考察自由美，不把 §16 的
依存美一并纳入。 -/
structure Taste (A X C : Type) where
  actual : A → X → Bool → Prop
  conditions : A → C
  harmony : C → X → Prop
  concept : A → X → Prop
  aim : A → X → Prop
  charm : A → X → Prop

def Disinterested (t : Taste A X C) (a : A) (x : X) :=
  t.actual a x true ↔ t.actual a x false

def Pure (t : Taste A X C) (a : A) (x : X) :=
  t.actual a x true ∧ Disinterested t a x ∧ ¬ t.concept a x ∧
    ¬ t.aim a x ∧ ¬ t.charm a x

/- §§6–9。Disinterested 只检验快感在利害变换前后是否一致。
OughtAssent 依据表象能力的协调解释赞同要求。参 §§37–38，AA V 289–291。 -/
def Common (t : Taste A X C) := ∀ a b, t.conditions a = t.conditions b

def OughtAssent (t : Taste A X C) (a : A) (x : X) :=
  t.harmony (t.conditions a) x

/-- AA V 211–213. If feeling free leaves the judge unable to find a private ground and this
leads to presuming a shared ground, both attitudes follow. -/
theorem presumptiveGround :
    ∀ (X : Type) (feelsFree findsNoPrivateGround presumesCommonGround : X → Prop), (∀ (x : X),
      (feelsFree x) → (findsNoPrivateGround x)) → (∀ (x : X), (findsNoPrivateGround x) →
      (presumesCommonGround x)) → ∀ (x : X), (feelsFree x) → (findsNoPrivateGround x) ∧
      (presumesCommonGround x) := by
  intro X feelsFree findsNoPrivateGround presumesCommonGround h j x a
  exact ⟨h x a,j x (h x a)⟩

/- Accounted 中的四项由重建者列出。Pure 排除了前三项且保证实际快感。
在这个条件下，correct 与结论等价，见 RevisitKant.applicationUnderPurity。 -/
def Accounted (t : Taste A X C) (a : A) (x : X) :=
  t.charm a x ∨ t.aim a x ∨ t.concept a x ∨ t.harmony (t.conditions a) x

theorem freePlay {t : Taste A X C} {a : A} {x : X}
    (pure : Pure t a x) (correct : t.actual a x false → Accounted t a x) :
    OughtAssent t a x := by
  obtain ⟨pleasure,neutral,noConcept,noEnd,noCharm⟩ := pure
  have ground := correct (neutral.mp pleasure)
  exact ((ground.resolve_left noCharm).resolve_left noEnd).resolve_left noConcept

/- §§18–22，共通感作为理想规范。仅在共同条件下搬移判断根据，
不把要求改写成实际同意，也不改变被评判的对象。 -/
def Exemplary (t : Taste A X C) (x : X) := ∀ b, OughtAssent t b x

theorem commonSense {t : Taste A X C} {a : A} {x : X} (same : Common t)
    (suitable : OughtAssent t a x) : Exemplary t x := by
  intro b
  change t.harmony (t.conditions b) x
  rw [same b a]
  exact suitable

/- §§23–27，第 86 页。沿用第一批判有限把握序列的构造，区分可以
继续的 Auffassung 与一次 Zusammenfassung 的界限。只证明有一步
超越此界限；感性不适与理性愉悦如何相联仍是美学论证。 -/
theorem mathematicalSublime {back : X → X → Prop} {x : X}
    (continueAt : ∀ n y, KrV.Steps back x n y → ∃ z, back y z)
    (comprehend : Nat → Prop) (limit : Nat) (bound : ∀ n, comprehend n → n ≤ limit) :
    ∃ n y, KrV.Steps back x n y ∧ ¬ comprehend n := by
  obtain ⟨y,h⟩ := KrV.indefinite continueAt (limit+1)
  exact ⟨limit+1,y,h,fun c => Nat.not_succ_le_self limit (bound _ c)⟩

/- §§28–29，第 101–109 页。设想身体抵抗自然威力时会失败，实际观看
又处于安全之中。这两种考量能同时成立。对理性理念的感受性另立为条件。 -/
structure Power where
  wouldOverwhelm : Prop
  safe : Prop
  afraid : Prop
  receptive : Prop

def Dynamic (p : Power) := p.wouldOverwhelm ∧ p.safe ∧ ¬ p.afraid ∧ p.receptive

/-- AA V 260–264. If safe contemplation makes these threatening sights attractive, their
appearance is threatening as well as attractive in the stated situation. -/
theorem safetyInViewing :
    ∀ (safe threateningAppearance attracts : Prop), (safe → threateningAppearance → attracts) →
      safe → threateningAppearance → threateningAppearance ∧ attracts := by
  intro safe threateningAppearance attracts h a b
  exact ⟨b,h a b⟩

/- §38，AA V 290 正文及注。康德要求共有主观条件，并须正确归摄这件对象。
本式以条件相等表示共有，以 correct 输入评判者本人的协调。可检查的是
在此解释下如何把协调推广至他人。康德还须说明何以有权要求赞同。 -/
theorem deduction {t : Taste A X C} {a : A} {x : X} (same : Common t)
    (pure : Pure t a x) (correct : t.actual a x false → Accounted t a x) :
    Exemplary t x ∧ ¬ t.concept a x :=
  ⟨commonSense same (freePlay pure correct),pure.2.2.1⟩

/-- §§41–42。判断的根据和随后对对象实存产生的兴趣分开记录。
对自然美的直接兴趣何以表明道德禀赋，第 164 页的主张未推出。 -/
theorem subsequentInterest {t : Taste A X C} {a : A} {x : X}
    (same : Common t) (pure : Pure t a x)
    (correct : t.actual a x false → Accounted t a x)
    (later : A → X → Prop) (interest : later a x) :
    Exemplary t x ∧ later a x ∧ Disinterested t a x :=
  ⟨(deduction same pure correct).1,interest,pure.2.1⟩

/- §§46–48，AA V 307、309–311。recipe 指足以按概念判定产品之美的制作程序。
rule 预设排除这种程序后可归于禀赋。§47 明说美的艺术也需要能按规则
学习的工艺。ordered 表示鉴赏对形式的约束。参见 RevisitKant.trainedWork。 -/
structure Art (X : Type) where
  fine : X → Prop
  recipe : X → Prop
  naturalGift : X → Prop
  ordered : X → Prop
  rule : ∀ x, fine x → recipe x ∨ naturalGift x
  noRecipe : ∀ x, fine x → ¬ recipe x
  taste : ∀ x, fine x → ordered x

theorem geniusAndTaste (a : Art X) {x : X} (beautiful : a.fine x) :
    a.naturalGift x ∧ a.ordered x :=
  ⟨(a.rule x beautiful).resolve_left (a.noRecipe x beautiful),a.taste x beautiful⟩

/-- AA V 338–341. If no determinate concept grounds the judgment of taste and some concept
grounds it, an indeterminate concept grounds it. -/
theorem conceptsInThesisAndAntithesis :
    ∀ (C : Type) (ground determinate : C → Prop), ¬(∃ (c : C), (ground c) ∧ (determinate c)) → (∃
      (c : C), (ground c)) → (∃ (c : C), (ground c) ∧ ¬determinate c) := by
  intro C ground determinate no someGround
  obtain ⟨c,g⟩ := someGround
  exact ⟨c,g,fun d => no ⟨c,g,d⟩⟩

/- §§58–60，第 253、256 页。象征转移反思的规则。只取第四项相似处：
鉴赏对每个主体有效的要求与道德律的普遍范围。对象与根据依旧有别。
第 258 页的范例教学及 §§51–54 艺术分类未进入证明。 -/
theorem symbol {I : Type} {t : Taste A X C} {a : A} {x : X}
    (same : Common t) (pure : Pure t a x)
    (correct : t.actual a x false → Accounted t a x)
    (l : KpV.Legislation A I) (law : KpV.Universal l.valid) :
    (∀ b, OughtAssent t b x ∧ ∀ i, l.valid b i) ∧
      ¬ t.concept a x ∧ KpV.FormAlone l.determines := by
  obtain ⟨claim,no⟩ := deduction same pure correct
  exact ⟨fun b => ⟨claim b,law b⟩,no,(KpV.autonomy l law).1⟩

/- §§61–66。外在用处、部分适合整体和部分相互形成是不同关系。
forms 表示对形成作出贡献，容许间接途径，双方的贡献可以在不同时间。
以能从一部分到达另一部分的非空路径表达相互形成。
这只抽取组织的一项结构特征。 -/
structure Product (X : Type) where
  serves : X → Prop
  forms : X → X → Prop
  moves : X → X → Prop

def Contributes (d : Product X) (x y : X) :=
  ∃ n, KrV.Steps d.forms x (n+1) y

def Organized (d : Product X) :=
  (∀ x, d.serves x) ∧ ∀ x, ∃ y, y ≠ x ∧ Contributes d x y ∧ Contributes d y x

/-- §§65–66，若移除一个部分的全部向外形成关系，原组织条件不再成立。
以下给出这一反证所需的必要条件。 -/
theorem formativeRole {d : Product X} (org : Organized d) (x : X) :
    d.serves x ∧ ∃ y, d.forms x y := by
  obtain ⟨_,_,⟨n,path⟩,_⟩ := org.2 x
  have leaves : ∀ m y, KrV.Steps d.forms x m y → m ≠ 0 → ∃ z, d.forms x z := by
    intro m y p
    induction p with
    | beginAt => exact fun no => False.elim (no rfl)
    | @more i a b p edge ih =>
      intro _
      cases i with
      | zero => cases p; exact ⟨b,edge⟩
      | succ i => exact ih (Nat.succ_ne_zero i)
  exact ⟨org.1 x,leaves _ _ path (Nat.succ_ne_zero n)⟩

/-- §65，第 288–289 页，表轮传动与组织形成。
反例中的两个齿轮相互带动，所有零件都起作用。 -/
def watch : Product Bool := ⟨fun _ => True,fun _ _ => False,fun x y => x ≠ y⟩

theorem watchIsNotOrganized :
    (∀ x, watch.serves x) ∧ watch.moves false true ∧ watch.moves true false ∧
      ¬ Organized watch := by
  refine ⟨fun _ => True.intro,Bool.noConfusion,Bool.noConfusion,?_⟩
  intro org
  obtain ⟨_,h⟩ := (formativeRole org false).2
  exact h

/-- 结构上的相互形成可以有模型。这个模型不给具体自然物的经验解释。 -/
def reciprocalParts : Product Bool := ⟨fun _ => True,fun x y => x ≠ y,fun _ _ => False⟩

theorem reciprocalOrganization : Organized reciprocalParts := by
  have xy : reciprocalParts.forms false true := Bool.noConfusion
  have yx : reciprocalParts.forms true false := Bool.noConfusion
  have a : Contributes reciprocalParts false true := ⟨0,.more .beginAt xy⟩
  have b : Contributes reciprocalParts true false := ⟨0,.more .beginAt yx⟩
  refine ⟨fun _ => True.intro,?_⟩
  intro x
  cases x with
  | false => exact ⟨true,yx,a,b⟩
  | true => exact ⟨false,xy,b,a⟩

/- §§67–78，第 309–312、346 页。把两条反思准则都改成关于
机械生成的对象命题即矛盾。保留反思层次时，可以对每一物探求机制，
同时要求对组织体探求目的联系。区别「须探求」和「已经充分解释」。 -/
theorem constitutiveConflict {P : Type} (mechanicallyPossible : P → Prop)
    (thesis : ∀ p, mechanicallyPossible p)
    (antithesis : ∃ p, ¬ mechanicallyPossible p) : False := by
  obtain ⟨p,no⟩ := antithesis
  exact no (thesis p)

structure Inquiry (X : Type) where
  investigate : Product X → Prop
  ends : Product X → Prop
  sufficient : Product X → Prop
  mechanism : ∀ d, investigate d
  limits : ∀ d, Organized d → ¬ sufficient d
  reflect : ∀ d, Organized d → ¬ sufficient d → ends d

theorem reflectiveMaxims (q : Inquiry X) {d : Product X} (h : Organized d) :
    q.investigate d ∧ q.ends d ∧ ¬ q.sufficient d :=
  ⟨q.mechanism d,q.reflect d h (q.limits d h),q.limits d h⟩

/- §§79–81，第 362 页。取相同的研究准则，分别用于钟表与相互形成的
部分系统。把充分性恰好定为未满足组织条件，纯用于检验相容性。 -/
theorem continuedMechanism :
    ∃ q : Inquiry Bool, (∀ d, q.investigate d) ∧ q.ends reciprocalParts ∧
      ¬ q.sufficient reciprocalParts ∧ q.sufficient watch := by
  let q : Inquiry Bool := {
    investigate := fun _ => True
    ends := Organized
    sufficient := fun d => ¬ Organized d
    mechanism := fun _ => True.intro
    limits := fun _ h no => no h
    reflect := fun _ h _ => h }
  have result := reflectiveMaxims q reciprocalOrganization
  exact ⟨q,q.mechanism,result.2.1,result.2.2,watchIsNotOrganized.2.2.2⟩

/- AA V 434。requires 记以另一目的为条件。 -/
def FinalEnd (requires : X → X → Prop) (x : X) := ¬ ∃ y, y ≠ x ∧ requires x y

/-- AA V 431, 434–436. If ends considered in nature require another end as condition, an
unconditioned final end cannot be one of them. -/
theorem finalEndUnconditioned :
    ∀ (X : Type) (requires : X → X → Prop) (natural : X → Prop), (∀ (x : X), (natural x) → (∃ (y :
      X), y ≠ x ∧ (requires x y))) → (∀ (x : X), (FinalEnd requires x) → ¬natural x) := by
  intro X requires natural h x e n
  exact e (h x n)

/- §§85–91，第 399–405、421–425、458 页。即使物理目的论与一个
道德作者的假设相容，只要同一组理论容许的设想还包括一个无此作者的
情形，就不能由理论根据推出该作者。伦理神学另从第二批判的目的条件
取得实践信念。第 476 页的类比没有给出上帝自身的直观。 -/
theorem moralProof {I : Type} {l : KpV.Legislation A I} {p : KpV.Project W}
    {o : KpV.Order W} {r : KpV.Progress W}
    (h : KpV.Highest l p o r) (law : KpV.Universal l.valid)
    (undecided : ∃ w, p.speculative w ∧ ¬ o.throughAuthor w) :
    KrV.Faith (KpV.Need p o.throughAuthor) (∀ w, p.speculative w → o.throughAuthor w) ∧
    (∃ w, p.speculative w ∧ o.throughAuthor w) ∧ KpV.FormAlone l.determines := by
  have requirement := (KpV.postulates h law).2.1
  exact ⟨KpV.practicalFaith requirement undecided,KpV.primacy requirement,
    (KpV.autonomy l law).1⟩

/-- §§87–91。实际代入上卷两个设想，检查实践信念、普遍法则及
理论上开放的相反判断能否在同一模型中成立。 -/
theorem moralProofModel :
    KrV.Faith (KpV.Need KpV.possibleOrders KpV.distribution.throughAuthor)
      (∀ w, KpV.possibleOrders.speculative w → KpV.distribution.throughAuthor w) ∧
    ¬ KpV.NaturalNecessity KpV.distribution := by
  have law : KpV.Universal KpV.pureLaw.valid := fun _ _ => True.intro
  have alt : ∃ w, KpV.possibleOrders.speculative w ∧ ¬ KpV.distribution.throughAuthor w :=
    ⟨false,True.intro,Bool.noConfusion⟩
  have mismatch : ∃ w, KpV.distribution.natural w ∧ KpV.distribution.virtuous w ∧
      ¬ KpV.distribution.adequate w := ⟨false,True.intro,True.intro,Bool.noConfusion⟩
  exact ⟨(moralProof KpV.highestModel law alt).1,
    (KpV.antinomy KpV.distribution mismatch (fun _ author _ => author)).2.1⟩

end KU
end PhilosophyLean.KantCritiques


namespace PhilosophyLean.KantCritiques.KrV.Review

/- A 序影像 0013–0014。经验上的追问每次能再进一层。复用原模块的
Steps（有限回溯）及 indefinite。额外要求每一步严格增加一个深度，
以免把原地反复也计作获得更远的条件。 -/
theorem farther {X : Type} {r : X → X → Prop} {a : X}
    (d : X → Nat) (up : ∀ x y, r x y → d x < d y)
    (more : ∀ n x, Steps r a n x → ∃ y, r x y) :
    ∀ bound, ∃ x, Steps r a (bound+1) x ∧ bound < d x := by
  have deep : ∀ n x, Steps r a n x → n ≤ d x := by
    intro n x path
    induction path with
    | beginAt => exact Nat.zero_le _
    | more _ edge ih => exact Nat.lt_of_le_of_lt ih (up _ _ edge)
  intro b
  obtain ⟨x,p⟩ := indefinite (start := a) (back := r) more (b+1)
  exact ⟨x,p,deep _ x p⟩

/-- AA IV 7. Kant explains why the business of reason remains unfinished as long as it
proceeds in this way. The proof extends finite inquiries without assigning a depth or
collecting their objects into a completed series. -/
theorem furtherCondition :
    ∀ (X : Type) (r : X → X → Prop) (a : X), (∀ (n : Nat) (x : X), (Steps r a n x) → (∃ (y : X),
      (r x y))) → (∀ (n : Nat), ∃ (x y : X), (Steps r a n x) ∧ (r x y) ∧ (Steps r a (n + 1) y)) := by
  intro X r a nextStep n
  obtain ⟨x,h⟩ := indefinite (start := a) (back := r) nextStep n
  obtain ⟨y,xy⟩ := nextStep n x h
  exact ⟨x,y,h,xy,.more h xy⟩

/- A2，B 导论 II 1244–1258、§2 第 1949–1966 行。剥去经验性状
按有限操作列处理。保留空间是各步的保存条件，不能从“剥去”一词读出。
同一剩余项在两种来源标注中相同；来源须另靠发生依赖论证。 -/
def strip {X : Type} (edits : List (X → X)) (x : X) := edits.foldl (fun z f => f z) x

theorem residue {X : Type} (P : X → Prop) (edits : List (X → X))
    (keep : ∀ f, f ∈ edits → ∀ x, P x → P (f x)) (x : X) (hx : P x) :
    P (strip edits x) := by
  induction edits generalizing x with
  | nil => exact hx
  | cons f fs ih =>
    exact ih (fun g hg => keep g (List.mem_cons_of_mem _ hg)) (f x)
      (keep f (by simp) x hx)

/-- AA III 30. The witness is the result of the sequence of abstractions in the Introduction.
The premises specify the disappearance of the body and the retention of space. The argument
about the origin of the representation is taken up in the Transcendental Aesthetic. -/
theorem spaceAfterAbstraction :
    ∀ (R : Type) (body space : R → Prop) (edits : (List (R → R))) (r : R), (body r) → (space r) →
      (∀ (f : R → R), f ∈ edits → (∀ (u : R), (space u) → (space ((f u))))) → ¬(body ((strip edits
      r))) → (space ((strip edits r))) ∧ ¬(body ((strip edits r))) ∧ ¬(∀ (u : R), (space u) →
      (body u)) := by
  intro R body space edits r _ initial keep gone
  have stays := residue space edits keep r initial
  exact ⟨stays,gone,fun all => gone (all _ stays)⟩

/- §2 第一论证的额外力量。先行条件按严格根据次序表示。
若经验 e 须已用到空间 s，且从 e 取得 s 要求 e 先于 s，
则从任何一项这样的外部经验中抽取 s 都会有环。由此到排除一切
经验来源还需穷尽候选。这不是在时间上断言婴儿先有完整的空间知识。 -/
theorem noExtraction {X : Type} (prior : X → X → Prop)
    (trans : ∀ a b c, prior a b → prior b c → prior a c)
    (irr : ∀ a, ¬prior a a) (s : X) (external : X → Prop)
    (presupposes : ∀ e, external e → prior s e) :
    ¬ ∃ e, external e ∧ prior e s := by
  rintro ⟨e,out,back⟩
  exact irr s (trans s e s (presupposes e out) back)

/- AA III 167。固定同一个主体，some 标明规定是否成立，none 表示主体缺席。 -/
def changed (a b : Option Bool) := ∃ x y, a = some x ∧ b = some y ∧ x ≠ y

theorem noCreation (a : Option Bool) : ¬changed none a ∧ ¬changed a none := by
  constructor
  · rintro ⟨x,y,h,_,_⟩
    cases h
  · rintro ⟨x,y,_,h,_⟩
    cases h

/-- AA III 59. Kant's example keeps the object and place fixed. The formula extracts the need
for distinct times. Their order and the a priori character of the intuition are not derived. -/
theorem changeOfPlace :
    ∀ (X P T : Type) (atPlace : X → P → T → Prop) (x : X) (p : P) (s t : T), (atPlace x p s) →
      ¬atPlace x p t → s ≠ t ∧ ¬(∃ (u : T), (atPlace x p u) ∧ ¬atPlace x p u) := by
  intro X P T atPlace x p s t present absent
  exact ⟨fun eq => absent (eq ▸ present),fun ⟨_,h,n⟩ => n h⟩

/- AA III 166–168。相邻记录中的变易被认作事件是这个推导的一项前提。 -/
theorem persistenceToOrder {W R S : Type} {t : W → Stream R S}
    {u : ∀ w, Understanding (t w)} (k : ∀ w, Schema (u w))
    (route : ∀ w, Nonempty (Threefold (t w)) ∨ Nonempty (Apperception (t w)))
    (observed : W → Nat → Option Bool)
    (identify : ∀ w n, changed (observed w n) (observed w (n+1)) → (u w).event n) :
    Necessary (fun w => ∀ n, changed (observed w n) (observed w (n+1)) →
      ObjectiveOrder (k w) n) :=
  fun w n diff => (strictOrder k route).2 w n (identify w n diff)

end PhilosophyLean.KantCritiques.KrV.Review

namespace PhilosophyLean.KantCritiques.KrV.Review

/-- AA IV 127–128, III 166. The choice of substratum comes before the choice of times. The
converse uses the admissibility of comparing a time with itself. -/
theorem oneSubstratumThroughout :
    ∀ (T S : Type) (present : T → S → Prop), (∃ (s : S), ∀ (t : T), (present t s)) ↔ (∃ (s : S), ∀
      (a b : T), (present a s) ∧ (present b s)) := by
  intro T S present
  constructor
  · rintro ⟨s,all⟩
    exact ⟨s,fun a b => ⟨all a,all b⟩⟩
  · rintro ⟨s,both⟩
    exact ⟨s,fun t => (both t t).1⟩

/- 若一个参考时点可用的候选者中有一项能取代其他所有候选者
所承担的各个比较，就能把逐对见证合并。这里不要求物质只有一种。
“取代”要求该项在被替代者出现的每一时点都出现。 -/
theorem referenceCriterion {T S : Type} (appears : T → S → Prop) (ref : T)
    (pairs : ∀ t, JointAnchor appears ref t) :
    (∃ s, ∀ t, appears t s) ↔
    (∃ s, appears ref s ∧ ∀ b, appears ref b → ∀ t, appears t b → appears t s) := by
  constructor
  · rintro ⟨s,h⟩
    exact ⟨s,h ref,fun _ _ t _ => h t⟩
  · rintro ⟨s,_,cover⟩
    refine ⟨s,fun t => ?_⟩
    obtain ⟨b,atRef,atT⟩ := pairs t
    exact cover b atRef t atT

/-- 参考时点只有一个候选者时，不再需要额外的覆盖论证。 -/
theorem oneAtReference {T S : Type} (appears : T → S → Prop) (ref : T)
    (pairs : ∀ t, JointAnchor appears ref t)
    (unique : ∀ b c, appears ref b → appears ref c → b = c) :
    ∃ s, ∀ t, appears t s := by
  apply (referenceCriterion appears ref pairs).mpr
  obtain ⟨s,hs,_⟩ := pairs ref
  exact ⟨s,hs,fun b hb _ h => (unique b s hb hs) ▸ h⟩

end PhilosophyLean.KantCritiques.KrV.Review

namespace PhilosophyLean.KantCritiques.KU.Cause
open PhilosophyLean.KantCritiques.KrV

/-- AA V 181–182. If alterations of bodies fall under alteration in general and all alteration
requires a cause, so does each alteration of a body. -/
theorem alterationOfSubstance :
    ∀ (X : Type) (alterationOfBody alteration hasCause : X → Prop), (∀ (x : X), (alterationOfBody
      x) → (alteration x)) → (∀ (x : X), (alteration x) → (hasCause x)) → ∀ (x : X),
      (alterationOfBody x) → (hasCause x) := by
  intro X alterationOfBody alteration hasCause h j x a
  exact j x (h x a)

/-- AA V 181–182. Given the requirement of an external cause for bodily motion, each such
motion has an external cause and hence a cause. -/
theorem bodilyMotion :
    ∀ (X : Type) (bodilyMotion hasExternalCause hasCause : X → Prop), (∀ (x : X), (bodilyMotion x)
      → (hasExternalCause x)) → (∀ (x : X), (hasExternalCause x) → (hasCause x)) → ∀ (x : X),
      (bodilyMotion x) → (hasExternalCause x) ∧ (hasCause x) := by
  intro X bodilyMotion hasExternalCause hasCause h j x a
  exact ⟨h x a,j x (h x a)⟩

/-- AA V 181–182. If the further determination of body is knowable a priori and such knowledge
requires no further experience, this need for no further experience coexists with the empirical
origin of the given concept of body. -/
theorem priorConcept :
    ∀ (furtherDeterminationKnowableAPriori needsNoFurtherExperience conceptEmpirical : Prop),
      (furtherDeterminationKnowableAPriori → needsNoFurtherExperience) → furtherDeterminationKnowableAPriori → conceptEmpirical
      → conceptEmpirical ∧ needsNoFurtherExperience := by
  intro furtherDeterminationKnowableAPriori needsNoFurtherExperience conceptEmpirical h a c
  exact ⟨c,h a⟩

end PhilosophyLean.KantCritiques.KU.Cause


namespace PhilosophyLean.KantCritiques.KpV.Preface

/- 1788 年初版序言 [3]–5，导论 [29]–32。这里讨论足以规定意志的
根据，不要求行动已产生预想的物理效果。原模型的 Universal 只表达
法则对主体与好恶变动的普遍效力。把它用作道德律的一项必要条件。 -/
variable {A I X W : Type}

theorem againstMonopoly (l : Legislation A I) (law : Universal l.valid) :
    (∃ g, l.determines g ∧ g = .form) ∧
    ¬ (∀ g, l.determines g → g = .matter) := by
  obtain ⟨g,h⟩ := l.determinate
  have e := ((autonomy l law).1 g).mp h
  exact ⟨⟨g,h,e⟩, fun all => Ground.noConfusion (e.symm.trans (all g h))⟩

/- 序言第 5、9–10 页及注，对读 §§5–6 第 51–53 页。
同一主体及其一次行动固定。legislates 指足以作为意志之法则的根据，
antecedent 指作为时间中事件考察该行动时的自然原因。两者的外延
先不作相同或相异的设定。realizes 把实际根据与旧模型的分类接合。 -/
structure Account (A I X : Type) where
  rule : Legislation A I
  legislates : X → Prop
  kind : X → Ground
  realizes : ∀ g, rule.determines g ↔ ∃ x, legislates x ∧ kind x = g
  appears : X → Prop
  antecedent : X → Prop
  natural : ∀ x, antecedent x → appears x

/-- §5 形式的表象只由理性给出。限定在它作为立法根据时。 -/
def RationalForm (c : Account A I X) :=
  ∀ x, c.legislates x → c.kind x = .form → ¬ c.appears x

/-- §6 准则的质料只能经验地给出。 -/
def SensibleMatter (c : Account A I X) :=
  ∀ x, c.legislates x → c.kind x = .matter → c.appears x

/-- 第 51、173 页。只取超验自由的消极规定，排除把任何显象
当作意志立法的充分根据。这里尚无理知原因如何产生效果的理论。 -/
def Free (c : Account A I X) := ∀ x, c.legislates x → ¬ c.appears x

theorem fromForm (c : Account A I X) (r : RationalForm c)
    (f : FormAlone c.rule.determines) : Free c := by
  intro x hx
  exact r x hx ((f (c.kind x)).mp ((c.realizes _).mpr ⟨x,hx,rfl⟩))

theorem fromFreedom (c : Account A I X) (s : SensibleMatter c)
    (free : Free c) : FormAlone c.rule.determines := by
  apply (reciprocal c.rule.determinate).mpr
  intro h
  obtain ⟨x,hx,m⟩ := (c.realizes .matter).mp h
  exact free x hx (s x hx m)

/- 第 5 页注末句。由无自由排除法则。根据关系仅取其必要条件，
不能把充分性或时间次序读进以下反事实的逐情形检验。 -/
theorem ratioEssendi (c : Account A I X) (r : RationalForm c)
    (no : ¬ Free c) : ¬ Universal c.rule.valid :=
  fun law => no (fromForm c r (autonomy c.rule law).1)

/-- KpV, AA V 4 n. The condition on taking ourselves to be justified is
Kant's premise. In the absence of prior clear thought of the moral law,
the consistency of the concept of freedom does not suffice for that judgment. -/
theorem groundsForAssumingFreedom
    (lawClearlyThoughtFirst takesSelfJustified conceptOfFreedomConsistent : Prop)
    (preface : ¬ lawClearlyThoughtFirst → ¬ takesSelfJustified)
    (consistent : conceptOfFreedomConsistent)
    (withoutLaw : ¬ lawClearlyThoughtFirst) :
    ¬ (conceptOfFreedomConsistent → takesSelfJustified) := by
  intro sufficient
  exact preface withoutLaw (sufficient consistent)

/- 第 9–10 页及注，参第 169–175 页。同一行动只要有自然前因，
把它的每一自然前因同时当作立法根据便与法则冲突。还给出立法根据
存在且不是自然前因的结论。 -/
theorem twoStandpoints (c : Account A I X) (r : RationalForm c)
    (law : Universal c.rule.valid) (event : ∃ x, c.antecedent x) :
    (∃ x, c.legislates x ∧ ¬ c.antecedent x) ∧
    (∃ y, c.antecedent y ∧ ¬ c.legislates y) ∧
    ¬ (∀ x, c.antecedent x → c.legislates x) := by
  have free := fromForm _ r (autonomy _ law).1
  obtain ⟨g,h⟩ := c.rule.determinate
  obtain ⟨x,hx,_⟩ := (c.realizes g).mp h
  obtain ⟨y,hy⟩ := event
  have no : ¬ c.legislates y := fun l => free y l (c.natural y hy)
  exact ⟨⟨x,hx,fun a => free x hx (c.natural x a)⟩,⟨y,hy,no⟩,fun all => no (all y hy)⟩

/-- AA V 6. Kant applies the two laws to one human subject. The identity of that subject is a
premise of the note on page 6. -/
theorem oneSubjectOfBothCausalities :
    ∀ (X : Type) (freeCausality naturalMechanism inPureConsciousness inEmpiricalConsciousness : X
      → Prop), (∀ (x : X), (freeCausality x) → (inPureConsciousness x)) → (∀ (x : X),
      (naturalMechanism x) → (inEmpiricalConsciousness x)) → (∃ (x : X), (freeCausality x) ∧
      (naturalMechanism x)) → ∃ (x : X), (freeCausality x) ∧ (naturalMechanism x) ∧
      (inPureConsciousness x) ∧ (inEmpiricalConsciousness x) := by
  intro X freeCausality naturalMechanism inPureConsciousness inEmpiricalConsciousness free natural both
  obtain ⟨x,a,b⟩ := both
  exact ⟨x,a,b,free x a,natural x b⟩

/-- AA V 29–30. The two starting points and the two proposed routes to knowledge of freedom
are those of the remark to section 6. -/
theorem consciousnessOfTheLawComesFirst :
    ∀ (beginsWithFreedom immediateFreedom derivedFromExperience beginsWithLaw : Prop),
      (beginsWithFreedom → immediateFreedom ∨ derivedFromExperience) → (¬immediateFreedom) →
      (¬derivedFromExperience) → (beginsWithFreedom ∨ beginsWithLaw) → beginsWithLaw := by
  intro beginsWithFreedom immediateFreedom derivedFromExperience beginsWithLaw routes indirect noExperience first
  exact first.elim (fun f => False.elim ((routes f).elim indirect noExperience)) id

/- 第 5–7 页。对读后文的最高善论证。两项条件须同时满足。
理论未定的反向设想单列，不能把这种未定算作实践要求的推论。 -/
theorem objectConditions {l : Legislation A I} {p : Project W}
    {o : Order W} {s : Progress W} (h : Highest l p o s)
    (law : Universal l.valid)
    (alt : ∃ w, p.speculative w ∧ ¬ (Continuance s w ∧ o.throughAuthor w)) :
    KrV.Faith (Need p (fun w => Continuance s w ∧ o.throughAuthor w))
      (∀ w, p.speculative w → Continuance s w ∧ o.throughAuthor w) ∧
    (∃ w, p.speculative w ∧ Continuance s w ∧ o.throughAuthor w) := by
  obtain ⟨life,author,both⟩ := postulates h law
  exact ⟨practicalFaith (p := p) (q := fun w => Continuance s w ∧ o.throughAuthor w)
    (fun w a => ⟨life w a,author w a⟩) alt,both⟩

/- 第 12–13 页指向分析论末，对读第 169–175 页。固定既往状态，
逐次考察由先在状态决定的内在表象，最后一次表象决定行动。自然数
只取任意有限的一段；相同状态产生同一后继是自然必然性的模型前提。
拒绝在既往完全相同的经验进程中改换行为，未裁断理知意义的可归责性。 -/
theorem innerSequence {S : Type} (state : W → Nat → S) (act : W → Bool) (n : Nat)
    (step : ∀ u v i, state u i = state v i → state u (i+1) = state v (i+1))
    (internal : ∀ u v, state u n = state v n → act u = act v)
    (w : W) (done : act w = true) :
    ¬ ∃ v, state w 0 = state v 0 ∧ act v = false := by
  intro ⟨v,start,omitted⟩
  have agree : ∀ i, state w i = state v i := by
    intro i
    induction i with
    | zero => exact start
    | succ j ih => exact step w v j ih
  exact Bool.noConfusion (done.symm.trans ((internal w v (agree n)).trans omitted))

end PhilosophyLean.KantCritiques.KpV.Preface


namespace PhilosophyLean.KantCritiques.KU.Reflection

variable {X : Type}

/- 序言 VII。给出一条客观规则，尚须判断此例是否属于该规则。
把这一要求一律交由下一条客观规则裁定，是本处专门检验的方案。
若它可迭代于每次裁定，就不存在统一的有限步数上界。 -/
theorem ruleRegress {review : X → X → Prop} {start : X}
    (again : ∀ x, ∃ y, review x y) :
    ¬ ∃ bound : Nat, ∀ n x, KrV.Steps review start n x → n ≤ bound := by
  intro ⟨bound,limit⟩
  obtain ⟨x,h⟩ := KrV.indefinite (back := review) (start := start)
    (fun _ x _ => again x) (bound + 1)
  exact Nat.not_succ_le_self bound (limit _ x h)

/- 导论 IV–V。X 包括特殊法则和候选的较高经验原则。
r a b 表示 b 能归在 a 之下。仅抽取同一层级关系可反复向上
使用的情形。每次考察的材料有限，未固定原则数目的上限。 -/
def FiniteUnity (r : X → X → Prop) :=
  ∀ xs : List X, Systematic r (fun x => x ∈ xs)

def CommonHigher (r : X → X → Prop) :=
  ∀ a b, ∃ c, r c a ∧ r c b

/- XXXI、XXXIII–XXXV。若任意有限组都能纳入一个联系中，
任意两条就必须容许共同上位者。反向依赖归属可传递的补设。
合并已有原则和新项时，可以更换上位者而保留已解释的诸项。 -/
theorem finiteCriterion {r : X → X → Prop} (seed : X)
    (inherit : ∀ a b c, r a b → r b c → r a c) :
    FiniteUnity r ↔ CommonHigher r := by
  constructor
  · intro all a b
    obtain ⟨c,h⟩ := all [a,b]
    exact ⟨c,h a (by simp),h b (by simp)⟩
  · intro join xs
    induction xs with
    | nil => exact ⟨seed,fun x hx => by simp at hx⟩
    | cons x xs ih =>
      obtain ⟨a,old⟩ := ih
      obtain ⟨c,ca,cx⟩ := join a x
      refine ⟨c,?_⟩
      intro y hy
      cases List.mem_cons.mp hy with
      | inl eq => exact eq.symm ▸ cx
      | inr mem => exact inherit c a y ca (old y mem)

/- XXXI–XXXV。对可设想的研究进程作两项补设：准许继续纳入
任一材料而不放弃已解释的项，且同一阶段要能把这些项联系起来。
下一阶段可以改换解释。由这两项推出每批材料的统一条件。
这里量化的是可设想的接续，未要求现实的研究总能取得进展。 -/
def PossibleInquiry (r : X → X → Prop) :=
  ∃ (S : Type) (_ : S) (included : S → X → Prop),
    (∀ s x, ∃ t, included t x ∧ ∀ y, included s y → included t y) ∧
    (∀ s, ∃ a, ∀ y, included s y → r a y)

theorem inquiryCriterion {r : X → X → Prop} :
    PossibleInquiry r ↔ FiniteUnity r := by
  constructor
  · intro plan
    obtain ⟨S,start,included,extend,link⟩ := plan
    intro xs
    have reach : ∃ s, ∀ y, y ∈ xs → included s y := by
      induction xs with
      | nil => exact ⟨start,fun y hy => by simp at hy⟩
      | cons x xs ih =>
        obtain ⟨s,old⟩ := ih
        obtain ⟨t,newItem,keep⟩ := extend s x
        refine ⟨t,?_⟩
        intro y hy
        cases List.mem_cons.mp hy with
        | inl eq => exact eq.symm ▸ newItem
        | inr mem => exact keep y (old y mem)
    obtain ⟨s,h⟩ := reach
    obtain ⟨a,k⟩ := link s
    exact ⟨a,fun y hy => k y (h y hy)⟩
  · intro unity
    refine ⟨List X,[],fun xs x => x ∈ xs,?_,unity⟩
    intro xs x
    exact ⟨x :: xs,List.Mem.head _,fun _ h => List.Mem.tail _ h⟩

/-- AA V 180–186. If adopting a law from elsewhere would make judgment determining and its use
here is merely reflective, it cannot take such a law from elsewhere. -/
theorem principleForReflection :
    ∀ (borrowed determining merelyReflective : Prop), (borrowed → determining) → (merelyReflective
      → ¬determining) → merelyReflective → ¬borrowed := by
  intro borrowed determining merelyReflective h j c a
  exact j c (h a)

/-- AA V 180–186. If a law for reflection is given to judgment itself and is not prescribed to
nature, both qualifications hold of the law of specification. -/
theorem lawOfSpecification :
    ∀ (X : Type) (lawForReflection givenToJudgment prescribedToNature : X → Prop), (∀ (x : X),
      (lawForReflection x) → (givenToJudgment x)) → (∀ (x : X), (lawForReflection x) →
      ¬prescribedToNature x) → ∀ (x : X), (lawForReflection x) → (givenToJudgment x) ∧
      ¬prescribedToNature x := by
  intro X lawForReflection givenToJudgment prescribedToNature h j x a
  exact ⟨h x a,j x a⟩

/-- AA V 180–186. On the assumption of a common principle allowing passage across genera,
passage and the higher unity it makes possible are both envisaged. -/
theorem generaAndSpecies :
    ∀ (commonPrinciple passageToOtherGenera higherUnity : Prop), (commonPrinciple →
      passageToOtherGenera) → (passageToOtherGenera → higherUnity) → commonPrinciple →
      passageToOtherGenera ∧ higherUnity := by
  intro commonPrinciple passageToOtherGenera higherUnity h j a
  exact ⟨h a,j (h a)⟩

end PhilosophyLean.KantCritiques.KU.Reflection


namespace PhilosophyLean.KantCritiques.KrV.Review

/-- 辅助引理。若一处前提皆真，结论在另一处为假，便可沿论证找出一项在后一处为假的前提。 -/
theorem disputedGround {W : Type} {base : (W → Prop) → Prop} {p : W → Prop}
    {u v : W} (given : ∀ q, base q → q u) (arg : Argument base p) (no : ¬ p v) :
    ∃ q, base q ∧ q u ∧ ¬ q v := by
  induction arg with
  | premise h => exact ⟨_,h,given _ h,no⟩
  | @infer a b _ _ left right =>
    by_cases h : a v
    · exact right (fun f => no (f h))
    · exact left h

/-- AA IV 7. The range of used is the principles to which reason has now had recourse. Kant
contrasts their lack of an empirical touchstone with the confirmation enjoyed by the initial
principles. -/
theorem recourseBeyondExperience :
    ∀ (P : Type) (used beyond testable : P → Prop), (∃ (p : P), (used p)) → (∀ (p : P), (used p) →
      (beyond p)) → (∀ (p : P), (beyond p) → ¬testable p) → (∃ (p : P), (used p) ∧ (beyond p)) ∧
      ¬(∃ (p : P), (used p) ∧ (testable p)) := by
  intro P used beyond testable someUsed passes noTest
  obtain ⟨p,h⟩ := someUsed
  refine ⟨⟨p,h,passes p h⟩,?_⟩
  rintro ⟨q,k,t⟩
  exact noTest q (passes q k) t

/-- AA IV 7. Kant takes contradiction to indicate a hidden error. We model both arguments by
premises and implication elimination. Under that restriction the fault has to occur among the
premises. The witness can depend on the evaluation. -/
theorem errorFromContradiction :
    ∀ (W : Type) (base : (W → Prop) → Prop) (p : W → Prop), (Argument base p) → (Argument base
      (fun (w : W) => ¬p w)) → (∀ (w : W), ∃ (q : W → Prop), (base q) ∧ ¬q w) := by
  intro W base p yes no w
  apply Classical.byContradiction
  intro absent
  have sound : ∀ q, base q → q w := fun q h => Classical.byContradiction (fun bad => absent ⟨q,h,bad⟩)
  have holds : ∀ q, Argument base q → q w := by
    intro q a
    induction a with
    | premise h => exact sound _ h
    | infer _ _ small large => exact large small
  exact holds _ no (holds _ yes)

/- B 导论 II 第 1250–1258 行，对读范畴表第 3490–3493 行、
第一类比第 6378–6395 行。X 表示思想中所区分的项，s 指向承载者。
依附项表示承载者的存在方式。此处未把样态当作另一个独立存在者。
用固定点表示自存角色。每项有指定承载者还不足以排除循环。 -/
def substanceRole {X : Type} (s : X → X) (x : X) :=
  s x = x ∨ (s x ≠ x ∧ s (s x) = s x)

theorem roleCriterion {X : Type} (s : X → X) :
    (∀ x, substanceRole s x) ↔ ∀ x, s (s x) = s x := by
  constructor
  · intro xh x
    exact (xh x).elim (fun h => congrArg s h) (fun h => h.2)
  · intro fixed x
    by_cases h : s x = x
    · exact Or.inl h
    · exact Or.inr ⟨h,fixed x⟩

/-- AA III 30. Kant speaks of inherence in a substance. Using a function for the bearer adds a
choice of one bearer for each item. The proof identifies the role played by that bearer when
the item inheres. -/
theorem bearerOfDependent :
    ∀ (X : Type) (s : X → X) (x : X), (substanceRole s x) → (s x) ≠ x → (∃ (y : X), (s x) = y ∧ y
      ≠ x ∧ (s y) = y) := by
  intro X s x role dep
  exact ⟨s x,rfl,dep,(role.resolve_left dep).2⟩

/- B 导论 II 第 1250–1258 行。补设每次删性状与取承载者可交换。
这允许承载者的表象同步简化。只保留析取，依附项可与承载者合并。
用既有 residue 做有限归纳，无须假定空间直观仍在。 -/
theorem retainRole {X : Type} (s : X → X) (edits : List (X → X))
    (comm : ∀ f, f ∈ edits → ∀ y, s (f y) = f (s y))
    (x : X) (hx : s (s x) = s x) : substanceRole s (strip edits x) := by
  have keep : ∀ f, f ∈ edits → ∀ y, s (s y) = s y → s (s (f y)) = s (f y) := by
    intro f hf y h
    rw [comm f hf y,comm f hf (s y),h]
  have fixed := residue (fun y => s (s y) = s y) edits keep x hx
  by_cases h : s (strip edits x) = strip edits x
  · exact Or.inl h
  · exact Or.inr ⟨h,fixed⟩

/-- AA III 30. Here objects ranges over admissible ways of thinking an object. Kant appeals to
the necessity with which the concept imposes itself. The second premise makes the inference
from that necessity to an a priori source explicit. -/
theorem unavoidableRole :
    ∀ (X : Type) (s : X → X) (objects : X → Prop) (aPriori : Prop), (∀ (x : X), (objects x) →
      (substanceRole s x)) → ((¬(∃ (x : X), (objects x) ∧ ¬substanceRole s x)) → aPriori) →
      aPriori := by
  intro X s objects aPriori must origin
  apply origin
  rintro ⟨x,obj,absent⟩
  exact absent (must x obj)

/- A 序影像 0021，B 导论 I–II 第 1179–1200 行。若所有获准的
原则均必然，证明可逐层达到上述确实性标准。反取单独以某项原则为
前提的论证，便可检验许可表本身。这个判准没有给出许可表的条目。 -/
theorem licenseTest {W : Type} (w : W) (L : (W → Prop) → Prop) :
    (∀ p, L p → Necessary p) ↔
    (∀ p (t : Ground w L p), Ground.Independent t → Ground.RequiredThroughout t) :=
  ⟨fun sound _ t => (Ground.sourceCriterion sound t).mpr,
   fun all p h => all p (.principle h) True.intro⟩

/- B 导论 II 第 1228–1235 行。即使把由反复伴随产生的期待加强到
每次都期待，两个相同的观察史和期待仍可对应于不同的后续事件。
所检验的是从这种习惯推出客观无例外性的一步。 -/
theorem habitualLink (n : Nat) :
    ∃ (follows : Bool → Nat → Prop) (expect : Bool → Nat → Prop),
    (∀ b i, i ≤ n → follows b i) ∧ (∀ b i, expect b i) ∧
    ¬ Settled (fun u v => (∀ i, i ≤ n → (follows u i ↔ follows v i)) ∧
      ∀ i, expect u i ↔ expect v i) (fun b => ∀ i, follows b i) := by
  obtain ⟨p,h,no⟩ := sampleLimit n
  let f := fun b : Bool => fun i => b = true ∨ p i
  refine ⟨f,fun _ _ => True,fun _ _ hi => Or.inr (h _ hi),fun _ _ => True.intro,
    separates (u:=true) (v:=false) ?_ (fun _ => Or.inl rfl) ?_⟩
  · exact ⟨fun i hi => ⟨fun _ => Or.inr (h i hi),fun _ => Or.inl rfl⟩,fun _ => Iff.rfl⟩
  · exact fun all => no (fun i => (all i).resolve_left Bool.noConfusion)

/-- AA III 7, III 11. Kant applies the opening diagnosis to metaphysics. Its repeated need to
start over is enough for this inference. The proof leaves open how disagreement about claims
bears on agreement about a common method. -/
theorem metaphysicalStandstill :
    ∀ (S : Type) (stalls retraces divided secure : S → Prop) (metaphysics : S), (∀ (s : S),
      (stalls s) ∨ (retraces s) ∨ (divided s) → ¬secure s) → ((stalls metaphysics) ∨ (retraces
      metaphysics)) → ¬secure metaphysics := by
  intro S stalls retraces divided secure metaphysics rule bad
  apply rule metaphysics
  exact bad.elim Or.inl (fun b => Or.inr (Or.inl b))

end PhilosophyLean.KantCritiques.KrV.Review


namespace PhilosophyLean.KantCritiques.KpV.Reading

open Preface
variable {A I X W S : Type}

/- 序言第 8–9 页及第 94–99 页。cause 仅指规定意志去实现表象对象的
因果性。第 96 页把它含在意志概念中，故 link 是文本前提。第 94、97 页
要求理论规定须有直观，人所能给的直观属感性。这里不把结果已实现算进去。 -/
theorem practicalCause (c : Account A I X) (r : RationalForm c)
    (law : Universal c.rule.valid) (cause intuition known : X → Prop)
    (link : ∀ x, c.legislates x → cause x)
    (needs : ∀ x, known x → intuition x)
    (sense : ∀ x, intuition x → c.appears x) :
    ∃ x, cause x ∧ c.legislates x ∧ ¬ c.antecedent x ∧ ¬ known x := by
  have free := fromForm c r (autonomy c.rule law).1
  obtain ⟨g,h⟩ := c.rule.determinate
  obtain ⟨x,hx,_⟩ := (c.realizes g).mp h
  exact ⟨x,link x hx,hx,fun a => free x hx (c.natural x a),
    fun k => free x hx (sense x (needs x k))⟩

/- 第 8、99 页的第二条路径。所需对象连同它的必要规定一起保留。
仅在同一设想中偶然共现的规定不得借用这个推论。 -/
theorem throughObject {l : Legislation A I} {p : Project W} {o : Order W}
    {s : Progress W} (h : Highest l p o s) (law : Universal l.valid)
    (q : W → Prop) (inseparable : ∀ w, Complete o w → q w) :
    Need p q ∧ ∃ w, p.speculative w ∧ q w := by
  have good := h.possible (h.promote (autonomy l law).1)
  have need : Need p q := fun w hw => inseparable w (good w hw)
  exact ⟨need,primacy need⟩

/-- AA V 4–5. The domain is confined to God and immortality as discussed in the preface.
Freedom has its own place as a condition of the law. -/
theorem practicalNeedOfTheObject :
    ∀ (X : Type) (conditionOfObject practicalNeed conditionOfLaw : X → Prop), (∀ (x : X),
      (conditionOfObject x) → (practicalNeed x)) → (∀ (x : X), (conditionOfObject x) →
      ¬conditionOfLaw x) → (∃ (x : X), (conditionOfObject x)) → ∃ (x : X), (practicalNeed x) ∧
      ¬conditionOfLaw x := by
  intro X conditionOfObject practicalNeed conditionOfLaw need scope ex
  obtain ⟨x,a⟩ := ex
  exact ⟨x,need x a,scope x a⟩

/- 第 54 页。把同一威胁下实践上可采取的答复和实际答复分开。
以至少一个可行答复满足全部有关要求解释应当所含的能，是重建补设。
第一问预期的趋生反应在第二问仅作为可考虑的另一答复。 -/
def CanRefuse (openTo falseWitness : W → Prop) :=
  ∃ w, openTo w ∧ ¬ falseWitness w

theorem refusal (openTo right falseWitness : W → Prop)
    (feasible : ∃ w, openTo w ∧ right w)
    (duty : ∀ w, right w → ¬ falseWitness w) :
    CanRefuse openTo falseWitness := by
  obtain ⟨w,hw,hr⟩ := feasible
  exact ⟨w,hw,duty w hr⟩

/-- AA V 30. Kant says the speaker may hesitate to predict his conduct. This instance takes
that hesitation as a premise. -/
theorem acknowledgementOfAbilityUnderThreat :
    ∀ (consciousOfDuty admitsCanRefuse recognizesFreedom assuresRefusal : Prop), (consciousOfDuty
      → admitsCanRefuse) → (consciousOfDuty → admitsCanRefuse → recognizesFreedom) →
      consciousOfDuty → (¬assuresRefusal) → admitsCanRefuse ∧ recognizesFreedom ∧ ¬assuresRefusal := by
  intro consciousOfDuty admitsCanRefuse recognizesFreedom assuresRefusal can freedom ought hesitant
  have b := can ought
  exact ⟨b,freedom ought b,hesitant⟩

/-- AA V 6, 95–96. The predicates apply to the subject as given to itself in inner intuition.
Pages 95–96 state the scope of determination in time. -/
theorem theThinkingSubjectInInnerIntuition :
    ∀ (X : Type) (givenInInnerIntuition appearance determinedInTime subjectToNaturalNecessity : X
      → Prop), (∀ (x : X), (givenInInnerIntuition x) → (appearance x)) → (∀ (x : X),
      (givenInInnerIntuition x) → (determinedInTime x)) → (∀ (x : X), (appearance x) →
      (determinedInTime x) → (subjectToNaturalNecessity x)) → ∀ (x : X), (givenInInnerIntuition x)
      → (appearance x) ∧ (subjectToNaturalNecessity x) := by
  intro X givenInInnerIntuition appearance determinedInTime subjectToNaturalNecessity appears timed natural x h
  exact ⟨appears x h,natural x (appears x h) (timed x h)⟩

/- 第 174–179 页。以同一人自取的原则怎样表现为性格来检验归责。
性格是按时点给出行为的整条函数。选项相异尚不足以使某次具体行为可免。
以某时点所有可采原则的表现完全相同构造反例。 -/
def Omissible (history : X → Nat → Bool) (adoptable : X → Prop) (i : Nat) :=
  ∃ x, adoptable x ∧ history x i = false

/-- AA V 96–97. The qualification about the same respect retains Kant’s distinction between a
temporal determination and the subject considered in itself. -/
theorem theSpiritualAutomaton :
    ∀ (X : Type) (determinedByInnerStates naturalNecessity transcendentallyFreeInThisRespect : X →
      Prop), (∀ (x : X), (determinedByInnerStates x) → (naturalNecessity x)) → (∀ (x : X),
      (naturalNecessity x) → ¬transcendentallyFreeInThisRespect x) → ∀ (x : X),
      (determinedByInnerStates x) → (naturalNecessity x) ∧ ¬transcendentallyFreeInThisRespect x := by
  intro X determinedByInnerStates naturalNecessity transcendentallyFreeInThisRespect natural excludes x h
  have b := natural x h
  exact ⟨b,excludes x b⟩

/- 第 175–177 页。判词只看此事是否出自此人自取的原则、当时是否
清醒、是否违法。回忆时点只能影响可回忆的范围。归属判据是解释性补设。 -/
def Censure (history : X → Nat → Bool) (adopted : A → X → Prop)
    (sane forbidden : Nat → Prop) (a : A) (i now : Nat) :=
  i ≤ now ∧ sane i ∧ forbidden i ∧ ∃ x, adopted a x ∧ history x i = true

theorem laterCensure (history : X → Nat → Bool) (adopted : A → X → Prop)
    (sane forbidden : Nat → Prop) (a : A) (i j k : Nat) (past : i ≤ j) (later : j ≤ k) :
    Censure history adopted sane forbidden a i j ↔ Censure history adopted sane forbidden a i k :=
  ⟨fun h => ⟨Nat.le_trans h.1 later,h.2⟩,fun h => ⟨past,h.2⟩⟩

/-- AA V 99. The attribution of freedom is supplied separately. The example presupposes an
extent of knowledge Kant takes hypothetically. -/
theorem predictionOfConduct :
    ∀ (knowsAllIncentives predictable attributedFreedom : Prop), (knowsAllIncentives →
      predictable) → knowsAllIncentives → attributedFreedom → predictable ∧ attributedFreedom := by
  intro knowsAllIncentives predictable attributedFreedom forecast knowledge free
  exact ⟨forecast knowledge,free⟩

/- 第 14–15 页。若人的特定情状影响义务分类，而批判只取各情状
共有的原则，就不存在只靠这个原则逐案给出分类的函数。差异实例要另证。 -/
theorem dutiesNeedContext {P D : Type} (principle : W → P) (division : W → D)
    {u v : W} (same : principle u = principle v) (diff : division u ≠ division v) :
    ¬ ∃ f : P → D, ∀ w, division w = f (principle w) := by
  intro ⟨f,h⟩
  exact diff ((h u).trans ((congrArg f same).trans (h v).symm))

/- 第 20–21 页注与第 117–118 页，表核初版影像 f0125，并与 AA V 66 第 16–36 行对读。
演说者与诗人对同一造词活动分别有不同的角色规范。只要相关道德条件
保持不变，至少一个角色的许可判定便不能等同于道德上的义务判定。 -/
theorem rolePermission (permit duty : A → Prop) {orator poet : A}
    (no : ¬ permit orator) (yes : permit poet) (same : duty orator ↔ duty poet) :
    ¬ ∀ a, permit a ↔ duty a := by
  intro all
  exact no ((all orator).mpr (same.mpr ((all poet).mp yes)))

/-- AA V 12–13. Kant locates the ground of necessary agreement in the objective validity of
the judgment. Existence of a valid judgment is a premise here. -/
theorem agreementGroundedInObjectiveValidity :
    ∀ (X : Type) (objectivelyValid judgmentGroundsNecessaryAgreement restsOnlyOnHabit : X → Prop),
      (∀ (x : X), (objectivelyValid x) → (judgmentGroundsNecessaryAgreement x)) → (∀ (x : X),
      (restsOnlyOnHabit x) → ¬objectivelyValid x) → (∃ (x : X), (objectivelyValid x)) → ∃ (x : X),
      (judgmentGroundsNecessaryAgreement x) ∧ ¬restsOnlyOnHabit x := by
  intro X objectivelyValid judgmentGroundsNecessaryAgreement restsOnlyOnHabit ground habit someValid
  obtain ⟨x,h⟩ := someValid
  exact ⟨x,ground x h,fun c => habit x c h⟩

/-- AA V 66. This is the third entry under quantity in the table. The two earlier entries
concern maxims and precepts. -/
theorem lawsAsObjectiveAndSubjectivePrinciples :
    ∀ (X : Type) (law objective subjective aPriori : X → Prop), (∀ (x : X), (law x) → (objective
      x) ∧ (subjective x)) → (∀ (x : X), (law x) → (aPriori x)) → ∀ (x : X), (law x) → (aPriori x)
      ∧ (objective x) ∧ (subjective x) := by
  intro X law objective subjective aPriori both prior x h
  exact ⟨prior x h,both x h⟩

end PhilosophyLean.KantCritiques.KpV.Reading


namespace PhilosophyLean.KantCritiques.KU.Discovery
open PhilosophyLean.KantCritiques.KU.Reflection

variable {A C X Y : Type}

/-- AA V 186–188. If agreement of perceptions with the categories involves no deliberate aim
and hence no perceptible effect on pleasure, this agreement exhibits both features. -/
theorem ordinaryAgreement :
    ∀ (agreementWithCategories proceedsWithoutIntention perceptibleEffectOnPleasure : Prop),
      (agreementWithCategories → proceedsWithoutIntention) → (proceedsWithoutIntention →
      ¬perceptibleEffectOnPleasure) → agreementWithCategories → proceedsWithoutIntention ∧
      ¬perceptibleEffectOnPleasure := by
  intro agreementWithCategories proceedsWithoutIntention perceptibleEffectOnPleasure h j a
  exact ⟨h a,j (h a)⟩

/-- AA V 186–188. If discovering unity among heterogeneous empirical laws fulfils the aim of
inquiry and such success brings perceptible pleasure, the discovery achieves both. -/
theorem discoveryOfAgreement :
    ∀ (X : Type) (unificationDiscovered aimAttained perceptiblePleasure : X → Prop), (∀ (x : X),
      (unificationDiscovered x) → (aimAttained x)) → (∀ (x : X), (aimAttained x) →
      (perceptiblePleasure x)) → ∀ (x : X), (unificationDiscovered x) → (aimAttained x) ∧
      (perceptiblePleasure x) := by
  intro X unificationDiscovered aimAttained perceptiblePleasure h j x a
  exact ⟨h x a,j x (h x a)⟩

/-- AA V 186–188. On the principle directing reflection to proceed as far as it can without
fixing an empirical limit, inquiry is to continue and that limit remains unsettled. -/
theorem reachOfReflection :
    ∀ (principleOfReflection followAsFarAsPossible fixesEmpiricalLimit : Prop),
      (principleOfReflection → followAsFarAsPossible) → (principleOfReflection →
      ¬fixesEmpiricalLimit) → principleOfReflection → followAsFarAsPossible ∧ ¬fixesEmpiricalLimit := by
  intro principleOfReflection followAsFarAsPossible fixesEmpiricalLimit h j a
  exact ⟨h a,j a⟩

/-- AA V 189–191. If spontaneous accord in apprehending form arouses pleasure and together
they indicate subjective purposiveness, accord brings pleasure and indicates such
purposiveness. -/
theorem accordInApprehension :
    ∀ (X : Type) (unforcedAccord arousesPleasure subjectivelyPurposive : X → Prop), (∀ (x : X),
      (unforcedAccord x) → (arousesPleasure x)) → (∀ (x : X), (unforcedAccord x) →
      (arousesPleasure x) → (subjectivelyPurposive x)) → ∀ (x : X), (unforcedAccord x) →
      (arousesPleasure x) ∧ (subjectivelyPurposive x) := by
  intro X unforcedAccord arousesPleasure subjectivelyPurposive h j x a
  exact ⟨h x a,j x a (h x a)⟩

/-- AA V 189–191. Given common subjective conditions as the ground for the claim on everyone,
the claim rests on shared conditions and refers to the subject. -/
theorem scopeOfReflection :
    ∀ (X : Type) (claimForEveryone restsOnCommonConditions refersToSubject : X → Prop), (∀ (x :
      X), (claimForEveryone x) → (restsOnCommonConditions x)) → (∀ (x : X),
      (restsOnCommonConditions x) → (refersToSubject x)) → ∀ (x : X), (claimForEveryone x) →
      (restsOnCommonConditions x) ∧ (refersToSubject x) := by
  intro X claimForEveryone restsOnCommonConditions refersToSubject h j x a
  exact ⟨h x a,j x (h x a)⟩

/-- AA V 195–196. If the effect prescribed through freedom is a final end that ought to exist
and this presupposes a condition in nature, the end ought to exist and its natural condition
must be presupposed. -/
theorem possibilityOfFinalEnd :
    ∀ (effectDueToFreedom finalEndOughtToExist naturalConditionPresupposed : Prop),
      (effectDueToFreedom → finalEndOughtToExist) → (finalEndOughtToExist →
      naturalConditionPresupposed) → effectDueToFreedom → finalEndOughtToExist ∧
      naturalConditionPresupposed := by
  intro effectDueToFreedom finalEndOughtToExist naturalConditionPresupposed h j a
  exact ⟨h a,j (h a)⟩

end PhilosophyLean.KantCritiques.KU.Discovery

namespace PhilosophyLean.KantCritiques.KrV.Trial

open Review

/-- AA IV 8. Kant gives the return to metaphysical assertions as a premise about thinking. The
inference records the scope of the qualification even for speakers who have changed their
vocabulary. -/
theorem popularDiction :
    ∀ (A C : Type) (professes thinks rewords : A → Prop) (asserts : A → C → Prop) (metaphysical :
      C → Prop), (∀ (a : A), (professes a) → (thinks a) → (∃ (c : C), (asserts a c) ∧
      (metaphysical c))) → (∀ (a : A), (professes a) → (rewords a) → ¬(∃ (c : C), (asserts a c) ∧
      (metaphysical c)) → ¬thinks a) := by
  intro A C professes thinks rewords asserts metaphysical returns a claims _ none thinking
  exact none (returns a claims thinking)

/-- AA IV 10, III 15. The same principle is under examination throughout. We give the unity
invoked in the A Preface the conditional form needed to transfer a failure of adequacy. -/
theorem reliabilityAcrossTasks :
    ∀ (Q : Type) (task adequate reliable : Q → Prop), (∀ (q : Q), (task q) → (reliable q) → (∀ (r
      : Q), (task r) → (adequate r))) → (∃ (r : Q), (task r) ∧ ¬adequate r) → (∀ (q : Q), (task q)
      → ¬reliable q) := by
  intro Q task adequate reliable unity fails q h safe
  obtain ⟨r,t,bad⟩ := fails
  exact bad (unity q h safe r t)

/-- AA IV 13–14. The A Preface distinguishes the task of finding the derivative concepts from
that of setting out all the principles. The proof concerns a stage at which one concept
remains to be found. -/
theorem derivedConcepts :
    ∀ (C : Type) (principle derived listed : C → Prop) (complete : Prop), (∀ (c : C), (principle
      c) → (listed c)) → (complete → (∀ (c : C), (derived c) → (listed c))) → (∃ (c : C), (derived
      c) ∧ ¬listed c) → ¬complete ∧ (∃ (c : C), (derived c) ∧ ¬listed c ∧ ¬principle c) := by
  intro C principle derived listed complete principles required missing
  obtain ⟨c,dc,gap⟩ := missing
  exact ⟨fun full => gap (required full c dc), c,dc,gap,fun h => gap (principles c h)⟩

/-- AA IV 11–12. The claim that the grounds at A92–93 may suffice on their own is Kant's.
Conditional on such an argument, each use of a premise survives a change in the reader's
assessment of the subjective deduction if those grounds remain available. -/
theorem objectiveGrounds :
    ∀ (W : Type) (grounds retained : (W → Prop) → Prop) (validity : W → Prop), (Argument grounds
      validity) → (∀ (p : W → Prop), (grounds p) → (retained p)) → (Argument retained validity) := by
  intro W grounds retained validity proof keep
  induction proof with
  | premise h => exact .premise (keep _ h)
  | infer _ _ a b => exact .infer a b

/-- AA III 13–14. The two predicates locate the unconditioned under the two considerations of
the same objects. We take Kant's proposed location as a premise and check its consequence for
the transfer of predicates. This does not establish the reality of the unconditioned. -/
theorem distinctionOfStandpoints :
    ∀ (X : Type) (asKnown inItself : X → Prop), (∃ (x : X), (inItself x)) → (∀ (x : X), ¬asKnown
      x) → (∃ (x : X), (inItself x) ∧ ¬asKnown x) ∧ ¬(∀ (x : X), (inItself x) → (asKnown x)) := by
  intro X asKnown inItself found barred
  obtain ⟨x,h⟩ := found
  exact ⟨⟨x,h,barred x⟩,fun transfer => barred x (transfer x h)⟩

open Sensibility Perception in
/-- AA III 23–25. Kant requires a permanent correlate for determining changes in
representations. The criterion here is the role of that correlate in dating one's existence.
The exclusion of representations from this role and the division into inner and outer are
premises. -/
theorem permanenceForDating :
    ∀ (R : Type) (s : (Sensibility R)) (p : (Perception s)) (standard inner representation : R →
      Prop) (dated : Prop), dated → (dated → (∃ (x : R), (perceived p x) ∧ (standard x))) → (∀ (x
      : R), (standard x) → (inner x) ∨ (outer s x)) → (∀ (x : R), (inner x) → (representation x))
      → (∀ (x : R), (standard x) → ¬representation x) → (∃ (x : R), (perceived p x) ∧ (standard x) ∧
      (outer s x) ∧ (Actual p x) ∧ (spatial s x) ∧
      (temporal s x)) := by
  intro R s p standard inner representation dated time need casesOf mental apart
  apply refutationB p standard time need
  intro x _ hx
  exact (casesOf x hx).resolve_left (fun h => apart x hx (mental x h))

/- B 1235–1244。沿分离推理的大前提回查实际采用的叶项。
   结论必然，则“若小前提则结论”也必然。此推论限定于既有
   证明树；未要求小前提必然，亦未把经验确定性预定为必然性。 -/
def MajorLeaf {W : Type} {w : W} {L : (W → Prop) → Prop} :
    {p : W → Prop} → Ground w L p → (W → Prop) → Prop
  | _, .observation _ _, _ => False
  | p, .principle _, q => q = p
  | _, .infer _ h, q => MajorLeaf h q

theorem necessaryLeaf {W : Type} {w : W} {L : (W → Prop) → Prop} {p : W → Prop}
    (t : Ground w L p) (hp : Necessary p) :
    ∃ q, MajorLeaf t q ∧ L q ∧ Necessary q := by
  induction t with
  | observation _ miss =>
    obtain ⟨v,no⟩ := miss
    exact False.elim (no (hp v))
  | principle h => exact ⟨_,rfl,h,hp⟩
  | infer _ _ _ ih => exact ih (fun v _ => hp v)

/-- AA III 34–35. Kant finds extension by attending to what is already thought in body. The
finite iteration spells out the containment condition on analysis. The marks selected at the
end need not exhaust the concept. -/
theorem analysisOfBody :
    ∀ (M : Type) (body : M → Prop) (extension weight : M), (body extension) → ¬body weight → (∀
      (steps : (List ((M → Prop) → M → Prop))), (∀ (f : (M → Prop) → M → Prop), f ∈ steps → (∀ (d
      : M → Prop), (Fits ((f d)) d))) → (body extension) ∧ (Fits ((strip steps body)) body) ∧
      ¬strip steps body weight) := by
  intro M body extension weight ext absent steps select
  have contained : Fits (strip steps body) body :=
    residue (fun d => Fits d body) steps
      (fun f hf d h m hm => h m (select f hf d m hm)) body (fun _ h => h)
  exact ⟨ext,contained,fun h => absent (contained weight h)⟩

end PhilosophyLean.KantCritiques.KrV.Trial

namespace PhilosophyLean.KantCritiques.KrV.Sequences

/- AA III 166。补证中假定与参照时刻相比较总能取到相同的在场者。 -/
theorem oneTime {T S : Type} (seen : T → S → Prop) (base : T)
    (joint : ∀ t, JointAnchor seen base t)
    (same : ∀ t u a b, seen base a → seen t a → seen base b → seen u b → a = b) :
    ∃ s, ∀ t, seen t s := by
  obtain ⟨s,h,_⟩ := joint base
  refine ⟨s,?_⟩
  intro t
  obtain ⟨r,hb,ht⟩ := joint t
  exact same t base r s hb ht h h ▸ ht

/-- AA IV 128, III 166. The later of the two times is sufficient. This is the step used to
combine bounds in the calculation for a finite list. -/
theorem lastAbsence :
    ∀ (S : Type) (p : Nat → S → Prop), (∀ (s : S) (i j : Nat), i ≤ j → ¬p i s → ¬p j s) → (∀ (a b
      : S) (m n : Nat), ¬p m a → ¬p n b → (∃ (k : Nat), ∀ (t : Nat), k ≤ t → ¬p t a ∧ ¬p t b)) := by
  intro S p gone a b m n na nb
  exact ⟨max m n,fun t h => ⟨gone a m t (Nat.le_trans (Nat.le_max_left _ _) h) na,gone b n t (Nat.le_trans (Nat.le_max_right _ _) h) nb⟩⟩

/-- AA IV 128–131. The two cases represent Kant’s house and downstream voyage. The forward
sequence runs from top to bottom for the house and from upstream to downstream for the ship.
Reversing the sequence is assessed for the same appearance. -/
theorem houseAndDownstreamShip :
    ∃ (order : Bool → Bool → Bool → Prop), (∀ (w : Bool), (order w false true)) ∧ (order false
      true false) ∧ ¬order true true false ∧ ¬(Settled (fun (u v : Bool) => (order u false true) ↔
      (order v false true)) (fun (w : Bool) => ¬order w true false)) := by
  let o : Bool → Bool → Bool → Prop := fun w a b => a ≠ b ∧ (a = false ∨ w = false)
  have normal : ∀ w, o w false true := fun _ => ⟨Bool.noConfusion,Or.inl rfl⟩
  have rev : o false true false := ⟨Bool.noConfusion,Or.inr rfl⟩
  have fixed : ¬ o true true false := fun h => h.2.elim Bool.noConfusion Bool.noConfusion
  exact ⟨o,normal,rev,fixed,separates (u:=true) (v:=false) ⟨fun _ => normal _,fun _ => normal _⟩ fixed (fun no => no rev)⟩

end PhilosophyLean.KantCritiques.KrV.Sequences

namespace PhilosophyLean.KantCritiques.KpV.Precepts

open Preface Reading
variable {A I X W S : Type}

/-- AA V 30–31. The designation as a fact of reason is taken directly from Kant. The inference
concerns one proposed starting point. -/
theorem theFactOfReason :
    ∀ (deducedFromFreedom freedomGivenBefore factOfReason : Prop), (deducedFromFreedom →
      freedomGivenBefore) → (¬freedomGivenBefore) → factOfReason → factOfReason ∧
      ¬deducedFromFreedom := by
  intro deducedFromFreedom freedomGivenBefore factOfReason prior late fact
  exact ⟨fact,fun d => late (prior d)⟩

/-- AA V 12–13. The target is the ground of an objectively valid causal judgment. -/
theorem habitualSequenceAndNecessity :
    ∀ (X : Type) (basedOnlyOnHabit lacksObjectiveNecessity groundsCausalJudgment : X → Prop), (∀
      (x : X), (basedOnlyOnHabit x) → (lacksObjectiveNecessity x)) → (∀ (x : X),
      (groundsCausalJudgment x) → ¬lacksObjectiveNecessity x) → ∀ (x : X), (basedOnlyOnHabit x) →
      ¬groundsCausalJudgment x := by
  intro X basedOnlyOnHabit lacksObjectiveNecessity groundsCausalJudgment habit cause x a c
  exact cause x c (habit x a)

/- §1 第 35–38 页、§3 第 46 页注。追求该目的并须由自己
   准备时才要求储蓄。所有人都服从该条件句，不推出无条件要求。
   适用条件和实际是否储蓄分开，省略其他途径只是选定一个例子。 -/
theorem saving (aim needsOwn save : A → I → Prop)
    (rule : ∀ a i, aim a i → needsOwn a i → save a i)
    (exception : ∃ a i, aim a i ∧ ¬ needsOwn a i ∧ ¬ save a i) :
    Universal (fun a i => aim a i → needsOwn a i → save a i) ∧
    (∀ a i, aim a i → ¬ save a i → ¬ needsOwn a i) ∧
    ¬ Universal (fun a i => aim a i → save a i) ∧
    ¬ Universal (fun a i => aim a i ∧ needsOwn a i) := by
  obtain ⟨a,i,want,other,no⟩ := exception
  exact ⟨rule,fun x j h n own => n (rule x j h own),fun all => no (all a i want),
    materialCannotLegislate ⟨needsOwn,fun _ _ h => h.2,a,i,other⟩⟩

/- §§2–3 第 39–47 页。把出现愉悦与作为根据的愉悦区分开。
   若对具体对象的必要欲求确随同一主体的情状改变，就能把该
   变化落实为前章 Material 的反例证人。 -/
theorem variableGround (valid desire joy : A → I → Prop)
    (needs : ∀ a i, valid a i → desire a i)
    (expected : ∀ a i, desire a i → joy a i)
    (turn : ∃ a i j, valid a i ∧ ¬ joy a j) :
    (∃ a i j, joy a i ∧ ¬ desire a j) ∧ ¬ Universal valid := by
  obtain ⟨a,i,j,h,no⟩ := turn
  have lacks := fun d => no (expected a j d)
  exact ⟨⟨a,i,j,expected a i (needs a i h),lacks⟩,
    materialCannotLegislate ⟨desire,needs,a,j,lacks⟩⟩

/-- AA V 22–23. The example of the book and the hunt belongs to Kant’s discussion of the
character of a determining pleasure, whatever the source of the representation. -/
theorem pleasureAsTheMeasureOfChoice :
    ∀ (X : Type) (expectedPleasure determinesDesire empiricalGround belongsToSelfLove : X → Prop),
      (∀ (x : X), (expectedPleasure x) → (determinesDesire x) → (empiricalGround x)) → (∀ (x : X),
      (expectedPleasure x) → (determinesDesire x) → (belongsToSelfLove x)) → (∃ (x : X),
      (expectedPleasure x) ∧ (determinesDesire x)) → ∃ (x : X), (determinesDesire x) ∧
      (empiricalGround x) ∧ (belongsToSelfLove x) := by
  intro X expectedPleasure determinesDesire empiricalGround belongsToSelfLove empirical self ex
  obtain ⟨x,a,b⟩ := ex
  exact ⟨x,b,empirical x a b,self x a b⟩

/- 第 45–46、50–51 页。米兰例。即使处分同一对象的愿望
   具有共同形式，每个愿望单独可成，也没有必然的共同实现。 -/
theorem milan {A : Type} (a b : A) (different : a ≠ b) :
    (∀ x : A, ∃ award : A, award = x) ∧
    ¬ (∃ award : A, ∀ x : A, award = x) ∧
    ¬ (∃ common : Unit → A, ∀ x : A, x = common ()) := by
  refine ⟨fun x => ⟨x,rfl⟩,fun ⟨_,h⟩ => different ((h a).symm.trans (h b)),?_⟩
  exact dutiesNeedContext (fun _ : A => ()) id (u:=a) (v:=b) rfl different

/- 第 180–184 页。设同一创造根据在所有供人选择的情形下保持，
   若它还固定整个机制的初态，就由前章时间论证排除不做。 -/
theorem makerFixes (origin : W → X) (state : W → Nat → S)
    (act : W → Bool) (n : Nat) (w : W) (done : act w = true)
    (init : ∀ u v, origin u = origin v → state u 0 = state v 0)
    (step : ∀ u v i, state u i = state v i → state u (i+1) = state v (i+1))
    (internal : ∀ u v, state u n = state v n → act u = act v) :
    ¬ CanRefuse (fun v => origin w = origin v) (fun v => act v = true) := by
  intro ⟨v,e,no⟩
  have omit : act v = false := by
    cases h : act v with
    | false => rfl
    | true => exact False.elim (no h)
  exact innerSequence state act n step internal w done ⟨v,init w v e,omit⟩

/-- AA V 101–103. This is Kant’s restriction of the relation of creation to things in
themselves. -/
theorem creationAndAppearance :
    ∀ (X : Type) (actionAsAppearance appearance objectOfCreation : X → Prop), (∀ (x : X),
      (actionAsAppearance x) → (appearance x)) → (∀ (x : X), (appearance x) → ¬objectOfCreation x)
      → ∀ (x : X), (actionAsAppearance x) → ¬objectOfCreation x := by
  intro X actionAsAppearance appearance objectOfCreation appears scope x h
  exact scope x (appears x h)

/-- AA V 32. Kant distinguishes the standing of the law from the constraint it exercises on a
sensibly affected will. -/
theorem aHolyWillUnderTheLaw :
    ∀ (X : Type) (holy underPracticalLaw contraryMaximPossible boundAsDuty : X → Prop), (∀ (x :
      X), (holy x) → (underPracticalLaw x)) → (∀ (x : X), (holy x) → ¬contraryMaximPossible x) →
      (∀ (x : X), (boundAsDuty x) → (contraryMaximPossible x)) → ∀ (x : X), (holy x) →
      (underPracticalLaw x) ∧ ¬boundAsDuty x := by
  intro X holy underPracticalLaw contraryMaximPossible boundAsDuty law holy duty x h
  exact ⟨law x h,fun d => holy x h (duty x d)⟩

/-- AA V 27. The step from universal permission to the disappearance of deposits is Kant’s
stated premise. The test concerns the use he proposes for that maxim. -/
theorem theMaximOfEnlargingProperty :
    ∀ (maximAdmissible allowsDenial depositPossible availableMeans : Prop), (maximAdmissible →
      allowsDenial) → (allowsDenial → ¬depositPossible) → (availableMeans → depositPossible) →
      availableMeans → ¬maximAdmissible := by
  intro maximAdmissible allowsDenial depositPossible availableMeans allows destroys needs use
  exact fun m => destroys (allows m) (needs use)

end PhilosophyLean.KantCritiques.KpV.Precepts

namespace PhilosophyLean.KantCritiques.KpV.Omission

open Reading Preface

/- 第 169–175 页。同一案件，在可采原则中若至少一项满足
   全部义务，所禁行动就有可免的见证。其经验史却不能保留
   同一既往状态。可行性是额外条件，不从自由的名称推出。 -/
theorem theft {X S : Type} (hist : X → Nat → Bool) (state : X → Nat → S)
    (can : X → Prop) (duty : X → Nat → Prop) (i : Nat) (x : X)
    (actual : hist x i = true)
    (feasible : ∃ y, can y ∧ ∀ j, duty y j)
    (ban : ∀ y, duty y i → hist y i = false)
    (step : ∀ u v n, state u n = state v n → state u (n+1) = state v (n+1))
    (internal : ∀ u v, state u i = state v i → hist u i = hist v i) :
    Omissible hist can i ∧
    ¬ Omissible hist (fun y => can y ∧ state x 0 = state y 0) i := by
  obtain ⟨y,hy,all⟩ := feasible
  refine ⟨⟨y,hy,ban y (all i)⟩,?_⟩
  intro ⟨z,⟨_,same⟩,omit⟩
  exact innerSequence state (fun u => hist u i) i step internal x actual ⟨z,same,omit⟩

end PhilosophyLean.KantCritiques.KpV.Omission

namespace PhilosophyLean.KantCritiques.KU.Liking

open Discovery
variable {A X C Y : Type}

/-- AA V 203–204. If taste relates representation to feeling and this use yields no cognition
of the object, taste makes that reference without yielding cognition. -/
theorem referenceOfTaste :
    ∀ (X : Type) (tasteJudgment refersToFeeling cognitionOfObject : X → Prop), (∀ (x : X),
      (tasteJudgment x) → (refersToFeeling x)) → (∀ (x : X), (refersToFeeling x) →
      ¬cognitionOfObject x) → ∀ (x : X), (tasteJudgment x) → (refersToFeeling x) ∧
      ¬cognitionOfObject x := by
  intro X tasteJudgment refersToFeeling cognitionOfObject h j x a
  exact ⟨h x a,j x (h x a)⟩

/-- AA V 204–205. Given satisfaction in looking at the palace, a pure appraisal excluding
interest in its existence gives satisfaction without that interest. -/
theorem palaceContemplation :
    ∀ (pureEstimate interestInExistence satisfactionInLooking : Prop), (pureEstimate →
      ¬interestInExistence) → pureEstimate → satisfactionInLooking → satisfactionInLooking ∧
      ¬interestInExistence := by
  intro pureEstimate interestInExistence satisfactionInLooking h a c
  exact ⟨c,h a⟩

/-- AA V 207–210. If satisfaction in the good involves willing and willing entails interest in
existence, that satisfaction involves both. -/
theorem interestInGood :
    ∀ (X : Type) (judgmentOfGood involvesWilling involvesInterest : X → Prop), (∀ (x : X),
      (judgmentOfGood x) → (involvesWilling x)) → (∀ (x : X), (involvesWilling x) →
      (involvesInterest x)) → ∀ (x : X), (judgmentOfGood x) → (involvesWilling x) ∧
      (involvesInterest x) := by
  intro X judgmentOfGood involvesWilling involvesInterest h j x a
  exact ⟨h x a,j x (h x a)⟩

/-- AA V 211–213. On the presumption of common grounds the judge takes a claim to similar
satisfaction from everyone to be warranted, without relying on a concept of the object. -/
theorem subjectiveUniversality :
    ∀ (assumesCommonGround expectsOthersToLike reliesOnConcept : Prop), (assumesCommonGround →
      expectsOthersToLike) → assumesCommonGround → (¬reliesOnConcept) → expectsOthersToLike ∧
      ¬reliesOnConcept := by
  intro assumesCommonGround expectsOthersToLike reliesOnConcept h a n
  exact ⟨h a,n⟩

/-- AA V 211–213. If judgments of agreeableness have only private validity, which binds no one
else, they have private validity without a claim on everyone. -/
theorem privateAgreeableness :
    ∀ (X : Type) (agreeableToMe privateValidity obligesEveryone : X → Prop), (∀ (x : X),
      (agreeableToMe x) → (privateValidity x)) → (∀ (x : X), (privateValidity x) →
      ¬obligesEveryone x) → ∀ (x : X), (agreeableToMe x) → (privateValidity x) ∧ ¬obligesEveryone
      x := by
  intro X agreeableToMe privateValidity obligesEveryone h j x a
  exact ⟨h x a,j x (h x a)⟩

/-- AA V 214–216. If the comparison yielding a verdict on roses in general makes it logically
general and so excludes singular taste, the resulting judgment is general and no longer
singular. -/
theorem comparisonOfRoses :
    ∀ (comparesManyRoses logicallyGeneral singularTaste : Prop), (comparesManyRoses →
      logicallyGeneral) → (logicallyGeneral → ¬singularTaste) → comparesManyRoses →
      logicallyGeneral ∧ ¬singularTaste := by
  intro comparesManyRoses logicallyGeneral singularTaste h j a
  exact ⟨h a,j (h a)⟩

/-- AA V 306–307. If fine art is recognized as art and shows no constraint of arbitrary rules,
and that freedom makes it appear natural, it is recognized as art while appearing natural. -/
theorem fineArtAppearsNatural :
    ∀ (X : Type) (fineArt knownToBeArt freeOfVisibleConstraint appearsNatural : X → Prop), (∀ (x :
      X), (fineArt x) → (knownToBeArt x)) → (∀ (x : X), (fineArt x) → (freeOfVisibleConstraint x))
      → (∀ (x : X), (freeOfVisibleConstraint x) → (appearsNatural x)) → ∀ (x : X), (fineArt x) →
      (knownToBeArt x) ∧ (appearsNatural x) := by
  intro X fineArt knownToBeArt freeOfVisibleConstraint appearsNatural h j l x a
  exact ⟨h x a,l x (j x a)⟩

end PhilosophyLean.KantCritiques.KU.Liking

namespace PhilosophyLean.KantCritiques.KU.Geniality

/-- AA V 303–304, 310–311. If attribution to art requires an end in thought and its absence
leaves attribution to chance, without such an end attribution to art fails and chance remains. -/
theorem artAndItsEnd :
    ∀ (X : Type) (workOfArt conceivedEnd attributionsToChance : X → Prop), (∀ (x : X), (workOfArt
      x) → (conceivedEnd x)) → (∀ (x : X), ¬conceivedEnd x → (attributionsToChance x)) → ∀ (x :
      X), ¬conceivedEnd x → ¬workOfArt x ∧ (attributionsToChance x) := by
  intro X workOfArt conceivedEnd attributionsToChance h j x n
  exact ⟨fun a => n (h x a),j x n⟩

/- §§46–47，AA V 307、309–310。taught 限于可教的充分制作程序。transfer
把这种程序连到判美准则。split 另加来源穷尽。训练所得的工艺在同一作品
中仍可与禀赋协作。若把 taught 扩及一切可学步骤，便误读了 §47。 -/
theorem sourceOfRule {R : Type} (constitutes teachable natural test : R → Prop)
    (needed : ∃ r, constitutes r)
    (split : ∀ r, constitutes r → teachable r ∨ natural r)
    (transfer : ∀ r, constitutes r → teachable r → test r)
    (noTest : ¬ ∃ r, test r) :
    ∃ r, constitutes r ∧ natural r ∧ ¬ teachable r := by
  obtain ⟨r,h⟩ := needed
  have no : ¬ teachable r := fun a => noTest ⟨r,transfer r h a⟩
  exact ⟨r,h,(split r h).resolve_left no,no⟩

end PhilosophyLean.KantCritiques.KU.Geniality

/-!
A17--41 (1781).  This file reconstructs the opening and the two main
expositions of the Transcendental Aesthetic.  The small finite models are
tests of scope or entailment; they are not offered as Kant's account of
space and time.
-/

namespace PhilosophyLean.KantCritiques.KrV.AestheticA1781

/- A17 is a divisional title and A18 is blank.  Their function is to open
the Elementarlehre, not to supply a premise.  A19 then says that thought can
refer to an object directly or by mediating steps, but must finally reach an
intuition.  `Route` makes the length of mediation explicit. -/
inductive Route (I M : Type) where
  | intuition (i : I)
  | mediated (m : M) (rest : Route I M)

def Route.terminus {I M : Type} : Route I M → I
  | .intuition i => i
  | .mediated _ q => q.terminus

def refersThrough {I M O : Type} (gives : I → O → Prop) : Route I M → O → Prop
  | .intuition i, o => gives i o
  | .mediated _ q, o => refersThrough gives q o
open Route in

/-- AA IV 29. The direct case is a relation of intuition to object. Each mediating step passes
on this dependence. Induction unwinds the steps. The account of human receptivity motivates
the choice of routes and is not derived by the induction. -/
theorem referenceThroughIntuition :
    ∀ (I M O : Type) (gives : I → O → Prop) (q : (Route I M)) (o : O), (refersThrough gives q o) ↔
      (gives ((terminus q)) o) := by
  intro I M O gives q o
  induction q with
  | intuition i => exact Iff.rfl
  | mediated _ _ ih => exact ih

/- A20--22 separates, first, what understanding contributes and, second,
what belongs to sensation.  This is a procedure of isolation.  It does not,
by itself, prove either that the remainder is a priori or that there are
exactly two pure forms. -/
structure Presentation (Concept Matter Form : Type) where
  conceptual : Option Concept
  sensibleMatter : Option Matter
  form : Form

def removeConcept {C M F : Type} (p : Presentation C M F) : Presentation C M F :=
  { p with conceptual := none }

def removeSensation {C M F : Type} (p : Presentation C M F) : Presentation C M F :=
  { p with sensibleMatter := none }

def isolatePure {C M F : Type} (p : Presentation C M F) : Presentation C M F :=
  removeSensation (removeConcept p)

theorem twoStageIsolation {C M F : Type} (p : Presentation C M F) :
    (isolatePure p).conceptual = none ∧
    (isolatePure p).sensibleMatter = none ∧
    (isolatePure p).form = p.form ∧
    isolatePure (isolatePure p) = isolatePure p := by
  cases p
  simp [isolatePure, removeConcept, removeSensation]

theorem removalOrder {C M F : Type} (p : Presentation C M F) :
    removeSensation (removeConcept p) = removeConcept (removeSensation p) := by
  cases p
  rfl

/-- AA IV 30. Kant makes the judgment of taste the touchstone of the rule in this first-
edition note. The test condition gives a necessary condition of correctness. No failure of a
particular test is asserted. -/
theorem tasteTestsRule :
    ∀ (R J : Type) (empirical priorLaw correct : R → Prop) (test : J → R → Prop) (r : R),
      (empirical r) → (∀ (u : R), (empirical u) → ¬priorLaw u) → (∀ (u : R), (correct u) → (∀ (j :
      J), (test j u))) → ¬priorLaw r ∧ ((∃ (j : J), ¬test j r) → ¬correct r) := by
  intro R J empirical priorLaw correct test r emp exclude checks
  exact ⟨exclude r emp,fun ⟨j,fail⟩ yes => fail (checks r yes j)⟩

/- A23--25.  "Outside" and "beside" already use a spatial ordering.  The
modal asymmetry is represented separately: objects may be removed while the
form remains, but an outer object without the form is not admitted. -/
theorem spaceObjectAsymmetry {W : Type} (outer spatial : W → Prop)
    (condition : ∀ w, outer w → spatial w)
    (emptySpace : ∃ w, spatial w ∧ ¬ outer w) :
    ¬ (∃ w, outer w ∧ ¬ spatial w) ∧
      ¬ (∀ w, spatial w → outer w) :=
  asymmetry outer spatial condition emptySpace

/- AA IV 32–33。对同一个空间作限制时，表象依存的次序在前提中给定。 -/
/-- AA IV 32–33. The common space is fixed before the quantifier over its restrictions. The
premise expresses the dependence of thinking a part on representing the whole. It does not
specify a chronology of mental acts. -/
theorem thinkingRestrictedSpaces :
    ∀ (A S : Type) (thinks : A → S → Prop) (part : S → Prop) (space : S), (∀ (a : A) (p : S),
      (part p) → (thinks a p) → (thinks a space)) → (∀ (a : A), (∃ (p : S), (part p) ∧ (thinks a
      p)) → (thinks a space)) ∧ ¬(∃ (a : A) (p : S), (part p) ∧ (thinks a p) ∧ ¬thinks a space) := by
  intro A S thinks part space needs
  exact ⟨fun a ⟨p,h,t⟩ => needs a p h t,fun ⟨a,p,h,t,no⟩ => no (needs a p h t)⟩

/-- AA IV 33. This unpacks absence of a final bound in the first edition. It covers the
progression clause only. The opening characterization of space as given as an infinite
magnitude is stronger. -/
theorem noFinalSpatialBound :
    ∀ (B : Type) (bound : B → Prop) (beyond : B → B → Prop), (∀ (b : B), (bound b) → (∃ (c : B),
      (bound c) ∧ (beyond c b))) → ¬(∃ (b : B), (bound b) ∧ (∀ (c : B), (bound c) → ¬beyond c b)) := by
  intro B bound beyond further
  rintro ⟨b,h,stop⟩
  obtain ⟨c,k,more⟩ := further b h
  exact stop c k more

/- AA IV 34, 38–39。把判断的限制条件收入主词概念。 -/
def ValidFor {X : Type} (domain claim : X → Prop) :=
  ∀ x, domain x → claim x

/-- AA IV 33–34. Kant incorporates the qualification into the subject of the judgment.
ValidFor encodes that form of predication. Its expansion does not establish the principle of
outer sense. -/
theorem qualifyingOuterSubject :
    ∀ (X : Type) (outer spatial : X → Prop), (ValidFor outer spatial) ↔ (∀ (x : X), (outer x) →
      (spatial x)) := by
  intro X outer spatial
  exact Iff.rfl

/-- AA IV 33–34. E ranges over possible outer experiences. The result gives the scope of
empirical reality in the passage. It leaves out the separate argument concerning abstraction
from our sensibility. -/
theorem validityForOuterExperience :
    ∀ (X E : Type) (outer spatial : X → Prop) (present : E → X → Prop), (ValidFor outer spatial) →
      (∀ (e : E) (x : X), (present e x) → (outer x)) → (∀ (e : E) (x : X), (present e x) →
      (spatial x)) := by
  intro X E outer spatial present applies given
  exact fun e x h => applies x (given e x h)

/-- AA IV 34–35. The rose remains fixed while the eye varies. This conditional makes explicit
what the example can show. Kant cautions against using variation in sensation as an
explanation of the ideality of space. -/
theorem roseColourByEye :
    ∀ (E X C : Type) (sees : E → X → Prop) (colour : E → X → C) (rose : X) (a b : E), (sees a
      rose) → (sees b rose) → (colour a rose) ≠ (colour b rose) → ¬(∃ (c : C), (∀ (e : E), (sees e
      rose) → (colour e rose) = c)) := by
  intro E X C sees colour rose a b ha hb differ
  rintro ⟨c,h⟩
  exact differ ((h a ha).trans (h b hb).symm)

/- A30--35 repeats for time the non-empirical, necessary, singular and
unbounded-form claims.  Because every representation is itself a state of
mind, the inner form reaches outer representations mediately.  The earlier
`Sensibility` record keeps affection and inner form as explicit Kantian
premises. -/
theorem outerIsAlsoTemporal {R : Type} (s : Sensibility R) {x : R}
    (given : s.given x) (outer : s.outer x) :
    s.temporal x ∧ s.spatial x :=
  ⟨(forms s given).1, (forms s given).2 outer⟩

/- AA IV 37–38。把直线各部分的共在同时间各部分的相继分别记下。 -/
/-- AA IV 37–38. Order along the line represents succession. Coexistence is asserted of the
parts of the line alone. No further geometric features are encoded. -/
theorem successionInLine :
    ∀ (L T : Type) (before : T → T → Prop) (along together : L → L → Prop) (draw : T → L), (∀ (s t
      : T), (before s t) → (along ((draw s)) ((draw t)))) → (∀ (p q : L), (along p q) → (together
      p q)) → (∀ (s t : T), (before s t) → (along ((draw s)) ((draw t))) ∧ (together ((draw s))
      ((draw t)))) := by
  intro L T before along together draw ordered coexist s t h
  have step := ordered s t h
  exact ⟨step,coexist _ _ step⟩

/-- AA IV 38–39. The range of the result is fixed by human sensibility. Kant calls objective
validity in respect of everything that can be given to the senses the empirical reality of
time. -/
theorem timeInEveryExperience :
    ∀ (X : Type) (given sensible temporal : X → Prop), (∀ (x : X), (given x) → (sensible x)) →
      (ValidFor sensible temporal) → (ValidFor given temporal) ∧ ¬(∃ (x : X), (given x) ∧
      ¬temporal x) := by
  intro X given sensible temporal sens applies
  have valid : ValidFor given temporal := fun x h => applies x (sens x h)
  exact ⟨valid,fun ⟨x,h,no⟩ => no (valid x h)⟩

/- A36--37 records an objection: changes are real; changes are possible only
in time; therefore time is real.  Kant accepts the inference when "real"
means the real form of inner experience, not when it means an independently
subsisting object.  The first theorem extracts a temporal instance. The second applies the
condition to Kant’s supposition about the same determinations. -/
theorem changeRequiresEmpiricalTime {X : Type} (changes temporal : X → Prop)
    (someChange : ∃ x, changes x)
    (condition : ∀ x, changes x → temporal x) :
    ∃ x, temporal x := by
  obtain ⟨x, hx⟩ := someChange
  exact ⟨x, condition x hx⟩

/-- AA IV 39–40. Kant considers what knowledge of the very same determinations would be like
if one could intuit oneself without this sensible condition. The other way of intuiting is
hypothetical. -/
theorem sameDeterminationWithoutTime :
    ∀ (D I : Type) (asChange inTime : I → D → Prop) (d : D) (ours other : I), (asChange ours d) →
      (∀ (i : I), (asChange i d) → (inTime i d)) → ¬inTime other d → (inTime ours d) ∧ ¬asChange
      other d := by
  intro D I asChange inTime d ours other change requires absent
  exact ⟨requires ours change,fun h => absent (requires other h)⟩

/-- AA IV 40–41. Use concerns objective application of the forms. The restriction is on their
use, so no truth value for a spatial predicate outside this field is assigned. -/
theorem useWithinSensibility :
    ∀ (X : Type) (use sensible appearance : X → Prop), (∀ (x : X), (use x) → (sensible x)) → (∀ (x
      : X), (sensible x) → (appearance x)) → (∀ (x : X), ¬appearance x → ¬use x) := by
  intro X use sensible appearance condition field x beyond h
  exact beyond (field x (condition x h))

/-- AA IV 42. The two perception predicates record what Kant says has to be perceived. The
result explains why these concepts do not add further pure elements to the Aesthetic. -/
theorem motionAndChangeRequirePerception :
    ∀ (X : Type) (moves changes seenMovable seenSuccession empirical : X → Prop), (∀ (x : X),
      (moves x) → (seenMovable x)) → (∀ (x : X), (changes x) → (seenSuccession x)) → (∀ (x : X),
      (seenMovable x) ∨ (seenSuccession x) → (empirical x)) → (∀ (x : X), (moves x) ∨ (changes x)
      → (empirical x)) := by
  intro X moves changes seenMovable seenSuccession empirical motion change experience x h
  exact experience x (h.imp (motion x) (change x))

end PhilosophyLean.KantCritiques.KrV.AestheticA1781

namespace PhilosophyLean.KantCritiques.KpV.Section8Notes

variable {A I X : Type}

/-- AA V 34. The antecedent condition in question is a sympathetic desire for the happiness of
others. This inference concerns its legislative role. -/
theorem theHappinessOfOthersAsObject :
    ∀ (antecedentDesireRequired universallyPresupposed lawHoldsForAll : Prop),
      (antecedentDesireRequired → lawHoldsForAll → universallyPresupposed) →
      (¬universallyPresupposed) → lawHoldsForAll → ¬antecedentDesireRequired := by
  intro antecedentDesireRequired universallyPresupposed lawHoldsForAll prior unavailable law
  exact fun a => unavailable (prior a law)

/- 第 61 页以他人幸福为例。若对象先作为一项可能缺失的目的给定，
它便落回前章的 Material 结构。这里直接复用 §§1–3 的排除结果；
「每个目的都可能缺失」仍是需逐项辩护的前提。 -/
theorem antecedentEndCannotLegislate {valid endGiven : A → I → Prop}
    (needsEnd : ∀ a i, valid a i → endGiven a i)
    (missing : ∃ a i, ¬ endGiven a i) :
    ¬ Universal valid :=
  materialCannotLegislate ⟨endGiven,needsEnd,missing⟩

/-- AA V 35–36. The friend adduces his advantage and the precautions he took against
discovery. The premise concerning duty makes explicit the assessment under discussion. -/
theorem theFriendsDefenceOfFalseTestimony :
    ∀ (testifiedFalsely securedAdvantage justifiedByAdvantage consistentWithDuty : Prop),
      (testifiedFalsely → ¬consistentWithDuty) → (justifiedByAdvantage → consistentWithDuty) →
      testifiedFalsely → securedAdvantage → securedAdvantage ∧ ¬justifiedByAdvantage := by
  intro testifiedFalsely securedAdvantage justifiedByAdvantage consistentWithDuty breach defence act gain
  exact ⟨gain,fun h => breach act (defence h)⟩

/-- AA V 36. The difference of rules is taken from the example in the remark to section 8. -/
theorem rulesUnderTheHeadingOfHappiness :
    ∀ (Agent Rule : Type) (seeks : Agent → Prop) (rule : Agent → Rule), (∃ (x y : Agent), (seeks
      x) ∧ (seeks y) ∧ (rule x) ≠ (rule y)) → ¬(∃ (r : Rule), ∀ (a : Agent), (seeks a) → (rule a)
      = r) := by
  intro Agent Rule seeks rule ex common
  obtain ⟨x,y,a,b,n⟩ := ex
  obtain ⟨r,h⟩ := common
  exact n ((h x a).trans (h y b).symm)

/- 第 64–65 页把义务的可实行性与幸福方案所需的物理能力相对举。
从「合乎义务者皆可实行」到结论的过渡由 moralCan 明列；原段没有另行
证明这一能力前提。若有一个幸福方案超出能力，两类处方便不能同一。 -/
theorem powerConditionSeparatesPrescriptions
    (moral happiness canDo : A → I → Prop)
    (moralCan : ∀ a i, moral a i → canDo a i)
    (happinessFailure : ∃ a i, happiness a i ∧ ¬ canDo a i) :
    ¬ ∀ a i, moral a i ↔ happiness a i := by
  intro same
  obtain ⟨a,i,happy,cannot⟩ := happinessFailure
  exact cannot (moralCan a i ((same a i).mpr happy))

/-- AA V 37. The test uses a conditional instance of Kant’s requirement of justice. The
benevolent aim belongs to the punishing agent. -/
theorem justificationOfPunishment :
    ∀ (X : Type) (punishment permissible justifiedAsEvil intendedBenefit : X → Prop), (∀ (x : X),
      (punishment x) → (permissible x) → (justifiedAsEvil x)) → (∃ (x : X), (punishment x) ∧
      (intendedBenefit x) ∧ ¬justifiedAsEvil x) → ∃ (x : X), (punishment x) ∧ (intendedBenefit x)
      ∧ ¬permissible x := by
  intro X punishment permissible justifiedAsEvil intendedBenefit justice example1
  obtain ⟨x,a,d,h⟩ := example1
  exact ⟨x,a,d,fun b => h (justice x a b)⟩

/-- AA V 38. The order here is the order of dependence between the assessment of duty and
satisfaction with oneself. -/
theorem satisfactionPresupposesAppreciationOfDuty :
    ∀ (X : Type) (satisfactionFromDuty valuesDutyAlready firstGroundOfDuty : X → Prop), (∀ (x :
      X), (satisfactionFromDuty x) → (valuesDutyAlready x)) → (∀ (x : X), (valuesDutyAlready x) →
      ¬firstGroundOfDuty x) → ∀ (x : X), (satisfactionFromDuty x) → (valuesDutyAlready x) ∧
      ¬firstGroundOfDuty x := by
  intro X satisfactionFromDuty valuesDutyAlready firstGroundOfDuty prior order x h
  have b := prior x h
  exact ⟨b,order x b⟩

/- AA V 39.5–13、40 表、41.28–38。康德主张已经穷尽其余质料根据。
表中先分主观与客观，再分外在与内在。下列六个名称按学院版第 40 页原表。
历史学说是否如此归属仍须核对各家著作。 -/
inductive Standpoint where
  | subjective | objective
  deriving DecidableEq

inductive Location where
  | external | internal
  deriving DecidableEq

inductive NamedMaterialGround where
  | education
  | civilConstitution
  | physicalFeeling
  | moralFeeling
  | perfection
  | divineWill
  deriving DecidableEq

def standpoint : NamedMaterialGround → Standpoint
  | .education | .civilConstitution | .physicalFeeling | .moralFeeling =>
      .subjective
  | .perfection | .divineWill => .objective

def location : NamedMaterialGround → Location
  | .education | .civilConstitution | .divineWill => .external
  | .physicalFeeling | .moralFeeling | .perfection => .internal

/- 四格各有至少一个名称。RevisitKant.populatedCells 在任一格保留一个未列项，
原表的四格依然都有代表。要支持原文的穷尽主张，还须论证同格内如何归类。 -/
theorem eachCellRepresented (s : Standpoint) (l : Location) :
    ∃ g, standpoint g = s ∧ location g = l := by
  cases s with
  | subjective =>
      cases l with
      | external => exact ⟨.education,rfl,rfl⟩
      | internal => exact ⟨.physicalFeeling,rfl,rfl⟩
  | objective =>
      cases l with
      | external => exact ⟨.divineWill,rfl,rfl⟩
      | internal => exact ⟨.perfection,rfl,rfl⟩

/- 第 70–71 页把完善和上帝意志也纳入质料原则，理由是它们要先取得
目的。materialByEnd 已为每一类要求一个效力失败的见证，见 RevisitKant.materialRange。
逐项判定何者以对象为决定根据需要表格之外的说明。 -/
theorem namedMaterialGroundsCannotLegislate
    (valid : NamedMaterialGround → A → I → Prop)
    (materialByEnd : ∀ g, Material (valid g)) :
    ∀ g, ¬ Universal (valid g) := by
  intro g
  exact materialCannotLegislate (materialByEnd g)

/- 注二收束处复用 §8 已得结果。此别名不增加前提：法则意识仍作为
Factum 输入，排除质料决定后，形式独自决定与对质料独立同时成立。 -/
theorem formalConclusion (l : Legislation A I)
    (conscious : Universal l.valid) :
    FormAlone l.determines ∧ Independent l.determines :=
  autonomy l conscious

end PhilosophyLean.KantCritiques.KpV.Section8Notes

namespace PhilosophyLean.KantCritiques.KU.Precedence

variable {A X S : Type}

/- §9, pp. 27–29.  A state is called public here only in the extensional
   sense needed for the argument: the same object puts every judge in the
   same represented state.  This is stronger than merely saying that every
   judge possesses imagination and understanding. -/
def PublicState (state : A → X → S) :=
  ∀ a b x, state a x = state b x

/- The inferential direction in §9: if pleasure is assessed through a
   communicable state, agreement transfers from that state to pleasure.
   `through` records the extra bridge from the state to felt pleasure; the
   theorem does not turn the bridge into a definition of pleasure. -/
theorem publicStateTransfers {state : A → X → S} {favored : S → Prop}
    {pleasure : A → X → Prop} (public : PublicState state)
    (through : ∀ a x, pleasure a x ↔ favored (state a x)) :
    ∀ a b x, pleasure a x ↔ pleasure b x := by
  intro a b x
  constructor
  · intro pleased
    apply (through b x).2
    rw [← public a b x]
    exact (through a x).1 pleased
  · intro pleased
    apply (through a x).2
    rw [public a b x]
    exact (through b x).1 pleased

/-- AA V 216–218. If pleasure prior to appraisal would be mere gratification and gratification
has only private validity, that priority would yield merely private gratification. -/
theorem gratificationFirst :
    ∀ (X : Type) (pleasurePrior mereGratification onlyPrivateValidity : X → Prop), (∀ (x : X),
      (pleasurePrior x) → (mereGratification x)) → (∀ (x : X), (mereGratification x) →
      (onlyPrivateValidity x)) → ∀ (x : X), (pleasurePrior x) → (mereGratification x) ∧
      (onlyPrivateValidity x) := by
  intro X pleasurePrior mereGratification onlyPrivateValidity h j x a
  exact ⟨h x a,j x (h x a)⟩

/-- AA V 216–218. If universal communicability of this state is a subjective condition of
taste and brings pleasure, it plays both roles. -/
theorem communicableState :
    ∀ (X : Type) (universallyCommunicableState isConditionForTaste bringsPleasure : X → Prop), (∀
      (x : X), (universallyCommunicableState x) → (isConditionForTaste x)) → (∀ (x : X),
      (universallyCommunicableState x) → (bringsPleasure x)) → ∀ (x : X),
      (universallyCommunicableState x) → (isConditionForTaste x) ∧ (bringsPleasure x) := by
  intro X universallyCommunicableState isConditionForTaste bringsPleasure h j x a
  exact ⟨h x a,j x a⟩

/-- AA V 216–218. Given activation of the faculties without restriction to a particular rule
by a concept, the absence of this restriction allows the activated faculties to play freely. -/
theorem freePlayOfPowers :
    ∀ (facultiesSetInMotion restrictedByConcept freePlay : Prop), (facultiesSetInMotion →
      ¬restrictedByConcept → freePlay) → facultiesSetInMotion → (¬restrictedByConcept) →
      facultiesSetInMotion ∧ freePlay := by
  intro facultiesSetInMotion restrictedByConcept freePlay h a n
  exact ⟨a,h a n⟩

/-- AA V 218–219. Given the aesthetic appraisal and Kant’s two claims about it, it precedes
pleasure and provides its ground. -/
theorem pleasureInHarmony :
    ∀ (judgesAesthetically precedesPleasure groundsPleasure : Prop), (judgesAesthetically →
      precedesPleasure) → (judgesAesthetically → groundsPleasure) → judgesAesthetically →
      precedesPleasure ∧ groundsPleasure := by
  intro judgesAesthetically precedesPleasure groundsPleasure h j a
  exact ⟨h a,j a⟩

/-- AA V 218–219. If accord without a determining concept enlivens both faculties and their
animation makes the relation felt, accord entails both. -/
theorem feltEnlivening :
    ∀ (X : Type) (accordWithoutConcept mutualAnimation feltRelation : X → Prop), (∀ (x : X),
      (accordWithoutConcept x) → (mutualAnimation x)) → (∀ (x : X), (mutualAnimation x) →
      (feltRelation x)) → ∀ (x : X), (accordWithoutConcept x) → (mutualAnimation x) ∧
      (feltRelation x) := by
  intro X accordWithoutConcept mutualAnimation feltRelation h j x a
  exact ⟨h x a,j x (h x a)⟩

end PhilosophyLean.KantCritiques.KU.Precedence

namespace PhilosophyLean.KantCritiques.KrV.APath1781

/- A41 末已题 Allgemeine Anmerkungen；A42–44 是首项澄清。
   依旧章 Settled，把不因换一个相同呈现的情形而改变当作已决定的必要条件。
   以下只处理以现有呈现为输入的澄清。若能添独立证据，这个限制便不适用。 -/
def OnEvidence {W E : Type} (showing : W → E) (claim : W → Prop) : Prop :=
  Settled (fun x y => showing x = showing y) claim

theorem clarificationLimit {W E D : Type} {showing : W → E} {claim : W → Prop}
    (openQuestion : ¬ OnEvidence showing claim) (clarify : E → D) :
    ¬ OnEvidence (fun w => clarify (showing w)) claim :=
  fun fixed => openQuestion (fun x y eq => fixed x y (congrArg clarify eq))

/- A43–44。标志全体与当下明确分辨的标志有别。补设澄清只展开
   原有内容，每步增显可以彻底，知性来源却不因起初不清晰而变。 -/
def Explicit {M : Type} (content seen : M → Prop) :=
  ∀ m, seen m → content m

theorem clarifyRight {M : Type} (content seen : M → Prop)
    (already : Explicit content seen) (latent : ∃ m, content m ∧ ¬ seen m) :
    (∃ displayed, Explicit content displayed ∧
      (∀ m, seen m → displayed m) ∧ (∃ m, displayed m ∧ ¬ seen m) ∧
      (∀ m, content m → displayed m)) ∧ ¬ (∀ m, content m → seen m) := by
  obtain ⟨m,inside,hidden⟩ := latent
  exact ⟨⟨content,fun _ h => h,already,⟨m,inside,hidden⟩,fun _ h => h⟩,
    fun all => hidden (all m inside)⟩

/- 康德在物理意义上对雨所作的规定与雨滴作为经验对象的归属。 -/
/-- AA IV 44–45. Kant allows the physical description of the rain as the thing itself.
Treating the drops as appearances follows from the status of empirical intuition. Agreement
across positions supports the physical description alone. -/
theorem rainAcrossPositions :
    ∀ (P D X : Type) (rain : P → D) (atPoint : P) (drop : X) (empirical appearance : X → Prop), (∀
      (p : P), (rain p) = (rain atPoint)) → (empirical drop) → (∀ (x : X), (empirical x) →
      (appearance x)) → (∀ (p q : P), (rain p) = (rain q)) ∧ (appearance drop) := by
  intro P D X rain atPoint drop empirical appearance same obj field
  exact ⟨fun p q => (same p).trans (same q).symm,field drop obj⟩

/- A46–48。四路穷尽、几何的综合性与必然性、经验依据不足，均是康德
   的前提。纯概念一路只容许原标志的展开，这是分析模型的限制。
   不把获得纯直观的结论预写入任一路的界说。 -/
theorem geometricSource {M : Type} {marks : M → Prop} {newMark : M}
    (steps : List ((M → Prop) → M → Prop))
    (unfolds : ∀ f, f ∈ steps → ∀ d, Fits (f d) d)
    (synthetic : ¬ marks newMark)
    {empiricalConcept empiricalIntuition pureConcept pureIntuition strict : Prop}
    (routes : empiricalConcept ∨ empiricalIntuition ∨ pureConcept ∨ pureIntuition)
    (empiricalLimit : empiricalConcept ∨ empiricalIntuition → ¬ strict)
    (analysis : pureConcept → Review.strip steps marks newMark)
    (geometry : strict) : pureIntuition := by
  have absent : ¬ Review.strip steps marks newMark := by
    clear analysis
    induction steps generalizing marks with
    | nil => exact synthetic
    | cons f fs ih =>
      exact ih (fun g hg => unfolds g (List.mem_cons_of_mem f hg))
        (marks := f marks) (fun h => synthetic (unfolds f (List.mem_cons_self f fs) marks newMark h))
  rcases routes with a | b | c | d
  · exact False.elim (empiricalLimit (.inl a) geometry)
  · exact False.elim (empiricalLimit (.inr b) geometry)
  · exact False.elim (absent (analysis c))
  · exact d

/- A47。以直线同过两点的关联条件检验两边与三边的差异。图形仅取
   关联结构；没有把包围面积或欧氏几何的全部内容还原成这个结构。 -/
def TwoSides {P L : Type} (onLine : P → L → Prop) :=
  ∃ a b l m, a ≠ b ∧ l ≠ m ∧ onLine a l ∧ onLine b l ∧ onLine a m ∧ onLine b m

def ThreeSides {P L : Type} (onLine : P → L → Prop) :=
  ∃ a b c l m n, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ l ≠ m ∧ m ≠ n ∧ n ≠ l ∧
    onLine a l ∧ onLine b l ∧ onLine b m ∧ onLine c m ∧ onLine c n ∧ onLine a n

def UniqueJoin {P L : Type} (onLine : P → L → Prop) :=
  ∀ a b l m, a ≠ b → onLine a l → onLine b l → onLine a m → onLine b m → l = m

theorem twoExcluded {P L : Type} {onLine : P → L → Prop}
    (unique : UniqueJoin onLine) : ¬ TwoSides onLine := by
  intro ⟨a,b,l,m,ab,lm,al,bl,am,bm⟩
  exact lm (unique a b l m ab al bl am bm)

inductive Corner where
  | a | b | c
  deriving DecidableEq

def joins (p l : Corner) := p ≠ l

theorem triangularIncidence : UniqueJoin joins ∧ ¬ TwoSides joins ∧ ThreeSides joins := by
  have unique : UniqueJoin joins := by
    intro a b l m ab al bl am bm
    unfold joins at al bl am bm
    cases a <;> cases b <;> cases l <;> cases m <;> first | rfl | contradiction
  refine ⟨unique,twoExcluded unique, .a,.b,.c,.c,.a,.b,?_⟩
  unfold joins
  decide

/- A48–49。若要把构造域的每个谓词都传给对象域，后者须落在前者内。
   逆向取“属于构造域”本身。原文只有特定几何命题，量化一切谓词
   是强化。后一条只取特定构造所需的一个规定。 -/
def Transfers {X : Type} (constructible target : X → Prop) :=
  ∀ p : X → Prop, (∀ x, constructible x → p x) → ∀ x, target x → p x

theorem transferCriterion {X : Type} (constructible target : X → Prop) :
    Transfers constructible target ↔ ∀ x, target x → constructible x :=
  ⟨fun h => h constructible (fun _ a => a),
   fun sub _ law x hx => law x (sub x hx)⟩

/-- AA IV 46. The argument uses the same formal condition for constructing the triangle and
for its possibility as an object of outer intuition. The determination is fixed throughout. -/
theorem formOfConstructedTriangle :
    ∀ (X : Type) (outerTriangle form law : X → Prop), (∀ (x : X), (outerTriangle x) → (form x)) →
      (∀ (x : X), (form x) → (law x)) → (∀ (x : X), (outerTriangle x) → (law x)) := by
  intro X outerTriangle form law common entails x h
  exact entails x (common x h)

/- A50–51。把“相应”保留成一个独立关系。两种能力各有材料不足以
   得出同一个对象被给予又被思维。下式只给必要条件，不定义认识。 -/
def Pairing {I C : Type} (given : I → Prop) (thought : C → Prop)
    (matchesObject : I → C → Prop) :=
  ∃ i c, given i ∧ thought c ∧ matchesObject i c

theorem emptyOrBlind {I C : Type} {given : I → Prop} {thought : C → Prop}
    {matchesObject : I → C → Prop} {cognition : Prop}
    (needs : cognition → Pairing given thought matchesObject)
    (missing : (∀ i, ¬ given i) ∨ (∀ c, ¬ thought c) ∨
      (∀ i c, given i → thought c → ¬ matchesObject i c)) : ¬ cognition := by
  intro h
  obtain ⟨i,c,g,t,m⟩ := needs h
  rcases missing with a | b | d
  · exact a i g
  · exact b c t
  · exact d i c g t m

/-- AA IV 47–48. Kant describes making concepts sensible and bringing intuitions under
concepts. The formula takes the same pair in either order. -/
theorem correspondingIntuition :
    ∀ (I C : Type) (given : I → Prop) (thought : C → Prop) (matchesObject : I → C → Prop),
      (Pairing given thought matchesObject) ↔ (∃ (c : C), (thought c) ∧ (∃ (i : I), (given i) ∧
      (matchesObject i c))) := by
  intro I C given thought matchesObject
  constructor
  · exact fun ⟨i,c,g,t,m⟩ => ⟨c,t,i,g,m⟩
  · exact fun ⟨c,t,i,g,m⟩ => ⟨i,c,g,t,m⟩

/- 应用逻辑仍撇开对象的种类。 -/
/-- AA IV 49–50. Kant includes attention and its obstacles in applied general logic. The
formalization holds the subjective circumstance fixed. -/
theorem applicationAndAttention :
    ∀ (O S : Type) (rule : O → Prop) (facilitates : S → Prop), (∀ (x y : O), (rule x) → (rule y))
      → (∀ (x y : O) (s : S), (rule x) ∧ (facilitates s) → (rule y) ∧ (facilitates s)) := by
  intro O S rule facilitates general x y s h
  exact ⟨general x y h.1,h.2⟩

/-- AA IV 50–51. The witness is Kant's geometrical determination of space. His positive
account concerns how such representations are possible or applied a priori. -/
theorem geometricDetermination :
    ∀ (X : Type) (aPriori transcendental : X → Prop) (geometric : X), (aPriori geometric) →
      ¬transcendental geometric → ¬(∀ (x : X), (aPriori x) → (transcendental x)) := by
  intro X aPriori transcendental geometric prior distinction all
  exact distinction (all geometric prior)

/- A58–60。名义定义由 trueOf 表示。只凭形式给出充分且必要的判准，
   等价于同形式必同真值；逆向用“存在有这种形式的真判断”，不选代表。
   存在性证明并未提供一个可操作的判定法。 -/
def FormCriterion {J F : Type} (form : J → F) (trueOf : J → Prop) :=
  ∃ test : F → Prop, ∀ j, test (form j) ↔ trueOf j

theorem formCriterionIff {J F : Type} (form : J → F) (trueOf : J → Prop) :
    FormCriterion form trueOf ↔ OnEvidence form trueOf := by
  constructor
  · intro ⟨test,exactly⟩ x y eq hx
    have tx := (exactly x).mpr hx
    rw [eq] at tx
    exact (exactly y).mp tx
  · intro stable
    refine ⟨fun f => ∃ j, form j = f ∧ trueOf j, fun y => ⟨?_,?_⟩⟩
    · intro ⟨x,eq,hx⟩
      exact stable x y eq hx
    · exact fun hy => ⟨y,rfl,hy⟩

/- 符合形式规则的检验。 -/
/-- AA IV 52–53. The domain includes the possibility Kant describes, a judgment conforming to
logical form that nevertheless conflicts with its object. -/
theorem necessaryFormalTest :
    ∀ (J : Type) (agrees lawful : J → Prop), (∀ (j : J), (agrees j) → (lawful j)) → (∃ (j : J),
      (lawful j) ∧ ¬agrees j) → (∀ (j : J), ¬lawful j → ¬agrees j) ∧ ¬(∀ (j : J), (lawful j) →
      (agrees j)) := by
  intro J agrees lawful required possible
  obtain ⟨j,h,no⟩ := possible
  exact ⟨fun x bad yes => bad (required x yes),fun enough => no (enough j h)⟩

/- A60–64。一般逻辑的消极检验与先验分析论的对象条件分开。
   对象关系要求可给出的直观；没有直观时，独立的形式检验无从补足。 -/
theorem noUnrestrictedUse {I C : Type} {given : I → Prop} {thought : C → Prop}
    {matchesObject : I → C → Prop} {refers valid : C → Prop}
    (hasObject : ∀ c, valid c → refers c)
    (requiresIntuition : ∀ c, refers c → ∃ i, given i ∧ matchesObject i c)
    (someThought : ∃ c, thought c ∧ ∀ i, given i → ¬ matchesObject i c) :
    ¬ (∀ c, thought c → valid c) := by
  intro every
  obtain ⟨c,hc,empty⟩ := someThought
  obtain ⟨i,g,m⟩ := requiresIntuition c (hasObject c (every c hc))
  exact empty i g m

/- A64–67。总表须只收纯的、知性的、原初的概念，并穷尽符合条件者。
   补设每个合格概念可定位，同一位置的合格概念相同。前者保覆盖，
   后者保该概念确为表内的概念。仅有一张填满的表达不到此要求。 -/
def Root {X : Type} (pure intellectual primitive : X → Prop) (x : X) :=
  pure x ∧ intellectual x ∧ primitive x

theorem completeBySlots {X Slot : Type} (qualifies : X → Prop) (table : Slot → X)
    (placed : X → Slot → Prop) (sound : ∀ k, qualifies (table k))
    (fitsSlot : ∀ k, placed (table k) k)
    (locate : ∀ x, qualifies x → ∃ k, placed x k)
    (unique : ∀ k x y, qualifies x → qualifies y → placed x k → placed y k → x = y) :
    ∀ x, qualifies x ↔ ∃ k, table k = x := by
  intro x
  constructor
  · intro q
    obtain ⟨k,p⟩ := locate x q
    exact ⟨k,unique k (table k) x (sound k) q (fitsSlot k) p⟩
  · intro ⟨k,e⟩
    exact e ▸ sound k

/-- AA IV 56–58. The model gives a sufficient condition. Kant calls for a division grounded in
the idea of the whole. -/
theorem placeByPrinciple :
    ∀ (X S : Type) (basic : X → Prop) (place : X → S) (table : S → X), (∀ (x : X), (basic x) →
      (table ((place x))) = x) → (∀ (x : X), (basic x) → (∃ (s : S), (table s) = x)) ∧ (∀ (x y :
      X), (basic x) → (basic y) → (place x) = (place y) → x = y) := by
  intro X S basic place table recover
  exact ⟨fun x h => ⟨place x,recover x h⟩,fun x y hx hy eq => (recover x hx).symm.trans ((congrArg table eq).trans (recover y hy))⟩

/- 1781 初印 A68 与 1787 再版 B93 都先印 veränderlich 后印 Theilbaren。
   学院版 AA IV 58–59 和 III 85–86 均作 theilbar。
   同词传递见 mediatedPredication。两种读法分别见 predicatesInTwoReadings。 -/
theorem mediatedPredication {X : Type} {metal body predicate : X → Prop}
    (lower : ∀ x, metal x → body x) (higher : ∀ x, body x → predicate x) :
    ∀ x, metal x → predicate x :=
  fun x hx => higher x (lower x hx)

/-- AA IV 58–59, III 85–86. Both early printings at A68 and B93 have veränderlich before
Theilbaren. The Akademie text prints theilbar at the first occurrence. Each conditional keeps
its own predicate throughout. -/
theorem predicatesInTwoReadings :
    ∀ (X : Type) (metal body changeable divisible : X → Prop), (∀ (x : X), (metal x) → (body x)) →
      ((∀ (x : X), (body x) → (changeable x)) → (∀ (x : X), (metal x) → (changeable x))) ∧ ((∀ (x
      : X), (body x) → (divisible x)) → (∀ (x : X), (metal x) → (divisible x))) := by
  intro X metal body changeable divisible lower
  exact ⟨fun h => mediatedPredication lower h,fun h => mediatedPredication lower h⟩

/- A70–71。仅就无例外地应用谓词建模。把单称处理成只在等于 a 的
   情况下作全称消去，是模拟推理位置，不赋予康德所谓单称一个量域。 -/
theorem singularUse {X : Type} (a : X) (p : X → Prop) :
    (∀ x, x = a → p x) ↔ p a :=
  ⟨fun h => h a rfl,fun h _ e => e.symm ▸ h⟩

/-- AA IV 60–61. This conditional illustrates the difference in range while preserving the use
of singular judgments in inference. It does not assign a numerical size to a universal
judgment. -/
theorem singularRange :
    ∀ (X : Type) (a : X) (domain pred : X → Prop), (domain a) → (pred a) → (∃ (x : X), (domain x)
      ∧ ¬pred x) → (∀ (x : X), x = a → (domain x) ∧ (pred x)) ∧ ¬(∀ (x : X), (domain x) → (pred
      x)) := by
  intro X a domain pred member ha exampleInDomain
  obtain ⟨x,h,no⟩ := exampleInDomain
  exact ⟨(singularUse a (fun x => domain x ∧ pred x)).mpr ⟨member,ha⟩,fun all => no (all x h)⟩

/-- AA IV 61–62. The formula compares extensions under the stated domain condition. Kant
distinguishes the negative act of judgment from affirmation of a negative predicate and
assesses the gain in content. -/
theorem soulInRemainder :
    ∀ (X : Type) (possible mortal remaining : X → Prop) (soul : X), (∀ (x : X), (remaining x) ↔
      (possible x) ∧ ¬mortal x) → (possible soul) → (¬mortal soul ↔ (remaining soul)) := by
  intro X possible mortal remaining soul sphere member
  exact ⟨fun no => (sphere soul).mpr ⟨member,no⟩,fun h => ((sphere soul).mp h).2⟩

/- A73–75。假言判断只肯定后承关系，未各自断定两支。蕴涵是对
   可推得的最低检验，不穷尽原文“根据”的实义。 -/
theorem conditionalForce :
    (∀ p q : Prop, (p → q) → p → q) ∧
    ¬ (∀ p q : Prop, (p → q) → p) ∧ ¬ (∀ p q : Prop, (p → q) → q) :=
  ⟨fun _ _ h => h,fun h => h False False id,fun h => h False False id⟩

/- “世界由盲目偶然、内在必然或外因而有”作划分例。互斥和穷尽
   在此是划分的要求，并未证明这三种起源说确实构成这样的划分。 -/
theorem disjunctiveSphere {J : Type} [DecidableEq J] {holds : J → Prop}
    (cover : ∃ i, holds i)
    (exclusive : ∀ i j, holds i → holds j → i = j) (k : J) :
    (¬ holds k ↔ ∃ j, holds j ∧ j ≠ k) ∧
    (holds k ↔ ∀ j, j ≠ k → ¬ holds j) := by
  obtain ⟨i,hi⟩ := cover
  constructor
  · exact ⟨fun no => ⟨i,hi,fun e => no (e ▸ hi)⟩,
      fun ⟨j,hj,diff⟩ hk => diff (exclusive j k hj hk)⟩
  · constructor
    · exact fun hk j diff hj => diff (exclusive j k hj hk)
    · intro no
      have nn : ¬ ¬ i = k := fun ne => no i ne hi
      exact (Decidable.of_not_not nn : i = k) ▸ hi

/- AA IV 63。假言推论的大前提和小前提。 -/
/-- AA IV 63. Kant locates the problematic use of the antecedent in the major premise and the
assertoric use in the minor premise. Detachment is supplied as a rule of inference. -/
theorem assertoricMinor :
    ∀ (P : Type) (considered asserted : P → Prop) (consequence : P → P → Prop) (a b : P), (∀ (x y
      : P), (consequence x y) → (considered x) ∧ (considered y)) → (∀ (x y : P), (consequence x y)
      → (asserted x) → (asserted y)) → (consequence a b) → (considered a) ∧ (considered b) ∧
      ((asserted a) → (asserted b)) := by
  intro P considered asserted consequence a b present detach relation
  exact ⟨(present a b relation).1,(present a b relation).2,detach a b relation⟩

/- A76–79。十进位例。十个单位进为一组，保留未成组的余数。证明
   规则反复运用时保存累积个数；不从这个实例演绎所有综合的统一性。 -/
def amount (p : Nat × Nat) := 10*p.1 + p.2

def countOne (p : Nat × Nat) : Nat × Nat :=
  if p.2+1 = 10 then (p.1+1,0) else (p.1,p.2+1)

def countFrom (p : Nat × Nat) : Nat → Nat × Nat
  | 0 => p
  | n+1 => countOne (countFrom p n)

theorem carryStep (p : Nat × Nat) (small : p.2 < 10) :
    amount (countOne p) = amount p + 1 ∧ (countOne p).2 < 10 := by
  unfold countOne
  cases Nat.decEq (p.2+1) 10 with
  | isTrue eq =>
    rw [if_pos eq]
    change 10*(p.1+1)+0 = 10*p.1+p.2+1 ∧ 0 < 10
    rw [Nat.mul_succ,Nat.add_zero,Nat.add_assoc,eq]
    exact ⟨rfl,by decide⟩
  | isFalse ne =>
    rw [if_neg ne]
    exact ⟨(Nat.add_assoc (10*p.1) p.2 1).symm,Nat.lt_of_le_of_ne small ne⟩

theorem groupingPreserves (p : Nat × Nat) (small : p.2 < 10) (n : Nat) :
    amount (countFrom p n) = amount p + n ∧ (countFrom p n).2 < 10 := by
  induction n with
  | zero => exact ⟨rfl,small⟩
  | succ n ih =>
    obtain ⟨eq,lt⟩ := carryStep _ ih.2
    exact ⟨eq.trans (congrArg Nat.succ ih.1),lt⟩

theorem groupingIndependent (p : Nat × Nat) (u v : Nat) :
    countFrom (countFrom p u) v = countFrom p (u+v) := by
  induction v with
  | zero => rfl
  | succ v ih => exact congrArg countOne ih

/- AA IV 65–66。复核判断机能和范畴的对应。 -/
def rowOf : Category → Function
  | .unity => .universal
  | .plurality => .particular
  | .totality => .singular
  | .reality => .affirmative
  | .negation => .negative
  | .limitation => .infinite
  | .substance => .categorical
  | .causality => .hypothetical
  | .community => .disjunctive
  | .possibility => .problematic
  | .existence => .assertoric
  | .necessity => .apodictic

def Mirrors (pair : Function → Category) (back : Category → Function) :=
  (∀ f, back (pair f) = f) ∧ (∀ c, pair (back c) = c)

theorem tableCheck : Mirrors category rowOf :=
  ⟨by intro f; cases f <;> rfl,by intro c; cases c <;> rfl⟩


open Function Category in

/-- AA IV 65–66. The labels abbreviate inherence and subsistence, causality and dependence,
and reciprocal action. This checks the order in the relation column. -/
theorem relationRows :
    (category categorical) = substance ∧ (category hypothetical) = causality ∧ (category
      disjunctive) = community := by
  exact ⟨rfl,rfl,rfl⟩

/- 另给机能身份的条件重建。判断与综合使用的机能先分别编号；
   协调条件限于同一场合。旧模型 sameFunction 的方向由此前提和
   “按该机能通行地表达综合即应用相应纯概念”合成，未由表格推出。 -/
theorem coordinatedActs {X : Type} (judge synth : X → Function)
    (applies : X → Category → Prop)
    (identityAt : ∀ x, judge x = synth x)
    (express : ∀ x, applies x (category (synth x))) :
    ∀ x f, judge x = f → applies x (category f) := by
  intro x f jf
  rw [← jf,identityAt x]
  exact express x

/- A81–83。只证明任意有限构成可追溯到表内的根。组合方式是
   按本段的两类提示增设的语法，未给实质定义，不能保证词典已完备。 -/
inductive Branch (Mode : Type) where
  | root (c : Category)
  | withMode (p : Branch Mode) (m : Mode)
  | combine (p q : Branch Mode)

def HasRoot {Mode : Type} (c : Category) : Branch Mode → Prop
  | .root d => c = d
  | .withMode p _ => HasRoot c p
  | .combine p q => HasRoot c p ∨ HasRoot c q

theorem rootTraced {Mode : Type} (p : Branch Mode) :
    ∃ f, HasRoot (category f) p := by
  induction p with
  | root c => exact ⟨rowOf c,tableCheck.2 c⟩
  | withMode _ _ ih => exact ih
  | combine _ _ ih _ =>
    obtain ⟨f,h⟩ := ih
    exact ⟨f,Or.inl h⟩


/-- AA IV 68–69. An account of how a concept was acquired concerns possession. The demand for
a deduction attaches to the claim of pure use. No particular pure concept is assigned an
empirical origin here. -/
theorem empiricalAcquisition :
    ∀ (C : Type) (acquired account pureUse needsDeduction : C → Prop), (∀ (c : C), (account c) →
      (acquired c)) → (∀ (c : C), (pureUse c) → (needsDeduction c)) → (∀ (c : C), (account c) ∧
      (pureUse c) → (acquired c) ∧ (needsDeduction c)) := by
  intro C acquired account pureUse needsDeduction history demand c h
  exact ⟨history c h.1,demand c h.2⟩

/-- AA IV 69–71. The conclusion concerns the required account. The argument about how geometry
presents its objects explains why this issue is especially pressing for the categories. -/
theorem pureConceptDeduction :
    ∀ (C : Type) (pureUse justified relatesAPriori : C → Prop), (∀ (c : C), (pureUse c) →
      (justified c) → (relatesAPriori c)) → (∀ (c : C), (pureUse c) → ¬relatesAPriori c →
      ¬justified c) := by
  intro C pureUse justified relatesAPriori requires c pureUseOfC missing proof
  exact missing (requires c pureUseOfC proof)


/-- AA IV 71–73. Necessary ranges over the admitted cases. The implication records conformity
to the rule. The dependence of the effect on the cause is left to the passage. -/
theorem followingUnderRule :
    ∀ (W : Type) (a b : W → Prop), (Necessary (fun (w : W) => (a w) → (b w))) → (∀ (w : W), (a w)
      → (b w)) ∧ ¬(∃ (w : W), (a w) ∧ ¬b w) := by
  intro W a b rule
  exact ⟨rule,fun ⟨w,ha,no⟩ => no (rule w ha)⟩

/-- AA IV 71–73. The hypothesis strengthens customary succession to exceptionless agreement
within observation. The possible exception is conditional. Kant does not report an observed
exception. -/
theorem observedRegularity :
    ∀ (W : Type) (observed a b : W → Prop), (∀ (w : W), (observed w) → (a w) → (b w)) → (∀ (w :
      W), (a w) ∧ ¬b w → ¬observed w) ∧ ((∃ (w : W), (a w) ∧ ¬b w) → ¬(Necessary (fun (w : W) =>
      (a w) → (b w)))) := by
  intro W observed a b record
  exact ⟨fun w h seen => h.2 (record w seen h.1),fun ⟨w,h,no⟩ rule => no (rule w h)⟩

/- A92–94。X 是待认作经验对象的项目，R 是候选的思维方式。把
   “只通过它们”解释为：每一合格方式必须满足同一项要求。概念
   总在场可与途径替代相容；认识条件并不制造对象的实存。 -/
def Indispensable {X R : Type} (experience : X → Prop)
    (available : X → R → Prop) (uses : R → Prop) :=
  ∀ x, experience x → ∀ r, available x r → uses r

def NoAlternative {X R : Type} (experience : X → Prop)
    (available : X → R → Prop) (uses : R → Prop) :=
  ¬ ∃ x r, experience x ∧ available x r ∧ ¬ uses r

theorem necessityTest {X R : Type} {experience : X → Prop}
    {available : X → R → Prop} {uses : R → Prop}
    (stable : ∀ r, ¬ ¬ uses r → uses r) :
    Indispensable experience available uses ↔ NoAlternative experience available uses :=
  ⟨fun h ⟨x,r,e,a,n⟩ => n (h x e r a),
    fun h x e r a => stable r (fun n => h ⟨x,r,e,a,n⟩)⟩

/-- AA IV 73–74. The existential premise supplies actual witnesses within the model. The
necessity condition is the one to be proved in the deduction. -/
theorem conditionInUse :
    ∀ (X R : Type) (experience : X → Prop) (available : X → R → Prop) (uses : R → Prop),
      (Indispensable experience available uses) → (∀ (x : X), (experience x) → (∃ (r : R),
      (available x r))) → (∀ (x : X), (experience x) → (∃ (r : R), (available x r) ∧ (uses r))) := by
  intro X R experience available uses needed someWay x e
  obtain ⟨r,h⟩ := someWay x e
  exact ⟨r,h,needed x e r h⟩

/- 对任意指定的经验类型，若每项至少有一可行方式，又无一方式能绕过
   所需机能，则每项有相应范畴的应用。机能同一和通行表达来自 A79。
   A93 提出须证的条件，没有给出逐项排除替代的证明。 -/
theorem categoryRequirement {X R : Type} {experiences : X → Prop}
    {available : X → R → Prop} (judge synth : R → Function)
    (applies : R → Category → Prop) (f : Function)
    (possible : ∀ x, experiences x → ∃ r, available x r)
    (necessary : Indispensable experiences available (fun r => judge r = f))
    (same : ∀ r, judge r = synth r) (express : ∀ r, applies r (category (synth r))) :
    ∀ x, experiences x → ∃ r, available x r ∧ applies r (category f) := by
  intro x e
  obtain ⟨r,a⟩ := possible x e
  exact ⟨r,a,coordinatedActs judge synth applies same express r f (necessary x e r a)⟩


/-- AA IV 74. The repetition of the same manifold and the same synthesis follows Kant's
demonstratives. The existence of a synthesis and provision of its unity are assumed for this
account of cognition. -/
theorem sourcesOfOneSynthesis :
    ∀ (M S : Type) (survey : M → Prop) (combine : M → S → Prop) (unity : S → Prop) (m : M),
      (survey m) → (∀ (x : M), (survey x) → (∃ (s : S), (combine x s))) → (∀ (x : M) (s : S),
      (combine x s) → (unity s)) → (∃ (s : S), (survey m) ∧ (combine m s) ∧ (unity s)) := by
  intro M S survey combine unity m viewed synthesis unify
  obtain ⟨s,h⟩ := synthesis m viewed
  exact ⟨s,viewed,h,unify m s h⟩

/- A95–97。以感性提供的可能直观为域。若对象关系以相应直观为
   必要条件，完全不及该域的形式就不能有对象关系。不可把这个否定
   命题倒转成每种成分的组合都有对象。 -/
theorem outsideExperience {C I : Type} (objective : C → Prop)
    (possible : I → Prop) (corresponds : I → C → Prop)
    (needs : ∀ c, objective c → ∃ i, possible i ∧ corresponds i c)
    (c : C) (no : ∀ i, possible i → ¬ corresponds i c) :
    ¬ objective c := by
  intro h
  obtain ⟨i,p,k⟩ := needs c h
  exact no i p k

/-- AA IV 74–75. This sufficient test takes the omission to preclude satisfaction of the
condition. Merely leaving a condition unmentioned would not provide that premise. Kant's other
case concerns extension beyond experience. -/
theorem omittedCondition :
    ∀ (C I : Type) (corresponds : I → C → Prop) (possible required : I → Prop) (c : C), (∀ (i :
      I), (possible i) → (required i)) → (∀ (i : I), (corresponds i c) → ¬required i) → ¬(∃ (i :
      I), (possible i) ∧ (corresponds i c)) := by
  intro C I corresponds possible required c needs lacks
  rintro ⟨i,p,h⟩
  exact lacks i h (needs i p)

/- A97–100。综观给出杂多，把握要求依次走过并收合。把“走过”解释为
   依下标取项；若所有项都压进一个时点，就不能以这个办法辨出先后。
   下标只在有限段上用，未断言时间的基本单位离散。 -/
def Traversed (clock : Nat → Nat) (n : Nat) :=
  ∀ i j, i < j → j ≤ n → clock i < clock j

theorem apprehensionOrder {clock : Nat → Nat} {n : Nat}
    (order : Traversed clock (n+1)) :
    clock 0 ≠ clock (n+1) ∧ ¬ ∃ k, ∀ i, i ≤ n+1 → clock i = k := by
  have diff := Nat.ne_of_lt (order 0 (n+1) (Nat.zero_lt_succ n) (Nat.le_refl _))
  exact ⟨diff,fun ⟨_,all⟩ => diff
    ((all 0 (Nat.zero_le _)).trans (all (n+1) (Nat.le_refl _)).symm)⟩

/-- AA IV 78. The association runs from the representation of red to the thought of heavy
cinnabar. The supposition concerns the absence of a rule. A single variation in colour or
weight is insufficient to establish it. -/
theorem opportunityForReproduction :
    ∀ (R : Type) (association regularity : R → Prop) (redCinnabar : R), (∀ (r : R), (association
      r) → (regularity r)) → ¬regularity redCinnabar → ¬association redCinnabar := by
  intro R association regularity redCinnabar needs absent h
  exact absent (needs redCinnabar h)

/- A102。若一段在当前成立要求每一步可取回先前各项，则丢失任一
   旧项足以破坏完整性。反向逐项给出必要条件，未承诺已认出旧项。 -/
def Recalled (back : Nat → Nat → Prop) (n : Nat) :=
  ∀ i, i < n → back n i

theorem lostPart {back : Nat → Nat → Prop} {i n : Nat}
    (earlier : i < n) (forgot : ¬ back n i) : ¬ Recalled back n :=
  fun whole => forgot (whole i earlier)


open Threefold Stream in

/-- AA IV 79–80. Recognition is an explicit requirement of Threefold. Kant's counting example
motivates this condition on the synthesis. Reappearance considered alone would not supply it. -/
theorem recognitionInCounting :
    ∀ (R S : Type) (t : (Stream R S)) (a : (Threefold t)) (i j : Nat), i < j → (reproduces a j i)
      → (recognized a j i) ∧ (accompanies t ((act a j)) i) := by
  intro R S t a i j earlier back
  have h := a.identify i j earlier back
  exact ⟨h,a.oneAct i j h⟩


/-- AA IV 80–81. The rule governs how the three straight lines are joined. Its repeatable
availability is assumed. The statement models presentation under that rule. -/
theorem triangleByRule :
    ∀ (O I : Type) (occasion : O → Prop) (construct : O → I) (byRule triangle : I → Prop), (∀ (o :
      O), (occasion o) → (byRule ((construct o)))) → (∀ (i : I), (byRule i) → (triangle i)) → (∀
      (o : O), (occasion o) → (∃ (i : I), i = construct o ∧ (byRule i) ∧ (triangle i))) := by
  intro O I occasion construct byRule triangle can result o h
  have made := can o h
  exact ⟨construct o,rfl,made,result _ made⟩

/- AA IV 81–82。共同归属的充分条件见 sameOwner。 -/
def Together {R S : Type} (t : Stream R S) :=
  ∃ s, ∀ i, t.accompanies s i


/-- AA IV 81–82. Kant requires that the mind be able to become conscious of this identity. The
conclusion preserves the modal qualification. -/
theorem identityOfCombining :
    ∀ (X : Type) (oneExperience unity canRecognize : X → Prop), (∀ (x : X), (oneExperience x) →
      (unity x)) → (∀ (x : X), (unity x) → (canRecognize x)) → (∀ (x : X), (oneExperience x) →
      (canRecognize x)) := by
  intro X oneExperience unity canRecognize condition need x h
  exact need x (condition x h)


theorem sameOwner {R S : Type} {t : Stream R S} (a : Threefold t)
    (owner : S → S) (same : ∀ i, owner (a.act i) = owner (a.act 0))
    (inheritActs : ∀ s i, t.accompanies s i → t.accompanies (owner s) i) :
    Together t := by
  refine ⟨owner (a.act 0),?_⟩
  intro i
  rw [← same i]
  exact inheritActs _ _ (a.apprehend i (forms t.sense (t.received i)).1)

/- A110–114。所有记录同属一个意识与这些记录依给定的描述可按律
   关联是两项条件。把亲和性暂限于存在一条能据线索判定后项的规则。
   这是把规则读成判准的附加条件。 -/
def AffinityTest {X K : Type} (cue : X → K) (outcome : X → Prop) :=
  FormCriterion cue outcome

/-- AA IV 84–86. The variable ranges over manifolds of appearances. The second premise carries
the dependence of unity on law-governed connection. The proof assumes this dependence. -/
theorem affinityOfAppearances :
    ∀ (X : Type) (appearance canUnite underLaws : X → Prop), (∀ (x : X), (appearance x) →
      (canUnite x)) → (∀ (x : X), (canUnite x) → (underLaws x)) → (∀ (x : X), (appearance x) →
      (underLaws x)) := by
  intro X appearance canUnite underLaws possible connection x h
  exact connection x (possible x h)

theorem affinityByRule {X K : Type} {cue : X → K} {outcome : X → Prop}
    (uniform : ∀ i j, cue i = cue j → outcome i → outcome j) :
    AffinityTest cue outcome :=
  (formCriterionIff cue outcome).mpr uniform

/- A115–117 与注。每项能进入经验意识，且其经验意识都归于同一个
   统觉时，得到共同的可归属者。这一量词次序比每项各有意识强。
   结论不要求逐项都有实际发生的明晰自我意识。 -/
theorem commonApperception {R E S : Type} (canEnter : R → E → Prop)
    (belongs : E → S → Prop) (canOwn : S → R → Prop)
    (possible : ∀ r, ∃ e, canEnter r e)
    (one : ∃ s, ∀ e, belongs e s)
    (mediate : ∀ r e s, canEnter r e → belongs e s → canOwn s r) :
    ∃ s, ∀ r, canOwn s r := by
  obtain ⟨s,all⟩ := one
  refine ⟨s,fun r => ?_⟩
  obtain ⟨e,can⟩ := possible r
  exact mediate r e s can (all e)

/-- AA IV 87. The note sets aside the clarity and actuality of the representation of I. All
terms of the inference remain at the level of the possibility of connection. -/
theorem capacityForConnection :
    ∀ (X : Type) (cognitionPossible canConnect relatesToApperception : X → Prop), (∀ (x : X),
      (cognitionPossible x) → (canConnect x)) → (∀ (x : X), (canConnect x) →
      (relatesToApperception x)) → (∀ (x : X), (cognitionPossible x) → (relatesToApperception x)) := by
  intro X cognitionPossible canConnect relatesToApperception condition need x h
  exact need x (condition x h)

/-- AA IV 88–91. The test requires selection among continuations. It leaves open how many may
be permitted by the rule. -/
theorem selectiveReproduction :
    ∀ (X : Type) (next : X → X → Prop) (x y : X), (next x y) → (∃ (z : X), ¬next x z) → ¬(∀ (a b :
      X), (next a b)) ∧ (∃ (z : X), y ≠ z ∧ ¬next x z) := by
  intro X next x y linked someExcluded
  obtain ⟨z,no⟩ := someExcluded
  exact ⟨fun all => no (all x z),z,fun h => no (h ▸ linked),no⟩

/- A122–125。按“经验要求再生，再生要求联想，联想要求亲和性，
   亲和性要求先天综合”的依赖方向回溯。逆方向要另给经验材料等条件。 -/
theorem affinityChain {experience recall association affinity productive : Prop}
    (needsRecall : experience → recall)
    (needsAssociation : recall → association)
    (needsAffinity : association → affinity)
    (needsProductive : affinity → productive) :
    (experience → productive) ∧ (¬ productive → ¬ experience) := by
  have h := fun e => needsProductive (needsAffinity (needsAssociation (needsRecall e)))
  exact ⟨h,fun no e => no (h e)⟩


/-- AA IV 92–93. Specification names the dependence asserted by Kant. The proof takes this as
a premise and supplies no empirical content. -/
theorem particularEmpiricalLaw :
    ∀ (L : Type) (empirical pureLaw conforms : L → Prop) (specifies : L → L → Prop), (∀ (e : L),
      (empirical e) → (∃ (p : L), (pureLaw p) ∧ (specifies e p))) → (∀ (e p : L), (pureLaw p) →
      (specifies e p) → (conforms e)) → (∀ (e : L), (empirical e) → (conforms e)) := by
  intro L empirical pureLaw conforms specifies specific norm e h
  obtain ⟨p,law,s⟩ := specific e h
  exact norm e p law s

/- A128–130 的总结。要推出“唯一可能”，须排尽所有来源，并且说明
   仅从主体取来的东西没有根据决定独立对象。把这两点留作前提；
   对显象的积极证明仍须机能关联、统一性与不可替代性等前件。 -/
theorem soleGround {inItself external internal appearance independent valid : Prop}
    (domain : inItself ∨ appearance) (sources : inItself → external ∨ internal)
    (received : inItself → external → ¬ independent) (unbridged : inItself → internal → ¬ valid)
    (apriori : independent) (effective : valid) : appearance := by
  rcases domain with own | a
  · rcases sources own with o | s
    · exact False.elim (received own o apriori)
    · exact False.elim (unbridged own s effective)
  · exact a

end PhilosophyLean.KantCritiques.KrV.APath1781

namespace PhilosophyLean.KantCritiques.KpV.Deduction

open Preface
variable {A I X W R S : Type}

/- 第一章 I，第 72、79、82 页，回读 §§5–8。固定同一个给自己立法的
主体。用同一组充分立法根据来检验「形式独自决定」和「独立于现象」
的外延，避免把对质料独立直接等同于超验自由。两种根据与显象的关系
分别从 §5、§6 取得。这两个方向并没有说明意识活动本身如何发生。 -/
theorem twoDescriptions (c : Account A I X)
    (r : RationalForm c) (s : SensibleMatter c) :
    (FormAlone c.rule.determines ↔ Free c) ∧
    (Free c ↔ Independent c.rule.determines) := by
  have both : FormAlone c.rule.determines ↔ Free c :=
    ⟨fromForm c r, fromFreedom c s⟩
  exact ⟨both,both.symm.trans (reciprocal c.rule.determinate)⟩

/- 第 72、74、82–83 页。法则意识此处只取已承认的普遍约束内容。
要求一个实际的立法根据兼有两种规定，防止把「一切根据均不属现象」
空真地当作积极规定。可按理知秩序规定自身，取到此处为止。 -/
def ByReason (c : Account A I X) (x : X) :=
  c.legislates x ∧ c.kind x = .form ∧ ¬ c.appears x

theorem positiveDetermination (c : Account A I X) (r : RationalForm c)
    (conscious : Universal c.rule.valid) :
    Free c ∧ (∃ x, ByReason c x) ∧ (∀ x, c.legislates x → ByReason c x) := by
  have form := (Section8Notes.formalConclusion c.rule conscious).1
  have free := fromForm c r form
  have all : ∀ x, c.legislates x → ByReason c x := by
    intro x hx
    exact ⟨hx,(form _).mp ((c.realizes _).mpr ⟨x,hx,rfl⟩),free x hx⟩
  obtain ⟨x,hx,_⟩ := (c.realizes .form).mp ((form _).mpr rfl)
  exact ⟨free,⟨x,all x hx⟩,all⟩

/-- AA V 46–48. The shift of status concerns the practical use of the concept of freedom. -/
theorem moralLawAsPrincipleOfDeduction :
    ∀ (lawGiven determinesFreeCausality practicalReality merelyProblematic : Prop), (lawGiven →
      determinesFreeCausality) → (determinesFreeCausality → practicalReality) → (practicalReality
      → ¬merelyProblematic) → lawGiven → determinesFreeCausality ∧ practicalReality ∧
      ¬merelyProblematic := by
  intro lawGiven determinesFreeCausality practicalReality merelyProblematic law practical beyond given
  have b := law given
  have c := practical b
  exact ⟨b,c,beyond c⟩

/-- AA V 43. Existence of a copy is conditional. Kant speaks of the possible effect of the
archetype as determining the will. -/
theorem archetypeAndSensibleCopy :
    ∀ (X : Type) (sensibleCopy effectOfIdea preservesNaturalLaw : X → Prop), (∀ (x : X),
      (sensibleCopy x) → (effectOfIdea x)) → (∀ (x : X), (sensibleCopy x) → (preservesNaturalLaw
      x)) → (∃ (x : X), (sensibleCopy x)) → ∃ (x : X), (effectOfIdea x) ∧ (preservesNaturalLaw x) := by
  intro X sensibleCopy effectOfIdea preservesNaturalLaw idea nature given
  obtain ⟨x,h⟩ := given
  exact ⟨x,idea x h,nature x h⟩

/- 第 75 页。「算作证据」和「被视为有意说假话」的冲突指同一证言
在同一制度中的地位。若准则普遍化后人人都这样看待该类陈述，便无从
保留其证据功能。知悉意图并非单凭说谎实情就能推出。 -/
theorem testimony (evidence seenFalse : X → Prop)
    (incompatible : ∀ x, evidence x → ¬ seenFalse x)
    (publicRule : ∀ x, seenFalse x) : ¬ ∃ x, evidence x :=
  fun ⟨x,h⟩ => incompatible x h (publicRule x)

/-- AA V 44. Both predicates concern how a statement counts in the proposed order. They leave
the speaker’s private intentions aside. -/
theorem truthfulnessInGivingEvidence :
    ∀ (X : Type) (evidence regardedAsDeliberateFalsehood : X → Prop), (∀ (x : X), (evidence x) →
      ¬regardedAsDeliberateFalsehood x) → ¬(∃ (x : X), (evidence x) ∧
      (regardedAsDeliberateFalsehood x)) := by
  intro X evidence regardedAsDeliberateFalsehood inconsistent h
  obtain ⟨x,a,b⟩ := h
  exact inconsistent x a b

/-- AA V 44. The incompatibility with permanence is stated in the passage and supplied as a
premise. -/
theorem anEnduringOrderOfNature :
    ∀ (X : Type) (passesTest sustainsNature permitsArbitraryEnding : X → Prop), (∀ (x : X),
      (passesTest x) → (sustainsNature x)) → (∀ (x : X), (permitsArbitraryEnding x) →
      ¬sustainsNature x) → ∀ (x : X), (permitsArbitraryEnding x) → ¬passesTest x := by
  intro X passesTest sustainsNature permitsArbitraryEnding test fails x h a
  exact fails x h (test x a)

/-- AA V 45–46. The instance of unexecuted willing is conditional. The criterion comes from
Kant’s restriction of the practical task. -/
theorem lawfulnessOfWilling :
    ∀ (X : Type) (lawfulWilling meetsPracticalCondition executed : X → Prop), (∀ (x : X),
      (lawfulWilling x) → (meetsPracticalCondition x)) → (∃ (x : X), (lawfulWilling x) ∧ ¬executed
      x) → ∃ (x : X), (meetsPracticalCondition x) ∧ ¬executed x := by
  intro X lawfulWilling meetsPracticalCondition executed law ex
  obtain ⟨x,a,n⟩ := ex
  exact ⟨x,law x a,n⟩

/-- AA V 48–49. The same action is taken as both an empirical occurrence and imputable.
Compare the preface at AA V 6. -/
theorem indefiniteRegressAndPracticalDetermination :
    ∀ (X : Type) (empiricalEvent hasNaturalCondition imputableAct underPracticalLaw : X → Prop),
      (∀ (x : X), (empiricalEvent x) → (hasNaturalCondition x)) → (∀ (x : X), (imputableAct x) →
      (underPracticalLaw x)) → (∃ (x : X), (empiricalEvent x) ∧ (imputableAct x)) → ∃ (x : X),
      (hasNaturalCondition x) ∧ (underPracticalLaw x) := by
  intro X empiricalEvent hasNaturalCondition imputableAct underPracticalLaw cause law both
  obtain ⟨x,a,c⟩ := both
  exact ⟨x,cause x a,law x c⟩

/- 第 84–87、94–98 页。把同一行动的现象条件接回经验图式。
realized 是模型接口，要求此事件的必要前件可在这个行动的自然前因
中指认。因果说明有经验着落，意志的立法根据却不以此取得理论直观。 -/
theorem oneAction {t : KrV.Stream R S} {u : KrV.Understanding t}
    (k : KrV.Schema u) {m : Nat} (event : KrV.Experience t u m)
    (c : Account A I R) (r : RationalForm c) (law : Universal c.rule.valid)
    (realized : ∀ x, k.requiresBefore x (t.item m) → c.antecedent x)
    (cause intuition known : R → Prop) (link : ∀ x, c.legislates x → cause x)
    (needs : ∀ x, known x → intuition x) (sense : ∀ x, intuition x → c.appears x) :
    ∃ y x, k.order m y (t.item m) ∧ c.antecedent y ∧ ¬ c.legislates y ∧
      ByReason c x ∧ cause x ∧ ¬ known x ∧ y ≠ x := by
  obtain ⟨y,order,prior,_⟩ := KrV.secondAnalogy k event
  have ante := realized y prior
  have h := positiveDetermination c r law
  have notLaw : ¬ c.legislates y := fun l => h.1 y l (c.natural y ante)
  obtain ⟨x,cx,lx,na,nk⟩ := Reading.practicalCause c r law cause intuition known link needs sense
  exact ⟨y,x,order,ante,notLaw,h.2.2 x lx,cx,nk,fun eq => na (eq ▸ ante)⟩

/-- AA V 50, 55–56. The limitation concerns what this use of the concept itself yields. -/
theorem noTheoreticalInsightFromPracticalUse :
    ∀ (X : Type) (practicalUse causalDescription theoreticalInsight : X → Prop), (∀ (x : X),
      (practicalUse x) → (causalDescription x)) → (∀ (x : X), (practicalUse x) →
      ¬theoreticalInsight x) → (∃ (x : X), (practicalUse x)) → ∃ (x : X), (causalDescription x) ∧
      ¬theoreticalInsight x := by
  intro X practicalUse causalDescription theoreticalInsight cause scope ex
  obtain ⟨x,a⟩ := ex
  exact ⟨x,cause x a,scope x a⟩

/-- AA V 56. Kant qualifies the extension by the necessary connection to the determining
ground of the pure will. -/
theorem necessaryConnectionWithTheLaw :
    ∀ (X : Type) (extendedInPractice necessarilyLinkedToLaw extendsTheory : X → Prop), (∀ (x : X),
      (extendedInPractice x) → (necessarilyLinkedToLaw x)) → (∀ (x : X), (extendedInPractice x) →
      ¬extendsTheory x) → ∀ (x : X), (extendedInPractice x) → (necessarilyLinkedToLaw x) ∧
      ¬extendsTheory x := by
  intro X extendedInPractice necessarilyLinkedToLaw extendsTheory link limit x h
  exact ⟨link x h,limit x h⟩

/-- AA V 56. The reference is to an indeterminate object of this concept. Possibility is
supplied separately. -/
theorem anEmptyYetPossibleConcept :
    ∀ (noIntuition theoreticallyEmpty possible refersToIndeterminateObject : Prop), (noIntuition →
      theoreticallyEmpty) → (possible → refersToIndeterminateObject) → noIntuition → possible →
      theoreticallyEmpty ∧ refersToIndeterminateObject := by
  intro noIntuition theoreticallyEmpty possible refersToIndeterminateObject empty refers none possible1
  exact ⟨empty none,refers possible1⟩

end PhilosophyLean.KantCritiques.KpV.Deduction

namespace PhilosophyLean.KantCritiques.KpV.PracticalObject

variable {A I X W : Type}

/-- AA V 57–58. The law of the will determines whether we may will an action directed at the
object, supposing it within our power. The formula starts after a favourable judgment. The
executability condition is additional. -/
theorem willingAnActionWithinOurPower :
    ∀ (X : Type) (judgedGoodUnderLaw mayWillAction withinPower executable : X → Prop), (∀ (x :
      X), (judgedGoodUnderLaw x) → (mayWillAction x)) → (∀ (x : X), (mayWillAction x) →
      (withinPower x) → (executable x)) → ∀ (x : X), (judgedGoodUnderLaw x) → (mayWillAction x) ∧
      ((withinPower x) → (executable x)) := by
  intro X judgedGoodUnderLaw mayWillAction withinPower executable will execute x h
  have b := will x h
  exact ⟨b,execute x b⟩

/-- AA V 58–59. The criterion is conditional on making pleasure antecedent to the assessment. -/
theorem aMeansToThePleasant :
    ∀ (X : Type) (calledGoodUnderPleasure meansToPleasure goodRelativeToEnd : X → Prop), (∀ (x :
      X), (calledGoodUnderPleasure x) → (meansToPleasure x)) → (∀ (x : X), (meansToPleasure x) →
      (goodRelativeToEnd x)) → ∀ (x : X), (calledGoodUnderPleasure x) → (goodRelativeToEnd x) := by
  intro X calledGoodUnderPleasure meansToPleasure goodRelativeToEnd means relative x h
  exact relative x (means x h)

/-- AA V 59. Kant distinguishes the two uses of sub ratione boni in a note. -/
theorem desireAndTheConceptOfTheGood :
    ∀ (Reading Term : Type) (first second : Reading → Prop) (grounds : Reading → Term → Term →
      Prop) (desire good : Term), (∀ (r : Reading), (first r) → (grounds r desire good)) → (∀ (r :
      Reading), (second r) → (grounds r good desire)) → (∃ (r : Reading), (first r)) → (∃ (r :
      Reading), (second r)) → (∃ (r : Reading), (grounds r desire good)) ∧ (∃ (r : Reading),
      (grounds r good desire)) := by
  intro Reading Term first second grounds desire good one two left right
  obtain ⟨r,a⟩ := left
  obtain ⟨s,b⟩ := right
  exact ⟨⟨r,one r a⟩,⟨s,two s b⟩⟩

/-- AA V 60. Kant illustrates the meanings of Übel and Böse through the Stoic’s judgment about
his own pain. -/
theorem theStoicsPain :
    ∀ (pain harmsCondition lowersPersonalWorth : Prop), (pain → harmsCondition) → (pain →
      ¬lowersPersonalWorth) → pain → harmsCondition ∧ ¬lowersPersonalWorth := by
  intro pain harmsCondition lowersPersonalWorth felt worth attack
  exact ⟨felt attack,worth attack⟩

/- 第 109–113 页。「先」指足以据之立法。来自愉悦的条件会在有些
情状中缺失是实质前提。若把这个条件加进规则的效力判断，利用旧证明
与法则的普遍性冲突。反方向只取得一例「法则有效而没有这项先给的善」，
没有声称从排除对象优先就能导出全部善恶谓词。 -/
theorem priority (l : Legislation A I) (law : Universal l.valid)
    (good joy : A → I → Prop) (byFeeling : ∀ a i, good a i → joy a i)
    (variableJoy : ∃ a i, ¬ joy a i) :
    FormAlone l.determines ∧ ¬ (∀ a i, l.valid a i → good a i) ∧
    ∃ a i, l.valid a i ∧ ¬ good a i := by
  obtain ⟨a,i,missing⟩ := variableJoy
  have mat : Material good := ⟨joy,byFeeling,a,i,missing⟩
  exact ⟨(autonomy l law).1,fun h => objectFirst l h mat law,a,i,law a i,
    fun g => missing (byFeeling a i g)⟩

/- 第 113–114 页，回接第 75 页，预读辩证论。一个实践计划要求所有
许可情形覆盖德福配称，同时并不要求一切自然情形都满足这一点。
两结论在同一非空模型内同取；促进义务与可行性来自 Highest 的字段。 -/
theorem highestAfterLaw :
    FormAlone pureLaw.determines ∧ Need possibleOrders (Complete distribution) ∧
    (∃ w, possibleOrders.admissible w ∧ Complete distribution w) ∧
    ¬ NaturalNecessity distribution := by
  have law : Universal pureLaw.valid := fun _ _ => True.intro
  have form := (autonomy pureLaw law).1
  have need := highestModel.possible (highestModel.promote form)
  obtain ⟨w,h⟩ := possibleOrders.consistent
  exact ⟨form,need,⟨w,h,need w h⟩,fun all => Bool.noConfusion (all false True.intro True.intro)⟩

/-- AA V 65–67. The natural conditions concern the action as an appearance. Kant retains the
idea of a free ground. -/
theorem actionsUnderCategoriesOfFreedom :
    ∀ (X : Type) (actionOfWill appearsInSensibleWorld subjectToCategoriesOfNature : X → Prop), (∀
      (x : X), (actionOfWill x) → (appearsInSensibleWorld x)) → (∀ (x : X),
      (appearsInSensibleWorld x) → (subjectToCategoriesOfNature x)) → ∀ (x : X), (actionOfWill x)
      → (appearsInSensibleWorld x) ∧ (subjectToCategoriesOfNature x) := by
  intro X actionOfWill appearsInSensibleWorld subjectToCategoriesOfNature appears conditions x h
  have b := appears x h
  exact ⟨b,conditions x b⟩

/-- AA V 67. Modality introduces the transition from practical to moral principles only
problematically. The moral principles can subsequently be presented dogmatically through the
moral law. -/
theorem transitionThroughModality :
    ∀ (transitionIntroduced tentative principlesDeterminedByTable principlesCanBeDeterminedThroughLaw : Prop),
      (transitionIntroduced → tentative) → (tentative → ¬principlesDeterminedByTable) → transitionIntroduced →
      principlesCanBeDeterminedThroughLaw → ¬principlesDeterminedByTable ∧ principlesCanBeDeterminedThroughLaw := by
  intro transitionIntroduced tentative principlesDeterminedByTable principlesCanBeDeterminedThroughLaw mode scope intro1 law
  exact ⟨scope (mode intro1),law⟩

end PhilosophyLean.KantCritiques.KpV.PracticalObject

namespace PhilosophyLean.KantCritiques.KpV.TypeOfLaw

variable {W A : Type}

/- 第 119–123 页，member 表示判断者自己也在秩序中。只把通过检验
作为道德可能的必要条件。下列形式没有对任何实际行为的模仿率作假定。
将考察者在自身某种处境中必须能意愿的条件写入 accept 是重建步骤。 -/
def Pass (member : A → W → Prop) (follows : A → W → Prop)
    (accept : A → W → Prop) (self : A) :=
  ∃ w, member self w ∧ (∀ a, member a w → follows a w) ∧ accept self w

/-- pp. 122–123, AA V 69 with AA IV 423. The Critique asks the agent to consider being a
member of this order. Groundwork IV 423 speaks of losing all hope of assistance. The possible
occasions are those on which the agent needs help, and canHelp records availability of
assistance under the maxim. -/
theorem universalRefusal :
    ∀ (A W C : Type) (member indifferent : A → W → Prop) (need : W → C → Prop) (canHelp : A → W →
      C → Prop) (w : W), (∀ (a : A), (member a w) → (indifferent a w)) → (∀ (a : A) (c : C),
      (member a w) → (indifferent a w) → (need w c) → ¬canHelp a w c) → ¬(∃ (c : C) (a : A), (need
      w c) ∧ (member a w) ∧ (canHelp a w c)) := by
  intro A W C member indifferent need canHelp w all withheld h
  obtain ⟨c,a,n,m,available⟩ := h
  exact withheld a c m (all a m) n available

/-- p. 123, AA V 69–70 with AA IV 423. Read the question in the Typic with the fourth case in
Groundwork II. The practical requirement to retain some prospect of aid is a premise. The
contradiction concerns willing the law, leaving the continued existence of humankind open. -/
theorem willAndHope :
    ∀ (A W C : Type) (member indifferent accept : A → W → Prop) (need : W → C → Prop) (canHelp : A
      → W → C → Prop) (self : A), (∀ (w : W), (member self w) → (∃ (c : C), (need w c))) → (∀ (w :
      W), (member self w) → (accept self w) → (∃ (c : C), (need w c)) → (∃ (c : C) (a : A), (need
      w c) ∧ (member a w) ∧ (canHelp a w c))) → (∀ (w : W) (a : A) (c : C), (member a w) →
      (indifferent a w) → (need w c) → ¬canHelp a w c) → ¬Pass member indifferent accept self := by
  intro A W C member indifferent accept need canHelp self possible hope withheld h
  obtain ⟨w,me,all,yes⟩ := h
  exact universalRefusal A W C member indifferent need canHelp w all (withheld w)
    (hope w me yes (possible w me))

/- 第 122–124 页，回用第 49 页寄存物。和实际会不会跟着欺骗分开，
先问在同一制度下普遍化是否可行，再经由必要条件作负面判定。 -/
theorem depositVerdict (a : A) (morallyPossible : Prop)
    (required : morallyPossible → PassesDepositTest a) :
    ¬ morallyPossible := fun h => typic a (required h)

/-- AA V 71. The premise concerns requiring a feeling to determine the will. A feeling may
also arise from the law. -/
theorem actingThroughAnAntecedentFeeling :
    ∀ (X : Type) (requiresFeeling conforms directlyFromLaw hasMoralWorth : X → Prop), (∀ (x : X),
      (requiresFeeling x) → ¬directlyFromLaw x) → (∀ (x : X), (hasMoralWorth x) → (directlyFromLaw
      x)) → (∃ (x : X), (requiresFeeling x) ∧ (conforms x)) → ∃ (x : X), (conforms x) ∧
      ¬hasMoralWorth x := by
  intro X requiresFeeling conforms directlyFromLaw hasMoralWorth indirect law ex
  obtain ⟨x,a,b⟩ := ex
  exact ⟨x,b,fun d => indirect x a (law x d)⟩

end PhilosophyLean.KantCritiques.KpV.TypeOfLaw

namespace PhilosophyLean.KantCritiques.KpV.Incentive

variable {A I W X : Type}

/- 第三章，第 126–128、144、158 页。旧模型的 motive 是足以规定
选择的根据。把需要预先唤起感觉的情形归到质料规定，须另给这样的归类
前提。合规而另有质料决定根据，与同一行为伴有愉快，须分别检验。 -/
theorem letterAndSpirit (x : Deed) (legal : x.conforms) :
    Worth x ↔ ¬ x.motive .matter := by
  constructor
  · intro h
    exact (reciprocal x.determined).mp h.2
  · intro h
    exact ⟨legal,(reciprocal x.determined).mpr h⟩

theorem accompanyingPleasure :
    ∃ (x y : Deed) (pleasant : Deed → Prop),
      pleasant x ∧ pleasant y ∧ x.conforms ∧ y.conforms ∧ Worth x ∧
      ¬ x.motive .matter ∧ y.motive .matter ∧ ¬ Worth y := by
  let x : Deed := ⟨True,fun g => g = .form,.form,rfl⟩
  let y : Deed := ⟨True,fun _ => True,.form,True.intro⟩
  have worth := (letterAndSpirit x True.intro).mpr Ground.noConfusion
  exact ⟨x,y,fun z => z.conforms,True.intro,True.intro,True.intro,True.intro,worth,
    Ground.noConfusion,True.intro,noVirtueFromHappiness (x := y) True.intro⟩

/- 第 129–132 页。自爱受限，想把私人偏好升为立法根据的自负遭排除。
限制把欲求留在与法则相容的行动上。这条选择规则出自解释，不从
「形式」二字中分析出具体行动的道德许可。 -/
def Limited (desires allowed : X → Prop) (x : X) := desires x ∧ allowed x

theorem limitsOfSelfLove (l : Legislation A I) (law : Universal l.valid)
    (desires allowed : X → Prop)
    (compatible : ∃ x, desires x ∧ allowed x)
    (conflict : ∃ x, desires x ∧ ¬ allowed x) :
    (∃ x, Limited desires allowed x) ∧
    (∃ y, desires y ∧ ¬ Limited desires allowed y) ∧
    ¬ l.determines .matter := by
  obtain ⟨y,d,no⟩ := conflict
  exact ⟨compatible,⟨y,d,fun h => no h.2⟩,(autonomy l law).2⟩

/- 第 132–134、139–140 页。「减少障碍就是促进活动」的一个精确定义。
reason 给出原已由法则支持的行动。阻力消失只有在被释放的行动原为
法则所支持时才扩大可起作用的范围。这个表示不量化痛感，也不证明实际
服从或敬重必然发生。 -/
def Unblocked (reason resistance : X → Prop) (x : X) :=
  reason x ∧ ¬ resistance x

theorem removal (reason before after : X → Prop)
    (less : ∀ x, after x → before x)
    (classify : ∀ x, before x ∨ ¬ before x) :
    (∀ x, Unblocked reason before x → Unblocked reason after x) ∧
    ((∃ x, Unblocked reason after x ∧ ¬ Unblocked reason before x) ↔
      ∃ x, reason x ∧ before x ∧ ¬ after x) := by
  refine ⟨fun x h => ⟨h.1,fun a => h.2 (less x a)⟩,?_,?_⟩
  · intro ⟨x,h,no⟩
    exact ⟨x,h.1,(classify x).resolve_right (fun n => no ⟨h.1,n⟩),h.2⟩
  · intro ⟨x,r,b,a⟩
    exact ⟨x,⟨r,a⟩,fun u => u.2 b⟩

/-- AA V 73–76. Kant specifies the increase as relative to the impulses of sensibility. -/
theorem restraintOfConceit :
    ∀ (checkedConceit obstacleDiminished greaterRelativeWeight : Prop), (checkedConceit →
      obstacleDiminished) → (obstacleDiminished → greaterRelativeWeight) → checkedConceit →
      obstacleDiminished ∧ greaterRelativeWeight := by
  intro checkedConceit obstacleDiminished greaterRelativeWeight check1 weight law
  have b := check1 law
  exact ⟨b,weight b⟩

/- 第 134–135、141–144 页。敬重的感受性条件与它的原因分列。
lawEffect 说明法则在有限主体上的作用，由文本提供，未通过减少
阻碍代证。敬重不能算作先行的决定根据。 -/
theorem respectInFiniteSubject (l : Legislation A I) (law : Universal l.valid)
    (x : Deed) (same : x.motive = l.determines) (right : x.conforms)
    (affected feels prior : Prop)
    (lawEffect : affected → FormAlone x.motive → feels)
    (requiresSense : feels → affected)
    (ifPrior : prior → x.motive .matter) :
    Worth x ∧ (feels ↔ affected) ∧ ¬ prior := by
  have form : FormAlone x.motive := same.symm ▸ (autonomy l law).1
  exact ⟨⟨right,form⟩,⟨requiresSense,fun a =>
    (respect (x := x) l law same right feels (lawEffect a)).2.1⟩,
    fun p => (reciprocal x.determined).mp form (ifPrior p)⟩

/-- AA V 77–78. The attribution is conjectural and does not measure innate talent. -/
theorem skillRegardedAsMerit :
    ∀ (X : Type) (attributedToCultivation countedAsMerit checksConceit : X → Prop), (∀ (x : X),
      (attributedToCultivation x) → (countedAsMerit x)) → (∀ (x : X), (countedAsMerit x) →
      (checksConceit x)) → ∀ (x : X), (attributedToCultivation x) → (countedAsMerit x) ∧
      (checksConceit x) := by
  intro X attributedToCultivation countedAsMerit checksConceit merit effect x h
  have b := merit x h
  exact ⟨b,effect x b⟩

/-- AA V 85. Kant first requires signs that deeds involving great sacrifice were done wholly out
of respect for duty. The inference concerns the motive to invoke when presenting such deeds for
imitation. -/
theorem examplesForImitation :
    ∀ (X : Type) (fitForPresentationAsExample requiresRespect appealsOnlyToEnthusiasm : X → Prop), (∀ (x
      : X), (fitForPresentationAsExample x) → (requiresRespect x)) → (∀ (x : X), (appealsOnlyToEnthusiasm
      x) → ¬requiresRespect x) → ∀ (x : X), (appealsOnlyToEnthusiasm x) → ¬fitForPresentationAsExample x := by
  intro X fitForPresentationAsExample requiresRespect appealsOnlyToEnthusiasm duty fervour x c a
  exact fervour x c (duty x a)

/- 第 145–150 页。把出于命令能做的行动，与能按照命令立即产生的
倾向区分。若应当预设能，无法仅凭命令唤起的爱便不是直接命令的内容。
能致力于此与已具足此意向可分；并未从可行性单独证明努力的义务。 -/
theorem practicalLove (command can : X → Prop) (love strive : X)
    (oughtCan : ∀ x, command x → can x)
    (noInstantInclination : ¬ can love) (pursue : command strive) :
    ¬ command love ∧ can strive ∧ strive ≠ love :=
  ⟨fun h => noInstantInclination (oughtCan love h),oughtCan strive pursue,
    fun e => noInstantInclination (e ▸ oughtCan strive pursue)⟩

/- 第 149–151 页，回读 §7，预读第 220 页。用每个活着的阶段都仍
可能受诱惑来排除已达到圣洁。把继续趋近作为明示前提，借用辩证论
的进程模型。仍有诱惑的可能，不等于每次都违背法则。 -/
theorem striving (live tempted holy : W → Nat → Prop)
    (finite : ∀ w n, live w n → tempted w n)
    (ideal : ∀ w n, holy w n → ¬ tempted w n)
    (w : W) (start : live w 0)
    (advance : ∀ n, live w n → ¬ holy w n → live w (n+1)) :
    ∀ n, live w n ∧ ¬ holy w n := by
  let r : Progress W := ⟨live,holy,fun v n h k => ideal v n k (finite v n h)⟩
  have cont := endless (r := r) (w := w) ⟨start,advance⟩
  exact fun n => ⟨cont n,r.finite w n (cont n)⟩

/- 第 154–156 页。将「受作用者本人的意志也可能立此法」作为必要
条件，明确量化到每一位受到作用的人，包括本人。立法的可能性不是
此刻事实上同意。这里只证明这项规范约束的后果，不从自由直接推出
人即目的。 -/
def Compatibility (patient : X → A → Prop) (couldLegislate : A → X → Prop)
    (x : X) := ∀ a, patient x a → couldLegislate a x

theorem endsInThemselves (patient : X → A → Prop)
    (couldLegislate : A → X → Prop) (permitted : A → X → Prop)
    (respectAll : ∀ agent x, permitted agent x → Compatibility patient couldLegislate x)
    {a : A} {x : X} (affected : patient x a) (no : ¬ couldLegislate a x) :
    ¬ permitted a x ∧ ∀ agent, ¬ permitted agent x := by
  have reject : ∀ agent, ¬ permitted agent x :=
    fun agent h => no (respectAll agent x h a affected)
  exact ⟨reject a,reject⟩

/-- AA V 87. The prohibition extends to a person’s use of their own humanity. -/
theorem humanityAsSubjectOfTheLaw :
    ∀ (X : Type) (rationalCreature subjectOfLaw endInItself disposableAsMereMeans : X → Prop), (∀
      (x : X), (rationalCreature x) → (subjectOfLaw x)) → (∀ (x : X), (subjectOfLaw x) →
      (endInItself x)) → (∀ (x : X), (endInItself x) → ¬disposableAsMereMeans x) → ∀ (x : X),
      (rationalCreature x) → (endInItself x) ∧ ¬disposableAsMereMeans x := by
  intro X rationalCreature subjectOfLaw endInItself disposableAsMereMeans subject end1 limit x h
  have c := end1 x (subject x h)
  exact ⟨c,limit x c⟩

end PhilosophyLean.KantCritiques.KpV.Incentive

namespace PhilosophyLean.KantCritiques.KpV.Elucidation

variable {A I W X : Type}

/- 批判性阐明，第 159–164 页。用同一个客观合规判词，检验大前提
和涵摄是否已经给出主体的动机。抽象原则是 Universal，应用后
的合律性以 x.conforms 标记。还需由主体把法则当作根据。 -/
theorem practicalSyllogism (l : Legislation A I) (law : Universal l.valid) :
    (∀ x : Deed, x.conforms → x.motive = l.determines → Worth x) ∧
    (∃ x : Deed, x.conforms ∧ ¬ Worth x ∧ x.motive ≠ l.determines) := by
  have enough : ∀ x : Deed, x.conforms → x.motive = l.determines → Worth x :=
    fun _ right adopts => ⟨right,adopts.symm ▸ (autonomy l law).1⟩
  obtain ⟨_,x,_,eq,_,no⟩ := exercises True True.intro
  have right : x.conforms := eq.symm ▸ True.intro
  exact ⟨enough,x,right,no,fun e => no (enough x right e)⟩

/-- AA V 92–93. The passage concerns the agent’s judgment about what ought to happen. -/
theorem truthfulnessWhenAdvantageConflicts :
    ∀ (lawConsidered judgesForTruth prefersGain retainsSelfRespect : Prop), (lawConsidered →
      judgesForTruth) → (judgesForTruth → ¬prefersGain) → (judgesForTruth → retainsSelfRespect) →
      lawConsidered → retainsSelfRespect ∧ ¬prefersGain := by
  intro lawConsidered judgesForTruth prefersGain retainsSelfRespect law excludes preserves considered
  have b := law considered
  exact ⟨preserves b,excludes b⟩

theorem indirectRequirement (p : Project W) (duty means : W → Prop)
    (satisfies : Need p duty) (necessary : ∀ w, duty w → means w)
    (insufficient : ∃ w, p.speculative w ∧ means w ∧ ¬ duty w) :
    Need p means ∧ (∃ w, p.speculative w ∧ duty w ∧ means w) ∧
    ¬ (∀ w, p.speculative w → (means w ↔ duty w)) := by
  have need : Need p means := fun w h => necessary w (satisfies w h)
  obtain ⟨v,alt,yes,no⟩ := insufficient
  obtain ⟨w,h⟩ := p.consistent
  exact ⟨need,⟨w,p.noConflict w h,satisfies w h,need w h⟩,
    fun all => no ((all v alt).mp yes)⟩

/-- AA V 94–97. Kant includes inner representations among possible antecedents of an action. -/
theorem freedomAsAPsychologicalProperty :
    ∀ (X : Type) (determinedByPriorRepresentation determinedInTime belongsToMechanism : X → Prop),
      (∀ (x : X), (determinedByPriorRepresentation x) → (determinedInTime x)) → (∀ (x : X),
      (determinedInTime x) → (belongsToMechanism x)) → ∀ (x : X), (determinedByPriorRepresentation
      x) → (belongsToMechanism x) := by
  intro X determinedByPriorRepresentation determinedInTime belongsToMechanism timed mechanism x h
  exact mechanism x (timed x h)

end PhilosophyLean.KantCritiques.KpV.Elucidation

namespace PhilosophyLean.KantCritiques.KU.Finality

variable {A C E S X W : Type}

/- KU，1790 初版，§10 第 32–34 页。产物可以是对象的形式，也可以是
   其实存。表象先于并规定产生该效果的原因，不让尚未出现的效果本身
   反向致因。用严格先行关系将这一读法的后果单列。 -/
def EndOrder (prior : E → E → Prop) (idea cause effect : E) :=
  prior idea cause ∧ prior cause effect

theorem representationIsNotProduct {prior : E → E → Prop} {idea cause effect : E}
    (asym : ∀ u v, prior u v → ¬ prior v u)
    (order : EndOrder prior idea cause effect) :
    idea ≠ effect ∧ ¬ prior effect cause := by
  have no := asym cause effect order.2
  exact ⟨fun eq => no (eq ▸ order.1), no⟩

/-- AA V 220–221. If intelligibility only by analogy with a will warrants purposiveness in
reflection, this condition together with withholding an actual end yields purposiveness
without positing an end. -/
theorem purposivenessWithoutEnd :
    ∀ (intelligibleOnlyByAnalogy purposiveInReflection positsActualEnd : Prop),
      (intelligibleOnlyByAnalogy → purposiveInReflection) → intelligibleOnlyByAnalogy →
      (¬positsActualEnd) → purposiveInReflection ∧ ¬positsActualEnd := by
  intro intelligibleOnlyByAnalogy purposiveInReflection positsActualEnd h a n
  exact ⟨h a,n⟩

/-- AA V 221. If a subjective end as ground introduces interest and pure taste excludes such
interest, no subjective end grounds pure taste. -/
theorem subjectiveEnd :
    ∀ (X : Type) (subjectiveEnd determinesByInterest pureTaste : X → Prop), (∀ (x : X),
      (subjectiveEnd x) → (determinesByInterest x)) → (∀ (x : X), (pureTaste x) →
      ¬determinesByInterest x) → ∀ (x : X), (pureTaste x) → ¬subjectiveEnd x := by
  intro X subjectiveEnd determinesByInterest pureTaste h j x c a
  exact j x c (h x a)

/-- AA V 221. If an objective end grounds judgment only through a determining concept of the
object and pure taste excludes that determination, it excludes such an end as ground. -/
theorem objectiveEnd :
    ∀ (X : Type) (objectiveEnd takesObjectConceptAsDeterminingGround pureTaste : X → Prop), (∀ (x : X),
      (objectiveEnd x) → (takesObjectConceptAsDeterminingGround x)) → (∀ (x : X), (pureTaste x) →
      ¬takesObjectConceptAsDeterminingGround x) → ∀ (x : X), (pureTaste x) → ¬objectiveEnd x := by
  intro X objectiveEnd takesObjectConceptAsDeterminingGround pureTaste h j x c a
  exact j x c (h x a)

/-- AA V 218, 221–222. If identity of the state with feeling excludes a distinct causal
effect, the stated identity and determination of the will yield determination without a second
effect. -/
theorem willAndFeeling :
    ∀ (sameState separateCausalEffect willDetermined : Prop), (sameState → ¬separateCausalEffect)
      → sameState → willDetermined → willDetermined ∧ ¬separateCausalEffect := by
  intro sameState separateCausalEffect willDetermined h a c
  exact ⟨c,h a⟩

/-- AA V 289–290. Given pleasure in perception and an a priori claim to universal validity, if
reporting this pleasure is empirical, the empirical judgment accompanies the a priori claim. -/
theorem claimOfValidity :
    ∀ (pleasureGiven judgmentEmpirical validityClaimedAPriori : Prop), (pleasureGiven →
      judgmentEmpirical) → pleasureGiven → validityClaimedAPriori → judgmentEmpirical ∧
      validityClaimedAPriori := by
  intro pleasureGiven judgmentEmpirical validityClaimedAPriori h a c
  exact ⟨h a,c⟩

/- §10 的维持和 §12 的内在因果性。用逐次注意的更新检验两种逗留。
   previous 起初为真，自己延续或由新的刺激唤起。以连续的有限步
   解释逗留；此理想化不声称现实观赏不会中断。 -/
def Attend (self : Bool) (cue : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => (self && Attend self cue n) || cue n

theorem twoWaysOfLingering (cue : Nat → Bool) :
    (∀ n, Attend true cue n = true) ∧
    (∀ n, Attend false cue n = Attend true cue n) ↔ ∀ n, cue n = true := by
  have self : ∀ n, Attend true cue n = true := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Attend, ih]; rfl
  constructor
  · intro both n
    exact (both.2 (n+1)).trans (self (n+1))
  · intro every
    refine ⟨self,?_⟩
    intro n
    rw [self n]
    cases n with
    | zero => rfl
    | succ n => exact every n

/- §§9、12。评判在先与“意识就是愉悦”可并存，条件是把在先的评判
   与作为其效果的意识分开。若把前者也认作这一意识，又把在先解释成
   严格因果在先，就会矛盾。同一性本身在这里是康德的前提。 -/
theorem priorityAndIdentity (causes : E → E → Prop) (strict : ∀ e, ¬ causes e e)
    (assessing awareness delight : E) (prior : causes assessing delight)
    (same : awareness = delight) :
    causes assessing awareness ∧ assessing ≠ awareness ∧ ¬ causes awareness delight := by
  subst delight
  exact ⟨prior, fun h => strict awareness (h ▸ prior), strict awareness⟩

/-- AA V 223–224. If determining charm introduces an empirical ground excluding purity,
judgment based on charm has an empirical ground and lacks purity. -/
theorem charmInJudging :
    ∀ (X : Type) (charmDetermines empiricalGround pureTaste : X → Prop), (∀ (x : X),
      (charmDetermines x) → (empiricalGround x)) → (∀ (x : X), (empiricalGround x) → ¬pureTaste x)
      → ∀ (x : X), (charmDetermines x) → (empiricalGround x) ∧ ¬pureTaste x := by
  intro X charmDetermines empiricalGround pureTaste h j x a
  exact ⟨h x a,j x (h x a)⟩

/-- AA V 223–224. If pure taste excludes empirical grounds and determining emotion introduces
one, pure taste excludes that role of emotion. -/
theorem emotionInJudging :
    ∀ (X : Type) (pureTaste empiricalGround emotionDetermines : X → Prop), (∀ (x : X), (pureTaste
      x) → ¬empiricalGround x) → (∀ (x : X), (emotionDetermines x) → (empiricalGround x)) → ∀ (x :
      X), (pureTaste x) → ¬emotionDetermines x := by
  intro X pureTaste empiricalGround emotionDetermines h j x a c
  exact h x a (j x c)

/-- AA V 224–226. If purity requires uninterrupted uniformity and that uniformity is formal, a
pure simple sensation exhibits this formal feature. -/
theorem pureSensation :
    ∀ (X : Type) (pureSensation uninterruptedUniformity formalFeature : X → Prop), (∀ (x : X),
      (pureSensation x) → (uninterruptedUniformity x)) → (∀ (x : X), (uninterruptedUniformity x) →
      (formalFeature x)) → ∀ (x : X), (pureSensation x) → (uninterruptedUniformity x) ∧
      (formalFeature x) := by
  intro X pureSensation uninterruptedUniformity formalFeature h j x a
  exact ⟨h x a,j x (h x a)⟩

/-- AA V 224–226. If colour applied to an outline enlivens sensation without sufficing for
beauty, the use of colour here has that effect and remains insufficient on its own. -/
theorem colourAndOutline :
    ∀ (illuminatesOutline heightensSensation sufficesForBeauty : Prop), (illuminatesOutline →
      heightensSensation) → (illuminatesOutline → ¬sufficesForBeauty) → illuminatesOutline →
      heightensSensation ∧ ¬sufficesForBeauty := by
  intro illuminatesOutline heightensSensation sufficesForBeauty h j a
  exact ⟨h a,j a⟩

/-- AA V 227–228. If assessing perfection requires a concept of what the thing should be and
this involves an end, assessment requires representing an end. -/
theorem perfectionRequiresEnd :
    ∀ (X : Type) (perfectionJudged conceptOfWhatItShouldBe endRepresented : X → Prop), (∀ (x : X),
      (perfectionJudged x) → (conceptOfWhatItShouldBe x)) → (∀ (x : X), (conceptOfWhatItShouldBe
      x) → (endRepresented x)) → ∀ (x : X), (perfectionJudged x) → (endRepresented x) := by
  intro X perfectionJudged conceptOfWhatItShouldBe endRepresented h j x a
  exact j x (h x a)

/-- AA V 227–228. Given the circular clearing without the thought of dancing, an appraisal of
its perfection for dancing requiring this thought cannot yet be made. -/
theorem dancingGreen :
    ∀ (perfectionAsDanceFloor dancingEndRepresented circularClearing : Prop),
      (perfectionAsDanceFloor → dancingEndRepresented) → (¬dancingEndRepresented) →
      circularClearing → circularClearing ∧ ¬perfectionAsDanceFloor := by
  intro perfectionAsDanceFloor dancingEndRepresented circularClearing h n c
  exact ⟨c,fun a => n (h a)⟩

/-- AA V 227–228. If grounding in a confused concept is conceptual determination and such
determination excludes purity, the proposed account of beauty entails determination and
excludes pure taste. -/
theorem obscureConcept :
    ∀ (X : Type) (groundedOnConfusedConcept groundedOnConcept pureTaste : X → Prop), (∀ (x : X),
      (groundedOnConfusedConcept x) → (groundedOnConcept x)) → (∀ (x : X), (groundedOnConcept x) →
      ¬pureTaste x) → ∀ (x : X), (groundedOnConfusedConcept x) → (groundedOnConcept x) ∧
      ¬pureTaste x := by
  intro X groundedOnConfusedConcept groundedOnConcept pureTaste h j x a
  exact ⟨h x a,j x (h x a)⟩

/- §16 第 48–52 页。applied 是简化的合取读法：保留形式评价，并
   要求对特定用途也合宜。是否具备目的知识与实际采用它分开；
   把未采用的情形细分为不知或抽去，需要判定是否知道。 -/
def Applied (form knows brackets fits : Prop) :=
  form ∧ ((knows ∧ ¬ brackets) → fits)

theorem disputeCriterion {form knows brackets fits : Prop}
    [Decidable knows] :
    (form ∧ ¬ Applied form knows brackets fits) ↔
    (form ∧ knows ∧ ¬ brackets ∧ ¬ fits) := by
  constructor
  · intro ⟨good, denied⟩
    have notFit : ¬ fits := fun h => denied ⟨good,fun _ => h⟩
    have noBracketing : ¬ brackets := fun h =>
      denied ⟨good,fun use => False.elim (use.2 h)⟩
    by_cases k : knows
    · exact ⟨good,k,noBracketing,notFit⟩
    · exact False.elim (denied ⟨good,fun use => False.elim (k use.1)⟩)
  · intro ⟨good,knowsIt,used,no⟩
    exact ⟨good,fun h => no (h.2 ⟨knowsIt,used⟩)⟩

theorem botanist {form fits : Prop} :
    (Applied form True True fits ↔ form) ∧
    (Applied form False False fits ↔ form) ∧
    (Applied form True False fits ↔ form ∧ fits) := by
  exact ⟨⟨And.left,fun h => ⟨h,fun use => False.elim (use.2 True.intro)⟩⟩,
    ⟨And.left,fun h => ⟨h,fun use => False.elim use.1⟩⟩,
    ⟨fun h => ⟨h.1,h.2 ⟨True.intro,id⟩⟩,fun h => ⟨h.1,fun _ => h.2⟩⟩⟩

/-- AA V 231–232. If an objective criterion settles beauty by concepts and pure taste excludes
such a decision, that criterion cannot govern pure taste. -/
theorem ruleForBeauty :
    ∀ (X : Type) (ruleByConcept settlesByConcept pureTaste : X → Prop), (∀ (x : X), (ruleByConcept
      x) → (settlesByConcept x)) → (∀ (x : X), (pureTaste x) → ¬settlesByConcept x) → ∀ (x : X),
      (pureTaste x) → ¬ruleByConcept x := by
  intro X ruleByConcept settlesByConcept pureTaste h j x c a
  exact j x c (h x a)

/-- AA V 231–232. If showing taste in imitation requires the ability to judge the model and this
ability requires being able to judge for oneself, both capacities are necessary. -/
theorem judgingTheModel :
    ∀ (X : Type) (showsTaste canJudgeModel canJudgeForOneself : X → Prop), (∀ (x : X), (showsTaste x)
      → (canJudgeModel x)) → (∀ (x : X), (canJudgeModel x) → (canJudgeForOneself x)) → ∀ (x : X),
      (showsTaste x) → (canJudgeModel x) ∧ (canJudgeForOneself x) := by
  intro X showsTaste canJudgeModel canJudgeForOneself h j x a
  exact ⟨h x a,j x (h x a)⟩

/-- AA V 231–232. If showing taste requires the ability to judge the model and successful
copying shows skill, a successful copy made without that ability shows skill but fails to show
taste. -/
theorem skillInImitation :
    ∀ (showsTaste canJudgeModel successfulCopy skill : Prop), (showsTaste → canJudgeModel) →
      (successfulCopy → skill) → successfulCopy → (¬canJudgeModel) → skill ∧ ¬showsTaste := by
  intro showsTaste canJudgeModel successfulCopy skill h j c n
  exact ⟨j c,fun a => n (h a)⟩

/- §17 第 56–58 页。机械比较只取一个维度。交叉相乘定义精确均数，
   避免用自然数除法取整。两个不同高度相对中点等距。两端出现次数
   都为正时，两种算法相合恰好要求次数相同。没有给想象力规定算法。 -/
def MechanicalMean (lo hi m n target : Nat) :=
  m * lo + n * hi = (m+n) * target

theorem midpointCriterion (lo m n : Nat) {d : Nat} (pos : 0 < d) :
    MechanicalMean lo (lo+d+d) m n (lo+d) ↔ m = n := by
  unfold MechanicalMean
  have distribute : (m+n)*(lo+d) = m*(lo+d) + n*(lo+d) := by
    rw [Nat.mul_comm (m+n),Nat.mul_add (lo+d) m n,
        Nat.mul_comm (lo+d) m,Nat.mul_comm (lo+d) n]
  rw [Nat.mul_add n (lo+d) d, distribute, Nat.mul_add m lo d,
    Nat.add_comm (n*(lo+d)) (n*d), ← Nat.add_assoc]
  constructor
  · intro eq
    have less : ∀ {a b : Nat}, a < b →
        m*lo + a*d + n*(lo+d) < m*lo + b*d + n*(lo+d) :=
      fun h => Nat.add_lt_add_right
        (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h pos) _) _
    rcases Nat.lt_trichotomy m n with lt | same | gt
    · exact False.elim (Nat.lt_irrefl _ (eq ▸ less lt))
    · exact same
    · exact False.elim (Nat.lt_irrefl _ (eq ▸ less gt))
  · intro eq
    rw [eq]

/-- AA V 233–234. If multiplying either of two natural numbers by a thousand gives the sum of
these thousand measurements, the numbers coincide. -/
theorem thousandMeasurements :
    ∀ (s m n : Nat), s = 1000 * m → s = 1000 * n → m = n := by
  intro s m n h j
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 1000) (h.symm.trans j)

/-- AA V 234–236. If the human ideal requires positive universal satisfaction and such
satisfaction requires the expression of morality, an instance of the ideal meets both
requirements. -/
theorem moralExpression :
    ∀ (X : Type) (humanIdeal expressionOfMorality positiveUniversalLiking : X → Prop), (∀ (x : X),
      (positiveUniversalLiking x) → (expressionOfMorality x)) → (∀ (x : X), (humanIdeal x) →
      (positiveUniversalLiking x)) → ∀ (x : X), (humanIdeal x) → (expressionOfMorality x) ∧
      (positiveUniversalLiking x) := by
  intro X humanIdeal expressionOfMorality positiveUniversalLiking h j x a
  exact ⟨h x (j x a),j x a⟩

/-- AA V 236. Given Kant’s appraisal of the tulip and his two qualifications, purposiveness is
perceived without reference to an end. -/
theorem tulipInBloom :
    ∀ (tulipJudgedBeautiful purposivenessPerceived relatedToEnd : Prop), (tulipJudgedBeautiful →
      purposivenessPerceived) → (tulipJudgedBeautiful → ¬relatedToEnd) → tulipJudgedBeautiful →
      purposivenessPerceived ∧ ¬relatedToEnd := by
  intro tulipJudgedBeautiful purposivenessPerceived relatedToEnd h j a
  exact ⟨h a,j a⟩

end PhilosophyLean.KantCritiques.KU.Finality

namespace PhilosophyLean.KantCritiques.KU.Proportion

variable {A X C S : Type}

/-- AA V 236–238. If the necessity claimed in taste calls for everyone’s assent and treats the
judgment as an example of a general rule one cannot specify, it has both features. -/
theorem exemplaryNecessity :
    ∀ (X : Type) (tasteNecessity requiresAssent exemplarOfRuleOneCannotSpecify : X → Prop), (∀ (x : X),
      (tasteNecessity x) → (requiresAssent x)) → (∀ (x : X), (tasteNecessity x) →
      (exemplarOfRuleOneCannotSpecify x)) → ∀ (x : X), (tasteNecessity x) → (requiresAssent x) ∧
      (exemplarOfRuleOneCannotSpecify x) := by
  intro X tasteNecessity requiresAssent exemplarOfRuleOneCannotSpecify h j x a
  exact ⟨h x a,j x a⟩

/- §20 第 63–64 页。三分法由重建者写成条件。它排除了没有原则
   与确定的客观原则，单靠这一步还不能证明感受的普遍有效性。 -/
theorem conditionalClaim {objective none subjective unconditional necessity : Prop}
    (alternatives : objective ∨ none ∨ subjective)
    (determinate : objective → unconditional) (sensory : none → ¬ necessity)
    (qualified : ¬ unconditional) (demand : necessity) :
    subjective ∧ ¬ objective ∧ ¬ none := by
  have noObj : ¬ objective := fun h => qualified (determinate h)
  have noBare : ¬ none := fun h => sensory h demand
  exact ⟨(alternatives.resolve_left noObj).resolve_left noBare,noObj,noBare⟩

/- §21 第 64–65 页。固定一个表象。fit 表示能由它得到认识的活动比例，
   rank 只是为相互振奋提供比较次序的模型工具。最有利的比例既要
   可行，又要对每个可行比例都不逊色。选择最优者另作前提。 -/
def Best (fit : S → Prop) (rank : S → Nat) (p : S) :=
  fit p ∧ ∀ q, fit q → rank q ≤ rank p

/-- AA V 238–239. If communicable cognition requires communicable attunement and this entails
communicability of the feeling, both follow from communicability of cognition. -/
theorem communicationOfCognition :
    ∀ (cognitionCommunicable attunementCommunicable feelingCommunicable : Prop),
      (cognitionCommunicable → attunementCommunicable) → (attunementCommunicable →
      feelingCommunicable) → cognitionCommunicable → attunementCommunicable ∧ feelingCommunicable := by
  intro cognitionCommunicable attunementCommunicable feelingCommunicable h j a
  exact ⟨h a,j (h a)⟩

/-- AA V 238–239. Given an object setting imagination to work on synthesis and imagination in
turn activating understanding for unity, both operations take place. -/
theorem relationForCognition :
    ∀ (objectGiven imaginationComposes understandingUnifies : Prop), (objectGiven →
      imaginationComposes) → (imaginationComposes → understandingUnifies) → objectGiven →
      imaginationComposes ∧ understandingUnifies := by
  intro objectGiven imaginationComposes understandingUnifies h j a
  exact ⟨h a,j (h a)⟩

/- 同一比较次序足以传递最优资格，不要求数值相同。把可行性、顺序、
   最优资格与感觉分别写出，便可检验由认识条件到感觉的各步。 -/
theorem transport {fit other : S → Prop} {rank score : S → Nat} {p : S}
    (domain : ∀ q, fit q ↔ other q)
    (order : ∀ q r, fit q → fit r → rank q ≤ rank r → score q ≤ score r)
    (optimal : Best fit rank p) : Best other score p := by
  refine ⟨(domain p).mp optimal.1,?_⟩
  intro q h
  have qFit := (domain q).mpr h
  exact order q p qFit optimal.1 (optimal.2 q qFit)

/- 两个最优点并列。若并列者都给出同样的感受，就不必假设最优点
   唯一。反之若任意选取最优点都不改变感受，则任意并列者也须相合。 -/
theorem feelingCriterion (fit : S → Prop) (rank : S → Nat) (felt : S → Prop) :
    (∀ p q, Best fit rank p → Best fit rank q → (felt p ↔ felt q)) ↔
    ∀ p q, Best fit rank p → fit q → rank p = rank q → (felt p ↔ felt q) := by
  constructor
  · intro h p q top available eq
    apply h p q top
    exact ⟨available, fun r hr => Nat.le_trans (top.2 r hr) (Nat.le_of_eq eq)⟩
  · intro h p q hp hq
    exact h p q hp hq.1 (Nat.le_antisymm (hq.2 p hp.1) (hp.2 q hq.1))

theorem sharedFeeling {fit : A → S → Prop} {rank : A → S → Nat}
    {chosen : A → S} {felt : S → Prop}
    (domain : ∀ a b p, fit a p ↔ fit b p)
    (order : ∀ a b p q, fit a p → fit a q → rank a p ≤ rank a q → rank b p ≤ rank b q)
    (optimal : ∀ a, Best (fit a) (rank a) (chosen a))
    (equalFeeling : ∀ a p q, Best (fit a) (rank a) p → fit a q →
      rank a p = rank a q → (felt p ↔ felt q)) :
    ∀ a b, felt (chosen a) ↔ felt (chosen b) := by
  intro a b
  exact (feelingCriterion (fit a) (rank a) felt).mpr (equalFeeling a) _ _
    (optimal a) (transport (domain b a) (order b a) (optimal b))

/-- AA V 238–239. If communicability of cognition requires communicable feeling and this
presupposes common sense, rejecting that presupposition precludes communicability of cognition
on this account. -/
theorem conditionForKnowledge :
    ∀ (communicableCognition communicableFeeling presupposesCommonSense : Prop),
      (communicableCognition → communicableFeeling) → (communicableFeeling →
      presupposesCommonSense) → ¬presupposesCommonSense → ¬communicableCognition := by
  intro communicableCognition communicableFeeling presupposesCommonSense h j n a
  exact n (j (h a))

/-- AA V 239–240. If assuming the norm and subsuming correctly warrant demanding assent and
the demand expresses an ought, both the warrant and the ought follow when these conditions
hold. -/
theorem idealNorm :
    ∀ (assumesNorm correctSubsumption mayDemandAssent agreementOughtToFollow : Prop), (assumesNorm
      → correctSubsumption → mayDemandAssent) → (mayDemandAssent → agreementOughtToFollow) →
      assumesNorm → correctSubsumption → mayDemandAssent ∧ agreementOughtToFollow := by
  intro assumesNorm correctSubsumption mayDemandAssent agreementOughtToFollow h j a b
  exact ⟨h a b,j (h a b)⟩

/-- AA V 239–240. If on a regulative reading common sense is to be cultivated for higher ends,
that reading entails both cultivation and its stated purpose. -/
theorem regulativeReading :
    ∀ (regulativePrinciple toBeCultivated forHigherEnds : Prop), (regulativePrinciple →
      toBeCultivated) → (regulativePrinciple → forHigherEnds) → regulativePrinciple →
      toBeCultivated ∧ forHigherEnds := by
  intro regulativePrinciple toBeCultivated forHigherEnds h j a
  exact ⟨h a,j a⟩

end PhilosophyLean.KantCritiques.KU.Proportion

namespace PhilosophyLean.KantCritiques.KU.FreeLawfulness

/-- AA V 240–242. Given a freely designed form in accord with understanding’s lawfulness and
no determining rule, the form exhibits lawfulness without a determinate rule. -/
theorem freelyDesignedForm :
    ∀ (freelyDesigned lawfulInGeneral determinateRule : Prop), (freelyDesigned → lawfulInGeneral)
      → freelyDesigned → (¬determinateRule) → lawfulInGeneral ∧ ¬determinateRule := by
  intro freelyDesigned lawfulInGeneral determinateRule h a n
  exact ⟨h a,n⟩

/-- AA V 243. Given initial charm and a satisfied need for order, the prediction that
satisfaction ends the attraction yields initial charm without lasting entertainment. -/
theorem pepperRows :
    ∀ (satisfiedNeedForOrder keepsEntertaining initialCharm : Prop), (satisfiedNeedForOrder →
      ¬keepsEntertaining) → satisfiedNeedForOrder → initialCharm → initialCharm ∧
      ¬keepsEntertaining := by
  intro satisfiedNeedForOrder keepsEntertaining initialCharm h a c
  exact ⟨c,h a⟩

/-- AA V 243. If an exact imitation sounds like the bird and seems tasteless, both features
are present in the imitation Kant describes. -/
theorem imitatedSong :
    ∀ (exactImitation seemsTasteless soundsLikeBird : Prop), (exactImitation → seemsTasteless) →
      (exactImitation → soundsLikeBird) → exactImitation → soundsLikeBird ∧ seemsTasteless := by
  intro exactImitation seemsTasteless soundsLikeBird h j a
  exact ⟨j a,h a⟩

end PhilosophyLean.KantCritiques.KU.FreeLawfulness

namespace PhilosophyLean.KantCritiques.KrV.Principles1781
open APath1781

/-- AA III 130, IV 95. Kant includes a canon for reason in the analytic part of general logic.
This criterion tracks the form of the inference only. -/
theorem formOfInference :
    ∀ (J F : Type) (form : J → F) (canon : F → Prop) (licensed : J → Prop), (∀ (j : J), (licensed
      j) ↔ (canon ((form j)))) → (∀ (a b : J), (form a) = (form b) → ((licensed a) ↔ (licensed
      b))) := by
  intro J F form canon licensed rule a b same
  rw [rule a,rule b,same]

/- A132–134。导师可以交付另一条规则，应用它仍须作判断。
   一条有限的训练说明链，终点为当事人能自行辨别的个案；
   每一次以规则作说明又有一项新的待辨任务。并不要求任务两两不同。
   这只排除没有任何基础辨认的有限传授，不排除训练会改进辨认。 -/
inductive Instruction {Case : Type} (discerns : Case → Prop)
    (needs : Case → Case → Prop) : Case → Prop where
  | direct (x) : discerns x → Instruction discerns needs x
  | teach (x y) : needs x y → Instruction discerns needs y → Instruction discerns needs x

theorem ruleRegress {Case : Type} {discerns : Case → Prop}
    {needs : Case → Case → Prop} {x : Case}
    (completed : Instruction discerns needs x) :
    ∃ y, discerns y := by
  induction completed with
  | direct x h => exact ⟨x,h⟩
  | teach _ _ _ _ ih => exact ih

/-- AA IV 96–97. Extending the chain by another instruction leaves the need for an act of
judgment in place. The lemma concerns this mode of instruction. -/
theorem furtherInstruction :
    ∀ (Case : Type) (discerns : Case → Prop) (needs : Case → Case → Prop), (∀ (y : Case),
      ¬discerns y) → (∀ (x : Case), ¬Instruction discerns needs x) := by
  intro Case discerns needs absent x h
  obtain ⟨y,hy⟩ := ruleRegress h
  exact absent y hy

/-- AA IV 97. Kant describes a possible error. The proof takes an instance of that possibility
as a hypothesis and draws a consequence within that situation. -/
theorem faultInApplication :
    ∀ (A : Type) (canTeach appliesCorrectly : A → Prop) (a : A), (canTeach a) → ¬appliesCorrectly
      a → ¬(∀ (x : A), (canTeach x) → (appliesCorrectly x)) := by
  intro A canTeach appliesCorrectly a teach err h
  exact err (h a teach)

/-- AA IV 98. The second implication specifies what is being taken as a complete set of
conditions. The result concerns whether an object could be given under them. -/
theorem sufficientMarks :
    ∀ (X : Type) (marked meetsConditions admissible : X → Prop), (∀ (x : X), (marked x) →
      (meetsConditions x)) → (∀ (x : X), (meetsConditions x) → (admissible x)) → (∀ (x : X),
      (marked x) → (admissible x)) := by
  intro X marked meetsConditions admissible identify allow x h
  exact allow x (identify x h)

/- AA IV 99。盘与圆的例子取圆形为共同规定。 -/
def Shares {M : Type} (p q : M → Prop) := ∃ m, p m ∧ q m

/-- AA IV 99. The relations distinguish what is thought in the first concept from what can be
intuited in the second. -/
theorem roundnessOfPlate :
    ∀ (M : Type) (thoughtOfPlate intuitedInCircle : M → Prop) (roundness : M), (thoughtOfPlate
      roundness) → (intuitedInCircle roundness) → (Shares thoughtOfPlate intuitedInCircle) := by
  intro M thoughtOfPlate intuitedInCircle roundness thought seen
  exact ⟨roundness,thought,seen⟩

/- AA IV 99–100。同一项时间规定以各自的根据与范畴和现象相合。 -/
def Mediated {M X : Type} (expresses : Category → M → Prop)
    (exhibited : M → X → Prop) (c : Category) (x : X) :=
  ∃ m, expresses c m ∧ exhibited m x

/-- AA IV 99–100. The first ground relates this determination to the category. The second
invokes the presence of time in the empirical representation of the manifold. -/
theorem timeDetermination :
    ∀ (M X : Type) (expresses : Category → M → Prop) (exhibited : M → X → Prop) (c : Category) (m
      : M) (x : X) (universal ruled inTime : Prop), (universal → ruled → (expresses c m)) →
      (inTime → (exhibited m x)) → universal → ruled → inTime → (Mediated expresses exhibited c x) := by
  intro M X expresses exhibited c m x universal ruled inTime first second u r t
  exact ⟨m,first u r,second t⟩

/- A138–140，回读 A30–35 及 A48–49。时序律可传到内外一切所给表象，
   空间律须另取外在条件。两者的传递都不来自几何证明本身。 -/
theorem temporalReach {R : Type} (s : Sensibility R) :
    Transfers s.temporal s.given ∧
    Transfers s.spatial (fun x => s.given x ∧ s.outer x) :=
  ⟨(transferCriterion _ _).mpr (fun _ h => (forms s h).1),
   (transferCriterion _ _).mpr (fun _ h => (forms s h.1).2 h.2)⟩

open Sensibility in

/-- AA IV 99. The proof extracts the temporal component of the earlier result on the forms of
sensibility. This supplies a premise of the account of mediation. -/
theorem empiricalTime :
    ∀ (R : Type) (s : (Sensibility R)) (x : R), (given s x) → (temporal s x) := by
  intro R s x h
  exact (forms s h).1

/- A140–141，接 A78 的十进计数。点列记录一次画出的图。
   对任意 n，同一方法逐次生成 n 点，十进记数所得与长度相符。
   任何一张固定的点列都有方法能生成而它不能呈现的数。 -/
def dots (n : Nat) := List.replicate n ()

theorem imageAndMethod (image : List Unit) :
    (∀ n, (dots n).length = amount (countFrom (0,0) n)) ∧
    ∃ n, (dots n).length ≠ image.length := by
  constructor
  · intro n
    have h := (groupingPreserves (0,0) (by decide) n).1
    exact (List.length_replicate _ _).trans ((Nat.zero_add n).symm.trans h.symm)
  · exact ⟨image.length + 1,fun e =>
      Nat.succ_ne_self _ ((List.length_replicate _ _).symm.trans e)⟩

/- 一张具体三角形图，在是否直角这一面至多给一个答案。
   若同类内有两个实例在此有别，则无论选哪张图，都不能凭该图
   在这一方面的规定限定全类。犬例也只取此点。 -/
theorem exemplarLimit {X : Type} (kind facet : X → Prop)
    (vary : ∃ a b, kind a ∧ kind b ∧ facet a ∧ ¬ facet b) :
    ¬ ∃ image, kind image ∧ ∀ x, kind x → (facet x ↔ facet image) := by
  obtain ⟨a,b,ka,kb,yes,no⟩ := vary
  intro ⟨_,_,fixed⟩
  exact no ((fixed b kb).mpr ((fixed a ka).mp yes))

/-- AA IV 102. This arithmetic lemma models the successive addition of homogeneous units. The
production of time in apprehension lies outside this calculation. -/
theorem successiveUnits :
    ∀ (n i : Nat), i ≤ n → (countFrom ((countFrom ((0 , 0)) i)) (n - i)) = (countFrom ((0 , 0)) n) := by
  intro n i h
  rw [groupingIndependent,Nat.add_sub_of_le h]

/- A142–143。量的图式就同质单位的逐次合成说。把数量与每个
   单位所取长度拆开，不把数本身等同所测的一段。 -/
theorem equalParts (unitSize n : Nat) :
    SumOfParts (fun _ => unitSize) n = n * unitSize := by
  induction n with
  | zero => exact (Nat.zero_mul _).symm
  | succ n h => exact (congrArg (· + unitSize) h).trans (Nat.succ_mul _ _).symm

/- A143、A166–175。把时间区段固定，改变充实度。正度与零之间仍有中间度
   是条件。它允许产生任意长的下降序列，尚未蕴涵等速、完备或实取零。 -/
inductive Descent {D : Type} (below : D → D → Prop) (z : D) : D → Nat → Prop where
  | start (d) : below z d → Descent below z d 0
  | more (d e n) : below e d → Descent below z e n → Descent below z d (n+1)

theorem degreeSteps {D : Type} {below : D → D → Prop} {zero : D}
    (lessen : ∀ d, below zero d → ∃ c, below zero c ∧ below c d)
    (n : Nat) : ∀ d, below zero d → Descent below zero d n := by
  induction n with
  | zero => exact fun d h => .start d h
  | succ n ih =>
    intro d hd
    obtain ⟨e,pos,lt⟩ := lessen d hd
    exact .more d e n lt (ih e pos)


/-- AA IV 102–103. The rule is a hypothesis. The order relation records succession, with no
fixed interval assumed. -/
theorem regularSuccession :
    ∀ (T : Type) (later : T → T → Prop) (cause effect : T → Prop), (∀ (t : T), (cause t) → (∃ (u :
      T), (later t u) ∧ (effect u))) → (∀ (t : T), ¬(∃ (u : T), (later t u) ∧ (effect u)) → ¬cause
      t) := by
  intro T later cause effect rule t absent h
  exact absent (rule t h)

/-- AA IV 103. The rule and its instantiation are premises. This isolates coexistence in the
schema of community without inferring reciprocal causation from simultaneity. -/
theorem communityAtATime :
    ∀ (T : Type) (left right related : T → Prop), (∀ (t : T), (related t) → (left t) ∧ (right t))
      → (∃ (t : T), (related t)) → (∃ (t : T), (left t) ∧ (right t)) := by
  intro T left right related rule instanceAt
  obtain ⟨t,h⟩ := instanceAt
  exact ⟨t,rule t h⟩

/- A144–145。模态的时间规定。只在实存已经依时间给出的情形下，
   从一切时到这给定时再到某时。相容性并不要求任何时点已经实存。
   “一切时”也不是对一切可能经验情形的量化。 -/
theorem modalTimes {T : Type} {compatible existsAt : T → Prop}
    (t : T) (licensed : ∀ s, existsAt s → compatible s) :
    ((∀ s, existsAt s) → existsAt t) ∧
    (existsAt t → ∃ s, compatible s) :=
  ⟨fun all => all t,fun now => ⟨t,licensed t now⟩⟩

/-- AA IV 103. Kant illustrates compatibility with temporal conditions by succession of
opposites. The conclusion leaves the direction of succession open. -/
theorem opposedDeterminations :
    ∀ (T : Type) (p opposite : T → Prop), (∀ (t : T), (p t) → ¬opposite t) → (∀ (a b : T), (p a) →
      (opposite b) → a ≠ b) := by
  intro T p opposite excludes a b ha hb eq
  subst b
  exact excludes a ha hb

/- AA IV 103。范畴所对应的四组时间规定。 -/
inductive TemporalAspect where
  | series | content | order | scope

def aspect : Category → TemporalAspect
  | .unity | .plurality | .totality => .series
  | .reality | .negation | .limitation => .content
  | .substance | .causality | .community => .order
  | .possibility | .existence | .necessity => .scope


open Category TemporalAspect in

/-- AA IV 103. The table records Kant's ordering. Evaluation checks the entries against their
definitions. -/
theorem seriesAndContent :
    (aspect unity) = series ∧ (aspect plurality) = series ∧ (aspect totality) = series ∧ (aspect
      reality) = content ∧ (aspect negation) = content ∧ (aspect limitation) = content := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

open Category TemporalAspect in

/-- AA IV 103. The two groups cover the relation of perceptions in time and the determination
of an object with respect to time. -/
theorem orderAndScope :
    (aspect substance) = order ∧ (aspect causality) = order ∧ (aspect community) = order ∧ (aspect
      possibility) = scope ∧ (aspect existence) = scope ∧ (aspect necessity) = scope := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/- A145–147。先天时间规定的有效性和排他性有别。若任何合格的
   经验途径都须有一个中介，且中介的两面相合足以赋予应用权利，
   则能推出使用权利。对指定范畴排除其他途径仍是独立前提。 -/
theorem useThroughSchema {X M R : Type} {experience : X → Prop}
    {available : X → R → Prop} {expresses : Category → M → Prop}
    {exhibited : M → R → Prop} {valid : Category → X → Prop} (c : Category)
    (can : ∀ x, experience x → ∃ r, available x r)
    (needs : Indispensable experience available (Mediated expresses exhibited c))
    (sufficient : ∀ x r m, available x r → expresses c m → exhibited m r → valid c x) :
    ∀ x, experience x → valid c x := by
  intro x e
  obtain ⟨r,a⟩ := can x e
  obtain ⟨m,l,h⟩ := needs x e r a
  exact sufficient x r m a l h

/-- AA IV 104. The predicate for substance records only the logical characterization after
abstraction from permanence. The test supplies no sensible determination of the object. -/
theorem logicalSubject :
    ∀ (X : Type) (substance subject predicateOfAnother : X → Prop), (∀ (x : X), (substance x) →
      (subject x) ∧ ¬predicateOfAnother x) → (∀ (x : X), (predicateOfAnother x) → ¬substance x) := by
  intro X substance subject predicateOfAnother residual x pred h
  exact (residual x h).2 pred

/-- AA IV 105–106. Kant describes the possibility of a proof from subjective sources even
where a further objective proof is unavailable. Here the relation to a source and what can be
established from it are premises of the reconstruction. -/
theorem groundsForCognition :
    ∀ (X S : Type) (cognizable : X → Prop) (source : X → S → Prop) (required : S → Prop)
      (principle : X → Prop), (∀ (x : X), (cognizable x) → (∃ (s : S), (source x s) ∧ (required
      s))) → (∀ (x : X) (s : S), (source x s) → (required s) → (principle x)) → (∀ (x : X),
      (cognizable x) → (principle x)) := by
  intro X S cognizable source required principle hasSource sufficient x hx
  obtain ⟨s,r,h⟩ := hasSource x hx
  exact sufficient x s r h

/- AA IV 106–108。符合主词概念的描述须满足各项肯定标志和否定标志。 -/
def Accord {M : Type} (yes no d : M → Prop) :=
  Fits yes d ∧ ∀ m, no m → ¬ d m

theorem bothAnalyticUses {M : Type} {yes no d : M → Prop}
    (fits : Accord yes no d) :
    (∀ m, yes m → ¬ no m) ∧
    (∀ m, yes m → d m) ∧ (∀ m, no m → ¬ d m) :=
  ⟨fun m p q => fits.2 m q (fits.1 m p),fits⟩

/-- AA IV 106–108. For this test a description may assign marks freely except for the
requirements of the concept. The converse directions use this feature of the model. They do
not supply an object for a synthetic judgment. -/
theorem excludedByTheConcept :
    ∀ (M : Type) (yes no : M → Prop) (m : M), (∀ (a : M), (yes a) → ¬no a) → ((yes m) ↔ ¬(∃ (d : M
      → Prop), (Accord yes no d) ∧ ¬d m)) ∧ ((no m) ↔ ¬(∃ (d : M → Prop), (Accord yes no d) ∧ (d
      m))) := by
  intro M yes no m consistent
  constructor
  · constructor
    · rintro y ⟨d,ok,absent⟩
      exact absent (ok.1 m y)
    · intro h
      apply Classical.byContradiction
      intro absent
      exact h ⟨yes,⟨fun _ p => p,fun x n p => consistent x p n⟩,absent⟩
  · constructor
    · rintro n ⟨d,ok,present⟩
      exact ok.2 m n present
    · intro h
      apply Classical.byContradiction
      intro absent
      exact h ⟨fun x => ¬no x,⟨consistent,fun _ n nn => nn n⟩,absent⟩

/-- AA IV 107–108. The time parameter fixes the interpretation of the predicate. In the second
clause the negative mark belongs to the subject concept, so the contradiction is internal to
each proposed instance. The law of contradiction itself needs no temporal qualification. -/
theorem predicateAndTime :
    ∀ (X T : Type) (man : X → Prop) (learned : X → T → Prop), (∀ (x : X) (s t : T), (man x) →
      ¬learned x s → (learned x t) → s ≠ t) ∧ (∀ (t : T), ¬(∃ (x : X), ((man x) ∧ ¬learned x t) ∧
      (learned x t))) := by
  intro X T man learned
  constructor
  · intro x s t _ n y e
    exact n (e.symm ▸ y)
  · rintro t ⟨x,⟨_,n⟩,y⟩
    exact n y

/- AA IV 108–111。用可能经验中可呈现的对象限定判断的范围。 -/
def Presented {E X : Type} (possible : E → Prop) (shows : E → X → Prop) (x : X) :=
  ∃ e, possible e ∧ shows e x

theorem experienceToObject {E X : Type} (possible : E → Prop)
    (shows : E → X → Prop) (condition : X → Prop) :
    (∀ e, possible e → ∀ x, shows e x → condition x) ↔
    (∀ x, Presented possible shows x → condition x) :=
  ⟨fun h x ⟨e,p,s⟩ => h e p x s,fun h e p x s => h x ⟨e,p,s⟩⟩

/-- AA IV 108–111. The three conditions on experience are premises. The same experience both
presents the object and meets these conditions, giving the sense in which they restrict its
presentation. -/
theorem synthesisOfAnObject :
    ∀ (E X : Type) (possible temporal synthesis unity : E → Prop) (shows : E → X → Prop), (∀ (e :
      E), (possible e) → (temporal e)) → (∀ (e : E), (possible e) → (synthesis e)) → (∀ (e : E),
      (possible e) → (unity e)) → (∀ (x : X), (Presented possible shows x) → (∃ (e : E), (possible
      e) ∧ (shows e x) ∧ (temporal e) ∧ (synthesis e) ∧ (unity e))) := by
  intro E X possible temporal synthesis unity shows time combine apperceive x presented
  obtain ⟨e,h,y⟩ := presented
  exact ⟨e,h,y,time e h,combine e h,apperceive e h⟩

/- AA IV 108–111。将感性给予的时间和空间条件用于可能经验的对象。 -/
theorem framedObjects {E X : Type} (s : Sensibility X) (possible : E → Prop)
    (shows : E → X → Prop) (given : ∀ e, possible e → ∀ x, shows e x → s.given x) :
    ∀ x, Presented possible shows x → Framed s x :=
  (experienceToObject possible shows _).mp (fun e pe _ h => forms s (given e pe _ h))

/-- AA IV 111–113. Kant locates the condition in the empirical thinking of an experience. The
proof applies the conditional rule to cases within that range. Necessity is represented by
universal quantification over the specified cases. -/
theorem conditionsOfApplication :
    ∀ (E : Type) (empiricalThought given law : E → Prop), (Necessary (fun (e : E) =>
      (empiricalThought e) → (law e))) → (∀ (e : E), (given e) → (empiricalThought e)) → (∀ (e :
      E), (given e) → (law e)) := by
  intro E empiricalThought given law applies relevant e h
  exact applies e (relevant e h)

/- AA IV 113–114。在自然数的有限累加式中，末次所添的量为正已足以使原有总量增加。 -/
theorem positiveExtension (parts : Nat → Nat) (a n : Nat)
    (positive : 0 < parts (a+n)) :
    SumOfParts parts a < SumOfParts parts (a+(n+1)) := by
  change SumOfParts parts a < SumOfParts parts (a+n) + parts (a+n)
  have e := extensive parts a n
  have h : SumOfParts parts a ≤ SumOfParts parts (a+n) := by
    rw [e]
    exact Nat.le_add_right _ _
  exact Nat.lt_of_le_of_lt h (Nat.lt_add_of_pos_right positive)

/-- AA IV 113–114, III 148–149. The proof reconstructs the total at each stage from the
contributions of the parts already added. This is a finite account of successive synthesis.
Kant’s claim that representing the parts enables representation of the whole supplies the
interpretation. -/
theorem successiveParts :
    ∀ (p q : Nat → Nat) (n : Nat), (∀ (i : Nat), i < n → (p i) = (q i)) → (∀ (k : Nat), k ≤ n →
      (SumOfParts p k) = (SumOfParts q k)) := by
  intro p q n agree k bound
  induction k with
  | zero => rfl
  | succ j ih =>
    have lt : j < n := bound
    rw [SumOfParts,SumOfParts,ih (Nat.le_of_lt lt),agree j lt]

/- A163–165。把“在表达式中已写出”用两个加数模拟，
   把“按规程做出”用逐一加入五次模拟。二者的差异不裁定
   分析性是否应按前一种语法判定。 -/
theorem numberFormula :
    (12 : Nat) ≠ 7 ∧ (12 : Nat) ≠ 5 ∧
    countFrom (0,7) 5 = (1,2) ∧ amount (countFrom (0,7) 5) = 12 ∧
    (∀ a b c d : Nat, a = b → c = d → a + c = b + d ∧ a - c = b - d) := by
  refine ⟨by decide,by decide,rfl,rfl,?_⟩
  intro a b c d x y
  rw [x,y]
  exact ⟨rfl,rfl⟩

/- A165–166。若每一外部经验的构造都受同一空间规则限制，则该规则
   排除经验中违反公理的反例。A47 的关联条件即为一例。 -/
theorem sameConstruction {X : Type} (actual pure law : X → Prop)
    (depends : ∀ x, actual x → pure x) (geometry : ∀ x, pure x → law x) :
    ¬ ∃ x, actual x ∧ ¬ law x := by
  intro ⟨x,a,n⟩
  exact n ((transferCriterion pure actual).mpr depends law geometry x a)


/-- AA IV 115–117, III 151–154. Kant says that no degree of redness is the smallest. Finite
repetitions of the decrease test the content of this claim. The function used in the formula
is constrained only through the prescribed stage. -/
theorem successiveDiminution :
    ∀ (D : Type) (below : D → D → Prop) (zero : D), (∀ (d : D), (below zero d) → (∃ (c : D),
      (below zero c) ∧ (below c d))) → (∀ (d : D), (below zero d) → (∀ (n : Nat), ∃ (f : Nat → D),
      (f 0) = d ∧ (∀ (i : Nat), i ≤ n → (below zero ((f i)))) ∧ (∀ (i : Nat), i < n → (below ((f
      (i + 1))) ((f i)))))) := by
  intro D below zero less d pos n
  induction n generalizing d with
  | zero =>
    exact ⟨fun _ => d,rfl,fun _ _ => pos,fun i h => False.elim (Nat.not_lt_zero i h)⟩
  | succ n ih =>
    obtain ⟨e,ep,ed⟩ := less d pos
    obtain ⟨f,f0,good,desc⟩ := ih e ep
    refine ⟨fun i => Nat.casesOn i d f,rfl,?_,?_⟩
    · intro i h
      cases i with
      | zero => exact pos
      | succ j => exact good j (Nat.le_of_succ_le_succ h)
    · intro i h
      cases i with
      | zero => exact (show below (f 0) d from f0.symm ▸ ed)
      | succ j => exact desc j (Nat.lt_of_succ_lt_succ h)

/- A169–171。把连续量的“可再分”限于任意一段仍可再分，
   不以点作其成分。对照十三枚钱：计数保留不可再分的一枚；
   以银料计，若每一份均能再分，无法指定最后一份。 -/
theorem coinsAndContent {D : Type} (piece : D → Prop) (smaller : D → D → Prop)
    (divide : ∀ x, piece x → ∃ y, piece y ∧ smaller y x) :
    (∃ n : Nat, 0 < n ∧ n ≤ 13 ∧ ∀ m, 0 < m → m ≤ 13 → n ≤ m) ∧
    ¬ (∃ x, piece x ∧ ∀ y, piece y → ¬ smaller y x) := by
  refine ⟨⟨1,by decide,by decide,fun _ p _ => p⟩,?_⟩
  intro ⟨x,h,last⟩
  obtain ⟨y,p,l⟩ := divide x h
  exact last y p l

/-- AA IV 118, 139–140. Kant returns to change in the Second Analogy. We take passage through
the intermediate degrees as a premise and apply it first to b, then to a on the shortened
interval. No particular physical cause is specified. -/
theorem intermediateDegrees :
    ∀ (T D : Type) (earlier : T → T → Prop) (below : D → D → Prop) (degree : T → D), (∀ (u v : T)
      (d : D), (earlier u v) → (below ((degree u)) d) → (below d ((degree v))) → (∃ (t : T),
      (earlier u t) ∧ (earlier t v) ∧ (degree t) = d)) → (∀ (u v : T) (a b : D), (earlier u v) →
      (below ((degree u)) a) → (below a b) → (below b ((degree v))) → (below ((degree u)) b) → (∃
      (s t : T), (earlier u s) ∧ (earlier s t) ∧ (earlier t v) ∧ (degree s) = a ∧ (degree t) = b)) := by
  intro T D earlier below degree through u v a b uv ua ab bv ub
  obtain ⟨t,ut,tv,h⟩ := through u v b uv ub bv
  obtain ⟨s,us,st,k⟩ := through u t a ut ua (h.symm ▸ ab)
  exact ⟨s,t,us,st,tv,k,h⟩

/- A172–174。比给定感受限度更弱的实在与空无具有相同记录。
   只用这一记录，无论将它怎样后处理都不可能严格判空。更换感官
   或另有理论输入时，须重查记录相同性，故未证一切可能的间接推理。 -/
theorem threshold {D E : Type} {zero limit : D} (weaker : D → D → Prop)
    (asym : ∀ a b, weaker a b → ¬ weaker b a)
    (lessen : ∀ d, weaker zero d → ∃ c, weaker zero c ∧ weaker c d)
    (positive : weaker zero limit) (record : D → E)
    (silent : ∀ d, weaker d limit → record d = record zero) :
    ∀ {F : Type} (process : E → F), ¬ FormCriterion (fun d => process (record d))
      (fun d => d = zero) := by
  obtain ⟨d,p,h⟩ := lessen _ positive
  have openQ : ¬ OnEvidence record (fun x => x = zero) := by
    intro fixed
    have eq := fixed zero d (silent d h).symm rfl
    exact asym _ _ p (eq ▸ p)
  exact fun _ process test => clarificationLimit openQ process ((formCriterionIff _ _).mp test)


/-- AA IV 119–120. The region is fixed throughout. Selecting a lower degree at each point uses
classical choice. Kant offers the possibility of varying intensity at equal extension without
claiming an empirical explanation of specific gravity. -/
theorem degreesOfFilling :
    ∀ (X D : Type) (zero : D) (below : D → D → Prop) (degree : X → D), (∀ (x : X), (below zero
      ((degree x)))) → (∀ (d : D), (below zero d) → (∃ (c : D), (below zero c) ∧ (below c d))) →
      (∃ (other : X → D), ∀ (x : X), (below zero ((other x))) ∧ (below ((other x)) ((degree x)))) := by
  intro X D zero below degree full smaller
  exact ⟨fun x => Classical.choose (smaller _ (full x)),fun x => Classical.choose_spec (smaller _ (full x))⟩

/-- AA IV 120–121, III 158. What can be anticipated is the possession of some degree. The
particular quality is supplied in the application. The reconstruction follows the Academy
reading a posteriori for the giving of sensations. -/
theorem anticipationOfDegree :
    ∀ (S D : Type) (sensation : S → Prop) (hasDegree : S → D → Prop) (quality : S → Prop), (∀ (s :
      S), (sensation s) → (∃ (d : D), (hasDegree s d))) → (∀ (s : S), (sensation s) ∧ (quality s)
      → (∃ (d : D), (hasDegree s d))) := by
  intro S D sensation hasDegree quality general s h
  exact general s h.1

end PhilosophyLean.KantCritiques.KrV.Principles1781

namespace PhilosophyLean.KantCritiques.KpV.Dialectic

variable {A I X W : Type}

/- 1788 年初版第 186–187、192–193 页。条件的总体和不再受制约的
一个成员是两回事。遍历只取第一批判中任意有限步的回溯。先在显象
范围内证明追问可继续，再检查把无条件者也放进同一范围的后果。
这里不依靠第 186 页有异文的副词，条件来自第 187、192 页。 -/
def Unconditioned (back : X → X → Prop) (x : X) := ¬ ∃ y, back x y

theorem seriesOfAppearances (visible : X → Prop) (back : X → X → Prop)
    (start : X) (given : visible start)
    (sameRange : ∀ x y, visible x → back x y → visible y)
    (conditioned : ∀ x, visible x → ∃ y, back x y) :
    (∀ n, ∃ y, KrV.Steps back start n y ∧ visible y ∧ ¬ Unconditioned back y) ∧
    ¬ (∃ n y, KrV.Steps back start n y ∧ Unconditioned back y) := by
  constructor
  · intro n
    obtain ⟨x,h,v,e⟩ := KrV.division visible given sameRange conditioned n
    exact ⟨x,h,v,fun stop => stop e⟩
  · rintro ⟨n,y,path,last⟩
    apply last
    apply conditioned
    clear last
    induction path with
    | beginAt => exact given
    | more _ edge ih => exact sameRange _ _ ih edge

/-- AA V 107–108. The absence of the unconditioned from the series is an independent premise. -/
theorem theDemandForTheTotality :
    ∀ (conditionedGiven totalityDemanded unconditionedDemanded foundInSeries : Prop),
      (conditionedGiven → totalityDemanded) → (totalityDemanded → unconditionedDemanded) →
      conditionedGiven → (¬foundInSeries) → unconditionedDemanded ∧ ¬foundInSeries := by
  intro conditionedGiven totalityDemanded unconditionedDemanded foundInSeries demand whole given limit
  exact ⟨whole (demand given),limit⟩

/- 第 113–114、194、196–197 页。一个表象可以包含不只一项内容。
Carries 读作「其中有实际立法的根据」。OnlyMatter 是只凭表象中作为
质料的部分来找根据。此处有意不让“包含”传递“足以规定意志”。
第 197 页要求以道德律为首要条件，这比知晓法则字样更强。 -/
def Carries (c : Preface.Account A I X) (content : X → Prop) :=
  ∃ x, content x ∧ c.legislates x

def OnlyMatter (c : Preface.Account A I X) (content : X → Prop) (x : X) :=
  content x ∧ c.kind x = .matter

theorem lawWithin (c : Preface.Account A I X) (r : Preface.RationalForm c)
    (law : Universal c.rule.valid) (content : X → Prop) :
    (Carries c content ↔ ∃ x, content x ∧ Deduction.ByReason c x) ∧
    ¬ Carries c (OnlyMatter c content) ∧
    ((∀ x, Deduction.ByReason c x → content x) → Carries c content) := by
  obtain ⟨_,⟨x,hx⟩,formal⟩ := Deduction.positiveDetermination c r law
  refine ⟨⟨fun ⟨y,hy,k⟩ => ⟨y,hy,formal y k⟩,
    fun ⟨y,hy,k⟩ => ⟨y,hy,k.1⟩⟩,?_,fun covers => ⟨x,covers x hx,hx.1⟩⟩
  rintro ⟨y,⟨_,m⟩,active⟩
  exact Ground.noConfusion (m.symm.trans (formal y active).2.1)

/-- AA V 109. The exclusion concerns a ground prior to the moral law. -/
theorem theLawIncludedInTheHighestGood :
    ∀ (highestGoodDetermines containsLaw lawDetermines priorMaterialGround : Prop),
      (highestGoodDetermines → containsLaw) → (highestGoodDetermines → containsLaw →
      lawDetermines) → (lawDetermines → ¬priorMaterialGround) → highestGoodDetermines →
      lawDetermines ∧ ¬priorMaterialGround := by
  intro highestGoodDetermines containsLaw lawDetermines priorMaterialGround included reason excludes h
  have c := reason h (included h)
  exact ⟨c,excludes c⟩

theorem noPriorGood (l : Legislation A I) (law : Universal l.valid)
    (good joy : A → I → Prop) (byFeeling : ∀ a i, good a i → joy a i)
    (variableJoy : ∃ a i, ¬ joy a i) (further : A → I → Prop) :
    ¬ (∀ a i, l.valid a i → good a i ∧ further a i) :=
  fun h => (PracticalObject.priority l law good joy byFeeling variableJoy).2.1
    (fun a i v => (h a i v).1)

/- 第 198–199 页。supremum 按根据之间的从属关系读，consummatum
按同类全体之间的真包含读。只有两个成分的分析来自本段。规定可取
的组合时保留德性对幸福的优先性。全体若无法容纳两项，极大性本身
不能补上缺的一项。这里的「可取」尚不是世界中的实际可行。 -/
inductive Part where
  | virtue | happiness

def Requires (x y : Part) := x = .happiness ∧ y = .virtue
def Supreme (x : Part) := ¬ ∃ y, Requires x y

def Included (x y : Part → Prop) := ∀ p, x p → y p
def AdmissibleParts (x : Part → Prop) := ∀ p q, x p → Requires p q → x q
def Consummate (kind : (Part → Prop) → Prop) (x : Part → Prop) :=
  kind x ∧ ∀ y, kind y → Included x y → Included y x

theorem supremeAndWhole :
    (∀ x, Supreme x ↔ x = .virtue) ∧
    AdmissibleParts (fun x => x = .virtue) ∧
    ¬ Consummate AdmissibleParts (fun x => x = .virtue) := by
  refine ⟨?_,fun _ _ _ h => h.2,?_⟩
  · intro x
    cases x with
    | virtue => exact ⟨fun _ => rfl,fun _ ⟨_,h⟩ => Part.noConfusion h.1⟩
    | happiness =>
      exact ⟨fun h => False.elim (h ⟨.virtue,rfl,rfl⟩),fun e => Part.noConfusion e⟩
  · intro max
    exact Part.noConfusion (max.2 (fun _ => True) (fun _ _ _ _ => True.intro)
      (fun _ _ => True.intro) .happiness True.intro)

theorem wholeCriterion (kind : (Part → Prop) → Prop)
    (joint : ∃ y, kind y ∧ y .virtue ∧ y .happiness) (x : Part → Prop) :
    Consummate kind x ↔ kind x ∧ x .virtue ∧ x .happiness := by
  have full : ∀ z : Part → Prop, z .virtue → z .happiness → ∀ p, z p := by
    intro z v h p
    cases p with
    | virtue => exact v
    | happiness => exact h
  constructor
  · intro max
    obtain ⟨y,accepted,v,h⟩ := joint
    have covers := max.2 y accepted (fun p _ => full y v h p)
    exact ⟨max.1,covers _ v,covers _ h⟩
  · rintro ⟨ok,v,h⟩
    exact ⟨ok,fun _ _ _ p _ => full x v h p⟩

/-- AA V 110. The supposition concerns a finite rational being and the completeness of its
good. -/
theorem theGoodOfAFiniteRationalBeing :
    ∀ (X : Type) (worthyOfHappiness hasHappiness completeGood : X → Prop), (∀ (x : X),
      (completeGood x) → (hasHappiness x)) → (∃ (x : X), (worthyOfHappiness x) ∧ ¬hasHappiness x)
      → ∃ (x : X), (worthyOfHappiness x) ∧ ¬completeGood x := by
  intro X worthyOfHappiness hasHappiness completeGood whole given
  obtain ⟨x,a,h⟩ := given
  exact ⟨x,a,fun c => h (whole x c)⟩

/- 第 199 页。先固定两个都需要幸福、也都配享幸福的人。两个份额
均为正，但有别。Bool 只为各份额和受领者编号，不把德性和幸福置于
同一数轴。让份额交换而不改变库存。每人有份、总量不变、按人配称
是三个不同判断。适合哪一份由 due 给出，形式化不生产配称尺度。 -/
def Fitting {P D : Type} (due gift : P → D) := ∀ a, gift a = due a

/-- AA V 110. The requirement quantifies over each member. No numerical scale of desert is
assumed. -/
theorem happinessInProportionToMorality :
    ∀ (Person : Type) (belongs fits : Person → Prop) (highest : Prop), (highest → ∀ (x : Person),
      (belongs x) → (fits x)) → (∃ (x : Person), (belongs x) ∧ ¬fits x) → ¬highest := by
  intro Person belongs fits highest proportion ex h
  obtain ⟨x,b,n⟩ := ex
  exact n (proportion h x b)

end PhilosophyLean.KantCritiques.KpV.Dialectic

namespace PhilosophyLean.KantCritiques.KpV.Connection

open Dialectic
variable {A I W X D S : Type}

/-- AA V 111–112. The two attributions belong to Kant’s account of these schools. -/
theorem theEpicureanAndStoicAccounts :
    ∀ (X : Type) (epicurean stoic virtueIncluded happinessIncluded analyticConnection : X → Prop),
      (∀ (x : X), (epicurean x) → (virtueIncluded x)) → (∀ (x : X), (stoic x) → (happinessIncluded
      x)) → (∀ (x : X), (virtueIncluded x) ∨ (happinessIncluded x) → (analyticConnection x)) → ∀
      (x : X), (epicurean x) ∨ (stoic x) → (analyticConnection x) := by
  intro X epicurean stoic virtueIncluded happinessIncluded analyticConnection first second analytic x h
  exact analytic x (h.imp (first x) (second x))

/- 第 203–204 页同 §§2–4。若两种追求遵循同一实践原则，则改变
欲求时仍应对同一主体给出相同的效力判断。这只是同一所需的一项
条件。二分、从实践的综合到因果、因果方向的穷尽均由原段提供。 -/
def Coincide (a b : A → I → Prop) := ∀ x i, a x i ↔ b x i

theorem differentPrinciples (l : Legislation A I) (law : Universal l.valid)
    (prudence : A → I → Prop) (empirical : Material prudence) :
    ¬ Coincide l.valid prudence ∧ ∃ x i, l.valid x i ∧ ¬ prudence x i := by
  obtain ⟨_,depends,x,i,no⟩ := empirical
  have lacks : ¬ prudence x i := fun h => no (depends x i h)
  exact ⟨fun same => lacks ((same x i).mp (law x i)),x,i,law x i,lacks⟩

/- 第 204–206 页。第一支把求福当作德性的动机，第二支须另分
仅凭自然机制而必然相联和有中介的相联。必要的联结究竟是否只能
按这些分支理解，是因果二分留下的解释前提。分解真实的推论代价时，
先不把中介释为上帝。 -/
def FromHappiness := ∃ x : Deed, HappinessMotive x ∧ Worth x
def Alternatives (l : Legislation A I) (prudence : A → I → Prop)
    (o : Order W) (mediated : Prop) :=
  Coincide l.valid prudence ∨ FromHappiness ∨ NaturalNecessity o ∨ mediated

theorem remainingBranch (l : Legislation A I) (law : Universal l.valid)
    (prudence : A → I → Prop) (empirical : Material prudence)
    (o : Order W) (fails : ¬ NaturalNecessity o) (mediated : Prop) :
    Alternatives l prudence o mediated ↔ mediated := by
  refine ⟨?_,fun h => Or.inr (Or.inr (Or.inr h))⟩
  intro alternatives
  have first := (differentPrinciples l law prudence empirical).1
  have second : ¬ FromHappiness := fun ⟨_,m,v⟩ => noVirtueFromHappiness m v
  exact ((alternatives.resolve_left first).resolve_left second).resolve_left fails

/- 第 205 页、224–225 页。结果所依赖的自然条件包含知识、能力及
其使用。考察相同条件能否分辨不同的配得要求。把「完全由可用资料
决定」理解为在相同输入下给出相同结果；此处无需预定资料是有限的。
额外前提是确有同输入而配得要求不同的两个情形。 -/
def FromData (data : X → S) (outcome : X → D) :=
  ∀ x y, data x = data y → outcome x = outcome y

theorem exactFromData (data : X → S) (due : X → D) :
    (∃ outcome, FromData data outcome ∧ Fitting due outcome) ↔ FromData data due := by
  constructor
  · rintro ⟨outcome,same,fit⟩ x y e
    exact (fit x).symm.trans ((same x y e).trans (fit y))
  · intro h
    exact ⟨due,h,fun _ => rfl⟩

theorem noNaturalGuarantee (data : X → S) (due : X → D) (outcome : X → D)
    (nature : FromData data outcome) {x y : X} (same : data x = data y)
    (different : due x ≠ due y) : ¬ Fitting due outcome :=
  fun fit => different (((exactFromData data due).mp ⟨outcome,nature,fit⟩) x y same)

/-- AA V 113. The premise concerns attaining an effect through one’s own use of natural laws. -/
theorem knowledgeOfNatureAndItsUse :
    ∀ (X : Type) (achievesEffect knowsRelevantLaws canUseLaws : X → Prop), (∀ (x : X),
      (achievesEffect x) → (knowsRelevantLaws x) ∧ (canUseLaws x)) → (∃ (x : X), ¬canUseLaws x) →
      ∃ (x : X), ¬achievesEffect x := by
  intro X achievesEffect knowsRelevantLaws canUseLaws needs ex
  obtain ⟨x,h⟩ := ex
  exact ⟨x,fun a => h (needs x a).2⟩

/-- AA V 114, 119. The conclusion concerns the possibility of the object of a valid command. -/
theorem promotionOfTheHighestGood :
    ∀ (commandedToPromote endPossible endImpossible lawGroundless : Prop), (endImpossible →
      lawGroundless) → commandedToPromote → (¬lawGroundless) → (¬endPossible → endImpossible) →
      commandedToPromote ∧ endPossible := by
  intro commandedToPromote endPossible endImpossible lawGroundless empty command force impossible
  apply And.intro command
  apply Classical.byContradiction
  exact fun h => force (empty (impossible h))

/- 第 205 页反证。可行性只要求有某个容许的完成情形，弱于
Highest.possible 的全称读法。以此显出从不可能回指法则之处。
所反驳的是法则的普遍效力，未在元语言中断言道德律为假。 -/
theorem impossibleEnd (l : Legislation A I) (task : Prop) (p : Project W)
    (o : Order W) (promote : FormAlone l.determines → task)
    (possible : task → ∃ w, p.speculative w ∧ Complete o w)
    (impossible : ∀ w, p.speculative w → ¬ Complete o w) : ¬ Universal l.valid := by
  intro law
  obtain ⟨w,allowed,whole⟩ := possible (promote (autonomy l law).1)
  exact impossible w allowed whole

/- 第 206–207、214 页。一种自然过程偶然符合并不提供自然的必然性。
反过来，¬ NaturalNecessity 也不排除在承认中介的范围内必然相联。
在旧模型同时给出受限制的全称、有例可举、反例可举三种证据。 -/
theorem twoRanges :
    ¬ NaturalNecessity distribution ∧
    (∀ w, distribution.throughAuthor w → distribution.virtuous w →
      Complete distribution w) ∧
    (∃ w, distribution.natural w ∧ distribution.throughAuthor w ∧
      Complete distribution w) ∧
    ¬ (∀ w, possibleOrders.speculative w → Complete distribution w) := by
  have t := antinomy distribution ⟨false,True.intro,True.intro,Bool.noConfusion⟩
    (fun _ h _ => h)
  obtain ⟨w,a,g⟩ := PracticalObject.highestAfterLaw.2.2.1
  exact ⟨t.2.1,t.2.2.2,witness w a g,fun h => Bool.noConfusion (h false True.intro).2⟩
where
  witness (w : Bool) (a : possibleOrders.admissible w) (g : Complete distribution w) :
      ∃ v, distribution.natural v ∧ distribution.throughAuthor v ∧ Complete distribution v :=
    ⟨w,True.intro,a,g⟩

/-- AA V 114–115. Kant allows the possibility of mediation through an intelligible author of
nature at this step. -/
theorem mediationByAnIntelligibleAuthor :
    ∀ (mediatedPossible connectionPossible absolutelyImpossible : Prop), (mediatedPossible →
      connectionPossible) → (connectionPossible → ¬absolutelyImpossible) → mediatedPossible →
      connectionPossible ∧ ¬absolutelyImpossible := by
  intro mediatedPossible connectionPossible absolutelyImpossible route possible1 h
  have b := route h
  exact ⟨b,possible1 b⟩

end PhilosophyLean.KantCritiques.KpV.Connection

namespace PhilosophyLean.KantCritiques.KpV.Satisfaction

variable {A I X : Type}

/- 第 208–209 页。对已经看重人格价值者，缺少正直的意识将破坏
享受。若又把预计到这种享受当成首次获得这种评价的唯一途径，便有
循环。以下只是针对「最初怎样可能」的一种根据检验。n 编号说明
所需的步骤，增设可以保留已有评价，不预定心理过程按钟表推进。 -/
def ByPromise (prior : Prop) (joy : Nat → Prop) : Nat → Prop
  | 0 => prior
  | n+1 => ByPromise prior joy n ∨ joy n

/-- AA V 116. This is Kant’s criticism of the proposed origin of the incentive. -/
theorem pleasureAlreadyPresupposingVirtue :
    ∀ (X : Type) (pleasureInVirtue presupposesVirtue firstIncentiveToVirtue : X → Prop), (∀ (x :
      X), (pleasureInVirtue x) → (presupposesVirtue x)) → (∀ (x : X), (presupposesVirtue x) →
      ¬firstIncentiveToVirtue x) → ∀ (x : X), (pleasureInVirtue x) → ¬firstIncentiveToVirtue x := by
  intro X pleasureInVirtue presupposesVirtue firstIncentiveToVirtue prior origin x h
  exact origin x (prior x h)

/- 第 209–211 页。对法则规定的意识引起愉悦。若把此愉悦当作先行
动机，依旧模型应把动机归入质料。敬重本身和愉悦即便有同样的推动
效果，也不能从这个共同结果倒推同一来源。 -/
theorem consequentPleasure (l : Legislation A I) (law : Universal l.valid)
    (d : Deed) (right : d.conforms) (adopts : d.motive = l.determines)
    (conscious pleased prior : Prop) (aware : FormAlone d.motive → conscious)
    (effect : conscious → pleased) (empirical : prior → HappinessMotive d) :
    Worth d ∧ pleased ∧ ¬ prior := by
  have h := respect (x := d) l law adopts right pleased (fun f => effect (aware f))
  exact ⟨h.1,h.2.1,fun p => h.2.2 (empirical p)⟩

/-- AA V 116–117. The mistake concerns the place assigned to the impulse. -/
theorem anIllusionOfInnerSense :
    ∀ (X : Type) (effectOfLaw countedAsPriorImpulse mistakenOrder : X → Prop), (∀ (x : X),
      (effectOfLaw x) → (countedAsPriorImpulse x) → (mistakenOrder x)) → (∃ (x : X), (effectOfLaw
      x) ∧ (countedAsPriorImpulse x)) → ∃ (x : X), (mistakenOrder x) := by
  intro X effectOfLaw countedAsPriorImpulse mistakenOrder order ex
  obtain ⟨x,a,b⟩ := ex
  exact ⟨x,order x a b⟩

/-- AA V 117–118. The consciousness of freedom here accompanies adherence to one’s moral maxims.
Independence concerns what determines the will. -/
theorem intellectualContentment :
    ∀ (X : Type) (awareOfFreedomInObservingMoralMaxims independentInDetermination contentWithOneself : X → Prop), (∀
      (x : X), (awareOfFreedomInObservingMoralMaxims x) → (independentInDetermination x)) → (∀ (x : X),
      (awareOfFreedomInObservingMoralMaxims x) → (independentInDetermination x) → (contentWithOneself x)) → ∀ (x :
      X), (awareOfFreedomInObservingMoralMaxims x) → (independentInDetermination x) ∧ (contentWithOneself x) := by
  intro X awareOfFreedomInObservingMoralMaxims independentInDetermination contentWithOneself free content x a
  have b := free x a
  exact ⟨b,content x a b⟩

end PhilosophyLean.KantCritiques.KpV.Satisfaction

namespace PhilosophyLean.KantCritiques.KpV.Primacy

variable {W A I : Type}

/- 第 215–219 页。只谈两个运用的判断关系。理论容许的每个解释
都成立，才算理论本身足以断言。实践所需由同一个非空的许可范围
检验。若有实践要求尚不能由理论断定，理论断言就严格少于实践
所需。这里以集合包含刻画交接，不是从无矛盾推出应当承认的规范。 -/
def Established (p : Project W) (q : W → Prop) :=
  ∀ w, p.speculative w → q w

theorem properExtension (p : Project W) (q : W → Prop) (need : Need p q)
    (undecided : ∃ w, p.speculative w ∧ ¬ q w) :
    (∀ r, Established p r → Need p r) ∧
    ¬ (∀ r, Need p r → Established p r) ∧
    ¬ Established p (fun w => ¬ q w) ∧
    (∃ w, p.speculative w ∧ ∀ r, Need p r → r w) := by
  have no := (practicalFaith need undecided).2
  obtain ⟨w,a⟩ := p.consistent
  have s := p.noConflict w a
  exact ⟨fun _ h v av => h v (p.noConflict v av),fun h => no (h q need),
    fun h => h w s (need w a),w,s,fun _ h => h w a⟩

/-- AA V 120–121. The interest is that of pure practical reason and the compatibility concerns
speculative cognition. -/
theorem receptionBySpeculativeReason :
    ∀ (X : Type) (inseparable compatible speculativeProof accepted : X → Prop), (∀ (x : X),
      (inseparable x) → (compatible x) → (accepted x)) → (∃ (x : X), (inseparable x) ∧ (compatible
      x) ∧ ¬speculativeProof x) → ∃ (x : X), (accepted x) ∧ ¬speculativeProof x := by
  intro X inseparable compatible speculativeProof accepted receive ex
  obtain ⟨x,a,b,n⟩ := ex
  exact ⟨x,receive x a b,n⟩

/-- AA V 121. This applies to the source of the interest invoked. -/
theorem reasonPracticalOfItself :
    ∀ (X : Type) (authorizedByPrimacy purePracticalInterest merelyInclination : X → Prop), (∀ (x :
      X), (authorizedByPrimacy x) → (purePracticalInterest x)) → (∀ (x : X), (merelyInclination x)
      → ¬purePracticalInterest x) → ∀ (x : X), (merelyInclination x) → ¬authorizedByPrimacy x := by
  intro X authorizedByPrimacy purePracticalInterest merelyInclination requires lower x c a
  exact lower x c (requires x a)

end PhilosophyLean.KantCritiques.KpV.Primacy

namespace PhilosophyLean.KantCritiques.KpV.Progression

variable {W : Type}

/- 第 219–223 页及第 222–223 页注。用有限要求的序号测试进展。
「每一要求终于达到」比存续强，又与「某一时刻全部达到」有别。
自然数只是对日益严格的测试编号。没有给德性赋分，也没有把上帝
看见整列的单一理智直观解释为推演。 -/
def EventuallyAll (met : Nat → Nat → Prop) :=
  ∀ test, ∃ n, ∀ m, n ≤ m → met test m

/-- AA V 122. The domain is the moments of a finite rational being’s existence in the sensible
world. -/
theorem holinessAtNoMoment :
    ∀ (X : Type) (momentOfFiniteLife completeConformity holiness : X → Prop), (∀ (x : X),
      (completeConformity x) → (holiness x)) → (∀ (x : X), (momentOfFiniteLife x) → ¬holiness x) →
      ¬(∃ (x : X), (momentOfFiniteLife x) ∧ (completeConformity x)) := by
  intro X momentOfFiniteLife completeConformity holiness holy finite ex
  obtain ⟨x,a,b⟩ := ex
  exact finite x a (holy x b)

/- 若活着的每一阶段都能继续改进，且已取得的项目得以保持，
可从达成初项推及全部有限要求。每项的进一步可达是独立前提，
不由每一阶段尚未圣洁推出。 -/
theorem cumulative (r : Progress W) (w : W) (advance : Pursuit r w)
    (met : Nat → Nat → Prop) (start : met 0 0)
    (keep : ∀ k n m, met k n → n ≤ m → r.live w m → met k m)
    (gain : ∀ k n, r.live w n → ¬ r.holy w n → met k n →
        ∃ m, n < m ∧ met (k+1) m) :
    Continuance r w ∧ EventuallyAll met ∧ (∀ n, ¬ r.holy w n) := by
  have live := endless advance
  have lack := fun n => r.finite w n (live n)
  have reaches : ∀ k, ∃ n, met k n := by
    intro k
    induction k with
    | zero => exact ⟨0,start⟩
    | succ k ih =>
      obtain ⟨n,a⟩ := ih
      obtain ⟨m,_,b⟩ := gain k n (live n) (lack n) a
      exact ⟨m,b⟩
  refine ⟨live,?_,lack⟩
  intro k
  obtain ⟨n,a⟩ := reaches k
  exact ⟨n,fun m h => keep k n m a h (live m)⟩

/-- AA V 123. The conclusion concerns a basis for hoping that progress will continue. -/
theorem hopeFromATriedDisposition :
    ∀ (X : Type) (experiencedImprovement steadfastResolve reasonToHope : X → Prop), (∀ (x : X),
      (experiencedImprovement x) → (steadfastResolve x)) → (∀ (x : X), (experiencedImprovement x)
      → (steadfastResolve x) → (reasonToHope x)) → ∀ (x : X), (experiencedImprovement x) →
      (steadfastResolve x) ∧ (reasonToHope x) := by
  intro X experiencedImprovement steadfastResolve reasonToHope resolve hope x h
  have b := resolve x h
  exact ⟨b,hope x h b⟩

end PhilosophyLean.KantCritiques.KpV.Progression

namespace PhilosophyLean.KantCritiques.KpV.Author

open Dialectic Connection Primacy
variable {A I X S D W : Type}

/- AA V 124–126。康德追问按意向配给幸福的根据，继而谈依照法则表象
行动的知性与意志。这里另添 alternatives，限定在许可域内用资料决定配给，
或诉诸作者。在 pair 成立且许可域内都精确配称时，这项前提与要求作者等价。
见 RevisitKant.alternativesOnFittingCases。排除给定资料的充分性仍不足以
决定配称的来源。due 与 grant 使用相同的份额类型，x 表示配给所针对的情形。 -/
structure Account (p : Project W) (o : Order W) (X S D : Type) where
  data : X → S
  due : X → D
  grant : W → X → D
  pair : ∃ x y, data x = data y ∧ due x ≠ due y
  exactness : ∀ w, o.adequate w → Fitting due (grant w)
  alternatives : ∀ w, p.admissible w →
    FromData data (grant w) ∨ o.throughAuthor w

theorem sourceInRange {p : Project W} {o : Order W} (a : Account p o X S D)
    (w : W) (allowed : p.admissible w) (enough : o.adequate w) :
    o.throughAuthor w := by
  obtain ⟨x,y,same,different⟩ := a.pair
  apply (a.alternatives w allowed).resolve_left
  intro mechanism
  exact noNaturalGuarantee a.data a.due (a.grant w) mechanism same different
    (a.exactness w enough)

/- 以刚才的解释条件取代旧 Highest 中直接给出的 source。若义务仅
要求尽力而不含可能性的假定，前文 contributionAndResult 已表明
不能采用这一步。进展通向不朽的条件仍显明保留。 -/
theorem joinedRequirements (l : Legislation A I) (law : Universal l.valid)
    {p : Project W} {o : Order W} {r : Progress W}
    (a : Account p o X S D) (task : Prop) (promote : FormAlone l.determines → task)
    (possible : task → Need p (Complete o))
    (advance : ∀ w, p.admissible w → o.virtuous w → Pursuit r w) :
    Independent l.determines ∧ Need p (Continuance r) ∧ Need p o.throughAuthor ∧
    ∃ w, p.speculative w ∧ Continuance r w ∧ o.throughAuthor w :=
  ⟨(autonomy l law).2,postulates (l := l) (p := p) (o := o) (r := r)
    ⟨task,promote,possible,advance,sourceInRange a⟩ law⟩

/- 第 260–263 页回读第 205、225 页。两个坐标分别表示解释是否
诉诸作者和是否配称。四种组合都不由理论排除。自然资料只取一种
可见记录，不能分辨两个不同的应得份额。许可域要求配称并要求其
联系可以在上述分支下得到说明。这一限制是主观的解释条件。 -/
def ways : Order (Bool × Bool) where
  virtuous := fun _ => True
  adequate := fun w => w.2 = true
  natural := fun _ => True
  throughAuthor := fun w => w.1 = true

def result (w : Bool × Bool) (x : Bool) := if w.2 then x else false

def intelligible (w : Bool × Bool) :=
  FromData (fun _ : Bool => ()) (result w) ∨ ways.throughAuthor w

def byPracticalInterest : Project (Bool × Bool) where
  admissible := fun w => Complete ways w ∧ intelligible w
  speculative := fun _ => True
  consistent := ⟨(true,true),⟨True.intro,rfl⟩,.inr rfl⟩
  noConflict := fun _ _ => True.intro

def accountOfWays : Account byPracticalInterest ways Bool Unit Bool where
  data := fun _ => ()
  due := id
  grant := result
  pair := ⟨false,true,rfl,Bool.noConfusion⟩
  exactness := by
    intro w h x
    change w.2 = true at h
    unfold result
    rw [h]
    rfl
  alternatives := fun _ a => a.2

theorem subjectivelyNecessary :
    Need byPracticalInterest ways.throughAuthor ∧
    (∃ w, byPracticalInterest.speculative w ∧ Complete ways w ∧
      ¬ ways.throughAuthor w ∧ ¬ intelligible w) ∧
    ¬ NaturalNecessity ways ∧
    ¬ Established byPracticalInterest (fun w => Complete ways w → ways.throughAuthor w) ∧
    ¬ Established byPracticalInterest (fun w => ¬ ways.throughAuthor w) := by
  have need : Need byPracticalInterest ways.throughAuthor :=
    fun w h => sourceInRange accountOfWays w h h.1.2
  have fit : Complete ways (false,true) := ⟨True.intro,rfl⟩
  have no : ¬ ways.throughAuthor (false,true) := Bool.noConfusion
  have indep := properExtension byPracticalInterest ways.throughAuthor need
    ⟨(false,true),True.intro,no⟩
  exact ⟨need,⟨(false,true),True.intro,fit,no,fun i => no (need _ ⟨fit,i⟩)⟩,
    fun h => Bool.noConfusion (h (false,false) True.intro True.intro),
    fun h => no (h (false,true) True.intro fit),indep.2.2.1⟩

/-- AA V 140. The requirement is drawn from practical determination of the concept. -/
theorem theInmostDisposition :
    ∀ (sourceOfProportion knowsAllConduct knowsInnerDisposition : Prop), (sourceOfProportion →
      knowsAllConduct) → (knowsAllConduct → knowsInnerDisposition) → sourceOfProportion →
      knowsInnerDisposition := by
  intro sourceOfProportion knowsAllConduct knowsInnerDisposition range inner source
  exact inner (range source)

/-- AA V 140. Both predicates apply to the same proposed author. -/
theorem thePowerToGiveCorrespondingConsequences :
    ∀ (X : Type) (adequateAuthor knowsDispositions canAssignConsequences : X → Prop), (∀ (x : X),
      (adequateAuthor x) → (knowsDispositions x)) → (∀ (x : X), (adequateAuthor x) →
      (canAssignConsequences x)) → ∀ (x : X), (adequateAuthor x) → (knowsDispositions x) ∧
      (canAssignConsequences x) := by
  intro X adequateAuthor knowsDispositions canAssignConsequences knows power x a
  exact ⟨knows x a,power x a⟩

/- 第 227–235 页。即使把配称作者作为所望结果的条件，法则本身
的效力仍可对是否设有作者保持不变。检验把作者当成义务根据的逆推。
这里变化的是理论解释中作者的有无，没有刻画信徒的主观状态。 -/
theorem hopeNotLegislation :
    Universal pureLaw.valid ∧ Independent pureLaw.determines ∧
    Need byPracticalInterest ways.throughAuthor ∧
    ¬ (∀ w, byPracticalInterest.speculative w → Universal pureLaw.valid →
      ways.throughAuthor w) ∧
    (∀ d : Deed, HappinessMotive d → d.conforms → ¬ Worth d) := by
  have law : Universal pureLaw.valid := fun _ _ => True.intro
  exact ⟨law,(autonomy pureLaw law).2,subjectivelyNecessary.1,
    fun h => Bool.noConfusion (h (false,true) True.intro law),
    fun _ m _ => noVirtueFromHappiness m⟩

end PhilosophyLean.KantCritiques.KpV.Author

namespace PhilosophyLean.KantCritiques.KpV.UseOfIdeas

open Primacy
variable {A I X W S : Type}

/- 第 238–241 页，回读序言第 5–8 页。三项在同一判断中出现，
自由沿用道德律直接规定意志时取得的积极根据，其余两项经由对象。
第 238 页的 mittelbar 及否词缺失见 AA V 505 对 132.10、15 的校记。
正面读法还以第 240–243 页自述为据。 -/
theorem distinctRoutes (c : Preface.Account A I X) (form : Preface.RationalForm c)
    (law : Universal c.rule.valid)
    {p : Project W} {o : Order W} {r : Progress W} (h : Highest c.rule p o r) :
    (∃ x, Deduction.ByReason c x) ∧ Preface.Free c ∧
    Need p (fun w => Continuance r w ∧ o.throughAuthor w) ∧
    (∃ w, p.speculative w ∧ Continuance r w ∧ o.throughAuthor w) := by
  obtain ⟨free,witness,_⟩ := Deduction.positiveDetermination c form law
  obtain ⟨life,author,both⟩ := postulates h law
  exact ⟨witness,free,fun w a => ⟨life w a,author w a⟩,both⟩

/- 第 242–249 页。保留原先的必要条件，给每一种解释配一项
未被实践目的规定的细节。借第二坐标检验只凭原先所需的关系能否
再规定此细节。只有在细节确实自由变动时才适用。这里的区分并
没有把两种相反的积极神学判断同时归给康德。 -/
def enrich (p : Project W) (s : S) : Project (W × S) where
  admissible := fun v => p.admissible v.1
  speculative := fun v => p.speculative v.1
  consistent := by
    obtain ⟨w,a⟩ := p.consistent
    exact ⟨(w,s),a⟩
  noConflict := fun w => p.noConflict w.1

theorem useUnchanged (p : Project W) (s : S) (q : W → Prop) :
    (Need (enrich p s) (fun v => q v.1) ↔ Need p q) ∧
    (Established (enrich p s) (fun v => q v.1) ↔ Established p q) :=
  ⟨⟨fun h w a => h (w,s) a,fun h v a => h v.1 a⟩,
   ⟨fun h w a => h (w,s) a,fun h v a => h v.1 a⟩⟩

theorem noAddedDescription (p : Project W) (q : W → Prop) (need : Need p q)
    (property : S → Prop) (x y : S) (yes : property x) (no : ¬ property y) :
    Need (enrich p x) (fun v => q v.1) ∧
    ¬ Need (enrich p x) (fun v => property v.2) ∧
    ¬ Need (enrich p x) (fun v => ¬ property v.2) ∧
    ¬ KrV.Settled (fun u v : W × S => p.admissible u.1 ∧ u.1 = v.1)
      (fun v => property v.2) := by
  obtain ⟨w,a⟩ := p.consistent
  exact ⟨(useUnchanged p x q).1.mpr need,fun h => no (h (w,y) a),
    fun h => h (w,x) a yes,KrV.separates (u := (w,x)) (v := (w,y)) ⟨a,rfl⟩ yes no⟩

/-- AA V 138. The requirement applies to the inference from the known world. -/
theorem comparisonWithAllPossibleWorlds :
    ∀ (establishesMaximum knowsAllWorlds omniscient : Prop), (establishesMaximum → knowsAllWorlds)
      → (knowsAllWorlds → omniscient) → (¬omniscient) → ¬establishesMaximum := by
  intro establishesMaximum knowsAllWorlds omniscient compare all no claim
  exact no (all (compare claim))

/- 概念的规定相同并不保证有实际相应者。此反例借存在谓词另记实存，
以 AA V 143 注所举爱恋者为例，检验从概念直接断言对象实存这一步。 -/
theorem contentAndExistence (concept : X → Prop) (instanceOf : ∃ x, concept x) :
    ∃ real : Bool → X → Prop,
      (∀ b x, real b x → concept x) ∧
      ¬ KrV.Settled (fun _ _ : Bool => ∀ x, concept x ↔ concept x)
        (fun b => ∃ x, real b x) := by
  obtain ⟨x,h⟩ := instanceOf
  exact ⟨fun b y => b = true ∧ concept y,fun _ _ k => k.2,
    KrV.separates (u := true) (v := false) (fun _ => Iff.rfl) ⟨x,rfl,h⟩
      (fun ⟨_,e,_⟩ => Bool.noConfusion e)⟩

/- 第 255–259 页及维岑曼例。爱恋者设想的对象可以由概念给出，
唯独现实性还没有。把爱慕添加到所有比较情形，仍不保证有对象。
反看实践义务，必须另有通向对象可能性的前提。 -/
theorem admirer {desired : X → Prop} (idea : ∃ x, desired x) :
    ∃ (yearns : Bool → Prop) (real : Bool → X → Prop),
      (∀ b, yearns b) ∧ (∀ b x, real b x → desired x) ∧
      ¬ (∀ b, yearns b → ∃ x, real b x) := by
  obtain ⟨real,inside,openQuestion⟩ := contentAndExistence desired idea
  exact ⟨fun _ => True,real,fun _ => True.intro,inside,
    fun h => openQuestion (fun _ v _ _ => h v True.intro)⟩

/-- AA V 145–146. The limitation on knowledge is stated separately. -/
theorem assentFromTheNeedOfReason :
    ∀ (practicalNeed assumesAuthor theoreticallyDemonstrated : Prop), (practicalNeed →
      assumesAuthor) → practicalNeed → (¬theoreticallyDemonstrated) → assumesAuthor ∧
      ¬theoreticallyDemonstrated := by
  intro practicalNeed assumesAuthor theoreticallyDemonstrated assent need scope
  exact ⟨assent need,scope⟩

/- 第 263–266 页。所设神与永恒历历在目的场景还要附上关于
人性的预测，恐惧或报偿的希望实际成为主导动力。单凭认知上的
明白无法从 Deed 中推出这一点。 -/
theorem marionettes (scene : X → Deed) (fear reward : X → Prop)
    (obedience : ∀ x, (scene x).conforms)
    (prediction : ∀ x, fear x ∨ reward x)
    (threat : ∀ x, fear x → HappinessMotive (scene x))
    (promise : ∀ x, reward x → HappinessMotive (scene x)) :
    (∀ x, (scene x).conforms) ∧ ¬ ∃ x, Worth (scene x) := by
  refine ⟨obedience,?_⟩
  rintro ⟨x,merit⟩
  exact noVirtueFromHappiness ((prediction x).elim (threat x) (promise x)) merit

/-- AA V 147. The predicted response depends on the supposition that human nature remains as
it is. -/
theorem gesturesWithoutLife :
    ∀ (X : Type) (allConductByThreatOrReward conforms lacksMoralMotive : X → Prop), (∀ (x : X),
      (allConductByThreatOrReward x) → (conforms x)) → (∀ (x : X), (allConductByThreatOrReward x)
      → (lacksMoralMotive x)) → ∀ (x : X), (allConductByThreatOrReward x) → (conforms x) ∧
      (lacksMoralMotive x) := by
  intro X allConductByThreatOrReward conforms lacksMoralMotive law motion x h
  exact ⟨law x h,motion x h⟩

end PhilosophyLean.KantCritiques.KpV.UseOfIdeas

namespace PhilosophyLean.KantCritiques.KU.Revisiting

variable {A X S : Type}

/- §§9、12，第 27–31、35–37 页。以同一评判的两个说明位置理解根据与
   所根据者。若先后只对位置成立，且两位置在同一时刻实现，则严格的
   时间先行无法保持这项次序。这是与 Finality.priorityAndIdentity
   的事件解释相对的检验，不判定哪一项更契合 vorhergeht。 -/
theorem priorityOfRoles {R T : Type} (grounds : R → R → Prop) (time : R → T)
    (earlier : T → T → Prop) (strict : ∀ t, ¬ earlier t t)
    {assessment conscious delight : R} (because : grounds assessment delight)
    (same : conscious = delight) (atOnce : time assessment = time conscious) :
    grounds assessment conscious ∧ ¬ (∀ r s, grounds r s → earlier (time r) (time s)) := by
  subst delight
  refine ⟨because,fun h => ?_⟩
  have before := h assessment conscious because
  rw [atOnce] at before
  exact strict _ before

/-- AA V 233–234. If superposition yields a region of greatest overlap and this outlines the
normal size, the proposed superposition yields both. -/
theorem imageOfTheMean :
    ∀ (superimposedImages densestOutline normalSize : Prop), (superimposedImages → densestOutline)
      → (densestOutline → normalSize) → superimposedImages → densestOutline ∧ normalSize := by
  intro superimposedImages densestOutline normalSize h j a
  exact ⟨h a,j (h a)⟩

/-- AA V 238–239. If two objects elicit different proportions, no one label gives the actual
proportion for every object. -/
theorem differentObjects :
    ∀ (X : Type) (proportion : X → Nat) (x y : X), (proportion x) ≠ (proportion y) → ¬(∃ (p :
      Nat), ∀ (z : X), (proportion z) = p) := by
  intro X proportion x y h e
  obtain ⟨p,j⟩ := e
  exact h ((j x).trans (j y).symm)

/-- AA V 238–239. Given feeling as the sole way to determine the most favourable attunement
for cognition generally, it is determined by feeling without conceptual settlement. -/
theorem feltAttunement :
    ∀ (X : Type) (mostFavourable determinedByFeeling settledByConcepts : X → Prop), (∀ (x : X),
      (mostFavourable x) → (determinedByFeeling x)) → (∀ (x : X), (mostFavourable x) →
      ¬settledByConcepts x) → ∀ (x : X), (mostFavourable x) → (determinedByFeeling x) ∧
      ¬settledByConcepts x := by
  intro X mostFavourable determinedByFeeling settledByConcepts h j x a
  exact ⟨h x a,j x a⟩

/-- AA V 238–239. If communicable attunement requires communicable feeling and this
presupposes common sense, both follow given communicable attunement. -/
theorem presupposingCommonSense :
    ∀ (communicableAttunement communicableFeeling commonSensePresupposed : Prop),
      (communicableAttunement → communicableFeeling) → (communicableFeeling →
      commonSensePresupposed) → communicableAttunement → communicableFeeling ∧
      commonSensePresupposed := by
  intro communicableAttunement communicableFeeling commonSensePresupposed h j a
  exact ⟨h a,j (h a)⟩

/-- AA V 239–240. If constitutive common sense would be required for experience and given as a
principle, both follow under that interpretation. -/
theorem constitutiveReading :
    ∀ (constitutive requiredForExperience givenAsPrinciple : Prop), (constitutive →
      requiredForExperience) → (constitutive → givenAsPrinciple) → constitutive →
      requiredForExperience ∧ givenAsPrinciple := by
  intro constitutive requiredForExperience givenAsPrinciple h j a
  exact ⟨h a,j a⟩

end PhilosophyLean.KantCritiques.KU.Revisiting

namespace PhilosophyLean.KantCritiques.KU.Sublime

variable {A X C S W : Type}

/- §§23–24，第 73–79 页。norm 是主体条件与表象间的关系，无需先
   当成鉴赏模型中的知性协调。分别记下普遍性和给定对象的单称性。
   以下搬移需要同一条件，单有反思这一分类不作此保证。 -/
def Claim (conditions : A → C) (norm : C → X → Prop) (x : X) :=
  ∀ a, norm (conditions a) x

theorem claimAtOneObject {conditions : A → C} {norm : C → X → Prop}
    (shared : ∀ i j, conditions i = conditions j) {a : A} {x : X}
    (apt : norm (conditions a) x) : Claim conditions norm x :=
  fun b => (shared a b) ▸ apt

/-- AA V 244–247. If beauty and sublimity each require reflection, a judgment of either kind
requires reflection. -/
theorem reflectiveAppraisal :
    ∀ (X : Type) (beauty sublimity requiresReflection : X → Prop), (∀ (x : X), (beauty x) →
      (requiresReflection x)) → (∀ (x : X), (sublimity x) → (requiresReflection x)) → ∀ (x : X),
      (beauty x) ∨ (sublimity x) → (requiresReflection x) := by
  intro X beauty sublimity requiresReflection h j x u
  exact u.elim (h x) (j x)

/-- AA V 245–246. If manifest inadequacy stirs ideas of reason admitting no adequate sensible
form, its manifestation stirs the ideas without supplying such a form. -/
theorem ideasAwakened :
    ∀ (displayedInadequacy ideasStirred adequateSensibleForm : Prop), (displayedInadequacy →
      ideasStirred) → (ideasStirred → ¬adequateSensibleForm) → displayedInadequacy → ideasStirred
      ∧ ¬adequateSensibleForm := by
  intro displayedInadequacy ideasStirred adequateSensibleForm h j a
  exact ⟨h a,j (h a)⟩

/-- AA V 244–247. If the sublime occasioned by formlessness here requires unboundedness to be
represented and totality to be thought, both conditions obtain. -/
theorem thoughtOfTotality :
    ∀ (X : Type) (sublimeAtFormless unboundednessPresented totalityThought : X → Prop), (∀ (x :
      X), (sublimeAtFormless x) → (unboundednessPresented x)) → (∀ (x : X), (sublimeAtFormless x)
      → (totalityThought x)) → ∀ (x : X), (sublimeAtFormless x) → (unboundednessPresented x) ∧
      (totalityThought x) := by
  intro X sublimeAtFormless unboundednessPresented totalityThought h j x a
  exact ⟨h x a,j x a⟩

/- §25 第 79–84 页。称量的数值总牵涉单位。以正整长为例，变更
   单位可以把任一对象显得任意小。反向命题须容许比一整长更小的
   单位，故以分数 1/d 处理，不把结果扩张为自然界实有的大小。 -/
theorem changesOfScale (x : Nat) (pos : 0 < x) (k : Nat) :
    (∃ unit : Nat, 0 < unit ∧ k*x < unit) ∧ (∃ d : Nat, 0 < d ∧ k < x*d) := by
  refine ⟨⟨k*x+1,Nat.succ_pos _,Nat.lt_succ_self _⟩,⟨k+1,Nat.succ_pos _,?_⟩⟩
  have h := Nat.mul_le_mul_right (k+1) pos
  rw [Nat.one_mul] at h
  exact h

/- 若每一个候选者都有使它显小的不同对象，便无任何一项能让其余
   一切相对于它都小。逆向比较互斥，以及存在实际比较项，均为前提。 -/
theorem noSensibleAbsolute {small : X → X → Prop}
    (asym : ∀ x y, small x y → ¬ small y x)
    (surpassed : ∀ x, ∃ y, small x y) :
    ¬ ∃ x, ∀ y, y ≠ x → small y x := by
  intro ⟨x,all⟩
  obtain ⟨y,h⟩ := surpassed x
  have ne : y ≠ x := by
    intro e
    subst y
    exact asym x x h h
  exact asym x y h (all y ne)

end PhilosophyLean.KantCritiques.KU.Sublime

namespace PhilosophyLean.KantCritiques.KU.Estimate

variable {X S : Type}

/- §26 第 84–85 页。known 的量或在直观中被直接把握，或借助另一
   已知量来估计。rank 衡量剩余的说明层次，不量长度。有限回溯由
   解释者补入。即便按这一前提，也只得某一项直接可把握。 -/
theorem measureNeedsAnchor {known seen : X → Prop} {uses : X → X → Prop}
    (rank : X → Nat)
    (explain : ∀ x, known x → seen x ∨ ∃ y, uses x y ∧ known y ∧ rank y < rank x)
    {start : X} (initial : known start) :
    ∃ n y, KrV.Steps uses start n y ∧ known y ∧ seen y := by
  have descend : ∀ m n x, KrV.Steps uses start n x → known x → rank x ≤ m →
      ∃ k y, KrV.Steps uses start k y ∧ known y ∧ seen y := by
    intro m
    induction m with
    | zero =>
      intro n x path hx cap
      rcases explain x hx with done | ⟨y,_,_,lt⟩
      · exact ⟨n,x,path,hx,done⟩
      · exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le lt cap))
    | succ m ih =>
      intro n x path hx cap
      rcases explain x hx with done | ⟨y,edge,hy,lt⟩
      · exact ⟨n,x,path,hx,done⟩
      · exact ih _ _ (.more path edge) hy (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt cap))
  exact descend _ 0 start .beginAt initial (Nat.le_refl _)

/- 即便每一次单位换算都正确，全部相对比值也容许同比放大。
   取无限多单位 n+1，在正倍数 k 和 1 下交叉相乘。 -/
theorem ratiosDoNotAnchor (k : Nat) (larger : 1 < k) :
    (∀ i j : Nat, (i+1) * ((j+1)*k) = (j+1) * ((i+1)*k)) ∧
    ∀ i : Nat, i+1 < (i+1)*k := by
  constructor
  · intro i j
    rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm (i+1) (j+1)]
  · intro i
    have h := Nat.mul_lt_mul_of_pos_left larger (Nat.succ_pos i)
    rw [Nat.mul_one] at h
    exact h

/- 第 86 页。以先前各部分仍能同时保持为一次总括的必要且充分条件。
   按一个部分一拍、每部分保持 span 拍的等速假设推出总括界限。
   n 步后已把握的部分编号为 0 至 n−1。 -/
def Retained (span n i : Nat) := i < n ∧ n ≤ i + span

def Together (span n : Nat) := ∀ i, i < n → Retained span n i

theorem wholeCriterion (span n : Nat) : Together span n ↔ n ≤ span := by
  constructor
  · intro all
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      have h := (all 0 (Nat.succ_pos n)).2
      rw [Nat.zero_add] at h
      exact h
  · intro cap i hi
    exact ⟨hi,Nat.le_trans cap (Nat.le_add_left _ _)⟩

/- 当初次把握的部分开始消失，下一拍恰失去最早剩下的一项而新得
   一项。给出逐项对应，不以“开始消失”本身推出等量进出。 -/
theorem oneForOne (span n : Nat) (pos : 0 < span) (full : span ≤ n) :
    Retained span n (n-span) ∧ ¬ Retained span (n+1) (n-span) ∧
    Retained span (n+1) n ∧ ∀ i, Retained span n i ↔ Retained span (n+1) (i+1) := by
  have eq := Nat.sub_add_cancel full
  refine ⟨⟨?_,Nat.le_of_eq eq.symm⟩,fun h =>
    Nat.not_succ_le_self n (Nat.le_trans h.2 (Nat.le_of_eq eq)),
    ⟨Nat.lt_succ_self _,Nat.add_le_add_left pos _⟩,?_⟩
  · exact Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right pos) eq
  · intro i
    unfold Retained
    rw [Nat.succ_add]
    exact ⟨fun h => ⟨Nat.succ_lt_succ h.1,Nat.succ_le_succ h.2⟩,
      fun h => ⟨Nat.lt_of_succ_lt_succ h.1,Nat.le_of_succ_le_succ h.2⟩⟩

/- 每一旧印象终会消失与同时可保留的部分数有统一上界不等价。
   令 i 号部分留存到第 2i+1 拍。任意 k，至第 2k+1 拍从 k 到
   2k 的 k+1 项仍全在。 -/
def SlowLoss (n i : Nat) := i < n ∧ n ≤ i+i+1

theorem fadingAlone :
    (∀ i, ∃ m, ∀ n, m ≤ n → ¬ SlowLoss n i) ∧
    ∀ k j, j ≤ k → SlowLoss (k+k+1) (k+j) := by
  refine ⟨fun i => ⟨i+i+2,fun n hn h => Nat.not_succ_le_self _ (Nat.le_trans hn h.2)⟩,?_⟩
  intro k j le
  exact ⟨Nat.lt_succ_of_le (Nat.add_le_add_left le _),
    Nat.succ_le_succ (Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩

/- 复用早先的逐步把握论证。这里既有可达到的最大值，也有超过它
   的有限阶段，尚未引入理性对绝对整体的要求。 -/
theorem limitAndExcess {back : X → X → Prop} {x : X}
    (more : ∀ n y, KrV.Steps back x n y → ∃ z, back y z) (span : Nat) :
    (∃ y, KrV.Steps back x span y ∧ Together span span) ∧
    ∃ n y, KrV.Steps back x n y ∧ span < n ∧ ¬ Together span n := by
  obtain ⟨u,path⟩ := KrV.indefinite more span
  obtain ⟨n,v,steps,miss⟩ := mathematicalSublime more (Together span) span
    (fun k => (wholeCriterion span k).mp)
  exact ⟨⟨u,path,(wholeCriterion _ _).mpr (Nat.le_refl _)⟩,
    ⟨n,v,steps,Nat.lt_of_not_le (fun h => miss ((wholeCriterion _ _).mpr h)),miss⟩⟩

/- 第 86–88 页。把近处费时、远处不清楚各抽为单调阈值，求有没有
   同时看清石块又能总括的距离。两条件都需要，未说满足便必然崇高。 -/
theorem pyramidInterval {duration : Nat → Nat} {span clear earliest : Nat}
    (speed : ∀ d, duration d ≤ span ↔ earliest ≤ d) :
    (∃ d, d ≤ clear ∧ Together span (duration d)) ↔ earliest ≤ clear := by
  refine ⟨fun ⟨d,sharp,all⟩ =>
    Nat.le_trans ((speed d).mp ((wholeCriterion _ _).mp all)) sharp,?_⟩
  exact fun h => ⟨earliest,h,(wholeCriterion _ _).mpr ((speed _).mpr (Nat.le_refl _))⟩

/- 第 89–90 页。Place b n 表示从 0 起反复添一个小于 b 的数字，
   有限步可以写出 n。分别处理十进和四进，均无须把 n 项同时总括。 -/
inductive Place (b : Nat) : Nat → Prop
  | empty : Place b 0
  | digit {n d} : Place b n → d < b → Place b (d + b*n)

theorem everyFiniteNumeral (b : Nat) (base : 1 < b) (n : Nat) : Place b n := by
  induction n using Nat.strongInductionOn with
  | ind n ih =>
    cases n with
    | zero => exact .empty
    | succ k =>
      have pos : 0 < b := Nat.lt_trans (Nat.zero_lt_succ _) base
      have head := ih ((k+1)/b) (Nat.div_lt_self (Nat.succ_pos _) base)
      have out := Place.digit head (Nat.mod_lt (k+1) pos)
      rw [Nat.mod_add_div] at out
      exact out

theorem numeralWithoutIntuition (span : Nat) :
    ∀ n, span < n → Place 4 n ∧ Place 10 n ∧ ¬ Together span n :=
  fun n h => ⟨everyFiniteNumeral 4 (by decide) n,everyFiniteNumeral 10 (by decide) n,
    fun all => Nat.not_le_of_lt h ((wholeCriterion _ _).mp all)⟩

/- 第 90–93 页。把无限进展的所有有限项覆盖在一个量内，比任意
   给定项都能换一个量覆盖它要强。这里的“量”是正整单位的有限倍。
   证明不触及现代无穷基数，也不把量词换位等同于想到总体。 -/
theorem progressionAndWhole (unit : Nat) (positive : 0 < unit) :
    (∀ n, ∃ k, n ≤ unit*k) ∧ ¬ ∃ k, ∀ n, n ≤ unit*k := by
  refine ⟨?_,fun ⟨k,all⟩ => Nat.not_succ_le_self _ (all (unit*k+1))⟩
  intro n
  have h := Nat.mul_le_mul_right n positive
  rw [Nat.one_mul] at h
  exact ⟨n,h⟩

/- 第 91–93 页。仅在以下解释下，思及总体才超出一切感性尺度。
   若一种能力凭感性单位穷尽所思，则须有一个固定有限倍数覆盖
   全部项。即使排除了这种能力，还须另证二分以及超感性基底。 -/
theorem thinkingBeyondMeasure {thinks sensory : S → Prop}
    (adequacy : ∀ f, thinks f → sensory f → ∃ u k : Nat, 0 < u ∧ ∀ n, n ≤ u*k)
    {f : S} (thought : thinks f) : ¬ sensory f := by
  intro h
  obtain ⟨u,k,pos,all⟩ := adequacy f thought h
  exact (progressionAndWhole u pos).2 ⟨k,all⟩

/- 第 94–95 页。把前一层的整体作下一层单位，只假定单位严格增大。
   同一个量可由更多小单位或更少大单位给出，扩大单位可使它越过
   任意先给定的总括界限。这不是星系实际无限的证明。 -/
theorem largerUnit (unit : Nat → Nat) (grows : ∀ n, unit n < unit (n+1))
    (span : Nat) :
    ∃ k, span < unit k ∧ ¬ Together span (unit k) := by
  have step : ∀ k, k ≤ unit k := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.lt_of_le_of_lt ih (grows n)
  have h := step (span+1)
  exact ⟨span+1,h,fun all => Nat.not_le_of_lt h ((wholeCriterion _ _).mp all)⟩

theorem shortening (u k n : Nat) (times : 1 < k) (nonempty : 0 < n) :
    u * (k*n) = (u*k)*n ∧ n < k*n := by
  have h := Nat.mul_lt_mul_of_pos_right times nonempty
  rw [Nat.one_mul] at h
  exact ⟨(Nat.mul_assoc _ _ _).symm,h⟩

end PhilosophyLean.KantCritiques.KU.Estimate

namespace PhilosophyLean.KantCritiques.KU.Discord

open Estimate

variable {S W : Type}

/- §27 第 95–100 页。能逐项把握且有一次总括的最大值时，如果
   还要求总括每个更大的单位，则对此要求的不适合遍及一切有限
   尺度。有限步失败不等同于意识到这种普遍的不适合。 -/
def Inadequate (fits : Nat → Prop) := ¬ ∀ n, fits n

theorem cannotMeetDemand (span : Nat) :
    Together span span ∧ Inadequate (Together span) ∧
    ∀ n, span < n → ¬ Together span n := by
  have above := fun n (h : span < n) => fun all =>
    Nat.not_le_of_lt h ((wholeCriterion span n).mp all)
  exact ⟨(wholeCriterion _ _).mpr (Nat.le_refl _),
    fun h => above _ (Nat.lt_succ_self span) (h _),above⟩

/- 第 95–97 页。感受到失败 felt，理性要求不可替换 law，意识到
   自己的使命 awakened。把感性尺度都视为不足的判断恰与理性的
   要求相合。把普遍比较称为合规律、把其被感受称为愉悦各须根据。
   pain 与 delight 是分开评判的两个命题，非彼此的否定。 -/
theorem pleasureThroughDispleasure {felt law awakened pain delight respect : Prop}
    (noted : felt) (required : law) (affected : felt → pain)
    (vocation : pain → law → awakened)
    (agreement : awakened → (∀ s, Inadequate (Together s)) → delight)
    (reverence : felt → law → respect) :
    pain ∧ respect ∧ awakened ∧ delight := by
  have p := affected noted
  have a := vocation p required
  exact ⟨p,reverence noted required,a,agreement a (fun s => (cannotMeetDemand s).2.1)⟩

/-- 1790 年初版第 97 页，影印第 163 页，对读 AA V 258 第 6–9 行. On the Akademie reading, if awareness of
inadequacy accords with reason’s laws and arouses a sense of our supersensible vocation, that
awareness exhibits both relations. -/
theorem lawAndVocation :
    ∀ (perceivedInadequacy accordsWithReason awakensVocation : Prop), (perceivedInadequacy →
      accordsWithReason) → (perceivedInadequacy → awakensVocation) → perceivedInadequacy →
      accordsWithReason ∧ awakensVocation := by
  intro perceivedInadequacy accordsWithReason awakensVocation h j a
  exact ⟨h a,j a⟩

/- 第 98–99 页。同一批先后把握的部分，若“同在一瞬”仍按原
   时间指标解释，就与严格先后冲突。改以另一呈现指标记录同时，
   保留原先的历时。未模拟感受强度。 -/
theorem progressAndReturn {whenSeen : S → Nat} {i j : S} (earlier : whenSeen i < whenSeen j) :
    (¬ ∃ shown : S → Nat, (∀ x, shown x = whenSeen x) ∧ shown i = shown j) ∧
    ∃ shown : S → Nat, (∀ a b, shown a = shown b) ∧ whenSeen i < shown i ∧
      shown j = whenSeen j := by
  refine ⟨?_,⟨fun _ => whenSeen j,fun _ _ => rfl,earlier,rfl⟩⟩
  intro ⟨shown,kept,same⟩
  exact Nat.ne_of_lt earlier ((kept i).symm.trans (same.trans (kept j)))

end PhilosophyLean.KantCritiques.KU.Discord

namespace PhilosophyLean.KantCritiques.KU.Might

variable {A W X : Type}

/- §28 第 101–102 页。只取确有可设想的抵抗情形，防止空称为真。
   当下害怕需要把危险当作自己所忧虑的事，想到抵抗徒劳不需如此。
   feared 这个限制不等于把所有恐惧定义成有意识的计算。 -/
def Fearsome (oppose overcome : W → Prop) :=
  (∃ w, oppose w) ∧ ∀ w, oppose w → overcome w

theorem thoughtAndFear {oppose overcome : W → Prop} {p : Power}
    (possible : ∃ w, oppose w) (futile : ∀ w, oppose w → overcome w)
    (represented : p.wouldOverwhelm ↔ Fearsome oppose overcome)
    (worry : W → Prop) (feared : p.afraid → ∃ w, oppose w ∧ worry w)
    (noWorry : ∀ w, oppose w → ¬ worry w) (secure : p.safe) (prepared : p.receptive) :
    Dynamic p ∧ ∃ w, oppose w ∧ overcome w := by
  have threat := represented.mpr ⟨possible,futile⟩
  obtain ⟨w,h⟩ := possible
  exact ⟨⟨threat,secure,fun fear => by
    obtain ⟨u,resist,anxious⟩ := feared fear
    exact noWorry u resist anxious,prepared⟩,w,h,futile w h⟩

/- 第 103–105 页。身体层面只问自然能否压倒抵抗。另问是否迫使人
   在规范上放弃原则。以能设想一个身体受制仍可持守原则的情形，
   驳斥一切这样的处境都必须屈服。此项不保证在实遇时真会持守。 -/
def MustYield (defeated allowed steadfast : W → Prop) :=
  ∀ w, defeated w → allowed w → ¬ steadfast w

theorem twoKindsOfResistance {oppose defeated allowed steadfast : W → Prop}
    (physical : Fearsome oppose defeated)
    (witness : ∃ w, oppose w ∧ allowed w ∧ steadfast w) :
    (∀ w, oppose w → defeated w) ∧ ¬ MustYield defeated allowed steadfast := by
  obtain ⟨w,fight,permitted,h⟩ := witness
  exact ⟨physical.2,fun all => all w (physical.2 w fight) permitted h⟩

/-- AA V 260–264. If undiminished humanity indicates superiority in vocation, physical defeat
with undiminished humanity combines defeat with that superiority. -/
theorem humanityUnabased :
    ∀ (wouldSuccumb humanDignityUntouched superiorityInVocation : Prop), (humanDignityUntouched →
      superiorityInVocation) → wouldSuccumb → humanDignityUntouched → wouldSuccumb ∧
      superiorityInVocation := by
  intro wouldSuccumb humanDignityUntouched superiorityInVocation h a b
  exact ⟨a,h b⟩

/-- AA V 260–264. If admiration of divine greatness requires calm contemplation and fear over
one’s disposition prevents it, such fear precludes that admiration. -/
theorem divineGreatness :
    ∀ (X : Type) (admiresDivineGreatness calmContemplation actualFear : X → Prop), (∀ (x : X),
      (admiresDivineGreatness x) → (calmContemplation x)) → (∀ (x : X), (actualFear x) →
      ¬calmContemplation x) → ∀ (x : X), (actualFear x) → ¬admiresDivineGreatness x := by
  intro X admiresDivineGreatness calmContemplation actualFear h j x c a
  exact j x c (h x a)

/- §§29、30。合乎理念的规定可要求于每个人，而实际感受须有教养
   准备。两层区分以规范关系和当前感受的不同谓词表示。 -/
def Conditional (requirement verdict : A → Prop) :=
  ∀ a, requirement a → verdict a

theorem entitledAssent {entitled ought : A → Prop}
    (conditional : Conditional entitled ought) (each : ∀ a, entitled a) :
    ∀ a, ought a := fun a => conditional a (each a)

/-- AA V 264–266. If this judgment of sublimity requires cultivation and a predisposition to
feel ideas, it requires both. -/
theorem cultivationOfReceptivity :
    ∀ (X : Type) (judgesSublime cultivated predisposition : X → Prop), (∀ (x : X), (judgesSublime
      x) → (cultivated x)) → (∀ (x : X), (judgesSublime x) → (predisposition x)) → ∀ (x : X),
      (judgesSublime x) → (cultivated x) ∧ (predisposition x) := by
  intro X judgesSublime cultivated predisposition h j x a
  exact ⟨h x a,j x a⟩

end PhilosophyLean.KantCritiques.KU.Might

namespace PhilosophyLean.KantCritiques.KU.Exposition

variable {A C W X : Type}

/-- AA V 244–245, 267. On a reading of immediate liking as unmediated by concepts, resistance
to sensory interest bringing such liking brings satisfaction without conceptual mediation. -/
theorem directLikingInResistance :
    ∀ (resistanceToSense immediateLiking mediatedByConcept : Prop), (resistanceToSense →
      immediateLiking) → (immediateLiking → ¬mediatedByConcept) → resistanceToSense →
      immediateLiking ∧ ¬mediatedByConcept := by
  intro resistanceToSense immediateLiking mediatedByConcept h j a
  exact ⟨h a,j (h a)⟩

/-- AA V 270. If pure liking of the human form requires compatibility with the ends of its
limbs and excludes determination by those ends, it carries both restrictions. -/
theorem purposesOfLimbs :
    ∀ (X : Type) (pureLiking conflictsWithEnds determinedByEnds : X → Prop), (∀ (x : X),
      (pureLiking x) → ¬conflictsWithEnds x) → (∀ (x : X), (pureLiking x) → ¬determinedByEnds x) →
      ∀ (x : X), (pureLiking x) → ¬conflictsWithEnds x ∧ ¬determinedByEnds x := by
  intro X pureLiking conflictsWithEnds determinedByEnds h j x a
  exact ⟨h x a,j x a⟩

/- 第 119–122 页。两种心境都能被审美地判为崇高，一者因激情
   阻碍审思而不获理性赞同，另一者坚定遵循准则并获赞同。 -/
theorem enthusiasmAndConstancy {sublime reflective approvedByReason : W → Prop}
    {ardent calm : W} (first : sublime ardent) (second : sublime calm)
    (blind : ¬ reflective ardent) (needed : ∀ w, approvedByReason w → reflective w)
    (yes : approvedByReason calm) :
    ¬ KrV.Settled (fun u v => sublime u ↔ sublime v) approvedByReason ∧
    ¬ (∀ w, sublime w → approvedByReason w) := by
  have no : ¬ approvedByReason ardent := fun h => blind (needed _ h)
  exact ⟨KrV.separates (u := calm) (v := ardent)
    ⟨fun _ => first,fun _ => second⟩ yes no,fun h => no (h _ first)⟩

/-- AA V 274. If abstraction from sensible presentation gives a negative presentation of
infinity and that expands the mind, both consequences follow from this abstraction. -/
theorem negativePresentationOfInfinity :
    ∀ (sensibleRemoved negativePresentation enlargesMind : Prop), (sensibleRemoved →
      negativePresentation) → (negativePresentation → enlargesMind) → sensibleRemoved →
      negativePresentation ∧ enlargesMind := by
  intro sensibleRemoved negativePresentation enlargesMind h j a
  exact ⟨h a,j (h a)⟩

/-- AA V 277–278. If empirical laws do not prescribe how to judge and justifying a demand
unaided requires such prescription, these laws alone cannot justify the demand. -/
theorem empiricalAccount :
    ∀ (X : Type) (empiricalLaw prescribesJudgment justifiesDemand : X → Prop), (∀ (x : X),
      (empiricalLaw x) → ¬prescribesJudgment x) → (∀ (x : X), (justifiesDemand x) →
      (prescribesJudgment x)) → ∀ (x : X), (empiricalLaw x) → ¬justifiesDemand x := by
  intro X empiricalLaw prescribesJudgment justifiesDemand h j x a c
  exact h x a (j x c)

/-- AA V 279–280. If a relation underlying the will is purposive a priori and this justifies
the claim, the given relation has both consequences. -/
theorem expositionAsDeduction :
    ∀ (relationUnderliesWill purposiveAPriori claimJustified : Prop), (relationUnderliesWill →
      purposiveAPriori) → (purposiveAPriori → claimJustified) → relationUnderliesWill →
      purposiveAPriori ∧ claimJustified := by
  intro relationUnderliesWill purposiveAPriori claimJustified h j a
  exact ⟨h a,j (h a)⟩

/-- AA V 279–280. Given the division into taste and sublimity and a completed deduction of the
latter, Kant’s division of tasks leaves the deduction of taste outstanding. -/
theorem remainingDeduction :
    ∀ (onlyTasteAndSublime sublimeAlreadyJustified tasteRemains : Prop), (onlyTasteAndSublime →
      sublimeAlreadyJustified → tasteRemains) → onlyTasteAndSublime → sublimeAlreadyJustified →
      sublimeAlreadyJustified ∧ tasteRemains := by
  intro onlyTasteAndSublime sublimeAlreadyJustified tasteRemains h a b
  exact ⟨b,h a b⟩

end PhilosophyLean.KantCritiques.KU.Exposition

namespace PhilosophyLean.KantCritiques.KU.SelfJudgment

variable {A C X W F P : Type}

/- §32，AA V 282–283。青年诗人为求赞许可以随众表态，练习之后亲自改判。
前人还可以示范如何着手。这里把先后情形排在一起，检查公开表态能否
辨别内心的判断。研习范例的作用另见 RevisitKant.studyAndReconsider。 -/
theorem youngPoet :
    ∃ (own report audience : Nat → Bool),
      (own 0 = own 1 ∧ report 0 ≠ report 1) ∧
      (report 1 = audience 1 ∧ report 1 ≠ own 1) ∧
      (own 2 ≠ own 1 ∧ report 2 = own 2) ∧
      ¬ KrV.Settled (fun u v => report u = report v ∧ audience u = audience v)
        (fun w => own w = true) := by
  let own := fun n : Nat => decide (n < 2)
  let report := fun n : Nat => decide (n = 0)
  refine ⟨own,report,fun _ => false,⟨rfl,by decide⟩,⟨rfl,by decide⟩,
    ⟨by decide,rfl⟩,?_⟩
  exact KrV.separates (u := 1) (v := 2) ⟨rfl,rfl⟩ rfl Bool.noConfusion

/-- AA V 282–284. If compelling inner approval by praise would override the judge’s taste and
that is impossible, even the given hundred voices cannot compel it. -/
theorem hundredPraises :
    ∀ (compelsInnerApproval overridesOwnTaste hundredVoicesPraise : Prop), (compelsInnerApproval →
      overridesOwnTaste) → (¬overridesOwnTaste) → hundredVoicesPraise → hundredVoicesPraise ∧
      ¬compelsInnerApproval := by
  intro compelsInnerApproval overridesOwnTaste hundredVoicesPraise h n c
  exact ⟨c,fun a => n (h a)⟩

/-- AA V 289–291. Given a warranted general demand, if an error of subsumption does not impugn
the principle, an erroneous application leaves that warrant and principle intact. -/
theorem fallibilityOfApplication :
    ∀ (mistakenApplication impugnsPrinciple legitimateDemand : Prop), (mistakenApplication →
      ¬impugnsPrinciple) → mistakenApplication → legitimateDemand → legitimateDemand ∧
      ¬impugnsPrinciple := by
  intro mistakenApplication impugnsPrinciple legitimateDemand h a c
  exact ⟨c,h a⟩

/-- AA V 291–293. If receiving the sensation requires a sense of smell and those lacking it
cannot meet that requirement, they cannot receive it. -/
theorem senseOfSmell :
    ∀ (X : Type) (senseOfSmell receivesScent lacksSmell : X → Prop), (∀ (x : X), (receivesScent x)
      → (senseOfSmell x)) → (∀ (x : X), (lacksSmell x) → ¬senseOfSmell x) → ∀ (x : X), (lacksSmell
      x) → ¬receivesScent x := by
  intro X senseOfSmell receivesScent lacksSmell h j x c b
  exact j x c (h x b)

/-- AA V 293–295. If enlarged thought requires taking others’ standpoints and this requires
abstraction from contingent private limits, it calls for both. -/
theorem enlargedThinking :
    ∀ (X : Type) (enlargedThought adoptsOthersStandpoints abstractsPrivateLimits : X → Prop), (∀
      (x : X), (enlargedThought x) → (adoptsOthersStandpoints x)) → (∀ (x : X),
      (adoptsOthersStandpoints x) → (abstractsPrivateLimits x)) → ∀ (x : X), (enlargedThought x) →
      (adoptsOthersStandpoints x) ∧ (abstractsPrivateLimits x) := by
  intro X enlargedThought adoptsOthersStandpoints abstractsPrivateLimits h j x a
  exact ⟨h x a,j x (h x a)⟩

/-- AA V 293–295. If all relevant possible judgments enter the comparison and there are such
judgments, some possible judgment enters it. -/
theorem possibleJudgments :
    ∀ (J : Type) (possible considers : J → Prop), (∀ (j : J), (possible j) → (considers j)) → (∃
      (j : J), (possible j)) → (∃ (j : J), (possible j) ∧ (considers j)) := by
  intro J possible considers h giv
  obtain ⟨j,p⟩ := giv
  exact ⟨j,p,h j p⟩

end PhilosophyLean.KantCritiques.KU.SelfJudgment

namespace PhilosophyLean.KantCritiques.KU.Interest

variable {A X C W : Type}

/-- AA V 296–302. Where solitary love of natural beauty entails wanting its object to exist
and the two indicate direct interest, both the wish and the interest follow. -/
theorem interestInExistence :
    ∀ (X : Type) (naturalBeautyLoved wantsItsExistence immediateInterest : X → Prop), (∀ (x : X),
      (naturalBeautyLoved x) → (wantsItsExistence x)) → (∀ (x : X), (naturalBeautyLoved x) →
      (wantsItsExistence x) → (immediateInterest x)) → ∀ (x : X), (naturalBeautyLoved x) →
      (wantsItsExistence x) ∧ (immediateInterest x) := by
  intro X naturalBeautyLoved wantsItsExistence immediateInterest h j x a
  exact ⟨h x a,j x a (h x a)⟩

/-- AA V 296–302. If direct interest in natural beauty requires belief in natural origin and
discovering the deception removes that belief, discovery removes this interest. -/
theorem discoveryOfArtifice :
    ∀ (immediateNaturalInterest believedNatural deceptionDiscovered : Prop),
      (immediateNaturalInterest → believedNatural) → (deceptionDiscovered → ¬believedNatural) →
      deceptionDiscovered → ¬immediateNaturalInterest := by
  intro immediateNaturalInterest believedNatural deceptionDiscovered h j c a
  exact j c (h a)

/-- AA V 296–302. Given Kant’s criterion, habitual interest willingly joined to the
contemplation of nature indicates a disposition favourable to moral feeling. -/
theorem favourableDisposition :
    ∀ (X : Type) (habitualInterest willinglyJoinedToContemplation indicatesFavourableDisposition : X →
      Prop), (∀ (x : X), (habitualInterest x) → (willinglyJoinedToContemplation x) →
      (indicatesFavourableDisposition x)) → ∀ (x : X), (habitualInterest x) ∧
      (willinglyJoinedToContemplation x) → (indicatesFavourableDisposition x) := by
  intro X habitualInterest willinglyJoinedToContemplation indicatesFavourableDisposition h x p
  exact h x p.1 p.2

/-- AA V 296–302. If direct interest gives reason to presume a good moral predisposition, that
interest in natural beauty supplies such a reason in the case at hand. -/
theorem groundsForPresumption :
    ∀ (directInterest reasonToPresumeDisposition natureInView : Prop), (directInterest →
      reasonToPresumeDisposition) → directInterest → natureInView → natureInView ∧
      reasonToPresumeDisposition := by
  intro directInterest reasonToPresumeDisposition natureInView h a c
  exact ⟨c,h a⟩

/-- AA V 303–304, 310–311. Given that Camper knows what the best shoe is like and cannot make
one, the implication from his knowledge to his ability fails. -/
theorem campersShoe :
    ∀ (knowsIdealShoe canMakeShoe : Prop), knowsIdealShoe → (¬canMakeShoe) → ¬(knowsIdealShoe →
      canMakeShoe) := by
  intro knowsIdealShoe canMakeShoe a n h
  exact n (h a)

/-- AA V 303–304, 310–311. If each fine work requires some teachable skill and there is a fine
work, a teachable skill is required by some fine work. -/
theorem teachableElements :
    ∀ (W S : Type) (fine : W → Prop) (requires : W → S → Prop) (teachable : S → Prop), (∀ (w : W),
      (fine w) → (∃ (s : S), (requires w s) ∧ (teachable s))) → (∃ (w : W), (fine w)) → (∃ (s :
      S), (teachable s) ∧ (∃ (w : W), (fine w) ∧ (requires w s))) := by
  intro W S fine requires teachable h giv
  obtain ⟨w,b⟩ := giv
  obtain ⟨s,r,t⟩ := h w b
  exact ⟨s,t,w,b,r⟩

end PhilosophyLean.KantCritiques.KU.Interest

namespace PhilosophyLean.KantCritiques.KrV.Analogies1781

open APath1781 Principles1781

/-- AA IV 121–122. The relation concerns the existence of appearances in one time. The formula
expresses the range of the first edition’s principle. The variable r ranges over rules for
such temporal relations. -/
theorem existenceInOneTime :
    ∀ (X R : Type) (appearance : X → Prop) (underRule : R → X → X → Prop), (∀ (x y : X),
      (appearance x) → (appearance y) → (∃ (r : R), (underRule r x y))) → ¬(∃ (x y : X),
      (appearance x) ∧ (appearance y) ∧ (∀ (r : R), ¬underRule r x y)) := by
  intro X R appearance underRule all h
  obtain ⟨x,y,hx,hy,n⟩ := h
  obtain ⟨r,p⟩ := all x y hx hy
  exact n r p

/-- AA IV 122–123, III 159–160. The premise about what has been found supplies the second
perception. The rule specifies how its existence is related to the given perception. -/
theorem relationInExperience :
    ∀ (P : Type) (given : P → Prop) (found required : P → P → Prop), (∀ (p : P), (given p) → (∃ (q
      : P), (found p q))) → (∀ (p q : P), (given p) → (found p q) → (required p q)) → (∀ (p : P),
      (given p) → (∃ (q : P), (found p q) ∧ (required p q))) := by
  intro P given found required actual rule p h
  obtain ⟨q,e⟩ := actual p h
  exact ⟨q,e,rule p q h e⟩

/-- AA IV 121–122, III 159. Kant states the rule requirement as the law of the synthetic unity
of perceptions in time. This reading takes that link as a premise. It tracks the scope of the
requirement, leaving the content of the three Analogies to their respective arguments. -/
theorem rulesOfTimeDetermination :
    ∀ (M D R : Type) (oneCognition unifiedInTime : M → Prop) (determination : M → D → Prop)
      (general : R → Prop) (governs : R → D → Prop), (∀ (m : M), (oneCognition m) → (unifiedInTime
      m)) → (∀ (m : M), (unifiedInTime m) → (∀ (d : D), (determination m d) → (∃ (r : R), (general
      r) ∧ (governs r d)))) → (∀ (d : D), (∃ (m : M), (oneCognition m) ∧ (determination m d)) → (∃
      (r : R), (general r) ∧ (governs r d))) := by
  intro M D R oneCognition unifiedInTime determination general governs unity law d presented
  obtain ⟨m,h,atTime⟩ := presented
  exact law m (unity m h) d atTime

/- A178–179。月光例的“约”不能靠先天法则去掉。作可加的有限构造，
   可由份数和单位确定总读数；给定正单位，还能从总读数反求份数。
   单位本身与读数是否合用另属经验。 -/
theorem repeatedIllumination {unitSize : Nat} (pos : 0 < unitSize) (m n : Nat) :
    SumOfParts (fun _ => unitSize) m = SumOfParts (fun _ => unitSize) n ↔ m = n := by
  rw [equalParts,equalParts]
  exact ⟨Nat.mul_right_cancel pos,fun h => h ▸ rfl⟩

/-- AA IV 123, III 160–161. Taking d equal to k times c illustrates construction in the
Academy reading. Setting c equal to b gives a continued proportion, one way to interpret the
earlier wording about constructing a third term. -/
theorem constructedProportional :
    ∀ (a k c : Nat), 0 < a → 0 < k → 0 < c → (let b : Nat := a * k; ∃ (d : Nat), 0 < d ∧ a * d = b
      * c ∧ (∀ (e : Nat), a * e = b * c → e = d)) := by
  intro a k c pa pk pc
  have eq : a * (k * c) = (a * k) * c := (Nat.mul_assoc _ _ _).symm
  exact ⟨k*c,Nat.mul_pos pk pc,eq,fun _ h => Nat.mul_left_cancel pa (h.trans eq.symm)⟩


/-- AA IV 123, III 160–161. Equality here compares qualitative relations. Classical logic is
used to pass from the failure of universal exclusion to existence among what is observed.
Which items are observed is supplied independently. -/
theorem markOfTheFourth :
    ∀ (X R : Type) (relation : X → X → R) (observed : X → Prop) (a b c : X), (∃ (d : X), (observed
      d) ∧ (relation c d) = (relation a b)) ↔ ¬(∀ (d : X), (observed d) → (relation c d) ≠
      (relation a b)) := by
  intro X R relation observed a b c
  constructor
  · rintro ⟨d,o,e⟩ h
    exact h d o e
  · intro h
    exact Classical.byContradiction (fun missing => h (fun d o e => missing ⟨d,o,e⟩))

/- A180–181。将“毋宁是把图式作为限制条件置于范畴之旁”落实成
   两个要求。只有合乎时间条件的实例才获准，非时间性的共同机能
   若已蕴涵此条件，才可在这批实例上单独使用。 -/
theorem schemaAsRestriction {X : Type} (function time : X → Prop) :
    (∀ x, function x ↔ (function x ∧ time x)) ↔
    (∀ x, function x → time x) :=
  ⟨fun h x f => ((h x).mp f).2,fun h x => ⟨fun f => ⟨f,h x f⟩,And.left⟩⟩


/-- AA IV 124–125, III 162. The two requirements are premises from the First Analogy. The
conclusion keeps the same substratum throughout the times relevant to a given determination. -/
theorem substratumInAppearance :
    ∀ (D S T : Type) (empirical : D → Prop) (through : D → S → Prop) (present : T → S → Prop), (∀
      (d : D), (empirical d) → (∃ (s : S), (through d s))) → (∀ (d : D) (s : S), (through d s) →
      (∀ (t : T), (present t s))) → (∀ (d : D), (empirical d) → (∃ (s : S), (through d s) ∧ (∀ (t
      : T), (present t s)))) := by
  intro D S T empirical through present base lasts d h
  obtain ⟨s,b⟩ := base d h
  exact ⟨s,b,lasts d s b⟩

/- AA IV 125。若两套自然数刻度都表示同一先后关系，先后与同刻的判断均相同。 -/
theorem relativeSeries {X : Type} (before : X → X → Prop)
    (p q : X → Nat)
    (fp : ∀ x y, before x y ↔ p x < p y)
    (fq : ∀ x y, before x y ↔ q x < q y) :
    ∀ x y, (p x < p y ↔ q x < q y) ∧ (p x = p y ↔ q x = q y) := by
  have same : ∀ x y, p x < p y ↔ q x < q y :=
    fun x y => (fp x y).symm.trans (fq x y)
  have equal : ∀ (r s : X → Nat), (∀ x y, r x < r y ↔ s x < s y) →
      ∀ x y, r x = r y → s x = s y := by
    intro r s f x y h
    apply Nat.le_antisymm
    · exact Nat.le_of_not_lt (fun a => Nat.lt_irrefl _ (h ▸ (f y x).mpr a : r y < r y))
    · exact Nat.le_of_not_lt (fun a => Nat.lt_irrefl _ (h ▸ (f x y).mpr a : r y < r y))
  exact fun x y => ⟨same x y,equal _ _ same x y,equal _ _ (fun i j => (same i j).symm) x y⟩

/-- AA IV 124–125, III 162. The fixed scale and the measurement of duration by endpoint
differences belong to this calculation. Existence throughout both intervals is predicated of
one thing. -/
theorem durationAcrossParts :
    ∀ (S : Type) (present : Nat → S → Prop) (s : S) (i j k : Nat), i ≤ j → j ≤ k → (∀ (t : Nat), i
      ≤ t → t ≤ j → (present t s)) → (∀ (t : Nat), j ≤ t → t ≤ k → (present t s)) → (∀ (t : Nat),
      i ≤ t → t ≤ k → (present t s)) ∧ k - i = (j - i) + (k - j) := by
  intro S present s i j k ij jk first second
  constructor
  · intro t it tk
    exact (Nat.le_total t j).elim (first t it) (fun jt => second t jt tk)
  · omega

/-- AA IV 124–126. The naming condition is used in both directions. The existential claim
about each appearance and its determinations remains on both sides of the equivalence. -/
theorem substanceInEachAppearance :
    ∀ (A S : Type) (inAppearance named : A → S → Prop) (persists : S → Prop) (bears : A → S →
      Prop), (∀ (a : A) (s : S), (named a s) ↔ (inAppearance a s) ∧ (persists s)) → ((∀ (a : A), ∃
      (s : S), (named a s) ∧ (bears a s)) ↔ (∀ (a : A), ∃ (s : S), (inAppearance a s) ∧ (persists
      s) ∧ (bears a s))) := by
  intro A S inAppearance named persists bears meaning
  constructor
  · intro h a
    obtain ⟨s,n,b⟩ := h a
    exact ⟨s,((meaning a s).mp n).1,((meaning a s).mp n).2,b⟩
  · intro h a
    obtain ⟨s,i,p,b⟩ := h a
    exact ⟨s,(meaning a s).mpr ⟨i,p⟩,b⟩

/- AA IV 128。Lasts 表示在各时刻都在场。以下的有限表与离去条件是补充假定。 -/
def Lasts {S : Type} (p : Nat → S → Prop) (s : S) := ∀ t, p t s

theorem finiteAlternatives {S : Type} (p : Nat → S → Prop)
    (noReturn : ∀ s i j, i ≤ j → ¬ p i s → ¬ p j s)
    (either : ∀ s, Lasts p s ∨ ∃ i, ¬ p i s)
    (candidates : List S) :
    (∃ s, s ∈ candidates ∧ Lasts p s) ∨
      ∃ n, ∀ t, n ≤ t → ∀ s, s ∈ candidates → ¬ p t s := by
  induction candidates with
  | nil =>
    right
    exact ⟨0,fun _ _ _ h => by cases h⟩
  | cons x xs ih =>
    cases either x with
    | inl yes => exact Or.inl ⟨x,List.Mem.head _,yes⟩
    | inr no =>
      obtain ⟨i,miss⟩ := no
      cases ih with
      | inl old =>
        obtain ⟨s,mem,h⟩ := old
        exact Or.inl ⟨s,List.Mem.tail _ mem,h⟩
      | inr bound =>
        obtain ⟨n,h⟩ := bound
        refine Or.inr ⟨max i n,?_⟩
        intro t ge s mem
        cases mem with
        | head => exact noReturn _ _ _ (Nat.le_trans (Nat.le_max_left i n) ge) miss
        | tail _ ht => exact h t (Nat.le_trans (Nat.le_max_right i n) ge) s ht

theorem anchorWithFiniteCandidates {S : Type} (p : Nat → S → Prop)
    (base : List S) (start : ∀ x, p 0 x → x ∈ base)
    (joint : ∀ t, JointAnchor p 0 t)
    (interval : ∀ s i j, p 0 s → i ≤ j → p j s → p i s)
    (either : ∀ s, Lasts p s ∨ ∃ i, ¬ p i s) :
    ∃ s, Lasts p s := by
  let q := fun t s => p 0 s ∧ p t s
  have closed : ∀ s i j, i ≤ j → ¬ q i s → ¬ q j s :=
    fun s i j le no yes => no ⟨yes.1,interval s i j yes.1 le yes.2⟩
  have split : ∀ s, Lasts q s ∨ ∃ i, ¬ q i s := by
    intro s
    exact (either s).elim (fun h => Or.inl (fun t => ⟨h 0,h t⟩))
      (fun ⟨i,h⟩ => Or.inr ⟨i,fun a => h a.2⟩)
  cases finiteAlternatives q closed split base with
  | inl ok =>
    obtain ⟨s,_,yes⟩ := ok
    exact ⟨s,fun t => (yes t).2⟩
  | inr bad =>
    obtain ⟨i,no⟩ := bad
    obtain ⟨s,h,k⟩ := joint i
    exact False.elim (no i (Nat.le_refl _) s (start s h) ⟨h,k⟩)

/-- AA IV 126–127, 138. Both sides of the comparison include the chosen time. The order of the
indices is used only to place every index in at least one of the two ranges. -/
theorem pastAndFuture :
    ∀ (S : Type) (p : Nat → S → Prop) (s : S) (now : Nat), (Lasts p s) ↔ (∀ (t : Nat), t ≤ now →
      (p t s)) ∧ (∀ (t : Nat), now ≤ t → (p t s)) := by
  intro S p s now
  constructor
  · intro h
    exact ⟨fun t _ => h t,fun t _ => h t⟩
  · intro h t
    exact (Nat.le_total t now).elim (h.1 t) (h.2 t)

/-- AA III 162. Writing quantum as a function of the substratum alone makes explicit a
condition under which identity carries over to quantity. The proof uses this representation as
an assumption. -/
theorem quantumOfTheSameSubstance :
    ∀ (T S Q : Type) (substratum : T → S) (quantum : S → Q), (∀ (i j : T), (substratum i) =
      (substratum j)) → (∀ (i j : T), (quantum ((substratum i))) = (quantum ((substratum j)))) := by
  intro T S Q substratum quantum same i j
  exact congrArg quantum (same i j)

/- 固定有限清单，给各项可加的量。若同一项的量也保持，就得到
   总量相等。清单的大小、共同测量单位和逐项稳定都是试算的条件。 -/
theorem quantifiedIdentity {S : Type} (who : Nat → Nat → S)
    (amount : Nat → S → Nat) (i j : Nat)
    (same : ∀ k, who i k = who j k)
    (stable : ∀ x, amount i x = amount j x) (n : Nat) :
    SumOfParts (fun k => amount i (who i k)) n =
    SumOfParts (fun k => amount j (who j k)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [SumOfParts,SumOfParts,ih,same n,stable]

/- A185。计入一项额外输入。若木、灰、烟足以列尽收支，差量公式
   正好等价于没有额外输入。假设木重至少等于灰重，避免自然数截断。 -/
theorem smokeBalance (wood ash smoke extra : Nat) (le : ash ≤ wood)
    (balance : wood + extra = ash + smoke) :
    wood - ash = smoke ↔ extra = 0 := by
  constructor
  · intro eq
    have h : wood + extra = wood + 0 :=
      balance.trans ((congrArg (ash + ·) eq.symm).trans (Nat.add_sub_of_le le))
    exact Nat.add_left_cancel h
  · intro h
    rw [h,Nat.add_zero] at balance
    rw [balance,Nat.add_sub_cancel_left]

/-- AA IV 127, III 167. The determination is predicated of the substance at a time. Kant’s
example is motion as an accident of matter. -/
theorem inherenceInSubstance :
    ∀ (T S D : Type) (present : T → S → Prop) (has : T → S → D → Prop), (∀ (t : T) (s : S) (d :
      D), (has t s d) → (present t s)) → (∀ (t : T) (s : S), ¬present t s → ¬(∃ (d : D), (has t s
      d))) := by
  intro T S D present has requires t s absent given
  obtain ⟨d,h⟩ := given
  exact absent (requires t s d h)

/-- AA IV 127, III 167. Both states are supplied for the same object. The change concerns the
determination which begins to hold. -/
theorem successiveStates :
    ∀ (T S D : Type) (earlier : T → T → Prop) (state : S → T → D) (holds : D → Prop) (s : S) (a b
      : T), (earlier a b) → ¬(holds ((state s a))) → (holds ((state s b))) → (earlier a b) ∧
      (state s a) ≠ (state s b) := by
  intro T S D earlier state holds s a b ab n p
  exact ⟨ab,fun eq => n (eq.symm ▸ p)⟩

/-- AA IV 127–128. The premise already identifies what begins as a determination of the
persisting bearer. That bearer witnesses both presence at the two times and the onset of the
determination. -/
theorem datedBeginning :
    ∀ (T S D : Type) (earlier : T → T → Prop) (present : T → S → Prop) (has : T → S → D → Prop) (s
      : S) (d : D) (a b : T), (∀ (t : T), (present t s)) → (earlier a b) → ¬has a s d → (has b s
      d) → (earlier a b) ∧ (JointAnchor present a b) ∧ (∃ (x : S), (present a x) ∧ (present b x) ∧
      ¬has a x d ∧ (has b x d)) := by
  intro T S D earlier present has s d a b lasts ab no yes
  exact ⟨ab,⟨s,lasts a,lasts b⟩,s,lasts a,lasts b,no,yes⟩

/- AA IV 129–131。只用房屋和船例中都许可正向把握这一点加工记录。 -/
theorem onePassCannotDecide :
    ∃ order : Bool → Bool → Bool → Prop,
      (∀ w, order w false true) ∧
      ∀ {D : Type} (detail : Bool → D),
        (∀ v w, (order v false true ↔ order w false true) → detail v = detail w) →
        ¬ FormCriterion detail (fun w => ¬ order w true false) := by
  obtain ⟨o,all,_,_,openQ⟩ := Sequences.houseAndDownstreamShip
  refine ⟨o,all,?_⟩
  intro D detail same rule
  exact openQ (fun x y eq => (formCriterionIff _ _).mp rule x y (same x y eq))

/- AA IV 131–132, 134。在本例成立且保证事件发生的前项标志。
   在重构中，标志允许取先行描述上的任一谓词。 -/
def HasGround {W K : Type} (prior : W → K) (happens : W → Prop) (x : W) :=
  ∃ mark : K → Prop, mark (prior x) ∧ ∀ v, mark (prior v) → happens v

theorem sufficientAt {W K : Type} (prior : W → K) (happens : W → Prop) (x : W) :
    HasGround prior happens x ↔ ∀ v, prior x = prior v → happens v := by
  constructor
  · intro ⟨mark,here,law⟩ v eq
    exact law v (eq ▸ here)
  · intro law
    exact ⟨fun k => prior x = k,rfl,law⟩

/- A194、198。事件指向某一条件，不必反推出哪个具体先行者。
   当每个发生者都有如此一个充分条件时，可以合成一条判准。它
   不必是有限描述、可发现的自然律，亦未指定何种先行描述合用。 -/
theorem allEventsRule {W K : Type} (prior : W → K) (event : W → Prop) :
    (∀ x, event x → HasGround prior event x) ↔ FormCriterion prior event := by
  refine Iff.trans ?_ (formCriterionIff prior event).symm
  exact ⟨fun h x y e occurs => (sufficientAt _ _ _).mp (h x occurs) y e,
    fun h x occurs => (sufficientAt _ _ _).mpr (fun y eq => h x y eq occurs)⟩

/-- AA IV 133–136. The first consequence uses asymmetry. The second uses the sufficient mark
of the given antecedent. Necessity here is represented by quantification over cases with that
description. -/
theorem fixedSequenceAndCondition :
    ∀ (W K E : Type) (prior : W → K) (event : W → Prop) (earlier : E → E → Prop) (a b : E) (x :
      W), (∀ (i j : E), (earlier i j) → ¬earlier j i) → (earlier a b) → (HasGround prior event x)
      → ¬earlier b a ∧ (∀ (y : W), (prior x) = (prior y) → (event y)) := by
  intro W K E prior event earlier a b x asym ab ground
  exact ⟨asym a b ab,(sufficientAt _ _ _).mp ground⟩

/- A194–195、198–200。先行条件可分辨得更细时，旧充分条件仍适用。
   对某个具体后果，要从粗描述恢复一项充分条件，就须所有保留
   粗描述的续展都落在这个后果上。此处不预先把细描述当作原因。 -/
theorem refinePrior {W K L : Type} (fine : W → L) (forget : L → K)
    (p : W → Prop) (x : W)
    (coarse : HasGround (fun w => forget (fine w)) p x) :
    HasGround fine p x := by
  obtain ⟨test,h,law⟩ := coarse
  exact ⟨fun a => test (forget a),h,law⟩

/-- AA IV 133–136. We take a determining condition supplied for an occurrence and use its
presence in the antecedent as the mark. The premise is existential and gives no procedure for
identifying the condition from the later perception. -/
theorem conditionIndicatedByEvent :
    ∀ (W K C : Type) (prior : W → K) (event : W → Prop) (present : C → K → Prop) (determines : C →
      Prop), (∀ (x : W), (event x) → (∃ (c : C), (determines c) ∧ (present c ((prior x))))) → (∀
      (c : C), (determines c) → (∀ (y : W), (present c ((prior y))) → (event y))) → (∀ (x : W),
      (event x) → (HasGround prior event x)) := by
  intro W K C prior event present determines points law x occurs
  obtain ⟨c,d,p⟩ := points x occurs
  exact ⟨present c,p,law c d⟩

/-- AA IV 132. The range is restricted to the causal rule under discussion. Prior use and the
role of the rule in constituting experience are distinct premises. Temporal priority of use
alone would not establish a priori grounding. -/
theorem useBeforeClarification :
    ∀ (R E : Type) (clear : R → Prop) (used unifies : R → E → Prop), (∀ (r : R), (clear r) → (∃ (e
      : E), (used r e))) → (∀ (r : R) (e : E), (used r e) → (unifies r e)) → (∀ (r : R), (clear r)
      → (∃ (e : E), (used r e) ∧ (unifies r e))) := by
  intro R E clear used unifies prior grounds r h
  obtain ⟨e,a⟩ := prior r h
  exact ⟨e,a,grounds r e a⟩

/- A197。再加一项表象，若所据的仍是原来的主观记录，无法决定
   一对原先不可区分的情形。此处用任意有限次处理重述，若另有
   独立客观根据进入则不再适用。 -/
theorem furtherRepresentations {W E : Type} {p : W → Prop} (initial : W → E)
    (gap : ¬ FormCriterion initial p) (n : Nat) (next : Nat → E → E) :
    ∃ record : Nat → W → E, (∀ w, record 0 w = initial w) ∧
      (∀ i w, record (i+1) w = next i (record i w)) ∧
      ¬ FormCriterion (record n) p := by
  let r : Nat → W → E := Nat.rec initial (fun i prev w => next i (prev w))
  refine ⟨r,fun _ => rfl,fun _ _ => rfl,?_⟩
  have invariant : ∀ i, ¬ FormCriterion (r i) p := by
    intro i
    induction i with
    | zero => exact gap
    | succ i ih =>
      intro test
      exact ih ((formCriterionIff _ _).mpr (fun x y e =>
        (formCriterionIff _ _).mp test x y (congrArg (next i) e)))
  exact invariant n

/- AA IV 133–136。逐项相等的证明把每一步后继的单值性列为额外条件。 -/
theorem determinedSeries {State : Type} (step : State → State → Prop)
    (fixed : ∀ x a b, step x a → step x b → a = b)
    (p q : Nat → State) (hp : ∀ i, step (p i) (p (i+1)))
    (hq : ∀ i, step (q i) (q (i+1))) (same : p 0 = q 0) :
    ∀ i, p i = q i := by
  intro i
  induction i with
  | zero => exact same
  | succ i h =>
    have edge : step (q i) (p (i+1)) := h ▸ hp i
    exact fixed _ _ _ edge (hq i)

/-- A202–204, B247–249, AA IV 136 and III 176. Kant starts with a smooth cushion, then sets
down the ball. In the second sequence a hollow is already there. What fails to follow is the
arrival of a lead ball. The second premise about a sequence is taken from the text, and
concerns what follows the earlier state. -/
theorem cushionSequence :
    ∀ (H T : Type) (earlier : T → T → Prop) (smooth hollow setDown : H → T → Prop) (ballFollows :
      H → T → Prop), (∀ (h : H) (t : T), (smooth h t) → ¬hollow h t) → (∀ (h : H) (a b : T),
      (earlier a b) → (smooth h a) → (setDown h b) → (hollow h b)) → (∃ (h : H) (a b : T),
      (earlier a b) ∧ (smooth h a) ∧ (setDown h b)) → (∃ (k : H) (s : T), (hollow k s) ∧
      ¬ballFollows k s) → (∃ (h : H) (a b : T), (earlier a b) ∧ ¬hollow h a ∧ (setDown h b) ∧
      (hollow h b)) ∧ ¬(∀ (k : H) (s : T), (hollow k s) → (ballFollows k s)) := by
  intro H T earlier smooth hollow setDown ballFollows flat effect placed other
  obtain ⟨h,a,b,ab,before,now⟩ := placed
  obtain ⟨k,t,mark,missing⟩ := other
  exact ⟨⟨h,a,b,ab,flat h a before,now,effect h a b ab before now⟩,
    fun all => missing (all k t mark)⟩

/-- A203, B248–249, AA III 176. In the glass example the water is level in the larger vessel.
When scooped into the glass its surface is concave. The times of the glass acting and its
immediate effect can coincide while there is a change from the former level surface. -/
theorem waterInGlass :
    ∀ (T : Type) (earlier : T → T → Prop) (level scooping concave : T → Prop) (direct : T → T →
      Prop) (a b : T), (earlier a b) → (level a) → (∀ (t : T), (level t) → ¬concave t) → (scooping
      b) → (∀ (t : T), (scooping t) → (concave t) ∧ (direct t t)) → (∀ (t : T), ¬earlier t t) →
      ((earlier a b) ∧ ¬concave a ∧ (concave b)) ∧ ¬(∀ (s t : T), (direct s t) → (earlier s t)) := by
  intro T earlier level scooping concave direct a b ab start flat take law irreflexive
  obtain ⟨now,same⟩ := law b take
  exact ⟨⟨ab,flat a start,now⟩,fun h => irreflexive b (h b b same)⟩

/- A189 的承诺到 A204–206 才兑现。若辨明了一个作用的最后主体，
   且主体若有本身的生灭必另有一项作用作其根据，那么这最后主体
   无此生灭。把“最后”限于针对该主体本身是否开始或终结的追问，
   不要求时间中有绝对的第一事件。 -/
def SubjectOf {S E : Type} (acts : S → E → Prop) (x : S) := ∃ e, acts x e

def Underlies {S E : Type} (acts : S → E → Prop) (altered : E → S → Prop)
    (x y : S) := ∃ e, acts y e ∧ altered e x

theorem ultimateSubject {S E T : Type} (acts : S → E → Prop)
    (altered : E → S → Prop) (present : S → T → Prop)
    (further : ∀ x i j, SubjectOf acts x → present x i → ¬ present x j →
      ∃ y, Underlies acts altered x y)
    (x : S) (active : SubjectOf acts x) (here : ∃ t, present x t)
    (last : ∀ y, ¬ Underlies acts altered x y)
    (dec : ∀ t, present x t ∨ ¬ present x t) :
    ∀ t, present x t := by
  obtain ⟨i,yes⟩ := here
  intro t
  cases dec t with
  | inl h => exact h
  | inr no =>
    obtain ⟨y,why⟩ := further x i t active yes no
    exact False.elim (last y why)

/-- AA IV 137–138. Kant proposes action as a sufficient empirical criterion. The premise
concerns the ultimate subject of change. -/
theorem actionAsAnEmpiricalCriterion :
    ∀ (X : Type) (ultimateSubjectOfAction persists substrate substance : X → Prop), (∀ (x : X),
      (ultimateSubjectOfAction x) → (persists x)) → (∀ (x : X), (ultimateSubjectOfAction x) →
      (substrate x)) → (∀ (x : X), (persists x) ∧ (substrate x) → (substance x)) → ∀ (x : X),
      (ultimateSubjectOfAction x) → (persists x) ∧ (substance x) := by
  intro X ultimateSubjectOfAction persists substrate substance p s criterion x a
  exact ⟨p x a,criterion x ⟨p x a,s x a⟩⟩

/-- AA IV 126–127, 138. The exclusion is about the beginning of a substance as an event among
appearances. Kant distinguishes this from considering things in themselves as dependent for
their existence on an external cause. -/
theorem beginningOfSubstance :
    ∀ (T S : Type) (earlier : T → T → Prop) (present : T → S → Prop) (substance : S → Prop), (∀ (s
      : S), (substance s) → (∀ (t : T), (present t s))) → ¬(∃ (s : S) (a b : T), (substance s) ∧
      (earlier a b) ∧ ¬present a s ∧ (present b s)) := by
  intro T S earlier present substance lasts h
  obtain ⟨s,a,b,hs,_,n,_⟩ := h
  exact n (lasts s hs a)

/-- AA IV 139. Kant is considering the state of motion. The formula does not treat every
change of position as a change of that state. -/
theorem uniformityOfTheStateOfMotion :
    ∀ (X : Type) (uniformMotion accelerates slowsDown stateChanges : X → Prop), (∀ (x : X),
      (uniformMotion x) → ¬stateChanges x) → (∀ (x : X), (accelerates x) ∨ (slowsDown x) →
      (stateChanges x)) → ∀ (x : X), (accelerates x) ∨ (slowsDown x) → (stateChanges x) ∧
      ¬uniformMotion x := by
  intro X uniformMotion accelerates slowsDown stateChanges uniform change x h
  have z := change x h
  exact ⟨z,fun u => uniform x u z⟩

/- A207–208。若 b 大于 a，前一状态中为零的是新增的 b−a。
   既有量 a 无须为零。自然数示例只复核记账，不表示连续度域。 -/
theorem incrementOverBase {a b : Nat} (positive : 0 < a) (rise : a < b) :
    a - a = 0 ∧ 0 < b - a ∧ a + (b - a) = b ∧ b - a < b := by
  have eq := Nat.add_sub_of_le (Nat.le_of_lt rise)
  refine ⟨Nat.sub_self _,Nat.sub_pos_of_lt rise,eq,?_⟩
  exact Nat.sub_lt (Nat.lt_trans positive rise) positive

/-- AA IV 139. The transition from state a to state b occupies time. The claim concerns the
transition as a whole. -/
theorem durationOfAChange :
    ∀ (X : Type) (transition distinctInstants interveningTime instantaneous : X → Prop), (∀ (x :
      X), (transition x) → (distinctInstants x)) → (∀ (x : X), (distinctInstants x) →
      (interveningTime x)) → (∀ (x : X), (instantaneous x) → ¬interveningTime x) → ∀ (x : X),
      (transition x) → (interveningTime x) ∧ ¬instantaneous x := by
  intro X transition distinctInstants interveningTime instantaneous different between instant x h
  have t := between x (different x h)
  exact ⟨t,fun i => instant x i t⟩

/-- AA IV 139. The predicate for production records ongoing generation. Completion is at the
end of the change. -/
theorem actionThroughoutTheChange :
    ∀ (Time : Type) (during causeActs effectProduced : Time → Prop), (∃ (t : Time), (during t)) →
      (∀ (t : Time), (during t) → (causeActs t)) → (∀ (t : Time), (during t) → (causeActs t) →
      (effectProduced t)) → ∃ (t : Time), (during t) ∧ (causeActs t) ∧ (effectProduced t) := by
  intro Time during causeActs effectProduced change action effect
  obtain ⟨t,h⟩ := change
  exact ⟨t,h,action t h,effect t h (action t h)⟩

/- 一项足以补全中间度推论的现代重建。T 限于所研究的一段。
   每个有两边的初段在左边有末项或在右边有首项。此分割性质
   和下列两条单侧局部条件都是解读者补的，不归给康德。
   这里使用严格递增的一段，不预先把任意变化都如此表示。 -/
def CutBoundary {T : Type} (earlier : T → T → Prop) :=
  ∀ lower : T → Prop,
    (∃ t, lower t) → (∃ t, ¬ lower t) →
    (∀ x y, earlier x y → lower y → lower x) →
    (∃ t, lower t ∧ ∀ u, earlier t u → ¬ lower u) ∨
    (∃ t, ¬ lower t ∧ ∀ u, earlier u t → lower u)

theorem throughDegrees {T D : Type} (earlier : T → T → Prop) (lt : D → D → Prop)
    (trans : ∀ x y z, lt x y → lt y z → lt x z)
    (asym : ∀ x y, lt x y → ¬ lt y x)
    (compare : ∀ x y, lt x y ∨ x = y ∨ lt y x)
    (boundary : CutBoundary earlier)
    (f : T → D) (rises : ∀ x y, earlier x y → lt (f x) (f y))
    (a b : T) (d : D) (lo : lt (f a) d) (hi : lt d (f b))
    (fromLeft : ∀ t, lt d (f t) → ∃ u, earlier u t ∧ lt d (f u))
    (fromRight : ∀ t, lt (f t) d → ∃ u, earlier t u ∧ lt (f u) d) :
    ∃ t, f t = d := by
  have cut := boundary (fun t => lt (f t) d) ⟨a,lo⟩ ⟨b,asym _ _ hi⟩
    (fun x y xy yes => trans _ _ _ (rises x y xy) yes)
  cases cut with
  | inl last =>
    obtain ⟨t,h,endAt⟩ := last
    obtain ⟨u,e,uBelow⟩ := fromRight t h
    exact False.elim (endAt u e uBelow)
  | inr first =>
    obtain ⟨t,h,beginAt⟩ := first
    cases compare (f t) d with
    | inl below => exact False.elim (h below)
    | inr ge =>
      cases ge with
      | inl eq => exact ⟨t,eq⟩
      | inr above =>
        obtain ⟨u,e,uAbove⟩ := fromLeft t above
        exact False.elim (asym _ _ uAbove (beginAt u e))

/- A210–211。即便在自身把握中生成了全部中间度，从这里到对象
   历程还须保证认知没有自行插入一个中间度。把握每项均如实
   回到对象某一时刻即可，证明不要求把握的先后完整复制对象先后。 -/
theorem apprehensionToCourse {I T D : Type} (take : I → D) (course : T → D) :
    (∀ i, ∃ t, course t = take i) ↔
    (∀ d, (∃ i, take i = d) → ∃ t, course t = d) := by
  constructor
  · intro accurate d given
    obtain ⟨i,h⟩ := given
    exact h ▸ accurate i
  · exact fun lift i => lift _ ⟨i,rfl⟩

/-- AA IV 140. The argument is restricted to the formal condition of apprehending a change. -/
theorem anticipationOfApprehension :
    ∀ (X : Type) (formalConditionOfApprehension priorToAppearance knowableAPriori : X → Prop), (∀
      (x : X), (formalConditionOfApprehension x) → (priorToAppearance x)) → (∀ (x : X),
      (formalConditionOfApprehension x) ∧ (priorToAppearance x) → (knowableAPriori x)) → ∀ (x :
      X), (formalConditionOfApprehension x) → (priorToAppearance x) ∧ (knowableAPriori x) := by
  intro X formalConditionOfApprehension priorToAppearance knowableAPriori prior know x h
  exact ⟨prior x h,know x ⟨h,prior x h⟩⟩

/- A211，B 第 6998–7048 行。这里先限于两项必须能比较的情形。
   若时间位置严格在前，就排除从后一项开始逆向把握前一项。
   从可逆把握仅在这个排除条件下推出时间相同。 -/
theorem reverseSurvey {X : Type} (date : X → Nat) (canFollow : X → X → Prop)
    (past : ∀ x y, date x < date y → ¬ canFollow y x)
    {a b : X} (ab : canFollow a b) (ba : canFollow b a) :
    date a = date b :=
  Nat.le_antisymm (Nat.le_of_not_lt fun h => past b a h ab)
    (Nat.le_of_not_lt fun h => past a b h ba)

/- A212–215。一次作用可以有中介。取非空的有限作用链，避免把
   零步留在原位算成有作用。将“可以接着看”与客观根据分开。 -/
def Influence {X : Type} (edge : X → X → Prop) (x y : X) :=
  ∃ n, Steps edge x (n+1) y

theorem continuedInfluence {X : Type} (edge : X → X → Prop)
    {x y z : X} (xy : Influence edge x y) (yz : Influence edge y z) :
    Influence edge x z := by
  obtain ⟨n,h⟩ := yz
  have extend : ∀ i u, Steps edge y i u → Influence edge x u := by
    intro i u path
    induction path with
    | beginAt => exact xy
    | more _ link ih =>
      obtain ⟨k,back⟩ := ih
      exact ⟨k+1,.more back link⟩
  exact extend (n+1) z h

/- A212–213、B 第 7025–7038 行。分别列出双向定时、这种定时须有
   原因根据。第一条件专用于可共同经验为共存的双方，不从相继的
   随便两次知觉推出作用。以旧定理中的 traverse 表示有客观根据
   的相互定时，此时 connection 的实质可单独考察。 -/
theorem groundedCoexistence {X : Type} (known dateBy edge : X → X → Prop)
    (locate : ∀ a b, known a b → dateBy a b ∧ dateBy b a)
    (causal : ∀ a b, dateBy a b → Influence edge a b)
    {x y : X} (pair : known x y) :
    Influence edge x y ∧ Influence edge y x :=
  thirdAnalogy known dateBy (Influence edge) locate causal pair

/- A213–214。所有已知影响都留在一个范围内，则再多有限中介
   也不能从内部走到外部。 -/
theorem noPassage {X : Type} (edge : X → X → Prop) (inside : X → Prop)
    (closed : ∀ x y, inside x → edge x y → inside y)
    {a b : X} (yes : inside a) (no : ¬ inside b) :
    ¬ Influence edge a b := by
  intro ⟨n,path⟩
  have keep : ∀ k y, Steps edge a k y → inside y := by
    intro k y h
    induction h with
    | beginAt => exact yes
    | more _ e ih => exact closed _ _ ih e
  exact no (keep _ _ path)

/-- AA IV 142. The example is Kant’s own. The connection between commerce and the recognition
of coexistence is an explicit premise. -/
theorem lightBetweenEyeAndHeavenlyBodies :
    ∀ (X : Type) (lightBetweenEyeAndBody mediatedCommerce coexistenceRecognizable : X → Prop), (∀
      (x : X), (lightBetweenEyeAndBody x) → (mediatedCommerce x)) → (∀ (x : X), (mediatedCommerce
      x) → (coexistenceRecognizable x)) → (∃ (x : X), (lightBetweenEyeAndBody x)) → ∃ (x : X),
      (lightBetweenEyeAndBody x) ∧ (mediatedCommerce x) ∧ (coexistenceRecognizable x) := by
  intro X lightBetweenEyeAndBody mediatedCommerce coexistenceRecognizable light time ex
  obtain ⟨x,h⟩ := ex
  exact ⟨x,h,light x h,time x (light x h)⟩

/-- AA III 182, IV 142. The supposition is complete isolation. Kant expressly limits the
inference to possible experience. -/
theorem separationByEmptySpace :
    ∀ (X : Type) (isolated mutualInfluence knowableCoexistence : X → Prop), (∀ (x : X), (isolated
      x) → ¬mutualInfluence x) → (∀ (x : X), (knowableCoexistence x) → (mutualInfluence x)) → ∀ (x
      : X), (isolated x) → ¬mutualInfluence x ∧ ¬knowableCoexistence x := by
  intro X isolated mutualInfluence knowableCoexistence apart required x h
  exact ⟨apart x h,fun c => apart x h (required x c)⟩

/-- AA III 180–181. The premise relating reversible apprehension to coexistence is the step
made in the example of the earth and moon. -/
theorem earthAndMoon :
    ∀ (moonThenEarth earthThenMoon reversible coexistence : Prop), (moonThenEarth ∧ earthThenMoon
      → reversible) → (reversible → coexistence) → moonThenEarth → earthThenMoon → reversible ∧
      coexistence := by
  intro moonThenEarth earthThenMoon reversible coexistence reverse together m e
  exact ⟨reverse ⟨m,e⟩,together (reverse ⟨m,e⟩)⟩

/- A215–218 及注。固定同时者的一个范围。若它们全能共同定时且
   这种定时以作用为据，就不能切出一块对外完全隔绝的部分。证明
   从经验条件到相互作用，再到整体的连通性，不从同在一时直接推出。 -/
theorem wholeFromCommerce {X : Type}
    (known dateBy edge : X → X → Prop)
    (locate : ∀ a b, known a b → dateBy a b ∧ dateBy b a)
    (causal : ∀ a b, dateBy a b → Influence edge a b)
    (together : ∀ a b, a ≠ b → known a b)
    (part : X → Prop) (here : ∃ x, part x) (there : ∃ y, ¬ part y) :
    ¬ (∀ a b, part a → edge a b → part b) := by
  obtain ⟨x,h⟩ := here
  obtain ⟨y,n⟩ := there
  have diff : x ≠ y := fun eq => n (eq ▸ h)
  have reach := groundedCoexistence known dateBy edge locate causal (together x y diff)
  exact fun closed => noPassage edge part closed h n reach.1

/-- AA III 158–159. Kant invokes the imperceptibility of time itself in arguing for the second
premise. This derivation retains the need for a concept as a premise and follows the use of
the same concept in the conclusion. -/
theorem objectiveDetermination :
    ∀ (E C : Type) (experience objective : E → Prop) (connects representsNecessity : C → E →
      Prop), (∀ (e : E), (experience e) → (objective e)) → (∀ (e : E), (objective e) → (∃ (c : C),
      (connects c e))) → (∀ (c : C) (e : E), (connects c e) → (representsNecessity c e)) → (∀ (e :
      E), (experience e) → (∃ (c : C), (connects c e) ∧ (representsNecessity c e))) := by
  intro E C experience objective connects representsNecessity needs byConcept carries e h
  obtain ⟨c,r⟩ := byConcept e (needs e h)
  exact ⟨c,r,carries c e r⟩

/-- AA IV 121, 125, 143, III 159. The natural numbers are indices for the comparison only.
Persistence is assumed of the same bearer at every index. The proof addresses the relation
between the three modes and comparison of two positions. -/
theorem persistenceAtBothTimes :
    ∀ (S : Type) (present : Nat → S → Prop) (x : S), (Lasts present x) → (∀ (a b : Nat), (a = b ∨
      a < b ∨ b < a) ∧ (present a x) ∧ (present b x)) := by
  intro S present x h a b
  exact ⟨(Nat.lt_trichotomy a b).elim (fun l => Or.inr (Or.inl l)) (fun k => k.elim Or.inl (fun g => Or.inr (Or.inr g))),h a,h b⟩

/-- AA IV 143–144. The analogies supply conditions of experience. Kant assigns the discovery
of empirical laws to experience. -/
theorem empiricalLawsAndThePossibilityOfNature :
    ∀ (X : Type) (empiricalLawDiscovered throughExperience underOriginalLaws : X → Prop), (∀ (x :
      X), (empiricalLawDiscovered x) → (throughExperience x)) → (∀ (x : X), (throughExperience x)
      → (underOriginalLaws x)) → ∀ (x : X), (empiricalLawDiscovered x) → (throughExperience x) ∧
      (underOriginalLaws x) := by
  intro X empiricalLawDiscovered throughExperience underOriginalLaws experience original x h
  exact ⟨experience x h,original x (experience x h)⟩

/- A217。以 bare 表示概念分析所给的条件，以 exp 表示可能经验另加
   的条件。若全部合格经验都满足某条法则，而单凭概念却容许一个
   反例，任何只复述那些概念条件的“证明”都会把这个反例也纳入。
   显象整体须满足哪些经验条件，仍须逐条论证。 -/
theorem thirdTerm {X : Type} (bare exp law : X → Prop)
    (needed : ∀ x, exp x → law x)
    (extra : ∃ x, bare x ∧ ¬ law x) :
    (∃ x, bare x ∧ ¬ exp x) ∧
      ¬ ∃ via : X → Prop, (∀ x, bare x → via x) ∧ (∀ x, via x → law x) := by
  obtain ⟨x,h,no⟩ := extra
  exact ⟨⟨x,h,fun e => no (needed x e)⟩,fun ⟨_,inward,outward⟩ =>
    no (outward x (inward x h))⟩

/- A218 公设题头，末条定理再接 Actual。这里“与现实者的联系为一般经验
   条件所规定”先按有现实前件并有一条足以推出后项的规律来试读。
   即使这条规律在所有容许情形成立，前件本身仍可能偶然。 -/
def GivenNecessity {W X : Type} (real : W → X → Prop) (law : X → X → Prop)
    (w : W) (y : X) := ∃ x, real w x ∧ law x y

theorem postulatesAtOpening {W X : Type} (real : W → X → Prop)
    (allowed : W → X → Prop) (law : X → X → Prop)
    (formal : ∀ w x, real w x → allowed w x)
    (holds : ∀ x y, law x y → Necessary (fun w => real w x → real w y))
    {w : W} {y : X} (conditioned : GivenNecessity real law w y) :
    real w y ∧ allowed w y := by
  obtain ⟨x,h,r⟩ := conditioned
  have actual := holds x y r w h
  exact ⟨actual,formal w y actual⟩

/-- AA IV 145–146. The conditions concern possible experience in its forms of intuition and
conceptual determination. -/
theorem possibilityAndTheFormOfExperience :
    ∀ (X : Type) (agreesWithIntuition agreesWithConcepts conformsToExperience possible : X →
      Prop), (∀ (x : X), (agreesWithIntuition x) ∧ (agreesWithConcepts x) → (conformsToExperience
      x)) → (∀ (x : X), (conformsToExperience x) → (possible x)) → ∀ (x : X), (agreesWithIntuition
      x) → (agreesWithConcepts x) → (conformsToExperience x) ∧ (possible x) := by
  intro X agreesWithIntuition agreesWithConcepts conformsToExperience possible form post x i c
  exact ⟨form x ⟨i,c⟩,post x (form x ⟨i,c⟩)⟩

/- 对上文 Actual 的一个限制。直接感知者已由感性条件给出。
   要把相同形式条件传给间接认作现实者，还要检查合法联系能把
   这项条件传到后项，不能只给一个名称为 path 的任意关系。 -/
theorem actualConforms {R : Type} {s : Sensibility R} (p : Perception s)
    (carry : ∀ x y, Framed s x → p.path x y → Framed s y) :
    ∀ y, Actual p y → Framed s y := by
  intro y a
  cases a with
  | inl direct => exact forms s (p.receives y direct)
  | inr indirect =>
    obtain ⟨x,h,k⟩ := indirect
    exact carry x y (forms s (p.receives x h)) k

end PhilosophyLean.KantCritiques.KrV.Analogies1781

namespace PhilosophyLean.KantCritiques.KpV.Witnesses

/- 1788 年初版第 186 页。哈雷藏康德手边本影像 192 确实印作
immer wieder unbedingt seyn mußte。AA V 504 对 104.8 的校记另录
Hartenstein 的 wieder bedingt 和学院本的 wiederum bedingt。
以下仅检验把原印副词理解成「所得成员不再有条件」的后果。
前件只取起点有条件及同质性。这个组合本身容许一步抵达终项。 -/
open Dialectic

/-- AA V 107. The range of the series is restricted to appearances. -/
theorem theUnconditionedAndTheSeries :
    ∀ (X : Type) (memberOfSeries appearance conditioned unconditioned : X → Prop), (∀ (x : X),
      (memberOfSeries x) → (appearance x)) → (∀ (x : X), (appearance x) → (conditioned x)) → (∀ (x
      : X), (conditioned x) → ¬unconditioned x) → ¬(∃ (x : X), (memberOfSeries x) ∧ (unconditioned
      x)) := by
  intro X memberOfSeries appearance conditioned unconditioned appears needs excludes ex
  obtain ⟨x,a,d⟩ := ex
  exact excludes x (needs x (appears x a)) d

/- 若添第 187、192 页的全称限制，任何已给起点都能给出一个
仍有条件的条件，因而排除上一读法。未以推论裁定排印的原委。 -/
theorem continuedDependence {X : Type} (s : X → Prop) (b : X → X → Prop)
    (x : X) (given : s x) (same : ∀ a c, s a → b a c → s c)
    (all : ∀ a, s a → ∃ c, b a c) :
    (∃ y z, b x y ∧ b y z ∧ s z) ∧
    ¬ (∀ y, b x y → Unconditioned b y) ∧
    ¬ (∃ n y, KrV.Steps b x n y ∧ Unconditioned b y) := by
  obtain ⟨y,h⟩ := all x given
  obtain ⟨z,k⟩ := all y (same _ _ given h)
  exact ⟨⟨y,z,h,k,same _ _ (same _ _ given h) k⟩,fun t => t y h ⟨z,k⟩,
    (seriesOfAppearances s b x given same all).2⟩

/-- AA V 134–135. The restriction concerns what the postulate licenses on its own. -/
theorem practicalExtension :
    ∀ (X : Type) (practicalPostulate acknowledgedObject licensesTheoreticalSynthesis : X → Prop),
      (∀ (x : X), (practicalPostulate x) → (acknowledgedObject x)) → (∀ (x : X),
      (practicalPostulate x) → ¬licensesTheoreticalSynthesis x) → (∃ (x : X), (practicalPostulate
      x)) → ∃ (x : X), (acknowledgedObject x) ∧ ¬licensesTheoreticalSynthesis x := by
  intro X practicalPostulate acknowledgedObject licensesTheoreticalSynthesis object scope ex
  obtain ⟨x,a⟩ := ex
  exact ⟨x,object x a,scope x a⟩

end PhilosophyLean.KantCritiques.KpV.Witnesses

namespace PhilosophyLean.KantCritiques.KpV.Education

/- 题页 [267] 和空白 [268] 不含论证。第 [269]–272 页回接第 211、
265–266 页。序号标记同一人依次面临的相关抉择。这里把每次都按
法则作最终决定当作持久遵循的一项严格检验，不穷尽 Character 的内涵。
奖惩的出现和奖惩实际成为决定根据是两件事。 -/
def SteadyFrom (acts : Nat → Deed) (start : Nat) :=
  ∀ n, start ≤ n → Worth (acts n)

def Prompted (acts : Nat → Deed) (atStage : Nat → Prop) :=
  ∀ n, atStage n → HappinessMotive (acts n)

/- 每一时点还都守律时，查问反复由私利决定会带来何种限制。
不假设每次行动都有外在诱因，只取任一界限以后仍有一次由它决定。 -/
theorem recurringInducement (acts : Nat → Deed) (atStage : Nat → Prop)
    (prompt : Prompted acts atStage)
    (again : ∀ i, ∃ j, i ≤ j ∧ atStage j) :
    ¬ ∃ i, SteadyFrom acts i := by
  rintro ⟨i,steady⟩
  obtain ⟨j,later,active⟩ := again i
  exact noVirtueFromHappiness (prompt j active) (steady j later)

/- 判断练习中用下列两项分别表示出于法则和出于求利的合规行动。 -/
def forDuty : Deed := ⟨True,fun g => g = .form,.form,rfl⟩
def forAdvantage : Deed := ⟨True,fun g => g = .matter,.matter,rfl⟩

/-- AA V 152. The initial use of advantage is restricted to the educational situation Kant
describes. -/
theorem preliminaryGuidance :
    ∀ (X : Type) (preliminaryAppeal usesAdvantage finalMoralIncentive : X → Prop), (∀ (x : X),
      (preliminaryAppeal x) → (usesAdvantage x)) → (∀ (x : X), (usesAdvantage x) →
      ¬finalMoralIncentive x) → ∀ (x : X), (preliminaryAppeal x) → ¬finalMoralIncentive x := by
  intro X preliminaryAppeal usesAdvantage finalMoralIncentive appeal limit x a
  exact limit x (appeal x a)

/-- AA V 152–153. The necessity of this incentive is Kant’s assertion in this passage. -/
theorem durationInFollowingMaxims :
    ∀ (X : Type) (lastingAndExact pureMoralInterest merelyByGain : X → Prop), (∀ (x : X),
      (lastingAndExact x) → (pureMoralInterest x)) → (∀ (x : X), (merelyByGain x) →
      ¬pureMoralInterest x) → ∀ (x : X), (merelyByGain x) → ¬lastingAndExact x := by
  intro X lastingAndExact pureMoralInterest merelyByGain durable gain x c a
  exact gain x c (durable x a)

/- 第 270、272 页。能否构成道德价值和哪种呈现更能促成合规，是
两个问题。保留纯粹根据下合规时有价值、私利根据下合规时无价值，
让两种教学各自促成合规的范围可以任意指定。每个输入是情境，
不把呈现纯粹动机等同于听者总会采纳它。 -/
def response {X : Type} (legal : X → Bool) (ground : Ground) (x : X) : Deed :=
  let actual := if legal x then ground else Ground.matter
  ⟨legal x = true,fun g => g = actual,actual,rfl⟩

theorem worthAndEfficacy {X : Type} (law gain : X → Bool) :
    (∀ x, Worth (response law .form x) ↔ law x = true) ∧
    (∀ x, ¬ Worth (response gain .matter x)) ∧
    ((∀ x, (response gain .matter x).conforms → (response law .form x).conforms)
      ↔ ∀ x, gain x = true → law x = true) := by
  refine ⟨?_,?_,Iff.rfl⟩
  · intro x
    refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
    change FormAlone (fun g => g = (if law x then Ground.form else Ground.matter))
    rw [h]
    exact fun _ => Iff.rfl
  · intro x
    apply noVirtueFromHappiness
    change Ground.matter = (if gain x then Ground.matter else Ground.matter)
    cases gain x <;> exact rfl

/-- AA V 152–153. Kant restricts the evidence because the proposed method had yet to be put
into practice. -/
theorem evidenceOfReceptivity :
    ∀ (X : Type) (observation showsReceptivity provesImprovement : X → Prop), (∀ (x : X),
      (observation x) → (showsReceptivity x)) → (∀ (x : X), (observation x) → ¬provesImprovement
      x) → (∃ (x : X), (observation x)) → ∃ (x : X), (showsReceptivity x) ∧ ¬provesImprovement x := by
  intro X observation showsReceptivity provesImprovement feeling scope ex
  obtain ⟨x,a⟩ := ex
  exact ⟨x,feeling x a,scope x a⟩

/-- AA V 154. The conclusion concerns the educator’s expectation. -/
theorem repeatedExerciseOfJudgment :
    ∀ (X : Type) (exercise distinguishesPurity groundsHopeOfLastingImpression : X → Prop), (∀ (x :
      X), (exercise x) → (distinguishesPurity x)) → (∀ (x : X), (exercise x) →
      (distinguishesPurity x) → (groundsHopeOfLastingImpression x)) → ∀ (x : X), (exercise x) →
      (groundsHopeOfLastingImpression x) := by
  intro X exercise distinguishesPurity groundsHopeOfLastingImpression discern hope x a
  exact hope x a (discern x a)

/- 第 280–281 页。每次非常努力若都只靠眼下的激动，且这次激动
终于平息，就没有任何起点可以保证其后每逢考验都有行动。
假设考验会重现，排除「再无考验」造成的空真。 -/
theorem passingFervour (challenge excitement acts : Nat → Prop)
    (again : ∀ i, ∃ j, i ≤ j ∧ challenge j)
    (subsides : ∃ i, ∀ j, i ≤ j → ¬ excitement j)
    (onlySupport : ∀ j, challenge j → acts j → excitement j) :
    ∀ i, ∃ j, i ≤ j ∧ challenge j ∧ ¬ acts j := by
  obtain ⟨k,quiet⟩ := subsides
  intro i
  obtain ⟨j,h,tried⟩ := again (i + k)
  exact ⟨j,Nat.le_trans (Nat.le_add_right _ _) h,tried,fun a =>
    quiet j (Nat.le_trans (Nat.le_add_left _ _) h) (onlySupport j tried a)⟩

end PhilosophyLean.KantCritiques.KpV.Education

namespace PhilosophyLean.KantCritiques.KpV.Examples

/- 第 273–279 页。听者试探关于动机的解释。按叙事已排除的
利益缩小候选范围，和给现实行动者作心理诊断分开。每项备选解释
可以诉诸一个或多个利益。所比较的是一项确定的行为及其解释。 -/
variable {X I : Type}

def Survives (requires : X → I → Prop) (lost : I → Prop) (x : X) :=
  ∀ i, requires x i → ¬ lost i

theorem newLoss (requires : X → I → Prop) (previous further : I → Prop)
    (x : X) :
    Survives requires (fun i => previous i ∨ further i) x ↔
      Survives requires previous x ∧ Survives requires further x := by
  refine ⟨fun h => ⟨fun i q p => h i q (Or.inl p),fun i q f => h i q (Or.inr f)⟩,?_⟩
  exact fun h i q v => v.elim (h.1 i q) (h.2 i q)

/- 若备选解释中凡有质料决定根据者均要依靠某一已被情境排除的利益，
且凡列为必需的利益均参与决定，才可从筛选后的名单读出道德价值。
前一条件尤其强。它不能由讲述若干损失推出。 -/
theorem testOfPurity (readAs : X → Deed) (requires : X → I → Prop) (lost : I → Prop)
    (right : ∀ x, (readAs x).conforms)
    (stake : ∀ x i, requires x i → HappinessMotive (readAs x))
    (exposed : ∀ x, HappinessMotive (readAs x) → ∃ i, requires x i ∧ lost i) :
    ∀ x, Survives requires lost x ↔ Worth (readAs x) := by
  intro x
  refine Iff.trans ?_ (Incentive.letterAndSpirit _ (right x)).symm
  constructor
  · intro clear material
    obtain ⟨i,req,gone⟩ := exposed x material
    exact clear i req gone
  · exact fun no i req _ => no (stake x i req)

/-- AA V 155–156. The claim concerns the inducements in the opening part of the story. -/
theorem theOfferOfGiftsOrRank :
    ∀ (X : Type) (offered giftOrRank refused takenForGain : X → Prop), (∀ (x : X), (offered x) →
      (giftOrRank x) → (refused x)) → (∀ (x : X), (refused x) → ¬takenForGain x) → (∃ (x : X),
      (offered x) ∧ (giftOrRank x)) → ∃ (x : X), (refused x) ∧ ¬takenForGain x := by
  intro X offered giftOrRank refused takenForGain refusal rejects ex
  obtain ⟨x,a,b⟩ := ex
  have c := refusal x a b
  exact ⟨x,c,rejects x c⟩

/-- AA V 156. Kant retains the man’s susceptibility to distress in the description of his
resolve. -/
theorem remainingTrueToTheResolution :
    ∀ (familyPleads feelsDistress keepsResolution givesIn : Prop), (keepsResolution → ¬givesIn) →
      familyPleads → feelsDistress → keepsResolution → familyPleads ∧ feelsDistress ∧ ¬givesIn := by
  intro familyPleads feelsDistress keepsResolution givesIn steadfast family pain firm
  exact ⟨family,pain,steadfast firm⟩

/-- AA V 155–156. The parenthesis limits the object of the wish. The response is the one Kant
anticipates. -/
theorem theChildsResponse :
    ∀ (reveres wishesToBeLikeHim wishesForHisPlight : Prop), reveres → wishesToBeLikeHim →
      (¬wishesForHisPlight) → reveres ∧ wishesToBeLikeHim ∧ ¬wishesForHisPlight := by
  intro reveres wishesToBeLikeHim wishesForHisPlight honour wish limit
  exact ⟨honour,wish,limit⟩

/-- AA V 156. The effect is that of the moral law on the heart. -/
theorem removingAdmixturesOfHappiness :
    ∀ (X : Type) (motiveOfHappiness removalStrengthens obstacle : X → Prop), (∀ (x : X),
      (motiveOfHappiness x) → (removalStrengthens x)) → (∀ (x : X), (removalStrengthens x) →
      (obstacle x)) → ∀ (x : X), (motiveOfHappiness x) → (obstacle x) := by
  intro X motiveOfHappiness removalStrengthens obstacle effect criterion x a
  exact criterion x (effect x a)

end PhilosophyLean.KantCritiques.KpV.Examples

namespace PhilosophyLean.KantCritiques.KpV.Exercises

variable {X D I : Type}

/- 第 282–284 页。船难救人、未经命令而为国牺牲和拒作伪证。
把「这项牺牲是否不可免」读作是否每种尽责的答复都要如此。
康德对前两例有所保留。下列替代答复只是他所留余地的一种解释，
并不判决具体救援中的义务。 -/
def Required (answers right act : X → Prop) :=
  ∀ x, answers x → right x → act x

theorem doubtAboutSacrifice (answers right volunteers : X → Prop)
    (heroic : ∃ x, answers x ∧ right x ∧ volunteers x)
    (other : ∃ x, answers x ∧ right x ∧ ¬ volunteers x) :
    ¬ Required answers right volunteers ∧
    ¬ Required answers right (fun x => ¬ volunteers x) := by
  obtain ⟨x,offered,good,yes⟩ := heroic
  obtain ⟨y,allowed,also,no⟩ := other
  exact ⟨fun req => no (req y allowed also),fun ban => ban x offered good yes⟩

/- 第 283–284 页的证人同第 54 页。给出可行的合律答复，
并要求哪怕受到威胁也不得作伪证，推出可拒绝。若迫于威胁说谎
仍是行动者的一个选项，普遍的义务判断便不能当成行为预测。 -/
theorem refusalAndEffect (answers right falseWitness : X → Prop)
    (feasible : ∃ x, answers x ∧ right x)
    (ban : ∀ x, right x → ¬ falseWitness x)
    (complyWithThreat : ∃ y, answers y ∧ falseWitness y) :
    Required answers right (fun x => ¬ falseWitness x) ∧
    Reading.CanRefuse answers falseWitness ∧
    ¬ (∀ x, answers x → right x) ∧ ¬ (∀ x, answers x → falseWitness x) := by
  obtain ⟨y,openY,lies⟩ := complyWithThreat
  have can := Reading.refusal answers right falseWitness feasible ban
  obtain ⟨x,openX,no⟩ := can
  exact ⟨fun z _ => ban z,⟨x,openX,no⟩,fun all => ban _ (all _ openY) lies,
    fun all => no (all _ openX)⟩

/- 第 284–285 页。第一项练习的第一问还要辨认是哪一条法则。
ground 记有理由考虑，binding 记在此情形实有约束力。对单项义务
的辨别来自另给的处境判断。下式不以「有理由」定义「有约束力」。 -/
structure Case (D X : Type) where
  ground : D → Prop
  binding : D → Prop
  concerned : ∀ d, binding d → ground d
  fulfills : D → X → Prop

def Meets (c : Case D X) (x : X) := ∀ d, c.binding d → c.fulfills d x

def MeetsAllGrounds (c : Case D X) (x : X) := ∀ d, c.ground d → c.fulfills d x

theorem scopeOfFirstQuestion (c : Case D X) :
    (∀ x, MeetsAllGrounds c x → Meets c x) ∧
    ((∃ x d, Meets c x ∧ c.ground d ∧ ¬ c.fulfills d x) ↔
      ∃ d, c.ground d ∧ ¬ c.binding d ∧ ∃ x, Meets c x ∧ ¬ c.fulfills d x) := by
  refine ⟨fun _ all d b => all _ (c.concerned _ b),?_,?_⟩
  · rintro ⟨x,d,yes,g,no⟩
    exact ⟨d,g,fun b => no (yes d b),x,yes,no⟩
  · rintro ⟨d,g,_,x,yes,no⟩
    exact ⟨x,d,yes,g,no⟩

/-- AA V 159. The example concerns the grounds that coincide in one action. -/
theorem needAndRightInOneAction :
    ∀ (Act : Type) (fromNeed fromRight ground binding : Act → Prop), (∀ (x : Act), (fromNeed x) →
      (ground x)) → (∀ (x : Act), (fromRight x) → (binding x)) → (∃ (x : Act), (fromNeed x) ∧
      (fromRight x)) → ∃ (x : Act), (ground x) ∧ (binding x) := by
  intro Act fromNeed fromRight ground binding need right ex
  obtain ⟨x,n,r⟩ := ex
  exact ⟨x,need x n,right x r⟩

/- 第一项练习的第二问。即使所有相关义务及每项履行事实已明，
要确定意向的价值，仍须看哪些根据起决定作用。沿用既有二分，
行动事实和针对各欲求的决定根据在下文分别入模。 -/
def asDeed (c : Case D X) (x : X) (m : Deed) : Deed :=
  ⟨Meets c x,m.motive,m.determined⟩

theorem twoQuestions (c : Case D X) (x : X) :
    (∀ m, Worth (asDeed c x m) ↔ Meets c x ∧ ¬ HappinessMotive m) ∧
    ((∃ m, Worth (asDeed c x m)) ↔ Meets c x) ∧
    (Meets c x → ¬ KrV.Settled
      (fun a b : Deed => (asDeed c x a).conforms ↔ (asDeed c x b).conforms)
      (fun m => Worth (asDeed c x m))) := by
  have t : ∀ m, Worth (asDeed c x m) ↔ Meets c x ∧ ¬ HappinessMotive m := by
    intro m
    exact ⟨fun h => ⟨h.1,(reciprocal m.determined).mp h.2⟩,
      fun h => ⟨h.1,(reciprocal m.determined).mpr h.2⟩⟩
  have byLaw : Meets c x → Worth (asDeed c x Education.forDuty) :=
    fun h => ⟨h,fun _ => Iff.rfl⟩
  exact ⟨t,⟨fun ⟨_,h⟩ => h.1,fun h => ⟨_,byLaw h⟩⟩,fun fit =>
    KrV.separates (u := Education.forDuty) (v := Education.forAdvantage)
      Iff.rfl (byLaw fit) (noVirtueFromHappiness rfl)⟩

/- 第 286–287 页。从此处才开始第二项练习。某一倾向使我痛苦，
与它最终规定意志，必须分别表出。列举须覆盖行动的一切质料动机，
否则即使逐项排除也还不能得到纯粹性。 -/
structure Deliberation (I : Type) where
  act : Deed
  felt : I → Prop
  decides : I → Prop
  feltIfDecisive : ∀ i, decides i → felt i
  classified : ∀ i, decides i → HappinessMotive act

def AdequateList (d : Deliberation I) :=
  HappinessMotive d.act → ∃ i, d.decides i

def Withstands (d : Deliberation I) := ∀ i, d.felt i → ¬ d.decides i

theorem negativePerfection (d : Deliberation I) (covers : AdequateList d) :
    (Withstands d ↔ Independent d.act.motive) ∧
    (Worth d.act ↔ d.act.conforms ∧ Withstands d) := by
  have e : Withstands d ↔ Independent d.act.motive := by
    constructor
    · intro free material
      obtain ⟨i,h⟩ := covers material
      exact free i (d.feltIfDecisive i h) h
    · exact fun h i _ acts => h (d.classified _ acts)
  exact ⟨e,⟨fun h => ⟨h.1,e.mpr ((reciprocal d.act.determined).mp h.2)⟩,
    fun h => ⟨h.1,(reciprocal d.act.determined).mpr (e.mp h.2)⟩⟩⟩

/-- AA V 161. The modality concerns what the agent can do. -/
theorem acknowledgementAndReparation :
    ∀ (resistance canOvercome canAcknowledge canOfferReparation : Prop), (canOvercome →
      canAcknowledge ∧ canOfferReparation) → resistance → canOvercome → resistance ∧
      canAcknowledge ∧ canOfferReparation := by
  intro resistance canOvercome canAcknowledge canOfferReparation respond resistance1 overcome
  exact ⟨resistance1,respond overcome⟩

/- 第 287–288 页。自重作为守卫。若每个决定性的私利都能在自审
时被认出，且主体拒绝他如此认出的动机，保存下来的合规行动才
有上述价值。保护性的筛选本身没有提供一次实际选择的存在。 -/
def Cleared (d : Deliberation I) (censured : I → Prop) :=
  ∀ i, censured i → ¬ d.decides i

theorem selfScrutiny (d : Deliberation I) (covered : AdequateList d)
    (censured : I → Prop) (detect : ∀ i, d.decides i → censured i)
    (guard : Cleared d censured) :
    Withstands d ∧ (Worth d.act ↔ d.act.conforms) := by
  have free : Withstands d := fun i _ h => guard i (detect i h) h
  exact ⟨free,⟨fun h => h.1,fun right => (negativePerfection d covered).2.mpr ⟨right,free⟩⟩⟩

end PhilosophyLean.KantCritiques.KpV.Exercises

namespace PhilosophyLean.KantCritiques.KpV.Conclusion

variable {X I : Type}

/-- AA V 161–162. The first person remains the same throughout the conclusion. -/
theorem theStarryHeavensAndPersonality :
    ∀ (seesStars awareOfLaw sensiblePosition intelligibleConnection : Prop), (seesStars →
      sensiblePosition) → (awareOfLaw → intelligibleConnection) → seesStars → awareOfLaw →
      sensiblePosition ∧ intelligibleConnection := by
  intro seesStars awareOfLaw sensiblePosition intelligibleConnection stars law a b
  exact ⟨stars a,law b⟩

/-- AA V 162. The predicate belongs to the scope of vocation. No temporal sequence is
introduced. -/
theorem theVocationDisclosedByTheLaw :
    ∀ (vocationExtendsBeyondLife confinedToThisLife lawDisclosesVocation : Prop),
      (vocationExtendsBeyondLife → ¬confinedToThisLife) → lawDisclosesVocation →
      vocationExtendsBeyondLife → lawDisclosesVocation ∧ ¬confinedToThisLife := by
  intro vocationExtendsBeyondLife confinedToThisLife lawDisclosesVocation beyond law vocation
  exact ⟨law,beyond vocation⟩

/-- AA V 163. The cited examples belong to the discussion of astronomy. -/
theorem analysisOfMotion :
    ∀ (X : Type) (motionStudied analyzedIntoForces treatedMathematically : X → Prop), (∀ (x : X),
      (motionStudied x) → (analyzedIntoForces x)) → (∀ (x : X), (motionStudied x) →
      (treatedMathematically x)) → (∃ (x : X), (motionStudied x)) → ∃ (x : X), (analyzedIntoForces
      x) ∧ (treatedMathematically x) := by
  intro X motionStudied analyzedIntoForces treatedMathematically analysis math ex
  obtain ⟨x,a⟩ := ex
  exact ⟨x,analysis x a,math x a⟩

/-- AA V 163. The proposed analysis takes its material from ordinary moral judgment. -/
theorem moralJudgmentsAvailableForAnalysis :
    ∀ (X : Type) (exampleAtHand moralJudgment availableForAnalysis : X → Prop), (∀ (x : X),
      (exampleAtHand x) → (moralJudgment x)) → (∀ (x : X), (moralJudgment x) →
      (availableForAnalysis x)) → (∃ (x : X), (exampleAtHand x)) → ∃ (x : X), (moralJudgment x) ∧
      (availableForAnalysis x) := by
  intro X exampleAtHand moralJudgment availableForAnalysis moral analysis ex
  obtain ⟨x,h⟩ := ex
  have b := moral x h
  exact ⟨x,b,analysis x b⟩

/-- AA V 163. Success is conditional. The proposal concerns repeated trials on common human
understanding. -/
theorem separatingEmpiricalAndRationalElements :
    ∀ (X : Type) (successfulSeparation empiricalContributionKnown rationalContributionKnown : X →
      Prop), (∀ (x : X), (successfulSeparation x) → (empiricalContributionKnown x)) → (∀ (x : X),
      (successfulSeparation x) → (rationalContributionKnown x)) → (∃ (x : X),
      (successfulSeparation x)) → ∃ (x : X), (empiricalContributionKnown x) ∧
      (rationalContributionKnown x) := by
  intro X successfulSeparation empiricalContributionKnown rationalContributionKnown experience reason ex
  obtain ⟨x,h⟩ := ex
  exact ⟨x,experience x h,reason x h⟩

/-- AA V 163. The claim states a possibility of prevention. Kant compares baseless promises to
those of seekers after the philosopher’s stone. -/
theorem methodAndThePreventionOfError :
    ∀ (discerned canPreventRawError canPreventSpeculativePromises : Prop), (discerned →
      canPreventRawError) → (discerned → canPreventSpeculativePromises) → discerned →
      canPreventRawError ∧ canPreventSpeculativePromises := by
  intro discerned canPreventRawError canPreventSpeculativePromises first second h
  exact ⟨first h,second h⟩

/-- AA V 163. The doctrine of wisdom includes guidance for teachers. Science, pursued critically
and introduced methodically, leads to this doctrine. -/
theorem philosophyAndTheDoctrineOfWisdom :
    ∀ (X : Type) (scienceAsDescribed leadsToDoctrineGuidingTeachers preservedByPhilosophy : X → Prop), (∀ (x : X),
      (scienceAsDescribed x) → (leadsToDoctrineGuidingTeachers x)) → (∀ (x : X), (scienceAsDescribed x) →
      (preservedByPhilosophy x)) → ∀ (x : X), (scienceAsDescribed x) → (leadsToDoctrineGuidingTeachers x) ∧
      (preservedByPhilosophy x) := by
  intro X scienceAsDescribed leadsToDoctrineGuidingTeachers preservedByPhilosophy teaching keeping x h
  exact ⟨teaching x h,keeping x h⟩

end PhilosophyLean.KantCritiques.KpV.Conclusion

namespace PhilosophyLean.KantCritiques.KU.Imagination

variable {M R C T X A : Type}

/-- AA V 314, 342–343. If imaginative transformation draws on actual nature and follows
analogical laws, it combines both features. -/
theorem materialForImagination :
    ∀ (X : Type) (reformedByImagination drawsOnNature followsAnalogy : X → Prop), (∀ (x : X),
      (reformedByImagination x) → (drawsOnNature x)) → (∀ (x : X), (reformedByImagination x) →
      (followsAnalogy x)) → ∀ (x : X), (reformedByImagination x) → (drawsOnNature x) ∧
      (followsAnalogy x) := by
  intro X reformedByImagination drawsOnNature followsAnalogy h j x a
  exact ⟨h x a,j x a⟩

/-- AA V 314, 342–343. If this transformation follows analogy and exhibits freedom from the
law of association, both obtain in the transformation described. -/
theorem anotherNatureInArt :
    ∀ (transformedMaterial followsAnalogy freedomFromAssociation : Prop), (transformedMaterial →
      followsAnalogy) → (transformedMaterial → freedomFromAssociation) → transformedMaterial →
      followsAnalogy ∧ freedomFromAssociation := by
  intro transformedMaterial followsAnalogy freedomFromAssociation h j a
  exact ⟨h a,j a⟩

/- §§49、57 注一，第 190–195、236–239 页。只取两类理念的消极
   条件。左边固定直观，右边固定概念。把两向的充分相应合成一个
   关系已经是较强的解释。各自有无缺项仍可独立改变。 -/
def Inexponible (adequate : C → X → Prop) (x : X) := ¬ ∃ c, adequate c x
def Indemonstrable (adequate : C → X → Prop) (c : C) := ¬ ∃ x, adequate c x

/-- AA V 314, 342–343. If aesthetic ideas lack adequate concepts and rational ideas lack
adequate intuitions, an adequate pairing has neither an aesthetic idea as its intuition nor a
rational idea as its concept. -/
theorem twoKindsOfIdeas :
    ∀ (I C : Type) (adequate : I → C → Prop) (aesthetic : I → Prop) (rational : C → Prop), (∀ (i :
      I) (c : C), (aesthetic i) → ¬adequate i c) → (∀ (i : I) (c : C), (rational c) → ¬adequate i
      c) → (∀ (i : I) (c : C), (adequate i c) → ¬aesthetic i ∧ ¬rational c) := by
  intro I C adequate aesthetic rational h j i c p
  exact ⟨fun a => h i c a p, fun r => j i c r p⟩

/-- AA V 316. If exhaustive conceptual expression requires gathering all partial
representations and an aesthetic idea precludes this, it admits no exhaustive expression by a
determinate concept. -/
theorem noExhaustiveExpression :
    ∀ (X : Type) (adequateExpression gathersAllPartialRepresentations aestheticIdea : X → Prop),
      (∀ (x : X), (adequateExpression x) → (gathersAllPartialRepresentations x)) → (∀ (x : X),
      (aestheticIdea x) → ¬gathersAllPartialRepresentations x) → ∀ (x : X), (aestheticIdea x) →
      ¬adequateExpression x := by
  intro X adequateExpression gathersAllPartialRepresentations aestheticIdea h j x c a
  exact j x c (h x a)

/-- AA V 314–317. If the eagle bearing lightning acts as an aesthetic attribute prompting
further thought, the given image has this role and effect. -/
theorem eagleOfJupiter :
    ∀ (eagleWithLightning aestheticAttribute promptsFurtherThought : Prop), (eagleWithLightning →
      aestheticAttribute) → (aestheticAttribute → promptsFurtherThought) → eagleWithLightning →
      aestheticAttribute ∧ promptsFurtherThought := by
  intro eagleWithLightning aestheticAttribute promptsFurtherThought h j a
  exact ⟨h a,j (h a)⟩

/-- AA V 314–317. If the evening image recalls the fine day and that memory enlivens the
cosmopolitan idea, the image in the poem has both effects. -/
theorem summerEvening :
    ∀ (imageOfEvening recallsFineDay animatesCosmopolitanIdea : Prop), (imageOfEvening →
      recallsFineDay) → (recallsFineDay → animatesCosmopolitanIdea) → imageOfEvening →
      recallsFineDay ∧ animatesCosmopolitanIdea := by
  intro imageOfEvening recallsFineDay animatesCosmopolitanIdea h j a
  exact ⟨h a,j (h a)⟩

/-- AA V 314–317. If genius requires finding ideas for a concept and finding expression for
the resulting state of mind, it requires both talents. -/
theorem expressiveTalent :
    ∀ (X : Type) (genius findsIdeas findsExpression : X → Prop), (∀ (x : X), (genius x) →
      (findsIdeas x)) → (∀ (x : X), (genius x) → (findsExpression x)) → ∀ (x : X), (genius x) →
      (findsIdeas x) ∧ (findsExpression x) := by
  intro X genius findsIdeas findsExpression h j x a
  exact ⟨h x a,j x a⟩

/-- AA V 314–317. The feeling of what cannot be named both enlivens the cognitive faculties and
brings spirit to language. Given these two effects, the feeling has both together. -/
theorem spiritInExpression :
    ∀ (feltUnnameable facultiesEnlivened languageGivenSpirit : Prop), (feltUnnameable →
      facultiesEnlivened) → (feltUnnameable → languageGivenSpirit) → feltUnnameable →
      facultiesEnlivened ∧ languageGivenSpirit := by
  intro feltUnnameable facultiesEnlivened languageGivenSpirit h j a
  exact ⟨h a,j a⟩

/-- AA V 317–319. If the example awakens another genius’s originality and originality enables
free use of the powers, the example brings both. -/
theorem followingAnExample :
    ∀ (exampleForGenius awakensOriginality freeUseOfPowers : Prop), (exampleForGenius →
      awakensOriginality) → (awakensOriginality → freeUseOfPowers) → exampleForGenius →
      awakensOriginality ∧ freeUseOfPowers := by
  intro exampleForGenius awakensOriginality freeUseOfPowers h j a
  exact ⟨h a,j (h a)⟩

/- 第 198 页。容忍某种缺陷的理由如果是无法不削弱理念而消去它，
   就须遍查可行改稿。给出一件可不带缺陷的摹本，即阻断理由的移用。 -/
def Forced (revision : X → X → Prop) (keeps fault : X → Prop) (x : X) :=
  ∀ y, revision x y → keeps y → fault y

theorem unlicensedCopy {revision : X → X → Prop} {keeps fault : X → Prop}
    {model copy : X} (needed : Forced revision keeps fault model)
    (same : fault model ↔ fault copy)
    (improve : ∃ y, revision copy y ∧ keeps y ∧ ¬ fault y) :
    ¬ KrV.Settled (fun u v => fault u ↔ fault v) (Forced revision keeps fault) ∧
    ∃ y, revision copy y ∧ ¬ revision model y := by
  obtain ⟨y,h,k,no⟩ := improve
  exact ⟨KrV.separates same needed (fun all => no (all y h k)),
    y,h,fun r => no (needed y r k)⟩

/-- AA V 319–320. If sacrifice when necessary should spare order, and sparing it then requires
curbing imagination, the necessity of sacrifice entails both prescriptions. -/
theorem disciplineOfGenius :
    ∀ (sacrificeRequired spareOrder trimImagination : Prop), (sacrificeRequired → spareOrder) →
      (sacrificeRequired → spareOrder → trimImagination) → sacrificeRequired → spareOrder ∧
      trimImagination := by
  intro sacrificeRequired spareOrder trimImagination h j a
  exact ⟨h a,j a (h a)⟩

end PhilosophyLean.KantCritiques.KU.Imagination

namespace PhilosophyLean.KantCritiques.KU.Arts

variable {X A W C F : Type}

/- §§51–52 第 202、211 页。把说话的三种表达手段先作为一件作品
   可兼有的成分。独占分类需要另加唯一主导成分的条件。 -/
inductive Medium where
  | word | gesture | tone
  deriving DecidableEq

def Combines (uses : X → Medium → Prop) (x : X) (a b : Medium) :=
  uses x a ∧ uses x b ∧ a ≠ b

theorem mixedWork {uses : X → Medium → Prop} {x : X} {a b : Medium}
    (mixed : Combines uses x a b) :
    (¬ ∃ classify : X → Medium, ∀ w m, uses w m → classify w = m) ∧
    ∃ f g : X → Medium, f x ≠ g x ∧ uses x (f x) ∧ uses x (g x) := by
  obtain ⟨p,q,ne⟩ := mixed
  refine ⟨?_,fun _ => a,fun _ => b,ne,p,q⟩
  intro ⟨rule,all⟩
  exact ne ((all _ _ p).symm.trans (all _ _ q))

/- 第 204–208 页。比较雕像、园林、建筑与画。划分看的是构形
   和用途各怎样进入欣赏，不是工艺与尺寸。下面只按所选三个方面
   检验这四个例子，不推断其他作品都能照此归类。 -/
inductive Work where
  | statue | garden | house | painting
  deriving DecidableEq

def solid : Work → Bool
  | .painting => false
  | _ => true

def useRequired : Work → Bool
  | .house => true
  | _ => false

def givenShape : Work → Bool
  | .garden => true
  | _ => false

def pictorial (x : Work) := x = .painting ∨ x = .garden

theorem garden :
    (¬ ∃ test : Bool × Bool → Prop, ∀ x, pictorial x ↔ test (solid x,useRequired x)) ∧
    (∀ x, pictorial x ↔ solid x = false ∨ givenShape x = true) ∧
    (∀ x, (¬ pictorial x ∧ useRequired x = true) ↔ x = .house) := by
  refine ⟨?_,?_,?_⟩
  · intro ⟨test,h⟩
    have p := (h .statue).mpr ((h .garden).mp (Or.inr rfl))
    cases p <;> contradiction
  · intro x
    cases x <;> unfold pictorial <;> decide
  · intro x
    cases x <;> unfold pictorial <;> decide

/- AA V 325、329。Ratio 用交叉乘积刻画振动次数的比例。 -/
def Ratio (a b : Nat) (x : Nat × Nat) := x.1 * b = x.2 * a

theorem transposition (a b k : Nat) (positive : k > 0) (x : Nat × Nat) :
    Ratio a b (k*x.1,k*x.2) ↔ Ratio a b x := by
  change k*x.1*b = k*x.2*a ↔ x.1*b = x.2*a
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact ⟨Nat.eq_of_mul_eq_mul_left positive,congrArg (fun i => k*i)⟩

/-- AA V 324–325, 329. If coherent combination of impressions requires a suitable proportion
and this needs a mathematical condition, the combination requires both. -/
theorem proportionOfImpressions :
    ∀ (X : Type) (coherentCombination suitableProportion mathematicalCondition : X → Prop), (∀ (x
      : X), (coherentCombination x) → (suitableProportion x)) → (∀ (x : X), (suitableProportion x)
      → (mathematicalCondition x)) → ∀ (x : X), (coherentCombination x) → (suitableProportion x) ∧
      (mathematicalCondition x) := by
  intro X coherentCombination suitableProportion mathematicalCondition h j x a
  exact ⟨h x a,j x (h x a)⟩

/-- AA V 324–325. For a hearer with keen hearing who cannot distinguish tones, keenness does
not entail that discrimination. -/
theorem discriminatingTones :
    ∀ (sharpHearing distinguishesTones : Prop), sharpHearing → (¬distinguishesTones) →
      ¬(sharpHearing → distinguishesTones) := by
  intro sharpHearing distinguishesTones h n j
  exact n (j h)

/-- AA V 326–329. If poetry sets imagination free and thereby enlarges the mind, both effects
follow. -/
theorem poeticFreedom :
    ∀ (X : Type) (poetry setsImaginationFree enlargesMind : X → Prop), (∀ (x : X), (poetry x) →
      (setsImaginationFree x)) → (∀ (x : X), (setsImaginationFree x) → (enlargesMind x)) → ∀ (x :
      X), (poetry x) → (setsImaginationFree x) ∧ (enlargesMind x) := by
  intro X poetry setsImaginationFree enlargesMind h j x a
  exact ⟨h x a,j x (h x a)⟩

/-- AA V 326–329. If this persuasive rhetoric wins listeners over before judgment and thereby
prevents free appraisal, it pre-empts appraisal and removes its freedom. -/
theorem persuasionBeforeJudgment :
    ∀ (X : Type) (rhetoricalPersuasion winsOverBeforeJudging freeAppraisal : X → Prop), (∀ (x :
      X), (rhetoricalPersuasion x) → (winsOverBeforeJudging x)) → (∀ (x : X),
      (winsOverBeforeJudging x) → ¬freeAppraisal x) → ∀ (x : X), (rhetoricalPersuasion x) →
      (winsOverBeforeJudging x) ∧ ¬freeAppraisal x := by
  intro X rhetoricalPersuasion winsOverBeforeJudging freeAppraisal h j x a
  exact ⟨h x a,j x (h x a)⟩

/- 第 216、218–219 页。两个评价次序若在某一对上相反，便不可能
   都由同一严格次序保留。康德对快适名次有保留，故用条件形式。 -/
theorem rankings {charm culture : X → X → Prop} {m p : X}
    (moves : charm m p) (lasts : culture p m) :
    ¬ ∃ order : X → X → Prop,
      (∀ x y, order x y → ¬ order y x) ∧
      (∀ x y, charm x y → order x y) ∧ (∀ x y, culture x y → order x y) := by
  intro ⟨_,asym,h,k⟩
  exact asym _ _ (h _ _ moves) (k _ _ lasts)

/-- AA V 330. If music reaching an unwilling neighbour imposes itself and such imposition
restricts choice, that music does both. -/
theorem soundBeyondTheGathering :
    ∀ (X : Type) (reachesUnwillingNeighbour imposesItself restrictsFreedom : X → Prop), (∀ (x :
      X), (reachesUnwillingNeighbour x) → (imposesItself x)) → (∀ (x : X), (imposesItself x) →
      (restrictsFreedom x)) → ∀ (x : X), (reachesUnwillingNeighbour x) → (imposesItself x) ∧
      (restrictsFreedom x) := by
  intro X reachesUnwillingNeighbour imposesItself restrictsFreedom h j x a
  exact ⟨h x a,j x (h x a)⟩

end PhilosophyLean.KantCritiques.KU.Arts

namespace PhilosophyLean.KantCritiques.KU.Laughter

variable {W X : Type}

/- 初版第 219–220 页无节号的附注，AA 5:330 起作 §54。四种
   相逢的情形保留原例。正负两值只记各维度分别在何侧。 -/
inductive Episode where
  | inheritance | mourning | study | envy

def enjoyed : Episode → Bool
  | .inheritance | .study => true
  | _ => false

def approved : Episode → Bool
  | .mourning | .study => true
  | _ => false

theorem fourCases :
    (∀ p a, ∃ e, enjoyed e = p ∧ approved e = a) ∧
    (¬ ∃ f : Bool → Bool, ∀ e, approved e = f (enjoyed e)) ∧
    (¬ ∃ g : Bool → Bool, ∀ e, enjoyed e = g (approved e)) := by
  refine ⟨?_,?_,?_⟩
  · intro p a
    cases p <;> cases a
    · exact ⟨.envy,rfl,rfl⟩
    · exact ⟨.mourning,rfl,rfl⟩
    · exact ⟨.inheritance,rfl,rfl⟩
    · exact ⟨.study,rfl,rfl⟩
  · intro ⟨_,h⟩
    exact Bool.noConfusion ((h .inheritance).trans (h .study).symm)
  · intro ⟨_,h⟩
    exact Bool.noConfusion ((h .study).trans (h .mourning).symm)

/-- AA V 332–335. If a positive contrary is still something and this excludes reduction to
nothing, a contrary outcome remains something and fails that condition. -/
theorem contraryOutcome :
    ∀ (X : Type) (positiveContrary somethingRemains reducesToNothing : X → Prop), (∀ (x : X),
      (positiveContrary x) → (somethingRemains x)) → (∀ (x : X), (somethingRemains x) →
      ¬reducesToNothing x) → ∀ (x : X), (positiveContrary x) → (somethingRemains x) ∧
      ¬reducesToNothing x := by
  intro X positiveContrary somethingRemains reducesToNothing h j x a
  exact ⟨h x a,j x (h x a)⟩

/-- AA V 332–335. If gradual release precludes sudden change and this kind of laughter
requires it, gradual release cannot account for that laughter. -/
theorem suddenRelease :
    ∀ (X : Type) (gradualRelease suddenRelease laughterAsDescribed : X → Prop), (∀ (x : X),
      (gradualRelease x) → ¬suddenRelease x) → (∀ (x : X), (laughterAsDescribed x) →
      (suddenRelease x)) → ∀ (x : X), (gradualRelease x) → ¬laughterAsDescribed x := by
  intro X gradualRelease suddenRelease laughterAsDescribed h j x a c
  exact h x a (j x c)

/-- AA V 332–335. On the proposed account, alternating tension and release cause bodily
movement bringing cheerfulness. Given that alternation, both effects follow. -/
theorem motionAndCheerfulness :
    ∀ (alternatingTension bodilyMotion cheerfulness : Prop), (alternatingTension → bodilyMotion) →
      (bodilyMotion → cheerfulness) → alternatingTension → bodilyMotion ∧ cheerfulness := by
  intro alternatingTension bodilyMotion cheerfulness h j a
  exact ⟨h a,j (h a)⟩

/- 第 225–227 页。安排一个虚构人物率真流露，与创作者亲自故意
   流露的主语有别。若所有表演都将作者的意图移给人物，模型便矛盾。 -/
theorem depictedCandor {intended candid : X → Prop} {artist character : X}
    (art : intended artist) (openHeart : candid character)
    (unplanned : ∀ x, candid x → ¬ intended x) :
    artist ≠ character ∧ ¬ (intended artist → intended character) ∧
    ¬ candid artist := by
  have no := unplanned character openHeart
  exact ⟨fun e => no (e ▸ art),fun h => no (h art),fun h => unplanned artist h art⟩

end PhilosophyLean.KantCritiques.KU.Laughter

namespace PhilosophyLean.KantCritiques.KU.Dispute

variable {G X A C W : Type}

/-- AA V 337–339. If contestability requires hope of agreement and such hope requires being able
to count on grounds beyond private validity, contestability requires both. -/
theorem hopeOfAgreement :
    ∀ (X : Type) (contestable hopeOfAgreement canExpectGroundsBeyondPrivateValidity : X → Prop), (∀ (x : X),
      (contestable x) → (hopeOfAgreement x)) → (∀ (x : X), (hopeOfAgreement x) →
      (canExpectGroundsBeyondPrivateValidity x)) → ∀ (x : X), (contestable x) → (hopeOfAgreement x) ∧
      (canExpectGroundsBeyondPrivateValidity x) := by
  intro X contestable hopeOfAgreement canExpectGroundsBeyondPrivateValidity h j x a
  exact ⟨h x a,j x (h x a)⟩

/-- AA V 338–341. If some concept grounds the judgment, every ground determinable by intuition
would make proof possible, and such proof is impossible, an indeterminable ground exists and
no determinable concept grounds it. -/
theorem determinationByIntuition :
    ∀ (C : Type) (ground determinable : C → Prop) (possibleProof : Prop), (∃ (c : C), (ground c))
      → (∀ (c : C), (ground c) → (determinable c) → possibleProof) → ¬possibleProof → (∃ (c : C),
      (ground c) ∧ ¬determinable c) ∧ ¬(∃ (c : C), (ground c) ∧ (determinable c)) := by
  intro C ground determinable possibleProof someGround wouldProve no
  obtain ⟨c,g⟩ := someGround
  exact ⟨⟨c,g,fun h => no (wouldProve c g h)⟩,fun ⟨x,p,d⟩ => no (wouldProve x p d)⟩

/-- AA V 338–341. If grounding in a confused concept of perfection admitting a corresponding
intuition leaves proof possible, a judgment excluding this possibility cannot have that
ground. -/
theorem confusedConceptOfPerfection :
    ∀ (basedOnPerfection proofPossible excludesProof : Prop), (basedOnPerfection → proofPossible)
      → (excludesProof → ¬proofPossible) → excludesProof → ¬basedOnPerfection := by
  intro basedOnPerfection proofPossible excludesProof h j c a
  exact j c (h a)

/-- AA V 338–341. Given an indeterminate concept, one can assign it as ground so that no
determinate concept grounds the judgment and an indeterminate concept does. -/
theorem compatibilityOfTheTwoClaims :
    ∀ (C : Type) (determinate : C → Prop) (s : C), ¬determinate s → (∃ (ground : C → Prop),
      (ground s) ∧ ¬(∃ (c : C), (ground c) ∧ (determinate c)) ∧ (∃ (c : C), (ground c) ∧
      ¬determinate c)) := by
  intro C determinate s u
  refine ⟨fun c => c = s,rfl,?_,s,rfl,u⟩
  rintro ⟨c,h,d⟩
  exact u (h ▸ d)

/- 第 237–239 页，接回第 190 页。若认识须有某个相应项，两种
   理念各自阻断相反方向的认识。这里未将该条件当作充分条件。 -/
theorem noKnowledgeFromIdea (adequate : C → X → Prop)
    (knowsByImage : X → Prop) (knowsByConcept : C → Prop)
    (expose : ∀ x, knowsByImage x → ∃ c, adequate c x)
    (showIt : ∀ c, knowsByConcept c → ∃ x, adequate c x)
    {x : X} {c : C} (aesthetic : Imagination.Inexponible adequate x)
    (rational : Imagination.Indemonstrable adequate c) :
    ¬ knowsByImage x ∧ ¬ knowsByConcept c :=
  ⟨fun h => aesthetic (expose _ h),fun h => rational (showIt _ h)⟩

/- 第 238 页。以种类和程度区分两种不能展示。有限等级逐级可到，
   圆满却无见证。这里没有把德性归为可在经验中直接测量的量。 -/
inductive Demand where
  | freedom | virtue

def similar : Demand → Nat → Prop
  | .freedom, _ => False
  | .virtue, n => 0 < n

def adequateDegree (d : Demand) (n : Nat) :=
  similar d n ∧ ∀ m, similar d m → m ≤ n

theorem speciesAndDegree :
    (¬ ∃ n, similar .freedom n) ∧ (∀ k, ∃ n, similar .virtue n ∧ k < n) ∧
    (∀ d, Imagination.Indemonstrable adequateDegree d) := by
  refine ⟨fun ⟨_,h⟩ => h,fun k => ⟨k+1,Nat.succ_pos k,Nat.lt_succ_self _⟩,?_⟩
  intro d ⟨n,h,all⟩
  cases d with
  | freedom => exact h
  | virtue => exact Nat.not_succ_le_self n (all (n+1) (Nat.succ_pos n))

/-- AA V 344–346. If genius has the capacity for aesthetic ideas and through it the subject’s
nature gives the rule, genius exhibits that capacity and that source of the rule. -/
theorem geniusAndNature :
    ∀ (X : Type) (genius capacityForAestheticIdeas natureGivesRule : X → Prop), (∀ (x : X),
      (genius x) → (capacityForAestheticIdeas x)) → (∀ (x : X), (capacityForAestheticIdeas x) →
      (natureGivesRule x)) → ∀ (x : X), (genius x) → (capacityForAestheticIdeas x) ∧
      (natureGivesRule x) := by
  intro X genius capacityForAestheticIdeas natureGivesRule h j x a
  exact ⟨h x a,j x (h x a)⟩

/- AA V 346。同一超感性者的三个考察方面。 -/
inductive Aspect where
  | nature | purposiveness | freedom
  deriving DecidableEq

/-- AA V 344–346. If the same supersensible is the substrate of nature and principle of
subjective purposiveness and of free ends, a single referent bears all three descriptions. -/
theorem oneSupersensible :
    ∀ (X : Type) (substrate purposiveness ends : X → Prop) (s : X), (substrate s) → (purposiveness
      s) → (ends s) → (∃ (x : X), (substrate x) ∧ (purposiveness x) ∧ (ends x)) := by
  intro X substrate purposiveness ends s a b c
  exact ⟨s,a,b,c⟩

theorem connectingGrounds {serves : Aspect → G → Prop}
    (natural : ∃ g, serves .nature g)
    (reflect : ∀ g, serves .nature g → serves .purposiveness g)
    (practical : ∀ g, serves .nature g → serves .purposiveness g → serves .freedom g) :
    ∃ g, ∀ i, serves i g := by
  obtain ⟨g,h⟩ := natural
  have p := reflect g h
  exact ⟨g,fun i => by cases i; exact h; exact p; exact practical g h p⟩

end PhilosophyLean.KantCritiques.KU.Dispute

namespace PhilosophyLean.KantCritiques.KU.Ideality

variable {A X C W F R : Type}

/-- AA V 347–351. If free formation reveals a mechanical tendency, a crystal exhibiting such
formation and a pleasing shape exhibits both that tendency and that shape. -/
theorem crystals :
    ∀ (freeFormation mechanicalTendency pleasingShape : Prop), (freeFormation →
      mechanicalTendency) → freeFormation → pleasingShape → mechanicalTendency ∧ pleasingShape := by
  intro freeFormation mechanicalTendency pleasingShape h a c
  exact ⟨h a,c⟩

/-- AA V 347–351. Given teleological appraisal of organization and free formation of shape and
colour, if this formation needs no special aim at beauty, the appraisal can stand without that
aim. -/
theorem beautyOfFlowers :
    ∀ (organizationJudgedTeleologically freeFormationOfShapeAndColour specialAimNeeded : Prop),
      (freeFormationOfShapeAndColour → ¬specialAimNeeded) → organizationJudgedTeleologically →
      freeFormationOfShapeAndColour → organizationJudgedTeleologically ∧ ¬specialAimNeeded := by
  intro organizationJudgedTeleologically freeFormationOfShapeAndColour specialAimNeeded h a b
  exact ⟨a,h b⟩

/-- AA V 347–351. If realism would require learning the standard from nature and self-
legislation rules out that dependence, self-legislation rules out such realism. -/
theorem aestheticStandard :
    ∀ (X : Type) (realism learnsStandardFromNature selfLegislation : X → Prop), (∀ (x : X),
      (realism x) → (learnsStandardFromNature x)) → (∀ (x : X), (selfLegislation x) →
      ¬learnsStandardFromNature x) → ∀ (x : X), (selfLegislation x) → ¬realism x := by
  intro X realism learnsStandardFromNature selfLegislation h j x c a
  exact j x c (h x a)

/-- AA V 347–351. If dependence on achieving determinate ends amounts to mechanical appraisal
and satisfaction through aesthetic ideas excludes such appraisal, it excludes that dependence. -/
theorem satisfactionInFineArt :
    ∀ (X : Type) (dependsOnDeterminateEnds mechanicalAppraisal satisfactionThroughIdeas : X →
      Prop), (∀ (x : X), (dependsOnDeterminateEnds x) → (mechanicalAppraisal x)) → (∀ (x : X),
      (satisfactionThroughIdeas x) → ¬mechanicalAppraisal x) → ∀ (x : X),
      (satisfactionThroughIdeas x) → ¬dependsOnDeterminateEnds x := by
  intro X dependsOnDeterminateEnds mechanicalAppraisal satisfactionThroughIdeas h j x c a
  exact j x c (h x a)

end PhilosophyLean.KantCritiques.KU.Ideality

namespace PhilosophyLean.KantCritiques.KU.Symbolism

variable {A B C D G I W X Y : Type}

/- AA V 352。联结表示因果关系中可移用的反思规则，正长路径允许间接联结。 -/
def Follows (link : X → X → Prop) (x y : X) := ∃ n, KrV.Steps link x (n+1) y

theorem transfer {left : X → X → Prop} {right : Y → Y → Prop}
    (matchTo : X → Y) (respects : ∀ x y, left x y → right (matchTo x) (matchTo y))
    {x y : X} (h : Follows left x y) : Follows right (matchTo x) (matchTo y) := by
  have walk : ∀ n z, KrV.Steps left x n z → KrV.Steps right (matchTo x) n (matchTo z) := by
    intro n z path
    induction path with
    | beginAt => exact .beginAt
    | more _ p ih => exact .more ih (respects _ _ p)
  obtain ⟨n,p⟩ := h
  exact ⟨n,walk _ _ p⟩

/- 当一项反思要求“每一项都直接或间接受同一项支配”，前推
   局部关系还须覆盖全部目标项。以下把支配中心本身排除在外。 -/
def Controlled (link : X → X → Prop) (center : X) :=
  ∀ x, x ≠ center → Follows link center x

theorem commonSource {left : X → X → Prop} {right : Y → Y → Prop}
    (matchTo : X → Y) (covers : ∀ y, ∃ x, matchTo x = y)
    (respects : ∀ x y, left x y → right (matchTo x) (matchTo y))
    {center : X} (one : Controlled left center) :
    Controlled right (matchTo center) := by
  intro y ne
  obtain ⟨x,e⟩ := covers y
  subst y
  exact transfer matchTo respects (one x (fun eq => ne (congrArg matchTo eq)))

/-- AA V 351–353. If symbolic presentation requires application to an object of intuition and
transfer of a rule of reflection, it requires both operations. -/
theorem reflectionInTwoSteps :
    ∀ (X : Type) (symbolicPresentation appliesConceptToIntuition transfersRuleOfReflection : X →
      Prop), (∀ (x : X), (symbolicPresentation x) → (appliesConceptToIntuition x)) → (∀ (x : X),
      (symbolicPresentation x) → (transfersRuleOfReflection x)) → ∀ (x : X), (symbolicPresentation
      x) → (appliesConceptToIntuition x) ∧ (transfersRuleOfReflection x) := by
  intro X symbolicPresentation appliesConceptToIntuition transfersRuleOfReflection h j x a
  exact ⟨h x a,j x a⟩

/-- AA V 351–353. Given the analogy between the hand mill and the despotic state and the
dissimilarity of the objects, the shared feature is the rule for reflecting on causality. -/
theorem millAndState :
    ∀ (restsOnAnalogy commonRuleOfReflection resemblanceOfObjects : Prop), (restsOnAnalogy →
      commonRuleOfReflection) → restsOnAnalogy → (¬resemblanceOfObjects) → commonRuleOfReflection
      ∧ ¬resemblanceOfObjects := by
  intro restsOnAnalogy commonRuleOfReflection resemblanceOfObjects h a n
  exact ⟨h a,n⟩

/-- AA V 353–354. If moral satisfaction produces an interest without presupposing prior
interest, the resulting interest follows judgment without conditioning it. -/
theorem interestAfterJudgment :
    ∀ (X : Type) (moralLiking producesInterest presupposesPriorInterest : X → Prop), (∀ (x : X),
      (moralLiking x) → (producesInterest x)) → (∀ (x : X), (moralLiking x) →
      ¬presupposesPriorInterest x) → ∀ (x : X), (moralLiking x) → (producesInterest x) ∧
      ¬presupposesPriorInterest x := by
  intro X moralLiking producesInterest presupposesPriorInterest h j x a
  exact ⟨h x a,j x a⟩

/-- AA V 353–354. Given beauty’s association with free imagination in accord with
understanding and morality’s with the will in accord with itself under rational laws, the two
judgments exhibit their respective accords. -/
theorem freedomAndLawfulness :
    ∀ (judgmentBeauty judgmentMorality imaginationAccords willAccords : Prop), (judgmentBeauty →
      imaginationAccords) → (judgmentMorality → willAccords) → judgmentBeauty ∧ judgmentMorality →
      imaginationAccords ∧ willAccords := by
  intro judgmentBeauty judgmentMorality imaginationAccords willAccords h j x
  exact ⟨h x.1,j x.2⟩

/-- AA V 353–354. If taste lets imagination in its freedom serve understanding and this allows
a transition to habitual moral interest, taste affords both purposiveness and that
possibility. -/
theorem transitionToMoralInterest :
    ∀ (taste freeImaginationPurposive transitionPossible : Prop), (taste →
      freeImaginationPurposive) → (freeImaginationPurposive → transitionPossible) → taste →
      freeImaginationPurposive ∧ transitionPossible := by
  intro taste freeImaginationPurposive transitionPossible h j a
  exact ⟨h a,j (h a)⟩

/-- AA V 355–356. If preparation for taste requires developing moral ideas and cultivating
moral feeling, both belong to that preparation. -/
theorem preparationForTaste :
    ∀ (X : Type) (foundationOfTaste developsMoralIdeas cultivatesMoralFeeling : X → Prop), (∀ (x :
      X), (foundationOfTaste x) → (developsMoralIdeas x)) → (∀ (x : X), (foundationOfTaste x) →
      (cultivatesMoralFeeling x)) → ∀ (x : X), (foundationOfTaste x) → (developsMoralIdeas x) ∧
      (cultivatesMoralFeeling x) := by
  intro X foundationOfTaste developsMoralIdeas cultivatesMoralFeeling h j x a
  exact ⟨h x a,j x a⟩

end PhilosophyLean.KantCritiques.KU.Symbolism

namespace PhilosophyLean.KantCritiques.KU.Apprentice

variable {X C : Type}

/-- AA V 355–356. A demonstration required to show the pupil what to produce and how to
produce it must cover both. -/
theorem masterAndPupil :
    ∀ (demonstrates showsWhat showsHow : Prop), (demonstrates → showsWhat) → (demonstrates →
      showsHow) → demonstrates → showsWhat ∧ showsHow := by
  intro demonstrates showsWhat showsHow h j a
  exact ⟨h a,j a⟩

/-- AA V 355–356. If avoiding unquestioned copying requires awakening imagination and rigorous
criticism, both are necessary to avoid it. -/
theorem examplesSubjectToCriticism :
    ∀ (X : Type) (avoidsUncriticalCopy awakensImagination subjectsToCriticism : X → Prop), (∀ (x :
      X), (avoidsUncriticalCopy x) → (awakensImagination x)) → (∀ (x : X), (avoidsUncriticalCopy
      x) → (subjectsToCriticism x)) → ∀ (x : X), (avoidsUncriticalCopy x) → (awakensImagination x)
      ∧ (subjectsToCriticism x) := by
  intro X avoidsUncriticalCopy awakensImagination subjectsToCriticism h j x a
  exact ⟨h x a,j x a⟩

end PhilosophyLean.KantCritiques.KU.Apprentice

namespace PhilosophyLean.KantCritiques.KrV.CriticalUse
open APath1781 Analogies1781

/- A219–226。把现实性判准中的 path 具体化为沿合法联系走完有限多步。
   箭头表示有权据以认定实存，方向不一定是事物产生的因果方向。
   从铁屑反推特定磁性物质，尚须排除其他解释。 -/
def reached {X : Type} (start : X → Prop) (edge : X → X → Prop) (x : X) :=
  ∃ y n, start y ∧ Steps edge y n x

theorem leastExtension {X : Type} (start : X → Prop) (edge : X → X → Prop) :
    (∀ x, start x → reached start edge x) ∧
    (∀ x y, reached start edge x → edge x y → reached start edge y) ∧
    (∀ q : X → Prop, (∀ x, start x → q x) → (∀ x y, q x → edge x y → q y) →
      ∀ x, reached start edge x → q x) := by
  refine ⟨fun x h => ⟨x,0,h,.beginAt⟩,?_,?_⟩
  · intro x y hx e
    obtain ⟨a,n,g,p⟩ := hx
    exact ⟨a,n+1,g,.more p e⟩
  · intro q first next x h
    obtain ⟨a,n,g,p⟩ := h
    induction p with
    | beginAt => exact first _ g
    | more _ e ih => exact next _ _ ih e

theorem meetActual {X : Type} {s : Sensibility X} (p : Perception s)
    (edge : X → X → Prop)
    (chain : ∀ y x, p.path y x ↔ ∃ n, Steps edge y n x) (x : X) :
    Actual p x ↔ reached p.perceived edge x := by
  constructor
  · rintro (h|⟨y,seen,e⟩)
    · exact (leastExtension _ edge).1 x h
    · obtain ⟨n,steps⟩ := (chain y x).mp e
      exact ⟨y,n,seen,steps⟩
  · rintro ⟨y,n,seen,steps⟩
    exact .inr ⟨y,seen,(chain y x).mpr ⟨n,steps⟩⟩

/-- AA IV 149. The priority is relative to direct perception of the thing whose existence is
in question. -/
theorem comparativeApriority :
    ∀ (X : Type) (recognizedInAdvance linkedToPerception actualStartingPerception : X → Prop), (∀
      (x : X), (recognizedInAdvance x) → (linkedToPerception x)) → (∀ (x : X), (linkedToPerception
      x) → (actualStartingPerception x)) → ∀ (x : X), (recognizedInAdvance x) →
      (linkedToPerception x) ∧ (actualStartingPerception x) := by
  intro X recognizedInAdvance linkedToPerception actualStartingPerception connection start x h
  exact ⟨connection x h,start x (connection x h)⟩

/-- AA III 192–193. The inference concerns determinate inner experience. The accompanying
representation of existence alone supplies no such temporal determination. -/
theorem outerExperienceAndInnerDetermination :
    ∀ (X : Type) (innerExperience subjectDeterminedInTime requiresOuterObjects : X → Prop), (∀ (x
      : X), (innerExperience x) → (subjectDeterminedInTime x)) → (∀ (x : X),
      (subjectDeterminedInTime x) → (requiresOuterObjects x)) → ∀ (x : X), (innerExperience x) →
      (subjectDeterminedInTime x) ∧ (requiresOuterObjects x) := by
  intro X innerExperience subjectDeterminedInTime requiresOuterObjects time outer x h
  exact ⟨time x h,outer x (time x h)⟩

/-- AA III 193. The correlate is the permanent reference required for determining inner time. -/
theorem theIntellectualRepresentationI :
    ∀ (representationIIsIntuition hasPermanentIntuitivePredicate servesAsCorrelate : Prop),
      (servesAsCorrelate → hasPermanentIntuitivePredicate) → (hasPermanentIntuitivePredicate →
      representationIIsIntuition) → (¬representationIIsIntuition) →
      ¬hasPermanentIntuitivePredicate ∧ ¬servesAsCorrelate := by
  intro representationIIsIntuition hasPermanentIntuitivePredicate servesAsCorrelate reference predicate no
  exact ⟨fun h => no (predicate h),fun c => no (predicate (reference c))⟩

/-- AA III 193. Kant adds these requirements when discussing the possibility of imagination
and dreams. -/
theorem criteriaOfActualExperience :
    ∀ (X : Type) (warrantedParticularJudgment attendsToDeterminations usesCriteria : X → Prop), (∀
      (x : X), (warrantedParticularJudgment x) → (attendsToDeterminations x)) → (∀ (x : X),
      (warrantedParticularJudgment x) → (usesCriteria x)) → ∀ (x : X), ¬attendsToDeterminations x
      ∨ ¬usesCriteria x → ¬warrantedParticularJudgment x := by
  intro X warrantedParticularJudgment attendsToDeterminations usesCriteria specific compare x fail h
  exact fail.elim (fun b => b (specific x h)) (fun c => c (compare x h))

/- A226–229。续用 GivenNecessity。只让在经验内发生的状态作效果，
   每一实在转移都有合法联系。这样，必然已知就有对象，但实体
   自身不占效果位置。后两项限制都不能从形式蕴涵本身取得。 -/
theorem conditionalEffects {W X : Type} (real : W → X → Prop)
    (allowed : W → X → Prop) (law : X → X → Prop) (occurs substance : X → Prop)
    (formal : ∀ w x, real w x → allowed w x)
    (holds : ∀ x y, law x y → Necessary (fun w => real w x → real w y))
    (target : ∀ x y, law x y → occurs y)
    (persists : ∀ y, substance y → ¬ occurs y) (w : W) (y : X)
    (need : GivenNecessity real law w y) :
    real w y ∧ allowed w y ∧ ¬ substance y := by
  have h := postulatesAtOpening real allowed law formal holds need
  obtain ⟨x,_,edge⟩ := need
  exact ⟨h.1,h.2,fun sub => persists y sub (target x y edge)⟩

/-- AA IV 152. The witness needed for the particular converse is explicit. Kant next considers
a stronger reading of the word some. -/
theorem theParticularConverse :
    ∀ (X : Type) (actual possible : X → Prop), (∀ (x : X), (actual x) → (possible x)) → (∃ (x :
      X), (actual x)) → ∃ (x : X), (possible x) ∧ (actual x) := by
  intro X actual possible include ex
  obtain ⟨x,a⟩ := ex
  exact ⟨x,include x a,a⟩

/-- AA IV 152–153. The empirical law connecting the thing with a perception belongs to the
first predicate. -/
theorem whatIsConnectedByEmpiricalLaws :
    ∀ (X : Type) (linkedToPerception directlyPerceived actual : X → Prop), (∀ (x : X),
      (linkedToPerception x) → (actual x)) → ∀ (x : X), (linkedToPerception x) ∧
      ¬directlyPerceived x → (actual x) ∧ ¬directlyPerceived x := by
  intro X linkedToPerception directlyPerceived actual law x h
  exact ⟨law x h.1,h.2⟩

/-- AA III 199. The predicates concern actual states at the indicated times. Possibility at
the earlier time would require a further argument. -/
theorem successionOfMotionAndRest :
    ∀ (Time : Type) (earlier : Time → Time → Prop) (moves rests : Time → Prop), (∀ (t : Time),
      (moves t) → ¬rests t) → (∃ (t u : Time), (earlier t u) ∧ (moves t) ∧ (rests u)) → ∃ (t u :
      Time), (earlier t u) ∧ (moves t) ∧ ¬rests t ∧ (rests u) := by
  intro Time earlier moves rests same sequenceGiven
  obtain ⟨t,u,lt,m,r⟩ := sequenceGiven
  exact ⟨t,u,lt,m,same t m,r⟩

/- A333–339。由表象关系的两层分类确定三个位置，复用旧范畴表。
   仅凭三种推论形式给不了配对。把两个配属明确取作前提，再
   加“不同形式不得同类”，才能唯一决定余项。 -/
inductive Pole where
 | subject | appearance | thoughtObject
inductive Aim where
 | soul | world | god

def completion : Pole → Aim
 | .subject => .soul
 | .appearance => .world
 | .thoughtObject => .god

def relational : Pole → Function
 | .subject => .categorical
 | .appearance => .hypothetical
 | .thoughtObject => .disjunctive

def arise : Category → Option Aim
 | .substance => some .soul
 | .causality => some .world
 | .community => some .god
 | _ => none

theorem pairing (p : Pole) : arise (category (relational p)) = some (completion p) := by
  cases p <;> rfl

/-- AA IV 211–212. The route from the series of conditions to the world is stated as a
premise. -/
theorem unityOfTheSeriesOfConditions :
    ∀ (X : Type) (secondClassIdea unityOfConditionsOfAppearance worldAsObject : X → Prop), (∀ (x :
      X), (secondClassIdea x) → (unityOfConditionsOfAppearance x)) → (∀ (x : X),
      (unityOfConditionsOfAppearance x) → (worldAsObject x)) → ∀ (x : X), (secondClassIdea x) →
      (unityOfConditionsOfAppearance x) ∧ (worldAsObject x) := by
  intro X secondClassIdea unityOfConditionsOfAppearance worldAsObject unity world x h
  exact ⟨unity x h,world x (unity x h)⟩

/-- AA IV 212. The predicates specify the object of the idea. They do not assert its
existence. -/
theorem theHighestConditionOfWhatCanBeThought :
    ∀ (X : Type) (containsHighestCondition beingOfAllBeings objectOfTheology : X → Prop), (∀ (x :
      X), (containsHighestCondition x) → (beingOfAllBeings x)) → (∀ (x : X), (beingOfAllBeings x)
      → (objectOfTheology x)) → ∀ (x : X), (containsHighestCondition x) → (beingOfAllBeings x) ∧
      (objectOfTheology x) := by
  intro X containsHighestCondition beingOfAllBeings objectOfTheology being theology x h
  exact ⟨being x h,theology x (being x h)⟩

/-- AA IV 222. The missing word for each subject is a premise describing the distribution.
Thinking every word is only a necessary condition in this reconstruction of the example. -/
theorem wordsOfAVerse :
    ∀ (Word Subject : Type) (thinks : Subject → Word → Prop), (∀ (w : Word), ∃ (s : Subject),
      (thinks s w)) → (∀ (s : Subject), ∃ (w : Word), ¬thinks s w) → (∀ (w : Word), ∃ (s :
      Subject), (thinks s w)) ∧ ¬(∃ (s : Subject), ∀ (w : Word), (thinks s w)) := by
  intro Word Subject thinks distributed noWhole
  refine ⟨distributed,?_⟩
  rintro ⟨s,h⟩
  obtain ⟨w,a⟩ := noWhole s
  exact a (h w)

/-- AA IV 223–224. The conclusion specifies the representation of the I. -/
theorem logicalUnityOfTheRepresentationI :
    ∀ (simplicityAsExpressionOfApperception noManifoldInTheRepresentation logicalUnity : Prop),
      (simplicityAsExpressionOfApperception → noManifoldInTheRepresentation) →
      (noManifoldInTheRepresentation → logicalUnity) → simplicityAsExpressionOfApperception →
      noManifoldInTheRepresentation ∧ logicalUnity := by
  intro simplicityAsExpressionOfApperception noManifoldInTheRepresentation logicalUnity expression unity given
  exact ⟨expression given,unity (expression given)⟩

/- A362–365。弹性球譬喻取意识连同内容逐次传递。
   令位置 i 所有旧记忆都传给 i+1，同时加入本次记忆。 -/
def ledger : Nat → Nat → Prop
 | 0 => fun i => i = 0
 | n+1 => fun i => ledger n i ∨ i = n+1

theorem inheritsAll (n i : Nat) : ledger n i ↔ i ≤ n := by
  induction n with
  | zero => exact ⟨fun e => e ▸ Nat.le_refl _,Nat.eq_zero_of_le_zero⟩
  | succ n ih =>
    change ledger n i ∨ i = n+1 ↔ _
    rw [ih]
    exact ⟨fun h => h.elim (fun k => Nat.le.step k) (fun e => e ▸ Nat.le_refl _),
      fun h => (Nat.lt_or_eq_of_le h).imp Nat.le_of_lt_succ id⟩

def enduring (source : Nat → Nat) (n : Nat) := ∀ i, i ≤ n → source i = source n

/-- AA IV 229. The succession of subjects and the transmission are stipulated in the note. No
actual psychological process is inferred. -/
theorem transmissionOfConsciousness :
    ∀ (successionOfSubjects consciousnessTransferred consciousAsOwn samePersonThroughout : Prop),
      (successionOfSubjects ∧ consciousnessTransferred → consciousAsOwn) → (successionOfSubjects →
      ¬samePersonThroughout) → successionOfSubjects → consciousnessTransferred → consciousAsOwn ∧
      ¬samePersonThroughout := by
  intro successionOfSubjects consciousnessTransferred consciousAsOwn samePersonThroughout inheritance different successive transmitted
  exact ⟨inheritance ⟨successive,transmitted⟩,different successive⟩

theorem provenance (source : Nat → Nat) (n : Nat)
    (owned : ∀ i, ledger n i → source i = source n) : enduring source n :=
  fun i h => owned i ((inheritsAll _ _).mpr h)

/-- AA III 429. The quantifier ranges over the cases used to try the rule. Extension to cases
not yet given is a further step. -/
theorem trialOfARuleOnParticularCases :
    ∀ (Case : Type) (cited follows : Case → Prop), (∀ (x : Case), (cited x) → (follows x)) → (∀ (x
      : Case), ¬follows x → ¬cited x) := by
  intro Case cited follows passes x contrary given
  exact contrary (passes x given)

/-- AA III 429. The task of approximating universality and the limit on proof are given
independently. -/
theorem regulativeUseOfHypotheses :
    ∀ (X : Type) (hypotheticalUse regulative unifiesCognitions strictlyEstablishesRule : X →
      Prop), (∀ (x : X), (hypotheticalUse x) → (regulative x)) → (∀ (x : X), (regulative x) →
      (unifiesCognitions x)) → (∀ (x : X), (hypotheticalUse x) → ¬strictlyEstablishesRule x) → ∀
      (x : X), (hypotheticalUse x) → (unifiesCognitions x) ∧ ¬strictlyEstablishesRule x := by
  intro X hypotheticalUse regulative unifiesCognitions strictlyEstablishesRule use unity limit x h
  exact ⟨unity x (use x h),limit x h⟩

/-- AA III 429. The scope is unity considered as an idea in the hypothetical use of reason. -/
theorem projectedSystematicUnity :
    ∀ (X : Type) (unityAsIdea projected task treatedAsGiven : X → Prop), (∀ (x : X), (unityAsIdea
      x) → (projected x)) → (∀ (x : X), (projected x) → (task x)) → (∀ (x : X), (projected x) →
      ¬treatedAsGiven x) → ∀ (x : X), (unityAsIdea x) → (task x) ∧ ¬treatedAsGiven x := by
  intro X unityAsIdea projected task treatedAsGiven projected aim unavailable x h
  exact ⟨aim x (projected x h),unavailable x (projected x h)⟩

/- A852–856。康德分述当时的方法，最后说唯批判之路尚开。leftOpen 的定义
未用 tried。旧路全闭且批判有一路可通都是输入，onlyCritical 只检查覆盖条件。 -/
def leftOpen {X : Type} (_tried available critical : X → Prop) :=
  ∃ x, available x ∧ critical x ∧ ∀ y, available y → critical y

theorem onlyCritical {X : Type} (tried available critical : X → Prop)
    (closed : ∀ x, tried x → ¬ available x)
    (openOne : ∃ x, available x ∧ critical x) :
    leftOpen tried available critical ↔ ∀ x, available x → tried x ∨ critical x := by
  constructor
  · rintro ⟨_,_,_,all⟩
    exact fun x ok => .inr (all x ok)
  · intro cover
    obtain ⟨x,ok,c⟩ := openOne
    exact ⟨x,ok,c,fun y may => (cover y may).elim (fun t => False.elim (closed y t may)) id⟩

/-- AA III 552. The alternatives belong to Kant’s account of the methods in use. The final
sentence turns to the critical way. -/
theorem systematicProcedure :
    ∀ (X : Type) (scientificMethod dogmatic sceptical obligedToProceedSystematically : X → Prop),
      (∀ (x : X), (scientificMethod x) → (dogmatic x) ∨ (sceptical x)) → (∀ (x : X),
      (scientificMethod x) → (obligedToProceedSystematically x)) → ∀ (x : X), (scientificMethod x)
      → ((dogmatic x) ∨ (sceptical x)) ∧ (obligedToProceedSystematically x) := by
  intro X scientificMethod dogmatic sceptical obligedToProceedSystematically choice duty x h
  exact ⟨choice x h,duty x h⟩

/-- AA III 436–437. Kant presents affinity through the gradual transition between species
under a common origin. -/
theorem homogeneityAndSpecification :
    ∀ (X : Type) (thirdPrinciple requiresGradualTransition seeksHomogeneity exhibitsAffinity : X →
      Prop), (∀ (x : X), (thirdPrinciple x) → (requiresGradualTransition x)) → (∀ (x : X),
      (thirdPrinciple x) → (seeksHomogeneity x)) → (∀ (x : X), (requiresGradualTransition x) ∧
      (seeksHomogeneity x) → (exhibitsAffinity x)) → ∀ (x : X), (thirdPrinciple x) →
      (requiresGradualTransition x) ∧ (seeksHomogeneity x) ∧ (exhibitsAffinity x) := by
  intro X thirdPrinciple requiresGradualTransition seeksHomogeneity exhibitsAffinity transition common affinity x h
  exact ⟨transition x h,common x h,affinity x ⟨transition x h,common x h⟩⟩

/- A661、668。当两种之间总能找到较近的一种时，总能逐次细分。
   差异由外给严格序表示。证明只求任意有限步，不承诺经验中
   已经给全中间物种。 -/
theorem interpolate {X : Type} (r : X → X → Prop)
    (between : ∀ x y, r x y → ∃ z, r x z ∧ r z y)
    (a b : X) (ordered : r a b) :
    ∀ n, ∃ z, Steps r a n z ∧ r z b := by
  intro n
  induction n with
  | zero => exact ⟨a,.beginAt,ordered⟩
  | succ n ih =>
    obtain ⟨x,p,h⟩ := ih
    obtain ⟨z,e,k⟩ := between _ _ h
    exact ⟨z,.more p e,k⟩

/-- AA III 445. Kant describes what speculative reason supplies when the ground of empirical
unity is conceived as a cause. -/
theorem ideaOfAGroundOfUnity :
    ∀ (ideaOfGround analogyWithSubstance establishesObjectiveValidity speculativeUse : Prop),
      (speculativeUse → ideaOfGround) → (ideaOfGround → analogyWithSubstance) → (speculativeUse →
      ¬establishesObjectiveValidity) → speculativeUse → ideaOfGround ∧ analogyWithSubstance ∧
      ¬establishesObjectiveValidity := by
  intro ideaOfGround analogyWithSubstance establishesObjectiveValidity speculativeUse idea analogy limit use
  exact ⟨idea use,analogy (idea use),limit use⟩

/- A687–688。器官用途的否证有量词次序。若某一已检验功能
   行不通，仍可有别的功能。要否定所有用途须对任一候选都能
   给出反驳，不需要同一次观察反驳一切。 -/
theorem particularEnds {E T : Type} (passes : E → T → Prop) :
    (∀ e, ∃ t, ¬ passes e t) → ¬ ∃ e, ∀ t, passes e t := by
  intro refutes
  rintro ⟨e,all⟩
  obtain ⟨t,fails⟩ := refutes e
  exact fails (all t)

/-- AA III 453. The restriction on the inference to purposelessness is Kant’s further claim.
It does not follow from refuting one proposal. -/
theorem theAnatomistsError :
    ∀ (endProposed proposedEndFails particularErrorEstablished noEndProved : Prop), (endProposed ∧
      proposedEndFails → particularErrorEstablished) → (¬noEndProved) → endProposed →
      proposedEndFails → particularErrorEstablished ∧ ¬noEndProved := by
  intro endProposed proposedEndFails particularErrorEstablished noEndProved refute limit proposal failure
  exact ⟨refute ⟨proposal,failure⟩,limit⟩

/-- AA III 456. The same being must occur in the assumption and in the intended conclusion. -/
theorem presuppositionOfAnOrderingBeing :
    ∀ (X : Type) (assumesOrderingBeing aimsToProveOrderingBeing presupposesConclusion circular : X
      → Prop), (∀ (x : X), (assumesOrderingBeing x) ∧ (aimsToProveOrderingBeing x) →
      (presupposesConclusion x)) → (∀ (x : X), (presupposesConclusion x) → (circular x)) → ∀ (x :
      X), (assumesOrderingBeing x) → (aimsToProveOrderingBeing x) → (presupposesConclusion x) ∧
      (circular x) := by
  intro X assumesOrderingBeing aimsToProveOrderingBeing presupposesConclusion circular prior circular x a b
  exact ⟨prior x ⟨a,b⟩,circular x (prior x ⟨a,b⟩)⟩

/- A713–718。从作图所得的角相等关系推出内角和。
   仅示范最后的等式演算，
   以带结合运算的任意类型表示角的拼接。 -/
theorem triangleAngles {Angle : Type} (join : Angle → Angle → Angle)
    (rebracket : ∀ x y z, join x (join y z) = join (join x y) z)
    (a b c d e line right : Angle)
    (straight : join a line = join right right)
    (split : line = join d e) (parallel₁ : d = b) (parallel₂ : e = c) :
    join (join a b) c = join right right := by
  rw [← rebracket,← parallel₁,← parallel₂,← split,straight]

/-- AA III 500. The antecedent in the first conclusion is left unspecified. The empirical law
concerns the effects of sunlight on wax and clay. -/
theorem sunlightWaxAndClay :
    ∀ (waxMelts lawfulAntecedent particularLawKnown learnedFromExperience : Prop), (waxMelts →
      lawfulAntecedent) → (particularLawKnown → learnedFromExperience) → waxMelts →
      particularLawKnown → lawfulAntecedent ∧ learnedFromExperience := by
  intro waxMelts lawfulAntecedent particularLawKnown learnedFromExperience causality learning melts law
  exact ⟨causality melts,learning law⟩

/-- AA III 512. The restriction concerns the ground of proof. Kant’s example is the principle
that everything that happens has a cause. -/
theorem groundOfATranscendentalProof :
    ∀ (X : Type) (transcendentalProposition determinedByOneConcept soleGround : X → Prop), (∀ (x :
      X), (transcendentalProposition x) → (determinedByOneConcept x)) → (∀ (x : X),
      (determinedByOneConcept x) → (soleGround x)) → ∀ (x : X), (transcendentalProposition x) →
      (determinedByOneConcept x) ∧ (soleGround x) := by
  intro X transcendentalProposition determinedByOneConcept soleGround concept ground x h
  exact ⟨concept x h,ground x (concept x h)⟩

theorem sameGround {X G : Type} (admissible : X → Prop) (ground : X → G)
    (inhabited : ∃ x, admissible x) :
    (∀ x y, admissible x → admissible y → ground x = ground y) ↔
    (∃ g, ∀ x, admissible x → ground x = g) := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := inhabited
    exact ⟨ground x,fun y hy => h y x hy hx⟩
  · rintro ⟨_,all⟩ x y hx hy
    exact (all x hx).trans (all y hy).symm

/- A790–794。两项对立判断共享存在预设。无此预设，驳倒一项只
   排除一个合取。即使判断内容可判定，另一项也不随之成立。 -/
theorem sharedPresupposition (g p : Prop) [Decidable p] :
    (¬ (g ∧ ¬ p) → g ∧ p) ↔ g := by
  constructor
  · intro h
    by_cases hg : g
    · exact hg
    · exact (h (fun pair => hg pair.1)).1
  · intro hg no
    refine ⟨hg,?_⟩
    by_cases hp : p
    · exact hp
    · exact False.elim (no ⟨hg,hp⟩)

/- A506–508、513–515。驳共同预设需要把两支各自排尽。
   若要进而断言一切个别现象皆非自在之物，还必须说明个别现象
   的自在性为何蕴涵整个系列的自在给定。 -/
theorem indirect (whole finite infinite : Prop)
    (alternatives : whole → finite ∨ infinite)
    (thesis : whole → ¬ infinite) (antithesis : whole → ¬ finite) :
    ¬ whole := by
  intro h
  exact (alternatives h).elim (antithesis h) (thesis h)

/-- AA III 356–357. The rule of indefinite advance is given. The inference excludes the
assumption of an already given infinite magnitude. -/
theorem empiricalRegressAsARule :
    ∀ (magnitudeDeterminedInRegress givenBeforeRegress presupposesGivenInfinity indefiniteAdvance
      : Prop), (magnitudeDeterminedInRegress → ¬givenBeforeRegress) → (presupposesGivenInfinity →
      givenBeforeRegress) → magnitudeDeterminedInRegress → indefiniteAdvance → indefiniteAdvance ∧
      ¬presupposesGivenInfinity := by
  intro magnitudeDeterminedInRegress givenBeforeRegress presupposesGivenInfinity indefiniteAdvance determination presupposition regress advance
  exact ⟨advance,fun infinity => determination regress (presupposition infinity)⟩

/- A582–583。即使每种规定都在某个对象中出现，承载者也未必相同。
   A587–588。一个足够的标志若不成立，仍不能否定被标示者。 -/
theorem collective :
    ∃ has : Bool → Bool → Prop, (∀ p, ∃ x, has x p) ∧ ¬ ∃ x, ∀ p, has x p := by
  refine ⟨Eq,fun p => ⟨p,rfl⟩,?_⟩
  exact fun ⟨_,h⟩ => Bool.noConfusion ((h true).symm.trans (h false))

theorem bestCandidate {X : Type} (complete necessary : X → Prop)
    (c : ∀ x, Decidable (complete x)) :
    (∀ x, ¬ complete x → ¬ necessary x) ↔ (∀ x, necessary x → complete x) := by
  constructor
  · intro bad x h
    cases c x with
    | isTrue yes => exact yes
    | isFalse no => exact False.elim (bad x no h)
  · exact fun needs x h n => h (needs x n)

/- A607–609。换位所需的不必是数值同一。只要存在必然者，
   并且凡符合最高实在性概念者在必然性上不可区分即可。 -/
theorem conversionByAgreement {X : Type} {real necessary : X → Prop}
    (ex : ∃ x, necessary x) (forward : ∀ x, necessary x → real x) :
    (∀ x y, real x → real y → (necessary x ↔ necessary y)) ↔
    (∀ x, real x → necessary x) := by
  constructor
  · intro agree y hy
    obtain ⟨x,hx⟩ := ex
    exact (agree x y (forward x hx) hy).mp hx
  · exact fun h x y hx hy => ⟨fun _ => h y hy,fun _ => h x hx⟩

/-- AA III 524–525. The assertion about influence is directed at bringing the sensible world
as far as possible into conformity with the idea. -/
theorem moralWorldAsAPracticalIdea :
    ∀ (X : Type) (moralWorldAsIdea practicalIdea canInfluenceSensibleWorld oughtToInfluenceIt : X
      → Prop), (∀ (x : X), (moralWorldAsIdea x) → (practicalIdea x)) → (∀ (x : X), moralWorldAsIdea x → (practicalIdea
      x) → (canInfluenceSensibleWorld x)) → (∀ (x : X), moralWorldAsIdea x → (practicalIdea x) → (oughtToInfluenceIt
      x)) → ∀ (x : X), (moralWorldAsIdea x) → (practicalIdea x) ∧ (canInfluenceSensibleWorld x) ∧
      (oughtToInfluenceIt x) := by
  intro X moralWorldAsIdea practicalIdea canInfluenceSensibleWorld oughtToInfluenceIt practical can ought x h
  have i := practical x h
  exact ⟨i,can x h i,ought x h i⟩

/-- AA III 525–526. The persistence of individual obligation is a premise distinct from the
condition for realizing the system. -/
theorem obligationIfOthersFail :
    ∀ (X : Type) (systemRealized allComply othersFail individuallyBinding : X → Prop), (∀ (x : X),
      (systemRealized x) → (allComply x)) → (∀ (x : X), (othersFail x) → ¬allComply x) → (∀ (x :
      X), (othersFail x) → (individuallyBinding x)) → ∀ (x : X), (othersFail x) →
      (individuallyBinding x) ∧ ¬systemRealized x := by
  intro X systemRealized allComply othersFail individuallyBinding condition failure binding x h
  exact ⟨binding x h,fun s => failure x h (condition x s)⟩

/-- AA III 528–529. The appeal to a single will is a premise in Kant’s reasoning about unity
of ends. -/
theorem oneSupremeWill :
    ∀ (adequacyToMoralUnity fullUnityOfEnds oneSupremeWill : Prop), (adequacyToMoralUnity →
      fullUnityOfEnds) → (fullUnityOfEnds → oneSupremeWill) → adequacyToMoralUnity →
      fullUnityOfEnds ∧ oneSupremeWill := by
  intro adequacyToMoralUnity fullUnityOfEnds oneSupremeWill ends will adequacy
  exact ⟨ends adequacy,will (ends adequacy)⟩

/-- AA III 529. Two of the attributes listed on this page are considered. The necessities are
stated as premises. -/
theorem knowledgeOfTheInmostDisposition :
    ∀ (X : Type) (willSought mustKnowInnermost mustGovernNature omniscienceRequired
      omnipotenceRequired : X → Prop), (∀ (x : X), (willSought x) → (mustKnowInnermost x)) → (∀ (x
      : X), (willSought x) → (mustGovernNature x)) → (∀ (x : X), (mustKnowInnermost x) →
      (omniscienceRequired x)) → (∀ (x : X), (mustGovernNature x) → (omnipotenceRequired x)) → ∀
      (x : X), (willSought x) → (omniscienceRequired x) ∧ (omnipotenceRequired x) := by
  intro X willSought mustKnowInnermost mustGovernNature omniscienceRequired omnipotenceRequired knows rules knowledge power x h
  exact ⟨knowledge x (knows x h),power x (rules x h)⟩

/-- AA III 532. The second conclusion retains the status of a conjecture. The test includes
validity for the reason of each. -/
theorem outwardTestOfConviction :
    ∀ (X : Type) (communicable validForEveryReason passesOutwardTest conjectureOfCommonGround : X
      → Prop), (∀ (x : X), (communicable x) ∧ (validForEveryReason x) → (passesOutwardTest x)) →
      (∀ (x : X), (passesOutwardTest x) → (conjectureOfCommonGround x)) → ∀ (x : X), (communicable
      x) → (validForEveryReason x) → (passesOutwardTest x) ∧ (conjectureOfCommonGround x) := by
  intro X communicable validForEveryReason passesOutwardTest conjectureOfCommonGround test conjecture x a b
  have c := test x ⟨a,b⟩
  exact ⟨c,conjecture x c⟩

def acknowledged (subjective objective aware : Prop) :=
  Faith subjective objective ∧ aware

/-- AA III 533. The latter predicate expresses the subject’s assessment of the grounds. -/
theorem believingAndAcknowledgingInsufficiency :
    ∀ (X : Type) (belief subjectivelySufficient regardedAsObjectivelyInsufficient : X → Prop), (∀
      (x : X), (belief x) ↔ (subjectivelySufficient x) ∧ (regardedAsObjectivelyInsufficient x)) →
      ∀ (x : X), (belief x) → (regardedAsObjectivelyInsufficient x) := by
  intro X belief subjectivelySufficient regardedAsObjectivelyInsufficient definition x h
  exact ((definition x).mp h).2

/-- AA III 534. The physician’s lack of knowledge of the disease is part of Kant’s example. -/
theorem pragmaticBeliefOfThePhysician :
    ∀ (diagnosisTentative guidesChoiceOfMeans pragmaticBelief knowsDisease : Prop),
      (diagnosisTentative ∧ guidesChoiceOfMeans → pragmaticBelief) → diagnosisTentative →
      guidesChoiceOfMeans → (¬knowsDisease) → pragmaticBelief ∧ ¬knowsDisease := by
  intro diagnosisTentative guidesChoiceOfMeans pragmaticBelief knowsDisease pragmatic tentative action uncertain
  exact ⟨pragmatic ⟨tentative,action⟩,uncertain⟩

/- 把“道德法则已为我的准则”及“认识到不可替代的条件”分列。
   既不从无替代办法的信念证明其事实，也不以认识的不可得
   作为信念成立的主观理由。 -/
def practicalGround {W : Type} (adopt : Prop) (options q : W → Prop) :=
  adopt ∧ (∃ v, options v) ∧ (∀ v, options v → q v)

theorem moralBelief {W : Type} {r : W → W → Prop} {base : (W → Prop) → Prop}
    (sound : ∀ p, base p → Settled r p) {w : W} (given : ∀ p, base p → p w)
    {govern beyond options : W → Prop} {v : W} (same : r w v)
    (no : ¬ (govern v ∧ beyond v)) {adopt : Prop} (motive : adopt)
    (openToMe : ∃ z, options z)
    (first : ∀ z, options z → govern z) (second : ∀ z, options z → beyond z) :
    let q := fun z => govern z ∧ beyond z
    Faith (practicalGround adopt options q) (Argument base q) ∧
      ¬ Knowledge (practicalGround adopt options q) (Argument base q) :=
  canon sound given same no ⟨motive,openToMe,fun z h => ⟨first z h,second z h⟩⟩

/-- AA III 540–541. The learner is specified by Kant’s example of complete recall coupled with
inability to replace a disputed definition. -/
theorem learningTheWolffianSystem :
    ∀ (X : Type) (learnedWolffianSystem dependsOnWhatWasGiven subjectivelyHistorical
      objectivelyRational : X → Prop), (∀ (x : X), (learnedWolffianSystem x) →
      (dependsOnWhatWasGiven x)) → (∀ (x : X), (dependsOnWhatWasGiven x) → (subjectivelyHistorical
      x)) → (∀ (x : X), (learnedWolffianSystem x) → (objectivelyRational x)) → (∃ (x : X),
      (learnedWolffianSystem x)) → ∃ (x : X), (learnedWolffianSystem x) ∧ (dependsOnWhatWasGiven
      x) ∧ (subjectivelyHistorical x) ∧ (objectivelyRational x) := by
  intro X learnedWolffianSystem dependsOnWhatWasGiven subjectivelyHistorical objectivelyRational learned historical rational ex
  obtain ⟨x,h⟩ := ex
  have b := learned x h
  exact ⟨x,h,b,historical x b,rational x h⟩
end PhilosophyLean.KantCritiques.KrV.CriticalUse

namespace PhilosophyLean.KantCritiques.KpV.Readings

/-- AA V 13. This is the supposition Kant attributes to Hume. Its role is to limit the
inference from mathematics to synthetic judgments in philosophy. -/
theorem theAnalyticReadingOfMathematics :
    ∀ (X : Type) (mathematical analytic apodictic synthetic : X → Prop), (∀ (x : X), (mathematical
      x) → (analytic x)) → (∀ (x : X), (mathematical x) → (analytic x) → (apodictic x)) → (∀ (x :
      X), (analytic x) → ¬synthetic x) → ∀ (x : X), (mathematical x) → (apodictic x) ∧ ¬synthetic
      x := by
  intro X mathematical analytic apodictic synthetic analysis certainty exclusive x m
  have h := analysis x m
  exact ⟨certainty x m h,exclusive x h⟩

/- 第41、44–45页。若无上级能力，只排除了某类动机。 -/
theorem lowerSurvives :
    ∃ d : Deed, (¬ Worth d) ∧ d.conforms ∧ HappinessMotive d := by
  let d : Deed := ⟨True,fun g => g = .matter,⟨.matter,rfl⟩⟩
  exact ⟨d,noVirtueFromHappiness (x := d) rfl,True.intro,rfl⟩

/- 113页。取同为「道德法则」的两个表象，比较按形式与按其可喜性决定。 -/
theorem lawAsPleasure {A I : Type} (l : Legislation A I)
    (law : Universal l.valid) (pleases : A → I → Prop)
    (contingent : Material pleases) : ¬ (∀ a i, l.valid a i → pleases a i) :=
  fun h => objectFirst l h contingent law

/-- AA V 104–105. Kant names the subject in the first person. -/
theorem theAgentAndUnconditionedCausality :
    ∀ (unconditionedCausality freedom belongsToSensibleWorld : Prop), (unconditionedCausality →
      freedom) → unconditionedCausality → belongsToSensibleWorld → freedom ∧
      belongsToSensibleWorld := by
  intro unconditionedCausality freedom belongsToSensibleWorld capacity cause sensible
  exact ⟨capacity cause,sensible⟩

/-- AA V 120–121. The practical source is a necessary interest of pure reason. -/
theorem speculativeReasonAndPracticalInterest :
    ∀ (X : Type) (necessarilyPractical compatible toBeAccepted toBeConnected : X → Prop), (∀ (x :
      X), (necessarilyPractical x) → (compatible x) → (toBeAccepted x)) → (∀ (x : X),
      (toBeAccepted x) → (toBeConnected x)) → ∀ (x : X), (necessarilyPractical x) → (compatible x)
      → (toBeConnected x) := by
  intro X necessarilyPractical compatible toBeAccepted toBeConnected receive connect x a b
  exact connect x (receive x a b)

/- 225–226、257、259、261–263页。用接受范围的收缩来表示
   主观理由的作用。基础集合只选满足实践目标的情形。 -/
def Fitting {W : Type} (p : Project W) (o : Order W) (w : W) :=
  p.speculative w ∧ Complete o w

theorem selection {W : Type} (p : Project W) (o : Order W)
    (fit : Need p (Complete o))
    (need : Need p o.throughAuthor) :
    (∃ w, Fitting p o w ∧ o.throughAuthor w) ∧
    (∀ w, Fitting p o w → ¬ o.throughAuthor w → ¬ p.admissible w) := by
  obtain ⟨a,h⟩ := p.consistent
  exact ⟨⟨a,⟨p.noConflict a h,fit a h⟩,need a h⟩,fun w _ n a => n (need w a)⟩

/-- AA V 145–146. The command applies to the moral end. -/
theorem voluntaryAssent :
    ∀ (X : Type) (practicalFaith helpsMoralEnd voluntary commanded : X → Prop), (∀ (x : X),
      (practicalFaith x) → (helpsMoralEnd x)) → (∀ (x : X), (practicalFaith x) → (voluntary x)) →
      (∀ (x : X), (practicalFaith x) → ¬commanded x) → ∀ (x : X), (practicalFaith x) →
      (helpsMoralEnd x) ∧ (voluntary x) ∧ ¬commanded x := by
  intro X practicalFaith helpsMoralEnd voluntary commanded helps freely scope x h
  exact ⟨helps x h,freely x h,scope x h⟩

/- 第283–286页。S 是情境，辨认纯粹性与身体力行分开记。
   只有增加行动者采纳榜样之根据的条件，才可从判断到行动价值。 -/
theorem admiration {S : Type} (exemplar act : S → Deed)
    (seen : ∀ s, Worth (exemplar s)) (conforms : ∀ s, (act s).conforms)
    (copy : ∀ s, (act s).motive = (exemplar s).motive) : ∀ s, Worth (act s) := by
  intro s
  refine ⟨conforms s,?_⟩
  rw [copy s]
  exact (seen s).2

/-- AA V 160. Kant uses the Latin phrase laudatur et alget in discussing the exercise of
judgment. -/
theorem admirationAndSeekingVirtue :
    ∀ (X : Type) (admired activelySought : X → Prop), (∃ (x : X), (admired x) ∧ ¬activelySought x)
      → ¬(∀ (x : X), (admired x) → (activelySought x)) := by
  intro X admired activelySought ex all
  obtain ⟨x,a,n⟩ := ex
  exact n (all x a)

end PhilosophyLean.KantCritiques.KpV.Readings

namespace PhilosophyLean.KantCritiques.KU.Teleology

/- §§61–63，给定目标的实现以某物为条件，才可沿依赖链反推。
   同时有用不满足这一要求。下列形式只追踪条件，不赋予目的以存在。 -/
theorem commonConstruction {Shape Task : Type} (fits : Shape → Task → Prop)
    (selected : Task → Prop) (s : Shape) (every : ∀ t, fits s t)
    (none : ∀ t, ¬ selected t) :
    (∀ t, ∃ x, fits x t) ∧ ¬ (∃ t, selected t ∧ fits s t) :=
  ⟨fun t => ⟨s,every t⟩,fun ⟨t,h,_⟩ => none t h⟩

theorem requiredMeans {X W : Type} {use : X → X → Prop} (present : W → X → Prop)
    (necessary : ∀ x y, use x y → ∀ w, present w y → present w x)
    {x y n} (path : KrV.Steps use x n y) :
    ∀ w, present w y → present w x := by
  induction path with
  | beginAt => exact fun _ h => h
  | more _ edge ih => exact fun w h => ih w (necessary _ _ edge w h)

/-- AA V 367–368. The receding sea left sand favourable to spruce trees. Given the rule that
assuming these forests to be an end of nature entails judging the sand a relative end, making
that assumption adds this relative judgment to the two facts. -/
theorem sandAndSpruce :
    ∀ (seaLeftSand benefitsSpruceTrees spruceForestsAssumedAsEnd sandJudgedRelativeEnd :
      Prop), (spruceForestsAssumedAsEnd → sandJudgedRelativeEnd) → seaLeftSand →
      benefitsSpruceTrees → spruceForestsAssumedAsEnd → seaLeftSand ∧ benefitsSpruceTrees ∧
      sandJudgedRelativeEnd := by
  intro seaLeftSand benefitsSpruceTrees spruceForestsAssumedAsEnd sandJudgedRelativeEnd h a b n
  exact ⟨a,b,h n⟩

/- §§64–67。前文的 Organized 对任一部分只要求存在另一部分与之互成。
   检验能否由此断定每个部分的形成均在同一网络里。 -/
def pairs : Product (Bool × Bool) :=
  ⟨fun _ => True, fun x y => x.1 = y.1 ∧ x.2 ≠ y.2, fun _ _ => False⟩

def Together {X : Type} (p : Product X) :=
  ∀ x y, x ≠ y → Contributes p x y

theorem separated : Organized pairs ∧ ¬ Together pairs := by
  constructor
  · refine ⟨fun _ => True.intro,?_⟩
    rintro ⟨a,b⟩
    have diff : (!b) ≠ b := by cases b <;> decide
    refine ⟨(a,!b),fun e => diff (congrArg Prod.snd e),?_,?_⟩
    · exact ⟨0,.more .beginAt ⟨rfl,Ne.symm diff⟩⟩
    · exact ⟨0,.more .beginAt ⟨rfl,diff⟩⟩
  · have stay : ∀ x n y, KrV.Steps pairs.forms x n y → x.1 = y.1 := by
      intro x n y p
      induction p with
      | beginAt => rfl
      | more _ edge ih => exact ih.trans edge.1
    intro h
    obtain ⟨_,p⟩ := h (false,false) (true,false) (by decide)
    exact Bool.noConfusion (stay _ _ _ p)

theorem strengthened {X : Type} {p : Product X}
    (service : ∀ x, p.serves x) (others : ∀ x : X, ∃ y, y ≠ x)
    (net : Together p) :
    Organized p ∧ ∀ x, ∃ y, p.forms x y := by
  have org : Organized p := by
    refine ⟨service,?_⟩
    intro x
    obtain ⟨y,ne⟩ := others x
    exact ⟨y,ne,net x y (Ne.symm ne),net y x ne⟩
  exact ⟨org,fun x => (formativeRole org x).2⟩

/- §68、§73。将「只能根据乙来证成甲」写为论证树的一条规则。
   排除独立证据时两条反向规则不能提供有限论证。 -/
inductive Warrant (independent : Bool → Prop) : Bool → Prop
  | evidence {b} : independent b → Warrant independent b
  | infer {b} : Warrant independent b → Warrant independent (!b)

theorem circular {independent : Bool → Prop} {b}
    (d : Warrant independent b) : ∃ x, independent x := by
  induction d with
  | evidence h => exact ⟨_,h⟩
  | infer _ ih => exact ih

/- §§69–71、§75。若把第一准则读成总有一种足以说明的机制，
   第二准则及组织实例使它失败。反思读法可以在同一研究方案中成立。 -/
theorem twoReadings (q : Inquiry Bool) :
    (∀ d, q.investigate d) ∧ (∃ d, q.ends d ∧ ¬ q.sufficient d) ∧
    ¬ (∀ d, q.sufficient d) := by
  have h := reflectiveMaxims q reciprocalOrganization
  exact ⟨q.mechanism,⟨_,h.2⟩,fun all =>
    constitutiveConflict q.sufficient all ⟨_,h.2.2⟩⟩

/-- AA V 390–394. If common origin supplies unity of ground and unity alone does not entail
intention, the account gives unity without that inference. -/
theorem unityAndIntention :
    ∀ (unityOfSource intentionFollowsByItself unityOfGround : Prop), (unityOfSource →
      unityOfGround) → unityOfSource → (¬intentionFollowsByItself) → unityOfGround ∧
      ¬intentionFollowsByItself := by
  intro unityOfSource intentionFollowsByItself unityOfGround h a n
  exact ⟨h a,n⟩

/-- AA V 405–408. If intuitive understanding would start from intuition of the whole,
excluding this contingency of the combination of parts, both hold on that supposition. -/
theorem intuitionOfTheWhole :
    ∀ (X : Type) (intuitiveUnderstanding startsFromWhole contingentCombination : X → Prop), (∀ (x
      : X), (intuitiveUnderstanding x) → (startsFromWhole x)) → (∀ (x : X), (startsFromWhole x) →
      ¬contingentCombination x) → ∀ (x : X), (intuitiveUnderstanding x) → (startsFromWhole x) ∧
      ¬contingentCombination x := by
  intro X intuitiveUnderstanding startsFromWhole contingentCombination h j x a
  exact ⟨h x a,j x (h x a)⟩

theorem finiteIsNotAll :
    ∃ (discursive needsIdea : Bool → Prop), (∃ i, discursive i) ∧
      (∀ i, discursive i → needsIdea i) ∧ ¬ (∀ i, needsIdea i) :=
  ⟨fun i => i = true,fun i => i = true,⟨true,rfl⟩,fun _ h => h,
    fun h => Bool.noConfusion (h false)⟩

/-- AA V 410–414. If organized products call for mechanical inquiry and teleological
reflection, they call for both maxims. -/
theorem concurrentInquiry :
    ∀ (X : Type) (organizedProduct investigateMechanism employTeleology : X → Prop), (∀ (x : X),
      (organizedProduct x) → (investigateMechanism x)) → (∀ (x : X), (organizedProduct x) →
      (employTeleology x)) → ∀ (x : X), (organizedProduct x) → (investigateMechanism x) ∧
      (employTeleology x) := by
  intro X organizedProduct investigateMechanism employTeleology h j x a
  exact ⟨h x a,j x a⟩

/- §§79–81。每步新形态的生成都只从已有组织出发。
   由最后一项回溯，不能用任意多的中间世代消除原初组织的前提。 -/
theorem predecessor {X : Type} (generation : Product X → Product X → Prop)
    (fromOrganized : ∀ d e, generation d e → Organized e → Organized d)
    {d e n} (series : KrV.Steps generation d n e) (org : Organized e) :
    ∀ x, ∃ y, d.forms x y := by
  have h : Organized d :=
    requiredMeans (fun (_ : Unit) => Organized)
      (fun a b edge _ => fromOrganized a b edge) series () org
  exact fun x => (formativeRole h x).2

theorem noWatchAncestor (generation : Product Bool → Product Bool → Prop)
    (fromOrganized : ∀ d e, generation d e → Organized e → Organized d) :
    ¬ ∃ n, KrV.Steps generation watch n reciprocalParts := by
  rintro ⟨n,h⟩
  obtain ⟨_,absurd⟩ := predecessor generation fromOrganized h reciprocalOrganization false
  exact absurd

/- §§82–84。反向观察食物链。若两个成员互为手段，
   链内无一能仅凭这一对关系成为不再有所依赖的终极目的。 -/
theorem reversal {X : Type} (requires : X → X → Prop)
    {x y} (ne : x ≠ y) (xy : requires x y) (yx : requires y x) :
    ¬ FinalEnd requires x ∧ ¬ FinalEnd requires y :=
  ⟨fun h => h ⟨y,Ne.symm ne,xy⟩,fun h => h ⟨x,ne,yx⟩⟩

/-- AA V 430–436. If discipline frees the will from domination by desires and that removes an
obstacle to choosing ends, discipline supplies both release and scope for choice. -/
theorem disciplineOfDesire :
    ∀ (X : Type) (discipline freedFromDespotismOfDesire canChooseEnds : X → Prop), (∀ (x : X),
      (discipline x) → (freedFromDespotismOfDesire x)) → (∀ (x : X), (freedFromDespotismOfDesire
      x) → (canChooseEnds x)) → ∀ (x : X), (discipline x) → (freedFromDespotismOfDesire x) ∧
      (canChooseEnds x) := by
  intro X discipline freedFromDespotismOfDesire canChooseEnds h j x a
  exact ⟨h x a,j x (h x a)⟩

/-- AA V 430–436. If culture requires a further end while a given final end requires none,
culture fails the final-end condition and differs from that end. -/
theorem cultureAndFinalEnd :
    ∀ (X : Type) (requires : X → X → Prop) (culture finalPurpose : X), (∃ (y : X), y ≠ culture ∧ (requires
      culture y)) → (FinalEnd requires finalPurpose) → ¬FinalEnd requires culture ∧ culture ≠
      finalPurpose := by
  intro X requires culture finalPurpose cond uncond
  exact ⟨fun h => h cond,fun eq => uncond (eq ▸ cond)⟩

/-- AA V 438–439. If properties inferred from effects must be revealed in experience and those
beyond experience are not revealed there, the latter cannot be inferred on these grounds. -/
theorem limitsOfObservedEffects :
    ∀ (X : Type) (inferredFromEffects revealedInExperience beyondExperience : X → Prop), (∀ (x :
      X), (inferredFromEffects x) → (revealedInExperience x)) → (∀ (x : X), (beyondExperience x) →
      ¬revealedInExperience x) → ∀ (x : X), (beyondExperience x) → ¬inferredFromEffects x := by
  intro X inferredFromEffects revealedInExperience beyondExperience h j x c a
  exact j x c (h x a)

/-- AA V 443–445. If the world cause knows everything, no inward disposition is hidden from
it. -/
theorem innermostDispositions :
    ∀ (X : Type) (aDisposition known : X → Prop), (∀ (x : X), (known x)) → ¬(∃ (x : X),
      (aDisposition x) ∧ ¬known x) := by
  intro X aDisposition known allKnown ex
  obtain ⟨x,_,n⟩ := ex
  exact n (allKnown x)

/-- AA V 443–445. If conceiving the cause as omnipotent gives it power to order all nature and
hence to suit nature to the highest end, the conception includes both powers. -/
theorem powerOverNature :
    ∀ (conceivedAsOmnipotent canOrderAllNature canConformToEnd : Prop), (conceivedAsOmnipotent →
      canOrderAllNature) → (canOrderAllNature → canConformToEnd) → conceivedAsOmnipotent →
      canOrderAllNature ∧ canConformToEnd := by
  intro conceivedAsOmnipotent canOrderAllNature canConformToEnd h j a
  exact ⟨h a,j (h a)⟩

/-- AA V 452–453. Given an agent honouring the law while denying God and a future life and
seeking no private gain, honouring the law cannot universally imply refraining from denial of
God. -/
theorem uprightWithoutBelief :
    ∀ (X : Type) (esteemsLaw deniesGod deniesFutureLife seeksOwnAdvantage : X → Prop), (∃ (x : X),
      (esteemsLaw x) ∧ (deniesGod x) ∧ (deniesFutureLife x) ∧ ¬seeksOwnAdvantage x) → ¬(∀ (x : X),
      (esteemsLaw x) → ¬deniesGod x) := by
  intro X esteemsLaw deniesGod deniesFutureLife seeksOwnAdvantage giv
  obtain ⟨x,a,b,_,_⟩ := giv
  intro h
  exact h x a b

/-- AA V 452–453. If expectation of the final end requires an expectation of regular
cooperation which the agent lacks, occasional aid leaves that expectation of the end
unavailable. -/
theorem occasionalAid :
    ∀ (expectsFinalEnd expectsRegularCooperation occasionalAid : Prop), (expectsFinalEnd →
      expectsRegularCooperation) → (¬expectsRegularCooperation) → occasionalAid → occasionalAid ∧
      ¬expectsFinalEnd := by
  intro expectsFinalEnd expectsRegularCooperation occasionalAid h n c
  exact ⟨c,fun a => n (h a)⟩

/- §88。由任务推出拟议的效果与自然相容，另添作者条件才走第二步。 -/
theorem secondInference {W : Type} (p : KpV.Project W)
    (goal nature author : W → Prop)
    (task : KpV.Need p goal) (requiresAid : ∀ w, goal w → nature w)
    (onlyWay : ∀ w, p.admissible w → goal w → nature w → author w) :
    KpV.Need p nature ∧ KpV.Need p author ∧ (∃ w, p.speculative w ∧ author w) := by
  have n : KpV.Need p nature := fun w a => requiresAid w (task w a)
  have h : KpV.Need p author := fun w a => onlyWay w a (task w a) (n w a)
  exact ⟨n,h,KpV.primacy h⟩

/-- AA V 175–176. If the end prescribed by freedom ought to be realized in the sensible world
and this requires thinking nature compatible with it, both requirements hold for the end in
question. -/
theorem realizationInNature :
    ∀ (requiredByFreedom dueInSensibleWorld natureThinkableAsCompatible : Prop),
      (requiredByFreedom → dueInSensibleWorld) → (dueInSensibleWorld →
      natureThinkableAsCompatible) → requiredByFreedom → dueInSensibleWorld ∧
      natureThinkableAsCompatible := by
  intro requiredByFreedom dueInSensibleWorld natureThinkableAsCompatible h j a
  exact ⟨h a,j (h a)⟩

/-- AA V 464–465. If attributing identical human causality would carry over its sensible
conditions and the supersensible source lacks those conditions, identical causality cannot be
attributed in this way. -/
theorem analogyOfUnderstanding :
    ∀ (X : Type) (identicalCausality sameSensibleConditions supersensibleSource : X → Prop), (∀ (x
      : X), (identicalCausality x) → (sameSensibleConditions x)) → (∀ (x : X),
      (supersensibleSource x) → ¬sameSensibleConditions x) → ∀ (x : X), (supersensibleSource x) →
      ¬identicalCausality x := by
  intro X identicalCausality sameSensibleConditions supersensibleSource h j x c a
  exact j x c (h x a)

/-- AA V 461–462. If proof must at least contribute to conviction and that requires an
objectively valid ground, genuine proof meets both requirements. -/
theorem convictionAndProof :
    ∀ (X : Type) (genuineProof contributesToConviction objectiveGround : X → Prop), (∀ (x : X),
      (genuineProof x) → (contributesToConviction x)) → (∀ (x : X), (contributesToConviction x) →
      (objectiveGround x)) → ∀ (x : X), (genuineProof x) → (contributesToConviction x) ∧
      (objectiveGround x) := by
  intro X genuineProof contributesToConviction objectiveGround h j x a
  exact ⟨h x a,j x (h x a)⟩

/-- AA V 461–462. If arbitrary completion gives only a subjective ground and proof excludes a
merely subjective ground, such completion cannot itself constitute proof. -/
theorem arbitraryCompletion :
    ∀ (X : Type) (restsOnArbitraryCompletion merelySubjective genuineProof : X → Prop), (∀ (x :
      X), (restsOnArbitraryCompletion x) → (merelySubjective x)) → (∀ (x : X), (genuineProof x) →
      ¬merelySubjective x) → ∀ (x : X), (restsOnArbitraryCompletion x) → ¬genuineProof x := by
  intro X restsOnArbitraryCompletion merelySubjective genuineProof h j x a c
  exact j x c (h x a)

/- §91。历史信任经中介逐次回溯至可经验见证，
   和实践所需而理论不可决定的事项有不同的凭据。 -/
theorem historical {S : Type} (firsthand reports : S → Prop) (relays : S → S → Prop)
    (source : ∀ x, firsthand x → reports x)
    (faithful : ∀ x y, relays x y → reports x → reports y)
    {x y n} (chain : KrV.Steps relays x n y) (first : firsthand x) :
    reports y ∧ ∃ z, firsthand z := by
  refine ⟨?_,⟨x,first⟩⟩
  induction chain with
  | beginAt => exact source _ first
  | more _ edge ih => exact faithful _ _ edge ih

/-- AA V 478–479. If no visible trace of organization leaves this physical corroboration
unavailable, the stipulated absence of traces together with the moral ground gives that ground
without such corroboration. -/
theorem moralArgumentWithoutTraces :
    ∀ (lacksManifestOrganization physicalSupportAvailable moralGround : Prop),
      (lacksManifestOrganization → ¬physicalSupportAvailable) → lacksManifestOrganization →
      moralGround → moralGround ∧ ¬physicalSupportAvailable := by
  intro lacksManifestOrganization physicalSupportAvailable moralGround h a c
  exact ⟨c,h a⟩

end PhilosophyLean.KantCritiques.KU.Teleology

namespace PhilosophyLean.KantCritiques.KrV.Opposition
/- 二律背反第七节。把共同限定与所断定的规定分开。
有气味为 D，好闻为 P。“不好闻”有两种可能的辖域。 -/
theorem neither (D P : Prop) :
    (¬(D ∧ P) ∧ ¬(D ∧ ¬P)) ↔ ¬D := by
  constructor
  · exact fun h d => h.2 ⟨d,fun p => h.1 ⟨d,p⟩⟩
  · exact fun h => ⟨fun x => h x.1,fun x => h x.1⟩

theorem shift {X : Type} (D P : X → Prop) (x : X) (absent : ¬D x) :
    ¬(∀ y, D y ∧ P y) ∧ (∃ y, ¬(D y ∧ P y)) ∧ ¬(D x ∧ ¬P x) :=
  ⟨fun h => absent (h x).1, ⟨x,fun h => absent h.1⟩,fun h => absent h.1⟩

/-- 在所有有气味的身体都好闻的情形，一个没有气味的身体足以
否定全称判断，却不能见证“有某个身体散发不好闻的气味”。 -/
theorem counterexample :
    ∃ D P : Bool → Prop, (∃ x, D x ∧ P x) ∧
      (∃ y, ¬(D y ∧ P y)) ∧ ¬(∃ z, D z ∧ ¬P z) :=
  ⟨fun x => x = true,fun x => x = true,⟨true,rfl,rfl⟩,
    ⟨false,fun h => Bool.false_ne_true h.1⟩,fun ⟨_,d,np⟩ => np d⟩

/-- 只有把有限、无限读作同一可定量条件下的互补规定，
上述否定辖域的分析才直接适用。对立双方都不成立恰等于
撤掉这个条件。论证本身没有提供撤掉条件的独立理由。 -/
theorem magnitude (whole infinite finite split : Prop)
    (large : infinite ↔ whole ∧ split) (small : finite ↔ whole ∧ ¬split) :
    (¬infinite ∧ ¬finite) ↔ ¬whole := by
  rw [large,small]
  exact neither _ _

end PhilosophyLean.KantCritiques.KrV.Opposition

namespace PhilosophyLean.KantCritiques.KrV.Postulates

open APath1781 Analogies1781

/-- AA IV 146. The failure of construction for two straight lines and the absence of a
contradiction in the concepts are Kant’s premises. -/
theorem figureEnclosedByTwoStraightLines :
    ∀ (freeOfContradiction possibleFigure constructibleInSpace : Prop), (possibleFigure →
      constructibleInSpace) → (¬constructibleInSpace) → freeOfContradiction → freeOfContradiction
      ∧ ¬possibleFigure := by
  intro freeOfContradiction possibleFigure constructibleInSpace required impossible concepts
  exact ⟨concepts,fun h => impossible (required h)⟩

/- A223–224，A239–240。可行的构造步骤若确实也可作把握的步骤，
   给定构造便给出同形的把握可能性。只要求在该构造所用步骤上
   相符，未保证感性材料已经出现。 -/
theorem sharedSynthesis {X : Type} (draw grasp : X → X → Prop)
    (same : ∀ x y, draw x y → grasp x y)
    {start stop : X} {n : Nat} (made : Steps draw start n stop) :
    Steps grasp start n stop := by
  induction made with
  | beginAt => exact .beginAt
  | more _ e ih => exact .more ih (same _ _ e)

/- A225–226。以实际知觉为起点，每一步须有经验依据。这里只检验
   形合法性和断言的可靠性如何共同传递。edge 的方向是认识方向。 -/
theorem mediated {R : Type} {s : Sensibility R} (p : Perception s)
    (edge : R → R → Prop) (existsIn : R → Prop)
    (route : ∀ x y, p.path x y → Influence edge x y)
    (seen : ∀ x, p.perceived x → existsIn x)
    (sound : ∀ x y, existsIn x → Framed s x → edge x y → existsIn y ∧ Framed s y)
    {y : R} (claim : Actual p y) : existsIn y ∧ Framed s y := by
  have base : ∀ x, p.perceived x → existsIn x ∧ Framed s x :=
    fun x h => ⟨seen x h,forms s (p.receives x h)⟩
  rcases claim with h | ⟨x,h,path⟩
  · exact base y h
  · obtain ⟨n,steps⟩ := route x y path
    have lift : ∀ m z, Steps edge x m z → existsIn z ∧ Framed s z := by
      intro m z chain
      induction chain with
      | beginAt => exact base x h
      | more _ e ih => exact sound _ _ ih.1 ih.2 e
    exact lift _ _ steps

/-- AA IV 149. The identification of the connection in this physical example is supplied by
the first premise. -/
theorem perceptionOfDrawnFilings :
    ∀ (filingsPerceived connectedByAnalogies existenceKnown immediatePerception : Prop),
      (filingsPerceived → connectedByAnalogies) → (connectedByAnalogies → existenceKnown) →
      filingsPerceived → (¬immediatePerception) → existenceKnown ∧ ¬immediatePerception := by
  intro filingsPerceived connectedByAnalogies existenceKnown immediatePerception connection infer seen inaccessible
  exact ⟨infer (connection seen),inaccessible⟩

/-- AA IV 149–150. The conclusion retains Kant’s supposition about our organs in the magnetic
example. -/
theorem coarsenessOfTheSenses :
    ∀ (finerSenses empiricalConnection directIntuition lawsOfSensibility : Prop), (finerSenses ∧
      empiricalConnection ∧ lawsOfSensibility → directIntuition) → empiricalConnection →
      lawsOfSensibility → finerSenses → directIntuition := by
  intro finerSenses empiricalConnection directIntuition lawsOfSensibility conditional connection laws fine
  exact conditional ⟨fine,connection,laws⟩

/-- AA III 23. The premise puts the variation on the side of the representation and the
permanence on that of its object. -/
theorem representationOfSomethingPermanent :
    ∀ (R X : Type) (refers : R → X → Prop) (changing : R → Prop) (permanent : X → Prop), (∃ (r :
      R) (x : X), (changing r) ∧ (refers r x) ∧ (permanent x)) → ¬(∀ (r : R) (x : X), (refers r x)
      → (permanent x) → ¬changing r) := by
  intro R X refers changing permanent instanceGiven universal
  obtain ⟨r,x,h,l,p⟩ := instanceGiven
  exact universal r x l p h

/-- AA III 23, III 191–192. The occurrence of a permanent referent is taken from the first
step of the proof. Its exclusion from what is in me is a further premise. -/
theorem innerExperienceAndOuterPerception :
    ∀ (X : Type) (perceivedPermanent inMe outsideMe : X → Prop), (∀ (x : X), (perceivedPermanent
      x) → ¬inMe x) → (∀ (x : X), (perceivedPermanent x) ∧ ¬inMe x → (outsideMe x)) → (∃ (x : X),
      (perceivedPermanent x)) → ∃ (x : X), (perceivedPermanent x) ∧ (outsideMe x) := by
  intro X perceivedPermanent inMe outsideMe excluded external ex
  obtain ⟨x,h⟩ := ex
  exact ⟨x,h,external x ⟨h,excluded x h⟩⟩

/-- AA III 193. The assertion about earlier perception gives the origin of the material used
by imagination. -/
theorem materialsOfADream :
    ∀ (X : Type) (dreamImage derivesFromPriorPerception presupposesOuterExperience : X → Prop), (∀
      (x : X), (dreamImage x) → (derivesFromPriorPerception x)) → (∀ (x : X),
      (derivesFromPriorPerception x) → (presupposesOuterExperience x)) → ∀ (x : X), (dreamImage x)
      → (derivesFromPriorPerception x) ∧ (presupposesOuterExperience x) := by
  intro X dreamImage derivesFromPriorPerception presupposesOuterExperience material condition x h
  exact ⟨material x h,condition x (material x h)⟩

/- A226–228。将 A218 的关系限定为前一状态依经验律规定后一状态。
   若把发生理解为此前缺席，常住者自身就不能是这种后件。 -/
theorem eventOnly {X W : Type} (real : W → X → Prop) (allowed : W → X → Prop)
    (law : X → X → Prop) (present : Nat → X → Prop)
    (formal : ∀ w x, real w x → allowed w x)
    (valid : ∀ x y, law x y → Necessary (fun w => real w x → real w y))
    (begins : ∀ x y, law x y → ∃ i j, i < j ∧ ¬ present i y ∧ present j y)
    {w : W} {y : X} (h : GivenNecessity real law w y) :
    real w y ∧ allowed w y ∧ ¬ Lasts present y := by
  obtain ⟨r,a⟩ := postulatesAtOpening real allowed law formal valid h
  obtain ⟨x,_,e⟩ := h
  obtain ⟨i,_,_,no,_⟩ := begins x y e
  exact ⟨r,a,fun fixed => no (fixed i)⟩

/- A230–232。特称换位要求非空，且即使非空也无严格包含。 -/
theorem conversion {X : Type} (real possible : X → Prop)
    (fits : ∀ x, real x → possible x) :
    (∃ x, possible x ∧ real x) ↔ ∃ x, real x :=
  ⟨fun ⟨x,_,h⟩ => ⟨x,h⟩,fun ⟨x,h⟩ => ⟨x,fits x h,h⟩⟩

theorem equalFields :
    ∃ (real possible : Bool → Prop),
      (∀ x, real x → possible x) ∧ (∃ x, possible x ∧ real x) ∧
      ¬ ∃ x, possible x ∧ ¬ real x :=
  ⟨fun x => x = true,fun x => x = true,fun _ h => h,⟨true,rfl,rfl⟩,
    fun ⟨_,p,n⟩ => n p⟩

/-- AA III 199. The negative premise concerns the proof of possibility at that time. It does
not deny the possibility. -/
theorem contingencyOfTheEarlierMotion :
    ∀ (laterRest earlierMotion proofOfContingency establishesRestThen : Prop), (proofOfContingency
      → establishesRestThen) → earlierMotion → laterRest → (¬establishesRestThen) → earlierMotion
      ∧ laterRest ∧ ¬proofOfContingency := by
  intro laterRest earlierMotion proofOfContingency establishesRestThen criterion motion rest missing
  exact ⟨motion,rest,fun p => missing (criterion p)⟩

end PhilosophyLean.KantCritiques.KrV.Postulates

namespace PhilosophyLean.KantCritiques.KpV.Empiricism

/-- AA V 13–14. Kant locates a remaining touchstone in mathematics in his account of Hume. -/
theorem mathematicsAsATouchstone :
    ∀ (unrestrictedEmpiricism allowsPriorPrinciples hasTouchstone : Prop), (unrestrictedEmpiricism
      → ¬allowsPriorPrinciples) → (hasTouchstone → allowsPriorPrinciples) → unrestrictedEmpiricism
      → ¬hasTouchstone := by
  intro unrestrictedEmpiricism allowsPriorPrinciples hasTouchstone excludes needs empiricism criterion
  exact excludes empiricism (needs criterion)

/-- AA V 13–14. Kant presents a conflict between the demonstrated divisibility of space and
the extension of empiricism to all principles. -/
theorem divisibilityAndGeneralEmpiricism :
    ∀ (admitsProof allowsInfiniteDivision generalEmpiricism : Prop), (admitsProof →
      allowsInfiniteDivision) → (generalEmpiricism → ¬allowsInfiniteDivision) → admitsProof →
      allowsInfiniteDivision ∧ ¬generalEmpiricism := by
  intro admitsProof allowsInfiniteDivision generalEmpiricism proof excludes math
  have d := proof math
  exact ⟨d,fun e => excludes e d⟩

/-- AA V 20–21. The qualification concerning practical correctness is explicit in Kant’s
example of the prohibition of a deceitful promise. -/
theorem prohibitionOfFalsePromises :
    ∀ (X : Type) (categorical practicallyCorrect practicalLaw concernsWill : X → Prop), (∀ (x :
      X), (categorical x) → (practicallyCorrect x) → (practicalLaw x)) → (∀ (x : X), (practicalLaw
      x) → (concernsWill x)) → ∀ (x : X), (categorical x) → (practicallyCorrect x) → (practicalLaw
      x) ∧ (concernsWill x) := by
  intro X categorical practicallyCorrect practicalLaw concernsWill law will x cat right
  have h := law x cat right
  exact ⟨h,will x h⟩

end PhilosophyLean.KantCritiques.KpV.Empiricism

namespace PhilosophyLean.KantCritiques.KU.NaturalEnds

open KrV.APath1781

/-- AA V 362–363. If two distinct problems can each be solved using the circle, a single
figure serves two distinct problems. -/
theorem oneCircleManyProblems :
    ∀ (P F : Type) (solves : F → P → Prop) (circle : F) (p q : P), p ≠ q → (solves circle p) →
      (solves circle q) → (∃ (f : F), ∃ (x y : P), x ≠ y ∧ (solves f x) ∧ (solves f y)) := by
  intro P F solves circle p q ne a b
  exact ⟨circle,p,q,ne,a,b⟩

/- §63。每一次上溯都检查不可缺少性。必要手段的串联不需要把
   末项已是自然目的写入关系。 -/
theorem neededAlong {X W : Type} (existsAt : W → X → Prop) (needs : X → X → Prop)
    (required : ∀ a b, needs a b → ∀ w, existsAt w a → existsAt w b)
    {x y : X} {n : Nat} (chain : KrV.Steps needs x n y) :
    ∀ w, existsAt w x → existsAt w y := by
  induction chain with
  | beginAt => exact fun _ h => h
  | more _ e ih => exact fun w h => required _ _ e w (ih w h)

/-- AA V 367–368. An absolute teleological judgment based on usefulness would require
establishing that the beneficiary’s existence is itself an end of nature. If mere study of
nature cannot establish this, it cannot warrant that absolute judgment on the basis of
usefulness. -/
theorem necessityOfBeneficiary :
    ∀ (X : Type) (absoluteJudgmentWarranted beneficiaryEstablishedAsEnd mereStudyOfNature : X → Prop),
      (∀ (x : X), (absoluteJudgmentWarranted x) → (beneficiaryEstablishedAsEnd x)) → (∀ (x : X),
      (mereStudyOfNature x) → ¬beneficiaryEstablishedAsEnd x) → ∀ (x : X),
      (mereStudyOfNature x) → ¬absoluteJudgmentWarranted x := by
  intro X absoluteJudgmentWarranted beneficiaryEstablishedAsEnd mereStudyOfNature h j x c a
  exact j x c (h x a)

/- §§64–65。种的延续可以有严格的生成次序。由同种不能得到同一个体。 -/
theorem treeLine {X K : Type} (kind : X → K) (born : X → X → Prop)
    (date : X → Nat) (order : ∀ a b, born a b → date a < date b)
    (like : ∀ a b, born a b → kind a = kind b)
    {a b : X} {n : Nat} (p : KrV.Steps born a n b) :
    kind a = kind b ∧ date a + n ≤ date b := by
  induction p with
  | beginAt => exact ⟨rfl,Nat.le_refl _⟩
  | more _ e ih => exact ⟨ih.1.trans (like _ _ e),Nat.lt_of_le_of_lt ih.2 (order _ _ e)⟩

/- §§65–66。旧 Organized 只问各自有无伙伴。两对互不相干的部分
   可以通过这一检验，仍无法凭自己的形成关系连成一个整体。 -/
def pairs : Product (Bool × Bool) :=
  ⟨fun _ => True,fun a b => a.1 = b.1 ∧ a.2 ≠ b.2,fun _ _ => False⟩

theorem twoPairs :
    Organized pairs ∧ ¬ Contributes pairs (false,false) (true,true) := by
  constructor
  · refine ⟨fun _ => ⟨⟩,?_⟩
    intro x
    obtain ⟨i,j⟩ := x
    have d : (!j) ≠ j := by cases j <;> decide
    exact ⟨(i,!j),fun e => d (congrArg Prod.snd e),
      ⟨0,.more .beginAt ⟨rfl,Ne.symm d⟩⟩,⟨0,.more .beginAt ⟨rfl,d⟩⟩⟩
  · exact KrV.Analogies1781.noPassage pairs.forms (fun x => x.1 = false)
      (fun _ _ h e => e.1.symm.trans h) rfl Bool.noConfusion

/- 以任意两项可经中介形成相联作为较强的解释。对任意真部分，
   从内向外必须有一步穿出。这里不要求任意两项直接互生。 -/
theorem crossing {X : Type} (d : Product X)
    (whole : ∀ x y, x ≠ y → Contributes d x y)
    (part : X → Prop) (inside : ∃ x, part x) (outside : ∃ y, ¬ part y) :
    ¬ ∀ a b, part a → d.forms a b → part b := by
  obtain ⟨x,h⟩ := inside
  obtain ⟨y,k⟩ := outside
  exact fun closed => KrV.Analogies1781.noPassage d.forms part closed h k
    (whole x y (fun e => k (e ▸ h)))

end PhilosophyLean.KantCritiques.KU.NaturalEnds



namespace PhilosophyLean.KantCritiques.KrV.FirstConflict

open Analogies1781 APath1781

/-- AA III 294. Treating an elapsed infinite series as a completed successive synthesis is a
premise of the thesis. -/
theorem successionAndTheFirstThesis :
    ∀ (hasBeginning infiniteSeriesElapsed completedBySuccessiveSynthesis : Prop), (¬hasBeginning →
      infiniteSeriesElapsed) → (infiniteSeriesElapsed → completedBySuccessiveSynthesis) →
      (infiniteSeriesElapsed → ¬completedBySuccessiveSynthesis) → ¬¬hasBeginning := by
  intro hasBeginning infiniteSeriesElapsed completedBySuccessiveSynthesis series elapsed endless no
  have inf := series no
  exact endless inf (elapsed inf)

/-- AA III 294, 298. The reconstruction keeps the mode of synthesis fixed. -/
theorem infinityOfASeries :
    ∀ (X : Type) (infiniteSeries canFinishSynthesis alreadyCompleted : X → Prop), (∀ (x : X),
      (infiniteSeries x) → ¬canFinishSynthesis x) → (∀ (x : X), (alreadyCompleted x) →
      (canFinishSynthesis x)) → ∀ (x : X), (infiniteSeries x) → ¬alreadyCompleted x := by
  intro X infiniteSeries canFinishSynthesis alreadyCompleted infinite completed x h c
  exact infinite x h (completed x c)

/-- AA III 294. The point of the note is the availability of a whole in intuition without
successive measurement of its parts. -/
theorem aWholeGivenThroughLimits :
    ∀ (X : Type) (enclosedByLimits excludesAnythingFurther completenessDetermined : X → Prop), (∀
      (x : X), (enclosedByLimits x) → (excludesAnythingFurther x)) → (∀ (x : X),
      (excludesAnythingFurther x) → (completenessDetermined x)) → ∀ (x : X), (enclosedByLimits x)
      → (excludesAnythingFurther x) ∧ (completenessDetermined x) := by
  intro X enclosedByLimits excludesAnythingFurther completenessDetermined enclosed complete x h
  exact ⟨enclosed x h,complete x (enclosed x h)⟩

/-- AA III 294, 296, 298. The inference belongs to the spatial thesis. It turns on how
totality can be represented in the absence of limits. -/
theorem theSpatialPartOfTheThesis :
    ∀ (infiniteAggregate givenAsWhole completionRepresented completionPossible : Prop),
      (infiniteAggregate ∧ givenAsWhole → completionRepresented) → (completionRepresented →
      completionPossible) → (infiniteAggregate → ¬completionPossible) → infiniteAggregate →
      ¬givenAsWhole := by
  intro infiniteAggregate givenAsWhole completionRepresented completionPossible whole possible infinity inf given
  exact infinity inf (possible (whole ⟨inf,given⟩))

/- A427、433，B 11559–11568。取 t 为所选开端。若先前空时中还有
   一个候选点 u，且两者此前可用的根据相同，则任何单凭这种根据
   已足以令世界存在的规则在 u 处也触发。无差别只针对所选描述。 -/
def Begins {T : Type} (prior : T → T → Prop) (world : T → Prop) (t : T) :=
  world t ∧ (∃ u, prior u t) ∧ ∀ u, prior u t → ¬ world u

theorem temporalAntithesis {T K : Type} (prior : T → T → Prop)
    (world : T → Prop) (conditions : T → K)
    (same : ∀ u t, prior u t → (∀ v, prior v t → ¬ world v) →
       conditions t = conditions u)
    (law : ∀ t, Begins prior world t → HasGround conditions world t) :
    ¬ ∃ t, Begins prior world t := by
  intro ⟨t,h⟩
  obtain ⟨u,e⟩ := h.2.1
  exact h.2.2 u e ((sufficientAt _ _ _).mp (law t h) u (same u t e h.2.2))

/-- AA III 295. The condition is a difference favoring existence over nonexistence in the
temporal part itself. -/
theorem noDistinguishingConditionInEmptyTime :
    ∀ (X : Type) (partOfEmptyTime distinguishesExistence beginningHere : X → Prop), (∀ (x : X),
      (partOfEmptyTime x) → ¬distinguishesExistence x) → (∀ (x : X), (beginningHere x) →
      (distinguishesExistence x)) → ∀ (x : X), (partOfEmptyTime x) → ¬beginningHere x := by
  intro X partOfEmptyTime distinguishesExistence beginningHere empty required t h start
  exact empty t h (required t start)

/-- AA III 295. In the antithesis of the first antinomy, no part of empty time offers a
condition favouring existence over nonexistence. The argument concerns the world as a whole and
allows series to begin within it. -/
theorem aBeginningOfTheWorld :
    ∀ (beginningOfWorld precedingTimeWithoutWorld emptyTimeBeforeWorld distinguishingCondition : Prop), (beginningOfWorld
      → precedingTimeWithoutWorld) → (precedingTimeWithoutWorld → emptyTimeBeforeWorld) →
      (emptyTimeBeforeWorld → ¬distinguishingCondition) → (beginningOfWorld → distinguishingCondition) → ¬beginningOfWorld := by
  intro beginningOfWorld precedingTimeWithoutWorld emptyTimeBeforeWorld distinguishingCondition definition empty uniform need h
  exact uniform (empty (definition h)) (need h)

/- A427、429、431、433。为使世界整体与外面的空处发生实在的
   界定关系，须有可直观的界定项。该项作为外物又不能不属世界。 -/
theorem externalLimit {X : Type} (member seen bounds : X → Prop)
    (exhaustive : ∀ x, seen x → member x)
    (relatum : ∀ x, bounds x → seen x) :
    ¬ ∃ x, ¬ member x ∧ bounds x :=
  fun ⟨x,out,b⟩ => out (exhaustive x (relatum x b))

/-- AA III 299. Kant withholds an immediate assertion of real possibility. The predicates
describe a supposition. -/
theorem emptySpaceWithinTheWorld :
    ∀ (X : Type) (internalEmptySpace consistentWithPrinciples admissibleInThisRespect : X → Prop),
      (∀ (x : X), (internalEmptySpace x) → (consistentWithPrinciples x)) → (∀ (x : X),
      (consistentWithPrinciples x) → (admissibleInThisRespect x)) → ∀ (x : X), (internalEmptySpace
      x) → (consistentWithPrinciples x) ∧ (admissibleInThisRespect x) := by
  intro X internalEmptySpace consistentWithPrinciples admissibleInThisRespect consistent admissible x h
  exact ⟨consistent x h,admissible x (consistent x h)⟩

/-- AA III 297. The world as a whole and space outside all appearances are the terms of the
proposed relation. -/
theorem motionRelativeToEmptySpace :
    ∀ (X : Type) (motionOfTheWorld restOfTheWorld relativeToEmptySpace perceivable : X → Prop), (∀
      (x : X), (motionOfTheWorld x) ∨ (restOfTheWorld x) → (relativeToEmptySpace x)) → (∀ (x : X),
      (relativeToEmptySpace x) → ¬perceivable x) → ∀ (x : X), (motionOfTheWorld x) ∨
      (restOfTheWorld x) → (relativeToEmptySpace x) ∧ ¬perceivable x := by
  intro X motionOfTheWorld restOfTheWorld relativeToEmptySpace perceivable relative empty x h
  exact ⟨relative x h,empty x (relative x h)⟩

/-- AA III 357. Kant’s note distinguishes the rule for empirical regress from a prescription
about any particular kind of appearance. -/
theorem theRegressFromAppearanceToAppearance :
    ∀ (continueThroughAppearances prescribedUnendingSingleKind prescribedEndlessAncestry : Prop),
      (prescribedEndlessAncestry → prescribedUnendingSingleKind) → (¬prescribedUnendingSingleKind)
      → continueThroughAppearances → continueThroughAppearances ∧ ¬prescribedEndlessAncestry := by
  intro continueThroughAppearances prescribedUnendingSingleKind prescribedEndlessAncestry kind restriction regress
  exact ⟨regress,fun ancestry => restriction (kind ancestry)⟩

/-- AA III 291–292. The negative condition concerns the aim with which the dispute is staged
in the antinomy. -/
theorem theScepticalMethod :
    ∀ (X : Type) (scepticalMethod occasionsConflict examinesTheObject aimsToFavourOneParty : X →
      Prop), (∀ (x : X), (scepticalMethod x) → (occasionsConflict x)) → (∀ (x : X),
      (scepticalMethod x) → (examinesTheObject x)) → (∀ (x : X), (scepticalMethod x) →
      ¬aimsToFavourOneParty x) → ∀ (x : X), (scepticalMethod x) → (occasionsConflict x) ∧
      (examinesTheObject x) ∧ ¬aimsToFavourOneParty x := by
  intro X scepticalMethod occasionsConflict examinesTheObject aimsToFavourOneParty conflict object aim x h
  exact ⟨conflict x h,object x h,aim x h⟩

end PhilosophyLean.KantCritiques.KrV.FirstConflict
