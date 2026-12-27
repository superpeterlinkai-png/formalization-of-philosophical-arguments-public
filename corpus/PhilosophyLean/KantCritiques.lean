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

/- A 版序（影像 0013）提出理性要求无条件者而又越出能力的问题。
B 版序（618–627 行）区分作为显象和就其自身考察的对象。
以下先限定一项「对我们可认识」的断言应在什么变化下保持，再问它能否
决定无条件者。世界是重建中的比较工具，非康德原文的可能世界语义。 -/
def Settled {W : Type} (access : W → W → Prop) (p : W → Prop) : Prop :=
  ∀ u v, access u v → p u → p v

theorem separates {W : Type} {r : W → W → Prop} {p : W → Prop} {u v : W}
    (same : r u v) (yes : p u) (no : ¬ p v) : ¬ Settled r p :=
  fun invariant => no (invariant u v same yes)

/- A1–2、B 导论 I（1139–1163 行）。时序上的开端、判断的根据、
所用概念的来源要各自交代。下列树记录一次实际给出的论证。
W 是认可的可能情形，w 是其中的实际情形。用可能情形刻画必然性属于
本重建的解释。每一项是否真有权作为先天原则使用，交给许可条件 L。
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

/-- B 导论 I，1146–1156 行。让同一经验刺激在某一时点激活两项
认识。在更早的时间均未激活，激活后的两条论证却有不同的根据。 -/
def Awakens (first : Nat) (active : Bool → Nat → Prop) :=
  ∀ b n, active b n ↔ first ≤ n

theorem temporalBeginning (first : Nat) :
    ∃ (active : Bool → Nat → Prop) (depends : Bool → Prop),
      Awakens first active ∧ (∀ b n, n < first → ¬ active b n) ∧
      (∀ b, active b first) ∧
      (∃ t : Ground true Necessary (fun b => b = b), depends true ↔ ¬ Independent t) ∧
      (∃ u : Ground true Necessary (fun b => b = true), depends false ↔ ¬ Independent u) ∧
      ¬ (∀ b, active b first → depends b) ∧ (∃ b, active b first ∧ depends b) := by
  let t : Ground true Necessary (fun b => b = b) := .principle (fun _ => rfl)
  let u : Ground true Necessary (fun b => b = true) :=
    .observation rfl ⟨false,Bool.noConfusion⟩
  refine ⟨fun _ n => first ≤ n,fun b => b = false,fun _ _ => Iff.rfl,
    fun _ _ lt => Nat.not_le_of_gt lt,fun _ => Nat.le_refl _,
    ⟨t,⟨fun e => Bool.noConfusion e,fun no => False.elim (no True.intro)⟩⟩,
    ⟨u,⟨fun _ no => no,fun _ => rfl⟩⟩,?_,⟨false,Nat.le_refl _,rfl⟩⟩
  exact fun all => Bool.noConfusion (all true (Nat.le_refl _))

/- B 导论 I，1165–1177 行。掏空屋基例。两个布尔项分别记录
「失去支撑」「倒塌」。观察到前项，又以经验规则推出后项。
两项前提各有可错情形；预见倒塌不需要把本次倒塌本身当作观察前提。 -/
def Direct : {q : W → Prop} → Ground w L q → Prop
  | _, .observation _ _ => True
  | _, .principle _ => False
  | _, .infer _ _ => False

theorem housePrediction :
    ∃ t : Ground (true,true) (fun _ => False) (fun b => b.2 = true),
      ¬ Direct t ∧ ¬ Independent t := by
  let m : Ground (true,true) (fun _ => False) (fun b => b.1 = true) :=
    .observation rfl ⟨(false,false),Bool.noConfusion⟩
  let h : Ground (true,true) (fun _ => False) (fun b => b.1 = true → b.2 = true) :=
    .observation (fun _ => rfl) ⟨(true,false),fun rule => Bool.noConfusion (rule rfl)⟩
  exact ⟨.infer m h,fun d => d,fun i => i.1⟩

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

/-- 一个经验前提也能在有效推论中导出必然真理。由实际为真推出
「真或假」规定了这一次证明的路线，却不能据此断言没有独立路线。 -/
theorem conclusionAlone :
    ∃ t u : Ground true Necessary (fun b => b = true ∨ b = false),
      Necessary (fun b : Bool => b = true ∨ b = false) ∧
      ¬ Independent t ∧ Independent u ∧ ¬ RequiredThroughout t := by
  let m : Ground true Necessary (fun b => b = true) :=
    .observation rfl ⟨false,Bool.noConfusion⟩
  let h : Ground true Necessary (fun b => b = true → (b = true ∨ b = false)) :=
    .principle (fun _ a => Or.inl a)
  have law : Necessary (fun b : Bool => b = true ∨ b = false) := by
    intro b
    cases b with
    | false => exact Or.inr rfl
    | true => exact Or.inl rfl
  let t : Ground true Necessary (fun b => b = true ∨ b = false) := .infer m h
  have dependent : ¬ Independent t := fun i => i.1
  exact ⟨t,.principle law,law,dependent,True.intro,
    fun all => dependent ((sourceCriterion (fun _ n => n) t).mp all)⟩

/-! B 导论 I，1183–1187 行；II，1223–1235 行。
把“每一变化都有原因”视为全称约束。Change 是按经验材料辨出
的事件类，Rule 是可应用因果原则的较宽事件类。这种一般式与应用式
的区分是对两节的一种解释，原文没有在这里另行写出这个分层。
为避免从空类取得结论，下例的 Change 非空，且在两个情形中确有变化。 -/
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

/-- 一个可满足的解释。用自然数 0、1 编码两个可能的变化事件，
2 也属于可用原则的范围，3 没有原因且不在适用范围。
许可条件取所有在模型中必然的命题，故这里只检验两种纯粹性判准，
未从逻辑得出一切现实变化都有原因。 -/
theorem causalReading :
    ∃ (changes cause : Bool → Nat → Prop)
      (t : Ground true Necessary (applies changes cause)),
      (∀ v, ∃ x, changes v x) ∧ (∃ x, changes true x ∧ ¬ changes false x) ∧
      (∀ v, ∃ x, ¬ cause v x) ∧ RequiredThroughout t ∧
      Independent t ∧ ¬ Pure t True := by
  let changes := fun v : Bool => fun x : Nat => x = if v then 1 else 0
  let cause := fun _ : Bool => fun x : Nat => x ≤ 2
  let rule := fun _ : Bool => fun x : Nat => x < 3
  let a : Ground true Necessary (applies rule cause) :=
    .principle (fun _ _ h => Nat.le_of_lt_succ h)
  let b : Ground true Necessary (applies changes rule) :=
    .principle (by
      intro v x hx
      change x = (if v then 1 else 0) at hx
      subst x
      cases v <;> decide)
  obtain ⟨t, hi, _⟩ := restrictLaw a b (fun _ n => n)
  have ind : Independent t := hi.mpr ⟨True.intro, True.intro⟩
  exact ⟨changes,cause,t,fun v => ⟨if v then 1 else 0,rfl⟩,
    ⟨1,rfl,by decide⟩,fun _ => ⟨3,by exact (by decide : ¬ (3 : Nat) ≤ 2)⟩,
    (sourceCriterion (fun _ h => h) t).mpr ind,ind,fun h => h.2 True.intro⟩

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
这只证明样本无法担保严格全称性。下面另查穷尽实际事例时的模态差别。 -/
theorem sampleLimit (n : Nat) :
    ∃ p : Nat → Prop, (∀ i, i ≤ n → p i) ∧ ¬ (∀ i, p i) :=
  ⟨fun i => i ≤ n,fun _ h => h,fun all => Nat.not_succ_le_self n (all (n+1))⟩

/-- 即使实际已检验的事例无一遗漏，模态缺口仍在。实际情形 true 和
另一种许可情形 false 的对象域完全一致。实际全称真值不能决定另一情形。 -/
theorem actualAll :
    ∃ (given holds : Bool → Nat → Prop),
      (∀ x, given true x ∧ holds true x) ∧ (∀ x, given false x) ∧
      ¬ NoException given holds ∧
      ¬ Settled (fun _ _ => True) (fun v => ∀ x, given v x → holds v x) := by
  let given : Bool → Nat → Prop := fun _ _ => True
  let holds : Bool → Nat → Prop := fun v x => v = true ∨ x ≠ 0
  have yes : ∀ x, given true x → holds true x := fun _ _ => Or.inl rfl
  have no : ¬ holds false 0 := fun q => q.elim Bool.noConfusion (fun h => h rfl)
  exact ⟨given,holds,fun x => ⟨True.intro,yes x True.intro⟩,fun _ => True.intro,
    fun strict => strict ⟨false,0,True.intro,no⟩,
    separates (u := true) (v := false) True.intro yes (fun all => no (all 0 True.intro))⟩

/- A2、B 1194–1221 行。把严格普遍性标志用于树根，并把每一层
前提也必然有效作为独立条件。只从根的模态效力推到现成证明的全部来源，
有 conclusionAlone 所展示的反例。 -/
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

/- A6–10，B 导论 IV。概念给出的标志已经展开。把满足该概念的描述
再限制到可能经验，可以增加共同谓词。能否先天地指定这个限制，
正是后面的演绎和原理要回答的问题。 -/
def Fits {M : Type} (c x : M → Prop) : Prop := ∀ m, c m → x m

theorem synthetic_needs_restriction {M : Type} {c : M → Prop} {m : M}
    (extra : ¬ c m) (admissible : (M → Prop) → Prop)
    (law : ∀ x, Fits c x → admissible x → x m) :
    (∃ x, Fits c x ∧ ¬ x m) ∧ ¬ admissible c :=
  ⟨⟨c, fun _ h => h, extra⟩, fun hc => extra (law c (fun _ h => h) hc)⟩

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

/- B §§15–21、26，4087–94、4350–76、4754–77 行。逐项可伴随
与可同属一个意识之间有量词差。用两项反例检验缺少综合时的推论。 -/
theorem pointwise_is_insufficient :
    (∀ i : Nat, ∃ a : Nat, a = i) ∧ ¬ (∃ a : Nat, ∀ i, i ≤ 1 → a = i) := by
  refine ⟨fun i => ⟨i,rfl⟩, ?_⟩
  intro ⟨a,ha⟩
  exact Nat.zero_ne_one ((ha 0 (Nat.zero_le 1)).symm.trans (ha 1 (Nat.le_refl 1)))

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
    ∃ x, Actual p x ∧ s.spatial x ∧ s.temporal x := by
  obtain ⟨x,seen,stable⟩ := persistence self
  exact externalA p ⟨x,seen,outside x seen stable⟩

/- A260–264，反思概念的歧义。抽掉位置后水滴的其余所给标志
都相同，同一时刻的两个位置仍足以区分它们。 -/
theorem amphiboly {M Place : Type} (marks : M) {here there : Place} (diff : here ≠ there) :
    ∃ x y : M × Place, x.1 = y.1 ∧ x ≠ y :=
  ⟨(marks,here),(marks,there),rfl,fun e => diff (congrArg Prod.snd e)⟩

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

/- 同一个显象层 E 可以配上不同的超感性判定。旗标表示对行动自由
或系列外必然根据的不同断言，不代表证明了自由的实在可能性（A557–558）。 -/
structure Standpoint (E : Type) where
  appearance : E
  freedom : Prop
  necessaryGround : Prop

def SameEvidence {E : Type} (x y : Standpoint E) := x.appearance = y.appearance

theorem dynamicAntinomies {E : Type} (e : E) (law : E → Prop) (nature : law e) :
    (∃ w : Standpoint E, law w.appearance ∧ w.freedom ∧ w.necessaryGround) ∧
    ¬ Settled (SameEvidence (E := E)) Standpoint.freedom ∧
    ¬ Settled (SameEvidence (E := E)) Standpoint.necessaryGround := by
  let x : Standpoint E := ⟨e, True, True⟩
  let y : Standpoint E := ⟨e, False, False⟩
  exact ⟨⟨x,nature,True.intro,True.intro⟩,
    separates (u := x) (v := y) rfl True.intro (fun h => h),
    separates (u := x) (v := y) rfl True.intro (fun h => h)⟩

/- 连接演绎、第二类比及第三二律背反。把同一个事件的可追溯性
作为显象层约束，在保留任意有限步追溯的同时令理知自由的断言变化。 -/
theorem regressAndFreedom {t : Stream R S} {u : Understanding t} (k : Schema u)
    (route : Nonempty (Threefold t) ∨ Nonempty (Apperception t))
    (coverage : ∀ m a, u.event m → k.requiresBefore a (t.item m) →
      ∃ n, t.item n = a ∧ u.event n)
    {m : Nat} (e : u.event m) :
    (∃ w : Standpoint Nat, w.appearance = m ∧
      (∀ d, ∃ n, Steps (Prior k) w.appearance d n) ∧ w.freedom) ∧
      ¬ Settled (SameEvidence (E := Nat)) Standpoint.freedom := by
  have h := dynamicAntinomies m
    (fun j => j = m ∧ ∀ d, ∃ n, Steps (Prior k) j d n)
    ⟨rfl,causalRegress k route coverage e⟩
  obtain ⟨w,⟨fixed,regress⟩,free,_⟩ := h.1
  exact ⟨⟨w,fixed,regress,free⟩,h.2.1⟩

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

/- A592–599。谓词内容固定而实例域中的占位不同。两种情形都保留
同一个对象概念，差别在于是否设定满足概念的对象。 -/
def Instantiated {M : Type} (c : M → Prop) (stock : (M → Prop) → Prop) :=
  ∃ x, stock x ∧ Fits c x

theorem existenceBeyondMarks {M : Type} (c : M → Prop) :
    Instantiated c (fun x => x = c) ∧ ¬ Instantiated c (fun _ => False) := by
  refine ⟨⟨c,rfl,fun _ h => h⟩, ?_⟩
  intro ⟨_,occupied,_⟩
  exact occupied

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

/- A832–833。以理念划定部分所占的位置。下面证明位置穷尽时，任一新增的
部分若既占既定位置又不与旧部分同一，必破坏位置的唯一性。此处抽取
「不能由外部堆积而增长」的必要条件。A852–856 的方法排他性见 CriticalUse.onlyCritical。 -/
theorem architectonic {Part Place : Type} (inSystem : Part → Prop)
    (place : Part → Place) (filled : ∀ j, ∃ p, inSystem p ∧ place p = j)
    {extra : Part} (newPart : ¬ inSystem extra) :
    ∃ p, inSystem p ∧ p ≠ extra ∧ place p = place extra := by
  obtain ⟨p,h,e⟩ := filled (place extra)
  exact ⟨p,h,fun eq => newPart (eq ▸ h),e⟩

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

/- AA V 26.7–23 甚至让对象与手段完全一致，仍追问先天根据。下例的
欲求直接取 w，变化后的效力差异已由构造给定。另见 RevisitKant.agreementAndGround。 -/
theorem actualAgreement (a : A) :
    ∃ v w : A → Bool → Prop, (∀ x, v x true ↔ w x true) ∧
      Universal v ∧ Material w ∧ ¬ Universal w := by
  let w : A → Bool → Prop := fun _ i => i = true
  have mat : Material w := ⟨w,fun _ _ h => h,a,false,Bool.noConfusion⟩
  exact ⟨fun _ _ => True,w,fun _ => ⟨fun _ => rfl,fun _ => True.intro⟩,
    fun _ _ => True.intro,mat,materialCannotLegislate mat⟩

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

theorem permissionAlone (a : A) :
    ∃ d : Deposit A, (∀ x, d.mayDeny x) ∧ Viable d ∧ ¬ Public d := by
  let d : Deposit A := ⟨fun _ _ => True,fun _ _ => True,fun _ => True,fun _ _ h => h⟩
  have all : ∀ x, d.mayDeny x := fun _ => True.intro
  have v : Viable d := ⟨a,a,True.intro⟩
  exact ⟨d,all,v,fun p => selfDefeat d p all v⟩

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

/- 同一人格的持续是一项独立的同一性条件。把「每阶段都有人」
换成「有人贯穿全部阶段」会重犯第一批判所揭出的量词跳跃。 -/
theorem successiveSubjects :
    (∀ i : Nat, ∃ a : Nat, a = i) ∧ ¬ (∃ a : Nat, ∀ i : Nat, a = i) := by
  refine ⟨KrV.pointwise_is_insufficient.1,?_⟩
  intro ⟨a,h⟩
  exact KrV.pointwise_is_insufficient.2 ⟨a,fun i _ => h i⟩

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

/- 导论 IV，AA V 179–180。在只有特殊者时寻求一般者。统一原则要为经验
法则的系统从属奠基，从别处取得现成规则又会改变判断的任务。反思须依自然。
Systematic 只取一个较高原则涵盖所给法则。下例令覆盖关系为相等，检验
各有归属能否推出共同归属。原则何以由判断力给自己，仍须回到原段。 -/
def Systematic (covers : C → X → Prop) (laws : X → Prop) :=
  ∃ c, ∀ x, laws x → covers c x

theorem subsumptionIsLocal :
    (∀ x : Bool, ∃ c, c = x) ∧ ¬ Systematic (fun c x : Bool => c = x) (fun _ => True) := by
  refine ⟨fun x => ⟨x,rfl⟩,?_⟩
  intro ⟨c,all⟩
  exact Bool.noConfusion ((all false True.intro).symm.trans (all true True.intro))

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

/- §§6–9。Disinterested 只比利害变换前后的快感，理由可能随之改变，见 Liking.palace。
OughtAssent 把协调解释成应予赞同。下例明定人人协调，第二人却无实际快感。
从协调到要求赞同的正当性仍要交代，见 §§37–38，AA V 289–291。 -/
def Common (t : Taste A X C) := ∀ a b, t.conditions a = t.conditions b

def OughtAssent (t : Taste A X C) (a : A) (x : X) :=
  t.harmony (t.conditions a) x

theorem disinterestAndDissent :
    ∃ t : Taste Bool Unit Unit, Common t ∧ Pure t true () ∧
      Disinterested t false () ∧ (∀ b, OughtAssent t b ()) ∧ ¬ t.actual false () true := by
  let t : Taste Bool Unit Unit := {
    actual := fun a _ _ => a = true
    conditions := fun _ => ()
    harmony := fun _ _ => True
    concept := fun _ _ => False
    aim := fun _ _ => False
    charm := fun _ _ => False }
  exact ⟨t, fun _ _ => rfl,
    ⟨rfl,Iff.rfl,fun h => h,fun h => h,fun h => h⟩,
    Iff.rfl,fun _ => True.intro,Bool.noConfusion⟩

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

theorem powerWithoutFear :
    ∃ p q : Power, Dynamic p ∧ p.wouldOverwhelm = q.wouldOverwhelm ∧
      p.safe = q.safe ∧ p.afraid = q.afraid ∧ ¬ Dynamic q := by
  exact ⟨⟨True,True,False,True⟩,⟨True,True,False,False⟩,
    ⟨True.intro,True.intro,fun h => h,True.intro⟩,rfl,rfl,rfl,fun h => h.2.2.2⟩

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

/- §§55–57，第 231–234 页。可争论所要求的根据，与可由规定概念证明
分开。若要求赞同须有某概念根据，那么纯鉴赏的根据中有一个不确定的
概念。这一步尚不能识别它是超感性基底。 -/
theorem antinomyOfTaste {t : Taste A X C} {a : A} {x : X}
    (same : Common t) (pure : Pure t a x)
    (correct : t.actual a x false → Accounted t a x)
    {G : Type} (grounds determinate : G → Prop)
    (dispute : Exemplary t x → ∃ g, grounds g)
    (proof : ∀ g, grounds g → determinate g → t.concept a x) :
    (∃ g, grounds g ∧ ¬ determinate g) ∧ ¬ ∃ g, grounds g ∧ determinate g := by
  obtain ⟨claim,no⟩ := deduction same pure correct
  obtain ⟨g,h⟩ := dispute claim
  refine ⟨⟨g,h,fun d => no (proof g h d)⟩,?_⟩
  intro ⟨y,hy,d⟩
  exact no (proof y hy d)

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

/- §§83–84，AA V 431、434–436。文化培养设定目的的能力。康德就同一人
考察自然条件与无条件立法。这里的 x 只取目的的某个方面，requires 指须以
另一目的为条件。alternatives 是重建加的覆盖假设，排除自然条件后才得 moral。
关于无条件立法者的辨认另见 RevisitKant.legislatorOfAnEnd。 -/
def FinalEnd (requires : X → X → Prop) (x : X) := ¬ ∃ y, requires x y

theorem endBeyondNature {natural moral : X → Prop} {requires : X → X → Prop}
    (conditioned : ∀ x, natural x → ∃ y, requires x y)
    (alternatives : ∀ x, natural x ∨ moral x)
    {endPoint : X} (final : FinalEnd requires endPoint) :
    moral endPoint ∧ ¬ natural endPoint := by
  have no : ¬ natural endPoint := fun n => final (conditioned _ n)
  exact ⟨(alternatives endPoint).resolve_left no,no⟩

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

/- 比较两个扩充。对每一个自然数层次 n，经验可见部分在两者中都是
n → n+1；一个扩充另容许不在这些层次内的终项。空位 none 仅标
额外节点，不给它任何实在性承诺。最初的追问不自动构成矛盾。 -/
def edge (extra : Bool) (x y : Option Nat) : Prop :=
  match x,y with
  | some i, some j => j = i+1
  | some _, none => extra = true
  | none, _ => False

def endpoint (b : Bool) := ∃ x, edge b (some 0) x ∧ ∀ y, ¬edge b x y

theorem accessLimit :
    (∀ b m n, edge b (some m) (some n) ↔ n = m+1) ∧
    ¬Settled (fun b c => ∀ i j, edge b (some i) (some j) ↔ edge c (some i) (some j))
      endpoint := by
  refine ⟨fun _ _ _ => Iff.rfl, separates (u:=true) (v:=false) ?_ ?_ ?_⟩
  · exact fun _ _ => Iff.rfl
  · exact ⟨none,rfl,fun _ h => h⟩
  · rintro ⟨_ | n,h,stop⟩
    · exact Bool.noConfusion h
    · exact stop (some (n+1)) rfl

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

/- 即使对象全部撤去而空间还可表象，仍可设想空间表象是先前学习
所得。模型让二者在当前外物与空间上完全一致，早期经历不同。
它仅反驳从可抽离性直接推出来源的读法。 -/
theorem historyInvisible :
    ∃ obj space learned : Bool × Bool → Prop,
      (∀ u, obj u → space u) ∧ (∃ u, obj u) ∧
      (∃ u, space u ∧ ¬obj u) ∧ (¬∀ u, space u → obj u) ∧
      ¬Settled (fun u v => (obj u ↔ obj v) ∧ (space u ↔ space v)) learned := by
  let obj := fun u : Bool × Bool => u.1 = true
  let space := fun _ : Bool × Bool => True
  have empty : ∃ u, space u ∧ ¬obj u := ⟨(false,false),trivial,Bool.noConfusion⟩
  have req : ∀ u, obj u → space u := fun _ _ => trivial
  exact ⟨obj,space,(fun u => u.2 = true),req,⟨(true,false),rfl⟩,empty,
    (asymmetry obj space req empty).2,
    separates (u:=(false,true)) (v:=(false,false)) ⟨Iff.rfl,Iff.rfl⟩ rfl Bool.noConfusion⟩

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

/- B 2411–2415、6397–6413、6452–6463。时间位置固定。
变化至少要求同一承载者在两个时点都有规定且规定相异。
以 none 表缺位；只将二时点的承载者认作同一时才可使用这个判据。 -/
def changed (a b : Option Bool) := ∃ x y, a = some x ∧ b = some y ∧ x ≠ y

theorem noCreation (a : Option Bool) : ¬changed none a ∧ ¬changed a none := by
  constructor
  · rintro ⟨x,y,h,_,_⟩
    cases h
  · rintro ⟨x,y,_,h,_⟩
    cases h

theorem clockInsufficient :
    ¬Settled (fun (_ _ : Bool) => True)
      (fun w => changed (some false) (some w)) := by
  apply separates (u:=true) (v:=false) trivial
  · exact ⟨false,true,rfl,rfl,Bool.noConfusion⟩
  · rintro ⟨x,y,h,g,d⟩
    exact d ((Option.some.inj h).symm.trans (Option.some.inj g))

/- B 1183–1187、1223–1235、6447–6463。原先的 strictOrder 对
事件给出受规则约束的次序。将“同一承载者的相异规定何以构成客观事件”
明列为识别条件。这里无需假设 observed 的值跨情形相同。 -/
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

/- B 第一类比 6354–6360、6409–6439 行。旧模型 JointAnchor
是逐对条件。用三个时点与三个候选承载者检验量词次序。
每个候选者恰在一个时点缺席；任意一对均另有共同候选者。
这仅检验模型强度，不把候选者预称为康德的实体。 -/
theorem pairwiseNotPersistent :
    ∃ appears : Fin 3 → Fin 3 → Prop,
    (∀ x y, JointAnchor appears x y) ∧ ¬∃ s, ∀ x, appears x s := by
  refine ⟨fun x s => x ≠ s, ?_, ?_⟩
  · change ∀ x y : Fin 3, ∃ s : Fin 3, x ≠ s ∧ y ≠ s
    intro x y
    have hx : x = 0 ∨ x = 1 ∨ x = 2 := by omega
    have hy : y = 0 ∨ y = 1 ∨ y = 2 := by omega
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
    all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩
  · rintro ⟨s,all⟩
    exact all s rfl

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

/- KU 导论 V，XXVII–XXVIII，对读 KrV B 导论 I–II 以及第二类比。
把原因和外因区分为两个谓词。X 是变化实例，A 是原因的候选项。
只在属于可动物体的变化上检验外因的要求。这里以关系的外部性为原语，
不把时间在先的事物一律解释为在空间中外在于物体的事物。 -/
variable {W X A : Type}

def causal (change : W → X → Prop) (causes : W → X → A → Prop) (w : W) :=
  ∀ x, change w x → ∃ a, causes w x a

def externalLaw (change moving : W → X → Prop) (causes : W → X → A → Prop)
    (outside : X → A → Prop) (w : W) :=
  ∀ x, change w x → moving w x → ∃ a, causes w x a ∧ outside x a

/-- 在两个比较情形中，同一物体均变化且皆有原因，候选原因中也都有一个
外在者。只改变哪一个候选者起作用。一般因果原则和主词范围无法决定外因。
这两个情形只检验所列前提，未主张都是康德力学容许的情形。 -/
theorem externalityGap :
    ∃ (change moving : Bool → Unit → Prop)
      (causes : Bool → Unit → Bool → Prop) (outside : Unit → Bool → Prop),
      (∀ w, change w () ∧ moving w ()) ∧ (∃ a, outside () a) ∧
      Necessary (causal change causes) ∧
      ¬ Settled (fun u v => ∀ x, (change u x ↔ change v x) ∧
         (moving u x ↔ moving v x) ∧ ((∃ a, causes u x a) ↔ ∃ a, causes v x a))
        (externalLaw change moving causes outside) := by
  let c := fun (w : Bool) (_ : Unit) (a : Bool) => w = a
  refine ⟨fun _ _ => True,fun _ _ => True,c,fun _ a => a = true,
    fun _ => ⟨trivial,trivial⟩,⟨true,rfl⟩,fun w _ _ => ⟨w,rfl⟩,
    separates (u:=true) (v:=false) ?_ ?_ ?_⟩
  · exact fun _ => ⟨Iff.rfl,Iff.rfl,fun _ => ⟨false,rfl⟩,fun _ => ⟨true,rfl⟩⟩
  · exact fun _ _ _ => ⟨true,rfl,rfl⟩
  · intro h
    obtain ⟨a,e,f⟩ := h () trivial trivial
    exact Bool.noConfusion (Eq.trans e f)

/-- 用一个离散速度模型检验一种可能的补充。物体的初末速度用有符号整数
表示。合外冲量为零时速度保持，且无外部作用时合外冲量为零。
这是重建者另加的简化力学假设，未把 KU 此处的分类当作力学证明。
限制在速度发生改变的事件；不把一切性质变化改写成速度变化。 -/
theorem externalFromConstraint {change moving : W → X → Prop}
    {causes : W → X → A → Prop} {outside : X → A → Prop}
    (before after impulse : W → X → Int)
    (velocity : ∀ w x, change w x → moving w x → before w x ≠ after w x)
    (evolution : ∀ w x, after w x = before w x + impulse w x)
    (isolation : ∀ w x, (∀ a, causes w x a → ¬ outside x a) → impulse w x = 0) :
    Necessary (externalLaw change moving causes outside) := by
  intro w x hx body
  apply Classical.byContradiction
  intro no
  have zero := isolation w x (fun a h out => no ⟨a,h,out⟩)
  apply velocity w x hx body
  rw [evolution w x, zero, Int.add_zero]

/-- KU XXVIII 说主词概念由经验给定时，谓词的联结仍可不借新的经验。
在 KrV 的证明树中，若整条联结的推导由必然有效的步骤组成，
有经验成分的主词就把纯粹性与根据独立性分开。 -/
theorem mixedSubject {w : W} {L : (W → Prop) → Prop} {p : W → Prop}
    (t : Ground w L p) (valid : ∀ q, L q → Necessary q)
    (chain : t.RequiredThroughout) {borrowed : Prop} (empirical : borrowed) :
    t.Independent ∧ ¬ t.Pure borrowed :=
  ⟨(Ground.sourceCriterion valid t).mp chain,fun h => h.2 empirical⟩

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

/- 第 4–5 页及注，对读第 52–54、56 页。考察理论证据所容许的一组
解释。把道德律意识提供的内容加入判断，表示只保留满足其必要效力
条件的解释。这个检验规则是重建者所设。未用先在的自由意识。 -/
def Warrant (c : W → Account A I X) (allowed : W → Prop) :=
  (∃ w, allowed w) ∧ ∀ w, allowed w → Free (c w)

def WithLaw (c : W → Account A I X) (allowed : W → Prop) (w : W) :=
  allowed w ∧ Universal (c w).rule.valid

theorem ratioCognoscendi (c : W → Account A I X) (allowed : W → Prop)
    (r : ∀ w, allowed w → RationalForm (c w))
    (actual : ∃ w, allowed w ∧ Universal (c w).rule.valid)
    (openCase : ∃ w, allowed w ∧ ¬ Free (c w)) :
    (∃ w, allowed w ∧ Free (c w)) ∧ ¬ Warrant c allowed ∧
    Warrant c (WithLaw c allowed) := by
  have proof : ∀ w, WithLaw c allowed w → Free (c w) :=
    fun w h => fromForm _ (r w h.1) (autonomy _ h.2).1
  obtain ⟨w,hw⟩ := actual
  obtain ⟨v,hv,no⟩ := openCase
  exact ⟨⟨w,hw.1,proof w hw⟩,fun all => no (all.2 v hv),⟨⟨w,hw⟩,proof⟩⟩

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

/- 对照模型。把自然前因的记录固定，只变动哪一种根据能立法。
第二参数另行控制是否把立法形式也列作显象，用以检验 §5 的前提。 -/
def casesOfWill (pure : Bool) (includeForm : Prop) : Account Unit Bool Ground where
  rule := if pure then pureLaw else
    { valid := fun _ i => i = true
      determines := fun g => g = .matter
      determinate := ⟨.matter,rfl⟩
      byDesire := fun _ => ⟨fun _ i => i = true,fun _ _ h => h,(),false,Bool.noConfusion⟩ }
  legislates := fun g => g = (if pure then .form else .matter)
  kind := id
  realizes := by
    intro g
    cases pure <;> exact ⟨fun h => ⟨g,h,rfl⟩,fun ⟨x,h,e⟩ => (show x = g from e) ▸ h⟩
  appears := fun x => x = .matter ∨ includeForm
  antecedent := fun x => x = .matter
  natural := fun _ h => Or.inl h

theorem sameHistory :
    let c := fun b => casesOfWill b False
    (∀ x, (c true).antecedent x ↔ (c false).antecedent x) ∧
    (∃ w, Free (c w)) ∧ ¬ Warrant c (fun _ => True) ∧
    Warrant c (WithLaw c (fun _ => True)) := by
  intro c
  have r : ∀ w, True → RationalForm (c w) := by
    intro w _ x _ form app
    change x = .form at form
    rcases app with m | h
    · exact Ground.noConfusion (form.symm.trans m)
    · exact h
  have no : ¬ Free (c false) := fun f => f .matter rfl (Or.inl rfl)
  have h := ratioCognoscendi c (fun _ => True) r
    ⟨true,True.intro,fun _ _ => True.intro⟩ ⟨false,True.intro,no⟩
  obtain ⟨w,_,hw⟩ := h.1
  exact ⟨fun _ => Iff.rfl,⟨w,hw⟩,h.2⟩

theorem missingPremise :
    ∃ c : Account Unit Bool Ground, Universal c.rule.valid ∧
      Independent c.rule.determines ∧ SensibleMatter c ∧
      ¬ RationalForm c ∧ ¬ Free c := by
  let c := casesOfWill true True
  have law : Universal c.rule.valid := fun _ _ => True.intro
  have no : ¬ Free c := fun f => f .form rfl (Or.inr True.intro)
  exact ⟨c,law,(autonomy _ law).2,fun _ _ m => Or.inl m,
    fun r => ratioEssendi c r no law,no⟩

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

/- XXX、XXXIV。两种设想都使用第一批判的同一因果次序。
以两个事件代表两种特殊情形，改变其间能否共用解释。
合并开关是比较工具，绝不由因果次序定义两种经验解释的内容。 -/
def Cases (unite : Bool) (a b : Bool) :=
  KrV.ObjectiveOrder KrV.earlierState (if b then 1 else 0) ∧
    (unite = true ∨ a = b)

theorem causalOrderLeavesOpen :
    (∀ n, KrV.ObjectiveOrder KrV.earlierState n) ∧
    (∀ w b, ∃ a, Cases w a b) ∧ FiniteUnity (Cases true) ∧
    ¬ FiniteUnity (Cases false) := by
  have chronology := KrV.chronologyModel.2.1
  refine ⟨chronology,fun w b => ⟨b,chronology _,Or.inr rfl⟩,
    fun _ => ⟨true,fun _ _ => ⟨chronology _,Or.inl rfl⟩⟩,?_⟩
  intro complete
  obtain ⟨a,h⟩ := complete [false,true]
  apply subsumptionIsLocal.2
  refine ⟨a,?_⟩
  intro b _
  have mem : b ∈ [false,true] := by cases b <;> simp
  exact (h b mem).2.resolve_left Bool.noConfusion

/- XXXI–XXXVI。任取有限批次都有可统一它的原则，并不决定
是否存在一次统摄全部法则的最终原则。这里用递增初段作反例。 -/
theorem noLastPrinciple :
    FiniteUnity (fun c x : Nat => x ≤ c) ∧
    ¬ Systematic (fun c x : Nat => x ≤ c) (fun _ => True) := by
  constructor
  · apply (finiteCriterion (r := fun c x : Nat => x ≤ c) 0 (fun _ _ _ ab bc => Nat.le_trans bc ab)).mpr
    exact fun a b => ⟨max a b,Nat.le_max_left _ _,Nat.le_max_right _ _⟩
  · intro ⟨c,all⟩
    exact Nat.not_succ_le_self c (all (c+1) True.intro)

/- XXXIV–XXXVI。已观察到的具体归属全部吻合，仍有两种续展。
在第二种续展中，每条新增法则只归入自身。 -/
def Fragmented (n : Nat) (a x : Nat) := x ≤ n ∨ a = x

theorem observationsUnderdetermine (n : Nat) :
    (∀ a x, x ≤ n → (Fragmented n a x ↔ True)) ∧
    (∀ x, ∃ a, Fragmented n a x) ∧
    (∀ a b c, Fragmented n a b → Fragmented n b c → Fragmented n a c) ∧
    FiniteUnity (fun _ _ : Nat => True) ∧ ¬ FiniteUnity (Fragmented n) := by
  have transitive : ∀ a b c, Fragmented n a b → Fragmented n b c → Fragmented n a c := by
    intro a b c ab bc
    cases bc with
    | inl small => exact Or.inl small
    | inr eq => exact eq ▸ ab
  refine ⟨fun _ _ small => ⟨fun _ => True.intro,fun _ => Or.inl small⟩,
    fun x => ⟨x,Or.inr rfl⟩,transitive,fun _ => ⟨0,fun _ _ => True.intro⟩,?_⟩
  intro all
  obtain ⟨c,h,k⟩ := (finiteCriterion 0 transitive).mp all (n+1) (n+2)
  have first := h.resolve_left (Nat.not_succ_le_self n)
  have second := k.resolve_left (fun le => Nat.not_succ_le_self n
    (Nat.le_trans (Nat.le_succ (n+1)) le))
  exact Nat.ne_of_lt (Nat.lt_succ_self (n+1)) (first.symm.trans second)

end PhilosophyLean.KantCritiques.KU.Reflection


namespace PhilosophyLean.KantCritiques.KrV.Review

/- A 序影像 0013–0014，对读 B 序第 608–622 行。理性要求条件系列完备。
只考察把完成理解为取得一个终项的方案。这里允许另有条件，未规定
无条件者一定是系列中的末项。若论证在一个解释下以真前提断定某事，
另一解释否定它，则可沿实际论证找到一项失效的前提。 -/
theorem disputedGround {W : Type} {base : (W → Prop) → Prop} {p : W → Prop}
    {u v : W} (given : ∀ q, base q → q u) (arg : Argument base p) (no : ¬ p v) :
    ∃ q, base q ∧ q u ∧ ¬ q v := by
  induction arg with
  | premise h => exact ⟨_,h,given _ h,no⟩
  | @infer a b _ _ left right =>
    by_cases h : a v
    · exact right (fun f => no (f h))
    · exact left h

def sameTrack (b c : Bool) := ∀ i j, edge b (some i) (some j) ↔ edge c (some i) (some j)

/- A 序影像 0014。即使两种解答都是在各自认可的真前提下得出，
每方也都须用到至少一个不受经验同一性保障的前提。模型不假定人
一定选择一种答案。推论的条件是坚持以立论方式完成裁断。 -/
theorem decisionCost (base : (Bool → Prop) → Prop) (b : Bool)
    (given : ∀ p, base p → p b)
    (decideCase : Argument base endpoint ∨ Argument base (fun w => ¬ endpoint w)) :
    ∃ p, base p ∧ p b ∧ ¬ Settled sameTrack p := by
  have yes : endpoint true := ⟨none,rfl,fun _ h => h⟩
  have no : ¬ endpoint false := by
    rintro ⟨_ | n,h,stop⟩
    · exact Bool.noConfusion h
    · exact stop (some (n+1)) rfl
  cases decideCase with
  | inl arg =>
    obtain ⟨p,h,k,l⟩ := disputedGround given arg no
    exact ⟨p,h,k,separates (r:=sameTrack) (u:=b) (v:=false) (fun _ _ => Iff.rfl) k l⟩
  | inr arg =>
    obtain ⟨p,h,k,l⟩ := disputedGround (v := true) given arg (fun n => n yes)
    exact ⟨p,h,k,separates (r:=sameTrack) (u:=b) (v:=true) (fun _ _ => Iff.rfl) k l⟩

/- A 序影像 0014。两条补设分别为「每个被制约者有直接的最终根据」
和「每个根据也受制约」。在旧模型上各自可满足，合用才冲突。
第二条把可见层的追问推广到一切根据。两条都不等同于经验层可续问。 -/
def finalGround (b : Bool) :=
  ∀ x, (∃ y, edge b x y) → ∃ z, edge b x z ∧ ∀ y, ¬ edge b z y

def everyGroundConditioned (b : Bool) :=
  ∀ x y, edge b x y → ∃ z, edge b y z

theorem clash :
    finalGround true ∧ everyGroundConditioned false ∧
    (∀ b, ¬ (finalGround b ∧ everyGroundConditioned b)) ∧
    ¬ Settled sameTrack finalGround ∧ ¬ Settled sameTrack everyGroundConditioned := by
  have pos : finalGround true := by
    rintro (_ | i) ⟨_,h⟩
    · exact False.elim h
    · exact ⟨none,rfl,fun _ bad => bad⟩
  have neg : everyGroundConditioned false := by
    rintro (_ | i) (_ | j) h
    · exact False.elim h
    · exact False.elim h
    · exact Bool.noConfusion h
    · exact ⟨some (j+1),rfl⟩
  have clashAt : ∀ b, ¬ (finalGround b ∧ everyGroundConditioned b) := by
    intro b both
    obtain ⟨z,h,stop⟩ := both.1 (some 0) ⟨some 1,rfl⟩
    obtain ⟨y,k⟩ := both.2 _ z h
    exact stop y k
  exact ⟨pos,neg,clashAt,
    separates (r:=sameTrack) (u:=true) (v:=false) (fun _ _ => Iff.rfl) pos (fun f => clashAt _ ⟨f,neg⟩),
    separates (r:=sameTrack) (u:=false) (v:=true) (fun _ _ => Iff.rfl) neg (fun f => clashAt _ ⟨pos,f⟩)⟩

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

/- B 导论 II 第 1254–1256 行括注。仅有对象和指派不够。
比较两个对象域及项完全相同的设想，第二个出现两项互指。 -/
theorem bareObjectGap :
    (∀ x : Bool, substanceRole (fun _ => true) x) ∧
    ¬ (∀ x : Bool, substanceRole Bool.not x) :=
  ⟨(roleCriterion _).mpr (fun _ => rfl),
   fun h => Bool.noConfusion ((roleCriterion Bool.not).mp h false)⟩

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

/- A2 与 B 导论 II 第 1256–1258 行。即使所有步骤都保持结构，
也要区分抽象操作与习得史。两种设想逐次删除同一对象表象的同一
性状，所得角色都一样，却可对这一结构是否由较早经验习得意见相反。 -/
theorem acquisitionGap {X : Type} (s : X → X) (x : X) (hx : s (s x) = s x) :
    ∃ learned : Bool → Prop, ¬ Settled
      (fun _ _ : Bool => ∀ edits : List (X → X),
        (∀ f, f ∈ edits → ∀ y, s (f y) = f (s y)) → substanceRole s (strip edits x)) learned :=
  ⟨fun b => b = true, separates (u:=true) (v:=false)
    (fun edits h => retainRole s edits h x hx) rfl Bool.noConfusion⟩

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

/- B 序第 340–353、485–505 行。命中列举的迹象足以排除科学的
稳步进展。反过来，单凭没有这些迹象无法保证成功。以两种评估
表示它们都不含受阻、反复折返和无法协同的情形。 -/
theorem negativeTest :
    ∃ (safe stalled retraced discord : Bool → Prop),
    (∀ w, stalled w ∨ retraced w ∨ discord w → ¬ safe w) ∧
    ¬ Settled (fun u v => (stalled u ↔ stalled v) ∧ (retraced u ↔ retraced v) ∧
      (discord u ↔ discord v)) safe :=
  ⟨fun b => b = true,fun _ => False,fun _ => False,fun _ => False,
    fun _ bad => False.elim (bad.elim id (fun h => h.elim id id)),
    separates (u:=true) (v:=false) ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩ rfl Bool.noConfusion⟩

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

theorem coincidence :
    ∃ (p : Project Bool) (o : Order Bool) (q : Bool → Prop),
      Need p (Complete o) ∧ (∃ w, p.admissible w ∧ Complete o w ∧ q w) ∧ ¬ Need p q := by
  let p : Project Bool := ⟨fun _ => True,fun _ => True,⟨true,True.intro⟩,fun _ h => h⟩
  let o : Order Bool := ⟨fun _ => True,fun _ => True,fun _ => True,fun _ => False⟩
  exact ⟨p,o,fun w => w = true,fun _ _ => ⟨True.intro,True.intro⟩,
    ⟨true,True.intro,⟨True.intro,True.intro⟩,rfl⟩,fun n => Bool.noConfusion (n false True.intro)⟩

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

theorem answerUndecided :
    ∃ openTo right lie : Bool → Prop, (∃ w, openTo w ∧ right w) ∧
      (∀ w, right w → ¬ lie w) ∧ CanRefuse openTo lie ∧
      ¬ (∀ w, openTo w → ¬ lie w) ∧ ¬ (∀ w, openTo w → lie w) := by
  let o : Bool → Prop := fun _ => True
  let r : Bool → Prop := fun w => w = false
  let l : Bool → Prop := fun w => w = true
  have h : ∃ w, o w ∧ r w := ⟨false,True.intro,rfl⟩
  have d : ∀ w, r w → ¬ l w := fun _ hr hl =>
    Bool.noConfusion ((Eq.symm hr).trans hl)
  exact ⟨o,r,l,h,d,refusal o r l h d,fun u => u true True.intro rfl,
    fun u => Bool.noConfusion (u false True.intro)⟩

/- 第 9–10 页注，第 169–175 页。假设主体在内直观中的时间规定也
穷尽主体自身，则所有可归于此人的选择都得保持已过去的状态。把这个
反事实后果显式写为 fixed。再以二分排他为附加前提才有「只是现象」。
取任一有限时间段的起点，不假定整个时间系列有第一项。 -/
theorem innerAppearance (state : W → Nat → S) (act : W → Bool) (n : Nat)
    (step : ∀ u v i, state u i = state v i → state u (i+1) = state v (i+1))
    (internal : ∀ u v, state u n = state v n → act u = act v)
    (w : W) (done : act w = true) (options : W → Prop)
    (canOmit : ∃ v, options v ∧ act v = false)
    (intrinsic appearance : Prop) (division : intrinsic ∨ appearance)
    (fixed : intrinsic → ∀ v, options v → state w 0 = state v 0) :
    (∃ v, options v ∧ act v = false ∧ state w 0 ≠ state v 0) ∧
    ¬ intrinsic ∧ appearance := by
  obtain ⟨v,hv,omit⟩ := canOmit
  have diff : state w 0 ≠ state v 0 := fun e =>
    innerSequence state act n step internal w done ⟨v,e,omit⟩
  have reject : ¬ intrinsic := fun h => diff (fixed h v hv)
  exact ⟨⟨v,hv,omit,diff⟩,reject,division.elim (fun h => False.elim (reject h)) id⟩

/- 第 174–179 页。以同一人自取的原则怎样表现为性格来检验归责。
性格是按时点给出行为的整条函数。选项相异尚不足以使某次具体行为可免。
以某时点所有可采原则的表现完全相同构造反例。 -/
def Omissible (history : X → Nat → Bool) (adoptable : X → Prop) (i : Nat) :=
  ∃ x, adoptable x ∧ history x i = false

theorem differentCharacters :
    ∃ (h : Bool → Nat → Bool) (a : Bool → Prop),
      a true ∧ a false ∧ h true ≠ h false ∧ h true 0 = true ∧ ¬ Omissible h a 0 := by
  let h : Bool → Nat → Bool := fun b t => if t = 0 then true else b
  refine ⟨h,fun _ => True,True.intro,True.intro,?_,rfl,?_⟩
  · intro e
    have bad : true = false := congrFun e 1
    exact Bool.noConfusion bad
  · intro ⟨_,_,bad⟩
    exact Bool.noConfusion (show true = false from bad)

/- 第 175–177 页。判词只看此事是否出自此人自取的原则、当时是否
清醒、是否违法。回忆时点只能影响可回忆的范围。归属判据是解释性补设。 -/
def Censure (history : X → Nat → Bool) (adopted : A → X → Prop)
    (sane forbidden : Nat → Prop) (a : A) (i now : Nat) :=
  i ≤ now ∧ sane i ∧ forbidden i ∧ ∃ x, adopted a x ∧ history x i = true

theorem laterCensure (history : X → Nat → Bool) (adopted : A → X → Prop)
    (sane forbidden : Nat → Prop) (a : A) (i j k : Nat) (past : i ≤ j) (later : j ≤ k) :
    Censure history adopted sane forbidden a i j ↔ Censure history adopted sane forbidden a i k :=
  ⟨fun h => ⟨Nat.le_trans h.1 later,h.2⟩,fun h => ⟨past,h.2⟩⟩

/- 第 175、179 页。经验序列相同仍可分配给不同作者，除非另有原则归属条件。
仅仅辨认行动规律，无法从中读出谁自取了原则。 -/
theorem authorshipGap :
    ∃ (h : Unit → Nat → Bool) (owner other : Bool → Unit → Prop),
      (∀ i, h () i = h () (i+1)) ∧
      Censure h owner (fun _ => True) (fun _ => True) true 0 0 ∧
      ¬ Censure h other (fun _ => True) (fun _ => True) true 0 0 := by
  exact ⟨fun _ _ => true,fun a _ => a = true,fun a _ => a = false,
    fun _ => rfl,⟨Nat.le_refl _,True.intro,True.intro,(),rfl,rfl⟩,
    fun ⟨_,_,_,_,e,_⟩ => Bool.noConfusion e⟩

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

/- 第 23–25 页及第 88–90 页。取任意长的有限观察段。每一观察都
符合预期，且所有观察者赞同同一预期；同样的证据却容许下一例不同。
用保持证据的变换表征能否断定某项判断，沿用第一批判的判据。 -/
theorem expectation (n : Nat) :
    ∃ (result : Bool → Nat → Prop) (assent : Bool → Prop),
      (∀ a, assent a) ∧ (∀ w i, i < n → result w i) ∧
      ¬ KrV.Settled (fun u v => ∀ i, i < n → (result u i ↔ result v i))
        (fun w => result w n) := by
  let r : Bool → Nat → Prop := fun w i => i < n ∨ w = true
  refine ⟨r,fun _ => True,fun _ => True.intro,fun _ _ h => Or.inl h,?_⟩
  intro determined
  have h : r false n := determined true false
    (fun _ hi => ⟨fun _ => Or.inl hi,fun _ => Or.inl hi⟩) (Or.inr rfl)
  exact h.elim (Nat.lt_irrefl n) Bool.noConfusion

/- 第 118–119 页。量的三项。给定同好的一群和其中一人，普遍法则
在该群及个人层次均适用。反向的两次跳跃各取反例。这里仅检验效力范围。 -/
def Shared (likes valid : A → I → Prop) := ∀ a i, likes a i → valid a i

theorem scopeSteps :
    ∃ likes v w : Bool → Bool → Prop,
      likes true true ∧ v true true ∧ ¬ Shared likes v ∧
      Shared likes w ∧ ¬ Universal w := by
  let likes : Bool → Bool → Prop := fun _ i => i = true
  exact ⟨likes,fun a _ => a = true,likes,rfl,rfl,
    fun h => Bool.noConfusion (h false true rfl),fun _ _ h => h,
    fun all => Bool.noConfusion (all true false)⟩

end PhilosophyLean.KantCritiques.KpV.Reading


namespace PhilosophyLean.KantCritiques.KU.Discovery
open PhilosophyLean.KantCritiques.KU.Reflection

variable {A C X Y : Type}

/- 导论 VI，XXXVI–XXXVIII。known 只表已认出的归属。
两条异质法则先分别有解释，后来发现某一原则统摄二者。
把异质性简化为项目有别。未发现联结不等于对象间没有联结。 -/
def Joined (known : C → X → Prop) (x y : X) :=
  ∃ c, known c x ∧ known c y

def Find (before after : C → X → Prop) (x y : X) :=
  x ≠ y ∧ (∃ c, before c x) ∧ (∃ c, before c y) ∧
    ¬ Joined before x y ∧ Joined after x y

/- XXXVII。以待统一的一对法则为任务。aim 是所要求的认识任务，
fit 是就达成该任务而言愉快有根据。把康德关于达成意图的命题单列；
它既不从因果图式推出，也不描述每个人当前是否觉察到这种愉快。 -/
theorem sharedSuccess {before after : C → X → Prop} {x y : X}
    (found : Find before after x y) (aim fit : A → X → X → Prop)
    (task : ∀ a u v, u ≠ v → (∃ c, before c u) → (∃ c, before c v) → aim a u v)
    (fulfillment : ∀ a u v, aim a u v → Joined after u v → fit a u v) :
    ∃ c, after c x ∧ after c y ∧ (¬ before c x ∨ ¬ before c y) ∧
      ∀ a, fit a x y := by
  obtain ⟨ne,hx,hy,old,now⟩ := found
  obtain ⟨c,l,r⟩ := now
  refine ⟨c,l,r,?_,fun a => fulfillment a x y (task a x y ne hx hy) ⟨c,l,r⟩⟩
  by_cases h : before c x
  · exact Or.inr (fun k => old ⟨c,h,k⟩)
  · exact Or.inl h

/- XXXVII–XXXVIII。两种情形有相同的因果次序，开始时已各有归属。
保持任务不变，能否见到新的共同解释仍须看具体经验。 -/
theorem contingentFind :
    (∀ n, KrV.ObjectiveOrder KrV.earlierState n) ∧
    (∀ w x, ∃ c, Cases w c x) ∧
    Find (Cases false) (Cases true) false true ∧
    ¬ Find (Cases false) (Cases false) false true := by
  obtain ⟨order,each,all,_⟩ := causalOrderLeavesOpen
  obtain ⟨c,linked⟩ := all [false,true]
  refine ⟨order,each,⟨Bool.noConfusion,each false false,each false true,?_,
    ⟨c,linked false (by simp),linked true (by simp)⟩⟩,fun h => h.2.2.2.1 h.2.2.2.2⟩
  intro ⟨a,left,right⟩
  exact Bool.noConfusion ((left.2.resolve_left Bool.noConfusion).symm.trans
    (right.2.resolve_left Bool.noConfusion))

/- XXXIX–XL 回看 XXXI–XXXVI。任何给定的观察初段既容许延续探究
而始终无最后原则，也容许以后遇阻。第一种续展用自然数上界，
第二种只让新项归属自身；两者对已考察的项目和候选原则必须一致。
故第二种在旧初段也改用上界关系。 -/
def Cut (n c x : Nat) := (x ≤ n ∧ x ≤ c) ∨ c = x

theorem openLimit (n : Nat) :
    (∀ c x, x ≤ n → (Cut n c x ↔ x ≤ c)) ∧
    PossibleInquiry (fun c x : Nat => x ≤ c) ∧
    ¬ Systematic (fun c x : Nat => x ≤ c) (fun _ => True) ∧
    ¬ PossibleInquiry (Cut n) := by
  refine ⟨?_,inquiryCriterion.mpr noLastPrinciple.1,noLastPrinciple.2,?_⟩
  · intro c x small
    constructor
    · intro h
      cases h with
      | inl k => exact k.2
      | inr e => exact e ▸ Nat.le_refl c
    · exact fun le => Or.inl ⟨small,le⟩
  · intro plan
    apply (observationsUnderdetermine n).2.2.2.2
    intro xs
    obtain ⟨c,all⟩ := inquiryCriterion.mp plan xs
    refine ⟨c,?_⟩
    intro x hx
    exact (all x hx).imp And.left id

/- 导论 VII，XLII–XLV。判断者的全部条件可以不同。
只须抽出共同的认识条件 core，并另证就此对象而言协调只取决于
这些条件。后一点比两人都能认识对象强，不能略去。 -/
theorem sharedForm {t : Taste A X C} {a : A} {x : X}
    (core : C → Y) (shared : ∀ b, core (t.conditions a) = core (t.conditions b))
    (depends : ∀ c d, core c = core d → (t.harmony c x ↔ t.harmony d x))
    (joy : t.actual a x false) (basis : t.actual a x false → Accounted t a x)
    (sensory : ¬ t.charm a x) (aim : ¬ t.aim a x) (concept : ¬ t.concept a x) :
    Exemplary t x := by
  have fit := (((basis joy).resolve_left sensory).resolve_left aim).resolve_left concept
  exact fun b => (depends _ _ (shared b)).mp fit

/- XLIV–XLV。固定同一个对象概念，改换具体给出的形式。
两种形式对所有人的判准相同，只有其中一种契合。
这是检验从普遍要求倒推概念预测的反例。 -/
theorem formTrial :
    ∃ (t : Taste Bool Bool Unit) (kind : Bool → Unit),
      Common t ∧ Pure t true true ∧ Exemplary t true ∧
      ¬ KrV.Settled (fun u v => kind u = kind v) (Exemplary t) := by
  let t : Taste Bool Bool Unit := {
    actual := fun _ x _ => x = true
    conditions := fun _ => ()
    harmony := fun _ x => x = true
    concept := fun _ _ => False
    aim := fun _ _ => False
    charm := fun _ _ => False }
  have common : Common t := fun _ _ => rfl
  have fit : Exemplary t true := commonSense (a := true) common rfl
  exact ⟨t,fun _ => (),common,⟨rfl,Iff.rfl,id,id,id⟩,fit,
    KrV.separates (u := true) (v := false) rfl fit (fun h => Bool.noConfusion (h false))⟩

/- 导论 II，XIX–XX，IX，LII–LIV。令 manifest 把候选根据联系到
感性后果。这里检验将共同后果倒推为同一根据需要的额外条件。
若每一类根据都可以任取单项，倒推对所有选择成立恰好要求映射单射。
这是对一种解释的检验，不将根据当作可观察的自然原因。 -/
theorem sameEffect (manifest : C → X) :
    (∀ natural practical : C → Prop,
      (∃ u v, natural u ∧ practical v ∧ manifest u = manifest v) →
      ∃ c, natural c ∧ practical c) ↔
    (∀ u v, manifest u = manifest v → u = v) := by
  constructor
  · intro h u v e
    obtain ⟨c,l,r⟩ := h (fun c => c = u) (fun c => c = v) ⟨u,v,rfl,rfl,e⟩
    exact l.symm.trans r
  · intro injective natural practical h
    obtain ⟨u,v,l,r,e⟩ := h
    exact ⟨u,l,(injective u v e).symm ▸ r⟩

end PhilosophyLean.KantCritiques.KU.Discovery

namespace PhilosophyLean.KantCritiques.KrV.Trial

open Review

/- A 序 f0016 与 A3。只谈某个对象不能推出在一切经验之外立论。
   同一事物的外观可谈，终项仍未定。这里专检验把形而上学断言
   限定为断定一个超经验终项的读法。 -/
theorem thoughtLimit :
    (∀ b, edge b (some 0) (some 1)) ∧
    ¬ Settled sameTrack endpoint ∧ ¬ Settled sameTrack (fun b => ¬ endpoint b) := by
  refine ⟨fun _ => rfl,accessLimit.2,?_⟩
  apply separates (u:=false) (v:=true) (fun _ _ => Iff.rfl)
  · rintro ⟨_ | i,h,stop⟩
    · exact Bool.noConfusion h
    · exact stop (some (i+1)) rfl
  · exact fun no => no ⟨none,rfl,fun _ h => h⟩

/- A 序 f0019，对读 B 675–681。若甲的保证依赖乙的保证，
   失效可逐级回传。任意两题相通是比共用原则更强的补设。 -/
theorem jointWarrant {Q : Type} (needs : Q → Q → Prop) (safe fits : Q → Prop)
    (localTest : ∀ x, safe x → fits x)
    (depend : ∀ x y, needs x y → safe x → safe y)
    (linked : ∀ x y, ∃ n, Steps needs x n y)
    (fails : ∃ y, ¬ fits y) : ∀ x, ¬ safe x := by
  obtain ⟨y,no⟩ := fails
  intro x hx
  obtain ⟨n,path⟩ := linked x y
  apply no
  apply localTest
  clear no
  induction path with
  | beginAt => exact hx
  | more _ e ih => exact depend _ _ e ih

/- A 序 f0026–27、A12–14。每个条目从同一出发点经有限次操作
   可得，却没有统一的完成阶段。步数上界只检验逐项搜集。 -/
theorem inventory :
    (∀ x, ∃ n, Steps (fun i j : Nat => j = i+1) 0 n x) ∧
    ¬ ∃ bound, ∀ x, ∃ n, n ≤ bound ∧ Steps (fun i j : Nat => j = i+1) 0 n x := by
  constructor
  · intro x
    induction x with
    | zero => exact ⟨0,.beginAt⟩
    | succ i ih =>
      obtain ⟨n,h⟩ := ih
      exact ⟨n+1,.more h rfl⟩
  · intro ⟨b,h⟩
    obtain ⟨n,le,path⟩ := h (b+1)
    have len : ∀ i j, Steps (fun a k : Nat => k = a+1) 0 i j → j = i := by
      intro i j p
      induction p with
      | beginAt => rfl
      | more _ e ih => exact e.trans (congrArg Nat.succ ih)
    rw [← len n (b+1) path] at le
    exact Nat.not_succ_le_self b le

/- A 序 f0023、A92–94，B 序 538–559。每次都有某种规定，甚至
   每次都唯一，仍未得共同规定。再加“任何一次规定都包含同一功能”
   才能过渡。旧模型用假言判断及机能同一来支持事件这个特例。 -/
theorem determinationGap :
    (∃ useConcept : Bool → Bool → Prop,
      (∀ x, ∃ c, useConcept x c ∧ ∀ d, useConcept x d → d = c) ∧
      ¬ ∃ c, ∀ x, useConcept x c) ∧
    (∀ n, history.applies .causality n) := by
  refine ⟨⟨fun x c => c = x,fun x => ⟨x,rfl,fun _ e => e⟩,?_⟩,
    fun n => categoryOfEvent history (chronologyModel.1 n)⟩
  exact fun ⟨_,h⟩ => Bool.noConfusion ((h false).symm.trans (h true))

/- B 568–585、608–643。同一模型中限制“每个根据都再受制约”
   的量域，保留所有可见关系。借用前例中的直接终项假设。 -/
theorem twoAspects :
    (∃ b, finalGround b ∧ ∀ i j, edge b (some i) (some j) →
      ∃ k, edge b (some j) (some k)) ∧
    ¬ ∃ b, finalGround b ∧ everyGroundConditioned b :=
  ⟨⟨true,clash.1,fun _ j _ => ⟨j+1,rfl⟩⟩,fun ⟨b,h⟩ => clash.2.2.1 b h⟩

/- B 1112–1131。不同的表象可以指向同一个常住者。对该常住者
   确有知觉且内在者不能常住，才可沿用驳斥。两类穷尽单列。 -/
theorem changingReference {R T : Type} {s : Sensibility R} (p : Perception s)
    (sign : Bool → T) (ref : T → R) (varies : sign false ≠ sign true)
    (one : ref (sign false) = ref (sign true)) (inside : R → Prop)
    (casesOf : ∀ x, inside x ∨ s.outer x)
    (moves : ∀ a b, inside (ref a) → ref a = ref b → a = b)
    (seen : p.perceived (ref (sign false))) :
    ∃ x, Actual p x ∧ s.spatial x ∧ s.temporal x := by
  apply refutationB p (fun x => x = ref (sign false)) one
  · exact fun _ => ⟨_,seen,rfl⟩
  · intro x _ e
    subst x
    exact (casesOf _).resolve_left (fun h => varies (moves _ _ h one))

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

/- A6–9，B 1355–1435。按标志是否已含而分。只许使隐含内容
   显出的分析，任意有限多次仍不能产生缺失的标志。 -/
theorem analyticLimit {M : Type} (c : M → Prop) (m : M) (absent : ¬ c m)
    (steps : List ((M → Prop) → M → Prop))
    (unfolds : ∀ f, f ∈ steps → ∀ d, Fits (f d) d)
    (allowed : (M → Prop) → Prop)
    (law : ∀ d, Fits c d → allowed d → d m) :
    ¬ strip steps c m ∧ ¬ allowed c :=
  ⟨residue (fun d => ¬ d m) steps
    (fun f hf d h yes => h (unfolds f hf d m yes)) c absent,
    (synthetic_needs_restriction absent allowed law).2⟩

end PhilosophyLean.KantCritiques.KrV.Trial

namespace PhilosophyLean.KantCritiques.KrV.Sequences

/- B 第一类比 6401–6439。补设证明同一对象的不同时间关系
   必须能用同一个承载者作证。固定参照时点，任取另一时点即可
   得到全程共同者。反例取任意两时点都可换一个承载者。 -/
theorem oneTime {T S : Type} (seen : T → S → Prop) (base : T)
    (joint : ∀ t, JointAnchor seen base t)
    (same : ∀ t u a b, seen base a → seen t a → seen base b → seen u b → a = b) :
    ∃ s, ∀ t, seen t s := by
  obtain ⟨s,h,_⟩ := joint base
  refine ⟨s,?_⟩
  intro t
  obtain ⟨r,hb,ht⟩ := joint t
  exact same t base r s hb ht h h ▸ ht

/- 同一个自然数时序，每一项载体只持续到自身编号为止。 -/
theorem shiftingAnchor :
    (∀ t u : Nat, JointAnchor (fun n k : Nat => n ≤ k) t u) ∧
    ¬ (∃ k : Nat, ∀ t : Nat, t ≤ k) :=
  ⟨fun t u => ⟨max t u,Nat.le_max_left _ _,Nat.le_max_right _ _⟩,
   fun ⟨k,h⟩ => Nat.not_succ_le_self k (h (k+1))⟩

/- B 第二类比 6465–6600。固定一次先甲后乙的把握，房屋
   还允许逆向，顺流船的同一事件不允许。进一步追问：即使有
   定向，能否仅凭这两个阶段辨认发生者的具体先因？ -/
theorem shipOrder :
    ∃ (order : Bool → Bool → Bool → Prop) (voyage : Bool → Bool → Bool → Prop) (cause : Bool → Bool),
      (∀ w, order w false true) ∧ order false true false ∧ ¬ order true true false ∧
      ¬ Settled (fun u v => order u false true ↔ order v false true)
        (fun w => ¬ order w true false) ∧
      (∀ u a b, voyage u a b ↔ order true a b) ∧
      ¬ Settled (fun u v => ∀ a b, voyage u a b ↔ voyage v a b)
        (fun w => cause w = true) := by
  let o : Bool → Bool → Bool → Prop := fun w a b => a ≠ b ∧ (a = false ∨ w = false)
  have normal : ∀ w, o w false true := fun _ => ⟨Bool.noConfusion,Or.inl rfl⟩
  have rev : o false true false := ⟨Bool.noConfusion,Or.inr rfl⟩
  have fixed : ¬ o true true false := fun h => h.2.elim Bool.noConfusion Bool.noConfusion
  exact ⟨o,fun _ => o true,id,normal,rev,fixed,separates (u:=true) (v:=false)
    ⟨fun _ => normal _,fun _ => normal _⟩ fixed (fun no => no rev),
    (fun _ _ _ => Iff.rfl),separates (u:=true) (v:=false) (fun _ _ => Iff.rfl)
      rfl Bool.noConfusion⟩

end PhilosophyLean.KantCritiques.KrV.Sequences

namespace PhilosophyLean.KantCritiques.KpV.Precepts

open Preface Reading
variable {A I X W S : Type}

/- 序第 10 页注、§6 注第 53 页、§7 第 56 页及第 188–189 页。
   两种解释的自然前因相同。若“纯粹意识”所凭的记录完全由这些
   前因给出，就不能同时辨认两解释中不同的法则效力。 -/
theorem awareness {D : Type} (record : Bool → D)
    (natural : ∀ u v, (∀ x, (casesOfWill u False).antecedent x ↔
      (casesOfWill v False).antecedent x) → record u = record v) :
    ¬ ∃ readLaw : D → Prop, ∀ w,
      readLaw (record w) ↔ Universal (casesOfWill w False).rule.valid := by
  intro ⟨readLaw,h⟩
  have hit := (h true).mpr (fun _ _ => True.intro)
  rw [natural true false sameHistory.1] at hit
  exact Bool.noConfusion ((h false).mp hit () false)

/- 第 27 页。把经验可查验解作在固定深度内能分出。
   有限分辨上界并不阻止数学模型继续分。只有把可分性等同于
   该深度内可查，才引入冲突。以每次二分的层次记号作例。 -/
theorem depthTest (cap : Nat) :
    (∀ n, ∃ y, KrV.Steps (fun i j : Nat => j = i+1) 0 n y ∧
       ∃ z, z = y+1) ∧
    ¬ (∀ n y, KrV.Steps (fun i j : Nat => j = i+1) 0 n y → n ≤ cap) := by
  have div := KrV.division (fun _ : Nat => True)
    (sub:=fun i j => j = i+1) (whole:=0) True.intro (fun _ _ h _ => h)
    (fun i _ => ⟨i+1,rfl⟩)
  obtain ⟨x,h,_⟩ := div (cap+1)
  exact ⟨fun n => by
    obtain ⟨y,path,_,more⟩ := div n
    exact ⟨y,path,more⟩,fun all => Nat.not_succ_le_self cap (all _ _ h)⟩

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

/- §3 第 40–44 页。局部预期愉悦与持续愉悦的强读法。
   两种选择都可比较，只看当前会严格偏好前者，但反而失去
   以后每期的满足。未把时时优化归给康德。 -/
theorem oneEnjoyment :
    ∃ joy : Bool → Nat → Nat, joy true 0 > joy false 0 ∧
      (∀ n, joy false n > 0) ∧ (∀ n, joy true (n+1) = 0) ∧
      ¬ (∀ n, joy true n > 0) :=
  ⟨fun b i => if b then (if i = 0 then 2 else 0) else 1,
    by decide,fun _ => Nat.zero_lt_succ _,fun _ => rfl,fun h => Nat.lt_irrefl 0 (h 1)⟩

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

/- 第 183–184 页。以存在的根据不变、两种自取原则分别表现为
   两条各自守律的行动史为模型。容许另一原则是补设。 -/
theorem creatorLimit :
    ∃ (origin : Bool → Unit) (state : Bool → Nat → Bool),
      (∀ u v, origin u = origin v) ∧
      (∀ u v i, state u i = state v i → state u (i+1) = state v (i+1)) ∧
      (∀ i, state true i = true ∧ Omissible state (fun v => origin true = origin v) i) ∧
      ¬ (∀ u v, origin u = origin v → state u 0 = state v 0) :=
  ⟨fun _ => (),fun b _ => b,fun _ _ => rfl,fun _ _ _ h => h,
   fun _ => ⟨rfl,false,rfl,rfl⟩,fun all => Bool.noConfusion (all true false rfl)⟩

/- 第 36、57–58 页。同一要求对两类意志都有效，能否采纳相反
   准则却有差别。以该可能性解释为何法则对有限者带强制形式。 -/
def CanOppose (possible conforms : A → I → Prop) (a : A) :=
  ∃ i, possible a i ∧ ¬ conforms a i

theorem holyContrast :
    ∃ (valid possible conforms : Bool → Bool → Prop),
      Universal valid ∧ (∀ a, ∃ i, possible a i ∧ conforms a i) ∧
      (∀ a i, possible a i → conforms a i → valid a i) ∧
      CanOppose possible conforms false ∧ ¬ CanOppose possible conforms true :=
  ⟨fun _ _ => True,fun a i => a = false ∨ i = true,fun _ i => i = true,
    fun _ _ => True.intro,fun _ => ⟨true,Or.inr rfl,rfl⟩,fun _ _ _ _ => True.intro,
    ⟨false,Or.inl rfl,Bool.noConfusion⟩,
    fun ⟨_,h,no⟩ => no (h.resolve_left Bool.noConfusion)⟩

/- §4 注第 49 页。把有记录和无记录两类寄存分开。
   第一类的信任不随第二类的公开许可一道消失。 -/
theorem documentedDeposit (a : A) :
    ∃ ds : Bool → Deposit A, Public (ds false) ∧ (∀ x, (ds false).mayDeny x) ∧
      ¬ Viable (ds false) ∧ Public (ds true) ∧ Viable (ds true) := by
  let ds : Bool → Deposit A := fun b =>
    ⟨fun _ _ => b = true,fun _ _ => b = true,fun _ => b = false,fun _ _ h => h⟩
  have pub : ∀ b, Public (ds b) := fun _ _ _ p q => Bool.noConfusion (p.symm.trans q)
  exact ⟨ds,pub false,fun _ => rfl,selfDefeat _ (pub false) (fun _ => rfl),
    pub true,⟨a,a,rfl⟩⟩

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

/- §1 第 [3]–5 页。用给定表象的来源及其指向作两个独立变量。
   同一个感性输入可就对象判断，也可就主体感受判断。 -/
theorem direction :
    ∃ (source object : Bool × Bool → Bool),
      (∀ s o, ∃ x, source x = s ∧ object x = o) ∧
      ¬ ∃ classify : Bool → Bool, ∀ x, object x = classify (source x) :=
  ⟨Prod.fst,Prod.snd,fun s o => ⟨(s,o),rfl,rfl⟩,
    KpV.Reading.dutiesNeedContext Prod.fst Prod.snd
      (u:=(false,true)) (v:=(false,false)) rfl Bool.noConfusion⟩

/- §2 第 5–7 页。宫殿的两种可能。单看改换利害条件后仍有
   愉悦，无法排除两条根据恰好彼此替代。这个补例只检验旧模型
   Disinterested 的力度，不是对宫殿例中判断者的心理归因。 -/
theorem palace :
    ∃ (t : Taste Unit Unit Unit) (form gain : Bool → Prop),
      (∀ i, t.actual () () i ↔ form i ∨ gain i) ∧
      Disinterested t () () ∧ t.actual () () false ∧
      (∀ i, gain i → i = true) ∧ ¬ (∀ i, t.actual () () i → form i) := by
  let t : Taste Unit Unit Unit :=
    ⟨fun _ _ _ => True,fun _ => (),fun _ _ => True,fun _ _ => False,
     fun _ _ => False,fun _ _ => False⟩
  refine ⟨t,fun i => i = false,fun i => i = true,?_,Iff.rfl,True.intro,
    fun _ h => h,fun all => Bool.noConfusion (all true True.intro)⟩
  intro i
  cases i <;> simp [t]

/- §§3–5 第 9–16 页。即使将外部行为的合规性全部给定，
   动机仍可能不同。沿用第二批判对行为的估价。 -/
theorem conduct :
    ¬ KrV.Settled (fun a b : KpV.Deed => a.conforms = b.conforms) KpV.Worth := by
  obtain ⟨x,y,hx,hy,yes,no⟩ := KpV.exercises True True.intro
  exact KrV.separates (u:=x) (v:=y) (hx.trans hy.symm) yes no

/- §6 第 17–18 页。抽出共享条件，另设若协调随私人差别变动，
   此差别必可被判断者察觉为私人根据。用这一可察觉性补设复用
   导论的 sharedForm。结论为模型中应赞同，不是实际意见。 -/
theorem noticeCondition {t : Taste A X C} {a : A} {x : X}
    (core : C → Y) (shared : ∀ b, core (t.conditions a) = core (t.conditions b))
    (noticed : Prop)
    (detect : ∀ c d, core c = core d → t.harmony c x → ¬ t.harmony d x → noticed)
    (noneSeen : ¬ noticed) (pure : Pure t a x)
    (grounds : t.actual a x false → Accounted t a x) : Exemplary t x := by
  have transfer : ∀ c d, core c = core d → t.harmony c x → t.harmony d x := by
    intro c d e h
    by_cases k : t.harmony d x
    · exact k
    · exact False.elim (noneSeen (detect c d e h k))
  obtain ⟨joy,neutral,concept,goal,charm⟩ := pure
  exact sharedForm (t:=t) (a:=a) (x:=x) core shared
    (fun c d e => ⟨transfer c d e,transfer d c e.symm⟩)
    (neutral.mp joy) grounds charm goal concept

/- 第 17、26 页。固定共同认识条件，不妨另有一个没有被发现
   的私人差异。两人都不受利害改变，第一人的实际快感在这里
   甚至合乎其本人的协调条件，仍不足以移到另一人。 -/
theorem privateDifference :
    ∃ (t : Taste Bool Unit (Unit × Bool)) (noticed : Prop),
      (∀ a b, (t.conditions a).1 = (t.conditions b).1) ∧
      (∀ b, Disinterested t b ()) ∧ Pure t true () ∧
      (∀ b, t.actual b () false ↔ OughtAssent t b ()) ∧
      ¬ noticed ∧ ¬ Exemplary t () := by
  let t : Taste Bool Unit (Unit × Bool) :=
    ⟨fun a _ _ => a = true,fun a => ((),a),fun c _ => c.2 = true,
     fun _ _ => False,fun _ _ => False,fun _ _ => False⟩
  exact ⟨t,False,fun _ _ => rfl,fun _ => Iff.rfl,⟨rfl,Iff.rfl,id,id,id⟩,
    fun _ => Iff.rfl,id,fun all => Bool.noConfusion (all false)⟩

/- §8 第 23–26 页。给定个体玫瑰的普遍赞同要求与比较所得
   的种概念概括分开。导论原模型只给出不受概念同一性保证；
   以下求出一朵同种而判断不同的具体见证。 -/
theorem roses :
    ∃ (t : Taste Bool Bool Unit) (kind : Bool → Unit) (x y : Bool),
      Common t ∧ kind x = kind y ∧ Exemplary t x ∧ ¬ Exemplary t y ∧
      ¬ (∀ z, kind z = kind x → Exemplary t z) := by
  obtain ⟨t,k,h,_,_,no⟩ := formTrial
  by_cases claim : ∃ x y, k x = k y ∧ Exemplary t x ∧ ¬ Exemplary t y
  · obtain ⟨x,y,e,yes,miss⟩ := claim
    exact ⟨t,k,x,y,h,e,yes,miss,fun all => miss (all y e.symm)⟩
  · apply False.elim
    apply no
    intro x y e yes
    by_cases m : Exemplary t y
    · exact m
    · exact False.elim (claim ⟨x,y,e,yes,m⟩)

/- 导论 LVI、§45 第 177–178 页。制作时有意图、判断时不靠
   目的可并存。常量条件只用来显示这种并存不排除自然物。 -/
theorem artAsNature :
    ∃ (t : Taste Bool Bool Unit) (made : Bool → Prop),
      made true ∧ ¬ made false ∧
      (∀ x, Pure t true x ∧ Exemplary t x) ∧
      ¬ (∀ x, made x → t.aim true x) := by
  let t : Taste Bool Bool Unit :=
    ⟨fun _ _ _ => True,fun _ => (),fun _ _ => True,fun _ _ => False,
     fun _ _ => False,fun _ _ => False⟩
  have c : Common t := fun _ _ => rfl
  have clean : ∀ x, Pure t true x := fun _ => ⟨True.intro,Iff.rfl,id,id,id⟩
  exact ⟨t,fun b => b = true,rfl,Bool.noConfusion,
    fun x => ⟨clean x,commonSense c (freePlay (clean x) (fun _ =>
      Or.inr (Or.inr (Or.inr True.intro))))⟩,fun all => all true rfl⟩

end PhilosophyLean.KantCritiques.KU.Liking

namespace PhilosophyLean.KantCritiques.KU.Geniality

/- §§46–48 第 179–186 页。若一条可教授的制作规则足以决定
   美，则依同一技法的两件作品应得到相同判断。沿用导论模型
   给出相反的解释，检验从可制作到可按规则断美的一步。 -/
theorem craftLimit :
    ∃ (t : Taste Bool Bool Unit) (technique : Bool → Unit),
      Common t ∧ Pure t true true ∧
      ¬ ∃ assess : Unit → Prop, ∀ x, Exemplary t x ↔ assess (technique x) := by
  obtain ⟨t,k,c,p,_,gap⟩ := Discovery.formTrial
  refine ⟨t,k,c,p,?_⟩
  intro ⟨rule,all⟩
  apply gap
  intro x y same yes
  apply (all y).mpr
  rw [← same]
  exact (all x).mp yes

/- §§46–47，AA V 307、309–310。taught 限于可教的充分制作程序。transfer
把这种程序连到判美准则。split 另加来源穷尽。训练所得的工艺在同一作品
中仍可与禀赋协作。若把 taught 扩及一切可学步骤，便误读了 §47。 -/
theorem sourceOfRule {R : Type} (constitutes taught natural test : R → Prop)
    (needed : ∃ r, constitutes r)
    (split : ∀ r, constitutes r → taught r ∨ natural r)
    (transfer : ∀ r, constitutes r → taught r → test r)
    (noTest : ¬ ∃ r, test r) :
    ∃ r, constitutes r ∧ natural r ∧ ¬ taught r := by
  obtain ⟨r,h⟩ := needed
  have no : ¬ taught r := fun a => noTest ⟨r,transfer r h a⟩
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

theorem referenceTerminates {I M : Type} (q : Route I M) :
    ∃ i, q.terminus = i :=
  ⟨q.terminus, rfl⟩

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

/- A21's note rejects the then current use of "Aesthetik" for a science of
taste: empirical criteria cannot guarantee an a priori law.  The existing
finite-sample result supplies the relevant limit without treating the note
as part of the space/time deduction. -/
theorem tasteSampleLimit (n : Nat) :
    ∃ criterion : Nat → Prop,
      (∀ i, i ≤ n → criterion i) ∧ ¬ (∀ i, criterion i) :=
  sampleLimit n

/- A23--25.  "Outside" and "beside" already use a spatial ordering.  The
modal asymmetry is represented separately: objects may be removed while the
form remains, but an outer object without the form is not admitted. -/
theorem spaceObjectAsymmetry {W : Type} (outer spatial : W → Prop)
    (condition : ∀ w, outer w → spatial w)
    (emptySpace : ∃ w, spatial w ∧ ¬ outer w) :
    ¬ (∃ w, outer w ∧ ¬ spatial w) ∧
      ¬ (∀ w, spatial w → outer w) :=
  asymmetry outer spatial condition emptySpace

/- The unity claim at A25 construes particular spaces as restrictions of
one space, not as components from which it is assembled.  The following
model verifies the restriction reading.  The alleged priority of the whole
is still an interpretive premise; the set-theoretic model does not prove it. -/
def Region (X : Type) := X → Prop

def IsPart {X : Type} (whole part : Region X) := ∀ x, part x → whole x

theorem partsAsRestrictions :
    ∃ (whole left right : Region Bool),
      IsPart whole left ∧ IsPart whole right ∧
      ¬ IsPart left whole ∧ ¬ IsPart right whole ∧
      (∀ x, whole x ↔ left x ∨ right x) := by
  refine ⟨fun _ => True, fun x => x = false, fun x => x = true,
    fun _ _ => True.intro, fun _ _ => True.intro, ?_, ?_, ?_⟩
  · intro h
    exact Bool.noConfusion (h true True.intro)
  · intro h
    exact Bool.noConfusion (h false True.intro)
  · intro x
    cases x <;> simp

/- A25's "infinite given magnitude" is not identified with a completed set
of points here.  This weaker progression model only checks that every given
finite restriction can be enlarged; it therefore records, rather than
silently settles, the stronger thesis in Kant's wording. -/
theorem everyFiniteRestrictionExtends (n : Nat) :
    ∃ m, n < m :=
  ⟨n + 1, Nat.lt_succ_self n⟩

/- A26--30 qualifies the spatial judgment by the human standpoint.  The
unqualified thesis about things in general does not follow merely from its
validity for every appearance.  This countermodel expresses the scope gap;
it neither asserts nor denies that things in themselves are spatial. -/
def ValidFor {X : Type} (domain claim : X → Prop) :=
  ∀ x, domain x → claim x

theorem appearanceScopeDoesNotExpand :
    ∃ (appearance spatial : Bool → Prop),
      ValidFor appearance spatial ∧
      ¬ (∀ x, spatial x) := by
  refine ⟨fun x => x = true, fun x => x = true, fun _ h => h, ?_⟩
  intro all
  exact Bool.noConfusion (all false)

/- Empirical reality and transcendental ideality are compatible only after
their domains are distinguished.  `absolute` is deliberately independent:
an extra bridge would be needed to infer it from appearance-validity. -/
theorem empiricalWithoutAbsolute :
    ∃ (appearance spatial : Bool → Prop) (absolute : Prop),
      ValidFor appearance spatial ∧ ¬ absolute := by
  exact ⟨fun _ => True, fun _ => True, False, fun _ _ => True.intro, id⟩

/- A28--30 compares space with colour and taste only to reject the analogy.
Accidental variation in a sensation and a necessary condition on all outer
appearances are logically different axes. -/
theorem sensationVariationIsNotFormCondition :
    ∃ (outer form colour : Bool → Prop),
      ValidFor outer form ∧
      (∃ x y, outer x ∧ outer y ∧ colour x ∧ ¬ colour y) ∧
      ¬ ValidFor outer colour := by
  refine ⟨fun _ => True, fun _ => True, fun x => x = true,
    fun _ _ => True.intro, ⟨true, false, True.intro, True.intro, rfl,
      Bool.noConfusion⟩, ?_⟩
  intro all
  exact Bool.noConfusion (all false True.intro)

/- A30--35 repeats for time the non-empirical, necessary, singular and
unbounded-form claims.  Because every representation is itself a state of
mind, the inner form reaches outer representations mediately.  The earlier
`Sensibility` record keeps affection and inner form as explicit Kantian
premises. -/
theorem outerIsAlsoTemporal {R : Type} (s : Sensibility R) {x : R}
    (given : s.given x) (outer : s.outer x) :
    s.temporal x ∧ s.spatial x :=
  ⟨(forms s given).1, (forms s given).2 outer⟩

/- A33 uses an indefinitely extended line as an analogy and immediately
marks the disanalogy: line-parts coexist, time-parts succeed.  The same two
indices can bear both relations without making the relations identical. -/
def Coexists (i j : Nat) := i ≠ j
def Succeeds (i j : Nat) := i < j

theorem lineAnalogyHasALimit :
    Coexists 0 1 ∧ Succeeds 0 1 ∧ ¬ Succeeds 1 0 ∧
      ¬ (∀ i j, Coexists i j → Succeeds i j) := by
  refine ⟨by simp [Coexists], by simp [Succeeds], by simp [Succeeds], ?_⟩
  intro all
  exact (by simp [Succeeds] : ¬ Succeeds 1 0) (all 1 0 (by simp [Coexists]))

/- A34--36 gives time empirical reality for every sensible appearance while
denying absolute reality outside that condition.  As with space, the
qualified law does not license an unrestricted one. -/
theorem temporalScopeDoesNotExpand :
    ∃ (appearance temporal : Bool → Prop),
      ValidFor appearance temporal ∧ ¬ (∀ x, temporal x) :=
  appearanceScopeDoesNotExpand

/- A36--37 records an objection: changes are real; changes are possible only
in time; therefore time is real.  Kant accepts the inference when "real"
means the real form of inner experience, not when it means an independently
subsisting object.  The first theorem reconstructs the valid part; the
second is a countermodel to the equivocal extension. -/
theorem changeRequiresEmpiricalTime {X : Type} (changes temporal : X → Prop)
    (someChange : ∃ x, changes x)
    (condition : ∀ x, changes x → temporal x) :
    ∃ x, temporal x := by
  obtain ⟨x, hx⟩ := someChange
  exact ⟨x, condition x hx⟩

theorem changeDoesNotProveAbsoluteTime :
    ∃ (changes temporal : Bool → Prop) (absolute : Prop),
      (∃ x, changes x) ∧
      (∀ x, changes x → temporal x) ∧
      (∃ x, temporal x) ∧ ¬ absolute := by
  exact ⟨fun x => x = true, fun x => x = true, False,
    ⟨true, rfl⟩, fun _ h => h, ⟨true, rfl⟩, id⟩

/- A38--40 confines the objective use of spatial and temporal principles to
appearances.  Certainty inside that field is compatible with failure of the
same law outside it. -/
theorem fieldValidityHasABoundary :
    ∃ (appearance law : Bool → Prop),
      ValidFor appearance law ∧
      (∃ x, ¬ appearance x ∧ ¬ law x) := by
  exact ⟨fun x => x = true, fun x => x = true, fun _ h => h,
    ⟨false, Bool.noConfusion, Bool.noConfusion⟩⟩

/- A41 closes the inventory: motion requires something movable and change
requires an existent whose determinations succeed one another.  Spatial and
temporal form alone therefore do not supply either empirical datum. -/
theorem pureFormsDoNotSupplyMotionOrChange :
    ∃ (spatial temporal moving changing : Bool → Prop),
      (∃ x, spatial x) ∧ (∃ x, temporal x) ∧
      ¬ (∃ x, moving x) ∧ ¬ (∃ x, changing x) := by
  exact ⟨fun _ => True, fun _ => True, fun _ => False, fun _ => False,
    ⟨true, True.intro⟩, ⟨true, True.intro⟩,
    (fun ⟨_, h⟩ => h), (fun ⟨_, h⟩ => h)⟩

end PhilosophyLean.KantCritiques.KrV.AestheticA1781

namespace PhilosophyLean.KantCritiques.KpV.Section8Notes

variable {A I X : Type}

/- §8 注一，第 60–61 页。康德区分「意志有对象」与「对象的存在是
准则的效力条件」。下例把他人的幸福保留为对象，同时让自然同情在一个
情状中缺失；普遍效力因此不能经由该同情取得。对象由形式怎样被纳入，
不是这个反模型所证明的内容。 -/
def ConditionedBy (valid desire : A → I → Prop) : Prop :=
  ∀ a i, valid a i → desire a i

theorem objectCanRemainWithoutBeingCondition (a : A) :
    ∃ valid object sympathy : A → Bool → Prop,
      Universal valid ∧
      (∀ x i, valid x i → object x i) ∧
      (∃ x i, object x i ∧ ¬ sympathy x i) ∧
      ¬ ConditionedBy valid sympathy ∧
      ¬ Material valid := by
  let valid : A → Bool → Prop := fun _ _ => True
  let object : A → Bool → Prop := fun _ _ => True
  let sympathy : A → Bool → Prop := fun _ i => i = true
  have law : Universal valid := fun _ _ => True.intro
  have absent : ¬ sympathy a false := Bool.noConfusion
  refine ⟨valid,object,sympathy,law,fun _ _ _ => True.intro,
    ⟨a,false,True.intro,absent⟩,?_,?_⟩
  · intro condition
    exact absent (condition a false True.intro)
  · intro material
    exact materialCannotLegislate material law

/- 第 61 页以他人幸福为例。若对象先作为一项可能缺失的目的给定，
它便落回前章的 Material 结构。这里直接复用 §§1–3 的排除结果；
「每个目的都可能缺失」仍是需逐项辩护的前提。 -/
theorem antecedentEndCannotLegislate {valid endGiven : A → I → Prop}
    (needsEnd : ∀ a i, valid a i → endGiven a i)
    (missing : ∃ a i, ¬ endGiven a i) :
    ¬ Universal valid :=
  materialCannotLegislate ⟨endGiven,needsEnd,missing⟩

/- 注二第 62–63 页的伪证友人与管家两个叙事不是新的演绎，而是让
听者分别用利益尺度和道德尺度判断同一行为。Bool 的 true 只标记该行为；
模型所证明的是两种尺度可以分离，不证明普通判断必然如此反应。 -/
structure Assessment (Act : Type) where
  prudent : Act → Prop
  moral : Act → Prop

def SameVerdict (s : Assessment X) : Prop :=
  ∀ x, s.prudent x ↔ s.moral x

theorem falseTestimonySeparatesStandards :
    ∃ s : Assessment Bool,
      s.prudent true ∧ ¬ s.moral true ∧ ¬ SameVerdict s := by
  let s : Assessment Bool :=
    ⟨fun _ => True, fun act => act = false⟩
  refine ⟨s,True.intro,Bool.noConfusion,?_⟩
  intro same
  exact Bool.noConfusion ((same true).mp True.intro)

/- 第 63–64 页。「幸福」是共同标题，并不使关于实现它的经验意见成为
同一规则。每个主体在下例都有一个适合自己的方案，但交叉应用即失败；
这只反驳由共同目的直接跳到同一普遍处方。 -/
theorem commonTitleDoesNotGiveCommonRule :
    ∃ title rule : Bool → Bool → Prop,
      Universal title ∧
      (∀ a, ∃ i, rule a i) ∧
      ¬ Universal rule := by
  let title : Bool → Bool → Prop := fun _ _ => True
  let rule : Bool → Bool → Prop := fun a i => a = i
  refine ⟨title,rule,fun _ _ => True.intro,fun a => ⟨a,rfl⟩,?_⟩
  intro all
  exact Bool.noConfusion (all true false)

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

/- 第 65–67 页的赌博、犯罪与刑罚段落。康德要求「可罚」先以正义为
根据，而不是由刑罚造成的幸福损失反向定义犯罪。若自爱论把犯罪完全
等同于损失，又把损失完全归于受罚，它便容不下虽尚未受罚却已应受罚的
实例。independentDesert 是作者在该段坚持的规范前提，不由模型生成。 -/
theorem independentDesertRefutesPenaltyAccount
    (crime penalized loss : X → Prop)
    (selfLoveAccount : ∀ x, crime x ↔ loss x)
    (lossRequiresPenalty : ∀ x, loss x → penalized x)
    (independentDesert : ∃ x, crime x ∧ ¬ penalized x) : False := by
  obtain ⟨x,wrong,notPenalized⟩ := independentDesert
  exact notPenalized (lossRequiresPenalty x ((selfLoveAccount x).mp wrong))

/- 第 67–68 页论特殊道德感。康德不否认反复守律可产生自我满足，
但拒绝由这一后果取得义务概念。下例保持「感觉出现则已有义务认识」，
同时让一次认识没有相应感觉，因而阻断把感觉当作充分且必要的唯一根据。
这只是方向检验，不是关于感觉发生机制的心理学。 -/
theorem effectDoesNotSupplySoleGround :
    ∃ recognize feel : Bool → Prop,
      (∀ x, feel x → recognize x) ∧
      (∃ x, recognize x ∧ ¬ feel x) ∧
      ¬ (∀ x, recognize x ↔ feel x) := by
  let recognize : Bool → Prop := fun _ => True
  let feel : Bool → Prop := fun x => x = true
  refine ⟨recognize,feel,fun _ _ => True.intro,
    ⟨false,True.intro,Bool.noConfusion⟩,?_⟩
  intro eqv
  exact Bool.noConfusion ((eqv false).mp True.intro)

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

/- §9's rejection of pleasure-first reasoning, tested against the §6
   countermodel.  The earlier pure response and the ought-to-assent condition
   coexist with a failed exemplary judgment.  Consequently no predicate of
   the object alone can reproduce every judge's actual pleasure. -/
theorem privatePleasureCannotGroundCommonVerdict :
    ∃ (t : Taste Bool Unit (Unit × Bool)),
      Pure t true () ∧
      (∀ b, t.actual b () false ↔ OughtAssent t b ()) ∧
      ¬ Exemplary t () ∧
      ¬ ∃ verdict : Unit → Prop, ∀ a, verdict () ↔ t.actual a () false := by
  obtain ⟨t, _, _, _, pure, actual, _, notExemplary⟩ :=
    Liking.privateDifference
  refine ⟨t, pure, actual, notExemplary, ?_⟩
  intro ⟨verdict, represents⟩
  have actualTrue : t.actual true () false := pure.2.1.mp pure.1
  have verdictTrue : verdict () := (represents true).2 actualTrue
  have everyActual : ∀ a, t.actual a () false :=
    fun a => (represents a).1 verdictTrue
  apply notExemplary
  intro a
  exact (actual a).1 (everyActual a)

/- Equal pleasure is not a converse route to a communicable state.  A single
   felt result can mask two distinct underlying states. -/
theorem pleasureAgreementDoesNotRecoverState :
    ∃ (state : Bool → Unit → Bool) (pleasure : Bool → Unit → Prop),
      (∀ a b, pleasure a () ↔ pleasure b ()) ∧ ¬ PublicState state := by
  refine ⟨fun a _ => a, fun _ _ => True, fun _ _ => Iff.rfl, ?_⟩
  intro public
  exact Bool.noConfusion (public false true ())

/- §§9, 21.  Universal possession of the two faculties does not yet determine
   one common proportion of their activity for this representation.  The
   move from capacities shared by all cognizers to the proportion suitable
   for a particular representation therefore remains a substantive premise. -/
theorem commonFacultiesDoNotFixProportion :
    ∃ (imagination understanding : Bool → Prop) (proportion : Bool → Bool),
      (∀ a, imagination a ∧ understanding a) ∧
      ¬ ∀ a b, proportion a = proportion b := by
  refine ⟨fun _ => True, fun _ => True, fun a => a,
    fun _ => ⟨True.intro, True.intro⟩, ?_⟩
  intro same
  exact Bool.noConfusion (same false true)

/- §§20–22 and 38.  Exemplary validity is an ought, not a prediction of
   actual assent.  This is already visible in the general §§6–9 model. -/
theorem idealNormIsNotPrediction :
    ∃ t : Taste Bool Unit Unit,
      Common t ∧ Exemplary t () ∧ ¬ t.actual false () true := by
  obtain ⟨t, common, _, _, ought, dissent⟩ := disinterestAndDissent
  exact ⟨t, common, ought, dissent⟩

/- §9, pp. 30–31.  Kant says that the relation of the faculties is known
   aesthetically through its effect on the mind.  The bare fact that there is
   such an effect does not make that effect a faithful code for the relation. -/
theorem feltEffectMayUnderdetermineRelation :
    ∃ (relation effect : Bool → Bool),
      relation false ≠ relation true ∧ effect false = effect true := by
  exact ⟨fun a => a, fun _ => false, Bool.noConfusion, rfl⟩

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

/- A45–46。每一情形可从两个位置观察。第一坐标表示降雨，第二坐标只
   标记对感性之外某断言的两种答复。两答复被允许并存是反模型的补设。
   对象自身有两个可观察部分或两种实际属性，均非此模型所断言。 -/
def shower (w : Bool × Bool) (position : Bool) : Bool × Bool :=
  (w.1,w.1 && position)

theorem rainbow (detail : (Bool → Bool × Bool) → Nat) :
    (∀ p, (shower (true,false) p).1 = true) ∧
    (shower (true,false) true).2 ≠ (shower (true,false) false).2 ∧
    ¬ OnEvidence shower (fun w => w.2 = true) ∧
    ¬ OnEvidence (fun w => detail (shower w)) (fun w => w.2 = true) := by
  have gap : ¬ OnEvidence shower (fun w => w.2 = true) :=
    fun h => Bool.noConfusion (h (true,true) (true,false) rfl rfl)
  exact ⟨fun _ => rfl,Bool.noConfusion,gap,clarificationLimit gap detail⟩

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
   是强化。反例同时保留一个有内容的共同性质和一项不被保留的性质。 -/
def Transfers {X : Type} (constructible target : X → Prop) :=
  ∀ p : X → Prop, (∀ x, constructible x → p x) → ∀ x, target x → p x

theorem transferCriterion {X : Type} (constructible target : X → Prop) :
    Transfers constructible target ↔ ∀ x, target x → constructible x :=
  ⟨fun h => h constructible (fun _ a => a),
   fun sub _ law x hx => law x (sub x hx)⟩

theorem sharedLawLimit :
    ∃ c t p : Bool × Bool → Prop,
      (∃ x, c x ∧ t x) ∧ (∃ x, ¬ p x) ∧
      (∀ x, c x → p x) ∧ (∀ x, t x → p x) ∧ ¬ Transfers c t := by
  let c := fun x : Bool × Bool => x.1 = true ∧ x.2 = true
  let t := fun x : Bool × Bool => x.1 = true
  refine ⟨c,t,t,⟨(true,true),⟨rfl,rfl⟩,rfl⟩,⟨(false,false),Bool.noConfusion⟩,
    fun _ h => h.1,fun _ h => h,?_⟩
  intro h
  exact Bool.noConfusion (((transferCriterion c t).mp h (true,false) rfl).2)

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

theorem mismatch :
    ∃ (g t : Bool → Prop), (∃ i, g i) ∧ (∃ c, t c) ∧ ¬ Pairing g t Eq := by
  refine ⟨fun i => i = true,fun c => c = false,⟨true,rfl⟩,⟨false,rfl⟩,?_⟩
  intro ⟨i,c,hi,hc,e⟩
  exact Bool.noConfusion (hi.symm.trans (e.trans hc))

/- A52–55。一般性对对象替换不变；这里以对心理情形替换不变只检验
   纯粹性的一项后果。未从不变性倒推出原则的先天来源。 -/
def IgnoresObjects (p : Bool → Bool → Prop) := ∀ x y s, p x s → p y s
def IgnoresStates (p : Bool → Bool → Prop) := ∀ x s t, p x s → p x t

theorem appliedGeneral :
    (∃ p, IgnoresObjects p ∧ ¬ IgnoresStates p) ∧
    (∃ q, IgnoresStates q ∧ ¬ IgnoresObjects q) := by
  exact ⟨⟨fun _ s => s = true,fun _ _ _ h => h,
    fun all => Bool.noConfusion (all true true false rfl)⟩,
    ⟨fun x _ => x = true,fun _ _ _ h => h,
    fun all => Bool.noConfusion (all true false true rfl)⟩⟩

/- A55–57。抽象掉来源的一般逻辑，只能认识沿其保留内容不变的断言。
   示例把同一逻辑形式配上两种来源。能先天地证明的个别几何判断与
   说明其何以可先天地用于经验对象，是不同层次的任务。 -/
theorem originInvisible :
    ¬ OnEvidence (fun w : Bool × Bool => w.1) (fun w => w.2 = true) :=
  fun h => Bool.noConfusion (h (true,true) (true,false) rfl rfl)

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

/- 第一个坐标表示形式合规，第二个表示与本对象相合。形式合规为
   真理必要条件，是本例采用的前提；只要求充分还容许永不通过的空检验。 -/
def agrees (w : Bool × Bool) := w.1 = true ∧ w.2 = true

theorem negativeTouchstone :
    (∀ w, w.1 ≠ true → ¬ agrees w) ∧
    (∃ w, w.1 = true ∧ ¬ agrees w) ∧
    ¬ FormCriterion Prod.fst agrees ∧
    (∀ test : Bool → Prop, (∀ w, test w.1 → agrees w) → ∀ f, ¬ test f) := by
  refine ⟨fun _ fail h => fail h.1,⟨(true,false),rfl,fun h => Bool.noConfusion h.2⟩,
    ?_,?_⟩
  · intro criterion
    exact Bool.noConfusion (((formCriterionIff Prod.fst agrees).mp criterion
      (true,true) (true,false) rfl ⟨rfl,rfl⟩).2)
  · intro test sound f passes
    exact Bool.noConfusion (sound (f,false) passes).2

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

theorem fullSlotsMayMiss :
    ∃ (table : Bool → Option Bool) (placed : Option Bool → Bool → Prop),
      (∀ k, placed (table k) k) ∧
      (∀ k x y, placed x k → placed y k → x = y) ∧
      ∃ x, ¬ ∃ k, table k = x :=
  ⟨some,fun x k => x = some k,fun _ => rfl,fun _ _ _ h g => h.trans g.symm,
   none,fun ⟨_,e⟩ => Option.noConfusion e⟩

/- 1781 初印 A68 与 1787 再版 B93 都先印 veränderlich 后印 Theilbaren。
   学院版 AA IV 58–59 和 III 85–86 均作 theilbar。
   同词传递见 mediatedPredication。换词须有补充根据，见 changeabilityGap。 -/
theorem mediatedPredication {X : Type} {metal body predicate : X → Prop}
    (lower : ∀ x, metal x → body x) (higher : ∀ x, body x → predicate x) :
    ∀ x, metal x → predicate x :=
  fun x hx => higher x (lower x hx)

theorem changeabilityGap :
    ∃ metal body changeable divisible : Bool → Prop,
      (∃ x, metal x) ∧ (∀ x, metal x → body x) ∧
      (∀ x, body x → changeable x) ∧ (∀ x, metal x → changeable x) ∧
      ¬ (∀ x, metal x → divisible x) := by
  let p := fun x : Bool => x = true
  let q := fun _ : Bool => True
  have lo : ∀ x, p x → p x := fun _ h => h
  have hi : ∀ x, p x → q x := fun _ _ => True.intro
  exact ⟨p,p,q,fun x => x = false,⟨true,rfl⟩,lo,hi,mediatedPredication lo hi,
    fun all => Bool.noConfusion (all true rfl)⟩

/- A70–71。仅就无例外地应用谓词建模。把单称处理成只在等于 a 的
   情况下作全称消去，是模拟推理位置，不赋予康德所谓单称一个量域。 -/
theorem singularUse {X : Type} (a : X) (p : X → Prop) :
    (∀ x, x = a → p x) ↔ p a :=
  ⟨fun h => h a rfl,fun h _ e => e.symm ▸ h⟩

theorem singularSize :
    (∀ x : Nat, x = 0 → x = 0) ∧ ¬ (∀ x : Nat, x = 0) :=
  ⟨(singularUse 0 (fun x : Nat => x = 0)).mpr rfl,fun h => Nat.noConfusion (h 1)⟩

/- A72–73。两处 nicht sterblich 在此转录中同形。按说明区别否定
   与肯定一个否定谓词。以排除初段的数例检验：余域仍无界，正面
   谓词可在余域内一真一假。后者不能仅从无限性推出。 -/
theorem exclusionLimit (cut : Nat) :
    (∀ n, ∃ k, n < k ∧ cut < k) ∧
    ∃ p : Nat → Prop, (∃ i, cut < i ∧ p i) ∧ (∃ j, cut < j ∧ ¬ p j) := by
  refine ⟨fun n => ⟨n+cut+1,Nat.lt_succ_of_le (Nat.le_add_right n cut),
    Nat.lt_succ_of_le (Nat.le_add_left cut n)⟩, fun x => x = cut+1,
    ⟨cut+1,Nat.lt_succ_self cut,rfl⟩,cut+2, Nat.lt_trans (Nat.lt_succ_self cut)
      (Nat.lt_succ_self (cut+1)),Nat.succ_ne_self _⟩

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

/- A74–76。把三个模态当作对同一判断采取的不同态度。问题式只许
   暂取命题，故取为无实质承诺；实然与必然各加不同的认可条件。
   这里不把逻辑上可暂取误读为对象可能，也不由实然推必然。 -/
inductive Force where
  | entertain | assert | require

def commitment {W : Type} (here : W) (p : W → Prop) : Force → Prop
  | .entertain => True
  | .assert => p here
  | .require => ∀ w, p w

theorem forceChanges {W : Type} {here other : W} {p : W → Prop}
    (actual : p here) (fails : ¬ p other) :
    commitment other p .entertain ∧ ¬ commitment other p .assert ∧
    commitment here p .assert ∧ ¬ commitment here p .require :=
  ⟨True.intro,fails,actual,fun h => fails (h other)⟩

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

/- A79–80。既有 category 逐行配位。构造左右逆只核表内无重漏。
   另一个配位在关系一栏内对换两格，仍有左右逆。两表的行数
   和分组不能单独确立知性以同一机能统一判断及直观综合。 -/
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

def permuteRelation : Category → Category
  | .causality => .community
  | .community => .causality
  | c => c

theorem matchingGap :
    Mirrors category rowOf ∧
    Mirrors (fun f => permuteRelation (category f)) (fun c => rowOf (permuteRelation c)) ∧
    permuteRelation (category .hypothetical) ≠ category .hypothetical := by
  exact ⟨tableCheck,⟨by intro f; cases f <;> rfl,by intro c; cases c <;> rfl⟩,
    fun e => Category.noConfusion e⟩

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

/- A84–86。按法权比拟区分已持有与有权使用。以任意长的共有来历
   为条件，构造在未示的应用上意见相反的规则。只检验来历怎样不能
   唯一决定授权；康德肯定感觉可为契机，并不否认经验概念有经验凭据。 -/
def Supports (n : Nat) (scope : Nat → Prop) := ∀ i, i ≤ n → scope i

theorem possessionLimit (n : Nat) :
    ∃ a b : Nat → Prop, Supports n a ∧ Supports n b ∧
      (∀ i, i ≤ n → (a i ↔ b i)) ∧ (∀ i, a i) ∧ ¬ (∀ i, b i) := by
  let b := fun i => i ≤ n
  exact ⟨fun _ => True,b,fun _ _ => True.intro,fun _ h => h,
    fun _ h => ⟨fun _ => h,fun _ => True.intro⟩,
    fun _ => True.intro,fun hb => Nat.not_succ_le_self n (hb (n+1))⟩

/- A87–88。唯一可用的证明路径与是否非证明不可是两个问题。
   示例以一种合法路径为真，避免靠空路集取得“唯一”。 -/
theorem soleRouteIsNotDemand :
    ∃ (legal : Bool → Prop) (required : Bool → Prop),
      (∃ k, legal k) ∧ (∀ k, legal k → k = true) ∧
      required true ∧ ¬ required false :=
  ⟨fun k => k = true,fun task => task = true,⟨true,rfl⟩,
    fun _ h => h,rfl,Bool.noConfusion⟩

/- A89–91。只检验把现有描述当作充分根据的规则。先行描述相同而
   后项相反时，只看先行描述的规则无法决定后项。容许加入新条件
   后可以恢复规则；故不能从此推出绝无因果综合。 -/
def prediction (x : Bool × Bool) := x.2 = true

theorem narrowCause :
    ¬ FormCriterion Prod.fst prediction ∧
    FormCriterion id prediction :=
  ⟨fun h => originInvisible ((formCriterionIff Prod.fst prediction).mp h),
    ⟨prediction,fun _ => Iff.rfl⟩⟩

/- 两条延展同意此前的全部场合。后一情形在一个未察场合失效，
   不把实际序列的重复直接解释为每个容许情形中的严格规则。 -/
theorem regularityGap (n : Nat) :
    ∃ success : Bool → Nat → Prop,
      (∀ w i, i ≤ n → success w i) ∧ (∀ i, success true i) ∧
      ¬ Necessary (fun w => ∀ i, success w i) := by
  refine ⟨fun w i => w = true ∨ i ≤ n,fun _ _ hi => Or.inr hi,
    fun _ => Or.inl rfl,?_⟩
  intro strict
  exact (strict false (n+1)).elim Bool.noConfusion (Nat.not_succ_le_self n)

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

/- 旧 Trial.determinationGap 在不同经验间换概念。此处更强，
   对每项都可用同一机能，但每项尚可改走另一条路。假言机能只用作
   事件判断的例子；不要求每个经验判断均为假言。 -/
theorem uniformOptionGap :
    ∃ (events : Bool → Prop) (route : Bool → Function → Prop),
      (∃ x, events x) ∧
      (∀ x, events x → route x .hypothetical) ∧
      (∀ x f, route x f → ∃ c, category f = c) ∧
      ¬ Indispensable events route (fun f => category f = .causality) := by
  refine ⟨fun _ => True,fun _ f => f = .hypothetical ∨ f = .categorical,
    ⟨true,True.intro⟩,fun _ _ => Or.inl rfl,fun _ f _ => ⟨category f,rfl⟩,?_⟩
  intro h
  exact Category.noConfusion (h true True.intro .categorical (Or.inr rfl))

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

/- A94–95。把综观、综合、统一作为三个不同条件。删去任一均可保留
   其余两个，这是逻辑独立性检验，不是三种能力实际上可分离的论断。 -/
inductive Source where
  | sense | imagination | apperception
  deriving DecidableEq

theorem threeConditions (s : Source) :
    ∃ realized : Source → Prop, (∀ t, t ≠ s → realized t) ∧ ¬ (∀ t, realized t) :=
  ⟨fun t => t ≠ s,fun _ ne => ne,fun all => all s rfl⟩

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

theorem elementsNotEnough :
    ∃ p q : Bool → Prop, (∃ i, p i) ∧ (∃ j, q j) ∧ ¬ ∃ k, p k ∧ q k :=
  ⟨fun i => i = true,fun j => j = false,⟨true,rfl⟩,⟨false,rfl⟩,
    fun ⟨_,a,b⟩ => Bool.noConfusion (a.symm.trans b)⟩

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

/- A100–102。朱砂的反例保留“红”这个线索。若要由线索确定“重”，
   则同一线索下的变化会阻止这种再生。增添情境却可能恢复规律。
   这是对完备预测的检验，经验联想本身可以更弱。 -/
theorem cinnabar {X K : Type} {cue : X → K} {heavy : X → Prop}
    {a b : X} (same : cue a = cue b) (yes : heavy a) (no : ¬ heavy b) :
    ¬ FormCriterion cue heavy ∧ FormCriterion (fun x => (cue x,x)) heavy := by
  constructor
  · intro test
    exact no ((formCriterionIff cue heavy).mp test a b same yes)
  · exact ⟨fun pair => heavy pair.2,fun _ => Iff.rfl⟩

/- A102。若一段在当前成立要求每一步可取回先前各项，则丢失任一
   旧项足以破坏完整性。反向逐项给出必要条件，未承诺已认出旧项。 -/
def Recalled (back : Nat → Nat → Prop) (n : Nat) :=
  ∀ i, i < n → back n i

theorem lostPart {back : Nat → Nat → Prop} {i n : Nat}
    (earlier : i < n) (forgot : ¬ back n i) : ¬ Recalled back n :=
  fun whole => forgot (whole i earlier)

/- A103–104。让全部旧项在当前再现，当前的意识却只伴随当前项。
   该模型缺少把再现者认作早先那一项的条件。保留原 Stream 和
   temporal 框架，便于检查旧 Threefold 里究竟哪一步承担了统一。 -/
def isolated : Stream Nat Nat where
  sense := recordOfPast.sense
  item := id
  received := fun _ => True.intro
  accompanies := fun s i => s = i

theorem repetitionNotRecognition :
    (∀ n, Recalled (fun j i => i < j) n) ∧
    (∀ n, isolated.accompanies n n) ∧
    ¬ Unified isolated 1 ∧ ¬ Nonempty (Threefold isolated) := by
  have no : ¬ Unified isolated 1 := by
    intro ⟨s,h⟩
    exact Nat.zero_ne_one ((h 0 (Nat.zero_le _)).symm.trans (h 1 (Nat.le_refl _)))
  exact ⟨fun _ _ h => h,fun _ => rfl,no,fun ⟨a⟩ => no (unityA a 1)⟩

/- A104–106。对象 = X 在此不是另一个可观察标记。三角形例只要求
   构造规律可反复展示。把满足同一规律误作所有具体图形数值同一，
   甚至在前面的关联模型中也不成立。 -/
def drawing (d : Bool × Corner) (l : Corner) := joins d.2 l

theorem recurringRule :
    (∀ tag : Bool, ThreeSides (fun p l => drawing (tag,p) l)) ∧
    ∃ x y, x ≠ y ∧ ∀ l, drawing x l ↔ drawing y l :=
  ⟨fun _ => triangularIncidence.2.2,
   (true,.a),(false,.a),fun e => Bool.noConfusion (congrArg Prod.fst e),
   fun _ => Iff.rfl⟩

/- A106–110。旧 unityA 的同一意识可以随截点而换。以下 Threefold
   对每个截点都合格，却没有一个编号贯穿无穷多个截点。把“全部”
   改成一个无界流中的全部项，是检验量词的加强读法。 -/
def Together {R S : Type} (t : Stream R S) :=
  ∃ s, ∀ i, t.accompanies s i

def growing : Stream Nat Nat where
  sense := recordOfPast.sense
  item := id
  received := fun _ => True.intro
  accompanies := fun s i => i ≤ s

def finiteRecovery : Threefold growing where
  act := id
  reproduces := fun j i => i < j
  recognized := fun j i => i < j
  apprehend := fun i _ => Nat.le_refl i
  retain := fun _ _ lt _ _ => lt
  identify := fun _ _ _ replay => replay
  oneAct := fun _ _ h => Nat.le_of_lt h

theorem finiteUnityGap : (∀ n, Unified growing n) ∧ ¬ Together growing :=
  ⟨unityA finiteRecovery,fun ⟨s,all⟩ => Nat.not_succ_le_self s (all (s+1))⟩

/- 允许不同综合行动作为不同见证，只要求它们的归属在重叠片段上
   可回收到一个共同主体。这里给出弱于“所有行动相等”的充足条件。 -/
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
   同一主体标签本身没有排除相同线索而后项相反。 -/
def AffinityTest {X K : Type} (cue : X → K) (outcome : X → Prop) :=
  FormCriterion cue outcome

theorem ownerNotRule :
    Together recordOfPast ∧ ¬ AffinityTest (fun _ : Nat => ()) (fun n => n = 0) := by
  refine ⟨⟨(),fun _ => True.intro⟩,?_⟩
  intro fit
  exact Nat.one_ne_zero ((formCriterionIff _ _).mp fit 0 1 rfl rfl)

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

/- A101–102 与 A118、121、123。前文称再生的综合有先验作用，
   后文限定再生依经验条件。以下试分先天可联合性与实际唤回。
   若抹掉这一区别，两项断言在同一用法下冲突。这个读法有待文本辩护。 -/
theorem capacityAndExercise :
    (∃ prior exercise : Bool → Prop, (∀ w, prior w) ∧
      (∀ w, exercise w → prior w) ∧ exercise true ∧ ¬ exercise false) ∧
    ¬ (∃ p : Bool → Prop, (∀ w, p w) ∧ ¬ p false) :=
  ⟨⟨fun _ => True,fun w => w = true,fun _ => True.intro,
    fun _ _ => True.intro,rfl,Bool.noConfusion⟩,fun ⟨_,yes,no⟩ => no (yes false)⟩

/- A119–124。从知觉起步。若一次再生容许随意后继，在两个候选不同的
   情况下就没有确定选择。规则可容许多个后继；这里“唯一”是强化，
   原文只要求有差别的联结。 -/
theorem indiscriminate {X : Type} {a b : X} (different : a ≠ b)
    (next : X → X → Prop) (all : ∀ x y, next x y) :
    ¬ (∀ x y z, next x y → next x z → y = z) ∧
    ¬ (∃ x y z, next x y ∧ ¬ next x z) :=
  ⟨fun single => different (single a a b (all a a) (all a b)),
    fun ⟨x,_,z,_,no⟩ => no (all x z)⟩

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

/- A125–128。共同的形式法则只要求同一输入有同一输出。两个经验规则
   都满足它却给出相反预测。这里以单值性举例，不把它说成全部自然法则。 -/
def SingleValued (r : Bool → Bool → Prop) :=
  ∀ x y z, r x y → r x z → y = z

theorem lawsLeaveMatter :
    ∃ r s : Bool → Bool → Prop,
      SingleValued r ∧ SingleValued s ∧
      (∀ x, ∃ y, r x y) ∧ (∀ x, ∃ y, s x y) ∧
      (∀ x y, r x y → ¬ s x y) := by
  refine ⟨fun x y => y = x,fun x y => y = !x,
    fun _ _ _ h g => h.trans g.symm,fun _ _ _ h g => h.trans g.symm,
    fun x => ⟨x,rfl⟩,fun x => ⟨!x,rfl⟩,?_⟩
  intro x y a b
  have e := a.symm.trans b
  cases x <;> exact Bool.noConfusion e

/- A128–130 的总结。要推出“唯一可能”，须排尽所有来源，并且说明
   仅从主体取来的东西没有根据决定独立对象。把这两点留作前提；
   对显象的积极证明仍须机能关联、统一性与不可替代性等前件。 -/
theorem soleGround {inItself external internal appearance independent valid : Prop}
    (domain : inItself ∨ appearance) (sources : inItself → external ∨ internal)
    (received : external → ¬ independent) (unbridged : inItself → internal → ¬ valid)
    (apriori : independent) (effective : valid) : appearance := by
  rcases domain with own | a
  · rcases sources own with o | s
    · exact False.elim (received o apriori)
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

/- 第 72、79–82、167–168 页。旧结构允许同一组根据配上不同的
效力函数。这个反例检验重建是否已足以反推 Factum。它没有主张康德
承认一个以形式独自立法却无法则的自由意志。 -/
def sameForm (valid : Unit → Bool → Prop) : Account Unit Bool Ground where
  rule := ⟨valid,pureLaw.determines,pureLaw.determinate,fun h => Ground.noConfusion h⟩
  legislates := fun x => x = .form
  kind := id
  realizes := fun g => ⟨fun h => ⟨g,h,rfl⟩,fun ⟨x,h,e⟩ => (show x = g from e) ▸ h⟩
  appears := fun x => x = .matter
  antecedent := fun x => x = .matter
  natural := fun _ h => h

theorem reverseNeedsMore :
    ∃ c : Account Unit Bool Ground,
      RationalForm c ∧ SensibleMatter c ∧ Free c ∧ FormAlone c.rule.determines ∧
      (∃ x, ByReason c x) ∧ ¬ Universal c.rule.valid := by
  let c := sameForm (fun _ i => i = true)
  have free : Free c := fun _ h e => Ground.noConfusion (h.symm.trans e)
  have s : SensibleMatter c := fun _ _ m => m
  exact ⟨c,fun x h _ => free x h,s,free,fromFreedom c s free,
    ⟨.form,rfl,rfl,Ground.noConfusion⟩,fun u => Bool.noConfusion (u () false)⟩

/- 第 74–76、78–79 页。原型给出所求的形式，摹本还要保留自然机制。
以每个成员在同一自然进程中的行为均合式表达摹本。将足够的物理能力
落实为同一进程内可合并的实现条件是补设，不能从各人分别可行取得。
这里不把合式的秩序等同于德福配称的最高善。 -/
def Copy (nature : W → Prop) (fits : A → W → Prop) :=
  ∃ w, nature w ∧ ∀ a, fits a w

theorem separatePowers :
    ∃ (nature : Bool → Prop) (fits : Bool → Bool → Prop),
      (∀ a, ∃ w, nature w ∧ fits a w) ∧ ¬ Copy nature fits := by
  have h := Precepts.milan true false Bool.noConfusion
  exact ⟨fun _ => True,fun a w => w = a,fun a => ⟨a,True.intro,rfl⟩,
    fun ⟨w,_,all⟩ => h.2.1 ⟨w,all⟩⟩

/- 第 75 页。「算作证据」和「被视为有意说假话」的冲突指同一证言
在同一制度中的地位。若准则普遍化后人人都这样看待该类陈述，便无从
保留其证据功能。知悉意图并非单凭说谎实情就能推出。 -/
theorem testimony (evidence seenFalse : X → Prop)
    (incompatible : ∀ x, evidence x → ¬ seenFalse x)
    (publicRule : ∀ x, seenFalse x) : ¬ ∃ x, evidence x :=
  fun ⟨x,h⟩ => incompatible x h (publicRule x)

theorem concealedIntention :
    ∃ evidence seenFalse intendedFalse : Bool → Prop,
      (∀ x, evidence x → ¬ seenFalse x) ∧ (∀ x, intendedFalse x) ∧
      (∃ x, evidence x) ∧ ¬ (∀ x, seenFalse x) := by
  let e : Bool → Prop := fun b => b = true
  let s : Bool → Prop := fun b => b = false
  have sep : ∀ x, e x → ¬ s x := fun _ h k => Bool.noConfusion (h.symm.trans k)
  exact ⟨e,s,fun _ => True,sep,fun _ => True.intro,⟨true,rfl⟩,
    fun h => testimony e s sep h ⟨true,rfl⟩⟩

/- 第 76 页的持存秩序例，第 123 页再现。取同一类秩序中获准和发生
两种谓词。令普遍许可与实际从未行使并存，检验从许可到瓦解的缺口。
这不处理为何能意愿的自然还必须经得起人人行使该许可的反事实检验。 -/
theorem permissionAndPermanence :
    ∃ permit exercise : Nat → Prop, (∀ i, permit i) ∧
      (∀ i, exercise i → permit i) ∧ (∀ n, ∀ i, i ≤ n → ¬ exercise i) :=
  ⟨fun _ => True,fun _ => False,fun _ => True.intro,fun _ _ => True.intro,
    fun _ _ _ h => h⟩

/- 第 77–81 页。即使没有一次严格遵行，只凭对法则效力的承认也仍可
推出前述规定。把执行结果同形式分开，补设两种物理条件相反的情形。
缺少完全合律的例子，同缺少客观约束内容，分别用不同的谓词表示。 -/
theorem noPerfectExample :
    ∃ (c : Account Unit Bool Ground) (obey success : Bool → Prop),
      Universal c.rule.valid ∧ (∀ i, ¬ obey i) ∧ (∃ x, ByReason c x) ∧
      ¬ KrV.Settled (fun i j => c.rule.valid () i ↔ c.rule.valid () j) success := by
  let c := sameForm (fun _ _ => True)
  have law : Universal c.rule.valid := fun _ _ => True.intro
  have r : RationalForm c := fun _ h _ e => Ground.noConfusion (h.symm.trans e)
  refine ⟨c,fun _ => False,fun i => i = true,law,fun _ h => h,
    (positiveDetermination c r law).2.1,?_⟩
  exact KrV.separates (u := true) (v := false) Iff.rfl rfl Bool.noConfusion

/- 第 73、80–85 页。以第一批判的同一段经验记录为两种立法解释的
共同背景，给出任意深度的回溯及一个有定序的事件。只凭此记录仍不足以
断言自由。加入法则内容后，筛选出的非空范围中每一种解释都能指出
积极的立法根据。筛选并不解释理性事实，或证明无条件者存在于系列中。 -/
theorem historyAndLaw (m : Nat) :
    let c := fun b => casesOfWill b False
    KrV.ObjectiveOrder KrV.earlierState m ∧
    (∀ d, ∃ j, KrV.Steps (KrV.Prior KrV.earlierState) m d j) ∧
    ¬ Warrant c (fun _ => True) ∧
    (∃ w, WithLaw c (fun _ => True) w) ∧
    (∀ w, WithLaw c (fun _ => True) w → ∃ x, ByReason (c w) x) := by
  intro c
  refine ⟨KrV.chronologyModel.2.1 m,KrV.chronologyModel.2.2 m,
    sameHistory.2.2.1,sameHistory.2.2.2.1,?_⟩
  intro w h
  have r : RationalForm (c w) := by
    intro x _ f a
    change x = .form at f
    rcases a with e | impossible
    · exact Ground.noConfusion (f.symm.trans e)
    · exact impossible
  exact (positiveDetermination (c w) r h.2).2.1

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

/- 第一章 II，第 88–94 页。康德把由重复所得的期待与一切可能经验的
条件区分开。第一批判的图式给出每次事件都有必要的在先关系。以下在
同一回溯记录中只变动哪一个在先状态承担该关系，绝不变动事件次序。
序号越大所指越早。不同的解释为重建者所构造。 -/
def withLag (gap : Nat → Nat) : KrV.Schema KrV.history where
  order := fun _ a b => b < a
  requiresBefore := fun a b => a = b + gap b + 1
  schematize := fun n _ _ =>
    ⟨n + gap n + 1,Nat.lt_succ_of_le (Nat.le_add_right n (gap n)),rfl⟩
  fixedOrder := by
    intro a b e _ rev
    change a = b + gap b + 1 at e
    change a < b at rev
    exact Nat.lt_asymm (e.symm ▸ Nat.lt_succ_of_le (Nat.le_add_right b (gap b))) rev

theorem necessityLeavesCauseOpen (n : Nat) :
    ∃ k : Bool → KrV.Schema KrV.history,
      (∀ b i, KrV.ObjectiveOrder (k b) i) ∧
      (∀ a i j, (k true).order j a i ↔ (k false).order j a i) ∧
      (∀ i, i < n → ∀ a, (k true).requiresBefore a i ↔ (k false).requiresBefore a i) ∧
      ¬ (∃ a, ∀ b, (k b).requiresBefore a n) := by
  let g : Bool → Nat → Nat := fun b i => if i < n then 0 else if b then 0 else 1
  let k : Bool → KrV.Schema KrV.history := fun b => withLag (g b)
  refine ⟨k,fun b i => KrV.secondAnalogy (k b) (KrV.chronologyModel.1 i),
    fun _ _ _ => Iff.rfl,?_,?_⟩
  · intro i hi a
    change (a = i + g true i + 1) ↔ (a = i + g false i + 1)
    have eq : g true i = g false i := (if_pos hi).trans (if_pos hi).symm
    rw [eq]
  · intro ⟨a,h⟩
    have eq : n + g true n + 1 = n + g false n + 1 := (h true).symm.trans (h false)
    have z : g true n = 0 := if_neg (Nat.lt_irrefl n)
    have o : g false n = 1 := if_neg (Nat.lt_irrefl n)
    rw [z,o] at eq
    exact Nat.ne_of_lt (Nat.lt_succ_self (n+1)) eq

/- 第 98–100 页。对其余范畴，取法则对纯粹意志的直接规定这一条
路径。必须证明所加的每一项与这一决定根据不可分。另一路由对象的
必要条件而来，已在 Reading.throughObject 处理。 -/
def BoundToLaw (c : W → Account A I X) (allowed : W → Prop)
    (useOf : KrV.Category → W → Prop) (cat : KrV.Category) :=
  ∀ w, allowed w → (∃ x, ByReason (c w) x) → useOf cat w

theorem restrictedExtension (c : W → Account A I X) (allowed : W → Prop)
    (r : ∀ w, allowed w → RationalForm (c w))
    (binding : ∃ w, WithLaw c allowed w)
    (useOf : KrV.Category → W → Prop) (cat : KrV.Category)
    (inseparable : BoundToLaw c allowed useOf cat)
    (alternative : ∃ w, allowed w ∧ ¬ useOf cat w) :
    (∃ w, allowed w ∧ useOf cat w) ∧
    KrV.Faith (∀ w, WithLaw c allowed w → useOf cat w) (∀ w, allowed w → useOf cat w) := by
  let p : Project W := ⟨WithLaw c allowed,allowed,binding,fun _ h => h.1⟩
  have need : Need p (useOf cat) := fun w h =>
    inseparable w h.1 (positiveDetermination (c w) (r w h.1) h.2).2.1
  exact ⟨primacy need,practicalFaith need alternative⟩

/- 对于只是偶然伴随的一项，即使它与形式立法在一例中同时出现，
对照另一例仍可驳回推广。这里未对某一范畴本身作否定判定。 -/
theorem oneUseIsInsufficient (cat : KrV.Category) :
    ∃ (c : Bool → Account Unit Bool Ground) (q : KrV.Category → Bool → Prop),
      (∀ w, WithLaw c (fun _ => True) w) ∧ (∀ w, ∃ x, ByReason (c w) x) ∧
      q cat true ∧ ¬ BoundToLaw c (fun _ => True) q cat := by
  let c := fun _ : Bool => sameForm (fun _ _ => True)
  have all : ∀ w, ∃ x, ByReason (c w) x :=
    fun _ => ⟨.form,rfl,rfl,Ground.noConfusion⟩
  exact ⟨c,fun _ w => w = true,fun _ => ⟨True.intro,fun _ _ => True.intro⟩,
    all,rfl,fun h => Bool.noConfusion (h false True.intro (all false))⟩

end PhilosophyLean.KantCritiques.KpV.Deduction

namespace PhilosophyLean.KantCritiques.KpV.PracticalObject

variable {A I X W : Type}

/- 第二章，第 100–101 页。此处只考察「若有能力，是否准许意愿这项
行动」。以有一种指向该对象而可意愿的行动作简化判准。把物理可行性
再加进去，所得是更强的要求，不是已经促成对象的事实。 -/
def MayWill (aim : X → W → Prop) (permitted : X → Prop) (o : W) :=
  ∃ x, aim x o ∧ permitted x

def CanExecute (aim : X → W → Prop) (permitted able : X → Prop) (o : W) :=
  ∃ x, aim x o ∧ permitted x ∧ able x

theorem executionDependsOnPower (aim : X → W → Prop) (permitted : X → Prop)
    {o : W} (h : MayWill aim permitted o) :
    (∀ able, CanExecute aim permitted able o → MayWill aim permitted o) ∧
    (∃ power : Bool → X → Prop,
      CanExecute aim permitted (power true) o ∧ ¬ CanExecute aim permitted (power false) o) := by
  obtain ⟨x,target,may⟩ := h
  exact ⟨fun _ ⟨y,a,p,_⟩ => ⟨y,a,p⟩,
    ⟨fun b _ => b = true,⟨x,target,may,rfl⟩,fun ⟨_,_,_,e⟩ => Bool.noConfusion e⟩⟩

/- 第 101–103 页，手段可以更换。即使对于任何一种欲求都有相应的
适当手段，由此仍不产生不依欲求的同一手段。反例只排除这个推断，
不能据此说任何两种欲求的手段都不相同。 -/
theorem differentEnds :
    ∃ serves : Bool → Bool → Prop,
      (∀ wish, ∃ means, serves means wish) ∧
      (∀ means, ∃ wish, serves means wish) ∧ ¬ (∃ means, ∀ wish, serves means wish) := by
  let h := Precepts.milan true false Bool.noConfusion
  exact ⟨fun means wish => means = wish,h.1,fun m => ⟨m,rfl⟩,h.2.1⟩

/- 第 103–105 页，sub ratione boni 脚注。两种简单依赖模型各以一项
为起点，另一项随之而定，日常记录都呈现同真同假。重建另加一次
设想的变动，单改欲求，看看「认为善」是否随动。这不是康德的实验。 -/
def Approves (desireFirst : Bool) (prior desired : Bool) : Bool :=
  if desireFirst then desired else prior

def Report (desireFirst : Bool) (prior : Bool) :=
  (prior, Approves desireFirst prior prior)

theorem agreementDoesNotOrderGrounds :
    (∀ b, Report true b = Report false b) ∧
    ¬ KrV.Settled (fun u v => ∀ b, Report u b = Report v b)
      (fun u => Approves u false true = true) := by
  have agree : ∀ b, Report true b = Report false b := fun _ => rfl
  exact ⟨agree,KrV.separates (u := true) (v := false) agree rfl Bool.noConfusion⟩

/- 第 105–108、157 页。疼痛损及处境，不能单独决定人格的道德评价。
以同一行动判准配上两种感受，另让痛感相同的两个情形有不同的行为。
以合律来比较行为只取这一层，非将手术的有用直接算作道德价值。 -/
theorem painAndConduct :
    ∃ (pain conforms : Bool × Bool → Prop),
      (∃ x, pain x ∧ conforms x) ∧
      ¬ KrV.Settled (fun u v => pain u ↔ pain v) conforms ∧
      ¬ KrV.Settled (fun u v => conforms u ↔ conforms v) pain := by
  let p : Bool × Bool → Prop := fun x => x.1 = true
  let c : Bool × Bool → Prop := fun x => x.2 = true
  refine ⟨p,c,⟨(true,true),rfl,rfl⟩,?_,?_⟩
  · exact KrV.separates (u := (true,true)) (v := (true,false)) Iff.rfl rfl Bool.noConfusion
  · exact KrV.separates (u := (true,true)) (v := (false,true)) Iff.rfl rfl Bool.noConfusion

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

/- 第 114–118 页。对象的诸种实践规定回到同一立法根据。给定一个纯粹
意志、每个待判断行动所据的准则和不同的判断方式。以同一根据的
不同关系来读 modi，须由 applies 把各项规定接回同一立法者。
尚未从这一条件生成自由范畴表。 -/
def UsesGround {M : Type} (c : Preface.Account A I X)
    (applies : M → X → Prop) :=
  ∀ m x, applies m x → c.legislates x

theorem modesOfOneCausality {M : Type} (c : Preface.Account A I X)
    (r : Preface.RationalForm c) (law : Universal c.rule.valid)
    (applies : M → X → Prop) (uses : UsesGround c applies) :
    (∀ m x, applies m x → Deduction.ByReason c x) ∧
    ¬ (∃ m x, applies m x ∧ c.antecedent x) := by
  have all := (Deduction.positiveDetermination c r law).2.2
  exact ⟨fun m x h => all x (uses m x h),
    fun ⟨m,x,h,a⟩ => (all x (uses m x h)).2.2 (c.natural x a)⟩

/- 第 117–119 页。只就决定问题检验模态栏。固定同一行动和全部
自然资料，两种不同的规范要求可以给它不同的判词。后者由哪个法则
确定，不能由列出「义务／违反义务」这个位置决定。 -/
theorem tableLeavesVerdictOpen :
    ∃ (possible : Bool → Prop) (duty : Bool → Bool → Prop),
      (∀ x, possible x) ∧ (∀ law, ∃ x, possible x ∧ duty law x) ∧
      ¬ (∃ verdict : Bool → Prop, ∀ law x, duty law x ↔ verdict x) := by
  refine ⟨fun _ => True,fun law x => x = law,fun _ => True.intro,
    fun law => ⟨law,True.intro,rfl⟩,?_⟩
  intro ⟨_,all⟩
  exact Bool.noConfusion ((all false true).mpr ((all true true).mp rfl))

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

/- 第 124–126 页。任取一项只查行动、结果与普遍实施情形的测试。
只要不区分相同合规表现背后的动机，就不能既充分又必要地断定道德
价值。取同一合规表现是本例控制条件，并不把康德的整个典型等同于行为。 -/
theorem mereResults (test : Deed → Prop)
    (same : ∀ x y, x.conforms = y.conforms → (test x ↔ test y)) :
    ¬ ∀ x, test x ↔ Worth x := by
  obtain ⟨x,y,ex,ey,hx,hy⟩ := exercises True True.intro
  intro criterion
  exact hy ((criterion y).mp ((same x y (ex.trans ey.symm)).mp ((criterion x).mpr hx)))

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

theorem removalWithoutPositiveGround :
    ∃ reason before after : Bool → Prop,
      (∃ x, reason x) ∧ (∀ x, after x → before x) ∧
      (∃ x, before x ∧ ¬ after x) ∧
      ¬ (∃ x, Unblocked reason after x ∧ ¬ Unblocked reason before x) := by
  let r : Bool → Prop := fun x => x = true
  let b : Bool → Prop := fun x => x = false
  let a : Bool → Prop := fun _ => False
  have less : ∀ x, a x → b x := fun _ f => False.elim f
  have classify : ∀ x, b x ∨ ¬ b x := by
    intro x
    cases x
    · exact Or.inl rfl
    · exact Or.inr Bool.noConfusion
  refine ⟨r,b,a,⟨true,rfl⟩,less,⟨false,rfl,id⟩,?_⟩
  intro grew
  obtain ⟨_,yes,no,_⟩ := (removal r b a less classify).2.mp grew
  exact Bool.noConfusion (yes.symm.trans no)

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

/- 第 135–139 页。职衔引起外在鞠躬，与因榜样显示法则而敬重可分。
下例检验仅凭成就能否区分禀赋和勤勉。相加的表示是重建者的假定，
康德只说成就的来源并不明白，因而把功绩的归属称作推测。 -/
theorem talentAndEffort :
    ¬ ∃ estimate : Nat → Nat, ∀ x : Nat × Nat, x.2 = estimate (x.1 + x.2) :=
  Reading.dutiesNeedContext (fun x : Nat × Nat => x.1 + x.2) Prod.snd
    (u := (1,0)) (v := (0,1)) rfl Nat.zero_ne_one

/- 第 136–137、151–152 页。一个合规榜样为同类行动提供可行见证。
能否归给榜样纯粹动机仍须单独审查。 -/
theorem exampleAndMotive :
    (∃ x : Deed, x.conforms) ∧
    ¬ KrV.Settled (fun x y : Deed => x.conforms = y.conforms) Worth := by
  obtain ⟨x,y,h,k,yes,no⟩ := exercises True True.intro
  exact ⟨⟨x,yes.1⟩,KrV.separates (h.trans k.symm) yes no⟩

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

theorem ownAssentInsufficient :
    ∃ (patient : Unit → Bool → Prop) (couldLegislate : Bool → Unit → Prop),
      (∀ a, patient () a) ∧ couldLegislate true () ∧
      ¬ Compatibility patient couldLegislate () :=
  ⟨fun _ _ => True,fun a _ => a = true,fun _ => True.intro,rfl,
    fun h => Bool.noConfusion (h false True.intro)⟩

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

/- 第 165–167 页，化学比喻。以同一人在不同场合取得利益和履行义务
的关系作检验。把利益保留在过了义务检验的行为上，不以利益重新判定
义务。第二例说明义务要求的必要手段可以在所有尽责方案中都是必需的，
而单具该手段还不等于尽责。 -/
theorem advantageSeparated :
    ∃ duty gain : Bool → Bool → Prop,
      (∀ i, ∃ x, duty i x) ∧ (∀ i, ∃ x, gain i x) ∧
      ¬ (∃ x, Incentive.Limited (gain false) (duty false) x) ∧
      (∃ x, Incentive.Limited (gain true) (duty true) x) := by
  refine ⟨fun _ x => x = true,fun i x => x = i,fun _ => ⟨true,rfl⟩,
    fun i => ⟨i,rfl⟩,?_,⟨true,rfl,rfl⟩⟩
  exact fun ⟨_,g,d⟩ => Bool.noConfusion (g.symm.trans d)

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

/- 第 167–168 页，接第 169 页心理机制批评。若意志的自由性可完全
从前因记录读出，保持前因就要保持自由判定。复用序言的两种解释，
排除这样的读取函数。没有假定所有心理描述都只能记录外在事件。 -/
theorem psychologyLimit {D : Type} (record : Bool → D)
    (physical : ∀ u v, (∀ x, (Preface.casesOfWill u False).antecedent x ↔
      (Preface.casesOfWill v False).antecedent x) → record u = record v) :
    ¬ ∃ detect : D → Prop, ∀ b, detect (record b) ↔ Preface.Free (Preface.casesOfWill b False) := by
  intro ⟨detect,h⟩
  have free : Preface.Free (Preface.casesOfWill true False) :=
    Preface.sameHistory.2.2.2.2 true ⟨True.intro,fun _ _ => True.intro⟩
  have hit := (h true).mpr free
  rw [physical true false Preface.sameHistory.1] at hit
  exact (h false).mp hit .matter rfl (Or.inl rfl)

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

/- 解释时只能借助按规则安排的意志，尚未断定形式实际由意志造成。
   要求至少有一个可理解的解释，避免空域。made 记实际制作，aim
   仍沿用原模型，记评判所凭的目的。两种情形只在制作上不同。 -/
def AsIf (intelligible : X → E → Prop) (byWill : E → Prop) (x : X) :=
  (∃ e, intelligible x e) ∧ ∀ e, intelligible x e → byWill e

theorem reflectionLeavesOriginOpen :
    ∃ (t : Taste Bool Bool Unit) (made : Bool → Prop)
      (intelligible : Bool → Bool → Prop) (byWill : Bool → Prop),
      (∀ x, AsIf intelligible byWill x ∧ ¬ t.aim true x ∧ Exemplary t x) ∧
      (∃ e, ¬ byWill e) ∧
      ¬ KrV.Settled (fun x y => ∀ e, intelligible x e ↔ intelligible y e) made := by
  obtain ⟨t, made, yes, no, both, _⟩ := Liking.artAsNature
  refine ⟨t, made, fun _ e => e = true, fun e => e = true, ?_,
    ⟨false, Bool.noConfusion⟩, ?_⟩
  · intro x
    exact ⟨⟨⟨true,rfl⟩,fun _ h => h⟩,(both x).1.2.2.2.1,(both x).2⟩
  · exact KrV.separates (u := true) (v := false) (fun _ => Iff.rfl) yes no

/- §11 第 34–35 页。分别陈述三个排除理由。interest 是利害参与规定
   判断，不能从两个实际反应相等（Disinterested）读出它不存在。
   接到旧模型时，以 aim 记主观目的，以 concept 包含客观目的、善和
   完善性的规定作用，以 charm 记快适充作根据。分法和穷尽均属重建。 -/
theorem groundsOfForm {t : Taste A X C} {a : A} {x : X}
    {interest cognition privateBasis : Prop}
    (endInterest : t.aim a x → interest) (impartial : ¬ interest)
    (objective : t.concept a x → cognition) (aesthetic : ¬ cognition)
    (pleasant : t.charm a x → privateBasis) (commonClaim : ¬ privateBasis)
    (joy : t.actual a x true) (neutral : Disinterested t a x)
    (covered : t.actual a x false → Accounted t a x) :
    Pure t a x ∧ OughtAssent t a x := by
  have pure : Pure t a x := ⟨joy, neutral, fun h => aesthetic (objective h),
    fun h => impartial (endInterest h), fun h => commonClaim (pleasant h)⟩
  exact ⟨pure, freePlay pure covered⟩

theorem exclusionsLeaveAGap :
    ∃ t : Taste Unit Unit Unit,
      Pure t () () ∧ Common t ∧ ¬ OughtAssent t () () ∧
      ¬ (t.actual () () false → Accounted t () ()) := by
  let t : Taste Unit Unit Unit :=
    ⟨fun _ _ _ => True, fun _ => (), fun _ _ => False, fun _ _ => False,
      fun _ _ => False, fun _ _ => False⟩
  have pure : Pure t () () := ⟨True.intro,Iff.rfl,id,id,id⟩
  have missing : ¬ OughtAssent t () () := id
  exact ⟨t,pure,fun _ _ => rfl,missing,fun h => missing (freePlay pure h)⟩

/- §12 第 35–36 页，对读 KpV 第 130、133–135 页。复用法则规定意志的
   前提。把同一状态在主体方面称作感受是额外输入。严格因果关系若
   不自反，便不能把意志已被规定的状态和感受接成前后两个事件。
   这不排斥法则影响有限主体，也没有把敬重等同经验对象的快感。 -/
theorem respectIsNotASecondEvent {I : Type} {x : KpV.Deed}
    (l : KpV.Legislation A I) (law : KpV.Universal l.valid)
    (acts : x.motive = l.determines) (right : x.conforms)
    (state feeling : E) (occurs : E → Prop)
    (will : KpV.FormAlone x.motive → occurs state) (same : state = feeling)
    (causes : E → E → Prop) (strict : ∀ e, ¬ causes e e) :
    KpV.Worth x ∧ occurs feeling ∧ ¬ causes state feeling := by
  obtain ⟨worth, present, _⟩ := KpV.respect l law acts right (occurs state) will
  exact ⟨worth, same ▸ present, fun h => strict feeling (same ▸ h)⟩

/- §12 第 36–37 页，对读 §§36–38 第 146–149 页。取第一批判中的根据树。
   各可能情形均接受同一有条件的要求，不等于在某一情形中实际感到
   愉悦也能由同一种独立根据推出。许可所有必然命题是较宽的测试；
   对此种许可也得不到个案，未借此定义康德的先天性。 -/
theorem claimAndOccurrence {w v : W} (taste : W → Taste A X C) (a : A) (x : X)
    (shared : ∀ u, Common (taste u))
    (correct : ∀ u, (taste u).actual a x false → Accounted (taste u) a x)
    (here : Pure (taste w) a x) (elsewhere : ¬ (taste v).actual a x true) :
    (∃ d : KrV.Ground w KrV.Necessary
      (fun u => Pure (taste u) a x → Exemplary (taste u) x),
      KrV.Ground.Independent d) ∧
    (∃ d : KrV.Ground w KrV.Necessary (fun u => (taste u).actual a x true),
      KrV.Ground.Direct d) ∧
    ∀ d : KrV.Ground w KrV.Necessary (fun u => (taste u).actual a x true),
      ¬ KrV.Ground.Independent d := by
  have rule : ∀ u, Pure (taste u) a x → Exemplary (taste u) x :=
    fun u h => (deduction (shared u) h (correct u)).1
  refine ⟨⟨.principle rule,True.intro⟩,⟨.observation here.1 ⟨v,elsewhere⟩,True.intro⟩,?_⟩
  intro d independent
  have all := (KrV.Ground.sourceCriterion (fun _ h => h) d).mpr independent
  apply elsewhere
  cases d with
  | observation _ _ => exact all v
  | principle _ => exact all v
  | infer _ _ => exact all.1 v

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

/- §§13–14。令 F 表示呈现出来的形式，M 表示可有可无的刺激或感动。
   在固定形式下变换 M，结果不变，恰好允许结果由 F 单独重现。
   这是外延检验，不把重现等同于独一的真实判断根据。 -/
def FormOnly {F M : Type} (verdict : F → M → Prop) :=
  ∀ f m n, verdict f m ↔ verdict f n

theorem formOnlyCriterion {F M : Type} (verdict : F → M → Prop) (base : M) :
    FormOnly verdict ↔ ∃ rule : F → Prop, ∀ f m, verdict f m ↔ rule f := by
  constructor
  · intro h
    exact ⟨fun f => verdict f base, fun f m => h f m base⟩
  · intro ⟨rule, h⟩ f m n
    exact (h f m).trans (h f n).symm

/- §§2、13。即便固定形式时改变有无附加刺激而总是赞同，刺激仍可能
   替补了本来独立的理由。沿用宫殿例的逻辑结构，换作刺激的开关。 -/
theorem constantApprovalMayMaskCharm :
    ∃ (approve : Unit → Bool → Prop) (form charm : Bool → Prop),
      FormOnly approve ∧ (∀ i, approve () i ↔ form i ∨ charm i) ∧
      approve () true ∧ charm true ∧ ¬ form true ∧ form false ∧ ¬ charm false := by
  let form := fun i : Bool => i = false
  let charm := fun i : Bool => i = true
  have all : ∀ i, form i ∨ charm i := by
    intro i
    cases i with
    | false => exact Or.inl rfl
    | true => exact Or.inr rfl
  exact ⟨fun _ i => form i ∨ charm i,form,charm,
    fun _ i j => ⟨fun _ => all j,fun _ => all i⟩,fun _ => Iff.rfl,all true,
    rfl,Bool.noConfusion,rfl,Bool.noConfusion⟩

/- §14 第 39–41 页。仅考察同种感觉不被异质项打断这一点。以各时刻的
   质是否一致为判据，不把它扩展成混合色的美学判准。不丢失区别
   的换名保持并反映纯一性。反向只需两个时刻。 -/
def Uniform {I Q : Type} (trace : I → Q) := ∀ i j, trace i = trace j

theorem uniformityCriterion {Q R : Type} (name : Q → R) :
    (∀ u v, name u = name v → u = v) ↔
    ∀ trace : Bool → Q, Uniform (fun i => name (trace i)) ↔ Uniform trace := by
  constructor
  · intro injective trace
    exact ⟨fun h i j => injective _ _ (h i j), fun h i j => congrArg name (h i j)⟩
  · intro all u v eq
    let pair : Bool → Q := fun i => if i then v else u
    have same : Uniform (fun i => name (pair i)) := by
      intro i j
      cases i <;> cases j
      · rfl
      · exact eq
      · exact eq.symm
      · rfl
    exact (all pair).mp same false true

/- §14 第 41–43 页。刺激可以改变形式能否清楚显现，却不需要在形式
   已给定时另加一个判美理由。外在装饰也可贡献新形式。 -/
theorem attentionAndGround :
    ∃ (visible : Bool → Bool → Bool) (judge : Bool → Bool → Prop),
      FormOnly judge ∧
      (∀ m, ¬ judge (visible false m) m) ∧
      judge (visible true true) true ∧ ¬ judge (visible true false) false ∧
      ¬ judge false true := by
  exact ⟨fun f m => f && m,fun f _ => f = true,fun _ _ _ => Iff.rfl,
    fun _ => Bool.noConfusion,rfl,Bool.noConfusion,Bool.noConfusion⟩

/- §15 第 43–46 页。用给定规则对杂多的结合关系提出要求，以件项清单
   表示量的完整。清单相同而组合不同，或组合相同而规定概念不同，
   均可改变合规与否。单用清单无法复原前者，单用组合不能复原后者。 -/
structure Arrangement (P : Type) where
  present : P → Prop
  joined : P → P → Prop

def CompleteFor {P : Type} (required : P → Prop) (x : Arrangement P) :=
  ∀ i, required i → x.present i

def Fits {P : Type} (rule : P → P → Prop) (x : Arrangement P) :=
  ∀ i j, x.joined i j ↔ rule i j

theorem inventoryLeavesOrderOpen :
    ∃ (x y : Arrangement Bool) (rule : Bool → Bool → Prop),
      CompleteFor (fun _ => True) x ∧ CompleteFor (fun _ => True) y ∧
      x.present = y.present ∧ Fits rule x ∧ ¬ Fits rule y ∧
      ¬ KrV.Settled (fun a b => a.present = b.present) (Fits rule) := by
  let rule : Bool → Bool → Prop := fun i j => i = false ∧ j = true
  let x : Arrangement Bool := ⟨fun _ => True,rule⟩
  let y : Arrangement Bool := ⟨fun _ => True,fun i j => rule j i⟩
  have yes : Fits rule x := fun _ _ => Iff.rfl
  have no : ¬ Fits rule y :=
    fun h => Bool.noConfusion (((h false true).2 ⟨rfl,rfl⟩).1)
  exact ⟨x,y,rule,fun _ h => h,fun _ h => h,rfl,yes,no,
    KrV.separates (u := x) (v := y) rfl yes no⟩

/- 林间草地的形式既定，若两个候选用途对同一关系有冲突要求，
   两个用途不可能同时据该项规范判它完善。只说在此未用一项
   目的概念，不能推出它对每一种用途都不完善。 -/
theorem clearing {P : Type} (x : Arrangement P) (first second : P → P → Prop)
    (i j : P) (different : first i j) (opposite : ¬ second i j)
    (ready : Fits first x) :
    (∃ rule, Fits rule x) ∧ ¬ Fits second x ∧ ¬ ∀ rule, Fits rule x := by
  have no : ¬ Fits second x := fun h => opposite ((h i j).1 ((ready i j).2 different))
  exact ⟨⟨first,ready⟩,no,fun all => no (all second)⟩

/- §§15–16。清楚或混乱与是否依靠概念是两个问题。只要概念仍在
   规定判断，换一种清晰程度不能使它成为纯鉴赏。 -/
theorem obscurityDoesNotRemoveConcept {t : Taste A X C} {a b : A} {x : X}
    (samePrinciple : t.concept a x ↔ t.concept b x) (concept : t.concept b x) :
    ¬ Pure t a x ∧ ¬ Pure t b x :=
  ⟨fun h => h.2.2.1 (samePrinciple.mpr concept),fun h => h.2.2.1 concept⟩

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

/- §17 第 52–54 页。先只问给定的概念分类能否重现各次判定。若同类
   无异判，就以存在一个获肯定的同类为准。即使这种外延规则存在，
   也还没有说明谁实际依概念判美。 -/
theorem classificationCriterion (kind : X → C) (approve : X → Prop) :
    (∃ test : C → Prop, ∀ x, approve x ↔ test (kind x)) ↔
    KrV.Settled (fun x y => kind x = kind y) approve := by
  constructor
  · intro ⟨test,h⟩ x y same yes
    exact (h y).mpr (same ▸ (h x).mp yes)
  · intro stable
    refine ⟨fun c => ∃ y, kind y = c ∧ approve y,?_⟩
    intro x
    exact ⟨fun h => ⟨x,rfl,h⟩,fun ⟨y,e,h⟩ => stable y x e h⟩

theorem oneClassificationFails :
    ∃ (t : Taste Bool Bool Unit) (kind : Bool → Unit),
      Common t ∧ Pure t true true ∧
      (¬ ∃ test : Unit → Prop, ∀ x, Exemplary t x ↔ test (kind x)) ∧
      (∃ test : Bool → Prop, ∀ x, Exemplary t x ↔ test x) := by
  obtain ⟨t,k,c,p,_,no⟩ := Discovery.formTrial
  exact ⟨t,k,c,p,fun h => no ((classificationCriterion k _).mp h),
    ⟨Exemplary t,fun _ => Iff.rfl⟩⟩

/- §17 第 53–55 页。仿制表现符合范本，只观察仿制无法判定仿制者
   能否取舍范本。把“认可”作为一种取舍的例子，无意将鉴赏化为偏好。 -/
theorem copyingLeavesJudgmentOpen :
    ∃ (copy : Bool → Bool → Bool) (endorses : Bool → Bool → Prop),
      (∀ a x, copy a x = x) ∧ (∀ a, ∃ x, endorses a x) ∧
      ¬ KrV.Settled (fun a b => ∀ x, copy a x = copy b x) (fun a => endorses a true) :=
  ⟨fun _ x => x,fun a x => x = a,fun _ _ => rfl,fun a => ⟨a,rfl⟩,
    KrV.separates (u := true) (v := false) (fun _ => rfl) rfl Bool.noConfusion⟩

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

theorem thousandHeights :
    750 + 250 = 1000 ∧ 160 + 180 = 2 * 170 ∧
    MechanicalMean 160 180 750 250 165 ∧ ¬ MechanicalMean 160 180 750 250 170 ∧
    MechanicalMean 160 180 500 500 170 := by
  have no : 750 ≠ 250 := by decide
  exact ⟨rfl,rfl,rfl,fun h => no ((midpointCriterion 160 750 250
    (d := 10) (by decide)).mp h),rfl⟩

/- §17 第 58–60 页。明定形态正确和道德表现各是对理想的必要条件，
   不给它们合取以充分性。有同样合乎种属尺度的两个形象，其中一个
   欠缺道德表现，就不能按种属尺度一项重建此理想。 -/
theorem normalDoesNotSettleIdeal (normal expression ideal : X → Prop)
    (needed : ∀ x, ideal x → normal x ∧ expression x)
    {u v : X} (met : ideal u) (correct : normal v) (absent : ¬ expression v) :
    ¬ KrV.Settled (fun x y => normal x ↔ normal y) ideal := by
  have agree : normal u ↔ normal v := ⟨fun _ => correct,fun _ => (needed u met).1⟩
  exact KrV.separates (u := u) (v := v) agree met (fun h => absent (needed v h).2)

/- 第三契机定义注，初版第 60–61 页。已判作器具，所有容许的解释下
   都归它某一用途，却没有一项用途为所有解释所共有。复用导论逐项
   归摄不提供共同上位者的例子。郁金香的判断可以不引入用途。 -/
theorem unknownUse :
    ∃ (ascribed : Bool → Bool → Prop) (tulip : Bool → Bool → Prop),
      (∀ w, ∃ p, ascribed w p) ∧ ¬ (∃ p, ∀ w, ascribed w p) ∧
      (∀ w, ¬ ∃ p, tulip w p) ∧
      ¬ (∀ w, (∃ p, ascribed w p) ↔ (∃ p, tulip w p)) := by
  obtain ⟨each,notOne⟩ := subsumptionIsLocal
  exact ⟨fun w p => p = w,fun _ _ => False,each,
    fun ⟨p,h⟩ => notOne ⟨p,fun w _ => h w⟩,
    fun _ ⟨_,h⟩ => h,fun h => ((h true).mp (each true)).elim (fun _ k => k)⟩

end PhilosophyLean.KantCritiques.KU.Finality

namespace PhilosophyLean.KantCritiques.KU.Proportion

variable {A X C S : Type}

/- §§18–19 第 61–63 页。即使每一位实际评判者都赞同，仍有两种
   对规范的解释。一种满足共同条件和正确归摄，另一种保留前者而
   缺后者。只在后一种解释中让实际赞同没有正当根据。 -/
def UnanimityTrial (w : Bool) : Taste Bool Unit Unit :=
  ⟨fun _ _ _ => True,fun _ => (),fun _ _ => w = true,
    fun _ _ => False,fun _ _ => False,fun _ _ => False⟩

theorem unanimityIsInsufficient :
    (∀ w, Common (UnanimityTrial w) ∧ ∀ a, Pure (UnanimityTrial w) a ()) ∧
    (∀ a, Accounted (UnanimityTrial true) a ()) ∧
    (∀ a, ¬ Accounted (UnanimityTrial false) a ()) ∧
    ¬ KrV.Settled (fun u v => ∀ a i,
      (UnanimityTrial u).actual a () i ↔ (UnanimityTrial v).actual a () i)
      (fun w => Exemplary (UnanimityTrial w) ()) := by
  have pure : ∀ w a, Pure (UnanimityTrial w) a () :=
    fun _ _ => ⟨True.intro,Iff.rfl,id,id,id⟩
  have counted : ∀ a, Accounted (UnanimityTrial true) a () :=
    fun _ => Or.inr (Or.inr (Or.inr rfl))
  have yes := (deduction (t := UnanimityTrial true) (fun _ _ => rfl) (pure true true) (fun _ => counted true)).1
  have no : ∀ b, ¬ OughtAssent (UnanimityTrial false) b () := fun _ => Bool.noConfusion
  exact ⟨fun w => ⟨fun _ _ => rfl,pure w⟩,counted,
    fun a h => no a (freePlay (pure false a) (fun _ => h)),
    KrV.separates (u := true) (v := false) (fun _ _ => Iff.rfl)
      yes (fun h => no false (h false))⟩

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

theorem noMaximum :
    (∀ p : Nat, ∃ q, p < q) ∧ ¬ ∃ p, Best (fun _ => True) (fun n : Nat => n) p :=
  ⟨fun p => ⟨p+1,Nat.lt_succ_self _⟩,
    fun ⟨p,h⟩ => Nat.not_succ_le_self p (h.2 (p+1) True.intro)⟩

/- 即使双方所有可行比例完全相同、每人各有唯一最优比例，若比较
   次序不同，最优者仍可不同。rank 只记录该比例是否合该人。 -/
def PersonalRank (a p : Bool) : Nat := if a = p then 1 else 0

theorem privateOptima :
    (∀ a p, Best (fun _ => True) (PersonalRank a) p ↔ a = p) ∧
    ¬ ∃ p, ∀ a, Best (fun _ => True) (PersonalRank a) p := by
  have one : ∀ a p, Best (fun _ => True) (PersonalRank a) p ↔ a = p := by
    intro a p
    constructor
    · intro h
      have le := h.2 a True.intro
      by_cases eq : a = p
      · exact eq
      · have small : PersonalRank a p = 0 := if_neg eq
        have large : PersonalRank a a = 1 := if_pos rfl
        rw [large,small] at le
        exact False.elim (Nat.not_succ_le_self 0 le)
    · intro eq
      subst p
      refine ⟨True.intro,?_⟩
      intro q _
      have large : PersonalRank a a = 1 := if_pos rfl
      rw [large]
      by_cases eq : a = q
      · exact Nat.le_of_eq (if_pos eq)
      · exact Nat.le_trans (Nat.le_of_eq (if_neg eq)) (Nat.zero_le 1)
  exact ⟨one,fun ⟨p,h⟩ => Bool.noConfusion
    (((one false p).mp (h false)).trans ((one true p).mp (h true)).symm)⟩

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

theorem tieMayDivide :
    ∃ (chosen : Bool → Bool) (felt : Bool → Prop),
      (∀ a, Best (fun _ => True) (fun _ => 1) (chosen a)) ∧
      ¬ (∀ a b, felt (chosen a) ↔ felt (chosen b)) :=
  ⟨fun a => a,fun p => p = true,fun _ => ⟨True.intro,fun _ _ => Nat.le_refl _⟩,
    fun h => Bool.noConfusion ((h true false).mp rfl)⟩

/- §§21–22。上面的同感检验关乎每人取到最优比例时有何结果。若另
   将该结果读作规范判准，而非现实反应，就能接回 Exemplary。 -/
theorem bestAsNorm {t : Taste A X C} {a : A} {x : X}
    {fit : A → S → Prop} {rank : A → S → Nat} {chosen : A → S} {felt : S → Prop}
    (domain : ∀ i j p, fit i p ↔ fit j p)
    (order : ∀ i j p q, fit i p → fit i q → rank i p ≤ rank i q → rank j p ≤ rank j q)
    (optimal : ∀ i, Best (fit i) (rank i) (chosen i))
    (equalFeeling : ∀ i p q, Best (fit i) (rank i) p → fit i q →
      rank i p = rank i q → (felt p ↔ felt q))
    (norm : ∀ i, OughtAssent t i x ↔ felt (chosen i))
    (pure : Pure t a x) (covered : t.actual a x false → Accounted t a x) :
    Exemplary t x := by
  have common := sharedFeeling domain order optimal equalFeeling
  have first := (norm a).mp (freePlay pure covered)
  exact fun b => (norm b).mpr ((common a b).mp first)

/- §22 末。现在已能共同判断，可由先前已具备或此前尚未具备而后来
   取得两种历程满足。只检验现状不定来源，未将构成性解释化约成先天
   时间上在先，也未判定调节性原则是否使命令仅表示可能一致。 -/
theorem earlierCapacityOpen :
    ∃ (ready : Bool → Nat → Prop),
      (∀ w, ready w 1) ∧ (∀ w n, ready w n → ready w (n+1)) ∧
      ¬ KrV.Settled (fun u v => ∀ n, 1 ≤ n → (ready u n ↔ ready v n))
        (fun w => ready w 0) := by
  let ready : Bool → Nat → Prop := fun w n => w = true ∨ 1 ≤ n
  refine ⟨ready,fun _ => Or.inr (Nat.le_refl _),fun _ n _ =>
    Or.inr (Nat.succ_le_succ (Nat.zero_le n)),?_⟩
  exact KrV.separates (u := true) (v := false)
    (fun _ h => ⟨fun _ => Or.inr h,fun _ => Or.inr h⟩)
    (Or.inl rfl) (fun h => h.elim Bool.noConfusion (Nat.not_succ_le_self 0))

end PhilosophyLean.KantCritiques.KU.Proportion

namespace PhilosophyLean.KantCritiques.KU.FreeLawfulness

/- 第一篇总注，第 67–70 页。给定形式可恰好属于想象力在知性一般
   要求下也会自行设计的形式。适合并不等于给定要求规定唯一形式。
   以下用两项相合表示一般要求，未将美规定成对称。 -/
theorem agreementWithoutUniqueDesign :
    ∃ (law : Bool × Bool → Prop) (design : Bool → Bool × Bool) (given : Bool × Bool),
      (∃ x, ¬ law x) ∧ (∀ i, law (design i)) ∧
      (∃ i, design i = given) ∧ law given ∧ ¬ (∀ x, law x → x = given) := by
  exact ⟨fun x => x.1 = x.2,fun i => (i,i),(true,true),
    ⟨(false,true),Bool.noConfusion⟩,fun _ => rfl,⟨true,rfl⟩,rfl,
    fun same => Bool.noConfusion (congrArg Prod.fst (same (false,false) rfl))⟩

/- 第 71 页。任意有限的观察期都可以得到同样的注意记录，而下一步
   有无新的刺激将两种逗留分开。此例不把停留时长当成美的判准。 -/
theorem pepperGarden (n : Nat) :
    ∃ cue : Nat → Bool,
      (∀ k, k ≤ n → Finality.Attend false cue k = Finality.Attend true cue k) ∧
      Finality.Attend false cue (n+1) ≠ Finality.Attend true cue (n+1) := by
  let cue := fun k => decide (k < n)
  have self : ∀ k, Finality.Attend true cue k = true := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Finality.Attend,ih]; rfl
  refine ⟨cue,?_,?_⟩
  · intro k h
    rw [self]
    cases k with
    | zero => rfl
    | succ k => exact decide_eq_true h
  · rw [self]
    exact fun h => Nat.lt_irrefl n (of_decide_eq_true (show decide (n < n) = true from h))

/- 第 71–72 页。听到的声形相同而评价分歧，足以排除只用声形的
   规则，尚不足以在两种来源说明之间选择。因同情真鸟而赞同、
   因厌恶模仿而拒绝，可能给出同一组外显反应。 -/
theorem nightingale :
    ∃ (sound : Bool → Unit) (praise sympathy aversion : Bool → Prop),
      (∀ s, praise s ↔ sympathy s) ∧ (∀ s, praise s ↔ ¬ aversion s) ∧
      praise true ∧ ¬ praise false ∧
      ¬ ∃ rule : Unit → Prop, ∀ s, praise s ↔ rule (sound s) := by
  refine ⟨fun _ => (),fun s => s = true,fun s => s = true,fun s => s = false,
    fun _ => Iff.rfl,?_,rfl,Bool.noConfusion,?_⟩
  · intro s
    cases s with
    | false => exact ⟨fun h => False.elim (Bool.noConfusion h),
        fun no => False.elim (no rfl)⟩
    | true => exact ⟨fun _ => Bool.noConfusion,fun _ => rfl⟩
  · intro ⟨rule,h⟩
    exact Bool.noConfusion ((h false).mpr ((h true).mp rfl))

end PhilosophyLean.KantCritiques.KU.FreeLawfulness

namespace PhilosophyLean.KantCritiques.KrV.Principles1781
open APath1781

/- A130–132，回查 A57–64。即使推得关系在任意解释下保真，
   若前提的对象效力未定，单凭推理规则不能决定结论。
   A131、B170 均印 rein oder empirisch，项目 B 电子转录第 4991 行 und 有误。 -/
theorem formalCanon :
    ∃ p q : Bool → Prop,
      (∀ w, p w → q w) ∧ (∃ w, p w ∧ q w) ∧
      ¬ (∀ w, q w) ∧ ¬ FormCriterion (fun _ => ()) q := by
  let q := fun w => w = true
  refine ⟨fun w => q w ∧ w ≠ false, q, fun _ h => h.1,
    ⟨true, ⟨rfl,Bool.noConfusion⟩,rfl⟩,fun h => Bool.noConfusion (h false),?_⟩
  intro criterion
  exact Bool.noConfusion ((formCriterionIff _ _).mp criterion true false rfl rfl)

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

/- 反面检验。环形地给出每一条应用说明，仍可没有能完成的应用。
   改动同一体系的一项基础辨认便可启动其余应用。 -/
theorem trainingAtOneCase :
    let needs := fun x y : Bool => y = !x
    (∀ x, ∃ y, needs x y) ∧
    (∀ x, ¬ Instruction (fun _ => False) needs x) ∧
    (∀ x, Instruction (fun y => y = true) needs x) := by
  refine ⟨fun x => ⟨!x,rfl⟩,?_,?_⟩
  · intro x got
    obtain ⟨_,no⟩ := ruleRegress got
    exact no
  · intro x
    cases x with
    | false => exact .teach false true rfl (.direct true rfl)
    | true => exact .direct true rfl

/- A134。原则适用的关键标志和例证中相伴的条件，可在整批练习
   里总是一致。仅需见到一项分离的例子，就能排除这个特定的误用。
   并未把展示一例当作学会原则的充分条件。 -/
theorem exampleAndMark :
    ∃ (cases : Bool × Bool → Prop) (mark incidental : Bool × Bool → Prop),
      (∃ x, cases x ∧ mark x) ∧ (∃ y, cases y ∧ ¬ mark y) ∧
      (∀ z, cases z → (mark z ↔ incidental z)) ∧
      (∃ z, mark z ∧ ¬ incidental z) ∧ ¬ FormCriterion Prod.snd mark := by
  let examples := fun x : Bool × Bool => x.1 = x.2
  let mark := fun x : Bool × Bool => x.1 = true
  refine ⟨examples,mark,fun x => x.2 = true,
    ⟨(true,true),rfl,rfl⟩,⟨(false,false),rfl,Bool.noConfusion⟩,?_,
    ⟨(true,false),rfl,Bool.noConfusion⟩,?_⟩
  · intro z h
    exact ⟨fun a => h.symm.trans a,fun b => h.trans b⟩
  · intro h
    exact Bool.noConfusion ((formCriterionIff _ _).mp h (true,true) (false,true) rfl rfl)

/- A135–136。一般标志可充分指明何者是合适的实例，仍不保证学习者
   已能从自己的材料认出标志。若能认出，各层判准可以复合。
   此处“认出”仅指存在恰好合用的判准，未要求判准可计算。 -/
theorem markInUse {X M E : Type} {cue : X → E} {mark : X → M}
    {suited : X → Prop} (sign : FormCriterion mark suited)
    (recognize : ∀ x y, cue x = cue y → mark x = mark y) :
    FormCriterion cue suited :=
  (formCriterionIff _ _).mpr (fun x y e => (formCriterionIff _ _).mp sign x y (recognize x y e))

/- A137–139。盘与圆例所示的共同规定可由一个标志见证。时间规定的
   两面却不必按同一方面相合。把“共享某一标志”当传递关系即生反例。 -/
def Shares {M : Type} (p q : M → Prop) := ∃ m, p m ∧ q m

theorem middleHasTwoAspects :
    ∃ p mid q : Bool → Prop, Shares p mid ∧ Shares mid q ∧ ¬ Shares p q :=
  ⟨fun m => m = true,fun _ => True,fun m => m = false,
    ⟨true,rfl,True.intro⟩,⟨false,True.intro,rfl⟩,
    fun ⟨_,a,b⟩ => Bool.noConfusion (a.symm.trans b)⟩

/- 同一项 m 既按范畴的统一规则规定杂多，又能在显象上展示，
   以此写成一个候选中介。两端各有中介并不够。合用还须同一见证。
   能否由这种见证得出客观有效的应用，留到 useThroughSchema。 -/
def Mediated {M X : Type} (expresses : Category → M → Prop)
    (exhibited : M → X → Prop) (c : Category) (x : X) :=
  ∃ m, expresses c m ∧ exhibited m x

theorem twoWitnesses :
    ∃ (left : Category → Bool → Prop) (right : Bool → Unit → Prop),
      (∀ c, ∃ m, left c m) ∧ (∀ x, ∃ m, right m x) ∧
      ¬ Mediated left right .causality () :=
  ⟨fun _ m => m = true,fun m _ => m = false,fun _ => ⟨true,rfl⟩,
    fun _ => ⟨false,rfl⟩,fun ⟨_,l,r⟩ => Bool.noConfusion (l.symm.trans r)⟩

/- A138–140，回读 A30–35 及 A48–49。时序律可传到内外一切所给表象，
   空间律须另取外在条件。两者的传递都不来自几何证明本身。 -/
theorem temporalReach {R : Type} (s : Sensibility R) :
    Transfers s.temporal s.given ∧
    Transfers s.spatial (fun x => s.given x ∧ s.outer x) :=
  ⟨(transferCriterion _ _).mpr (fun _ h => (forms s h).1),
   (transferCriterion _ _).mpr (fun _ h => (forms s h.1).2 h.2)⟩

theorem geometryAlone :
    ∃ outer inner spatial temporal : Bool → Prop,
      (∃ x, outer x) ∧ (∀ x, outer x → inner x) ∧
      Transfers spatial outer ∧ Transfers temporal outer ∧
      ¬ Transfers temporal inner := by
  let o := fun x : Bool => x = true
  refine ⟨o,fun _ => True,o,o,⟨true,rfl⟩,fun _ _ => True.intro,
    fun _ h => h,fun _ h => h,?_⟩
  intro h
  exact Bool.noConfusion ((transferCriterion _ _).mp h false True.intro)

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

/- A102、118、121、123、141–142、156–157，B §24 第4567–4573行。
   已生成片段可按同一规则重走，与一次经验联想真的发生有别。
   模型给出前者的具体规程。重做前缀和恢复记忆痕迹不预设同一。 -/
theorem rebuildPrefix (n : Nat) :
    (∀ i, i ≤ n → countFrom (countFrom (0,0) i) (n-i) = countFrom (0,0) n) ∧
    (∃ actual : Bool → Nat → Prop, (∀ i, i ≤ n → actual true i) ∧ ¬ actual false 0) := by
  refine ⟨?_,⟨fun w _ => w = true,fun _ _ => rfl,Bool.noConfusion⟩⟩
  intro i h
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

/- A144，回查 A107–117。每个经验情形中各有一条固定规则，
   与跨情形只需同一条规则有别。这里“同一条”的判据取同一线索下
   后项同真值。若各情形自有规律且在共同线索上吻合，可合成一条。
   线索与后项只作试验，不能代替康德关于综合机能的论证。 -/
def CommonLaw {W X K : Type} (cue : W → X → K) (outcome : W → X → Prop) :=
  ∃ rule : K → Prop, ∀ w x, rule (cue w x) ↔ outcome w x

theorem oneRuleIff {W X K : Type} (cue : W → X → K) (outcome : W → X → Prop) :
    CommonLaw cue outcome ↔
    ∀ w v x y, cue w x = cue v y → outcome w x → outcome v y := by
  constructor
  · intro ⟨_,h⟩ w v x y eq a
    apply (h v y).mp
    rw [← eq]
    exact (h w x).mpr a
  · intro h
    have ok : AffinityTest (fun p : W × X => cue p.1 p.2)
        (fun p => outcome p.1 p.2) :=
      affinityByRule (fun i j => h i.1 j.1 i.2 j.2)
    obtain ⟨r,test⟩ := ok
    exact ⟨r,fun w x => test (w,x)⟩

theorem ruleInEachExperience :
    ∃ cue : Bool → Bool → Bool, ∃ out : Bool → Bool → Prop,
      (∀ w, AffinityTest (cue w) (out w)) ∧
      (∀ w, ∃ a b, out w a ∧ ¬ out w b) ∧ ¬ CommonLaw cue out := by
  refine ⟨fun _ x => x,fun w x => x = w,
    fun w => ⟨fun x => x = w,fun _ => Iff.rfl⟩,?_,?_⟩
  · intro w
    exact ⟨w,!w,rfl,by cases w <;> exact Bool.noConfusion⟩
  · intro h
    exact Bool.noConfusion ((oneRuleIff _ _).mp h true false true true rfl rfl)

/- A144–145。模态的时间规定。只在实存已经依时间给出的情形下，
   从一切时到这给定时再到某时。相容性并不要求任何时点已经实存。
   “一切时”也不是对一切可能经验情形的量化。 -/
theorem modalTimes {T : Type} {compatible existsAt : T → Prop}
    (t : T) (licensed : ∀ s, existsAt s → compatible s) :
    ((∀ s, existsAt s) → existsAt t) ∧
    (existsAt t → ∃ s, compatible s) :=
  ⟨fun all => all t,fun now => ⟨t,licensed t now⟩⟩

theorem timeAndModality :
    ∃ (compatible : Bool → Prop) (existsAt : Bool → Bool → Prop),
      (∀ w t, existsAt w t → compatible t) ∧
      (∀ t, existsAt true t) ∧ (∃ t, compatible t) ∧
      ¬ (∃ t, existsAt false t) ∧ ¬ Necessary (fun w => ∀ t, existsAt w t) :=
  ⟨fun _ => True,fun w _ => w = true,fun _ _ _ => True.intro,
   fun _ => rfl,⟨true,True.intro⟩,fun ⟨_,bad⟩ => Bool.noConfusion bad,
   fun h => Bool.noConfusion (h false true)⟩

/- A145、A161。把范畴按时间规定配到四组原理。量和质各给一个
   共同图式的说明，关系和模态另有逐项规定。组的配属本身不能决定
   组内逐格同一。用量栏对换再试 A79 与 A93 的不可替代要求。 -/
inductive TemporalAspect where
  | series | content | order | scope

def aspect : Category → TemporalAspect
  | .unity | .plurality | .totality => .series
  | .reality | .negation | .limitation => .content
  | .substance | .causality | .community => .order
  | .possibility | .existence | .necessity => .scope

def switchQuantity : Category → Category
  | .unity => .totality
  | .totality => .unity
  | c => c

theorem groupIsNotSlot :
    Mirrors (fun f => switchQuantity (category f)) (fun c => rowOf (switchQuantity c)) ∧
    (∀ f, aspect (switchQuantity (category f)) = aspect (category f)) ∧
    switchQuantity (category .universal) ≠ category .universal ∧
    ¬ Indispensable (fun _ : Unit => True)
      (fun _ c => aspect c = .series) (fun c => c = .unity) :=
  ⟨⟨by intro f; cases f <;> rfl,by intro c; cases c <;> rfl⟩,
    by intro f; cases f <;> rfl,
    Category.noConfusion,fun h => Category.noConfusion (h () True.intro .totality rfl)⟩

/- 若分辨特征在每一组内真能区分各格，组与特征合用便可使旧有
   配位成为唯一候选。逆向表明恰是哪些区分不能省去。 -/
theorem distinguishWithinGroup {D : Type} (feature : Category → D)
    (compareSlot : DecidableEq Category) :
    (∀ c d, aspect c = aspect d → feature c = feature d → c = d) ↔
    (∀ candidate : Function → Category,
      (∀ f, aspect (category f) = aspect (candidate f)) →
      (∀ f, feature (category f) = feature (candidate f)) →
      ∀ f, category f = candidate f) := by
  refine ⟨fun h candidate grouped marked f => h _ _ (grouped f) (marked f),?_⟩
  intro unique c d groupEq markEq
  letI : DecidableEq Category := compareSlot
  let alternative := fun f => if category f = c then d else category f
  have respects : ∀ {S : Type} (test : Category → S), test c = test d →
      ∀ f, test (category f) = test (alternative f) := by
    intro S test agree f
    dsimp only [alternative]
    by_cases h : category f = c
    · rw [if_pos h,h,agree]
    · rw [if_neg h]
  have alt := unique alternative (respects aspect groupEq) (respects feature markEq) (rowOf c)
  dsimp only [alternative] at alt
  rw [if_pos (tableCheck.2 c),tableCheck.2 c] at alt
  exact alt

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

/- A147。一个不再作别项谓词的主词位置可分别配上常住和暂时的
   承担者。保留同一逻辑位置并不确定其持续。 -/
theorem bareSubject :
    ∃ (subject : Bool → Prop) (present : Bool → Bool → Prop),
      (∀ x, subject x) ∧ (∀ x, ∃ t, present x t) ∧
      ¬ FormCriterion subject (fun x => ∀ t, present x t) := by
  let present := fun x t : Bool => x = true ∨ t = true
  refine ⟨fun _ => True,present,fun _ => True.intro,fun _ => ⟨true,Or.inr rfl⟩,?_⟩
  intro h
  have a := (formCriterionIff _ _).mp h true false rfl (fun _ => Or.inl rfl) false
  exact a.elim Bool.noConfusion Bool.noConfusion

/- A148–149。没有更普遍的对象知识可作大前提，仍可回查
   否定它是否使认识对象的任何途径都不可能。此举须以对象
   可认识为前件；不由空域中的无反例推出实存。 -/
theorem firstPrinciple {X R : Type} {possible : X → Prop}
    {route : X → R → Prop} {claim : X → Prop}
    (start : ∀ x, possible x → ∃ r, route x r)
    (collapse : ∀ x, ¬ claim x → ∀ r, ¬ route x r)
    (stable : ∀ x, ¬ ¬ claim x → claim x) :
    ∀ x, possible x → claim x := by
  intro x hx
  obtain ⟨r,h⟩ := start x hx
  exact stable x (fun no => collapse x no r h)

/- A150–154。按正负标志分别表示概念，分析限于已经包含的标志。
   与其相合的描述若存在，就不会同时肯定、否定同一标志。
   未定标志则可在不改动已给规定的情形下分作两种延伸。 -/
def Accord {M : Type} (yes no d : M → Prop) :=
  Fits yes d ∧ ∀ m, no m → ¬ d m

theorem bothAnalyticUses {M : Type} {yes no d : M → Prop}
    (fits : Accord yes no d) :
    (∀ m, yes m → ¬ no m) ∧
    (∀ m, yes m → d m) ∧ (∀ m, no m → ¬ d m) :=
  ⟨fun m p q => fits.2 m q (fits.1 m p),fits⟩

theorem syntheticFork {M : Type} {yes no : M → Prop} {m : M}
    (consistent : ∀ a, yes a → ¬ no a) (notYes : ¬ yes m) (notNo : ¬ no m) :
    ∃ a b, Accord yes no a ∧ Accord yes no b ∧ a m ∧ ¬ b m := by
  refine ⟨fun x => yes x ∨ x = m,yes,⟨fun _ h => Or.inl h,?_⟩,
    ⟨fun _ h => h,fun x n y => consistent x y n⟩,Or.inr rfl,notYes⟩
  intro x n p
  rcases p with y | e
  · exact consistent x y n
  · exact notNo (e ▸ n)

/- A152–153。一个人的两项时间规定分属不同论元。作为主词概念
   已有标志的“不学”，在每个实例上直接排除“有学”。 -/
theorem unlearned :
    (∀ P : Prop, ¬ (P ∧ ¬ P)) ∧
    (∃ learned : Bool → Prop, ¬ learned false ∧ learned true) ∧
    (∀ man learned : Bool → Prop, ∀ x, (man x ∧ ¬ learned x) → ¬ learned x) :=
  ⟨fun _ h => h.2 h.1,⟨fun t => t = true,Bool.noConfusion,rfl⟩,fun _ _ _ h => h.2⟩

/- A155–158。判断需统一，表象须能综合，显象的给予与内感官
   时间条件的关联承接前论。把经验的条件转到对象上，须同时说明：
   对象可在某段经验中呈现，且条件是关于这段经验中所呈现的对象。
   仅有经验这一活动的属性，并不满足后一要求。 -/
def Presented {E X : Type} (possible : E → Prop) (shows : E → X → Prop) (x : X) :=
  ∃ e, possible e ∧ shows e x

theorem experienceToObject {E X : Type} (possible : E → Prop)
    (shows : E → X → Prop) (condition : X → Prop) :
    (∀ e, possible e → ∀ x, shows e x → condition x) ↔
    (∀ x, Presented possible shows x → condition x) :=
  ⟨fun h x ⟨e,p,s⟩ => h e p x s,fun h e p x s => h x ⟨e,p,s⟩⟩

theorem transferNeedsRelevance :
    ∃ (possible condition : Bool → Prop) (shows : Bool → Bool → Prop),
      (∀ e, possible e → condition e) ∧ (∀ e, possible e → ∃ x, shows e x) ∧
      (∃ x, Presented possible shows x ∧ ¬ condition x) :=
  ⟨fun e => e = true,fun x => x = true,fun e x => x = !e,
    fun _ h => h,fun e _ => ⟨!e,rfl⟩,⟨false,⟨true,rfl,rfl⟩,Bool.noConfusion⟩⟩

/- A158–162。以空时条件为例，分别核对“所有经验对象”
   和“作为外部被给予的对象”。对数学构造的普遍传递须有同一
   形式综合这一额外条件，绝不由经验中碰巧如此推广。 -/
theorem framedObjects {E X : Type} (s : Sensibility X) (possible : E → Prop)
    (shows : E → X → Prop) (given : ∀ e, possible e → ∀ x, shows e x → s.given x) :
    ∀ x, Presented possible shows x → Framed s x :=
  (experienceToObject possible shows _).mp (fun e pe _ h => forms s (given e pe _ h))

theorem conditionalNecessity :
    ∃ event related : Bool × Bool → Prop,
      Necessary (fun w => event w → related w) ∧
      (∃ w, event w) ∧ ¬ Necessary related ∧ (∃ w, related w ∧ ¬ event w) :=
  ⟨fun w => w.1 = true ∧ w.2 = true,fun w => w.1 = true,
    fun _ h => h.1,⟨(true,true),rfl,rfl⟩,fun h => Bool.noConfusion (h (false,true)),
    ⟨(true,false),rfl,fun h => Bool.noConfusion h.2⟩⟩

/- A162–163，接旧 extensive。只要每个新增部分确有正量，部分
   合成在每一步严格增加。若任意允许零段，累加恒等式仍真却无严格进展。
   论及的是构造某段，未把纯粹空间或时间的整体拼自先给的点。 -/
theorem positiveExtension (parts : Nat → Nat) (a n : Nat)
    (positive : 0 < parts (a+n)) :
    SumOfParts parts a < SumOfParts parts (a+(n+1)) := by
  change SumOfParts parts a < SumOfParts parts (a+n) + parts (a+n)
  have e := extensive parts a n
  have h : SumOfParts parts a ≤ SumOfParts parts (a+n) := by
    rw [e]
    exact Nat.le_add_right _ _
  exact Nat.lt_of_le_of_lt h (Nat.lt_add_of_pos_right positive)

theorem noProgress (a n : Nat) :
    SumOfParts (fun _ => 0) a = SumOfParts (fun _ => 0) (a+(n+1)) := by
  rw [equalParts,equalParts,Nat.mul_zero,Nat.mul_zero]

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

/- A166–171。单次把握到一个度和有无限可减弱性相容。取
   逐级减弱的标准样本 d₀、d₁、……，用 none 表示全无。
   相邻两样本间未设别的样本，借此测出无最小正度证明的限度。 -/
def fainter : Option Nat → Option Nat → Prop
  | none, none => False
  | none, some _ => True
  | some _, none => False
  | some i, some j => j < i

theorem noMinimumYetGap :
    (¬ ∃ d, fainter none d ∧ ∀ c, fainter none c → c = d ∨ fainter d c) ∧
    fainter (some 1) (some 0) ∧
    ¬ ∃ c, fainter (some 1) c ∧ fainter c (some 0) := by
  refine ⟨noLeastIntensity fainter none ?_ ?_,Nat.zero_lt_succ 0,?_⟩
  · intro x y
    cases x <;> cases y
    · exact fun h => False.elim h
    · exact fun _ n => n
    · exact fun h => False.elim h
    · exact fun h => Nat.not_lt_of_ge (Nat.le_of_lt h)
  · intro x p
    cases x with
    | none => exact False.elim p
    | some n => exact ⟨some (n+1),True.intro,Nat.lt_succ_self _⟩
  · intro ⟨c,h,g⟩
    cases c with
    | none => exact h
    | some i => exact Nat.not_lt_of_ge (Nat.le_of_lt_succ h) g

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

/- A171，回查 A143。就算量的顺序在任意两度之间有中间度，
   一段变化也未必经过中间度。时间索引域任意，只要求有切分。
   因果作用的其他条件仍待第二类比。 -/
theorem jump {D T : Type} {a c b : D} (cut : T → Bool)
    (left : ∃ t, cut t = false) (right : ∃ t, cut t = true)
    (l : c ≠ a) (r : c ≠ b) :
    ∃ course : T → D, (∃ t, course t = a) ∧ (∃ t, course t = b) ∧
      ¬ ∃ t, course t = c := by
  obtain ⟨s,u⟩ := left
  obtain ⟨t,v⟩ := right
  refine ⟨fun i => if cut i then b else a,⟨s,by simp [u]⟩,⟨t,by simp [v]⟩,?_⟩
  intro ⟨i,h⟩
  change (if cut i then b else a) = c at h
  cases e : cut i with
  | false => rw [e] at h; exact l h.symm
  | true => rw [e] at h; exact r h.symm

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

/- A173–176。取两个等大的小区，附加总读数可加的假设。均匀而弱的
   充实与较强而有一处空的分布可给出同一读数。把每处的强度固定
   才能借总量恢复占据数，此处只在这个模型中验证。 -/
def twoRegions (v : Nat × Nat) := v.1 + v.2
def noVoid (v : Nat × Nat) := 0 < v.1 ∧ 0 < v.2

theorem equalVolume :
    ¬ FormCriterion twoRegions noVoid ∧
    (∀ k m n : Nat, 0 < k → k * m = k * n → m = n) := by
  refine ⟨?_,fun _ _ _ h eq => Nat.mul_left_cancel h eq⟩
  intro h
  have full := (formCriterionIff _ _).mp h (1,1) (2,0) rfl
    ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩
  exact Nat.lt_irrefl 0 full.2

/- A175–176。只给强度而不给感觉的种类，可使相同强度伴有
   不同经验性质。这一检验采取 A167、175 关于质只能经验给出的读法；
   1781 A176、1787 B218 印 a priori，AA IV 121、III 158 作 a posteriori。 -/
theorem degreeNotQuality :
    ∃ degree : Bool × Nat → Nat,
      (∀ x, 0 < degree x) ∧ ¬ FormCriterion degree (fun x => x.1 = true) := by
  refine ⟨fun x => x.2 + 1,fun _ => Nat.zero_lt_succ _,?_⟩
  intro h
  exact Bool.noConfusion ((formCriterionIff _ _).mp h (true,0) (false,0) rfl rfl)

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

/- 对照例。用「含有起点并对一切后继条件封闭」测试一种很弱的
总体读法。即使所有这样的条件都被收在一个域内，也不能推出域内有
无条件的终项。把整个域当作已给对象是另一步，例中未予辩护。 -/
theorem closureWithoutLast :
    (∀ domain : Nat → Prop, domain 0 → (∀ n, domain n → domain (n+1)) →
      (∀ n, domain n) ∧ (∀ bound, ∃ n, domain n ∧ bound < n)) ∧
    ¬ (∃ n, Unconditioned (fun i j : Nat => j = i+1) n) := by
  refine ⟨?_,fun ⟨n,h⟩ => h ⟨n+1,rfl⟩⟩
  intro domain starts closed
  have contains : ∀ n, domain n := by
    intro n
    induction n with
    | zero => exact starts
    | succ n ih => exact closed n ih
  exact ⟨contains,fun bound => ⟨bound+1,contains _,Nat.lt_succ_self _⟩⟩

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

/- 同一表象里保留一个属质料的项。只凭这一项无法规定纯粹意志。
若改成先由感觉所判的善立法，连允许加上另一项后仍要求原先的
感觉条件也会丧失普遍效力。 -/
theorem retainedObject :
    ∃ (c : Preface.Account Unit Bool Ground) (content : Ground → Prop),
      Universal c.rule.valid ∧ Carries c content ∧
      (∃ x, OnlyMatter c content x) ∧ ¬ Carries c (OnlyMatter c content) ∧
      ¬ (∀ x, content x → c.legislates x) := by
  let c := Deduction.sameForm (fun _ _ => True)
  let content := fun _ : Ground => True
  have r : Preface.RationalForm c := fun _ h _ a => Ground.noConfusion (h.symm.trans a)
  have law : Universal c.rule.valid := fun _ _ => True.intro
  have t := lawWithin c r law content
  exact ⟨c,content,law,t.2.2 (fun _ _ => True.intro),⟨.matter,True.intro,rfl⟩,
    t.2.1,fun h => t.2.1 ⟨.matter,⟨True.intro,rfl⟩,h _ True.intro⟩⟩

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

theorem restrictedWhole :
    ∃ kind : (Part → Prop) → Prop,
      (∀ x, kind x → AdmissibleParts x) ∧
      Consummate kind (fun x => x = .virtue) ∧
      ¬ (∃ x, kind x ∧ x .virtue ∧ x .happiness) := by
  let kind := fun x : Part → Prop => AdmissibleParts x ∧ (∀ p, x p → p = .virtue)
  exact ⟨kind,fun _ h => h.1,⟨⟨supremeAndWhole.2.1,fun _ h => h⟩,fun _ k _ => k.2⟩,
    fun ⟨_,k,_,h⟩ => Part.noConfusion (k.2 _ h)⟩

/- 第 199 页。先固定两个都需要幸福、也都配享幸福的人。两个份额
均为正，但有别。Bool 只为各份额和受领者编号，不把德性和幸福置于
同一数轴。让份额交换而不改变库存。每人有份、总量不变、按人配称
是三个不同判断。适合哪一份由 due 给出，形式化不生产配称尺度。 -/
def Fitting {P D : Type} (due gift : P → D) := ∀ a, gift a = due a

theorem impartialityAndProportion {D : Type} (positive : D → Prop)
    (low high : D) (l : positive low) (h : positive high) (different : low ≠ high) :
    ∃ due grant swap : Bool → D,
      (∀ x, positive (grant x) ∧ positive (swap x)) ∧
      (∀ share, (∃ a, grant a = share) ↔ (∃ b, swap b = share)) ∧
      Fitting due grant ∧ ¬ Fitting due swap := by
  let due := fun x : Bool => if x then high else low
  let swap := fun x : Bool => due (!x)
  have positiveDue : ∀ x, positive (due x) := by
    intro x
    cases x with
    | false => exact l
    | true => exact h
  refine ⟨due,due,swap,fun x => ⟨positiveDue x,positiveDue (!x)⟩,?_,
    fun _ => rfl,fun fit => different (fit true)⟩
  intro share
  constructor
  · rintro ⟨a,e⟩
    exact ⟨!a,by cases a <;> exact e⟩
  · rintro ⟨b,e⟩
    exact ⟨!b,e⟩

end PhilosophyLean.KantCritiques.KpV.Dialectic

namespace PhilosophyLean.KantCritiques.KpV.Connection

open Dialectic
variable {A I W X D S : Type}

/- 第 199–203 页。两派之争由康德叙述。把准则所追求的两项保留
下来，调换其从属关系，便可检验从相同材料推相同实践原则是否有效。
这里以「甲服从乙」记录根据的次序，无意主张两派都保留了独立的两项。 -/
def AppearsIn (r : Part → Part → Prop) (a : Part) := ∃ b, r a b ∨ r b a

theorem samePartsDifferentOrder :
    ∃ r s : Part → Part → Prop,
      (∀ x, AppearsIn r x ∧ AppearsIn s x) ∧
      (∀ x, Unconditioned r x ↔ x = .virtue) ∧
      (∀ x, Unconditioned s x ↔ x = .happiness) ∧
      ¬ (∀ x y, r x y ↔ s x y) := by
  let reverse := fun x y => Requires y x
  refine ⟨Requires,reverse,?_,supremeAndWhole.1,?_,?_⟩
  · intro x
    cases x with
    | virtue => exact ⟨⟨.happiness,.inr ⟨rfl,rfl⟩⟩,⟨.happiness,.inl ⟨rfl,rfl⟩⟩⟩
    | happiness => exact ⟨⟨.virtue,.inl ⟨rfl,rfl⟩⟩,⟨.virtue,.inr ⟨rfl,rfl⟩⟩⟩
  · intro x
    cases x with
    | virtue =>
      exact ⟨fun k => False.elim (k ⟨.happiness,rfl,rfl⟩),fun e => Part.noConfusion e⟩
    | happiness => exact ⟨fun _ => rfl,fun _ ⟨_,k⟩ => Part.noConfusion k.2⟩
  · intro same
    exact Part.noConfusion ((same .happiness .virtue).mp ⟨rfl,rfl⟩).1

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

/- 同一具体技术、同一效果不足以识别动机。以合规行为作一种
极少的输入。借用前文的例证，实际证明输入相同而要求不同。选用
Worth 只表示有无道德价值，不把它当作测量幸福数量的函数。 -/
theorem outwardDeeds :
    ¬ ∃ report : Deed → Prop, FromData Deed.conforms report ∧
      (∀ x, report x ↔ Worth x) := by
  obtain ⟨x,y,h,k,yes,no⟩ := exercises True True.intro
  rintro ⟨report,natural,correct⟩
  have value := (correct x).mpr yes
  rw [natural x y (h.trans k.symm)] at value
  exact no ((correct y).mp value)

/- 第 75、166–167、205、214–215 页。「尽可能贡献」仍有可能只给出
行动。把身体条件、行为、配称区别开来。复用间接义务模型，构造
所有实际被要求的行动都有必要手段而配称仍无实例的情形。 -/
theorem contributionAndResult :
    ∃ (p : Project Bool) (o : Order Bool) (contributes able : Bool → Prop),
      Need p contributes ∧ Need p able ∧
      (∃ w, p.speculative w ∧ able w ∧ ¬ contributes w) ∧
      (∀ w, contributes w → o.natural w ∧ o.virtuous w) ∧
      ¬ (∃ w, p.speculative w ∧ Complete o w) := by
  let acts := fun w : Bool => w = true
  let able := fun _ : Bool => True
  let o : Order Bool := ⟨acts,fun _ => False,fun _ => True,fun _ => False⟩
  have action : Need possibleOrders acts := fun _ h => h
  have extra : ∃ w, possibleOrders.speculative w ∧ able w ∧ ¬ acts w :=
    ⟨false,True.intro,True.intro,Bool.noConfusion⟩
  have means := Elucidation.indirectRequirement possibleOrders acts able action
    (fun _ _ => True.intro) extra
  exact ⟨possibleOrders,o,acts,able,action,means.1,extra,fun _ h => ⟨True.intro,h⟩,
    fun ⟨_,_,c⟩ => c.2⟩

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

/- 删去作者必要性。全部其余记录保持不变，包括不靠作者这一谓词
所表达的自然失配。形式上容许一个无作者的配称实例，说明为什么
只规定“若有作者则配称”不能支持第 225 页的反向推论。 -/
theorem mediationNotYetRequired :
    ∃ o : Order Bool, Need possibleOrders (Complete o) ∧
      ¬ NaturalNecessity o ∧
      (∀ w, o.throughAuthor w → o.virtuous w → o.adequate w) ∧
      (∃ w, possibleOrders.admissible w ∧ Complete o w ∧ ¬ o.throughAuthor w) ∧
      ¬ Need possibleOrders o.throughAuthor := by
  let o : Order Bool := {distribution with throughAuthor := fun _ => False}
  have need : Need possibleOrders (Complete o) := PracticalObject.highestAfterLaw.2.1
  exact ⟨o,need,twoRanges.1,fun _ h _ => False.elim h,
    ⟨true,rfl,need true rfl,fun h => h⟩,fun h => h true rfl⟩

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

theorem noFirstIncentive (prior : Prop) (joy : Nat → Prop)
    (requires : ∀ n, joy n → ByPromise prior joy n) :
    (∀ n, ByPromise prior joy n ↔ prior) ∧ (¬ prior → ∀ n, ¬ joy n) := by
  have fixed : ∀ n, ByPromise prior joy n ↔ prior := by
    intro n
    induction n with
    | zero => exact Iff.rfl
    | succ n ih =>
      exact ⟨fun h => ih.mp (h.elim id (requires n)),fun h => Or.inl (ih.mpr h)⟩
  exact ⟨fixed,fun no n h => no ((fixed n).mp (requires n h))⟩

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

theorem indistinguishableImpulse :
    ∃ (d : Bool → Deed) (impulse : Bool → Prop),
      (∀ b, (d b).conforms ∧ impulse b) ∧
      ¬ KrV.Settled (fun b c => (impulse b ↔ impulse c) ∧
        (d b).conforms = (d c).conforms) (fun b => Worth (d b)) := by
  obtain ⟨x,y,a,b,yes,no⟩ := exercises True True.intro
  let d := fun flag : Bool => if flag then x else y
  refine ⟨d,fun _ => True,?_,KrV.separates (u := true) (v := false)
    ⟨Iff.rfl,a.trans b.symm⟩ yes no⟩
  intro flag
  cases flag with
  | true => exact ⟨yes.1,True.intro⟩
  | false => exact ⟨show y.conforms from b.symm ▸ True.intro,True.intro⟩

/- 第 212–214、228–229 页。能排除倾向作为动机，不排除受到牵动。
给一个明确情形，合律的意志规定对需要的改变保持不变，主体仍受
影响。满足了倾向与否会变。用它检验能否把这样的自由当作全然无欲
无求或实际得福，未把消极自足定义成某个快乐的强度。 -/
theorem affectedStillFree :
    ∃ (d : Deed) (affected satisfied : Bool → Prop),
      Worth d ∧ Independent d.motive ∧ (∀ b, affected b) ∧
      (∃ b, satisfied b) ∧ (∃ b, ¬ satisfied b) ∧
      ¬ (∀ b, Independent d.motive → ¬ affected b) ∧
      ¬ (∀ b, Worth d → satisfied b) := by
  obtain ⟨x,_,_,_,value,_⟩ := exercises True True.intro
  have free := (reciprocal x.determined).mp value.2
  exact ⟨x,fun _ => True,fun b => b = true,value,free,fun _ => True.intro,
    ⟨true,rfl⟩,⟨false,Bool.noConfusion⟩,fun h => h true free True.intro,
    fun h => Bool.noConfusion (h false value)⟩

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

/- 若只分别排除每个要求和理论矛盾，两个要求合在一起仍可能空。
这是对旧模型 consistent 与 noConflict 两项输入的检验。 -/
theorem separateCompatibility :
    ∃ (theory : Bool → Prop) (q : Bool → Bool → Prop),
      (∀ i, ∃ w, theory w ∧ q i w) ∧
      ¬ ∃ p : Project Bool, (∀ w, p.speculative w ↔ theory w) ∧ ∀ i, Need p (q i) := by
  refine ⟨fun _ => True,fun i w => w = i,fun i => ⟨i,True.intro,rfl⟩,?_⟩
  rintro ⟨p,_,all⟩
  obtain ⟨w,a⟩ := p.consistent
  exact Bool.noConfusion ((all false w a).symm.trans (all true w a))

/- 理论许可和共同一致仍不能挑出道德律的实践任务。固定理论范围，
让许可域分别只迎合彼此冲突的两种愿望。
这也是对第 217、257–259 页有关倾向的检验。 -/
theorem arbitraryRestriction :
    ∃ f : Bool → Project Bool,
      (∀ i w, (f i).speculative w) ∧
      (∀ i, Need (f i) (fun w => w = i)) ∧
      ¬ (∀ i, Need (f i) (Complete distribution)) := by
  let f := fun i : Bool =>
    (⟨fun w => w = i,fun _ => True,⟨i,rfl⟩,fun _ _ => True.intro⟩ : Project Bool)
  exact ⟨f,fun _ _ => True.intro,fun _ _ h => h,
    fun all => Bool.noConfusion (all false false rfl).2⟩

end PhilosophyLean.KantCritiques.KpV.Primacy

namespace PhilosophyLean.KantCritiques.KpV.Progression

variable {W : Type}

/- 第 219–223 页及第 222–223 页注。用有限要求的序号测试进展。
「每一要求终于达到」比存续强，又与「某一时刻全部达到」有别。
自然数只是对日益严格的测试编号。没有给德性赋分，也没有把上帝
看见整列的单一理智直观解释为推演。 -/
def EventuallyAll (met : Nat → Nat → Prop) :=
  ∀ test, ∃ n, ∀ m, n ≤ m → met test m

def AllAtOnce (met : Nat → Nat → Prop) := ∃ n, ∀ test, met test n

theorem neverAtOneTime :
    ∃ met : Nat → Nat → Prop, EventuallyAll met ∧
      (∀ n, ∃ k, ¬ met k n) ∧ ¬ AllAtOnce met := by
  let met := fun k n : Nat => k ≤ n
  have lacks : ∀ n, ∃ k, ¬ met k n :=
    fun n => ⟨n+1,Nat.not_succ_le_self n⟩
  exact ⟨met,fun k => ⟨k,fun _ h => h⟩,lacks,
    fun ⟨n,h⟩ => Nat.not_succ_le_self n (h (n+1))⟩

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

/- 同一人格一直存在，任何长的一段已达项目也可以保持不失，
却从某一阶段起不再增加。延长观察期不能保证将来不停止。 -/
theorem plateau (limit : Nat) :
    ∃ met : Nat → Nat → Prop, Continuance progressModel true ∧
      (∀ k n, n ≤ limit → (met k n ↔ k ≤ n)) ∧
      (∀ k n m, met k n → n ≤ m → met k m) ∧ ¬ EventuallyAll met := by
  let met := fun k n : Nat => k ≤ n ∧ k ≤ limit
  have live := (postulates highestModel (fun _ _ => True.intro)).1 true rfl
  refine ⟨met,live,fun _ _ h => ⟨And.left,fun a => ⟨a,Nat.le_trans a h⟩⟩,
    fun _ _ _ h k => ⟨Nat.le_trans h.1 k,h.2⟩,?_⟩
  intro all
  obtain ⟨n,h⟩ := all (limit+1)
  exact Nat.not_succ_le_self limit (h n (Nat.le_refl _)).2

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

/- 第 225、252 页。分配要区分所有确实在配得上有别的情形。
这是否要求无所不知，取决于一切差异是否都能在某个所需的判断上
显出。以一族处境判断 tests 作检验。不能从准确分配直接导出这种
分辨力必须及于一切事实。 -/
def Separates {T : Type} (tests : T → X → D) :=
  ∀ x y, (∀ test, tests test x = tests test y) → x = y

theorem requiredInsight {T : Type} (observes : X → S) (tests : T → X → D)
    (sensitive : Separates tests)
    (available : ∀ t, ∃ award, FromData observes award ∧ Fitting (tests t) award) :
    ∀ x y, observes x = observes y → x = y := by
  intro x y same
  apply sensitive
  intro t
  exact (exactFromData observes (tests t)).mp (available t) x y same

theorem unexaminedFact :
    ∃ (observes : Bool × Bool → Bool) (tests : Bool → Bool × Bool → Bool),
      (∀ t, ∃ award, FromData observes award ∧ Fitting (tests t) award) ∧
      (∀ b, ∃ x, observes x = b) ∧ ¬ Separates tests ∧
      ¬ (∀ x y, observes x = observes y → x = y) := by
  let observes := fun x : Bool × Bool => x.1
  let tests := fun t : Bool => fun x : Bool × Bool => if t then x.1 else !x.1
  have enough : ∀ t, ∃ award, FromData observes award ∧ Fitting (tests t) award := by
    intro t
    apply (exactFromData observes (tests t)).mpr
    intro x y e
    change x.1 = y.1 at e
    change (if t then x.1 else !x.1) = (if t then y.1 else !y.1)
    rw [e]
  have no : ¬ (∀ x y, observes x = observes y → x = y) :=
    fun h => Bool.noConfusion (congrArg Prod.snd (h (true,false) (true,true) rfl))
  exact ⟨observes,tests,enough,fun b => ⟨(b,true),rfl⟩,
    fun all => no (requiredInsight observes tests all enough),no⟩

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

/- 第 249–251 页。以有限的比较范围为例，设同一个被考察世界在
所有已比较者中最好。若在范围外仍可补入更好的世界，这一结论无法
扩大到所有可能世界。这是对经验比较能力的检验，不预设必有一个
更好的实在世界。 -/
def Best (better : Nat → Prop) := ∀ n, ¬ better n

theorem comparisonIncomplete (bound : Nat) :
    ∃ better : Bool → Nat → Prop,
      (∀ b n, n ≤ bound → ¬ better b n) ∧
      ¬ KrV.Settled (fun b c => ∀ n, n ≤ bound → (better b n ↔ better c n))
        (fun b => Best (better b)) := by
  let better := fun b n => bound < n ∧ b = true
  have none : ∀ b n, n ≤ bound → ¬ better b n :=
    fun _ _ h k => Nat.not_lt_of_ge h k.1
  refine ⟨better,none,KrV.separates (u := false) (v := true) ?_ ?_ ?_⟩
  · intro n h
    exact ⟨fun m => False.elim (none _ _ h m),fun m => False.elim (none _ _ h m)⟩
  · exact fun _ k => Bool.noConfusion k.2
  · exact fun best => best (bound+1) ⟨Nat.lt_succ_self _,rfl⟩

/- 概念的规定相同并不保证有实际相应者。把是否实有交给另一
谓词，是把第 250 页存在判断的综合性作为语义前提。 -/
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

/- 第 260–263 页。用第一批判中「只凭共同理论根据的推论」
取代单纯全称判词。设理论根据不能分辨两种同样配称的解释。
对实践所需可有信念，同时推不出作者的存在，也推不出其否定。
没有在这里把采取信念本身设成义务。 -/
theorem rationalFaith (base : ((Bool × Bool) → Prop) → Prop)
    (stable : ∀ q, base q → KrV.Settled (fun u v => u.2 = v.2) q)
    (given : ∀ q, base q → q (true,true)) :
    KrV.Faith (Need Author.byPracticalInterest Author.ways.throughAuthor)
      (KrV.Argument base Author.ways.throughAuthor) ∧
    ¬ KrV.Argument base (fun w => ¬ Author.ways.throughAuthor w) := by
  have h := KrV.polemic (r := fun u v : Bool × Bool => u.2 = v.2)
    (q := Author.ways.throughAuthor) (u := (true,true)) (v := (false,true))
    stable given rfl rfl rfl Bool.noConfusion
  exact ⟨⟨Author.subjectivelyNecessary.1,h.1⟩,h.2⟩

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

theorem certaintyAlone :
    ∃ (knows : Bool → Prop) (scene : Bool → Deed),
      (∀ x, knows x ∧ (scene x).conforms) ∧
      (∃ x, Worth (scene x)) ∧ (∃ x, ¬ Worth (scene x)) := by
  obtain ⟨x,y,_,b,yes,no⟩ := exercises True True.intro
  refine ⟨fun _ => True,fun k => if k then x else y,?_,⟨true,yes⟩,⟨false,no⟩⟩
  intro k
  cases k with
  | true => exact ⟨True.intro,yes.1⟩
  | false => exact ⟨True.intro,show y.conforms from b.symm ▸ True.intro⟩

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

/- 第 57–58 页。两个样本在两端的取值不同，仍可有同一中点和均数。
   只检验以机械类比推出“必有差异”的尝试。 -/
theorem differentSamplesSameMean (n : Nat) (positive : 0 < n) :
    150 ≠ 160 ∧ 190 ≠ 180 ∧
    Finality.MechanicalMean 150 190 n n 170 ∧ Finality.MechanicalMean 160 180 n n 170 ∧
    ∀ m, Finality.MechanicalMean 150 190 n n m → m = 170 := by
  have eq := (Finality.midpointCriterion 150 n n (d := 20) (by decide)).mpr rfl
  refine ⟨by decide,by decide,eq,
    (Finality.midpointCriterion 160 n n (d := 10) (by decide)).mpr rfl,?_⟩
  intro m h
  exact Nat.mul_left_cancel (Nat.lt_of_lt_of_le positive (Nat.le_add_right n n))
    (Eq.trans (Eq.symm h) eq)

/- 第 65 页。离散排序的补设。给出一个可行比例、名次上界及对每个
   等级能否取到的判定，由归纳得到最优者。上界只限于排序，比例集合
   可以无限。用可判定条件将搜索代价和存在性前提交代在明处。 -/
theorem attained {fit : S → Prop} {rank : S → Nat} (one : ∃ p, fit p)
    (test : ∀ n, Decidable (∃ p, fit p ∧ rank p = n))
    (bound : Nat) (cap : ∀ p, fit p → rank p ≤ bound) :
    ∃ p, Proportion.Best fit rank p := by
  induction bound with
  | zero =>
    obtain ⟨p,h⟩ := one
    exact ⟨p,h,fun q g => Nat.le_trans (cap q g) (Nat.zero_le _)⟩
  | succ n ih =>
    cases test (n+1) with
    | isTrue hit =>
      obtain ⟨p,h,e⟩ := hit
      exact ⟨p,h,fun q g => Nat.le_trans (cap q g) (Nat.le_of_eq e.symm)⟩
    | isFalse miss =>
      apply ih
      intro p h
      exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (cap p h) (fun e => miss ⟨p,h,e⟩))

/- 不必把一切较差方案之间的比较也强加给每位判断者。只要求首位
   不被超过，另需并列者给出相同的感受。感受用一个共同谓词表达
   仍是实质补设。 -/
theorem commonTop {fit : A → S → Prop} {rank : A → S → Nat}
    {felt : S → Prop} {pivot : A} {p : S} (best : Proportion.Best (fit pivot) (rank pivot) p)
    (domain : ∀ a q, fit pivot q ↔ fit a q)
    (top : ∀ a q, fit pivot q → rank pivot q ≤ rank pivot p → rank a q ≤ rank a p)
    (ties : ∀ a q, fit a q → rank a p = rank a q → (felt p ↔ felt q)) :
    (∀ a, Proportion.Best (fit a) (rank a) p) ∧
    ∀ a b q r, Proportion.Best (fit a) (rank a) q →
      Proportion.Best (fit b) (rank b) r → (felt q ↔ felt r) := by
  have shared : ∀ a, Proportion.Best (fit a) (rank a) p := by
    intro a
    refine ⟨(domain a p).mp best.1,?_⟩
    intro q h
    have h' := (domain a q).mpr h
    exact top a q h' (best.2 q h')
  have through : ∀ a q, Proportion.Best (fit a) (rank a) q → (felt p ↔ felt q) :=
    fun a q h => ties a q h.1 (Nat.le_antisymm (h.2 _ (shared a).1) ((shared a).2 _ h.1))
  exact ⟨shared,fun a b q r h g => (through a q h).symm.trans (through b r g)⟩

/- 低于首位的次序可以颠倒。给两人、三个可行方案的例子。 -/
def ranking (judge : Bool) : Option Bool → Nat
  | none => 2
  | some q => Proportion.PersonalRank judge q

theorem sharedTopDifferentOrder :
    (∀ a, Proportion.Best (fun _ => True) (ranking a) none) ∧
    ranking false (some true) < ranking false (some false) ∧
    ranking true (some false) < ranking true (some true) := by
  refine ⟨?_,by decide,by decide⟩
  intro a
  refine ⟨True.intro,?_⟩
  intro p _
  cases p with
  | none => exact Nat.le_refl _
  | some b => cases a <;> cases b <;> decide

/- §22 第 66–67 页。若把调节性要求理解为能形成一致，则不能把
   每人各有一条可行路径直接合为有一个共同可达的状态。
   这也不穷尽康德关于构成原则、调节原则的选择。 -/
theorem individualAndCommonPossibility :
    ∃ (canReach : Bool → Bool → Prop),
      (∀ a, ∃ s, canReach a s) ∧ ¬ ∃ s, ∀ a, canReach a s :=
  ⟨fun a s => a = s,fun a => ⟨a,rfl⟩,fun ⟨_,h⟩ =>
    Bool.noConfusion ((h false).trans (h true).symm)⟩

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

theorem singularity :
    ∃ (c : Bool → Unit) (norm : Unit → Bool → Prop),
      (∀ i j, c i = c j) ∧ Claim c norm true ∧ ¬ Claim c norm false := by
  let c := fun _ : Bool => ()
  let norm := fun (_ : Unit) (x : Bool) => x = true
  exact ⟨c,norm,fun _ _ => rfl,claimAtOneObject (conditions := c) (norm := norm) (a := true) (fun _ _ => rfl) rfl,
    fun all => Bool.noConfusion (all false)⟩

/- 风暴中的海洋。若在形式相同的两次遭遇中，只有一人已有理念且
   确实作此运用，以形式作唯一输入便不足以重建这种心境。以“具有
   理念”为必要条件，未推出凡已有理念者皆会这样评判。 -/
theorem occasionNotGround {form : W → X} {prepared moved : W → Prop}
    {u v : W} (same : form u = form v)
    (needs : ∀ w, moved w → prepared w) (yes : moved u) (no : ¬ prepared v) :
    ¬ ∃ rule : X → Prop, ∀ w, moved w ↔ rule (form w) := by
  intro h
  exact no (needs _ ((Finality.classificationCriterion form moved).mp h u v same yes))

/- 第 74、77 页。“亦可无形式”只排除有界形式为必要条件。
   让是否想到总体随情形变化，不能把无界性本身当作充分条件。 -/
theorem unboundedAlone :
    ∃ (bounded unbounded whole : Bool → Prop),
      (∀ w, ¬ bounded w ∧ unbounded w) ∧
      (∃ w, unbounded w ∧ whole w) ∧
      ¬ KrV.Settled (fun a b => (bounded a ↔ bounded b) ∧
        (unbounded a ↔ unbounded b)) (fun w => unbounded w ∧ whole w) :=
  ⟨fun _ => False,fun _ => True,fun w => w = true,fun _ => ⟨id,True.intro⟩,
    ⟨true,True.intro,rfl⟩,KrV.separates (u := true) (v := false) ⟨Iff.rfl,Iff.rfl⟩
      ⟨True.intro,rfl⟩ (fun h => Bool.noConfusion h.2)⟩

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

/- 保留完全相同的把握和总括、对不适合的感受及不快，单靠这些
   仍未给出法则角色。反例让理性要求受承认与否发生变化。 -/
theorem sameLimitDifferentJudgment (span : Nat) :
    ∃ (cap : Bool → Nat) (pain law joy : Bool → Prop),
      (∀ w, pain w ↔ Inadequate (Together (cap w))) ∧
      (∀ w, joy w ↔ pain w ∧ law w) ∧
      pain true ∧ pain false ∧
      ¬ KrV.Settled (fun u v => cap u = cap v ∧ (pain u ↔ pain v)) joy := by
  let law := fun w => w = true
  let p := Inadequate (Together span)
  have h : p := (cannotMeetDemand span).2.1
  refine ⟨fun _ => span,fun _ => p,law,fun w => p ∧ law w,
    fun _ => Iff.rfl,fun _ => Iff.rfl,h,h,?_⟩
  exact KrV.separates (u := true) (v := false)
    ⟨rfl,Iff.rfl⟩ ⟨h,rfl⟩ (fun x => Bool.noConfusion x.2)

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

theorem capacityAndExercise :
    ∃ (p : Power) (possible : Bool → Bool → Prop) (steadfast : Bool → Prop),
      Dynamic p ∧ (∀ w, ∃ v, possible w v ∧ steadfast v) ∧
      ¬ KrV.Settled (fun u v => ∀ t, possible u t ↔ possible v t) steadfast := by
  obtain ⟨p,_,ok,_⟩ := powerWithoutFear
  exact ⟨p,fun _ _ => True,fun w => w = true,ok,
    fun _ => ⟨true,True.intro,rfl⟩,KrV.separates (u := true) (v := false)
      (fun _ => Iff.rfl) rfl Bool.noConfusion⟩

/- 第 106–108 页。即使外在举止能够准确识别为俯伏，也无法仅凭
   这种举止区分畏惧与出于自我检验的谦卑。两个内在态度是重建
   设置的可能情形，不充作跨群体调查。 -/
theorem sameGesture :
    ∃ (gesture : Bool → Unit) (fear reverence : Bool → Prop),
      (∀ w, fear w ↔ ¬ reverence w) ∧
      ¬ ∃ rule : Unit → Prop, ∀ w, reverence w ↔ rule (gesture w) := by
  refine ⟨fun _ => (),fun w => ¬ w = true,fun w => w = true,fun _ => Iff.rfl,?_⟩
  exact Sublime.occasionNotGround (u := true) (v := false) (prepared := fun w => w = true)
    rfl (fun _ => id) rfl Bool.noConfusion

/- §§29、30。合乎理念的规定可要求于每个人，而实际感受须有教养
   准备。两层区分以规范关系和当前感受的不同谓词表示。 -/
def Conditional (requirement verdict : A → Prop) :=
  ∀ a, requirement a → verdict a

theorem entitledAssent {entitled ought : A → Prop}
    (conditional : Conditional entitled ought) (each : ∀ a, entitled a) :
    ∀ a, ought a := fun a => conditional a (each a)

theorem cultivationAndClaim :
    ∃ (apt cultivated receptive ought : Bool → Prop),
      (∀ a, apt a) ∧ (∀ a, receptive a ↔ apt a ∧ cultivated a) ∧
      Conditional apt ought ∧ (∀ a, ought a) ∧ receptive true ∧ ¬ receptive false := by
  obtain ⟨p,q,good,threat,sameSafe,sameFear,bad⟩ := powerWithoutFear
  have no : ¬ q.receptive := fun h =>
    bad ⟨threat ▸ good.1,sameSafe ▸ good.2.1,sameFear ▸ good.2.2.1,h⟩
  let ready := fun a : Bool => (if a then p else q).receptive
  refine ⟨fun _ => True,ready,ready,fun _ => True,fun _ => True.intro,
    fun _ => ⟨fun h => ⟨True.intro,h⟩,And.right⟩,fun _ => id,?_,good.2.2.2,no⟩
  exact entitledAssent (entitled := fun _ => True) (fun _ => id) (fun _ => True.intro)

end PhilosophyLean.KantCritiques.KU.Might

namespace PhilosophyLean.KantCritiques.KU.Exposition

variable {A C W X : Type}

/- 总注第 113 页用 unmittelbar，第 74 页用 indirecte。试以排除
   规定概念与经过不快为两种关系。若一律用同一中介关系，二说在有
   不快时即不相容。 -/
theorem immediacyDistinguished {viaConcept viaPain : X → Prop} {x : X}
    (direct : ¬ viaConcept x) (negative : viaPain x) :
    ¬ (∀ y, viaPain y → viaConcept y) ∧
    ¬ ∃ single : X → Prop,
      (∀ y, single y ↔ viaPain y) ∧ (∀ y, single y ↔ viaConcept y) := by
  refine ⟨fun h => direct (h x negative),?_⟩
  intro ⟨_,p,c⟩
  exact direct ((c x).mp ((p x).mpr negative))

/- 第 117–118 页。目的适合只作必要的排除条件。两个对象皆不抵触
   目的，一美一不美，足见必要条件不单独给出赞同。 -/
theorem negativeConstraint :
    ∃ (compatible beautiful : Option Bool → Prop),
      (∀ x, beautiful x → compatible x) ∧
      (∃ y, ¬ compatible y) ∧
      ¬ KrV.Settled (fun x y => compatible x ↔ compatible y) beautiful := by
  let c : Option Bool → Prop := fun x => x ≠ none
  let b : Option Bool → Prop := fun x => x = some true
  have yes : c (some true) := by intro h; cases h
  have other : c (some false) := by intro h; cases h
  refine ⟨c,b,fun _ h => h.symm ▸ yes,⟨none,fun h => h rfl⟩,?_⟩
  exact KrV.separates (u := some true) (v := some false)
    ⟨fun _ => other,fun _ => yes⟩ rfl (fun h => Bool.noConfusion (Option.some.inj h))

/- 第 119–122 页。两种心境都能被审美地判为崇高，一者因激情
   阻碍审思而不获理性赞同，另一者坚定遵循准则并获赞同。 -/
theorem enthusiasmAndConstancy {sublime reflective rational : W → Prop}
    {ardent calm : W} (first : sublime ardent) (second : sublime calm)
    (blind : ¬ reflective ardent) (needed : ∀ w, rational w → reflective w)
    (yes : rational calm) :
    ¬ KrV.Settled (fun u v => sublime u ↔ sublime v) rational ∧
    ¬ (∀ w, sublime w → rational w) := by
  have no : ¬ rational ardent := fun h => blind (needed _ h)
  exact ⟨KrV.separates (u := calm) (v := ardent)
    ⟨fun _ => first,fun _ => second⟩ yes no,fun h => no (h _ first)⟩

/- 第 123–124 页。撤去一切有限图像与正面给出无限者并不等价。
   在有限尺度上每一个候选都不足，仍可指明它如何不足。 -/
theorem negativePresentation :
    (∀ s, ∃ n, ¬ Estimate.Together s n) ∧
    ¬ ∃ s, ∀ n, Estimate.Together s n :=
  ⟨fun s => ⟨s+1,(Discord.cannotMeetDemand s).2.2 _ (Nat.lt_succ_self _)⟩,
   fun ⟨s,p⟩ => (Discord.cannotMeetDemand s).2.1 p⟩

/- 第 126–129 页。即使同一身体反应规律能解释所有实际个案，
   仍可将它与不同规范配对。以既有的两种一致赞同情形为例。
   不以这个反例否认生理说明，也不由此推出唯一的先天原则。 -/
theorem psychologicalLaw :
    ∃ (body : Bool → Bool → Bool) (effect : Bool → Prop),
      (∀ w a i, (Proportion.UnanimityTrial w).actual a () i ↔ effect (body a i)) ∧
      ¬ KrV.Settled (fun u v => ∀ a i, (Proportion.UnanimityTrial u).actual a () i ↔
        (Proportion.UnanimityTrial v).actual a () i)
        (fun w => Exemplary (Proportion.UnanimityTrial w) ()) :=
  ⟨fun _ _ => true,fun b => b = true,fun _ _ _ => ⟨fun _ => rfl,fun _ => True.intro⟩,
    Proportion.unanimityIsInsufficient.2.2.2⟩

/- §§29–30，对读 §39。普遍的意志条件只能传给从该条件确能获得
   的评判关系。要向所有人提出此一要求，还须他们本应在此场合
   顾及道德禀赋。两处桥梁均独列。 -/
theorem willAndJudgment {hasWill ready heed fits entitled : A → Prop}
    (all : ∀ a, hasWill a) (basis : ∀ a, hasWill a → ready a)
    (duty : ∀ a, ready a → heed a) (caseFit : ∀ a, ready a → fits a)
    (bridge : ∀ a, heed a → fits a → entitled a) : ∀ a, entitled a := by
  refine Might.entitledAssent (entitled := ready) ?_ ?_
  · exact fun a h => bridge a (duty a h) (caseFit a h)
  · exact fun a => basis a (all a)

/- 就某项表象能否作这样的运用，意志的普遍条件可以不变而个案
   有别。这里检验上项 caseFit，绝不把判断的实际发生作为许可条件。 -/
theorem occasionStillMatters :
    ∃ (ready : Bool → Prop) (fits : Bool → Bool → Prop),
      (∀ a, ready a) ∧ (∀ a b x, fits a x ↔ fits b x) ∧
      (∀ a, ready a → fits a true) ∧ ¬ ∀ a, ready a → fits a false :=
  ⟨fun _ => True,fun _ x => x = true,fun _ => True.intro,fun _ _ _ => Iff.rfl,
    fun _ _ => rfl,fun h => Bool.noConfusion (h true True.intro)⟩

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

/- §33，AA V 284。异议可以使人重审。即使批评家援引规则，能否迫使人
赞同仍是另一问题。hundredVoices 固定所有赞誉，沿用两个人快感不同的例子。
它只排除从相同报告读出不同人的实际快感。§34，AA V 286 还要求批评家
通过实例说明认识能力如何配合。 -/
theorem hundredVoices (n : Nat) :
    ∃ (t : Taste Bool Unit Unit) (praise : Bool → Fin n → Prop),
      Common t ∧ Exemplary t () ∧ (∀ a i, praise a i) ∧
      ¬ KrV.Settled (fun a b => ∀ i, praise a i ↔ praise b i)
        (fun a => t.actual a () true) := by
  obtain ⟨t,common,pure,_,all,no⟩ := disinterestAndDissent
  exact ⟨t,fun _ _ => True,common,all,fun _ _ => True.intro,
    KrV.separates (u := true) (v := false) (fun _ => Iff.rfl) pure.1 no⟩

/- §38 第 149 页脚注、第 150 页附注。一项归摄失败与另一项正确
   同在一个模型，普遍许可保留为对每个正确个案有效的条件命题。 -/
theorem mistakenApplication :
    ∃ t : Taste Bool Bool Unit, Common t ∧
      (∀ a x, Pure t a x → (t.actual a x false → Accounted t a x) → Exemplary t x) ∧
      (∀ x, Pure t true x) ∧ Exemplary t true ∧ ¬ Exemplary t false ∧
      ¬ Accounted t true false := by
  let t : Taste Bool Bool Unit :=
    ⟨fun _ _ _ => True,fun _ => (),fun _ x => x = true,fun _ _ => False,
      fun _ _ => False,fun _ _ => False⟩
  have c : Common t := fun _ _ => rfl
  have pure : ∀ x, Pure t true x := fun _ => ⟨True.intro,Iff.rfl,id,id,id⟩
  have no : ¬ Exemplary t false := fun h => Bool.noConfusion (h true)
  exact ⟨t,c,fun _ _ p right => (deduction c p right).1,pure,
    (deduction c (pure true) (fun _ => Or.inr (Or.inr (Or.inr rfl)))).1,no,
    fun h => no ((deduction c (pure false) (fun _ => h)).1)⟩

/- §39 第 151 页。嗅觉有无、具体感质、是否快适。用部分函数记录
   缺失。两个主体可以同有此官能而感质不同，两个主体可有同一
   感质而愉悦相反。模型只证明条件的可分。 -/
theorem smellAndPleasure :
    ∃ (smell : Option (Bool × Bool) → Option Bool) (like : Option (Bool × Bool) → Prop),
      (∃ a, smell a = none) ∧
      (∃ a b, smell a = some true ∧ smell b = some false) ∧
      ¬ KrV.Settled (fun a b => smell a = smell b) like := by
  let smell := fun x : Option (Bool × Bool) => x.map Prod.fst
  let like := fun x : Option (Bool × Bool) => x.map Prod.snd = some true
  refine ⟨smell,like,⟨none,rfl⟩,⟨some (true,true),some (false,true),rfl,rfl⟩,?_⟩
  exact KrV.separates (u := some (true,true)) (v := some (true,false)) rfl rfl
    (fun h => Bool.noConfusion (Option.some.inj h))

/- §40 第 155–159 页。想到所有可能立场并抽去偶然限制。
   对固定形式，把私人条件的变换列为关系。若每个条件都可沿这种
   变换从一个基点到达，逐步不变即得只依形式的规则。 -/
theorem enlargedStandpoint {change : P → P → Prop} {base : P}
    (reachable : ∀ p, ∃ n, KrV.Steps change base n p)
    {judge : F → P → Prop}
    (respects : ∀ f p q, change p q → (judge f p ↔ judge f q)) :
    ∃ rule : F → Prop, ∀ f p, judge f p ↔ rule f := by
  have walk : ∀ f n p, KrV.Steps change base n p → (judge f base ↔ judge f p) := by
    intro f n p path
    induction path with
    | beginAt => exact Iff.rfl
    | more _ edge ih => exact ih.trans (respects _ _ _ edge)
  apply (Finality.formOnlyCriterion judge base).mp
  intro f p q
  obtain ⟨n,h⟩ := reachable p
  obtain ⟨m,g⟩ := reachable q
  exact (walk f n p h).symm.trans (walk f m q g)

theorem actualOpinionsTooFew :
    ∃ (judge : Unit → Bool → Prop) (heard : Bool → Prop),
      (∃ p, heard p) ∧ (∀ p q, heard p → heard q → (judge () p ↔ judge () q)) ∧
      ¬ Finality.FormOnly judge := by
  let h := fun p : Bool => p = true
  refine ⟨fun _ => h,h,⟨true,rfl⟩,fun _ _ p q => ⟨fun _ => q,fun _ => p⟩,?_⟩
  exact fun all => Bool.noConfusion ((all () true false).mp rfl)

end PhilosophyLean.KantCritiques.KU.SelfJudgment

namespace PhilosophyLean.KantCritiques.KU.Interest

variable {A X C W : Type}

/- §§40–41。给定纯鉴赏与正确归摄，用两种后续情形表示兴趣可有
   可无。兴趣只就这里固定的判断者及对象而说。 -/
theorem furtherInterest {t : Taste A X C} {a : A} {x : X}
    (shared : Common t) (pure : Pure t a x)
    (caseOK : t.actual a x false → Accounted t a x) :
    ∃ (later : Bool → A → X → Prop), (∀ w, Exemplary t x ∧ Disinterested t a x ∧
      (later w a x ↔ w = true)) ∧ later true a x ∧ ¬ later false a x := by
  let added : Bool → A → X → Prop := fun w _ _ => w = true
  obtain ⟨general,present,neutral⟩ := subsequentInterest shared pure caseOK (added true) rfl
  exact ⟨added,fun _ => ⟨general,neutral,Iff.rfl⟩,present,Bool.noConfusion⟩

/- §42 第 164–171 页。在同一件仿品上，改变相信其出自自然与否。
   发现仿造可使直接兴趣消失，但纯鉴赏是否随之改变仍有两种结果。
   两列分别回应第 165 页的人造花与第 170 页的夜莺举例。 -/
theorem discoveredImitation :
    ∃ (natural believed direct : Bool → Prop) (pleased : Bool → Bool → Prop),
      (∀ t, ¬ natural t) ∧ (∀ t, direct t → believed t) ∧
      direct true ∧ ¬ believed false ∧ ¬ direct false ∧
      (∀ w, pleased w true) ∧ pleased true false ∧ ¬ pleased false false ∧
      ¬ KrV.Settled (fun u v => ∀ t, (direct t ∧ pleased u t) ↔ (direct t ∧ pleased v t))
        (fun w => pleased w false) := by
  let pleasure := fun w t : Bool => t = true ∨ w = true
  have no : ¬ pleasure false false := fun h => h.elim Bool.noConfusion Bool.noConfusion
  refine ⟨fun _ => False,fun t => t = true,fun t => t = true,pleasure,fun _ => id,
    fun _ => id,rfl,Bool.noConfusion,Bool.noConfusion,fun _ => Or.inl rfl,Or.inr rfl,no,?_⟩
  exact KrV.separates (u := true) (v := false)
    (fun _ => ⟨fun h => ⟨h.1,Or.inl h.1⟩,fun h => ⟨h.1,Or.inl h.1⟩⟩) (Or.inr rfl) no

/- 第 167–168 页。道德兴趣若使人关切自然的迹象，并不能仅凭
   此方向反推。反模型令同一自然迹象有两种兴趣来源。 -/
theorem signCannotBeReversed :
    ∃ (moral other interested : Bool → Prop),
      (∀ a, interested a ↔ moral a ∨ other a) ∧
      (∀ a, moral a → interested a) ∧ ¬ (∀ a, interested a → moral a) ∧
      ¬ KrV.Settled (fun a b => interested a ↔ interested b) moral := by
  let i := fun a : Bool => a = true ∨ a = false
  have yes : i true := Or.inl rfl
  have alt : i false := Or.inr rfl
  exact ⟨fun a => a = true,fun a => a = false,i,fun _ => Iff.rfl,
    fun _ => Or.inl,fun h => Bool.noConfusion (h false alt),
    KrV.separates (u := true) (v := false) ⟨fun _ => alt,fun _ => yes⟩ rfl Bool.noConfusion⟩

theorem markUnderExclusion {moral other interested : A → Prop}
    (explain : ∀ a, interested a → moral a ∨ other a) :
    (∀ a, interested a → moral a) ↔ (∀ a, interested a → other a → moral a) := by
  constructor
  · exact fun all a h _ => all a h
  · exact fun only a h => (explain a h).elim id (only a h)

/- 第 171–174 页。掌握全部说明书不保证手艺。以可能的制作程序
   和实际会做的步骤建模。讲清楚所需每一步而独缺一步的本领，
   就能作见证。此处例证不主张康珀实际的技术水平。 -/
def CanMake {S : Type} (plans : X → S → Prop) (available : S → Prop) :=
  ∃ x, ∀ s, plans x s → available s

theorem knowingAndDoing {S : Type} {plan : X → S → Prop} {knows does : S → Prop}
    (complete : CanMake plan knows)
    (missing : ∀ x, ∃ s, plan x s ∧ ¬ does s) :
    CanMake plan knows ∧ ¬ CanMake plan does ∧
    ∃ s, knows s ∧ ¬ does s := by
  obtain ⟨x,all⟩ := complete
  obtain ⟨s,h,no⟩ := missing x
  refine ⟨⟨x,all⟩,?_,s,all s h,no⟩
  intro ⟨y,work⟩
  obtain ⟨step,need,absent⟩ := missing y
  exact absent (work step need)

/- 第 174–178 页。作品能实现构想必须满足工艺条件。两件同样合规
   的作品评价仍可有别。复用已建立的分类判准排除这一条规则。 -/
theorem disciplineNotSufficient {made skill beautiful : X → Prop}
    (required : ∀ x, made x → skill x) {u v : X} (first : made u) (second : made v)
    (yes : beautiful u) (no : ¬ beautiful v) :
    ¬ KrV.Settled (fun x y => skill x ↔ skill y) beautiful ∧
    ¬ (∀ x, skill x → beautiful x) :=
  ⟨KrV.separates (u := u) (v := v)
      ⟨fun _ => required v second,fun _ => required u first⟩ yes no,
    fun h => no (h v (required v second))⟩

end PhilosophyLean.KantCritiques.KU.Interest

namespace PhilosophyLean.KantCritiques.KrV.Analogies1781

open APath1781 Principles1781

/- A176–178 与 B 文本第 6118–6170 行。A 以显象实存的时间关系为主语，
   B 以经验须表象知觉的必然联结为主语。以下取一个待规定的关系。
   场合 e 的一组知觉所指向的显象情形为 refers e。若已明确地以同一
   法则检验二者，且经验判断切中对象，规则才可来回传递。逆向还须
   每个纳入讨论的情形都能给出。只检验规则适用的范围，不从形式化
   的全称量词推出规则的先天来源，也未把符合规则等同于表象其必然性。 -/
theorem analogiesTransfer {E O K : Type} (refers : E → O)
    (form : O → K) (rule : K → Prop) (holds : O → Prop) (judged : E → Prop)
    (correct : ∀ e, judged e ↔ holds (refers e))
    (available : ∀ x, ∃ e, refers e = x) :
    (∀ x, rule (form x) ↔ holds x) ↔
    (∀ e, rule (form (refers e)) ↔ judged e) := by
  constructor
  · exact fun h e => (h _).trans (correct e).symm
  · intro h x
    obtain ⟨e,eq⟩ := available x
    rw [← eq]
    exact (h e).trans (correct e)

/- B 第 6123–6145 行。加强反例，使每个经验判断都有所指，且所有
   判断都切中所指。放入一个凭这一组经验永远不能给予的情形，就
   可能连同一形式下的真假一致也得不到。 -/
theorem outsidePossibleExperience :
    ∃ (give : Unit → Bool) (form : Bool → Unit) (holds : Bool → Prop),
      (∀ e, holds (give e)) ∧ FormCriterion (fun e => form (give e))
        (fun e => holds (give e)) ∧ ¬ FormCriterion form holds := by
  refine ⟨fun _ => true,fun _ => (),fun x => x = true,fun _ => rfl,
    ⟨fun _ => True,fun _ => ⟨fun _ => rfl,fun _ => True.intro⟩⟩,?_⟩
  intro h
  exact Bool.noConfusion ((formCriterionIff _ _).mp h true false rfl rfl)

/- A177，回读 A110–117。一个主体可以同时掌握两次不同的把握，
   而无法只凭先后这项共同标志确定对象的关系。若从统觉的统一
   推到法则另需论证。A177、B220 都印 allgemeinen，转录 angeben 有误。 -/
theorem unitedYetUndetermined :
    Together recordOfPast ∧
    ∀ {K : Type} (order : Nat → K), order 0 = order 1 →
      ¬ FormCriterion order (fun i => i = 0) := by
  refine ⟨ownerNotRule.1,?_⟩
  intro K order same test
  exact Nat.one_ne_zero ((formCriterionIff _ _).mp test 0 1 same rfl)

/- A178–179。月光例的“约”不能靠先天法则去掉。作可加的有限构造，
   可由份数和单位确定总读数；给定正单位，还能从总读数反求份数。
   单位本身与读数是否合用另属经验。 -/
theorem repeatedIllumination {unitSize : Nat} (pos : 0 < unitSize) (m n : Nat) :
    SumOfParts (fun _ => unitSize) m = SumOfParts (fun _ => unitSize) n ↔ m = n := by
  rw [equalParts,equalParts]
  exact ⟨Nat.mul_right_cancel pos,fun h => h ▸ rfl⟩

/- A179、B222 两印本均为给两项得第三项，AA IV 123、III 160–161 为
   给三得四。此处在自然数上取连比例 a : b = b : c，b = a*k，a 正。
   k 可为零，故严格说检验交叉乘积，不断言文本只有这一种解释。 -/
theorem proportionalThird (a k : Nat) (pos : 0 < a) :
    let b := a * k
    ∃ c, a * c = b * b ∧ ∀ d, a * d = b * b → d = c := by
  have eq : a * (k * (a * k)) = a * k * (a * k) := (Nat.mul_assoc _ _ _).symm
  exact ⟨k * (a * k),eq,fun _ h => Nat.mul_left_cancel pos (h.trans eq.symm)⟩

/- A179–180。关系的质按两个项是否同类来记。固定前三项与第一对的
   关系特征，求第四项。判准能排除一类候选，却不能确定哪一项及其量。
   反例让每个情形中的所求项都唯一，不靠同一情形内的歧义。 -/
def likeRelation (a b c d : Bool × Nat) := (a.1 = b.1 ↔ c.1 = d.1)

theorem searchForFourth (a b c : Bool × Nat) :
    ∃ fourth : Nat → Bool × Nat,
      (∀ w, likeRelation a b c (fourth w)) ∧
      (∃ excluded, ¬ likeRelation a b c excluded) ∧
      (∀ w v, (fourth w).1 = (fourth v).1) ∧
      ¬ FormCriterion (fun _ : Nat => (a,b,c)) (fun w => (fourth w).2 = 1) := by
  have distinct : c.1 ≠ !c.1 := fun h => (Bool.not_eq_self _).mp h.symm
  have miss : ∀ k : Bool, ¬ FormCriterion (fun _ : Nat => (a,b,c))
      (fun w => ((k,w) : Bool × Nat).2 = 1) :=
    fun k h => Nat.zero_ne_one ((formCriterionIff _ _).mp h 1 0 rfl rfl)
  by_cases h : a.1 = b.1
  · exact ⟨fun w => (c.1,w),fun _ => ⟨fun _ => rfl,fun _ => h⟩,
      ⟨(!c.1,0),fun iff => distinct (iff.mp h)⟩,fun _ _ => rfl,miss _⟩
  · exact ⟨fun w => (!c.1,w),fun _ =>
      ⟨fun e => False.elim (h e),fun e => False.elim (distinct e)⟩,
      ⟨(c.1,0),fun iff => h (iff.mpr rfl)⟩,fun _ _ => rfl,miss _⟩

/- A180–181。将“毋宁是把图式作为限制条件置于范畴之旁”落实成
   两个要求。只有合乎时间条件的实例才获准，非时间性的共同机能
   若已蕴涵此条件，才可在这批实例上单独使用。 -/
theorem schemaAsRestriction {X : Type} (function time : X → Prop) :
    (∀ x, function x ↔ (function x ∧ time x)) ↔
    (∀ x, function x → time x) :=
  ⟨fun h x f => ((h x).mp f).2,fun h x => ⟨fun f => ⟨f,h x f⟩,And.left⟩⟩

/- A182–183，B 第 6268–6321 行。时间本身不能被知觉。在只给出
   同一先后把握的试验中，让两个被把握者的时间位置有两种排法。
   加上一个始终在场的参照者，却不说明对象同它的关系，仍不能定时。 -/
def dating (w i : Bool) : Nat := if w && i then 1 else 0

theorem presenceNotDating :
    ∃ (record : Bool → Bool × Bool) (present : Bool → Nat → Unit → Prop),
      (∀ w t, present w t ()) ∧
      (∀ w, dating w false ≤ dating w true) ∧
      ¬ FormCriterion (fun w => (record w,present w))
        (fun w => dating w false = dating w true) := by
  refine ⟨fun _ => (false,true),fun _ _ _ => True,fun _ _ => True.intro,
    fun w => by cases w <;> exact Nat.zero_le _,?_⟩
  intro rule
  exact Nat.zero_ne_one ((formCriterionIff _ _).mp rule false true rfl rfl)

/- A183。将“相对于同一常住者”具体化为同一参照上的位置刻度。
   若两个刻度都忠实表示先后，各自的先后必相同。相同刻度值按
   同时来解释，允许不同事物同时。单给序关系不固定时长的数值。 -/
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

theorem durationNeedsScale :
    ∃ p q : Nat → Nat, (∀ x y, p x < p y ↔ q x < q y) ∧
      q 1 - q 0 ≠ p 1 - p 0 := by
  refine ⟨id,fun i => i+i,?_,by decide⟩
  intro x y
  exact ⟨fun h => Nat.add_lt_add h h,
    fun h => Nat.lt_of_not_ge (fun e => Nat.not_lt_of_ge (Nat.add_le_add e e) h)⟩

/- A182–184。把“实体常住”当作按图式认定者才称作实体的后果。
   每一规定都有某一承担者，再加上这个称名准则，仍未证明每项
   规定都属于常住者。这里有一项确实被经验称为实体，却有
   另一显象的规定不归属于任何这类承载者。 -/
theorem namingNotExistence :
    ∃ (present : Bool → Bool → Prop) (named : Bool → Prop) (ofWhat : Bool → Bool → Prop),
      (∀ x, named x ↔ ∀ t, present t x) ∧ (∃ x, named x) ∧
      (∀ d, ∃ t x, present t x ∧ ofWhat d x) ∧
      ¬ (∀ d, ∃ x, named x ∧ ofWhat d x) := by
  let p := fun t x : Bool => x = true ∨ t = true
  refine ⟨p,fun x => x = true,Eq,fun x =>
    ⟨fun h _ => Or.inl h,fun h => (h false).elim id Bool.noConfusion⟩,
    ⟨true,rfl⟩,fun d => ⟨true,d,Or.inr rfl,rfl⟩,?_⟩
  intro all
  obtain ⟨x,yes,h⟩ := all false
  exact Bool.noConfusion (h.trans yes)

/- A185、188–189，再检验 Sequences.shiftingAnchor。以自然数次序取样，
   某一候选者一旦不在场，此后也不再出现。给一张有限的候选者表，
   每一位要么常在，要么有一次不在；这是额外的可判分支。全部
   候选者都中断，便有一个时刻起全表皆空。候选者可以不止一个。 -/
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

/- A185–186。不断向将来延续仍可有开端。取正编号才出现的候选者。
   一位常住参照和任何两时都能共同定时，不能单独禁止别项生灭。 -/
theorem continuingAfterBirth :
    ∃ p : Nat → Bool → Prop, (∀ t, p t true) ∧
      (∀ i j, JointAnchor p i j) ∧
      (∀ x i j, p i x → i ≤ j → p j x) ∧
      p 1 false ∧ ¬ p 0 false :=
  ⟨fun t x => x = true ∨ 0 < t,fun _ => Or.inl rfl,
   fun _ _ => ⟨true,Or.inl rfl,Or.inl rfl⟩,
   fun _ _ _ h le => h.elim Or.inl (fun lt => Or.inr (Nat.lt_of_lt_of_le lt le)),
   Or.inr (Nat.zero_lt_succ _),fun h => h.elim Bool.noConfusion (Nat.lt_irrefl 0)⟩

/- A182、185，B 第 6263–6286 行。保留全部承载者的数值同一性；
   为每个承载者指定正量，仍允许读数变化。读数是否恰是实体量，
   恰好取决于还有什么原则把同一性传到量上。 -/
theorem identityAndQuantum :
    ∃ (carrier : Nat → Unit → Unit) (amount : Nat → Unit → Nat),
      (∀ i j s, carrier i s = carrier j s) ∧
      (∀ i s, 0 < amount i s) ∧
      ¬ (∀ i j s, amount i s = amount j s) :=
  ⟨fun _ _ => (),fun i _ => i+1,fun _ _ _ => rfl,
    fun _ _ => Nat.zero_lt_succ _,fun h => Bool.noConfusion (congrArg
      (fun n : Nat => n == 1) (h 0 1 ()))⟩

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

/- A186–187。逻辑上的分取是把规定与承载者分开考察。把规定配给
   一个在各时刻自存的主项，仍可有时具此规定，有时不具。依附项
   在逻辑上可充当讨论对象，不另增一个自存者。 -/
theorem determinationsVary :
    ∃ (bearer : Bool → Bool) (has : Bool → Bool → Prop),
      (∀ x, Review.substanceRole bearer x) ∧
      (∀ t x, has t x → has t (bearer x)) ∧
      (∀ t, has t true) ∧ bearer false ≠ false ∧
      has true false ∧ ¬ has false false := by
  let s := fun _ : Bool => true
  have roles : ∀ x, Review.substanceRole s x := by
    intro x
    cases x with
    | false => exact Or.inr ⟨Bool.noConfusion,rfl⟩
    | true => exact Or.inl rfl
  exact ⟨s,fun t x => x = true ∨ t = true,roles,
    fun _ _ _ => Or.inl rfl,fun _ => Or.inl rfl,Bool.noConfusion,
    Or.inr rfl,fun h => h.elim Bool.noConfusion Bool.noConfusion⟩

/- A187–188。以规定的出现或撤去辨认同一主体状态的变化。
   若前后都是正给出的状态，某一谓词从不成立变为成立，就能证明
   前后状态不同。只知后来的谓词成立，却不能先把主体的无当作
   先前同一主体的一个状态。 -/
theorem changeOfSubject {D : Type} (p : D → Prop) (a b : D)
    (first : ¬ p a) (last : p b) :
    a ≠ b ∧ Review.changed (some false) (some true) ∧
      ¬ Review.changed none (some true) :=
  ⟨fun eq => first (eq.symm ▸ last),⟨false,true,rfl,rfl,Bool.noConfusion⟩,
    (Review.noCreation _).1⟩

/- A188。把一个新项系在先前已有且留存的项上，可能只说有它
   作为比较的参照。若据此认定新项是它的规定，还要求参照关系
   有归属规定的效力。将一个参照和一个新项放在同一条时间线上。 -/
theorem datedBesideAnother :
    ∃ (present : Nat → Bool → Prop) (belongs : Bool → Bool → Prop),
      (∀ t, present t true) ∧ present 1 false ∧ ¬ present 0 false ∧
      (∀ x, belongs x x) ∧ ¬ belongs false true := by
  obtain ⟨p,h,_,_,y,n⟩ := continuingAfterBirth
  exact ⟨p,Eq,h,y,n,fun _ => rfl,Bool.noConfusion⟩

/- A189–193，B 第 6443–6586 行。把一次综合如实记为一条顺序，
   与把它视为这个对象所容许的唯一顺序，输入不同。旧例 shipOrder
   保留先甲后乙，只有船例不能在同一事件内倒过来。增加任何只由
   正向记录算得的细节，仍不能由此识别是否容许逆向。 -/
theorem onePassCannotDecide :
    ∃ order : Bool → Bool → Bool → Prop,
      (∀ w, order w false true) ∧
      ∀ {D : Type} (detail : Bool → D),
        (∀ v w, (order v false true ↔ order w false true) → detail v = detail w) →
        ¬ FormCriterion detail (fun w => ¬ order w true false) := by
  obtain ⟨o,_,_,all,_,_,openQ,_⟩ := Sequences.shipOrder
  refine ⟨o,all,?_⟩
  intro D detail same rule
  exact openQ (fun x y eq => (formCriterionIff _ _).mp rule x y (same x y eq))

/- A193–195、198–202。以前状态在某个描述下的共同条件作线索。
   给定发生的一例 x，问此例有无可重复使用的充分条件。条件可以
   是描述上的任意谓词，不能检查后果或暗查样本编号。若准许用
   全部描述作同一性检验，这等价于相同线索的所有场合都有该后果。 -/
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

/- A198 明列不能倒转及设定先前状态后该事件不能不来两件事。
   在两种续展中都排除倒序，容许一个特定后果只在其中一次出现。
   这不是反驳具备一切有关条件的因果律。检验的是仅靠定向及
   指定的前态描述，可否排除有分支的续展。 -/
theorem irreversibleBranch :
    ∃ (order : Bool → Nat → Nat → Prop) (before : Bool → Nat) (event : Bool → Prop),
      (∀ w, order w 0 1 ∧ ¬ order w 1 0) ∧
      (∀ w v i j, order w i j ↔ order v i j) ∧
      (∀ w v, before w = before v) ∧ event true ∧
      ¬ HasGround before event true ∧ ¬ FormCriterion before event := by
  let before := fun _ : Bool => 0
  let event := fun w => w = true
  have n : ¬ HasGround before event true :=
    fun h => Bool.noConfusion ((sufficientAt _ _ _).mp h false rfl)
  exact ⟨fun _ i j => i < j,before,event,
    fun _ => ⟨Nat.zero_lt_succ _,Nat.not_lt_zero _⟩,fun _ _ _ _ => Iff.rfl,
    fun _ _ => rfl,rfl,n,fun test => n ((allEventsRule _ _).mpr test true rfl)⟩

/- A194–195、198–200。先行条件可分辨得更细时，旧充分条件仍适用。
   对某个具体后果，要从粗描述恢复一项充分条件，就须所有保留
   粗描述的续展都落在这个后果上。此处不预先把细描述当作原因。 -/
theorem refinePrior {W K L : Type} (fine : W → L) (forget : L → K)
    (p : W → Prop) (x : W)
    (coarse : HasGround (fun w => forget (fine w)) p x) :
    HasGround fine p x := by
  obtain ⟨test,h,law⟩ := coarse
  exact ⟨fun a => test (forget a),h,law⟩

theorem conditionalYetSeveralCauses :
    ∃ (prior : Bool × Bool → Bool × Bool) (event : Bool × Bool → Prop),
      (∀ w, event w → HasGround prior event w) ∧
      (∃ u v, event u ∧ event v ∧ prior u ≠ prior v) ∧
      (∃ u, ¬ event u) ∧
      ¬ FormCriterion (fun w => (prior w).1) event ∧
      ¬ FormCriterion (fun w => (prior w).2) event := by
  let event := fun p : Bool × Bool => p.1 = true ∨ p.2 = true
  have no : ¬ event (false,false) := fun h => h.elim Bool.noConfusion Bool.noConfusion
  refine ⟨id,event,(allEventsRule _ _).mpr ⟨event,fun _ => Iff.rfl⟩,
    ⟨(true,false),(false,true),Or.inl rfl,Or.inr rfl,fun h => Bool.noConfusion
      (congrArg Prod.fst h)⟩,⟨(false,false),no⟩,?_,?_⟩
  · intro h
    exact no ((formCriterionIff _ _).mp h (false,true) (false,false) rfl (Or.inr rfl))
  · intro h
    exact no ((formCriterionIff _ _).mp h (true,false) (false,false) rfl (Or.inl rfl))

/- A195–196。比较已认作事件的材料可以晚于对规则的使用。同一组
   有限材料还容许另一条在此后失效的延展。此处只做相容性检验，
   未由明晰化的次序推出先天根据。 -/
theorem usedBeforeExplicit (n : Nat) :
    ∃ (works : Bool → Nat → Prop) (clear : Nat → Prop),
      (∀ w i, i ≤ n → works w i) ∧ ¬ clear n ∧ clear (n+1) ∧
      (∀ i, works true i) ∧ ¬ Necessary (fun w => ∀ i, works w i) := by
  obtain ⟨works,fit,all,gap⟩ := regularityGap n
  exact ⟨works,fun i => n < i,fit,Nat.lt_irrefl n,Nat.lt_succ_self n,all,gap⟩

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

/- A199–202。每个相邻位置都依规则被确定且该规则真正确定下一步
   的内容时，同一起点的两条续展逐项相合。只给时间次序不够，
   irreversibleBranch 已排除这种弱读法。刻度为任意有限步的编号。 -/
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

/- A205。每一项都是某种作用的主体，仍可能每项又有别项为根据。
   给每个编号的候选者一次在场，另一个更大的编号说明它的生灭。
   从活动直接认定最后主体，须排除此类回溯，或分开经验行动项和
   它的最终承载者。此处没有把作用根据的次序当成时间先后。 -/
theorem everyAgentDerivative :
    ∃ (acts altered : Nat → Nat → Prop) (present : Nat → Nat → Prop),
      (∀ x, SubjectOf acts x ∧ ∃ i, present x i) ∧
      (∀ x, ¬ (∀ i, present x i)) ∧
      (∀ x y, Underlies acts altered x y → x < y) ∧
      ∀ x n, ∃ y, Steps (Underlies acts altered) x n y := by
  let alter := fun e x : Nat => e = x+1
  -- 主体和它的作用共用一个编号，说明其生灭的另一项作用编号加一。
  let does := fun y e : Nat => y = e
  refine ⟨does,alter,Eq,fun x => ⟨⟨x,rfl⟩,⟨x,rfl⟩⟩,
    fun x h => Nat.ne_of_lt (Nat.lt_succ_self x) (h (x+1)),?_,?_⟩
  · intro x y edge
    obtain ⟨e,a,b⟩ := edge
    have h : y = x+1 := Eq.trans a b
    exact h.symm ▸ Nat.lt_succ_self x
  · exact fun x => indefinite (start := x)
      (fun _ y _ => ⟨y+1,y+1,rfl,rfl⟩)

/- A206，回查 A186。对在显象中作实体者禁止绝对生灭，不判决
   另一个领域中的存在依赖。模型让经验显现完全相同，依赖标记不同，
   未假定这两个领域共用同一种因果关系。 -/
theorem creationQuestion :
    ∃ (appears : Bool → Nat → Prop) (depends : Bool → Prop),
      (∀ w t, appears w t) ∧
      ¬ Settled (fun w v => ∀ t, appears w t ↔ appears v t) depends :=
  ⟨fun _ _ => True,fun w => w = true,fun _ _ => True.intro,
    separates (u:=true) (v:=false) (fun _ => Iff.rfl) rfl Bool.noConfusion⟩

/- A207 注。等间隔位置记录的差量只是示范运动状态的一种尺度。
   匀速的示例每次换位置而此量不变，一次改快就使它改变。 -/
def rate (x : Nat → Nat) (i : Nat) := x (i+1) - x i

theorem uniformMotion :
    (∀ i : Nat, i ≠ i+1 ∧ rate id i = 1) ∧
    (∃ x : Nat → Nat, x 0 = 0 ∧ x 1 = 1 ∧ rate x 0 < rate x 1) := by
  refine ⟨fun i => ⟨Nat.ne_of_lt (Nat.lt_succ_self _),Nat.add_sub_cancel_left _ _⟩,
    ⟨fun t => if t = 0 then 0 else t+t-1,rfl,rfl,by decide⟩⟩

/- A207–208。若 b 大于 a，前一状态中为零的是新增的 b−a。
   既有量 a 无须为零。自然数示例只复核记账，不表示连续度域。 -/
theorem incrementOverBase {a b : Nat} (positive : 0 < a) (rise : a < b) :
    a - a = 0 ∧ 0 < b - a ∧ a + (b - a) = b ∧ b - a ≠ b := by
  have eq := Nat.add_sub_of_le (Nat.le_of_lt rise)
  refine ⟨Nat.sub_self _,Nat.sub_pos_of_lt rise,eq,?_⟩
  intro h
  rw [h] at eq
  exact Nat.ne_of_gt positive (Nat.add_right_cancel (eq.trans (Nat.zero_add b).symm))

/- A171、207–210。检验“原因在整段中起作用”能否只解释成任一
   两个相异时刻间的量都有增长。用任意向上无端点的稠密时间序 T，
   把度排成一层接一层，每层内部复制 T。时间可以取连续直线。
   这里的度域只检验处处还有中间度，未假设序完备。 -/
def layers {T : Type} (lt : T → T → Prop) (x y : Nat × T) :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ lt x.2 y.2)

theorem intermediateLayers {T : Type} (lt : T → T → Prop)
    (dense : ∀ x y, lt x y → ∃ u, lt x u ∧ lt u y)
    (higher : ∀ x, ∃ y, lt x y) (x y : Nat × T) (h : layers lt x y) :
    ∃ u, layers lt x u ∧ layers lt u y := by
  cases h with
  | inl different =>
    obtain ⟨v,up⟩ := higher x.2
    exact ⟨(x.1,v),Or.inr ⟨rfl,up⟩,Or.inl different⟩
  | inr same =>
    obtain ⟨v,a,b⟩ := dense x.2 y.2 same.2
    exact ⟨(x.1,v),Or.inr ⟨rfl,a⟩,Or.inr ⟨same.1,b⟩⟩

/- 即使每个子区间都真有增长，前半落在第零层，后半落在第二层，
   第一层也完全被跳过。这比 A171 旧例的两段常值强。 -/
theorem growthWithOmission {T : Type} (lt : T → T → Prop)
    (cut : T → Bool) (a b : T) (ha : cut a = false) (hb : cut b = true)
    (ordered : ∀ x y, lt x y → cut x = true → cut y = true) :
    ∃ f : T → Nat × T, (∀ x y, lt x y → layers lt (f x) (f y)) ∧
      layers lt (f a) (1,a) ∧ layers lt (1,a) (f b) ∧
      ¬ ∃ t, f t = (1,a) := by
  let f := fun t => ((if cut t then 2 else 0), t)
  refine ⟨f,?_,Or.inl ?_,Or.inl ?_,?_⟩
  · intro x y h
    dsimp only [f]
    cases e : cut x with
    | false =>
      cases cut y with
      | false => exact Or.inr ⟨rfl,h⟩
      | true => exact Or.inl (Nat.zero_lt_succ 1)
    | true =>
      rw [ordered _ _ h e]
      exact Or.inr ⟨rfl,h⟩
  · dsimp only [f]
    rw [ha]
    exact Nat.zero_lt_succ _
  · dsimp only [f]
    rw [hb]
    exact Nat.lt_succ_self _
  · intro ⟨t,h⟩
    have n : (if cut t then 2 else 0) = (1 : Nat) := congrArg Prod.fst h
    cases e : cut t with
    | false => rw [e] at n; exact Nat.zero_ne_one n
    | true => rw [e] at n; exact Nat.zero_ne_one (Nat.succ.inj n.symm)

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

theorem insertedDegree :
    ∃ (take : Nat → Nat) (course : Nat → Nat),
      (∀ d, ∃ i, take i = d) ∧ take 0 = course 0 ∧ take 2 = course 2 ∧
      ¬ ∃ t, course t = take 1 := by
  let course := fun t : Nat => if t = 0 then 0 else 2
  refine ⟨id,course,fun d => ⟨d,rfl⟩,rfl,rfl,?_⟩
  rintro ⟨_ | t,h⟩
  · exact Nat.zero_ne_one h
  · exact Nat.zero_ne_one (Nat.succ.inj h.symm)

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

/- 两个发出信号的对象与同一接收者。观者可以按任一顺序查阅。
   两路信号都到达观者，仍无一条作用链从一个对象通到另一个。
   这只检验用双向巡看替代客观定时的读法，未排除别种真实中介。 -/
def toObserver (x y : Option Bool) := (∃ i, x = some i) ∧ y = none

theorem observerBetween :
    (∀ i, Influence toObserver (some i) none) ∧
    (∀ i j, i ≠ j → ¬ Influence toObserver (some i) (some j)) ∧
    (∃ survey : Bool → Bool → Prop, survey true false ∧ survey false true ∧
      ¬ ∀ x y, survey x y → Influence toObserver (some x) (some y)) := by
  have separate : ∀ i j, i ≠ j → ¬ Influence toObserver (some i) (some j) := by
    intro i j diff
    exact noPassage toObserver (fun x => x ≠ some j)
      (fun _ _ _ e h => Option.noConfusion (e.2.symm.trans h))
      (fun h => diff (Option.some.inj h)) (fun h => h rfl)
  exact ⟨fun i => ⟨0,.more .beginAt ⟨⟨i,rfl⟩,rfl⟩⟩,separate,
    ⟨Ne,Bool.noConfusion,Bool.noConfusion,fun h =>
      separate true false Bool.noConfusion (h true false Bool.noConfusion)⟩⟩

/- 若中介既能接收又能传递，那么可有双向作用而没有直接边。 -/
def relay (x y : Option Bool) := toObserver x y ∨ toObserver y x

theorem throughAMedium :
    (∀ i j, Influence relay (some i) (some j)) ∧
    (∀ i j, ¬ relay (some i) (some j)) := by
  constructor
  · intro i j
    have first : Influence relay (some i) none := ⟨0,.more .beginAt (Or.inl ⟨⟨i,rfl⟩,rfl⟩)⟩
    have last : Influence relay none (some j) := ⟨0,.more .beginAt (Or.inr ⟨⟨j,rfl⟩,rfl⟩)⟩
    exact continuedInfluence relay first last
  · intro i j h
    exact h.elim (fun e => Option.noConfusion e.2) (fun e => Option.noConfusion e.2)

/- A211 的命题以同时实存为条件，B 第 7003 行明限在空间中可被
   知觉为同时者。若不把经验范围之外的项排除，受限命题不足以
   支持无条件的外推。用两个关联者外加一个无从共同定时的候选项。 -/
theorem spatialRestriction :
    ∃ (sameTime seen link : Option Bool → Option Bool → Prop),
      (∀ x y, seen x y → sameTime x y) ∧
      (∃ x y, x ≠ y ∧ seen x y) ∧
      (∀ x y, seen x y → Influence link x y ∧ Influence link y x) ∧
      ¬ (∀ x y, sameTime x y → Influence link x y) := by
  let joint := fun x y : Option Bool => x ≠ none ∧ y ≠ none
  have direct : ∀ x y, joint x y → Influence joint x y :=
    fun _ _ h => ⟨0,.more .beginAt h⟩
  refine ⟨fun _ _ => True,joint,joint,fun _ _ _ => True.intro,
    ⟨some true,some false,fun h => Bool.noConfusion (Option.some.inj h),
      Option.noConfusion,Option.noConfusion⟩,
    fun x y h => ⟨direct x y h,direct y x ⟨h.2,h.1⟩⟩,?_⟩
  intro all
  exact noPassage joint (fun x => x ≠ none) (fun _ _ _ h => h.2)
    (a:=some true) (b:=none) Option.noConfusion (fun h => h rfl) (all _ _ True.intro)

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

/- 回到 B 第 6121–6145 行。已知知觉记录不足以在所给范围内分辨
   某一关系，且不能直接知觉时间。若再给出三种途径穷尽的条件，
   并且走第三途径就有一条由经验独立的论证，才能按前文的许可
   标准取得必然联结的根据。把表象联结理解到能给出论证这一步
   强于原文；不主张经验主体必须明确复述先验推理。 -/
theorem routeInB {W K : Type} (w : W) (record : W → K) (relation : W → Prop)
    (timeSeen : Prop) (L : (W → Prop) → Prop) (rule : W → Prop)
    (sound : ∀ p, L p → Necessary p)
    (blind : ¬ timeSeen)
    (apart : ∃ x y, record x = record y ∧ relation x ∧ ¬ relation y)
    (routes : timeSeen ∨ FormCriterion record relation ∨
       ∃ d : Ground w L (fun v => rule v ↔ relation v), d.Independent) :
    ∃ d : Ground w L (fun v => rule v ↔ relation v), d.RequiredThroughout := by
  obtain ⟨x,y,same,yes,no⟩ := apart
  rcases routes with h | h | ⟨d,ind⟩
  · exact False.elim (blind h)
  · exact False.elim (no ((formCriterionIff _ _).mp h x y same yes))
  · exact ⟨d,(Ground.sourceCriterion sound d).mpr ind⟩

/- A177、182、215。比较两个有确定位置的显象，先后和同时穷尽
   这两项的位置关系。常住却是同一个承担者如何跨不同位置存在。
   有一项可以跨两个相异时刻，和任一给定的两项同时并不冲突。 -/
theorem modesAndRelations {X : Type} (date : X → Nat) (a b : X) :
    (date a = date b ∨ date a < date b ∨ date b < date a) ∧
      (∃ p : Nat → Unit → Prop, Lasts p () ∧ p (date a) () ∧ p (date b) ()) := by
  refine ⟨?_,⟨fun _ _ => True,fun _ => True.intro,True.intro,True.intro⟩⟩
  cases Nat.lt_trichotomy (date a) (date b) with
  | inl h => exact Or.inr (Or.inl h)
  | inr h => exact h.elim Or.inl (fun h => Or.inr (Or.inr h))

/- A215–217，回查 A177。先验条件约束所有被承认为经验对象的实例，
   仍可让某一特殊的经验法则在不同材料中不同。用两种都能依法
   规定后继的系列作证。任意一边的规则都能延伸到整条序列，但
   不能在不知道具体规律时仅由共同起点推出下一个状态。 -/
def history (w : Bool) (i : Nat) := if w then i+i else i
def following (w : Bool) (x y : Nat) := y = x + (if w then 2 else 1)

theorem lawsOfNature :
    (∀ w x y z, following w x y → following w x z → y = z) ∧
    (∀ w i, following w (history w i) (history w (i+1))) ∧
    ¬ FormCriterion (fun w => history w 0) (fun w => history w 1 = 1) := by
  refine ⟨fun _ _ _ _ h g => Eq.trans h (Eq.symm g),?_,?_⟩
  · intro w i
    cases w with
    | false => exact rfl
    | true =>
      change (i+1) + (i+1) = (i+i)+2
      rw [Nat.add_succ,Nat.succ_add]
  · intro test
    exact Nat.zero_ne_one (Nat.succ.inj
      ((formCriterionIff _ _).mp test false true rfl rfl).symm)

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

theorem conditionedNotAbsolute :
    ∃ (real : Bool → Bool → Prop) (law : Bool → Bool → Prop),
      (∀ x y, law x y → Necessary (fun w => real w x → real w y)) ∧
      GivenNecessity real law true true ∧ ¬ Necessary (fun w => real w true) :=
  ⟨fun w _ => w = true,fun x y => x = false ∧ y = true,fun _ _ _ _ h => h,
    ⟨false,rfl,rfl,rfl⟩,fun h => Bool.noConfusion (h false)⟩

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

theorem homogeneousAlone :
    ∃ (spaceTime : Bool → Prop) (back : Bool → Bool → Prop),
      spaceTime false ∧ (∃ y, back false y) ∧
      (∀ x y, spaceTime x → back x y → spaceTime y) ∧
      (∀ y, back false y → Unconditioned back y) ∧
      ∃ y, KrV.Steps back false 1 y ∧ Unconditioned back y := by
  let b := fun x y : Bool => x = false ∧ y = true
  have stop : ∀ y, b false y → Unconditioned b y :=
    fun _ h ⟨_,k,_⟩ => Bool.noConfusion (h.2.symm.trans k)
  exact ⟨fun _ => True,b,True.intro,⟨true,rfl,rfl⟩,fun _ _ _ _ => True.intro,stop,
    true,.more .beginAt ⟨rfl,rfl⟩,stop _ ⟨rfl,rfl⟩⟩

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

/- 第 238 页，手边本影像 244。mittelbar 为排字，改读 unmittelbar
出自 Hartenstein。左栏 nicht 的插入线在 zwar 和 das 之间。第 241 页
有 unmittelbar，第 242–243 页则准许承认对象而拒绝扩大思辨。
在有德福配称与失配两种理论设想的旧模型中，实践要求有实质内容，
并未使思辨独立地确立这项要求，更未决定对象的一项可变内在属性。 -/
theorem practicalAccession :
    Need possibleOrders distribution.throughAuthor ∧
    (∃ w, possibleOrders.speculative w ∧ distribution.throughAuthor w) ∧
    ¬ Primacy.Established possibleOrders distribution.throughAuthor ∧
    ¬ KrV.Settled (fun u v : Bool × Bool => possibleOrders.admissible u.1 ∧ u.1 = v.1)
      (fun w => w.2 = true) := by
  have need := (postulates highestModel (fun _ _ => True.intro)).2.1
  exact ⟨need,primacy need,fun est => Bool.noConfusion (est false True.intro),
    (UseOfIdeas.noAddedDescription possibleOrders distribution.throughAuthor need
      (fun b => b = true) true false rfl Bool.noConfusion).2.2.2⟩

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

/- 第 271 页的 Gängelband。给定起初确有若干次靠私利守律的共同
经历。外在表现始终相同。一个历程后来改换根据，另一个始终靠私利。
该构造不声称这样的转变能靠某种教材自动实现。 -/
def forDuty : Deed := ⟨True,fun g => g = .form,.form,rfl⟩
def forAdvantage : Deed := ⟨True,fun g => g = .matter,.matter,rfl⟩

def changeAt (i n : Nat) : Deed := if n < i then forAdvantage else forDuty

theorem turningPoint (i k : Nat) : SteadyFrom (changeAt i) k ↔ i ≤ k := by
  constructor
  · intro steady
    apply (Nat.lt_or_ge k i).resolve_left
    intro earlier
    have h := steady k (Nat.le_refl _)
    unfold changeAt at h
    rw [if_pos earlier] at h
    exact noVirtueFromHappiness (x := forAdvantage) rfl h
  · intro later n h
    unfold changeAt
    rw [if_neg (Nat.not_lt_of_ge (Nat.le_trans later h))]
    exact ⟨True.intro,fun _ => Iff.rfl⟩

theorem preparation (i : Nat) :
    ∃ a b : Nat → Deed, (∀ n, n < i+1 → a n = b n ∧ HappinessMotive (a n)) ∧
      (∀ n, (a n).conforms ∧ (b n).conforms) ∧
      SteadyFrom a (i+1) ∧ ¬ ∃ k, SteadyFrom b k := by
  let b := fun _ : Nat => forAdvantage
  refine ⟨changeAt (i+1),b,?_,?_,(turningPoint _ _).mpr (Nat.le_refl _),
    recurringInducement b (fun _ => True) (fun _ _ => rfl)
      (fun k => ⟨k,Nat.le_refl _,True.intro⟩)⟩
  · intro n h
    unfold changeAt
    rw [if_pos h]
    exact ⟨rfl,rfl⟩
  · intro n
    unfold changeAt
    cases Nat.lt_or_ge n (i+1) with
    | inl h => rw [if_pos h]; exact ⟨True.intro,True.intro⟩
    | inr h => rw [if_neg (Nat.not_lt_of_ge h)]; exact ⟨True.intro,True.intro⟩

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

theorem noComparativePrediction :
    ∃ law gain : Bool → Bool,
      (∃ x, Worth (response law .form x)) ∧
      (∀ x, ¬ Worth (response gain .matter x)) ∧
      (∀ x, (response gain .matter x).conforms) ∧
      ¬ (∀ x, (response gain .matter x).conforms → (response law .form x).conforms) := by
  let gain := fun _ : Bool => true
  have h := worthAndEfficacy id gain
  exact ⟨id,gain,⟨true,(h.1 _).mpr rfl⟩,h.2.1,fun _ => rfl,
    fun f => Bool.noConfusion (h.2.2.mp f false rfl)⟩

/- 第 272–276、284–286 页。给旁观者一列已经说明决定根据的传记
练习。甚至每次都能正确评价、喜欢判断，且已有任意有限次本人尽责，
仍推不出他以后都出于义务。以下比单有感受性给了更多观察材料。
两条行动史还共享合规性，区别发生在观察期限之后的动机。 -/
structure Pupil (X : Type) where
  approves : X → Prop
  enjoysJudging : Prop
  practice : Nat → Deed

def Evidence {X : Type} (i : Nat) (a b : Pupil X) :=
  (∀ x, a.approves x ↔ b.approves x) ∧ (a.enjoysJudging ↔ b.enjoysJudging) ∧
  (∀ n, n < i → a.practice n = b.practice n) ∧
  (∀ n, (a.practice n).conforms ↔ (b.practice n).conforms)

def Trained {X : Type} (cases : X → Deed) (p : Pupil X) :=
  p.enjoysJudging ∧ ∀ x, p.approves x ↔ Worth (cases x)

theorem receptivityLimit {X : Type} (cases : X → Deed) (i : Nat) :
    ∃ a b : Pupil X, Trained cases a ∧ Trained cases b ∧ Evidence i a b ∧
      (∀ n, n < i → Worth (b.practice n)) ∧ SteadyFrom a.practice 0 ∧
      (¬ ∃ k, SteadyFrom b.practice k) ∧
      ¬ KrV.Settled (Evidence (X := X) i) (fun p => ∃ k, SteadyFrom p.practice k) := by
  let a : Pupil X := ⟨fun x => Worth (cases x),True,fun _ => forDuty⟩
  let b : Pupil X := ⟨a.approves,True,fun n => if n < i then forDuty else forAdvantage⟩
  have first : ∀ n, n < i → a.practice n = b.practice n := by
    intro n earlier
    exact (if_pos earlier).symm
  have same : Evidence i a b := by
    refine ⟨fun _ => Iff.rfl,Iff.rfl,first,?_⟩
    intro n
    change forDuty.conforms ↔ (if n < i then forDuty else forAdvantage).conforms
    cases Nat.lt_or_ge n i with
    | inl h => rw [if_pos h]
    | inr h => rw [if_neg (Nat.not_lt_of_ge h)]; exact Iff.rfl
  have full : SteadyFrom a.practice 0 := fun _ _ => ⟨True.intro,fun _ => Iff.rfl⟩
  have fails : ¬ ∃ k, SteadyFrom b.practice k := by
    apply recurringInducement _ (fun n => i ≤ n)
    · intro n later
      change HappinessMotive (if n < i then forDuty else forAdvantage)
      rw [if_neg (Nat.not_lt_of_ge later)]
      exact rfl
    · intro k
      exact ⟨i + k,Nat.le_add_left _ _,Nat.le_add_right _ _⟩
  exact ⟨a,b,⟨True.intro,fun _ => Iff.rfl⟩,⟨True.intro,fun _ => Iff.rfl⟩,same,
    fun n h => first n h ▸ full n (Nat.zero_le n),full,fails,
    KrV.separates same ⟨0,full⟩ fails⟩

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

/- 第 277–278 页。就叙事列出礼物、地位、友情、遗产、权势者的
庇护、自由、生命和家人免于窘迫，另设未明说的自我赞赏为反例。
把每项当作一个独立解释是为检验排除范围，未把同情本身贬为私利。 -/
inductive Interest where
  | gift | rank | friendship | inheritance | security | liberty | life | family | selfPraise

def declined : Interest → Prop
  | .gift | .rank => True
  | _ => False

def endangered : Interest → Prop
  | .friendship | .inheritance | .security | .liberty | .life | .family => True
  | _ => False

def named (i : Interest) := declined i ∨ endangered i

def singleStake (x : Option Interest) (i : Interest) := x = some i

def refusal : Option Interest → Deed
  | none => Education.forDuty
  | some _ => Education.forAdvantage

theorem remainingExplanation :
    (∀ i, named i ↔ i ≠ .selfPraise) ∧
    Survives singleStake declined (some .liberty) ∧
    ¬ Survives singleStake named (some .liberty) ∧
    Survives singleStake named (some .selfPraise) ∧
    Survives singleStake named none ∧
    ¬ KrV.Settled (fun x y => (refusal x).conforms = (refusal y).conforms ∧
      (Survives singleStake named x ↔ Survives singleStake named y))
      (fun x => Worth (refusal x)) := by
  have listed : ∀ i, named i ↔ i ≠ .selfPraise := by
    intro i
    cases i <;> simp only [named,declined,endangered] <;>
      first
      | exact ⟨fun _ => Interest.noConfusion,fun _ => Or.inl True.intro⟩
      | exact ⟨fun _ => Interest.noConfusion,fun _ => Or.inr True.intro⟩
      | exact ⟨fun t => False.elim (t.elim id id),fun h => False.elim (h rfl)⟩
  have free : Survives singleStake named none :=
    fun _ h => Option.noConfusion h
  have hidden : Survives singleStake named (some .selfPraise) :=
    fun i h n => (listed i).mp n (Option.some.inj h).symm
  refine ⟨listed,?_,?_,hidden,free,KrV.separates (u := none) (v := some .selfPraise)
    ⟨rfl,⟨fun _ => hidden,fun _ => free⟩⟩ ⟨True.intro,fun _ => Iff.rfl⟩
    (noVirtueFromHappiness rfl)⟩
  · intro i h
    have e : Interest.liberty = i := Option.some.inj h
    exact e ▸ (show ¬ declined .liberty from id)
  · exact fun h => h .liberty rfl (Or.inr True.intro)

/- 若把自我赞赏也排除，这份列举中只留下出于义务的解释。
这里的穷尽性只属于定义的候选表。 -/
theorem allStakesRemoved (x : Option Interest) :
    Survives singleStake (fun _ => True) x ↔ Worth (refusal x) := by
  apply testOfPurity
  · intro y
    cases y <;> exact True.intro
  · intro y i h
    change y = some i at h
    rw [h]
    exact rfl
  · intro y h
    cases y with
    | none => exact Ground.noConfusion h
    | some i => exact ⟨i,rfl,True.intro⟩

/- 第 278–279 页。听者由赞许转至钦佩、惊异、敬仰。以自然数
只标同一听者反应的序位。故事越往后，牺牲越大，同时解释越纯。
两列反应对所有同步变化都一致，在固定牺牲只改呈现时却给出相反
的判定结果。模型不把较高成本本身当作更高道德价值的判准。 -/
def StrongerByPurity (r : Nat → Nat → Nat) :=
  ∀ cost i, r cost i < r cost (i+1)

theorem increasingAdmiration :
    ∃ p q : Nat → Nat → Nat, (∀ n, p n n = q n n) ∧
      (∀ n, p n n < p (n+1) (n+1)) ∧ (∀ n, q n n < q (n+1) (n+1)) ∧
      StrongerByPurity p ∧ ¬ StrongerByPurity q ∧
      ¬ KrV.Settled (fun a b => ∀ n, a n n = b n n) StrongerByPurity := by
  let p := fun _ i : Nat => i
  let q := fun c _ : Nat => c
  have pos : StrongerByPurity p := fun _ i => Nat.lt_succ_self i
  have neg : ¬ StrongerByPurity q := fun h => Nat.lt_irrefl 0 (h 0 0)
  exact ⟨p,q,fun _ => rfl,fun _ => Nat.lt_succ_self _,fun _ => Nat.lt_succ_self _,
    pos,neg,KrV.separates (u := p) (v := q) (fun _ => rfl) pos neg⟩

/- 第 279 页回看第 132–134 页。同一组可受法则影响的场合中，
若某些原有阻力消失而没有新增阻力，并出现先前未起作用的场合，
能反推至少一项被除去的因素在此处确为阻力。要把责任归给特定
因素，还需独立标出这个变化仅由哪一项引起。 -/
theorem identifyImpediment (law before after mixed : X → Prop)
    (less : ∀ x, after x → before x)
    (classify : ∀ x, before x ∨ ¬ before x)
    (isolate : ∀ x, before x → ¬ after x → mixed x)
    (gain : ∃ x, Incentive.Unblocked law after x ∧ ¬ Incentive.Unblocked law before x) :
    ∃ x, law x ∧ mixed x ∧ before x ∧ ¬ after x := by
  obtain ⟨x,h,b,a⟩ := (Incentive.removal law before after less classify).2.mp gain
  exact ⟨x,h,isolate x b a,b,a⟩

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

/- 情形示例。两人之一有归还请求权，另一人有需要。同一份财物
只能用于其一。把归还认作此时的确定要求，不能据此取消援助作为
义务根据的地位。例中的资源冲突和优先关系由重建者给出，不能
扩展为一切需要和一切权利的固定排序。 -/
inductive Claim where
  | need | right

def repayment : Case Claim Claim where
  ground := fun _ => True
  binding := fun d => d = .right
  concerned := fun _ _ => True.intro
  fulfills := fun d act => act = d

theorem oneResource :
    (∀ d, repayment.ground d) ∧
    (∀ act, Meets repayment act ↔ act = .right) ∧
    ¬ (∃ act, MeetsAllGrounds repayment act) ∧
    ¬ repayment.binding .need := by
  have right : ∀ act, Meets repayment act ↔ act = .right := by
    intro act
    exact ⟨fun h => h .right rfl,fun h _ b => h.trans (Eq.symm b)⟩
  have no : ¬ ∃ a, MeetsAllGrounds repayment a := by
    rintro ⟨a,h⟩
    exact Claim.noConfusion ((h .need True.intro).symm.trans
      ((right a).mp ((scopeOfFirstQuestion repayment).1 a h)))
  exact ⟨fun _ => True.intro,right,no,Claim.noConfusion⟩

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

/- 第 287 页，独自知道自己理亏，主动承认并提出补偿。用同一种
外在答复构造两种动机说明，三项实际阻力全都保留。没有以旁人不知
情作为唯一证据。第二项的清单故意漏掉另一个可能的质料动机。 -/
inductive Objection where
  | vanity | selfInterest | aversion

def admission (m : Deed) : Deliberation Objection where
  act := m
  felt := fun _ => True
  decides := fun _ => False
  feltIfDecisive := fun _ _ => True.intro
  classified := fun _ f => False.elim f

theorem reparation :
    ∃ a b : Deliberation Objection,
      (∀ i, a.felt i ∧ b.felt i) ∧ Withstands a ∧ Withstands b ∧
      a.act.conforms ∧ b.act.conforms ∧ AdequateList a ∧ ¬ AdequateList b ∧
      Worth a.act ∧ ¬ Worth b.act := by
  let a := admission Education.forDuty
  let b := admission Education.forAdvantage
  have covers : AdequateList a := fun h => Ground.noConfusion h
  have ab : Withstands a := fun _ _ => id
  exact ⟨a,b,fun _ => ⟨True.intro,True.intro⟩,ab,fun _ _ => id,True.intro,True.intro,
    covers,fun complete => (complete rfl).elim (fun _ h => h),
    (negativePerfection a covers).2.mpr ⟨True.intro,ab⟩,noVirtueFromHappiness rfl⟩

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

/- 第 288–290 页。星空与法则都同对自身存在的意识相联。把
「一个人在外部世界的位置」和「他作为法则主体的地位」分别
置于可变的自然关系与普遍效力之下。并不以数字衡量人的价值。
若某一自然位置随情形改变，无论该位置有多常见，都不能把它
同在各该情形下必然适用的法则互换。模型不推出敬畏这种感受。 -/
theorem differentRelations {A : Type} (l : Legislation A I) (law : Universal l.valid)
    (a : A) (situation : I → Prop) (actual : ∃ i, situation i)
    (otherwise : ∃ j, ¬ situation j) :
    (∃ i, situation i ∧ l.valid a i) ∧ (∃ j, ¬ situation j ∧ l.valid a j) ∧
    ¬ (∀ i, l.valid a i ↔ situation i) ∧ Independent l.determines := by
  obtain ⟨i,p⟩ := actual
  obtain ⟨j,h⟩ := otherwise
  exact ⟨⟨i,p,law a i⟩,⟨j,h,law a j⟩,
    fun e => h ((e j).mp (law a j)),(autonomy l law).2⟩

/- 回看第 219–223 页。法则的要求不限于这个生命时段，与一个人
已被证明能在任意将来时点继续存在有别。用两个不同的存在历程
保留完全相同的无界要求，再说明要调用从前的持续推论还需哪一步。
只把要求看成适用于任一给定阶段的条件命题，不声称死者仍负义务。 -/
theorem unlimitedDemand (limit : Nat) :
    ∃ (applies : Nat → Prop) (life : Progress Bool),
      (∀ m, ∃ n, m < n ∧ applies n) ∧
      (∀ w n, life.live w n → applies n) ∧
      (∀ w n, n ≤ limit → life.live w n) ∧
      Continuance life true ∧ ¬ Continuance life false ∧ ¬ Pursuit life false ∧
      ¬ KrV.Settled (fun u v => ∀ n, n ≤ limit → (life.live u n ↔ life.live v n))
        (Continuance life) := by
  let r : Progress Bool :=
    ⟨fun w n => n ≤ limit ∨ w = true,fun _ _ => False,fun _ _ _ => id⟩
  have finite : ∀ w n, n ≤ limit → r.live w n := fun _ _ h => Or.inl h
  have yes : Continuance r true := fun _ => Or.inr rfl
  have no : ¬ Continuance r false :=
    fun all => (all (limit+1)).elim
      (fun h => Nat.not_lt_of_ge h (Nat.lt_succ_self _)) Bool.noConfusion
  exact ⟨fun _ => True,r,fun m => ⟨m+1,Nat.lt_succ_self _,True.intro⟩,fun _ _ _ =>
    True.intro,finite,yes,no,fun h => no (endless h),KrV.separates
      (fun n h => ⟨fun _ => finite false n h,fun _ => finite true n h⟩) yes no⟩

/- 第 290–292 页。康德用化学的分离作比喻，要求在通常判断中
反复试验。以下是检验「各自能做什么」的一个重建。r、e 两处
只记题材是否分别凸显义务和经验利害，取值 false 不是使理性
失去效力。四种安排不假定二者之和，也不假定实际可以独立操纵。
判词只取某一项给定的反应（如赞同行动），不兼指内心的根据。 -/
structure Presentation where
  rational : Bool
  empirical : Bool

def SameAnswers (schedule : I → Presentation) (a b : Presentation → Prop) :=
  ∀ i, a (schedule i) ↔ b (schedule i)

def Tells (schedule : I → Presentation) (target : Presentation) :=
  KrV.Settled (SameAnswers schedule) (fun v => v target)

/- 对没有额外规律限制的一切反应来说，练习题能确定某反应，当且
仅当这个条件真出现过。反向证明用「至少有一题按此安排」构造
另一种反应函数，不须把没有见到偷换成已经证明不会发生。 -/
theorem whatTrialsDetermine (schedule : I → Presentation) (target : Presentation) :
    Tells schedule target ↔ ∃ i, schedule i = target := by
  constructor
  · intro know
    exact know (fun _ => True) (fun c => ∃ i, schedule i = c)
      (fun i => ⟨fun _ => ⟨i,rfl⟩,fun _ => True.intro⟩) True.intro
  · rintro ⟨i,e⟩ a b same h
    exact e ▸ ((same i).mp (e.symm ▸ h))

def aloneR : Presentation := ⟨true,false⟩
def aloneE : Presentation := ⟨false,true⟩
def together : Presentation := ⟨true,true⟩
def neither : Presentation := ⟨false,false⟩

theorem separateTrials (schedule : I → Presentation) :
    (Tells schedule aloneR ∧ Tells schedule aloneE) ↔
      (∃ i, schedule i = aloneR) ∧ (∃ j, schedule j = aloneE) ∧
        (∀ i j, schedule i = aloneR → schedule j = aloneE → i ≠ j) := by
  constructor
  · rintro ⟨a,b⟩
    refine ⟨(whatTrialsDetermine _ _).mp a,(whatTrialsDetermine _ _).mp b,?_⟩
    intro i j r e same
    have wrong := r.symm.trans ((congrArg schedule same).trans e)
    exact Bool.noConfusion (congrArg Presentation.rational wrong)
  · exact fun h => ⟨(whatTrialsDetermine _ _).mpr h.1,(whatTrialsDetermine _ _).mpr h.2.1⟩

/- 同现和同缺的情形可重复任意多次。两个解释都同意所有这些
判词，即使对同现给肯定、对同缺给否定，它们也可在单独出现
时反向判断。把试验延长到所有自然数编号仍然无补。 -/
theorem repetitionWithoutSeparation (schedule : Nat → Presentation)
    (paired : ∀ i, (schedule i).rational = (schedule i).empirical) :
    (∃ a b, SameAnswers schedule a b ∧ a together ∧ b together ∧
      ¬ a neither ∧ ¬ b neither ∧ a aloneR ∧ ¬ b aloneR ∧ b aloneE ∧ ¬ a aloneE) ∧
    ¬ Tells schedule aloneR ∧ ¬ Tells schedule aloneE := by
  let a := fun x : Presentation => x.rational = true
  let b := fun x : Presentation => x.empirical = true
  have agree : SameAnswers schedule a b := fun i =>
    ⟨fun h => (paired i).symm.trans h,fun h => (paired i).trans h⟩
  exact ⟨⟨a,b,agree,rfl,rfl,Bool.noConfusion,Bool.noConfusion,rfl,Bool.noConfusion,
    rfl,Bool.noConfusion⟩,fun h => Bool.noConfusion (h a b agree rfl),
    fun h => Bool.noConfusion (h b a (fun i => (agree i).symm) rfl)⟩

/- 反方向也须检验。不另给二者怎样互相作用的条件时，分离
所得仍不决定二者合在一起会怎样。这里保留两种单独呈现和都
不凸显这三种观察。 -/
def isolated : Option Bool → Presentation
  | none => neither
  | some false => aloneE
  | some true => aloneR

theorem separateNotCombined :
    Tells isolated aloneR ∧ Tells isolated aloneE ∧ Tells isolated neither ∧
    ¬ Tells isolated together := by
  refine ⟨(whatTrialsDetermine _ _).mpr ⟨some true,rfl⟩,
    (whatTrialsDetermine _ _).mpr ⟨some false,rfl⟩,
    (whatTrialsDetermine _ _).mpr ⟨none,rfl⟩,?_⟩
  intro h
  obtain ⟨i,e⟩ := (whatTrialsDetermine _ _).mp h
  cases i with
  | none => exact Bool.noConfusion (congrArg Presentation.rational e)
  | some b =>
    cases b with
    | false => exact Bool.noConfusion (congrArg Presentation.rational e)
    | true => exact Bool.noConfusion (congrArg Presentation.empirical e)

/- 第 291–292 页回扣第 272、285–286 页。即使每种题材都能
分别给出判词，也未越过从评价到行动的界限。把前面两项检验接合，
说明分辨材料的充分性与教育有效性的证据要求不同。 -/
theorem completeJudgments (cases : Presentation → Deed) (n : Nat) :
    (∀ target, Tells (fun x => x) target) ∧
    (∃ a b : Education.Pupil Presentation,
      Education.Trained cases a ∧ Education.Trained cases b ∧
      Education.Evidence n a b ∧ Education.SteadyFrom a.practice 0 ∧
      ¬ ∃ k, Education.SteadyFrom b.practice k) := by
  obtain ⟨a,b,u,v,h,_,good,bad,_⟩ := Education.receptivityLimit cases n
  exact ⟨fun t => (whatTrialsDetermine _ t).mpr ⟨t,rfl⟩,a,b,u,v,h,good,bad⟩

end PhilosophyLean.KantCritiques.KpV.Conclusion

namespace PhilosophyLean.KantCritiques.KU.Imagination

variable {M R C T X A : Type}

/- §§43–49，初版第 174、184、190–191 页。以两项材料的搭配为例。
   先让实际有过的搭配各保留两项的作用，再容许同一作用换用另一项
   给定材料。这里的作用分类和搭配表是例解，未穷尽类比法则。 -/
def ByAnalogy (seen : M → M → Prop) (role : M → R) (x y : M) :=
  (∃ b, seen x b) ∧ (∃ a, seen a y) ∧
  ∃ u v, seen u v ∧ role u = role x ∧ role v = role y

theorem materialAndOrder (seen : M → M → Prop) (role : M → R) :
    (∀ x y, ByAnalogy seen role x y → seen x y) ↔
    ∀ a b x y, seen a b → seen x y → role a = role x →
      ∀ z, (∃ w, seen w z) → role b = role z → seen x z := by
  constructor
  · intro closed a b x y h k s z t r
    exact closed x z ⟨⟨y,k⟩,t,a,b,h,s,r⟩
  · intro h x z new
    obtain ⟨⟨y,k⟩,t,a,b,p,s,r⟩ := new
    exact h a b x y p k s z t r

/- 分别保留位置和来源。两组材料原先只在组内搭配，沿用位置关系
   可以跨组。故所得仍有规则，又非复现。 -/
def originalPair (x y : Bool × Bool) :=
  x.1 = false ∧ y.1 = true ∧ x.2 = y.2

theorem anotherNature :
    ByAnalogy originalPair Prod.fst (false,false) (true,true) ∧
    ¬ originalPair (false,false) (true,true) ∧
    (∀ x y, ByAnalogy originalPair Prod.fst x y → x.1 ≠ y.1) ∧
    ¬ (∀ x y, ByAnalogy originalPair Prod.fst x y → originalPair x y) := by
  have p : originalPair (false,false) (true,false) := ⟨rfl,rfl,rfl⟩
  have q : originalPair (false,true) (true,true) := ⟨rfl,rfl,rfl⟩
  have no : ¬ originalPair (false,false) (true,true) := fun h => Bool.noConfusion h.2.2
  refine ⟨⟨⟨_,p⟩,⟨_,q⟩,_,_,p,rfl,rfl⟩,no,?_,?_⟩
  · intro x y h e
    obtain ⟨⟨_,a⟩,⟨_,b⟩,_⟩ := h
    exact Bool.noConfusion (a.1.symm.trans (e.trans b.2.1))
  · intro closed
    exact no ((materialAndOrder _ _).mp closed _ _ _ _ p p rfl _ ⟨_,q⟩ rfl)

/- §§49、57 注一，第 190–195、236–239 页。只取两类理念的消极
   条件。左边固定直观，右边固定概念。把两向的充分相应合成一个
   关系已经是较强的解释。各自有无缺项仍可独立改变。 -/
def Inexponible (adequate : C → X → Prop) (x : X) := ¬ ∃ c, adequate c x
def Indemonstrable (adequate : C → X → Prop) (c : C) := ¬ ∃ x, adequate c x

theorem twoDirections (a b : Prop) :
    ∃ r : Bool → Bool → Prop, r true true ∧
      (Inexponible r false ↔ ¬ a) ∧ (Indemonstrable r false ↔ ¬ b) := by
  let r := fun c x : Bool => (c = true ∨ b) ∧ (x = true ∨ a)
  refine ⟨r,⟨Or.inl rfl,Or.inl rfl⟩,⟨fun h k => h ⟨true,Or.inl rfl,Or.inr k⟩,?_⟩,
    ⟨fun h k => h ⟨true,Or.inr k,Or.inl rfl⟩,?_⟩⟩
  · exact fun no ⟨_,_,h⟩ => no (h.resolve_left Bool.noConfusion)
  · exact fun no ⟨_,h,_⟩ => no (h.resolve_left Bool.noConfusion)

/- 第 192–195 页。鹰、孔雀与落日唤起一系列相关表象。试以能
   继续展开的层数为指标。若每个确定说法都只陈明有限层，则任意
   一列有限说法仍有遗漏。这个有界性不能从“想到很多”读出。 -/
def bound (depth : C → Nat) : List C → Nat
  | [] => 0
  | c :: cs => depth c + bound depth cs

theorem withinBound (depth : C → Nat) (cs : List C) (c : C) (h : c ∈ cs) :
    depth c ≤ bound depth cs := by
  induction cs with
  | nil => cases h
  | cons d ds ih =>
    cases h with
    | head => exact Nat.le_add_right _ _
    | tail _ t => exact Nat.le_trans (ih t) (Nat.le_add_left _ _)

theorem beyondDescription {link : T → T → Prop} {seed : T}
    (more : ∀ n x, KrV.Steps link seed n x → ∃ y, link x y)
    (depth : C → Nat) (says : C → T → Prop)
    (finite : ∀ n x c, KrV.Steps link seed n x → says c x → n ≤ depth c)
    (cs : List C) :
    ∃ n x, KrV.Steps link seed n x ∧ ∀ c, c ∈ cs → ¬ says c x := by
  obtain ⟨x,h⟩ := KrV.indefinite more (bound depth cs + 1)
  exact ⟨_,x,h,fun c k p => Nat.not_succ_le_self _
    (Nat.le_trans (finite _ _ c h p) (withinBound depth cs c k))⟩

/- 反检“许多”本身。换用允许概括的语言，一个谓词即可说中这一
   无限列的所有项。只表示范围可涵盖，不等于每一层都展开了。 -/
theorem oneDescription :
    ∃ (link : Nat → Nat → Prop) (says : Unit → Nat → Prop),
      (∀ n x, KrV.Steps link 0 n x → ∃ y, link x y) ∧
      (∀ n, KrV.Steps link 0 n (n+n)) ∧
      (∀ n x, KrV.Steps link 0 n x → says () x) ∧ ¬ says () 1 := by
  let r := fun x y : Nat => y = x + 2
  have path : ∀ n, KrV.Steps r 0 n (n+n) := by
    intro n
    induction n with
    | zero => exact .beginAt
    | succ n h => exact .more h (show n+1+(n+1) = n+n+2 from congrArg Nat.succ (Nat.succ_add n n))
  refine ⟨r,fun _ x => ∃ i, x = i+i,fun _ x _ => ⟨x+2,rfl⟩,path,?_,?_⟩
  · intro n x h
    induction h with
    | beginAt => exact ⟨0,rfl⟩
    | @more _ u v _ p ih =>
      obtain ⟨j,e⟩ := ih
      change v = u+2 at p
      exact ⟨j+1,p.trans ((congrArg (fun k => k+2) e).trans
        (congrArg Nat.succ (Nat.succ_add j j)).symm)⟩
  · intro ⟨i,e⟩
    exact Nat.add_self_ne_one i e.symm

/- 第 195–196 页。用“再唤起”而非“逐项说尽”检验可传达性。
   传达效果只由表达式决定，当且仅当同一表达所须传达的效果相容。
   举例令表达保留主题，不区分伴随表象的编号。未证明真实接受者都会领会。 -/
theorem communicating (express : X → C) (response : X → A → Prop) :
    (∃ evoke : C → A → Prop, ∀ x a, response x a ↔ evoke (express x) a) ↔
    ∀ x y, express x = express y → ∀ a, response x a ↔ response y a := by
  constructor
  · intro ⟨evoke,h⟩ x y e a
    exact (h x a).trans ((show evoke (express x) a ↔ evoke (express y) a from
      e ▸ Iff.rfl).trans (h y a).symm)
  · intro agree
    refine ⟨fun c a => ∃ y, express y = c ∧ response y a,fun x a =>
      ⟨fun h => ⟨x,rfl,h⟩,fun ⟨y,e,h⟩ => (agree y x e a).mp h⟩⟩

theorem themeAndDetail :
    ∃ (express : (Bool × Nat) → Bool) (response : (Bool × Nat) → Bool → Prop),
      (∃ evoke : Bool → Bool → Prop, ∀ x a, response x a ↔ evoke (express x) a) ∧
      (∀ x, ∃ a, response x a) ∧
      ¬ ∃ restore : Bool → Bool × Nat, ∀ x, restore (express x) = x := by
  refine ⟨Prod.fst,fun x a => x.1 = a,(communicating _ _).mpr ?_,fun x => ⟨_,rfl⟩,?_⟩
  · intro x y h a
    change x.1 = y.1 at h
    change x.1 = a ↔ y.1 = a
    rw [h]
  · intro ⟨f,e⟩
    exact Nat.zero_ne_one (congrArg Prod.snd ((e (true,0)).symm.trans (e (true,1))))

/- 第 183、196–199、257–258 页。对照两个规则在任意给定的有限
   教学样例上完全相同，遇到新的情形分歧。不能据此说此前的全部
   原理也不决定新规则。另问哪些原理能真正排除某种延续。 -/
theorem schoolExamples (examples : List Nat) :
    ∃ i, i ∉ examples ∧ ∀ prior : Nat → Bool, ∃ next : Nat → Bool,
      (∀ x, x ∈ examples → next x = prior x) ∧ next i ≠ prior i := by
  let i := bound id examples + 1
  have out : i ∉ examples := fun h =>
    Nat.not_succ_le_self _ (withinBound id examples i h)
  refine ⟨i,out,fun p => ⟨fun n => if n = i then !(p n) else p n,?_,?_⟩⟩
  · intro n h
    exact if_neg (fun e : n = i => out (e ▸ h))
  · change (if i = i then !(p i) else p i) ≠ p i
    rw [if_pos rfl]
    cases p i <;> decide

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

/- §50。降低丰富度同完全舍弃天才有别。若符合形式要求的最高丰富度
   达不到全部草稿的最高丰富度，任何成功方案都必须舍弃一些丰富度。
   有合格方案是独立条件，鉴赏亦未在此成为充分条件。 -/
theorem pruning (a : Art X) (rich : X → Nat) {draft : X}
    (ceiling : ∀ x, rich x ≤ rich draft)
    (conflict : ∀ x, rich x = rich draft → ¬ a.ordered x)
    (possible : ∃ x, a.fine x) :
    (∃ x, a.naturalGift x ∧ a.ordered x ∧ rich x < rich draft) ∧
    ∀ x, a.fine x → rich x < rich draft := by
  have loss : ∀ x, a.fine x → rich x < rich draft := fun x h =>
    Nat.lt_of_le_of_ne (ceiling x) (fun e => conflict x e (geniusAndTaste a h).2)
  obtain ⟨x,h⟩ := possible
  obtain ⟨g,o⟩ := geniusAndTaste a h
  exact ⟨⟨x,g,o,loss x h⟩,loss⟩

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

/- 第 209–211、216–218 页。两声按同段时间内振动次数的比来分。
   任取一个正整数放大倍数，比例检验不变。这里不把数比等同于
   悦耳或美，也不对色彩给出同样的经验说明。 -/
def Ratio (a b : Nat) (x : Nat × Nat) := x.1 * b = x.2 * a

theorem transposition (a b k : Nat) (positive : k > 0) (x : Nat × Nat) :
    Ratio a b (k*x.1,k*x.2) ↔ Ratio a b x := by
  change k*x.1*b = k*x.2*a ↔ x.1*b = x.2*a
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact ⟨Nat.eq_of_mul_eq_mul_left positive,congrArg (fun i => k*i)⟩

/- 只有听觉所能作的区分保留了相应比例差异，才可能从它恢复
   该比例判定。两音都听成同一段音域，不能就此认出 三比二。 -/
theorem audibleRatio (heard : (Nat × Nat) → A) {a b : Nat}
    {x y : Nat × Nat} (same : heard x = heard y)
    (yes : Ratio a b x) (no : ¬ Ratio a b y) :
    ¬ ∃ test : A → Prop, ∀ z, Ratio a b z ↔ test (heard z) :=
  fun h => no (((Finality.classificationCriterion heard _).mp h) x y same yes)

theorem hearingAndForm :
    ∃ hear : (Nat × Nat) → Bool × Bool,
      hear (3,2) = hear (4,2) ∧ hear (4,2) ≠ hear (6,4) ∧
      Ratio 3 2 (3,2) ∧ Ratio 3 2 (6,4) ∧
      ¬ ∃ test : Bool × Bool → Prop, ∀ x, Ratio 3 2 x ↔ test (hear x) := by
  let h := fun p : Nat × Nat => (decide (p.1 < 5),decide (p.2 < 5))
  have first : Ratio 3 2 (3,2) := rfl
  have next := (transposition 3 2 2 (by decide) (3,2)).mpr first
  exact ⟨h,rfl,by decide,first,next,
    audibleRatio h (x := (3,2)) (y := (4,2)) rfl first (by intro e; cases e)⟩

/- §§49、53 第 191、216–217 页。创作所选组合没有在先联想可供
   照抄，而听者仍能循已有联系而受触动。两处即便共用同一张联想
   表，触发所需的联系也可在不同的项之间。 -/
theorem inventionAndAssociation :
    ∃ x y z, Imagination.ByAnalogy Imagination.originalPair Prod.fst x y ∧
      ¬ Imagination.originalPair x y ∧ Imagination.originalPair x z ∧ z ≠ y := by
  obtain ⟨made,new,_⟩ := Imagination.anotherNature
  have linked : Imagination.originalPair (false,false) (true,false) := ⟨rfl,rfl,rfl⟩
  exact ⟨_,_,_,made,new,linked,fun e => new (e ▸ linked)⟩

/- 第 213–215 页，回读第二批判第 126–128 页。合律、同时伴有
   愉悦，依然可以有不同的主观规定根据。只在劝诱的作用已强到
   成为质料决定根据时才作否定判断。 -/
theorem persuasion :
    ∃ (x y : KpV.Deed) (pleasant : KpV.Deed → Prop),
      x.conforms ∧ y.conforms ∧ pleasant x ∧ pleasant y ∧ KpV.Worth x ∧
      y.motive .matter ∧ ¬ KpV.Worth y ∧
      ¬ KrV.Settled (fun u v => (u.conforms ↔ v.conforms) ∧
        (pleasant u ↔ pleasant v)) KpV.Worth := by
  obtain ⟨x,y,p,a,b,c,d,h,_,k,no⟩ := KpV.Incentive.accompanyingPleasure
  exact ⟨x,y,p,c,d,a,b,h,k,no,KrV.separates (u := x) (v := y)
    ⟨⟨fun _ => d,fun _ => c⟩,⟨fun _ => b,fun _ => a⟩⟩ h no⟩

/- 第 216、218–219 页。两个评价次序若在某一对上相反，便不可能
   都由同一严格次序保留。康德对快适名次有保留，故用条件形式。 -/
theorem rankings {charm culture : X → X → Prop} {m p : X}
    (moves : charm m p) (lasts : culture p m) :
    ¬ ∃ order : X → X → Prop,
      (∀ x y, order x y → ¬ order y x) ∧
      (∀ x y, charm x y → order x y) ∧ (∀ x y, culture x y → order x y) := by
  intro ⟨_,asym,h,k⟩
  exact asym _ _ (h _ _ moves) (k _ _ lasts)

/- AA 5:330 第 8–18 行及注的邻里例。此段未见于初版第 219 页。
   把不愿听者仍能做原来之事和必须听当成就同一个活动场合说。
   个体各有避开途径若代价是停下工作，尚无保持原活动的回避。 -/
theorem unwantedMusic {carryOn hear : A → W → Prop} {neighbor : A}
    (must : ∀ w, carryOn neighbor w → hear neighbor w)
    (alternative : ∃ w, ¬ hear neighbor w) (active : ∃ w, carryOn neighbor w) :
    (∃ w, carryOn neighbor w ∧ hear neighbor w) ∧
    (∃ w, ¬ carryOn neighbor w ∧ ¬ hear neighbor w) ∧
    ¬ (∀ a, ∃ w, carryOn a w ∧ ¬ hear a w) := by
  obtain ⟨u,h⟩ := active
  obtain ⟨v,n⟩ := alternative
  exact ⟨⟨u,h,must u h⟩,⟨v,fun p => n (must v p),n⟩,fun all => by
    obtain ⟨w,g,f⟩ := all neighbor
    exact f (must w g)⟩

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

/- 第 222–224 页。none 记原来追索的方向失去对象，绝非根本
   没有听见结尾。仅用“预期不符”编码笑话，无法区分扑空和落到反面。 -/
def disappointment (expected : X) (after : Option X) := after ≠ some expected

theorem emptyAndOpposite {expected opposite : X} (diff : opposite ≠ expected) :
    disappointment expected none ∧ disappointment expected (some opposite) ∧
    ¬ KrV.Settled (fun x y => disappointment expected x ↔ disappointment expected y)
      (fun x => x = none) := by
  have one : disappointment expected none := by intro h; cases h
  have two : disappointment expected (some opposite) :=
    fun h => diff (Option.some.inj h)
  exact ⟨one,two,KrV.separates (u := none) (v := some opposite)
    ⟨fun _ => two,fun _ => one⟩ rfl (fun h => by cases h)⟩

/- 给定同一起点和终点，骤然落空与逐步消退的历程可以不同。以十足
   张力一直保持到末拍为骤变，量值大小与步长均只为举例。 -/
def Sudden (level : Nat → Nat) (last : Nat) :=
  level 0 > 0 ∧ (∀ n, n < last → level n = level 0) ∧ level last = 0

theorem timing (k : Nat) :
    ∃ f g, f 0 = g 0 ∧ f (k+2) = g (k+2) ∧ Sudden f (k+2) ∧ ¬ Sudden g (k+2) := by
  let f := fun n : Nat => if n < k+2 then k+2 else 0
  let g := fun n : Nat => k+2-n
  have first : f 0 = k+2 := if_pos (Nat.succ_pos _)
  have last : f (k+2) = 0 := if_neg (Nat.lt_irrefl _)
  refine ⟨f,g,first,last.trans (Nat.sub_self _).symm,
    ⟨first.symm ▸ (show 0 < k+2 from Nat.succ_pos _),fun n h => (if_pos h).trans first.symm,last⟩,?_⟩
  intro h
  have atOne := h.2.1 1 (Nat.succ_lt_succ (Nat.succ_pos _))
  change k+2-1 = k+2-0 at atOne
  exact Nat.succ_ne_self (k+1) (atOne.symm.trans (Nat.succ_sub_one _))

/- 第 221–225 页。若身体的变化能完全复现愉悦判定，则身体反应
   相同的情形不得有异判。即使如此，从共变仍读不出作用方向。
   两套方程在通常情形完全相合，假定固定身体反应时给出不同预期。 -/
theorem directionOfExplanation :
    ∃ (body : Bool → Bool) (response direct : Bool → Bool → Bool),
      (∀ w, response w (body w) = direct w (body w)) ∧
      (∀ u v b, response u b = response v b) ∧
      (∀ w b c, direct w b = direct w c) ∧
      (∃ w b, response w b ≠ direct w b) :=
  ⟨id,fun _ b => b,fun w _ => w,fun _ => rfl,fun _ _ _ => rfl,
    fun _ _ _ => rfl,false,true,Bool.noConfusion⟩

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

/- §§55–56 第 228–231 页。保留一个争论目标，两份相反的初判。
   放弃分歧的可能性，和依事先约定的证明规则决定谁胜，分别考察。
   有共同可到达的结论仍可能有两个，连每个人都愿意改判也无妨。 -/
def Concord (may : A → X → Prop) (x : X) := ∀ a, may a x

theorem openDisagreement :
    ∃ (first : Bool → Bool) (may : Bool → Bool → Prop),
      first true ≠ first false ∧
      (∀ a, may a (first a) ∧ ∃ x, may a x ∧ first a ≠ x) ∧
      (∃ x, Concord may x) ∧
      ¬ (∃ x, Concord may x ∧ ∀ y, Concord may y → y = x) := by
  let may := fun a x : Bool => x = a ∨ x = !a
  have both : ∀ a x, may a x := by
    intro a x
    change x = a ∨ x = !a
    cases a <;> cases x <;> decide
  refine ⟨id,may,Bool.noConfusion,?_,⟨true,fun a => both a _⟩,?_⟩
  · intro a
    exact ⟨both a _,!a,both a _,by cases a <;> decide⟩
  · intro ⟨_,_,all⟩
    exact Bool.noConfusion ((all false (fun a => both a _)).trans
      (all true (fun a => both a _)).symm)

/- §57 第 231–234 页。“未规定”不能直接加强成“不可规定”。
   复用分析论的纯判断和归摄。若某一根据可规定便有一种允许的
   明晰化能把它变成判美的证明根据，又若这种证明哪怕原则上都
   与本案相冲突，才排除可规定性。 -/
theorem indeterminable {t : Taste A X C} {a : A} {x : X}
    (shared : Common t) (pure : Pure t a x)
    (application : t.actual a x false → Accounted t a x)
    (grounds canSpecify : G → Prop) (clarifies : G → W → Prop)
    (basis : Exemplary t x → ∃ g, grounds g)
    (possible : ∀ g, canSpecify g → ∃ w, clarifies g w)
    (bridge : ∀ g w, grounds g → clarifies g w → t.concept a x) :
    (∃ g, grounds g ∧ ¬ canSpecify g) ∧
    ¬ ∃ g w, grounds g ∧ clarifies g w := by
  obtain ⟨someGround,_⟩ := antinomyOfTaste shared pure application grounds canSpecify
    basis (fun g h p => by
      obtain ⟨w,k⟩ := possible g p
      exact bridge g w h k)
  exact ⟨someGround,fun ⟨g,w,h,k⟩ => pure.2.2.1 (bridge g w h k)⟩

theorem unclearNow :
    ∃ (grounds : Bool → Prop) (clear : Bool → Bool → Prop),
      (∃ g, grounds g) ∧ (∀ g, grounds g → ¬ clear g false) ∧
      ¬ ∃ g, grounds g ∧ ¬ ∃ w, clear g w :=
  ⟨fun g => g = true,fun g w => g = w,⟨true,rfl⟩,
    fun _ h e => Bool.noConfusion (e.symm.trans h),
    fun ⟨g,_,no⟩ => no ⟨g,rfl⟩⟩

/- 第 233–236 页。规定概念的否定与承认某种概念根据相容。即使
   所有候选只剩两项、都不可规定，也不能由消极条件选定哪一项。
   穷尽性和辨别依据不能由单纯的无矛盾性代替。 -/
theorem resolutionWithoutIdentification :
    ∃ (grounds : Bool → Option Bool → Prop) (canSpecify : Option Bool → Prop),
      (∀ w, (∃ g, grounds w g) ∧ ¬ ∃ g, grounds w g ∧ canSpecify g) ∧
      (∃ g, canSpecify g) ∧ ¬ ∃ g, ∀ w, grounds w g := by
  let g := fun w : Bool => fun c : Option Bool => c = some w
  refine ⟨g,fun c => c = none,fun w => ⟨⟨_,rfl⟩,?_⟩,⟨none,rfl⟩,?_⟩
  · intro ⟨c,h,u⟩
    cases u
    cases h
  · intro ⟨c,h⟩
    exact Bool.noConfusion (Option.some.inj ((h false).symm.trans (h true)))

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

/- §57 注一，第 239 页。先从规则来源的二分排除可教的充分程序，
   再另加辨认原则。若把规定性的判准给定为一种技法的判定程序，
   旧模型中的技法反例即可排除它。未证明所有自然禀赋都通到同一基底。 -/
theorem giftAndGround {t : Taste A X C} (craft : X → W)
    (limits : ¬ ∃ assess : W → Prop, ∀ x, Exemplary t x ↔ assess (craft x))
    (source taught natural root : G → Prop) (someSource : ∃ g, source g)
    (casesOf : ∀ g, source g → taught g ∨ natural g)
    (wouldDecide : ∀ g, source g → taught g →
      ∃ assess : W → Prop, ∀ x, Exemplary t x ↔ assess (craft x))
    (identify : ∀ g, source g → natural g → ¬ taught g → root g) :
    ∃ g, source g ∧ natural g ∧ ¬ taught g ∧ root g := by
  obtain ⟨g,h,n,u⟩ := Geniality.sourceOfRule source taught natural
    (fun _ => ∃ assess : W → Prop, ∀ x, Exemplary t x ↔ assess (craft x))
    someSource casesOf wouldDecide (fun ⟨_,e⟩ => limits e)
  exact ⟨g,h,n,u,identify g h n u⟩

/- 注二第 240–242 页。三种任务各自有根据，甚至两两可取同一
   根据，仍不能保证三者有共同根据。三种角色与三个候选恰好用
   同一有限域，是本反例的编号办法。 -/
inductive Aspect where
  | nature | purposiveness | freedom
  deriving DecidableEq

theorem oneSubstrate :
    ∃ serves : Aspect → Aspect → Prop,
      (∀ i j, ∃ g, serves i g ∧ serves j g) ∧
      ¬ ∃ g, ∀ i, serves i g := by
  refine ⟨fun i g => i ≠ g,?_,fun ⟨g,all⟩ => all g rfl⟩
  intro i j
  cases i <;> cases j <;>
    first | exact ⟨.nature,by decide,by decide⟩
          | exact ⟨.purposiveness,by decide,by decide⟩
          | exact ⟨.freedom,by decide,by decide⟩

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

/- §§38、58 第 150–151、244–249 页。以给定材料经规则形成可观
   形态。先检验机械生成能否与适合评判并存。给定同一生成过程，
   是否为观看者特意安排仍可改变。这里没有给出晶体物理学。 -/
theorem freeFormation (produce : X → F) (pleasing : F → Prop)
    {x : X} (fits : pleasing (produce x)) :
    ∃ (form : Bool → X → F) (purpose : Bool → Prop),
      (∀ w y, form w y = produce y) ∧ (∀ w, pleasing (form w x)) ∧
      (∃ w, ¬ purpose w ∧ pleasing (form w x)) ∧
      ¬ ∃ infer : (X → F) → Prop, ∀ w, purpose w ↔ infer (form w) := by
  refine ⟨fun _ => produce,fun w => w = true,fun _ _ => rfl,fun _ => fits,
    ⟨false,Bool.noConfusion,fits⟩,?_⟩
  intro ⟨f,h⟩
  exact Bool.noConfusion ((h false).mpr ((h true).mp rfl))

/- 第 248 页，花、羽毛与贝壳。把组织部分受功能约束写成分量
   条件；若换一个色泽仍然合用，而鉴赏有别，则不能仅从组织功能
   得到对色泽的判定。未预设真实物种的色泽无功能。 -/
theorem organizationAndColor (organ : X → Prop) (approve : X → C → Prop)
    {x : X} (good : organ x) {a b : C} (yes : approve x a) (no : ¬ approve x b) :
    ¬ ∃ rule : X → Prop, ∀ y c, organ y → (approve y c ↔ rule y) := by
  intro ⟨r,h⟩
  exact no ((h x b good).mpr ((h x a good).mp yes))

/- 第 249–250 页。自律排除由自然的意图规定判断，结论的作用域是
   理由的采用。若要连意图的存在也排除，必须说明存在就会被采用。 -/
theorem standardAndOrigin {t : Taste A X C} {a : A} {x : X}
    (pure : Pure t a x) (intended relied : W → Prop)
    (foreign : ∀ w, relied w → t.aim a x) :
    (∀ w, ¬ relied w) ∧
    ((∀ w, ¬ intended w) ↔ ∀ w, intended w → relied w) := by
  have no : ∀ w, ¬ relied w := fun w h => pure.2.2.2.1 (foreign w h)
  exact ⟨no,⟨fun h w p => False.elim (h w p),fun h w p => no w (h w p)⟩⟩

/- 第 250 页，回读第 177、186 页。制作有目的、评判顾及某物应当
   是什么、把这种合意当作充分判准是三回事。给两件同样适用的物品
   安排不同鉴赏判定。未给整个复合判断贴上纯判断的标签。 -/
def Meets (use : X → Prop) (t : Taste A X C) (x : X) := use x ∧ Exemplary t x

theorem artisticPurpose :
    ∃ (t : Taste Bool Bool Unit) (use : Bool → Prop),
      (∀ x, use x) ∧ (∀ x, Meets use t x → use x) ∧
      ¬ KrV.Settled (fun x y => use x ↔ use y) (Meets use t) := by
  obtain ⟨t,k,_,_,_,no⟩ := Discovery.formTrial
  let use := fun _ : Bool => True
  refine ⟨t,use,fun _ => True.intro,fun _ h => h.1,?_⟩
  intro fixed
  exact no (fun x y _ p => (fixed x y Iff.rfl ⟨True.intro,p⟩).2)

end PhilosophyLean.KantCritiques.KU.Ideality

namespace PhilosophyLean.KantCritiques.KU.Symbolism

variable {A B C D G I W X Y : Type}

/- §59 第 251–254 页。手磨和国家之间转移的是关于因果联系的
   反思规则。这里试取构件对应和相邻关系的保持。沿链条转用
   该规则不需要说构件材料或性质相同。 -/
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

theorem missingTarget :
    ∃ (left : Bool → Bool → Prop) (right : Option Bool → Option Bool → Prop),
      (∀ x y, left x y ↔ right (some x) (some y)) ∧
      Controlled left false ∧ ¬ Controlled right (some false) := by
  let left := fun x y : Bool => x = false ∧ y = true
  let right := fun x y : Option Bool => x = some false ∧ y = some true
  refine ⟨left,right,fun _ _ =>
    ⟨fun h => ⟨congrArg some h.1,congrArg some h.2⟩,
     fun h => ⟨Option.some.inj h.1,Option.some.inj h.2⟩⟩,?_,?_⟩
  · intro x h
    cases x with
    | false => exact False.elim (h rfl)
    | true => exact ⟨0,.more .beginAt ⟨rfl,rfl⟩⟩
  · intro h
    obtain ⟨_,path⟩ := h none (fun e => by cases e)
    cases path with
    | more _ edge =>
      have e : (none : Option Bool) = some true := edge.2
      cases e

/- 即使双向转移每一条关系且逐项对应，也可以有不被保存的
   性质。故关系的对应本身不承诺图式呈现。 -/
theorem relationsNotQualities (r : X → X → Prop) (x : X) :
    ∃ (toImage : X → X) (source target : X → Prop),
      (∀ a b, r a b ↔ r (toImage a) (toImage b)) ∧
      (∀ y, ∃ z, toImage z = y) ∧
      (∀ a b, Follows r a b ↔ Follows r (toImage a) (toImage b)) ∧
      source x ∧ ¬ target (toImage x) :=
  ⟨id,fun y => y = x,fun y => y ≠ x,fun _ _ => Iff.rfl,fun y => ⟨y,rfl⟩,
    fun _ _ => Iff.rfl,rfl,fun h => h rfl⟩

/- 第 255–256 页第 1–2 项。单次鉴赏的无利害与法则引出的后续
   道德感受相容。后者的根据和效果由第二批判现有结构区分。
   这里未从美感产生敬重，也未将敬重等同于全部道德兴趣。 -/
theorem twoSources {t : Taste A X C} {a : A} {x : X} (clean : Pure t a x)
    (l : KpV.Legislation A I) (law : KpV.Universal l.valid)
    {action : KpV.Deed} (right : action.conforms) (motive : action.motive = l.determines)
    (felt : Prop) (effect : KpV.FormAlone action.motive → felt) :
    (Disinterested t a x ∧ ¬ t.concept a x) ∧
    KpV.Worth action ∧ felt ∧ ¬ KpV.HappinessMotive action :=
  ⟨⟨clean.2.1,clean.2.2.1⟩,KpV.respect l law motive right felt effect⟩

/- 第 256 页第 3 项。把想象力自由而合规律的一种例解和
   意志的形式规定并列。前者容许多种设计，后者排除质料原则。
   第四项另用原有的 symbol。 -/
theorem formsOfFreedom (l : KpV.Legislation A I) (law : KpV.Universal l.valid) :
    (∃ constraint : Bool × Bool → Prop, (∃ z, ¬ constraint z) ∧
      ∃ x, constraint x ∧ ¬ (∀ y, constraint y → y = x)) ∧
    (KpV.FormAlone l.determines ∧ KpV.Independent l.determines) := by
  obtain ⟨r,_,x,excluded,_,_,p,no⟩ := FreeLawfulness.agreementWithoutUniqueDesign
  exact ⟨⟨r,excluded,x,p,no⟩,KpV.autonomy l law⟩

/- 第 254、257、260 页。若把道德关联当作有权要求赞同的
   必要条件，早先仅依共同条件与归摄的证明就必须另能支持此关联。
   两套条件能否相接，转化为对每一合格个案的检验。 -/
def Qualified (t : Taste A X C) (x : X) :=
  Common t ∧ ∃ a, Pure t a x ∧ (t.actual a x false → Accounted t a x)

theorem bridgeCriterion (moral : Taste A X C → X → Prop) :
    (∀ t x, Qualified t x → Exemplary t x ∧ moral t x) ↔
    (∀ t x, Qualified t x → moral t x) := by
  constructor
  · exact fun all t x h => (all t x h).2
  · intro all t x h
    obtain ⟨same,a,p,c⟩ := h
    exact ⟨(deduction same p c).1,all t x ⟨same,a,p,c⟩⟩

theorem directInterestNotRequired :
    ∃ (t : Taste Bool Unit Unit) (later : Bool → Bool → Prop),
      Qualified t () ∧ Exemplary t () ∧
      (∀ a, later true a) ∧ (∀ a, ¬ later false a) := by
  obtain ⟨ready,accounted,_⟩ := Proportion.unanimityIsInsufficient
  obtain ⟨same,pure⟩ := ready true
  have applies := fun (_ : (Proportion.UnanimityTrial true).actual true () false) =>
    accounted true
  exact ⟨Proportion.UnanimityTrial true,fun w _ => w = true,
    ⟨same,true,pure true,applies⟩,(deduction same (pure true) applies).1,
    fun _ => rfl,fun _ => Bool.noConfusion⟩

end PhilosophyLean.KantCritiques.KU.Symbolism

namespace PhilosophyLean.KantCritiques.KU.Apprentice

variable {X C : Type}

/- §60 第 257–258 页。示范只让学生看见已有做法。若允许任意
   补充规则，学生可接受任意一个示范之外的判断。批评若能给出
   一条从旧例通向新例的保值关系，才可由旧例取得新判断。 -/
def Fits (shown : X → Prop) (rule : X → Prop) := ∀ x, shown x → rule x
def Respects (change : X → X → Prop) (rule : X → Prop) :=
  ∀ x y, change x y → rule x → rule y
def Reached (shown : X → Prop) (change : X → X → Prop) (y : X) :=
  ∃ x n, shown x ∧ KrV.Steps change x n y

theorem teachingCriterion (shown : X → Prop) (change : X → X → Prop) (y : X) :
    (∀ rule, Fits shown rule → Respects change rule → rule y) ↔ Reached shown change y := by
  constructor
  · intro h
    apply h (Reached shown change)
    · exact fun x given => ⟨x,0,given,.beginAt⟩
    · intro x z next path
      obtain ⟨a,n,given,p⟩ := path
      exact ⟨a,n+1,given,.more p next⟩
  · intro path rule learns preserves
    obtain ⟨x,n,given,p⟩ := path
    induction p with
    | beginAt => exact learns x given
    | more _ step ih => exact preserves _ _ step ih

/- 若可以反复指出一处尚不能表达的部分，任何一稿都不是理想终点。
   更高标准下的改善与已达最高标准是两个命题。 -/
theorem revisedAgain (better : X → X → Prop) (draft : X)
    (standard : X → Prop)
    (finalIfMet : ∀ x, standard x → ¬ ∃ y, better x y)
    (revise : ∀ n x, KrV.Steps better draft n x → ∃ y, better x y) :
    ∀ n, ∃ x, KrV.Steps better draft n x ∧ ¬ standard x := by
  intro n
  obtain ⟨x,h⟩ := KrV.indefinite revise n
  exact ⟨x,h,fun hit => finalIfMet x hit (revise n x h)⟩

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

/- 设两个情形中都可见铁屑被吸引，解释一真一假。正向的充分条件
   并不保证倒推合法。把所求缩到每个相容情形都接受的内容才足够。 -/
theorem filings :
    ∃ (dust fluid : Bool → Prop), (∀ w, fluid w → dust w) ∧
      (∀ w, dust w) ∧ ¬ FormCriterion (fun w => dust w) fluid := by
  refine ⟨fun _ => True,fun w => w = true,fun _ _ => True.intro,
    fun _ => True.intro,?_⟩
  intro test
  exact Bool.noConfusion ((formCriterionIff _ _).mp test true false rfl rfl)

/- B 第7438–7460行。把内在者依赖另一项这一条件细分。
   设每次还原都留在可知觉的常住根据之中。若没有无限追索，
   写成自然数等级每步下降，就能在外部取得常住者。这是重建所
   加的终止条件，未把它当作康德的原话。 -/
theorem externalByDescent {X : Type} {s : Sensibility X} (p : Perception s)
    (fixed : X → Prop) (rank : X → Nat)
    (trace : ∀ x, p.perceived x → fixed x →
      s.outer x ∨ ∃ y, p.perceived y ∧ fixed y ∧ rank y < rank x)
    (initial : ∃ x, p.perceived x ∧ fixed x) :
    ∃ x, Actual p x ∧ s.outer x ∧ fixed x ∧ s.spatial x ∧ s.temporal x := by
  have find : ∀ n x, rank x ≤ n → p.perceived x → fixed x →
      ∃ y, p.perceived y ∧ fixed y ∧ s.outer y := by
    intro n
    induction n with
    | zero =>
      intro x bound seen held
      rcases trace x seen held with out|⟨y,_,_,lt⟩
      · exact ⟨x,seen,held,out⟩
      · exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le lt bound))
    | succ n ih =>
      intro x bound seen held
      rcases trace x seen held with out|⟨y,sy,fy,lt⟩
      · exact ⟨x,seen,held,out⟩
      · exact ih y (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt bound)) sy fy
  obtain ⟨x,seen,held⟩ := initial
  obtain ⟨y,sy,fy,out⟩ := find _ x (Nat.le_refl _) seen held
  have ok := forms s (p.receives y sy)
  exact ⟨y,.inl sy,out,fy,ok.2 out,ok.1⟩

/- 不循環也不足。这里仅检验“每个内在表象各需一个不同的根据”
   的弱读，不反驳要求一个与全部表象相区别的共同根据的强读。 -/
theorem distinctSupports :
    ∃ (support : Nat → Nat → Prop) (outer : Nat → Prop),
      (∀ i, ∃ j, support i j ∧ j ≠ i) ∧
      (∀ i n j, Steps support i n j → j = i+n) ∧
      (¬ ∃ r : Nat → Nat, ∀ i j, support i j → r j < r i) ∧ ¬ ∃ i, outer i := by
  refine ⟨fun i j => j = i+1,fun _ => False,
    fun i => ⟨i+1,rfl,Nat.succ_ne_self i⟩,?_,?_,fun ⟨_,h⟩ => h⟩
  · intro i n j path
    induction path with
    | beginAt => rfl
    | more _ edge ih => exact edge.trans (congrArg Nat.succ ih)
  · rintro ⟨r,drop⟩
    have bound : ∀ n i, n ≤ r i := by
      intro n
      induction n with
      | zero => exact fun _ => Nat.zero_le _
      | succ n ih => exact fun i => Nat.lt_of_le_of_lt (ih (i+1)) (drop i _ rfl)
    exact Nat.not_succ_le_self _ (bound (r 0 + 1) 0)

/- B 7516–7528。每次想象可追溯到先前真实知觉，不要求两次均有对象。 -/
theorem dream :
    ∃ (presentation actual : Nat → Prop),
      (∀ i, presentation i → actual i ∨ ∃ j, j < i ∧ actual j) ∧
      (∃ i, actual i) ∧ (∃ j, presentation j ∧ ¬ actual j) := by
  refine ⟨fun _ => True,fun i => i = 0,?_,⟨0,rfl⟩,⟨1,True.intro,Nat.one_ne_zero⟩⟩
  intro i _
  cases i with
  | zero => exact .inl rfl
  | succ n => exact .inr ⟨0,Nat.zero_lt_succ n,rfl⟩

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

/- A230–232。特称换位的存在预设，另有“仅可能”的对象才是真包含。 -/
theorem conversion {X : Type} (actual possible : X → Prop)
    (admits : ∀ x, actual x → possible x) :
    (∃ x, possible x ∧ actual x) ↔ ∃ x, actual x :=
  ⟨fun ⟨x,_,a⟩ => ⟨x,a⟩,fun ⟨x,a⟩ => ⟨x,admits x a,a⟩⟩

theorem possibleExcess :
    ∃ (actual p q : Bool → Prop), (∃ x, actual x) ∧
      (∀ x, actual x → p x ∧ q x) ∧
      (¬ ∃ x, p x ∧ ¬ actual x) ∧ (∃ x, q x ∧ ¬ actual x) :=
  ⟨fun x => x = true,fun x => x = true,fun _ => True,⟨true,rfl⟩,
    fun _ h => ⟨h,True.intro⟩,fun ⟨_,h,no⟩ => no h,
    ⟨false,True.intro,fun h => Bool.noConfusion h⟩⟩

/- B 第7782–7795行注。后来的静止和早先在同一时刻也可静止。 -/
theorem laterRest :
    ∃ (movement : Bool → Nat → Prop),
      (∀ w, movement w 0 ∧ ¬ movement w 1) ∧
      (¬ ∃ w, ¬ movement w 0) ∧ (∃ u v, movement u 2 ∧ ¬ movement v 2) := by
  refine ⟨fun w t => t = 0 ∨ (t = 2 ∧ w = true),?_,?_,?_⟩
  · exact fun _ => ⟨Or.inl rfl,fun h => h.elim Nat.one_ne_zero
      (fun p => (by decide : 1 ≠ (2:Nat)) p.1)⟩
  · exact fun ⟨_,h⟩ => h (Or.inl rfl)
  · exact ⟨true,false,Or.inr ⟨rfl,rfl⟩,fun h => h.elim
      (by decide : 2 ≠ (0:Nat)) (fun p => Bool.noConfusion p.2)⟩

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

def distinct (f : Pole → Aim) := ∀ a b, f a = f b → a = b

theorem uniquePairing (f : Pole → Aim) (one : distinct f)
    (first : f .subject = .soul) (second : f .appearance = .world) :
    ∀ p, f p = completion p := by
  intro p
  cases p with
  | subject => exact first
  | appearance => exact second
  | thoughtObject =>
    cases h : f .thoughtObject with
    | soul => exact Pole.noConfusion (one _ _ (h.trans first.symm))
    | world => exact Pole.noConfusion (one _ _ (h.trans second.symm))
    | god => rfl

theorem mereThree :
    ∃ f : Pole → Aim, distinct f ∧ f .subject = .soul ∧ f .thoughtObject ≠ .god := by
  refine ⟨fun p => match p with
     | .subject => .soul
     | .appearance => .god
     | .thoughtObject => .world,?_,rfl,fun h => Aim.noConfusion h⟩
  intro a b
  cases a <;> cases b <;> intro h <;> first | rfl | cases h

/- A351–355。用两个人各记一词的例子区分三个量词：
   每词有人记、有人记所有词、只有一名参与者。 -/
def wholeVerse (reports : Bool → Bool → Prop) := ∃ i, ∀ j, reports i j
def soleContributor (reports : Bool → Bool → Prop) :=
  ∀ i k j l, reports i j → reports k l → i = k

theorem verse :
    (∀ j : Bool, ∃ i, i = j) ∧ ¬ wholeVerse (fun i j => i = j) ∧
    wholeVerse (fun _ _ => True) ∧ ¬ soleContributor (fun _ _ => True) := by
  refine ⟨fun j => ⟨j,rfl⟩,?_,⟨true,fun _ => True.intro⟩,?_⟩
  · rintro ⟨_,all⟩
    exact Bool.noConfusion ((all true).symm.trans (all false))
  · intro h
    exact Bool.noConfusion (h false true true true True.intro True.intro)

/- A357–360。保持内外呈现的区别，改变承载者的配对。
   前提只分呈现方式，未向不可认识的基底赋经验规定。 -/
theorem sharedBearer :
    ∃ (seen : Bool → Bool) (under : Bool → Bool → Bool),
      seen true ≠ seen false ∧ (∀ i, under true i = true) ∧
      ¬ FormCriterion (fun _ : Bool => seen) (fun w => under w true = under w false) :=
  ⟨id,fun w i => if w then true else i,fun h => Bool.noConfusion h,fun _ => rfl,
    fun h => Bool.noConfusion ((formCriterionIff _ _).mp h true false rfl rfl)⟩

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

theorem relay (n : Nat) :
    (∀ i, i ≤ n+1 → ledger (n+1) i) ∧
    ¬ FormCriterion (fun _ : Nat → Nat => ledger (n+1)) (fun source => enduring source (n+1)) := by
  refine ⟨fun i h => (inheritsAll _ _).mpr h,?_⟩
  intro h
  have all := (formCriterionIff _ _).mp h (fun _ => 0) id rfl (fun _ _ => rfl)
  exact Nat.succ_ne_zero n (all 0 (Nat.zero_le _)).symm

theorem provenance (source : Nat → Nat) (n : Nat)
    (owned : ∀ i, ledger n i → source i = source n) : enduring source n :=
  fun i h => owned i ((inheritsAll _ _).mpr h)

/- A642–647。追求系统性可以实际缩小假说集，却不能只凭已知事例
   确定规则。先找出严格缩小的充要条件。 -/
def fitsTo {Y : Type} (hyp data : Nat → Y) (n : Nat) := ∀ i, i ≤ n → hyp i = data i

theorem improvedTest {Y : Type} (allowed : (Nat → Y) → Prop) (data : Nat → Y)
    (n : Nat) :
    (∃ h, allowed h ∧ fitsTo h data n ∧ ¬ fitsTo h data (n+1)) ↔
    (∃ h, allowed h ∧ fitsTo h data n ∧ h (n+1) ≠ data (n+1)) := by
  constructor
  · rintro ⟨h,ok,earlier,fail⟩
    refine ⟨h,ok,earlier,fun eq => fail ?_⟩
    intro i le
    rcases Nat.lt_or_eq_of_le le with lt|e
    · exact earlier i (Nat.le_of_lt_succ lt)
    · exact e.symm ▸ eq
  · rintro ⟨h,ok,earlier,no⟩
    exact ⟨h,ok,earlier,fun all => no (all _ (Nat.le_refl _))⟩

theorem finiteTests (n : Nat) (data : Nat → Bool) :
    ∃ h, fitsTo h data n ∧ ¬ fitsTo h data (n+1) := by
  obtain ⟨h,_,pass,fail⟩ := (improvedTest (fun _ => True) data n).mpr
    ⟨fun i => if i ≤ n then data i else !data i, True.intro,
      fun _ le => if_pos le,by
        dsimp only
        rw [if_neg (Nat.not_succ_le_self n)]
        exact fun e => (Bool.not_eq_self _).mp e⟩
  exact ⟨h,pass,fail⟩

/- A669–672。一个统一表示如何扩展可检验的联系？
   取研究者要比较的每一对现象。有限串局部检验仅在连通范围内
   才让单一标记相同。反向把从某一起点可达这一命题当作标记。
   这是对一种“普遍联系”读法的检验，不证明理性必须采用该准则。 -/
def connected {X : Type} (r : X → X → Prop) := ∀ x y, ∃ n, Steps r x n y

theorem oneSystem {X : Type} (r : X → X → Prop) (rev : ∀ x y, r x y → r y x) :
    connected r ↔ ∀ f : X → Prop, (∀ x y, r x y → (f x ↔ f y)) → ∀ x y, f x ↔ f y := by
  constructor
  · intro conn f localEq x y
    obtain ⟨_,path⟩ := conn x y
    induction path with
    | beginAt => exact Iff.rfl
    | more _ e ih => exact ih.trans (localEq _ _ e)
  · intro uniform x y
    have h := uniform (fun z => ∃ n, Steps r x n z)
      (fun a b e => ⟨fun ⟨n,p⟩ => ⟨n+1,.more p e⟩,
        fun ⟨n,p⟩ => ⟨n+1,.more p (rev a b e)⟩⟩) x y
    exact h.mp ⟨0,.beginAt⟩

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

theorem furtherWay :
    ∃ (tried available critical : Nat → Prop),
      (∀ x, tried x → ¬ available x) ∧
      (∃ x, available x ∧ critical x) ∧ ¬ leftOpen tried available critical := by
  refine ⟨fun x => x = 0,fun x => x ≠ 0,fun x => x = 1,
    fun _ h no => no h,⟨1,Nat.one_ne_zero,rfl⟩,?_⟩
  rintro ⟨_,_,_,all⟩
  exact (by decide : (2:Nat) ≠ 1) (all 2 (by decide))

/- A653–661。每一类有共同上位和可再分下位，并不强迫任意可比两级
   中间总有第三级。这里用有限列表为类的位置，以加一项表示分支，
   整个树有一根，无最低层。物种差异的度量还要另给。 -/
def broader (x y : List Bool) := ∃ head, y = head ++ x

theorem branching :
    (∀ x, broader [] x) ∧
    (∀ x, ∃ y z, broader x y ∧ broader x z ∧ y ≠ x ∧ z ≠ x ∧ y ≠ z) ∧
    (¬ ∃ v, broader [] v ∧ broader v [true] ∧ v ≠ [] ∧ v ≠ [true]) := by
  refine ⟨fun x => ⟨x,(List.append_nil _).symm⟩,?_,?_⟩
  · intro x
    have grows : ∀ i : Bool, i::x ≠ x :=
      fun _ eq => Nat.succ_ne_self x.length (congrArg List.length eq)
    exact ⟨true::x,false::x,⟨[true],rfl⟩,⟨[false],rfl⟩,
      grows true,grows false,fun h => Bool.noConfusion (List.cons.inj h).1⟩
  · rintro ⟨v,_,⟨l,eq⟩,notNil,notOne⟩
    cases l with
    | nil => exact notOne eq.symm
    | cons a rest =>
      have h : [] = rest ++ v := (List.cons.inj eq).2
      cases rest with
      | nil => exact notNil h.symm
      | cons _ _ => cases h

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

/- A676–681、695–701。保留一个与世界有别的根据的量化承诺，
   比“有一个规定为理智的最高存在者”弱。用两个相容情形考察
   从同一整套研究成果还能推出什么。 -/
structure OrderView where
  observation : Nat → Bool
  agent : Bool

def Basis (_ : OrderView) (x : Nat) := x = 0
def intelligent (v : OrderView) (x : Nat) := Basis v x ∧ v.agent = true
def empiricalBase (d : Nat → Bool) (p : OrderView → Prop) :=
  ∀ w, w.observation = d → p w

theorem basisNotDescription (d : Nat → Bool) :
    Argument (empiricalBase d) (fun w => ∃ x, Basis w x) ∧
    ¬ Argument (empiricalBase d) (fun w => ∃ x, intelligent w x) ∧
    ¬ Argument (empiricalBase d) (fun w => ¬ ∃ x, intelligent w x) := by
  let u : OrderView := ⟨d,true⟩
  let v : OrderView := ⟨d,false⟩
  -- 通过固定 d 的范围来定义可及性，避免把只在 d 上为真的前提
  -- 当作对每组观察都保持的命题。
  refine ⟨.premise (fun _ _ => ⟨0,rfl⟩),?_⟩
  exact polemic (base := empiricalBase d) (r := fun _ w => w.observation = d)
    (w := u) (u := u) (v := v) (q := fun w => ∃ x, intelligent w x)
    (fun _ b _ w eq _ => b w eq) (fun _ b => b u rfl) rfl rfl
    ⟨0,rfl,rfl⟩ (fun ⟨_,_,h⟩ => Bool.noConfusion h)

/- A687–688。器官用途的否证有量词次序。若某一已检验功能
   行不通，仍可有别的功能。要否定所有用途须对任一候选都能
   给出反驳，不需要同一次观察反驳一切。 -/
theorem particularEnds {E T : Type} (passes : E → T → Prop) :
    (∀ e, ∃ t, ¬ passes e t) → ¬ ∃ e, ∀ t, passes e t := by
  intro refutes
  rintro ⟨e,all⟩
  obtain ⟨t,fails⟩ := refutes e
  exact fails (all t)

theorem oneEndFails :
    ∃ passes : Bool → Bool → Prop,
      (∃ e t, ¬ passes e t) ∧ ∃ e, ∀ t, passes e t :=
  ⟨fun e _ => e = true,⟨false,true,fun bad => Bool.noConfusion bad⟩,⟨true,fun _ => rfl⟩⟩

/- A692–694。论证若以安排者保证世界秩序，又拿世界秩序证明安排者，
   两条条件句相互支持，却没有独立起点。用前文 Argument 作语法检查，
   限定仅这两条条件句可入证，任意层数使用分离规则皆不够。 -/
def closedCircle (p : Bool → Prop) :=
  p = (fun b => b = true → b ≠ false) ∨ p = (fun b => b ≠ false → b = true)

theorem circular :
    ¬ Argument closedCircle (fun b => b = true) ∧
    ¬ Argument closedCircle (fun b => b ≠ false) := by
  have stable : ∀ p, closedCircle p → Settled Eq p :=
    fun _ _ _ _ eq yes => eq ▸ yes
  have ok : ∀ p, closedCircle p → p false := by
    intro p h
    rcases h with eq|eq
    · rw [eq]
      exact fun bad => Bool.noConfusion bad
    · rw [eq]
      exact fun bad => False.elim (bad rfl)
  exact ⟨fun proof => Bool.noConfusion (discipline stable ok proof false rfl),
    fun proof => discipline stable ok proof false rfl rfl⟩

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

/- A734–737、766。一个结果有某个依法先行的条件，仍不确定哪一个。
   两个解释各有唯一原因，且具有同一现象。 -/
theorem wax :
    ∃ cause : Bool → Bool → Prop,
      (∀ w, ∃ i, cause w i ∧ ∀ j, cause w j → i = j) ∧
      ¬ (∃ i, ∀ w, cause w i) ∧
      (∀ i, ¬ FormCriterion (fun _ : Bool => ()) (fun w => cause w i)) := by
  refine ⟨fun w i => i = w,fun w => ⟨w,rfl,fun _ h => h.symm⟩,?_,?_⟩
  · rintro ⟨_,h⟩
    exact Bool.noConfusion ((h false).symm.trans (h true))
  · intro i h
    exact (Bool.not_eq_self _).mp ((formCriterionIff _ _).mp h i (!i) rfl rfl).symm

/- A787–789。一项概念、一个结论与根据唯一。同一对端点可由
   不同的中介确定。把“同一证明根据”单列作一个等价判准。 -/
def via (i j : Nat) := i = 0 ∧ (j = 1 ∨ j = 2) ∨ (i = 1 ∨ i = 2) ∧ j = 3

theorem twoRoutes :
    ∃ m n, via 0 m ∧ via m 3 ∧ via 0 n ∧ via n 3 ∧ m ≠ n :=
  ⟨1,2,.inl ⟨rfl,.inl rfl⟩,.inr ⟨.inl rfl,rfl⟩,
    .inl ⟨rfl,.inr rfl⟩,.inr ⟨.inr rfl,rfl⟩,by decide⟩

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

/- A513–515、520–521。研究可以继续追问，不保证任意多项
   都是已经把握的同类条件。给出一条可以任意延长的追问序列，
   它落在实际给定同类条件中的初段恰有 n 条边。 -/
theorem questions (n : Nat) :
    ∃ ask given : Nat → Nat → Prop,
      (∀ i j, given i j → ask i j) ∧
      (∀ k, ∃ x, Steps ask 0 k x) ∧
      Steps given 0 n n ∧ (¬ ∃ x, Steps given 0 (n+1) x) := by
  let a : Nat → Nat → Prop := fun i j => j = i+1
  let g : Nat → Nat → Prop := fun i j => a i j ∧ j ≤ n
  have ok : ∀ k, k ≤ n → Steps g 0 k k := by
    intro k
    induction k with
    | zero => exact fun _ => .beginAt
    | succ k ih => exact fun h => .more (ih (Nat.le_of_succ_le h)) ⟨rfl,h⟩
  have bound : ∀ k x, Steps g 0 k x → x = k ∧ k ≤ n := by
    intro k x path
    induction path with
    | beginAt => exact ⟨rfl,Nat.zero_le _⟩
    | @more k x y _ edge ih =>
      have eq : y = k+1 := Eq.trans edge.1 (congrArg Nat.succ ih.1)
      exact ⟨eq,eq ▸ edge.2⟩
  refine ⟨a,g,fun _ _ h => h.1,indefinite (fun _ x _ => ⟨x+1,rfl⟩),ok _ (Nat.le_refl _),?_⟩
  exact fun ⟨x,h⟩ => Nat.not_succ_le_self _ (bound _ x h).2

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

/- A807–811。依次区分各人可能、共同可能、个人遵行的结果。 -/
theorem jointCompliance :
    ∃ obey : Bool → Bool → Prop,
      (∀ i, ∃ w, obey w i) ∧ ¬ ∃ w, ∀ i, obey w i :=
  collective

theorem onePerson :
    ∃ obey due : Bool → Bool → Prop,
      (∃ w, ∀ i, obey w i) ∧
      (∀ w, (∀ i, obey w i) → ∀ i, due w i) ∧
      ∃ w i, obey w i ∧ ¬ due w i := by
  refine ⟨fun w i => i = true ∨ w = true, fun w _ => w = true,
    ⟨true,fun _ => Or.inr rfl⟩,?_,⟨false,true,Or.inl rfl,fun h => Bool.noConfusion h⟩⟩
  exact fun _ everyone _ => (everyone false).resolve_left (by decide)

/- A815。共同目的与同一意志。必要的是选择结果能分辨不同意志。 -/
theorem oneWill {I P : Type} (chooses : I → P → Prop)
    (accord : ∀ i j p, chooses i p ↔ chooses j p) :
    (∀ i j : I, i = j) ↔
    (∀ i j, (∀ p, chooses i p ↔ chooses j p) → i = j) :=
  ⟨fun single i j _ => single i j,fun ext i j => ext i j (accord i j)⟩

theorem severalWills :
    ∃ chooses : Bool → Bool → Prop,
      (∀ i j p, chooses i p ↔ chooses j p) ∧
      (∀ i, chooses i true ∧ ¬ chooses i false) ∧ (∃ i j : Bool, i ≠ j) :=
  ⟨fun _ p => p = true,fun _ _ _ => Iff.rfl,
    fun _ => ⟨rfl,fun e => Bool.noConfusion e⟩,⟨true,false,by decide⟩⟩

/- A820–822。是否传达与是否真实。比较同一对象的诸判断。
   单独把判断者知晓其根据不充分写作一项，不等同于不充分本身。 -/
theorem commonError :
    ∃ report : Bool → Bool → Prop,
      (∀ w i j, report w i ↔ report w j) ∧
      (∀ i, report true i) ∧
      ¬ FormCriterion (fun w i => report w i) (fun w => w = true) := by
  refine ⟨fun _ _ => True,fun _ _ _ => Iff.rfl,fun _ => True.intro,?_⟩
  exact fun c => Bool.noConfusion ((formCriterionIff _ _).mp c true false rfl rfl)

def acknowledged (subjective objective aware : Prop) :=
  Faith subjective objective ∧ aware

theorem awareness :
    ∃ s o a : Prop, Faith s o ∧ (a → ¬ o) ∧ ¬ acknowledged s o a :=
  ⟨True,False,False,⟨True.intro,id⟩,fun no => False.elim no,fun h => h.2⟩

/- A824、828–829。若“只知这一办法”要过渡到“任何人的已知办法
   都不能例外”，须排除他人掌握而我未掌握的反例。 -/
theorem doctor :
    ∃ known : Bool → Bool → Prop, (∀ i, known i true) ∧
      (∀ m, known false m → m = true) ∧ ¬ (∀ i m, known i m → m = true) :=
  ⟨fun i m => i = true ∨ m = true,fun _ => Or.inr rfl,
   fun _ h => h.resolve_left (by decide),fun h => Bool.noConfusion (h true false (Or.inl rfl))⟩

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

/- A836。能逐项复述一个体系的定理，在原则改变后仍未必会判断。 -/
theorem wolff :
    ∃ reproduce infer : Bool → Nat → Bool, reproduce false = infer false ∧
      (∀ i, reproduce true i ≠ infer true i) :=
  ⟨fun _ _ => false,fun changed _ => changed,rfl,fun _ h => Bool.noConfusion h⟩
end PhilosophyLean.KantCritiques.KrV.CriticalUse

namespace PhilosophyLean.KantCritiques.KpV.Readings

/- 第27页对读第一批判B。n 是已经完成的分割深度，切勿把它当作空间的单位。 -/
theorem noLastLevel :
    (∀ n : Nat, ∃ m, n < m) ∧ ¬ (∃ m : Nat, ∀ n, n ≤ m) := by
  refine ⟨fun n => ⟨n+1,Nat.lt_succ_self n⟩,?_⟩
  rintro ⟨m,h⟩
  exact Nat.not_succ_le_self m (h (m+1))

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

/- 第186–187、192页。若确有落入同一时空系列的候选项，其归属和
   无条件性同断为真即冲突。若只是讨论不可能的候选，不作存在推断。 -/
theorem scopeOfContradiction {X : Type} (inSeries free : X → Prop)
    (conditioned : ∀ x, inSeries x → ¬ free x) :
    (∀ x, inSeries x → free x) ↔ ¬ ∃ x, inSeries x := by
  constructor
  · intro h ⟨x,s⟩
    exact conditioned x s (h x s)
  · intro h x s
    exact False.elim (h ⟨x,s⟩)

/- 217页。提出的两项中恰知一项。 -/
theorem mixedKnowledge :
    ∃ know : Bool → Prop, (¬ ∀ i, know i) ∧ ¬ (∀ i, ¬ know i) := by
  exact ⟨fun i => i = true,fun h => Bool.noConfusion (h false),fun h => h true rfl⟩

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

def twoWays : Order Bool := ⟨fun _ => True,fun _ => True,fun _ => True,fun b => b = true⟩

theorem subjectOnly :
    Need possibleOrders (Complete twoWays) ∧ Need possibleOrders twoWays.throughAuthor ∧
      (∃ w, Fitting possibleOrders twoWays w ∧ ¬ twoWays.throughAuthor w) ∧
      (∃ w, Fitting possibleOrders twoWays w ∧ twoWays.throughAuthor w) := by
  have a : Need possibleOrders (Complete twoWays) := fun _ _ => ⟨True.intro,True.intro⟩
  have b : Need possibleOrders twoWays.throughAuthor := fun _ h => h
  exact ⟨a,b,⟨false,⟨True.intro,True.intro,True.intro⟩,Bool.noConfusion⟩,
    (selection possibleOrders twoWays a b).1⟩

/- 第283–286页。S 是情境，辨认纯粹性与身体力行分开记。
   只有增加行动者采纳榜样之根据的条件，才可从判断到行动价值。 -/
theorem admiration {S : Type} (exemplar act : S → Deed)
    (seen : ∀ s, Worth (exemplar s)) (conforms : ∀ s, (act s).conforms)
    (copy : ∀ s, (act s).motive = (exemplar s).motive) : ∀ s, Worth (act s) := by
  intro s
  refine ⟨conforms s,?_⟩
  rw [copy s]
  exact (seen s).2

theorem admirationAlone :
    ∃ exemplar act : Nat → Deed, (∀ n, Worth (exemplar n)) ∧
      (∀ n, (act n).conforms) ∧ (∀ n, ¬ Worth (act n)) := by
  obtain ⟨d,no,yes,_⟩ := lowerSurvives
  let e : Deed := ⟨True,fun g => g = .form,⟨.form,rfl⟩⟩
  exact ⟨fun _ => e,fun _ => d,fun _ => ⟨True.intro,fun _ => Iff.rfl⟩,
    fun _ => yes,fun _ => no⟩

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

theorem alternativeGround :
    ∃ sand pine : Bool → Prop, (∃ w, sand w ∧ pine w) ∧
       (∀ w, sand w → pine w) ∧ ¬ (∀ w, pine w → sand w) :=
  ⟨fun b => b = true,fun _ => True,⟨true,rfl,True.intro⟩,fun _ _ => True.intro,
    fun h => Bool.noConfusion (h false True.intro)⟩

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

/- §§72–74、§80。由意图论的一个实例到全体有意，和由共一主体到
   知性规定的因果同样需要别的条件。 -/
theorem localIntent :
    ∃ (root : Bool → Unit) (intended : Bool → Prop),
      (∀ x y, root x = root y) ∧ (∃ x, intended x) ∧ ¬ (∀ x, intended x) :=
  ⟨fun _ => (),fun b => b = true,fun _ _ => rfl,⟨true,rfl⟩,
    fun h => Bool.noConfusion (h false)⟩

/- §§75–77。同一概念可有形态相异的两个对象时，没有从此概念
   唯一恢复形态的函数。把整个给定对象保留作输入时则无此障碍。
   这个信息差本身没有推出任何原因的意图。 -/
theorem noReconstruction {X C F : Type} (concept : X → C) (form : X → F)
    {x y : X} (same : concept x = concept y) (different : form x ≠ form y) :
    (¬ ∃ recover : C → F, ∀ z, recover (concept z) = form z) ∧
    (∃ recover : C × X → F, ∀ z, recover (concept z,z) = form z) := by
  refine ⟨?_,⟨fun z => form z.2,fun _ => rfl⟩⟩
  rintro ⟨f,h⟩
  exact different ((h x).symm.trans ((congrArg f same).trans (h y)))

theorem finiteIsNotAll :
    ∃ (discursive needsIdea : Bool → Prop), (∃ i, discursive i) ∧
      (∀ i, discursive i → needsIdea i) ∧ ¬ (∀ i, needsIdea i) :=
  ⟨fun i => i = true,fun i => i = true,⟨true,rfl⟩,fun _ h => h,
    fun h => Bool.noConfusion (h false)⟩

/- §78。任意给定两个确定的研究规则，总能构造出一个同时保留二者
   输出的配对。除非对何谓实在根据另加限制，并行不推出同源。 -/
theorem jointRules {X M T R : Type} (mechanical : X → M) (ends : X → T)
    (origin : X → R) {x y : X} (common : origin x = origin y)
    (diverge : ends x ≠ ends y) :
    (∃ both : X → M × T, ∀ z, (both z).1 = mechanical z ∧ (both z).2 = ends z) ∧
    ¬ (∃ law : R → M × T, ∀ z, law (origin z) = (mechanical z,ends z)) := by
  refine ⟨⟨fun z => (mechanical z,ends z),fun _ => ⟨rfl,rfl⟩⟩,?_⟩
  rintro ⟨f,h⟩
  exact diverge (congrArg Prod.snd ((h x).symm.trans ((congrArg f common).trans (h y))))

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
    {x y} (xy : requires x y) (yx : requires y x) :
    ¬ FinalEnd requires x ∧ ¬ FinalEnd requires y :=
  ⟨fun h => h ⟨y,xy⟩,fun h => h ⟨x,yx⟩⟩

/- §83，AA V 431–432。文化使人能自定目的。技能只是其中一项条件。此例
给出同一手段表，选择随主体而变。prepareOnly 又采用 endBeyondNature 的分类。 -/
theorem skillAndChoice :
    ∃ (means : Bool → Bool → Prop) (select : Bool → Bool) (worthy : Bool → Prop),
      (∀ e, ∃ m, means m e) ∧ (∀ s, ∃ m, means m (select s)) ∧
      worthy (select true) ∧ ¬ worthy (select false) :=
  ⟨Eq,id,fun e => e = true,fun e => ⟨e,rfl⟩,fun e => ⟨e,rfl⟩,rfl,Bool.noConfusion⟩

theorem prepareOnly {X : Type} {natural moral : X → Prop} {requires : X → X → Prop}
    (conditioned : ∀ x, natural x → ∃ y, requires x y)
    (alternatives : ∀ x, natural x ∨ moral x)
    {culture endPoint : X} (prepares : natural culture) (endGoal : FinalEnd requires endPoint) :
    moral endPoint ∧ culture ≠ endPoint ∧ ¬ FinalEnd requires culture := by
  have h := endBeyondNature conditioned alternatives endGoal
  exact ⟨h.1,fun eq => h.2 (eq ▸ prepares),fun f => f (conditioned culture prepares)⟩

/- §§85–86、总注。观察范围即使覆盖一切自然配置，只要有两个设想
   在范围内逐项相同，仍未确定整个配置为何存在。 -/
theorem allData {W X D : Type} (readout : W → X → D) (ultimate : W → Prop)
    {u v} (agree : ∀ x, readout u x = readout v x)
    (yes : ultimate u) (no : ¬ ultimate v) :
    ¬ KrV.Settled (fun a b => ∀ x, readout a x = readout b x) ultimate :=
  KrV.separates (u := u) (v := v) agree yes no

/- 每条意向可判别，容许意向之外还有一项问题无法判别。
   部分任务可以无限多。 -/
theorem examineIntentions :
    ∃ (knows : Option Nat → Prop),
       (∀ n, knows (some n)) ∧ ¬ (∀ q, knows q) :=
  ⟨fun q => q ≠ none,fun _ h => Option.noConfusion h,fun h => h none rfl⟩

theorem coversEverything {Q I : Type} (relevant : I → Q) (knows : Q → Prop)
    (adequate : ∀ i, knows (relevant i)) (covers : ∀ q, ∃ i, relevant i = q) :
    ∀ q, knows q := by
  intro q
  obtain ⟨i,rfl⟩ := covers q
  exact adequate i

/- §§87–89。把法则的适用、外在符合和道德价值放进不同列。
   第416页注的区别也适用于第421–423页所给的两种反向设例。 -/
theorem underLaw :
    ∃ deed : Bool → KpV.Deed, (∀ b, KpV.pureLaw.valid () b) ∧
       KpV.Worth (deed true) ∧ ¬ (deed false).conforms ∧ ¬ KpV.Worth (deed false) := by
  let d : Bool → KpV.Deed := fun b => ⟨b = true,fun g => g = .form,⟨.form,rfl⟩⟩
  exact ⟨d,fun _ => True.intro,⟨rfl,fun _ => Iff.rfl⟩,Bool.noConfusion,
    fun h => Bool.noConfusion h.1⟩

theorem sincereUnbeliever :
    ∃ d : Bool → KpV.Deed, (∀ b, (d b).conforms) ∧
      KpV.Worth (d false) ∧ ¬ KpV.Worth (d true) := by
  let d : Bool → KpV.Deed := fun b =>
    ⟨True,fun g => g = (if b then .matter else .form),⟨_,rfl⟩⟩
  exact ⟨d,fun _ => True.intro,⟨True.intro,fun _ => Iff.rfl⟩,
    KpV.noVirtueFromHappiness (x := d true) rfl⟩

/- §88。由任务推出拟议的效果与自然相容，另添作者条件才走第二步。 -/
theorem secondInference {W : Type} (p : KpV.Project W)
    (goal nature author : W → Prop)
    (task : KpV.Need p goal) (requiresAid : ∀ w, goal w → nature w)
    (onlyWay : ∀ w, p.admissible w → goal w → nature w → author w) :
    KpV.Need p nature ∧ KpV.Need p author ∧ (∃ w, p.speculative w ∧ author w) := by
  have n : KpV.Need p nature := fun w a => requiresAid w (task w a)
  have h : KpV.Need p author := fun w a => onlyWay w a (task w a) (n w a)
  exact ⟨n,h,KpV.primacy h⟩

theorem compatibilityAlone :
    ∃ p : KpV.Project Bool, KpV.Need p (KpV.Complete KpV.distribution) ∧
      (∃ author : Bool → Prop, (∃ w, p.speculative w ∧ author w) ∧ ¬ KpV.Need p author) :=
  ⟨KpV.possibleOrders,fun _ h => ⟨True.intro,h⟩,fun w => w = false,
    ⟨false,True.intro,rfl⟩,fun h => Bool.noConfusion (h true rfl)⟩

/- §§88、90及总注。保持关系模式而变更承载者的内在属性。 -/
theorem sharedRelation :
    ∃ (effect : Bool → Nat → Nat) (discursive : Bool → Prop),
      (∀ x, effect false x = effect true x) ∧
      (∃ x, effect true x ≠ x) ∧
      ¬ KrV.Settled (fun a b => ∀ x, effect a x = effect b x) discursive := by
  refine ⟨fun _ => Nat.succ,fun b => b = true,fun _ => rfl,⟨0,by decide⟩,?_⟩
  exact KrV.separates (u := true) (v := false) (fun _ => rfl) rfl Bool.noConfusion

/- 同类根据虽可逐层扩充，但若每一层都无法分辨相反两例，
   它们的联合也不够。此处用同一对案例，不能只要求各层各有其例。 -/
theorem noCompletion {X : Type} (evidence : Nat → X → X → Prop) (p : X → Prop)
    {a b} (same : ∀ n, evidence n a b) (yes : p a) (no : ¬ p b) :
    ¬ KrV.Settled (fun x y => ∀ n, evidence n x y) p :=
  KrV.separates (u := a) (v := b) same yes no

theorem varyingWitness :
    ∃ (test : Nat → Nat → Nat → Prop) (p : Nat → Prop),
      (∀ n, ¬ KrV.Settled (test n) p) ∧ KrV.Settled (fun x y => ∀ n, test n x y) p := by
  let t := fun n x y : Nat => (n < x ∧ n < y) ∨ x = y
  let p := fun x : Nat => ∃ n, x = n+n
  refine ⟨t,p,?_,?_⟩
  · intro n
    exact KrV.separates (u := n+n+2) (v := n+n+3) (Or.inl ⟨by omega, by omega⟩)
      ⟨n+1,by omega⟩ (fun ⟨_k,_h⟩ => by omega)
  · intro x y h
    have eq : x = y := (h x).resolve_left (fun a => Nat.lt_irrefl _ a.1)
    subst y
    exact id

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

/- §§91、总注第467–468页。取消自然组织迹象，原有的实践模型仍成立。 -/
theorem noTraces :
    ∃ trace : Bool → Prop, (∀ w, ¬ trace w) ∧
      KrV.Faith (KpV.Need KpV.possibleOrders KpV.distribution.throughAuthor)
        (∀ w, KpV.possibleOrders.speculative w → KpV.distribution.throughAuthor w) ∧
      ¬ KrV.Settled (fun a b => trace a ↔ trace b) KpV.distribution.throughAuthor :=
  ⟨fun _ => False,fun _ h => h,moralProofModel.1,
    KrV.separates (u := true) (v := false) Iff.rfl rfl Bool.noConfusion⟩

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

/- A220–221，239。两条异线有两个公共端点是两边围图的必要条件。
   先只给关联表，可让这一条件得到满足。加入两点定一直线便不行。
   这是对两套条件的比较，不是从纯逻辑证明空间结构。 -/
def PairOfSides {P L : Type} (onLine : P → L → Prop) :=
  ∃ a b x y, a ≠ b ∧ x ≠ y ∧ onLine a x ∧ onLine b x ∧ onLine a y ∧ onLine b y

theorem enclosure :
    PairOfSides (fun _ _ : Bool => True) ∧
    ∀ {P L : Type} (onLine : P → L → Prop),
      (∀ a b x y, a ≠ b → onLine a x → onLine b x → onLine a y → onLine b y → x = y) →
      ¬ PairOfSides onLine := by
  refine ⟨⟨false,true,false,true,by decide,by decide,⟨⟩,⟨⟩,⟨⟩,⟨⟩⟩,?_⟩
  intro P L onLine unique ⟨a,b,x,y,d,n,u,v,r,s⟩
  exact n (unique a b x y d u v r s)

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

/- A226–228，B 7464–7469。已见铁屑运动，候选原因可足以产生它。
   若另一个候选也行，结果本身无法辨出前者。反推所缺的是替代
   路径的排除。此处没有判定康德所用物理学究竟容许哪些原因。 -/
theorem direction :
    ∃ (cause effect : Bool × Bool → Prop),
      (∀ w, cause w → effect w) ∧ (∃ w, cause w) ∧ (∃ w, ¬ effect w) ∧
      ¬ FormCriterion effect cause := by
  let c := fun w : Bool × Bool => w.1 = true
  let e := fun w : Bool × Bool => w.1 = true ∨ w.2 = true
  refine ⟨c,e,fun _ h => Or.inl h,⟨(true,false),rfl⟩,
    ⟨(false,false),fun h => h.elim Bool.noConfusion Bool.noConfusion⟩,?_⟩
  intro test
  have same : e (true,true) = e (false,true) :=
    propext ⟨fun _ => Or.inr rfl,fun _ => Or.inl rfl⟩
  exact Bool.noConfusion ((formCriterionIff _ _).mp test (true,true) (false,true) same rfl)

theorem discriminatingTrace {W : Type} (trace source alternative : W → Prop)
    (options : ∀ w, trace w → source w ∨ alternative w) :
    (∀ w, trace w → source w) ↔
    ¬ ∃ w, trace w ∧ alternative w ∧ ¬ source w := by
  constructor
  · exact fun h ⟨w,t,_,n⟩ => n (h w t)
  · intro no w t
    rcases options w t with h | h
    · exact h
    · exact Classical.byContradiction (fun n => no ⟨w,t,h,n⟩)

/- B 序 1072–1077、1119–1125；正文 7438–7460。逐一另有所依并不保证
   全部表象有一个在它们以外的参照。两项互指只是较弱读法的反例。 -/
theorem privatePair :
    ∃ depends : Bool → Bool → Prop,
      (∀ i, ∃ j, depends i j ∧ j ≠ i) ∧ ¬ ∃ j, ∀ i, depends i j := by
  refine ⟨fun i j => j ≠ i,?_,fun ⟨j,h⟩ => h j rfl⟩
  intro i
  cases i
  · exact ⟨true,by decide,by decide⟩
  · exact ⟨false,by decide,by decide⟩

/- B 7438–7451、7497–7514，联读第一类比。将共同参照只要求于起点与
   每一取样时刻，借有限候选和无中断条件取得全程在场者。对每个纯
   内在候选须另给一个缺席时刻。知觉所对的东西与对它的表象分开。 -/
theorem datedReference {R : Type} {s : Sensibility R} (p : Perception s)
    (present : Nat → R → Prop) (base : List R)
    (first : ∀ x, present 0 x → x ∈ base)
    (joint : ∀ t, JointAnchor present 0 t)
    (interval : ∀ x i j, present 0 x → i ≤ j → present j x → present i x)
    (either : ∀ x, Lasts present x ∨ ∃ i, ¬ present i x)
    (seen : ∀ x, present 0 x → p.perceived x)
    (divide : ∀ x, s.outer x ∨ ∃ t, ¬ present t x) :
    ∃ x, Lasts present x ∧ p.perceived x ∧ Actual p x ∧ s.spatial x ∧ s.temporal x := by
  obtain ⟨x,h⟩ := anchorWithFiniteCandidates present base first joint interval either
  have out := (divide x).resolve_right (fun ⟨t,no⟩ => no (h t))
  have obs := seen x (h 0)
  have f := forms s (p.receives x obs)
  exact ⟨x,h,obs,Or.inl obs,f.2 out,f.1⟩

/- B 7516–7528。可由真知觉再生而无与眼前所表象者相应的实物。
   用序号表示表象事例。第二项以第一项为来源，不强求两次同指。 -/
theorem dream :
    ∃ (corresponds : Nat → Prop) (source : Nat → Nat),
      (∀ i, corresponds i ∨ (source i < i ∧ corresponds (source i))) ∧ ¬ corresponds 1 := by
  refine ⟨fun i => i = 0,fun _ => 0,?_,by decide⟩
  intro i
  cases i with
  | zero => exact Or.inl rfl
  | succ n => exact Or.inr ⟨Nat.zero_lt_succ n,rfl⟩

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

/- B 7782–7795。后来静止不保证当时原可静止。令两组历程均实际
   先动后静，只在同一早先时刻能否代以静止方面相差。 -/
theorem atThatTime :
    ∃ moving : Bool → Bool → Nat → Prop,
      (∀ k, moving k true 0 ∧ ¬ moving k true 1) ∧
      (∀ t, moving false true t ↔ moving true true t) ∧
      (∃ w, ¬ moving true w 0) ∧ ¬ ∃ w, ¬ moving false w 0 :=
  ⟨fun k w t => t = 0 ∧ (k = false ∨ w = true),
   fun _ => ⟨⟨rfl,Or.inr rfl⟩,fun h => Nat.noConfusion h.1⟩,
   fun _ => ⟨fun h => ⟨h.1,Or.inr rfl⟩,fun h => ⟨h.1,Or.inl rfl⟩⟩,
   ⟨false,fun h => h.2.elim Bool.noConfusion Bool.noConfusion⟩,
   fun ⟨_,n⟩ => n ⟨rfl,Or.inl rfl⟩⟩

end PhilosophyLean.KantCritiques.KrV.Postulates

namespace PhilosophyLean.KantCritiques.KpV.Empiricism

open KrV

/- 第26–28页。任一深度可在某次检查中达到，与一次检查到达一切
   深度不同。对任意深度，停止延伸的模型与继续延伸的模型在此前
   所有可见步骤上一致。这里尚未把经验论等同于任何一种限深论。 -/
def cut (n : Nat) (i j : Nat) := i < n ∧ j = i+1

theorem sameInspection (n : Nat) :
    (∀ k y, k ≤ n → (Steps (cut n) 0 k y ↔ Steps (fun i j => j = i+1) 0 k y)) ∧
    (∃ y, Steps (fun i j : Nat => j = i+1) 0 (n+1) y) ∧
    ¬ ∃ y, Steps (cut n) 0 (n+1) y := by
  have len : ∀ k y, Steps (fun i j : Nat => j = i+1) 0 k y → y = k := by
    intro k y h
    induction h with
    | beginAt => rfl
    | more _ e ih => exact e.trans (congrArg Nat.succ ih)
  have short : ∀ k y, Steps (cut n) 0 k y → Steps (fun i j => j = i+1) 0 k y ∧ k ≤ n := by
    intro k y h
    induction h with
    | beginAt => exact ⟨.beginAt,Nat.zero_le _⟩
    | more _ e ih =>
      have eq := len _ _ ih.1
      exact ⟨.more ih.1 e.2,eq ▸ e.1⟩
  obtain ⟨y,h,_⟩ := (Precepts.depthTest n).1 (n+1)
  refine ⟨fun k y le => ⟨fun a => (short k y a).1,?_⟩,⟨y,h⟩,
    fun ⟨_,a⟩ => Nat.not_succ_le_self n (short _ _ a).2⟩
  intro path
  induction path with
  | beginAt => exact .beginAt
  | more h e ih =>
    exact .more (ih (Nat.le_of_succ_le le)) ⟨(len _ _ h).symm ▸ le,e⟩

/- B 5827–5853、13788–13798。外物的空间规定由投影取得。几何允许
   的每次继续须可在显象上落实；这条额外要求与单向投影不同。 -/
theorem fromGeometry {X Y : Type} (space : X → Y)
    (physical : X → X → Prop) (geometric : Y → Y → Prop)
    (lift : ∀ x z, geometric (space x) z → ∃ y, physical x y ∧ space y = z)
    (x : X) {n : Nat} {z : Y} (g : Steps geometric (space x) n z) :
    ∃ y, Steps physical x n y ∧ space y = z := by
  induction g with
  | beginAt => exact ⟨x,.beginAt,rfl⟩
  | more _ e ih =>
    obtain ⟨y,p,rfl⟩ := ih
    obtain ⟨u,a,b⟩ := lift y _ e
    exact ⟨u,.more p a,b⟩

/- 第37–38页。允许行动者另有资源时，储蓄劝告可不再适用。
   反之在所有情形均提出要求，仍未决定禁令的实践正当性。 -/
theorem twoCommands :
    ∃ (requires : Bool → Bool → Prop) (right : Bool → Prop),
      (∀ rule situation, requires rule situation) ∧
      right true ∧ ¬ right false ∧
      ¬ KrV.APath1781.FormCriterion requires right := by
  refine ⟨fun _ _ => True,fun r => r = true,fun _ _ => ⟨⟩,rfl,by decide,?_⟩
  intro f
  exact Bool.noConfusion ((KrV.APath1781.formCriterionIff _ _).mp f true false rfl rfl)

end PhilosophyLean.KantCritiques.KpV.Empiricism

namespace PhilosophyLean.KantCritiques.KU.NaturalEnds

open KrV.APath1781

/- §§61–62。容许依一个原则处理所有给定任务，对其中一个特定的
   形式是否引起自由游戏仍无决定力。采用§58的适用性模型。 -/
theorem oneRule :
    ∃ (t : Taste Bool Bool Unit) (solves : Bool → Nat → Prop),
      (∀ x k, solves x k) ∧ ¬ FormCriterion solves (Exemplary t) := by
  obtain ⟨t,_,_,_,_,no⟩ := Discovery.formTrial
  refine ⟨t,fun _ _ => True,fun _ _ => ⟨⟩,?_⟩
  intro h
  exact no (fun x y _ => (formCriterionIff _ _).mp h x y rfl)

/- §63。每一次上溯都检查不可缺少性。必要手段的串联不需要把
   末项已是自然目的写入关系。 -/
theorem neededAlong {X W : Type} (existsAt : W → X → Prop) (needs : X → X → Prop)
    (required : ∀ a b, needs a b → ∀ w, existsAt w a → existsAt w b)
    {x y : X} {n : Nat} (chain : KrV.Steps needs x n y) :
    ∀ w, existsAt w x → existsAt w y := by
  induction chain with
  | beginAt => exact fun _ h => h
  | more _ e ih => exact fun w h => required _ _ e w (ih w h)

/- §§63–64。两种手段各有用且各在某一情形独自够用，故即便保留
   受益者的存在，也只保留析取。 -/
theorem replaceable :
    ∃ (sustains : Bool → Bool → Prop),
      (∀ w, ∃ m, sustains w m) ∧
      (∀ m, ∃ w, sustains w m) ∧ ¬ ∃ m, ∀ w, sustains w m :=
  ⟨Eq,fun w => ⟨w,rfl⟩,fun m => ⟨m,rfl⟩,fun ⟨_,h⟩ =>
    Bool.noConfusion ((h false).trans (h true).symm)⟩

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

/- A426、432，B 转录 11513–11520、11636–11645。
   back a b 读作 b 先于 a。一次完成的相继综合从某一步起逐项排入，
   每个先行项占一个更早的步骤。以自然数编号是本次对“完成”的
   强读法。若先后可比较，任何这种编号都会给出一个最早状态。
   以下直接在已知某状态时向更小的编号寻找，不要求预知总项数。 -/
def First {X : Type} (back : X → X → Prop) (x : X) := ∀ y, ¬ back x y

theorem firstFromOrder {X : Type} (back : X → X → Prop)
    (slot : X → Nat) (before : ∀ x y, back x y → slot y < slot x)
    (compare : ∀ x y, x = y ∨ back x y ∨ back y x) (now : X) :
    ∃ b, First back b ∧ ∀ y, y ≠ b → back y b := by
  have search : ∀ k x, slot x ≤ k → ∃ b, First back b := by
    intro k
    induction k with
    | zero =>
      intro x h
      exact ⟨x,fun y e => Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (before x y e) h)⟩
    | succ k ih =>
      intro x h
      by_cases prev : ∃ y, back x y
      · obtain ⟨y,e⟩ := prev
        exact ih y (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (before x y e) h))
      · exact ⟨x,fun y e => prev ⟨y,e⟩⟩
  obtain ⟨b,h⟩ := search _ now (Nat.le_refl _)
  exact ⟨b,h,fun y d => ((compare y b).resolve_left d).resolve_right (h y)⟩

/- 旧 chronologyModel 把查考方向同发生方向分开。现在补证：
   每一已指定的较早状态距今都只有有限步，今时也是最后位置，
   却没有可贯穿全体的正向编号。模型不自称为一项完成的综合。 -/
theorem endingWithoutStart :
    (∀ n, Experience recordOfPast history n ∧ ObjectiveOrder earlierState n) ∧
    (∀ n, n ≠ 0 → Prior earlierState 0 n) ∧
    (∀ n, Steps (fun x y : Nat => x = y+1) n n 0) ∧
    (¬ ∃ x, First (Prior earlierState) x) ∧
    ¬ ∃ slot : Nat → Nat, ∀ i j, Prior earlierState i j → slot j < slot i := by
  have never : ¬ ∃ x, First (Prior earlierState) x :=
    fun ⟨x,h⟩ => h (x+1) ⟨Nat.lt_succ_self _,True.intro⟩
  refine ⟨fun n => ⟨chronologyModel.1 n,chronologyModel.2.1 n⟩,
    fun n h => ⟨Nat.pos_of_ne_zero h,True.intro⟩,?_,never,?_⟩
  · have journey : ∀ k t, Steps (fun x y : Nat => x = y+1) (t+k) k t := by
      intro k
      induction k with
      | zero => exact fun _ => .beginAt
      | succ k ih =>
        intro t
        rw [Nat.add_succ,← Nat.succ_add]
        exact .more (ih (t+1)) rfl
    intro n
    simpa using journey n 0
  · intro ⟨slot,h⟩
    have cmp : ∀ i j, i = j ∨ Prior earlierState i j ∨ Prior earlierState j i := by
      intro i j
      rcases Nat.lt_trichotomy i j with r | r | r
      · exact Or.inr (Or.inl ⟨r,True.intro⟩)
      · exact Or.inl r
      · exact Or.inr (Or.inr ⟨r,True.intro⟩)
    obtain ⟨x,b,_⟩ := firstFromOrder _ slot h cmp 0
    exact never ⟨x,b⟩

/- A426、428 两注、A432。距离按固定单位计。第 i 步可以取任意
   有限量，甚至每步变大。实作中 covered 表示至此已综合的部分。
   只要求其范围不超过各步所取的合计。给定界线的直观另列一支。 -/
def Bounded {X : Type} (radius : X → Nat) := ∃ r, ∀ x, radius x ≤ r

theorem spatialThesis {X : Type} (radius : X → Nat) (limit : Prop)
    (edge : limit → Bounded radius)
    (total : limit ∨ ∃ (take : Nat → Nat) (covered : Nat → X → Prop),
      (∀ n x, covered n x → radius x ≤ SumOfParts take n) ∧ ∃ n, ∀ x, covered n x) :
    Bounded radius := by
  rcases total with border | ⟨take,covered,h,n,all⟩
  · exact edge border
  · exact ⟨SumOfParts take n,fun x => h n x (all x)⟩

/- 即使每个位置都同时实有，且任给有限的已选位置都能被一次
   有限考察包住，仍未得到包住所有位置的同一次考察。
   不把无界当作“具有一个最大的数”。 -/
theorem everySample :
    (∀ xs : List Nat, ∃ r, ∀ x, x ∈ xs → x ≤ r) ∧
    ¬ Bounded (fun x : Nat => x) := by
  constructor
  · intro xs
    induction xs with
    | nil => exact ⟨0,fun _ h => by cases h⟩
    | cons a xs ih =>
      obtain ⟨r,h⟩ := ih
      refine ⟨max a r,?_⟩
      intro x m
      cases m with
      | head => exact Nat.le_max_left _ _
      | tail _ e => exact Nat.le_trans (h _ e) (Nat.le_max_right _ _)
  · exact fun ⟨r,h⟩ => Nat.not_succ_le_self r (h (r+1))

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

/- 两个候选时位试验。只可诉诸空时间本身时，选不出一项。
   允许一个不由空时给出的标志，便能区分。未说明这种根据真有
   可能，更未以此反证康德。 -/
theorem additionalCondition :
    ∃ (world : Bool → Prop) (prior : Bool → Bool → Prop),
      Begins prior world true ∧ ¬ HasGround (fun _ => ()) world true ∧
      HasGround id world true := by
  refine ⟨fun t => t = true,fun u t => u = false ∧ t = true,
    ⟨rfl,⟨false,rfl,rfl⟩,fun _ e h => Bool.noConfusion (e.1.symm.trans h)⟩,?_,?_⟩
  · exact fun h => Bool.noConfusion ((sufficientAt _ _ _).mp h false rfl)
  · exact (sufficientAt _ _ _).mpr (fun _ h => h.symm)

/- 时间正题得最先项，反题以此前有空时为开端。共同采用一种
   无下界的时位次序，才可排除第一项前没有时位的情况。 -/
theorem firstWithoutBefore :
    First (fun t u : Nat => u < t) 0 ∧
      ¬ ∃ t, Begins (fun u t : Nat => u < t) (fun _ => True) t :=
  ⟨fun _ => Nat.not_lt_zero _,fun ⟨_,_,⟨u,e⟩,no⟩ => no u e True.intro⟩

/- A427、429、431、433。为使世界整体与外面的空处发生实在的
   界定关系，须有可直观的界定项。该项作为外物又不能不属世界。 -/
theorem externalLimit {X : Type} (member seen bounds : X → Prop)
    (exhaustive : ∀ x, seen x → member x)
    (relatum : ∀ x, bounds x → seen x) :
    ¬ ∃ x, ¬ member x ∧ bounds x :=
  fun ⟨x,out,b⟩ => out (exhaustive x (relatum x b))

/- 同一关系条件下内部量度仍可有上界。把有界说成被外物所限
   需要另作论证。反模型用两个点，中间一处空，外部仍可延伸。 -/
theorem internalSpan :
    ∃ (member : Nat → Prop) (bounds : Nat → Prop),
      member 0 ∧ member 2 ∧ ¬ member 1 ∧
      (∀ x, member x → x ≤ 2) ∧ (∀ r, ∃ x, r < x ∧ ¬ member x) ∧
      (∃ x, bounds x) ∧ ¬ ∃ x, ¬ member x ∧ bounds x := by
  let m := fun x : Nat => x = 0 ∨ x = 2
  let b := fun x : Nat => x = 2
  have le : ∀ x, m x → x ≤ 2 := by
    intro x h
    rcases h with rfl | rfl
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  refine ⟨m,b,Or.inl rfl,Or.inr rfl,by decide,le,?_,⟨2,rfl⟩,
    externalLimit m m b (fun _ h => h) (fun _ h => Or.inr h)⟩
  intro r
  have high := Nat.lt_succ_self (max r 2)
  exact ⟨_,Nat.lt_of_le_of_lt (Nat.le_max_left r 2) high,
    fun h => Nat.not_succ_le_self (max r 2) (Nat.le_trans (le _ h) (Nat.le_max_right _ _))⟩

/- A429 注。把一切位置同时平移任意量，所有内部距离不变。
   全体在空空间中运动或静止，不由这些关系决定。 -/
def place (drift : Bool) (time point : Nat) := point + (if drift then time else 0)

theorem worldMotion :
    (∀ t x y, place true t x - place true t y = place false t x - place false t y) ∧
    ¬ Settled (fun i j => ∀ t x y, place i t x - place i t y =
      place j t x - place j t y) (fun i => ∀ x, place i 0 x = place i 1 x) := by
  have eq : ∀ t x y, place true t x - place true t y = place false t x - place false t y :=
    fun t x y => Nat.add_sub_add_right x t y
  exact ⟨eq,separates (u:=false) (v:=true) (fun t x y => (eq t x y).symm)
    (fun _ => rfl) (fun h => Nat.zero_ne_one (h 0))⟩

/- A517–522。回溯可继续，不等于某种材料必须一直出现。到指定
   阶段换一类条件，实际掌握的记录也在同一阶段停止。 -/
theorem changeOfSeries (k : Nat) :
    ∃ (step : Nat → Nat → Prop) (sameKind known : Nat → Prop),
      (∀ n, ∃ y, Steps step 0 n y) ∧ (∀ x, ∃ y, step x y) ∧
      (∀ i, i ≤ k → sameKind i ∧ known i) ∧
      (∀ y, step k y → ¬ sameKind y ∧ ¬ known y) := by
  let step := fun x y : Nat => y = x+1
  exact ⟨step,fun i => i ≤ k,fun i => i ≤ k,
    indefinite (fun _ x _ => ⟨x+1,rfl⟩),fun x => ⟨x+1,rfl⟩,
    fun _ h => ⟨h,h⟩,fun _ e => by
      change _ = k+1 at e
      subst_vars
      exact ⟨Nat.not_succ_le_self _,Nat.not_succ_le_self _⟩⟩

/- A421–425 的合并检验。两方共用同一时位域，并假设其中每个时位
   都有更早时位。正题的相继编号只给有世界的时位。先从编号抽出
   最早项，再查反题所需的两项要求能否同时保留。 -/
theorem sharedTime {T K : Type} (before : T → T → Prop) (world : T → Prop)
    (now : T) (existsNow : world now) (prior : ∀ t, ∃ u, before u t)
    (compare : ∀ x y, x = y ∨ before x y ∨ before y x)
    (slot : T → Nat)
    (finished : ∀ x y, world x → world y → before x y → slot x < slot y)
    (conditions : T → K)
    (same : ∀ u t, before u t → (∀ v, before v t → ¬ world v) →
      conditions t = conditions u) :
    ∃ t, Begins before world t ∧ ¬ HasGround conditions world t := by
  let B := fun x y : Subtype world => before y.val x.val
  have cmp : ∀ x y, x = y ∨ B x y ∨ B y x := by
    intro x y
    rcases compare x.val y.val with e | h | h
    · left
      cases x
      cases y
      cases e
      rfl
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  obtain ⟨b,h,_⟩ := firstFromOrder B (fun x => slot x.val)
    (fun x y => finished _ _ y.property x.property) cmp ⟨now,existsNow⟩
  have empty : ∀ v, before v b.val → ¬ world v := fun v p w => h ⟨v,w⟩ p
  obtain ⟨u,e⟩ := prior b.val
  exact ⟨_,⟨b.property,⟨u,e⟩,empty⟩,fun g =>
    empty u e ((sufficientAt _ _ _).mp g u (same u _ e empty))⟩

end PhilosophyLean.KantCritiques.KrV.FirstConflict
