/-!
# John MacFarlane, Assessment Sensitivity (Oxford 2014)

鱼条例见书页 13–14，另见 Passages.Taste。以下固定一个语言解释，以 U 表使用语境，A 表评估语境。前四章建立的
语义区别贯穿第 5–7 章的规范和分歧问题。后半书依次替换影响判断的参数。
第 3 章 now/noy 的时间索引另见 Contemporary.lean。书页加 14 得 PDF 页。
原书 https://www.johnmacfarlane.net/reltruth.pdf
-/
namespace PhilosophyLean.Assessment

variable {C W : Type}
abbrev Claim (C : Type) := C → C → Prop

/-- 第 1 章，pp. 21–23。对象与它当时的味道固定。 -/
def personal (likes : C → Prop) : Claim C := fun u _ => likes u
def assessed (likes : C → Prop) : Claim C := fun _ a => likes a

/-- §1.4, pp. 21–23。固定一种食物，所有相关语境都满足亲尝条件。
用断言当下的真值拟合断言资格，以后来重评时的假拟合撤回要求。
第二个桥梁只在有旧断言且口味转负的情形检验。 -/
def tracksAssertion (p : Claim C) (likes : C → Prop) :=
  ∀ u, p u u ↔ likes u
def tracksRetraction (p : Claim C) (likes : C → Prop) :=
  ∀ u a, p u u → ¬likes a → ¬p u a
def fixedExtension (p : Claim C) := ∀ u a, p u u ↔ p u a

/-- 语境论可以让使用者影响外延。这里恰好固定的是同一次使用。
所以本结论不需要给不同说话人分配同一外延。 -/
theorem extension_obstruction (likes : C → Prop) {y n : C}
    (yes : likes y) (no : ¬ likes n) (p : Claim C)
    (tp : tracksAssertion p likes) (ret : tracksRetraction p likes) :
    ¬ fixedExtension p := by
  intro fixed
  have ok := (tp y).mpr yes
  exact ret y n ok no ((fixed y n).mp ok)

/-- 同时分离客观常值、个人使用语境、评估语境三个模型。
表达态度只取“合宜断言允许听者推出喜欢”，不把实际发言视作真诚保证。 -/
theorem taste_comparison (likes : C → Prop) {y n : C}
    (yes : likes y) (no : ¬likes n) :
    (∀ constant : Prop, ¬ tracksAssertion (fun _ _ => constant) likes) ∧
    (tracksAssertion (personal likes) likes ∧ ¬ tracksRetraction (personal likes) likes) ∧
    (tracksAssertion (assessed likes) likes ∧ tracksRetraction (assessed likes) likes ∧
      (∀ u, assessed likes u u → likes u) ∧
      (∀ u v a, ¬ (assessed likes u a ∧ ¬assessed likes v a))) := by
  have tp : tracksAssertion (personal likes) likes := fun _ => Iff.rfl
  refine ⟨fun _ h => no ((h n).mp ((h y).mpr yes)), ⟨tp, ?_⟩,
    fun _ => Iff.rfl, fun _ _ _ h => h, fun _ h => h, fun _ _ _ h => h.2 h.1⟩
  intro ret
  exact extension_obstruction likes yes no _ tp ret (fun _ _ => Iff.rfl)

/-- §1.4 的一般性要求。仅检验一个递归生成的布尔联结词片段，
不涉及量化、态度报告或原书所批评的各类表达主义语言。 -/
inductive TasteForm where
  | tasty
  | other : Nat → TasteForm
  | neg : TasteForm → TasteForm
  | conj : TasteForm → TasteForm → TasteForm

def interpret (p : Claim C) (rest : Nat → Claim C) : TasteForm → Claim C
  | .tasty => p
  | .other i => rest i
  | .neg q => fun u a => ¬interpret p rest q u a
  | .conj q r => fun u a => interpret p rest q u a ∧ interpret p rest r u a

theorem diagonal_fragment (likes : C → Prop) (rest : Nat → Claim C)
    (q : TasteForm) (u : C) :
    interpret (personal likes) rest q u u ↔ interpret (assessed likes) rest q u u := by
  induction q with
  | tasty => exact Iff.rfl
  | other => exact Iff.rfl
  | neg _ ih => exact not_congr ih
  | conj _ _ ih jh => exact and_congr ih jh

/-- 第 2 章 §§2.4–2.6：逐语境的同值条件。没有在对象语言中加入自指。 -/
def locallyTransparent (truth : Claim C → Claim C) : Prop :=
  ∀ p u a, truth p u a ↔ p u a

def varies (p : Claim C) : Prop := ∃ u a b, p u a ∧ ¬p u b

theorem transparency_permits_variation (likes : C → Prop) {y n : C}
    (yes : likes y) (no : ¬likes n) :
    ∃ truth : Claim C → Claim C, locallyTransparent truth ∧
      varies (truth (assessed likes)) :=
  ⟨id, fun _ _ _ => Iff.rfl, y, y, n, yes, no⟩

/-- §3.4, pp. 68–70。单前提，固定解释；逻辑有效性还需遍历解释。 -/
def absolute (p q : Claim C) := ∀ u a, p u a → q u a
def diagonal (p q : Claim C) := ∀ u, p u u → q u u

theorem absolute_to_diagonal {p q : Claim C} (h : absolute p q) :
    diagonal p q := fun u => h u u

theorem tasty_to_me (likes : C → Prop) {y n : C}
    (yes : likes y) (no : ¬likes n) :
    diagonal (personal likes) (assessed likes) ∧
    ¬absolute (personal likes) (assessed likes) :=
  ⟨fun _ h => h, fun h => no (h y n yes)⟩

/-- §4.7, p. 90。兼容的求值情形决定真值。单独增加一个形参不足以产生依赖。 -/
def post (compatible : C → C → W → Prop) (content : W → Prop) : Claim C :=
  fun u a => ∀ w, compatible u a w → content w

theorem unused_assessor (range : C → W → Prop) (p : W → Prop) :
    ¬varies (post (fun u _ => range u) p) := by
  rintro ⟨_, _, _, h, k⟩
  exact k h

/-- §5.4, p. 108。只记撤回规则给出的触发条件，规范的根据是原书前提。 -/
def triggersRetraction (p : Claim C) (u a : C) (standing : Prop) :=
  standing ∧ ¬p u a

theorem assertion_and_retraction (likes : C → Prop) {early late : C}
    (yes : likes early) (no : ¬likes late) :
    personal likes early early ∧ assessed likes early early ∧
    triggersRetraction (assessed likes) early late True ∧
    ¬triggersRetraction (personal likes) early late True := by
  have joint := (tasty_to_me likes yes no).1 early yes
  exact ⟨yes, joint, ⟨trivial, no⟩, fun h => h.2 yes⟩

/-- §§6.4–6.6，pp. 125–132。甲断言，乙否认。共同评估与各自评估的差异。 -/
theorem divergent_accuracy (likes : C → Prop) {y n : C}
    (yes : likes y) (no : ¬likes n) :
    (∀ a, ¬(assessed likes y a ∧ ¬assessed likes n a)) ∧
    (assessed likes y y ∧ ¬assessed likes n n) :=
  ⟨fun _ h => h.2 h.1, yes, no⟩

/-- §7.2.2，p. 151。给定世界、时间和对象，只让味觉标准由评估语境选出。 -/
theorem realize_taste (likes : C → Prop) (u a : C) :
    post (fun _ a' w => w = a') likes u a ↔ assessed likes u a := by
  constructor
  · exact fun h => h a rfl
  · intro h w eq
    cases eq
    exact h

/-- §§8.3、8.5，pp. 188–195。可能情形可含时间。固定主体及使用语境，
将相信、命题真值和能排除哪些可能情形作为参数。 -/
def knows (p : W → Prop) (actual : W) (belief : Prop)
    (rulesOut relevant : W → Prop) :=
  p actual ∧ belief ∧ ∀ w, relevant w → ¬p w → rulesOut w

theorem stricter_standard {p : W → Prop} {w : W} {b : Prop}
    {ruled low high : W → Prop} (sub : ∀ x, low x → high x)
    (h : knows p w b ruled high) : p w ∧ knows p w b ruled low :=
  ⟨h.1, h.1, h.2.1, fun x hx => h.2.2 x (sub x hx)⟩

theorem new_alternative {p : W → Prop} {w : W} {b : Prop}
    {ruled low high : W → Prop} (h : knows p w b ruled low)
    (fresh : ∃ x, high x ∧ ¬p x ∧ ¬ruled x) :
    p w ∧ ¬knows p w b ruled high := by
  obtain ⟨x, hx, np, nr⟩ := fresh
  exact ⟨h.1, fun k => nr (k.2.2 x hx np)⟩

/-- §9.8.1，p. 226。在评估时已收窄的历史集合中重评原断言。
若评估语境没有严格收窄原集合，原书保留使用语境的历史集合。 -/
def narrows (base later : W → Prop) :=
  (∀ w, later w → base w) ∧ ∃ w, base w ∧ ¬later w

def horizons (base later : W → Prop) (w : W) :=
  (narrows base later ∧ later w) ∨ (¬narrows base later ∧ base w)

theorem future_settled {base later p : W → Prop} (n : narrows base later)
    (settles : ∀ w, later w → p w) (other : ∃ w, base w ∧ ¬p w) :
    (∀ w, horizons base later w → p w) ∧ ¬ (∀ w, base w → p w) := by
  obtain ⟨w, hw, hp⟩ := other
  constructor
  · intro v casesV
    exact casesV.elim (fun h => settles v h.2) (fun h => (h.1 n).elim)
  · exact fun h => hp (h w hw)

/-- §10.5.2、§10.5.5，pp. 264、267–270。固定不含内嵌模态的命题。 -/
def might (information p : W → Prop) := ∃ w, information w ∧ p w
def update (information condition : W → Prop) := fun w => information w ∧ condition w

theorem eliminate_possibility {i p : W → Prop} (h : might i p) :
    might i p ∧ ¬might (update i (fun w => ¬p w)) p := by
  refine ⟨h, ?_⟩
  rintro ⟨_, h', hp⟩
  exact h'.2 hp

/-- §§11.4–11.5，pp. 289–293。原书允许不完全排序；这里为三个互斥选择给出
一种数值实现。每个可选项只要求其自身。以两种位置中能救的人数的最低值排序，
属于项目的明确选取。 -/
inductive Move where | a | b | neither
  deriving DecidableEq

def saves (choice : Move) (inA : Bool) : Nat :=
  match choice with
  | .a => if inA then 10 else 0
  | .b => if inA then 0 else 10
  | .neither => 9

def guarantee (i : Bool → Prop) (x : Move) (n : Nat) :=
  ∀ w, i w → n ≤ saves x w

def betterEq (i : Bool → Prop) (x y : Move) :=
  ∀ n, guarantee i y n → guarantee i x n

def optimal (i : Bool → Prop) (x : Move) :=
  ∀ y, betterEq i y x → betterEq i x y

def ought (i : Bool → Prop) (x : Move) := ∀ y, optimal i y → y = x

theorem unique_best {i : Bool → Prop} {x : Move} {n : Nat}
    (wins : guarantee i x n) (strict : ∀ y, y ≠ x → ∃ w, i w ∧ saves y w < n) :
    optimal i x ∧ ought i x := by
  have dominates : ∀ y, y ≠ x → betterEq i x y ∧ ¬betterEq i y x := by
    intro y ne
    obtain ⟨w, hw, lt⟩ := strict y ne
    constructor
    · intro k hy v hv
      exact Nat.le_trans (Nat.le_trans (hy w hw) (Nat.le_of_lt lt)) (wins v hv)
    · exact fun h => Nat.not_le_of_lt lt (h n wins w hw)
  constructor
  · intro y hy
    by_cases e : y = x
    · cases e
      exact hy
    · exact ((dominates y e).2 hy).elim
  · intro y hy
    by_cases e : y = x
    · exact e
    · exact ((dominates y e).2 (hy x (dominates y e).1)).elim

def unknown : Bool → Prop := fun _ => True
def inA := update unknown (fun w => w = true)
def inB := update unknown (fun w => w = false)

theorem miners :
    ought inA .a ∧ ought inB .b ∧ ought unknown .neither ∧
    ¬ (ought unknown .a ∨ ought unknown .b) := by
  have a : optimal inA .a ∧ ought inA .a := by
    apply unique_best (n := 10)
    · intro w hw
      rw [hw.2]
      exact Nat.le_refl _
    · intro y ne
      refine ⟨true, ⟨trivial,rfl⟩, ?_⟩
      cases y <;> first | exact (ne rfl).elim | decide
  have b : optimal inB .b ∧ ought inB .b := by
    apply unique_best (n := 10)
    · intro w hw
      rw [hw.2]
      exact Nat.le_refl _
    · intro y ne
      refine ⟨false, ⟨trivial,rfl⟩, ?_⟩
      cases y <;> first | exact (ne rfl).elim | decide
  have both : optimal unknown .neither ∧ ought unknown .neither := by
    apply unique_best (n := 9)
    · exact fun _ _ => Nat.le_refl _
    · intro y ne
      cases y with
      | a => exact ⟨false, trivial, by decide⟩
      | b => exact ⟨true, trivial, by decide⟩
      | neither => exact (ne rfl).elim
  refine ⟨a.2, b.2, both.2, ?_⟩
  intro disj
  cases disj with
  | inl h => cases h .neither both.1
  | inr h => cases h .neither both.1

/-- §12.2, pp. 311–316。保存原判断的肯定值，未保存是否满足新标准的额外事实。
两个观察者在旧标准下给出同一答案。任何只看这个答案的二值重评函数都会错一次。 -/
theorem old_verdict_loses_information :
    ∃ low high : Bool → Prop, ∃ r s : Bool → Prop,
    (∀ x, low x → high x) ∧
    knows (fun w => w = true) true True r low ∧
    knows (fun w => w = true) true True s low ∧
    knows (fun w => w = true) true True r high ∧
    ¬knows (fun w => w = true) true True s high := by
  let p := fun w : Bool => w = true
  let rules := fun _ : Bool => True
  let none := fun _ : Bool => False
  have k : knows p true True none p :=
    ⟨rfl, trivial, fun _ h nh => (nh h).elim⟩
  exact ⟨p, rules, rules, none, fun _ _ => trivial,
    ⟨rfl, trivial, fun _ _ _ => trivial⟩, k,
    ⟨rfl, trivial, fun _ _ _ => trivial⟩,
    (new_alternative k ⟨false, trivial, by decide, id⟩).2⟩

/-- §12.2 的限制。即使重评者已知两套标准和命题，
若输入只记录旧判断的一个比特，重评结果无法对所有排除关系都准确。 -/
theorem no_binary_reassessment :
    ∃ low high : Bool → Prop, (∀ x, low x → high x) ∧
      ¬∃ f : Bool → Bool, ∀ (r : Bool → Prop) (input : Bool),
        (input = true ↔ knows (fun w => w = true) true True r low) →
        (f input = true ↔ knows (fun w => w = true) true True r high) := by
  obtain ⟨low, high, r, s, h, lr, ls, hr, hs⟩ := old_verdict_loses_information
  refine ⟨low, high, h, ?_⟩
  rintro ⟨f, exactF⟩
  have yes := (exactF r true ⟨fun _ => lr, fun _ => rfl⟩).mpr hr
  exact hs ((exactF s true ⟨fun _ => ls, fun _ => rfl⟩).mp yes)

end PhilosophyLean.Assessment


namespace PhilosophyLean.Assessment

variable {C : Type}

/-- §1.1，pp. 2–4。TP 只管有第一手味觉知识的场合。为与 tracksAssertion
比较，另设一次使用当下的真值与肯定、否定的资格相配。 -/
def firstHandTP (known likes : C → Prop) (p : Claim C) :=
  ∀ u, known u → ((p u u ↔ likes u) ∧ (¬p u u ↔ ¬likes u))

/-- §1.1，pp. 2–7。按物种、阈值等客观条件分类，不假定所有使用都同值。
同类的两个合资格者反应相反时，按类别判真不能逐例符合 TP。
本推论没有估计客观判断失误的频率。 -/
theorem matched_tasters {K : Type} (kind : C → K) (known likes : C → Prop)
    {u v : C} (same : kind u = kind v) (ku : known u) (kv : known v)
    (yes : likes u) (no : ¬likes v) :
    ¬∃ standard : K → Prop, firstHandTP known likes (fun x _ => standard (kind x)) := by
  rintro ⟨standard, tp⟩
  have h : standard (kind u) := (tp u ku).1.mpr yes
  rw [same] at h
  exact ((tp v kv).2.mpr no) h

/-- §§1.2–1.2.1，pp. 7–13。以全体成员都喜欢表示群体版本，依 p. 12
末段的肯定全称读例 (8)。个人版允许双方相反判断同时为真。群体版会让
甲的肯定被乙的反应推翻，即使甲自己仍喜欢且有第一手知识。 -/
def collectively (group likes : C → Prop) : Claim C :=
  fun _ _ => ∀ x, group x → likes x

theorem individual_or_group (known likes group : C → Prop) {u v : C}
    (ku : known u) (gv : group v) (yes : likes u) (no : ¬likes v) :
    firstHandTP known likes (personal likes) ∧
    (∀ a, personal likes u a ∧ ¬personal likes v a) ∧
    (∀ a, ¬collectively group likes u a) ∧
    ¬firstHandTP known likes (collectively group likes) := by
  have bad : ∀ a, ¬collectively group likes u a := fun _ h => no (h v gv)
  exact ⟨fun _ _ => ⟨Iff.rfl, Iff.rfl⟩, fun _ => ⟨yes, no⟩, bad,
    fun tp => bad u ((tp u ku).1.mpr yes)⟩

/-- §1.2.1，p. 13，例 (14)–(15c)。两人均喜欢葡萄干。用 Bool 指两人，
每人接受的情形都保留自己喜欢，对方喜不喜欢均开放。相信取这些情形中皆真。 -/
def eachBelieves (p : (Bool → Prop) → Prop) :=
  ∀ who : Bool, ∀ view : Bool → Prop, view who → p view

theorem raisins_agreement :
    (∃ actual : Bool → Prop, actual true ∧ actual false) ∧
    ¬eachBelieves (fun v => v true) ∧ ¬eachBelieves (fun v => v false) ∧
    ¬eachBelieves (fun v => v true ∧ v false) := by
  have noSam : ¬eachBelieves (fun v => v true) :=
    fun h => Bool.noConfusion (h false (fun b => b = false) rfl)
  have noSal : ¬eachBelieves (fun v => v false) :=
    fun h => Bool.noConfusion (h true (fun b => b = true) rfl)
  exact ⟨⟨fun _ => True, trivial, trivial⟩, noSam, noSal,
    fun h => noSam (fun who view y => (h who view y).1)⟩

/-- §1.2.2，pp. 13–15。把现在的断言理解为对受训后喜好的预测。
若当前证据没有排除将来不喜欢的情形，喜欢并有亲尝知识就不足以
使预测在每个未排除的情形成立。对预测采用此证据条件是补设。 -/
theorem ideal_prediction (known likes : C → Prop) (possible : C → C → Prop)
    {u v : C} (ku : known u) (yes : likes u) (openCase : possible u v)
    (no : ¬likes v) :
    ¬firstHandTP known likes (fun x _ => ∀ y, possible x y → likes y) :=
  fun tp => no (((tp u ku).1.mpr yes) v openCase)

/-- §§1.3–1.3.2，pp. 15–19。固定一种食物。直接表示喜恶是一个独立动作，
没有传入待断言的真值条件。另列陈述、提问、命令、祈愿的内容载体。
非陈述句只保留基础内容，未给出问句答案集或指令的履行条件。 -/
inductive TasteAct (C : Type) where
  | display : Bool → TasteAct C
  | state : Claim C → TasteAct C
  | ask : Claim C → TasteAct C
  | command : Claim C → TasteAct C
  | wish : Claim C → TasteAct C

def asserted : TasteAct C → Option (Claim C)
  | .state p => some p
  | _ => none

/-- 直接表态时只检验发言当时的态度。断言时检验内容在给定评估点的真。
这两项分别是诚实表态和准确断言的理想化条件。 -/
def passes (likes : C → Prop) (u a : C) : TasteAct C → Prop
  | .display true => likes u
  | .display false => ¬likes u
  | .state p => p u a
  | _ => False

/-- §§1.3.1、1.4，pp. 16–17、23。只追踪仍有效的断言的撤回。
单独表示喜欢、报告自己喜欢、称其可口可以在当下通过同一检验。
后来变味时只有第三种在评估者模型中触发此项撤回。 -/
def retractAct (act : TasteAct C) (u a : C) :=
  ∃ p, asserted act = some p ∧ triggersRetraction p u a True

theorem display_report_verdict (likes : C → Prop) {u a : C}
    (yes : likes u) (no : ¬likes a) :
    passes likes u u (.display true) ∧ passes likes u u (.state (personal likes)) ∧
    passes likes u u (.state (assessed likes)) ∧
    asserted (TasteAct.display (C := C) true) = none ∧
    ¬retractAct (.display true) u a ∧ ¬retractAct (.state (personal likes)) u a ∧
    retractAct (.state (assessed likes)) u a := by
  obtain ⟨hp, hq, ret, stay⟩ := assertion_and_retraction likes yes no
  refine ⟨yes, hp, hq, rfl, ?_, ?_, assessed likes, rfl, ret⟩
  · rintro ⟨_, h, _⟩
    cases h
  · rintro ⟨p, h, r⟩
    cases Option.some.inj h
    exact stay r

/-- §1.3.2，pp. 19–20，例 (24)–(26)。若回指以断言内容为先行项，
两个信念报告共用同一见证。纯粹的表态没有给这条规则提供先行项。
belief 的对象保持抽象，不把两个真值相同的句子当成同一信念对象。 -/
theorem anaphora_witness {P : Type} (sam sally : P → Prop)
    (target : Option P) (one : ∃ p, target = some p ∧ sam p)
    (two : ∃ q, target = some q ∧ sally q) :
    ∃ p, sam p ∧ sally p := by
  obtain ⟨p, hp, hs⟩ := one
  obtain ⟨q, hq, hl⟩ := two
  cases Option.some.inj (hp.symm.trans hq)
  exact ⟨p, hs, hl⟩

/-- §1.3.2，pp. 20–21，例 (27)、(31)。以逐点评估的蕴涵试验肯定前件，
不把它归给原书作为自然语言条件句的完整语义。复合句整体接受断言力。 -/
def ifAct (p q : Claim C) : TasteAct C := .state (fun u a => p u a → q u a)

/-- 嵌入位置只给出内容。即使说话人不喜欢且后件为假，条件句仍有通过检验的实例。 -/
theorem embedded_without_liking (likes : C → Prop) {u : C} (no : ¬likes u) :
    passes likes u u (ifAct (assessed likes) (fun _ _ => False)) ∧
    ¬passes likes u u (.display true) ∧
    ¬passes likes u u (.state (assessed likes)) :=
  ⟨no, no, no⟩

/-- 不限后件的推理检验。对给定使用、评估点，检验独立使用的行为
和条件句均合格时，断言后件会不会失准。 -/
def detaches (likes : C → Prop) (act : TasteAct C) (p : Claim C) (u a : C) :=
  ∀ q : Claim C, passes likes u a (ifAct p q) → passes likes u a act →
    passes likes u a (.state q)

/-- 取后件为前件本身可导出必要条件。相同内容足以保全推理，
对这一条规则，独立使用通过检验蕴含嵌入前件成立就已足够。 -/
theorem detachment_test (likes : C → Prop) (act : TasteAct C) (p : Claim C) (u a : C) :
    detaches likes act p u a ↔ (passes likes u a act → p u a) :=
  ⟨fun h => h p (fun x => x), fun link _ h x => h (link x)⟩

/-- 例 (31) 的对照。纯表态规则相同，补入两种前件解释。两种解释
在当下均准许推断。若日后仍按当时态度检验表态，却按新口味重评
前件，就有反例。把小前提也作为同内容的断言时，各点都能推断。 -/
theorem geach_contrast (likes : C → Prop) {u a : C} (yes : likes u) (no : ¬likes a) :
    (∀ x, detaches likes (.display true) (assessed likes) x x) ∧
    (∀ x y, detaches likes (.display true) (personal likes) x y) ∧
    ¬detaches likes (.display true) (assessed likes) u a ∧
    (∀ (p : Claim C) x y, detaches likes (.state p) p x y) := by
  refine ⟨fun x => (detachment_test ..).mpr id, fun x y => (detachment_test ..).mpr id,
    ?_, fun p x y => (detachment_test ..).mpr id⟩
  intro h
  exact no ((detachment_test ..).mp h yes)


/-- §2.1，p. 30，式 (1) 与注 2–3。按注 3 的框架读法，“相对”
量化到某一可及点，“绝对”量化到全部可及点。仅检验 Hales 所用的
前提，没有把全局相对主义自身放进量化域。 -/
def halesStep (R : C → C → Prop) :=
  ∀ (p : C → Prop) x, (∃ y, R x y ∧ ∀ z, R y z → p z) → ∀ z, R x z → p z

/-- 从同一起点可及的两点须彼此可及。反向证明代入的命题是
“从 y 可及”。这里量化所有点集，故可把该条件确切地刻画出来。 -/
theorem hales_frame_criterion (R : C → C → Prop) :
    halesStep R ↔ ∀ x y z, R x y → R x z → R y z := by
  constructor
  · intro h x y z xy xz
    exact h (R y) x ⟨y, xy, fun _ h' => h'⟩ z xz
  · rintro h p x ⟨y, xy, all⟩ z xz
    exact all z (h x y z xy xz)

/-- 补设自反边。false 可达 true，反向不可达。此关系传递，
但式 (1) 仍失败，故注 3 所提传递性本身不足以说明失败所在。 -/
def oneWay (x y : Bool) := x = false ∨ y = true

theorem asymmetric_frames :
    (∀ x, oneWay x x) ∧ (∀ x y z, oneWay x y → oneWay y z → oneWay x z) ∧
    ¬halesStep oneWay := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro x y z (hx | hy) (hy' | hz)
    · exact Or.inl hx
    · exact Or.inl hx
    · cases hy.symm.trans hy'
    · exact Or.inr hz
  · intro h
    have bad := (hales_frame_criterion _).mp h false true false (Or.inl rfl) (Or.inl rfl)
    exact bad.elim (by decide) (by decide)

/-- §§2.1.1–2.1.2，pp. 31–33。把“对当下的我为真”写入内容，
会在日后仍按原语境取值。仅在断言时以自己为评估者，不这样改写内容。 -/
def fixedReport (p : Claim C) : Claim C := fun u _ => p u u

theorem force_versus_report (p : Claim C) (changes : varies p) :
    (∀ u, passes (fun _ => True) u u (.state p) ↔
      passes (fun _ => True) u u (.state (fixedReport p))) ∧
    (¬absolute p (fixedReport p) ∨ ¬absolute (fixedReport p) p) := by
  refine ⟨fun _ => Iff.rfl, ?_⟩
  obtain ⟨u, a, b, ha, hb⟩ := changes
  by_cases now : p u u
  · exact Or.inr (fun h => hb (h u b now))
  · exact Or.inl (fun h => now (h u a ha))

/-- §§2.1.3、2.5，pp. 34、40。用“主体所信在其认可的情形中都成立”
给出一个可以犯错的模型。两种取值恰好来自同一个 p 的不同评估点。 -/
theorem fallible_taker (p : Claim C) (changes : varies p) :
    ∃ (u a : C) (accepted : C → Prop), (∃ b, accepted b) ∧
      (∀ b, accepted b → p u b) ∧ ¬p u a := by
  obtain ⟨u, a, b, ha, hb⟩ := changes
  exact ⟨u, b, fun x => x = a, ⟨a, rfl⟩, fun _ h => h.symm ▸ ha, hb⟩

/-- §2.4，pp. 37–38，例 (4)–(10)。固定当前评估点，遍历 Billy 的
断言，逐项脱去一元真谓词，也可反向加回。 -/
theorem billy_endorsement {truth : Claim C → Claim C} (t : locallyTransparent truth)
    (said : Claim C → Prop) (u a : C) :
    (∀ p, said p → truth p u a) ↔ (∀ p, said p → p u a) :=
  ⟨fun h p hp => (t p u a).mp (h p hp), fun h p hp => (t p u a).mpr (h p hp)⟩

/-- §2.4，p. 39，例 (11)。若右边固定为使用语境处的值，
左边无论改用哪个评估者均与它等值，则不能出现真值变动。
逐点等值没有这个后果，见 transparency_permits_variation。 -/
theorem fox_uniformity {p : Claim C} (h : ∀ u a, p u a ↔ p u u) : ¬varies p := by
  rintro ⟨u, a, b, ha, hb⟩
  exact hb ((h u b).mpr ((h u a).mp ha))

end PhilosophyLean.Assessment

namespace PhilosophyLean.Assessment

/- 第 3 章，pp. 44–46，(1)–(7′)。用整数上的二元谓词、否定和全称量词
作片段。把谓词的两个变元位置都留下，量词能遮蔽同名变量。
一个变量在语法树上出现与它在根部自由出现须分开。 -/
inductive ScopeTree where
  | rel (relation : Int → Int → Prop) (left right : Nat)
  | neg (body : ScopeTree)
  | all (x : Nat) (body : ScopeTree)

def exposed (z : Nat) : ScopeTree → Prop
  | .rel _ x y => z = x ∨ z = y
  | .neg φ => exposed z φ
  | .all x φ => z ≠ x ∧ exposed z φ

abbrev Assignment := Nat → Int

def assignAt (a : Assignment) (x : Nat) (v : Int) : Assignment :=
  fun z => if z = x then v else a z

def holdsOn : ScopeTree → Assignment → Prop
  | .rel r x y, a => r (a x) (a y)
  | .neg φ, a => ¬ holdsOn φ a
  | .all x φ, a => ∀ v, holdsOn φ (assignAt a x v)

/-- 式 (4) 的“至多在 α 的值上不同”与代入所有整数一致。 -/
theorem assignment_clause (x : Nat) (φ : ScopeTree) (a : Assignment) :
    holdsOn (.all x φ) a ↔
    ∀ b : Assignment, (∀ z, z ≠ x → b z = a z) → holdsOn φ b := by
  constructor
  · intro h b same
    have e : assignAt a x (b x) = b := by
      funext z
      by_cases hz : z = x
      · subst z
        simp [assignAt]
      · simp [assignAt, hz, same z hz]
    rw [← e]
    exact h (b x)
  · intro h v
    exact h _ (fun z hz => if_neg hz)

theorem only_free_positions (φ : ScopeTree) (a b : Assignment)
    (same : ∀ z, exposed z φ → a z = b z) :
    holdsOn φ a ↔ holdsOn φ b := by
  induction φ generalizing a b with
  | rel r x y =>
    change r (a x) (a y) ↔ r (b x) (b y)
    rw [same x (Or.inl rfl), same y (Or.inr rfl)]
  | neg φ ih => exact not_congr (ih a b same)
  | all x φ ih =>
    apply forall_congr'
    intro v
    apply ih
    intro z free
    by_cases e : z = x
    · simp [assignAt,e]
    · simp [assignAt,e,same z ⟨e,free⟩]

/-- p. 46 注 2。论域里有实际赋值 a，避免“所有”因空域而平凡成立。 -/
theorem sentence_assignments (φ : ScopeTree) (closed : ∀ z, ¬exposed z φ)
    (a : Assignment) :
    ((∀ b, holdsOn φ b) ↔ holdsOn φ a) ∧
    ((∃ b, holdsOn φ b) ↔ holdsOn φ a) := by
  have eq (b c : Assignment) := only_free_positions φ b c (fun z f => (closed z f).elim)
  exact ⟨⟨fun h => h a, fun h b => (eq a b).mp h⟩,
    ⟨fun ⟨b,h⟩ => (eq b a).mp h, fun h => ⟨a,h⟩⟩⟩

/-- pp. 47–48，(8)。以发言发生关系代替单值函数。给定发言实际发生，
对所有可归属的语境都能取同一个值，恰在各语境的句真值彼此一致时。 -/
theorem occurrence_value {C : Type} (occurs truthAt : C → Prop)
    (actual : ∃ c, occurs c) :
    (∃ value : Prop, ∀ c, occurs c → (value ↔ truthAt c)) ↔
    ∀ c d, occurs c → occurs d → (truthAt c ↔ truthAt d) := by
  constructor
  · rintro ⟨v,h⟩ c d hc hd
    exact (h c hc).symm.trans (h d hd)
  · obtain ⟨u,hu⟩ := actual
    exact fun h => ⟨truthAt u, fun d hd => h u d hu hd⟩

/-- 同一事件跨世界。使用点可变时已会有两个真值，固定使用点以后
却没有评估变动。第二项调用第 2 章针对 Fox 的结果。 -/
theorem multiple_worlds_without_reassessment :
    (¬ ∃ v : Prop, ∀ w : Bool, True → (v ↔ w = true)) ∧
    ¬varies (personal (fun w : Bool => w = true)) := by
  refine ⟨?_, fox_uniformity (fun _ _ => Iff.rfl)⟩
  intro h
  have agreement := (occurrence_value (fun _ : Bool => True) (fun w => w = true)
    ⟨true,trivial⟩).mp h
  exact Bool.false_ne_true ((agreement true false trivial trivial).mp rfl)

/-- pp. 49–52。固定世界，两个理论都只用时间评价同一内容。
将“坐着”的时间取自不同语境。时间差本身不够，谓词须在两时刻取异值。 -/
theorem sitting_criterion {T : Type} (sits : T → Prop) :
    (∀ u, personal sits u u ↔ assessed sits u u) ∧
    ¬varies (personal sits) ∧
    (varies (assessed sits) ↔ ∃ t s, sits t ∧ ¬sits s) := by
  refine ⟨fun _ => Iff.rfl, fox_uniformity (fun _ _ => Iff.rfl), ?_⟩
  exact ⟨fun ⟨_,t,s,h,n⟩ => ⟨t,s,h,n⟩, fun ⟨t,s,h,n⟩ => ⟨t,t,s,h,n⟩⟩

/- pp. 53–58。固定世界、说话人，以自然数编号日期。P 的第一位是
使用日期，第二位是索引时间。原式 (17) 包括现在，故采用 ≤。 -/
def soFar (P : Nat → Nat → Prop) (u i : Nat) := ∀ j, j ≤ i → P u j
def shiftUse (available : Nat → Prop) (P : Nat → Nat → Prop) (u : Nat) :=
  ∀ j, j ≤ u → available j → P j j

/-- pp. 55–56，(15)–(16)。16 日说“昨天是 15 日”，移动整个语境会错移
“昨天”。若把周一当下的真值固定到过去，又会误判“始终是周一”。 -/
theorem two_bad_shifts :
    let yesterday := fun (u _ : Nat) => u = 15 + 1
    let monday := fun (_ i : Nat) => i % 7 = 1
    (soFar yesterday 16 16 ∧ ¬shiftUse (fun _ => True) yesterday 16) ∧
    ((∀ j : Nat, j ≤ 8 → monday 8 8) ∧ ¬soFar monday 8 8) := by
  exact ⟨⟨fun _ _ => rfl, fun h => (by decide : 15 ≠ 16) (h 15 (by decide) trivial)⟩,
    ⟨fun _ _ => rfl, fun h => (by decide : 7 % 7 ≠ 1) (h 7 (by decide))⟩⟩

/-- p. 56 第二项异议。即使 P 没有指示词，也须让每个过去时刻可达。
逆向以“在可用日期中”为测试谓词。这里补设片段可测试任意日期性质。 -/
theorem shift_domain_exact (available : Nat → Prop) (u : Nat) :
    (∀ p : Nat → Prop, shiftUse available (fun _ => p) u ↔
      soFar (fun _ => p) u u) ↔ ∀ j, j ≤ u → available j := by
  constructor
  · intro h
    exact (h available).mp (fun _ _ a => a)
  · intro full p
    exact ⟨fun h j le => h j le (full j le), fun h j le _ => h j le⟩

/-- p. 59 式 (18)。在每个重叠世界内消去赋值，不能一并消去世界。
世界的选择由允许的重叠关系限制。各世界可有不同原子解释。 -/
theorem overlapping_worlds {W : Type} (overlap : W → Prop)
    (body : W → ScopeTree) (closed : ∀ w z, ¬exposed z (body w)) (a : Assignment) :
    (∀ w, overlap w → ∀ b, holdsOn (body w) b) ↔
      ∀ w, overlap w → holdsOn (body w) a :=
  ⟨fun h w hw => h w hw a, fun h w hw =>
    (sentence_assignments (body w) (closed w) a).1.mpr (h w hw)⟩

end PhilosophyLean.Assessment

namespace PhilosophyLean.Assessment

/- §3.2.3 (19)–(22)。固定世界。Jim 挨饿的时刻已经给出。
这里把第 3.1 节的时点选择用于同一次使用的两个评估。 -/
theorem now_noy_hunger {T : Type} (hungry : T → Prop) (t₁ t₂ : T)
    (before : hungry t₁) (after : ¬ hungry t₂) :
    (∀ a, personal hungry t₁ a) ∧
      assessed hungry t₁ t₁ ∧ ¬assessed hungry t₁ t₂ ∧ varies (assessed hungry) :=
  ⟨fun _ => before, before, after,
    (sitting_criterion hungry).2.2.mpr ⟨t₁,t₂,before,after⟩⟩

/-- (23) 固定一个使用点和两个许可的较晚评估点。假定可用任意世界性质做测试。
若从 a 的真总能推出从 b 的真，b 没有多出任何须查的世界。 -/
theorem post_range_test {C W : Type} (r : C → C → W → Prop) (u a b : C) :
    (∀ p : W → Prop, post r p u a → post r p u b) ↔
      ∀ w, r u b w → r u a w := by
  constructor
  · exact fun h => h (r u a) (fun _ hw => hw)
  · exact fun h _ ha w hw => ha w (h w hw)

/-- 回用 (18) 的赋值消去。时间固定在 u，取到的世界受评估点影响。
闭句可分别在两组世界上用同一赋值。 -/
theorem assessed_sentence {C W : Type} (r : C → C → W → Prop)
    (body : C → W → ScopeTree) (closed : ∀ u w z, ¬exposed z (body u w))
    (u a : C) (f : Assignment) :
    (∀ w, r u a w → ∀ g, holdsOn (body u w) g) ↔
      post r (fun w => holdsOn (body u w) f) u a :=
  overlapping_worlds (r u a) (body u) (closed u) f

/-- 两个延续世界到评估时刻 1 还重叠，到 2 只剩一个。
采用世界真值为布尔值的模型，词项求值不见评估点，两次检验域均非空。 -/
theorem later_overlap :
    let r := fun (_ a : Nat) (w : Bool) => a ≤ 1 ∨ w = true
    let p := fun w : Bool => w = true
    (∀ a, ∃ w, r 0 a w) ∧
    (∀ q, post r q 0 1 → post r q 0 2) ∧
      ¬post r p 0 1 ∧ post r p 0 2 := by
  intro r p
  refine ⟨fun _ => ⟨true, Or.inr rfl⟩, (post_range_test r 0 1 2).mpr
    (fun _ _ => Or.inl (by decide)), ?_, ?_⟩
  · exact fun h => Bool.false_ne_true (h false (Or.inl (by decide)))
  · intro w hw
    exact hw.resolve_left (by decide)

/-- 注 29。只观察两项特征同变的语境，取时间坐标和取世界坐标
给出相同记录。控制世界后改变时间才区分它们。仅检验可识别性。 -/
theorem covarying_features :
    let atTime := fun a : Bool × Bool => a.1 = true
    let atWorld := fun a : Bool × Bool => a.2 = true
    (∀ b, atTime (b,b) ↔ atWorld (b,b)) ∧
    (∀ t s w, atWorld (t,w) ↔ atWorld (s,w)) ∧
    ¬(∀ t s w, atTime (t,w) ↔ atTime (s,w)) :=
  ⟨fun _ => Iff.rfl, fun _ _ _ => Iff.rfl,
    fun h => Bool.false_ne_true ((h true false true).mp rfl)⟩

end PhilosophyLean.Assessment

namespace PhilosophyLean.Assessment.Consequence
variable {C M S P A : Type}

/- pp. 66–67。三个时间坐标 u、a、i 分别为使用、评估和索引。
在无嵌入的简单时态模型中以 i = u 取句真。 -/
def stillSeated (sits : A → C → Prop) (u _a i : C) : Prop :=
  ∀ x, sits x u → sits x i

theorem seated_under_shift (sits : A → C → Prop) (next : C → C) :
    (∀ u a, stillSeated sits u a u) ∧
    ((∀ u a, stillSeated sits u a (next u)) ↔
      ∀ x u, sits x u → sits x (next u)) := by
  refine ⟨fun _ _ _ h => h, ?_⟩
  exact ⟨fun h x u => h u u x, fun h u _ x => h x u⟩

theorem seated_counterexample :
    let sits := fun (_ : Unit) (i : Bool) => i = false
    (∀ u a, stillSeated sits u a u) ∧ ¬stillSeated sits false true true :=
  ⟨(seated_under_shift _ id).1, fun h => Bool.false_ne_true (h () rfl).symm⟩

/-- 同一幅画、同一世界。先作普遍量化，再取三个不同来源的标准。
使用者与评估者可分别有不同标准。 -/
def everyStandard (beautiful : S → Prop) : S → Prop := fun _ => ∀ s, beautiful s

theorem aesthetic_parameter (beautiful : S → Prop) (god : S) (standard : C → S) :
    (¬ varies (fun _ _ : C => beautiful god)) ∧
    (¬ varies (personal (fun c => beautiful (standard c)))) ∧
    (varies (assessed (fun c => beautiful (standard c))) ↔
      ∃ a b, beautiful (standard a) ∧ ¬ beautiful (standard b)) ∧
    (∀ u a, (everyStandard beautiful god ↔ everyStandard beautiful (standard u)) ∧
      (everyStandard beautiful (standard u) ↔ everyStandard beautiful (standard a))) := by
  have h := sitting_criterion (fun c => beautiful (standard c))
  exact ⟨fun ⟨_,_,_,p,n⟩ => n p, h.2.1, h.2.2, fun _ _ => ⟨Iff.rfl,Iff.rfl⟩⟩

/- §3.4。显写注 30 的结构量词。不同结构允许不同可用语境和索引域。
S 为句子的类型，前提集 Γ 可无限。求值点上的定义可再用于开公式，
上下文真值在这里仅用于闭句，每个语境对选定一个初始索引。 -/
structure Frame (S : Type) where
  Ctx : Type
  Idx : Type
  start : Ctx → Ctx → Idx
  eval : S → Ctx → Ctx → Idx → Prop

def consequence (f : M → Frame S) (Γ : S → Prop) (p : S)
    (test : (m : M) → (f m).Ctx → (f m).Ctx → (f m).Idx → Prop) :=
  ∀ m u a i, test m u a i →
    (∀ q, Γ q → (f m).eval q u a i) → (f m).eval p u a i

def allPairs (f : M → Frame S) (Γ : S → Prop) (p : S) :=
  consequence f Γ p (fun m u a i => i = (f m).start u a)

def sameContext (f : M → Frame S) (Γ : S → Prop) (p : S) :=
  consequence f Γ p (fun m u a i => u = a ∧ i = (f m).start u a)

theorem implication_chain (f : M → Frame S) (Γ : S → Prop) (p : S) :
    (consequence f Γ p (fun _ _ _ _ => True) → allPairs f Γ p) ∧
    (allPairs f Γ p → sameContext f Γ p) :=
  ⟨fun h m u a i _ => h m u a i trivial, fun h m u a i e => h m u a i e.2⟩

/-- 取空前提得真，取单前提的双向后承得等值。对任意测试域成立。 -/
theorem empty_and_singleton (f : M → Frame S) (p q : S)
    (t : (m : M) → (f m).Ctx → (f m).Ctx → (f m).Idx → Prop) :
    (consequence f (fun _ => False) p t ↔ ∀ m u a i, t m u a i → (f m).eval p u a i) ∧
    ((consequence f (· = p) q t ∧ consequence f (· = q) p t) ↔
      ∀ m u a i, t m u a i → ((f m).eval p u a i ↔ (f m).eval q u a i)) := by
  constructor
  · exact ⟨fun h m u a i j => h m u a i j (fun _ h' => h'.elim), fun h m u a i j _ => h m u a i j⟩
  constructor
  · rintro ⟨h,k⟩ m u a i j
    exact ⟨fun hp => h m u a i j (by rintro _ rfl; exact hp),
      fun hq => k m u a i j (by rintro _ rfl; exact hq)⟩
  · intro e
    exact ⟨fun m u a i j h => (e m u a i j).mp (h p rfl),
      fun m u a i j h => (e m u a i j).mpr (h q rfl)⟩

inductive Phrase where
  | atom | actualNow | tasty | toMe

open Phrase

/-- 模型族用任意布尔坐标性质作 P 的外延和口味分布。前两句把世界与
时间合为一个坐标，后两句分别读取评估者与使用者的口味。 -/
def fragment (m : (Bool → Prop) × (Bool → Prop)) : Frame Phrase where
  Ctx := Bool
  Idx := Bool
  start := fun u _ => u
  eval
    | atom, _, _, i => m.1 i
    | actualNow, u, _, _ => m.1 u
    | tasty, _, a, _ => m.2 a
    | toMe, u, _, _ => m.2 u

theorem actually_now :
    allPairs fragment (· = atom) actualNow ∧
    ¬consequence fragment (· = atom) actualNow (fun _ _ _ _ => True) := by
  constructor
  · intro m u a i h e
    subst i
    exact e atom rfl
  · intro h
    have v := h ((· = true), fun _ => True) false false true trivial
      (by rintro _ rfl; exact rfl)
    exact Bool.false_ne_true v

theorem taste_two_tests :
    sameContext fragment (· = toMe) tasty ∧
    sameContext fragment (· = tasty) toMe ∧ ¬ allPairs fragment (· = toMe) tasty := by
  refine ⟨?_,?_,?_⟩
  · rintro m u _ i ⟨rfl,_⟩ e
    exact e toMe rfl
  · rintro m u _ i ⟨rfl,_⟩ e
    exact e tasty rfl
  · intro h
    have v := h (fun _ => True, (· = true)) true false true rfl
      (by rintro _ rfl; exact rfl)
    exact Bool.false_ne_true v

end PhilosophyLean.Assessment.Consequence

namespace PhilosophyLean.Assessment.Content
variable {C P A : Type}

/-- p. 69 (32)，据 p. 62 (19) 的 Now 固定使用时刻，地点同样固定，C 在此取世界。
每个可用语境的说话者在使用世界在场。在任意索引求值时只变世界，仍取原时原地。 -/
theorem present_here (present : A → C → Prop) :
    (∀ u : { z : A × C // present z.1 z.2 }, present u.val.1 u.val.2) ∧
    ((∀ u : { z : A × C // present z.1 z.2 }, ∀ i, present u.val.1 i) ↔
      ∀ x t, present x t → ∀ i, present x i) :=
  ⟨fun u => u.property, fun h x t p => h ⟨(x,t),p⟩,
    fun h u => h _ _ u.property⟩

/- §4.2。固定说话事件。单一内容的模型先把发言在不同评估点的真值
分解为选取内容和评价所取内容两步。这里将诚实直述的协调关系作为原文条件，
不由发言真值直接断定哪一个内容被断言。 -/
def coordinates (v : C → Prop) (said : C → P) (judge : P → C → Prop) :=
  ∀ a, v a ↔ judge (said a) a

theorem first_report (v : C → Prop) (said : C → P) (judge : P → C → Prop)
    (ok : coordinates v said judge) (y n : C) (yes : v y) (no : ¬v n)
    (invariant : ∀ p a b, judge p a ↔ judge p b) :
    said y ≠ said n := by
  intro e
  have z := (invariant (said y) y n).mp ((ok y).mp yes)
  rw [e] at z
  exact no ((ok n).mpr z)

/-- 每次都报告“我刚才断言的内容是 p”，其中 p 固定为说话者所认的内容，
并要求每次报告仍有唯一内容。若各命题真值不随评估变化，前一次的
内容分歧便传到下一次。迭代是重建者对式 (2) 的扩展。 -/
theorem report_iteration (v : C → Prop) (said : Nat → C → P) (judge : P → C → Prop)
    (y n : C) (yes : v y) (no : ¬v n) (base : coordinates v (said 0) judge)
    (reports : ∀ k, coordinates (fun a => said k a = said k y) (said (k+1)) judge)
    (inv : ∀ p a b, judge p a ↔ judge p b) :
    ∀ k, said k y ≠ said k n := by
  intro k
  induction k with
  | zero => exact first_report v _ _ base y n yes no inv
  | succ k ih => exact first_report _ _ _ (reports k) y n rfl (Ne.symm ih) inv

/-- 不限定报告内容的组成时，这种迭代并不矛盾。命题各有固定真值。
例子没有给出英语中 my 的恰当分析，更不处理说话人澄清的权威。 -/
theorem free_report_model :
    let said := fun (_ : Nat) (a : Bool) => a
    let judge := fun (p : Bool) (_ : Bool) => p = true
    (∀ p a b, judge p a ↔ judge p b) ∧
    coordinates (· = true) (said 0) judge ∧
    (∀ k, coordinates (fun a => said k a = said k true) (said (k+1)) judge) ∧
    (∀ k, said k true ≠ said k false) :=
  ⟨fun _ _ _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl,
    fun _ h => Bool.false_ne_true h.symm⟩

/-- p. 74。每位受话者各有一句指向自己的内容。若分别指向两人的内容
不同，定向关系可以随受话者而变，同时断言的整个集合不变。 -/
theorem plural_address (point : A → P) (x y : A) (d : point x ≠ point y) :
    let allSaid := fun (_ : A) p => ∃ t, point t = p
    let directed := fun (a : A) p => point a = p
    (∀ a b p, allSaid a p ↔ allSaid b p) ∧
    (∀ a p, directed a p → allSaid a p) ∧
    (∃ p, directed x p ∧ ¬directed y p) :=
  ⟨fun _ _ _ => Iff.rfl, fun a _ h => ⟨a,h⟩, point x, rfl, Ne.symm d⟩

/-- p. 75 (4)–(8)。精确报告检验所有内容的归属。
只问部分内容时，所有报告一致能否保证两次归属一致，取决于有无盲区。
取已测集合和全集作比较；借用 §3.2.2 中的测试域思路。 -/
theorem partial_reports (tested : P → Prop) :
    (∀ u v : P → Prop, (∀ p, tested p → (u p ↔ v p)) → ∀ p, u p ↔ v p) ↔
      ∀ p, tested p := by
  constructor
  · intro h p
    exact (h tested (fun _ => True) (fun _ hp => ⟨fun _ => trivial, fun _ => hp⟩) p).mpr trivial
  · exact fun h _ _ e p => e p (h p)

/-- §4.2，第 74–76 页，例 3–8。原话只提品牌。两种场合都能转述品牌，只有允许宽说的一处能
改报成鞋很讲究，而原话没有明说讲究。fancy 在这里是转述者加上的评语。许可的来源没有另作分析。 -/
theorem fancy_shoes :
    let stated := fun fancy : Bool => fancy = false
    let loose := fun (permit fancy : Bool) => stated fancy ∨
      (stated false ∧ permit = true ∧ fancy = true)
    (∀ a, loose a false) ∧ loose true true ∧ ¬loose false true ∧ ¬stated true := by
  intro stated loose
  refine ⟨fun _ => Or.inl rfl, Or.inr ⟨rfl,rfl,rfl⟩, ?_, fun h => Bool.false_ne_true h.symm⟩
  rintro (h | ⟨_,h,_⟩)
  · exact Bool.false_ne_true h.symm
  · exact Bool.false_ne_true h

/-- §4.3 (9)–(14)。外延值类型不限。给出一个相容情形后，
选得统一外延恰在各相容情形间外延一致时成立。 -/
def common {W X : Type} (r : W → Prop) (ext : W → X) (x : X) :=
  ∀ w, r w → ext w = x

theorem common_iff {W X : Type} (r : W → Prop) (ext : W → X) (has : ∃ w, r w) :
    (∃ x, common r ext x ∧ ∀ y, common r ext y → y = x) ↔
    ∀ w v, r w → r v → ext w = ext v := by
  obtain ⟨t,ht⟩ := has
  constructor
  · rintro ⟨x,h,_⟩ w v a b
    exact (h w a).trans (h v b).symm
  · intro h
    exact ⟨ext t, fun w hw => h w t hw ht, fun y hy => (hy t ht).symm⟩

theorem incompatible_extremes :
    (common (fun _ : Bool => False) id false ∧ common (fun _ : Bool => False) id true) ∧
    ¬∃ x, common (fun _ : Bool => True) id x := by
  refine ⟨⟨fun _ h => h.elim, fun _ h => h.elim⟩, ?_⟩
  rintro ⟨x,h⟩
  exact Bool.false_ne_true ((h false trivial).trans (h true trivial).symm)

/-- 让表达式在一个语境表达一个固定命题。由第三章的后语义检验，
若增加或移除相容世界无论如何都不改变句真，也许只是内容域不够丰富。
下式给出足够分离两个相容域所需的局部可表达性。 -/
theorem testing_content {W : Type} (r : C → C → W → Prop)
    (truth : P → W → Prop) (u a b : C)
    (express : ∃ p, ∀ w, truth p w ↔ r u a w) :
    (∀ p, post r (truth p) u a → post r (truth p) u b) ↔
      ∀ w, r u b w → r u a w := by
  constructor
  · obtain ⟨p,hp⟩ := express
    exact fun h w hw => (hp w).mp
      (h p (fun v hv => (hp v).mpr hv) w hw)
  · exact fun cut p => (post_range_test r u a b).mpr cut (truth p)

end PhilosophyLean.Assessment.Content

namespace PhilosophyLean.Assessment.ContextRoles

/-! MacFarlane, *Assessment Sensitivity*, ch. 4, pp. 79–92.

The small models below keep three maps distinct: the content selected by a context,
the circumstance selected for evaluating that content, and the resulting extension.
They therefore do not define indexicality by truth-value variation or relativism by
the mere presence of an extra coordinate. -/

def UseIndexical (content : Bool → Bool) := content false ≠ content true
def UseSensitive (value : Bool → Bool) := value false ≠ value true

/-- §4.4, pp. 79–80.  The analogue of (15): content may vary with the
context of use while every use has the same extension.  This is a countermodel
to identifying broad use-indexicality with use-sensitivity. -/
theorem indexicalWithoutUseSensitivity :
    ∃ content value : Bool → Bool,
      UseIndexical content ∧ ¬ UseSensitive value := by
  refine ⟨id, fun _ => true, Bool.false_ne_true, ?_⟩
  intro h
  exact h rfl

/-- §4.4, pp. 80–81.  The analogue of (16), and of temporalist (17): one
content can be retained while the circumstance selected by the context changes
its extension.  The model gives the converse independence result. -/
theorem useSensitivityWithoutIndexicality :
    ∃ content value : Bool → Bool,
      ¬ UseIndexical content ∧ UseSensitive value := by
  refine ⟨fun _ => false, id, ?_, Bool.false_ne_true⟩
  intro h
  exact h rfl

/-- §4.5.1, pp. 82–84.  If an operator shifts a coordinate, that coordinate
must be available.  The implication supplies only a sufficient test: a coordinate
may be motivated by memory, self-location, or attitude theory when no operator
in the language shifts it. -/
theorem operatorArgumentIsNotConverse :
    ∃ (hasOperator hasCoordinate : Bool → Prop),
      (∀ i, hasOperator i → hasCoordinate i) ∧
      ∃ i, hasCoordinate i ∧ ¬ hasOperator i := by
  refine ⟨(· = true), fun _ => True, fun _ _ => trivial, false, trivial, ?_⟩
  exact Bool.false_ne_true

/-- §4.5.2, pp. 84–87.  The same neutral content can receive different
accuracy values in different contexts.  Hence content alone does not recover
accuracy; this is the same sort of contextual completion already accepted for
possible worlds. -/
theorem contextCompletesAccuracy :
    ∃ (content : Bool → Unit) (accurate : Unit → Bool → Bool),
      (∀ c d, content c = content d) ∧
      accurate () false ≠ accurate () true ∧
      ¬ ∃ read : Unit → Bool, ∀ c, read (content c) = accurate (content c) c := by
  refine ⟨fun _ => (), fun _ c => c, fun _ _ => rfl, Bool.false_ne_true, ?_⟩
  rintro ⟨read, h⟩
  have a := h false
  have b := h true
  exact Bool.false_ne_true (a.symm.trans b)

/-- A constant content label can coexist with two different values
for correctness. This does not yet model the separate test
for being about something at arbitrary circumstances on p. 87. -/
theorem concernsWithoutBeingAbout :
    ∃ (content : Bool → Unit) (correct : Bool → Bool),
      (∀ c d, content c = content d) ∧ correct false ≠ correct true :=
  ⟨fun _ => (), id, fun _ _ => rfl, Bool.false_ne_true⟩

/-- §4.6, pp. 88–90.  Nonindexical contextualism keeps content fixed and
lets the context of use select the relevant standard.  Assessment does no work:
changing it never changes the value, while changing use can. -/
theorem nonindexicalContextualism :
    ∃ (content : Bool → Unit) (value : Bool → Bool → Bool),
      (∀ u v, content u = content v) ∧
      (∀ u a b, value u a = value u b) ∧
      value false false ≠ value true false := by
  exact ⟨fun _ => (), fun u _ => u, fun _ _ => rfl,
    fun _ _ _ => rfl, Bool.false_ne_true⟩

/-- §§4.6–4.7, pp. 89–91.  Adding both a use and an assessment argument does
not itself yield assessment-sensitivity.  The first value function ignores
assessment; the second ignores use.  Thus the compatibility rule, not the mere
arity of the semantics, determines on which side of MacFarlane's line a view lies. -/
theorem doubleRelativizationDoesNotDecide :
    ∃ contextual relativist : Bool → Bool → Bool,
      (∀ u a b, contextual u a = contextual u b) ∧
      contextual false false ≠ contextual true false ∧
      (∀ a u v, relativist u a = relativist v a) ∧
      relativist false false ≠ relativist false true := by
  exact ⟨fun u _ => u, fun _ a => a, fun _ _ _ => rfl,
    Bool.false_ne_true, fun _ _ _ => rfl, Bool.false_ne_true⟩

/-- §4.7, pp. 90–92.  A truth-value relativist can keep the proposition fixed
through every use and assessment while letting the assessor's standard change
its truth value.  This isolates assessment-sensitivity from content relativism. -/
theorem assessmentSensitiveWithoutAssessmentIndexicality :
    ∃ (content : Bool → Bool → Unit) (value : Bool → Bool → Bool),
      (∀ u a b, content u a = content u b) ∧
      value false false ≠ value false true :=
  ⟨fun _ _ => (), fun _ a => a, fun _ _ _ => rfl, Bool.false_ne_true⟩

/-- §4.7, pp. 91–92.  Conversely, assessment can select different contents
while all of them receive the same truth value.  Assessment-indexicality alone
therefore does not entail assessment-sensitivity. -/
theorem assessmentIndexicalWithoutAssessmentSensitivity :
    ∃ (content value : Bool → Bool → Bool),
      content false false ≠ content false true ∧
      (∀ u a b, value u a = value u b) := by
  exact ⟨fun _ a => a, fun _ _ => true, Bool.false_ne_true,
    fun _ _ _ => rfl⟩

end PhilosophyLean.Assessment.ContextRoles

namespace PhilosophyLean.Assessment.TruthNorms

variable {C W : Type}

/-! MacFarlane, *Assessment Sensitivity*, §§4.8–5.3, pp. 93–108.

This reconstruction keeps three claims apart: the object-language monadic truth
predicate is transparent at each circumstance; a context may select a circumstance
without changing the proposition/intension; and a rule governing assertions only
on the use/assessment diagonal cannot expose off-diagonal assessment sensitivity.
The normative bridge is represented as a definition, not derived from the semantics.
-/

/-- §4.8.  The naive object-language predicate “true” has, at each circumstance,
exactly the extension of the proposition to which it is applied.  This deliberately
does not offer a treatment of semantic paradoxes. -/
def monadicTrue (p : Claim C) : Claim C := p

theorem equivalenceSchema (p : Claim C) (u a : C) :
    monadicTrue p u a ↔ p u a := Iff.rfl

/-- Transparency at every point does not make truth assessment-insensitive. -/
theorem transparentTruthCanVary (likes : C → Prop) {yes no : C}
    (hy : likes yes) (hn : ¬ likes no) :
    varies (monadicTrue (assessed likes)) :=
  ⟨yes, yes, no, hy, hn⟩

/-- §4.9.  An occurrence's intension is a function from circumstances to values;
the context can separately select the circumstance at which it is evaluated. -/
abbrev Intension (W : Type) := W → Prop

def sameIntension (p q : Intension W) := ∀ w, p w ↔ q w

def trueAsUsed (select : C → W) (p : Intension W) (c : C) := p (select c)

/-- N4† fails even when N2† is granted.  The two occurrences have the same
intension, while their use contexts select different circumstances. -/
theorem newtonSmith_N4_countermodel :
    ∃ (select : Bool → Bool) (p q : Intension Bool),
      sameIntension p q ∧ trueAsUsed select p false ∧
        ¬ trueAsUsed select q true := by
  refine ⟨id, (· = false), (· = false), fun _ => Iff.rfl, rfl, ?_⟩
  intro h
  cases h

/-- N4‡ (p. 96) compares (Ψ, Ψ) with (Θ, Θ). Both context arguments change.
In the witness, only the assessment coordinate affects the circumstance selected. -/
def trueAsUsedAndAssessed (select : C → C → W)
    (p : Intension W) (u a : C) := p (select u a)

theorem newtonSmith_N4_double_countermodel :
    ∃ (select : Bool → Bool → Bool) (p q : Intension Bool),
      sameIntension p q ∧ trueAsUsedAndAssessed select p false false ∧
        ¬ trueAsUsedAndAssessed select q true true := by
  refine ⟨fun _ a => a, (· = false), (· = false), fun _ => Iff.rfl, rfl, ?_⟩
  intro h
  cases h

/-- §5.1.  A bare extension for “true” does not by itself select a practice.
The two practice maps disagree although they are paired with the very same truth map.
This is the formal underdetermination illustrated by Dummett's Martian. -/
theorem truthConditionsDoNotFixPractice :
    ∃ (truth permitted₁ permitted₂ : Bool → Prop),
      (∀ c, truth c) ∧ permitted₁ false ∧ ¬ permitted₂ false := by
  exact ⟨fun _ => True, fun _ => True, fun _ => False,
    fun _ => trivial, trivial, fun h => h⟩

/-- §5.2.  The Truth Rule is the bridge supplied by the reconstruction:
permission entails truth at the context where use and assessment coincide. -/
def satisfiesTruthRule (p : Claim C) (permitted : C → Prop) :=
  ∀ c, permitted c → p c c

def reflexivePermission (p : Claim C) : C → Prop := fun c => p c c

theorem reflexivePermissionSatisfies (p : Claim C) :
    satisfiesTruthRule p (reflexivePermission p) :=
  fun _ h => h

/-- §5.3.  The existential and universal versions of the quantified rule pull
in opposite directions for an assessment-sensitive taste claim. -/
def someAssessment (p : Claim C) (u : C) := ∃ a, p u a
def everyAssessment (p : Claim C) (u : C) := ∀ a, p u a

theorem quantifiedRulesDiverge (likes : C → Prop) {yes no : C}
    (hy : likes yes) (hn : ¬ likes no) :
    someAssessment (assessed likes) yes ∧
      ¬ everyAssessment (assessed likes) yes ∧
      reflexivePermission (assessed likes) yes := by
  exact ⟨⟨yes, hy⟩, fun h => hn (h no), hy⟩

/-- MacFarlane's construction of T*: erase the assessment coordinate by always
reusing the use context in its place. -/
def reflexiveProjection (p : Claim C) : Claim C := fun u _ => p u u

theorem projectionAgreesOnDiagonal (p : Claim C) (c : C) :
    reflexiveProjection p c c ↔ p c c := Iff.rfl

theorem projectionIgnoresAssessment (p : Claim C) (u a b : C) :
    reflexiveProjection p u a ↔ reflexiveProjection p u b := Iff.rfl

/-- Hence the Reflexive Truth Rule assigns exactly the same permissions to T and
T*, although T* is assessment-insensitive. -/
theorem reflexiveRuleCannotDistinguish (p : Claim C) :
    (∀ c, reflexivePermission (reflexiveProjection p) c ↔
      reflexivePermission p c) ∧
    (∀ u a b, reflexiveProjection p u a ↔ reflexiveProjection p u b) :=
  ⟨fun _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

/-- The off-diagonal cell hidden by that rule can nonetheless differ.  Here p is
the relativist taste table and its projection is the contextualist table. -/
theorem offDiagonalDifference (likes : C → Prop) {early late : C}
    (hy : likes early) (hn : ¬ likes late) :
    assessed likes early early ∧
      ¬ assessed likes early late ∧
      reflexiveProjection (assessed likes) early late :=
  ⟨hy, hn, hy⟩

end PhilosophyLean.Assessment.TruthNorms

namespace PhilosophyLean.Assessment.Retraction

variable {C A : Type}

/-! MacFarlane, *Assessment Sensitivity* (2014), §§5.4–5.8,
book pp. 108–117 (PDF 122–131).

The following reconstruction keeps apart truth at assertion, later assessment,
permission to reject, obligation to retract, and the historical target of a
retraction.  The normative rules are represented as rules, not derived from the
semantic clauses alone.
-/

/-- §5.4.  The rule targets a still-standing assertion and a failure at the
later assessment context. -/
def Required (p : Claim C) (standing : Prop) (use assess : C) : Prop :=
  standing ∧ ¬ p use assess

/-- Retraction removes the two forward-looking normative effects mentioned in
the text: the duty to answer challenges and the audience's authority to rely. -/
def EffectsUndone (answerable reliance : Prop) : Prop :=
  ¬ answerable ∧ ¬ reliance

theorem retracting_disavows_commitment (standing answerable reliance : Prop)
    (withdrawn : ¬ standing) (answer : answerable → standing) (rely : reliance → standing) :
    EffectsUndone answerable reliance :=
  ⟨fun h => withdrawn (answer h), fun h => withdrawn (rely h)⟩

/-- The assessor-based taste verdict holds initially. Given later dislike and an unretracted assertion,
the modeled retraction condition then holds. Changes in answerability and reliance are treated separately. -/
theorem permitted_then_required (likes : C → Prop) {early late : C}
    (yes : likes early) (no : ¬ likes late) :
    assessed likes early early ∧
      Required (assessed likes) True early late :=
  ⟨yes, trivial, no⟩

/-- The contextualist projection and relativist table agree when the assertion
is made, but can assign different later retraction obligations. -/
theorem diagonal_agreement_off_diagonal_retraction
    (likes : C → Prop) {early late : C}
    (yes : likes early) (no : ¬ likes late) :
    personal likes early early ∧ assessed likes early early ∧
      Required (assessed likes) True early late ∧
      ¬ Required (personal likes) True early late := by
  exact ⟨yes, yes, ⟨trivial, no⟩, fun h => h.2 yes⟩

/-- §5.4, p. 110. The original evidence strongly supports Uncle Jack’s coming to lunch. Aunt
Sally’s call makes his coming unlikely. MacFarlane describes an actual withdrawal and judges
the original assertion reasonable. The loss of good grounds is here specific to this case. -/
theorem lunch_evidence_and_reasonable_assertion :
    ∀ (C : Type) (goodGrounds reasonable atFault : C → Prop) (withdraw : C → C → Prop) (early late
      : C), (∀ (u : C), (goodGrounds u) → (reasonable u)) → (∀ (u : C), (reasonable u) → ¬atFault
      u) → (goodGrounds early) → ¬goodGrounds late → (withdraw early late) → (∃ (u : C), u ≠ late
      ∧ (withdraw u late) ∧ ¬atFault u) := by
  intro C grounds reasonable fault withdraw early late adequate blameless thenYes nowNo tookBack
  exact ⟨early, fun eq => nowNo (eq ▸ thenYes), tookBack, blameless early (adequate early thenYes)⟩

/-- §5.4, p. 108. A hearer may have acted on the word of the speaker before learning of a
retraction. The qualification concerns the time of learning. Whether the speaker bears moral
responsibility remains open. -/
theorem reliance_before_notice :
    ∀ (T : Type) (before : T → T → Prop) (relied entitled standing : T → Prop) (heard now : T), (∃
      (t : T), (before t heard) ∧ (relied t)) → (∀ (t : T), (entitled t) → (standing t)) →
      ¬standing now → ¬entitled now ∧ (∃ (t : T), (before t heard) ∧ (relied t)) := by
  intro T before relied entitled standing heard now earlier restsOn ended
  exact ⟨fun h => ended (restsOn now h), earlier⟩

/-- §5.4, pp. 108–109. MacFarlane allows a speaker who still takes the content to be true to
withdraw the assertion, for instance to end the obligation to defend it. Continuing belief and
withdrawal are the circumstance under discussion. The content’s truth is left open. -/
theorem withdrawal_while_still_believing :
    ∀ (I : Type) (believes withdrew committed owesReply : I → Prop), (∀ (i : I), (withdrew i) →
      ¬committed i) → (∀ (i : I), (owesReply i) → (committed i)) → (∃ (i : I), (believes i) ∧
      (withdrew i)) → (∃ (i : I), (believes i) ∧ ¬committed i ∧ ¬owesReply i) := by
  intro I believes withdrew committed owesReply release defense h
  obtain ⟨i, belief, act⟩ := h
  have gone := release i act
  exact ⟨i, belief, gone, fun reply => gone (defense i reply)⟩

/-- The original use and the later assessment have independent roles.  If the
table really changes across assessments, no rule using the use context twice
can recover both values. -/
theorem two_contexts_are_needed {p : Claim C} {u a : C}
    (onDiagonal : p u u) (offDiagonal : ¬ p u a) :
    ¬ (∀ x, p u x ↔ p u u) := by
  intro fixed
  exact offDiagonal ((fixed a).mpr onDiagonal)

/-- §5.5, pp. 110–111. Take the proposed rule of rejection even for a speaker dealing with a
previous assertion of her own. Permission can satisfy this rule without imposing the
obligation in §5.4. MacFarlane does not adopt the additional rule. -/
theorem permission_does_not_require_withdrawal :
    ∀ (C : Type) (p : (Claim C)) (u a : C) (live : Prop), live → ¬p u a → (∃ (may owe : C → Prop),
      (∀ (c : C), ¬p u c → (may c)) ∧ (∀ (c : C), (owe c) → (may c)) ∧ (may a) ∧ ¬(∀ (c : C),
      (Required p live u c) → (owe c))) := by
  intro C p u a live still no
  refine ⟨fun c => ¬ p u c, fun _ => False, fun _ h => h, fun _ h => h.elim, no, ?_⟩
  exact fun rule => rule a ⟨still, no⟩

/-- §5.5, pp. 110–111. The object of rejection is Samantha’s earlier act of assertion. The
proposal on p. 111 treats retraction as rejection of one’s own act. The domain here consists
of prior assertions. -/
theorem same_act_in_rejection_and_retraction :
    ∀ (I A : Type) (speaker : I → A) (reject : A → I → Prop) (retract : A → I → Prop), (∀ (x : A)
      (i : I), (retract x i) ↔ (reject x i) ∧ (speaker i) = x) → (∀ (i : I) (x : A), (reject x i)
      → ((retract x i) ↔ (speaker i) = x)) := by
  intro I A speaker reject retract proposal i x act
  exact ⟨fun tookBack => ((proposal x i).mp tookBack).2,
    fun own => (proposal x i).mpr ⟨act, own⟩⟩

/-- §5.6, p. 112, (6). Principle (6) concerns what one should believe on merely statistical
grounds. In this test, security throughout the open outcomes models the assurance one would
satisfy the Truth Rule. The example takes truth itself as the largest possible permission. -/
theorem lottery_and_belief_about_permission :
    ∀ (W : Type) (openOnEvidence loses : W → Prop) (actual : W), (loses actual) → (∃ (w : W),
      (openOnEvidence w) ∧ ¬loses w) → (∃ (permit : W → Prop), (∀ (w : W), (permit w) → (loses w))
      ∧ (permit actual) ∧ ¬(∀ (w : W), (openOnEvidence w) → (permit w))) := by
  intro W possible loses actual loss chance
  obtain ⟨w, openW, win⟩ := chance
  exact ⟨loses, fun _ h => h, loss, fun all => win (all w openW)⟩

/-- §5.6, pp. 112–113, (7). In (7) the second conjunct concedes ignorance of the first.
MacFarlane uses a proposed norm for belief to explain the challenge to the assertion. This
argument does not presuppose that all actual beliefs conform to that norm. -/
theorem second_conjunct_and_entitlement :
    ∀ (believes entitled knows : Prop), (believes → entitled → knows) → ¬knows → ¬(believes ∧
      entitled) ∧ (believes → ¬entitled) := by
  intro believes entitled knows norm ignorant
  exact ⟨fun h => ignorant (norm h.1 h.2), fun b e => ignorant (norm b e)⟩

/-- §5.6, p. 113. MacFarlane invokes factivity while varying the assessment of a fixed use.
This inference needs a positive attribution of knowledge at one assessment. Variation of the
complement alone would also allow knowledge to fail throughout. -/
theorem factivity_across_assessments :
    ∀ (C : Type) (knows p : (Claim C)) (u a b : C), (∀ (c : C), (knows u c) → (p u c)) → (knows u
      a) → ¬p u b → (p u a) ∧ ¬knows u b ∧ ¬(∀ (c : C), (knows u c) ↔ (knows u a)) := by
  intro C knows p u a b factive atA failB
  have notB : ¬knows u b := fun k => failB (factive b k)
  exact ⟨factive a atA, notB, fun invariant => notB ((invariant b).mpr atA)⟩

/-- §5.6, pp. 113–114. Page 114 states the Reflexive Knowledge Rule as a necessary condition
on permission. MacFarlane allows readers to use it in place of the Reflexive Truth Rule. He
proceeds with the latter and the Retraction Rule. -/
theorem reflexive_knowledge_requires_reflexive_truth :
    ∀ (C : Type) (permit : C → Prop) (knows p : (Claim C)), (∀ (c : C), (permit c) → (knows c c))
      → (∀ (u a : C), (knows u a) → (p u a)) → (∀ (c : C), (permit c) → (p c c)) := by
  intro C permit knows p rule factive c ok
  exact factive c c (rule c ok)

/-- §5.7, p. 115. Jim declines to assert again that tomatoes are vegetables. To withdraw the
old assertion he would have to perform a further act. This test of transitions leaves the
demand for coherence out of the update. -/
theorem jim_refuses_a_fresh_assertion :
    ∀ (I : Type) (live : I → Prop) (i : I) (willing : Prop), (live i) → ¬willing → (∃ (takesBack :
      I → Prop), ¬willing ∧ ((live i) ∧ ¬takesBack i)) ∧ (∃ (takesBack : I → Prop), ¬willing ∧
      ¬((live i) ∧ ¬takesBack i)) := by
  intro I live i willing initial declines
  exact ⟨⟨fun _ => False, declines, initial, fun h => h⟩,
    ⟨fun j => j = i, declines, fun h => h.2 rfl⟩⟩

/-- §5.7, pp. 115–116. Alberto must go back for every earlier flag after he starts planting
new ones. Bernardo has only one flag to repaint. Here each earlier flag remains in place until
picked up. The forward implication uses classical reasoning. -/
theorem flags_after_the_change :
    ∀ (I : Type) (viola picked : I → Prop), (∀ (i : I), ¬((viola i) ∧ ¬picked i)) ↔ (∀ (i : I),
      (viola i) → (picked i)) := by
  intro I viola picked
  constructor
  · intro noneLeft i old
    exact Classical.byContradiction (fun h => noneLeft i ⟨old, h⟩)
  · intro collected i h
    exact h.2 (collected i h.1)

/-- §5.7, p. 116. In MacFarlane’s formulation a belief at a context should be true as used and
assessed there. Replacing the truth at every later assessment with truth at the use leaves the
norm’s verdict unchanged. -/
theorem belief_rule_on_the_projection :
    ∀ (C : Type) (p : (Claim C)) (mayBelieve : C → Prop), (∀ (c : C), (mayBelieve c) → (p c c)) ↔
      (∀ (c : C), (mayBelieve c) → (TruthNorms.reflexiveProjection p c c)) := by
  intro C p mayBelieve
  exact Iff.rfl

/-- §5.8, p. 117, with §5.4. The conclusion of Chapter 5 concerns all normative predictions if
every content is invariant. The proof specializes this to the retraction rule. Both forms give
sufficient conditions for duties. -/
theorem retraction_for_invariant_contents :
    ∀ (I C : Type) (p : I → (Claim C)) (use : I → C) (live : I → Prop) (owe : I → C → Prop), (∀ (i
      : I) (u a : C), (p i u a) ↔ (p i u u)) → ((∀ (i : I) (a : C), (Required ((p i)) ((live i))
      ((use i)) a) → (owe i a)) ↔ (∀ (i : I) (a : C), (live i) ∧ ¬(p i ((use i)) ((use i))) → (owe
      i a))) := by
  intro I C p use live owe inv
  constructor
  · intro reassess i a h
    exact reassess i a ⟨h.1, fun atA => h.2 ((inv i (use i) a).mp atA)⟩
  · intro original i a h
    exact original i a ⟨h.1, fun self => h.2 ((inv i (use i) a).mpr self)⟩

/-! Chapter 6, §§6.1–6.3, book pp. 118–124 (PDF 132–138). -/

/-- §6.1, pp. 119–120. MacFarlane invokes Greek and Indian attitudes to the treatment of the
dead before each learned of the other. The inference takes his narrative as given. The
converse possibility involving misunderstanding is a separate passage. -/
theorem disagreement_before_contact :
    ∀ (A : Type) (differs disputes aware : A → A → Prop) (greeks indians : A), (∀ (x y : A),
      (disputes x y) → (aware x y)) → (differs greeks indians) → ¬aware greeks indians → (∃ (x y :
      A), (differs x y) ∧ ¬disputes x y) := by
  intro A differs disputes aware greeks indians contact different unknown
  exact ⟨greeks, indians, different, fun h => unknown (contact _ _ h)⟩

/-- §6.1, p. 120, (3)–(4). MacFarlane moves from (3) to (4) because a context already
specifies an agent. The relation still takes an attitude or act in context. It need not always
involve a proposition. -/
theorem context_supplies_the_agent :
    ∀ (A H C : Type) (agent : C → A) (d : A → A → H → C → Prop) (x : A) (h : H) (c : C), (∃ (y :
      A), y = (agent c) ∧ (d x y h c)) ↔ (d x ((agent c)) h c) := by
  intro A H C agent d x h c
  constructor
  · rintro ⟨y, rfl, diff⟩
    exact diff
  · exact fun diff => ⟨agent c, rfl, diff⟩

/-- §6.2, p. 121 n. 4. Note 4 observes that a requirement of overall coherence after adoption
may count every new attitude as an object of disagreement. The proof traces the failure to a
pre-existing pair. Other forms of incoherence are left open. -/
theorem incoherence_already_present :
    ∀ (H : Type) (holds : H → Prop) (conflict : H → H → Prop) (coherent : (H → Prop) → Prop), (∀
      (s : H → Prop) (a b : H), (coherent s) → (s a) → (s b) → ¬conflict a b) → (∃ (a b : H),
      (holds a) ∧ (holds b) ∧ (conflict a b)) → (∀ (h : H), ¬(coherent (fun (t : H) => (holds t) ∨
      t = h))) := by
  intro H holds conflict coherent excludes old h after
  obtain ⟨a, b, ha, hb, clash⟩ := old
  exact excludes _ a b after (Or.inl ha) (Or.inl hb) clash

/-- §6.2, p. 121 n. 5. Note 5 takes one lawyer to plead innocence, the other guilt. Both may
privately believe the client guilty. Here innocence is the negation of guilt and compatibility
is tested on just those contents. -/
theorem counsel_and_their_beliefs :
    ∀ (W : Type) (guilty : W → Prop), (∃ (w : W), (guilty w)) → ¬(∃ (w : W), ¬guilty w ∧ (guilty
      w)) ∧ (∃ (w : W), (guilty w) ∧ (guilty w)) := by
  intro W guilty possible
  obtain ⟨w, hw⟩ := possible
  constructor
  · rintro ⟨_, innocent, guiltyHere⟩
    exact innocent guiltyHere
  · exact ⟨w, hw, hw⟩

/-- §6.2, p. 122. Ned and Ted take rain to be pretty likely. MacFarlane fixes their credences
at 0.7 and 0.8. The reconstruction uses tenths and requires a single value for that
proposition at a time. -/
theorem adopting_a_precise_credence :
    ∀ (A : Type) (tenths : A → Nat) (likely : Nat → Prop) (ned ted : A), (tenths ned) = 7 →
      (tenths ted) = 8 → (likely 7) → (likely 8) → (likely ((tenths ned))) ∧ (likely ((tenths
      ted))) ∧ ¬(∃ (n : Nat), n = (tenths ned) ∧ n = (tenths ted)) := by
  intro A tenths likely ned ted seven eight l7 l8
  rw [seven, eight]
  refine ⟨l7, l8, ?_⟩
  rintro ⟨_, h, k⟩
  exact (by decide : (7 : Nat) ≠ 8) (h.symm.trans k)

/-- §6.2, p. 122. The prohibition on combining liking and hatred is MacFarlane’s description
of practical incoherence here. It is restricted to coherent positions on Bob. Beliefs range
over all the propositions under consideration about him. -/
theorem attitudes_toward_bob :
    ∀ (A P : Type) (likes hates : A → Prop) (believes : A → P → Prop) (jane sarah : A), (likes
      jane) → (hates sarah) → (∀ (p : P), (believes jane p) ↔ (believes sarah p)) → (∀ (x : A),
      ¬((likes x) ∧ (hates x))) → ¬(∃ (p : P), (believes jane p) ∧ ¬believes sarah p) ∧ (∃ (x y :
      A), (likes x) ∧ (hates y) ∧ x ≠ y) := by
  intro A P likes hates believes jane sarah like hate shared coherent
  constructor
  · rintro ⟨p, j, s⟩
    exact s ((shared p).mp j)
  · exact ⟨jane, sarah, like, hate, fun eq => coherent sarah ⟨eq ▸ like, hate⟩⟩

/-- The first recipient gets the frosting and the second the cake. -/
def Whole (x f c : A) : Prop := f = x ∧ c = x

/-- §6.3, p. 124. Alvin and Melvin each desire to eat the cupcake. The equality on the right
records the exclusivity of a portion. Taking the same eater twice tests repeating the same
centered desire. -/
theorem whole_cupcake :
    ∀ (A : Type) (x y : A), (∃ (f c : A), (Whole x f c) ∧ (Whole y f c)) ↔ x = y := by
  intro A x y
  constructor
  · rintro ⟨_, _, hx, hy⟩
    exact hx.1.symm.trans hy.1
  · rintro rfl
    exact ⟨x, x, ⟨rfl, rfl⟩, rfl, rfl⟩

def FrostingOnly (x f c : A) : Prop := f = x ∧ c ≠ x
def CakeOnly (x f c : A) : Prop := c = x ∧ f ≠ x

/-- §6.3, p. 124. Meg’s desire excludes the cake and Peg’s excludes the frosting. Keeping both
exclusions is what blocks simultaneous satisfaction at a single center. -/
theorem frosting_only_and_cake_only :
    ∀ (A : Type) (x y : A), (∃ (f c : A), (FrostingOnly x f c) ∧ (CakeOnly y f c)) ↔ x ≠ y := by
  intro A x y
  constructor
  · rintro ⟨_, _, hx, hy⟩ eq
    exact hy.2 (hx.1.trans eq)
  · intro diff
    exact ⟨x, y, ⟨rfl, Ne.symm diff⟩, rfl, diff⟩

def Together (p q : A → A → A → Prop) (x y : A) :=
  ∃ f c, p x f c ∧ q y f c

/-- §6.3, pp. 124–125. The inference uses the centered reading of desires to act. The
alternative on p. 124 incorporates the names into the contents themselves. On that reading
moving the center need not change the eater. -/
theorem shifting_the_eaters :
    ∀ (A : Type) (x y : A), x ≠ y → (Together Whole Whole x x) ∧ ¬Together Whole Whole x y ∧
      ¬Together FrostingOnly CakeOnly x x ∧ (Together FrostingOnly CakeOnly x y) := by
  intro A x y diff
  exact ⟨(whole_cupcake A x x).mpr rfl,
    fun fit => diff ((whole_cupcake A x y).mp fit),
    fun fit => (frosting_only_and_cake_only A x x).mp fit rfl,
    (frosting_only_and_cake_only A x y).mpr diff⟩

/-! Chapter 6, §§6.4–6.6, book pp. 125–131 (PDF 139–145). -/

/-- §6.4, p. 125. The two centered contents concern the agent at the point of evaluation. At
the same time Andy can be eating a sandwich and David can be doing something else. -/
theorem sandwiches_at_two_centers :
    ∀ (A : Type) (eats : A → Prop) (andy david : A), (eats andy) → ¬eats david → (∃ (x y : A), x ≠
      y ∧ (eats x) ∧ ¬eats y) ∧ ¬(∃ (z : A), (eats z) ∧ ¬eats z) := by
  intro A eats andy david yes no
  constructor
  · exact ⟨andy, david, fun eq => no (eq ▸ yes), yes, no⟩
  · rintro ⟨_, h, k⟩
    exact k h

/-- §6.4, p. 125. At three, the content that nobody was eating an hour ago concerns two.
Moving the first content to three permits joint truth. Returning it to Andy’s actual belief at
two makes joint accuracy impossible. -/
theorem earlier_hour_in_the_second_belief :
    ∀ (A : Type) (andy : A), (∃ (eats : A → Nat → Prop), (eats andy 3) ∧ (∀ (x : A), ¬eats x 2)) ∧
      ¬(∃ (eats : A → Nat → Prop), (eats andy 2) ∧ (∀ (x : A), ¬eats x 2)) := by
  intro A andy
  constructor
  · exact ⟨fun i t => i = andy ∧ t = 3, ⟨rfl, rfl⟩, fun _ h => (by decide : (2 : Nat) ≠ 3) h.2⟩
  · rintro ⟨_, yes, noneAtTwo⟩
    exact noneAtTwo andy yes

/-- §6.4, p. 126. On the proposed modal analysis any first attitude would preclude an
impossible second one. MacFarlane takes this as a reason to leave preclusion primitive. -/
theorem impossible_accuracy_in_every_circumstance :
    ∀ (W : Type) (b : W → Prop), ¬(∃ (w : W), (b w)) → (∀ (a : W → Prop), ¬(∃ (w : W), (a w) ∧ (b
      w))) := by
  intro W b impossible a joint
  obtain ⟨w, _, hb⟩ := joint
  exact impossible ⟨w, hb⟩

/-- §6.4, p. 126 n. 11. This is a consequence we draw from the properties suggested in note
11. Its force depends on what counts as a combination in the domain. The note does not say
that every combination is itself an eligible item for each rule. -/
theorem common_enlargement_of_precluding_attitudes :
    ∀ (A : Type) (precludes extendsByAdding : A → A → Prop), (∀ (x y : A), (precludes x y) →
      (precludes y x)) → (∀ (x : A), ¬precludes x x) → (∀ (x y z : A), (precludes x y) →
      (extendsByAdding z x) → (precludes z y)) → (∀ (x y : A), (precludes x y) → ¬(∃ (z : A),
      (extendsByAdding z x) ∧ (extendsByAdding z y))) := by
  intro A precludes enlarges symm irrefl mono x y apart h
  obtain ⟨z, left, right⟩ := h
  have zy := mono x y z apart left
  exact irrefl z (mono y z z (symm z y zy) right)

/-- §6.4, pp. 126–127. The belief that David had yesterday can be accurate even though its
content, evaluated with the current assessor as center, is false. The change can involve
person or time or both. -/
theorem davids_belief_yesterday :
    ∀ (A T : Type) (eats : A → T → Prop) (david assessor : A) (thenTime now : T), (eats david
      thenTime) → ¬eats assessor now → ¬(∀ (x y : A) (t s : T), (eats x t) ↔ (eats y s)) ∧ ¬(david
      = assessor ∧ thenTime = now) := by
  intro A T eats david assessor t now yes no
  constructor
  · exact fun fixed => no ((fixed david assessor t now).mp yes)
  · rintro ⟨rfl, rfl⟩
    exact no yes

/-- §6.4, p. 128. Jane’s belief concerns this world and June’s concerns the imagined world.
The proof checks the counts. MacFarlane is cautious about intuitions of disagreement between
the two. -/
theorem mars_in_two_circumstances :
    ∀ (W : Type) (moons : W → Nat) (here there : W), (moons here) = 2 → (moons there) = 1 → (∃ (w
      v : W), w ≠ v ∧ (moons w) = 2 ∧ (moons v) = 1) ∧ ¬(∃ (w : W), (moons w) = 2 ∧ (moons w) = 1) := by
  intro W moons here there two one
  have diff : (2 : Nat) ≠ 1 := by decide
  constructor
  · refine ⟨here, there, ?_, two, one⟩
    intro eq
    exact diff (two.symm.trans ((congrArg moons eq).trans one))
  · rintro ⟨w, a, b⟩
    exact diff (a.symm.trans b)

/-- Under a relativist taste table, two opposed verdicts cannot both be
accurate at one common assessment, while each can be reflexively accurate at
its own context. -/
theorem joint_and_reflexive_accuracy_come_apart
    (likes : C → Prop) {yum yuk : C}
    (hy : likes yum) (hk : ¬ likes yuk) :
    (∀ a, ¬ (assessed likes yum a ∧ ¬ assessed likes yuk a)) ∧
      assessed likes yum yum ∧ ¬ assessed likes yuk yuk :=
  ⟨fun _ h => h.2 h.1, hy, hk⟩

/-- §6.6, pp. 130–131, (6)–(7). MacFarlane considers avowals of liking and hating licorice.
Even the contextualist can invoke practical noncotenability. A reply beginning with “No” and
the anaphoric expressions in (7) motivate the next step. -/
theorem avowals_about_licorice :
    ∀ (A : Type) (likes hates : A → Prop) (yum yuk : A), (likes yum) → (hates yuk) → (∀ (x : A),
      ¬((likes x) ∧ (hates x))) → (∃ (x y : A), (likes x) ∧ (hates y)) ∧ ¬(∃ (x : A), (likes x) ∧
      (hates x)) := by
  intro A likes hates yum yuk yes hate incompatible
  constructor
  · exact ⟨yum, yuk, yes, hate⟩
  · rintro ⟨x, h⟩
    exact incompatible x h

end PhilosophyLean.Assessment.Retraction

namespace PhilosophyLean.Assessment.Applications
variable {C W X F : Type}

/-- §6.6，书页131–133，Yum 与 Yuk ︱ 在同一口味反应表中，非索引语境主义和相对主义可有同一对立内容。前者按各自使用语境给出两项准确，后者在任一共同评估中排除同时准确。原 divergent_accuracy 的第二合取只指各自反身准确。 -/
theorem disagreement_quantifiers (likes : C → Prop) {y n : C}
    (yes : likes y) (no : ¬ likes n) :
    (∀ a, personal likes y a ∧ ¬personal likes n a) ∧
    (∀ a, ¬(assessed likes y a ∧ ¬assessed likes n a)) ∧
    (assessed likes y y ∧ ¬assessed likes n n) :=
  ⟨fun _ => ⟨yes,no⟩, divergent_accuracy likes yes no⟩

/-- §§6.6–6.8，书页132–137，撤回与表6.1 ︱ 在原断言仍有效的条件下，Yuk 的否定与 Yum 的肯定都可依反身规范作出。Yuk 判它不准确不会使 Yum 从原立场负有撤回义务。只有在她现时评估也改变时，旧断言才触发撤回。证成与对话回指另需语用证据。 -/
theorem change_not_challenge (likes : C → Prop) {y n : C}
    (yes : likes y) (no : ¬likes n) :
    ¬assessed likes y n ∧ ¬Retraction.Required (assessed likes) True y y ∧
    (∀ now, Retraction.Required (assessed likes) True y now ↔ ¬ likes now) :=
  ⟨no, fun h => h.2 yes, fun _ => ⟨fun h => h.2, fun h => ⟨trivial,h⟩⟩⟩

def flavorVerdict (flavor : C → F) (favors : C → F → Prop) : Claim C :=
  fun u a => favors a (flavor u)

/-- §§7.1–7.2.3，书页142–152，意面 ︱ 使用语境选出当时那份食物的风味，评估语境选出衡量它的口味。评估者可以继续认可中午那盘意面而拒绝下午的同一盘。把风味也移到下午会误报撤回。 -/
theorem pasta (flavor : C → F) (favors : C → F → Prop) (u a : C)
    (old : favors a (flavor u)) (newer : ¬favors a (flavor a)) :
    ¬Retraction.Required (flavorVerdict flavor favors) True u a ∧
    ¬flavorVerdict flavor favors a a ∧ flavor u ≠ flavor a :=
  ⟨fun h => h.2 old, newer, fun e => newer (e ▸ old)⟩

/-- §§7.2.5–7.2.8，书页153–160，认识与相信 ︱ 把可靠性弱化为在相关可能情形中约翰相信时评估者都赞同。二人实际同意不能推出这种联系。故只靠事实性及实际同意无法解释认识动词的双重承诺。此处检验一种充分跟踪要求。 -/
theorem same_verdict_not_tracking :
    ∃ john me : Bool → Prop, john true ∧ me true ∧ ¬(∀ w, john w → me w) :=
  ⟨fun _ => True, fun w => w = true, trivial, rfl, fun h => by cases h false trivial⟩

def cookies (gets enjoys : X → X → Prop) (judge : X → X) :=
  ∀ x, ∃ y, gets x y ∧ enjoys (judge x) y

/-- §7.2.9，书页160–162，例14–18 ︱ 两类收受者各拿自己喜欢的一色饼干。把评判者绑定到收受者时全称为真，固定到任一类时全称为假。绑定读法可由明说的 to x 提供，此结果并不能判定英语有无隐代词。 -/
theorem distributed_cookies :
    cookies (@Eq Bool) (@Eq Bool) id ∧ ¬∃ j, cookies (@Eq Bool) (@Eq Bool) (fun _ => j) := by
  refine ⟨fun x => ⟨x,rfl,rfl⟩, ?_⟩
  rintro ⟨j,h⟩
  obtain ⟨a,ha,ja⟩ := h true
  obtain ⟨b,hb,jb⟩ := h false
  cases (ha.trans ja.symm).trans (jb.trans hb.symm)

/-- §§7.2.10–11，第 162–166 页，例 19–32。风味不变，原先喜欢，现时不喜欢，则原处肯定真，按现时标准重评旧肯定不真，原话仍有效就满足撤回条件。这里实际更换了评估标准。明说「对我」的局部口味和反事实接近关系没有写入此式。 -/
theorem constant_flavor (flavor : C → F) (favors : C → F → Prop) (u a : C)
    (same : flavor u = flavor a) (thenOk : favors u (flavor u))
    (nowNo : ¬favors a (flavor a)) :
    flavorVerdict flavor favors u u ∧ ¬flavorVerdict flavor favors u a ∧
    Retraction.Required (flavorVerdict flavor favors) True u a := by
  have neg : ¬flavorVerdict flavor favors u a := fun h => nowNo (same ▸ (show favors a (flavor u) from h))
  exact ⟨thenOk,neg,trivial,neg⟩

def compatibleWith (p q : W → Prop) := ∃ w, p w ∧ q w

/-- §§7.3.1–2，书页167–171，混合态度 ︱ 在事实与计划的配对空间上，若所有单点都算可供测试的完备状态，和每个测试的相容关系就完全决定内容的外延。增加可测试性是本重建的条件。 -/
theorem hyperstate_tests (p q : W → Prop) :
    (∀ s, compatibleWith p s ↔ compatibleWith q s) ↔ ∀ w, p w ↔ q w := by
  constructor
  · intro h w
    constructor
    · intro hp
      obtain ⟨v,hv,rfl⟩ := (h (fun v => w = v)).mp ⟨w,hp,rfl⟩
      exact hv
    · intro hq
      obtain ⟨v,hv,rfl⟩ := (h (fun v => w = v)).mpr ⟨w,hq,rfl⟩
      exact hv
  · intro h s
    constructor
    · rintro ⟨w,hp,hs⟩
      exact ⟨w,(h w).mp hp,hs⟩
    · rintro ⟨w,hq,hs⟩
      exact ⟨w,(h w).mpr hq,hs⟩

/-- §§7.3.3–4，第 173–175 页。可让一切理性点上相信都与喜欢等值，确有理性点，另有一点喜欢却不相信。最后一点必不理性。给出理性条件下的配合，不自动得到两种心理状态等同。 -/
theorem alex :
    ∃ rational likes believes : Bool → Prop,
      (∀ a, rational a → (believes a ↔ likes a)) ∧ rational true ∧
      likes false ∧ ¬believes false :=
  ⟨fun a => a = true, fun _ => True, fun a => a = true,
   fun _ h => ⟨fun _ => trivial,fun _ => h⟩,rfl,trivial,by decide⟩

/-- 第八章开头，第 176–178 页，例 1–2 与 Closure。在同一限制下，给定任何针对 q 的信念条件，只要它满足，就可从已知 p 与逐点蕴涵得到知道 q。把相信 q 明列为前提。能否无需调查便形成这项信念还需说明。 -/
theorem closure_capacity (p q : W → Prop) (actual : W) (b : Prop)
    (r s : W → Prop) (h : knows p actual b r s) (pq : ∀ w, p w → q w) :
    ∀ bq : Prop, bq → knows q actual bq r s :=
  fun _ hb => ⟨pq actual h.1,hb,fun w hw nq => h.2.2 w hw (fun hp => nq (pq w hp))⟩

/-- 第8章，书页176–178、183–189，失窃反例 ︱ 若引入一个未排除且不满足q的新情形，在新标准下p与q均不能算知道，旧标准却仍允许两者。推理前后换标准才有表面反例。 -/
theorem standards_shift (p q : W → Prop) (w : W) (r s t : W → Prop)
    (pKnow : knows p w True r s) (pq : ∀ x, p x → q x)
    (fresh : ∃ x, t x ∧ ¬q x ∧ ¬r x) :
    knows q w True r s ∧ ¬knows p w True r t ∧ ¬knows q w True r t := by
  have hq := closure_capacity p q w True r s pKnow pq True trivial
  have nq := (new_alternative hq fresh).2
  exact ⟨hq,fun hp => nq (closure_capacity p q w True r t hp pq True trivial),nq⟩

/-- §§8.3–8.4.1，书页188–192，Sam ︱ 旧标准下准确，新标准下不成立。两个方案今天对同一内容的一元真假判断一致，但把旧使用投回原标准会阻止撤回。证明重用第5章的反身投影和第8章的新增备选。 -/
theorem sam (p : W → Prop) (w : W) (r : W → Prop) (std : C → W → Prop) (u a : C)
    (k : knows p w True r (std u)) (fresh : ∃ x, std a x ∧ ¬p x ∧ ¬r x) :
    let verdict : Claim C := fun _ j => knows p w True r (std j)
    ¬ TruthNorms.reflexiveProjection verdict a a ∧
    Retraction.Required verdict True u a ∧
    ¬Retraction.Required (TruthNorms.reflexiveProjection verdict) True u a := by
  have neg := (new_alternative k fresh).2
  exact ⟨neg,⟨trivial,neg⟩,fun h => h.2 k⟩

/-- §8.4.2，书页192–194，Alex、Beth与Candace ︱ 固定Alex的严格标准。Beth和Candace共用宽松标准却一肯定一否定。只输入两人的标准，不可能预测这两组实际判断是否相冲。 -/
theorem three_attributors :
    let strict := fun person : Nat => person = 0
    let affirms := fun person : Nat => person = 1
    ¬∃ clash : Prop → Prop → Prop, ∀ i j : Nat,
      clash (strict i) (strict j) ↔ ¬(affirms i ↔ affirms j) := by
  intro strict affirms
  rintro ⟨clash,h⟩
  have eq : strict 1 = strict 2 := propext (by change 1 = (0 : Nat) ↔ 2 = 0; decide)
  have yes : clash (strict 0) (strict 1) := (h 0 1).mpr (by change ¬((0 : Nat) = 1 ↔ (1 : Nat) = 1); decide)
  rw [eq] at yes
  exact (h 0 2).mp yes (by change (0 : Nat) = 1 ↔ (2 : Nat) = 1; decide)

def knowledgeAt (p : (W → Prop) → W → Prop) (spot : C → W) (bel : C → C → Prop)
    (ruled : C → W → Prop) (std : C → W → Prop) : Claim C :=
  fun u a => knows (p (std a)) (spot u) (bel u a) (ruled u) (std a)

/-- §§8.3、8.5，书页188–189、194–196，事实性 ︱ 让补语本身也依赖相关备选，故可覆盖嵌套知识。对每个使用与评估配对分别推出补语。结论保持同一对坐标，不可拿约翰处的真与汉娜处的真拼成中立者处的真。 -/
theorem factivity_all_pairs (p : (W → Prop) → W → Prop) (spot : C → W) (bel : C → C → Prop)
    (ruled : C → W → Prop) (std : C → W → Prop) :
    absolute (knowledgeAt p spot bel ruled std) (fun u a => p (std a) (spot u)) :=
  fun _ _ h => h.1

/-- §§8.5–6，书页195–200，旁观者 ︱ 假设两项高阶知识各自在同一评估中保证相反的低阶内容，两项高阶知识便不能共真。即使各人在自己的位置都满足，仍没有共同见证。 -/
theorem no_neutral_observer (p j h : C → Prop)
    (jf : ∀ a, j a → p a) (hf : ∀ a, h a → ¬p a) :
    ¬∃ a, j a ∧ h a := by
  rintro ⟨a,hj,hh⟩
  exact hf a hh (jf a hj)

/-- §8.6，书页196–198，登月与Bob ︱ 一元真把当前评估传给所说内容。显式报告原评估则把坐标固定。对角上成立而从严评估失败的同一断言可区分这两种话语。 -/
theorem bob_report (p : Claim C) (u a : C) (lo : p u u) (hi : ¬p u a) :
    ¬TruthNorms.monadicTrue p u a ∧ fixedReport p u a :=
  ⟨hi,lo⟩

def access (trace : W → Nat → X) (t : Nat) (w v : W) :=
  ∀ d, d ≤ t → trace w d = trace v d

/-- §§9.1.1–4，书页202–204，历史可及性 ︱ 把对象域和所有原子外延合为逐时记录。以自然数时间实现，等到当时为止给出等价关系，较晚可及蕴涵较早可及。这里没有假定以后必然继续重合。 -/
theorem history_equivalence (trace : W → Nat → X) (s t : Nat) (h : s ≤ t) :
    Equivalence (access trace t) ∧
    ∀ w v, access trace t w v → access trace s w v :=
  ⟨⟨fun _ _ _ => rfl,fun a _ hd => (a _ hd).symm,
    fun a b _ hd => (a _ hd).trans (b _ hd)⟩,
    fun _ _ a d hd => a d (Nat.le_trans hd h)⟩

def allAt (s p : W → Prop) := ∀ v, s v → p v

/-- §§9.2–9.5，书页205–217，图9.1 ︱ 在两种天气尚均可及的节点，否定“所有分支明日晴”与“所有分支明日不晴”真值不同。逐支先析取天气及其否定则处处为真，不能交换全称和析取。 -/
theorem peirce_scope (s p : W → Prop) (yes : ∃ w, s w ∧ p w) (no : ∃ w, s w ∧ ¬p w) :
    ¬allAt s p ∧ ¬allAt s (fun w => ¬p w) ∧ allAt s (fun w => p w ∨ ¬p w) := by
  obtain ⟨a,sa,pa⟩ := yes
  obtain ⟨b,sb,np⟩ := no
  exact ⟨fun h => np (h b sb),fun h => h a sa pa,fun v _ => Classical.em (p v)⟩

/-- §§9.5–6，书页218–221，式25、26 ︱ 对所有偶然句只记录同一个未定值时，风或不晴与晴或不晴的两个输入逐项相同。要求一个输出未定、另一个输出真会矛盾，与具体三值表无关。 -/
theorem truth_table_limit (i t : X) (d : i ≠ t) (combine : X → X → X)
    (wind sun noSun : X) (a : wind = i) (b : sun = i) (c : noSun = i) :
    ¬(combine wind noSun = i ∧ combine sun noSun = t) := by
  rw [a,b,c]
  exact fun h => d (h.1.symm.trans h.2)

inductive Branch where
  | rain | sun₁ | sun₂
  deriving DecidableEq

def monday (_ : Branch) := True
def sunnyCase (w : Branch) := w ≠ .rain
def rainyCase (w : Branch) := w = .rain

/-- §§9.4、9.7–8，书页209–211、222–228，图9.1–2 ︱ 周一三条历史重合。周二晴支尚有两条历史，雨支只有一条。按两地各自剩余历史可以给同一句旧断言相反的准确性评价，任何仅由周一使用选取的单一世界都无法同时复制。 -/
theorem jake_branches :
    allAt (horizons monday sunnyCase) sunnyCase ∧
    allAt (horizons monday rainyCase) (fun w => ¬sunnyCase w) ∧
    ¬allAt monday sunnyCase ∧
    ¬∃ w, (sunnyCase w ↔ allAt sunnyCase sunnyCase) ∧
      (sunnyCase w ↔ allAt rainyCase sunnyCase) := by
  have s : narrows monday sunnyCase :=
    ⟨fun _ _ => trivial,.rain,trivial,fun h => h rfl⟩
  have r : narrows monday rainyCase :=
    ⟨fun _ _ => trivial,.sun₁,trivial,by intro h; cases h⟩
  have pos := future_settled s (fun _ h => h) ⟨.rain,trivial,fun h => h rfl⟩
  refine ⟨pos.1,?_,pos.2,?_⟩
  · intro w hw hs
    exact hw.elim (fun z => hs z.2) (fun z => z.1 r)
  · rintro ⟨_,yes,no⟩
    exact no.mp (yes.mpr (fun _ h => h)) .rain rfl rfl

/-- §9.8.1，书页226–227，非嵌套评估 ︱ 若评估语境与原语境的历史集合不成严格收窄关系，则按原文条件回到使用集合。对不相交分支，取交集会使所有断言空真，不能用来替代该条款。 -/
theorem disjoint_not_intersection (s t : W → Prop) (ss : ∃ w, s w) (tt : ∃ w, t w)
    (disj : ∀ w, s w → ¬t w) :
    allAt (update s t) (fun _ => False) ∧ ¬allAt (horizons s t) (fun _ => False) := by
  obtain ⟨a,sa⟩ := ss
  obtain ⟨b,tb⟩ := tt
  exact ⟨fun w h => disj w h.1 h.2,fun h =>
      h a (.inr ⟨fun n => disj b (n.1 b tb) tb,sa⟩)⟩

def settledAt (s p : W → Prop) : W → Prop := fun _ => allAt s p

/-- §9.8.3，书页229–230，式40–43 ︱ 在每个非空、内部全可及的节点，p在整节点成立等价于必然p在整节点成立。若各分支意见不同，排中仍在整节点成立，两个必然项的析取却不成立。不能把节点后承直接放进逐世界的分情况子证明。 -/
theorem cases_rule_limit (s p : W → Prop) (yes : ∃ w, s w ∧ p w)
    (no : ∃ w, s w ∧ ¬p w) :
    (∀ q, allAt s q ↔ allAt s (settledAt s q)) ∧
    allAt s (fun w => p w ∨ ¬p w) ∧
    ¬allAt s (fun w => settledAt s p w ∨ settledAt s (fun v => ¬p v) w) := by
  obtain ⟨hp,hn,hem⟩ := peirce_scope s p yes no
  obtain ⟨w,hw,_⟩ := yes
  exact ⟨fun _ => ⟨fun h _ _ => h,fun h => h w hw⟩,hem,fun h => (h w hw).elim hp hn⟩

/-- §§9.9–11，书页230–237，投币 ︱ 用两条等权历史及以二为分母的自然数计算。两边都非超级真时，仍能以每边一半计算。花一元赌一面中则得百元，期望收益严格为正。等权及线性效用为另加的示例条件。 -/
theorem fair_coin :
    ¬allAt (fun _ : Bool => True) (fun b => b = true) ∧
    ¬allAt (fun _ : Bool => True) (fun b => b ≠ true) ∧
    1 * 100 + 1 * 0 > 2 * 1 :=
  ⟨(fun h => by cases h false trivial),fun h => h true trivial rfl,by decide⟩

/-- §§10.1–2，书页238–248，咖啡店与旁听者 ︱ 固定说者的可能世界，再加入一位知情者的限制。对所有普通命题，原来开放的可能都在合并后保存，当且仅当这位知情者完全不排除原有可能。必要性用单点命题，假定命题域足够丰富。 -/
theorem eavesdropper (s g : W → Prop) :
    (∀ p, might s p → might (update s g) p) ↔ ∀ w, s w → g w := by
  constructor
  · intro all w hw
    obtain ⟨v,hv,e⟩ := all (fun x => x = w) ⟨w,hw,rfl⟩
    exact e ▸ hv.2
  · rintro sub p ⟨w,sw,pw⟩
    exact ⟨w,⟨sw,sub w sw⟩,pw⟩

/-- §§10.3–4，书页249–259，嵌入与责任 ︱ 可能不在抽屉与不可能在抽屉不同。若新信息完全排除所说情形，旧判断在原信息下仍为真，但须撤回评估敏感的旧断言；把断言明确限制到原信息则不同。 -/
theorem keys (s p : W → Prop) (yes : might s p) (no : might s (fun w => ¬p w)) :
    ¬(¬might s p) ∧ might s (fun w => ¬p w) ∧
    let possible : Claim (W → Prop) := fun _ i => might i p
    Retraction.Required possible True s (update s (fun w => ¬p w)) ∧
    ¬Retraction.Required (fixedReport possible) True s (update s (fun w => ¬p w)) :=
  ⟨fun n => n yes,no,⟨trivial,(eliminate_possibility yes).2⟩,fun h => h.2 yes⟩

/-- §§10.4.4、10.5.1–2，书页260–264，记忆衰退 ︱ 昨天掌握证明、今天忘了证明时，依旧证据作批评和依现证据作探究会给出不同的must。让评估任务决定取哪一组信息可以表示这个差别；语用选择本身尚须说明。 -/
theorem forgotten (before now p : W → Prop) (old : allAt before p)
    (doubt : might now (fun w => ¬p w)) :
    allAt before p ∧ ¬allAt now p ∧ ∃ w, now w ∧ ¬before w := by
  obtain ⟨w,hw,np⟩ := doubt
  exact ⟨old,fun h => np (h w hw),w,hw,fun b => np (old w b)⟩

abbrev Sentence (W : Type) := (W → Prop) → W → Prop
def accept (φ : Sentence W) (i : W → Prop) := allAt i (φ i)
def fact (p : W → Prop) : Sentence W := fun _ => p
def possibleAt (φ : Sentence W) : Sentence W := fun i _ => might i (φ i)
def fak (info : W → W → Prop) (φ : Sentence W) : Sentence W :=
  fun _ w => might (info w) (φ (info w))

/-- §10.5.3，书页264–265，式30、31 ︱ 可能的否定等于必然不，必然的否定等于可能不。第二个方向由否定全称抽取反例，证明明确调用经典反证。 -/
theorem modal_duals (i p : W → Prop) :
    (¬might i p ↔ allAt i (fun w => ¬p w)) ∧
    (¬allAt i p ↔ might i (fun w => ¬p w)) := by
  constructor
  · exact ⟨fun n w h hp => n ⟨w,h,hp⟩,fun h ⟨w,hw,hp⟩ => h w hw hp⟩
  · constructor
    · intro n
      apply Classical.byContradiction
      intro no
      exact n (fun w h => Classical.byContradiction (fun np => no ⟨w,h,np⟩))
    · exact fun ⟨w,hw,np⟩ h => np (h w hw)

/-- §10.5.4，书页265–267，FAK ︱ 依第265页公式的存在量词，切到指定人的信息后，内嵌一次might不改变FAK的结果。此证明允许信息敏感的补语，也不要求信息集非空。 -/
theorem fak_absorbs_might (info : W → W → Prop) (φ : Sentence W) (i : W → Prop) (w : W) :
    fak info (possibleAt φ) i w ↔ fak info φ i w := by
  constructor
  · rintro ⟨_,_,hp⟩
    exact hp
  · rintro ⟨v,hv,hp⟩
    exact ⟨v,hv,v,hv,hp⟩

/-- §10.5.4，书页265末段、266注20 ︱ 正文雨例写every，公式及注20用some。两世界仅一处有雨，按公式FAK为真，按末段全称读法为假，且全称版不再吸收内部might。此为底本异读的后果。 -/
theorem fak_readings :
    let rain := fun w : Bool => w = true
    fak (fun _ => unknown) (fact rain) unknown true ∧
    ¬allAt unknown rain ∧ accept (possibleAt (fact rain)) unknown :=
  ⟨⟨true,trivial,rfl⟩,(fun h => by cases h false trivial),fun _ _ => ⟨true,trivial,rfl⟩⟩

def within (i j : W → Prop) := ∀ w, i w → j w
def largestAllowed (i : W → Prop) (φ : Sentence W) (j : W → Prop) :=
  within j i ∧ accept φ j ∧ ∀ k, within j k → within k i → accept φ k → within k j
def indicative (φ ψ : Sentence W) : Sentence W :=
  fun i _ => ∀ j, largestAllowed i φ j → accept ψ j

/-- §10.5.5，书页267–270，式36–41 ︱ 采用原信息集之内的极大子集。对不随信息而变的前件，交集恰是唯一极大子集，所以一般条件句可约化成在交集上接受后件。证明不预设任意前件都有唯一极大子集。 -/
theorem factual_update (i p : W → Prop) (ψ : Sentence W) (w : W) :
    indicative (fact p) ψ i w ↔ accept ψ (update i p) := by
  constructor
  · intro h
    exact h _ ⟨fun _ x => x.1,fun _ x => x.2,fun _ _ si ap _ x => ⟨si _ x,ap _ x⟩⟩
  · intro h j hj
    have sub : within j (update i p) := fun v x => ⟨hj.1 v x,hj.2.1 v x⟩
    have rev : within (update i p) j :=
      hj.2.2 _ sub (fun _ x => x.1) (fun _ x => x.2)
    have e : j = update i p := funext (fun v => propext ⟨sub v,rev v⟩)
    exact e.symm ▸ h

def impossibleAt (p : W → Prop) : Sentence W := fun i _ => ¬might i p

/-- §10.5.5，书页267–270，图10.1、10.2 ︱ 中国和波士顿各自开放且地理互斥。在原集合“不可能在波士顿”为假。以中国作前件会收窄信息，因而整个条件句可被接受。 -/
theorem boston_china (i china boston : W → Prop) (c : might i china)
    (b : might i boston) (apart : ∀ w, china w → ¬boston w) :
    might i china ∧ might i boston ∧ ¬accept (impossibleAt boston) i ∧
    accept (indicative (fact china) (impossibleAt boston)) i := by
  obtain ⟨v,hv,_⟩ := c
  refine ⟨⟨v,hv,by assumption⟩,b,fun h => h v hv b,?_⟩
  intro w _
  refine (factual_update i china (impossibleAt boston) w).mpr ?_
  rintro _ _ ⟨x,hx,hb⟩
  exact apart x hx.2 hb

/-- §§10.3.3、10.5.5，书页253、269–271，Yalcin ︱ p且可能非p只有空信息集能接受。条件句遇到此类前件的不自然还用到直陈式的预设，单从真值定义只会得到空真。 -/
theorem yalcin (p i : W → Prop) :
    accept (fun j w => p w ∧ might j (fun v => ¬p v)) i ↔ ∀ w, ¬i w := by
  constructor
  · intro h w hw
    obtain ⟨v,hv,nv⟩ := (h w hw).2
    exact nv (h v hv).1
  · exact fun h w hw => (h w hw).elim

/-- §10.5.5，书页252、271，式19 ︱ 保接受性版本的否后式。若每个世界街道都干，而加入下雨后每个世界街道都不干，则原信息排除了下雨。 -/
theorem dry_streets (i rain dry : W → Prop)
    (h : accept (indicative (fact rain) (fact (fun w => ¬dry w))) i)
    (d : allAt i dry) : allAt i (fun w => ¬rain w) := by
  intro w hw rw
  exact (factual_update i rain _ w).mp (h w hw) w ⟨hw,rw⟩ (d w hw)

/-- §10.5.5，书页252、271，式20 ︱ 改作“可能干”，保留一个干而无雨和一个湿而有雨的世界，即得前提均被接受而结论未被接受的具体反例。仅由“存在无雨世界”本身不能推出该结论未被接受。 -/
theorem modal_tollens_fails :
    let rain := fun b : Bool => b = true
    let dry := fun b : Bool => b = false
    accept (indicative (fact rain) (impossibleAt dry)) unknown ∧
    accept (possibleAt (fact dry)) unknown ∧
    ¬allAt unknown (fun w => ¬rain w) := by
  have h := boston_china unknown (fun b => b = true) (fun b => b = false)
    ⟨true,trivial,rfl⟩ ⟨false,trivial,rfl⟩ (by intro w e; cases e; decide)
  exact ⟨h.2.2.2,fun _ _ => h.2.1,fun n => n true trivial rfl⟩

/-- §§10.5.6–7，书页271–277，时态与他人的信息 ︱ 即使评估者已经排除某地点，显式改用当事人原有信息仍可得到可能。能以补语解释realize的事实性与原句确实省略此算子是两个判断。 -/
theorem shifted_informant (info : W → W → Prop) (now p : W → Prop) (w : W)
    (their : might (info w) p) (mine : ¬might now p) :
    (∀ j, fak info (fact p) j w) ∧ ¬possibleAt (fact p) now w :=
  ⟨fun _ => their,mine⟩

/-- §10.6，书页277–279，式63 ︱ 让that从句指向内容，Joe相信可能下雨且这一内容为真就给出一个他相信的真内容。这个见证不要求相信可能等于留有余地，后者另加心理同一判断。 -/
theorem something_true (believes : Sentence W → Prop) (rain : W → Prop)
    (i : W → Prop) (w : W) (wet : might i rain) (b : believes (possibleAt (fact rain))) :
    ∃ φ, believes φ ∧ φ i w := ⟨_,b,wet⟩

/-- 第十一章开头、§§11.1–3，第 280–286 页。若同一策略在两处对估计值一取一舍，按评估处估计的判断随之改变，两估计值也必不同。策略已经对两值给出不同结果。仅有概率差异仍可能留下相同选择。 -/
theorem decisive_change (estimate : C → X) (policy : X → Prop) (a b : C)
    (yes : policy (estimate a)) (no : ¬policy (estimate b)) :
    varies (assessed (fun c => policy (estimate c))) ∧ estimate a ≠ estimate b :=
  ⟨⟨a,a,b,yes,no⟩,fun e => no (e ▸ yes)⟩

/-- 第十一章开头、§§11.1–3，第 280–286 页。两处对押这匹马给出相反判断，统一评估时没法一同准确。按知情处评估，押注人未撤的旧话满足撤回条件。用支持该选择来代表判断，未模拟跑马结果。各自在原处满足断言的真值条件可从两前提读出。 -/
theorem advice (backs : C → Prop) (bettor adviser : C)
    (first : backs bettor) (later : ¬backs adviser) :
    (∀ a, ¬(assessed backs bettor a ∧ ¬assessed backs adviser a)) ∧
    Retraction.Required (assessed backs) True bettor adviser :=
  ⟨(divergent_accuracy backs first later).1,trivial,later⟩

structure Deliberation (A : Type) where
  choice : A → Prop
  ranks : A → A → Prop
  needs : A → A → Prop

variable {A : Type}
def topChoice (d : Deliberation A) (x : A) :=
  d.choice x ∧ ∀ y, d.choice y → d.ranks y x → d.ranks x y
def duty (d : Deliberation A) (a : A) :=
  ∀ x, topChoice d x → d.needs x a

/-- §11.4，书页288–291，要求关系 ︱ 分离可选、排序和客观要求。只要行动要求传递，所有最优选择共同要求的行动会把义务传给其必要条件，后者未必可直接选择。注10说明Kolodny拒绝此原则。 -/
theorem inherited_duty (d : Deliberation A)
    (tr : ∀ x y z, d.needs x y → d.needs y z → d.needs x z)
    (x y : A) (h : duty d x) (r : d.needs x y) : duty d y :=
  fun z hz => tr z x y (h z hz) r

/-- §11.4，书页290–291，救人 ︱ 每项最优行动都要求救其中一人。若救甲和救乙各为最优且互不要求，便须救人却不必具体救甲或具体救乙。这里不把最优简化成全序上的单一首位。 -/
theorem rescue (d : Deliberation A) (x y one : A)
    (bestX : topChoice d x) (bestY : topChoice d y)
    (xy : ¬d.needs x y) (yx : ¬d.needs y x)
    (common : ∀ z, topChoice d z → d.needs z one) :
    duty d one ∧ ¬duty d x ∧ ¬duty d y :=
  ⟨common,fun h => yx (h y bestY),fun h => xy (h x bestX)⟩

/-- §11.4，书页290–291，边界检验 ︱ 若可选行动按自然数严格上升，无一极大，即使要求只是同一，原全称条款也会给出任意行动的义务。排除此结果要另有最优选择存在的条件，例如非空有限可选集配偏序。 -/
theorem empty_optima :
    let d : Deliberation Nat := ⟨fun _ => True, fun x y => y ≤ x, Eq⟩
    (∀ x, ¬topChoice d x) ∧ ∀ x, duty d x := by
  intro d
  have n : ∀ x, ¬topChoice d x :=
    fun x h => Nat.not_succ_le_self x (h.2 (x+1) trivial (Nat.le_succ x))
  exact ⟨n,fun _ x hx => (n x hx).elim⟩

def moveDuty (m : Move) : Sentence Bool := fun i _ => ought i m

/-- §§11.4–5，书页290–293，矿井模型 ︱ 把旧数值模型嵌入一般定义。三项都可选、要求关系为同一，排序只用保证人数。其极大项允许分数相同的不同选择并列，故数值比较按预序读，未要求反对称。 -/
theorem old_ranking_exact (i : Bool → Prop) (x : Move) :
    duty (⟨fun _ => True, betterEq i, Eq⟩ : Deliberation Move) x ↔ ought i x :=
  ⟨fun h y hy => h y ⟨trivial,fun z _ => hy z⟩,fun h y hy => h y (fun z => hy.2 z trivial)⟩

/-- §§10.5.5、11.5.1，书页270、291–294，式5–9 ︱ 调用第10章的极大子集条件句和旧miners定理。两条件句及地点析取都可接受，在原信息下两项具体义务的析取却不成立。“不必堵甲”按式9作外层否定，另有都不堵的积极义务。 -/
theorem miners_whole :
    accept (indicative (fact (fun b => b = true)) (moveDuty .a)) unknown ∧
    accept (indicative (fact (fun b => b = false)) (moveDuty .b)) unknown ∧
    accept (fact (fun b => b = true ∨ b = false)) unknown ∧
    accept (moveDuty .neither) unknown ∧
    ¬accept (fun i w => moveDuty .a i w ∨ moveDuty .b i w) unknown := by
  obtain ⟨ha,hb,hn,n⟩ := miners
  refine ⟨fun w _ => ?_,fun w _ => ?_,?_,fun _ _ => hn,fun h => n (h true trivial)⟩
  · exact (factual_update unknown (fun b => b = true) (moveDuty .a) w).mpr (fun _ _ => ha)
  · exact (factual_update unknown (fun b => b = false) (moveDuty .b) w).mpr (fun _ _ => hb)
  · intro w _
    cases w
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- §§11.5.2、10.5.5，书页294–296，事实与应信 ︱ 把完全支持p作为应信p的充分条件，则“若p就应信p”在每个索引都成立，接受p也保存至应信p。这个桥梁来自对适当排序的规范约束，单靠最优项的定义不能推出。 -/
theorem ought_conditional (p : W → Prop) (oughtBelieve : Sentence W)
    (bridge : ∀ j, allAt j p → accept oughtBelieve j) (i : W → Prop) :
    (∀ w, indicative (fact p) oughtBelieve i w) ∧
    (accept (fact p) i → accept oughtBelieve i) :=
  ⟨fun w => (factual_update i p oughtBelieve w).mpr
      (bridge _ (fun _ h => h.2)), bridge i⟩

/-- §11.5.2，书页296，式12–13、17 ︱ 取有雨和无雨两种情形尚开放，实际有雨。把完全支持具体化为应信条件。前件和条件句都真而后件假，故分离不保证逐点真值，尽管条件句仍保持接受。 -/
theorem rain_not_duty :
    let p := fun b : Bool => b = true
    let oughtBelieve : Sentence Bool := fun i _ => allAt i p
    p true ∧ indicative (fact p) oughtBelieve unknown true ∧ ¬oughtBelieve unknown true := by
  intro p ob
  exact ⟨rfl,(ought_conditional p ob (fun _ h _ _ => h) unknown).1 true,
    fun h => by cases h false trivial⟩

/-- §11.7，第 300–302 页，例 25–30、J2。阴性和患病各自可能，接受「若为阴性就不可能患病」，仍不接受报告非阴性。给定两个点，恰好一阴性一患病。这个最小表省去了阳性而健康等其他情形。 -/
theorem jane :
    let neg := fun b : Bool => b = true
    let sick := fun b : Bool => b = false
    might unknown neg ∧ might unknown sick ∧
    accept (indicative (fact neg) (impossibleAt sick)) unknown ∧
    ¬accept (fact (fun w => ¬neg w)) unknown :=
  ⟨⟨true,trivial,rfl⟩,⟨false,trivial,rfl⟩,modal_tollens_fails.1,modal_tollens_fails.2.2⟩

/-- §11.7，书页302–303，E与F ︱ 在原集合仍可能位于甲，不保证原集合上可能有堵甲的义务。前件所用的地点筛选与外层可能所用的信息集有别。 -/
theorem E_fails :
    might unknown (fun w => w = true) ∧
    accept (indicative (fact (fun w => w = true)) (moveDuty .a)) unknown ∧
    ¬might unknown (moveDuty .a unknown) := by
  refine ⟨⟨true,trivial,rfl⟩,miners_whole.1,?_⟩
  rintro ⟨_,_,h⟩
  exact miners.2.2.2 (.inl h)

/-- §11.7，书页303，F1–4 ︱ 对信息不敏感的地点前件与工具后件，原来的可能见证仍在交集中，故可以将工具判断带回。每处各应用一次就得到F4。 -/
theorem F_valid (i p q : W → Prop) (hp : might i p)
    (h : accept (indicative (fact p) (fact q)) i) : might i q := by
  obtain ⟨w,hw,pw⟩ := hp
  exact ⟨w,hw,(factual_update i p (fact q) w).mp (h w hw) w ⟨hw,pw⟩⟩

/-- §11.7，书页304，未来的可选行动 ︱ 以真表示救全体、假表示保住九人。固定真优于假的排序，仅改变是否可选择救全体。当前还不能选择时不承担救全体的义务，后来具备条件时会承担。这里用同一要求关系隔离可选集的贡献。 -/
theorem changing_capacity :
    let d := fun informed : Prop => (⟨fun b => b = false ∨ informed,
      fun x y => y = true → x = true, Eq⟩ : Deliberation Bool)
    ¬duty (d False) true ∧ duty (d True) true := by
  intro d
  constructor
  · intro h
    have hf : topChoice (d False) false := by
      refine ⟨.inl rfl,?_⟩
      intro y hy _ e
      cases hy with
      | inl v => exact v.symm.trans e
      | inr f => exact f.elim
    cases h false hf
  · exact fun _ h => h.2 true (.inr trivial) (fun _ => rfl) rfl

/-- §12.1，第 306–310 页，尤见第 307 页和 II(a)、II(b)。「两种结果都可能」在原处自评成立，后来无论得知哪一种结果，仍在案的断言都满足撤回条件。模拟了两种求值位置。第 309 页两条原则还含对日后将有何理由的预期，模型没给出心理或理性判断。 -/
theorem foreseen_retraction :
    let both : Claim (Bool → Prop) := fun _ i =>
      might i (fun b => b = true) ∧ might i (fun b => b = false)
    both unknown unknown ∧
    (∀ outcome : Bool, Retraction.Required both True unknown (fun w => w = outcome)) := by
  intro both
  refine ⟨⟨⟨true,trivial,rfl⟩,⟨false,trivial,rfl⟩⟩,?_⟩
  intro outcome
  refine ⟨trivial,?_⟩
  rintro ⟨⟨x,xe,xt⟩,⟨y,ye,yf⟩⟩
  cases ((xt.symm.trans xe).trans ye.symm).trans yf

def gaps (p r : W → Prop) := fun x => ¬p x ∧ ¬r x

/-- §§8.3、12.2，书页188–189、311–314，重新评估的充分信息 ︱ 固定事实与信念，对每一反情形记录是否尚未排除。现行标准给出知识恰当且仅当真且相信，且当前相关集避开所有未排除的反情形。只存旧的是非值缺少这一信息。 -/
theorem gaps_suffice (p : W → Prop) (w : W) (b : Prop) (r s : W → Prop) :
    knows p w b r s ↔ p w ∧ b ∧ ¬might s (gaps p r) := by
  constructor
  · exact fun h => ⟨h.1,h.2.1,fun ⟨x,sx,np,nr⟩ => nr (h.2.2 x sx np)⟩
  · rintro ⟨hp,hb,no⟩
    exact ⟨hp,hb,fun x sx np => Classical.byContradiction
      (fun nr => no ⟨x,sx,np,nr⟩)⟩

/-- §12.2，书页312–316，何种记录足以无损重评 ︱ 若待评记录原为真信念，且每个备选可被单独检验，两份记录能在所有标准下互换，恰当且仅当未排除的反情形逐一相同。故省去当时标准不等于只需记一个结论，另须保留区分能力或可重查证据。 -/
theorem exact_summary (p : W → Prop) (w : W) (hp : p w) (r r' : W → Prop) :
    (∀ s, knows p w True r s ↔ knows p w True r' s) ↔
    ∀ x, gaps p r x ↔ gaps p r' x := by
  constructor
  · intro same x
    have sing (ruled : W → Prop) :
        knows p w True ruled (fun v => v = x) ↔ ¬gaps p ruled x := by
      rw [gaps_suffice]
      exact ⟨fun h bad => h.2.2 ⟨x,rfl,bad⟩,
        fun good => ⟨hp,trivial,fun ⟨_,e,hv⟩ => good (e ▸ hv)⟩⟩
    have eqv := (sing r).symm.trans ((same _).trans (sing r'))
    exact ⟨fun h => Classical.byContradiction (fun n => eqv.mpr n h),
      fun h => Classical.byContradiction (fun n => eqv.mp n h)⟩
  · intro h s
    rw [gaps_suffice,gaps_suffice,show gaps p r = gaps p r' from funext (fun x => propext (h x))]

/-- §12.2，书页314，标准之间的推断 ︱ 对固定真命题p及任意排除能力，按第一标准知道总能推出按第二标准知道，恰当且仅当第二标准涉及的反情形都在第一标准中。若集合含有满足p的无关情形，对整个集合要求包含就过强。 -/
theorem transfer_exact (p : W → Prop) (w : W) (hp : p w) (s t : W → Prop) :
    (∀ r, knows p w True r s → knows p w True r t) ↔ ∀ v, t v → ¬p v → s v := by
  constructor
  · intro h
    exact (h s ⟨hp,trivial,fun _ hs _ => hs⟩).2.2
  · intro h _ k
    exact ⟨hp,trivial,fun v hv nv => k.2.2 v (h v hv nv) nv⟩

/-- §12.2，书页313–315，删除与恢复 ︱ 当前高标准下删去所有未过关者，会将一位仅在宽标准下过关者和一位从未过关者都记成空白。标准回落时只看保留名单无法恢复差别。可以重查原证据时，反例不排除节省存储。 -/
theorem lost_on_deletion :
    let p := fun b : Bool => b = true
    let weak := fun b : Bool => b = true
    let strong := fun _ : Bool => True
    let kept := fun b : Prop => knows p true b (fun _ => False) strong
    let recovered := fun b : Prop => knows p true b (fun _ => False) weak
    ¬∃ f : Prop → Prop, ∀ b, f (kept b) ↔ recovered b := by
  intro p weak strong kept recovered
  have no (b : Prop) : ¬kept b := fun h => h.2.2 false trivial (by decide)
  have e : kept True = kept False := propext ⟨fun h => (no _ h).elim,fun h => (no _ h).elim⟩
  rintro ⟨f,h⟩
  have yes := (h True).mpr ⟨rfl,trivial,fun _ x n => n x⟩
  rw [e] at yes
  exact ((h False).mp yes).2.1

/-- §12.3，书页317–319，两条路径 ︱ 上行路径保留当前使用的断言判断，改用现时标准复查过去。下行路径把固定标准改成当前标准，同时保留旧话新话一体评说。两种不同起点允许同一终点，故仅凭终点不能恢复起源。原书两则故事均为可能解释。 -/
theorem origin_not_determined :
    let likes := fun b : Bool => b = true
    let contextual := personal likes
    let fixed : Claim Bool := fun _ _ => True
    let target := assessed likes
    contextual ≠ fixed ∧
    (∀ u, contextual u u ↔ target u u) ∧
    (∀ u v a, (fixed u a ↔ fixed v a) ∧ (target u a ↔ target v a)) := by
  intro likes contextual fixed target
  refine ⟨?_,fun _ => Iff.rfl,fun _ _ _ => ⟨Iff.rfl,Iff.rfl⟩⟩
  intro h
  have n : ¬ contextual false false := by change ¬ false = true; decide
  rw [h] at n
  exact n trivial

end PhilosophyLean.Assessment.Applications

namespace PhilosophyLean.Assessment.TasteCases

variable {C W T F G X : Type}

/-! §§6.6–6.8. We test simultaneous satisfiability of the two claims.
This does not define the stronger primitive relation on p. 126. -/

/-- A local supposition of agreement rules out adopting Yum's report while
keeping Yuk's. The full range of personal reports supplies a countermodel
once that supposition is dropped. -/
theorem sharedSupposition {u v : C} (d : u ≠ v) :
    (¬ ∃ L : C → Prop, (L u ↔ L v) ∧ L u ∧ ¬L v) ∧
    (∃ L : C → Prop, L u ∧ ¬L v) := by
  refine ⟨?_, fun c => c = u, rfl, Ne.symm d⟩
  rintro ⟨_, h, a, b⟩
  exact b (h.mp a)

/-- One intension, two rules for selecting the circumstances that matter.
The second conjunct is the projection to the use standard, the third
uses a common assessor. The final conjunct gives two diagonal tests. -/
theorem sharedContent (L : C → Prop) {u v : C} (y : L u) (n : ¬L v) :
    (¬ ∃ g, L g ∧ ¬L g) ∧
    (∀ a, personal L u a ∧ ¬personal L v a) ∧
    (¬ ∃ a, assessed L u a ∧ ¬assessed L v a) ∧
    (assessed L u u ∧ ¬assessed L v v) := by
  have h := divergent_accuracy L y n
  exact ⟨fun ⟨_, p, q⟩ => q p, fun _ => ⟨y,n⟩,
    fun ⟨a,k⟩ => h.1 a k,h.2⟩

/-- pp. 132–135. With unchanged subject matter, changing sides in
the dispute triggers a withdrawal under the relativist table alone.
An adverse assessment by somebody else leaves the speaker's rule intact. -/
theorem standing (L : C → Prop) {u v : C} (y : L u) (n : ¬L v) :
    (∀ a, Retraction.Required (assessed L) True u a ↔ ¬L a) ∧
    ¬Retraction.Required (assessed L) True u u ∧
    Retraction.Required (assessed L) True u v ∧
    ¬Retraction.Required (personal L) True u v := by
  have h := Retraction.diagonal_agreement_off_diagonal_retraction L y n
  exact ⟨fun _ => ⟨fun k => k.2,fun k => ⟨trivial,k⟩⟩,
    fun k => k.2 y,h.2.2⟩

/-- §6.8. For invariant tables moving each assessment back to its own
use loses no joint-accuracy witness and creates none. -/
theorem invarianceTest (p q : Claim C) (u v : C)
    (hp : fixedExtension p) (hq : fixedExtension q) :
    (∃ a, p u a ∧ q v a) ↔ p u u ∧ q v v := by
  constructor
  · rintro ⟨a,x,y⟩
    exact ⟨(hp u a).mpr x,(hq v a).mpr y⟩
  · exact fun h => ⟨u,h.1,(hq v u).mp h.2⟩

/-! §§7.1–7.2. Restrict the object language to one named food,
one bound recipient and one cookie. No claim about first-hand access. -/

def verdict (flavor : C → F) (taste : C → G) (likes : G → F → Prop) :
    Claim C := fun u a => likes (taste a) (flavor u)

/-- Failure of a single taste to settle both pairings requires distinguishing
the foods in context, or the flavors used as arguments. -/
theorem pairing (likes : G → F → Prop) {g : G} {dessert steak : F}
    (d : likes g dessert) (s : ¬likes g steak) :
    dessert ≠ steak := fun h => s (h ▸ d)

/-- The old plate and the later plate can now be evaluated differently
without withdrawing the noon assertion. Equality of standards is sufficient,
but agreement on that one flavor is all the positive case needs. -/
theorem pasta (f : C → F) (g : C → G) (L : G → F → Prop)
    {u a : C} (old : L (g u) (f u)) (same : g u = g a)
    (stale : ¬L (g a) (f a)) :
    verdict f g L u a ∧ ¬verdict f g L a a ∧
    ¬Retraction.Required (verdict f g L) True u a := by
  have ok : L (g a) (f u) := same ▸ old
  exact ⟨ok, stale, fun h => h.2 ok⟩

/-- For a common flavor judged positively at u and negatively at v, the two verdicts cannot both be accurate under one standard.
Reassessing the standing denial from v by the favorable standard at u triggers retraction, as when Yuk comes to like that flavor. -/
theorem sameFlavor (f : C → F) (g : C → G) (L : G → F → Prop)
    {u v : C} (eq : f u = f v) (y : L (g u) (f u)) (n : ¬L (g v) (f v)) :
    (∀ a, ¬(verdict f g L u a ∧ ¬verdict f g L v a)) ∧
    Retraction.Required (fun b a => ¬verdict f g L b a) True v u := by
  have k : L (g u) (f v) := eq ▸ y
  have h := divergent_accuracy (fun a => L (g a) (f v)) k n
  refine ⟨?_,trivial,fun neg => neg k⟩
  intro a pair
  exact h.1 a ⟨show L (g a) (f v) from eq ▸ (show L (g a) (f u) from pair.1),pair.2⟩

/-- §§7.2.1–7.2.4. Assignments are universal in the postsemantic clause.
If a fixed assignment represents all assignments the clause commutes
with negation. No evaluation of open formulas is silently identified with
truth at a pair of contexts. -/
def close (world : C → W) (time : C → T) (taste : C → G)
    (p : W → T → G → X → Prop) : Claim C :=
  fun u a => ∀ x, p (world u) (time u) (taste a) x

theorem closedNegation (w : C → W) (t : C → T) (g : C → G)
    (p : W → T → G → X → Prop) (x₀ : X)
    (closed : ∀ i j r x, p i j r x ↔ p i j r x₀) (u a : C) :
    close w t g (fun i j r x => ¬p i j r x) u a ↔ ¬close w t g p u a := by
  exact ⟨fun h k => h x₀ (k x₀),
    fun h x b => h (fun y => (closed _ _ _ y).mpr ((closed _ _ _ x).mp b))⟩

theorem openFailure :
    (¬∀ x : Bool, x = true) ∧ ¬(∀ x : Bool, ¬ x = true) :=
  ⟨fun k => Bool.false_ne_true (k false),fun h => h true rfl⟩

/-- Explicit 'to me' and the bare predicate agree on the diagonal.
Implicitly fixing a dog as judge can change the proposition even there. -/
theorem judge (L : C → Prop) {me dog : C} (y : L me) (n : ¬L dog) :
    (∀ c, assessed L c c ↔ personal L c c) ∧
    ¬absolute (personal L) (assessed L) ∧
    (assessed L me me ∧ ¬personal L dog me) ∧
    (fun a => assessed L me a) ≠ (fun a => personal L dog a) := by
  refine ⟨fun _ => Iff.rfl,(tasty_to_me L y n).2,⟨y,n⟩,?_⟩
  intro e
  exact n ((congrFun e me).mp y)

/-- §§7.2.7–8. A binary belief relation can distinguish the two readings
of the complement, even without a third argument for a standpoint. -/
theorem twoContents (L : C → Prop) {me dog : C} (y : L me) (n : ¬L dog) :
    ∃ B : C → (C → Prop) → Prop, B me (personal L dog) ∧ ¬ B me (assessed L me) :=
  ⟨fun _ p => p = personal L dog,rfl,(judge L y n).2.2.2⟩

/-- The author's sensitivity condition is deliberately vague. Here we test
positive tracking across a designated range of cases. -/
theorem tracking (john speaker : X → Prop) :
    (∀ x, john x → speaker x) ↔ ¬∃ x, john x ∧ ¬speaker x := by
  constructor
  · exact fun h ⟨x,a,b⟩ => b (h x a)
  · intro h x j
    exact Classical.byContradiction (fun n => h ⟨x,j,n⟩)

theorem trueButUntracked :
    ∃ john speaker : Bool → Prop, john true ∧ speaker true ∧
      ¬(∀ x, john x → speaker x) :=
  ⟨fun _ => True,fun x => x = true,trivial,rfl,fun h => Bool.false_ne_true (h false trivial)⟩

/-- pp. 160–162. A person and a cookie are represented by cohort and
color respectively. More than one token of one color is immaterial. -/
def ration (gets : Bool → Bool → Prop) (standard : Bool → Bool) :=
  ∀ x, ∃ y, gets x y ∧ y = standard x

theorem cookies :
    ration (fun x y => x = y) id ∧
    (∀ g, ¬ration (fun x y => x = y) (fun _ => g)) ∧
    ration (fun _ _ => True) (fun _ => true) ∧
    ¬(∀ x y : Bool, (fun _ _ : Bool => True) x y → y = true) := by
  refine ⟨fun x => ⟨x,rfl,rfl⟩,?_,fun _ => ⟨true,trivial,rfl⟩,
    fun h => Bool.false_ne_true (h true false trivial)⟩
  intro g k
  obtain ⟨y,h,e⟩ := k false
  obtain ⟨z,l,f⟩ := k true
  exact Bool.false_ne_true ((h.trans e).trans (l.trans f).symm)

/-- §§7.2.10–11. A shifted time (or the selected closest world) can
replace the food's coordinate independently of the standard. -/
theorem shifted (f : C → F) (g : C → G) (L : G → F → Prop)
    {there here : C} (same : f there = f here)
    (thenYes : L (g there) (f there)) (nowNo : ¬L (g here) (f here)) :
    (∀ a, verdict f g L there a ↔ verdict f g L here a) ∧
    verdict f g L there there ∧ ¬verdict f g L there here ∧
    Retraction.Required (verdict f g L) True there here := by
  have n : ¬ L (g here) (f there) := fun h => nowNo (same ▸ h)
  exact ⟨fun a => iff_of_eq (congrArg (L (g a)) same),thenYes,n,trivial,n⟩

/-- A live judge is forced only when the shifted circumstance itself must
supply a liking. The assessor can instead bring a standard to that case. -/
theorem uninhabited (live likes : C → X → Prop)
    (needsLife : ∀ i x, likes i x → live i x) (f : C → F) (g : C → G)
    (L : G → F → Prop) {there here : C}
    (none : ¬∃ x, live there x) (unchanged : f there = f here)
    (nowYes : L (g here) (f here)) :
    (¬∃ x, likes there x) ∧ verdict f g L there here :=
  ⟨fun ⟨x,h⟩ => none ⟨x,needsLife there x h⟩,
    show L (g here) (f there) from unchanged.symm ▸ nowYes⟩

/-- §7.3.2. A set of hyperstates is recoverable from its compatibility
profile *if* singleton probes are allowed. -/
def compatible (p q : X → Prop) := ∃ x, p x ∧ q x

theorem recover (p q : X → Prop) :
    (∀ r, compatible p r ↔ compatible q r) ↔ (∀ x, p x ↔ q x) := by
  constructor
  · intro h x
    constructor
    · intro a
      obtain ⟨y,b,e⟩ := (h (fun z => z = x)).mp ⟨x,a,rfl⟩
      exact e ▸ b
    · intro b
      obtain ⟨y,a,e⟩ := (h (fun z => z = x)).mpr ⟨x,b,rfl⟩
      exact e ▸ a
  · intro h r
    exact ⟨fun ⟨x,a,b⟩ => ⟨x,(h x).mp a,b⟩,fun ⟨x,a,b⟩ => ⟨x,(h x).mpr a,b⟩⟩

/-- Limiting probes to pure factual or pure taste claims loses correlations.
The diagonals agree on compatibility with every such probe but are disjoint. -/
def equalPair (z : Bool × Bool) := z.1 = z.2
def unequalPair (z : Bool × Bool) := z.1 ≠ z.2

theorem pureTests :
    ¬compatible equalPair unequalPair ∧
    (∀ r : Bool → Prop, compatible equalPair (fun z => r z.1) ↔
      compatible unequalPair (fun z => r z.1)) ∧
    (∀ r : Bool → Prop, compatible equalPair (fun z => r z.2) ↔
      compatible unequalPair (fun z => r z.2)) := by
  have ne : ∀ b : Bool, b ≠ !b := by decide
  exact ⟨fun ⟨_,h,k⟩ => k h,
    fun _ => ⟨fun ⟨z,_,h⟩ => ⟨(z.1,!z.1),ne _,h⟩,
      fun ⟨z,_,h⟩ => ⟨(z.1,z.1),rfl,h⟩⟩,
    fun _ => ⟨fun ⟨z,_,h⟩ => ⟨(!z.2,z.2),Ne.symm (ne _),h⟩,
      fun ⟨z,_,h⟩ => ⟨(z.2,z.2),rfl,h⟩⟩⟩

/-- §7.3.4. Liking and not liking are incompatible at a point. Two opposite use-based verdicts can both succeed, while the
later unfavorable standard triggers withdrawal of a standing affirmative verdict only under assessment-based evaluation. Alex’s case is treated separately. -/
theorem disagreementGap (L : C → Prop) {u v : C} (y : L u) (n : ¬L v) :
    ¬compatible L (fun a => ¬L a) ∧
    (∀ a, personal L u a ∧ ¬personal L v a) ∧
    Retraction.Required (assessed L) True u v ∧
    ¬Retraction.Required (personal L) True u v := by
  have h := sharedContent L y n
  exact ⟨h.1,h.2.1,(standing L y n).2.2⟩

/-- Chapter 8 introduction. Deduction preserves the alternatives condition
if the relevant cases and the means of ruling them out stay fixed. Believing
the consequence is supplied by taking the deductive step. -/
theorem closure {p q : W → Prop} {w : W} {b : Prop}
    {ruled relevant : W → Prop}
    (h : knows p w b ruled relevant) (imp : ∀ x, p x → q x) :
    knows q w True ruled relevant :=
  ⟨imp _ h.1,trivial,fun x r nq => h.2.2 x r (fun px => nq (imp x px))⟩

/-- Four cases: genuine bills, spent, stolen, counterfeit. A, B and C add
alternatives, while checking pockets changes the evidence, not the facts. -/
inductive Pocket where | genuine | spent | stolen | counterfeit
open Pocket

def money (w : Pocket) := w = genuine
def beforeCheck (w : Pocket) := w = spent
def afterCheck (w : Pocket) := beforeCheck w ∨ w = stolen

theorem pockets :
    knows money genuine True beforeCheck beforeCheck ∧
    ¬knows (fun w => w ≠ stolen) genuine True beforeCheck afterCheck ∧
    knows money genuine True afterCheck afterCheck ∧
    ¬knows money genuine True afterCheck (fun _ => True) := by
  have k : knows money genuine True afterCheck afterCheck :=
    ⟨rfl,trivial,fun _ r _ => r⟩
  have h := new_alternative (high := fun _ => True) k
    ⟨counterfeit,trivial,(by intro e; cases e),(by rintro (e|e) <;> cases e)⟩
  refine ⟨⟨rfl,trivial,fun _ r _ => r⟩,?_,k,h.2⟩
  intro other
  have e := other.2.2 stolen (.inr rfl) (fun n => n rfl)
  cases e

end PhilosophyLean.Assessment.TasteCases



namespace PhilosophyLean.Assessment.KnowledgeClaims

open TasteCases TruthNorms
open TasteCases.Pocket

variable {W C D : Type}

/-! §§8.1–8.3. The report concerns a fixed subject. An alternative in W
can be a world/time pair. A standard is a predicate on alternatives. -/

/-- p. 179. A misleading suggestion can block an otherwise truthful
assertion. Under the reflexive rule this gives no license for denial. -/
theorem restraint (p : Claim C) (risk : C → Prop) (c : C)
    (yes : p c c) (misleading : risk c) :
    ¬(reflexivePermission p c ∧ ¬risk c) ∧
    ¬reflexivePermission (fun u a => ¬p u a) c :=
  ⟨fun k => k.2 misleading, fun k => k yes⟩

/-- pp. 181–182 n. 5. Positive and negative verdicts under the proposed
two-setting rule. Both can fail even in a completely bivalent model
at each setting. -/
def positive (k : C → Prop) (lo hi : C) := k lo ∧ k hi
def negative (k : C → Prop) (lo hi : C) := ¬k lo ∧ ¬k hi

theorem splitDecision (k : C → Prop) {lo hi : C} (y : k lo) (n : ¬k hi) :
    ¬positive k lo hi ∧ ¬negative k lo hi ∧
    (∀ a, personal k lo a ∧ ¬personal k hi a) ∧
    (¬∃ a, assessed k lo a ∧ ¬assessed k hi a) := by
  have h := sharedContent k y n
  exact ⟨fun p => n p.2,fun q => q.1 y,h.2.1,h.2.2.1⟩

/-- p. 183. Treat standard selection as the only difference for an
ordinary complement, holding fixed the evidence of the person described.
The first input records the subject's situation, then use and assessment. -/
def subjectRule (k : C → Prop) (subject : C) : Claim C := fun _ _ => k subject
def useRule (k : C → Prop) (_subject : C) : Claim C := personal k
def assessorRule (k : C → Prop) (_subject : C) : Claim C := assessed k

theorem firstPerson (k : C → Prop) :
    (∀ c, (subjectRule k c c c ↔ useRule k c c c) ∧
          (useRule k c c c ↔ assessorRule k c c c)) ∧
    ((∀ s u, subjectRule k s u u ↔ useRule k s u u) ↔
      ∀ x y, k x ↔ k y) := by
  exact ⟨fun _ => ⟨Iff.rfl,Iff.rfl⟩,Iff.rfl⟩

/-- The low range includes the actual possibility. The earlier pocket
model represented only the counterpossibilities explicitly. -/
def stakes (high : Bool) (x : Pocket) := x ≠ counterfeit ∨ high = true

def fred (high : Bool) := knows money genuine True afterCheck (stakes high)

theorem fredTable : fred false ∧ ¬fred true := by
  have old := pockets.2.2
  constructor
  · refine ⟨old.1.1,old.1.2.1,?_⟩
    intro x relevant falseAt
    cases x with
    | genuine => exact (falseAt rfl).elim
    | spent => exact old.1.2.2 _ (.inl rfl) falseAt
    | stolen => exact old.1.2.2 _ (.inr rfl) falseAt
    | counterfeit => exact (relevant.elim (fun n => n rfl) Bool.false_ne_true).elim
  · intro k
    exact old.2 (stricter_standard (low := fun _ => True) (fun _ _ => .inr rfl) k).2

/-- pp. 183–184. Swap the stakes but not the evidence.
DeRose's accommodation is a third, independently chosen setting. -/
theorem fredCrossings :
    (subjectRule fred false true true ∧ ¬useRule fred false true true) ∧
    (¬subjectRule fred true false false ∧ useRule fred true false false) ∧
    (¬subjectRule fred true true true ∧ ¬useRule fred true true true) :=
  ⟨⟨fredTable.1,fredTable.2⟩,⟨fredTable.2,fredTable.1⟩,⟨fredTable.2,fredTable.2⟩⟩

/-- pp. 184–186. The observer's test can replace the subject's test to
handle the coffee shop case, but this replacement also reverses the
judgment in the tax-payment case. -/
theorem substitutionCost :
    ¬∃ response : Bool → Bool → Prop,
      (∀ s u, response s u ↔ subjectRule fred u u u) ∧
      ¬response false true ∧ ¬response true false := by
  rintro ⟨_,h,_,k⟩
  exact k ((h true false).mpr fredTable.1)

/-- p. 185, (4)–(7). Unlike changing whose evidence we inspect, a shift
of practical situation alone suffices for SSI. This does not assert that
a shift of time must leave all epistemic facts unchanged. -/
theorem embedding (k : C → Prop) {lo hi : C} (y : k lo) (n : ¬k hi) :
    (∀ u a, subjectRule k lo u a ∧ ¬subjectRule k hi u a) ∧
    (∀ u a, useRule k lo u a ↔ useRule k hi u a) ∧
    (∀ u a, assessorRule k lo u a ↔ assessorRule k hi u a) :=
  ⟨fun _ _ => ⟨y,n⟩,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

/-- p. 188 n. 10. A point at one and a point at two may belong to
the very same world. Ruling out the first need not rule out the world. -/
theorem locationInTime :
    ∃ excluded : Unit × Bool → Prop,
      knows (fun x => x.2 = true) ((),true) True excluded (fun _ => True) ∧
      ¬(∀ t, excluded ((),t)) ∧
      ¬knows (fun x : Unit × Bool => x.2 = true) ((),true) True
        (fun _ => False) (fun _ => True) := by
  refine ⟨fun x => x.2 ≠ true,⟨rfl,trivial,fun _ _ h => h⟩,
    fun h => h true rfl,?_⟩
  intro k
  exact k.2.2 ((),false) trivial Bool.false_ne_true

/-- pp. 188–189. The same standard is used to evaluate the complement
at the actual point and at each candidate alternative. The ability to
exclude a point depends on the subject's actual situation, not on s. -/
def atIndex (p : (W → Prop) → W → Prop) (bel : W → (W → Prop) → Prop)
    (exclude : W → W → Prop) (actual : W) (s : W → Prop) :=
  knows (p s) actual (bel actual s) (exclude actual) s

def report (p : (W → Prop) → W → Prop) (bel : W → (W → Prop) → Prop)
    (exclude : W → W → Prop) (whereAt : C → W) (rangeAt : C → W → Prop) : Claim C :=
  fun u a => atIndex p bel exclude (whereAt u) (rangeAt a)

/-- Reuse the all-assignment clause of ch. 7 for a closed knowledge
attribution. The time is now packed into W and the separate slot is Unit. -/
theorem closedReport (p : (W → Prop) → W → Prop) (bel : W → (W → Prop) → Prop)
    (exclude : W → W → Prop) (point : C → W) (rangeAt : C → W → Prop)
    (d : D) (u a : C) :
    close point (fun _ => ()) rangeAt
        (fun x _ s (_ : D) => atIndex p bel exclude x s) u a ↔
    report p bel exclude point rangeAt u a :=
  ⟨fun h => h d, fun h _ => h⟩

/-- With p fixed under a chosen standard, deduction preserves the
alternatives clause. This result permits standard-dependent complements,
provided entailment holds at that standard. -/
theorem indexedClosure (p q : (W → Prop) → W → Prop)
    (bel : W → (W → Prop) → Prop) (ex : W → W → Prop) (x : W) (s : W → Prop)
    (h : atIndex p bel ex x s) (step : ∀ y, p s y → q s y) :
    atIndex q (fun _ _ => True) ex x s :=
  closure h step

/-- Keeping s fixed over a shift of time or world still leaves three
potential sources of change: the fact, the belief, and the exclusions
needed on false alternatives. Agreement elsewhere is unnecessary. -/
theorem fixedStandard (p : (W → Prop) → W → Prop)
    (bel : W → (W → Prop) → Prop) (ex : W → W → Prop) (x y : W) (s : W → Prop)
    (fact : p s x ↔ p s y) (belief : bel x s ↔ bel y s)
    (ev : ∀ z, s z → ¬p s z → (ex x z ↔ ex y z)) :
    atIndex p bel ex x s ↔ atIndex p bel ex y s := by
  exact ⟨fun h => ⟨fact.mp h.1,belief.mp h.2.1,
       fun z r n => (ev z r n).mp (h.2.2 z r n)⟩,
    fun h => ⟨fact.mpr h.1,belief.mpr h.2.1,
       fun z r n => (ev z r n).mpr (h.2.2 z r n)⟩⟩

/-- Counterexample to reading rigidity of s as rigidity of knowledge.
The pocket check changes evidence while holding s constant. -/
theorem evidenceShift :
    ¬knows money genuine True beforeCheck afterCheck ∧
      knows money genuine True afterCheck afterCheck := by
  refine ⟨?_,pockets.2.2.1⟩
  intro h
  apply pockets.2.1
  apply closure h
  rintro _ rfl e
  cases e

/-- Exact converse to the earlier sufficient test new_alternative.
For a fixed complement, belief and evidence, even incomparable standards
admit this characterization. -/
theorem exactLoss {p : W → Prop} {actual : W} {b : Prop}
    {ruled old later : W → Prop} (k : knows p actual b ruled old) :
    ¬knows p actual b ruled later ↔
      ∃ z, later z ∧ ¬old z ∧ ¬p z ∧ ¬ruled z := by
  constructor
  · intro lost
    apply Classical.byContradiction
    intro none
    apply lost
    refine ⟨k.1,k.2.1,?_⟩
    intro z r n
    exact Classical.byContradiction (fun missing =>
      none ⟨z,r,fun o => missing (k.2.2 z o n),n,missing⟩)
  · rintro ⟨z,r,_,n,e⟩
    exact (new_alternative (high := later) k ⟨z,r,n,e⟩).2

/-- An extra relevant possibility can leave the result unchanged when
already ruled out. A strict enlargement alone is not the test. -/
theorem harmlessAddition :
    (∃ z, afterCheck z ∧ ¬beforeCheck z) ∧
    knows money genuine True afterCheck beforeCheck ∧
    knows money genuine True afterCheck afterCheck := by
  have k := pockets.2.2.1
  exact ⟨⟨stolen,.inr rfl,by intro e; cases e⟩,
    (stricter_standard (low := beforeCheck) (fun _ z => .inl z) k).2,k⟩

/-- p. 189. With an embedded denial of knowledge the old monotonicity
argument no longer applies. A second person is stipulated to believe that
Fred does not know. The high standard makes Fred's ignorance true at
every relevant point. This is not a principle of introspection. -/
def ignorant (s : Pocket → Prop) (x : Pocket) :=
  ¬atIndex (fun _ => money) (fun _ _ => True) (fun _ => afterCheck) x s

theorem nestedReversal :
    (∀ z, stakes false z → stakes true z) ∧
    (∃ z, stakes true z ∧ ¬stakes false z) ∧
    ¬atIndex ignorant (fun _ _ => True) (fun _ _ => False) genuine (stakes false) ∧
    atIndex ignorant (fun _ _ => True) (fun _ _ => False) genuine (stakes true) := by
  have all : ∀ x, ignorant (stakes true) x := by
    intro x h
    have eq : x = genuine := h.1
    cases eq
    exact fredTable.2 h
  exact ⟨fun _ _ => .inr rfl,
    ⟨counterfeit,.inr rfl,fun h => h.elim (fun e => e rfl) Bool.false_ne_true⟩,
    fun k => k.1 fredTable.1,all _,trivial,fun z _ n => (n (all z)).elim⟩

/-- §§8.1–8.3. A low-standard assertion and a later high-standard denial
may both meet the reflexive norm. The new standard forces withdrawal
of a still standing original, unlike its use-based projection. -/
theorem fredRetraction :
    (∀ c, reflexivePermission (reflexiveProjection (assessed fred)) c ↔
          reflexivePermission (assessed fred) c) ∧
    (¬positive fred false true ∧ ¬negative fred false true) ∧
    (¬∃ a, assessed fred false a ∧ ¬assessed fred true a) ∧
    Retraction.Required (assessed fred) True false true ∧
    ¬Retraction.Required (reflexiveProjection (assessed fred)) True false true := by
  have split := splitDecision fred fredTable.1 fredTable.2
  have k := standing fred fredTable.1 fredTable.2
  exact ⟨(reflexiveRuleCannotDistinguish _).1,⟨split.1,split.2.1⟩,split.2.2.2,k.2.2⟩

/-- p. 190. Replacing assessment with use in the initialization of s
produces the projection, for arbitrary fixed contents. -/
theorem useProjection (p : (W → Prop) → W → Prop) (bel : W → (W → Prop) → Prop)
    (ex : W → W → Prop) (point : C → W) (rangeAt : C → W → Prop) :
    (∀ u a, reflexiveProjection (report p bel ex point rangeAt) u a ↔
      atIndex p bel ex (point u) (rangeAt u)) ∧
    fixedExtension (reflexiveProjection (report p bel ex point rangeAt)) :=
  ⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

/-- A supplementary identification test. We vary the proposition in
separate trials with its belief requirement supplied. An alternative
that is already excluded, or is the actual point, is invisible to
this entire family of knowledge-ascription tests. -/
def residual (actual : W) (excluded s : W → Prop) (z : W) :=
  s z ∧ ¬excluded z ∧ z ≠ actual

theorem probe (actual z : W) (excluded s : W → Prop) (different : z ≠ actual) :
    ¬knows (fun x => x ≠ z) actual True excluded s ↔ residual actual excluded s z := by
  have base : knows (fun x => x ≠ z) actual True excluded (fun _ => False) :=
    ⟨Ne.symm different,trivial,fun _ h => h.elim⟩
  rw [exactLoss base]
  constructor
  · rintro ⟨x,r,_,n,e⟩
    have eq : x = z := Classical.byContradiction n
    cases eq
    exact ⟨r,e,different⟩
  · exact fun h => ⟨z,h.1,fun k => k,fun k => k rfl,h.2.1⟩

theorem recoverRange (actual : W) (excluded s t : W → Prop) :
    (∀ p, knows p actual True excluded s ↔ knows p actual True excluded t) ↔
    ∀ z, residual actual excluded s z ↔ residual actual excluded t z := by
  constructor
  · intro h z
    by_cases e : z = actual
    · exact ⟨fun k => (k.2.2 e).elim,fun k => (k.2.2 e).elim⟩
    · exact (probe actual z excluded s e).symm.trans
        ((not_congr (h (fun x => x ≠ z))).trans (probe actual z excluded t e))
  · intro h p
    constructor
    · intro k
      apply Classical.byContradiction
      intro loss
      obtain ⟨z,r,n,f,u⟩ := (exactLoss k).mp loss
      exact n ((h z).mpr ⟨r,u,fun e => f (e.symm ▸ k.1)⟩).1
    · intro k
      apply Classical.byContradiction
      intro loss
      obtain ⟨z,r,n,f,u⟩ := (exactLoss k).mp loss
      exact n ((h z).mp ⟨r,u,fun e => f (e.symm ▸ k.1)⟩).1

/-- General form of loss. If the complement itself shifts, some
previously relevant unexcluded point can newly falsify it. -/
theorem indexedLoss (p : (W → Prop) → W → Prop) (bel : W → (W → Prop) → Prop)
    (ex : W → W → Prop) (x : W) (s t : W → Prop)
    (k : atIndex p bel ex x s) :
    ¬atIndex p bel ex x t ↔
      ¬p t x ∨ ¬bel x t ∨
      ∃ z, t z ∧ ¬p t z ∧ ¬ex x z ∧ (¬s z ∨ p s z) := by
  constructor
  · intro loss
    by_cases truth : p t x
    · by_cases b : bel x t
      · right
        right
        apply Classical.byContradiction
        intro none
        apply loss
        refine ⟨truth,b,?_⟩
        intro z r n
        apply Classical.byContradiction
        intro u
        apply none
        refine ⟨z,r,n,u,?_⟩
        by_cases old : s z
        · exact .inr (Classical.byContradiction (fun f => u (k.2.2 z old f)))
        · exact .inl old
      · exact .inr (.inl b)
    · exact .inl truth
  · rintro (f|b|⟨z,r,n,u,_⟩) h
    · exact f h.1
    · exact b h.2.1
    · exact u (h.2.2 z r n)

end PhilosophyLean.Assessment.KnowledgeClaims
