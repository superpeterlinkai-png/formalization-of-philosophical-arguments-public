import PhilosophyLean.RelativityBooks

/-!
# 维勒曼的交往条件与韦瑟森的决策表

见 ../Inquiry.md。前半分别续检地点、行动图式、逐层信心。
后半沿用 Given 和 RCQ，把每道题的条件答复限定为在该题原表上加条件。
-/
namespace Recheck.Inquiry

namespace Scope

open PhilosophyLean.Velleman.AristotleInBali

/-- III.2, pp. 37–40. The local force of an imperative is independent of
the place from which one reports the language spoken in Quintopino. -/
theorem speakingThere {P L : Type} (speech : P → L → Prop) (podunk quintopino : P)
    (spanish : L) (away : podunk ≠ quintopino) (speaks : speech quintopino spanish)
    (fact : P → P → L → Prop)
    (report : ∀ x y l, fact x y l ↔ speech y l)
    (force : P → P → L → Prop)
    (onlyThere : ∀ x, force x quintopino spanish → x = quintopino)
    (goal : Prop) (need : ∀ l, goal → speech quintopino l → force quintopino quintopino l) :
    fact podunk quintopino spanish ∧ ¬ force podunk quintopino spanish ∧
      (goal → force quintopino quintopino spanish) := by
  refine ⟨(report _ _ _).mpr speaks, fun h => away (onlyThere _ h), ?_⟩
  exact languageOfInterlocutors P L speech quintopino quintopino spanish goal
    (force quintopino quintopino) speaks rfl need

end Scope

namespace Uptake

open PhilosophyLean.Velleman
open PhilosophyLean.Velleman.AristotleInBali
open PhilosophyLean.Velleman.Doables

/-- 第 49、69 页。只看实际采用的表现。
    行动者按预期能读出自己的用意，实际解读者也如其所料，
    因此，相同朝向的两种目光还要借其余线索来认。 -/
theorem direction {A S W : Type} (s t : Schema A S) (line : S → W)
    (makesSense : Coordinated s)
    (forecast : ∀ a, s.interpret (s.perform a) = t.interpret (s.perform a))
    (a b : A) (apart : a ≠ b) (same : line (s.perform a) = line (s.perform b)) :
    (∀ x, t.interpret (s.perform x) = x) ∧
      ¬ ∃ read : W → A, ∀ x, read (line (s.perform x)) = t.interpret (s.perform x) := by
  have uptake := (anticipated_uptake s t.interpret forecast).mp makesSense
  exact ⟨uptake, gaze_needs_context s t line uptake a b apart same⟩

/-- 第 69 页。发觉对方把目光当成盯视的那一刻，
    才第一次注意到对方。看着一个位置与留意到那里的人分记。 -/
def firstAt (p : Nat → Prop) (n : Nat) : Prop :=
  p n ∧ ∀ i, i < n → ¬ p i

theorem firstNotice (notice seesConcern stare : Nat → Prop) (n : Nat)
    (aware : ∀ i, seesConcern i → notice i)
    (directed : ∀ i, stare i → notice i)
    (first : firstAt notice n) (discovery : seesConcern n) :
    firstAt seesConcern n ∧ (∀ i, i < n → ¬ stare i) := by
  constructor
  · exact ⟨discovery, fun i hi h => first.2 i hi (aware i h)⟩
  · exact fun i hi h => first.2 i hi (directed i h)

/-- 第 69 页。对方也会考虑自己是否露出了想引起注意的样子。
    这里把尚未排除的解释列为 openCase。 -/
theorem invited {S : Type} (openCase invitedGaze stare : S → Prop)
    (distinction : ∀ s, invitedGaze s → ¬ stare s)
    (possible : ∃ s, openCase s ∧ invitedGaze s) :
    ∃ s, openCase s ∧ invitedGaze s ∧ ¬ stare s := by
  obtain ⟨s, valid, requested⟩ := possible
  exact ⟨s, valid, requested, distinction s requested⟩

end Uptake

namespace Assurance

open PhilosophyLean.Velleman.Doables
open PhilosophyLean.Velleman.Sociality
open PhilosophyLean.Velleman.Confidence
open Scene

/-- 第四章书页 69–70。把高于一半的门槛写成赔率 k 比 1。
沿用第 4009 项，若权数固定，则已有一道门槛使街上的第二层失败。 -/
theorem fixedWeights (d : Nat) (positive : 0 < d) :
    (∃ k, 1 < k ∧ ¬ layer k d 2 street) ∧
    ¬ (∀ k, 1 < k → ∀ n, layer k d n street) := by
  have high : 1 < d + 2 := by omega
  have fails : ¬ layer (d + 2) d 2 street := by
    intro h
    have := (exactThreshold (d + 2) d high positive).1.mp h
    omega
  exact ⟨⟨d + 2, high, fails⟩, fun h => fails (h _ high 2)⟩

variable {W : Type}

/-- 一次固定的赋权。每位观察者在每个位置有自己的上界。
反例的总重为零当且仅当此人从该处达不到任何反例。 -/
structure Weights (r : Bool → W → W → Prop) where
  mass : Bool → W → (W → Prop) → Nat
  cap : Bool → W → Nat
  bound : ∀ i x p, mass i x p ≤ cap i x
  support : ∀ i x (p : W → Prop), mass i x (fun y => ¬ p y) = 0 ↔ ∀ y, r i x y → p y

variable {r : Bool → W → W → Prop}

def stage (m : Weights r) (p : W → Prop) (k : Nat) : Nat → W → Prop
  | 0, x => p x
  | n+1, x => p x ∧ ∀ i, k * m.mass i x (fun y => ¬ stage m p k n y) ≤
      m.mass i x (stage m p k n)

/-- 允许每一层另取足够高的门槛。超过该点可给的总权数时，任何一个
有正权的反例都会使检验失败。 -/
theorem depthFromOdds (m : Weights r) (p : W → Prop) (n : Nat) (x : W)
    (high : ∀ lower, ∃ k, lower ≤ k ∧ stage m p k n x) :
    depth r p n x := by
  induction n generalizing x with
  | zero =>
    obtain ⟨k, _, hx⟩ := high 0
    exact hx
  | succ n ih =>
    obtain ⟨k, _, hx⟩ := high 0
    refine ⟨hx.1, ?_⟩
    intro i y edge
    apply ih
    intro lower
    obtain ⟨j, hj, h⟩ := high (lower + m.cap i x + 1)
    refine ⟨j, by omega, ?_⟩
    have z : m.mass i x (fun w => ¬ stage m p j n w) = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro pos
      have tooMuch := Nat.mul_le_mul_left j (show 1 ≤ m.mass i x
        (fun w => ¬ stage m p j n w) from pos)
      have small := Nat.le_trans (h.2 i) (m.bound i x (stage m p j n))
      rw [Nat.mul_one] at tooMuch
      exact Nat.not_le_of_gt (show m.cap i x < j by omega) (Nat.le_trans tooMuch small)
    exact (m.support i x _).mp z y edge

theorem atAllOdds (m : Weights r) (p : W → Prop) (x : W) :
    (∀ k, 1 < k → ∀ n, stage m p k n x) ↔ common r x p := by
  constructor
  · intro h
    apply (all_depths r p x).mp
    intro n
    exact depthFromOdds m p n x (fun low => ⟨low + 2, by omega, h _ (by omega) n⟩)
  · intro h k _ n
    have atReachable : ∀ y, Reach r x y → stage m p k n y := by
      induction n with
      | zero => exact h
      | succ n ih =>
        intro y seen
        refine ⟨h y seen, ?_⟩
        intro i
        have z := (m.support i y (stage m p k n)).mpr
          (fun w edge => ih w (.step i seen edge))
        rw [z, Nat.mul_zero]
        exact Nat.zero_le _
    exact atReachable x .here

/-- 在原来的街上、门口、聚会三处，固定的正 d 给出上述赋权。 -/
noncomputable def streetWeights (d : Nat) (pos : 0 < d) :
    Weights indistinguishable where
  mass := weight d
  cap _ _ := d + 2
  bound := by
    intro i x p
    dsimp only [weight]
    split <;> split <;> split <;> omega
  support := by
    intro i x p
    have ne := Nat.ne_of_gt pos
    simp [weight, Nat.add_eq_zero_iff, ne, indistinguishable]
    constructor
    · rintro ⟨⟨hs, hd⟩, hg⟩ y
      cases y with
      | street => exact hs
      | doorway => exact hd
      | gathering => exact hg
    · intro h
      exact ⟨⟨h street, h doorway⟩, h gathering⟩

theorem sameLayers (k d : Nat) (pos : 0 < d) (n : Nat) :
    stage (streetWeights d pos) shared k n = layer k d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    rw [stage, ih]
    rfl

theorem commonAtThreeScenes (d : Nat) (pos : 0 < d) (x : Scene) :
    (∀ k, 1 < k → ∀ n, layer k d n x) ↔ common indistinguishable x shared := by
  simpa only [sameLayers] using atAllOdds (streetWeights d pos) shared x

end Assurance

namespace Questions

open PhilosophyLean.Weatherson
open PhilosophyLean.Weatherson.ConditionalInquiry
open PhilosophyLean.Weatherson.Rationality

variable {Q W A R : Type}

/-- 第 65、69 页。每一题有自己的原表。给定的命题筛选这道题仍可考虑的列。
答复可以记录不止一项信息，但在这里必须能从题目和所留列求出。 -/
def restrictTo (d p : W → Prop) := fun w => d w ∧ p w

def onColumns (table : Q → W → Prop) (uses concerns : Q → Prop)
    (answer : Q → (W → Prop) → R) : Dispositions Q W R where
  columns := table
  invokesDominance := uses
  interested := concerns
  plain q := answer q (table q)
  supposing p q := answer q (restrictTo (table q) p)

/-- 在给定 p 的那道题上，加进 p 会保留每一列。 -/
theorem keepsTable (d p : W → Prop) (fixed : ∀ w, d w → p w) :
    restrictTo d p = d :=
  funext (fun w => propext ⟨And.left, fun h => ⟨h, fixed w h⟩⟩)

/-- 只用一道题作为全部可能的题目时，这一读表规则让 Given 已足以推出 RCQ。 -/
theorem singleQuestion (table : Unit → W → Prop) (uses concerns : Unit → Prop)
    (answer : Unit → (W → Prop) → R) (p : W → Prop) :
    Given (onColumns table uses concerns answer) p →
      RCQ (onColumns table uses concerns answer) p := by
  rintro ⟨⟨⟩, _, _, fixed⟩ ⟨⟩ _
  exact congrArg (answer ()) (keepsTable (table ()) p fixed).symm

/-- 另一道可设想的选择题。押中该表认定的事件得 1，押错得 0。
若容许该事件不成立，奖惩也随之反转。 -/
noncomputable def bet (event : W → Prop) (side : Bool) (w : W) : Nat := by
  let _ := Classical.propDecidable
  exact if event w then (if side then 1 else 0) else (if side then 0 else 1)

theorem advantageous (event : W → Prop) (nonempty : ∃ w, event w) :
    WeaklyBeats (bet event) event true false := by
  obtain ⟨x, hx⟩ := nonempty
  exact ⟨fun w hw => by simp [bet, hw], x, hx, by simp [bet, hx]⟩

/-- false 指可以把一个事件当作已定、据此比较赌注的题目。
true 指眼下关心的题目，给出其原表及所考察的回答。
两题都保留对支配的考察。 -/
noncomputable def paired (event active : W → Prop) (reply : (W → Prop) → Prop) :=
  onColumns (fun q : Bool => if q then active else event)
    (fun _ => True) (fun q => q = true)
    (fun q d => if q then reply d else WeaklyBeats (bet event) d true false)

/-- Given 的见证有实际的一对支配选项。
假定 p 之后，当前题的答复只在这道题所留的列上重算。 -/
theorem twoQuestions (event active p : W → Prop) (reply : (W → Prop) → Prop)
    (nonempty : ∃ w, event w) (settled : ∀ w, event w → p w) :
    let d := paired event active reply
    d.plain false ∧ Given d p ∧
      (RCQ d p ↔ (reply active ↔ reply (restrictTo active p))) := by
  refine ⟨advantageous event nonempty, ⟨false, trivial, nonempty, settled⟩, ?_⟩
  constructor
  · intro stable
    have eq : reply active = reply (restrictTo active p) := stable true rfl
    exact ⟨Eq.mp eq, Eq.mpr eq⟩
  · intro h q hq
    change q = true at hq
    subst q
    exact propext h

/-- 第 68 页。阿妮莎先把红句为真当作已定后，加进日期正确仍保留红题正确这一条件。 -/
theorem anisaIntersection :
    let d := paired blueFixed redFixed (fun u => Best prize u blueTrue)
    Given d blueFixed ∧ ¬ RCQ d blueFixed ∧
      Best prize (restrictTo redFixed blueFixed) blueTrue := by
  have b := twoQuestions blueFixed redFixed blueFixed
    (fun u => Best prize u blueTrue) ⟨(true, true), rfl⟩ (fun _ h => h)
  have winner : Best prize (restrictTo redFixed blueFixed) blueTrue :=
    fun a w hw => blue_best_assuming_date a w hw.2
  exact ⟨b.2.1, fun stable =>
    beaten_not_best anisa_risk.2.2 ((b.2.2.mp stable).mpr winner), winner⟩

def comparisonOf (t : Table A W) (a b : A) (domain : W → Prop) :=
  WeaklyBeats t domain a b

/-- 第 83 页。若原表已有弱支配，限定后仍成立当且仅当尚有严格占优的一列。 -/
theorem strictColumn (t : Table A W) (a b : A) (active p : W → Prop)
    (old : WeaklyBeats t active a b) :
    WeaklyBeats t (restrictTo active p) a b ↔
      ∃ w, active w ∧ p w ∧ t b w < t a w := by
  constructor
  · rintro ⟨_, w, ⟨hw, hp⟩, lt⟩
    exact ⟨w, hw, hp, lt⟩
  · rintro ⟨w, hw, hp, lt⟩
    exact ⟨fun y hy => old.1 y hy.1, w, ⟨hw, hp⟩, lt⟩

theorem survives (t : Table A W) (a b : A) (event active p : W → Prop)
    (nonempty : ∃ w, event w) (settled : ∀ w, event w → p w)
    (old : WeaklyBeats t active a b) :
    let d := paired event active (comparisonOf t a b)
    Given d p ∧ (RCQ d p ↔ ∃ w, active w ∧ p w ∧ t b w < t a w) := by
  have h := twoQuestions event active p (comparisonOf t a b) nonempty settled
  exact ⟨h.2.1, fun u => (strictColumn t a b active p old).mp ((h.2.2.mp u).mp old),
    fun witness => h.2.2.mpr ⟨fun _ => (strictColumn t a b active p old).mpr witness,
      fun _ => old⟩⟩

/-- 原书只要求 p 排除非 q。允许 q 中有 p 不成立的列。
在 q 成立的各列同奖，在其余列甲较优。 -/
theorem whenTied (t : Table A W) (a b : A) (active p q : W → Prop)
    (keep : ∃ w, active w ∧ p w) (exception : ∃ w, active w ∧ ¬ q w)
    (entails : ∀ w, active w → p w → q w)
    (tie : ∀ w, active w → q w → t a w = t b w)
    (gain : ∀ w, active w → ¬ q w → t b w < t a w) :
    let d := paired (restrictTo active p) active (comparisonOf t a b)
    Given d p ∧ ¬ RCQ d p := by
  obtain ⟨w, hw, nq⟩ := exception
  have old : WeaklyBeats t active a b := by
    refine ⟨?_, w, hw, gain w hw nq⟩
    intro y hy
    by_cases h : q y
    · exact Nat.le_of_eq (tie y hy h).symm
    · exact Nat.le_of_lt (gain y hy h)
  have both := survives t a b (restrictTo active p) active p keep (fun _ h => h.2) old
  refine ⟨both.1, ?_⟩
  intro stable
  obtain ⟨v, hv, hp, better⟩ := both.2.mp stable
  exact Nat.ne_of_lt better (tie v hv (entails v hv hp)).symm

theorem fullWeight :
    let p := fun w : Bool => w = true
    let d := paired (restrictTo (fun _ => True) p) (fun _ => True)
      (comparisonOf modalPrize true false)
    zeroWeightScore true = zeroWeightScore false ∧ Given d p ∧ ¬ RCQ d p := by
  refine ⟨rfl, whenTied modalPrize true false (fun _ => True) (fun w => w = true)
    (fun w => w = true) ⟨true, trivial, rfl⟩ ⟨false, trivial, by decide⟩
    (fun _ _ p => p) ?_ ?_⟩
  · rintro _ _ rfl
    rfl
  · intro w _ h
    cases w with
    | false => decide
    | true => exact False.elim (h rfl)

/-- 第 202 页。唯一有严格差别的列是首掷正面而以后全反面。
在第二道题中把首掷及后段均有正面当作已定，可同时为两种 Given 作证。 -/
def laterAndFirst (w : Pair) := w = (true, true)
noncomputable def coinTables :=
  paired laterAndFirst (fun _ => True) (comparisonOf headsBet false true)

theorem coinTest (p : Pair → Prop) (fixed : p (true, true)) :
    Given coinTables p ∧ (RCQ coinTables p ↔ p (true, false)) := by
  have h := twoQuestions laterAndFirst (fun _ => True) p
    (comparisonOf headsBet false true) ⟨(true, true), rfl⟩
    (fun w hw => Eq.mpr (congrArg p hw) fixed)
  have criterion := coinAgreement (restrictTo (fun _ => True) p)
  refine ⟨h.2.1, ?_, ?_⟩
  · intro stable
    exact (criterion.mp ((h.2.2.mp stable).mp weaker_coin_claim_dominates)).2
  · intro keep
    exact h.2.2.mpr ⟨fun _ => criterion.mpr ⟨trivial, keep⟩,
      fun _ => weaker_coin_claim_dominates⟩

theorem coinCases :
    (Given coinTables implicationBC ∧ ¬ RCQ coinTables implicationBC) ∧
    (Given coinTables blueFixed ∧ ¬ RCQ coinTables blueFixed) := by
  have implication := coinTest implicationBC (Or.inr rfl)
  have c := coinTest blueFixed rfl
  exact ⟨⟨implication.1, fun h => (show ¬ implicationBC (true, false) by
    unfold implicationBC; decide) (implication.2.mp h)⟩,
    ⟨c.1, fun h => Bool.false_ne_true (c.2.mp h)⟩⟩

/-- 在同一组题目里代回书页 202 的失败权数关系。第一个事件是 B 蕴涵 C，
第二个是 C。两者的权数都满，作为信念所要求的条件答复都发生变化。 -/
theorem fullWeightCoin (total failB failC exc : Nat) (pos : 0 < total)
    (same : failB = failC) (half : failB + failB = failC) (sub : exc ≤ failC) :
    0 < total ∧
    (total - exc = total ∧ Given coinTables implicationBC ∧ ¬ RCQ coinTables implicationBC) ∧
    (total - failC = total ∧ Given coinTables blueFixed ∧ ¬ RCQ coinTables blueFixed) := by
  obtain ⟨_, zeroC, zeroExc, _⟩ :=
    probability_one_and_dominance failB failC exc same half sub
  exact ⟨pos, ⟨by rw [zeroExc]; rfl, coinCases.1⟩, by rw [zeroC]; rfl, coinCases.2⟩

end Questions


namespace Speech

open PhilosophyLean.Velleman.Seriousness

/- 第七章 120–122 页。4071 只涉及重叠。即使把两种认出记录的
首次出现强行倒置，也可能满足该式中全部条件。 -/
theorem reversed :
    let p := fun t : Nat => t = 1
    let first := fun t : Nat => t = 1
    let later := fun t : Nat => t = 0
    (∃ t, p t) ∧ (∃ t, later t) ∧ ¬collision p later ∧ collision p first ∧
      ∀ i j, first i → later j → j < i := by
  refine ⟨⟨1,rfl⟩, ⟨0,rfl⟩, ?_, ⟨1,rfl,rfl⟩, ?_⟩
  · rintro ⟨t,e,f⟩
    exact Nat.one_ne_zero (e.symm.trans f)
  · intro i j h k
    change i = 1 at h
    change j = 0 at k
    rw [h,k]
    exact Nat.zero_lt_one

/-- 讲话从零开始，最后一句说在 last，得知的消息持续有效。 -/
def speaking (last t : Nat) := t ≤ last
def aware (learn t : Nat) := learn ≤ t

theorem overlap (last learn : Nat) :
    collision (speaking last) (aware learn) ↔ learn ≤ last := by
  constructor
  · rintro ⟨_,e,f⟩
    exact Nat.le_trans f e
  · exact fun h => ⟨learn,h,Nat.le_refl _⟩

/-- 在认出以后仍然说话，另须留下一个更晚的发言时刻。 -/
def continues (last learn : Nat) := ∃ t, speaking last t ∧ learn < t

theorem after (last learn : Nat) :
    continues last learn ↔ learn < last := by
  constructor
  · rintro ⟨_,e,h⟩
    exact Nat.lt_of_lt_of_le h e
  · exact fun h => ⟨last,Nat.le_refl _,h⟩

theorem lastWord (t : Nat) :
    collision (speaking t) (aware t) ∧ ¬continues t t :=
  ⟨(overlap t t).mpr (Nat.le_refl t), fun h => Nat.lt_irrefl t ((after t t).mp h)⟩

/-- 记录到提案已通过并且一直发言，只在补上何时得知后才能作此区分。 -/
theorem sameSpeech (passed : Nat) :
    let last := passed + 2
    continues last passed ∧
    (∃ a b, passed ≤ a ∧ passed ≤ b ∧
      continues last a ∧ ¬continues last b ∧ ¬collision (speaking last) (aware b)) := by
  have c : continues (passed + 2) passed :=
    (after _ _).mpr (Nat.lt_succ_of_le (Nat.le_succ passed))
  have h : passed + 2 < passed + 3 := Nat.lt_succ_self _
  refine ⟨c, passed, passed+3, Nat.le_refl _, Nat.le_of_lt (Nat.lt_trans ((after _ _).mp c) h),
    c, fun k => Nat.lt_asymm h ((after _ _).mp k), ?_⟩
  exact fun k => Nat.not_le_of_gt h ((overlap _ _).mp k)

end Speech

end Recheck.Inquiry
