import PhilosophyLean.RelativityBooks

/-!
# 维勒曼的交往条件与韦瑟森的决策表

见 ../Inquiry.md。前半分别续检地点、目光、行人的共同意向和对彼此意向的知晓。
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
open PhilosophyLean.Velleman.Agency
open PhilosophyLean.Velleman.Confidence

variable {W : Type} (r : Bool → W → W → Prop)

/-- IV, p. 70. A pedestrian’s intention includes the other’s
    similarly conditional intention. -/
theorem eachDependsOnTheOther {I : Type} (aim : I → Prop) (condition : I → I → Prop)
    (a b : I) (left : aim a) (right : aim b)
    (first : condition a b) (second : condition b a) :
    ∀ i, i = a ∨ i = b → ∃ j, aim j ∧ condition i j ∧ ∃ k, k = i ∧ condition j k := by
  intro i part
  obtain ⟨j, goal, forward, back⟩ :=
    leavingOneAnotherAlone I aim condition a b left right first second i part
  exact ⟨j, goal, forward, i, rfl, back⟩

/-- IV, p. 69. The participants know about both intentions. -/
theorem eachIntention (p q : W → Prop) (x : W) :
    common r x (fun y => p y ∧ q y) ↔ common r x p ∧ common r x q := by
  constructor
  · exact fun h => ⟨fun y path => (h y path).1, fun y path => (h y path).2⟩
  · exact fun h y path => ⟨h.1 y path, h.2 y path⟩

/-- IV, p. 69. The continuation of the sequence of mutual knowledge. -/
theorem knownAlongTheWay (p : W → Prop) (x : W) (h : common r x p) :
    common r x (fun y => common r y p) := by
  intro y first z rest
  apply h
  induction rest with
  | here => exact first
  | step i _ e ih => exact .step i ih e

/-- IV, pp. 69–70. At each step both know that both know. -/
theorem seeingTheOtherKnows (p q : W → Prop) (x : W)
    (one : common r x p) (other : common r x q) :
    common r x (fun y => everyone r y (fun z => everyone r z (fun t => p t ∧ q t))) := by
  have both := (eachIntention r p q x).mpr ⟨one, other⟩
  intro y path
  exact knowingThatTheOtherKnows W r y _ (knownAlongTheWay r _ x both y path)

/-- IV, p. 70. Keep vindication and the need for shared action concepts
    explicit when spelling out what both participants know. -/
theorem pedestriansOnTheStreet (p q shared grounded vindicated : W → Prop) (x : W)
    (account : ∀ y, grounded y → vindicated y → common r y (fun z => p z ∧ q z))
    (uses : ∀ y, (p y ∧ q y) → shared y)
    (trust : grounded x) (confirmed : vindicated x) :
    common r x p ∧ common r x q ∧ common r x shared ∧
      everyone r x (fun y => everyone r y shared) := by
  have paired := sharingTheClassification W r x (fun y => p y ∧ q y)
    shared grounded vindicated account uses trust confirmed
  have both := (eachIntention r p q x).mp ((all_depths r _ x).mp paired.1)
  have kinds := (all_depths r shared x).mp paired.2
  exact ⟨both.1, both.2, kinds, knowingThatTheOtherKnows W r x shared kinds⟩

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

/-- VII, pp. 121–122. The speaker has learned of the vote, keeps that
    knowledge and still speaks in favour of the motion. -/
theorem awareInTheSpeech (says knows : Nat → Prop) (learn : Nat)
    (heard : knows learn)
    (remembers : ∀ t u, t < u → knows t → knows u)
    (speaksOn : ∃ t, learn < t ∧ says t) : collision says knows := by
  obtain ⟨t, _, spoken, aware⟩ := stillSpeakingAware says knows learn heard remembers speaksOn
  exact ⟨t, spoken, aware⟩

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

/-- The speaker learns the result no earlier than the vote. Speech
    after learning it is also speech after the vote. -/
theorem passedAndLearned (last learn passed : Nat) (order : passed ≤ learn)
    (speaksOn : continues last learn) :
    continues last passed ∧ collision (speaking last) (aware learn) := by
  refine ⟨(after last passed).mpr (Nat.lt_of_le_of_lt order ((after last learn).mp speaksOn)), ?_⟩
  apply awareInTheSpeech (speaking last) (aware learn) learn (Nat.le_refl _)
  · exact fun _ _ earlier fromLearn => Nat.le_trans fromLearn (Nat.le_of_lt earlier)
  · obtain ⟨t, speaks, later⟩ := speaksOn
    exact ⟨t, later, speaks⟩

end Speech

end Recheck.Inquiry
