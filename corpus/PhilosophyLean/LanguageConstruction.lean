import PhilosophyLean.Wittgenstein
import PhilosophyLean.Carnap

/-!
# 从图像到真值运算，从相似性记忆到科学陈述

各节按《逻辑哲学论》命题号或《世界的逻辑构造》1928 年版节号定位。
下文交替处理两书。各段注释注明所取的解释和附加的检验。另见 LANGUAGE.md。
例如，基本命题的独立性来自允许全部赋值。Er 的方向取自回忆比较的先后。
-/

namespace PhilosophyLean.Tractatus

open PhilosophyLean.Wittgenstein
variable {A B O S : Type}

/-! ## 1–2.063 逻辑空间与事实。A 是已选定的可能事态类型。 -/

/-- 可以单独改变一个事态。这里用可判等的索引，世界是事态的特征函数。 -/
def setAt [DecidableEq A] (w : A → Bool) (a : A) (b : Bool) : A → Bool :=
  fun x => if x = a then b else w x

theorem varyOne [DecidableEq A] (w : A → Bool) (a : A) :
    ∃ u : A → Bool, u a ≠ w a ∧ ∀ x, x ≠ a → u x = w x := by
  refine ⟨setAt w a (!(w a)), ?_, ?_⟩
  · simp [setAt]
  · intro x h
    simp [setAt, h]

/-- 1.12、2.05。先固定全部可能事态的范围 A，肯定事实才确定逐项真值。 -/
theorem factsDetermine {w u : A → Bool} (h : ∀ a, w a = true ↔ u a = true) :
    ∀ a, w a = u a := by
  intro a
  have e := h a
  cases hw : w a <;> cases hu : u a <;> simp_all


/-- 2.0211–2.0212 问若无实体还能否作出世界的图像。此处假定意义随另一命题的真值而定，
且有一次该命题为假。只推出有些赋值下无意义。由无实体到这种依赖的一步仍待说明。 -/
theorem dependentSenseFails (meaningful : (A → Bool) → Prop) (condition : Formula A)
    (depends : ∀ w, meaningful w ↔ Ground condition w)
    (contingent : ∃ w, ¬ Ground condition w) : ¬ ∀ w, meaningful w := by
  obtain ⟨w, failure⟩ := contingent
  exact fun h => failure ((depends w).mp (h w))

/-! ## 2.1–3.5 图式、指派、命题记号

用 3.1432 和 4.012 的二元例子。两个位置及其顺序预先固定，指派只替换位置上的名称。
这项选择没有推导出 2.02–2.0212 的简单对象与实体论证。
-/

def pairMap (name : S → O) (sign : S × S) : O × O :=
  (name sign.1, name sign.2)

theorem projectionComposes (f : S → O) (g : O → A) (s : S × S) :
    pairMap g (pairMap f s) = pairMap (fun x => g (f x)) s := by
  cases s
  rfl

/-- 2.201–2.225。保持图式和指派相同，所画的事态可以成立，也可以不成立。 -/
theorem pictureBipolar (name : S → O) (sign : S × S) :
    (∃ w : O × O → Bool, Ground (.atom (pairMap name sign)) w) ∧
    (∃ w : O × O → Bool, ¬ Ground (.atom (pairMap name sign)) w) :=
  ⟨⟨fun _ => true, rfl⟩, ⟨fun _ => false, by intro h; cases h⟩⟩

/-- 3.142–3.1432。同一批名称互换位置，前一式成立而后一式不成立。 -/
theorem orderingMatters :
    ∃ w : Bool × Bool → Bool, Ground (.atom (false, true)) w ∧
      ¬ Ground (.atom (true, false)) w :=
  ⟨fun s => s.2, rfl, by intro h; cases h⟩

/-! ## 4–4.5 由成分的对应到复杂命题的真值条件 -/

def recode (f : A → B) : Formula A → Formula B
  | .atom a => .atom (f a)
  | .neg p => .neg (recode f p)
  | .disj p q => .disj (recode f p) (recode f q)
  | .nor p q => .nor (recode f p) (recode f q)

/-- 4.0141、4.025。依成分转换，若简单符号的指派相应，整体同值。 -/
theorem projectionTruth (f : A → B) (w : B → Bool) (v : A → Bool)
    (h : ∀ a, w (f a) = v a) (p : Formula A) :
    eval w (recode f p) = eval v p := by
  induction p <;> simp_all [recode, eval]

theorem allSentencesDetermined {u v : A → Bool}
    (h : ∀ a, u a = true ↔ v a = true) (p : Formula A) :
    eval u p = eval v p := by
  have e := factsDetermine h
  induction p <;> simp_all [eval]

def Valid (p : Formula A) := ∀ w, Ground p w
def Impossible (p : Formula A) := ∀ w, ¬ Ground p w
def Bipolar (p : Formula A) := (∃ w, Ground p w) ∧ (∃ w, ¬ Ground p w)
def both (p q : Formula A) : Formula A := .nor (.neg p) (.neg q)

theorem bothGround (p q : Formula A) (w : A → Bool) :
    Ground (both p q) w ↔ Ground p w ∧ Ground q w := by
  unfold Ground both
  simp only [eval]
  cases eval w p <;> cases eval w q <;> decide

theorem extremes (p : Formula A) :
    Valid (.disj p (.neg p)) ∧ Impossible (both p (.neg p)) := by
  constructor
  · intro w
    change (eval w p || !eval w p) = true
    cases eval w p <;> rfl
  · intro w h
    obtain ⟨a, b⟩ := (bothGround _ _ _).mp h
    change eval w p = true at a
    change (!eval w p) = true at b
    rw [a] at b
    contradiction

/-! ## 5–5.15 真值根据、含义的包含和概率 -/

/-- 解释选择。将一个句子的限制内容取为被它排除的真值可能性（参看 4.463、5.14）。
5.122 本身未规定一个关于所有 Sinn 的集合论定义。 -/
def Excludes (p : Formula A) (w : A → Bool) := eval w p = false

def ContentPart (p q : Formula A) := ∀ w, Excludes p w → Excludes q w

/-- 5.122。真值根据由 q 向 p 包含，被排除的可能性由 p 向 q 包含。 -/
theorem senseInclusion (q p : Formula A) : Consequence [q] p ↔ ContentPart p q := by
  rw [single_iff_inclusion]
  constructor
  · intro h w hw
    have h' := h w
    unfold Ground at h'
    unfold Excludes at *
    cases hp : eval w p <;> cases hq : eval w q <;> simp_all
  · intro h w hw
    have h' := h w
    unfold Excludes at h'
    unfold Ground at *
    cases hp : eval w p <;> cases hq : eval w q <;> simp_all

/-- 5.1241。用合取检验内容包含，两个分句排除的可能性取并。 -/
theorem conjunctionContent (p q : Formula A) (w : A → Bool) :
    Excludes (both p q) w ↔ Excludes p w ∨ Excludes q w := by
  unfold Excludes both
  simp only [eval]
  cases eval w p <;> cases eval w q <;> decide

/-- 5.134。基本命题的独立性已写进赋值域。这里只用一行赋值检验其推论。 -/
theorem distinctAtoms [DecidableEq A] {a b : A} (h : a ≠ b) :
    ¬ Consequence [.atom a] (.atom b) := by
  intro c
  let v := setAt (fun _ : A => true) b false
  have g : Ground (.atom a) v := by simp [Ground, eval, v, setAt, h]
  have f := c v ⟨g, trivial⟩
  simp [Ground, eval, v, setAt] at f

/-- 5.141。双向推论能确定真值表。 -/
theorem reciprocal {p q : Formula A} (h : Consequence [q] p)
    (k : Consequence [p] q) (w : A → Bool) : eval w p = eval w q :=
  factsDetermine (w := fun x => eval x p) (u := fun x => eval x q)
    (fun x => ⟨(single_iff_inclusion _ _).mp k x, (single_iff_inclusion _ _).mp h x⟩) w

def countTrue (p : Formula A) : List (A → Bool) → Nat
  | [] => 0
  | v :: vs => (if eval v p then 1 else 0) + countTrue p vs

/-- 5.15–5.152。共同真行数等于前提真行数；只有分母非零时比值才是 1。 -/
theorem certaintyCount {p q : Formula A} (h : Consequence [q] p)
    (rows : List (A → Bool)) : countTrue (both q p) rows = countTrue q rows := by
  induction rows with
  | nil => rfl
  | cons v vs ih =>
    have eq : eval v (both q p) = eval v q := by
      apply factsDetermine (w := fun x => eval x (both q p)) (u := fun x => eval x q) _ v
      intro x
      change Ground (both q p) x ↔ Ground q x
      rw [bothGround]
      exact ⟨And.left, fun hx => ⟨hx, h x ⟨hx, trivial⟩⟩⟩
    simp only [countTrue, ih, eq]



/-- 5.15–5.152。在同一张四行真值表上，两个独立原子的共同真行与条件真行之比为 1:2。 -/
def pairRows : List (Bool → Bool) :=
  [fun _ => true, fun a => !a, fun a => a, fun _ => false]

theorem independentHalf :
    countTrue (both (.atom false) (.atom true)) pairRows = 1 ∧
    countTrue (.atom false) pairRows = 2 := by decide

/-- 5.152（1922 年第 110 页）的独立句可包括复合式。1933 年同页把二分之一限定在两个基本命题。
此处 r 只用第一原子，s 是另两个原子的析取。 -/
inductive Three where
  | first
  | second
  | third

def tripleRow (a b c : Bool) : Three → Bool
  | .first => a
  | .second => b
  | .third => c

def tripleRows := [tripleRow true true true, tripleRow true true false,
  tripleRow true false true, tripleRow true false false, tripleRow false true true,
  tripleRow false true false, tripleRow false false true, tripleRow false false false]

theorem disjointComposite :
    countTrue (both (.atom Three.first) (.disj (.atom Three.second) (.atom Three.third))) tripleRows = 3 ∧
    countTrue (.atom Three.first) tripleRows = 4 := by decide

/-! ## 5.2–6.001 运算、一般性、语言的界限 -/

/-- 5.502、5.52。包括由命题函数给出的整族，毋须先列举其成员。 -/
def jointDenial (F : B → Formula A) (w : A → Bool) := ∀ b, ¬ Ground (F b) w

theorem noInstance (F : B → Formula A) (w : A → Bool) :
    jointDenial F w ↔ ¬ ∃ b, Ground (F b) w :=
  ⟨fun h ⟨b, hb⟩ => h b hb, fun h b hb => h ⟨b, hb⟩⟩

/-- 5.1311 末例。N 作用于全体否定实例，恢复任一肯定实例。 -/
theorem generalToInstance (F : B → Formula A) (w : A → Bool)
    (h : jointDenial (fun b => .neg (F b)) w) (b : B) : Ground (F b) w := by
  have k := h b
  change ¬ (!eval w (F b)) = true at k
  unfold Ground
  cases e : eval w (F b) <;> simp_all

/-- 5.6。只给出可区分性的判准，未把 5.632 的形而上主体当作另一个事物。 -/
theorem limitsOfVocabulary (name : S → A) (u v : A → Bool) :
    (∀ p, eval u (recode name p) = eval v (recode name p)) ↔
      ∀ s, u (name s) = v (name s) := by
  constructor
  · exact fun h s => h (.atom s)
  · intro h p
    rw [projectionTruth name u (fun s => v (name s)) h p,
        projectionTruth name v (fun s => v (name s)) (fun _ => rfl) p]

/-- 5.51、6.001。以二元 N 递归构造的树，语法层面只有原子与一个运算。 -/
inductive NTree (Atom : Type) where
  | leaf (a : Atom)
  | deny (p q : NTree Atom)

def readN : NTree A → Formula A
  | .leaf a => .atom a
  | .deny p q => .nor (readN p) (readN q)

def toN : Formula A → NTree A
  | .atom a => .leaf a
  | .neg p => .deny (toN p) (toN p)
  | .disj p q => .deny (.deny (toN p) (toN q)) (.deny (toN p) (toN q))
  | .nor p q => .deny (toN p) (toN q)

theorem successiveN (p : Formula A) (w : A → Bool) : eval w (readN (toN p)) = eval w p := by
  induction p with
  | atom => rfl
  | neg p ih =>
    simp only [toN, readN, nor_encodes_negation]
    simp only [eval, ih]
  | disj p q hp hq =>
    simp only [toN, readN, nor_encodes_disjunction]
    simp only [eval, hp, hq]
  | nor p q hp hq => simp only [toN, readN, eval, hp, hq]

/-- 不预先假定一个给定真值函数已有公式。按一行中的原子逐次作二分。 -/
def tabulate [DecidableEq A] (seed : A) (f : (A → Bool) → Bool) :
    List A → (A → Bool) → Formula A
  | [], v => if f v then .disj (.atom seed) (.neg (.atom seed))
             else both (.atom seed) (.neg (.atom seed))
  | a :: as, v =>
    .disj (both (.atom a) (tabulate seed f as (setAt v a true)))
      (both (.neg (.atom a)) (tabulate seed f as (setAt v a false)))

theorem tableCorrect [DecidableEq A] (seed : A) (f : (A → Bool) → Bool)
    (as : List A) (w v : A → Bool) (agree : ∀ a, a ∉ as → v a = w a) :
    eval w (tabulate seed f as v) = f w := by
  induction as generalizing v with
  | nil =>
    have e : v = w := funext (fun a => agree a (by simp))
    subst v
    simp only [tabulate]
    cases f w <;> simp [both, eval] <;> cases w seed <;> rfl
  | cons a as ih =>
    have h : ∀ x, x ∉ as → setAt v a (w a) x = w x := by
      intro x hx
      by_cases xa : x = a
      · subst x
        simp [setAt]
      · simp [setAt, xa, agree x (by simp [xa, hx])]
    have sub := ih _ h
    cases ha : w a <;> rw [ha] at sub <;>
      simp [tabulate, both, eval, ha, sub]

/-- 有一个原子且原子可穷举时，每一张二值表都能由 N 生成。 -/
theorem everyFiniteTruthFunction [DecidableEq A] (seed : A)
    (as : List A) (covers : ∀ a, a ∈ as) (f : (A → Bool) → Bool) :
    ∃ t : NTree A, ∀ w, eval w (readN t) = f w := by
  refine ⟨toN (tabulate seed f as (fun _ => false)), fun w => ?_⟩
  rw [successiveN]
  exact tableCorrect _ _ _ _ _ (fun a h => False.elim (h (covers a)))

/-! ## 6.02–6.24 迭代、逻辑与等式 -/

def iterate (op : A → A) : Nat → A → A
  | 0, a => a
  | n+1, a => op (iterate op n a)

theorem iterationsAdd (op : A → A) (m n : Nat) (a : A) :
    iterate op (m + n) a = iterate op n (iterate op m a) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg op ih

theorem iterationsMultiply (op : A → A) (m n : Nat) (a : A) :
    iterate op (m * n) a = iterate (iterate op m) n a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, iterationsAdd, ih]; rfl

/-- 6.12。把后承关系读成一个重言式。 -/
theorem consequenceAsTautology (p q : Formula A) :
    Consequence [q] p ↔ Valid (.disj (.neg q) p) := by
  rw [single_iff_inclusion]
  unfold Valid Ground
  simp only [eval]
  constructor
  · intro h w
    cases e : eval w q
    · rfl
    · exact h w e
  · intro h w hw
    simpa [hw] using h w

/-! ## 6.3–7 经验规律、价值、可问与可说 -/


/-- 6.341–6.342。网格有给定的精细度时，同一格内的不同颜色妨碍精确描述。
每格有代表点时，格内颜色恒定也足以从格子上的赋值恢复图像。 -/
theorem meshExact (cell : A → B) (representative : B → A)
    (inside : ∀ b, cell (representative b) = b) (ink : A → Bool) :
    (∃ paint : B → Bool, ∀ x, paint (cell x) = ink x) ↔
      ∀ x y, cell x = cell y → ink x = ink y := by
  constructor
  · rintro ⟨paint, h⟩ x y e
    exact (h x).symm.trans ((congrArg paint e).trans (h y))
  · exact fun h => ⟨fun b => ink (representative b), fun x => h _ _ (inside (cell x))⟩

/-- 6.36311。日出被视为假设。这里让各日独立赋值，展示任意有限段过去记录与次日不升相容。 -/
theorem noInduction (tomorrow : Nat) :
    ∃ w : Nat → Bool, (∀ t, t < tomorrow → Ground (.atom t) w) ∧
      ¬ Ground (.atom tomorrow) w := by
  refine ⟨fun t => decide (t < tomorrow), ?_, ?_⟩
  · intro t ht
    simp [Ground, eval, ht]
  · simp [Ground, eval]

/-- 6.3751。若两种颜色不能同时出现，二者不能直接充当两个自由赋值的原子。 -/
theorem colourExclusion (red green : A)
    (h : Impossible (both (.atom red) (.atom green))) : False :=
  h (fun _ => true) ((bothGround _ _ _).mpr ⟨rfl, rfl⟩)

/-- 6.41–6.42。把绝对价值的非偶然性解释为不随可能世界改变，才有此冲突。 -/
theorem invariantNotBipolar (p : Formula A) (fixed : ∀ u v, eval u p = eval v p) :
    ¬ Bipolar p := by
  rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  exact hv ((fixed v u).trans hu)

/-- 6.5–6.51 从疑问追至可表达的回答。这里预先给定二择问和完整赋值，所得只是逐行的二值性。 -/
theorem yesOrNo (p : Formula A) (w : A → Bool) :
    Ground p w ∨ Ground (.neg p) w := by
  unfold Ground
  simp only [eval]
  cases eval w p <;> decide

/-- 6.53–7。说话规范作为前提。无法由真值表推出应当沉默或 6.54 梯子的用途。 -/
theorem silenceUnderRule {Topic : Type} (states : Topic → Formula A → Prop)
    (utter : Topic → Prop) (method : ∀ t, utter t → ∃ p, states t p ∧ Bipolar p)
    (t : Topic) (fixed : ∀ p, states t p → ∀ u v, eval u p = eval v p) :
    ¬ utter t := by
  intro h
  obtain ⟨p, hp, bp⟩ := method t h
  exact invariantNotBipolar p (fixed p hp) bp

end PhilosophyLean.Tractatus

namespace PhilosophyLean.Aufbau

open PhilosophyLean.Carnap
open PhilosophyLean.Wittgenstein

variable {W A B C D E F : Type}

/-! ## I §§1–9。对象的还原与构造规则
§2 先说语句的变换。§35 改问每个命题函数能否找到等外延的译式。
这里 W 可含自由变元赋值。逐式有译式与给出通用的构造规则分别见 ReducibleTo 与 Constitution。
在此片段内，把整类命题函数逐一回译；§35 所要求的等外延在每个赋值上核查。
-/

abbrev Vocabulary (W A : Type) := W → A → Bool

def ReducibleTo (high : Vocabulary W A) (low : Vocabulary W B) :=
  ∀ p : Formula A, ∃ q : Formula B, ∀ w, eval (high w) p = eval (low w) q

theorem reductionTransitive {high : Vocabulary W A} {mid : Vocabulary W B}
    {base : Vocabulary W C} (h : ReducibleTo high mid) (k : ReducibleTo mid base) :
    ReducibleTo high base := by
  intro p
  obtain ⟨q, hq⟩ := h p
  obtain ⟨r, hr⟩ := k q
  exact ⟨r, fun w => (hq w).trans (hr w)⟩

/-! ## II §§10–25。结构描述、个别标识与关系的对应问题 -/

def Describes (P : A → Prop) (a : A) := P a ∧ ∀ b, P b → b = a

/-- §§13–16。结构不变的条件若唯一选出一点，任何自同构都得固定它。 -/
theorem designationFixed {R : A → A → Prop} (P : A → Prop)
    (structural : ∀ i : RelationIso R R, ∀ x, P x → P (i.forward x))
    {a : A} (unique : Describes P a) (i : RelationIso R R) : i.forward a = a :=
  unique.2 _ (structural i a unique.1)

/-- 检查 §15 的适用条件：两点互换保边，故纯结构描述无法单独标识第一点。 -/
theorem indistinguishablePair (P : Bool → Prop)
    (inv : ∀ i : RelationIso (@Eq Bool) (@Eq Bool), ∀ x, P x → P (i.forward x)) :
    ¬ Describes P false := by
  let swap : RelationIso (@Eq Bool) (@Eq Bool) :=
    ⟨Bool.not, Bool.not, by intro x; cases x <;> rfl, by intro x; cases x <;> rfl,
      by intro x y; cases x <;> cases y <;> decide⟩
  intro h
  have bad : true = false := designationFixed P inv h swap
  contradiction

/-- §§19–24。用中介项合成两种对应。中介项和终项各有唯一性时可推出复合的单值性。 -/
def Via (r : A → B → Prop) (s : B → C → Prop) (a : A) (c : C) :=
  ∃ b, r a b ∧ s b c

def SingleValued (r : A → B → Prop) := ∀ a b c, r a b → r a c → b = c

theorem viaUnique {r : A → B → Prop} {s : B → C → Prop}
    (u : SingleValued r) (v : SingleValued s) : SingleValued (Via r s) := by
  rintro a c d ⟨b, rb, sc⟩ ⟨b', rb', sd⟩
  have e := u a b b' rb rb'
  subst b'
  exact v b c d sc sd

/-! ## III A–B §§26–60。定义、层次、逻辑翻译与认识价值 -/

def replaceAtoms (rule : A → Formula B) : Formula A → Formula B
  | .atom a => rule a
  | .neg p => .neg (replaceAtoms rule p)
  | .disj p q => .disj (replaceAtoms rule p) (replaceAtoms rule q)
  | .nor p q => .nor (replaceAtoms rule p) (replaceAtoms rule q)

structure Constitution (high : Vocabulary W A) (low : Vocabulary W B) where
  rule : A → Formula B
  correct : ∀ w a, high w a = eval (low w) (rule a)

theorem translationSound {high : Vocabulary W A} {low : Vocabulary W B}
    (c : Constitution high low) (p : Formula A) (w : W) :
    eval (high w) p = eval (low w) (replaceAtoms c.rule p) := by
  induction p <;> simp_all [eval, replaceAtoms, c.correct]

theorem yieldsReduction {high : Vocabulary W A} {low : Vocabulary W B}
    (c : Constitution high low) : ReducibleTo high low :=
  fun p => ⟨replaceAtoms c.rule p, translationSound c p⟩

/-- §§38–41。合成定义时，中间词汇从结果的类型中消失。 -/
def composeRules {high : Vocabulary W A} {mid : Vocabulary W B} {low : Vocabulary W C}
    (c : Constitution high mid) (d : Constitution mid low) : Constitution high low where
  rule := fun a => replaceAtoms d.rule (c.rule a)
  correct := fun w a => (c.correct w a).trans (translationSound d _ _)

/-- §§43–53。若两种情形在基础上无区别而上层命题值不同，该命题无等外延回译。
也可把独立记录的认识价值当作第二种待保留的资料，检验更强的翻译要求。 -/
theorem obstruction {high : Vocabulary W A} {low : Vocabulary W B}
    {u v : W} (same : ∀ b, low u b = low v b)
    (a : A) (different : high u a ≠ high v a) : ¬ ReducibleTo high low := by
  intro h
  obtain ⟨q, hq⟩ := h (.atom a)
  apply different
  exact (hq u).trans ((Tractatus.allSentencesDetermined
    (u := low u) (v := low v) (fun b => by rw [same b]) q).trans (hq v).symm)

/-- §§54–60。若各有规则，物理、心理两种基础均可支持同一上层外延翻译。
这里只检查可还原关系，认识上的先后尚须另论。 -/
theorem alternativeBases {spirit : Vocabulary W A} {mind : Vocabulary W B}
    {body : Vocabulary W C} (manifest : Constitution spirit mind)
    (physical : Constitution mind body) (psychical : Constitution body mind) :
    ReducibleTo spirit body ∧ ReducibleTo body mind :=
  ⟨yieldsReduction (composeRules manifest physical), yieldsReduction psychical⟩

/-! ## III C–E §§61–105。准分析、链、感觉域和构造清单 -/

abbrev Rel (A : Type) := A → A → Prop
abbrev ClassOf (A : Type) := A → Prop
def Included (p q : ClassOf A) := ∀ x, p x → q x

/-- §71。按包含极大，非基数最大。第二条件用正向闭包表达。 -/
structure Circle (R : Rel A) (K : ClassOf A) : Prop where
  paired : ∀ x y, K x → K y → R x y
  closed : ∀ x, (∀ y, K y → R x y) → K x

theorem circleMaximal {R : Rel A} {K L : ClassOf A} (k : Circle R K)
    (l : Circle R L) (sub : Included K L) : Included L K :=
  fun x hx => k.closed x (fun y hy => l.paired x y hx (sub _ hy))

/-- §73。传递条件使相交的两个相似圈外延相同。 -/
theorem intersectingCoincide {R : Rel A} {K L : ClassOf A}
    (tr : ∀ x y z, R x y → R y z → R x z) (k : Circle R K) (l : Circle R L)
    {a : A} (ka : K a) (la : L a) : ∀ x, K x ↔ L x := by
  intro x
  constructor
  · exact fun kx => l.closed x (fun y ly => tr _ a _ (k.paired _ _ kx ka) (l.paired _ _ la ly))
  · exact fun lx => k.closed x (fun y ky => tr _ a _ (l.paired _ _ lx la) (k.paired _ _ ka ky))

/-- §§73、85、87。正长链。时间链不自动补上恒等关系。 -/
inductive Chain (R : Rel A) : Rel A where
  | one {x y} : R x y → Chain R x y
  | join {x y z} : Chain R x y → Chain R y z → Chain R x z

theorem chainSymmetric {R : Rel A} (s : IsSymmetric R) : IsSymmetric (Chain R) := by
  intro x y h
  induction h with
  | one e => exact .one (s _ _ e)
  | join _ _ hx hy => exact .join hy hx

theorem abstractClass {R : Rel A} (s : IsSymmetric R) (refl : ∀ x, R x x) (a : A) :
    Circle (Chain R) (Chain R a) := by
  constructor
  · exact fun _ _ hx hy => .join (chainSymmetric s _ _ hx) hy
  · exact fun x h => chainSymmetric s x a (h a (.one (refl a)))

/-- §§95–104。有限编号对清单只记录关系的外延。 -/
def Listed (pairs : List (A × A)) (x y : A) := (x,y) ∈ pairs

def Field (R : Rel A) (x : A) := ∃ y, R x y ∨ R y x

theorem fieldOfList (pairs : List (A × A)) (x : A) :
    Field (Listed pairs) x ↔ ∃ p ∈ pairs, p.1 = x ∨ p.2 = x := by
  constructor
  · rintro ⟨y, h | h⟩
    · exact ⟨(x,y), h, .inl rfl⟩
    · exact ⟨(y,x), h, .inr rfl⟩
  · rintro ⟨⟨a,b⟩, h, e | e⟩
    · change a = x at e
      subst x
      exact ⟨b, .inl h⟩
    · change b = x at e
      subst x
      exact ⟨a, .inr h⟩

/-! ## IV A §§106–122。以相似性记忆 Er 为基础

§78 从有方向的回忆比较出发，保留构造时间次序的依据。§110 为 Er 关系项补上对角。
读作 §109 的 erl 时 E 须取 Experience Er。任取 E 的 Ae 会把额外对象也加在对角上。
-/

abbrev Experience (Er : Rel A) := {x : A // Field Er x}
def restrictEr (Er : Rel A) : Rel (Experience Er) := fun x y => Er x.val y.val

def Ae (Er : Rel E) (x y : E) := Er x y ∨ Er y x ∨ x = y

theorem partialSimilarity (Er : Rel E) : IsSymmetric (Ae Er) ∧ ∀ x, Ae Er x x := by
  constructor
  · rintro x y (h | h | h)
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h.symm)
  · exact fun _ => .inr (.inr rfl)

/-- §§11、102、110。更换编号保留 Ae。 -/
def aeIso {R : Rel E} {S : Rel F} (i : RelationIso R S) : RelationIso (Ae R) (Ae S) where
  forward := i.forward
  backward := i.backward
  leftInverse := i.leftInverse
  rightInverse := i.rightInverse
  edge_iff := by
    intro x y
    have inject : i.forward x = i.forward y → x = y := by
      intro e
      have h := congrArg i.backward e
      simpa only [i.leftInverse] using h
    unfold Ae
    rw [i.edge_iff x y, i.edge_iff y x]
    exact or_congr Iff.rfl (or_congr Iff.rfl ⟨congrArg i.forward, inject⟩)

/-- §§71、111。极大性也在改号下保存，故准分析产出的相似圈可搬回原清单。 -/
theorem pullCircle {R : Rel A} {S : Rel B} (i : RelationIso R S)
    {K : ClassOf B} (h : Circle S K) : Circle R (fun x => K (i.forward x)) := by
  refine ⟨fun x y hx hy => (i.edge_iff x y).mpr (h.paired _ _ hx hy), ?_⟩
  intro x hall
  apply h.closed
  intro y hy
  have k : K (i.forward (i.backward y)) := by rw [i.rightInverse]; exact hy
  have e := (i.edge_iff x _).mp (hall _ k)
  rwa [i.rightInverse] at e

/-- §112，书页 153。公式用 >，两处文字用 mindestens。前者是严格过半，后者包括一半。
下面比较交叉相乘的不等式。解释为交集占比时须 d > 0，见 RevisitLanguage.occupiedQuality。 -/
inductive Threshold where
  | formula
  | prose

def Meets : Threshold → Nat → Nat → Prop
  | .formula, n, d => 2 * n > d
  | .prose, n, d => 2 * n ≥ d

theorem exactHalfSeparates (n : Nat) :
    Meets .prose n (2*n) ∧ ¬ Meets .formula n (2*n) :=
  ⟨Nat.le_refl _, Nat.lt_irrefl _⟩

/-- 用有限、无重复的全域清单取基数。 -/
structure Census (E : Type) where
  rows : List E
  covers : ∀ x, x ∈ rows
  distinct : ∀ a b : Fin rows.length, rows.get a = rows.get b → a = b

open Classical in
noncomputable def tally (P : ClassOf E) : List E → Nat
  | [] => 0
  | x :: xs => (if P x then 1 else 0) + tally P xs

structure QualityTest (mode : Threshold) (c : Census E) (R : Rel E)
    (K : ClassOf E) : Prop where
  intact : ∀ L, Circle R L →
    Meets mode (tally (fun x => K x ∧ L x) c.rows) (tally K c.rows) → Included K L
  separate : ∀ x, ¬ K x → ∃ L, Circle R L ∧ Included K L ∧ ¬ L x

theorem proseImpliesFormula {c : Census E} {R : Rel E} {K : ClassOf E}
    (h : QualityTest .prose c R K) : QualityTest .formula c R K :=
  ⟨fun L l m => h.intact L l (Nat.le_of_lt m), h.separate⟩

/-- 对非全域类，第二条件给出包住它的圈。全域类没有类外点，不能如此取圈。
下文另加 present 与 covered 来对应 §81 的构造场景。§112 两个条件单列在 QualityTest。 -/
theorem coverOfOutsider {m : Threshold} {c : Census E} {R : Rel E}
    {K : ClassOf E} (h : QualityTest m c R K) (outside : ∃ x, ¬ K x) :
    ∃ L, Circle R L ∧ Included K L := by
  obtain ⟨x,hx⟩ := outside
  obtain ⟨L,l,sub,_⟩ := h.separate x hx
  exact ⟨L,l,sub⟩

structure Quality (m : Threshold) (c : Census E) (R : Rel E) where
  members : ClassOf E
  present : ∃ x, members x
  test : QualityTest m c R members
  covered : ∃ L, Circle R L ∧ Included members L

variable {m : Threshold} {c : Census E} {R : Rel E}

/-- §113。部分相同由共同的性质类构成。 -/
def Gl (mode : Threshold) (cs : Census E) (r : Rel E) (x y : E) :=
  ∃ q : Quality mode cs r, q.members x ∧ q.members y

def Aq (q r : Quality m c R) := ∀ x y, q.members x → r.members y → R x y

theorem qualityReflexive (q : Quality m c R) : Aq q q := by
  obtain ⟨L,h,i⟩ := q.covered
  exact fun x y hx hy => h.paired x y (i x hx) (i y hy)

theorem partialEqualityImpliesSimilarity {x y : E} (h : Gl m c R x y) : R x y := by
  obtain ⟨q,hx,hy⟩ := h
  exact qualityReflexive q x y hx hy

theorem qualitySymmetric (s : IsSymmetric R) : IsSymmetric (@Aq E m c R) :=
  fun _ _ h x y hx hy => s y x (h y x hy hx)

/-- §§114–115。链的抽象类给感觉域。 -/
def Sense (q : Quality m c R) := Chain Aq q

theorem senseCircle (s : IsSymmetric R) (q : Quality m c R) :
    Circle (Chain Aq) (Sense q) :=
  abstractClass (qualitySymmetric s) qualityReflexive q

/-- §119。把 §115 的结果放回只给出 Er、有限域及阈值读法的情形。 -/
theorem senseFromEr (Er : Rel E) (q : Quality m c (Ae Er)) :
    Circle (Chain Aq) (Sense q) :=
  senseCircle (partialSimilarity Er).1 q

/-- §116。个别感觉与性质类分型，前者须有出现于该体验的见证。 -/
structure Sensation (mode : Threshold) (cs : Census E) (r : Rel E) where
  experience : E
  quality : Quality mode cs r
  occurs : quality.members experience

theorem decomposition (x : E) (q : Quality m c R) :
    q.members x ↔ ∃ a : Sensation m c R, a.experience = x ∧ a.quality = q := by
  constructor
  · exact fun h => ⟨⟨x,q,h⟩, rfl, rfl⟩
  · rintro ⟨a,rfl,rfl⟩
    exact a.occurs

/-! 专项检验 §§112–114。在三个互不相交的二点圈上，全域通过两项文字判准，
但全域中的点并非两两相似。这里固定完整清单，未假定大小函数的性质。 -/

def six : Census (Fin 6) :=
  ⟨[0,1,2,3,4,5], by decide, by decide⟩

def threePairs (x y : Fin 6) := x.val / 2 = y.val / 2 ∧ x.val < y.val

theorem tallyMono {P Q : ClassOf A} (sub : Included P Q) (xs : List A) :
    tally P xs ≤ tally Q xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [tally, tally]
    apply Nat.add_le_add _ ih
    by_cases h : P x
    · simp [h, sub x h]
    · simp [h]

theorem smallCircle {L : ClassOf (Fin 6)} (k : Circle (Ae threePairs) L) :
    tally L six.rows ≤ 2 := by
  have nonempty : ∃ z, L z := by
    apply Classical.byContradiction
    intro h
    exact h ⟨0, k.closed 0 (fun y hy => False.elim (h ⟨y,hy⟩))⟩
  obtain ⟨z,hz⟩ := nonempty
  have bound : Included L (fun x => x.val / 2 = z.val / 2) := by
    intro x hx
    rcases k.paired x z hx hz with h | h | h
    · exact h.1
    · exact h.1.symm
    · rw [h]
  apply Nat.le_trans (tallyMono bound six.rows)
  have cases3 : ∀ t : Fin 6, t.val / 2 = 0 ∨ t.val / 2 = 1 ∨ t.val / 2 = 2 := by decide
  rcases cases3 z with h | h | h <;> simp [six, tally, h] <;> decide

theorem fullClassCounterexample :
    (∀ x, Field threePairs x) ∧
    (∀ x y, threePairs x y → ¬ threePairs y x) ∧
    QualityTest .prose six (Ae threePairs) (fun _ => True) ∧
    ¬ (∀ x y, Ae threePairs x y) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · have pairs : ∀ x, threePairs x 1 ∨ threePairs 0 x ∨ threePairs x 3 ∨ threePairs 2 x ∨ threePairs x 5 ∨ threePairs 4 x := by unfold threePairs; decide
    intro x
    rcases pairs x with e|e|e|e|e|e
    · exact ⟨1,.inl e⟩
    · exact ⟨0,.inr e⟩
    · exact ⟨3,.inl e⟩
    · exact ⟨2,.inr e⟩
    · exact ⟨5,.inl e⟩
    · exact ⟨4,.inr e⟩
  · exact fun _ _ h k => Nat.lt_asymm h.2 k.2
  · intro L h enough
    have bound := smallCircle h
    simp only [Meets, true_and] at enough
    have total : tally (fun _ => True) six.rows = 6 := by simp [tally, six]
    rw [total] at enough
    change 6 ≤ 2 * tally L six.rows at enough
    omega
  · intro x h
    exact False.elim (h trivial)
  · intro h
    have e := h 0 2
    exact (by unfold Ae threePairs; decide : ¬ Ae threePairs 0 2) e

/-! §§86、88–92、115、117–118。视觉域的五维判定作为参数传入。
在其子类型上区分位置与颜色。位置取互斥圈的专属部分；颜色由跨位置比较后取链。 -/

def Visual (dimension : ClassOf (Quality m c R) → Quality m c R → Nat)
    (q : Quality m c R) := ∃ r, dimension (Sense r) q = 5

def SeparateOrSame (appears : A → E → Prop) (a b : A) :=
  a = b ∨ ∀ x, appears a x → ¬ appears b x

def Exclusive (r : Rel A) (K : ClassOf A) (x : A) :=
  K x ∧ ∀ L, Circle r L → L x → Included L K

structure Place (r : Rel A) where
  circle : ClassOf A
  maximal : Circle r circle
  occupied : ∃ x, Exclusive r circle x

def AtPlace {r : Rel A} (p : Place r) := Exclusive r p.circle

/-- 同一位置的两个不同视觉性质不能同现。 -/
theorem samePlaceExcludes {appears : A → E → Prop} {a b : A}
    (p : Place (SeparateOrSame appears)) (ha : AtPlace p a) (hb : AtPlace p b)
    (different : a ≠ b) : ∀ x, appears a x → ¬ appears b x :=
  (p.maximal.paired a b ha.1 hb.1).resolve_left different

theorem placeUnique {r : Rel A} {p q : Place r} {x : A} (hp : AtPlace p x)
    (hq : AtPlace q x) : ∀ y, AtPlace p y ↔ AtPlace q y := by
  have pq := hq.2 _ p.maximal hp.1
  have qp := hp.2 _ q.maximal hq.1
  intro y
  constructor
  · exact fun h => ⟨pq _ h.1, fun L l hy z hz => pq z (h.2 L l hy z hz)⟩
  · exact fun h => ⟨qp _ h.1, fun L l hy z hz => qp z (h.2 L l hy z hz)⟩

def Neighbours {r : Rel A} (similar : Rel A) (p q : Place r) :=
  ∃ a b, AtPlace p a ∧ AtPlace q b ∧ similar a b

theorem neighbouringSymmetric {r s : Rel A} (symmetric : IsSymmetric s) :
    IsSymmetric (Neighbours (r := r) s) := by
  rintro p q ⟨a,b,ha,hb,h⟩
  exact ⟨b,a,hb,ha,symmetric _ _ h⟩

def LocalColour (r s : Rel A) (a b : A) :=
  ∃ p q u : Place r, Neighbours s p q ∧ Neighbours s p u ∧ Neighbours s q u ∧
    AtPlace p a ∧ AtPlace q b ∧ ∀ z, AtPlace u z → (s a z ↔ s b z)

theorem colourSymmetric {r s : Rel A} (sym : IsSymmetric s) :
    IsSymmetric (LocalColour r s) := by
  rintro a b ⟨p,q,u,h,k,l,ha,hb,matchAt⟩
  exact ⟨q,p,u,neighbouringSymmetric sym p q h,l,k,hb,ha,fun z hz => (matchAt z hz).symm⟩

def sameColour (r s : Rel A) := Chain (fun x y => x = y ∨ LocalColour r s x y)

theorem colourClass {r s : Rel A} (sym : IsSymmetric s) (a : A) :
    Circle (sameColour r s) (sameColour r s a) := by
  apply abstractClass _ (fun _ => .inl rfl)
  rintro x y (h | h)
  · exact .inl h.symm
  · exact .inr (colourSymmetric sym _ _ h)

/-- §§87、120、126(4)。一个沿每条 Er 边严格递增的时标，沿每条正长链也递增。 -/
theorem chainEarlier (clock : E → Nat) (step : ∀ x y, R x y → clock x < clock y)
    {x y : E} (h : Chain R x y) : clock x < clock y := by
  induction h with
  | one e => exact step _ _ e
  | join _ _ hx hy => exact Nat.lt_trans hx hy

/-- 仅凭 §108 的经验非对称性 L1 不足以推出 §120 的无环性。 -/
def cycle3 (x y : Fin 3) := (x.val + 1) % 3 = y.val

theorem asymmetryInsufficient :
    (∀ x y, cycle3 x y → ¬ cycle3 y x) ∧ Chain cycle3 0 0 := by
  constructor
  · unfold cycle3
    decide
  · exact .join (y := 1) (.one rfl) (.join (y := 2) (.one rfl) (.one rfl))

/-! ## IV B §§123–138。物理世界

§126 的要求只有“尽可能满足”的强度。下列结构取规则 4、6 及 §128
近似同时的精确特例，时间离散化；不假定存在满足全套准则的最优世界。
-/

structure Projection (Er : Rel E) (cs : Census E) (mode : Threshold) (Point : Type) where
  date : E → Nat
  increasing : ∀ x y, Er x y → date x < date y
  time : Point → Nat
  onRay : Sensation mode cs (Ae Er) → Point → Prop
  seen : Sensation mode cs (Ae Er) → Point → Prop
  aligned : ∀ a p, seen a p → onRay a p
  sameTime : ∀ a p, seen a p → time p = date a.experience

variable {Er : Rel E}

/-- §126(4)、§128。一条时间链两端的所见点分属不同的瞬时状态。 -/
theorem seenInDifferentStates (view : Projection Er c m A)
    {a b : Sensation m c (Ae Er)} {p q : A} (first : view.seen a p)
    (later : view.seen b q) (earlier : Chain Er a.experience b.experience) :
    view.time p < view.time q ∧ p ≠ q := by
  have lt : view.time p < view.time q := by
    rw [view.sameTime a p first, view.sameTime b q later]
    exact chainEarlier view.date view.increasing earlier
  exact ⟨lt, fun e => Nat.lt_irrefl _ (e ▸ lt)⟩

def Aspect (v : Projection Er c m A) (object : ClassOf A) (x : E) (a : Sensation m c (Ae Er)) :=
  a.experience = x ∧ ∃ p, object p ∧ v.seen a p

def SeenPart (v : Projection Er c m A) (object : ClassOf A) (x : E) (p : A) :=
  object p ∧ ∃ a, a.experience = x ∧ v.seen a p

theorem aspectToState (v : Projection Er c m A) (object : ClassOf A) (x : E)
    {a : Sensation m c (Ae Er)} (h : Aspect v object x a) :
    ∃ p, SeenPart v object x p ∧ v.onRay a p ∧ v.time p = v.date x := by
  obtain ⟨e,p,member,seen⟩ := h
  exact ⟨p,⟨member,a,e,seen⟩,v.aligned a p seen,(v.sameTime a p seen).trans (congrArg v.date e)⟩

/-- §§130–135。把一个感觉通道的已有赋值、对应区域中的类比资料分开。
仅对未赋值点取类比资料，区域是否足够相像由上游的匹配给定。 -/
def completeByAnalogy (known analogue : A → Option B) (x : A) : Option B :=
  match known x with
  | some y => some y
  | none => analogue x

theorem completionPreserves (known analogue : A → Option B) :
    (∀ x y, known x = some y → completeByAnalogy known analogue x = some y) ∧
    (∀ x, known x = none → completeByAnalogy known analogue x = analogue x) := by
  constructor
  · intro x y h
    simp [completeByAnalogy, h]
  · intro x h
    simp [completeByAnalogy, h]

/-! ## IV C §§139–156。他心、陈述、主体间对应与消去基本关系 -/

/-- §§138–140。从他人身体的可见动作，借表达关系归属心理过程。
表达关系通常多值，故只在两个单值条件满足时推出唯一归属。 -/
def Attributed (gesture : A → B → Prop) (expression : B → C → Prop) :=
  Via gesture expression

theorem uniqueAttribution {gesture : A → B → Prop} {expression : B → C → Prop}
    (hg : SingleValued gesture) (he : SingleValued expression) :
    SingleValued (Attributed gesture expression) :=
  viaUnique hg he

/-- §142。“Karl schlägt Fritz”的简化乘积模型。词项解释权重外加，最大者可并列。 -/
def reportScore (subject verb object : A → Nat) (a : A) :=
  subject a * verb a * object a

def Best (score : A → Nat) (a : A) := ∀ b, score b ≤ score a

theorem bestReportsTie {score : A → Nat} {a b : A} (ha : Best score a) (hb : Best score b) :
    score a = score b := Nat.le_antisymm (hb a) (ha b)

theorem reportAmbiguity :
    ∃ s v o : Bool → Nat, Best (reportScore s v o) false ∧ Best (reportScore s v o) true := by
  refine ⟨fun b => if b then 2 else 1, fun _ => 3, fun b => if b then 1 else 2, ?_, ?_⟩
  all_goals intro b; cases b <;> decide

/-- §§145–149。各系统以其与共同参照系统的双射相联系。只要求被考察的关系保持。 -/
def across {r : Rel A} {s : Rel B} {t : Rel C} (i : RelationIso r s) (j : RelationIso r t) :
    RelationIso s t where
  forward := fun x => j.forward (i.backward x)
  backward := fun x => i.forward (j.backward x)
  leftInverse := by intro x; simp only [j.leftInverse, i.rightInverse]
  rightInverse := by intro x; simp only [i.leftInverse, j.rightInverse]
  edge_iff := by
    intro x y
    rw [← j.edge_iff, i.edge_iff, i.rightInverse, i.rightInverse]

def Transfer {r : Rel A} {s : Rel B} (i : RelationIso r s) (P : ClassOf A) (Q : ClassOf B) :=
  ∀ a, P a ↔ Q (i.forward a)

theorem intersubjectiveTransfer {r : Rel A} {s : Rel B} {t : Rel C}
    {i : RelationIso r s} {j : RelationIso r t} {P : ClassOf A} {Q : ClassOf B} {U : ClassOf C}
    (h : Transfer i P Q) (k : Transfer j P U) : Transfer (across i j) Q U := by
  intro b
  have e := (h (i.backward b)).symm.trans (k (i.backward b))
  rw [i.rightInverse] at e
  exact e


/-- §150 脱帽礼例。固定的群体和时段内，资格与场合限制条件的适用范围。
此为全称化的倾向模型。这里没有把见到的一次脱帽直接算作整个群体的习俗。 -/
def GreetingCustom (member occasion disposition : A → Prop) :=
  ∀ a, member a → occasion a → disposition a

theorem singleGestureInsufficient :
    ∃ member occasion disposition : Bool → Prop,
    member false ∧ occasion false ∧ disposition false ∧
    ¬ GreetingCustom member occasion disposition := by
  refine ⟨fun _ => True, fun _ => True, fun a => a = false, trivial, trivial, rfl, ?_⟩
  intro h
  exact Bool.false_ne_true (h true trivial trivial).symm

/-- §§150–151。对已给出心理表征规则的习俗，检验以它为中介的下一层回译。 -/
theorem culturalTranslation {higher : Vocabulary W A} {custom : Vocabulary W B}
    {mind : Vocabulary W C} {base : Vocabulary W D}
    (institution : Constitution higher custom) (manifestation : Constitution custom mind)
    (mental : Constitution mind base) (p : Formula A) (w : W) :
    eval (higher w) p = eval (base w)
      (replaceAtoms mental.rule (replaceAtoms manifestation.rule (replaceAtoms institution.rule p))) :=
  (translationSound institution p w).trans ((translationSound manifestation _ w).trans
    (translationSound mental _ w))


/-- §152 在价值体验处分支。已给价值体验和一般感觉两套定义时，它们可各自落到
同一基础，回译价值陈述无须以文化对象为中间层。 -/
def valueBranch {values : Vocabulary W A} {felt : Vocabulary W B} {base : Vocabulary W C}
    (v : Constitution values felt) (e : Constitution felt base) : Constitution values base :=
  composeRules v e

/-- §§153–155。假定 fund 和高阶陈述 law 合起来唯一刻画 Er，才可消去这个常项。 -/
theorem eliminateEr (fund law statement : Rel E → Prop)
    (unique : Describes (fun r => fund r ∧ law r) Er) :
    statement Er ↔ ∃ r, fund r ∧ law r ∧ statement r := by
  constructor
  · exact fun h => ⟨Er,unique.1.1,unique.1.2,h⟩
  · rintro ⟨r,h,k,v⟩
    have e := unique.2 r ⟨h,k⟩
    rwa [← e]

def converse (r : Rel E) : Rel E := fun x y => r y x

/-- §155 提议用颜色体三维的 L6。经 Ae 形成的任何命题都看不见 Er 的整体反向。
这一点针对仅经 Ae 的定义路线；fund 还须有独立理由排除反向关系。 -/
theorem sameAeConverse (r : Rel E) : Ae r = Ae (converse r) := by
  funext x y
  apply propext
  unfold Ae converse
  exact or_left_comm

theorem reversalBlocksUniqueness (fund law : Rel E → Prop)
    (admitReversal : fund (converse Er)) (forward : ∃ x y, Er x y ∧ ¬ Er y x)
    (holds : law (Ae Er)) :
    ¬ Describes (fun r => fund r ∧ law (Ae r)) Er := by
  intro h
  have reversed : law (Ae (converse Er)) := (sameAeConverse Er) ▸ holds
  have e := h.2 _ ⟨admitReversal, reversed⟩
  obtain ⟨x,y,hxy,hyx⟩ := forward
  apply hyx
  change converse Er x y
  rw [e]
  exact hxy

/-! ## V A–B §§157–169。同一性、意向性、因果律、身心平行 -/

/-- §159。两种描述的同一性可用共同满足者检验。 -/
theorem identityByDescription {P Q : ClassOf A} {a b : A}
    (p : Describes P a) (q : Describes Q b) : a = b ↔ ∃ x, P x ∧ Q x := by
  constructor
  · rintro rfl
    exact ⟨a,p.1,q.1⟩
  · rintro ⟨x,h,k⟩
    exact (p.2 x h).symm.trans (q.2 x k)

/-- §§164、170–174。对象以体验秩序表示，可问现实性与已纳入统一经验世界分列。 -/
structure OrderOfExperience (E : Type) where
  members : ClassOf E
  relation : Rel E

def Intends (eligible : ClassOf (OrderOfExperience E)) (e : E) (o : OrderOfExperience E) :=
  o.members e ∧ eligible o

def EmpiricalReal (eligible integrated : ClassOf A) (o : A) := eligible o ∧ integrated o
def EmpiricalUnreal (eligible integrated : ClassOf A) (o : A) := eligible o ∧ ¬ integrated o

theorem unrealIntended (eligible integrated : ClassOf (OrderOfExperience E)) (e : E)
    (o : OrderOfExperience E) (intent : Intends eligible e o) (outside : ¬ integrated o) :
    EmpiricalUnreal eligible integrated o ∧ ¬ EmpiricalReal eligible integrated o :=
  ⟨⟨intent.2,outside⟩,fun h => outside h.2⟩

/-- §165。限定于时间上相邻区域的过程律。两步传递保全条件依赖，却可失去邻接。 -/
def ProcessLaw (adjacent : Rel A) (before after : ClassOf A) :=
  ∀ x y, adjacent x y → before x → after y

theorem lawsCompose {adj : Rel A} {p q r : ClassOf A}
    (first : ProcessLaw adj p q) (second : ProcessLaw adj q r) :
    ProcessLaw (Via adj adj) p r := by
  rintro x z ⟨y,xy,yz⟩ px
  exact second y z yz (first x y xy px)

/-- §168。两列准成分的共同出现记录，在反复配对条件下是双向单值的。
这项形式关系同样适用于视觉与听觉两列，不能独自选出身心基本情境。 -/
def Cooccurs (left : E → A) (right : E → B) (a : A) (b : B) :=
  ∃ e, left e = a ∧ right e = b

theorem parallelSeries (f : E → A) (g : E → B)
    (recurs : ∀ x y, f x = f y ↔ g x = g y) :
    SingleValued (Cooccurs f g) ∧ SingleValued (Cooccurs g f) := by
  constructor
  · rintro _ _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact (recurs x y).mp (hx.trans hy.symm)
  · rintro _ _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact (recurs x y).mpr (hx.trans hy.symm)

/-! ## V C–D §§170–178。经验现实性与形而上学附加断定 -/

theorem eligibility (kind world : ClassOf A) (o : A) (test : Decidable (world o)) :
    kind o ↔ EmpiricalReal kind world o ∨ EmpiricalUnreal kind world o := by
  constructor
  · intro h
    cases test with
    | isTrue yes => exact .inl ⟨h,yes⟩
    | isFalse no => exact .inr ⟨h,no⟩
  · rintro (h | h) <;> exact h.1

/-- §§175–178。模型把形而上立场当作额外的一位，并允许它在同一资料上改变。
该独立性假设下，不存在只用资料回译此位的公式。 -/
theorem extraThesisIndependent (data : Vocabulary W A) (w : W) :
    ¬ ReducibleTo (fun x : W × Bool => fun _ : Unit => x.2)
      (fun x : W × Bool => data x.1) := by
  apply obstruction (high := fun x : W × Bool => fun _ : Unit => x.2) (low := fun x : W × Bool => data x.1) (u := (w,false)) (v := (w,true)) (fun _ => rfl) ()
  exact Bool.false_ne_true

/-! ## V E §§179–183。有限资料上的可判定问题

§180 在严格逻辑意义下明确以断定一句或其否定为问题。书页 254–255 另列技术距离、
逐层回译、基本关系原则上可知和体验有限等条件。此处把已可查表的有限片段写成程序。
-/

inductive Query (A E : Type) where
  | matrix (p : Formula A)
  | neg (p : Query A E)
  | conj (p q : Query A E)
  | every (p : E → Query A E)

def answers (rows : List E) (v : A → Bool) : Query A E → Bool
  | .matrix p => eval v p
  | .neg p => !(answers rows v p)
  | .conj p q => answers rows v p && answers rows v q
  | .every f => rows.all (fun x => answers rows v (f x))

def holds (v : A → Bool) : Query A E → Prop
  | .matrix p => Ground p v
  | .neg p => ¬ holds v p
  | .conj p q => holds v p ∧ holds v q
  | .every f => ∀ x, holds v (f x)

theorem finiteAnswer (cs : Census E) (v : A → Bool) (q : Query A E) :
    answers cs.rows v q = true ↔ holds v q := by
  induction q with
  | matrix p => exact Iff.rfl
  | neg p ih =>
    rw [answers, holds, ← ih]
    cases answers cs.rows v p <;> decide
  | conj p q ih ik => simp only [answers, holds, Bool.and_eq_true, ih, ik]
  | every f ih =>
    rw [answers, holds, List.all_eq_true]
    exact ⟨fun h x => (ih x).mp (h x (cs.covers x)), fun h x _ => (ih x).mpr (h x)⟩

def lowerQuery (rule : A → Formula B) : Query A E → Query B E
  | .matrix p => .matrix (replaceAtoms rule p)
  | .neg p => .neg (lowerQuery rule p)
  | .conj p q => .conj (lowerQuery rule p) (lowerQuery rule q)
  | .every f => .every (fun x => lowerQuery rule (f x))

theorem queryPreserved {high : Vocabulary W A} {base : Vocabulary W B}
    (d : Constitution high base) (w : W) (q : Query A E) :
    holds (base w) (lowerQuery d.rule q) ↔ holds (high w) q := by
  induction q with
  | matrix p => simp only [lowerQuery, holds, Ground, translationSound d p w]
  | neg p ih => simp only [lowerQuery, holds, ih]
  | conj p q ih ik => simp only [lowerQuery, holds, ih, ik]
  | every f ih => exact forall_congr' ih

/-- §180。两层定义合并后，只需在底层查表。 -/
theorem decideAfterReduction {high : Vocabulary W A} {mid : Vocabulary W B}
    {base : Vocabulary W C} (a : Constitution high mid) (b : Constitution mid base)
    (cs : Census E) (w : W) (q : Query A E) :
    answers cs.rows (base w) (lowerQuery (composeRules a b).rule q) = true ↔ holds (high w) q :=
  (finiteAnswer cs _ _).trans (queryPreserved (composeRules a b) w q)

/-- §183 以亲人离世的震动说明应付生活处境的任务，并引《逻辑哲学论》6.5、6.52。
这里只证相同数据给出相同的答复。定理没有表示当事人怎样克服震动。 -/
theorem sameAnswers {data : Vocabulary W A} {u v : W}
    (same : ∀ a, data u a = data v a) (cs : Census E) (q : Query A E) :
    answers cs.rows (data u) q = answers cs.rows (data v) q := by
  exact congrArg (fun v => answers cs.rows v q) (funext same)


/-! ## 回到 §110 的计算实例 -/

/-- 同一判定程序的具体输入。§110 的 Ae 判定可在 Er 的布尔查询上执行。
原子词汇只给 Er 的有向边，恒等项由可判等索引决定。 -/
def edgeTable (E : Type) := E × E → Bool

def simTable [DecidableEq E] (w : edgeTable E) (p : E × E) :=
  if p.1 = p.2 then true else w p || w (p.2,p.1)

def simRule [DecidableEq E] :
    Constitution (simTable (E := E)) (fun w : edgeTable E => w) where
  rule := fun p => if p.1 = p.2 then .disj (.atom p) (.neg (.atom p))
                   else .disj (.atom p) (.atom (p.2,p.1))
  correct := by
    intro w p
    by_cases e : p.1 = p.2
    · simp [simTable, e, eval]
    · simp [simTable, e, eval]

theorem tableMatchesAe [DecidableEq E] (w : edgeTable E) (x y : E) :
    simTable w (x,y) = true ↔ Ae (fun a b => w (a,b) = true) x y := by
  by_cases e : x = y
  · simp [e, simTable, Ae]
  · simp [e, simTable, Ae]

/-- §§110、119、180。把“是否有一个与全体体验部分相似的体验？”回译到 Er，
证明有限程序的返回值等价于原问题，含空域的边界情况。 -/
def universalNeighbourQuery (E : Type) : Query (E × E) E :=
  .neg (.every (fun x => .neg (.every (fun y => .matrix (.atom (x,y))))))

theorem universalNeighbourCheck [DecidableEq E] (cs : Census E) (w : edgeTable E) :
    answers cs.rows w (lowerQuery simRule.rule (universalNeighbourQuery E)) = true ↔
      ∃ x, ∀ y, Ae (fun a b => w (a,b) = true) x y := by
  rw [finiteAnswer]
  have h := queryPreserved (simRule (E := E)) w (universalNeighbourQuery E)
  apply h.trans
  simp only [universalNeighbourQuery, holds, Ground, eval, tableMatchesAe]
  constructor
  · intro hneg
    apply Classical.byContradiction
    exact fun hn => hneg (fun x hx => hn ⟨x,hx⟩)
  · exact fun ⟨x,hx⟩ hneg => hneg x hx

end PhilosophyLean.Aufbau



namespace PhilosophyLean.TractatusForm

open PhilosophyLean.Wittgenstein PhilosophyLean.Tractatus

variable {O K A S : Type}

/-! 1.21、2.01–2.0141，德文 PDF 95–97（页脚 93–95），英译 PDF 27–28。
只重建二元配置。每个对象各有作左项、右项时可参与的结合方式。K 是这些方式的索引，
并非第三个对象。两项共享一种方式就足够，这是模型补设。允许多个方式见证同一对。
2.011 要另限每个对象至少能进入一种配置；以下关于指定配置的结论无需排除闲置对象。 -/

def fits (left right : O → K → Prop) (p : O × O) : Prop :=
  ∃ k, left p.1 k ∧ right p.2 k

def legal (left right : O → K → Prop) (w : O × O → Bool) : Prop :=
  ∀ p, w p = true → fits left right p

/-- 2.0124。即使结合方式的编号不同，只要可以双向翻译并保存两端的参与资格，
允许的配置就相同。翻译可以合并冗余编号。 -/
theorem sameConfigurations {J : Type} (l r : O → K → Prop) (l' r' : O → J → Prop)
    (f : K → J) (g : J → K)
    (forward : ∀ x k, (l x k → l' x (f k)) ∧ (r x k → r' x (f k)))
    (back : ∀ x j, (l' x j → l x (g j)) ∧ (r' x j → r x (g j)))
    (p : O × O) : fits l r p ↔ fits l' r' p :=
  ⟨fun ⟨k, hl, hr⟩ => ⟨f k, (forward _ k).1 hl, (forward _ k).2 hr⟩,
   fun ⟨j, hl, hr⟩ => ⟨g j, (back _ j).1 hl, (back _ j).2 hr⟩⟩

/-- 1.21、2.061（德文 PDF 98，页脚 96）。从任一合规世界出发，能单独翻转
的恰是形式上允许的组合。反向利用两次取值中必有一次为真。这里世界只受逐项限制。 -/
theorem canFlipExactly [DecidableEq O] (l r : O → K → Prop)
    {w : O × O → Bool} (hw : legal l r w) (p : O × O) :
    fits l r p ↔ ∃ u, legal l r u ∧ u p ≠ w p ∧ ∀ q, q ≠ p → u q = w q := by
  constructor
  · intro hp
    obtain ⟨u, ch, keep⟩ := varyOne w p
    refine ⟨u, ?_, ch, keep⟩
    intro q hq
    by_cases he : q = p
    · exact he.symm ▸ hp
    · exact hw q ((keep q he).symm.trans hq)
  · rintro ⟨u, hu, ch, _⟩
    cases h : w p with
    | true => exact hw p h
    | false =>
      apply hu
      cases e : u p with
      | true => rfl
      | false => exact False.elim (ch (e.trans h.symm))

/-- 反例。用同一左项与两个可配的右项，另加两项不能同真的限制。
两个配置各能出现，从第二项已真的世界却无法只翻转第一项。参照 2.0131、6.3751；
这是检验补设的模型，不把两种颜色断言认定为原子命题。 -/
theorem separatePossibilities :
    let ok := fun w : Bool → Bool => ¬ (w false = true ∧ w true = true)
    (∀ b, ∃ w, ok w ∧ w b = true) ∧
    ¬ ∃ u, ok u ∧ u false ≠ false ∧ u true = true := by
  dsimp
  constructor
  · intro b
    cases b with
    | false => exact ⟨fun x => !x, (fun h => by cases h.2), rfl⟩
    | true => exact ⟨fun x => x, (fun h => by cases h.1), rfl⟩
  · rintro ⟨u, ok, ch, ht⟩
    cases h : u false with
    | false => exact ch h
    | true => exact ok ⟨h, ht⟩

/-! 2.0201–2.0212、2.024，德文 PDF 97–98（页脚 95–96），英译 PDF 28–29。
罗素导言 PDF 13（页脚 11）把复合物的存在分析为成分处于某种联系。
以下试验把这样的复合物当作末端直接指称项。需要条件 q 时，只有 q 真才取得所指。
没有条件的名字在各赋值下指向固定对象。命题的两个位置均须有指称才能比较真假。
none 记录未取得所指或无法作真假比较，some false 记录比较后判假。 -/

def refer (obj : O) (req : Option (Formula A)) (w : A → Bool) : Option O :=
  match req with
  | none => some obj
  | some q => if eval w q then some obj else none

def readPair (obj : S → O) (req : S → Option (Formula A))
    (test : O → O → Formula A) (x y : S) (w : A → Bool) : Option Bool := do
  let a ← refer (obj x) (req x) w
  let b ← refer (obj y) (req y) w
  pure (eval w (test a b))

/-- 2.0211 的单项依赖。左项须靠 q 才有所指，右项固定。命题可作真假比较
当且仅当 q 真，无论被检验的关系是否成立。 -/
theorem senseDepends (obj : S → O) (req : S → Option (Formula A))
    (test : O → O → Formula A) (x y : S) (q : Formula A)
    (hx : req x = some q) (hy : req y = none) (w : A → Bool) :
    (∃ b, readPair obj req test x y w = some b) ↔ Ground q w := by
  cases h : eval w q <;> simp [Ground, readPair, refer, hx, hy, h]

/-- 联结 1.21 与 2.0211。复合物由一个形式上允许的成分配置 p 构成。
从任何合规世界翻转 p，其他配置一律不变；使用这个复合物作直接所指的句子
恰在两世界之一可判真假。检验的内容 test 无须等于构成条件。 -/
theorem flipReference [DecidableEq O] (l r : O → K → Prop)
    {w : O × O → Bool} (hw : legal l r w) (p : O × O) (hp : fits l r p)
    (obj : S → O) (req : S → Option (Formula (O × O)))
    (test : O → O → Formula (O × O)) (x y : S)
    (hx : req x = some (.atom p)) (hy : req y = none) :
    ∃ u, legal l r u ∧ (∀ q, q ≠ p → u q = w q) ∧
      ((∃ b, readPair obj req test x y u = some b) ↔
       ¬ ∃ b, readPair obj req test x y w = some b) := by
  obtain ⟨u, hu, ch, keep⟩ := (canFlipExactly l r hw p).mp hp
  refine ⟨u, hu, keep, ?_⟩
  rw [senseDepends obj req test x y _ hx hy u, senseDepends obj req test x y _ hx hy w]
  change (u p = true ↔ ¬ w p = true)
  cases a : u p <;> cases b : w p <;> simp_all

/-- 2.0212。若每一末端名称皆指称依赖可落空配置的复合物，任一二元图像
都存在不能判真假的赋值。只须让第一个位置所需的配置落空，无须所有配置同时落空。 -/
theorem noUnconditionalPicture (obj : S → O) (req : S → Option (Formula A))
    (test : O → O → Formula A)
    (unstable : ∀ s, ∃ q, req s = some q ∧ ∃ w, ¬ Ground q w) (x y : S) :
    ∃ w, readPair obj req test x y w = none := by
  obtain ⟨q, hx, w, hw⟩ := unstable x
  have h : eval w q = false := by
    cases e : eval w q with
    | false => rfl
    | true => exact False.elim (hw e)
  exact ⟨w, by simp [readPair, refer, hx, h]⟩

/-- 只要求有真例和假例，尚不能推出比较在任意世界有定义。
这里两个位置均靠第一原子取得所指，检验第二原子，第三个世界中指称落空。 -/
theorem partialYetTwoValued :
    let read := readPair (fun b : Bool => b) (fun _ => some (.atom false))
      (fun _ _ => .atom true) false true
    (∃ w, read w = some true) ∧ (∃ u, read u = some false) ∧ (∃ v, read v = none) :=
  ⟨⟨fun _ => true, rfl⟩, ⟨fun a => !a, rfl⟩, ⟨fun _ => false, rfl⟩⟩

/-- 2.0201 对读 3.23–3.24，德文 PDF 103（页脚 101），英译 PDF 35。
把描述 q 展开为断言的一个合取项，其他成分断言为 p。即使 q 假，
关于复合物的肯定句仍有真值。这里的 q、p 已是有完整解释的公式。 -/
theorem failedDescription (q p : Formula A) (w : A → Bool) (h : ¬ Ground q w) :
    eval w (both q p) = false := by
  cases e : eval w (both q p) with
  | false => rfl
  | true => exact False.elim (h (((bothGround q p w).mp e).1))

end PhilosophyLean.TractatusForm


namespace PhilosophyLean.AufbauArithmetic

open PhilosophyLean.Aufbau PhilosophyLean.Wittgenstein

/-! §2，书页 2（第一份 PDF 13）。自然数取原文规定的正整数。
用交叉乘积比较分数是重建选择。以下证明它与原文对所有通分倍数的条件等价。 -/

abbrev Pos := {n : Nat // 0 < n}

theorem scaledOrder (a b c d : Pos) :
    c.val * b.val < a.val * d.val ↔
      ∀ x y : Pos, b.val * x.val = d.val * y.val →
        c.val * y.val < a.val * x.val := by
  constructor
  · intro h x y common
    have scaled := Nat.mul_lt_mul_of_pos_right h x.property
    rw [Nat.mul_assoc, common] at scaled
    apply Nat.lt_of_mul_lt_mul_right (a := d.val)
    simpa only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using scaled
  · intro h
    exact h d b (Nat.mul_comm _ _)

theorem sectionTwo :
    ∀ x y : Pos, 7 * x.val = 5 * y.val → 2 * y.val < 3 * x.val :=
  (scaledOrder ⟨3, by decide⟩ ⟨7, by decide⟩ ⟨2, by decide⟩ ⟨5, by decide⟩).mp
    (by decide)

/-! §35 书页 47（PDF 58）的 2/7，参照 §40 书页 55（PDF 66）的 2/3。
以分数所规定的二元关系解释分数相等，证明测试所有有序对可缩为一次乘积比较。 -/

def graph (a b x y : Pos) := b.val * x.val = a.val * y.val

theorem graphTransfer {a b c d x y : Pos}
    (e : a.val * d.val = c.val * b.val) (h : graph a b x y) : graph c d x y := by
  unfold graph at *
  apply Nat.mul_right_cancel b.property
  calc
    d.val * x.val * b.val = b.val * x.val * d.val := by ac_rfl
    _ = a.val * y.val * d.val := by rw [h]
    _ = a.val * d.val * y.val := by ac_rfl
    _ = c.val * b.val * y.val := by rw [e]
    _ = c.val * y.val * b.val := by ac_rfl

theorem graphEquality (a b c d : Pos) :
    (∀ x y, graph a b x y ↔ graph c d x y) ↔ a.val * d.val = c.val * b.val := by
  constructor
  · intro h
    have w := (h a b).mp (Nat.mul_comm _ _)
    exact (Nat.mul_comm _ _).trans w
  · intro e x y
    exact ⟨graphTransfer e, graphTransfer e.symm⟩

/-! §§2、35。补设一个有明确生成规则的片段。变元按自然数编号，最内层约束者占 0。
分数项由两项表示，语言只允许比较、外延相等和关系应用，基础算术原子可混用。 -/

inductive Term where
  | var (i : Nat)
  | num (n : Pos)
  | mul (s t : Term)

abbrev Env := Nat → Pos

def value (w : Env) : Term → Pos
  | .var i => w i
  | .num n => n
  | .mul s t => ⟨(value w s).val * (value w t).val,
      Nat.mul_pos (value w s).property (value w t).property⟩

inductive Basic where
  | eq (s t : Term)
  | lt (s t : Term)

inductive Mixed where
  | old (p : Basic)
  | atPair (a b x y : Term)
  | same (a b c d : Term)
  | above (a b c d : Term)

def base (w : Env) : Basic → Bool
  | .eq s t => decide ((value w s).val = (value w t).val)
  | .lt s t => decide ((value w s).val < (value w t).val)

def meaning (w : Env) : Mixed → Prop
  | .old p => base w p = true
  | .atPair a b x y => graph (value w a) (value w b) (value w x) (value w y)
  | .same a b c d => ∀ x y, graph (value w a) (value w b) x y ↔
      graph (value w c) (value w d) x y
  | .above a b c d => ∀ x y : Pos,
      (value w b).val * x.val = (value w d).val * y.val →
      (value w c).val * y.val < (value w a).val * x.val

def eraseAtom : Mixed → Basic
  | .old p => p
  | .atPair a b x y => .eq (.mul b x) (.mul a y)
  | .same a b c d => .eq (.mul a d) (.mul c b)
  | .above a b c d => .lt (.mul c b) (.mul a d)

theorem atomProof (w : Env) (p : Mixed) :
    meaning w p ↔ base w (eraseAtom p) = true := by
  cases p with
  | old => exact Iff.rfl
  | atPair => simp only [meaning, graph, base, eraseAtom, value, decide_eq_true_eq]
  | same => simp only [meaning, graphEquality, base, eraseAtom, value, decide_eq_true_eq]
  | above a b c d =>
    simp only [meaning, base, eraseAtom, value, decide_eq_true_eq]
    exact (scaledOrder _ _ _ _).symm

def high (w : Env) (p : Mixed) : Bool := by
  letI : Decidable (meaning w p) := decidable_of_iff _ (atomProof w p).symm
  exact decide (meaning w p)

def fractionRule : Constitution high base where
  rule := fun p => .atom (eraseAtom p)
  correct := by
    intro w p
    apply PhilosophyLean.Tractatus.factsDetermine (w := high w)
      (u := fun q => base w (eraseAtom q)) _ p
    intro q
    simp only [high, decide_eq_true_eq, atomProof]

/-- §35。先验证所有含新旧词项的真值组合。 -/
theorem fullMatrix : ReducibleTo high base := yieldsReduction fractionRule

inductive Sentence (A : Type) where
  | matrix (p : Formula A)
  | neg (p : Sentence A)
  | conj (p q : Sentence A)
  | every (p : Sentence A)

def push (x : Pos) (w : Env) : Env
  | 0 => x
  | n + 1 => w n

def satisfies {A : Type} (v : Vocabulary Env A) (w : Env) : Sentence A → Prop
  | .matrix p => Ground p (v w)
  | .neg p => ¬ satisfies v w p
  | .conj p q => satisfies v w p ∧ satisfies v w q
  | .every p => ∀ x : Pos, satisfies v (push x w) p

def back : Sentence Mixed → Sentence Basic
  | .matrix p => .matrix (replaceAtoms (fun a => .atom (eraseAtom a)) p)
  | .neg p => .neg (back p)
  | .conj p q => .conj (back p) (back q)
  | .every p => .every (back p)

/-- §35，书页 46–48（PDF 57–59）。对所有自由赋值证明等外延。
两重正整数全称量化遍历全部分数代表对。此处没有加入分数函数或高阶谓词。 -/
theorem exhaustive (p : Sentence Mixed) (w : Env) :
    satisfies high w p ↔ satisfies base w (back p) := by
  induction p generalizing w with
  | matrix p =>
    unfold satisfies Ground
    simp only [back, satisfies, Ground]
    exact iff_of_eq (congrArg (fun b => b = true) (translationSound fractionRule p w))
  | neg p ih => simp only [back, satisfies, ih]
  | conj p q ih ik => simp only [back, satisfies, ih, ik]
  | every p ih => exact forall_congr' (fun x => ih (push x w))

/-- §35、§39，书页 47、53（PDF 58、64）。按“约数仅限于 1 与自身”的
全称读法，1 也通过。若约定两约数相异，须把这个条件明写出来。 -/
def divisorClause (n : Pos) := ∀ d : Pos, d.val ∣ n.val → d.val = 1 ∨ d.val = n.val

theorem onePasses :
    ∃ n : Pos, divisorClause n ∧ ¬ (1 < n.val ∧ divisorClause n) := by
  refine ⟨⟨1, by decide⟩, ?_, ?_⟩
  · intro d hd
    exact Or.inl (Nat.eq_one_of_dvd_one hd)
  · exact fun h => Nat.lt_irrefl 1 h.1


/-- §35 书页 47，§40 书页 55。改变代表对不改变其关系所满足的任何谓词。
以正整数逐项量化可遍历所有这种关系；这里按关系的外延而非代表对取谓词。 -/
def fractionGraph (g : Pos → Pos → Prop) := ∃ a b : Pos, g = graph a b

theorem allFractions (P : (Pos → Pos → Prop) → Prop) :
    (∀ g, fractionGraph g → P g) ↔ ∀ a b : Pos, P (graph a b) := by
  constructor
  · exact fun h a b => h _ ⟨a, b, rfl⟩
  · rintro h g ⟨a,b,rfl⟩
    exact h a b

theorem representativeIndependent (a b c d : Pos) (e : a.val * d.val = c.val * b.val)
    (P : (Pos → Pos → Prop) → Prop) : P (graph a b) ↔ P (graph c d) := by
  have h : graph a b = graph c d :=
    funext fun x => funext fun y => propext ((graphEquality a b c d).mpr e x y)
  rw [h]

/-- §35 的特例。把 2/7 用于任意变元对，回译结果中只保留乘法与等号。 -/
theorem twoSevenths (s t : Term) :
    back (.matrix (.atom (.atPair (.num ⟨2, by decide⟩) (.num ⟨7, by decide⟩) s t))) =
      .matrix (.atom (.eq (.mul (.num ⟨7, by decide⟩) s) (.mul (.num ⟨2, by decide⟩) t))) :=
  rfl

variable {W A B C : Type}

/-- §§4、23、25，书页 4–5、30、32–33。共同基础允许两种词项在同一句中出现。
和类型保留各自标记。不涉及由两个领域共同构成的新关系。 -/
def joint (v : Vocabulary W A) (u : Vocabulary W B) : Vocabulary W (Sum A B) :=
  fun w a => match a with | .inl x => v w x | .inr y => u w y

def joinedRules {v : Vocabulary W A} {u : Vocabulary W B} {z : Vocabulary W C}
    (d : Constitution v z) (e : Constitution u z) : Constitution (joint v u) z where
  rule := fun a => match a with | .inl x => d.rule x | .inr y => e.rule y
  correct := by
    intro w atom
    cases atom with
    | inl a => exact d.correct w a
    | inr b => exact e.correct w b

theorem commonBasis {v : Vocabulary W A} {u : Vocabulary W B} {z : Vocabulary W C}
    (d : Constitution v z) (e : Constitution u z) : ReducibleTo (joint v u) z :=
  yieldsReduction (joinedRules d e)

/-- §5，书页 5–6。给每个概念记号指定一个对象记号，并用后者赋值。
全部真值组合保值。两种诠释用不同的记号类型，未设概念和对象同一。 -/
theorem parallelReadings (objectOf : A → B) (v : Vocabulary W B) (w : W)
    (p : Formula A) :
    eval (fun a => v w (objectOf a)) p = eval (v w) (Tractatus.recode objectOf p) :=
  (Tractatus.projectionTruth objectOf (v w) _ (fun _ => rfl) p).symm

/-- §10，书页 11–12。两对年龄都相差一岁，故单凭该比较无法还原前者的绝对年龄。 -/
theorem ageGapLoss :
    ¬ ReducibleTo (fun w : Nat × Nat => fun _ : Unit => decide (w.1 = 20))
      (fun w : Nat × Nat => fun _ : Unit => decide (w.2 = w.1 + 1)) := by
  apply obstruction (u := (20,21)) (v := (30,31)) _ ()
  · decide
  · intro _
    decide

/-- §14，书页 17–18（PDF 28、36）。任意两个从同一无名图到有名图的配对，
若有名图的每一点都由某结构条件唯一标识，两配对逐点相同。 -/
theorem mapAlignment {R : A → A → Prop} {S : B → B → Prop}
    (i j : Carnap.RelationIso R S)
    (labels : ∀ b, ∃ p : B → Prop, Describes p b ∧
      ∀ k : Carnap.RelationIso S S, ∀ y, p y → p (k.forward y)) (a : A) :
    i.forward a = j.forward a := by
  let k : Carnap.RelationIso S S := {
    forward := fun b => i.forward (j.backward b)
    backward := fun b => j.forward (i.backward b)
    leftInverse := by intro b; simp only [i.leftInverse, j.rightInverse]
    rightInverse := by intro b; simp only [j.leftInverse, i.rightInverse]
    edge_iff := by
      intro x y
      rw [← i.edge_iff, j.edge_iff, j.rightInverse, j.rightInverse] }
  obtain ⟨p,desc,inv⟩ := labels (j.forward a)
  have e := designationFixed p inv desc k
  change i.forward (j.backward (j.forward a)) = j.forward a at e
  rw [j.leftInverse] at e
  exact e

end PhilosophyLean.AufbauArithmetic

namespace PhilosophyLean.AufbauArithmetic

/-- §§35、39，书页 47、53。另一读法将“1 和它自己”看作两个不同的正约数。
这里直接数约数，不预先把 1 排除在变量域之外。 -/
def twoDivisors (n : Pos) :=
  ∃ a b : Pos, a.val ≠ b.val ∧ a.val ∣ n.val ∧ b.val ∣ n.val ∧
    ∀ d : Pos, d.val ∣ n.val → d.val = a.val ∨ d.val = b.val

theorem exactRepair (n : Pos) :
    twoDivisors n ↔ 1 < n.val ∧ divisorClause n := by
  let unit : Pos := ⟨1, by decide⟩
  constructor
  · rintro ⟨a, b, different, ha, hb, allD⟩
    have big : 1 < n.val := by
      have pos := n.property
      have ne : n.val ≠ 1 := by
        intro eq
        rw [eq] at ha hb
        exact different ((Nat.eq_one_of_dvd_one ha).trans
          (Nat.eq_one_of_dvd_one hb).symm)
      omega
    refine ⟨big, ?_⟩
    have left : 1 = a.val ∨ 1 = b.val := allD unit (Nat.one_dvd _)
    have right := allD n (Nat.dvd_refl _)
    intro d hd
    have slot := allD d hd
    omega
  · rintro ⟨big, clause⟩
    exact ⟨unit,n,Nat.ne_of_lt big,Nat.one_dvd _,Nat.dvd_refl _,clause⟩

/-- 仅按全称限制理解时，多收的恰是 1。 -/
theorem onlyException (n : Pos) :
    divisorClause n ∧ ¬twoDivisors n ↔ n.val = 1 := by
  rw [exactRepair]
  constructor
  · rintro ⟨c,h⟩
    have small : ¬1 < n.val := fun big => h ⟨big,c⟩
    omega
  · intro e
    refine ⟨?_,fun h => (Nat.ne_of_lt h.1) e.symm⟩
    intro d hd
    rw [e] at hd
    exact Or.inl (Nat.eq_one_of_dvd_one hd)

end PhilosophyLean.AufbauArithmetic

namespace PhilosophyLean.TractatusReview

open PhilosophyLean.Wittgenstein PhilosophyLean.Tractatus PhilosophyLean.TractatusForm

variable {O I : Type}

/-! 2.0233–2.02331（德文 PDF 97，英译 29）。属性表不含对象名称。
允许的有限描述由原子、否定、析取与联合否定生成。未把指示动作等同于描述。 -/
def Singles (P : O → Prop) (a : O) := P a ∧ ∀ b, P b → b = a

theorem twinBarrier (f : O → I → Bool) {a b : O}
    (diff : b ≠ a) (same : ∀ i, f a i = f b i) (p : Formula I) :
    ¬ Singles (fun x => Ground p (f x)) a := by
  have e := allSentencesDetermined (u := f a) (v := f b)
    (fun i => iff_of_eq (congrArg (fun t => t = true) (same i))) p
  intro h
  exact diff (h.2 b (e.symm.trans h.1))

/-- 允许同时指定全表时，可唯一指认恰要求没有另一项共用全表。 -/
theorem allMarks (f : O → I → Bool) (a : O) :
    (∃ P : (I → Bool) → Prop, Singles (fun x => P (f x)) a) ↔
      ∀ b, (∀ i, f b i = f a i) → b = a := by
  constructor
  · rintro ⟨P, ha, unique⟩ b e
    exact unique b (by change P (f b); have eq : f b = f a := funext e; rw [eq]; exact ha)
  · exact fun h => ⟨fun w => ∀ i, w i = f a i, fun _ => rfl, h⟩

/-- 有限式只读某一初段。上界由式子生成，与实际赋值无关。 -/
theorem bounded (p : Formula Nat) :
    ∃ n, ∀ u v : Nat → Bool, (∀ i, i < n → u i = v i) → eval u p = eval v p := by
  induction p with
  | atom a => exact ⟨a+1, fun u v h => h a (Nat.lt_succ_self _)⟩
  | neg p ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n, fun u v e => by simp only [eval, h u v e]⟩
  | disj p q h k | nor p q h k =>
    obtain ⟨m, hm⟩ := h
    obtain ⟨n, hn⟩ := k
    refine ⟨m+n, ?_⟩
    intro u v e
    have ep := hm u v (fun i hi => e i (by omega))
    have eq := hn u v (fun i hi => e i (by omega))
    simp only [eval, ep, eq]

/-- 增加一个没有缺项的对象，其余对象恰缺第 n 项。 -/
def marks : Option Nat → Nat → Bool
  | none, _ => true
  | some n, i => decide (i ≠ n)

theorem uniqueButNoFiniteDescription :
    Singles (fun x => ∀ i, marks x i = true) none ∧
      ∀ p : Formula Nat, ¬ Singles (fun x => Ground p (marks x)) none := by
  constructor
  · refine ⟨fun _ => rfl, ?_⟩
    rintro (_ | n) h
    · rfl
    · have := h n
      simp [marks] at this
  · intro p h
    obtain ⟨n, hn⟩ := bounded p
    have e := hn (marks none) (marks (some n)) (by
      intro i hi
      simp [marks, Nat.ne_of_lt hi])
    have t : eval (marks none) p = true := h.1
    exact Option.noConfusion (h.2 (some n) (e.symm.trans t))

/-! 2.0211–2.026、3.23–3.25、4.2、4.2211（德文 PDF 97–98、103–104、120）。
把确定性暂时限为确定真值条件。用全称量化给出无限多条件的整体读法。
这一区分仍保留每项条件。它没有从无对象的世界造出一个图像。 -/
def tailTruth (w : Nat → Bool) (n : Nat) := ∀ i, n ≤ i → w i = true

theorem tailStep (w : Nat → Bool) (n : Nat) :
    tailTruth w n ↔ w n = true ∧ tailTruth w (n+1) := by
  constructor
  · exact fun h => ⟨h n (Nat.le_refl _), fun i hi => h i (by omega)⟩
  · rintro ⟨head, rest⟩ i hi
    by_cases e : n = i
    · exact e ▸ head
    · exact rest i (by omega)

/-- 局部展开关系允许空解。全称读法取包含一切解的最大解。 -/
theorem greatestReading (w : Nat → Bool) (s : Nat → Prop)
    (law : ∀ n, s n ↔ w n = true ∧ s (n+1)) :
    ∀ n, s n → tailTruth w n := by
  intro n h i hi
  have step : ∀ j, n ≤ j → s j := by
    intro j hj
    induction hj with
    | refl => exact h
    | step _ ih => exact ((law _).mp ih).2
  exact ((law i).mp (step i hi)).1

theorem localAmbiguity :
    ∃ s : Nat → Prop, (∀ n, s n ↔ true = true ∧ s (n+1)) ∧
      ¬ s 0 ∧ tailTruth (fun _ => true) 0 :=
  ⟨fun _ => False, fun _ => ⟨False.elim, And.right⟩, id, fun _ _ => rfl⟩

theorem noFiniteExpansion (p : Formula Nat) :
    ¬ ∀ w, Ground p w ↔ tailTruth w 0 := by
  intro h
  obtain ⟨n, hn⟩ := bounded p
  have e := hn (marks none) (marks (some n)) (by
    intro i hi
    simp [marks, Nat.ne_of_lt hi])
  have t : eval (marks none) p = true := (h _).mpr (fun _ _ => rfl)
  have fail := (h _).mp (e.symm.trans t) n (Nat.zero_le n)
  simp [marks] at fail

/-- 2.0211、4.2。若同一图像逐世界等同于一张完整的真值表，
就没有先前模型中因目标对象落空而留下的空位。表的完整性是强读法。 -/
theorem noPartialTable {S A : Type} (obj : S → O) (req : S → Option (Formula A))
    (test : O → O → Formula A)
    (unstable : ∀ s, ∃ q, req s = some q ∧ ∃ w, ¬ Ground q w) (x y : S) :
    ¬ ∃ tab : (A → Bool) → Bool, ∀ w, readPair obj req test x y w = some (tab w) := by
  rintro ⟨tab, h⟩
  obtain ⟨w, hw⟩ := noUnconditionalPicture obj req test unstable x y
  exact Option.noConfusion (hw.symm.trans (h w))

/-! 4.1252、4.1273（英译 PDF 49–51、德文 118–120）。按德文把第零项
取为一步，逐次在左端接一条边。英译 1922 年第 83 页第三项另验，1933 年该处已改。 -/
def member (R : O → O → Prop) : Nat → O → O → Prop
  | 0, a, b => R a b
  | n+1, a, b => ∃ x, R a x ∧ member R n x b

theorem seriesJoin {R : O → O → Prop} {a b c : O} {m n : Nat}
    (u : member R m a b) (v : member R n b c) :
    member R (n+1+m) a c := by
  induction m generalizing a with
  | zero => exact ⟨b,u,v⟩
  | succ m ih =>
    obtain ⟨x,h,k⟩ := u
    exact ⟨x,h,ih k⟩

/-- 后继关系恰是包含首项且传递的最小关系。这里取有限正长。 -/
theorem seriesLeast (R : O → O → Prop) (a b : O) :
    (∃ n, member R n a b) ↔ ∀ T : O → O → Prop,
      (∀ x y, R x y → T x y) → (∀ x y z, T x y → T y z → T x z) → T a b := by
  constructor
  · rintro ⟨n,h⟩ T sub tr
    induction n generalizing a with
    | zero => exact sub a b h
    | succ n ih =>
      obtain ⟨x,p,q⟩ := h
      exact tr a x b (sub _ _ p) (ih x q)
  · intro h
    apply h (fun x y => ∃ n, member R n x y)
    · exact fun _ _ e => ⟨0,e⟩
    · rintro x y z ⟨m,u⟩ ⟨n,v⟩
      exact ⟨_,seriesJoin u v⟩

theorem printedEnglish (R : O → O → Prop) (a b : O) :
    (∃ x y, R a x ∧ R a y ∧ R y b) ↔ member R 1 a b := by
  constructor
  · exact fun ⟨_,y,_,p,q⟩ => ⟨y,p,q⟩
  · exact fun ⟨y,p,q⟩ => ⟨y,y,p,p,q⟩

theorem differentThird :
    let R := fun a b : Nat => b = a+1
    member R 2 0 3 ∧ ¬ ∃ x y, R 0 x ∧ R 0 y ∧ R y 3 := by
  refine ⟨⟨1,rfl,2,rfl,rfl⟩, ?_⟩
  rintro ⟨_,y,_,hy,h⟩
  change y = 1 at hy
  change 3 = y+1 at h
  omega

/-- 4.442（英译 PDF 54、德文 123–124）。按该页次序，第三格未标。 -/
theorem fourthTable :
    let rows : List (Bool → Bool) :=
      [fun _ => true, fun a => a, fun a => !a, fun _ => false]
    rows.map (fun w => eval w (.disj (.neg (.atom false)) (.atom true))) =
      [true,true,false,true] := by decide

/-- 4.465（英译 PDF 56、德文 125）。等值只及真值条件。反向用恒真式试入。 -/
theorem neutralExactly (t : Formula I) :
    Valid t ↔ ∀ p w, Ground (both t p) w ↔ Ground p w := by
  constructor
  · intro h p w
    rw [bothGround]
    exact ⟨And.right, fun hp => ⟨h w,hp⟩⟩
  · intro h w
    have yes : Ground (.disj t (.neg t)) w := by
      cases e : eval w t <;> simp [Ground,eval,e]
    exact ((bothGround _ _ _).mp ((h _ w).mpr yes)).1

/-- 4.2、4.41 对读 2.0212。已判定的格子若要唯一决定一张任意二值表，
就不能有未判定格。两个默认值各给一张补全表。未预设两张补全表都可表达。 -/
def Completes (read : O → Option Bool) (tab : O → Bool) :=
  ∀ w b, read w = some b → tab w = b

theorem uniqueCompletion (read : O → Option Bool) :
    (∀ t u, Completes read t → Completes read u → t = u) ↔
      ∀ w, ∃ b, read w = some b := by
  let fill := fun d w => (read w).getD d
  have ok : ∀ d, Completes read (fill d) := by
    intro d w b h
    simp [fill, h]
  constructor
  · intro h w
    have e := congrFun (h _ _ (ok true) (ok false)) w
    cases hw : read w with
    | some b => exact ⟨b,rfl⟩
    | none => simp [fill,hw] at e
  · intro h t u ht hu
    funext w
    obtain ⟨b,hb⟩ := h w
    exact (ht w b hb).trans (hu w b hb).symm

/-- 5.532（德文 PDF 142、英译 72）对照 4.1252。若要求 x 与 y 异值，
两步路径也未必能使英译第三项成立。德文的三步见证在此仍异值。 -/
theorem separateVariables :
    let R := fun a b : Nat => b = a+1
    member R 1 0 2 ∧
      (¬ ∃ x y, x ≠ y ∧ R 0 x ∧ R 0 y ∧ R y 2) ∧
      (∃ x y, x ≠ y ∧ R 0 x ∧ R x y ∧ R y 3) := by
  refine ⟨⟨1,rfl,rfl⟩, ?_, ⟨1,2,by decide,rfl,rfl,rfl⟩⟩
  rintro ⟨x,y,diff,hx,hy,_⟩
  exact diff (hx.trans hy.symm)
end PhilosophyLean.TractatusReview

namespace PhilosophyLean.TractatusReview

variable {O : Type}

/- 4.1252、4.1273 对照 5.532。只要求各中介变项彼此异值，
不另限它与两端的值。used 逐项列出中介，首项没有中介。
一个固定长度的项会改变外延。对整个正长系列，以下检验重复中介能否删去。 -/
inductive SeparateWalk (R : O → O → Prop) : O → List O → O → Prop where
  | edge {a b} : R a b → SeparateWalk R a [] b
  | extend {a x b xs} : R a x → x ∉ xs → SeparateWalk R x xs b →
      SeparateWalk R a (x :: xs) b

/-- 如 x 已经出现在中介中，截取最后一次 x 之后的段。
截下的部分至少仍有到终点的最后一条边。 -/
theorem after_occurrence {R : O → O → Prop} {a b x : O} {xs : List O}
    (walk : SeparateWalk R a xs b) (seen : x ∈ xs) :
    ∃ ys, x ∉ ys ∧ SeparateWalk R x ys b := by
  induction walk with
  | edge _ => cases seen
  | extend _ fresh tail ih =>
    rcases List.mem_cons.mp seen with eq | later
    · subst x
      exact ⟨_,fresh,tail⟩
    · exact ih later

theorem series_without_repeats (R : O → O → Prop) (a b : O) :
    (∃ xs, SeparateWalk R a xs b) ↔ ∃ n, member R n a b := by
  constructor
  · rintro ⟨xs,w⟩
    induction w with
    | edge e => exact ⟨0,e⟩
    | extend e _ _ ih =>
      obtain ⟨n,h⟩ := ih
      exact ⟨n+1,_,e,h⟩
  · rintro ⟨n,h⟩
    induction n generalizing a with
    | zero => exact ⟨[],.edge h⟩
    | succ n ih =>
      obtain ⟨x,e,tail⟩ := h
      obtain ⟨xs,w⟩ := ih x tail
      by_cases seen : x ∈ xs
      · obtain ⟨ys,fresh,w'⟩ := after_occurrence w seen
        exact ⟨x :: ys,.extend e fresh w'⟩
      · exact ⟨x :: xs,.extend e seen w⟩

theorem distinct_series_least (R : O → O → Prop) (a b : O) :
    (∃ xs, SeparateWalk R a xs b) ↔ ∀ T : O → O → Prop,
      (∀ x y, R x y → T x y) → (∀ x y z, T x y → T y z → T x z) → T a b :=
  (series_without_repeats R a b).trans (seriesLeast R a b)

/-- 反向检验：只有一对象且有自环时，无限制的第三项成立，却没有
含两个异值中介的第三项。整列等价不能逐项使用。 -/
theorem loop_changes_length :
    let R := fun _ _ : Unit => True
    member R 2 () () ∧ ¬ ∃ x y, SeparateWalk R () [x,y] () := by
  refine ⟨⟨(),trivial,(),trivial,trivial⟩, ?_⟩
  rintro ⟨⟨⟩,⟨⟩,h⟩
  cases h with
  | extend _ fresh _ => exact fresh (by simp)

end PhilosophyLean.TractatusReview

namespace PhilosophyLean.TractatusTable
open PhilosophyLean.Wittgenstein PhilosophyLean.Tractatus PhilosophyLean.TractatusReview

-- 5.101，1922 年第 104、105 页，重排英 PDF 58，德 127。p 先变，TT、FT、TF、FF。
def row (x y : Bool) : Bool → Bool
  | false => x
  | true => y

def ordered := [row true true, row false true, row true false, row false false]

def col (p : Formula Bool) := ordered.map (fun w => eval w p)

def catalogue : List (Formula Bool) :=
  let p : Formula Bool := .atom false
  let q : Formula Bool := .atom true
  let imp : Formula Bool → Formula Bool → Formula Bool := fun a b => .disj (.neg a) b
  let same := both (imp p q) (imp q p)
  [both (imp p p) (imp q q), .neg (both p q), imp q p, imp p q, .disj p q,
   .neg q, .neg p, .neg same, same, p, q, .nor p q, both p (.neg q),
   both q (.neg p), both p q, both (both p (.neg p)) (both q (.neg q))]

def printed : List (List Bool) :=
  let T := true
  let F := false
  [[T,T,T,T],[F,T,T,T],[T,F,T,T],[T,T,F,T],[T,T,T,F],[F,F,T,T],
   [F,T,F,T],[F,T,T,F],[T,F,F,T],[T,F,T,F],[T,T,F,F],[F,F,F,T],
   [F,F,T,F],[F,T,F,F],[T,F,F,F],[F,F,F,F]]

theorem allPrinted : catalogue.map col = printed := by rfl

theorem exhaust (a b c d : Bool) : [a,b,c,d] ∈ printed := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

-- 将四个位置分别指定，再回到任意赋值。只有两个独立的原子位置。
theorem fullTable (f : (Bool → Bool) → Bool) :
    ∃ p, p ∈ catalogue ∧ ∀ w, eval w p = f w := by
  have h := exhaust (f (row true true)) (f (row false true))
    (f (row true false)) (f (row false false))
  rw [← allPrinted] at h
  obtain ⟨p, hp, eq⟩ := List.mem_map.mp h
  simp only [col, ordered, List.map, List.cons.injEq] at eq
  refine ⟨p,hp,?_⟩
  intro w
  have hw : w = row (w false) (w true) := by funext i; cases i <;> rfl
  rw [hw]
  cases w false <;> cases w true
  · exact eq.2.2.2.1
  · exact eq.2.1
  · exact eq.2.2.1
  · exact eq.1

-- 5.1241 英 PDF 58–59，德 PDF 128。把有意义限为双极，须排除重言式。
theorem commonAssertion {A : Type} {p q : Formula A} (hp : Bipolar p) :
    (∃ r, Bipolar r ∧ Consequence [r] p ∧ Consequence [r] q) ↔
    (∃ w, Ground p w ∧ Ground q w) := by
  constructor
  · rintro ⟨r,⟨⟨w,h⟩,_⟩,a,b⟩
    exact ⟨w,(single_iff_inclusion _ _).mp a w h,(single_iff_inclusion _ _).mp b w h⟩
  · rintro ⟨w,h⟩
    obtain ⟨v,n⟩ := hp.2
    exact ⟨both p q,⟨⟨w,(bothGround _ _ _).mpr h⟩,
      ⟨v,fun hv => n ((bothGround _ _ _).mp hv).1⟩⟩,
      (single_iff_inclusion _ _).mpr (fun _ g => ((bothGround _ _ _).mp g).1),
      (single_iff_inclusion _ _).mpr (fun _ g => ((bothGround _ _ _).mp g).2)⟩

-- 5.15 英 PDF 60，德 PDF 130。交换条件会改变比数的分母。
theorem ratios :
    let p : Formula Bool := .atom false
    let r : Formula Bool := .disj p (.atom true)
    countTrue (both r p) ordered = 2 ∧ countTrue r ordered = 3 ∧
    countTrue (both p r) ordered = 2 ∧ countTrue p ordered = 2 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end PhilosophyLean.TractatusTable

namespace PhilosophyLean.TractatusTable
open PhilosophyLean.TractatusReview
variable {O : Type}

-- 4.1273，5.532。提前在终点截断，不引进新的中介。
theorem stopFirst {R : O → O → Prop} {a b : O} {xs : List O}
    (w : SeparateWalk R a xs b) :
    ∃ ys, (∀ x, x ∈ ys → x ∈ xs) ∧ b ∉ ys ∧ SeparateWalk R a ys b := by
  induction w with
  | edge e => exact ⟨[],fun _ h => h, by simp,.edge e⟩
  | @extend a x b xs e fresh _ ih =>
    by_cases h : x = b
    · subst x
      exact ⟨[],by simp,by simp,.edge e⟩
    · obtain ⟨ys,sub,nb,w⟩ := ih
      refine ⟨x::ys,?_,?_,.extend e (fun hx => fresh (sub _ hx)) w⟩
      · intro z hz
        exact List.mem_cons.mpr ((List.mem_cons.mp hz).imp id (sub z))
      · simp [Ne.symm h,nb]

-- 允许缩短正长度路径，端点彼此可以相同。固定项数的结论仍不成立。
theorem avoidEndpoints (R : O → O → Prop) (a b : O) :
    (∃ xs, a ∉ xs ∧ b ∉ xs ∧ SeparateWalk R a xs b) ↔ ∃ n, member R n a b := by
  rw [← series_without_repeats]
  constructor
  · rintro ⟨xs,_,_,w⟩
    exact ⟨xs,w⟩
  · rintro ⟨xs,w⟩
    have start : ∃ ys, a ∉ ys ∧ SeparateWalk R a ys b := by
      by_cases seen : a ∈ xs
      · exact after_occurrence w seen
      · exact ⟨xs,seen,w⟩
    obtain ⟨ys,na,v⟩ := start
    obtain ⟨zs,sub,nb,u⟩ := stopFirst v
    exact ⟨zs,fun h => na (sub _ h),nb,u⟩

end PhilosophyLean.TractatusTable

namespace PhilosophyLean.AufbauUse

open PhilosophyLean.Aufbau PhilosophyLean.AufbauArithmetic

variable {A B I : Type}

/-! §§28–33，书页 37–44（第一份 PDF 48–55）。将无意义记为 none。
   同域的判据首先涉及代入资格，取值为假仍有资格。 -/
def accepts (f : I → A → Option Bool) (i : I) (a : A) :=
  ∃ b, f i a = some b

def related (f : I → A → Option Bool) (a b : A) :=
  ∃ i, accepts f i a ∧ accepts f i b

theorem relativeComplement (f : I → A → Option Bool) (i : I) (a : A) :
    (f i a = some true ∨ f i a = some false) ↔ accepts f i a := by
  constructor
  · exact fun h => h.elim (fun p => ⟨true,p⟩) (fun p => ⟨false,p⟩)
  · rintro ⟨(_|_),h⟩
    · exact .inr h
    · exact .inl h

/-- §29 从共用一处到全部同进同退，另需原文所引类型约束。
   模型把位置与对象分别赋型，尚不解决日常词的分义。 -/
theorem typedSpheres (f : I → A → Option Bool) (slot : I → B) (kind : A → B)
    (typed : ∀ i a, accepts f i a ↔ slot i = kind a)
    {a b : A} (h : related f a b) :
    (∀ j, accepts f j a ↔ accepts f j b) ∧
    (∀ c, related f a c ↔ related f b c) := by
  obtain ⟨i,u,v⟩ := h
  have eq := ((typed i a).mp u).symm.trans ((typed i b).mp v)
  have same : ∀ j, accepts f j a ↔ accepts f j b := by
    intro j
    rw [typed, typed, eq]
  exact ⟨same, fun _ => ⟨fun ⟨j,p,q⟩ => ⟨j,(same j).mp p,q⟩,
    fun ⟨j,p,q⟩ => ⟨j,(same j).mpr p,q⟩⟩⟩

/-- 若按同一个词面合并多个位置，两个位置各容许一对对象，但首尾无共同位置。 -/
def overlap (i : Bool) (a : Option Bool) : Option Bool :=
  if a = none ∨ a = some i then some i else none

theorem nontransitive :
    related overlap (some false) none ∧ related overlap none (some true) ∧
      ¬ related overlap (some false) (some true) := by
  refine ⟨⟨false,⟨false,rfl⟩,⟨false,rfl⟩⟩,⟨true,⟨true,rfl⟩,⟨true,rfl⟩⟩,?_⟩
  rintro ⟨(_|_),⟨x,h⟩,⟨y,k⟩⟩ <;> simp [overlap] at *

/-- §§32、35、43–45（书页 42–43、47、57–63）。sense 为任意映射。此处先检验用同一映射值的代表相互替换时真假是否不变。
这里由存在量词给出一个语义谓词，未给出对象语言中的表达式。 -/
theorem throughMeaning (sense : A → B) (P : A → Prop) :
    (∃ Q : B → Prop, ∀ x, P x ↔ Q (sense x)) ↔
      ∀ x y, sense x = sense y → (P x ↔ P y) := by
  constructor
  · rintro ⟨Q,h⟩ x y eq
    rw [h x,h y,eq]
  · intro h
    exact ⟨fun b => ∃ y, sense y = b ∧ P y,
      fun x => ⟨fun p => ⟨x,rfl,p⟩,fun ⟨y,e,p⟩ => (h y x e).mp p⟩⟩

abbrev Rep := Pos × Pos
abbrev G := Pos → Pos → Prop
def denote (r : Rep) := graph r.1 r.2

theorem fractionContext (P : Rep → Prop) :
    (∃ Q : G → Prop, ∀ r, P r ↔ Q (denote r)) ↔
      ∀ a b c d : Pos, a.val * d.val = c.val * b.val → (P (a,b) ↔ P (c,d)) := by
  constructor
  · rintro ⟨Q,h⟩ a b c d e
    exact (h (a,b)).trans ((representativeIndependent a b c d e Q).trans (h (c,d)).symm)
  · intro h
    apply (throughMeaning denote P).mpr
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    apply h
    apply (graphEquality a b c d).mp
    intro x y
    exact iff_of_eq (congrFun (congrFun e x) y)

theorem numeratorExposed :
    ¬ ∃ Q : G → Prop, ∀ r : Rep, r.1.val = 2 ↔ Q (denote r) := by
  intro h
  have bad := (fractionContext (fun r => r.1.val = 2)).mp h
    ⟨2,by decide⟩ ⟨7,by decide⟩ ⟨4,by decide⟩ ⟨14,by decide⟩ (by decide)
  exact (by decide : ¬ (4:Nat) = 2) (bad.mp rfl)

/-! §34、§40（书页 46、55）。以分数乘法和取倒数作扩展试验，原文只给分数关系。
直接串联会遗漏不能取整数中项的端点。 -/
def times (x y : Pos) : Pos :=
  ⟨x.val * y.val, Nat.mul_pos x.property y.property⟩

theorem missingMiddle :
    let a : Pos := ⟨1,by decide⟩
    let b : Pos := ⟨2,by decide⟩
    graph (times b a) (times a b) a a ∧ ¬ Via (graph b a) (graph a b) a a := by
  refine ⟨rfl, ?_⟩
  rintro ⟨t,h,_⟩
  change 1 * 1 = 2 * t.val at h

  omega

def product (g h : G) : G :=
  fun x y => ∃ s : Pos, Via g h (times s x) (times s y)

theorem productGraph (a b c d : Pos) :
    product (graph a b) (graph c d) = graph (times a c) (times b d) := by
  funext x y
  apply propext
  simp only [product, Via, graph, times]
  constructor
  · rintro ⟨s,t,h,k⟩
    apply Nat.eq_of_mul_eq_mul_left s.property
    calc
      _ = d.val * (b.val * (s.val * x.val)) := by ac_rfl
      _ = d.val * (a.val * t.val) := by rw [h]
      _ = a.val * (d.val * t.val) := by ac_rfl
      _ = a.val * (c.val * (s.val * y.val)) := by rw [k]
      _ = _ := by ac_rfl
  · intro e
    refine ⟨a, times b x, ?_, ?_⟩
    · simp only [times]; ac_rfl
    · simp only [times]
      calc
        _ = b.val * d.val * x.val := by ac_rfl
        _ = a.val * c.val * y.val := e
        _ = _ := by ac_rfl

theorem inverseGraph (a b : Pos) :
    converse (graph a b) = graph b a := by
  funext x y
  exact propext eq_comm

/-- §§35、38–40。有限项可嵌套取倒数及乘法。自变量指定一对算术项。
上层只用所给的关系，下层编译只操作算术项。 -/
inductive Expr where
  | arg (i : Nat)
  | inv (e : Expr)
  | mul (e f : Expr)

def meaningOf (v : Nat → G) : Expr → G
  | .arg i => v i
  | .inv e => converse (meaningOf v e)
  | .mul e f => product (meaningOf v e) (meaningOf v f)

abbrev Terms := Nat → Term × Term

def translate (r : Terms) : Expr → Term × Term
  | .arg i => r i
  | .inv e => ((translate r e).2,(translate r e).1)
  | .mul e f => (.mul (translate r e).1 (translate r f).1,
                 .mul (translate r e).2 (translate r f).2)

def read (w : Env) (r : Term × Term) := graph (value w r.1) (value w r.2)

theorem compileExpr (w : Env) (r : Terms) (e : Expr) :
    meaningOf (fun i => read w (r i)) e = read w (translate r e) := by
  induction e with
  | arg => rfl
  | inv e h =>
    rw [meaningOf,h]; exact inverseGraph _ _
  | mul e f h k =>
    rw [meaningOf,h,k]; unfold read; rw [productGraph]
    rfl

def applied (r : Terms) (e : Expr) (x y : Term) : Mixed :=
  .atPair (translate r e).1 (translate r e).2 x y

theorem translateApplication (w : Env) (r : Terms) (e : Expr) (x y : Term) :
    meaningOf (fun i => read w (r i)) e (value w x) (value w y) ↔
      base w (eraseAtom (applied r e x y)) = true := by
  rw [compileExpr]
  exact atomProof w (applied r e x y)

theorem substituteRepresentatives (w : Env) (r t : Terms)
    (same : ∀ i, (value w (r i).1).val * (value w (t i).2).val =
      (value w (t i).1).val * (value w (r i).2).val)
    (e : Expr) (Q : G → Prop) :
    Q (read w (translate r e)) ↔ Q (read w (translate t e)) := by
  have eq : (fun i => read w (r i)) = (fun i => read w (t i)) := by
    funext i x y
    exact propext ((graphEquality _ _ _ _).mpr (same i) x y)
  rw [← compileExpr, ← compileExpr, eq]

/-- §45（书页 62）。在三个表达中，前两个是同一思想的两种语言，
第三个与前两者等外延，信念可只及前两者。这里不指定任何人的实际信念。 -/
theorem beliefGap :
    let content := fun i : Nat => decide (i < 2)
    let ext := fun _ : Nat => true
    let believed := fun i => content i = true
    (∃ Q : Bool → Prop, ∀ i, believed i ↔ Q (content i)) ∧
      ¬ ∃ Q : Bool → Prop, ∀ i, believed i ↔ Q (ext i) := by
  refine ⟨⟨fun b => b = true, fun _ => Iff.rfl⟩,?_⟩
  rintro ⟨Q,h⟩
  have bad := (h 2).mpr ((h 0).mp rfl)
  cases bad

end PhilosophyLean.AufbauUse

namespace PhilosophyLean.TractatusOperations

open PhilosophyLean.Wittgenstein PhilosophyLean.Tractatus
open PhilosophyLean.TractatusReview PhilosophyLean.TractatusTable

variable {A B I J O : Type}

/-! 4.12–4.1241（英 PDF 47–48，德 116–117）。固定所论对象和考察范围。
把“不可想象它不具有”限于所有容许世界中均有。是否还算断言，
取决于是否要求有真例也有假例。这里没有从模型本身导出该要求。 -/
theorem fixedCondition (P : (A → Bool) → Prop) (fixed : ∀ w, P w)
    (p : Formula A) (express : ∀ w, Ground p w ↔ P w) :
    Valid p ∧ ¬ Bipolar p ∧ ¬ Bipolar (.neg p) := by
  have h : Valid p := fun w => (express w).mpr (fixed w)
  refine ⟨h,?_,?_⟩
  · rintro ⟨_,w,n⟩
    exact n (h w)
  · rintro ⟨⟨w,k⟩,_⟩
    have hw : eval w p = true := h w
    simp [Ground,eval,hw] at k

theorem fixedHasTruthTable (P : (A → Bool) → Prop) (fixed : ∀ w, P w) (a : A) :
    ∃ p : Formula A, (∀ w, Ground p w ↔ P w) ∧ ¬ Bipolar p := by
  let p : Formula A := .disj (.atom a) (.neg (.atom a))
  have e : ∀ w, Ground p w ↔ P w := by
    intro w
    refine ⟨fun _ => fixed w,fun _ => ?_⟩
    unfold Ground
    simp only [p,eval]
    cases w a <;> rfl
  exact ⟨p,e,(fixedCondition P fixed p e).2.1⟩

/-! 5.101 续，英 PDF 58、德 127。先给末项分真、假，首项变化最快。
重复输入可能重复行。以下不以行数当作互异行的数量。 -/
def expand [DecidableEq A] (a : A) : List (A → Bool) → List (A → Bool)
  | [] => []
  | w::ws => setAt w a true :: setAt w a false :: expand a ws

def rows [DecidableEq A] : List A → List (A → Bool)
  | [] => [fun _ => true]
  | a::as => expand a (rows as)

theorem rowCount [DecidableEq A] (as : List A) :
    (rows as).length = 2 ^ as.length := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have step (vs : List (A → Bool)) : (expand a vs).length = vs.length * 2 := by
      induction vs with
      | nil => rfl
      | cons v vs h => simp only [expand,List.length_cons,h]; omega
    simp only [rows,step,ih,List.length_cons,Nat.pow_succ]

theorem coversRows [DecidableEq A] (as : List A) (w : A → Bool) :
    ∃ v ∈ rows as, ∀ i, i ∈ as → v i = w i := by
  induction as with
  | nil => exact ⟨_,List.Mem.head _,by simp⟩
  | cons a as ih =>
    obtain ⟨u,hu,e⟩ := ih
    have aux (ws : List (A → Bool)) (h : u ∈ ws) : setAt u a (w a) ∈ expand a ws := by
      induction h with
      | head => cases w a <;> simp [expand]
      | tail _ _ h => exact List.Mem.tail _ (List.Mem.tail _ h)
    refine ⟨_,aux _ hu,?_⟩
    intro i hi
    by_cases h : i = a
    · subst i
      simp [setAt]
    · simp [setAt,h,e i ((List.mem_cons.mp hi).resolve_left h)]

theorem sameOnRows [DecidableEq A] (as : List A) (covers : ∀ a, a ∈ as)
    (f g : (A → Bool) → Bool) :
    (∀ v ∈ rows as, f v = g v) ↔ f = g := by
  constructor
  · intro h
    funext w
    obtain ⟨v,hv,e⟩ := coversRows as w
    have ve : v = w := funext (fun a => e a (covers a))
    exact ve ▸ h v hv
  · rintro rfl _ _
    rfl

-- 5.101 与 4.442 的四格次序。函数表在 Lean 中逐点比较。
theorem twoRows :
    (rows [false,true]).map (fun w => (w false,w true)) =
    ordered.map (fun w => (w false,w true)) := by rfl

/-! 5.242–5.254（英 PDF 62–63，德 132–133）。[a,x,O′x] 给出起点和后继。
结果可再作基础，不需要把 O 当作自己的自变量。 -/
theorem leastSeries (op : A → A) (a x : A) :
    (∃ n, iterate op n a = x) ↔
    ∀ P : A → Prop, P a → (∀ y, P y → P (op y)) → P x := by
  constructor
  · rintro ⟨n,rfl⟩ P base step
    induction n with
    | zero => exact base
    | succ n ih => exact step _ ih
  · intro h
    exact h (fun y => ∃ n, iterate op n a = y) ⟨0,rfl⟩
      (fun _ ⟨n,e⟩ => ⟨n+1,congrArg op e⟩)

-- 5.253、5.254、5.43、5.44、5.512。语法深度增加不妨碍真值条件复现。
def strokes : Formula A → Nat
  | .neg p => strokes p + 1
  | _ => 0

theorem cancellation (p : Formula A) (n : Nat) (w : A → Bool) :
    strokes (iterate Formula.neg n p) = strokes p + n ∧
    eval w (iterate Formula.neg (2*n) p) = eval w p ∧
    eval w (iterate Formula.neg (2*n+1) p) = eval w (.neg p) := by
  have even : eval w (iterate Formula.neg (2*n) p) = eval w p := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.mul_succ,iterationsAdd]
      change (!(!(eval w (iterate Formula.neg (2*n) p)))) = eval w p
      rw [ih]
      cases eval w p <;> rfl
  refine ⟨?_,even,congrArg Bool.not even⟩
  clear even
  induction n with
  | zero => rfl
  | succ n h => exact congrArg Nat.succ h

/-! 5.3–5.32（英 PDF 63–64，德 133–134）。向模式代入整个命题。
不预设所得各分句能取遍独立的真假组合。 -/
def plug (base : I → Formula A) : Formula I → Formula A
  | .atom i => base i
  | .neg p => .neg (plug base p)
  | .disj p q => .disj (plug base p) (plug base q)
  | .nor p q => .nor (plug base p) (plug base q)

theorem plugTruth (base : I → Formula A) (p : Formula I) (w : A → Bool) :
    eval w (plug base p) = eval (fun i => eval w (base i)) p := by
  induction p with
  | atom => rfl
  | neg p h => simp only [plug,eval,h]
  | disj p q h k | nor p q h k => simp only [plug,eval,h,k]

theorem combinedOperation [DecidableEq I] (seed : I) (as : List I)
    (covers : ∀ i, i ∈ as) (f : (I → Bool) → Bool) (base : I → Formula A) :
    ∃ t : NTree A, ∀ w, eval w (readN t) = f (fun i => eval w (base i)) := by
  obtain ⟨u,hu⟩ := everyFiniteTruthFunction seed as covers f
  refine ⟨toN (plug base (readN u)),fun w => ?_⟩
  rw [successiveN,plugTruth,hu]

theorem dependentInputs :
    let d : Formula Bool := .disj (.atom false) (.atom true)
    let b : Bool → Formula Unit := fun i => if i then .neg (.atom ()) else .atom ()
    Bipolar d ∧ Valid (plug b d) := by
  refine ⟨⟨⟨fun _ => true,rfl⟩,⟨fun _ => false,by intro h; cases h⟩⟩,?_⟩
  intro w
  simp [Ground,plug,eval]


/-! 5.41–5.46（英 PDF 64–66，德 134–136）。把互定义写成往返。
复合式允许在任意真值语境里代换。语境的论域不包括引号内的写法。 -/
def arrow (p q : Formula A) := Formula.disj (.neg p) q

theorem crossDefinition (p q : Formula A) (w : A → Bool) :
    eval w (arrow (.neg p) q) = eval w (.disj p q) ∧
    eval w (arrow (.neg (.neg p)) q) = eval w (arrow p q) := by
  simp [arrow,eval]

theorem inContext (u v : I → Formula A) (c : Formula I)
    (eq : ∀ i w, eval w (u i) = eval w (v i)) (w : A → Bool) :
    eval w (plug u c) = eval w (plug v c) := by
  rw [plugTruth,plugTruth]
  exact congrArg (fun f => eval f c) (funext (fun i => eq i w))

theorem equalityInstance (F : O → Prop) (a : O) : (∃ x, F x ∧ x = a) ↔ F a := by
  constructor
  · rintro ⟨x,h,rfl⟩
    exact h
  · exact fun h => ⟨a,h,rfl⟩

-- 5.441、5.52，使用全部否定实例。反向逐一排除否定的真例。
theorem universalByDenial (F : I → Formula A) (w : A → Bool) :
    jointDenial (fun i => .neg (F i)) w ↔ ∀ i, Ground (F i) w := by
  refine ⟨generalToInstance F w,?_⟩
  intro h i
  have yes : eval w (F i) = true := h i
  simp [Ground,eval,yes]

-- 5.461 同一串符号作两种分组。差异表现在真值上。
theorem bracketExample :
    ∃ p q r : Formula Bool, ∃ w,
      eval w (arrow (arrow p q) r) ≠ eval w (arrow p (arrow q r)) :=
  ⟨.atom false,.atom true,.atom true,fun _ => false,by decide⟩

/-! 5.5–5.502、5.51、5.52（英 PDF 68–70，德 138–140）。
索引给出取值范围，有限表另行编成 N 树。空表采用有一给定公式时的重言式。 -/
def denyList (seed : Formula A) : List (Formula A) → Formula A
  | [] => .disj seed (.neg seed)
  | p::ps => both (.neg p) (denyList seed ps)

theorem finiteDenial (seed : Formula A) (ps : List (Formula A)) (w : A → Bool) :
    Ground (readN (toN (denyList seed ps))) w ↔ ∀ p ∈ ps, ¬ Ground p w := by
  unfold Ground
  rw [successiveN]
  induction ps with
  | nil => simp [denyList,eval]
  | cons p ps ih =>
    rw [denyList]
    change Ground (both _ _) w ↔ _
    rw [bothGround]
    simp [Ground,eval,ih]

theorem sameRange (f : I → Formula A) (g : J → Formula A)
    (forward : ∀ i, ∃ j, f i = g j) (back : ∀ j, ∃ i, g j = f i) (w : A → Bool) :
    jointDenial f w ↔ jointDenial g w := by
  constructor
  · intro h j
    obtain ⟨i,e⟩ := back j
    rw [e]
    exact h i
  · intro h i
    obtain ⟨j,e⟩ := forward i
    rw [e]
    exact h j

-- 一条生成规律可给出无限多互不相同的式子，联合否定却可收缩为一个有限式。
theorem evenSeries (p : Formula A) (w : A → Bool) :
    jointDenial (fun n => iterate Formula.neg (2*n) p) w ↔ Ground (.neg p) w := by
  have reduce : ∀ n : Nat, eval w (iterate Formula.neg (2*n) p) = eval w p :=
    fun n => (cancellation p n w).2.1
  simp [jointDenial,Ground,reduce,eval]

-- 另一条规律遍历独立原子。由前章无限尾项的反例，有限二元树不够。
theorem noTreeForAll (t : NTree Nat) :
    ¬ ∀ w, Ground (readN t) w ↔ jointDenial (fun i => .neg (.atom i)) w := by
  intro h
  apply noFiniteExpansion (readN t)
  intro w
  rw [h,universalByDenial (fun i => .atom i)]
  exact ⟨fun a i _ => a i,fun a i => a i (Nat.zero_le i)⟩

/-! 5.513（英 PDF 69，德 139）。只规定两式不能同真，还留下多个候选。
把“完全在外”解释为所有不相交者均推出该式，便得到唯一的真值条件。 -/
def Apart (p q : Formula A) := ¬ ∃ w, Ground p w ∧ Ground q w

theorem severalOpposites :
    ∃ p q r : Formula Bool, Bipolar p ∧ Bipolar q ∧ Bipolar r ∧
      Apart p q ∧ Apart p r ∧ ¬ Consequence [q] r := by
  let p : Formula Bool := .atom false
  let q := Formula.neg p
  let r := both q (.atom true)
  have h : Apart p q := by
    rintro ⟨w,a,b⟩
    change w false = true at a
    change (!w false) = true at b
    simp [a] at b
  refine ⟨p,q,r,⟨⟨fun _ => true,rfl⟩,⟨fun _ => false,by intro e; cases e⟩⟩,
    ⟨⟨fun _ => false,rfl⟩,⟨fun _ => true,by intro e; cases e⟩⟩,
    ⟨⟨fun x => x,rfl⟩,⟨fun _ => false,by intro e; cases e⟩⟩,h,?_,?_⟩
  · rintro ⟨w,a,b⟩
    exact h ⟨w,a,((bothGround _ _ _).mp b).1⟩
  · intro k
    have bad : false = true := k (fun _ => false) ⟨rfl,trivial⟩
    contradiction

theorem complementCriterion (p q : Formula A) :
    (Apart p q ∧ ∀ r, Apart p r → Consequence [r] q) ↔
      ∀ w, Ground q w ↔ Ground (.neg p) w := by
  have aux (r : Formula A) : Apart p r ↔ Consequence [r] (.neg p) := by
    rw [single_iff_inclusion]
    constructor
    · intro h w a
      have n : ¬ Ground p w := fun b => h ⟨w,b,a⟩
      simpa [Ground,eval] using n
    · rintro h ⟨w,a,b⟩
      have yes := h w b
      have hp : eval w p = true := a
      simp [Ground,eval,hp] at yes
  constructor
  · rintro ⟨d,maximal⟩ w
    have itself : Apart p (.neg p) := (aux _).mpr
      ((single_iff_inclusion _ _).mpr fun _ e => e)
    exact ⟨(single_iff_inclusion _ _).mp ((aux q).mp d) w,
      (single_iff_inclusion _ _).mp (maximal _ itself) w⟩
  · intro eq
    exact ⟨(aux q).mpr ((single_iff_inclusion _ _).mpr fun w => (eq w).mp),
      fun r d => (single_iff_inclusion _ _).mpr
        (fun w e => (eq w).mpr ((single_iff_inclusion _ _).mp ((aux r).mp d) w e))⟩

/-! 5.525–5.5321（英 PDF 70–72，德 141–142）。先分开世界和对象两个量词。 -/
theorem possibleButNoInstance :
    ∃ f : Unit → Formula Bool, ∃ w,
      (∃ x, Bipolar (f x)) ∧ jointDenial f w :=
  ⟨fun _ => .atom false,fun _ => false,
    ⟨(),⟨fun _ => true,rfl⟩,⟨fun _ => false,by intro e; cases e⟩⟩,
    fun _ e => by cases e⟩

-- 5.526 补设。把无名描述限制为在保持结构的换位下不变者。
theorem unnamedSymmetry (P : Bool → Prop) (invariant : ∀ x, P x ↔ P (!x)) :
    ¬ ∃ a, Singles P a := by
  rintro ⟨a,e,u⟩
  have k := u (!a) ((invariant a).mp e)
  cases a <;> contradiction

theorem splitWitnesses (F : O → O → Prop) :
    (∃ x y, F x y) ↔ (∃ x y, x ≠ y ∧ F x y) ∨ ∃ x, F x x := by
  constructor
  · rintro ⟨x,y,h⟩
    by_cases e : x = y
    · subst y
      exact .inr ⟨x,h⟩
    · exact .inl ⟨x,y,e,h⟩
  · rintro (⟨x,y,_,h⟩|⟨x,h⟩)
    · exact ⟨x,y,h⟩
    · exact ⟨x,x,h⟩

-- “只有 a 才可能满足”允许无实例。另加存在才得到唯一。
def noTwo (F : O → Prop) := ¬ ∃ x y, x ≠ y ∧ F x ∧ F y

theorem onlyA (F : O → Prop) (a : O) :
    (∀ x, F x → x = a) ↔ ((∃ x, F x) → F a) ∧ noTwo F := by
  constructor
  · intro h
    constructor
    · rintro ⟨x,hx⟩
      exact (h x hx) ▸ hx
    · rintro ⟨x,y,n,hx,hy⟩
      exact n ((h x hx).trans (h y hy).symm)
  · rintro ⟨ha,k⟩ x hx
    by_cases e : x = a
    · exact e
    · exact False.elim (k ⟨x,a,e,hx,ha ⟨x,hx⟩⟩)

theorem uniqueByExclusion (F : O → Prop) :
    (∃ a, Singles F a) ↔ (∃ x, F x) ∧ noTwo F := by
  constructor
  · rintro ⟨a,h,k⟩
    exact ⟨⟨a,h⟩,((onlyA F a).mp k).2⟩
  · rintro ⟨⟨x,h⟩,n⟩
    exact ⟨x,h,(onlyA F x).mpr ⟨fun _ => h,n⟩⟩

/-! 5.4733、5.515、5.5351（英 PDF 67–70、72–73，德 137–140、143）。
none 记尚无命题读法。蕴涵按两项都可判才有值的规则构造。 -/
def partialArrow (x y : Option Bool) : Option Bool := do
  let a ← x
  let b ← y
  pure (!a || b)

theorem guardNoTest (x : Option Bool) :
    (partialArrow x x = some true ↔ ∃ b, x = some b) ∧
    partialArrow x x ≠ some false := by
  cases x with
  | none => simp [partialArrow]
  | some b => cases b <;> simp [partialArrow]

theorem guardedStatement (x y : Option Bool) :
    partialArrow (partialArrow x x) (partialArrow x y) = partialArrow x y := by
  cases x with
  | none => rfl
  | some a => cases a <;> cases y <;> rfl

/-! 5.54–5.5423（英 PDF 73–74，德 143–144）。设一张表记录人的表象，
另一张表记录事实。这是检验简单读法的反例，未解释何谓相信。 -/
theorem reportNotUnary :
    ∃ w v : Bool → Bool, ¬ ∃ f : Bool → Bool, ∀ p, eval v p = f (eval w p) := by
  refine ⟨fun _ => true,fun i => i,?_⟩
  rintro ⟨f,h⟩
  have u : false = f true := h (.atom false)
  have k : true = f true := h (.atom true)
  exact Bool.noConfusion (u.trans k.symm)

theorem reportingMap (f : I → A) (v : I → Bool) (w : A → Bool) :
    (∀ p, eval w (recode f p) = eval v p) ↔ ∀ i, w (f i) = v i := by
  constructor
  · exact fun h i => h (.atom i)
  · exact projectionTruth f w v

-- 5.5423。三个布尔坐标依次记面、列、行。检验相反深度指定均保留邻接。
def adjacent (p q : Bool × Bool × Bool) :=
  (p.1 ≠ q.1 ∧ p.2 = q.2) ∨
  (p.1 = q.1 ∧ ((p.2.1 ≠ q.2.1 ∧ p.2.2 = q.2.2) ∨
     (p.2.1 = q.2.1 ∧ p.2.2 ≠ q.2.2)))

def reverseDepth (p : Bool × Bool × Bool) := (!p.1,p.2)

theorem cubeAmbiguity (p q : Bool × Bool × Bool) :
    (adjacent (reverseDepth p) (reverseDepth q) ↔ adjacent p q) ∧
    (reverseDepth p).1 ≠ p.1 := by
  cases hp : p.1 <;> cases hq : q.1 <;> simp [adjacent,reverseDepth,hp,hq]

-- 5.55–5.5571（英 PDF 74–76，德 144–146）。给出每个位置都起作用的 n 元关系。
theorem arbitraryArity (n : Nat) (i : Fin n) :
    ∃ x y : Fin n → Bool, x i ≠ y i ∧ (∀ j, j ≠ i → x j = y j) ∧
      (∀ j, x j = true) ∧ ¬ ∀ j, y j = true := by
  obtain ⟨u,d,k⟩ := varyOne (fun _ => true) i
  exact ⟨fun _ => true,u,Ne.symm d,fun j h => (k j h).symm,fun _ => rfl,fun h => d (h i)⟩

-- 5.6–5.641（英 PDF 76–77，德 146–148）。只处理世界内未命名项目。
theorem hiddenCoordinate [DecidableEq A] (name : I → A) (x : A) (w : A → Bool) :
    (∃ u, u x ≠ w x ∧ ∀ p, eval u (recode name p) = eval w (recode name p)) ↔
      ¬ ∃ i, name i = x := by
  constructor
  · rintro ⟨u,d,h⟩ ⟨i,e⟩
    subst x
    exact d ((limitsOfVocabulary name u w).mp h i)
  · intro missing
    obtain ⟨u,d,k⟩ := varyOne w x
    exact ⟨u,d,(limitsOfVocabulary name u w).mpr
      (fun i => k _ (fun e => missing ⟨i,e⟩))⟩

end PhilosophyLean.TractatusOperations

namespace PhilosophyLean.AufbauSystem

open PhilosophyLean.Aufbau PhilosophyLean.AufbauArithmetic PhilosophyLean.Wittgenstein
open PhilosophyLean.AufbauUse

variable {W A B E : Type}

/-- §§43、45，书页 59、62。两句的非信念部分都容许同外延替换。 -/
theorem humanMatrices (human : A → E → Prop) (mortal : E → Prop) (i j : A)
    (eq : ∀ x, human i x ↔ human j x) :
    ((∀ x, human i x → mortal x) ↔ (∀ x, human j x → mortal x)) ∧
    ((∃ x, human i x) ↔ (∃ x, human j x)) :=
  ⟨⟨fun h x p => h x ((eq x).mpr p),fun h x p => h x ((eq x).mp p)⟩,
   ⟨fun ⟨x,h⟩ => ⟨x,(eq x).mp h⟩,fun ⟨x,h⟩ => ⟨x,(eq x).mpr h⟩⟩⟩

/-- §§43、45。前两种表述同义。设存在信念只看意义，而全称信念报告受
用语影响。这个人为反模型说明两个报告各需同义替换检验。 -/
theorem separateBeliefs :
    let sense := fun i : Nat => decide (i < 2)
    let universal := fun i : Nat => i = 0
    let existential := fun i => sense i = true
    (∃ R : Bool → Prop, ∀ i, existential i ↔ R (sense i)) ∧
    ¬ ∃ R : Bool → Prop, ∀ i, universal i ↔ R (sense i) := by
  refine ⟨⟨fun x => x = true,fun _ => Iff.rfl⟩,?_⟩
  intro h
  have bad : (1 : Nat) = 0 :=
    ((throughMeaning _ _).mp h 0 1 (by rfl)).mp rfl
  contradiction

/-! 第三部 B，§§46–48，书页 64–67。W 汇集情形和自由变元的赋值。
把高层原子当作基本事态。下式右侧要求同一个低层公式适用于所有赋值。
用经典选择同时挑出公式只得到存在性，未提供寻找这些公式的算法。 -/
theorem elementaryCriterion (v : Vocabulary W A) (u : Vocabulary W B) :
    ReducibleTo (joint v u) u ↔
    ∀ a, ∃ q : Formula B, ∀ w, v w a = true ↔ eval (u w) q = true := by
  constructor
  · intro red a
    obtain ⟨q,h⟩ := red (.atom (.inl a))
    refine ⟨q,fun w => ?_⟩
    have e : v w a = eval (u w) q := h w
    rw [e]
  · intro h
    let d : Constitution v u := {
      rule := fun a => Classical.choose (h a)
      correct := by
        intro w a
        have t := Classical.choose_spec (h a) w
        cases e : v w a <;> cases f : eval (u w) (Classical.choose (h a)) <;>
          simp_all only [Bool.false_eq_true, iff_false, iff_true, not_true_eq_false,
            not_false_eq_true] }
    exact commonBasis d ⟨Formula.atom,fun _ _ => rfl⟩

/-- §48，书页 67。两个布尔位分别选直接或间接接触、升温或降温。
每个原子指在该种接触下会有这种变化，两个物体只需有一个变化。
故“从未接触过”不为四个否定提供证据。 -/
def equilibriumRule (p : E × E) : Formula ((E × E) × Bool × Bool) :=
  .nor (.disj (.atom (p,false,false)) (.atom (p,false,true)))
       (.disj (.atom (p,true,false)) (.atom (p,true,true)))

theorem equilibriumTest (u : (E × E) × Bool × Bool → Bool) (p : E × E) :
    eval u (equilibriumRule p) = true ↔ ∀ i j, u (p,i,j) = false := by
  have flip (b : Bool) : (!b) = true ↔ b = false := by cases b <;> decide
  have neither (a b : Bool) : (a || b) = false ↔ a = false ∧ b = false :=
    by cases a <;> cases b <;> decide
  simp only [equilibriumRule, eval, flip, neither]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩ i j
    cases i <;> cases j
    · exact a
    · exact b
    · exact c
    · exact d
  · intro h
    exact ⟨⟨h _ _,h _ _⟩,h _ _,h _ _⟩

/-- §49，书页 67。次序只模拟一种通常的认知路径，数字不是实际时刻。 -/
def mark (s p : W → Prop) (i j : Nat) := (∀ w, s w → p w) ∧ i < j

theorem instrumentPriority (s p : W → Prop) (i j : Nat)
    (reading : ∀ w, s w ↔ p w) (prior : i < j) :
    mark s p i j ∧ (∀ w, p w → s w) ∧ ¬ mark p s j i :=
  ⟨⟨fun w => (reading w).mp, prior⟩, fun w => (reading w).mpr,
   fun rev => Nat.lt_asymm prior rev.2⟩

/-! §49，书页 68–69。取“连结”的一种特例，任一标志出现即可。
空列用矛盾式表示。逐个可靠只防误认，须另证整列不漏。 -/
def someSign (b : B) : List B → Formula B
  | [] => .nor (.atom b) (.neg (.atom b))
  | i :: tail => .disj (.atom i) (someSign b tail)

theorem signTest (b : B) (v : B → Bool) (signs : List B) :
    eval v (someSign b signs) = true ↔ ∃ i, i ∈ signs ∧ v i = true := by
  induction signs with
  | nil => cases h : v b <;> simp [someSign,eval,h]
  | cons i t ih => simp [someSign,eval,ih]

theorem perfectExactlyWhenCovered (b : B) (u : Vocabulary W B) (p : W → Prop)
    (signs : List B) (sound : ∀ w i, i ∈ signs → u w i = true → p w) :
    (∀ w, p w ↔ eval (u w) (someSign b signs) = true) ↔
    (∀ w, p w → ∃ i, i ∈ signs ∧ u w i = true) := by
  constructor
  · exact fun h w hw => (signTest b _ signs).mp ((h w).mp hw)
  · intro h w
    rw [signTest]
    exact ⟨h w,fun ⟨i,hi,hv⟩ => sound w i hi hv⟩

/-- §49。全体自然数编号的原子各自充分、合计无遗漏，也未必有有限命题公式。
沿用前面证明的公式只读有限位置定理。量化语言不受这个反例约束。 -/
theorem noFinitePerfectSign :
    ¬ ∃ q : Formula Nat, ∀ w : Nat → Bool, (∃ i, w i = true) ↔ eval w q = true := by
  rintro ⟨q,hq⟩
  obtain ⟨n,limit⟩ := PhilosophyLean.TractatusReview.bounded q
  let z := fun _ : Nat => false
  let t := fun i => decide (i = n)
  have same : eval z q = eval t q :=
    limit z t (fun i hi => by simp [z,t,Nat.ne_of_lt hi])
  obtain ⟨_,bad⟩ := (hq z).mpr (same.trans ((hq t).mp ⟨n,by simp [t]⟩))
  contradiction

/-- §49。用既有查询语言把“并非所有标志都缺席”写成带量词的公式。
这恰好能处理刚才的反例，仍需能统一指称和量化这些标志。 -/
theorem quantifiedPerfectSign (v : Nat → Bool) :
    holds v (.neg (.every fun i : Nat => .neg (.matrix (.atom i)))) ↔
    ∃ i, v i = true := by
  change (¬ ∀ i, ¬ v i = true) ↔ ∃ i, v i = true
  constructor
  · intro h
    exact Classical.byContradiction (fun n => h (fun i e => n ⟨i,e⟩))
  · exact fun ⟨i,e⟩ no => no i e

/-- §§50–51，书页 69–70。把“这个有眼镜纹的动物是眼镜蛇”处理为带限制
的蕴涵。遵守鉴别规则的赋值上保真，未受限制时原句可假，回译式恒真。 -/
theorem cobraTranslation :
    let claim : Formula Bool := .disj (.neg (.atom false)) (.atom true)
    let tr := fun _ : Bool => Formula.atom false
    (∀ u : Bool → Bool, u false = u true →
        eval u claim = eval u (replaceAtoms tr claim)) ∧
    (∃ u, eval u claim = false) ∧
    (∀ u, eval u (replaceAtoms tr claim) = true) := by
  dsimp
  refine ⟨?_,⟨fun i => !i,rfl⟩,?_⟩
  · intro u e
    simp [replaceAtoms,eval,e]
  · intro u
    cases h : u false <;> simp [replaceAtoms,eval,h]

/-- §§52–53，书页 71–73。区分科学谓词和语言外的任意谓词。
若两个情形有相同的低层表达资料，能在这套资料上构造的谓词不能区分它们。
若允许任意谓词就可用单点性质区分。 -/
theorem angerContexts (v : Vocabulary W A) (u : Vocabulary W B)
    (red : ReducibleTo v u) {x y : W} (eq : ∀ i, u x i = u y i) (diff : x ≠ y) :
    (∀ a, v x a = v y a) ∧ ∃ P : W → Prop, P x ∧ ¬ P y := by
  refine ⟨?_,⟨fun w => x = w,rfl,diff⟩⟩
  intro a
  obtain ⟨q,h⟩ := red (.atom a)
  exact (h x).trans ((congrArg (fun k => eval k q) (funext eq)).trans (h y).symm)

/-! §§54–56，书页 74–77。首位表示曾有心理创作活动，次位表示保存条件。
文献存在需要创作，仍可能在同样发生创作时有不同的保存结果。
这里只考察“发生过创作”这条心理资料，并未穷尽所有可能的心理资料。 -/
def creation : Vocabulary (Bool × Bool) Unit := fun w _ => w.1
def survivingRecord : Vocabulary (Bool × Bool) Unit := fun w _ => w.1 && w.2

theorem recordNeedsMore :
    (∀ w, survivingRecord w () = true → creation w () = true) ∧
    ¬ ReducibleTo survivingRecord creation := by
  refine ⟨fun w h => ?_,?_⟩
  · exact (Bool.and_eq_true _ _ |>.mp h).1
  · exact obstruction (u := (true,false)) (v := (true,true)) (fun _ => rfl) () (by decide)

/-- §§55–56。若每个所需的文献特征也有心理层定义，先联结两类规则，
再合成，即能消去文献词项。此证明没有把精神对象解释为心理部分的总和。 -/
theorem removeDocuments {g : Vocabulary W A} {mind : Vocabulary W B}
    {docs : Vocabulary W E} (explain : Constitution g (joint mind docs))
    (recode : Constitution docs mind) : ReducibleTo g mind :=
  yieldsReduction (composeRules explain (joinedRules ⟨Formula.atom,fun _ _ => rfl⟩ recode))

/-- §57，书页 77–79。若容许全部性质，脑过程的对应映射恰在不合并心理状态时
支持每个心理性质的外延回译。这里未限制谓词的科学可表述性。 -/
theorem brainCriterion (f : A → B) :
    (∀ P : A → Prop, ∃ Q : B → Prop, ∀ x, P x ↔ Q (f x)) ↔
    (∀ x y, f x = f y → x = y) := by
  constructor
  · intro allP x y e
    exact ((throughMeaning f (fun a => x = a)).mp (allP _) x y e).mp rfl
  · intro inj P
    apply (throughMeaning f P).mpr
    intro x y e
    rw [inj x y e]

/-- §§58–60，书页 79–82。按作者的通常认识次序建模，身体层隔开
自我心理与他人心理。因而合并二者会破坏这套严格分层。 -/
theorem psychicLevels (own body other spirit : Nat)
    (h : own < body) (k : body < other) (l : other < spirit) :
    own < spirit ∧ own ≠ other ∧ ¬ (body < own ∨ other < body) := by
  have split := Nat.lt_trans h k
  exact ⟨Nat.lt_trans split l, Nat.ne_of_lt split,
    fun rev => rev.elim (Nat.lt_asymm h) (Nat.lt_asymm k)⟩

end PhilosophyLean.AufbauSystem

namespace PhilosophyLean.TractatusExponent

open PhilosophyLean.Wittgenstein PhilosophyLean.Tractatus PhilosophyLean.TractatusOperations

variable {A I : Type}

/-! 6.001–6.01（英 PDF 77–78，德 148）。把 η̄ 限于一批已有的 N 树。
将运算样式的每个叶位替成相应的树。这里不能把整族的 N 一概化成二元树。 -/
def graft (base : I → NTree A) : NTree I → NTree A
  | .leaf i => base i
  | .deny l r => .deny (graft base l) (graft base r)

theorem transition (base : I → NTree A) (t : NTree I) (w : A → Bool) :
    eval w (readN (graft base t)) = eval (fun i => eval w (readN (base i))) (readN t) := by
  induction t with
  | leaf => rfl
  | deny l r hl hr => simp only [graft,readN,eval,hl,hr]

theorem finiteTransition [DecidableEq I] (base : I → NTree A) (seed : I) (is : List I)
    (covers : ∀ i, i ∈ is) (f : (I → Bool) → Bool) :
    ∃ pattern : NTree I, ∀ w,
      eval w (readN (graft base pattern)) = f (fun i => eval w (readN (base i))) := by
  obtain ⟨t,h⟩ := everyFiniteTruthFunction seed is covers f
  exact ⟨t, fun w => (transition base t w).trans (h _)⟩

-- 按照展开后的书写逐一计 N 出现次数。复制同一输入的两个位置均计入。
def occurrences : NTree A → Nat
  | .leaf _ => 0
  | .deny l r => occurrences l + occurrences r + 1

def repeatInput (t : NTree A) := NTree.deny t t

theorem expandedCount (t : NTree A) (n : Nat) :
    occurrences (iterate repeatInput n t) + 1 = (occurrences t + 1) * 2^n := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc,← ih]
    change occurrences (iterate repeatInput n t) + occurrences (iterate repeatInput n t) + 1 + 1 = _
    rw [Nat.mul_two, Nat.add_right_comm (occurrences (iterate repeatInput n t)) _ 1, Nat.add_assoc (_ + 1) _ 1]

theorem returnTable (t : NTree A) (n : Nat) (w : A → Bool) :
    eval w (readN (iterate repeatInput (n+2) t)) =
      eval w (readN (iterate repeatInput n t)) ∧
    occurrences (iterate repeatInput n t) < occurrences (iterate repeatInput (n+2) t) := by
  let u := iterate repeatInput n t
  change eval w (readN (repeatInput (repeatInput u))) = eval w (readN u) ∧
    occurrences u < occurrences (repeatInput (repeatInput u))
  constructor
  · simp only [repeatInput,readN,nor_encodes_negation,eval]
    cases eval w (readN u) <;> rfl
  · have grows (s : NTree A) : occurrences s < occurrences (repeatInput s) :=
      Nat.lt_succ_of_le (Nat.le_add_right (occurrences s) (occurrences s))
    exact Nat.lt_trans (grows u) (grows (repeatInput u))

/-! 6.02–6.03（英 PDF 78，德 148–149）。以自然数作外部索引。
固定起点，指数可从值唯一确定，等价于起点无前项且后继在可达项上可消去。
后一条件不要求运算在整个域上可消去。 -/
def Recover (op : A → A) (x : A) :=
  ∀ m n, iterate op m x = iterate op n x → m = n

theorem recoverCriterion (op : A → A) (x : A) :
    Recover op x ↔
    (∀ n, op (iterate op n x) ≠ x) ∧
    (∀ m n, op (iterate op m x) = op (iterate op n x) →
      iterate op m x = iterate op n x) := by
  constructor
  · intro recov
    refine ⟨fun n h => Nat.succ_ne_zero n (recov (n+1) 0 h), ?_⟩
    intro m n h
    rw [Nat.succ.inj (recov (m+1) (n+1) h)]
  · rintro ⟨fresh, cancel⟩ m n h
    induction m generalizing n with
    | zero =>
      cases n with
      | zero => rfl
      | succ n => exact False.elim (fresh n h.symm)
    | succ m ih =>
      cases n with
      | zero => exact False.elim (fresh m h)
      | succ n => exact congrArg Nat.succ (ih n (cancel m n h))

theorem recoverSyntax (t : NTree A) : Recover repeatInput t := by
  apply (recoverCriterion _ _).mpr
  constructor
  · intro n hit
    have more (k : Nat) : occurrences t ≤ occurrences (iterate repeatInput k t) := by
      induction k with
      | zero => exact Nat.le_refl _
      | succ k ih =>
        rw [iterate,repeatInput,occurrences]
        exact Nat.le_trans ih (Nat.le_succ_of_le (Nat.le_add_right _ _))
    have lt : occurrences t < occurrences (repeatInput (iterate repeatInput n t)) :=
      Nat.lt_succ_of_le (Nat.le_trans (more n) (Nat.le_add_right _ _))
    exact Nat.ne_of_lt lt (congrArg occurrences hit.symm)
  · intro m n e
    exact (NTree.deny.inj e).1

-- 后继本身可逆仍不足够。循环会让起点再次出现。
theorem reversibleCycle :
    (∀ a b : Bool, (!a) = (!b) → a = b) ∧
    (∀ b : Bool, ¬ Recover Bool.not b) := by
  constructor
  · intro a b
    cases a <;> cases b <;> decide
  · intro b h
    exact (recoverCriterion _ _).mp h |>.1 1 (by cases b <;> rfl)

theorem repeatedTail (op : A → A) (x : A) {r d : Nat}
    (cycle : iterate op (r+d) x = iterate op r x) (k : Nat) :
    iterate op (r+d+k) x = iterate op (r+k) x := by
  rw [iterationsAdd,iterationsAdd op r k,cycle]

-- 6.022。以可代入任一同类型运算的等式重建一种“通式”读法。
theorem exponentTest (m n : Nat) :
    (∀ (op : Nat → Nat) x, iterate op m x = iterate op n x) ↔ m = n := by
  constructor
  · intro h
    have evalSucc (k : Nat) : iterate Nat.succ k 0 = k := by
      induction k with
      | zero => rfl
      | succ k hk => exact congrArg Nat.succ hk
    exact (evalSucc m).symm.trans ((h Nat.succ 0).trans (evalSucc n))
  · rintro rfl _ _
    rfl

/-! 5.501 第三类描述与 6.001。给定真值表循环，不要求公式字面重复。
条件只要求整张真值表相同的两项经这一步后仍同表。重复区间长度须为正。 -/
def PreservesTables (op : Formula A → Formula A) :=
  ∀ p q, (∀ w, eval w p = eval w q) → ∀ w, eval w (op p) = eval w (op q)

theorem finiteCycle (op : Formula A → Formula A) (p : Formula A)
    (pres : PreservesTables op) {r d : Nat} (pos : 0 < d)
    (loop : ∀ w, eval w (iterate op (r+d) p) = eval w (iterate op r p))
    (w : A → Bool) :
    jointDenial (fun n => iterate op n p) w ↔
      jointDenial (fun i : Fin (r+d) => iterate op i.val p) w := by
  constructor
  · exact fun all i => all i.val
  · intro front n
    have periodic (k : Nat) : ∀ v, eval v (iterate op (r+d+k) p) = eval v (iterate op (r+k) p) := by
      induction k with
      | zero => exact loop
      | succ k ih => exact pres _ _ ih
    induction n using Nat.strongInductionOn with
    | ind n ih =>
      by_cases small : n < r+d
      · exact front ⟨n,small⟩
      · let k := n - (r+d)
        have step : n = r+d+k := (Nat.add_sub_of_le (Nat.le_of_not_lt small)).symm
        have prior : r+k < n := by
          calc
            r+k < r+d+k := Nat.add_lt_add_right (Nat.lt_add_of_pos_right pos) k
            _ = n := step.symm
        intro hit
        apply ih (r+k) prior
        change eval w (iterate op n p) = true at hit
        rw [step,periodic] at hit
        exact hit

-- 5.51。单项 N 的系列在前两项已穷尽两种相反的真值。
theorem noDenialOfOrbit (p : Formula A) (w : A → Bool) :
    ¬ jointDenial (fun n => iterate Formula.neg n p) w := by
  have pres : PreservesTables (A := A) Formula.neg := fun _ _ e w => congrArg Bool.not (e w)
  have loop : ∀ v, eval v (iterate Formula.neg (0+2) p) = eval v (iterate Formula.neg 0 p) :=
    fun v => (cancellation p 1 v).2.1
  intro denial
  have pair := (finiteCycle _ _ pres (r := 0) (d := 2) (by decide) loop w).mp denial
  cases e : eval w p with
  | true => exact pair ⟨0,by decide⟩ e
  | false => exact pair ⟨1,by decide⟩ (congrArg Bool.not e)

-- 若后继可以检查写法，初两项同表并不能保证后续同表。
def inspectSigns : Formula Unit → Formula Unit
  | .atom a => .neg (.neg (.atom a))
  | _ => .neg (.atom ())

theorem shapeSensitive :
    let p : Formula Unit := .atom ()
    let w : Unit → Bool := fun _ => false
    (∀ v, eval v (iterate inspectSigns 1 p) = eval v p) ∧
    ¬ PreservesTables inspectSigns ∧
    (jointDenial (fun _ : Fin 1 => p) w ∧ ¬ jointDenial (fun n => iterate inspectSigns n p) w) := by
  intro p w
  have same (v : Unit → Bool) : eval v (iterate inspectSigns 1 p) = eval v p := by
    change (!(!v ())) = v ()
    cases v () <;> rfl
  refine ⟨same, ?_, fun _ h => Bool.false_ne_true h, fun all => all 2 rfl⟩
  intro respect
  exact Bool.false_ne_true (respect _ _ same w).symm

/-! 6.1–6.1203。真值表的全部行取决于公式中出现的原子。
列表保留重现的标记，由一份赋值给它们同一真值。 -/
def letters : Formula A → List A
  | .atom a => [a]
  | .neg p => letters p
  | .disj p q | .nor p q => letters p ++ letters q

theorem usesLetters (p : Formula A) (u v : A → Bool)
    (h : ∀ i ∈ letters p, u i = v i) : eval u p = eval v p := by
  induction p with
  | atom a => exact h a (List.Mem.head _)
  | neg p ih => exact congrArg Bool.not (ih h)
  | disj p q hp hq | nor p q hp hq =>
    have l := hp (fun i hi => h i (List.mem_append_of_mem_left _ hi))
    have r := hq (fun i hi => h i (List.mem_append_of_mem_right _ hi))
    simp only [eval,l,r]

def test [DecidableEq A] (p : Formula A) :=
  (rows (letters p)).all (fun w => eval w p)

theorem testExactly [DecidableEq A] (p : Formula A) : test p = true ↔ Valid p := by
  unfold test
  rw [List.all_eq_true]
  constructor
  · intro h w
    obtain ⟨u,hu,e⟩ := coversRows (letters p) w
    exact (usesLetters p u w e).symm.trans (h u hu)
  · exact fun h w _ => h w

-- 有限观察若从未记录某个原子的假例，它与重言式仍可能给出同一记录。
theorem observations (a : A) (seen : List (A → Bool)) (yes : ∀ w ∈ seen, w a = true) :
    let p : Formula A := .atom a
    let t : Formula A := .disj p (.neg p)
    (∀ w ∈ seen, eval w p = eval w t) ∧ Valid t ∧ ¬ Valid p := by
  intro p t
  have valid : Valid t := (extremes p).1
  exact ⟨fun w hw => (yes w hw).trans (valid w).symm, valid,
    fun all => Bool.false_ne_true (all (fun _ => false))⟩

-- 6.1201–6.1202，同时给出肯定前件与矛盾式两种检查方法。
theorem counterRows (p q : Formula A) :
    Consequence [p] q ↔ Impossible (both p (.neg q)) := by
  rw [single_iff_inclusion]
  constructor
  · intro h w c
    obtain ⟨hp,hnq⟩ := (bothGround _ _ _).mp c
    exact (extremes q).2 w ((bothGround _ _ _).mpr ⟨h w hp,hnq⟩)
  · intro imp w hp
    cases e : eval w q with
    | true => exact e
    | false => exact False.elim (imp w ((bothGround _ _ _).mpr ⟨hp,congrArg Bool.not e⟩))

theorem threeExamples (p q : Formula A) (f : I → Formula A) (a : I) :
    Valid (.neg (both p (.neg p))) ∧
    Valid (arrow (both (arrow p q) p) q) ∧
    ∀ w, jointDenial (fun i => .neg (f i)) w → Ground (f a) w := by
  refine ⟨?_,(consequenceAsTautology _ _).mp ?_,fun w h => generalToInstance f w h a⟩
  · intro w
    have no := (extremes p).2 w
    cases e : eval w (both p (.neg p)) with
    | true => exact False.elim (no e)
    | false => exact congrArg Bool.not e
  · apply (single_iff_inclusion _ _).mpr
    intro w pair
    obtain ⟨cond,hp⟩ := (bothGround _ _ _).mp pair
    change eval w p = true at hp
    change ((!eval w p) || eval w q) = true at cond
    rw [hp] at cond
    exact cond

-- 德 PDF 151 图五、英 81 图一。图上 q 在左，p 在右，表仍按 p、q 排列。
theorem diagram :
    let p : Formula Bool := .atom false
    let q : Formula Bool := .atom true
    let col := TractatusTable.col
    col (arrow p q) = [true,true,false,true] ∧
    col (both p q) = [true,false,false,false] ∧
    col (.neg (both p (.neg q))) = [true,true,false,true] ∧
    col (.neg (both p (.neg p))) = [true,true,true,true] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-! 6.1231 的“对所有对象都成立”与“在每个容许世界都成立”。
给定一个非空域，每一对象各有一个可变条件。 -/
theorem forAllAtOneWorld (a : I) :
    let every := fun w : I → Bool => jointDenial (fun i => .neg (.atom i)) w
    (∃ v, every v) ∧ (∃ w, ¬ every w) ∧
    (∀ w : I → Bool, jointDenial
      (fun i => .neg (.disj (.atom i) (.neg (.atom i)))) w) := by
  intro every
  refine ⟨⟨fun _ => true,fun _ h => Bool.false_ne_true h⟩,
    ⟨fun _ => false,fun h => h a rfl⟩, ?_⟩
  intro w
  exact (universalByDenial _ w).mpr (fun i => (extremes (.atom i)).1 w)

-- 6.126。演算的起点与每次所用规则各须保证重言性。
inductive Derived (base : Formula A → Prop) (step : Formula A → Formula A → Prop) :
    Formula A → Prop where
  | start {p} : base p → Derived base step p
  | next {p q} : Derived base step p → step p q → Derived base step q

theorem proofPreserves (base : Formula A → Prop) (step : Formula A → Formula A → Prop)
    (init : ∀ p, base p → Valid p)
    (safe : ∀ p q, step p q → Consequence [p] q)
    (q : Formula A) (d : Derived base step q) : Valid q := by
  induction d with
  | start h => exact init _ h
  | next _ h ih => exact fun w => safe _ _ h w ⟨ih w,trivial⟩

-- 6.1271。先作有限合取的语义判准，再取任一结论。空表用排中式。
def product (p : Formula A) : List (Formula A) → Formula A
  | [] => .disj p (.neg p)
  | q :: qs => both q (product p qs)

theorem productGround (p : Formula A) (ps : List (Formula A)) (w : A → Bool) :
    Ground (product p ps) w ↔ CommonGround ps w := by
  induction ps with
  | nil => exact ⟨fun _ => trivial,fun _ => (extremes p).1 w⟩
  | cons q qs ih =>
    rw [product,bothGround,ih]
    rfl

theorem onePremise (seed : Formula A) (ps : List (Formula A)) (q : Formula A) :
    Consequence ps q ↔ Consequence [product seed ps] q := by
  rw [single_iff_inclusion]
  exact ⟨fun h w a => h w ((productGround _ _ _).mp a),
    fun h w a => h w ((productGround _ _ _).mpr a)⟩

/-! 6.211–6.241（英 PDF 84–85，德 155–156）。
另写一种有限运算记号。先后施行与整段重复的构造各自给出执行规则。
指数由记号递归算出，执行是否等同于按此指数反复操作须另证。 -/
inductive Script where
  | idle
  | stroke
  | chain (first second : Script)
  | power (block : Script) (times : Nat)

def amount : Script → Nat
  | .idle => 0
  | .stroke => 1
  | .chain s t => amount s + amount t
  | .power s k => amount s * k

def run (op : A → A) : Script → A → A
  | .idle, x => x
  | .stroke, x => op x
  | .chain s t, x => run op t (run op s x)
  | .power s k, x => iterate (run op s) k x

theorem normalize (s : Script) (op : A → A) (x : A) :
    run op s x = iterate op (amount s) x := by
  induction s generalizing x with
  | idle | stroke => rfl
  | chain s t hs ht => rw [run,ht,hs,amount,iterationsAdd]
  | power s k hs =>
    rw [run,amount,iterationsMultiply]
    induction k with
    | zero => rfl
    | succ k hk => rw [iterate,hs,hk]; rfl

-- 只允许一次代入一处，所处层数任意。语境不查看原式的字形。
inductive Frame where
  | hole
  | before (c : Frame) (t : Script)
  | after (s : Script) (c : Frame)
  | loop (c : Frame) (k : Nat)

def fill : Frame → Script → Script
  | .hole, s => s
  | .before c t, s => .chain (fill c s) t
  | .after t c, s => .chain t (fill c s)
  | .loop c k, s => .power (fill c s) k

theorem sameAmount (s t : Script) (h : amount s = amount t) (c : Frame) :
    amount (fill c s) = amount (fill c t) := by
  induction c with
  | hole => exact h
  | before c u hc | after u c hc | loop c k hc => simp only [fill,amount,hc]

theorem interchangeable (s t : Script) :
    (∀ (c : Frame) (op : Nat → Nat) x,
      run op (fill c s) x = run op (fill c t) x) ↔ amount s = amount t := by
  constructor
  · intro h
    apply (exponentTest _ _).mp
    intro op x
    rw [← normalize,← normalize]
    exact h .hole op x
  · intro e c op x
    rw [normalize, normalize, sameAmount s t e c]

-- 6.211。以运算前后所满足的外部条件代表应用中的两次事实陈述。
theorem appliedEquality (s t : Script) (e : amount s = amount t) (c : Frame)
    (op : A → A) (x : A) (fact : A → Prop) :
    fact (run op (fill c s) x) ↔ fact (run op (fill c t) x) := by
  rw [normalize,normalize,sameAmount s t e c]

-- 6.231、6.241。把作两次当成一步再重复两次，展开后改去分组。
theorem twoByTwo (op : A → A) (x : A) :
    let one := Script.stroke
    let two := Script.chain one one
    let four := Script.chain (Script.chain two one) one
    run op (.power one (2*2)) x = run op (.power (.power one 2) 2) x ∧
    run op (.power (.power one 2) 2) x = run op (.chain two two) x ∧
    run op (.chain two two) x = run op four x ∧
    run op four x = run op (.power one 4) x := by
  intro one two four
  exact ⟨iterationsMultiply op 2 2 x,rfl,rfl,rfl⟩

-- 单在循环运算上，即使允许所有这些语境，也无法分清零次和两次。
theorem fixedOperationFails :
    let twice := Script.power .stroke 2
    amount .idle ≠ amount twice ∧
    ∀ (c : Frame) (b : Bool), run Bool.not (fill c .idle) b = run Bool.not (fill c twice) b := by
  intro twice
  refine ⟨by decide,?_⟩
  intro c
  induction c with
  | hole => intro b; cases b <;> rfl
  | before c u h => intro b; simp only [fill,run,h]
  | after u c h => intro b; simp only [fill,run,h]
  | loop c k h =>
    intro b
    simp only [fill,run]
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate,h,ih]; rfl

end PhilosophyLean.TractatusExponent

namespace PhilosophyLean.AufbauBasis

open PhilosophyLean.Aufbau PhilosophyLean.AufbauArithmetic PhilosophyLean.AufbauSystem
open PhilosophyLean.Carnap PhilosophyLean.Wittgenstein

variable {W A B C D E F H I J M P U V X Y Z : Type}

/-! III C 1, §§61–62；回看 §§49、55、57。第一份 PDF 94–95，书页 83–84。
E 是候选载体。一个元素进入关系域只需以任一方向参加某个基本关系。
这只刻画正文在 §75 选定的关系方案，未断言逻辑上只能用关系。 -/
def occurs (r : I → Rel E) (x : E) := ∃ i, Field (r i) x

def onSupport (r : I → Rel E) (i : I) : Rel {x // occurs r x} :=
  fun x y => r i x.val y.val

theorem recoverEndpoints (r : I → Rel E) :
    (∀ i x y, r i x y →
      ∃ a b : {x // occurs r x}, a.val = x ∧ b.val = y ∧ onSupport r i a b) ∧
    (∀ a : {x // occurs r x}, ∃ i, Field (onSupport r i) a) := by
  constructor
  · intro i x y edge
    exact ⟨⟨x, i,y,Or.inl edge⟩, ⟨y,i,x,Or.inr edge⟩, rfl, rfl, edge⟩
  · rintro ⟨x,i,y,h|h⟩
    · exact ⟨i,⟨y,i,x,Or.inr h⟩,Or.inl h⟩
    · exact ⟨i,⟨y,i,x,Or.inl h⟩,Or.inr h⟩

/-- 同一元素域可承载方向不同的关系。只给出域，无法据此选出原来的有序对。 -/
theorem fieldForgetsDirection :
    let r := fun x y : Bool => x = false ∧ y = true
    (∀ x, Field r x ∧ Field (converse r) x) ∧ r ≠ converse r := by
  dsimp
  constructor
  · intro x
    cases x
    · exact ⟨⟨true, Or.inl ⟨rfl,rfl⟩⟩, ⟨true, Or.inr ⟨rfl,rfl⟩⟩⟩
    · exact ⟨⟨false, Or.inr ⟨rfl,rfl⟩⟩, ⟨false, Or.inl ⟨rfl,rfl⟩⟩⟩
  · intro eq
    have h := (iff_of_eq (congrFun (congrFun eq false) true)).mp ⟨rfl,rfl⟩
    exact Bool.noConfusion h.1

/-- §62 第三例。把世界线上的点映到时空点。断言能沿这个投影下降，
恰要求所有映到同一点的世界点都给它同一个真值。 -/
theorem projectWorldPoints (place : A → B) (coincides : Rel A)
    (same : ∀ x y, coincides x y ↔ place x = place y) (p : ClassOf A) :
    (∃ q : ClassOf B, ∀ x, p x ↔ q (place x)) ↔
    ∀ x y, coincides x y → (p x ↔ p y) := by
  rw [AufbauUse.throughMeaning]
  simp only [same]

/-- 给心理原子逐一列出可在物理语言中检验的有限标志。
标志各自可靠，还要对所有赋值合起来无遗漏，才产生统一的回译规则。 -/
def byPhysicalSigns {mind : Vocabulary W M} {body : Vocabulary W B}
    (seed : B) (signs : M → List B)
    (sound : ∀ a w i, i ∈ signs a → body w i = true → mind w a = true)
    (covered : ∀ a w, mind w a = true → ∃ i, i ∈ signs a ∧ body w i = true) :
    Constitution mind body where
  rule := fun a => someSign seed (signs a)
  correct := by
    intro w a
    have h := (perfectExactlyWhenCovered seed body (fun u => mind u a = true)
      (signs a) (sound a)).mpr (covered a) w
    exact Bool.eq_iff_iff.mpr h

/-- §62 三个例子的共同后段。每一项科学定义仍是输入。
明写标志和文献回译条件，不能用抽象的一一对应代替可供使用的公式。
三种起点分别是带时空关系的粒子、带位置与场分量的时空点、带重合与固有时关系的世界点。 -/
theorem threePhysicalBases
    {spirit : Vocabulary W A} {mind : Vocabulary W M} {docs : Vocabulary W D}
    {body : Vocabulary W B} {particle : Vocabulary W P} {atom : Vocabulary W H}
    {em : Vocabulary W U} {gravity : Vocabulary W V}
    {location : Vocabulary W X} {topology : Vocabulary W Y} {metric : Vocabulary W Z}
    {coincidence : Vocabulary W C} {properTime : Vocabulary W F}
    (explain : Constitution spirit (joint mind docs)) (recode : Constitution docs mind)
    (seed : B) (signs : M → List B)
    (sound : ∀ a w i, i ∈ signs a → body w i = true → mind w a = true)
    (covered : ∀ a w, mind w a = true → ∃ i, i ∈ signs a ∧ body w i = true)
    (rest : Constitution body (joint particle (joint em gravity)))
    (fieldLaw : Constitution em particle) (clusters : Constitution atom particle)
    (gravityLaw : Constitution gravity atom)
    (singular : Constitution particle (joint location (joint em gravity)))
    (top : Constitution topology (joint coincidence properTime))
    (measure : Constitution metric (joint (joint coincidence properTime) topology))
    (geometry : Constitution location (joint topology metric))
    (potentials : Constitution (joint em gravity) (joint topology metric)) :
    ReducibleTo spirit particle ∧
    ReducibleTo spirit (joint location (joint em gravity)) ∧
    ReducibleTo spirit (joint coincidence properTime) := by
  have psycho := removeDocuments explain recode
  have physical := reductionTransitive psycho
    (yieldsReduction (byPhysicalSigns seed signs sound covered))
  let material := joinedRules fieldLaw (composeRules gravityLaw clusters)
  let particles := composeRules rest
    (joinedRules (v := particle) ⟨Formula.atom, fun _ _ => rfl⟩ material)
  let fields : Constitution (joint em gravity) (joint location (joint em gravity)) :=
    ⟨fun a => .atom (.inr a), fun _ _ => rfl⟩
  let continuum := composeRules rest (joinedRules singular fields)
  let met := composeRules measure
    (joinedRules (v := joint coincidence properTime) ⟨Formula.atom, fun _ _ => rfl⟩ top)
  let world := composeRules (joinedRules geometry potentials) (joinedRules top met)
  have second := reductionTransitive physical (yieldsReduction continuum)
  exact ⟨reductionTransitive physical (yieldsReduction particles), second,
    reductionTransitive second (yieldsReduction world)⟩

/-! §§63–66，书页 84–91。主体的归属只从已完成的系统回看。
取其中一个主体的体验所得子域，比较两种方案使用的元素范围；
认识次序另作检验。“较窄”按真包含理解，不作无限基数的断言。 -/
theorem narrowerBasis (owner : E → A) (self : A)
    (different : ∃ e, owner e ≠ self) (own body other spirit : Nat)
    (h : own < body) (k : body < other) (l : other < spirit) :
    Included (fun e => owner e = self) (fun _ => True) ∧
    ¬ Included (fun _ => True) (fun e => owner e = self) ∧
    ¬ ∃ rank, rank = own ∧ rank = other := by
  obtain ⟨e,he⟩ := different
  exact ⟨fun _ _ => trivial, fun sub => he (sub e trivial),
    fun ⟨_,a,b⟩ => (psychicLevels own body other spirit h k l).2.1 (a.symm.trans b)⟩

/-- §§64–65。在同一底层资料上任意加上一个二值标签。
若两种贴法均准许，底层规则不能选出这项附加断定。没有预设经验主体或现实性标签。 -/
theorem suspendLabel (r : Vocabulary W A) (w : W) :
    ¬ ReducibleTo (fun u : W × Bool => fun _ : Unit => u.2)
        (fun u => r u.1) :=
  obstruction (u := (w,false)) (v := (w,true)) (fun _ => rfl) () (by exact Bool.false_ne_true)

/-- §66。只比较所取关系的结构，不比较不同主体的感觉材料。
给出一种充分条件，局部结构也可作这里的比较域。 -/
inductive Statement where
  | edge (i j : Nat)
  | same (i j : Nat)
  | neg (p : Statement)
  | both (p q : Statement)
  | every (p : Statement)

def enter (x : E) (w : Nat → E) : Nat → E
  | 0 => x
  | i+1 => w i

def interpret (r : Rel E) (w : Nat → E) : Statement → Prop
  | .edge i j => r (w i) (w j)
  | .same i j => w i = w j
  | .neg p => ¬ interpret r w p
  | .both p q => interpret r w p ∧ interpret r w q
  | .every p => ∀ x, interpret r (enter x w) p

theorem structuralValidity {r : Rel E} {s : Rel F} (i : RelationIso r s)
    (p : Statement) (w : Nat → E) :
    interpret r w p ↔ interpret s (i.forward ∘ w) p := by
  induction p generalizing w with
  | edge => exact i.edge_iff _ _
  | same a b =>
    constructor
    · exact fun h => congrArg i.forward h
    · intro h
      have eq := congrArg i.backward h
      simpa only [Function.comp_apply,i.leftInverse] using eq
  | neg _ ih => exact not_congr (ih w)
  | both _ _ ih ik => exact and_congr (ih w) (ik w)
  | every p ih =>
    have step (x : E) : i.forward ∘ enter x w = enter (i.forward x) (i.forward ∘ w) := by
      funext n
      cases n <;> rfl
    constructor
    · intro h y
      have u := (ih (enter (i.backward y) w)).mp (h _)
      rw [step, i.rightInverse] at u
      exact u
    · intro h x
      apply (ih (enter x w)).mpr
      rw [step]
      exact h _

/-- 即使每边都依固定关系作出判断，缺少共同结构，判断仍可能相反。 -/
theorem determinationAlone :
    let p := Statement.every (.edge 0 0)
    interpret (@Eq Bool) (fun _ => false) p ∧
    ¬ interpret (fun a b : Bool => a ≠ b) (fun _ => true) p :=
  ⟨fun _ => rfl,fun h => h false rfl⟩

end PhilosophyLean.AufbauBasis

namespace PhilosophyLean.AufbauBasis

open PhilosophyLean.Aufbau PhilosophyLean.Carnap

variable {E C F : Type}

/-! §§67–69、74，书页 91–95、102–104。只记录构造所用的输入与直接依赖。
“分析”按这些依赖倒走。形成一个由体验标出的类是新的一步构造。
这只刻画方法上的不可分，不证明体验流的心理学性质，也不要求划分唯一。 -/
inductive Form (E : Type) where
  | given (x : E)
  | classOf (s : Form E)
  | relation (s t : Form E)

inductive Immediate : Form E → Form E → Prop where
  | classArg (s) : Immediate (.classOf s) s
  | first (s t) : Immediate (.relation s t) s
  | second (s t) : Immediate (.relation s t) t

def height : Form E → Nat
  | .given _ => 0
  | .classOf s => height s + 1
  | .relation s t => height s + height t + 1

theorem analysisBound {s t : Form E} (h : Chain Immediate s t) :
    height t < height s ∧ ∀ x, s ≠ .given x := by
  have drop (a b : Form E) (e : Immediate a b) : height b < height a := by
    cases e <;> simp only [height] <;> omega
  have lt : height t < height s := by
    induction h with
    | one e => exact drop _ _ e
    | join _ _ ih ik => exact Nat.lt_trans ik ih
  exact ⟨lt, fun _ eq => by rw [eq] at lt; exact Nat.not_lt_zero _ lt⟩

/-- §§70–71。这里以有共同色解释关系，判断相似圈时只用该关系。 -/
def share (has : E → C → Prop) (x y : E) := ∃ c, has x c ∧ has y c

def colour (has : E → C → Prop) (c : C) := fun x => has x c

theorem companion (has : E → C → Prop) (blue red : C)
    (always : ∀ x, has x blue → has x red)
    (sometimes : ∃ x, has x red ∧ ¬ has x blue) :
    ¬ Circle (share has) (colour has blue) := by
  obtain ⟨x,h,n⟩ := sometimes
  exact fun k => n (k.closed x (fun y hy => ⟨red,h,always y hy⟩))

/-- 单色样本是一种足以保证真颜色类极大的附加条件。 -/
theorem pureWitness (has : E → C → Prop) (c : C)
    (witness : ∃ x, ∀ d, has x d ↔ d = c) :
    Circle (share has) (colour has c) := by
  obtain ⟨x,hx⟩ := witness
  refine ⟨fun _ _ a b => ⟨c,a,b⟩,?_⟩
  intro y related
  obtain ⟨d,h,hd⟩ := related x ((hx c).mpr rfl)
  rwa [(hx d).mp hd] at h

/-- 要把反向识别补全，就得保证每个极大圈有一项全体共有的颜色。
反向应用极大性，毋须预先假定已经知道颜色的名称。 -/
theorem circleIsColour (has : E → C → Prop) {k : ClassOf E} (q : Circle (share has) k) :
    (∃ c, k = colour has c) ↔ ∃ c, ∀ x, k x → has x c := by
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨c,fun _ h => h⟩
  · rintro ⟨c,h⟩
    refine ⟨c,?_⟩
    funext x
    exact propext ⟨h x, fun a => q.closed x (fun y b => ⟨c,a,h y b⟩)⟩

inductive Hue where
  | red | blue | green | white | black
  deriving DecidableEq

inductive PairHue where
  | rb | rg | bg

abbrev Swatch := Sum Hue PairHue

def wears : Swatch → Hue → Prop
  | .inl c, d => d = c
  | .inr .rb, d => d = .red ∨ d = .blue
  | .inr .rg, d => d = .red ∨ d = .green
  | .inr .bg, d => d = .blue ∨ d = .green

def mixedOnly : ClassOf Swatch
  | .inl _ => False
  | .inr _ => True

theorem noCommonHue (c : Hue) : ∃ p, ¬ wears (.inr p) c := by
  cases c
  · exact ⟨.bg, by simp [wears]⟩
  · exact ⟨.rg, by simp [wears]⟩
  · exact ⟨.rb, by simp [wears]⟩
  · exact ⟨.rb, by simp [wears]⟩
  · exact ⟨.rb, by simp [wears]⟩

/-- 五个单色样本再加红蓝、红绿、蓝绿三个样本。
五个不同的真颜色类都满足原文两条件，另有一圈不对应任何共同色。 -/
theorem sixthCircle :
    (∀ c, Circle (share wears) (colour wears c)) ∧
    (∀ c d, colour wears c = colour wears d → c = d) ∧
    Circle (share wears) mixedOnly ∧ ¬ ∃ c, mixedOnly = colour wears c := by
  have extra : Circle (share wears) mixedOnly := by
    constructor
    · rintro (a|a) (b|b) ha hb
      · exact False.elim ha
      · exact False.elim ha
      · exact False.elim hb
      · cases a <;> cases b <;> first
          | exact ⟨.red,Or.inl rfl,Or.inl rfl⟩
          | exact ⟨.blue,Or.inr rfl,Or.inl rfl⟩
          | exact ⟨.blue,Or.inl rfl,Or.inr rfl⟩
          | exact ⟨.green,Or.inr rfl,Or.inr rfl⟩
    · rintro (c|p) h
      · obtain ⟨q,n⟩ := noCommonHue c
        obtain ⟨d,hd,hq⟩ := h (.inr q) trivial
        change d = c at hd
        exact n (hd ▸ hq)
      · exact trivial
  refine ⟨fun c => pureWitness wears c ⟨.inl c, fun _ => Iff.rfl⟩,?_,extra,?_⟩
  · intro c d eq
    exact (iff_of_eq (congrFun eq (.inl d))).mpr rfl
  · intro h
    obtain ⟨c,hc⟩ := (circleIsColour wears extra).mp h
    obtain ⟨p,hp⟩ := noCommonHue c
    exact hp (hc (.inr p) trivial)

/-- §71 的 c–e–g 例。补设仅听到一个和弦与各个单音，
清单中和弦与所有音相连，不同单音彼此不连。由关系本身恢复所有极大圈。 -/
def harmony (x y : Option C) := x = none ∨ y = none ∨ x = y

theorem chordCircles (first : C) (k : ClassOf (Option C)) :
    Circle harmony k ↔ ∃ c : C, ∀ x, k x ↔ x = none ∨ x = some c := by
  constructor
  · intro h
    have root : k none := h.closed _ (fun _ _ => Or.inl rfl)
    have found : ∃ c, k (some c) := by
      by_cases e : ∃ c, k (some c)
      · exact e
      · refine ⟨first,h.closed _ ?_⟩
        rintro (_|d) hd
        · exact Or.inr (Or.inl rfl)
        · exact False.elim (e ⟨d,hd⟩)
    obtain ⟨c,hc⟩ := found
    refine ⟨c,fun x => ⟨fun hx => ?_,?_⟩⟩
    · simpa [harmony] using h.paired x (some c) hx hc
    · rintro (rfl|rfl)
      · exact root
      · exact hc
  · rintro ⟨c,h⟩
    constructor
    · intro x y hx hy
      rcases (h x).mp hx with a|a
      · exact Or.inl a
      rcases (h y).mp hy with b|b
      · exact Or.inr (Or.inl b)
      · exact Or.inr (Or.inr (a.trans b.symm))
    · intro x hx
      apply (h x).mpr
      simpa [harmony] using hx (some c) ((h _).mpr (Or.inr rfl))

/-- §72 的初步说法。将“未被切开”读成每个圈都给全组相同的归属答案。
这是与 §81 比较用的严格读法，不能直接当作后文的性质类定义。 -/
def unsplit (r : Rel E) (k : ClassOf E) :=
  ∀ x y, k x → k y → ∀ l, Circle r l → (l x ↔ l y)

def profile (r : Rel E) (x y : E) := ∀ l, Circle r l → (l x ↔ l y)

theorem wholeProfile (r : Rel E) (x : E) :
    unsplit r (profile r x) ∧
    (∀ k, k x → unsplit r k → Included k (profile r x)) := by
  exact ⟨fun _ _ a b l h => (a l h).symm.trans (b l h),
    fun _ hx intact y hy => intact x y hx hy⟩

/-- §73。加上传递性时，任一点的整个相关类就是其唯一相似圈。
不以取链后的关系代换原关系。 -/
theorem abstractionAt {r : Rel E} (sym : IsSymmetric r) (refl : ∀ x, r x x)
    (trans : ∀ x y z, r x y → r y z → r x z) (x : E) :
    Circle r (r x) ∧ ∀ k, Circle r k → k x → k = r x := by
  have h : Circle r (r x) :=
    ⟨fun a b u v => trans a x b (sym x a u) v,
     fun a all => sym a x (all x (refl x))⟩
  exact ⟨h,fun _ k p => funext fun _ => propext (intersectingCoincide trans k h p (refl x) _)⟩

end PhilosophyLean.AufbauBasis

namespace PhilosophyLean.AufbauBasis

open PhilosophyLean.Aufbau PhilosophyLean.Carnap PhilosophyLean.Wittgenstein

variable {E C : Type}

/-! III C 2，§§75–79，书页 104–111。先在通常的心理描述中区分
“共有一种性质”和“各有相近的性质”，再检查从关系外延作构造的方向。 -/
def approximate (has : E → C → Prop) (near : Rel C) (x y : E) :=
  ∃ c d, has x c ∧ has y d ∧ near c d

/-- 仅改变两种不同性质是否邻近，不改它们的分布。两种邻近关系都自反、对称。
不能有一个仅从共有性质关系出发的函数，对这两个模型都给出部分相似关系。 -/
theorem partialEqualityLosesNearness :
    let has := @Eq Bool
    ¬ ∃ f : Rel Bool → Rel Bool, ∀ near : Rel Bool,
      IsSymmetric near → (∀ c, near c c) → f (share has) = approximate has near := by
  dsimp only
  rintro ⟨f,h⟩
  have eq := (h (@Eq Bool) (fun _ _ e => e.symm) (fun _ => rfl)).symm.trans
    (h (fun _ _ => True) (fun _ _ _ => trivial) (fun _ => trivial))
  have p := (iff_of_eq (congrFun (congrFun eq false) true)).mpr
    ⟨false,true,rfl,rfl,trivial⟩
  obtain ⟨_,_,a,b,c⟩ := p
  exact Bool.false_ne_true (a.trans (c.trans b.symm))

/-- §77 末要求自反。§78 的双向析取对非对角元足够，
对非对称的 Er 却在对角线上落空。合并恒等后得到最小的自反对称扩张。 -/
theorem diagonalAndClosure (r : Rel E) (asym : ∀ x y, r x y → ¬ r y x) :
    (∀ x, ¬ (r x x ∨ r x x)) ∧
    (∀ x y, x ≠ y → (Ae r x y ↔ r x y ∨ r y x)) ∧
    (∀ s : Rel E, IsSymmetric s → (∀ x, s x x) → (∀ x y, r x y → s x y) →
      ∀ x y, Ae r x y → s x y) := by
  refine ⟨fun x h => ?_, fun x y n => ?_, ?_⟩
  · exact h.elim (fun e => asym _ _ e e) (fun e => asym _ _ e e)
  · simp [Ae,n]
  · intro s sym refl sub x y h
    rcases h with a|b|rfl
    · exact sub _ _ a
    · exact sym _ _ (sub _ _ b)
    · exact refl _

/-- §§72、80–81。相同的体验可以由相异的性质分别进入两个圈。 -/
def assigned (has : E → C → Prop) (ball : ClassOf C) (x : E) :=
  ∃ c, ball c ∧ has x c

theorem accidentalOverlap (has : E → C → Prop) (a b : ClassOf C)
    (disjoint : ∀ c, a c → ¬ b c) (x : E) :
    assigned has a x ∧ assigned has b x ↔
    ∃ c d, c ≠ d ∧ a c ∧ b d ∧ has x c ∧ has x d := by
  constructor
  · rintro ⟨⟨c,h,u⟩,⟨d,k,v⟩⟩
    exact ⟨c,d,fun e => disjoint c h (e.symm ▸ k),h,k,u,v⟩
  · rintro ⟨c,d,_,h,k,u,v⟩
    exact ⟨⟨c,h,u⟩,⟨d,k,v⟩⟩

/-! §§79–82，书页 111–117，参照 §112 的两种阈值。
左圈 0、1、2，右圈 2、3、4、5。用数字的顺序给边定向，取得一个非对称的 Er。
重合处只有 2。此例只检验两条定义条件，不拿这六点代替实际体验分布。 -/
def leftSet (x : Fin 6) := x.val ≤ 2
def rightSet (x : Fin 6) := 2 ≤ x.val
def coreSet (x : Fin 6) := x.val = 2

def memory (x y : Fin 6) :=
  x.val < y.val ∧ ((leftSet x ∧ leftSet y) ∨ (rightSet x ∧ rightSet y))

theorem memoryDomain :
    (∀ x, Field memory x) ∧ (∀ x y, memory x y → ¬ memory y x) := by
  constructor
  · have edges : ∀ x, memory 0 x ∨ memory 2 x ∨ memory x 1 := by
      unfold memory leftSet rightSet
      decide
    intro x
    rcases edges x with h|h|h
    · exact ⟨0,.inr h⟩
    · exact ⟨2,.inr h⟩
    · exact ⟨1,.inl h⟩
  · exact fun _ _ h k => Nat.lt_asymm h.1 k.1

theorem twoCircles (k : ClassOf (Fin 6)) :
    Circle (Ae memory) k ↔ k = leftSet ∨ k = rightSet := by
  have edge : ∀ x y, Ae memory x y ↔
      (leftSet x ∧ leftSet y) ∨ (rightSet x ∧ rightSet y) := by
    unfold Ae memory leftSet rightSet
    decide
  have L : Circle (Ae memory) leftSet := by
    refine ⟨fun x y a b => (edge x y).mpr (.inl ⟨a,b⟩),?_⟩
    intro x h
    exact ((edge x 0).mp (h 0 (by unfold leftSet; decide))).elim
      And.left (fun p => False.elim ((by unfold rightSet; decide : ¬ rightSet 0) p.2))
  have R : Circle (Ae memory) rightSet := by
    refine ⟨fun x y a b => (edge x y).mpr (.inr ⟨a,b⟩),?_⟩
    intro x h
    exact ((edge x 5).mp (h 5 (by unfold rightSet; decide))).elim
      (fun p => False.elim ((by unfold leftSet; decide : ¬ leftSet 5) p.2)) And.left
  constructor
  · intro h
    by_cases sub : Included k leftSet
    · exact .inl (funext fun x => propext ⟨sub x,circleMaximal h L sub x⟩)
    · have right : Included k rightSet := by
        intro x hx
        by_cases a : rightSet x
        · exact a
        · apply False.elim
          exact sub (fun y hy => ((edge x y).mp (h.paired x y hx hy)).elim
            And.right (fun p => False.elim (a p.1)))
      exact .inr (funext fun x => propext ⟨right x,circleMaximal h R right x⟩)
  · rintro (rfl|rfl)
    · exact L
    · exact R

theorem nestedTests :
    QualityTest .prose six (Ae memory) coreSet ∧
    QualityTest .prose six (Ae memory) leftSet ∧
    QualityTest .prose six (Ae memory) rightSet ∧
    Included coreSet leftSet ∧ ¬ Included leftSet coreSet := by
  have L := (twoCircles _).mpr (Or.inl (rfl : leftSet = leftSet))
  have R := (twoCircles _).mpr (Or.inr (rfl : rightSet = rightSet))
  have l : Included coreSet leftSet := fun x h => Nat.le_of_eq h
  have r : Included coreSet rightSet := fun x h => Nat.le_of_eq (Eq.symm h)
  refine ⟨⟨?_,?_⟩, ⟨?_, fun _ h => ⟨_,L,fun _ a => a,h⟩⟩,
    ⟨?_, fun _ h => ⟨_,R,fun _ a => a,h⟩⟩,l,?_⟩
  · intro k h _
    rcases (twoCircles k).mp h with rfl|rfl
    · exact l
    · exact r
  · intro x h
    by_cases a : leftSet x
    · exact ⟨_,R,r,fun b => h (Nat.le_antisymm a b)⟩
    · exact ⟨_,L,l,a⟩
  · intro k h enough
    rcases (twoCircles k).mp h with rfl|rfl
    · exact fun _ a => a
    · simp (config := { decide := true }) [Meets, tally, six, leftSet, rightSet] at enough
  · intro k h enough
    rcases (twoCircles k).mp h with rfl|rfl
    · simp (config := { decide := true }) [Meets, tally, six, leftSet, rightSet] at enough
    · exact fun _ a => a
  · exact fun sub => (by unfold coreSet; decide : ¬ coreSet 0)
      (sub 0 (by unfold leftSet; decide))

/-- 加上非空与有圈覆盖的限制仍可出现真包含。两种阈值在此一致。
第二条件只保证每个外点能被含候选类的某圈排除。 -/
theorem properSubquality (m : Threshold) :
    ∃ p q : Quality m six (Ae memory),
      Included p.members q.members ∧ ¬ Included q.members p.members := by
  obtain ⟨p,q,_,sub,strict⟩ := nestedTests
  have L := (twoCircles _).mpr (Or.inl (rfl : leftSet = leftSet))
  have both : ∀ k, QualityTest .prose six (Ae memory) k → QualityTest m six (Ae memory) k := by
    intro k h
    cases m
    · exact proseImpliesFormula h
    · exact h
  exact ⟨⟨coreSet,⟨2,rfl⟩,both _ p,⟨_,L,sub⟩⟩,
    ⟨leftSet,⟨0,by unfold leftSet; decide⟩,both _ q,⟨_,L,fun _ a => a⟩⟩,sub,strict⟩

/-- 同一个例子同时检验 §79 的失败定义和 §82 经性质类定义的 Gl。 -/
theorem sharedWithoutSameNeighbours (m : Threshold) :
    Gl m six (Ae memory) 0 2 ∧ Gl m six (Ae memory) 2 5 ∧
    ¬ Gl m six (Ae memory) 0 5 ∧
    ¬ (∀ x, Ae memory 0 x ↔ Ae memory 2 x) := by
  obtain ⟨_,p,q,_,_⟩ := nestedTests
  have both : ∀ k, QualityTest .prose six (Ae memory) k → QualityTest m six (Ae memory) k := by
    intro k h
    cases m
    · exact proseImpliesFormula h
    · exact h
  have L := (twoCircles _).mpr (Or.inl (rfl : leftSet = leftSet))
  have R := (twoCircles _).mpr (Or.inr (rfl : rightSet = rightSet))
  have no : ¬ Ae memory 0 5 := by unfold Ae memory leftSet rightSet; decide
  have yes : Ae memory 2 5 := by unfold Ae memory leftSet rightSet; decide
  refine ⟨⟨⟨leftSet,⟨0,?_⟩,both _ p,⟨_,L,fun _ a => a⟩⟩,?_,?_⟩,
    ⟨⟨rightSet,⟨5,?_⟩,both _ q,⟨_,R,fun _ a => a⟩⟩,?_,?_⟩,
    fun g => no (partialEqualityImpliesSimilarity g),fun h => no ((h 5).mpr yes)⟩
  all_goals simp (config := { decide := true }) [leftSet, rightSet]

/-- §§82–83。在所选的原子词汇和有限真值组合内，小清单能否替代
大清单，等价于大清单各项都有只用小清单的统一检验式。
不把早期五关系和后来的同名关系等同。 -/
theorem oneBasisCriterion {W I A B : Type}
    (old : W → I → A → Bool) (er : Vocabulary W B) :
    ReducibleTo (AufbauArithmetic.joint (fun w p => old w p.1 p.2 : Vocabulary W (I × A)) er) er ↔
    ∀ i a, ∃ q : Formula B, ∀ w, old w i a = true ↔ eval (er w) q = true := by
  rw [AufbauSystem.elementaryCriterion]
  exact ⟨fun h i a => h (i,a),fun h p => h p.1 p.2⟩

end PhilosophyLean.AufbauBasis

namespace PhilosophyLean.AufbauFraction

open PhilosophyLean.Aufbau PhilosophyLean.AufbauArithmetic PhilosophyLean.AufbauUse

/-! 回查 §§2、35、40，第一份 PDF 13、58、66，书页 2、47、55。
以下为分数关系的扩展试验。正整数层增设加法，不声称已由后继构造整数运算。 -/
def plus (x y : Pos) : Pos := ⟨x.val + y.val,Nat.add_pos_left x.property _⟩

/-- 两分数须共用同一分母。放大后才有正整数的两个分子。 -/
def sumGraph (g h : G) : G :=
  fun x y => ∃ s u v : Pos, g u (times s y) ∧ h v (times s y) ∧
    (times s x).val = u.val + v.val

theorem sumRule (a b c d : Pos) :
    sumGraph (graph a b) (graph c d) =
    graph (plus (times a d) (times c b)) (times b d) := by
  funext x y
  apply propext
  simp only [sumGraph,graph,plus,times]
  constructor
  · rintro ⟨s,u,v,h,k,t⟩
    apply Nat.eq_of_mul_eq_mul_left s.property
    calc
      _ = b.val * d.val * (s.val * x.val) := by ac_rfl
      _ = d.val * (b.val * u.val) + b.val * (d.val * v.val) := by
        rw [t,Nat.mul_add]
        congr 1 <;> ac_rfl
      _ = _ := by
        rw [h,k,Nat.add_mul,Nat.mul_add]
        congr 1 <;> ac_rfl
  · intro h
    refine ⟨times b d,times (times a d) y,times (times c b) y,?_,?_,?_⟩
    · simp only [times]; ac_rfl
    · simp only [times]; ac_rfl
    · simpa only [times,Nat.add_mul] using h

/-- 上层“较大”只查两个关系在同一分母处能否给出有序的分子。 -/
def larger (g h : G) := ∃ x z y : Pos, g x y ∧ h z y ∧ z.val < x.val

theorem largerGraph (a b c d : Pos) :
    larger (graph a b) (graph c d) ↔ c.val * b.val < a.val * d.val := by
  constructor
  · rintro ⟨x,z,y,h,k,lt⟩
    unfold graph at h k
    apply Nat.lt_of_mul_lt_mul_right (a := y.val)
    calc
      _ = b.val * (c.val * y.val) := by ac_rfl
      _ = b.val * d.val * z.val := by rw [← k]; ac_rfl
      _ < b.val * d.val * x.val := Nat.mul_lt_mul_of_pos_left lt (Nat.mul_pos b.property d.property)
      _ = d.val * (a.val * y.val) := by rw [← h]; ac_rfl
      _ = _ := by ac_rfl
  · intro lt
    refine ⟨times a d,times c b,times b d,?_,?_,lt⟩ <;>
      simp only [graph,times] <;> ac_rfl

inductive FractionTerm where
  | arg (i : Nat)
  | ratio (a b : Term)
  | inv (p : FractionTerm)
  | mul (p q : FractionTerm)
  | add (p q : FractionTerm)

def evaluate (w : Env) (v : Nat → G) : FractionTerm → G
  | .arg i => v i
  | .ratio a b => graph (value w a) (value w b)
  | .inv p => converse (evaluate w v p)
  | .mul p q => product (evaluate w v p) (evaluate w v q)
  | .add p q => sumGraph (evaluate w v p) (evaluate w v q)

/-- 正整数语言保留两个变元序列。原正整数变元及其乘积仍由 Term 给出。
另一列正整数变元顺次放分子与分母，不与整数原项的量词互相捕获。 -/
inductive NumberTerm where
  | old (p : Term)
  | slot (i : Nat)
  | mul (p q : NumberTerm)
  | add (p q : NumberTerm)

def number (w u : Env) : NumberTerm → Pos
  | .old p => value w p
  | .slot i => u i
  | .mul p q => times (number w u p) (number w u q)
  | .add p q => plus (number w u p) (number w u q)

def pair : FractionTerm → NumberTerm × NumberTerm
  | .arg i => (.slot (i*2),.slot (i*2+1))
  | .ratio a b => (.old a,.old b)
  | .inv p => ((pair p).2,(pair p).1)
  | .mul p q => (.mul (pair p).1 (pair q).1, .mul (pair p).2 (pair q).2)
  | .add p q => (.add (.mul (pair p).1 (pair q).2) (.mul (pair q).1 (pair p).2),
      .mul (pair p).2 (pair q).2)

def graphs (u : Env) (i : Nat) := graph (u (i*2)) (u (i*2+1))

theorem pairMeaning (w u : Env) (p : FractionTerm) :
    evaluate w (graphs u) p =
      graph (number w u (pair p).1) (number w u (pair p).2) := by
  induction p with
  | arg => rfl
  | ratio => rfl
  | inv p ih => rw [evaluate,ih,inverseGraph]; rfl
  | mul p q ih ik => rw [evaluate,ih,ik,productGraph]; rfl
  | add p q ih ik => rw [evaluate,ih,ik,sumRule]; rfl

inductive High where
  | app (p : FractionTerm) (x y : Term)
  | eq (p q : FractionTerm)
  | above (p q : FractionTerm)
  | neg (p : High)
  | both (p q : High)
  | everyNat (p : High)
  | everyFrac (p : High)
  | someFrac (p : High)

inductive Low where
  | eq (x y : NumberTerm)
  | lt (x y : NumberTerm)
  | neg (p : Low)
  | both (p q : Low)
  | everyNat (p : Low)
  | everySlot (p : Low)
  | someSlot (p : Low)

def highTruth (w : Env) (v : Nat → G) : High → Prop
  | .app p x y => evaluate w v p (value w x) (value w y)
  | .eq p q => ∀ x y, evaluate w v p x y ↔ evaluate w v q x y
  | .above p q => larger (evaluate w v p) (evaluate w v q)
  | .neg p => ¬ highTruth w v p
  | .both p q => highTruth w v p ∧ highTruth w v q
  | .everyNat p => ∀ n, highTruth (push n w) v p
  | .everyFrac p => ∀ g, fractionGraph g → highTruth w (AufbauBasis.enter g v) p
  | .someFrac p => ∃ g, fractionGraph g ∧ highTruth w (AufbauBasis.enter g v) p

def lowTruth (w u : Env) : Low → Prop
  | .eq x y => (number w u x).val = (number w u y).val
  | .lt x y => (number w u x).val < (number w u y).val
  | .neg p => ¬ lowTruth w u p
  | .both p q => lowTruth w u p ∧ lowTruth w u q
  | .everyNat p => ∀ n, lowTruth (push n w) u p
  | .everySlot p => ∀ n, lowTruth w (push n u) p
  | .someSlot p => ∃ n, lowTruth w (push n u) p

def lower : High → Low
  | .app p x y => .eq (.mul (pair p).2 (.old x)) (.mul (pair p).1 (.old y))
  | .eq p q => .eq (.mul (pair p).1 (pair q).2) (.mul (pair q).1 (pair p).2)
  | .above p q => .lt (.mul (pair q).1 (pair p).2) (.mul (pair p).1 (pair q).2)
  | .neg p => .neg (lower p)
  | .both p q => .both (lower p) (lower q)
  | .everyNat p => .everyNat (lower p)
  | .everyFrac p => .everySlot (.everySlot (lower p))
  | .someFrac p => .someSlot (.someSlot (lower p))

/-- 外层先绑定分母、内层再绑定分子。旧的第 i 对恰好后移两个位置。 -/
theorem enterPair (u : Env) (a b : Pos) :
    graphs (push a (push b u)) = AufbauBasis.enter (graph a b) (graphs u) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => simp only [graphs,Nat.succ_mul, Nat.add_succ, push, AufbauBasis.enter]

/-- 复用旧原子回译，计算新增算术项后可直接代入旧的分数关系应用式。 -/
theorem applicationStep (w u : Env) (p : FractionTerm) (x y : Term) :
    highTruth w (graphs u) (.app p x y) ↔ lowTruth w u (lower (.app p x y)) := by
  let a := number w u (pair p).1
  let b := number w u (pair p).2
  have h := translateApplication w (fun _ => (.num a,.num b)) (.arg 0) x y
  simp only [meaningOf,AufbauUse.read,applied,translate,base,eraseAtom,value,decide_eq_true_eq] at h
  rw [highTruth,pairMeaning]
  exact h

/-- 分数量词的语义取关系外延，回译只量化正整数。
自由正整数项和分数变元均可出现，允许任意嵌套加、乘、倒数及两类量词。 -/
theorem eliminateFractionQuantifiers (p : High) (w u : Env) :
    highTruth w (graphs u) p ↔ lowTruth w u (lower p) := by
  induction p generalizing w u with
  | app p x y => exact applicationStep w u p x y
  | eq p q =>
    simp only [highTruth,pairMeaning,graphEquality]
    exact Iff.rfl
  | above p q =>
    simp only [highTruth,pairMeaning,largerGraph]
    exact Iff.rfl
  | neg p ih => exact not_congr (ih w u)
  | both p q ih ik => exact and_congr (ih w u) (ik w u)
  | everyNat p ih => exact forall_congr' (fun n => ih (push n w) u)
  | everyFrac p ih =>
    rw [highTruth,allFractions]
    constructor
    · intro h b a
      apply (ih w (push a (push b u))).mp
      rw [enterPair]
      exact h a b
    · intro h a b
      rw [← enterPair]
      exact (ih w _).mpr (h b a)
  | someFrac p ih =>
    constructor
    · rintro ⟨g,⟨a,b,rfl⟩,h⟩
      refine ⟨b,a,(ih w _).mp ?_⟩
      rw [enterPair]
      exact h
    · rintro ⟨b,a,h⟩
      refine ⟨graph a b,⟨a,b,rfl⟩,?_⟩
      rw [← enterPair]
      exact (ih w _).mpr h

theorem quantifiedSubstitution (p : High) (w u t : Env)
    (same : ∀ i, (u (i*2)).val * (t (i*2+1)).val = (t (i*2)).val * (u (i*2+1)).val) :
    lowTruth w u (lower p) ↔ lowTruth w t (lower p) := by
  have e : graphs u = graphs t := by
    funext i x y
    exact propext ((graphEquality _ _ _ _).mpr (same i) x y)
  rw [← eliminateFractionQuantifiers,← eliminateFractionQuantifiers,e]

end PhilosophyLean.AufbauFraction

namespace PhilosophyLean.TractatusLimits

open PhilosophyLean.Wittgenstein PhilosophyLean.Tractatus
open PhilosophyLean.TractatusReview PhilosophyLean.TractatusOperations PhilosophyLean.TractatusExponent

variable {A B C I : Type}

/-! 6.3–6.34（英 PDF 85–86，德 157）。以可真可假解释 sinnvoll。
从非逻辑律过渡到非先天的律，须另给出先天性与逻辑性的联系。 -/
theorem significantLaw (p : Formula A) (sense : Bipolar p)
    (prior : Formula A → Prop) (bridge : ∀ q, prior q → Valid q) :
    ¬ Valid p ∧ ¬ Impossible p ∧ ¬ prior p := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := sense
  exact ⟨fun h => hv (h v), fun h => h u hu, fun h => hv (bridge p h v)⟩

-- 6.32–6.3211。英译 6.32 星号下注署 B. R.。以两条备选路径为例，
-- 各种耗费都可问最小值，尚不能选定耗费如何计算或何者实际发生。
def Least (cost : Bool → Nat) (path : Bool) := ∀ other, cost path ≤ cost other

theorem minimumForm :
    (∀ cost, ∃ path, Least cost path) ∧
    (¬ ∃ path, ∀ cost, Least cost path) ∧
    (∃ cost, Least cost true ∧ Least cost false) := by
  refine ⟨?_,?_,⟨fun _ => 0,fun _ => Nat.le_refl _,fun _ => Nat.le_refl _⟩⟩
  · intro cost
    rcases Nat.le_total (cost true) (cost false) with h | h
    · exact ⟨true, fun x => by cases x; exact h; exact Nat.le_refl _⟩
    · exact ⟨false, fun x => by cases x; exact Nat.le_refl _; exact h⟩
  · rintro ⟨path,h⟩
    have bad := h (fun x => if x = path then 1 else 0) (!path)
    cases path <;> contradiction

-- 6.33。选定一个量后谈两时刻等值。更换所考察的量可以改变判定。
def Conserved (before after : A → Bool) (quantity : A) := before quantity = after quantity

theorem conservationForm :
    ∃ before after : Bool → Bool, Conserved before after false ∧
      ¬ Conserved before after true ∧ ¬ ∃ q, ∀ next, Conserved before next q := by
  refine ⟨fun _ => false,fun x => x,rfl,Bool.false_ne_true,?_⟩
  rintro ⟨_,h⟩
  exact Bool.false_ne_true (h (fun _ => true))

/-! 6.341–6.342（英 PDF 86–87，德 157–158）。给定一个划分和逐格着色。
比较两张网时先问一张是否总能保留另一张已作的区分。 -/
def Exact (cell : A → B) (ink : A → Bool) :=
  ∃ paint : B → Bool, ∀ x, paint (cell x) = ink x

theorem finerExactly [DecidableEq B] (b : A → B) (c : A → C) (rep : C → A)
    (inside : ∀ z, c (rep z) = z) :
    (∀ ink, Exact b ink → Exact c ink) ↔ ∀ x y, c x = c y → b x = b y := by
  constructor
  · intro keep x y e
    let test := fun z => decide (z = b x)
    have can : Exact b (fun t => test (b t)) := ⟨test,fun _ => rfl⟩
    have same := (meshExact c rep inside _).mp (keep _ can) x y e
    exact (of_decide_eq_true (same.symm.trans (decide_eq_true (Eq.refl (b x))))).symm
  · rintro refines ink ⟨paint,h⟩
    apply (meshExact c rep inside ink).mpr
    exact fun x y e => (h x).symm.trans ((congrArg paint (refines x y e)).trans (h y))

-- 两种交叉划分，一张仅两格，另一张四格。以同样八个点检验两个方向。
theorem crossingGrids :
    let b := fun x : Bool × Bool × Bool => x.1
    let c := fun x : Bool × Bool × Bool => x.2
    (Exact b b ∧ ¬ Exact c b) ∧
    (Exact c (fun x => (c x).1) ∧ ¬ Exact b (fun x => (c x).1)) := by
  intro b c
  refine ⟨⟨⟨id,fun _ => rfl⟩,?_⟩,⟨⟨Prod.fst,fun _ => rfl⟩,?_⟩⟩
  · rintro ⟨_,ok⟩
    exact Bool.false_ne_true ((ok (false,false,false)).symm.trans (ok (true,false,false)))
  · rintro ⟨_,ok⟩
    exact Bool.false_ne_true ((ok (false,false,false)).symm.trans (ok (false,true,false)))

-- 在稀疏点集上模拟边长逐次减半的方格。none 表示坐标 0，some k 表示
-- 1 / 2^(k+1)。第 n 层将 k ≥ n 的坐标和 0 编在同一格。只用格号，不用实数。
abbrev Point := Option Nat × Option Nat

def cut (n : Nat) : Option Nat → Option Nat
  | none => none
  | some k => if k < n then some k else none

def square (n : Nat) (x : Point) : Point := (cut n x.1,cut n x.2)

def bound : Option Nat → Nat
  | none => 0
  | some k => k+1

theorem gridStep (m n : Nat) (le : m ≤ n) (x : Point) :
    square m (square n x) = square m x := by
  have one (a : Option Nat) : cut m (cut n a) = cut m a := by
    cases a with
    | none => rfl
    | some k =>
      by_cases h : k < n
      · simp only [cut,if_pos h]
      · have notSmall : ¬ k < m := fun h' => h (Nat.lt_of_lt_of_le h' le)
        simp only [cut,if_neg h,if_neg notSmall]
  exact Prod.ext (one _) (one _)

theorem stableColour (ink : Point → Bool) (n : Nat) :
    Exact (square n) ink ↔ ∀ x, ink (square n x) = ink x := by
  constructor
  · rintro ⟨paint,h⟩ x
    exact (h _).symm.trans ((congrArg paint (gridStep n n (Nat.le_refl _) x)).trans (h x))
  · exact fun h => ⟨ink,h⟩

-- 以任给有限组的读数作为精度要求。一个层数适用于所有图案和以后各层。
theorem finitePrecision (sample : List Point) :
    ∃ m, ∀ n, m ≤ n → ∀ ink : Point → Bool, ∀ x ∈ sample, ink (square n x) = ink x := by
  have one (a : Option Nat) (n : Nat) (h : bound a ≤ n) : cut n a = a := by
    cases a with
    | none => rfl
    | some k => exact if_pos (show k < n from h)
  induction sample with
  | nil => exact ⟨0,fun _ _ _ _ h => by cases h⟩
  | cons x rest ih =>
    obtain ⟨m,ok⟩ := ih
    refine ⟨max m (max (bound x.1) (bound x.2)),?_⟩
    intro n ge ink y hy
    obtain ⟨earlier,bothBounds⟩ := Nat.max_le.mp ge
    obtain ⟨fstBound,sndBound⟩ := Nat.max_le.mp bothBounds
    rcases List.mem_cons.mp hy with rfl | tail
    · exact congrArg ink (Prod.ext (one _ _ fstBound) (one _ _ sndBound))
    · exact ok n earlier ink y tail

-- 原点一处为黑。任何固定层数总有另一点落在原点所在格。
def dot (x : Point) := x.1.isNone && x.2.isNone

theorem noFinalGrid :
    (∀ sample : List Point, ∃ n, ∀ x ∈ sample, dot (square n x) = dot x) ∧
    (∀ n, ¬ Exact (square n) dot) := by
  constructor
  · intro sample
    obtain ⟨m,h⟩ := finitePrecision sample
    exact ⟨m,h m (Nat.le_refl _) dot⟩
  · intro n exactAt
    have contra := (stableColour dot n).mp exactAt (some n,none)
    simp [dot,square,cut] at contra

-- 6.343–6.3432。全称要求对考察对象的满射重编不变，依然排除一些赋值。
def law (f : I → Formula A) (w : A → Bool) := jointDenial (fun i => .neg (f i)) w

theorem generalRenaming (f : I → Formula A) (g : B → I)
    (onto : ∀ i, ∃ b, g b = i) (w : A → Bool) :
    law (fun b => f (g b)) w ↔ law f w := by
  unfold law
  rw [universalByDenial,universalByDenial]
  constructor
  · intro h i
    obtain ⟨b,rfl⟩ := onto i
    exact h b
  · exact fun h b => h (g b)

theorem generalStillExcludes [DecidableEq I] (a : I) :
    ∃ u v : I → Bool, law Formula.atom u ∧ ¬ law Formula.atom v ∧
      ∀ i, i ≠ a → u i = v i := by
  obtain ⟨v,diff,rest⟩ := varyOne (fun _ => true) a
  exact ⟨fun _ => true,v,(universalByDenial Formula.atom _).mpr (fun _ => rfl),
    fun h => diff (generalToInstance Formula.atom v h a),fun i hi => (rest i hi).symm⟩


-- 6.341 回读 4.26。先给一个有限命题，再选层数，往后每层都保留其真值。
-- 这依赖于本模型采用的有限命题句法。
theorem finiteObservation (p : Formula Point) :
    ∃ m, ∀ n, m ≤ n → ∀ ink, eval (fun x => ink (square n x)) p = eval ink p := by
  obtain ⟨m,ok⟩ := finitePrecision (letters p)
  exact ⟨m,fun n hn ink => usesLetters _ _ _ (ok n hn ink)⟩

/-! 6.35–6.362（英 PDF 87–88，德 158–160）。若把“有自然律”径直改写成
“存在一个统一的后继函数”，相同输入的后继必须相同。这一可检验限制只来自
所选函数族，并未证明原文的“显示”。 -/
def Uniform (s : Nat → Bool) := ∃ f : Bool → Bool, ∀ t, f (s t) = s (t+1)

theorem uniformCriterion (s : Nat → Bool) :
    Uniform s ↔ ∀ i j, s i = s j → s (i+1) = s (j+1) := by
  constructor
  · rintro ⟨f,h⟩ i j e
    exact (h i).symm.trans ((congrArg f e).trans (h j))
  · intro h
    by_cases same : s 1 = s 0
    · have constant (n : Nat) : s n = s 0 := by
        induction n with
        | zero => rfl
        | succ n ih => exact (h n 0 ih).trans same
      exact ⟨fun _ => s 0,fun i => (constant (i+1)).symm⟩
    · refine ⟨fun x => if x = s 0 then s 1 else s 2,?_⟩
      intro t
      change (if s t = s 0 then s 1 else s 2) = _
      by_cases e : s t = s 0
      · rw [if_pos e]
        exact h 0 t e.symm
      · rw [if_neg e]
        apply h 1 t
        have other (a b c : Bool) (ab : a ≠ b) (cb : c ≠ b) : a = c := by
          cases a <;> cases b <;> cases c <;> first | rfl | contradiction
        exact other _ _ _ same e

-- 比较两种范围。容许把时间当输入时可写下任意记录。
theorem lawFamilyMatters :
    (∀ s : Nat → Bool, ∃ f : Nat → Bool, ∀ t, f t = s (t+1)) ∧
    Uniform (fun _ => false) ∧ ¬ Uniform (fun t => decide (2 ≤ t)) := by
  refine ⟨fun s => ⟨fun t => s (t+1),fun _ => rfl⟩,⟨id,fun _ => rfl⟩,?_⟩
  intro h
  exact Bool.false_ne_true ((uniformCriterion _).mp h 0 1 rfl)

-- 6.3611。用另一过程的读数为事件定序。更换读数只要保持并反映严格次序，
-- 比较所得先后不变。若两读数相同，任何单靠读数的谓词都不能选出其中一件事。
theorem clockComparison (clock : A → Nat) (rescale : Nat → Nat)
    (strict : ∀ i j, i < j → rescale i < rescale j) (x y : A) :
    (rescale (clock x) < rescale (clock y) ↔ clock x < clock y) ∧
    ((∃ test : Nat → Bool, test (clock x) ≠ test (clock y)) ↔ clock x ≠ clock y) := by
  constructor
  · refine ⟨?_,strict _ _⟩
    intro lt
    rcases Nat.lt_trichotomy (clock x) (clock y) with h | h | h
    · exact h
    · rw [h] at lt
      exact False.elim (Nat.lt_irrefl _ lt)
    · exact False.elim (Nat.lt_asymm lt (strict _ _ h))
  · constructor
    · rintro ⟨f,diff⟩ e
      exact diff (congrArg f e)
    · intro diff
      exact ⟨fun t => decide (clock x = t),by simp [diff]⟩

-- 特征相同的两个位置在交换下不可区分。若另有不对称记号，才可指明一个。
theorem markedAlternative (mark : Bool → A) [DecidableEq A] :
    (∃ test : A → Prop, ∃ a, Singles (fun x => test (mark x)) a) ↔
      mark false ≠ mark true := by
  constructor
  · rintro ⟨test,h⟩ same
    apply unnamedSymmetry _ _ h
    intro x
    cases x <;> simp [same]
  · intro diff
    refine ⟨fun y => y = mark false,false,rfl,?_⟩
    intro x e
    cases x with
    | false => rfl
    | true => exact False.elim (diff e.symm)

-- 6.36111。把图 a 的圆、叉放在 0、d，图 b 的圆、叉放在 b、b−d。
-- 整数坐标只刻画端点对应。取两次四分之一转动后平移，不主张已给出连续路径。
def turn (p : Int × Int) : Int × Int := (-p.2,p.1)
def move (b : Int) (p : Int × Int) : Int × Int := (b+p.1,p.2)

theorem oppositeSegments (b d : Int) (positive : 0 < d) :
    b - (b-d) = d ∧
    (¬ ∃ t : Int, 0+t = b ∧ d+t = b-d) ∧
    move b (turn (turn (0,0))) = (b,0) ∧ move b (turn (turn (d,0))) = (b-d,0) := by
  refine ⟨Int.sub_sub_self b d,?_,?_,?_⟩
  · rintro ⟨t,ht,hd⟩
    rw [Int.zero_add] at ht
    subst t
    exact (Int.ne_of_lt (Int.lt_trans (Int.sub_lt_self b positive)
      (Int.lt_add_of_pos_left b positive))) hd.symm
  · simp [move,turn]
  · simp [move,turn,Int.sub_eq_add_neg]

-- 6.362 以 5.634 所说尚能不同的情形解释“可描述”。实际为假仍有真例。
-- 若排除项只是不合一条经验假说，不能因此把它逐出可描述的范围。
theorem relativeExclusion (p : Formula A) (sense : Bipolar p) :
    Bipolar (.neg p) ∧ Impossible (both p (.neg p)) ∧ ¬ Impossible (.neg p) := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := sense
  have hn : Ground (.neg p) v := (yesOrNo p v).resolve_left hv
  exact ⟨⟨⟨v,hn⟩,⟨u,fun h => (extremes p).2 u ((bothGround _ _ _).mpr ⟨hu,h⟩)⟩⟩,
    (extremes p).2,fun h => h v hn⟩


/-! 6.363–6.37（英 PDF 88–89，德 160）。给日出例加两类候选。
none 表示日日升，some k 表示从第 k 天起不升。复杂度另定。
原文未规定候选集和排序。 -/
def Agree (n : Nat) (u v : Nat → Bool) := ∀ t, t < n → u t = v t

def sunrise : Option Nat → Nat → Bool
  | none => fun _ => true
  | some k => fun t => decide (t < k)

def Cheapest (price : Option Nat → Nat) (n : Nat) (data : Nat → Bool) (i : Option Nat) :=
  Agree n (sunrise i) data ∧ ∀ j, Agree n (sunrise j) data → price i ≤ price j

theorem uniqueForecast (n : Nat) :
    (∀ i, Cheapest bound n (sunrise none) i ↔ i = none) ∧
    Agree n (sunrise (some n)) (sunrise none) ∧ sunrise (some n) n ≠ sunrise none n := by
  have allDays : Agree n (sunrise none) (sunrise none) := fun _ _ => rfl
  refine ⟨?_,fun t ht => decide_eq_true ht,by simp [sunrise]⟩
  intro i
  constructor
  · intro cheapest
    have h := cheapest.2 none allDays
    cases i with
    | none => rfl
    | some k => exact False.elim (Nat.not_succ_le_zero _ h)
  · rintro rfl
    exact ⟨allDays,fun _ _ => Nat.zero_le _⟩

-- 同一证据换一个复杂度排序。新标准偏好某个指定的转折时刻。
theorem priorityMatters (n : Nat) :
    let price : Option Nat → Nat := fun k => if k = some n then 0 else 1
    ∀ i, Cheapest price n (sunrise none) i ↔ i = some n := by
  intro price i
  have fitsNow := (uniqueForecast n).2.1
  constructor
  · intro h
    have le := h.2 _ fitsNow
    by_cases hit : i = some n
    · exact hit
    · simp [price,hit] at le
  · rintro rfl
    exact ⟨fitsNow,fun j _ => by simp [price]⟩

-- 任取只读过去的确定预测法。逐日在预报位置写入反值，其余各日暂不改动。
abbrev Forecaster := Nat → (Nat → Bool) → Bool

def record (forecast : Forecaster) : Nat → Nat → Bool
  | 0 => fun _ => false
  | n+1 =>
    let u := record forecast n
    setAt u n (!(forecast n u))

theorem recordStable (forecast : Forecaster) (i m : Nat) (lt : i < m) :
    record forecast m i = record forecast (i+1) i := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ m ih =>
    rcases Nat.lt_or_ge i m with h | h
    · rw [record]
      simp only [setAt,if_neg (Nat.ne_of_lt h)]
      exact ih h
    · have e : i = m := Nat.le_antisymm (Nat.le_of_lt_succ lt) h
      rw [e]

theorem defeatForecast (forecast : Forecaster)
    (past : ∀ n u v, Agree n u v → forecast n u = forecast n v) :
    ∃ history, ∀ n, history n ≠ forecast n history := by
  let history := fun i => record forecast (i+1) i
  refine ⟨history,?_⟩
  intro n
  have same := past n (record forecast n) history (fun i hi => recordStable forecast i n hi)
  change record forecast (n+1) n ≠ _
  rw [← same]
  simp [record,setAt]

-- 6.371–6.374。把意愿和事件分别记为原子，另加一条联系它们的前提。
-- 联系前提自身的成立不由意愿保证。
theorem conditionalNexus [DecidableEq A] {a b : A} (ne : a ≠ b) :
    let p : Formula A := .atom a
    let q : Formula A := .atom b
    Consequence [p,arrow p q] q ∧ ¬ Consequence [p] q ∧ ¬ Consequence [p] (arrow p q) := by
  intro p q
  have withLink : Consequence [p,arrow p q] q := by
    rintro v ⟨hp,link,_⟩
    change eval v p = true at hp
    change ((!eval v p) || eval v q) = true at link
    rw [hp] at link
    exact link
  have no := distinctAtoms ne
  exact ⟨withLink,no,fun makes => no (fun v h => withLink v ⟨h.1,makes v h,trivial⟩)⟩

/-! 6.375–6.3751（英 PDF 89，德 160–161），回读 2.0131 与 4.211。
在同一逻辑空间里改动颜色名称的分析。以下三色编码只作相容性检验。 -/
theorem elementaryPair (a b : A) : Bipolar (both (.atom a) (.atom b)) := by
  exact ⟨⟨fun _ => true,(bothGround _ _ _).mpr ⟨rfl,rfl⟩⟩,
    ⟨fun _ => false,fun h => Bool.false_ne_true ((bothGround _ _ _).mp h).1⟩⟩

def shade : Option Bool → Formula Bool
  | none => .neg (.atom false)
  | some false => both (.atom false) (.neg (.atom true))
  | some true => both (.atom false) (.atom true)

def colour (w : Bool → Bool) := if w false then some (w true) else none

theorem shadeMeaning (w : Bool → Bool) (c : Option Bool) :
    Ground (shade c) w ↔ colour w = c := by
  cases c with
  | none => cases e : w false <;> simp [shade,colour,Ground,eval,e]
  | some b =>
    cases b <;> cases e : w false <;> cases k : w true <;>
      simp [shade,colour,Ground,eval,both,e,k]

theorem colourSpace :
    (∀ w, ∃ c, Singles (fun d => Ground (shade d) w) c) ∧
    (∀ c, Bipolar (shade c)) ∧
    (∀ c d, c ≠ d → Impossible (both (shade c) (shade d))) := by
  refine ⟨fun w => ⟨colour w,(shadeMeaning _ _).mpr rfl,
    fun _ h => ((shadeMeaning _ _).mp h).symm⟩,?_,?_⟩
  · intro c
    cases c with
    | none => exact ⟨⟨fun _ => false,rfl⟩,⟨fun _ => true,fun h => Bool.false_ne_true h⟩⟩
    | some b =>
      refine ⟨⟨fun a => if a then b else true,(shadeMeaning _ _).mpr rfl⟩,?_⟩
      exact ⟨fun _ => false,fun h => by cases (shadeMeaning _ _).mp h⟩
  · intro c d ne w h
    obtain ⟨hc,hd⟩ := (bothGround _ _ _).mp h
    exact ne (((shadeMeaning _ _).mp hc).symm.trans ((shadeMeaning _ _).mp hd))

-- 排斥一对颜色仍容许第三色。不能把排斥直接当作互相否定。
theorem thirdShade :
    Apart (shade (some false)) (shade (some true)) ∧
    (∃ w, ¬ Ground (shade (some false)) w ∧ ¬ Ground (shade (some true)) w) := by
  constructor
  · rintro ⟨w,l,r⟩
    exact colourSpace.2.2 _ _ (by decide : (some false : Option Bool) ≠ some true)
      w ((bothGround _ _ _).mpr ⟨l,r⟩)
  · exact ⟨fun _ => false,fun h => Bool.false_ne_true h,fun h => Bool.false_ne_true h⟩

-- 6.3751 的物理改写。固定时刻，处所的单值性等价于两处不能是同一粒子。
def SingleValued (R : A → B → Prop) := ∀ a p q, R a p → R a q → p = q

theorem differentPlaces (atPlace : A → B → Prop) :
    SingleValued atPlace ↔ ∀ a b x y, atPlace a x → atPlace b y → x ≠ y → a ≠ b := by
  constructor
  · rintro single a _ x y hx hy ne rfl
    exact ne (single a x y hx hy)
  · intro diff a p q hp hq
    exact Classical.byContradiction (fun ne => diff a a p q hp hq ne rfl)

-- 若速度与处所仅分别给为关系，两个单值条件彼此独立。
theorem independentMagnitudes :
    ∃ place speed : Unit → Bool → Prop,
      SingleValued place ∧ ¬ SingleValued speed ∧
      (∀ i, ∃ x, place i x) ∧ (∀ i, ∃ v, speed i v) := by
  exact ⟨fun _ x => x = false,fun _ _ => True,
    fun _ _ _ h k => h.trans k.symm,fun h => Bool.false_ne_true (h () false true trivial trivial),
    fun _ => ⟨false,rfl⟩,fun _ => ⟨false,trivial⟩⟩

/-! 6.4–6.45（英 PDF 89–91，德 161–163）。分开一项评价准则的固定和
一项行为是否符合它的固定。只检验从前件到后件的推论，不定义绝对价值。 -/
theorem fixedStandard (test : Bool → Bool) (sensitive : test false ≠ test true)
    (p : Formula A) (sense : Bipolar p) :
    ∃ q, Bipolar q ∧ ∀ w, eval w q = test (eval w p) := by
  cases yes : test true <;> cases no : test false
  · exact False.elim (sensitive (no.trans yes.symm))
  · refine ⟨.neg p,(relativeExclusion _ sense).1,?_⟩
    intro w
    change (!eval w p) = _
    cases eval w p
    · exact no.symm
    · exact yes.symm
  · refine ⟨p,sense,?_⟩
    intro w
    cases eval w p
    · exact no.symm
    · exact yes.symm
  · exact False.elim (sensitive (no.trans yes.symm))

-- 6.422。在行动和后事能独立变动的简化模型里，检验“在行动本身中”的弱读法。
theorem inTheDeed (result : A → B → C) (sample : B) :
    (∃ intrinsic : A → C, ∀ a b, result a b = intrinsic a) ↔
    ∀ a b c, result a b = result a c := by
  constructor
  · rintro ⟨_,h⟩ a b c
    exact (h a b).trans (h a c).symm
  · exact fun h => ⟨fun a => result a sample,fun a b => h a b sample⟩

-- 6.43 回读 4.26。若世界仅按肯定的基本事实个体化，事实不变时，任一
-- 仅取这类世界作输入的量也不能改变。此结论反过来限制所采用的“世界”模型。
theorem limitsFromFacts (u v : A → Bool) (same : ∀ a, u a = true ↔ v a = true) :
    (∀ p, eval u p = eval v p) ∧ (∀ limit : (A → Bool) → B, limit u = limit v) :=
  ⟨allSentencesDetermined same,fun limit => congrArg limit (funext (factsDetermine same))⟩

-- 6.431–6.4312。外部按日记录是否在世，检验无穷延续。任一有限命题
-- 在足够晚才终结的记录上与无限延续的记录同值。它没有给“无时间性”下定义。
theorem finiteHorizon (p : Formula Nat) :
    ∃ n, ∀ m, n ≤ m →
      eval (fun t => decide (t < m)) p = eval (fun _ => true) p ∧
      (∀ t, m ≤ t → decide (t < m) = false) := by
  obtain ⟨n,h⟩ := bounded p
  exact ⟨n,fun m ge => ⟨h _ _ (fun t ht => decide_eq_true (Nat.lt_of_lt_of_le ht ge)),
    fun _ ht => decide_eq_false (Nat.not_lt.mpr ht)⟩⟩

/-! 6.5–6.522。以下另问当前证据是否已足够决定一句或其否定。
6.51 所说怀疑、问题和可表达答复的关系另见 RevisitLanguage.doubtNeedsExpression。 -/
def Settled (evidence : (A → Bool) → Prop) (p : Formula A) :=
  (∀ w, evidence w → Ground p w) ∨ (∀ w, evidence w → Ground (.neg p) w)

theorem evidenceCriterion (evidence : (A → Bool) → Prop) (p : Formula A)
    (actual : A → Bool) (ok : evidence actual) :
    Settled evidence p ↔ ∀ w, evidence w → eval w p = eval actual p := by
  constructor
  · rintro (yes | no) w hw
    · exact (yes w hw).trans (yes actual ok).symm
    · have eq : (!eval w p) = (!eval actual p) := (no w hw).trans (no actual ok).symm
      exact (Bool.not_not _).symm.trans ((congrArg Bool.not eq).trans (Bool.not_not _))
  · intro fixed
    rcases yesOrNo p actual with yes | no
    · exact Or.inl (fun w h => (fixed w h).trans yes)
    · exact Or.inr (fun w h => (congrArg Bool.not (fixed w h)).trans no)

theorem tomorrowOpen (n : Nat) :
    let given := fun w : Nat → Bool => ∀ t, t < n → w t = true
    (∀ w, Ground (.atom n) w ∨ Ground (.neg (.atom n)) w) ∧
      ¬ Settled given (.atom n) := by
  intro given
  refine ⟨fun w => yesOrNo _ w,?_⟩
  intro h
  obtain ⟨w,past,fail⟩ := noInduction n
  exact fail ((evidenceCriterion given _ (fun _ => true) (fun _ _ => rfl)).mp h w past)

-- 事实是把处境 S 投到命题赋值。有限非空的原子域中，存在一个 N 式回答问题，
-- 恰好当同一批事实的处境总给它同一答案。反向在没出现过的赋值处默认否。
def Answers {S : Type} (facts : S → A → Bool) (issue : S → Bool) :=
  ∃ p : Formula A, ∀ s, eval (facts s) p = issue s

theorem answerCriterion {S : Type} [DecidableEq A] (seed : A)
    (atoms : List A) (covers : ∀ a, a ∈ atoms) (facts : S → A → Bool) (issue : S → Bool) :
    Answers facts issue ↔ ∀ s t, (∀ a, facts s a = facts t a) → issue s = issue t := by
  constructor
  · rintro ⟨p,h⟩ s t same
    exact (h s).symm.trans ((usesLetters p _ _ (fun a _ => same a)).trans (h t))
  · intro depends
    letI := Classical.propDecidable
    let tab := fun w => decide (∃ s, facts s = w ∧ issue s = true)
    obtain ⟨tree,correct⟩ := everyFiniteTruthFunction seed atoms covers tab
    refine ⟨readN tree,?_⟩
    intro s
    rw [correct]
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro yes
      obtain ⟨t,ht,ok⟩ := of_decide_eq_true (show tab (facts s) = true from yes)
      exact (depends s t (fun a => congrFun ht.symm a)).trans ok
    · intro yes
      exact decide_eq_true ⟨s,rfl,yes⟩

-- 另加一位外部标记，使事实相同而标记可以不同。这个例子检验语言的表达范围。
-- 6.52–6.521 还说不再剩下问题，生活问题的解决见于它的消失。一个额外的真假题无法表示这一步。
theorem remainingIssue (w : A → Bool) :
    let facts := fun s : (A → Bool) × Bool => s.1
    (∀ p, eval (facts (w,false)) p = eval (facts (w,true)) p) ∧
    ¬ Answers facts Prod.snd := by
  intro facts
  refine ⟨fun _ => rfl,?_⟩
  rintro ⟨p,h⟩
  exact Bool.false_ne_true ((h (w,false)).symm.trans (h (w,true)))

/-! 6.53–7（英 PDF 92，德 163–164）。试用一个只给部分原子指派的语言，
检查指明哪个符号未获解释能做什么。它没有穷尽形而上学语句的失败方式。 -/
def interpret (assign : I → Option A) : Formula I → Option (Formula A)
  | .atom i => (assign i).map Formula.atom
  | .neg p => (interpret assign p).map Formula.neg
  | .disj p q => do
    let u ← interpret assign p
    let v ← interpret assign q
    pure (.disj u v)
  | .nor p q => do
    let u ← interpret assign p
    let v ← interpret assign q
    pure (.nor u v)

theorem missingSign (assign : I → Option A) (p : Formula I) :
    interpret assign p = none ↔ ∃ i, i ∈ letters p ∧ assign i = none := by
  have split (xs ys : List I) :
      (∃ i, i ∈ xs ++ ys ∧ assign i = none) ↔
      (∃ i, i ∈ xs ∧ assign i = none) ∨ (∃ i, i ∈ ys ∧ assign i = none) := by
    have separate (i : I) : i ∈ xs ++ ys → i ∈ xs ∨ i ∈ ys := by
      induction xs with
      | nil => exact fun h => Or.inr h
      | cons a rest ih =>
        intro h
        rcases List.mem_cons.mp h with e | u
        · exact Or.inl (List.mem_cons.mpr (Or.inl e))
        · rcases ih u with l | r
          · exact Or.inl (List.mem_cons.mpr (Or.inr l))
          · exact Or.inr r
    constructor
    · rintro ⟨i,h,e⟩
      exact (separate i h).imp (fun l => ⟨i,l,e⟩) (fun r => ⟨i,r,e⟩)
    · rintro (⟨i,h,e⟩|⟨i,h,e⟩)
      · exact ⟨i,List.mem_append_of_mem_left _ h,e⟩
      · exact ⟨i,List.mem_append_of_mem_right _ h,e⟩
  induction p with
  | atom i =>
    cases h : assign i <;> simp [interpret,letters,List.mem_cons,h]
  | neg p hp =>
    rw [letters,← propext hp,interpret]
    cases interpret assign p <;> simp
  | disj p q hp hq | nor p q hp hq =>
    rw [letters,split,← propext hp,← propext hq,interpret]
    cases interpret assign p <;> cases interpret assign q <;> simp

-- 若一个句子已得到解释，补齐别处的空位不会改变它。
theorem preservesReading (a b : I → Option A)
    (extendsMap : ∀ i x, a i = some x → b i = some x)
    (p : Formula I) (q : Formula A) (got : interpret a p = some q) :
    interpret b p = some q := by
  induction p generalizing q with
  | atom i =>
    cases e : a i with
    | none => simp [interpret,e] at got
    | some x => simpa [interpret,extendsMap i x e] using (by simpa [interpret,e] using got :
        Formula.atom x = q)
  | neg p ih =>
    cases e : interpret a p with
    | none => simp [interpret,e] at got
    | some x => rw [interpret,ih _ e]; rw [interpret,e] at got; exact got
  | disj p r hp hr | nor p r hp hr =>
    cases e : interpret a p with
    | none => simp [interpret,e] at got
    | some x =>
      cases f : interpret a r with
      | none => simp [interpret,e,f] at got
      | some y => rw [interpret,hp _ e,hr _ f]; rw [interpret,e,f] at got; exact got

-- 4.461–4.4611 对读 6.54。解释前的空缺与解释后的恒真、恒假有不同判据。
theorem missingIsNotExtreme (i : I) (x : A) :
    let t : Formula I := .disj (.atom i) (.neg (.atom i))
    let c : Formula I := both (.atom i) (.neg (.atom i))
    let blank := fun _ : I => (none : Option A)
    let named := fun _ : I => some x
    interpret blank t = none ∧ interpret blank c = none ∧
    (∃ p, interpret named t = some p ∧ Valid p) ∧
    (∃ q, interpret named c = some q ∧ Impossible q) := by
  exact ⟨rfl,rfl,⟨_,rfl,(extremes (.atom x)).1⟩,⟨_,rfl,(extremes (.atom x)).2⟩⟩

-- 6.54。若把一项指引当作额外逻辑前提，撤去它保持任意结论的条件是
-- 其余前提已经推出它。可撤去性不能刻画读者经过的澄清活动。
theorem removingPremise (remaining : List (Formula A)) (guide : Formula A) :
    (∀ q, Consequence (guide :: remaining) q ↔ Consequence remaining q) ↔
      Consequence remaining guide := by
  constructor
  · intro h
    exact (h _).mp (fun _ premises => premises.1)
  · intro known q
    exact ⟨fun withGuide w rest => withGuide w ⟨known w rest,rest⟩,
      fun without w more => without w more.2⟩

-- 7。固定一个没有两极表达的题目。逻辑表相同，可以有遵守规范和违反规范的说话行为。
-- 不能以一个行为违反规范反驳规范本身。
def Observes (states : I → Formula A → Prop) (utter : I → Prop) :=
  ∀ i, utter i → ∃ p, states i p ∧ Bipolar p

theorem speechNeedsRule (states : I → Formula A → Prop)
    (t : I) (fixed : ∀ p, states t p → ∀ u v, eval u p = eval v p)
    (speech : I → Prop) (ok : Observes states speech) :
    ¬ speech t ∧ ∃ changed : I → Prop,
      changed t ∧ (∀ i, i ≠ t → (changed i ↔ speech i)) ∧ ¬ Observes states changed := by
  let changed := fun i => i = t ∨ speech i
  have yes : changed t := Or.inl rfl
  exact ⟨silenceUnderRule _ _ ok t fixed,changed,yes,
    fun _ ne => ⟨fun h => h.resolve_left ne,Or.inr⟩,
    fun h => silenceUnderRule _ _ h t fixed yes⟩

end PhilosophyLean.TractatusLimits

namespace PhilosophyLean.AufbauObjects

open PhilosophyLean.Aufbau PhilosophyLean.AufbauBasis PhilosophyLean.Carnap

variable {A B C E F P : Type} {m : Threshold} {c : Census E} {r : Rel E}

/-! III D §§84–87，第二份 PDF 10–13，书页 119–122。
先给心理描述所需的条件。下文第四部用有成员和有圈覆盖的性质类作正式重建。
§85 的双条件从心理描述读回去需排除别的性质代为连接两个体验。 -/
def allAcross (p : Rel E) (a b : ClassOf E) :=
  ∀ x y, a x → b y → p x y

theorem recoverNearness (has : E → C → Prop) (near : Rel C)
    (pure : ∀ d, ∃ x, ∀ t, has x t ↔ t = d) (a b : C) :
    allAcross (approximate has near) (colour has a) (colour has b) ↔ near a b := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := pure a
    obtain ⟨y,hy⟩ := pure b
    obtain ⟨i,j,u,v,p⟩ := h x y ((hx a).mpr rfl) ((hy b).mpr rfl)
    rwa [(hx i).mp u,(hy j).mp v] at p
  · exact fun h _ _ u v => ⟨a,b,u,v,h⟩

/-- 两个体验各有一种专属的性质，同时都带第三种。毋须把性质类等同。 -/
theorem maskedDifference :
    let has : Bool → Option Bool → Prop := fun x y => y = none ∨ y = some x
    (∀ x, colour has (some false) x ↔ x = false) ∧
    (∀ x, colour has (some true) x ↔ x = true) ∧
    allAcross (approximate has Eq) (colour has (some false)) (colour has (some true)) ∧
    (some false : Option Bool) ≠ some true := by
  intro has
  refine ⟨?_,?_,fun _ _ _ _ => ⟨none,none,Or.inl rfl,Or.inl rfl,rfl⟩,by decide⟩
  all_goals intro x; cases x <;> simp [colour,has]

theorem oneSense (sym : IsSymmetric r) (a b : Quality m c r) :
    Sense a b ↔ Sense a = Sense b := by
  constructor
  · intro h
    exact funext fun x => propext (intersectingCoincide (R := Chain (@Aq E m c r)) (fun _ _ _ p q => Chain.join p q)
      (senseCircle sym a) (senseCircle sym b) h (.one (qualityReflexive b)) x)
  · intro h
    rw [h]
    exact .one (qualityReflexive b)

def maximalQuality (a : Quality m c r) :=
  ∀ b : Quality m c r, Included a.members b.members → Included b.members a.members

def maximalStep (a b : Quality m c r) := maximalQuality a ∧ maximalQuality b ∧ Aq a b

abbrev Sample (mode : Threshold) := Quality mode six (Ae memory)

theorem asSample (mode : Threshold) (k : ClassOf (Fin 6))
    (ok : QualityTest .prose six (Ae memory) k) (present : ∃ x, k x)
    (cover : ∃ l, Circle (Ae memory) l ∧ Included k l) :
    ∃ q : Sample mode, q.members = k := by
  have tests : QualityTest mode six (Ae memory) k := by
    cases mode
    · exact proseImpliesFormula ok
    · exact ok
  exact ⟨⟨k,present,tests,cover⟩,rfl⟩

theorem sampleClasses (mode : Threshold) :
    ∃ a b d : Sample mode, a.members = leftSet ∧ b.members = rightSet ∧
      d.members = coreSet := by
  obtain ⟨u,v,w,sub,_⟩ := nestedTests
  have l := (twoCircles _).mpr (.inl (rfl : leftSet = leftSet))
  have t := (twoCircles _).mpr (.inr (rfl : rightSet = rightSet))
  obtain ⟨a,p⟩ := asSample mode _ v ⟨0,by unfold leftSet; decide⟩ ⟨_,l,fun _ h => h⟩
  obtain ⟨b,q⟩ := asSample mode _ w ⟨5,by unfold rightSet; decide⟩ ⟨_,t,fun _ h => h⟩
  obtain ⟨d,s⟩ := asSample mode _ u ⟨2,rfl⟩ ⟨_,l,sub⟩
  exact ⟨a,b,d,p,q,s⟩

theorem circleIsMaximal (a : Quality m c r) (h : Circle r a.members) :
    maximalQuality a := by
  intro b sub
  obtain ⟨k,hk,inc⟩ := b.covered
  exact fun x hx => circleMaximal h hk (fun t ht => inc t (sub t ht)) x (inc x hx)

/-- 若链只能经过极大的性质类，始点本身是圈，则链上每一步都不能走出始点。 -/
theorem maximalChainFixed (sym : IsSymmetric r) {a b : Quality m c r} (h : Circle r a.members)
    (p : Chain maximalStep a b) : b.members = a.members := by
  induction p with
  | @one u v e =>
    have sub : Included v.members u.members := fun x hx =>
      h.closed x (fun y hy => sym _ _ (e.2.2 y x hy hx))
    exact funext fun x => propext ⟨sub x,e.2.1 u sub x⟩
  | join _ _ ih ik =>
    have eq := ih h
    exact (ik (eq.symm ▸ h)).trans eq

/-- §81 的真包含影响 §85 的感觉类。两个极大的类由第三个真子类搭桥。
删去非极大类后再取链，两者分开。两种半数阈值均如此。 -/
theorem bridgeChangesSenses (mode : Threshold) :
    ∃ a b d : Sample mode, maximalQuality a ∧ maximalQuality b ∧ ¬ maximalQuality d ∧
      Aq a d ∧ Aq d b ∧ ¬ Aq a b ∧ Sense a = Sense b ∧ ¬ Chain maximalStep a b := by
  obtain ⟨a,b,d,ea,eb,ed⟩ := sampleClasses mode
  have l := (twoCircles a.members).mpr (.inl ea)
  have t := (twoCircles b.members).mpr (.inr eb)
  have ad : Included d.members a.members := by rw [ea,ed]; exact nestedTests.2.2.2.1
  have db : Included d.members b.members := by
    rw [ed,eb]
    exact fun _ h => Nat.le_of_eq (Eq.symm h)
  have pa : Aq a d := fun x y hx hy => l.paired _ _ hx (ad y hy)
  have pb : Aq d b := fun x y hx hy => t.paired _ _ (db x hx) hy
  have ab : ¬ Aq a b := by
    intro h
    exact (by unfold Ae memory leftSet rightSet; decide : ¬ Ae memory 0 5)
      (h 0 5 (by rw [ea]; unfold leftSet; decide) (by rw [eb]; unfold rightSet; decide))
  have sym := (partialSimilarity memory).1
  refine ⟨a,b,d,circleIsMaximal a l,circleIsMaximal b t,?_,pa,pb,ab,
    (oneSense sym a b).mp (.join (.one pa) (.one pb)),?_⟩
  · intro h
    have k := h a ad
    rw [ed,ea] at k
    exact nestedTests.2.2.2.2 k
  · intro h
    have e := maximalChainFixed sym l h
    exact ab (fun x y hx hy => l.paired _ _ hx (e ▸ hy))

/-- §86 提出按整类刻画。§115 的正式式则在点上测维。此处只使用指标，
并不由感觉域的存在推断维数，尤其不假定点在所属类外也有维数 5。 -/
theorem identifyVision (sym : IsSymmetric r)
    (dim : ClassOf (Quality m c r) → Quality m c r → Nat)
    (v : Quality m c r)
    (inside : ∀ a q, dim (Sense a) q = 5 → Sense a q)
    (five : ∀ q, Sense v q → dim (Sense v) q = 5)
    (only : ∀ a q, dim (Sense a) q = 5 → Sense v a) :
    Visual dim = Sense v ∧
    ∀ p : ClassOf (Quality m c r) → Prop, p (Visual dim) ↔ p (Sense v) := by
  have key : Visual dim = Sense v := by
    funext q
    apply propext
    constructor
    · rintro ⟨a,h⟩
      rw [(oneSense sym v a).mp (only a q h)]
      exact inside a q h
    · exact fun h => ⟨v,five q h⟩
  exact ⟨key,fun p => by rw [key]⟩

/-- §87 的推移只取正长链。与一切传递扩张共有的边恰是链上的边。 -/
def transitive (p : Rel A) := ∀ x y z, p x y → p y z → p x z

theorem obligatoryOrder (p : Rel A) (x y : A) :
    Chain p x y ↔ ∀ q : Rel A, transitive q → (∀ a b, p a b → q a b) → q x y := by
  constructor
  · intro h q t sub
    induction h with
    | one e => exact sub _ _ e
    | join _ _ ih ik => exact t _ _ _ ih ik
  · exact fun h => h (Chain p) (fun _ _ _ a b => .join a b) (fun _ _ a => .one a)

/-- §87、§120。一张表给出的三对体验容许两个互相冲突的无并列时标。 -/
def otherDate (x : Fin 6) := (x.val + 4) % 6

theorem timeUnderdetermined :
    (∀ x y, threePairs x y → x.val < y.val ∧ otherDate x < otherDate y) ∧
    (∀ x y, otherDate x = otherDate y → x = y) ∧
    (0 : Fin 6).val < (2 : Fin 6).val ∧ otherDate 2 < otherDate 0 ∧
    ¬ Chain threePairs 0 2 ∧ ¬ Chain threePairs 2 0 := by
  have up : ∀ x y, threePairs x y → otherDate x < otherDate y := by
    unfold otherDate threePairs; decide
  refine ⟨fun _ _ h => ⟨h.2,up _ _ h⟩,by unfold otherDate; decide,by decide,
    by unfold otherDate; decide,?_,?_⟩
  · exact fun h => (by unfold otherDate; decide : ¬ otherDate 0 < otherDate 2)
      (chainEarlier otherDate up h)
  · exact fun h => (by decide : ¬ (2 : Fin 6).val < (0 : Fin 6).val)
      (chainEarlier Fin.val (fun _ _ e => e.2) h)

end PhilosophyLean.AufbauObjects

namespace PhilosophyLean.AufbauObjects

open PhilosophyLean.Aufbau PhilosophyLean.AufbauBasis PhilosophyLean.Carnap

variable {A E F P : Type} {m : Threshold} {c : Census E} {r : Rel E}

/-! III D §§88–94，书页 123–132。位置归属、邻位、颜色与感觉。
“正确位置”在本段指检验用的独立分配。空位和同现都指一次体验内的情形。 -/
def vacant (appears : A → E → Prop) (seat : ClassOf A) (t : E) :=
  ∀ b, seat b → ¬ appears b t

theorem falseAccession (appears : A → E → Prop) (seat : ClassOf A)
    (a : A) (outside : ¬ seat a) :
    (∀ b, seat b → SeparateOrSame appears a b) ↔
    ∀ t, appears a t → vacant appears seat t := by
  constructor
  · intro h t ht b hb
    exact (h b hb).resolve_left (fun e => outside (e.symm ▸ hb)) t ht
  · exact fun h b hb => Or.inr (fun t ht => h t ht b hb)

/-- 若每一次都有人占据该位置，每种候选性质又都出现过，
此位置的性质已组成极大圈。不能就此排除由其他位置拼成的圈。 -/
theorem filledSeat (appears : A → E → Prop) (seat : ClassOf A)
    (exclusive : ∀ x y, seat x → seat y → x ≠ y → ∀ t, appears x t → ¬ appears y t)
    (full : ∀ t, ∃ x, seat x ∧ appears x t)
    (present : ∀ x, ∃ t, appears x t) :
    Circle (SeparateOrSame appears) seat := by
  constructor
  · intro x y hx hy
    by_cases e : x = y
    · exact Or.inl e
    · exact Or.inr (exclusive x y hx hy e)
  · intro a h
    apply Classical.byContradiction
    intro outside
    obtain ⟨t,p⟩ := present a
    obtain ⟨b,hb,q⟩ := full t
    exact (falseAccession appears seat a outside).mp h t p b hb q

/-- 三种性质。两个端点同现，中间的一种在另一次体验里单独出现。 -/
def observed (a : Option Bool) (t : Bool) := if a = none then t = true else t = false

theorem observationGraph : SeparateOrSame observed = harmony := by
  funext a b
  apply propext
  cases a <;> cases b <;> simp [SeparateOrSame,observed,harmony]
  exact fun h => Bool.noConfusion (h false)

theorem ambiguousSeat :
    (∀ a, ∃ t, observed a t) ∧
    (∀ u : Bool, ∃ p : Place (SeparateOrSame observed), AtPlace p (some u)) ∧
    ¬ (∃ p : Place (SeparateOrSame observed), AtPlace p none) := by
  rw [observationGraph]
  have ring (u : Bool) : Circle harmony (fun x => x = none ∨ x = some u) :=
    (chordCircles u _).mpr ⟨u,fun _ => Iff.rfl⟩
  refine ⟨?_,?_,?_⟩
  · rintro (_|u)
    · exact ⟨true,rfl⟩
    · exact ⟨false,rfl⟩
  · intro u
    have yes : Exclusive harmony (fun x => x = none ∨ x = some u) (some u) := by
      refine ⟨Or.inr rfl,?_⟩
      intro k h member
      obtain ⟨z,e⟩ := (chordCircles u k).mp h
      have eq := Option.some.inj (((e _).mp member).resolve_left (by simp))
      subst z
      exact fun x => (e x).mp
    exact ⟨⟨_,ring u,⟨_,yes⟩⟩,yes⟩
  · rintro ⟨p,h⟩
    have add (u : Bool) : p.circle (some u) :=
      h.2 _ (ring u) (Or.inl rfl) _ (Or.inr rfl)
    have both := p.maximal.paired _ _ (add false) (add true)
    simp [harmony] at both

/-- 在确实只有一个互斥圈的例子里，两个性质各出现一次，彼此不相似。
邻位定义在同一位置也可成立。 -/
theorem onePairIsEnough :
    ∃ p : Place (SeparateOrSame (@Eq Bool)),
      Neighbours Eq p p ∧ ¬ (∀ a b, AtPlace p a → AtPlace p b → a = b) := by
  have big : Circle (SeparateOrSame (@Eq Bool)) (fun _ => True) := by
    refine ⟨?_,fun _ _ => trivial⟩
    intro x y _ _
    by_cases h : x = y
    · exact Or.inl h
    · exact Or.inr (fun _ a b => h (a.trans b.symm))
  have yes (x : Bool) : Exclusive (SeparateOrSame (@Eq Bool)) (fun _ => True) x :=
    ⟨trivial,fun _ _ _ _ _ => trivial⟩
  exact ⟨⟨_,big,⟨_,yes false⟩⟩,⟨false,false,yes false,yes false,rfl⟩,
    fun all => Bool.false_ne_true (all false true (yes false) (yes true))⟩

/-- §90。只有共同邻位确实提供区别见证，才能由局部邻域相同推出同色。
再要穷尽每个同色类，还须各处的同色样本能接成链。 -/
theorem colourRecovery {s u : Rel A} (tone : A → F)
    (witness : ∀ p q t : Place u, Neighbours s p q → Neighbours s p t →
      Neighbours s q t → ∀ a b, AtPlace p a → AtPlace q b → tone a ≠ tone b →
        ∃ z, AtPlace t z ∧ ¬ (s a z ↔ s b z))
    (covered : ∀ a b, tone a = tone b →
      Chain (fun x y => x = y ∨ (LocalColour u s x y ∧ tone x = tone y)) a b)
    (a b : A) : sameColour u s a b ↔ tone a = tone b := by
  constructor
  · intro h
    induction h with
    | one e =>
      rcases e with rfl|⟨p,q,t,h,k,l,x,y,matchQ⟩
      · rfl
      · apply Classical.byContradiction
        intro n
        obtain ⟨z,hz,d⟩ := witness p q t h k l _ _ x y n
        exact d (matchQ z hz)
    | join _ _ i j => exact i.trans j
  · intro h
    have ready := covered a b h
    clear h
    induction ready with
    | one e => exact Chain.one (e.imp_right And.left)
    | join _ _ i j => exact Chain.join i j

def coSeen (_ : Fin 3) (_ : Unit) := True
def spot (x : Fin 3) : Place (SeparateOrSame coSeen) := by
  have same (a b : Fin 3) (h : SeparateOrSame coSeen a b) : a = b :=
    h.resolve_right (fun k => k () trivial trivial)
  have circle : Circle (SeparateOrSame coSeen) (fun y => y = x) :=
    ⟨fun _ _ a b => Or.inl (a.trans b.symm),fun y h => same y x (h x rfl)⟩
  exact ⟨_,circle,⟨x,rfl,fun _ k p y q => same y x (k.paired y x q p)⟩⟩

theorem atSpot (x : Fin 3) : AtPlace (spot x) x := by
  exact ⟨rfl,fun _ k p y q => (k.paired y x q p).resolve_right
    (fun impossible => impossible () trivial trivial)⟩

def paint (x : Fin 3) : Fin 4 := if x = 1 then 1 else 0
def toneNear (f g : Fin 4) := f.val / 2 = g.val / 2 ∨ f.val % 2 = g.val % 2
def visibleNear (x y : Fin 3) := toneNear (paint x) (paint y)

/-- 四种可能颜色中任意两种可分。三个位置实际只出现两种颜色，
共同邻位少了检验用的颜色，因而连不同色也被局部判准接上。 -/
theorem sparsePalette :
    (∀ f g : Fin 4, f ≠ g → ∃ z, toneNear f z ∧ ¬ toneNear g z) ∧
    paint 0 ≠ paint 1 ∧ coSeen 0 () ∧ coSeen 1 () ∧
    LocalColour (SeparateOrSame coSeen) visibleNear 0 1 ∧
    sameColour (SeparateOrSame coSeen) visibleNear 0 1 := by
  have any : ∀ a b, visibleNear a b := by unfold visibleNear toneNear paint; decide
  have nb (a b : Fin 3) : Neighbours visibleNear (spot a) (spot b) :=
    ⟨a,b,atSpot a,atSpot b,any a b⟩
  have step : LocalColour (SeparateOrSame coSeen) visibleNear 0 1 :=
    ⟨spot 0,spot 1,spot 2,nb 0 1,nb 0 2,nb 1 2,atSpot 0,atSpot 1,
      fun _ _ => ⟨fun _ => any _ _,fun _ => any _ _⟩⟩
  refine ⟨?_,by unfold paint; decide,trivial,trivial,step,.one (Or.inr step)⟩
  have cases : ∀ f g : Fin 4, f ≠ g →
      (toneNear f 0 ∧ ¬ toneNear g 0) ∨ (toneNear f 1 ∧ ¬ toneNear g 1) ∨
      (toneNear f 2 ∧ ¬ toneNear g 2) ∨ (toneNear f 3 ∧ ¬ toneNear g 3) := by
    unfold toneNear
    decide
  intro f g n
  rcases cases f g n with h|h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩

/-- §§91–92。转到只取注视点的方案时，在交界处允许两种颜色同时出现。
旧的位置归属若要求二者同位，便与此前排斥同现的条件冲突。 -/
theorem focalBoundary (appears : A → E → Prop) (a b : A) (t : E)
    (distinct : a ≠ b) (here : appears a t) (there : appears b t) :
    ¬ ∃ p : Place (SeparateOrSame appears), AtPlace p a ∧ AtPlace p b := by
  rintro ⟨p,h,k⟩
  exact samePlaceExcludes p h k distinct t here there

/-- §93。体验不同，同一性质的出现便已是两次不同的感觉。 -/
theorem tokenDifference (q : Quality m c r) {x y : E}
    (a : q.members x) (b : q.members y) (diff : x ≠ y) :
    ∃ u v : Sensation m c r, u.quality = v.quality ∧ u.experience ≠ v.experience ∧ u ≠ v := by
  obtain ⟨u,hu,ku⟩ := (decomposition x q).mp a
  obtain ⟨v,hv,kv⟩ := (decomposition y q).mp b
  have n : u.experience ≠ v.experience := fun e => diff (hu.symm.trans (e.trans hv))
  exact ⟨u,v,ku.trans kv.symm,n,fun e => n (congrArg Sensation.experience e)⟩

/-- §94 的保持原则取一特例。每时刻观察同一视线上的同色物，
两种固定深度都保持形状、位置和颜色。单靠无变化尚未选定深度。 -/
theorem stableDepth (ray : E → P → Prop) (t : E) (p q : P) (diff : p ≠ q)
    (visible : ∀ x, ray x p ∧ ray x q) :
    ∃ a b : E → P, (∀ x, ray x (a x) ∧ ray x (b x)) ∧
      (∀ x y, a x = a y ∧ b x = b y) ∧ a t ≠ b t :=
  ⟨fun _ => p,fun _ => q,visible,fun _ _ => ⟨rfl,rfl⟩,diff⟩

end PhilosophyLean.AufbauObjects

namespace PhilosophyLean.AufbauObjects

open PhilosophyLean.Aufbau PhilosophyLean.AufbauBasis PhilosophyLean.Carnap

variable {A B E F : Type}

/-! III E §§95–103，书页 133–143。四种说法在同一对象上如何核查。
以下区分定义唯一、认出原对象及操作清单。用两个方向的成员查询表示回写。 -/
theorem namingAndRecognition (d : ClassOf E) (name : E) :
    (∃ k, Describes (fun t : ClassOf E => ∀ x, t x ↔ d x) k) ∧
      (Describes d name ↔ d = fun x => x = name) := by
  refine ⟨⟨d,fun _ => Iff.rfl,fun _ h => funext fun x => propext (h x)⟩,?_⟩
  constructor
  · intro h
    exact funext fun x => propext ⟨h.2 x,fun e => e.symm ▸ h.1⟩
  · rintro rfl
    exact ⟨rfl,fun _ h => h⟩

/-- §100。科学家能逐项核对识别标志。现在检验已选定的有限清单，
不从检验步骤推断实际辨认时曾在心中逐步运行算法。 -/
def checkSigns (look : E → A → Bool) (signs : List A) (x : E) :=
  signs.all (look x)

theorem recognitionCheck (look : E → A → Bool) (signs : List A) (kind : ClassOf E) :
    (∀ x, checkSigns look signs x = true ↔ kind x) ↔
    (∀ x, kind x → ∀ a, a ∈ signs → look x a = true) ∧
    (∀ x, ¬ kind x → ∃ a, a ∈ signs ∧ look x a = false) := by
  simp only [checkSigns,List.all_eq_true]
  constructor
  · intro h
    refine ⟨fun x => (h x).mpr,?_⟩
    intro x n
    apply Classical.byContradiction
    intro none
    apply n
    apply (h x).mp
    intro a ha
    cases e : look x a with
    | false => exact False.elim (none ⟨a,ha,e⟩)
    | true => rfl
  · rintro ⟨u,v⟩ x
    refine ⟨?_,u x⟩
    intro h
    apply Classical.byContradiction
    intro n
    obtain ⟨a,ha,e⟩ := v x n
    exact Bool.noConfusion ((h a ha).symm.trans e)

/-- §§101–102。能用保存的资料作外延判定，恰当两份同样的留存资料没有
两种不同判定。把相同的边表读成相同的关系，允许表目重排和重复记录。 -/
theorem retainEnough (record : E → List (A × A)) (p : ClassOf E) :
    (∃ f : ClassOf (Rel A), ∀ x, p x ↔ f (Listed (record x))) ↔
      ∀ x y, (∀ a b, (a,b) ∈ record x ↔ (a,b) ∈ record y) → (p x ↔ p y) := by
  rw [AufbauUse.throughMeaning]
  constructor
  · exact fun h x y e => h x y (funext fun a => funext fun b => propext (e a b))
  · exact fun h x y e => h x y (fun a b => iff_of_eq (congrFun (congrFun e a) b))

def outgoing [DecidableEq A] (pairs : List (A × A)) (x : A) :=
  (pairs.filter (fun t => decide (t.1 = x))).map Prod.snd

def incoming [DecidableEq A] (pairs : List (A × A)) (x : A) :=
  (pairs.filter (fun t => decide (t.2 = x))).map Prod.fst

def memberships [DecidableEq A] (classes : List (B × List A)) (x : A) :=
  (classes.filter (fun t => decide (x ∈ t.2))).map Prod.fst

theorem recordBack [DecidableEq A] (pairs : List (A × A)) (classes : List (B × List A))
    (x y : A) (b : B) :
    (y ∈ outgoing pairs x ↔ Listed pairs x y) ∧
    (y ∈ incoming pairs x ↔ Listed pairs y x) ∧
    (b ∈ memberships classes x ↔ ∃ row, (b,row) ∈ classes ∧ x ∈ row) := by
  simp only [outgoing,incoming,memberships,List.mem_map,List.mem_filter,decide_eq_true_eq,Listed]
  refine ⟨⟨?_,fun h => ⟨(x,y),⟨h,rfl⟩,rfl⟩⟩,⟨?_,fun h => ⟨(y,x),⟨h,rfl⟩,rfl⟩⟩,?_,?_⟩
  · rintro ⟨⟨a,d⟩,⟨h,rfl⟩,rfl⟩
    exact h
  · rintro ⟨⟨a,d⟩,⟨h,rfl⟩,rfl⟩
    exact h
  · rintro ⟨⟨a,row⟩,⟨h,u⟩,rfl⟩
    exact ⟨row,h,u⟩
  · rintro ⟨row,h,u⟩
    exact ⟨(b,row),⟨h,u⟩,rfl⟩

theorem appendMember (x : A) (u v : List A) : x ∈ u ++ v ↔ x ∈ u ∨ x ∈ v := by
  induction u with
  | nil => simp
  | cons y ys ih => simp only [List.cons_append,List.mem_cons,ih,or_assoc]

/-- 对象原来的边清单不改，新关系的方向各自增加。 -/
theorem moreDescription [DecidableEq A] (u v : List (A × A)) (x y : A) :
    (y ∈ outgoing (u ++ v) x ↔ y ∈ outgoing u x ∨ y ∈ outgoing v x) ∧
    (y ∈ incoming (u ++ v) x ↔ y ∈ incoming u x ∨ y ∈ incoming v x) := by
  have h := fun t => recordBack t [] x y ()
  rw [(h _).1,(h u).1,(h v).1,(h _).2.1,(h u).2.1,(h v).2.1]
  exact ⟨appendMember _ _ _,appendMember _ _ _⟩

/-! §§103–105，书页 143–146。把规则应用限制在关系的域内。
第 1 条用前段 fieldOfList。第 2–6 条先给出自反对称关系，
第 7–9 条再决定是否取链。第 4 条的非传递性需重验。 -/
def reflOn (p : Rel A) := ∀ x, p x x
def trivialChain (p : Rel A) := ∀ x y, Chain p x y
def withId (p : Rel A) := fun x y => p x y ∨ x = y
def withInverse (p : Rel A) := fun x y => p x y ∨ p y x

theorem ruleSix (p : Rel A) (sym : IsSymmetric p) (t : transitive p) :
    ∀ x, Field p x → p x x := by
  rintro x ⟨y,h|h⟩
  · exact t x y x h (sym x y h)
  · exact t x y x (sym y x h) h

theorem ruleFour :
    let p := fun x y : Bool => x ≠ y
    IsSymmetric p ∧ ¬ reflOn p ∧ ¬ transitive p ∧ trivialChain p ∧
      (∀ x, Field p x) ∧ transitive (withId p) := by
  intro p
  refine ⟨fun _ _ h => Ne.symm h,fun h => h true rfl,
    fun h => h true false true (by decide) (by decide) rfl,?_,?_,?_⟩
  · intro x y
    by_cases h : x = y
    · subst y
      cases x
      · exact .join (y := true) (.one (by decide)) (.one (by decide))
      · exact .join (y := false) (.one (by decide)) (.one (by decide))
    · exact .one h
  · intro x
    cases x
    · exact ⟨true,.inl (by decide)⟩
    · exact ⟨false,.inl (by decide)⟩
  · intro x _ z _ _
    by_cases e : x = z
    · exact .inr e
    · exact .inl e

/-- 第 4 条补入自环后仍不传递，恰要求原关系存在一条首尾不同又未封闭的二步路。 -/
theorem ruleFourCriterion (p : Rel A) :
    transitive (withId p) ↔ ∀ x y z, p x y → p y z → x ≠ z → p x z := by
  constructor
  · exact fun h x y z a b n => (h x y z (.inl a) (.inl b)).resolve_right n
  · rintro h x y z (a|rfl) (b|rfl)
    · by_cases e : x = z
      · exact .inr e
      · exact .inl (h _ _ _ a b e)
    · exact .inl a
    · exact .inl b
    · exact .inr rfl

inductive Prepare (p : Rel A) : Rel A → Prop where
  | r2 : ¬ IsSymmetric p → ¬ reflOn p → Prepare p (Ae p)
  | r3 : ¬ IsSymmetric p → reflOn p → Prepare p (withInverse p)
  | r4 : IsSymmetric p → ¬ reflOn p → ¬ transitive p → trivialChain p → Prepare p (withId p)
  | r5 : IsSymmetric p → ¬ reflOn p → ¬ transitive p → ¬ trivialChain p →
      Prepare p (withId (Chain p))
  | r6 : IsSymmetric p → ¬ reflOn p → transitive p → Prepare p (withId p)
  | ready : IsSymmetric p → reflOn p → Prepare p p

theorem prepareCases (p : Rel A) : ∃ q, Prepare p q ∧ IsSymmetric q ∧ reflOn q := by
  by_cases s : IsSymmetric p
  · by_cases r : reflOn p
    · exact ⟨p,.ready s r,s,r⟩
    have add : IsSymmetric (withId p) ∧ reflOn (withId p) :=
      ⟨fun x y h => h.imp (s x y) Eq.symm,fun _ => Or.inr rfl⟩
    by_cases t : transitive p
    · exact ⟨_,.r6 s r t,add⟩
    by_cases e : trivialChain p
    · exact ⟨_,.r4 s r t e,add⟩
    · exact ⟨_,.r5 s r t e,fun x y h => h.imp (chainSymmetric s x y) Eq.symm,fun _ => Or.inr rfl⟩
  · by_cases r : reflOn p
    · exact ⟨_,.r3 s r,fun _ _ h => Or.symm h,fun x => Or.inl (r x)⟩
    · exact ⟨_,.r2 s r,partialSimilarity p⟩

inductive Analyse (p : Rel A) : Rel A → Prop where
  | r7 : ¬ transitive p → ¬ trivialChain p → Analyse p (Chain p)
  | r8 : ¬ transitive p → trivialChain p → Analyse p p
  | r9 : transitive p → Analyse p p

/-- 重新检查准备后的关系，再判断以第 8 条取一般的圈，
还是直接、或经第 7 条转到第 9 条取相交即同一的抽象类。 -/
theorem ruleSelection (p : Rel A) :
    ∃ q r, Prepare p q ∧ Analyse q r ∧ IsSymmetric r ∧ reflOn r ∧
      ((¬ transitive r ∧ trivialChain r) ∨
       (transitive r ∧ ∀ x, Circle r (r x) ∧ ∀ k, Circle r k → k x → k = r x)) := by
  obtain ⟨q,h,s,f⟩ := prepareCases p
  by_cases t : transitive q
  · exact ⟨_,_,h,.r9 t,s,f,.inr ⟨t,abstractionAt s f t⟩⟩
  by_cases all : trivialChain q
  · exact ⟨_,_,h,.r8 t all,s,f,.inl ⟨t,all⟩⟩
  · have ct : transitive (Chain q) := fun _ _ _ a b => .join a b
    have cr : reflOn (Chain q) := fun x => .one (f x)
    exact ⟨_,_,h,.r7 t all,chainSymmetric s,cr,.inr
      ⟨ct,abstractionAt (chainSymmetric s) cr ct⟩⟩

/-- 第 10–11 条的“少”与“系统的”重叠仍需实质判据。
在第 10 条取圈作成分时，两个不同的极大圈不可能全体交叉相似。
若要在第 12 条得到不同成分间的边，必须留心第 11 条的分割。 -/
theorem noCrossingCircles {p : Rel A} (s : IsSymmetric p)
    {k l : ClassOf A} (a : Circle p k) (b : Circle p l) :
    allAcross p k l ↔ k = l := by
  constructor
  · intro h
    exact funext fun x => propext
      ⟨fun hx => b.closed x (fun y hy => h x y hx hy),
       fun hx => a.closed x (fun y hy => s y x (h y x hy hx))⟩
  · rintro rfl
    exact a.paired

end PhilosophyLean.AufbauObjects

namespace PhilosophyLean.AufbauObjects

open PhilosophyLean.Aufbau PhilosophyLean.AufbauBasis PhilosophyLean.Carnap

variable {A B E : Type} {m : Threshold} {c : Census E} {r : Rel E}

/-! IV A §§106–111，书页 147–152。对照 L1 的经验检验、L2–3 的演绎证明。
§107 把不相容读为不能同真。从否定全称到存在用经典逻辑。 -/
def clash (p q : Prop) := ¬ (p ∧ q)

theorem firstConnectives (p q : Prop) (f : E → Prop) (x y : E) :
    (clash p p ↔ ¬ p) ∧ (clash (clash p q) (clash p q) ↔ p ∧ q) ∧
    (clash (clash p p) (clash q q) ↔ p ∨ q) ∧
    ((¬ ∀ t, clash (f t) (f t)) ↔ ∃ t, f t) ∧
    ((∀ g : E → Prop, g x → g y) ↔ x = y) := by
  have dn (a : Prop) : clash a a ↔ ¬ a :=
    ⟨fun n u => n ⟨u,u⟩,fun n h => n h.1⟩
  refine ⟨dn _,?_,?_,?_,?_⟩
  · rw [dn]
    exact ⟨fun h => Classical.byContradiction h,fun h k => k h⟩
  · rw [dn p,dn q]
    exact ⟨fun h => Classical.byContradiction (fun k =>
      h ⟨fun a => k (.inl a),fun a => k (.inr a)⟩),
      fun h k => h.elim k.1 k.2⟩
  · simp only [dn]
    exact ⟨fun h => Classical.byContradiction (fun n => h (fun t ht => n ⟨t,ht⟩)),
      fun ⟨t,ht⟩ n => n t ht⟩
  · exact ⟨fun h => h (fun z => x = z) rfl,fun e _ h => e ▸ h⟩

def checkL1 [DecidableEq E] (pairs : List (E × E)) :=
  pairs.all (fun p => decide ((p.2,p.1) ∉ pairs))

theorem listAsymmetry [DecidableEq E] (pairs : List (E × E)) :
    checkL1 pairs = true ↔ ∀ x y, Listed pairs x y → ¬ Listed pairs y x := by
  simp only [checkL1,List.all_eq_true,decide_eq_true_eq,Listed]
  exact ⟨fun h x y => h (x,y),fun h p => h p.1 p.2⟩

def endpoints (pairs : List (E × E)) := pairs.map Prod.fst ++ pairs.map Prod.snd
def completePairs (pairs : List (E × E)) :=
  pairs ++ (pairs.map (fun p => (p.2,p.1)) ++ (endpoints pairs).map (fun a => (a,a)))

theorem endpointList (pairs : List (E × E)) (x : E) :
    x ∈ endpoints pairs ↔ Field (Listed pairs) x := by
  rw [fieldOfList,endpoints,appendMember,List.mem_map,List.mem_map]
  constructor
  · rintro (⟨p,h,e⟩|⟨p,h,e⟩)
    · exact ⟨p,h,.inl e⟩
    · exact ⟨p,h,.inr e⟩
  · rintro ⟨p,h,e|e⟩
    · exact .inl ⟨p,h,e⟩
    · exact .inr ⟨p,h,e⟩

theorem buildAe (pairs : List (E × E)) (x y : E) :
    Listed (completePairs pairs) x y ↔ Listed pairs x y ∨ Listed pairs y x ∨
      (x = y ∧ Field (Listed pairs) x) := by
  unfold Listed completePairs
  rw [appendMember,appendMember,List.mem_map,List.mem_map]
  apply or_congr Iff.rfl
  constructor
  · rintro (⟨⟨a,b⟩,h,e⟩|⟨a,h,e⟩)
    · change (b,a) = (x,y) at e
      cases e
      exact .inl h
    · cases e
      exact .inr ⟨rfl,(endpointList pairs _).mp h⟩
  · rintro (h|⟨rfl,h⟩)
    · exact .inl ⟨(y,x),h,rfl⟩
    · exact .inr ⟨x,(endpointList pairs _).mpr h,rfl⟩

theorem onActualField (pairs : List (E × E)) (x y : Experience (Listed pairs)) :
    Listed (completePairs pairs) x.val y.val ↔ Ae (restrictEr (Listed pairs)) x y := by
  rw [buildAe]
  exact or_congr Iff.rfl (or_congr Iff.rfl
    ⟨fun h => Subtype.eq h.1,fun e => ⟨congrArg Subtype.val e,x.property⟩⟩)

/-- §111。按有限体验清单穷举布尔成员表。重复记录只影响表的长短。
“不能再添一点”与“无严格更大的两两相似类”等价。 -/
def clique (r : Rel E) (k : ClassOf E) := allAcross r k k

theorem pruneExactly (sym : IsSymmetric r) (refl : reflOn r) (k : ClassOf E) :
    Circle r k ↔ clique r k ∧ ∀ l, clique r l → Included k l → Included l k := by
  constructor
  · exact fun h => ⟨h.paired,fun _ hl inc x hx => h.closed x
      (fun y hy => hl x y hx (inc y hy))⟩
  · rintro ⟨h,maximal⟩
    refine ⟨h,?_⟩
    intro a add
    apply maximal (fun x => k x ∨ x = a) _ (fun _ e => Or.inl e) a (Or.inr rfl)
    rintro x y (u|rfl) (v|rfl)
    · exact h _ _ u v
    · exact sym _ _ (add _ u)
    · exact add _ v
    · exact refl _

def choices [DecidableEq E] : List E → List (E → Bool)
  | [] => [fun _ => false]
  | x::xs => choices xs ++ (choices xs).map (fun row t => if t = x then true else row t)

theorem enumerateAll [DecidableEq E] (xs : List E) (p : E → Bool) :
    ∃ row, row ∈ choices xs ∧ ∀ x, row x = true ↔ x ∈ xs ∧ p x = true := by
  induction xs with
  | nil => exact ⟨fun _ => false,by simp [choices],by simp⟩
  | cons a xs ih =>
    obtain ⟨row,inList,h⟩ := ih
    cases e : p a with
    | false =>
      refine ⟨row,(appendMember _ _ _).mpr (.inl inList),?_⟩
      intro x
      by_cases eq : x = a
      · subst x
        simp [h,e]
      · simp [h,eq]
    | true =>
      refine ⟨fun t => if t = a then true else row t,?_,?_⟩
      · apply (appendMember _ _ _).mpr
        exact .inr (List.mem_map.mpr ⟨row,inList,rfl⟩)
      · intro x
        by_cases eq : x = a
        · subst x
          simp [e]
        · simp [eq,h]

def alike (xs : List E) (edge : E → E → Bool) (row : E → Bool) (x : E) :=
  xs.all (fun y => !(row y) || edge x y)

def circles [DecidableEq E] (xs : List E) (edge : E → E → Bool) :=
  (choices xs).filter (fun row => xs.all (fun x => decide (row x = alike xs edge row x)))

theorem listCircles [DecidableEq E] (cs : Census E) (edge : E → E → Bool) (row : E → Bool) :
    row ∈ circles cs.rows edge ↔ Circle (fun x y => edge x y = true) (fun x => row x = true) := by
  have all (x : E) :
      alike cs.rows edge row x = true ↔ ∀ y, row y = true → edge x y = true := by
    rw [alike,List.all_eq_true]
    constructor
    · intro h y hy
      simpa only [hy,Bool.not_true,Bool.false_or] using h y (cs.covers y)
    · intro h y _
      cases e : row y
      · rfl
      · exact h y e
  have listed : row ∈ choices cs.rows := by
    obtain ⟨p,h,k⟩ := enumerateAll cs.rows row
    have eq : p = row := funext fun x => Bool.eq_iff_iff.mpr
      ((k x).trans ⟨And.right,fun q => ⟨cs.covers x,q⟩⟩)
    exact eq ▸ h
  simp only [circles,List.mem_filter,listed,true_and,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    have eq (x : E) : row x = true ↔ ∀ y, row y = true → edge x y = true :=
      (iff_of_eq (congrArg (fun b => b = true) (h x (cs.covers x)))).trans (all x)
    exact ⟨fun x y hx hy => (eq x).mp hx y hy,fun x hx => (eq x).mpr hx⟩
  · intro h x _
    exact Bool.eq_iff_iff.mpr ((Iff.intro (fun a y b => h.paired x y a b) (h.closed x)).trans
      (all x).symm)

theorem circlesFromMemory [DecidableEq E] (cs : Census E) (pairs : List (E × E))
    (row : E → Bool) (field : ∀ x, Field (Listed pairs) x) :
    row ∈ circles cs.rows (fun x y => decide ((x,y) ∈ completePairs pairs)) ↔
      Circle (Ae (Listed pairs)) (fun x => row x = true) := by
  rw [listCircles]
  have eq : (fun x y => decide ((x,y) ∈ completePairs pairs) = true) = Ae (Listed pairs) := by
    funext x y
    rw [decide_eq_true_eq]
    apply propext
    exact (buildAe pairs x y).trans (or_congr Iff.rfl (or_congr Iff.rfl
      ⟨And.left,fun e => ⟨e,field x⟩⟩))
  rw [eq]

/-- §70 的第六圈会通过 §111 的极大性筛选。对象有单色样本，
仍须另查有没有纯由不同相同点交错成的圈。 -/
theorem extraSurvives :
    (clique (share wears) mixedOnly ∧
      ∀ k, clique (share wears) k → Included mixedOnly k → Included k mixedOnly) ∧
    ¬ (∃ d, ∀ x, mixedOnly x → wears x d) := by
  have sym : IsSymmetric (share wears) := by
    rintro _ _ ⟨d,h,k⟩
    exact ⟨d,k,h⟩
  have refl : reflOn (share wears) := by
    rintro (c|p)
    · exact ⟨c,rfl,rfl⟩
    · cases p
      · exact ⟨.red,Or.inl rfl,Or.inl rfl⟩
      · exact ⟨.red,Or.inl rfl,Or.inl rfl⟩
      · exact ⟨.blue,Or.inl rfl,Or.inl rfl⟩
  have extra := sixthCircle.2.2.1
  exact ⟨(pruneExactly sym refl mixedOnly).mp extra,
    fun h => sixthCircle.2.2.2 ((circleIsColour wears extra).mpr h)⟩

end PhilosophyLean.AufbauObjects

namespace PhilosophyLean.AufbauObjects

open PhilosophyLean.Aufbau PhilosophyLean.AufbauBasis PhilosophyLean.Carnap

variable {E : Type} {m : Threshold} {c : Census E} {r : Rel E}

/-! IV A §§112–116，书页 153–156。§112 公式用 >，两处文字用至少一半。
“虚构的操作”从圈开始，只把达到阈值的交叠分成非空真部分。
第一步即使允许任选一个分母，六点模型中也无法从两圈切出中心。 -/
def significant (m : Threshold) (c : Census E) (k l : ClassOf E) :=
  Meets m (tally (fun x => k x ∧ l x) c.rows) (tally k c.rows)

inductive Fragment (m : Threshold) (c : Census E) (r : Rel E) : ClassOf E → Prop where
  | start {k} : Circle r k → Fragment m c r k
  | cut {k l p} : Fragment m c r k → Circle r l →
      (significant m c k l ∨ significant m c l k) →
      (p = (fun x => k x ∧ l x) ∨ p = (fun x => k x ∧ ¬ l x)) →
      (∃ x, p x) → ¬ Included k p → Fragment m c r p

theorem littleOverlap {k l : ClassOf (Fin 6)} (a : Circle (Ae memory) k)
    (b : Circle (Ae memory) l) (e : significant m six k l) : k = l := by
  rcases (twoCircles k).mp a with rfl|rfl <;> rcases (twoCircles l).mp b with rfl|rfl
  · rfl
  · cases m <;> simp (config := {decide := true}) [significant,Meets,tally,six,leftSet,rightSet] at e
  · cases m <;> simp (config := {decide := true}) [significant,Meets,tally,six,leftSet,rightSet] at e
  · rfl

theorem unsplitRings (mode : Threshold) (k : ClassOf (Fin 6)) :
    Fragment mode six (Ae memory) k ↔ Circle (Ae memory) k := by
  refine ⟨?_,Fragment.start⟩
  intro h
  induction h with
  | start a => exact a
  | @cut k l p _ b h split present strict ih =>
    have eq : k = l := h.elim (littleOverlap ih b) (fun s => (littleOverlap b ih s).symm)
    subst l
    rcases split with rfl|rfl
    · exact False.elim (strict (fun _ u => ⟨u,u⟩))
    · obtain ⟨_,a,n⟩ := present
      exact False.elim (n a)

theorem missedByCutting (mode : Threshold) :
    ∃ q : Sample mode, q.members = coreSet ∧ ¬ Fragment mode six (Ae memory) q.members := by
  obtain ⟨a,_,d,ea,_,ed⟩ := sampleClasses mode
  refine ⟨d,ed,?_⟩
  intro h
  have k := (unsplitRings mode d.members).mp h
  rw [ed] at k
  exact nestedTests.2.2.2.2 (circleMaximal k
    ((twoCircles _).mpr (Or.inl ea) |> fun u => ea ▸ u) nestedTests.2.2.2.1)

abbrev Trio := Option Bool
def trio : Census Trio :=
  ⟨[none,some false,some true],by rintro (_|x); simp; cases x <;> simp,by decide⟩
def branch (u : Bool) (x : Trio) := x = none ∨ x = some u

theorem trioRings (k : ClassOf Trio) :
    Circle harmony k ↔ k = branch false ∨ k = branch true := by
  rw [chordCircles false]
  constructor
  · rintro ⟨c,h⟩
    cases c
    · exact Or.inl (funext fun x => propext (h x))
    · exact Or.inr (funext fun x => propext (h x))
  · rintro (rfl|rfl)
    · exact ⟨false,fun _ => Iff.rfl⟩
    · exact ⟨true,fun _ => Iff.rfl⟩

/-- 检查完整判准。两个二元圈恰交一项，严格读法保留整圈，
文字读法把它分开。但差集不能由含它的圈排除中心。 -/
theorem halfAtWork :
    QualityTest .formula trio harmony (branch false) ∧
    ¬ QualityTest .prose trio harmony (branch false) ∧
    Fragment .prose trio harmony (fun x => branch false x ∧ ¬ branch true x) ∧
    ∀ mode, ¬ QualityTest mode trio harmony (fun x => branch false x ∧ ¬ branch true x) := by
  have a := (trioRings _).mpr (Or.inl (rfl : branch false = branch false))
  have b := (trioRings _).mpr (Or.inr (rfl : branch true = branch true))
  have half : significant .prose trio (branch false) (branch true) := by
    simp [significant,Meets,tally,trio,branch]
  refine ⟨⟨?_,fun _ h => ⟨_,a,fun _ p => p,h⟩⟩,?_,?_,?_⟩
  · intro k h test
    rcases (trioRings _).mp h with rfl|rfl
    · exact fun _ p => p
    · simp [Meets,tally,trio,branch] at test
  · intro h
    have no := h.intact _ b half (some false) (Or.inr rfl)
    simp [branch] at no
  · exact .cut (.start a) b (.inl half) (.inr rfl) ⟨some false,by simp [branch]⟩
      (fun sub => (sub none (Or.inl rfl)).2 (Or.inl rfl))
  · intro mode h
    obtain ⟨l,hl,_,n⟩ := h.separate none (by simp [branch])
    rcases (trioRings l).mp hl with rfl|rfl <;> exact n (Or.inl rfl)

/-- §113 的 Gl 等价于两个体验的第二种分解有共同成员。
§116 第一种分解则是同一体验上的个别感觉。 -/
def simultaneous (a b : Sensation m c r) := a.experience = b.experience

def firstKind (m : Threshold) (c : Census E) (r : Rel E) (x : E) :=
  fun a : Sensation m c r => a.experience = x

def secondKind (m : Threshold) (c : Census E) (r : Rel E) (x : E) :=
  fun q : Quality m c r => q.members x

theorem decompositionRelation (x y : E) (mode : Threshold) (cs : Census E) (p : Rel E) :
    Gl mode cs p x y ↔ ∃ u v : Sensation mode cs p,
      firstKind mode cs p x u ∧ firstKind mode cs p y v ∧ u.quality = v.quality := by
  constructor
  · rintro ⟨q,h,k⟩
    exact ⟨⟨x,q,h⟩,⟨y,q,k⟩,rfl,rfl,rfl⟩
  · rintro ⟨u,v,h,k,e⟩
    exact ⟨u.quality,(decomposition _ _).mpr ⟨u,h,rfl⟩,
      (decomposition _ _).mpr ⟨v,k,e.symm⟩⟩

theorem twoDecompositions (a : Sensation m c r) :
    Circle simultaneous (firstKind m c r a.experience) ∧
    (∀ q, secondKind m c r a.experience q ↔
      ∃ b, Describes (fun u : Sensation m c r => simultaneous a u ∧ u.quality = q) b) := by
  constructor
  · exact ⟨fun _ _ x y => Eq.trans x (Eq.symm y),fun _ h => h a rfl⟩
  · intro q
    constructor
    · intro h
      refine ⟨⟨a.experience,q,h⟩,⟨rfl,rfl⟩,?_⟩
      rintro ⟨x,v,k⟩ ⟨hx,hv⟩
      change a.experience = x at hx
      change v = q at hv
      subst x
      subst v
      rfl
    · rintro ⟨b,⟨p,t⟩,_⟩
      exact (decomposition _ _).mpr ⟨b,Eq.symm p,t⟩

/-- 同一性质可在不同位置的体验序列中重现。即使两体验的第二种分解完全相同，
它们的第一种分解也可以不相交。六点模型中的 0、1 给出实证。 -/
theorem repeatedProfile (mode : Threshold) :
    secondKind mode six (Ae memory) 0 = secondKind mode six (Ae memory) 1 ∧
    (∃ a, firstKind mode six (Ae memory) 0 a) ∧
    (∃ a, firstKind mode six (Ae memory) 1 a) ∧
    ¬ ∃ a, firstKind mode six (Ae memory) 0 a ∧ firstKind mode six (Ae memory) 1 a := by
  obtain ⟨a,_,_,e,_,_⟩ := sampleClasses mode
  refine ⟨?_,⟨⟨0,a,by rw [e]; unfold leftSet; decide⟩,rfl⟩,
    ⟨⟨1,a,by rw [e]; unfold leftSet; decide⟩,rfl⟩,?_⟩
  · funext q
    apply propext
    have alike : ∀ k, Circle (Ae memory) k → (k 0 ↔ k 1) := by
      intro k h
      rcases (twoCircles _).mp h with rfl|rfl
      · unfold leftSet; decide
      · unfold rightSet; decide
    constructor
    · intro h
      apply Classical.byContradiction
      intro no
      obtain ⟨k,hk,t,n⟩ := q.test.separate 1 no
      exact n ((alike _ hk).mp (t _ h))
    · intro h
      apply Classical.byContradiction
      intro no
      obtain ⟨k,hk,t,n⟩ := q.test.separate 0 no
      exact n ((alike _ hk).mpr (t _ h))
  · rintro ⟨_,u,v⟩
    exact (by decide : (0 : Fin 6) ≠ 1) (Eq.trans (Eq.symm u) v)

end PhilosophyLean.AufbauObjects

namespace PhilosophyLean.AufbauObjects

open PhilosophyLean.Aufbau PhilosophyLean.AufbauBasis PhilosophyLean.Carnap

variable {A E : Type} {r s : Rel A} {m : Threshold} {cs : Census E} {er : Rel E}

/-! IV A §§117–118，书页 156–158。把原来用 Place 封装的互斥圈
译回“取掉所有也在别圈内的元素”的类运算，再核两种邻接定义。
本段 A 是已选出的视觉性质域，下一段才接回维数条件。 -/
def residue (v : ClassOf (ClassOf A)) (k : ClassOf A) (x : A) :=
  k x ∧ ¬ ∃ l, v l ∧ l ≠ k ∧ l x

def seats (v : ClassOf (ClassOf A)) (p : ClassOf A) :=
  (∃ x, p x) ∧ ∃ k, v k ∧ p = residue v k

theorem exclusiveResidue {k : ClassOf A} (circle : Circle r k) :
    Exclusive r k = residue (Circle r) k := by
  funext x
  apply propext
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx,?_⟩
    rintro ⟨l,hl,n,lx⟩
    have sub := h l hl lx
    exact n (funext fun y => propext ⟨sub y,circleMaximal hl circle sub y⟩)
  · rintro ⟨hx,h⟩
    refine ⟨hx,?_⟩
    intro l hl lx
    by_cases eq : l = k
    · exact fun _ a => eq ▸ a
    · exact False.elim (h ⟨l,hl,eq,lx⟩)

theorem seatFormula (p : ClassOf A) :
    seats (Circle r) p ↔ ∃ k : Place r, p = AtPlace k := by
  constructor
  · rintro ⟨⟨x,hx⟩,k,hk,rfl⟩
    rw [← exclusiveResidue hk] at hx
    exact ⟨⟨k,hk,⟨x,hx⟩⟩,(exclusiveResidue hk).symm⟩
  · rintro ⟨k,rfl⟩
    exact ⟨k.occupied,k.circle,k.maximal,exclusiveResidue k.maximal⟩

def togetherAt (r : Rel A) (x y : A) :=
  ∃ p : Place r, AtPlace p x ∧ AtPlace p y

theorem partialPlace (r : Rel A) :
    IsSymmetric (togetherAt r) ∧ transitive (togetherAt r) ∧
    ∀ x, togetherAt r x x ↔ ∃ p : Place r, AtPlace p x := by
  refine ⟨?_,?_,fun x => ?_⟩
  · rintro _ _ ⟨p,h,k⟩
    exact ⟨p,k,h⟩
  · rintro x y z ⟨p,u,v⟩ ⟨q,w,t⟩
    exact ⟨p,u,(placeUnique v w z).mpr t⟩
  · exact ⟨fun ⟨p,h,_⟩ => ⟨p,h⟩,fun ⟨p,h⟩ => ⟨p,h,h⟩⟩

def touch (s : Rel A) (p q : ClassOf A) := ∃ a b, p a ∧ q b ∧ s a b

def localByClasses (s : Rel A) (v : ClassOf (ClassOf A)) (a b : A) :=
  ∃ p q t, seats v p ∧ seats v q ∧ seats v t ∧
    touch s p q ∧ touch s p t ∧ touch s q t ∧ p a ∧ q b ∧ ∀ z, t z → (s z a ↔ s z b)

theorem localFormula (sym : IsSymmetric s) :
    localByClasses s (Circle r) = LocalColour r s := by
  have turn (x y : A) : s x y ↔ s y x := ⟨sym x y,sym y x⟩
  funext a b
  apply propext
  constructor
  · rintro ⟨p,q,t,hp,hq,ht,u,v,w,ha,hb,c⟩
    obtain ⟨i,rfl⟩ := (seatFormula _).mp hp
    obtain ⟨j,rfl⟩ := (seatFormula _).mp hq
    obtain ⟨k,rfl⟩ := (seatFormula _).mp ht
    exact ⟨i,j,k,u,v,w,ha,hb,fun z hz => (turn a z).trans ((c z hz).trans (turn z b))⟩
  · rintro ⟨i,j,k,u,v,w,ha,hb,c⟩
    exact ⟨_,_,_,(seatFormula _).mpr ⟨i,rfl⟩,(seatFormula _).mpr ⟨j,rfl⟩,
      (seatFormula _).mpr ⟨k,rfl⟩,u,v,w,ha,hb,
      fun z hz => (turn z a).trans ((c z hz).trans (turn b z))⟩

def palette (r s : Rel A) (k : ClassOf A) := ∃ a, k = sameColour r s a

def adjacency (s : Rel A) (parts : ClassOf (ClassOf A)) (p q : ClassOf A) :=
  parts p ∧ parts q ∧ touch s p q

theorem hueClasses (sym : IsSymmetric s) (k : ClassOf A) :
    palette r s k ↔ (∃ x, k x) ∧ Circle (sameColour r s) k := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨⟨a,Chain.one (Or.inl rfl)⟩,colourClass sym a⟩
  · rintro ⟨⟨x,hx⟩,hk⟩
    have t : transitive (sameColour r s) := fun _ _ _ a b => Chain.join a b
    have eq := intersectingCoincide t hk (colourClass sym x) hx (Chain.one (Or.inl rfl))
    exact ⟨x,funext fun y => propext (eq y)⟩

theorem neighboursByParts (s : Rel A) (parts : ClassOf (ClassOf A))
    (sym : IsSymmetric s) (refl : reflOn s) (present : ∀ p, parts p → ∃ x, p x) :
    IsSymmetric (adjacency s parts) ∧ (∀ p, Field (adjacency s parts) p ↔ parts p) ∧
    ∀ p, parts p → adjacency s parts p p := by
  have self (p : ClassOf A) (h : parts p) : adjacency s parts p p := by
    obtain ⟨a,ha⟩ := present p h
    exact ⟨h,h,a,a,ha,ha,refl _⟩
  refine ⟨?_,fun p => ⟨?_,fun h => ⟨p,.inl (self p h)⟩⟩,self⟩
  · rintro p q ⟨hp,hq,a,b,u,v,w⟩
    exact ⟨hq,hp,b,a,v,u,sym a b w⟩
  · rintro ⟨q,h|h⟩
    · exact h.1
    · exact h.2.1

/-- §104 规则 5 的“包括恒等”涉及哪些点？在成功分位者上，Nbst 容许同一位置，
故 Glfarbnb 已自反。在未分位者上，补恒等会多出单点颜色类。 -/
theorem unplacedColour (s : Rel A) (refl : reflOn s) (a : A) :
    (LocalColour r s a a ↔ ∃ p : Place r, AtPlace p a) ∧
    (¬ (∃ p : Place r, AtPlace p a) →
      (∀ b, ¬ Chain (LocalColour r s) a b) ∧
      (∀ b, sameColour r s a b ↔ a = b)) := by
  constructor
  · constructor
    · rintro ⟨p,_,_,_,_,_,h,_⟩
      exact ⟨p,h⟩
    · rintro ⟨p,h⟩
      have n : Neighbours s p p := ⟨a,a,h,h,refl a⟩
      exact ⟨p,p,p,n,n,n,h,h,fun _ _ => Iff.rfl⟩
  · intro no
    have bad {x y : A} (h : LocalColour r s x y) : ∃ p : Place r, AtPlace p x := by
      obtain ⟨p,_,_,_,_,_,u,_⟩ := h
      exact ⟨p,u⟩
    have first {x y : A} (h : Chain (LocalColour r s) x y) : ∃ p : Place r, AtPlace p x := by
      induction h with
      | one e => exact bad e
      | join _ _ h _ => exact h
    refine ⟨fun _ h => no (first h),?_⟩
    intro b
    constructor
    · intro h
      induction h with
      | one e => exact e.resolve_right (fun t => no (bad t))
      | join _ _ i j =>
        have e := i no
        exact e.trans (j (e ▸ no))
    · exact fun e => Chain.one (Or.inl e)

end PhilosophyLean.AufbauObjects

namespace PhilosophyLean.AufbauObjects

open PhilosophyLean.Aufbau PhilosophyLean.AufbauBasis PhilosophyLean.Carnap

variable {A E : Type} {m : Threshold} {cs : Census E} {er : Rel E}

/-! IV A §§119–122，第二份 PDF 49–53，书页 158–162。
§119 式 (3)、(5) 和 §121 的回代式有绑定 ζ 后又写 α 的地方。
照 §112 在第二条件中检验候选类自身。明列非空与有圈覆盖两项附加条件。
E 已限在 Er 域内。以 E 的普通子集表示候选，因而所用类型不随 Er 的取值变化。 -/
def rawCircle (p : Rel E) (k : ClassOf E) :=
  (∀ x y, k x → k y → (p x y ∨ p y x ∨ x = y)) ∧
  ∀ x, (∀ y, k y → (p x y ∨ p y x ∨ x = y)) → k x

def rawCandidate (mode : Threshold) (c : Census E) (p : Rel E) (k : ClassOf E) :=
  (∃ x, k x) ∧
  (∀ l, rawCircle p l →
    Meets mode (tally (fun x => k x ∧ l x) c.rows) (tally k c.rows) → Included k l) ∧
  (∀ x, ¬ k x → ∃ l, rawCircle p l ∧ Included k l ∧ ¬ l x) ∧
  (∃ l, rawCircle p l ∧ Included k l)

def rawEdge (mode : Threshold) (c : Census E) (p : Rel E) (k l : ClassOf E) :=
  rawCandidate mode c p k ∧ rawCandidate mode c p l ∧
  ∀ x y, k x → l y → p x y ∨ p y x ∨ x = y

abbrev Qry (mode : Threshold) (c : Census E) (p : Rel E) := Quality mode c (Ae p)

theorem rawRing (k : ClassOf E) : rawCircle er k ↔ Circle (Ae er) k :=
  ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.paired,h.closed⟩⟩

theorem baseCandidate (k : ClassOf E) :
    rawCandidate m cs er k ↔ ∃ a : Qry m cs er, k = a.members := by
  simp only [rawCandidate,rawRing]
  constructor
  · rintro ⟨n,h,s,b⟩
    exact ⟨⟨k,n,⟨h,s⟩,b⟩,rfl⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a.present,a.test.intact,a.test.separate,a.covered⟩

theorem sameMembers {a b : Qry m cs er} (e : a.members = b.members) : a = b := by
  cases a
  cases b
  simp only [Quality.mk.injEq]
  exact e

def highEdge (mode : Threshold) (c : Census E) (p : Rel E) (k l : ClassOf E) :=
  ∃ a b : Qry mode c p, k = a.members ∧ l = b.members ∧ Aq a b

theorem eraseAq (mode : Threshold) (c : Census E) (p : Rel E) :
    highEdge mode c p = rawEdge mode c p := by
  funext k l
  apply propext
  simp only [rawEdge,baseCandidate]
  constructor
  · rintro ⟨a,b,rfl,rfl,h⟩
    exact ⟨⟨a,rfl⟩,⟨b,rfl⟩,h⟩
  · rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩,h⟩
    exact ⟨a,b,rfl,rfl,h⟩

theorem eraseChain (k l : ClassOf E) :
    Chain (highEdge m cs er) k l ↔
    ∃ a b : Qry m cs er, k = a.members ∧ l = b.members ∧ Sense a b := by
  constructor
  · intro h
    induction h with
    | one e =>
      obtain ⟨a,b,hk,hl,h⟩ := e
      exact ⟨a,b,hk,hl,Chain.one h⟩
    | join _ _ i j =>
      obtain ⟨a,b,hk,hb,h⟩ := i
      obtain ⟨d,f,hd,hl,p⟩ := j
      have e := sameMembers (hb.symm.trans hd)
      subst d
      exact ⟨a,f,hk,hl,Chain.join h p⟩
  · rintro ⟨a,b,rfl,rfl,h⟩
    induction h with
    | @one a b e => exact .one ⟨a,b,rfl,rfl,e⟩
    | join _ _ i j => exact .join i j

def components (q : Rel A) (k : ClassOf A) := ∃ a, q a a ∧ k = Chain q a

def senseFamily (mode : Threshold) (c : Census E) (p : Rel E)
    (k : ClassOf (ClassOf E)) :=
  ∃ a : Qry mode c p, ∀ x, k x ↔ ∃ b : Qry mode c p, x = b.members ∧ Sense a b

theorem eliminateSenses (mode : Threshold) (c : Census E) (p : Rel E) :
    senseFamily mode c p = components (rawEdge mode c p) := by
  rw [← eraseAq]
  funext k
  apply propext
  constructor
  · rintro ⟨a,h⟩
    refine ⟨a.members,⟨a,a,rfl,rfl,qualityReflexive a⟩,?_⟩
    funext x
    apply propext
    rw [h,eraseChain]
    constructor
    · rintro ⟨b,hb,t⟩
      exact ⟨a,b,rfl,hb,t⟩
    · rintro ⟨b,d,e,u,t⟩
      have eq := sameMembers e
      subst b
      exact ⟨d,u,t⟩
  · rintro ⟨x,⟨a,_,rfl,_,_⟩,rfl⟩
    refine ⟨a,fun t => ?_⟩
    rw [eraseChain]
    constructor
    · rintro ⟨b,d,e,u,h⟩
      have eq := sameMembers e
      subst b
      exact ⟨d,u,h⟩
    · rintro ⟨b,u,h⟩
      exact ⟨a,b,rfl,u,h⟩

/-- 用固定类型写两个未给算法的维数算子。前者判断由 Q 所给邻域下域 k 在 a
是否为五维，后者测关系域的齐性维数。翻译不要求这些断言实际成立。 -/
abbrev DzFive (A : Type) := Rel A → ClassOf A → A → Prop
abbrev Homogeneous (A : Type) := Nat → Rel (ClassOf A) → Prop

def pickVision (five : DzFive A) (q : Rel A) (family : ClassOf (ClassOf A)) (a : A) :=
  ∃ k, family k ∧ k a ∧ five q k a

def visualFre (vision : ClassOf (ClassOf E)) (a b : ClassOf E) :=
  vision a ∧ vision b ∧ (a = b ∨ ∀ x, a x → ¬ b x)

def visualLinks (vision : ClassOf A) (edge : Rel A) (a b : A) :=
  (vision a ∧ a = b) ∨ edge a b

def colourGroups (vision : ClassOf A) (edge : Rel A) (k : ClassOf A) :=
  ∃ a, vision a ∧ k = Chain (visualLinks vision edge) a

/-- 直接式先按 §115 取视觉域，再按 §§117–118 取位置、局部同色、颜色类和邻色。
对未分位的视觉性质，按 §104 规则 5 取包括恒等的读法，且恒等只限视觉域。 -/
def colourGraph (mode : Threshold) (c : Census E) (p : Rel E) (five : DzFive (ClassOf E)) :=
  let q := highEdge mode c p
  let vis := pickVision five q (senseFamily mode c p)
  let rings := Circle (visualFre vis)
  let colours := colourGroups vis (localByClasses q rings)
  adjacency q colours

def expressionFive (mode : Threshold) (c : Census E) (p : Rel E) (five : DzFive (ClassOf E))
    (dim : Homogeneous (ClassOf E)) :=
  ∃ q : Rel (ClassOf E), ∃ v : ClassOf (ClassOf (ClassOf E)),
    dim 3 (adjacency q (colourGroups (pickVision five q (components q)) (localByClasses q v))) ∧
    v = Circle (visualFre (pickVision five q (components q))) ∧
    q = rawEdge mode c p

theorem eliminateL6 (mode : Threshold) (c : Census E) (p : Rel E) (five : DzFive (ClassOf E))
    (dim : Homogeneous (ClassOf E)) :
    dim 3 (colourGraph mode c p five) ↔ expressionFive mode c p five dim := by
  unfold colourGraph
  rw [eliminateSenses,eraseAq]
  constructor
  · exact fun h => ⟨_,_,h,rfl,rfl⟩
  · rintro ⟨q,v,h,rfl,rfl⟩
    exact h

/-- §§119–121。对于反向清单，基于 Ae 的整条回译保持不变。
这并不要求维数判据给出经验上的 5 或 3。 -/
theorem reversedVisualTest (mode : Threshold) (c : Census E) (p : Rel E)
    (five : DzFive (ClassOf E)) (dim : Homogeneous (ClassOf E)) :
    senseFamily mode c p = senseFamily mode c (converse p) ∧
    (expressionFive mode c p five dim ↔ expressionFive mode c (converse p) five dim) := by
  have same : highEdge mode c p = highEdge mode c (converse p) := by
    unfold highEdge Qry
    rw [sameAeConverse]
  have eq : senseFamily mode c p = senseFamily mode c (converse p) := by
    rw [eliminateSenses,eliminateSenses,← eraseAq,← eraseAq,same]
  refine ⟨eq,?_⟩
  rw [← eliminateL6,← eliminateL6]
  unfold colourGraph
  rw [same,eq]

/-- §120。无环条件与正长链的非对称性等价。 -/
theorem noLoop (p : Rel E) :
    (∀ x, ¬ Chain p x x) ↔ ∀ x y, Chain p x y → ¬ Chain p y x :=
  ⟨fun n x _ a b => n x (.join a b),fun h x p => h x x p p⟩

/-- §121。对象放在关系的前项，基底关系作后项。
把后项固定成 Er 就得到 §115 所构造的感觉类全体。 -/
def derivation (mode : Threshold) (c : Census E)
    (family : ClassOf (ClassOf (ClassOf E))) (p : Rel E) :=
  family = components (rawEdge mode c p)

theorem recoverSenseFamily (mode : Threshold) (c : Census E) (p : Rel E) :
    Describes (fun k => derivation mode c k p) (senseFamily mode c p) ∧
    (derivation mode c (senseFamily mode c p) (converse p)) := by
  have e := eliminateSenses mode c p
  refine ⟨⟨e,fun _ h => Eq.trans h e.symm⟩,?_⟩
  exact (reversedVisualTest mode c p (fun _ _ _ => False) (fun _ _ => False)).1.trans
    (eliminateSenses mode c (converse p))

end PhilosophyLean.AufbauObjects

namespace PhilosophyLean.TractatusElucidation

open PhilosophyLean.Wittgenstein PhilosophyLean.Tractatus
open PhilosophyLean.TractatusForm PhilosophyLean.TractatusOperations
open PhilosophyLean.TractatusExponent PhilosophyLean.TractatusLimits

variable {W S I A B O : Type}

/-! 2.0211–2.0212、3.42、4.064–4.0641。W 是比较前规定的世界域。
先容许有些地方不能比较。否定只翻转已经有的值，不为无所指的项另造解释。
对整个 W 取余与只对可比较处取余的要求不同。 -/
def canJudge (r : W → Option Bool) := ∀ w, ∃ b, r w = some b
def negative (r : W → Option Bool) (w : W) := (r w).map Bool.not

theorem unrestrictedOutside (r : W → Option Bool) :
    (∀ w, negative r w = some true ↔ r w ≠ some true) ↔ canJudge r := by
  constructor
  · intro h w
    cases e : r w with
    | none =>
      have bad := (h w).mpr (by rw [e]; intro k; cases k)
      simp [negative, e] at bad
    | some b => exact ⟨b,rfl⟩
  · intro h w
    obtain ⟨b,hb⟩ := h w
    cases b <;> simp [negative,hb]

theorem relativeOutside (r : W → Option Bool) (w : W) :
    negative r w = some true ↔ (∃ b, r w = some b) ∧ r w ≠ some true := by
  cases e : r w with
  | none => simp [negative,e]
  | some b => cases b <;> simp [negative,e]

def alwaysSupplied : Option (Formula A) → Prop
  | none => True
  | some q => Valid q

-- 此处 req = none 意为不需附加条件。读数 none 才表示比较落空。
theorem pairCriterion (obj : S → O) (req : S → Option (Formula A))
    (testRel : O → O → Formula A) (x y : S) :
    canJudge (readPair obj req testRel x y) ↔
    alwaysSupplied (req x) ∧ alwaysSupplied (req y) := by
  have point (w : A → Bool) :
      (∃ b, readPair obj req testRel x y w = some b) ↔
      ((req x).map (eval w)).getD true = true ∧
      ((req y).map (eval w)).getD true = true := by
    cases hx : req x with
    | none =>
      cases hy : req y with
      | none => simp [readPair,refer,hx,hy]
      | some q => cases hq : eval w q <;> simp [readPair,refer,hx,hy,hq]
    | some p =>
      cases hy : req y with
      | none => cases hp : eval w p <;> simp [readPair,refer,hx,hy,hp]
      | some q => cases hp : eval w p <;> cases hq : eval w q <;>
          simp [readPair,refer,hx,hy,hp,hq]
  unfold canJudge
  simp only [point,forall_and]
  cases req x <;> cases req y <;> simp [alwaysSupplied,Valid,Ground]

theorem contingentEnds (obj : S → O) (req : S → Option (Formula A))
    (testRel : O → O → Formula A) (x y : S)
    (mayFail : ∀ i q, req i = some q → ∃ w, ¬ Ground q w) :
    (∀ w, negative (readPair obj req testRel x y) w = some true ↔
      readPair obj req testRel x y w ≠ some true) ↔ req x = none ∧ req y = none := by
  have check (i : S) : alwaysSupplied (req i) ↔ req i = none := by
    cases e : req i with
    | none => exact ⟨fun _ => rfl,fun _ => trivial⟩
    | some q =>
      obtain ⟨w,f⟩ := mayFail i q e
      exact ⟨fun h => False.elim (f (h w)),fun h => by cases h⟩
  rw [unrestrictedOutside,pairCriterion,check,check]

-- 每处都有所指，仍可能换了所指。即使固定对象，真值比较也不检查它有没有部分。
theorem movingReference :
    let name := fun (w : Bool → Bool) => (w false, w true)
    let r := fun w => some (name w).1
    canJudge r ∧ (∃ u v, name u ≠ name v) ∧
    (∀ w, r w = some (eval w (.atom false))) ∧
    canJudge (readPair (fun _ : Unit => (false,true))
      (fun _ => some (.disj (.atom false) (.neg (.atom false))))
      (fun _ _ => .atom true) () ()) := by
  intro name r
  exact ⟨fun _ => ⟨_,rfl⟩,⟨fun _ => false,fun _ => true,by decide⟩,fun _ => rfl,
    (pairCriterion _ _ _ _ _).mpr ⟨(extremes _).1, (extremes _).1⟩⟩

/-! 3.25–3.261 与 4.2211。拆解关系良基是一项另加的要求，容许无限分支。
若在一个复合项处，同一组直接部分总给同一判断，且各末端读法已定，
那么读法至多一种。这没有决定用哪张拆解表，也未证明它良基。 -/
inductive Below (part : S → S → Prop) : S → S → Prop where
  | self (x) : Below part x x
  | via {x y z} : Below part x y → part y z → Below part x z

theorem terminalBelow (part : S → S → Prop) (wf : WellFounded part) (a : S) :
    ∃ b, Below part b a ∧ ¬ ∃ c, part c b := by
  induction a using wf.induction with
  | h a ih =>
    by_cases split : ∃ b, part b a
    · obtain ⟨b,p⟩ := split
      obtain ⟨c,q,h⟩ := ih b p
      exact ⟨c,.via q p,h⟩
    · exact ⟨a,.self a,split⟩

theorem readingUnique (part : S → S → Prop) (wf : WellFounded part) (u v : S → B)
    (combine : ∀ s, (∀ t, part t s → u t = v t) → u s = v s) : ∀ s, u s = v s :=
  fun s => wf.induction s combine

-- 反向检验。每一处都把判断交给下一处，所有常值读法均相容，没有末端。
theorem endlessDeferral :
    let part := fun t s : Nat => t = s + 1
    (∀ s, ∃ t, part t s) ∧ ¬ WellFounded part ∧
    ∃ u v : Nat → Bool, (∀ s, u s = u (s+1)) ∧
      (∀ s, v s = v (s+1)) ∧ ∀ s, u s ≠ v s := by
  intro part
  refine ⟨fun s => ⟨s+1,rfl⟩,?_,fun _ => false,fun _ => true,fun _ => rfl,
    fun _ => rfl,fun _ => Bool.false_ne_true⟩
  intro wf
  obtain ⟨b,_,no⟩ := terminalBelow part wf 0
  exact no ⟨_,rfl⟩

/-! 3.32–3.334、5.473–5.4733。先标出记号在表达式中的用法。
这里只检验这种用法有无约定，不把等号解释成名称或二元事实谓词。 -/
inductive Role where
  | name | adjective | identity

theorem rolesCanBeErased (use : S → Role → Prop) :
    (∃ ok : S → Prop, ∀ s r, ok s ↔ use s r) ↔
    ∀ s r t, use s r ↔ use s t := by
  constructor
  · rintro ⟨_,h⟩ s r t
    exact (h s r).symm.trans (h s t)
  · intro h
    exact ⟨fun s => use s .name,fun s r => h s _ r⟩

theorem identicalAsAdjective (use : S → Role → Prop) (g : S)
    (equation : use g .identity) (gap : ¬ use g .adjective) :
    (¬ ∃ ok : S → Prop, ∀ s r, ok s ↔ use s r) ∧
    ∃ added : S → Role → Prop, added g .adjective ∧
      (∀ s r, use s r → added s r) ∧ (∀ s, added s .identity ↔ use s .identity) := by
  refine ⟨fun h => gap (((rolesCanBeErased _).mp h g _ _).mp equation),
    fun s r => use s r ∨ s = g ∧ r = .adjective, Or.inr ⟨rfl,rfl⟩,
    fun _ _ h => Or.inl h, ?_⟩
  intro s
  exact ⟨fun h => h.elim id (fun k => by cases k.2),Or.inl⟩

-- 只有把所取的自变量的原型保留为真部分，有限写法才有这个障碍。
inductive Shape where
  | basic
  | takes (input : Shape)

def height : Shape → Nat
  | .basic => 0
  | .takes a => height a + 1

theorem argumentPrototype (a : Shape) (k : Nat) :
    height (iterate Shape.takes k a) = height a + k ∧
    iterate Shape.takes (k+1) a ≠ a := by
  have count (n : Nat) : height (iterate Shape.takes n a) = height a + n := by
    induction n with
    | zero => rfl
    | succ n h => exact congrArg Nat.succ h
  refine ⟨count k, fun e => ?_⟩
  have lt : height a < height a + (k+1) := Nat.lt_add_of_pos_right (Nat.succ_pos _)
  exact Nat.ne_of_lt lt ((congrArg height e.symm).trans (count _))

-- 反复作用 F(Fx) 与以 F 自身为自变量有别。这里给出同一变量上再施行否定的情形。
theorem repeatedLetter (p : Formula A) (w : A → Bool) :
    eval w (.neg (.neg p)) = eval w p ∧
    strokes (.neg (.neg p)) ≠ strokes (.neg p) := by
  refine ⟨?_,Nat.succ_ne_self _⟩
  change (!(!eval w p)) = eval w p
  cases eval w p <;> rfl

/-! 4.1211 与 6.124。基本命题位置 i 已按其符号用法区分，投射 π 把它送到
事实坐标。允许先试两种写法是否落在同一坐标。若已经认定二者是不同的
基本命题，5.134 不准再把这两个坐标合并。 -/
def indicator (i j : I) := arrow (.atom i) (.atom j)

theorem showsCoincidence [DecidableEq A] (π : I → A) (i j : I) :
    Valid (recode π (indicator i j)) ↔ π i = π j := by
  change Valid (.disj (.neg (.atom (π i))) (.atom (π j))) ↔ _
  rw [← consequenceAsTautology]
  constructor
  · intro h
    by_cases e : π i = π j
    · exact e
    · exact False.elim (distinctAtoms e h)
  · intro h
    rw [h]
    exact fun _ hg => hg.1

-- fa、ga 用同一个名称。即使不共享名称，f、g 有别时两句仍可遍取四对值。
theorem sharedArgument [DecidableEq O] (name : S → O) (a b : S) :
    let π := fun t : Bool × S => (t.1, name t.2)
    (∀ p q : Bool, ∃ w : Bool × O → Bool,
      w (π (false,a)) = p ∧ w (π (true,b)) = q) ∧
    (Valid (recode π (indicator (false,a) (false,b))) ↔ name a = name b) := by
  intro π
  exact ⟨fun p q => ⟨fun t => if t.1 then q else p,rfl,rfl⟩,
    (showsCoincidence π _ _).trans ⟨fun h => congrArg Prod.snd h,
      fun h => congrArg (fun o => (false,o)) h⟩⟩

-- 从一个投射下的任一世界构造另一个投射下的世界。未用到的坐标取假。
theorem liftWorld (π : I → A) (ρ : I → B)
    (respect : ∀ i j, ρ i = ρ j → π i = π j) (w : A → Bool) :
    ∃ v : B → Bool, ∀ p, eval v (recode ρ p) = eval w (recode π p) := by
  letI := Classical.propDecidable
  let v := fun b => decide (∃ i, ρ i = b ∧ w (π i) = true)
  have point (i : I) : v (ρ i) = w (π i) := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro yes
      obtain ⟨j,e,h⟩ := of_decide_eq_true (show v (ρ i) = true from yes)
      exact (congrArg w (respect i j e.symm)).trans h
    · intro h
      exact decide_eq_true ⟨i,rfl,h⟩
  exact ⟨v,fun p => (projectionTruth ρ v (fun i => w (π i)) point p).trans
    (projectionTruth π w _ (fun _ => rfl) p).symm⟩

theorem sameLogicalPatterns [DecidableEq A] [DecidableEq B] (π : I → A) (ρ : I → B) :
    (∀ p, Valid (recode π p) ↔ Valid (recode ρ p)) ↔
    ∀ i j, π i = π j ↔ ρ i = ρ j := by
  constructor
  · intro h i j
    exact (showsCoincidence π i j).symm.trans ((h _).trans (showsCoincidence ρ i j))
  · intro same p
    constructor
    · intro h v
      obtain ⟨w,e⟩ := liftWorld ρ π (fun i j => (same i j).mp) v
      exact (e p).symm.trans (h w)
    · intro h w
      obtain ⟨v,e⟩ := liftWorld π ρ (fun i j => (same i j).mpr) w
      exact (e p).symm.trans (h v)

theorem independentProjection [DecidableEq I] [DecidableEq A] (π : I → A) :
    (∀ p, Valid (recode π p) ↔ test p = true) ↔ ∀ i j, π i = π j → i = j := by
  have check (p : Formula I) : Valid (recode id p) ↔ test p = true := by
    have e : recode id p = p := by induction p <;> simp_all [recode]
    rw [e,testExactly]
  simp only [← check]
  rw [sameLogicalPatterns]
  exact ⟨fun h i j => (h i j).mp,fun h i j => ⟨h i j,congrArg π⟩⟩

-- 仅在实际世界读出所有句子的真假也不能恢复投射保留的同一关系。
theorem oneWorldNotStructure :
    let same := fun _ : Bool => false
    let facts := fun _ : Bool => true
    (∀ p, eval facts (recode same p) = eval facts (recode id p)) ∧
    Valid (recode same (indicator false true)) ∧
    ¬ Valid (recode id (indicator false true)) := by
  intro same facts
  exact ⟨fun p => (projectionTruth same facts facts (fun _ => rfl) p).trans
    (projectionTruth id facts facts (fun _ => rfl) p).symm,
    (showsCoincidence _ _ _).mpr rfl,fun h => Bool.false_ne_true ((showsCoincidence _ _ _).mp h)⟩

/-! 4.46–4.4661、5.4733、6.53。前一步的 test 用于已经过解释的式子。
空缺、恒真、恒假、能真能假的区分不需要给缺词的句子另加一种真值。
这里不对 6.54 所谓 unsinnig 作统一定义。 -/
def inspect [DecidableEq A] (a : I → Option A) (p : Formula I) :=
  (interpret a p).map (fun q => (test q, test (.neg q)))

theorem failedRow [DecidableEq A] (p : Formula A) :
    test p = false ↔ ∃ w, eval w p = false := by
  constructor
  · have witness (xs : List (A → Bool)) :
        xs.all (fun w => eval w p) = false → ∃ w, eval w p = false := by
      induction xs with
      | nil => intro h; cases h
      | cons v vs ih =>
        cases e : eval v p with
        | false => exact fun _ => ⟨v,e⟩
        | true => intro h; apply ih; simpa [List.all,e] using h
    exact witness _
  · rintro ⟨w,e⟩
    exact Bool.eq_false_iff.mpr (fun h =>
      Bool.false_ne_true (e.symm.trans ((testExactly p).mp h w)))

theorem inspectBipolar [DecidableEq A] (a : I → Option A) (p : Formula I) :
    inspect a p = some (false,false) ↔ ∃ q, interpret a p = some q ∧ Bipolar q := by
  have part (q : Formula A) : (test q = false ∧ test (.neg q) = false) ↔ Bipolar q := by
    rw [failedRow,failedRow]
    constructor
    · rintro ⟨⟨u,e⟩,⟨v,f⟩⟩
      exact ⟨⟨v,by simpa [eval, Ground] using f⟩,⟨u,Bool.eq_false_iff.mp e⟩⟩
    · rintro ⟨⟨v,f⟩,⟨u,e⟩⟩
      exact ⟨⟨u,Bool.eq_false_iff.mpr e⟩,⟨v,congrArg Bool.not f⟩⟩
  cases e : interpret a p with
  | none => simp [inspect,e]
  | some q => simp [inspect,e,part]

theorem inspectExtremes [DecidableEq A] (a : I → Option A) (p : Formula I) :
    (inspect a p = some (true,false) ↔ ∃ q, interpret a p = some q ∧ Valid q) ∧
    (inspect a p = some (false,true) ↔ ∃ q, interpret a p = some q ∧ Impossible q) ∧
    inspect a p ≠ some (true,true) := by
  cases e : interpret a p with
  | none => simp [inspect,e]
  | some q =>
    have no : Valid (.neg q) ↔ Impossible q := by
      simp [Valid,Ground,eval,Impossible]
    have apart (v : Valid q) (f : Impossible q) : False := f _ (v (fun _ => false))
    have pos (h : Valid q) : test (.neg q) = false :=
      Bool.eq_false_iff.mpr (fun t => apart h (no.mp ((testExactly _).mp t)))
    have neg (h : Impossible q) : test q = false :=
      Bool.eq_false_iff.mpr (fun t => apart ((testExactly _).mp t) h)
    simp [inspect,e,testExactly,no]
    exact ⟨pos,neg,apart⟩

theorem inspectMissing [DecidableEq A] (a : I → Option A) (p : Formula I) :
    inspect a p = none ↔ ∃ i, i ∈ letters p ∧ a i = none := by
  rw [← missingSign]
  cases e : interpret a p <;> simp [inspect,e]

-- 任意给原子位置配好事实坐标，所得蕴涵都会通过。但这不授予原符号所缺的用法。
theorem futureAgreement [DecidableEq A] (a : I → Option A) (p : Formula I)
    (gap : ∃ i, i ∈ letters p ∧ a i = none) (defaultValue : A) :
    inspect a (.neg p) = none ∧ inspect a (arrow p p) = none ∧
    (∃ f : I → A, ∀ i x, a i = some x → f i = x) ∧
    (∀ f : I → A, Valid (recode f (arrow p p))) := by
  have no := (missingSign _ _).mpr gap
  refine ⟨by simp [inspect,interpret,no],by simp [inspect,arrow,interpret,no],
    ⟨fun i => (a i).getD defaultValue,fun i x h => by simp [h]⟩,?_⟩
  intro f
  change Valid (.disj (.neg (recode f p)) (recode f p))
  exact (consequenceAsTautology _ _).mp (fun _ h => h.1)

-- 二极性是“取值所随事实而变”的充要条件。一张常值表取何值仍可区别。
theorem distinguishesWorlds (p : Formula A) :
    Bipolar p ↔ ∃ u v, eval u p ≠ eval v p := by
  constructor
  · rintro ⟨⟨u,h⟩,⟨v,k⟩⟩
    exact ⟨u,v,fun e => k (e.symm.trans h)⟩
  · rintro ⟨u,v,d⟩
    cases hu : eval u p <;> cases hv : eval v p
    · exact False.elim (d (hu.trans hv.symm))
    · exact ⟨⟨v,hv⟩,⟨u,Bool.eq_false_iff.mp hu⟩⟩
    · exact ⟨⟨u,hu⟩,⟨v,Bool.eq_false_iff.mp hv⟩⟩
    · exact False.elim (d (hu.trans hv.symm))

/-! 4.1272–4.1273、5.2522、6.022–6.031。限于首项、后继、变项、
同一检验、否定、合取、遍取系列成员。用下标 0 指最近绑定的变项。
左读法以所有含首项且对后继封闭的类刻画取值域。右读法直接遍取有限指数。
同一检验留在解释层，未将“对象是数”另作一个事实谓词。 -/
inductive IndexTerm where
  | first
  | var (i : Nat)
  | next (t : IndexTerm)

inductive SeriesQuestion where
  | same (s t : IndexTerm)
  | neg (p : SeriesQuestion)
  | both (p q : SeriesQuestion)
  | all (p : SeriesQuestion)

def extend (y : A) (σ : Nat → A) : Nat → A
  | 0 => y
  | i+1 => σ i

def locate (op : A → A) (a : A) (σ : Nat → A) : IndexTerm → A
  | .first => a
  | .var i => σ i
  | .next t => op (locate op a σ t)

def withinClasses (op : A → A) (a : A) (σ : Nat → A) : SeriesQuestion → Prop
  | .same s t => locate op a σ s = locate op a σ t
  | .neg p => ¬ withinClasses op a σ p
  | .both p q => withinClasses op a σ p ∧ withinClasses op a σ q
  | .all p => ∀ y, (∀ C : A → Prop, C a → (∀ z, C z → C (op z)) → C y) →
      withinClasses op a (extend y σ) p

def byPowers (op : A → A) (a : A) (σ : Nat → Nat) : SeriesQuestion → Prop
  | .same s t => iterate op (locate Nat.succ 0 σ s) a = iterate op (locate Nat.succ 0 σ t) a
  | .neg p => ¬ byPowers op a σ p
  | .both p q => byPowers op a σ p ∧ byPowers op a σ q
  | .all p => ∀ n, byPowers op a (extend n σ) p

theorem termPosition (op : A → A) (a : A) (σ : Nat → Nat) (τ : Nat → A)
    (link : ∀ i, τ i = iterate op (σ i) a) (t : IndexTerm) :
    locate op a τ t = iterate op (locate Nat.succ 0 σ t) a := by
  induction t with
  | first => rfl
  | var i => exact link i
  | next t ih => exact congrArg op ih

theorem eliminateClasses (op : A → A) (a : A) (σ : Nat → Nat) (τ : Nat → A)
    (link : ∀ i, τ i = iterate op (σ i) a) (p : SeriesQuestion) :
    withinClasses op a τ p ↔ byPowers op a σ p := by
  induction p generalizing τ σ with
  | same s t =>
    rw [withinClasses,byPowers,termPosition op a σ τ link s,termPosition op a σ τ link t]
  | neg p ih => exact not_congr (ih _ _ link)
  | both p q hp hq => exact and_congr (hp _ _ link) (hq _ _ link)
  | all p ih =>
    have step (n : Nat) (y : A) (e : iterate op n a = y) :
        withinClasses op a (extend y τ) p ↔ byPowers op a (extend n σ) p :=
      ih _ _ (fun i => by cases i with
        | zero => exact e.symm
        | succ i => exact link i)
    constructor
    · intro h n
      exact (step n _ rfl).mp (h _ ((leastSeries op a _).mp ⟨n,rfl⟩))
    · intro h y mem
      obtain ⟨n,e⟩ := (leastSeries op a y).mpr mem
      exact (step n _ e).mpr (h n)

-- 区别同一结果与同一指数。将取值域直接换成自然数时，何时连同一式也保留？
def arithmetic (σ : Nat → Nat) : SeriesQuestion → Prop
  | .same s t => locate Nat.succ 0 σ s = locate Nat.succ 0 σ t
  | .neg p => ¬ arithmetic σ p
  | .both p q => arithmetic σ p ∧ arithmetic σ q
  | .all p => ∀ n, arithmetic (extend n σ) p

theorem arithmeticExactly (op : A → A) (a : A) :
    (∀ σ p, byPowers op a σ p ↔ arithmetic σ p) ↔ Recover op a := by
  constructor
  · intro h m n e
    exact (h (extend m (fun _ => n)) (.same (.var 0) (.var 1))).mp e
  · intro recover σ p
    induction p generalizing σ with
    | same s t =>
      exact ⟨recover _ _,fun e => congrArg (fun n => iterate op n a) e⟩
    | neg p ih => exact not_congr (ih σ)
    | both p q hp hq => exact and_congr (hp σ) (hq σ)
    | all p ih => exact forall_congr' (fun n => ih (extend n σ))

-- 一个原式直接分开这两步。遍取每个系列成员，问两次后继是否总改变了它。
theorem twoStepOrbit :
    let p := SeriesQuestion.all (.neg (.same (.var 0) (.next (.next (.var 0)))))
    arithmetic (fun _ => 0) p ∧ ¬ byPowers Bool.not false (fun _ => 0) p ∧
      ¬ withinClasses Bool.not false (fun _ => false) p := by
  intro p
  have fails : ¬ byPowers Bool.not false (fun _ => 0) p := fun h => h 0 rfl
  refine ⟨?_,fails,fun h => fails ((eliminateClasses _ _ _ _ (fun _ => rfl) p).mp h)⟩
  intro n
  change n ≠ n + 2
  exact Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide))

-- 把生成的各项都嵌入较大的域，不必令后继系列穷尽它。额外一点是后继的不动点。
def enlarged (x : Option Nat) := x.map Nat.succ

theorem beyondFiniteIndices :
    Recover enlarged (some 0) ∧
    (∀ n, enlarged (iterate enlarged n (some 0)) ≠ iterate enlarged n (some 0)) ∧
    (∃ z, enlarged z = z ∧ ∀ n, iterate enlarged n (some 0) ≠ z) := by
  have e (n : Nat) : iterate enlarged n (some 0) = some n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate,ih]; rfl
  exact ⟨fun i j h => Option.some.inj ((e i).symm.trans (h.trans (e j))),
    fun n => by rw [e]; exact fun h => Nat.succ_ne_self n (Option.some.inj h),
    none,rfl, fun n => by rw [e]; intro h; cases h⟩

/-! 6.1203、6.1221、6.125–6.1271。一个有限的证明办法。每次选一原子分两枝，
每个末端仅按当前一行核算。这里先构成检验树，再证明它何时检查了整个式子。
以下演算是重建，未把每个重言式或每项语义后承直接列成规则。 -/
inductive CheckTree [DecidableEq A] (p : Formula A) : List A → (A → Bool) → Prop where
  | leaf {v} : eval v p = true → CheckTree p [] v
  | split {xs v} (a : A) : CheckTree p xs (setAt v a true) →
      CheckTree p xs (setAt v a false) → CheckTree p (a :: xs) v

theorem branchMeaning [DecidableEq A] (p : Formula A) (xs : List A) (v : A → Bool) :
    CheckTree p xs v ↔ ∀ u, (∀ i, i ∉ xs → u i = v i) → Ground p u := by
  induction xs generalizing v with
  | nil =>
    constructor
    · intro h u same
      have e : u = v := funext fun i => same i (by simp)
      rw [e]
      cases h with | leaf ok => exact ok
    · intro h
      exact .leaf (h v (fun _ _ => rfl))
  | cons a xs ih =>
    constructor
    · intro h u same
      have rest (i : A) (out : i ∉ xs) : u i = setAt v a (u a) i := by
        by_cases e : i = a
        · simp [setAt,e]
        · simpa [setAt,e] using same i (by simp [e,out])
      cases h with
      | split _ t f =>
        cases b : u a
        · rw [b] at rest; exact (ih _).mp f u rest
        · rw [b] at rest; exact (ih _).mp t u rest
    · intro h
      have branch (b : Bool) : CheckTree p xs (setAt v a b) := by
        apply (ih _).mpr
        intro u same
        apply h u
        intro i out
        have ne : i ≠ a := fun e => out (List.mem_cons.mpr (.inl e))
        simpa [setAt,ne] using same i (fun hi => out (List.mem_cons.mpr (.inr hi)))
      exact .split a (branch true) (branch false)

def checks [DecidableEq A] (p : Formula A) := CheckTree p (letters p) (fun _ => false)

theorem checkFromSign [DecidableEq A] (p : Formula A) :
    checks p ↔ Valid p := by
  rw [checks,branchMeaning]
  constructor
  · intro checked v
    let u := fun i => if i ∈ letters p then v i else false
    have ok : Ground p u := checked u (fun i no => by simp [u,no])
    exact (usesLetters p v u (fun i hi => by simp [u,hi])).trans ok
  · exact fun h u _ => h u

theorem processAndResult [DecidableEq A] (p : Formula A) :
    checks p ↔ test p = true := (checkFromSign p).trans (testExactly p).symm

-- 把推理的前提保留在判断中。逻辑检验、肯定前件、合取及其拆取是不同步骤。
inductive Proof [DecidableEq A] (Γ : List (Formula A)) : Formula A → Prop where
  | given {p} : p ∈ Γ → Proof Γ p
  | inspected {p} : checks p → Proof Γ p
  | mp {p q} : Proof Γ (arrow p q) → Proof Γ p → Proof Γ q
  | pair {p q} : Proof Γ p → Proof Γ q → Proof Γ (both p q)
  | left {p q} : Proof Γ (both p q) → Proof Γ p
  | right {p q} : Proof Γ (both p q) → Proof Γ q

theorem proofSound [DecidableEq A] (Γ : List (Formula A)) (p : Formula A)
    (d : Proof Γ p) : Consequence Γ p := by
  intro w holds
  induction d with
  | given h =>
    induction h with
    | head => exact holds.1
    | tail _ _ ih => exact ih holds.2
  | inspected check => exact (checkFromSign _).mp check w
  | mp _ _ hc ha =>
    unfold Ground arrow at hc
    simp only [eval,show eval w _ = true from ha,Bool.not_true,Bool.false_or] at hc
    exact hc
  | pair _ _ hp hq => exact (bothGround _ _ w).mpr ⟨hp,hq⟩
  | left _ ih => exact ((bothGround _ _ w).mp ih).1
  | right _ ih => exact ((bothGround _ _ w).mp ih).2

theorem packProof [DecidableEq A] (seed : Formula A) (ps Γ : List (Formula A)) :
    Proof Γ (product seed ps) ↔ ∀ p ∈ ps, Proof Γ p := by
  induction ps with
  | nil =>
    exact ⟨(fun _ _ h => by cases h), fun _ =>
      .inspected ((checkFromSign _).mpr (extremes seed).1)⟩
  | cons p ps ih =>
    constructor
    · intro d q hq
      rcases List.mem_cons.mp hq with e | yes
      · exact e.symm ▸ (Proof.left d)
      · exact ih.mp (.right d) q yes
    · intro h
      exact .pair (h p (List.Mem.head _)) (ih.mpr (fun q hq => h q (List.Mem.tail _ hq)))

theorem consequenceProof [DecidableEq A] (Γ : List (Formula A)) (p : Formula A) :
    Proof Γ p ↔ Consequence Γ p := by
  refine ⟨proofSound Γ p,?_⟩
  intro consequence
  have packed := (onePremise p Γ p).mp consequence
  have law : checks (arrow (product p Γ) p) :=
    (checkFromSign _).mpr ((consequenceAsTautology _ _).mp packed)
  exact .mp (.inspected law) ((packProof _ _ _).mpr (fun _ h => .given h))

theorem oneStartingFormula [DecidableEq A] (seed : Formula A) (Γ : List (Formula A))
    (p : Formula A) : Proof Γ p ↔ Proof [product seed Γ] p := by
  rw [consequenceProof,consequenceProof,onePremise seed Γ]

theorem ownProof [DecidableEq A] (p : Formula A) :
    (Proof [] p ↔ checks p) ∧ Proof [p] p ∧ (Bipolar p → ¬ Proof [] p) := by
  have bridge : Proof [] p ↔ checks p :=
    ⟨fun h => (checkFromSign _).mpr (fun w => proofSound [] p h w trivial),Proof.inspected⟩
  exact ⟨bridge,.given (.head _),fun h d => by
    obtain ⟨w,k⟩ := h.2
    exact k (proofSound [] p d w trivial)⟩

/-! 6.232–6.2331。把 kennen 的一种强读法写成“凭所给资料，所指已定”。
这先考察资料是否足够，实际辨认还需一种比较办法。w 可以索引待分辨的
命名方案，不把同一解释下的事实变化当成一次改名。 -/
def Determines (info : W → I) (x : W → O) :=
  ∀ u v, info u = info v → x u = x v

def Settles (info : W → I) (x y : W → O) :=
  ∀ u v, info u = info v → (x u = y u ↔ x v = y v)

theorem comparisonFromValues (info : W → I) (x y : W → O)
    (hx : Determines info x) (hy : Determines info y) : Settles info x y := by
  intro u v same
  rw [hx u v same,hy u v same]

theorem comparisonWithStandards (info : W → I) (x : W → O) :
    Determines info x ↔ ∀ a, Settles info x (fun _ => a) := by
  refine ⟨fun _h a => comparisonFromValues _ _ _ _h (fun _ _ _ => rfl),?_⟩
  intro h u v e
  exact (h (x v) u v e).mpr rfl

-- 同时置换两个名称所指，二者是否同指不变，单个名称的所指却改变了。
theorem pairKnownAlone :
    let info := fun _ : Bool => ()
    Settles info id Bool.not ∧ ¬ Determines info id ∧ ¬ Determines info Bool.not := by
  intro info
  refine ⟨fun u v _ => ?_,fun h => Bool.false_ne_true (h false true rfl),
    fun h => Bool.false_ne_true (h true false rfl)⟩
  cases u <;> cases v <;> decide

-- 若凭两个个别代号判别一切配对是否同指，用的代号必须能分开不同对象。
theorem compareByCode [DecidableEq I] (code : O → I) :
    (∃ c : I → I → Bool, ∀ x y, c (code x) (code y) = true ↔ x = y) ↔
    ∀ x y, code x = code y → x = y := by
  constructor
  · rintro ⟨c,ok⟩ x y e
    apply (ok x y).mp
    rw [e]
    exact (ok y y).mpr rfl
  · intro inj
    refine ⟨fun i j => decide (i = j),?_⟩
    intro x y
    exact ⟨fun h => inj x y (of_decide_eq_true h),fun h => decide_eq_true (congrArg code h)⟩

-- 有限运算脚本。用运算结果编码次数能否比较一切指数？接回首项与消去条件。
theorem compareByOutcome [DecidableEq A] (op : A → A) (a : A) :
    (∃ c : A → A → Bool, ∀ m n,
        c (iterate op m a) (iterate op n a) = true ↔ m = n) ↔
    (∀ n, op (iterate op n a) ≠ a) ∧
    (∀ m n, op (iterate op m a) = op (iterate op n a) →
      iterate op m a = iterate op n a) :=
  (compareByCode (fun n => iterate op n a)).trans (recoverCriterion op a)

theorem compareTheScripts (s t : Script) :
    decide (amount s = amount t) = true ↔
      ∀ (c : Frame) (op : Nat → Nat) x, run op (fill c s) x = run op (fill c t) x :=
  Iff.trans ⟨of_decide_eq_true,decide_eq_true⟩ (interchangeable _ _).symm

-- 知道同异与不存在可报告的差别是两件事。说话人见到登记，听者没有。
-- 这里考察“两个位置在该次登记中是否同指”，没有重新引入对象语言等号。
theorem speakerAndListener :
    let entry := fun w : Unit → Bool => w ()
    let fixed := fun _ : Unit → Bool => true
    Determines entry entry ∧ Determines entry fixed ∧ Settles entry entry fixed ∧
    ¬ Settles (fun _ : Unit → Bool => ()) entry fixed ∧
    (∃ p : Formula Unit, Bipolar p ∧ ∀ w, Ground p w ↔ entry w = fixed w) := by
  intro entry fixed
  have self : Determines entry entry := fun _ _ h => h
  have yes : Determines entry fixed := fun _ _ _ => rfl
  exact ⟨self,yes,comparisonFromValues _ _ _ self yes,
    fun h => Bool.false_ne_true ((h (fun _ => true) (fun _ => false) rfl).mp rfl),
    .atom (),⟨⟨fun _ => true,rfl⟩,⟨fun _ => false,Bool.false_ne_true⟩⟩,fun _ => Iff.rfl⟩

/-! 序言、3.263、4.112–4.1211、6.53–6.54。试把一次澄清看作学会辨认
哪几处所用的是同一基本命题。note i j 是读者从使用中记下的配对，
不充当对象语言的事实前提。使用示例如何被领会仍在这项试验之外。 -/
inductive Linked (note : I → I → Prop) : I → I → Prop where
  | same (i) : Linked note i i
  | heard {i j} : note i j → Linked note i j
  | swap {i j} : Linked note i j → Linked note j i
  | follow {i j k} : Linked note i j → Linked note j k → Linked note i k

def agrees (note : I → I → Prop) (π : I → A) := ∀ i j, note i j → π i = π j

theorem useSound (note : I → I → Prop) (π : I → A) (ok : agrees note π) :
    ∀ i j, Linked note i j → π i = π j := by
  intro i j link
  induction link with
  | same => rfl
  | heard h => exact ok _ _ h
  | swap _ h => exact h.symm
  | follow _ _ h k => exact h.trans k

-- 若两位置未连通，把与 i 连通的全映到真，其余全映到假，仍满足每一项记录。
theorem twoReadings (note : I → I → Prop) (i j : I) (gap : ¬ Linked note i j) :
    ∃ π ρ : I → Bool, agrees note π ∧ agrees note ρ ∧
      Valid (recode π (indicator i j)) ∧ ¬ Valid (recode ρ (indicator i j)) := by
  letI := Classical.propDecidable
  let ρ := fun t => decide (Linked note i t)
  have respect : agrees note ρ := by
    intro u v h
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro z
      exact decide_eq_true (Linked.follow (of_decide_eq_true z) (.heard h))
    · intro z
      exact decide_eq_true (Linked.follow (of_decide_eq_true z) (.swap (.heard h)))
  have ne : ρ i ≠ ρ j := by
    intro e
    have yes : ρ i = true := decide_eq_true (.same i)
    exact gap (of_decide_eq_true (e.symm.trans yes))
  exact ⟨fun _ => false,ρ,fun _ _ _ => rfl,respect,(showsCoincidence _ _ _).mpr rfl,
    fun h => ne ((showsCoincidence _ _ _).mp h)⟩

theorem learntPattern (note : I → I → Prop) (i j : I) :
    (∀ π : I → Bool, agrees note π → Valid (recode π (indicator i j))) ↔
    Linked note i j := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro gap
    obtain ⟨_,ρ,_,ok,_,bad⟩ := twoReadings note i j gap
    exact bad (h ρ ok)
  · intro link π ok
    exact (showsCoincidence _ _ _).mpr (useSound note π ok _ _ link)

def resolved (note : I → I → Prop) (p : Formula I) :=
  ∀ π : I → Bool, agrees note π → Valid (recode π p)

-- 符合用法记录的各个位置不能再独立赋值。但每一投射一经固定，
-- 接受配对不排除其事实坐标上的任何一个世界。
theorem noReportFromUse (note : I → I → Prop) (p : Formula I) :
    resolved note p ↔ ∀ v : I → Bool, agrees note v → Ground p v := by
  constructor
  · intro h v hv
    exact (projectionTruth v id v (fun _ => rfl) p).symm.trans (h v hv id)
  · intro h π ok w
    exact (projectionTruth π w (fun i => w (π i)) (fun _ => rfl) p).trans
      (h _ (fun i j e => congrArg w (ok i j e)))

-- 能更换一批配对记录而不改变任何检验结果，当且仅当两批记录连通的位置完全相同。

theorem discardNotes (old kept : I → I → Prop) :
    (∀ p, resolved old p ↔ resolved kept p) ↔
    ∀ i j, Linked old i j ↔ Linked kept i j := by
  constructor
  · intro same i j
    exact (learntPattern old i j).symm.trans
      ((same (indicator i j)).trans (learntPattern kept i j))
  · intro same p
    constructor
    · intro h π ok
      exact h π (fun i j e => useSound kept π ok i j ((same i j).mp (.heard e)))
    · intro h π ok
      exact h π (fun i j e => useSound old π ok i j ((same i j).mpr (.heard e)))

-- 长链的中间各步可以丢掉，若只需认出两端的联系。删去一切痕迹则结果丢失。
def practice (x y : Nat) := y = x + 1
def remember (k x y : Nat) := x = 0 ∧ y = k

theorem whatRemains (k : Nat) :
    resolved practice (indicator 0 (k+1)) ∧
    resolved (remember (k+1)) (indicator 0 (k+1)) ∧
    ¬ resolved (fun _ _ => False) (indicator 0 (k+1)) ∧
    ¬ resolved (remember (k+1)) (indicator (k+1) (k+2)) := by
  have chain (n : Nat) : Linked practice 0 n := by
    induction n with
    | zero => exact .same _
    | succ n ih => exact .follow ih (.heard rfl)
  refine ⟨(learntPattern _ _ _).mpr (chain _),
    (learntPattern _ _ _).mpr (.heard ⟨rfl,rfl⟩),?_,?_⟩
  · intro h
    let π := fun i : Nat => decide (i = 0)
    have e := (showsCoincidence _ _ _).mp (h π (fun _ _ p => False.elim p))
    simp [π] at e
  · intro h
    let π := fun i : Nat => decide (i = k + 2)
    have ok : agrees (remember (k+1)) π := by
      rintro i j ⟨rfl,rfl⟩
      simp [π,Ne.symm (Nat.succ_ne_self k)]
    have e := (showsCoincidence _ _ _).mp (h π ok)
    simp [π,Ne.symm (Nat.succ_ne_self k)] at e

-- 可理解的引导本身若已经完整解释，就不能在保留全部原有指派的同一语言中
-- 变成缺词。这里检验把 3.263 与 6.54 的阐明看作同一过程的一个强版本。
theorem noLossByExtension (a b : I → Option A)
    (keeps : ∀ i x, a i = some x → b i = some x) (guide : Formula I)
    (initial : ∃ p, interpret a guide = some p) :
    ¬ ∃ i, i ∈ letters guide ∧ b i = none := by
  obtain ⟨p,h⟩ := initial
  intro gap
  have bad := (missingSign _ _).mpr gap
  rw [preservesReading a b keeps guide p h] at bad
  cases bad

/-! 7、序言及 6.53。区分发出一条断言、指出某处未赋义和获准这样做。
许可的范围作为参数给出，实际是否照办另论。 -/
def requiredSilence (permitted : (I → Prop) → Prop) (i : I) :=
  ∀ speech, permitted speech → ¬ speech i

-- 只加 Observes 所写的条件，不另加禁令。充分性用只谈 i 的方案检验。
theorem permittedExactly (states : I → Formula A → Prop) (i : I) :
    (∃ speech, Observes states speech ∧ speech i) ↔ ∃ p, states i p ∧ Bipolar p := by
  constructor
  · rintro ⟨speech,h,yes⟩
    exact h i yes
  · intro h
    exact ⟨fun t => t = i,fun _ e => e.symm ▸ h,rfl⟩

theorem normForSilence (states : I → Formula A → Prop) (i : I) :
    requiredSilence (Observes states) i ↔
      ∀ p, states i p → ∀ u v, eval u p = eval v p := by
  constructor
  · intro rule p hp u v
    cases hu : eval u p <;> cases hv : eval v p
    · rfl
    · have bi := (distinguishesWorlds p).mpr
        ⟨u,v,fun e => Bool.false_ne_true (hu.symm.trans (e.trans hv))⟩
      obtain ⟨s,ok,yes⟩ := (permittedExactly _ _).mpr ⟨p,hp,bi⟩
      exact False.elim (rule s ok yes)
    · have bi := (distinguishesWorlds p).mpr
        ⟨v,u,fun e => Bool.false_ne_true (hv.symm.trans (e.trans hu))⟩
      obtain ⟨s,ok,yes⟩ := (permittedExactly _ _).mpr ⟨p,hp,bi⟩
      exact False.elim (rule s ok yes)
    · rfl
  · exact fun fixed s ok => silenceUnderRule _ _ ok i fixed

-- 4.11 的“真命题的总体”与 6.53 的“能说的”在本模型中有分歧。
def demandsTruth (states : I → Formula A → Prop) (w : A → Bool) (s : I → Prop) :=
  ∀ i, s i → ∃ p, states i p ∧ Bipolar p ∧ Ground p w

theorem scientificReading (p : Formula A) (hp : Bipolar p) :
    let states := fun _ : Unit => fun q => q = p
    ¬ requiredSilence (Observes states) () ∧
    (∃ w, requiredSilence (demandsTruth states w) ()) ∧
    ∃ v, ¬ requiredSilence (demandsTruth states v) () := by
  intro states
  obtain ⟨v,yes⟩ := hp.1
  obtain ⟨w,no⟩ := hp.2
  obtain ⟨s,ok,said⟩ := (permittedExactly states ()).mpr ⟨p,rfl,hp⟩
  refine ⟨fun rule => rule s ok said,⟨w,?_⟩,
    ⟨v,fun rule => rule (fun _ => True) (fun _ _ => ⟨p,rfl,hp,yes⟩) trivial⟩⟩
  intro speech satisfied said
  obtain ⟨q,eq,_,trueAt⟩ := satisfied () said
  have e : q = p := eq
  exact no (e ▸ trueAt)

-- 指出符号 i 在句中用途未定，能否同“禁止拿此句断言”并行？
def couldState (a : I → Option A) (p : Formula I) (q : Formula A) :=
  interpret a p = some q

theorem diagnoseWithoutAsserting (a : I → Option A) (p : Formula I)
    (h : interpret a p = none) :
    requiredSilence (Observes (couldState a)) p ∧
    ∃ i, i ∈ letters p ∧ a i = none ∧
      (∀ f : I → Option A, f i = none → interpret f p = none) := by
  obtain ⟨i,inP,lost⟩ := (missingSign _ _).mp h
  refine ⟨?_,i,inP,lost,fun f e => (missingSign _ _).mpr ⟨i,inP,e⟩⟩
  intro speech rule said
  obtain ⟨q,hq,_⟩ := rule p said
  exact Option.noConfusion (h.symm.trans hq)

/-! 罗素导言 PDF 20–21 对读 4.1211、6.124、6.54。先考察一个有限元语言：
在原有事实词表之外，准许分别读到两个位置所用的坐标。用旧词表不能报告
用法是否相同，因为在全真的世界所有旧公式的值都不受投射变化影响。
换语言才有下列判断。 -/
def usageReport : Formula (Sum Bool Bool) :=
  let p := Formula.atom (Sum.inr false)
  let q := Formula.atom (Sum.inr true)
  both (arrow p q) (arrow q p)

def higherInput (π w : Bool → Bool) : Sum Bool Bool → Bool
  | .inl i => w (π i)
  | .inr i => π i

theorem nextLanguage :
    (¬ ∃ p : Formula Bool, ∀ π w : Bool → Bool,
      Ground (recode π p) w ↔ Valid (recode π (indicator false true))) ∧
    (∀ π w : Bool → Bool, Ground usageReport (higherInput π w) ↔
      Valid (recode π (indicator false true))) ∧
    (∀ p : Formula Bool, ∀ π w : Bool → Bool,
      eval (higherInput π w) (recode Sum.inl p) = eval w (recode π p)) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨p,h⟩
    let all := fun _ : Bool => true
    obtain ⟨same,ok,no⟩ := oneWorldNotStructure
    have yes : Ground (recode (fun _ => false) p) all := (h _ _).mpr ok
    exact no ((h id all).mp ((same p).symm.trans yes))
  · intro π w
    rw [showsCoincidence]
    simp only [usageReport,bothGround,arrow,Ground,eval,higherInput]
    cases π false <;> cases π true <;> decide
  · intro p π w
    exact (projectionTruth Sum.inl _ (fun i => w (π i)) (fun _ => rfl) p).trans
      (projectionTruth π w _ (fun _ => rfl) p).symm

-- 层级的弱模型。第 n 层可检查头 n 个位置，不预设存在最后一层。
def readableAt (n : Nat) (issue : (Nat → Bool) → Bool) :=
  ∃ p : Formula (Fin n), ∀ w : Nat → Bool,
    eval (fun i => w i.val) p = issue w

theorem furtherLevel (n : Nat) :
    (∀ issue, readableAt n issue → readableAt (n+1) issue) ∧
    ¬ readableAt n (fun w => w n) ∧ readableAt (n+1) (fun w => w n) := by
  refine ⟨?_,?_,⟨.atom ⟨n,Nat.lt_succ_self n⟩,fun _ => rfl⟩⟩
  · rintro issue ⟨p,h⟩
    let up : Fin n → Fin (n+1) := fun i => ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩
    exact ⟨recode up p,fun w =>
      (projectionTruth up _ (fun i => w i.val) (fun _ => rfl) p).trans (h w)⟩
  · rintro ⟨p,h⟩
    let v := fun i => decide (i = n)
    have same (i : Fin n) : v i.val = false := decide_eq_false (Nat.ne_of_lt i.isLt)
    have e := usesLetters p (fun i => v i.val) (fun _ => false) (fun i _ => same i)
    exact Bool.false_ne_true ((h (fun _ => false)).symm.trans
      (e.symm.trans ((h v).trans (decide_eq_true rfl))))

end PhilosophyLean.TractatusElucidation

namespace PhilosophyLean.AufbauSpace

open PhilosophyLean.Aufbau PhilosophyLean.AufbauObjects

variable {A B C E I P Q S T : Type} {m : Threshold} {cs : Census E} {r : Rel E}

/-! IV B §§123–125，第二份 PDF 54–57，书页 163–166。
§124 评述以可能侧面为起点的方法。检验只用既有侧面时的限制。
exposed 记录从各观察点可取得的点，不把可能的侧面先列为基本项。 -/
def glimpse (exposed : I → P → Prop) (thing : ClassOf P) (i : I) :=
  fun p => thing p ∧ exposed i p

theorem allViewsDetermine (exposed : I → P → Prop) :
    (∀ a b, glimpse exposed a = glimpse exposed b → a = b) ↔
    ∀ p, ∃ i, exposed i p := by
  constructor
  · intro h p
    apply Classical.byContradiction
    intro none
    have e : glimpse exposed (fun x => x = p) = glimpse exposed (fun _ => False) := by
      funext i x
      apply propext
      constructor
      · rintro ⟨rfl,v⟩
        exact (none ⟨i,v⟩).elim
      · exact fun k => k.1.elim
    have bad := congrFun (h _ _ e) p
    exact Eq.mp bad rfl
  · intro all a b h
    funext p
    obtain ⟨i,hi⟩ := all p
    have e := congrFun (congrFun h i) p
    exact propext ⟨fun u => (Eq.mp e ⟨u,hi⟩).1,fun u => (Eq.mpr e ⟨u,hi⟩).1⟩

/-! §125 的最小维数分两步检验。以下专取每个空间坐标只有两值的格子。
用 2^d 个格点编码 d 个二值坐标，用四个位置代表一个 2×2 的视野。
这只检验容量，既没有将维数定义为基数，也没有把格子的证明移给实数连续统。 -/
structure Screen (d : Nat) where
  project : Fin (2^d) → Fin 4
  chosen : Fin 4 → Fin (2^d)
  full : ∀ i, project (chosen i) = i

def Behind {d : Nat} (s : Screen d) :=
  ∃ i p, s.project p = i ∧ p ≠ s.chosen i

theorem occupiedCells {d : Nat} (s : Screen d) :
    (∀ i j, s.chosen i = s.chosen j → i = j) ∧
    (Behind s ↔ ∃ p, ∀ i, p ≠ s.chosen i) := by
  constructor
  · intro i j e
    exact (s.full i).symm.trans ((congrArg s.project e).trans (s.full j))
  · constructor
    · rintro ⟨i,p,h,k⟩
      refine ⟨p,?_⟩
      intro j e
      have ij := h.symm.trans ((congrArg s.project e).trans (s.full j))
      exact k (ij.symm ▸ e)
    · rintro ⟨p,h⟩
      exact ⟨_,p,rfl,h _⟩

theorem screenBound {d : Nat} (s : Screen d) : 2 ≤ d := by
  have f := (occupiedCells s).1
  have a : (s.chosen 0).val ≠ (s.chosen 1).val := fun h => (by decide : (0 : Fin 4) ≠ 1) (f _ _ (Fin.ext h))
  have b : (s.chosen 0).val ≠ (s.chosen 2).val := fun h => (by decide : (0 : Fin 4) ≠ 2) (f _ _ (Fin.ext h))
  have c : (s.chosen 1).val ≠ (s.chosen 2).val := fun h => (by decide : (1 : Fin 4) ≠ 2) (f _ _ (Fin.ext h))
  apply Classical.byContradiction
  intro h
  have small : 2^d ≤ 2 := Nat.pow_le_pow_right (by decide : 2 > 0) (j := 1) (by omega)
  omega

theorem extraLayer {d : Nat} (s : Screen d) (h : Behind s) : 3 ≤ d := by
  have lower := screenBound s
  have need : d ≠ 2 := by
    rintro rfl
    obtain ⟨p,hp⟩ := (occupiedCells s).2.mp h
    have only : ∀ a b c e : Fin 4, a ≠ b → a ≠ c → a ≠ e → b ≠ c → b ≠ e → c ≠ e →
        ∀ x : Fin 4, x = a ∨ x = b ∨ x = c ∨ x = e := by decide
    have diff : ∀ i j, i ≠ j → s.chosen i ≠ s.chosen j :=
      fun i j ne eq => ne ((occupiedCells s).1 i j eq)
    rcases only _ _ _ _ (diff 0 1 (by decide)) (diff 0 2 (by decide))
      (diff 0 3 (by decide)) (diff 1 2 (by decide)) (diff 1 3 (by decide))
      (diff 2 3 (by decide)) p with e|e|e|e
    · exact hp 0 e
    · exact hp 1 e
    · exact hp 2 e
    · exact hp 3 e
  omega

def flat : Screen 2 := ⟨id,id,fun _ => rfl⟩

def double : Screen 3 where
  project i := ⟨i.val % 4,Nat.mod_lt _ (by decide)⟩
  chosen i := ⟨i.val,Nat.lt_of_lt_of_le i.isLt (by decide)⟩
  full i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

/-- 另加一个时间坐标。在这一格子模型中，同时要求有同方向的另一个点才把下界抬到 4。 -/
theorem leastGrid :
    (∃ s : Screen 3, Behind s) ∧
    (∀ d (s : Screen d), Behind s → 4 ≤ d + 1) ∧
    (¬ Behind flat) := by
  refine ⟨⟨double,0,4,rfl,by decide⟩,fun d s h => Nat.succ_le_succ (extraLayer s h),?_⟩
  intro h
  obtain ⟨p,hp⟩ := (occupiedCells flat).2.mp h
  exact hp p rfl

/-- 一次缺测并不提供同一时刻第二个点的见证。此模型只要求在场和被看见可分。 -/
theorem interruptedView :
    ∃ s : Screen 2, ∃ line : Nat → Fin (2^2), ∃ seen : Nat → Fin (2^2) → Prop,
      (∀ t, s.project (line t) = 0) ∧ seen 0 (line 0) ∧ ¬ seen 1 (line 1) ∧
      seen 2 (line 2) ∧ ¬ Behind s :=
  ⟨flat,fun _ => 0,fun t p => t ≠ 1 ∧ p = 0,fun _ => rfl,
    ⟨by decide,rfl⟩,fun h => h.1 rfl,⟨by decide,rfl⟩,leastGrid.2.2⟩

/-! §§125–127。时间截面是第一坐标取定值的点类。下面取有序离散的时标，
保留 §126 第 1、4 条的单值性和一一对应。连续性并未用离散条件替代。 -/
def slice (t : T) : ClassOf (T × S) := fun p => p.1 = t

theorem classOfTimes (t : T) (s : S) :
    Circle (fun p q : T × S => p.1 = q.1) (slice t) :=
  ⟨fun _ _ h k => Eq.trans h (Eq.symm k),fun _ h => h (t,s) rfl⟩

theorem completeOrder (station : E → Nat × S)
    (single : ∀ x y, (station x).1 = (station y).1 → (station x).2 = (station y).2)
    (pair : ∀ x y, station x = station y → x = y)
    (edge : ∀ x y, r x y → (station x).1 < (station y).1) :
    (∀ x y, Chain r x y → (station x).1 < (station y).1) ∧
    (∀ x y, x ≠ y → (station x).1 < (station y).1 ∨ (station y).1 < (station x).1) := by
  refine ⟨fun _ _ => chainEarlier (fun x => (station x).1) edge,?_⟩
  intro x y n
  have d : (station x).1 ≠ (station y).1 :=
    fun e => n (pair _ _ (Prod.ext e (single _ _ e)))
  omega

/-- 视线发出点和所见点的时间不必相同。有限传播时间下，同一观察时刻
收到的两束光，其所见点同时当且仅当延迟相同。 -/
theorem delays (a b u v t : Nat) (h : a + u = t) (k : b + v = t) :
    (a = b ↔ u = v) ∧ (a = t ↔ u = 0) := by omega

/-- §126 第 5 条用到的是已经安置的视觉性质。§117 的排斥性
保证同一体验一个位置上至多有一个个别感觉。仅在视觉性质的子类型上成圈。 -/
theorem oneToken (a b : Sensation m cs r) (vis : ClassOf (Quality m cs r))
    (ha : vis a.quality) (hb : vis b.quality)
    (p : Place (SeparateOrSame (fun q : {q // vis q} => q.val.members)))
    (u : AtPlace p ⟨a.quality,ha⟩) (v : AtPlace p ⟨b.quality,hb⟩) (same : simultaneous a b) : a = b := by
  have eq : a.quality = b.quality := by
    apply Classical.byContradiction
    intro ne
    exact samePlaceExcludes p u v (fun h => ne (congrArg Subtype.val h)) a.experience a.occurs (Eq.mpr (congrArg b.quality.members same) b.occurs)
  cases a
  cases b
  simp only [simultaneous] at same
  simp only at eq
  congr

/-- 固定两位置之间的角度仍允许整个方向系改变。以两条互成直角的视线为例。 -/
def angle (u v : Bool) : Nat := if u = v then 0 else 90

def rot (t p : Bool) := if t then !p else p

theorem turnOfSight :
    (∀ i j t u, angle (rot t i) (rot t j) = angle (rot u i) (rot u j)) ∧
    (∀ i j t, angle (rot t i) (rot t j) < 10 ↔ i = j) ∧
    rot false false ≠ rot true false := by
  unfold angle rot
  decide

end PhilosophyLean.AufbauSpace

namespace PhilosophyLean.AufbauSpace

open PhilosophyLean.Aufbau PhilosophyLean.AufbauObjects

/-! §§126(6–11)、127、130，书页 167–172。只抽取水平截面上的两条世界线。
观察位置固定在 (1,0)。视线编号 r 表示由此经过 (r,2) 的半直线。
红点在 (t,2)，蓝点在 (1,d)。各自取同色，t 取自然数。
深度用正整数抽样，世界点在每一截面内用视线编号和深度表示。 -/
def rayAt (r x z : Nat) := 0 < z ∧ 2*x + z = 2 + z*r

theorem sightGeometry (d : Nat) (hd : 0 < d) (t r : Nat) :
    (rayAt r t 2 ↔ r = t) ∧ (rayAt r 1 d ↔ r = 1) := by
  unfold rayAt
  constructor
  · omega
  · constructor
    · intro h
      apply Nat.mul_left_cancel hd
      rw [Nat.mul_one]
      omega
    · rintro rfl
      simp [hd]

def redBlue (d t : Nat) (p : Nat × Nat) (blue : Bool) :=
  (p = (t,2) ∧ blue = false) ∨ (p = (1,d) ∧ blue = true)

def received (d t : Nat) (p : Nat × Nat) (blue : Bool) :=
  (p = (t,2) ∧ blue = false) ∨ (p = (1,d) ∧ blue = true ∧ t ≠ 1)

def unseen (d t : Nat) (p : Nat × Nat) :=
  (∃ b, redBlue d t p b) ∧ ¬ ∃ b, received d t p b

def clear (d : Nat) :=
  ∀ t p q b, unseen d t p → received d t q b → p.1 = q.1 → ¬ p.2 < q.2

def fits (d : Nat) := 0 < d ∧ (∀ t, SingleValued (redBlue d t)) ∧ clear d

theorem onlyHidden (d t : Nat) (p : Nat × Nat) :
    unseen d t p ↔ t = 1 ∧ p = (1,d) ∧ d ≠ 2 := by
  constructor
  · rintro ⟨⟨b,h|h⟩,n⟩
    · exact (n ⟨b,Or.inl h⟩).elim
    · have e : t = 1 := Classical.byContradiction fun k => n ⟨b,Or.inr ⟨h.1,h.2,k⟩⟩
      refine ⟨e,h.1,?_⟩
      rintro rfl
      exact n ⟨false,Or.inl ⟨by rw [h.1,e],rfl⟩⟩
  · rintro ⟨rfl,rfl,k⟩
    refine ⟨⟨true,Or.inr ⟨rfl,rfl⟩⟩,?_⟩
    rintro ⟨b,⟨e,_⟩|⟨_,_,n⟩⟩
    · exact k (congrArg Prod.snd e)
    · exact n rfl

/-- 第 8 条排除更近的蓝点，同一点只取一色又排除同深度。 -/
theorem depthCriterion (d : Nat) : fits d ↔ 2 < d := by
  constructor
  · rintro ⟨_,one,front⟩
    have ne : d ≠ 2 := by
      rintro rfl
      exact Bool.false_ne_true (one 1 (1,2) false true (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩))
    have h : ¬ d < 2 := front 1 (1,d) (1,2) false
      ((onlyHidden _ _ _).mpr ⟨rfl,rfl,ne⟩) (Or.inl ⟨rfl,rfl⟩) rfl
    omega
  · intro lt
    refine ⟨by omega,?_,?_⟩
    · rintro t p b c (⟨rfl,rfl⟩|⟨rfl,rfl⟩) (⟨h,rfl⟩|⟨h,rfl⟩)
      · rfl
      · have e : 2 = d := congrArg Prod.snd h
        omega
      · have e : d = 2 := congrArg Prod.snd h
        omega
      · rfl
    · intro t p q b hide seen _
      obtain ⟨rfl,rfl,_⟩ := (onlyHidden _ _ _).mp hide
      rcases seen with ⟨rfl,_⟩|⟨_,_,k⟩
      · exact Nat.not_lt.mpr (Nat.le_of_lt lt)
      · exact (k rfl).elim

def picture (d t r : Nat) (b : Bool) := ∃ z, received d t (r,z) b

theorem projectedImage (d t r : Nat) (b : Bool) :
    picture d t r b ↔ (r = t ∧ b = false) ∨ (r = 1 ∧ b = true ∧ t ≠ 1) := by
  constructor
  · rintro ⟨z,⟨e,k⟩|⟨e,k⟩⟩
    · exact Or.inl ⟨congrArg Prod.fst e,k⟩
    · exact Or.inr ⟨congrArg Prod.fst e,k⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl,n⟩)
    · exact ⟨2,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨d,Or.inr ⟨rfl,rfl,n⟩⟩

/-- 同一观察序列有两个相容的延拓。用 §94 的保持检验，同时检验被遮挡时的第 8 条。
两种解中蓝点静止，红点从左向右等速运动。这并未优化全部指标。 -/
theorem occludedTwice :
    fits 3 ∧ fits 4 ∧ picture 3 = picture 4 ∧
    unseen 3 1 (1,3) ∧ unseen 4 1 (1,4) ∧
    (¬ redBlue 4 1 (1,3) true) ∧
    (∃ f g : Nat → Nat, (∀ t, fits (f t) ∧ fits (g t)) ∧
      (∀ t u, f t = f u ∧ g t = g u) ∧ f 1 ≠ g 1) := by
  have a := (depthCriterion 3).mpr (by decide)
  have b := (depthCriterion 4).mpr (by decide)
  refine ⟨a,b,?_,(onlyHidden _ _ _).mpr ⟨rfl,rfl,by decide⟩,
    (onlyHidden _ _ _).mpr ⟨rfl,rfl,by decide⟩,by unfold redBlue; decide,?_⟩
  · funext t r c
    exact propext ((projectedImage _ _ _ _).trans (projectedImage _ _ _ _).symm)
  · exact stableDepth (fun (_ : Nat) k => fits k) 1 3 4 (by decide) (fun _ => ⟨a,b⟩)

/-! 第 11 条的 a 与 b。已见前两次位置为 0 和 1，第三次待补。
离散模型分别罚速度变化和速度本身。以下权重为解释者所取。 -/
def gap (x y : Nat) := (x - y) + (y - x)
def effort (a b x : Nat) := a * gap x 2 + b * gap x 1

theorem competingMotion :
    (¬ ∃ x, (∀ y, gap x 2 ≤ gap y 2) ∧ (∀ y, gap x 1 ≤ gap y 1)) ∧
    Describes (fun x => ∀ y, effort 2 1 x ≤ effort 2 1 y) 2 ∧
    Describes (fun x => ∀ y, effort 1 2 x ≤ effort 1 2 y) 1 ∧
    (∀ x, (∀ y, effort 1 1 x ≤ effort 1 1 y) ↔ x = 1 ∨ x = 2) := by
  unfold Describes effort gap
  refine ⟨?_,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · rintro ⟨x,h,k⟩
    have a := h 2
    have b := k 1
    omega
  · intro y; omega
  · intro x h; have a := h 2; omega
  · intro y; omega
  · intro x h; have a := h 1; omega
  · intro x
    constructor
    · intro h; have a := h 1; omega
    · intro h y; omega

end PhilosophyLean.AufbauSpace

namespace PhilosophyLean.AufbauSpace

open PhilosophyLean.Aufbau PhilosophyLean.AufbauObjects

variable {E I P S T : Type} {m : Threshold} {cs : Census E} {r : Rel E}

/-! §§126(9、11c–d)、128。只看各线都有定义的共同时段 T。所有时间取点的函数
表示图像。保持邻接给出一项精确充分条件。几何连续、近似程度和时段长度另定。 -/
def bundle (path : I → T → S) : ClassOf (T × S) :=
  fun p => ∃ i, path i p.1 = p.2

def state (k : ClassOf (T × S)) (t : T) := fun p => k p ∧ slice t p

def together (path : I → T → S) (p q : T × S) :=
  ∃ i, path i p.1 = p.2 ∧ path i q.1 = q.2

theorem statesAndLines (path : I → T → S) (t : T) (p : T × S) :
    (state (bundle path) t p ↔ ∃ i, p = (t,path i t)) ∧
    (bundle path p ↔ ∃ u, state (bundle path) u p) ∧
    (bundle path p ↔ together path p p) := by
  refine ⟨⟨?_,?_⟩,⟨fun h => ⟨p.1,h,rfl⟩,fun ⟨_,h,_⟩ => h⟩,
    ⟨fun ⟨i,h⟩ => ⟨i,h,h⟩,fun ⟨i,h,_⟩ => ⟨i,h⟩⟩⟩
  · rintro ⟨⟨i,h⟩,e⟩
    change p.1 = t at e
    exact ⟨i,Prod.ext e (by rw [← e,h])⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨i,rfl⟩,rfl⟩

theorem lineReference (path : I → T → S)
    (separate : ∀ i j t, path i t = path j t → i = j) :
    transitive (together path) ∧
    (∀ p q, together path p q → p.1 = q.1 → p = q) := by
  constructor
  · rintro x y z ⟨i,a,b⟩ ⟨j,c,d⟩
    obtain rfl := separate i j y.1 (b.trans c.symm)
    exact ⟨i,a,d⟩
  · rintro p q ⟨i,h,k⟩ e
    exact Prod.ext e (h.symm.trans ((congrArg (path i) e).trans k))

def crossing (i : Bool) (t : Nat) := if t = 1 then false else i

theorem crossingLines :
    together crossing (0,false) (1,false) ∧ together crossing (1,false) (2,true) ∧
    ¬ together crossing (0,false) (2,true) ∧ ¬ transitive (together crossing) := by
  have a : together crossing (0,false) (1,false) := ⟨false,rfl,rfl⟩
  have b : together crossing (1,false) (2,true) := ⟨true,rfl,rfl⟩
  have c : ¬ together crossing (0,false) (2,true) := by
    rintro ⟨i,h,k⟩
    exact Bool.false_ne_true (Eq.trans (Eq.symm h : false = i) k)
  exact ⟨a,b,c,fun h => c (h _ _ _ a b)⟩

def links (near : Rel S) (path : I → T → S) (t : T) : Rel I :=
  fun i j => near (path i t) (path j t)

def stays (near : Rel S) (path : I → T → S) :=
  ∀ t u i j, links near path t i j ↔ links near path u i j

theorem sameChains {near : Rel S} {path : I → T → S} (s : stays near path) (t u : T) :
    ∀ i j, Chain (links near path t) i j ↔ Chain (links near path u) i j := by
  have move : ∀ a b i j, Chain (links near path a) i j → Chain (links near path b) i j := by
    intro a b i j h
    induction h with
    | one x => exact .one ((s a b _ _).mp x)
    | join _ _ h k => exact .join h k
  exact fun _ _ => ⟨move t u _ _,move u t _ _⟩

def rigid (measure : S → S → Nat) (path : I → T → S) :=
  ∀ t u i j, measure (path i t) (path j t) = measure (path i u) (path j u)

def close (measure : S → S → Nat) (bound : Nat) := fun x y => measure x y ≤ bound

def flex (i t : Bool) : Nat := if i then (if t then 2 else 1) else 0

theorem flexibleBundle (metric : S → S → Nat) (path : I → T → S) (n : Nat) :
    (rigid metric path → stays (close metric n) path) ∧
    stays (close gap 2) flex ∧ ¬ rigid gap flex := by
  refine ⟨?_,?_,?_⟩
  · intro h t u i j
    unfold links close
    rw [h t u i j]
  · unfold stays links close gap flex
    decide
  · intro h
    exact (by decide : (1 : Nat) ≠ 2) (h false true true false)

/-- 交换跟踪和原地不动给出相同的两个截面，线的延续关系却不相同。
此例只检验截面反演，不声称两组轨迹都受原文运动准则优选。 -/
theorem snapshots :
    let fixed := fun (i _ : Bool) => i
    (∀ t, state (bundle fixed) t = state (bundle rot) t) ∧
    rigid angle fixed ∧ rigid angle rot ∧
    together fixed (false,false) (true,false) ∧
    ¬ together rot (false,false) (true,false) := by
  intro fixed
  have eq : bundle fixed = bundle rot := by
    funext p
    apply propext
    constructor
    · intro _
      refine ⟨rot p.2 p.1,?_⟩
      rcases p with ⟨a,b⟩
      cases a <;> cases b <;> rfl
    · exact fun _ => ⟨p.2,rfl⟩
  refine ⟨fun t => by rw [eq],fun _ _ _ _ => rfl,?_,⟨false,rfl,rfl⟩,?_⟩
  · unfold rigid angle rot
    decide
  · rintro ⟨i,h,k⟩
    cases i <;> contradiction

/-- 给早先的 Aspect、SeenPart 补上反向和精确像。须保留物体成员限制，
否则可把一个感觉替它在物体外的另一对应点也算进来。 -/
theorem imageOfAspect (v : Projection r cs m P) (k : ClassOf P) (x : E) (p : P) :
    (SeenPart v k x p ↔ k p ∧ ∃ a, Aspect v k x a ∧ v.seen a p) ∧
    (SeenPart v k x p → v.time p = v.date x) := by
  constructor
  · constructor
    · rintro ⟨h,a,e,s⟩
      exact ⟨h,a,⟨e,p,h,s⟩,s⟩
    · rintro ⟨h,a,⟨e,_⟩,s⟩
      exact ⟨h,a,e,s⟩
  · rintro ⟨_,a,e,s⟩
    exact (v.sameTime a p s).trans (congrArg v.date e)

end PhilosophyLean.AufbauSpace

namespace PhilosophyLean.AufbauSpace

open PhilosophyLean.Aufbau PhilosophyLean.AufbauObjects

variable {A B C E I P Q T : Type}

/-! §§129–131，书页 171–174。先保留 §129 的四种描述。以 I 为身体部位或相应的运动编号，
push、move 记接触和运动，respond、feel 记对应感觉。已经固定候选的对应方式，
wholeOpen 说整个可见状态是开放的，不仅限当下所见部分。
第 5 条指向随后标识其他感觉的工作，未把它当前提。 -/
structure Signs (A I T : Type) where
  nearEye : A → T → Prop
  wholeOpen : A → T → Prop
  push : A → I → T → Prop
  respond : I → T → Prop
  move : A → I → T → Prop
  feel : I → T → Prop

def apparent (s : Signs A I T) (x : A) :=
  ∀ t, s.nearEye x t ∧ s.wholeOpen x t

def mine (s : Signs A I T) (x : A) :=
  apparent s x ∧ (∀ i t, s.push x i t → s.respond i t) ∧
    (∀ i t, s.move x i t → s.feel i t)

theorem touchSelects (s : Signs A I T) (x : A) (ok : mine s x)
    (distinguish : ∀ y, apparent s y → x ≠ y →
      ∃ i t, s.push y i t ∧ ¬ s.push x i t)
    (noExtra : ∀ i t, s.respond i t → s.push x i t) :
    Describes (mine s) x := by
  refine ⟨ok,?_⟩
  intro y h
  apply Classical.byContradiction
  intro n
  obtain ⟨i,t,a,b⟩ := distinguish y h.1 (Ne.symm n)
  exact b (noExtra _ _ (h.2.1 _ _ a))

/-- 两候选在不同的时刻受压。两刻都有压觉时，单向条件并不排除其一。 -/
def pairedBodies : Signs Bool Unit Bool :=
  ⟨fun _ _ => True,fun _ _ => True,fun x _ t => x = t,fun _ _ => True,
   fun _ _ t => t = true,fun _ t => t = true⟩

theorem pressureSurplus :
    (∀ x, mine pairedBodies x) ∧
    (∀ x y : Bool, x ≠ y → ∃ i t, pairedBodies.push y i t ∧ ¬ pairedBodies.push x i t) ∧
    ¬ ∃ x, Describes (mine pairedBodies) x := by
  have all : ∀ x, mine pairedBodies x :=
    fun _ => ⟨fun _ => ⟨trivial,trivial⟩,fun _ _ _ => trivial,fun _ _ h => h⟩
  refine ⟨all,fun _ y n => ⟨(),y,rfl,n⟩,?_⟩
  rintro ⟨x,_,one⟩
  exact Bool.false_ne_true ((one false (all _)).trans (one true (all _)).symm)

/-- §130。触到相应的身体位置。若只知道一批可能位置，交集仍可能多值。 -/
def joint (bySight byTouch : ClassOf P) : ClassOf P := fun p => bySight p ∧ byTouch p

theorem contactAt (sight : ClassOf P) (skin : I → P) (i : I) :
    (∃ p, joint sight (fun p => p = skin i) p) ↔
      Describes (joint sight (fun p => p = skin i)) (skin i) := by
  constructor
  · rintro ⟨p,u,rfl⟩
    exact ⟨⟨u,rfl⟩,fun _ h => h.2⟩
  · exact fun h => ⟨_,h.1⟩

theorem touchAndOcclusion :
    Describes (joint fits (fun k => k = 3)) 3 ∧
    (¬ ∃ k, joint fits (fun j => j = 2) k) ∧
    (¬ ∃ k, Describes (joint fits (fun j => j = 3 ∨ j = 4)) k) := by
  obtain ⟨a,b,_⟩ := occludedTwice
  refine ⟨(contactAt fits (fun _ : Unit => 3) ()).mp ⟨3,a,rfl⟩,?_,?_⟩
  · rintro ⟨k,h,rfl⟩
    exact Nat.lt_irrefl _ ((depthCriterion _).mp h)
  · rintro ⟨k,_,u⟩
    exact (by decide : (3 : Nat) ≠ 4) ((u 3 ⟨a,Or.inl rfl⟩).trans (u 4 ⟨b,Or.inr rfl⟩).symm)

/-- 若给定待覆盖的表面，补齐所需的最小附加部分恰是没有色点的部分。
这里只检查覆盖，不从一批有限点推出拓扑闭合性。 -/
theorem tactileRemainder (surface coloured touched : ClassOf P) :
    Included surface (fun p => coloured p ∨ touched p) ↔
    Included (fun p => surface p ∧ ¬ coloured p) touched := by
  constructor
  · exact fun h p z => (h p z.1).resolve_left z.2
  · intro h p z
    by_cases c : coloured p
    · exact Or.inl c
    · exact Or.inr (h p ⟨z,c⟩)

/-! §131。按有限观察次数试作“通常不出现”的操作化。要求确有遮断，
把遮断时仍出现的次数与遮断总数比较。原文没有定下半数。 -/
def countWhen (test : T → Bool) (times : List T) := (times.filter test).length

def selected (times : List T) (shut : T → Bool) (occurs : I → T → Bool) (i : I) :=
  2 * countWhen (fun t => shut t && occurs i t) times < countWhen shut times

def sourceReading (i : Bool) (t : Fin 5) : Bool :=
  if i then decide (t.val ≥ 4) else decide (t.val ≥ 3)

theorem commonBlock :
    let tests : List (Fin 5) := [0,1,2,3,4]
    let shut := fun t : Fin 5 => decide (t.val < 3)
    (∀ i, selected tests shut sourceReading i) ∧
    sourceReading false 3 ≠ sourceReading true 3 ∧
    ¬ ∃ i, Describes (selected tests shut sourceReading) i := by
  intro tests shut
  have both : ∀ i, selected tests shut sourceReading i := by
    dsimp [tests,shut]
    unfold selected countWhen
    decide
  refine ⟨both,by decide,?_⟩
  rintro ⟨i,_,u⟩
  exact Bool.false_ne_true ((u _ (both false)).trans (u _ (both true)).symm)

/-- 单从互斥辨不出热与冷的方向。同一皮肤位置上的两类可交换。
另加一个指向刺激变化的标识才分得出。 -/
theorem opposedSenses (label : ClassOf Bool)
    (byExclusion : ∀ f : Bool → Bool, (∀ x y, x ≠ y ↔ f x ≠ f y) →
      ∀ x, label x → label (f x)) :
    (¬ ∃ i, Describes label i) ∧
    (label false → Describes (fun i => label i ∧ i = false) false) := by
  refine ⟨?_,fun h => ⟨⟨h,rfl⟩,fun _ h => h.2⟩⟩
  rintro ⟨i,ok,one⟩
  have eq := one _ (byExclusion Bool.not (by decide) i ok)
  cases i <;> contradiction

/-! §132。以先前已有的性质类为材料。conscious 与 added 可同属一个时刻，
也可只有一方出现。相应状态的类不额外安置一个持续的实体。 -/
def history (conscious added : T → ClassOf Q) (t : T) : ClassOf Q :=
  fun q => conscious t q ∨ added t q

def selfStates (conscious added : T → ClassOf Q) :=
  fun s => ∃ t, history conscious added t = s

theorem noNewMaterials (conscious added : T → ClassOf Q)
    (origin : ∀ t q, added t q → ∃ u, conscious u q) (q : Q) :
    (∃ s, selfStates conscious added s ∧ s q) ↔ ∃ u, conscious u q := by
  constructor
  · rintro ⟨s,⟨t,rfl⟩,a|b⟩
    · exact ⟨t,a⟩
    · exact origin _ _ b
  · rintro ⟨u,h⟩
    exact ⟨_,⟨u,rfl⟩,Or.inl h⟩

theorem recombination :
    let conscious := fun (t : Option Bool) (q : Bool) => t = some q
    let added := fun (t : Option Bool) (_ : Bool) => t = none
    (∀ t q, added t q → ∃ u, conscious u q) ∧
    selfStates conscious added (fun _ => True) ∧
    (¬ ∃ t, conscious t = fun _ => True) := by
  intro conscious added
  refine ⟨fun _ q _ => ⟨some q,rfl⟩,⟨none,?_⟩,?_⟩
  · funext q
    exact propext ⟨fun _ => trivial,fun _ => Or.inr rfl⟩
  · rintro ⟨t,h⟩
    have a : t = some false := Eq.mpr (congrFun h false) trivial
    have b : t = some true := Eq.mpr (congrFun h true) trivial
    exact Bool.false_ne_true (Option.some.inj (a.symm.trans b))

/-- 已知前段每一项相同仍可在下一个知觉处不同。对迟至 n 的任意同一补入，
不存在仅从这一段读取下一项且同时适合两条记录的函数。 -/
theorem suddenPerception (n : Nat) (early : Nat → Q) (x y : Q) (ne : x ≠ y) :
    let row := fun z t => if t < n then early t else z
    (∀ i : Fin n, row x i.val = row y i.val) ∧
    ¬ ∃ f : (Fin n → Q) → Q, ∀ z, f (fun i => row z i.val) = row z n := by
  intro row
  have e : ∀ i : Fin n, row x i.val = row y i.val := by
    intro i
    simp [row,i.isLt]
  refine ⟨e,?_⟩
  rintro ⟨f,h⟩
  have same := (h x).symm.trans ((congrArg f (funext e)).trans (h y))
  exact ne (by simpa [row] using same)

end PhilosophyLean.AufbauSpace

namespace PhilosophyLean.AufbauSpace

open PhilosophyLean.Aufbau

variable {A B C E I P Q S T : Type}

/-! §§133–134，书页 176–179。将一种性质沿一条线无变化地延伸是强特例。
以不同主体作另一指标，比较同一主体内的稳定性和主体之间的一致性。 -/
def compatible (data : T → Option Q) (q : Q) :=
  ∀ t p, data t = some p → p = q

theorem sameOnTrack (data : T → Option Q) (t : T) (q : Q) (first : data t = some q) :
    (∃ p, compatible data p) ↔ Describes (compatible data) q := by
  constructor
  · rintro ⟨p,h⟩
    have e := h _ _ first
    exact ⟨e.symm ▸ h,fun _ k => (k _ _ first).symm⟩
  · exact fun h => ⟨_,h.1⟩

theorem sugarAndTone (tasted heard : T → Option Q) (q r : Q)
    (unchanged : ∀ t, tasted t = none ∨ tasted t = some q)
    (t u : T) (sample : tasted t = some q) (one : heard t = some q)
    (another : heard u = some r) (diff : q ≠ r) :
    Describes (compatible tasted) q ∧ ¬ ∃ p, compatible heard p := by
  constructor
  · apply (sameOnTrack tasted _ _ sample).mp
    refine ⟨q,?_⟩
    intro i p e
    rcases unchanged i with no | yes
    · rw [no] at e
      contradiction
    · exact Option.some.inj (e.symm.trans yes)
  · rintro ⟨p,h⟩
    exact diff ((h _ _ one).trans (h _ _ another).symm)

theorem disagreement :
    ∃ data : Bool → Nat → Option Bool,
    (∀ i, ∃ q, Describes (compatible (data i)) q) ∧
    ¬ ∃ q, ∀ i, compatible (data i) q := by
  refine ⟨fun i _ => some i,fun i => ⟨i,?_,?_⟩,?_⟩
  · exact fun _ _ h => (Option.some.inj h).symm
  · exact fun _ h => (h 0 i rfl).symm
  · rintro ⟨q,h⟩
    exact Bool.false_ne_true ((h false 0 false rfl).trans (h true 0 true rfl).symm)

/-- 用已经标明的一类对象回指性质。若只由“具有此色”标明对象，
非空的每个颜色类都能自证。 -/
def hueOf (leaf : ClassOf P) (hue : P → Q) (q : Q) :=
  (∃ p, leaf p) ∧ ∀ p, leaf p → hue p = q

theorem leafAnchor (leaf : ClassOf P) (hue : P → Q) (p : P) (hp : leaf p)
    (alike : ∀ x y, leaf x → leaf y → hue x = hue y) :
    Describes (hueOf leaf hue) (hue p) ∧
    (∀ x, hueOf (fun y => hue y = hue x) hue (hue x)) := by
  exact ⟨⟨⟨⟨p,hp⟩,fun x hx => alike x p hx hp⟩,fun _ h => (h.2 p hp).symm⟩,
    fun x => ⟨⟨x,rfl⟩,fun _ e => e⟩⟩

/-! §135。先筛选候选来源，再补空位。保留缺值，两个缺值不算匹配样本。
“足够大”和相似度判据由解释者给定。 -/
def donor (large : ClassOf (ClassOf P)) (similar : Rel Q)
    (data source : P → Option Q) :=
  ∃ k, large k ∧ (∀ x, k x → ∃ a b, data x = some a ∧ source x = some b ∧ similar a b) ∧
    ∃ y b, ¬ k y ∧ data y = none ∧ source y = some b

def overlapAgreement (data a b : P → Option Q) :=
  ∀ x i j, data x = none → a x = some i → b x = some j → i = j

theorem orderOfAnalogy (data a b : P → Option Q) :
    completeByAnalogy (completeByAnalogy data a) b =
      completeByAnalogy (completeByAnalogy data b) a ↔ overlapAgreement data a b := by
  constructor
  · intro h x i j hole ai bj
    have e := congrFun h x
    simpa [completeByAnalogy,hole,ai,bj] using e
  · intro h
    funext x
    cases e : data x with
    | some q => simp [completeByAnalogy,e]
    | none =>
      cases u : a x <;> cases v : b x <;> simp [completeByAnalogy,e,u,v]
      exact h x _ _ e u v

/-- 匹配段可任意长。两份记录在起初 n 点完全吻合，下一点相反。 -/
def partialRow (n t : Nat) : Option Bool := if t < n then some false else none
def sampleRow (n : Nat) (b : Bool) (t : Nat) := if t < n then some false else some b

theorem rivalDonors (n : Nat) (enough : 0 < n) :
    let d := partialRow n
    let a := sampleRow n false
    let b := sampleRow n true
    (∀ i, donor (fun k => k 0 ∧ ∀ x, x < n → k x) Eq d (sampleRow n i)) ∧
    completeByAnalogy (completeByAnalogy d a) b ≠
      completeByAnalogy (completeByAnalogy d b) a := by
  intro d a b
  constructor
  · intro i
    refine ⟨fun x => x < n,⟨enough,fun _ e => e⟩,?_,n,i,Nat.lt_irrefl _,?_,?_⟩
    · intro x e
      exact ⟨false,false,by simp [d,partialRow,e],by simp [sampleRow,e],rfl⟩
    · simp [d,partialRow]
    · simp [sampleRow]
  · intro h
    have bad := (orderOfAnalogy d a b).mp h n false true
      (by simp [d,partialRow]) (by simp [a,sampleRow]) (by simp [b,sampleRow])
    exact Bool.false_ne_true bad

/-- 时间方向与空间方向共用补足规则。换坐标既搬运比较区域，也搬运缺口。
这是对两坐标相同类型的特例；区域大小须随坐标交换搬运。 -/
def turn (f : T × T → Option Q) := fun p : T × T => f (p.2,p.1)

theorem swappedAnalogy (large : ClassOf (ClassOf (T × T))) (similar : Rel Q)
    (data source : T × T → Option Q) :
    let large' := fun k : ClassOf (T × T) => large (fun p => k (p.2,p.1))
    (donor large similar data source ↔ donor large' similar (turn data) (turn source)) ∧
    turn (completeByAnalogy data source) = completeByAnalogy (turn data) (turn source) := by
  intro large'
  refine ⟨⟨?_,?_⟩,rfl⟩
  · rintro ⟨k,all,agree,⟨⟨x,y⟩,b,out,h,e⟩⟩
    exact ⟨fun p => k (p.2,p.1),all,fun p => agree (p.2,p.1),(y,x),b,out,h,e⟩
  · rintro ⟨k,all,agree,⟨⟨x,y⟩,b,out,h,e⟩⟩
    exact ⟨fun p => k (p.2,p.1),all,fun p => agree (p.2,p.1),(y,x),b,out,h,e⟩

/-- 只填缺口的程序任意次迭代仍不能改正一个旧值。§126 第 12 条
允许订正，故须另有一种操作。下一步的来源可以依赖当前已有赋值。 -/
def stages (choose : (P → Option Q) → P → Option Q) (initial : P → Option Q) :
    Nat → P → Option Q
  | 0 => initial
  | n+1 =>
    let current := stages choose initial n
    completeByAnalogy current (choose current)

theorem neverRevises (choose : (P → Option Q) → P → Option Q)
    (data : P → Option Q) (p : P) (q : Q) (h : data p = some q) (n : Nat) :
    stages choose data n p = some q := by
  induction n with
  | zero => exact h
  | succ n ih => exact (completionPreserves _ _).1 p q ih

end PhilosophyLean.AufbauSpace

namespace PhilosophyLean.AufbauSpace

open PhilosophyLean.Aufbau

variable {A B C E I P Q S T : Type}

/-! §136，书页 180–182。把数值状态看作 A，位置看作 S，时间看作 T。
全世界历程由一截面决定是经验断定。唯一延拓与存在取延拓的函数等价，
后者可以使用选择，不能因此称之为可计算的物理定律。 -/
def sectionAt (t : T) (w : T × S → A) := fun s => w (t,s)

def determined (allowed : ClassOf (T × S → A)) (t : T) :=
  ∀ u v, allowed u → allowed v → sectionAt t u = sectionAt t v → u = v

open Classical in
theorem extensionFromSlice (allowed : ClassOf (T × S → A)) (t : T) :
    determined allowed t ↔
    ∃ extend : (S → A) → T × S → A, ∀ w, allowed w → extend (sectionAt t w) = w := by
  constructor
  · intro law
    let base := fun (f : S → A) (w : T × S → A) => allowed w ∧ sectionAt t w = f
    let recover := fun f =>
      if h : ∃ w, base f w then Classical.choose h else fun p : T × S => f p.2
    refine ⟨recover,?_⟩
    intro w hw
    have witness : ∃ v, base (sectionAt t w) v := ⟨w,hw,rfl⟩
    simp only [recover,dif_pos witness]
    have k := Classical.choose_spec witness
    exact law _ w k.1 hw k.2
  · rintro ⟨ext,h⟩ u v hu hv e
    exact (h _ hu).symm.trans ((congrArg ext e).trans (h _ hv))

def recoded (allowed : ClassOf (T × S → A)) (code : A → B) :=
  fun v => ∃ w, allowed w ∧ v = fun p => code (w p)

theorem independentOfCode (allowed : ClassOf (T × S → A)) (code : A → B)
    (faithful : ∀ x y, code x = code y → x = y) (t : T) :
    determined allowed t ↔ determined (recoded allowed code) t := by
  constructor
  · rintro law _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩ e
    have eq := law u v hu hv (funext fun s => faithful _ _ (congrFun e s))
    rw [eq]
  · intro law u v hu hv e
    have h := law _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
      (funext fun s => congrArg code (congrFun e s))
    exact funext fun p => faithful _ _ (congrFun h p)

/-- 对于每个点及邻域给出的数值结构，直接有相应的性质，或可无矛盾地补入它。
这里只用一个性质通道，点的对应由 link 给定，不假设保距。 -/
def admissible (record : Option Q) (q : Q) := record = none ∨ record = some q

theorem physicalReadout (link : P → S) (back : S → P) (left : ∀ p, back (link p) = p)
    (right : ∀ s, link (back s) = s) (pattern : P → A) (read : A → Q)
    (data : S → Option Q) (ok : ∀ p, admissible (data (link p)) (read (pattern p))) :
    Describes (fun f : S → Q => ∀ p, f (link p) = read (pattern p))
      (fun s => read (pattern (back s))) ∧
    (∀ s q, data s = some q → read (pattern (back s)) = q) ∧
    (∀ s, completeByAnalogy data (fun x => some (read (pattern (back x)))) s =
      some (read (pattern (back s)))) := by
  have valid : ∀ s, admissible (data s) (read (pattern (back s))) := by
    intro s
    have h := ok (back s)
    rwa [right] at h
  refine ⟨⟨fun p => by simp only [left],?_⟩,?_,?_⟩
  · intro f h
    funext s
    exact (congrArg f (right s)).symm.trans (h (back s))
  · intro s q e
    rcases valid s with no|yes
    · rw [no] at e
      contradiction
    · exact Option.some.inj (yes.symm.trans e)
  · intro s
    rcases valid s with no|yes
    · simp [completeByAnalogy,no]
    · exact (completionPreserves _ _).1 _ _ yes

open Classical in
/-- “同一性质只定出结构的一类”。若要从当前性质单值预测下一性质，
物理演化必须把同一读数的结构送到同一读数。两层之间的对应本身还不够。 -/
theorem lawOnQualities (step : A → A) (read : A → Q) :
    (∃ law : Q → Q, ∀ a, law (read a) = read (step a)) ↔
    ∀ a b, read a = read b → read (step a) = read (step b) := by
  constructor
  · rintro ⟨law,h⟩ a b e
    exact (h a).symm.trans ((congrArg law e).trans (h b))
  · intro h
    refine ⟨fun q => if u : ∃ a, read a = q then read (step (Classical.choose u)) else q,?_⟩
    intro a
    have u : ∃ b, read b = read a := ⟨a,rfl⟩
    simp only [dif_pos u]
    exact h _ a (Classical.choose_spec u)

def parity (a : Nat) := a % 2

theorem twoDynamics :
    parity 0 = parity 2 ∧
    (¬ ∃ law : Nat → Nat, ∀ a, law (parity a) = parity (a / 2)) ∧
    (∃ law : Nat → Nat, ∀ a, law (parity a) = parity (a + 1)) := by
  refine ⟨rfl,?_,?_⟩
  · intro h
    have e := (lawOnQualities (fun a => a / 2) parity).mp h 0 2 rfl
    exact (by decide : (0 : Nat) ≠ 1) e
  · apply (lawOnQualities (fun a => a + 1) parity).mpr
    intro a b h
    unfold parity at *
    omega

/-- 在第一种演化中，任意相邻的一双二值读数都可实现。
这是对一步规律的检验，未排除更复杂的关系。 -/
theorem anyPair (a b : Fin 2) :
    ∃ n : Nat, parity n = a.val ∧ parity (n / 2) = b.val := by
  refine ⟨2*b.val + a.val,?_⟩
  unfold parity
  omega

/-! §§137–138，书页 182–184。只模拟分类尺度与关联次数。
是否为有机体先给经验分类。自身作为身体在有机体类内也须另给见证。 -/
def others (organic : ClassOf P) (me : P) (deviation : P → Nat) (tolerance : Nat) :=
  fun p => organic p ∧ p ≠ me ∧ deviation p ≤ tolerance

theorem rangeOfOtherBodies (organic : ClassOf P) (me : P) (deviation : P → Nat)
    (a b : Nat) (le : a ≤ b) :
    Included (others organic me deviation a) (others organic me deviation b) ∧
    ((∃ p, others organic me deviation b p ∧ ¬ others organic me deviation a p) ↔
    ∃ p, organic p ∧ p ≠ me ∧ a < deviation p ∧ deviation p ≤ b) := by
  refine ⟨fun _ h => ⟨h.1,h.2.1,Nat.le_trans h.2.2 le⟩,⟨?_,?_⟩⟩
  · rintro ⟨p,⟨u,v,e⟩,k⟩
    exact ⟨p,u,v,Nat.lt_of_not_ge (fun h => k ⟨u,v,h⟩),e⟩
  · rintro ⟨p,u,v,h,e⟩
    exact ⟨p,⟨u,v,e⟩,fun k => Nat.not_lt.mpr k.2.2 h⟩

/-- 把“常常同时”操作化为在可见动作出现的次数中严格过半。
这是解释者选定的方向和门槛。下文将以此检验 §140 归属的单值性。 -/
def expression (times : List T) (gest : A → T → Bool) (mental : B → T → Bool)
    (a : A) (b : B) :=
  countWhen (gest a) times < 2 * countWhen (fun t => gest a t && mental b t) times

theorem disjointCounts (g p q : T → Bool) (disjoint : ∀ t, p t = true → q t = true → False)
    (ts : List T) :
    countWhen (fun t => g t && p t) ts + countWhen (fun t => g t && q t) ts ≤
      countWhen g ts := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    unfold countWhen at *
    cases h : g t <;> cases i : p t <;> cases j : q t <;>
      try exact False.elim (disjoint t i j)
    all_goals simp [List.filter,h,i,j] <;> omega

theorem exclusiveExpression (times : List T) (gest : A → T → Bool) (mental : B → T → Bool)
    (separate : ∀ b c t, mental b t = true → mental c t = true → b = c) :
    SingleValued (expression times gest mental) := by
  intro a b c h k
  apply Classical.byContradiction
  intro n
  have bound := disjointCounts (gest a) (mental b) (mental c)
    (fun t u v => n (separate b c t u v)) times
  unfold expression at h k
  omega

def overlapReading (b : Bool) (t : Fin 3) : Bool :=
  if b then decide (t.val > 0) else decide (t.val < 2)

theorem coExpression :
    let ex := expression [0,1,2] (fun (_ : Unit) (_ : Fin 3) => true) overlapReading
    ex () false ∧ ex () true ∧
    overlapReading false 0 ≠ overlapReading true 0 ∧ ¬ SingleValued ex := by
  intro ex
  have a : ex () false := by dsimp [ex]; unfold expression countWhen; decide
  have b : ex () true := by dsimp [ex]; unfold expression countWhen; decide
  exact ⟨a,b,by decide,fun h => Bool.false_ne_true (h _ _ _ a b)⟩

end PhilosophyLean.AufbauSpace

namespace PhilosophyLean.AufbauOthers

open PhilosophyLean.Aufbau PhilosophyLean.AufbauSpace PhilosophyLean.AufbauObjects

variable {A B E P Q T : Type}

/-! IV C §§139–140，书页 185–188。一次证据经身体上的动作、言语或生理过程
引出第一项归属。后续条件可给出同时或先后出现的成分，也容许补入无意识成分。
每一步仍指向同一身体。这里追踪归属的来源，不断言补出的心理事件真实发生。 -/
inductive Ascribed (sign : P → A → Prop) (decipher : A → T × Q → Prop)
    (rule : Rel (T × Q)) : P → T × Q → Prop where
  | first {p z} : Attributed sign decipher p z → Ascribed sign decipher rule p z
  | next {p z w} : Ascribed sign decipher rule p z → rule z w → Ascribed sign decipher rule p w

theorem embodied {sign : P → A → Prop} {decipher : A → T × Q → Prop}
    {rule : Rel (T × Q)} (other : ClassOf P) (known : ClassOf Q)
    (bearer : ∀ p a, sign p a → other p)
    (source : ∀ a z, decipher a z → known z.2)
    (learned : ∀ z w, rule z w → known w.2) {p z} (h : Ascribed sign decipher rule p z) :
    other p ∧ known z.2 ∧ ∃ a w, sign p a ∧ decipher a w ∧ (w = z ∨ Chain rule w z) := by
  induction h with
  | @first z start =>
    obtain ⟨a,u,v⟩ := start
    exact ⟨bearer p a u,source a z v,a,z,u,v,Or.inl rfl⟩
  | next _ k ih =>
    obtain ⟨body,_,a,w,u,v,e|path⟩ := ih
    · subst w
      exact ⟨body,learned _ _ k,a,_,u,v,Or.inr (.one k)⟩
    · exact ⟨body,learned _ _ k,a,w,u,v,Or.inr (.join path (.one k))⟩

theorem fromExpressions (gesture : P → A → Prop) (one : SingleValued gesture)
    (ts : List T) (visible : A → T → Bool) (psyche : B → T → Bool)
    (apart : ∀ b c t, psyche b t = true → psyche c t = true → b = c) :
    SingleValued (Attributed gesture (expression ts visible psyche)) :=
  uniqueAttribution one (exclusiveExpression ts visible psyche apart)

/-! §§141–142。词的候选可包括事物、过程、性质及更高层的对象。
固定候选后才在它们之间比较分数。例示权重和反馈幅度均为补设。 -/
def evidence (w : A → B → Nat) (x : B) (obs : List A) := obs.foldr (fun a n => w a x + n) 0

theorem repeatedCue (w : A → B → Nat) (a : A) (xs : List A) (x y : B)
    (h : evidence w y xs ≤ evidence w x xs) (k : w a y < w a x) :
    evidence w y (a :: xs) < evidence w x (a :: xs) := by
  change w a y + evidence w y xs < w a x + evidence w x xs
  exact Nat.add_lt_add_of_lt_of_le k h

/-- 成立、未知、不成立但前后项都在所需关系域、仅一项在、
仅类别适当、其余。次序来自原文，具体倍率没有指定。 -/
inductive Context where
  | holds | unknown | both | one | kind | rest

def weight : Context → Nat
  | .holds => 64
  | .unknown => 32
  | .both => 16
  | .one => 8
  | .kind => 4
  | .rest => 1

def total (subject verb object : A → Nat) (setting : A → Context) (x : A) :=
  reportScore subject verb object x * weight (setting x)

def wordA (x : Bool) : Nat := if x then 2 else 1
def wordB (x : Bool) : Nat := if x then 1 else 2
def supported (x : Bool) : Context := if x then .holds else .unknown

theorem fourthFactor :
    let three := reportScore wordA (fun _ => 3) wordB
    let four := total wordA (fun _ => 3) wordB supported
    Best three false ∧ Best three true ∧
    Describes (Best four) true ∧ four true - four false = 192 ∧
    (∀ x, Best (total wordA (fun _ => 3) wordB (fun _ => .unknown)) x) := by
  intro three four
  dsimp [three,four,Describes,Best]
  decide

def feedback (initial score : Bool → Nat) (x : Bool) :=
  initial x + (score x - score (!x))

theorem newWordOrder :
    let sentence := total wordA (fun _ => 3) wordB supported
    let revised := feedback wordB sentence
    wordB true < wordB false ∧ revised false < revised true ∧
    (∀ x, feedback wordB (reportScore wordA (fun _ => 3) wordB) x = wordB x) := by
  dsimp [feedback]
  decide

/-! §143。给定表达的可用物理描述，只要求在实际出现的描述上有函数。
以子类型处理缺席描述，无须给出识别过程的时间步骤。 -/
def recorded (sign : E → A) := {x // ∃ e, sign e = x}

def occurrence (sign : E → A) (e : E) : recorded sign := ⟨sign e,e,rfl⟩

theorem functionalDependence (sign : E → A) (content : E → B) :
    (∃ f : recorded sign → B, ∀ e, f (occurrence sign e) = content e) ↔
      ∀ x y, sign x = sign y → content x = content y := by
  constructor
  · rintro ⟨f,h⟩ x y eq
    exact (h x).symm.trans ((congrArg f (Subtype.eq eq : occurrence sign x = occurrence sign y)).trans (h y))
  · intro h
    exact ⟨fun x => content (Classical.choose x.property),fun e =>
      h _ _ (Classical.choose_spec (occurrence sign e).property)⟩

/-- 同一个词的三个局部权重固定。改变其余背景即可改变最优解释，
因此 §143 的函数论断需要明确输入包含哪些情境。 -/
theorem needsContext :
    let score := fun i : Bool =>
      total wordA (fun _ => 3) wordB (fun x => if i = x then .holds else .unknown)
    (∀ i, Describes (Best (score i)) i) ∧
    (¬ ∃ f : recorded (fun _ : Bool => ()) → Bool,
      ∀ e, f (occurrence (fun _ => ()) e) = e) := by
  intro score
  constructor
  · dsimp [score,Describes,Best]
    decide
  · intro h
    exact Bool.false_ne_true ((functionalDependence (fun _ : Bool => ()) id).mp h false true rfl)

/-- §144。采用一项报告可以增添所报事实的记录，也可增添关于谁知道什么的记录。
去掉报告者指标会丢失第二项。选择哪些报告可信在进入此处前已给定。 -/
def conveyed (trusted : E → Prop) (say : E → Q) (q : Q) := ∃ e, trusted e ∧ say e = q

def credited (trusted : E → Prop) (speaker : E → P) (say : E → Q) (p : P) (q : Q) :=
  ∃ e, trusted e ∧ speaker e = p ∧ say e = q

theorem speakerLost (trusted : E → Prop) (speaker : E → P) (say : E → Q) (q : Q) :
    (conveyed trusted say q ↔ ∃ p, credited trusted speaker say p q) ∧
    (∃ t u : Bool → Prop, conveyed t (fun _ => ()) = conveyed u (fun _ => ()) ∧
      credited t id (fun _ => ()) ≠ credited u id (fun _ => ())) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨e,h,k⟩
    exact ⟨_,e,h,rfl,k⟩
  · rintro ⟨_,e,h,_,k⟩
    exact ⟨e,h,k⟩
  · refine ⟨fun x => x = false,fun x => x = true,?_,?_⟩
    · funext x
      cases x
      exact propext ⟨fun _ => ⟨true,rfl,rfl⟩,fun _ => ⟨false,rfl,rfl⟩⟩
    · intro eq
      have bad := Eq.mp (congrFun (congrFun eq false) ()) ⟨false,rfl,rfl,rfl⟩
      obtain ⟨z,h,k,_⟩ := bad
      exact Bool.false_ne_true ((Eq.symm k : false = z).trans h)

end PhilosophyLean.AufbauOthers

namespace PhilosophyLean.AufbauOthers

open PhilosophyLean.Aufbau PhilosophyLean.AufbauObjects PhilosophyLean.AufbauSpace
open PhilosophyLean.Carnap

variable {A B C E F I P Q : Type}

/-! §§145–147。为 M 构造的关系 ErM 仍须来自本系统。取“同一身体上的
两组重建成分有指定的先后和相似性”为一个示范性定义，不称之为原文的 ErM 公式。 -/
def branchEr (attributed : F → Q → Prop) (prior : Rel F) (akin : Rel Q) : Rel F :=
  fun x y => prior x y ∧ ∃ a b, attributed x a ∧ attributed y b ∧ akin a b

theorem indexedSenses (mode : Threshold) (c : Census F) (attributed : F → Q → Prop)
    (prior : Rel F) (akin : Rel Q) :
    senseFamily mode c (branchEr attributed prior akin) =
      components (rawEdge mode c (fun x y => prior x y ∧
        ∃ a b, attributed x a ∧ attributed y b ∧ akin a b)) ∧
    (∀ x y, Chain (branchEr attributed prior akin) x y → Chain prior x y) := by
  refine ⟨eliminateSenses _ _ _,?_⟩
  intro x y h
  induction h with
  | one e => exact .one e.1
  | join _ _ h k => exact .join h k

/-- 相同的角色不推出同一个人。以有参照者和所谈者两项的有序对，
分开“在 M 的分支里作我身”和“在 M 的分支里对应我身”。 -/
def own (x : P × P) := x.1 = x.2
def counterpart (m : P) (x : P × P) := (m,x.2)

theorem twoIndices (i m n : P) (diff : i ≠ m) (ni : n ≠ i) (nm : n ≠ m) :
    own (i,i) ∧ own (m,m) ∧ ¬ own (counterpart m (i,i)) ∧
    ¬ own (i,m) ∧ counterpart m (i,m) = (m,m) ∧
    ¬ own (i,n) ∧ ¬ own (counterpart m (i,n)) ∧
    (∀ colour : P → Q, colour (counterpart m (i,i)).2 = colour i) :=
  ⟨rfl,rfl,Ne.symm diff,diff,rfl,Ne.symm ni,Ne.symm nm,fun _ => rfl⟩

/-- 两份已有记录相容，才可同时保全原值。这一步只填一方所缺的地方，
未处理冲突时删哪一项的标准。 -/
def keeps (u v : P → Option Q) := ∀ x q, u x = some q → v x = some q

theorem sharedRecord (a b : P → Option Q) :
    (∃ c, keeps a c ∧ keeps b c) ↔ completeByAnalogy a b = completeByAnalogy b a := by
  constructor
  · rintro ⟨c,h,k⟩
    let empty := fun _ : P => (none : Option Q)
    have ok : overlapAgreement empty a b :=
      fun x _ _ _ u v => Option.some.inj ((h x _ u).symm.trans (k x _ v))
    have ha : completeByAnalogy empty a = a := rfl
    have hb : completeByAnalogy empty b = b := rfl
    simpa only [ha,hb] using (orderOfAnalogy empty a b).mpr ok
  · intro eq
    refine ⟨_,(completionPreserves a b).1,?_⟩
    rw [eq]
    exact (completionPreserves b a).1

/-- §147 末。把一个可继续构造的系统嵌在原系统中。每个已给对象
都可在某一稍后阶段取得对应者，却没有任何有限阶段已经全部配齐。 -/
theorem openSubsystem :
    (¬ ∃ x : Nat, x+1 = 0) ∧
    (∀ n : Nat, ∃ stage, n < stage ∧ n+1 < stage) ∧
    (∀ stage : Nat, 0 < stage → ∃ n, n < stage ∧ ¬ n+1 < stage) ∧
    (∀ x y : Nat, x+1 = y+1 → x = y) := by
  exact ⟨by omega,fun n => ⟨n+2,by omega,by omega⟩,
    fun t h => ⟨t-1,by omega,by omega⟩,fun _ _ h => Nat.succ.inj h⟩

/-! §§148–149。假定补足和冲突处理已完成。在共同参照系上协调各个双射。
I 标明系统，A 是其中的局部编号。保关系和反映关系沿用前面的 across。 -/
variable {base : Rel B} {localRel : I → Rel A}

def align (charts : ∀ i, RelationIso base (localRel i)) : Rel (I × A) :=
  fun p q => (charts p.1).backward p.2 = (charts q.1).backward q.2

theorem oneInEach (charts : ∀ i, RelationIso base (localRel i)) (p : I × A) (j : I) :
    Describes (fun y => align charts p (j,y))
      ((across (charts p.1) (charts j)).forward p.2) := by
  refine ⟨((charts j).leftInverse _).symm,?_⟩
  intro y e
  change (charts p.1).backward p.2 = (charts j).backward y at e
  change y = (charts j).forward ((charts p.1).backward p.2)
  rw [e,(charts j).rightInverse]

theorem throughThird (charts : ∀ i, RelationIso base (localRel i)) (i j k : I) (x : A) :
    (across (charts j) (charts k)).forward ((across (charts i) (charts j)).forward x) =
      (across (charts i) (charts k)).forward x := by
  simp only [across,(charts j).leftInverse]

theorem intersubjectiveClass (charts : ∀ i, RelationIso base (localRel i)) (p q : I × A) :
    Circle (align charts) (align charts p) ∧
    (align charts p q ↔ align charts p = align charts q) := by
  refine ⟨⟨fun _ _ h k => Eq.trans (Eq.symm h) k,fun _ h => Eq.symm (h p rfl)⟩,⟨?_,?_⟩⟩
  · intro e
    funext x
    unfold align at *
    rw [e]
  · intro e
    rw [e]
    rfl

theorem classPredicate (charts : ∀ i, RelationIso base (localRel i)) (f : ClassOf (I × A)) :
    (∀ p q, align charts p q → (f p ↔ f q)) ↔
    ∃ F : ClassOf (ClassOf (I × A)), ∀ p, f p ↔ F (align charts p) := by
  constructor
  · intro h
    exact ⟨fun k => ∀ q, k q → f q,
      fun p => ⟨fun u q e => (h p q e).mp u,fun u => u p rfl⟩⟩
  · rintro ⟨F,u⟩ p q e
    rw [u p,u q,(intersubjectiveClass charts p q).2.mp e]

/-- 固定陈述所属的主体，以其分支的代表项读回 f。
保留主体参数，才有理由把这个新谓词在各系统间搬运。 -/
def indexed (charts : ∀ i, RelationIso base (localRel i)) (f : ClassOf (I × A)) (i : I)
    (p : I × A) := f (i,(charts i).forward ((charts p.1).backward p.2))

theorem observerParameter (charts : ∀ i, RelationIso base (localRel i))
    (f : ClassOf (I × A)) (i : I) :
    (∀ x, indexed charts f i (i,x) ↔ f (i,x)) ∧
    ∃ F : ClassOf (ClassOf (I × A)), ∀ p, indexed charts f i p ↔ F (align charts p) := by
  refine ⟨?_,(classPredicate _ _).mp ?_⟩
  · intro x
    simp only [indexed,(charts i).rightInverse]
  · intro p q e
    unfold indexed
    unfold align at e
    rw [e]

end PhilosophyLean.AufbauOthers

namespace PhilosophyLean.AufbauOthers

open PhilosophyLean.Aufbau PhilosophyLean.AufbauBasis PhilosophyLean.AufbauObjects
open PhilosophyLean.Carnap

variable {A B E I P Q W : Type}

/-! §§150–152，书页 200–204。习俗例中的意愿倾向以群体、时段和情境为限。
用全部适合情境检验倾向是一种强读法，实际遇到的情境可能只占其中一部分。 -/
def inclination (people : ClassOf P) (situation : ClassOf I) (will : P → I → Prop) :=
  ∀ p i, people p → situation i → will p i

theorem occasions (people : ClassOf P) (situation : ClassOf I) :
    (∀ will : P → I → Prop, inclination people situation will ↔
      GreetingCustom people (fun _ => True) (fun p => ∀ i, situation i → will p i)) ∧
    (∀ (a b : I) (p : P), people p → situation b → a ≠ b →
      ∃ will : P → I → Prop, (∀ x, will x a) ∧ ¬ inclination people situation will) := by
  refine ⟨fun _ => ⟨fun h p hp _ i hi => h p i hp hi,fun h p i hp hi => h p hp trivial i hi⟩,?_⟩
  intro a b p hp hb ne
  exact ⟨fun _ i => a = i,fun _ => rfl,fun h => ne (h p b hp hb)⟩

def inLine (i j : Fin 3) := i.val + 1 = j.val
def directed (i j : Fin 3) := i = 0 ∧ j ≠ 0

/-- §151。同一名册，一组有连续两步，另一组没有。重命名也不能相合。 -/
theorem organisation :
    (∀ i, Field inLine i ∧ Field directed i) ∧
    ¬ Nonempty (RelationIso inLine directed) := by
  constructor
  · have h : ∀ i, (inLine i 1 ∨ inLine 1 i ∨ inLine 0 i) ∧
        (directed 0 i ∨ directed i 1) := by unfold inLine directed; decide
    intro i
    constructor
    · rcases (h i).1 with e|e|e
      · exact ⟨1,Or.inl e⟩
      · exact ⟨1,Or.inr e⟩
      · exact ⟨0,Or.inr e⟩
    · rcases (h i).2 with e|e
      · exact ⟨0,Or.inr e⟩
      · exact ⟨1,Or.inl e⟩
  · rintro ⟨f⟩
    have a := (f.edge_iff 0 1).mp rfl
    have b := (f.edge_iff 1 2).mp rfl
    exact a.2 b.1

/-- §152。价值体验的构造决定可回译的陈述。附加一个独立变化的实在论
断言后，沿同一途径已不能一并决定。 -/
theorem valueAndExistence {v : Vocabulary W A} {experience : Vocabulary W B}
    {base : Vocabulary W I} (branch : Constitution v experience)
    (prior : Constitution experience base) (w : W) :
    ReducibleTo v base ∧ ¬ ReducibleTo (fun z : W × Bool => fun _ : Unit => z.2)
      (fun z => experience z.1) :=
  ⟨yieldsReduction (valueBranch branch prior),suspendLabel experience w⟩

/-! §§153–155。给关系作任意换名。用单个非对称对的端点互换产生一个
与原关系不同而同构的关系。这里的“保同构”是待检验的附加条件。 -/
def invariant (test : ClassOf (Rel E)) :=
  ∀ u v, RelationIso u v → test u → test v

theorem exchanged [DecidableEq E] (r : Rel E) (x y : E) (f : r x y) (b : ¬ r y x) :
    ∃ s, r ≠ s ∧ Nonempty (RelationIso r s) := by
  have ne : x ≠ y := by
    rintro rfl
    exact b f
  let swap := fun i : E => if i = x then y else if i = y then x else i
  have sx : swap x = y := by simp [swap]
  have sy : swap y = x := by simp [swap,Ne.symm ne]
  have twice : ∀ i, swap (swap i) = i := by
    intro i
    by_cases h : i = x
    · rw [h,sx,sy]
    by_cases k : i = y
    · rw [k,sy,sx]
    have e : swap i = i := by simp [swap,h,k]
    rw [e,e]
  let s := fun a c => r (swap a) (swap c)
  refine ⟨s,?_,⟨⟨swap,swap,twice,twice,?_⟩⟩⟩
  · intro eq
    have u : s x y := Eq.mp (congrFun (congrFun eq x) y) f
    change r (swap x) (swap y) at u
    rw [sx,sy] at u
    exact b u
  · intro a c
    simp only [s,twice]

theorem highLaws [DecidableEq E] (r : Rel E) (x y : E) (f : r x y) (b : ¬ r y x)
    (fund : ClassOf (Rel E)) (law : I → ClassOf (Rel E)) (natural : invariant fund)
    (formal : ∀ i, invariant (law i)) :
    ¬ Describes (fun u => fund u ∧ ∀ i, law i u) r := by
  obtain ⟨s,ne,⟨iso⟩⟩ := exchanged r x y f b
  rintro ⟨⟨good,ok⟩,u⟩
  exact ne (u s ⟨natural _ _ iso good,fun i => formal i _ _ iso (ok i)⟩).symm

/-- 就 §66 已写出的含量词片段，将所有赋值上成立当作结构检验。
把新赋值拉回原编号即可，不需假定每条公式碰巧同真。 -/
theorem quantifiedTest (p : Statement) :
    invariant (fun r : Rel E => ∀ w, interpret r w p) := by
  intro u v i h w
  have e : i.forward ∘ (i.backward ∘ w) = w := funext fun _ => i.rightInverse _
  have k := (structuralValidity i p (i.backward ∘ w)).mp (h _)
  rwa [e] at k

/-- §155 的具体试验不需假定任意换名不变。§119 式（5）以 Ae 为入口，
反向之后维数判据、位置和颜色取法全部不变。若两向都获准则选不出 Er。 -/
theorem reversalOfL6 (mode : Threshold) (c : Census E) (r : Rel E)
    (five : DzFive (ClassOf E)) (dim : Homogeneous (ClassOf E))
    (fund : ClassOf (Rel E)) (back : fund (converse r))
    (asym : ∃ x y, r x y ∧ ¬ r y x) :
    ¬ Describes (fun u => fund u ∧ expressionFive mode c u five dim) r := by
  rintro ⟨⟨_,holds⟩,one⟩
  have eq := one (converse r) ⟨back,(reversedVisualTest mode c r five dim).2.mp holds⟩
  obtain ⟨x,y,h,k⟩ := asym
  exact k (Eq.mpr (congrFun (congrFun eq x) y) h)

/-- 主张每一项关于真实关系的断言都容许以存在量词方式消去该关系，
恰好要求合资格者存在且唯一。若只问某句，条件可减弱。 -/
theorem scopeOfElimination (r : Rel E) (fund law : ClassOf (Rel E)) :
    (∀ statement : ClassOf (Rel E), statement r ↔
      ∃ u, fund u ∧ law u ∧ statement u) ↔
    Describes (fun u => fund u ∧ law u) r := by
  constructor
  · intro h
    obtain ⟨u,a,b,rfl⟩ := (h (fun v => r = v)).mp rfl
    exact ⟨⟨a,b⟩,fun v hv => (h (fun t => v = t)).mpr ⟨v,hv.1,hv.2,rfl⟩⟩
  · exact fun h statement => eliminateEr fund law statement h

theorem oneQuestion (r : Rel E) (eligible answer : ClassOf (Rel E)) (ok : eligible r) :
    ((answer r ↔ ∃ u, eligible u ∧ answer u) ∧
      (¬ answer r ↔ ∃ u, eligible u ∧ ¬ answer u)) ↔
     ∀ u, eligible u → (answer u ↔ answer r) := by
  constructor
  · rintro ⟨yes,no⟩ u good
    refine ⟨fun h => yes.mpr ⟨u,good,h⟩,?_⟩
    intro h
    exact Classical.byContradiction (fun n => no.mpr ⟨u,good,n⟩ h)
  · intro h
    exact ⟨⟨fun a => ⟨r,ok,a⟩,fun ⟨u,k,a⟩ => (h u k).mp a⟩,
      ⟨fun a => ⟨r,ok,a⟩,fun ⟨u,k,n⟩ a => n ((h u k).mpr a)⟩⟩

/-- §156 第 6、9 条分开。一个二元关系的边表足以表达目标，
并不表示任意指定的那一张表都够。此处是量词区别的例子。 -/
theorem whichRelation :
    let aim : Vocabulary Bool Unit := fun w _ => w
    let one : Vocabulary Bool (Bool × Bool) := fun w p => w && (!p.1 && p.2)
    let fixed : Vocabulary Bool (Bool × Bool) := fun _ p => !p.1 && p.2
    ReducibleTo aim one ∧ ¬ ReducibleTo aim fixed := by
  intro aim one fixed
  constructor
  · exact yieldsReduction ⟨fun _ => .atom (false,true),by intro w _; cases w <;> rfl⟩
  · exact obstruction (u := false) (v := true) (fun _ => rfl) () Bool.false_ne_true

end PhilosophyLean.AufbauOthers

namespace PhilosophyLean.TractatusAnalysis

open PhilosophyLean.Wittgenstein PhilosophyLean.Tractatus
open PhilosophyLean.TractatusForm PhilosophyLean.TractatusOperations
open PhilosophyLean.TractatusElucidation

variable {W F K O S I A B : Type}

/-! 2.022–2.0272，德 PDF 97–98，英 29–30。
先把“有某一形式共同”读到最弱。即使任意两个世界有共同形式，也未必有
同一种形式贯穿全域。再试把形式理解成对全部可能结构的一份完整规定。
这时可以容许实际世界有不止一种写法，只要求它们在逐项判断上相合。 -/

theorem sharedInPairs :
    let has := fun w f : Fin 3 => w ≠ f
    (∀ w v, ∃ f, has w f ∧ has v f) ∧ ¬ ∃ f, ∀ w, has w f := by
  intro has
  constructor
  · intro w v
    by_cases z : w ≠ 0 ∧ v ≠ 0
    · exact ⟨0,z⟩
    by_cases o : w ≠ 1 ∧ v ≠ 1
    · exact ⟨1,o⟩
    exact ⟨2,by change w ≠ 2; omega,by change v ≠ 2; omega⟩
  · exact fun ⟨f,h⟩ => h f (by rfl)

-- f 可以是说明形式的记号。这里得出一张共同的表，不要求各处记号相同。
theorem oneCatalogue (has : W → F → Prop) (permits : F → A → Prop) (actual : W)
    (share : ∀ w, ∃ f, has actual f ∧ has w f)
    (full : ∀ f g, has actual f → has actual g → ∀ a, permits f a ↔ permits g a) :
    ∃ f, has actual f ∧ ∀ w, ∃ g, has w g ∧ ∀ a, permits f a ↔ permits g a := by
  obtain ⟨f,hf,_⟩ := share actual
  refine ⟨f,hf,?_⟩
  intro w
  obtain ⟨g,hg,h⟩ := share w
  exact ⟨g,h,full f g hf hg⟩

/-! 2.01、2.011、2.0141 回读 2.023 与 2.033。O 是各次比较可用的总索引，
不预设每个世界都有其中的每一项。二元模型只在全部可能的搭配中寻找一项，
并不要求这些搭配现实地成立。两条约束分别来自“事态由对象结合”和
“对象能为事态的成分”。这里还增设二元位置足以穷尽参与方式。 -/
def incident (r : O × O → Prop) (o : O) := ∃ p, r p ∧ (p.1 = o ∨ p.2 = o)

structure Field (O : Type) where
  present : O → Prop
  possible : O × O → Prop
  ends : ∀ p, possible p → present p.1 ∧ present p.2
  occurs : ∀ o, present o → incident possible o

theorem recoverDomain (d : Field O) (o : O) :
    d.present o ↔ incident d.possible o := by
  refine ⟨d.occurs o,?_⟩
  rintro ⟨p,h,e|e⟩
  · exact e ▸ (d.ends p h).1
  · exact e ▸ (d.ends p h).2

theorem domainTransfer {P : Type} (d : Field O) (e : Field P) (f : O → P)
    (onto : ∀ b, ∃ a, f a = b)
    (sets : ∀ x y, d.possible (x,y) ↔ e.possible (f x, f y))
    (o : O) : d.present o ↔ e.present (f o) := by
  rw [recoverDomain,recoverDomain]
  constructor
  · rintro ⟨⟨x,y⟩,h,u⟩
    exact ⟨(f x,f y),(sets x y).mp h,u.imp (congrArg f) (congrArg f)⟩
  · rintro ⟨⟨a,b⟩,h,u|u⟩
    · obtain ⟨y,rfl⟩ := onto b
      change a = f o at u
      subst a
      exact ⟨(o,y),(sets o y).mpr h,Or.inl rfl⟩
    · obtain ⟨x,rfl⟩ := onto a
      change b = f o at u
      subst b
      exact ⟨(x,o),(sets x o).mpr h,Or.inr rfl⟩

-- 以同一 O 作坐标并固定读法，是强于保留结构的解释条件。
theorem fixedDomain (d : W → Field O) (actual : W)
    (catalogue : ∀ w p, (d actual).possible p ↔ (d w).possible p)
    (u v : W) (o : O) : (d u).present o ↔ (d v).present o :=
  domainTransfer (d u) (d v) id (fun b => ⟨b,rfl⟩)
    (fun x y => (catalogue u (x,y)).symm.trans (catalogue v (x,y))) o

-- 把第一步取得的形式目录接回对象。目录可有不同写法，但每个列项都须
-- 说明哪个有序对可结合，且各世界按同一坐标读它。
theorem catalogueObjects (d : W → Field O) (has : W → F → Prop)
    (permits : F → O × O → Prop) (actual : W)
    (share : ∀ w, ∃ f, has actual f ∧ has w f)
    (describes : ∀ w f, has w f → ∀ p, permits f p ↔ (d w).possible p) :
    (∃ f, has actual f ∧ ∀ w p, permits f p ↔ (d w).possible p) ∧
    ∀ u v o, (d u).present o ↔ (d v).present o := by
  obtain ⟨f,hf,h⟩ := oneCatalogue has permits actual share
    (fun b c hb hc p => (describes _ _ hb p).trans (describes _ _ hc p).symm)
  have common (w p) : permits f p ↔ (d w).possible p := by
    obtain ⟨g,hg,same⟩ := h w
    exact (same p).trans (describes _ _ hg p)
  exact ⟨⟨f,hf,common⟩,fixedDomain d actual
    (fun w p => (common actual p).symm.trans (common w p))⟩

def taggedField (w : Bool) : Field (Bool × Bool) where
  present o := o.1 = w
  possible p := p = ((w,false),(w,true))
  ends p hp := by subst p; exact ⟨rfl,rfl⟩
  occurs o ho := by
    rcases o with ⟨a,b⟩
    change a = w at ho
    subst a
    refine ⟨_,rfl,?_⟩
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl

def changeTag (o : Bool × Bool) : Bool × Bool := (!o.1,o.2)

theorem shapeWithoutSharedObjects :
    (∀ o, changeTag (changeTag o) = o) ∧
    (∀ a b, (taggedField false).possible (a,b) ↔
      (taggedField true).possible (changeTag a, changeTag b)) ∧
    (∀ o, (taggedField false).present o ↔ (taggedField true).present (changeTag o)) ∧
    ¬ ∃ o, (taggedField false).present o ∧ (taggedField true).present o := by
  have back (o) : changeTag (changeTag o) = o := by simp [changeTag]
  have map (a b) : (taggedField false).possible (a,b) ↔
      (taggedField true).possible (changeTag a, changeTag b) := by
    constructor
    · intro h
      exact congrArg (fun p => (changeTag p.1, changeTag p.2))
        (show (a,b) = ((false,false),(false,true)) from h)
    · intro h
      have e := congrArg (fun p => (changeTag p.1, changeTag p.2))
        (show (changeTag a,changeTag b) = ((true,false),(true,true)) from h)
      change (changeTag (changeTag a),changeTag (changeTag b)) = _ at e
      rw [back,back] at e
      exact e
  exact ⟨back,map,domainTransfer _ _ changeTag (fun b => ⟨_,back b⟩) map,
    fun ⟨o,h,k⟩ => Bool.false_ne_true ((show o.1 = false from h).symm.trans k)⟩

theorem unusedObject :
    let occursIn := fun p : Bool × Bool => p = (false,false)
    let present := fun w x : Bool => x = false ∨ w = true
    (∀ w p, occursIn p → present w p.1 ∧ present w p.2) ∧
    (∀ o, present false o → incident occursIn o) ∧
    (present true true ∧ ¬ present false true) ∧ ¬ incident occursIn true := by
  intro occursIn present
  constructor
  · intro w p h
    change p = _ at h
    rw [h]
    exact ⟨Or.inl rfl,Or.inl rfl⟩
  refine ⟨?_,⟨Or.inr rfl,fun h => h.elim (Ne.symm Bool.false_ne_true) Bool.false_ne_true⟩,?_⟩
  · intro o h
    exact ⟨(false,false),rfl,Or.inl (h.elim Eq.symm (fun x => False.elim (Bool.false_ne_true x)))⟩
  · rintro ⟨p,h,e⟩
    change p = _ at h
    rw [h] at e
    exact e.elim Bool.false_ne_true Bool.false_ne_true

/-! 2.0231、2.024、2.0271。辨认固定者时增加两项检验条件。
第一，所论每个复合物都需要一种实际成立的特定配置。第二，构成配置可以落空。
第一项比“由成分组成”强，因为同一项也许可以由别的配置维持。 -/
theorem unchangingItem (l r : O → K → Prop)
    (existsAt : A → (O × O → Bool) → Prop) (complex : A → Prop)
    (requires : ∀ a, complex a → ∃ p, ∀ w, legal l r w → existsAt a w → w p = true)
    (a : A) (fixed : ∀ w, legal l r w → existsAt a w) : ¬ complex a := by
  intro ha
  obtain ⟨_,h⟩ := requires a ha
  have empty : legal l r (fun _ => false) := fun _ e => False.elim (Bool.false_ne_true e)
  exact Bool.false_ne_true (h _ empty (fixed _ empty))

-- 更弱的世界域无需包含空世界，只要每项都可以落空即可。
theorem separateFailure (world : W → Prop) (occurs : W → A → Prop)
    (mayFail : ∀ a, ∃ w, world w ∧ ¬ occurs w a)
    (existsAt : W → Prop) (fixed : ∀ w, world w → existsAt w) :
    ¬ ∃ a, ∀ w, world w → existsAt w → occurs w a := by
  rintro ⟨a,h⟩
  obtain ⟨w,ok,no⟩ := mayFail a
  exact no (h w ok (fixed w ok))

theorem alternativeConstructions :
    let component := fun w a : Bool => w = a
    (∀ a, ∃ w, ¬ component w a) ∧ (∀ w, ∃ a, component w a) ∧
    ¬ ∃ a, ∀ w, component w a := by
  intro component
  have fail (a) : ∃ w, ¬ component w a := ⟨!a,by cases a <;> decide⟩
  exact ⟨fail,fun w => ⟨w,rfl⟩,fun ⟨a,h⟩ =>
    let ⟨w,no⟩ := fail a; no (h w)⟩

-- 2.0231、2.0251。若物质性质对某项合规改变敏感，单给全部可能的结合方式
-- 还不能定出它的真假。反之，给定一条复合定义也可能产生不变的读数。
theorem variableConfiguration [DecidableEq O] (l r : O → K → Prop)
    (p : O × O) (hp : fits l r p) (w : O × O → Bool) (hw : legal l r w) :
    ∃ v, legal l r v ∧ (∀ q, q ≠ p → v q = w q) ∧
      v p ≠ w p ∧ (v p || !v p) = (w p || !w p) := by
  obtain ⟨v,hv,ne,rest⟩ := (canFlipExactly l r hw p).mp hp
  exact ⟨v,hv,rest,ne,by cases v p <;> cases w p <;> rfl⟩

/-! 2.04–2.063。一个没有发生的组合也得先是可能的事态，才在此记负事实。
只知道正事实，在没有固定可能域时不能作这项补足。 -/
def negativeFact (r : A → Prop) (w : A → Bool) (p : A) := r p ∧ w p = false

theorem negativeFromPositive (r s : A → Prop) (w v : A → Bool)
    (same : ∀ a, w a = true ↔ v a = true)
    (hw : ∀ a, w a = true → r a) (hv : ∀ a, v a = true → s a) :
    (∀ p, negativeFact r w p ↔ negativeFact s v p) ↔ ∀ p, r p ↔ s p := by
  constructor
  · intro equal p
    have e := factsDetermine same p
    cases t : w p with
    | true => exact ⟨fun _ => hv p ((same p).mp t),fun _ => hw p t⟩
    | false =>
      have u := equal p
      rw [negativeFact,negativeFact,← e,t] at u
      simpa using u
  · intro h p
    rw [negativeFact,negativeFact,h p,factsDetermine same p]

-- 2.061–2.062。对每一坐标可单独翻转，故另一个坐标已给定也不决定此项。
def independentSteps (ok : (A → Bool) → Prop) :=
  ∀ w, ok w → ∀ a, ∃ v, ok v ∧ v a ≠ w a ∧ ∀ b, b ≠ a → v b = w b

theorem anyTwo (ok : (A → Bool) → Prop) (start : ∃ w, ok w) (flip : independentSteps ok)
    (a b : A) (ne : a ≠ b) (i j : Bool) :
    ∃ w, ok w ∧ w a = i ∧ w b = j := by
  have set (w) (hw : ok w) (p : A) (n : Bool) :
      ∃ u, ok u ∧ u p = n ∧ ∀ q, q ≠ p → u q = w q := by
    by_cases e : w p = n
    · exact ⟨w,hw,e,fun _ _ => rfl⟩
    obtain ⟨u,h,k,g⟩ := flip w hw p
    exact ⟨u,h,by cases x : w p <;> cases y : u p <;> cases n <;> simp_all,g⟩
  obtain ⟨w,hw⟩ := start
  obtain ⟨v,hv,e,_⟩ := set w hw a i
  obtain ⟨u,hu,t,g⟩ := set v hv b j
  exact ⟨u,hu,(g a ne).trans e,t⟩

-- 反向。三个位置任意两项都能任意指定，第三项已由它们的异或值确定。
def triple (x y : Bool) : Option Bool → Bool
  | none => xor x y
  | some false => x
  | some true => y

theorem pairwiseOnly :
    let ok := fun w => ∃ x y, w = triple x y
    (∀ a b : Option Bool, a ≠ b → ∀ i j : Bool, ∃ w, ok w ∧ w a = i ∧ w b = j) ∧
    ¬ independentSteps ok := by
  intro ok
  constructor
  · have choose : ∀ a b : Option Bool, a ≠ b → ∀ i j : Bool,
        ∃ x y, triple x y a = i ∧ triple x y b = j := by
      intro a b
      cases a with
      | none =>
        cases b with
        | none => exact fun h => False.elim (h rfl)
        | some b => cases b <;> decide
      | some a =>
        cases b with
        | none => cases a <;> decide
        | some b => cases a <;> cases b <;> decide
    intro a b ne i j
    obtain ⟨x,y,h⟩ := choose a b ne i j
    exact ⟨_,⟨x,y,rfl⟩,h⟩
  · intro flip
    obtain ⟨_,⟨x,y,rfl⟩,ne,keep⟩ := flip (triple false false) ⟨_,_,rfl⟩ none
    have a : x = false := keep (some false) (by decide)
    have b : y = false := keep (some true) (by decide)
    exact ne (by rw [a,b])

-- 有限次自由改变不自动给出任意无限串。取从某处起恒假的世界。
def boundedFacts (w : Nat → Bool) := ∃ n, ∀ m, n ≤ m → w m = false

theorem finiteChanges :
    independentSteps boundedFacts ∧
    (∀ n (v : Nat → Bool), ∃ w, boundedFacts w ∧ ∀ m, m < n → w m = v m) ∧
    ¬ boundedFacts (fun _ => true) := by
  refine ⟨?_,?_,fun ⟨n,h⟩ => (Ne.symm Bool.false_ne_true) (h n (Nat.le_refl _))⟩
  · rintro w ⟨n,h⟩ p
    obtain ⟨u,ne,keep⟩ := varyOne w p
    refine ⟨u,⟨n+p+1,?_⟩,ne,keep⟩
    intro m hm
    exact (keep m (by omega)).trans (h m (by omega))
  · intro n v
    exact ⟨fun m => if m < n then v m else false,
      ⟨n,fun m h => if_neg (Nat.not_lt.mpr h)⟩,fun m h => if_pos h⟩

/-! 2.1–2.225、3.001–3.05，德 PDF 99–101，英 30–33。
每个 i 是图中已安排好的一个位置或关系，π 由对应关系送它到对象的搭配，
mark 要求该处成立或不成立。图中确有这个安排，另问所描出的安排是否成立。
以下先求合法世界，再检验从图的读法加上有限或无限个已知事实能否判真。 -/
def matchesAt (π : I → A) (mark : I → Bool) (w : A → Bool) :=
  ∀ i, w (π i) = mark i

def coherent (π : I → A) (mark : I → Bool) :=
  ∀ i j, π i = π j → mark i = mark j

-- 两个显式条件。指同一项的要求不得冲突，且所有肯定要求都必须被容许。
theorem possiblePicture (l r : O → K → Prop) (π : I → O × O) (mark : I → Bool) :
    (∃ w, legal l r w ∧ matchesAt π mark w) ↔
      coherent π mark ∧ ∀ i, mark i = true → fits l r (π i) := by
  constructor
  · rintro ⟨w,hw,h⟩
    exact ⟨fun i j e => (h i).symm.trans ((congrArg w e).trans (h j)),
      fun i hi => hw _ ((h i).trans hi)⟩
  · rintro ⟨same,possible⟩
    letI := Classical.propDecidable
    let w := fun p => decide (∃ i, π i = p ∧ mark i = true)
    refine ⟨w,?_,?_⟩
    · intro p h
      obtain ⟨i,e,t⟩ := of_decide_eq_true (show w p = true from h)
      exact e ▸ possible i t
    · intro i
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro h
        obtain ⟨j,e,t⟩ := of_decide_eq_true (show w (π i) = true from h)
        exact (same i j e.symm).trans t
      · exact fun h => decide_eq_true ⟨i,rfl,h⟩

-- 只检查有无符合者，还会纳入一个根本不可能的搭配的否定。
theorem impossibleNegative :
    let reject := fun _ _ : Unit => False
    let π := fun _ : Unit => ((),())
    (∃ w, legal reject reject w) ∧ ¬ fits reject reject (π ()) ∧
    ∀ w, legal reject reject w → matchesAt π (fun _ => false) w := by
  intro reject π
  exact ⟨⟨fun _ => false,fun _ e => False.elim (Bool.false_ne_true e)⟩,
    fun ⟨_,h,_⟩ => h,fun w hw i => by
      cases e : w (π i) with
      | false => rfl
      | true =>
        obtain ⟨_,no,_⟩ := hw _ e
        exact False.elim no⟩

-- 2.151、2.202、2.203。须把全部位置都投到可能搭配上，才在以下讨论中
-- 把这个安排算作图像。2.222–2.225 的两极性还用了非空位置和独立改变。
theorem twoComparisons [DecidableEq O] (l r : O → K → Prop)
    (π : I → O × O) (mark : I → Bool) (typed : ∀ i, fits l r (π i)) (i : I) :
    coherent π mark ↔
    ∃ w v, legal l r w ∧ legal l r v ∧ matchesAt π mark w ∧ ¬ matchesAt π mark v ∧
      ∀ q, q ≠ π i → v q = w q := by
  constructor
  · intro h
    obtain ⟨w,hw,e⟩ := (possiblePicture l r π mark).mpr ⟨h,fun j _ => typed j⟩
    obtain ⟨v,hv,ne,rest⟩ := (canFlipExactly l r hw (π i)).mp (typed i)
    exact ⟨w,v,hw,hv,e,fun k => ne ((k i).trans (e i).symm),rest⟩
  · rintro ⟨w,_,hw,_,e,_⟩
    exact ((possiblePicture l r π mark).mp ⟨w,hw,e⟩).1

-- 给定同一张图，记录 seen 中的事实。把足以判定解释为两次记录相合就不能得出
-- 相反真值。这里尚未给观察者一个判定无限多项的方法。
def sufficient (l r : O → K → Prop) (π : I → O × O) (mark : I → Bool)
    (seen : O × O → Prop) :=
  ∀ w v, legal l r w → legal l r v → (∀ p, seen p → w p = v p) →
    (matchesAt π mark w ↔ matchesAt π mark v)

theorem comparisonNeeded [DecidableEq O] (l r : O → K → Prop)
    (π : I → O × O) (mark : I → Bool) (typed : ∀ i, fits l r (π i))
    (same : coherent π mark) (seen : O × O → Prop) :
    sufficient l r π mark seen ↔ ∀ i, seen (π i) := by
  constructor
  · intro h i
    by_cases yes : seen (π i)
    · exact yes
    obtain ⟨w,v,hw,hv,e,no,rest⟩ := (twoComparisons l r π mark typed i).mp same
    have agree : ∀ p, seen p → w p = v p :=
      fun p hp => (rest p (fun k => yes (k ▸ hp))).symm
    exact False.elim (no ((h w v hw hv agree).mp e))
  · intro h w v _ _ agree
    exact ⟨fun hw i => (agree _ (h i)).symm.trans (hw i),
      fun hv i => (agree _ (h i)).trans (hv i)⟩

-- 2.1513–2.1515、3.11–3.14。同一安排，换一种对应关系就可能从符合变为不符合。
-- 两张图的每一个位置各自都可结合；投射发生重合时还要检查彼此的要求。
theorem changeOfProjection :
    let π := fun b : Bool => (false,b)
    let ρ := fun b : Bool => (false,!b)
    let σ := fun _ : Bool => (false,false)
    let actual := fun p : Bool × Bool => p.2
    (matchesAt π id actual ∧ ¬ matchesAt ρ id actual) ∧
    (∃ w, matchesAt ρ id w) ∧ ¬ ∃ w, matchesAt σ id w := by
  intro π ρ σ actual
  exact ⟨⟨fun _ => rfl,fun h => Bool.false_ne_true (h false).symm⟩,
    ⟨fun p => !p.2,by intro i; cases i <;> rfl⟩,
    fun ⟨_,h⟩ => Bool.false_ne_true ((h false).symm.trans (h true))⟩

-- 3.01。取全部可用的单项肯定图。它们中为真的那部分确定整个合规世界，
-- 当且仅当每个可能的搭配都有这样的图。可比较不等于已经备齐。
theorem truePictures [DecidableEq O] (l r : O → K → Prop) (π : I → O × O) :
    (∀ w v, legal l r w → legal l r v →
      (∀ i, w (π i) = true ↔ v (π i) = true) → ∀ p, w p = v p) ↔
    ∀ p, fits l r p → ∃ i, π i = p := by
  constructor
  · intro h p hp
    by_cases hit : ∃ i, π i = p
    · exact hit
    have empty : legal l r (fun _ => false) :=
      fun _ e => False.elim (Bool.false_ne_true e)
    obtain ⟨w,hw,ne,rest⟩ := (canFlipExactly l r empty p).mp hp
    exact False.elim (ne (h w _ hw empty (fun i =>
      iff_of_eq (congrArg (fun t => t = true) (rest _ (fun e => hit ⟨i,e⟩)))) p))
  · intro h w v hw hv agree
    apply factsDetermine
    intro p
    constructor
    · intro eq
      obtain ⟨i,rfl⟩ := h p (hw _ eq)
      exact (agree i).mp eq
    · intro eq
      obtain ⟨i,rfl⟩ := h p (hv _ eq)
      exact (agree i).mpr eq

-- 3.032–3.0321。另以 law 限定物理条件。若有合规世界违反它，就能在
-- 所有可能坐标上逐项描出这个世界，并排除每一个守律的世界。
theorem againstLaw [DecidableEq O] (l r : O → K → Prop) (law : (O × O → Bool) → Prop)
    (u : O × O → Bool) (hu : legal l r u) (fails : ¬ law u) :
    let π := fun p : {p // fits l r p} => p.val
    ∃ mark, matchesAt π mark u ∧ ∀ w, legal l r w → law w → ¬ matchesAt π mark w := by
  intro π
  refine ⟨fun i => u (π i),fun _ => rfl,?_⟩
  intro w hw lawW h
  have full := (truePictures l r π).mpr (fun p hp => ⟨⟨p,hp⟩,rfl⟩)
  have eq : w = u := funext (full w u hw hu (fun i =>
    iff_of_eq (congrArg (fun t => t = true) (h i))))
  exact fails (eq ▸ lawW)

/-! 3.2–3.261、3.343–3.3442，德 PDF 103–104、108，英 34–35、39–40。
上轮 readingUnique 固定拆解表并比较解释。这里让一步关系 r t s 表示把整句 s
按某一种许可的办法展开一次得到 t。完全分析暂按可到达且已无可用展开的结果计。
这一定义需要同 3.201 的对象对应条件再接合。等同结果还采用了字面相同的强标准。 -/
def lastForm (r : S → S → Prop) (s x : S) :=
  Below r x s ∧ ¬ ∃ t, r t x

def uniqueAnalysis (r : S → S → Prop) :=
  ∀ s, ∃ x, lastForm r s x ∧ ∀ y, lastForm r s y → y = x

def localJoin (r : S → S → Prop) :=
  ∀ s x y, r x s → r y s → ∃ z, Below r z x ∧ Below r z y

theorem concatenate {r : S → S → Prop} {a b c : S} (h : Below r a b)
    (k : Below r b c) : Below r a c := by
  induction k with
  | self => exact h
  | via _ step ih => exact .via ih step

-- 可达的终点唯一，必使任一处分岔最后相遇。此方向没有用良基性。
theorem necessaryJoin (r : S → S → Prop) (unique : uniqueAnalysis r) : localJoin r := by
  intro s x y hx hy
  obtain ⟨u,⟨hu,nu⟩,_⟩ := unique x
  obtain ⟨v,⟨hv,nv⟩,_⟩ := unique y
  obtain ⟨w,_,one⟩ := unique s
  have eu := one u ⟨.via hu hx,nu⟩
  have ev := one v ⟨.via hv hy,nv⟩
  exact ⟨u,hu,(ev.trans eu.symm) ▸ hv⟩

-- 反向只要求每对直接后继能各走若干步相遇，不预先指定终点，也允许分岔。
theorem joiningSuffices (r : S → S → Prop) (wf : WellFounded r) (join : localJoin r) :
    uniqueAnalysis r := by
  have one (s : S) : ∀ a b, lastForm r s a → lastForm r s b → a = b := by
    induction s using wf.induction with
    | h s ih =>
      rintro a b ⟨ha,na⟩ ⟨hb,nb⟩
      cases ha with
      | self =>
        cases hb with
        | self => rfl
        | via _ step => exact False.elim (na ⟨_,step⟩)
      | @via x _ ax xs =>
        cases hb with
        | self => exact False.elim (nb ⟨_,xs⟩)
        | @via y _ by' ys =>
          obtain ⟨z,zx,zy⟩ := join _ _ _ xs ys
          obtain ⟨t,tz,stop⟩ := terminalBelow r wf z
          have left := ih x xs a t ⟨ax,na⟩ ⟨concatenate tz zx,stop⟩
          have right := ih y ys b t ⟨by',nb⟩ ⟨concatenate tz zy,stop⟩
          exact left.trans right.symm
  intro s
  obtain ⟨x,hx,nx⟩ := terminalBelow r wf s
  exact ⟨x,⟨hx,nx⟩,fun y hy => one _ _ _ hy ⟨hx,nx⟩⟩

theorem exactCondition (r : S → S → Prop) (wf : WellFounded r) :
    uniqueAnalysis r ↔ localJoin r :=
  ⟨necessaryJoin r,joiningSuffices r wf⟩

-- 2 可分别展开为 0 或 1。每次都变小，终点不同。只保留局部会合而放弃
-- 终止条件时，又可能是每步都只有一个去处、永远没有终点。
theorem twoObstructions :
    let fork := fun x s : Nat => s = 2 ∧ x < 2
    let next := fun x s : Nat => x = s + 1
    (WellFounded fork ∧ ¬ uniqueAnalysis fork) ∧
    (localJoin next ∧ ¬ uniqueAnalysis next) := by
  intro fork next
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · exact Subrelation.wf (r := (· < ·)) (fun {x s} h => by
      have hs : s = 2 := h.1
      rw [hs]
      exact h.2) Nat.lt_wfRel.wf
  · intro unique
    obtain ⟨_,_,one⟩ := unique 2
    have e := one 0 ⟨.via (.self _) ⟨rfl,by decide⟩,fun ⟨_,h⟩ => by cases h.1⟩
    have f := one 1 ⟨.via (.self _) ⟨rfl,by decide⟩,fun ⟨_,h⟩ => by cases h.1⟩
    exact Nat.zero_ne_one (e.trans f.symm)
  · intro s x y hx hy
    have e : x = y := (show x = s+1 from hx).trans (show y = s+1 from hy).symm
    exact ⟨x,.self _,by rw [e]; exact .self _⟩
  · intro unique
    obtain ⟨x,⟨_,stop⟩,_⟩ := unique 0
    exact stop ⟨x+1,rfl⟩

/-! 一种具体展开法。用有序二叉树保留部分的位置与分组。每次可以选择任意
一个叶位，按同一套定义换掉该处记号。暂不限制某个记号有多少条可用的定义。
树不是 3.201 的定义，定义域也只取有限式，不把这个限制读进 4.2211。 -/
inductive Phrase (S : Type) where
  | sign (s : S)
  | pair (x y : Phrase S)

inductive Expand (book : S → Phrase S → Prop) : Phrase S → Phrase S → Prop where
  | replace {a x} : book a x → Expand book x (.sign a)
  | left {x x' y} : Expand book x' x → Expand book (.pair x' y) (.pair x y)
  | right {x y y'} : Expand book y' y → Expand book (.pair x y') (.pair x y)

def remaining (cost : S → Nat) : Phrase S → Nat
  | .sign s => cost s
  | .pair x y => remaining cost x + remaining cost y

theorem expansionEnds (book : S → Phrase S → Prop) (cost : S → Nat)
    (lower : ∀ s t, book s t → remaining cost t < cost s) :
    WellFounded (Expand book) := by
  have dec {x y} (h : Expand book x y) : remaining cost x < remaining cost y := by
    induction h with
    | replace h => exact lower _ _ h
    | left _ ih => exact Nat.add_lt_add_right ih _
    | right _ ih => exact Nat.add_lt_add_left ih _
  exact Subrelation.wf (fun {_ _} h => dec h) (measure (remaining cost)).wf

-- “没有一步可走”恰好排除每个叶位的定义。对象同名的约定需另行检查。
def primitiveLeaves (book : S → Phrase S → Prop) : Phrase S → Prop
  | .sign s => ¬ ∃ y, book s y
  | .pair x y => primitiveLeaves book x ∧ primitiveLeaves book y

theorem noDefinition (book : S → Phrase S → Prop) (x : Phrase S) :
    (¬ ∃ t, Expand book t x) ↔ primitiveLeaves book x := by
  induction x with
  | sign s =>
    refine ⟨fun h ⟨y,e⟩ => h ⟨y,.replace e⟩,?_⟩
    rintro h ⟨t,p⟩
    cases p with
    | replace k => exact h ⟨_,k⟩
  | pair x y ix iy =>
    rw [primitiveLeaves,← ix,← iy]
    refine ⟨fun h => ⟨fun ⟨t,k⟩ => h ⟨_,.left k⟩,fun ⟨t,k⟩ => h ⟨_,.right k⟩⟩,?_⟩
    rintro ⟨hx,hy⟩ ⟨t,p⟩
    cases p with
    | left k => exact hx ⟨_,k⟩
    | right k => exact hy ⟨_,k⟩

theorem carryBelow {r : A → A → Prop} (f : A → A)
    (lift : ∀ {a b}, r a b → r (f a) (f b)) {x y : A} (h : Below r x y) :
    Below r (f x) (f y) := by
  induction h with
  | self => exact .self _
  | via _ step ih => exact .via ih (lift step)

-- 两个不同叶位上的展开可以换序。若在同一叶位取不同定义，则要核对这两种
-- 展开是否还能相遇。所有句式中的局部检验因此化为字典里的逐条检验。
def compatibleEntries (book : S → Phrase S → Prop) :=
  ∀ a x y, book a x → book a y → ∃ z, Below (Expand book) z x ∧ Below (Expand book) z y

theorem allContexts (book : S → Phrase S → Prop) :
    localJoin (Expand book) ↔ compatibleEntries book := by
  refine ⟨fun h _ _ _ hx hy => h _ _ _ (.replace hx) (.replace hy),?_⟩
  intro atSign s
  induction s with
  | sign a =>
    intro x y hx hy
    cases hx with
    | replace p =>
      cases hy with
      | replace q => exact atSign a _ _ p q
  | pair a b ia ib =>
    intro x y hx hy
    cases hx with
    | left p =>
      cases hy with
      | left q =>
        obtain ⟨z,zx,zy⟩ := ia _ _ p q
        exact ⟨.pair z b,carryBelow (fun t => .pair t b) Expand.left zx,
          carryBelow (fun t => .pair t b) Expand.left zy⟩
      | right q =>
        exact ⟨_,.via (.self _) (.right q),.via (.self _) (.left p)⟩
    | right p =>
      cases hy with
      | left q =>
        exact ⟨_,.via (.self _) (.left q),.via (.self _) (.right p)⟩
      | right q =>
        obtain ⟨z,zx,zy⟩ := ib _ _ p q
        exact ⟨.pair a z,carryBelow (.pair a) Expand.right zx,
          carryBelow (.pair a) Expand.right zy⟩

theorem analysisByEntries (book : S → Phrase S → Prop) (cost : S → Nat)
    (lower : ∀ s t, book s t → remaining cost t < cost s) :
    uniqueAnalysis (Expand book) ↔ compatibleEntries book :=
  (exactCondition _ (expansionEnds book cost lower)).trans (allContexts book)

theorem fixedDefinitions (book : S → Phrase S → Prop) (cost : S → Nat)
    (lower : ∀ s t, book s t → remaining cost t < cost s)
    (single : ∀ a x y, book a x → book a y → x = y) :
    uniqueAnalysis (Expand book) := by
  apply (analysisByEntries book cost lower).mpr
  intro a x y h k
  exact ⟨x,.self _,by rw [single a x y h k]; exact .self _⟩

-- 可以有两个直接展开仍给出同一完全展开。a 可直接换成 c，也可经 b 换成 c。
def aliasBook (s : Option Bool) (x : Phrase (Option Bool)) :=
  (s = none ∧ x = .sign (some true)) ∨
  ((s = none ∨ s = some true) ∧ x = .sign (some false))

theorem twoWaysOneEnd :
    uniqueAnalysis (Expand aliasBook) ∧
    ∃ x y, x ≠ y ∧ aliasBook none x ∧ aliasBook none y := by
  let cost := fun s : Option Bool => match s with
    | none => 2
    | some true => 1
    | some false => 0
  have cheaper (s t) (h : aliasBook s t) : remaining cost t < cost s := by
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl|rfl,rfl⟩ <;> decide
  have endAt (s x) (h : aliasBook s x) :
      Below (Expand aliasBook) (.sign (some false)) x := by
    rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact .via (.self _) (.replace (Or.inr ⟨Or.inr rfl,rfl⟩))
    · exact .self _
  exact ⟨(analysisByEntries aliasBook cost cheaper).mpr
    (fun a x y h k => ⟨_,endAt a x h,endAt a y k⟩),
    .sign (some true),.sign (some false),(by intro h; cases h),Or.inl ⟨rfl,rfl⟩,
      Or.inr ⟨Or.inl rfl,rfl⟩⟩

-- 两本字典均不因上下文改变。这里只把一对记号解释成析取，借以检验
-- “所有真值语境互换无碍”能否选定完全分析的字面次序。
def orderedPair (b : Bool) : Phrase (Option Bool) :=
  .pair (.sign (some b)) (.sign (some (!b)))

def orderBook (b : Bool) (s : Option Bool) (x : Phrase (Option Bool)) :=
  s = none ∧ x = orderedPair b

def readPhrase (v : S → Formula A) : Phrase S → Formula A
  | .sign s => v s
  | .pair x y => .disj (readPhrase v x) (readPhrase v y)

theorem orderBookUnique (b : Bool) :
    uniqueAnalysis (Expand (orderBook b)) ∧
    lastForm (Expand (orderBook b)) (.sign none) (orderedPair b) := by
  let cost : Option Bool → Nat := fun s => if s.isSome then 0 else 1
  refine ⟨fixedDefinitions (orderBook b) cost ?_ ?_,.via (.self _) (.replace ⟨rfl,rfl⟩),
    (noDefinition _ _).mpr ?_⟩
  · rintro _ _ ⟨rfl,rfl⟩
    exact Nat.zero_lt_one
  · intro _ _ _ h k
    exact h.2.trans k.2.symm
  · exact ⟨(fun ⟨_,h⟩ => by cases h.1),(fun ⟨_,h⟩ => by cases h.1)⟩

theorem unresolvedOrder (v : Option Bool → Formula A) :
    (∀ b, uniqueAnalysis (Expand (orderBook b))) ∧
    orderedPair false ≠ orderedPair true ∧
    ∀ (c : Formula (Option Bool)) (w : A → Bool),
      eval w (plug (fun s => s.elim (readPhrase v (orderedPair false)) (fun i => v (some i))) c) =
      eval w (plug (fun s => s.elim (readPhrase v (orderedPair true)) (fun i => v (some i))) c) := by
  refine ⟨fun b => (orderBookUnique b).1,(by intro h; cases h),?_⟩
  intro c w
  apply inContext
  intro s u
  cases s with
  | some => rfl
  | none =>
    change (eval u (v (some false)) || eval u (v (some true))) =
      (eval u (v (some true)) || eval u (v (some false)))
    exact Bool.or_comm _ _

-- 名称的指派另属投射关系。终点只排除定义，不能保证每个叶位都已经指物。
def denotes (name : S → Option O) : Phrase S → Prop
  | .sign s => ∃ o, name s = some o
  | .pair x y => denotes name x ∧ denotes name y

theorem projectionAtEnd (book : S → Phrase S → Prop) (name : S → Option O) :
    (∀ s x, lastForm (Expand book) s x → denotes name x) ↔
    ∀ a, (¬ ∃ y, book a y) → ∃ o, name a = some o := by
  constructor
  · intro h a ha
    exact h (.sign a) (.sign a) ⟨.self _,(noDefinition book (.sign a)).mpr ha⟩
  · intro given s x h
    have covers (y : Phrase S) : primitiveLeaves book y → denotes name y := by
      induction y with
      | sign a => exact given a
      | pair a b ih ik => exact fun k => ⟨ih k.1,ik k.2⟩
    exact covers _ ((noDefinition book x).mp h.2)

-- 3.24 中“复合物不存在则为假”要核否定的辖域。把 q 当作描述成功条件，
-- 否定整项与只否定谓述，在描述落空时结果相反。
theorem scopeOfFailure (q p : Formula A) (w : A → Bool) (missing : ¬ Ground q w) :
    Ground (.neg (both q p)) w ∧ ¬ Ground (both q (.neg p)) w := by
  have fails := failedDescription q p w missing
  exact ⟨(by change (!eval w (both q p)) = true; rw [fails]; rfl),fun h => missing ((bothGround _ _ _).mp h).1⟩

/-! 3.31–3.318 与 3.326–3.33。I 为句中的各个位置，slot 记录哪几处
是同一变项。只改变允许自由指定的成分。以二值填入为试验，保留同一变项
须取同一值的句法限制。暂不要求不同变项取不同值，另见 5.532。 -/
def fills (slot : I → A) (x : I → Bool) := ∃ v : A → Bool, ∀ i, v (slot i) = x i

theorem rangeOfVariable (slot : I → A) (x : I → Bool) :
    fills slot x ↔ coherent slot x := by
  constructor
  · rintro ⟨v,h⟩ i j e
    exact (h i).symm.trans ((congrArg v e).trans (h j))
  · intro h
    letI := Classical.propDecidable
    refine ⟨fun a => decide (∃ i, slot i = a ∧ x i = true),?_⟩
    intro i
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro he
      obtain ⟨j,eq,t⟩ := of_decide_eq_true he
      exact (h i j eq.symm).trans t
    · exact fun t => decide_eq_true ⟨i,rfl,t⟩

-- 用所有可填值来恢复反复出现的变项。右侧以前一轮的蕴涵检验接回 4.1211。
theorem variablePattern [DecidableEq A] [DecidableEq B] (slot : I → A) (other : I → B) :
    (∀ x, fills slot x ↔ fills other x) ↔
    ∀ p, Valid (recode slot p) ↔ Valid (recode other p) := by
  rw [sameLogicalPatterns]
  have recover {D : Type} [DecidableEq D] (f : I → D) (i j : I) :
      f i = f j ↔ ∀ x, fills f x → x i = x j := by
    refine ⟨fun e x h => (rangeOfVariable f x).mp h _ _ e,?_⟩
    intro h
    let v := fun a => decide (a = f j)
    have eq := h (fun k => v (f k)) ⟨v,fun _ => rfl⟩
    exact of_decide_eq_true (eq.trans (decide_eq_true rfl))
  constructor
  · intro h i j
    rw [recover slot,recover other]
    exact ⟨fun g x hx => g x ((h x).mpr hx),fun g x hx => g x ((h x).mp hx)⟩
  · intro h x
    rw [rangeOfVariable,rangeOfVariable]
    exact ⟨fun g i j e => g i j ((h i j).mpr e),fun g i j e => g i j ((h i j).mp e)⟩

-- 只放开一部分时，另一个位置的指定仍留在取值类里。全部放开后
-- 用同一变项填两个位置，仍只能得到相同的两个值。
theorem stillFixed :
    let partialValues := fun a : Bool => fun x : Bool → Bool => ∃ b, x false = a ∧ x true = b
    (∃ x, partialValues false x ∧ ¬ partialValues true x) ∧
    (∀ x : Bool → Bool, fills id x) ∧ ¬ fills (fun _ : Bool => ()) id := by
  intro partialValues
  exact ⟨⟨id,⟨true,rfl,rfl⟩,fun ⟨_,e,_⟩ => Bool.false_ne_true e⟩,
    fun x => ⟨x,fun _ => rfl⟩,
    fun ⟨_,h⟩ => Bool.false_ne_true ((h false).symm.trans (h true))⟩

/-! 3.332–3.333，德 PDF 107、英 38–39。字形 F 各自承担的角色先分开。
内层 f 在 u 给出一个值，外层 P 检验这个值。按 1922 年英德本第 56–57 页末行，
以 (∃φ) : F(φu) . φu = Fu 代替 F(F(u))。先把等号当作该位置可代入
的相等，量词跑过 allowed 所许可的候选。下式没有令 f 取自身作参数。 -/
def expanded (allowed : K → Prop) (app : K → A → B) (outer : B → Prop) (f : K) (u : A) :=
  ∃ φ, allowed φ ∧ outer (app φ u) ∧ app φ u = app f u

theorem expansionValue (allowed : K → Prop) (app : K → A → B)
    (outer : B → Prop) (f : K) (u : A) :
    expanded allowed app outer f u ↔
      outer (app f u) ∧ ∃ φ, allowed φ ∧ app φ u = app f u := by
  constructor
  · rintro ⟨φ,h,t,e⟩
    exact ⟨e ▸ t,φ,h,e⟩
  · rintro ⟨t,φ,h,e⟩
    exact ⟨φ,h,e.symm ▸ t,e⟩

theorem substitutionRange (allowed : K → Prop) (app : K → A → B) (f : K) (u : A) :
    (∀ outer, expanded allowed app outer f u ↔ outer (app f u)) ↔
    ∃ φ, allowed φ ∧ app φ u = app f u := by
  constructor
  · intro h
    exact ((expansionValue _ _ _ _ _).mp ((h (fun _ => True)).mpr trivial)).2
  · intro h outer
    exact (expansionValue _ _ _ _ _).trans ⟨And.left,fun t => ⟨t,h⟩⟩

-- 若准许内层 f 本身作见证即可消去量词；这仍不是让外层取它自己。
theorem ownInstance (allowed : K → Prop) (app : K → A → B)
    (f : K) (ok : allowed f) (u : A) (outer : B → Prop) :
    expanded allowed app outer f u ↔ outer (app f u) :=
  (substitutionRange allowed app f u).mpr ⟨f,ok,rfl⟩ outer

-- 只许常函数作见证。给定 u 后总能配出恒等函数在该处的值，
-- 但没有一个许可见证能在两个位置都同它相合。
theorem localWitness :
    let app := fun f : Bool → Bool => f
    let allowed := fun f : Bool → Bool => f false = f true
    (∀ u outer, expanded allowed app outer id u ↔ outer u) ∧
    (¬ ∃ φ, allowed φ ∧ ∀ u, app φ u = app id u) ∧
    ¬ expanded (fun f => ∀ u, f u = false) app (fun _ => True) id true := by
  intro app allowed
  refine ⟨fun u => (substitutionRange allowed app id u).mpr ⟨fun _ => u,rfl,rfl⟩,?_,?_⟩
  · rintro ⟨_,h,k⟩
    exact Bool.false_ne_true (((k false).symm.trans h).trans (k true))
  · rintro ⟨_,h,_,e⟩
    exact Bool.false_ne_true ((h true).symm.trans e)

-- 检验把外层读成还可查看函数记号其他用途的做法。只有对 u 处同值的
-- 一切候选都给相同判断时，逐项改写才对全部内层 f 成立。
theorem looksOnlyHere (app : K → A → B) (u : A) (test : K → Prop) :
    (∀ f, (∃ φ, test φ ∧ app φ u = app f u) ↔ test f) ↔
    ∀ f g, app f u = app g u → (test f ↔ test g) := by
  constructor
  · intro h f g e
    exact ⟨fun t => (h g).mp ⟨f,t,e⟩,fun t => (h f).mp ⟨g,t,e.symm⟩⟩
  · intro h f
    exact ⟨fun ⟨φ,t,e⟩ => (h φ f e).mp t,fun t => ⟨f,t,rfl⟩⟩

theorem otherArgument :
    let app := fun f : Bool → Bool => f
    let test := fun f : Bool → Bool => f true = true
    let inner := fun _ : Bool => false
    (∃ φ, test φ ∧ app φ false = app inner false) ∧ ¬ test inner :=
  ⟨⟨id,rfl,rfl⟩,Bool.false_ne_true⟩

-- 3.333 与 6.23。若要求等号连接的两式在全体真值语境中可换，
-- 充要条件为整张表相同。只在一实际赋值下同值不够。
theorem exchangeTest (p q : Formula A) :
    (∀ (c : Formula Unit) w,
      eval w (plug (fun _ => p) c) = eval w (plug (fun _ => q) c)) ↔
    ∀ w, eval w p = eval w q :=
  ⟨fun h w => h (.atom ()) w,fun h c => inContext _ _ c (fun _ => h)⟩

-- 略去类型限制，要求同一论域的代入表也能给反对角条件一个行号，会生矛盾。
-- 反过来，在每个符号只有一个有限原型、每次应用都合乎原型的模型中，
-- 即使有行号也不能把该行号放进同一行的自变量位置。
theorem diagonalTest (table : S → S → Prop) :
    ¬ ∃ s, ∀ x, table s x ↔ ¬ table x x := by
  rintro ⟨s,h⟩
  have no : ¬ table s s := fun yes => ((h s).mp yes) yes
  exact no ((h s).mpr no)

theorem typedApplication (shape : S → Shape) (takes : S → S → Prop)
    (ok : ∀ f x, takes f x → shape f = .takes (shape x)) (f x : S)
    (h : takes f x) : ¬ takes f f ∧ ¬ takes x f := by
  refine ⟨fun k => (argumentPrototype (shape f) 0).2 (ok f f k).symm,?_⟩
  intro k
  have e : shape f = .takes (.takes (shape f)) :=
    (ok f x h).trans (congrArg Shape.takes (ok x f k))
  exact (argumentPrototype (shape f) 1).2 e.symm

/-! 3.34–3.3441，德 PDF 107–108、英 39–40。用原书举的否定与析取
替换联合否定。这里证明的是两个演算之间的翻译，保留每次原子出现的次序。
由表构造表达式时需要可列尽的非空原子域，翻译现成式子时无需此条件。 -/
open PhilosophyLean.TractatusExponent

def basicNotation : Formula A → Formula A
  | .atom a => .atom a
  | .neg p => .neg (basicNotation p)
  | .disj p q => .disj (basicNotation p) (basicNotation q)
  | .nor p q => .neg (.disj (basicNotation p) (basicNotation q))

def onlyNegOr : Formula A → Prop
  | .atom _ => True
  | .neg p => onlyNegOr p
  | .disj p q => onlyNegOr p ∧ onlyNegOr q
  | .nor _ _ => False

theorem translate (p : Formula A) :
    onlyNegOr (basicNotation p) ∧ letters (basicNotation p) = letters p ∧
    ∀ w, eval w (basicNotation p) = eval w p := by
  induction p with
  | atom => exact ⟨trivial,rfl,fun _ => rfl⟩
  | neg p ih => exact ⟨ih.1,ih.2.1,fun w => congrArg Bool.not (ih.2.2 w)⟩
  | disj p q ih ik | nor p q ih ik =>
    exact ⟨⟨ih.1,ik.1⟩,(by simp only [basicNotation,letters,ih.2.1,ik.2.1]),
      fun w => by simp only [basicNotation,eval,ih.2.2 w,ik.2.2 w]⟩

theorem notationForTables [DecidableEq A] (seed : A) (as : List A)
    (covers : ∀ a, a ∈ as) (f : (A → Bool) → Bool) :
    ∃ p, onlyNegOr p ∧ ∀ w, eval w p = f w := by
  obtain ⟨t,h⟩ := everyFiniteTruthFunction seed as covers f
  obtain ⟨ok,_,agree⟩ := translate (readN t)
  exact ⟨_,ok,fun w => (agree w).trans (h w)⟩

-- 3.42 说命题已给出整个逻辑空间，否定、逻辑和与逻辑积无须再添坐标。
-- 以下主动扩大坐标域，问旧式子的真值是否能检出这项改变。
theorem extraCoordinate (w : A → Bool) :
    ∃ u v : Option A → Bool, u none ≠ v none ∧
    ∀ p : Formula A,
      eval u (recode some p) = eval w p ∧ eval v (recode some p) = eval w p := by
  let u := fun x : Option A => x.elim false w
  let v := fun x : Option A => x.elim true w
  exact ⟨u,v,Bool.false_ne_true,fun p =>
    ⟨projectionTruth some u w (fun _ => rfl) p,projectionTruth some v w (fun _ => rfl) p⟩⟩

-- 3.315、3.42 与 4.1211–4.1213。完全掌握哪些位置重复、哪些式子是
-- 重言式，仍可能在同一实际世界中把一个事实断言的真假读反。
theorem agreementOnForm :
    (∀ x, fills id x ↔ fills Bool.not x) ∧
    (∀ p, Valid (recode id p) ↔ Valid (recode Bool.not p)) ∧
    ∃ p w, Ground (recode id p) w ∧ ¬ Ground (recode Bool.not p) w := by
  have equal : ∀ p, Valid (recode id p) ↔ Valid (recode Bool.not p) := by
    apply (sameLogicalPatterns _ _).mpr
    intro i j
    cases i <;> cases j <;> decide
  exact ⟨(variablePattern id Bool.not).mpr equal,equal,.atom true,id,rfl,Bool.false_ne_true⟩

end PhilosophyLean.TractatusAnalysis



namespace PhilosophyLean.TractatusAnalysis.Projection
variable {P D S : Type}

/- 4.013–4.0141 以投射规则说明谱、乐思、刻纹和声波的内在相似。按规则从刻纹经作品回到谱，
见 Passages.Projection。这里另问给定 P 中每一场合能否由刻纹 D 唯一确定选定的谱面资料 S。 -/
def readable (disc : P → D) (score : P → S) :=
  ∃ decode : D → Option S, ∀ p, decode (disc p) = some (score p)

/-- 同一刻纹给出同一份资料，便可用选择在像上取代表。这只说明某个读法存在。
沿指定的读盘和记谱规则得到谱的证明见 RevisitLanguage.notationFromRule。 -/
theorem criterion (disc : P → D) (score : P → S) :
    readable disc score ↔ ∀ p q, disc p = disc q → score p = score q := by
  constructor
  · rintro ⟨f,h⟩ p q e
    exact Option.some.inj ((h p).symm.trans ((congrArg f e).trans (h q)))
  · let _d : DecidablePred (fun d => ∃ p, disc p = d) := fun _ => Classical.propDecidable _
    intro agree
    let f := fun d => if h : ∃ p, disc p = d then some (score (Classical.choose h)) else none
    refine ⟨f,fun p => ?_⟩
    have h : ∃ q, disc q = disc p := ⟨p,rfl⟩
    simp only [f,dif_pos h]
    exact congrArg some (agree _ p (Classical.choose_spec h))
-- 4.0141 的“再度推出总谱”依靠前述规则。以下另对两个方向都要求逐项复原选定资料。
/-- 这个附加要求等价于两种记录恰好保留相同的区别。 -/
theorem twoWays (disc : P → D) (score : P → S) :
    readable disc score ∧ readable score disc ↔
      ∀ p q, disc p = disc q ↔ score p = score q := by
  rw [criterion,criterion]
  exact ⟨fun h p q => ⟨h.1 p q,h.2 p q⟩,fun h => ⟨fun p q => (h p q).mp,fun p q => (h p q).mpr⟩⟩
-- 自拟例。把第二个坐标当作附加装饰，删去它仍可读出第一项。
theorem ornament : readable (id : Bool × Bool → _) Prod.fst ∧
    ¬ readable (Prod.fst : Bool × Bool → _) id := by
  refine ⟨⟨fun d => some d.1,fun _ => rfl⟩,fun h => ?_⟩
  have bad := (criterion _ _).mp h (false,false) (false,true) rfl
  exact Bool.false_ne_true (congrArg Prod.snd bad)

/-- 已固定每个问题的解释。保存所有问答恰在这些问题能区分对象时
足以保证任意读法唯一。反方向用常量的两种读法。 -/
theorem separating {I : Type} (ask : I → S → Bool) :
    (∀ a b, (∀ i, ask i a = ask i b) → a = b) ↔
    (∀ f g : Unit → S, (∀ p i, ask i (f p) = ask i (g p)) → ∀ p, f p = g p) := by
  exact ⟨fun h f g e p => h _ _ (e p), fun h a b e => h (fun _ => a) (fun _ => b) (fun _ => e) ()⟩

/-- 自拟例。只问两个音中是否响过高音，会把高低和低高记成同一答案。 -/
theorem orderLost :
    ¬ readable (fun p : Bool × Bool => p.1 || p.2) id := by
  intro h
  have bad := (criterion _ _).mp h (false,true) (true,false) rfl
  exact Bool.false_ne_true (congrArg Prod.fst bad)

end PhilosophyLean.TractatusAnalysis.Projection

namespace PhilosophyLean.Aufbau.Boundary

/-- §§170–172. The ineligible case is not a negative answer. -/
theorem outside {A : Type} (k w : A → Prop) (x : A) (no : ¬ k x) :
    ¬ EmpiricalReal k w x ∧ ¬ EmpiricalUnreal k w x :=
  ⟨fun t => no t.1, fun t => no t.1⟩

theorem appearance {A : Type} (k w : A → Prop) (x y : A)
    (hx : k x) (hy : k y) (yes : w x) (no : ¬ w y) :
    EmpiricalReal k w x ∧ EmpiricalUnreal k w y ∧
    ¬ ∃ decideByKind : Prop → Prop, ∀ z, EmpiricalReal k w z ↔ decideByKind (k z) := by
  refine ⟨⟨hx,yes⟩, ⟨hy,no⟩, ?_⟩
  rintro ⟨f,h⟩
  have eq : k x = k y := propext ⟨fun _ => hy,fun _ => hx⟩
  have p := (h x).mp ⟨hx,yes⟩
  rw [eq] at p
  exact no ((h y).mpr p).2

/-- §171 and the compressed list in the summary, p.272. -/
theorem shorter_list :
    ∃ (lawful timed shared : Bool → Prop),
     (∀ x, lawful x ∧ timed x) ∧ (∃ x, shared x) ∧ (∃ x, ¬ shared x) :=
  ⟨fun _ => True,fun _ => True,fun x => x = true,fun _ => ⟨trivial,trivial⟩,
   ⟨true,rfl⟩,⟨false,by decide⟩⟩

/-- §§177–178. A partial language can agree with two incompatible extensions. -/
def Compatible {Q : Type} (f g : Q → Option Bool) :=
  ∀ q a b, f q = some a → g q = some b → a = b

def position (meta : Option Bool) : Bool → Option Bool
  | false => some true
  | true => meta

theorem common_part :
    Compatible (position none) (position (some true)) ∧
    Compatible (position none) (position (some false)) ∧
    ¬ Compatible (position (some true)) (position (some false)) := by
  have helper (b : Bool) : Compatible (position none) (position (some b)) := by
    intro q x y e f
    cases q
    · exact Option.some.inj (e.symm.trans f)
    · cases e
  exact ⟨helper _,helper _,fun h => Bool.noConfusion (h true true false rfl rfl)⟩

/-- §181. The two parties agree which reports are open to inquiry. They need not agree that each is true.
Several reports can jointly conflict with a claim. See RevisitLanguage.Apples.jointConflict. -/
inductive InField {A : Type} (seed : A → Prop) (supports : (A → Prop) → A → Prop) : A → Prop where
  | base {p} : seed p → InField seed supports p
  | join {P p} : supports P p → (∀ q, P q → InField seed supports q) → InField seed supports p

theorem minimal {A : Type} {seed : A → Prop} {R : (A → Prop) → A → Prop}
    (C : A → Prop) (init : ∀ p, seed p → C p)
    (closed : ∀ P p, R P p → (∀ q, P q → C q) → C p) :
    ∀ p, InField seed R p → C p := by
  intro p h
  induction h with
  | base b => exact init _ b
  | join e _ ih => exact closed _ _ e ih
-- The hypothesis noEntry tests every way of reaching an isolated content, including indirect paths.
theorem island {A : Type} {seed : A → Prop} {R : (A → Prop) → A → Prop}
    (I : A → Prop) (apart : ∀ p, seed p → ¬ I p)
    (noEntry : ∀ P p, R P p → I p → ∃ q, P q ∧ I q) :
    ∀ p, InField seed R p → ¬ I p := by
  apply minimal (fun p => ¬ I p) apart
  intro P p e ih hp
  obtain ⟨q,hq,i⟩ := noEntry P p e hp
  exact ih q hq i
-- §181. A relation to the initial field suffices here. A source such as revelation supplies no such relation by itself.
theorem contact {A : Type} {seed : A → Prop} {R : (A → Prop) → A → Prop}
    {p : A} (r : R seed p) : InField seed R p :=
  .join r (fun _ h => .base h)

/-- Three reports. An extra counting rule connects the separate stocks with the total. -/
def Reports (x y z : Nat) := x = 3 ∧ y = 2 ∧ z = 4

theorem apple_rule : Reports 3 2 4 ∧ ¬ ∃ x y z, Reports x y z ∧ z = x + y := by
  refine ⟨⟨rfl,rfl,rfl⟩, ?_⟩
  rintro ⟨_,_,_,⟨rfl,rfl,rfl⟩,h⟩
  contradiction
-- An editorial variation allows one apple to occur in both counts.
theorem shared_apple : Reports 3 2 4 ∧ 4 + (1 : Nat) = 3 + 2 := by
  exact ⟨⟨rfl,rfl,rfl⟩,rfl⟩

/-- §181. Admission leaves a separately assigned predicate unconstrained. The two assignments below are arbitrary. -/
theorem field_not_truth {A : Type} {s : A → Prop} {R : (A → Prop) → A → Prop}
    (p : A) (admitted : InField s R p) :
    ∃ f g : A → Prop, InField s R p ∧ f p ∧ ¬ g p :=
  ⟨fun _ => True,fun _ => False,admitted,trivial,id⟩

end PhilosophyLean.Aufbau.Boundary

namespace PhilosophyLean.AufbauProblems

open PhilosophyLean.Carnap

abbrev Rel (A : Type) := A → A → Prop
abbrev ClassOf (A : Type) := A → Prop

/-! V §157, PDF 102–103 (book pp. 211–212). The ordering supplies no new
empirical premise; it sharpens what follows from an explicit criterion. -/
def SameReports {A : Type} (x y : A) := ∀ p : A → Prop, p x ↔ p y

theorem reportCriterion {A : Type} (x y : A) : SameReports x y ↔ x = y := by
  constructor
  · intro h
    exact (h (fun z => x = z)).mp rfl
  · rintro rfl
    exact fun _ => Iff.rfl

/-- §157。限于旧语汇可逐句回译的新断言。若两个候选世界在旧记录上
无法区分，任意这样的扩充都不能区分它们。不预设全部科学已有译法。 -/
theorem orderingSharpensNoFact {A Q W : Type} (base : A → W → Prop)
    (upper : Q → W → Prop) (translate : Q → A)
    (faithful : ∀ q w, upper q w ↔ base (translate q) w) (x y : W)
    (same : ∀ a, base a x ↔ base a y) : ∀ q, upper q x ↔ upper q y :=
  fun q => (faithful q x).trans ((same _).trans (faithful q y).symm)

/-! §158，书页213–216。取离散的一维例。出现位置的像非空且无间隙，
既允许单点又允许整个区间。不能把个体化等同于关系上的孤立。 -/
def Region {A : Type} (coordinate : A → Nat) (kind : ClassOf A) (n : Nat) :=
  ∃ a, kind a ∧ coordinate a = n

def Connected {A : Type} (coordinate : A → Nat) (kind : ClassOf A) :=
  (∃ a, kind a) ∧ ∀ i j k, Region coordinate kind i → Region coordinate kind k →
    i ≤ j → j ≤ k → Region coordinate kind j

theorem orderRelativeIndividuality {A : Type} (hue pos : A → Nat) (brown : ClassOf A)
    (a b : A) (u : brown a) (v : brown b) (mono : ∀ x, brown x → hue x = hue a)
    (gap : Nat) (lo : pos a < gap) (hi : gap < pos b)
    (missing : ∀ x, brown x → pos x ≠ gap) : Connected hue brown ∧ ¬ Connected pos brown := by
  constructor
  · refine ⟨⟨a,u⟩,?_⟩
    rintro i j k ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ l r
    rw [mono x hx] at l
    rw [mono y hy] at r
    exact ⟨a,u,Nat.le_antisymm l r⟩
  · intro h
    obtain ⟨x,hx,e⟩ := h.2 _ gap _ ⟨a,u,rfl⟩ ⟨b,v,rfl⟩ (Nat.le_of_lt lo) (Nat.le_of_lt hi)
    exact missing x hx e

theorem sameCarrierDifferentOrders :
    Connected (fun _ : Bool => 0) (fun _ => True) ∧
    ¬ Connected (fun x : Bool => if x then 2 else 0) (fun _ => True) := by
  apply orderRelativeIndividuality (fun _ : Bool => 0) (fun x : Bool => if x then 2 else 0) (fun _ => True) false true trivial trivial (fun _ _ => rfl) 1
  · decide
  · decide
  · intro x _
    cases x <;> decide

/-! §159，书页216–220。严格同一回用 reportCriterion，代表项要指定归类准则。 -/

inductive DateName where
  | birthday
  | calendar
deriving DecidableEq

def dateDenotation : DateName → Unit
  | .birthday => ()
  | .calendar => ()

theorem differentNamesSameDenotation :
    DateName.birthday ≠ DateName.calendar ∧
    dateDenotation .birthday = dateDenotation .calendar := by
  decide

def Represents {A H : Type} (classify : A → H) (x : A) (h : H) := classify x = h

theorem representativeEquality {A H : Type} (classify : A → H) (x y : A) :
    classify x = classify y ↔ ∃ h, Represents classify x h ∧ Represents classify y h := by
  constructor
  · intro h
    exact ⟨classify x,rfl,h.symm⟩
  · rintro ⟨h,hx,hy⟩
    exact hx.trans hy.symm

theorem sameKindNeedNotSameToken :
    ∃ (classify : Bool → Unit) (x y : Bool), classify x = classify y ∧ x ≠ y := by
  exact ⟨fun _ => (),false,true,rfl,Bool.false_ne_true⟩

/-- §159 电车 c。沿用 §128 的线束模型，两个截面可都属同一束，
但非空且时间相异时，它们作为点集不同。选定线束不等于证明其唯一。 -/
theorem tramStates {I T S : Type} (path : I → T → S) (i : I) (t u : T) (ne : t ≠ u) :
    AufbauSpace.state (AufbauSpace.bundle path) t ≠
      AufbauSpace.state (AufbauSpace.bundle path) u := by
  intro h
  have here := (AufbauSpace.statesAndLines path t (t,path i t)).1.mpr ⟨i,rfl⟩
  rw [h] at here
  obtain ⟨_,e⟩ := (AufbauSpace.statesAndLines path u _).1.mp here
  exact ne (congrArg Prod.fst e)

/-- §159 电车 d。用 §148 的共同参照系。不同系统的代表项不同，
但对齐后的类满足严格替换。 -/
theorem tramObservers {I B A : Type} {base : Rel B} {loc : I → Rel A}
    (charts : ∀ i, RelationIso base (loc i)) (p q : I × A)
    (different : p.1 ≠ q.1) (paired : AufbauOthers.align charts p q) :
    p ≠ q ∧ SameReports (AufbauOthers.align charts p) (AufbauOthers.align charts q) :=
  ⟨fun h => different (congrArg Prod.fst h),
    (reportCriterion _ _).mpr ((AufbauOthers.intersubjectiveClass charts p q).2.mp paired)⟩

/-! §§160–161，书页220–223。回译与自在本质的区别。 -/

def Reduces {Q A : Type} (upper : Q → Prop) (lower : A → Prop)
    (translate : Q → A) := ∀ q, upper q ↔ lower (translate q)

theorem reductionComposes {Q A B : Type} {upper : Q → Prop} {middle : A → Prop}
    {lower : B → Prop} {f : Q → A} {g : A → B}
    (h : Reduces upper middle f) (k : Reduces middle lower g) :
    Reduces upper lower (g ∘ f) := by
  intro q
  exact (h q).trans (k (f q))

theorem sentenceCriteriaDetermineUse {Q A : Type} (upper : Q → Prop)
    (lower : A → Prop) (translate : Q → A) (h : Reduces upper lower translate)
    (q r : Q) (same : translate q = translate r) : upper q ↔ upper r := by
  rw [h q,h r,same]

theorem translationDoesNotFixInItself :
    ∃ (scientific : Unit → Prop) (inItself : Bool → Prop),
      (∀ x y : Unit, scientific x ↔ scientific y) ∧ inItself false ∧ ¬ inItself true := by
  exact ⟨fun _ => True,fun b => b = false,fun _ _ => Iff.rfl,rfl,
    Bool.false_ne_true ∘ Eq.symm⟩

/-! §162, PDF 114–116. Several order forms on one carrier do not yield several
kinds of element. -/
def diagonal {A : Type} : Rel A := Eq

theorem oneBaseManyForms :
    ∃ r s t : Rel Bool, r ≠ s ∧ s ≠ t ∧ r ≠ t := by
  refine ⟨diagonal,fun _ _ => True,fun _ _ => False,?_,?_,?_⟩
  · intro h
    have bad : (false : Bool) = true := Eq.mpr (congrFun (congrFun h false) true) trivial
    exact Bool.false_ne_true bad
  · intro h
    have bad : False := Eq.mp (congrFun (congrFun h false) false) trivial
    exact bad.elim
  · intro h
    have bad : False := Eq.mp (congrFun (congrFun h false) false) rfl
    exact bad.elim

/-- §162。同一批元素由两类边的端点呈现，合并后若每条第二类边的
两端都已在第一类中出现，则载体不增。共同基础须另给。 -/
def Incident {A : Type} (r : Rel A) (x : A) := ∃ y, r x y ∨ r y x

theorem formsDoNotAddElements {A : Type} (r s : Rel A) :
    (∀ x, Incident (fun i j => r i j ∨ s i j) x ↔ Incident r x) ↔
      ∀ x y, s x y → Incident r x ∧ Incident r y := by
  constructor
  · intro h x y e
    exact ⟨(h x).mp ⟨y,Or.inl (Or.inr e)⟩,(h y).mp ⟨x,Or.inr (Or.inr e)⟩⟩
  · intro h x
    constructor
    · rintro ⟨y,(a|b)|(c|d)⟩
      · exact ⟨y,Or.inl a⟩
      · exact (h x y b).1
      · exact ⟨y,Or.inr c⟩
      · exact (h y x d).2
    · rintro ⟨y,e|e⟩
      · exact ⟨y,Or.inl (Or.inl e)⟩
      · exact ⟨y,Or.inr (Or.inl e)⟩

/-! §163, PDF 117. Occurrence does not by logic produce an extra subject. -/
def Ego {E : Type} (experience : ClassOf E) := {e : E // experience e}

theorem egoCollectsExactly {E : Type} (experience : ClassOf E) (e : E) :
    (∃ x : Ego experience, x.1 = e) ↔ experience e := by
  constructor
  · rintro ⟨x,rfl⟩
    exact x.2
  · intro h
    exact ⟨⟨e,h⟩,rfl⟩

theorem occurrenceDoesNotEntailSubject :
    ¬ (∀ (E S : Type), Nonempty E → Nonempty S) := by
  intro h
  rcases h Unit Empty ⟨()⟩ with ⟨e⟩
  nomatch e

/-! §164, PDF 117–119. The intended object is an order to which the episode belongs
and whose form is reality-like; actuality is a further predicate. -/
def Intends {E O : Type} (belongs : E → O → Prop) (realityLike : ClassOf O)
    (e : E) (o : O) := belongs e o ∧ realityLike o

/-- 两项条件分别可缺。两个反例都在同一张归属表内。 -/
theorem intentionHasTwoConditions :
    ∃ (belongs : Bool → Bool → Prop) (kind : ClassOf Bool),
      Intends belongs kind true true ∧
      (belongs false false ∧ ¬ Intends belongs kind false false) ∧
      (kind true ∧ ¬ Intends belongs kind false true) :=
  ⟨Eq,fun b => b = true,⟨rfl,rfl⟩,
    ⟨rfl,fun h => Bool.false_ne_true h.2⟩,⟨rfl,fun h => Bool.false_ne_true h.1⟩⟩

theorem intendedNeedNotBeActual :
    ∃ (belongs : Unit → Bool → Prop) (realityLike actual : ClassOf Bool),
      Intends belongs realityLike () false ∧ ¬ actual false := by
  exact ⟨fun _ _ => True,fun _ => True,fun b => b = true,⟨trivial,trivial⟩,
    Bool.false_ne_true⟩

/-- §164。更广的关联用含有其他成分来落实。仅有隶属时，单元类仍可能。 -/
theorem membershipIsNotIdentity {E : Type} (kind : ClassOf (ClassOf E))
    (o : ClassOf E) (e : E) (h : Intends (fun x c => c x) kind e o) :
    (o ≠ fun x => x = e) ↔ ∃ x, o x ∧ x ≠ e := by
  constructor
  · intro ne
    apply Classical.byContradiction
    intro no
    apply ne
    funext x
    apply propext
    exact ⟨fun hx => Classical.byContradiction (fun k => no ⟨x,hx,k⟩),fun eq => eq.symm ▸ h.1⟩
  · rintro ⟨x,hx,ne⟩ eq
    rw [eq] at hx
    exact ne hx

/-! §165，书页228–230。知觉世界的两处赋质允许不同，时间邻接须另给。
下文是条件句的合成，合成后未必仍有邻接。物理微分方程不在此模型内。 -/
def FunctionalLaw {S : Type} (eligible : Rel S) (before after : ClassOf S) :=
  ∀ x y, eligible x y → before x → after y

def CausalLaw {S : Type} (earlier adjacent : Rel S) (before after : ClassOf S) :=
  FunctionalLaw (fun x y => earlier x y ∧ adjacent x y) before after

theorem causalIsFunctional {S : Type} (earlier adjacent : Rel S) (a b c : ClassOf S)
    (h : CausalLaw earlier adjacent a b) (k : CausalLaw earlier adjacent b c) :
    FunctionalLaw (fun x z => ∃ y, (earlier x y ∧ adjacent x y) ∧
      (earlier y z ∧ adjacent y z)) a c := by
  rintro x z ⟨y,hxy,hyz⟩ hx
  exact k y z hyz (h x y hxy hx)

/-- 0、1 两点都有实际赋值。即便要求“产生”只连结先后相邻的事件，
允许和不允许 0 产生 1 的扩充都满足该约束。 -/
theorem functionalLawLeavesProductionOpen :
    let next := fun x y : Nat => y = x+1
    let a := fun n : Nat => n = 0
    let b := fun n : Nat => n = 1
    CausalLaw (· < ·) next a b ∧ next 0 1 ∧ a 0 ∧ b 1 ∧
    ∃ p q : Rel Nat, (∀ x y, p x y → next x y) ∧ (∀ x y, q x y → next x y) ∧
      p 0 1 ∧ ¬ q 0 1 ∧ q 1 2 := by
  refine ⟨?_,rfl,rfl,rfl,fun x y => y = x+1,fun x y => y = x+1 ∧ x ≠ 0,
    fun _ _ h => h,fun _ _ h => h.1,rfl,fun h => h.2 rfl,⟨rfl,by decide⟩⟩
  intro x y h e
  exact h.2.trans (congrArg Nat.succ e)

/-! §§166–168，书页231–234。每个体验各取一个准成分。把“以后”对称地
写作任意两次，适用于可线性排序的时序。记录之外不指定映射。 -/
def ParallelComponents {E A B : Type} (left : E → A) (right : E → B) :=
  ∀ i j, left i = left j ↔ right i = right j

theorem parallelIsSymmetric {E A B : Type} (left : E → A) (right : E → B) :
    ParallelComponents left right ↔ ParallelComponents right left :=
  ⟨fun h i j => (h i j).symm,fun h i j => (h i j).symm⟩

/-- 补全原先 parallelSeries 的逆向。 -/
theorem pairCriterion {E A B : Type} (l : E → A) (r : E → B) :
    ParallelComponents l r ↔ Aufbau.SingleValued (Aufbau.Cooccurs l r) ∧
      Aufbau.SingleValued (Aufbau.Cooccurs r l) := by
  refine ⟨Aufbau.parallelSeries l r,?_⟩
  rintro ⟨f,g⟩ i j
  exact ⟨fun h => f _ _ _ ⟨i,rfl,rfl⟩ ⟨j,h.symm,rfl⟩,
    fun h => g _ _ _ ⟨i,rfl,rfl⟩ ⟨j,h.symm,rfl⟩⟩

theorem simultaneousFails :
    (∀ i : Bool, ∃ a b, (fun _ : Bool => ()) i = a ∧ id i = b) ∧
    ¬ ParallelComponents (fun _ : Bool => ()) id :=
  ⟨fun i => ⟨(),i,rfl,rfl⟩,fun h => Bool.false_ne_true ((h false true).mp rfl)⟩

open PhilosophyLean.AufbauOthers in
theorem pairedReadouts {E A B : Type} (l : E → A) (r : E → B) :
    ParallelComponents l r ↔
      (∃ f : recorded l → B, ∀ e, f (occurrence l e) = r e) ∧
      (∃ g : recorded r → A, ∀ e, g (occurrence r e) = l e) := by
  rw [functionalDependence, functionalDependence]
  exact ⟨fun h => ⟨fun x y => (h x y).mp,fun x y => (h x y).mpr⟩,
    fun h x y => ⟨h.1 x y,h.2 x y⟩⟩

/-- §167 的单向归属给出一向的重复。倒向所需的区别力只限实际出现的身体记录。 -/
theorem otherMindParallelByConstruction {E B P : Type} (body : E → B) (report : B → P) :
    ParallelComponents body (report ∘ body) ↔
      ∀ x y : AufbauOthers.recorded body, report x.val = report y.val → x = y := by
  constructor
  · rintro h ⟨_,i,rfl⟩ ⟨_,j,rfl⟩ e
    exact Subtype.eq ((h i j).mpr e)
  · intro h i j
    exact ⟨fun e => congrArg report e,fun e =>
      congrArg Subtype.val (h (AufbauOthers.occurrence body i) (AufbauOthers.occurrence body j) e)⟩

theorem sameReportSameAscription :
    (∀ x y : Bool, x = y → (fun _ : Bool => ()) x = (fun _ : Bool => ()) y) ∧
      ¬ ParallelComponents (id : Bool → Bool) (fun _ => ()) :=
  ⟨fun _ _ _ => rfl,fun h => simultaneousFails.2 ((parallelIsSymmetric _ _).mp h)⟩

/-- 可用于构造实际物的与否是另一个分类。固定同一配对表，三种用法
（均可、均不可、仅一列可）均可赋值。没有声称同一现实经验能任意改类。 -/
theorem useIsAdditional {E A B : Type} (l : E → A) (r : E → B)
    (h : ParallelComponents l r) (i : E) (u v : Prop) :
    ∃ (p : ClassOf A) (q : ClassOf B),
      (∀ x y, l x = l y → (p (l x) ↔ p (l y))) ∧
      (∀ x y, r x = r y → (q (r x) ↔ q (r y))) ∧
      ∀ j, (p (l j) ↔ (l j = l i ∧ u)) ∧ (q (r j) ↔ (l j = l i ∧ v)) := by
  refine ⟨fun a => a = l i ∧ u,fun b => b = r i ∧ v,?_,?_,?_⟩
  · intro x y e
    rw [e]
  · intro x y e
    rw [e]
  · intro j
    exact ⟨Iff.rfl,and_congr (h j i).symm Iff.rfl⟩

/-! §169, PDF 125–127. A shared functional record leaves a two-valued metaphysical
interpretation open. -/
def SameObservations {W M : Type} (observe : M → W) (x y : M) := observe x = observe y

theorem oneRecordTwoInterpretations :
    ∃ (observe : Bool → Unit),
      SameObservations observe false true ∧ false ≠ true := by
  exact ⟨fun _ => (),rfl,Bool.false_ne_true⟩

theorem functionalAnswerDoesNotChooseGround :
    ¬ (∀ (W M : Type) (observe : M → W) (x y : M),
      SameObservations observe x y → x = y) := by
  intro h
  exact Bool.false_ne_true (h Unit Bool (fun _ => ()) false true rfl)


/-- §169 末 Dingler。周期延迟是充分条件。二相交替列延迟一拍仍
双向重现，但在每个时刻均异相。故不可把“周期”直接读成同步。 -/
theorem periodDelay {A : Type} (s : Nat → A) (p : Nat)
    (period : ∀ t, s (t+p) = s t) (k : Nat) :
    ∀ t, s (t+k*p) = s t := by
  induction k with
  | zero => intro t; simp
  | succ k ih =>
    intro t
    rw [Nat.succ_mul,← Nat.add_assoc,period,ih]

theorem phaseShift :
    let s := fun t : Nat => t % 2
    (∀ t, s (t+2) = s t) ∧ ParallelComponents s (fun t => s (t+1)) ∧
      (∀ t, s (t+1) ≠ s t) := by
  dsimp [ParallelComponents]
  exact ⟨by intro t; omega,by intro i j; omega,by intro t; omega⟩

end PhilosophyLean.AufbauProblems

namespace PhilosophyLean.AufbauProblems

/- §168，书页234。马形和“一种马色”。把色名归并会不会使两列平行，
取决于哪些事件被识别为有同一形。原文未指定“马色”是具体色调还是一组色调。 -/
theorem regrouping {E F C : Type} (shape : E → F) (colour : E → C) :
    (∃ label : AufbauOthers.recorded colour → F,
      ParallelComponents shape (fun i => label (AufbauOthers.occurrence colour i))) ↔
      ∀ i j, colour i = colour j → shape i = shape j := by
  constructor
  · rintro ⟨label,h⟩ i j e
    exact (h i j).mpr (congrArg label (Subtype.eq e))
  · intro h
    obtain ⟨label,reads⟩ := (AufbauOthers.functionalDependence colour shape).mpr h
    refine ⟨label,fun i j => ?_⟩
    dsimp only
    rw [reads i, reads j]

/-- 一类马形可配两种毛色，在粗分类中保留另一类形、另一类色。
若马与另一类形还共享确切色调，单靠合并色名不再够用。 -/
inductive Sighting where
  | bayHorse | greyHorse | other
deriving DecidableEq

open Sighting

def horseShape : Sighting → Bool
  | other => false
  | _ => true

def sharedShade : Sighting → Bool
  | bayHorse => false
  | _ => true

theorem horseColours :
    (∀ i, horseShape i = true → i = bayHorse ∨ i = greyHorse) ∧
    ¬ ParallelComponents horseShape id ∧
    (∃ regroup : AufbauOthers.recorded (id : Sighting → Sighting) → Bool,
      ParallelComponents horseShape (fun i => regroup (AufbauOthers.occurrence id i))) ∧
    ¬ (∃ regroup : AufbauOthers.recorded sharedShade → Bool,
      ParallelComponents horseShape (fun i => regroup (AufbauOthers.occurrence sharedShade i))) := by
  refine ⟨?_,?_,(regrouping horseShape id).mpr (fun _ _ h => congrArg horseShape h),?_⟩
  · intro i
    cases i <;> decide
  · intro h
    have bad : bayHorse = greyHorse := (h bayHorse greyHorse).mp rfl
    cases bad
  · intro h
    have bad := (regrouping horseShape sharedShade).mp h greyHorse other rfl
    cases bad

/-- 若原表已有双向复现，单方面合并其中一列恰在已出现的值没有
被合并时保留它。这是对配对关系本身的约束。 -/
theorem parallelUnderCoding {E A B C : Type} (l : E → A) (r : E → B)
    (code : B → C) (h : ParallelComponents l r) :
    ParallelComponents l (code ∘ r) ↔
      ∀ x y : AufbauOthers.recorded r, code x.val = code y.val → x = y := by
  rw [← otherMindParallelByConstruction]
  exact ⟨fun k i j => (h i j).symm.trans (k i j),
    fun k i j => (h i j).trans (k i j)⟩

end PhilosophyLean.AufbauProblems

namespace PhilosophyLean.TractatusProjection
-- 4.013–4.0141 的规则见 Passages.Projection。以下从规则转向记录保留哪些区别这一附加问题。
open PhilosophyLean.Wittgenstein PhilosophyLean.Tractatus
open PhilosophyLean.TractatusAnalysis PhilosophyLean.TractatusOperations

variable {S A B C I O W : Type}

/-! C35。4.013 提到升降号也能表出它们应表的东西。4.0141 随后说明谱和刻纹怎样依规则相通。
这里给每一场合 s 指定记录 e s 和希望读出的资料 m s。任一读法只在实际记录上须给出结果。
读法存在还未说明它是否为原先的投射规则，见 RevisitLanguage.recoverableByAnotherRule。 -/
def recoverable (e : S → A) (m : S → B) :=
  ∃ read : A → Option B, ∀ s, read (e s) = some (m s)

theorem usableRule (e : S → A) (m : S → B) :
    recoverable e m ↔ ∀ s t, e s = e t → m s = m t := by
  constructor
  · rintro ⟨read,r⟩ s t h
    exact Option.some.inj ((r s).symm.trans ((congrArg read h).trans (r t)))
  · intro h
    letI := Classical.propDecidable
    let dec := fun a => if v : ∃ s, e s = a then some (m (Classical.choose v)) else none
    refine ⟨dec,fun s => ?_⟩
    have p : ∃ t, e t = e s := ⟨s,rfl⟩
    simp only [dec,dif_pos p]
    exact congrArg some (h _ _ (Classical.choose_spec p))

-- C36。已假定两种记录各自能读出作品。要求二者逐项互相复原时，只需再比较同一作品内的差别。
theorem discAndScore (disc : S → A) (score : S → B) (music : S → C)
    (d : recoverable disc music) (s : recoverable score music) :
    (recoverable disc score ∧ recoverable score disc) ↔
      ∀ x y, music x = music y → (disc x = disc y ↔ score x = score y) := by
  rw [usableRule,usableRule]
  exact ⟨fun ⟨f,g⟩ x y _ => ⟨f x y,g x y⟩, fun h =>
    ⟨fun x y e => (h x y ((usableRule _ _).mp d x y e)).mp e,
     fun x y e => (h x y ((usableRule _ _).mp s x y e)).mpr e⟩⟩
-- C37。自拟两种写法。第二坐标是另加的原稿标记，按规则重写乐谱的任务仍可完成。
theorem oneWorkTwoSpellings :
    let disc := fun p : Bool × Bool => p.1
    recoverable disc Prod.fst ∧ recoverable id (Prod.fst : Bool × Bool → Bool) ∧
    ¬ recoverable disc id := by
  intro disc
  rw [usableRule,usableRule,usableRule]
  exact ⟨fun _ _ h => h,fun _ _ h => congrArg Prod.fst h,
    fun h => Bool.false_ne_true (congrArg Prod.snd (h (false,false) (false,true) rfl))⟩

/-! 4.023–4.0311 解释命题如何借名字的配置表现事态。以下另问能否由真值反求名称的指派。
各个世界的索引已固定。P 表示容许使用的已解释二元句式。
agreementOnForm 比较哪些式子是重言式，这里逐行比较一切式子的真值。 -/
def sees (w : W → A → Bool) (f g : I → A) :=
  ∀ u p, eval (w u) (recode f p) = eval (w u) (recode g p)

theorem compareAtComponents (w : W → A → Bool) (f g : I → A) :
    sees w f g ↔ ∀ u i, w u (f i) = w u (g i) := by
  refine ⟨fun h u i => h u (.atom i),?_⟩
  intro h u p
  exact (projectionTruth f (w u) (fun i => w u (g i)) (h u) p).trans
    (projectionTruth g (w u) _ (fun _ => rfl) p).symm

theorem projectionTest (w : W → A → Bool) :
    (∀ f g : Unit → A, sees w f g → f = g) ↔
    ∀ a b, (∀ u, w u a = w u b) → a = b := by
  constructor
  · intro h a b eq
    exact congrFun (h (fun _ => a) (fun _ => b)
      ((compareAtComponents _ _ _).mpr (fun u _ => eq u))) ()
  · intro h f g same
    exact funext (fun i => h _ _ (fun u => (compareAtComponents _ _ _).mp same u i))

theorem recoverNames (w : W → O × O → Bool) (P : I → S × S)
    (covers : ∀ s, ∃ i, (P i).1 = s ∨ (P i).2 = s)
    (sep : ∀ a b, (∀ u, w u a = w u b) → a = b)
    (f g : S → O) (h : sees w (pairMap f ∘ P) (pairMap g ∘ P)) : f = g := by
  funext s
  obtain ⟨i,hi⟩ := covers s
  have eq := sep _ _ (fun u => (compareAtComponents _ _ _).mp h u i)
  rcases hi with rfl|rfl
  · exact congrArg Prod.fst eq
  · exact congrArg Prod.snd eq

-- 即使两个名字在每处都可用，且所有原子都有真有假，逐行同值仍可能不够。
theorem symmetricWorlds :
    let w := fun u a : Bool × Bool => if a.1 = a.2 then u.1 else u.2
    (∀ a, (∃ u, w u a = true) ∧ (∃ u, w u a = false)) ∧
    sees w (pairMap id) (pairMap Bool.not) ∧ (id : Bool → Bool) ≠ Bool.not := by
  intro w
  refine ⟨fun a => ⟨⟨(true,true),by simp [w]⟩,⟨(false,false),by simp [w]⟩⟩,
    (compareAtComponents _ _ _).mpr ?_,fun h => Bool.false_ne_true (congrFun h false)⟩
  rintro u ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem fullWorlds [DecidableEq O] (P : I → S × S)
    (covers : ∀ s, ∃ i, (P i).1 = s ∨ (P i).2 = s)
    (f g : S → O) (h : sees id (pairMap f ∘ P) (pairMap g ∘ P)) : f = g := by
  apply recoverNames id P covers _ f g h
  intro a b eq
  exact of_decide_eq_true ((eq (fun p => decide (p = b))).trans (decide_eq_true rfl))

-- 4.023 的末句。在假世界中仍有推论，且结论可真可假。
theorem falseAntecedent :
    let p : Formula Bool := .atom false
    let q : Formula Bool := .atom true
    Consequence [both p q] p ∧
    (∃ u, ¬ Ground (both p q) u ∧ Ground p u) ∧
    (∃ u, ¬ Ground (both p q) u ∧ ¬ Ground p u) := by
  intro p q
  exact ⟨fun w h => ((bothGround _ _ _).mp h.1).1,
     ⟨Bool.not,Bool.false_ne_true,rfl⟩,⟨id,Bool.false_ne_true,Bool.false_ne_true⟩⟩

/-! 4.032–4.0412。ambulo 的两种局部替换只在一个起点上检验。
增加的全局条件是任意两个构形都有不同的读法。 -/
theorem stemEnding :
    let sense := fun p : Bool × Bool => xor p.1 p.2
    sense (false,false) ≠ sense (true,false) ∧
    sense (false,false) ≠ sense (false,true) ∧ ¬ recoverable sense id := by
  intro sense
  rw [usableRule]
  exact ⟨Bool.false_ne_true,Bool.false_ne_true,
    fun h => Bool.false_ne_true (congrArg Prod.fst (h (false,false) (true,true) rfl))⟩

-- 4.0411。删去量化对象、否定与全称的辖域或变项同一性，各使两种
-- 读法只剩一种写法。这里的两个位置和否定例为检验而添。
theorem threeLosses :
    let relation := fun x _ : Bool => x = false
    let pred := fun x : Bool => x = false
    (¬ (∀ x, relation x false) ∧ (∀ y, relation false y)) ∧
    (¬ (∀ x, pred x) ∧ ¬ (∀ x, ¬ pred x)) ∧
    ((∀ x : Bool, x = x) ∧ ¬ (∀ x y : Bool, x = y)) := by
  intro relation pred
  exact ⟨⟨fun h => Bool.false_ne_true (h true).symm,fun _ => rfl⟩,
    ⟨fun h => Bool.false_ne_true (h true).symm,fun h => h false rfl⟩,
    ⟨fun _ => rfl,fun h => Bool.false_ne_true (h false true)⟩⟩

-- 把第三项从两个位置推广到任意位置。所有关系的全称读法相同，恰好
-- 当代入范围相同。回接 3.315 的取值和 4.1211 的推论检验。
def universal (slot : I → A) (r : (I → Bool) → Prop) :=
  ∀ v : A → Bool, r (fun i => v (slot i))

theorem enoughMarks [DecidableEq A] [DecidableEq B] (s : I → A) (t : I → B) :
    (∀ r, universal s r ↔ universal t r) ↔
    ∀ p, Valid (recode s p) ↔ Valid (recode t p) := by
  rw [← variablePattern]
  have extend {D : Type} (u : I → D) (r : (I → Bool) → Prop) :
      universal u r ↔ ∀ x, fills u x → r x := by
    constructor
    · rintro h x ⟨v,hv⟩
      exact (funext hv : (fun i => v (u i)) = x) ▸ h v
    · exact fun h v => h _ ⟨v,fun _ => rfl⟩
  constructor
  · intro h x
    have a : universal s (fills s) := fun v => ⟨v,fun _ => rfl⟩
    have b : universal t (fills t) := fun v => ⟨v,fun _ => rfl⟩
    exact ⟨(extend _ _).mp ((h _).mpr b) x,(extend _ _).mp ((h _).mp a) x⟩
  · intro h r
    rw [extend,extend]
    exact ⟨fun g x hx => g x ((h x).mpr hx),fun g x hx => g x ((h x).mp hx)⟩

/-! 4.062–4.0641。改约定把一个旧式 p 读成其否定，在任意真值语境中
一致代入。若把原来每个句子的结果一律翻转，析取便无法照旧处理。 -/
theorem newUsage (p : Formula A) (w : A → Bool) (c : Formula Unit) :
    eval w (plug (fun _ => .neg p) c) = eval (fun _ => !eval w p) c ∧
    (Ground (.neg p) w ↔ ¬ Ground p w) ∧
    eval w (.neg (.neg p)) = eval w p := by
  refine ⟨plugTruth _ _ _,?_⟩
  unfold Ground
  simp [eval]

theorem noGlobalFlip (w : A → Bool) (p : Formula A) :
    ¬ ∃ v : A → Bool, ∀ q, eval v q = !eval w q := by
  rintro ⟨v,h⟩
  obtain ⟨g,_⟩ := extremes p
  have e := h (.disj p (.neg p))
  rw [show eval v _ = true from g v,show eval w _ = true from g w] at e
  contradiction

end PhilosophyLean.TractatusProjection

namespace PhilosophyLean.AufbauReality

open PhilosophyLean.Wittgenstein PhilosophyLean.Aufbau PhilosophyLean.AufbauSpace

variable {A P Q W E M G B : Type}

/-! §§170–171，书页 237–239。固定候选物在总系统中的位置，只考察一个
性质通道。各点未记值时允许补入。世界线束和位置合法性留给上一步。 -/
def extendsData (d : P → Option Q) (f : P → Q) := ∀ p, admissible (d p) (f p)

theorem commonExtension (old part : P → Option Q) (defaultValue : Q) :
    (∃ f, extendsData old f ∧ extendsData part f) ↔
    ∀ p a b, old p = some a → part p = some b → a = b := by
  constructor
  · rintro ⟨f,u,v⟩ p a b ha hb
    have x := u p
    have y := v p
    simp [admissible,ha,hb] at x y
    exact x.trans y.symm
  · intro ok
    let f := fun p => (old p).getD ((part p).getD defaultValue)
    refine ⟨f,fun p => ?_,fun p => ?_⟩
    · cases h : old p <;> simp [admissible,f,h]
    · cases h : part p with
      | none => exact Or.inl rfl
      | some q =>
        cases k : old p with
        | none => exact Or.inr (by simp [f,k,h])
        | some a => exact Or.inr (by simp [f,k,h,ok p a q k h])

-- §136 的时片决定全历程是可能的额外约束。两个时刻各自可实现仍未必共存。
theorem twoInstants :
    let law := fun f : Bool × Unit → Bool => f (false,()) = f (true,())
    let atTime := fun t (p : Bool × Unit) => if p.1 = t then some t else none
    determined law false ∧
    (∀ t, ∃ f, law f ∧ extendsData (atTime t) f) ∧
    (∃ f, extendsData (atTime false) f ∧ extendsData (atTime true) f) ∧
    ¬ ∃ f, law f ∧ extendsData (atTime false) f ∧ extendsData (atTime true) f := by
  intro law atTime
  have read (t) (f) (h : extendsData (atTime t) f) : t = f (t,()) := by
    simpa [admissible,atTime] using h (t,())
  refine ⟨?_,fun t => ⟨fun _ => t,rfl,fun p => ?_⟩,
    (commonExtension _ _ false).mpr ?_,?_⟩
  · intro f g hf hg e
    have s : f (false,()) = g (false,()) := congrFun e ()
    funext ⟨t,u⟩
    cases u
    cases t
    · exact s
    · exact Eq.trans (Eq.symm hf) (s.trans hg)
  · by_cases h : p.1 = t <;> simp [atTime,admissible,h]
  · rintro ⟨t,u⟩ a b
    cases t <;> simp [atTime]
  · rintro ⟨f,h,u,v⟩
    exact Bool.false_ne_true ((read _ f u).trans (Eq.trans h (read _ f v).symm))

def psychic (own : M → Prop) (body : B → Prop) (gesture : B → A → Prop)
    (expression : A → M → Prop) (m : M) :=
  own m ∨ ∃ b, body b ∧ Attributed gesture expression b m

-- 只限已具有心理内部结构的候选项。若归属只由表现建立，每个人的对应
-- 在本次截面内只取一个动作及其解释。并不要求每个动作都能找到解释。
theorem otherRoute (own : M → Prop) (body : B → Prop)
    (gesture : B → A → Prop) (expression : A → M → Prop)
    (hg : SingleValued gesture) (he : SingleValued expression)
    (m n : M) (outside : ¬ own m) (one : ∀ b c, body b → body c → b = c)
    (observed : ∃ c, body c ∧ Attributed gesture expression c n) :
    psychic own body gesture expression m ↔ m = n := by
  obtain ⟨c,hc,k⟩ := observed
  constructor
  · rintro (h|⟨b,hb,g⟩)
    · exact False.elim (outside h)
    · have e := one b c hb hc
      subst b
      exact uniqueAttribution hg he c m n g k
  · rintro rfl
    exact Or.inr ⟨c,hc,k⟩

-- 将“它的表现属于现实的心理对象”读为全部，并另要求有表现。
def primary (r : G → M → Prop) (actual : M → Prop) (g : G) :=
  (∃ m, r g m) ∧ ∀ m, r g m → actual m

theorem manifestationGap :
    let actual := fun m : Bool => m = true
    let r := fun _ : Unit => fun _ : Bool => True
    (∃ m, r () m ∧ actual m) ∧ ¬ primary r actual () ∧
    (∀ m, False → actual m) ∧ ¬ primary (fun _ : Unit => fun _ : Bool => False) actual () := by
  intro actual r
  exact ⟨⟨true,trivial,rfl⟩,fun h => Bool.false_ne_true (h.2 false trivial),
    fun _ h => h.elim,fun h => h.1.elim fun _ e => e⟩

/-! §§172–174。逐世界可二分与依据已有证据断定其中一支不等价。 -/
theorem eligibilityBeforeDecision :
    let kind := fun _ : Unit => True
    let system := fun w : Bool => fun _ : Unit => w = true
    (∀ w, EmpiricalReal kind (system w) () ∨ EmpiricalUnreal kind (system w) ()) ∧
    ¬ ((∀ w, EmpiricalReal kind (system w) ()) ∨
       (∀ w, EmpiricalUnreal kind (system w) ())) := by
  intro kind system
  exact ⟨fun w => (eligibility kind (system w) () (inferInstanceAs (Decidable (w = true)))).mp trivial,
    fun h => h.elim (fun g => Bool.false_ne_true (g false).2) (fun g => (g true).2 rfl)⟩

-- 两条划界在系统内的现实者上相同。能否向系统外类推，取决于内外
-- 是否有足够相应的实例。form 依照选定的类别判准，不是单纯的逻辑级数。
theorem transferBoundary (inside : A → Prop) (form : A → B)
    (samples : ∀ x, ∃ y, inside y ∧ form y = form x)
    (u v : B → Prop)
    (same : ∀ x, EmpiricalReal (u ∘ form) inside x ↔ EmpiricalReal (v ∘ form) inside x) :
    ∀ x, u (form x) ↔ v (form x) := by
  intro x
  obtain ⟨y,hy,e⟩ := samples x
  rw [← e]
  exact ⟨fun h => ((same y).mp ⟨h,hy⟩).1,fun h => ((same y).mpr ⟨h,hy⟩).1⟩

theorem boundaryNotForced :
    let inside := fun x : Bool => x = true
    let broad := fun _ : Bool => True
    (∀ x, EmpiricalReal broad inside x ↔ EmpiricalReal inside inside x) ∧
    EmpiricalUnreal broad inside false ∧ ¬ EmpiricalUnreal inside inside false := by
  intro inside broad
  exact ⟨fun _ => ⟨fun h => ⟨h.2,h.2⟩,fun h => ⟨trivial,h.2⟩⟩,
    ⟨trivial,Bool.false_ne_true⟩,fun h => h.2 h.1⟩

/-! §§175–178。false 指手中物，true 指月坑。区别改变的结果和
在没有身体因果链时仅凭愿望发生的改变。 -/
theorem wishAndReach :
    let change := fun x : Bool => x = false
    let chain := fun x : Bool => x = false
    (¬ (∀ x, ¬ change x)) ∧ (¬ (∀ x, change x)) ∧
    (∀ x, ¬ chain x → ¬ change x) ∧ (∃ x, change x ∧ chain x) := by
  intro change chain
  exact ⟨fun h => h false rfl,fun h => Bool.false_ne_true (h true).symm,
    fun _ h => h,⟨false,rfl,rfl⟩⟩

-- 取三个否定或肯定地表态的立场，另允许只谈共同材料。承诺是部分赋值，
-- 相容是在双方都表态处不抵触。未表态不读成否定。
def compatible (a b : A → Option Bool) :=
  ∀ i x y, a i = some x → b i = some y → x = y

def stance (facts : A → Bool) (extra : B → Option Bool) : Sum A B → Option Bool
  | .inl x => some (facts x)
  | .inr y => extra y

theorem neutralAndDisagreement (facts : A → Bool) (u v : B → Option Bool)
    (b : B) (yes : u b = some true) (no : v b = some false) :
    compatible (stance facts (fun _ => none)) (stance facts u) ∧
    compatible (stance facts (fun _ => none)) (stance facts v) ∧
    ¬ compatible (stance facts u) (stance facts v) := by
  have join (k : B → Option Bool) :
      compatible (stance facts (fun _ => none)) (stance facts k) := by
    rintro (a|j) x y h k'
    · exact Option.some.inj (h.symm.trans k')
    · cases h
  exact ⟨join u,join v,fun h => Bool.false_ne_true (h (.inr b) true false yes no).symm⟩

theorem enrichBasis {base : Vocabulary W A} {richer : Vocabulary W B}
    {test : Vocabulary W Q} (d : Constitution richer base) (u v : W)
    (same : ∀ a, base u a = base v a) (q : Q) (diff : test u q ≠ test v q) :
    ¬ ReducibleTo test richer := by
  intro h
  exact obstruction same q diff (reductionTransitive h (yieldsReduction d))

/-! §§179–180。给每一问句和有限量化域构造一份够用的底层资料清单。
清单允许重复，也未求最短。 -/
def supports (rows : List E) (q : Query A E) (s : List A) :=
  ∀ u v : A → Bool, (∀ a, a ∈ s → u a = v a) → answers rows u q = answers rows v q

theorem collect (rows : List E) (q : Query A E) : ∃ s, supports rows q s := by
  induction q with
  | matrix p =>
    induction p with
    | atom a => exact ⟨[a],fun _ _ h => h a (by simp)⟩
    | neg p h =>
      obtain ⟨s,k⟩ := h
      exact ⟨s,fun u v e => congrArg Bool.not (k u v e)⟩
    | disj p r h g | nor p r h g =>
      obtain ⟨s,k⟩ := h
      obtain ⟨t,l⟩ := g
      refine ⟨s ++ t,fun u v e => ?_⟩
      have a : eval u p = eval v p := k u v (fun i h => e i (List.mem_append_of_mem_left _ h))
      have b : eval u r = eval v r := l u v (fun i h => e i (List.mem_append_of_mem_right _ h))
      simp only [answers,eval,a,b]
  | neg p h =>
    obtain ⟨s,k⟩ := h
    exact ⟨s,fun u v e => congrArg Bool.not (k u v e)⟩
  | conj p r h g =>
    obtain ⟨s,k⟩ := h
    obtain ⟨t,l⟩ := g
    refine ⟨s ++ t,fun u v e => ?_⟩
    rw [answers,answers,k u v (fun i h => e i (List.mem_append_of_mem_left _ h)),l u v (fun i h => e i (List.mem_append_of_mem_right _ h))]
  | every f h =>
    have aux (es : List E) : ∃ s : List A, ∀ x, x ∈ es → supports rows (f x) s := by
      induction es with
      | nil => exact ⟨[],by simp⟩
      | cons x xs ih =>
        obtain ⟨s,k⟩ := h x
        obtain ⟨t,l⟩ := ih
        refine ⟨s ++ t,?_⟩
        intro y hy u v e
        rcases List.mem_cons.mp hy with rfl|z
        · exact k u v (fun i h => e i (List.mem_append_of_mem_left _ h))
        · exact l y z u v (fun i h => e i (List.mem_append_of_mem_right _ h))
    obtain ⟨s,k⟩ := aux rows
    refine ⟨s,fun u v e => ?_⟩
    apply Bool.eq_iff_iff.mpr
    simp only [answers,List.all_eq_true]
    exact forall_congr' fun x => forall_congr' fun hx => iff_of_eq (congrArg (· = true) (k x hx u v e))

theorem finiteEvidence {high : Vocabulary W B} {base : Vocabulary W A}
    (d : Constitution high base) (c : Census E) (q : Query B E) :
    ∃ s : List A, ∀ u v, (∀ i, i ∈ s → base u i = base v i) →
      (holds (high u) q ↔ holds (high v) q) := by
  obtain ⟨s,h⟩ := collect c.rows (lowerQuery d.rule q)
  refine ⟨s,fun u v e => ?_⟩
  rw [← queryPreserved d u,← queryPreserved d v,← finiteAnswer c,← finiteAnswer c,h _ _ e]

theorem infiniteEvidence :
    ¬ ∃ s : List Nat, ∀ u v : Nat → Bool, (∀ i, i ∈ s → u i = v i) →
      ((∃ i, u i = true) ↔ (∃ i, v i = true)) := by
  rintro ⟨s,h⟩
  have bound (xs : List Nat) : ∃ n, ∀ i, i ∈ xs → i < n := by
    induction xs with
    | nil => exact ⟨0,by simp⟩
    | cons x xs ih =>
      obtain ⟨n,hn⟩ := ih
      refine ⟨n+x+1,?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|e
      · omega
      · have := hn i e
        omega
  obtain ⟨n,k⟩ := bound s
  obtain ⟨_,bad⟩ := (h (fun _ => false) (fun i => decide (i = n))
    (fun i hi => by simp [Nat.ne_of_lt (k i hi)])).mpr ⟨n,by simp⟩
  contradiction

/-! §181 的共同起点是双方承认属于知识领域的内容，经验报告只是一个选例。
以下把依赖限于单项之间的链。三条报告合起来才有的抵触见 Boundary.InField 和 RevisitLanguage.Apples。 -/
def fieldOf (start : A → Prop) (rel : Rel A) (a : A) :=
  start a ∨ ∃ s, start s ∧ Chain rel s a

theorem leastDomain (start : A → Prop) (rel : Rel A) (a : A) :
    fieldOf start rel a ↔
    ∀ k : A → Prop, Included start k → (∀ x y, k x → rel x y → k y) → k a := by
  constructor
  · intro h k initial step
    rcases h with u|⟨s,v,path⟩
    · exact initial _ u
    have advance {x y} (p : Chain rel x y) : k x → k y := by
      induction p with
      | one e => exact fun hx => step _ _ hx e
      | join _ _ u v => exact fun hx => v (u hx)
    exact advance path (initial _ v)
  · intro h
    apply h (fieldOf start rel) (fun _ m => Or.inl m)
    rintro x y (u|⟨s,m,p⟩) e
    · exact Or.inr ⟨x,u,.one e⟩
    · exact Or.inr ⟨s,m,.join p (.one e)⟩

theorem noDirectLink :
    let seed := fun n : Nat => n = 0
    let link := fun x y : Nat => x + 1 = y
    ¬ link 0 2 ∧ fieldOf seed link 2 := by
  intro seed link
  exact ⟨by decide,.inr ⟨0,rfl,.join (y := 1) (.one rfl) (.one rfl)⟩⟩
-- §181 的例子按相加计数。这里另允许两份清单重叠，检验合计为四所需的重叠数。
theorem apples (shared : Nat) (bound : shared ≤ 2) :
    (3 + 2 = 4 + shared ↔ shared = 1) ∧
    ((3 + 2 : Nat) - shared = 5 ↔ shared = 0) := by omega

-- §183 问对死亡的生物学回答怎样关系到承受丧亲之痛。此处只用行动与条件各一位，
-- 检验知道某种做法有效能否保证已经实行。原文把能否总是克服生活困难的问题留待讨论。
theorem answerAndAct (c : Census E) :
    let effective := fun a b : Bool => a && b
    let v := fun a b : Bool => fun i : Bool => if i then b else a
    (∀ a b q, answers c.rows (v a b) q = true ↔ holds (v a b) q) ∧
    (∃ a b, v a b true = true ∧ effective a b = false ∧ effective (!a) b = true) ∧
    (∃ b, ∀ a, effective a b = false) := by
  intro effective v
  exact ⟨fun a b q => finiteAnswer c (v a b) q,⟨false,true,rfl,rfl,rfl⟩,⟨false,by simp [effective]⟩⟩

end PhilosophyLean.AufbauReality
