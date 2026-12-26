namespace Recheck.SpinozaStudy

/-- 《伦理学》IIIp4、8。固定同一物。alive n 表示在第 n 次观察时存在，
    hit n 表示从本次到下次有外在的毁坏作用。将时间离散化是检验所加。
    若到某次观察为止曾不在，则首次消失前的一步必有外在作用。
    只用了无外来毁坏便延续，未假定一受外力即灭亡。 -/
theorem firstInterruption (alive hit : Nat → Prop) (initial : alive 0)
    (persist : ∀ n, alive n → ¬ hit n → alive (n + 1)) (t : Nat) :
    (∀ j, j ≤ t → alive j) ∨
    ∃ n, n < t ∧ (∀ j, j ≤ n → alive j) ∧ hit n ∧ ¬ alive (n + 1) := by
  induction t with
  | zero =>
    left
    intro j hj
    have : j = 0 := by omega
    exact this.symm ▸ initial
  | succ t ih =>
    rcases ih with before | ⟨n,lt,prior,external,stop⟩
    · by_cases next : alive (t + 1)
      · left
        intro j hj
        by_cases eq : j = t + 1
        · exact eq.symm ▸ next
        · exact before j (by omega)
      · right
        refine ⟨t,Nat.lt_succ_self t,before,?_,next⟩
        exact Classical.byContradiction (fun noHit =>
          next (persist t (before t (Nat.le_refl _)) noHit))
    · exact Or.inr ⟨n,by omega,prior,external,stop⟩

/-- 《伦理学》IVp72 附释。P 是人，C 是缔约场合，party 记谁参加。
    urgent p c 表示 p 在 c 面临眼前的死险且可借失信脱险。
    advise p c 只记一条准则是否在此劝 p 行诈，不记他实际上怎样做。
    允许一切遵守该条件的准则。检验从“各人在这个条件下”到
    “每次可缔约时至少有一位当事人被劝行诈”另需什么。 -/
theorem adviceAtEveryPact {P C : Type} (possible : C → Prop)
    (party urgent : P → C → Prop) :
    (∀ advise : P → C → Prop,
      (∀ p c, party p c → urgent p c → advise p c) →
        ∀ c, possible c → ∃ p, party p c ∧ advise p c) ↔
    (∀ c, possible c → ∃ p, party p c ∧ urgent p c) := by
  constructor
  · intro all
    exact all urgent (fun _ _ _ h => h)
  · intro covered advise rule c hc
    obtain ⟨p,member,need⟩ := covered c hc
    exact ⟨p,member,rule p c member need⟩

/-- 同一批人、两种场合。危急时每位都受劝，另一次没有一位受劝。
    以此单查全称命题的范围。它不评断危急时的劝告是否合乎理性。 -/
theorem distinctOccasions {P : Type} (witness : P) :
    ∃ urgent advise : P → Bool → Prop,
      (∀ p c, urgent p c → advise p c) ∧
      (∀ p, urgent p true ∧ advise p true) ∧
      (∀ p, ¬ urgent p false ∧ ¬ advise p false) ∧
      (∃ p c, advise p c) ∧ ¬ (∀ c, ∃ p, advise p c) := by
  refine ⟨fun _ c => c = true, fun _ c => c = true, fun _ _ => id,
    fun _ => ⟨rfl,rfl⟩, fun _ => ⟨Bool.false_ne_true,Bool.false_ne_true⟩,
    ⟨witness,true,rfl⟩, ?_⟩
  intro all
  obtain ⟨_,h⟩ := all false
  exact Bool.false_ne_true h

/-- 《政治论》VI.25。一族中取一位顾问另列，其余人为 rest。
    只数投给指定一案的票，异议时弃权和全体支持别案都计零。 -/
def familyVote (one : Bool) (rest : List Bool) : Nat :=
  if one && rest.all id then 1 else 0

/-- 《政治论》VII.9。其余各族给该案的票数不变。固定族内其余人的意见，
    一位顾问改口能把该案从作废变成上呈，恰在其余各族已投九十九票，
    且本族余下顾问都赞成时。这里不把一位顾问直接算作一票。 -/
theorem oneCouncillor (other : Nat) (rest : List Bool) :
    (other + familyVote false rest < 100 ∧ 100 ≤ other + familyVote true rest) ↔
    other = 99 ∧ (∀ v, v ∈ rest → v = true) := by
  cases h : rest.all id with
  | false =>
    have n : ¬ (∀ v, v ∈ rest → v = true) := by
      intro all
      have yes : rest.all id = true := List.all_eq_true.mpr all
      exact Bool.false_ne_true (h.symm.trans yes)
    simp [familyVote,h,n]
  | true =>
    have all : ∀ v, v ∈ rest → v = true := List.all_eq_true.mp h
    rw [and_iff_left all]
    simp [familyVote,h]
    omega

/-- Vp14–15。S 是可达到的思考场合，I 是形象。把某形象联系到神的观念
    记为 tie。若任意两次所得都可保留到同一个场合，且每项都能单独达到，
    则任何给定的有限清单都能在同一场合得到处理。
    这里单列保存联系的条件。正文没有给场合规定这样的结构。 -/
theorem togetherOnList {I S : Type} (tie : S → I → Prop) (s₀ : S)
    (one : ∀ i, ∃ s, tie s i)
    (joint : ∀ s t, ∃ u, ∀ i, tie s i ∨ tie t i → tie u i)
    (images : List I) :
    ∃ s, ∀ i, i ∈ images → tie s i := by
  induction images with
  | nil => exact ⟨s₀, by simp⟩
  | cons h t ih =>
    obtain ⟨s, hs⟩ := one h
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv⟩ := joint s u
    refine ⟨v, fun i hi => hv i ?_⟩
    rcases List.mem_cons.mp hi with e | e
    · exact Or.inl (e.symm ▸ hs)
    · exact Or.inr (hu i e)

/-- 场合 n 只能维持编号小于 n 的联系。任意两次所得可保存到较大的一次，
    也能逐一达成每种联系。仍没有一个场合同时具有全部联系。 -/
theorem withoutLastImage :
    ∃ tie : Nat → Nat → Prop,
      (∀ i, ∃ s, tie s i) ∧
      (∀ s t, ∃ u, ∀ i, tie s i ∨ tie t i → tie u i) ∧
      (∀ images : List Nat, ∃ s, ∀ i, i ∈ images → tie s i) ∧
      ¬ (∃ s, ∀ i, tie s i) := by
  let tie := fun s i : Nat => i < s
  have one : ∀ i, ∃ s, tie s i := fun i => ⟨i+1, Nat.lt_succ_self _⟩
  have joint : ∀ s t, ∃ u, ∀ i, tie s i ∨ tie t i → tie u i := by
    intro s t
    refine ⟨max s t, fun i hi => ?_⟩
    change i < s ∨ i < t at hi
    change i < max s t
    omega
  exact ⟨tie, one, joint, togetherOnList tie 0 one joint, fun ⟨s, all⟩ =>
    Nat.lt_irrefl s (all s)⟩

/-- Vp15 与 IIIp53。x、y 是两次认识。joyAbove y x 记 y 的喜悦更大，
    more y x 记 y 理解自身和情感更多。只保留“更”的方向。
    伴有同一个原因观念时，喜悦的强弱次序也用于爱。 -/
theorem degreesOfLove {S : Type}
    (understands cause joy loves : S → Prop)
    (more joyAbove loveAbove : S → S → Prop)
    (reflect : ∀ s, understands s → joy s ∧ cause s)
    (recognise : ∀ s, loves s ↔ joy s ∧ cause s)
    (clearer : ∀ y x, understands y → understands x → more y x → joyAbove y x)
    (order : ∀ y x, cause y → cause x → joyAbove y x → loveAbove y x)
    (x y : S) (hx : understands x) (hy : understands y) (h : more y x) :
    loves x ∧ loves y ∧ loveAbove y x := by
  have a := reflect x hx
  have b := reflect y hy
  exact ⟨(recognise x).mpr a, (recognise y).mpr b,
    order y x b.2 a.2 (clearer y x hy hx h)⟩

/-- Vp11、16。support a i 是形象 i 能滋养情感 a。
    取支持面严格较广时，才由这里的比较规则推出较多占据心灵。
    联结面相同的情感未必分出高下。 -/
theorem fullSupport {I A : Type} (support : A → I → Prop) (occupiesMore : A → A → Prop)
    (love : A) (all : ∀ i, support love i)
    (byRange : ∀ a b, (∀ i, support b i → support a i) →
      (∃ i, support a i ∧ ¬ support b i) → occupiesMore a b) :
    ∀ b, (∃ i, ¬ support b i) → occupiesMore love b := by
  rintro b ⟨i, hi⟩
  exact byRange love b (fun j _ => all j) ⟨i, all i, hi⟩

/-- Vp16。若两个情感能由同一批形象维持，单靠支持面严格扩大的
    比较规则，不能给出唯一最强者。两个位置各由全部两个形象维持。 -/
theorem equalSupports :
    ∃ (support : Bool → Bool → Prop) (more : Bool → Bool → Prop),
      (∀ a i, support a i) ∧
      (∀ a b, (∀ i, support b i → support a i) →
        (∃ i, support a i ∧ ¬ support b i) → more a b) ∧
      ¬ (∃ a, ∀ b, b ≠ a → more a b) := by
  refine ⟨fun _ _ => True, fun _ _ => False, fun _ _ => trivial,
    fun _ _ _ ⟨_, _, n⟩ => n trivial, ?_⟩
  rintro ⟨a,h⟩
  exact h (!a) (by cases a <;> decide)

/-- Vp18 附释。i 是所理解的一面。第一项只在这一面排除悲哀，
    第二项再以理解带来喜悦，推出同一面不构成恨且有喜悦。
    神作外因的观念不在这里单独导出。 -/
theorem sadnessAsUnderstood {I : Type} (understood passive sad hate joy : I → Prop)
    (resolve : ∀ i, understood i → ¬ passive i)
    (pain : ∀ i, sad i → passive i)
    (hating : ∀ i, hate i → sad i)
    (delight : ∀ i, understood i → joy i) :
    (∀ i, understood i → ¬ sad i) ∧
    (∀ i, understood i → ¬ hate i ∧ joy i) := by
  have n : ∀ i, understood i → ¬ sad i := fun i h s => resolve i h (pain i s)
  exact ⟨n, fun i h => ⟨fun k => n i h (hating i k), delight i h⟩⟩

/-- Vp18 附释。只取消极一步。可在一方面理解而在另一方面仍悲哀。
    即使主动情感只分喜悦、欲望两种，消极一步也没有选定喜悦。 -/
theorem activeDesire :
    ∃ (clear passive sad desire joy : Bool → Prop),
      (∀ i, clear i → ¬ passive i) ∧ (∀ i, sad i → passive i) ∧
      (∀ i, ¬ passive i → joy i ∨ desire i) ∧
      clear true ∧ ¬ sad true ∧ desire true ∧ ¬ joy true ∧ sad false := by
  exact ⟨fun i => i = true, fun i => i ≠ true, fun i => i ≠ true,
    fun i => i = true, fun _ => False,
    fun _ clear notClear => notClear clear, fun _ => id,
    fun i h => Or.inr (by cases i <;> simp_all),
    rfl, fun h => h rfl, rfl, id, Bool.false_ne_true⟩

/-- Vp19。W 为在所求结果中想象的情形。candidates w 表示把 w
    设想为回爱的实现。若求回爱须有这样的想象，且在这些情形下
    由回爱想到所爱者毁灭，便由 IIIp19 得到悲哀。avoid 取 IIIp28
    在此证明中所需的用法，排除努力追求每种实现都导致悲哀的结果。 -/
theorem reciprocalAim {W : Type}
    (aim : Prop) (candidates returned destroyed sad : W → Prop)
    (imagines : aim → ∃ w, candidates w)
    (fulfills : ∀ w, candidates w → returned w)
    (understood : ∀ w, candidates w → returned w → destroyed w)
    (loss : ∀ w, destroyed w → sad w)
    (avoid : (∃ w, candidates w) → (∀ w, candidates w → sad w) → ¬ aim) :
    ¬ aim := by
  intro h
  exact avoid (imagines h) (fun w hw => loss w (understood w hw (fulfills w hw))) h

/-- 未规定想象所及的后果时，事实上的不相容与设想中的联结可以分开。
    算例中唯有 false 被列为可能，唯有 true 被设想为回爱的实现。
    destroyed 仅在 false 成立。这个赋值只检验推理所需的条件。 -/
theorem consequencesInView :
    ∃ (possible candidates returned destroyed sad : Bool → Prop) (aim : Prop),
      (∀ w, possible w → ¬ returned w) ∧
      (aim → ∃ w, candidates w) ∧
      (∀ w, candidates w → returned w) ∧
      (∀ w, destroyed w → sad w) ∧
      ((∃ w, candidates w) → (∀ w, candidates w → sad w) → ¬ aim) ∧
      (∃ w, possible w) ∧ (∃ w, destroyed w) ∧ aim := by
  refine ⟨fun w => w = false, fun w => w = true, fun w => w = true,
    fun w => w = false, fun w => w = false, True,
    fun w hw h => Bool.false_ne_true (hw.symm.trans h), fun _ => ⟨true, rfl⟩,
    fun _ => id, fun _ => id, ?_, ⟨false, rfl⟩, ⟨false, rfl⟩, trivial⟩
  exact fun _ all _ => Bool.false_ne_true (all true rfl).symm

/-- Vp20 附释的比较。以 a、b 计充分观念，同为 n 个不充分观念。
    暂假设两类互斥穷尽、每项权重相等，按交叉相乘比较所占的份额。
    n 严格为正，两个分母也必为正。 -/
theorem fixedInadequate (a b n : Nat) (hn : 0 < n) :
    (a * (b + n) < b * (a + n) ↔ a < b) ∧
    (n * (a + n) < n * (b + n) ↔ a < b) := by
  rw [Nat.mul_add a b n, Nat.mul_add b a n, Nat.mul_comm b a]
  constructor
  · rw [Nat.add_lt_add_iff_left, Nat.mul_lt_mul_right hn]
  · rw [Nat.mul_lt_mul_left hn, Nat.add_lt_add_iff_right]

/-- 给出任意正整数 k。即使保留所有 n 个不充分观念，只要添进足够多
    的充分观念，前者所占的份额也能严格低于 1/k。此算例不声称
    现实中能得到任意多个充分观念。 -/
theorem smallShare (n k : Nat) (hn : 0 < n) (hk : 0 < k) :
    ∃ a, a = k * n ∧ 0 < a ∧ k * n < a + n := by
  exact ⟨k * n, rfl, Nat.mul_pos hk hn, Nat.lt_add_of_pos_right hn⟩

end Recheck.SpinozaStudy
