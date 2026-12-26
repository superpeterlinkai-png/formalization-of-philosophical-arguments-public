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

end Recheck.SpinozaStudy
