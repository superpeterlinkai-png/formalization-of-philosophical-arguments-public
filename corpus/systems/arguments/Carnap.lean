namespace Read.Carnap

/- §112. Compare the denominators before treating a division instruction
   as the membership test. The numbers describe finite cardinals. -/
theorem smallerSide :
    ∃ common large small : Nat,
      0 < common ∧ common < small ∧ small < large ∧
      2 * common > small ∧ ¬ (2 * common ≥ large) :=
  ⟨3, 8, 5, by decide⟩

/- In a family of circles the intersection of containing circles is
   calculated relative to the whole domain. -/
def Envelope {X : Type} (ring : (X → Prop) → Prop) (k : X → Prop) (x : X) :=
  ∀ r, ring r → (∀ y, k y → r y) → r x

theorem outsideTest {X : Type} (ring : (X → Prop) → Prop) (k : X → Prop) :
    (∀ x, ¬ k x → ∃ r, ring r ∧ (∀ y, k y → r y) ∧ ¬ r x) ↔
    ∀ x, k x ↔ Envelope ring k x := by
  constructor
  · intro h x
    refine ⟨fun kx _ _ sub => sub x kx, fun hx => ?_⟩
    apply Classical.byContradiction
    intro out
    obtain ⟨r,c,s,n⟩ := h x out
    exact n (hx r c s)
  · intro h x out
    apply Classical.byContradiction
    intro none
    apply out
    apply (h x).mpr
    intro r hr sub
    exact Classical.byContradiction (fun n => none ⟨r,hr,sub,n⟩)

/- 1961 preface pp. XXI–XXII. The admissible situations can be
   restricted by laws. The term "necessary" is relative to this choice. -/
theorem allSamples {W A : Type} (ok : W → Prop) (a b : W → A → Prop) :
    (∀ w, ok w → ∀ x, a w x ↔ b w x) ↔
    ∀ test : W → A → Prop, (∀ w x, test w x → ok w) →
      ((∃ w x, test w x ∧ a w x) ↔ ∃ w x, test w x ∧ b w x) := by
  constructor
  · intro h t ht
    exact ⟨fun ⟨w,x,p,z⟩ => ⟨w,x,p,(h w (ht w x p) x).mp z⟩,
      fun ⟨w,x,p,z⟩ => ⟨w,x,p,(h w (ht w x p) x).mpr z⟩⟩
  · intro h w hw x
    have e := h (fun u y => w = u ∧ x = y) (by rintro _ _ ⟨rfl,_⟩; exact hw)
    constructor
    · intro p
      obtain ⟨_,_,⟨rfl,rfl⟩,z⟩ := e.mp ⟨w,x,⟨rfl,rfl⟩,p⟩
      exact z
    · intro p
      obtain ⟨_,_,⟨rfl,rfl⟩,z⟩ := e.mpr ⟨w,x,⟨rfl,rfl⟩,p⟩
      exact z

/- 1932. In hundredths of a second. This tests a stated tolerance
   against rounded numbers, not the accuracy of the actual apparatus. -/
theorem pendulum (t tolerance : Nat) (p4 : 20 * t = 6300) :
    t = 315 ∧ ((t ≤ 314 + tolerance ∧ 314 ≤ t + tolerance) ↔ 1 ≤ tolerance) := by
  omega

/- Testability and Meaning, §7. A time-independent disposition of one object. -/
def Trial {T : Type} (setup effect : T → Prop) (d : Prop) :=
  ∀ t, setup t → (d ↔ effect t)

theorem burnt {T : Type} (dip dissolves : T → Prop) (dry : ∀ t, ¬ dip t) :
    (∀ t, dip t → dissolves t) ∧
    Trial dip dissolves True ∧ Trial dip dissolves False :=
  ⟨fun t p => False.elim (dry t p),fun t p => False.elim (dry t p),
   fun t p => False.elim (dry t p)⟩

theorem linked {T : Type} (run result : T → Prop) :
    (∃ d : Prop, Trial run result d) ↔
    ∀ a b, run a → run b → (result a ↔ result b) := by
  constructor
  · rintro ⟨d,h⟩ a b ha hb
    exact (h a ha).symm.trans (h b hb)
  · intro same
    refine ⟨∃ a, run a ∧ result a, ?_⟩
    intro b hb
    exact ⟨fun ⟨a,ha,ra⟩ => (same a b ha hb).mp ra, fun rb => ⟨b,hb,rb⟩⟩

/- Meaning Postulates, P1. One fixed domain of people. -/
theorem jack {X : Type} (j : X) :
    (∀ b m : X → Prop, (∀ x, b x → ¬ m x) → b j → ¬ m j) ∧
    ¬ (∀ b m : X → Prop, b j → ¬ m j) :=
  ⟨fun _ _ p => p j, fun h => h (fun _ => True) (fun _ => True) trivial trivial⟩

/- On Belief Sentences. "Indicative" here means an accurate sign of
   belief or disbelief on the occasion, not merely a linguistic mood. -/
theorem responses (b c i j : Prop) (same : b ↔ c) (yes : i → b) (no : j → ¬ c) :
    ¬ (i ∧ j) :=
  fun h => no h.2 (same.mp (yes h.1))

/- The Methodological Character of Theoretical Concepts, D1(c)–(e).
   The two admissible models agree in satisfying the background. -/
theorem addsEvidence {W : Type} (bg m o : W → Prop) :
    ((∃ w, bg w ∧ m w) ∧ (∀ w, bg w → m w → o w) ∧ ¬ (∀ w, bg w → o w)) ↔
    ((∀ w, bg w → m w → o w) ∧
      ∃ u v, (bg u ∧ m u ∧ o u) ∧ (bg v ∧ ¬ m v ∧ ¬ o v)) := by
  constructor
  · rintro ⟨⟨u,bu,mu⟩,h,n⟩
    have e : ∃ v, bg v ∧ ¬ o v := by
      apply Classical.byContradiction
      intro ne
      exact n fun v bv => Classical.byContradiction fun nv => ne ⟨v,bv,nv⟩
    obtain ⟨v,bv,nv⟩ := e
    exact ⟨h,u,v,⟨bu,mu,h u bu mu⟩,bv,fun mv => nv (h v bv mv),nv⟩
  · rintro ⟨h,u,v,⟨bu,mu,_⟩,bv,_,nv⟩
    exact ⟨⟨u,bu,mu⟩,h,fun p => nv (p v bv)⟩

/- 1959. o parametrizes an observation interpretation and t the entire
   package of theoretical interpretations. An admissible extension is
   any t satisfying TC. Sentences without T terms depend only on o. -/
def Ramsey {O T : Type} (tc : O → T → Prop) (o : O) := ∃ t, tc o t
def Bridge {O T : Type} (tc : O → T → Prop) (o : O) (t : T) :=
  Ramsey tc o → tc o t

theorem project {O T : Type} (tc : O → T → Prop) (p : O → Prop) :
    (∀ o t, tc o t → p o) ↔ (∀ o, Ramsey tc o → p o) :=
  ⟨fun h o ⟨t,u⟩ => h o t u, fun h o t u => h o ⟨t,u⟩⟩

theorem rebuild {O T : Type} (tc : O → T → Prop) (o : O) (t : T) :
    (Ramsey tc o ∧ Bridge tc o t) ↔ tc o t :=
  ⟨fun h => h.2 h.1, fun h => ⟨⟨t,h⟩,fun _ => h⟩⟩

theorem conservative {O T : Type} [Nonempty T] (tc : O → T → Prop) (p : O → Prop) :
    (∀ o t, Bridge tc o t → p o) ↔ ∀ o, p o := by
  constructor
  · intro h o
    by_cases e : Ramsey tc o
    · obtain ⟨t,u⟩ := e
      exact h o t (fun _ => u)
    · obtain ⟨t⟩ := ‹Nonempty T›
      exact h o t (fun a => False.elim (e a))
  · exact fun h o _ _ => h o

/- λ method in a language with two strongest properties and width one.
   Pair = numerator and denominator without natural-number division. -/
def binaryForecast (size hits weight : Nat) : Nat × Nat :=
  (2 * hits + weight, 2 * (size + weight))

theorem pull (l : Nat) :
    let f := binaryForecast 10 2 l
    (0 < f.2) ∧ (5 * f.1 > f.2 ↔ 0 < l) ∧ 2 * f.1 < f.2 := by
  dsimp [binaryForecast]
  omega

/- 1963, §4. Count feature mismatches with Q1 = +++ in an auxiliary
   language with three primitive binary predicates. -/
def misses (a b c : Bool) : Nat :=
  (if a then 0 else 1) + (if b then 0 else 1) + (if c then 0 else 1)
def nextQ (size hits weight : Nat) : Nat × Nat :=
  (8 * hits + weight, 8 * (size + weight))

theorem analogy (l : Nat) :
    misses true true false < misses true false false ∧
    misses true false false < misses false false false ∧
    (∀ a b c, 0 < misses a b c →
      nextQ 1 (if misses a b c = 0 then 1 else 0) l = (l,8*(1+l))) :=
  ⟨by decide, by decide, fun _ _ _ h => by simp [Nat.ne_of_gt h, nextQ]⟩

/- Remarks on Probability, 1963. Equal weight on twenty elementary cases.
   i retains seven of these. The second hypothesis is the complement. -/
def AboveHalf (a n : Nat) := 2 * a > n
def Gained (a n b m : Nat) := b * n > a * m

theorem firmness :
    ∃ a b : Nat, a ≤ 20 ∧ b ≤ 7 ∧ b ≤ a ∧ a - b ≤ 13 ∧
      Gained a 20 b 7 ∧ ¬ AboveHalf b 7 ∧
      AboveHalf (7-b) 7 ∧ ¬ Gained (20-a) 20 (7-b) 7 :=
  ⟨8,3,by unfold AboveHalf Gained; decide⟩


/-- 原页 129 的不等号只给出下界。 -/
theorem dimensions (d p : Nat) (free : 3 ≤ p) (degree : d = p + 1) :
    4 ≤ d ∧ (d = 4 ↔ p = 3) := by omega

theorem moreSpace :
    ∃ space p : Nat, 3 ≤ p ∧ space + 1 = p + 1 ∧ 3 < space :=
  ⟨4,4,by decide⟩

/-- 命题冲突时，至少有一句不再保留。 -/
theorem conflict {S W : Type} (trueAt : S → W → Prop) (old keep : S → Prop) (a : S)
    (clash : ¬ ∃ w, trueAt a w ∧ ∀ b, old b → trueAt b w)
    (ok : ∃ w, ∀ b, keep b → trueAt b w) :
    ¬ keep a ∨ ∃ b, old b ∧ ¬ keep b := by
  obtain ⟨w,h⟩ := ok
  by_cases retain : keep a
  · right
    apply Classical.byContradiction
    intro no
    exact clash ⟨w,h a retain,fun b hb => h b (Classical.byContradiction
      (fun n => no ⟨b,hb,n⟩))⟩
  · exact Or.inl retain

/-- 证明与推导都限在给定原句、前提与一步规则下。 -/
inductive Derivable {S : Type} (ax prem : S → Prop) (rule : S → S → S → Prop) : S → Prop where
  | start {s} : ax s → Derivable ax prem rule s
  | usePrem {s} : prem s → Derivable ax prem rule s
  | applyRule {s t u} : rule s t u → Derivable ax prem rule s →
      Derivable ax prem rule t → Derivable ax prem rule u

theorem closure {S : Type} (ax prem : S → Prop) (rule : S → S → S → Prop) (q : S) :
    Derivable ax prem rule q ↔
    ∀ v : S → Prop, (∀ s, ax s → v s) → (∀ s, prem s → v s) →
      (∀ s t u, rule s t u → v s → v t → v u) → v q := by
  constructor
  · intro d v a b r
    induction d with
    | start h => exact a _ h
    | usePrem h => exact b _ h
    | applyRule h _ _ hs ht => exact r _ _ _ h hs ht
  · intro all
    exact all (Derivable ax prem rule) (fun _ => .start) (fun _ => .usePrem)
      (fun _ _ _ => .applyRule)

/-- 将特定科学定律从前提移到演算的公理栏。 -/
theorem switchLaw {S : Type} (math law data : S → Prop) (r : S → S → S → Prop) (q : S) :
    Derivable math (fun s => data s ∨ law s) r q ↔
    Derivable (fun s => math s ∨ law s) data r q := by
  rw [closure,closure]
  exact ⟨fun h v a b step => h v (fun s x => a s (.inl x))
      (fun s x => x.elim (b s) (fun z => a s (.inr z))) step,
    fun h v a b step => h v (fun s x => x.elim (a s) (fun z => b s (.inr z)))
      (fun s x => b s (.inl x)) step⟩

/-- D2。长度单位毫米，膨胀系数以百万分之一为单位。 -/
def expansion (solid : Prop) (start stop l₀ l₁ k : Int) :=
  solid → 1000000 * l₁ = l₀ * (1000000 + k * (stop - start))

theorem rod (solid iron : Prop) (start stop l₀ l₁ k : Int)
    (a₁ : expansion solid start stop l₀ l₁ k)
    (a₂ : solid → iron → k = 12)
    (s : solid) (f : iron) (t₀ : start = 300) (t₁ : stop = 350) (initial : l₀ = 10000) :
    l₁ - l₀ = 6 := by
  have h := a₁ s
  rw [a₂ s f,t₀,t₁,initial] at h
  omega

theorem withoutFive :
    ∃ l₀ l₁ : Int, 0 < l₀ ∧ expansion True 300 350 l₀ l₁ 12 ∧ l₁ - l₀ ≠ 6 :=
  ⟨20000,20012,by decide,fun _ => by decide,by decide⟩

/-- 回答假设事例与归纳关于话者的假说。 -/
theorem horse {D : Type} (real horseLike unicorn : D → Prop) :
    (∀ x, real x → (horseLike x ↔ horseLike x ∨ unicorn x)) ↔
    (∀ x, real x → unicorn x → horseLike x) :=
  ⟨fun h x r u => (h x r).mpr (Or.inr u),
   fun h x r => ⟨Or.inl,fun s => s.elim id (h x r)⟩⟩

theorem drawings :
    ∃ real horseP uni : Bool → Prop, (∃ x, real x ∧ horseP x) ∧ (∀ x, real x → ¬ uni x) ∧
      (∀ x, real x → (horseP x ↔ horseP x ∨ uni x)) ∧
      ∃ y, ¬ real y ∧ (horseP y ∨ uni y) ∧ ¬ horseP y := by
  refine ⟨fun x => x = true, fun x => x = true,fun x => x = false,
    ⟨true,rfl,rfl⟩,fun x h => ?_,fun x h => ⟨Or.inl,fun _ => h⟩,⟨false,by decide⟩⟩
  exact h ▸ (by decide : true ≠ false)

theorem vague {D : Type} (yes no : D → Prop)
    (exclusive : ∀ x, yes x → ¬ no x) :
    (∀ x, no x ↔ ¬ yes x) ↔ ¬ ∃ x, ¬ yes x ∧ ¬ no x := by
  constructor
  · rintro f ⟨x,y,n⟩
    exact n ((f x).mpr y)
  · intro empty x
    exact ⟨fun n y => exclusive x y n, fun y => Classical.byContradiction
      (fun n => empty ⟨x,y,n⟩)⟩

/-- 一个解释下的定义与所有允许解释共同决定的东西。 -/
def Selects {T : Type} (eps : (T → Prop) → T) :=
  (∀ p : T → Prop, (∃ x, p x) → p (eps p)) ∧ (∀ p q : T → Prop, (∀ x, p x ↔ q x) → eps p = eps q)

theorem selected {O T : Type} (tc : O → T → Prop)
    (eps : (T → Prop) → T) (ok : Selects eps) (o : O) :
    Ramsey tc o ↔ tc o (eps (tc o)) :=
  ⟨ok.1 _,fun h => ⟨_,h⟩⟩

noncomputable def prefer (b : Bool) (p : Bool → Prop) : Bool := by
  let _ := Classical.propDecidable
  exact if p b then b else !b

theorem admissible (b : Bool) : Selects (prefer b) := by
  let _ := Classical.propDecidable
  constructor
  · rintro p ⟨x,h⟩
    unfold prefer
    split
    · assumption
    · rename_i bad
      cases b <;> cases x <;> first | exact h | exact absurd h bad
  · intro p q e
    unfold prefer
    simp [e b]

theorem room :
    ∃ f g : (Bool → Prop) → Bool, Selects f ∧ Selects g ∧
      f (fun _ => True) ≠ g (fun _ => True) ∧
      (∀ b, f (fun x => x = b) = g (fun x => x = b)) := by
  refine ⟨prefer true,prefer false,admissible _,admissible _,?_,?_⟩
  · simp [prefer]
  · intro b
    exact ((admissible true).1 (fun x => x = b) ⟨b,rfl⟩).trans
      ((admissible false).1 (fun x => x = b) ⟨b,rfl⟩).symm

/-- 经验性条件是整组词的联合限制。 -/
theorem crossed :
    ∃ tc : Bool → Bool → Prop, (∃ y, tc true y) ∧ (∃ x, tc x false) ∧
      ¬ tc true false :=
  ⟨fun x y => x = y,⟨true,rfl⟩,⟨false,rfl⟩,by decide⟩

def excludes {W : Type} (p : W → Prop) (w : W) := ¬ p w

theorem stronger {W : Type} (p q : W → Prop) :
    (∀ w, p w → q w) ↔ ∀ w, excludes q w → excludes p w :=
  ⟨fun h w nq hp => nq (h w hp), fun h w hp => Classical.byContradiction (fun nq => h w nq hp)⟩

theorem added {W : Type} (i j : W → Prop) (w : W) :
    (excludes (fun x => i x ∧ j x) w ∧ ¬ excludes i w) ↔ i w ∧ ¬ j w := by
  constructor
  · rintro ⟨h,k⟩
    have a := Classical.byContradiction k
    exact ⟨a,fun b => h ⟨a,b⟩⟩
  · rintro ⟨a,b⟩
    exact ⟨fun h => b h.2,fun h => h a⟩

theorem tableFive (m : Nat) (index : 2 ≤ m ∧ m ≤ 64) :
    m - (m-1) = 1 ∧ m ≠ 1 ∧ 64 - m < 64 - (m-1) := by omega

theorem lastUnit :
    64 = 2^6 * (64 - 63 : Nat) ∧ 64 = 2^5 * (64 - 62 : Nat) ∧
      ¬ ∃ n : Nat, 64 = 2^n * (64 - 64 : Nat) := by
  refine ⟨by decide, by decide,?_⟩
  simp

/-- 第四个假设比第二个宽，表一给定的后验质量却小。 -/
theorem weather :
    72-69 < 89-84 ∧ (5 : Nat) < 12 ∧
    71-70 = 87-86 ∧ (1 : Nat) < 4 ∧ (4 : Nat) < 5 := by decide

/-- 正态积分由外部有理区间计算。乘以共同单位后用整数上下界。 -/
theorem rounding (u a b c d : Nat) (pos : 0 < u)
    (h₁ : 39827*u ≤ a ∧ a ≤ 39828*u) (h₂ : 119087*u ≤ b ∧ b ≤ 119088*u)
    (h₃ : 10233*u ≤ c ∧ c ≤ 10234*u) (h₄ : 52040*u ≤ d ∧ d ≤ 52041*u) :
    c < a ∧ a < d ∧ d < b ∧ 5*b > 3*d := by
  omega

def window (w : Nat) : Int × Int :=
  (70 - Int.ofNat (w / 2), 70 + Int.ofNat ((w+1)/2))

theorem nested (u v : Nat) (h : u ≤ v) :
    (window v).1 ≤ (window u).1 ∧ (window u).2 ≤ (window v).2 ∧
      (window u).2 - (window u).1 = (u : Int) := by
  unfold window
  dsimp
  omega

theorem pairOfChoices (k : Nat) :
    (70 + (k:Int) + 1) - (70 - k) = (70 + k) - (70 - k - 1) ∧
      (70 - k - 1 : Int) < 70 - k ∧ (70 + k : Int) < 70 + k + 1 := by omega

theorem fireCover (total premium : Nat) (many : 2 < total) :
    ∃ loss : Nat, total - 1 > 1 ∧ total * premium < 1 * loss ∧
      1 * loss < total * (premium + 1) := by
  refine ⟨total * premium + 1,?_⟩
  rw [Nat.mul_add total premium 1]
  simp only [Nat.one_mul,Nat.mul_one]
  omega


/-- 两种行动同样多，第一种九次有利，第二种仅一次有利。按行动给定证据会翻转选择。 -/
def utilitySum (hit miss gain low : Nat) := hit * gain + miss * low

theorem conditionalAct :
    utilitySum 10 10 4 0 < utilitySum 10 10 5 0 ∧
      utilitySum 9 1 4 0 > utilitySum 1 9 5 0 := by decide

/-- 两个等权句携带的信息与信息量。 -/
theorem differentClaims :
    ∃ p q : Bool → Prop, (∀ w, p w ↔ q (!w)) ∧
      (∃ w, excludes p w ∧ ¬ excludes q w) ∧
      ∃ w, excludes q w ∧ ¬ excludes p w := by
  refine ⟨fun x => x = true,fun x => x = false,?_,⟨false,?_⟩,⟨true,?_⟩⟩
  · intro w
    cases w <;> decide
  · exact ⟨by unfold excludes; decide, fun h => h rfl⟩
  · exact ⟨by unfold excludes; decide, fun h => h rfl⟩

end Read.Carnap

namespace Scope.Carnap
open Read.Carnap

/-- 在刻意避开恰好一半的试验中，把交集超过小圈一半改成超过大圈一半，仍保留它不到大圈一半的条件。 -/
theorem altered_smallerSide : ¬ (
    ∃ n a b : Nat, 0 < n ∧ n < b ∧ b < a ∧ 2*n > a ∧ ¬ (2*n ≥ a)) := by
  rintro ⟨a,b,c,_,_,_,s,t⟩
  exact t (Nat.le_of_lt s)

/-- 把观察解释可以扩充成某个理论模型，读成它的每个扩充都得是理论模型。 -/
theorem altered_project : ¬ (
    ∀ {B F : Type} (theory : B → F → Prop) (q : B → Prop), (∀ b f, theory b f → q b) ↔ ∀ b, (∀ f, theory b f) → q b) := by
  intro h
  have eq := h (fun (_ : Unit) (f : Bool) => f = true) (fun _ => False)
  have absurd := eq.mpr (fun _ k => Bool.false_ne_true (k false))
  exact absurd () true rfl

end Scope.Carnap
