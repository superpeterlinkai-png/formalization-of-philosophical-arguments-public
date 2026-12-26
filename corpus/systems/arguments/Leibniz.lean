namespace Read.Leibniz

/-- Meditationes (1684). At fixed angular speed, extending a spoke
    carries its tip faster. The possibility of extension is explicit. -/
theorem wheel {M : Type} (faster : M → M → Prop)
    (extend : ∀ m, ∃ n, faster n m) :
    ¬ ∃ m, ∀ n, ¬ faster n m := by
  rintro ⟨m,top⟩
  obtain ⟨n,f⟩ := extend m
  exact top n f

/-- Nouveaux essais, Preface. Hearing a nonzero combination and
    hearing every element of that combination are different tests. -/
theorem waves (a b : Nat) (sound : 0 < a + b) :
    (0 < a ∨ 0 < b) ∧
    (a + b ≠ b → 0 < a) ∧ (a + b ≠ a → 0 < b) ∧
    (∃ u v : Nat, 0 < u + v ∧ u = 0) := by
  refine ⟨?_, ?_, ?_, 0, 1, by decide, rfl⟩ <;> omega

/-- Monadologie 64–67. Iterating a local premise produces paths of every
    prescribed finite depth. No first or last material atom is posited. -/
inductive Descent {X : Type} (sub : X → X → Prop) (live : X → Prop) (x : X) :
    Nat → X → Prop where
  | start : live x → Descent sub live x 0 x
  | step {n y z} : Descent sub live x n y → sub z y → live z → Descent sub live x (n+1) z

theorem organism {X : Type} (sub : X → X → Prop) (live : X → Prop)
    (parts : ∀ y, live y → ∃ z, sub z y ∧ live z)
    (x : X) (hx : live x) (n : Nat) : ∃ y, live y ∧ Descent sub live x n y := by
  induction n with
  | zero => exact ⟨x, hx, .start hx⟩
  | succ n ih =>
    obtain ⟨y,hy,h⟩ := ih
    obtain ⟨z,p,hz⟩ := parts y hy
    exact ⟨z,hz,.step h p hz⟩

/-- Theodicy 8–10. A global preference need not maximize every local
    component. The extra feasibility condition rules out combining
    the two best components. No cardinal scale is attributed to God. -/
theorem connectedGoods :
    ∃ (feasible : Nat → Nat → Prop) (a b : Nat),
      feasible a b ∧ (∀ x y, feasible x y → x+y ≤ a+b) ∧
      (∃ x y, feasible x y ∧ a < x) ∧
      (∀ x y, feasible x y → a < x → y < b) := by
  refine ⟨fun x y => (x = 2 ∧ y = 5) ∨ (x = 3 ∧ y = 3),
    2, 5, Or.inl ⟨rfl,rfl⟩, ?_, ⟨3,3,Or.inr ⟨rfl,rfl⟩,by decide⟩, ?_⟩
  · rintro _ _ (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> decide
  · rintro _ _ (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> decide

/-- Leibniz to Clarke V, 47. One coordinate system is used for the
    two arrangements. The theorem identifies a common displacement
    algebraically and does not interpret it as an absolute motion. -/
theorem places {X : Type} (there here : X → Int) (a : X) :
    (∀ x y, there x - there y = here x - here y) ↔
      ∀ x, there x = here x + (there a - here a) := by
  constructor
  · intro h x
    have := h x a
    omega
  · intro h x y
    have hx := h x
    have hy := h y
    omega

/-- 1679. The man (6) contains animal (2) and rational (3). Neither of
    the latter is a species of the other. Common *positive* multiples
    here witness a shared term under the assumed encoding. -/
theorem rationalAnimal :
    (2 : Nat) ∣ 6 ∧ (3 : Nat) ∣ 6 ∧ ¬ (2 : Nat) ∣ 3 ∧ ¬ (3 : Nat) ∣ 2 ∧
      ¬ (∀ a b c : Nat, 0 < c → a ∣ c → b ∣ c → a ∣ b ∨ b ∣ a) := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  intro h
  exact (by decide : ¬ ((2:Nat) ∣ 3 ∨ (3:Nat) ∣ 2))
    (h 2 3 6 (by decide) (by decide) (by decide))

/-- A VI,4 pp. 225–226. Store the magnitudes of the positive and negative
    numbers in separate positions. Keep divisibility and coherence apart. -/
def contains (s p : Nat × Nat) : Prop := p.1 ∣ s.1 ∧ p.2 ∣ s.2
def clash (s : Nat × Nat) : Prop := ∃ d : Nat, 1 < d ∧ d ∣ s.1 ∧ d ∣ s.2

theorem signs :
    contains (130,35) (13,5) ∧ contains (130,35) (10,7) ∧ clash (130,35) ∧
      ¬ (∀ x y z, contains x y → contains x z → ¬ clash x) := by
  have a : contains (130,35) (13,5) := by unfold contains; decide
  have b : contains (130,35) (10,7) := by unfold contains; decide
  have c : clash (130,35) := ⟨5,by decide,by decide,by decide⟩
  exact ⟨a,b,c,fun h => h _ _ _ a b c⟩

/-- 1676. Track the argument for an arbitrary collection, including
    the two requirements about a proof of incompatibility. -/
theorem perfections (conflict obvious proof analysis : Prop)
    (exhaust : conflict → obvious ∨ proof) (notPlain : ¬ obvious)
    (needs : proof → analysis) (simple : ¬ analysis) : ¬ conflict :=
  fun h => (exhaust h).elim notPlain (fun pr => simple (needs pr))

/-- Test a weaker *pairwise only* version against three predicates. -/
theorem pairwise :
    ∃ M : Fin 3 → Fin 3 → Prop, (∀ i j, ∃ x, M i x ∧ M j x) ∧
      ¬ (∃ x, ∀ i, M i x) := by
  refine ⟨fun i x => x ≠ i, ?_, ?_⟩
  · intro i j
    by_cases h : (0:Fin 3) ≠ i ∧ (0:Fin 3) ≠ j
    · exact ⟨0,h⟩
    by_cases k : (1:Fin 3) ≠ i ∧ (1:Fin 3) ≠ j
    · exact ⟨1,k⟩
    exact ⟨2,by omega,by omega⟩
  · exact fun ⟨x,h⟩ => h x rfl

/-- Reply in the debate with Bayle. A persistent transition
    law can change the observed state. A single value need not encode a
    tendency. The pair is an editorial representation, not parts of a soul. -/
theorem tendency :
    ∃ (step : Bool × Bool → Bool × Bool) (u v : Bool × Bool),
      u.1 = v.1 ∧ (step u).1 ≠ (step v).1 ∧
      step (step u) = u ∧ step (step v) = v ∧
      ¬ ∃ f : Bool → Bool, ∀ x, f x.1 = (step x).1 := by
  let turn : Bool × Bool → Bool × Bool := fun p => (if p.2 then !(p.1) else p.1,p.2)
  refine ⟨turn,(false,true),(false,false),rfl,by decide,rfl,rfl,?_⟩
  rintro ⟨_,h⟩
  exact Bool.false_ne_true ((h (false,false)).symm.trans (h (false,true)))

/-- Opposed beliefs. Replacing 'believes in this subject' by a
    predicate independent of the finite mode requires another premise. -/
theorem bearers :
    ∃ (substance : Bool → Nat) (belief : Bool → Prop),
      substance false = substance true ∧ belief true ∧ ¬ belief false ∧
      ¬ ∃ bare : Nat → Prop, ∀ i, belief i ↔ bare (substance i) := by
  refine ⟨fun _ => 0,fun i => i = true,rfl,rfl,Bool.false_ne_true,?_⟩
  rintro ⟨_,h⟩
  exact Bool.false_ne_true ((h false).mpr ((h true).mp rfl))

/-- Second essay on dynamics, 3 at 2 versus 2 at 3. -/
theorem meeting :
    3*2 = (2*3 : Nat) ∧ 3*2^2 = (12:Nat) ∧ 2*3^2 = (18:Nat) ∧
    ¬ ∃ f : Nat → Nat, ∀ m v : Nat, f (m*v) = m*v^2 := by
  refine ⟨rfl,rfl,rfl,?_⟩
  rintro ⟨_,h⟩
  exact (by decide : (12:Nat) ≠ 18) ((h 3 2).symm.trans (h 2 3))

/-- Same load moved the same distance. Choose units of distance in
    which the slow trip covers one unit per hour. -/
def action (mass travel speed : Nat) : Nat := mass * travel * speed
theorem transport (m d : Nat) (hm : m > 0) (hd : d > 0) :
    action m d 2 = 2 * action m d 1 ∧ action m d 1 < action m d 2 := by
  unfold action
  have := Nat.mul_pos hm hd
  omega

/-- A distinction for the infinitesimal method. Code comparison of
    1/n with 1/k by cross-multiplying positive denominators. -/
theorem assignable :
    (∀ k : Nat, 0 < k → ∃ n : Nat, 0 < n ∧ 1 * k < 1 * n) ∧
    ¬ (∃ n : Nat, 0 < n ∧ ∀ k : Nat, 0 < k → 1 * k < 1 * n) := by
  refine ⟨fun k _ => ⟨k+1,by omega,by omega⟩,?_⟩
  exact fun ⟨n,h,all⟩ => Nat.lt_irrefl _ (all n h)

/-- New Essays IV.xvi.9. Do not equate repeated reports with
    equally admissible *independent appraisals*; here we merely compare
    counting each group once with duplicating the first. -/
theorem appraisers (v : Nat) :
    (3*v = 1000+1400+1500 ↔ v = 1300) ∧
    (4*v = 1000+1400+1500+1000 → v ≠ 1300) ∧
    (4*1225 = (1000+1400+1500+1000 : Nat)) := by omega

def faces : List Nat := [1,2,3,4,5,6]
def throws : List (Nat × Nat) := (faces.map (fun a => faces.map (fun b => (a,b)))).join
def hits (s : Nat) : List (Nat × Nat) := throws.filter (fun p => p.1 + p.2 == s)
def unordered (s : Nat) : List (Nat × Nat) := (hits s).filter (fun p => p.1 ≤ p.2)

/-- The number of ordered outcomes doubles both counts in the example.
    Replacing seven by six tests the effect of the double (3,3). -/
theorem dice :
    throws.length = 36 ∧ unordered 7 = [(1,6),(2,5),(3,4)] ∧
      unordered 9 = [(3,6),(4,5)] ∧ (hits 7).length = 6 ∧ (hits 9).length = 4 ∧
      3 * (hits 9).length = 2 * (hits 7).length ∧
      (unordered 6).length = (unordered 7).length ∧ (hits 6).length = 5 := by
  decide

/-- IV.xvi.11. Truth functions are a narrow test of what information
    is added by exact copies of a single testimony. -/
theorem copies {W : Type} (original : W → Bool) (copy : Nat → W → Bool)
    (faithful : ∀ i w, copy i w = original w) (u v : W) :
    original u = original v ↔ ∀ i, copy i u = copy i v := by
  exact ⟨fun h i => (faithful i _).trans (h.trans (faithful i _).symm),
    fun h => (faithful 0 _).symm.trans ((h 0).trans (faithful 0 _))⟩

/-- A IV,10 p.32. The elephant is already charging. The refusal
    leaves the danger in place. An available intervention would end it. -/
theorem drum :
    ∃ (harm : Bool → Prop) (done : Bool), harm false ∧ ¬ harm true ∧
      harm done ∧ (harm done ↔ harm false) ∧ (∃ a, ¬ harm a) ∧ done ≠ true := by
  exact ⟨fun a => a = false,false,rfl,(by decide),rfl,Iff.rfl,
    ⟨true,by decide⟩,Bool.false_ne_true⟩

/-- A IV,10 p.35. What a judge would wish in just the accused's
    place may not be what that judge could grant from every place. -/
theorem judge :
    ∃ (welcome : Bool → Bool → Prop) (pardon : Bool),
      welcome false pardon ∧ ¬ welcome true pardon ∧
      (∀ i, ∃ a, welcome i a) ∧ ¬ ∃ a, ∀ i, welcome i a := by
  exact ⟨Eq,false,rfl,Ne.symm Bool.false_ne_true,fun i => ⟨i,rfl⟩,
    fun ⟨_,h⟩ => Bool.false_ne_true ((h false).trans (h true).symm)⟩

/-- Preliminary discourse §5. Refuting a particular objection can
    undercut a reason for disbelief without proving the doctrine. -/
theorem reply :
    ∃ (doctrine objection objectionAnswered : Nat → Prop),
      (∀ i, objection i → ¬ doctrine i) ∧
      (∀ i, objectionAnswered i ↔ ¬ objection i) ∧
      (∃ i, objectionAnswered i ∧ doctrine i) ∧
      (∃ j, objectionAnswered j ∧ ¬ doctrine j) ∧ (∃ k, objection k) := by
  exact ⟨fun i => i = 1, fun i => i = 0, fun i => i ≠ 0,
    fun _ h => by omega,fun _ => Iff.rfl,
    ⟨1,by decide,rfl⟩, ⟨2,by decide,by decide⟩, 0,rfl⟩

/-- Fifth paper §§21–26. Restricting a principle to an order
    satisfying a given requirement leaves its unrestricted extension open. -/
theorem naturalOrder :
    ∃ (fits : Bool → Prop) (mark : Bool → Bool → Bool),
      fits true ∧ mark true false ≠ mark true true ∧
      (∀ w x y, fits w → mark w x = mark w y → x = y) ∧
      (∃ w x y, ¬ fits w ∧ x ≠ y ∧ mark w x = mark w y) ∧
      ¬ (∀ w x y, mark w x = mark w y → x = y) := by
  let mark := fun w x : Bool => if w then x else false
  refine ⟨fun w => w = true,mark,rfl,Bool.false_ne_true,?_,
    ⟨false,false,true,Bool.false_ne_true,Bool.false_ne_true,rfl⟩,?_⟩
  · intro w x y e
    change w = true at e
    subst w
    exact fun h => h
  · exact fun h => Bool.false_ne_true (h false false true rfl)

/-- Fourth paper §4 and Fifth §23. All distinct leaves in an observed
    range may differ without that difference continuing beyond that range. -/
theorem garden (n : Nat) :
    ∃ (f g : Nat → Nat), (∀ i, i ≤ n → f i = g i) ∧
      (∀ i j, i ≤ n → j ≤ n → f i = f j → i = j) ∧
      (∀ i j, f i = f j → i = j) ∧
      (∃ i j, n < i ∧ n < j ∧ i ≠ j ∧ g i = g j) := by
  refine ⟨id,fun i => if i ≤ n then i else n,?_,fun _ _ _ _ h => h, fun _ _ h => h,
    n+1,n+2,by omega,by omega,by omega,?_⟩
  · intro i r
    exact (if_pos r).symm
  · simp only [if_neg (show ¬ n+1 ≤ n by omega), if_neg (show ¬ n+2 ≤ n by omega)]

/-- 为 Gallois 写的稿本，约 1672 年末，A II 1，第 109 号，第 349 页第 9–17 行。先检验把每个正整数配给它的二倍这一步，再看同一上界能否原样保留。 -/
theorem doubles :
    (∀ i j : Nat, 2*i = 2*j → i = j) ∧ (∀ i : Nat, 0 < i → 2*i ≠ 1) ∧ (∀ n y : Nat, ((∃ i, 0 < i ∧ y = 2*i) ∧ y ≤ 2*n) ↔ ∃ i, 0 < i ∧ i ≤ n ∧ y = 2*i) ∧ ∀ n : Nat, 0 < n → n < 2*n := by
  refine ⟨by intros; omega, by intros; omega, ?_, by intros; omega⟩
  intro n y
  constructor
  · rintro ⟨⟨i,p,e⟩,q⟩
    exact ⟨i,p,by omega,e⟩
  · rintro ⟨i,p,q,e⟩
    exact ⟨⟨i,p,e⟩,by omega⟩

/-- 为 Gallois 写的稿本，A II 1，第 352 页第 5–13 行，参第 349 页。若正数全体能算作一个整体而有一个数，任何真部分都不能与它同数。再加入把倍数配尽可据以同数这一步。 -/
theorem wholeNumber :
    ∀ (M : (Nat → Prop) → Nat → Prop) (G : Nat → Prop), (∀ x, G x → 0 < x) → ¬ G 1 → (∀ n, M (fun x => 0 < x) n → M G n) → (∀ F n, (∀ x, F x → 0 < x) → (∃ x, 0 < x ∧ ¬ F x) → M (fun x => 0 < x) n → ¬ M F n) → ¬ ∃ n, M (fun x => 0 < x) n := by
  rintro M G sub miss same greater ⟨n,h⟩
  exact greater G n sub ⟨1,Nat.zero_lt_one,miss⟩ h (same n h)

/-- 《论最小与最大，论物体与心灵》，A VI 3，第 5 号，第 98 页。此稿借开方把正平方数配回正整数。检验唯一性和确为真部两件事。 -/
theorem squares :
    (∀ i j : Nat, i*i = j*j → i = j) ∧ (∀ i : Nat, 0 < i → 0 < i*i) ∧ ¬ ∃ i : Nat, 0 < i ∧ i*i = 2 := by
  have inc {x y : Nat} (p : x < y) : x*x < y*y :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt p))
      (Nat.mul_lt_mul_of_pos_left p (Nat.zero_lt_of_lt p))
  refine ⟨?_, fun _ h => Nat.mul_pos h h, ?_⟩
  · intro x y e
    rcases Nat.lt_trichotomy x y with l|r|l
    · exact (Nat.ne_of_lt (inc l) e).elim
    · exact r
    · exact (Nat.ne_of_lt (inc l) e.symm).elim
  · rintro ⟨i,p,e⟩
    by_cases h : i = 1
    · subst i; contradiction
    · have t := Nat.mul_le_mul (show 2 ≤ i by omega) (show 2 ≤ i by omega)
      omega

end Read.Leibniz

namespace Scope.Leibniz
open Read.Leibniz

/-- 把每个候选都有更快的运动，读成存在一个运动比一切运动都快。 -/
theorem altered_wheel : ¬ (
    ∀ {M : Type} (R : M → M → Prop), (∀ x, ∃ y, R y x) → ∃ y, ∀ x, R y x) := by
  intro h
  obtain ⟨y,k⟩ := h (fun a b : Nat => b < a) (fun x => ⟨x+1,Nat.lt_succ_self x⟩)
  exact Nat.lt_irrefl y (k y)

/-- 把全部相对位置保存读成每一物的坐标不动。 -/
theorem altered_places : ¬ (
    ∀ {X : Type} (u v : X → Int) (a : X), (∀ x y, u x - u y = v x - v y) ↔ ∀ x, u x = v x + (u a - u a)) := by
  intro h
  let p := fun a : Bool => if a then (1 : Int) else 0
  have he := (h p (fun i => p i + 1) false).mp (by intros; omega) false
  exact (by decide : (0 : Int) ≠ 1) he

end Scope.Leibniz
