namespace Read.Hume

/-- EHU VII. Preserve the specified succession under similar conditions,
    but leave open a second way of producing the effect. The comparison
    is between this regimentation and a deletion test. -/
theorem otherSource :
    ¬ (∀ A B : Bool → Prop, A true → B true → (∀ i, A i → B i) →
       (¬ A false → ¬ B false)) := by
  intro rule
  exact rule (fun i => i = true) (fun _ => True) rfl trivial
    (fun _ _ => trivial) Bool.false_ne_true trivial

/-- Treatise, Appendix 20–21. Relations among perceptions, perception
    of a real tie, and grouping them into one consciousness differ in
    role. Even requiring a memory link to stay within a group leaves a
    question of unity when that relation fails to connect all pairs. -/
theorem appendix :
    ∃ (p : Nat → Nat) (seesTie recalls : Nat → Nat → Prop) (self other : Nat → Nat),
      (∀ i j, i ≠ j → p i ≠ p j) ∧
      (∀ i j, p i ≠ p j → ¬ seesTie i j) ∧
      recalls 1 0 ∧
      (∀ i j, recalls i j → self i = self j ∧ other i = other j) ∧
      self 0 = self 2 ∧ other 0 ≠ other 2 := by
  refine ⟨id, fun _ _ => False, fun i j => i = 1 ∧ j = 0,
    fun _ => 0, fun i => i / 2, fun _ _ h => h, fun _ _ _ => id,
    ⟨rfl,rfl⟩, ?_, rfl, by decide⟩
  rintro _ _ ⟨rfl,rfl⟩
  exact ⟨rfl, rfl⟩

/-- T 3.2.2.10. Each acts on an expectation of the other’s conduct.
    The two implications articulate the move from a common sense
    of interest, mutually expressed and known, to coordinated action. -/
theorem rowers (interest expressed expects pulls : Bool → Prop)
    (aware : ∀ p : Bool, interest p → expressed (!p) → expects p)
    (act : ∀ p : Bool, interest p → expects p → pulls p)
    (common : ∀ p, interest p) (shown : ∀ p, expressed p) :
    ∀ p, expects p ∧ pulls p := by
  intro p
  have h := aware p (common p) (shown (!p))
  exact ⟨h, act p (common p) h⟩

/-- Of the Original Contract, §24. Only the inference from *remaining*
    to free consent by remaining is under examination. Someone with no
    safe exit might still give an express undertaking. -/
theorem vessel {P : Type} (stays safe acceptsByStaying : P → Prop)
    (requiresExit : ∀ p, acceptsByStaying p → safe p)
    (passenger : P) (aboard : stays passenger) (danger : ¬ safe passenger) :
    ¬ acceptsByStaying passenger ∧ ¬ (∀ p, stays p → acceptsByStaying p) := by
  have no := fun h => danger (requiresExit passenger h)
  exact ⟨no, fun rule => no (rule passenger aboard)⟩

/-- Of the Standard of Taste, §§23,28–30. Two critics can agree that
    both works meet a threshold without ranking them alike. The numerical
    threshold and rankings are local conventions, not Hume's tests. -/
theorem innocentPreferences :
    ∃ v : Bool → Bool → Nat, (∀ c w, 1 ≤ v c w) ∧
      v true true > v true false ∧ v false false > v false true ∧
      ¬ ∃ w, ∀ c x, v c x ≤ v c w := by
  let f := fun c w : Bool => if c = w then 2 else 1
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro c w
    cases c <;> cases w <;> simp [f]
  · simp [f]
  · simp [f]
  · rintro ⟨w,h⟩
    cases w with
    | false => have k := h true true; simp [f] at k
    | true => have k := h false false; simp [f] at k

/-- T 1.1.7.8. The recalled counter-instance need not have
    figured in the first idea. The two triples are angles in degrees. -/
def triangle (a b c : Nat) : Prop := 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c = 180
theorem recalled :
    triangle 60 60 60 ∧ (∀ a b c, triangle a b c → a = b → b = c → a = 60) ∧
    triangle 50 60 70 ∧ ¬ (∀ a b c, triangle a b c → a = b ∧ b = c) := by
  unfold triangle
  exact ⟨by decide,by intros; omega,by decide,
    fun h => (by decide : (50:Nat) ≠ 60) (h 50 60 70 (by decide)).1⟩

/-- T 1.2.1–2. A minimal visible unit need not be a minimal object
    unless a further claim is made about adequate representation. -/
theorem ink :
    ∃ seen magnified : Nat → Nat,
      (∀ n, seen n = 1) ∧ (∀ n, seen n < magnified n) ∧
      (∀ n, magnified n < magnified (n+1)) ∧
      ¬ (∃ f : Nat → Nat, ∀ n, f (seen n) = magnified n) := by
  refine ⟨fun _ => 1,fun n => n+2,fun _ => rfl,fun _ => by dsimp; omega,
    fun _ => by dsimp; omega,?_⟩
  rintro ⟨_,h⟩
  exact (by decide : (2:Nat) ≠ 3) ((h 0).symm.trans (h 1))

/-- A series of five distinct events. Retaining an unordered list of
    which events occurred loses order without omitting an extra item. -/
theorem succession :
    ∃ xs ys : List Nat, xs.length = 5 ∧ ys.length = 5 ∧
      (∀ n, n ∈ xs ↔ n ∈ ys) ∧ xs ≠ ys := by
  refine ⟨[0,1,2,3,4],[1,0,2,3,4],rfl,rfl,?_,by decide⟩
  intro n
  simp
  exact or_left_comm

/-- The 1745 defence, §§26–28. The writer accepts the causal maxim
    on moral evidence while disputing a classification of its warrant. -/
theorem evidence {J : Type} (accepts intuitive demonstrative moral : J → Prop)
    (m : J) (a : accepts m) (e : moral m)
    (i : ¬ intuitive m) (d : ¬ demonstrative m) :
    (∃ j, moral j ∧ accepts j ∧ ¬ intuitive j ∧ ¬ demonstrative j) ∧
    ¬ (∀ j, ¬ intuitive j → ¬ demonstrative j → ¬ accepts j) :=
  ⟨⟨m,e,a,i,d⟩, fun charge => charge m i d a⟩

/-- T 1.3.11. Count faces, then regroup by mark. -/
def die : List Bool := [true,true,true,true,false,false]
theorem faces :
    die.length = 6 ∧ (die.filter id).length = 4 ∧
    (die.filter Bool.not).length = 2 ∧
    ∀ w : Nat, 0 < w →
      (die.filter id).length * w - (die.filter Bool.not).length * w = 2*w ∧
      0 < 2*w := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro w hw
  change 4*w - 2*w = 2*w ∧ 0 < 2*w
  omega

/-- T 1.3.15 rule 7. A temperature recorded as an integer on a
    constructed scale is pleasant through k, then painful. -/
def pleasant (k n : Nat) : Int := if n ≤ k then n else -1

theorem heat (k : Nat) (onset : 0 < k) :
    (∀ a b, a < b → b ≤ k → pleasant k a < pleasant k b) ∧
    0 < pleasant k k ∧ pleasant k (k+1) < 0 ∧
    ¬ (∀ a b, a < b → pleasant k a < pleasant k b) := by
  have hi : 0 < pleasant k k := by simp [pleasant,onset]
  have low : pleasant k (k+1) < 0 := by simp [pleasant,Nat.not_succ_le_self]
  refine ⟨?_,hi,low,fun rule => ?_⟩
  · intro a b lt lim
    simp [pleasant,lim,Nat.le_of_lt (Nat.lt_of_lt_of_le lt lim),lt]
  · have := rule k (k+1) (Nat.lt_succ_self k)
    omega

/-- T 1.3.15, rule 8. Two occasions, equal antecedent and different
    immediate outcomes. The added condition is required to vary. -/
theorem assistance {X Y : Type} (candidate : X → Nat) (other : X → Y)
    (effect : X → Bool) (u v : X) (same : candidate u = candidate v)
    (noneYet : effect u = false) (later : effect v = true) :
    (¬ ∃ f : Nat → Bool, ∀ x, f (candidate x) = effect x) ∧
    ((∃ f : Nat → Y → Bool, ∀ x, f (candidate x) (other x) = effect x) →
      other u ≠ other v) := by
  constructor
  · rintro ⟨f,h⟩
    apply Bool.false_ne_true
    rw [← noneYet, ← later, ← h, ← h v, same]
  · rintro ⟨f,h⟩ eq
    apply Bool.false_ne_true
    rw [← noneYet, ← later, ← h, ← h v, same, eq]

/-- The doubt about a judgment can itself be doubted. Compare
    (n+2)/(2n+2) to 1/2 and to the next fraction by cross-products. -/
theorem diminishing :
    (∀ n : Nat, 0 < 2*n+2 ∧ 2*n+2 < 2*(n+2)) ∧
    (∀ n : Nat, (n+3)*(2*n+2) < (n+2)*(2*n+4)) := by
  refine ⟨fun _ => by omega, ?_⟩
  intro n
  rw [Nat.add_mul, Nat.add_mul n 2]
  rw [Nat.mul_add n, Nat.mul_add n]
  omega

/-- Dissertation §1. Joy and grief linger as the prospect changes.
    Hume calls the resulting mixtures hope and fear. -/
theorem traces (remain fresh : Nat) (pos : 0 < remain) (fades : remain < fresh) :
    ∃ joy grief : Bool → Nat,
      (∀ t, 0 < joy t ∧ 0 < grief t) ∧
      (∀ t, joy t + grief t = remain + fresh) ∧
      joy true > grief true ∧ grief false > joy false := by
  refine ⟨fun t => if t then fresh else remain,fun t => if t then remain else fresh,
    ?_,?_,fades,fades⟩
  · intro i; cases i <;> simp <;> omega
  · intro i; cases i <;> simp [Nat.add_comm]

/-- M 3.4–6. Scarcity is relational. Changes of supply or demand
    can reverse the comparison for the same kind of good. -/
theorem water :
    ∃ (need supply : Bool → Bool → Nat),
      (∀ t, need t true = need t false) ∧
      (∀ t g, (supply t g < need t g ↔ t = g)) ∧
      ¬ (∃ exclusive : Bool → Prop, ∀ t g, exclusive g ↔ supply t g < need t g) := by
  refine ⟨fun _ _ => 2,fun t g => if t = g then 1 else 3,
    fun _ => rfl,?_,?_⟩
  · intro t g; cases t <;> cases g <;> decide
  · rintro ⟨_,h⟩
    exact (by decide : ¬ (3:Nat) < 2) ((h false true).mp ((h true true).mpr (by decide)))

/-- M, A Dialogue §26. A single comparison 'move to the lower side'
    selects opposite directions when the local slopes are reversed. -/
theorem rivers :
    ∃ h : Bool → Bool → Nat, (∀ bank, ∃ side, h bank side < h bank (!side)) ∧
      ¬ (∃ side, ∀ bank, h bank side < h bank (!side)) := by
  refine ⟨fun b s => if b = s then 0 else 1,fun b => ⟨b,?_⟩,?_⟩
  · cases b <;> decide
  · rintro ⟨s,h⟩
    cases s
    · exact (by decide : ¬ (1:Nat) < 0) (h true)
    · exact (by decide : ¬ (1:Nat) < 0) (h false)

/-- Idea of a Perfect Commonwealth §§11–16. Only two specified
    sufficient objections to a rejection, not an exhaustive law of passage. -/
def refer (senators counties : Nat) : Prop := 10 ≤ senators ∨ 5 ≤ counties
theorem petition :
    refer 10 0 ∧ refer 0 5 ∧ ¬ refer 9 4 ∧
      (∀ a b c d, a ≤ c → b ≤ d → refer a b → refer c d) := by
  unfold refer
  refine ⟨by decide,by decide,by decide,?_⟩
  intro a b c d
  omega

/-- Assume simple majorities within the hundred counties, each with
    a hundred voting representatives. Exhibit a winning tally and a
    lower bound on the product of two majorities. -/
def votes : Nat → Nat := fun county => if county < 51 then 51 else 0
def tally (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => tally f n + f n

theorem counties :
    (∀ i, i < 100 → (50 < votes i ↔ i < 51)) ∧
    tally (fun i => if 50 < votes i then 1 else 0) 100 = 51 ∧
    tally votes 100 = 2601 ∧ 2601 < 100 * 100 - (2601:Nat) ∧
    (∀ n k : Nat, 50 < n → 50 < k → 2601 ≤ n*k) := by
  refine ⟨?_,by decide,by decide,by decide,fun _ _ h j => Nat.mul_le_mul h j⟩
  intro i _
  unfold votes
  split <;> omega

/-- Of the Jealousy of Trade §6. Transaction counts and the share
    mediated are separate. A doubled market can mask a falling share. -/
theorem brokers (n : Nat) (pos : 0 < n) :
    2*n < 3*n ∧ (3*n)*(4*n) < (2*n)*(8*n) ∧
      (∃ later : Nat, 0 < later ∧ later < 2*n ∧ later < 3*n) := by
  refine ⟨by omega,?_,n,pos,by omega,by omega⟩
  rw [Nat.mul_mul_mul_comm 3 n, Nat.mul_mul_mul_comm 2 n]
  exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.mul_pos pos pos)

/-- First Enquiry XI. A lack of warrant for drawing a consequence
    and a lack of practical influence are different claims. -/
theorem influence :
    ∃ (licensed accepts acts : Bool → Prop),
      (∀ i, ¬ licensed i) ∧ (∀ i, accepts i ↔ acts i) ∧ acts true ∧ ¬ acts false ∧
      ¬ (∀ i, ¬ licensed i → ¬ acts i) := by
  exact ⟨fun _ => False, fun i => i = true,fun i => i = true, fun _ => id,
    fun _ => Iff.rfl,rfl,Bool.false_ne_true,fun h => h true id rfl⟩

/-- Immortality §§30–33. Observed proportional decline at every
    positive level leaves the unobserved endpoint open under the
    observed data alone. -/
theorem dissolution :
    ∃ a b : Nat → Nat, (∀ n, 0 < n → a n = 2*n ∧ b n = 2*n) ∧
      a 0 = 0 ∧ b 0 > 0 ∧
      ¬ (∀ f : Nat → Nat, (∀ n, 0 < n → f n = 2*n) → f 0 = 0) := by
  let b := fun n => if n = 0 then 1 else 2*n
  have eq : ∀ n, 0 < n → b n = 2*n := fun n h => if_neg (Nat.ne_of_gt h)
  exact ⟨fun n => 2*n,b,fun n h => ⟨rfl,eq n h⟩, rfl,by decide,
    fun h => Nat.succ_ne_zero 0 (h b eq)⟩

/-- T 1.3.13.6. Represent exact successive copying by a preserved
    relation, then compare it with the weaker 'one detail may slip'. -/
theorem editions {X : Type} (volume : Nat → X) (claim : X → Prop)
    (faithful : ∀ i, claim (volume i) ↔ claim (volume (i+1))) :
    (∀ n, claim (volume 0) ↔ claim (volume n)) ∧
    (∀ n : Nat, 1 < n → ∃ detail : Nat → Nat, (∀ i, detail (i+1) = detail i + 1) ∧
      detail n > detail 0 + 1) := by
  constructor
  · intro n
    induction n with
    | zero => exact Iff.rfl
    | succ i h => exact h.trans (faithful i)
  · exact fun _ h => ⟨id,fun _ => rfl,h⟩

/-- §§5,31 of the withdrawn essay on immortality. Preserving a
    subject's material is weaker than preserving a history. -/
theorem clay :
    ∃ base : Bool → Nat, ∃ life : Bool → Nat → Prop,
      base true = base false ∧ (∀ i, ∃ n, life i n) ∧
      (∀ n, life true n → ¬ life false n) ∧
      ¬ (∃ f : Nat → Nat → Prop, ∀ i n, life i n ↔ f (base i) n) := by
  let life := fun i : Bool => fun n : Nat => n = if i then 1 else 0
  refine ⟨fun _ => 0,life,rfl,fun _ => ⟨_,rfl⟩,?_,?_⟩
  · intro n h k
    exact Nat.succ_ne_zero 0 (h.symm.trans k)
  · rintro ⟨_,h⟩
    exact Nat.succ_ne_zero 0 ((h false 1).mpr ((h true 1).mp rfl))

end Read.Hume

namespace Scope.Hume
open Read.Hume

/-- 在指定的另一个场合，把若无前者就无后者当作单向相随已经保证的结果。 -/
theorem altered_otherSource : ¬ (
    (∀ A B : Bool → Prop, A true → B true → (∀ i, A i → B i) → (¬ A false → ¬ B false))) := by
  exact Read.Hume.otherSource

/-- 去掉双方都已表明共同利益并为对方所知这一项。 -/
theorem altered_rowers : ¬ (
    ∀ I S E P : Bool → Prop, (∀ p : Bool, I p → S (!p) → E p) → (∀ p, I p → E p → P p) → (∀ p, I p) → ∀ p, E p ∧ P p) := by
  intro h
  have result := h (fun _ => True) (fun _ => False) (fun _ => False)
    (fun _ => False) (fun _ _ e => e) (fun _ _ e => e) (fun _ => trivial) true
  exact result.1

end Scope.Hume
