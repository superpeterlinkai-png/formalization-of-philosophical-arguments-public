/- Interpretive tests. Times, possibilities and individual acts are
   editorial parameters. They are not a translation of a whole logic. -/
namespace Read.Aristotle

/-- Int. 9, 19a23–39. At each continuation one outcome obtains. The two
    continuations share the question asked today. No truth value at the
    earlier date is assigned to a particular future-tensed utterance. -/
theorem seaBattle :
    ∃ battle : Bool → Prop, (∀ h, battle h ∨ ¬ battle h) ∧
      ¬ ((∀ h, battle h) ∨ (∀ h, ¬ battle h)) := by
  refine ⟨fun h => h = true, ?_, ?_⟩
  · intro h
    cases h
    · exact Or.inr Bool.false_ne_true
    · exact Or.inl rfl
  · rintro (all | none)
    · exact Bool.false_ne_true (all false)
    · exact none true rfl

/-- EN III.1. One act description is held fixed. Avoid importing the
    choice under ordinary conditions into the emergency. We assume the
    internal origin and the knowledge of particulars in this instance. -/
theorem jettison {T : Type} (internal informed chosen : T → Prop)
    (calm storm : T) (normally : ¬ chosen calm) (thenChosen : chosen storm)
    (moves : internal storm) (sees : informed storm) :
    calm ≠ storm ∧ (internal storm ∧ informed storm) ∧
      ¬ (∀ t, chosen t) := by
  exact ⟨fun e => normally (e.symm ▸ thenChosen), ⟨moves, sees⟩,
    fun all => normally (all calm)⟩

/-- EN III.2. A voluntary act without choice suffices. The witness need
    not be a child if an unplanned act supplies the example. -/
theorem voluntaryWider {A : Type} (voluntary deliberate : A → Prop)
    (inclusion : ∀ a, deliberate a → voluntary a)
    (witness : ∃ a, voluntary a ∧ ¬ deliberate a) :
    (∀ a, deliberate a → voluntary a) ∧ ¬ (∀ a, voluntary a → deliberate a) := by
  obtain ⟨a, v, n⟩ := witness
  exact ⟨inclusion, fun all => n (all a v)⟩

/-- Pol. III.8. Compare two hypothetical cities in which the governing
    groups are both majorities. In one a wealth qualification gives the
    rulers their position. The model represents just that proviso. -/
theorem wealthyMajority :
    ∃ (rulers people : Bool → Nat) (byWealth : Bool → Prop),
      (∀ c, 2 * rulers c > people c ∧ rulers c < people c) ∧
      byWealth true ∧ ¬ byWealth false ∧
      ¬ ∃ test : Nat → Nat → Prop, ∀ c, test (rulers c) (people c) ↔ byWealth c := by
  refine ⟨fun _ => 3, fun _ => 5, fun c => c = true, fun _ => (by decide : 2 * 3 > 5 ∧ 3 < 5),
    rfl, Bool.false_ne_true, ?_⟩
  rintro ⟨_, h⟩
  exact Bool.false_ne_true ((h false).mp ((h true).mpr rfl))


/- Sophistical Refutations 4. One agent throughout, two dates. -/
theorem together :
    ∃ sitting walking : Bool → Prop,
      sitting false ∧ (∃ t, walking t) ∧ ¬ ∃ t, sitting t ∧ walking t := by
  refine ⟨fun x => x = false,fun x => x = true,rfl,⟨true,rfl⟩,?_⟩
  rintro ⟨_,rfl,h⟩
  cases h

/- Prior Analytics I.9. A local reading, quantifying over the
   cases of an individual picked out by the subject term here. -/
def Across {W X : Type} (B A : W → X → Prop) (here : W) :=
  ∀ x, B here x → ∀ w, A w x
def At {W X : Type} (B A : W → X → Prop) (here : W) :=
  ∀ x, B here x → A here x

theorem major {W X : Type} (A B C : W → X → Prop) (w : W) :
    (Across B A w → At C B w → Across C A w) ∧
    (∃ a b c : Bool → Unit → Prop, At b a true ∧ Across c b true ∧
      At c a true ∧ ¬ Across c a true) ∧
    (∃ a b c : Bool → Unit → Prop, (∀ i, At b a i) ∧ At c b true ∧
      ¬ Across c a true) := by
  let move := fun (v : Bool) (_ : Unit) => v = true
  let all := fun (_ : Bool) (_ : Unit) => True
  refine ⟨fun m n x h => m x (n x h),
    ⟨move,all,all,fun _ _ => rfl,fun _ _ _ => trivial,fun _ _ => rfl,?_⟩,
    ⟨move,move,all,fun _ _ => id,fun _ _ => rfl,?_⟩⟩ <;>
    exact fun h => Bool.false_ne_true (h () trivial false)

/- II.27. Is the supplied instance by itself enough for the
   universal claim whatever further cases turn up? -/
theorem pittacus {X : Type} (wise : X → Prop) (p : X) (hp : wise p) :
    (∀ good : X → Prop, good p → ∃ x, wise x ∧ good x) ∧
    ((∀ good : X → Prop, good p → ∀ x, wise x → good x) ↔
      ∀ x, wise x → x = p) := by
  refine ⟨fun _ h => ⟨p,hp,h⟩,?_,?_⟩
  · intro h
    exact h (fun x => x = p) rfl
  · intro h g m x k
    rw [h x k]
    exact m

/- Physics II.5. Mark off an outcome which could be the end of
   a choice, and which is neither necessary nor usual. -/
def Fortunate (outcome selectable regular intended : Prop) :=
  outcome ∧ selectable ∧ ¬regular ∧ ¬intended

theorem recovery :
    ∃ goes paid aim : Bool → Prop, (∀ i, goes i ∧ paid i) ∧
      (∀ i, Fortunate (paid i) True False (aim i) ↔ i = false) ∧
      ¬ ∃ label : Prop → Prop → Prop, ∀ i,
        label (goes i) (paid i) ↔ Fortunate (paid i) True False (aim i) := by
  let aim := fun i => i = true
  have lucky : Fortunate True True False (aim false) :=
    ⟨trivial,trivial,id,Bool.false_ne_true⟩
  have plan : ¬Fortunate True True False (aim true) := fun h => h.2.2.2 rfl
  refine ⟨fun _ => True,fun _ => True,aim,fun _ => ⟨trivial,trivial⟩,?_,?_⟩
  · rintro (_|_)
    · exact ⟨fun _ => rfl, fun _ => lucky⟩
    · exact ⟨fun h => (plan h).elim,fun e => (Bool.false_ne_true e.symm).elim⟩
  · rintro ⟨_,all⟩
    exact plan ((all true).mp ((all false).mpr lucky))

/- A division into halves can be refined at any stage. k records
   a finite number of actual divisions, not a completed infinity. -/
def pieces : Nat → Nat
  | 0 => 1
  | n+1 => pieces n + pieces n

theorem bisect (n : Nat) :
    pieces n = 2^n ∧ n < pieces n ∧
    ¬ ∃ m, ∀ k, pieces k ≤ pieces m := by
  have ex (k) : pieces k = 2^k ∧ k < pieces k := by
    induction k with
    | zero => exact ⟨rfl,by decide⟩
    | succ t h =>
      rw [pieces,Nat.pow_succ,← h.1]
      omega
  refine ⟨(ex n).1,(ex n).2,?_⟩
  rintro ⟨m,b⟩
  exact Nat.not_lt_of_ge (b (pieces m)) (ex (pieces m)).2

/- Generation and Corruption II.3–4. The coordinates record
   hot/cold and moist/dry. An edge changes one determination. -/
abbrev Body := Bool × Bool
def single (x y : Body) :=
  (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (x.1 ≠ y.1 ∧ x.2 = y.2)
theorem opposite (x y : Body) (temp : x.1 ≠ y.1) (moist : x.2 ≠ y.2) :
    ¬single x y ∧ (x.1,y.2) ≠ (y.1,x.2) ∧
    ∀ z, single x z ∧ single z y ↔ z = (x.1,y.2) ∨ z = (y.1,x.2) := by
  refine ⟨fun h => h.elim (fun t => temp t.1) (fun t => moist t.2),
    by intro h; have e := congrArg Prod.fst h; exact temp e,?_⟩
  intro z
  constructor
  · rintro ⟨(a|a),(b|b)⟩
    · exact (temp (a.1.trans b.1)).elim
    · exact .inl (Prod.ext a.1.symm b.2)
    · exact .inr (Prod.ext b.1 a.2.symm)
    · exact (moist (a.2.trans b.2)).elim
  · rintro (rfl|rfl)
    · exact ⟨.inl ⟨rfl,moist⟩,.inr ⟨temp,rfl⟩⟩
    · exact ⟨.inr ⟨temp,rfl⟩,.inl ⟨rfl,moist⟩⟩

/- II.11. A kind can recur in an alternating succession.
   This construction uses the position as the token identifier. -/
theorem recurrence :
    ∃ kind : Nat → Bool, (∀ i, kind (i+1) ≠ kind i ∧ kind (i+2) = kind i) ∧
      (∀ n, ∃ j, n < j ∧ kind j = kind n ∧ j ≠ n) ∧
      (∀ i j, kind i = kind j ↔ i%2 = j%2) := by
  let k := fun i : Nat => decide (i % 2 = 0)
  have s (i : Nat) : k (i+1) ≠ k i ∧ k (i+2) = k i := by
    simp [k]
    omega
  exact ⟨k,s,fun i => ⟨i+2,by omega,(s i).2,by omega⟩,by intros; simp [k]; omega⟩

/- Generation of Animals II.1. If both organs have already
   formed, size alone (under a common threshold) fails to
   account for the stated order of their appearance. -/
def Visible (formed : Prop) (size threshold : Nat) :=
  formed ∧ threshold ≤ size

theorem lung (h l d : Nat) (larger : h < l) (heart lungs : Prop)
    (seen : Visible heart h d) (notYet : ¬ Visible lungs l d) :
    ¬ lungs ∧ (∃ e, Visible True h d ∧ ¬ Visible True l e) :=
  ⟨fun x => notYet ⟨x,Nat.le_trans seen.2 (Nat.le_of_lt larger)⟩,
    l+1,⟨trivial,seen.2⟩,fun v => Nat.not_lt_of_ge v.2 (Nat.lt_succ_self l)⟩

/- On Memory 2. A finite chain of cues. Adjacency is symmetric
   here. The text does not require all associations to be so. -/
def Span (p high n : Nat) := ∀ i, i ≤ high → i ≤ p+n ∧ p ≤ i+n

theorem middle (p n : Nat) :
    (Span p (2*n) n ↔ p = n) ∧
    ∀ r, Span p (2*n) r → n ≤ r := by
  have ends (r : Nat) (h : Span p (2*n) r) := And.intro (h 0 (by omega)) (h (2*n) (by omega))
  refine ⟨⟨fun h => ?_,?_⟩,fun r h => ?_⟩
  · have e := ends n h
    omega
  · rintro rfl i k
    omega
  · have e := ends r h
    omega

/- Nicomachean Ethics V.4. An excess removed from one side
   must be added to the other. Integral unit of measurement. -/
theorem redress (x y : Int) (larger : y ≤ x) :
    (∀ d : Int, x-d = y+d ↔ x-y = 2*d) ∧
    ((∃ d : Int, 0 ≤ d ∧ x-d = y+d) ↔ (x-y)%2 = 0) ∧
    (∀ a b : Int, x-a = y+a → x-b = y+b → a = b) := by
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intros; omega
  · rintro ⟨d,_,e⟩; omega
  · intro s
    exact ⟨(x-y)/2,by omega,by omega⟩
  · intros; omega

/- Politics V.1. Equal by one criterion and unequal by another. -/
theorem factions {C X : Type} (same : C → X → X → Prop) (p q : X)
    (free rich : C) (f : same free p q) (r : ¬same rich p q) :
    ¬ (∀ c d, same c p q → same d p q) ∧
    ¬ (∀ c d, ¬same c p q → ¬same d p q) ∧ free ≠ rich := by
  refine ⟨fun h => r (h free rich f),fun h => h rich free r f,?_⟩
  rintro e
  exact r (e ▸ f)

/- Constitution of the Athenians 68–69. A change in one vote
   switches one ballot of each kind between the effective and
   discarded urns. A tie goes to the defendant. -/
theorem ballots (pierced solid : Nat) :
    ((pierced+1 > solid ∧ ¬ pierced > solid+1) ↔
       pierced = solid ∨ pierced = solid+1) ∧
    (pierced + (solid+1) = (pierced+1) + solid) ∧
    (∀ n, pierced + solid = 2*n →
      ((pierced+1 > solid ∧ ¬ pierced > solid+1) ↔ pierced = solid)) := by
  refine ⟨?_,?_,?_⟩
  · omega
  · omega
  · intros; omega

/- APr I.31. Fix a length and a reference side. Quantify over
   possible assignments to the unexplained classifier only. -/
theorem division {A : Type} (L : A → Prop) (d : A) (length : L d) :
    (∀ C : A → Prop, (∀ x, L x → ¬ C x ∨ C x) → ¬ C d ∨ C d) ∧
    ¬ (∀ C : A → Prop, (∀ x, L x → ¬ C x ∨ C x) → ¬ C d) ∧
    ¬ (∀ C : A → Prop, (∀ x, L x → ¬ C x ∨ C x) → C d) :=
  ⟨fun _ h => h _ length,fun h => h (fun _ => True)
    (fun _ _ => .inr trivial) trivial,fun h => h (fun _ => False) (fun _ _ => .inl id)⟩

/- APr I.23 gives the role of the impossibility. Supply the arithmetic
   of the lowest-terms argument separately, cf. Heiberg III, App. 27. -/
theorem diagonal (m n : Nat) (eq : m*m = 2*(n*n)) :
    (∃ p, m = 2*p) ∧ (∃ q, n = 2*q) ∧
    ¬ (∀ k : Nat, k ∣ m → k ∣ n → k = 1) := by
  have even {a b : Nat} (h : a*a = 2*b) : ∃ k, a = 2*k := by
    have e := Nat.mul_mod a a 2
    rw [h,Nat.mul_mod_right] at e
    rcases Nat.mod_two_eq_zero_or_one a with z|o
    · exact ⟨a/2,by omega⟩
    · rw [o] at e
      contradiction
  obtain ⟨p,rfl⟩ := even eq
  have h : n*n = 2*(p*p) :=
    Nat.mul_left_cancel (by decide : 0 < 2) (eq.symm.trans (by ac_rfl))
  obtain ⟨q,rfl⟩ := even h
  exact ⟨⟨p,rfl⟩,⟨q,rfl⟩,fun s =>
    absurd (s 2 ⟨p,rfl⟩ ⟨q,rfl⟩) (by decide)⟩

/-- 《分析前篇》I.6，28a17–26。先换位回到第一格，随后说也可归谬或取出一项。取出的 Ν 同时承受两个谓词。 -/
theorem exposition :
    ∀ {A : Type} (M : A → Prop), (∀ P R : A → Prop, (∀ x, M x → P x) → (∀ x, M x → R x) → ∃ x, R x ∧ P x) ↔ ∃ x, M x := by
  intro A M
  constructor
  · intro rule
    obtain ⟨x,m,_⟩ := rule M M (fun _ => id) (fun _ => id)
    exact ⟨x,m⟩
  · rintro ⟨x,m⟩ P R p r
    exact ⟨x,r x m,p x m⟩

/-- PA I.2, 642b10–20. A class formed below just one side of the
    division must stay on that side. The right side detects exactly
    when that restriction prevents a class from containing the kind. -/
theorem scatteredKind {X : Type} (K A : X → Prop) :
    (¬ ∃ B : X → Prop, (∀ x, K x → B x) ∧
      ((∀ x, B x → A x) ∨ (∀ x, B x → ¬ A x))) ↔
    ∃ x y, K x ∧ K y ∧ A x ∧ ¬ A y := by
  constructor
  · intro h
    have a : ∃ x, K x ∧ A x := by
      apply Classical.byContradiction
      intro none
      exact h ⟨K, fun _ k => k, Or.inr (fun x k p => none ⟨x,k,p⟩)⟩
    have b : ∃ y, K y ∧ ¬ A y := by
      apply Classical.byContradiction
      intro none
      exact h ⟨K, fun _ k => k, Or.inl (fun y k =>
        Classical.byContradiction (fun n => none ⟨y,k,n⟩))⟩
    obtain ⟨x,kx,ax⟩ := a
    obtain ⟨y,ky,ay⟩ := b
    exact ⟨x,y,kx,ky,ax,ay⟩
  · rintro ⟨x,y,kx,ky,ax,ay⟩ ⟨B,all,side⟩
    exact side.elim (fun p => ay (p y (all y ky))) (fun n => n x (all x kx) ax)

/-- PA I.3, 643b10–26. An extensional test on a fixed stock of
    differentiae. Which differences matter to an animal's nature is
    left open, as is the finiteness of the stock. -/
theorem combinedMarks {X I : Type} (K : X → Prop) (F : I → X → Prop) :
    (∃ S : I → Prop, ∀ x, K x ↔ ∀ i, S i → F i x) ↔
    ∀ y, ¬ K y → ∃ i, (∀ x, K x → F i x) ∧ ¬ F i y := by
  constructor
  · rintro ⟨S,e⟩ y out
    apply Classical.byContradiction
    intro none
    apply out
    apply (e y).mpr
    intro i si
    exact Classical.byContradiction (fun n =>
      none ⟨i, fun x hx => (e x).mp hx i si, n⟩)
  · intro h
    refine ⟨fun i => ∀ x, K x → F i x, fun x => ⟨fun k _ f => f x k, ?_⟩⟩
    intro all
    apply Classical.byContradiction
    intro out
    obtain ⟨i,f,n⟩ := h x out
    exact n (all i f)

end Read.Aristotle

namespace Scope.Aristotle
open Read.Aristotle

/-- 把每个未来分支上的二择，读成有一项已在所有分支确定。 -/
theorem altered_seaBattle : ¬ (
    ∃ B : Bool → Prop, ((∀ w, B w) ∨ (∀ w, ¬ B w)) ∧ ¬ ((∀ w, B w) ∨ (∀ w, ¬ B w))) := by
  rintro ⟨_,settled,openCase⟩
  exact openCase settled

/-- 把并非无论何时都肯抛货，换成从无一次肯抛。 -/
theorem altered_jettison : ¬ (
    ∀ {T : Type} (I K C : T → Prop) (a b : T), ¬ C a → C b → I b → K b → a ≠ b ∧ (I b ∧ K b) ∧ (∀ t, ¬ C t)) := by
  intro h
  have ex := h (fun _ => True) (fun _ => True) (fun t => t = true) false true
    (by decide) rfl trivial trivial
  exact ex.2.2 true rfl

end Scope.Aristotle
