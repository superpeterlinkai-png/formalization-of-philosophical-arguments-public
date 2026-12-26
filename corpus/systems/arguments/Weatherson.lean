namespace Read.Weatherson

/- Caprice, §5. P indexes candidate probabilities. Once expected
   returns have been computed, all we use is weak comparison. -/
def Permits {P I : Type} (possible : P → Prop) (ok : I → P → Prop) :=
  ∃ g : P → Prop, (∃ p, g p) ∧ (∀ p, g p → possible p) ∧
    ∀ i p, g p → ok i p

theorem caprice {P I : Type} (allowed : P → Prop) (ok : I → P → Prop) :
    Permits allowed ok ↔ ∃ p, allowed p ∧ ∀ i, ok i p := by
  constructor
  · rintro ⟨g,⟨p,h⟩,sub,works⟩
    exact ⟨p,sub _ h,fun i => works i p h⟩
  · rintro ⟨p,h,a⟩
    exact ⟨fun t => t = p,⟨p,rfl⟩,by rintro _ rfl; exact h,by rintro i _ rfl; exact a i⟩

def trade (step : Bool) (value : Int) :=
  if step then 5 ≤ value else value ≤ 0

theorem exchangeLoss :
    let p : Int → Prop := fun x => -1 ≤ x ∧ x ≤ 6
    (∀ i, ∃ v, p v ∧ trade i v) ∧ ¬ Permits p trade := by
  dsimp
  constructor
  · intro i
    cases i
    · exact ⟨-1,by decide,by unfold trade; decide⟩
    · exact ⟨6,by decide,by unfold trade; decide⟩
  · rw [caprice]
    rintro ⟨v,_,h⟩
    have a : 5 ≤ v := h true
    have b : v ≤ 0 := h false
    omega

/- Logic-relative probabilities. Unit point mass at a node.
   P and Q below are interpreted propositions. Object-level disjunction
   and conjunction are local, object-level negation looks ahead. -/
def mass {N : Type} (a : N) (p : N → Prop) [Decidable (p a)] : Nat :=
  if p a then 1 else 0

theorem valuation {N : Type} (i : N) (p q : N → Prop)
    [Decidable (p i)] [Decidable (q i)] :
    ((∀ j, ¬p j) → mass i p = 0) ∧ ((∀ j, p j) → mass i p = 1) ∧
    ((∀ j, p j → q j) → mass i p ≤ mass i q) ∧
    mass i p + mass i q =
      mass i (fun j => p j ∨ q j) + mass i (fun j => p j ∧ q j) := by
  unfold mass
  constructor
  · intro n
    exact if_neg (n i)
  constructor
  · intro h
    exact if_pos (h i)
  constructor
  · intro le
    by_cases h : p i
    · rw [if_pos h,if_pos (le i h)]; exact Nat.le_refl 1
    · rw [if_neg h]; exact Nat.zero_le _
  · by_cases hp : p i <;> by_cases hq : q i <;> simp [hp,hq]

def FutureNot {N : Type} (rel : N → N → Prop) (p : N → Prop) (n : N) :=
  ∀ m, rel n m → ¬p m

theorem fork {N : Type} (r : N → N → Prop) (p : N → Prop) (s t : N)
    [Decidable (p s)] [Decidable (FutureNot r p s)]
    (no : ¬p s) (can : r s t) (later : p t) :
    mass s p = 0 ∧ mass s (FutureNot r p) = 0 ∧
    mass s (fun j => p j ∨ FutureNot r p j) = 0 := by
  have openCase : ¬ FutureNot r p s := fun h => h t can later
  exact ⟨if_neg no,if_neg openCase,if_neg (fun h => h.elim no openCase)⟩

/- 'True, Truer, Truest' §6. Antisymmetry, lower bound and
   greatest-lower-bound are separated from the comparability at issue. -/
theorem linearCost {T : Type} (le : T → T → Prop) (neg : T → T)
    (meet : T → T → T) (lo : T)
    (refl : ∀ a, le a a) (bottom : ∀ a, le lo a)
    (anti : ∀ a b, le a b → le b a → a = b)
    (glb : ∀ x a b, le x a → le x b → le x (meet a b))
    (clash : ∀ a, meet a (neg a) = lo) (twice : ∀ a, neg (neg a) = a)
    (v : T) (compare : le v (neg v) ∨ le (neg v) v) :
    v = lo ∨ v = neg lo := by
  rcases compare with a | b
  · have l := glb _ _ _ (refl _) a
    rw [clash] at l
    exact .inl (anti _ _ l (bottom _))
  · have l := glb _ _ _ b (refl _)
    rw [clash] at l
    have m := congrArg neg (anti _ _ l (bottom _))
    rw [twice] at m
    exact .inr m

def Varies {X Y : Type} (f g : X → Option Y) :=
  ∃ x y z, f x = some y ∧ g x = some z ∧ y ≠ z

theorem domain :
    ∃ f g : Bool → Option Bool, f ≠ g ∧ (∃ x, f x = some true ∧ g x = some true) ∧
      ¬ Varies f g ∧ Varies f (fun _ => some false) := by
  let f := fun _ : Bool => some true
  let g := fun x : Bool => if x then some true else none
  refine ⟨f,g,fun e => ?_,⟨true,rfl,rfl⟩,?_,false,true,false,rfl,rfl,by decide⟩
  · have h : some true = none := congrFun e false
    contradiction
  · rintro ⟨x,y,z,h,k,n⟩
    have l : true = y := Option.some.inj h
    cases x
    · have bad : none = some z := k
      cases bad
    · exact n (l.symm.trans (Option.some.inj k))

/- A fragment of combinatorial independence (T). Recombining two
   kinds in a world with exactly two things is a stronger demand than
   permitting each kind to occur both alone and with company. -/
def AllowedPair (a b : Bool) := a = b

theorem mixedWorld :
    (∀ a : Bool, (∃ x, x = a) ∧ ∃ y, AllowedPair a y) ∧
      (∃ x y, AllowedPair x y) ∧ ¬ AllowedPair true false :=
  ⟨fun a => ⟨⟨a,rfl⟩,a,rfl⟩,⟨true,true,rfl⟩,Bool.noConfusion⟩

/- Salient information is represented by still-open cases, reversing
   inclusion of sets of premises in the simplified epistemic account. -/
def Under {W : Type} (live p q : W → Prop) := ∀ w, live w → p w → q w
theorem conditional {W : Type} (i j p q : W → Prop)
    (more : ∀ w, j w → i w) :
    (Under i p q → Under j p q) ∧
    (Under j p q → (¬Under i p q ↔ ∃ w, i w ∧ ¬j w ∧ p w ∧ ¬q w)) := by
  refine ⟨fun h w l => h w (more w l),?_⟩
  intro yes
  constructor
  · intro n
    apply Classical.byContradiction
    intro no
    apply n
    intro w hi hp
    apply Classical.byContradiction
    intro hq
    exact no ⟨w,hi,fun hj => hq (yes w hj hp),hp,hq⟩
  · rintro ⟨w,hi,_,hp,hq⟩ h
    exact hq (h w hi hp)

/- A fiction can explicitly settle a derivative description which
   the allowed grounds in the description do not sustain. -/
def Supports {X : Type} (story ground : X → Prop) :=
  ∃ x, story x ∧ ground x
theorem fiction {X : Type} (details ground verdict : X → Prop)
    (basis : ∀ x, verdict x → ground x) (bar : ∀ x, details x → ¬ground x)
    (consistent : ∃ x, details x) :
    (∃ x, details x ∧ ¬verdict x) ∧ ¬ Supports details verdict :=
  ⟨by obtain ⟨x,h⟩ := consistent; exact ⟨x,h,fun g => bar x h (basis x g)⟩,
   fun ⟨x,d,f⟩ => bar x d (basis x f)⟩

/- Margins and Errors. Band is the set of masses left open by
   an interval of fixed width. Avoid treating 'justified' as
   synonymous with knowing every proposition true in that band. -/
def Band (v m x : Int) := v - m ≤ x ∧ x ≤ v + m

theorem inclusion (v r m : Int) (pos : 0 ≤ m) :
    (∀ z, Band v m z → Band r m z) ↔ r = v := by
  constructor
  · intro all
    have left := all (v-m) (by unfold Band; omega)
    have right := all (v+m) (by unfold Band; omega)
    unfold Band at *
    omega
  · rintro rfl z h
    exact h

theorem balance (knows justified : (Int → Prop) → Prop)
    (limit : ∀ p, knows p → ∀ v, Band 830 10 v → p v)
    (reading : justified (Band 832 10)) :
    justified (Band 832 10) ∧ Band 832 10 830 ∧ ¬knows (Band 832 10) ∧
      Band 830 10 821 ∧ ¬Band 832 10 821 := by
  have gap : ¬ Band 832 10 821 := by unfold Band; decide
  have live : Band 830 10 821 := by unfold Band; decide
  exact ⟨reading,by unfold Band; decide,fun k => gap (limit _ k _ live),live,gap⟩

/- A reading of the letter of 16 August 1645 discussed in NE §1.8.
   There need be no single joint way of avoiding each particular fault. -/
theorem particular :
    ∃ avoids : Bool → Bool → Prop, (∀ fault, ∃ way, avoids way fault) ∧
      ¬ ∃ way, ∀ fault, avoids way fault := by
  refine ⟨Eq,fun f => ⟨f,rfl⟩,?_⟩
  rintro ⟨w,h⟩
  exact Bool.false_ne_true ((h false).symm.trans (h true))

/- Ignorant wrongdoing, NE §5.6. The input records whether she
   recognizes the prohibition. Two responses on learning it. -/
def Sensitive (eat : Bool → Bool) := eat false ≠ eat true
theorem hamburger :
    ∃ x y : Bool → Bool, x false = true ∧ x false = y false ∧
      Sensitive x ∧ ¬Sensitive y ∧ ¬∃ r : Bool → Prop, ∀ f, Sensitive f ↔ r (f false) := by
  let x : Bool → Bool := Bool.not
  let y : Bool → Bool := fun _ => true
  have yes : Sensitive x := by unfold Sensitive; decide
  have no : ¬Sensitive y := fun h => h rfl
  refine ⟨x,y,rfl,rfl,yes,no,?_⟩
  rintro ⟨r,h⟩
  exact no ((h y).mpr ((h x).mp yes))

/- Evidence and obligation to revise. Here the support profile is
   the collection of relevant considerations, not every belief. -/
def Change {T E : Type} (rational : T → Prop) (revise : T → T → Prop)
    (support : T → E → Prop) :=
  ∀ a b, rational a → revise a b → ¬(∀ d, support a d ↔ support b d)

theorem newEvidence {T E : Type} (good : T → Prop)
    (mustChange : T → T → Prop) (s : T → E → Prop)
    (law : Change good mustChange s) (a b : T) (ha : good a) (h : mustChange a b)
    (noGain : ∀ x, s b x → s a x) :
    ∃ x, s a x ∧ ¬ s b x := by
  apply Classical.byContradiction
  intro no
  exact law a b ha h (fun d => ⟨fun had =>
    Classical.byContradiction fun lost => no ⟨d,had,lost⟩, noGain d⟩)

/- A correction applied to every settled forecast, not just
   to the first one. -/
def update : Nat → Nat
  | 0 => 76
  | n+1 => update n + 1

theorem tigers (n : Nat) :
    update n = 76 + n ∧ (update n ≤ 162 ↔ n < 87) ∧ update n ≠ update (n+1) := by
  have v (m) : update m = 76 + m := by
    induction m with
    | zero => rfl
    | succ k ih => rw [update,ih,Nat.add_assoc]
  rw [v n,v (n+1)]
  omega

/- Three hypotheses about a jar. Equal weights and equal total
   masses. These finite profiles replace normal densities. -/
inductive Count where | low | middle | high
  deriving DecidableEq
def Peak (f : Count → Nat) (atKey : Count) := ∀ x, x ≠ atKey → f x < f atKey
def blend (f g : Count → Nat) (x : Count) := f x + g x
def symmetric (x k y : Nat) : Count → Nat
  | .low => x
  | .middle => k
  | .high => y
theorem jelly (a m b : Nat) (high : b < m) (low : m < a) :
    Peak (symmetric a m b) .low ∧ Peak (symmetric b m a) .high ∧
    (Peak (blend (symmetric a m b) (symmetric b m a)) .middle ↔ a + b < m + m) := by
  refine ⟨?_,?_,?_⟩
  · intro x h
    cases x <;> simp_all [symmetric] <;> omega
  · intro x h
    cases x <;> simp_all [symmetric] <;> omega
  constructor
  · intro h
    exact h .low (by decide)
  · intro bnd x n
    cases x <;> simp_all [blend,symmetric] <;> omega

/- Word-frequency topic model. A pair of documents reconstructed
   by mixing topic profiles. Same data may have different explanations. -/
def weighted (p q : Bool → Nat) (a b : Nat) (word : Bool) :=
  a*p word + b*q word
theorem vocabulary :
    ∃ p q r s : Bool → Nat,
      p ≠ q ∧ r ≠ s ∧ p ≠ r ∧ p ≠ s ∧
      (∀ w, weighted p q 3 1 w = weighted r s 4 0 w) ∧
      (∀ w, weighted p q 1 3 w = weighted r s 0 4 w) ∧
      (∀ f, f = p ∨ f = q ∨ f = r ∨ f = s → f true + f false = 4) := by
  let p := fun w : Bool => if w then 4 else 0
  let q := fun w : Bool => if w then 0 else 4
  let r := fun w : Bool => if w then 3 else 1
  let s := fun w : Bool => if w then 1 else 3
  refine ⟨p,q,r,s,fun e => ?_,fun e => ?_,fun e => ?_,fun e => ?_,?_,?_,?_⟩
  · exact (by decide : ¬ (4 : Nat) = 0) (congrFun e true)
  · exact (by decide : ¬ (3 : Nat) = 1) (congrFun e true)
  · exact (by decide : ¬ (4 : Nat) = 3) (congrFun e true)
  · exact (by decide : ¬ (4 : Nat) = 1) (congrFun e true)
  · intro w; cases w <;> rfl
  · intro w; cases w <;> rfl
  · rintro f (rfl | rfl | rfl | rfl) <;> rfl

/- The exceptional event in §8.5.1. Count all length-n prefixes of
   a latent stream which have NOT yet reached the stopping goal.
   A prefix that has stopped allows no later actual toss. -/
def stillOpen : Nat → Nat → Nat
  | _, 0 => 0
  | 0, _+1 => 1
  | n+1, h+1 => stillOpen n (h+1) + stillOpen n h

theorem runs (n : Nat) :
    stillOpen n 1 = 1 ∧ stillOpen n 2 = n+1 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    constructor
    · rw [stillOpen,ih.1,stillOpen]
    · rw [stillOpen,ih.1,ih.2]

theorem actualToss (t : Nat) :
    (∀ k, stillOpen 2 2 = 3 ∧ stillOpen (k+2) 2 < 2^(k+2)) ∧
    (stillOpen t 2 = 2^t ↔ t ≤ 1) := by
  have narrow (k : Nat) : stillOpen (k+2) 2 < 2^(k+2) := by
    rw [(runs _).2]
    induction k with
    | zero => decide
    | succ n ih =>
      rw [Nat.pow_succ]
      omega
  refine ⟨fun k => ⟨rfl,narrow k⟩,?_⟩
  match t with
  | 0 => decide
  | 1 => decide
  | n+2 =>
    have bad := narrow n
    omega

/- Upper-envelope calculation, single noisy signal in §9.4.2.
   Unit 1/(4*k). At z=y-x the favorable length on [-k,k]
   is max(0,min(2*k,k+z)). Payoff 4 if coordinated, 0 otherwise. -/
def lengthBelow (k z : Int) := max 0 (min (2*k) (k+z))
def offered (k x y : Int) := 8 * lengthBelow k (y-x)

theorem cutoff (k x y : Int) (unit : 0 < k) (low : 8*k ≤ y) (high : y ≤ 17*k) :
    (x < offered k x y ↔ 9*x < 8*k + 8*y) ∧
      (x = offered k x y ↔ 9*x = 8*k + 8*y) ∧
      (offered k x y < x ↔ 8*k + 8*y < 9*x) := by
  unfold offered lengthBelow
  omega

theorem moveTowardTwo (k x y : Int) (unit : 0 < k) (above : 8*k < y)
    (high : y ≤ 17*k) (eq : x = offered k x y) :
    8*k < x ∧ x < y ∧ 9*(x - 8*k) = 8*(y - 8*k) := by
  have h := (cutoff k x y unit (Int.le_of_lt above) high).2.1.mp eq
  omega

/- Use mass on two cases; compare unnormalised expected payoffs
   without dividing by G or by a zero probability. -/
def Prefers (yes no gain loss : Nat) := no * loss < yes * gain

theorem units (yes no gain loss scale : Nat) (pos : 0 < scale) :
    Prefers yes no (gain*scale) (loss*scale) ↔ Prefers yes no gain loss := by
  unfold Prefers
  rw [←Nat.mul_assoc,←Nat.mul_assoc]
  exact Nat.mul_lt_mul_right pos

theorem exposure (yes no gain : Nat) (risk : 0 < no) (worth : 0 < yes*gain) :
    Prefers yes no gain 0 ∧
    ∃ loss, (∀ l, loss ≤ l → ¬Prefers yes no gain l) ∧
            ∀ l, l < loss → Prefers yes no gain l := by
  let hits := fun n : Nat => yes*gain ≤ no*n
  have h : ∃ n, hits n :=
    ⟨yes*gain,by
      change yes*gain ≤ no*(yes*gain)
      simpa using Nat.mul_le_mul_right (yes*gain) risk⟩
  -- Least crossing, using a finite descent from a known upper bound.
  have least (n : Nat) (ok : hits n) : ∃ k, hits k ∧ ∀ j, j < k → ¬hits j := by
    induction n using Nat.strongInductionOn with
    | ind n ih =>
      by_cases prev : ∃ j, j < n ∧ hits j
      · obtain ⟨j,b,t⟩ := prev
        exact ih j b t
      exact ⟨n,ok,fun j b s => prev ⟨j,b,s⟩⟩
  obtain ⟨n,hn⟩ := h
  obtain ⟨k,hk,minimal⟩ := least n hn
  exact ⟨by simpa [Prefers] using worth,k,
    fun l b => Nat.not_lt.mpr (Nat.le_trans hk (Nat.mul_le_mul_left no b)),
    fun l b => Nat.lt_of_not_ge (minimal l b)⟩

/- Four principles in Reply to commentators. A finding out or
   checking activity may have more than one role. Data: the flashlight,
   open-ended archive search, and reassuring a sceptical colleague. -/
inductive Aim where | light | archive | colleague
  deriving DecidableEq
def findOut : Aim → Prop := fun a => a ≠ .colleague
def checkAgain : Aim → Prop := fun a => a ≠ .archive
inductive Fact where | target | background | unrelated
  deriving DecidableEq
def known (a : Aim) (f : Fact) := f ≠ .target ∨ a = .colleague
def relevant (_ : Aim) (f : Fact) := f ≠ .unrelated
def mayStart (_ : Aim) (f : Fact) := f = .background

-- Domain: those undertakings which the norms of inquiry permit.
def KS (kind : Aim → Prop) (start : Aim → Fact → Prop) :=
  ∀ a, kind a → ∀ f, known a f → relevant a f → start a f
def KP (kind : Aim → Prop) := ∀ a, kind a → ¬known a .target

theorem roles :
    KS findOut mayStart ∧ ¬ KS checkAgain mayStart ∧ KP findOut ∧ ¬ KP checkAgain ∧
    (∃ a, findOut a ∧ checkAgain a) ∧ (∃ a, findOut a ∧ ¬checkAgain a) ∧
    (∃ a, checkAgain a ∧ ¬findOut a) ∧
    (∀ a, ∃ f, known a f ∧ relevant a f ∧ mayStart a f) := by
  have c : checkAgain .colleague := by unfold checkAgain; decide
  have kn : known .colleague .target := Or.inr rfl
  refine ⟨?_,fun h => ?_,?_,fun h => h _ c kn,
    ⟨.light,by unfold findOut; decide,by unfold checkAgain; decide⟩,
    ⟨.archive,by unfold findOut; decide,fun h => h rfl⟩,
    ⟨.colleague,c,fun h => h rfl⟩,?_⟩
  · intro a h f knows used
    cases f
    · exact (h (knows.resolve_left (fun g => g rfl))).elim
    · rfl
    · exact (used rfl).elim
  · have bad := h _ c _ kn (by unfold relevant; decide)
    cases bad
  · intro a h knows
    exact h (knows.resolve_left (fun g => g rfl))
  · exact fun a => ⟨.background,Or.inl (by decide),by unfold relevant; decide,rfl⟩

-- Keep the undertakings and the known facts fixed. Vary the rule
-- for using premises. Neither reading of KP by itself settles KS.
theorem separate :
    (KP findOut ∧ ¬KS findOut (fun _ _ => False)) ∧
    (¬KP checkAgain ∧ KS checkAgain (fun _ _ => True)) :=
  ⟨⟨roles.2.2.1,fun h =>
    h .archive (by unfold findOut; decide) .background (Or.inl (by decide))
      (by unfold relevant; decide)⟩,
   ⟨roles.2.2.2.1,fun _ _ _ _ _ => trivial⟩⟩

/- General two-way choice criterion in the "Nice Demon" discussion.
   Menu contains a guaranteed payoff of 1, and optionally Up and Down.
   Weights u and d are nonnegative; u+d must be positive. -/
def ExitFits (up down : Prop) :=
  ∃ u d : Nat, 0 < u+d ∧ (up → 6*u ≤ u+d) ∧ (down → 4*d ≤ u+d)

theorem exitAvailable (up down : Prop) :
    ExitFits up down ↔ ¬ (up ∧ down) := by
  constructor
  · rintro ⟨u,d,p,h,k⟩ ⟨a,b⟩
    have x := h a
    have y := k b
    omega
  · intro n
    by_cases h : up
    · exact ⟨0,1,by decide,fun _ => by decide,fun k => (n ⟨h,k⟩).elim⟩
    · exact ⟨1,0,by decide,fun a => (h a).elim,fun _ => by decide⟩

def Binary {X : Type} (r : X → X → Prop) (menu : X → Prop) (x : X) :=
  menu x ∧ ∀ y, menu y → r x y

theorem unionMenu {X : Type} (r : X → X → Prop) (a b : X → Prop) (x : X)
    (left : Binary r a x) (right : Binary r b x) :
    Binary r (fun t => a t ∨ b t) x :=
  ⟨Or.inl left.1,fun y h => h.elim (left.2 y) (right.2 y)⟩

/- Guessing the Less Probable, Table 3. Integer thousandths,
   weights on perfect prediction, pairs and exact placements. -/
def abdc (all pairs places : Nat) := 128*all + 3969*pairs + 1486*places
def abcd (all pairs places : Nat) := 120*all + 4132*pairs + 1526*places

theorem score (all pairs places : Nat) :
    (abdc all pairs places < abcd all pairs places ↔
      8*all < 163*pairs + 40*places) ∧
    (abdc all pairs places = abcd all pairs places ↔
      8*all = 163*pairs + 40*places) := by
  unfold abdc abcd
  omega


/- In (A4) the 'iff' matters. From neg v at the bottom we recover
   that v is a top without assuming (A5), neg (neg v) = v. -/
theorem orderOnly {T : Type} (le : T → T → Prop) (neg : T → T)
    (meet : T → T → T) (lo hi : T)
    (refl : ∀ a, le a a) (bottom : ∀ a, le lo a) (top : ∀ a, le a hi)
    (anti : ∀ a b, le a b → le b a → a = b)
    (glb : ∀ x a b, le x a → le x b → le x (meet a b))
    (clash : ∀ a, meet a (neg a) = lo)
    (reflects : ∀ a b, le (neg b) (neg a) → le a b)
    (v : T) (compare : le v (neg v) ∨ le (neg v) v) :
    v = lo ∨ v = hi := by
  rcases compare with h | h
  · have l := glb v _ _ (refl v) h
    rw [clash] at l
    exact Or.inl (anti _ _ l (bottom v))
  · have l := glb (neg v) _ _ h (refl _)
    rw [clash] at l
    have eq := anti _ _ l (bottom _)
    apply Or.inr
    apply anti _ _ (top v)
    apply reflects
    rw [eq]
    exact bottom _

/- Possibility frames, Fig. 1. Keep the two orderings separate.
   The two finite quantifier instances are proved by cases, not oracles. -/
inductive Scene where | x1 | x2 | x3 | y1 | y2 | y3 deriving DecidableEq
open Scene
instance (P : Scene → Prop) [∀ s, Decidable (P s)] : Decidable (∀ s, P s) :=
  decidable_of_iff (P x1 ∧ P x2 ∧ P x3 ∧ P y1 ∧ P y2 ∧ P y3)
    ⟨fun ⟨a,b,c,d,e,f⟩ s => by cases s <;> assumption,
     fun p => ⟨p _,p _,p _,p _,p _,p _⟩⟩
instance (P : Scene → Prop) [∀ s, Decidable (P s)] : Decidable (∃ s, P s) :=
  decidable_of_iff (P x1 ∨ P x2 ∨ P x3 ∨ P y1 ∨ P y2 ∨ P y3)
    ⟨by rintro (h|h|h|h|h|h) <;> exact ⟨_,h⟩, by rintro ⟨i,h⟩; cases i <;> simp [h]⟩
abbrev extStory (a b : Scene) := a = b ∨
  a = x1 ∧ (b = x2 ∨ b = x3) ∨ a = y1 ∧ (b = y2 ∨ b = y3)
abbrev tells (a b : Scene) :=
  a = x1 ∧ (b = y1 ∨ b = y2 ∨ b = y3) ∨ a = x2 ∧ b = y2 ∨ a = x3 ∧ b = y3
abbrev clause13 (via : Scene → Scene → Prop) :=
  ∀ x y, tells x y → ∃ u, extStory x u ∧
    ∀ z, via u z → ∃ t, extStory y t ∧ extStory z t
set_option synthInstance.maxSize 8192 in
theorem toWhich :
    clause13 tells ∧ ¬clause13 (fun u z => extStory z u) := by decide
set_option synthInstance.maxSize 8192 in
theorem win : ∀ a b, tells a b ↔ ∀ d, extStory b d →
    ∃ u, extStory a u ∧ ∀ v, extStory u v → ∃ e, extStory d e ∧ tells v e := by decide

abbrev Necess (p : Scene → Prop) (x : Scene) := ∀ y, tells x y → p y
abbrev unsettledNot (p : Scene → Prop) (x : Scene) := ∀ y, extStory x y → ¬p y
abbrev eitherWay (p q : Scene → Prop) (x : Scene) :=
  ∀ y, extStory x y → ∃ z, extStory y z ∧ (p z ∨ q z)
abbrev kin (y : Scene) := y = y2

set_option synthInstance.maxSize 8192 in
theorem wedding :
    (¬ Necess kin x1 ∧ ¬ Necess (unsettledNot kin) x1 ∧ ¬ unsettledNot (Necess kin) x1) ∧
    eitherWay (Necess kin) (Necess (unsettledNot kin)) x1 ∧
    eitherWay (Necess kin) (unsettledNot (Necess kin)) x1 := by decide

theorem nonUnique :
    (∃ y z, tells x1 y ∧ tells x1 z ∧ y ≠ z) ∧
      ∀ p x, eitherWay (Necess p) (Necess (unsettledNot p)) x := by
  refine ⟨⟨y2,y3,by decide,by decide,by decide⟩, ?_⟩
  have tip : ∀ y, ∃ z, extStory y z ∧
      ((∀ v w, tells z v → tells z w → v = w) ∧
       (∀ v w, tells z v → extStory v w → tells z w)) := by
    set_option synthInstance.maxSize 8192 in decide
  intro p x y _
  obtain ⟨z,h,one,dn⟩ := tip y
  refine ⟨z,h,?_⟩
  by_cases hp : ∃ v, tells z v ∧ p v
  · obtain ⟨v,a,b⟩ := hp
    exact Or.inl (fun w t => (one v w a t) ▸ b)
  · exact Or.inr (fun v a w b c => hp ⟨w,dn v w a b,c⟩)

def SquareLoss (n a b : Int) (i : Option Bool) :=
  let dx := a - if i = some true then n else 0
  let dy := b - if i = some false then n else 0
  dx * dx + dy * dy

theorem twoScores :
    (∀ i, SquareLoss 6 3 3 (some i) = 18 ∧ SquareLoss 6 2 2 (some i) = 20) ∧
    SquareLoss 6 3 3 none = 18 ∧ SquareLoss 6 2 2 none = 8 :=
  ⟨by intro i; cases i <;> decide,by decide,by decide⟩

theorem threeScores (u a b : Int) :
    let loss := fun x y => SquareLoss (3*u) x y none +
      SquareLoss (3*u) x y (some true) + SquareLoss (3*u) x y (some false)
    loss a b = loss u u + 3*((a-u)*(a-u)+(b-u)*(b-u)) := by
  simp [SquareLoss, Int.sub_mul, Int.mul_sub, Int.mul_left_comm,
    Int.mul_comm, Int.mul_assoc]
  simp only [← Int.mul_assoc, Int.add_mul, Int.mul_add]
  omega

theorem avoidDominance (u a b : Int)
    (le : ∀ i, SquareLoss (3*u) a b i ≤ SquareLoss (3*u) u u i) :
    ¬∃ i, SquareLoss (3*u) a b i < SquareLoss (3*u) u u i := by
  have eq := threeScores u a b
  dsimp only at eq
  have sq (x : Int) : 0 ≤ x*x := by
    by_cases h : 0 ≤ x
    · exact Int.mul_nonneg h h
    · have g : 0 ≤ -x := by omega
      simpa [Int.neg_mul, Int.mul_neg] using Int.mul_nonneg g g
  have ha := sq (a-u)
  have hb := sq (b-u)
  have h := le none
  have h₁ := le (some true)
  have h₂ := le (some false)
  rintro ⟨_|⟨_|_⟩,hi⟩ <;> omega

def Through {X : Type} (r : X → X → Prop) (p q : X → Prop) (x : X) :=
  ∀ y, r x y → ∃ z, r y z ∧ (p z ∨ q z)

theorem casesAt {X : Type} (r : X → X → Prop) (g d f p q c : X → Prop)
    (trans : ∀ x y z, r x y → r y z → r x z)
    (pg : ∀ x y, g x → r x y → g y) (pd : ∀ x y, d x → r x y → d y)
    (refineC : ∀ x, (∀ y, r x y → ∃ z, r y z ∧ c z) → c x)
    (one : ∀ x, g x → p x → c x) (two : ∀ x, d x → q x → c x)
    (disj : ∀ x, f x → Through r p q x) :
    ∀ x, g x → d x → f x → c x := by
  intro x gx dx fx
  apply refineC
  intro y xy
  obtain ⟨z,yz,h⟩ := disj x fx y xy
  have xz := trans x y z xy yz
  exact ⟨z,yz,h.elim (one z (pg x z gx xz)) (two z (pd x z dx xz))⟩

theorem morePeople {W X : Type} (domain : W → X → Prop) (s t : W) (a b c : X)
    (only : ∀ y, domain s y → y = a ∨ y = b)
    (added : domain t c) (third : c ≠ a ∧ c ≠ b) :
    (¬ ∀ y, domain t y → y = a ∨ y = b) ∧
    (∀ y, domain t y → domain s y → y = a ∨ y = b) :=
  ⟨fun h => (h c added).elim third.1 third.2,fun y _ => only y⟩

/- Two ends on one axis. Simultaneous reversal of the field and
   the direction from the flat part to the point counts as rotation. -/
def cosineSign (field sharp : Bool) : Int := if field = sharp then 1 else -1

theorem magnets (f p g q : Bool) :
    cosineSign f p = cosineSign g q ↔
      (f = g ∧ p = q) ∨ (f = !g ∧ p = !q) := by
  cases f <;> cases p <;> cases g <;> cases q <;> decide

theorem threeMagnets :
    cosineSign true true = 1 ∧ cosineSign false false = 1 ∧
    cosineSign false true = -1 := by decide

/- Use and naturalness. Which comparisons a reduced description keeps. -/
def Factors {I X Y : Type} (use : I → X) (meaning : I → Y) :=
  ∀ i j, use i = use j → meaning i = meaning j

theorem tooThin {I X Y Z : Type} (use : I → X) (quality : I → Y)
    (guides : I → Z) (a b : I)
    (same : use a = use b) (tied : quality a = quality b) (diff : guides a ≠ guides b) :
    ¬ Factors (fun i => (use i, quality i)) guides :=
  fun h => diff (h a b (Prod.ext same tied))

theorem throughUse {I X Y Z : Type} (mind : I → X) (use : I → Y)
    (meaning : I → Z) (includes : Factors use mind)
    (enough : Factors (fun i => (use i,mind i)) meaning) :
    Factors use meaning :=
  fun i j h => enough i j (Prod.ext h (includes i j h))

/- Two paths, three histories. Here a second possible reason for defeat
   is not identified with actual defeat. -/
inductive Route where | sati | joe | hugh deriving DecidableEq
abbrev mountain (r : Route) := r ≠ .joe
abbrev implant (r : Route) := r = .joe
abbrev currentDefeater (r : Route) := r = .hugh
abbrev recalled (r : Route) := mountain r ∨ implant r
abbrev retained (r : Route) := mountain r ∧ ¬implant r ∧ ¬currentDefeater r

theorem twoTravellers :
    recalled .sati ∧ recalled .joe ∧ recalled .hugh ∧
    retained .sati ∧ ¬retained .joe ∧ ¬retained .hugh ∧
    ¬Factors recalled retained := by
  have e : recalled .sati = recalled .joe := propext (by decide)
  have s : retained .sati := by decide
  have j : ¬retained .joe := by decide
  exact ⟨by decide,by decide,by decide,s,j,by decide,
    fun h => j ((h _ _ e) ▸ s)⟩

theorem screening {X J Y : Type} (warrant : X → J → Y)
    (fixed : ∀ e j k, warrant e j = warrant e k)
    (a b : X) (j k : J) (gap : warrant a j ≠ warrant b k) :
    a ≠ b ∧ ∀ i, warrant a i ≠ warrant b i := by
  constructor
  · rintro rfl
    exact gap (fixed a j k)
  · intro i eq
    exact gap ((fixed a j i).trans (eq.trans (fixed b i k)))

/- Regress for a specified ordering, not every infinite chain. -/
theorem regress {A : Type} (assess : A → Prop) (vol : A → A → Prop)
    (depth : A → Nat) (earlier : ∀ a b, vol b a → depth b < depth a)
    (included : ∀ a b, vol b a → assess b)
    (action : ∃ a, assess a) :
    ¬∀ a, assess a → ∃ b, vol b a := by
  intro all
  have no (n : Nat) : ∀ a, depth a < n → ¬ assess a := by
    induction n with
    | zero => intro a h; omega
    | succ n ih =>
      intro a h ok
      obtain ⟨b,v⟩ := all a ok
      have k := earlier a b v
      exact ih b (by omega) (included a b v)
  obtain ⟨a,h⟩ := action
  exact no (depth a + 1) a (by omega) h

theorem modelling {A : Type} (skill relevance : A → Prop) (r s : A)
    (both : skill r ∧ skill s) (split : relevance r ∧ ¬relevance s) :
    ¬(∀ x, skill x → relevance x) ∧
    ∃ i j, skill i ∧ skill j ∧ relevance i ∧ ¬relevance j :=
  ⟨fun h => split.2 (h s both.2),r,s,both.1,both.2,split.1,split.2⟩

/- Peter's two aunts; cell counts out of 100 and cross multiplication. -/
theorem peter :
    56 + 14 = 70 ∧ 3 + 27 = 30 ∧
    56*10 = 8*70 ∧ 27*10 = 9*30 ∧ 56*30 < 27*70 ∧
    56 + 3 = 59 ∧ 14 + 27 = 41 ∧ 59 > 41 := by decide

theorem secondGame (u d : Nat) (chance : 0 < u+d) :
    3*u < 5*u + d ∧ (3:Nat) > 1 := by omega

/- Chicken: support of a symmetric best reply, for one-shot play. -/
def Stay (s t : Int) := s - 100*t
def Swerve (_s t : Int) := -t
def Mutual (s t : Int) :=
  (0 < s → Stay s t ≤ Swerve s t) ∧ (0 < t → Swerve s t ≤ Stay s t)

theorem chicken (s t : Int) (hs : 0 ≤ s) (ht : 0 ≤ t) (p : 0 < s+t) :
    Mutual s t ↔ s = 99*t := by
  unfold Mutual Stay Swerve
  omega

theorem oneShot (x : Int) :
    (Mutual x (100-x) ∧ 0 ≤ x ∧ x ≤ 100) ↔ x = 99 := by
  unfold Mutual Stay Swerve
  omega

/- Densities conditional on the two assignments share a Jacobian.
   Cancel the common factor at the level of cross multiplication. -/
theorem sameFactor (m a b : Nat) (h : 0 < m) :
    (m*a)*(a+b) = a*(m*a + m*b) ∧ (m*a < m*b ↔ a < b) := by
  constructor
  · rw [←Nat.mul_add, Nat.mul_assoc, ←Nat.mul_assoc a, Nat.mul_comm a m, Nat.mul_assoc]
  · exact Nat.mul_lt_mul_left h

theorem mix (a b x y : Nat) (less : a < b) (p : 0 < x) (q : 0 < y) :
    (x+y)*a < x*a+y*b ∧ x*a+y*b < (x+y)*b := by
  rw [Nat.add_mul,Nat.add_mul]
  have i := Nat.mul_lt_mul_of_pos_left less p
  have j := Nat.mul_lt_mul_of_pos_left less q
  omega

/- Three states, equal prior. v ∈ E(w) means that v is still possible at w. -/
inductive State where | one | two | three deriving DecidableEq
open State

abbrev fine (w v : State) := w = v ∨ w = one ∧ v = three
abbrev coarse (w v : State) := w = v ∨ w = one ∨ v = three
def outcome : State → Int
  | one => 3
  | two => 9
  | three => -6

def takeBet (e : State → State → Prop) [∀ w v, Decidable (e w v)] (w : State) :=
  let v := fun i => if e w i then outcome i else 0
  if 0 < v one + v two + v three then outcome w else 0

theorem threeStates :
    (∀ w v, fine w v → coarse w v) ∧
    (∀ w v z, fine w v → fine v z → fine w z) ∧
    (∀ w v z, coarse w v → coarse v z → coarse w z) ∧
    ¬(∀ w v z, fine w v → fine w z → fine v z) ∧
    ¬(∀ w v z, coarse w v → coarse w z → coarse v z) := by
  refine ⟨?_,?_,?_,fun h => ?_,fun h => ?_⟩
  · intro w v; cases w <;> cases v <;> decide
  · intro w v z; cases w <;> cases v <;> cases z <;> decide
  · intro w v z; cases w <;> cases v <;> cases z <;> decide
  · exact (by decide : ¬fine three one) (h one three one (by decide) (by decide))
  · exact (by decide : ¬coarse three one) (h one three one (by decide) (by decide))

theorem lessEvidence :
    (outcome one + outcome two + outcome three = 3*2) ∧
    (takeBet fine one + takeBet fine two + takeBet fine three = 3*3) ∧
    (takeBet coarse one + takeBet coarse two + takeBet coarse three = 3*4) := by
  decide

/- Interval payoffs. Scale one unit of payoff by n; a and y by n.
   Integrals over (x/n,1) are expressed in units of 1/n². -/
def asWritten (n a y : Int) := if a ≤ y then -n else a
def inverted (n a y : Int) := if y ≤ a then -n else a
def numerator (n x a : Int) :=
  if a < x then a*(n-x) else a*(n-a)-n*(a-x)

theorem endpoints (n y : Int) (lo : 0 < y) (hi : y < n) :
    asWritten n 0 y = -n ∧ asWritten n n y = n ∧
    inverted n 0 y = 0 ∧ inverted n y y = -n := by
  simp [asWritten,inverted,show 0 ≤ y by omega, show ¬ n ≤ y by omega,
    show ¬y ≤ 0 by omega]

theorem bestThreshold (n x a : Int) (lo : 0 ≤ x) (hi : x < n) :
    numerator n x a ≤ numerator n x x ∧
    (numerator n x a = numerator n x x ↔ a = x) := by
  have max : numerator n x x = x*(n-x) := by simp [numerator]
  rw [max]
  by_cases h : a < x
  · rw [numerator, if_pos h]
    have := Int.mul_lt_mul_of_pos_right h (show 0 < n-x by omega)
    omega
  rw [numerator,if_neg h]
  by_cases eq : a = x
  · subst a; simp
  have pos := Int.mul_pos (show 0 < a-x by omega) (show 0 < a+x by omega)
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_comm] at pos ⊢
  omega

/- F is the index of the first tail. Stopping after i heads, as
   opposed to after i-1, matters to the denominator. -/
def tailReturn (k i : Nat) := min (2^k) (2^i : Nat)
def paid (i j : Nat) := if i < j then (2^i : Nat) else 0
theorem coinBet (i : Nat) :
    tailReturn 0 i = 1 ∧ 2 * paid i (i+1) ≠ 2^i := by
  have pos : 0 < (2:Nat)^i := Nat.pow_pos (by decide)
  simp [tailReturn,paid,Nat.min_eq_left pos]
  omega

theorem coinRule (k : Nat) :
    (∀ j, tailReturn k j ≤ tailReturn k (k+1)) ∧ paid (k+1) (k+1) = 0 := by
  have h : (2:Nat)^k ≤ 2^(k+1) := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by decide)
  unfold tailReturn
  rw [Nat.min_eq_left h]
  exact ⟨fun j => Nat.min_le_left _ _,by simp [paid]⟩

def partialBentham : Nat → Nat
  | 0 => 0
  | n+1 => 4*partialBentham n + (2^(n+1)-1)
theorem prefixSum (n : Nat) :
    3*partialBentham n + 3*2^n = 2*4^n+1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have pos : 0 < (2:Nat)^n := Nat.pow_pos (by decide)
    rw [partialBentham, Nat.pow_succ, Nat.pow_succ]
    omega

theorem bentham (n : Nat) :
    3*partialBentham (n+1) < 2*(4^(n+1)-2^(n+1)) := by
  have h := prefixSum (n+1)
  have pos : 0 < (2:Nat)^n := Nat.pow_pos (by decide)
  rw [Nat.pow_succ 2] at h ⊢
  omega

theorem conditionalBet (k j : Nat) :
    tailReturn k j * (2^(max k j)) = (2^k)*(2^j) := by
  unfold tailReturn
  by_cases h : k ≤ j
  · rw [Nat.max_eq_right h,Nat.min_eq_left (Nat.pow_le_pow_of_le (by decide) h)]
  · have p : j ≤ k := by omega
    rw [Nat.max_eq_left p,Nat.min_eq_right (Nat.pow_le_pow_of_le (by decide) p),
      Nat.mul_comm]

theorem zeroEvent (d : Nat) (pos : 0 < d) :
    ∃ a b : Nat, a ≤ d ∧ b ≤ d ∧ (0:Nat)*a = 0 ∧ 0*b = 0 ∧ a ≠ b :=
  ⟨0,d,Nat.zero_le _,Nat.le_refl _,by simp,by simp,by omega⟩

end Read.Weatherson

namespace Scope.Weatherson
open Read.Weatherson

/-- 把同一种概率评价支持全部选择，改成各次都可另找一种评价。 -/
theorem altered_caprice : ¬ (
    ∀ {P J : Type} (A : P → Prop) (R : J → P → Prop), Permits A R ↔ ∀ j, ∃ p, A p ∧ R j p) := by
  intro h
  exact exchangeLoss.2 ((h (fun x : Int => -1 ≤ x ∧ x ≤ 6) trade).mpr exchangeLoss.1)

/-- 把中点不低于两端读成中点是唯一的峰。 -/
theorem altered_jelly : ¬ (
    ∀ a m b, b < m → m < a → Peak (symmetric a m b) .low ∧ Peak (symmetric b m a) .high ∧ (Peak (blend (symmetric a m b) (symmetric b m a)) .middle ↔ a+b ≤ m+m)) := by
  intro h
  have z := (h 3 2 1 (by decide) (by decide)).2.2.mpr (by decide)
  exact Nat.lt_irrefl 4 (z .low (by decide))

end Scope.Weatherson
