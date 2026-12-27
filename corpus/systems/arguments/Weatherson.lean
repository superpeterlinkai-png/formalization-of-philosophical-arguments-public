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

inductive Swap where | acquire | returnBet

/-- The trader gives ψ plus five dollars for φ, then gives φ for ψ.
    The same probability evaluation is used on both sides of each trade. -/
def trade {P V : Type} (le : V → V → Prop) (phi psi plusFive : P → V) :
    Swap → P → Prop
  | .acquire => fun p => le (plusFive p) (phi p)
  | .returnBet => fun p => le (phi p) (psi p)

theorem exchangeLoss {P V : Type} (allowed : P → Prop)
    (le : V → V → Prop) (phi psi plusFive : P → V)
    (trans : ∀ a b c, le a b → le b c → le a c)
    (cost : ∀ p, allowed p → ¬ le (plusFive p) (psi p))
    (first : ∃ p, allowed p ∧ le (plusFive p) (phi p))
    (second : ∃ p, allowed p ∧ le (phi p) (psi p)) :
    (∀ i, ∃ p, allowed p ∧ trade le phi psi plusFive i p) ∧
      ¬ Permits allowed (trade le phi psi plusFive) := by
  constructor
  · intro i
    cases i with
    | acquire => exact first
    | returnBet => exact second
  · rw [caprice]
    rintro ⟨p,h,t⟩
    exact cost p h (trans _ (phi p) _ (t .acquire) (t .returnBet))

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

/-- A predicate true throughout its vague domain. Outside the domain
    a candidate may be undefined. The two outputs must both exist. -/
theorem domain {X Y : Type} (f g : X → Option Y) (truth : Y)
    (onF : ∀ x y, f x = some y → y = truth)
    (onG : ∀ x y, g x = some y → y = truth)
    (boundary : ∃ x, f x = some truth ∧ g x = none) :
    f ≠ g ∧ ¬ Varies f g := by
  constructor
  · intro eq
    obtain ⟨x,k,h⟩ := boundary
    rw [eq,h] at k
    cases k
  · rintro ⟨x,y,z,h,k,n⟩
    exact n ((onF x y h).trans (onG x z k).symm)

/-- Intrinsic Properties and Combinatorial Principles, §§3–4.
    A world with a cube gives E to all its occupants. Combining E
    with its complement uses only the n = 1 instance of T. -/
def occurs {W X : Type} (atWorld : W → X → Prop) (F : W → X → Prop) :=
  ∃ w x, atWorld w x ∧ F w x

theorem mixedWorld {W X : Type} (atWorld : W → X → Prop)
    (member : (W → X → Prop) → Prop) (cube : W → Prop)
    (complement : ∀ F, member F → member (fun w x => ¬ F w x))
    (combine : ∀ F G, member F → member G → occurs atWorld F → occurs atWorld G →
      ∃ w x y, atWorld w x ∧ atWorld w y ∧ F w x ∧ G w y)
    (yes : occurs atWorld (fun w _ => cube w))
    (no : occurs atWorld (fun w _ => ¬ cube w)) :
    ¬ member (fun w _ => cube w) := by
  intro h
  obtain ⟨_,_,_,_,_,c,n⟩ := combine _ _ h (complement _ h) yes no
  exact n c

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

/-- Virtue in "Fixing a Hole". A completion below specifies only
    the appearance before the journey, not an entire consistent world. -/
theorem fiction {W R : Type} (openDetail : W → Prop) (looks : W → R)
    (grounds : W → R → Prop)
    (inStory : ∀ w, openDetail w → grounds w (looks w))
    (unspecified : ∃ u v, openDetail u ∧ openDetail v ∧ looks u ≠ looks v) :
    (∀ w, openDetail w → ∃ r, looks w = r ∧ grounds w r) ∧
    ¬ ∃ r, ∀ w, openDetail w → looks w = r ∧ grounds w r := by
  refine ⟨fun w h => ⟨looks w,rfl,inStory w h⟩,?_⟩
  rintro ⟨r,fixed⟩
  obtain ⟨u,v,x,y,apart⟩ := unspecified
  exact apart ((fixed u x).1.trans (fixed v y).1.symm)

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

/-- Elisabeth to Descartes, 16 August 1645. The application to
    particular goods is Weatherson's in Normative Externalism §1.8. -/
theorem particular {A E : Type} (ought : A → Prop) (effort learns : A → E → Prop) :
    (∀ a, ought a → ∃ e, effort a e ∧ learns a e) ↔
    ¬ ∃ a, ought a ∧ ∀ e, effort a e → ¬ learns a e := by
  constructor
  · rintro each ⟨a,h,never⟩
    obtain ⟨e,tried,k⟩ := each a h
    exact never e tried k
  · intro none a h
    apply Classical.byContradiction
    intro no
    exact none ⟨a,h,fun e tried k => no ⟨e,tried,k⟩⟩

/-- NE §5.6. Ignorance accompanies the eating but neither supplies
    her motive nor changes the order she would place. -/
theorem hamburger (wrong unaware eats wouldEat motive makesDifference excuses : Prop)
    (meal : wrong ∧ unaware ∧ eats)
    (choice : wouldEat) (reason : ¬ motive) (incidental : ¬ makesDifference)
    (required : wrong → unaware → eats → excuses → makesDifference) :
    (unaware ∧ eats) ∧ ¬ (¬ wouldEat ∨ motive) ∧ ¬ excuses := by
  obtain ⟨w,u,e⟩ := meal
  exact ⟨⟨u,e⟩,fun h => h.elim (fun n => n choice) reason,
    fun h => incidental (required w u e h)⟩

/- Evidence and obligation to revise. Here the support profile is
   the collection of relevant considerations, not every belief. -/
def Change {T E : Type} (rational : T → Prop) (revise : T → T → Prop)
    (support : T → E → Prop) :=
  ∀ a b, rational a → revise a b → ¬(∀ d, support a d ↔ support b d)

theorem newEvidence {T E : Type} (good : T → Prop)
    (mustChange : T → T → Prop) (s : T → E → Prop)
    (law : Change good mustChange s) (a b : T) (ha : good a) (h : mustChange a b) :
    (∃ x, s b x ∧ ¬ s a x) ∨ (∃ x, s a x ∧ ¬ s b x) := by
  apply Classical.byContradiction
  intro no
  exact law a b ha h (fun d => ⟨fun had =>
    Classical.byContradiction fun lost => no (.inr ⟨d,had,lost⟩), fun now =>
    Classical.byContradiction fun missing => no (.inl ⟨d,now,missing⟩)⟩)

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

/-- NE §12.7. Write d = x−391. Factoring the density sum leaves
    exp(−d²/200) times cosh(d/20), apart from a constant.
    The last comparison below uses units of 1/800 in the exponents. -/
def centered (c : Int) :=
  ∀ x : Int, (x - 396)*(x - 396) + (x - 386)*(x - 386) =
    2*((x - c)*(x - c) + 25)

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => factorial n * (n+1)

theorem jelly (c : Int) :
    (centered c ↔ c = 391) ∧
    (∀ d : Int, (d - 5)*(d - 5) = d*d + 25 - 10*d ∧
      (d + 5)*(d + 5) = d*d + 25 + 10*d) ∧
    (∀ d : Int, d ≠ 0 → d*d < 4*(d*d)) ∧
    (∀ n : Nat, 2^n * factorial n ≤ factorial (2*n)) := by
  have square (d : Int) (nz : d ≠ 0) : 0 < d*d := by
    by_cases pos : 0 < d
    · exact Int.mul_pos pos pos
    · have h : 0 < -d := by omega
      simpa [Int.neg_mul,Int.mul_neg] using Int.mul_pos h h
  have iden : centered 391 := by
    intro x
    simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm]
    omega
  refine ⟨⟨?_,fun h => h.symm ▸ iden⟩,?_,(fun d nz => ?_),?_⟩
  · intro h
    have eq : (50 : Int) = 2*((391-c)*(391-c)+25) := h 391
    by_cases e : 391 - c = 0
    · omega
    · have pos := square (391-c) e
      omega
  · intro d
    simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_comm]
    omega
  · have pos := square d nz
    omega
  · intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.pow_succ, factorial, show 2*(n+1) = 2*n+1+1 by omega,
        factorial,factorial]
      have odd := Nat.le_mul_of_pos_right (factorial (2*n)) (show 0 < 2*n+1 by omega)
      have h := Nat.mul_le_mul_right (2*(n+1)) (Nat.le_trans ih odd)
      rw [Nat.mul_assoc, Nat.mul_left_comm 2, ←Nat.mul_assoc]
      rw [show 2*n+1+1 = 2*(n+1) by omega]
      exact h

/-- The seven displayed columns of Tables 1.4–1.5, in their order
    in Table 1.5. Units are 10⁻⁴ for weights and 10⁻³⁵ for frequencies. -/
def listedWeight : Nat := 2668 + 1311 + 385 + 318 + 1109 + 2681 + 1266
def rationalMass : Nat :=
  2668*(83*10^22) + 1311*(96*10^14) + 385*(3*10^24) + 318*27 +
  1109*(91*10^2) + 2681*(29*10^31) + 1266*(44*10^32)

theorem vocabulary :
    listedWeight = 9738 ∧
    129*(listedWeight*10^35) < 20000*rationalMass ∧
    20000*rationalMass < 131*(listedWeight*10^35) ∧
    20000*rationalMass < 129*(10000*10^35) ∧
    2413*116 < 20000*14 ∧ 20000*14 < 2415*116 := by decide

/-- §8.2. The two probabilities of failure agree and one is half
    the other. A probability of one is represented by a common unit.
    D is the proposition that B is false or C is true. -/
theorem runs {W : Type} (unit a b c d : Int) (full : 0 < unit)
    (same : b = c) (half : 2*(unit-b) = unit-c)
    (aboveB : b ≤ a) (aboveC : c ≤ d) (maxA : a ≤ unit) (maxD : d ≤ unit)
    (live B C : W → Prop) (believes : (W → Prop) → Prop)
    (exception : ∃ w, live w ∧ B w ∧ ¬ C w)
    (exclude : ∀ p, (∃ w, live w ∧ ¬ p w) → ¬ believes p) :
    0 < a ∧ a = unit ∧ b = unit ∧ c = unit ∧ d = unit ∧
    ¬ believes (fun w => ¬ B w ∨ C w) := by
  refine ⟨by omega,by omega,by omega,by omega,by omega,exclude _ ?_⟩
  obtain ⟨w,h,y,n⟩ := exception
  exact ⟨w,h,fun alt => alt.elim (fun z => z y) n⟩

/-- The stopping rule on p. 201 distinguishes "after the first"
    from the phrase "after the second" on p. 215. Tosses start at 1. -/
theorem actualToss (toss head : Nat → Prop)
    (stop : ∀ i j, i < j → toss i → head i → toss j → head j →
      ∀ k, j < k → ¬ toss k)
    (first : toss 1 ∧ head 1) (second : toss 2 ∧ head 2) :
    (∃ j, 1 < j ∧ toss j ∧ head j) ∧ ¬ ∃ j, 2 < j ∧ toss j ∧ head j := by
  refine ⟨⟨2,by decide,second⟩,?_⟩
  rintro ⟨k,h,t,_⟩
  exact stop 1 2 (by decide) first.1 first.2 second.1 second.2 k h t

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

/-- Reply §2.1 (⋆). Relative utility in each state is computed
    from the same two acts. Strict comparison needs no division. -/
def weightedPayoff (yes no onP onNotP : Int) := yes*onP + no*onNotP

theorem units (yes no actP actNotP otherP otherNotP : Int) :
    weightedPayoff yes no otherP otherNotP < weightedPayoff yes no actP actNotP ↔
      no*(otherNotP-actNotP) < yes*(actP-otherP) := by
  unfold weightedPayoff
  rw [Int.mul_sub,Int.mul_sub]
  omega

/-- If assuming p would license an act that loses by the governing
    expected utility comparison, p is not an admissible premise here. -/
theorem exposure (yes no actP actNotP otherP otherNotP : Int)
    (start permitted : Prop) (gain : otherP < actP)
    (cost : yes*(actP-otherP) < no*(otherNotP-actNotP))
    (onAssumption : start → otherP < actP → permitted)
    (maximize : permitted →
      weightedPayoff yes no otherP otherNotP ≤ weightedPayoff yes no actP actNotP) :
    weightedPayoff yes no actP actNotP < weightedPayoff yes no otherP otherNotP ∧ ¬ start := by
  have worse : weightedPayoff yes no actP actNotP < weightedPayoff yes no otherP otherNotP := by
    apply (units yes no otherP otherNotP actP actNotP).mpr
    simp only [Int.mul_sub] at cost ⊢
    omega
  exact ⟨worse,fun h => (Int.not_le_of_gt worse) (maximize (onAssumption h gain))⟩

/-- Reply §1.1. Checking the flashlight, searching the archives,
    and reassuring the colleague supply the three witnesses. -/
theorem roles {I : Type} (findOut checkAgain : I → Prop) (light archive colleague : I)
    (both : findOut light ∧ checkAgain light)
    (search : findOut archive ∧ ¬ checkAgain archive)
    (reassure : checkAgain colleague ∧ ¬ findOut colleague) :
    (∃ i, findOut i ∧ checkAgain i) ∧
    (¬∀ i, findOut i → checkAgain i) ∧ (¬∀ i, checkAgain i → findOut i) :=
  ⟨⟨light,both⟩,fun h => search.2 (h archive search.1),
    fun h => reassure.2 (h colleague reassure.1)⟩

def KS {I F : Type} (kind permitted : I → Prop)
    (known relevant start : I → F → Prop) :=
  ∀ i, kind i → permitted i → ∀ f, known i f → relevant i f → start i f

def KP {I F : Type} (kind permitted : I → Prop) (known : I → F → Prop)
    (target : I → F) :=
  ∀ i, kind i → permitted i → ¬ known i (target i)

/-- §§1.1, 2.2. Work with undertakings with a specific target.
    The incompatibility of starting from one's very target is explicit. -/
theorem separate {I F : Type} (findOut checkAgain permitted : I → Prop)
    (known relevant start : I → F → Prop) (target : I → F)
    (findKS : KS findOut permitted known relevant start)
    (topic : ∀ i, relevant i (target i))
    (openQuestion : ∀ i, findOut i → permitted i → ¬ start i (target i))
    (review : I) (check : checkAgain review) (allowed : permitted review)
    (already : known review (target review)) (cannot : ¬ start review (target review)) :
    KP findOut permitted known target ∧ ¬ KS checkAgain permitted known relevant start ∧
      ¬ KP checkAgain permitted known target :=
  ⟨fun i h a k => openQuestion i h a (findKS i h a _ k (topic i)),
   fun ks => cannot (ks review check allowed _ already (topic review)),
   fun kp => kp review check allowed already⟩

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

/-- Guessing the Less Probable, §1, Table 3. All three columns
    are kept separate and printed to thousandths. -/
inductive Finish where | abdc | abcd | acbd | badc | bacd | cabd

def tableThree : Finish → Nat × Nat × Nat
  | .abdc => (128,3969,1486)
  | .abcd => (120,4132,1526)
  | .acbd => (91,3898,1402)
  | .badc => (81,3685,1219)
  | .bacd => (78,3848,1260)
  | .cabd => (69,3447,1199)

theorem score (g : Finish) :
    (tableThree g).1 ≤ (tableThree .abdc).1 ∧
    (tableThree g).2.1 ≤ (tableThree .abcd).2.1 ∧
    (tableThree g).2.2 ≤ (tableThree .abcd).2.2 ∧
    (tableThree .abcd).1 < (tableThree .abdc).1 ∧
    (tableThree .abdc).2.1 < (tableThree .abcd).2.1 ∧
    (tableThree .abdc).2.2 < (tableThree .abcd).2.2 := by
  cases g <;> decide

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

/- §2 and §4. T is the space of reports. 'yes' and 'no' are losses
   incurred when the reported sentence is true and when it fails to be
   true. We use the defining inequalities of strict propriety only at
   1/2 and 1/3. Integer losses suffice after a common positive scaling. -/
theorem twoScores {T : Type} (yes no : T → Int) (half third : T)
    (properHalf : yes half + no half < yes third + no third)
    (properThird : yes third + 2 * no third < yes half + 2 * no half) :
    (yes half + no half < yes third + no third ∧
     no half + yes half < no third + yes third) ∧
    no third + no third < no half + no half := by
  omega

/- In x₁ neither sentence is true. In x₂ the first is true, in x₃ the
   second. Each sentence may be assessed by its own proper rule. -/
def threeLosses {T : Type} (yes₁ no₁ yes₂ no₂ : T → Int) (a b : T) :=
  (no₁ a + no₂ b) + (yes₁ a + no₂ b) + (no₁ a + yes₂ b)

theorem threeScores {T : Type} (yes₁ no₁ yes₂ no₂ : T → Int) (third : T)
    (first : ∀ t, yes₁ third + 2 * no₁ third ≤ yes₁ t + 2 * no₁ t)
    (second : ∀ t, yes₂ third + 2 * no₂ third ≤ yes₂ t + 2 * no₂ t)
    (a b : T) :
    threeLosses yes₁ no₁ yes₂ no₂ third third ≤ threeLosses yes₁ no₁ yes₂ no₂ a b := by
  have h := first a
  have k := second b
  unfold threeLosses
  omega

theorem avoidDominance {T : Type} (yes₁ no₁ yes₂ no₂ : T → Int) (third : T)
    (first : ∀ t, yes₁ third + 2 * no₁ third ≤ yes₁ t + 2 * no₁ t)
    (second : ∀ t, yes₂ third + 2 * no₂ third ≤ yes₂ t + 2 * no₂ t)
    (a b : T)
    (x₁ : no₁ a + no₂ b ≤ no₁ third + no₂ third)
    (x₂ : yes₁ a + no₂ b ≤ yes₁ third + no₂ third)
    (x₃ : no₁ a + yes₂ b ≤ no₁ third + yes₂ third) :
    ¬(no₁ a + no₂ b < no₁ third + no₂ third ∨
      yes₁ a + no₂ b < yes₁ third + no₂ third ∨
      no₁ a + yes₂ b < no₁ third + yes₂ third) := by
  have h := threeScores yes₁ no₁ yes₂ no₂ third first second a b
  unfold threeLosses at h
  omega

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

/- In §3 of Humberstone on Possibility Frames, the unqualified universal
   reaches all refinements. I(x,@) keeps its second argument fixed. -/
theorem morePeople {W X : Type} (refines : W → W → Prop) (domain : W → X → Prop)
    (s t : W) (romeo juliet mercutio : X)
    (only : ∀ y, domain s y → y = romeo ∨ y = juliet)
    (later : refines s t) (added : domain t mercutio)
    (third : mercutio ≠ romeo ∧ mercutio ≠ juliet) :
    (¬ ∀ u, refines s u → ∀ y, domain u y → y = romeo ∨ y = juliet) ∧
    (∀ u, refines s u → ∀ y, domain u y → domain s y → y = romeo ∨ y = juliet) := by
  constructor
  · intro h
    exact (h t later mercutio added).elim third.1 third.2
  · intro _ _ y _
    exact only y

/- §6. Compare the field with the ray joining the geometric centres.
   The sign of the field and the order of the two centres suffice on
   the line in the diagram. Only nonzero fields and distinct centres
   represent the author's magnets. -/
def axialCosine (field flat tip : Int) : Int :=
  if field > 0 ∧ flat < tip ∨ field < 0 ∧ tip < flat then 1 else -1

theorem magnets (field flat tip shift : Int) :
    axialCosine field (flat + shift) (tip + shift) = axialCosine field flat tip ∧
    axialCosine (-field) (shift - flat) (shift - tip) = axialCosine field flat tip := by
  unfold axialCosine
  constructor <;> split <;> split <;> omega

theorem threeMagnets (left right north : Int) (axis : left < right)
    (pointsRight : 0 < north) :
    axialCosine north left right = 1 ∧
    axialCosine (-north) right left = 1 ∧
    axialCosine (-north) left right = -1 ∧
    axialCosine north left right ≠ axialCosine (-north) left right := by
  have a : axialCosine north left right = 1 := if_pos (Or.inl ⟨pointsRight,axis⟩)
  have b := (magnets north left right (left + right)).2
  rw [show left + right - left = right by omega, show left + right - right = left by omega] at b
  have c : axialCosine (-north) left right = -1 := by unfold axialCosine; split <;> omega
  exact ⟨a,b.trans a,c,by omega⟩

/- §6 on language L4. Apply the charity requirement to an actual
   non-linguistic response to testimony. -/
theorem tooThin {L A : Type} (spoken : L → Prop) (response : A → Prop)
    (rationalises : L → A → Prop) (ordinary mathematical : L)
    (charity : ∀ l, spoken l → ∀ a, response a → rationalises l a)
    (evidence : ∃ a, response a ∧ rationalises ordinary a ∧ ¬rationalises mathematical a) :
    ¬spoken mathematical ∧ ordinary ≠ mathematical := by
  obtain ⟨a,r,o,m⟩ := evidence
  exact ⟨fun s => m (charity mathematical s a r),fun eq => m (eq ▸ o)⟩

/- §7. The mental states and changes in them already belong to use.
   Naturalness enters the attribution of these states via charity. -/
def Factors {I X Y : Type} (use : I → X) (meaning : I → Y) :=
  ∀ i j, use i = use j → meaning i = meaning j

theorem throughUse {I X Y Z : Type} (mind : I → X) (use : I → Y)
    (meaning : I → Z) (includes : Factors use mind)
    (enough : Factors (fun i => (use i,mind i)) meaning) :
    Factors use meaning :=
  fun i j h => enough i j (Prod.ext h (includes i j h))

/- §4, Iterated Shangri La. The localist's equality of evidence and the
   two assessments of rational confidence are precisely the points at issue. -/
theorem twoTravellers {A E : Type} (evidence : A → E)
    (mayBeConfident : A → Prop) (sati joe : A)
    (evidentialism : ∀ a b, evidence a = evidence b → (mayBeConfident a ↔ mayBeConfident b))
    (knowsPath : mayBeConfident sati) (unwarranted : ¬ mayBeConfident joe)
    (localism : Prop) (same : localism → evidence sati = evidence joe) :
    evidence sati ≠ evidence joe ∧ ¬ localism := by
  have differ : evidence sati ≠ evidence joe :=
    fun h => unwarranted ((evidentialism sati joe h).mp knowsPath)
  exact ⟨differ,fun h => differ (same h)⟩

/- In §7 a judgment is screened off by its original evidence when
   that evidence is still available. p and q are assessed separately. -/
theorem screening {E : Type} (warranted afterJudgment : E → Prop)
    (retained : E → Prop)
    (screens : ∀ e, retained e → (afterJudgment e ↔ warranted e))
    (monday tuesday : E) (noForgetting : retained monday ∧ retained tuesday)
    (first : warranted monday) (second : ¬warranted tuesday) :
    afterJudgment monday ∧ ¬afterJudgment tuesday :=
  ⟨(screens monday noForgetting.1).mpr first,
   fun h => second ((screens tuesday noForgetting.2).mp h)⟩

/- The volitional regress. n counts how many demands for a prior
   volition have been made, without dating or ranking actions. -/
def priorVolitions {A : Type} (vol : A → A → Prop) (a : A) : Nat → Prop
  | 0 => True
  | n+1 => ∃ b, vol b a ∧ priorVolitions vol b n

theorem regress {A : Type} (assess : A → Prop) (vol : A → A → Prop)
    (required : ∀ a, assess a → ∃ b, vol b a)
    (formation : ∀ a b, vol b a → assess b) (action : ∃ a, assess a) :
    ∃ a, assess a ∧ ∀ n, priorVolitions vol a n := by
  have chain (n : Nat) : ∀ a, assess a → priorVolitions vol a n := by
    induction n with
    | zero => intro _ _; exact True.intro
    | succ n ih =>
      intro a h
      obtain ⟨b,v⟩ := required a h
      exact ⟨b,v,ih b (formation a b v)⟩
  obtain ⟨a,h⟩ := action
  exact ⟨a,h,fun n => chain n a h⟩

/- §§2–3. 'skill' and 'knows' concern the relevant consideration in
   each agent's own task. The second inference depends on Ross's case. -/
theorem modelling {A : Type} (skill knows : A → Prop) (bob ross : A)
    (mathematics : knows bob ∧ ¬skill bob) :
    (¬∀ x, knows x → skill x) ∧
    ((skill ross ∧ ¬knows ross) → ¬∀ x, skill x → knows x) :=
  ⟨fun h => mathematics.2 (h bob mathematics.1), fun economics h =>
    economics.2 (h ross economics.1)⟩

/- Peter's two aunts; cell counts out of 100 and cross multiplication. -/
theorem peter :
    56 + 14 = 70 ∧ 3 + 27 = 30 ∧
    56*10 = 8*70 ∧ 27*10 = 9*30 ∧ 56*30 < 27*70 ∧
    56 + 3 = 59 ∧ 14 + 27 = 41 ∧ 59 > 41 := by decide

/- Table 2. Hold the column distribution fixed to compare acts.
   For news, u/n and d/n are Pr(Left | Up) and Pr(Left | Down). -/
theorem secondGame (left right n u d : Nat) (chance : 0 < left + right)
    (admissible : u ≤ n ∧ d ≤ n) :
    3*left < 5*left + right ∧
    (5*d + (n-d) < 3*u ↔ n + 4*d < 3*u) := by
  omega

/- Chicken: support of a symmetric best reply, for one-shot play. -/
def Stay (s t : Int) := s - 100*t
def Swerve (_s t : Int) := -t
def Mutual (s t : Int) :=
  (0 < s → Stay s t ≤ Swerve s t) ∧ (0 < t → Swerve s t ≤ Stay s t)

theorem chicken (s t : Int) (hs : 0 ≤ s) (ht : 0 ≤ t) (p : 0 < s+t) :
    Mutual s t ↔ s = 99*t := by
  unfold Mutual Stay Swerve
  omega

/- The epistemic premises in §2 are used for two things here: equality
   of the forecasts, and no positive probability for a strictly inferior
   reply. We do not posit indifference. -/
theorem oneShot (row column n : Int) (total : 0 < n)
    (range : 0 ≤ row ∧ row ≤ n) (shared : row = column)
    (ifSwerve : 0 < row → Stay column (n-column) ≤ Swerve column (n-column))
    (ifStay : row < n → Swerve column (n-column) ≤ Stay column (n-column)) :
    100*row = 99*n ∧ 100*column = 99*n := by
  subst column
  have br : Mutual row (n-row) := ⟨ifSwerve,fun h => ifStay (by omega)⟩
  have ratio := (chicken row (n-row) range.1 (by omega) (by omega)).mp br
  omega

/- Densities conditional on the two assignments share a Jacobian.
   Cancel the common factor at the level of cross multiplication. -/
theorem sameFactor (m a b : Nat) (h : 0 < m) :
    (m*a)*(a+b) = a*(m*a + m*b) ∧ (m*a < m*b ↔ a < b) := by
  constructor
  · rw [←Nat.mul_add, Nat.mul_assoc, ←Nat.mul_assoc a, Nat.mul_comm a m, Nat.mul_assoc]
  · exact Nat.mul_lt_mul_left h

theorem mix (a b x y : Nat) (less : a < b) (p : 0 < x) (q : 0 < y) :
    x*a + y*a = (x+y)*a ∧ x*b + y*b = (x+y)*b ∧
    (x+y)*a < x*a + y*b ∧ x*a + y*b < (x+y)*b := by
  have i := Nat.mul_lt_mul_of_pos_left less p
  have j := Nat.mul_lt_mul_of_pos_left less q
  refine ⟨(Nat.add_mul _ _ _).symm,(Nat.add_mul _ _ _).symm,?_⟩
  rw [Nat.add_mul,Nat.add_mul]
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

/- The three cells of each experiment can be compared directly. -/
instance (P : State → Prop) [∀ s, Decidable (P s)] : Decidable (∀ s, P s) :=
  decidable_of_iff (P one ∧ P two ∧ P three)
    ⟨fun ⟨a,b,c⟩ s => by cases s <;> assumption,fun h => ⟨h _,h _,h _⟩⟩

abbrev NestedCells (e : State → State → Prop) :=
  ∀ w v, (∀ z, e w z → ¬ e v z) ∨ (∀ z, e w z → e v z) ∨ (∀ z, e v z → e w z)

set_option synthInstance.maxSize 4096 in
theorem threeStates :
    (∀ w v, fine w v → coarse w v) ∧
    (∀ w, fine w w ∧ coarse w w) ∧ NestedCells fine ∧ NestedCells coarse ∧
    (∀ w v z, fine w v → fine v z → fine w z) ∧
    (∀ w v z, coarse w v → coarse v z → coarse w z) ∧
    ¬(∀ w v z, fine w v → fine w z → fine v z) ∧
    ¬(∀ w v z, coarse w v → coarse w z → coarse v z) := by
  refine ⟨?_,by decide,by decide,by decide,?_,?_,fun h => ?_,fun h => ?_⟩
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

/- Coin, p. 11. F is the index of the first tail. The information
   F ≥ k+1 has mass 1 / 2^k, and its intersection with the winning
   event F > j has mass 1 / 2^max(k,j). Clear both denominators. -/
def paid (j f : Nat) := if j < f then (2^j : Nat) else 0
def expectedBet (k j r : Nat) := r * 2^(max k j) = 2^k * 2^j

theorem coinBet (j : Nat) :
    (∀ f, paid j f = 2^j ↔ j < f) ∧
    expectedBet 0 j 1 ∧ 2 * paid j (j+1) ≠ 2^j := by
  have pos : 0 < (2:Nat)^j := Nat.pow_pos (by decide)
  refine ⟨?_,?_,?_⟩
  · intro f
    unfold paid
    split
    · simp_all
    · omega
  · simp [expectedBet]
  · simp [paid]
    omega

theorem coinRule (k : Nat) :
    expectedBet k (k+1) (2^k) ∧
    (∀ j r, expectedBet k j r → r ≤ 2^k) ∧ paid (k+1) (k+1) = 0 := by
  refine ⟨?_,?_,by simp [paid]⟩
  · unfold expectedBet
    rw [Nat.max_eq_right (show k ≤ k+1 by omega)]
  · intro j r h
    have denom : 0 < (2:Nat)^(max k j) := Nat.pow_pos (by decide)
    apply Nat.le_of_mul_le_mul_left _ denom
    rw [Nat.mul_comm _ r,h,Nat.mul_comm _ (2^k)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_of_le (by decide) (Nat.le_max_right k j))

/- Bentham, p. 12. At a finite upper bound n the sum of probability
   times payoff is partialBentham n divided by 4^n. -/

def partialBentham : Nat → Nat
  | 0 => 0
  | n+1 => 4*partialBentham n + (2^(n+1)-1)
def partialMass : Nat → Nat
  | 0 => 0
  | n+1 => 4*partialMass n + 2^(n+1)

theorem prefixSum (n : Nat) :
    partialMass n + 2^n = 4^n ∧
    3*partialBentham n + 3*2^n = 2*4^n+1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have pos : 0 < (2:Nat)^n := Nat.pow_pos (by decide)
    rw [partialMass,partialBentham,Nat.pow_succ,Nat.pow_succ]
    omega

theorem bentham (n : Nat) :
    0 < partialMass (n+1) ∧ 3*partialBentham (n+1) < 2*partialMass (n+1) := by
  have h := prefixSum (n+1)
  have pos : 0 < (2:Nat)^n := Nat.pow_pos (by decide)
  rw [Nat.pow_succ 2] at h
  omega

theorem conditionalBet (k j : Nat) :
    (∀ f, (k+1 ≤ f ∧ j < f) ↔ max k j < f) ∧
    (∀ r, expectedBet k j r ↔ r = min (2^k) (2^j)) := by
  refine ⟨fun f => Nat.max_lt.symm,?_⟩
  have h : expectedBet k j (min (2^k) (2^j)) := by
    unfold expectedBet
    by_cases le : k ≤ j
    · rw [Nat.max_eq_right le,Nat.min_eq_left (Nat.pow_le_pow_of_le (by decide) le)]
    · have p : j ≤ k := by omega
      rw [Nat.max_eq_left p,Nat.min_eq_right (Nat.pow_le_pow_of_le (by decide) p),
        Nat.mul_comm]
  intro r
  exact ⟨fun e => Nat.eq_of_mul_eq_mul_right
    (show 0 < (2:Nat)^max k j from Nat.pow_pos (by decide)) (Eq.trans e (Eq.symm h)),
    fun eq => eq.symm ▸ h⟩

/- In Bentham, unlike Coin, never seeing tails is a separate outcome.
   The unconditional mean at that outcome is 2/3 (the limit in the
   text). Every event of positive probability contains a finite toss. -/
inductive EndOfTosses where
  | atToss (n : Nat) -- first tail at n+1
  | never

def hitsThreshold (unconditionalNumerator unconditionalDenominator : Nat) :
    EndOfTosses → Prop
  | .atToss n => 2*partialMass (n+1) ≤ 3*partialBentham (n+1)
  | .never => 2*unconditionalDenominator ≤ 3*unconditionalNumerator

def positiveCoinEvent (event : EndOfTosses → Prop) :=
  ∃ n, event (.atToss n)

theorem zeroEvent (num den : Nat) (mean : 3*num = 2*den) :
    (∀ s, hitsThreshold num den s ↔ s = .never) ∧
    ¬positiveCoinEvent (hitsThreshold num den) := by
  have finite (n : Nat) : ¬ hitsThreshold num den (.atToss n) :=
    Nat.not_le_of_gt (bentham n).2
  constructor
  · intro s
    cases s with
    | atToss n => exact ⟨fun h => (finite n h).elim,fun h => by cases h⟩
    | never => exact ⟨fun _ => rfl,fun _ => show 2*den ≤ 3*num by omega⟩
  · rintro ⟨n,h⟩
    exact finite n h

end Read.Weatherson

namespace Scope.Weatherson
open Read.Weatherson

/-- 将整批选择共用一项概率评价改成逐笔各找一项。 -/
theorem altered_caprice : ¬ (
    ∀ {P J : Type} (A : P → Prop) (R : J → P → Prop), Permits A R ↔ ∀ j, ∃ p, A p ∧ R j p) := by
  intro h
  let allowed := fun v : Int => 30 ≤ v ∧ v ≤ 40
  have pair := exchangeLoss allowed (fun a b : Int => a ≤ b) (fun v => v)
    (fun _ => 32) (fun _ => 38) (fun _ _ _ => Int.le_trans)
    (fun _ _ => (by decide : ¬ (38 : Int) ≤ 32)) ⟨38,by decide,by decide⟩ ⟨32,by decide,by decide⟩
  exact pair.2 ((h allowed _).mpr pair.1)

/-- 把两条曲线合算时的中心换成安基塔自己报出的粒数。 -/
theorem altered_jelly : ¬ (
    ∀ (c : Int), (centered c ↔ c = 396) ∧ (∀ (d : Int), (d - 5) * (d - 5) = d * d + 25 - 10 * d ∧ (d + 5) * (d + 5) = d * d + 25 + 10 * d) ∧ (∀ (d : Int), d ≠ 0 → d * d < 4 * (d * d)) ∧ ∀ (n : Nat), 2 ^ n * factorial n ≤ factorial (2 * n)) := by
  intro h
  have iden := (h 396).1.mpr rfl
  exact (by decide : ¬ ((396 : Int) - 396)*(396-396) + (396-386)*(396-386) =
    2*((396-396)*(396-396)+25)) (iden 396)

end Scope.Weatherson
