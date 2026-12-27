namespace Read.Hegel

/-- PhG 95–107. Compare two ways of using the written sentence.
    Keep the time of writing fixed, or take the time of the new utterance. -/
theorem midnight {T : Type} (night : T → Prop) (a b : T)
    (wrote : night a) (read : ¬ night b) :
    (∃ record : T → Prop, (∀ t, record t ↔ night a) ∧ record b) ∧
    ¬ ∃ p : Prop, (p ↔ night a) ∧ (p ↔ night b) := by
  refine ⟨⟨fun _ => night a,fun _ => Iff.rfl,wrote⟩, ?_⟩
  rintro ⟨p,h,k⟩
  exact read (k.mp (h.mpr wrote))

/-- Logic of Essence, ground. Renaming an observation cannot make
    it determine an independent feature of the dwelling. -/
def Fixes {S A B : Type} (f : S → A) (g : S → B) :=
  ∀ x y, f x = f y → g x = g y

theorem foundation {S F D N : Type} (base : S → F) (plan : S → D) (label : F → N)
    (different : ∃ x y, base x = base y ∧ plan x ≠ plan y) :
    ¬ Fixes (fun x => label (base x)) plan ∧
    ∀ test : S → N, Fixes base test → ¬ Fixes test plan := by
  obtain ⟨x,y,h,d⟩ := different
  exact ⟨fun f => d (f x y (congrArg label h)),
         fun test g f => d (f x y (g x y h))⟩

inductive Hue where | bare | blue | yellow | green
  deriving DecidableEq

def wall : Bool → Bool → Hue
  | true, true => .green
  | true, false => .blue
  | false, true => .yellow
  | false, false => .bare

/-- Subjective Logic. A joint assignment shows the costs of silently
    deleting conditions under which a color inference holds. -/
theorem paint :
    wall true false = .blue ∧ wall false true = .yellow ∧ wall true true = .green ∧
    (∀ f : Bool → Hue, (∃ b y, f b ≠ wall b y) ∧ (∃ b y, f y ≠ wall b y)) := by
  refine ⟨rfl,rfl,rfl,fun f => ⟨?_,?_⟩⟩
  · by_cases h : f true = .blue
    · exact ⟨true,true, by rw [h]; decide⟩
    · exact ⟨true,false,h⟩
  · by_cases h : f true = .yellow
    · exact ⟨true,true,by rw [h]; decide⟩
    · exact ⟨false,true,h⟩

/-- Encyclopedia §185 Anm. Each open occurrence is replaced by a
    new pair of premises. Sharing, cycles, and reuse are left out. -/
inductive Demand : Nat → Nat → Prop where
  | start : Demand 0 1
  | expand {k m} : Demand k m → Demand (k+1) (m+m)

theorem doubled (k m : Nat) : Demand k m ↔ m = 2^k := by
  constructor
  · intro h
    induction h with
    | start => rfl
    | expand h ih => rw [ih,Nat.pow_succ,Nat.mul_two]
  · intro eq
    subst m
    induction k with
    | zero => exact .start
    | succ k ih =>
      rw [Nat.pow_succ,Nat.mul_two]
      exact .expand ih

/-- Encyclopedia §458. A perfect recovery of the designated content
    is compatible with changing the designation of each sound. -/
theorem sign :
    ∃ f g : Bool → Bool, (∀ s, f (f s) = s ∧ g (g s) = s ∧ f s ≠ g s) ∧
      (∀ s t, f s = f t ↔ g s = g t) := by
  refine ⟨id,Bool.not,?_,?_⟩
  · intro s
    cases s <;> decide
  · intro s t
    cases s <;> cases t <;> decide

/-- Right §102. Given one injury and a further injurious response to every injury,
    no natural-valued rank decreases along all such responses. -/
theorem reprisal {E : Type} (injury : E → Prop) (answers : E → E → Prop)
    (first : ∃ x, injury x)
    (again : ∀ x, injury x → ∃ y, answers x y ∧ injury y) :
    ¬ ∃ r : E → Nat, ∀ x y, injury x → answers x y → injury y → r y < r x := by
  rintro ⟨r,fall⟩
  have lower : ∀ k x, injury x → k ≤ r x := by
    intro k
    induction k with
    | zero => exact fun _ _ => Nat.zero_le _
    | succ k ih =>
      intro x hx
      obtain ⟨y,h,hy⟩ := again x hx
      exact Nat.lt_of_le_of_lt (ih y hy) (fall x y hx h hy)
  obtain ⟨x,h⟩ := first
  exact (Nat.lt_irrefl (r x)) (lower (r x + 1) x h)

/-- Right §245. For existing excess supply, calculate exactly when
    making work available increases the gap. No law about demand is assumed. -/
theorem relief (s d made bought : Nat) (stock : d ≤ s) :
    (s - d < (s+made) - (d+bought) ↔ bought < made) ∧
    ((s+made) - (d+bought) = 0 ↔ s-d+made ≤ bought) := by
  omega


/- PhG, Preface ¶2. Restrict the sequence to one site of a flowering plant. -/
inductive Stage where | bud | flower | fruit deriving DecidableEq
def bloom : Nat → Stage
  | 0 => .bud
  | 1 => .flower
  | _ => .fruit

theorem bud :
    (∀ s, ∃ t, bloom t = s) ∧
    (∀ t u, bloom t = .bud → bloom u = .flower → t < u) ∧
    (∀ t u, bloom t = .flower → bloom u = .fruit → t < u) ∧
    ¬ (∃ t, ∀ s, bloom t = s) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro s
    cases s
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  · intro t u
    unfold bloom
    split <;> split <;> simp <;> simp_all <;> omega
  · intro t u
    unfold bloom
    split <;> split <;> simp <;> simp_all <;> omega
  · rintro ⟨_,h⟩
    cases (h .bud).symm.trans (h .flower)

/- PhG ¶417. Helpers can step into the very same position. -/
theorem completed :
    ∃ project : Bool → Prop, ∃ takesCredit : Bool → Bool → Prop,
      (∀ a, project a ∧ takesCredit a a) ∧
      (∀ a b, a ≠ b → ¬ takesCredit a b ∧ ¬ takesCredit b a) ∧
      ¬ (∃ a, project a ∧ ∀ b, takesCredit b a) := by
  refine ⟨fun _ => True,Eq,fun _ => ⟨trivial,rfl⟩,
    fun _ _ h => ⟨h,Ne.symm h⟩,?_⟩
  rintro ⟨_,_,h⟩
  cases (h true).trans (h false).symm

/- PhG ¶¶584, 588–589. The requirement concerns each whole deed. -/
theorem head {P D : Type} (full : P → D → Prop) (leads : D → P)
    (exclusive : ∀ x a, full x a → x = leads a)
    (x y : P) (diff : x ≠ y) :
    (∀ a, ¬ (∀ z, full z a)) ∧
    (∃ R : Bool → Bool → Prop, (∀ z, ∃ a, R z a) ∧ (∀ a, ∃ z, R z a) ∧
      ¬ (∃ a, ∀ z, R z a)) := by
  refine ⟨fun a h => diff ((exclusive x a (h x)).trans (exclusive y a (h y)).symm),
    Eq, fun z => ⟨z,rfl⟩,fun a => ⟨a,rfl⟩,?_⟩
  rintro ⟨_,h⟩
  cases (h true).trans (h false).symm

/- PhG ¶808. A chronicle can be compatible with different accounts of dependence. -/
theorem chronicle :
    ∃ A B : Nat → Nat → Prop,
      (∀ x y, A x y → x < y) ∧ (∀ x y, B x y → x < y) ∧
      (∀ y, 0 < y → (∃ x, A x y) ∧ (∃ x, B x y)) ∧
      A 1 2 ∧ ¬ B 1 2 ∧ ¬ A 0 2 ∧ B 0 2 := by
  refine ⟨fun x y => x+1 = y,fun x y => x = 0 ∧ 0 < y,?_,?_,?_,
    rfl,by decide,by decide,by decide⟩
  · intro x y eq
    change x+1 = y at eq
    omega
  · rintro _ _ ⟨rfl,h⟩
    exact h
  · intro y h
    exact ⟨⟨y-1,by change y-1+1 = y; omega⟩,⟨0,rfl,h⟩⟩

/- WdL I, 1832. The example uses an invariant ratio and the explicit 4:14, 6:21. -/
def sameRatio (a b c d : Nat) := a*d = b*c
theorem ratio :
    sameRatio 2 7 4 14 ∧ sameRatio 2 7 6 21 ∧
    (∀ k, sameRatio 2 7 (2*k) (7*k)) ∧ (∀ a b, sameRatio a b 0 0) ∧
    ¬ (∀ a b c d e f, sameRatio a b c d → sameRatio c d e f → sameRatio a b e f) ∧
    (∀ a b c d e f, 0 < d → sameRatio a b c d → sameRatio c d e f → sameRatio a b e f) := by
  refine ⟨rfl,rfl,?_,?_,?_,?_⟩
  · intro k
    unfold sameRatio
    omega
  · intro _ _
    simp [sameRatio]
  · intro h
    have bad := h 2 1 0 0 3 1 rfl rfl
    exact (by decide : (2:Nat)*1 ≠ 1*3) bad
  · intro a b c d e f hd h g
    unfold sameRatio at *
    apply Nat.eq_of_mul_eq_mul_left hd
    calc
      d * (a * f) = a * d * f := by ac_rfl
      _ = b*c*f := by rw [h]
      _ = b*(c*f) := Nat.mul_assoc _ _ _
      _ = b*(d*e) := by rw [g]
      _ = d*(b*e) := by ac_rfl

/- A645–646. For x² − ax − b, can the derived equation be imposed at a root?
   Use the other root a−x, without differentiating a pointwise equality. -/
def solves (a b x : Int) := x*x = a*x+b

theorem repeated (a b x : Int) (root : solves a b x) :
    solves a b (a-x) ∧ (2*x-a = 0 ↔ x = a-x) ∧
    ((2*x-a = 0) ↔ ∀ t, solves a b t → t = x) ∧
    (solves 3 4 4 ∧ (2*(4:Int)-3 ≠ 0)) ∧
    (solves 6 (-9) 3 ∧ 2*(3:Int)-6 = 0) := by
  unfold solves at *
  have other : (a-x)*(a-x) = a*(a-x)+b := by
    rw [Int.sub_mul, Int.mul_sub x, Int.mul_comm x a]
    omega
  refine ⟨other,by omega,⟨?_,?_⟩,by decide,by decide⟩
  · intro eq t ht
    have h : a = x + x := by omega
    rw [h,Int.add_mul] at ht root
    have z : (t-x)*(t-x) = 0 := by
      rw [Int.sub_mul,Int.mul_sub,Int.mul_sub, Int.mul_comm t x]
      omega
    rcases Int.mul_eq_zero.mp z with f|f <;> omega
  · intro h
    have := h _ other
    omega

/- A665. Distinguish a change of measure from repeated addition. -/
structure Dim where
  value : Nat
  degree : Nat
  deriving DecidableEq
def times (u v : Dim) : Dim := ⟨u.value*v.value,u.degree+v.degree⟩
def inTenths (u : Dim) := u.value * 10^u.degree

theorem feet :
    times ⟨3,0⟩ ⟨4,1⟩ = ⟨12,1⟩ ∧ times ⟨3,1⟩ ⟨4,1⟩ = ⟨12,2⟩ ∧
    inTenths ⟨12,1⟩ = 120 ∧ inTenths ⟨12,2⟩ = 1200 ∧
    ¬ ∃ f : Nat → Nat, ∀ x, f x.value = inTenths x := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  rintro ⟨_,h⟩
  exact (by decide : (120:Nat) ≠ 1200) ((h ⟨12,1⟩).symm.trans (h ⟨12,2⟩))

/- TWA 5, 397. A single grain and a finite succession of removals. -/
theorem grains (heap : Nat → Prop) (n : Nat) (empty : ¬ heap 0) (many : heap n) :
    (∃ k, k < n ∧ heap (k+1) ∧ ¬ heap k) ∧
    ¬ (∀ k, k < n → heap (k+1) → heap k) := by
  have crossing : ∀ j, heap j → ∃ k, k < j ∧ heap (k+1) ∧ ¬ heap k := by
    intro j
    induction j with
    | zero => exact fun h => (empty h).elim
    | succ j ih =>
      intro s
      by_cases h : heap j
      · obtain ⟨k,l,r,u⟩ := ih h
        exact ⟨k, Nat.lt_succ_of_lt l, r, u⟩
      · exact ⟨j,Nat.lt_succ_self j,s,h⟩
  obtain ⟨k,l,r,u⟩ := crossing n many
  exact ⟨⟨k,l,r,u⟩,fun h => u (h k l r)⟩


/- WdL II A990. Holding the bearer constant while the relation varies. -/
def asFather {P : Type} (hasSon : P → P → Prop) (x : P) := ∃ y, hasSon x y
def asSon {P : Type} (hasSon : P → P → Prop) (y : P) := ∃ x, hasSon x y

theorem relation {P : Type} (r : P → P → Prop) :
    ((∃ x, asFather r x) ↔ ∃ y, asSon r y) ∧
    (∃ f : Nat → Nat → Prop, (∀ n, ¬ f n n) ∧ asFather f 1 ∧ asSon f 1 ∧
      ¬ asFather (fun _ _ : Nat => False) 1) := by
  refine ⟨⟨?_,?_⟩,fun x y => x+1 = y,fun n => by change n+1 ≠ n; omega,
    ⟨2,rfl⟩,⟨0,rfl⟩,fun ⟨_,h⟩ => h⟩
  · rintro ⟨x,y,h⟩
    exact ⟨y,x,h⟩
  · rintro ⟨y,x,h⟩
    exact ⟨x,y,h⟩

/- A1062. A collection of conditions with finite witnesses. -/
theorem together (ready : Nat → Nat → Prop)
    (holds : ∀ c t u, t ≤ u → ready c t → ready c u)
    (each : ∀ c, ∃ t, ready c t) :
    (∀ n, ∃ t, ∀ c, c < n → ready c t) ∧
    (∃ F : Nat → Nat → Prop, (∀ c t u, t ≤ u → F c t → F c u) ∧
      (∀ c, ∃ t, F c t) ∧ ¬ (∃ t, ∀ c, F c t)) := by
  refine ⟨?_,Nat.le,fun _ _ _ lt h => Nat.le_trans h lt,fun c => ⟨c,Nat.le_refl _⟩,?_⟩
  · intro n
    induction n with
    | zero => exact ⟨0,fun c bad => (Nat.not_lt_zero c bad).elim⟩
    | succ n ih =>
      obtain ⟨t,all⟩ := ih
      obtain ⟨s,new⟩ := each n
      refine ⟨t+s,fun c hc => ?_⟩
      by_cases eq : c = n
      · subst c
        exact holds _ _ _ (by omega) new
      · exact holds _ _ _ (by omega) (all c (by omega))
  · rintro ⟨t,h⟩
    exact (Nat.not_succ_le_self t) (h (t+1))

/- WdL III A1437, A1443. Projecting out the domain of the predicate loses something. -/
theorem rose {X C : Type} (color : X → C → Prop) (r : C) (x : X)
    (notRed : ¬ color x r) :
    ((∃ c, color x c) ↔ (∃ c, c ≠ r ∧ color x c)) ∧
    (∃ R : Bool → C → Prop, (∀ z, ¬ R z r) ∧ ¬ (∃ c, R true c)) := by
  refine ⟨⟨?_,?_⟩,fun _ _ => False,fun _ h => h,fun ⟨_,h⟩ => h⟩
  · rintro ⟨c,h⟩
    exact ⟨c,fun eq => notRed (eq ▸ h),h⟩
  · rintro ⟨c,_,h⟩
    exact ⟨c,h⟩

/- A1817–1819. An end kept fixed while objective conditions differ. -/
def achieves (world action : Bool) := world = action

theorem practical {O : Type} (see : Bool → O) :
    ((∃ choose : O → Bool, ∀ i, achieves i (choose (see i))) ↔
      see true ≠ see false) ∧ (∀ i, ∃ a, achieves i a) ∧
    ¬ (∃ a, ∀ i, achieves i a) := by
  refine ⟨⟨?_,?_⟩,fun i => ⟨i,rfl⟩,?_⟩
  · rintro ⟨f,h⟩ eq
    have ff : true = false := (h true).trans ((congrArg f eq).trans (h false).symm)
    cases ff
  · intro neq
    let _d := Classical.propDecidable
    refine ⟨fun z => if z = see true then true else false,?_⟩
    intro i
    cases i <;> simp [achieves,Ne.symm neq]
  · rintro ⟨_,h⟩
    cases (h true).trans (h false).symm

/- Enz. §270 Anm. Kepler's scaling fixes A/T² at a given orbital scale A,
   not a value depending on the instantaneous distance r along an ellipse. -/
def kepler (a t b u : Nat) := a*a*a*(u*u) = b*b*b*(t*t)
def inverseScaling (a t b u : Nat) := (a*(u*u))*(a*a) = (b*(t*t))*(b*b)
theorem ellipse :
    (∀ a t b u, kepler a t b u ↔ inverseScaling a t b u) ∧
    kepler 1 1 4 8 ∧ (2+6 : Nat) = 4+4 ∧
    ¬ ∃ f : Nat → Nat → Nat, (∀ r : Nat, (r = 2 ∨ r = 6) → f 4 8 * (r*r) = 36) := by
  refine ⟨?_,rfl,rfl,?_⟩
  · intro a t b u
    unfold kepler inverseScaling
    rw [show a*a*a*(u*u) = (a*(u*u))*(a*a) by ac_rfl,
      show b*b*b*(t*t) = (b*(t*t))*(b*b) by ac_rfl]
  · rintro ⟨f,h⟩
    have a : f 4 8 * 4 = 36 := h 2 (Or.inl rfl)
    have b : f 4 8 * 36 = 36 := h 6 (Or.inr rfl)
    omega

/- Rph §67. Test the scope of "limited use", allowing a fresh grant each time. -/
theorem hours :
    ∃ grant : Nat → Nat → Prop, (∀ i, ∃ k, ∀ t, grant i t → t < k) ∧
      (∀ i j t, grant i t → grant j t → i = j) ∧
      (∀ t, ∃ i, grant i t) ∧ ¬ (∃ i, ∀ t, grant i t) := by
  refine ⟨Eq,fun i => ⟨i+1,?_⟩,fun _ _ _ a b => a.trans b.symm,fun t => ⟨t,rfl⟩,?_⟩
  · rintro _ rfl
    exact Nat.lt_succ_self _
  · rintro ⟨i,h⟩
    exact (Nat.ne_of_lt (Nat.lt_succ_self i)) (h (i+1))

/- §127 Anm. An illustrative debtor's reserve and divisible proceeds. -/
theorem tools (wealth reserve debt : Nat) (need : reserve ≤ wealth) :
    (∀ p, p ≤ debt ∧ p + reserve ≤ wealth ↔ p ≤ min debt (wealth-reserve)) ∧
    (debt ≤ wealth - reserve ↔ debt + reserve ≤ wealth) ∧
    (reserve > 0 → ¬ (wealth + reserve ≤ wealth)) := by
  refine ⟨?_,by omega,by omega⟩
  intro p
  rw [Nat.le_min]
  omega

/- §198. Two simplified production sites. -/
def made (i g : Bool) : Nat := if i = g then 3 else 0
theorem divided :
    (∀ i, 1+1 < made i true + made i false) ∧
    (∀ g, 1+1 < made true g + made false g) ∧
    (∀ i, (∃ g, made i g = 0) ∧ ¬ (∀ g, 0 < made i g)) ∧
    (∀ i g, made i g = 0 → made (!i) g = 3) := by
  simp only [made]
  decide

/- §214 Anm. Distinguish a range of defensible choices and a fixed legal limit. -/
theorem sentence (minDays maxDays : Nat)
    (lo : minDays ≤ 364) (hi : 365 ≤ maxDays) :
    (∃ x y, minDays ≤ x ∧ x ≤ maxDays ∧ minDays ≤ y ∧ y ≤ maxDays ∧ x+1 = y) ∧
    (∀ d, minDays ≤ d → d ≤ maxDays → (∃ e, minDays ≤ e ∧ e ≤ maxDays ∧ d ≠ e)) ∧
    (∀ d : Nat, d+1 ≠ d) := by
  refine ⟨⟨364,365,lo,by omega,by omega,hi,rfl⟩,?_,fun _ => by omega⟩
  intro d _ _
  by_cases h : d = 364
  · exact ⟨365, by omega,hi,by omega⟩
  · exact ⟨364,lo,by omega,h⟩

/- Reformbill. Retaining fixed seats after a change in relative populations. -/
theorem boroughs (a b c d m n : Nat) (pos : 0 < m)
    (old : a*n = b*m) (shift : a*d ≠ b*c) :
    c*n ≠ d*m := by
  intro h
  apply shift
  apply Nat.eq_of_mul_eq_mul_left pos
  calc
    m * (a*d) = (d*m)*a := by ac_rfl
    _ = (c*n)*a := by rw [h]
    _ = c*(a*n) := by ac_rfl
    _ = c*(b*m) := by rw [old]
    _ = m*(b*c) := by ac_rfl

end Read.Hegel

namespace Scope.Hegel
open Read.Hegel

/-- 把第 k 轮的位置数改作轮数的两倍。 -/
theorem altered_doubled : ¬ (
    ∀ k n : Nat, Demand k n ↔ n = 2 * k) := by
  intro h
  exact (by decide : (8 : Nat) ≠ 2*3) ((h 3 8).mp ((doubled 3 8).mpr rfl))

/-- 只要新增购买吸收了新增产品，就认为旧的滞销也消失。 -/
theorem altered_relief : ¬ (
    ∀ s d m b : Nat, d ≤ s → (s - d < (s + m) - (d + b) ↔ b < m) ∧ ((s + m) - (d + b) = 0 ↔ m ≤ b)) := by
  intro h
  have z := (h 2 1 1 1 (by decide)).2.mpr (by decide)
  exact (by decide : (2+1:Nat)-(1+1) ≠ 0) z

end Scope.Hegel
