/-!
Das Kapital, Buch I. Chapter numbers follow the German edition (MEW 23).
The monetary unit, when used, is fixed within each comparison.
A value expression has a direction even if the quantities can be equated.
-/
namespace Roundtrip.Marx

-- I.1, p. 55. The product consumed by its maker is useful and made
-- with labour. Production for others enters the question of commodity form.
theorem use_boundary {X : Type} (U V L C O N : X → Prop)
    (requiresUse : ∀ x, V x → U x) (requiresLabour : ∀ x, V x → L x)
    (forOthers : ∀ x, C x → O x)
    (air : ∃ x, U x ∧ ¬ L x) (waste : ∃ x, L x ∧ ¬ U x)
    (own : ∃ x, N x ∧ U x ∧ L x ∧ ¬ O x) :
    (∃ x, U x ∧ ¬ V x) ∧ (∃ x, L x ∧ ¬ V x) ∧ (∃ x, N x ∧ U x ∧ L x ∧ ¬ C x) := by
  obtain ⟨x, ux, nx⟩ := air
  obtain ⟨y, ly, ny⟩ := waste
  obtain ⟨z, needs, uz, lz, nz⟩ := own
  exact ⟨⟨x, ux, fun v => nx (requiresLabour x v)⟩,
    ⟨y, ly, fun v => ny (requiresUse y v)⟩, ⟨z, needs, uz, lz, fun c => nz (forOthers z c)⟩⟩

-- Fix the total socially necessary time and double the customary output.
theorem handloom {q a b : Nat} (output : 0 < q)
    (sameTime : q * a = (q * 2) * b) (positive : 0 < b) :
    a = 2 * b ∧ b < a := by
  rw [Nat.mul_assoc] at sameTime
  have eq := Nat.eq_of_mul_eq_mul_left output sameTime
  exact ⟨eq, by omega⟩

-- I.3. A table is one display. Its arrows do not denote actual trades.
structure Table (G : Type) where
  shows : G → G → Prop
  noSelf : ∀ x, ¬ shows x x


def Relative {G : Type} (T : Table G) (x : G) := ∃ y, T.shows x y
def Equivalent {G : Type} (T : Table G) (y : G) := ∃ x, T.shows x y
def Single {G : Type} (T : Table G) (a b : G) :=
  ∀ x y, T.shows x y ↔ x = a ∧ y = b
def transposeTable {G : Type} (T : Table G) : Table G :=
  ⟨fun x y => T.shows y x, T.noSelf⟩
def Pairing {G : Type} (T : Table G) (x y : G) := T.shows x y ∨ T.shows y x

/-- A.1. Both roles occur and no one good has both in this expression. -/
theorem single_poles {G : Type} {T : Table G} {a b : G} (h : Single T a b) :
    Relative T a ∧ Equivalent T b ∧
    (∀ x, Relative T x → ¬ Equivalent T x) ∧ Single (transposeTable T) b a := by
  have ab := (h a b).mpr ⟨rfl, rfl⟩
  refine ⟨⟨b, ab⟩, ⟨a, ab⟩, ?_, ?_⟩
  · rintro x ⟨y, xy⟩ ⟨z, zx⟩
    exact T.noSelf x ((h x x).mpr ⟨((h x y).mp xy).1, ((h z x).mp zx).2⟩)
  · intro x y
    exact (h y x).trans and_comm

/-- B. Only e is on the relative side, against all other commodities. -/
def Expanded {G : Type} (T : Table G) (e : G) :=
  Relative T e ∧ ∀ x y, T.shows x y ↔ x = e ∧ y ≠ e

/-- C. All other kinds express their value in e, and only e is the common
material of this display. The witness excludes the empty case. -/
def General {G : Type} (T : Table G) (e : G) :=
  Equivalent T e ∧ (∀ x, x ≠ e → T.shows x e) ∧
  (∀ x y, T.shows x y → y = e)

/-- Inverting the entire expanded display, not a single equality, gives C. -/
theorem reverse_total {G : Type} (T : Table G) (e : G) :
    Expanded T e ↔ General (transposeTable T) e := by
  constructor
  · rintro ⟨occurs, shape⟩
    exact ⟨occurs, fun x ne => (shape e x).mpr ⟨rfl, ne⟩,
      fun x y xy => ((shape y x).mp xy).1⟩
  · rintro ⟨occurs, all, only⟩
    refine ⟨occurs, ?_⟩
    intro x y
    constructor
    · intro xy
      have hx := only y x xy
      subst x
      exact ⟨rfl, fun hy => T.noSelf e (hy ▸ xy)⟩
    · rintro ⟨rfl, ne⟩
      exact all y ne

/-- C.2. Exclusion concerns the unified relative form in this table.
It does not deny that e has a relative value in a different display. -/
theorem excluded {G : Type} {T : Table G} {e : G} (h : General T e) :
    (∀ x, Relative T x ↔ x ≠ e) ∧ (∀ x, Equivalent T x ↔ x = e) := by
  constructor
  · intro x
    constructor
    · rintro ⟨y, xy⟩ rfl
      exact T.noSelf x ((h.2.2 x y xy) ▸ xy)
    · exact fun ne => ⟨e, h.2.1 x ne⟩
  · intro x
    constructor
    · rintro ⟨y, yx⟩
      exact h.2.2 y x yx
    · rintro rfl
      exact h.1

theorem unique_role {G : Type} {T : Table G} {e f : G} (he : General T e)
    (hf : General T f) : e = f :=
  ((excluded hf).2 e).mp he.1

/-- C.1, pp. 80–81. Extend the range of goods while retaining the old
display. If a common form is maintained, every newcomer must use its
existing equivalent. This does not assume that actual markets always
preserve the old display. -/
theorem new_kind {G : Type} {L : Type} {T : Table G} {U : Table L} {e : G} {f : L}
    (embed : G → L) (old : General T e) (larger : General U f)
    (keep : ∀ x y, T.shows x y → U.shows (embed x) (embed y))
    (z : L) (fresh : ∀ x, z ≠ embed x) :
    f = embed e ∧ U.shows z (embed e) := by
  obtain ⟨x, hx⟩ := old.1
  have eq := larger.2.2 _ _ (keep x e hx)
  subst f
  exact ⟨rfl, larger.2.1 z (fresh e)⟩

/-- A four-kind example. Dropping direction preserves every unordered
pair, yet the reversed display has no general equivalent at all. -/
inductive Good where
  | linen | coat | gold | wheat
  deriving DecidableEq


def common (e : Good) : Table Good where
  shows x y := x ≠ e ∧ y = e
  noSelf _ h := h.1 h.2

theorem common_is_general (e : Good) : General (common e) e := by
  refine ⟨?_, fun _ ne => ⟨ne, rfl⟩, fun _ _ h => h.2⟩
  cases e with
  | linen => exact ⟨Good.coat, by decide, rfl⟩
  | coat => exact ⟨Good.gold, by decide, rfl⟩
  | gold => exact ⟨Good.linen, by decide, rfl⟩
  | wheat => exact ⟨Good.gold, by decide, rfl⟩

theorem pairing_insufficient :
    ∃ T U : Table Good, (∀ x y, Pairing T x y ↔ Pairing U x y) ∧
    General T Good.linen ∧ Expanded U Good.linen ∧ ¬ ∃ e, General U e := by
  refine ⟨common Good.linen, transposeTable (common Good.linen), fun _ _ => or_comm,
    common_is_general Good.linen, (reverse_total _ _).mpr (common_is_general Good.linen), ?_⟩
  rintro ⟨e, h⟩
  have c : Good.coat = e := h.2.2 Good.linen Good.coat ⟨by decide, rfl⟩
  have g : Good.gold = e := h.2.2 Good.linen Good.gold ⟨by decide, rfl⟩
  exact Good.noConfusion (c.trans g.symm)

/-- Chapter 2, p. 101. This compatibility test holds each owner's
proposed display fixed. It says nothing about the social actions that
change the proposals. There need not be an explicit collective vote. -/
def Joint {G : Type} {I : Type} (plans : I → Table G) :=
  ∃ T e, General T e ∧ ∀ i x y, (plans i).shows x y → T.shows x y

theorem joint_iff {G : Type} {I : Type} (plans : I → Table G) (fav : I → G)
    (h : ∀ i, General (plans i) (fav i)) (base : I) :
    Joint plans ↔ ∀ i, fav i = fav base := by
  constructor
  · rintro ⟨T, e, ht, contains⟩
    have agree (i : I) : fav i = e := by
      obtain ⟨x, hx⟩ := (h i).1
      exact ht.2.2 x _ (contains i _ _ hx)
    exact fun i => (agree i).trans (agree base).symm
  · intro agree
    refine ⟨plans base, fav base, h base, ?_⟩
    intro i x y xy
    have right := ((h i).2.2 x y xy).trans (agree i)
    have left := ((excluded (h i)).1 x).mp ⟨y, xy⟩
    rw [agree i] at left
    rw [right]
    exact (h base).2.1 x left

/-- If every owner claims this role for their own kind, their displays
cannot all be retained in one common form. -/
theorem own_goods_conflict : (∀ i, General (common i) i) ∧ ¬ Joint common := by
  refine ⟨common_is_general, ?_⟩
  intro together
  have bad : Good.coat = Good.linen := (joint_iff common id common_is_general Good.linen).mp together Good.coat
  exact Good.noConfusion bad

/-- C.3–D. This is a test for persistence alone, not a definition of money. -/
def Fixed {G : Type} (H : Nat → Table G) (e : G) :=
  ∃ n, ∀ t, n ≤ t → General (H t) e

theorem fixed_unique {G : Type} {H : Nat → Table G} {e f : G}
    (he : Fixed H e) (hf : Fixed H f) : e = f := by
  obtain ⟨m, p⟩ := he
  obtain ⟨n, q⟩ := hf
  exact unique_role (p (max m n) (Nat.le_max_left _ _))
    (q (max m n) (Nat.le_max_right _ _))

/-- No finite run with gold distinguishes permanent fixation from a
later rotation of the role. This tests persistence alone. -/
theorem finite_window (n : Nat) :
    ∃ P Q : Nat → Table Good, (∀ t, t ≤ n → P t = Q t) ∧
      (∀ t, General (P t) Good.gold) ∧ (∀ t, ∃ e, General (Q t) e) ∧
      Fixed P Good.gold ∧ ¬ ∃ e, Fixed Q e := by
  let pick : Nat → Good := fun t => if t ≤ n ∨ t % 2 = 0 then Good.gold else Good.linen
  refine ⟨fun _ => common Good.gold, fun t => common (pick t), ?_,
    fun _ => common_is_general Good.gold, fun t => ⟨pick t, common_is_general _⟩,
    ⟨0, fun _ _ => common_is_general Good.gold⟩, ?_⟩
  · intro t ht
    simp [pick, ht]
  · rintro ⟨e, m, hm⟩
    let k := 2 * (n + m + 1)
    have he : pick k = e := unique_role (common_is_general _) (hm k (by omega))
    have ho : pick (k+1) = e :=
      unique_role (common_is_general _) (hm (k+1) (by omega))
    have h₀ : pick k = Good.gold := if_pos (Or.inr (by omega))
    have h₁ : pick (k+1) = Good.linen := if_neg (by omega)
    exact Good.noConfusion (h₀.symm.trans (he.trans (ho.symm.trans h₁)))

-- I.4. An intrinsic classification of the commodity bodies cannot
-- reproduce the social roles across all the displays just constructed.
theorem mediated_role :
    ¬ ∃ F : Good → Prop, ∀ e x, Equivalent (common e) x ↔ F x := by
  rintro ⟨F, h⟩
  have fixed := (h Good.gold Good.gold).mp (common_is_general Good.gold).1
  have eq := ((excluded (common_is_general Good.linen)).2 Good.gold).mp
    ((h Good.linen Good.gold).mpr fixed)
  exact Good.noConfusion eq

-- III.1, pp. 116–117. The form permits divergence. Circumstances
-- determine which quotations are available for one quarter of wheat.
def Quote (T : Table Good) (possible : Nat → Prop) (p : Nat) : Prop :=
  T.shows Good.wheat Good.gold ∧ possible p

theorem wheat_prices (possible : Nat → Prop) (low : possible 1) (high : possible 3) :
    ∃ T, General T Good.gold ∧ (∃ p, Quote T possible p ∧ p < 2) ∧
      (∃ p, Quote T possible p ∧ 2 < p) := by
  have h := common_is_general Good.gold
  have w := h.2.1 Good.wheat (by decide)
  exact ⟨_, h, ⟨1, ⟨w, low⟩, by decide⟩, ⟨3, ⟨w, high⟩, by decide⟩⟩

-- IV. The positive increment tests the result of a monetary circuit.
def Increment (a b : Nat) : Prop := ∃ d, 0 < d ∧ b = a + d

theorem increment_iff (a b : Nat) : Increment a b ↔ a < b := by
  constructor
  · rintro ⟨d, hd, he⟩
    omega
  · intro h
    exact ⟨b - a, by omega, by omega⟩

-- A sequence of bilateral redistributions in a closed pair of accounts.
inductive Transfers : Nat → Nat → Nat → Nat → Prop where
  | start (a b : Nat) : Transfers a b a b
  | left {a b x y d : Nat} : Transfers a b x (y+d) → Transfers a b (x+d) y
  | right {a b x y d : Nat} : Transfers a b (x+d) y → Transfers a b x (y+d)

theorem redistribution {a b x y : Nat} (t : Transfers a b x y) :
    a + b = x + y := by
  induction t with
  | start => rfl
  | left _ ih => omega
  | right _ ih => omega

theorem gain_and_loss {a b x y : Nat} (t : Transfers a b x y) :
    ¬ Increment (a+b) (x+y) ∧ (Increment a x ↔ y < b) := by
  have h := redistribution t
  rw [increment_iff, increment_iff]
  omega

-- V–VII. One production period. c counts only the value used up.
-- The value of labour-power equals r*n. The baseline assumes sale at value.
structure Day where
  c : Nat
  r : Nat
  n : Nat
  s : Nat
  ratePos : 0 < r
  needPos : 0 < n

def hours (d : Day) := d.n + d.s
def wage (d : Day) := d.r * d.n
def surplus (d : Day) := d.r * d.s
def advance (d : Day) := d.c + wage d
def product (d : Day) := d.c + d.r * hours d

theorem product_split (d : Day) : product d = advance d + surplus d := by
  unfold product advance hours wage surplus
  rw [Nat.mul_add, Nat.add_assoc]

theorem valorization (d : Day) : Increment (advance d) (product d) ↔ d.n < hours d := by
  rw [increment_iff, product_split]
  unfold surplus hours
  by_cases ht : d.s = 0
  · rw [ht, Nat.mul_zero]
    omega
  · have pos := Nat.mul_pos d.ratePos (Nat.pos_of_ne_zero ht)
    omega

-- V.2. Half-shillings allow the chapter's hourly rate to be integral.
theorem yarn_case :
    ∃ d : Day, hours d = 12 ∧ wage d = 6 ∧ advance d = 54 ∧ product d = 60 ∧
      product d = 20 * 3 ∧
      Increment (advance d) (product d) ∧
      ¬ Transfers (advance d) 0 (product d) 0 := by
  let d : Day := ⟨48, 1, 6, 6, by decide, by decide⟩
  have g := (valorization d).mpr (by show 6 < 12; decide)
  refine ⟨d, rfl, rfl, rfl, rfl, rfl, g, ?_⟩
  intro t
  exact (gain_and_loss t).1 g

-- Equality and comparison of fractions always use cross products.
theorem time_ratio (d : Day) :
    0 < wage d ∧ surplus d * d.n = wage d * d.s := by
  unfold surplus wage
  exact ⟨Nat.mul_pos d.ratePos d.needPos, Nat.mul_right_comm _ _ _⟩

theorem share_below_rate (d : Day) (s : 0 < d.s) :
    wage d * d.s < surplus d * hours d := by
  obtain ⟨_, eq⟩ := time_ratio d
  unfold hours
  rw [← eq, Nat.mul_add]
  have h := Nat.mul_pos (show 0 < surplus d from Nat.mul_pos d.ratePos s) s
  omega

-- VIII.1. Equal costs of reproducing labour-power allow different days.
theorem open_day :
    ∃ a m b : Day, a.n = 6 ∧ m.n = 6 ∧ b.n = 6 ∧ wage a = wage m ∧ wage m = wage b ∧
      hours a = 7 ∧ hours m = 9 ∧ hours b = 12 ∧
      Increment (advance a) (product a) ∧ Increment (advance m) (product m) ∧
      Increment (advance b) (product b) ∧ surplus a < surplus m ∧ surplus m < surplus b := by
  let a : Day := ⟨12, 1, 6, 1, by decide, by decide⟩
  let m : Day := ⟨12, 1, 6, 3, by decide, by decide⟩
  let b : Day := ⟨12, 1, 6, 6, by decide, by decide⟩
  refine ⟨a, m, b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (valorization a).mpr ?_, (valorization m).mpr ?_,
    (valorization b).mpr ?_, ?_, ?_⟩ <;> simp [a, m, b, hours, surplus]

-- IX, p. 322. At the same value of labour-power, the rate doubles
-- from one half to one. Halving the workforce then preserves the mass.
theorem mass_not_rate :
    ∃ a b : Day, a.n = 6 ∧ b.n = 6 ∧ a.s = 3 ∧ b.s = 6 ∧
      wage a = wage b ∧ surplus a < surplus b ∧
      surplus a * wage b < surplus b * wage a ∧ 50 * surplus b = 100 * surplus a := by
  exact ⟨⟨12, 1, 6, 3, by decide, by decide⟩, ⟨12, 1, 6, 6, by decide, by decide⟩,
    rfl, rfl, rfl, rfl, rfl, by decide, by decide, rfl⟩

-- X, XIV–XV. Comparison at a constant intensity and unit of value.
theorem increase_test (a b : Day) (intensity : a.r = b.r) :
    surplus a < surplus b ↔ hours a + b.n < hours b + a.n := by
  unfold surplus hours
  rw [intensity]
  constructor
  · intro h
    have : a.s < b.s := Nat.lt_of_mul_lt_mul_left h
    omega
  · intro h
    exact Nat.mul_lt_mul_of_pos_left (by omega) b.ratePos

theorem absolute_route (a b : Day) (intensity : a.r = b.r) (same : a.n = b.n) :
    surplus a < surplus b ↔ hours a < hours b := by
  rw [increase_test a b intensity]
  omega

theorem relative_route (a b : Day) (intensity : a.r = b.r)
    (same : hours a = hours b) :
    surplus a < surplus b ↔ b.n < a.n := by
  rw [increase_test a b intensity]
  omega

-- One component of the fixed subsistence basket becomes cheaper.
theorem basket_channel (a b : Day) (intensity : a.r = b.r)
    (same : hours a = hours b) {q u v rest : Nat} (qpos : 0 < q)
    (technology : q * u = (q * 2) * v) (vpos : 0 < v)
    (old : a.n = rest + u) (now : b.n = rest + v) :
    surplus a < surplus b ∧ wage b < wage a := by
  have cheaper := (handloom qpos technology vpos).2
  have hn : b.n < a.n := by omega
  refine ⟨(relative_route a b intensity same).mpr hn, ?_⟩
  unfold wage
  rw [intensity]
  exact Nat.mul_lt_mul_of_pos_left hn b.ratePos

-- XVII. In the value case, paying the full daily value of labour-power
-- need not pay the equivalent of all the value created that day.
theorem wage_appearance (d : Day) :
    wage d < d.r * hours d ↔ Increment (advance d) (product d) := by
  rw [valorization]
  unfold wage
  exact ⟨Nat.lt_of_mul_lt_mul_left, fun h => Nat.mul_lt_mul_of_pos_left h d.ratePos⟩

-- XVIII. Compare the implied price per hour without truncating fractions.
theorem time_wage (a b : Day) (intensity : a.r = b.r) (same : a.n = b.n)
    (longer : hours a < hours b) :
    wage a = wage b ∧ wage b * hours a < wage a * hours b ∧
    surplus a < surplus b := by
  have eq : wage a = wage b := by unfold wage; rw [same, intensity]
  refine ⟨eq, ?_, (absolute_route a b intensity same).mpr longer⟩
  rw [eq]
  exact Nat.mul_lt_mul_of_pos_left longer (time_ratio b).1

-- XXI–XXII. Production repeated at the same scale or on a larger scale.
-- The model assumes realization, replacement, and available physical inputs.
def Reinvest (d : Day) (spent next : Nat) := next + spent = product d

theorem division_of_surplus (d : Day) (spent next : Nat) (h : Reinvest d spent next) :
    (advance d = next ↔ spent = surplus d) ∧
    (Increment (advance d) next ↔ spent < surplus d) := by
  unfold Reinvest at h
  rw [product_split] at h
  rw [increment_iff]
  omega

theorem simple_reproduction (d : Day) (k : Nat → Nat) (start : k 0 = advance d)
    (renew : ∀ t, k t = advance d → Reinvest d (surplus d) (k (t+1)))
    (s : 0 < d.s) :
    (∀ t, k t = advance d) ∧ ∃ t, advance d ≤ t * surplus d := by
  constructor
  · intro t
    induction t with
    | zero => exact start
    | succ t ih => exact ((division_of_surplus d _ _ (renew t ih)).1.mpr rfl).symm
  · have positive : 1 ≤ surplus d := Nat.mul_pos d.ratePos s
    exact ⟨advance d, by simpa using Nat.mul_le_mul_left (advance d) positive⟩

theorem expanded_reproduction (d : Day) (next : Nat) (h : Reinvest d 0 next) :
    Increment (advance d) next ↔ d.n < hours d := by
  unfold Reinvest at h
  rw [Nat.add_zero] at h
  rw [h]
  exact valorization d

-- XXIII. A given composition fixes the variable part per unit of capital.
theorem unchanged_composition {k l v w : Nat} (positive : 0 < v)
    (growth : Increment k l) (ratio : w * k = v * l) : v < w := by
  have larger := Nat.mul_lt_mul_of_pos_left ((increment_iff k l).mp growth) positive
  rw [← ratio] at larger
  exact Nat.lt_of_mul_lt_mul_right larger

theorem changing_composition :
    ∃ k l v w : Nat, k = 6000 ∧ l = 18000 ∧ 2 * v = k ∧ 5 * w = l ∧
      Increment k l ∧ v < w ∧ w * k < v * l := by
  exact ⟨6000, 18000, 3000, 3600, rfl, rfl, rfl, rfl,
    (increment_iff _ _).mpr (by decide), by decide, by decide⟩

-- IV.3, XXI and XXIV–XXV. A class position has two distinct conditions.
-- L tracks disposal of labour-power. A tracks independent access to means.
def Available {P : Type} (L A : P → Prop) := ∃ x, L x ∧ ¬ A x

theorem double_freedom {P : Type} (L A seller : P → Prop) (C : Prop)
    (purchase : C → ∃ x, seller x) (disposal : ∀ x, seller x → L x)
    (separated : ∀ x, seller x → ¬ A x) :
    (C → ∃ x, seller x ∧ L x ∧ ¬ A x) ∧ ((∀ x, L x → A x) → ¬ C) := by
  have samePerson : C → ∃ x, seller x ∧ L x ∧ ¬ A x := by
    intro hc
    obtain ⟨x, hx⟩ := purchase hc
    exact ⟨x, hx, disposal x hx, separated x hx⟩
  refine ⟨samePerson, ?_⟩
  intro autonomy hc
  obtain ⟨x, _, lx, nx⟩ := samePerson hc
  exact nx (autonomy x lx)

-- Class reproduction can replace individual sellers at each stage.
theorem reproduced_separation {P : Type} (L A : Nat → P → Prop)
    (initial : Available (L 0) (A 0))
    (renew : ∀ t x, L t x → ¬ A t x → ∃ y, L (t+1) y ∧ ¬ A (t+1) y)
    (t : Nat) : Available (L t) (A t) := by
  induction t with
  | zero => exact initial
  | succ t ih =>
    obtain ⟨x, lx, ax⟩ := ih
    exact renew t x lx ax

theorem prior_expropriation {P : Type} (L A : Nat → P → Prop) (C : Nat → Prop)
    (purchase : ∀ t, C t → Available (L t) (A t))
    (initial : ∀ x, A 0 x)
    (renew : ∀ t x, L t x → ¬ A t x → ∃ y, L (t+1) y ∧ ¬ A (t+1) y)
    (k : Nat) (rise : C k) :
    ¬ C 0 ∧ (∃ x, A 0 x ∧ ¬ A k x) ∧
    (∀ n, Available (L (k+n)) (A (k+n))) := by
  refine ⟨(double_freedom (L 0) (A 0) (fun x => L 0 x ∧ ¬ A 0 x) _
    (purchase 0) (fun _ h => h.1) (fun _ h => h.2)).2 (fun x _ => initial x), ?_, ?_⟩
  · obtain ⟨x, _, ax⟩ := purchase k rise
    exact ⟨x, initial x, ax⟩
  · intro n
    exact reproduced_separation (fun i => L (k+i)) (fun i => A (k+i))
      (purchase k rise) (fun i => renew (k+i)) n

-- XXV, pp. 793–794. Transporting even the whole stock and the same
-- people does not secure dependence at the destination. Independent
-- access is an explicit limiting case of the colonial example.
def stockAndDependence {P : Type} (k : Nat) (L A : P → Prop) := 0 < k ∧ Available L A

theorem peel {P : Type} (stock : Nat) (L origin colony : P → Prop)
    (cargo : 0 < stock)
    (depart : Available L origin) (access : ∀ x, L x → colony x) :
    ∃ x, L x ∧ ¬ origin x ∧ colony x ∧
      stockAndDependence stock L origin ∧ ¬ stockAndDependence stock L colony := by
  have absent := (double_freedom L colony (fun x => L x ∧ ¬ colony x)
    (Available L colony) id (fun _ h => h.1) (fun _ h => h.2)).2 access
  obtain ⟨x, hx, nx⟩ := depart
  exact ⟨x, hx, nx, access x hx, ⟨cargo, x, hx, nx⟩, fun h => absent h.2⟩

-- 1859 Preface. Material conditions must be ready by the transition.
-- A latest prerequisite gives a lower bound. No fixed upper bound follows.
def Ready {I : Type} (date : I → Nat) (t : Nat) := ∀ i, date i ≤ t

theorem material_bound {I : Type} (date : I → Nat) (change : Nat → Prop)
    (requiresReady : ∀ t, change t → Ready date t)
    (i : I) (t : Nat) (early : t < date i) : ¬ change t := by
  exact fun h => Nat.not_le_of_gt early (requiresReady t h i)

theorem no_deadline (lag : Nat) :
    ∃ date : Unit → Nat, ∃ change : Nat → Prop, Ready date 0 ∧
      (∀ t, change t → Ready date t) ∧ (∃ t, change t) ∧
      (∀ t, t ≤ lag → ¬ change t) := by
  exact ⟨fun _ => 0, fun t => t = lag + 1, fun _ => Nat.le_refl 0,
    fun _ _ _ => Nat.zero_le _, ⟨_, rfl⟩, fun t h => by omega⟩

-- X, pp. 334–338. An exceptional producer and the social average.
-- Only the labour newly added to each piece is halved. The transferred
-- value c per piece is unchanged, so the whole unit value falls by less.
theorem doubled_output {q c u v : Nat} (batch : 0 < q) (inputs : 0 < c)
    (labour : q * u = (q * 2) * v) (added : 0 < v) :
    u = 2 * v ∧ c + v < c + u ∧ c + u < 2 * (c + v) := by
  obtain ⟨h, _⟩ := handloom batch labour added
  omega

-- a is an ordinary day. For x, r measures the monetary expression of
-- exceptional labour per time unit at the stipulated sale price. The
-- equality for the sale explicitly assumes the whole batch is sold.
theorem extra_margin (a x : Day) {q i p : Nat} (batch : 0 < q)
    (same : hours x = hours a)
    (individual : q * i = x.c + a.r * hours x) (sale : q * p = product x)
    (pay : wage x = wage a) (e : Nat) :
    surplus x = surplus a + q * e ↔ p = i + e := by
  rw [same] at individual
  have base := product_split a
  rw [product_split] at sale
  unfold product advance at *
  have eq : q * (i + e) = q * i + q * e := Nat.mul_add _ _ _
  constructor
  · intro h
    exact Nat.eq_of_mul_eq_mul_left batch (by omega)
  · intro h
    rw [h] at sale
    omega

-- A shorter time to replace an unchanged daily wage is possible here
-- because the money expression per hour changes.
theorem exceptional_labour (a x : Day) (same : hours x = hours a)
    (pay : wage x = wage a) (gain : surplus a < surplus x) :
    a.r < x.r ∧ x.n < a.n := by
  have ha := product_split a
  have hx := product_split x
  unfold product advance at ha hx
  rw [same] at hx
  have raised : a.r < x.r := Nat.lt_of_mul_lt_mul_right
    (show a.r * hours a < x.r * hours a by omega)
  have strict := Nat.mul_lt_mul_of_pos_right raised x.needPos
  unfold wage at pay
  rw [pay] at strict
  exact ⟨raised, Nat.lt_of_mul_lt_mul_left strict⟩

-- Pence and half-hours throughout the numerical comparison. The old
-- unit value is 6 + 6. Doubling output gives 6 + 3 before the sale.
theorem ten_pence (a x : Day) {v : Nat} (added : 24 * v = 12 * 6)
    (ordinary : a.r = 3) (day : hours a = 24)
    (daily : wage a = 60) (same : hours x = hours a) (pay : wage x = wage a)
    (inputs : x.c = 24 * 6) (sale : 24 * 10 = product x) :
    6 + v < 10 ∧ 10 < 6 + 6 ∧ surplus x = surplus a + 24 ∧
    a.r < x.r ∧ x.n < a.n ∧ x.n = 15 ∧ x.s = 9 := by
  have unit := doubled_output (q := 12) (c := 6) (u := 6) (v := v)
    (by decide) (by decide) added.symm (by omega)
  clear added
  have individual : 24 * 9 = x.c + a.r * hours x := by rw [inputs, ordinary, same, day]
  have margin := (extra_margin a x (by decide) same individual sale pay 1).mpr rfl
  obtain ⟨raised, earlier⟩ := exceptional_labour a x same pay (by omega)
  have rate : x.r = 4 := by
    unfold product at sale
    rw [same, day] at sale
    omega
  unfold wage at pay
  rw [rate] at pay
  unfold wage at daily
  unfold hours at same day
  omega

-- Once the technique is general and goods sell at the new social value,
-- both days again represent average labour. Compare m/v by cross products.
theorem general_rate (a b : Day) (normal : a.r = b.r) (same : hours a = hours b) :
    (surplus a * wage b < surplus b * wage a ↔ wage b < wage a) ∧
    (surplus a < surplus b ↔ wage b < wage a) := by
  have ha := product_split a
  have hb := product_split b
  unfold product advance at ha hb
  rw [normal, same] at ha
  have eq : surplus a + wage a = surplus b + wage b := by omega
  have pos := (time_ratio a).1
  have positive : 0 < surplus a + wage a := by omega
  have cross : (surplus a + wage a) * wage b < (surplus a + wage a) * wage a ↔
      surplus a * wage b < surplus b * wage a := by
    conv => lhs; rhs; lhs; rw [eq]
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm (wage b) (wage a)]
    omega
  exact ⟨cross.symm.trans ⟨Nat.lt_of_mul_lt_mul_left,
    fun h => Nat.mul_lt_mul_of_pos_left h positive⟩, by omega⟩

-- k counts units entering the customary basket directly or as inputs.
-- The remainder is fixed. Substitution and changes in real wages are excluded.
def Basket (a b : Day) (k u v : Nat) : Prop :=
  ∃ rest, wage a = rest + k * u ∧ wage b = rest + k * v

theorem basket_weight (a b : Day) (normal : a.r = b.r) (same : hours a = hours b)
    {k u v : Nat} (cost : Basket a b k u v) (cheaper : v < u) :
    (surplus a * wage b < surplus b * wage a ↔ 0 < k) ∧
    (b.n < a.n ↔ 0 < k) := by
  obtain ⟨rest, old, now⟩ := cost
  have drop : wage b < wage a ↔ 0 < k := by
    rw [old, now]
    constructor
    · intro h
      cases k with
      | zero => simp at h
      | succ n => exact Nat.succ_pos n
    · intro h
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left cheaper h) _
  obtain ⟨rate, amount⟩ := general_rate a b normal same
  exact ⟨rate.trans drop, (relative_route a b normal same).symm.trans (amount.trans drop)⟩

-- A matched pair of possible outcomes. Both share the same innovation
-- and its initial sale. Only the composition of subsistence differs.
theorem same_innovation :
    ∃ a x b d : Day, hours a = 24 ∧ hours x = hours a ∧ wage a = 60 ∧
    wage x = wage a ∧ product x = 24 * 10 ∧ surplus x = surplus a + 24 ∧
    hours b = hours a ∧ hours d = hours a ∧ b.r = a.r ∧ d.r = a.r ∧
    product b = 24 * 9 ∧ product d = 24 * 9 ∧
    Basket a b 0 12 9 ∧ Basket a d 1 12 9 ∧
    surplus b = surplus a ∧ wage b = wage a ∧
    surplus a * wage d < surplus d * wage a := by
  let a : Day := ⟨72, 3, 20, 4, by decide, by decide⟩
  let x : Day := ⟨144, 4, 15, 9, by decide, by decide⟩
  let b : Day := ⟨144, 3, 20, 4, by decide, by decide⟩
  let d : Day := ⟨144, 3, 19, 5, by decide, by decide⟩
  have eq : wage x = wage a := by simp [wage, a, x]
  have sold : 24 * 10 = product x := by simp [product, hours, x]
  have first := ten_pence a x (v := 3) rfl rfl rfl rfl rfl eq rfl sold
  have out : Basket a b 0 12 9 := ⟨60, rfl, rfl⟩
  have inside : Basket a d 1 12 9 := ⟨48, rfl, rfl⟩
  have rate := (basket_weight a d rfl rfl inside (by decide)).1.mpr (by decide)
  exact ⟨a, x, b, d, rfl, rfl, rfl, eq, sold.symm, first.2.2.1, rfl, rfl, rfl, rfl,
    by simp [b, product, hours], by simp [d, product, hours], out, inside, rfl, rfl, rate⟩

end Roundtrip.Marx
