namespace Read.Marx

/-- Rheinische Zeitung, October 1842. Detached wood includes wood
    gathered from the ground and stock already felled by its owner. -/
inductive Timber where | growing | cut | fallen

def detached : Timber → Bool
  | .growing => false
  | _ => true

def takesProperty : Timber → Prop
  | .growing => True
  | .cut => True
  | .fallen => False

theorem timber :
    ¬ ∃ rule : Bool → Prop, ∀ x, rule (detached x) ↔ takesProperty x := by
  rintro ⟨f,h⟩
  exact (h .fallen).mp ((h .cut).mpr trivial)

/-- Brumaire VII. The same interests need not result in a national
    political link. Each link in the stipulated chain is local. -/
inductive Chain {X : Type} (link : X → X → Prop) (x : X) : X → Prop where
  | self : Chain link x x
  | more {y z} : Chain link x y → link y z → Chain link x z

theorem plots {X V : Type} (v : X → V) (link : X → X → Prop)
    (localOnly : ∀ x y, link x y → v x = v y) (x y : X) (apart : v x ≠ v y) :
    ¬ Chain link x y ∧
    ∃ interest : X → Nat, (∀ i j, interest i = interest j) ∧ ¬ Chain link x y := by
  have stays : ∀ b, Chain link x b → v x = v b := by
    intro b h
    induction h with
    | self => rfl
    | more _h step ih => exact ih.trans (localOnly _ _ step)
  have no := fun h => apart (stays y h)
  exact ⟨no,fun _ => 0,fun _ _ => rfl,no⟩

/-- Capital I, ch. 13. Work embodied in the machine, necessary labour
    and surplus labour are expressed on one scale for the same batch. -/
theorem machine (paid unpaid tool : Nat) :
    (tool < paid + unpaid ∧ ¬ tool < paid ↔ paid ≤ tool ∧ tool < paid + unpaid) ∧
    ((∃ c, c < paid + unpaid ∧ ¬ c < paid) ↔ 0 < unpaid) ∧
    (0 < unpaid → paid < paid + unpaid ∧ ¬ paid < paid) := by
  constructor
  · omega
  constructor
  · constructor
    · rintro ⟨c,h,k⟩
      omega
    · intro h
      exact ⟨paid, by omega, by omega⟩
  · omega

/-- Capital II, ch. 20. No accumulation, all surplus consumed.
    Quantities are in value units. No hoarding or change of prices. -/
def bothMarkets (c v m d w n : Nat) :=
  c + v + m = c + d ∧ d + w + n = (v + m) + (w + n)

theorem exchange (c v m d w n : Nat) :
    (bothMarkets c v m d w n ↔ v + m = d) ∧
    (c+v+m)+(d+w+n) = (c+d)+((v+m)+(w+n)) ∧
    bothMarkets 4000 1000 1000 2000 500 500 ∧
    ¬ bothMarkets 4000 1000 1000 1900 600 500 := by
  unfold bothMarkets
  omega

/-- Capital III, ch. 9, MEW 25, 166. Each advance is 100.
    Each input line records (used constant capital, wages).
    Surplus equals wages in this table. -/
def inputs : List (Nat × Nat) := [(50,20),(51,30),(51,40),(40,15),(10,5)]
def cost (p : Nat × Nat) := p.1 + p.2
def value (p : Nat × Nat) := cost p + p.2
def price (p : Nat × Nat) := cost p + 22
def total (l : List Nat) := l.foldl Nat.add 0

theorem capitals :
    inputs.map cost = [70,81,91,55,15] ∧
    inputs.map value = [90,111,131,70,20] ∧
    inputs.map price = [92,103,113,77,37] ∧
    total (inputs.map Prod.snd) = 5*22 ∧
    total (inputs.map value) = 422 ∧ total (inputs.map price) = 422 ∧
    total [90,111,131,40,20] ≠ total (inputs.map price) := by
  decide

/-- With equal total profit and surplus, a change in the aggregate
    of input costs matters. This does not determine input prices. -/
theorem costs (old new surplus profit : Nat) (same : profit = surplus) :
    (new + profit = old + surplus ↔ new = old) ∧
    (new + profit < old + surplus ↔ new < old) := by
  omega

/-- Gotha I. A certificate with equal nominal value for two workers.
    Two vs three household members is our choice of example. -/
theorem claims (gross deductions : Nat) (left : deductions < gross) :
    ∃ net, net + deductions = gross ∧ 3 * net > 2 * net ∧
      ¬ ∃ per, 2 * per = net ∧ 3 * per = net := by
  refine ⟨gross - deductions,by omega,by omega,?_⟩
  rintro ⟨p,h,k⟩
  omega

/-- Letter to Zasulich, sent text. Restrict an assertion to the
    western transition and separate the stated conditions of renewal.
    Serving as a point of support is not asserted to occur. -/
theorem commune {R : Type} (west transition : R → Prop)
    (regional : ∀ r, west r → transition r) (v : R) (other : ¬ west v) :
    (∃ p q : R → Prop, (∀ r, west r → ((p r ↔ transition r) ∧ (q r ↔ transition r)))
                      ∧ p v ∧ ¬ q v) ∧
    (∀ supportsChange shielded conditions : Prop, (supportsChange → shielded ∧ conditions) →
      (¬ shielded ∨ ¬ conditions) → ¬ supportsChange) := by
  refine ⟨⟨fun _ => True,west,?_,trivial,other⟩,?_⟩
  · intro r h
    exact ⟨⟨fun _ => regional r h,fun _ => trivial⟩,
           ⟨regional r,fun _ => h⟩⟩
  · intro v p c h bad ok
    cases bad with
    | inl a => exact a (h ok).1
    | inr b => exact b (h ok).2

/-- Capital II. Same amount advanced on successive turns. The number
    of turns affects the annual numerator but not the original advance. -/
def yearly (s : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => yearly s k + s

theorem turns (s t : Nat) :
    yearly s t = t * s ∧ yearly 500 10 = 5000 ∧ 100 * yearly 500 10 = 1000 * 500 := by
  refine ⟨?_,by decide,by decide⟩
  induction t with
  | zero => simp [yearly]
  | succ k ih => rw [yearly, ih, Nat.succ_mul]

/-- Capital II. Scheme B. Of 500 retained in department I, let a be
    the part spent on machines and b the additional wage bill. -/
theorem growth (a b addII : Nat) (split : a + b = 500) :
    (6000 = 4000 + a + 1500 + addII ∧
     3000 = 1000 + b + 500 + (1500 - addII) ∧ addII ≤ 1500 ↔ addII = b) ∧
    (a = 400 → b = 100) := by
  omega

/-- Capital III. Keep the second rate positive and let the first be
    twice that rate. The same monetary units apply on both sides. -/
theorem rate (old new r : Nat) (pos : 0 < r) :
    (old * (2*r) = new * r ↔ new = 2*old) ∧
    (old * (2*r) < new * r ↔ 2 * old < new) := by
  rw [← Nat.mul_assoc, Nat.mul_comm old 2]
  exact ⟨⟨fun e => (Nat.eq_of_mul_eq_mul_right pos e).symm,fun e => by rw [e]⟩,
    Nat.mul_lt_mul_right pos⟩

/-- Capital III, ch. 38. Take the whole difference as rent and
    capitalize at five per cent. No intrinsic price of water is assumed. -/
theorem waterfall (steam : Nat) (flow : Nat) (rent capitalized : Nat)
    (claim : rent = steam - flow)
    (interest : 5 * capitalized = 100 * rent) :
    (steam = 100 → flow = 90 → rent = 10 ∧ capitalized = 200) ∧
    (capitalized = 0 ↔ steam ≤ flow) ∧
    (115 - 90 = 25 ∧ (115 - 90) - (115 - 100) = 10) := by
  omega

/-- Wage Labour and Capital. Compare ratios by cross multiplication.
    Equality of proportional growth is kept as a separate case. -/
theorem house (cottage palace : Nat) (large : 0 < cottage) (larger : cottage < palace) :
    cottage < 2*cottage ∧ (2*cottage)*palace < cottage*(3*palace) ∧
      (2*cottage)*palace = cottage*(2*palace) := by
  rw [Nat.mul_assoc, Nat.mul_left_comm cottage 3, Nat.mul_left_comm cottage 2]
  have : 0 < cottage * palace := Nat.mul_pos large (Nat.lt_trans large larger)
  omega

/-- Value, Price and Profit, first reply to Weston. -/
theorem eight :
    (2 : Nat) + 6 = 8 ∧ 6 + 2 = 8 ∧
      ¬ ∀ w p s r : Nat, w + p = 8 → s + r = 8 → w = s := by
  refine ⟨rfl,rfl,?_⟩
  intro h
  exact (by decide : (2:Nat) ≠ 6) (h 2 6 6 2 rfl rfl)

/-- Capital I, ch. 1. The same assignment of hours to tasks
    admits different rules for shares of a divisible private fund. -/
theorem shares (x y : Nat) (different : x ≠ y) :
    ∃ a b c d : Nat, a + b = 2*(x+y) ∧ c+d = a+b ∧
      a = 2*x ∧ b = 2*y ∧ c = d ∧ a ≠ c := by
  exact ⟨2*x,2*y,x+y,x+y,by omega⟩

/-- Capital I, ch. 3. Read a pair as seller and buyer in the same
    time slice. The seller need not buy in that slice. -/
def sells (a b : Bool) := a = true ∧ b = false
def buys (b a : Bool) := sells a b

theorem pause :
    (∀ a b, sells a b ↔ buys b a) ∧
      ∃ a b, sells a b ∧ ¬ ∃ c, buys a c := by
  refine ⟨fun _ _ => Iff.rfl,true,false,⟨rfl,rfl⟩,?_⟩
  rintro ⟨_,_,h⟩
  cases h

/-- Each purchase absorbs two pounds for its duration. -/
theorem currency (cash : Nat) :
    (4*2 ≤ cash ↔ 8 ≤ cash) ∧ (4*2 ≤ 4*cash ↔ 2 ≤ cash) ∧
    (2 ≤ cash ∧ cash < 8 → 4*2 ≤ 4*cash ∧ ¬4*2 ≤ cash) := by omega

/-- Three claims in a circle. Cancel an equal amount on all edges.
    Preserve each net account without using truncated signed differences. -/
theorem clear (ab bc ca k : Nat) (a : k ≤ ab) (b : k ≤ bc) (c : k ≤ ca) :
    (ab-k)+ca = ab+(ca-k) ∧ (bc-k)+ab = bc+(ab-k) ∧
    (ca-k)+bc = ca+(bc-k) ∧
    (ab-k + (bc-k) + (ca-k) = 0 ↔ ab = k ∧ bc = k ∧ ca = k) := by
  omega

/-- Capital I, ch. 5. One batch takes six hours, the purchase
    covers the day. Signed differences avoid manufacturing a profit at zero. -/
theorem yarn (batches : Int) :
    15*batches - (12*batches + 3) = 3*(batches-1) ∧
    (15*batches > 12*batches + 3 ↔ 1 < batches) ∧
    15*1 = 12*1+3 ∧ 15*2 = 12*2+3+3 := by omega

/-- Capital I, ch. 7. At 30 shillings for twenty pounds of yarn,
    how many pounds represent the new value, six shillings? -/
theorem remaining (n : Nat) :
    (30*n = 6*20 ↔ n = 4) ∧ (10*n = 2*20 ↔ n = 4) ∧
    10*16 = 8*20 ∧ 10*4 ≠ 8*20 := by omega

/-- Quarter-hours. Keep necessary labour at 23 units. -/
theorem senior (q : Nat) (active : 23 ≤ q) :
    (q - 23 = 0 ↔ q = 23) ∧ (46-23 = 23) ∧
    (52-23)*100 = 126*23 + 2 ∧ (42-23)*100 = 82*23 + 14 ∧
    52-23 < 2*(46-23) ∧ 0 < 42-23 := by omega

/-- Daily wage: thirty-six pence, hourly quotes in fifths of a penny. -/
theorem hourly (a b c : Nat) :
    (10*a = 5*36 ∧ 12*b = 5*36 ∧ 15*c = 5*36 ↔ a = 18 ∧ b = 15 ∧ c = 12) ∧
    12 < 15 ∧ 15 < 18 := by omega

/-- Time wages. Keep the hourly quote in pence fixed. -/
theorem partDay (h : Nat) :
    (3*h < 36 ↔ h < 12) ∧ 3*6 = 18 ∧ 3*8 = 24 ∧ 3*6 ≠ 24 := by omega

/-- Piece wages. Quotes in quarter pence. -/
theorem piece (q : Nat) :
    (24*6 = 48*q ↔ q = 3) ∧ 24*6 = 4*36 ∧ 48*6 = 4*72 := by omega

/-- Four workers. Higher family receipts can go with a lower
    payment per working day supplied. Equal-sized days are assumed. -/
theorem family (old : Nat) (pos : 0 < old) :
    ∃ bill, old < bill ∧ bill < 4*old := by
  exact ⟨old*2,by omega⟩

/-- Two existing capitals can become one without a net addition. -/
theorem combine (a b : Nat) (x : 0 < a) (y : 0 < b) :
    ∃ c, a < c ∧ b < c ∧ c = a + b := ⟨a+b,by omega⟩

/-- Change from 1:1 to 7:1 in the composition of capital. -/
theorem seventh (a b : Nat) (old : 0 < a) (later : 0 < b) :
    (a < b ↔ 4*(a+a) < 7*b+b) ∧ 8*b = 7*b+b ∧ 5*b ≠ 7*b+b ∧
    (∃ c : Nat, 0 < c ∧ a+a < 7*c+c ∧ ¬a < c) := by
  refine ⟨by omega,by omega,by omega,a,by omega⟩

/-- Capital II, ch. 6. Warehouse and transport examples supply
    different witnesses, without claims about every transfer of title. -/
theorem transport {T : Type} (moved sold : T → Prop)
    (store : ∃ x, sold x ∧ ¬moved x) (route : ∃ x, moved x ∧ ¬sold x) :
    ¬ (∀ x, sold x → moved x) ∧ ¬ (∀ x, moved x → sold x) := by
  obtain ⟨p,s,m⟩ := store
  obtain ⟨q,r,u⟩ := route
  exact ⟨fun h => m (h p s),fun h => u (h q r)⟩

/-- Capital II, ch. 8. Uniform yearly transfer of equal initial values. -/
theorem wear (v a b : Nat) (five : 5*a = v) (ten : 10*b = v) :
    a = 2*b ∧ ∀ t : Nat, t ≤ 5 → t*a = 2*(t*b) := by
  have h : a = 2*b := by omega
  exact ⟨h,fun t _ => by rw [h, Nat.mul_left_comm t 2]⟩

/-- Nine weeks of production, three for circulation, constant weekly
    outlay and no intermediate returns, fixed capital left out. -/
theorem revolving (perWeek extra : Nat) :
    (12*perWeek ≤ 900 ↔ perWeek ≤ 75) ∧
    (12*100 ≤ 900+extra ↔ 300 ≤ extra) ∧
    (9*100 = 900 ∧ 3*75 = 900-9*75) := by omega

/-- Capital III, ch. 29. Interest rates measured in half-percentage points. -/
theorem paper (p : Nat) :
    (10*p = 200*10 ↔ p = 200) ∧ (5*p = 200*5 ↔ p = 200) ∧
    (10*p = 200*5 ↔ p = 100) := by omega

/-- An editorial variation on the five cost entries at MEW 25, 166.
    Move one unit from line two to line one and retain 22 profit per line.
    Nothing here specifies the prices at which inputs can actually be bought. -/
theorem offsets :
    let revised := [71,80,91,55,15]
    revised ≠ inputs.map cost ∧ total revised = total (inputs.map cost) ∧
    revised.map (· + 22) = [93,102,113,77,37] ∧
    total (revised.map (· + 22)) = total (inputs.map value) ∧
    total ([71,81,91,55,15].map (· + 22)) = 423 := by
  decide

end Read.Marx

namespace Scope.Marx
open Read.Marx

/-- 将初版第四项四十作为从构成数据算出的结果保留下来。 -/
theorem altered_capitals : ¬ (
    inputs.map cost = [70,81,91,55,15] ∧ inputs.map value = [90,111,131,40,20] ∧ inputs.map price = [92,103,113,77,37] ∧ total (inputs.map Prod.snd) = 5 * 22 ∧ total (inputs.map value) = 422 ∧ total (inputs.map price) = 422 ∧ total [90,111,131,40,20] ≠ total (inputs.map price)) := by
  intro h
  exact (by decide : ([90,111,131,70,20] : List Nat) ≠ [90,111,131,40,20])
    (capitals.2.1.symm.trans h.2.1)

/-- 容许扣除以后不剩分配额，仍断定按人口平均的两家份额严格不同。 -/
theorem altered_claims : ¬ (
    ∀ g d : Nat, d ≤ g → ∃ n, n + d = g ∧ 3 * n > 2 * n ∧ ¬ ∃ r, 2 * r = n ∧ 3 * r = n) := by
  intro h
  obtain ⟨n,s,g,_⟩ := h 1 1 (Nat.le_refl _)
  omega

end Scope.Marx
