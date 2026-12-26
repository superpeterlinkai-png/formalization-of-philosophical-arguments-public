import PhilosophyLean.FregeRussellBooks

/- 《算术基本规律》卷二 §§162–245。用二元谓词表示关系的外延。
逐项重写 X、Ψ、Ω、AA、AB。另查 §217 用到的 (526)。
其余名字和证明均为今译。原式、页码及取舍见 Magnitudes.md。 -/
namespace Recheck.Magnitudes

universe u
abbrev Rel (A : Type u) := A → A → Prop
abbrev Family (A : Type u) := Rel A → Prop
variable {A : Type u} {P : Family A} {a b c d : Rel A}

def seq (a b : Rel A) : Rel A := fun x z => ∃ y, a x y ∧ b y z
def rev (a : Rel A) : Rel A := fun y x => a x y
local infixr:72 " ⋄ " => seq
local postfix:max "⁻" => rev
def first (a : Rel A) (x : A) := ∃ y, a x y
def single (a : Rel A) := ∀ {x y z}, a x y → a x z → y = z
def domain (P : Family A) (a : Rel A) :=
  ∃ p, P p ∧ (a = p ∨ a = p⁻ ∨ a = p ⋄ p⁻)
def smaller (P : Family A) (a b : Rel A) := P (b ⋄ a⁻)

-- Ψ 的第七行先留空。关系的类型已由 Rel 给出。
structure MinusOne (P : Family A) : Prop where
  maps : ∀ {a}, P a → single a ∧ single a⁻
  away : ∀ {a}, P a → ¬ P (a ⋄ a⁻)
  closed : ∀ {a b}, P a → P b → P (a ⋄ b)
  compare : ∀ {a b}, P a → P b → domain P (a ⋄ b⁻)
  field : ∀ {a b}, P a → P b → ∀ x, first a x ↔ first b⁻ x

def other (P : Family A) := ∀ {a b}, P a → P b → domain P (a⁻ ⋄ b)
def positival (P : Family A) := MinusOne P ∧ other P

-- §193。Γ 对 Φ 的界不要求 Φ 向下封闭，也不规定界在不在 Φ 里。
def initial (P Φ : Family A) (a : Rel A) :=
  ∀ x, P x → smaller P x a → Φ x
def edge (P Φ : Family A) (a : Rel A) :=
  P a ∧ initial P Φ a ∧
    ∀ y, P y → smaller P a y → ∃ x, P x ∧ smaller P x y ∧ ¬ Φ x
def grenze (P Φ : Family A) (a : Rel A) := positival P ∧ edge P Φ a
def steps (P : Family A) :=
  ∀ a, P a → ∃ b, P b ∧ smaller P b a
def boundaries (P : Family A) :=
  ∀ Φ, (∃ a, P a ∧ initial P Φ a) → (∃ b, P b ∧ ¬ Φ b) → ∃ d, edge P Φ d
def positive (P : Family A) := positival P ∧ steps P ∧ boundaries P

theorem assoc (a b c : Rel A) : (a ⋄ b) ⋄ c = a ⋄ b ⋄ c := by
  funext x y
  apply propext
  constructor
  · rintro ⟨z,⟨t,h,k⟩,l⟩; exact ⟨t,h,z,k,l⟩
  · rintro ⟨t,h,z,k,l⟩; exact ⟨z,⟨t,h,k⟩,l⟩

theorem turn (a b : Rel A) : (a ⋄ b)⁻ = b⁻ ⋄ a⁻ := by
  funext x y
  exact propext ⟨fun ⟨z,h,k⟩ => ⟨z,k,h⟩,fun ⟨z,h,k⟩ => ⟨z,k,h⟩⟩

theorem twice (a : Rel A) : a⁻⁻ = a := rfl

theorem diag (h : single a⁻) (x y : A) : (a ⋄ a⁻) x y ↔ x = y ∧ first a x := by
  constructor
  · rintro ⟨z,f,g⟩; exact ⟨h f g,z,f⟩
  · rintro ⟨rfl,z,f⟩; exact ⟨z,f,f⟩

namespace MinusOne
variable (m : MinusOne P)
theorem same (ha : P a) (hb : P b) : a ⋄ a⁻ = b⁻ ⋄ b := by
  funext x y
  exact propext ((diag (m.maps ha).2 x y).trans
    ((and_congr_right fun _ => m.field ha hb x).trans (diag (a:=b⁻) (m.maps hb).1 x y).symm))

theorem zero (ha : P a) (hb : P b) : a ⋄ a⁻ = b ⋄ b⁻ :=
  (m.same ha hb).trans (m.same hb hb).symm

theorem unitL (ha : P a) (hb : P b) : (a ⋄ a⁻) ⋄ b = b := by
  rw [m.zero ha hb]
  funext x y
  apply propext
  constructor
  · rintro ⟨z,e,g⟩
    rw [((diag (m.maps hb).2 x z).mp e).1]; exact g
  · exact fun g => ⟨x,⟨y,g,g⟩,g⟩

theorem unitR (ha : P a) (hb : P b) : a ⋄ b ⋄ b⁻ = a := by
  rw [m.same hb ha, ← assoc]
  exact m.unitL ha ha

theorem cancelR (ha : P a) (hb : P b) (hc : P c) (e : a ⋄ c = b ⋄ c) : a = b := by
  have h := congrArg (fun x => x ⋄ c⁻) e
  simpa only [assoc,m.unitR ha hc,m.unitR hb hc] using h

theorem cancelL (ha : P a) (hb : P b) (hc : P c) (e : c ⋄ a = c ⋄ b) : a = b := by
  have h := congrArg (fun x => c⁻ ⋄ x) e
  simpa only [← assoc,← m.same hc hc,m.unitL hc ha,m.unitL hc hb] using h

theorem factor (ha : P a) (hb : P b) :
    smaller P a b ↔ ∃ r, P r ∧ b = r ⋄ a := by
  refine ⟨fun h => ⟨_,h,?_⟩,?_⟩
  · rw [assoc,← m.same ha ha,m.unitR hb ha]
  · rintro ⟨r,hr,rfl⟩
    unfold smaller
    rwa [assoc,m.unitR hr ha]

theorem up (ha : P a) (hb : P b) : smaller P a (b ⋄ a) :=
  (m.factor ha (m.closed hb ha)).mpr ⟨b,hb,rfl⟩

theorem irr (ha : P a) : ¬smaller P a a := m.away ha

theorem trans (ha : P a) (hb : P b) (hc : P c)
    (h : smaller P a b) (k : smaller P b c) : smaller P a c := by
  obtain ⟨x,hx,rfl⟩ := (m.factor ha hb).mp h
  obtain ⟨y,hy,rfl⟩ := (m.factor hb hc).mp k
  exact (m.factor ha hc).mpr ⟨y ⋄ x,m.closed hy hx,(assoc _ _ _).symm⟩

theorem asymm (ha : P a) (hb : P b) (h : smaller P a b) (k : smaller P b a) : False :=
  m.irr ha (m.trans ha hb ha h k)

theorem tri (ha : P a) (hb : P b) : smaller P a b ∨ a = b ∨ smaller P b a := by
  obtain ⟨p,hp,e|e|e⟩ := m.compare hb ha
  · left; unfold smaller; rwa [e]
  · right; right
    have r := congrArg rev e
    rw [turn,twice,twice] at r
    unfold smaller
    rwa [r]
  · have h := congrArg (fun x => x ⋄ a) e
    dsimp only at h
    rw [assoc,← m.same ha ha,m.unitR hb ha,m.unitL hp ha] at h
    exact .inr (.inl h.symm)

theorem right (_ha : P a) (hb : P b) (hc : P c) :
    smaller P (a ⋄ c) (b ⋄ c) ↔ smaller P a b := by
  unfold smaller
  rw [turn,← assoc,assoc b c c⁻,m.unitR hb hc]

end MinusOne

-- §195 的唯一性不需要预设 Φ 是一个下段。
theorem edgeUnique (m : MinusOne P) {Φ : Family A} (h : edge P Φ a) (k : edge P Φ b) :
    a = b := by
  rcases m.tri h.1 k.1 with t|t|t
  · obtain ⟨x,hx,s,n⟩ := h.2.2 b k.1 t
    exact (n (k.2.1 _ hx s)).elim
  · exact t
  · obtain ⟨x,hx,s,n⟩ := k.2.2 a h.1 t
    exact (n (h.2.1 _ hx s)).elim

-- n 从零起，第 n 项是 n+1 倍。
def mul (a : Rel A) : Nat → Rel A
  | 0 => a
  | n+1 => mul a n ⋄ a

theorem oneMore (a : Rel A) (n : Nat) : mul a (n+1) = a ⋄ mul a n := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (fun x => x ⋄ a) ih).trans (assoc _ _ _)

theorem combine (a : Rel A) (n k : Nat) : mul a n ⋄ mul a k = mul a (n+k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => exact (assoc _ _ _).symm.trans (congrArg (fun x => x ⋄ a) ih)

theorem exchange (a : Rel A) (n k : Nat) : mul a n ⋄ mul a k = mul a k ⋄ mul a n := by
  rw [combine,combine,Nat.add_comm n k]

def reached (P : Family A) (p x : Rel A) := ∃ n, smaller P x (mul p n)
def arch (P : Family A) := ∀ {p}, P p → ∀ x, P x → reached P p x

namespace MinusOne
variable (m : MinusOne P)
theorem many (m : MinusOne P) (ha : P a) (n : Nat) : P (mul a n) := by
  induction n with
  | zero => exact ha
  | succ n ih => exact m.closed ih ha

theorem advances (ha : P a) (n : Nat) : smaller P (mul a n) (mul a (n+1)) := by
  rw [oneMore]
  exact m.up (m.many ha n) ha

-- §§199–214。若有界，取能被正倍数超过的那段的界 w。
-- w 后继的估计只用同在右侧合成保序，尚不能任意换边。
theorem archimedean (m : MinusOne P) (B : boundaries P) : arch P := by
  intro p hp x hx
  apply Classical.byContradiction
  intro missed
  obtain ⟨w,hw,below,above⟩ := B (reached P p)
    ⟨p,hp,fun _ _ h => ⟨0,h⟩⟩ ⟨x,hx,missed⟩
  have stop : ¬ reached P p w := by
    rintro ⟨n,h⟩
    obtain ⟨z,_,k,bad⟩ := above _ (m.many hp n) h
    exact bad ⟨n,k⟩
  have start : smaller P p w := by
    rcases m.tri hp hw with t|t|t
    · exact t
    · exact (stop ⟨1,t ▸ m.advances hp 0⟩).elim
    · exact (stop ⟨0,t⟩).elim
  obtain ⟨d,hd,rfl⟩ := (m.factor hp hw).mp start
  have no : ¬smaller P d (d ⋄ p) := by
    intro t
    obtain ⟨n,k⟩ := below _ hd t
    exact stop ⟨n+1,(m.right hd (m.many hp n) hp).mpr k⟩
  have past : ¬ smaller P ((d ⋄ p) ⋄ p) (d ⋄ p) := by
    intro t
    obtain ⟨n,k⟩ := below _ (m.closed hw hp) t
    exact stop ⟨n,(m.right hw (m.many hp n) hp).mp
      (m.trans (m.closed hw hp) (m.many hp n) (m.many hp (n+1)) k (m.advances hp n))⟩
  rcases m.tri hd hw with t|t|t
  · exact no t
  · have eq : p = p ⋄ p := m.cancelL hp (m.closed hp hp) hd
      ((congrArg (fun z => z ⋄ p) t).trans (assoc d p p))
    have s := m.up hp hp
    rw [← eq] at s
    exact m.irr hp s
  · exact past ((m.right hw hd hp).mpr t)

-- §215 的关键换边。若 a⋄b≤a，则 a⋄(nb)≤a，而每个 nb 又小于 a⋄(nb)。
theorem grow (m : MinusOne P) (A' : arch P) (ha : P a) (hb : P b) :
    smaller P a (a ⋄ b) := by
  apply Classical.byContradiction
  intro no
  have all (n : Nat) : ¬smaller P a (a ⋄ mul b n) := by
    induction n with
    | zero => exact no
    | succ n ih =>
      intro h
      rw [mul,← assoc] at h
      have k : smaller P (a ⋄ b) ((a ⋄ mul b n) ⋄ b) := by
        rcases m.tri ha (m.closed ha hb) with t|t|t
        · exact (no t).elim
        · exact t ▸ h
        · exact m.trans (m.closed ha hb) ha (m.closed (m.closed ha (m.many hb n)) hb) t h
      exact ih ((m.right ha (m.closed ha (m.many hb n)) hb).mp k)
  obtain ⟨n,h⟩ := A' hb a ha
  exact all n (m.trans ha (m.many hb n) (m.closed ha (m.many hb n)) h (m.up (m.many hb n) ha))

theorem left (A' : arch P) (ha : P a) (hb : P b) (hc : P c) (h : smaller P a b) :
    smaller P (c ⋄ a) (c ⋄ b) := by
  obtain ⟨r,hr,rfl⟩ := (m.factor ha hb).mp h
  rw [← assoc]
  exact (m.right hc (m.closed hc hr) ha).mpr (m.grow A' hc hr)

end MinusOne

namespace MinusOne
variable (m : MinusOne P)
theorem both (A' : arch P) (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (l : smaller P a b) (r : smaller P c d) : smaller P (a ⋄ c) (b ⋄ d) :=
  m.trans (m.closed ha hc) (m.closed hb hc) (m.closed hb hd)
    ((m.right ha hb hc).mpr l) (m.left A' hc hd hb r)

theorem cap (A' : arch P) (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (l : ¬ smaller P b a) (r : ¬ smaller P d c) : ¬ smaller P (b ⋄ d) (a ⋄ c) := by
  have s : ¬ smaller P (b ⋄ d) (b ⋄ c) := by
    rcases m.tri hd hc with t|t|t
    · exact (r t).elim
    · rw [t]; exact m.irr (m.closed hb hc)
    · exact m.asymm (m.closed hb hc) (m.closed hb hd) (m.left A' hc hd hb t)
  intro h
  rcases m.tri hb ha with t|t|t
  · exact l t
  · rw [t] at s h; exact s h
  · exact s (m.trans (m.closed hb hd) (m.closed ha hc) (m.closed hb hc) h
      ((m.right ha hb hc).mpr t))

theorem common (N : steps P) (ha : P a) (hb : P b) :
    ∃ r, P r ∧ smaller P r a ∧ smaller P r b := by
  rcases m.tri ha hb with t|t|t
  · obtain ⟨r,hr,h⟩ := N _ ha
    exact ⟨r,hr,h,m.trans hr ha hb h t⟩
  · obtain ⟨r,hr,h⟩ := N _ ha
    exact ⟨r,hr,h,t ▸ h⟩
  · obtain ⟨r,hr,h⟩ := N _ hb
    exact ⟨r,hr,m.trans hr hb ha h t,h⟩

-- §§231–235。先在 a 与它的一部分之间选尺度，再适应另两个量。
theorem fine (A' : arch P) (N : steps P) (ha : P a) (hb : P b) (hc : P c) :
    ∃ u, P u ∧ smaller P u b ∧ smaller P u c ∧ smaller P (u ⋄ u) a := by
  obtain ⟨r,hr,k⟩ := N _ ha
  obtain ⟨s,hs,rfl⟩ := (m.factor hr ha).mp k
  obtain ⟨v,hv,i,j⟩ := m.common N hr hs
  obtain ⟨w,hw,g,l⟩ := m.common N hb hc
  obtain ⟨u,hu,e,f⟩ := m.common N hv hw
  exact ⟨u,hu,m.trans hu hw hb f g,m.trans hu hw hc f l,
    m.both A' hu hs hu hr (m.trans hu hv hs e j) (m.trans hu hv hr e i)⟩

theorem bracket (m : MinusOne P) (A' : arch P) (ha : P a) (hb : P b)
    (l : smaller P b a) :
    ∃ n, smaller P (mul b n) a ∧ ¬smaller P (mul b (n+1)) a := by
  have find (n : Nat) (h : ¬smaller P (mul b n) a) :
      ∃ k, smaller P (mul b k) a ∧ ¬smaller P (mul b (k+1)) a := by
    induction n with
    | zero => exact (h l).elim
    | succ n ih =>
      by_cases d : smaller P (mul b n) a
      · exact ⟨n,d,h⟩
      · exact ih d
  obtain ⟨n,h⟩ := A' hb a ha
  exact find n (m.asymm ha (m.many hb n) h)

theorem width (p : Rel A) (n k : Nat) :
    mul p (n+1) ⋄ mul p (k+1) = (p ⋄ p) ⋄ mul p k ⋄ mul p n := by
  rw [oneMore,oneMore,assoc,← assoc (mul p n),show mul p n ⋄ p = p ⋄ mul p n from oneMore p n,
      assoc,exchange p n k,assoc]

-- §221。上下端只交换同一尺度的倍数。
theorem squeeze (A' : arch P) (N : steps P) (ha : P a) (hb : P b) :
    ¬ smaller P (a ⋄ b) (b ⋄ a) := by
  intro h
  obtain ⟨v,hv,gap⟩ := (m.factor (m.closed ha hb) (m.closed hb ha)).mp h
  obtain ⟨u,hu,ua,ub,tiny⟩ := m.fine A' N hv ha hb
  obtain ⟨n,ln,un⟩ := m.bracket A' ha hu ua
  obtain ⟨k,lk,uk⟩ := m.bracket A' hb hu ub
  have hi := m.cap A' hb (m.many hu (k+1)) ha (m.many hu (n+1)) uk un
  rw [gap,width] at hi
  exact hi (m.both A' (m.closed hu hu) hv (m.closed (m.many hu n) (m.many hu k))
    (m.closed ha hb) tiny (m.both A' (m.many hu n) ha (m.many hu k) hb ln lk))

theorem abelian (A' : arch P) (N : steps P) (ha : P a) (hb : P b) :
    a ⋄ b = b ⋄ a := by
  rcases m.tri (m.closed ha hb) (m.closed hb ha) with t|t|t
  · exact (m.squeeze A' N ha hb t).elim
  · exact t
  · exact (m.squeeze A' N hb ha t).elim

-- 已知正量交换后才移项。
theorem mixed (A' : arch P) (N : steps P) (ha : P a) (hb : P b) :
    a⁻ ⋄ b = b ⋄ a⁻ := by
  calc
    a⁻ ⋄ b = a⁻ ⋄ (b ⋄ a) ⋄ a⁻ := by rw [assoc b,m.unitR hb ha]
    _ = a⁻ ⋄ (a ⋄ b) ⋄ a⁻ := by rw [m.abelian A' N hb ha]
    _ = b ⋄ a⁻ := by rw [assoc a b,← assoc a⁻,← m.same ha ha,← assoc,m.unitL ha hb]

theorem restore (m : MinusOne P) (A' : arch P) (N : steps P) : other P := by
  intro p q hp hq
  rw [m.mixed A' N hp hq]
  exact m.compare hq hp

theorem oneSign (A' : arch P) (N : steps P) (ha : P a) (h : domain P b) :
    a ⋄ b = b ⋄ a := by
  obtain ⟨q,hq,rfl|rfl|rfl⟩ := h
  · exact m.abelian A' N ha hq
  · exact (m.mixed A' N hq ha).symm
  · rw [m.unitR ha hq,m.unitL hq ha]

theorem inverseSign (A' : arch P) (N : steps P) (hp : P b) (h : domain P a) :
    a ⋄ b⁻ = b⁻ ⋄ a := by
  have h' : domain P a⁻ := by
    obtain ⟨p,pp,rfl|rfl|rfl⟩ := h
    · exact ⟨_,pp,.inr (.inl rfl)⟩
    · exact ⟨_,pp,.inl rfl⟩
    · exact ⟨_,pp,.inr (.inr (turn _ _))⟩
  have t := congrArg rev (m.oneSign A' N hp h')
  rwa [turn,turn,twice] at t

-- (689)，直接在关系上。并未假设存在正量。
theorem full (A' : arch P) (N : steps P) (h : domain P a) (k : domain P b) :
    a ⋄ b = b ⋄ a := by
  obtain ⟨p,hp,rfl|rfl|rfl⟩ := k
  · exact (m.oneSign A' N hp h).symm
  · exact m.inverseSign A' N hp h
  · rw [← assoc,← m.oneSign A' N hp h,assoc,assoc p p⁻,m.inverseSign A' N hp h]
end MinusOne

theorem law689 (H : positive P) (h : domain P a) (k : domain P b) :
    a ⋄ b = b ⋄ a := H.1.1.full (H.1.1.archimedean H.2.2) H.2.1 h k

theorem seventh (P : Family A) :
    positive P ↔ MinusOne P ∧ steps P ∧ boundaries P :=
  ⟨fun h => ⟨h.1.1,h.2⟩,fun ⟨m,n,B⟩ => ⟨⟨m,m.restore (m.archimedean B) n⟩,n,B⟩⟩

/- §217 的另一种问题。在只有 Ψ 其余条件时，第七行能省吗？
取双向整数序列；先移动，再在非负处逐项加整数。 -/
namespace Shift
abbrev Line := Int → Int
def blank : Line := fun _ => 0
def hit (j : Int) : Line := fun i => if i = j then 1 else 0
def supported (f : Line) := ∀ i, i < 0 → f i = 0
def lead (f : Line) := ∃ j, 0 < f j ∧ ∀ i, i < j → f i = 0
def neg (f : Line) : Line := fun i => -f i
def G (n : Int) (f : Line) : Rel Line := fun x y => ∀ i, x i = f i + y (i-n)
def good : Family Line := fun a =>
  ∃ n f, 0 ≤ n ∧ supported f ∧ (0 < n ∨ lead f) ∧ a = G n f

variable {f g : Line} {n k : Int}
theorem firstDiff (u : supported f) : f = blank ∨ lead f ∨ lead (neg f) := by
  by_cases h : ∃ n : Nat, f n ≠ 0
  · have e : ∃ j : Nat, f j ≠ 0 ∧ ∀ i : Nat, i < j → f i = 0 := by
      obtain ⟨j,hj⟩ := h
      induction j using Nat.strongInductionOn with
      | ind j ih =>
        by_cases k : ∃ i : Nat, i < j ∧ f i ≠ 0
        · obtain ⟨i,t,w⟩ := k
          exact ih i t w
        · exact ⟨j,hj,fun i t => Classical.byContradiction fun w => k ⟨i,t,w⟩⟩
    obtain ⟨j,hj,z⟩ := e
    have before (i : Int) (hi : i < j) : f i = 0 := by
      by_cases h : i < 0
      · exact u i h
      · have t := Int.toNat_of_nonneg (show 0 ≤ i by omega)
        exact (congrArg f t.symm).trans (z _ (by omega))
    right
    by_cases p : 0 < f j
    · exact .inl ⟨j,p,before⟩
    · right
      exact ⟨j,by unfold neg; omega, fun i t => by simp [neg,before i t]⟩
  · left; funext i
    by_cases k : i < 0
    · exact u i k
    · exact Classical.byContradiction (fun w => h ⟨i.toNat,by
        rw [Int.toNat_of_nonneg (show 0 ≤ i by omega)]; exact w⟩)

theorem addLead (h : lead f) (k : lead g) : lead (fun i => f i + g i) := by
  obtain ⟨a,pa,la⟩ := h
  obtain ⟨b,pb,lb⟩ := k
  by_cases p : a ≤ b
  · refine ⟨a,?_,fun i t => by simp [la i t,lb i (by omega)]⟩
    dsimp only
    by_cases q : a = b
    · subst b; omega
    · have := lb a (by omega); omega
  · exact ⟨b,by dsimp only; have := la b (by omega); omega,
      fun i t => by simp [lb i t,la i (by omega)]⟩

theorem prod (n k : Int) (f g : Line) :
    G n f ⋄ G k g = G (n+k) (fun i => f i + g (i-n)) := by
  funext x z
  apply propext
  constructor
  · rintro ⟨y,h,j⟩ i
    rw [h,j,show i - n - k = i - (n+k) by omega]; dsimp only; omega
  · intro h
    refine ⟨fun i => g i + z (i-k),?_,fun i => rfl⟩
    intro i
    rw [h]; dsimp only; rw [show i - n - k = i - (n+k) by omega]; omega

theorem back (n : Int) (f : Line) : (G n f)⁻ = G (-n) (fun i => -f (i+n)) := by
  funext x y
  apply propext
  constructor
  · intro h i
    have t := h (i+n)
    rw [show i+n-n=i by omega] at t
    rw [show i- -n=i+n by omega]; dsimp only; omega
  · intro h i
    have t := h (i-n)
    dsimp only at t
    rw [show i-n- -n=i by omega,show i-n+n=i by omega] at t; omega

theorem diff (n k : Int) (f g : Line) :
    G n f ⋄ (G k g)⁻ = G (n-k) (fun i => f i - g (i-(n-k))) := by
  rw [back,prod,show n+ -k=n-k by omega]
  have e : (fun i => f i + -g (i-n+k)) = fun i => f i - g (i-(n-k)) := by
    funext i; rw [show i-n+k=i-(n-k) by omega]; omega
  rw [e]

theorem ident (n : Int) (f : Line) : G n f ⋄ (G n f)⁻ = G 0 blank := by
  rw [diff]
  simp [blank]; rfl

theorem away : ¬good (G 0 blank) := by
  rintro ⟨n,f,_,_,h,e⟩
  have z := (show G n f blank blank by rw [← e]; intro i; rfl)
  have eq : f = blank := by
    funext i
    have t := z i
    simp [blank] at t; exact t.symm
  subst f
  rcases h with p|⟨i,v,_⟩
  · have x : G n blank (hit 0) (hit 0) := by rw [← e]; intro i; simp [blank]
    have t := x 0
    simp [blank,hit,show (0:Int)-n ≠ 0 by omega,show -n ≠ 0 by omega] at t
  · exact (Int.lt_irrefl _ v)

theorem unit : good (G 1 blank) := ⟨1,blank,by decide,fun _ _ => rfl,.inl (by decide),rfl⟩

theorem inside (h : supported f) (d : 0 ≤ n) : domain good (G n f) := by
  by_cases p : 0 < n
  · exact ⟨_,⟨n,f,d,h,.inl p,rfl⟩,.inl rfl⟩
  have t : n = 0 := by omega
  subst n
  rcases firstDiff h with u|u|u
  · subst f; exact ⟨_,unit,.inr (.inr (ident _ _).symm)⟩
  · exact ⟨_,⟨0,f,d,h,.inr u,rfl⟩,.inl rfl⟩
  · refine ⟨G 0 (neg f),⟨0,neg f,d,fun i t => by simp [neg,h i t],.inr u,rfl⟩,.inr (.inl ?_)⟩
    rw [back]; simp [neg]

theorem direct (n k : Int) (h : supported f) (j : supported g) (l : k ≤ n) :
    domain good (G n f ⋄ (G k g)⁻) := by
  rw [diff]
  exact inside (fun i t => by simp [h i t,j _ (show i-(n-k)<0 by omega)]) (by omega)

theorem bothSides {a : Rel Line} (h : domain good a) : domain good a⁻ := by
  obtain ⟨p,pp,rfl|rfl|rfl⟩ := h
  · exact ⟨_,pp,.inr (.inl rfl)⟩
  · exact ⟨_,pp,.inl rfl⟩
  · exact ⟨_,pp,.inr (.inr (turn _ _))⟩

theorem rest : MinusOne good where
  maps := by
    rintro _ ⟨n,f,_,_,_,rfl⟩
    constructor
    · intro x y z h k
      funext i
      have t := (h (i+n)).symm.trans (k (i+n))
      rw [show i+n-n=i by omega] at t
      exact Int.add_left_cancel t
    · intro x y z h k
      exact funext fun i => (h i).trans (k i).symm
  away := by
    rintro _ ⟨n,f,_,_,_,rfl⟩
    rw [ident]; exact away
  closed := by
    rintro _ _ ⟨n,f,d,h,hp,rfl⟩ ⟨k,g,e,j,jp,rfl⟩
    rw [prod]
    refine ⟨n+k,_,by omega,fun i t => by simp [h i t,j _ (show i-n<0 by omega)],?_,rfl⟩
    by_cases c : 0 < n+k
    · exact .inl c
    · have t : n = 0 := by omega
      subst n
      right; simp only [Int.sub_zero]
      exact addLead (hp.resolve_left (by omega)) (jp.resolve_left (by omega))
  compare := by
    rintro _ _ ⟨n,f,_,h,_,rfl⟩ ⟨k,g,_,j,_,rfl⟩
    by_cases t : k ≤ n
    · exact direct n k h j t
    · have s := bothSides (direct k n j h (by omega))
      rwa [turn,twice] at s
  field := by
    rintro _ _ ⟨n,f,_,_,_,rfl⟩ ⟨k,g,_,_,_,rfl⟩ x
    refine ⟨fun _ => ⟨fun i => g i + x (i-k),fun _ => rfl⟩,fun _ =>
      ⟨fun i => x (i+n) - f (i+n),?_⟩⟩
    intro i; dsimp only; rw [show i-n+n=i by omega]; omega

theorem delta {j : Int} (h : 0 ≤ j) : good (G 0 (hit j)) :=
  ⟨0,hit j,by decide,fun i t => if_neg (by omega),.inr
    ⟨j,by simp [hit],fun i t => if_neg (by omega)⟩,rfl⟩

theorem manySmall : steps good := by
  rintro _ ⟨n,f,d,h,p,rfl⟩
  unfold smaller
  rcases p with t|⟨j,v,z⟩
  · refine ⟨_,delta (j:=0) (by decide),?_⟩
    rw [diff,Int.sub_zero]
    exact ⟨_,_,d,fun i w => by simp [hit,h i w,show i-n≠0 by omega],.inl t,rfl⟩
  · have a : 0 ≤ j := by
      by_cases b : j < 0
      · have := h j b; omega
      · omega
    refine ⟨_,delta (j:=j+1) (by omega),?_⟩
    rw [diff,Int.sub_zero]
    exact ⟨_,_,d,fun i w => by simp [hit,h i w,show i-n≠j+1 by omega],.inr
       ⟨j,by simp [hit,show j-n≠j+1 by omega,v],
        fun i t => by simp [hit,z i t,show i-n≠j+1 by omega]⟩,rfl⟩

def inward (a : Rel Line) := ∀ x y, a x y → supported y → supported x
theorem preserve {a : Rel Line} (h : good a) : inward a := by
  obtain ⟨n,f,d,h,_,rfl⟩ := h
  intro x y k p i t
  rw [k,h i t,p _ (by omega)]; rfl

theorem invariant {a : Rel Line} (h : domain good a) : inward a ∨ inward a⁻ := by
  obtain ⟨p,pp,rfl|rfl|rfl⟩ := h
  · exact .inl (preserve pp)
  · exact .inr (preserve pp)
  · left
    intro x y k j
    rwa [((diag (rest.maps pp).2 x y).mp k).1]

theorem misses : ¬other good := by
  intro h
  have t : good (G 1 (hit 0)) :=
    ⟨1,_,by decide,fun i d => if_neg (by omega),.inl (by decide),rfl⟩
  have e : (G 1 blank)⁻ ⋄ G 1 (hit 0) = G 0 (hit (-1)) := by
    rw [back,prod,show (-1:Int)+1=0 by decide]
    have eq : (fun i => -blank (i+1) + hit 0 (i- -1)) = hit (-1) := by
      funext i; simp [blank,hit,show i- -1=0 ↔ i= -1 by omega]
    rw [eq]
  have u := h unit t
  rw [e] at u
  rcases invariant u with r|r
  · have s := r (hit (-1)) blank (by intro i; simp [blank]) (fun _ _ => rfl)
    have := s (-1) (by decide); contradiction
  · have s := r (neg (hit (-1))) blank
      (by intro i; simp [neg,blank]; omega) (fun _ _ => rfl)
    have := s (-1) (by decide); contradiction

-- Ψ 的其余各行和“总能再减小”仍不足以推出 (526)。
theorem independent :
    MinusOne good ∧ steps good ∧ ¬other good ∧ ¬boundaries good :=
  ⟨rest,manySmall,misses,fun h => misses (rest.restore (rest.archimedean h) manySmall)⟩
end Shift

/- §245 的存在问题。用项目的有界开下段的差作底集。
不经由值程把关系重新放回底集，不以此构造替代正文的计划。 -/
namespace Model
open PhilosophyLean.Frege.Book.Signed
def D (a x y : S) := x+a = y
def Cone : Family S := fun r => ∃ x, ¬le x 0 ∧ r = D x
variable {x y z : S}
theorem zeroL (x : S) : 0+x=x := (commS _ _).trans (sumNull _)
theorem forward (x y : S) : D x ⋄ D y = D (x+y) := by
  funext a b
  apply propext
  constructor
  · rintro ⟨u,h,k⟩; exact (assocS _ _ _).symm.trans ((congrArg (fun z => z+y) h).trans k)
  · exact fun h => ⟨_,rfl,(assocS _ _ _).trans h⟩
theorem back (x : S) : (D x)⁻ = D (-x) := by
  funext a b
  change (b+x=a) = (a + -x = b)
  apply propext
  constructor
  · intro h
    rw [← h,assocS,cancelS,sumNull]
  · intro h
    rw [← h,assocS,commS (-x),cancelS,sumNull]
theorem unique (x y : S) : D x = D y ↔ x=y := by
  refine ⟨fun h => ?_,congrArg D⟩
  have w : D x 0 y := by rw [h]; exact zeroL _
  exact (zeroL x).symm.trans w
theorem test (x : S) : Cone (D x) ↔ ¬le x 0 := by
  constructor
  · rintro ⟨y,h,k⟩; rwa [(unique _ _).mp k]
  · exact fun h => ⟨x,h,rfl⟩
theorem compare (x y : S) : smaller Cone (D x) (D y) ↔ ¬le y x := by
  unfold smaller
  rw [back,forward,test,commS y,← shift x,← assocS,cancelS,zeroL,sumNull]
theorem weak (h : ¬le y x) : le x y := (comparable _ _).resolve_right h
theorem pos1 : ¬le 1 0 := fun h => nontrivial (antisymm h ⟨1,zeroL _⟩)

theorem allD (x : S) : domain Cone (D x) := by
  by_cases t : le x 0
  · by_cases n : le 0 x
    · rw [antisymm t n]
      exact ⟨D 1,(test _).mpr pos1,.inr (.inr (by rw [back,forward,cancelS]))⟩
    · have k : ¬le (-x) 0 := by rw [← shift x,cancelS,sumNull]; exact n
      exact ⟨_,(test _).mpr k,.inr (.inl (by rw [back,oppositeTwice]))⟩
  · exact ⟨_,(test _).mpr t,.inl rfl⟩

theorem classD : positival Cone where
  left := {
    maps := by
      rintro _ ⟨d,_,rfl⟩
      rw [back]
      exact ⟨fun h k => Eq.trans (Eq.symm h) k,fun h k => Eq.trans (Eq.symm h) k⟩
    away := by
      rintro _ ⟨x,_,rfl⟩
      rw [back,forward,cancelS,test]
      exact fun h => h (selfLe _)
    closed := by
      rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
      rw [forward,test]
      have h := (shift x 0 y).mpr (weak hy)
      rw [sumNull] at h
      exact fun t => hx (chain h t)
    compare := by
      rintro _ _ ⟨x,_,rfl⟩ ⟨y,_,rfl⟩
      rw [back,forward]; exact allD _
    field := by
      rintro _ _ ⟨x,_,rfl⟩ ⟨y,_,rfl⟩ z
      rw [back]; exact ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩⟩
  }
  right := by
    rintro _ _ ⟨x,_,rfl⟩ ⟨y,_,rfl⟩
    rw [back,forward]; exact allD _

theorem stepD : steps Cone := by
  rintro _ ⟨x,k,rfl⟩
  obtain ⟨X,e⟩ := weak k
  rw [zeroL] at e
  subst x
  have nz : X ≠ 0 := fun t => k (t.symm ▸ (show le (inc 0) 0 from selfLe _))
  obtain ⟨p,h⟩ := inhabited nz
  refine ⟨D (inc (below p)),(test _).mpr ?_,(compare _ _).mpr ?_⟩
  · intro l
    have eq := (sameInc _ _).mp (antisymm l (show le (inc 0) _ from ⟨below p,zeroL _⟩))
    exact PhilosophyLean.Frege.Book.NewNumbers.positiveNonempty _ ((downEq _ _).mp eq)
  · intro l
    exact PhilosophyLean.Russell.Book.Expansion.pointSerial.diverse _
      (asInclusion.mp l _ h)

-- 对任意 Φ，把满足“其下正项全在 Φ 内”的正量收齐，再取这些量的上确界。
theorem limitD : boundaries Cone := by
  rintro Φ ⟨_,⟨a,pa,rfl⟩,h⟩ ⟨_,⟨b,pb,rfl⟩,no⟩
  let F := fun x => ¬le x 0 ∧ initial Cone Φ (D x)
  have upper (x : S) (hx : F x) : le x b := by
    apply Classical.byContradiction
    exact fun g => no (hx.2 _ ((test _).mpr pb) ((compare _ _).mpr g))
  obtain ⟨s,max,least⟩ := complete F ⟨a,pa,h⟩ ⟨b,upper⟩
  have ps : ¬le s 0 := fun k => pa (chain (max _ ⟨pa,h⟩) k)
  refine ⟨_,(test _).mpr ps,?_,?_⟩
  · rintro _ ⟨x,px,rfl⟩ t
    apply Classical.byContradiction
    intro bad
    exact (compare _ _).mp t (least x (fun y hy => Classical.byContradiction fun g =>
      bad (hy.2 _ ((test _).mpr px) ((compare _ _).mpr g))))
  · rintro _ ⟨x,px,rfl⟩ t
    apply Classical.byContradiction
    intro bad
    exact (compare _ _).mp t (max _ ⟨px,fun y hy k => Classical.byContradiction fun g =>
      bad ⟨y,hy,k,g⟩⟩)

theorem realExample : positive Cone ∧ Cone (D 1) :=
  ⟨⟨classD,stepD,limitD⟩,(test _).mpr pos1⟩

-- Φ 只漏掉单位平移。界等于一，Φ 却仍含二。
theorem oneHole :
    grenze Cone (fun r => r ≠ D 1) (D 1) ∧
    ∃ r, Cone r ∧ r ≠ D 1 ∧ smaller Cone (D 1) r := by
  have p := realExample.2
  have t := classD.1.up p p
  exact ⟨⟨classD,p,fun _ _ h e => classD.1.irr p (e ▸ h),
    fun _ _ t' => ⟨_,p,t',fun f => f rfl⟩⟩,
    ⟨_,classD.1.closed p p,fun e => by rw [e] at t; exact classD.1.irr p t,t⟩⟩
end Model
end Recheck.Magnitudes

-- §159 提出的量比问题。在自己的平移模型中检验一种读法。
namespace Recheck.Magnitudes.Measure
open PhilosophyLean.Frege.Book.Signed Recheck.Magnitudes.Model
open PhilosophyLean.Russell.Book.Expansion (Pos pointSerial posExt)
variable {r x y u z : S}
local postfix:max "⁻" => rev
local infixr:72 " ⋄ " => seq

-- 从被测量指向所选的正单位。量比 r 的外延由所有这样的配对给出。
def ratio (r : S) : Rel (Rel S) := fun a b => ∃ u, ¬le u 0 ∧ a = D (u*r) ∧ b = D u

theorem unitTest (r x u : S) : ratio r (D x) (D u) ↔ ¬le u 0 ∧ u*r = x := by
  constructor
  · rintro ⟨v,h,k,w⟩
    rw [(unique _ _).mp w]
    exact ⟨h,((unique _ _).mp k).symm⟩
  · rintro ⟨h,rfl⟩; exact ⟨u,h,rfl,rfl⟩

theorem reference (r : S) : ratio r (D r) (D 1) :=
  (unitTest _ _ _).mpr ⟨pos1,(commP _ _).trans (prodUnit _)⟩

theorem identify (x y : S) : ratio x = ratio y ↔ x=y := by
  refine ⟨fun h => ?_,congrArg ratio⟩
  have a := reference x
  rw [h] at a
  exact ((unitTest _ _ _).mp a).2.symm.trans ((commP _ _).trans (prodUnit _))

theorem measure (h : ¬le u 0) (x : S) :
    ∃ r, ratio r (D x) (D u) ∧ ∀ t, ratio t (D x) (D u) → r = t := by
  have nz : u ≠ 0 := fun e => h (e.symm ▸ selfLe _)
  obtain ⟨v,k⟩ := fieldInverse nz
  have d : u*(v*x) = x := by rw [← assocP,k,commP,prodUnit]
  exact ⟨_,(unitTest _ _ _).mpr ⟨h,d⟩,fun _ f => cancelP nz (d.trans ((unitTest _ _ _).mp f).2.symm)⟩

theorem order (h : ¬le u 0) (x y : S) : le (u*x) (u*y) ↔ le x y := by
  have mono {v w : S} (e : le v w) : le (u*v) (u*w) := by
    obtain ⟨a,rfl⟩ := e
    rw [distS]
    have k := multPositive (weak h) (show le 0 (inc a) from ⟨a,zeroL _⟩)
    have t := (shift (u*v) _ _).mpr k
    rwa [sumNull] at t
  refine ⟨fun t => ?_,mono⟩
  rcases comparable x y with b|b
  · exact b
  · have nz : u ≠ 0 := fun e => h (e.symm ▸ selfLe _)
    rw [cancelP nz (antisymm t (mono b))]
    exact selfLe _

theorem unitChange (h : ¬le u 0) (x y r : S) :
    ratio r (D (u*x)) (D (u*y)) ↔ ratio r (D x) (D y) := by
  have nz : u ≠ 0 := fun e => h (e.symm ▸ selfLe _)
  have e := order h y 0
  rw [prodNull] at e
  rw [unitTest,unitTest,e,assocP]
  exact and_congr_right fun _ => ⟨cancelP nz,congrArg (fun z => u*z)⟩

-- 正的中间比保证合成仍有一个可用的正单位。
theorem product (x : S) (h : ¬le y 0) : ratio x ⋄ ratio y = ratio (x*y) := by
  funext a b
  apply propext
  constructor
  · rintro ⟨_,⟨v,_,rfl,rfl⟩,u,k,e,rfl⟩
    exact ⟨u,k,by rw [(unique _ _).mp e,assocP,commP y],rfl⟩
  · rintro ⟨u,k,rfl,rfl⟩
    have l := order k y 0
    rw [prodNull] at l
    exact ⟨_,⟨u*y,fun t => h (l.mp t),by rw [assocP,commP y],rfl⟩,u,k,rfl,rfl⟩

def t (n : Nat) := inc (whole (n+1))
theorem iterations (x : S) (n : Nat) : mul (D x) n = D (x*t n) := by
  induction n with
  | zero =>
    change D x = D (x*inc (whole 1))
    rw [wholeUnit]
    exact congrArg D (prodUnit x).symm
  | succ n ih =>
    rw [mul,ih,forward]
    unfold t
    rw [← wholePlus (n+1) 1,wholeUnit,← incSum,distS,show x*inc 1=x from prodUnit _]

def profile (a b : Rel S) (m n : Nat) := smaller Cone (mul b m) (mul a n)
def step (m n : Nat) : Pos := ⟨m+1,n+1,Nat.succ_pos _,Nat.succ_pos _⟩

theorem sample (X : M) (m n : Nat) : has X (step m n) ↔ ¬le (inc X) (inc (below (step m n))) :=
  ⟨fun h k => pointSerial.diverse _ (asInclusion.mp k _ h),
   fun h => Classical.byContradiction fun a => h (asInclusion.mpr fun _ k => outside k a)⟩

theorem scale (m n : Nat) : t n * inc (below (step m n)) = t m := by
  have e := ((divideFractions (m+1,n)).2 _).mpr rfl
  unfold fractionValue at e
  rw [magnitudePos (p:=(m+1,n)) (show 0 < (m+1,n).1 from Nat.succ_pos m)] at e
  exact e

theorem positiveT (m : Nat) : ¬ le (t m) 0 := by
  have nz : t m ≠ 0 := (divideFractions (0,m)).1
  exact fun h => nz (antisymm h ⟨_,zeroL (inc (whole (m+1)))⟩)

-- 不读出实数坐标，只比较两串倍数，能否收回所量的比？
theorem recover (h : ¬le u 0) (X : M) (m n : Nat) :
    profile (D (u*inc X)) (D u) m n ↔ has X (step m n) := by
  rw [profile,iterations,iterations,Model.compare,assocP,order h,commP (inc X),sample,
      ← order (positiveT n) (inc X),scale]

theorem allTests (h : ¬le u 0) (k : ¬le z 0) (X Y : M) :
    (∀ m n, profile (D (u*inc X)) (D u) m n ↔ profile (D (z*inc Y)) (D z) m n) ↔
      ratio (inc X) = ratio (inc Y) := by
  simp only [recover h,recover k,identify,sameInc]
  refine ⟨fun f => equal fun p => ?_,by rintro rfl; exact fun _ _ => Iff.rfl⟩
  have e : p = step (p.m-1) (p.n-1) :=
    posExt (by have := p.pm; unfold step; dsimp only; omega)
      (by have := p.pn; unfold step; dsimp only; omega)
  rw [e]
  exact f _ _

theorem rootRatio :
    ratio (inc root) ⋄ ratio (inc root) = ratio (inc (whole 2)) ∧
    ∀ p, ratio (inc root) ≠ ratio (fractionValue p) := by
  have nz : inc root ≠ 0 := by
    intro h
    apply (rootValue.2 (0,0)).1
    rw [h,fractionValue,magnitudeZero (p:=(0,0)) (by decide)]
    rfl
  have p : ¬le (inc root) 0 := fun h => nz (antisymm h ⟨root,zeroL _⟩)
  exact ⟨(product _ p).trans (congrArg ratio rootValue.1),
    fun q h => (rootValue.2 q).1 ((identify _ _).mp h)⟩

-- §157。数数的结果与量比属于两支。同写一个数字时要明说转用规则。
abbrev Name := Sum Nat (Rel (Rel S))
def count (n : Nat) : Name := .inl n
def amount (x : S) : Name := .inr (ratio x)
theorem distinct (n : Nat) (x : S) : count n ≠ amount x := fun h => nomatch h
theorem transfer (m n : Nat) :
    amount (inc (whole m)) = amount (inc (whole n)) ↔ count m = count n := by
  simp only [amount,count,Sum.inr.injEq,Sum.inl.injEq,identify,sameInc,wholeEq]
end Recheck.Magnitudes.Measure

namespace Recheck.Magnitudes.Measure
open PhilosophyLean.Frege.Book.Signed Recheck.Magnitudes.Model
variable {u z : S}

-- 对读《原本》卷五定义五。任意两对量，第一、三取同倍，第二、四取同倍。
def three (a b c d : Rel S) :=
  ∀ m n, (profile a b m n ↔ profile c d m n) ∧
    (mul a n = mul b m ↔ mul c n = mul d m) ∧
    (profile b a n m ↔ profile d c n m)

theorem defFive (h : ¬le u 0) (k : ¬le z 0) (X Y : M) :
    three (D (u*inc X)) (D u) (D (z*inc Y)) (D z) ↔
    ratio (inc X) = ratio (inc Y) := by
  refine ⟨fun f => (allTests h k X Y).mp fun m n => (f m n).1,?_⟩
  intro e
  rw [identify,sameInc] at e
  subst Y
  have nu : u ≠ 0 := fun e => h (e.symm ▸ selfLe _)
  have nz : z ≠ 0 := fun e => k (e.symm ▸ selfLe _)
  intro m n
  refine ⟨(recover h X m n).trans (recover k X m n).symm,?_,?_⟩
  · rw [iterations,iterations,iterations,iterations,unique,unique,assocP,assocP z]
    exact ⟨fun w => congrArg (fun q => z*q) (cancelP nu w),
           fun w => congrArg (fun q => u*q) (cancelP nz w)⟩
  · rw [profile,profile,iterations,iterations,iterations,iterations,Model.compare,
        Model.compare,assocP,assocP z,order h,order k]

-- 汉克尔第 55 页列的关于倍数的两条。用 n+1 表正倍，乘积的下标相应少一。
local infixr:72 " ⋄ " => seq
theorem timesSum (x y : S) (m : Nat) :
    mul (D x ⋄ D y) m = mul (D x) m ⋄ mul (D y) m := by
  rw [forward,iterations,iterations,iterations,forward,commP (x+y),distS,
    commP _ x,commP _ y]

theorem timesTimes (x : S) (m n : Nat) :
    mul (mul (D x) m) n = mul (D x) ((m+1)*n + m) := by
  rw [iterations,iterations,iterations,assocP]
  unfold t
  rw [incProd,wholeTimes,Nat.mul_succ,Nat.add_assoc]

theorem plusTimes (x : S) (m n : Nat) :
    mul (D x) m ⋄ mul (D x) n = mul (D x) (m+n+1) := combine _ _ _
end Recheck.Magnitudes.Measure
