import PhilosophyLean.LanguageConstruction
import PhilosophyLean.HegelSpiritRight

/-!
# Recoverability and sufficient refinements

This module extends the reconstruction by comparing records on the same
domain. The relation `recoverable r t` reads "from r one can recover t".
A decoder is specified on realized records only. Existence of a decoder
does not assert computability. The construction in `usableRule` uses choice.

The general results below use the corpus definition of recoverability.
The recognition analysis uses the corpus relation. The section on histories
studies a separate mathematical example concerning incomplete observations.
-/

namespace PhilosophyLean.Repair

open PhilosophyLean.TractatusProjection

variable {S A B C : Type}

/-- Two observations of a single instance, retaining both coordinates. -/
def joint (e : S → A) (b : S → B) : S → A × B := fun x => (e x, b x)

/-- A supplement distinguishes any instances on which the target disagrees
despite their sharing a record. -/
def Separates (e : S → A) (m : S → B) (b : S → C) : Prop :=
  ∀ x y, e x = e y → m x ≠ m y → b x ≠ b y

/-- A candidate keeps the original record and determines the target. -/
def Sufficient (e : S → A) (m : S → B) (r : S → C) : Prop :=
  recoverable r e ∧ recoverable r m

/-- Least in the information preorder. A rich record can recover any
poorer one. Equality of records is therefore not needed for leastness. -/
def Least (e : S → A) (m : S → B) (r : S → C) : Prop :=
  Sufficient e m r ∧
  ∀ {T : Type} (s : S → T), Sufficient e m s → recoverable s r

theorem refl (e : S → A) : recoverable e e :=
  ⟨some, fun _ => rfl⟩

theorem trans {e : S → A} {m : S → B} {t : S → C}
    (em : recoverable e m) (mt : recoverable m t) : recoverable e t := by
  obtain ⟨f, hf⟩ := em
  obtain ⟨g, hg⟩ := mt
  exact ⟨fun a => (f a).bind g, fun x => by change (f (e x)).bind g = _; rw [hf]; exact hg x⟩

theorem joint_iff (r : S → C) (e : S → A) (m : S → B) :
    recoverable r (joint e m) ↔ Sufficient e m r := by
  constructor
  · intro h
    exact ⟨trans h ⟨fun p => some p.1, fun _ => rfl⟩,
           trans h ⟨fun p => some p.2, fun _ => rfl⟩⟩
  · rintro ⟨⟨f,hf⟩,⟨g,hg⟩⟩
    refine ⟨fun v => (f v).bind (fun a => (g v).map (fun b => (a,b))), ?_⟩
    intro x
    change (f (r x)).bind (fun a => (g (r x)).map (fun b => (a,b))) = _
    rw [hf,hg]
    rfl

theorem projections (e : S → A) (m : S → B) : Sufficient e m (joint e m) :=
  (joint_iff _ _ _).mp (refl _)

theorem least_joint (e : S → A) (m : S → B) : Least e m (joint e m) :=
  ⟨projections e m, fun s hs => (joint_iff s e m).mpr hs⟩

/-- Least refinements are exactly the records interrecoverable with the
pair of the original record and the target. -/
theorem least_iff (e : S → A) (m : S → B) (r : S → C) :
    Least e m r ↔ Sufficient e m r ∧ recoverable (joint e m) r := by
  constructor
  · exact fun h => ⟨h.1, h.2 _ (projections e m)⟩
  · exact fun ⟨s, h⟩ => ⟨s, fun t u => trans ((joint_iff t e m).mpr u) h⟩

theorem repair_iff (e : S → A) (m : S → B) (b : S → C) :
    recoverable (joint e b) m ↔ Separates e m b := by
  rw [usableRule]
  constructor
  · exact fun h x y same ne eq => ne (h x y (Prod.ext same eq))
  · intro h x y eq
    apply Classical.byContradiction
    exact fun ne => h x y (congrArg Prod.fst eq) ne (congrArg Prod.snd eq)

/-- With a Boolean supplement, opposite judgments in a common fibre
must be assigned opposite bits. Both orders of a pair are quantified. -/
theorem bit_repair_iff (e : S → A) (m b : S → Bool) :
    recoverable (joint e b) m ↔
      ∀ x y, e x = e y → m x = true → m y = false → b x ≠ b y := by
  rw [repair_iff]
  constructor
  · intro h x y same h₁ h₂
    exact h x y same (by rw [h₁, h₂]; decide)
  · intro h x y same ne
    cases h₁ : m x <;> cases h₂ : m y
    · exact False.elim (ne (h₁.trans h₂.symm))
    · exact Ne.symm (h y x same.symm h₂ h₁)
    · exact h x y same h₁ h₂
    · exact False.elim (ne (h₁.trans h₂.symm))

/-- A bit used to restore a proposition can be tested without first
deciding that proposition or computing its truth value. -/
theorem prop_repair_iff (e : S → A) (m : S → Prop) (b : S → C) :
    recoverable (joint e b) m ↔
      ∀ x y, e x = e y → m x → ¬ m y → b x ≠ b y := by
  rw [repair_iff]
  constructor
  · exact fun h x y same hx hy => h x y same (fun eq => hy (eq ▸ hx))
  · intro h x y same ne equiv
    apply ne
    apply propext
    exact ⟨fun hx => Classical.byContradiction (fun hn => h x y same hx hn equiv),
           fun hy => Classical.byContradiction (fun hn => h y x same.symm hy hn equiv.symm)⟩

/-- A successful supplement is least exactly when it never distinguishes
two instances with the same original record and the same target. -/
theorem least_supplement_iff (e : S → A) (m : S → B) (b : S → C) :
    Least e m (joint e b) ↔
      ∀ x y, e x = e y → (b x = b y ↔ m x = m y) := by
  rw [least_iff]
  constructor
  · intro h x y same
    exact ⟨fun eq => (usableRule _ _).mp h.1.2 x y (Prod.ext same eq),
           fun eq => congrArg Prod.snd ((usableRule _ _).mp h.2 x y (Prod.ext same eq))⟩
  · intro h
    refine ⟨⟨(projections e b).1, ?_⟩, ?_⟩
    · apply (usableRule _ _).mpr
      exact fun x y eq => (h x y (congrArg Prod.fst eq)).mp (congrArg Prod.snd eq)
    · apply (usableRule _ _).mpr
      intro x y eq
      have same : e x = e y := congrArg Prod.fst eq
      exact Prod.ext same ((h x y same).mpr (congrArg Prod.snd eq))

/-- Two bits differing from the same bit must agree. -/
theorem same_bit {a b c : Bool} (ac : a ≠ c) (bc : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;>
    first | rfl | exact False.elim (ac rfl) | exact False.elim (bc rfl)

/-- A fibre is homogeneous if the target is already constant there. -/
def Homogeneous (e : S → A) (m : S → B) (x : S) : Prop :=
  ∀ z, e x = e z → m x = m z

/-- In a fibre on which the target varies, a successful binary observation
can distinguish no more than the target. The witness z is any instance
in that fibre whose target differs from the target at x. -/
theorem mixed_forces_bit {e : S → A} {m : S → B} {b : S → Bool}
    (ok : recoverable (joint e b) m) {x y z : S}
    (xy : e x = e y) (xz : e x = e z) (different : m x ≠ m z) :
    b x = b y ↔ m x = m y := by
  have cuts := (repair_iff _ _ _).mp ok
  constructor
  · exact fun eq => (usableRule _ _).mp ok x y (Prod.ext xy eq)
  · intro agree
    exact same_bit (cuts x z xz different)
      (cuts y z (xy.symm.trans xz) (fun eq => different (agree.trans eq)))

/-- Among successful bits, all failures of leastness occur on homogeneous
fibres. No assumption on the cardinality of the original record is needed. -/
theorem least_bit_iff {e : S → A} {m : S → B} {b : S → Bool}
    (ok : recoverable (joint e b) m) :
    Least e m (joint e b) ↔
      ∀ x y, e x = e y → Homogeneous e m x → b x = b y := by
  rw [least_supplement_iff]
  constructor
  · exact fun least x y eq fixed => (least x y eq).mpr (fixed y eq)
  · intro constant x y eq
    constructor
    · exact fun agree => (usableRule _ _).mp ok x y (Prod.ext eq agree)
    · intro agree
      apply Classical.byContradiction
      intro different
      apply different
      apply constant x y eq
      intro z same
      apply Classical.byContradiction
      exact fun ne => different ((mixed_forces_bit ok eq same ne).mpr agree)

/-- An observation already recoverable from the record cannot repair a loss. -/
theorem redundant_iff {e : S → A} {b : S → C} (m : S → B)
    (hb : recoverable e b) : recoverable (joint e b) m ↔ recoverable e m :=
  ⟨fun f => trans ((joint_iff _ _ _).mpr ⟨refl _,hb⟩) f,
   fun f => trans (projections e b).1 f⟩

/-- A test for a possibly lossy intermediate representation. We need the
intermediate record to retain the target, not every input distinction. -/
theorem intermediate_iff {e : S → A} {i : S → B} {m : S → C}
    (ei : recoverable e i) :
    recoverable i m ↔ recoverable e m ∧
      ∀ x y, e x ≠ e y → i x = i y → m x = m y := by
  constructor
  · exact fun h => ⟨trans ei h, fun x y _ => (usableRule i m).mp h x y⟩
  · rintro ⟨em,keep⟩
    apply (usableRule i m).mpr
    intro x y hi
    by_cases h : e x = e y
    · exact (usableRule _ _).mp em x y h
    · exact keep x y h hi

/-- The two corpus notions agree when the content is propositional. -/
theorem prop_iff_expressible (e : S → A) (p : S → Prop) :
    recoverable e p ↔ Spirit.Expresses e p := by
  rw [usableRule, Spirit.expresses_iff]
  exact ⟨fun h x y same hx => h x y same ▸ hx,
         fun h x y same => propext ⟨h x y same,h y x same.symm⟩⟩

namespace Recognition

open Spirit

/-- The relation is fixed. Input pairs are ordered by actor and recipient. -/
def directed (R : A → A → Prop) (q : A × A) : Prop := R q.1 q.2

def people (q : A × A) : A → Prop := fun x => x = q.1 ∨ x = q.2

def actor : A × A → A := Prod.fst

theorem reverse_same (a b : A) : people (a,b) = people (b,a) := by
  funext x
  exact propext or_comm

/-- Equal participant sets identify an ordered pair up to reversal,
including the diagonal. -/
theorem pair_or_reverse {a b c d : A} (h : people (a,b) = people (c,d)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h₁ : a = c ∨ a = d := (congrFun h a).mp (Or.inl rfl)
  have h₂ : b = c ∨ b = d := (congrFun h b).mp (Or.inr rfl)
  have h₃ : c = a ∨ c = b := (congrFun h c).mpr (Or.inl rfl)
  have h₄ : d = a ∨ d = b := (congrFun h d).mpr (Or.inr rfl)
  rcases h₁ with ha | ha <;> rcases h₂ with hb | hb
  · rcases h₄ with hd | hd
    · exact Or.inr ⟨hd.symm,hb⟩
    · exact Or.inl ⟨ha,hd.symm⟩
  · exact Or.inl ⟨ha,hb⟩
  · exact Or.inr ⟨ha,hb⟩
  · rcases h₃ with hc | hc
    · exact Or.inl ⟨hc.symm,hb⟩
    · exact Or.inr ⟨ha,hc.symm⟩

theorem one_sided_loss {R : A → A → Prop} {a b : A}
    (ab : R a b) (ba : ¬ R b a) :
    ¬ recoverable people (directed R) :=
  by
    rw [prop_iff_expressible, expresses_iff]
    exact fun h => ba (h (a,b) (b,a) (reverse_same a b) ab)

/-- A supplement need separate a reversal only where it changes the truth
of directed recognition. It need not reconstitute the whole ordered pair. -/
theorem reversal_test (R : A → A → Prop) (b : A × A → B) :
    recoverable (joint people b) (directed R) ↔
      ∀ x y, R x y → ¬ R y x → b (x,y) ≠ b (y,x) := by
  rw [prop_repair_iff]
  constructor
  · exact fun h x y => h (x,y) (y,x) (reverse_same x y)
  · rintro h ⟨x,y⟩ ⟨z,w⟩ same yes no
    rcases pair_or_reverse same with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact False.elim (no yes)
    · exact h _ _ yes no

theorem people_iff_symmetric (R : A → A → Prop) :
    recoverable people (directed R) ↔ ∀ x y, R x y → R y x := by
  rw [prop_iff_expressible, expresses_iff]
  constructor
  · exact fun h x y => h (x,y) (y,x) (reverse_same x y)
  · rintro h ⟨x,y⟩ ⟨z,w⟩ same yes
    rcases pair_or_reverse same with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact yes
    · exact h _ _ yes

theorem mutual_survives (R : A → A → Prop) :
    recoverable people (directed (Mutual R)) :=
  (people_iff_symmetric _).mpr (fun x y => (mutual_exchange R x y).mp)

theorem actor_recovers_pair : recoverable (joint people actor) (id : A × A → A × A) := by
  apply (usableRule _ _).mpr
  rintro ⟨x,y⟩ ⟨z,w⟩ same
  have first : x = z := congrArg Prod.snd same
  rcases pair_or_reverse (congrArg Prod.fst same) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · change x = y at first
    cases first
    rfl

theorem actor_suffices (R : A → A → Prop) :
    Sufficient people (directed R) (joint people actor) := by
  refine ⟨(projections _ _).1, ?_⟩
  exact trans actor_recovers_pair ⟨fun p => some (directed R p), fun _ => rfl⟩

/-- Keeping the actor is least for this target precisely when each reversal
of distinct agents changes the truth value. A single symmetric pair
(including a pair on which neither direction holds) violates leastness. -/
theorem actor_least_iff (R : A → A → Prop) :
    Least people (directed R) (joint people actor) ↔
      ∀ x y, x ≠ y → ¬ (R x y ↔ R y x) := by
  rw [least_supplement_iff]
  constructor
  · intro least x y ne equiv
    exact ne ((least (x,y) (y,x) (reverse_same x y)).mpr (propext equiv))
  · rintro h ⟨x,y⟩ ⟨z,w⟩ same
    constructor
    · exact fun eq => (usableRule _ _).mp (actor_suffices R).2 _ _ (Prod.ext same eq)
    · intro eq
      rcases pair_or_reverse same with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · apply Classical.byContradiction
        exact fun ne => h x y ne (Iff.of_eq eq)

/-- A single supplementary record that works for every directed relation
recovers the ordered pair. Each relation may have its own decoder. -/
theorem uniform_iff_pair (b : A × A → B) :
    (∀ R : A → A → Prop, recoverable (joint people b) (directed R)) ↔
      recoverable (joint people b) (id : A × A → A × A) := by
  constructor
  · intro all
    apply (usableRule _ _).mpr
    rintro ⟨x,y⟩ ⟨z,w⟩ same
    let R : A → A → Prop := fun a c => (x,y) = (a,c)
    have agree := (usableRule _ _).mp (all R) (x,y) (z,w) same
    exact Eq.mp agree (show directed R (x,y) from rfl)
  · intro recover R
    exact trans recover ⟨fun p => some (directed R p), fun _ => rfl⟩

/-- With the unordered record retained, uniform sufficiency requires and
suffices to distinguish every reversal of distinct participants. -/
theorem uniform_iff_reversals (b : A × A → B) :
    (∀ R : A → A → Prop, recoverable (joint people b) (directed R)) ↔
      ∀ x y : A, x ≠ y → b (x,y) ≠ b (y,x) := by
  constructor
  · intro all x y ne same
    have recover := (uniform_iff_pair b).mp all
    have eq := (usableRule _ _).mp recover (x,y) (y,x)
      (Prod.ext (reverse_same x y) same)
    exact ne (congrArg Prod.fst eq)
  · intro splits R
    apply (reversal_test R b).mpr
    intro x y yes no
    apply splits
    intro same
    cases same
    exact no yes

end Recognition

namespace Onset

def developed (d : Nat → Bool) := d 0 = false ∧ ∃ n, d (n+1) = true

def sameReport (obs : Nat → Prop) (d e : Nat → Bool) :=
  ∀ n, obs n → d n = e n

def persists (d : Nat → Bool) := ∀ i j, i ≤ j → d i = true → d j = true

abbrev History := Nat → Bool
abbrev Stable := {d : History // persists d}

def samples (obs : Nat → Prop) (d : History) : {n // obs n} → Bool :=
  fun n => d n.val

def positive (d : History) : History := fun n => d (n+1)
def baseline (d : History) := d 0

def stablePositive (d : Stable) := positive d.val
def stableBaseline (d : Stable) := baseline d.val
def stableTarget (d : Stable) := developed d.val

theorem samples_iff (obs : Nat → Prop) (d e : History) :
    samples obs d = samples obs e ↔ sameReport obs d e :=
  ⟨fun h n hn => congrFun h ⟨n,hn⟩, fun h => funext (fun n => h n.val n.property)⟩

/-- On unrestricted histories, recovering onset for all inputs requires
every sample. This is a guarantee about a class of histories. -/
theorem unrestricted_iff (obs : Nat → Prop) :
    recoverable (samples obs) developed ↔ ∀ n, obs n := by
  have allSamples :
      (∀ d e, sameReport obs d e → developed d → developed e) ↔ ∀ n, obs n := by
    constructor
    · intro ident n
      cases n with
      | zero =>
        let d := fun k : Nat => decide (k ≠ 0)
        apply Classical.byContradiction
        intro no
        have h := ident d (fun _ => true)
          (fun k hk => decide_eq_true (show k ≠ 0 from fun e => no (e ▸ hk))) ⟨rfl,0,rfl⟩
        exact Bool.false_ne_true h.1.symm
      | succ k =>
        let d := fun j : Nat => decide (j = k+1)
        apply Classical.byContradiction
        intro no
        have h := ident d (fun _ => false)
          (fun j hj => decide_eq_false (show j ≠ k+1 from fun e => no (e ▸ hj)))
          ⟨by simp [d],k,by simp [d]⟩
        obtain ⟨_,hj⟩ := h.2
        exact Bool.false_ne_true hj
    · intro h d e r
      have eq : d = e := funext (fun n => r n (h n))
      exact eq ▸ id
  rw [prop_iff_expressible, Spirit.expresses_iff, ← allSamples]
  exact ⟨fun h d e eq => h d e ((samples_iff _ _ _).mpr eq),
         fun h d e eq => h d e ((samples_iff _ _ _).mp eq)⟩

theorem positive_iff (d e : History) :
    positive d = positive e ↔ sameReport (fun n => 0 < n) d e := by
  constructor
  · intro h n hn
    cases n with
    | zero => exact False.elim (Nat.lt_irrefl _ hn)
    | succ n => exact congrFun h n
  · exact fun h => funext (fun n => h (n+1) (Nat.succ_pos _))

theorem stable_loss : ¬ recoverable stablePositive stableTarget := by
  have stableHistories :
      ∃ d e, persists d ∧ persists e ∧ sameReport (fun n => 0 < n) d e ∧
        developed d ∧ ¬developed e := by
    refine ⟨fun n => decide (0 < n),fun _ => true,?_,fun _ _ _ _ => rfl,
      fun _ h => decide_eq_true h,⟨rfl,0,rfl⟩,fun h => Bool.false_ne_true h.1.symm⟩
    exact fun _ _ le hi => decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true hi) le)
  obtain ⟨d,e,hd,he,same,yes,no⟩ := stableHistories
  intro h
  have agrees := (usableRule _ _).mp h ⟨d,hd⟩ ⟨e,he⟩ ((positive_iff _ _).mpr same)
  exact no (Eq.mp agrees yes)

/-- A baseline plus the full positive trace gives an explicit decoder of
the entire history. No persistence assumption enters here. -/
def restore (r : History × Bool) : History
  | 0 => r.2
  | n + 1 => r.1 n

theorem restore_joint (d : History) : restore (joint positive baseline d) = d := by
  funext n
  cases n <;> rfl

theorem baseline_suffices :
    Sufficient positive developed (joint positive baseline) :=
  ⟨(projections _ _).1, ⟨fun p => some (developed (restore p)),
    fun d => congrArg (fun t => some (developed t)) (restore_joint d)⟩⟩

/-- The all-false history and a history true only at time zero give
identical positive observations and no onset. Their baselines differ. -/
theorem unrestricted_not_least :
    ¬ Least positive developed (joint positive baseline) := by
  let d : History := fun _ => false
  let e : History := fun n => decide (n = 0)
  have same : positive d = positive e := funext (fun _ => rfl)
  have no₁ : ¬ developed d := by
    rintro ⟨_,_,hk⟩
    exact Bool.false_ne_true hk
  have no₂ : ¬ developed e := fun h => Bool.false_ne_true h.1.symm
  have agree : developed d = developed e :=
    propext ⟨fun h => False.elim (no₁ h), fun h => False.elim (no₂ h)⟩
  intro least
  exact Bool.false_ne_true (((least_supplement_iff _ _ _).mp least d e same).mpr agree)

/-- Persistence turns a discrepancy in the baseline into a discrepancy
in onset whenever the positive reports coincide. -/
theorem stable_baseline_least :
    Least stablePositive stableTarget (joint stablePositive stableBaseline) := by
  apply (least_supplement_iff _ _ _).mpr
  rintro ⟨d,hd⟩ ⟨e,he⟩ same
  change positive d = positive e at same
  change d 0 = e 0 ↔ developed d = developed e
  constructor
  · intro h
    exact (usableRule _ _).mp baseline_suffices.2 d e (Prod.ext same h)
  · intro agree
    have atOne : d 1 = e 1 := congrFun same 0
    cases dd : d 0 <;> cases ee : e 0
    · rfl
    · have yes : developed d :=
        ⟨dd,0,atOne.trans (he 0 1 (Nat.zero_le _) ee)⟩
      exact False.elim (Bool.false_ne_true ((Eq.mp agree yes).1.symm.trans ee))
    · have yes : developed e :=
        ⟨ee,0,atOne.symm.trans (hd 0 1 (Nat.zero_le _) dd)⟩
      exact False.elim (Bool.false_ne_true ((Eq.mpr agree yes).1.symm.trans dd))
    · rfl

/-- For a finite deadline, retaining only the two endpoints is enough
on persistent histories. The target now concerns onset by n+1. -/
theorem endpoints (n : Nat) :
    recoverable (fun d : Stable => (d.val 0, d.val (n+1)))
      (fun d : Stable => d.val 0 = false ∧ ∃ k, k ≤ n ∧ d.val (k+1) = true) :=
  by
    have withinInterval (d : Nat → Bool) (p : persists d) (n : Nat) :
        (d 0 = false ∧ ∃ k, k ≤ n ∧ d (k+1) = true) ↔ d 0 = false ∧ d (n+1) = true :=
      ⟨fun ⟨a,_,h,b⟩ => ⟨a,p _ _ (Nat.succ_le_succ h) b⟩,fun ⟨a,b⟩ => ⟨a,n,Nat.le_refl _,b⟩⟩
    exact ⟨fun p => some (p.1 = false ∧ p.2 = true),
      fun d => congrArg some (propext (withinInterval d.val d.property n).symm)⟩

/-- On any domain of histories, the only possible excess distinction
separates permanent absence from presence at the baseline alone. -/
theorem restricted_least_iff (D : History → Prop) :
    let E := fun d : {d : History // D d} => positive d.val
    let B := fun d : {d : History // D d} => baseline d.val
    let G := fun d : {d : History // D d} => developed d.val
    Least E G (joint E B) ↔
      ¬ (D (fun _ => false) ∧ D (fun n => decide (n = 0))) := by
  intro E B G
  rw [least_supplement_iff]
  constructor
  · rintro least ⟨hd,he⟩
    let d : {d : History // D d} := ⟨fun _ => false,hd⟩
    let e : {d : History // D d} := ⟨fun n => decide (n = 0),he⟩
    have same : E d = E e := funext (fun _ => rfl)
    have agree : G d = G e := by
      apply propext
      constructor
      · rintro ⟨_,_,hk⟩
        exact False.elim (Bool.false_ne_true hk)
      · exact fun h => False.elim (Bool.false_ne_true h.1.symm)
    exact Bool.false_ne_true ((least d e same).mpr agree)
  · intro excludes
    have impossible : ∀ d e : History, D d → D e → positive d = positive e →
        developed d = developed e → d 0 = false → e 0 = true → False := by
      intro d e hd he same agree dd ee
      have tail : ∀ n, d (n+1) = false := by
        intro n
        cases h : d (n+1) with
        | false => rfl
        | true =>
          have yes : developed e := Eq.mp agree ⟨dd,n,h⟩
          exact False.elim (Bool.false_ne_true (yes.1.symm.trans ee))
      have left : d = (fun _ => false) := by
        funext n
        cases n with
        | zero => exact dd
        | succ n => exact tail n
      have right : e = (fun n => decide (n = 0)) := by
        funext n
        cases n with
        | zero => exact ee
        | succ n => exact (congrFun same n).symm.trans (tail n)
      exact excludes ⟨left ▸ hd, right ▸ he⟩
    rintro ⟨d,hd⟩ ⟨e,he⟩ same
    change positive d = positive e at same
    change d 0 = e 0 ↔ developed d = developed e
    constructor
    · intro h
      exact (usableRule _ _).mp baseline_suffices.2 d e (Prod.ext same h)
    · intro agree
      cases dd : d 0 <;> cases ee : e 0
      · rfl
      · exact False.elim (impossible d e hd he same agree dd ee)
      · exact False.elim (impossible e d he hd same.symm agree.symm ee dd)
      · rfl

end Onset
end PhilosophyLean.Repair
