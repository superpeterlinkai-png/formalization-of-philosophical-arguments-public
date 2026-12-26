namespace Read.Brandom

/- Rescher and Brandom, 1979. Positive status at a superposition is
   witnessed in at least one component, evaluated formula by formula. -/
def Plus {S : Type} (p : S → Prop) := ∃ s, p s

theorem superposition {S : Type} (p : S → Prop) (y : ∃ s, p s) (n : ∃ s, ¬p s) :
    Plus p ∧ Plus (fun s => ¬p s) ∧ ¬Plus (fun s => p s ∧ ¬p s) ∧
    ¬ Plus (fun _ : S => False) :=
  ⟨y,n,fun ⟨_,a,b⟩ => b a,fun ⟨_,f⟩ => f⟩

/- Making It Explicit ch. 3. These are *attitudes* recorded by a
   scorekeeper, not an inventory of what really is the case. -/
structure Score (Person Claim : Type) where
  commit : Person → Person → Claim → Prop
  entitled : Person → Person → Claim → Prop
  endorse : Person → Claim → Prop

def TakesToKnow {P C : Type} (s : Score P C) (a b : P) (p : C) :=
  s.commit a b p ∧ s.entitled a b p ∧ s.endorse a p

theorem twoAssessors {P C : Type} (s : Score P C) (a d b : P) (p : C)
    (sameC : s.commit a b p ↔ s.commit d b p)
    (sameE : s.entitled a b p ↔ s.entitled d b p)
    (first : TakesToKnow s a b p) :
    (TakesToKnow s d b p ↔ s.endorse d p) ∧
      (¬s.endorse d p → a ≠ d) := by
  exact ⟨⟨fun h => h.2.2,fun h => ⟨sameC.mp first.1,sameE.mp first.2.1,h⟩⟩,
    fun n e => n (e ▸ first.2.2)⟩

/- A assesses C's deferral to B on p. One route: the report needs a
   specified set of supporting commitments, all acceptable for C.
   In ch. 3, p can be compatible while a support for p is not. -/
def Clears {P C : Type} (s : Score P C) (conflict : C → C → Prop)
    (a c : P) (q : C) := ∀ u, s.commit a c u → ¬conflict u q

def Route {P C : Type} (s : Score P C) (conflict : C → C → Prop)
    (needs : C → Prop) (a b c : P) (p : C) :=
  s.entitled a b p ∧ Clears s conflict a c p ∧
    ∀ q, needs q → Clears s conflict a c q

theorem obstruction {P C : Type} (s : Score P C) (clash : C → C → Prop)
    (needs : C → Prop) (a b c : P) (p : C)
    (reporter : s.entitled a b p) (direct : Clears s clash a c p) :
    ¬ Route s clash needs a b c p ↔
      ∃ q u, needs q ∧ s.commit a c u ∧ clash u q := by
  constructor
  · intro bad
    apply Classical.byContradiction
    intro none
    exact bad ⟨reporter,direct,fun q req u hu x => none ⟨q,u,req,hu,x⟩⟩
  · rintro ⟨q,u,need,hu,x⟩ route
    exact route.2.2 q need u hu x

inductive Agent where | judge | source | listener
  deriving DecidableEq
inductive Topic where | colour | plain | tinted
  deriving DecidableEq

def glass : Score Agent Topic where
  commit a c p := a = .judge ∧ ((c = .listener ∧ p = .tinted) ∨
    (c = .source ∧ (p = .plain ∨ p = .colour)))
  entitled a b p := a = .judge ∧ b = .source ∧ (p = .plain ∨ p = .colour)
  endorse a q := a = .judge ∧ q = .plain

def conflicts (x y : Topic) := (x = .tinted ∧ y = .plain) ∨ (x = .plain ∧ y = .tinted)

theorem window :
    glass.entitled .judge .source .colour ∧ glass.endorse .judge .plain ∧
    Clears glass conflicts .judge .listener .colour ∧
    ¬ Route glass conflicts (fun q => q = .plain) .judge .source .listener .colour ∧
    Route glass conflicts (fun _ => False) .judge .source .listener .colour := by
  have clean : Clears glass conflicts .judge .listener .colour := by
    intro u _ h
    rcases h with ⟨_,e⟩ | ⟨_,e⟩ <;> cases e
  have t : glass.entitled .judge .source .colour := ⟨rfl,rfl,.inr rfl⟩
  refine ⟨t,⟨rfl,rfl⟩,clean,?_,t,clean,fun _ n => False.elim n⟩
  exact fun h => h.2.2 .plain rfl .tinted ⟨rfl,.inl ⟨rfl,rfl⟩⟩ (.inl ⟨rfl,rfl⟩)

/- ch. 3 pp. 176–177. A single testimonial chain with no other
   derivations. Length indexes the number of deferrals. -/
inductive Credit {A : Type} (origin : A → Prop) (relay : A → A → Prop) : A → Nat → Prop
  | localCredit {a} : origin a → Credit origin relay a 0
  | passed {a b n} : Credit origin relay a n → relay a b → Credit origin relay b (n+1)

theorem provenance {P : Type} {origin : P → Prop} {link : P → P → Prop} {p : P} {n : Nat}
    (h : Credit origin link p n) : ∃ source, origin source := by
  induction h with
  | localCredit e => exact ⟨_,e⟩
  | passed _ _ ih => exact ih

/- ch. 8. In this thin regimentation, the prosecutor is responsible
   for the description. Nothing attributes that description to counsel. -/
def About {X : Type} (named trustworthy : X → Prop) := ∃ x, named x ∧ trustworthy x

theorem counsel {X : Type} (liar defenceLabel reportedTrust : X → Prop)
    (sameMan : ∃ x, liar x ∧ reportedTrust x)
    (notBoth : ∀ x, defenceLabel x → ¬reportedTrust x) :
    About liar reportedTrust ∧ ¬ About defenceLabel reportedTrust ∧
    ∃ x, liar x ∧ ¬ defenceLabel x := by
  obtain ⟨w,a,b⟩ := sameMan
  exact ⟨⟨w,a,b⟩,fun ⟨x,l,t⟩ => notBoth x l t,w,a,fun z => notBoth w z b⟩

/- Between Saying and Doing. A rule held in reserve and an occasion
   on which an observer acknowledges a reported reading. -/
def Activated (standing : Nat → Prop) (reading : Nat → Nat) (t : Nat) :=
  standing (reading t)

theorem lecture (reading : Nat → Nat) :
    (∀ t, Activated (fun n => n = 305) reading t ↔ t = 305) ↔
    (reading 305 = 305 ∧ ∀ t, reading t = 305 → t = 305) := by
  constructor
  · intro h
    exact ⟨(h 305).mpr rfl,fun t => (h t).mp⟩
  · rintro ⟨ok,unique⟩ t
    exact ⟨unique t,fun e => e.symm ▸ ok⟩

/- 2026, p. 27. A functional sample can come from the language of
   the describing speaker, outside the domain under discussion. -/
theorem german {Token Role : Type} (job : Token → Role)
    (inside english : Token → Prop) (sample word : Token)
    (isEnglish : english sample) (none : ∀ t, inside t → ¬english t)
    (occurs : inside word) (plays : job word = job sample) :
    ¬ inside sample ∧ (∃ x, inside x ∧ job x = job sample) ∧
    ¬ (∃ x, inside x ∧ english x) :=
  ⟨fun h => none sample h isEnglish,⟨word,occurs,plays⟩,fun ⟨x,h,e⟩ => none x h e⟩

/- Reasons for Logic, ch. 1: direction of entitlement-preclusion
   versus incompatibility of joint entitlements. -/
def Bars {S : Type} (holds qualified : S → Prop) := ∀ s, holds s → ¬ qualified s

theorem asymmetry :
    ∃ a b ea eb : Bool → Prop,
      (∀ s, ea s → a s) ∧ (∀ s, eb s → b s) ∧
      (∃ s, ea s) ∧ (∃ s, eb s) ∧
      Bars a eb ∧ (∀ s, ¬ (ea s ∧ eb s)) ∧ ¬ Bars b ea := by
  refine ⟨fun s => s = true,fun _ => True,fun s => s = true,fun s => s = false,
    fun _ h => h,fun _ _ => trivial,⟨true,rfl⟩,⟨false,rfl⟩,?_,?_,?_⟩
  · exact fun _ h e => Bool.false_ne_true (e.symm.trans h)
  · exact fun _ h => Bool.false_ne_true (h.2.symm.trans h.1)
  · exact fun h => h true trivial rfl

def Blocks {A : Type} (conflict : A → A → Prop) (prior : A → Prop) (newClaim : A) :=
  ∃ x, prior x ∧ conflict x newClaim

theorem reassertion {A : Type} (conflict : A → A → Prop) :
    (∀ x y, conflict x y → Blocks conflict (fun z => z = y) x) ↔
    ∀ x y, conflict x y → conflict y x := by
  constructor
  · intro h x y e
    obtain ⟨_,rfl,p⟩ := h x y e
    exact p
  · exact fun h x y e => ⟨y,rfl,h x y e⟩

/- Reasons for Logic, ch. 2 p. 79. Γ,A ⊩ B coded by a predicate
   updated with one disjunct. CT is the single-cut instance. -/
def Add {F : Type} (g : F → Prop) (x y : F) := g y ∨ y = x

def Containment {F : Type} (r : (F → Prop) → F → Prop) :=
  ∀ g x, g x → r g x
def DD {F : Type} (r : (F → Prop) → F → Prop) (arr : F → F → F) :=
  ∀ g x y, r g (arr x y) ↔ r (Add g x) y
def CT {F : Type} (r : (F → Prop) → F → Prop) :=
  ∀ g x y, r g x → r (Add g x) y → r g y

theorem weakening {F : Type} (r : (F → Prop) → F → Prop) (arr : F → F → F)
    (co : Containment r) (dd : DD r arr) (ct : CT r) :
    ∀ g x y, r g x → r (Add g y) x := by
  intro g x y h
  have seed : r (Add (Add g x) y) x := co _ _ (.inl (.inr rfl))
  have codified := (dd (Add g x) y x).mpr seed
  exact (dd g y x).mp (ct g x (arr y x) h codified)

theorem definiteCost {F : Type} (r : (F → Prop) → F → Prop) (arr : F → F → F)
    (co : Containment r) (dd : DD r arr) (g : F → Prop) (x y : F)
    (good : r g x) (defeated : ¬r (Add g y) x) : ¬CT r :=
  fun cut => defeated (weakening r arr co dd cut g x y good)

/- ch. 5. Keep arbitrary premise AND conclusion additions. -/
def Join {F : Type} (p q : F → Prop) := fun x => p x ∨ q x
def Robust {F : Type} (ok : (F → Prop) → (F → Prop) → Prop)
    (p c u v : F → Prop) := ok (Join p u) (Join c v)

theorem transport {F : Type} (ok : (F → Prop) → (F → Prop) → Prop)
    (p c q d : F → Prop)
    (same : ∀ x y, Robust ok p c x y ↔ Robust ok q d x y) (a b x y : F → Prop) :
    Robust ok (Join p a) (Join c b) x y ↔ Robust ok (Join q a) (Join d b) x y := by
  have assoc (l m n : F → Prop) : Join (Join l m) n = Join l (Join m n) :=
    funext fun _ => propext or_assoc
  unfold Robust
  rw [assoc,assoc,assoc,assoc]
  exact same (Join a x) (Join b y)

/- Test a change of conversational rule: reinspect ALL pairs of
   commitments after each move, not just objections to the latest move. -/
def Objection {X : Type} (bar : X → X → Prop) (g : X → Prop) :=
  ∃ x y, g x ∧ g y ∧ bar x y

theorem reconsider {X : Type} (bar : X → X → Prop) (x y : X) (h : bar x y) :
    Objection bar (fun a => a = x ∨ a = y) ∧
    Objection bar (fun a => a = y ∨ a = x) :=
  ⟨⟨x,y,Or.inl rfl,Or.inr rfl,h⟩,⟨x,y,Or.inr rfl,Or.inl rfl,h⟩⟩

/- Hlobil, ch. 4 Prop. 53. possible(fuse s t) → possible s
   in the relevant direction. A fully quantified test suite contains
   the singleton selecting each old fused state. -/
theorem downward {S : Type} (possible : S → Prop) (fuse : S → S → S) :
    (∀ s t, possible (fuse s t) → possible s) ↔
      ∀ group : S → Prop, (∀ s, group s → ¬possible s) →
        ∀ s t, group s → ¬possible (fuse s t) := by
  constructor
  · exact fun sub _ bad s t m allowed => bad s m (sub s t allowed)
  · intro rule s t st
    apply Classical.byContradiction
    intro n
    exact rule (fun x => x = s) (by rintro _ rfl; exact n) s t rfl st

/- Substitution in ordinary extensional sentential frames. -/
theorem walking {A : Type} (franklin inventor : A) (idProof : franklin = inventor)
    (walk move : A → Prop) (step : ∀ x, walk x → move x)
    (fails : ∃ x, move x ∧ ¬ walk x) :
    (∀ f : A → Prop, f franklin ↔ f inventor) ∧
    (∀ x, walk x → move x) ∧ ¬ (∀ x, move x → walk x) := by
  obtain ⟨x,m,n⟩ := fails
  exact ⟨by rw [idProof]; exact fun _ => Iff.rfl,step,fun h => n (h x m)⟩

/- A precedent test is answerable to earlier decisions on the part
   of the record it recognizes as authoritative. -/
def Answerable {X : Type} (prior verdict newRule : X → Prop) :=
  ∀ x, prior x → (newRule x ↔ verdict x)

theorem precedent {X : Type} (prior verdict : X → Prop) (fresh : X) (openCase : ¬prior fresh) :
    ∃ yes no : X → Prop, Answerable prior verdict yes ∧
      Answerable prior verdict no ∧ yes fresh ∧ ¬ no fresh := by
  refine ⟨fun x => verdict x ∨ x = fresh,fun x => verdict x ∧ prior x,
    ?_,?_,Or.inr rfl,fun h => openCase h.2⟩
  · intro x h
    exact ⟨fun p => p.elim id (fun e => False.elim (openCase (e ▸ h))), Or.inl⟩
  · exact fun _ h => ⟨And.left, fun v => ⟨v,h⟩⟩

/- Between Saying and Doing, Lecture 5, Appendix 1.
   Predicates on sentences represent sets. Use arbitrary test batches;
   the printed multiple-conclusion clause is for finite succedents. -/
abbrev Batch (F : Type) := F → Prop
def Sub {F : Type} (x y : Batch F) := ∀ p, x p → y p
def NoItems {F : Type} : Batch F := fun _ => False
def One {F : Type} (a : F) : Batch F := fun b => b = a
def Persists {F : Type} (bad : Batch F → Prop) :=
  ∀ x y, Sub x y → bad x → bad y

def Consequence {F : Type} (bad : Batch F → Prop) (x y : Batch F) :=
  ∀ z, (∀ a, y a → bad (Add z a)) → bad (Join z x)

theorem spread {F : Type} (bad : Batch F → Prop) (up : Persists bad)
    (x y u v : Batch F) (step : Consequence bad x y) :
    Consequence bad (Join x u) (Join y v) := by
  intro z coll
  have base := step z (fun p h => coll p (.inl h))
  exact up _ _ (fun _ => Or.imp_right Or.inl) base

theorem mixing {F : Type} (bad : Batch F → Prop) (up : Persists bad)
    (x y u v : Batch F) (q : F) (first : Consequence bad x (Add y q))
    (second : Consequence bad (Add u q) v) :
    Consequence bad (Join x u) (Join y v) := by
  intro z fails
  have badQ := second z (fun b h => fails b (.inr h))
  have augmented : ∀ a, Add y q a → bad (Add (Join z u) a) := by
    intro a h
    cases h with
    | inl h' =>
      exact up _ _ (fun _ => Or.imp_left Or.inl) (fails a (.inl h'))
    | inr h' =>
      subst a
      apply up _ _ _ badQ
      rintro p (hz|hu|e)
      · exact .inl (.inl hz)
      · exact .inl (.inr hu)
      · exact .inr e
  apply up _ _ _ (first (Join z u) augmented)
  rintro p ((hz|hu)|hx)
  · exact .inl hz
  · exact .inr (.inr hu)
  · exact .inr (.inl hx)

/- p.141 quantifies over finite pairs. On ℕ, finite subsets are
   bounded. This atomic test makes the finite restriction substantive
   (sets containing 0 are already bad), without any logical operators. -/
def BoundedBatch (x : Batch Nat) := ∃ n, ∀ k, x k → k ≤ n
def FiniteUp (bad : Batch Nat → Prop) :=
  ∀ x y, BoundedBatch x → BoundedBatch y → Sub x y → bad x → bad y
def Unusual (x : Batch Nat) := x 0 ∨ (¬ x 1 ∧ ∀ n, x (n+2))

theorem finiteCaveat :
    FiniteUp Unusual ∧ Unusual (One 0) ∧
    Consequence Unusual (One 2) (One 2) ∧
    ¬Consequence Unusual (Add (One 2) 1) (One 2) := by
  refine ⟨?_,.inl rfl,fun z h => h 2 rfl,?_⟩
  · rintro x y ⟨n,b⟩ _ s (z|beyond)
    · exact Or.inl (s 0 z)
    · have contra := b (n+2) (beyond.2 n)
      omega
  · intro h
    let z := fun n : Nat => 2 < n
    have atTwo : Unusual (Add z 2) := by
      right
      refine ⟨by simp only [Add,z]; omega,fun n => by simp only [Add,z]; omega⟩
    have wrong := h z (by rintro a (rfl : a = 2); exact atTwo)
    cases wrong with
    | inl hz => exact (show ¬ (2 < (0:Nat) ∨ 0 = (2:Nat) ∨ 0 = (1:Nat)) by decide) hz
    | inr other => exact other.1 (Or.inr (Or.inr rfl))

/- A possible extra convention for moving from finite to arbitrary
   sets. It is imposed on neither all reason relations nor all texts. -/
theorem witnessExtension {F : Type} (small : Batch F → Prop) (bad : Batch F → Prop)
    (locality : ∀ x, bad x ↔ ∃ y, small y ∧ Sub y x ∧ bad y) :
    Persists bad := by
  intro x z xz bx
  obtain ⟨y,fin,yx,by'⟩ := (locality x).mp bx
  exact (locality z).mpr ⟨y,fin,fun a e => xz a (yx a e),by'⟩

def Forces {F : Type} (bad : Batch F → Prop) (x : Batch F) (a : F) :=
  ∀ z, bad (Add z a) → bad (Join z x)

def LI {F : Type} (bad : Batch F → Prop) (box : F → F) :=
  ∀ x p, bad (Add x (box p)) ↔
    bad x ∨ ∃ y, ¬ bad (Join x y) ∧ ¬ Forces bad y p

theorem collapseBox {F : Type} (bad : Batch F → Prop) (box : F → F)
    (up : Persists bad) (introBox : LI bad box) (x : Batch F) (a : F) :
    bad (Add x (box a)) ↔ bad x ∨ ¬ Forces bad NoItems a := by
  rw [introBox]
  constructor
  · rintro (bx|⟨y,_,h⟩)
    · exact .inl bx
    · right
      intro taut
      apply h
      intro z zbad
      apply up _ _ _ (taut z zbad)
      rintro b (e|e)
      · exact .inl e
      · contradiction
  · rintro (bx|invalid)
    · exact .inl bx
    · by_cases b : bad x
      · exact .inl b
      right
      refine ⟨NoItems,fun k => b (up _ _ ?_ k),invalid⟩
      rintro p (yes|no)
      · exact yes
      · contradiction

theorem modalT {F : Type} (bad : Batch F → Prop) (box : F → F)
    (up : Persists bad) (introBox : LI bad box) (a : F) :
    Forces bad (One (box a)) a := by
  intro z conflict
  apply (collapseBox bad box up introBox z a).mpr
  by_cases valid : Forces bad NoItems a
  · left
    apply up _ _ _ (valid z conflict)
    rintro _ (e|e)
    · exact e
    · contradiction
  · exact .inr valid

theorem necessitate {F : Type} (bad : Batch F → Prop) (box : F → F)
    (up : Persists bad) (introBox : LI bad box) (a : F)
    (valid : Forces bad NoItems a) : Forces bad NoItems (box a) := by
  intro z boxed
  have base := ((collapseBox bad box up introBox z a).mp boxed).resolve_right
    (fun n => n valid)
  exact up _ _ (fun _ h => .inl h) base

/- 2025 Pufendorf Lectures p.97 n.50. Internal consequence and
   two external consequence relations. The direction is A → B. -/
abbrev Seq (F : Type) := Batch F → Batch F → Prop
def PreRole {F : Type} (r : Seq F) (a b : F) :=
  ∀ g d, r (Add g b) d → r (Add g a) d
def EndRole {F : Type} (r : Seq F) (a b : F) :=
  ∀ g d, r g (Add d a) → r g (Add d b)

def Internal {F : Type} (r : Seq F) (a b : F) :=
  r (Add NoItems a) (Add NoItems b)

def MixCut {F : Type} (r : Seq F) :=
  ∀ x y u v p, r x (Add y p) → r (Add u p) v → r (Join x u) (Join y v)

theorem roles {F : Type} (r : Seq F) (refl : ∀ p, Internal r p p)
    (cut : MixCut r) (a b : F) :
    (PreRole r a b ↔ Internal r a b) ∧ (EndRole r a b ↔ Internal r a b) := by
  have left (p : F) (g : Batch F) : Join (Add NoItems p) g = Add g p := by
    funext w
    simp [Join,Add,NoItems,or_comm]
  have right (p : F) (g : Batch F) : Join g (Add NoItems p) = Add g p := by
    funext w
    simp [Join,Add,NoItems]
  have l0 (g : Batch F) : Join NoItems g = g := by
    funext w
    simp [Join,NoItems]
  have r0 (g : Batch F) : Join g NoItems = g := by
    funext w
    simp [Join,NoItems]
  constructor
  · constructor
    · exact fun h => h NoItems (Add NoItems b) (refl b)
    · intro h g d s
      have t := cut (Add NoItems a) NoItems g d b h s
      rwa [left a g,l0 d] at t
  · constructor
    · exact fun h => h (Add NoItems a) NoItems (refl a)
    · intro h g d s
      have t := cut g d NoItems (Add NoItems b) a s h
      rwa [r0 g,right b d] at t

/- A two-object model. One donkey and one other mammal. -/
def Animals : Seq (Bool → Prop) := fun g d =>
    ∀ x, (∀ p, g p → p x) → ∃ p, d p ∧ p x

theorem pedro :
    let donkey := fun x : Bool => x = true
    let mammal := fun _ : Bool => True
    PreRole Animals donkey mammal ∧ EndRole Animals donkey mammal ∧
    ¬PreRole Animals mammal donkey ∧ ¬EndRole Animals mammal donkey := by
  intro donkey mammal
  have self : Internal Animals donkey donkey := fun x h =>
    ⟨donkey,Or.inr rfl,h donkey (.inr rfl)⟩
  have all : Internal Animals mammal mammal :=
    fun _ _ => ⟨mammal,Or.inr rfl,trivial⟩
  have fails : ¬ Internal Animals mammal donkey := by
    intro h
    have ok : ∀ p, Add NoItems mammal p → p false := by
      rintro p (e|rfl)
      · contradiction
      · trivial
    obtain ⟨p,hp,x⟩ := h false ok
    cases hp with
    | inl e => contradiction
    | inr e => subst p; contradiction
  refine ⟨?_,?_,fun h => fails (h NoItems (Add NoItems donkey) self),
    fun h => fails (h (Add NoItems mammal) NoItems all)⟩
  · intro g d h x holds
    apply h x
    rintro p (hp|rfl)
    · exact holds p (.inl hp)
    · trivial
  · intro g d h x holds
    obtain ⟨p,hp,px⟩ := h x holds
    cases hp with
    | inl hd => exact ⟨p,.inl hd,px⟩
    | inr _ => exact ⟨mammal,.inr rfl,trivial⟩

/- Strict/tolerant truth on strong Kleene values. The tests here
   concern truth values at ONE valuation, not the conic model theorem. -/
inductive Val where
  | low | mid | high
  deriving DecidableEq
def Strict (a : Val) := a = .high
def Tolerant (a : Val) := a ≠ .low

def ST : Seq Val := fun g d => (∀ p, g p → Strict p) → ∃ q, d q ∧ Tolerant q
theorem three {a b : Val} :
    (Internal ST a b ↔ (Strict a → Tolerant b)) ∧
    (PreRole ST a b ↔ (Strict a → Strict b)) ∧
    (EndRole ST a b ↔ (Tolerant a → Tolerant b)) := by
  have solo (p : Val) (s : Strict p) : ∀ q, Add NoItems p q → Strict q := by
    rintro _ (h|rfl)
    · contradiction
    · exact s
  have out (p : Val) (h : ∃ q, Add NoItems p q ∧ Tolerant q) : Tolerant p := by
    obtain ⟨q,hq,t⟩ := h
    cases hq with
    | inl z => contradiction
    | inr e => exact e ▸ t
  refine ⟨⟨fun i s => out b (i (solo a s)),fun h s =>
    ⟨b,.inr rfl,h (s a (.inr rfl))⟩⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro r sa
    apply Classical.byContradiction
    intro n
    have bad : ST (Add NoItems b) NoItems := fun h => False.elim (n (h b (.inr rfl)))
    obtain ⟨_,absurdItem,_⟩ := r NoItems NoItems bad (solo a sa)
    exact absurdItem
  · intro h g d r s
    apply r
    rintro x (hg|rfl)
    · exact s x (.inl hg)
    · exact h (s a (.inr rfl))
  · intro r ta
    have yes : ST NoItems (Add NoItems a) := fun _ => ⟨a,.inr rfl,ta⟩
    exact out b (r NoItems NoItems yes (fun _ n => False.elim n))
  · intro h g d r s
    obtain ⟨x,hx,t⟩ := r s
    cases hx with
    | inl e => exact ⟨x,.inl e,t⟩
    | inr e => exact ⟨b,.inr rfl,h (e ▸ t)⟩

theorem gap :
    (∀ a, Internal ST a a) ∧ ¬ MixCut ST ∧
    Internal ST .high .mid ∧ ¬ PreRole ST .high .mid ∧ EndRole ST .high .mid ∧
    Internal ST .mid .low ∧ PreRole ST .mid .low ∧ ¬ EndRole ST .mid .low := by
  have refl (a : Val) : Internal ST a a :=
    three.1.mpr (by rintro rfl; exact by unfold Tolerant; decide)
  have h : Internal ST .high .mid := three.1.mpr (fun _ => by unfold Tolerant; decide)
  have n : ¬PreRole ST .high .mid := fun pre =>
    Val.noConfusion (three.2.1.mp pre rfl)
  refine ⟨refl,fun cut => n ((roles ST refl cut .high .mid).1.mpr h),h,n,
    three.2.2.mpr (fun _ => by unfold Tolerant; decide),?_,?_,?_⟩
  · exact three.1.mpr (fun k => Val.noConfusion k)
  · exact three.2.1.mpr (fun k => Val.noConfusion k)
  · exact fun r => three.2.2.mp r (by unfold Tolerant; decide) rfl

def inverse : Val → Val
  | .low => .high
  | .mid => .mid
  | .high => .low

def both : Val → Val → Val
  | .low, _ | _, .low => .low
  | .high, x => x
  | .mid, _ => .mid
def eitherV (x y : Val) := inverse (both (inverse x) (inverse y))

theorem noncontradiction :
    (∀ x, Tolerant (inverse (both x (inverse x)))) ∧
    (∃ x, Tolerant x ∧ Tolerant (inverse x) ∧ ¬ Tolerant .low) ∧
    ¬ Strict (eitherV .mid (inverse .mid)) := by
  refine ⟨fun x => ?_,⟨.mid,?_,?_,?_⟩,?_⟩
  · cases x <;> unfold Tolerant <;> decide
  all_goals simp only [Tolerant,Strict] <;> decide

/- Truth and Assertibility, F4-F5. Old output conditions coincide but
   embedding separates the two. Test necessity of a distinguishing input. -/
theorem foresee {S A B : Type} (license : S → A) (aux : S → B)
    (form : S → S) (x y : S) (same : license x = license y)
    (diff : license (form x) ≠ license (form y)) :
    (¬∃ f : A → A, ∀ s, license (form s) = f (license s)) ∧
    ((∃ g : A → B → A, ∀ s, license (form s) = g (license s) (aux s)) → aux x ≠ aux y) := by
  constructor
  · rintro ⟨_,h⟩
    exact diff (by rw [h x,h y,same])
  · rintro ⟨_,h⟩ e
    exact diff (by rw [h x,h y,same,e])

/- Inference, Expression, and Induction. Old inference from input
   to output gained by introducing a new concept with two transitions.
   The condition on the right is purely about conservation. -/
def Conserves {S : Type} (old later : S → S → Prop) := ∀ x y, later x y → old x y

theorem novel {S : Type} (old : S → S → Prop) (applyTo follows : S → Prop) :
    Conserves old (fun x y => old x y ∨ applyTo x ∧ follows y) ↔
      ∀ x y, applyTo x → follows y → old x y := by
  constructor
  · exact fun h a b g c => h a b (Or.inr ⟨g,c⟩)
  · exact fun h a b v => v.elim id (fun z => h a b z.1 z.2)

/- Insights and Blindspots of Reliabilism. A numerical realization
   for the family of success thresholds k over k+1, k positive.
   Use one real barn, add two groups of facades and one of barns. -/
def Enough (k real fake : Nat) := k * fake ≤ real

theorem barns (k : Nat) (pos : 0 < k) :
    Enough k 1 0 ∧ ¬ Enough k 1 2 ∧ Enough k (k*2) 2 ∧ ¬Enough k (k*2) 3 ∧
    1 < k*2 := by
  unfold Enough
  omega

/- Making It Explicit, pp.605-6. In the two tests, distinguish
   both the agents and the kinds of status. -/
theorem outside {P C : Type} (s : Score P C) (me witness : P) (p silent : C)
    (moore : ∀ a, s.entitled a me p → ¬ s.entitled a me silent)
    (grants : s.entitled me witness p ∧ s.entitled me witness silent) :
    witness ≠ me ∧ ¬ (∀ a x, s.entitled a x p → ¬ s.entitled a x silent) := by
  constructor
  · rintro rfl
    exact moore _ grants.1 grants.2
  · exact fun h => h me witness grants.1 grants.2

theorem selfReport {P C : Type} (s : Score P C) (a b : P) (p q avow : C)
    (linked : s.commit a b p ↔ s.commit a b avow)
    (bothHeld : s.commit a b p ∧ s.commit a b q)
    (blocksP : s.commit a b q → ¬s.entitled a b p)
    (blocksQ : s.commit a b p → ¬s.entitled a b q)
    (accurate : s.entitled a b avow) :
    s.commit a b avow ∧ ¬s.entitled a b p ∧ ¬s.entitled a b q ∧
    ¬(s.entitled a b avow → s.entitled a b p) :=
  ⟨linked.mp bothHeld.1,blocksP bothHeld.2,blocksQ bothHeld.1,
    fun h => blocksP bothHeld.2 (h accurate)⟩

/- Preferences and commitments. Fix time, background, and a single
   strict scalar ranking of outcomes. No assumption that all commitments
   made verbally constitute such a ranking. -/
theorem cycle {X : Type} (a b c : X) :
    ¬ ∃ u : X → Nat, u b < u a ∧ u c < u b ∧ u a < u c := by
  rintro ⟨_,h,k,m⟩
  exact Nat.lt_irrefl _ (Nat.lt_trans k (Nat.lt_trans h m))

def Performable {S : Type} (p q : S → Prop) := ∃ s, p s ∧ q s

theorem ten {S : Type} (airport river : S → Prop) (x y : S)
    (fly : airport x) (row : river y) (far : ∀ s, airport s → ¬river s) :
    x ≠ y ∧ (∃ z, airport z) ∧ (∃ z, river z) ∧ ¬ Performable airport river := by
  refine ⟨?_,⟨x,fly⟩,⟨y,row⟩,fun ⟨s,u,v⟩ => far s u v⟩
  rintro rfl
  exact far _ fly row

/- Units of account for incompatible features. Given different
   anchors, the opposition rule alone permits both reports. -/
def TwoFeatures {U : Type} (x y : U) :=
  ∃ p q : U → Prop, (∀ z, p z → ¬q z) ∧ p x ∧ q y

theorem triangle {T U : Type} (anchor : T → U) (here that : T) :
    TwoFeatures (anchor here) (anchor that) ↔ anchor here ≠ anchor that := by
  constructor
  · rintro ⟨_,_,bar,h,t⟩ eq
    exact bar _ (eq ▸ h) t
  · exact fun e => ⟨fun x => x = anchor here,fun x => x = anchor that,
      fun _ l r => e (l.symm.trans r),rfl,rfl⟩

/- Leibniz and Degrees of Perception, authorial reconstruction,
   pp.468-470. Generate is taken here as direct succession. -/
def Develops {P C : Type} (gen : P → P → Prop) (content : P → Batch C) (x y : P) :=
  gen x y ∧ Sub (content x) (content y)

theorem carried {P C : Type} (gen : P → P → Prop) (c : P → Batch C)
    (x y z : P) (xy : Develops gen c x y) (yz : Develops gen c y z) :
    Sub (c x) (c z) ∧ (Develops gen c x z ↔ gen x z) := by
  have nested : Sub (c x) (c z) := fun p h => yz.2 p (xy.2 p h)
  exact ⟨nested,And.left,fun h => ⟨h,nested⟩⟩

theorem repeated {P C : Type} (gen : P → P → Prop) (c : P → Batch C)
    (x y z : P) (diff : ∃ a, c x a ∧ ¬ c y a) (same : ∀ a, c x a ↔ c z a)
    (next : gen x y) (apart : ¬gen x z) :
    gen x y ∧ ¬ Develops gen c x y ∧ Sub (c x) (c z) ∧ ¬ Develops gen c x z := by
  obtain ⟨a,h,m⟩ := diff
  exact ⟨next,fun d => m (d.2 a h),fun p t => (same p).mp t,fun d => apart d.1⟩

end Read.Brandom

namespace Scope.Brandom
open Read.Brandom

/-- 两位记分人都把相同的承诺和资格归给报告者，据此把第二位自己的认同换成第一位的认同。 -/
theorem altered_twoAssessors : ¬ (
    ∀ {A S : Type} (book : Score A S) (i j k : A) (x : S), (book.commit i k x ↔ book.commit j k x) → (book.entitled i k x ↔ book.entitled j k x) → TakesToKnow book i k x → (TakesToKnow book j k x ↔ book.endorse i x) ∧ (¬book.endorse j x → i ≠ j)) := by
  intro h
  let s : Score Bool Unit := ⟨fun _ _ _ => True,fun _ _ _ => True,fun i _ => i = true⟩
  have ex := h s true false true () Iff.rfl Iff.rfl ⟨trivial,trivial,rfl⟩
  exact Bool.false_ne_true (ex.1.mpr rfl).2.2

/-- 保留肯定与否定各有一个成分世界支持，把第三项改成还存在同一成分世界同时支持二者。 -/
theorem altered_superposition : ¬ (
    ∀ {W : Type} (a : W → Prop), (∃ w, a w) → (∃ w, ¬a w) → Plus a ∧ Plus (fun w => ¬a w) ∧ Plus (fun w => a w ∧ ¬a w) ∧ ¬Plus (fun _ : W => False)) := by
  intro h
  obtain ⟨_,yes,no⟩ := (h (fun x => x = true) ⟨true,rfl⟩ ⟨false,by decide⟩).2.2.1
  exact no yes

end Scope.Brandom
