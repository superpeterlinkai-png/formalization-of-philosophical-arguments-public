namespace Read.Brandom

/- Rescher and Brandom, pp. 10, 18–19. The two worlds in the example
   on p. 19 agree on ¬q but disagree on p. The connective is evaluated
   in each component before its result is lifted to the superposition. -/
inductive World where | first | second

def Plus (p : World → Prop) := p .first ∨ p .second

theorem superposition (p q : World → Prop)
    (first : p .first ∧ ¬ q .first) (second : ¬ p .second ∧ ¬ q .second) :
    Plus p ∧ Plus (fun w => ¬ p w) ∧ ¬ Plus (fun w => p w ∧ ¬ p w) ∧
    Plus (fun w => p w → q w) ∧ ¬ Plus q ∧
    (∀ a b : World → Prop, Plus (fun w => a w ∧ (a w → b w)) → Plus b) := by
  refine ⟨.inl first.1, .inr second.1, ?_, .inr (fun h => False.elim (second.1 h)),
    fun h => h.elim first.2 second.2, ?_⟩
  · rintro (⟨h,n⟩ | ⟨h,n⟩) <;> exact n h
  · intro a b h
    exact h.imp (fun x => x.2 x.1) (fun x => x.2 x.1)

/- Making It Explicit ch. 3. These are *attitudes* recorded by a
   scorekeeper, not an inventory of what really is the case. -/
structure Score (Person Claim : Type) where
  commit : Person → Person → Claim → Prop
  entitled : Person → Person → Claim → Prop
  endorse : Person → Claim → Prop

def TakesToKnow {P C : Type} (s : Score P C) (a b : P) (p : C) :=
  s.commit a b p ∧ s.entitled a b p ∧ s.endorse a p

/- Ch. 4, pp. 202–204. If two assessors both attribute the
   commitment and the entitlement, agreement about knowledge is
   equivalent to agreement in undertaking the commitment themselves. -/
theorem twoAssessors {P C : Type} (s : Score P C) (a d b : P) (p : C)
    (first : s.commit a b p ∧ s.entitled a b p)
    (second : s.commit d b p ∧ s.entitled d b p) :
    (TakesToKnow s a b p ↔ TakesToKnow s d b p) ↔ (s.endorse a p ↔ s.endorse d p) := by
  constructor
  · intro h
    exact ⟨fun e => (h.mp ⟨first.1,first.2,e⟩).2.2,
      fun e => (h.mpr ⟨second.1,second.2,e⟩).2.2⟩
  · intro h
    exact ⟨fun k => ⟨second.1,second.2,h.mp k.2.2⟩,
      fun k => ⟨first.1,first.2,h.mpr k.2.2⟩⟩

/- Ch. 3, p. 192. The route is assessed from a's perspective.
   A condition on b's authority can obstruct c's inheritance even
   when c has no commitment conflicting with the report itself. -/
def Clears {P C : Type} (s : Score P C) (conflict : C → C → Prop)
    (a c : P) (q : C) := ∀ u, s.commit a c u → ¬ conflict u q

def Route {P C : Type} (s : Score P C) (conflict : C → C → Prop)
    (needs : C → Prop) (a b c : P) (p : C) :=
  s.entitled a b p ∧ Clears s conflict a c p ∧
    ∀ q, needs q → Clears s conflict a c q

theorem obstruction {P C : Type} (s : Score P C) (clash : C → C → Prop)
    (needs : C → Prop) (a b c : P) (p q u : C)
    (reporter : s.entitled a b p) (direct : Clears s clash a c p)
    (needed : needs q) (listener : s.commit a c u) (bar : clash u q) :
    s.entitled a b p ∧ Clears s clash a c p ∧ ¬ Route s clash needs a b c p := by
  exact ⟨reporter,direct,fun path => path.2.2 q needed u listener bar⟩

theorem window {P C : Type} (s : Score P C) (clash : C → C → Prop)
    (needs : C → Prop) (judge source listener : P) (colour plain tinted : C)
    (report : s.entitled judge source colour) (direct : Clears s clash judge listener colour)
    (condition : needs plain) (conflict : clash tinted plain)
    (view : s.endorse judge plain) (clear : Clears s clash judge judge plain)
    (attributed : s.commit judge listener tinted) :
    s.endorse judge plain ∧ ¬ s.commit judge judge tinted ∧
    s.entitled judge source colour ∧ Clears s clash judge listener colour ∧
    ¬ Route s clash needs judge source listener colour :=
  ⟨view,fun h => clear tinted h conflict,
    obstruction s clash needs judge source listener colour plain tinted
      report direct condition attributed conflict⟩

/- Ch. 3, pp. 175–177. A finite vindication may change the
   interlocutor while keeping the content, or change the content
   while keeping the interlocutor. A justified challenge defeats
   the default for the same claim by the same interlocutor. -/
inductive Credit {P C : Type} (initial challenged : P → C → Prop)
    (defer : P → P → C → Prop) (infer : P → C → C → Prop) : P → C → Nat → Nat → Prop
  | standing {a p} : initial a p → ¬ challenged a p → Credit initial challenged defer infer a p 0 0
  | communication {a b p n m} : Credit initial challenged defer infer a p n m →
      defer b a p → Credit initial challenged defer infer b p (n+1) m
  | justification {a p q n m} : Credit initial challenged defer infer a p n m →
      infer a p q → Credit initial challenged defer infer a q n (m+1)

theorem provenance {P C : Type} (initial challenged : P → C → Prop)
    (defer : P → P → C → Prop) (infer : P → C → C → Prop)
    (a : P) (p : C) (n m : Nat) (record : Credit initial challenged defer infer a p n m) :
    ∃ b q, initial b q ∧ ¬ challenged b q ∧ (n = 0 → a = b) ∧ (m = 0 → p = q) := by
  induction record with
  | standing i h => exact ⟨_,_,i,h,fun _ => rfl,fun _ => rfl⟩
  | communication _ _ ih =>
    obtain ⟨b,q,i,h,_,same⟩ := ih
    exact ⟨b,q,i,h,fun z => False.elim (Nat.noConfusion z),same⟩
  | justification _ _ ih =>
    obtain ⟨b,q,i,h,same,_⟩ := ih
    exact ⟨b,q,i,h,same,fun z => False.elim (Nat.noConfusion z)⟩

/- Ch. 8, pp. 505–507. One elementary substitution in a report.
   Both licenses are recorded by the ascriber. The first is
   undertaken, the second attributed to the target. -/
def About {T : Type} (trust : T → Prop) (license : T → T → Prop) (name : T) :=
  ∃ t, trust t ∧ license t name

theorem counsel {T : Type} (trust : T → Prop) (own attributed : T → T → Prop)
    (witness liar : T) (report : trust witness) (identification : own witness liar) :
    About trust own liar ∧
    (attributed witness liar → About trust attributed liar) ∧
    (¬ About trust attributed liar ↔ ∀ t, trust t → ¬ attributed t liar) := by
  refine ⟨⟨witness,report,identification⟩,fun h => ⟨witness,report,h⟩,?_⟩
  exact ⟨fun no t h e => no ⟨t,h,e⟩,fun block ⟨t,h,e⟩ => block t h e⟩

/- Lecture 2, appendix, pp. 61–63. A context records the speaker,
   time, and place. The referents of the immediate observational
   and practical indexicals are the corresponding context indices. -/
theorem lecture {Context : Type} (observed intended : Context → Context)
    (sameObservation : ∀ c, observed c = c) (sameAction : ∀ c, intended c = c)
    (plan notice intend act : Context → Prop)
    (mature : ∀ c, plan c → notice c → intend c)
    (here : Context) (prior : plan here) :
    observed here = intended here ∧
    (notice (observed here) → intend (intended here)) ∧
    ((intend here → act here) → ¬ act here → ¬ notice (observed here)) ∧
    (notice (observed here) → ¬ act here →
      intend (intended here) ∧ ¬ (intend here → act here)) := by
  rw [sameObservation here,sameAction here]
  have now := mature here prior
  exact ⟨rfl,now, fun go miss seen => miss (go (now seen)),
    fun seen miss => ⟨now seen, fun go => miss (go (now seen))⟩⟩

/- 2026, p. 27. A functional sample can come from the language of
   the describing speaker, outside the domain under discussion. -/
theorem german {Token Role : Type} (job : Token → Role)
    (inside english : Token → Prop) (sample word : Token)
    (isEnglish : english sample) (none : ∀ t, inside t → ¬ english t)
    (occurs : inside word) (plays : job word = job sample) :
    ¬ inside sample ∧ (∃ x, inside x ∧ job x = job sample) ∧
    (∀ x, inside x → (job x = job sample ↔ job x = job word)) := by
  refine ⟨fun here => none sample here isEnglish,⟨word,occurs,plays⟩,?_⟩
  intro x _
  rw [plays]

/- Reasons for Logic, ch. 1: direction of entitlement-preclusion
   versus incompatibility of joint entitlements. -/
def Bars {S : Type} (holds qualified : S → Prop) := ∀ s, holds s → ¬ qualified s

theorem asymmetry {S : Type} (a b ea eb : S → Prop) (forward : Bars a eb) :
    ((∀ s, ea s → a s) → ∀ s, ¬ (ea s ∧ eb s)) ∧
    ((∀ s, ¬ (ea s ∧ eb s)) → (Bars b ea ↔ ∀ s, b s → ¬ eb s → ¬ ea s)) := by
  refine ⟨fun undertakes s h => forward s (undertakes s h.1) h.2,?_⟩
  intro apart
  exact ⟨fun rev s hb _ => rev s hb,fun rest s hb ha =>
    rest s hb (fun e => apart s ⟨ha,e⟩) ha⟩

def Blocks {A : Type} (conflict : A → A → Prop) (prior : A → Prop) (newClaim : A) :=
  ∃ x, prior x ∧ conflict x newClaim

theorem reassertion {A : Type} (conflict : A → A → Prop)
    (x y : A) (bar : conflict x y) :
    Blocks conflict (fun z => z = x) y ∧
    (Blocks conflict (fun z => z = y) x ↔ conflict y x) ∧
    ((∀ u v, Blocks conflict (fun z => z = u) v → Blocks conflict (fun z => z = v) u) ↔
     ∀ u v, conflict u v → conflict v u) := by
  have one (u v : A) : Blocks conflict (fun z => z = u) v ↔ conflict u v := by
    refine ⟨?_,fun h => ⟨u,rfl,h⟩⟩
    rintro ⟨_,rfl,h⟩
    exact h
  refine ⟨(one x y).mpr bar,one y x,?_⟩
  exact ⟨fun reply u v h => (one v u).mp (reply u v ((one u v).mpr h)),
    fun symm u v h => (one v u).mpr (symm u v ((one u v).mp h))⟩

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

/- Definition 63 takes the intersection over a family of candidates.
   Here we append a fixed pair of contexts to each of its members. -/
def Range {F : Type} (ok : (F → Prop) → (F → Prop) → Prop)
    (family : (F → Prop) → (F → Prop) → Prop) (x y : F → Prop) :=
  ∀ p c, family p c → Robust ok p c x y

def Extend {F : Type} (family : (F → Prop) → (F → Prop) → Prop)
    (a b p c : F → Prop) := ∃ u v, family u v ∧ p = Join u a ∧ c = Join v b

theorem transport {F : Type} (ok h k : (F → Prop) → (F → Prop) → Prop)
    (same : ∀ x y, Range ok h x y ↔ Range ok k x y) (a b x y : F → Prop) :
    Range ok (Extend h a b) x y ↔ Range ok (Extend k a b) x y := by
  have assoc (l m n : F → Prop) : Join (Join l m) n = Join l (Join m n) :=
    funext fun _ => propext or_assoc
  have regroup (family : (F → Prop) → (F → Prop) → Prop) :
      Range ok (Extend family a b) x y ↔ Range ok family (Join a x) (Join b y) := by
    constructor
    · intro holds u v mem
      have r := holds (Join u a) (Join v b) ⟨u,v,mem,rfl,rfl⟩
      unfold Robust at r
      rw [assoc,assoc] at r
      exact r
    · rintro holds p c ⟨u,v,mem,rfl,rfl⟩
      unfold Robust
      rw [assoc,assoc]
      exact holds u v mem
  exact (regroup h).trans ((same _ _).trans (regroup k).symm)

/- Ch. 1, p. 52. Reassess the entire set of commitments. -/
def Objection {X : Type} (bar : X → X → Prop) (g : X → Prop) :=
  ∃ y, g y ∧ Blocks bar g y

theorem reconsider {X : Type} (bar : X → X → Prop) (g d : X → Prop)
    (same : ∀ a, g a ↔ d a) :
    (∀ a, Blocks bar g a ↔ Blocks bar d a) ∧ (Objection bar g ↔ Objection bar d) ∧
    (∀ x y, g x → g y → bar x y → Objection bar g ∧ Objection bar d ∧
      (¬ bar y x → ¬ Blocks bar (fun z => z = y) x)) := by
  have point (a : X) : Blocks bar g a ↔ Blocks bar d a := by
    constructor
    · rintro ⟨x,h,b⟩
      exact ⟨x,(same x).mp h,b⟩
    · rintro ⟨x,h,b⟩
      exact ⟨x,(same x).mpr h,b⟩
  have all : Objection bar g ↔ Objection bar d := by
    constructor
    · rintro ⟨x,h,b⟩
      exact ⟨x,(same x).mp h,(point x).mp b⟩
    · rintro ⟨x,h,b⟩
      exact ⟨x,(same x).mpr h,(point x).mpr b⟩
  refine ⟨point,all,?_⟩
  intro x y hx hy blocked
  have initial : Objection bar g := ⟨y,hy,x,hx,blocked⟩
  exact ⟨initial,all.mp initial,fun no h => no ((reassertion bar x y blocked).2.1.mp h)⟩

/- Hlobil, ch. 4, pp. 176–179, 201. A presentation is a pair of
   premise and conclusion sets. The forward direction only requires
   that each resulting state has an old state as a part. The converse
   uses Assumption 39 to name states by individual sentences. -/
def TMValid {S C : Type} (possible : S → Prop) (states : C → S → Prop) (c : C) :=
  ∀ s, states c s → ¬ possible s

theorem downward {S C : Type} (possible : S → Prop) (fuse : S → S → S)
    (states : C → S → Prop) (append : C → C → C)
    (part : ∀ c d v, states (append c d) v → ∃ s t, states c s ∧ v = fuse s t)
    (express : ∀ s t, ∃ c d, (∀ v, states c v ↔ v = s) ∧
      (∀ v, states d v ↔ v = t) ∧ states (append c d) (fuse s t)) :
    (∀ s t, possible (fuse s t) → possible s) ↔
    (∀ c d, TMValid possible states c → TMValid possible states (append c d)) := by
  constructor
  · intro parts c d valid v hv
    obtain ⟨s,t,hs,rfl⟩ := part c d v hv
    exact fun ok => valid s hs (parts s t ok)
  · intro weaken s t ok
    obtain ⟨c,d,hc,_,both⟩ := express s t
    apply Classical.byContradiction
    intro impossible
    have valid : TMValid possible states c := fun v h => (hc v).mp h ▸ impossible
    exact weaken c d valid _ both ok

/- Making It Explicit, pp. 371–372. Terms are compared through the
   authorized two-way inferences, not by postulating identity. -/
def Interchange {T F : Type} (allowed : F → T → Prop) (a b : T) :=
  ∀ f, allowed f a ↔ allowed f b

theorem walking {T F : Type} (allowed : F → T → Prop)
    (postmaster franklin inventor : T) (walk move : F)
    (first : Interchange allowed postmaster franklin)
    (second : Interchange allowed franklin inventor)
    (step : ∀ t, allowed walk t → allowed move t)
    (proper : ∃ t, allowed move t ∧ ¬ allowed walk t) :
    Interchange allowed postmaster inventor ∧
    (allowed walk inventor → allowed move postmaster) ∧
    ¬ (∀ t, allowed move t → allowed walk t) := by
  have same : Interchange allowed postmaster inventor :=
    fun f => (first f).trans (second f)
  obtain ⟨t,go,notWalk⟩ := proper
  exact ⟨same,fun h => step _ ((same walk).mpr h),fun back => notWalk (back t go)⟩

/- A Hegelian Model of Legal Concept Determination, pp. 32–36.
   The judge selects precedents. One rationale must fit each
   selected case and the decision now being rendered. -/
def Account {Case Reason : Type} (fits : Reason → Case → Prop)
    (cited : Case → Prop) (r : Reason) :=
  ∀ c, cited c → fits r c

theorem precedent {Case Reason : Type} (fits : Reason → Case → Prop)
    (cited : Case → Prop) (present : Case) (later : Case → Prop)
    (recognize : later present) :
    (∀ r, Account fits (Add cited present) r ↔ Account fits cited r ∧ fits r present) ∧
    (∀ r, Account fits later r → fits r present ∧
      Account fits (fun c => cited c ∧ later c) r) := by
  constructor
  · intro r
    constructor
    · exact fun h => ⟨fun c chosen => h c (.inl chosen),h present (.inr rfl)⟩
    · rintro ⟨prior,now⟩ c (past|rfl)
      · exact prior c past
      · exact now
  · exact fun r h => ⟨h present recognize,fun c chosen => h c chosen.2⟩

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

/- p. 141. The printed axiom applies only to pairs of finite sets.
   Finite batches are generated by the empty set, singleton and union. -/
inductive FiniteBatch {F : Type} : Batch F → Prop
  | empty : FiniteBatch NoItems
  | one (p : F) : FiniteBatch (One p)
  | join {x y : Batch F} : FiniteBatch x → FiniteBatch y → FiniteBatch (Join x y)

def FiniteUp {F : Type} (bad : Batch F → Prop) :=
  ∀ x y, FiniteBatch x → FiniteBatch y → Sub x y → bad x → bad y

theorem finiteCaveat {F : Type} (bad : Batch F → Prop) (up : FiniteUp bad) (p q : F) :
    Consequence bad (One p) (One p) ∧
    (¬ Consequence bad (Add (One p) q) (One p) ↔
      ∃ z, ¬ FiniteBatch z ∧ bad (Add z p) ∧ ¬ bad (Join z (Add (One p) q))) := by
  have extend (z : Batch F) (fin : FiniteBatch z) :
      bad (Add z p) → bad (Join z (Add (One p) q)) :=
    up _ _ (.join fin (.one p)) (.join fin (.join (.one p) (.one q)))
      (fun _ => Or.imp_right Or.inl)
  refine ⟨fun z h => h p rfl,?_⟩
  constructor
  · intro failed
    apply Classical.byContradiction
    intro none
    apply failed
    intro z test
    have conflict := test p rfl
    apply Classical.byContradiction
    intro ok
    exact none ⟨z,fun fin => ok (extend z fin conflict),conflict,ok⟩
  · rintro ⟨z,_,conflict,ok⟩ good
    apply ok
    apply good z
    rintro a (rfl : a = p)
    exact conflict

/- A reading added for comparison: extend a finite incoherence
   relation by finite witnesses, preserving the finite judgements. -/
def ByWitness {F : Type} (bad : Batch F → Prop) (x : Batch F) :=
  ∃ y, FiniteBatch y ∧ Sub y x ∧ bad y

theorem witnessExtension {F : Type} (bad : Batch F → Prop) (up : FiniteUp bad) :
    (∀ x, FiniteBatch x → (ByWitness bad x ↔ bad x)) ∧
    Persists (ByWitness bad) ∧
    (∀ other, Persists other → (∀ x, FiniteBatch x → bad x → other x) →
      ∀ x, ByWitness bad x → other x) := by
  refine ⟨?_,?_,?_⟩
  · intro x fin
    constructor
    · rintro ⟨y,fy,sub,by'⟩
      exact up y x fy fin sub by'
    · exact fun bx => ⟨x,fin,fun _ h => h,bx⟩
  · rintro x z xz ⟨y,fin,yx,by'⟩
    exact ⟨y,fin,fun a e => xz a (yx a e),by'⟩
  · rintro other grows agree x ⟨y,fy,sub,by'⟩
    exact grows y x sub (agree y fy by')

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

/- Pedro might be a capybara: the first chapter supplies a ground
   for mammal without licensing donkey. Compare lecture 3, note 50. -/
theorem pedro {F : Type} (r : Seq F) (refl : ∀ p, Internal r p p)
    (cut : MixCut r) (donkey mammal capybara : F)
    (forward : Internal r donkey mammal)
    (other : Internal r capybara mammal) (notDonkey : ¬ Internal r capybara donkey) :
    PreRole r donkey mammal ∧ EndRole r donkey mammal ∧
    ¬ PreRole r mammal donkey ∧ ¬ EndRole r mammal donkey := by
  obtain ⟨pre,post⟩ := roles r refl cut donkey mammal
  have blocked : ¬ EndRole r mammal donkey :=
    fun h => notDonkey (h (Add NoItems capybara) NoItems other)
  have reverse := roles r refl cut mammal donkey
  exact ⟨pre.mpr forward,post.mpr forward,
    fun h => blocked (reverse.2.mpr (reverse.1.mp h)),blocked⟩

/- Strong Kleene values. The sequent test is local to a valuation
   on the given language. No closure of the language under arbitrary
   truth-value assignments is needed for the two role equivalences. -/
inductive Val where
  | low | mid | high
  deriving DecidableEq
def Strict (a : Val) := a = .high
def Tolerant (a : Val) := a ≠ .low

def ST {F : Type} (v : F → Val) : Seq F :=
  fun g d => (∀ p, g p → Strict (v p)) → ∃ q, d q ∧ Tolerant (v q)

theorem three {F : Type} (v : F → Val) (a b : F) :
    (Internal (ST v) a b ↔ (Strict (v a) → Tolerant (v b))) ∧
    (PreRole (ST v) a b ↔ (Strict (v a) → Strict (v b))) ∧
    (EndRole (ST v) a b ↔ (Tolerant (v a) → Tolerant (v b))) := by
  have solo (p : F) (s : Strict (v p)) : ∀ q, Add NoItems p q → Strict (v q) := by
    rintro _ (h|rfl)
    · contradiction
    · exact s
  have out (p : F) (h : ∃ q, Add NoItems p q ∧ Tolerant (v q)) : Tolerant (v p) := by
    obtain ⟨q,hq,t⟩ := h
    cases hq with
    | inl z => contradiction
    | inr e => exact e ▸ t
  refine ⟨⟨fun i s => out b (i (solo a s)),fun h s =>
    ⟨b,.inr rfl,h (s a (.inr rfl))⟩⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro r sa
    by_cases yes : v b = .high
    · exact yes
    have bad : ST v (Add NoItems b) NoItems := fun h => False.elim (yes (h b (.inr rfl)))
    obtain ⟨_,absurdItem,_⟩ := r NoItems NoItems bad (solo a sa)
    exact False.elim absurdItem
  · intro h g d r s
    apply r
    rintro x (hg|rfl)
    · exact s x (.inl hg)
    · exact h (s a (.inr rfl))
  · intro r ta
    have yes : ST v NoItems (Add NoItems a) := fun _ => ⟨a,.inr rfl,ta⟩
    exact out b (r NoItems NoItems yes (fun _ n => False.elim n))
  · intro h g d r s
    obtain ⟨x,hx,t⟩ := r s
    cases hx with
    | inl e => exact ⟨x,.inl e,t⟩
    | inr e => exact ⟨b,.inr rfl,h (e ▸ t)⟩

theorem gap {F : Type} (v : F → Val) (a b c : F)
    (high : v a = .high) (mid : v b = .mid) (low : v c = .low) :
    (∀ x, Internal (ST v) x x) ∧ ¬ MixCut (ST v) ∧
    Internal (ST v) a b ∧ ¬ PreRole (ST v) a b ∧ EndRole (ST v) a b ∧
    Internal (ST v) b c ∧ PreRole (ST v) b c ∧ ¬ EndRole (ST v) b c ∧
    ¬ Internal (ST v) a c := by
  have refl (x : F) : Internal (ST v) x x :=
    (three v x x).1.mpr (fun s f => Val.noConfusion (s.symm.trans f))
  have notHigh : ¬ Strict (v b) := fun h => Val.noConfusion (mid.symm.trans h)
  have notLow : Tolerant (v b) := fun h => Val.noConfusion (mid.symm.trans h)
  have ab := three v a b
  have bc := three v b c
  have h : Internal (ST v) a b := ab.1.mpr (fun _ => notLow)
  have n : ¬ PreRole (ST v) a b := fun pre => notHigh (ab.2.1.mp pre high)
  exact ⟨refl,fun cut => n ((roles (ST v) refl cut a b).1.mpr h),h,n,
    ab.2.2.mpr (fun _ => notLow),bc.1.mpr (fun s => False.elim (notHigh s)),
    bc.2.1.mpr (fun s => False.elim (notHigh s)),fun r => bc.2.2.mp r notLow low,
    fun ac => (three v a c).1.mp ac high low⟩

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
    ¬ (∀ x y, Tolerant x → Tolerant (inverse x) → Tolerant y) ∧
    ¬ (∀ x, Strict (eitherV x (inverse x))) ∧
    ¬ (∀ x g d, ST id g (Add d (both x (inverse x))) → ST id g d) ∧
    ¬ (∀ x g d, ST id (Add g (eitherV x (inverse x))) d → ST id g d) := by
  have middle : Tolerant .mid := by unfold Tolerant; decide
  refine ⟨fun x => ?_,fun explosion => explosion .mid .low middle middle rfl,?_,?_,?_⟩
  · cases x <;> unfold Tolerant <;> decide
  · intro excluded
    exact Val.noConfusion (show Val.mid = Val.high from excluded .mid)
  · intro drop
    have withMid : ST id NoItems (Add NoItems (both .mid (inverse .mid))) :=
      fun _ => ⟨.mid,.inr rfl,middle⟩
    obtain ⟨_,impossible,_⟩ := drop .mid NoItems NoItems withMid (fun _ no => False.elim no)
    exact impossible
  · intro drop
    have withMid : ST id (Add NoItems (eitherV .mid (inverse .mid))) NoItems :=
      fun h => False.elim (Val.noConfusion (show Val.mid = Val.high from h .mid (.inr rfl)))
    obtain ⟨_,impossible,_⟩ := drop .mid NoItems NoItems withMid (fun _ no => False.elim no)
    exact impossible

/- Truth and Assertibility, pp. 142–145. A frame holds all but
   one argument fixed. An embedded result can itself be embedded. -/
def Nest {S I : Type} (form : I → S → S) : List I → S → S
  | [], x => x
  | i :: is, x => form i (Nest form is x)

theorem foresee {S I A B : Type} (license : S → A) (aux : S → B)
    (form : I → S → S) (i : I) (x y : S) (same : license x = license y)
    (diff : license (form i x) ≠ license (form i y)) :
    (¬ ∃ g : A → A, ∀ s, license (form i s) = g (license s)) ∧
    ((∀ j, ∃ g : A → B → A, ∀ s, license (form j s) = g (license s) (aux s)) →
     aux x ≠ aux y ∧
     ((∀ j, ∃ f : B → A → B, ∀ s, aux (form j s) = f (aux s) (license s)) →
      ∀ frames u v, license u = license v → aux u = aux v →
       license (Nest form frames u) = license (Nest form frames v) ∧
       aux (Nest form frames u) = aux (Nest form frames v))) := by
  constructor
  · rintro ⟨g,h⟩
    exact diff (by rw [h x,h y,same])
  intro f4
  constructor
  · intro e
    obtain ⟨g,h⟩ := f4 i
    exact diff (by rw [h x,h y,same,e])
  · intro f5 frames u v sameA sameB
    induction frames with
    | nil => exact ⟨sameA,sameB⟩
    | cons j rest ih =>
      obtain ⟨g,h⟩ := f4 j
      obtain ⟨f,k⟩ := f5 j
      constructor
      · rw [Nest,Nest,h,h,ih.1,ih.2]
      · rw [Nest,Nest,k,k,ih.1,ih.2]

/- Inference, Expression, and Induction, pp. 275–277.
   What is at stake is a new transition between two old sentences.
   Composition is needed only across this particular application. -/
def Conserves {S : Type} (old : S → Prop) (before after : S → S → Prop) :=
  ∀ x y, old x → old y → after x y → before x y

theorem novel {S : Type} (old : S → Prop) (before after : S → S → Prop)
    (ground use result : S) (start : old ground) (finish : old result)
    (applyTerm : after ground use) (consequence : after use result)
    (bridge : after ground use → after use result → after ground result)
    (newStep : ¬ before ground result) :
    after ground result ∧ ¬ Conserves old before after := by
  have step := bridge applyTerm consequence
  exact ⟨step,fun conserved => newStep (conserved ground result start finish step)⟩

/- Insights and Blindspots of Reliabilism, pp. 11–13.
   Fix the report and the claim it would normally license. Compare
   the actual collateral premises, all true of the same perception. -/
def Stronger {X : Type} (a b : X → Prop) := ∀ x, a x → b x

theorem barns {X : Type} (licensed : (X → Prop) → Prop)
    (county state country : X → Prop) (here : X) (locality : county here)
    (within : Stronger county state) (national : Stronger state country)
    (facades : ¬ licensed county) (statewide : licensed state) (abroad : ¬ licensed country) :
    (county here ∧ state here ∧ country here) ∧
    ¬ (∀ u v, u here → Stronger u v → licensed v → licensed u) ∧
    ¬ (∀ u v, u here → Stronger u v → licensed u → licensed v) := by
  have located := within here locality
  exact ⟨⟨locality,located,national here located⟩,
    fun h => facades (h county state locality within statewide),
    fun h => abroad (h state country located national statewide)⟩

/- Making It Explicit, pp. 604–606. A semantic incompatibility
   precludes entitlement for any subject. A successful entailment
   must inherit all the incompatibilities of its consequent. -/
def Excludes {P C : Type} (s : Score P C) (q p : C) :=
  ∀ a b, s.commit a b q → ¬ s.entitled a b p

def Inherits {P C : Type} (s : Score P C) (p q : C) :=
  ∀ u, Excludes s u q → Excludes s u p

theorem outside {P C : Type} (s : Score P C) (me witness : P) (p avow silent : C)
    (denial : Excludes s silent avow)
    (moore : s.entitled me me p → ¬ s.entitled me me silent)
    (other : s.commit me witness silent ∧ s.entitled me witness silent ∧ s.entitled me witness p) :
    witness ≠ me ∧ ¬ Excludes s silent p ∧ ¬ Inherits s p avow := by
  have compatible : ¬ Excludes s silent p := fun h => h me witness other.1 other.2.2
  refine ⟨?_,compatible,fun step => compatible (step silent denial)⟩
  rintro rfl
  exact moore other.2.2 other.2.1

theorem selfReport {P C : Type} (s : Score P C) (a b : P) (p q avow : C)
    (linked : s.commit a b p ↔ s.commit a b avow)
    (bothHeld : s.commit a b p ∧ s.commit a b q)
    (blocksP : Excludes s q p) (blocksQ : Excludes s p q)
    (accurate : s.entitled a b avow) :
    s.commit a b avow ∧ ¬ s.entitled a b p ∧ ¬ s.entitled a b q ∧
    ¬ Excludes s q avow ∧ ¬ Inherits s avow p := by
  have compatible : ¬ Excludes s q avow := fun h => h a b bothHeld.2 accurate
  exact ⟨linked.mp bothHeld.1,blocksP a b bothHeld.2,blocksQ a b bothHeld.1,
    compatible,fun step => compatible (step q blocksP)⟩

/- What Do Expressions of Preference Express?, pp. 10–11, 36–37.
   Compare what is preferred prima facie with what can be retained
   on reflection in a transitive, asymmetric strict ordering. -/
theorem cycle {X : Type} (raw considered : X → X → Prop) (a b c : X)
    (ab : raw a b) (bc : raw b c) (ca : raw c a)
    (trans : ∀ x y z, considered x y → considered y z → considered x z)
    (strict : ∀ x y, considered x y → ¬ considered y x) :
    (considered a b → considered b c → ¬ considered c a) ∧
    ¬ (∀ x y, raw x y → considered x y) := by
  have clash := fun h k => strict a c (trans a b c h k)
  exact ⟨clash,fun all => clash (all a b ab) (all b c bc) (all c a ca)⟩

def Together {X Plan : Type} (fulfil : Plan → X → Prop) (a b : X) :=
  ∃ p, fulfil p a ∧ fulfil p b

theorem ten {X Plan : Type} (undertaken entitled : X → Prop) (fulfil : Plan → X → Prop)
    (airport river : X) (first : undertaken airport) (second : undertaken river)
    (distance : ∀ p, fulfil p airport → ¬ fulfil p river)
    (requirement : ∀ x y, undertaken x → entitled y → Together fulfil x y) :
    undertaken airport ∧ undertaken river ∧ ¬ Together fulfil airport river ∧
    ¬ entitled river ∧ ¬ entitled airport := by
  have apart : ¬ Together fulfil airport river := fun ⟨p,a,b⟩ => distance p a b
  refine ⟨first,second,apart,fun h => apart (requirement _ _ first h),?_⟩
  intro h
  obtain ⟨p,r,a⟩ := requirement _ _ second h
  exact distance p a r

/- Anaphoric recollection, pp. 17–18. The incompatibility concerns
   the same unit through the entire chain of tokenings. -/
inductive Recollect {T : Type} (refersBack : T → T → Prop) (start : T) : T → Prop
  | initial : Recollect refersBack start start
  | again {t u} : Recollect refersBack start t → refersBack u t → Recollect refersBack start u

theorem triangle {T U : Type} (anchor : T → U) (refersBack : T → T → Prop)
    (triangular circular : U → Prop)
    (preserve : ∀ u t, refersBack u t → anchor u = anchor t)
    (exclude : ∀ x, triangular x → ¬ circular x)
    (here that : T) (chain : Recollect refersBack here that) (shape : triangular (anchor here)) :
    anchor that = anchor here ∧ ¬ circular (anchor that) := by
  have same : anchor that = anchor here := by
    induction chain with
    | initial => rfl
    | again _ back ih => exact (preserve _ _ back).trans ih
  exact ⟨same,fun roundHere => exclude _ shape (same ▸ roundHere)⟩

/- Leibniz and Degrees of Perception, pp. 468–470.
   Metaphysical production is transitive. Expressive containment
   may hold between the endpoints even when it fails in between. -/
def Develops {P C : Type} (gen : P → P → Prop) (content : P → Batch C) (x y : P) :=
  gen x y ∧ Sub (content x) (content y)

theorem carried {P C : Type} (gen : P → P → Prop) (c : P → Batch C)
    (trans : ∀ x y z, gen x y → gen y z → gen x z)
    (x y z : P) (xy : gen x y) (yz : gen y z) :
    (Develops gen c x z ↔ Sub (c x) (c z)) ∧
    (Develops gen c x y → Develops gen c y z → Develops gen c x z) := by
  have produced := trans x y z xy yz
  exact ⟨⟨And.right,fun h => ⟨produced,h⟩⟩,
    fun a b => ⟨produced,fun p h => b.2 p (a.2 p h)⟩⟩

theorem repeated {P C : Type} (gen : P → P → Prop) (c : P → Batch C)
    (trans : ∀ x y z, gen x y → gen y z → gen x z)
    (x y z other : P) (xy : gen x y) (yz : gen y z)
    (miss : ∃ p, c x p ∧ ¬ c y p) (later : Sub (c x) (c z))
    (copy : ∀ p, c x p ↔ c other p) (apart : ¬ gen x other) :
    ¬ Develops gen c x y ∧ Develops gen c x z ∧
    Sub (c x) (c other) ∧ ¬ Develops gen c x other := by
  obtain ⟨p,had,lost⟩ := miss
  exact ⟨fun h => lost (h.2 p had),(carried gen c trans x y z xy yz).1.mpr later,
    fun q h => (copy q).mp h,fun h => apart h.1⟩

end Read.Brandom

namespace Scope.Brandom
open Read.Brandom

/-- 在归属承诺和资格已经一致时，把两位记分人本人是否赞同，换成他们是否同意报告者有资格。 -/
theorem altered_twoAssessors : ¬ (
    ∀ {P C : Type} (s : Score P C) (a d b : P) (p : C), (s.commit a b p ∧ s.entitled a b p) → (s.commit d b p ∧ s.entitled d b p) → ((TakesToKnow s a b p ↔ TakesToKnow s d b p) ↔ (s.entitled a b p ↔ s.entitled d b p))) := by
  intro h
  let status : String → String → String → Prop := fun _ b p => b = "报告者" ∧ p = "p"
  let s : Score String String := ⟨status,status,fun a p => a = "甲" ∧ p = "p"⟩
  have agree := h s "甲" "乙" "报告者" "p" ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩ ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  have a : TakesToKnow s "甲" "报告者" "p" := ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  have b := (agree.mpr Iff.rfl).mp a
  exact (by decide : "乙" ≠ "甲") b.2.2.1

/-- 把前件和条件句在同一个成分世界成立，改为它们分别在叠加世界里成立。 -/
theorem altered_superposition : ¬ (
    ∀ (p q : World → Prop), (p .first ∧ ¬ q .first) → (¬ p .second ∧ ¬ q .second) → Plus p ∧ Plus (fun w => ¬ p w) ∧ ¬ Plus (fun w => p w ∧ ¬ p w) ∧ Plus (fun w => p w → q w) ∧ ¬ Plus q ∧ (∀ a b : World → Prop, Plus a → Plus (fun w => a w → b w) → Plus b)) := by
  intro h
  let p : World → Prop := fun w => w = .first
  let q : World → Prop := fun _ => False
  have first : p .first ∧ ¬ q .first := ⟨rfl,id⟩
  have second : ¬ p .second ∧ ¬ q .second := ⟨fun e => World.noConfusion e,id⟩
  have original := superposition p q first second
  have altered := (h p q first second).2.2.2.2.2
  exact original.2.2.2.2.1 (altered p q original.1 original.2.2.2.1)

end Scope.Brandom
