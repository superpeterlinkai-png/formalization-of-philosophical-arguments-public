namespace Read.Husserl

/- Philosophie der Arithmetik, ch. XIII. A small modern instance of
   correspondence between rules for signs and numerical operations.
   The least significant decimal position comes first. -/
def numeral : List Nat → Nat
  | [] => 0
  | a::xs => a + 10 * numeral xs

def digits : List Nat → Prop
  | [] => True
  | a::xs => a < 10 ∧ digits xs

def addOne : List Nat → List Nat
  | [] => [1]
  | a::xs => if a = 9 then 0::addOne xs else (a+1)::xs

theorem carry (l : List Nat) (ok : digits l) :
    digits (addOne l) ∧ numeral (addOne l) = numeral l + 1 := by
  induction l with
  | nil => exact ⟨⟨by decide,trivial⟩,rfl⟩
  | cons x xs ih =>
    obtain ⟨h,d⟩ := ok
    obtain ⟨e,r⟩ := ih d
    by_cases k : x = 9
    · rw [addOne,if_pos k]
      refine ⟨⟨by decide,e⟩,?_⟩
      rw [numeral,numeral,r,k]
      omega
    · rw [addOne,if_neg k]
      refine ⟨⟨by omega,d⟩,?_⟩
      rw [numeral,numeral]
      omega

/-- Prolegomena §14. Here the domain of exemplars includes possible
    good cases. Denial of a demand and a prohibition differ. -/
def required {X : Type} (good feature : X → Prop) := ∀ x, good x → feature x

theorem norm {X : Type} (good P : X → Prop)
    (one : ∃ x, good x ∧ P x) (other : ∃ x, good x ∧ ¬ P x) :
    ¬ required good P ∧ ¬ required good (fun x => ¬ P x) ∧
    ∃ actual : X → Prop,
      required (fun x => actual x ∧ good x) P ∧
      required (fun x => actual x ∧ good x) (fun x => ¬ P x) := by
  obtain ⟨x,g,p⟩ := one
  obtain ⟨y,h,n⟩ := other
  exact ⟨fun r => n (r y h),fun r => r x g p,fun _ => False,
    fun _ a => a.1.elim,fun _ a => a.1.elim⟩

/-- Paris I. One possible finite window; no claim that retention has
    a fixed span or that recalling occurs on every earlier phase. -/
def still (width now onset : Nat) := onset < now ∧ now ≤ onset + width

theorem elapsed (i w : Nat) (width : 0 < w) :
    ¬ still w i i ∧ still w (i+1) i ∧ ¬ still w (i+w+1) i ∧
    (∃ recall : Nat → Nat → Prop,
      (∀ t j, recall t j → j < t) ∧ ¬ recall (i+1) i ∧ recall (i+w+1) i) := by
  refine ⟨?_,?_,?_,fun t j => t = j+w+1,?_,?_,rfl⟩
  · unfold still; omega
  · unfold still; omega
  · unfold still; omega
  · intro t j h; omega
  · omega

/-- Paris II. Only acts about a single matter are represented. A fixed
    commitment survives the end of an act; a new position can replace it. -/
def holding (old : Bool) : List (Option Bool) → Bool
  | [] => old
  | none::xs => holding old xs
  | some p::xs => holding p xs

theorem stance (old p : Bool) (n : Nat) :
    holding old (some p :: List.replicate n none) = p ∧
    holding old (some p :: (List.replicate n none ++ [some (!p)])) ≠ p := by
  have gap : ∀ k (tail : List (Option Bool)),
      holding p (List.replicate k none ++ tail) = holding p tail := by
    intro k
    induction k with
    | zero => intro tail; rfl
    | succ _k ih => intro tail; exact ih tail
  constructor
  · have h := gap n []
    rw [List.append_nil] at h
    exact h
  · rw [holding,gap]
    cases p <;> decide

/-- Cartesian Meditations §§50–52. A path ends at another admissible
    standpoint of the same observer. Moving there need not turn
    another's own experience into that observer's original experience. -/
def canPresent {S X : Type} (move : S → S → Prop) (see : S → X → Prop)
    (s : S) (x : X) := ∃ t, move s t ∧ see t x

theorem other {S X : Type} (move : S → S → Prop) (see along : S → X → Prop)
    (s : S) (back foreign : X) (a : along s back) (b : along s foreign)
    (turn : canPresent move see s back) (limit : ∀ t, move s t → ¬ see t foreign) :
    back ≠ foreign ∧ ¬ (∀ x, along s x → canPresent move see s x) ∧
    ¬ (∀ x, along s x → ¬ canPresent move see s x) := by
  have no : ¬ canPresent move see s foreign := by
    rintro ⟨t,m,v⟩
    exact limit t m v
  exact ⟨fun h => no (h ▸ turn),fun u => no (u _ b),fun u => u _ a turn⟩

/-- Erfahrung und Urteil §21a. On a given object change just one
    expected feature, recording which determination was crossed out. -/
def amend {I A : Type} [DecidableEq I] (sense : I → A) (i : I) (a : A) :=
  fun j => if j = i then a else sense j

theorem correction {I A : Type} [DecidableEq I] (sense : I → A)
    (i k : I) (fresh : A) (conflict : fresh ≠ sense i) (rests : k ≠ i) :
    (∀ j, amend sense i fresh j ≠ sense j ↔ j = i) ∧
    amend sense i fresh k = sense k ∧
    amend (amend sense i fresh) i (sense i) = sense := by
  refine ⟨?_,if_neg rests,?_⟩
  · intro j
    by_cases h : j = i
    · subst j
      exact ⟨fun _ => rfl,fun _ => by simpa [amend] using conflict⟩
    · exact ⟨fun c => False.elim (c (if_neg h)),fun e => (h e).elim⟩
  · funext j
    by_cases e : j = i <;> simp [amend,e]

/-- Origin of Geometry, Hua VI, 375–377. A finite derivation transmits
    insight when insights into the starting points and steps are available.
    The second example keeps the same rules for operating on the written
    premises and for retracing them from the available starting insights. -/
inductive Build {X : Type} (base : X → Prop) (join : X → X → X → Prop) : X → Prop where
  | initial {x} : base x → Build base join x
  | step {x y z} : Build base join x → Build base join y →
                     join x y z → Build base join z

theorem recover {X : Type} (start insight : X → Prop) (step : X → X → X → Prop)
    (first : ∀ x, start x → insight x)
    (renew : ∀ x y z, insight x → insight y → step x y z → insight z) :
    (∀ x, Build start step x → insight x) ∧
    (∃ (written seen : Nat → Prop) (rule : Nat → Nat → Nat → Prop),
      (∀ i, seen i → written i) ∧ seen 0 ∧ written 1 ∧ ¬ seen 1 ∧
      Build written rule 2 ∧ ¬ Build seen rule 2) := by
  constructor
  · intro x h
    induction h with
    | initial h => exact first _ h
    | step _ _ r a b => exact renew _ _ _ a b r
  · refine ⟨fun i => i = 0 ∨ i = 1, fun i => i = 0,
      fun x y z => x = 0 ∧ y = 1 ∧ z = 2, fun _ h => Or.inl h,
      rfl, Or.inr rfl, by decide, ?_, ?_⟩
    · exact .step (.initial (x := 0) (Or.inl rfl))
        (.initial (x := 1) (Or.inr rfl)) ⟨rfl, rfl, rfl⟩
    · intro h
      cases h with
      | initial h => cases h
      | step _ b r =>
        obtain ⟨_, rfl, _⟩ := r
        cases b with
        | initial h => cases h
        | step _ _ s => cases s.2.2

/-- Prolegomena §36. What is the cost of simultaneously erasing
    the species index and keeping different verdicts? -/
theorem species {S P : Type} (judge : S → P → Prop) (a b : S) (p : P)
    (yes : judge a p) (no : ¬judge b p) :
    ¬ (∃ truth : P → Prop, ∀ s q, judge s q ↔ truth q) ∧
    ¬ (judge b p ∧ ¬judge b p) ∧ a ≠ b := by
  refine ⟨?_,fun h => h.2 h.1,fun h => no (h ▸ yes)⟩
  rintro ⟨t,h⟩
  exact no ((h b p).mpr ((h a p).mp yes))

/-- First Investigation §26. The written token apart from its
    occasion is not enough to recover a first-person referent. -/
theorem letterI {E T P : Type} (word : E → T) (speaker : E → P)
    (a b : E) (same : word a = word b) (people : speaker a ≠ speaker b) :
    ¬ (∃ f : T → P, ∀ e, f (word e) = speaker e) ∧
    (∃ g : T → E → P, ∀ e, g (word e) e = speaker e) := by
  refine ⟨?_,fun _ => speaker,fun _ => rfl⟩
  rintro ⟨f,h⟩
  exact people ((h a).symm.trans ((congrArg f same).trans (h b)))

/-- Fifth Investigation §27. The presentation may persist while
    its positing is withdrawn. Representation as a portrait is separate. -/
structure Showing where
  lady : Bool
  posited : Bool
  model : Bool
  depicts : Bool
def stairs : Showing := ⟨true,true,false,false⟩
def exposed : Showing := ⟨true,false,true,false⟩

theorem doll :
    stairs.lady = exposed.lady ∧ stairs.posited ≠ exposed.posited ∧
    exposed.model = true ∧ exposed.depicts = false ∧
    ¬ (∃ f : Bool → Bool, ∀ x, (x = stairs ∨ x = exposed) → f x.lady = x.posited) := by
  refine ⟨rfl,by decide,rfl,rfl,?_⟩
  rintro ⟨f,h⟩
  exact (by decide : stairs.posited ≠ exposed.posited)
    ((h stairs (.inl rfl)).symm.trans (h exposed (.inr rfl)))

/-- Sixth Investigation §39. Pointwise comparison against what
    is given, allowing a mark to remain open. -/
def confirms {I F : Type} (aim : I → Option F) (given : I → F) :=
  ∀ i f, aim i = some f → given i = f

theorem cover {I F : Type} (aim : I → Option F) (given : I → F)
    (ok : confirms aim given) (i : I) (fresh : F) (openAt : aim i = none)
    (change : fresh ≠ given i) [DecidableEq I] :
    confirms aim (amend given i fresh) ∧ given ≠ amend given i fresh ∧
    (∀ a b : I → F, confirms (fun j => some (a j)) b → ∀ j, a j = b j) := by
  refine ⟨?_,?_,fun a b h j => (h j (a j) rfl).symm⟩
  · intro j f h
    have n : j ≠ i := by
      intro e
      rw [e,openAt] at h
      cases h
    simp [amend,n,ok j f h]
  · intro e
    have f := congrFun e i
    simp [amend] at f
    exact change f.symm

/-- Ideas I §13. Formal objecthood can be common across the divide
    between sensible qualities and spatial shapes. -/
inductive Kind where | red | blue | triangle | circle
def hue : Kind → Prop
 | .red | .blue => True
 | _ => False
def form : Kind → Prop
 | .triangle | .circle => True
 | _ => False

theorem genus :
    hue .red ∧ form .triangle ∧
    ¬ (∃ p : Kind → Prop, p .red ∧ p .triangle ∧
      ((∀ x, p x → hue x) ∨ (∀ x, p x → form x))) ∧
    (∃ q : Kind → Prop, ∀ x, q x) := by
  refine ⟨trivial,trivial,?_,fun _ => True,fun _ => trivial⟩
  rintro ⟨p,r,t,h|h⟩
  · exact h _ t
  · exact h _ r

/-- Ideas I §§111–112. Only a position is eligible to be neutralized.
    Re-presentation may instead be nested. -/
def suspend : Option Bool → Option (Option Bool)
  | none => none
  | some _ => some none
inductive Level (A : Type) where
  | seen (x : A)
  | imagined (inside : Level A)
def nest {A : Type} (x : A) : Nat → Level A
  | 0 => .seen x
  | n+1 => .imagined (nest x n)
def depth {A : Type} : Level A → Nat
  | .seen _ => 0
  | .imagined q => depth q + 1

theorem engraving {A : Type} (x : A) (n : Nat) :
    (∀ b : Bool, suspend (some b) = some none ∧
      (suspend (some b)).bind suspend = none) ∧
    depth (nest x n) = n ∧ nest x (n+1) ≠ nest x n := by
  have d : ∀ j, depth (nest x j) = j := by
    intro j
    induction j with
    | zero => rfl
    | succ k ih => simp [depth,nest,ih]
  refine ⟨fun b => ⟨rfl,rfl⟩,d n,?_⟩
  intro e
  have h := congrArg depth e
  rw [d,d] at h
  omega

/-- Ideas I §131. An index for the pole and one for the mode.
    Only the more specific claims have a polarity. -/
def side (x : Nat) (p : Bool) (how : Nat) := (x,p,how)
theorem pole (x : Nat) :
    (side x true 0).1 = (side x false 1).1 ∧
    (side x true 0).2.1 ≠ (side x false 1).2.1 ∧
    (side x true 0).2.1 = (side x true 1).2.1 ∧
    (side x true 0).2.2 ≠ (side x true 1).2.2 ∧
    (side x true 0).1 ≠ (side (x+1) true 0).1 := by
  simp [side]
  omega

/-- §39 of the time lectures. Track how a phase is retained.
    Iterating the modification preserves the note, not its mode. -/
def recede {A : Type} (t : A × Nat) (n : Nat) := (t.1,t.2+n)

theorem stream {A : Type} (note : A) (t k : Nat) :
    recede (recede (note,0) t) k = recede (note,0) (t+k) ∧
    (recede (note,0) (t+1)).1 = (recede (note,0) t).1 ∧
    recede (note,0) (t+1) ≠ recede (note,0) t := by
  simp [recede]
  omega

/-- Two available determinations can be open alternatives or
    competing claims. The list of candidates cannot tell us which. -/
structure Field (A : Type) where
  possible : A → Prop
  urged : A → Prop
  active : ∀ i, urged i → possible i

def contends {A : Type} (f : Field A) :=
  ∃ i j, i ≠ j ∧ f.urged i ∧ f.urged j
theorem doubt {A : Type} (candidates : A → Prop) (a b : A)
    (ha : candidates a) (hb : candidates b) (apart : a ≠ b) :
    ∃ f g : Field A, f.possible = candidates ∧ g.possible = candidates ∧
      (¬ ∃ i, f.urged i) ∧ ¬ contends f ∧ contends g := by
  refine ⟨⟨candidates,fun _ => False,fun _ h => h.elim⟩,
    ⟨candidates,fun x => x = a ∨ x = b,?_⟩,rfl,rfl,?_,?_,
    ⟨a,b,apart,Or.inl rfl,Or.inr rfl⟩⟩
  · rintro x (rfl|rfl)
    · exact ha
    · exact hb
  · rintro ⟨_,h⟩; exact h
  · rintro ⟨_,_,_,h,_⟩; exact h

/-- Ideas II §18. A constant alteration can be attributed to the
    thing or to the condition of one observing organ. A second
    channel that keeps its original calibration separates the cases. -/
def appears (thing channel : Bool) := xor thing channel
theorem colour (t : Bool) :
    appears (!t) false = appears t true ∧
    appears (!t) false ≠ appears t false ∧
    ¬ (∀ x y u v, appears x u = appears y v → x = y) := by
  cases t <;> refine ⟨rfl,by decide,?_⟩ <;> intro h <;>
    exact (by decide : true ≠ false) (h true false true false rfl)

/-- Ideas II §§36–37. A touching organ and a touched limb may
    exchange roles. Separate the two locations from the two readings. -/
inductive Locus where | left | right | glass
  deriving DecidableEq
def felt (x : Locus) := x ≠ .glass
def sites (x y : Locus) (z : Locus) := (z = x ∨ z = y) ∧ felt z

theorem touching :
    (∀ z, sites .left .glass z ↔ z = .left) ∧
    (∀ z, sites .left .right z ↔ z = .left ∨ z = .right) ∧
    (∀ z, sites .left .right z ↔ sites .right .left z) := by
  refine ⟨?_,?_,?_⟩ <;> intro z <;> cases z <;> simp [sites,felt]

/-- Ideas II §41. A common translation leaves relative coordinates
    fixed, moving the centre alone changes them. -/
def fromHere (centre target : Int) := target-centre
theorem orientation (x y p s : Int) :
    fromHere x x = 0 ∧ fromHere (x+s) (p+s) = fromHere x p ∧
    (fromHere x p = fromHere y p ↔ x = y) ∧
    (fromHere (x+s) p = fromHere x p ↔ s = 0) := by
  unfold fromHere
  omega

/-- §51. The addressee can reject, accept, or offer a counterproposal.
    Each can be directed back to the first speaker. -/
inductive Reply where | accepts | refuses | counters
  deriving DecidableEq
def answered : Option Reply → Bool
 | none => false
 | some _ => true
theorem response :
    answered (some .refuses) = true ∧ answered (some .counters) = true ∧
    ¬ (∀ r, answered r = true → r = some .accepts) ∧
    ¬ (∀ r, r ≠ some .accepts → answered r = false) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro h
    cases h (some .refuses) rfl
  · intro h
    cases h (some .counters) (by decide)

/-- §59. One can lack a currently observable performance for
    different reasons. Training changes what is available. -/
def performs (trained willing available : Bool) := trained && willing && available
theorem piano :
    performs true false true = performs false true true ∧
    performs true true false = false ∧ performs true true true = true ∧
    ¬ (∀ x y a b c d, performs x a b = performs y c d → x = y) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro h
  exact (by decide : true ≠ false) (h true false false true true true rfl)

/-- Cartesian Meditations §9. All possibilities may have a common
    core without being indistinguishable concerning past events. -/
theorem horizon :
    ∃ core past : Bool → Prop, (∀ w, core w) ∧
      (∃ u, past u) ∧ (∃ v, ¬ past v) ∧
      ¬ (∀ p : Bool → Prop, (∃ w, core w ∧ p w) → ∀ w, p w) :=
  ⟨fun _ => True,fun b => b = true,fun _ => trivial,⟨true,rfl⟩,
   ⟨false,by decide⟩,fun h => (by decide : false ≠ true)
    (h (fun b => b = true) ⟨true,trivial,rfl⟩ false)⟩

/-- Formale und transzendentale Logik §31, 84–85. A sufficient
    condition for returning to the old language after a calculation
    in an extension. The old language has a negation operation. We
    assume explicitly that the extension preserves old proofs and
    does not prove both members of any embedded opposite pair. -/
theorem definite {L M : Type}
    (old : L → Prop) (expanded : M → Prop) (embed : L → M)
    (neg : L → L) (complete : ∀ p, old p ∨ old (neg p))
    (keep : ∀ p, old p → expanded (embed p))
    (compatible : ∀ p, expanded (embed p) → ¬ expanded (embed (neg p))) :
    ∀ p, expanded (embed p) → old p := by
  intro p h
  rcases complete p with yes | no
  · exact yes
  · exact (compatible p h (keep _ no)).elim

/-- A list of the same successful observations can have two
    continuations. Variation and an inductive record do different work. -/
theorem beyond (n : Nat) :
    ∃ f g : Nat → Bool, (∀ k, k < n → f k = true ∧ g k = true) ∧
      (∀ k, f k = true) ∧ g n = false := by
  refine ⟨fun _ => true,fun k => if k = n then false else true,?_,
    fun _ => rfl,by simp⟩
  intro k lt
  exact ⟨rfl,if_neg (by omega)⟩

/-- Tolerances in reciprocal units: a positive error 1/(n+1)
    can fall below any given positive bound 1/k, but never vanishes. -/
theorem tolerance :
    (∀ k : Nat, 0 < k → ∃ n : Nat, ∀ m : Nat, n ≤ m → k < m+1) ∧
    ¬ (∃ n : Nat, ∀ k : Nat, 0 < k → k < n+1) := by
  exact ⟨fun k _ => ⟨k,by omega⟩,fun ⟨n,h⟩ =>
    (Nat.lt_irrefl _) (h (n+1) (Nat.succ_pos _))⟩

/-- Crisis §9c. A deterministic transition is compatible with
    indistinguishable shape histories and different qualities. -/
def advance (s : Bool × Bool) := (s.1,!s.2)
def track (start : Bool) : Nat → Bool × Bool
  | 0 => (true,start)
  | t+1 => advance (track start t)

theorem qualities :
    (∀ b t, track b (t+1) = advance (track b t)) ∧
    (∀ t, (track true t).1 = (track false t).1 ∧
           (track true t).2 ≠ (track false t).2) ∧
    ¬ (∃ determine : (Nat → Bool) → Bool, ∀ b,
        determine (fun t => (track b t).1) = (track b 0).2) := by
  have h : ∀ t, (track true t).1 = (track false t).1 ∧
      (track true t).2 ≠ (track false t).2 := by
    intro t
    induction t with
    | zero => exact ⟨rfl,by decide⟩
    | succ t ih =>
      rw [track,track]
      refine ⟨ih.1,?_⟩
      have diff := ih.2
      cases ht : (track true t).2 <;> cases hu : (track false t).2 <;>
        simp [advance,ht,hu] at diff ⊢
  refine ⟨fun _ _ => rfl,h,?_⟩
  rintro ⟨f,hf⟩
  exact (h 0).2 ((hf true).symm.trans
    ((congrArg f (funext fun n => (h n).1)).trans (hf false)))

/-- Origin of Geometry, Hua VI 375. Every fixed finite chain
    may be retraced while no fixed finite capacity suffices for all. -/
def retrace (capacity length : Nat) := length ≤ capacity
theorem finitude :
    (∀ n, ∃ b, retrace b n) ∧ ¬ (∃ b, ∀ n, retrace b n) ∧
    (∀ a b, ∃ n, ¬ retrace (a+b) n) := by
  unfold retrace
  exact ⟨fun n => ⟨n,Nat.le_refl _⟩,fun ⟨b,h⟩ =>
    (Nat.not_succ_le_self b) (h (b+1)),fun a b => ⟨a+b+1,Nat.not_succ_le_self _⟩⟩

/-- §§34b, 36 of the Crisis. An illustrative scale. Moving all
    positive marks by the same offset preserves coincidence and order.
    It changes the first interval independently of the second. -/
def graduation (k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => n+1+k

theorem intervals (k : Nat) :
    (∀ i j, graduation k i = graduation k j ↔ i = j) ∧
    (∀ i j, graduation k i < graduation k j ↔ i < j) ∧
    (graduation k 1 - graduation k 0 =
       graduation k 2 - graduation k 1 ↔ k = 0) := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    cases i <;> cases j <;> simp [graduation] <;> omega
  · intro i j
    cases i <;> cases j <;> simp [graduation] <;> omega
  · simp only [graduation]
    omega

/-- §§37–38. Only what is individually attended to is tabulated.
    At stage t the entries are t through t+w. The horizon within
    which the objects are encountered is not an entry in the table. -/
def attended (w t i : Nat) : Prop := t ≤ i ∧ i ≤ t+w

theorem shifting (w : Nat) :
    (∀ t, ∃ i, ∀ n, t ≤ n → n ≤ t+w → attended w n i) ∧
    (∀ i, attended w i i ∧ ∀ n, i < n → ¬attended w n i) ∧
    ¬ (∃ i, ∀ n, attended w n i) := by
  unfold attended
  refine ⟨?_,?_,?_⟩
  · exact fun t => ⟨t+w,by omega⟩
  · intro i
    exact ⟨by omega,fun n hn => by omega⟩
  · rintro ⟨i,hi⟩
    exact (Nat.not_succ_le_self i) (hi (i+1)).1

end Read.Husserl

namespace Scope.Husserl
open Read.Husserl

/-- 把刚在当下出现也当成已过去而仍被留住。 -/
theorem altered_elapsed : ¬ (
    ∀ i w : Nat, 0 < w → still w i i ∧ still w (i+1) i ∧ ¬ still w (i+w+1) i ∧ (∃ R : Nat → Nat → Prop, (∀ t j, R t j → j < t) ∧ ¬ R (i+1) i ∧ R (i+w+1) i)) := by
  intro h
  exact Nat.lt_irrefl _ (h 0 1 (by decide)).1.1

/-- 把存在一种缩小范围的办法改成不管怎样限定现实范围，两条相反的规范全都成立。 -/
theorem altered_norm : ¬ (
    ∀ {A : Type} (G P : A → Prop), (∃ x, G x ∧ P x) → (∃ y, G y ∧ ¬ P y) → ¬ required G P ∧ ¬ required G (fun x => ¬ P x) ∧ ∀ E : A → Prop, required (fun x => E x ∧ G x) P ∧ required (fun x => E x ∧ G x) (fun x => ¬ P x)) := by
  intro h
  have x := h (fun _ => True) (fun i => i = true)
    ⟨true,trivial,rfl⟩ ⟨false,trivial,by decide⟩
  have bad := (x.2.2 (fun _ => True)).1 false ⟨trivial,trivial⟩
  cases bad

end Scope.Husserl
