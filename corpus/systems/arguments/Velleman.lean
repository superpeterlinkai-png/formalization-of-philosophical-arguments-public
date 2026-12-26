namespace Read.Velleman

/- A decision that reinforces a weaker motive. The numbers measure
   assumed relative strengths, not amounts of rational justification. -/
theorem reinforcement (first second : Nat) (weaker : first < second) :
    ∃ boost : Nat, second < first + boost ∧
      ∀ d : Nat, second < first + d ↔ boost ≤ d := by
  refine ⟨second - first + 1, by omega, ?_⟩
  intro d
  omega

/- Regulation can be present even in the absence of any attributed
   representation of understanding as a goal. Only current self-
   descriptions figure in this minimal model. -/
def Fits {A : Type} (description conduct : A → Bool) :=
  ∀ a, conduct a = description a
def Directed {A : Type} (description conduct : A → Bool) :=
  Fits description conduct ∧ ∃ a b, description a ≠ description b

theorem aim {A : Type} (d : A → Bool) (goal : A → Prop)
    (none : ∀ a, ¬goal a) (variation : ∃ x y, d x ≠ d y) :
    (∃ c, Directed d c ∧ ¬∃ z, goal z) ∧
    ∀ c, Directed d c → ¬∃ k, ∀ z, c z = k := by
  obtain ⟨x,y,h⟩ := variation
  refine ⟨⟨d,⟨fun _ => rfl,x,y,h⟩,fun ⟨z,e⟩ => none z e⟩,?_⟩
  rintro c good ⟨k,const⟩
  exact h ((good.1 x).symm.trans ((const x).trans ((const y).symm.trans (good.1 y))))

/- The two inputs are the presence of an interfering factor and
   whether there is conclusive counterevidence. -/
def Revises (f : Bool → Bool → Bool) := f false false = true ∧ f false true = false
theorem diversion :
    ∃ f g : Bool → Bool → Bool, (∀ e, f true e = g true e) ∧
      f true true = true ∧ Revises f ∧ ¬ Revises g ∧
      ¬∃ criterion : (Bool → Bool) → Prop, ∀ h, Revises h ↔ criterion (h true) := by
  let f : Bool → Bool → Bool := fun blocked evidence => blocked || !evidence
  let g : Bool → Bool → Bool := fun _ _ => true
  have d : Revises f := ⟨rfl,rfl⟩
  have n : ¬Revises g := fun h => Bool.false_ne_true h.2.symm
  refine ⟨f,g,fun _ => rfl,rfl,d,n,?_⟩
  rintro ⟨p,t⟩
  exact n ((t g).mpr ((t f).mp d))

/- Plans and goals at the same time. This test concerns compossibility
   of getting both awards, not whether both applications can be made. -/
theorem awards {W : Type} (f v : W → Prop) (one : ∃ w, f w) (two : ∃ w, v w)
    (ban : ∀ w, f w → ¬v w) :
    (∀ goal : Bool, ∃ w, if goal then f w else v w) ∧
      ¬∃ w, ∀ goal : Bool, if goal then f w else v w := by
  constructor
  · intro goal
    cases goal
    · exact two
    · exact one
  · rintro ⟨w,h⟩
    exact ban w (h true) (h false)

/- Read only the walk-decisions. In the second case, an offer and
   an assenting reply have to be mutually recognized. -/
abbrev Result := Bool × Bool
def separate (p q : Bool) : Result := (p,q)
def conditional (p q : Bool) : Result := (p && q, p && q)
def Mutual (a : Bool → Bool → Result) :=
  a true true = (true,true) ∧ (a false true).2 = false ∧ (a true false).1 = false

theorem walks :
    separate true true = conditional true true ∧
    Mutual conditional ∧ ¬ Mutual separate ∧
    ¬∃ classify : Result → Prop, ∀ f, Mutual f ↔ classify (f true true) := by
  have yes : Mutual conditional := ⟨rfl,rfl,rfl⟩
  have no : ¬ Mutual separate := fun h => Bool.false_ne_true h.2.1.symm
  refine ⟨rfl,yes,no,?_⟩
  rintro ⟨p,c⟩
  exact no ((c separate).mpr ((c conditional).mp yes))

def triggered (offer reply seesOffer seesReply : Prop) :=
  (offer ∧ reply ∧ seesReply) ∧ (reply ∧ offer ∧ seesOffer)

theorem reception {a b : Prop} (ha : a) (hb : b) (u v : Prop) :
    triggered a b u v ↔ u ∧ v :=
  ⟨fun h => ⟨h.2.2.2,h.1.2.2⟩,fun h => ⟨⟨ha,hb,h.2⟩,⟨hb,ha,h.1⟩⟩⟩

/- Self as narrator, p. 301: distinguish the cases in which saying
   that one is leaving tips the balance, falls short or is redundant. -/
def Goes (prior force threshold : Nat) (say : Bool) :=
  threshold ≤ prior + if say then force else 0
theorem leaving (p s k : Nat) :
    ((Goes p s k true ∧ ¬Goes p s k false) ↔ p < k ∧ k ≤ p + s) ∧
    ((∀ x, Goes p s k x) ↔ k ≤ p) ∧
    ((∀ x, ¬Goes p s k x) ↔ p + s < k) := by
  unfold Goes
  constructor
  · simp only [Bool.false_eq_true, if_false, if_true, Nat.add_zero]
    omega
  constructor
  · constructor
    · intro h
      simpa using h false
    · intro h x
      exact Nat.le_trans h (Nat.le_add_right _ _)
  · constructor
    · intro h
      exact Nat.lt_of_not_ge (h true)
    · intro h x
      cases x <;> simp <;> omega

/- A perspective selected solely as the one to follow. -/
def Alone {A : Type} (next : A → Prop) (x : A) :=
  next x ∧ ∀ y, next y → y = x
theorem fission {A : Type} (next : A → Prop) (a b : A)
    (x : next a) (y : next b) (two : a ≠ b) :
    (¬∃ z, Alone next z) ∧
      ∃ refined, (∀ z, refined z → next z) ∧ Alone refined a ∧ ¬ refined b := by
  refine ⟨?_,fun z => z = a,by rintro _ rfl; exact x,⟨rfl,fun _ h => h⟩,Ne.symm two⟩
  rintro ⟨z,_,u⟩
  exact two ((u a x).trans (u b y).symm)

/- Parent as exemplar in "A Rational Superego". -/
theorem exemplar {A : Type} (standard : A → Nat) (parent other : A)
    (overtakes : standard parent < standard other) :
    ¬ (∀ x, standard x ≤ standard parent) ∧
    ∀ old : A → Nat, (∀ x, old x ≤ old parent) →
      ¬ (∀ a b, old a ≤ old b ↔ standard a ≤ standard b) := by
  refine ⟨fun h => Nat.not_le.mpr overtakes (h other),?_⟩
  intro old top agree
  exact Nat.not_le.mpr overtakes ((agree _ _).mp (top other))

/- Special ties and universal dignity: the preference for rescue
   in the example depends on the relationship. -/
theorem partnership {P R : Type} (aspect : P → R) (tie : P → Prop) (w z : P)
    (equal : aspect w = aspect z) (shared : tie w) (apart : ¬tie z) :
    (¬∃ f : R → Prop, ∀ x, tie x ↔ f (aspect x)) ∧
    ∃ g : R → Prop → Prop, g (aspect w) (tie w) ∧ ¬ g (aspect z) (tie z) := by
  refine ⟨?_,fun a t => a = aspect w ∧ t,⟨rfl,shared⟩,fun h => apart h.2⟩
  rintro ⟨f,h⟩
  exact apart ((h z).mpr (equal ▸ (h w).mp shared))

/- Beyond Price, ch. 2. A dinner invitation changes the significance
   of absence even if the physical outcome set grows. -/
inductive Dinner where | absent | decline | attend
  deriving DecidableEq
def attends : Dinner → Bool | .attend => true | _ => false
def after (x : Dinner) := x ≠ .absent
def available (s : Dinner → Prop) (b : Bool) := ∃ d, s d ∧ attends d = b
theorem invitation (v : Dinner → Nat)
    (first : v .absent > v .attend) (second : v .attend > v .decline) :
    (∀ b, available (fun d => d = .absent) b → available after b) ∧
    available after true ∧ ¬ after .absent ∧
    (∀ d, after d → v d < v .absent) ∧
    ¬ ∃ f : Bool → Nat, ∀ d, v d = f (attends d) := by
  refine ⟨?_,⟨.attend,by unfold after; decide,rfl⟩,fun h => h rfl,?_,?_⟩
  · rintro _ ⟨d,rfl,rfl⟩
    exact ⟨.decline,by unfold after; decide,rfl⟩
  · intro d h
    cases d
    · exact (h rfl).elim
    · exact Nat.lt_trans second first
    · exact first
  · rintro ⟨f,h⟩
    have e : v .absent = v .decline := (h .absent).trans (h .decline).symm
    exact (Nat.ne_of_gt (Nat.lt_trans second first)) e

/- Two stages are enough to see why summing cannot encode an
   evaluation that depends on direction. -/
structure Life where
  early : Nat
  later : Nat
  earned : Bool
def total (x : Life) := x.early + x.later
def climbs (x : Life) := x.early < x.later

theorem ascent (low high : Nat) (less : low < high) :
    ∃ a b : Life, total a = total b ∧ climbs a ∧ ¬climbs b ∧
    ¬∃ f : Nat → Prop, ∀ l, climbs l ↔ f (total l) := by
  let a : Life := ⟨low,high,true⟩
  let b : Life := ⟨high,low,true⟩
  have eq : total a = total b := Nat.add_comm _ _
  have down : ¬climbs b := Nat.not_lt.mpr (Nat.le_of_lt less)
  refine ⟨a,b,eq,less,down,?_⟩
  rintro ⟨f,h⟩
  exact down ((h b).mpr (eq ▸ (h a).mp less))

/- Election victory versus lottery. No premise that every hard-
   earned outcome is better than every windfall. -/
theorem careers {V : Type} (val : Life → V) :
    (∃ rate : Nat → Nat → V, ∀ l, val l = rate l.early l.later) ↔
      ∀ e l, val ⟨e,l,true⟩ = val ⟨e,l,false⟩ := by
  constructor
  · rintro ⟨rate,h⟩ e l
    exact (h ⟨e,l,true⟩).trans (h ⟨e,l,false⟩).symm
  · intro h
    refine ⟨fun e l => val ⟨e,l,false⟩,?_⟩
    rintro ⟨e,l,b⟩
    cases b
    · rfl
    · exact h e l

/- Compare two histories, not two actual persons. A complaint of
   this sort needs a subject who could anticipate either continuation. -/
def Lost {P : Type} (past : P → Prop) (channel : P → P → Prop) (a b : P) :=
  ∃ x, past x ∧ channel x a ∧ channel x b
theorem beforeBirth {P Name : Type} (idOf : P → Name)
    (past : P → Prop) (channel : P → P → Prop) (a b : P)
    (same : idOf a = idOf b) (split : ∀ z, past z → channel z a → ¬ channel z b) :
    ¬ Lost past channel a b ∧
      ¬ (∀ x y, idOf x = idOf y → Lost past channel x y) :=
  have no : ¬ Lost past channel a b := fun ⟨z,h,m,n⟩ => split z h m n
  ⟨no,fun all => no (all a b same)⟩

/- A role requires a deed, plus a commitment mentioning that role.
   Not every role index is fixed by its target map. -/
def LivesRole {A R : Type} (acts adopts : A → R → Prop)
    (refers : R → R) (a : A) (r : R) :=
  acts a r ∧ adopts a (refers r)

theorem distinction {A R : Type} (acts : A → R → Prop)
    (refers : R → R) (a : A) (r : R) (performs : acts a r) :
    (∀ adopts, LivesRole acts adopts refers a r ↔ adopts a r) ↔ refers r = r := by
  constructor
  · intro h
    exact (h (fun _ t => refers r = t)).mp ⟨performs,rfl⟩
  · intro e adopts
    exact ⟨fun h => e ▸ h.2,fun k => ⟨performs,e.symm ▸ k⟩⟩

/- Two forces whose at-issue content may not include the same report
   claim. A truth-conditional conjunction is only a proposed rendering. -/
def Denies {W : Type} (p q : W → Prop) := ∀ w, p w → ¬q w
theorem hearsay {W : Type} (core report : W → Prop) :
    Denies (fun w => core w ∧ report w) (fun w => ¬report w) ∧
    ((¬ Denies core (fun w => ¬report w)) ↔ ∃ w, core w ∧ ¬report w) := by
  constructor
  · exact fun _ h n => n h.2
  · constructor
    · intro bad
      apply Classical.byContradiction
      exact fun miss => bad (fun w a b => miss ⟨w,a,b⟩)
    · exact fun ⟨w,c,n⟩ h => h w c n

/- Understanding a joint performance. Preserving success for each
   role alone does not determine who can read whose contribution. -/
def Both {A : Type} (reads : A → A → Prop) (p q : A) :=
  reads p q ∧ reads q p
theorem exchange :
    ∃ f g : Bool → Bool → Prop,
      (∀ p, f p p ∧ g p p) ∧ (∀ p q, f p q → g p q) ∧
      ¬Both f true false ∧ Both g true false ∧
      ¬∃ judge : (Bool → Prop) → Prop, ∀ h,
        Both h true false ↔ judge (fun p => h p p) := by
  let f : Bool → Bool → Prop := Eq
  let g : Bool → Bool → Prop := fun _ _ => True
  have n : ¬Both f true false := fun h => Bool.false_ne_true h.2
  have y : Both g true false := ⟨trivial,trivial⟩
  refine ⟨f,g,fun _ => ⟨rfl,trivial⟩,fun _ _ _ => trivial,n,y,?_⟩
  rintro ⟨j,h⟩
  have e : (fun p => f p p) = (fun p => g p p) :=
    funext fun _ => propext ⟨fun _ => trivial,fun _ => rfl⟩
  exact n ((h f).mpr (e.symm ▸ (h g).mp y))

/- An alternative model of progress. Only the gain in mutually
   intelligible pairs is tested; reasons for admitting each remain
   local. The rule below adds the pairs admitted by conversations. -/
def Learn {A : Type} (old add : A → A → Prop) (p q : A) := old p q ∨ add p q
theorem meeting {A : Type} (x y add : A → A → Prop) :
    (∀ p q, Learn x add p q ↔ Learn y add p q) ↔
      ∀ p q, ¬ add p q → (x p q ↔ y p q) := by
  constructor
  · intro h p q no
    exact ⟨fun hx => ((h p q).mp (.inl hx)).resolve_right no,
      fun hy => ((h p q).mpr (.inl hy)).resolve_right no⟩
  · intro h p q
    by_cases changed : add p q
    · exact ⟨fun _ => .inr changed,fun _ => .inr changed⟩
    · exact or_congr (h p q changed) Iff.rfl

/- A child and companion can attend to different things while each
   remains aware of the other's presence. -/
theorem alongside {A T : Type} (watch : A → T → Prop) (p q : A) (x y : T)
    (different : x ≠ y) (first : ∀ t, watch p t ↔ t = x)
    (second : ∀ t, watch q t ↔ t = y) :
    p ≠ q ∧ ¬(∃ t, watch p t ∧ watch q t) ∧
      ∃ aware : A → A → Prop, aware p q ∧ aware q p := by
  have disjoint : ¬(∃ t, watch p t ∧ watch q t) :=
    fun ⟨t,a,b⟩ => different (((first t).mp a).symm.trans ((second t).mp b))
  exact ⟨fun e => disjoint ⟨x,(first x).mpr rfl,e ▸ (first x).mpr rfl⟩,
    disjoint,fun a b => a = p ∧ b = q ∨ a = q ∧ b = p,
    Or.inl ⟨rfl,rfl⟩,Or.inr ⟨rfl,rfl⟩⟩

/- Faller (2019), examples 2 and 19, section 7. A source can be
   accountable for a report whose animator immediately rejects it.
   A later, dependent commitment is conditional on non-dissent. -/
inductive Force where | primary | dependent | evidential
inductive Party where | source | teller
def record (dissent : Prop) : Party → Force → Prop
  | .source, .primary => True
  | .teller, .dependent => ¬dissent
  | .teller, .evidential => True
  | _, _ => False

theorem reported :
    (∀ d, record d .source .primary ∧ record d .teller .evidential ∧
      ¬record d .teller .primary) ∧
    record False .teller .dependent ∧ ¬record True .teller .dependent ∧
    ¬∃ f : Prop → Prop, ∀ d, record d .teller .dependent ↔ f (record d .source .primary) := by
  have yes : record False .teller .dependent := id
  have no : ¬record True .teller .dependent := fun h => h trivial
  refine ⟨fun _ => ⟨trivial,trivial,id⟩,yes,no,?_⟩
  rintro ⟨f,h⟩
  exact no ((h True).mpr ((h False).mp yes))

/- Epistemic Freedom, pp.49–55: an order as prediction. A state
   fixes the utterance; the response is tested on different inputs. -/
theorem nurse {D : Type} (f : D → D) (announced : D → Prop)
    (surgery lab : D) (distinct : surgery ≠ lab)
    (obey : ∀ d, f d = d) (fixed : ∀ d, announced d ↔ d = surgery) :
    (f surgery = surgery ∧ f lab = lab) ∧
      ¬ announced lab ∧ ¬ (∃ d, f d = surgery ∧ f d = lab) ∧
      ¬ (∃ k, ∀ d, f d = k) := by
  exact ⟨⟨obey _,obey _⟩,fun h => distinct ((fixed _).mp h).symm,
    fun ⟨_,s,l⟩ => distinct (s.symm.trans l),
    fun ⟨k,h⟩ => distinct (((obey surgery).symm.trans (h surgery)).trans
      ((h lab).symm.trans (obey lab)))⟩

/- A Note on Practical Knowledge, pp.346–9. Necessity alone would
   allow a response that never leaves the ground. -/
def OnlyIf (f : Bool → Bool) := ∀ x, f x = true → x = true
def IfBelieved (f : Bool → Bool) := ∀ x, x = true → f x = true
theorem flight :
    (∃ f, OnlyIf f ∧ ¬IfBelieved f) ∧
    ∀ g, OnlyIf g → IfBelieved g → g true = true ∧ g false = false := by
  refine ⟨⟨fun _ => false,fun _ h => Bool.noConfusion h,fun h => Bool.noConfusion (h true rfl)⟩,
    fun g n s => ⟨s true rfl,?_⟩⟩
  cases e : g false with
  | false => rfl
  | true => exact Bool.noConfusion (n false e)

/- p.126 odds versus probability. w,l carry the two masses; g,d
   are the two positive distances from the sure utility. -/
theorem odds (g d w l : Nat) (loss : 0 < d) (other : 0 < l) :
    (w*g = l*d ↔ w*(g+d) = (w+l)*d) ∧
      (w*g = l*d → w*g < (w+l)*d) := by
  constructor
  · rw [Nat.mul_add,Nat.add_mul]
    omega
  · intro eq
    have wp : 0 < w := by
      by_cases e : w = 0
      · rw [e,Nat.zero_mul] at eq
        exact False.elim ((Nat.ne_of_gt (Nat.mul_pos other loss)) eq.symm)
      · omega
    rw [Nat.add_mul]
    have positive := Nat.mul_pos wp loss
    omega

theorem tickets :
    1 * (7 - 3 : Nat) = 2 * (3 - 1 : Nat) ∧
    1 * 7 + 2 * 1 = (1 + 2 : Nat) * 3 ∧
    1 * (7 - 3 : Nat) ≠ (1 + 2 : Nat) * (3 - 1) ∧
    1 * 7 + 1 * 1 ≠ (1 + 1 : Nat) * 3 := by decide

/- "Deciding How to Decide": the payoffs are shifts in years of
   imprisonment. true means giving evidence. -/
def years (baseline : Int) (own partner : Bool) :=
  baseline + (if partner then 2 else 0) - (if own then 1 else 0)

theorem interrogate (baseline : Int) :
    (∀ b, years baseline true b + 1 = years baseline false b) ∧
    years baseline true true = years baseline false false + 1 := by
  constructor
  · intro b
    simp [years]
  · unfold years
    simp
    omega

def StablePair (a b : Int) (x y : Bool) :=
    (∀ u, years a x y ≤ years a u y) ∧ (∀ v, years b y x ≤ years b v x)

theorem bothSpeak (a b : Int) (x y : Bool) :
    StablePair a b x y ↔ x = true ∧ y = true := by
  have i := (interrogate a).1 y
  have j := (interrogate b).1 x
  constructor
  · rintro ⟨h,k⟩
    have hx := h true
    have hy := k true
    cases x <;> cases y <;> simp <;> omega
  · rintro ⟨rfl,rfl⟩
    constructor <;> intro z <;> cases z <;> omega

/- Long-range intention. On the case where a promise is in force,
   distinguish responsive reaffirmation from a delayed trigger. -/
def Keeps (act : Bool → Bool → Bool) :=
  act true true = true ∧ act false true = false ∧ act true false = false

theorem fuse :
    let delayed := fun x (_ : Bool) => x
    let responsive := fun x y : Bool => x && y
    let fresh := fun (_ : Bool) y => y
    delayed true true = responsive true true ∧
    fresh true true = responsive true true ∧
    Keeps responsive ∧ ¬ Keeps fresh ∧ ¬ Keeps delayed := by
  intro delayed responsive fresh
  exact ⟨rfl,rfl,⟨rfl,rfl,rfl⟩,fun h => Bool.noConfusion h.2.1,
    fun h => Bool.noConfusion h.2.2⟩

/- p.236 note 35: a commitment about actions is not a commitment
   about commitments. Do not read the two biconditionals as a procedure. -/
def Meets (a b : Bool) (acts : Result) := acts.1 = b ∧ acts.2 = a

theorem mirror :
    (∃ a b : Bool, (a = b ∧ b = a) ∧ a = true) ∧
    (∃ a b : Bool, (a = b ∧ b = a) ∧ a = false) ∧
    ∀ a b, ∃ acts, Meets a b acts ∧ ∀ other, Meets a b other → other = acts := by
  refine ⟨⟨true,true,⟨rfl,rfl⟩,rfl⟩,⟨false,false,⟨rfl,rfl⟩,rfl⟩,
    fun a b => ⟨(b,a),⟨rfl,rfl⟩,?_⟩⟩
  rintro ⟨x,y⟩ h
  exact Prod.ext h.1 h.2

/- The Story of Rational Action pp.148-149. For any finite gain
   and loss on a common integer scale try w winning tickets and one
   losing ticket. This need not be a large probability gap. -/
theorem sufficient (gain loss : Nat) (step : 0 < gain) :
    ∀ n : Nat, ∃ w, n < w ∧ loss < w*gain ∧ w < w+1 := by
  intro n
  let w := n + loss + 1
  have lower := Nat.mul_le_mul_left w step
  refine ⟨w,by dsimp [w]; omega,?_,by omega⟩
  have m : w ≤ w*gain := by simpa using lower
  have bound : loss < w := by dsimp [w]; omega
  exact Nat.lt_of_lt_of_le bound m

/- p.149 n.33. Unit $500,000. The two bets are on the same toss. -/
def coupon (side result : Bool) : Nat := if result = side then 5 else 0

theorem sameToss :
    (∀ s, (∃ r, coupon s r < 2) ∧ (∃ r, 2 < coupon s r)) ∧
    (∀ r, coupon true r + coupon false r = 5 ∧ 2 + 2 < coupon true r + coupon false r) ∧
    ¬ (∀ x y, 2 + 2 < coupon true x + coupon false y) := by
  refine ⟨fun s => ⟨⟨!s,?_⟩,⟨s,?_⟩⟩,fun r => ?_,fun h => ?_⟩
  · cases s <;> decide
  · cases s <;> decide
  · cases r <;> decide
  · exact (by decide : ¬ (2 + 2 < coupon true false + coupon false true)) (h _ _)

/- Clark's Local Search. Velleman's separate proposal checks all
   candidates when there is still something to choose. -/
theorem search :
    ∃ aimAt : Bool → Bool → Prop,
      (∀ s, ∃ target, aimAt s target) ∧ ¬ ∃ target, ∀ s, aimAt s target := by
  refine ⟨fun s x => s = x,fun s => ⟨s,rfl⟩,?_⟩
  rintro ⟨_,h⟩
  exact Bool.noConfusion ((h true).trans (h false).symm)

def Tests {A : Type} (domain possible sensible : A → Prop) :=
  ∀ a, domain a → possible a → sensible a

theorem considered {A : Type} (options chosen : A → Prop) :
    (∀ p q, Tests chosen p q → Tests options p q) ↔ ∀ x, options x → chosen x := by
  constructor
  · intro rule
    exact fun x offered => rule (fun _ => True) chosen (fun _ c _ => c) x offered trivial
  · exact fun sub _ _ tst x h => tst x (sub x h)

/- Response to Schapiro. Two different dispositions to act after
   identifying oneself with an as yet unrealized character. -/
def CatchesUp (act : Bool → Bool) := act false = false ∧ act true = true

theorem brave :
    ∃ f g : Bool → Bool, f false = g false ∧ CatchesUp f ∧ ¬CatchesUp g ∧
      ¬ ∃ judge : Bool → Prop, ∀ h, CatchesUp h ↔ judge (h false) := by
  let f := fun b : Bool => b
  let g := fun _ : Bool => false
  have changed : CatchesUp f := ⟨rfl,rfl⟩
  have stuck : ¬ CatchesUp g := fun h => Bool.noConfusion h.2
  exact ⟨f,g,rfl,changed,stuck,fun ⟨_,r⟩ => stuck ((r g).mpr ((r f).mp changed))⟩

/- Response to D'Arms. Keep the joke fixed while varying the meal.
   Within this test the two sources of disgust each suffice to inhibit. -/
def LaughFits (funnySetup intrinsic meal : Prop) :=
  funnySetup ∧ ¬intrinsic ∧ ¬meal

theorem disgust (s i m : Prop) :
    (LaughFits s i False ∧ ¬ LaughFits s i m ↔ s ∧ ¬i ∧ ¬¬m) ∧
    (i → ¬∃ dinner, LaughFits s i dinner) := by
  refine ⟨⟨?_,?_⟩,fun h ⟨_,fit⟩ => fit.2.1 h⟩
  · rintro ⟨⟨hs,n,_⟩,bad⟩
    exact ⟨hs,n,fun nm => bad ⟨hs,n,nm⟩⟩
  · rintro ⟨hs,n,yes⟩
    exact ⟨⟨hs,n,id⟩,fun h => yes h.2.2⟩

/- A moral identity and the cost of giving it up. The reasons
   available for revising a set may come from a strict subset. -/
theorem stepOut {R : Type} (available basic : R → Prop)
    (favors : (R → Prop) → Prop) (part : ∀ r, basic r → available r)
    (human : favors basic) (bound : ¬ favors available) :
    (∃ r, available r ∧ ¬basic r) ∧
    ¬ (∀ x y, (∀ r, x r → y r) → favors x → favors y) := by
  refine ⟨?_,fun mono => bound (mono basic available part human)⟩
  apply Classical.byContradiction
  intro notStrict
  have eq : basic = available := by
    funext r
    exact propext ⟨part r,fun yes =>
      Classical.byContradiction (fun no => notStrict ⟨r,yes,no⟩)⟩
  exact bound (eq ▸ human)

/- 'Motivation by Ideal'. Below the point where tacit restraints
   matter both full and supervised cases may coincide. -/
def Limited (limit effort : Nat) := min effort limit
theorem pulled (a b : Nat) (threshold : 0 < a) (tooMuch : a < b) :
    (∀ x, x ≤ a → Limited a x = x) ∧
    Limited a b = a ∧ ¬ (∃ n d : Nat, 0 < d ∧ ∀ x, d * Limited a x = n*x) := by
  unfold Limited
  refine ⟨fun x h => Nat.min_eq_left h,Nat.min_eq_right (Nat.le_of_lt tooMuch),?_⟩
  rintro ⟨n,d,positive,h⟩
  have k := h 1
  rw [Nat.min_eq_left threshold,Nat.mul_one,Nat.mul_one] at k
  have z := h b
  rw [← k,Nat.min_eq_right (Nat.le_of_lt tooMuch)] at z
  exact Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left tooMuch positive) z

/- Beyond Price ch.6 III. Two descriptions, one child. -/
theorem retrospect {D X : Type} (who : D → X) (regrets : D → Prop) (a b : D)
    (same : who a = who b) (young : regrets a) (dear : ¬regrets b) :
    a ≠ b ∧ ¬ ∃ g : X → Prop, ∀ d, regrets d ↔ g (who d) := by
  refine ⟨fun e => dear (e ▸ young),?_⟩
  rintro ⟨_,h⟩
  exact dear ((h b).mpr (same ▸ (h a).mp young))

/- pp.124–5. Partial evaluation: no utility of not existing has
   been supplied. Events make one segment longer, not a new person. -/
def Better {L : Type} (assess : L → Option Nat) (x y : L) :=
  ∃ a b, assess x = some a ∧ assess y = some b ∧ b < a

theorem extension {L : Type} (v : L → Option Nat) (noneYet short long : L)
    (a b : Nat) (blank : v noneYet = none) (before : v short = some a)
    (afterwards : v long = some b) :
    (Better v long short ↔ a < b) ∧ ¬ Better v long noneYet ∧ ¬ Better v noneYet long := by
  refine ⟨⟨?_,fun h => ⟨b,a,afterwards,before,h⟩⟩,?_,?_⟩
  · rintro ⟨u,w,hu,hw,h⟩
    rw [Option.some.inj (before.symm.trans hw),Option.some.inj (afterwards.symm.trans hu)]
    exact h
  · rintro ⟨_,_,_,h,_⟩
    rw [blank] at h
    contradiction
  · rintro ⟨_,_,h,_⟩
    rw [blank] at h
    contradiction

/- pp.132–135. Each fee makes the account poorer; the unspoken
   condition is willingness to trade in the new context as well. -/
inductive Prize where | f | g | h
  deriving DecidableEq
def Beats : Prize → Prize → Prop
  | .f,.g | .g,.h | .h,.f => True
  | _,_ => False
def Trade (bag price next : Nat) := next + price = bag
theorem pump (wallet a b c fee : Nat) (charge : 0 < fee)
    (first : Trade wallet fee a) (second : Trade a fee b) (last : Trade b fee c) :
    c + 3*fee = wallet ∧ c < wallet ∧
      (¬∃ u : Prize → Nat, ∀ p q, Beats p q → u q < u p) ∧
      ∃ r : Prize → Prize → Nat, ∀ p q, Beats p q → r q p < r p q := by
  unfold Trade at *
  refine ⟨by omega,by omega,?_,?_⟩
  · rintro ⟨u,h⟩
    have p := h .f .g trivial
    have q := h .g .h trivial
    have z := h .h .f trivial
    omega
  · refine ⟨fun x y => match x,y with
      | .f,.g | .g,.h | .h,.f => 1
      | _,_ => 0,?_⟩
    intro p q
    cases p <;> cases q <;> simp [Beats]

/- Survivor guilt. A witness other than either party may react.
   Only the scope of the quantifiers is tested. -/
theorem thirdParty {P : Type} (lost observer me : P) (alive reacts : P → Prop)
    (victim : ¬alive lost) (onlyLiving : ∀ p, reacts p → alive p)
    (other : observer ≠ me) (onBehalf : reacts observer) :
    ¬ reacts lost ∧ ∃ x, x ≠ lost ∧ x ≠ me ∧ alive x ∧ reacts x := by
  refine ⟨fun h => victim (onlyLiving _ h),
    ⟨observer,?_,other,onlyLiving _ onBehalf,onBehalf⟩⟩
  rintro rfl
  exact victim (onlyLiving _ onBehalf)

end Read.Velleman

namespace Scope.Velleman
open Read.Velleman

/-- 把刚好达到最小增援量也算成未反超。 -/
theorem altered_reinforcement : ¬ (
    ∀ a b : Nat, a < b → ∃ r : Nat, b < a + r ∧ ∀ k : Nat, b < a + k ↔ r < k) := by
  intro h
  obtain ⟨r,works,k⟩ := h 0 1 (by decide)
  exact Nat.lt_irrefl _ ((k r).mp works)

/-- 把受邀后可以不到场，读成仍保有未获邀请而缺席这一选项。 -/
theorem altered_invitation : ¬ (
    ∀ u : Dinner → Nat, u .absent > u .attend → u .attend > u .decline → (∀ b, available (fun a => a = .absent) b → available after b) ∧ available after true ∧ after .absent ∧ (∀ a, after a → u a < u .absent) ∧ ¬∃ f : Bool → Nat, ∀ d, u d = f (attends d)) := by
  intro h
  let u : Dinner → Nat | .absent => 2 | .attend => 1 | .decline => 0
  have t := h u (by decide) (by decide)
  exact t.2.2.1 rfl

end Scope.Velleman
