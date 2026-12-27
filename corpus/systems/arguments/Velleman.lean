namespace Read.Velleman

/- Pp. 122–3. Compare a motive on its own with the combination
   formed by that motive and the desire to act for reasons. -/
def Backed {M : Type} (m d : M) (x : M) := x = m ∨ x = d

theorem reinforcement :
    ∀ {M : Type} (best : M → Prop) (backs : M → M → Prop)
      (wins : (M → Prop) → Prop) (m d : M),
    best m → (∀ x, best x → backs d x) →
    ¬ wins (fun x => x = m) → (backs d m → wins (Backed m d)) →
    d ≠ m ∧ backs d m ∧ ∃ g, wins g ∧ g m ∧ g d := by
  intro M best backs wins m d reason supports weak enough
  have support := supports m reason
  have success := enough support
  refine ⟨?_, support, Backed m d, success, Or.inl rfl, Or.inr rfl⟩
  rintro rfl
  apply weak
  have eq : Backed d d = (fun x => x = d) := by
    funext x
    exact propext ⟨fun h => h.elim id id, Or.inl⟩
  exact eq ▸ success

/- Second edition, p. 4. Understanding discharges a standing drive. -/
theorem aim :
    ∀ {D X : Type} (release directs represents : D → X → Prop) (d : D) (u : X),
    (∀ x, release d x → directs d x) → release d u → ¬ represents d u →
    directs d u ∧ ∃ x, directs d x ∧ ¬ represents d x := by
  intro D X release directs represents d u byRelease calm unseen
  have directed := byRelease u calm
  exact ⟨directed, u, directed, unseen⟩

/- On the Aim of Belief, p. 249. Diversion presupposes a tendency. -/
theorem diversion :
    ∀ {A : Type} (tracks diverted : A → Prop) (belief fantasy : A),
    (∀ x, diverted x → tracks x) → diverted belief → ¬ tracks fantasy →
    (diverted belief ∧ tracks belief) ∧ ¬ diverted fantasy := by
  intro A tracks diverted belief fantasy needs bias none
  exact ⟨⟨bias, needs belief bias⟩, fun h => none (needs fantasy h)⟩

/- Pp. 190–1. Rational plans jointly settle only outcomes the
   applicant takes to be attainable together. -/
theorem awards :
    ∀ {A W : Type} (goal plan : A → Prop) (gets : W → A → Prop) (f v : A),
    goal f → goal v → (∀ w, gets w f → ¬ gets w v) →
    (∀ x y, plan x → plan y → ∃ w, gets w x ∧ gets w y) →
    (goal f ∧ goal v) ∧ ¬ (plan f ∧ plan v) := by
  intro A W goal plan gets f v gf gv incompatible consistent
  refine ⟨⟨gf, gv⟩, ?_⟩
  rintro ⟨pf, pv⟩
  obtain ⟨w, a, b⟩ := consistent f v pf pv
  exact incompatible w a b

/- Pp. 207–8. One utterance avows what the other stipulates.
   The predication of efficacy mentions these very two utterances. -/
def PairSays {U : Type} (says : U → Prop → Prop) (u v : U) (p : Prop) :=
  ∃ q, says u (q → p) ∧ says v q

theorem walks :
    ∀ {U A : Type} (says : U → Prop → Prop) (prompt : U → U → A → Prop)
      (u v : U) (a b : A) (p q : Prop),
    says u p → says v q → says u (q → prompt u v a) → says v (p → prompt u v b) →
    (PairSays says u v (prompt u v a) → prompt u v a) →
    (PairSays says v u (prompt u v b) → prompt u v b) →
    (PairSays says u v (prompt u v a) ∧ PairSays says v u (prompt u v b)) ∧
      (prompt u v a ∧ prompt u v b) := by
  intro U A says prompt u v a b p q hp hq first second actA actB
  have left : PairSays says u v (prompt u v a) := ⟨q, first, hq⟩
  have right : PairSays says v u (prompt u v b) := ⟨p, second, hp⟩
  exact ⟨⟨left, right⟩, actA left, actB right⟩

/- P. 206. The declarations identify themselves as intentions.
   Understanding and crediting them are tacit conversational assumptions. -/
theorem reception :
    ∀ {U : Type} (issued understood credited recognized : U → Prop) (u v : U),
    (∀ x, issued x → understood x ∧ credited x) →
    (∀ x, issued x → understood x → credited x → recognized x) →
    ((issued u ∧ issued v) ↔
      (issued u ∧ issued v ∧ recognized v ∧ recognized u)) := by
  intro U issued understood credited recognized u v uptake avowal
  have recognize : ∀ x, issued x → recognized x := by
    intro x h
    exact avowal x h (uptake x h).1 (uptake x h).2
  constructor
  · rintro ⟨a, b⟩
    exact ⟨a, b, recognize v b, recognize u a⟩
  · exact fun h => ⟨h.1, h.2.1⟩

/- The Self as Narrator, p. 301. Departure may be fixed while
   a choice of destinations remains open to the self-narrator. -/
theorem leaving :
    ∀ {S D : Type} (leaves : S → Prop) (narrated actual : S → D) (s t : S),
    (∀ u, leaves u) → narrated s ≠ narrated t →
    actual s = narrated s → actual t = narrated t →
    (leaves s ∧ leaves t ∧ actual s ≠ actual t) ∧ ¬ ∃ d, ∀ u, actual u = d := by
  intro S D leaves narrated actual s t fixed different hs ht
  have ne : actual s ≠ actual t := fun e => different (hs.symm.trans (e.trans ht))
  exact ⟨⟨fixed s, fixed t, ne⟩, fun ⟨_, all⟩ => ne ((all s).trans (all t).symm)⟩

/- Self to Self, p. 251. Both perspectives may remember. -/
def Alone {A : Type} (next : A → Prop) (x : A) :=
  next x ∧ ∀ y, next y → y = x

theorem fission :
    ∀ {P : Type} (follows remembers : P → Prop) (a b : P),
    a ≠ b → follows a → follows b → remembers a → remembers b →
    ¬ (∃ z, Alone follows z) ∧ ¬ (∃ z, Alone remembers z) ∧
    ¬ (∃ z, Alone (fun x => follows x ∧ remembers x) z) := by
  intro P follows remembers a b ne fa fb ma mb
  have two : ∀ f : P → Prop, f a → f b → ¬ ∃ z, Alone f z := by
    rintro f x y ⟨z, _, only⟩
    exact ne ((only a x).trans (only b y).symm)
  exact ⟨two follows fa fb, two remembers ma mb,
    two (fun x => follows x ∧ remembers x) ⟨fa, ma⟩ ⟨fb, mb⟩⟩

/- A Rational Superego, p. 191. Reappraisal of an exemplar. -/
theorem exemplar :
    ∀ {P : Type} (surpasses : P → P → Prop) (parent other : P)
      (imageIsStandard independent : Prop),
    (imageIsStandard → ∀ x, ¬ surpasses x parent) →
    (∀ x, surpasses x parent → independent) →
    surpasses other parent → ¬ imageIsStandard ∧ independent := by
  intro P surpasses parent other imageIsStandard independent model reassess better
  exact ⟨fun image => model image other better, reassess other better⟩

/- Love as a Moral Emotion, p. 135. A ground specific to the partnership. -/
theorem partnership :
    ∀ {P : Type} (commit rely : P → P → Prop) (worthier : P → P → Prop)
      (ground : P → P → P → Prop) (h w s : P),
    ¬ worthier w s → (commit h w ∧ commit w h) → (rely h w ∧ rely w h) →
    (∀ x, commit h x → commit x h → rely h x → rely x h → ground h x s) →
    ¬ worthier w s ∧ ground h w s := by
  rintro P commit rely worthier ground h w s no ⟨cw, ch⟩ ⟨rw, rh⟩ reasons
  exact ⟨no, reasons w cw ch rw rh⟩

/- Beyond Price, pp. 10–11. Declining an invitation differs from
   being absent by default. The example needs only a preference order. -/
inductive Dinner where | absent | decline | attend
  deriving DecidableEq
def after (d : Dinner) := d = .attend ∨ d = .decline

theorem invitation :
    ∀ (pref : Dinner → Dinner → Prop),
    (∀ x y z, pref x y → pref y z → pref x z) →
    pref .absent .attend → pref .attend .decline →
    after .attend ∧ after .decline ∧ ¬ after .absent ∧
    (∀ d, after d → d ≠ .attend → pref .attend d) ∧
    (∀ d, after d → pref .absent d) := by
  intro pref trans first second
  refine ⟨Or.inl rfl, Or.inr rfl, ?_, ?_, ?_⟩
  · rintro (h | h) <;> cases h
  · rintro d (rfl | rfl) ne
    · exact False.elim (ne rfl)
    · exact second
  · rintro d (rfl | rfl)
    · exact first
    · exact trans _ _ _ first second

/- Beyond Price, p. 144. Conditional on the judgment entertained
   in the text, adding the values of two periods loses something. -/
theorem ascent :
    ∀ {V : Type} (assess : Nat → Nat → V) (low high : Nat),
    low < high → assess low high ≠ assess high low →
    (low,high) ≠ (high,low) ∧ low + high = high + low ∧
    ¬ ∃ rate : Nat → V, ∀ x y, assess x y = rate (x + y) := by
  intro V assess low high lt differs
  refine ⟨fun eq => Nat.ne_of_lt lt (congrArg Prod.fst eq), Nat.add_comm _ _, ?_⟩
  rintro ⟨rate, rule⟩
  exact differs ((rule low high).trans
    ((congrArg rate (Nat.add_comm _ _)).trans (rule high low).symm))

/- P. 150 and note 19. Keep the entire ordered profile, not only
   its sum, when comparing the two careers. -/
theorem careers :
    ∀ {L T W V : Type} (profile : L → T → W) (worth : L → V)
      (election lottery : L),
    (∀ t, profile election t = profile lottery t) →
    worth election ≠ worth lottery →
    ¬ ∃ rate : (T → W) → V, ∀ l, worth l = rate (profile l) := by
  rintro L T W V profile worth election lottery same differs ⟨rate, rule⟩
  exact differs ((rule election).trans
    ((congrArg rate (funext same)).trans (rule lottery).symm))

/- Persons in Prospect, pp. 96–8. The ground of resentment is a
   deprivation suffered by a past self at the time of the act. -/
def LostFuture {S : Type} (thenSelf : S → Prop) (foresees deprived : S → S → Prop)
    (a b : S) := ∃ z, thenSelf z ∧ foresees z a ∧ foresees z b ∧ deprived z b

theorem beforeBirth :
    ∀ {S P : Type} (person : S → P) (thenSelf : S → Prop)
      (foresees deprived : S → S → Prop) (a b : S) (resentmentGrounded : Prop),
    person a = person b → (∀ z, ¬ thenSelf z) →
    (resentmentGrounded → LostFuture thenSelf foresees deprived a b) →
    person a = person b ∧ ¬ LostFuture thenSelf foresees deprived a b ∧
      ¬ resentmentGrounded := by
  intro S P person thenSelf foresees deprived a b resentmentGrounded same unborn needs
  have none : ¬ LostFuture thenSelf foresees deprived a b :=
    fun ⟨z, was, _⟩ => unborn z was
  exact ⟨same, none, fun h => none (needs h)⟩

/- Foundations, p. 36. The commitment to this very role helps to
   explain the conduct required by it. -/
def OutOf {A R : Type} (perform : A → R → Prop) (cause : A → R → R → Prop)
    (a : A) (r : R) := perform a r ∧ cause a r r

theorem distinction :
    ∀ {A R : Type} (perform commit genuine : A → R → Prop)
      (movedBy : A → R → R → Prop) (a : A) (r : R),
    (∀ x s, genuine x s → OutOf perform movedBy x s) →
    (∀ x s t, movedBy x s t → commit x t) →
    (genuine a r → commit a r ∧ movedBy a r r) ∧
    (perform a r ∧ ¬ movedBy a r r → ¬ genuine a r) := by
  intro A R perform commit genuine movedBy a r role source
  constructor
  · intro h
    have why := (role a r h).2
    exact ⟨source a r r why, why⟩
  · exact fun h g => h.2 (role a r g).2

/- Foundations, pp. 61–63. A reportative can be followed by
   “I know he isn't hunting.” This bears on both proposed contents. -/
def Denies {W : Type} (p q : W → Prop) := ∀ w, p w → ¬q w

theorem hearsay :
    ∀ {W : Type} (hunt report mayHunt knowsNot present : W → Prop),
    (∀ w, knowsNot w → ¬hunt w) → (∀ w, knowsNot w → ¬mayHunt w) →
    (∃ w, present w ∧ knowsNot w) →
    Denies (fun w => hunt w ∧ report w) (fun w => ¬report w) ∧
    ¬ (∀ w, present w → hunt w) ∧ ¬ (∀ w, present w → mayHunt w) := by
  rintro W hunt report mayHunt knowsNot present fact excludes ⟨w, said, knew⟩
  exact ⟨fun _ h absent => absent h.2, fun h => fact w knew (h w said),
    fun h => excludes w knew (h w said)⟩

/- Foundations, pp. 97–8. Interpretability is a prerequisite of
   social life and a common respect of comparison. -/
theorem exchange :
    ∀ {C G : Type} (aims : C → G → Prop) (needs : G → G → Prop)
      (better ahead : C → C → G → Prop) (social shared : G) (a b : C),
    (∀ c, aims c social) → needs social shared →
    (∀ c x y, aims c x → needs x y → aims c y) →
    (∀ x, (∀ c, aims c x) → better a b x → ahead a b x) →
    (∀ c, aims c shared) ∧ (better a b shared → ahead a b shared) := by
  intro C G aims needs better ahead social shared a b common precondition means standard
  have sharedAim := fun c => means c social shared (common c) precondition
  exact ⟨sharedAim, standard shared sharedAim⟩

/- Foundations, pp. 98–9. A reason to change must be intelligible
   from the community's own starting point. -/
def LocalGround {C W R : Type} (localTo : C → R → Prop)
    (explains : R → C → W → Prop) (c : C) (w : W) :=
  ∃ r, localTo c r ∧ explains r c w

theorem meeting :
    ∀ {C W R : Type} (localTo : C → R → Prop) (explains : R → C → W → Prop)
      (reason : C → W → Prop) (a b : C),
    (∀ c w, reason c w → LocalGround localTo explains c w) →
    ((∃ w, reason a w ∧ reason b w) →
      ∃ w, LocalGround localTo explains a w ∧ LocalGround localTo explains b w) ∧
    ((¬ ∃ w, LocalGround localTo explains a w ∧ LocalGround localTo explains b w) →
      ¬ ∃ w, reason a w ∧ reason b w) := by
  intro C W R localTo explains reason a b needs
  have joint : (∃ w, reason a w ∧ reason b w) →
      ∃ w, LocalGround localTo explains a w ∧ LocalGround localTo explains b w := by
    rintro ⟨w, x, y⟩
    exact ⟨w, needs a w x, needs b w y⟩
  exact ⟨joint, fun n h => n (joint h)⟩

/- Foundations, p. 111. Awareness of the parents' awareness is the
   link to noticing oneself as a possible companion. -/
theorem alongside :
    ∀ {P : Type} (aware : P → Prop → Prop) (present : P → Prop)
      (canKeepCompany : P → P → Prop) (child parents : P),
    aware child (aware parents (present child)) →
    (aware child (aware parents (present child)) → aware child (present child)) →
    (aware child (present child) → canKeepCompany child child) →
    aware child (present child) ∧ canKeepCompany child child := by
  intro P aware present canKeepCompany child parents noticed sees alone
  exact ⟨sees noticed, alone (sees noticed)⟩

/- Faller (2019), section 7. The animator introduces a distinct
   principal's commitment. Absence of immediate dissent matters. -/
theorem reported :
    ∀ {P : Type} (principal animator : P) (committed : P → Prop)
      (introduces : P → P → Prop) (dissent dependent : P → Prop),
    principal ≠ animator → committed principal → introduces animator principal →
    (∀ p a, p ≠ a → committed p → introduces a p → ¬ dissent a → dependent a) →
    committed principal ∧ (¬ dissent animator → dependent animator) ∧
      (¬ dependent animator → dissent animator) := by
  intro P principal animator committed introduces dissent dependent different owns told rule
  have silence := rule principal animator different owns told
  exact ⟨owns, silence, fun no => Classical.byContradiction fun quiet => no (silence quiet)⟩

/- Epistemic Freedom, pp. 50, 54–55. The antecedents fix the
   utterance. What would make a prediction true varies with it. -/
theorem nurse :
    ∀ {D : Type} (go : D → D) (reasonable say : D → Prop) (s l : D),
    s ≠ l → reasonable s → reasonable l →
    (∀ d, reasonable d → go d = d) → (∀ d, say d ↔ d = s) →
    (∀ d, say d → go d = d) ∧ say s ∧ ¬say l ∧ go l = l ∧ go s ≠ go l := by
  intro D go reasonable say s l distinct surgery lab comply fixed
  have a := comply s surgery
  have b := comply l lab
  refine ⟨?_, (fixed s).mpr rfl, fun h => distinct ((fixed l).mp h).symm, b, ?_⟩
  · intro d hd
    rw [(fixed d).mp hd, a]
  · rw [a,b]
    exact distinct

/- A Note on Practical Knowledge, pp. 346–47. Each belief
   would be true and reliably justified in the case of its adoption. -/
theorem flight :
    ∀ {S : Type} (yes no fly groundsYes groundsNo : S → Prop),
    (∀ s, yes s → fly s) → (∀ s, fly s → yes s) →
    (∀ s, no s → ¬yes s) → (∀ s, yes s → groundsYes s) →
    (∀ s, no s → groundsNo s) →
    (∀ s, yes s → fly s ∧ groundsYes s) ∧
    (∀ s, no s → ¬fly s ∧ groundsNo s) := by
  intro S yes no fly groundsYes groundsNo power need opposed warrantY warrantN
  exact ⟨fun s h => ⟨power s h, warrantY s h⟩,
    fun s h => ⟨fun f => opposed s h (need s f), warrantN s h⟩⟩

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

/- The Story of Rational Action, pp. 126–27. Pass from the
   weighted mean to the ratio of the two utility differences. -/
theorem tickets :
    ∀ a b c w l : Nat, c < b → b < a → 0 < l →
    (w*a + l*c = (w+l)*b ↔ w*(a-b) = l*(b-c)) ∧
    (w*a + l*c = (w+l)*b → w*(a-b) < (w+l)*(b-c)) := by
  intro a b c w l cb ba pos
  have bal : w*a + l*c = (w+l)*b ↔ w*(a-b) = l*(b-c) := by
    rw [Nat.add_mul]
    have u := congrArg (fun z => w*z) (Nat.sub_add_cancel (Nat.le_of_lt ba))
    have t := congrArg (fun z => l*z) (Nat.sub_add_cancel (Nat.le_of_lt cb))
    simp only [Nat.mul_add] at u t
    omega
  exact ⟨bal, fun h => (odds (a-b) (b-c) w l (by omega) pos).2 (bal.mp h)⟩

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

/- Pp. 230–2. The earlier decision provides a reason on which the
   later agent can act voluntarily. Its sufficiency is left open. -/
theorem fuse :
    ∀ {D R : Type} (controls free voluntary : D → Prop)
      (provides actsFor : D → R → Prop) (d : D),
    (∀ x, controls x → free x → voluntary x) →
    (∀ x, voluntary x → ∃ r, provides x r ∧ actsFor x r) →
    ((controls d ∧ free d → ∃ r, provides d r ∧ actsFor d r) ∧
     ((¬ ∃ r, provides d r) → ¬ (controls d ∧ free d))) := by
  intro D R controls free voluntary provides actsFor d own reason
  have path : controls d ∧ free d → ∃ r, provides d r ∧ actsFor d r :=
    fun h => reason d (own d h.1 h.2)
  refine ⟨path, ?_⟩
  intro none both
  obtain ⟨r, made, _⟩ := path both
  exact none ⟨r, made⟩

/- Appendix, pp. 234–6. Each insists that the other act first.
   Times matter only under an assumption that an act occurs. -/
theorem mirror :
    ∀ (a g : Prop) (t u : Nat),
    (a → g ∧ u < t) → (g → a ∧ t < u) → ¬ a ∧ ¬ g := by
  intro a g t u waitsA waitsG
  have idleA : ¬ a := by
    intro actA
    obtain ⟨actG, prior⟩ := waitsA actA
    exact Nat.lt_asymm prior (waitsG actG).2
  exact ⟨idleA, fun actG => idleA (waitsG actG).1⟩

/- The Story of Rational Action, pp. 148–49. Restrict the
   gambles to w winning tickets and one losing ticket. -/
theorem sufficient :
    ∀ (preferSure : Nat → Prop), (∀ w, 0 < w → preferSure w) →
    ¬ ∃ gain loss : Nat, 0 < gain ∧
      ∀ w, 0 < w → (preferSure w ↔ w*gain < loss) := by
  rintro preferSure always ⟨gain, loss, pos, represents⟩
  let w := loss + 1
  have wp : 0 < w := Nat.succ_pos _
  have lb : w ≤ w*gain := by simpa using Nat.mul_le_mul_left w pos
  have ub := (represents w wp).mp (always w wp)
  exact Nat.not_le_of_lt (Nat.lt_of_le_of_lt lb ub) (Nat.le_succ _)

/- p. 149 n. 33. Both choices concern one and the same toss.
   Each unit is $500,000. -/
def coupon (side result : Bool) : Nat := if result = side then 5 else 0

theorem sameToss :
    (∀ s, (∃ r, coupon s r = 0) ∧ (∃ r, coupon s r = 5)) ∧
    (∀ r, coupon true r + coupon false r = 5 ∧
      2 < coupon true r + coupon false r) := by
  refine ⟨fun s => ⟨⟨!s,?_⟩,⟨s,?_⟩⟩,fun r => ?_⟩
  · cases s <;> decide
  · cases s <;> decide
  · cases r <;> decide

/- Clark, pp. 8–10, 14. The object sought and the motive for locating
   it belong to different types. Vary what other motives are held. -/
def LocalSearch {P X M : Type} (seek : P → X → Prop) (locate : X → M)
    (has : P → M → Prop) := ∀ p x, seek p x → has p (locate x)

def SharedMotive {P X M : Type} (seek : P → X → Prop) (has : P → M → Prop) :=
  ∃ m, ∀ p x, seek p x → has p m

theorem search :
    ∀ {P X M : Type} (seek : P → X → Prop) (locate : X → M),
    (∀ has, LocalSearch seek locate has → SharedMotive seek has) ↔
    ∃ m, ∀ p x, seek p x → ∃ y, seek p y ∧ locate y = m := by
  intro P X M seek locate
  constructor
  · intro all
    exact all (fun p m => ∃ y, seek p y ∧ locate y = m)
      (fun _ x s => ⟨x, s, rfl⟩)
  · rintro ⟨m, common⟩ has localRule
    refine ⟨m, ?_⟩
    intro p x s
    obtain ⟨y, t, rfl⟩ := common p x s
    exact localRule p y t

/- Reply to Clark, pp. 33–34. Having the aim already and conforming
   to its conditional content are separate assumptions. -/
theorem considered :
    ∀ {A : Type} (weigh aimAt act sense : A → Prop),
    (∀ a, weigh a → aimAt a) → (∀ a, aimAt a → act a → sense a) →
    (∃ a, weigh a ∧ ¬ sense a) → (∃ b, weigh b ∧ act b) →
    ∃ a b, a ≠ b ∧ (weigh a ∧ aimAt a ∧ ¬ sense a ∧ ¬ act a) ∧
      (weigh b ∧ aimAt b ∧ act b ∧ sense b) := by
  rintro A weigh aimAt act sense early guided ⟨a, wa, na⟩ ⟨b, wb, db⟩
  have sb := guided b (early b wb) db
  exact ⟨a, b, fun e => na (e.symm ▸ sb),
    ⟨wa, early a wa, na, fun d => na (guided a (early a wa) d)⟩,
    wb, early b wb, db, sb⟩

/- Reply to Schapiro, p. 36. A disposition can be acquired by
   enacting it. A lapse and a failure to notice it are distinct. -/
def MadeGood {T : Type} (enact acquireThrough : T → Prop) (t : T) :=
  enact t ∧ acquireThrough t

theorem brave :
    ∀ {T : Type} (rely enact acquireThrough notice : T → Prop) (past now : T),
    rely past → MadeGood enact acquireThrough past →
    rely now → ¬ enact now → ¬ notice now →
    past ≠ now ∧ (∃ t, rely t ∧ MadeGood enact acquireThrough t) ∧
    (rely now ∧ ¬ MadeGood enact acquireThrough now ∧ ¬ notice now) := by
  intro T rely enact acquireThrough notice past now was good trusts fails unaware
  exact ⟨fun e => fails (e ▸ good.1), ⟨past, was, good⟩,
    trusts, fun h => fails h.1, unaware⟩

/- Reply to D'Arms, p. 38. The residual influences are those left
   when regular external interventions are factored out. -/
def Retained {F : Type} (regular intrinsic : F → Prop) (f : F) :=
  ¬ (regular f ∧ ¬ intrinsic f)

theorem disgust :
    ∀ {F : Type} (regular intrinsic : F → Prop) (meal joke : F)
      (makesSense : (F → Prop) → Prop) (funny : Prop),
    regular meal → ¬ intrinsic meal → intrinsic joke →
    (funny → makesSense (Retained regular intrinsic)) →
    (Retained regular intrinsic joke → ¬ makesSense (Retained regular intrinsic)) →
    ¬ Retained regular intrinsic meal ∧ Retained regular intrinsic joke ∧ ¬ funny := by
  intro F regular intrinsic meal joke makesSense funny r m j need fails
  have kept : Retained regular intrinsic joke := fun off => off.2 j
  exact ⟨fun keep => keep ⟨r, m⟩, kept, fun f => fails kept (need f)⟩

/- Willing the Law, pp. 413–14. Bracketing reasons of more
   specific identities leaves the reasons of the underlying identity. -/
def heldBack {R : Type} (current base : R → Prop) (r : R) :=
  current r ∧ ¬base r

theorem stepOut :
    ∀ {R : Type} (current base : R → Prop) (supports : (R → Prop) → Prop),
    (∀ r, base r → current r) → supports base → ¬supports current →
    (∃ r, heldBack current base r) ∧
    supports (fun r => current r ∧ ¬heldBack current base r) := by
  intro R current base supports sub yes no
  constructor
  · apply Classical.byContradiction
    intro none
    have eq : current = base := by
      funext r
      exact propext ⟨fun h => Classical.byContradiction fun n => none ⟨r,h,n⟩, sub r⟩
    exact no (eq.symm ▸ yes)
  · have eq : (fun r => current r ∧ ¬heldBack current base r) = base := by
      funext r
      exact propext ⟨fun h => Classical.byContradiction fun n => h.2 ⟨h.1,n⟩,
        fun b => ⟨sub r b,fun held => held.2 b⟩⟩
    rw [eq]
    exact yes

/- Motivation by Ideal, pp. 425–7. A background motive either
   restrains the game or comes into view and breaks it up. -/
theorem pulled :
    ∀ (supervises restrains noticed interrupts : Prop),
    (supervises → restrains ∨ (noticed ∧ interrupts)) →
    (supervises → ¬ interrupts → restrains) ∧
    (supervises → ¬ restrains → noticed ∧ interrupts) ∧
    (¬ restrains → ¬ interrupts → ¬ supervises) := by
  intro supervises restrains noticed interrupts ways
  have stop : supervises → ¬ restrains → noticed ∧ interrupts :=
    fun s no => (ways s).resolve_left no
  exact ⟨fun s go => (ways s).resolve_right (fun h => go h.2), stop,
    fun no go s => go (stop s no).2⟩

/- Persons in Prospect, pp. 122–4. Retrospection draws on an
   acquaintance unavailable at the time of the decision. -/
theorem retrospect :
    ∀ {D P : Type} (child : D → P) (regret glad : D → Prop) (a b : D)
      (metThen reasonFromMeeting : Prop),
    child a = child b → regret a → glad b → ¬ regret b →
    (reasonFromMeeting → metThen) → ¬ metThen →
    (child a = child b ∧ a ≠ b ∧ regret a ∧ glad b) ∧ ¬ reasonFromMeeting := by
  intro D P child regret glad a b metThen reasonFromMeeting same earlier happy no need never
  exact ⟨⟨same, fun e => no (e ▸ earlier), earlier, happy⟩, fun r => never (need r)⟩

/- Beyond Price, p. 125. The reason to finish a project may be
   contingent on its having been started. -/
theorem extension :
    ∀ {H : Type} (started improves reason : H → Prop) (life unborn : H),
    started life → improves life → ¬ started unborn →
    (∀ h, started h → improves h → reason h) →
    (∀ h, reason h → started h) →
    reason life ∧ ¬ reason unborn := by
  intro H started improves reason life unborn began better never gives needs
  exact ⟨gives life began better, fun h => never (needs unborn h)⟩

/- The Story of Rational Action, p. 134 n. 15. An offer records
   the prize one keeps and the alternative one forgoes. -/
inductive Prize where | f | g | h
  deriving DecidableEq
def forgoing (held givenUp : Prize) := (held, givenUp)
def Trade (bag price next : Nat) (get give : Prize) (result : Prize × Prize) :=
  next + price = bag ∧ result = forgoing get give

theorem pump :
    ∀ (w a b c x y z : Nat) (first second third : Prize × Prize),
    0 < x → 0 < y → 0 < z →
    Trade w x a .g .h first → Trade a y b .f .g second → Trade b z c .h .f third →
    c + x + y + z = w ∧ c < w ∧ third ≠ forgoing .h .g ∧
    (∀ d t fourth, 0 < t → Trade c t d .g .h fourth →
      fourth = first ∧ d + y + z + t = a ∧ d < a) := by
  rintro w a b c x y z first second third xp yp zp ⟨one, rfl⟩ ⟨two, rfl⟩ ⟨three, rfl⟩
  refine ⟨by omega,by omega,by decide,?_⟩
  rintro d t fourth tp ⟨four, rfl⟩
  exact ⟨rfl,by omega,by omega⟩

/- Survivor guilt, pp. 210–11. Possible vicarious resentment and
   warranted resentment enter at different steps. -/
theorem thirdParty :
    ∀ {P : Type} (alive canResent grounds : P → Prop) (dead survivor : P)
      (anxietyRational : Prop),
    ¬ alive dead → (∀ x, canResent x → alive x) →
    (∃ x, x ≠ survivor ∧ canResent x) →
    (∀ x, canResent x → grounds x → anxietyRational) →
    ¬ canResent dead ∧ ∃ x, x ≠ dead ∧ x ≠ survivor ∧ canResent x ∧
      (grounds x → anxietyRational) := by
  rintro P alive canResent grounds dead survivor anxietyRational died living
    ⟨w, other, may⟩ warrant
  have no : ¬ canResent dead := fun h => died (living dead h)
  exact ⟨no, w, fun same => no (same ▸ may), other, may, warrant w may⟩

end Read.Velleman

namespace Scope.Velleman
open Read.Velleman

/-- 把支持它的动机从获胜组合中去掉。 -/
theorem altered_reinforcement : ¬ (
    ∀ {M : Type} (best : M → Prop) (backs : M → M → Prop) (wins : (M → Prop) → Prop) (m d : M), best m → (∀ x, best x → backs d x) → ¬ wins (fun x => x = m) → (backs d m → wins (Backed m d)) → d ≠ m ∧ backs d m ∧ ∃ g, wins g ∧ g m ∧ ¬ g d) := by
  intro h
  have claim := h (fun x : Nat => x = 0) (fun d x => d = 1 ∧ x = 0)
    (fun g => g 0 ∧ g 1) 0 1 rfl (fun _ e => ⟨rfl, e⟩)
    (fun v => Nat.noConfusion v.2)
    (fun _ => ⟨Or.inl rfl, Or.inr rfl⟩)
  obtain ⟨g, won, _, missed⟩ := claim.2.2
  exact missed won.2

/-- 把受邀后可以不到场，读成仍保有未获邀请而缺席这一选项。 -/
theorem altered_invitation : ¬ (
    ∀ (pref : Dinner → Dinner → Prop), (∀ x y z, pref x y → pref y z → pref x z) → pref .absent .attend → pref .attend .decline → after .attend ∧ after .decline ∧ after .absent ∧ (∀ d, after d → d ≠ .attend → pref .attend d) ∧ (∀ d, after d → pref .absent d)) := by
  intro h
  let p : Dinner → Dinner → Prop := fun a b =>
    (a = .absent ∧ b ≠ .absent) ∨ (a = .attend ∧ b = .decline)
  have tr : ∀ a b c, p a b → p b c → p a c := by
    rintro a b c (⟨rfl, ne⟩ | ⟨rfl, rfl⟩) (⟨eq, _⟩ | ⟨_, rfl⟩)
    · exact False.elim (ne eq)
    · exact Or.inl ⟨rfl, by decide⟩
    · cases eq
    · contradiction
  have bad := (h p tr (Or.inl ⟨rfl, by decide⟩) (Or.inr ⟨rfl, rfl⟩)).2.2.1
  rcases bad with eq | eq <;> cases eq

end Scope.Velleman
