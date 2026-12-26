namespace Read.MacFarlane

/- Philosophical Logic §2.1.3. n objects, c cows, g grass-eating cows. -/
def Most (n successes : Nat) := n < 2 * successes

theorem cows (n c : Nat) (someCows : 0 < c) (few : 2*c < n) :
    (Most n (n-c+0) ∧ ¬ Most c 0) ∧ (Most c c ∧ ¬ Most n c) := by
  unfold Most
  omega

/- Acceptance preservation versus counting the counterinstances to
   a conclusion. Must is evaluated at the current information state. -/
def Accept {W : Type} (i p : W → Prop) := ∀ w, i w → p w
def Must {W : Type} (i p : W → Prop) : W → Prop := fun _ => Accept i p

theorem mustInference {W : Type} (i p : W → Prop)
    (live : ∃ w, i w ∧ p w) (openCase : ∃ w, i w ∧ ¬p w) :
    (∀ s, Accept s p → Accept s (Must s p)) ∧
    ¬ (∀ w, i w → p w → Must i p w) := by
  obtain ⟨w,hw,h⟩ := live
  obtain ⟨v,hv,n⟩ := openCase
  exact ⟨fun _ h _ _ => h,fun all => n (all w hw h v hv)⟩

/- Retraction. One standing assertion made at s, withdrawn at r.
   Notice at k is a fact about a particular hearer. -/
def Standing (s r t : Nat) := s ≤ t ∧ t < r
def BeforeNotice (s k t : Nat) := s ≤ t ∧ t < k

theorem delay (s r k : Nat) (order : s < r) (notice : r ≤ k) :
    (∀ t, Standing s r t → BeforeNotice s k t) ∧
    (∀ t, BeforeNotice s k t ∧ ¬Standing s r t ↔ r ≤ t ∧ t < k) ∧
    ((∃ t, BeforeNotice s k t ∧ ¬Standing s r t) ↔ r < k) := by
  unfold Standing BeforeNotice
  refine ⟨by omega, ?_, ?_⟩
  · intro t
    omega
  · constructor
    · rintro ⟨t,b,n⟩
      omega
    · intro h
      exact ⟨r,by omega⟩

/- §8.3. In this fragment actual truth and belief are held fixed.
   Only the exclusion of relevant error possibilities varies. -/
def Clears {W : Type} (relevant possible p : W → Prop) :=
  ∀ w, relevant w → possible w → p w

theorem standards {W : Type} (low high : W → Prop) :
    (∀ s p, Clears high s p → Clears low s p) ↔ ∀ x, low x → high x := by
  constructor
  · intro h x lowX
    exact h (fun _ => True) high (fun _ r _ => r) x lowX trivial
  · exact fun h _ _ ch w l => ch w (h w l)

/- Tomorrow. The two contexts must have compatible histories.
   Settledness quantifies at the earlier node even when read later. -/
def AtBoth {H : Type} (u a p : H → Prop) :=
  ∀ h, u h → a h → p h

theorem settled {H : Type} (u a : H → Prop) (live : ∃ h, u h ∧ a h) :
    (∀ p, AtBoth u a p → AtBoth u a (fun _ => Accept u p)) ↔
    ∀ h, u h → a h := by
  constructor
  · intro rule
    obtain ⟨x,hx,ax⟩ := live
    exact rule a (fun _ _ z => z) x hx ax
  · exact fun covers _ h _ _ _ y hy => h y hy (covers y hy)

theorem openBranch {H : Type} (u p : H → Prop)
    (yes : ∃ h, u h ∧ p h) (no : ∃ h, u h ∧ ¬ p h) :
    ¬ AtBoth u u p ∧ ¬ AtBoth u u (fun h => ¬ p h) ∧
    AtBoth u u (fun h => p h ∨ ¬ p h) ∧
    AtBoth u p p ∧ ¬ AtBoth u p (fun _ => Accept u p) := by
  obtain ⟨x,xu,xp⟩ := yes
  obtain ⟨y,yu,yn⟩ := no
  exact ⟨fun h => yn (h y yu yu),fun h => h x xu xu xp,
    fun h _ _ => Classical.em (p h),fun _ _ z => z,fun f => yn (f x xu xp y yu)⟩

/- 2025. The positive part of settledness suffices if the positive
   branch is live and the believer tracks it exactly across histories. -/
theorem anticipation {H : Type} (u future anticipates : H → Prop)
    (yes : ∃ h, u h ∧ future h) (no : ∃ h, u h ∧ ¬ future h)
    (tracks : ∀ h, u h → (anticipates h ↔ future h)) :
    ¬ (∀ h, u h → anticipates h → Accept u anticipates) := by
  obtain ⟨x,hx,px⟩ := yes
  obtain ⟨y,hy,ny⟩ := no
  intro fixed
  exact ny ((tracks y hy).mp (fixed x hx ((tracks x hx).mpr px) y hy))

/- §11.7, E and F. antecedent events only, consequent q(i,w).
   The restricted state is inhabited and the conditional is accepted. -/
def Possible {W : Type} (i : W → Prop) (q : (W → Prop) → W → Prop) :=
  ∃ w, i w ∧ q i w

theorem liftPossible {W : Type} (i p : W → Prop) (q : (W → Prop) → W → Prop)
    (live : ∃ w, i w ∧ p w)
    (restricted : ∀ w, i w ∧ p w → q (fun x => i x ∧ p x) w)
    (stable : ∀ w, i w ∧ p w → q (fun x => i x ∧ p x) w → q i w) :
    Possible i q := by
  obtain ⟨w,h⟩ := live
  exact ⟨w,h.1,stable w h (restricted w h)⟩

/- §12.2, deletion at a stricter standard. -/
def Filtered {X : Type} (archive pass : X → Prop) := fun x => archive x ∧ pass x

theorem irreversible {X : Type} (a b : X → Prop) :
    (∀ log x, Filtered (Filtered log a) b x ↔ Filtered log b x) ↔
    ∀ x, b x → a x := by
  constructor
  · intro all x y
    exact ((all (fun _ => True) x).mpr ⟨trivial,y⟩).1.2
  · intro sub log x
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,sub x h.2⟩,h.2⟩⟩

/- Word and Plan §3.2. Only the height and plan's threshold matter. -/
def Tall (height threshold : Nat) := threshold ≤ height
def Update (cg : Nat → Nat → Prop) := fun h t => cg h t ∧ Tall h t

theorem richard :
    (∀ t, Tall 189 t ↔ t ≤ 189) ∧
    (∀ h, Tall h 189 ↔ 189 ≤ h) ∧
    (∀ h, h = 189 → Tall h 189) ∧ ¬ (∀ h, Tall h 189 → h = 189) :=
  ⟨fun _ => Iff.rfl,fun _ => Iff.rfl,fun h e => e ▸ Nat.le_refl _,
    fun h => by have bad := h 190 (by unfold Tall; decide); omega⟩

/- Different surviving pairs even when both one-coordinate projections
   are unchanged. -/
theorem mixed (lo hi : Nat) (lt : lo < hi) :
    let g := fun h t => lo ≤ h ∧ h ≤ hi ∧ lo ≤ t ∧ t ≤ hi
    (∀ h, (∃ t, Update g h t) ↔ lo ≤ h ∧ h ≤ hi) ∧
    (∀ t, (∃ h, Update g h t) ↔ lo ≤ t ∧ t ≤ hi) ∧
    g lo hi ∧ ¬ Update g lo hi := by
  intro g
  refine ⟨fun h => ?_,fun t => ?_,?_,?_⟩
  · exact ⟨fun ⟨_,s,_⟩ => ⟨s.1,s.2.1⟩,fun z => ⟨h,⟨z.1,z.2,z⟩,Nat.le_refl _⟩⟩
  · exact ⟨fun ⟨_,s,_⟩ => s.2.2,fun z => ⟨t,⟨z.1,z.2,z⟩,Nat.le_refl _⟩⟩
  · exact ⟨Nat.le_refl _,Nat.le_of_lt lt,Nat.le_of_lt lt,Nat.le_refl _⟩
  · exact fun h => Nat.not_le_of_gt lt h.2

def Boundary (t n : Nat) := t ≤ n ∧ ¬ t ≤ n-1

theorem sorites (plans : Nat → Prop) (pos : ∀ t, plans t → 1 < t) :
    (∀ t, plans t → ∃ n, Boundary t n) ∧
    ((∃ n, ∀ t, plans t → Boundary t n) ↔ ∃ n, ∀ t, plans t → t = n) := by
  have atCut (t n : Nat) (ok : plans t) : Boundary t n ↔ t = n := by
    have hp := pos t ok
    unfold Boundary
    omega
  refine ⟨fun t ok => ⟨t,(atCut t t ok).mpr rfl⟩,?_⟩
  exact ⟨fun ⟨n,h⟩ => ⟨n,fun t ok => (atCut t n ok).mp (h t ok)⟩,
    fun ⟨n,h⟩ => ⟨n,fun t ok => (atCut t n ok).mpr (h t ok)⟩⟩

theorem repeatAssertion (g : Nat → Nat → Prop) (h t : Nat) :
    Update (Update g) h t ↔ Update g h t :=
  ⟨And.left, fun h => ⟨h,h.2⟩⟩

def options (t : Nat) := 185 ≤ t ∧ t ≤ 200

theorem bill :
    (∀ h, (∃ t, options t ∧ Tall h t) ↔ 185 ≤ h) ∧
    (options 200 ∧ 185 ≤ 195 ∧ ¬ Tall 195 200) := by
  unfold options Tall
  refine ⟨fun h => ⟨?_,fun p => ⟨185,by decide,p⟩⟩,by decide⟩
  exact fun ⟨_,s,p⟩ => Nat.le_trans s.1 p

/- Philosophical Logic ch. on inferentialism. Introduction and
   elimination compose to give every consequence between old formulas. -/
theorem tonk {S : Type} (derives : S → S → Prop)
    (cut : ∀ a b c, derives a b → derives b c → derives a c) :
    (∃ op : S → S → S, (∀ a b, derives a (op a b)) ∧
                         (∀ a b, derives (op a b) b)) ↔
    ∀ a b, derives a b := by
  constructor
  · rintro ⟨op,i,e⟩ a b
    exact cut a (op a b) b (i a b) (e a b)
  · exact fun all => ⟨fun a _ => a,fun a _ => all a a,fun a b => all a b⟩

/- Belief: What is it Good for?, §2. Gross dollar amounts represented
   by total gains and total losses over equally likely cases. -/
theorem familyBet (s n : Nat) (pop : 0 < n) (bounded : s ≤ n)
    (cred : 100*s ≤ 99*n) :
    s < 100*(n-s) ∧ (s > 100*(n-s) ↔ 100*n < 101*s) := by
  omega

/- Abelard paper §§4.1–2. For all terms, validity with both premises.
   Keeping only the second premise works uniformly in the last term
   just when the first inclusion actually holds. -/
theorem barbara {A : Type} (men stones : A → Prop) :
    (∀ asses, Accept stones asses → Accept men asses) ↔ Accept men stones :=
  ⟨fun h => h stones (fun _ s => s),fun sub _ h x m => h x (sub x m)⟩

/- Double Vision. HP2 expressed with a relation; no choice of names. -/
def UniqueNumber {C N : Type} (n : N → C → Prop) (f : C) :=
  ∃ x, n x f ∧ ∀ y, n y f → y = x

def HP2 {C N : Type} (n : N → C → Prop) (e : C → C → Prop) :=
  ∀ f g, (UniqueNumber n f ∧ UniqueNumber n g ∧ ∀ x, n x f ↔ n x g) ↔ e f g

theorem numerals {C N : Type} (n : N → C → Prop) (e : C → C → Prop)
    (self : ∀ f, e f f) :
    HP2 n e ↔ (∀ f, UniqueNumber n f) ∧
        ∀ f g x y, n x f → n y g → (x = y ↔ e f g) := by
  constructor
  · intro hp
    have each (f : C) := ((hp f f).mpr (self f)).1
    refine ⟨each, ?_⟩
    intro f g x y nx ny
    obtain ⟨a,_,fa⟩ := each f
    obtain ⟨b,_,gb⟩ := each g
    constructor
    · rintro rfl
      apply (hp f g).mp
      refine ⟨each f,each g,fun z => ⟨fun fz => ?_,fun gz => ?_⟩⟩
      · rw [(fa z fz).trans (fa x nx).symm]
        exact ny
      · rw [(gb z gz).trans (gb x ny).symm]
        exact nx
    · intro eq
      exact (gb x ((((hp f g).mpr eq).2.2 x).mp nx)).trans (gb y ny).symm
  · rintro ⟨all,agree⟩ f g
    constructor
    · rintro ⟨_,_,same⟩
      obtain ⟨x,nx,_⟩ := all f
      exact (agree f g x x nx ((same x).mp nx)).mp rfl
    · intro eq
      obtain ⟨a,fa,_⟩ := all f
      obtain ⟨b,gb,_⟩ := all g
      refine ⟨all f,all g,fun z => ⟨fun nz => ?_,fun nz => ?_⟩⟩
      · rw [(agree f g z b nz gb).mpr eq]
        exact gb
      · rw [← (agree f g a z fa nz).mpr eq]
        exact fa

/- The Logic of Confusion. Two advisers, no abstentions. The two
   answers to each query are retained but not who gave which. -/
def Reports (p : Bool → Prop) := (∃ a, p a) ∧ ∃ a, ¬ p a
def Joined (p q : Bool → Prop) := ∃ a, p a ∧ q a

theorem crossed :
    ¬ ∃ outcome : Prop, ∀ p q, Reports p → Reports q → (outcome ↔ Joined p q) := by
  let p := fun a : Bool => a = true
  let q := fun a : Bool => a = false
  have rp : Reports p := ⟨⟨true,rfl⟩,⟨false,by decide⟩⟩
  have rq : Reports q := ⟨⟨false,rfl⟩,⟨true,by decide⟩⟩
  rintro ⟨outcome,h⟩
  have yes := (h p p rp rp).mpr ⟨true,rfl,rfl⟩
  have no : ¬ Joined p q := by
    rintro ⟨a,s,t⟩
    exact Bool.noConfusion (s.symm.trans t)
  exact no ((h p q rp rq).mp yes)

/- Retraction indicators as rival rules, not both endorsed. -/
theorem silence (learned withdraw : Prop) (k : learned) (s : ¬ withdraw) :
    (withdraw → learned) ∧ ¬ (learned → withdraw) :=
  ⟨fun _ => k,fun r => s (r k)⟩

/- Nonindexical Contextualism. A world held fixed while the extension
   assigned at different circumstances varies. -/
theorem chiara (h a b : Nat) (small : a ≤ h) (team : h < b) :
    let p := Tall h
    p a ∧ ¬ p b ∧ ¬ (∀ c d, p c ↔ p d) :=
  ⟨small,Nat.not_le_of_gt team,fun eq => Nat.not_le_of_gt team ((eq a b).mp small)⟩

/- Reply to Raffman. "Probably" is here tested in a strict majority
   model, with China and Japan exclusive but not necessarily exhaustive. -/
theorem japan (china jap all : Nat) (openC : 0 < china) (even : china = jap)
    (apart : china + jap ≤ all) :
    ¬ Most all china ∧ china ≠ 0 ∧ jap < all := by
  unfold Most
  omega

/- An illustration, not historical probabilities. The likelihood of
   the evidence given H is one fourth its likelihood given ¬H. -/
theorem startingPoints (forH againstH : Nat) :
    (Most (forH + 4*againstH) forH ↔ 4*againstH < forH) ∧
    Most (9 + 4*1) 9 ∧ ¬ Most (3 + 4*1) 3 := by
  unfold Most
  omega

/- Kolodny & MacFarlane (2010), §§4.3–4.5, versus Assessment
   Sensitivity (2014), p.270 n.25. Fix context, assignment and time. -/
abbrev State (W : Type) := W → Prop
abbrev Sentence (W : Type) := State W → W → Prop

def Throughout {W : Type} (p : Sentence W) (i : State W) := Accept i (p i)

def MaxAt {W : Type} (p : Sentence W) (i k : State W) :=
  Accept k i ∧ Throughout p k ∧
    ∀ j, Accept k j → Accept j i → Throughout p j → Accept j k

def Earlier {W : Type} (p q : Sentence W) (i : State W) (w : W) :=
  ∀ k, MaxAt p i k → q k w
def Later {W : Type} (p q : Sentence W) (i : State W) :=
  ∀ k, MaxAt p i k → Throughout q k
def Boxed {W : Type} (q : Sentence W) : Sentence W := fun k _ => Throughout q k
def Fixed {W : Type} (p : Sentence W) :=
  ∀ (i j : State W) w, p i w ↔ p j w
def Uniform {W : Type} (p : Sentence W) :=
  ∀ (i : State W) w v, p i w ↔ p i v

theorem boxed {W : Type} (p q : Sentence W) (i : State W) (w : W) :
    Later p q i ↔ Earlier p (Boxed q) i w := Iff.rfl

theorem quasi {W : Type} (p q : Sentence W) (i : State W)
    (ante : Throughout p i) (hyp : ∀ v, i v → Earlier p q i v) :
    Throughout q i :=
  fun w iw => hyp w iw i ⟨fun _ h => h,ante,fun _ _ sub _ => sub⟩

/- Compare inclusion within i with inclusion over all states.
   If the tautology is accepted, a globally maximal state must be total. -/
def Unbounded {W : Type} (p : Sentence W) (i k : State W) :=
  Accept k i ∧ Throughout p k ∧ ∀ j, Accept k j → Throughout p j → Accept j k

theorem ceiling {W : Type} (i : State W) (inside : ∃ w, i w) (outside : ∃ w, ¬ i w) :
    let t : Sentence W := fun _ _ => True
    let f : Sentence W := fun _ _ => False
    MaxAt t i i ∧ ¬ Later t f i ∧ (∀ k, Unbounded t i k → Throughout f k) := by
  intro t f
  obtain ⟨a,ha⟩ := inside
  obtain ⟨b,hb⟩ := outside
  have maxi : MaxAt t i i := ⟨fun _ h => h,fun _ _ => trivial,fun _ _ sub _ => sub⟩
  refine ⟨maxi,fun h => h i maxi a ha,?_⟩
  intro k u
  exact False.elim (hb (u.1 b (u.2.2 (fun _ => True)
    (fun _ _ => trivial) (fun _ _ => trivial) b trivial)))

/- If p is insensitive to information, its largest state can be
   written down directly, with no finiteness or choice assumptions. -/
theorem restrict {W : Type} (p : Sentence W) (i k : State W) (fixed : Fixed p) :
    MaxAt p i k ↔ ∀ w, k w ↔ i w ∧ p i w := by
  constructor
  · intro h
    let l := fun x => i x ∧ p i x
    have kl : Accept k l := fun w kw => ⟨h.1 w kw,(fixed k i w).mp (h.2.1 w kw)⟩
    have lk := h.2.2 l kl (fun _ e => e.1) (fun w we => (fixed i l w).mp we.2)
    exact fun w => ⟨kl w,lk w⟩
  · intro h
    exact ⟨fun w e => ((h w).mp e).1,fun w e => (fixed i k w).mp ((h w).mp e).2,
      fun j _ ji pj w jw => (h w).mpr ⟨ji w jw,(fixed j i w).mp (pj w jw)⟩⟩

theorem restrictedMP {W : Type} (p q : Sentence W) (i : State W) (w : W)
    (side : Uniform p ∨ Fixed p) (stable : Fixed q) (live : i w)
    (actual : p i w) (cond : Earlier p (Boxed q) i w) : q i w := by
  cases side with
  | inl hp =>
    exact cond i ⟨fun _ h => h,fun v _ => (hp i w v).mp actual,
      fun _ _ h _ => h⟩ w live
  | inr hp =>
    let l := fun v => i v ∧ p i v
    have maxL := (restrict p i l hp).mpr (fun _ => Iff.rfl)
    exact (stable l i w).mp (cond l maxL w ⟨live,actual⟩)

/- Material implication remains untouched. Abstract the specific
   ranking used in the miners case: A is selected iff all remaining
   locations are A (on nonempty states). -/
theorem shaft {W : Type} (i a : State W) (w : W)
    (live : i w) (isA : a w) (alsoB : ∃ b, i b ∧ ¬ a b) :
    let p : Sentence W := fun _ => a
    let q : Sentence W := Boxed p
    i w ∧ p i w ∧ Earlier p q i w ∧ Later p q i ∧ ¬q i w := by
  intro p q
  obtain ⟨b,here,nb⟩ := alsoB
  exact ⟨live,isA,fun _ m => m.2.1,fun _ m _ _ => m.2.1,
    fun h => nb (h b here)⟩

def KnownShaft {W : Type} (a : State W) : Sentence W :=
  fun i _ => Accept i a ∨ Accept i (fun w => ¬ a w)

theorem incomparable {W : Type} (i a : State W)
    (someA : ∃ x, i x ∧ a x) (someB : ∃ x, i x ∧ ¬ a x) :
    let ka := fun x => i x ∧ a x
    let kb := fun x => i x ∧ ¬ a x
    let p := KnownShaft a
    MaxAt p i ka ∧ MaxAt p i kb ∧ ¬ Accept ka kb ∧ ¬ Accept kb ka ∧
    ¬ Later p (fun _ => a) i ∧ ¬ Later p (fun _ x => ¬ a x) i := by
  intro ka kb p
  obtain ⟨x,hx⟩ := someA
  obtain ⟨y,hy⟩ := someB
  have ma : MaxAt p i ka := by
    refine ⟨fun _ h => h.1,fun _ _ => Or.inl (fun _ h => h.2),?_⟩
    intro j inc sub acc v jv
    cases acc x (inc x hx) with
    | inl h => exact ⟨sub v jv,h v jv⟩
    | inr h => exact False.elim (h x (inc x hx) hx.2)
  have mb : MaxAt p i kb := by
    refine ⟨fun _ h => h.1,fun _ _ => Or.inr (fun _ h => h.2),?_⟩
    intro j inc sub acc v jv
    cases acc y (inc y hy) with
    | inl h => exact False.elim (hy.2 (h y (inc y hy)))
    | inr h => exact ⟨sub v jv,h v jv⟩
  exact ⟨ma,mb,fun h => (h x hx).2 hx.2,fun h => hy.2 (h y hy).2,
    fun h => hy.2 (h kb mb y hy),fun h => h ka ma x hx hx.2⟩

def InDoubt {W : Type} (b : State W) : Sentence W :=
  fun i w => b w ∧ ∃ x, i x ∧ ¬ b x

theorem boston {W : Type} (b i : State W) (q : Sentence W) :
    (Throughout (InDoubt b) i ↔ ∀ w, ¬ i w) ∧ Later (InDoubt b) q i := by
  have empty (s : State W) (h : Throughout (InDoubt b) s) : ∀ w, ¬ s w := by
    intro w hw
    obtain ⟨x,hx,n⟩ := (h w hw).2
    exact n (h x hx).1
  exact ⟨⟨empty i,fun n w hw => False.elim (n w hw)⟩,
    fun k m v h => False.elim (empty k m.2.1 v h)⟩

/- Contrast the two truth clauses before inserting a covert box. -/
theorem unchangedWorld {W : Type} (i b : State W) (w : W)
    (live : i w) (yes : b w) (no : ∃ x, i x ∧ ¬ b x) :
    let p : Sentence W := fun _ _ => True
    let q : Sentence W := fun _ => b
    i w ∧ Earlier p q i w ∧ ¬ Later p q i := by
  intro p q
  obtain ⟨x,ix,nx⟩ := no
  exact ⟨live,fun _ _ => yes,fun l =>
    nx (l i ⟨fun _ h => h,fun _ _ => trivial,fun _ _ h _ => h⟩ x ix)⟩

/- MacFarlane's reading of Poetics 11. Classify a single change
   under two descriptions. Test equality of the two extensions. -/
theorem turning {E : Type} (fortune learning plot : E → Prop) :
    (∀ e, (fortune e ∧ learning e) ↔ (fortune e ∧ plot e)) ↔
    ∀ e, fortune e → (learning e ↔ plot e) := by
  constructor
  · intro eq e f
    exact ⟨fun l => ((eq e).mp ⟨f,l⟩).2,fun p => ((eq e).mpr ⟨f,p⟩).2⟩
  · intro h e
    exact ⟨fun ⟨f,l⟩ => ⟨f,(h e f).mp l⟩,fun ⟨f,p⟩ => ⟨f,(h e f).mpr p⟩⟩

/- Word and Plan pp.157–8. In thousands of dollars. -/
def Fred (happy : Prop) (threshold : Nat) := ¬ (Tall 400 threshold ∧ happy)

theorem pay (t : Nat) (p : Prop) :
    (t ≤ 300 → (Fred p t ↔ ¬p)) ∧ (p → (Fred p t ↔ 400 < t)) := by
  unfold Fred Tall
  exact ⟨fun lo => ⟨fun deny h => deny ⟨by omega,h⟩,fun n pair => n pair.2⟩,
    fun h => ⟨fun n => Nat.lt_of_not_ge (fun low => n ⟨low,h⟩),
      fun high x => Nat.not_le_of_gt high x.1⟩⟩

theorem linked :
    (∀ t, ∃ h, Fred h t) ∧ (∀ h, ∃ t, Fred h t) ∧
    ¬ ∃ (worlds : Prop → Prop) (plans : Nat → Prop),
        ∀ h t, Fred h t ↔ (worlds h ∧ plans t) := by
  have hi (h : Prop) : Fred h 401 := fun x => Nat.not_le_of_gt (by decide) x.1
  have no (t : Nat) : Fred False t := And.right
  refine ⟨fun t => ⟨False,no t⟩,fun h => ⟨401,hi h⟩,?_⟩
  rintro ⟨_,_,decomp⟩
  have both := (decomp True 400).mpr
    ⟨((decomp True 401).mp (hi True)).1,((decomp False 400).mp (no 400)).2⟩
  exact both ⟨Nat.le_refl _,trivial⟩

/- Word and Plan eq. 6.2. n states, equal prior; likelihood 1
   in each. Compare denominator conventions by cross multiplication. -/
theorem normalize (n : Nat) (positive : 1 < n) :
    let printed := n
    let weighted : Nat := 1
    1 + 0 < printed ∧ n < n * printed ∧ n = n * weighted := by
  intro printed weighted
  have prod := Nat.mul_le_mul_left n (show 2 ≤ printed from positive)
  exact ⟨positive,by omega,(Nat.mul_one _).symm⟩

/- pp.178–180. Multiply literal probabilities by six before taking
   fourth powers. ab and ac are the two contributions to "meat" in
   a common denominator omitting the uniform prior. -/
theorem menu :
    let b : Nat := 3^4 + 6^4 + 2^4
    let c : Nat := 3^4 + 0^4 + 2^4
    let ab := 3^4*c
    let ac := 3^4*b
    b = 1393 ∧ c = 97 ∧
      297*(3*b*c) < 1000*(ab+ac) ∧ 1000*(ab+ac) < 298*(3*b*c) ∧
      1490*ab = 97*(ab+ac) ∧ 65*(ab+ac) < 1000*ab ∧ 1000*ab < 66*(ab+ac) := by
  decide

/- p.189 n.12. Four pairs initially equiprobable. The absent upper
   threshold at the lower height would reappear under independence. -/
def keepPair (h t : Nat) : Nat := if t ≤ h then 1 else 0
theorem marginals (a b : Nat) (step : a < b) :
    let low := keepPair a a + keepPair a b
    let high := keepPair a b + keepPair b b
    let total := low + keepPair b a + keepPair b b
    total = 3 ∧ low = 1 ∧ high = 1 ∧ keepPair a b * total ≠ low * high := by
  simp [keepPair,Nat.not_le_of_gt step,Nat.le_of_lt step]

end Read.MacFarlane

namespace Scope.MacFarlane
open Read.MacFarlane

/-- 把听者未获知而话已撤回的时段，在立即获知时也算成非空。 -/
theorem altered_delay : ¬ (
    ∀ s r k : Nat, s < r → r ≤ k → (∀ t, Standing s r t → BeforeNotice s k t) ∧ (∀ t, BeforeNotice s k t ∧ ¬ Standing s r t ↔ r ≤ t ∧ t < k) ∧ ((∃ t, BeforeNotice s k t ∧ ¬ Standing s r t) ↔ r ≤ k)) := by
  intro h
  obtain ⟨t,bad⟩ := (h 0 1 1 (by decide) (Nat.le_refl _)).2.2.mpr (Nat.le_refl _)
  exact bad.2 bad.1

/-- 把这一定义中的至少一百八十九读成严格高于一百八十九。 -/
theorem altered_richard : ¬ (
    (∀ t, Tall 189 t ↔ t ≤ 189) ∧ (∀ h, Tall h 189 ↔ 189 < h) ∧ (∀ h, h = 189 → Tall h 189) ∧ ¬ (∀ h, Tall h 189 → h = 189)) := by
  intro h
  exact Nat.lt_irrefl _ ((h.2.1 189).mp (h.2.2.1 189 rfl))

end Scope.MacFarlane
