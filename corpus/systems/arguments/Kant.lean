namespace Read.Kant

/- Prolegomena §13, AA IV 286. Mark four points on a solid.
   Compare the six distances with the sign of the oriented volume.
   This example neither defines space nor models a perceiving subject. -/
inductive Mark where | origin | thumb | finger | palm

abbrev Point := Int × Int × Int

def frame (z : Int) : Mark → Point
  | .origin => (0,0,0)
  | .thumb => (1,0,0)
  | .finger => (0,2,0)
  | .palm => (0,0,z)

def delta (p q : Point) : Point := (p.1-q.1,p.2.1-q.2.1,p.2.2-q.2.2)
def square (p : Point) := p.1*p.1+p.2.1*p.2.1+p.2.2*p.2.2
def distances (s : Mark → Point) (a b : Mark) := square (delta (s a) (s b))
def oriented (s : Mark → Point) :=
  let u := delta (s .thumb) (s .origin)
  let v := delta (s .finger) (s .origin)
  let w := delta (s .palm) (s .origin)
  u.1*(v.2.1*w.2.2-v.2.2*w.2.1) - u.2.1*(v.1*w.2.2-v.2.2*w.1) +
    u.2.2*(v.1*w.2.1-v.2.1*w.1)

theorem mirror :
    (∀ i j, distances (frame 3) i j = distances (frame (-3)) i j) ∧
    oriented (frame 3) = 6 ∧ oriented (frame (-3)) = -6 ∧
    ¬ ∃ read : (Mark → Mark → Int) → Int, ∀ s, read (distances s) = oriented s := by
  have d : distances (frame 3) = distances (frame (-3)) := by
    funext i j
    cases i <;> cases j <;> decide
  refine ⟨fun i j => congrFun (congrFun d i) j, by decide, by decide, ?_⟩
  rintro ⟨f,h⟩
  have u := (h (frame 3)).symm.trans ((congrArg f d).trans (h (frame (-3))))
  exact absurd u (by decide)

/-- AA IV 301n. The same finite observations are compatible with
    different extensions. Frequency is separated from necessity. -/
theorem sun (n : Nat) :
    ∃ lit warm secondWarm : Nat → Prop,
      (∀ t, t ≤ n → lit t ∧ warm t ∧ secondWarm t) ∧
      (∀ t, lit t → warm t) ∧ ¬ (∀ t, lit t → secondWarm t) := by
  refine ⟨fun _ => True,fun _ => True,fun t => t ≤ n,
          fun _ h => ⟨trivial,trivial,h⟩,fun _ _ => trivial,?_⟩
  intro h
  have := h (n+1) trivial
  omega

/-- AA IV 422. Trust and the loan obtained by means of this promise
    are evaluated under the proposed general practice. -/
theorem loan {L : Type} (trust lend : L → Prop)
    (means : ∀ x, lend x → trust x) :
    ((∀ x, ¬ trust x) → ¬ ∃ x, lend x) ∧
    ((∃ x, lend x) → ¬ ∀ x, ¬ trust x) ∧
    (∃ r s : Unit → Prop, (∀ x, s x → r x) ∧ ∃ x, s x) := by
  refine ⟨?_,?_,fun _ => True,fun _ => True,fun _ _ => trivial,(),trivial⟩
  · rintro h ⟨x,hx⟩
    exact h x (means x hx)
  · rintro ⟨x,hx⟩ h
    exact h x (means x hx)

/-- Religion, AA VI 36–37. One case of conflict distinguishes two
    priority rules even if all available observations show agreement.
    Both rules receive the very same pair of inputs. -/
def preferred (permitted gain : Prop) (lawFirst : Bool) : Prop :=
  if lawFirst then permitted ∧ gain else gain

theorem priority {A : Type} (seen lawful pays : A → Prop)
    (agree : ∀ x, seen x → pays x → lawful x) :
    (∀ x, seen x → (preferred (lawful x) (pays x) true ↔
                      preferred (lawful x) (pays x) false)) ∧
    ((∀ x, preferred (lawful x) (pays x) true ↔ preferred (lawful x) (pays x) false)
       ↔ ∀ x, pays x → lawful x) := by
  simp only [preferred, if_true, Bool.false_eq_true, if_false]
  exact ⟨fun x hx => ⟨And.right,fun p => ⟨agree x hx p,p⟩⟩,
    fun t x p => ((t x).mpr p).1,fun t x => ⟨And.right,fun p => ⟨t x p,p⟩⟩⟩

/-- AA VIII 358. Restrict to peaceful arrivals. Safe refusal is a
    sufficient condition here. A separate agreement is necessary
    for the claim to be accepted into the household. -/
theorem visit :
    ∃ safe narrow broad mayAttack agreement guest : Bool → Prop,
       (∀ x, safe x → narrow x ∧ broad x) ∧ (∀ x, ¬ mayAttack x) ∧
       (∀ x, guest x → agreement x) ∧ safe true ∧ ¬ guest true ∧
       ¬ safe false ∧ ¬ narrow false ∧ broad false ∧ (∀ x, narrow x → safe x) := by
  exact ⟨fun x => x = true,fun x => x = true,fun _ => True,
    fun _ => False,fun _ => False,fun _ => False,fun _ h => ⟨h,trivial⟩,
    fun _ e => e,fun _ e => e,rfl,fun e => e,by decide,by decide,trivial,fun _ h => h⟩

/-- AA VI 314–315. If every passive citizen is admitted a route to
    active status, a classification preserved on such routes cannot
    categorically disqualify all its members. Both premises are visible. -/
theorem franchise {X : Type} (moves : X → X → Prop) (classOf passive active : X → Prop)
    (fixed : ∀ x y, moves x y → classOf x → classOf y)
    (start : ∃ x, classOf x ∧ passive x)
    (openToAll : ∀ x, passive x → ∃ y, moves x y ∧ active y) :
    ¬ ∀ x, classOf x → ¬ active x := by
  obtain ⟨x,h,p⟩ := start
  obtain ⟨y,m,a⟩ := openToAll x p
  exact fun deny => deny y (fixed x y m h) a


/- AA II 171. The sign marks a direction along one axis. -/
theorem opposed (p : Int) (h : 0 < p) :
    p ≠ 0 ∧ -p ≠ 0 ∧ p + (-p) = (0 : Int) + 0 ∧
    ¬ (∀ x y : Int, x+y = 0 → x = 0 ∧ y = 0) ∧
    ¬ (∃ R : Prop, R ∧ ¬ R) := by
  refine ⟨by omega, by omega, by omega, fun f => ?_, ?_⟩
  · have := (f p (-p) (by omega)).1
    omega
  · rintro ⟨_,yes,no⟩
    exact no yes

/- AA III 156. Equal volumes divided into two equal cells. -/
def load (x : Bool → Nat) : Nat := x true + x false

theorem filling (d : Nat) (hd : 0 < d) :
    ∃ a b c : Bool → Nat, (∀ i, a i = d ∧ 0 < a i ∧ a i < b i) ∧
      (∃ i, c i = 0) ∧ load c = load a ∧ load a < load b ∧
      ¬ ∀ x : Bool → Nat, load x < load b → ∃ i, x i = 0 := by
  refine ⟨fun _ => d, fun _ => d+1, fun i => if i then 0 else d+d,
    fun _ => ⟨rfl,hd, Nat.lt_succ_self _⟩, ⟨true,rfl⟩, ?_, ?_, ?_⟩
  · simp [load]
  · simp only [load]
    omega
  · intro f
    obtain ⟨_,e⟩ := f (fun _ => d) (by simp only [load]; omega)
    exact Nat.ne_of_gt hd e

/- AA III 189–190. Retain the law governing a sign as a separate premise. -/
theorem filings {W : Type} (seen cause : W → Prop) (law : ∀ w, cause w → seen w)
    (w : W) (s : seen w) :
    ((∀ u, seen u → cause u) → cause w) ∧
    ((∀ u, seen u ↔ cause u) ↔ ¬ ∃ u, seen u ∧ ¬ cause u) ∧
    (∃ a b : Bool → Prop, (∀ u, b u → a u) ∧ a true ∧ ¬ b true ∧ b false) := by
  refine ⟨fun f => f w s,⟨?_,?_⟩,fun _ => True,fun i => i = false,
    fun _ _ => trivial,trivial,by decide,rfl⟩
  · rintro f ⟨u,hs,hn⟩
    exact hn ((f u).mp hs)
  · intro h u
    exact ⟨fun hu => Classical.byContradiction (fun no => h ⟨u,hu,no⟩),law u⟩

/- AA III 209–210. There is no existential claim about supersensible objects here.
   The domain consists of ways of describing a candidate. -/
theorem noumenon :
    ∃ sens gives thinks : Bool → Prop, (∀ x, gives x → ¬ sens x) ∧
      (∀ x, gives x → thinks x) ∧ (∃ x, thinks x ∧ ¬ sens x) ∧
      (∃ x, sens x) ∧ ¬ (∃ x, gives x) := by
  exact ⟨fun x => x = true,fun _ => False,fun _ => True,fun _ h => h.elim,
    fun _ _ => trivial,⟨false,trivial,by decide⟩,⟨true,rfl⟩,fun ⟨_,h⟩ => h⟩

/- AA III 434–435. A lower concept can agree on all tested cases. -/
theorem species {X : Type} (kind tested : X → Prop) (x y : X)
    (hx : tested x) (k : kind x) (hy : ¬ tested y) (l : kind y) :
    ∃ sub : X → Prop, (∀ t, sub t → kind t) ∧ sub x ∧
      (∀ t, tested t → (kind t ↔ sub t)) ∧ ¬ sub y ∧
      ¬ (∀ t, kind t → sub t) := by
  exact ⟨fun t => kind t ∧ t ≠ y,fun _ h => h.1,⟨k,fun eq => hy (eq ▸ hx)⟩,
    fun _ seen => ⟨fun hh => ⟨hh,fun eq => hy (eq ▸ seen)⟩,fun h => h.1⟩,
    fun h => h.2 rfl,fun h => (h y l).2 rfl⟩

/- AA III 533. The person may also fail to recognise insufficiency. -/
def opines (s o aware : Prop) := ¬ s ∧ ¬ o ∧ aware
def believes (s o aware : Prop) := s ∧ ¬ o ∧ aware
def knows (s o : Prop) := s ∧ o

theorem assent (s o aware : Prop) :
    ¬ (opines s o aware ∧ believes s o aware) ∧
    ¬ ((opines s o aware ∨ believes s o aware) ∧ knows s o) ∧
    ((opines s o aware ∨ believes s o aware ∨ knows s o) ↔
      (¬ o ∧ aware) ∨ (s ∧ o)) ∧
    ¬ (opines True False False ∨ believes True False False ∨ knows True False) := by
  refine ⟨fun h => h.1.1 h.2.1,?_,⟨?_,?_⟩,?_⟩
  · rintro ⟨h,k⟩
    rcases h with h|h <;> exact h.2.1 k.2
  · rintro (h|h|h)
    · exact Or.inl h.2
    · exact Or.inl h.2
    · exact Or.inr h
  · rintro (h|h)
    · by_cases hs : s
      · exact Or.inr (Or.inl ⟨hs,h⟩)
      · exact Or.inl ⟨hs,h⟩
    · exact Or.inr (Or.inr h)
  · rintro (h|h|h)
    · exact h.1 trivial
    · exact h.2.2
    · exact h.2

/- AA III 539. Recognition of a lacuna against a plan of required parts. -/
def fitsPlan {X : Type} (plan pieces : X → Prop) := ∀ i, plan i ↔ pieces i
theorem missing {X : Type} (plan pieces : X → Prop) (i : X)
    (req : plan i) (gone : ¬ pieces i)
    (rest : ∀ j, j ≠ i → (plan j ↔ pieces j)) :
    ¬ fitsPlan plan pieces ∧
    (∀ j, plan j ∧ ¬ pieces j ↔ j = i) ∧
    (∀ k, fitsPlan plan (fun j => pieces j ∨ j = k) ↔ k = i) := by
  refine ⟨fun f => gone ((f i).mp req),?_,?_⟩
  · intro j
    constructor
    · rintro ⟨hj,h⟩
      exact Classical.byContradiction (fun ne => h ((rest j ne).mp hj))
    · rintro rfl
      exact ⟨req,gone⟩
  · intro k
    constructor
    · intro f
      exact ((f i).mp req |>.resolve_left gone).symm
    · rintro rfl j
      by_cases h : j = k
      · subst j
        exact ⟨fun _ => Or.inr rfl,fun _ => req⟩
      · exact ⟨fun a => Or.inl ((rest j h).mp a),
          fun a => (rest j h).mpr (a.resolve_right h)⟩

/- AA V 69. Incidence in ordinary life does not decide assent to the order. -/
def spared {A : Type} (i : A) (denyAid : A → Prop) := ¬ denyAid i
theorem typus {A : Type} (i j : A) (diff : i ≠ j) :
    ∃ act : A → Prop, act i ∧ ¬ act j ∧
      spared j act ∧
      ¬ spared j (fun _ => True) ∧
      (∀ rule : A → Prop, spared j rule →
        (∀ a, rule a) → False) := by
  refine ⟨fun x => i = x, rfl, diff, diff, fun h => h trivial,
    fun _ good all => good (all j)⟩

/- AA V 110, 125. An ordinal fit can be strictly weaker than exact apportionment. -/
theorem portion :
    ∃ due gift : Nat → Nat, (∀ i j, due i < due j ↔ gift i < gift j) ∧
      due 0 = gift 0 ∧ due 1 = gift 1 ∧ (∀ i, 1 < i → due i ≠ gift i) ∧
      ¬ ∃ k : Nat, ∀ i, gift i = k * due i := by
  refine ⟨id, fun i => if i < 2 then i else i+1, ?_,rfl,rfl,?_,?_⟩
  · intro i j
    simp only [id]
    split <;> split <;> omega
  · intro i h
    simp only [id]
    split <;> omega
  · rintro ⟨k,h⟩
    have a := h 1
    have b := h 2
    simp at a b
    omega

/- AA V 387. The two maxims are read with different actions of judging. -/
theorem mechanism {X : Type} (seek enough ends : X → Prop)
    (allCases : ∀ x, seek x) (someCase : ∃ x, ¬ enough x)
    (need : ∀ x, ¬ enough x → ends x) :
    (∃ x, seek x ∧ ends x ∧ ¬ enough x) ∧ ¬ (∀ x, seek x → enough x) ∧
    ¬ (∃ M : X → Prop, (∀ x, M x) ∧ ∃ x, ¬ M x) := by
  obtain ⟨x,hx⟩ := someCase
  exact ⟨⟨x,allCases x,need x hx,hx⟩,fun f => hx (f x (allCases x)),
    fun ⟨_,h,y,g⟩ => g (h y)⟩


/- AA VI 245, 248. A relation persisting through absence of physical control. -/
theorem apple {T : Type} (holding title uses permission wrong : T → Prop)
    (a b : T) (ha : holding a) (hb : ¬ holding b)
    (mine : title a) (persists : title a → title b)
    (use : uses b) (no : ¬ permission b)
    (standard : ∀ t, title t → uses t → ¬ permission t → wrong t) :
    a ≠ b ∧ wrong b ∧ ¬ (∀ t, title t ↔ holding t) ∧
    ¬ (∀ t, wrong t → holding t) := by
  have w := standard b (persists mine) use no
  exact ⟨fun h => hb (h ▸ ha),w,fun f => hb ((f b).mp (persists mine)),
    fun f => hb (f b w)⟩

/-- Doctrine of Right §9, AA VI 257. Fix one object, before entry
    into public legislation. An older conflicting possession and
    the readiness of each party are specified separately. -/
theorem claims {A : Type} (holds older ready presumptive : A → Prop)
    (disturbs resist : A → A → Prop)
    (presumption : ∀ x, holds x → ¬ older x → ready x → presumptive x)
    (protection : ∀ x y, presumptive x → ready x → ¬ ready y →
      disturbs y x → resist x y)
    (a : A) (has : holds a) (first : ¬ older a) (willing : ready a) :
    presumptive a ∧ ∀ b, ¬ ready b → disturbs b a → resist a b := by
  have p := presumption a has first willing
  exact ⟨p, fun b => protection a b p willing⟩

/- AA VI 438–439. Distinct roles can be represented to a single subject. -/
inductive Office where | defendant | judge deriving DecidableEq
/-- AA VI 438–439. Retain the condition that the proceeding is
    represented as a trial. The prosecutor cannot invariably lose. -/
theorem tribunal {H P : Type} (host : Office → H) (role : Office → P)
    (one : host .judge = host .defendant) (alwaysLoses : Prop)
    (partiality : role .judge = role .defendant → alwaysLoses)
    (trial : ¬ alwaysLoses) :
    host .judge = host .defendant ∧ role .judge ≠ role .defendant :=
  ⟨one, fun h => trial (partiality h)⟩

/- AA VIII 426–427. The friend has gone out without the speaker noticing. -/
def sincere (believed uttered : Bool) := believed = uttered
def accurate (actual uttered : Bool) := actual = uttered

theorem answer :
    sincere true true ∧ ¬ accurate false true ∧
    ¬ sincere true false ∧ accurate false false ∧
    (∀ a b : Bool, (∃ r, sincere b r ∧ accurate a r) ↔ b = a) ∧
    (∃ result : Bool → Bool → Prop,
      result false true ∧ ¬ result true true ∧ result true false ∧ ¬ result false false) := by
  refine ⟨rfl, by unfold accurate; decide, by unfold sincere; decide, rfl, ?_,fun x y => x ≠ y,
    by decide,by decide,by decide,by decide⟩
  intro a b
  exact ⟨fun ⟨_,h,k⟩ => h.trans k.symm,fun h => ⟨a,h,rfl⟩⟩

/- AA VI 96. Ought, and what the state can compel. -/
theorem membership {C : Type} (duty compel compatible : C → Prop)
    (free : ∀ c, compatible c → ¬ compel c)
    (c : C) (h : compatible c) (d : duty c) :
    (∃ x, duty x ∧ ¬ compel x) ∧
    ¬ (∀ x, duty x → compel x) ∧ ¬ (∀ x, ¬ compel x → ¬ duty x) := by
  exact ⟨⟨c,d,free c h⟩,fun f => free c h (f c d),fun f => f c (free c h) d⟩

/-- Anthropology, AA VII 121. In the affect under discussion,
    the agent does not observe while the incentives are active. -/
theorem observed {T : Type} (active attends : T → Prop)
    (apart : ∀ i, active i → ¬ attends i)
    (occurs : ∃ i, active i) :
    (∀ i, attends i → ¬ active i) ∧ ∃ i, active i ∧ ¬ attends i := by
  obtain ⟨i,a⟩ := occurs
  exact ⟨fun t watch acts => apart t acts watch,i,a,apart i a⟩

/-- Anthropology §2, AA VII 128–129. A doubt in hearing calls
    for the judgment of a second listener. Their answer is open. -/
theorem bells {I : Type} (own others : I → Prop) (needs : I → Prop)
    (compare : ∀ i, own i → others i → needs i)
    (case : ∃ i, own i ∧ others i) :
    ∃ i, own i ∧ others i ∧ needs i := by
  obtain ⟨i,h,k⟩ := case
  exact ⟨i,h,k,compare i h k⟩

/-- The Conflict of the Faculties II §6, AA VII 85. Kant assigns
    distinct work to the generality and the disinterested character
    of the public expression of sympathy. -/
theorem spectators {E : Type} (general disinterested common moral progress : E → Prop)
    (breadth : ∀ e, general e → common e)
    (character : ∀ e, disinterested e → moral e)
    (already : ∀ e, common e → moral e → progress e)
    (e : E) (wide : general e) (free : disinterested e) :
    common e ∧ moral e ∧ progress e := by
  have shared := breadth e wide
  have disposition := character e free
  exact ⟨shared,disposition,already e shared disposition⟩

/-- Opus postumum AA XXI 525. A law learned empirically is used as
    if given a priori in a further investigation. -/
theorem physics {L I : Type} (basis : I → L → Prop)
    (empirical prior : L → Prop) (separate : ∀ p, empirical p → ¬ prior p)
    (i : I) (p : L) (ep : empirical p) (use : basis i p) :
    (∃ q, basis i q ∧ empirical q ∧ ¬ prior q) ∧ ¬ (∀ q, basis i q → prior q) :=
  ⟨⟨p,use,ep,separate p ep⟩, fun h => separate p ep (h p use)⟩


/- AA VI 72. Fulfilling each day's whole due leaves no transferable excess.
   The comparison to a debt is exactly what Kant limits. -/
def extra (did due : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => extra did due n + (did n - due n)
theorem arrears (did due : Nat → Nat) (owed : Nat) (positive : 0 < owed)
    (each : ∀ t, did t ≤ due t) :
    (∀ n, extra did due n = 0) ∧
    ¬ (∃ n, owed ≤ extra did due n) ∧
    (∀ k, extra did due k < owed) := by
  have z : ∀ n, extra did due n = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [extra,ih,Nat.sub_eq_zero_of_le (each n)]
  exact ⟨z, fun ⟨n,h⟩ => (Nat.not_le.mpr positive) (z n ▸ h),
    fun k => (z k).symm ▸ positive⟩

/-- Copy a labelled configuration across the plane z = 0. -/
def reflected (s : Mark → Point) (m : Mark) : Point :=
  ((s m).1,(s m).2.1,-(s m).2.2)

/-- 《导论》§13，AA IV 286，手与镜像。选点作标记，可以检查所说的相同守住了哪些关系。 -/
theorem markedReflection :
    ∀ s : Mark → Point, distances (reflected s) = distances s ∧ oriented (reflected s) = -oriented s ∧ (oriented s ≠ 0 → ¬ ∃ motion : Point → Point, (∀ t, oriented (motion ∘ t) = oriented t) ∧ motion ∘ s = reflected s) := by
  intro s
  have changeSign (a b : Int) : -a - -b = -(a-b) := by omega
  have e : oriented (reflected s) = -oriented s := by
    simp only [oriented,delta,reflected,changeSign,Int.neg_mul,Int.mul_neg]
    omega
  refine ⟨?_,e,?_⟩
  · funext a b
    simp only [distances,square,delta,reflected,changeSign,Int.neg_mul_neg]
  · rintro hn ⟨f,h,t⟩
    have k := h s
    rw [t,e] at k
    omega

end Read.Kant

namespace Scope.Kant
open Read.Kant

/-- 把凭这句话借得款才可断定有人信以为诺，倒转为听者信以为诺便能借得款。 -/
theorem altered_loan : ¬ (
    ∀ {X : Type} (T G : X → Prop), (∀ x, T x → G x) → ((∀ x, ¬ T x) → ¬ ∃ x, G x) ∧ ((∃ x, G x) → ¬ ∀ x, ¬ T x) ∧ (∃ t g : Unit → Prop, (∀ x, g x → t x) ∧ ∃ x, g x)) := by
  intro h
  have s := h (fun _ : Unit => False) (fun _ => True) (fun _ v => v.elim)
  exact s.1 (fun _ => id) ⟨(),trivial⟩

/-- 略去取得资格的路径须保持原有身份。 -/
theorem altered_franchise : ¬ (
    ∀ {S : Type} (R : S → S → Prop) (C P A : S → Prop), (∃ x, C x ∧ P x) → (∀ x, P x → ∃ y, R x y ∧ A y) → ¬ ∀ x, C x → ¬ A x) := by
  intro h
  have b := h (fun _ _ => True) (fun i => i = false) (fun i => i = false)
    (fun i => i = true) ⟨false,rfl,rfl⟩ (fun _ _ => ⟨true,trivial,rfl⟩)
  exact b (by rintro _ rfl; decide)

end Scope.Kant
