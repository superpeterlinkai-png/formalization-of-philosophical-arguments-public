namespace Read.Spinoza

/-- Ethics IIIp4, IIIp8. Follow one thing throughout. At a step with
    no external destruction, the power by which it exists suffices
    for its continued existence. Discrete steps are a reconstruction. -/
theorem externalLimit (present destroyed : Nat → Prop)
    (start : present 0)
    (continueAt : ∀ t, present t → ¬ destroyed t → present (t + 1)) :
    ∀ n, (∀ t, t < n → ¬ destroyed t) → present n := by
  intro n
  induction n with
  | zero => exact fun _ => start
  | succ n ih =>
    intro clear
    exact continueAt n (ih (fun t h => clear t (Nat.lt.step h)))
      (clear n (Nat.lt_succ_self _))

/-- IIp13, physical interlude, lemma 4. Preserving the pattern of
    communication is a premise of the toy model; sharing the original
    constituents is a different relation. -/
theorem replacement :
    ∃ (a b c : Bool → Nat) (R : Nat → Nat → Prop),
      a false ≠ b false ∧ a true = b true ∧ b false = c false ∧ b true ≠ c true ∧
      (∀ i j, a i ≠ c j) ∧ R (a false) (a true) ∧ ¬ R (a true) (a false) ∧
      (∀ i j, (R (a i) (a j) ↔ R (b i) (b j)) ∧ (R (b i) (b j) ↔ R (c i) (c j))) := by
  let a := fun i : Bool => if i then 1 else 0
  let b := fun i : Bool => if i then 1 else 2
  let c := fun i : Bool => if i then 3 else 2
  let R := fun x y : Nat => x % 2 = 0 ∧ y % 2 = 1
  refine ⟨a,b,c,R, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [a,b]
  · simp [b,c]
  · intro i j
    cases i <;> cases j <;> simp [a,c]
  · simp [R,a]
  · simp [R,a]
  · intro i j
    cases i <;> cases j <;> simp [R,a,b,c]

/-- TTP VII. The two possible figurative uses concern different passages.
    If neither is available the instruction is to suspend judgment.
    The ordered alternatives model this example, not all interpretation. -/
inductive Decision where
  | keepBoth | rereadFire | rereadOthers | suspend
  deriving DecidableEq

def compareTexts (clash fireUse otherUse : Bool) : Decision :=
  if !clash then .keepBoth
  else if fireUse then .rereadFire
  else if otherUse then .rereadOthers
  else .suspend

theorem fire :
    (∀ other, compareTexts true true other = .rereadFire) ∧
    compareTexts true false true = .rereadOthers ∧
    (∀ c f o, compareTexts c f o = .suspend ↔ c = true ∧ f = false ∧ o = false) := by
  refine ⟨fun _ => rfl, rfl, ?_⟩
  intro c f o
  cases c <;> cases f <;> cases o <;> decide

/-- TTP XIV. The two people already qualify in respect of conduct.
    The proposition on which they differ is not one of the requirements
    of the minimal faith. No blanket conclusion about every dogma. -/
theorem deeds {P : Type} (works faithful agrees : P → Prop)
    (sufficient : ∀ p, works p → faithful p)
    (a b : P) (wa : works a) (wb : works b) (yes : agrees a) (no : ¬ agrees b) :
    faithful a ∧ faithful b ∧ ¬ (∀ p q, faithful p → faithful q → (agrees p ↔ agrees q)) :=
  ⟨sufficient a wa, sufficient b wb, fun all =>
    no ((all a b (sufficient a wa) (sufficient b wb)).mp yes)⟩

/-- TTP XX. The citizen submits a proposal to repeal a law and
    observes it in the interim. No outcome or date of decision is
    assumed. Pending includes the submission itself. -/
theorem repeal {T : Type} (proposes pending observes : T → Prop)
    (submitted : ∃ t, proposes t ∧ pending t)
    (interim : ∀ t, pending t → observes t) :
    ∃ t, proposes t ∧ pending t ∧ observes t := by
  obtain ⟨t, request, beforeDecision⟩ := submitted
  exact ⟨t, request, beforeDecision, interim t beforeDecision⟩

/-- TP V.4. Spinoza describes peace as a virtue arising from
    strength of mind. Absence of this ground is a distinct premise.
    The text does not infer its absence from fear alone. -/
theorem quiet {C : Type} (withoutWar peace fortitude : C → Prop)
    (ground : ∀ c, peace c → fortitude c)
    (caseGiven : ∃ c, withoutWar c ∧ ¬ fortitude c) :
    (∃ c, withoutWar c ∧ ¬ peace c) ∧
      ¬ (∀ c, withoutWar c → peace c) := by
  obtain ⟨c, calm, missing⟩ := caseGiven
  have absent : ¬ peace c := fun h => missing (ground c h)
  exact ⟨⟨c, calm, absent⟩, fun all => absent (all c calm)⟩

/-- Short Treatise II.23. Suppressing 'only' would exclude the
    survivor posited by the other conditional. -/
theorem union :
    ∃ body eternal perishes : Bool → Prop,
      (∀ i, body i → ¬ eternal i → perishes i) ∧
      (∀ i, eternal i → ¬ perishes i) ∧
      (∃ i, body i ∧ perishes i) ∧ (∃ i, body i ∧ eternal i) ∧
      ¬ (∀ i, body i → perishes i) := by
  refine ⟨fun _ => True, fun x => x = true, fun x => x ≠ true,
    fun _ _ => id, fun _ y n => n y, ⟨false,trivial,by decide⟩, ⟨true,trivial,rfl⟩,?_⟩
  exact fun h => h true trivial rfl

/-- Descartes' Principles, Spinoza's II.30. The eliminative proof
    yields a mixed response, leaving its exact amount unspecified. -/
theorem rebound (still together mixed aStronger bStronger : Prop)
    (cases3 : still ∨ together ∨ mixed)
    (repels : still → aStronger) (carries : together → bStronger)
    (tie : ¬ aStronger ∧ ¬ bStronger) : mixed ∧ ¬ still ∧ ¬ together := by
  have l := fun h => tie.1 (repels h)
  have r := fun h => tie.2 (carries h)
  exact ⟨cases3.elim (fun h => (l h).elim) (fun h => h.resolve_left r), l, r⟩

/-- Letter 12. Use the fractions (i+1)/(i+2) inside the unit interval.
    Numerators and denominators are natural numbers. Strict comparison
    uses cross-products, so mere renumbering of equal lengths cannot help. -/
theorem boundedVariation :
    (∀ i : Nat, 0 < i+1 ∧ i+1 < i+2) ∧
    (∀ i j : Nat, i < j ↔ (i+1)*(j+2) < (j+1)*(i+2)) := by
  refine ⟨fun _ => by omega, ?_⟩
  intro i j
  rw [Nat.mul_succ (i+1) (j+1), Nat.mul_succ (j+1) (i+1), Nat.mul_comm (i+1) (j+1)]
  omega

/-- Letter 32. The same internal exchange between two particles with
    an external parameter held at 0 or set to 1. -/
theorem blood :
    ∃ flow : Nat → Nat → Nat → Nat × Nat,
      (∀ a b e, (flow a b e).1 = b) ∧
      (∀ a b, (flow a b 0).1 + (flow a b 0).2 = a+b) ∧
      (∀ a b, (flow a b 1).1 + (flow a b 1).2 > a+b) ∧
      ¬ (∃ f : Nat → Nat → Nat × Nat, ∀ a b e, f a b = flow a b e) := by
  refine ⟨fun a b e => (b,a+e),fun _ _ _ => rfl,fun _ _ => Nat.add_comm _ _,
    fun a b => ?_,?_⟩
  · show b + (a+1) > a+b
    omega
  · rintro ⟨f,h⟩
    exact (by decide : (0,0) ≠ ((0,1) : Nat × Nat)) ((h 0 0 0).symm.trans (h 0 0 1))

/-- IIp49s, child imagining a horse. Lack of an occasion to doubt
    can coexist with lack of certainty. -/
theorem child :
    ∃ present doubts certain : Bool → Prop, (∀ i, certain i → ¬ doubts i) ∧
      (∃ i, present i ∧ ¬ doubts i ∧ ¬ certain i) ∧
      (∃ i, present i ∧ certain i) ∧ ¬ (∀ i, ¬ doubts i → certain i) := by
  exact ⟨fun _ => True, fun _ => False, fun i => i = true, fun _ _ => id,
    ⟨false,trivial,id,Bool.false_ne_true⟩, ⟨true,trivial,rfl⟩,
    fun law => Bool.false_ne_true (law false id)⟩

/-- IIp49s, balance. Exchange the options, leaving all perceived
    features fixed. A deterministic binary choice respecting the exchange
    is impossible. Allowing a pause restores an invariant response. -/
theorem balance {X : Type} (swap : X → X) (s : X) (same : swap s = s) :
    (¬ ∃ f : X → Bool, ∀ x, f (swap x) = !(f x)) ∧
    (∃ g : X → Option Bool, g s = none ∧ ∀ x, g (swap x) = (g x).map Bool.not) := by
  refine ⟨?_,fun _ => none, rfl, fun _ => rfl⟩
  rintro ⟨f,h⟩
  have eq := h s
  rw [same] at eq
  revert eq
  cases f s <;> decide

/-- IIIp27, last sentence of proof. A previously hated person need
    not be an instance of neutral imitation. Mirroring construed as exact
    agreement of valence is stronger than similarity of a complex affect. -/
theorem priorAffect :
    ∃ (prior hate : Bool → Prop) (other mine : Bool → Bool),
      (∀ i, hate i → prior i) ∧
      (∀ i, ¬ prior i → mine i = other i) ∧
      (∀ i, hate i → mine i = !(other i)) ∧
      (∃ i, ¬ prior i) ∧ (∃ i, hate i) ∧ ¬ (∀ i, mine i = other i) := by
  refine ⟨fun i => i = true, fun i => i = true, fun _ => false, id,
      fun _ => id, ?_, fun _ => id, ⟨false,Bool.false_ne_true⟩,
      ⟨true,rfl⟩, fun h => Bool.false_ne_true (h true).symm⟩
  intro i hi
  cases i
  · rfl
  · exact (hi rfl).elim

/-- Letter to Blyenbergh. The same present lack can be measured by
    different comparison cases, with no change in the present state. -/
def deprived {A : Type} (sees : A → Prop) (standard x : A) :=
  sees standard ∧ ¬ sees x

theorem privation {A : Type} (sees : A → Prop) (now then_ stone : A)
    (blind : ¬ sees now) (earlier : sees then_) (rock : ¬ sees stone) :
    deprived sees then_ now ∧ ¬ deprived sees stone now ∧
      ¬ ∃ P : A → Prop, ∀ ref, P now ↔ deprived sees ref now := by
  have h : deprived sees then_ now := ⟨earlier,blind⟩
  have n : ¬ deprived sees stone now := fun q => rock q.1
  exact ⟨h,n,fun ⟨_,v⟩ => n ((v stone).mp ((v then_).mpr h))⟩

/-- TTP VI. A reporter's inability to offer a familiar parallel is
    compatible with a natural cause known to someone else. -/
theorem miracle :
    ∃ (cause : Nat → Prop) (explains : Bool → Nat → Prop),
      (∃ c, cause c) ∧ (∀ i c, explains i c → cause c) ∧
      ¬ (∃ c, explains false c) ∧ (∃ c, explains true c) := by
  exact ⟨fun c => c = 1,fun i c => i = true ∧ c = 1,⟨1,rfl⟩,fun _ _ h => h.2,
    fun ⟨_,e,_⟩ => Bool.false_ne_true e,1,rfl,rfl⟩

/-- TTP VIII. A later toponym bounds the date of this wording;
    an earlier wording is compatible with it. -/
theorem dan (death naming wording : Nat)
    (late : death < naming) (useName : naming ≤ wording) :
    death < wording ∧ (∃ earlier : Nat, earlier ≤ death ∧ earlier < wording) ∧
    ¬ (∀ earlier, earlier ≤ wording → death < earlier) := by
  have h := Nat.lt_of_lt_of_le late useName
  exact ⟨h,⟨death, Nat.le_refl _,h⟩,fun all =>
    Nat.lt_irrefl death (all death (Nat.le_of_lt h))⟩

/-- Compendium V. An action name alone supplies no tense. A second
    sign can separate several expressions of the same action. -/
theorem infinitive {A T : Type} (act : A) (today tomorrow : T) (ne : today ≠ tomorrow) :
    (¬ ∃ time : A → T, ∀ t, time act = t) ∧
    ∃ time : A × T → T, ∀ t, time (act,t) = t := by
  exact ⟨fun ⟨_,h⟩ => ne ((h today).symm.trans (h tomorrow)), Prod.snd,fun _ => rfl⟩

/-- TP VIII.2. Use complete groups of fifty. The conclusion concerns
    a numeric lower bound, conditional on the stipulated yield. -/
theorem fifty (n : Nat) :
    (∀ good : Nat, n / 50 ≤ good → 100 ≤ good) ↔ 5000 ≤ n := by
  constructor
  · intro h
    have := h (n / 50) (Nat.le_refl _)
    omega
  · intro h good enough
    omega

/-- TP VIII.13 and 22, equalities idealised as minimum ratios. -/
theorem inspectors (people nobles officers : Nat)
    (one : people ≤ 50 * nobles) (two : nobles ≤ 50 * officers) :
    people ≤ 2500 * officers ∧
    ¬ (∀ p n s : Nat, p ≤ 50*n → p ≤ 2500*s → n ≤ 50*s) := by
  exact ⟨by omega, fun h => (by decide : ¬ (51:Nat) ≤ 50*1) (h 2500 51 1 (by decide) (by decide))⟩

/-- TP XI.4. Even unanimous observed exclusion has two explanations
    in a model that allows rank to block access. The inference requires
    the bridge that equal ability would show itself somewhere. -/
theorem exclusion :
    ∃ equal : Bool → Prop, ∃ allowed rules : Bool → Nat → Prop,
      (∀ i n, rules i n ↔ equal i ∧ allowed i n) ∧
      (∀ i n, ¬ rules i n) ∧ equal true ∧ ¬ equal false ∧
      ¬ (∀ i, equal i → ∃ n, rules i n) := by
  refine ⟨fun i => i = true, fun _ _ => False, fun _ _ => False, ?_, fun _ _ => id,
    rfl,Bool.false_ne_true,?_⟩
  · exact fun _ _ => ⟨False.elim, And.right⟩
  · exact fun law => (law true rfl).elim (fun _ => id)

/-- Cogitata metaphysica II.12. Equal external offers do not
    determine the response when a distinct internal determinant is allowed.
    Swapping also the internal determinant changes the state. -/
theorem ownJudgment :
    ∃ (offers : Bool → Nat × Nat) (chooses : Bool → Bool),
      (∀ s, offers s = (1,1)) ∧ (∀ s, chooses (!s) = !(chooses s)) ∧
      ¬ ∃ f : Nat × Nat → Bool, ∀ s, chooses s = f (offers s) := by
  refine ⟨fun _ => (1,1),id,fun _ => rfl,fun _ => rfl,?_⟩
  rintro ⟨_,h⟩
  exact Bool.false_ne_true ((h false).trans (h true).symm)

/-- TIE §§95–96. For rational endpoints write (x/d,y/d). The two
    linear equations send (1,0) to the direction obtained by doubling
    the angle of the nonzero vector (a,b). This parameterisation is
    ours. Spinoza describes a line with one end fixed and one moving. -/
def turnsTo (d x y : Int) : Prop :=
  ∃ a b : Int, (a ≠ 0 ∨ b ≠ 0) ∧
    a*(x-d) + b*y = 0 ∧ a*y = b*(x+d)

theorem circle (d x y : Int) (den : d ≠ 0) :
    turnsTo d x y ↔ x*x + y*y = d*d := by
  have eq : x*x + y*y = d*d ↔ (x+d)*(x-d) + y*y = 0 := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm d x]
    omega
  rw [eq]
  constructor
  · rintro ⟨a,b,dir,h,k⟩
    rcases dir with ha | hb
    · apply Int.eq_of_mul_eq_mul_left ha
      rw [Int.mul_zero, Int.mul_add, Int.mul_left_comm a (x+d),
        ← Int.mul_assoc a y, k, Int.mul_comm b (x+d),
        Int.mul_assoc (x+d) b, ← Int.mul_add, h, Int.mul_zero]
    · apply Int.eq_of_mul_eq_mul_left hb
      rw [Int.mul_zero, Int.mul_add, ← Int.mul_assoc b (x+d), ← k,
        Int.mul_comm a y, Int.mul_assoc y a, Int.mul_left_comm b y,
        ← Int.mul_add, h, Int.mul_zero]
  · intro h
    by_cases hx : x+d = 0
    · have hsq : y*y = 0 := by simpa [hx] using h
      have hy : y = 0 := (Int.mul_eq_zero.mp hsq).elim id id
      exact ⟨0,d,Or.inr den,by simp [hy],by simp [hx]⟩
    · exact ⟨x+d,y,Or.inl hx,h,Int.mul_comm _ _⟩

def votes : List Nat → Nat
  | [] => 0
  | n :: rest => n + votes rest

/-- TP VI.25. Each family has at most one vote. When its members
    cannot agree, it abstains. Totals count votes cast. Slots allow
    zero votes; the statement concerns the final ballot alone. -/
theorem council (slots total : Nat) :
    (∃ tally : List Nat, tally.length = slots ∧ votes tally = total ∧
       ∀ n, n ∈ tally → n < 100) ↔ total ≤ 99 * slots := by
  constructor
  · rintro ⟨tally,rfl,rfl,below⟩
    induction tally with
    | nil => exact Nat.le_refl _
    | cons n rest ih =>
      have one := below n (by simp)
      have others := ih (fun k hk => below k (by simp [hk]))
      rw [votes, List.length_cons, Nat.mul_succ]
      omega
  · intro small
    induction slots generalizing total with
    | zero =>
      have : total = 0 := by omega
      exact ⟨[],rfl,this.symm,fun _ impossible => by cases impossible⟩
    | succ s ih =>
      rw [Nat.mul_succ] at small
      obtain ⟨rest,sz,count,below⟩ := ih (total-99) (by omega)
      refine ⟨(total-(total-99)) :: rest,by simp [sz],?_,?_⟩
      · rw [votes,count]
        omega
      · intro n hn
        rcases List.mem_cons.mp hn with h | h
        · omega
        · exact below n h

/-- TTP II. A sign may persuade one witness but fail to persuade
    another. The first part tests an account by sign alone. The second
    varies the acceptance of a further sign while preserving that
    difference and a sufficient sign for each witness. -/
theorem propheticSigns {P S : Type} (apt : P → S → Prop) (p q : P) (s : S)
    (yes : apt p s) (no : ¬ apt q s) :
    (¬ ∃ bySign : S → Prop, ∀ i t, apt i t ↔ bySign t) ∧
    ∀ common : Bool, ∃ accepts : Bool → Bool → Prop,
      accepts false false ∧ ¬ accepts true false ∧
      (∀ i, ∃ t, accepts i t) ∧ ((∃ t, ∀ i, accepts i t) ↔ common = true) := by
  refine ⟨?_,?_⟩
  · rintro ⟨_,h⟩
    exact no ((h q s).mpr ((h p s).mp yes))
  · intro common
    let accepts := fun i t : Bool => i = t ∨ (t = true ∧ common = true)
    refine ⟨accepts,Or.inl rfl,by simp [accepts],fun i => ⟨i,Or.inl rfl⟩,?_⟩
    constructor
    · rintro ⟨t,h⟩
      cases t with
      | false => have := h true; simp [accepts] at this
      | true => simpa [accepts] using h false
    · exact fun h => ⟨true,fun _ => Or.inr ⟨rfl,h⟩⟩

end Read.Spinoza

namespace Scope.Spinoza
open Read.Spinoza

/-- 将两边都找不到别的读法才悬置，改成只要有一边找不到就悬置。 -/
theorem altered_fire : ¬ (
    (∀ b, compareTexts true true b = Decision.rereadFire) ∧ compareTexts true false true = Decision.rereadOthers ∧ (∀ c a b, compareTexts c a b = Decision.suspend ↔ c = true ∧ (a = false ∨ b = false))) := by
  intro h
  have bad := (h.2.2 true true false).mpr ⟨rfl,Or.inr rfl⟩
  cases bad

/-- 去掉在所考察的时段内没有外因毁灭此物这一项。 -/
theorem altered_externalLimit : ¬ (
    ∀ A D : Nat → Prop, A 0 → (∀ t, A t → ¬ D t → A (t + 1)) → ∀ n, A n) := by
  intro h
  have atOne := h (fun t => t = 0) (fun t => t = 0) rfl
    (fun _ alive no => (no alive).elim) 1
  exact Nat.noConfusion atOne

end Scope.Spinoza
