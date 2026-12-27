namespace Read.Leibniz

/-- Meditationes (1684). All points turn in the same time.
    Compare only radii available as extensions of this wheel. -/
theorem wheel (available : Nat → Prop) (speed : Nat → Nat)
    (extend : ∀ r, available r → ∃ s, available s ∧ r < s)
    (faster : ∀ r s, available r → available s → r < s → speed r < speed s) :
    ¬ ∃ r, available r ∧ ∀ s, available s → speed s ≤ speed r := by
  rintro ⟨r,hr,top⟩
  obtain ⟨s,hs,lt⟩ := extend r hr
  exact Nat.not_lt_of_le (top s hs) (faster r s hr hs lt)

/-- Nouveaux essais, Preface. Separate the force of 'cent mille
    riens' from the claim Leibniz makes about each particular wave. -/
theorem waves {W : Type} (heard : Prop) (affected perceived : W → Prop)
    (roar : heard)
    (noSoundFromNothing : (∀ w, ¬ perceived w) → ¬ heard)
    (eachMotion : ∀ w, heard → affected w)
    (perception : ∀ w, affected w → perceived w) :
    ¬ (∀ w, ¬ perceived w) ∧ ∀ w, affected w ∧ perceived w := by
  refine ⟨fun none => noSoundFromNothing none roar, ?_⟩
  intro w
  have hw := eachMotion w roar
  exact ⟨hw, perception w hw⟩

/-- Monadologie 64–67. Iterating a local premise produces paths of every
    prescribed finite depth. No first or last material atom is posited. -/
inductive Descent {X : Type} (sub : X → X → Prop) (live : X → Prop) (x : X) :
    Nat → X → Prop where
  | start : live x → Descent sub live x 0 x
  | step {n y z} : Descent sub live x n y → sub z y → live z → Descent sub live x (n+1) z

/-- Monadologie 64–68. The endpoint after a positive number of
    steps is a proper part of the starting body. -/
theorem organism {X : Type} (sub : X → X → Prop) (live : X → Prop)
    (proper : ∀ y, ¬ sub y y)
    (inside : ∀ a b c, sub a b → sub b c → sub a c)
    (parts : ∀ y, live y → ∃ z, sub z y ∧ live z)
    (x : X) (hx : live x) (n : Nat) :
    ∃ y, live y ∧ Descent sub live x (n+1) y ∧ sub y x ∧ y ≠ x := by
  induction n with
  | zero =>
    obtain ⟨y,p,hy⟩ := parts x hx
    exact ⟨y,hy,.step (.start hx) p hy,p,fun e => proper x (e ▸ p)⟩
  | succ n ih =>
    obtain ⟨y,hy,h,p,_⟩ := ih
    obtain ⟨z,q,hz⟩ := parts y hy
    have r := inside z y x q p
    exact ⟨z,hz,.step h q hz,r,fun e => proper x (e ▸ r)⟩

/-- Theodicy 9–10. Fix the particular evil and the particular
    good that Leibniz says would not have been reached without it.
    The necessity premise is restricted to the cases compared. -/
theorem connectedGoods {W : Type} (within evil good : W → Prop)
    (actual : W) (present : evil actual) (obtained : good actual)
    (depends : ∀ w, within w → good w → evil w) :
    ∀ w, within w → ¬ evil w → w ≠ actual ∧ good actual ∧ ¬ good w := by
  intro w hw absent
  have missing : ¬ good w := fun h => absent (depends w hw h)
  exact ⟨fun same => absent (same.symm ▸ present), obtained, missing⟩

/-- Fifth paper to Clarke §47. A precedes B in a place.
    Signed separations on a line represent the relations to C, E, F, G. -/
theorem places {X : Type} (u v : X → Int) (a b : X) (refs : X → Prop)
    (present : ∃ r, refs r) (still : ∀ r, refs r → v r = u r) :
    (∀ r, refs r → v b - v r = u a - u r) ↔ v b = u a := by
  constructor
  · intro h
    obtain ⟨r,hr⟩ := present
    have := h r hr
    rw [still r hr] at this
    omega
  · intro h r hr
    rw [still r hr,h]

/-- 1679. The man (6) contains animal (2) and rational (3). Neither of
    the latter is a species of the other. Common *positive* multiples
    here witness a shared term under the assumed encoding. -/
theorem rationalAnimal :
    (2 : Nat) ∣ 6 ∧ (3 : Nat) ∣ 6 ∧ ¬ (2 : Nat) ∣ 3 ∧ ¬ (3 : Nat) ∣ 2 ∧
      ¬ (∀ a b c : Nat, 0 < c → a ∣ c → b ∣ c → a ∣ b ∨ b ∣ a) := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  intro h
  exact (by decide : ¬ ((2:Nat) ∣ 3 ∨ (3:Nat) ∣ 2))
    (h 2 3 6 (by decide) (by decide) (by decide))

/-- A VI,4 pp. 225–226. Store the magnitudes of the positive and negative
    numbers in separate positions. Keep divisibility and coherence apart. -/
def contains (s p : Nat × Nat) : Prop := p.1 ∣ s.1 ∧ p.2 ∣ s.2
def clash (s : Nat × Nat) : Prop := ∃ d : Nat, 1 < d ∧ d ∣ s.1 ∧ d ∣ s.2

theorem signs :
    contains (130,35) (13,5) ∧ contains (130,35) (10,7) ∧ clash (130,35) ∧
      ¬ (∀ x y z, contains x y → contains x z → ¬ clash x) := by
  have a : contains (130,35) (13,5) := by unfold contains; decide
  have b : contains (130,35) (10,7) := by unfold contains; decide
  have c : clash (130,35) := ⟨5,by decide,by decide,by decide⟩
  exact ⟨a,b,c,fun h => h _ _ _ a b c⟩

/-- 1676. Track the argument for an arbitrary collection, including
    the two requirements about a proof of incompatibility. -/
theorem perfections (conflict obvious proof analysis : Prop)
    (exhaust : conflict → obvious ∨ proof) (notPlain : ¬ obvious)
    (needs : proof → analysis) (simple : ¬ analysis) : ¬ conflict :=
  fun h => (exhaust h).elim notPlain (fun pr => simple (needs pr))

/-- Test a weaker *pairwise only* version against three predicates. -/
theorem pairwise :
    ∃ M : Fin 3 → Fin 3 → Prop, (∀ i j, ∃ x, M i x ∧ M j x) ∧
      ¬ (∃ x, ∀ i, M i x) := by
  refine ⟨fun i x => x ≠ i, ?_, ?_⟩
  · intro i j
    by_cases h : (0:Fin 3) ≠ i ∧ (0:Fin 3) ≠ j
    · exact ⟨0,h⟩
    by_cases k : (1:Fin 3) ≠ i ∧ (1:Fin 3) ≠ j
    · exact ⟨1,k⟩
    exact ⟨2,by omega,by omega⟩
  · exact fun ⟨x,h⟩ => h x rfl

/-- Reply to Bayle, Rorarius. Each present thought tends towards
    a change. In the comparison with the universe it expresses,
    the same ground explains the two corresponding changes. -/
theorem tendency {T C U R : Type} (present : T → Prop)
    (tends : T → C → Prop) (express : C → U → Prop)
    (inner : R → C → Prop) (world : R → U → Prop)
    (particular : ∀ t, present t → ∃ c, tends t c)
    (represents : ∀ t c, present t → tends t c → ∃ u, express c u)
    (same : ∀ c u, express c u → ∃ r, inner r c ∧ world r u) :
    ∀ t, present t → ∃ c u r, tends t c ∧ express c u ∧ inner r c ∧ world r u := by
  intro t ht
  obtain ⟨c,hc⟩ := particular t ht
  obtain ⟨u,hu⟩ := represents t c ht hc
  obtain ⟨r,h⟩ := same c u hu
  exact ⟨c,u,r,hc,hu,h⟩

/-- Considérations sur la doctrine d’un esprit universel.
    P and Q record *believing* opposed contents. Exclusion is the
    premise Leibniz uses for the subject of these acts. -/
theorem bearers {S : Type} (p q : S → Prop) (a b : S)
    (first : p a) (other : q b) (opposed : ∀ s, ¬ (p s ∧ q s)) :
    a ≠ b := by
  intro e
  exact opposed b ⟨e ▸ first, other⟩

/-- Second essay on dynamics, 3 at 2 versus 2 at 3. -/
theorem meeting :
    3*2 = (2*3 : Nat) ∧ 3*2^2 = (12:Nat) ∧ 2*3^2 = (18:Nat) ∧
    ¬ ∃ f : Nat → Nat, ∀ m v : Nat, f (m*v) = m*v^2 := by
  refine ⟨rfl,rfl,rfl,?_⟩
  rintro ⟨_,h⟩
  exact (by decide : (12:Nat) ≠ 18) ((h 3 2).symm.trans (h 2 3))

/-- Same load moved the same distance. Choose units of distance in
    which the slow trip covers one unit per hour. -/
def action (mass travel speed : Nat) : Nat := mass * travel * speed
theorem transport (m d : Nat) (hm : m > 0) (hd : d > 0) :
    action m d 2 = 2 * action m d 1 ∧ action m d 1 < action m d 2 := by
  unfold action
  have := Nat.mul_pos hm hd
  omega

/-- A distinction for the infinitesimal method. Code comparison of
    1/n with 1/k by cross-multiplying positive denominators. -/
theorem assignable :
    (∀ k : Nat, 0 < k → ∃ n : Nat, 0 < n ∧ 1 * k < 1 * n) ∧
    ¬ (∃ n : Nat, 0 < n ∧ ∀ k : Nat, 0 < k → 1 * k < 1 * n) := by
  refine ⟨fun k _ => ⟨k+1,by omega,by omega⟩,?_⟩
  exact fun ⟨n,h,all⟩ => Nat.lt_irrefl _ (all n h)

/-- New Essays IV.xvi.9. Do not equate repeated reports with
    equally admissible *independent appraisals*; here we merely compare
    counting each group once with duplicating the first. -/
theorem appraisers (v : Nat) :
    (3*v = 1000+1400+1500 ↔ v = 1300) ∧
    (4*v = 1000+1400+1500+1000 → v ≠ 1300) ∧
    (4*1225 = (1000+1400+1500+1000 : Nat)) := by omega

def faces : List Nat := [1,2,3,4,5,6]
def throws : List (Nat × Nat) := (faces.map (fun a => faces.map (fun b => (a,b)))).join
def hits (s : Nat) : List (Nat × Nat) := throws.filter (fun p => p.1 + p.2 == s)
def unordered (s : Nat) : List (Nat × Nat) := (hits s).filter (fun p => p.1 ≤ p.2)

/-- The number of ordered outcomes doubles both counts in the example.
    Replacing seven by six tests the effect of the double (3,3). -/
theorem dice :
    throws.length = 36 ∧ unordered 7 = [(1,6),(2,5),(3,4)] ∧
      unordered 9 = [(3,6),(4,5)] ∧ (hits 7).length = 6 ∧ (hits 9).length = 4 ∧
      3 * (hits 9).length = 2 * (hits 7).length ∧
      (unordered 6).length = (unordered 7).length ∧ (hits 6).length = 5 := by
  decide

/-- IV.xvi.11. Truth functions are a narrow test of what information
    is added by exact copies of a single testimony. -/
theorem copies {W : Type} (original : W → Bool) (copy : Nat → W → Bool)
    (faithful : ∀ i w, copy i w = original w) (u v : W) :
    original u = original v ↔ ∀ i, copy i u = copy i v := by
  exact ⟨fun h i => (faithful i _).trans (h.trans (faithful i _).symm),
    fun h => (faithful 0 _).symm.trans ((h 0).trans (faithful 0 _))⟩

/-- A IV,10 p.32. The elephant is already charging. The refusal
    leaves the danger in place. An available intervention would end it. -/
theorem drum :
    ∃ (harm : Bool → Prop) (done : Bool), harm false ∧ ¬ harm true ∧
      harm done ∧ (harm done ↔ harm false) ∧ (∃ a, ¬ harm a) ∧ done ≠ true := by
  exact ⟨fun a => a = false,false,rfl,(by decide),rfl,Iff.rfl,
    ⟨true,by decide⟩,Bool.false_ne_true⟩

/-- Méditation sur la notion commune de la justice, A IV 10, p. 35.
    Distinguish the judgment made from the accused's place from
    the review of everyone concerned. Leave the balance open. -/
theorem judge {I D : Type} (concerned : I → Prop) (considered : D → I → Prop)
    (just : D → Prop) (prevails : D → Prop)
    (review : ∀ d, just d → ∀ i, concerned i → considered d i)
    (balance : ∀ d, just d → prevails d)
    (accused : I) (others : ∃ i, concerned i ∧ i ≠ accused) :
    ∀ d, just d → prevails d ∧ ∃ i, i ≠ accused ∧ concerned i ∧ considered d i := by
  intro d h
  obtain ⟨i,hi,diff⟩ := others
  exact ⟨balance d h, i, diff, hi, review d h i hi⟩

/-- Preliminary discourse §5. Refuting a particular objection can
    undercut a reason for disbelief without proving the doctrine. -/
theorem reply :
    ∃ (doctrine objection objectionAnswered : Nat → Prop),
      (∀ i, objection i → ¬ doctrine i) ∧
      (∀ i, objectionAnswered i ↔ ¬ objection i) ∧
      (∃ i, objectionAnswered i ∧ doctrine i) ∧
      (∃ j, objectionAnswered j ∧ ¬ doctrine j) ∧ (∃ k, objection k) := by
  exact ⟨fun i => i = 1, fun i => i = 0, fun i => i ≠ 0,
    fun _ h => by omega,fun _ => Iff.rfl,
    ⟨1,by decide,rfl⟩, ⟨2,by decide,by decide⟩, 0,rfl⟩

/-- Fifth paper §§21–26. Restricting a principle to an order
    satisfying a given requirement leaves its unrestricted extension open. -/
theorem naturalOrder :
    ∃ (fits : Bool → Prop) (mark : Bool → Bool → Bool),
      fits true ∧ mark true false ≠ mark true true ∧
      (∀ w x y, fits w → mark w x = mark w y → x = y) ∧
      (∃ w x y, ¬ fits w ∧ x ≠ y ∧ mark w x = mark w y) ∧
      ¬ (∀ w x y, mark w x = mark w y → x = y) := by
  let mark := fun w x : Bool => if w then x else false
  refine ⟨fun w => w = true,mark,rfl,Bool.false_ne_true,?_,
    ⟨false,false,true,Bool.false_ne_true,Bool.false_ne_true,rfl⟩,?_⟩
  · intro w x y e
    change w = true at e
    subst w
    exact fun h => h
  · exact fun h => Bool.false_ne_true (h false false true rfl)

/-- Fourth paper §4 and Fifth §23. All distinct leaves in an observed
    range may differ without that difference continuing beyond that range. -/
theorem garden (n : Nat) :
    ∃ (f g : Nat → Nat), (∀ i, i ≤ n → f i = g i) ∧
      (∀ i j, i ≤ n → j ≤ n → f i = f j → i = j) ∧
      (∀ i j, f i = f j → i = j) ∧
      (∃ i j, n < i ∧ n < j ∧ i ≠ j ∧ g i = g j) := by
  refine ⟨id,fun i => if i ≤ n then i else n,?_,fun _ _ _ _ h => h, fun _ _ h => h,
    n+1,n+2,by omega,by omega,by omega,?_⟩
  · intro i r
    exact (if_pos r).symm
  · simp only [if_neg (show ¬ n+1 ≤ n by omega), if_neg (show ¬ n+2 ≤ n by omega)]

/-- 为 Gallois 写的稿本，约 1672 年末，A II 1，第 109 号，第 349 页第 9–17 行。先检验把每个正整数配给它的二倍这一步，再看同一上界能否原样保留。 -/
theorem doubles :
    (∀ i j : Nat, 2*i = 2*j → i = j) ∧ (∀ i : Nat, 0 < i → 2*i ≠ 1) ∧ (∀ n y : Nat, ((∃ i, 0 < i ∧ y = 2*i) ∧ y ≤ 2*n) ↔ ∃ i, 0 < i ∧ i ≤ n ∧ y = 2*i) ∧ ∀ n : Nat, 0 < n → n < 2*n := by
  refine ⟨by intros; omega, by intros; omega, ?_, by intros; omega⟩
  intro n y
  constructor
  · rintro ⟨⟨i,p,e⟩,q⟩
    exact ⟨i,p,by omega,e⟩
  · rintro ⟨i,p,q,e⟩
    exact ⟨⟨i,p,e⟩,by omega⟩

/-- A II 1, 349 and 352. Use the actual doubling map. The passage
    from pairing to equality of number remains an explicit premise. -/
theorem wholeNumber {N : Type} (number : (Nat → Prop) → N → Prop)
    (byPairing : ∀ (f : Nat → Nat) (n : N),
      (∀ i j, f i = f j → i = j) →
      number (fun x => 0 < x) n → number (fun y => ∃ i, 0 < i ∧ y = f i) n)
    (greater : ∀ F n, (∀ x, F x → 0 < x) → (∃ x, 0 < x ∧ ¬ F x) →
      number (fun x => 0 < x) n → ¬ number F n) :
    ¬ ∃ n, number (fun x => 0 < x) n := by
  rintro ⟨n,h⟩
  let E := fun y : Nat => ∃ i, 0 < i ∧ y = 2*i
  have pos : ∀ x, E x → 0 < x := by
    rintro x ⟨i,hi,rfl⟩
    omega
  have miss : ¬ E 1 := fun ⟨i,hi,e⟩ => doubles.2.1 i hi e.symm
  exact greater E n pos ⟨1, Nat.zero_lt_one, miss⟩ h
    (byPairing (fun i => 2*i) n doubles.1 h)

/-- 《论最小与最大，论物体与心灵》，A VI 3，第 5 号，第 98 页。此稿借开方把正平方数配回正整数。检验唯一性和确为真部两件事。 -/
theorem squares :
    (∀ i j : Nat, i*i = j*j → i = j) ∧ (∀ i : Nat, 0 < i → 0 < i*i) ∧ ¬ ∃ i : Nat, 0 < i ∧ i*i = 2 := by
  have inc {x y : Nat} (p : x < y) : x*x < y*y :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt p))
      (Nat.mul_lt_mul_of_pos_left p (Nat.zero_lt_of_lt p))
  refine ⟨?_, fun _ h => Nat.mul_pos h h, ?_⟩
  · intro x y e
    rcases Nat.lt_trichotomy x y with l|r|l
    · exact (Nat.ne_of_lt (inc l) e).elim
    · exact r
    · exact (Nat.ne_of_lt (inc l) e.symm).elim
  · rintro ⟨i,p,e⟩
    by_cases h : i = 1
    · subst i; contradiction
    · have t := Nat.mul_le_mul (show 2 ≤ i by omega) (show 2 ≤ i by omega)
      omega

end Read.Leibniz

namespace Scope.Leibniz
open Read.Leibniz

/-- 删去可以把每个可取的半径再向外延长这一项。 -/
theorem altered_wheel : ¬ (
    ∀ (A : Nat → Prop) (v : Nat → Nat), (∀ r s, A r → A s → r < s → v r < v s) → ¬ ∃ r, A r ∧ ∀ s, A s → v s ≤ v r) := by
  intro h
  exact h (fun r => r ≤ 10) (fun r => r) (fun _ _ _ _ lt => lt)
    ⟨10, Nat.le_refl _, fun _ hs => hs⟩

/-- 删去参照物仍在原处的条件。 -/
theorem altered_places : ¬ (
    ∀ {X : Type} (u v : X → Int) (a b : X) (R : X → Prop), (∃ r, R r) → ((∀ r, R r → v b - v r = u a - u r) ↔ v b = u a)) := by
  intro h
  have e := (h (fun x : Int => x) (fun x => if x = 0 then 1 else x)
    1 2 (fun r => r = 0) ⟨0,rfl⟩).mp (by rintro _ rfl; decide)
  exact (by decide : (2 : Int) ≠ 1) e

end Scope.Leibniz
