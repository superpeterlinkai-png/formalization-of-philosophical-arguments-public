/- Historical texts and formula keys are indexed under HUS-001–HUS-023.
   All interpretive assumptions are local to the corresponding theorem.
   Lean 4.8.0, core only. -/
namespace Roundtrip.Husserl

-- HUS-001 · Über den Begriff der Zahl (1887), p. 27.
theorem orderAndCollection {I A : Type} (v : I → A) (r : I → I) (j : I)
    (inv : ∀ i, r (r i) = i) (diff : v j ≠ v (r j)) :
    (∀ a, (∃ i, v i = a) ↔ ∃ i, v (r i) = a) ∧ v ≠ (fun i => v (r i)) := by
  constructor
  · intro a
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨r i, by rw [inv, hi]⟩
    · rintro ⟨i, hi⟩
      exact ⟨r i, hi⟩
  · intro h
    exact diff (congrFun h j)

-- HUS-002 · Philosophie der Arithmetik (1891), ch. VI, p. 110.
theorem freshAndExhaustive {A B : Type} (f : A → B) :
    ((∀ i j, f i = f j → i = j) ∧ (∀ b, ∃ i, f i = b)) ↔
      ∀ b, ∃ i, f i = b ∧ ∀ j, f j = b → j = i := by
  constructor
  · rintro ⟨inj, surj⟩ b
    obtain ⟨i, h⟩ := surj b
    exact ⟨i, h, fun j hj => inj j i (hj.trans h.symm)⟩
  · intro h
    constructor
    · intro i j heq
      obtain ⟨k, _, uniq⟩ := h (f j)
      exact (uniq i heq).trans (uniq j rfl).symm
    · intro b
      obtain ⟨i, hi, _⟩ := h b
      exact ⟨i, hi⟩

-- HUS-003 · Philosophie der Arithmetik (1891), appendix to part I, p. 196.
-- Each pair labels one apple. List order is the order of counting.
abbrev Apple := Bool × Bool
def fourApples : List Apple :=
  [(false,false), (false,true), (true,false), (true,true)]
def fourReordered : List Apple :=
  [(true,true), (false,true), (true,false), (false,false)]

theorem countAndLast :
    (∀ a : Apple, a ∈ fourApples ∧ a ∈ fourReordered) ∧
    fourApples.length = 4 ∧ fourReordered.length = 4 ∧
    fourApples.getLast? = some (true,true) ∧
    fourReordered.getLast? = some (false,false) ∧
    fourApples.getLast? ≠ fourReordered.getLast? := by
  constructor
  · rintro ⟨a,b⟩
    cases a <;> cases b <;> decide
  · exact ⟨rfl, rfl, rfl, rfl, by decide⟩

-- HUS-004 · Logische Untersuchungen I, 2nd ed., §14, p. 42.
theorem opposedNorms {A : Type} (good : A → Prop) :
    (∀ p : A → Prop, ¬ ((∀ x, good x → p x) ∧ (∀ x, good x → ¬ p x))) ↔
      ∃ x, good x := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro none
    exact h good ⟨fun _ hx => hx, fun x hx _ => none ⟨x,hx⟩⟩
  · rintro ⟨x,hx⟩ p ⟨yes,no⟩
    exact no x hx (yes x hx)

-- HUS-005 · Logische Untersuchungen I, 2nd ed., §36, p. 117.
theorem speciesAndTruth {S P : Type} (T : S → P → Prop) :
    (∃ truth : P → Prop, ∀ s p, T s p ↔ truth p) ↔
      ∀ s t p, T s p ↔ T t p := by
  constructor
  · rintro ⟨_, h⟩ s t p
    exact (h s p).trans (h t p).symm
  · intro h
    exact ⟨fun p => ∃ s, T s p, fun s p =>
      ⟨fun hs => ⟨s,hs⟩, fun ⟨t,ht⟩ => (h t s p).mp ht⟩⟩

-- HUS-006 · Logische Untersuchungen II/1, 2nd ed., I §12, p. 47.
theorem meaningAndReference {E M O : Type} (m : E → M) (r : E → O)
    (a b c d : E) (hr : r a = r b) (hm : m a ≠ m b)
    (hm' : m c = m d) (hr' : r c ≠ r d) :
    (¬ ∃ f : O → M, ∀ x, m x = f (r x)) ∧
    (¬ ∃ g : M → O, ∀ x, r x = g (m x)) := by
  constructor
  · rintro ⟨f,h⟩
    exact hm ((h a).trans ((congrArg f hr).trans (h b).symm))
  · rintro ⟨g,h⟩
    exact hr' ((h c).trans ((congrArg g hm').trans (h d).symm))

-- HUS-007–HUS-008 · Logische Untersuchungen II/1, 2nd ed., III §14, pp. 262–263.
-- D x y records a required complement y for x. The whole is a domain of parts.
def independent {A : Type} (D : A → A → Prop) (p w : A → Prop) : Prop :=
  (∀ x, p x → w x) ∧ ∀ x y, p x → w y → D x y → p y

theorem independentPart {A : Type} (D : A → A → Prop) (p g w : A → Prop)
    (pg : independent D p g) (gw : independent D g w) :
    independent D p w := by
  refine ⟨fun x hx => gw.1 x (pg.1 x hx), ?_⟩
  intro x y px wy d
  have gy := gw.2 x y (pg.1 x px) wy d
  exact pg.2 x y px gy d

-- HUS-008. Satz 4 and its parenthetical qualification.
theorem smallerWhole :
    (∀ (A : Type) (D : A → A → Prop) (p g w : A → Prop),
      (∀ x, p x → g x) → (∀ x, g x → w x) →
      ¬ independent D p g → ¬ independent D p w) ∧
    (∃ (D : Nat → Nat → Prop) (p g w : Nat → Prop),
      independent D p g ∧ (∀ x, g x → w x) ∧
      (∃ x, g x ∧ ¬ p x) ∧ (∃ y, w y ∧ ¬ g y) ∧ ¬ independent D p w) := by
  constructor
  · intro A D p g w pg gw dep ind
    exact dep ⟨pg, fun x y px gy need => ind.2 x y px (gw y gy) need⟩
  refine ⟨fun x y => x = 0 ∧ y = 2, fun x => x = 0, fun x => x ≤ 1,
    fun x => x ≤ 2, ⟨?_,?_⟩, fun _ hx => Nat.le.step hx,
    ⟨1, by decide, by decide⟩, ⟨2, by decide, by decide⟩, ?_⟩
  · rintro x rfl
    decide
  · rintro _ _ _ hy ⟨_, rfl⟩
    exact False.elim ((by decide : ¬ 2 ≤ 1) hy)
  · intro h
    exact (by decide : (2 : Nat) ≠ 0) (h.2 0 2 rfl (by decide) ⟨rfl,rfl⟩)

-- HUS-009 · Logische Untersuchungen II/1, 2nd ed., V §11, p. 373.
-- a denotes an act, not a fictional object. R witnesses actual reference.
theorem emptyIntention {A O : Type} (I : A → Prop) (R : A → O → Prop)
    (a : A) (aim : I a) (empty : ∀ x, ¬ R a x) :
    ¬ (∀ e, I e → ∃ x, R e x) ∧ ¬ (∃ f : A → O, ∀ e, I e → R e (f e)) := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := h a aim
    exact empty x hx
  · rintro ⟨f,h⟩
    exact empty (f a) (h a aim)

-- HUS-010 · Ideen I (1913), §24, pp. 43–44.
theorem limitsOfGivenness {C : Type} (given claim : C → Prop) :
    (∀ right : C → Prop, (∀ x, given x → right x) → ∀ x, claim x → right x) ↔
      ∀ x, claim x → given x := by
  constructor
  · intro h
    exact h given (fun _ hx => hx)
  · intro sub right h x hx
    exact h x (sub x hx)

-- HUS-011 · Ideen I, §32, pp. 56–57.
-- p and its denial can both be in the suspended class.
def active {C : Type} (use world : C → Prop) (x : C) := use x ∧ ¬ world x

theorem limitedSuspension {C : Type} (u w : C → Prop) (p n : C)
    (hp : w p) (hn : w n) :
    ¬ active u w p ∧ ¬ active u w n ∧
      ((∃ q, active u w q) ↔ ¬ (∀ q, u q → w q)) := by
  refine ⟨fun h => h.2 hp, fun h => h.2 hn, ?_⟩
  constructor
  · rintro ⟨q,hq,hout⟩ sub
    exact hout (sub q hq)
  · intro non
    apply Classical.byContradiction
    intro h
    exact non (fun q hq => Classical.byContradiction (fun hw => h ⟨q,hq,hw⟩))

-- HUS-012 · Ideen I, §89, pp. 183–184.
theorem treeAndSense {A W : Type} (burn : W → A → Prop) (tree sense : A)
    (can : ∃ w, burn w tree) (cannot : ∀ w, ¬ burn w sense) :
    tree ≠ sense ∧ ¬ (∀ w, burn w tree ↔ burn w sense) := by
  obtain ⟨w,h⟩ := can
  exact ⟨fun eq => cannot w (eq ▸ h), fun same => cannot w ((same w).mp h)⟩

-- HUS-013. Vorlesungen §7. Keep the passage of an earlier phase
-- into the past apart from the further test of a point-like now.
theorem currentPhase {T : Type} (now past : T → T → Prop) (a b : T)
    (atPhase : ∀ t, now t t) (elapsed : past b a)
    (recedes : ∀ t x, past t x → ¬ now t x) :
    now a a ∧ now b b ∧ past b a ∧ ¬ now b a ∧ a ≠ b ∧
    ((∀ t x y, now t x → now t y → x = y) → ¬ (∃ t, ∀ x, now t x)) := by
  have gone := recedes b a elapsed
  have distinct : a ≠ b := fun eq => gone (eq ▸ atPhase a : now b a)
  refine ⟨atPhase a, atPhase b, elapsed, gone, distinct, ?_⟩
  rintro point ⟨t, whole⟩
  exact distinct (point t a b (whole a) (whole b))

-- HUS-014 · Vorlesungen (1928), §13, pp. 393–394.
-- R, P and E refer to a fixed theme. Time indices are ordered sample positions.
def prior (R P : Nat → Prop) : Prop :=
  ∀ t, R t → ∃ s, s < t ∧ P s

theorem retentionAndEvent :
    (∀ R P : Nat → Prop, prior R P → ¬ R 0) ∧
    (∃ R P E : Nat → Prop, prior R P ∧ R 1 ∧ (∀ t, ¬ E t) ∧ ¬ prior R E) := by
  constructor
  · intro R P link atZero
    obtain ⟨s,lt,_⟩ := link 0 atZero
    exact Nat.not_lt_zero s lt
  · refine ⟨fun t => t = 1, fun t => t = 0, fun _ => False, ?_, rfl, fun _ h => h, ?_⟩
    · rintro t rfl
      exact ⟨0,by decide,rfl⟩
    · intro link
      obtain ⟨_,_,h⟩ := link 1 rfl
      exact h

-- HUS-015 · Formale und transzendentale Logik (1929), §§14–15, pp. 48–49.
theorem truthAndConsistency {J W : Type} (holds : W → J → Prop) (neg : J → J)
    (theory : J → Prop) (law : ∀ w j, holds w (neg j) → ¬ holds w j)
    (model : ∃ w, ∀ j, theory j → holds w j) :
    ¬ ∃ j, theory j ∧ theory (neg j) := by
  obtain ⟨w,hw⟩ := model
  rintro ⟨j,yes,no⟩
  exact law w j (hw (neg j) no) (hw j yes)

-- HUS-016. Formale und transzendentale Logik, §90, p. 196.
-- J ranges over grammatically coherent judgments. Confirmation and
-- conflict alike require a common experiential field for the two terms.
theorem restrictedBivalence {J X : Type} (S P : J → X → Prop)
    (pos neg : J → Prop) (red : J)
    (confirm : ∀ j, pos j → ∃ x, S j x ∧ P j x)
    (conflict : ∀ j, neg j → ∃ x, S j x ∧ P j x)
    (apart : ∀ x, S red x → ¬ P red x) :
    ¬ pos red ∧ ¬ neg red ∧ ¬ (∀ j, pos j ∨ neg j) := by
  have none : ¬ ∃ x, S red x ∧ P red x :=
    fun ⟨x,s,p⟩ => apart x s p
  have noPos : ¬ pos red := fun h => none (confirm red h)
  have noNeg : ¬ neg red := fun h => none (conflict red h)
  exact ⟨noPos, noNeg, fun h => (h red).elim noPos noNeg⟩

-- HUS-017 · Philosophie als strenge Wissenschaft, Logos I (1910/11), pp. 340–341.
-- D and P indicate methods used on a particular occasion, not provability in principle.
theorem rigorAndMethod {A : Type} (D P K : A → Prop)
    (witness : ∃ x, D x ∧ K x ∧ ¬ P x) :
    (¬ ∀ x, K x → P x) ∧
    (∀ test : A → Prop, (∀ x, K x → test x) → ∃ x, D x ∧ test x ∧ ¬ P x) := by
  obtain ⟨x,dx,kx,np⟩ := witness
  exact ⟨fun h => np (h x kx), fun test h => ⟨x,dx,h x kx,np⟩⟩

-- HUS-018 · Logische Untersuchungen II/2, 2nd ed., VI §4, pp. 14–16.
-- The speaker can describe a single sight in several ways. The listener need not look.
theorem blackbird {A O M : Type} (per : A → Option O) (sense : A → M)
    (s other hear : A) (o : O)
    (a : per s = some o) (b : per other = some o) (c : sense s ≠ sense other)
    (d : per hear = none) (e : sense hear = sense s) :
    (¬ ∀ x, sense x = sense s → ∃ t, per x = some t) ∧
    (¬ ∃ f : O → M, ∀ x t, per x = some t → sense x = f t) := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := h hear e
    cases d.symm.trans ht
  · rintro ⟨f,h⟩
    exact c ((h s o a).trans (h other o b).symm)

-- HUS-019. Ideen I §41. "Same" here is identity as intended.
-- No function to independently existing physical objects is required.
theorem tableRevisited {A : Type} (same : A → A → Prop) (a b : A)
    (synthesis : same a b) (distinct : a ≠ b) :
    (∃ x y, same x y ∧ x ≠ y) ∧ ¬ (∀ x y, same x y → x = y) := by
  exact ⟨⟨a,b,synthesis,distinct⟩, fun h => distinct (h a b synthesis)⟩

-- HUS-020. §41. A common intentional target can allow distinct profiles.
theorem shiftingProfiles {A O P : Type} (obj : A → O) (view : A → P)
    (a b : A) (s : obj a = obj b) (v : view a ≠ view b) :
    (∃ x y, obj x = obj y ∧ x ≠ y) ∧ ¬ ∃ f : O → P, ∀ x, view x = f (obj x) := by
  have t := tableRevisited (fun x y => obj x = obj y) a b s
    (fun h => v (congrArg view h))
  refine ⟨t.1, ?_⟩
  rintro ⟨f,h⟩
  exact v ((h a).trans ((congrArg f s).trans (h b).symm))

-- HUS-021. Ideen I §44. A viewpoint may be succeeded by many
-- possible views. Some feature in the horizon can come into view.
theorem sidesAlternate {A S : Type} (shown horizon : A → S → Prop)
    (accessible : A → A → Prop)
    (latent : ∀ a s, horizon a s → ¬ shown a s)
    (change : ∀ a, ∃ b s, accessible a b ∧ horizon a s ∧ shown b s) :
    (∀ a, ∃ b s, accessible a b ∧ ¬ shown a s ∧ shown b s) ∧
    ¬ (∃ a, ∀ s, (∃ b, shown b s) → shown a s) := by
  have step (a : A) : ∃ b s, accessible a b ∧ ¬ shown a s ∧ shown b s := by
    obtain ⟨b,s,access,h,v⟩ := change a
    exact ⟨b,s,access,latent a s h,v⟩
  refine ⟨step, ?_⟩
  rintro ⟨a,all⟩
  obtain ⟨b,s,_,hidden,v⟩ := step a
  exact hidden (all s ⟨b,v⟩)

-- HUS-022. §§24, 32. Scope of a restricted assertion after suspension.
theorem restrictedClaim {C : Type} (G U W : C → Prop) (p n q : C)
    (pW : W p) (nW : W n) (allow : U q) (remain : ¬ W q)
    (bound : ∀ x, active U W x → G x) :
    ¬ active U W p ∧ ¬ active U W n ∧ active U W q ∧
      (∀ R : C → Prop, (∀ x, G x → R x) → R q) := by
  have h := limitedSuspension U W p n pW nW
  have r := (limitsOfGivenness G (active U W)).2 bound
  exact ⟨h.1,h.2.1,⟨allow,remain⟩,fun R k => r R k q ⟨allow,remain⟩⟩

-- HUS-023. §44 read with §24. Apply the bound to claims of
-- present display, without restricting what else can be intended.
theorem presentAndPossible {A S : Type} (shown horizon : A → S → Prop)
    (accessible : A → A → Prop)
    (latent : ∀ a s, horizon a s → ¬ shown a s)
    (change : ∀ a, ∃ b s, accessible a b ∧ horizon a s ∧ shown b s) :
    ¬ (∃ a, ∀ R : S → Prop, (∀ s, shown a s → R s) →
      ∀ s, (∃ b, shown b s) → R s) := by
  rintro ⟨a,h⟩
  have all := (limitsOfGivenness (shown a) (fun s => ∃ b, shown b s)).1 h
  exact (sidesAlternate shown horizon accessible latent change).2 ⟨a,all⟩

end Roundtrip.Husserl
