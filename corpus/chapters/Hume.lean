/-!
Hume. Numbering HUM-001–HUM-023 follows the source register.
The universal closures are local to each reconstruction.
-/
namespace Roundtrip.Hume

-- HUM-001. Treatise I.iv.6
theorem noInvariantSource {I T : Type} (A : Prop) (D : I → Prop) (C : I → T → Prop)
    (origin : A → ∃ i, D i)
    (matching : ∀ i, D i → ∀ t, C i t)
    (change : ∀ i, ∃ t, ¬ C i t) : ¬ A := by
  intro ha
  obtain ⟨i, hd⟩ := origin ha
  obtain ⟨t, hn⟩ := change i
  exact hn (matching i hd t)

-- HUM-002. Treatise II.iii.3
theorem passionAndJudgment {J : Type} (U : Prop) (S F M : J → Prop)
    (restriction : U → ∃ j, S j ∧ (F j ∨ M j))
    (sound : ∀ j, S j → ¬ F j ∧ ¬ M j) : ¬ U := by
  intro h
  obtain ⟨j, hs, bad⟩ := restriction h
  exact bad.elim (sound j hs).1 (sound j hs).2

-- HUM-003. Treatise III.i.1. Follow only citations in the argument at hand.
-- A marked line contains an ought or an ought not. No inference rule for
-- the truth of such a claim is presupposed by locating its introduction.
inductive Cited (uses : Nat → Nat → Prop) : Nat → Nat → Prop where
  | self (n) : Cited uses n n
  | back {n j i} : uses n j → Cited uses j i → Cited uses n i

theorem traceOught (O : Nat → Prop) (uses : Nat → Nat → Prop) (n : Nat)
    (last : O n) (order : ∀ i j, Cited uses n i → uses i j → j < i)
    (noInitialOught : ∀ i, Cited uses n i → O i → ∃ j, uses i j) :
    ∃ i, Cited uses n i ∧ O i ∧ (∃ j, uses i j) ∧ ∀ j, uses i j → ¬ O j := by
  have extend (i j : Nat) (path : Cited uses n i) (edge : uses i j) : Cited uses n j := by
    clear order noInitialOught last
    induction path with
    | self k => exact .back edge (.self j)
    | back first _ ih => exact .back first (ih edge)
  have find (k : Nat) (path : Cited uses n k) (mark : O k) :
      ∃ i, Cited uses n i ∧ O i ∧ (∃ j, uses i j) ∧ ∀ j, uses i j → ¬ O j := by
    induction k using Nat.strongInductionOn with
    | ind k ih =>
      by_cases h : ∃ j, uses k j ∧ O j
      · obtain ⟨j, ref, marked⟩ := h
        exact ih j (order k j path ref) (extend k j path ref) marked
      · exact ⟨k, path, mark, noInitialOught k path mark, fun j u o => h ⟨j,u,o⟩⟩
  exact find n (.self n) last

-- HUM-004. Enquiry II. Only the uniqueness test needs the rest of the series.
theorem oneMissingShade {X : Type} (I S : X → Prop) (a : X)
    (made : I a) (unseen : ¬ S a) :
    ¬ (∀ x, I x → S x) ∧
    ((∀ x, x ≠ a → I x → S x) →
      ∀ x y, (I x ∧ ¬ S x) → (I y ∧ ¬ S y) → x = y) := by
  refine ⟨fun h => unseen (h a made), ?_⟩
  intro rest x y hx hy
  have identify (z : X) (h : I z ∧ ¬ S z) : z = a :=
    Classical.byContradiction fun hne => h.2 (rest z hne h.1)
  exact (identify x hx).trans (identify y hy).symm

-- HUM-005. Enquiry IV, Part II
theorem finitePast (n : Nat) :
    ∃ f g : Nat → Bool, (∀ i, i < n → f i = true ∧ g i = true) ∧
      f n = true ∧ g n = false := by
  refine ⟨fun _ => true, fun i => decide (i < n), ?_, rfl, ?_⟩
  · intro i h
    exact ⟨rfl, decide_eq_true h⟩
  · exact decide_eq_false (Nat.lt_irrefl n)

-- HUM-006. Enquiry VII, Part II
-- Instances resembling the observed cause and occasions of seeing it
-- may belong to different domains. Each definition includes the actual succession.
def regular {X : Type} (a : X) (similar follows : X → Prop) : Prop :=
  follows a ∧ ∀ x, similar x → follows x

def customary {X T : Type} (a : X) (follows : X → Prop)
    (appears passes : T → Prop) : Prop :=
  follows a ∧ ∀ t, appears t → passes t

theorem twoDefinitions {X T : Type} (a : X) (similar follows : X → Prop)
    (appears passes : T → Prop) (actual : follows a) :
    (regular a similar follows ∧ customary a follows appears passes) ↔
      (∀ x, similar x → follows x) ∧ (∀ t, appears t → passes t) := by
  exact ⟨fun h => ⟨h.1.2, h.2.2⟩, fun h => ⟨⟨actual,h.1⟩,⟨actual,h.2⟩⟩⟩

-- HUM-007. Enquiry X, Part I
theorem residualForce (f m : Nat) :
    (0 < f - m ↔ m < f) ∧ (m ≤ f → f - m + m = f) := by
  omega

-- HUM-008. Enquiry concerning the Principles of Morals III, Part I
theorem conditionsOfJustice {W : Type} (A N U O : W → Prop)
    (extremes : ∀ w, A w ∨ N w → ¬ U w)
    (dependence : ∀ w, ¬ U w → ¬ O w) :
    ∀ w, O w → ¬ A w ∧ ¬ N w := by
  intro w ho
  exact ⟨fun h => dependence w (extremes w (.inl h)) ho,
    fun h => dependence w (extremes w (.inr h)) ho⟩

-- HUM-009. Enquiry concerning the Principles of Morals, Appendix I, V
inductive Pursuit {X : Type} (forSake : X → X → Prop) : X → X → Prop where
  | here (x) : Pursuit forSake x x
  | next {x y z} : forSake x y → Pursuit forSake y z → Pursuit forSake x z

theorem chainOfEnds {X : Type} (D I : X → Prop) (forSake : X → X → Prop)
    (r : X → Nat) (a : X) (start : D a)
    (step : ∀ x, D x → I x ∨ ∃ y, forSake x y ∧ D y ∧ r y < r x) :
    ∃ z, Pursuit forSake a z ∧ D z ∧ I z := by
  have descend (n : Nat) : ∀ x, r x = n → D x → ∃ z, Pursuit forSake x z ∧ D z ∧ I z := by
    induction n using Nat.strongInductionOn with
    | ind n ih =>
      intro x hr hx
      rcases step x hx with hi | ⟨y, edge, hy, lt⟩
      · exact ⟨x, .here x, hx, hi⟩
      · obtain ⟨z, path, hz, iz⟩ := ih (r y) (hr ▸ lt) y rfl hy
        exact ⟨z, .next edge path, hz, iz⟩
  exact descend (r a) a rfl start

-- HUM-010. Enquiry concerning the Principles of Morals, Appendix III
theorem vault :
    ∃ S : (Bool → Prop) → Prop,
      (∀ X Y : Bool → Prop, (∀ i, X i → Y i) → S X → S Y) ∧
      S (fun _ => True) ∧ ∀ b, ¬ S (fun i => i = b) := by
  refine ⟨fun X => ∀ i, X i, fun X Y h hs i => h i (hs i), fun _ => trivial, ?_⟩
  intro b h
  exact Bool.false_ne_true ((h false).trans (h true).symm)

-- HUM-011. Dialogues II.7–9. Only the order of strengths matters here.
theorem limitsOfTransfer (guess stairs : Nat) (room : ∃ d, guess < d ∧ d < stairs) :
    ¬ ∀ d, d < stairs → d ≤ guess := by
  obtain ⟨d, lo, hi⟩ := room; exact fun all => Nat.not_le_of_gt lo (all d hi)

-- HUM-012. Dialogues V, Philo
def covered (P : Bool → Bool → Prop) : Prop := ∀ t, ∃ a, P a t
def sole (P : Bool → Bool → Prop) : Prop := ∃ x, ∀ a t, P a t ↔ a = x

theorem onePlan :
    (∃ P, covered P ∧ sole P) ∧ (∃ Q, covered Q ∧ ¬ sole Q) := by
  constructor
  · exact ⟨fun a _ => a = false, fun _ => ⟨false, rfl⟩, false, fun _ _ => Iff.rfl⟩
  · refine ⟨fun a t => a = t, fun t => ⟨t, rfl⟩, ?_⟩
    rintro ⟨x, h⟩
    exact Bool.false_ne_true (((h false false).mp rfl).trans ((h true true).mp rfl).symm)

-- HUM-013. Dialogues X, Philo reporting Epicurus. Keep the inference
-- from ability and willingness to actual prevention visible.
theorem evilAndPrevention (A W E : Prop)
    (actual : E) (effective : A → W → ¬ E) :
    (W → ¬ A) ∧ (A → ¬ W) ∧ ¬ (A ∧ W) :=
  ⟨fun w a => effective a w actual, fun a w => effective a w actual,
    fun h => effective h.1 h.2 actual⟩

-- HUM-014. Of the First Principles of Government
-- The coercive agent is also a subject of the ruler. Attach that
-- agent's support to the very act of enforcing obedience in question.
theorem opinionAndForce :
    ∃ G O : Bool → Prop, ∃ C : Bool → Bool → Prop,
      (∃ x, G x ∧ ¬ O x ∧ ∃ y, C y x) ∧
      ∀ y x, C y x → G y ∧ O y ∧ y ≠ x := by
  refine ⟨fun _ => True, fun y => y = true, fun y x => y = true ∧ x = false,
    ⟨false, trivial, by decide, true, rfl, rfl⟩, ?_⟩
  rintro _ _ ⟨rfl, rfl⟩
  exact ⟨trivial, rfl, by decide⟩

-- HUM-015. Of Interest. Compare the day after the gift with the day before.
-- Hold the three circumstances in the preceding argument fixed.
theorem moneyAndInterest {W : Type} (M D L P : W → Nat) (r : Nat → Nat → Nat → Nat)
    (x y : W) (more : 2 * M x < M y) (demand : D x = D y)
    (supply : L x = L y) (profits : P x = P y) :
    r (D x) (L x) (P x) = r (D y) (L y) (P y) ∧
    ¬ (∀ i j, M i < M j → r (D j) (L j) (P j) < r (D i) (L i) (P i)) := by
  have same : r (D x) (L x) (P x) = r (D y) (L y) (P y) := by
    rw [demand, supply, profits]
  refine ⟨same, ?_⟩
  intro h
  have strict := h x y (by omega)
  rw [same] at strict
  exact Nat.lt_irrefl _ strict

-- HUM-016. The Natural History of Religion II
theorem indistinguishableRoles {A X : Type} (s : A → X) :
    (∀ x y, s x = s y) ↔ (∀ P : X → Prop, ∀ x y, P (s x) ↔ P (s y)) := by
  constructor
  · intro h P x y
    rw [h x y]
  · intro h x y
    exact (h (fun z => s x = z) x y).mp rfl

-- HUM-017. Abstract, paragraph 11
theorem adamWithoutExperience {X : Type} (C P E : X → Prop) (I D : Prop)
    (conceivable : ∃ x, C x ∧ ¬ E x)
    (possibility : ∀ x, C x → P x)
    (reasonAlone : I → D)
    (demonstration : D → ∀ x, P x → E x) :
    ¬ D ∧ ¬ I := by
  obtain ⟨a, hc, hn⟩ := conceivable
  have nd : ¬ D := fun d => hn (demonstration d a (possibility a hc))
  exact ⟨nd, fun i => nd (reasonAlone i)⟩

-- HUM-018. Of the Standard of Taste, Sancho's two kinsmen
-- The two reported notes can both have a material source in the cask.
theorem jointReports {Taster Note Object : Type}
    (reports : Taster → Note → Prop) (found : Object → Prop)
    (canYield : Object → Note → Prop)
    (leather iron : Note) (thong key : Object)
    (first second : Taster) (r : reports first leather) (s : reports second iron)
    (strap : found thong) (metal : found key)
    (l : canYield thong leather) (i : canYield key iron) :
    ∀ q, q = leather ∨ q = iron → (∃ j, reports j q) ∧ ∃ o, found o ∧ canYield o q := by
  rintro q (rfl | rfl)
  · exact ⟨⟨first,r⟩,thong,strap,l⟩
  · exact ⟨⟨second,s⟩,key,metal,i⟩

-- HUM-019. Enquiry IV. A predictor is allowed any dependence on the past
-- but must agree across histories with the same observed prefix.
def successes (n : Nat) (h : Nat → Bool) := ∀ i, i < n → h i = true

theorem noCertainForecast (n : Nat) (guess : (Nat → Bool) → Bool)
    (depends : ∀ f g, (∀ i, i < n → f i = g i) → guess f = guess g) :
    ∃ h, successes n h ∧ guess h ≠ h n := by
  obtain ⟨f,g,agree,yes,no⟩ := finitePast n
  have eq := depends f g (fun i hi => (agree i hi).1.trans (agree i hi).2.symm)
  by_cases h : guess f = f n
  · refine ⟨g, fun i hi => (agree i hi).2, ?_⟩
    rw [← eq,h,yes,no]
    decide
  · exact ⟨f, fun i hi => (agree i hi).1, h⟩

-- HUM-020. Enquiry V. Hold the present cue and the acquired disposition
-- fixed on a class of histories. Neither follows from a number of trials.
theorem expectationWithoutSuccess (n : Nat) (D Q : (Nat → Bool) → Prop)
    (expect : (Nat → Bool) → Bool)
    (circumstances : ∀ h, successes n h → D h ∧ Q h)
    (custom : ∀ h, D h → Q h → expect h = true) :
    ∃ f g, successes n f ∧ successes n g ∧ expect f = true ∧
      expect g = true ∧ f n = true ∧ g n = false := by
  obtain ⟨f,g,both,yes,no⟩ := finitePast n
  have a : successes n f := fun i hi => (both i hi).1
  have b : successes n g := fun i hi => (both i hi).2
  have ex (h) (s : successes n h) := custom h (circumstances h s).1 (circumstances h s).2
  exact ⟨f,g,a,b,ex f a,ex g b,yes,no⟩

-- HUM-021. Enquiry IV–V. For the two possible continuations, no
-- classifier of the expectation alone can recover the outcome.
theorem expectationAndEvent (n : Nat) (D Q : (Nat → Bool) → Prop)
    (E : (Nat → Bool) → Bool)
    (fixed : ∀ h, successes n h → D h ∧ Q h)
    (custom : ∀ h, D h → Q h → E h = true) :
    ¬ ∃ r : Bool → Bool, ∀ h, successes n h → r (E h) = h n := by
  obtain ⟨f,g,a,b,u,v,y,z⟩ := expectationWithoutSuccess n D Q E fixed custom
  rintro ⟨r,hr⟩
  have one := hr f a
  have two := hr g b
  rw [u,y] at one
  rw [v,z] at two
  exact Bool.noConfusion (one.symm.trans two)

-- HUM-022. Morals, Appendix I. Only preference on grounds of utility.
-- Interest in at least one end is necessary, never assumed sufficient.
theorem concernForEnds {A Z : Type} (U : A → Z → Prop) (C : Z → Prop) (P : A → Prop)
    (indifferent : ∀ a, (∀ z, U a z → ¬ C z) → ¬ P a) :
    ∀ a, P a → ∃ z, U a z ∧ C z := by
  intro a p
  exact Classical.byContradiction fun none =>
    indifferent a (fun z u c => none ⟨z,u,c⟩) p

-- HUM-023. Morals, Appendix I. An observer comparison. The first
-- observer's preference is given, not deduced from usefulness alone.
theorem sharedAssessment {A Z : Type} (U : A → Z → Prop) (C D : Z → Prop)
    (P Q : A → Prop) (a : A)
    (i : ∀ x, (∀ z, U x z → ¬ C z) → ¬ P x)
    (j : ∀ x, (∀ z, U x z → ¬ D z) → ¬ Q x)
    (p : P a) (d : ∀ z, U a z → ¬ D z) :
    (∃ z, U a z ∧ C z ∧ ¬ D z) ∧ P ≠ Q := by
  obtain ⟨z,u,c⟩ := concernForEnds U C P i a p
  exact ⟨⟨z,u,c,d z u⟩,fun h => j a d (h ▸ p)⟩

end Roundtrip.Hume
