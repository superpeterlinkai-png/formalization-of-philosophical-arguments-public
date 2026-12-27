/-!
# Leibniz. Tests of a philosophical reconstruction
Core Lean 4.8.0. Each main declaration is identified by a case number.
The other declarations expose definitions or test variants of a claim.
-/
namespace Roundtrip.Leibniz

-- LBN-001. A true predicate missing from the account of kingship separates
-- its deductive scope from that of the complete individual concept.
theorem alexanderAndKing {P : Type} (trueOf complete royal : P → Prop)
    (covers : ∀ p, trueOf p → complete p)
    (gap : ∃ p, trueOf p ∧ ¬ royal p) :
    (∃ p, complete p ∧ ¬ royal p) ∧ complete ≠ royal := by
  obtain ⟨p, h, no⟩ := gap
  have c := covers p h
  exact ⟨⟨p, c, no⟩, fun eq => no (eq ▸ c)⟩

-- LBN-002. Given a selected course and Caesar's decision to cross under it,
-- a contrary case is compatible with that conditional only outside it.
theorem rubiconConditional {W : Type} (D P : W → Prop) (a : W)
    (selected : D a) (settled : ∀ w, D w → P w) :
    P a ∧ ((∃ w, ¬ P w) ↔ ∃ w, ¬ D w ∧ ¬ P w) := by
  refine ⟨settled a selected, ?_, ?_⟩
  · rintro ⟨w,no⟩
    exact ⟨w, fun h => no (settled w h), no⟩
  · rintro ⟨w,_,no⟩
    exact ⟨w,no⟩

-- LBN-003. Heights 4 and 1, weights 1 and 4, speed ratio 2 to 1.
-- Equal force is granted by the lifting comparison in §XVII.
theorem equalLiftUnequalMotion :
    (1 * 4 : Nat) = 4 * 1 ∧ (1 * 2 : Nat) ≠ 4 * 1 :=
  ⟨rfl, by decide⟩

-- LBN-004. Each process follows its own transition. A relation preserved by
-- their joint advance propagates from the initial pair.
theorem concordantPaths {A B : Type} (x : Nat → A) (y : Nat → B)
    (f : A → A) (g : B → B) (R : A → B → Prop)
    (hx : ∀ n, x (n+1) = f (x n)) (hy : ∀ n, y (n+1) = g (y n))
    (initial : R (x 0) (y 0))
    (preserve : ∀ a b, R a b → R (f a) (g b)) :
    ∀ n, R (x n) (y n) := by
  intro n
  induction n with
  | zero => exact initial
  | succ n ih =>
    rw [hx n, hy n]
    exact preserve _ _ ih

-- LBN-005. Each earlier volume is an exemplar for the next.
-- The same copying rule can perpetuate different texts indefinitely.
theorem earlierCopies :
    (∀ n : Nat, ∃ k : Nat, k = n+1 ∧ n < k) ∧
    ¬ (∃ k : Nat, ∀ n : Nat, n ≤ k) ∧
    (∀ (C : Type) (a b : C), a ≠ b → ∃ f g : Nat → C,
      f 0 = a ∧ g 0 = b ∧ ∀ n, f n = f (n+1) ∧ g n = g (n+1) ∧ f n ≠ g n) := by
  refine ⟨fun n => ⟨n+1, rfl, Nat.lt_succ_self n⟩, ?_, ?_⟩
  · rintro ⟨k, h⟩
    exact Nat.not_succ_le_self k (h (k+1))
  · intro C a b diff
    exact ⟨fun _ => a, fun _ => b, rfl, rfl, fun _ => ⟨rfl,rfl,diff⟩⟩

-- LBN-006. Without constraints on predicates, exact coverage is required.
theorem examplesAndCoverage {A : Type} (seen : A → Prop) :
    (∀ P : A → Prop, (∀ x, seen x → P x) → ∀ x, P x) ↔
    (∀ x, seen x) := by
  constructor
  · intro all
    exact all seen (fun _ h => h)
  · intro coverage P h x
    exact h x (coverage x)

theorem unobservedNext (n : Nat) :
    ∃ P : Nat → Prop, (∀ i, i < n → P i) ∧ ¬ P n :=
  ⟨fun i => i < n, fun _ h => h, Nat.lt_irrefl n⟩

-- LBN-007. A finite evidential chain may use direct recollection or testimony.
-- Only links that preserve attribution are licensed in the main theorem.
inductive Chain {S : Type} (E : S → S → Prop) : S → S → Prop
  | refl (x) : Chain E x x
  | step {x y z} : Chain E x y → E y z → Chain E x z

theorem memoryWithTestimony {S A : Type} (R T : S → S → Prop) (owner : S → A)
    (memory : ∀ x y, R x y → owner x = owner y)
    (witness : ∀ x y, T x y → owner x = owner y)
    (x z : S) (h : Chain (fun i j => R i j ∨ T i j) x z) :
    owner x = owner z := by
  induction h with
  | refl => rfl
  | step _ edge ih =>
    exact ih.trans (edge.elim (memory _ _) (witness _ _))

theorem mistakenTestimony :
    ∃ T : Bool → Bool → Prop, Chain T false true ∧
      (id false : Bool) ≠ id true := by
  exact ⟨fun _ _ => True, .step (.refl false) trivial, Bool.false_ne_true⟩

-- Théodicée I §8. The weak comparison is not assigned a numerical measure.
theorem choiceAndOptimum {W : Type} (asGood : W → W → Prop) (made : W → Prop)
    (wise : ∀ w, made w → ∀ v, asGood w v) :
    (¬ (∃ w, ∀ v, asGood w v) → ¬ (∃ w, made w)) ∧
    ((∃ w, made w) → ∃ w, made w ∧ ∀ v, asGood w v) := by
  constructor
  · rintro none ⟨w,h⟩
    exact none ⟨w,wise w h⟩
  · rintro ⟨w,h⟩
    exact ⟨w,h,wise w h⟩

-- A supplementary reading of Monadologie §§53–55.
theorem reasonToPrefer {W : Type} (asGood ground : W → W → Prop)
    (made : W → Prop)
    (wise : ∀ w, made w → ∀ v, asGood w v)
    (select : ∀ w, made w → ∀ v, v ≠ w → ground w v)
    (fit : ∀ w v, asGood w v → asGood v w → ¬ ground w v) :
    ∀ w, made w → ∀ v, (∀ t, asGood v t) → v = w := by
  intro w hw v best
  apply Classical.byContradiction
  intro ne
  exact fit w v (wise w hw v) (best w) (select w hw v ne)

-- LBN-009. Guarding the post and intervening in town.
theorem guardOnDuty {A : Type} (D S I : A → Prop)
    (possible : ∃ a, D a)
    (post : ∀ a, D a → S a)
    (away : ∀ a, I a → ¬ S a) :
    (∀ a, I a → ¬ D a) ∧ (∃ a, D a ∧ ¬ I a) := by
  obtain ⟨x, hx⟩ := possible
  have conflict : ∀ a, I a → ¬ D a := fun a i d => away a i (post a d)
  exact ⟨conflict, x, hx, fun i => conflict x i hx⟩

-- LBN-010. A settled action can have an opposite outside the assumed order.
theorem freedomAndOrder {W : Type} (I S : Prop) (D A : W → Prop) (w : W)
    (clear : I) (self : S) (actual : D w)
    (fixed : ∀ u, D u → A u) (alternative : ∃ u, ¬ A u) :
    A w ∧ (I ∧ S ∧ ∃ u, ¬ A u) ∧ (∃ u, ¬ D u ∧ ¬ A u) := by
  obtain ⟨v, h⟩ := alternative
  exact ⟨fixed w actual, ⟨clear, self, v, h⟩, v, fun d => h (fixed v d), h⟩

-- LBN-011. The property range is restricted to the nominated internal marks.
theorem internalDiscernment {A P : Type} (F : P → A → Prop) :
    (∀ x y, x ≠ y → ∃ p, ¬ (F p x ↔ F p y)) ↔
    (∀ x y, (∀ p, F p x ↔ F p y) → x = y) := by
  constructor
  · intro separates x y agree
    apply Classical.byContradiction
    intro ne
    obtain ⟨p, h⟩ := separates x y ne
    exact h (agree p)
  · intro identify x y ne
    apply Classical.byContradiction
    intro none
    exact ne (identify x y (fun p =>
      Classical.byContradiction (fun h => none ⟨p, h⟩)))

-- LBN-012. The mill argument isolates a localizability premise.
theorem millTest {P : Type} (M S : Prop) (explains : P → Prop)
    (localize : M → ∃ p, explains p)
    (inspection : ∀ p, ¬ explains p) :
    ¬ M ∧ ((S ∨ M) → S) := by
  have no : ¬ M := by
    intro h
    obtain ⟨p, hp⟩ := localize h
    exact inspection p hp
  exact ⟨no, fun alternatives => alternatives.elim id (fun h => False.elim (no h))⟩

theorem millWithoutLocalization :
    ∃ M S : Prop, ∃ E : Unit → Prop, (S ∨ M) ∧
      (∀ p, ¬ E p) ∧ M ∧ ¬ S :=
  ⟨True, False, fun _ => False, Or.inr trivial, fun _ => id, trivial, id⟩

-- LBN-013. On a chain of natural perceptual transitions, perception at the
-- endpoint requires perception at the beginning even if unnoticed there.
theorem perceptionBeforeAwakening (P A : Nat → Prop) (n : Nat)
    (awareness : ∀ t, A t → P t)
    (prior : ∀ t, t < n+1 → P (t+1) → P t)
    (awake : A (n+1)) (unaware : ¬ A 0) :
    P 0 ∧ ¬ A 0 := by
  have chain : ∀ k : Nat, (∀ t, t < k → P (t+1) → P t) → P k → P 0 := by
    intro k
    induction k with
    | zero => exact fun _ h => h
    | succ k ih =>
      intro step h
      exact ih (fun t lt => step t (Nat.lt_trans lt (Nat.lt_succ_self k)))
        (step k (Nat.lt_succ_self k) h)
  exact ⟨chain (n+1) prior (awareness _ awake), unaware⟩

-- LBN-014. A terminal reason is distinguished from individual links in the
-- series. Necessity requires a separate condition.
theorem beyondTheSeries {A : Type} (G C N : A → Prop) (R : A → A → Prop)
    (ground : ∃ x, G x) (contingent : ∀ x, C x → ∃ y, R y x)
    (terminal : ∀ x, G x → ¬ ∃ y, R y x) :
    ∃ x, G x ∧ ¬ C x ∧ ((¬ N x → ∃ y, R y x) → N x) := by
  obtain ⟨x, g⟩ := ground
  exact ⟨x, g, fun c => terminal x g (contingent x c),
    fun contrast => Classical.byContradiction (fun h => terminal x g (contrast h))⟩

-- LBN-015. Relative configuration, absolute placement and contrastive reasons.
theorem reversalOfSpace {W C K : Type} (pos : W → C) (reason : K → W → Prop)
    (x y : W) (same : pos x = pos y)
    (invariant : ∀ k, pos x = pos y → (reason k x ↔ reason k y))
    (contrast : x ≠ y → ∃ k, reason k x ∧ ¬ reason k y) :
    x = y := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨k, h, no⟩ := contrast ne
  exact no ((invariant k same).mp h)

-- LBN-016. Excluding prime matter does not by itself identify Li with God.
theorem liAndMatter {A : Type} (S : A → Prop) (l m : A) :
    ((S l ∧ ¬ S m) → l ≠ m) ∧
    (∃ T : Nat → Prop, T 0 ∧ T 1 ∧ ¬ T 2 ∧ (0 : Nat) ≠ 1) := by
  constructor
  · rintro ⟨hl, hm⟩ eq
    exact hm (eq ▸ hl)
  · exact ⟨fun n => n < 2, by decide, by decide, by decide, by decide⟩

-- A3v, items 5, 7 and steps 14–18. The original print at step
-- 16 reads per 6. Item 7 states the rule about all moving parts.
theorem movingWhole {A : Type} (body moving part : A → Prop)
    (moves : A → A → Prop) (c : A)
    (members : ∀ x, part x → moving x)
    (together : (∀ x, part x → moving x) → moving c)
    (other : ∀ y, moving y → ∃ x, moves x y ∧ x ≠ y) :
    moving c ∧ (∃ x, moves x c ∧ x ≠ c) ∧
      ((∀ x, moves x c → body x → x = c ∨ part x) →
       (∀ x, moves x c → ¬ part x) → ∃ x, moves x c ∧ ¬ body x) := by
  have whole := together members
  have cause := other c whole
  refine ⟨whole, cause, ?_⟩
  intro coverage outside
  obtain ⟨x,h,ne⟩ := cause
  exact ⟨x,h, fun b => (coverage x h b).elim ne (outside x h)⟩

-- LBN-018 · Meditationes, Janet I, pp. 621–622.
theorem discriminatingMarks {X K : Type} (has : K → X → Prop) (say : K → Prop)
    (x : X) (recognize : X → Prop) (known : recognize x)
    (discern : ∀ y, y ≠ x → ∃ k, has k x ∧ ¬ has k y)
    (gap : ∃ y, y ≠ x ∧ ∀ k, say k → has k x → has k y) :
    recognize x ∧ (∃ k, has k x ∧ ¬ say k) ∧
    ¬ (∀ y, y ≠ x → ∃ k, say k ∧ has k x ∧ ¬ has k y) := by
  obtain ⟨y, ne, indist⟩ := gap
  obtain ⟨k, present, separates⟩ := discern y ne
  refine ⟨known, ⟨k, present, fun h => separates (indist k h present)⟩, ?_⟩
  intro h
  obtain ⟨i, hi, hx, hy⟩ := h y ne
  exact hy (indist i hi hx)

-- LBN-019. Monadologie §§1–3. The aggregate premise already specifies
-- simples. Existence of a composite alone does not imply atomicity.
theorem constituent {A : Type} (composite simple extended : A → Prop)
    (part : A → A → Prop) (existsC : ∃ x, composite x)
    (aggregate : ∀ x, composite x → ∃ y, simple y ∧ part y x)
    (indiv : ∀ y, simple y → ¬ ∃ z, part z y)
    (division : ∀ y, extended y → ∃ z, part z y) :
    ∃ x y, composite x ∧ part y x ∧ simple y ∧ ¬ extended y := by
  obtain ⟨x, hx⟩ := existsC
  obtain ⟨y, hy, h⟩ := aggregate x hx
  exact ⟨x, y, hx, h, hy, fun e => indiv y hy (division y e)⟩

-- LBN-020. §§7, 10–11. Restrict the domain to creatures. An origin
-- is a principle of the change. Its being internal is relative to a simple.
theorem sourceOfChange {A K : Type} (S C : A → Prop)
    (origin inside : K → A → Prop)
    (changes : ∀ x, S x → C x)
    (sources : ∀ x, C x → ∃ k, origin k x)
    (closed : ∀ x k, S x → ¬ inside k x → ¬ origin k x) :
    ∀ x, S x → C x ∧ ∃ k, origin k x ∧ inside k x := by
  intro x s
  obtain ⟨k,cause⟩ := sources x (changes x s)
  exact ⟨changes x s,k,cause,
    Classical.byContradiction fun outside => closed x k s outside cause⟩

-- LBN-021. §§1–3, 7, 10–11. Retain the composite, its particular
-- simple constituent, and the source of that constituent's change.
theorem createdSimple {A K : Type} (B S X C : A → Prop) (P : A → A → Prop)
    (origin inside : K → A → Prop)
    (b : ∃ x, B x) (g : ∀ x, B x → ∃ y, S y ∧ P y x)
    (i : ∀ y, S y → ¬ ∃ z, P z y) (d : ∀ y, X y → ∃ z, P z y)
    (c : ∀ x, S x → C x) (f : ∀ x, C x → ∃ k, origin k x)
    (e : ∀ x k, S x → ¬ inside k x → ¬ origin k x) :
    ∃ x y, B x ∧ P y x ∧ S y ∧ ¬ X y ∧ C y ∧ ∃ k, origin k y ∧ inside k y := by
  obtain ⟨x, y, bx, part, s, no⟩ := constituent B S X P b g i d
  exact ⟨x,y,bx,part,s,no,sourceOfChange S C origin inside c f e y s⟩

-- LBN-022. §§32, 36–38. A relation giving a predecessor to each
-- member can have no terminal member at all. No inference to God here.
theorem localReasons :
    ∃ R : Nat → Nat → Prop, (∀ x, ∃ y, R y x) ∧
      (∀ y x, R y x → x < y) ∧ ¬ (∃ z, ¬ ∃ y, R y z) := by
  have prev := earlierCopies.1
  refine ⟨fun y x => x < y, ?_, fun _ _ h => h, ?_⟩
  · intro x
    obtain ⟨k,_,h⟩ := prev x
    exact ⟨k,h⟩
  · rintro ⟨z,h⟩
    obtain ⟨k,_,hk⟩ := prev z
    exact h ⟨k,hk⟩

-- LBN-023. §§36–38. A separate premise posits a final ground of the
-- series. Its existence is not supplied by the pointwise principle.
theorem seriesAndNecessity {A : Type} (G C N : A → Prop) (R : A → A → Prop)
    (series : ∃ x, G x) (psr : ∀ x, C x → ∃ y, R y x)
    (finality : ∀ x, G x → ¬ ∃ y, R y x) :
    ¬ (∀ x, C x) ∧ ((∀ x, ¬ N x → C x) → ∃ x, G x ∧ ¬ C x ∧ N x) := by
  obtain ⟨x, g, nc, necessary⟩ := beyondTheSeries G C N R series psr finality
  exact ⟨fun all => nc (all x), fun division =>
    ⟨x, g, nc, necessary (fun h => psr x (division x h))⟩⟩

end Roundtrip.Leibniz
