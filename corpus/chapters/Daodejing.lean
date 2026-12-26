/-! 《道德經》王弼本 · 一至八十一章
See catalog/texts/Daodejing.md for sources, scope and back-translations. -/
namespace Roundtrip.Daodejing

-- DDJ-001 · 一章 · 可道之道与常道
theorem constantEscapesFixing (X : Type) (S C : X → Prop)
    (limit : ∀ x, (S x) → ¬ (C x)) :
    ∀ x, (C x) → ¬ (S x) := by
  exact fun x hc hs => limit x hs hc

-- DDJ-002 · 二章 · 长短在同一次比较中成立
theorem comparativePair (X : Type) (L S : X → X → Prop)
    (paired : ∀ x y, (L x y) ↔ (S y x)) :
    ∀ x, (∃ y, (S y x)) ↔ ∃ y, (L x y) := by
  intro x
  constructor
  · rintro ⟨y, h⟩
    exact ⟨y, (paired x y).mpr h⟩
  · rintro ⟨y, h⟩
    exact ⟨y, (paired x y).mp h⟩

-- DDJ-003 · 三章 · 尚贤、贵货各自牵动的行为
theorem removeTwoOccasions (P : Type) (H V : Prop) (C T : P → Prop)
    (rank : ¬ H → ∀ p, ¬ (C p))
    (goods : ¬ V → ∀ p, ¬ (T p)) :
    ¬ H → ¬ V → ¬ ∃ p, (C p) ∨ (T p) := by
  rintro nh nv ⟨p, h⟩
  exact h.elim (rank nh p) (goods nv p)

-- DDJ-004 · 四章 · 「谁之子」与所从出的不确定性
theorem unknownParent :
    ∃ K : Bool → Bool → Prop, (∀ w, ∃ p, (K w p) ∧ ∀ q, (K w q) → q = p) ∧ ¬ (∃ p, ∀ w, (K w p)) := by
  refine ⟨fun w p => w = p, fun w => ⟨w, rfl, fun _ h => h.symm⟩, ?_⟩
  rintro ⟨p, h⟩
  exact Bool.false_ne_true ((h false).trans (h true).symm)

-- DDJ-005 · 五章 · 橐籥的每次鼓动
theorem bellowsBeyondEachStroke (F : Nat → Nat)
    (stroke : ∀ n, (F n) < (F (n + 1))) :
    (∀ n, ∃ m, n < m ∧ (F n) < (F m)) ∧ ¬ ∃ n, ∀ m, (F m) ≤ (F n) := by
  refine ⟨fun n => ⟨n+1, Nat.lt_succ_self n, stroke n⟩, ?_⟩
  rintro ⟨n, bound⟩
  exact (Nat.not_le_of_lt (stroke n)) (bound (n+1))

-- DDJ-006 · 六章 · 「玄牝之门」的指称
theorem gateOfTheMysterious (X : Type) (v m : X) (G : X → X) (R D : X → Prop)
    (lives : ¬ (D v))
    (same : v = m)
    (root : (R ((G m)))) :
    ¬ (D m) ∧ (R ((G v))) := by
  subst m
  exact ⟨lives, root⟩

-- DDJ-007 · 七章 · 后身、外身与成其私
theorem selfAsBeneficiary (U H E F L B : Prop)
    (acts : U → H ∧ E)
    (last : H → F)
    (outside : E → L)
    (benefit : F ∧ L → B) :
    U → B := by
  intro h
  obtain ⟨hh, he⟩ := acts h
  exact benefit ⟨last hh, outside he⟩

-- DDJ-008 · 八章 · 水近道的根据与不争的作用
theorem waterWithoutRivalry (X : Type) (B C : X → Prop) (L N F : Prop)
    (water : ∀ x, (B x) ∧ ¬ (C x))
    (low : L)
    (near : (∀ x, (B x)) → (¬ ∃ x, (C x)) → L → N)
    (blame : (¬ ∃ x, (C x)) → ¬ F) :
    N ∧ ¬ F := by
  have quiet : ¬ ∃ x, C x := fun ⟨x, h⟩ => (water x).2 h
  exact ⟨near (fun x => (water x).1) quiet low, blame quiet⟩

-- DDJ-009 · 九章 · 满堂金玉与能守之人
theorem noneCanKeepAFullHall (P W : Type) (K : P → W → Prop) :
    (∀ p, ¬ ∃ w, (K p w)) ↔ ¬ (∃ w p, (K p w)) := by
  constructor
  · rintro none ⟨w, p, h⟩
    exact none p ⟨w, h⟩
  · rintro none p ⟨w, h⟩
    exact none ⟨w, p, h⟩

-- DDJ-010 · 十章 · 玄德中的生、为、长
theorem nurtureWithoutRule (X : Type) (B O A R N M : X → Prop)
    (virtue : ∃ x, ((B x) ∧ ¬ (O x)) ∧ ((A x) ∧ ¬ (R x)) ∧ ((N x) ∧ ¬ (M x))) :
    ¬ (∀ x, (B x) → (O x)) ∧ ¬ (∀ x, (N x) → (M x)) := by
  obtain ⟨x, ⟨b, no⟩, _, n, nm⟩ := virtue
  exact ⟨fun h => no (h x b), fun h => nm (h x n)⟩

-- DDJ-011 · 十一章 · 把器腹填实之后
theorem blockedOpening (X : Type) (M E U : X → Prop)
    (need : ∀ x, (U x) → (E x))
    (filled : ∃ x, (M x) ∧ ¬ (E x)) :
    (∃ x, (M x) ∧ ¬ (U x)) ∧ ¬ (∀ x, (M x) → (U x)) := by
  obtain ⟨x, m, ne⟩ := filled
  have nu : ¬ U x := fun u => ne (need x u)
  exact ⟨⟨x, m, nu⟩, fun h => nu (h x m)⟩

-- DDJ-012 · 十二章 · 「为目」与感官失用
theorem bellyAndEyes (X : Type) (E B H A : X → Prop)
    (harm : ∀ x, (E x) → (H x))
    (standard : ∀ x, (A x) → ¬ (H x))
    (choice : ∃ x, (A x) ∧ ((E x) ∨ (B x))) :
    (∃ x, (A x) ∧ (B x)) ∧ ¬ (∃ x, (A x) ∧ (E x)) := by
  have avoid : ∀ x, A x → ¬ E x := fun x a e => standard x a (harm x e)
  obtain ⟨x, a, h⟩ := choice
  exact ⟨⟨x, a, h.resolve_left (avoid x a)⟩, fun ⟨y, b, e⟩ => avoid y b e⟩

-- DDJ-013 · 十三章 · 得宠与失宠时的惊惧
theorem favourAcrossChanges (E : Type) (G L S : E → Prop)
    (gain : ∀ e, (G e) → (S e))
    (loss : ∀ e, (L e) → (S e))
    (event : ∃ e, (L e) ∧ ¬ (G e)) :
    (∀ e, (G e) ∨ (L e) → (S e)) ∧ ¬ (∀ e, (S e) → (G e)) := by
  obtain ⟨e, l, ng⟩ := event
  exact ⟨fun i h => h.elim (gain i) (loss i), fun h => ng (h e (loss e l))⟩

-- DDJ-014 · 十四章 · 视、听、搏之「之」
theorem oneObjectThreeApproaches (X : Type) (v h t : X) (S A G : X → Prop)
    (first : v = h)
    (second : h = t)
    (sight : ¬ (S v))
    (sound : ¬ (A h))
    (grasp : ¬ (G t)) :
    ∃ x, ¬ (S x) ∧ ¬ (A x) ∧ ¬ (G x) := by
  subst h
  subst t
  exact ⟨v, sight, sound, grasp⟩

-- DDJ-015 · 十五章 · 「徐清」容许的时间间隔
theorem gradualClearing (k : Nat)
    (later : 0 < k) :
    ∃ C : Nat → Prop, (∀ n, n < k → ¬ (C n)) ∧ (∀ n, k ≤ n → (C n)) ∧ ¬ (C (0)) ∧ ∃ n, (C n) := by
  refine ⟨fun n => k ≤ n, ?_, ?_, Nat.not_le_of_lt later, k, Nat.le_refl k⟩
  · exact fun _ h => Nat.not_le_of_lt h
  · exact fun _ h => h

-- DDJ-016 · 十六章 · 从知常经容、公、全至久
theorem knowingConstancy (K R F W H D L : Prop)
    (includeAll : K → R)
    (impartial : R → F)
    (whole : F → W)
    (heaven : W → H)
    (way : H → D)
    (lasts : D → L) :
    K → F ∧ L := by
  intro h
  have fair := impartial (includeAll h)
  exact ⟨fair, lasts (way (heaven (whole fair)))⟩

-- DDJ-017 · 十七章 · 百姓所说的「我自然」
theorem reportsOfThePeople :
    ∃ (S K : Bool → Prop) (A : Prop), (∀ p, (K p) ∧ (S p)) ∧ A ∧ ¬ ((∀ p, (S p)) → ¬ A) := by
  refine ⟨fun _ => True, fun _ => True, True, fun _ => ⟨trivial, trivial⟩, trivial, ?_⟩
  exact fun h => h (fun _ => trivial) trivial

-- DDJ-018 · 十八章 · 六亲不和时孝慈之名显出
theorem whenFilialCareStandsOut :
    ∃ D C M : Bool → Prop, (∀ i, (C i)) ∧ (∀ i, (M i) ↔ (D i)) ∧ (∃ i, (D i) ∧ (M i)) ∧ ∃ j, ¬ (D j) ∧ (C j) ∧ ¬ (M j) := by
  exact ⟨fun i => i = true, fun _ => True, fun i => i = true, fun _ => trivial,
    fun _ => Iff.rfl, ⟨true, rfl, rfl⟩, false, Bool.false_ne_true, trivial, Bool.false_ne_true⟩

-- DDJ-019 · 十九章 · 三条「绝弃」的归属
theorem whereTheThreeBelong :
    ∃ T P F : Bool → Prop, (∀ i, (T i)) ∧ (∀ i, (F i) ↔ (T i) ∧ (P i)) ∧ (∃ i, (F i)) ∧ ¬ (∀ i, (T i) → (F i)) := by
  refine ⟨fun _ => True, fun i => i = true, fun i => True ∧ i = true, fun _ => trivial,
    fun _ => Iff.rfl, ⟨true, trivial, rfl⟩, ?_⟩
  exact fun h => Bool.false_ne_true (h false trivial).2

-- DDJ-020 · 二十章 · 「众人皆」所及的范围
theorem voiceApartFromTheCrowd :
    ∃ (s : Bool) (P A L : Bool → Prop), (∃ x, (P x)) ∧ (∀ x, (P x) → (A x)) ∧ ¬ (P s) ∧ (L s) ∧ ¬ (A s) ∧ ¬ (∀ x, (A x)) := by
  refine ⟨false, fun x => x = true, fun x => x = true, fun x => x = false, ⟨true, rfl⟩,
    fun _ h => h, Bool.false_ne_true, rfl, Bool.false_ne_true, ?_⟩
  exact fun h => Bool.false_ne_true (h false)

-- DDJ-021 · 二十一章 · 两次「其中有」的量词
theorem imageAndThingWithin :
    ∃ I T : Bool → Prop, (∃ x, (I x)) ∧ (∃ y, (T y)) ∧ ¬ (∃ z, (I z) ∧ (T z)) := by
  refine ⟨fun x => x = true, fun y => y = false, ⟨true, rfl⟩, ⟨false, rfl⟩, ?_⟩
  rintro ⟨z, h, g⟩
  exact Bool.false_ne_true (g.symm.trans h)

-- DDJ-022 · 二十二章 · 不自见与不自伐
theorem noDisplayNoBoasting (P : Type) (S M B G : P → Prop)
    (light : ∀ p, ¬ (S p) → (M p))
    (merit : ∀ p, ¬ (B p) → (G p)) :
    ∀ p, ¬ (S p) ∧ ¬ (B p) → (M p) ∧ (G p) := by
  exact fun p h => ⟨light p h.1, merit p h.2⟩

-- DDJ-023 · 二十三章 · 从风雨之不久推及人事
theorem stormAndHumanLimit (X : Type) (V N H : X → Prop)
    (storm : ∀ x, (V x) → ¬ (N x))
    (order : ∀ x, (V x) → (H x) → (N x)) :
    ¬ ∃ x, (V x) ∧ (H x) := by
  rintro ⟨x, v, h⟩
  exact storm x v (order x v h)

-- DDJ-024 · 二十四章 · 自见、自伐两组论断的合读
theorem displayAndMeritAcrossChapters (P : Type) (S M B G : P → Prop)
    (light : ∀ p, ¬ (S p) → (M p))
    (merit : ∀ p, ¬ (B p) → (G p))
    (displayed : ∀ p, (S p) → ¬ (M p))
    (boast : ∀ p, (B p) → ¬ (G p)) :
    ∀ p, (¬ (S p) ∧ ¬ (B p)) ↔ ((M p) ∧ (G p)) := by
  intro p
  refine ⟨noDisplayNoBoasting P S M B G light merit p, ?_⟩
  exact fun h => ⟨fun s => displayed p s h.1, fun b => boast p b h.2⟩

-- DDJ-025 · 二十五章 · 「字之曰道」能否定其形
theorem callingItDao (X : Type) (S C Z : X → Prop) (d : X)
    (limit : ∀ x, (S x) → ¬ (C x))
    (constantWay : (C d))
    (style : (Z d)) :
    (∃ x, (Z x) ∧ ¬ (S x)) ∧ ¬ (∀ x, (Z x) → (S x)) := by
  have nf := constantEscapesFixing X S C limit d constantWay
  exact ⟨⟨d, style, nf⟩, fun h => nf (h d style)⟩

-- DDJ-026 · 二十六章 · 万乘之主的根本与君位
theorem rulerAndFoundation (L A B R : Prop)
    (frivolous : L → B)
    (restless : A → R) :
    ¬ (B ∨ R) → ¬ L ∧ ¬ A := by
  exact fun safe => ⟨fun l => safe (.inl (frivolous l)), fun a => safe (.inr (restless a))⟩

-- DDJ-027 · 二十七章 · 善救人与第三章的治理措施
theorem noOneCastAside (P : Type) (H V D : Prop) (C T L A : P → Prop)
    (rank : ¬ H → ∀ p, ¬ (C p))
    (goods : ¬ V → ∀ p, ¬ (T p))
    (desire : ¬ D → ∀ p, ¬ (L p))
    (care : (¬ ∃ p, (C p) ∨ (T p)) → (∀ p, ¬ (L p)) → ¬ ∃ p, (A p)) :
    ¬ H → ¬ V → ¬ D → ¬ ∃ p, (A p) := by
  intro nh nv nd
  exact care (removeTwoOccasions P H V C T rank goods nh nv) (desire nd)

-- DDJ-028 · 二十八章 · 为天下谿与为天下谷
theorem streamAndValley (M F S D I H L V B U : Prop)
    (stream : M ∧ F → S)
    (infant : S → D ∧ I)
    (valley : H ∧ L → V)
    (uncarved : V → B ∧ U) :
    (M ∧ F → D ∧ I) ∧ (H ∧ L → B ∧ U) := by
  exact ⟨fun h => infant (stream h), fun h => uncarved (valley h)⟩

-- DDJ-029 · 二十九章 · 为之与执之各失其所求
theorem forcingAndHolding (X : Type) (F G B L A : X → Prop)
    (force : ∀ x, (F x) → (B x))
    (grasp : ∀ x, (G x) → (L x))
    (aim : ∀ x, (A x) → ¬ (B x) ∧ ¬ (L x)) :
    ¬ ∃ x, (A x) ∧ ((F x) ∨ (G x)) := by
  rintro ⟨x, a, h⟩
  obtain ⟨nb, nl⟩ := aim x a
  exact h.elim (fun f => nb (force x f)) (fun g => nl (grasp x g))

-- DDJ-030 · 三十章 · 以兵取强的持久性
theorem forceAsStorm (X : Type) (V N H B : X → Prop)
    (storm : ∀ x, (V x) → ¬ (N x))
    (order : ∀ x, (V x) → (H x) → (N x))
    (arms : ∀ x, (B x) → (V x)) :
    ∀ x, (B x) → ¬ (H x) := by
  intro x b h
  exact stormAndHumanLimit X V N H storm order ⟨x, arms x b, h⟩

-- DDJ-031 · 三十一章 · 以战胜为美与得志于天下
theorem gloryAfterVictory (P : Type) (G J A : P → Prop)
    (praise : ∀ p, (G p) → (J p))
    (limit : ∀ p, (J p) → ¬ (A p)) :
    (∀ p, (A p) → ¬ (G p)) ∧ ¬ (∃ p, (G p) ∧ (A p)) := by
  have conflict : ∀ p, G p → ¬ A p := fun p g => limit p (praise p g)
  exact ⟨fun p a g => conflict p g a, fun ⟨p, g, a⟩ => conflict p g a⟩

-- DDJ-032 · 三十二章 · 名分既立之后的知止
theorem knowingWhereToStop :
    ∃ N O K D : Bool → Prop, (∀ i, (N i) → (O i)) ∧ (∀ i, (K i) → ¬ (D i)) ∧ (∃ i, (N i) ∧ (K i)) ∧ ∃ j, (N j) ∧ (O j) ∧ ¬ (K j) ∧ (D j) := by
  refine ⟨fun _ => True, fun _ => True, fun i => i = true, fun i => i = false,
    fun _ _ => trivial, ?_, ⟨true, trivial, rfl⟩, false, trivial, trivial, Bool.false_ne_true, rfl⟩
  exact fun _ h g => Bool.false_ne_true (g.symm.trans h)

-- DDJ-033 · 三十三章 · 知人和自知的对象
theorem knowingOthersAndOneself :
    ∃ (K : Bool → Bool → Prop) (W M : Bool → Prop), (∀ x y, x ≠ y → (K x y) → (W x)) ∧ (∀ x, (K x x) → (M x)) ∧ ∃ x y, x ≠ y ∧ (K x y) ∧ (W x) ∧ ¬ (K x x) ∧ ¬ (M x) := by
  refine ⟨fun _ y => y = true, fun _ => True, fun x => x = true,
    fun _ _ _ _ => trivial, fun _ h => h, false, true, Bool.false_ne_true, rfl, trivial, ?_, ?_⟩
  · exact Bool.false_ne_true
  · exact Bool.false_ne_true

-- DDJ-034 · 三十四章 · 小与大的两种命名根据
theorem twoWarrantsForNaming (X : Type) (N R M : X → Prop) (D S G : Prop)
    (things : ∀ x, (N x) ∧ (R x) ∧ ¬ (M x))
    (free : ¬ D)
    (small : (∀ x, (N x)) → (∀ x, ¬ (M x)) → ¬ D → S)
    (great : (∀ x, (R x)) → (∀ x, ¬ (M x)) → G) :
    S ∧ G := by
  have noMaster : ∀ x, ¬ M x := fun x => (things x).2.2
  exact ⟨small (fun x => (things x).1) noMaster free,
    great (fun x => (things x).2.1) noMaster⟩

-- DDJ-035 · 三十五章 · 视听不足与用之不尽
theorem unexhaustedInUse (X : Type) (d : X) (S H U : X → Prop)
    (sight : ¬ (S d))
    (hearing : ¬ (H d))
    (use : (U d)) :
    ¬ (∀ x, (U x) → (S x) ∨ (H x)) := by
  exact fun h => (h d use).elim sight hearing

-- DDJ-036 · 三十六章 · 「必固张之」的时间方向
theorem expansionMustPrecede (W E : Nat → Prop)
    (prior : ∀ n, (W n) → ∃ m, m < n ∧ (E m)) :
    ¬ (W (0)) ∧ ∀ n, (∀ m, m < n → ¬ (E m)) → ¬ (W n) := by
  constructor
  · intro h
    obtain ⟨m, hm, _⟩ := prior 0 h
    exact Nat.not_lt_zero m hm
  · intro n none h
    obtain ⟨m, hm, e⟩ := prior n h
    exact none m hm e

-- DDJ-037 · 三十七章 · 自化之后欲作的分支
theorem desireAfterTransformation (K T D R Q S A : Prop)
    (transform : K → T)
    (answer : T ∧ D → R)
    (plain : R → Q)
    (still : Q → S)
    (settle : S → A) :
    K → T ∧ (D → R ∧ A) := by
  intro k
  have t := transform k
  refine ⟨t, ?_⟩
  intro d
  have r := answer ⟨t, d⟩
  exact ⟨r, settle (still (plain r))⟩

-- DDJ-038 · 三十八章 · 「不德」的动词位置
theorem virtueNotClaimed (P : Type) (H T V : P → Prop)
    (witness : ∃ p, (H p))
    (openHand : ∀ p, (H p) → ¬ (T p))
    (has : ∀ p, (H p) → ¬ (T p) → (V p)) :
    (∃ p, (V p) ∧ ¬ (T p)) ∧ ¬ (∀ p, (T p) ↔ (V p)) := by
  obtain ⟨p, h⟩ := witness
  have nt := openHand p h
  have v := has p h nt
  exact ⟨⟨p, v, nt⟩, fun eqv => nt ((eqv p).mpr v)⟩

-- DDJ-039 · 三十九章 · 「将恐裂」中的可能性
theorem riskOfRupture :
    ∃ C R : Bool → Prop, (∀ w, ¬ (C w)) ∧ (∃ w, (R w)) ∧ (∃ w, ¬ (R w)) ∧ ¬ (∀ w, ¬ (C w) → (R w)) := by
  refine ⟨fun _ => False, fun w => w = true, fun _ h => h, ⟨true, rfl⟩,
    ⟨false, Bool.false_ne_true⟩, ?_⟩
  exact fun h => Bool.false_ne_true (h false (fun a => a))

-- DDJ-040 · 四十章 · 有在万物与无之间的位置
theorem generationThroughBeing (X : Type) (T : X → Prop) (b n : X) (G : X → X → Prop)
    (things : ∀ x, (T x) → (G x b))
    (origin : (G b n)) :
    (∀ x, (T x) → ∃ y, (G x y) ∧ (G y n)) ∧ (∃ R : Nat → Nat → Prop, (R (2) (1)) ∧ (R (1) (0)) ∧ ¬ (R (2) (0))) := by
  refine ⟨fun x h => ⟨b, things x h, origin⟩, ?_⟩
  refine ⟨fun x y => (x = 2 ∧ y = 1) ∨ (x = 1 ∧ y = 0), Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, ?_⟩
  rintro (⟨_, h⟩ | ⟨h, _⟩) <;> cases h

-- DDJ-041. 下士之笑与为道的条件
theorem laughterIsNoCriterion :
    ∃ D L : Bool → Prop, (∀ x, ¬ L x → ¬ D x) ∧ (∃ x, D x) ∧ ∃ x, L x ∧ ¬ D x := by
  refine ⟨fun x => x = true, fun _ => True, ?_, ⟨true, rfl⟩, false, trivial, Bool.false_ne_true⟩
  exact fun _ h _ => h trivial

-- DDJ-042. 万物共有的生成环节
theorem sharedGenerativeStages :
    ∀ (X : Type) (G : X → X → Prop) (W : X → Prop) (d a b c : X), G d a → G a b → G b c
    → (∀ x, W x → G c x) → ∃ i j k, ∀ x, W x → G d i ∧ G i j ∧ G j k ∧ G k x := by
  intro X G W d a b c first second third many
  exact ⟨a, b, c, fun x hx => ⟨first, second, third, many x hx⟩⟩

-- DDJ-043. 入无间给出的依据
theorem entryWithoutGap :
    ∀ (X : Type) (I G : X → Prop) (B : Prop), (∃ x, I x ∧ ¬ G x) → ((∃ x, I x ∧ ¬ G x)
    → B) → ¬ (∀ x, I x → G x) ∧ B := by
  intro X I G B exampleOfEntry analogy
  refine ⟨?_, analogy exampleOfEntry⟩
  obtain ⟨x, hi, hn⟩ := exampleOfEntry
  exact fun h => hn (h x hi)

-- DDJ-044. 从多藏到厚亡
theorem costOfHoarding :
    ∀ (X : Type) (H S A L : X → Prop), (∀ x, H x → S x) → (∀ x, H x ∧ S x → A x) → (∀
    x, A x → L x) → ∀ x, H x → L x := by
  intro X H S A L retain attack loss x hx
  exact loss x (attack x ⟨hx, retain x hx⟩)

-- DDJ-045. 若缺而用不弊
theorem apparentLackDoesNotDisable :
    ∀ (X : Type) (A B : X → Prop) (a : X), A a → ¬ B a → ¬ (∀ x, A x → B x) := by
  intro X A B a ha hb rule
  exact hb (rule a ha)

-- DDJ-046. 两种马事所能反推的条件
theorem horsesAtHomeAndFront :
    ∀ (X : Type) (D F W : X → Prop), (∀ x, D x → F x) → (∀ x, ¬ D x → W x) → ∀ x, (¬ F
    x → W x) ∧ (¬ W x → F x) := by
  intro X D F W farm war x
  constructor
  · exact fun nf => war x (fun hd => nf (farm x hd))
  · intro nw
    exact farm x (Classical.byContradiction fun nd => nw (war x nd))

-- DDJ-047. 出行之远与所得之少
theorem fartherAndLess :
    ∀ (X : Type) (F K : X → X → Prop), (∀ a b, F a b → K a b) → (∀ a b, K a b → ¬ K b
    a) → ∀ a b, F a b → K a b ∧ a ≠ b ∧ ¬ K b a := by
  intro X F K farther asym a b hf
  have hk := farther a b hf
  refine ⟨hk, ?_, asym a b hk⟩
  intro h
  subst b
  exact asym a a hk hk

-- DDJ-048. 反复减损何时能到无为
theorem diminishToRest :
    ∀ (r : Nat → Nat) (W D : Nat → Prop), (∀ n, ¬ W n → (r (n + 1)) < r n) → (∀ n, W n
    → D n) → ∃ n, W n ∧ D n := by
  intro r W D less done
  apply Classical.byContradiction
  intro never
  have fall (n : Nat) : r (n+1) < r n := less n (fun w => never ⟨n, w, done n w⟩)
  have bound (n : Nat) : r n + n ≤ r 0 := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      have h := fall n
      omega
  have h := bound (r 0 + 1)
  omega

-- DDJ-049. 两句「吾善之」的对象
theorem kindAcrossBothCases :
    ∀ (X : Type) (G K : X → Prop), (∀ x, G x → K x) → (∀ x, ¬ G x → K x) → ∀ x, K x := by
  intro X G K good other x
  exact (Classical.em (G x)).elim (good x) (other x)

-- DDJ-050. 无死地与无所容刃
theorem noFootholdForHarm :
    ∀ (X : Type) (D B : X → Prop), (∀ x, B x → D x) → ¬ (∃ x, D x) → ¬ (∃ x, B x) := by
  intro X D B foothold none
  rintro ⟨x, hx⟩
  exact none ⟨x, foothold x hx⟩

-- DDJ-051. 同一物的生、畜、形、成
theorem stagesOfFormation :
    ∀ (X : Type) (b n f c : X → Nat), (∀ x, b x < n x) → (∀ x, n x < f x) → (∀ x, f x <
    c x) → ∀ x, (∃ i j, b x < i ∧ i < j ∧ j < c x) ∧ (b x) + 3 ≤ c x := by
  intro X b n f c born fed formed x
  have a := born x
  have d := fed x
  have e := formed x
  exact ⟨⟨n x, f x, a, d, e⟩, by omega⟩

-- DDJ-052. 从得母到复守其母
theorem returnToTheRoot :
    (∀ G K R S : Prop, (G → K) → (K ∧ R → S) → G ∧ R → S) ∧ (∃ G K R S : Prop, (G → K)
    ∧ (K ∧ R → S) ∧ G ∧ K ∧ ¬ R ∧ ¬ S) := by
  constructor
  · exact fun _ _ _ _ grasp guard h => guard ⟨grasp h.1, h.2⟩
  · exact ⟨True, True, False, False, id, fun h => h.2, trivial, trivial, id, id⟩

-- DDJ-053. 朝廷修洁与田仓的处境
theorem courtAndGranary :
    ∀ (X : Type) (C W E : X → Prop) (a : X), C a → W a → E a → ¬ (∀ x, C x → ¬ W x) ∧ ¬
    (∀ x, C x → ¬ E x) := by
  intro X C W E a hc hw he
  exact ⟨fun h => h a hc hw, fun h => h a hc he⟩

-- DDJ-054. 修之于身与修之于家
theorem cultivationAtItsOwnScale :
    ∃ P V : Bool → Prop, (∀ s, P s → V s) ∧ P false ∧ V false ∧ ¬ P true ∧ ¬ V true := by
  refine ⟨fun x => x = false, fun x => x = false, fun _ h => h, rfl, rfl, ?_, ?_⟩
  · exact fun h => Bool.false_ne_true h.symm
  · exact fun h => Bool.false_ne_true h.symm

-- DDJ-055. 赤子的握力
theorem infantGrip :
    ∀ (X : Type) (S F : X → Prop) (a : X), S a → F a → ¬ (∀ x, S x → ¬ F x) := by
  intro X S F a hs hf
  exact apparentLackDoesNotDisable X S (fun x => ¬ F x) a hs (fun hn => hn hf)

-- DDJ-056. 知者与言者的范围
theorem knowingAndSpeaking :
    (∀ (X : Type) (K S : X → Prop), (∀ x, K x → ¬ S x) ↔ (∀ x, S x → ¬ K x)) ∧ (∃ K S :
    Bool → Prop, (∀ x, K x → ¬ S x) ∧ (∀ x, S x → ¬ K x) ∧ (∃ x, K x) ∧ ∃ x, ¬ K x ∧ ¬
    S x) := by
  constructor
  · intro X K S
    exact ⟨fun h x hs hk => h x hk hs, fun h x hk hs => h x hs hk⟩
  · refine ⟨fun x => x = true, fun _ => False, ?_, ?_, ⟨true, rfl⟩, false, Bool.false_ne_true, id⟩
    · exact fun _ _ => id
    · exact fun _ h => h.elim

-- DDJ-057. 忌讳与贫困的变化方向
theorem prohibitionsAndPoverty :
    ∀ (X : Type) (p q : X → Nat) (a b : X), p a < p b → q a < q b → ¬ (∀ i j, p i < p j
    → q j < q i) := by
  intro X p q a b hp hq rule
  exact Nat.lt_asymm hq (rule a b hp)

-- DDJ-058. 相倚相伏与必然转化
theorem concealedTurn :
    ∃ (R : Bool → Bool → Prop) (N : Bool → Bool), R false true ∧ R true false ∧ (∀ x, N
    x = x) ∧ ∃ x y, R x y ∧ N x ≠ y := by
  exact ⟨fun x y => x ≠ y, id, Bool.false_ne_true,
    fun h => Bool.false_ne_true h.symm, fun _ => rfl, false, true, Bool.false_ne_true, Bool.false_ne_true⟩

-- DDJ-059. 可以有国与有国之母
theorem rootOfLastingRule :
    ∀ S E D K U C M L : Prop, (S → E) → (E → D) → (D → K) → (K → U) → (U → C) → (D → M)
    → (M → L) → S → C ∧ L := by
  intro S E D K U C M L early store master boundless rule root last thrift
  have accumulated := store (early thrift)
  exact ⟨rule (boundless (master accumulated)), last (root accumulated)⟩

-- DDJ-060. 鬼神与圣人各不伤人
theorem spiritsAndSage :
    ∀ (X : Type) (G S : X → Prop) (V : Prop), V → (∀ x, ¬ G x) → (∀ x, ¬ S x) → V ∧ ¬
    (∃ x, G x ∨ S x) := by
  intro X G S V spirit ghost sage
  refine ⟨spirit, ?_⟩
  rintro ⟨x, h⟩
  exact h.elim (ghost x) (sage x)

-- DDJ-061. 处下时两个「取」的方向
theorem twoRolesOfTaking :
    ∀ (X : Type) (L A R : X → X → Prop) (b s : X), (L b s → A s b) → (L s b → R b s) →
    s ≠ b → L b s ∧ L s b → ∃ x, x ≠ b ∧ A x b ∧ R b x := by
  intro X L A R b s joins accepts different both
  exact ⟨s, different, joins both.1, accepts both.2⟩

-- DDJ-062. 宝道与保全的不同根据
theorem shelterForBoth :
    ∀ (X : Type) (G T P A : X → Prop), (∀ x, G x → T x) → (∀ x, ¬ G x → P x) → (∀ x, T
    x → ¬ A x) → (∀ x, P x → ¬ A x) → ∀ x, ¬ A x := by
  intro X G T P A treasure shelter keepT keepP
  exact kindAcrossBothCases X G (fun x => ¬ A x)
    (fun x h => keepT x (treasure x h)) (fun x h => keepP x (shelter x h))

-- DDJ-063. 筹划一件难事的早期时机
theorem workAtTheBeginning :
    ∀ (X T : Type) (D : X → Prop) (O E P : X → T → Prop), (∀ x, D x → ∃ t, O x t ∧ E x
    t) → (∀ x t, D x → O x t → E x t → P x t) → ∀ x, D x → ∃ t, O x t ∧ E x t ∧ P x t := by
  intro X T D O E P outset plan x hard
  obtain ⟨t, ho, he⟩ := outset x hard
  exact ⟨t, ho, he, plan x t hard ho he⟩

-- DDJ-064. 从为者败之到无为故无败
theorem nonInterferenceAndFailure :
    (∃ W F : Prop, (W → F) ∧ ¬ W ∧ F) ∧ (∀ W C F : Prop, (¬ W → C) → (C → ¬ F) → ¬ W →
    ¬ F) := by
  constructor
  · exact ⟨False, True, fun _ => trivial, id, trivial⟩
  · exact fun _ _ _ cautious safe hw => safe (cautious hw)

-- DDJ-065. 智术与随之而生的规避
theorem evasionOfSchemes :
    ∀ (X Y : Type) (K : X → Prop) (R E : X → Y → Prop) (U : X → Prop), (∀ x, K x → ∃ y,
    R x y ∧ E x y) → (∀ x, U x → ∀ y, R x y → ¬ E x y) → ¬ (∃ x, K x ∧ U x) := by
  intro X Y K R E U evade block
  rintro ⟨x, hx, hu⟩
  obtain ⟨y, hy, he⟩ := evade x hx
  exact block x hu y hy he

-- DDJ-066. 言下与身后各有所属
theorem speechAndConduct :
    (∀ (X : Type) (U F L B : X → Prop), (∀ x, U x → L x) → (∀ x, F x → B x) → ∀ x, U x
    ∧ F x → L x ∧ B x) ∧ (∃ U F L B : Prop, (U → L) ∧ (F → B) ∧ U ∧ ¬ F ∧ L ∧ ¬ B) := by
  constructor
  · exact fun _ _ _ _ _ low back x h => ⟨low x h.1, back x h.2⟩
  · exact ⟨True, False, True, False, id, id, trivial, id, trivial, id⟩

-- DDJ-067. 能勇与取勇
theorem compassionAndCourage :
    ∀ C V A D : Prop, (C → V) → (¬ C ∧ A → D) → A ∧ ¬ D → C ∧ V := by
  intro C V A D courage peril h
  have hc : C := Classical.byContradiction (fun nc => h.2 (peril ⟨nc, h.1⟩))
  exact ⟨hc, courage hc⟩

-- DDJ-068. 为谁处下，得谁之力
theorem usingOthersStrength :
    ∀ (X : Type) (U L P : X → X → Prop), (∀ a b, U a b → ¬ L a b → ¬ P a b) → ∀ a b, U
    a b ∧ P a b → L a b := by
  intro X U L P refuse a b h
  exact Classical.byContradiction (fun hn => refuse a b h.1 hn h.2)

-- DDJ-069. 「几丧」的时态
theorem nearlyLosingTheTreasures :
    ∃ (L : Bool → Prop) (R : Bool → Bool → Prop) (F : Bool → Prop), (∀ x, L x → ∃ y, R
    x y ∧ F y) ∧ L false ∧ ¬ F false := by
  refine ⟨fun x => x = false, fun x y => x ≠ y, fun y => y = true, ?_, rfl, Bool.false_ne_true⟩
  intro x hx
  subst x
  exact ⟨true, Bool.false_ne_true, rfl⟩

-- DDJ-070. 易知易行之言与受阻的人
theorem easeAndObstruction :
    ∀ X : Type, ∃ O K A : Bool → X → Prop, (∀ x, O false x ∧ ¬ K false x ∧ ¬ A false x)
    ∧ (∀ x, ¬ O true x ∧ K true x ∧ A true x) := by
  intro X
  refine ⟨fun t _ => t = false, fun t _ => t = true, fun t _ => t = true, ?_, ?_⟩
  · exact fun _ => ⟨rfl, Bool.false_ne_true, Bool.false_ne_true⟩
  · exact fun _ => ⟨fun h => Bool.false_ne_true h.symm, rfl, rfl⟩

-- DDJ-071. 不知与自以为知
theorem recognitionOfIgnorance :
    ∀ (X : Type) (K C R B : X → Prop), (∀ x, B x ↔ ¬ K x ∧ C x) → (∀ x, R x → ¬ K x ∧ ¬
    C x) → ∀ x, R x → ¬ K x ∧ ¬ B x := by
  intro X K C R B illness honest x hr
  obtain ⟨hk, hc⟩ := honest x hr
  exact ⟨hk, fun hb => hc ((illness x).mp hb).2⟩

-- DDJ-072. 自爱与自贵的界线
theorem careWithoutSelfExaltation :
    ∀ (X : Type) (K D L V : X → Prop) (s : X), K s ∧ ¬ D s → L s ∧ ¬ V s → ¬ (∀ x, K x
    → D x) ∧ ¬ (∀ x, L x → V x) := by
  intro X K D L V s h j
  exact ⟨apparentLackDoesNotDisable X K D s h.1 h.2,
         apparentLackDoesNotDisable X L V s j.1 j.2⟩

-- DDJ-073. 勇所施的两种方向
theorem twoDirectionsOfCourage :
    ∀ (X : Type) (C A D L : X → Prop), (∀ x, C x ∧ A x → D x) → (∀ x, C x ∧ ¬ A x → L
    x) → (∀ x, D x → ¬ L x) → ∀ x, C x → (A x ↔ D x) ∧ (¬ A x ↔ L x) := by
  intro X C A D L dare refrain separate x hc
  constructor
  · exact ⟨fun ha => dare x ⟨hc, ha⟩, fun hd =>
      Classical.byContradiction fun ha => separate x hd (refrain x ⟨hc, ha⟩)⟩
  · exact ⟨fun ha => refrain x ⟨hc, ha⟩,
      fun hl ha => separate x (dare x ⟨hc, ha⟩) hl⟩

-- DDJ-074. 以死相惧的前提
theorem deathAsDeterrent :
    ∀ (X : Type) (F D : X → Prop), (∀ x, D x → F x) → ¬ (∃ x, F x) → ¬ (∃ x, D x) := by
  intro X F D necessary none
  exact noFootholdForHarm X F D necessary none

-- DDJ-075. 上食税多与民饥
theorem removingOneCause :
    ∃ T H O : Bool → Prop, (∀ x, H x ↔ T x ∨ O x) ∧ (∃ x, T x ∧ ¬ O x ∧ H x) ∧ ∃ y, ¬ T
    y ∧ O y ∧ H y := by
  refine ⟨fun x => x = false, fun x => x = false ∨ x = true, fun x => x = true,
    fun _ => Iff.rfl, ⟨false, rfl, Bool.false_ne_true, Or.inl rfl⟩, true, ?_, rfl, Or.inr rfl⟩
  exact fun h => Bool.false_ne_true h.symm

-- DDJ-076. 同一人的生时与死时
theorem oneBodyAcrossLifeAndDeath :
    ∀ (X T : Type) (S H : X → T → Prop) (p : X) (a b : T), S p a → H p b → (∀ t, S p t
    → ¬ H p t) → a ≠ b ∧ ¬ (∀ t u, S p t ↔ S p u) := by
  intro X T S H p a b soft hard separate
  constructor
  · intro eq
    subst b
    exact separate a soft hard
  · exact fun same => separate b ((same a b).mp soft) hard

-- DDJ-077. 损有余与补不足怎样改变差距
theorem reduceExcessFillLack :
    ∀ h l m d : Nat, 0 < d → l + d ≤ m → m + d ≤ h → (h - d - (l + d)) + 2 * d = h - l
    ∧ h - d - (l + d) < h - l := by
  intro h l m d positive lower upper
  omega

-- DDJ-078. 水在柔弱与攻坚中的位置
theorem waterAndBreakingHardness :
    ∀ (X : Type) (S B : X → X → Prop) (w : X), (∀ x, ¬ S x w) → (∀ x, ¬ B x w) → (∃ y,
    S w y) → (∃ y, S w y ∧ ¬ S y w ∧ ¬ B y w) ∧ ¬ (∀ a b, S a b → B b a) := by
  intro X S B w soft strong witness
  obtain ⟨y, hy⟩ := witness
  exact ⟨⟨y, hy, soft y, strong y⟩, fun h => strong y (h w y hy)⟩

-- DDJ-079. 和解之后的余怨
theorem whatSurvivesSettlement :
    ∀ (X Y : Type) (H : X → Prop) (R : X → Y → Prop) (G : X → Prop), (∀ x, H x → ∃ y, R
    x y) → (∀ x, G x → ∀ y, ¬ R x y) → ∀ x, H x → ¬ G x := by
  intro X Y H R G residue good x hx hg
  obtain ⟨y, hy⟩ := residue x hx
  exact good x hg y hy

-- DDJ-080. 舟舆之有与乘用之无
theorem boatsWithoutTravel :
    ∀ (X : Type) (H U : X → Prop), (∃ x, H x) → ¬ (∃ x, H x ∧ U x) → ¬ (∀ x, H x → U x) := by
  intro X H U stock none
  obtain ⟨x, hx⟩ := stock
  exact apparentLackDoesNotDisable X H U x hx (fun used => none ⟨x, hx, used⟩)

-- DDJ-081. 信言、善者与知者的三组复句
theorem threeExclusions :
    ∀ (X Y : Type) (T B : X → Prop) (G D K E : Y → Prop), (∀ x, T x → ¬ B x) → (∀ y, G
    y → ¬ D y) → (∀ y, K y → ¬ E y) → (∀ x, B x → ¬ T x) ∧ (∀ y, D y → ¬ G y) ∧ (∀ y, E
    y → ¬ K y) := by
  intro X Y T B G D K E plain good knowing
  exact ⟨(knowingAndSpeaking.1 X T B).mp plain,
         (knowingAndSpeaking.1 Y G D).mp good,
         (knowingAndSpeaking.1 Y K E).mp knowing⟩

end Roundtrip.Daodejing
