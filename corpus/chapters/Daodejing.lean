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

-- DDJ-004 · 四章 · 万物之宗与「象帝之先」
theorem uncertainOriginAndPriorHeaven (X : Type) (G H D : X → Prop) (P K : Prop)
    (earth : ∃ x, (D x) ∧ ¬ (G x))
    (heaven : ∃ x, (D x) ∧ ¬ (H x))
    (likeness : ¬ (∀ x, (D x) → (G x)) → ¬ (∀ x, (D x) → (H x)) → P)
    (unknown : ¬ K) :
    P ∧ ¬ K := by
  obtain ⟨x, dx, gx⟩ := earth
  obtain ⟨y, dy, hy⟩ := heaven
  exact ⟨likeness (fun h => gx (h x dx)) (fun h => hy (h y dy)), unknown⟩

-- DDJ-005 · 五章 · 橐籥如何应吹者之求
theorem respondingToThePlayer (T S : Type) (W G : T → S → Prop) (I : Prop)
    (shortfall : I → ∃ t s, (W t s) ∧ ¬ (G t s)) :
    (∀ t s, (W t s) → (G t s)) → ¬ I := by
  intro answers h
  obtain ⟨t, s, w, g⟩ := shortfall h
  exact g (answers t s w)

-- DDJ-006 · 六章 · 「玄牝之門」的指称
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

-- DDJ-010 · 十章 · 物的自生、自济与长足
theorem nurtureWithoutAppropriation (X : Type) (O F B J G P R M : X → Prop)
    (birth : ∀ x, (O x) → (B x))
    (nursing : ∀ x, (F x) → (J x))
    (possession : ∀ x, (B x) → ¬ (P x))
    (reliance : ∀ x, (J x) → ¬ (R x))
    (rule : ∀ x, (G x) → ¬ (M x)) :
    ∀ x, (O x) ∧ (F x) ∧ (G x) → ((B x) ∧ ¬ (P x)) ∧ ((J x) ∧ ¬ (R x)) ∧ ((G x) ∧ ¬ (M x)) := by
  rintro x ⟨o, f, g⟩
  have b := birth x o
  have j := nursing x f
  exact ⟨⟨b, possession x b⟩, ⟨j, reliance x j⟩, g, rule x g⟩

-- DDJ-011 · 十一章 · 成器与器之所用
theorem vesselReceives (X : Type) (C U V L : X → Prop)
    (benefit : ∀ x, C x → L x → U x) (room : ∀ x, U x → V x) :
    ∀ x, C x → L x → U x ∧ V x := by
  intro x clay useful
  have receives := benefit x clay useful
  exact ⟨receives,room x receives⟩

-- DDJ-012 · 十二章 · 「為目」与感官失用
theorem bellyAndEyes (X : Type) (E B H A : X → Prop)
    (harm : ∀ x, (E x) → (H x))
    (standard : ∀ x, (A x) → ¬ (H x))
    (choice : ∃ x, (A x) ∧ ((E x) ∨ (B x))) :
    (∃ x, (A x) ∧ (B x)) ∧ ¬ (∃ x, (A x) ∧ (E x)) := by
  have avoid : ∀ x, A x → ¬ E x := fun x a e => standard x a (harm x e)
  obtain ⟨x, a, h⟩ := choice
  exact ⟨⟨x, a, h.resolve_left (avoid x a)⟩, fun ⟨y, b, e⟩ => avoid y b e⟩

-- DDJ-013 · 十三章 · 得宠与失宠之若惊
theorem startledAtGainAndLoss (E : Type) (G L S : E → Prop)
    (gain : ∀ e, (G e) → (S e))
    (loss : ∀ e, (L e) → (S e)) :
    ∀ e, (G e) ∨ (L e) → (S e) := by
  exact fun e h => h.elim (gain e) (loss e)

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

-- DDJ-015 · 十五章 · 浊以静之与安以动之
theorem carefulStillnessAndMotion (X : Type) (T A Q M C L B : X → Prop)
    (settle : ∀ x, (T x) → (C x) → (Q x) → (L x))
    (rouse : ∀ x, (A x) → (C x) → (M x) → (B x)) :
    ∀ x, (C x) → ((T x) → (Q x)) → ((A x) → (M x)) → ((T x) → (L x)) ∧ ((A x) → (B x)) := by
  intro x c q m
  exact ⟨fun t => settle x t c (q t), fun a => rouse x a c (m a)⟩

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

-- DDJ-017 · 十七章 · 功成事遂时百姓的所知与所言
theorem knowingOfTheRuler (P : Type) (B F : Prop) (K S R : P → Prop)
    (opening : B → ∀ p, (K p))
    (report : B → F → ∀ p, (S p))
    (comment : B → F → ∀ p, ¬ (R p)) :
    B → F → ∀ p, (K p) ∧ (S p) ∧ ¬ (R p) := by
  exact fun b f p => ⟨opening b p, report b f p, comment b f p⟩

-- DDJ-018 · 十八章 · 六亲与国家中显出的孝慈、忠臣之名
theorem filialCareAndLoyalty (D C U T F L : Prop)
    (family : D → F)
    (state : U → L)
    (unmarked : C → T → ¬ F ∧ ¬ L) :
    (D ∧ U → F ∧ L) ∧ (C ∧ T → ¬ F ∧ ¬ L) := by
  exact ⟨fun h => ⟨family h.1, state h.2⟩, fun h => unmarked h.1 h.2⟩

-- DDJ-019 · 十九章 · 三句绝弃之言的所属
theorem readingTheThreeTogether (X : Type) (P A S : X → Prop)
    (missing : ∀ x, ¬ (A x) → ¬ (P x))
    (tie : ∀ x, (A x) → (S x)) :
    ∀ x, (P x) → (A x) ∧ (S x) := by
  intro x p
  have a := Classical.byContradiction (fun n => missing x n p)
  exact ⟨a, tie x a⟩

-- DDJ-020 · 二十章 · 「眾人皆有餘」与「我獨若遺」
theorem whatTheCrowdHolds (P : Type) (s : P) (C H A V L : P → Prop)
    (crowd : ∀ p, (C p) → (H p))
    (full : ∀ p, (H p) → (A p))
    (speaker : (V s))
    (seems : (V s) → (L s)) :
    (∀ p, (C p) → (A p)) ∧ (L s) := by
  exact ⟨fun p h => full p (crowd p h), seems speaker⟩

-- DDJ-021 · 二十一章 · 恍惚之中有象有物与「以此知之」
theorem whatTheCompletedReveal (X : Type) (F V K : X → Prop) (A : Prop)
    (finished : ∃ x, (F x))
    (objects : ∀ x, (F x) → (V x) ∧ ¬ (K x))
    (evidence : (∃ x, (F x) ∧ (V x)) → A) :
    A ∧ ∃ x, (F x) ∧ ¬ (K x) := by
  obtain ⟨x, h⟩ := finished
  obtain ⟨v, k⟩ := objects x h
  exact ⟨evidence ⟨x, h, v⟩, x, h, k⟩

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

-- DDJ-024 · 二十四章 · 有功以后自伐
theorem creditBeforeBoasting (P T : Type) (G B : P → T → Prop) (p : P) (a b : T)
    (credit : (G p a))
    (boast : (B p b))
    (after : ∀ x t, (B x t) → ¬ (G x t)) :
    (G p a) ∧ ¬ (G p b) ∧ a ≠ b := by
  exact ⟨credit, after p b boast, fun e => after p b boast (e ▸ credit)⟩

-- DDJ-025 · 二十五章 · 定形之名与「字之曰道」
theorem formAndStyle (X N : Type) (d : X) (a : N) (F : X → Prop) (M Z : X → N → Prop)
    (name : ∀ x n, (M x n) → (F x))
    (formless : ¬ (F d))
    (style : (Z d a)) :
    (∃ n, (Z d n)) ∧ ¬ (∃ n, (M d n)) := by
  refine ⟨⟨a, style⟩, ?_⟩
  rintro ⟨n, m⟩
  exact formless (name d n m)

-- DDJ-026 · 二十六章 · 万乘之主的根本与君位
theorem rulerAndFoundation (L A B R : Prop)
    (frivolous : L → B)
    (restless : A → R) :
    ¬ (B ∨ R) → ¬ L ∧ ¬ A := by
  exact fun safe => ⟨fun l => safe (.inl (frivolous l)), fun a => safe (.inr (restless a))⟩

-- DDJ-027 · 二十七章 · 善救人、无弃人与第三章的三项做法
theorem heartsAndConduct (P : Type) (H V D : Prop) (C T L W M A : P → Prop)
    (fame : ¬ H → ∀ p, ¬ (C p))
    (goods : ¬ V → ∀ p, ¬ (T p))
    (display : ¬ D → ∀ p, ¬ (L p))
    (rescue : (∀ p, ¬ (W p) ∧ ¬ (M p)) → ¬ (∃ p, (A p))) :
    ¬ H → ¬ V → ¬ D → (∀ p, ¬ (W p) ∧ ¬ (M p)) → ¬ (∃ p, (C p) ∨ (T p)) ∧ (∀ p, ¬ (L p)) ∧ ¬ (∃ p, (A p)) := by
  intro h v d heart
  exact ⟨removeTwoOccasions P H V C T fame goods h v, display d, rescue heart⟩

-- DDJ-028 · 二十八章 · 谿、式、谷与三次复归
theorem threeReturns (X : Type) (a b c : X) (R S V D T F I U P : X → Prop)
    (three : (R a) ∧ (S b) ∧ (V c))
    (brook : ∀ x, (R x) → (D x) ∧ (I x))
    (pattern : ∀ x, (S x) → (T x) ∧ (U x))
    (valley : ∀ x, (V x) → (F x) ∧ (P x)) :
    ((D a) ∧ (I a)) ∧ ((T b) ∧ (U b)) ∧ ((F c) ∧ (P c)) := by
  exact ⟨brook a three.1, pattern b three.2.1, valley c three.2.2⟩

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

-- DDJ-032 · 三十二章 · 立官长以后的知止
theorem officeAndStopping (X : Type) (B N O K D : X → Prop)
    (offices : ∀ x, (B x) → (N x))
    (limit : ∀ x, (N x) → (O x))
    (safety : ∀ x, (K x) → ¬ (D x)) :
    ∀ x, (B x) → (N x) ∧ (O x) ∧ ((K x) → ¬ (D x)) := by
  intro x b
  have n := offices x b
  exact ⟨n, limit x n, safety x⟩

-- DDJ-033 · 三十三章 · 知人、自知与量力而行
theorem knowingAndMeasuringOneself (P : Type) (K : P → P → Prop) (W M A S L : P → Prop)
    (others : ∀ p q, p ≠ q → (K p q) → (W p))
    (self : ∀ p, (K p p) → (M p))
    (measure : ∀ p, (M p) → (A p) → (S p))
    (endure : ∀ p, (S p) → (L p)) :
    ∀ p, ((∃ q, p ≠ q ∧ (K p q)) → (W p)) ∧ ((K p p) → (A p) → (M p) ∧ (S p) ∧ (L p)) := by
  intro p
  constructor
  · rintro ⟨q, ne, h⟩
    exact others p q ne h
  · intro k a
    have m := self p k
    have s := measure p m a
    exact ⟨m, s, endure p s⟩

-- DDJ-034 · 三十四章 · 道之可名于小与可名为大
theorem greatAndSmallWithoutMastery (X : Type) (N R M P : X → Prop) (Q S G : Prop)
    (care : ∀ x, (N x) ∧ (R x) ∧ ¬ (M x))
    (accord : Q → ∀ x, (P x))
    (small : (∀ x, (N x) ∧ ¬ (M x) ∧ (P x)) → S)
    (great : (∀ x, (R x) ∧ ¬ (M x)) → G) :
    Q → S ∧ G := by
  intro q
  exact ⟨small (fun x => ⟨(care x).1, (care x).2.2, accord q x⟩),
         great (fun x => ⟨(care x).2.1, (care x).2.2⟩)⟩

-- DDJ-035 · 三十五章 · 过客停步与道之用不尽
theorem tasteAndLastingUse (X : Type) (d : X) (T V H U : X → Prop)
    (plain : (T d))
    (senses : (T d) → ¬ (V d) ∧ ¬ (H d))
    (lasting : (U d)) :
    ∃ x, (T x) ∧ ¬ (V x) ∧ ¬ (H x) ∧ (U x) := by
  exact ⟨d, plain, (senses plain).1, (senses plain).2, lasting⟩

-- DDJ-036 · 三十六章 · 足其张，复求而众歙之
theorem enoughAndStillSeeking (E : Type) (W G F R C : E → Prop)
    (first : ∀ e, (W e) → (G e))
    (enough : ∀ e, (G e) → (F e))
    (people : ∀ e, (F e) → (R e) → (C e)) :
    ∀ e, (W e) → (G e) ∧ (F e) ∧ ((R e) → (C e)) := by
  intro e w
  have g := first e w
  have f := enough e g
  exact ⟨g, f, people e f⟩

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

-- DDJ-038 · 三十八章 · 上德之人有德而无德名
theorem upperVirtueWithoutAName (P : Type) (H T V F N : P → Prop)
    (free : ∀ p, (H p) → ¬ (T p))
    (virtue : ∀ p, (H p) → ¬ (T p) → (V p) ∧ (F p))
    (unnamed : ∀ p, (H p) → (F p) → ¬ (N p)) :
    ∀ p, (H p) → ¬ (T p) ∧ (V p) ∧ ¬ (N p) := by
  intro p h
  have t := free p h
  obtain ⟨v, f⟩ := virtue p h t
  exact ⟨t, v, unnamed p h f⟩

-- DDJ-039 · 三十九章 · 守一与用清
theorem retainingTheGroundOfClarity (O S C L R : Prop)
    (keep : O → C)
    (dwell : S → L)
    (fear : L → R) :
    (O → C) ∧ (S → L ∧ R) := by
  exact ⟨keep, fun s => ⟨dwell s, fear (dwell s)⟩⟩

-- DDJ-040 · 四十章 · 万物由有上溯于无
theorem returnThroughBeing (X : Type) (T : X → Prop) (b n : X) (G : X → X → Prop)
    (things : ∀ x, (T x) → (G x b))
    (begin : (G b n)) :
    ∃ y, (G y n) ∧ ∀ x, (T x) → (G x y) := by
  exact ⟨b, begin, things⟩

-- DDJ-041 · 四十一章 · 上士、中士、下士闻道
theorem laughterWhenHearingDao (X : Type) (D U M L : X → Prop)
    (upper : ∀ x, (D x) → (U x))
    (middle : ∀ x, (D x) → (M x))
    (lower : ∀ x, ¬ (L x) → ¬ (D x)) :
    ∀ x, (D x) → (U x) ∧ (M x) ∧ (L x) := by
  intro x h
  exact ⟨upper x h, middle x h, Classical.byContradiction (fun n => lower x n h)⟩

-- DDJ-042 · 四十二章 · 万物共有的生成环节
theorem sharedGenerativeStages :
    ∀ (X : Type) (G : X → X → Prop) (W : X → Prop) (d a b c : X), G d a → G a b → G b c
    → (∀ x, W x → G c x) → ∃ i j k, ∀ x, W x → G d i ∧ G i j ∧ G j k ∧ G k x := by
  intro X G W d a b c first second third many
  exact ⟨a, b, c, fun x hx => ⟨first, second, third, many x hx⟩⟩

-- DDJ-043 · 四十三章 · 入无间给出的依据
theorem entryWithoutGap :
    ∀ (X : Type) (I G : X → Prop) (B : Prop), (∃ x, I x ∧ ¬ G x) → ((∃ x, I x ∧ ¬ G x)
    → B) → ¬ (∀ x, I x → G x) ∧ B := by
  intro X I G B exampleOfEntry analogy
  refine ⟨?_, analogy exampleOfEntry⟩
  obtain ⟨x, hi, hn⟩ := exampleOfEntry
  exact fun h => hn (h x hi)

-- DDJ-044 · 四十四章 · 从多藏到厚亡
theorem costOfHoarding :
    ∀ (X : Type) (H S A L : X → Prop), (∀ x, H x → S x) → (∀ x, H x ∧ S x → A x) → (∀
    x, A x → L x) → ∀ x, H x → L x := by
  intro X H S A L retain attack loss x hx
  exact loss x (attack x ⟨hx, retain x hx⟩)

-- DDJ-045 · 四十五章 · 随物而成，若缺而用不弊
theorem accomplishedAccordingToThings (X : Type) (D F S A B : X → Prop)
    (response : ∀ x, (D x) → (F x) ∧ ¬ (S x))
    (looks : ∀ x, (F x) → ¬ (S x) → (A x))
    (use : ∀ x, (D x) → ¬ (B x)) :
    ∀ x, (D x) → (A x) ∧ ¬ (B x) := by
  intro x d
  obtain ⟨f, s⟩ := response x d
  exact ⟨looks x f s, use x d⟩

-- DDJ-046 · 四十六章 · 走马治田与戎马生郊
theorem horsesAndOutwardSeeking (X : Type) (D S E F G W : X → Prop)
    (content : ∀ x, (D x) → (S x) ∧ ¬ (E x))
    (field : ∀ x, (S x) → ¬ (E x) → (F x))
    (greed : ∀ x, ¬ (D x) → (G x) ∧ (E x))
    (border : ∀ x, (G x) → (E x) → (W x)) :
    ∀ x, ((D x) → (F x)) ∧ (¬ (D x) → (W x)) := by
  intro x
  exact ⟨fun d => field x (content x d).1 (content x d).2,
         fun n => border x (greed x n).1 (greed x n).2⟩

-- DDJ-047 · 四十七章 · 未识所宗而出求于众
theorem goingFarWithoutTheRoot (P X : Type) (K S : P → Prop) (F : X → X → Prop) (L : P → X → X → Prop)
    (wandering : ∀ p, ¬ (K p) → (S p) → ∀ a b, (F a b) → (L p a b))
    (strict : ∀ p a b, (L p a b) → ¬ (L p b a)) :
    ∀ p, ¬ (K p) → (S p) → ∀ a b, (F a b) → (L p a b) ∧ ¬ (L p b a) := by
  intro p k s a b f
  have h := wandering p k s a b f
  exact ⟨h, strict p a b h⟩

-- DDJ-048 · 四十八章 · 「損之又損」的所至
theorem lesseningToNonaction (X T A : Type) (R : X → Prop) (W : X → T → Prop)
    (D : X → T → A → Prop) (reach : ∀ x, R x → ∃ t, W x t)
    (effect : ∀ x t, W x t → ∀ a, D x t a) :
    ∀ x, R x → ∃ t, W x t ∧ ∀ a, D x t a := by
  intro x h
  obtain ⟨t,there⟩ := reach x h
  exact ⟨t,there,effect x t there⟩

-- DDJ-049 · 四十九章 · 两句「吾善之」的对象
theorem kindAcrossBothCases :
    ∀ (X : Type) (G K : X → Prop), (∀ x, G x → K x) → (∀ x, ¬ G x → K x) → ∀ x, K x := by
  intro X G K good other x
  exact (Classical.em (G x)).elim (good x) (other x)

-- DDJ-050 · 五十章 · 无死地与无所容刃
theorem noFootholdForHarm :
    ∀ (X : Type) (D B : X → Prop), (∀ x, B x → D x) → ¬ (∃ x, D x) → ¬ (∃ x, B x) := by
  intro X D B foothold none
  rintro ⟨x, hx⟩
  exact none ⟨x, foothold x hx⟩

-- DDJ-051 · 五十一章 · 同一物的生、畜、形、成与所由
theorem causesAndOrderOfGrowth (X T Y : Type) (L : T → T → Prop) (b n f c : X → T) (A B F C R : X → Y → Prop) (d e m s : Y)
    (order : ∀ x, (L (b x) (n x)) ∧ (L (n x) (f x)) ∧ (L (f x) (c x)))
    (answers : ∀ x, (A x d) ∧ (B x e) ∧ (F x m) ∧ (C x s))
    (ultimate : ∀ x, (∃ y, (C x y)) → (R x d)) :
    ∀ x, (∃ i j, (L (b x) i) ∧ (L i j) ∧ (L j (c x))) ∧ (A x d) ∧ (B x e) ∧ (F x m) ∧ (C x s) ∧ (R x d) := by
  intro x
  obtain ⟨a, b', f', c'⟩ := answers x
  exact ⟨⟨n x, f x, order x⟩, a, b', f', c', ultimate x ⟨s, c'⟩⟩

-- DDJ-052 · 五十二章 · 知子后复守其母
theorem knowingAndKeepingTheMother (G K R S : Prop)
    (know : G → K)
    (safe : K → R → S) :
    G → K ∧ (R → S) := by
  exact fun g => ⟨know g, safe (know g)⟩

-- DDJ-053 · 五十三章 · 宫室修洁与田荒仓虚
theorem palaceFieldsAndStores (C W E : Prop)
    (palace : C)
    (cost : C → W ∧ E) :
    C ∧ W ∧ E := by
  exact ⟨palace, cost palace⟩

-- DDJ-054 · 五十四章 · 修身及家与「修之不廢」
theorem cultivationReachesTheHousehold (S P H T A : Prop)
    (self : S → T)
    (extend : S → P → H)
    (family : H → A) :
    S → T ∧ (P → H ∧ A) := by
  intro s
  exact ⟨self s, fun p => ⟨extend s p, family (extend s p)⟩⟩

-- DDJ-055 · 五十五章 · 赤子骨弱筋柔而握固
theorem suppleAndFirmGrip (B T S G : Prop)
    (soft : B → T → S)
    (holds : S → G) :
    B ∧ T → S ∧ G := by
  rintro ⟨b, t⟩
  have s := soft b t
  exact ⟨s, holds s⟩

-- DDJ-056 · 五十六章 · 知者不言与言者不知
theorem knowledgeAndSpeech (X : Type) (K S : X → Prop) :
    (∀ x, (K x) → ¬ (S x)) ↔ (∀ x, (S x) → ¬ (K x)) := by
  exact ⟨fun h x s k => h x k s, fun h x k s => h x s k⟩

-- DDJ-057 · 五十七章 · 多忌讳而民弥贫
theorem aimsAndPoverty (X : Type) (T A W L : X → Prop) (x : X)
    (listed : (T x))
    (aim : (T x) → (A x))
    (result : (W x))
    (opposed : ∀ y, (W y) → ¬ (L y)) :
    (A x) ∧ (W x) ∧ ¬ (L x) := by
  exact ⟨aim listed, result, opposed x result⟩

-- DDJ-058 · 五十八章 · 福之所倚与祸之所伏
theorem fortuneAndMisfortune (X : Type) (H F : X → Prop) (I V : X → X → Prop)
    (rests : ∀ h, (H h) → ∃ f, (F f) ∧ (I f h))
    (hidden : ∀ f, (F f) → ∃ k, (H k) ∧ (V k f)) :
    ∀ h, (H h) → ∃ f k, (F f) ∧ (I f h) ∧ (H k) ∧ (V k f) := by
  intro h p
  obtain ⟨f, q, i⟩ := rests h p
  obtain ⟨k, r, v⟩ := hidden f q
  exact ⟨f, k, q, i, r, v⟩

-- DDJ-059 · 五十九章 · 重积德、可以有国与有国之母
theorem earlyReturnAndLastingRule (D N E K U C M L : Prop)
    (early : D → N → E)
    (prevail : D → K)
    (extent : K → U)
    (country : U → C)
    (root : M → L) :
    D → K ∧ U ∧ C ∧ (N → E) ∧ (M → L) := by
  intro d
  have k := prevail d
  have u := extent k
  exact ⟨k, u, country u, early d, root⟩

-- DDJ-060 · 六十章 · 神与圣人不伤人，人不知神圣之为神圣
theorem spiritAndSageLeavePeopleUnhurt (X : Type) (D : Prop) (G S : X → Prop) (K R : Prop)
    (spirit : D → ∀ x, ¬ (G x))
    (sage : D → ∀ x, ¬ (S x))
    (unseenSpirit : (∀ x, ¬ (G x)) → ¬ K)
    (unseenSage : (∀ x, ¬ (S x)) → ¬ R) :
    D → (∀ x, ¬ (G x) ∧ ¬ (S x)) ∧ ¬ K ∧ ¬ R := by
  intro d
  exact ⟨fun x => ⟨spirit d x, sage d x⟩, unseenSpirit (spirit d), unseenSage (sage d)⟩

-- DDJ-061 · 六十一章 · 处下时两个「取」的方向
theorem attachmentAndWelcome (X : Type) (b s : X) (L A R : X → X → Prop)
    (attach : (L b s) → (A s b))
    (welcome : (L s b) → (R b s)) :
    (L b s) ∧ (L s b) → (A s b) ∧ (R b s) := by
  exact fun h => ⟨attach h.1, welcome h.2⟩

-- DDJ-062 · 六十二章 · 善人所宝与不善人所保
theorem treasuringAndHoldingToDao (P : Type) (G T U O H F E : P → Prop)
    (treasure : ∀ p, (G p) → (T p))
    (use : ∀ p, (T p) → (U p))
    (oughtHold : ∀ p, ¬ (G p) → (O p))
    (whole : ∀ p, (H p) → (F p))
    (avoid : ∀ p, ¬ (G p) → (H p) → (E p)) :
    ∀ p, ((G p) → (U p)) ∧ (¬ (G p) → (O p) ∧ ((H p) → (F p) ∧ (E p))) := by
  intro p
  exact ⟨fun g => use p (treasure p g),
         fun n => ⟨oughtHold p n, fun h => ⟨whole p h, avoid p n h⟩⟩⟩

-- DDJ-063 · 六十三章 · 筹划一件难事的早期时机
theorem workAtTheBeginning :
    ∀ (X T : Type) (D : X → Prop) (O E P : X → T → Prop), (∀ x, D x → ∃ t, O x t ∧ E x
    t) → (∀ x t, D x → O x t → E x t → P x t) → ∀ x, D x → ∃ t, O x t ∧ E x t ∧ P x t := by
  intro X T D O E P outset plan x hard
  obtain ⟨t, ho, he⟩ := outset x hard
  exact ⟨t, ho, he, plan x t hard ho he⟩

-- DDJ-064 · 六十四章 · 为何在事将成时还须慎微
theorem careAtTheEnd (T : Type) (S D : T → Prop) (C F : Prop)
    (watch : C → ∀ t, (S t) → (D t))
    (neglect : F → ∃ t, (S t) ∧ ¬ (D t)) :
    C → (∀ t, (S t) → (D t)) ∧ ¬ F := by
  intro c
  refine ⟨watch c, ?_⟩
  intro f
  obtain ⟨t, s, n⟩ := neglect f
  exact n (watch c t s)

-- DDJ-065 · 六十五章 · 民知其术与奸伪益滋
theorem fromDevicesToEvasion (X Y : Type) (K : X → Prop) (E M : Y → X → Prop) (F : X → Prop)
    (evade : ∀ x, (K x) → ∃ y, (E y x) ∧ (M y x))
    (more : ∀ x y, (E y x) → (M y x) → (F x)) :
    ∀ x, (K x) → ∃ y, (E y x) ∧ (M y x) ∧ (F x) := by
  intro x k
  obtain ⟨y, e, m⟩ := evade x k
  exact ⟨y, e, m, more x y e m⟩

-- DDJ-066 · 六十六章 · 言下、身后与民之所感
theorem wordsAndPlace (U F L B A P H D : Prop)
    (speak : U → L)
    (place : F → B)
    (unburdened : L → A → ¬ H)
    (unharmed : B → P → ¬ D) :
    (U → L ∧ (A → ¬ H)) ∧ (F → B ∧ (P → ¬ D)) := by
  exact ⟨fun u => ⟨speak u, unburdened (speak u)⟩, fun f => ⟨place f, unharmed (place f)⟩⟩

-- DDJ-067 · 六十七章 · 慈、相慜与临难不避
theorem courageFromCare (C M S W H V : Prop)
    (care : C → M)
    (stand : M → S)
    (fight : M → S → W)
    (defend : C → H)
    (brave : W → H → V) :
    C → M ∧ S ∧ W ∧ H ∧ V := by
  intro c
  have m := care c
  have s := stand m
  have w := fight m s
  exact ⟨m, s, w, defend c, brave w (defend c)⟩

-- DDJ-068 · 六十八章 · 为谁处下，得谁之力
theorem usingOthersStrength :
    ∀ (X : Type) (U L P : X → X → Prop), (∀ a b, U a b → ¬ L a b → ¬ P a b) → ∀ a b, U
    a b ∧ P a b → L a b := by
  intro X U L P refuse a b h
  exact Classical.byContradiction (fun hn => refuse a b h.1 hn h.2)

-- DDJ-069 · 六十九章 · 几丧三宝与哀者之胜
theorem facingTheLossOfTheTreasures (X : Type) (L R B A C S W : X → Prop)
    (peril : ∀ x, (L x) → (R x))
    (care : ∀ x, (A x) → (C x) ∧ ¬ (S x))
    (meet : ∀ x, (B x) → (C x) → ¬ (S x) → (W x)) :
    ∀ x, ((L x) → (R x)) ∧ ((B x) ∧ (A x) → (C x) ∧ ¬ (S x) ∧ (W x)) := by
  intro x
  refine ⟨peril x, ?_⟩
  rintro ⟨b, a⟩
  obtain ⟨c, n⟩ := care x a
  exact ⟨c, n, meet x b c n⟩

-- DDJ-070 · 七十章 · 易知、易行与知行各自的阻碍
theorem knowingAndDoingUnderObstacles (P : Type) (I F E A : Prop) (D R K W : P → Prop)
    (easyKnow : I → E)
    (easyAct : F → A)
    (desire : ∀ p, (D p) → ¬ (K p))
    (profit : ∀ p, (R p) → ¬ (W p)) :
    I → F → E ∧ A ∧ ((∀ p, (D p)) → ∀ p, ¬ (K p)) ∧ ((∀ p, (R p)) → ∀ p, ¬ (W p)) := by
  intro i f
  exact ⟨easyKnow i, easyAct f, fun d p => desire p (d p), fun r p => profit p (r p)⟩

-- DDJ-071 · 七十一章 · 「不知知病」与「病病」
theorem seeingIllnessAsIllness (P : Type) (K C B R S : P → Prop)
    (illness : ∀ p, ¬ (K p) ∧ (C p) → (B p))
    (sees : ∀ p, (S p) → (R p))
    (well : ∀ p, (R p) → ¬ (B p)) :
    ∀ p, (S p) → (R p) ∧ ¬ (B p) ∧ (¬ (K p) → ¬ (C p)) := by
  intro p s
  have r := sees p s
  have b := well p r
  exact ⟨r, b, fun k c => b (illness p ⟨k, c⟩)⟩

-- DDJ-072 · 七十二章 · 自知、自爱与不显威
theorem knowingWithoutDisplaying (P : Type) (s : P) (K D W L V : P → Prop)
    (know : (K s) ∧ ¬ (D s))
    (love : (L s) ∧ ¬ (V s))
    (showing : ∀ p, (W p) → (D p)) :
    (K s) ∧ ¬ (W s) ∧ (L s) ∧ ¬ (V s) := by
  exact ⟨know.1, fun w => know.2 (showing s w), love⟩

-- DDJ-073 · 七十三章 · 勇之所施与杀、活
theorem courageAndItsApplication (X : Type) (D R C K L F E : X → Prop)
    (both : ∀ x, (D x) ∨ (R x) → (C x))
    (dare : ∀ x, (D x) → (K x))
    (hold : ∀ x, (R x) → (L x))
    (death : ∀ x, (K x) → (F x))
    (life : ∀ x, (L x) → (E x)) :
    ∀ x, ((D x) → (C x) ∧ (F x)) ∧ ((R x) → (C x) ∧ (E x)) := by
  intro x
  exact ⟨fun d => ⟨both x (.inl d), death x (dare x d)⟩,
         fun r => ⟨both x (.inr r), life x (hold x r)⟩⟩

-- DDJ-074 · 七十四章 · 以死相惧的前提
theorem deathAsDeterrent :
    ∀ (X : Type) (F D : X → Prop), (∀ x, D x → F x) → ¬ (∃ x, F x) → ¬ (∃ x, D x) := by
  intro X F D necessary none
  exact noFootholdForHarm X F D necessary none

-- DDJ-075 · 七十五章 · 食税、有为、厚求生怎样及于百姓
theorem rulersAndPeople (U P : Type) (R : U → P → Prop) (T A S : U → Prop) (H D L : P → Prop)
    (food : ∀ u p, (R u p) → (T u) → (H p))
    (rule : ∀ u p, (R u p) → (A u) → (D p))
    (death : ∀ u p, (R u p) → (S u) → (L p)) :
    ∀ u p, (R u p) → (T u) ∧ (A u) ∧ (S u) → (H p) ∧ (D p) ∧ (L p) := by
  rintro u p r ⟨t, a, s⟩
  exact ⟨food u p r t, rule u p r a, death u p r s⟩

-- DDJ-076 · 七十六章 · 同一人的生时与死时
theorem oneBodyAcrossLifeAndDeath :
    ∀ (X T : Type) (S H : X → T → Prop) (p : X) (a b : T), S p a → H p b → (∀ t, S p t
    → ¬ H p t) → a ≠ b ∧ ¬ (∀ t u, S p t ↔ S p u) := by
  intro X T S H p a b soft hard separate
  constructor
  · intro eq
    subst b
    exact separate a soft hard
  · exact fun same => separate b ((same a b).mp soft) hard

-- DDJ-077 · 七十七章 · 「損有餘而補不足」的所损与所补
theorem objectsOfGiving (X : Type) (E N L B : X → Prop) (F : X → X → Prop)
    (less : ∀ x, E x → L x) (supply : ∀ x, N x → B x)
    (human : ∀ x y, F x y → N x ∧ E y) :
    ∀ x y, F x y → B x ∧ L y := by
  intro x y give
  have h := human x y give
  exact ⟨supply x h.1,less y h.2⟩

-- DDJ-078 · 七十八章 · 水的柔弱与攻坚之效
theorem waterInBothComparisons (X : Type) (w : X) (S B R : X → X → Prop)
    (soft : ∀ x, ¬ (S x w))
    (effect : ∀ x, ¬ (B x w))
    (use : ∀ x, x ≠ w → ¬ (R x w)) :
    ∀ x, x ≠ w → ¬ (S x w) ∧ ¬ (B x w) ∧ ¬ (R x w) := by
  exact fun x n => ⟨soft x, effect x, use x n⟩

-- DDJ-079 · 七十九章 · 和大怨以后，伤未复而有余怨
theorem hurtAfterSettlement (X P : Type) (A H : X → Prop) (I F R : X → P → Prop)
    (hurt : ∀ x, (A x) → (H x) → ∃ p, (I x p) ∧ ¬ (F x p))
    (remaining : ∀ x p, (I x p) → ¬ (F x p) → (R x p)) :
    ∀ x, (A x) ∧ (H x) → ∃ p, (I x p) ∧ ¬ (F x p) ∧ (R x p) := by
  rintro x ⟨a, h⟩
  obtain ⟨p, i, f⟩ := hurt x a h
  exact ⟨p, i, f, remaining x p i f⟩

-- DDJ-080 · 八十章 · 有舟舆而无所乘
theorem needForBoatsAndCarriages (X : Type) (H N U : X → Prop)
    (available : ∃ x, (H x))
    (need : ∀ x, (H x) → ¬ (N x))
    (ride : ∀ x, (U x) → (N x)) :
    (∃ x, (H x) ∧ ¬ (N x) ∧ ¬ (U x)) ∧ ¬ (∃ x, (H x) ∧ (U x)) := by
  have unused : ∀ x, H x → ¬ U x := fun x h u => need x h (ride x u)
  obtain ⟨x, h⟩ := available
  exact ⟨⟨x, h, need x h, unused x h⟩, fun ⟨y, k, u⟩ => unused y k u⟩

-- DDJ-081 · 八十一章 · 信言、善者与知者的三组复句
theorem threeExclusions :
    ∀ (X Y : Type) (T B : X → Prop) (G D K E : Y → Prop), (∀ x, T x → ¬ B x) → (∀ y, G
    y → ¬ D y) → (∀ y, K y → ¬ E y) → (∀ x, B x → ¬ T x) ∧ (∀ y, D y → ¬ G y) ∧ (∀ y, E
    y → ¬ K y) := by
  intro X Y T B G D K E plain good knowing
  exact ⟨(knowledgeAndSpeech X T B).mp plain,
         (knowledgeAndSpeech Y G D).mp good,
         (knowledgeAndSpeech Y K E).mp knowing⟩

-- DDJ-082 · 一章 · 始与母各在何处得名
theorem oneOriginDifferentOffices :
    ∀ (R S : Type) (s m : R) (o : S) (C : R → S → Prop) (F : R → Prop),
    C s o → C m o → F s → ¬ F m → (∃ z, C s z ∧ C m z) ∧ s ≠ m := by
  intro R S s m o C F start mother first later
  exact ⟨⟨o, start, mother⟩, fun eq => later (eq ▸ first)⟩

-- DDJ-083 · 一章 · 同出与同名之间
theorem commonOriginLeavesNamingOpen :
    ∃ (C : Bool → Bool → Prop) (N : Bool → Bool),
    (∃ z, ∀ x, C x z) ∧ (∀ x a b, C x a → C x b → a = b) ∧
    (∃ x y, (∃ z, C x z ∧ C y z) ∧ N x ≠ N y) := by
  refine ⟨fun _ z => z = false, id, ⟨false, fun _ => rfl⟩,
    fun _ _ _ a b => a.trans b.symm, ?_⟩
  exact ⟨false, true, ⟨false,rfl,rfl⟩, Bool.false_ne_true⟩

-- DDJ-084 · 二章 · 功自彼成而不居
theorem lastingWork :
    ∀ (E : Type) (A S C L : E → Prop), (∀ e, A e → S e) →
    (∀ e, S e → ¬ C e) → (∀ e, ¬ C e → L e) →
    ∀ e, A e → S e ∧ ¬ C e ∧ L e := by
  intro E A S C L adapt own lasts e h
  have s := adapt e h
  have n := own e s
  exact ⟨s, n, lasts e n⟩

-- DDJ-085 · 五章 · 造立施化与万物具存
theorem provisionAndContrivance :
    ∀ (R T I P A : Prop), (R → T ∧ I) → (T → ¬ P) → (I → ¬ A) →
    (R → ¬ P ∧ ¬ A) ∧ (P ∨ A → ¬ R) := by
  intro R T I P A define alter select
  have loss : R → ¬ P ∧ ¬ A := fun r => ⟨alter (define r).1, select (define r).2⟩
  exact ⟨loss, fun h r => h.elim (loss r).1 (loss r).2⟩

-- DDJ-086 · 五章 · 兽食刍与为兽生刍
theorem fodderAndPurpose :
    ∀ (X Y : Type) (U D : X → Y → Prop) (b : X) (g : Y),
    U b g → ¬ D b g → (∃ y, U b y ∧ ¬ D b y) ∧ ¬ (∀ x y, U x y → D x y) := by
  intro X Y U D b g eat withoutAim
  exact ⟨⟨g, eat, withoutAim⟩, fun all => withoutAim (all b g eat)⟩

-- DDJ-087 · 八章 · 「几于道」所留的距离
theorem waterAndWay :
    ∀ (X Y : Type) (B C : X → Prop) (L N F : Prop) (w d : Y) (H : Y → Prop),
    (∀ x, B x ∧ ¬ C x) → L → ((∀ x, B x) → (¬ ∃ x, C x) → L → N) →
    ((¬ ∃ x, C x) → ¬ F) → H w → ¬ H d → N ∧ ¬ F ∧ w ≠ d := by
  intro X Y B C L N F w d H water low near blame wet void
  obtain ⟨close, free⟩ := waterWithoutRivalry X B C L N F water low near blame
  exact ⟨close, free, fun eq => void (eq ▸ wet)⟩

-- DDJ-088 · 十章 · 不塞其原与不禁其性
theorem bornAndSustained :
    ∀ (X : Type) (B I S T : X → Prop), (∀ x, ¬ B x → S x) → (∀ x, ¬ I x → T x) →
    ∀ x, ¬ (B x ∨ I x) → S x ∧ T x := by
  intro X B I S T born helped x openWay
  exact ⟨born x (fun b => openWay (.inl b)), helped x (fun i => openWay (.inr i))⟩

-- DDJ-089 · 十章 · 自生自济与居功凭恃
theorem noMeritToClaim :
    ∀ (X : Type) (B I S T C R : X → Prop), (∀ x, ¬ B x → S x) →
    (∀ x, ¬ I x → T x) → (∀ x, S x → ¬ C x) → (∀ x, T x → ¬ R x) →
    ∀ x, ¬ (B x ∨ I x) → S x ∧ T x ∧ ¬ C x ∧ ¬ R x := by
  intro X B I S T C R born helped claim rely x h
  obtain ⟨s,t⟩ := bornAndSustained X B I S T born helped x h
  exact ⟨s, t, claim x s, rely x t⟩

-- DDJ-090 · 十一章 · 三十辐共一毂
theorem sharedHub :
    ∀ (S H : Type) (R : S → H → Prop) (V A : H → Prop) (T : H → S → Prop),
    (∃ h, V h ∧ ∀ s, R s h) → (∀ h, V h → A h) →
    (∀ h s, A h → R s h → T h s) → ∃ h, V h ∧ A h ∧ ∀ s, R s h ∧ T h s := by
  intro S H R V A T common receive gather
  obtain ⟨h,v,r⟩ := common
  have a := receive h v
  exact ⟨h,v,a,fun s => ⟨r s, gather h s a (r s)⟩⟩

-- DDJ-091 · 十一章 · 逐辐各有所归与共用一毂
theorem separateHubs :
    ∃ (R : Bool → Bool → Prop) (V A : Bool → Prop) (T : Bool → Bool → Prop),
    (∀ s, ∃ h, V h ∧ R s h) ∧ (∀ h, V h → A h) ∧ (∀ h s, A h → R s h → T h s) ∧
    ¬ (∃ h, V h ∧ A h ∧ ∀ s, R s h ∧ T h s) := by
  refine ⟨fun s h => s = h, fun _ => True, fun _ => True, fun h s => h = s,
    fun s => ⟨s, trivial, rfl⟩, fun _ => id, fun _ _ _ hs => hs.symm, ?_⟩
  rintro ⟨h,_,_,both⟩
  exact Bool.false_ne_true ((both false).1.trans (both true).1.symm)

-- DDJ-092 · 十六章 · 各自归根而复命
theorem returningToEachRoot :
    ∀ (X Y : Type) (R : X → Y → Prop) (S M C : X → Prop),
    (∀ x, ∃ y, R x y) → (∀ x y, R x y → S x) → (∀ x, S x → M x) →
    (∀ x, M x → C x) → ∀ x, ∃ y, R x y ∧ S x ∧ M x ∧ C x := by
  intro X Y R S M C back still restore regular x
  obtain ⟨y,r⟩ := back x
  have s := still x y r
  have m := restore x s
  exact ⟨y,r,s,m,regular x m⟩

-- DDJ-093 · 十六章 · 观复之人怎样进入知常以下的推论
theorem seeingReturn :
    ∀ (X Y : Type) (R : X → Y → Prop) (S M C : X → Prop) (O K I F W H D L : Prop),
    (∀ x, ∃ y, R x y) → (∀ x y, R x y → S x) → (∀ x, S x → M x) →
    (∀ x, M x → C x) → (O → (∀ x, C x) → K) → (K → I) → (I → F) →
    (F → W) → (W → H) → (H → D) → (D → L) → O → K ∧ F ∧ L := by
  intro X Y R S M C O K I F W H D L back still restore regular understand includeAll
    impartial whole heaven way lasts see
  have law : ∀ x, C x := by
    intro x
    obtain ⟨_, _, _, _, c⟩ := returningToEachRoot X Y R S M C back still restore regular x
    exact c
  have k := understand see law
  exact ⟨k, knowingConstancy K I F W H D L includeAll impartial whole heaven way lasts k⟩

-- DDJ-094 · 十六章 · 物之常与人之知常
theorem returnWithoutUnderstanding :
    ∃ (R : Bool → Bool → Prop) (S M C : Bool → Prop) (O K : Prop),
    (∀ x, ∃ y, R x y) ∧ (∀ x y, R x y → S x) ∧ (∀ x, S x → M x) ∧
    (∀ x, M x → C x) ∧ (∀ x, C x) ∧ O ∧ ¬ K := by
  exact ⟨fun x y => x = y, fun _ => True, fun _ => True, fun _ => True, True, False,
    fun x => ⟨x,rfl⟩, fun _ _ _ => trivial, fun _ => id, fun _ => id, fun _ => trivial,
    trivial, id⟩

-- DDJ-095 · 二十七章 · 善闭与关楗
theorem closureWithoutBar :
    ∀ (X : Type) (S B O : X → Prop), (∃ x, S x) → (∀ x, S x → ¬ B x) →
    (∀ x, S x → ¬ O x) → ¬ (∀ x, ¬ O x → B x) ∧ ¬ (∀ x, ¬ B x → O x) := by
  intro X S B O existsGood unbarred secure
  obtain ⟨x,h⟩ := existsGood
  exact ⟨fun all => unbarred x h (all x (secure x h)),
    fun all => secure x h (all x (unbarred x h))⟩

-- DDJ-096 · 二十七章 · 善人为师，不善人为资
theorem teacherAndResource :
    ∀ (P : Type) (G U : P → Prop) (T R : P → P → Prop),
    (∀ p, G p → ¬ U p) → (∀ p q, G p → U q → T p q) → (∀ p q, G p → U q → R q p) →
    (∃ p, G p) → (∃ q, U q) → ∃ p q, G p ∧ U q ∧ p ≠ q ∧ T p q ∧ R q p := by
  intro P G U T R distinct teach take one other
  obtain ⟨p,g⟩ := one
  obtain ⟨q,u⟩ := other
  exact ⟨p,q,g,u,fun eq => distinct q (eq ▸ g) u,teach p q g u,take p q g u⟩

-- DDJ-097 · 三十八章 · 上仁的「为之」与「无以为」
theorem actionWithoutPartiality :
    ∀ (X : Type) (D R Y A P : X → Prop),
    (∀ x, D x → ¬ A x ∧ ¬ P x) → (∀ x, R x → A x ∧ ¬ P x) →
    (∀ x, Y x → A x ∧ P x) → ∀ x, R x → ¬ D x ∧ ¬ Y x ∧ A x ∧ ¬ P x := by
  intro X D R Y A P virtue care right x r
  obtain ⟨a,np⟩ := care x r
  exact ⟨fun d => (virtue x d).1 a, fun y => np (right x y).2, a, np⟩

-- DDJ-098 · 三十八章 · 校责往来而莫之应
theorem ceremonyAndResponse :
    ∀ (P : Type) (L E A F : P → P → Prop),
    (∀ p q, L p q → ¬ E q p → A p q) → (∀ p q, L p q → A p q → F p q) →
    ∀ p q, L p q → (¬ E q p → A p q ∧ F p q) ∧ (¬ F p q → ¬ ¬ E q p) := by
  intro P L E A F angry compel p q demand
  have path : ¬ E q p → A p q ∧ F p q := by
    intro silent
    have a := angry p q demand silent
    exact ⟨a, compel p q demand a⟩
  exact ⟨path, fun nf silent => nf (path silent).2⟩

-- DDJ-099 · 五十一章 · 玄德之「有德而不知其主」
theorem hiddenNurture :
    ∀ (X : Type) (B I S T C R N V K : X → Prop), (∀ x, ¬ B x → S x) →
    (∀ x, ¬ I x → T x) → (∀ x, S x → ¬ C x) → (∀ x, T x → ¬ R x) →
    (∀ x, S x → T x → N x → ¬ C x → ¬ R x → V x ∧ ¬ K x) →
    ∀ x, ¬ (B x ∨ I x) → N x → V x ∧ ¬ K x := by
  intro X B I S T C R N V K born helped claim rely hidden x openWay grows
  obtain ⟨s,t,nc,nr⟩ := noMeritToClaim X B I S T C R born helped claim rely x openWay
  exact hidden x s t grows nc nr

-- DDJ-100 · 六十三章 · 细易之际仍以为难
theorem heedAtOutset :
    ∀ (X T : Type) (D : X → Prop) (O E P H : X → T → Prop),
    (∀ x, D x → ∃ t, O x t ∧ E x t) → (∀ x t, D x → O x t → E x t → P x t) →
    (∀ x t, D x → E x t → P x t → H x t) →
    ∀ x, D x → ∃ t, O x t ∧ E x t ∧ P x t ∧ H x t := by
  intro X T D O E P H outset plan heed x hard
  obtain ⟨t,o,e,p⟩ := workAtTheBeginning X T D O E P outset plan x hard
  exact ⟨t,o,e,p,heed x t hard e p⟩

-- DDJ-101 · 六十四章 · 谋始之慎怎样延续到几成
theorem cautionUntilCompletion :
    ∀ (X T : Type) (D : X → Prop) (O E P H A : X → T → Prop) (C F : X → Prop),
    (∀ x, D x → ∃ t, O x t ∧ E x t) → (∀ x t, D x → O x t → E x t → P x t) →
    (∀ x t, D x → E x t → P x t → H x t) →
    (∀ x t, O x t → H x t → A x t) → (∀ x t, O x t → A x t → C x) → (∀ x, C x → ¬ F x) →
    ∀ x, D x → C x ∧ ¬ F x := by
  intro X T D O E P H A C F outset plan heed follow keep safe x hard
  obtain ⟨t,o,_,_,h⟩ := heedAtOutset X T D O E P H outset plan heed x hard
  have c := keep x t o (follow x t o h)
  exact ⟨c, safe x c⟩

end Roundtrip.Daodejing
