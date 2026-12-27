/-! 宋明理學 · 周敦頤、張載、朱熹、王守仁
See catalog/texts/SongMing.md for sources, scope and back-translations. -/
namespace Roundtrip.SongMing

-- SMR-001 · 动极而静与静极复动
theorem movementResumes (M S Y E D : Nat → Prop)
    (turn : ∀ t, M t → ∃ s, t < s ∧ S s) (yin : ∀ s, S s → Y s)
    (reach : ∀ s, S s → ∃ u, s ≤ u ∧ E u)
    (resume : ∀ u, E u → ∃ v, u < v ∧ D v) :
    ∀ t, M t → ∃ s u v, t < s ∧ S s ∧ Y s ∧ s ≤ u ∧ E u ∧ u < v ∧ D v := by
  intro t m
  obtain ⟨s, ts, hs⟩ := turn t m
  obtain ⟨u, su, hu⟩ := reach s hs
  obtain ⟨v, uv, hv⟩ := resume u hu
  exact ⟨s, u, v, ts, hs, yin s hs, su, hu, uv, hv⟩

-- SMR-002 · 动静互为其根
theorem reciprocalRoots {X : Type} (m s : X) (R : X → X → Prop)
    (distinct : m ≠ s) (moving : R m s) (still : R s m) :
    ∀ x, x = m ∨ x = s → ∃ y, (y = m ∨ y = s) ∧ x ≠ y ∧ R x y ∧ R y x := by
  intro x side
  rcases side with rfl | rfl
  · exact ⟨s, Or.inr rfl, distinct, moving, still⟩
  · exact ⟨m, Or.inl rfl, Ne.symm distinct, still, moving⟩

-- SMR-003 · 静虚、明与通
theorem stillness (V M T : Prop) (light : V → M) (reach : M → T) (v : V) : M ∧ T := by
  have m := light v
  exact ⟨m, reach m⟩

-- SMR-004 · 动直、公与溥
theorem action (D G P : Prop) (fair : D → G) (extend : G → P) (d : D) : G ∧ P := by
  have g := fair d
  exact ⟨g, extend g⟩

-- SMR-005 · 由无欲到明通公溥
theorem fourAttainments (W V D M T G P : Prop) (root : W → V ∧ D)
    (vm : V → M) (mt : M → T) (dg : D → G) (gp : G → P) (w : W) :
    (M ∧ T) ∧ (G ∧ P) := by
  obtain ⟨v, d⟩ := root w
  exact ⟨stillness V M T vm mt v, action D G P dg gp d⟩

-- SMR-006 · 学圣之要与「庶矣乎」
theorem nearingSagehood (W V D M T G P N : Prop) (root : W → V ∧ D)
    (vm : V → M) (mt : M → T) (dg : D → G) (gp : G → P)
    (near : (M ∧ T) ∧ (G ∧ P) → N) : W → N := by
  intro w
  exact near (fourAttainments W V D M T G P root vm mt dg gp w)

-- SMR-007 · 公于己与能公于人
theorem fairnessAndAbility {X : Type} (A B C : X → Prop)
    (outward : ∀ x, A x → B x) (none : ¬ (∃ x, ¬ A x ∧ C x)) :
    ∀ x, (A x → B x) ∧ (C x → ¬ ¬ A x) := by
  intro x
  exact ⟨outward x, fun c na => none ⟨x, na, c⟩⟩

-- SMR-008 · 颜子见大而忘小
theorem yanHuiAtEase (G H E O C : Prop)
    (ease : G → H) (full : H → E) (alike : E → O) (change : O → C) :
    G → H ∧ E ∧ O ∧ C := by
  intro g
  have h := ease g
  have e := full h
  have o := alike e
  exact ⟨h, e, o, change o⟩

-- SMR-009 · 气聚为万物，万物散为太虚
theorem courseOfQi {W : Type} (L : W → Prop) (Q F V : W → Nat → Prop)
    (gather : ∀ w, L w → ∀ t, Q w t → ∃ u, t < u ∧ F w u)
    (scatter : ∀ w, L w → ∀ u, F w u → ∃ v, u < v ∧ V w v) :
    ∀ w, L w → ∀ t, Q w t → ∃ u v, t < u ∧ F w u ∧ u < v ∧ V w v := by
  intro w law t q
  obtain ⟨u, tu, hu⟩ := gather w law t q
  obtain ⟨v, uv, hv⟩ := scatter w law u hu
  exact ⟨u, v, tu, hu, uv, hv⟩

-- SMR-010 · 复散为太虚，气仍在而无形
theorem qiAfterDispersal {W : Type} (L : W → Prop) (Q F V H : W → Nat → Prop)
    (gather : ∀ w, L w → ∀ t, Q w t → ∃ u, t < u ∧ F w u)
    (scatter : ∀ w, L w → ∀ u, F w u → ∃ v, u < v ∧ V w v)
    (present : ∀ w, L w → ∀ v, V w v → Q w v)
    (formless : ∀ w, L w → ∀ v, V w v → ¬ H w v) :
    ∀ w, L w → ∀ t, Q w t →
      ∃ u v, t < u ∧ F w u ∧ u < v ∧ V w v ∧ Q w v ∧ ¬ H w v := by
  intro w law t q
  obtain ⟨u, v, tu, hu, uv, hv⟩ := courseOfQi L Q F V gather scatter w law t q
  exact ⟨u, v, tu, hu, uv, hv, present w law v hv, formless w law v hv⟩

-- SMR-011 · 离明所见与气散无形
theorem hiddenInDispersal {T : Type} (V G L H Q : T → Prop)
    (dispersed : ∀ t, V t → ¬ G t) (unseen : ∀ t, ¬ G t → ¬ L t ∧ ¬ H t)
    (present : ∀ t, V t → Q t) : ∀ t, V t → (¬ L t ∧ ¬ H t) ∧ Q t := by
  intro t v
  exact ⟨unseen t (dispersed t v), present t v⟩

-- SMR-012 · 张载论虚生气说的后果
theorem rejectSeparateSource (B V Q D : Prop)
    (consequences : B → V ∧ Q ∧ D) (unity : ¬ D) : ¬ B := by
  intro b
  exact unity (consequences b).2.2

-- SMR-013 · 张载所引「有生於無」与《老子》第四十章
theorem twoUsesOfBeing {X : Type} (W : X → Prop) (B : X → X → Prop) (a n : X)
    (things : ∀ x, W x → B x a) (source : B a n) :
    ∀ x, W x → ∃ y, y = a ∧ B x y ∧ B y n := by
  intro x hx
  exact ⟨a, rfl, things x hx, source⟩

-- SMR-014 · 民吾同胞与颠连无告者
theorem kinInDistress {X : Type} (K D U : X → Prop) (kin : ∀ x, K x)
    (distress : ∀ x, D x → U x) : ∀ x, D x → K x ∧ U x := by
  exact fun x d => ⟨kin x, distress x d⟩

-- SMR-015 · 保之与为子之道
theorem careAsFilial {X : Type} (K D U H Y : X → Prop)
    (kin : ∀ x, K x) (distress : ∀ x, D x → U x)
    (duty : ∀ x, K x → U x → H x → Y x) : ∀ x, D x → H x → Y x := by
  intro x d h
  obtain ⟨k, u⟩ := kinInDistress K D U kin distress x d
  exact duty x k u h

-- SMR-016 · 时习而熟，熟而悦
theorem repeatedPractice {X : Type} (L R F J : X → Prop)
    (practice : ∀ x, L x → R x → F x) (joy : ∀ x, F x → J x) :
    ∀ x, L x → R x → F x ∧ J x := by
  intro x l r
  have f := practice x l r
  exact ⟨f, joy x f⟩

-- SMR-017 · 程子说所学在我
theorem learnedAsOnesOwn (R I J : Prop) (own : R → I) (joy : I → J) : R → I ∧ J := by
  intro r
  exact ⟨own r, joy (own r)⟩

-- SMR-018 · 学思章所说的罔与殆
theorem studyAndReflection (L S H P W D : Prop)
    (unexamined : L → ¬ S → ¬ H) (unpractised : S → ¬ L → ¬ P)
    (lost : ¬ H → W) (uneasy : ¬ P → D) :
    (L ∧ ¬ S → W) ∧ (S ∧ ¬ L → D) := by
  exact ⟨fun h => lost (unexamined h.1 h.2), fun h => uneasy (unpractised h.1 h.2)⟩

-- SMR-019 · 知之为知之，不知为不知
theorem acknowledgeIgnorance {X : Type} (K A N : X → Prop)
    (yes : ∀ x, A x ↔ K x) (no : ∀ x, N x ↔ ¬ K x) (gap : ∃ x, ¬ K x) :
    (∃ x, N x ∧ ¬ A x) ∧ ¬ (∃ x, (A x ∧ ¬ K x) ∨ (N x ∧ K x)) := by
  obtain ⟨x, unknown⟩ := gap
  refine ⟨⟨x, (no x).mpr unknown, fun a => unknown ((yes x).mp a)⟩, ?_⟩
  rintro ⟨y, claim⟩
  rcases claim with h | h
  · exact h.2 ((yes y).mp h.1)
  · exact (no y).mp h.1 h.2

-- SMR-020 · 补传从人心有知、物各有理说起
theorem firstInstruction {P X : Type} (K : P → Prop) (H : X → Prop) (O : P → X → Prop)
    (minds : ∀ p, K p) (things : ∀ x, H x)
    (teach : ∀ p x, K p → H x → O p x) : ∀ p x, O p x := by
  exact fun p x => teach p x (minds p) (things x)

-- SMR-021 · 理有未穷，知有不尽
theorem noGap {R : Type} (E : R → Prop) (K : Prop)
    (gap : (∃ r, ¬ E r) → ¬ K) (k : K) : ∀ r, ¬ ¬ E r := by
  exact fun r missed => gap ⟨r, missed⟩ k

-- SMR-022 · 用力之久，一旦豁然贯通
theorem insightAfterInquiry {T : Type} (L : Prop) (B A M : T → Prop)
    (longWork : L → ∃ t, B t)
    (reach : ∀ t, B t → A t) (clarity : ∀ t, B t → M t) :
    L → ∃ t, B t ∧ A t ∧ M t := by
  intro l
  obtain ⟨t, b⟩ := longWork l
  exact ⟨t, b, reach t b, clarity t b⟩

-- SMR-023 · 贯通之时的物格与知至
theorem inquiryAndKnowledge {T : Type} (L : Prop) (B A M G Z : T → Prop)
    (longWork : L → ∃ t, B t) (reach : ∀ t, B t → A t) (clarity : ∀ t, B t → M t)
    (objects : ∀ t, A t → G t) (knowing : ∀ t, M t → Z t) :
    L → ∃ t, B t ∧ G t ∧ Z t := by
  intro l
  obtain ⟨t, b, a, m⟩ := insightAfterInquiry L B A M longWork reach clarity l
  exact ⟨t, b, objects t a, knowing t m⟩

-- SMR-024 · 从知尽到意可实、心可正
theorem sincerityAndRectification {S : Type} (A : S → S → Prop) (K E P : S → Prop)
    (sincere : ∀ s, K s → ∃ t, A s t ∧ E t)
    (upright : ∀ t, E t → ∃ u, A t u ∧ P u) :
    ∀ s, K s → ∃ t u, A s t ∧ E t ∧ A t u ∧ P u := by
  intro s k
  obtain ⟨t, st, e⟩ := sincere s k
  obtain ⟨u, tu, p⟩ := upright t e
  exact ⟨t, u, st, e, tu, p⟩

-- SMR-025 · 毋自欺与心之所发
theorem noUnrealIntention {I : Type} (K D : Prop) (E : I → Prop)
    (deception : K ∧ (∃ i, ¬ E i) → D) : K → ¬ D → ¬ (∃ i, ¬ E i) := by
  exact fun k honest witness => honest (deception ⟨k, witness⟩)

-- SMR-026 · 徐爱所说知当孝弟而不能行
theorem xuAiOnFilialConduct {P : Type} (R S F B : P → Prop)
    (exampleGiven : ∃ p, R p ∧ S p ∧ ¬ F p ∧ ¬ B p) :
    ¬ (∀ p, R p → F p) ∧ ¬ (∀ p, S p → B p) := by
  obtain ⟨p, r, s, nf, nb⟩ := exampleGiven
  exact ⟨fun f => nf (f p r), fun b => nb (b p s)⟩

-- SMR-027 · 已曾行孝弟，方可称知孝弟
theorem priorPracticeRequired {P : Type} (K L F B : P → Prop)
    (filial : ∀ p, K p → F p) (brotherly : ∀ p, L p → B p) :
    ∀ p, (¬ F p → ¬ K p) ∧ (¬ B p → ¬ L p) := by
  intro p
  exact ⟨fun nf k => nf (filial p k), fun nb l => nb (brotherly p l)⟩

-- SMR-028 · 晓得说孝弟的话与称知孝弟
theorem talkWithoutPractice {P : Type} (S F B K L : P → Prop)
    (filial : ∀ p, K p → F p) (brotherly : ∀ p, L p → B p) :
    ∀ p, S p ∧ ¬ F p ∧ ¬ B p → ¬ K p ∧ ¬ L p := by
  intro p onlyTalk
  have needed := priorPracticeRequired K L F B filial brotherly p
  exact ⟨needed.1 onlyTalk.2.1, needed.2 onlyTalk.2.2⟩

-- SMR-029 · 闻恶臭时已自恶了
theorem aversionOnSmelling (H D : Nat → Prop) (atOnce : ∀ t, H t → D t) :
    ¬ (∃ t u, t < u ∧ H t ∧ ¬ D t ∧ D u) := by
  rintro ⟨t, _, _, h, notYet, _⟩
  exact notYet (atOnce t h)

-- SMR-030 · 鼻塞而见臭物在前
theorem noseObstructed (N V H D K : Prop)
    (blocked : N → ¬ H) (faint : V → ¬ H → ¬ D) (unknown : ¬ H → ¬ K) :
    N → V → V ∧ ¬ H ∧ ¬ D ∧ ¬ K := by
  intro n v
  have h := blocked n
  exact ⟨v, h, faint v h, unknown h⟩

-- SMR-031 · 自痛、自寒、自饥
theorem personallyFelt {P X : Type} (a c h : X) (K E : P → X → Prop)
    (pain : ∀ p, K p a → E p a) (cold : ∀ p, K p c → E p c)
    (hunger : ∀ p, K p h → E p h) :
    ∀ p x, x = a ∨ x = c ∨ x = h → K p x → E p x := by
  intro p x kind
  rcases kind with rfl | rfl | rfl
  · exact pain p
  · exact cold p
  · exact hunger p

-- SMR-032 · 从孺子、鸟兽、草木到瓦石
theorem responsesToFourEncounters {X : Type} (a b c d : X) (V C : X → Prop)
    (child : V a → C a) (animal : V b → C b) (plant : V c → C c) (stone : V d → C d) :
    ∀ x, x = a ∨ x = b ∨ x = c ∨ x = d → V x → C x := by
  intro x kind
  rcases kind with rfl | rfl | rfl | rfl
  · exact child
  · exact animal
  · exact plant
  · exact stone

-- SMR-033 · 一体之仁与明德
theorem sharedHumaneness {P : Type} (S B R M D : P → Prop)
    (evenHere : ∀ p, S p → B p) (rooted : ∀ p, B p → R p ∧ M p)
    (called : ∀ p, R p → M p → D p) :
    ∀ p, S p → B p ∧ R p ∧ M p ∧ D p := by
  intro p s
  have b := evenHere p s
  obtain ⟨r, m⟩ := rooted p b
  exact ⟨b, r, m, called p r m⟩

-- SMR-034 · 小人之心仍能显出此仁之时
theorem careWithoutObstruction {P T : Type} (S B : P → Prop) (U V C : P → T → Prop)
    (ground : ∀ p, S p → B p) (display : ∀ p t, B p → U p t → V p t → C p t) :
    ∀ p t, S p → U p t → V p t → B p ∧ C p t := by
  intro p t s u v
  have b := ground p s
  exact ⟨b, display p t b u v⟩

-- SMR-035 · 意所在之事谓之物
theorem matterOfIntention {I X : Type} (R W : I → X → Prop)
    (directed : ∀ i, ∃ x, R i x) (called : ∀ i x, R i x → W i x) :
    ∀ i, ∃ x, R i x ∧ W i x := by
  intro i
  obtain ⟨x, r⟩ := directed i
  exact ⟨x, r, called i x r⟩

-- SMR-036 · 就其事为善去恶与物格意诚
theorem goodUndoneOrEvilUnremoved {I X : Type} (R : I → X → Prop) (G B : I → Prop)
    (A D : I → X → Prop) (W : X → Prop) (E : I → Prop)
    (undone : ∀ i x, R i x → G i → ¬ A i x → ¬ W x ∧ ¬ E i)
    (unremoved : ∀ i x, R i x → B i → ¬ D i x → ¬ W x ∧ ¬ E i) :
    ∀ i x, R i x → (G i ∧ ¬ A i x) ∨ (B i ∧ ¬ D i x) → ¬ W x ∧ ¬ E i := by
  intro i x r failure
  rcases failure with h | h
  · exact undone i x r h.1 h.2
  · exact unremoved i x r h.1 h.2

-- SMR-037 · 从通微回看思的功夫
theorem thoughtAtTheSubtle (S M U : Prop) (loss : ¬ S → ¬ M)
    (root : U → M) (u : U) : M ∧ ¬ ¬ S := by
  have m := root u
  exact ⟨m, fun ns => loss ns m⟩

-- SMR-038 · 睿与通微各在何处成为条件
theorem discernmentAndThought (S M U R : Prop) (loss : ¬ S → ¬ M)
    (root : U → M) (limit : ¬ R → ¬ U) (u : U) : ¬ ¬ S ∧ ¬ ¬ R := by
  exact ⟨(thoughtAtTheSubtle S M U loss root u).2, fun nr => limit nr u⟩

-- SMR-039 · 动静所得的明与公
theorem clarityInConduct (W V D M T G P B Q : Prop) (root : W → V ∧ D)
    (vm : V → M) (mt : M → T) (dg : D → G) (gp : G → P)
    (others : G → B) (clear : M → ¬ Q) (w : W) : (T ∧ ¬ Q) ∧ (P ∧ B) := by
  obtain ⟨⟨m,t⟩,g,p⟩ := fourAttainments W V D M T G P root vm mt dg gp w
  exact ⟨⟨t, clear m⟩, p, others g⟩

-- SMR-040 · 文章从动人到流传
theorem writingTravels {X : Type} (D B L T : X → Prop)
    (delight : ∀ x, D x → B x → L x) (carry : ∀ x, L x → T x) :
    ∀ x, D x → B x → L x ∧ T x := by
  intro x d b
  have l := delight x d b
  exact ⟨l, carry x l⟩

-- SMR-041 · 文辞传开之后的两位读者
theorem readersMayDiffer : ∃ (B L T : Prop) (R A : Bool → Prop),
    B ∧ (B → L) ∧ (L → T) ∧ T ∧ (∀ i, R i) ∧ A false ∧ ¬ A true ∧ ¬ (∀ i, R i → A i) := by
  have n : ¬ (true = false) := fun h => Bool.false_ne_true h.symm
  exact ⟨True, True, True, fun _ => True, fun i => i = false, trivial, id, id, trivial,
    fun _ => trivial, rfl, n, fun h => n (h true trivial)⟩

-- SMR-042 · 无形时离明何以不得施
theorem noFormNoSight (G L H : Prop) (seen : G → L ∧ H)
    (unseen : ¬ G → ¬ L ∧ ¬ H) (hidden : ¬ H) : ¬ G ∧ ¬ L := by
  have dispersed : ¬ G := fun g => hidden (seen g).2
  exact ⟨dispersed, (unseen dispersed).1⟩

-- SMR-043 · 气聚复散的历程与离明所及
theorem qiBeyondVisibility {W : Type} (L : W → Prop) (Q F V H G S : W → Nat → Prop)
    (gather : ∀ w, L w → ∀ t, Q w t → ∃ u, t < u ∧ F w u)
    (scatter : ∀ w, L w → ∀ u, F w u → ∃ v, u < v ∧ V w v)
    (present : ∀ w, L w → ∀ v, V w v → Q w v)
    (formless : ∀ w, L w → ∀ v, V w v → ¬ H w v)
    (seen : ∀ w v, G w v → S w v ∧ H w v)
    (unseen : ∀ w v, ¬ G w v → ¬ S w v ∧ ¬ H w v) :
    ∀ w, L w → ∀ t, Q w t → ∃ u v, t < u ∧ F w u ∧ u < v ∧ V w v ∧ Q w v ∧ ¬ G w v ∧ ¬ S w v := by
  intro w l t q
  obtain ⟨u,v,tu,f,uv,hv,remains,nh⟩ := qiAfterDispersal L Q F V H gather scatter present formless w l t q
  exact ⟨u, v, tu, f, uv, hv, remains, noFormNoSight (G w v) (S w v) (H w v) (seen w v) (unseen w v) nh⟩

-- SMR-044 · 由清说到神的中间一步
theorem clarityAndObstruction (V C B S D H : Prop) (clear : V → C) (openWay : C → ¬ B)
    (subtle : ¬ B → S) (cloudy : D → B) (form : B → H) :
    (V → S ∧ ¬ D) ∧ (D → H ∧ ¬ C) := by
  constructor
  · intro v
    have unobstructed := openWay (clear v)
    exact ⟨subtle unobstructed, fun d => unobstructed (cloudy d)⟩
  · exact fun d => ⟨form (cloudy d), fun c => openWay c (cloudy d)⟩

-- SMR-045 · 从两端的作用回看一的可见
theorem unityShownInUse (T V U : Prop) (pair : ¬ T → ¬ V)
    (use : ¬ V → ¬ U) (active : U) : ¬ ¬ V ∧ ¬ ¬ T := by
  have shown : ¬ ¬ V := fun nv => use nv active
  exact ⟨shown, fun nt => shown (pair nt)⟩

-- SMR-046 · 一的显现与一的存在
theorem hiddenUnity : ∃ T V U O : Prop, (¬ T → ¬ V) ∧ (¬ V → ¬ U) ∧
    (V → O) ∧ ¬ T ∧ O ∧ ¬ (¬ T → ¬ O) := by
  exact ⟨False, False, False, True, id, id, False.elim, id, trivial, fun h => h id trivial⟩

-- SMR-047 · 知尽时的意可实与意已实
theorem possibleStepsApart : ∃ (R : Nat → Nat → Prop) (K E P : Nat → Prop),
    (∀ s, K s → ∃ t, R s t ∧ E t) ∧ (∀ t, E t → ∃ u, R t u ∧ P u) ∧
    K 0 ∧ ¬ E 0 ∧ ¬ P 0 ∧ ∃ t u, R 0 t ∧ E t ∧ R t u ∧ P u := by
  let R := fun (s t : Nat) => t = s + 1
  let K := fun s : Nat => s = 0
  let E := fun s : Nat => s = 1
  let P := fun s : Nat => s = 2
  have first : ∀ s, K s → ∃ t, R s t ∧ E t := by
    intro s h
    exact ⟨1, congrArg Nat.succ (Eq.symm h), rfl⟩
  have nextStep : ∀ t, E t → ∃ u, R t u ∧ P u := by
    intro t h
    exact ⟨2, congrArg Nat.succ (Eq.symm h), rfl⟩
  exact ⟨R, K, E, P, first, nextStep, rfl, Nat.zero_ne_add_one 0, Nat.zero_ne_add_one 1,
    sincerityAndRectification R K E P first nextStep 0 rfl⟩

-- SMR-048 · 独知之处的实与不实
theorem aloneWithAnIntention {I : Type} (K D : Prop) (E S O : I → Prop)
    (deception : K ∧ (∃ i, ¬ E i) → D) (k : K) (honest : ¬ D)
    (privateCase : ∃ i, S i ∧ ¬ O i) : ∃ i, S i ∧ ¬ O i ∧ ¬ ¬ E i := by
  obtain ⟨i, known, unseen⟩ := privateCase
  exact ⟨i, known, unseen, fun n => noUnrealIntention K D E deception k honest ⟨i,n⟩⟩

-- SMR-049 · 掩恶之举透露的所知
theorem concealmentDisclosesKnowledge {I : Type} (B C E : I → Prop) (K D : Prop)
    (shows : ∀ i, B i → C i → K) (failure : ∀ i, B i → ¬ E i)
    (deception : K ∧ (∃ i, ¬ E i) → D) (caseInPoint : ∃ i, B i ∧ C i) : K ∧ D := by
  obtain ⟨i, b, c⟩ := caseInPoint
  have known := shows i b c
  exact ⟨known, deception ⟨known, i, failure i b⟩⟩

-- SMR-050 · 朱注在有情与失正之间补入的察
theorem emotionAndAttention : ∃ F C D M : Bool → Prop,
    (∀ i, F i → ¬ C i → D i) ∧ (∀ i, D i → M i) ∧
    F false ∧ C false ∧ ¬ M false ∧ F true ∧ ¬ C true ∧ M true ∧ ¬ (∀ i, F i → M i) := by
  let C := fun i : Bool => i = false
  have nc : ¬ C true := fun h => Bool.false_ne_true h.symm
  exact ⟨fun _ => True, C, fun i => ¬ C i, fun i => ¬ C i, fun _ _ h => h,
    fun _ h => h, trivial, rfl, fun h => h rfl, trivial, nc, nc, fun h => h false trivial rfl⟩

-- SMR-051 · 偏于所亲怎样影响齐家
theorem partialityAtHome {X : Type} (F J B : X → Prop) (S H : Prop)
    (bias : ∀ x, F x → ¬ J x → B x ∧ ¬ S) (home : ¬ S → ¬ H)
    (unexamined : ∃ x, F x ∧ ¬ J x) : (∃ x, F x ∧ B x) ∧ ¬ H := by
  obtain ⟨x, f, nj⟩ := unexamined
  obtain ⟨b, ns⟩ := bias x f nj
  exact ⟨⟨x, f, b⟩, home ns⟩

-- SMR-052 · 从孝之明德回读亲及天下人之父
theorem filialConcernExtends {X : Type} (f : X) (F C : X → Prop) (U H : Prop)
    (father : F f) (reach : U → ∀ x, F x → C x) (filial : H → U) (h : H) :
    U ∧ C f ∧ ∀ x, F x → C x := by
  have u := filial h
  have allFathers := reach u
  exact ⟨u, allFathers f father, allFathers⟩

-- SMR-053 · 心安以后所虑的每一件事
theorem attentionInDailyLife {X : Type} (J A : Prop) (N S L C : X → Prop)
    (settle : J → A) (notice : ∀ x, A → N x ∨ S x → L x)
    (consider : ∀ x, L x → C x) (still : J) :
    A ∧ ∀ x, N x ∨ S x → L x ∧ C x := by
  have peace := settle still
  refine ⟨peace, ?_⟩
  intro x event
  have observed := notice x peace event
  exact ⟨observed, consider x observed⟩

-- SMR-054 · 树干与树梢同属一木
theorem oneTree {X Y : Type} (f : X → Y) (B M : X → Y → Prop) (a b : X)
    (root : ∀ x z, B x z → f x = z) (tip : ∀ y z, M y z → f y = z) :
    ((∃ z, B a z ∧ M b z) → f a = f b) ∧
    (f a ≠ f b → ¬ (∃ z, B a z ∧ M b z)) := by
  have same : (∃ z, B a z ∧ M b z) → f a = f b := by
    rintro ⟨z, base, endPoint⟩
    exact (root a z base).trans (tip b z endPoint).symm
  exact ⟨same, fun apart pair => apart (same pair)⟩

-- SMR-055 · 意已诚时可以指明的那件事
theorem sincereInThisMatter {I X : Type} (R O : I → X → Prop) (G B : I → Prop)
    (A D : I → X → Prop) (W : X → Prop) (E : I → Prop)
    (directed : ∀ i, ∃ x, R i x) (called : ∀ i x, R i x → O i x)
    (undone : ∀ i x, R i x → G i → ¬ A i x → ¬ W x ∧ ¬ E i)
    (unremoved : ∀ i x, R i x → B i → ¬ D i x → ¬ W x ∧ ¬ E i) :
    ∀ i, E i → ∃ x, R i x ∧ O i x ∧ (G i → ¬ ¬ A i x) ∧ (B i → ¬ ¬ D i x) := by
  intro i e
  obtain ⟨x, r, o⟩ := matterOfIntention R O directed called i
  have fails := goodUndoneOrEvilUnremoved R G B A D W E undone unremoved i x r
  exact ⟨x, r, o, fun g na => (fails (.inl ⟨g, na⟩)).2 e,
    fun b nd => (fails (.inr ⟨b, nd⟩)).2 e⟩

-- SMR-056 · 从实为实去无不尽到意诚
theorem fulfilledInEveryMatter {X : Type} (G B A D W : X → Prop) (Z Q H E : Prop)
    (fulfilled : (∀ x, G x → A x) → (∀ x, B x → D x) → (∀ x, W x) ∧ Z)
    (content : Z → Q) (honest : Q → H) (sincere : H → E)
    (good : ∀ x, G x → A x) (bad : ∀ x, B x → D x) :
    (∀ x, W x) ∧ Z ∧ Q ∧ H ∧ E := by
  obtain ⟨allDone, z⟩ := fulfilled good bad
  have q := content z
  have h := honest q
  exact ⟨allDone, z, q, h, sincere h⟩

end Roundtrip.SongMing
