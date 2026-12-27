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

end Roundtrip.SongMing
