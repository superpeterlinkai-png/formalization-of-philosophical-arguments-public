/-! 《論語》二十篇 · 选章
See catalog/texts/Analects.md for sources, scope and back-translations. -/
namespace Roundtrip.Analects

-- LYU-001 · 學而第一 一之一 · 所学的事与「時習之」
theorem whatWasLearnedAndPractised (X : Type) (L P : X → Prop) (Y : Prop) :
    (∀ x, L x → P x → Y) ↔ ((∃ x, L x ∧ P x) → Y) := by
  constructor
  · rintro rule ⟨x, l, p⟩
    exact rule x l p
  · intro fromOne x l p
    exact fromOne ⟨x, l, p⟩

-- LYU-002 · 學而第一 一之二 · 有子说孝弟而好犯上者鲜
theorem fewWhoFavourDisorder (P : Type) (F U R : P → Prop)
    (few : (P → Prop) → Prop)
    (smaller : ∀ A B : P → Prop, (∀ p, A p → B p) → few B → few A)
    (first : few (fun p => F p ∧ U p))
    (second : ¬ ∃ p, ¬ U p ∧ R p) :
    (∀ p, F p ∧ R p → F p ∧ U p) ∧ few (fun p => F p ∧ R p) := by
  have included : ∀ p, F p ∧ R p → F p ∧ U p := by
    rintro p ⟨f, r⟩
    exact ⟨f, Classical.byContradiction fun n => second ⟨p, n, r⟩⟩
  exact ⟨included, smaller _ _ included first⟩

-- LYU-003 · 爲政第二 二之十五 · 学而不思与思而不学
theorem twoWarningsAboutLearning (L S W D : Prop) :
    ((L ∧ ¬ S → W) ∧ (S ∧ ¬ L → D)) ↔
    ((L → ¬ W → S) ∧ (S → ¬ D → L)) := by
  constructor
  · rintro ⟨w, d⟩
    exact ⟨fun l nw => Classical.byContradiction fun ns => nw (w ⟨l, ns⟩),
           fun s nd => Classical.byContradiction fun nl => nd (d ⟨s, nl⟩)⟩
  · rintro ⟨s, l⟩
    exact ⟨fun p => Classical.byContradiction fun nw => p.2 (s p.1 nw),
           fun p => Classical.byContradiction fun nd => p.2 (l p.1 nd)⟩

-- LYU-004 · 爲政第二 二之十七 · 孔子教由认取所知与不知
theorem acknowledgingKnowledge (X : Type) (K A N : X → Prop)
    (yes : ∀ x, K x → A x)
    (no : ∀ x, ¬ K x → N x)
    (exclusive : ∀ x, A x → ¬ N x) :
    ∀ x, (A x ↔ K x) ∧ (N x ↔ ¬ K x) := by
  intro x
  exact ⟨⟨fun a => Classical.byContradiction fun n => exclusive x a (no x n), yes x⟩,
         ⟨fun n k => exclusive x (yes x k) n, no x⟩⟩

-- LYU-005 · 八佾第三 三之三 · 「人而不仁」的两问
theorem ritesAndMusicWithoutRen (R L M : Prop) :
    ((¬ R → ¬ L) ∧ (¬ R → ¬ M)) ↔ (¬ R → ¬ (L ∨ M)) := by
  constructor
  · rintro ⟨rites, music⟩ n act
    exact act.elim (rites n) (music n)
  · intro both
    exact ⟨fun n l => both n (.inl l), fun n m => both n (.inr m)⟩

-- LYU-006 · 八佾第三 三之十二 · 「吾不與祭」与亲自参祭
theorem sacrificeForMe (P E : Type) (k : P)
    (held : E → Prop) (join count : P → E → Prop)
    (saying : ∀ e, held e → ¬ join k e → ¬ count k e) :
    ∀ e, held e → count k e → join k e := by
  intro e h c
  exact Classical.byContradiction fun n => saying e h n c

-- LYU-007 · 里仁第四 四之五 · 所欲的富贵与取得之道
theorem choosingToStay (X : Type) (F W D S : X → Prop)
    (desired : ∀ x, F x → W x)
    (refuse : ∀ x, F x → ¬ D x → ¬ S x) :
    ∀ x, F x → W x ∧ (S x → D x) := by
  intro x f
  exact ⟨desired x f, fun s => Classical.byContradiction fun n => refuse x f n s⟩

-- LYU-008 · 里仁第四 四之十七 · 见贤思齐与见不贤自省
theorem responsesToThoseSeen (P : Type) (S V B E I : P → Prop) :
    ((∀ p, S p ∧ V p → E p) ∧ (∀ p, S p ∧ B p → I p)) ↔
    (∀ p, S p → (V p → E p) ∧ (B p → I p)) := by
  constructor
  · rintro ⟨emulate, examine⟩ p s
    exact ⟨fun v => emulate p ⟨s, v⟩, fun b => examine p ⟨s, b⟩⟩
  · intro h
    exact ⟨fun p s => (h p s.1).1 s.2, fun p s => (h p s.1).2 s.2⟩

-- LYU-009 · 公冶長第五 五之八 · 孟武伯问仁与三位弟子所能任的事
theorem namesAndTasks (P : Type) (student : Fin 3 → P)
    (suitable : P → Fin 3 → Prop) (openRen : P → Prop)
    (you : suitable (student 0) 0 ∧ openRen (student 0))
    (qiu : suitable (student 1) 1 ∧ openRen (student 1))
    (chi : suitable (student 2) 2 ∧ openRen (student 2)) :
    ∀ i, suitable (student i) i ∧ openRen (student i) := by
  intro i
  match i with
  | ⟨0, _⟩ => exact you
  | ⟨1, _⟩ => exact qiu
  | ⟨2, _⟩ => exact chi
  | ⟨n+3, h⟩ => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 n) h)

-- LYU-010 · 公冶長第五 五之十二 · 子贡的「我不欲」与「吾亦欲」
theorem zigongsWishes (P : Type) (a : P) (U W : P → P → Prop) :
    ((∀ b, b ≠ a → U b a) ∧ (∀ c, c ≠ a → W a c)) ↔
    (∀ b, b ≠ a → U b a ∧ W a b) := by
  constructor
  · rintro ⟨receive, give⟩ b other
    exact ⟨receive b other, give b other⟩
  · intro both
    exact ⟨fun b h => (both b h).1, fun c h => (both c h).2⟩

-- LYU-011 · 雍也第六 六之二 · 颜回的好学与「今也則亡」
theorem huiAndTheLiving (P : Type) (h : P) (L A B N H : P → Prop)
    (hui : L h ∧ ¬ A h ∧ ¬ B h ∧ ¬ N h)
    (now : ¬ ∃ p, N p ∧ L p)
    (report : ¬ ∃ p, N p ∧ H p) :
    (∃ p, L p ∧ ¬ A p ∧ ¬ B p ∧ ¬ N p) ∧
    (∀ p, N p → p ≠ h ∧ ¬ L p ∧ ¬ H p) := by
  refine ⟨⟨h, hui⟩, ?_⟩
  intro p n
  exact ⟨fun eq => hui.2.2.2 (eq ▸ n), fun l => now ⟨p, n, l⟩,
         fun heard => report ⟨p, n, heard⟩⟩

-- LYU-012 · 雍也第六 六之二八 · 子贡问仁与己欲立、己欲达
theorem helpingOthersInTheSameAim (X : Type) (li da : X)
    (R : Prop) (W H : X → Prop) :
    ((R ∧ W li → H li) ∧ (R ∧ W da → H da)) ↔
    (∀ x, x = li ∨ x = da → R → W x → H x) := by
  constructor
  · rintro ⟨stand, reach⟩ x (rfl | rfl) r w
    · exact stand ⟨r, w⟩
    · exact reach ⟨r, w⟩
  · intro both
    exact ⟨fun h => both li (.inl rfl) h.1 h.2,
           fun h => both da (.inr rfl) h.1 h.2⟩

-- LYU-013 · 述而第七 七之八 · 举一隅以后再告的时机
theorem furtherInstruction (E : Type) (G T R : E → Prop) :
    (∀ e, G e → ¬ T e → ¬ R e) ↔ (∀ e, G e → R e → T e) := by
  constructor
  · intro limit e g r
    exact Classical.byContradiction fun n => limit e g n r
  · intro needed e g n r
    exact n (needed e g r)

-- LYU-014 · 述而第七 七之二一 · 三人行中的择善与改过
theorem aTeacherOnTheWay (X : Type) (S : Fin 2 → X → Prop)
    (G B F C : X → Prop) (T : Fin 2 → Prop)
    (seen : ∃ i x, S i x ∧ (G x ∨ B x))
    (follow : ∀ i x, S i x → G x → F x)
    (amend : ∀ i x, S i x → B x → C x)
    (lesson : ∀ i x, S i x → F x ∨ C x → T i) :
    ∃ i x, S i x ∧ (F x ∨ C x) ∧ T i := by
  obtain ⟨i, x, s, g | b⟩ := seen
  · have h : F x ∨ C x := .inl (follow i x s g)
    exact ⟨i, x, s, h, lesson i x s h⟩
  · have h : F x ∨ C x := .inr (amend i x s b)
    exact ⟨i, x, s, h, lesson i x s h⟩

-- LYU-015 · 泰伯第八 八之二 · 勇而无礼、直而无礼
theorem ritualConstraint (B S L D J : Prop)
    (courage : B ∧ ¬ L → D)
    (candor : S ∧ ¬ L → J) :
    (B ∧ ¬ D) ∨ (S ∧ ¬ J) → L := by
  intro h
  apply Classical.byContradiction
  intro n
  exact h.elim (fun b => b.2 (courage ⟨b.1,n⟩)) (fun s => s.2 (candor ⟨s.1,n⟩))

-- LYU-016 · 泰伯第八 八之七 · 曾子说士的任重与道远
theorem theScholarsBurden (R E H F M : Prop)
    (burden : R → H)
    (span : E → F)
    (demand : H ∧ F → M) :
    R ∧ E → H ∧ F ∧ M := by
  intro p
  have h := burden p.1
  have f := span p.2
  exact ⟨h,f,demand ⟨h,f⟩⟩

-- LYU-017 · 子罕第九 九之十九 · 为山还欠一篑，平地才覆一篑
theorem twoBaskets (E : Type) (m g : E) (n add : E → Nat) (goal : Nat)
    (progress : E → Prop) (step : ∀ e, progress e ↔ n e < n e + add e)
    (oneShort : n m + 1 = goal) (stop : add m = 0)
    (level : n g = 0) (tip : add g = 1) :
    (n m + add m < goal ∧ ¬ progress m) ∧ (n g + add g = 1 ∧ progress g) := by
  rw [step m, step g, stop, level, tip, ← oneShort]
  exact ⟨⟨Nat.lt_succ_self _, Nat.lt_irrefl _⟩, rfl, Nat.lt_succ_self 0⟩

-- LYU-018 · 子罕第九 九之二八 · 岁寒才知松柏后凋
theorem lateWithering (s p : Nat) (cold : Nat → Prop) (season : cold s) :
    s < p ↔ ∃ t, cold t ∧ s ≤ t ∧ t < p := by
  constructor
  · intro later
    exact ⟨s, season, Nat.le_refl s, later⟩
  · rintro ⟨t, _, fallen, green⟩
    exact Nat.lt_of_le_of_lt fallen green

-- LYU-019 · 鄉黨第十 十之一 · 乡党中的「似」与在朝的「謹」
theorem mannerOfSpeaking (P X : Type) (k : P) (h c : X) (S E M : P → X → Prop)
    (village : S k h)
    (court : E k c ∧ M k c) :
    ∃ p, S p h ∧ E p c ∧ M p c := by
  exact ⟨k, village, court⟩

-- LYU-020 · 鄉黨第十 十之十一 · 拜受康子所馈之药
theorem receivingKangzisMedicine (X : Type) (m : X) (A U T : X → Prop)
    (accepted : A m)
    (unfamiliar : U m)
    (explanation : U m → ¬ T m) :
    A m ∧ U m ∧ ¬ T m := by
  exact ⟨accepted, unfamiliar, explanation unfamiliar⟩

-- LYU-021 · 先進第十一 十一之十一 · 季路问事鬼神与问死
theorem priorConditions (H G L D : Prop)
    (service : ¬ H → ¬ G)
    (knowledge : ¬ L → ¬ D) :
    (G → H) ∧ (D → L) := by
  exact ⟨fun g => Classical.byContradiction fun n => service n g,
         fun d => Classical.byContradiction fun n => knowledge n d⟩

-- LYU-022 · 先進第十一 十一之二一 · 「聞斯行諸」与进求、退由
theorem urgeAndCheck (P : Type) (q y : P) (R B A C : P → Prop)
    (qiu : R q) (you : B y)
    (advance : R q → A q) (hold : B y → C y)
    (different : C y → ¬ A y) :
    A q ∧ C y ∧ ¬ A y := by
  exact ⟨advance qiu, hold you, different (hold you)⟩

-- LYU-023 · 顏淵第十二 十二之一 · 颜渊问仁与四勿
theorem scopeOfFour (X : Type) (N F D : Fin 4 → X → Prop) (K R : Prop)
    (ban : ∀ m x, N m x → F m x)
    (observe : ∀ m x, F m x → ¬ D m x) :
    (∀ m x, D m x → ¬ N m x) ∧
    (((∀ m x, D m x → ¬ N m x) → K) → (K → R) → R) := by
  have h : ∀ m x, D m x → ¬ N m x :=
    fun m x d n => observe m x (ban m x n) d
  exact ⟨h, fun sufficient humanity => humanity (sufficient h)⟩

-- LYU-024 · 顏淵第十二 十二之二 · 仲弓问仁与「勿施於人」
theorem refrainFromImposition (P X : Type) (a : P) (U : P → X → Prop) (F D : P → P → X → Prop)
    (precept : ∀ b x, b ≠ a → U a x → F a b x)
    (observe : ∀ b x, F a b x → ¬ D a b x) :
    ¬ ∃ b x, b ≠ a ∧ U a x ∧ D a b x := by
  rintro ⟨b,x,other,unwanted,did⟩
  exact observe b x (precept b x other unwanted) did

-- LYU-025 · 子路第十三 十三之三 · 由名不正到民无所措手足
theorem namesToConduct (N W A L P D : Prop)
    (speech : ¬ N → ¬ W)
    (affairs : ¬ W → ¬ A)
    (rites : ¬ A → ¬ L)
    (penalties : ¬ L → ¬ P)
    (people : ¬ P → D) :
    ¬ N → ¬ W ∧ ¬ A ∧ ¬ L ∧ ¬ P ∧ D := by
  intro n
  have w := speech n
  have a := affairs w
  have l := rites a
  have p := penalties l
  exact ⟨w,a,l,p,people p⟩

-- LYU-026 · 子路第十三 十三之三 · 正名章中民有所措手足的条件
theorem conditionsForThePeople (N W A L P D : Prop)
    (speech : ¬ N → ¬ W)
    (affairs : ¬ W → ¬ A)
    (rites : ¬ A → ¬ L)
    (penalties : ¬ L → ¬ P)
    (people : ¬ P → D) :
    ¬ D → P ∧ L ∧ A ∧ W ∧ N := by
  intro stable
  have p : P := Classical.byContradiction fun n => stable (people n)
  have l : L := Classical.byContradiction fun n => penalties n p
  have a : A := Classical.byContradiction fun n => rites n l
  have w : W := Classical.byContradiction fun n => affairs n a
  have z : N := Classical.byContradiction fun n =>
    stable (namesToConduct N W A L P D speech affairs rites penalties people n).2.2.2.2
  exact ⟨p, l, a, w, z⟩

-- LYU-027 · 憲問第十四 十四之三六 · 报怨用「德」与用「直」的两种读法
theorem respondingToResentment (C X : Type) (r b : C) (d z : X) (f g : C → X)
    (distinct : d ≠ z)
    (main : f r = d ∧ f b = d)
    (other : g r = z ∧ g b = d) :
    f r = f b ∧ g r ≠ g b ∧ f r ≠ g r ∧ f b = g b := by
  refine ⟨main.1.trans main.2.symm, ?_, ?_, main.2.trans other.2.symm⟩
  · exact fun eq => distinct (other.2.symm.trans (eq.symm.trans other.1))
  · exact fun eq => distinct (main.1.symm.trans (eq.trans other.1))

-- LYU-028 · 憲問第十四 十四之四一 · 晨门以「知其不可而爲之」辨人
theorem descriptionAtTheGate (P : Type) (k : P) (C K A : P → Prop)
    (named : C k)
    (reference : ∀ p, C p → p = k) :
    (∃ p, C p ∧ K p ∧ A p) ↔ K k ∧ A k := by
  constructor
  · rintro ⟨p, c, know, act⟩
    exact reference p c ▸ And.intro know act
  · intro portrait
    exact ⟨k, named, portrait⟩

-- LYU-029 · 衞靈公第十五 十五之二二 · 举人与废言各自所凭
theorem groundsForEach (P W : Type) (said : P → W → Prop)
    (raise : P → Prop) (discard : W → Prop) (speechOnly personOnly : P → W → Prop)
    (people : ∀ p w, said p w → ¬ (raise p ∧ speechOnly p w))
    (words : ∀ p w, said p w → ¬ (discard w ∧ personOnly p w)) :
    ∀ p w, said p w → (raise p → ¬ speechOnly p w) ∧ (discard w → ¬ personOnly p w) := by
  intro p w s
  exact ⟨fun h a => people p w s ⟨h, a⟩, fun h a => words p w s ⟨h, a⟩⟩

-- LYU-030 · 衞靈公第十五 十五之二三 · 子贡问终身可行的一言
theorem throughoutLife (P X T : Type) (a : P) (U : T → P → X → Prop) (F D : T → P → P → X → Prop)
    (precept : ∀ t b x, b ≠ a → U t a x → F t a b x)
    (observe : ∀ t b x, F t a b x → ¬ D t a b x) :
    ¬ ∃ t b x, b ≠ a ∧ U t a x ∧ D t a b x := by
  rintro ⟨t,violation⟩
  exact refrainFromImposition P X a (U t) (F t) (D t) (precept t) (observe t) violation

-- LYU-031 · 季氏第十六 十六之四 · 益友三种与损友三种
theorem friendships (X : Type) (D T K P S N B H : X → Prop) :
    ((∀ x, D x ∨ T x ∨ K x → B x) ∧ (∀ x, P x ∨ S x ∨ N x → H x)) ↔
    ((∀ x, D x → B x) ∧ (∀ x, T x → B x) ∧ (∀ x, K x → B x)) ∧
    ((∀ x, P x → H x) ∧ (∀ x, S x → H x) ∧ (∀ x, N x → H x)) := by
  constructor
  · rintro ⟨b, h⟩
    exact ⟨⟨fun x d => b x (.inl d), fun x t => b x (.inr (.inl t)),
            fun x k => b x (.inr (.inr k))⟩,
           ⟨fun x p => h x (.inl p), fun x s => h x (.inr (.inl s)),
            fun x n => h x (.inr (.inr n))⟩⟩
  · rintro ⟨⟨d, t, k⟩, ⟨p, s, n⟩⟩
    exact ⟨fun x h => h.elim (d x) (fun l => l.elim (t x) (k x)),
           fun x h => h.elim (p x) (fun l => l.elim (s x) (n x))⟩

-- LYU-032 · 季氏第十六 十六之十三 · 伯鱼过庭所闻的诗与礼
theorem courtInstruction (P L S T : Prop)
    (poetry : ¬ P → ¬ S)
    (rites : ¬ L → ¬ T) :
    (S → P) ∧ (T → L) ∧ (S ∧ T → P ∧ L) := by
  have both := priorConditions P S L T poetry rites
  exact ⟨both.1,both.2,fun h => ⟨both.1 h.1,both.2 h.2⟩⟩

-- LYU-033 · 陽貨第十七 十七之二 · 就性相近，就习相远
theorem natureAndPractice (P N H : Type) (n : P → N) (h : P → H)
    (near : N → N → Prop) (far : H → H → Prop) (a b : P)
    (byNature : near (n a) (n b)) (byPractice : far (h a) (h b))
    (apart : ∀ x, ¬ far x x) :
    near (n a) (n b) ∧ h a ≠ h b := by
  refine ⟨byNature, ?_⟩
  intro e
  rw [e] at byPractice
  exact apart _ byPractice

-- LYU-034 · 陽貨第十七 十七之八 · 孔子给仲由讲六言六蔽
theorem sixObscurations (V B : Fin 6 → Prop) (H : Prop) :
    ((∀ i, V i ∧ ¬ H → B i) ↔ (¬ H → ∀ i, V i → B i)) ∧ ((∀ i, V i ∧ ¬ H → B i) → (∃ i, V i ∧ ¬ B i) → H) := by
  constructor
  · exact ⟨fun h n i v => h i ⟨v,n⟩,fun h i p => h p.2 i p.1⟩
  · rintro rule ⟨i,v,safe⟩
    exact Classical.byContradiction fun n => safe (rule i ⟨v,n⟩)

-- LYU-035 · 微子第十八 十八之一 · 微子、箕子、比干与「殷有三仁」
theorem threeRenOfYin (P : Type) (w j b : P) (R L S D : P → Prop)
    (distinct : w ≠ j ∧ w ≠ b ∧ j ≠ b)
    (account : L w ∧ S j ∧ D b)
    (judgment : R w ∧ R j ∧ R b) :
    ∃ x y z, (x ≠ y ∧ x ≠ z ∧ y ≠ z) ∧ (R x ∧ L x) ∧ (R y ∧ S y) ∧ (R z ∧ D z) := by
  exact ⟨w, j, b, distinct, ⟨judgment.1, account.1⟩,
         ⟨judgment.2.1, account.2.1⟩, ⟨judgment.2.2, account.2.2⟩⟩

-- LYU-036 · 微子第十八 十八之七 · 子路论长幼之节与君子之仕
theorem dutiesAndService (L D I S Y K : Prop)
    (elders : L) (analogy : L → D) (withdrawal : ¬ S → ¬ I)
    (aim : S → Y) (known : K) :
    D ∧ K ∧ (I → S ∧ Y) := by
  refine ⟨analogy elders, known, ?_⟩
  intro i
  have s : S := Classical.byContradiction fun n => withdrawal n i
  exact ⟨s, aim s⟩

-- LYU-037 · 子張第十九 十九之五 · 子夏论日知与月无忘
theorem dailyAndMonthly (D M X : Type) (G : D → X → Prop) (C R : M → X → Prop) (L : Prop)
    (criterion : (∀ d, ∃ x, G d x) → (∀ m x, C m x → R m x) → L)
    (daily : ∀ d, ∃ x, G d x)
    (noLoss : ¬ ∃ m x, C m x ∧ ¬ R m x) :
    L := by
  apply criterion daily
  intro m x can
  exact Classical.byContradiction fun n => noLoss ⟨m,x,can,n⟩

-- LYU-038 · 子張第十九 十九之十 · 子夏说信而后劳民、信而后谏
theorem priorTrust (P : Type) (recipient : Fin 2 → P) (trust : P → Fin 2 → Prop)
    (O A : Fin 2 → Prop) (J : P → Fin 2 → Prop)
    (order : ∀ i, O i → trust (recipient i) i)
    (reaction : ∀ i, A i → ¬ trust (recipient i) i → J (recipient i) i) :
    ∀ i, A i → ¬ trust (recipient i) i → ¬ O i ∧ J (recipient i) i := by
  intro i a n
  exact ⟨fun o => n (order i o), reaction i a n⟩

-- LYU-039 · 堯曰第二十 二十之二 · 子张问从政与「不教而殺」
theorem instructionAndPunishment (X : Type) (T K C : X → Prop) (F : Prop)
    (cruelty : ∀ x, ¬ T x ∧ K x → C x)
    (exclude : F → ∀ x, ¬ C x) :
    F → ∀ x, K x → T x := by
  intro f x k
  exact Classical.byContradiction fun n => exclude f x (cruelty x ⟨n,k⟩)

-- LYU-040 · 堯曰第二十 二十之三 · 知命、知礼与知言
theorem learningAndKnowingRites (M J R T W K L : Prop)
    (destiny : ¬ M → ¬ J)
    (rites : ¬ R → ¬ T)
    (words : ¬ W → ¬ K)
    (study : ¬ L → ¬ T) :
    (J → M) ∧ (T → L ∧ R) ∧ (K → W) := by
  have first := priorConditions M J R T destiny rites
  have second := priorConditions W K L T words study
  exact ⟨first.1,fun t => ⟨second.2 t,first.2 t⟩,second.1⟩

-- LYU-041 · 學而第一 一之三 · 「鲜矣仁」的分量
theorem scarcityAndAbsence (k : Nat) :
    ∃ a b : Nat, 0 < a ∧ k * a < b ∧ a ≠ 0 := by
  refine ⟨1, k+1, by decide, ?_, by decide⟩
  simpa only [Nat.mul_one] using (Nat.lt_succ_self k)

-- LYU-042 · 學而第一 一之四 · 曾子每日所省的三件事
theorem dailyReview (D : Type) (Z X L : D → Prop) (Q : D → Prop → Prop)
    (review : ∀ d, Q d (Z d) ∧ Q d (X d) ∧ Q d (L d)) :
    ∀ d, Z d ∨ X d ∨ L d → ∃ p : Prop, Q d p ∧ p := by
  intro d failure
  obtain ⟨z,x,l⟩ := review d
  rcases failure with a | b | c
  · exact ⟨_,z,a⟩
  · exact ⟨_,x,b⟩
  · exact ⟨_,l,c⟩

-- LYU-043 · 學而第一 一之五 · 一次失时的征役
theorem leviesInSeason (E : Type) (U T : E → Prop) (G : Prop)
    (season : G → ∀ e, U e → T e) :
    (∃ e, U e ∧ ¬ T e) → ¬ G := by
  rintro ⟨e,u,n⟩ g
  exact n (season g e u)

-- LYU-044 · 學而第一 一之六 · 行有余力时的学文之责
theorem spareEnergy (A S W : Prop)
    (done : A)
    (rule : A ∧ S → W) :
    (¬ W → ¬ S) ∧ ∃ s w : Prop, (A ∧ s → w) ∧ ¬ s ∧ w := by
  exact ⟨fun n spare => n (rule ⟨done,spare⟩),False,True,fun _ => trivial,id,trivial⟩

-- LYU-045 · 學而第一 一之七 · 子夏据以肯定一个人学过的四项表现
theorem zixiasAssessment (P : Type) (V F R T N J : P → Prop)
    (criteria : ∀ p, V p ∧ F p ∧ R p ∧ T p → J p) :
    (∃ p, (V p ∧ F p ∧ R p ∧ T p) ∧ N p) → ¬ ∀ p, N p → ¬ J p := by
  rintro ⟨p,acts,report⟩ exclude
  exact exclude p report (criteria p acts)

-- LYU-046 · 學而第一 一之八 · 「勿惮改」落在已犯的过失上
theorem notFearingAmendment (X : Type) (M H C : X → Prop)
    (resolve : ∀ x, M x → ¬ H x) :
    ((∀ x, M x → ¬ H x → C x) → ∀ x, M x → C x) ∧ ∃ m h c : Prop, (m → ¬ h) ∧ m ∧ ¬ h ∧ ¬ c := by
  exact ⟨fun act x m => act x m (resolve x m),True,False,False,fun _ => id,trivial,id,id⟩

-- LYU-047 · 學而第一 一之九 · 慎终与追远合在一起的效力
theorem careForTheDeparted (S R H : Prop)
    (effect : S ∧ R → H)
    (lack : ¬ H) :
    ¬ (S ∧ R) ∧ (S → ¬ R) ∧ (R → ¬ S) := by
  have missing : ¬ (S ∧ R) := fun both => lack (effect both)
  exact ⟨missing,fun s r => missing ⟨s,r⟩,fun r s => missing ⟨s,r⟩⟩

-- LYU-048 · 學而第一 一之十 · 子贡怎样回答夫子闻政的由来
theorem hearingAboutGovernment :
    ∃ V H Q : Bool → Prop, (∀ x, V x → H x) ∧ (V false ∧ H false ∧ Q false) ∧ (V true ∧ H true ∧ ¬ Q true) := by
  exact ⟨fun _ => True, fun _ => True, fun x => x = false, fun _ h => h,
    ⟨trivial, trivial, rfl⟩, trivial, trivial, fun h => Bool.false_ne_true h.symm⟩

-- LYU-049 · 學而第一 一之十一 · 三年之内父道的连续性
theorem throughoutThreeYears (T : Type) (C : T → Prop) (F : Prop)
    (criterion : (∀ t, ¬ C t) → F) :
    (¬ (∃ t, C t) → F) ∧ (¬ F → ∃ t, C t) := by
  have enough : ¬ (∃ t, C t) → F := fun n => criterion fun t c => n ⟨t,c⟩
  exact ⟨enough, fun no => Classical.byContradiction fun n => no (enough n)⟩

-- LYU-050 · 學而第一 一之十二 · 求和时礼的节制
theorem measureInSeekingHarmony (H L P : Prop)
    (limit : H → ¬ L → ¬ P) :
    H → P → L := by
  intro h p
  exact Classical.byContradiction fun n => limit h n p

-- LYU-051 · 學而第一 一之十三 · 许下的这一句话能否践履
theorem keepingThisPromise (X : Type) (Y K D : X → Prop)
    (fit : ∀ x, Y x → K x)
    (openCase : ∃ x, Y x ∧ ¬ D x) :
    (∃ x, K x ∧ ¬ D x) ∧ ¬ (∀ x, Y x → D x) := by
  obtain ⟨x,y,n⟩ := openCase
  exact ⟨⟨x,fit x y,n⟩,fun all => n (all x y)⟩

-- LYU-052 · 學而第一 一之十四 · 就有道者求正的这一环
theorem seekingCorrection (P : Type) (D R : P → Prop) (A L : Prop)
    (mark : A → ∀ p, D p → R p → L) :
    A → (∃ p, D p ∧ R p) → L := by
  intro a
  exact (whatWasLearnedAndPractised P D R L).mp (mark a)

-- LYU-053 · 學而第一 一之十五 · 子贡从「可也」听出尚可进益
theorem acceptableAndSurpassable (X : Type) (a b : X) (K : X → Prop) (B : X → X → Prop)
    (accepted : K a)
    (comparison : B b a)
    (strict : ∀ x, ¬ B x x) :
    a ≠ b ∧ ∃ x, K x ∧ ∃ y, B y x := by
  refine ⟨?_,a,accepted,b,comparison⟩
  intro eq
  exact strict b (eq ▸ comparison)

-- LYU-054 · 學而第一 一之十六 · 两次「不知」中谁在知人
theorem directionOfConcern (P : Type) (i j : P) (W : P → P → Prop)
    (release : ¬ W j i)
    (attend : W i j) :
    i ≠ j ∧ ¬ (∀ x y, W x y → W y x) := by
  refine ⟨?_,fun symmetric => release (symmetric i j attend)⟩
  intro eq
  subst j
  exact release attend

-- LYU-055 · 爲政第二 二之一 · 众星所拱的同一北辰
theorem towardThePole (S P : Type) (b : S) (k : P) (f : S → P) (A : S → Prop) (R : S → S → Prop) (H : P → P → Prop)
    (pole : f b = k)
    (stars : ∀ x, A x → R x b)
    (analogy : ∀ x y, R x y → H (f x) (f y)) :
    ∀ p, (∃ x, A x ∧ f x = p) → H p k := by
  rintro p ⟨x,a,rfl⟩
  rw [← pole]
  exact analogy x b (stars x a)

-- LYU-056 · 爲政第二 二之二 · 以一言概括一部诗集
theorem onePhraseForTheOdes (X : Type) (G B I W R : X → Prop)
    (casesOfVerse : ∀ x, G x ∨ B x)
    (move : ∀ x, G x → I x)
    (warn : ∀ x, B x → W x)
    (aim : ∀ x, I x ∨ W x → R x) :
    ∀ x, R x := by
  intro x
  apply aim x
  exact (casesOfVerse x).elim (fun g => Or.inl (move x g)) (fun b => Or.inr (warn x b))

-- LYU-057 · 爲政第二 二之三 · 从民知耻辨别两种治效
theorem twoOutcomesOfGovernance (X : Type) (P D M S G : X → Prop)
    (penalty : ∀ x, P x → M x ∧ ¬ S x)
    (virtue : ∀ x, D x → S x ∧ G x) :
    ∀ x y, P x → D y → x ≠ y ∧ M x ∧ G y := by
  intro x y p d
  obtain ⟨m,n⟩ := penalty x p
  obtain ⟨s,g⟩ := virtue y d
  exact ⟨fun eq => n (eq.symm ▸ s),m,g⟩

-- LYU-058 · 爲政第二 二之四 · 「吾」所限定的七十岁
theorem atSeventy :
    ∃ C : Bool → Nat → Prop, C false 70 ∧ ¬ (∀ x, C x 70) := by
  exact ⟨fun x age => x = false ∧ age = 70,⟨rfl,rfl⟩,
    fun all => Bool.false_ne_true (all true).1.symm⟩

-- LYU-059 · 爲政第二 二之五 · 樊迟追问后「无违」所指的礼
theorem whatNoViolationCovers (S B R W O : Prop)
    (rites : W → S ∧ B ∧ R) :
    O ∧ ¬ R → ¬ W ∧ ¬ (O → W) := by
  rintro ⟨obey,lack⟩
  have no : ¬ W := fun w => lack (rites w).2.2
  exact ⟨no,fun enough => no (enough obey)⟩

-- LYU-060 · 爲政第二 二之六 · 父母所忧的「唯」字
theorem theParentsWorry (X : Type) (W D F : X → Prop)
    (only : ∀ x, W x → D x)
    (distinguish : ∀ x, F x → ¬ D x) :
    ¬ (∃ x, F x ∧ W x) ∧ ((∃ x, W x) → ∃ x, D x ∧ W x) := by
  constructor
  · rintro ⟨x,f,w⟩
    exact distinguish x f (only x w)
  · rintro ⟨x,w⟩
    exact ⟨x,only x w,w⟩

-- LYU-061 · 爲政第二 二之七 · 子游问孝时「敬」的判别作用
theorem respectWhileProviding (Y J B F : Prop)
    (question : Y → ¬ J → ¬ B)
    (mark : F → B) :
    Y → (F → J) ∧ (¬ J → ¬ F) := by
  intro y
  have need := measureInSeekingHarmony Y J B question y
  exact ⟨fun f => need (mark f),fun n f => n (need (mark f))⟩

-- LYU-062 · 爲政第二 二之八 · 孔子答子夏时所举的服劳与奉食
theorem servingWithAnExpression (L M C F : Prop)
    (expression : L ∧ M → ¬ C → ¬ F) :
    (L ∧ M → F → C) ∧ ∃ l m c f : Prop, (l ∧ m → ¬ c → ¬ f) ∧ l ∧ m ∧ ¬ c ∧ ¬ f := by
  refine ⟨measureInSeekingHarmony (L ∧ M) C F expression,True,True,False,False,?_,trivial,trivial,id,id⟩
  exact fun _ _ => id

-- LYU-063 · 爲政第二 二之九 · 颜回退下以后的表现
theorem yanHuiAfterTheConversation (P : Type) (h : P) (Q E F : P → Prop)
    (appearance : Q h)
    (later : E h)
    (test : ∀ p, E p → ¬ F p) :
    ¬ F h ∧ ¬ (∀ p, Q p → F p) := by
  have result := test h later
  exact ⟨result,fun rule => result (rule h appearance)⟩

-- LYU-064 · 爲政第二 二之十 · 视、观、察都落在同一人身上
theorem inspectingOnePerson (P : Type) (A B C H : P → Prop)
    (expose : ∀ p, A p → B p → C p → ¬ H p) :
    (∀ p, A p ∧ B p ∧ H p → ¬ C p) ∧ ((∃ p, A p ∧ B p ∧ H p) → ¬ (∀ p, A p → B p → ¬ H p)) := by
  constructor
  · rintro p ⟨a,b,h⟩ c
    exact expose p a b c h
  · rintro ⟨p,a,b,h⟩ rule
    exact rule p a b h

-- LYU-065 · 爲政第二 二之十一 · 温故所得的新知
theorem reviewAndDiscovery (X N : Type) (T : X → Prop) (K : X → N → Prop) (M : Prop)
    (teacher : ∀ x n, T x → K x n → M) :
    (∃ n x, T x ∧ K x n) → M := by
  rintro ⟨n,pair⟩
  exact (whatWasLearnedAndPractised X T (fun x => K x n) M).mp
    (fun x => teacher x n) pair

-- LYU-066 · 爲政第二 二之十二 · 君子的才用不限于一端
theorem moreThanOneUse :
    ∃ A : Nat → Prop, (∃ x y, x ≠ y ∧ A x ∧ A y) ∧ (∃ z, ¬ A z) ∧ ¬ (∀ x, A x) := by
  refine ⟨fun x => x < 2,⟨0,1,by decide,by decide,by decide⟩,⟨2,by decide⟩,?_⟩
  exact fun all => Nat.lt_irrefl 2 (all 2)

-- LYU-067 · 爲政第二 二之十三 · 所言的那件事先已行过
theorem deedsPrecedeTheSameWords (X : Type) (D S : X → Nat → Prop)
    (order : ∀ x t, S x t → ∃ s, s < t ∧ D x s) :
    ∀ x t, (∀ s, D x s → t ≤ s) → ¬ S x t := by
  intro x t later say
  obtain ⟨s,lt,d⟩ := order x t say
  exact (Nat.not_lt_of_ge (later s d)) lt

-- LYU-068 · 爲政第二 二之十四 · 周、比与亲厚的范围
theorem scopeOfZhouAndBi (X : Type) (J Xr W B : X → Prop)
    (noble : ∀ x, J x → W x ∧ ¬ B x)
    (petty : ∀ x, Xr x → B x ∧ ¬ W x) :
    ∀ x, (J x → ¬ Xr x) ∧ ((¬ W x ∧ ¬ B x) → ¬ (J x ∨ Xr x)) := by
  intro x
  constructor
  · exact fun j p => (noble x j).2 (petty x p).1
  · exact fun n h => h.elim (fun j => n.1 (noble x j).1) (fun p => n.2 (petty x p).1)

-- LYU-069 · 爲政第二 二之十六 · 范氏以治木石解「攻」
theorem studyingAndEncountering :
    ∃ S E H : Bool → Prop, (∃ x, S x) ∧ (∀ x, S x → E x) ∧
      (∀ x, S x → H x) ∧ ¬ (∀ x, E x → H x) := by
  exact ⟨fun x => x = false, fun _ => True, fun x => x = false,
    ⟨false,rfl⟩, fun _ _ => trivial, fun _ h => h,
    fun all => Bool.false_ne_true (all true trivial).symm⟩

-- LYU-070 · 爲政第二 二之十八 · 「慎言其余」与「慎行其余」
theorem whatRemainsOfHearingAndSeeing (X : Type) (H D S V R A : X → Prop) (M N U P L : Prop)
    (speech : M → (∀ x, H x → ¬ D x → S x) → U)
    (deed : N → (∀ x, V x → ¬ R x → A x) → P)
    (livelihood : U → P → L) (m : M) (n : N)
    (say : ∀ x, H x ∧ ¬ D x → S x) (act : ∀ x, V x ∧ ¬ R x → A x) :
    U ∧ P ∧ L := by
  have u := speech m (fun x h d => say x ⟨h,d⟩)
  have p := deed n (fun x v r => act x ⟨v,r⟩)
  exact ⟨u,p,livelihood u p⟩

-- LYU-071 · 爲政第二 二之十九 · 哀公问民服与举措的对象
theorem appointmentsAndAssent (J K F : Prop) (straight : J → F) (crooked : K → ¬ F) :
    (F → ¬ K) ∧ (¬ F → ¬ J) ∧ ((J ∨ K) → (F ↔ J)) := by
  refine ⟨fun f k => crooked k f, fun n j => n (straight j), ?_⟩
  intro both
  exact ⟨fun f => both.elim id (fun k => False.elim (crooked k f)),straight⟩

-- LYU-072 · 爲政第二 二之二十 · 「举善」之后还须读到「教不能」
theorem encouragementIncludesTeaching (Z C G T R L E : Prop)
    (respect : Z → R) (loyalty : C → L) (exhort : G ∧ T → E) (z : Z) (c : C) (g : G) :
    R ∧ L ∧ (T → E) ∧ (¬ E → ¬ T) := by
  have step : T → E := fun t => exhort ⟨g,t⟩
  exact ⟨respect z,loyalty c,step,fun n t => n (step t)⟩

-- LYU-073 · 爲政第二 二之二一 · 「是亦为政」容纳的行事
theorem governingBeyondAppointment (X : Type) (F A P O : X → Prop)
    (also : ∀ x, F x → A x → P x) (caseAtHand : ∃ x, F x ∧ A x ∧ ¬ O x) :
    (∃ x, P x ∧ ¬ O x) ∧ ¬ (∀ x, P x → O x) := by
  obtain ⟨x,f,a,n⟩ := caseAtHand
  have p := also x f a
  exact ⟨⟨x,p,n⟩,fun all => n (all x p)⟩

-- LYU-074 · 爲政第二 二之二二 · 大车、小车与「不知其可」
theorem missingFastenings (D X N Y T K : Prop)
    (large : D → N) (small : X → Y)
    (analogy : (¬ N → ¬ D) → (¬ Y → ¬ X) → ¬ T → ¬ K) :
    (¬ N → ¬ D) ∧ (¬ Y → ¬ X) ∧ (¬ T → ¬ K) := by
  have a : ¬ N → ¬ D := fun n d => n (large d)
  have b : ¬ Y → ¬ X := fun y x => y (small x)
  exact ⟨a,b,analogy a b⟩

-- LYU-075 · 爲政第二 二之二三 · 「其或继周者」与百世的推度
theorem tracingRitesThroughSuccessions (K I : Nat → Prop) (start : K 0)
    (step : ∀ n, n < 100 → I n → K n → K (n+1)) :
    ∀ n, n ≤ 100 → (∀ i, i < n → I i) → K n := by
  intro n
  induction n with
  | zero => exact fun _ _ => start
  | succ n ih =>
    intro bound link
    have before : n ≤ 100 := Nat.le_trans (Nat.le_succ n) bound
    have known := ih before (fun i h => link i (Nat.lt_succ_of_lt h))
    exact step n bound (link n (Nat.lt_succ_self n)) known

-- LYU-076 · 爲政第二 二之二四 · 「见义」限定了不为的评断
theorem seeingBeforeJudgingCourage :
    ∃ F P V A C : Bool → Prop, (∀ x, F x → P x) ∧
      (∀ x, V x ∧ ¬ A x → ¬ C x) ∧ (∃ x, F x ∧ V x ∧ ¬ A x) ∧
      ¬ (∀ x, ¬ A x → ¬ C x) := by
  refine ⟨fun x => x = false, fun x => x = false, fun x => x = false,
    fun _ => False, fun x => x = true, fun _ h => h, ?_, ⟨false,rfl,rfl,id⟩, ?_⟩
  · exact fun _ h c => Bool.false_ne_true (h.1.symm.trans c)
  · exact fun all => all true id rfl

end Roundtrip.Analects
