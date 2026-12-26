/-! 《論語》二十篇 · 选章
See catalog/texts/Analects.md for sources, scope and back-translations. -/
namespace Roundtrip.Analects

-- LYU-001 · 學而第一 一之一 · “习之”所指的内容
theorem theObjectOfPractice (X : Type) (L P : X → Prop) (Y : Prop)
    (learning : ∀ x, L x → P x → Y) :
    ((∃ x, L x ∧ P x) → Y) ∧ ∃ l p : Bool → Prop, ∃ y : Prop, (∃ x, l x) ∧ (∃ x, p x) ∧ (∀ x, l x → p x → y) ∧ ¬ y := by
  constructor
  · rintro ⟨x,h,k⟩
    exact learning x h k
  refine ⟨fun x => x = false, fun x => x = true, False,
    ⟨false, rfl⟩, ⟨true, rfl⟩, ?_, id⟩
  exact fun _ h k => Bool.false_ne_true (h.symm.trans k)

-- LYU-002 · 學而第一 一之二 · 有子所说的“鲜”与“未之有”
theorem rareSubclass (P : Type) (F U R : P → Prop)
    (unseen : ¬ ∃ p, ¬ U p ∧ R p) :
    ∀ p, F p ∧ R p → F p ∧ U p := by
  intro p h
  exact ⟨h.1, Classical.byContradiction fun n => unseen ⟨p, n, h.2⟩⟩

-- LYU-003 · 爲政第二 二之十五 · 免于罔殆时学与思的关系
theorem studyAndReflection (L S W D : Prop)
    (drift : L ∧ ¬ S → W)
    (risk : S ∧ ¬ L → D)
    (safe : ¬ W ∧ ¬ D) :
    L ↔ S := by
  exact ⟨fun h => Classical.byContradiction fun n => safe.1 (drift ⟨h,n⟩),
         fun h => Classical.byContradiction fun n => safe.2 (risk ⟨h,n⟩)⟩

-- LYU-004 · 爲政第二 二之十七 · 认知与自认相合
theorem acknowledgingKnowledge (X : Type) (K A N : X → Prop)
    (yes : ∀ x, K x → A x)
    (no : ∀ x, ¬ K x → N x)
    (exclusive : ∀ x, A x → ¬ N x) :
    ∀ x, (A x ↔ K x) ∧ (N x ↔ ¬ K x) := by
  intro x
  exact ⟨⟨fun a => Classical.byContradiction fun n => exclusive x a (no x n), yes x⟩,
         ⟨fun n k => exclusive x (yes x k) n, no x⟩⟩

-- LYU-005 · 八佾第三 三之三 · 礼乐之用与仁
theorem useOfRitesAndMusic (R L M : Prop)
    (rites : ¬ R → ¬ L)
    (music : ¬ R → ¬ M)
    (works : L ∨ M) :
    R := by
  exact Classical.byContradiction fun n => works.elim (rites n) (music n)

-- LYU-006 · 八佾第三 三之十二 · “吾不与祭”中的第一人称
theorem absentFromSacrifice :
    ∃ C P A : Prop, C ∧ ¬ P ∧ (¬ P → ¬ A) ∧ ¬ A := by
  exact ⟨True, False, False, trivial, id, fun _ => id, id⟩

-- LYU-007 · 里仁第四 四之五 · 所欲之物及其取得方式
theorem wealthAndItsAcquisition (X : Type) (W D S : X → Prop)
    (decline : ∀ x, ¬ D x → ¬ S x)
    (caseOfDesire : ∃ x, W x ∧ ¬ D x) :
    ¬ ∀ x, W x → S x := by
  obtain ⟨x,w,n⟩ := caseOfDesire
  exact fun all => decline x n (all x w)

-- LYU-008 · 里仁第四 四之十七 · 所见不同，工夫都回到自己
theorem twoOccasions (P : Type) (V E I : P → Prop)
    (imitate : ∀ p, V p → E p)
    (examine : ∀ p, ¬ V p → I p)
    (both : (∃ p, V p) ∧ ∃ q, ¬ V q) :
    ∃ p q, p ≠ q ∧ E p ∧ I q := by
  obtain ⟨⟨p,h⟩,q,n⟩ := both
  exact ⟨p,q,fun eq => n (eq ▸ h),imitate p h,examine q n⟩

-- LYU-009 · 公冶長第五 五之八 · 孔子知道子路能做什么
theorem capacityAndKnowledge (R : Prop) :
    ∃ A K : Prop, A ∧ ¬ K ∧ (K → R) := by
  exact ⟨True, False, trivial, id, False.elim⟩

-- LYU-010 · 公冶長第五 五之十二 · 子贡的“欲”与孔子的“及”
theorem wishAndPerformance :
    ∃ U W A : Bool → Prop, (∀ x, U x → W x) ∧ ∃ x, U x ∧ A x := by
  exact ⟨fun x => x = true, fun x => x = true, fun x => x = true, fun _ h => h, true, rfl, rfl⟩

-- LYU-011 · 雍也第六 六之二 · 颜回身后，“未闻”及于谁
theorem afterYanHui (P : Type) (h : P) (L N H : P → Prop)
    (hui : L h ∧ ¬ N h)
    (silence : ¬ ∃ x, N x ∧ H x) :
    (∃ x, L x ∧ ¬ N x) ∧ ((∀ x, N x → L x → H x) → ¬ ∃ x, N x ∧ L x) := by
  refine ⟨⟨h,hui⟩,?_⟩
  rintro reliable ⟨x,n,l⟩
  exact silence ⟨x,n,reliable x n l⟩

-- LYU-012 · 雍也第六 六之二八 · 推己及人时保留所欲的内容
theorem correspondingAims (R : Prop) (W H : Bool → Prop) :
    ((R ∧ W false → H false) ∧ (R ∧ W true → H true)) ↔ (∀ a, R → W a → H a) := by
  constructor
  · rintro ⟨stand,go⟩ a r w
    cases a
    · exact stand ⟨r,w⟩
    · exact go ⟨r,w⟩
  · exact fun h => ⟨fun p => h false p.1 p.2, fun p => h true p.1 p.2⟩

-- LYU-013 · 述而第七 七之八 · 举一隅之后的再次启示
theorem returningWithThree (E T R : Prop)
    (givenCorner : E)
    (limit : E → ¬ T → ¬ R) :
    (R → T) ∧ ∃ t r : Prop, (¬ t → ¬ r) ∧ t ∧ ¬ r := by
  exact ⟨fun h => Classical.byContradiction fun n => limit givenCorner n h,
         True,False,fun _ => id,trivial,id⟩

-- LYU-014 · 述而第七 七之二一 · 同行者的善与不善怎样成为师资
theorem learningFromCompanions (P : Type) (G F C T : P → Prop)
    (follow : ∀ x, G x → F x)
    (amend : ∀ x, ¬ G x → C x)
    (teacher : ∀ x, F x ∨ C x → T x)
    (both : (∃ x, G x) ∧ ∃ y, ¬ G y) :
    ∃ x y, x ≠ y ∧ T x ∧ T y ∧ F x ∧ C y := by
  obtain ⟨x,y,n,f,c⟩ := twoOccasions P G F C follow amend both
  exact ⟨x,y,n,teacher x (.inl f),teacher y (.inr c),f,c⟩

-- LYU-015 · 泰伯第八 八之二 · 勇与直所须的礼
theorem ritualConstraint (B S L D J : Prop)
    (courage : B ∧ ¬ L → D)
    (candor : S ∧ ¬ L → J) :
    (B ∧ ¬ D) ∨ (S ∧ ¬ J) → L := by
  intro h
  apply Classical.byContradiction
  intro n
  exact h.elim (fun b => b.2 (courage ⟨b.1,n⟩)) (fun s => s.2 (candor ⟨s.1,n⟩))

-- LYU-016 · 泰伯第八 八之七 · 曾子所说的任重与道远
theorem theScholarsBurden (R E H F M : Prop)
    (burden : R → H)
    (span : E → F)
    (demand : H ∧ F → M) :
    R ∧ E → H ∧ F ∧ M := by
  intro p
  have h := burden p.1
  have f := span p.2
  exact ⟨h,f,demand ⟨h,f⟩⟩

-- LYU-017 · 子罕第九 九之十九 · 一篑未成与一篑已进
theorem basketAndProgress (P : Nat → Nat → Prop)
    (step : ∀ n d, P n d ↔ n < n + d) :
    (∀ n, ¬ P n 0) ∧ P 0 1 ∧ ¬ ∃ f : Nat → Prop, ∀ n d, P n d ↔ f n := by
  have stop (n : Nat) : ¬ P n 0 := fun h => Nat.lt_irrefl n ((step n 0).mp h)
  have first := (step 0 1).mpr (Nat.zero_lt_succ 0)
  refine ⟨stop,first,?_⟩
  rintro ⟨f,h⟩
  exact stop 0 ((h 0 0).mpr ((h 0 1).mp first))

-- LYU-018 · 子罕第九 九之二八 · 岁寒前后可分辨的差别
theorem winterDistinguishes :
    ∃ O C L : Bool → Bool, (¬ ∃ f : Bool → Bool, ∀ i, f (O i) = L i) ∧ (∃ f : Bool → Bool, ∀ i, f (C i) = L i) := by
  refine ⟨fun _ => true, id, id, ?_, id, fun _ => rfl⟩
  rintro ⟨f,h⟩
  exact Bool.false_ne_true ((h false).symm.trans (h true))

-- LYU-019 · 鄉黨第十 十之一 · “似不能言”的判断范围
theorem speechInContext (X : Type) (h c : X) (S E : X → Prop)
    (village : S h)
    (court : E c) :
    ¬ (∀ x, S x → ∀ y, ¬ E y) := by
  exact fun rule => rule h village c court

-- LYU-020 · 鄉黨第十 十之十一 · 拜受与尝药
theorem acceptingTheMedicine (X : Type) (m : X) (A U T : X → Prop)
    (received : A m)
    (reluctant : U m)
    (conflict : ∀ x, U x → ¬ T x) :
    ¬ ∀ x, A x → T x := by
  exact fun all => conflict m reluctant (all m received)

-- LYU-021 · 先進第十一 十一之十一 · 季路两次发问所含的先后条件
theorem priorConditions (H G L D : Prop)
    (service : ¬ H → ¬ G)
    (knowledge : ¬ L → ¬ D) :
    (G → H) ∧ (D → L) := by
  exact ⟨fun g => Classical.byContradiction fun n => service n g,
         fun d => Classical.byContradiction fun n => knowledge n d⟩

-- LYU-022 · 先進第十一 十一之二一 · “闻斯行诸”与答话所及的弟子
theorem disciplesAndAdvice (P : Type) (q y : P) (R B A : P → Prop)
    (qiu : R q)
    (you : B y)
    (urge : R q → A q)
    (restrain : B y → ¬ A y) :
    A q ∧ ¬ A y ∧ ¬ ∃ answer : Prop, (A q ↔ answer) ∧ (A y ↔ answer) := by
  have go := urge qiu
  have stay := restrain you
  refine ⟨go,stay,?_⟩
  rintro ⟨a,hq,hy⟩
  exact stay (hy.mpr (hq.mp go))

-- LYU-023 · 顏淵第十二 十二之一 · 颜渊问仁与四勿的逐项落实
theorem fourInjunctions (X : Type) (N F D : Fin 4 → X → Prop) (K R : Prop)
    (ban : ∀ m x, N m x → F m x)
    (observe : ∀ m x, F m x → ¬ D m x)
    (suffice : (∀ m x, D m x → ¬ N m x) → K)
    (humanity : K → R) :
    (∀ m x, D m x → ¬ N m x) ∧ R := by
  have conform : ∀ m x, D m x → ¬ N m x :=
    fun m x d n => observe m x (ban m x n) d
  exact ⟨conform,humanity (suffice conform)⟩

-- LYU-024 · 顏淵第十二 十二之二 · 仲弓问仁中的禁令与遵行
theorem refrainFromImposition (P X : Type) (a : P) (U : P → X → Prop) (F D : P → P → X → Prop)
    (precept : ∀ b x, b ≠ a → U a x → F a b x)
    (observe : ∀ b x, F a b x → ¬ D a b x) :
    ¬ ∃ b x, b ≠ a ∧ U a x ∧ D a b x := by
  rintro ⟨b,x,other,unwanted,did⟩
  exact observe b x (precept b x other unwanted) did

-- LYU-025 · 子路第十三 十三之三 · 由名不正推到民无所措手足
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

-- LYU-026 · 子路第十三 十三之三 · 这条推演能为正名提供什么理由
theorem limitsOfRectification (N W A L P D : Prop)
    (speech : ¬ N → ¬ W)
    (affairs : ¬ W → ¬ A)
    (rites : ¬ A → ¬ L)
    (penalties : ¬ L → ¬ P)
    (people : ¬ P → D) :
    (¬ D → N) ∧ ∃ n w a l p d : Prop, (¬ n → ¬ w) ∧ (¬ w → ¬ a) ∧ (¬ a → ¬ l) ∧ (¬ l → ¬ p) ∧ (¬ p → d) ∧ n ∧ d := by
  constructor
  · intro noLoss
    apply Classical.byContradiction
    intro badName
    have result := namesToConduct N W A L P D speech affairs rites penalties people badName
    exact noLoss result.2.2.2.2
  · exact ⟨True,False,False,False,False,True,fun _ => id,id,id,id,
           fun _ => trivial,trivial,trivial⟩

-- LYU-027 · 憲問第十四 十四之三六 · 报怨之“直”与“德”的两种读法
theorem variantResponses (X : Type) (d z : X) (f : Bool → X) (g : Bool → X)
    (distinct : d ≠ z)
    (main : f false = d ∧ f true = d)
    (other : g false = z ∧ g true = d) :
    f false = f true ∧ g false ≠ g true ∧ f false ≠ g false ∧ f true = g true := by
  refine ⟨main.1.trans main.2.symm, ?_, ?_, main.2.trans other.2.symm⟩
  · exact fun eq => distinct (other.2.symm.trans (eq.symm.trans other.1))
  · exact fun eq => distinct (main.1.symm.trans (eq.trans other.1))

-- LYU-028 · 憲問第十四 十四之四一 · 晨门眼中的孔子
theorem gatekeepersDescription (P : Type) (k : P) (K A : P → Prop)
    (portrait : K k ∧ A k) :
    ¬ ∀ p, K p → ¬ A p := by
  exact fun rule => rule k portrait.1 portrait.2

-- LYU-029 · 衞靈公第十五 十五之二二 · 荐举与评言所用的理由
theorem reasonsForJudgment :
    ∃ E B S P : Bool → Prop, (∀ x, E x → ¬ S x) ∧ (∀ x, B x → ¬ P x) ∧ E false ∧ B true := by
  exact ⟨fun x => x = false,fun x => x = true,fun x => x = true,fun x => x = false,
         fun _ a b => Bool.false_ne_true (a.symm.trans b),
         fun _ a b => Bool.false_ne_true (b.symm.trans a),rfl,rfl⟩

-- LYU-030 · 衞靈公第十五 十五之二三 · 子贡问“终身行之”与恕的反复实行
theorem throughoutLife (P X T : Type) (a : P) (U : T → P → X → Prop) (F D : T → P → P → X → Prop)
    (precept : ∀ t b x, b ≠ a → U t a x → F t a b x)
    (observe : ∀ t b x, F t a b x → ¬ D t a b x) :
    ¬ ∃ t b x, b ≠ a ∧ U t a x ∧ D t a b x := by
  rintro ⟨t,violation⟩
  exact refrainFromImposition P X a (U t) (F t) (D t) (precept t) (observe t) violation

-- LYU-031 · 季氏第十六 十六之四 · 三友之益是否须兼备三项
theorem severalKindsOfFriends :
    ∃ D T K B : Bool → Prop, (∀ x, D x ∨ T x ∨ K x → B x) ∧ ∃ x, D x ∧ ¬ T x ∧ ¬ K x ∧ B x := by
  refine ⟨fun x => x = false,fun x => x = true,fun x => x = true,fun _ => True,
    fun _ _ => trivial,false,rfl,?_,?_,trivial⟩
  · exact Bool.false_ne_true
  · exact Bool.false_ne_true

-- LYU-032 · 季氏第十六 十六之十三 · 伯鱼过庭所闻的两次教诲
theorem courtInstruction (P L S T : Prop)
    (poetry : ¬ P → ¬ S)
    (rites : ¬ L → ¬ T) :
    (S → P) ∧ (T → L) ∧ (S ∧ T → P ∧ L) := by
  have both := priorConditions P S L T poetry rites
  exact ⟨both.1,both.2,fun h => ⟨both.1 h.1,both.2 h.2⟩⟩

-- LYU-033 · 陽貨第十七 十七之二 · 相近与相远仍容许怎样的起点
theorem nearnessWithoutIdentity :
    ∃ n h : Bool → Nat, n false < n true ∧ n true ≤ n false + 1 ∧ h false + 3 ≤ h true := by
  refine ⟨fun x => if x then 1 else 0,fun x => if x then 3 else 0,?_⟩
  decide

-- LYU-034 · 陽貨第十七 十七之八 · 六言六蔽中“好学”的共同位置
theorem sixObscurations (V B : Fin 6 → Prop) (H : Prop) :
    ((∀ i, V i ∧ ¬ H → B i) ↔ (¬ H → ∀ i, V i → B i)) ∧ ((∀ i, V i ∧ ¬ H → B i) → (∃ i, V i ∧ ¬ B i) → H) := by
  constructor
  · exact ⟨fun h n i v => h i ⟨v,n⟩,fun h i p => h p.2 i p.1⟩
  · rintro rule ⟨i,v,safe⟩
    exact Classical.byContradiction fun n => safe (rule i ⟨v,n⟩)

-- LYU-035 · 微子第十八 十八之一 · 殷之三仁及其不同的遭际
theorem threeOfYin (P : Type) (w j b : P) (R : P → Prop) (f : P → Nat)
    (ren : R w ∧ R j ∧ R b)
    (stories : f w = 0 ∧ f j = 1 ∧ f b = 2) :
    (∃ x, R x ∧ f x = 0) ∧ (∃ x, R x ∧ f x = 1) ∧ (∃ x, R x ∧ f x = 2) ∧ ¬ ∃ k, ∀ x, R x → f x = k := by
  refine ⟨⟨w,ren.1,stories.1⟩,⟨j,ren.2.1,stories.2.1⟩,⟨b,ren.2.2,stories.2.2⟩,?_⟩
  rintro ⟨k,same⟩
  have eq := (same w ren.1).trans (same j ren.2.1).symm
  exact Nat.zero_ne_one (stories.1.symm.trans (eq.trans stories.2.1))

-- LYU-036 · 微子第十八 十八之七 · 子路所说的仕与道之行
theorem serviceForJustice (P : Type) (p : P) (K S Y : P → Prop)
    (known : K p)
    (serves : S p)
    (aim : S p → Y p) :
    Y p ∧ ¬ ∀ x, K x → ¬ S x := by
  exact ⟨aim serves,gatekeepersDescription P p K S ⟨known,serves⟩⟩

-- LYU-037 · 子張第十九 十九之五 · 子夏论日有所得与月有所守
theorem dailyAndMonthly (D M X : Type) (G : D → X → Prop) (C R : M → X → Prop) (L : Prop)
    (criterion : (∀ d, ∃ x, G d x) → (∀ m x, C m x → R m x) → L)
    (daily : ∀ d, ∃ x, G d x)
    (noLoss : ¬ ∃ m x, C m x ∧ ¬ R m x) :
    L := by
  apply criterion daily
  intro m x can
  exact Classical.byContradiction fun n => noLoss ⟨m,x,can,n⟩

-- LYU-038 · 子張第十九 十九之十 · 受信于民与进谏受信
theorem trustHasAnAddressee :
    ∃ P S H B : Prop, (¬ P → H) ∧ (¬ S → B) ∧ P ∧ ¬ S ∧ B ∧ ¬ H := by
  exact ⟨True,False,False,True,fun n => n trivial,fun _ => trivial,trivial,id,trivial,id⟩

-- LYU-039 · 堯曰第二十 二十之二 · 屏四恶中“不教而杀”这一项
theorem instructionAndPunishment (X : Type) (T K C : X → Prop) (F : Prop)
    (cruelty : ∀ x, ¬ T x ∧ K x → C x)
    (exclude : F → ∀ x, ¬ C x) :
    F → ∀ x, K x → T x := by
  intro f x k
  exact Classical.byContradiction fun n => exclude f x (cruelty x ⟨n,k⟩)

-- LYU-040 · 堯曰第二十 二十之三 · 知礼、学礼与立身
theorem learningAndKnowingRites (M J R T W K L : Prop)
    (destiny : ¬ M → ¬ J)
    (rites : ¬ R → ¬ T)
    (words : ¬ W → ¬ K)
    (study : ¬ L → ¬ T) :
    (J → M) ∧ (T → L ∧ R) ∧ (K → W) := by
  have first := priorConditions M J R T destiny rites
  have second := priorConditions W K L T words study
  exact ⟨first.1,fun t => ⟨second.2 t,first.2 t⟩,second.1⟩

end Roundtrip.Analects
