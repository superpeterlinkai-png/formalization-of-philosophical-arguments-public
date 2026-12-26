/-! 宋明理學 · 周敦頤、張載、朱熹、王守仁
See catalog/texts/SongMing.md for sources, scope and back-translations. -/
namespace Roundtrip.SongMing

-- SMR-001 · 从动极到复动
theorem returnToMotion {T : Type} (R : T → T → Prop) (M S Y : T → Prop)
    (turn : ∀ t, M t → ∃ u, R t u ∧ S u ∧ Y u)
    (resume : ∀ u, S u → ∃ v, R u v ∧ M v) :
    ∀ t, M t → ∃ u v, R t u ∧ S u ∧ Y u ∧ R u v ∧ M v := by
  intro t ht
  obtain ⟨u, hu, hs, hy⟩ := turn t ht
  obtain ⟨v, hv, hm⟩ := resume u hs
  exact ⟨u, v, hu, hs, hy, hv, hm⟩

-- SMR-002 · 动静互根与同时俱有
theorem alternation : ∃ M S : Bool → Prop, M false ∧ (∀ i, M i → S (!i)) ∧
    (∀ i, S i → M (!i)) ∧ ¬ (∃ i, M i ∧ S i) := by
  refine ⟨fun i => i = false, fun i => i = true, rfl, ?_, ?_, ?_⟩
  · intro i h
    cases i <;> simp_all
  · intro i h
    cases i <;> simp_all
  · rintro ⟨i, h, k⟩
    exact Bool.false_ne_true (Eq.trans (Eq.symm h) k)

-- SMR-003 · 静时由虚而明通
theorem stillness (V M T : Prop) (light : V → M) (reach : M → T) (v : V) : M ∧ T := by
  have m := light v
  exact ⟨m, reach m⟩

-- SMR-004 · 动时由直而公溥
theorem action (D G P : Prop) (fair : D → G) (extend : G → P) (d : D) : G ∧ P := by
  have g := fair d
  exact ⟨g, extend g⟩

-- SMR-005 · 无欲在动静中的两种表现
theorem fourAttainments (W V D M T G P : Prop) (root : W → V ∧ D)
    (vm : V → M) (mt : M → T) (dg : D → G) (gp : G → P) (w : W) :
    (M ∧ T) ∧ (G ∧ P) := by
  obtain ⟨v, d⟩ := root w
  exact ⟨stillness V M T vm mt v, action D G P dg gp d⟩

-- SMR-006 · “庶矣乎”的分寸
theorem approach : ∃ F N S : Prop, F ∧ (F → N) ∧ N ∧ ¬ S := by
  exact ⟨True, True, False, trivial, fun f => f, trivial, id⟩

-- SMR-007 · 公于人与公于己的两个方向
theorem fairBothWays (A B : Prop) (d : Decidable A) (f : A → B) (ban : ¬ (¬ A ∧ B)) :
    A ↔ B := by
  refine ⟨f, fun b => ?_⟩
  cases d with
  | isTrue h => exact h
  | isFalse h => exact (ban ⟨h, b⟩).elim

-- SMR-008 · 颜回居陋巷而不改其乐
theorem yanHui {Q : Type} (G H E : Prop) (A : Q → Prop) (r p : Q)
    (ease : G → H) (full : H → E) (settled : E → ∀ q, A q) (g : G) :
    A r ∧ A p := by
  have allCases := settled (full (ease g))
  exact ⟨allCases r, allCases p⟩

-- SMR-009 · 聚散的必然性放在哪里
theorem gatherDisperse {W T : Type} (L : W → Prop) (R : W → T → T → Prop) (Q F V : W → T → Prop)
    (gather : ∀ w, L w → ∀ t, Q w t → ∃ u, R w t u ∧ F w u)
    (scatter : ∀ w, L w → ∀ u, F w u → ∃ v, R w u v ∧ V w v) :
    ∀ w, L w → ∀ t, Q w t → ∃ u v, R w t u ∧ F w u ∧ R w u v ∧ V w v := by
  intro w legal t q
  obtain ⟨u, first, f⟩ := gather w legal t q
  obtain ⟨v, second, hv⟩ := scatter w legal u f
  exact ⟨u, v, first, f, second, hv⟩

-- SMR-010 · 复散之后仍有气
theorem invisibleQi {W T : Type} (L : W → Prop) (R : W → T → T → Prop) (Q F V H : W → T → Prop)
    (gather : ∀ w, L w → ∀ t, Q w t → ∃ u, R w t u ∧ F w u)
    (scatter : ∀ w, L w → ∀ u, F w u → ∃ v, R w u v ∧ V w v)
    (plenum : ∀ w, L w → ∀ v, V w v → Q w v)
    (formless : ∀ w v, V w v → ¬ H w v) :
    ∀ w, L w → ∀ t, Q w t → ∃ v, Q w v ∧ ¬ H w v := by
  intro w legal t q
  obtain ⟨_, v, _, _, _, hv⟩ := gatherDisperse L R Q F V gather scatter w legal t q
  exact ⟨v, plenum w legal v hv, formless w v hv⟩

-- SMR-011 · 以冰释于水检验无形与无气
theorem iceAndWater : ∃ H Q : Bool → Prop, H false ∧ ¬ H true ∧ (∀ i, Q i) ∧
    ¬ (∀ i, ¬ H i → ¬ Q i) := by
  have thaw : ¬ (true = false) := fun eq => Bool.false_ne_true eq.symm
  exact ⟨fun i => i = false, fun _ => True, rfl, thaw,
    fun _ => trivial, fun h => h true thaw trivial⟩

-- SMR-012 · 张载读“有生于无”时的理由
theorem severance (B V Q D : Prop) (limits : B → V ∧ Q) (split : V → Q → D) (one : ¬ D) : ¬ B := by
  intro b
  obtain ⟨v, q⟩ := limits b
  exact one (split v q)

-- SMR-013 · 生成次序本身能否给出有限性
theorem originWithoutBound : ∃ (B : Nat → Nat → Prop) (F : Nat → Prop),
    B 2 1 ∧ B 1 0 ∧ ¬ F 0 ∧ ¬ F 1 := by
  exact ⟨fun x y => x = y + 1, fun _ => False, rfl, rfl, id, id⟩

-- SMR-014 · 同胞之中谁处于无告
theorem kinInDistress {X : Type} (K D U : X → Prop) (kin : ∀ x, K x)
    (distress : ∀ x, D x → U x) : ∀ x, D x → K x ∧ U x := by
  exact fun x d => ⟨kin x, distress x d⟩

-- SMR-015 · 保助无告者何以见子职
theorem careAsFilial {X : Type} (K D U H Y : X → Prop)
    (kin : ∀ x, K x) (distress : ∀ x, D x → U x)
    (duty : ∀ x, K x → U x → H x → Y x) : ∀ x, D x → H x → Y x := by
  intro x d h
  obtain ⟨k, u⟩ := kinInDistress K D U kin distress x d
  exact duty x k u h

-- SMR-016 · 时习如何使所学成熟
theorem practiceToJoy {X : Type} (L R F J : X → Prop)
    (practice : ∀ x, L x → R x → F x) (joy : ∀ x, F x → J x)
    (someWork : ∃ x, L x ∧ R x) : ∃ x, F x ∧ J x := by
  obtain ⟨x, l, r⟩ := someWork
  have f := practice x l r
  exact ⟨x, f, joy x f⟩

-- SMR-017 · 从“在我”到“说”
theorem appropriation : ∃ R I F J : Prop, (R → I) ∧ (I → J) ∧ R ∧ J ∧ ¬ F := by
  exact ⟨True, True, False, True, id, id, trivial, trivial, id⟩

-- SMR-018 · 从“罔”“殆”回看求心与习事
theorem noNeglect (L S W D : Prop) (loss : L → ¬ S → W) (risk : S → ¬ L → D)
    (start : L ∨ S) (clear : ¬ W) (safe : ¬ D) : ¬ ¬ L ∧ ¬ ¬ S := by
  cases start with
  | inl l => exact ⟨fun nl => nl l, fun ns => clear (loss l ns)⟩
  | inr s => exact ⟨fun nl => safe (risk s nl), fun ns => ns s⟩

-- SMR-019 · 不尽知而能如实自认
theorem acknowledgedLimit : ∃ K A : Bool → Prop, K false ∧ ¬ K true ∧
    (∀ x, A x ↔ K x) ∧ ¬ (∀ x, K x) := by
  have n : ¬ (true = false) := fun e => Bool.false_ne_true e.symm
  exact ⟨fun i => i = false, fun i => i = false, rfl, n,
    fun _ => Iff.rfl, fun all => n (all true)⟩

-- SMR-020 · 各有所知与穷尽诸理
theorem eachAndAll : ∃ K H : Bool → Bool → Prop,
    (∀ p, ∃ r, K p r) ∧ (∀ x, ∃ r, H x r) ∧ ∃ p x, ∀ r, H x r → ¬ K p r := by
  refine ⟨Eq, Eq, fun p => ⟨p, rfl⟩, fun x => ⟨x, rfl⟩, false, true, ?_⟩
  intro r hr hk
  exact Bool.false_ne_true (hk.trans hr.symm)

-- SMR-021 · 由一处未穷定位知的缺口
theorem noGap {R : Type} (E : R → Prop) (K : Prop)
    (gap : (∃ r, ¬ E r) → ¬ K) (k : K) : ∀ r, ¬ ¬ E r := by
  exact fun r missed => gap ⟨r, missed⟩ k

-- SMR-022 · 每次都有进展与一旦贯通
theorem progressWithoutBreakthrough : ∃ E : Nat → Nat → Prop, (∀ n r, E n r → E (n + 1) r) ∧
    (∀ r, ∃ n, E n r) ∧ (∀ n, ∃ r, ¬ E n r) := by
  exact ⟨fun n r => r ≤ n, fun _ _ h => Nat.le.step h,
    fun r => ⟨r, Nat.le_refl r⟩, fun n => ⟨n + 1, Nat.not_succ_le_self n⟩⟩

-- SMR-023 · 在逐项进展中仍能有知不尽
theorem progressStillPartial : ∃ E : Nat → Nat → Prop, (∀ n r, E n r → E (n + 1) r) ∧
    (∀ r, ∃ n, E n r) ∧
    ∀ K : Nat → Prop, (∀ n, (∃ r, ¬ E n r) → ¬ K n) → ∀ n, ¬ K n := by
  obtain ⟨E, keep, cover, left⟩ := progressWithoutBreakthrough
  refine ⟨E, keep, cover, ?_⟩
  intro K gap n k
  obtain ⟨r, miss⟩ := left n
  exact noGap (E n) (K n) (gap n) k r miss

-- SMR-024 · “可得而实”的模态
theorem sincerityPossible : ∃ (K E : Bool → Prop) (A : Bool → Bool → Prop),
    (∀ s, K s → ∃ t, A s t ∧ E t) ∧ K false ∧ ¬ E false := by
  exact ⟨fun s => s = false, fun t => t = true, fun _ t => t = true,
    fun _ _ => ⟨true, rfl, rfl⟩, rfl, Bool.false_ne_true⟩

-- SMR-025 · 诚意之下如何检出自欺
theorem hiddenIntention {I : Type} (K D : Prop) (E : I → Prop)
    (meaning : D ↔ K ∧ ∃ i, ¬ E i) (k : K) (honest : ¬ D) : ¬ (∃ i, ¬ E i) := by
  exact fun witness => honest (meaning.mpr ⟨k, witness⟩)

-- SMR-026 · 徐爱举例时的“知”
theorem xuAiObjection {P : Type} (R A : P → Prop) (caseInPoint : ∃ p, R p ∧ ¬ A p) :
    ¬ (∀ p, R p → A p) := by
  obtain ⟨p, r, absent⟩ := caseInPoint
  exact fun general => absent (general p r)

-- SMR-027 · 同一个例子在王阳明答语中的位置
theorem claimToKnowledge {P : Type} (R A K : P → Prop) (witness : ∃ p, R p ∧ ¬ A p)
    (criterion : ∀ p, K p → A p) : ∃ p, R p ∧ ¬ K p := by
  obtain ⟨p, r, absent⟩ := witness
  exact ⟨p, r, fun k => absent (criterion p k)⟩

-- SMR-028 · 移用徐爱之例要增加哪一步
theorem failedSubstitution {P : Type} (R A K : P → Prop) (h : ∃ p, R p ∧ ¬ A p)
    (test : ∀ p, K p → A p) : ¬ (∀ p, R p → K p) := by
  intro shift
  exact xuAiObjection R A h (fun p r => test p (shift p r))

-- SMR-029 · 闻与恶的时间位置
theorem smellAtOnce {T : Type} (H D : T → Prop) (R : T → T → Prop)
    (together : ∀ t, H t → D t) :
    ¬ (∃ t u, H t ∧ ¬ D t ∧ R t u ∧ D u) := by
  rintro ⟨t, _, h, no, _⟩
  exact no (together t h)

-- SMR-030 · 鼻塞时所见与所闻
theorem blockedNose : ∃ V H D : Bool → Prop, (∀ t, H t → D t) ∧ V false ∧
    ¬ H false ∧ ¬ D false ∧ H true ∧ ¬ (∀ t, V t → D t) := by
  exact ⟨fun _ => True, fun t => t = true, fun t => t = true, fun _ => id,
    trivial, Bool.false_ne_true, Bool.false_ne_true, rfl,
    fun h => Bool.false_ne_true (h false trivial)⟩

-- SMR-031 · “自痛”的主词不能转移
theorem painSubject : ∃ (P : Bool → Prop) (R : Bool → Bool → Prop),
    (∀ x y, R x y → P y) ∧ ∃ x y, x ≠ y ∧ R x y ∧ ¬ P x := by
  refine ⟨fun p => p = true, fun x y => x = false ∧ y = true, ?_,
    false, true, Bool.false_ne_true, ⟨rfl, rfl⟩, Bool.false_ne_true⟩
  exact fun _ _ h => h.2

-- SMR-032 · 从孺子、鸟兽、草木到瓦石
theorem wideningConcern {X : Type} (C H S L : X → Prop) (b t s : X)
    (bird : C b ∧ ¬ H b) (tree : C t ∧ ¬ S t) (stone : C s ∧ ¬ L s) :
    ¬ (∀ x, C x → H x) ∧ ¬ (∀ x, C x → S x) ∧ ¬ (∀ x, C x → L x) := by
  exact ⟨fun h => bird.2 (h b bird.1), fun h => tree.2 (h t tree.1),
    fun h => stone.2 (h s stone.1)⟩

-- SMR-033 · 由四例说到万物时的根据
theorem fourCases : ∃ C : Nat → Prop, C 0 ∧ C 1 ∧ C 2 ∧ C 3 ∧ ¬ (∀ x, C x) := by
  exact ⟨fun x => x < 4, by decide, by decide, by decide, by decide,
    fun all => Nat.lt_irrefl 4 (all 4)⟩

-- SMR-034 · 本有之仁与显现的时机
theorem manifestCare {P T : Type} (B : P → Prop) (U C : P → T → Prop) (p : P)
    (ground : ∀ q, B q) (manifest : ∀ q t, B q → U q t → C q t)
    (moment : ∃ t, U p t) : ∃ t, C p t := by
  obtain ⟨t, openHeart⟩ := moment
  exact ⟨t, manifest p t (ground p) openHeart⟩

-- SMR-035 · 意所向的事与格物的对象
theorem intentionalObject {I X : Type} (R : I → X → Prop) (G E : I → Prop)
    (W : X → Prop) (A : I → X → Prop) (object : ∀ i, ∃ x, R i x)
    (shortfall : ∀ i x, G i → R i x → ¬ A i x → ¬ W x ∧ ¬ E i) :
    ∀ i, G i → E i → ∃ x, R i x ∧ ¬ ¬ A i x := by
  intro i g e
  obtain ⟨x, focus⟩ := object i
  exact ⟨x, focus, fun n => (shortfall i x g focus n).2 e⟩

-- SMR-036 · 一事未实如何牵动格物与诚意
theorem oneUnfinishedAct (G A W E : Prop) (d : Decidable A)
    (shortfall : G → ¬ A → ¬ W ∧ ¬ E) (g : G) (done : W ∨ E) : A := by
  cases d with
  | isTrue a => exact a
  | isFalse n =>
    obtain ⟨nw, ne⟩ := shortfall g n
    exact (done.elim nw ne).elim

end Roundtrip.SongMing
