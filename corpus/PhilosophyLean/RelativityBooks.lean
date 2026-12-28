/-!
# J. David Velleman, Foundations for Moral Relativism
第二增订版，2015，DOI 10.11647/OBP.0086。正文页加 13 得 PDF 页。
同一文件另收 Brian Weatherson, Knowledge: A Human Interest Story，
2024，DOI 10.11647/OBP.0425。正文页加 9 得 PDF 页。
各章依所属书的题目和页码标注。后列的演绎须具备各条写明的前提。
-/

namespace PhilosophyLean.Velleman

/-! ## I. Introduction, pp. 1–4
维勒曼要说明多种道德何以可能各在当地有效。这要求说明地方风习
怎样有道德的约束力和题材。第 1 页注 2 从近居而须经常交往说起。
第 2 页给出行动分类方面的一项限制。第 3 页谈共享题材，
第 4 页指明第五章在全书中的位置。 -/

variable {A B S : Type}

/-- 第 2 页。若所涉选项从未进入考虑，便谈不上对这次选择已有意见
或有形成意见的根据。这里提取一项必要条件。grasp 记录这种理解
所及的行动描述，issue q a 表示具体选择 q 涉及做法 a。
形成意见还需要什么根据，留给相应的实践情形。 -/
def presupposes {Q : Type} (issue : Q → A → Prop) (grasp : A → Prop)
    (judgment : Q → Prop) :=
  ∀ q, judgment q → ∀ a, issue q a → grasp a

theorem unimagined_option {Q : Type} (issue : Q → A → Prop)
    (grasp : A → Prop) (opinion grounds : Q → Prop)
    (view : presupposes issue grasp opinion)
    (reason : presupposes issue grasp grounds)
    (q : Q) (a : A) (involved : issue q a) (unseen : ¬ grasp a) :
    ¬ opinion q ∧ ¬ grounds q :=
  ⟨fun h => unseen (view q h a involved), fun h => unseen (reason q h a involved)⟩

/-! ## II. Virtual Selves, pp. 18–20
维勒曼提到垃圾消息也能让人看懂，继而考察回信者怎样显出自己
正在和对方谋求相互理解。相邻章节也用 Tracks 标明逐项符合。 -/

def Tracks {Reading Reply : Type} (required actual : Reading → Reply) : Prop :=
  ∀ r, actual r = required r

/-- II, pp. 19–20. A spam bot can send intelligible discourse. Velleman locates a further sign
in the sender's apparent awareness of trying to understand and be understood. The predicates
concern what the message shows about its sender. -/
theorem intelligibleSpam :
    ∀ (M : Type) (intelligible showsAwareness inExchange : M → Prop), (∀ (m : M), (inExchange m) →
      (showsAwareness m)) → (∃ (m : M), (intelligible m) ∧ ¬showsAwareness m) → (∃ (m : M),
      (intelligible m) ∧ ¬inExchange m) ∧ ¬(∀ (m : M), (intelligible m) → (inExchange m)) := by
  intro M intelligible showsAwareness inExchange sign mail
  obtain ⟨m,reads,missing⟩ := mail
  have outside : ¬inExchange m := fun present => missing (sign m present)
  exact ⟨⟨m,reads,outside⟩,fun all => outside (all m reads)⟩

/-! ## III. Morality Here and There, pp. 33–36, 42–43, 47–51
以行动者能按自己的构想把行为组织成可被同伴解读的行动为理想条件。
这里取成功沟通，不把成功列为每次行动的必要条件。 -/

structure Schema (A S : Type) where
  perform : A → S
  interpret : S → A

def Coordinated (s : Schema A S) : Prop :=
  Tracks (fun a => a) (fun a => s.interpret (s.perform a))

theorem public_distinctions (s : Schema A S) (h : Coordinated s)
    {a b : A} (diff : a ≠ b) : s.perform a ≠ s.perform b := by
  intro same
  exact diff ((h a).symm.trans ((congrArg s.interpret same).trans (h b)))

/-- III.1, p. 33 n. 21. Schieffelin’s account of reciprocity among the Kaluli, as quoted on p.
33, allows that a legitimate expectation may be practically hopeless. The expectation in this
result is warranted, whatever the prospect of receiving anything. -/
theorem claimInReciprocity :
    ∀ (P L : Type) (suffers owed expects : P → L → Prop), (∀ (p : P) (l : L), (suffers p l) →
      (owed p l)) → (∀ (p : P) (l : L), (owed p l) → (expects p l)) → ∀ (p : P) (l : L), (suffers
      p l) → (owed p l) ∧ (expects p l) := by
  intro P L suffers owed expects claim ground p l hurt
  have due := claim p l hurt
  exact ⟨due,ground p l due⟩

/-- III.1, p. 33 and n. 21. In Velleman’s interpretation of the quotation, the sufferer’s
reason for the public display is the loss. The premise about grounds is his reading of the
role. It does not prescribe this display whenever a loss occurs. -/
theorem angerAfterLoss :
    ∀ (P L : Type) (suffers owed expects stamps grounds : P → L → Prop), (∀ (p : P) (l : L),
      (suffers p l) → (owed p l)) → (∀ (p : P) (l : L), (owed p l) → (expects p l)) → (∀ (p : P)
      (l : L), (suffers p l) → (expects p l) → (stamps p l) → (grounds p l)) → ∀ (p : P) (l : L),
      (suffers p l) → (stamps p l) → (owed p l) ∧ (grounds p l) := by
  intro P L suffers owed expects stamps grounds claim ground role p l hurt protest
  have owedAndExpected := claimInReciprocity P L suffers owed expects claim ground p l hurt
  exact ⟨owedAndExpected.1,role p l hurt owedAndExpected.2 protest⟩

/-! ## IV. Doables, pp. 55–58, 68–74
人在意向和计划中所用的描述，也得让一同生活的人听懂或看懂。
第 68–69 页的目光涉及被注意的先后以及是否曾招人注意。
先把情形限于每种完整表现有一种解读的图式。 -/

def recognized (s : Schema A S) (a : A) :=
  s.interpret (s.perform a) = a

/-- 若同一表现需被解读成两种行动，至少有一种无法在这套解读模式中
    作为独立选项被辨认。这里直接使用上章对公共区分的要求。 -/
theorem ambiguous_signal (s : Schema A S) {a b : A}
    (diff : a ≠ b) (same : s.perform a = s.perform b) :
    ¬ Coordinated s ∧ ¬ (recognized s a ∧ recognized s b) := by
  refine ⟨fun h => public_distinctions s h diff same,?_⟩
  rintro ⟨ha,hb⟩
  exact diff (Eq.trans (Eq.symm ha) (Eq.trans (congrArg s.interpret same) hb))

/-- 第 73 页。原文以放弃观光去登山为例。记录作此描述的最低条件。
    即便两项皆可考虑，也可能没有谁真的在它们之间作了选择。 -/
def insteadOf (doable : A → Prop) (act forgone : A) :=
  doable act ∧ doable forgone ∧ act ≠ forgone

theorem missing_alternative (doable : A → Prop) (newAct : A)
    (missing : ¬ doable newAct) :
    ∀ a, ¬ insteadOf doable a newAct :=
  fun _ h => missing h.2.1

/-- 第 73 页及注 42。把发明后取得的做法添入可选范围，旧做法仍在。
    比较描述随之增加。维勒曼说这可能改变实践上的考虑。 -/
theorem invention_changes_frame (before after : A → Prop) (newAct : A)
    (kept : ∀ a, before a → after a) (missing : ¬ before newAct)
    (added : after newAct) :
    (∀ a b, insteadOf before a b → insteadOf after a b) ∧
    ∀ a, before a → insteadOf after a newAct ∧ ¬ insteadOf before a newAct := by
  refine ⟨fun a b h => ⟨kept a h.1, kept b h.2.1, h.2.2⟩, ?_⟩
  intro a ha
  have ne : a ≠ newAct := fun eq => missing (eq ▸ ha)
  exact ⟨⟨kept a ha, added, ne⟩, missing_alternative before newAct missing a⟩

/-- V, pp. 88–89. The perspective is that of Velleman speaking as a resident of Greenwich
Village. His attribution of this force to scholarship supplies the major premise. The example
involves no numerical criterion for being widely cited. -/
theorem widelyCitedScholars :
    ∀ (P : Type) (widelyCited reasonToAdmire : P → Prop) (arendt anscombe : P), (∀ (p : P),
      (widelyCited p) → (reasonToAdmire p)) → (widelyCited arendt) → (widelyCited anscombe) →
      (reasonToAdmire arendt) ∧ (reasonToAdmire anscombe) := by
  intro P widelyCited reasonToAdmire arendt anscombe localForce first second
  exact ⟨localForce arendt first,localForce anscombe second⟩

/-- V, pp. 93–94 and nn. 17–19. The quantifier ranges over possible practical frames and the
dependence on sociality holds separately within each. Page 93 note 18 sets epistemic norms
aside. -/
theorem normsOperativeWithinEachPerspective :
    ∀ (C : Type) (frame social interpretEachOther asReader asRead charity generosity : C → Prop),
      (∀ (c : C), (frame c) → (social c)) → (∀ (c : C), (social c) → (interpretEachOther c)) → (∀
      (c : C), (interpretEachOther c) → (asReader c) ∧ (asRead c)) → (∀ (c : C), (asReader c) →
      (charity c)) → (∀ (c : C), (asRead c) → (generosity c)) → ∀ (c : C), (frame c) → (charity c)
      ∧ (generosity c) := by
  intro C frame social interpretEachOther asReader asRead charity generosity needs connection roles first other c existsHere
  obtain ⟨reads,read⟩ := roles c (connection c (needs c existsHere))
  exact ⟨first c reads,other c read⟩

/-- V, pp. 79–81. The example states a target for an explanation. Membership determines the
first argument of the relation. The fact and the descriptions of the proposed actions do not
have a membership clause added to them. -/
theorem needingShelter :
    ∀ (C F A : Type) (favours : C → F → A → Prop) (m k : C) (shelter : F) (leanTo hut : A), leanTo
      ≠ hut → (favours m shelter leanTo) → (favours k shelter hut) → ∃ (f : F) (u v : A), (favours
      m f u) ∧ (favours k f v) ∧ u ≠ v := by
  intro C F A favours m k shelter leanTo hut different one other
  exact ⟨shelter,leanTo,hut,one,other,different⟩

/-- V, pp. 95–96. The existence and salience conditions correspond to Velleman’s repeated
qualifications on page 96. The final link concerns the benefit of doing this job together. The
broader tendency of mores is a further conjecture. -/
theorem aSalientLevelOfEffort :
    ∀ (E : Type) (worksWithoutStrain preferred salient coordinate benefit : E → Prop), (∀ (e : E),
      (worksWithoutStrain e) → (preferred e)) → (∀ (e : E), (preferred e) → (salient e)) → (∀ (e :
      E), (salient e) → (coordinate e)) → (∀ (e : E), (worksWithoutStrain e) → (coordinate e) →
      (benefit e)) → (∃ (e : E), (worksWithoutStrain e)) → ∃ (e : E), (preferred e) ∧ (salient e)
      ∧ (coordinate e) ∧ (benefit e) := by
  intro E worksWithoutStrain preferred salient coordinate benefit attractive standsOut converge effective available
  obtain ⟨e,fits⟩ := available
  have both := attractive e fits
  have clear := standsOut e both
  have together := converge e clear
  exact ⟨e,both,clear,together,effective e fits together⟩

/-- V, pp. 81–83. Page 82 compares considering the fact from within the perspective to feeling
the weight of the rock in one’s hand. The role of consideration is a premise of the account. A
report about another perspective does not supply occupancy. -/
theorem guidedFromAPerspective :
    ∀ (P F A : Type) (weight : P → F → A → Prop) (occupies : P → Prop) (considers : F → Prop)
      (guided : F → A → Prop), (∀ (p : P) (f : F) (a : A), (occupies p) → (weight p f a) →
      (considers f) → (guided f a)) → ∀ (f : F) (a : A), (∃ (p : P), (occupies p) ∧ (weight p f
      a)) → (considers f) → (guided f a) := by
  intro P F A weight occupies considers guided directs f a place think
  obtain ⟨p,here,force⟩ := place
  exact directs p f a here force think

/-- V, pp. 83–85. This starts from the specific account introduced at the end of page 83 as
speculative sociology. The predicates concern requirements of interaction. Success in any
particular exchange is left open. -/
theorem socialityAndInterpretation :
    ∀ (P : Type) (social interpretEachOther interprets interpretable : P → Prop), (∀ (p : P),
      (social p) → (interpretEachOther p)) → (∀ (p : P), (interpretEachOther p) → (interprets p) ∧
      (interpretable p)) → ∀ (p : P), (social p) → (interprets p) ∧ (interpretable p) := by
  intro P social interpretEachOther interprets interpretable requires roles p drive
  exact roles p (requires p drive)

/-- V, pp. 84–85, 93–94. Velleman invokes charity to get a first reading in time and describes
generosity as responding in ways others can read in the same spirit. He names the two together
on pages 93–94. -/
theorem charityAndGenerosity :
    ∀ (P : Type) (social interpretEachOther interprets interpretable charity generosity : P →
      Prop), (∀ (p : P), (social p) → (interpretEachOther p)) → (∀ (p : P), (interpretEachOther p)
      → (interprets p) ∧ (interpretable p)) → (∀ (p : P), (interprets p) → (charity p)) → (∀ (p :
      P), (interpretable p) → (generosity p)) → ∀ (p : P), (social p) → (charity p) ∧ (generosity
      p) := by
  intro P social interpretEachOther interprets interpretable charity generosity needed roles read respond p drive
  have both := socialityAndInterpretation P social interpretEachOther interprets interpretable needed roles p drive
  exact ⟨read p both.1,respond p both.2⟩

/-- V, p. 98 and n. 24. The first argument fixes the way of life already in place. The change
is considered from there. Note 24 expressly sets revolutionary change apart. -/
theorem interpretableFromTheStart :
    ∀ (L F : Type) (reason : L → F → L → Prop) (intelligible : L → F → L → Prop), (∀ (l m : L) (f
      : F), (reason l f m) → (intelligible l f m)) → ∀ (l m : L), (∃ (f : F), (reason l f m)) → ∃
      (f : F), (reason l f m) ∧ (intelligible l f m) := by
  intro L F reason intelligible needed l m available
  obtain ⟨f,basis⟩ := available
  exact ⟨f,basis,needed l m f basis⟩

/-- VII, p. 119. The objects are typed separately because Velleman first reads the tale in
Macbeth’s image and then assesses the attempt to tell it. His initial use of absurd for the
tale belongs to the image, before his reconstruction of Nagel’s later argument. -/
theorem theTaleAndItsTelling :
    ∀ (T A : Type) (tells : A → T → Prop) (signifies : T → Prop) (aspires nonsense ridiculous : A
      → Prop) (emptyTale : T → Prop) (a : A) (t : T), (tells a t) → (aspires a) → ¬signifies t →
      (∀ (u : T), ¬signifies u → (emptyTale u)) → (∀ (x : A) (u : T), (tells x u) → ¬signifies u →
      (nonsense x)) → (∀ (x : A), (aspires x) → (nonsense x) → (ridiculous x)) → (emptyTale t) ∧
      (ridiculous a) := by
  intro T A tells signifies aspires nonsense ridiculous emptyTale a t speak aim nothing empty words failure
  exact ⟨empty t nothing,failure a aim (words a t speak nothing)⟩

/-- VI, p. 109. On p. 109 the sunset and the painting illustrate the reflexive content of
joint attention. The second perception includes the original viewer as seen by the other. Both
places for viewers are interchanged together. -/
theorem sharingTheView :
    ∀ (P X : Type) (joint seesOther seesAnotherSee : P → P → X → Prop), (∀ (p q : P) (x : X),
      (joint p q x) → (seesOther p q x) ∧ (seesAnotherSee p q x)) → (∀ (p q : P) (x : X), (joint p
      q x) → (joint q p x)) → ∀ (p q : P) (x : X), (joint p q x) → ((seesOther p q x) ∧
      (seesAnotherSee p q x)) ∧ ((seesOther q p x) ∧ (seesAnotherSee q p x)) := by
  intro P X joint seesOther seesAnotherSee content reciprocal p q x together
  exact ⟨content p q x together,content q p x (reciprocal p q x together)⟩

/-- VI, p. 109. The stranger is in fact viewing the painting. The label enters as a
possibility from the visitor’s point of view. Velleman also allows uncertainty at the further
level of being seen to look. -/
theorem readingTheLabel :
    ∀ (P X : Type) (joint seesOther seesAnotherSee : P → P → X → Prop) (looking : P → X → Prop),
      (∀ (p q : P) (x : X), (joint p q x) → (seesOther p q x) ∧ (seesAnotherSee p q x)) → (∀ (p q
      : P) (x : X), (joint p q x) → (joint q p x)) → ∀ (p q : P) (x : X), (looking p x) → (looking
      q x) → (¬seesOther p q x ∨ ¬seesAnotherSee p q x) → (looking p x) ∧ (looking q x) ∧ ¬joint p
      q x := by
  intro P X joint seesOther seesAnotherSee looking content reciprocal p q x a b gap
  refine ⟨a,b,fun h => ?_⟩
  have levels := (sharingTheView P X joint seesOther seesAnotherSee content reciprocal p q x h).1
  exact gap.elim (fun missing => missing levels.1) (fun missing => missing levels.2)

/-- VII, p. 127. The text says that the plurality of moralities suggests and may entail a
common function. Their capacity to develop is another premise. The quantifier for a
development remains within the one for a present morality. -/
theorem fromEachExistingMorality :
    ∀ (M F : Type) (moral : M → Prop) (serves : M → F → Prop) (canDevelop : M → M → Prop) (better
      : F → M → M → Prop) (f : F), (∀ (m : M), (moral m) → (serves m f)) → (∀ (m : M), (moral m) →
      (serves m f) → ∃ (n : M), (canDevelop m n) ∧ (serves n f) ∧ (better f n m)) → ∀ (m : M),
      (moral m) → ∃ (n : M), (serves m f) ∧ (canDevelop m n) ∧ (serves n f) ∧ (better f n m) := by
  intro M F moral serves canDevelop better f same growth m h
  have old := same m h
  obtain ⟨n,fromM,also,more⟩ := growth m h old
  exact ⟨n,old,fromM,also,more⟩

end PhilosophyLean.Velleman

namespace PhilosophyLean.Weatherson

/-! ## 1. Overture, pp. 7, 19–23
把“知道”留给外部给定的判断。以下只规定知识在探究中的必要条件。
一本书可以在家里提供知识，在游戏中同样的把握却未必够用。检验固定
阈值时须保持把握程度不变。数值只作序数使用。 -/

variable {Q W Act P : Type}

structure Inquiry (Q P : Type) where
  active : Q → Prop
  required : Q → Prop
  risky : Q → P → Prop
  restricted : Q → P → Prop

def Live (i : Inquiry Q P) (q : Q) := i.active q ∨ i.required q

def Immune (i : Inquiry Q P) (p : P) :=
  ∀ q, Live i q → ¬ i.risky q p

def RespectsIRT (i : Inquiry Q P) (knows : P → Prop) :=
  ∀ p, knows p → Immune i p

theorem no_fixed_threshold {k₁ k₂ : Prop} {c₁ c₂ : Nat}
    (home : k₁) (game : ¬k₂) (same : c₁ = c₂) :
    ¬ ∃ t, (k₁ ↔ t ≤ c₁) ∧ (k₂ ↔ t ≤ c₂) := by
  rintro ⟨t,h₁,h₂⟩
  exact game (h₂.mpr (same ▸ h₁.mp home))

/-! ## 2. Interests, §§2.1–2.2, pp. 25–30；§2.4, pp. 46–48
状态依次记录算术句和历史句的真值，策略依次记录是否选蓝、是否答真。
这些是审议中表征的可能性，包含原书表 4.4 的算术错误列。
以正确的算术为固定点时红真支配蓝真，虽在实际那一列两者都得 50。 -/

abbrev Table (A W : Type) := A → W → Nat

def Best (t : Table Act W) (domain : W → Prop) (a : Act) :=
  ∀ b w, domain w → t b w ≤ t a w

def WeaklyBeats (t : Table Act W) (domain : W → Prop) (a b : Act) :=
  (∀ w, domain w → t b w ≤ t a w) ∧ ∃ w, domain w ∧ t b w < t a w

def StrictlyBeats (t : Table Act W) (domain : W → Prop) (a b : Act) :=
  ∀ w, domain w → t b w < t a w

theorem beaten_not_best {t : Table Act W} {d : W → Prop} {a b : Act}
    (h : WeaklyBeats t d a b) : ¬ Best t d b := by
  rintro best
  obtain ⟨w,hw,lt⟩ := h.2
  exact Nat.not_lt_of_ge (best a w hw) lt

abbrev Pair := Bool × Bool
def redTrue : Pair := (false,true)
def blueTrue : Pair := (true,true)

def prize (a w : Pair) : Nat :=
  if a.2 == (if a.1 then w.2 else w.1) then 50 else 0

def redFixed (w : Pair) := w.1 = true
def blueFixed (w : Pair) := w.2 = true

theorem anisa_risk :
    prize blueTrue (true,true) = 50 ∧ prize redTrue (true,true) = 50 ∧
    WeaklyBeats prize redFixed redTrue blueTrue := by
  refine ⟨rfl,rfl,?_,(true,false),rfl,by decide⟩
  rintro ⟨r,b⟩ h
  change r = true at h
  subst r
  cases b <;> decide

/-- 胜败概率用同一分母的权数 wins, losses 表示。只比较严格优于退出。 -/
def worth (wins losses gain loss : Nat) := losses * loss < wins * gain

theorem extend_scale (x y n : Nat) : x * (y*n) = x*y*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Nat.mul_add,ih,Nat.mul_succ]

theorem positive_scale (x y n : Nat) (h : 0 < n) : x*n < y*n ↔ x < y :=
  ⟨fun a => Nat.lt_of_not_ge (fun b => Nat.not_lt_of_ge (Nat.mul_le_mul_right n b) a),
    fun b => Nat.mul_lt_mul_of_pos_right b h⟩

theorem scale_invariant (w l g d k : Nat) (positive : 0 < k) :
    worth w l (g*k) (d*k) ↔ worth w l g d := by
  unfold worth
  rw [extend_scale,extend_scale]
  exact positive_scale _ _ _ positive

/-- Ch. 2, pp. 47–48. Table 2.1 gives fifty less the fee in both search columns. Write a
dollar as unit small units, with a positive unit for monetary interpretation. The strict
inequality gives the precise condition on a cheap search in this table. -/
theorem cheapSearch :
    ∀ (n m unit cost : Nat), cost ≤ 50 * unit → ((n + m) * cost < m * (50 * unit) ↔ n * (50 *
      unit) < (n + m) * (50 * unit - cost)) := by
  intro n m unit cost bounded
  have h : (n+m)*(50*unit-cost) + (n+m)*cost = n*(50*unit) + m*(50*unit) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel bounded, Nat.add_mul]
  omega

/-! ## 3. Belief, §§3.4–3.6, pp. 65–69, 74–75
Given 量化于可能的问题，Relevant Conditional Questions 只量化于在意的问题。
Answer 可以包含取得结论的步骤。此处以是否把某方案列为最佳作可观察投影。 -/

structure Dispositions (Q W Answer : Type) where
  columns : Q → W → Prop
  invokesDominance : Q → Prop
  interested : Q → Prop
  plain : Q → Answer
  supposing : (W → Prop) → Q → Answer

def Given {R : Type} (d : Dispositions Q W R) (p : W → Prop) :=
  ∃ q, d.invokesDominance q ∧ (∃ w, d.columns q w) ∧
    ∀ w, d.columns q w → p w

def RCQ {R : Type} (d : Dispositions Q W R) (p : W → Prop) :=
  ∀ q, d.interested q → d.plain q = d.supposing p q

def BeliefConditions {R : Type} (d : Dispositions Q W R) (p : W → Prop) :=
  Given d p ∧ RCQ d p

theorem blue_best_assuming_date : Best prize blueFixed blueTrue := by
  rintro ⟨a,v⟩ ⟨r,b⟩ h
  change b = true at h
  subst b
  cases a <;> cases v <;> cases r <;> decide

/-- Ch. 3, pp. 65–69. The two judgments about maximisation are those at issue on page 68. The
possible decision underwriting Given is left unspecified. The use of the present interest
restriction follows page 69. -/
theorem anisaConditionalAnswer :
    ∀ (Q R : Type) (d : (Dispositions Q Pair R)) (maxIncludesBlue : R → Prop) (play : Q), (Given d
      blueFixed) → (Dispositions.interested d play) → ¬(maxIncludesBlue ((Dispositions.plain d
      play))) → (maxIncludesBlue ((Dispositions.supposing d blueFixed play))) → (Given d
      blueFixed) ∧ ¬BeliefConditions d blueFixed := by
  intro Q R d maxIncludesBlue play use active missing included
  refine ⟨use,fun both => missing ?_⟩
  rw [both.2 play active]
  exact included

/-! ## 4. Knowledge, §4.2, pp. 94–98
冰淇淋车博弈。p. 95 同句有 seven 和 1 to 5，依表 4.2、4.3 及十名顾客取
五格。Fin 5 的编号是 0–4。先剔除端点才得到中点处处严格胜出。
两个表是对称博弈中的行方收益，列方互换参数。 -/

abbrev Spot := Fin 5
def sales (a w : Spot) : Nat :=
  if a = w then 5 else if a < w then a.val + w.val + 1 else 9 - a.val - w.val

def inner (w : Spot) := w ≠ 0 ∧ w ≠ 4

theorem first_deletion :
    StrictlyBeats sales (fun _ => True) 1 0 ∧
    StrictlyBeats sales (fun _ => True) 3 4 ∧
    ¬ StrictlyBeats sales (fun _ => True) 2 1 := by
  unfold StrictlyBeats
  decide

theorem second_deletion :
    ∀ a : Spot, inner a → a ≠ 2 → StrictlyBeats sales inner 2 a := by
  unfold StrictlyBeats inner
  decide

def Undominated (t : Table Act W) (d : W → Prop) (chosen : Act) :=
  ∀ other, ¬ StrictlyBeats t d other chosen

theorem centre_only {a : Spot} (first : Undominated sales (fun _ => True) a)
    (second : Undominated sales inner a) : a = 2 := by
  have h : inner a := by
    constructor
    · intro eq
      subst a
      exact first 1 first_deletion.1
    · intro eq
      subst a
      exact first 3 first_deletion.2.1
  exact Decidable.byContradiction (fun ne => second 2 (second_deletion a h ne))

/-! §§4.4–4.5, pp. 102–103, 110–111。KAE 是知识允许排除相反列。
保留两项有争议的决策前提。获准用表中的全列最优项是理性的，而无补偿的
风险在原问题中不理性。由博弈本身不能推出一般 KAE。 -/
def KAE (knows admissible : (W → Prop) → Prop) :=
  ∀ p, knows p → admissible p

theorem loses_date (knows ok : (Pair → Prop) → Prop) (rational : Pair → Prop)
    (exclusion : KAE knows ok)
    (licensed : ∀ d a, ok d → Best prize d a → rational a)
    (avoid : ∀ a b, WeaklyBeats prize redFixed a b → ¬ rational b) :
    ¬ knows blueFixed := by
  intro h
  exact avoid redTrue blueTrue anisa_risk.2.2
    (licensed _ _ (exclusion _ h) blue_best_assuming_date)

/-- Ch. 4, pp. 104–105. Weatherson regards the ordering of likelihoods as quite possible. The
theorem is conditional on that ordering. It concerns different premises in one inquiry. -/
theorem inquiryAndLikelihood :
    ∀ (P : Type) (given : P → Prop) (likelihood : P → Nat) (background date : P), (given
      background) → ¬given date → (likelihood background) ≤ (likelihood date) → ¬(∃ (t : Nat), (∀
      (p : P), (given p) ↔ t ≤ (likelihood p))) := by
  intro P given likelihood background date use check order
  rintro ⟨t,rule⟩
  exact check ((rule date).mpr (Nat.le_trans ((rule background).mp use) order))

/-- Pages 111–112 and 117–118. Joint use is represented by one permitted, nonempty domain throughout which both premises hold. -/
def JointUse (ok : (W → Prop) → Prop) (p q : W → Prop) :=
  ∃ d, ok d ∧ (∃ w, d w) ∧ ∀ w, d w → p w ∧ q w

/-- Ch. 4, pp. 111–112, 117–118. In the application to Morten the coordinates are the
historical claims A and B. A repeated argument of JointUse expresses use of just one premise.
The two-table example isolates the difference in permission. -/
theorem separateUses :
    ∃ (ok : (Pair → Prop) → Prop), (JointUse ok redFixed redFixed) ∧ (JointUse ok blueFixed
      blueFixed) ∧ (∃ (w : Pair), (redFixed w) ∧ (blueFixed w)) ∧ ¬JointUse ok redFixed blueFixed := by
  refine ⟨fun d => d = redFixed ∨ d = blueFixed,⟨redFixed,Or.inl rfl,⟨(true,true),rfl⟩,fun _ h => ⟨h,h⟩⟩,⟨blueFixed,Or.inr rfl,⟨(true,true),rfl⟩,fun _ h => ⟨h,h⟩⟩,⟨(true,true),rfl,rfl⟩,?_⟩
  rintro ⟨d,hd,_,h⟩
  rcases hd with rfl | rfl
  · exact Bool.noConfusion (h (true,false) rfl).2
  · exact Bool.noConfusion (h (false,true) rfl).1

/-- Ch. 4, pp. 115–117, 123. The argument reuses the very same table. Taking the consequence
to be the conjunction models the move on page 117. This is a result on admissible premises,
short of a sufficient condition for knowing the conclusion. -/
theorem sharedConsequence :
    ∀ (W : Type) (ok : (W → Prop) → Prop) (p q r : W → Prop), (JointUse ok p q) → (∀ (w : W), (p
      w) → (q w) → (r w)) → (∃ (d : W → Prop), (ok d) ∧ (∃ (w : W), (d w)) ∧ (∀ (w : W), (d w) →
      (r w))) := by
  intro W ok p q r joint deduce
  obtain ⟨d,ad,live,both⟩ := joint
  exact ⟨d,ad,live,fun w hw => deduce w (both w hw).1 (both w hw).2⟩

/-! ## 5. Inquiry, §§5.1–5.2, pp. 136–138；§§5.5–5.6, pp. 146–149
同一时刻的知识归属于主体。对他进行中或应当进行的探究统一量化。
不能用 p 来独立复核 p，和 p 可能为假，是两种不同的批评。 -/

theorem single_objection {i : Inquiry Q P} {knows : P → Prop}
    (irt : RespectsIRT i knows) {q : Q} {p : P}
    (live : Live i q) (risk : i.risky q p) : ¬ knows p :=
  fun h => irt p h q live risk

theorem required_inquiry {i : Inquiry Q P} {knows : P → Prop}
    (irt : RespectsIRT i knows) {q : Q} {p : P}
    (must : i.required q) (risk : i.risky q p) : ¬ knows p :=
  single_objection irt (Or.inr must) risk

/-- 一个关于同一日期的工作问题和一个重审日期的研究问题。
    后者纳入时，即使前一问题没有反对使用日期的理由，知识的必要条件也失败。 -/
def historian (reopen : Bool) : Inquiry Bool Unit where
  active q := q = false ∨ reopen = true
  required _ := False
  risky q _ := q = true
  restricted _ _ := False

theorem tori_concurrent :
    Immune (historian false) () ∧
    ¬ (historian true).risky false () ∧
    ∀ k, RespectsIRT (historian true) k → ¬ k () := by
  refine ⟨?_,fun h => Bool.noConfusion h,?_⟩
  · intro q live risk
    rcases live with (eq | impossible) | impossible
    · exact Bool.noConfusion (eq.symm.trans risk)
    · exact Bool.noConfusion impossible
    · exact impossible
  · intro k irt
    exact single_objection irt (q := true) (Or.inl (Or.inr rfl)) rfl

def recheck : Inquiry Unit Unit where
  active _ := True
  required _ := False
  risky _ _ := False
  restricted _ _ := True

theorem independent_check :
    RespectsIRT recheck (fun _ => True) ∧ Live recheck () ∧ recheck.restricted () () :=
  ⟨fun _ _ _ _ h => h,Or.inl True.intro,True.intro⟩

/-! ## 6. Ties, §§6.1–6.2, pp. 154–159；§6.7, pp. 176–178
两张钞票同样可能为真。用整数分数表示同分母期望值，把两张均真的
条件记为两个分数同时升到 h。终点相同，计算所用的步骤仍可不同。 -/

inductive Route where
  | compareRisk | takeAsFixed | pick
  deriving DecidableEq

def tieAnswer (route : Route) (x y : Nat) := (decide (x = y),route)

theorem banknotes {v h : Nat} (gap : v < h) :
    (tieAnswer .compareRisk v v).1 = (tieAnswer .takeAsFixed h h).1 ∧
    tieAnswer .compareRisk v v ≠ tieAnswer .takeAsFixed h h ∧
    (tieAnswer .compareRisk v v).1 ≠ (tieAnswer .compareRisk h v).1 ∧
    tieAnswer .pick v v = tieAnswer .pick h h := by
  have ne : h ≠ v := Nat.ne_of_gt gap
  have left : decide (v = v) = true := decide_eq_true rfl
  have right : decide (h = h) = true := decide_eq_true rfl
  have sides := left.trans right.symm
  refine ⟨sides,?_,?_,?_⟩
  · intro same
    exact Route.noConfusion (congrArg Prod.snd same)
  · intro same
    exact Bool.noConfusion (left.symm.trans (same.trans (decide_eq_false ne)))
  · exact congrArg (fun b => (b, Route.pick)) sides

/-- 每轮损失以同一单位折算。研究单次检查成本不变、长期能避免的损失
    也固定的简化策略。benefit 是每轮能避免的损失期望，不是全部风险。 -/
def economical (benefit cost : Nat) := cost < benefit

theorem repeated_check (benefit cost n : Nat) (pos : 0 < n) :
    economical (benefit*n) (cost*n) ↔ economical benefit cost :=
  positive_scale _ _ _ pos

/-- Ch. 6, pp. 159–161, 176–178. Risk weights measure defects actually avoidable by
inspection, with costs on the same scale. Equal stakes impose no equality on inspection costs.
The two comparisons are premises, not measurements. -/
theorem costsOfChecking :
    ∀ (loss cans eggs canCost eggCost n : Nat), 0 < n → cans * loss ≤ canCost → eggCost < eggs *
      loss → ¬(economical (cans * loss * n) (canCost * n)) ∧ (economical (eggs * loss * n)
      (eggCost * n)) := by
  intro loss cans eggs canCost eggCost n pos hard easy
  exact ⟨fun h => Nat.not_lt_of_ge hard ((repeated_check _ _ _ pos).mp h),(repeated_check _ _ _ pos).mpr easy⟩

/-! ## 7. Changes, §§7.2–7.4, pp. 185–186, 189–193
Charlotte 所读版本的内容正确。对纸书购买者，走另一条通道会拿到错版。
只读电子书者没有这种邻近情形。只检验安全条件，不以安全定义知识。 -/

inductive Copy where
  | first | corrected | digital
  deriving DecidableEq

def accurate (c : Copy) := c ≠ .first

def nearby (digitalOnly : Bool) (c : Copy) :=
  if digitalOnly then c = .digital else c ≠ .digital

def SafeMethod (digitalOnly : Bool) :=
  ∀ c, nearby digitalOnly c → accurate c

theorem charlotte :
    accurate .corrected ∧ accurate .digital ∧
    nearby false .corrected ∧ nearby true .digital ∧
    ¬ SafeMethod false ∧ SafeMethod true := by
  refine ⟨?_,?_,?_,?_,fun h => h .first (by unfold nearby; decide) rfl,?_⟩
  · unfold accurate
    decide
  · unfold accurate
    decide
  · unfold nearby
    decide
  · rfl
  · intro c hc
    change c = .digital at hc
    subst c
    unfold accurate
    decide

/-- 若承认 K 案有知识、知识要求安全，两种阅读偏好的知识归属分开。 -/
theorem format_sensitive (knows : Bool → Prop) (kindle : knows true)
    (safety : ∀ b, knows b → SafeMethod b) : knows true ∧ ¬ knows false :=
  ⟨kindle,fun h => charlotte.2.2.2.2.1 (safety false h)⟩

/-! ## 8. Rationality, §8.1, pp. 196–200
柯拉琳看过十亿这个数，现在确信是十。胜败权数可在两者之间自由取值。
改变信封读数足以反转决策，固定的日期把握无需改动。 -/

theorem coraline (w : Nat) (lower : 10 < w) (upper : w < 1000000000) :
    worth w 1 1 10 ∧ ¬ worth w 1 1 1000000000 := by
  unfold worth
  simp only [Nat.one_mul,Nat.mul_one]
  exact ⟨lower,Nat.not_lt_of_ge (Nat.le_of_lt upper)⟩

/-! §8.2, pp. 201–202。把序列按首掷与后段是否出现过正面分类。
B 为至少出现一次正面，C 为首掷以后出现过正面。
书中的无限序列概率论证只取两项概率约束，非负权数共用一个分母。
零权重的可能序列仍保留在决策域内。 -/

def anyHead (w : Pair) := w.1 || w.2
def afterFirst (w : Pair) := w.2
def headsBet (chooseC : Bool) (w : Pair) : Nat :=
  if (if chooseC then afterFirst w else anyHead w) then 1 else 0

theorem weaker_coin_claim_dominates :
    WeaklyBeats headsBet (fun _ => True) false true := by
  refine ⟨?_,(true,false),True.intro,by decide⟩
  rintro ⟨a,b⟩ _
  cases a <;> cases b <;> decide

/-- B、C 的失败权数相同，且前者是后者一半。B 真 C 假的权数不超过
    C 的失败权数。即使它为零，采取 C 仍有可严格改进的情形。 -/
theorem probability_one_and_dominance (failB failC exception : Nat)
    (exchange : failB = failC) (half : failB + failB = failC)
    (subset : exception ≤ failC) :
    failB = 0 ∧ failC = 0 ∧ exception = 0 ∧ ¬ Best headsBet (fun _ => True) true := by
  have zero : failB = 0 := by
    cases failB with
    | zero => rfl
    | succ n =>
      have h : n+1 < n+1 + (n+1) := Nat.add_lt_add_left (Nat.succ_pos n) (n+1)
      exact False.elim ((Nat.ne_of_lt h) (exchange.trans half.symm))
  have zc := exchange.symm.trans zero
  exact ⟨zero,zc,Nat.eq_zero_of_le_zero (zc ▸ subset),
    beaten_not_best weaker_coin_claim_dominates⟩

/-! ## 9. Evidence, §§9.2–9.4, pp. 218–223
表 9.2。人的收益以十分之一效用单位计，解释者的收益仍为 0、1。
true 表示接受赌约，或把 p 计入证据。未计入时 9 次赢 1、1 次输 100
对应总收益 −91。逐个检验纯策略均衡，另验 p. 222 的选择条件。 -/

def human (accept includeP : Bool) : Int :=
  if accept then (if includeP then 10 else 9 - 100) else 0

def interpreter (accept includeP : Bool) : Int :=
  if accept == includeP then 1 else 0

def Nash (a e : Bool) :=
  (∀ b : Bool, human b e ≤ human a e) ∧
  (∀ f : Bool, interpreter a f ≤ interpreter a e)

theorem interpreter_equilibria (a e : Bool) : Nash a e ↔ a = e := by
  unfold Nash
  cases a <;> cases e <;> decide

def RiskTest (a e : Bool) :=
  human a true + human a false ≥ human (!a) true + human (!a) false ∧
  interpreter true e + interpreter false e ≥ interpreter true (!e) + interpreter false (!e)

theorem decline_selected (a e : Bool) :
    Nash a e ∧ RiskTest a e ↔ a = false ∧ e = false := by
  unfold Nash RiskTest
  cases a <;> cases e <;> decide

/-- pp. 221–222。以风险判准选择均衡才得到排除 p。
    两个均衡都通过各自的单方偏离检验。 -/
theorem pareto_and_risk :
    Nash true true ∧ Nash false false ∧
    human true true > human false false ∧
    interpreter true true = interpreter false false ∧
    ¬ RiskTest true true ∧ RiskTest false false := by
  refine ⟨(interpreter_equilibria _ _).mpr rfl,(interpreter_equilibria _ _).mpr rfl,
    by decide,rfl,?_,((decline_selected _ _).mpr ⟨rfl,rfl⟩).2⟩
  intro h
  exact Bool.noConfusion (((decline_selected true true).mp
    ⟨(interpreter_equilibria _ _).mpr rfl,h⟩).1)

/-- 保持相同证据权数 9:1，改变下注失败的代价。这是对表 9.2 的变式。
    计入 p 时，取赌约相对退出的优势为 10 个十分之一单位。不计入时，
    优势为 9 减去输额。只要输额大于 9，两组协调仍构成均衡。 -/
def betReturn (loss : Int) (accept includeP : Bool) : Int :=
  if accept then (if includeP then 10 else 9 - loss) else 0

def screened (loss : Int) (a e : Bool) :=
  (∀ b, betReturn loss b e ≤ betReturn loss a e) ∧
  (∀ f, interpreter a f ≤ interpreter a e) ∧
  betReturn loss (!a) true + betReturn loss (!a) false ≤
    betReturn loss a true + betReturn loss a false ∧
  interpreter true (!e) + interpreter false (!e) ≤
    interpreter true e + interpreter false e

/-- Ch. 9, pp. 221–222, 232. Weatherson changes the loss to fifteen on p. 232. Both games use
prior odds of nine to one. We check mutual best response and the two comparisons of total
payoffs in the book's selection argument. -/
theorem changingTheLoss :
    (∀ (a e : Bool), (screened 100 a e) ↔ a = false ∧ e = false) ∧ (∀ (a e : Bool), (screened 15 a
      e) ↔ a = true ∧ e = true) ∧ (∀ (a e : Bool), (betReturn 100 a e) = (human a e)) := by
  unfold screened
  decide

/-! §§9.6–9.7, pp. 234–238；§9.9, pp. 245–246
证据用实际观察半径表示。归纳的一步容许范围为一英里。合并同心区域
取最大值。p. 236 原书把第三式写为 Γ ∪ Δ ⊨ A，但 p. 234 的 Cut 及
p. 236 紧接着的“五英里”释文均指 B，此处按 B 检验。 -/

def infer (radius conclusion : Nat) := conclusion ≤ radius + 1
def observed (radius claim : Nat) := claim ≤ radius

def CutFor (r : Nat → Nat → Prop) :=
  ∀ g d a b, r g a → r (max a d) b → r (max g d) b

theorem monotone_margin {r s a : Nat} (larger : r ≤ s) (h : infer r a) :
    infer s a := Nat.le_trans h (Nat.succ_le_succ larger)

theorem inductive_cut_fails :
    infer 3 4 ∧ infer (max 4 3) 5 ∧ infer (max 3 3) 4 ∧
    ¬ infer (max 3 3) 5 ∧ ¬ CutFor infer := by
  have first : infer 3 4 := Nat.le_refl 4
  have second : infer (max 4 3) 5 := Nat.le_refl 5
  have fails : ¬ infer (max 3 3) 5 := by unfold infer; decide
  exact ⟨first,second,monotone_margin (show 3 ≤ max 3 3 from Nat.le_refl 3) first,
    fails,fun cut => fails (cut 3 3 4 5 first second)⟩

theorem new_observation (r : Nat) :
    infer r (r+1) ∧ ¬ observed r (r+1) ∧
    ¬ infer r (r+2) ∧ infer (r+1) (r+2) :=
  ⟨Nat.le_refl _,Nat.not_succ_le_self _,Nat.not_succ_le_self _,Nat.le_refl _⟩

/-- 单次推得的中间结论可以免于“可能为假”的批评，但不能扩大观察半径。
    若将中间结论转为新的观察证据，第二步才获许可。 -/
def projection (r : Nat) : Inquiry Nat Nat where
  active _ := True
  required _ := False
  risky _ premise := ¬ infer r premise
  restricted goal premise := infer premise goal ∧ ¬ infer r goal

theorem no_feedback (r : Nat) :
    RespectsIRT (projection r) (infer r) ∧
    (projection r).restricted (r+2) (r+1) ∧
    ¬ (projection (r+1)).restricted (r+2) (r+1) := by
  obtain ⟨_,_,denied,allowed⟩ := new_observation r
  exact ⟨fun _ h _ _ risk => risk h,⟨allowed,denied⟩,fun h => h.2 allowed⟩

def Achieves (success : Act → W → Prop) (d : W → Prop) (a : Act) :=
  ∀ w, d w → success a w

/-- Ch. 10, pp. 247–248. Knowledge enters through joint use. The first premise used on the
domain makes the act necessary for success and the second sufficient. The practical norm is
stated separately. -/
theorem meansAndIntention :
    ∀ (W Act : Type) (a : Act) (success : Act → W → Prop) (ok : (W → Prop) → Prop) (p q : W →
      Prop) (shouldAim : Prop) (oughtIntend : Act → Prop), shouldAim → (JointUse ok p q) → (∀ (w :
      W), (p w) → (∀ (b : Act), (success b w) → b = a)) → (∀ (w : W), (q w) → (success a w)) → (∀
      (d : W → Prop) (x : Act), shouldAim → (ok d) → (∃ (w : W), (d w)) → (Achieves success d x) →
      (∀ (b : Act), (Achieves success d b) → b = x) → (oughtIntend x)) → (∃ (d : W → Prop), (ok d)
      ∧ (∃ (w : W), (d w)) ∧ (Achieves success d a) ∧ (∀ (b : Act), (Achieves success d b) → b =
      a)) ∧ (oughtIntend a) := by
  intro W Act a success ok p q shouldAim oughtIntend goal joint only works norm
  obtain ⟨d,hd,live,both⟩ := joint
  have wins : Achieves success d a := fun v hv => works v (both v hv).2
  have unique : ∀ b, Achieves success d b → b = a := by
    obtain ⟨w,hw⟩ := live
    exact fun b hb => only w (both w hw).1 b (hb w hw)
  exact ⟨⟨d,hd,live,wins,unique⟩,norm d a goal hd live wins unique⟩

/-- Ch. 10, pp. 248–249. One function returns the realized cell for each act at a state.
Equality for the two acts expresses independence. The norm applying strict dominance to the
choice is a premise. -/
theorem partitionAndPreference :
    ∀ (W Act I : Type) (a b : Act) (t : (Table Act W)) (ok : (W → Prop) → Prop) (p q : W → Prop)
      (cell : Act → W → I) (listed : I → Prop) (choosing oughtPreferA : Prop), choosing →
      (JointUse ok p q) → (∀ (w : W), (p w) → (listed ((cell a w))) ∧ (cell a w) = (cell b w)) →
      (∀ (w : W), (q w) → (∀ (i : I), (listed i) → (cell a w) = i → (cell b w) = i → (t b w) < (t
      a w))) → (∀ (d : W → Prop), choosing → (ok d) → (∃ (w : W), (d w)) → (StrictlyBeats t d a b)
      → oughtPreferA) → (∃ (d : W → Prop), (ok d) ∧ (∃ (w : W), (d w)) ∧ (StrictlyBeats t d a b))
      ∧ oughtPreferA := by
  intro W Act I a b t ok p q cell listed choosing oughtPreferA choose joint cover better norm
  obtain ⟨d,ad,live,beats⟩ := sharedConsequence W ok p q (fun w => t b w < t a w) joint
    (fun w hp hq => better w hq (cell a w) (cover w hp).1 rfl (cover w hp).2.symm)
  exact ⟨⟨d,ad,live,beats⟩,norm d choose ad live beats⟩

/-- 第十章第 248–249 页，注 2，参 §4.2 第 94–98 页。若知道对方只会取内侧，知识许可用该表，又准用全表，
两车在每张许可表上都避开严格支配，就都取中央。程序让两车共用知识和许可条件。各自如何知道对方不取端点，须回看第四章的推理。 -/
theorem both_at_centre (a b : Spot) (knows ok : (Spot → Prop) → Prop)
    (exclusion : KAE knows ok) (shared : knows inner)
    (allOpen : ok (fun _ => True))
    (rational : ∀ d, ok d → Undominated sales d a ∧ Undominated sales d b) :
    a = 2 ∧ b = 2 := by
  have first := rational _ allOpen
  have second := rational _ (exclusion _ shared)
  exact ⟨centre_only first.1 second.1,centre_only first.2 second.2⟩

end PhilosophyLean.Weatherson

namespace PhilosophyLean.Velleman

/-! 2015 年第二增订版，以下用正文页码，PDF 页序加 13。 -/

/-- I，页 1–2。对一项不可回避的要求，若约束力及于每位成员，
只从畏惧制裁或渴望合群解释效力，就会漏掉对两者都不在意的成员。
此处检验这两项动机至少具备其一的必要性，不预设存在这样的道德要求。 -/
theorem extrinsic_motives_insufficient {Person : Type}
    (member fear fit binds : Person → Prop)
    (indifferent : ∃ p, member p ∧ ¬ fear p ∧ ¬ fit p)
    (scope : ∀ p, member p → binds p) :
    ¬ (∀ p, member p → binds p → fear p ∨ fit p) := by
  obtain ⟨p,hp,hf,hd⟩ := indifferent
  intro explain
  exact (explain p hp (scope p hp)).elim hf hd

/-- I，页 2–3。把题材看作许多具体事项可涉及的内容。这里检验
一个局部情形。两项要求确有共同题材，其中一项所涉的行动却超出
另一处已有的理解。此处没有把这项假设推广到所有道德要求。 -/
theorem shared_theme_without_clash {A Q T : Type} (issue : Q → A → Prop)
    (grasp : A → Prop) (opinion grounds : Q → Prop) (topic : Q → T)
    (view : presupposes issue grasp opinion)
    (reason : presupposes issue grasp grounds)
    (q r : Q) (a : A) (same : topic q = topic r) (own : opinion r)
    (involved : issue q a) (unseen : ¬ grasp a) :
    (∃ x, opinion x ∧ topic x = topic q) ∧ q ≠ r ∧ ¬ opinion q ∧ ¬ grounds q := by
  have absent := unimagined_option issue grasp opinion grounds view reason q a involved unseen
  exact ⟨⟨r,own,same.symm⟩,fun eq => absent.1 (eq.symm ▸ own),absent⟩

/-- II, pp. 7–9 and n. 3. On the account of spontaneous play in this chapter, how badly the
pirate is hurt may still be open after the pretended stabbing. An enactment here means a
further relevant act such as pretending to die. The original blow is already in the story. -/
theorem woundNeedsSettlement :
    ∀ (S : Type) (blow settled stipulated enacted : S → Prop), (∀ (s : S), (settled s) →
      (stipulated s) ∨ (enacted s)) → (∃ (s : S), (blow s) ∧ ¬stipulated s ∧ ¬enacted s) → (∃ (s :
      S), (blow s) ∧ ¬settled s) ∧ ¬(∀ (s : S), (blow s) → (settled s)) := by
  intro S blow settled stipulated enacted need scene
  obtain ⟨s,hit,unsaid,unplayed⟩ := scene
  have openWound : ¬settled s := fun h => (need s h).elim unsaid unplayed
  exact ⟨⟨s,hit,openWound⟩,fun all => openWound (all s hit)⟩

/-- II, pp. 17–18. The animators describe an early character finding a way out of a
predicament. Velleman observes that this already displays deliberation in pursuit of a desire.
In the scene they credit with the new impression the dog looks towards the camera. Apparent
self-awareness is Velleman's reading of that gesture. -/
theorem deliberationOnScreen :
    ∀ (S : Type) (showsDeliberation seemsToThink seemsAware : S → Prop), (∃ (s : S),
      (showsDeliberation s) ∧ ¬seemsToThink s) → (∃ (s : S), (seemsToThink s) ∧ (seemsAware s)) →
      ¬(∀ (s : S), (showsDeliberation s) → (seemsToThink s)) ∧ (∃ (x y : S), x ≠ y ∧
      (showsDeliberation x) ∧ (seemsToThink y) ∧ (seemsAware y)) := by
  intro S showsDeliberation seemsToThink seemsAware early later
  obtain ⟨x,plans,missing⟩ := early
  obtain ⟨y,thinks,aware⟩ := later
  exact ⟨fun all => missing (all x plans),x,y,fun eq => missing (eq.symm ▸ thinks),
    plans,thinks,aware⟩

/-- V, pp. 84–85. The predicate fits is restricted to cases where charity works as Velleman
describes. The result concerns the attitudes supporting these successful readings. Page 85
allows for eccentricities. -/
theorem beingUnderstoodOnTheFly :
    ∀ (P A : Type) (startsFrom holds : P → A → Prop) (fits : P → P → A → Prop), (∀ (p q : P) (a :
      A), (fits p q a) → (startsFrom p a) ∧ (holds q a)) → (∀ (p : P) (a : A), (startsFrom p a) →
      (holds p a)) → ∀ (p q : P) (a : A), (fits p q a) → (holds p a) ∧ (holds q a) := by
  intro P A startsFrom holds fits fitsHere own p q a success
  have shared := fitsHere p q a success
  exact ⟨own p a shared.1,shared.2⟩

/-- V, pp. 86–87. The subject says that they are serious. Velleman is concerned with
recognizing the way those very words are said. He then discusses matters about which
seriousness is a recognized default. -/
theorem whenSeriousnessIsRecognized :
    ∀ (U : Type) (declares readSeriously helps : U → Prop), (∀ (u : U), (declares u) → (helps u) →
      (readSeriously u)) → ∀ (u : U), (declares u) → ¬readSeriously u → ¬helps u := by
  intro U declares readSeriously helps only u says misses effective
  exact misses (only u says effective)

/-- V, pp. 87–88. These are two of the dissenter’s observations in the imagined community.
They open the discussion of the community’s ordinary responses. The predicates concern actual
admiration in the supposition. -/
theorem theDissenterOnWealth :
    ∀ (P : Type) (rich poor admired : P → Prop), (∃ (p : P), (rich p) ∧ ¬admired p) → (∃ (p : P),
      (poor p) ∧ (admired p)) → (∀ (p : P), (poor p) → ¬rich p) → ¬(∀ (p : P), (rich p) → (admired
      p)) ∧ ¬(∀ (p : P), (admired p) → (rich p)) := by
  intro P rich poor admired first second apart
  obtain ⟨p,wealth,lack⟩ := first
  obtain ⟨q,poverty,respect⟩ := second
  exact ⟨fun allRich => lack (allRich p wealth),fun onlyRich => apart q poverty (onlyRich q respect)⟩

/-- V, pp. 77–79. The equalities encode the identifications available to the traveller in the
inference from the fully spelled out report. Velleman contrasts what is needed for this
inference with what it takes to use the direct answer. -/
theorem theNamedPedestrianAndTheTime :
    ∀ (P T : Type) (ahead : P → T → Prop) (traveller named : P) (now date : T), (ahead named date)
      → traveller = named → now = date → (ahead traveller now) := by
  intro P T ahead traveller named now date report person time
  rw [person,time]
  exact report

/-- V, p. 95 and nn. 20–21. The description follows Velleman’s use of Hume’s rowers on this
page. The conditions concern the boat and the manner of rowing as described there. -/
theorem travellingByRowboat :
    ∀ (T E : Type) (left right : T → E) (forward circles : T → Prop), (∀ (t : T), (left t) ≠
      (right t) → (circles t)) → (∀ (t : T), (forward t) → ¬circles t) → ∀ (t : T), (forward t) →
      (left t) = (right t) := by
  intro T E left right forward circles uneven opposed t going
  exact Classical.byContradiction fun diff => opposed t going (uneven t diff)

end PhilosophyLean.Velleman

namespace PhilosophyLean.Weatherson

/-- Ch. 1, p. 14. The subject is looking for the cat. On the express supposition that the year
of Hannibal's crossing is known and irrelevant, it can be set aside for irrelevance even
though its certainty suffices. Weatherson says it probably should be set aside. -/
theorem hannibalAndTheCat :
    ∀ (P : Type) (known certainEnough irrelevant usable : P → Prop) (year : P), (∀ (p : P), (known
      p) → (certainEnough p)) → (∀ (p : P), (irrelevant p) → ¬usable p) → (known year) →
      (irrelevant year) → (certainEnough year) ∧ ¬usable year := by
  intro P known certainEnough irrelevant usable year knowledge relevance knows unrelated
  exact ⟨knowledge year knows,relevance year unrelated⟩

/-- Ch. 1, pp. 7, 19–20. The proposed threshold is chosen first. Weatherson then describes
evidence just above it and a potentially lethal consequence of being wrong. The premise takes
over his judgment about the case at each such threshold. -/
theorem startingWithAnAllergyJudgment :
    ∀ (T D : Type) (shortOfCertainty : T → Prop) (above : D → T → Prop) (mayAssumeNoAllergy : D →
      Prop), (∀ (t : T), (shortOfCertainty t) → (∃ (d : D), (above d t) ∧ ¬mayAssumeNoAllergy d))
      → ¬(∃ (t : T), (shortOfCertainty t) ∧ (∀ (d : D), (above d t) → (mayAssumeNoAllergy d))) := by
  intro T D shortOfCertainty above mayAssumeNoAllergy examples
  rintro ⟨t,below,rule⟩
  obtain ⟨d,confidence,caution⟩ := examples t below
  exact caution (rule d confidence)

/-- Ch. 1, p. 20. Weatherson explicitly identifies the move from the incorrect answer to an
improper starting point. The proof uses that direction and says nothing about whether a
correct answer secures a proper start. -/
theorem inquiringIntoTheProbability :
    ∀ (P V : Type) (answerIfSettled correctAnswer : P → V) (proper known : P → Prop) (one : V), (∀
      (p : P), (known p) → (proper p)) → (∀ (p : P), (proper p) → (answerIfSettled p) =
      (correctAnswer p)) → ∀ (p : P), (answerIfSettled p) = one → (correctAnswer p) ≠ one → ¬known
      p := by
  intro P V answerIfSettled correctAnswer proper known one start accuracy p settled notOne h
  exact notOne ((accuracy p (start p h)).symm.trans settled)

/-- 书页 13。作者由正理派材料改述的反怀疑论论式。行动要求知识这个方向
    单独不推出每项知识足供任一行动使用。 -/
theorem action_witness {A P : Type} (rational : A → Prop) (based : A → P → Prop)
    (knows : P → Prop) (someAct : ∃ a, rational a)
    (needs : ∀ a, rational a → ∃ p, based a p ∧ knows p) : ∃ p, knows p := by
  obtain ⟨a,ha⟩ := someAct
  obtain ⟨p,_,hp⟩ := needs a ha
  exact ⟨p,hp⟩

/-- 书页 32–33。先按单案三问依次分叉。第二支无须游戏中仍知道。 -/
theorem anisa_families (home reasonable game : Prop) :
    ¬home ∨ (home ∧ reasonable) ∨ (home ∧ ¬reasonable ∧ ¬game) ∨
    (home ∧ ¬reasonable ∧ game) := by
  by_cases h : home
  · by_cases r : reasonable
    · exact Or.inr (Or.inl ⟨h,r⟩)
    · by_cases g : game
      · exact Or.inr (Or.inr (Or.inr ⟨h,r,g⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h,r,g⟩))
  · exact Or.inl h

/-- 书页 33 的跨案分类。“通常知道”另作参数。lost 表示因收到选项而失知，
    不是两个时点的知识真值恰巧不同。存在一个这样的余案就够了。 -/
theorem hero_families {C : Type} (usually : Prop) (home reasonable lost : C → Prop) :
    ¬usually ∨ (usually ∧ ∀ c, home c → reasonable c) ∨
    (usually ∧ ∃ c, home c ∧ ¬reasonable c ∧ lost c) ∨
    (usually ∧ (∃ c, home c ∧ ¬reasonable c) ∧ ∀ c, home c → ¬reasonable c → ¬ lost c) := by
  by_cases u : usually
  · by_cases e : ∃ c, home c ∧ ¬reasonable c
    · by_cases l : ∃ c, home c ∧ ¬reasonable c ∧ lost c
      · exact Or.inr (Or.inr (Or.inl ⟨u,l⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨u,e,fun c h r d => l ⟨c,h,r,d⟩⟩))
    · exact Or.inr (Or.inl ⟨u,fun c h => Classical.byContradiction (fun r => e ⟨c,h,r⟩)⟩)
  · exact Or.inl u

/-! 书页 94–98。以 p 表示所知内容，删掉的是与 p 冲突的列。
旧 KAE 的第二参数在此取“有一张只含 p 列的许可表”。非空是模型补设。
如此不必把恰含全部 p 列的特定表预先当作唯一见证。 -/
def permitsExclusion {W : Type} (allowed : (W → Prop) → Prop) (p : W → Prop) :=
  ∃ d, allowed d ∧ (∃ w, d w) ∧ ∀ w, d w → p w

/-- §4.2 第 94–98 页，表 4.2、4.3。若全表获准，且有一张非空许可表只保留内侧位置，选择在每张许可表上都不受严格支配，那么只能选书中第 3 位（Lean 从 0 起算，a = 2）。只保留内侧中的一部分也行，逐列严格占优会沿删列保留。此处直接给出许可，尚未从相互知识推出。 -/
theorem local_centre (allowed : (Spot → Prop) → Prop) (a : Spot)
    (allOpen : allowed (fun _ => True)) (trim : permitsExclusion allowed inner)
    (avoids : ∀ d, allowed d → Undominated sales d a) : a = 2 := by
  obtain ⟨d,hd,_,sub⟩ := trim
  apply centre_only (avoids _ allOpen)
  intro other strict
  exact avoids d hd other (fun w hw => strict w (sub w hw))

/-- Ch. 4, pp. 94–98. Each player has a knowledge and permission predicate. The inference
starts after both have used the payoff and rationality assumptions to locate the other in the
interior. The argument for KAE as a general principle is separate. -/
theorem mutualExclusion :
    ∀ (leftKnows rightKnows leftPermits rightPermits : (Spot → Prop) → Prop) (a b : Spot), (KAE
      leftKnows ((permitsExclusion leftPermits))) → (KAE rightKnows ((permitsExclusion
      rightPermits))) → (leftKnows inner) → (rightKnows inner) → (leftPermits (fun (_x : Spot) =>
      True)) → (rightPermits (fun (_x : Spot) => True)) → (∀ (d : Spot → Prop), (leftPermits d) →
      (Undominated sales d a)) → (∀ (d : Spot → Prop), (rightPermits d) → (Undominated sales d b))
      → a = 2 ∧ b = 2 := by
  intro leftKnows rightKnows leftPermits rightPermits a b left right hl hr allL allR actL actR
  exact ⟨local_centre leftPermits a allL (left inner hl) actL,local_centre rightPermits b allR (right inner hr) actR⟩

/-- 书页 102–103。若存在任一只保留日期为真之列的许可表，蓝真在其上
    也逐列最佳。把这种存在许可接回原有 loses_date 的推理。 -/
theorem loses_date_by_witness (knows allowed : (Pair → Prop) → Prop)
    (rational : Pair → Prop) (rule : KAE knows (permitsExclusion allowed))
    (licensed : ∀ d a, allowed d → Best prize d a → rational a)
    (avoid : ∀ a b, WeaklyBeats prize redFixed a b → ¬ rational b) :
    ¬ knows blueFixed := by
  apply loses_date knows _ rational rule _ avoid
  rintro p a ⟨d,hd,_,sub⟩ best
  exact licensed d a hd (fun b w hw => best b w (sub w hw))

/-- Ch. 4, pp. 99–100, cf. Ch. 9, pp. 238–239. Read permission as leaving out the cases
incompatible with the proposition. Page 100 considers EAE. Pages 238–239 supply the additional
condition on evidence used in this reconstruction. -/
theorem evidenceAndExclusion :
    ∀ (C : Type) (evidence knows permits basic : C → Prop) (earlier later : C), (∀ (c : C),
      (evidence c) ↔ (permits c)) → (∀ (c : C), (evidence c) ↔ (knows c) ∧ (basic c)) → (permits
      earlier) → ¬permits later → (evidence earlier) ∧ (knows earlier) ∧ ¬evidence later ∧ ((basic
      later) → ¬knows later) ∧ ((knows later) → ¬basic later) := by
  intro C evidence knows permits basic earlier later eae criterion before after
  have e := (eae earlier).mpr before
  have no : ¬ evidence later := fun h => after ((eae later).mp h)
  have both := fun k b => no ((criterion later).mpr ⟨k,b⟩)
  exact ⟨e,((criterion earlier).mp e).1,no,fun b k => both k b,both⟩

end PhilosophyLean.Weatherson

namespace PhilosophyLean.Weatherson

/-- Ch. 4, pp. 98–99. The ranking of the two outcomes is all that is used. Expected return on
the composite state would require weighting the different ways it could obtain. -/
theorem unlistedWinner :
    ∀ (S C : Type) (column : S → C) (returnOfParty : S → Nat) (cancelled newcomer : S), (column
      cancelled) = (column newcomer) → (returnOfParty cancelled) < (returnOfParty newcomer) → ¬(∃
      (pay : C → Nat), (∀ (s : S), (pay ((column s))) = (returnOfParty s))) := by
  intro S C column returnOfParty cancelled newcomer same worse
  rintro ⟨pay,repr⟩
  exact Nat.ne_of_lt worse ((repr _).symm.trans ((congrArg pay same).trans (repr _)))

/-- Ch. 4, pp. 102–103. All four rows and both columns of the printed table are used. With
both truths fixed, Blue True still earns the maximum, but ties Red True. -/
theorem blueOnTableFour :
    (∀ (a : Pair), a ≠ blueTrue → (WeaklyBeats prize blueFixed blueTrue a)) ∧ ¬(WeaklyBeats prize
      (fun (w : Pair) => (blueFixed w) ∧ (redFixed w)) blueTrue redTrue) := by
  constructor
  · rintro ⟨a,b⟩ ne
    refine ⟨blue_best_assuming_date _ ,?_⟩
    cases a <;> cases b
    · exact ⟨(true,true),rfl,by decide⟩
    · exact ⟨(false,true),rfl,by decide⟩
    · exact ⟨(true,true),rfl,by decide⟩
    · exact False.elim (ne rfl)
  · rintro ⟨_,⟨a,b⟩,⟨hb,ha⟩,lt⟩
    change a = true at ha
    change b = true at hb
    subst a
    subst b
    exact Nat.lt_irrefl _ lt

/-- §9.6 书页 235–237。只表示连续覆盖的半径。join 取较大者，因为两份
材料自同一点往外且无缺口。固定余量是本项目的简化。第九章还谈到已忘却根据的推断，见 Passages.Evidence。
原页 236 的第三处字母印 A，按第 234 页规则及随后五英里例应为 B。 -/
def suggests (margin observed target : Nat) := target ≤ observed + margin

theorem marginBreaksCut (d m : Nat) (pos : 0 < m) :
    suggests m d (d+m) ∧ suggests m (max d d) (d+m) ∧
    suggests m (max (d+m) d) (d+m+m) ∧ ¬suggests m (max d d) (d+m+m) := by
  unfold suggests
  omega

/-- pp. 236–237。若每一步合理推得的结果都可无条件作为相同效力的
新依据，任意多轮均可迭代，和给定的单次余量冲突。 -/
theorem noRecycling (d m : Nat) (pos : 0 < m) :
    ¬ ∀ a b, suggests m d a → suggests m a b → suggests m d b := by
  intro cut
  have far := cut (d+m) (d+m+m) (Nat.le_refl _) (Nat.le_refl _)
  have blocked := (marginBreaksCut d m pos).2.2.2
  exact blocked (by simpa using far)

/-- §9.6。复用四参数 CutFor。零余量仅允许缩小观察半径，切成立。
正余量取两次同长跳跃即可反驳，不要求余量为一英里。 -/
theorem cutBoundary (m : Nat) : CutFor (suggests m) ↔ m = 0 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro ne
    obtain ⟨l,_,r,no⟩ := marginBreaksCut 3 m (Nat.pos_of_ne_zero ne)
    exact no (h 3 3 _ _ l r)
  · rintro rfl g d a b h j
    unfold suggests at *
    omega

end PhilosophyLean.Weatherson

namespace PhilosophyLean.Velleman

/-- III.1, pp. 23–27, nn. 1–4, 13–15. Paul explains the objection to leaving a disputant
permanently branded by the need to go on living together. Velleman quotes the account before
turning to permissibility. The constraints here belong to that explanation of settlement. -/
theorem continuingToLiveTogether :
    ∀ (D : Type) (neighbours lastingMark setsApart workable : D → Prop), (∀ (d : D), (lastingMark
      d) → (setsApart d)) → (∀ (d : D), (neighbours d) → (setsApart d) → ¬workable d) → ∀ (d : D),
      (neighbours d) → (workable d) → ¬lastingMark d := by
  intro D neighbours lastingMark setsApart workable mark apart d together accepted lasting
  exact apart d together (mark d lasting) accepted

/-- III.1, pp. 28–31 and n. 19. Note 19 expressly holds fixed the totality of facts taken into
account. Velleman asks what the relativist has to maintain about reasons. The difference in
guidance under that condition enters as the hypothesis. -/
theorem reasonsWithAllFacts :
    ∀ (P F A : Type) (overrides : P → F → A → Prop) (f : F) (a : A), (∃ (p q : P), (overrides p f
      a) ∧ ¬overrides q f a) → ¬(∃ (rule : F → A → Prop), ∀ (p : P) (g : F) (b : A), (overrides p
      g b) ↔ (rule g b)) := by
  intro P F A overrides f a different common
  obtain ⟨p,q,h,n⟩ := different
  obtain ⟨rule,applies⟩ := common
  exact n ((applies q f a).mpr ((applies p f a).mp h))

/-- III.1, p. 29 and n. 18. In note 18 the traveller must still translate north into a
direction such as left or right. The predicate facing records just that further identification
relative to the traveller. The route premise restricts the inference to Velleman’s example. -/
theorem northFromHere :
    ∀ (P R : Type) (north : P → P → Prop) (route : P → P → R → Prop) (a b here : P) (facing : R →
      Prop), (north b a) → here = a → (∀ (x y : P) (r : R), (north y x) → (facing r) → (route x y
      r)) → (∃ (r : R), (facing r)) → ∃ (r : R), (facing r) ∧ (route here b r) := by
  intro P R north route a b here facing position location way found
  obtain ⟨r,h⟩ := found
  rw [location]
  exact ⟨r,h,way a b r position h⟩

/-- III.1, pp. 33, 35–36. Velleman returns to the injured party on p. 36. The call for support
draws its content from the preceding description. It is only one way of specifying what the
role involves on this occasion. -/
theorem enactingTheInjuredRole :
    ∀ (R X : Type) (fulfils does moved : R → X → Prop) (hurt : R) (calls : X → Prop), (∀ (r : R)
      (x : X), (fulfils r x) → (does r x) ∧ (moved r x)) → (∀ (x : X), (does hurt x) → (calls x))
      → ∀ (x : X), (fulfils hurt x) → (calls x) ∧ (moved hurt x) := by
  intro R X fulfils does moved hurt calls role appeal x actual
  obtain ⟨conduct,reason⟩ := role hurt x actual
  exact ⟨appeal x conduct,reason⟩

/-- V, pp. 87–88. The attitudes reached may concern what one wants in a mentor, takes an
interest in, or regrets lacking. The claim about where justification has to lead comes from
Velleman’s account of the imagined discussion. -/
theorem whereAnExplanationOfDissentLeads :
    ∀ (D A : Type) (justified : D → Prop) (leadsTo : D → A → Prop) (ordinary : A → Prop), (∀ (d :
      D), (justified d) → ∃ (a : A), (leadsTo d a) ∧ (ordinary a)) → ∀ (d : D), (∀ (a : A),
      (leadsTo d a) → ¬ordinary a) → ¬justified d := by
  intro D A justified leadsTo ordinary requires d none attempt
  obtain ⟨a,reached,usual⟩ := requires d attempt
  exact none a reached usual

/-- V, pp. 88–90. The premises follow Velleman’s reply on page 89. Explaining why scholarship
counts as a reason within this frame is the further explanatory task he takes up on pages
89–90. -/
theorem referenceFrameAndReason :
    ∀ (F : Type) (isFrame isReason : F → Prop) (admiringScholars scholarship : F), (isFrame
      admiringScholars) → ¬isReason admiringScholars → (isReason scholarship) → admiringScholars ≠
      scholarship ∧ ∃ (f : F), (isFrame f) ∧ ¬isReason f := by
  intro F isFrame isReason admiringScholars scholarship frame background ground
  exact ⟨fun eq => background (eq.symm ▸ ground),admiringScholars,frame,background⟩

end PhilosophyLean.Velleman

namespace PhilosophyLean.Weatherson

/-- Ch. 2, pp. 34–35. Chamari explicitly assents to the whole sentence in the final reply. The
objection presupposes both the assessment of the dialogue on the proposed view and the
inadmissibility of this assent. Weatherson immediately considers resisting the latter. -/
theorem chamariLastAssent :
    ∀ (R : Type) (reply rational moorean : R → Prop) (orthodox : Prop) (last : R), (orthodox → (∀
      (r : R), (reply r) → (rational r))) → (reply last) → (moorean last) → (∀ (r : R), (moorean
      r) → ¬rational r) → ¬orthodox := by
  intro R reply rational moorean orthodox last account given assent objection orth
  exact objection last assent (account orth last given)

/-- Ch. 2, pp. 36–38. This is the metalinguistic proposal discussed on pages 36–37. In the
later variant the date is given before any offer. The later speaker's retrospective denial of
knowledge does not figure as the truth value of an earlier first-person utterance. -/
theorem contextualistAssertion :
    ∀ (C : Type) (responsible trueToSayIKnow : C → Prop) (explaining : C), (∀ (c : C),
      (responsible c) ↔ (trueToSayIKnow c)) → ¬trueToSayIKnow explaining → ¬responsible explaining := by
  intro C responsible trueToSayIKnow explaining standard denied
  exact fun h => denied ((standard explaining).mp h)

/-- §2.3.2，书页 39–41。四个参数表示相应命题已达较高认识标准。
将“赢”简化为规则兑现与所选句为真合取，排除碰巧获奖。规则证言
不优于史实证言是实质补设。第 41 页所列 2 本身带否定，若依印文说
2 为假，取两项均达标即可满足。 -/
theorem strongerTest (rules history redWin blueWin : Prop)
    (redNeeds : redWin → rules)
    (ordering : rules → history) (blueEnough : rules → history → blueWin) :
    ¬ (redWin ∧ ¬ blueWin) ∧ (redWin → ¬ ¬ blueWin) := by
  have push : redWin → blueWin := fun r => blueEnough (redNeeds r) (ordering (redNeeds r))
  exact ⟨fun h => h.2 (push h.1),fun r n => n (push r)⟩

/-- Ch. 2, p. 43. The probability of the arithmetic truth is one on page 43. Retaining a zero-
weight column for a possible mistake in calculation is a representation of deliberation in
this reconstruction. -/
theorem arithmeticBlueUnitWeight :
    let value : Pair → Nat := fun (a : Pair) => 1 * (prize a ((true , true))) + 0 * (prize a
      ((true , false))); (value redTrue) = 50 ∧ (value blueTrue) = 50 ∧ (WeaklyBeats prize
      redFixed redTrue blueTrue) ∧ ¬Best prize redFixed blueTrue ∧ (Best prize (fun (w : Pair) =>
      (redFixed w) ∧ (blueFixed w)) blueTrue) := by
  exact ⟨rfl,rfl,anisa_risk.2.2,beaten_not_best anisa_risk.2.2,
    fun b w h => blue_best_assuming_date b w h.2⟩

/-- Ch. 2, pp. 44–45. The move to ordinary circumstances in Parveen's case uses the invariance
of evidence. Page 44 explicitly allows the logical possibility of making evidence sensitive to
interests while keeping knowledge invariant. This proof treats the probability explanation on
the stated assumptions. -/
theorem parveenEvidence :
    ∀ (P : Type) (ordinaryEvidence gameEvidence probabilityOne fallsShort : P → Prop), (∀ (p : P),
      (ordinaryEvidence p) → (gameEvidence p)) → (∀ (p : P), (gameEvidence p) → (probabilityOne
      p)) → (∀ (p : P), (fallsShort p) → ¬probabilityOne p) → ∀ (p : P), (fallsShort p) →
      ¬gameEvidence p ∧ ¬ordinaryEvidence p := by
  intro P ordinaryEvidence gameEvidence probabilityOne fallsShort persists one short p h
  have absent : ¬gameEvidence p := fun e => short p h (one p e)
  exact ⟨absent,fun e => absent (persists p e)⟩

/-- Ch. 2, p. 51, cf. Ch. 9, pp. 238–239. Page 239 shifts the inquiry to the reliability of
the book. The conditional in the conclusion leaves open whether the fact remains known when
the inquiry changes. -/
theorem historyAndTheBook :
    ∀ (Q P : Type) (known basic evidence : Q → P → Prop) (history reliability : Q) (report : P),
      (∀ (q : Q) (p : P), (evidence q p) ↔ (known q p) ∧ (basic q p)) → (evidence history report)
      → ¬evidence reliability report → (known history report) ∧ (basic history report) ∧ ((known
      reliability report) → ¬basic reliability report) := by
  intro Q P known basic evidence history reliability report criterion before after
  obtain ⟨k,b⟩ := (criterion history report).mp before
  exact ⟨k,b,fun h u => after ((criterion reliability report).mpr ⟨h,u⟩)⟩

/-- Ch. 2, pp. 47–48. Page 47 uses a strict inequality. Substitution from table 2.1 makes
visible the tie at which both options attain the maximum in the table. -/
theorem darjaPayoffs :
    ∀ (n m unit cost : Nat), cost ≤ 50 * unit → ((worth n m cost (50 * unit - cost)) ↔ (n + m) *
      (50 * unit - cost) < n * (50 * unit)) ∧ (m * (50 * unit - cost) = n * cost ↔ (n + m) * (50 *
      unit - cost) = n * (50 * unit)) := by
  intro n m unit cost bounded
  have eq : n*(50*unit-cost) + n*cost = n*(50*unit) := by
    rw [← Nat.mul_add,Nat.sub_add_cancel bounded]
  unfold worth
  rw [Nat.add_mul,← eq]
  omega

/-- Ch. 2, pp. 52–53. Both principles concern answers by B. Treating their question domains as
subsets of a common set is a simplification noted in light of footnote 11. Weatherson endorses
B and leaves contextualism open. -/
theorem attributionRequirements :
    ∀ (Q V : Type) (speaker subject : Q → Prop) (answerB givenB : Q → V) (ascription : Prop),
      ((ascription → (∀ (q : Q), (speaker q) → (answerB q) = (givenB q))) ∧ (ascription → (∀ (q :
      Q), (subject q) → (answerB q) = (givenB q)))) ↔ (ascription → (∀ (q : Q), (speaker q) ∨
      (subject q) → (answerB q) = (givenB q))) := by
  intro Q V speaker subject answerB givenB ascription
  constructor
  · rintro ⟨a,b⟩ h q e
    exact e.elim (a h q) (b h q)
  · intro h
    exact ⟨fun truth q e => h truth q (Or.inl e),fun truth q e => h truth q (Or.inr e)⟩

/-- Ch. 2, pp. 49–50. The question is theoretical in the case of idle reflection at the end of
page 49. The two judgments concerning what it would be rational to prefer are premises of the
argument. -/
theorem anisaMusing :
    ∀ (Q A : Type) (interested : Q → Prop) (answer givenDate : Q → A) (wouldChoose : Q) (preferRed
      indifferent : A) (knows : Prop), (knows → (∀ (q : Q), (interested q) → (answer q) =
      (givenDate q))) → (interested wouldChoose) → (answer wouldChoose) = preferRed → (givenDate
      wouldChoose) = indifferent → preferRed ≠ indifferent → ¬knows := by
  intro Q A interested answer givenDate wouldChoose preferRed indifferent knows standard relevant before after different h
  exact different (before.symm.trans ((standard h wouldChoose relevant).trans after))

/-- Ch. 4, pp. 108–110. The restriction is a suggestion made on page 109. The observation
includes the absence of a call for a violation. The criticism concerns this way of reasoning
and leaves Ada’s knowledge open. -/
theorem adaInference :
    ∀ (P : Type) (entails onlyGrounds : P → P → Prop) (presupposes : P → P → P → Prop) (flawed : P
      → P → Prop) (observed goal matchOn : P), (entails goal matchOn) → (onlyGrounds observed
      goal) → (presupposes observed goal matchOn) → (∀ (a b c : P), (onlyGrounds a b) →
      (presupposes a b c) → (flawed b c)) → (entails goal matchOn) ∧ (flawed goal matchOn) := by
  intro P entails onlyGrounds presupposes flawed observed goal matchOn follows sole needed test
  exact ⟨follows,test _ _ _ sole needed⟩

/-- §4.6.1，书页 113–115。设 A、B 同真权重 n，仅 A 和仅 B 分别权重 m，
m 正。四次比较各自省去公共分母和奖额。以第六章的比较和预设两种步骤
记录同分的理由。只说结果相同，无法担保回答方法相同。 -/
theorem margitSymmetry (n m : Nat) (overlap : 0 < n) (gap : 0 < m) :
    let red := n+m
    let blue := n+m
    red = blue ∧ n < red ∧ n < blue ∧
    (tieAnswer .compareRisk red n).1 = false ∧
    (tieAnswer .compareRisk n blue).1 = false ∧
    (tieAnswer .compareRisk red blue).1 = (tieAnswer .takeAsFixed n n).1 ∧
    tieAnswer .compareRisk red blue ≠ tieAnswer .takeAsFixed n n ∧
    0 < n := by
  have lt : n < n+m := by omega
  refine ⟨rfl,lt,lt,decide_eq_false (Nat.ne_of_gt lt),
    decide_eq_false (Nat.ne_of_lt lt),?_,?_,overlap⟩
  · exact (decide_eq_true (show n+m = n+m from rfl)).trans
      (decide_eq_true (show n = n from rfl)).symm
  · exact fun h => Route.noConfusion (congrArg Prod.snd h)

/-- §4.6.2，书页 117–118。Pair 的两位现在分别为 A、B，算术句另行固定。
删除任一单项的反例列后，红真仍严格胜过至少一列中的蓝真；两项共用才
会把这类列全删尽。因而表中不推得蓝真严格优于红真。 -/
def mortenPrize (a w : Pair) := prize a (true,w.1 && w.2)

theorem mortenChoice :
    WeaklyBeats mortenPrize redFixed redTrue blueTrue ∧
    WeaklyBeats mortenPrize blueFixed redTrue blueTrue ∧
    Best mortenPrize (fun w => redFixed w ∧ blueFixed w) blueTrue ∧
    Best mortenPrize (fun w => redFixed w ∧ blueFixed w) redTrue := by
  have bound : Best mortenPrize (fun _ => True) redTrue := by
    rintro ⟨a,b⟩ ⟨x,y⟩ _
    cases a <;> cases b <;> cases x <;> cases y <;> decide
  refine ⟨⟨fun w _ => bound blueTrue w trivial,(true,false),rfl,by decide⟩,
    ⟨fun w _ => bound blueTrue w trivial,(false,true),rfl,by decide⟩,?_,
    fun a w _ => bound a w trivial⟩
  intro a w hw
  apply blue_best_assuming_date a (true,w.1 && w.2)
  change (w.1 && w.2) = true
  have f : w.1 = true := hw.1
  have s : w.2 = true := hw.2
  rw [f,s]
  rfl

/-- Ch. 4, pp. 118–123. The two coordinates are A and B. Joint use would leave only columns
where the conjunction pays the maximum. Which conjunct is known is a further matter. -/
theorem mortenJointLimit :
    ∀ (ok : (Pair → Prop) → Prop) (rat : Pair → Prop) (ka kb : Prop), (ka → kb → (JointUse ok
      redFixed blueFixed)) → (∀ (d : Pair → Prop) (a : Pair), (ok d) → (∃ (w : Pair), (d w)) →
      (Best mortenPrize d a) → (rat a)) → ¬rat blueTrue → ¬JointUse ok redFixed blueFixed ∧ ¬(ka ∧
      kb) := by
  intro ok rat ka kb joint license noBlue
  have unavailable : ¬ JointUse ok redFixed blueFixed := by
    intro use
    obtain ⟨d,hd,live,sub⟩ := sharedConsequence _ _ _ _ (fun w => redFixed w ∧ blueFixed w) use (fun _ x y => ⟨x,y⟩)
    exact noBlue (license d blueTrue hd live (fun c w h => mortenChoice.2.2.1 c w (sub w h)))
  exact ⟨unavailable,fun h => unavailable (joint h.1 h.2)⟩

end PhilosophyLean.Weatherson

namespace PhilosophyLean.Weatherson

/-! §9.6，书页 234。第一位证人说 Jack 上山，第二位说 Jack 和 Jill
做了同一件事。两种证言的可信度分别留作参数。只在固定背景、不另有
击败理由的片段中，准许采纳报告及依据同行报告传递行动描述。 -/
inductive HillClaim where
  | firstReport | secondReport | jack | together | jill
  deriving DecidableEq

inductive HillProof (firstOK secondOK : Prop) (given : HillClaim → Prop) :
    HillClaim → Prop where
  | cited {c} : given c → HillProof firstOK secondOK given c
  | acceptJack : firstOK → HillProof firstOK secondOK given .firstReport →
      HillProof firstOK secondOK given .jack
  | acceptSame : secondOK → HillProof firstOK secondOK given .secondReport →
      HillProof firstOK secondOK given .together
  | relay : HillProof firstOK secondOK given .jack →
      HillProof firstOK secondOK given .together → HillProof firstOK secondOK given .jill

/-- 书页 234。对第二段证言推导归纳，把每次引用 A 换成由 Γ 得到的
推导。这里的 Cut 依赖规则在扩充前提后仍然有效。 -/
theorem testimonyCut {f s : Prop} {g d : HillClaim → Prop} {a b : HillClaim}
    (left : HillProof f s g a) (right : HillProof f s (fun x => x = a ∨ d x) b) :
    HillProof f s (fun x => g x ∨ d x) b := by
  have lifted : HillProof f s (fun x => g x ∨ d x) a := by
    clear right
    induction left with
    | cited h => exact .cited (Or.inl h)
    | acceptJack ok _ ih => exact .acceptJack ok ih
    | acceptSame ok _ ih => exact .acceptSame ok ih
    | relay _ _ u v => exact .relay u v
  induction right with
  | cited h =>
    rcases h with e | h
    · exact e.symm ▸ lifted
    · exact .cited (Or.inr h)
  | acceptJack ok _ ih => exact .acceptJack ok ih
  | acceptSame ok _ ih => exact .acceptSame ok ih
  | relay _ _ u v => exact .relay u v

/-- 在只给两份证言的片段中，两项采信都不可少。这里排除了其他独立线索。 -/
theorem hillWitnesses (f s : Prop) :
    HillProof f s (fun x => x = .firstReport ∨ x = .secondReport) .jill ↔ f ∧ s := by
  constructor
  · intro h
    cases h with
    | cited e => cases e <;> contradiction
    | relay j t =>
      constructor
      · cases j with
        | cited e => cases e <;> contradiction
        | acceptJack ok _ => exact ok
      · cases t with
        | cited e => cases e <;> contradiction
        | acceptSame ok _ => exact ok
  · rintro ⟨hf,hs⟩
    apply testimonyCut (g := fun x => x = .firstReport)
      (d := fun x => x = .secondReport) (a := .jack)
    · exact .acceptJack hf (.cited rfl)
    · exact .relay (.cited (Or.inl rfl)) (.acceptSame hs (.cited (Or.inr rfl)))

/-- 书页 235。A 和 B 都是“会飞”。直接给定的飞行事实与通常由鸟类
身份作出的可推翻判断分开。企鹅信息只阻断后一条途径。 -/
inductive BirdClaim where
  | bird | penguin | flies
  deriving DecidableEq

def flightFrom (p : BirdClaim → Prop) :=
  p .flies ∨ (p .bird ∧ ¬ p .penguin)

/-- 书页 234–235。任一可直接使用已给前提的关系，若把 Cut 限制到
A = B，这一限制恰好就是增加背景不取消第一步。无须假设全体 Cut。 -/
theorem diagonalCut {C : Type} (r : (C → Prop) → C → Prop)
    (premise : ∀ p x, p x → r p x) :
    (∀ (g d : C → Prop) a, r g a → r (fun x => x = a ∨ d x) a →
      r (fun x => g x ∨ d x) a) ↔
    (∀ (g d : C → Prop) a, r g a → r (fun x => g x ∨ d x) a) := by
  constructor
  · intro cut g d a h
    exact cut g d a h (premise _ a (Or.inl rfl))
  · intro mono g d a h _
    exact mono g d a h

theorem tweetyDefeat :
    let g := fun x : BirdClaim => x = .bird
    let d := fun x : BirdClaim => x = .penguin
    flightFrom g ∧ flightFrom (fun x => x = .flies ∨ d x) ∧
      ¬ flightFrom (fun x => g x ∨ d x) := by
  refine ⟨Or.inr ⟨rfl,by decide⟩,Or.inl (Or.inl rfl),?_⟩
  rintro (yes | ⟨_,no⟩)
  · cases yes <;> contradiction
  · exact no (Or.inr rfl)

/-- 书页 235 注 6。设外推上限是已覆盖半径的 k 倍，k 是正整数。
d 正且 k 大于一时，第二次外推到 dk²；只给原观察不能得到这个范围。 -/
def scaledReach (k base goal : Nat) := goal ≤ base*k

theorem scaledJump (d k : Nat) (hd : 0 < d) (hk : 1 < k) :
    scaledReach k d (d*k) ∧ scaledReach k (max d d) (d*k) ∧
    scaledReach k (max (d*k) d) (d*k*k) ∧ ¬scaledReach k (max d d) (d*k*k) := by
  have pos : 0 < k := by omega
  have small : d < d*k := by
    have h := Nat.mul_lt_mul_of_pos_left hk hd
    simpa using h
  have large := (positive_scale d (d*k) k pos).mpr small
  unfold scaledReach
  rw [show max d d = d by omega,show max (d*k) d = d*k by omega]
  exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.not_le_of_lt large⟩

theorem scaledCutBoundary (k : Nat) (positive : 0 < k) :
    CutFor (scaledReach k) ↔ k = 1 := by
  constructor
  · intro cut
    by_cases h : k = 1
    · exact h
    · obtain ⟨l,_,r,fail⟩ := scaledJump 1 k (by decide) (by omega)
      exact False.elim (fail (cut 1 1 _ _ l r))
  · rintro rfl
    have old := (cutBoundary 0).mpr rfl
    simpa [CutFor,scaledReach,suggests] using old

/-- 书页 236。A、B 的原表述是环带。只有把原内圈与相接环带合用，
才得到下一次推理所需的整圆。用自然数标记距离，边界属于内圈。 -/
theorem annulusJoin (d m : Nat) (g : Nat → Prop) :
    ((∀ i, i ≤ d → g i) ∧ (∀ i, d < i → i ≤ d+m → g i)) ↔
      ∀ i, i ≤ d+m → g i := by
  constructor
  · intro h i hi
    by_cases near : i ≤ d
    · exact h.1 i near
    · exact h.2 i (by omega) hi
  · intro h
    exact ⟨fun i hi => h i (by omega),fun i _ hi => h i hi⟩

/-- 书页 236。迈阿密例只比较近程与远程。若背景有固定预测上限，
越过上限后只可取已观察的范围，则短推可行、长推受阻仍与 Cut 相容。 -/
def cappedForecast (limit base goal : Nat) := goal ≤ max base limit

theorem horizonAlone (d m : Nat) (pos : 0 < m) :
    cappedForecast (d+m) d (d+m) ∧ ¬ cappedForecast (d+m) d (d+m+m) ∧
      ¬ cappedForecast (d+m) (d+m) (d+m+m) ∧ CutFor (cappedForecast (d+m)) := by
  unfold CutFor cappedForecast
  refine ⟨by omega,by omega,by omega,?_⟩
  intro g delta a b l r
  omega

/-- 书页 237，对读 238–239。若当下的证据能把外推起点推进到其覆盖界，
而没有另作观察时的全部许可仍受原余量约束，则已推知的边界命题还不能
充当这种证据。取得新观察后，结论改变。未假定一切观察都成为知识。 -/
theorem inferredNotBasic (d m : Nat) (positive : 0 < m)
    (known evidence : Nat → Prop) (first : known (d+m))
    (useEvidence : ∀ a b, evidence a → suggests m a b → suggests m d b) :
    ¬ (∀ a, known a → evidence a) ∧ ¬ evidence (d+m) ∧
      ¬ suggests m d (d+m+m) ∧ suggests m (d+m) (d+m+m) := by
  have far : ¬suggests m d (d+m+m) := by
    simpa using (marginBreaksCut d m positive).2.2.2
  have next : suggests m (d+m) (d+m+m) := Nat.le_refl _
  have no : ¬ evidence (d+m) := fun e => far (useEvidence _ _ e next)
  exact ⟨fun h => no (h _ first),no,far,next⟩

end PhilosophyLean.Weatherson

/-!
Velleman, *Foundations for Moral Relativism*, III.2, pp. 37--51.

The finite examples below separate the scope of a requirement from its content,
and a true named proposition from the self-location needed for guidance.  The
models of Athens and Bali are idealized standards already declared in the main
module; they are not classifications of every member of either society.
-/
namespace PhilosophyLean.Velleman.AristotleInBali

open PhilosophyLean.Velleman

/-- III.2, pp. 37–38. The sentence is held fixed and the referent of here supplies the place
in the proposition. The examples use Velleman’s simplifying account of the two places. -/
theorem languageHereAndThere :
    ∀ (P : Type) (speaks : P → Prop) (content : P → P) (truth : P → P → Prop) (q p : P), (∀ (x :
      P), (content x) = x) → (∀ (x y : P), (truth x y) ↔ (speaks x)) → (speaks q) → ¬speaks p →
      (content q) ≠ (content p) ∧ ∀ (y : P), (truth ((content q)) y) ∧ ¬(truth ((content p)) y) := by
  intro P speaks content truth q p here fixed yes no
  rw [here q,here p]
  exact ⟨fun e => no (e ▸ yes),fun y => ⟨(fixed q y).mpr yes,fun h => no ((fixed p y).mp h)⟩⟩

/-- III.2, pp. 37, 39. The first argument gives the place where the conditional requirement
has force. The second gives the place in its condition. It is the applicability of even the
conditional requirement that Velleman discusses. -/
theorem forceOutsideRome :
    ∀ (P : Type) (holds : P → P → Prop) (rome : P), (∀ (x : P), (holds x rome) → x = rome) → (∃ (x
      : P), x ≠ rome) → ¬(∀ (x y : P), (holds x y)) := by
  intro P holds rome localOnly elsewhere universal
  obtain ⟨x,away⟩ := elsewhere
  exact away (localOnly x (universal x rome))

/-- III.2, pp. 37–38. The substitution represents a step available to a listener who knows
that this place is Quintopino. The location’s name need not enter the instructions once the
speech of the place is given indexically. -/
theorem locatingAConversation :
    ∀ (P L : Type) (localSpeech : P → L → Prop) (here q : P) (spanish : L), (localSpeech q
      spanish) → here = q → ∀ (l : L), l = spanish → (localSpeech here l) := by
  intro P L localSpeech here q spanish atQ present l whichLanguage
  rw [present,whichLanguage]
  exact atQ

/-- III.2, pp. 37–40. Page 38 limits the guidance to someone who wants to be understood by the
local people. Page 40 considers a conversation in which each participant has one language. The
premise about what that aim requires is restricted accordingly. -/
theorem languageOfInterlocutors :
    ∀ (P L : Type) (localSpeech : P → L → Prop) (here q : P) (spanish : L) (aim : Prop) (required
      : L → Prop), (localSpeech q spanish) → here = q → (∀ (l : L), aim → (localSpeech here l) →
      (required l)) → (aim → (required spanish)) := by
  intro P L localSpeech here q spanish aim required spoken situated need intention
  exact need spanish intention (locatingAConversation P L localSpeech here q spanish spoken situated spanish rfl)

/-- III.2, p. 40. Velleman explicitly assumes local contact and monolingual speakers. This
proof traces the coordination through successive contacts. Extending the argument to a whole
region requires connections among its speakers. -/
theorem languageAlongEncounters :
    ∀ (P L : Type) (speaks : P → L → Prop) (talks : P → P → Prop), (∀ (p : P) (l k : L), (speaks p
      l) → (speaks p k) → l = k) → (∀ (p q : P), (talks p q) → ∃ (l : L), (speaks p l) ∧ (speaks q
      l)) → ∀ (p q r : P), (talks p q) → (talks q r) → ∃ (l : L), (speaks p l) ∧ (speaks q l) ∧
      (speaks r l) := by
  intro P L speaks talks one shared p q r left right
  obtain ⟨l,hp,hq⟩ := shared p q left
  obtain ⟨k,hq2,hr⟩ := shared q r right
  have e := one q l k hq hq2
  exact ⟨l,hp,hq,e.symm ▸ hr⟩

/-- III.2, pp. 42–43 and n. 24. Velleman answers the example of playing poorly on purpose by
taking entertaining the child to be the adult’s action. The criterion is his proposed
explanation of the example. -/
theorem entertainingOnCourt :
    ∀ (A : Type) (triesWell triesPoorly doing : A → Prop) (tennis entertain : A), (∀ (a : A),
      (doing a) ↔ (triesWell a)) → (∀ (a : A), (triesPoorly a) → ¬triesWell a) → (triesPoorly
      tennis) → (triesWell entertain) → (doing entertain) ∧ ¬doing tennis ∧ entertain ≠ tennis := by
  intro A triesWell triesPoorly doing tennis entertain account poor losing delight
  have n := poor tennis losing
  refine ⟨(account entertain).mpr delight,fun h => n ((account tennis).mp h),?_⟩
  intro e
  exact n (e ▸ delight)

/-- III.2, pp. 41–42. Page 42 follows Velleman’s account of what he tried to do while giving
this very material as a lecture. The first premise makes explicit how the aim carries through
the particular hierarchy of tasks that he describes. -/
theorem readingALectureWell :
    ∀ (A : Type) (aim : A → Prop) (byWayOf : A → A → Prop) (lecture write read speak : A), (∀ (x y
      : A), (aim x) → (byWayOf x y) → (aim y)) → (byWayOf lecture write) → (byWayOf lecture read)
      → (byWayOf read speak) → (aim lecture) → (aim write) ∧ (aim read) ∧ (aim speak) := by
  intro A aim byWayOf lecture write read speak carry composing reading clear first
  have aloud := carry lecture read first reading
  exact ⟨carry lecture write first composing,aloud,carry read speak aloud clear⟩

/-- III, pp. 49–50. To let someone else recognize a particular activity
    I must anticipate their reading of my performance. Only the cues
    I use enter the calculation. Accuracy on those cues is an assumption. -/
theorem anticipated_uptake {A S : Type} (s : Schema A S) (other : S → A)
    (forecast : ∀ a, s.interpret (s.perform a) = other (s.perform a)) :
    Coordinated s ↔ ∀ a, other (s.perform a) = a := by
  constructor
  · intro h a
    exact (forecast a).symm.trans (h a)
  · intro h a
    exact (forecast a).trans (h a)

/-- III, pp. 49–50. An observer who can distinguish entertaining a
    child from playing to win must have some way of telling the respective
    performances apart. The calculation concerns recognizability. -/

theorem private_collapse_breaks_interpretation {A S : Type} (s : Schema A S)
    (coordinated : Coordinated s) {well badly : A} (different : well ≠ badly)
    (collapsed : s.perform well = s.perform badly) : False :=
  public_distinctions s coordinated different collapsed

/-- III.2, p. 51. The route is considered from its starting point. C may have many more
connections than A. Velleman can allow that comparative judgment while still requiring
guidance from one’s present position. -/
theorem directionsFromWhereOneIs :
    ∀ (L D : Type) (startsAt usable : D → L → Prop) (toB : D → Prop) (a c : L) (route : D), a ≠ c
      → (toB route) → (startsAt route a) → (∀ (d : D) (l k : L), (usable d l) → (startsAt d k) → k
      = l) → (toB route) ∧ ¬usable route c := by
  intro L D startsAt usable toB a c route apart goal origin need
  exact ⟨goal,fun h => apart (need route c a h origin)⟩

end PhilosophyLean.Velleman.AristotleInBali

namespace PhilosophyLean.Weatherson

/-- Table 3.1. The first argument selects B if true and A otherwise.
The second states whether the Red Sox win this year. The table
presupposes their 2004 victory. -/
def redSoxBet (takeB currentWin : Bool) : Nat :=
  if currentWin then (if takeB then 60 else 50) else 0

/-- Ch. 3, pp. 55, 62–65. Sully's table holds the 2004 victory fixed. The possibility he would
concede if pressed suffices to invalidate that dominance comparison when included. Mack's
probabilistic reasoning is described on page 63 without numerical odds. -/
theorem sullyTableAndTheYear :
    (WeaklyBeats redSoxBet (fun (_w : Bool) => True) true false) ∧ (∀ (pay : (Table Bool Pair))
      (kept : Pair → Prop), (kept ((true , false))) → (pay false ((true , false))) = 50 → (pay
      true ((true , false))) = 0 → ¬WeaklyBeats pay kept true false) := by
  constructor
  · refine ⟨?_,true,trivial,by decide⟩
    intro w _
    cases w <;> decide
  · intro pay kept included a b dom
    have h := dom.1 _ included
    rw [a,b] at h
    exact (by decide : ¬ (50:Nat) ≤ 0) h

/-- Ch. 3, pp. 55–56, 58–60. Taking a claim for granted as an input to inquiry gives the sense
of the map analogy on pages 55–56 and 59–60. The premise specifies how the content guiding the
two inquiries differs. Using a more complex model by itself does not specify that difference. -/
theorem mapsAndBeliefs :
    ∀ (Q M P : Type) (steersBy : Q → M) (takesAsTrue : M → P → Prop) (believes : Q → P → Prop) (i
      j : Q) (p : P), (∀ (q : Q) (s : P), (believes q s) ↔ (takesAsTrue ((steersBy q)) s)) →
      (takesAsTrue ((steersBy i)) p) → ¬(takesAsTrue ((steersBy j)) p) → (believes i p) ∧
      ¬believes j p := by
  intro Q M P steersBy takesAsTrue believes i j p identifies present absent
  exact ⟨(identifies i p).mpr present,fun h => absent ((identifies j p).mp h)⟩

/-- Ch. 3, pp. 59–62. The example allows many suitable maps for a walk. Stubbie persists in
using Melways, which gives little topographic information and omits trails. -/
theorem stubbornHiker :
    ∀ (I M : Type) (suits : I → M → Prop) (uses : I → M) (hiking : I) (melways : M), (∀ (i : I),
      (uses i) = melways) → ¬suits hiking melways → ¬(∀ (i : I), (suits i ((uses i)))) ∧ ¬(∃ (i j
      : I), (uses i) ≠ (uses j)) := by
  intro I M suits uses hiking melways stubborn unsuitable
  constructor
  · intro all
    have h := all hiking
    rw [stubborn] at h
    exact unsuitable h
  · rintro ⟨i,j,different⟩
    exact different ((stubborn i).trans (stubborn j).symm)

/-- Ch. 3, pp. 62–65. The table is read as bearing determinate information about the two
results. What the entries presuppose matters even when it is not printed in the headings.
Given quantifies over possible decisions. -/
theorem sullyColumns :
    ∀ (Q R : Type) (d : (Dispositions Q Pair R)) (bets : Q), (Dispositions.invokesDominance d
      bets) → (∀ (w : Pair), (Dispositions.columns d bets w) ↔ (Prod.snd w) = true) → (Given d
      (fun (w : Pair) => (Prod.snd w) = true)) ∧ (Dispositions.columns d bets ((true , true))) ∧
      (Dispositions.columns d bets ((false , true))) ∧ ¬(Dispositions.columns d bets ((true ,
      false))) := by
  intro Q R d bets invokes cols
  have win := (cols (true,true)).mpr rfl
  refine ⟨⟨bets,invokes,⟨_,win⟩,fun w h => (cols w).mp h⟩,win,(cols (false,true)).mpr rfl,?_⟩
  intro h
  exact Bool.noConfusion ((cols (true,false)).mp h)

/-- Ch. 3, pp. 66–67. The two questions with answer two illustrate the role of reasons. The
second component records the part of the way of answering to be compared. In comparing an
ordinary question with a conditional one, the use of the condition itself has to be allowed
for. -/
theorem answerAndGrounds :
    ∀ (R : Type) (first second : Nat × R), (Prod.fst first) = 2 → (Prod.fst second) = 2 →
      (Prod.snd first) ≠ (Prod.snd second) → (Prod.fst first) = (Prod.fst second) ∧ first ≠ second := by
  intro R first second x y grounds
  exact ⟨x.trans y.symm,fun eq => grounds (congrArg Prod.snd eq)⟩

end PhilosophyLean.Weatherson

/-!
J. David Velleman, Foundations for Moral Relativism, 2nd expanded ed. (2015).
IV, VI, VII. Page references below use the printed edition, plus 13 for PDF.
The examples test implications of the readings. A verdict about the practices
reported in the cited ethnographies is not built into the proofs.
-/
namespace PhilosophyLean.Velleman.Doables

open PhilosophyLean.Velleman

variable {A B S W : Type}

/-- IV, pp. 53–54. The quotation turns on knowing how a usual evening is spent. The context
includes who the participants take themselves to be and the sort of occasion. Frequency of
viewing is not used as a measure of this knowledge. -/
theorem aUsualEvening :
    ∀ (P A E : Type) (enacts : P → A → Prop) (knowsHow : P → A → E → Prop) (ordinary : P → E →
      Prop) (television : A) (evening : E), (∀ (p : P) (a : A) (e : E), (enacts p a) → (knowsHow p
      a e) → (ordinary p e)) → ∀ (p : P), (enacts p television) → (knowsHow p television evening)
      → (ordinary p evening) ∧ ∃ (a : A), (knowsHow p a evening) ∧ (enacts p a) := by
  intro P A E enacts knowsHow ordinary television evening usual p turns knows
  exact ⟨usual p television evening turns knows,television,knows,turns⟩

/-- 表现怎样被另一位参与者解读。也供补证中考察转述之用。 -/
def readsAcross (sender : Schema A S) (hearer : Schema B S) (translate : A → B) :=
  ∀ a, hearer.interpret (sender.perform a) = translate a

/-- IV，68–69 页。交往中若有多种目光能被区别，单看眼睛的朝向却
    无法区别其中两项，就不能靠朝向读出全部用意。 -/
theorem gaze_needs_context (s t : Schema A S) (direction : S → W)
    (uptake : readsAcross s t id) (a b : A) (diff : a ≠ b)
    (same : direction (s.perform a) = direction (s.perform b)) :
    ¬ ∃ decode : W → A, ∀ x, decode (direction (s.perform x)) = t.interpret (s.perform x) := by
  rintro ⟨decode,h⟩
  have first : decode (direction (s.perform a)) = a := (h a).trans (uptake a)
  have last : decode (direction (s.perform b)) = b := (h b).trans (uptake b)
  exact diff (first.symm.trans ((congrArg decode same).trans last))

/-- IV, p. 57. Velleman connects what can be done with the concepts that can figure in
intentions. Availability allows for what the agent invents as well as for the socially
provided repertoire. -/
theorem enactingADescription :
    ∀ (P A D : Type) (acts : P → A → Prop) (under : P → A → D → Prop) (available : P → D → Prop),
      (∀ (p : P) (a : A), (acts p a) → ∃ (d : D), (under p a d)) → (∀ (p : P) (a : A) (d : D),
      (under p a d) → (available p d)) → ∀ (p : P) (a : A), (acts p a) → ∃ (d : D), (available p
      d) ∧ (under p a d) := by
  intro P A D acts under available enacting needs p a done
  obtain ⟨d,used⟩ := enacting p a done
  exact ⟨d,needs p a d used,used⟩

/-- IV, pp. 57–58. The group and its accepted system are fixed as in the quotation from
Schutz. In the second use the agent anticipates another’s interpretation of an intended act. -/
theorem typificationsForPlansAndUptake :
    ∀ (P S : Type) (interprets projects : P → P → Prop) (usesForReading usesForPlanning : P → P →
      S → Prop) (system : S), (∀ (p q : P), (interprets p q) → (usesForReading p q system)) → (∀
      (p q : P), (projects p q) → (usesForPlanning p q system)) → ∀ (p q : P), (interprets p q) →
      (projects p q) → ∃ (s : S), (usesForReading p q s) ∧ (usesForPlanning p q s) := by
  intro P S interprets projects usesForReading usesForPlanning system reading plans p q sees aims
  exact ⟨system,reading p q sees,plans p q aims⟩

/-- IV, p. 58 and nn. 8–9. The example concerns the verb named in Velleman’s account. The
inference is limited to information in that verb taken alone. It leaves speakers free to use
context and further description. -/
theorem aSingleVerb :
    ∀ (A V : Type) (verb : A → V) (eating drinking : A), eating ≠ drinking → (verb eating) = (verb
      drinking) → ∀ (read : V → A), (read ((verb eating))) = eating → (read ((verb drinking))) ≠
      drinking := by
  intro A V verb eating drinking separate same read eats drinks
  exact separate (eats.symm.trans ((congrArg read same).trans drinks))

/-- IV, pp. 58–59. The variables name the two greetings as classified in the quotation.
Degrees of warmth and range of movement can supply further information. The proof uses just
the class of greeting. -/
theorem aHandAndAnArmGrip :
    ∀ (G E I : Type) (english : G → E) (ibo : G → I) (hand arm : G), (english hand) ≠ (english
      arm) → (ibo hand) = (ibo arm) → ¬(∃ (f : I → E), (f ((ibo hand))) = (english hand) ∧ (f
      ((ibo arm))) = (english arm)) := by
  intro G E I english ibo hand arm separate same possible
  obtain ⟨f,h,a⟩ := possible
  exact separate (h.symm.trans ((congrArg f same).trans a))

/-- IV, pp. 61–63, esp. p. 62. The examples concern the utterance about hunting. The three
expressions stand for their uses as characterized here. A challenge that misses the point in
this exchange is not a judgment that the speaker may invent a source. -/
theorem reportingAndDenying :
    ∀ (U : Type) (allowsDenial allowsKnownFalse sourceChallenge : U → Prop) (si modal told : U),
      (allowsDenial si) → (allowsKnownFalse si) → ¬sourceChallenge si → ¬allowsDenial modal →
      (sourceChallenge told) → si ≠ modal ∧ si ≠ told ∧ (allowsKnownFalse si) := by
  intro U allowsDenial allowsKnownFalse sourceChallenge si modal told deny known source cannot can
  exact ⟨fun eq => cannot (eq ▸ deny),fun eq => source (eq.symm ▸ can),known⟩

/-- IV, p. 65 and n. 27. The domain is restricted to the cases in the quoted account. The
dependence is on the truth value as perceived. No intention to deceive is a premise of the
attribution. -/
theorem tusInTheReportedUse :
    ∀ (U : Type) (seenAsFalse calledTus repeats : U → Prop), (∀ (u v : U), ((seenAsFalse u) ↔
      (seenAsFalse v)) → ((calledTus u) ↔ (calledTus v))) → ∀ (u v : U), (calledTus u) →
      (seenAsFalse u) → (repeats v) → (seenAsFalse v) → (repeats v) ∧ (calledTus v) := by
  intro U seenAsFalse calledTus repeats depends u v tagged first copy second
  exact ⟨copy,(depends u v ⟨fun _ => second,fun _ => first⟩).mp tagged⟩

/-! IV，69–71 页，VI，108–109 页。交往双方各自认为哪些处境还可能。
任一方引出的任意有限链刻画共同知识。把事实、各知及共同知识分层。
信号是否足够可靠、信心何时算知识，在此都是模型外的认识论问题。 -/
inductive Reach (r : Bool → W → W → Prop) (w : W) : W → Prop where
  | here : Reach r w w
  | step {x y : W} (i : Bool) : Reach r w x → r i x y → Reach r w y

def common (r : Bool → W → W → Prop) (w : W) (p : W → Prop) :=
  ∀ x, Reach r w x → p x

def everyone (r : Bool → W → W → Prop) (w : W) (p : W → Prop) :=
  ∀ i x, r i w x → p x

theorem common_transfer (r : Bool → W → W → Prop) (w : W) (p q : W → Prop)
    (bridge : ∀ x, p x → q x) (hp : common r w p) :
    q w ∧ everyone r w q ∧ common r w q :=
  ⟨bridge w (hp _ .here), fun i x e => bridge x (hp _ (.step i .here e)),
    fun x e => bridge x (hp x e)⟩

/-- IV, pp. 69–70. The relation records which intention figures in the content of which other
intention. The pedestrians do not have to enact their parts before having these intentions. -/
theorem leavingOneAnotherAlone :
    ∀ (I : Type) (leaveAlone : I → Prop) (condition : I → I → Prop) (first second : I),
      (leaveAlone first) → (leaveAlone second) → (condition first second) → (condition second
      first) → ∀ (i : I), i = first ∨ i = second → ∃ (j : I), (leaveAlone j) ∧ (condition i j) ∧
      (condition j i) := by
  intro I leaveAlone condition first second one other forward reverse i which
  rcases which with rfl | rfl
  · exact ⟨second,other,forward,reverse⟩
  · exact ⟨first,one,reverse,forward⟩

/-- IV, p. 70. The requirement linking understanding to shared ways of classifying what can be
intended is Velleman’s claim. The proof uses that requirement throughout the situations under
consideration. -/
theorem knownDoablesForAJointIntention :
    ∀ (W : Type) (r : Bool → W → W → Prop) (w : W) (intentions shared : W → Prop), (common r w
      intentions) → (∀ (x : W), (intentions x) → (shared x)) → (shared w) ∧ (everyone r w shared)
      ∧ (common r w shared) := by
  intro W r w intentions shared joint require
  exact common_transfer r w intentions shared require joint

/-! IV，72–73 页。Broome 例只重建成对的严格选择。给定任意非对称
的选择资料，将“选择 a、放弃 b”作为新单位。记录中的胜项严格优于
其余各项。这一构造保证传递性，却未给出依什么理由作这些区分。 -/
def asymmetric (p : A → A → Prop) := ∀ a b, p a b → ¬ p b a

def transitive (p : A → A → Prop) := ∀ a b c, p a b → p b c → p a c

def splitPreference (p : A → A → Prop) (x y : A × A) := p x.1 x.2 ∧ ¬ p y.1 y.2

def reproduces (p : A → A → Prop) (q : A × A → A × A → Prop) :=
  ∀ a b, q (a,b) (b,a) ↔ p a b

theorem splitting_rationalizes (p : A → A → Prop) (h : asymmetric p) :
    asymmetric (splitPreference p) ∧ transitive (splitPreference p) ∧
    reproduces p (splitPreference p) :=
  ⟨fun _ _ xy yx => xy.2 yx.1,fun _ _ _ xy yz => ⟨xy.1,yz.2⟩,
    fun a b => ⟨fun h' => h'.1,fun h' => ⟨h',h a b h'⟩⟩⟩

/-- IV, p. 72. The three comparisons occur in Broome’s example as recounted on page 72, before
subdividing the descriptions according to what is forgone. -/
theorem threePreferencesInACircle :
    ∀ (A : Type) (p : A → A → Prop) (sightseeing mountain home : A), (asymmetric p) → (p
      sightseeing mountain) → (p mountain home) → (p home sightseeing) → ¬transitive p := by
  intro A p sightseeing mountain home strict first second third trans
  exact strict home sightseeing third (trans sightseeing mountain home first second)

inductive Outing where
  | sights | mountain | home
  deriving DecidableEq

def beats : Outing → Outing → Bool
  | .sights, .mountain | .mountain, .home | .home, .sights => true
  | _, _ => false

def prefers (a b : Outing) := beats a b = true

/-- IV, pp. 72–73. Each pair records what is done and what is forgone, such as mountaineering
instead of sightseeing. This construction shows the possibility of representing the choices.
Broome’s reasons for finding a particular subdivision illuminating are discussed in the prose. -/
theorem broomeSubdividesTheOutings :
    ¬transitive prefers ∧ ∃ (q : (Outing × Outing) → (Outing × Outing) → Prop), (asymmetric q) ∧
      (transitive q) ∧ (reproduces prefers q) := by
  have asym : asymmetric prefers := by
    intro a b
    cases a <;> cases b <;> unfold prefers <;> decide
  have cycle := threePreferencesInACircle Outing prefers .sights .mountain .home asym rfl rfl rfl
  exact ⟨cycle,splitPreference prefers,splitting_rationalizes prefers asym⟩

/-- IV，73–74 页。每项批评说明打算诉诸哪一种实际可行的替代做法。
    它在当地是否突出、批评者是否据此提出异议，都留给具体情境。 -/
def localObjection (options : A → Prop) (act : A) (objects : A → Prop) :=
  ∃ alt, insteadOf options act alt ∧ objects alt

/-- 原书暂许通过民族志已经了解当地可选的各种做法。即使把讨论
    限于已经理解的做法，能就当地选项提出的异议也完全保留。 -/
theorem understanding_and_local_dispute (options understands : A → Prop)
    (act : A) (objects : A → Prop) (learned : ∀ a, options a → understands a) :
    localObjection options act objects ↔
      localObjection (fun a => options a ∧ understands a) act objects := by
  constructor
  · rintro ⟨alt,⟨ha,hb,ne⟩,obj⟩
    exact ⟨alt,⟨⟨ha,learned act ha⟩,⟨hb,learned alt hb⟩,ne⟩,obj⟩
  · rintro ⟨alt,⟨ha,hb,ne⟩,obj⟩
    exact ⟨alt,⟨ha.1,hb.1,ne⟩,obj⟩

end PhilosophyLean.Velleman.Doables

namespace PhilosophyLean.Velleman.Sociality

open PhilosophyLean.Velleman
open PhilosophyLean.Velleman.Doables

variable {W : Type}

/-- VI, pp. 104–105. The three formulations on p. 104 leave the agent open, mention a partner
or leave the first person implicit. The joint plan supplies occupants for the agent position.
The predicates describe the plan's content throughout. -/
theorem hangingTogether :
    ∀ (P A : Type) (hangsIn : P → A → Prop) (jointly : P → A → A → Prop) (me you : A) (p : P), me
      ≠ you → (jointly p me you) → (∀ (q : P) (a b : A), (jointly q a b) → (hangsIn q a) ∧
      (hangsIn q b)) → (hangsIn p me) ∧ (∃ (x : A), (hangsIn p x) ∧ x ≠ me) ∧ (∃ (x : A), (hangsIn
      p x)) := by
  intro P A hangsIn jointly me you p apart together both
  obtain ⟨byMe,byYou⟩ := both p me you together
  exact ⟨byMe,⟨you,byYou,Ne.symm apart⟩,me,byMe⟩

/-- VI, p. 105 and n. 8. For the planner a representation can come true because it guides what
he does. Velleman qualifies the claim about success and in note 8 explicitly calls the
openness epistemic. The two plans here retain his qualification as a premise about what each
can bring about. -/
theorem planGuidesFuture :
    ∀ (P F : Type) (represents : P → F) (canGuide : P → F → Prop) (canBeCorrect : P → Prop) (hang
      sell : P), (represents hang) ≠ (represents sell) → (canGuide hang ((represents hang))) →
      (canGuide sell ((represents sell))) → (∀ (p : P), (canGuide p ((represents p))) →
      (canBeCorrect p)) → (canBeCorrect hang) ∧ (canBeCorrect sell) ∧ ¬(∃ (f : F), ∀ (p : P),
      (canBeCorrect p) → (represents p) = f) := by
  intro P F represents canGuide canBeCorrect hang sell different act trade success
  have h := success hang act
  have s := success sell trade
  refine ⟨h,s,?_⟩
  rintro ⟨f,one⟩
  exact different ((one hang h).trans (one sell s).symm)

/-- VI, p. 106 and nn. 12–13. When telling someone that p, I intend the hearer to believe p by
recognizing this very intention. Velleman finds a conception of the speaker and of the
recognizable intention within that aim. Note 13 limits this use of Grice to telling. -/
theorem tellingRecognised :
    ∀ (U I : Type) (tells conceivesSelf : U → Prop) (aimsByRecognition representsSpeaker
      representsItself : U → I → Prop), (∀ (u : U), (tells u) → (∃ (i : I), (aimsByRecognition u
      i))) → (∀ (u : U) (i : I), (aimsByRecognition u i) → (representsSpeaker u i) ∧
      (representsItself u i)) → (∀ (u : U) (i : I), (representsSpeaker u i) → (conceivesSelf u)) →
      (∀ (u : U), (tells u) → (conceivesSelf u) ∧ (∃ (i : I), (aimsByRecognition u i) ∧
      (representsItself u i))) := by
  intro U I tells conceivesSelf aimsByRecognition representsSpeaker representsItself telling content objective u told
  obtain ⟨i,aim⟩ := telling u told
  obtain ⟨speaker,self⟩ := content u i aim
  exact ⟨objective u i speaker,i,aim,self⟩

/-! VI，108–110 页，对读 IV，69–70 页。前章共同知识用可达路径，
这里检验任意有限次“双方各自看作如此”的展开。不把态度的自指内容
等同于知识，也不假定人逐层执行无穷次心理操作。 -/
def depth (r : Bool → W → W → Prop) (p : W → Prop) : Nat → W → Prop
  | 0,w => p w
  | n+1,w => p w ∧ everyone r w (depth r p n)

theorem all_depths (r : Bool → W → W → Prop) (p : W → Prop) (w : W) :
    (∀ n, depth r p n w) ↔ common r w p := by
  constructor
  · intro h x path
    have persist : ∀ n, depth r p n x := by
      induction path with
      | here => exact h
      | step i _ e ih => exact fun n => (ih (n+1)).2 i _ e
    exact persist 0
  · intro h n
    have expand : ∀ x, Reach r w x → depth r p n x := by
      induction n with
      | zero => exact h
      | succ n ih =>
        intro x path
        exact ⟨h x path,fun i _ e => ih _ (.step i path e)⟩
    exact expand w .here

/-- VI, p. 108 and n. 15. The British publisher’s notice requires a similar condition to be
imposed on the subsequent purchaser. The proof follows this part of the notice, taking
compliance as a premise about each transfer under consideration. -/
theorem uponResale :
    ∀ (X : Type) (recipient : Nat → X) (valid : Nat → Prop) (under : X → Prop), (under ((recipient
      0))) → (∀ (n : Nat), (under ((recipient n))) → (valid n) → (under ((recipient (n + 1))))) →
      ∀ (k : Nat), (∀ (n : Nat), n < k → (valid n)) → (under ((recipient k))) := by
  intro X recipient valid under first transfer k
  induction k with
  | zero => intro _; exact first
  | succ n ih =>
    intro steps
    exact transfer n (ih (fun j h => steps j (Nat.lt.step h))) (steps n (Nat.lt_succ_self n))

/-- VI, p. 108 and n. 15. The condition has a finite statement and leaves the corresponding
requirement for any subsequent purchaser. The last implication is conditional on another
compliant transfer. No infinite sequence of real sales is assumed. -/
theorem passingOnTheCondition :
    ∀ (X : Type) (recipient : Nat → X) (valid : Nat → Prop) (under : X → Prop), (under ((recipient
      0))) → (∀ (n : Nat), (under ((recipient n))) → (valid n) → (under ((recipient (n + 1))))) →
      ∀ (k : Nat), (∀ (n : Nat), n < k → (valid n)) → (under ((recipient k))) ∧ ((valid k) →
      (under ((recipient (k + 1))))) := by
  intro X recipient valid under first transfer k past
  have now := uponResale X recipient valid under first transfer k past
  exact ⟨now,transfer k now⟩

/-- VI, p. 108. The dependency is in what is intended, not in the chronology of making up
one’s mind. Likewise makes the appropriate change of persons each time. -/
theorem likewiseInJointIntention :
    ∀ (I : Type) (counterpart : I → I) (requires : I → I → Prop) (mine yours : I), (counterpart
      mine) = yours → (counterpart yours) = mine → (∀ (i : I), (requires i ((counterpart i)))) →
      (requires mine yours) ∧ (requires yours mine) ∧ (counterpart ((counterpart mine))) = mine := by
  intro I counterpart requires mine yours first second depends
  have a := depends mine
  have b := depends yours
  rw [first] at a
  rw [second] at b
  exact ⟨a,b,(congrArg counterpart first).trans second⟩

/-- VI, pp. 109–110, n. 16. In the museum example the relation to the other’s gaze enters the
content of what the visitor sees. The loss of that presentation when the other looks away is a
premise specific to the described change. -/
theorem lookingAway :
    ∀ (T C : Type) (lookingTogether gaze : T → Prop) (content : T → C) (representsJoint : C →
      Prop) (u v : T), (∀ (t : T), (lookingTogether t) → (representsJoint ((content t)))) → (∀ (t
      : T), ¬gaze t → ¬(representsJoint ((content t)))) → (lookingTogether u) → ¬gaze v → (content
      u) ≠ (content v) := by
  intro T C lookingTogether gaze content representsJoint u v shared away watching gone equal
  have before := shared u watching
  rw [equal] at before
  exact away v gone before

/-- VI, p. 109 n. 16. Note 16 allows the sensory arrangement to remain unchanged. The extra
conclusion about representation by a function is a consequence of that possible case, not an
empirical assertion about changes of gaze in general. -/
theorem coloursAndShapes :
    ∀ (T C F : Type) (lookingTogether gaze : T → Prop) (content : T → C) (field : T → F)
      (representsJoint : C → Prop) (u v : T), (∀ (t : T), (lookingTogether t) → (representsJoint
      ((content t)))) → (∀ (t : T), ¬gaze t → ¬(representsJoint ((content t)))) → (lookingTogether
      u) → ¬gaze v → (field u) = (field v) → ¬(∃ (f : F → C), ∀ (t : T), (content t) = (f ((field
      t)))) := by
  intro T C F lookingTogether gaze content field representsJoint u v shared away watching gone same formula
  have diff := lookingAway T C lookingTogether gaze content representsJoint u v shared away watching gone
  obtain ⟨f,h⟩ := formula
  exact diff ((h u).trans ((congrArg f same).trans (h v).symm))

/-- VI, pp. 107, 110–111. The domain consists of possible occasions of watching the sunset.
The example on p. 111 places the viewer’s undivided attention on the sunset. What remains
implicit is being aware of being there alone and of being aware of it. -/
theorem attentionOnTheSunset :
    ∀ (X : Type) (solitude attendsSelf aware : X → Prop), (∀ (x : X), (solitude x) → (aware x)) →
      (∃ (x : X), (solitude x) ∧ ¬attendsSelf x) → (∃ (x : X), (aware x) ∧ ¬attendsSelf x) ∧ ¬(∀
      (x : X), (aware x) → (attendsSelf x)) := by
  intro X solitude attendsSelf aware needs exampleOf
  obtain ⟨x,alone,n⟩ := exampleOf
  have a := needs x alone
  exact ⟨⟨x,a,n⟩,fun required => n (required x a)⟩

/-- VI, pp. 103–104, 111, 117. Velleman announces this move at the turn of pp. 103–104. The
premise connecting a response to a function with a commitment concerning the capacity is an
evaluative premise. The later discussion of friendship and solitude gives his reasons for
taking it seriously. -/
theorem valuingWhatEnables :
    ∀ (P F C : Type) (values : P → F → Prop) (restsOn : F → C → Prop) (committed : P → C → Prop)
      (functions : F → Prop) (objective : C), (∀ (f : F), (functions f) → (restsOn f objective)) →
      (∀ (p : P) (f : F) (c : C), (values p f) → (restsOn f c) → (committed p c)) → ∀ (p : P), (∃
      (f : F), (functions f) ∧ (values p f)) → (committed p objective) := by
  intro P F C values restsOn committed functions objective depends appreciates p someValue
  obtain ⟨f,selection,value⟩ := someValue
  exact appreciates p f objective value (depends f selection)

/-- VI, p. 101. The fear on p. 101 concerns the absence of any recognizable distinction of
right and wrong. Both predicates are restricted to a recognizably moral sense of permissible
and impermissible. Neither is defined as the negation of the other. -/
theorem absenceOfMoralDistinctions :
    ∀ (W A : Type) (permitted forbidden : W → A → Prop) (w : W), (¬(∃ (a : A), (permitted w a) ∨
      (forbidden w a))) ↔ (∀ (a : A), ¬permitted w a ∧ ¬forbidden w a) := by
  intro W A permitted forbidden w
  constructor
  · intro none a
    exact ⟨fun yes => none ⟨a,Or.inl yes⟩,fun no => none ⟨a,Or.inr no⟩⟩
  · rintro each ⟨a,yes|no⟩
    · exact (each a).1 yes
    · exact (each a).2 no

/-- VI, pp. 116–117. Velleman says that ways of valuing personhood reinforce one another, then
says of loving someone in particular that it enhances friendship and companionship with him.
These predicates record enhancement, not an inference to the existence of a relationship from
a mere encounter. -/
theorem friendshipWithTheBeloved :
    ∀ (P : Type) (loves friendship company : P → P → Prop), (∀ (p q : P), (loves p q) →
      (friendship p q)) → (∀ (p q : P), (loves p q) → (company p q)) → ∀ (p : P), (∃ (q : P),
      (loves p q)) → ∃ (q : P), (loves p q) ∧ (friendship p q) ∧ (company p q) := by
  intro P loves friendship company friendshipEffect companyEffect p who
  obtain ⟨q,love⟩ := who
  exact ⟨q,love,friendshipEffect p q love,companyEffect p q love⟩

end PhilosophyLean.Velleman.Sociality

namespace PhilosophyLean.Velleman.Seriousness

open PhilosophyLean.Velleman

/-- VII, pp. 119–120. The delight Velleman imagines concerns the life of this essay beginning
now. The principle connecting relevance to the present with importance belongs to his reply to
Nagel and ranges here over the facts under discussion. -/
theorem lastingFromNow :
    ∀ (F T : Type) (concerns : F → T → Prop) (matters : F → Prop) (now later : T) (lasts : F), now
      ≠ later → (concerns lasts now) → (concerns lasts later) → (∀ (f : F), (concerns f now) →
      (matters f)) → (concerns lasts later) ∧ (matters lasts) ∧ ¬(∀ (t : T), (concerns lasts t) →
      t = later) := by
  intro F T concerns matters now later lasts different current future relevant
  have distinct : ¬(∀ t, concerns lasts t → t = later) := fun only => different (only now current)
  exact ⟨future,relevant lasts current,distinct⟩

/-- The overlap of speaking and being aware in the accompanying analysis of pp. 121–122. -/
def collision (persists recognizes : Nat → Prop) :=
  ∃ t, persists t ∧ recognizes t

/-- VII, pp. 121–122. Nagel’s first example mentions the vote. Velleman adds the speaker’s
realization. The persistence premise records retention over the episode. The times order
events in this speech only. -/
theorem stillSpeakingAware :
    ∀ (speaking aware : Nat → Prop) (learn : Nat), (aware learn) → (∀ (u v : Nat), u < v → (aware
      u) → (aware v)) → (∃ (t : Nat), learn < t ∧ (speaking t)) → ∃ (t : Nat), learn < t ∧
      (speaking t) ∧ (aware t) := by
  intro speaking aware learn knows retains still
  obtain ⟨t,lt,talk⟩ := still
  exact ⟨t,lt,talk,retains learn t lt knows⟩

/-- VII, pp. 123–124. Velleman considers Nagel’s account of where justifications end. The last
premise connects that account with the unsatisfied demand discussed on pages 122 and 124. The
claim is restricted to this source of doubt. -/
theorem atTheEndOfReasons :
    ∀ (A : Type) (reached satisfied requiresMore doubtful : A → Prop), (∀ (a : A), (reached a) →
      (satisfied a)) → (∀ (a : A), (satisfied a) → ¬requiresMore a) → (∀ (a : A), (doubtful a) →
      (requiresMore a)) → ∀ (a : A), (reached a) → (satisfied a) ∧ ¬requiresMore a ∧ ¬doubtful a := by
  intro A reached satisfied requiresMore doubtful content enough need a endPoint
  have full := content a endPoint
  have no := enough a full
  exact ⟨full,no,fun doubt => no (need a doubt)⟩

/-- VII, p. 122. The invitation gives the range. Within it Velleman sees no answer that would
be the correct one. The predicate inDoubt is restricted to doubt arising from an unmet demand
for justification. -/
theorem noCorrectNumber :
    ∀ (standard required inDoubt : Nat → Prop), (∀ (n : Nat), 1 ≤ n → n ≤ 10 → ¬standard n) → (∀
      (n : Nat), (required n) → (standard n)) → (∀ (n : Nat), (inDoubt n) → (required n)) → ∀ (n :
      Nat), 1 ≤ n → n ≤ 10 → ¬required n ∧ ¬inDoubt n := by
  intro standard required inDoubt free needs criterion n lo hi
  have none : ¬required n := fun h => free n lo hi (needs n h)
  exact ⟨none,fun h => none (criterion n h)⟩

/-- VII, pp. 124–125. The move from a specific detail to the impression of strangeness is made
explicit in Velleman’s reading of the unfamiliar ritual. The premise concerns the outsiders of
this passage. Particularity alone is not used to supply it. -/
theorem fromAParticularStandpoint :
    ∀ (R D P : Type) (feature : R → D → Prop) (peculiar : R → D → Prop) (outsider : P → R → Prop)
      (odd : P → D → Prop) (r : R), (∃ (d : D), (feature r d) ∧ (peculiar r d)) → (∀ (p : P) (d :
      D), (outsider p r) → (peculiar r d) → (odd p d)) → ∀ (p : P), (outsider p r) → ∃ (d : D),
      (feature r d) ∧ (peculiar r d) ∧ (odd p d) := by
  intro R D P feature peculiar outsider odd r specific notice p out
  obtain ⟨d,ofR,itsOwn⟩ := specific
  exact ⟨d,ofR,itsOwn,notice p d out itsOwn⟩

/-- VII, pp. 125–126. Velleman’s only and if on page 126 limit who might see the clash.
Confidence means the undoubting belief of the person described there. The aspiration concerns
valuing independently of contingent features of valuers. -/
theorem theReachOfTheAspiration :
    ∀ (P : Type) (aspires doubts canModerate collisionHere trusts : P → Prop), (∀ (p : P),
      (collisionHere p) → (aspires p) ∧ (doubts p)) → (∀ (p : P), (collisionHere p) → ¬canModerate
      p) → (∀ (p : P), (trusts p) → ¬doubts p) → ∀ (p : P), (trusts p) ∨ (canModerate p) →
      ¬collisionHere p := by
  intro P aspires doubts canModerate collisionHere trusts difficulty unable confident p alternative h
  rcases alternative with trust | lower
  · exact confident p trust (difficulty p h).2
  · exact unable p h lower

/-- VII, pp. 120–121. The two passages Velleman quotes from Nagel concern the action and the
point of attending to one’s own comfort. The question concerns that very point. It is not
translated into a negation of the particular justification. -/
theorem takingAspirin :
    ∀ (A E : Type) (pursues : A → E → Prop) (enough : E → A → Prop) (justified : A → Prop)
      (canQuestion : E → Prop) (pill : A) (relief : E), (pursues pill relief) → (enough relief
      pill) → (∀ (a : A) (e : E), (pursues a e) → (enough e a) → (justified a)) → (canQuestion
      relief) → (justified pill) ∧ ∃ (e : E), (pursues pill e) ∧ (enough e pill) ∧ (canQuestion e) := by
  intro A E pursues enough justified canQuestion pill relief aim reason warrants ask
  exact ⟨warrants pill relief aim reason,relief,aim,reason,ask⟩

/-- VII, p. 121. The domain is restricted to the mouse considered as returning to its life in
Nagel’s supposition. Velleman cites it to explain the coexistence of doubt and seriousness. No
actual capacities of mice are inferred. -/
theorem theMouseRemainsAMouse :
    ∀ (P D A : Type) (becomesAware remains : P → Prop) (cannotAnswer : P → D → Prop)
      (cannotAbandon : P → A → Prop) (m : P), (becomesAware m) → (∀ (p : P), (becomesAware p) →
      (remains p)) → (∀ (p : P), (becomesAware p) → ∃ (d : D), (cannotAnswer p d)) → (∀ (p : P),
      (remains p) → ∃ (a : A), (cannotAbandon p a)) → ∃ (d : D) (a : A), (remains m) ∧
      (cannotAnswer m d) ∧ (cannotAbandon m a) := by
  intro P D A becomesAware remains cannotAnswer cannotAbandon m self same doubts purposes
  have still := same m self
  obtain ⟨d,doubt⟩ := doubts m self
  obtain ⟨a,aim⟩ := purposes m still
  exact ⟨d,a,still,doubt,aim⟩

/-- VII, p. 126, cf. pp. 124–125. Velleman answers the question about his own way of life in
the first person. The dependence of this specific clash on aspiring to transcend specificity
is his proposed account on page 125. -/
theorem beingThisParticularPerson :
    ∀ (P : Type) (knowsPeculiarity wantsToBeEveryman clash : P → Prop) (d : P), (knowsPeculiarity
      d) → ¬wantsToBeEveryman d → (∀ (p : P), (clash p) → (wantsToBeEveryman p)) →
      (knowsPeculiarity d) ∧ ¬clash d := by
  intro P knowsPeculiarity wantsToBeEveryman clash d knows satisfied necessary
  exact ⟨knows,fun h => satisfied (necessary d h)⟩

/-- VII, pp. 126–127. The opening demand is ascribed to many philosophers. Velleman
subsequently disputes it. The demand and the actual conviction are kept distinct, so the
premises do not simply assert and deny that a single person has the conviction. -/
theorem theReductioHeReports :
    ∀ (P : Type) (serious demandsConviction persuaded localOnly conflict : P → Prop), (∀ (p : P),
      (serious p) → (demandsConviction p)) → (∀ (p : P), (localOnly p) → ¬persuaded p) → (∀ (p :
      P), (demandsConviction p) → ¬persuaded p → (conflict p)) → ∀ (p : P), (localOnly p) →
      (serious p) → (demandsConviction p) ∧ ¬persuaded p ∧ (conflict p) := by
  intro P serious demandsConviction persuaded localOnly conflict demands lacks clash p localView persists
  have need := demands p persists
  have without := lacks p localView
  exact ⟨need,without,clash p need without⟩

/-- VII, p. 127. The condition is stated on page 127 and then applied to our own morality. The
possibility occurs in the content of the belief. The proof applies the condition to the
morality about which that belief is held. -/
theorem theBeliefThatSuffices :
    ∀ (P M : Type) (own believesFurther : P → M → Prop) (serious : P → Prop), (∀ (p : P) (m : M),
      (own p m) → (believesFurther p m) → (serious p)) → ∀ (p : P), (∃ (m : M), (own p m) ∧
      (believesFurther p m)) → (serious p) := by
  intro P M own believesFurther serious sufficient p belief
  obtain ⟨m,held,expects⟩ := belief
  exact sufficient p m held expects

end PhilosophyLean.Velleman.Seriousness

namespace PhilosophyLean.Weatherson.ConditionalInquiry

variable {Q W R A : Type}

/-! §3.5 末至 §3.6，书页 69–71。Given 与 RCQ 是对信念的两项检验。
把二者合用的正向资格条件独列，避免以定义偷取作者主张。新关切只增加
一道题时，若支配推理的取用倾向保持不变，判断还取决于新增题的回答。 -/
def BeliefProposal (capable expressible believes : Prop)
    (d : Dispositions Q W R) (p : W → Prop) : Prop :=
  (believes → BeliefConditions d p) ∧
  (capable → expressible → BeliefConditions d p → believes)

def alsoAsk (d : Dispositions Q W R) (newQ : Q) : Dispositions Q W R :=
  { d with interested := fun q => d.interested q ∨ q = newQ }

theorem oneMoreQuestion {capable expressible before after : Prop}
    {d : Dispositions Q W R} {p : W → Prop} {q : Q}
    (old : BeliefProposal capable expressible before d p)
    (now : BeliefProposal capable expressible after (alsoAsk d q) p)
    (agent : capable) (content : expressible) (had : before) :
    after ↔ d.plain q = d.supposing p q := by
  obtain ⟨⟨i,dom,occupied,fixed⟩,stable⟩ := old.1 had
  constructor
  · intro h
    exact (now.1 h).2 q (Or.inr rfl)
  · intro h
    apply now.2 agent content
    refine ⟨⟨i,dom,occupied,fixed⟩,?_⟩
    intro j interested
    rcases interested with oldInterest | rfl
    · exact stable j oldInterest
    · exact h

/-- Ch. 3, pp. 70–71. Seven is the reply understood as about seven. The question contents
determine which replies are acceptable. The application to knowledge depends further on what
it is rational to take for granted at the precision in question. -/
theorem questionsAndAnswers :
    ∀ (Q A S : Type) (wording : Q → S) (accepts : Q → A → Prop) (approx minute : Q) (seven : A),
      (wording approx) = (wording minute) → (accepts approx seven) → ¬accepts minute seven →
      approx ≠ minute ∧ ¬(∀ (q r : Q), (wording q) = (wording r) → q = r) := by
  intro Q A S wording accepts approx minute seven same ok more
  have diff : approx ≠ minute := fun eq => more (eq ▸ ok)
  exact ⟨diff,fun h => diff (h _ _ same)⟩

/-! §3.6，书页 72–75。一个答复可指出某个合格项而不声称已经穷尽。
购物例加一个实际选定的分量，尚未选与已经选共用同一许可集合。 -/
def NamesSome (fits names : A → Prop) :=
  (∃ x, names x) ∧ ∀ x, names x → fits x

def NamesAll (fits names : A → Prop) := ∀ x, fits x ↔ names x

theorem singleAnswer {fits : A → Prop} {x y : A} (one : fits x) (two : fits y)
    (different : y ≠ x) :
    NamesSome fits (fun z => z = x) ∧ ¬ NamesAll fits (fun z => z = x) := by
  refine ⟨⟨⟨x,rfl⟩,?_⟩,fun all => different ((all y).mp two)⟩
  intro z hz
  exact hz.symm ▸ one

def SettledChoice (can : A → Prop) (reply : Option A) :=
  ∃ a, reply = some a ∧ can a

theorem choiceRequiresMore {can : A → Prop} {x y : A} (cx : can x) (cy : can y)
    (ne : x ≠ y) :
    ¬ SettledChoice can none ∧ SettledChoice can (some x) ∧
    SettledChoice can (some y) ∧ ¬ ∃ z, ∀ a, can a → a = z := by
  refine ⟨?_,⟨x,rfl,cx⟩,⟨y,rfl,cy⟩,?_⟩
  · rintro ⟨_,absurd,_⟩
    cases absurd
  · rintro ⟨z,unique⟩
    exact ne ((unique _ cx).trans (unique _ cy).symm)

/-- 把 p 当作已定的一种解释。信息域中的每个状态都满足 p。
这仅表示答案的适用条件，不主张不满足它就一定要执行另一行动。 -/
def FixedIn (domain p : W → Prop) := ∀ w, domain w → p w

/-- Ch. 3, pp. 74–75. The advice is a premise about deliberation with a given diagnosis on a
nonempty range of cases. Fixing the diagnosis is represented by restricting the possibilities.
What to do before that restriction is left open. -/
theorem adviceOnSupposition :
    ∀ (W : Type) (openCases hepatitis : W → Prop) (recommendX : (W → Prop) → Prop) (actual other :
      W), (openCases actual) → (hepatitis actual) → (openCases other) → ¬hepatitis other → (∀ (d :
      W → Prop), (∃ w, d w) → (FixedIn d hepatitis) → (recommendX d)) → ¬FixedIn openCases hepatitis ∧ (∃ (w :
      W), (openCases w) ∧ (hepatitis w)) ∧ (recommendX (fun (w : W) => (openCases w) ∧ (hepatitis
      w))) := by
  intro W openCases hepatitis recommendX actual other live sick alt well advice
  exact ⟨fun h => well (h other alt),⟨_,live,sick⟩,advice _ ⟨actual,live,sick⟩ (fun _ h => h.2)⟩

/-! §3.7，书页 75–76。旧说枚举关心的真值条件 A 和数量题 Q。
keep 是设 A 后所答，add 是再设 p 后所答，权数 yes、no 共用分母。
恒真题作为空条件，非条件回答与单设 p 的比较由这套旧要求推出。 -/
def OldTest {T : Type} (alethic : T → Prop) (quantitative : Q → Prop)
    (keep add : T → Q → R) (yes no : Nat) :=
  (∀ t q, alethic t → quantitative q → keep t q = add t q) ∧ no < yes

/-- Ch. 3, pp. 75–76. The first two predicates mark the yes-or-no and quantitative questions
of interest. Alethic interest does not require the truth of the proposition considered.
Substituting a tautology does not use the credence threshold in the earlier test. -/
theorem emptyAntecedent :
    ∀ (Q R T : Type) (alethic : T → Prop) (quantitative : Q → Prop) (keep add : T → Q → R) (plain
      onP : Q → R) (yes no : Nat) (taut : T), (OldTest alethic quantitative keep add yes no) →
      (alethic taut) → (∀ (q : Q), (keep taut q) = (plain q)) → (∀ (q : Q), (add taut q) = (onP
      q)) → (∀ (q : Q), (quantitative q) → (plain q) = (onP q)) := by
  intro Q R T alethic quantitative keep add plain onP yes no taut test live left right q h
  exact (left q).symm.trans ((test.1 taut q live h).trans (right q))

theorem falseGiven {d : Dispositions Q W R} {p : W → Prop} {actual : W}
    (takes : Given d p) (wrong : ¬ p actual) :
    ∃ q, d.invokesDominance q ∧ (∃ w, d.columns q w) ∧ ¬ d.columns q actual := by
  obtain ⟨q,invokes,possible,fixed⟩ := takes
  exact ⟨q,invokes,possible,fun h => wrong (fixed actual h)⟩

/-- Ch. 3, p. 77. This isolates the inference on page 77. An unfavorable payoff in the actual
situation is not part of the argument. -/
theorem actualityAndPossibility :
    ∀ (W : Type) (possible columns p : W → Prop) (actual : W), (possible actual) → ¬p actual → (∀
      (w : W), (columns w) → (p w)) → (∃ (w : W), (possible w) ∧ ¬columns w) ∧ ¬(∀ (w : W),
      (possible w) → (columns w)) := by
  intro W possible columns p actual live wrong fixed
  have omitted : ¬ columns actual := fun h => wrong (fixed _ h)
  exact ⟨⟨_,live,omitted⟩,fun covers => omitted (covers actual live)⟩

/-! §3.7.2，书页 77–78。一道溪畔题的答复恒定。按作者的倾向判断，
每个可能用于支配推理的表都保留点数 5 或 6 的某个状态，才可排除 Given。
这里保留全部六点，另以通式展示实际上需要多强的前提。 -/
theorem noGivenIfOpen {d : Dispositions Q W R} {p : W → Prop}
    (openAt : ∀ q, d.invokesDominance q → ∃ w, d.columns q w ∧ ¬ p w) :
    ¬ Given d p := by
  rintro ⟨q,h,_,all⟩
  obtain ⟨w,live,no⟩ := openAt q h
  exact no (all w live)

def byTheStream : Dispositions Unit (Fin 6) Nat where
  columns _ _ := True
  invokesDominance _ := True
  interested _ := True
  plain _ := 0
  supposing _ _ := 0

theorem dieTest :
    OldTest (fun _ : Unit => True) byTheStream.interested
      (fun _ => byTheStream.plain) (fun _ => byTheStream.supposing (fun w => w.val < 4)) 4 2 ∧
    RCQ byTheStream (fun w => w.val < 4) ∧ ¬ Given byTheStream (fun w => w.val < 4) := by
  refine ⟨⟨fun _ _ _ _ => rfl,by decide⟩,fun _ _ => rfl,?_⟩
  exact noGivenIfOpen (fun _ _ => ⟨4,trivial,by decide⟩)

/-! §3.7.3，书页 78–79。none 指答对附加题，some 标记原四项。
按 Anisa 已把答案视为已定的题设建表。两项间的弱支配会消失，
全体选择中的严格优胜者却保持不变，选择域不决定主体关心哪些两两比较。 -/
def fivePrizes : Table (Option Pair) Pair
  | none, _ => 100
  | some a, w => prize a w

theorem fiveWay :
    (∀ a, StrictlyBeats fivePrizes (fun _ => True) none (some a)) ∧
    WeaklyBeats prize redFixed redTrue blueTrue ∧
    ¬ WeaklyBeats prize (fun w => redFixed w ∧ blueFixed w) redTrue blueTrue := by
  refine ⟨?_,anisa_risk.2.2,?_⟩
  · rintro ⟨a,v⟩ ⟨r,b⟩ _
    cases a <;> cases v <;> cases r <;> cases b <;> decide
  · rintro ⟨_,⟨r,b⟩,⟨hr,hb⟩,lt⟩
    change r = true at hr
    change b = true at hb
    subst r
    subst b
    exact Nat.lt_irrefl _ lt

/-! §3.7.4，书页 80。设两罐全好、仅第一好、仅第二好、全坏权数分别
为 a、b、b、c。交换对称保证边际相等，只在每组比较内省去共同分母。
假定第一罐好后，严格优势的充要条件是还有仅第一罐好的正权状态。 -/
def firstScore (a b c h l : Nat) := a*h + b*h + b*l + c*l
def secondScore (a b c h l : Nat) := a*h + b*l + b*h + c*l

theorem chickpeaGap (a b c h l : Nat) (better : l < h) :
    firstScore a b c h l = secondScore a b c h l ∧
    (a*h + b*l < a*h + b*h ↔ 0 < b) := by
  constructor
  · unfold firstScore secondScore
    rw [Nat.add_assoc (a*h) (b*h),Nat.add_comm (b*h) (b*l),← Nat.add_assoc]
  constructor
  · intro lt
    cases b with
    | zero => simp only [Nat.zero_mul] at lt; exact False.elim (Nat.lt_irrefl _ lt)
    | succ n => exact Nat.succ_pos n
  · exact fun pos => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left better pos) _

theorem cansExpireTogether (a c h l : Nat) (alive : 0 < a) (risk : 0 < c)
    (better : l < h) :
    0 < a + 0 ∧ 0 < 0 + c ∧ firstScore a 0 c h l = secondScore a 0 c h l ∧
    ¬ (a*h + 0*l < a*h + 0*h) := by
  obtain ⟨same,criterion⟩ := chickpeaGap a 0 c h l better
  exact ⟨alive,by rw [Nat.zero_add]; exact risk,same,fun lt => Nat.lt_irrefl _ (criterion.mp lt)⟩

/-! §3.7.5，书页 81–83。true 为盒中红球，false 为黄球。
对原域中的“必为红”作条件限制与在新域重算模态不同。前者的事件
在非空新域仍处处为假，不必引入实数概率测度。 -/
def redMarble (w : Bool) := w = true

theorem modalUpdate :
    (∃ w, redMarble w) ∧
    (∀ w, redMarble w → ¬ FixedIn (fun _ => True) redMarble) ∧
    FixedIn redMarble redMarble := by
  refine ⟨⟨true,rfl⟩,?_,fun _ h => h⟩
  intro _ _ old
  exact Bool.noConfusion (old false trivial)

/-- 取允许的特例 p=q。令 p 列和非 p 列的权数分别为 1、0。
两列分别给出两行动同得 1 和只有 A 得 1，只考察 A 比 B 好这道题。
这里保留零权列并接受弱支配作为比较准则，两个条件都需另辩。 -/
def modalPrize (a w : Bool) := if w then 1 else if a then 1 else 0
def zeroWeightScore (a : Bool) := 1 * modalPrize a true + 0 * modalPrize a false

def modalMind : Dispositions Unit Bool Prop where
  columns _ _ := True
  invokesDominance _ := True
  interested _ := True
  plain _ := WeaklyBeats modalPrize (fun _ => True) true false
  supposing p _ := WeaklyBeats modalPrize p true false

/-- Ch. 3, p. 83. Possible cases have weights one and zero. The comparison uses both cases
before restriction and just the positive case after it. A change on a question of interest
suffices for the argument. -/
theorem zeroWeightComparison :
    let fixed : Bool → Prop := fun (w : Bool) => w = true; (zeroWeightScore true) =
      (zeroWeightScore false) ∧ (WeaklyBeats modalPrize (fun (_w : Bool) => True) true false) ∧
      ¬WeaklyBeats modalPrize fixed true false ∧ ¬RCQ modalMind fixed := by
  dsimp only
  have beats : WeaklyBeats modalPrize (fun _ => True) true false := by
    refine ⟨?_,false,trivial,by decide⟩
    intro w _
    cases w <;> decide
  have equal : ¬ WeaklyBeats modalPrize (fun w => w = true) true false := by
    rintro ⟨_,w,hw,lt⟩
    subst w
    exact Nat.lt_irrefl _ lt
  exact ⟨rfl,beats,equal,fun h => equal (Eq.mp (h () trivial) beats)⟩

/-! §3.8，书页 84–85。Renzi 的 q 对收益无关。四个权数按 p 与非 p
分别合并，保留任一行动的加权总和。实际询问非 q 分支概率是否为正时，
这一中间答案会变。第二项只比较“正”与“零”，不跨分母比较原始权数。 -/
theorem renziRefinement (a b c d u v : Nat) (positive : 0 < b + d) :
    a*u + b*u + (c*v + d*v) = (a+b)*u + (c+d)*v ∧
    decide (0 < b+d) ≠ decide (0 < (0:Nat)) := by
  constructor
  · rw [Nat.mul_comm (a+b), Nat.mul_comm (c+d), Nat.mul_add, Nat.mul_add,
        Nat.mul_comm u, Nat.mul_comm u b, Nat.mul_comm v, Nat.mul_comm v d]
  · rw [decide_eq_true positive]
    decide

/-- 书页 86 第 3 项的前件含有“考虑是否净得一便士”。先保留这一项，
再显示没有这一条件时六项可以相容。信念推导与手段—目的条件均为局部前提。 -/
def Stella (steel rules considers gain prefers takes : Prop) :=
  steel ∧ rules ∧ (steel → rules → considers → gain) ∧ prefers ∧
  (gain → prefers → takes) ∧ ¬ takes

theorem stellaAttends {s r c g p t : Prop} (thinking : c) (rules : r)
    (infer : s → r → c → g) (prefers : p) (act : g → p → t) (refuses : ¬ t) :
    ¬ s := fun steel => refuses (act (infer steel rules thinking) prefers)

theorem stellaMissingPremise :
    Stella True True False False True False ∧
    (∀ s r c g p t : Prop, Stella s r c g p t → ¬ c) := by
  refine ⟨⟨trivial,trivial,fun _ _ h => h,trivial,fun h _ => h,id⟩,?_⟩
  rintro s r c g p t ⟨hs,hr,infer,hp,act,refuses⟩ hc
  exact stellaAttends hc hr infer hp act refuses hs

/-- Ch. 4, pp. 89–90. The third premise spells out a possible reading of the transition.
Weatherson sets this argument aside and proceeds to the practical and theoretical inquiries. -/
theorem correctnessInInquiry :
    ∀ (Q : Type) (believes known correctBelief : Prop) (conducts ought takes proper : Q → Prop),
      (believes → (∀ (q : Q), (conducts q) ∨ (ought q) → (takes q))) → (known → believes ∧
      correctBelief) → (∀ (q : Q), (conducts q) ∨ (ought q) → correctBelief → (takes q) → (proper
      q)) → known → (∀ (q : Q), (conducts q) ∨ (ought q) → (proper q)) := by
  intro Q believes known correctBelief conducts ought takes proper use know pass h q live
  obtain ⟨held,correct⟩ := know h
  exact pass q live correct (use held q live)

/-! §4.1，书页 90–93。表 4.1 的步行、公交两行，雨、干两列。
雨、干的非负权数 r、d 共用分母；以 4:6 与 2:8 对照。 -/
def walkScore (_r d : Nat) := d*5
def busScore (r d : Nat) := r*3+d*4

theorem ragnarThreshold (r d : Nat) :
    (walkScore r d < busScore r d ↔ d < r*3) ∧
    (walkScore 4 6 = 30 ∧ busScore 4 6 = 36) ∧ busScore 2 8 < walkScore 2 8 := by
  refine ⟨?_,⟨rfl,rfl⟩,by decide⟩
  unfold walkScore busScore
  rw [Nat.mul_succ d 4,Nat.add_comm (d*4)]
  exact Nat.add_lt_add_iff_right

/-- 行、列分别都可能有范围和粒度问题。used 表示一个基本
行动或情形被表征，same 表示落在同一格。对照只在已经覆盖的对象上
检查粒度。第一例覆盖完整而过粗，第二例漏项而对保留部分区分恰当。 -/
def ExactRange (wanted used : A → Prop) := ∀ a, wanted a ↔ used a

def ExactGrain (used : A → Prop) (wanted same : A → A → Prop) :=
  ∀ a b, used a → used b → (wanted a b ↔ same a b)

theorem rangeAndGrain :
    (ExactRange (fun _ : Bool => True) (fun _ => True) ∧
      ¬ ExactGrain (fun _ : Bool => True) Eq (fun _ _ => True)) ∧
    (¬ ExactRange (fun _ : Bool => True) (fun a => a = true) ∧
      ExactGrain (fun a : Bool => a = true) Eq Eq) := by
  refine ⟨⟨fun _ => Iff.rfl,?_⟩,⟨?_,fun _ _ _ _ => Iff.rfl⟩⟩
  · intro h
    exact Bool.noConfusion ((h false true trivial trivial).mpr trivial)
  · intro h
    exact Bool.noConfusion ((h false).mp trivial)

end PhilosophyLean.Weatherson.ConditionalInquiry

namespace PhilosophyLean.Weatherson.Checking

variable {W A R : Type}

/-! §§5.1–5.1.1，书页 127–130。一种方法在实况报告正确，
还可以对相关反事实变化无反应。两台秤的例子只要求备秤在指定故障时
能报出差异，绝不要求它在一切可能世界都更可靠。 -/
def Distinguishes (test : W → Prop) (actual fault : W) := test actual ∧ ¬ test fault

theorem checkingScales (main backup : W → Nat) (actual fault : W)
    (agree : main actual = backup actual) (detects : main fault ≠ backup fault) :
    ¬ Distinguishes (fun w => main w = main w) actual fault ∧
    Distinguishes (fun w => main w = backup w) actual fault :=
  ⟨fun h => h.2 rfl,agree,detects⟩

/-- Ch. 5, p. 130. The inference from The Guardian uses background information held fixed. It
may give knowledge of the actual report without detecting a change in what The Age says. -/
theorem reportingAndChecking :
    ∀ (W A : Type) (guardian age : W → A) (actual other : W) (inferFrom : A → A), (guardian
      actual) = (guardian other) → (age actual) ≠ (age other) → (inferFrom ((guardian actual))) =
      (age actual) → (inferFrom ((guardian other))) ≠ (age other) := by
  intro W A guardian age actual other inferFrom same differs right wrong
  exact differs (right.symm.trans ((congrArg inferFrom same).trans wrong))

/-! §5.1.2，书页 131。补设先评估能完美筛出无须复查的场合，
其余检查成本、收益均相同。比较全查和先筛，刻画一条简单规则何时较好。 -/
theorem checkRule (avoidable necessary inspect screening : Nat) :
    ((avoidable+necessary)*inspect < screening + necessary*inspect ↔
      avoidable*inspect < screening) := by
  rw [Nat.mul_comm (avoidable+necessary),Nat.mul_add, Nat.mul_comm inspect avoidable,
      Nat.mul_comm inspect necessary]
  exact Nat.add_lt_add_iff_right

/-- Ch. 5, pp. 133–135. This models the situation before data are gathered under the
scientific rule reported on page 134. It leaves open which kinds of shared justification
political rules require. -/
theorem publicEvidence :
    ∀ (R : Type) (personalGround empirical admissible : R → Prop) (has : R → Prop) (r : R), (has
      r) → (personalGround r) → (∀ (d : R), (admissible d) → (empirical d)) → (∀ (d : R), (has d)
      → ¬empirical d) → (∃ (d : R), (has d) ∧ (personalGround d)) ∧ ¬(∃ (d : R), (has d) ∧
      (admissible d)) ∧ (∀ (d : R), (admissible d) → ¬has d) := by
  intro R personalGround empirical admissible has r held reason rule missing
  have additional := fun d h k => missing d k (rule d h)
  exact ⟨⟨_,held,reason⟩,fun ⟨d,k,h⟩ => additional d h k,additional⟩

/-- Ch. 5, p. 135, cf. Ch. 9, pp. 235–237. On page 237 the earlier inference yields knowledge
by stipulation. The model tracks what can be inferred or has been observed and the restriction
on using an inferred intermediate result to extend the range again. -/
theorem additionalEvidence :
    (infer 3 4) ∧ ¬observed 3 4 ∧ (observed 4 4) ∧ ¬infer 3 5 ∧ (infer 4 5) ∧ (Inquiry.restricted
      ((projection 3)) 5 4) ∧ ¬(Inquiry.restricted ((projection 4)) 5 4) := by
  obtain ⟨step,unseen,far,next⟩ := new_observation 3
  exact ⟨step,unseen,Nat.le_refl _,far,next,(no_feedback 3).2⟩

/-! §§5.1.7–5.2，书页 135–138。反例要说明的是哪一种批评可归给
一个已知前提。调查目标另有限制，本身既不构成风险，也不排除风险。 -/
def Challenge (i : Inquiry A R) (q : A) (p : R) := i.restricted q p ∨ i.risky q p

theorem criticismUnderKnowledge {i : Inquiry A R} {knows : R → Prop}
    (irt : RespectsIRT i knows) {q : A} {p : R} (inquiry : Live i q) (known : knows p) :
    Challenge i q p ↔ i.restricted q p := by
  constructor
  · intro complaint
    exact complaint.resolve_right (irt p known q inquiry)
  · exact Or.inl

/-- 如果形成知识是唯一目的，则要另给“不必重复取得”的理由；
若还追求别的目标，则要解释为何批评仅指程序。分支都显式保留。 -/
theorem checkingDilemma (sole rational risky : Prop) [Decidable sole]
    (noGain : sole → ¬ rational) (restrictedOnly : ¬ sole → rational → ¬ risky) :
    ¬ (rational ∧ risky) := by
  rintro ⟨proper,risk⟩
  by_cases h : sole
  · exact noGain h proper
  · exact restrictedOnly h proper risk

/-- Ch. 5, pp. 138–140. The local and global comparisons come from the description on page
140. The model uses an ordering of positions. Whether a fresh check will reveal a better
alternative is a further issue. -/
theorem locallySettled :
    ∀ (S : Type) (small : S → S → Prop) (quality : S → Nat) (here : S), (∀ (s : S), (small here s)
      → (quality s) < (quality here)) → (∃ (s : S), (quality here) < (quality s)) → (∃ (s : S),
      (quality here) < (quality s) ∧ ¬small here s) ∧ ¬(∃ (s : S), (small here s) ∧ (quality here)
      ≤ (quality s)) := by
  intro S small quality here nearby possible
  obtain ⟨s,h⟩ := possible
  exact ⟨⟨s,h,fun close => Nat.lt_asymm h (nearby s close)⟩,fun ⟨v,close,up⟩ => Nat.not_le_of_gt (nearby v close) up⟩

def CheckedByAnother (done : A → Prop) := ∀ m, done m → ∃ n, done n ∧ n ≠ m

theorem efrosyni :
    ¬ CheckedByAnother (fun m : Bool => m = false) ∧
    CheckedByAnother (fun _ : Bool => True) := by
  constructor
  · intro already
    obtain ⟨n,observed,different⟩ := already false rfl
    exact different observed
  · intro m _
    cases m
    · exact ⟨true,trivial,by decide⟩
    · exact ⟨false,trivial,by decide⟩

/-- Ch. 5, pp. 141–143. The evaluation of the gains and what remains to be gained in the
imagined case are premises. No rule fixing a number of checks is inferred. -/
theorem checkingTheChart :
    ∀ (T G : Type) (worthwhile : G → Prop) (available : T → G → Prop) (defeatsPresumption : T →
      Prop) (first seventeenth : T) (memory repeatedError : G), (∀ (t : T), (defeatsPresumption t)
      → (∃ (g : G), (available t g) ∧ (worthwhile g))) → (available first memory) → (worthwhile
      memory) → (∀ (g : G), (available seventeenth g) → g = repeatedError) → ¬worthwhile
      repeatedError → (∃ (g : G), (available first g) ∧ (worthwhile g)) ∧ ¬defeatsPresumption
      seventeenth := by
  intro T G worthwhile available defeatsPresumption first seventeenth memory repeatedError rule catches good only low
  refine ⟨⟨_,catches,good⟩,?_⟩
  intro rebut
  obtain ⟨g,can,h⟩ := rule _ rebut
  exact low ((only _ can) ▸ h)

/-! §5.5，书页 144–147。两种情形的实际探究相同，是否应核查另设。
未受该项批评不蕴涵已经具备知识，救援例的正向归知还需要独立前提。 -/
def moralInquiry (mustCheck : Prop) : Inquiry Bool Unit where
  active q := q = false
  required q := q = true ∧ mustCheck
  risky q _ := q = true
  restricted _ _ := False

theorem rescueAndFeed (mustCheck : Prop) :
    Immune (moralInquiry mustCheck) () ↔ ¬ mustCheck := by
  constructor
  · intro immune duty
    exact immune true (Or.inr ⟨rfl,duty⟩) rfl
  · intro free q live risk
    rcases live with did | ⟨_,duty⟩
    · exact Bool.noConfusion (did.symm.trans risk)
    · exact free duty

/-! §5.6，书页 147–152。知识条件在所有实际或应做的探究上取合取；
一个听者的加入又可以改变断言所需的证据。听者是否得到足够证据另作参数。 -/
def unite (i j : Inquiry A R) : Inquiry A R where
  active q := i.active q ∨ j.active q
  required q := i.required q ∨ j.required q
  risky q p := (Live i q ∧ i.risky q p) ∨ (Live j q ∧ j.risky q p)
  restricted q p := (Live i q ∧ i.restricted q p) ∨ (Live j q ∧ j.restricted q p)

theorem allCurrent (i j : Inquiry A R) (p : R) :
    Immune (unite i j) p ↔ Immune i p ∧ Immune j p := by
  constructor
  · intro h
    constructor
    · intro q live risk
      apply h q _ (Or.inl ⟨live,risk⟩)
      exact live.imp Or.inl Or.inl
    · intro q live risk
      apply h q _ (Or.inr ⟨live,risk⟩)
      exact live.imp Or.inr Or.inr
  · rintro ⟨a,b⟩ q _ (⟨live,risk⟩|⟨live,risk⟩)
    · exact a q live risk
    · exact b q live risk

def EnoughFor (audience enough : A → Prop) := ∀ a, audience a → enough a

theorem oneMoreListener {audience enough : A → Prop} (newcomer : A)
    (old : EnoughFor audience enough) :
    EnoughFor (fun a => audience a ∨ a = newcomer) enough ↔ enough newcomer := by
  constructor
  · intro h
    exact h newcomer (Or.inr rfl)
  · rintro h a (prior|rfl)
    · exact old a prior
    · exact h

/-- 主体同时查异常，取原先 Tori 模型的失知结论。false 表示只关心
日常史事的听者，true 表示也关心年代异常者。断言条件只给出必要检验。 -/
theorem toriTestimony (knows : Unit → Prop) (irt : RespectsIRT (historian true) knows) :
    ¬ knows () ∧ EnoughFor (fun a : Bool => a = false) (fun a => a = false) ∧
      ¬ EnoughFor (fun _ : Bool => True) (fun a => a = false) := by
  exact ⟨tori_concurrent.2.2 knows irt,fun _ h => h,
    fun all => Bool.noConfusion (all true trivial)⟩

end PhilosophyLean.Weatherson.Checking

namespace PhilosophyLean.Weatherson.SearchCosts

variable {A W : Type}

/-! §§6.1–6.2，书页 153–159。以两张钞票为特例。普通条件全部
满足是 IRT-CP 给出正向归知要另加的前提。preferences 只比较是否平局，
在原来同分时已足以检出本例的变化。第二个检验还要求比较途径相同。 -/
def verdict (base : Prop) (v x y : Nat) :=
  base ∧ (tieAnswer .compareRisk v v).1 = (tieAnswer .takeAsFixed x y).1

def sameRoute (base : Prop) (v x y : Nat) :=
  base ∧ tieAnswer .compareRisk v v = tieAnswer .takeAsFixed x y

theorem conjunctionGap {base : Prop} {v h : Nat} (ordinary : base) (gap : v < h) :
    verdict base v h h ∧ ¬ verdict base v h v ∧ ¬ sameRoute base v h h := by
  obtain ⟨same,diff,one,_⟩ := banknotes gap
  exact ⟨⟨ordinary,same⟩,fun a => one a.2,fun a => diff a.2⟩

/-- r 为近钞伸手成本，s 为远钞成本，g 为排除伪钞风险的期望增益。
用等量移项比较净值，避免自然数截断。原页 s < g 强于 s < g+r。 -/
def netBetter (x costX y costY : Nat) := y + costX < x + costY

theorem reachReverses (v g r s : Nat) (near : r < s) (small : s < g) :
    netBetter v r v s ∧ netBetter (v+g) s v r ∧
    netBetter (v+g) r v s ∧ netBetter (v+g) r (v+g) s := by
  unfold netBetter
  refine ⟨Nat.add_lt_add_left near _,?_,?_,Nat.add_lt_add_left near _⟩
  · rw [Nat.add_assoc v g]
    exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le small (Nat.le_add_right g r)) _
  · rw [Nat.add_assoc v g]
    exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le near (Nat.le_add_left s g)) _

/-- Ch. 6, pp. 155, 157. Weights concern the paper note. Plastic pays h in either case.
Reading these sums as expectations requires positive total weight and the comparison on
genuineness requires positive weight on a genuine paper note. -/
theorem plasticAndPaper :
    ∀ (good bad h l : Nat), l < h → (good * h + bad * l < good * h + bad * h ↔ 0 < bad) ∧ (good *
      h + bad * l = good * h + bad * h ↔ bad = 0) := by
  intro good bad h l gain
  cases bad with
  | zero => simp
  | succ b =>
    have pos := Nat.succ_pos b
    have better := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left gain pos) (good*h)
    exact ⟨iff_of_true better pos,iff_of_false (Nat.ne_of_lt better) (Nat.ne_of_gt pos)⟩

/-! §§6.3–6.5，书页 159–166。原模型容许行动都要达到最高期望。
下式只需这一必要条件；把“每项精确相等的概率为零”当作经验或分布
假设留在定理之外。 -/
def OnlyMax (allowed : A → Prop) (u : A → Nat) :=
  ∀ a, allowed a → ∀ b, u b ≤ u a

theorem equalWhenPermitted {allowed : A → Prop} {u : A → Nat} {x y : A}
    (maximal : OnlyMax allowed u) (left : allowed x) (right : allowed y) :
    u x = u y := Nat.le_antisymm (maximal y right x) (maximal x left y)

/-- 找到更好的商品并不保证净增益。h 是寻优的额外心理成本，c 是
实施成本，二者可为零。把它们折为可相加的效用是重建补设。 -/
theorem searchTradeoff (v gain c h : Nat) :
    netBetter v 0 (v+gain) (c+h) ↔ gain < c+h := by
  unfold netBetter
  exact Nat.add_lt_add_iff_left

/-- Ch. 6, pp. 165–166. This tests the inference from an observed difference to a
counterfactual for a particular participant. The ratings are not estimates of the cited
studies. Further information could rule out a proposed schedule. -/
theorem switchingProcedure :
    ∀ (S : Type) (maximises : S → Bool) (observed : S → Nat) (x y : S), (maximises x) = true →
      (maximises y) = false → (observed x) < (observed y) → (∃ (up flat : S → Bool → Nat), (∀ (a :
      S), (up a ((maximises a))) = (observed a) ∧ (flat a ((maximises a))) = (observed a)) ∧ (up y
      false) = (flat y false) ∧ (observed x) < (up x false) ∧ (flat x false) = (observed x)) := by
  intro S maximises observed x y hx hy lower
  let up := fun (a : S) (use : Bool) => if use = maximises a then observed a else observed y
  let flat := fun (a : S) (_use : Bool) => observed a
  refine ⟨up,flat,fun a => ⟨by simp [up],rfl⟩,?_,?_,rfl⟩
  · simp [up,flat,hy]
  · simpa [up,hx] using lower

/-! §6.6，书页 167–175。把“计算下一层办法后才可照办”形式化为
每层都要先完成下一层，rank 是完成顺序的自然数标号。外在择优条件
不含这条要求。 -/
theorem noPriorCalculationAtEveryLevel (rank : Nat → Nat) :
    ¬ ∀ n, rank (n+1) < rank n := by
  intro earlier
  have bound : ∀ k n, k ≤ rank n := by
    intro k
    induction k with
    | zero => exact fun n => Nat.zero_le _
    | succ k ih => exact fun n => Nat.lt_of_le_of_lt (ih (n+1)) (earlier n)
  exact Nat.not_succ_le_self _ (bound (rank 0 + 1) 0)

/-- Ch. 6, pp. 171–172. The agent’s lack of the solution is part of the imagined situation.
The result tests the proposed division into observations and their consequences, without
assuming access to all consequences. -/
theorem observationsAndRoute :
    ∀ (P : Type) (observation trueOfTrip knows input : P → Prop) (optimalRoute : P), (∀ (p : P),
      (observation p) → (trueOfTrip p) → (knows p)) → (∀ (p : P), (input p) → (observation p) ∧
      (trueOfTrip p)) → (trueOfTrip optimalRoute) → ¬knows optimalRoute → (∀ (p : P), (input p) →
      (knows p)) ∧ ¬observation optimalRoute := by
  intro P observation trueOfTrip knows input optimalRoute all data fact unknown
  exact ⟨fun p h => all p (data p h).1 (data p h).2,fun obs => unknown (all _ obs fact)⟩

/-- Ch. 6, pp. 171–175. The text proposes commutativity as plausible. The theorem needs it
only at the original problem. A solution to this problem need not approximate a solution to
the unrestricted problem. -/
theorem limitedProblem :
    ∀ (X A : Type) (information computation : X → X) (o p q : X) (solves : A → X → Prop), p =
      (information o) → q = (computation o) → (information ((computation o))) = (computation
      ((information o))) → (computation p) = (information q) ∧ (∀ (a : A), (solves a ((computation
      p))) ↔ (solves a ((information q)))) := by
  intro X A information computation o p q solves hp hq commute
  have eq := (congrArg computation hp).trans (commute.symm.trans (congrArg information hq).symm)
  exact ⟨eq,fun a => iff_of_eq (congrArg (solves a) eq)⟩

/-- Ch. 6, pp. 173–174. The fee, a reward for a correct answer and a reliable machine are from
page 174. Relative frequencies of right and wrong unaided answers and a common reward scale
are supplied to spell out the long-run comparison. -/
theorem payToCompute :
    ∀ (reward fee right wrong : Nat), (0 < fee → netBetter reward 0 reward fee) ∧
      (0 < right + wrong → (right + wrong) * fee < wrong * reward → netBetter ((right + wrong) * reward) ((right +
      wrong) * fee) (right * reward) 0) := by
  intro reward fee right wrong
  unfold netBetter
  constructor
  · omega
  · intro _ worth
    rw [Nat.add_mul right wrong reward]
    omega

/-! §6.7，书页 176–178。在简化的表上每列都已满足 p 时，加入 p
不会改变任何逐列最优判断。这里只证明这一类答复稳定，不代替所有
关切上的 RCQ，也不把“未受这一项击败”提升成完整的知识充分条件。 -/
theorem toyModel (t : Table A W) (domain p : W → Prop) (a : A)
    (accepted : ∀ w, domain w → p w) :
    Best t domain a ↔ Best t (fun w => domain w ∧ p w) a :=
  ⟨fun h b w hw => h b w hw.1,fun h b w hw => h b w ⟨hw,accepted w hw⟩⟩

/-- 同一个潜在损失，同一个正的可免损失期望，代价改变就足够使
检查是否值得倒转。与分别给出两种商品风险和成本的条件相衔接。 -/
theorem sameRiskDifferentCosts (benefit cheap costly n : Nat)
    (positive : 0 < n) (easy : cheap < benefit) (hard : benefit ≤ costly) :
    economical (benefit*n) (cheap*n) ∧ ¬ economical (benefit*n) (costly*n) :=
  ⟨(repeated_check _ _ _ positive).mpr easy,
    fun h => Nat.not_lt_of_ge hard ((repeated_check _ _ _ positive).mp h)⟩

end PhilosophyLean.Weatherson.SearchCosts

namespace PhilosophyLean.Weatherson.Changes

variable {W P A : Type}

/-! §§7.1–7.2，书页 179–188。E=K 版本可封住“同证据不同知识”
形式，但须区分拥有的证据与从环境收到的信号。 -/
theorem evidenceIdentity {e k : W → P → Prop} (ek : ∀ w p, e w p ↔ k w p)
    {x y : W} {p : P} (same : e x p ↔ e y p) :
    k x p ↔ k y p :=
  ((ek x p).symm.trans same).trans (ek y p)

/-- S*：t 的错误更新因网络故障未送达，t* 的修正版已送达。
只比较当前所见同一句，不把三次阅读的全部证据历史强设相同。
true 代表收到更新，false 代表漏收而沿用原版。 -/
def textAt (corrected delivered : Bool) := if delivered then corrected else true

def safeText (corrected : Bool) := ∀ delivered, textAt corrected delivered = true

theorem updateFailure :
    textAt false false = textAt true true ∧ ¬ safeText false ∧ safeText true := by
  refine ⟨rfl,fun h => Bool.noConfusion (h true),?_⟩
  intro delivered
  cases delivered <;> rfl

/-- 相同输入、相同反应与相同真值独立于邻近情形。保留知识须安全及
修订案有知识为前提。此处检验依赖输入的判准，不以安全定义知识。 -/
theorem cannotReadOffSignal (k : Bool → Prop)
    (safe : ∀ t, k t → safeText t) (later : k true) :
    ¬ ∃ f : Bool → Prop, ∀ t, k t ↔ f (textAt t t) := by
  rintro ⟨f,agreement⟩
  have first : k false := (agreement false).mpr ((agreement true).mp later)
  exact updateFailure.2.1 (safe false first)

/-! §7.3，书页 188–191。“完整的说明”与“凡说明项同在则结果必在”
分列。若两种情形共有全部说明项而结果不同，后者不成立。不能从这个
逻辑形状独自证明说明确实完整，或该形状适用于形而上学的构成关系。 -/
def Entailing (grounds result : W → Prop) := ∀ w, grounds w → result w

theorem contingentExplanation {grounds result : W → Prop} {actual changed : W}
    (here : grounds actual) (occurs : result actual)
    (same : grounds changed) (absent : ¬ result changed) :
    (grounds actual ∧ result actual) ∧ ¬ Entailing grounds result :=
  ⟨⟨here,occurs⟩,fun h => absent (h changed same)⟩

/-- Ch. 7, pp. 188–190. The roles of the four facts on pp. 188–189 determine the arguments of
explains. The existence of a counterexample to an RTB analysis is a separate premise.
Interests can bear on the sufficiency of these factors in the circumstances. -/
theorem buildingWithoutEntailment :
    ∀ (W : Type) (truth rational belief knows : W → Prop) (explains : (W → Prop) → (W → Prop) → W
      → Prop) (actual : W), (knows actual) → (∀ (w : W), (knows w) → (explains (fun (u : W) =>
      (truth u) ∧ (rational u) ∧ (belief u)) knows w)) → (∃ (w : W), (truth w) ∧ (rational w) ∧
      (belief w) ∧ ¬knows w) → (explains (fun (u : W) => (truth u) ∧ (rational u) ∧ (belief u))
      knows actual) ∧ ¬(Entailing (fun (u : W) => (truth u) ∧ (rational u) ∧ (belief u)) knows) := by
  intro W truth rational belief knows explains actual here builds counter
  obtain ⟨w,ht,hr,hb,hk⟩ := counter
  exact ⟨builds actual here,fun h => hk (h w ⟨ht,hr,hb⟩)⟩

/-- Ch. 7, p. 192. Weatherson describes a network of university towns and the prospect of a
shift of interest to nearby suburbs. We take one suburb where he could now easily find himself.
Other places may drop out. -/
theorem placesWithinReach :
    ∀ (I P : Type) (easy environment : I → P → Prop) (earlier later : I), (∀ (i : I) (p : P),
      (environment i p) ↔ (easy i p)) → (∃ (p : P), (easy later p) ∧ ¬easy earlier p) → (∃ (p :
      P), (environment later p) ∧ ¬environment earlier p) ∧ (environment later) ≠ (environment
      earlier) := by
  intro I P easy environment earlier later reach change
  obtain ⟨p,now,formerly⟩ := change
  have included := (reach later p).mpr now
  have outside : ¬environment earlier p := fun h => formerly ((reach earlier p).mp h)
  exact ⟨⟨p,included,outside⟩,fun h => outside (h ▸ included)⟩

/-- Ch. 7, pp. 192–193. Das's argument as presented here uses the frequency of error in the
actual environment. Weatherson allows interests to affect which places count as that
environment. Knowledge in the first setting is assumed. -/
theorem frequentErrorInAnEnvironment :
    ∀ (I P S : Type) (environment : I → P → Prop) (signal : I → S) (frequentErrors : (P → Prop) →
      Prop) (right knows : I → Prop) (i j : I), (signal i) = (signal j) → (knows i) → (right j) →
      (frequentErrors ((environment j))) → (∀ (k : I), (knows k) → ¬(frequentErrors ((environment
      k)))) → (signal i) = (signal j) ∧ (right j) ∧ ¬knows j ∧ (environment i) ≠ (environment j) := by
  intro I P S environment signal frequentErrors right knows i j same first correct errors reliable
  refine ⟨same,correct,fun h => reliable j h errors,?_⟩
  intro eq
  exact reliable i first (eq.symm ▸ errors)

end PhilosophyLean.Weatherson.Changes

/-!
J. David Velleman, Foundations for Moral Relativism (2015), II–VII.
页码据第二增订版印刷书页。第 76–77 页说到许可判断里「我们」的所指。
第 91–92 页从日常解释行为写到就一种做法交谈，第 98 页说明每次改变须有怎样的理由。
最后几项读第七篇末尾，分别保留维勒曼关于进步和道德之名的措辞。
-/
namespace PhilosophyLean.Velleman.CrossReadings

open PhilosophyLean.Velleman
open PhilosophyLean.Velleman.Seriousness

/-- V, pp. 76–77, 79. Velleman takes these indexed claims to be capable of being true
together. The inference uses the reports as given. Their truth is an assumption in this
example. -/
theorem theReferenceOfUs :
    ∀ (C Q : Type) (permitted : C → Q → Prop) (a b : C) (q : Q), (permitted a q) → ¬permitted b q
      → a ≠ b := by
  intro C Q permitted a b q yes no same
  exact no (same ▸ yes)

/-- V, pp. 76–77, 79. Velleman explicitly says there is practical disagreement over how to
treat young women. It is recorded on its own. The pair indexes what the permission report is
about. The communities are idealized as in note 2. -/
theorem differentFactsAndPracticalDisagreement :
    ∀ (C Q : Type) (permitted : C → Q → Prop) (disagreeInPractice : C → C → Q → Prop) (a b : C) (q
      : Q), (permitted a q) → ¬permitted b q → (disagreeInPractice a b q) → (a , q) ≠ (b , q) ∧
      (disagreeInPractice a b q) ∧ ¬(∃ (c : C), (permitted c q) ∧ ¬permitted c q) := by
  intro C Q permitted disagreeInPractice a b q yes no practice
  have distinct := theReferenceOfUs C Q permitted a b q yes no
  exact ⟨fun same => distinct (congrArg Prod.fst same),practice,fun ⟨_,h,k⟩ => k h⟩

/-- V, pp. 90–91 and n. 14. The history includes past and present behaviour. An attitude
ascribed in a best fitting interpretation is an ascription. Note 14 allows for a gap between
the ascription and what the subject actually feels or believes. -/
theorem interpretingTheWhole :
    ∀ (S H A D : Type) (best : S → H → Prop) (ascribes : S → A → Prop) (describes : S → D → Prop)
      (h : H), (∃ (s : S), (best s h)) → (∀ (s : S), (best s h) → (∃ (a : A), (ascribes s a)) ∧ ∃
      (d : D), (describes s d)) → ∃ (s : S) (a : A) (d : D), (best s h) ∧ (ascribes s a) ∧
      (describes s d) := by
  intro S H A D best ascribes describes h found whole
  obtain ⟨s,fit⟩ := found
  obtain ⟨⟨a,attitude⟩,d,action⟩ := whole s fit
  exact ⟨s,a,d,fit,attitude,action⟩

/-- V, pp. 90–91. The map called situation gives the description indicated by the
circumstances under this convention. The inference concerns conformity. The interpreter may
still wish to understand a departure from the convention. -/
theorem actingByConvention :
    ∀ (H D : Type) (situation : H → D) (relevant : H → Prop) (action : H → D), (∀ (h : H),
      (relevant h) → (action h) = (situation h)) → ∀ (h k : H), (relevant h) → (relevant k) →
      (situation h) = (situation k) → (action h) = (action k) := by
  intro H D situation relevant action conventional h k first next same
  exact (conventional h first).trans (same.trans (conventional k next).symm)

/-- V, p. 91. Velleman says only if. The requirement concerns the participants’ capacity to
understand the agent’s having a strong motive to depart. -/
theorem accountingForADeparture :
    ∀ (A M : Type) (departs intelligible : A → Prop) (understood : A → M → Prop) (strong : M →
      Prop), (∀ (a : A), (departs a) → (intelligible a) → ∃ (m : M), (strong m) ∧ (understood a
      m)) → ∀ (a : A), (departs a) → (∀ (m : M), (strong m) → ¬understood a m) → ¬intelligible a := by
  intro A M departs intelligible understood strong need a unusual no read
  obtain ⟨m,force,seen⟩ := need a unusual read
  exact no m force seen

/-- V, p. 91 and n. 16. Velleman includes keeping a secret among the cases in which an agent
has reason to be opaque to others in one respect. The condition about losing self-
understanding comes from the end of the paragraph. -/
theorem keepingASecret :
    ∀ (P M : Type) (motive forConcealment wouldLoseSelfUnderstanding reason : P → M → Prop), (∀ (p
      : P) (m : M), (motive p m) → (forConcealment p m) → (wouldLoseSelfUnderstanding p m) →
      (reason p m)) → ∀ (p : P), (∃ (m : M), (motive p m) ∧ (forConcealment p m) ∧
      (wouldLoseSelfUnderstanding p m)) → ∃ (m : M), (forConcealment p m) ∧ (reason p m) := by
  intro P M motive forConcealment wouldLoseSelfUnderstanding reason makes p exampleCase
  obtain ⟨m,force,hidden,cost⟩ := exampleCase
  exact ⟨m,hidden,makes p m force hidden cost⟩

/-- V, p. 92. Velleman says that the practice may violate other Kikuyu mores. Both the
conflict and the normative role of those mores are conditions of this argument. Their actual
presence is left open. -/
theorem otherMoresWithinTheSameWayOfLife :
    ∀ (C M A : Type) (localMores : C → M → Prop) (violates : A → M → Prop) (reasonToAbolish : C →
      A → M → Prop), (∀ (c : C) (a : A) (m : M), (localMores c m) → (violates a m) →
      (reasonToAbolish c a m)) → ∀ (c : C) (a : A), (∃ (m : M), (localMores c m) ∧ (violates a m))
      → ∃ (m : M), (localMores c m) ∧ (reasonToAbolish c a m) := by
  intro C M A localMores violates reasonToAbolish yields c a conflict
  obtain ⟨m,localRule,breach⟩ := conflict
  exact ⟨m,localRule,yields c a m localRule breach⟩

/-- V, p. 92. The second premise is drawn from Velleman’s description of what one can say to
the members in that case. The ability to point out a consideration leaves their response open. -/
theorem drawingAttentionToThoseReasons :
    ∀ (C M A : Type) (localMores : C → M → Prop) (violates : A → M → Prop) (reason : C → A → M →
      Prop) (canIndicate : C → M → Prop), (∀ (c : C) (a : A) (m : M), (localMores c m) → (violates
      a m) → (reason c a m)) → (∀ (c : C) (a : A) (m : M), (reason c a m) → (canIndicate c m)) → ∀
      (c : C) (a : A), (∃ (m : M), (localMores c m) ∧ (violates a m)) → ∃ (m : M), (localMores c
      m) ∧ (reason c a m) ∧ (canIndicate c m) := by
  intro C M A localMores violates reason canIndicate yields showThem c a conflict
  obtain ⟨m,here,basis⟩ := otherMoresWithinTheSameWayOfLife C M A localMores violates reason yields c a conflict
  exact ⟨m,here,basis,showThem c a m basis⟩

/-- V, p. 92. The domain is possible conversations about this practice. The existence premise
is the possibility expressly left open on page 92, not a prediction of how any actual
conversation ends. -/
theorem aConversationMayEndWithoutAgreement :
    ∀ (T : Type) (discuss hopes shared : T → Prop), (∃ (t : T), (discuss t) ∧ (hopes t) ∧ ¬shared
      t) → ¬(∀ (t : T), (discuss t) → (hopes t) → (shared t)) := by
  intro T discuss hopes shared possible necessary
  obtain ⟨t,exchange,hope,missing⟩ := possible
  exact missing (necessary t exchange hope)

/-- IV, p. 74. The domain of descriptions is restricted to those under which the move is
considered. Velleman raises the possibility that emigrating itself is a local type of action. -/
theorem consideringARelocation :
    ∀ (P C D : Type) (home considers : P → C → Prop) (under : P → C → D → Prop) (available : C → D
      → Prop), (∀ (p : P) (c : C), (considers p c) → ∃ (d : D), (under p c d)) → (∀ (p : P) (c h :
      C) (d : D), (home p h) → (under p c d) → (available h d)) → ∀ (p : P) (c h : C), (home p h)
      → (considers p c) → ∃ (d : D), (available h d) ∧ (under p c d) := by
  intro P C D home considers under available describes localUse p c h here move
  obtain ⟨d,words⟩ := describes p c move
  exact ⟨d,localUse p c h d here words,words⟩

/-- Finite changes, with grounds indexed to the way of life before each change (p. 98). -/
inductive revisionPath {L F : Type} (reason : L → F → L → Prop) : L → L → Prop where
  | one {x y : L} (f : F) : reason x f y → revisionPath reason x y
  | next {x y z : L} (f : F) : revisionPath reason x y → reason y f z → revisionPath reason x z

/-- V, p. 98 and n. 24. A sequence is a way of applying the condition on page 98 repeatedly.
Each link uses the practices then current. The proof retains the intermediate stages and
supplies no independent ordering of the endpoint. -/
theorem eachRevisionFromWhereItStarts :
    ∀ (L F : Type) (reason intelligible : L → F → L → Prop), (∀ (l m : L) (f : F), (reason l f m)
      → (intelligible l f m)) → ∀ (l m : L), (revisionPath reason l m) → (revisionPath (fun (x :
      L) (f : F) (y : L) => (reason x f y) ∧ (intelligible x f y)) l m) := by
  intro L F reason intelligible account l m path
  induction path with
  | one f h => exact .one f ⟨h,account _ _ _ h⟩
  | next f _ h ih => exact .next f ih ⟨h,account _ _ _ h⟩

/-- V, p. 98. The claim concerns a possible first step. The first and last changes may be
distinct. The argument does not treat the final way of life as an option available at the
start. -/
theorem theFirstReasonForChange :
    ∀ (L F : Type) (reason intelligible : L → F → L → Prop), (∀ (l m : L) (f : F), (reason l f m)
      → (intelligible l f m)) → ∀ (l m : L), (revisionPath reason l m) → ∃ (f : F) (n : L),
      (reason l f n) ∧ (intelligible l f n) := by
  intro L F reason intelligible account l m path
  have marked := eachRevisionFromWhereItStarts L F reason intelligible account l m path
  clear path
  induction marked with
  | one f h => exact ⟨f,_,h⟩
  | next _ _ _ ih => exact ih

/-- V, p. 98. This consequence keeps the time of assessment of a reason tied to the life
already lived. The proof uses page 98’s condition for the last change only. -/
theorem howTheLastChangeIsUnderstood :
    ∀ (L F : Type) (reason intelligible : L → F → L → Prop), (∀ (l m : L) (f : F), (reason l f m)
      → (intelligible l f m)) → ∀ (l m : L), (revisionPath reason l m) → ∃ (n : L) (f : F), (l = n
      ∨ (revisionPath reason l n)) ∧ (reason n f m) ∧ (intelligible n f m) := by
  intro L F reason intelligible account l m path
  cases path with
  | one f h => exact ⟨_,f,Or.inl rfl,h,account _ _ _ h⟩
  | next f before h => exact ⟨_,f,Or.inr before,h,account _ _ _ h⟩

/-- V, pp. 98–99. The antecedent is Velleman’s supposition about the reach of transport and
communication. Holding the eventual way of life fixed gives the scope of the conclusion. Why
this particular one prevailed remains a matter of history. -/
theorem aWayOfLifeBecomingGlobal :
    ∀ (P L F : Type) (lives : P → L → Prop) (reason : P → F → Prop) (ground : L → F → Prop)
      (global : L), (∀ (p : P), (lives p global)) → (∀ (p : P) (l : L) (f : F), (lives p l) →
      (reason p f) → (ground l f)) → ∀ (p : P) (f : F), (reason p f) → (ground global f) := by
  intro P L F lives reason ground global allHere localGround p f hasReason
  exact localGround p global f (allHere p) hasReason

/-- V, p. 99. The predicates refer to this particular kind of conversation, as recommended on
page 99. The same accounts occur in speaking and listening. What can be learned on returning
to daily life has yet to be tried. -/
theorem articulatingOurSelfUnderstanding :
    ∀ (P A : Type) (speaks listens : P → P → A → Prop) (converses : P → P → Prop), (∀ (p q : P),
      (converses p q) → ∃ (a : A), (speaks p q a) ∧ (listens q p a)) → ∀ (p q : P), (converses p
      q) → (converses q p) → ∃ (a b : A), (speaks p q a) ∧ (listens p q b) ∧ (speaks q p b) ∧
      (listens q p a) := by
  intro P A speaks listens converses exchange p q first second
  obtain ⟨a,said,heard⟩ := exchange p q first
  obtain ⟨b,spoke,listened⟩ := exchange q p second
  exact ⟨a,b,said,listened,spoke,heard⟩

/-- V, p. 99. Velleman advises returning to the collective experiment to see whether anything
has been learned. The premise records success in this respect. Participation and listening
alone are not made sufficient. -/
theorem learningByLivingDifferently :
    ∀ (P A L : Type) (hears : P → A → Prop) (tries learns : P → A → L → Prop) (better : P → L →
      Prop), (∀ (p : P) (a : A) (l : L), (hears p a) → (tries p a l) → (learns p a l) → (better p
      l)) → ∀ (p : P) (a : A), (hears p a) → (∃ (l : L), (tries p a l) ∧ (learns p a l)) → ∃ (l :
      L), (tries p a l) ∧ (better p l) := by
  intro P A L hears tries learns better account p a listened test
  obtain ⟨l,trial,learned⟩ := test
  exact ⟨l,trial,account p a l listened trial learned⟩

/-- V, pp. 94–95. The argument draws out one source of the difficulty described on page 95.
Here defer and emulate name tendencies, and reject concerns ordinary attitudes. The conclusion
is about an inclination, without attributing actual approval. -/
theorem theRoleOfAdmiration :
    ∀ (P O : Type) (admire defer emulate : P → Prop) (holds inclinedToApprove : P → O → Prop)
      (reject : O → Prop), (∀ (p : P), (admire p) → (defer p) ∧ (emulate p) ∧ ∀ (o : O), (holds p
      o) → (inclinedToApprove p o)) → ∀ (p : P), (admire p) → (∃ (o : O), (holds p o) ∧ (reject
      o)) → (defer p) ∧ (emulate p) ∧ ∃ (o : O), (reject o) ∧ (inclinedToApprove p o) := by
  intro P O admire defer emulate holds inclinedToApprove reject dispositions p person opinion
  obtain ⟨o,said,opposed⟩ := opinion
  obtain ⟨listens,imitates,approves⟩ := dispositions p person
  exact ⟨listens,imitates,o,opposed,approves o said⟩

/-- V, p. 95. The antecedent is the specific conjunction in Velleman’s example. What fails is
the proposed role of this pattern of admiration in making people understandable to one
another. -/
theorem harmonizingWithOtherAttitudes :
    ∀ (P : Type) (rejectOpinions disdainInterests dislikeResemblances illFits assistsUnderstanding
      : P → Prop), (∀ (p : P), (rejectOpinions p) → (disdainInterests p) → (dislikeResemblances p)
      → (illFits p)) → (∀ (p : P), (illFits p) → ¬assistsUnderstanding p) → ∀ (p : P),
      (rejectOpinions p) → (disdainInterests p) → (dislikeResemblances p) → ¬assistsUnderstanding
      p := by
  intro P rejectOpinions disdainInterests dislikeResemblances illFits assistsUnderstanding conflict impedes p opinions interests resemblance
  exact impedes p (conflict p opinions interests resemblance)

/-- V, pp. 97–98 and n. 23. The parameter is the aim of facilitating mutual interpretation.
Velleman includes people’s understanding of themselves as human beings. He specifies the
respect of comparison on page 98 and discusses its practical difficulty on page 99. -/
theorem theSocialAimOfWaysOfLife :
    ∀ (L F : Type) (serves : L → F → Prop) (better advanced : F → L → L → Prop) (interpretation :
      F), (∀ (l : L), (serves l interpretation)) → (∀ (f : F) (l m : L), (serves l f) → (serves m
      f) → (better f l m) → (advanced f l m)) → ∀ (l m : L), (better interpretation l m) →
      (advanced interpretation l m) := by
  intro L F serves better advanced interpretation commonAim criterion l m more
  exact criterion interpretation l m (commonAim l) (commonAim m) more

/-- V, pp. 93–94. Velleman denies necessary ubiquity to any particular moral norm. This denial
is his stated commitment. The scope of the second premise is all possible frames, not the
places a survey happened to cover. -/
theorem noMoralNormOfThatStatus :
    ∀ (C N : Type) (frame : C → Prop) (operative : C → N → Prop) (moral : N → Prop) (principle :
      N), (∀ (n : N), (moral n) → ¬(∀ (c : C), (frame c) → (operative c n))) → (∀ (c : C), (frame
      c) → (operative c principle)) → ¬moral principle := by
  intro C N frame operative moral principle position ubiquity norm
  exact position principle norm ubiquity

/-- V, pp. 94–96. The first premise is a minimal consequence of having a recognizably moral
way of life. The second records the denial on page 94. Keeping each norm inside the scope of
its community shows where the two claims apply. -/
theorem recognizablyMoralWaysOfLife :
    ∀ (C N : Type) (community : C → Prop) (norm : N → Prop) (embodies : C → N → Prop), (∀ (c : C),
      (community c) → ∃ (n : N), (norm n) ∧ (embodies c n)) → (∀ (n : N), (norm n) → ¬(∀ (c : C),
      (community c) → (embodies c n))) → (∀ (c : C), (community c) → ∃ (n : N), (norm n) ∧
      (embodies c n)) ∧ ¬(∃ (n : N), (norm n) ∧ ∀ (c : C), (community c) → (embodies c n)) := by
  intro C N community norm embodies each noSingle
  exact ⟨each,fun ⟨n,moral,allPlaces⟩ => noSingle n moral allPlaces⟩

/-- V, p. 96. The argument is about directly lifting the sofa by its ends. Velleman next
discusses the availability of a salient level of effort, which is a separate condition. -/
theorem liftingTheSofa :
    ∀ (T V H : Type) (lifting : T → Prop) (leftSpeed rightSpeed : T → V) (leftHeight rightHeight :
      T → H), (∀ (t : T), (lifting t) → (leftSpeed t) = (rightSpeed t)) → (∀ (t : T), (lifting t)
      → (leftHeight t) = (rightHeight t)) → ∀ (t : T), (lifting t) → ((leftSpeed t) , (leftHeight
      t)) = ((rightSpeed t) , (rightHeight t)) := by
  intro T V H lifting leftSpeed rightSpeed leftHeight rightHeight speed height t together
  rw [speed t together,height t together]

/-- VI, p. 117, cf. V, p. 96. Page 117 attaches the proviso about freedom to the community’s
coming to coordinate. The last sentence concerns the likelihood of an absence of moral
distinctions. The predicate for that assessment leaves its force intact. -/
theorem freeConvergence :
    ∀ (G W : Type) (free : G → Prop) (favour : G → W → Prop) (hospitable : W → Prop) (unlikelyDark
      : W → Prop), (∀ (g : G), (free g) → ∀ (w : W), (favour g w) → (hospitable w)) → (∀ (w : W),
      (hospitable w) → (unlikelyDark w)) → ∀ (g : G) (w : W), (free g) → (favour g w) →
      (unlikelyDark w) := by
  intro G W free favour hospitable unlikelyDark tendency likelihood g w spontaneous preference
  exact likelihood w (tendency g spontaneous w preference)

/-- VI, p. 101. The opening of this chapter distinguishes the fear that a particular practice
could be morally permissible from the fear that nothing has any recognizable moral status. The
positive verdict in the first case is already a moral one. -/
theorem permittingAnUnsavoryPractice :
    ∀ (W A : Type) (permitted forbidden : W → A → Prop) (unsavory : A → Prop) (w : W), (∃ (a : A),
      (unsavory a) ∧ (permitted w a)) → ¬(∀ (a : A), ¬permitted w a ∧ ¬forbidden w a) := by
  intro W A permitted forbidden unsavory w there none
  obtain ⟨a,_,yes⟩ := there
  exact (none a).1 yes

/-- VII, p. 127. The antecedent preserves the reference to one’s own morality across the
attitudes. The co-presence of the attitudes is taken from Velleman’s claim of compatibility.
It is not inferred from a collection of possible social changes. -/
theorem aspiringToProgress :
    ∀ (P M : Type) (embodies hopesForMore peculiar : P → M → Prop) (serious : P → Prop), (∀ (p :
      P) (m : M), (embodies p m) → (hopesForMore p m) → (serious p)) → ∀ (p : P), (∃ (m : M),
      (embodies p m) ∧ (hopesForMore p m) ∧ (peculiar p m)) → (serious p) ∧ ∃ (m : M), (peculiar p
      m) ∧ (hopesForMore p m) := by
  intro P M embodies hopesForMore peculiar serious sufficient p attitudes
  obtain ⟨m,already,more,here⟩ := attitudes
  exact ⟨sufficient p m already more,m,here,more⟩

/-- VII, pp. 119, 121–122. Velleman changes Nagel’s declaration of love to a marriage
proposal. The timing of the recognition is retained in the conclusion. The order relation
refers only to this call. -/
theorem theRecordedVoice :
    ∀ (T : Type) (after : T → T → Prop) (heardRecording proposes : T → Prop) (knows : T → Prop),
      (∀ (u t : T), (heardRecording u) → (after t u) → (knows t)) → (∃ (u t : T), (heardRecording
      u) ∧ (after t u) ∧ (proposes t)) → ∃ (t : T), (proposes t) ∧ (knows t) ∧ ∃ (u : T),
      (heardRecording u) ∧ (after t u) := by
  intro T after heardRecording proposes knows retained event
  obtain ⟨u,t,heard,later,words⟩ := event
  exact ⟨t,words,retained u t heard later,u,heard,later⟩

/-- VII, p. 127, cf. I, p. 3. Velleman suggests this way of explaining a common name. Its
functional ground is a premise. Page 3 also discusses a family resemblance. The use of the
same word by itself is not the functional premise. -/
theorem theQuestionOfAFunction :
    ∀ (M F : Type) (countsAsMorality : M → Prop) (serves : M → F → Prop) (ground : F → Prop), (∃
      (f : F), (ground f)) → (∀ (f : F), (ground f) → ∀ (m : M), (countsAsMorality m) → (serves m
      f)) → ∃ (f : F), ∀ (m : M), (countsAsMorality m) → (serves m f) := by
  intro M F countsAsMorality serves ground basis applies
  obtain ⟨f,h⟩ := basis
  exact ⟨f,applies f h⟩

/-- VII, p. 127. The variable p ranges over people forming communities collectively. The
assumptions spell out what Velleman takes to belong to the human form of life. The norms and
the aspects may depend on the community. -/
theorem normsInACommunity :
    ∀ (P C N H : Type) (forms : P → C → Prop) (shares : C → N → Prop) (expresses : N → H → Prop)
      (aspect : H → Prop), (∀ (p : P), ∃ (c : C), (forms p c)) → (∀ (p : P) (c : C), (forms p c) →
      ∃ (n : N), (shares c n)) → (∀ (c : C) (n : N), (shares c n) → ∃ (h : H), (aspect h) ∧
      (expresses n h)) → ∀ (p : P), ∃ (c : C) (n : N) (h : H), (forms p c) ∧ (shares c n) ∧
      (aspect h) ∧ (expresses n h) := by
  intro P C N H forms shares expresses aspect form share express p
  obtain ⟨c,people⟩ := form p
  obtain ⟨n,values⟩ := share p c people
  obtain ⟨h,part,about⟩ := express c n values
  exact ⟨c,n,h,people,values,part,about⟩

/-- VII, p. 127. Velleman points out what would be required by this way of thinking. The
predicate groundedInValue refers to the proposed justification common to all moralities, not
to any appreciation of particular goods in their own settings. -/
theorem aFunctionAndItsValue :
    ∀ (F : Type) (groundedInValue acrossBoundaries : F → Prop) (f : F), (∀ (u : F),
      (groundedInValue u) → (acrossBoundaries u)) → ¬acrossBoundaries f → ¬groundedInValue f := by
  intro F groundedInValue acrossBoundaries f must noValue proposed
  exact noValue (must f proposed)

/-- VII, p. 127, cf. V, pp. 98–99. The earlier inference about a development is applied to
developments restricted to those that retain specificity. Whether such a development is
possible is left as the premise expressed by Velleman’s may. The comparison is of a morality
with a possible development of its own. -/
theorem developingWithoutConvergence :
    ∀ (M F : Type) (moral : M → Prop) (serves : M → F → Prop) (develops : M → M → Prop) (better :
      F → M → M → Prop) (f : F) (remainsSpecific : M → M → Prop), (∀ (m : M), (moral m) → (serves
      m f)) → (∀ (m : M), (moral m) → (serves m f) → ∃ (n : M), (develops m n) ∧ (serves n f) ∧
      (better f n m) ∧ (remainsSpecific m n)) → ∀ (m : M), (moral m) → ∃ (n : M), (serves m f) ∧
      (develops m n) ∧ (remainsSpecific m n) ∧ (serves n f) ∧ (better f n m) := by
  intro M F moral serves develops better f remainsSpecific same growth m old
  let specific := fun x y => develops x y ∧ remainsSpecific x y
  have route : ∀ x, moral x → serves x f → ∃ y, specific x y ∧ serves y f ∧ better f y x := by
    intro x earlier role
    obtain ⟨y,step,still,more,own⟩ := growth x earlier role
    exact ⟨y,⟨step,own⟩,still,more⟩
  obtain ⟨n,first,⟨step,own⟩,now,more⟩ :=
    PhilosophyLean.Velleman.fromEachExistingMorality M F moral serves specific better f same route m old
  exact ⟨n,first,step,own,now,more⟩

/-- VII, pp. 126–127. Here p ranges over the attitudes possible on Velleman’s account. The
witness is the possibility he describes for a relativist, not a claim to have surveyed an
actual population. The necessity under discussion is the demand introduced at the foot of page
126. -/
theorem seriousnessWithLocalValidity :
    ∀ (P M : Type) (own believesFurther : P → M → Prop) (serious persuaded : P → Prop), (∀ (p : P)
      (m : M), (own p m) → (believesFurther p m) → (serious p)) → (∃ (p : P) (m : M), (own p m) ∧
      (believesFurther p m) ∧ ¬persuaded p) → (∃ (p : P), (serious p) ∧ ¬persuaded p) ∧ ¬(∀ (p :
      P), (serious p) → (persuaded p)) := by
  intro P M own believesFurther serious persuaded sufficient possible
  obtain ⟨p,m,ours,canImprove,without⟩ := possible
  have engaged := theBeliefThatSuffices P M own believesFurther serious sufficient p ⟨m,ours,canImprove⟩
  exact ⟨⟨p,engaged,without⟩,fun demand => without (demand p engaged)⟩

end PhilosophyLean.Velleman.CrossReadings

/-!
引文与版本核对（原书页码；不改底本）。外部资料仅用来核定出处。

* 67 注 34、135。John Benjamins 所列 Wierzbicka 吃喝篇为 65–89 页，
  不含 492。Cambridge 列 1985 年言语行为篇为 491–514 页，摘要也涉及
  英语施事名称的文化限制。未取得原刊 492、494 页，不能据此坐实移引。
  https://benjamins.com/catalog/tsl.84.05wie
  https://doi.org/10.1017/S0047404500011489
* 102 注 2、132。Nagel 的 The View from Nowhere 版权页记 1986 初版，
  1989 平装，目录第四章第 54 页起。正文引语另出 1983 年同名论文。
  https://api.pageplace.de/preview/DT0400.9780199769926_A23609536/preview-9780199769926_A23609536.pdf
* 113 注 22、134。Taylor, Human Agency and Language（1985），
  致谢 vii 第 1 项明确自述原载 Mischel 编 The Self（Blackwell, 1977），
  103–135 页。这里只核出版年与页段，未见原版 114 页以下的逐字引语。
  https://api.pageplace.de/preview/DT0400.9781316044834_A23888949/preview-9781316044834_A23888949.pdf
* 113 注 23、135。Ethics 109(2), 1999，338–374 页。Self to Self
  目录 vii 的第四章 70 页起、第五章 110 页起，出版社网站亦列 70–109。
  版权页初版作 2006，出版社目录的纸本出版日作 2005-10-17。原论文页段
  以期刊记录为准，文集 Sources xi 另列的 606–628 实为 109(3) 的另一篇。
  https://doi.org/10.1086/233898
  https://doi.org/10.1086/233924
  https://assets.cambridge.org/97805218/54290/frontmatter/9780521854290_frontmatter.pdf
  https://www.cambridge.org/core/books/self-to-self/114EAD8F11A028B88F12EDA2D019A988
-/

namespace PhilosophyLean.Weatherson.Rationality

/-! ## 第八章。§8.1，书页 195–200
特定信念 p 的评价可以用整个行为模式作证据，仍只追问哪项缺陷
应归给对 p 的态度。role 表示这次倾向属于 p 所起的作用，
source 则表示这种不理性有一部分由对 p 的态度解释。二者须分开。
书页 197 的条件只向不理性推出，不能把它的逆命题用作归理性的规则。 -/

variable {D P Q W R : Type}

def Attributed (role source : P → D → Prop) (defective : D → Prop) (p : P) :=
  ∃ d, role p d ∧ defective d ∧ source p d

def Diagnosis (role source : P → D → Prop) (defective : D → Prop)
    (rational : P → Prop) :=
  ∀ p, Attributed role source defective p → ¬ rational p

/-- 日期与信封两项态度都参与了赌约。多项失误可同时存在。
true 代表信封和原赌约，false 代表日期和更换信封后的又一次错误。
第二次错误另有来由，不归给这两项态度。 -/
theorem dateAndEnvelope :
    ∃ role source : Bool → Bool → Prop,
      Diagnosis role source (fun _ => True) (fun p => p = false) ∧
      role false true ∧ role true true ∧ role false false ∧ ¬ role true false ∧
      source true true ∧ (∀ p, ¬ source p false) ∧
      Attributed role source (fun _ => True) true ∧
      ¬ Attributed role source (fun _ => True) false := by
  refine ⟨fun p d => p = false ∨ d = true, fun p d => p = true ∧ d = true,
    ?_,Or.inl rfl,Or.inr rfl,Or.inl rfl,by decide,⟨rfl,rfl⟩,by decide,⟨true,Or.inr rfl,trivial,rfl,rfl⟩,?_⟩
  · rintro p ⟨_,_,_,hp,_⟩ hx
    exact Bool.noConfusion (hx.symm.trans hp)
  · rintro ⟨_,_,_,h,_⟩
    exact Bool.noConfusion h

/-- Ch. 8, pp. 197–199. The alternative of fifty dollars on p. 197 lets the envelope figure in
a different choice. Weatherson uses a pattern as evidence for the explanatory premise. The
formal step applies his sufficient condition for irrationality. -/
theorem envelopeAcrossDecisions :
    ∀ (P D : Type) (role source : P → D → Prop) (defective : D → Prop) (rational : P → Prop) (date
      amount : P) (bet cash : D), (Diagnosis role source defective rational) → (rational date) →
      (role date bet) → (defective bet) → (role amount bet) → (role amount cash) → ¬role date cash
      → (defective cash) → ((source amount bet) ∨ (source amount cash)) → ¬source date bet ∧
      ¬rational amount ∧ (∃ (d : D), (role amount d) ∧ ¬role date d ∧ (defective d)) := by
  intro P D role source defective rational date amount bet cash criterion good byDate badBet byAmount amountCash noDate badCash explanation
  refine ⟨fun h => criterion date ⟨bet,byDate,badBet,h⟩ good,criterion amount ?_,cash,amountCash,noDate,badCash⟩
  exact explanation.elim (fun h => ⟨bet,byAmount,badBet,h⟩) (fun h => ⟨cash,amountCash,badCash,h⟩)

/-- “这是白得的一元”这一答法是例中人物的倾向。对两种赔率作价值
比较只是分析者的计算。信封与日期不同时改变。 -/
def betMind : Dispositions Unit Bool Prop where
  columns _ w := w = true
  invokesDominance _ := True
  interested _ := True
  plain _ := True
  supposing p _ := p true

theorem dispositionAndMerit (w : Nat) (lower : 10 < w) (upper : w < 1000000000) :
    BeliefConditions betMind (fun w => w = true) ∧
    worth w 1 1 10 ∧ ¬ worth w 1 1 1000000000 ∧
    (10 : Nat) < 50 ∧ (50 : Nat) < 1000000000 := by
  refine ⟨⟨⟨(),trivial,⟨true,rfl⟩,fun _ h => h⟩,?_⟩,
    (coraline w lower upper).1,(coraline w lower upper).2,by decide,by decide⟩
  exact fun _ _ => propext ⟨fun _ => rfl, fun _ => trivial⟩

/-- Ch. 8, pp. 198–199. Weatherson considers a breakdown of vigilance specifically when a
billion dollars is at stake. He allows a practical failing here while retaining the
rationality of the belief about Agincourt. -/
theorem failingToReconsider :
    ∀ (amountCorrect staysGiven reopens accepts dateRational practicalFailure : Prop),
      amountCorrect → dateRational → staysGiven → (staysGiven → ¬reopens) → (staysGiven → accepts)
      → (amountCorrect → ¬reopens → practicalFailure) → amountCorrect ∧ accepts ∧ practicalFailure
      ∧ dateRational := by
  intro amountCorrect staysGiven reopens accepts dateRational practicalFailure correct rational given fixed decides failure
  exact ⟨correct,decides given,failure correct (fixed given),rational⟩

/-- Ch. 5, pp. 145–146, cf. Ch. 8, pp. 196–197, 199–200, 216. Weatherson says explicitly that
Coraline's rational true belief falls short of knowledge. For this reconstruction we use the
requirement on inquiry from Chapter 5. At p. 216 he distinguishes the risk attaching to
reliance on a proposition from the mistake about the choice faced. -/
theorem dateBeliefAndRisk :
    ∀ (Q P : Type) (i : (Inquiry Q P)) (knows trueOf believed rational : P → Prop) (date : P) (q :
      Q), (RespectsIRT i knows) → (Inquiry.required i q) → (Inquiry.risky i q date) → (trueOf
      date) → (believed date) → (rational date) → ((trueOf date) ∧ (believed date) ∧ (rational
      date)) ∧ ¬knows date ∧ ¬(∀ (p : P), (trueOf p) → (believed p) → (rational p) → (knows p)) := by
  intro Q P i knows trueOf believed rational date q irt must risk correct accepts reasonable
  have absent := required_inquiry irt must risk
  exact ⟨⟨correct,accepts,reasonable⟩,absent,fun h => absent (h date correct accepts reasonable)⟩

/-- 不用 Given 的存在见证代替对每个相关问题的 RCQ。 -/
theorem relevantDisagreement {d : Dispositions Q W R} {p : W → Prop}
    {b : Prop} (test : b → BeliefConditions d p) {q : Q}
    (asked : d.interested q) (different : d.plain q ≠ d.supposing p q) : ¬ b :=
  fun h => different ((test h).2 q asked)

/-! §8.2，书页 201–202。B 是至少一次正面，C 是首掷之后有正面。
两者的差集恰好是首掷正面而此后全为反面，即使把停掷以后的项
补成反面，该差集也不变。 -/
def ever (s : Nat → Bool) := ∃ n, s n = true

def later (s : Nat → Bool) := ∃ n, s (n+1) = true

theorem exceptionalSequence (s : Nat → Bool) :
    ((ever s ∧ ¬ later s) ↔ (s 0 = true ∧ ∀ n, s (n+1) = false)) ∧
    (∃ t, ever t ∧ ¬ later t) := by
  constructor
  · constructor
    · rintro ⟨⟨n,h⟩,no⟩
      constructor
      · cases n with
        | zero => exact h
        | succ k => exact False.elim (no ⟨k,h⟩)
      · intro i
        cases eq : s (i+1) with
        | false => rfl
        | true => exact False.elim (no ⟨i,eq⟩)
    · rintro ⟨h,tail⟩
      exact ⟨⟨0,h⟩,fun ⟨k,yes⟩ => Bool.noConfusion ((tail k).symm.trans yes)⟩
  · refine ⟨fun n => decide (n = 0),⟨0,rfl⟩,?_⟩
    rintro ⟨n,yes⟩
    exact Nat.succ_ne_zero n (of_decide_eq_true yes)

def implicationBC (w : Pair) := anyHead w = false ∨ afterFirst w = true

/-- 第 202 页的目标是 ¬B ∨ C。假定它后两项逐列同奖，原先偏好 B
的严格见证恰被删掉。只检查这一题，毋须假定 p 永不能用于别处。 -/
theorem coinAgreement (p : Pair → Prop) :
    WeaklyBeats headsBet p false true ↔ p (true,false) := by
  constructor
  · rintro ⟨_,⟨a,b⟩,live,lt⟩
    cases a <;> cases b
    · exact False.elim (Nat.lt_irrefl 0 lt)
    · exact False.elim (Nat.lt_irrefl 1 lt)
    · exact live
    · exact False.elim (Nat.lt_irrefl 1 lt)
  · intro live
    exact ⟨fun w _ => weaker_coin_claim_dominates.1 w trivial,
      (true,false),live,by decide⟩

/-- A single comparison on all four columns. The conditional answer restricts that table. -/
def coinQuestion : Dispositions Unit Pair Prop where
  columns _ _ := True
  invokesDominance _ := True
  interested _ := True
  plain _ := WeaklyBeats headsBet (fun _ => True) false true
  supposing p _ := WeaklyBeats headsBet p false true

/-- Ch. 8, pp. 202, 215. The unconditional answer compares the bets on the whole original
table. The conditional answer uses its surviving columns. This calculation uses only the
second of the two necessary conditions for belief. -/
theorem dominanceQuestionOnTheCoins :
    ∀ (p : Pair → Prop), ¬(p ((true , false))) → ¬RCQ coinQuestion p ∧ ¬BeliefConditions
      coinQuestion p := by
  intro p excludes
  have changes : ¬RCQ coinQuestion p := by
    intro stable
    exact excludes ((coinAgreement p).mp (Eq.mp (stable () trivial) weaker_coin_claim_dominates))
  exact ⟨changes,fun h => changes h.2⟩

/-- The second game on p. 202. False selects A and true selects B. -/
def outcomeBet (chooseB : Bool) (w : Pair) : Nat :=
  if chooseB then (if anyHead w then 1 else 0) else 1

/-- Ch. 8, pp. 201–202. In Weatherson's second game Red says that at least one toss lands
heads or tails. All histories in this binary representation have an initial toss, so this bet
pays one throughout. The all-tails history separates it from the bet on B. -/
theorem anyOutcomeAndAHead :
    (WeaklyBeats outcomeBet (fun (_w : Pair) => True) false true) ∧ (∀ (w : Pair), (outcomeBet
      true w) < (outcomeBet false w) ↔ w = (false , false)) := by
  refine ⟨⟨?_,(false,false),trivial,by decide⟩,?_⟩
  · rintro ⟨a,b⟩ _
    cases a <;> cases b <;> decide
  · rintro ⟨a,b⟩
    cases a <;> cases b <;> decide

/-- Ch. 8, pp. 201–202. Page 202 explicitly flags the step from taking a negation to be
possible to rejecting belief. We keep it as a premise alongside the chooser's view of this
exception. The weights have a common positive denominator. -/
theorem takingTheExceptionAsPossible :
    ∀ (total failB failC exc : Nat) (might believes : (Pair → Prop) → Prop), 0 < total → failB =
      failC → failB + failB = failC → exc ≤ failC → (might (fun (w : Pair) => ¬implicationBC w)) →
      (∀ (p : Pair → Prop), (might (fun (w : Pair) => ¬p w)) → ¬believes p) → total - exc = total
      ∧ ¬believes implicationBC ∧ ¬(∃ (t : Nat), t ≤ total ∧ (t ≤ total - exc → (believes
      implicationBC))) := by
  intro total failB failC exc might believes _pos same half bound possible excludes
  have zero := (probability_one_and_dominance failB failC exc same half bound).2.2.1
  have absent := excludes implicationBC possible
  subst exc
  exact ⟨rfl,absent,fun ⟨_,le,h⟩ => absent (h le)⟩

/-- 第 215 页谈 C 以及“第二掷以后有正面”。后者在两次正面就停的
规定下会漏掉开头两次正面的正权事件。此处按公平且独立取四种等权
开头，问在保持原停掷规定时能给这个事件多高的概率。 -/
def firstTwo (i : Pair) := i.1 = true ∧ i.2 = true

theorem stoppingMatters (afterTwo : Pair → Nat) (n : Nat) (pos : 0 < n)
    (bound : ∀ i, afterTwo i ≤ n) (stop : ∀ i, firstTwo i → afterTwo i = 0) :
    let count := afterTwo (true,true) + afterTwo (true,false) +
      afterTwo (false,true) + afterTwo (false,false)
    count ≤ 3*n ∧ count < 4*n := by
  have h := stop (true,true) ⟨rfl,rfl⟩
  have a := bound (true,false)
  have b := bound (false,true)
  have c := bound (false,false)
  dsimp
  omega

end PhilosophyLean.Weatherson.Rationality

namespace PhilosophyLean.Weatherson.Games

/-! §8.3，书页 203–209。先从表 8.1–8.3 区分信息、回应与均衡，
再检验表 8.4 的对称性、零权列和理性一致性。所有概率用同分母权数。
分子的乘积因子 d 与两个行动相同，故省去除以 d。 -/

def choiceValue (a s : Bool) : Nat :=
  if a then (if s then 4 else 0) else 1

def otherValue (_a s : Bool) : Nat := if s then 0 else 1

def weighted (t : Table Bool Bool) (a : Bool) (x y : Nat) :=
  x * t a true + y * t a false

theorem tableEightOne (x y : Nat) :
    (weighted choiceValue false x y < weighted choiceValue true x y ↔ y < 3*x) ∧
    (weighted choiceValue true x y < weighted choiceValue false x y ↔ 3*x < y) := by
  change (x*1+y*1 < x*4+y*0 ↔ _) ∧ (x*4+y*0 < x*1+y*1 ↔ _)
  omega

def mutualBest (r c : Table Bool Bool) (a b : Bool) :=
  (∀ i, r i b ≤ r a b) ∧ (∀ j, c a j ≤ c a b)

theorem tableEightTwo (a b : Bool) :
    (∀ x, otherValue x true < otherValue x false) ∧
    (mutualBest choiceValue otherValue a b ↔ a = false ∧ b = false) := by
  unfold mutualBest
  cases a <;> cases b <;> decide

/-- 表 8.3。r、c 分别是 A₁、S₁ 的权数。行玩家两项收益都加 1，
原负一格移到零，故可用自然数。每个正权选择须为最佳回应。 -/
def supported (d x first second : Nat) :=
  x ≤ d ∧ (0 < x → second ≤ first) ∧ (x < d → first ≤ second)

def damascus (d r c : Nat) :=
  supported d r (c + 11*(d-c)) (10*c) ∧ supported d c r (d-r)

theorem mixedDamascus (d r c : Nat) (pos : 0 < d) :
    damascus d r c ↔ 2*r = d ∧ 20*c = 11*d := by
  unfold damascus supported
  omega

/-- 表 8.4。向上为 true。一般的共同知识是否能确定一个共同概率，
须另用 Uniqueness 和对称性。只看期望时，允许非对称均衡。 -/
def arrow (a b : Bool) : Nat := if a || b then 1 else 0

def upDown (d a b : Nat) := supported d a d b ∧ supported d b d a

theorem upDownEquilibria (d a b : Nat) :
    upDown d a b ↔ a ≤ d ∧ b ≤ d ∧ (a = d ∨ b = d) := by
  unfold upDown supported
  omega

theorem symmetryStep (d x : Nat) : upDown d x x ↔ x = d := by
  rw [upDownEquilibria]
  omega

theorem asymmetricReplies (d a : Nat) (chance : a < d) :
    upDown d a d ∧ ¬ upDown d a a ∧
    weighted arrow false d 0 = weighted arrow true d 0 ∧
    weighted arrow false a (d-a) < weighted arrow true a (d-a) := by
  refine ⟨(upDownEquilibria ..).mpr ⟨Nat.le_of_lt chance,Nat.le_refl _,Or.inr rfl⟩,
    fun h => Nat.ne_of_lt chance ((symmetryStep ..).mp h),rfl,?_⟩
  change a*1 + (d-a)*0 < a*1 + (d-a)*1
  omega

/-- C 与 B 对 A 同取 a/d，A 对 B 取 1。A 的实际行动放在两种情形里。
两个观察者同看这两种情形，并按 a、d−a 加权。在每种情形都使用
同一组看法。这只检验最佳回应与二阶相容性，不预定何为理性证据。 -/
def bestArrow (play : Bool) (yes no : Nat) :=
  ∀ other : Bool, weighted arrow other yes no ≤ weighted arrow play yes no

theorem sharedForecast (d a : Nat) (chance : a < d) :
    0 < d-a ∧ upDown d a d ∧
    (∀ actual : Bool, bestArrow actual d 0 ∧ bestArrow true a (d-a)) ∧
    ∃ cb : Bool → Nat, (∀ actual, cb actual = a) ∧
      (if cb true = a then a else 0) + (if cb false = a then d-a else 0) = d := by
  refine ⟨by omega,(asymmetricReplies _ _ chance).1,?_,fun _ => a,fun _ => rfl,?_⟩
  · intro actual
    constructor
    · intro other
      cases actual <;> cases other <;> exact Nat.le_refl _
    · intro other
      cases other
      · exact Nat.le_of_lt (asymmetricReplies _ _ chance).2.2.2
      · exact Nat.le_refl _
  · simp only [if_true]
    omega

/-- 保留对方出 down 的列与删去它，恰好是第 3 章零权列的两种读法。
反事实再添一个表失真的情形，则两方向都无弱支配。 -/
theorem gameDomain (domain : Bool → Prop) :
    (WeaklyBeats arrow domain true false ↔ domain false) ∧
    (Best arrow domain false ↔ ¬ domain false) := by
  constructor
  · constructor
    · rintro ⟨_,b,h,lt⟩
      cases b
      · exact h
      · exact False.elim (Nat.lt_irrefl 1 lt)
    · intro live
      refine ⟨?_,false,live,by decide⟩
      intro b _
      cases b <;> decide
  · constructor
    · exact fun best live => Nat.not_lt_of_ge (best true false live) (by decide)
    · intro dead a b live
      cases b
      · exact False.elim (dead live)
      · cases a <;> decide

def uncertainTable (a : Bool) (w : Option Bool) :=
  match w with
  | some b => arrow a b
  | none => if a then 0 else 1

theorem bothRisks :
    ¬ WeaklyBeats uncertainTable (fun _ => True) true false ∧
    ¬ WeaklyBeats uncertainTable (fun _ => True) false true :=
  ⟨fun h => Nat.not_lt_of_ge (h.1 none trivial) (by decide),
    fun h => Nat.not_lt_of_ge (h.1 (some false) trivial) (by decide)⟩

/-- 第 207 页用的是“只按已知的理性可推出”。作者从一方获知转到
另一方能用相同理由。把这一步、同分可选及知识许可删列分别列为前提。
结论仍只是不可知。第 209 页再到不信，另须知道不可知及不相容原则。 -/
theorem notForcedUp (know : Prop) (domain allowed : Bool → Prop)
    (transfer : know → ¬ domain false)
    (permit : Best arrow domain false → allowed false)
    (onlyReason : know → ∀ b, allowed b → b = true) : ¬ know := by
  intro h
  exact Bool.noConfusion (onlyReason h false (permit ((gameDomain domain).2.mpr (transfer h))))

theorem fromNotKnowing (canKnow knowsLimit full : Prop)
    (proof : ¬ canKnow) (recognized : (¬ canKnow) → knowsLimit)
    (ban : full → ¬ knowsLimit) : ¬ full :=
  fun f => ban f (recognized proof)

/-- Ch. 8, pp. 206–208. Weatherson grants the proposed implication from rationality to playing
up within his reductio. Together with knowledge of the opponent's rationality this removes the
down column on the stipulated payoff table. -/
theorem whenRationalityFixesTheMove :
    ∀ (live rational : Bool → Prop), (∀ (b : Bool), (live b) → (rational b)) → (∀ (b : Bool),
      (rational b) → b = true) → ¬live false ∧ (Best arrow live false) ∧ ¬WeaklyBeats arrow live
      true false := by
  intro live rational knows entails
  have gone : ¬live false := fun h => Bool.noConfusion (entails false (knows false h))
  exact ⟨gone,(gameDomain live).2.mpr gone,fun beats => gone ((gameDomain live).1.mp beats)⟩

end PhilosophyLean.Weatherson.Games

namespace PhilosophyLean.Weatherson.Thresholds

/-! §§8.4.1–8.4.4，书页 210–214。认识态度是否服从一条有解释力的
规律，不能由数轴本身判定。此处先保留作者的具体阈值，再用任意
真分数 m/n 检查几种独立异议。 -/

theorem arbitraryLine :
    (98750 : Nat) < 98755 ∧ (98755 : Nat) < 98760 ∧
    ∀ t : Nat, ((¬ t ≤ 98750) ∧ t ≤ 98760) ↔ 98750 < t ∧ t ≤ 98760 := by
  refine ⟨by decide,by decide,?_⟩
  intro t
  omega

/-- Blaise 的灾难没有书中规定的货币价格。用增长的有限损失考察同一
现象。对任意 m/n < 1，选有利权数 m+1 与不利权数 n-m，
则有利概率严格高于原线。只要损失够大，赌约仍严格较差。 -/
theorem highChanceBadBet (m n : Nat) (low : m < n) :
    (m+1)*n > m*(n+1) ∧
    (n-m)*(m+2) > (m+1)*1 ∧ ¬ worth (m+1) (n-m) 1 (m+2) := by
  have h := Nat.mul_le_mul_right (m+2) (show 1 ≤ n-m by omega)
  unfold worth
  rw [Nat.add_mul,Nat.mul_add m n]
  omega

/-- Ch. 8, pp. 212–213. Section 8.4.3 turns to the attitudes ascribed by the Lockean. Marie's
remark concerns the possibility of the event's failure. Judging the combination irrational is
a further step in the discussion. -/
theorem bothAttitudesUnderTheThreshold :
    ∀ (believesEvent saysMightFail believesMightFail : Prop) (threshold : Nat), threshold ≤ 999 →
      (threshold ≤ 999 → believesEvent) → saysMightFail → (saysMightFail → believesMightFail) →
      believesEvent ∧ believesMightFail := by
  intro believesEvent saysMightFail believesMightFail threshold high classify says sincere
  exact ⟨classify high,sincere says⟩

/-- Ch. 8, p. 212. Marie allows the one-in-a-thousand outcome. Weatherson judges that her
reply is exactly right and that she has made no mistake. The latter judgment enters separately
from agreement with the known chance. -/
theorem anAccurateChanceReport :
    ∀ (chance credence reported : Nat) (happens believes mistaken : Prop), chance = 999 → credence
      = chance → reported = credence → ¬happens → (believes → ¬happens → mistaken) → ¬mistaken →
      reported = chance ∧ credence = 999 ∧ ¬happens ∧ ¬believes := by
  intro chance credence reported happens believes mistaken odds identity report absent falseBelief accurate
  exact ⟨report.trans identity,identity.trans odds,absent,fun h => accurate (falseBelief h absent)⟩

/-- 对所有有理内点，构造四个互斥事件的非负权数。按“都真、
只有前者真、只有后者真、都假”的顺序。阈值采用严格不等式，
所以把达到阈值也计入的版本有同一反例。 -/
theorem conjunctionAtAnyLine (m n : Nat) (lo : 0 < m) (hi : m < n) :
    ∃ both first second neither : Nat,
      both + first + second + neither = 3*n ∧
      3*m < both + first ∧ 3*m < both + second ∧ both < 3*m := by
  exact ⟨3*m-1,2,2,3*(n-m-1),by omega,by omega,by omega,by omega⟩

/-- Ch. 8, pp. 213–214. Page 214 uses strict inequalities. We hold fixed the sample and the
qualifications on rationality, awareness and reflective endorsement. To transfer an empirical
frequency one needs these same qualifications in the descriptions of both attitudes. -/
theorem strictCrossingsTransfer :
    ∀ (S : Type) (shared : S → Prop) (b : S → Bool → Bool → Prop) (c : S → Bool → Bool → Nat) (t :
      Nat), (∀ (s : S) (x y : Bool), t < (c s x y) → (b s x y)) → (∀ (s : S) (x y : Bool), (c s x
      y) < t → ¬b s x y) → (∀ (s : S), (shared s) → t < (c s true false) → t < (c s false true) →
      (c s true true) < t → (shared s) ∧ (b s true false) ∧ (b s false true) ∧ ¬b s true true) := by
  intro S shared b c t above below s qualified first second both
  exact ⟨qualified,above s true false first,above s false true second,below s true true both⟩

/-! §§8.5.1–8.5.4，书页 215–216。回到 RCQ。把回答某个选项优于
另一个看成命题，假设该题有人关心，且条件回答确实把前者列为较好。
第 216 页需分别谈“不应拿 p 作前提”的根据与“某人的行为失当”的根据。 -/
theorem preferenceTransfer {Q W : Type} (d : Dispositions Q W Prop) (p : W → Prop)
    (q : Q) (asked : d.interested q) (conditions : BeliefConditions d p)
    (givenP : d.supposing p q) : d.plain q :=
  Eq.mpr (conditions.2 q asked) givenP

theorem groundsOfCriticism (rational riskObjection serious becauseRisk : Prop)
    (warning : riskObjection → ¬ rational ∨ serious)
    (mistakenChoice : serious → ¬ becauseRisk)
    (issue : riskObjection) :
    (rational → serious) ∧ (becauseRisk → ¬ rational) := by
  have f : rational → serious := fun r => (warning issue).resolve_left (fun nr => nr r)
  exact ⟨f,fun risk r => mistakenChoice (f r) risk⟩

end PhilosophyLean.Weatherson.Thresholds

namespace PhilosophyLean.Weatherson.EvidenceGame

/-! §§9.1–9.3，书页 217–221。如果眼前的争议正是证据包括什么，
不能把 K 和 K∧p 的差异先行固定。计算取两个期望的中点，
保留“只有当”的方向。用别的内分点也能挡下 Parveen 的蓝句。 -/

theorem manyAverages (a b : Nat) (pos : 0 < a) :
    a*45 + b*50 < (a+b)*50 ∧ (45+50 : Nat) < 2*50 := by
  omega

/-- 表 9.1。true 表示只取一盒，或预测只取一盒。 -/
def boxes (one prediction : Bool) : Nat :=
  (if prediction then 1000 else 0) + (if one then 0 else 1)

def predictionScore (one prediction : Bool) : Nat := if one == prediction then 1 else 0

theorem newcombGame (one prediction : Bool) :
    boxes false prediction = boxes true prediction + 1 ∧
    (Games.mutualBest boxes predictionScore one prediction ↔ one = false ∧ prediction = false) := by
  unfold Games.mutualBest
  cases one <;> cases prediction <;> decide

/-- 书页 220 印出的第二种协调仍写入 p。表 9.2 的右下格要求
不纳入 p。这里直接检验人的最佳回应与解释者的协调目标。 -/
theorem coordination (e : Bool) :
    ((∀ other, human other e ≤ human false e) ↔ e = false) ∧
    (Nash false e ↔ e = false) := by
  rw [interpreter_equilibria]
  cases e <;> decide

theorem binaryCases (p : Bool → Prop) : (∀ b, p b) ↔ p false ∧ p true := by
  constructor
  · exact fun h => ⟨h false,h true⟩
  · rintro ⟨h,j⟩ b
    cases b
    · exact h
    · exact j

/-- 表 9.2，9.3 与第 232 页反诘。按全书这组参数，只有未纳入 p
时单独下注收益为负，才有严格的两方协调问题。风险判准取两个
证据设定下的总分，因解释者两列总分相同，界限是输额 19。 -/
theorem doubleBest (loss : Int) (strict : 9 < loss) (a e : Bool) :
    ((∀ b, betReturn loss b e ≤ betReturn loss a e) ∧
     (∀ f, interpreter a f ≤ interpreter a e)) ↔ a = e := by
  cases a <;> cases e <;>
    simp [betReturn,interpreter,binaryCases] <;> omega

theorem evidenceBoundary (loss : Int) (strict : 9 < loss) (a e : Bool) :
    screened loss a e ↔ (a = true ∧ e = true ∧ loss ≤ 19) ∨
      (a = false ∧ e = false ∧ 19 ≤ loss) := by
  unfold screened
  cases a <;> cases e <;>
    simp [betReturn,interpreter,binaryCases] <;> omega

theorem lossFifteen :
    (∀ a e, screened 15 a e ↔ a = true ∧ e = true) ∧
    betReturn 15 true false = -6 ∧
    betReturn 15 true false < betReturn 15 false false ∧
    screened 19 true true ∧ screened 19 false false := by
  unfold screened
  decide

theorem midpointAndScreen (loss : Int) (strict : 9 < loss) :
    (screened loss true true ↔
      0 ≤ betReturn loss true true + betReturn loss true false) ∧
    (screened loss false false ↔
      betReturn loss true true + betReturn loss true false ≤ 0) := by
  rw [evidenceBoundary _ strict,evidenceBoundary _ strict]
  simp [betReturn] <;> omega

/-- §9.4，书页 222–225。表 9.3 的八个条件按作者顺序保留。
所称风险选择只在该组条件内使用。它不同于以帕累托序择优。 -/
def stag (r c : Bool → Bool → Int) :=
  r true false < r false false ∧ r false true < r true true ∧
  c false true < c false false ∧ c true false < c true true ∧
  r false false < r true true ∧ c false false ≤ c true true ∧
  r true true + r true false < r false true + r false false ∧
  c true true + c false true ≤ c true false + c false false

theorem stagRange (loss : Int) :
    stag (betReturn loss) interpreter ↔ 19 < loss := by
  simp [stag,betReturn,interpreter]
  omega

/-- 对称表 9.5 的固定 x 版本，单位 1/d。表 9.4 即 x/d=3。
严格均衡的区间为 0<x/d<4，区间内 (A,a) 双方都严格更好，
x/d>2 才满足上面八条件。 -/
def row (d x : Int) (a b : Bool) : Int := if a then (if b then 4*d else 0) else x

def completeGame (d x : Int) (a b : Bool) :=
  (∀ i, row d x i b ≤ row d x a b) ∧ (∀ j, row d x j a ≤ row d x b a)

theorem stagTable (d x : Int) :
    stag (row d x) (fun a b => row d x b a) ↔ 2*d < x ∧ x < 4*d := by
  simp [stag,row]
  omega

theorem preciseSignals (d x : Int) (lo : 0 < x) (hi : x < 4*d) (a b : Bool) :
    (completeGame d x a b ↔ a = b) ∧ row d x false false < row d x true true := by
  unfold completeGame
  cases a <;> cases b <;> simp [row,binaryCases] <;> omega

/-- 看见哪些命题是证据和看见某命题为真不同。若两个可及情境有
一项归证据不同，用单一答复不能在两处都给出完整证据名录。
由此推出效用不可知还需要两种证据确实给出不同效用。 -/
theorem imperfectInformation {W V : Type} (live : W → Prop) (price : W → V)
    {u v : W} (one : live u) (other : live v) (gap : price u ≠ price v) :
    ¬ ∃ answer, ∀ w, live w → answer = price w := by
  rintro ⟨answer,agrees⟩
  exact gap ((agrees u one).symm.trans (agrees v other))

/-- Ch. 9, pp. 221, 225. On the figures of Table 9.2, openness about evidence matters to the
value of accepting the wager. This is an instance of the dependence invoked on p. 225. A
distribution of signals would need further specification. -/
theorem theUnsettledBetValue :
    (¬(∃ (value : Int), ∀ (e : Bool), value = (human true e))) ∧ (∀ (e : Bool), (human false e) =
      0) ∧ (human true true) = 10 ∧ (human true false) = - 91 := by
  refine ⟨?_,fun _ => rfl,rfl,rfl⟩
  rintro ⟨value,h⟩
  have equal := (h true).symm.trans (h false)
  exact (by decide : human true true ≠ human true false) equal

end PhilosophyLean.Weatherson.EvidenceGame

namespace PhilosophyLean.Weatherson.NoisySignals

/-! §§9.4.1–9.4.2，书页 226–231。
在均匀先验没有截断后验的内区间，玩家看到 s 后，B 的条件期望为 s。
以 d 为正分母，阈值 y=2+h/d，信号 s=2+t/d，z=h−t。
两次独立均匀误差使信号差呈三角形。以面积解释概率，以及在一段
正概率区间逐点严格改进可提高事前期望，均作为分析前提留在算式外。
下文证明面积公式的代数化简、比较的方向、逐轮边界和有限排除。 -/

/-- 先验范围内 x 当真不小于 s−1/4 且不大于 s+1/4。取 d=4k。
不能把靠近端点截断的后验均值也直接写成 s。 -/
theorem initialBounds (k x s : Int) (error : s-k ≤ x ∧ x ≤ s+k) :
    (17*k < s → 16*k < x) ∧ (s < -k → x < 0) := by omega

/-- 在 0≤z/d≤1/2 内，正方形右上角的补三角面积比为
2(1/2−z/d)²。两边均表示 A 的期望乘 d²。 -/
theorem twoTriangles (d z : Int) :
    4*(d*d) - 2*((d-2*z)*(d-2*z)) = 2*(d*d)+8*(z*d)-8*(z*z) := by
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm d 2 z,
    Int.mul_comm d z,Int.mul_left_comm z 2 z]
  omega

def excess (d z : Int) := 8*(z*d) - 8*(z*z)
def previous (d z : Int) := 9*(z*d) - 8*(z*z)

/-- 令两项同值，则 t*d=excess，h*d=previous。两者都随 z 严格
增加，排除了二次方程的另一根。 -/
theorem triangleOrder (d z t : Int) (lo : 0 ≤ z) (lt : z < t) (hi : 2*t ≤ d) :
    previous d z < previous d t ∧ excess d z < excess d t := by
  have h := Int.mul_lt_mul_of_pos_left (show t+z < d from by omega) (show 0 < t-z by omega)
  have a := Int.mul_lt_mul_of_pos_right lt (show 0 < d from by omega)
  simp only [Int.sub_mul,Int.mul_add,Int.mul_comm t z] at h
  unfold previous excess
  omega

theorem atIndifference (d h t z : Int) (gap : h = t+z) :
    (t*d = excess d z ↔ h*d = previous d z) := by
  rw [gap,Int.add_mul]
  unfold excess previous
  omega

/-- 表 9.6（书页 229）。缩放 10^7，以界限超出 2 的部分记数。
每行的前两个数夹住 z；接下来的两个数夹住新界超额；
最后一项是排印数值的千倍。用上一行的整个区间推下一行。 -/
abbrev enclosures := List (Int × Int × Int × Int × Int)

def certifiedRows (lo hi : Int) : enclosures → Bool
  | [] => true
  | (a,b,l,u,printed) :: rest =>
    let d : Int := 10000000
    decide (0 ≤ a ∧ a ≤ b ∧ 2*b ≤ d ∧
      previous d a ≤ lo*d ∧ hi*d ≤ previous d b ∧
      l*d ≤ excess d a ∧ excess d b ≤ u*d ∧
      (printed-2000)*10000-5000 < l ∧ u < (printed-2000)*10000+5000)
    && certifiedRows l u rest

theorem tenRounds :
    4*22500000 = (9 : Int)*10000000 ∧
    certifiedRows 22500000 22500000 [
      (3750000,3750000,18750000,18750000,3875),
      (2760889,2760891,15989105,15989113,3599),
      (2211168,2211171,13777932,13777947,3378),
      (1827868,1827871,11950062,11950079,3195),
      (1538063,1538067,10411993,10412016,3041),
      (1309257,1309261,9102732,9102757,2910),
      (1123643,1123648,7979085,7979117,2798),
      (970242,970247,7008840,7008873,2701),
      (841740,841745,6167099,6167133,2617)] = true := by
  decide

/-! §9.4.2。列玩家知道 x，行玩家信号均匀落在 [x−1/4,x+1/4]。
若行的阈值是 y，行选 A 对应信号低于 y。取 d=4k，z=(y−x)d。
未饱和时有利长度 k+z，总长 2k。计算不采用第 231 页印出的斜率。 -/
theorem uniformLength (k z : Int) :
    4*(k+z)*(4*k) = (2*(4*k)+8*z)*(2*k) := by
  simp only [Int.add_mul,Int.mul_assoc,Int.mul_left_comm k 4 k,
    Int.mul_left_comm z 4 k,Int.mul_left_comm k 2 k,Int.mul_left_comm z 2 k]
  omega

theorem preciseColumn (d x y : Int) :
    (x < 2*d + 8*(y-x) ↔ 9*x < 2*d+8*y) ∧
    (2*d + 8*(y-x) < x ↔ 2*d+8*y < 9*x) := by omega

/-- d=8，x=22/8，y=23/8。两种规则甚至给出相反严格偏好。
印文在此给 20/8，区间长度给 24/8。 -/
theorem printedSlopeFails :
    let d : Int := 8
    let x : Int := 22
    let y : Int := 23
    0 < y-x ∧ 4*(y-x) < d ∧
    2*d+4*(y-x) < x ∧ x < 2*d+8*(y-x) ∧
    2*d+4*y < 5*x ∧ 9*x < 2*d+8*y := by decide

/-- 偏离基准收益 2 的上界，以 d² 缩放。two=true 表示双噪声。
当 z≤0 时只取上界 0。饱和后 A 的收益至多 4，故超额至多 2。
精确信号方与单噪声方在后验不被截断的区间适用同一线性上界。 -/
def cap (two : Bool) (d z : Int) : Int :=
  if z ≤ 0 then 0
  else if d ≤ 2*z ∨ (two = false ∧ d ≤ 4*z) then 2*(d*d)
  else if two then excess d z else 8*(z*d)

theorem capLinear (two : Bool) (d z : Int) (pos : 0 < d) (lo : 0 < z) :
    cap two d z ≤ 8*(z*d) := by
  have a := Int.mul_nonneg (show 0 ≤ z by omega) (show 0 ≤ z by omega)
  unfold cap excess
  split
  · omega
  · split
    · have hd : d ≤ 4*z := by omega
      have h := Int.mul_le_mul_of_nonneg_right hd (show 0 ≤ d by omega)
      rw [Int.mul_assoc] at h
      omega
    · split <;> omega

/-- 一次剔除。对方阈值不超过 2+h/d，且 A 仍可最优，则本方信号
不超过 2+(8/9)(h/d)。低端以同样的误差对称性反射后可用同一式。
比较函数取上界，未把它当成精确的反应函数。 -/
theorem oneDeletion (two : Bool) (d h t : Int) (pos : 0 < d) (high : 0 ≤ h)
    (survives : t*d ≤ cap two d (h-t)) : 9*t ≤ 8*h := by
  by_cases close : 0 < h-t
  · have bound := Int.le_trans survives (capLinear two d _ pos close)
    rw [Int.sub_mul] at bound
    apply Int.le_of_mul_le_mul_right _ pos
    rw [Int.mul_assoc, Int.mul_assoc]
    omega
  · have eq : cap two d (h-t) = 0 := by
      unfold cap
      rw [if_pos (show h-t ≤ 0 by omega)]
    rw [eq] at survives
    have nonpos : t ≤ 0 :=
      Int.le_of_mul_le_mul_right (by rw [Int.zero_mul]; exact survives) pos
    omega

/-- (9/8)^n 至少为 1+n/8。避免使用无穷次删除的正当性作为前提。 -/
theorem growth (n : Nat) : (n+8)*8^n ≤ 8*9^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc,
        show n.succ + 8 = (n+8)+1 from by omega, Nat.add_mul,Nat.one_mul]
    have le := Nat.mul_le_mul_right (8^n) (show 8 ≤ n+8 from by omega)
    omega

/-- 用同一分母记初始超额 b 和候选超额 a。只要 a>0，至多 8b 轮后，
即使用较宽的几何上界，候选也已超过它。双边轮流传界时一轮可包含
两次推断。轮数不求最小。 -/
theorem finiteExclusion (a b n : Nat) (apos : 0 < a) (large : 8*b ≤ n) :
    b*8^n < a*9^n := by
  have bound := growth n
  have lt := Nat.mul_lt_mul_of_pos_right (show 8*b < n+8 from by omega)
    (show 0 < 8^n from Nat.pow_pos (by decide))
  have rhs := Nat.mul_le_mul_right (9^n) apos
  rw [Nat.mul_assoc] at lt
  omega

/-- Ch. 9, p. 231. The quantifier order on p. 231 is checked for the geometric estimate. A
point inside the estimate need not survive all other grounds of deletion. -/
theorem individualAndUniformRounds :
    ∀ (b : Nat), 0 < b → (∀ (a c : Nat), 0 < a → 0 < c → (∃ (n : Nat), (b * c) * 8 ^ n < a * 9 ^
      n)) ∧ (∀ (n : Nat), ∃ (c : Nat), 0 < c ∧ 9 ^ n < (b * c) * 8 ^ n) := by
  intro b hb
  constructor
  · intro a c ha _
    exact ⟨8*(b*c),finiteExclusion a (b*c) _ ha (Nat.le_refl _)⟩
  · intro n
    refine ⟨9^n+1,Nat.succ_pos _,?_⟩
    have h₁ := Nat.mul_le_mul_right (9^n+1) hb
    have h₂ := Nat.mul_le_mul_left (b*(9^n+1)) (show 1 ≤ 8^n from Nat.pow_pos (by decide))
    rw [Nat.one_mul] at h₁
    rw [Nat.mul_one] at h₂
    omega

/-- 每个具体的正有理偏离在一轮有限比较中已不能继续选 A。
在第 n 轮用 d·9^n 为共同分母，把对方的几何上界代入 cap。
令 n=8b 已足，故这里没有无穷序列存在性假设。 -/
theorem candidateFails (two : Bool) (d a b : Nat) (den : 0 < d) (pos : 0 < a) :
    ∃ n : Nat,
      let D : Int := ↑(d*9^n)
      let H : Int := ↑(b*8^n)
      let T : Int := ↑(a*9^n)
      cap two D (H-T) < T*D := by
  refine ⟨8*b,?_⟩
  dsimp
  have gap := Int.ofNat_lt.mpr (finiteExclusion a b (8*b) pos (Nat.le_refl _))
  have pd := Int.ofNat_pos.mpr (Nat.mul_pos den (show 0 < 9^(8*b) from Nat.pow_pos (by decide)))
  apply Int.lt_of_not_ge
  intro ok
  have hb := Int.ofNat_le.mpr (Nat.zero_le (b*8^(8*b)))
  have impossible := oneDeletion two _ _ _ pd hb ok
  omega

end PhilosophyLean.Weatherson.NoisySignals

namespace PhilosophyLean.Weatherson.BasicReasons

/-- Project Table 9.5 to possible payoffs. Each step shares a signal. -/
def signalPath (d : Int) : Nat → Int → Int → Prop
  | 0, a, b => a = b ∧ -d ≤ a ∧ a ≤ 5*d
  | j+1, a, b => ∃ v s : Int, signalPath d j a v ∧ -d ≤ b ∧ b ≤ 5*d ∧
    v-3 ≤ s ∧ s ≤ v+3 ∧ b-3 ≤ s ∧ s ≤ b+3

/-- Ch. 9, pp. 224, 227, 232. This projected compatibility example for Table 9.5 illustrates
the finite qualifications on p. 232. Radius 3/(2n) equals the book's quarter at n=6. The graph
forgets who observes each signal and does not specify Parveen's information. -/
theorem sharedSignalAndDominance :
    ∀ (n : Nat), 3 ≤ n → (∀ (j : Nat) (x : Int), j ≤ n → (signalPath (2 * (Int.ofNat n)) j (6 *
      (Int.ofNat n)) x) → 0 ≤ x) ∧ (signalPath (2 * (Int.ofNat n)) (n + 1) (6 * (Int.ofNat n)) (-
      6)) ∧ (∀ (v : Int), v = 0 ∨ v = 4 * (2 * (Int.ofNat n)) → - 6 < v) := by
  intro n hn
  constructor
  · have floor : ∀ (j : Nat) (x : Int), signalPath (2*(n : Int)) j (6*(n : Int)) x →
        6*(n : Int) - 6*(j : Int) ≤ x := by
      intro j
      induction j with
      | zero =>
        intro x step
        rw [signalPath] at step
        omega
      | succ j ih =>
        intro x step
        rw [signalPath] at step
        obtain ⟨v,s,hv,_,_,h₁,_,_,h₂⟩ := step
        have := ih v hv
        omega
    intro j x hj path
    have := floor j x path
    omega
  · have descend : ∀ j : Nat, j ≤ n+1 →
        signalPath (2*(n : Int)) j (6*(n : Int)) (6*(n : Int)-6*(j : Int)) := by
      intro j
      induction j with
      | zero => intro _; rw [signalPath]; omega
      | succ j ih =>
        intro hj
        rw [signalPath]
        refine ⟨6*(n : Int)-6*(j : Int),6*(n : Int)-6*(j : Int)-3,ih (by omega),?_⟩
        omega
    have path := descend (n+1) (Nat.le_refl _)
    rw [show 6*(n : Int)-6*((n+1 : Nat) : Int) = -6 from by omega] at path
    refine ⟨path,?_⟩
    intro v hv
    change v = 0 ∨ v = 4 * (2 * (n : Int)) at hv
    omega

/-- Ch. 9, pp. 239–241. After the mistaken criticism of H, the retained knowledge and lack of
a further basis in the actual case are Weatherson's substantive judgments. The proof uses them
as premises. Forgetting by itself supplies neither truth nor warrant. -/
theorem jaidynAfterTheReport :
    ∀ (remembers knows needs evidence : Bool → Prop) (confirmed : Prop), ¬remembers false →
      (remembers true) → ¬confirmed → (∀ (i : Bool), (remembers i) → (knows i) → confirmed) →
      (knows false) → ¬needs false → (∀ (i : Bool), (evidence i) ↔ (knows i) ∧ ¬needs i) →
      (evidence false) ∧ ¬knows true ∧ ¬evidence true ∧ ¬(∀ (i : Bool), (knows i) → (remembers i)) := by
  intro remembers knows needs evidence confirmed forgot record lack demand kept basic rule
  have lost : ¬knows true := fun k => lack (demand true record k)
  exact ⟨(rule false).mpr ⟨kept,basic⟩,lost,fun e => lost ((rule true).mp e).1,
    fun universal => forgot (universal false kept)⟩

inductive Report where
  | A | B | C
  deriving DecidableEq

def combine (start : Report → Prop) (p : Report) := start p ∧ start .C

/-- Ch. 9, pp. 237–239. Bird's inquirer has forgotten A but remembers the inferred B. In this
example we model direct conjunction from retained B and new C. No rule making every remembered
claim basic is used outside this example. -/
theorem birdAndCurrentStartingPoints :
    let origin : Report → Prop := fun (p : Report) => p ≠ Report.B; let available : Report → Prop
      := fun (p : Report) => p ≠ Report.A; let both : Report → Prop := fun (p : Report) => (origin
      p) ∧ (available p); (combine origin Report.A) ∧ ¬(combine origin Report.B) ∧ ¬(combine both
      Report.A) ∧ ¬(combine both Report.B) ∧ (combine available Report.B) ∧ ¬(combine available
      Report.A) := by
  unfold combine
  decide

/-- 一次合理遗忘若保留知识且使该结论不再需要另给支持，
便可由新的证据界限走一步。不变的观察史不等于不变的现时证据。 -/
def basisAfter (r : Nat) (retained basic : Prop) [Decidable retained] [Decidable basic] :=
  if retained ∧ basic then r+1 else r

theorem forgottenOrigin (r : Nat) (k basic : Prop) [Decidable k] [Decidable basic] :
    infer r (r+1) ∧ ¬ infer r (r+2) ∧
      (infer (basisAfter r k basic) (r+2) ↔ k ∧ basic) := by
  refine ⟨(new_observation r).1,(new_observation r).2.2.1,?_⟩
  unfold basisAfter infer
  split
  · rename_i h
    exact ⟨fun _ => h,fun _ => Nat.le_refl _⟩
  · rename_i h
    exact ⟨fun z => False.elim (Nat.not_succ_le_self _ z),fun x => False.elim (h x)⟩

/-- Ch. 9, pp. 238–239. Weatherson's book example supplies the variation in required support.
Knowledge in the second use is left open. The author treats this variation with interests as
inessential to his account of basic reasons. -/
theorem dependenceOnTheUse :
    ∀ (Q O : Type) (history reliability : Q) (supportNeeded known evidence : Q → Prop) (source : Q
      → O), (source history) = (source reliability) → (known history) → ¬supportNeeded history →
      (supportNeeded reliability) → (∀ (q : Q), (evidence q) ↔ (known q) ∧ ¬supportNeeded q) →
      (evidence history) ∧ ¬evidence reliability ∧ ¬(∃ (test : O → Prop), ∀ (q : Q), (evidence q)
      ↔ (test ((source q)))) := by
  intro Q O history reliability supportNeeded known evidence source same k basis needs rule
  have h := (rule history).mpr ⟨k,basis⟩
  have r : ¬ evidence reliability := fun e => ((rule reliability).mp e).2 needs
  refine ⟨h,r,?_⟩
  rintro ⟨test,agrees⟩
  have pass := (agrees history).mp h
  rw [same] at pass
  exact r ((agrees reliability).mpr pass)

/-- §9.8。先排除直接取得地址的路径。只凭两块牌同样可靠，
未能形式推出直接证据待遇也一致。另列解释者施加这一要求时的后果。 -/
theorem signsAsEvidence (main state skip : Prop)
    (both : main ∧ state → skip) (must : ¬ skip) (same : main ↔ state) :
    ¬ main ∧ ¬ state :=
  ⟨fun m => must (both ⟨m,same.mp m⟩),fun s => must (both ⟨same.mpr s,s⟩)⟩

/-- 直接证据排除后，若不存在别的独立来源，State 街推论须先信任
此处的指示牌；该信任又会令主体接受 Main 街。保留限制条件。 -/
theorem signsAsReasons (main state trust other : Prop)
    (only : state → trust ∨ other) (together : trust → main) (noMain : ¬ main) :
    (state → other) ∧ (¬ other → ¬ state) := by
  have f : state → other := fun s => (only s).resolve_left (fun t => noMain (together t))
  exact ⟨f,fun no s => no (f s)⟩

/-- Ch. 9, pp. 243–244. The book on p. 244 illustrates the grain of a method. The link from
what the author says to indirect support is specified for the material under consideration.
Its universal use for written testimony is not assumed. -/
theorem usesOfWrittenTestimony :
    ∀ (T M : Type) (record conjecture : T) (method : T → M) (directWorld directReport
      indirectWorld : T → Prop), (method record) = (method conjecture) → (directWorld record) →
      ¬directWorld conjecture → (directReport conjecture) → (∀ (t : T), (directReport t) →
      (indirectWorld t)) → (indirectWorld conjecture) ∧ ¬(∃ (rule : M → Prop), ∀ (t : T),
      (directWorld t) ↔ (rule ((method t)))) := by
  intro T M record conjecture method directWorld directReport indirectWorld same fact lacks said link
  refine ⟨link conjecture said,?_⟩
  rintro ⟨rule,spec⟩
  have h := (spec record).mp fact
  rw [same] at h
  exact lacks ((spec conjecture).mpr h)

/-- §9.9。反事实差异在固定目标处可见。同时，已知中间前提在
原探究中受到的批评仅在于没有独立起点。区分“有风险”和
“因风险可受批评”，后者才被 projection.risky 表示。 -/
theorem counterfactualAndGround (r : Nat) :
    infer r (r+1) ∧
    Checking.Challenge (projection r) (r+2) (r+1) ∧
    ¬ (projection r).risky (r+2) (r+1) ∧
    ¬ Checking.Challenge (projection (r+1)) (r+2) (r+1) := by
  obtain ⟨irt,restricted,later⟩ := no_feedback r
  have known := (new_observation r).1
  have next := (no_feedback (r+1)).1
  have old := irt _ known (r+2) (Or.inl trivial)
  have now := next (r+1) (by unfold infer; omega) (r+2) (Or.inl trivial)
  exact ⟨known,Or.inl restricted,old,fun h => h.elim later now⟩

end PhilosophyLean.Weatherson.BasicReasons

namespace PhilosophyLean.Weatherson.Power

/-! 第十章，书页 247–251。行动能力用可按所得信息执行并保证奏效的
方法表示。分别列明动作成功、能选出动作和应当执行动作的条件。 -/
variable {W S : Type}

def canSelect (signal : W → S) (success : W → W → Prop) :=
  ∃ method : S → W, ∀ w, success (method (signal w)) w

/-- Ch. 10, p. 247. We use one entry based on the available signal. The digits are those on p.
247. The proof checks information and reliable selection, leaving the further conditions on
deliberate rational performance to the text. -/
theorem enteringThePasscode :
    ∀ (S : Type) (signal : Nat → S) (other : Nat), other ≠ 220348 → (signal 220348) = (signal
      other) → (∃ (a : Nat), a = 220348) ∧ ¬(∃ (method : S → Nat), (method ((signal 220348))) =
      220348 ∧ (method ((signal other))) = other) ∧ (canSelect (fun (w : Nat) => w) Eq) := by
  intro S signal other distinct same
  refine ⟨⟨220348,rfl⟩,?_,id,fun _ => rfl⟩
  rintro ⟨method,first,second⟩
  exact distinct (second.symm.trans ((congrArg method same.symm).trans first))

theorem informationNeeded (signal : W → S) (success : W → W → Prop)
    (only : ∀ a w, success a w → a = w) (able : canSelect signal success) :
    ∀ x y, signal x = signal y → x = y := by
  obtain ⟨choose,h⟩ := able
  exact fun x y e => (only _ _ (h x)).symm.trans ((congrArg choose e).trans (only _ _ (h y)))

/-- Ch. 10, pp. 248–250. Thresholds model the proposed move from a speaker's knowledge
attribution to the actor's practical use. The book separately discusses what the actor could
truly say of herself and whether rationality principles should mention a language. -/
theorem ascriptionAcrossStrengths :
    ∀ (speaker actor : Nat), ((∀ (strength : Nat), speaker ≤ strength → actor ≤ strength) ↔ actor
      ≤ speaker) ∧ (speaker < actor → (∃ (strength : Nat), speaker ≤ strength ∧ ¬actor ≤
      strength)) := by
  intro speaker actor
  exact ⟨⟨fun h => h speaker (Nat.le_refl _),fun h _ h' => Nat.le_trans h h'⟩,
    fun h => ⟨speaker,Nat.le_refl _,Nat.not_le_of_lt h⟩⟩

def avoidsLargeLoss (d : Spot → Prop) (a : Spot) :=
  ∀ b : Spot, ¬ ∀ w : Spot, d w → sales a w + 1 < sales b w

/-- Ch. 4, pp. 95–97, cf. Ch. 10, pp. 248–249. The one-sale tolerance is our test of the
warning in note 2 on p. 249. It preserves the first reduction in Tables 4.2 and 4.3 but loses
the second one. Sites in Lean start at zero. -/
theorem oneSaleInTheSecondTable :
    ∀ (a : Spot), ((avoidsLargeLoss (fun (_w : Spot) => True) a) ↔ (inner a)) ∧ ((avoidsLargeLoss
      inner a) ↔ (inner a)) ∧ ((Undominated sales inner a) ↔ a = 2) := by
  unfold avoidsLargeLoss Undominated StrictlyBeats inner
  decide

/-- §§5.5、5.6 与第十章末。原有探究上无风险批评时，增加一项
应做的核查就足以改变必要条件。未偷加“通过即知道”的逆命题。 -/
theorem dutyAndKnowledge (i : Inquiry Bool Unit) (old : Immune i ()) (check : Prop) :
    (Immune (Checking.unite i (Checking.moralInquiry check)) () ↔ ¬ check) ∧
    (∀ k, RespectsIRT (Checking.unite i (Checking.moralInquiry check)) k →
      check → ¬ k ()) := by
  have f : Immune (Checking.unite i (Checking.moralInquiry check)) () ↔ ¬ check := by
    rw [Checking.allCurrent,Checking.rescueAndFeed]
    exact ⟨And.right,fun h => ⟨old,h⟩⟩
  exact ⟨f,fun _ irt duty claim => f.mp (irt () claim) duty⟩

end PhilosophyLean.Weatherson.Power

/-!
J. David Velleman, Foundations for Moral Relativism, second expanded edition (2015).
以下页码均为书页，正文所用 PDF 序号加 13。分清行动的归属、行动的根据
与根据的来历。模型里的可能情况、传递原则和时序都须另行说明。
-/
namespace PhilosophyLean.Velleman.Agency

open PhilosophyLean.Velleman

variable {E T M C X W A S : Type}

/-- II, pp. 8–9 and 11, nn. 5, 7. The player has a reason to explore a world with features
still unknown to him. Seeing round a corner requires moving the avatar. The required input
depends on the interface. Footnote 5 qualifies the account of where the viewing position is
located. -/
theorem lookingAroundCorner :
    ∀ (S I M : Type) (sees : S → Prop) (turns : S → M → Prop) (supplies : S → I → Prop) (moves : I
      → M → Prop), (∀ (s : S), (sees s) → (∃ (m : M), (turns s m))) → (∀ (s : S) (m : M), (turns s
      m) → (∃ (i : I), (supplies s i) ∧ (moves i m))) → (∀ (s : S), (sees s) → (∃ (m : M) (i : I),
      (turns s m) ∧ (supplies s i) ∧ (moves i m))) := by
  intro S I M sees turns supplies moves sight input s view
  obtain ⟨m,turned⟩ := sight s view
  obtain ⟨i,keys,effect⟩ := input s m turned
  exact ⟨m,i,turned,keys,effect⟩

/-- II, pp. 12–14 and n. 8. The skilled typist may have to type the word to recall which
fingers move. Velleman appeals to this familiar skill to explain how a player can still
operate the keyboard while intending an act in the virtual world. -/
theorem skilledManipulation :
    ∀ (A K : Type) (skilled intendsAct : A → Prop) (uses explicitlyIntends : A → K → Prop), (∀ (a
      : A), (skilled a) → (intendsAct a) ∧ (∃ (k : K), (uses a k))) → (∀ (a : A) (k : K), (skilled
      a) → (uses a k) → ¬explicitlyIntends a k) → (∃ (a : A), (skilled a)) → (∃ (a : A) (k : K),
      (intendsAct a) ∧ (uses a k) ∧ ¬explicitlyIntends a k) ∧ ¬(∀ (a : A) (k : K), (intendsAct a)
      → (uses a k) → (explicitlyIntends a k)) := by
  intro A K skilled intendsAct uses explicitlyIntends practice automatic oneSkilled
  obtain ⟨a,experienced⟩ := oneSkilled
  obtain ⟨will,k,actual⟩ := practice a experienced
  have tacit := automatic a k experienced actual
  exact ⟨⟨a,k,will,actual,tacit⟩,fun all => tacit (all a k will actual)⟩

/-- II, pp. 14–15. Velleman recalls a rider in a packed subway car identifying his elbow. When
a player points to an avatar the corresponding reading is that the figure is the speaker's
fictional body. The reading of the demonstrative is a premise. -/
theorem firstPersonReference :
    ∀ (P B U : Type) (speaker : U → P) (pointsTo : U → B) (bodyOf : P → B → Prop) (saysMe
      trueOfBody : U → Prop), (∀ (u : U), (saysMe u) → ((trueOfBody u) ↔ (bodyOf ((speaker u))
      ((pointsTo u))))) → (∀ (p : P) (b : B) (u : U), (bodyOf p b) → (speaker u) = p → (pointsTo
      u) = b → (saysMe u) → (trueOfBody u)) := by
  intro P B U speaker pointsTo bodyOf saysMe trueOfBody reading p b u own who here said
  apply (reading u said).mpr
  rw [who,here]
  exact own

/-- II, p. 20. The exchange involves three messages. The middle one indicates how its sender
read the first. The last reveals how the middle one was understood and accommodates the
reading it disclosed. This describes successful reciprocal adjustment. -/
theorem adaptingWhatIsSaid :
    ∀ (M R : Type) (indicates : M → M → R → Prop) (answers : M → M → Prop) (adjusts : M → R →
      Prop) (showsReading : M → M → Prop), (∀ (a b c : M) (r : R), (indicates b a r) → (answers c
      b) → (adjusts c r) ∧ (showsReading c b)) → (∀ (a b c : M), (∃ (r : R), (indicates b a r)) →
      (answers c b) → (showsReading c b) ∧ (∃ (r : R), (indicates b a r) ∧ (adjusts c r))) := by
  intro M R indicates answers adjusts showsReading practice a b c turn answer
  obtain ⟨r,read⟩ := turn
  obtain ⟨change,showing⟩ := practice a b c r read answer
  exact ⟨showing,r,read,change⟩

/-- III.1, p. 31. Velleman lays down these conditions without argument. In the cough example
the consideration is that coughing will relieve the tickle. A possible occasion of acting on
it need not be the occasion on which a cough actually escapes. -/
theorem potentialBasisOfAnAction :
    ∀ (C W : Type) (reason : C → Prop) (based causedAsReason : C → W → Prop) (acting : W → Prop),
      (∀ (c : C), (reason c) → ∃ (w : W), (based c w)) → (∀ (c : C) (w : W), (based c w) →
      (causedAsReason c w)) → (∀ (c : C) (w : W), (causedAsReason c w) → (acting w)) → ∀ (c : C),
      (reason c) → ∃ (w : W), (based c w) ∧ (causedAsReason c w) ∧ (acting w) := by
  intro C W reason based causedAsReason acting possible cause does c r
  obtain ⟨w,b⟩ := possible c r
  have h := cause c w b
  exact ⟨w,b,h,does c w h⟩

/-- V, p. 91 n. 15, cf. III.1, p. 31. W ranges over occasions possible for this agent and this
act. The condition is the one he endorses in note 15 and uses on page 31. No converse is
needed. -/
theorem possibleReasonForActing :
    ∀ (C W : Type) (reason : C → Prop) (actsOn : C → W → Prop), (∀ (c : C), (reason c) → ∃ (w :
      W), (actsOn c w)) → ∀ (c : C), (∀ (w : W), ¬actsOn c w) → ¬reason c := by
  intro C W reason actsOn possible c never used
  obtain ⟨w,actual⟩ := possible c used
  exact never w actual

/-- V, p. 91 n. 15. The example comes from Davidson. Velleman is unsure how Davidson would
resolve the dispute over reasons for acting. The identification of reasons with attitudes is
Velleman’s own and is left undefended in note 15. The two possibility claims do not fix a
joint occasion. -/
theorem addingSageToTheStew :
    ∀ (A F W : Type) (attitude reason : A → Prop) (content : A → F) (actsOn : A → W → Prop)
      (desire belief : A) (better sage : F), (content desire) = better → (content belief) = sage →
      (reason desire) → (reason belief) → (∀ (a : A), (reason a) → (attitude a)) → (∀ (a : A),
      (reason a) → ∃ (w : W), (actsOn a w)) → (∃ (a : A) (w : W), (attitude a) ∧ (content a) =
      better ∧ (actsOn a w)) ∧ ∃ (b : A) (v : W), (attitude b) ∧ (content b) = sage ∧ (actsOn b v) := by
  intro A F W attitude reason content actsOn desire belief better sage dc bc rd rb view potential
  obtain ⟨w,onDesire⟩ := potential desire rd
  obtain ⟨v,onBelief⟩ := potential belief rb
  exact ⟨⟨desire,w,view desire rd,dc,onDesire⟩,belief,v,view belief rb,bc,onBelief⟩

/-- III.1, p. 32 and n. 20. Velleman supplies a reading of Kant for the purposes of this
section. The universal condition concerns recognizability under the proposal. It makes no
claim about how many people in fact assent. -/
theorem proposalForAnyAgent :
    ∀ (D R : Type) (tends proposal admissible : D → Prop) (canRecognize : R → D → Prop), (∀ (d :
      D), (admissible d) → (tends d) ∧ (proposal d)) → (∀ (d : D), (proposal d) → ∀ (r : R),
      (canRecognize r d)) → ∀ (d : D), (admissible d) → (tends d) ∧ ¬(∃ (r : R), ¬canRecognize r
      d) := by
  intro D R tends proposal admissible canRecognize need rational d ok
  obtain ⟨helps,can⟩ := need d ok
  exact ⟨helps,fun ⟨r,h⟩ => h (rational d can r)⟩

/-- III.1, pp. 32–33 and n. 20. Velleman takes the people whose practices he has been
discussing to be agents and to lack the particular commitment he has just described. He
explicitly allows that they have desires and know of them. The second premise records his
reading of the ethnography. -/
theorem agencyWithoutThisConception :
    ∀ (P C : Type) (acts : P → Prop) (under : P → C → Prop) (k : C), (∀ (p : P), (acts p) → ∃ (c :
      C), (under p c)) → (∃ (p : P), (acts p) ∧ ¬under p k) → (∃ (p : P) (c : C), (acts p) ∧
      (under p c) ∧ c ≠ k) ∧ ¬(∀ (p : P), (acts p) → (under p k)) := by
  intro P C acts under k general instanceOf
  obtain ⟨p,a,n⟩ := instanceOf
  obtain ⟨c,h⟩ := general p a
  exact ⟨⟨p,c,a,h,fun e => n (e ▸ h)⟩,fun all => n (all p a)⟩

/-- III.1, p. 32 and n. 20. The second answer on p. 32 identifies a further motive by what it
would prevent. The third names it as respect for our own potential agency. Here the same
desire and proposed action are held fixed across the alternatives. -/
theorem respectBlocksTheDesire :
    ∀ (W : Type) (related : W → Prop) (moves fits inhibits : W → Prop), (∀ (w : W), (related w) →
      ¬fits w → (inhibits w)) → (∀ (w : W), (inhibits w) → ¬moves w) → ∀ (w : W), (related w) →
      ¬fits w → ¬moves w := by
  intro W related moves fits inhibits restraint effect w relevant unfit
  exact effect w (restraint w relevant unfit)

/-- III.1, pp. 29, 34–35. Velleman uses the journey from A to B to explain the practical use
of a description. The second premise introduces the force of a prior commitment. He describes
the passage through a how to an ought as a change in the presentation of a fact. -/
theorem guidanceInFirstPerson :
    ∀ (P C : Type) (held : P → C → Prop) (account : C → Prop) (direction committed binds : P → C →
      Prop), (∀ (p : P) (c : C), (held p c) → (account c) → (direction p c)) → (∀ (p : P) (c : C),
      (committed p c) → (direction p c) → (binds p c)) → ∀ (p : P) (c : C), (held p c) → (account
      c) → (committed p c) → (direction p c) ∧ (binds p c) := by
  intro P C held account direction committed binds applyHere obligation p c own way undertaking
  have guide := applyHere p c own way
  exact ⟨guide,obligation p c undertaking guide⟩

/-- III.1, pp. 34–35. Velleman applies the account to the person committed to undertaking
something as their own doing and holding the Kantian conception. The application uses the step
from this general commitment in its setting to commitment under the specific conception. -/
theorem proposingLawAsAnUndertaking :
    ∀ (P C : Type) (held : P → C → Prop) (account : C → Prop) (direction committed binds : P → C →
      Prop) (law : C) (undertakes : P → Prop), (∀ (p : P) (c : C), (held p c) → (account c) →
      (direction p c)) → (∀ (p : P) (c : C), (committed p c) → (direction p c) → (binds p c)) →
      (account law) → (∀ (p : P), (undertakes p) → (held p law) → (committed p law)) → ∀ (p : P),
      (undertakes p) → (held p law) → (binds p law) := by
  intro P C held account direction committed binds law undertakes first force holds particular p u h
  exact (guidanceInFirstPerson P C held account direction committed binds first force p law h holds (particular p u h)).2

/-- III.1, p. 35 n. 23. In note 23 Velleman replies to Enoch about the force of should.
Considering a change from within a perspective is expressly allowed. The premise about force
is the constitutivist reply being examined here. -/
theorem perspectiveOfShould :
    ∀ (Q P : Type) (hasForce independent : Q → Prop) (fromView : Q → P → Prop), (∀ (q : Q),
      (hasForce q) → ∃ (p : P), (fromView q p)) → (∀ (q : Q), (independent q) → ¬(∃ (p : P),
      (fromView q p))) → ∀ (q : Q), (independent q) → ¬hasForce q := by
  intro Q P hasForce independent fromView need withoutView q outside force
  exact withoutView q outside (need q force)

/-- III.1, pp. 35–36. A substantive requirement on conduct remains in place alongside the
reference to the same role. The reference concerns the object of a commitment contributing to
the deed. It does not introduce a prior successful enactment. -/
theorem commitmentInTheRole :
    ∀ (R X : Type) (deed moved : R → X → Prop) (ref : R → R) (r : R), (ref r) = r → ∀ (x : X),
      ((deed r x) ∧ (moved ((ref r)) x)) ↔ ((deed r x) ∧ (moved r x)) := by
  intro R X deed moved ref r self x
  rw [self]

/-- III.1, p. 36, cf. III.2, p. 48. Page 36 applies the structure of the waiter’s role to
autonomy. Here undertaking denotes an attempt that achieves its proposed effect. Velleman’s
claim is that one can become such a creature. -/
theorem autonomyOutOfCommitment :
    ∀ (R X : Type) (law motive : R → X → Prop) (ref : R → R) (autonomy : R) (undertaking : X →
      Prop), (ref autonomy) = autonomy → (∀ (x : X), (undertaking x) → (law autonomy x) ∧ (motive
      autonomy x)) → ∀ (x : X), (undertaking x) → (law autonomy x) ∧ (motive ((ref autonomy)) x) := by
  intro R X law motive ref autonomy undertaking self realises x h
  exact (commitmentInTheRole R X law motive ref autonomy self x).mpr (realises x h)

/-- III.1, p. 36. Velleman reads the waiter’s hereby as being a waiter out of commitment to
this role. The specification is his proposed reading. The example concerns the way the waiter
plays the part. -/
theorem beingAWaiterHereby :
    ∀ (R X : Type) (deed moved authentic : R → X → Prop) (ref : R → R) (waiter : R), (ref waiter)
      = waiter → (∀ (x : X), (authentic waiter x) ↔ (deed waiter x) ∧ (moved ((ref waiter)) x)) →
      ∀ (x : X), (deed waiter x) → ((authentic waiter x) ↔ (moved waiter x)) := by
  intro R X deed moved authentic ref waiter self account x conduct
  rw [account x, commitmentInTheRole R X deed moved ref waiter self x]
  exact ⟨fun h => h.2,fun h => ⟨conduct,h⟩⟩

/-- III.2, pp. 43, 49–50. Velleman returns to the tennis example to explain the need for a
shared distinction between doing well and doing badly. The failure concerns recognition of
this activity from the observed play. -/
theorem tellingWhatIsBeingDone :
    ∀ (P A : Type) (canTell senseOfWell : P → A → Prop) (entertain : A), (∀ (p : P) (a : A),
      (canTell p a) → (senseOfWell p a)) → ∀ (p : P), ¬senseOfWell p entertain → ¬canTell p
      entertain := by
  intro P A canTell senseOfWell entertain need p missing sees
  exact missing (need p entertain sees)

/-- III.2, pp. 49–50. The first premise is limited to distinctions needed to guide conduct
that others interpret in terms of doing well. Velleman distinguishes learning a sensibility in
one’s upbringing from the force it derives from the agent’s commitment. -/
theorem sharedDistinctionAndCommitment :
    ∀ (P D : Type) (committed : P → Prop) (uses indispensable binds : P → D → Prop), (∀ (p : P) (d
      : D), (uses p d) → (indispensable p d)) → (∀ (p : P) (d : D), (committed p) → (indispensable
      p d) → (binds p d)) → ∀ (p : P), (committed p) → (∃ (d : D), (uses p d)) → ∃ (d : D), (uses
      p d) ∧ (binds p d) := by
  intro P D committed uses indispensable binds need force p h someDistinction
  obtain ⟨d,guides⟩ := someDistinction
  exact ⟨d,guides,force p d h (need p d guides)⟩

/-- III.2, pp. 49–50. Velleman describes the two uses of a schema as packaging one’s conduct
and unpacking the conduct of others. This result coordinates the roles of the participants
under a single existential quantifier. It only describes what the schema enables. -/
theorem interpretingAndMakingInterpretable :
    ∀ (P S : Type) (uses : P → S → Prop) (canRead canShow : P → P → S → Prop), (∀ (p q : P) (s :
      S), (uses p s) → (uses q s) → (canShow p q s) ∧ (canRead p q s)) → ∀ (p q : P), (∃ (s : S),
      (uses p s) ∧ (uses q s)) → ∃ (s : S), (canShow p q s) ∧ (canRead q p s) ∧ (canShow q p s) ∧
      (canRead p q s) := by
  intro P S uses canRead canShow together p q shared
  obtain ⟨s,a,b⟩ := shared
  obtain ⟨showp,readp⟩ := together p q s a b
  obtain ⟨showq,readq⟩ := together q p s b a
  exact ⟨s,showp,readq,showq,readp⟩

/-- III.2, p. 49. Velleman brings up the aim of seeming dangerous in a conditional aside. The
requirement of anticipating another’s interpretation survives even where one means to
frustrate that interpretation. -/
theorem intendingToBeUnintelligible :
    ∀ (P : Type) (needsDangerous mustObscure needsAnticipation : P → Prop), (∀ (p : P),
      (needsDangerous p) → (mustObscure p)) → (∀ (p : P), (mustObscure p) → (needsAnticipation p))
      → ∀ (p : P), (needsDangerous p) → (needsAnticipation p) := by
  intro P needsDangerous mustObscure needsAnticipation needs anticipate p h
  exact anticipate p (needs p h)

/-! III.2，50–51。区分先取得「施事」的一般观念与先掌握如何使行为
可解读的方式。假如前者只能从先前已经亲历的施事学会，而每次施事
又都需要先有按该观念作的承诺，一段有开端的历史里便没有第一次。
维勒曼随后由图式的原初用途谈到成为行动者。这是第 50–51 页的推想。 -/
def before (p : Nat → Prop) (n : Nat) := ∃ m, m < n ∧ p m

theorem before_twice {p q : Nat → Prop} {n : Nat}
    (earlier : before p n) (requires : ∀ t, p t → before q t) : before q n := by
  obtain ⟨t,lt,h⟩ := earlier
  obtain ⟨u,lt',k⟩ := requires t h
  exact ⟨u,Nat.lt_trans lt' lt,k⟩

theorem no_first {p : Nat → Prop} (earlier : ∀ n, p n → before p n) :
    ∀ n, ¬ p n := by
  intro n
  induction n using Nat.strongInductionOn with
  | ind n ih =>
    intro step
    obtain ⟨m,lt,hm⟩ := earlier n step
    exact ih m lt hm

structure History where
  action : Nat → Prop
  explicitIdea : Nat → Prop
  pledge : Nat → Prop
  seesAsAnother : Nat → Prop
  sharedRule : Nat → Prop
  directed : Nat → Prop

/-- 这里的 pledge 专指明以施事为对象的承诺，区别于还没有作此描述
却已按图式塑造行为的倾向。 -/
def learned (h : History) :=
  (∀ n, h.explicitIdea n → before h.action n) ∧
  (∀ n, h.pledge n → before h.explicitIdea n)

def firstRoute (h : History) (n : Nat) :=
  before h.seesAsAnother n ∧ before h.sharedRule n ∧ h.directed n

theorem explicit_only (h : History) (old : learned h)
    (needs : ∀ n, h.action n → before h.pledge n) : ∀ n, ¬ h.action n :=
  no_first fun n a => before_twice (before_twice (needs n a) old.2) old.1

/-- III.2, p. 50. The puzzle on p. 50 begins with the suggestion that the idea requires prior
experience. The proof concerns that suggestion at the first action. It draws no conclusion
about what capacities preceded it. -/
theorem firstDeedAndIdea :
    ∀ (h : History) (n : Nat), (learned h) → (History.action h n) → ¬(before ((History.action h))
      n) → ¬(before ((History.explicitIdea h)) n) ∧ ¬(before ((History.pledge h)) n) := by
  intro h n old _ first
  have noIdea : ¬before h.explicitIdea n := fun prior => first (before_twice prior old.1)
  exact ⟨noIdea,fun prior => noIdea (before_twice prior old.2)⟩

/-- III.2, pp. 50–51. The argument turns on Velleman’s positive conjecture that coming to aim
at satisfying shared interpretative schemas made us agents. The history keeps explicit
commitment distinct from shaping conduct to elicit an interpretation. -/
theorem actingByASharedSchema :
    ∀ (h : History), (learned h) → (∀ (n : Nat), (firstRoute h n) → (History.action h n)) → ∀ (n :
      Nat), (firstRoute h n) → ¬(before ((History.action h)) n) → (History.action h n) ∧ ¬(before
      ((History.pledge h)) n) := by
  intro h old genealogy n shaped earlier
  have first := genealogy n shaped
  exact ⟨first,(firstDeedAndIdea h n old first earlier).2⟩

/-- III.2, pp. 50–51. What do the work in Velleman’s account are the schemas first developed
to interpret behaviour. The identity of the schema matters because its original purpose
supplies the criterion for later comparisons on p. 51. -/
theorem purposeOfTheSchema :
    ∀ (S : Type) (shared moulds conception : S → Prop), (∀ (s : S), (shared s) → (moulds s) →
      (conception s)) → (∃ (s : S), (shared s) ∧ (moulds s)) → ∃ (s : S), (shared s) ∧ (conception
      s) ∧ (moulds s) := by
  intro S shared moulds conception develops used
  obtain ⟨s,original,now⟩ := used
  exact ⟨s,original,develops s original now,now⟩

end PhilosophyLean.Velleman.Agency

namespace PhilosophyLean.Velleman.Agency

open PhilosophyLean.Velleman
open PhilosophyLean.Velleman.Doables

variable {C W P F : Type}

/-- IV, pp. 69–70. Here common knowledge is represented by truth along finite sequences of the
two participants’ epistemic alternatives. The first step gives each person’s knowledge. The
proposition contains both conditional intentions. -/
theorem bothKnowTheIntentions :
    ∀ (W : Type) (r : Bool → W → W → Prop) (w : W) (one other : W → Prop), (common r w (fun (x :
      W) => (one x) ∧ (other x))) → (everyone r w one) ∧ (everyone r w other) := by
  intro W r w one other known
  exact ⟨fun i x e => (known x (.step i .here e)).1,fun i x e => (known x (.step i .here e)).2⟩

/-- IV, pp. 69–70. Velleman says that each knows the intentions and that both know that they
know. This is the second step of his description. The accessibility relations are the same at
both steps. -/
theorem knowingThatTheOtherKnows :
    ∀ (W : Type) (r : Bool → W → W → Prop) (w : W) (intentions : W → Prop), (common r w
      intentions) → (everyone r w (fun (x : W) => (everyone r x intentions))) := by
  intro W r w intentions known i x first j y second
  exact known y (.step j (.step i .here first) second)

/-- VI, p. 103 and n. 4. Note 4 distinguishes the reference to the thinker from the additional
reference to this very reflexive thought. The two occurrences of the thought are kept in place
when a name is put in for the thinker. -/
theorem referenceToThisVeryThought :
    ∀ (T P : Type) (subject : T → P) (represents : T → P → T → Prop) (t : T), (represents t
      ((subject t)) t) → (∃ (p : P), p = (subject t) ∧ (represents t p t)) ∧ (∀ (q : P), (subject
      t) = q → (represents t q t)) := by
  intro T P subject represents t h
  exact ⟨⟨subject t,rfl,h⟩,fun _ e => e ▸ h⟩

/-- VI, pp. 103–104, 111. Velleman’s functional argument looks for a feature shared by the
activities he considers. He disclaims an exhaustive survey. The existence of an exercise
suffices for this inference without requiring everyone to perform every activity. -/
theorem whatFunctionsManifest :
    ∀ (P F : Type) (exercises manifests : P → F → Prop) (capacity : P → Prop) (covered : F →
      Prop), (∀ (p : P) (f : F), (covered f) → (exercises p f) → (manifests p f)) → (∀ (p : P) (f
      : F), (manifests p f) → (capacity p)) → ∀ (p : P), (∃ (f : F), (covered f) ∧ (exercises p
      f)) → (capacity p) := by
  intro P F exercises manifests capacity covered showIt needs p someAct
  obtain ⟨f,selected,act⟩ := someAct
  exact needs p f (showIt p f selected act)

/-- VI, p. 103 and n. 5. Velleman explicitly accepts this conditional consequence in note 5.
The possibility he mentions is not a report that the antecedent has been established. -/
theorem higherApesConditional :
    ∀ (X : Type) (ape selfAware person : X → Prop), (∀ (x : X), (selfAware x) → (person x)) → (∃
      (x : X), (ape x) ∧ (selfAware x)) → ∃ (x : X), (ape x) ∧ (person x) := by
  intro X ape selfAware person enough possibleCase
  obtain ⟨x,a,aware⟩ := possibleCase
  exact ⟨x,a,enough x aware⟩

/-- VI, pp. 112–115. The tension concerns the unending self-reference in thoughts that belong
to a particular individual. After reporting Passinsky’s proposal, Velleman describes the
experience as a strand of love. -/
theorem wonderAtThePerson :
    ∀ (P : Type) (noticesTension sublime strand : P → Prop), (∀ (p : P), (noticesTension p) →
      (sublime p)) → (∀ (p : P), (sublime p) → (strand p)) → ∀ (p : P), (noticesTension p) →
      (sublime p) ∧ (strand p) := by
  intro P noticesTension sublime strand feeling part p attends
  have response := feeling p attends
  exact ⟨response,part p response⟩

/-- VI, pp. 115–116. Velleman allows that going through a gallery with a companionable
stranger may be preferable to going alone. He takes that case as an appreciation of what makes
the stranger eligible for companionship. -/
theorem companyWithAStranger :
    ∀ (P : Type) (stranger eligible valued relationship : P → Prop), (∀ (p : P), (stranger p) →
      ¬relationship p) → (∃ (p : P), (stranger p) ∧ (eligible p) ∧ (valued p)) → ¬(∀ (p : P),
      (eligible p) → (valued p) → (relationship p)) := by
  intro P stranger eligible valued relationship noTies possibleVisit need
  obtain ⟨p,unknown,can,good⟩ := possibleVisit
  exact noTies p unknown (need p can good)

/-- VI, pp. 116–117. Velleman describes a time when one’s own company is no longer enough. In
his reading, what one misses about another and what is still unrealized in oneself are both
objects of appreciation in the same longing. -/
theorem longingForCompany :
    ∀ (X : Type) (lonely longs valuesOthers valuesOwn : X → Prop), (∀ (x : X), (lonely x) → (longs
      x)) → (∀ (x : X), (longs x) → (valuesOthers x) ∧ (valuesOwn x)) → ∀ (x : X), (lonely x) →
      (longs x) ∧ (valuesOthers x) ∧ (valuesOwn x) := by
  intro X lonely longs valuesOthers valuesOwn loss objects x empty
  have more := loss x empty
  exact ⟨more,objects x more⟩

end PhilosophyLean.Velleman.Agency

namespace PhilosophyLean.Weatherson.StoppedCoin

/-! §§8.2、8.5.1，书页 201–202、215。将还没有出现第二次正面的
前两掷接到预先给定的尾序列上。第一次尾部正面是否会实际掷出，只取决
于开头是否已经停掷。未掷结果不属于被问的事件。 -/

def openTail (i : Pair) := ¬ Rationality.firstTwo i

def reachedHead (s : Nat → Bool) :=
  ∃ n, s n = true ∧ ∀ j, j < n → s j = false

theorem earliestHead (s : Nat → Bool) : reachedHead s ↔ Rationality.ever s := by
  constructor
  · exact fun ⟨n,h,_⟩ => ⟨n,h⟩
  · rintro ⟨n,h⟩
    induction n using Nat.strongInductionOn with
    | _ n ih =>
      by_cases prior : ∃ j, j < n ∧ s j = true
      · obtain ⟨j,lt,hit⟩ := prior
        exact ih j lt hit
      · refine ⟨n,h,fun j lt => ?_⟩
        cases eq : s j with
        | true => exact False.elim (prior ⟨j,lt,eq⟩)
        | false => rfl

def afterSecond (i : Pair) (s : Nat → Bool) := openTail i ∧ reachedHead s

theorem literalReading (i : Pair) (s : Nat → Bool) :
    (afterSecond i s ↔ ¬ Rationality.firstTwo i ∧ Rationality.ever s) ∧
    (afterSecond (true,true) s ↔ False) := by
  unfold afterSecond openTail
  rw [earliestHead]
  exact ⟨Iff.rfl,⟨fun h => h.1 ⟨rfl,rfl⟩,False.elim⟩⟩

/-- 首两掷独立公平，四个开头分别有 n 份。每个未停开头下，尾部
至少一次正面的概率取 1。这里从第 202 页的等概率及折半假定得出
该尾部零失败权数。停掷时为 3/4，若一直掷则为 1。 -/
theorem exactThreeQuarters (n a b : Nat) (pos : 0 < n)
    (same : a = b) (half : a+a = b) :
    let stopped := (n-a) + (n-a) + (n-a)
    let continued := stopped + (n-a)
    stopped = 3*n ∧ continued = 4*n ∧ stopped < continued := by
  dsimp
  omega

/-- 再掷 m 次仍无正面的唯一尾串为全反面。计数的分母是 4·2^m。
三项误差和总分母之比可以小于任给 1/q，无需把“几乎必然”改成必然。 -/
theorem finiteTailError (q : Nat) :
    ∃ m : Nat, 3*(2^m-1) + 3 = 3*2^m ∧ 3*q < 4*2^m := by
  have bound (m : Nat) : m+1 ≤ 2^m := by
    induction m with
    | zero => decide
    | succ m ih => rw [Nat.pow_succ]; omega
  exact ⟨q,by have h := bound q; omega⟩

end PhilosophyLean.Weatherson.StoppedCoin

namespace PhilosophyLean.Weatherson.SignalLaw

/-! 表 9.5，书页 224、227–231。以下是本项目的连续区间计算，
仅用有理端点和分段多项式积分。固定公分母 d=4k，误差半宽为 k。
先验、条件独立与均匀密度取自题设。内区间的后验密度据联合密度
沿 x 的截面归一化。没有将该截面解释扩展到任意可测事件。 -/

def left (k s : Int) := max (-4*k) (s-k)
def right (k s : Int) := min (20*k) (s+k)

theorem posteriorSlice (k s x : Int) :
    (left k s ≤ x ∧ x ≤ right k s) ↔
      (-4*k ≤ x ∧ x ≤ 20*k) ∧ (x-k ≤ s ∧ s ≤ x+k) := by
  unfold left right
  omega

/-- 线性被积函数 x 的二倍定积分为端点平方差。截面宽恒为 2k，
其均值是 s。内区间中任意一段信号的边际密度为 1/6。 -/
theorem interiorMean (k s : Int) (inside : -3*k ≤ s ∧ s ≤ 19*k) :
    right k s - left k s = 2*k ∧
    right k s * right k s - left k s * left k s =
      (s+s) * (right k s - left k s) := by
  have a : left k s = s-k := by unfold left; omega
  have b : right k s = s+k := by unfold right; omega
  rw [a,b]
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm k s]
  omega

theorem truncatedEdge :
    left 4 80 = 76 ∧ right 4 80 = 80 ∧
    left 4 80 + right 4 80 < 2*80 ∧ 4*16 < left 4 80 := by decide

/-- x=s−k+t，另一信号为 x−k+u，t,u∈[0,w]，w=2k。
给定 t 时，有利条件为 u<w+z−t。宽度截为 [0,w]。 -/
def slice (w z t : Int) := min w (max 0 (w+z-t))

theorem squareSection (k s y t u : Int) :
    (s-k+t-k+u < y ↔ u < 2*k+(y-s)-t) ∧
    (0 ≤ y-s → y-s ≤ 2*k → 0 ≤ t → t ≤ 2*k →
      slice (2*k) (y-s) t = if t ≤ y-s then 2*k else 2*k+(y-s)-t) := by
  unfold slice
  constructor
  · omega
  · intros; split <;> omega

/-- 把截面沿 t 积分，以下为面积的两倍。z≥0 时先矩形，后梯形。
端点上一条线的宽度是零。右侧的整片和左侧的空片也由此确定。 -/
def squareMass (w z : Int) :=
  if z ≤ -w then 0 else
  if z ≤ 0 then (w+z)*(w+z) else
  if z ≤ w then 2*(w*w) - (w-z)*(w-z) else 2*(w*w)

theorem sectionIntegral (w z : Int) (hw : 0 < w) (hz : 0 ≤ z) (high : z ≤ w) :
    squareMass w z =
      z * (slice w z 0 + slice w z z) + (w-z) * (slice w z z + slice w z w) ∧
    squareMass w (-z) = (w-z) * (slice w (-z) 0 + slice w (-z) (w-z)) ∧
    squareMass w z + squareMass w (-z) = 2*(w*w) := by
  have a : slice w z 0 = w := by unfold slice; omega
  have b : slice w z z = w := by unfold slice; omega
  have c : slice w z w = z := by unfold slice; omega
  have e : slice w (-z) 0 = w-z := by unfold slice; omega
  have f : slice w (-z) (w-z) = 0 := by unfold slice; omega
  rw [a,b,c,e,f]
  unfold squareMass
  by_cases eq : z = w
  · subst z
    simp [Int.add_mul,Int.mul_add,hw,show ¬ w ≤ -w by omega,show ¬ w ≤ 0 by omega]
    <;> omega
  by_cases zero : z = 0
  · subst z
    simp [show ¬ (0:Int) ≤ -w by omega]
    <;> omega
  rw [if_neg (by omega),if_neg (by omega),if_pos high,if_neg (by omega),if_pos (by omega)]
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_neg,
    Int.neg_mul,Int.mul_zero,Int.mul_comm z w]
  omega

theorem supportEnds (w z t : Int) (ht : 0 ≤ t ∧ t ≤ w) :
    (w ≤ z → slice w z t = w ∧ squareMass w z = 2*(w*w)) ∧
    (z ≤ -w → slice w z t = 0 ∧ squareMass w z = 0) := by
  unfold slice squareMass
  constructor
  · intro h
    constructor
    · omega
    · by_cases a : w = 0
      · subst w; simp; split <;> simp_all <;> omega
      · rw [if_neg (by omega),if_neg (by omega)]
        split
        · rw [show z = w by omega,Int.sub_self,Int.zero_mul,Int.sub_zero]
        · rfl
  · intro h
    rw [if_pos h]
    omega

/-- 一方精确时，另一方的信号低于 y 的长度。角色互换时只要行方
的后验未遭截断，精确列信号 x 低于 y 的概率也按这个长度计算。 -/
def lengthBelow (k z : Int) := min (2*k) (max 0 (k+z))

theorem uniformCdf (k z : Int) (p : 0 < k) :
    (z ≤ -k → lengthBelow k z = 0) ∧
    (-k ≤ z → z ≤ k → lengthBelow k z = k+z) ∧
    (k ≤ z → lengthBelow k z = 2*k) ∧
    lengthBelow k z + lengthBelow k (-z) = 2*k := by
  unfold lengthBelow
  omega

/-- 第 231 页把“高于 y”、(1+2z)/2 和行方选 A 并列。
x=22/8、y=23/8 时，三者分别给 1/4、5/8、3/4。
前两者都使列方选择 b，实际的配合长度却使 a 严格较好。 -/
theorem threeReadings :
    let low := lengthBelow 2 (23-22)
    let high := 4-low
    let printed : Int := 5
    2*high = 2 ∧ 2*low = 6 ∧
    4*(2*high) < 22 ∧ 4*printed < 22 ∧ 22 < 4*(2*low) ∧
    5*22 > 2*8+4*23 ∧ 9*22 < 2*8+8*23 := by decide

/-- 以下把相对于 2 的期望超额按 d² 计。正半轴先截到相应的
误差范围，再在饱和区恒取 2d²。负半轴由互补性得到。 -/
def radius (two : Bool) (k : Int) := if two then 2*k else k
def clip (two : Bool) (k z : Int) := min (radius two k) (max 0 z)
def rise (two : Bool) (k z : Int) :=
  let v := clip two k z
  8 * (v*(4*k) - (if two then v*v else 0))
def plusA (two : Bool) (k z : Int) := rise two k z - rise two k (-z)

theorem fromSquare (k z : Int) (pos : 0 < k) :
    plusA true k z = 8 * (squareMass (2*k) z - (2*k)*(2*k)) := by
  have h : (2*k)*(2*k) = 4*(k*k) := by
    rw [Int.mul_assoc,Int.mul_left_comm k 2 k,← Int.mul_assoc 2 2]
    rfl
  unfold plusA rise clip radius squareMass
  simp only [if_true]
  split
  · rw [show min (2*k) (max 0 z) = 0 by omega,
      show min (2*k) (max 0 (-z)) = 2*k by omega]
    rw [Int.zero_mul,Int.zero_mul,h,Int.mul_assoc (2:Int) k (4*k),Int.mul_left_comm k 4 k]
    omega
  · split
    · rw [show min (2*k) (max 0 z) = 0 by omega,
        show min (2*k) (max 0 (-z)) = -z by omega]
      simp only [Int.mul_add,Int.add_mul,Int.mul_zero,Int.zero_mul,Int.neg_mul,Int.mul_neg,
        Int.mul_assoc,Int.mul_left_comm k 2 z,Int.mul_left_comm z 2 k,Int.mul_left_comm z 4 k,
        Int.mul_comm z k]
      omega
    · split
      · rw [show min (2*k) (max 0 z) = z by omega,
          show min (2*k) (max 0 (-z)) = 0 by omega]
        simp only [Int.mul_sub,Int.sub_mul,Int.mul_zero,Int.zero_mul,Int.mul_assoc,
          Int.mul_left_comm k 2 z,Int.mul_left_comm z 2 k,Int.mul_left_comm z 4 k,
          Int.mul_comm z k]
        omega
      · rw [show min (2*k) (max 0 z) = 2*k by omega,
          show min (2*k) (max 0 (-z)) = 0 by omega]
        rw [Int.zero_mul,Int.zero_mul,h,Int.mul_assoc (2:Int) k (4*k),Int.mul_left_comm k 4 k]
        omega

theorem fromLine (k z : Int) (pos : 0 < k) :
    plusA false k z = 8 * ((lengthBelow k z - k)*(4*k)) := by
  have id : min k (max 0 z) - min k (max 0 (-z)) = lengthBelow k z - k := by
    unfold lengthBelow
    omega
  simp only [plusA,rise,clip,radius,Bool.false_eq_true,if_false,Int.sub_zero]
  rw [← Int.mul_sub,← Int.sub_mul,id]

theorem reflection (two : Bool) (k z : Int) :
    plusA two k (-z) = -plusA two k z := by
  unfold plusA
  rw [Int.neg_neg]
  omega

theorem upperFormula (two : Bool) (k z : Int) (p : 0 < k) :
    rise two k z = NoisySignals.cap two (4*k) z := by
  unfold rise clip radius NoisySignals.cap NoisySignals.excess
  cases two <;> simp only [Bool.false_eq_true,Bool.true_eq_false,if_false,if_true,true_and,false_and,or_false]
  · split
    · rw [show min k (max 0 z) = 0 by omega,Int.zero_mul]; omega
    · split
      · rw [show min k (max 0 z) = k by omega,Int.mul_left_comm k 4 k,
          Int.mul_assoc (4:Int) k (4*k),Int.mul_left_comm k 4 k]
        omega
      · rw [show min k (max 0 z) = z by omega]
        omega
  · split
    · rw [show min (2*k) (max 0 z) = 0 by omega,Int.zero_mul,Int.zero_mul]; omega
    · split
      · rw [show min (2*k) (max 0 z) = 2*k by omega]
        simp only [Int.mul_assoc,Int.mul_left_comm k 2 k,Int.mul_left_comm k 4 k]
        omega
      · rw [show min (2*k) (max 0 z) = z by omega]
        omega

/-- 上端点递推中使用的 cap 是真实 A 超额的上界。下端点由
reflection 连同行动交换获得同一个界。 -/
theorem pointwiseDeletion (two : Bool) (k h y t : Int)
    (p : 0 < k) (nonneg : 0 ≤ h) (upper : y ≤ h) (beyond : 8*h < 9*t) :
    plusA two k (y-t) < t*(4*k) ∧
    (-t)*(4*k) < plusA two k ((-y)-(-t)) := by
  have nr : 0 ≤ rise two k (-(y-t)) := by
    have v : 0 ≤ clip two k (-(y-t)) ∧ clip two k (-(y-t)) ≤ 4*k := by
      unfold clip radius
      split <;> omega
    have a := Int.mul_le_mul_of_nonneg_left v.2 v.1
    have b := Int.mul_nonneg v.1 (show 0 ≤ 4*k by omega)
    unfold rise
    dsimp
    split <;> omega
  have less : plusA two k (y-t) < t*(4*k) := by
    unfold plusA
    rw [upperFormula _ _ _ p]
    by_cases yl : 0 ≤ y
    · apply Int.lt_of_not_ge
      intro hlt
      have le : t*(4*k) ≤ NoisySignals.cap two (4*k) (y-t) := by omega
      have imp := NoisySignals.oneDeletion two (4*k) y t (by omega) yl le
      omega
    · have s : y-t ≤ 0 := by omega
      have gt := Int.mul_pos (show 0 < t by omega) (show 0 < 4*k by omega)
      unfold NoisySignals.cap
      rw [if_pos s]
      omega
  rw [show -y - -t = -(y-t) by omega,reflection,Int.neg_mul]
  omega

/-! 书页 227–231。以下直接计算两个阈值策略的事前收益差。
信号和阈值均减去 2，坐标单位 1/d。先算 rise 的三倍定积分。
在 [0,r] 上，被积函数为 8(dz−z²) 或 8dz，在 z≥r 上为 2d²，
在 z≤0 上为 0。分割处接合，原函数值相减即可跨过分割处。 -/

def tail (two : Bool) (k z : Int) := max 0 (z - radius two k)

def curve (two : Bool) (d u v : Int) :=
  12 * ((u+v)*d) - (if two then 8*(u*u+u*v+v*v) else 0)

def primitive (two : Bool) (k z : Int) :=
  let v := clip two k z
  let d := 4*k
  12 * ((v*v)*d) - (if two then 8*((v*v)*v) else 0) +
    6*(d*d)*tail two k z

theorem cubicIdentity (two : Bool) (d u v : Int) :
    curve two d u v * (v-u) =
      (12*((v*v)*d) - (if two then 8*((v*v)*v) else 0)) -
      (12*((u*u)*d) - (if two then 8*((u*u)*u) else 0)) := by
  cases two <;>
    simp only [curve,Bool.false_eq_true,if_false,if_true,Int.add_mul,Int.mul_add,
      Int.sub_mul,Int.mul_sub,Int.mul_zero,Int.zero_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
    <;> omega

theorem integralBands (two : Bool) (k a b : Int) :
    primitive two k b - primitive two k a =
      curve two (4*k) (clip two k a) (clip two k b) * (clip two k b - clip two k a)
        + 6*((4*k)*(4*k)) * (tail two k b - tail two k a) := by
  rw [cubicIdentity,Int.mul_sub]
  unfold primitive
  dsimp
  omega

theorem curveBounds (two : Bool) (d u v : Int)
    (low : 0 ≤ u) (ord : u ≤ v) (high : v ≤ d) :
    0 ≤ curve two d u v ∧ curve two d u v ≤ 24*(v*d) := by
  have a := Int.mul_le_mul_of_nonneg_left (show u ≤ d by omega) low
  have b := Int.mul_le_mul_of_nonneg_left high low
  have c := Int.mul_le_mul_of_nonneg_left high (show 0 ≤ v by omega)
  have e := Int.mul_le_mul_of_nonneg_right ord (show 0 ≤ d by omega)
  have f := Int.mul_nonneg low low
  have g := Int.mul_nonneg low (show 0 ≤ v by omega)
  have h := Int.mul_nonneg (show 0 ≤ v by omega) (show 0 ≤ v by omega)
  unfold curve
  rw [Int.add_mul]
  split <;> omega

theorem integralBounds (two : Bool) (k a b q : Int)
    (p : 0 < k) (ord : a ≤ b) (n : 0 ≤ q) (top : 24*b ≤ q) :
    0 ≤ primitive two k b - primitive two k a ∧
    primitive two k b - primitive two k a ≤ q*(4*k)*(b-a) := by
  let u := clip two k a
  let v := clip two k b
  let e := tail two k b - tail two k a
  have rad : k ≤ radius two k ∧ radius two k ≤ 2*k := by
    unfold radius
    split <;> omega
  have widths : 0 ≤ u ∧ u ≤ v ∧ v ≤ 4*k ∧ 24*v ≤ q ∧
      0 ≤ e ∧ v-u + e ≤ b-a ∧ (0 < e → 6*(4*k) ≤ q) := by
    dsimp only [u,v,e,clip,tail]
    omega
  obtain ⟨nu,uv,vd,vq,ne,total,edge⟩ := widths
  have pd : 0 ≤ 4*k := by omega
  obtain ⟨a₀,a₁⟩ := curveBounds two (4*k) u v nu uv vd
  have b₀ := Int.mul_le_mul_of_nonneg_right vq pd
  rw [Int.mul_assoc] at b₀
  have b₁ := Int.mul_le_mul_of_nonneg_right (Int.le_trans a₁ b₀) (Int.sub_nonneg_of_le uv)
  have c₀ := Int.mul_nonneg a₀ (Int.sub_nonneg_of_le uv)
  have c₁ := Int.mul_nonneg (Int.mul_nonneg (show (0:Int) ≤ 6 by decide)
    (Int.mul_nonneg pd pd)) ne
  have e₁ : 6*((4*k)*(4*k))*e ≤ q*(4*k)*e := by
    by_cases empty : e = 0
    · rw [empty,Int.mul_zero,Int.mul_zero]
      exact Int.le_refl _
    · have t := Int.mul_le_mul_of_nonneg_right (edge (by omega)) pd
      rw [Int.mul_assoc] at t
      exact Int.mul_le_mul_of_nonneg_right t ne
  have sum := Int.mul_le_mul_of_nonneg_left total (Int.mul_nonneg n pd)
  rw [Int.mul_add] at sum
  rw [integralBands]
  change 0 ≤ curve two (4*k) u v * (v-u) + 6*((4*k)*(4*k))*e ∧
    curve two (4*k) u v * (v-u) + 6*((4*k)*(4*k))*e ≤ _
  omega

/-- 由阈值 b 改为 a，在 a<t<b 改选 B，别处保持原策略。
事前收益差乘 36d³。边际信号在该段均匀，密度 1/6。
括号内是 A 超额两部分的积分之差。 -/
def gain (two : Bool) (k y a b : Int) :=
  3*((4*k)*(b*b-a*a)) -
  2*((primitive two k (y-a) - primitive two k (y-b)) -
     (primitive two k (b-y) - primitive two k (a-y)))

theorem splitGain (two : Bool) (k y a b c : Int) :
    gain two k y a b + gain two k y b c = gain two k y a c ∧
    gain two k y b a = -gain two k y a b ∧ gain two k y a a = 0 ∧
    gain two k (-y) (-a) (-b) = gain two k y a b := by
  unfold gain
  rw [show -y - -a = a-y by omega,show -y - -b = b-y by omega,
    show -b - -y = y-b by omega,show -a - -y = y-a by omega]
  simp only [Int.neg_mul,Int.mul_neg,Int.neg_neg,Int.mul_sub]
  omega

theorem squareGain (d a b : Int) :
    3*(d*(b*b-a*a)) - 2*(3*a*d*(b-a)) = 3*(d*((b-a)*(b-a))) := by
  rw [Int.mul_assoc 3 a d,Int.mul_assoc 3 (a*d) (b-a)]
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_left_comm a d,Int.mul_comm b a]
  omega

/-- 对所有剩余对手阈值 y≤h 同时成立，故可在看到信号之前选用同一
改策。a≤b 允许相等以检验孤立点；a<b 时严格性来自整个区间。 -/
theorem exAnteBound (two : Bool) (k h y a b : Int)
    (pos : 0 < k) (hh : 0 ≤ h) (opponent : y ≤ h)
    (update : 8*h ≤ 9*a) (ordered : a ≤ b) :
    3*((4*k)*((b-a)*(b-a))) ≤ gain two k y a b := by
  have u := (integralBounds two k (y-b) (y-a) (3*a) pos
    (by omega) (by omega) (by omega)).2
  rw [show y-a-(y-b) = b-a by omega] at u
  have l := (integralBounds two k (a-y) (b-y) (24*max 0 (b-y)) pos
    (by omega) (by omega) (by omega)).1
  rw [← squareGain]
  unfold gain
  omega

/-- 两个方向的事前严格剔除。前轮的剩余区间是 [−h,h]，
第一轮已保证 h≤9k，所以整个改策段都在未截断的内区间。
以 y 的负值套用上界即得下界。低端由 −b 改为 −a 时改选 A。 -/
theorem exAnteDeletion (two : Bool) (k h a b : Int)
    (pos : 0 < k) (inside : h ≤ 9*k) (old : b ≤ h)
    (update : 8*h ≤ 9*a) (diff : a < b) :
    (-3*k ≤ 8*k-b ∧ 8*k+b ≤ 19*k) ∧
    ∀ y : Int, -h ≤ y → y ≤ h →
      0 < gain two k y a b ∧ 0 < gain two k y (-a) (-b) := by
  refine ⟨by omega,?_⟩
  intro y lo hi
  have L := exAnteBound two k h y a b pos (by omega) hi update (by omega)
  have R := exAnteBound two k h (-y) a b pos (by omega) (by omega) update (by omega)
  have reflected := (splitGain two k (-y) a b b).2.2.2
  rw [Int.neg_neg] at reflected
  have side : 0 < b-a := by omega
  have P := Int.mul_pos (show 0 < 4*k by omega) (Int.mul_pos side side)
  omega

/-- 一方精确时还需留意精确方的支持集。以 x=4 作首个共同上界，
反射下界为 0，两者都在支持集内。 -/
theorem preciseSupport (k h a b : Int) (pos : 0 < k) (start : h ≤ 8*k)
    (old : b ≤ h) (update : 8*h ≤ 9*a) (diff : a < b) :
    (-4*k ≤ 8*k-b ∧ 8*k+b ≤ 20*k) ∧
    ∀ y, -h ≤ y → y ≤ h →
      0 < gain false k y a b ∧ 0 < gain false k y (-a) (-b) :=
  ⟨by omega,(exAnteDeletion false k h a b pos (by omega) old update diff).2⟩

/-- 无截断段上，三倍平均值也可由两端与中点的辛普森公式计算。
这个等式把上面的三次原函数直接接回已从截面算出的两种收益。 -/
theorem quadraticMean (two : Bool) (k a m b : Int)
    (lo : 0 ≤ a) (mid : 2*m = a+b) (ord : a ≤ b) (hi : b ≤ radius two k) :
    2*curve two (4*k) a b = rise two k a + 4*rise two k m + rise two k b := by
  have ca : clip two k a = a := by unfold clip; omega
  have cb : clip two k b = b := by unfold clip; omega
  have cm : clip two k m = m := by unfold clip; omega
  have lin := congrArg (fun t : Int => t*(4*k)) mid
  have quad := congrArg (fun t : Int => t*t) mid
  dsimp at lin quad
  rw [Int.mul_assoc,Int.add_mul] at lin
  simp only [Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_left_comm m 2 m,Int.mul_comm b a] at quad
  unfold rise curve
  rw [ca,cb,cm,Int.add_mul]
  dsimp
  split <;> omega

theorem saturation (two : Bool) (k z : Int) (p : 0 < k) (h : radius two k ≤ z) :
    rise two k z = 2*((4*k)*(4*k)) := by
  rw [upperFormula _ _ _ p]
  unfold NoisySignals.cap
  unfold radius at h
  cases two <;> simp only [Bool.false_eq_true,Bool.true_eq_false,if_false,if_true,
    true_and,false_and,or_false] at * <;> rw [if_neg (by omega),if_pos (by omega)]

/-- 先验截面的两侧各有一个底与高均为 2k 的三角形。
中段宽 22k，高 2k。二倍总面积等于二倍先验宽乘信号带宽。
将 x 与 s 绕 2 反射同时交换高低两段。 -/
theorem signalDensity (k s : Int) (pos : 0 < k) :
    (-5*k ≤ s → s ≤ -3*k → right k s - left k s = s+5*k) ∧
    (-3*k ≤ s → s ≤ 19*k → right k s - left k s = 2*k) ∧
    (19*k ≤ s → s ≤ 21*k → right k s - left k s = 21*k-s) ∧
    left k (16*k-s) = 16*k-right k s ∧ right k (16*k-s) = 16*k-left k s ∧
    2*((2*k)*(2*k)) + 2*((22*k)*(2*k)) = 2*((24*k)*(2*k)) := by
  unfold left right
  simp only [Int.mul_assoc]
  omega

/-- 初次剔除。b 为高于 4.25 的任意信号阈值（此处没有减去 2）。
取至多到 4.75 的内区间作严格改进见证。B 的期望至少多 s−4，
相应二倍积分下界为 (c−17k)(c−15k)。截断段仍逐点严格更好。
低端以同一段反射。 -/
theorem startDeletion (k b : Int) (p : 0 < k) (out : 17*k < b) :
    let c := min b (19*k)
    17*k < c ∧ c ≤ b ∧ c ≤ 19*k ∧
    0 < (c-17*k)*(c-15*k) ∧
    (∀ s x : Int, 17*k < s → left k s ≤ x → 16*k < x ∧ 16*k-x < 0) ∧
    (∀ s x : Int, s < -k → x ≤ right k s → x < 0) := by
  dsimp
  refine ⟨by omega,by omega,by omega,Int.mul_pos (by omega) (by omega),?_,?_⟩
  · unfold left
    intros
    omega
  · unfold right
    intros
    omega

/-- 在长度为零的信号区间，任何混合改动的积分都为零。正长度区间
上按固定正比重改用较好的策略则保留严格改进。 -/
theorem positiveMix (two : Bool) (k h a b y w : Int)
    (p : 0 < k) (bound : h ≤ 9*k) (old : b ≤ h)
    (new : 8*h ≤ 9*a) (diff : a < b) (ly : -h ≤ y) (hy : y ≤ h) (weight : 0 < w) :
    0 < w*gain two k y a b ∧ w*gain two k y b b = 0 := by
  have gt := ((exAnteDeletion two k h a b p bound old new diff).2 y ly hy).1
  exact ⟨Int.mul_pos weight gt,by rw [(splitGain two k y b b b).2.2.1,Int.mul_zero]⟩

/-- 对第 n 次迭代取公分母 d·9^(n+1)。前一阈值的超额是 9H，
新阈值超额是 8H。同一个候选在这一步首次越界。 -/
theorem firstCrossing (a b : Nat) (positive : 0 < a) (start : a ≤ b) :
    ∃ n : Nat, a*9^n ≤ b*8^n ∧ b*8^(n+1) < a*9^(n+1) := by
  have cut (j : Nat) : b*8^j < a*9^j →
       ∃ n : Nat, a*9^n ≤ b*8^n ∧ b*8^(n+1) < a*9^(n+1) := by
    induction j with
    | zero => simp; omega
    | succ j ih =>
      intro now
      by_cases past : b*8^j < a*9^j
      · exact ih past
      · exact ⟨j,by omega,now⟩
  exact cut (8*b) (NoisySignals.finiteExclusion a b (8*b) positive (Nat.le_refl _))

theorem roundsBounded (b k n : Nat) (bound : b ≤ 9*k) : b*8^n ≤ 9*(k*9^n) := by
  induction n with
  | zero => simpa using bound
  | succ n ih =>
    rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc k]
    have nonneg := Nat.zero_le (k*9^n)
    omega

theorem finiteStrategyDeletion (two : Bool) (a b k : Nat)
    (positive : 0 < a) (start : a ≤ b) (bound : b ≤ 9*k) :
    ∃ n : Nat,
      let K : Int := ↑(k*9^(n+1))
      let H : Int := ↑(b*8^n)
      let T : Int := ↑(a*9^(n+1))
      8*H < T ∧ T ≤ 9*H ∧ 9*H ≤ 9*K ∧
      ∀ y : Int, -(9*H) ≤ y → y ≤ 9*H →
        0 < gain two K y (8*H) T ∧ 0 < gain two K y (-(8*H)) (-T) := by
  obtain ⟨n,prev,now⟩ := firstCrossing a b positive start
  refine ⟨n,?_⟩
  dsimp
  have ok := roundsBounded b k n bound
  rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc] at now
  rw [Nat.pow_succ,← Nat.mul_assoc a,← Nat.mul_assoc k]
  refine ⟨by omega,by omega,by omega,?_⟩
  exact (exAnteDeletion two _ (9*(↑(b*8^n):Int)) _ _ (by omega) (by omega)
    (by omega) (by omega) (by omega)).2

end PhilosophyLean.Weatherson.SignalLaw

namespace PhilosophyLean.Weatherson.Asymmetric

open SignalLaw

/-! §§9.3–9.5，书页 220–232。以下两个变式都由本项目补设。
原表 9.2 只给一个实际状态。表 9.5 的两方都按同一比例比较风险，
表 9.2 的解释者只看是否配合。先检测同一 x 可否复制两个无差异点。 -/

/-- q/r 是另一方配合的概率。表 9.5 的两方都在 4dq=xr 时无差异。
人的无差异点为 (L−9)/(L+1)，解释者为 1/2。 -/
theorem sameCutoff (loss : Int) (coord : 9 < loss) :
    (∃ x d : Int, 0 < d ∧ 4*d*(loss-9) = x*(loss+1) ∧ 4*d = x*2) ↔
      loss = 19 := by
  constructor
  · rintro ⟨x,d,pos,row,col⟩
    rw [show x = 2*d by omega] at row
    simp only [Int.mul_sub,Int.mul_add,Int.mul_one,Int.mul_assoc] at row
    have eq : d*loss = d*19 := by
      rw [Int.mul_comm d 19]
      rw [Int.mul_comm d 9] at row
      omega
    have h := Int.le_of_mul_le_mul_left (show d*loss ≤ d*19 by rw [eq]; exact Int.le_refl _) pos
    have j := Int.le_of_mul_le_mul_left (show d*19 ≤ d*loss by rw [eq]; exact Int.le_refl _) pos
    omega
  · intro h
    subst loss
    exact ⟨2,1,by decide,by decide,by decide⟩

/-- 令 d=4k，k=L+1，实际 X=16(L−9)。把人的退出收益固定为 0。
以 16 倍的十分之一效用计，下注优势与原表一格不差。在其他状态也
保持相同的比例，不把随状态改变的效用倍数移到期望之外。 -/
def take (k x : Int) (a e : Bool) :=
  if a then (if e then 16*k else 0) - x else 0

theorem rowFamily (k x : Int) (a e : Bool) :
    take k x a e = EvidenceGame.row (4*k) x a e - x := by
  cases a <;> cases e <;> simp [take,EvidenceGame.row] <;> omega

theorem realisedTable (loss : Int) (coord : 9 < loss) :
    let k := loss+1
    let x := 16*(loss-9)
    (0 < x ∧ x < 16*k) ∧
    (∀ a e, take k x a e = 16*betReturn loss a e) ∧
    (x < 8*k ↔ loss < 19) ∧ (8*k < x ↔ 19 < loss) := by
  dsimp
  refine ⟨by omega,?_,by omega,by omega⟩
  intro a e
  cases a <;> cases e <;> simp [take,betReturn] <;> omega

/-- 变式一。把表 9.2 的配合奖励 1、0 固定到所有状态。解释者
知道 x，面对行阈值 y，纳入 p 的期望是行选 A 的概率。 -/
theorem matchingCut (k y x : Int) (p : 0 < k) :
    (lengthBelow k (y-x) < 2*k - lengthBelow k (y-x) ↔ y < x) ∧
    (2*k - lengthBelow k (y-x) < lengthBelow k (y-x) ↔ x < y) ∧
    (lengthBelow k (y-x) = 2*k - lengthBelow k (y-x) ↔ x = y) := by
  unfold lengthBelow
  omega

/-- 在 x≥y 的一段上，排除相对纳入的优势为 min(k,x−y)/k。
令 t=x−y，二倍分子积分为 t²−max(0,t−k)²。 -/
def matchArea (k t : Int) := t*t - (max 0 (t-k))*(max 0 (t-k))

theorem matchMargin (k y x : Int) (p : 0 < k) (above : y ≤ x) :
    (2*k - lengthBelow k (y-x)) - lengthBelow k (y-x) = 2*min k (x-y) ∧
    (x-y ≤ k → matchArea k (x-y) = (x-y)*(x-y)) ∧
    (k ≤ x-y → matchArea k (x-y) = 2*((x-y)*k)-k*k) := by
  refine ⟨by unfold lengthBelow; omega,?_,?_⟩
  · intro h
    unfold matchArea
    rw [show max 0 (x-y-k) = 0 by omega,Int.zero_mul,Int.sub_zero]
  · intro h
    unfold matchArea
    rw [show max 0 (x-y-k) = x-y-k by omega]
    simp only [Int.mul_sub,Int.sub_mul,Int.mul_comm k x,Int.mul_comm k y]
    omega

theorem matchIncrease (k u v : Int) (pos : 0 < k) (lo : 0 ≤ u) (diff : u < v) :
    matchArea k u < matchArea k v := by
  have t := Int.mul_pos (Int.sub_pos_of_lt diff) (show 0 < v+u by omega)
  have l := Int.mul_pos (Int.sub_pos_of_lt diff) pos
  simp only [Int.sub_mul,Int.mul_add,Int.mul_comm u v] at t l
  unfold matchArea
  by_cases small : v ≤ k
  · rw [show max 0 (v-k) = 0 by omega,show max 0 (u-k) = 0 by omega]
    omega
  · rw [show max 0 (v-k) = v-k by omega]
    by_cases big : k ≤ u
    · rw [show max 0 (u-k) = u-k by omega]
      simp only [Int.mul_sub,Int.sub_mul,Int.mul_comm k u,Int.mul_comm k v]
      omega
    · have a := Int.mul_pos (show 0 < k-u by omega) (show 0 < k+u by omega)
      have b := Int.mul_pos (show 0 < v-k by omega) pos
      rw [show max 0 (u-k) = 0 by omega]
      simp only [Int.mul_sub,Int.sub_mul,Int.mul_add,Int.zero_mul,Int.mul_comm k u,Int.mul_comm k v]
        at a b ⊢
      omega

/-- 列方先删超过 4 和低于 0 的阈值并非本变式的起点。行方见到
s>4 时，后验均值已大于 4。在行方先缩至 [0,4] 后，列方才可跟进。
即使先借用较宽的 [−1/4,4.25]，也在精确列方的支持集内。
每轮由行方缩界，再由列方照搬，次序与第 231 页不同。 -/
theorem alternating (k h a b : Int) (p : 0 < k) (bound : h ≤ 9*k)
    (old : b ≤ h) (update : 8*h ≤ 9*a) (diff : a < b) :
    (∀ y, -h ≤ y → y ≤ h →
      0 < gain false k y a b ∧ 0 < gain false k y (-a) (-b)) ∧
    (∀ y, -a ≤ y → y ≤ a →
      matchArea k (a-y) < matchArea k (b-y) ∧
      matchArea k (a+y) < matchArea k (b+y)) := by
  refine ⟨(exAnteDeletion false k h a b p bound old update diff).2,?_⟩
  intro y lo hi
  exact ⟨matchIncrease _ _ _ p (by omega) (by omega),
    matchIncrease _ _ _ p (by omega) (by omega)⟩

/-- 对实际 x 与有误差信号各自应用阈值 2。当 x 距 2 超过 1/4，
才可保证配合。这里检验何时每一个容许信号都给出同一严格选择。 -/
theorem robustCoordination (loss : Int) (coord : 9 < loss) :
    let k := loss+1
    let x := 16*(loss-9)
    ((∀ s : Int, x-k ≤ s → s ≤ x+k → 8*k < s) ↔ 153 < 7*loss) ∧
    ((∀ s : Int, x-k ≤ s → s ≤ x+k → s < 8*k) ↔ 9*loss < 151) := by
  dsimp
  constructor
  · constructor
    · intro all
      have h := all (16*(loss-9)-(loss+1)) (Int.le_refl _) (by omega)
      omega
    · intros; omega
  · constructor
    · intro all
      have h := all (16*(loss-9)+(loss+1)) (by omega) (Int.le_refl _)
      omega
    · intros; omega

theorem bookStakes :
    (∀ s : Int, 16*91-101 ≤ s → s ≤ 16*91+101 → 8*101 < s) ∧
    (∀ s : Int, 16*6-16 ≤ s → s ≤ 16*6+16 → s < 8*16) ∧
    (∀ a e, screened 100 a e ↔ a = false ∧ e = false) ∧
    (∀ a e, screened 15 a e ↔ a = true ∧ e = true) :=
  ⟨(robustCoordination 100 (by decide)).1.mpr (by decide),
   (robustCoordination 15 (by decide)).2.mpr (by decide),
   changingTheLoss.1,EvidenceGame.lossFifteen.1⟩

theorem nearBoundary :
    screened 20 false false ∧
    (let k : Int := 21
     let x := 16*11
     8*k < x ∧ x-k < 8*k ∧ 8*k < x+k) ∧
    screened 18 true true ∧
    (let k : Int := 19
     let x := 16*9
     x < 8*k ∧ x-k < 8*k ∧ 8*k < x+k) := by
  unfold screened
  decide

/-! 变式二。第 220 页解释者的目的按“使实际选择在所归证据下理性”
逐状态计算。若行动已严格占优，归不归 p 都能为同一行动辩护。
这会改变启动剔除所需的远端状态。两个变式在表 9.2 的实际状态
完全同表。下面以同一先验、同一信号、同一行方收益比较它们。 -/
def rationalizes (k x : Int) (a e : Bool) : Int :=
  if take k x (!a) e ≤ take k x a e then 1 else 0

theorem localAgreement (k x : Int) (lo : 0 < x) (hi : x < 16*k) (a e : Bool) :
    rationalizes k x a e = interpreter a e := by
  cases a <;> cases e <;> simp [rationalizes,take,interpreter] <;> omega

theorem differentTails (k x : Int) (p : 0 < k) (a : Bool)
    (out : x < 0 ∨ 16*k < x) :
    rationalizes k x a true = rationalizes k x a false ∧
    interpreter a true ≠ interpreter a false := by
  cases a <;> simp [rationalizes,take,interpreter] <;>
    split <;> split <;> omega

/-- 同一信号给出的后验厚度只乘上共同正因子。信号支持集的两个
端点是零密度点，沿用相应单点均值。 -/
def optimalForHuman (k s r : Int) (e : Bool) :=
  let m := left k s + right k s
  let v := if e then 32*k else 0
  (s < r → m ≤ v) ∧ (r ≤ s → v ≤ m)

theorem constantVerdict (k s : Int) (p : 0 < k) :
    optimalForHuman k s (16*k) true ∧ optimalForHuman k s 0 false := by
  simp only [optimalForHuman,left,right,Bool.false_eq_true,if_false,if_true]
  omega

/-- 解释者看到精确 x，面对阈值 r 的人，按两种实际选择的
条件长度给解释者的得分加权。 -/
def expectedScore (k x r : Int) (e : Bool) :=
  let q := lengthBelow k (r-x)
  q*rationalizes k x true e + (2*k-q)*rationalizes k x false e

theorem interiorScore (k x r : Int) (lo : 0 < x) (hi : x < 16*k) :
    expectedScore k x r true = lengthBelow k (r-x) ∧
    expectedScore k x r false = 2*k - lengthBelow k (r-x) := by
  simp [expectedScore,localAgreement k x lo hi,interpreter]

theorem exteriorScore (k x r : Int) (p : 0 < k) (out : x < 0 ∨ 16*k < x) :
    expectedScore k x r true = expectedScore k x r false := by
  simp only [expectedScore,(differentTails k x p true out).1,
    (differentTails k x p false out).1]

theorem endpointScores (k x : Int) (p : 0 < k) (edge : x = 0 ∨ x = 16*k) :
    expectedScore k x (16*k) false ≤ expectedScore k x (16*k) true ∧
    expectedScore k x 0 true ≤ expectedScore k x 0 false := by
  rcases edge with h|h <;> subst x
  · have lo := (uniformCdf k 0 p).2.1 (by omega) (by omega)
    have hi := (uniformCdf k (16*k) p).2.2.1 (by omega)
    simp [expectedScore,rationalizes,take,hi,lo,show ¬ 16*k ≤ 0 by omega,show 0 ≤ 16*k by omega]
    <;> omega
  · have lo := (uniformCdf k (- (16*k)) p).1 (by omega)
    have hi := (uniformCdf k 0 p).2.1 (by omega) (by omega)
    simp [expectedScore,rationalizes,take,hi,lo,show ¬ 16*k ≤ 0 by omega,show 0 ≤ 16*k by omega,
        show ¬ 0 ≤ -(16*k) by omega,show -(16*k) ≤ 0 by omega]
    <;> omega

theorem interpreterReplies (k x : Int) (p : 0 < k) :
    expectedScore k x (16*k) false ≤ expectedScore k x (16*k) true ∧
    expectedScore k x 0 true ≤ expectedScore k x 0 false := by
  by_cases out : x < 0 ∨ 16*k < x
  · rw [exteriorScore k x 0 p out,exteriorScore k x (16*k) p out]
    omega
  by_cases edge : x = 0 ∨ x = 16*k
  · exact endpointScores k x p edge
  have lo : 0 < x := by omega
  have hi : x < 16*k := by omega
  obtain ⟨a,b⟩ := interiorScore k x (16*k) lo hi
  obtain ⟨c,d⟩ := interiorScore k x 0 lo hi
  rw [a,b,c,d]
  exact ⟨Int.le_of_lt ((matchingCut k (16*k) x p).2.1.mpr hi),
    Int.le_of_lt ((matchingCut k 0 x p).1.mpr lo)⟩

/-- 对每个可能信号与每个状态逐点互为最佳回应。因而两对策略
都不能由严格改进的事前偏离删去。两种列方归属在实际状态也相反。 -/
def mutualReplies (k r : Int) (e : Bool) :=
  (∀ s, -5*k ≤ s → s ≤ 21*k → optimalForHuman k s r e) ∧
  (∀ x, -4*k ≤ x → x ≤ 20*k → expectedScore k x r (!e) ≤ expectedScore k x r e)

theorem twoSurvivingPairs (loss : Int) (coord : 9 < loss) :
    let k := loss+1
    let x := 16*(loss-9)
    (∀ a e, rationalizes k x a e = interpreter a e) ∧
    (∀ a e, take k x a e = 16*betReturn loss a e) ∧
    mutualReplies k (16*k) true ∧ mutualReplies k 0 false := by
  have p : 0 < loss+1 := by omega
  obtain ⟨⟨lo,hi⟩,same,_⟩ := realisedTable loss coord
  exact ⟨localAgreement _ _ lo hi,same,
    ⟨fun s _ _ => (constantVerdict _ s p).1,fun t _ _ => (interpreterReplies _ t p).1⟩,
    ⟨fun s _ _ => (constantVerdict _ s p).2,fun t _ _ => (interpreterReplies _ t p).2⟩⟩

end PhilosophyLean.Weatherson.Asymmetric

namespace PhilosophyLean.Weatherson.SignalLaw

/-! 在有理数端点处统一放大公分母。每次剔除都允许不同公分母，
须检验所比较的是同一收益差。 -/
theorem rescaleClip (two : Bool) (k z n : Int) (p : 0 < n) :
    clip two (n*k) (n*z) = n*clip two k z ∧
    tail two (n*k) (n*z) = n*tail two k z := by
  have r : radius two (n*k) = n * radius two k := by
    cases two <;> simp [radius,Int.mul_left_comm (2:Int) n k]
  have up (t : Int) : max 0 (n*t) = n * max 0 t := by
    by_cases h : 0 ≤ t
    · have f := Int.mul_nonneg (Int.le_of_lt p) h
      rw [show max 0 t = t by omega]
      omega
    · have f := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt p) (show t ≤ 0 by omega)
      rw [show max 0 t = 0 by omega,Int.mul_zero]
      omega
  have down (u v : Int) : min (n*u) (n*v) = n * min u v := by
    by_cases h : u ≤ v
    · have f := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt p)
      rw [show min u v = u by omega]
      omega
    · have f := Int.mul_le_mul_of_nonneg_left (show v ≤ u by omega) (Int.le_of_lt p)
      rw [show min u v = v by omega]
      omega
  unfold clip tail
  rw [r,up,down,← Int.mul_sub,up]
  exact ⟨rfl,rfl⟩

theorem rescaleIntegral (two : Bool) (k z n : Int) (p : 0 < n) :
    primitive two (n*k) (n*z) = n*(n*(n*primitive two k z)) := by
  obtain ⟨a,b⟩ := rescaleClip two k z n p
  unfold primitive
  rw [a,b]
  dsimp
  split <;> simp only [Int.mul_sub,Int.mul_add,Int.mul_zero,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]

theorem sameExpectation (two : Bool) (k y a b n : Int) (p : 0 < n) :
    gain two (n*k) (n*y) (n*a) (n*b) = n*(n*(n*gain two k y a b)) := by
  unfold gain
  rw [← Int.mul_sub n y a,← Int.mul_sub n y b,← Int.mul_sub n b y,← Int.mul_sub n a y,
    rescaleIntegral two k _ n p,rescaleIntegral two k _ n p,rescaleIntegral two k _ n p,
    rescaleIntegral two k _ n p]
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]

theorem centreReplies (two : Bool) (k b : Int) (pos : 0 < k)
    (other : b ≠ 0) :
    0 < gain two k 0 0 b := by
  have upper (t : Int) (gt : 0 < t) : 0 < gain two k 0 0 t := by
    have h := exAnteBound two k 0 0 0 t pos (by decide) (by decide) (by decide) (by omega)
    rw [Int.sub_zero] at h
    have u := Int.mul_pos (show 0 < 4*k by omega) (Int.mul_pos gt gt)
    omega
  by_cases gt : 0 < b
  · exact upper b gt
  · have h := (splitGain two k 0 0 (-b) 0).2.2.2
    rw [Int.neg_neg,Int.neg_zero] at h
    rw [h]
    exact upper (-b) (by omega)

end PhilosophyLean.Weatherson.SignalLaw

namespace PhilosophyLean.Weatherson.StoppedCoin

/-- 固定 m 次额外掷币。先遇正面后面随意填有 2^m 种，下次仍为
反面则沿用 m 次的成功计数。对未掷结果的填补方式不改变事件。 -/
def hitCount : Nat → Nat
  | 0 => 0
  | m+1 => 2^m + hitCount m

def stoppedCount (i : Pair) (m : Nat) := if i.1 && i.2 then 0 else hitCount m

theorem finiteCounts (m : Nat) :
    let hits := stoppedCount (true,true) m + stoppedCount (true,false) m +
      stoppedCount (false,true) m + stoppedCount (false,false) m
    hits + 3 = 3*2^m ∧ 4*hitCount m + 4 = 4*2^m := by
  have h : hitCount m + 1 = 2^m := by
    induction m with
    | zero => decide
    | succ m ih =>
      rw [hitCount,Nat.pow_succ]
      omega
  simp only [stoppedCount,Bool.and_true,Bool.and_false,Bool.false_eq_true,if_true,if_false]
  omega

end PhilosophyLean.Weatherson.StoppedCoin

namespace PhilosophyLean.Weatherson.Restaurant

/-! 回读 §§2.3.4、3.7.5，书页 44–45、83，对读 217–219、226。
true 分别记 Blue-True 与纳入 p。取作者用来说明中点的 45 和 50。
争议命题入证据至多使两个行动同分。解释者若只求行动理性，
不能因见到 Red-True 而唯一确定归属。 -/
def value (blue includeP : Bool) : Int :=
  if blue then (if includeP then 50 else 45) else 50

def credit (blue includeP : Bool) : Int :=
  if value (!blue) includeP ≤ value blue includeP then 1 else 0

theorem weakInsteadOfStrict :
    (∀ e, value true e ≤ value false e) ∧ value true false < value false false ∧
    value true true = value false true ∧ ¬ EvidenceGame.stag value credit ∧
    credit false true = 1 ∧ credit false false = 1 := by
  unfold EvidenceGame.stag
  decide

theorem redDoesNotSettle (blue e : Bool) :
    ((∀ i, value i e ≤ value blue e) ∧ (∀ j, credit blue j ≤ credit blue e)) ↔
      blue = false ∨ e = true := by
  cases blue <;> cases e <;> decide

/-- 回用第二章前提。唯一许可红真，且 p 入证据会使按该列最优的
蓝真也获许可，才推出排除。解释者的效用同分不能代替许可前提。 -/
theorem licenseNeeded (permitted : Bool → Prop) (included : Prop)
    (uniqueRed : ∀ i, permitted i → i = false)
    (allow : included → ∀ i, (∀ j, value j true ≤ value i true) → permitted i) :
    ¬ included := by
  intro h
  exact Bool.noConfusion (uniqueRed true (allow h true (by decide)))

end PhilosophyLean.Weatherson.Restaurant

namespace PhilosophyLean.Velleman.Agency.VirtualSelves

/-- II, pp. 11–14. The skilled player acts with the avatar. Beliefs and desires about the
virtual world motivate the very intentions that directly control its movements. Velleman takes
this relation to account for the player's first-person attribution of bodily action. -/
theorem actingWithAvatar :
    ∀ (I A : Type) (ownMotive : I → Prop) (directs : I → A → Prop) (withAvatar bodilyAgency : A →
      Prop), (∀ (a : A), (withAvatar a) → (∃ (i : I), (ownMotive i) ∧ (directs i a))) → (∀ (i : I)
      (a : A), (ownMotive i) → (directs i a) → (bodilyAgency a)) → (∀ (a : A), (withAvatar a) →
      (bodilyAgency a)) := by
  intro I A ownMotive directs withAvatar bodilyAgency skilled account a playing
  obtain ⟨i,motive,control⟩ := skilled a playing
  exact account i a motive control

/-- II, pp. 19–21. The musician in the suit gives Velleman his analogy for the acquisition of
a trait. He transfers it to the player and takes first-person reports of shyness as
confirmation. The inference rests on the analogy. Its conclusion records what he expects to
follow. -/
theorem growingIntoTheSuit :
    ∀ (T : Type) (fits enacted expectAcquisition expectToGuide : T → Prop), (∃ (t : T), (fits t) ∧
      (enacted t)) → (∀ (t : T), (fits t) → (enacted t) → (expectAcquisition t)) → (∀ (t : T),
      (expectAcquisition t) → (expectToGuide t)) → (∃ (t : T), (fits t) ∧ (enacted t) ∧
      (expectAcquisition t) ∧ (expectToGuide t)) := by
  intro T fits enacted expectAcquisition expectToGuide part analogy later
  obtain ⟨t,fit,shown⟩ := part
  have trait := analogy t fit shown
  exact ⟨t,fit,shown,trait,later t trait⟩

/-- II, p. 21. Velleman describes a hybrid of a fictional body and a real mind. This same mind
conceives of the wholly real human being as well. Indexing a self-conception to the creature
conceived makes the difference between the two conceptions explicit. -/
theorem selvesOfOneMind :
    ∀ (M C V : Type) (mind : C → M) (ofCreature : V → C) (holds : M → V → Prop) (x y : C), x ≠ y →
      (mind x) = (mind y) → (∀ (z : C), z = x ∨ z = y → (∃ (v : V), (holds ((mind z)) v) ∧
      (ofCreature v) = z)) → (∃ (m : M) (v w : V), (holds m v) ∧ (holds m w) ∧ (ofCreature v) = x
      ∧ (ofCreature w) = y ∧ v ≠ w) := by
  intro M C V mind ofCreature holds x y distinct same selfView
  obtain ⟨v,hv,vx⟩ := selfView x (Or.inl rfl)
  obtain ⟨w,hw,wy⟩ := selfView y (Or.inr rfl)
  rw [← same] at hw
  exact ⟨mind x,v,w,hv,hw,vx,wy,fun eq => distinct (vx.symm.trans
    ((congrArg ofCreature eq).trans wy))⟩

end PhilosophyLean.Velleman.Agency.VirtualSelves

namespace PhilosophyLean.Weatherson.Games.Belief

/- §8.3，206–209、215。两个状态以 A 的行动区分，B 总是向上。
A 知道自己的行动，B 和 C 不知道 A 的行动。三方从同一组权数
剔除不合自己信息的状态。省略不影响期望比较的归一化分母。 -/
inductive Person where
  | A
  | B
  | C

def prior (a b : Nat) (v : Bool) := if v then a else b

def weight (a b : Nat) (i : Person) (w v : Bool) :=
  match i with
  | .A => if w = v then prior a b v else 0
  | .B | .C => prior a b v

def believes (a b : Nat) (i : Person) (P : Bool → Prop) (w : Bool) :=
  ∀ v, 0 < weight a b i w v → P v

def nested (a b : Nat) (P : Bool → Prop) : List Person → Bool → Prop
  | [] => P
  | i :: more => believes a b i (nested a b P more)

def facts (a b : Nat) (w : Bool) :=
  bestArrow w (weight a b .A w true + weight a b .A w false) 0 ∧
  bestArrow true (weight a b .B w true) (weight a b .B w false) ∧
  (∀ v, weight a b .B w v = weight a b .C w v) ∧
  0 < weight a b .C w false ∧ (∀ i, 0 < weight a b i w w)

theorem everyOrder (a b : Nat) (ha : 0 < a) (hb : 0 < b) (chain : List Person) :
    ∀ w, nested a b (facts a b) chain w := by
  induction chain with
  | nil =>
    intro w
    have h := (sharedForecast (a+b) a (by omega)).2.2.1 w
    rw [Nat.add_sub_cancel_left] at h
    refine ⟨?_,h.2,fun _ => rfl,hb,?_⟩
    · intro other
      cases w <;> cases other <;> exact Nat.le_refl _
    · intro i
      cases i <;> cases w <;> first | exact ha | exact hb
  | cons i _ ih => exact fun _ v _ => ih v

/-- 若同一联合权数还要在交换两位玩家后不变，分歧才被排除。
下面把附加要求放在联合分布本身，不从相同收益表推得。 -/
def joint (a b : Nat) (x y : Bool) := if y then prior a b x else 0

theorem swap (a b : Nat) :
    (∀ x y, joint a b x y = joint a b y x) ↔ b = 0 := by
  constructor
  · exact fun h => h false true
  · rintro rfl x y
    cases x <;> cases y <;> rfl

/-- 若理性本身排除 A 在对 B 确信时的无差异选择，反例不满足新前提。
这个限制比一切正权行动都为最佳回应更强。 -/
theorem strictness (a b : Nat) (ha : 0 < a) (hb : 0 < b) (w : Bool) :
    (∀ chain, nested a b (facts a b) chain w) ∧
    ¬believes a b .C (fun v => v = true) w ∧
    ¬(∀ x y, joint a b x y = joint a b y x) :=
  ⟨fun l => everyOrder a b ha hb l w,fun h => Bool.false_ne_true (h false hb),
   fun h => Nat.ne_of_gt hb ((swap a b).mp h)⟩

end PhilosophyLean.Weatherson.Games.Belief

/-! IV, pp. 69–71. Signals, justified confidence, common knowledge and shared scenarios. -/
namespace PhilosophyLean.Velleman.Confidence

open PhilosophyLean.Velleman.Doables
open PhilosophyLean.Velleman.Sociality
/-- IV, pp. 69–70. The episode includes avoiding prolonged looks, standing too close or
following too closely. The meaning attached to these gestures is supplied by Velleman. The
predicates range over these pedestrians and their conduct. -/
theorem implicitSignalsOnTheStreet :
    ∀ (P G : Type) (uses : P → G → Prop) (signals : G → Prop) (saysSo : P → Prop), (∀ (p : P), ∃
      (g : G), (uses p g) ∧ (signals g)) → (∀ (p : P), ¬saysSo p) → ∀ (p : P), ∃ (g : G), (signals
      g) ∧ (uses p g) ∧ ¬saysSo p := by
  intro P G uses signals saysSo tacit silent p
  obtain ⟨g,gesture,message⟩ := tacit p
  exact ⟨g,message,gesture,silent p⟩

/-- IV, p. 70. The conditional is specific to Velleman’s description of these signals and
intentions. The finite levels are obtained from common knowledge by the earlier equivalence.
Vindication is a premise. -/
theorem vindicatedInTheEvent :
    ∀ (W : Type) (r : Bool → W → W → Prop) (w : W) (intentions grounded vindicated : W → Prop), (∀
      (x : W), (grounded x) → (vindicated x) → (common r x intentions)) → (grounded w) →
      (vindicated w) → (common r w intentions) ∧ ∀ (n : Nat), (depth r intentions n w) := by
  intro W r w intentions grounded vindicated account confidence support
  have knew := account w confidence support
  exact ⟨knew,(all_depths r intentions w).mpr knew⟩

/-- IV, p. 70. The ascription is the one at stake in the encounter. Whether the confidence is
vindicated in the event is a further condition in this paragraph. -/
theorem justifiedConfidenceOnTheStreet :
    ∀ (P I : Type) (otherIntention confident justified certain : P → I → Prop), (∀ (p : P), ∃ (i :
      I), (otherIntention p i)) → (∀ (p : P) (i : I), (otherIntention p i) → (confident p i) ∧
      (justified p i)) → (∀ (p : P) (i : I), (otherIntention p i) → ¬certain p i) → ∀ (p : P), ∃
      (i : I), (otherIntention p i) ∧ (justified p i) ∧ (confident p i) ∧ ¬certain p i := by
  intro P I otherIntention confident justified certain other grounds short p
  obtain ⟨i,assigned⟩ := other p
  have pair := grounds p i assigned
  exact ⟨i,assigned,pair.2,pair.1,short p i assigned⟩

/-- IV, pp. 69–70. The first condition belongs to the example. The second comes from the next
paragraph on the doables one can intend. The proof connects their conclusions using one pair
of participants throughout. -/
theorem sharingTheClassification :
    ∀ (W : Type) (r : Bool → W → W → Prop) (w : W) (intentions shared grounded vindicated : W →
      Prop), (∀ (x : W), (grounded x) → (vindicated x) → (common r x intentions)) → (∀ (x : W),
      (intentions x) → (shared x)) → (grounded w) → (vindicated w) → (∀ (n : Nat), (depth r
      intentions n w)) ∧ ∀ (n : Nat), (depth r shared n w) := by
  intro W r w intentions shared grounded vindicated account require confidence support
  have known := vindicatedInTheEvent W r w intentions grounded vindicated account confidence support
  have kinds := knownDoablesForAJointIntention W r w intentions shared known.1 require
  exact ⟨known.2,(all_depths r shared w).mpr kinds.2.2⟩

/-- IV, pp. 70–71. Velleman suggests asking at the door. The disjunction restricts the proof
to the routes he mentions. Its point is the practical knowledge still needed on the suggested
route. -/
theorem restaurantAndDirections :
    ∀ (P S : Type) (knows : P → S → Prop) (participates asks : P → Prop) (meal directions : S), (∀
      (p : P), (participates p) → (knows p meal) ∨ (asks p)) → (∀ (p : P), (asks p) → (knows p
      directions)) → ∀ (p : P), (participates p) → ¬knows p meal → (asks p) ∧ (knows p directions) := by
  intro P S knows participates asks meal directions routes need p proceeds newHere
  have requested := (routes p proceeds).resolve_left newHere
  exact ⟨requested,need p requested⟩

/-- IV, p. 71. Velleman allows both ways of finding out. The order is the order for the
present course in the scenario as recounted. Dessert comes later and condiments already on the
table are left out. -/
theorem aMenuAndAnOrder :
    ∀ (T : Type) (before : T → T → Prop) (menu told deliberates orders : T → Prop), (∀ (x y z :
      T), (before x y) → (before y z) → (before x z)) → (∀ (t : T), (orders t) → ∃ (u : T),
      (deliberates u) ∧ (before u t)) → (∀ (u : T), (deliberates u) → ∃ (v : T), ((menu v) ∨ (told
      v)) ∧ (before v u)) → ∀ (t : T), (orders t) → ∃ (v : T), ((menu v) ∨ (told v)) ∧ (before v
      t) := by
  intro T before menu told deliberates orders earlier consider inform t order
  obtain ⟨u,think,thenOrder⟩ := consider t order
  obtain ⟨v,choice,thenThink⟩ := inform u think
  exact ⟨v,choice,earlier v u t thenThink thenOrder⟩

/-- IV, p. 71. The predicates have the same episode as their setting. Velleman locates joint
performance at the level of the handoff. The conclusion concerns participation in this
exchange alone. -/
theorem handingOverTheWallet :
    ∀ (P O : Type) (gives takes : P → O → Prop) (handoff : P → P → O → Prop) (wallet : O) (victim
      robber : P), victim ≠ robber → (gives victim wallet) → (takes robber wallet) → (∀ (p q : P),
      (gives p wallet) → (takes q wallet) → (handoff p q wallet)) → ∃ (p q : P), p ≠ q ∧ (gives p
      wallet) ∧ (takes q wallet) ∧ (handoff p q wallet) := by
  intro P O gives takes handoff wallet victim robber different surrendered took together
  exact ⟨victim,robber,different,surrendered,took,together victim robber surrendered took⟩

end PhilosophyLean.Velleman.Confidence

/-! §§8.3、8.5.2，书页 206–209、215，回读 §§3.6–3.7.5，书页 74–75、83。
书页加 9 为 2024 年版 PDF 序号。R a b 表示同一证据容许的一对预测，
分子按 A 向上、B 向上的顺序，共同分母 d 为正。
需另设每对预测都能直接用作双方的最佳回应计算。 -/
namespace PhilosophyLean.Weatherson.Forecasts

open PhilosophyLean.Weatherson.Games

def exchangeableSet (R : Nat → Nat → Prop) := ∀ a b, R a b → R b a

/-- 比较的是关于同一个 A 的两项预测。只要一人给 A 向下零，
另一人也须如此。这个条件本身并没有比较 A 和 B。 -/
def sameNull (d : Nat) (R : Nat → Nat → Prop) :=
  ∀ a b u v, R a b → R u v → a = d → u = d

theorem swapAndNull (d : Nat) (R : Nat → Nat → Prop)
    (fit : ∀ a b, R a b → upDown d a b) (swap : exchangeableSet R) :
    sameNull d R ↔ ∀ a b, R a b → a = d ∧ b = d := by
  constructor
  · intro same a b h
    have rev := swap _ _ h
    rcases ((upDownEquilibria ..).mp (fit _ _ h)).2.2 with e|e
    · exact ⟨e,same a b b a h rev e⟩
    · exact ⟨same b a a b rev h e,e⟩
  · intro all _ _ u v _ h _
    exact (all u v h).1

/-- 固定 ε=(d-a)/d。把两种角色分配都列作可能，或只留一种。
这两个模型都继承旧算出的最优回应。 -/
theorem separateRequirements (d a : Nat) (chance : a < d) :
    (∃ R, (∀ u v, R u v → upDown d u v) ∧ R a d ∧
       exchangeableSet R ∧ ¬ sameNull d R) ∧
    (∃ R, (∀ u v, R u v → upDown d u v) ∧ R a d ∧
       sameNull d R ∧ ¬ exchangeableSet R) := by
  have f := (asymmetricReplies d a chance).1
  have g : upDown d d a := ⟨f.2,f.1⟩
  have ne := Nat.ne_of_lt chance
  constructor
  · refine ⟨fun u v => (u = a ∧ v = d) ∨ (u = d ∧ v = a),?_,Or.inl ⟨rfl,rfl⟩,?_,?_⟩
    · rintro _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact f
      · exact g
    · rintro _ _ (h|h)
      · exact Or.inr h.symm
      · exact Or.inl h.symm
    · intro same
      exact ne (same d a a d (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) rfl)
  · refine ⟨fun u v => u = a ∧ v = d,?_,⟨rfl,rfl⟩,?_,?_⟩
    · rintro _ _ ⟨rfl,rfl⟩
      exact f
    · intro u v w z h k e
      exact k.1.trans (h.1.symm.trans e)
    · intro swap
      exact ne (swap a d ⟨rfl,rfl⟩).2

/-- 同证据者可以在所有事件的零权上相同，却给出不同的数值。
取两个原子世界，权数分别为 (1,2) 和 (2,1)。 -/
def twoMass (a b : Nat) (event : Bool → Bool) :=
  (if event true then a else 0) + (if event false then b else 0)

theorem commonZerosWithoutUniqueness :
    (∀ p, twoMass 1 2 p = 0 ↔ twoMass 2 1 p = 0) ∧
    twoMass 1 2 id ≠ twoMass 2 1 id := by
  refine ⟨fun p => ?_, by decide⟩
  unfold twoMass
  cases p true <;> cases p false <;> decide

/-! 第 209 页 C 所给的 ε 可以是许多处境的权数之和。
每项记录分别给出 C 的权数、A 的行动、A 赋给 B 向上与向下的权数。 -/
structure Report where
  mass : Nat
  move : Bool
  yes : Nat
  no : Nat

def tally (event : Report → Bool) : List Report → Nat
  | [] => 0
  | r :: rest => (if event r then r.mass else 0) + tally event rest

def goesDown (r : Report) := !r.move
def certainUp (r : Report) := decide (r.no = 0)

theorem observerBound (records : List Report)
    (fit : ∀ r, r ∈ records → 0 < r.mass → bestArrow r.move r.yes r.no) :
    tally goesDown records ≤ tally certainUp records := by
  induction records with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    rw [tally,tally]
    apply Nat.add_le_add _ (ih (fun u hu => fit u (List.mem_cons_of_mem _ hu)))
    by_cases h : r.mass = 0
    · simp [h]
    cases e : r.move with
    | true => simp [goesDown,e]
    | false =>
      have best := fit r (by simp) (Nat.pos_of_ne_zero h) true
      rw [e] at best
      change r.yes*1 + r.no*1 ≤ r.yes*1 + r.no*0 at best
      have zero : r.no = 0 := by omega
      simp [goesDown,certainUp,e,zero]

/-- C 与 A 若只在 B 向下是否为零这一点上一致，A 向下的正权
只能迫使 C 给 B 向下零。还不能把两个不同的命题互换。 -/
theorem oneEventOnly (records : List Report) (cDownB : Nat)
    (fit : ∀ r, r ∈ records → 0 < r.mass → bestArrow r.move r.yes r.no)
    (agree : ∀ r, r ∈ records → 0 < r.mass → r.no = 0 → cDownB = 0)
    (chance : 0 < tally goesDown records) : cDownB = 0 := by
  have positive := Nat.lt_of_lt_of_le chance (observerBound records fit)
  clear chance fit
  induction records with
  | nil => exact False.elim (Nat.lt_irrefl 0 positive)
  | cons r rs ih =>
    rw [tally] at positive
    by_cases pos : 0 < tally certainUp rs
    · exact ih (fun u hu => agree u (List.mem_cons_of_mem _ hu)) pos
    by_cases z : r.no = 0
    · simp [certainUp,z] at positive
      exact agree r (by simp) (by omega) z
    · simp [certainUp,z] at positive
      exact False.elim (pos positive)

theorem conditionalBest (x y : Nat) :
    bestArrow true x y ∧ (bestArrow false x y ↔ y = 0) := by
  constructor
  · intro b
    cases b
    · change x*1+y*0 ≤ x*1+y*1
      omega
    · exact Nat.le_refl _
  · constructor
    · intro h
      have l := h true
      change x*1+y*1 ≤ x*1+y*0 at l
      omega
    · rintro rfl b
      cases b <;> exact Nat.le_refl _

/-- Ch. 8, pp. 208–209. We extract an individual case from C's distribution on p. 209. The
extra positivity requirement lets the ratio of A's weights be read as a probability in that
case. -/
theorem witnessForTheObserver :
    ∀ (records : (List Report)), (∀ (r : Report), r ∈ records → 0 < (Report.mass r) → (bestArrow
      ((Report.move r)) ((Report.yes r)) ((Report.no r)))) → (∀ (r : Report), r ∈ records → 0 <
      (Report.mass r) → 0 < (Report.yes r) + (Report.no r)) → 0 < (tally goesDown records) → (∃ (r
      : Report), r ∈ records ∧ 0 < (Report.mass r) ∧ (Report.move r) = false ∧ 0 < (Report.yes r)
      ∧ (Report.no r) = 0) := by
  intro records fit positive chance
  induction records with
  | nil => exact False.elim (Nat.lt_irrefl 0 chance)
  | cons r rs ih =>
    by_cases rest : 0 < tally goesDown rs
    · obtain ⟨s,member,weight,act,yes,no⟩ := ih (fun t h => fit t (List.mem_cons_of_mem _ h)) (fun t h => positive t (List.mem_cons_of_mem _ h)) rest
      exact ⟨s,List.mem_cons_of_mem _ member,weight,act,yes,no⟩
    rw [tally] at chance
    cases act : r.move with
    | true =>
      simp [goesDown,act] at chance
      exact False.elim (rest chance)
    | false =>
      simp [goesDown,act] at chance
      have weight : 0 < r.mass := by omega
      have best := fit r (by simp) weight
      rw [act] at best
      have no := (conditionalBest ..).2.mp best
      have total := positive r (by simp) weight
      exact ⟨r,by simp,weight,act,by omega,no⟩

/-- Ch. 8, pp. 206, 208–209. When B shares the observer's positive credence for A going down,
the table fixes B's best reply. This calculation concerns B's act, leaving C's estimate of how
often B agrees to be specified. -/
theorem agreeingWithAnObserver :
    ∀ (aUp aDown : Nat) (choice : Bool), 0 < aDown → (bestArrow choice aUp aDown) → choice = true
      ∧ ¬bestArrow false aUp aDown := by
  intro aUp aDown choice positive best
  have impossible : ¬bestArrow false aUp aDown := fun h => (Nat.ne_of_gt positive) ((conditionalBest ..).2.mp h)
  refine ⟨?_,impossible⟩
  cases choice with
  | true => rfl
  | false => exact False.elim (impossible best)

/-- Ch. 8, pp. 208–209. Weatherson says C would have to be certain that B's credences about A
differ from C's. He also finds it implausible to allot zero to agreement under the same
evidence. We spell out the consequence conditional on both steps. -/
theorem probabilityOfAgreement :
    ∀ (forecastDown agreement total : Nat), 0 < total → forecastDown ≤ total → agreement ≤ total →
      (0 < forecastDown → agreement = 0) → 0 < agreement → forecastDown = 0 ∧ total - forecastDown
      = total ∧ 0 < agreement := by
  intro forecastDown agreement total _pos _bound _size excludes possible
  have zero : forecastDown = 0 := by
    by_cases h : 0 < forecastDown
    · exact False.elim ((Nat.ne_of_gt possible) (excludes h))
    · omega
  exact ⟨zero,by omega,possible⟩

/-! 条件问题的两个位置。false 是另一次已预设对方出向上的推理，
true 才是眼下所问的比较。是否保留零权列在比较之前决定。 -/
def otherUp (b : Bool) := b = true

def comparison (live : Bool → Prop) : Dispositions Bool Bool Prop where
  columns q := if q then live else otherUp
  invokesDominance _ := True
  interested q := q = true
  plain q := WeaklyBeats arrow (if q then live else otherUp) true false
  supposing p q := WeaklyBeats arrow (fun b => (if q then live else otherUp) b ∧ p b) true false

theorem decidingColumn (live : Bool → Prop) :
    Given (comparison live) otherUp ∧
    (BeliefConditions (comparison live) otherUp ↔ ¬ live false) := by
  have witness : Given (comparison live) otherUp :=
    ⟨false,trivial,⟨true,rfl⟩,fun _ h => h⟩
  refine ⟨witness,⟨?_,?_⟩⟩
  · intro test h
    have wins := (gameDomain live).1.mpr h
    have after := Eq.mp (test.2 true rfl) wins
    have e := (gameDomain (fun b => live b ∧ otherUp b)).1.mp after
    exact Bool.noConfusion e.2
  · intro absent
    refine ⟨witness,?_⟩
    intro q hq
    change q = true at hq
    subst q
    apply propext
    constructor
    · intro h
      exact False.elim (absent ((gameDomain live).1.mp h))
    · intro h
      exact (gameDomain live).1.mpr
        ((gameDomain (fun b => live b ∧ otherUp b)).1.mp h).1

theorem sameForecastDifferentQuestions (d : Nat) :
    upDown d d d ∧ weighted arrow false d 0 = weighted arrow true d 0 ∧
    BeliefConditions (comparison otherUp) otherUp ∧
    ¬ BeliefConditions (comparison (fun _ => True)) otherUp := by
  exact ⟨(symmetryStep ..).mpr rfl,rfl,
    (decidingColumn _).2.mpr (fun e => Bool.noConfusion e),
    fun h => (decidingColumn _).2.mp h trivial⟩

end PhilosophyLean.Weatherson.Forecasts
