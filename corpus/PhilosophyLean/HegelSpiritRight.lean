/-!
# 黑格尔《精神现象学》《法哲学原理》

《精神现象学》用 GW 9 印刷页，《法哲学原理》用题名页署 1821 年的初印本节号。
《法哲学原理》以正文和作者附释为据。第 57、135、140、166、241、270 节的引文、
节号与版本参看 notes/Hegel-editions.md。第 245 节的算式另列收入、产量和消费的假设。
RevisitHegel.lean 补写了各自怎样通过对方回到自身、意识经受否定而存续以及就业改变消费的条件。
-/

namespace PhilosophyLean.Spirit

variable {X Y Z A : Type}

/-! 项目辅助引理。Expresses 表示存在一个谓词，能由给出的值判定原命题。
下文借此说明只记无序的一对会丢掉哪一方向的行动。 -/

def Expresses (showing : X → Y) (content : X → Prop) : Prop :=
  ∃ read : Y → Prop, ∀ x, read (showing x) ↔ content x

theorem expresses_iff {s : X → Y} {p : X → Prop} :
    Expresses s p ↔ ∀ x y, s x = s y → p x → p y := by
  constructor
  · rintro ⟨read, h⟩ x y eq hx
    apply (h y).mp
    rw [← eq]
    exact (h x).mpr hx
  · intro h
    refine ⟨fun y => ∃ x, s x = y ∧ p x, fun x => ⟨?_, fun hx => ⟨x, rfl, hx⟩⟩⟩
    rintro ⟨z, same, hz⟩
    exact h z x same hz

theorem lost_distinction {s : X → Y} {p : X → Prop} {a b : X}
    (same : s a = s b) (yes : p a) (no : ¬ p b) : ¬ Expresses s p :=
  fun e => no (expresses_iff.mp e a b same yes)

/-- Preface, ¶¶1–3, GW 9, 9–11. Hegel distinguishes the initial announcement of a purpose or
result from the exposition of the matter. The premise follows the phrase about the result
together with its becoming in paragraph 3. The relation between the becoming and this result
is part of what has to be shown. -/
theorem theResultTogetherWithItsBecoming :
    ∀ (P R G : Type) (states : P → R → Prop) (presents : P → G → Prop) (becomes : G → R → Prop)
      (whole : P → R → Prop), (∀ (p : P) (r : R), (whole p r) ↔ (states p r) ∧ (∃ (g : G),
      (becomes g r) ∧ (presents p g))) → (∀ (p : P) (r : R), (states p r) → (∀ (g : G), (becomes g
      r) → ¬presents p g) → ¬whole p r) ∧ (∀ (p : P) (r : R) (g : G), (states p r) → (becomes g r)
      → (presents p g) → (whole p r)) := by
  intro P R G states presents becomes whole sense
  constructor
  · intro p r _ omitted complete
    obtain ⟨g,toward,shown⟩ := ((sense p r).mp complete).2
    exact omitted g toward shown
  · intro p r g result toward shown
    exact (sense p r).mpr ⟨result,g,toward,shown⟩

/-! 项目辅助引理。Develops 是给定关系的自反传递闭包。
ImpliedByPurpose 沿用模型中的名称，指属于每个包含起点又对该关系封闭的集合。
两条引理给出可达性与封闭条件之间的关系。 -/

inductive Develops (n : X → X → Prop) (a : X) : X → Prop where
  | start : Develops n a a
  | advance {b c} : Develops n a b → n b c → Develops n a c

def ClosedUnder (n : X → X → Prop) (whole : X → Prop) :=
  ∀ b c, whole b → n b c → whole c

def ImpliedByPurpose (n : X → X → Prop) (a b : X) :=
  ∀ whole : X → Prop, whole a → ClosedUnder n whole → whole b

theorem execution_and_purpose {n : X → X → Prop} {a b : X} :
    Develops n a b ↔ ImpliedByPurpose n a b := by
  constructor
  · intro path whole first closed
    induction path with
    | start => exact first
    | advance _ step ih => exact closed _ _ ih step
  · intro h
    exact h (Develops n a) .start (fun _ _ prev step => .advance prev step)

theorem follow_path {n : X → X → Prop} {a b c : X}
    (ab : Develops n a b) (bc : Develops n b c) : Develops n a c :=
  execution_and_purpose.mp bc (Develops n a) ab
    (fun _ _ prev step => .advance prev step)

theorem reflection_iff {n : X → X → Prop} {a b : X} (ab : Develops n a b) :
    (∀ c, Develops n a c ↔ Develops n b c) ↔ Develops n b a := by
  constructor
  · intro same
    exact (same a).mp .start
  · intro back c
    exact ⟨fun ac => follow_path back ac, fun bc => follow_path ab bc⟩

/-! 序言，第 17–23 段。活的实体、返回自身的反思和实行了的目的。 -/

/-- Preface, ¶¶17–18, GW 9, 18. In paragraph 18 Hegel calls simple negativity both the
division of what is simple and the negation of indifferent diversity and its opposition. What
is mediated with itself is the subject's own becoming other. The same distinction occurs at
both steps. -/
theorem livingSubstanceAsSubject :
    ∀ (S D : Type) (actualSubject selfPositing simpleNegativity : S → Prop) (differentiates
      overcomesIndifference overcomesOpposition reflectedIn : S → D → Prop), (∀ (s : S),
      (actualSubject s) → (selfPositing s) ∧ (simpleNegativity s)) → (∀ (s : S), (simpleNegativity
      s) → (∃ (d : D), (differentiates s d) ∧ (overcomesIndifference s d) ∧ (overcomesOpposition s
      d))) → (∀ (s : S) (d : D), (selfPositing s) → (differentiates s d) → (overcomesIndifference
      s d) → (overcomesOpposition s d) → (reflectedIn s d)) → (∀ (s : S), (actualSubject s) → (∃
      (d : D), (differentiates s d) ∧ (overcomesIndifference s d) ∧ (overcomesOpposition s d) ∧
      (reflectedIn s d))) := by
  intro S D actualSubject selfPositing simpleNegativity differentiates overcomesIndifference overcomesOpposition reflectedIn subject negativity reflection s active
  obtain ⟨posit,negative⟩ := subject s active
  obtain ⟨d,divides,overcomes,opposition⟩ := negativity s negative
  exact ⟨d,divides,overcomes,opposition,reflection s d posit divides overcomes opposition⟩

/-- Preface, ¶19, GW 9, 18–19. Hegel first speaks of the divine life described as love playing
with itself when the labour of the negative is missing. He then takes up the more general
inference that equality of form and essence would make it possible to dispense with the work
of developing the form. -/
theorem formBelongsToTheEssence :
    ∀ (E F : Type) (presentation essenceAlone : E → Prop) (belongs developed omitted : E → F →
      Prop), (∀ (e : E), (essenceAlone e) → (∃ (f : F), (belongs e f) ∧ (omitted e f))) → (∀ (e :
      E) (f : F), (presentation e) → (belongs e f) → (developed e f)) → (∀ (e : E) (f : F),
      (omitted e f) → ¬developed e f) → (∀ (e : E), (essenceAlone e) → (∃ (f : F), (belongs e f) ∧
      ¬developed e f) ∧ ¬presentation e) := by
  intro E F presentation essenceAlone belongs developed omitted abstraction reality leavesOut e stops
  obtain ⟨f,essential,left⟩ := abstraction e stops
  have lacking := leavesOut e f left
  exact ⟨⟨f,essential,lacking⟩,fun complete => lacking (reality e f complete essential)⟩

/-- Preface, ¶¶18, 21, GW 9, 18–20. Hegel specifies the true as a self-restoring equality, a
reflection into self in otherness. Paragraph 21 explains how this reflection makes the true a
result and how it has the form of simplicity. The distinction remains internal to what is
reconciled. -/
theorem equalityRestoredInOtherness :
    ∀ (S D : Type) (actualSubject selfPositing simpleNegativity : S → Prop) (differentiates
      overcomesIndifference overcomesOpposition reflectedIn restoredEquality : S → D → Prop)
      (merelyOriginal : S → Prop), (∀ (s : S), (actualSubject s) → (selfPositing s) ∧
      (simpleNegativity s)) → (∀ (s : S), (simpleNegativity s) → (∃ (d : D), (differentiates s d)
      ∧ (overcomesIndifference s d) ∧ (overcomesOpposition s d))) → (∀ (s : S) (d : D),
      (selfPositing s) → (differentiates s d) → (overcomesIndifference s d) → (overcomesOpposition
      s d) → (reflectedIn s d)) → (∀ (s : S) (d : D), (reflectedIn s d) → (restoredEquality s d))
      → (∀ (s : S) (d : D), (merelyOriginal s) → ¬differentiates s d) → (∀ (s : S), (actualSubject
      s) → (∃ (d : D), (differentiates s d) ∧ (reflectedIn s d) ∧ (restoredEquality s d)) ∧
      ¬merelyOriginal s) := by
  intro S D actualSubject selfPositing simpleNegativity differentiates overcomesIndifference overcomesOpposition reflectedIn restoredEquality merelyOriginal subject negativity reflection restored initial s active
  obtain ⟨d,divides,_,_,reflected⟩ := livingSubstanceAsSubject S D actualSubject selfPositing simpleNegativity differentiates overcomesIndifference overcomesOpposition reflectedIn subject negativity reflection s active
  exact ⟨⟨d,divides,reflected,restored s d reflected⟩,fun h => initial s d h divides⟩

/-- Preface, ¶21, GW 9, 19–20. Hegel objects to excluding reflection from the true. He gives a
reason for the second claim about reflection, namely that the becoming is itself simple. The
last premise states how simplicity matters to the contrast in form. -/
theorem reflectionMakesTheTrueAResult :
    ∀ (T B : Type) (reflected result simpleResult : T → Prop) (becoming simpleBecoming
      opposedInForm : T → B → Prop), (∀ (t : T), (reflected t) → (result t) ∧ (∃ (b : B),
      (becoming t b) ∧ (simpleBecoming t b))) → (∀ (t : T), (result t) → (simpleResult t)) → (∀ (t
      : T) (b : B), (simpleResult t) → (simpleBecoming t b) → ¬opposedInForm t b) → (∀ (t : T),
      (reflected t) → (result t) ∧ (∃ (b : B), (becoming t b) ∧ ¬opposedInForm t b)) := by
  intro T B reflected result simpleResult becoming simpleBecoming opposedInForm reflects appears alike t inward
  obtain ⟨made,b,arises,simple⟩ := reflects t inward
  exact ⟨made,b,arises,alike t b (appears t made) simple⟩

/-- Preface, ¶22, GW 9, 20. The 1807 text calls purpose das Ruhende, welches selbst bewegend,
oder Subject ist. The first pair describes purpose as beginning. The subsequent terms refer to
that purpose as executed. The reference of self here is the unrest of the executed purpose. -/
theorem purposeItselfMoves :
    ∀ (E : Type) (purpose atRest moves subject executed unfoldedBecoming self : E → Prop), (∀ (e :
      E), (purpose e) → (atRest e) ∧ (moves e)) → (∀ (e : E), (atRest e) → (moves e) → (subject
      e)) → (∀ (e : E), (purpose e) → (executed e) → (unfoldedBecoming e)) → (∀ (e : E),
      (unfoldedBecoming e) → (self e)) → (∀ (e : E), (purpose e) → (subject e) ∧ ((executed e) →
      (unfoldedBecoming e) ∧ (self e))) := by
  intro E purpose atRest moves subject executed unfoldedBecoming self beginning asSubject realization unrest e endSet
  obtain ⟨still,active⟩ := beginning e endSet
  refine ⟨asSubject e still active,?_⟩
  intro complete
  have becoming := realization e endSet complete
  exact ⟨becoming,unrest e becoming⟩

/-- Preface, ¶21, GW 9, 19–20. Hegel uses the embryo to explain the relation of what is
implicit to the result. Actuality in this example concerns reason that has formed itself and
is free in self-consciousness. The premise about the embryo belongs to the comparison. -/
theorem theEmbryoAndEducatedReason :
    ∀ (F : Type) (humanInItself humanForItself formedReason madeItself actual : F → Prop) (embryo
      : F), (humanInItself embryo) → ¬formedReason embryo → (∀ (f : F), (humanForItself f) →
      (formedReason f)) → (∀ (f : F), (formedReason f) → (madeItself f) → (humanForItself f)) → (∀
      (f : F), (actual f) ↔ (humanForItself f)) → ((humanInItself embryo) ∧ ¬humanForItself embryo
      ∧ ¬actual embryo) ∧ (∀ (f : F), (formedReason f) → (madeItself f) → (humanForItself f) ∧
      (actual f)) := by
  intro F humanInItself humanForItself formedReason madeItself actual embryo implicit early requiresFormation achieves sense
  have later : ¬humanForItself embryo := fun h => early (requiresFormation embryo h)
  refine ⟨⟨implicit,later,fun h => later ((sense embryo).mp h)⟩,?_⟩
  intro f formed made
  have known := achieves f formed made
  exact ⟨known,(sense f).mpr known⟩

/-- Preface, ¶¶18, 22, GW 9, 18, 20. In paragraph 18 the circle presupposes its end as its
purpose and has this as its beginning. Paragraph 22 identifies the result with the beginning
because the beginning is purpose. The shared variable is the end that is executed, not a state
to which a sequence of events returns. -/
theorem theBeginningAsTheEnd :
    ∀ (C E : Type) (beginsWith presupposes realizes resultsIn : C → E → Prop) (actual : C → Prop),
      (∀ (c : C), (actual c) → (∃ (e : E), (presupposes c e) ∧ (realizes c e))) → (∀ (c : C) (e :
      E), (presupposes c e) → (beginsWith c e)) → (∀ (c : C) (e : E), (realizes c e) → (resultsIn
      c e)) → (∀ (c : C), (actual c) → (∃ (e : E), (beginsWith c e) ∧ (realizes c e) ∧ (resultsIn
      c e))) ∧ (∀ (c : C), (∀ (e : E), (beginsWith c e) → ¬realizes c e) → ¬actual c) := by
  intro C E beginsWith presupposes realizes resultsIn actual execution start finish
  have realized : ∀ c, actual c → ∃ e, beginsWith c e ∧ realizes c e ∧ resultsIn c e := by
    intro c complete
    obtain ⟨e,endSet,done⟩ := execution c complete
    exact ⟨e,start c e endSet,done,finish c e done⟩
  refine ⟨realized,?_⟩
  intro c unfulfilled complete
  obtain ⟨e,begun,made,_⟩ := realized c complete
  exact unfulfilled e begun made

/-- Preface, ¶23, GW 9, 20–21. In God is the eternal the word God indicates that a subject is
intended. Hegel distinguishes this anticipation from the movement of reflection by which the
content could exhibit itself as subject. The last premise concerns the very predicates
attached in such a sentence. -/
theorem theFixedSubjectOfAPredication :
    ∀ (S P : Type) (bareName fixedPoint presentedAsSubject : S → Prop) (attachedByKnower
      givesMeaning external ownMovement : S → P → Prop), (∀ (s : S) (p : P), (bareName s) →
      (attachedByKnower s p) → (givesMeaning s p)) → (∀ (s : S) (p : P), (fixedPoint s) →
      (attachedByKnower s p) → (external s p)) → (∀ (s : S) (p : P), (external s p) → ¬ownMovement
      s p) → (∀ (s : S), (presentedAsSubject s) → (∃ (p : P), (attachedByKnower s p) ∧
      (ownMovement s p))) → (∀ (s : S) (p : P), (bareName s) → (fixedPoint s) → (attachedByKnower
      s p) → (givesMeaning s p) ∧ (external s p) ∧ ¬presentedAsSubject s) := by
  intro S P bareName fixedPoint presentedAsSubject attachedByKnower givesMeaning external ownMovement fills fixed outside demands s p empty still added
  refine ⟨fills s p empty added,fixed s p still added,?_⟩
  intro shown
  obtain ⟨q,attached,moves⟩ := demands s shown
  exact outside s q (fixed s q still attached) moves

/-! 导论，第 81–86 段。意识的知、它的尺度以及它自己的比较。 -/

/-- Introduction, ¶¶81–85, GW 9, 58–60. The initial difficulty is that science has not yet
vindicated itself as a measure. The relation to an object and the distinction of this object
from the relation already fall within the consciousness under examination. Hegel then locates
the act of comparison there too. -/
theorem consciousnessSuppliesTheMeasure :
    ∀ (C K O : Type) (knows awareOfKnowing : C → K → Prop) (declaresInItself measure : C → O →
      Prop) (knowingOf : K → O → Prop) (compares : C → K → O → Prop), (∀ (c : C) (k : K), (knows c
      k) → (awareOfKnowing c k) ∧ (∃ (o : O), (knowingOf k o) ∧ (declaresInItself c o))) → (∀ (c :
      C) (o : O), (declaresInItself c o) → (measure c o)) → (∀ (c : C) (k : K) (o : O),
      (awareOfKnowing c k) → (knowingOf k o) → (declaresInItself c o) → (compares c k o)) → (∀ (c
      : C) (k : K), (knows c k) → (∃ (o : O), (knowingOf k o) ∧ (measure c o) ∧ (compares c k o))) := by
  intro C K O knows awareOfKnowing declaresInItself measure knowingOf compares distinction criterion comparison c k aware
  obtain ⟨own,o,ofObject,taken⟩ := distinction c k aware
  exact ⟨o,ofObject,criterion c o taken,comparison c k o own ofObject taken⟩

/-- Introduction, ¶¶85–86, GW 9, 59–60. Hegel says that at first it looks as though only
knowing had to be altered. The dependence of the object as held by consciousness on this
particular knowing is his reason for the further change. All predicates of alteration refer to
what is so for that consciousness. -/
theorem theMeasureChangesInTheExamination :
    ∀ (K O : Type) (fails essentiallyOf takenAsMeasure objectChanges onlyForConsciousness
      measureChanges : K → O → Prop) (knowledgeChanges : K → Prop), (∀ (k : K) (o : O), (fails k
      o) → (knowledgeChanges k)) → (∀ (k : K) (o : O), (essentiallyOf k o) → (knowledgeChanges k)
      → (objectChanges k o)) → (∀ (k : K) (o : O), (objectChanges k o) → (onlyForConsciousness k
      o)) → (∀ (k : K) (o : O), (takenAsMeasure k o) → (onlyForConsciousness k o) →
      (measureChanges k o)) → (∀ (k : K) (o : O), (essentiallyOf k o) → (takenAsMeasure k o) →
      (fails k o) → (knowledgeChanges k) ∧ (objectChanges k o) ∧ (onlyForConsciousness k o) ∧
      (measureChanges k o)) := by
  intro K O fails essentiallyOf takenAsMeasure objectChanges onlyForConsciousness measureChanges knowledgeChanges correction dependence limits alters k o belongs standard mismatch
  have revised := correction k o mismatch
  have newObject := dependence k o belongs revised
  have formerly := limits k o newObject
  exact ⟨revised,newObject,formerly,alters k o standard formerly⟩

/-! 第一章。关于「现在是夜」的书写、保存和正午重读，另见 Hegel.lean。 -/

/-- I, ¶¶90–94, GW 9, 63–64. Hegel distinguishes the account we give upon reflection from the
distinction as it first occurs in sense-certainty itself. Its first position makes knowing
dependent on the being of the object, which is supposed to remain even when unknown. -/
theorem theTwoThisesOfSenseCertainty :
    ∀ (I O : Type) (actualCertainty certainThroughObject objectGivenThroughI immediatelyEssential
      knowingDepends : I → O → Prop), (∀ (i : I) (o : O), (actualCertainty i o) →
      (certainThroughObject i o) ∧ (objectGivenThroughI i o)) → (∀ (i : I) (o : O),
      (actualCertainty i o) → (immediatelyEssential i o)) → (∀ (i : I) (o : O),
      (immediatelyEssential i o) → (certainThroughObject i o) → (knowingDepends i o)) → (∀ (i : I)
      (o : O), (actualCertainty i o) → (objectGivenThroughI i o) ∧ (immediatelyEssential i o) ∧
      (knowingDepends i o)) := by
  intro I O actualCertainty certainThroughObject objectGivenThroughI immediatelyEssential knowingDepends reflection position dependence i o certain
  obtain ⟨byObject,byI⟩ := reflection i o certain
  have primary := position i o certain
  exact ⟨byI,primary,dependence i o primary byObject⟩

/-- I, ¶¶98–100, GW 9, 65–66. The here is the second form of the this. Hegel gives it the same
account as the now, calling what persists through the disappearance of a determination
mediated simplicity. What vanishes is the determination of this here as tree. -/
theorem theHereOfTreeAndHouse :
    ∀ (H D : Type) (beforeTurn afterTurn vanishes : H → D → Prop) (persists mediated universal : H
      → Prop) (h : H) (tree house : D), (beforeTurn h tree) → ¬afterTurn h tree → (afterTurn h
      house) → (persists h) → (∀ (x : H) (d : D), (beforeTurn x d) → ¬afterTurn x d → (vanishes x
      d)) → (∀ (x : H) (d : D), (persists x) → (vanishes x d) → (mediated x)) → (∀ (x : H),
      (mediated x) → (beforeTurn x tree) → (afterTurn x house) → (universal x)) → tree ≠ house ∧
      (vanishes h tree) ∧ (mediated h) ∧ (universal h) := by
  intro H D beforeTurn afterTurn vanishes persists mediated universal h tree house first gone second here change throughOther sense
  have different : tree ≠ house := fun eq => gone (eq.symm ▸ second)
  have passed := change h tree first gone
  have through := throughOther h tree here passed
  exact ⟨different,passed,through,sense h through first second⟩

/-- II, ¶¶114–115, GW 9, 72–73. The also is the medium of coexisting properties. In the one,
negation is exclusion, and the opposition of each determinate property is to a property
removed from its own also. Both determinations enter the account of a single thing. -/
theorem theAlsoAndTheExcludingOne :
    ∀ (P : Type) (belongs : P → Prop) (opposed : P → P → Prop) (p q r : P), (∀ (a b : P), (belongs
      a) → (opposed a b) → ¬belongs b) → (belongs p) → (belongs q) → (opposed p r) → ¬opposed p q
      ∧ ¬belongs r := by
  intro P belongs opposed p q r excludes present alongside contrary
  exact ⟨fun h => excludes p q present h alongside,excludes p r present contrary⟩

/-- III, ¶¶148–149, GW 9, 90–91. In the play of forces the differences of form and content
coincide. Paragraph 148 explicitly grounds the difference between particular forces in these
two. Hegel calls what persists amid their exchange the universal difference and describes its
expression as law in the inner. -/
theorem theUniversalDifferenceAsLaw :
    ∀ (D : Type) (form content forces : D) (reducesTo : D → D → Prop) (universalDifference
      abidingImage law : D → Prop), (∃ (d : D), (reducesTo form d) ∧ (reducesTo content d)) → (∀
      (d : D), (reducesTo form d) → (reducesTo content d) → (reducesTo forces d)) → (∀ (d : D),
      (reducesTo form d) → (reducesTo content d) → (reducesTo forces d) → (universalDifference d))
      → (∀ (d : D), (universalDifference d) → (abidingImage d)) → (∀ (d : D), (universalDifference
      d) → (abidingImage d) → (law d)) → (∃ (d : D), (reducesTo form d) ∧ (reducesTo content d) ∧
      (reducesTo forces d) ∧ (abidingImage d) ∧ (law d)) := by
  intro D form content forces reducesTo universalDifference abidingImage law exchange restsOn common still expressed
  obtain ⟨d,a,b⟩ := exchange
  have c := restsOn d a b
  have one := common d a b c
  have image := still d one
  exact ⟨d,a,b,c,image,expressed d one image⟩

/-! Recoverability.lean 所用的辅助引理。flip 交换有序对的分量。 -/

def flip (q : A × A) := (q.2, q.1)

theorem survives_exchange (r : A → A → Prop) (q : A × A) :
    (r q.1 q.2 ∧ r q.2 q.1) ↔
    (r (flip q).1 (flip q).2 ∧ r (flip q).2 (flip q).1) := and_comm

/-- 双向关系的定义，供下文的换序引理使用。 -/
def Mutual (r : A → A → Prop) (a b : A) := r a b ∧ r b a

/-- IV A, ¶¶182–184, GW 9, 110. Paragraph 182 says that each does what it does only insofar as
the other does the same. Each also sees the other doing it. We take the content of the deed to
be shared, keeping the two acts and the two perspectives distinct. -/
theorem actingAndSeeing :
    ∀ (A D : Type) (acts : A → D → Prop) (sees : A → A → D → Prop) (a b : A) (d : D), ((acts a d)
      → (acts b d)) → ((acts b d) → (acts a d)) → ((acts a d) → (sees a b d)) → ((acts b d) →
      (sees b a d)) → (acts a d) ∨ (acts b d) → (acts a d) ∧ (acts b d) ∧ (sees a b d) ∧ (sees b a
      d) := by
  intro A D acts sees a b d fromA fromB seenByA seenByB occurs
  have pair : acts a d ∧ acts b d := occurs.elim (fun h => ⟨h, fromA h⟩) (fun h => ⟨fromB h, h⟩)
  exact ⟨pair.1, pair.2, seenByA pair.1, seenByB pair.2⟩

/-- Recoverability.lean 中所用的换序引理。 -/
theorem mutual_exchange (r : A → A → Prop) (a b : A) :
    Mutual r a b ↔ Mutual r b a := survives_exchange r (a,b)

/-- IV A, ¶191, GW 9, 113. In both moments the servant posits himself as inessential and does
to himself what the lord does to him. Hegel identifies the further moment required for
recognition proper by specifying what the lord would do to himself and what the servant would
do to the lord. -/
theorem acknowledgementInService :
    ∀ (A : Type) (setsAside : A → A → Prop) (lord servant : A) (works bound acknowledged full :
      Prop), works → bound → (works → bound → (setsAside servant servant)) → ((setsAside servant
      servant) → acknowledged) → (setsAside lord servant) → ¬((setsAside lord lord) ∧ (setsAside
      servant lord)) → (full → ((setsAside lord servant) → (setsAside lord lord)) ∧ ((setsAside
      servant servant) → (setsAside servant lord))) → acknowledged ∧ (setsAside servant servant) ∧
      ¬full := by
  intro A setsAside lord servant works bound acknowledged full work dependence inessential forLord lordActs missing required
  have selfAct := inessential work dependence
  refine ⟨forLord selfAct, selfAct, ?_⟩
  intro complete
  exact missing ⟨(required complete).1 lordActs, (required complete).2 selfAct⟩

/-- IV A, ¶188, GW 9, 112. Hegel first specifies what becomes certain through death and then
for whom it fails to become certain. He describes the interruption of the reciprocal return
through consciousness. We read this return as a condition for the certainty in question to be
achieved by the participants themselves. -/
theorem certaintyInTheTrial :
    ∀ (P : Type) (fought receivesBack certainFor : P → Prop) (death riskEvident : Prop), death →
      (death → riskEvident) → (∀ (x : P), (fought x) → death → ¬receivesBack x) → (∀ (x : P),
      (fought x) → (certainFor x) → (receivesBack x)) → riskEvident ∧ (∀ (x : P), (fought x) →
      ¬certainFor x) := by
  intro P fought receivesBack certainFor death riskEvident died evident interrupted requiresReturn
  exact ⟨evident died, fun x fighter certain => interrupted x fighter died (requiresReturn x fighter certain)⟩

-- ¶¶195–196。活动赋予对象的形式，在活动过去后仍能显现。
-- 只跟踪该形式及其被劳动者认作自己所为的条件。
theorem labour_preserves_form (gives : A → X → Prop) (remains : X → Prop)
    (own : A → X → Prop) (a : A) (x : X) (made : gives a x)
    (lasts : ∀ y, gives a y → remains y)
    (finds : ∀ y, gives a y → remains y → own a y) :
    ∃ y, gives a y ∧ remains y ∧ own a y :=
  ⟨x, made, lasts x made, finds x made (lasts x made)⟩

-- ¶199。「在王座上如在锁链中」。以思维为自由的活动在两种处境中都发生。
theorem stoic_freedom (thinking dependent : A → Prop) (a b : A)
    (inChains : dependent a) (onThrone : ¬ dependent b)
    (thoughtA : thinking a) (thoughtB : thinking b) :
    (∃ x, thinking x ∧ dependent x) ∧ (∃ x, thinking x ∧ ¬ dependent x) ∧
    ¬ (∀ x, thinking x → ¬ dependent x) :=
  ⟨⟨a,thoughtA,inChains⟩,⟨b,thoughtB,onThrone⟩,fun free => free a thoughtA inChains⟩

/-- IV B, ¶205, GW 9, 121. Hegel shifts from speaking, seeing and hearing to ethical powers.
To reconstruct his verdict of contradiction, the premise about agreement concerns the very
determination that governs the act and the attitude the same subject takes towards it. -/
theorem whatMovesTheSceptic :
    ∀ (A D E : Type) (denies : A → D → Prop) (acts : A → E → Prop) (moves : D → E → Prop)
      (inAccord : A → Prop) (a : A), (∃ (e : E) (d : D), (acts a e) ∧ (moves d e) ∧ (denies a d))
      → (∀ (x : A) (e : E) (d : D), (inAccord x) → (acts x e) → (moves d e) → ¬denies x d) →
      ¬inAccord a := by
  intro A D E denies acts moves inAccord a instanceOfAction agreement fits
  obtain ⟨e,d,done,ground,verdict⟩ := instanceOfAction
  exact agreement a e d fits done ground verdict

/-- V A a, ¶¶249–250, GW 9, 142–143. The observer does not demand an experiment on every
stone. Analogy is offered as a justification that would yield only probability. Hegel locates
the observer's actual acceptance of the law in its appearance together with its character as
concept. -/
theorem validityOfTheLawOfFalling :
    ∀ (O : Type) (stone tried : O → Prop) (accepted appears concept probabilityAlone : Prop),
      accepted → (∃ (x : O), (stone x) ∧ ¬tried x) → (accepted → appears ∧ concept) →
      (probabilityAlone → ¬concept) → appears ∧ concept ∧ ¬probabilityAlone ∧ ¬(accepted → (∀ (x :
      O), (stone x) → (tried x))) := by
  intro O stone tried accepted appears concept probabilityAlone assent untested law merely
  obtain ⟨x,h,missing⟩ := untested
  obtain ⟨shown,universal⟩ := law assent
  exact ⟨shown,universal,fun only => merely only universal,fun all => missing (all assent x h)⟩

/-- V A c, ¶322, GW 9, 178–179. After citing Lichtenberg on physiognomy, Hegel identifies the
deed as the actuality of individuality. A completed deed is determinately murder, theft,
beneficence or a courageous deed. Such determination brings the indefinite possibilities of
what was merely meant to an end. -/
theorem actualityInTheDeed :
    ∀ (A D K : Type) (done actualIn : A → D → Prop) (isKind : D → K → Prop) (sayable ineffable : D
      → Prop) (a : A), (∃ (d : D), (done a d)) → (∀ (d : D), (done a d) → (actualIn a d) ∧ (∃ (k :
      K), (isKind d k))) → (∀ (d : D) (k : K), (isKind d k) → (sayable d)) → (∀ (d : D), (sayable
      d) → ¬ineffable d) → (∃ (d : D) (k : K), (done a d) ∧ (actualIn a d) ∧ (isKind d k) ∧
      (sayable d) ∧ ¬ineffable d) := by
  intro A D K done actualIn isKind sayable ineffable a exampleOf actuality speaks limit
  obtain ⟨d,act⟩ := exampleOf
  obtain ⟨real,k,h⟩ := actuality d act
  have expressed := speaks d k h
  exact ⟨d,k,act,real,h,expressed,limit d expressed⟩

/-- V B b, ¶¶373–374, GW 9, 204–205. Hegel specifies the content raised to the rank of law.
Each heart must recognize itself in what is law. It is by this very demand that the other
hearts oppose what they experience as the realization of another's law. -/
theorem oppositionOfTheOtherHearts :
    ∀ (A L : Type) (enacts findsOwn resists : A → L → Prop) (universal : L → Prop) (a b : A) (l :
      L), a ≠ b → (enacts a l) → (∀ (x : A), (enacts a l) → (findsOwn x l) → x = a) → ((universal
      l) → (∀ (x : A), (findsOwn x l))) → (∀ (x : A), ¬findsOwn x l → (resists x l)) → ¬findsOwn b
      l ∧ (resists b l) ∧ ¬universal l := by
  intro A L enacts findsOwn resists universal a b l distinct act only requirement reaction
  have alien : ¬ findsOwn b l := fun h => distinct (only b act h).symm
  exact ⟨alien,reaction b alien,fun all => alien (requirement all b)⟩

-- V B，211–213。若普遍善只有通过个体活动才现实，以去除一切个体活动为手段
-- 会连目标的现实性一起取消。
theorem virtue_and_world {active : A → Prop} {good : Prop}
    (mediated : good → ∃ i, active i) (sacrifice : ∀ i, ¬ active i) :
    ¬ good := by
  intro realised
  obtain ⟨i,h⟩ := mediated realised
  exact sacrifice i h

/-- V C b, ¶424, GW 9, 229–230. Hegel first applies the command to the act of proclaiming it.
Common reason replies that it meant the condition all along. That very reply lets Hegel say
that it spoke otherwise than it meant. He then considers the corrected wording. -/
theorem truthfulnessOfTheCommand :
    ∀ (U C : Type) (utters : U → C → Prop) (intends : U → C → Prop) (speaksTruly conforms : U →
      Prop) (u : U) (unqualified qualified : C), unqualified ≠ qualified → (utters u unqualified)
      → (intends u qualified) → (∀ (x : U) (c d : C), (speaksTruly x) → (utters x c) → (intends x
      d) → c = d) → (∀ (x : U), (conforms x) → (speaksTruly x)) → ¬speaksTruly u ∧ ¬conforms u := by
  intro U C utters intends speaksTruly conforms u unqualified qualified different spoken meant truth duty
  have failure : ¬ speaksTruly u := fun h => different (truth u unqualified qualified h spoken meant)
  exact ⟨failure,fun h => failure (duty u h)⟩

-- V C，233–234。以存在一个满足规则的占有分配解释“孤立地无矛盾”。
-- 每一物用 Option 表示唯一所有人或者无主，选定一物即可区分两个制度。
def Private (title : X → Option A) := ∀ x, ∃ a, title x = some a
def Ownerless (title : X → Option A) := ∀ x, title x = none

theorem law_test_underdetermines (person : A) (thing : X) :
    (∃ title : X → Option A, Private title) ∧
    (∃ title : X → Option A, Ownerless title) ∧
    ¬ ∃ title : X → Option A, Private title ∧ Ownerless title := by
  refine ⟨⟨fun _ => some person, fun _ => ⟨person,rfl⟩⟩,
    ⟨fun _ => none, fun _ => rfl⟩, ?_⟩
  rintro ⟨title,owns,noneHeld⟩
  obtain ⟨a,ha⟩ := owns thing
  have eq := ha.symm.trans (noneHeld thing)
  cases eq

/-- VI A b, ¶¶468–469, GW 9, 253–255. Hegel describes the deed that carries out one law
against the other. What makes the fulfilment of one call forth the other as an injured power
demanding vengeance is their connection in the ethical essence. The opposition is specified
for this deed. -/
theorem theOtherLawRousedByTheDeed :
    ∀ (D L : Type) (united : L → L → Prop) (executesAgainst : D → L → L → Prop) (fulfils injures
      rouses : D → L → Prop) (d : D) (l m : L), (united l m) → (executesAgainst d l m) → (∀ (x :
      D) (a b : L), (executesAgainst x a b) → (fulfils x a) ∧ (injures x b)) → (∀ (x : D) (a b :
      L), (united a b) → (fulfils x a) → (injures x b) → (rouses x b)) → (fulfils d l) ∧ (injures
      d m) ∧ (rouses d m) := by
  intro D L united executesAgainst fulfils injures rouses d l m bond act effect returnOf
  obtain ⟨done,hurt⟩ := effect d l m act
  exact ⟨done,hurt,returnOf d l m bond done hurt⟩

/-- VI A c, ¶¶477–480, GW 9, 260–262. Paragraph 477 describes the universal standing of
persons. In paragraph 480 Hegel distinguishes the universal form impressed upon possession
from what each person happens to possess. The premise that the latter falls within the power
of contingency and arbitrary choice is specific to his account of this legal condition. -/
theorem possessionInTheWorldOfPersons :
    ∀ (A O : Type) (member person : A → Prop) (possesses givenContent receivesForm property
      determinedByForm contingent : A → O → Prop), (∀ (a : A), (member a) → (person a)) → (∀ (a :
      A) (x : O), (person a) → (possesses a x) → (givenContent a x) ∧ (receivesForm a x)) → (∀ (a
      : A) (x : O), (possesses a x) → (receivesForm a x) → (property a x)) → (∀ (a : A) (x : O),
      (givenContent a x) → ¬determinedByForm a x) → (∀ (a : A) (x : O), (possesses a x) →
      ¬determinedByForm a x → (contingent a x)) → (∀ (a : A), (member a) → (person a) ∧ (∀ (x :
      O), (possesses a x) → (property a x) ∧ ¬determinedByForm a x ∧ (contingent a x))) := by
  intro A O member person possesses givenContent receivesForm property determinedByForm contingent all persons title empty chance a here
  have standing := all a here
  refine ⟨standing,?_⟩
  intro x has
  obtain ⟨contents,form⟩ := persons a x standing has
  have openContent := empty a x contents
  exact ⟨title a x has form,openContent,chance a x has openContent⟩

/-- VI B II a, ¶¶552–553, GW 9, 299–300. Hegel allows that the devotee too knows the object is
also wood or stone. He places this also outside adoration. This restriction on the relevance
of the material character within worship is a separate premise from the devotee's knowledge of
it. -/
theorem theMaterialOutsideWorship :
    ∀ (O : Type) (material knowsMaterial outsideWorship adorersView ascribedView : O → Prop) (o :
      O), (material o) → (∀ (x : O), (material x) → (knowsMaterial x) ∧ (outsideWorship x)) → (∀
      (x : O), (material x) → (ascribedView x)) → (∀ (x : O), (adorersView x) → ¬outsideWorship x)
      → (knowsMaterial o) ∧ (ascribedView o) ∧ ¬adorersView o ∧ ¬(∀ (x : O), (ascribedView x) →
      (adorersView x)) := by
  intro O material knowsMaterial outsideWorship adorersView ascribedView o matter also attributes worship
  obtain ⟨knows,outside⟩ := also o matter
  have attributed := attributes o matter
  have denied : ¬adorersView o := fun h => worship o h outside
  exact ⟨knows,attributed,denied,fun all => denied (all o attributed)⟩

/-- VI B III, ¶¶584–589, GW 9, 317–319. In paragraph 584 universal will is the will of all the
individuals as such. Paragraph 589 argues that for the universal to act it must concentrate
itself in an individual. Others still have a part, but a restricted one. -/
theorem theUniversalWillInAParticularDeed :
    ∀ (A D : Type) (member : A → Prop) (positive whole : D → Prop) (heads restricted actsEntirely
      : A → D → Prop), (∀ (d : D), (positive d) → (∃ (a : A), (member a) ∧ (heads a d))) → (∀ (a :
      A), (member a) → (∃ (b : A), (member b) ∧ b ≠ a)) → (∀ (a b : A) (d : D), (heads a d) →
      (member b) → b ≠ a → (restricted b d)) → (∀ (b : A) (d : D), (restricted b d) →
      ¬actsEntirely b d) → (∀ (d : D) (a : A), (whole d) → (member a) → (actsEntirely a d)) → (∀
      (d : D), (positive d) → (∃ (b : A), (member b) ∧ (restricted b d)) ∧ ¬whole d) := by
  intro A D member positive whole heads restricted actsEntirely head plurality limit partialAct demand d deed
  obtain ⟨a,one,leads⟩ := head d deed
  obtain ⟨b,other,different⟩ := plurality a one
  have part := limit a b d leads other different
  exact ⟨⟨b,other,part⟩,fun all => partialAct b d part (demand d b all other)⟩

/-- VI C a, ¶603, GW 9, 326–328. The nature at issue is the acting self's own sensibility. The
same consciousness that is to bring it into harmony with duty exists as moral consciousness in
the opposition of the two. Hegel describes completion as a task pushed to infinity. -/
theorem harmonyAndMoralConsciousness :
    ∀ (A : Type) (moralConsciousness opposition harmony required completed : A → Prop), (∀ (a :
      A), (moralConsciousness a) → (opposition a) ∧ (required a)) → (∀ (a : A), (harmony a) →
      ¬opposition a) → (∀ (a : A), (completed a) → (harmony a)) → (∀ (a : A), (moralConsciousness
      a) → (required a) ∧ ¬completed a) ∧ (∀ (a : A), (completed a) → ¬moralConsciousness a) := by
  intro A moralConsciousness opposition harmony required completed moral unity finish
  have excludes : ∀ a, completed a → ¬ moralConsciousness a :=
    fun a h m => unity a (finish a h) (moral a m).1
  exact ⟨fun a m => ⟨(moral a m).2,fun h => excludes a h m⟩,excludes⟩

/-- VI C c, ¶¶669–671, GW 9, 360–362. Hegel describes a return into self on each side. In
paragraph 670 he qualifies the thought of recognizing the other as good by saying more
precisely that the judge releases the determining distinction. The distinct movements of agent
and judge enter the same word of reconciliation. -/
theorem theWordOfReconciliation :
    ∀ (A : Type) (confesses givesUpDeed pardons givesUpJudgment recognizes : A → A → Prop), (∀ (a
      b : A), (confesses a b) → (givesUpDeed a b)) → (∀ (b a : A), (pardons b a) →
      (givesUpJudgment b a)) → (∀ (a b : A), (givesUpDeed a b) → (givesUpJudgment b a) →
      (recognizes a b) ∧ (recognizes b a)) → (∀ (a b : A), (confesses a b) → (pardons b a) →
      (givesUpDeed a b) ∧ (givesUpJudgment b a) ∧ (recognizes a b) ∧ (recognizes b a)) := by
  intro A confesses givesUpDeed pardons givesUpJudgment recognizes confession forgiveness reconciliation a b avow pardon
  have deed := confession a b avow
  have judgment := forgiveness b a pardon
  exact ⟨deed,judgment,reconciliation a b deed judgment⟩

/-- VII, ¶¶678–679, GW 9, 364–366. Hegel distinguishes spirit in its actual world and spirit
conscious of itself as spirit. He says that for us they are one. Their equality for spirit
itself requires that its object enjoy a free actuality in which spirit remains conscious of
itself. -/
theorem actualityAsTheGarmentOfRepresentation :
    ∀ (F : Type) (represents garmentOnly freeActuality expressesSpirit complete : F → Prop), (∃ (f
      : F), (represents f) ∧ (garmentOnly f)) → (∀ (f : F), (garmentOnly f) → ¬freeActuality f) →
      (∀ (f : F), (expressesSpirit f) → (freeActuality f)) → (∀ (f : F), (complete f) →
      (expressesSpirit f)) → (∃ (f : F), (represents f) ∧ ¬freeActuality f ∧ ¬expressesSpirit f ∧
      ¬complete f) := by
  intro F represents garmentOnly freeActuality expressesSpirit complete initial clothing expression perfection
  obtain ⟨f,rep,image⟩ := initial
  have lacks := clothing f image
  have fallsShort : ¬ expressesSpirit f := fun h => lacks (expression f h)
  exact ⟨f,rep,lacks,fallsShort,fun h => fallsShort (perfection f h)⟩

/-- VII A c, ¶¶695–697, GW 9, 374–375. The work bears the figure of self-consciousness. Hegel
says that the sound generated by light shows only an outer self. In paragraph 697 he specifies
that the soul of this human-shaped statue does not yet come from within. -/
theorem theSoundOfTheStatue :
    ∀ (W : Type) (humanShape needsSun sounds externalSound speaks innerVoice : W → Prop), (∃ (w :
      W), (humanShape w) ∧ (needsSun w) ∧ (sounds w)) → (∀ (w : W), (needsSun w) → (sounds w) →
      (externalSound w)) → (∀ (w : W), (externalSound w) → ¬innerVoice w) → (∀ (w : W), (speaks w)
      → (innerVoice w)) → (∃ (w : W), (humanShape w) ∧ (sounds w) ∧ (externalSound w) ∧ ¬speaks w) := by
  intro W humanShape needsSun sounds externalSound speaks innerVoice statue light outside language
  obtain ⟨w,human,sun,tone⟩ := statue
  have external := light w sun tone
  exact ⟨w,human,tone,external,fun h => outside w external (language w h)⟩

/-- VII B c, ¶¶742–743, GW 9, 397. In paragraph 742 the distinction of actual self-
consciousness from substance and fate is traced both in the audience and in those who take
part in the action. The actor and mask come apart before that very audience. Paragraph 743
calls for the heroes' self-consciousness to emerge from its mask. -/
theorem theTragicHeroOnStage :
    ∀ (S A R : Type) (stillDivided : Prop) (spectator fears pities : S → Prop) (watches : S → R →
      Prop) (plays joinedOutwardly : A → R → Prop) (seesActor : S → A → Prop) (seesMask : S → R →
      Prop), stillDivided → (∃ (s : S) (a : A) (r : R), (spectator s) ∧ (watches s r) ∧ (plays a
      r)) → (∀ (s : S), stillDivided → (spectator s) → (fears s) ∨ (pities s)) → (∀ (a : A) (r :
      R), stillDivided → (plays a r) → (joinedOutwardly a r)) → (∀ (s : S) (a : A) (r : R),
      (watches s r) → (joinedOutwardly a r) → (seesActor s a) ∧ (seesMask s r)) → (∃ (s : S) (a :
      A) (r : R), ((fears s) ∨ (pities s)) ∧ (plays a r) ∧ (joinedOutwardly a r) ∧ (seesActor s a)
      ∧ (seesMask s r)) := by
  intro S A R stillDivided spectator fears pities watches plays joinedOutwardly seesActor seesMask separation play audience acting divides
  obtain ⟨s,a,r,present,looks,role⟩ := play
  have outward := acting a r separation role
  exact ⟨s,a,r,audience s separation present,role,outward,divides s a r looks outward⟩

/-- VII B c, ¶¶744–747, GW 9, 397–400. The actor can play with the mask and come forward again
in ordinary actuality. In paragraph 747 Hegel describes the singular self as the power through
which the gods disappear and which maintains itself in that very disappearance. -/
theorem theSelfPlaysWithTheMask :
    ∀ (A M : Type) (assumes laysAside outlives mocks : A → M → Prop) (claimsIndependence
      losesIndependence : M → Prop) (a : A), (∃ (m : M), (assumes a m) ∧ (claimsIndependence m) ∧
      (laysAside a m)) → (∀ (m : M), (assumes a m) → (claimsIndependence m) → (mocks a m)) → (∀ (m
      : M), (mocks a m) → (laysAside a m) → (losesIndependence m) ∧ (outlives a m)) → (∃ (m : M),
      (assumes a m) ∧ (mocks a m) ∧ (losesIndependence m) ∧ (outlives a m)) := by
  intro A M assumes laysAside outlives mocks claimsIndependence losesIndependence a play irony result
  obtain ⟨m,wears,claim,drops⟩ := play
  have mockery := irony m wears claim
  exact ⟨m,wears,mockery,result m mockery drops⟩

/-- VII C, ¶¶784–785, GW 9, 418–419. Hegel describes how the natural meaning of the death of
this individual is transformed in the spiritual self-consciousness of the community. He then
stresses that the abstraction of the divine essence also dies. The premise of apprehending
this event in spirit governs the inference. -/
theorem theDeathOfTheMediator :
    ∀ (E C : Type) (death endsSeparateSelf endsAbstractEssence : E → Prop) (grasps universalSelf
      actualityOfSpirit : C → E → Prop) (c : C) (e : E), (death e) → (grasps c e) → (∀ (x : E),
      (death x) → (grasps c x) → (endsSeparateSelf x) ∧ (endsAbstractEssence x)) → (∀ (x : E),
      (grasps c x) → (endsSeparateSelf x) → (universalSelf c x)) → (∀ (x : E), (universalSelf c x)
      → (endsAbstractEssence x) → (actualityOfSpirit c x)) → (endsSeparateSelf e) ∧
      (endsAbstractEssence e) ∧ (universalSelf c e) ∧ (actualityOfSpirit c e) := by
  intro E C death endsSeparateSelf endsAbstractEssence grasps universalSelf actualityOfSpirit c e died understood twoSides universal actual
  obtain ⟨individual,abstraction⟩ := twoSides e died understood
  have shared := universal e understood individual
  exact ⟨individual,abstraction,shared,actual e shared abstraction⟩

/-- VIII, ¶¶794–798, GW 9, 425–428. Paragraph 796 returns to confession and to the
relinquishing of a hardened universality. The inference carries forward the mutual recognition
of paragraph 670. The further identification of this activity with the content of religion
belongs to paragraph 797 and enters as a separate premise. Paragraph 798 names the resulting
form of knowing. -/
theorem theContentInTheFormOfTheSelf :
    ∀ (A C : Type) (confesses givesUpDeed pardons givesUpJudgment recognizes : A → A → Prop)
      (religiousContent representedAsOther formOfSelf conceptuallyKnown : C → Prop) (ownActivity :
      A → A → C → Prop) (a b : A), (∀ (x y : A), (confesses x y) → (givesUpDeed x y)) → (∀ (y x :
      A), (pardons y x) → (givesUpJudgment y x)) → (∀ (x y : A), (givesUpDeed x y) →
      (givesUpJudgment y x) → (recognizes x y) ∧ (recognizes y x)) → (confesses a b) → (pardons b
      a) → (∃ (c : C), (religiousContent c) ∧ (representedAsOther c)) → (∀ (c : C),
      (religiousContent c) → (representedAsOther c) → (recognizes a b) → (recognizes b a) →
      (ownActivity a b c)) → (∀ (c : C), (ownActivity a b c) → (formOfSelf c)) → (∀ (c : C),
      (religiousContent c) → (formOfSelf c) → (conceptuallyKnown c)) → (∃ (c : C),
      (religiousContent c) ∧ (representedAsOther c) ∧ (ownActivity a b c) ∧ (formOfSelf c) ∧
      (conceptuallyKnown c)) := by
  intro A C confesses givesUpDeed pardons givesUpJudgment recognizes religiousContent representedAsOther formOfSelf conceptuallyKnown ownActivity a b release forgive together avow pardon represented identity shape concept
  have accord := theWordOfReconciliation A confesses givesUpDeed pardons givesUpJudgment recognizes release forgive together a b avow pardon
  obtain ⟨c,content,other⟩ := represented
  have own := identity c content other accord.2.2.1 accord.2.2.2
  have form := shape c own
  exact ⟨c,content,other,own,form,concept c content form⟩

/-- VIII, ¶808, GW 9, 433. The opening movement of paragraph 808 is a going into self. Spirit
leaves its existence, which is preserved in the night of its self-consciousness. What is
preserved is this vanished existence, now sublated. -/
theorem theVanishedExistencePreserved :
    ∀ (S F : Type) (knowsSubstance returns : S → Prop) (inhabits leaves entrusts preserved : S → F
      → Prop), (∀ (s : S), (knowsSubstance s) → (returns s)) → (∀ (s : S) (f : F), (returns s) →
      (inhabits s f) → (leaves s f) ∧ (entrusts s f)) → (∀ (s : S) (f : F), (entrusts s f) →
      (preserved s f)) → (∀ (s : S) (f : F), (knowsSubstance s) → (inhabits s f) → (leaves s f) ∧
      (preserved s f)) := by
  intro S F knowsSubstance returns inhabits leaves entrusts preserved knowing movement memory s f attained inForm
  obtain ⟨left,committed⟩ := movement s f (knowing s attained) inForm
  exact ⟨left,memory s f committed⟩

/-- VIII, ¶808, GW 9, 433–434. The two clauses at the close of paragraph 808 qualify one and
the same preservation of the spirits. Both range over the spirits whose world and formation
pass into the new beginning. The identification of their union with comprehended history and
thus with recollection is taken from Hegel's closing sentence. -/
theorem historyAndTheScienceOfAppearingKnowledge :
    ∀ (S R : Type) (spirit : S → Prop) (preserves contingentExistence conceptualOrganization : R →
      S → Prop) (history science comprehendedHistory recollection : R → Prop), (∀ (r : R), (∀ (s :
      S), (spirit s) → (preserves r s) ∧ (contingentExistence r s)) → (history r)) → (∀ (r : R),
      (∀ (s : S), (spirit s) → (preserves r s) ∧ (conceptualOrganization r s)) → (science r)) → (∀
      (r : R), (history r) → (science r) → (comprehendedHistory r)) → (∀ (r : R),
      (comprehendedHistory r) → (recollection r)) → (∀ (r : R), (∀ (s : S), (spirit s) →
      (preserves r s) ∧ (contingentExistence r s) ∧ (conceptualOrganization r s)) → (history r) ∧
      (science r) ∧ (comprehendedHistory r) ∧ (recollection r)) := by
  intro S R spirit preserves contingentExistence conceptualOrganization history science comprehendedHistory recollection freeSide organizedSide joint memory r keeps
  have historical := freeSide r (fun s h => ⟨(keeps s h).1,(keeps s h).2.1⟩)
  have scientific := organizedSide r (fun s h => ⟨(keeps s h).1,(keeps s h).2.2⟩)
  have concept := joint r historical scientific
  exact ⟨historical,scientific,concept,memory r concept⟩

end PhilosophyLean.Spirit

namespace PhilosophyLean.RightDevelopment

variable {A X : Type}

/-- Preface, XXIII–XXIV. Hegel speaks of the same world grasped in its substance and built up
in thought. The final lines add that painting grey in grey cannot rejuvenate a form of life.
The latter claim is required in addition to the temporal order. -/
theorem thoughtOfTheMatureWorld :
    ∀ (W T : Type) (completed comprehended rejuvenatedByThought : W → T → Prop) (earlier : T → T →
      Prop) (world : W) (t : T), (comprehended world t) → (∀ (x : W) (v : T), (comprehended x v) →
      (∃ (u : T), (earlier u v) ∧ (completed x u))) → (∀ (x : W) (u v : T), (earlier u v) →
      (completed x u) → (comprehended x v) → ¬rejuvenatedByThought x v) → (∃ (u : T), (earlier u
      t) ∧ (completed world u)) ∧ ¬rejuvenatedByThought world t := by
  intro W T completed comprehended rejuvenatedByThought earlier world t thought maturity grey
  obtain ⟨u,before,done⟩ := maturity world t thought
  exact ⟨⟨u,before,done⟩,grey world u t before done thought⟩

/-- §§1–2 and §1 remark, first printing, pp. 3–4. The last sentence of the remark to §1 calls
the shape the concept gives itself essential to cognition of the concept itself. Section 2
goes on to say where the deduction of the concept of right belongs. -/
theorem shapeOfTheRealizedConcept :
    ∀ (F K : Type) (asConcept : F) (takesShape : F → Prop) (takesAccount : K → F → Prop)
      (knowsConcept : K → Prop), (∃ (f : F), (takesShape f) ∧ f ≠ asConcept) → (∀ (k : K) (f : F),
      (knowsConcept k) → (takesShape f) → (takesAccount k f)) → ∀ (k : K), (knowsConcept k) → (∃
      (f : F), (takesShape f) ∧ (takesAccount k f) ∧ f ≠ asConcept) ∧ ¬(∀ (f : F), (takesAccount k
      f) → f = asConcept) := by
  intro F K asConcept takesShape takesAccount knowsConcept shape need k knows
  obtain ⟨f,realized,other⟩ := shape
  have seen := need k f knows realized
  exact ⟨⟨f,realized,seen,other⟩,fun only => other (only f seen)⟩

/-- §5 and remark, first printing, pp. 16–17. The remark to §5 expressly includes a
determination I have posited myself. The universal capacity for abstraction is one moment.
Holding to this alone as freedom is the move examined in the rest of the remark. -/
theorem abstractingFromAPositedEnd :
    ∀ (C : Type) (found posited canAbstract : C → Prop), (∀ (x : C), (found x) ∨ (posited x) →
      (canAbstract x)) → (∃ (x : C), (posited x)) → (∀ (x : C), (found x) → (canAbstract x)) ∧ (∃
      (x : C), (posited x) ∧ (canAbstract x)) := by
  intro C found posited canAbstract capacity made
  obtain ⟨x,hx⟩ := made
  exact ⟨fun c h => capacity c (.inl h),x,hx,capacity x (.inr hx)⟩

/-- §6 remark, first printing, pp. 17–18. Hegel does not add a new object of desire to the
list that has been set aside. Being abstract and one-sided is itself the determination of the
first moment when it is held apart. -/
theorem abstractionTakenByItself :
    ∀ (M D : Type) (abstractsAlone oneSided finiteMoment : M → Prop) (determination : M → D →
      Prop) (beingAbstract : D) (m : M), (abstractsAlone m) → (∀ (x : M), (abstractsAlone x) →
      (oneSided x)) → (∀ (x : M), (oneSided x) → (abstractsAlone x) → (determination x
      beingAbstract)) → (∀ (x : M), (oneSided x) → (finiteMoment x)) → (finiteMoment m) ∧ (∃ (d :
      D), (determination m d)) ∧ ¬(∀ (d : D), ¬determination m d) := by
  intro M D abstractsAlone oneSided finiteMoment determination beingAbstract m alone side characterize limit
  have h := side m alone
  have d := characterize m h alone
  exact ⟨limit m h,⟨beingAbstract,d⟩,fun none => none beingAbstract d⟩

/-- §§6–7, first printing, pp. 17–19. In §7 the particular determination is known as mine and
as a possibility. The existential witness keeps the positing, this knowledge and the absence
of bondage together in respect of the very same determination. -/
theorem stayingWithOneselfInThisDetermination :
    ∀ (A C : Type) (posits knowsAsOwn tied canAbstract : A → C → Prop) (selfDetermines : A → Prop)
      (a : A), (selfDetermines a) → (∀ (i : A), (selfDetermines i) → (∃ (c : C), (posits i c))) →
      (∀ (i : A) (c : C), (selfDetermines i) → (posits i c) → (knowsAsOwn i c) ∧ (canAbstract i
      c)) → (∀ (i : A) (c : C), (canAbstract i c) → ¬tied i c) → (∃ (c : C), (posits a c) ∧
      (knowsAsOwn a c) ∧ ¬tied a c) := by
  intro A C posits knowsAsOwn tied canAbstract selfDetermines a self given returns unbound
  obtain ⟨c,chosen⟩ := given a self
  obtain ⟨mine,can⟩ := returns a c self chosen
  exact ⟨c,chosen,mine,unbound a c can⟩

/-- §7 remark, first printing, pp. 19–20. The end of the remark puts the grammatical subject
of the sentence about willing in question. Hegel characterizes the will itself as activity
mediating itself and returning into itself. The predicates refer to moments of one activity. -/
theorem willAsMediatingActivity :
    ∀ (W C : Type) (will : W → Prop) (posits sublates returnsThrough : W → C → Prop), (∀ (w : W),
      (will w) → (∃ (c : C), (posits w c) ∧ (sublates w c))) → (∀ (w : W) (c : C), (will w) →
      (posits w c) → (sublates w c) → (returnsThrough w c)) → ∀ (w : W), (will w) → ¬(∀ (c : C),
      (posits w c) → ¬returnsThrough w c) := by
  intro W C will posits sublates returnsThrough activity returns w hw no
  obtain ⟨c,h,k⟩ := activity w hw
  exact no c h (returns w c hw h k)

/-- §15 remark, first printing, pp. 25–26. In the remark Hegel calls reflection the abstract
certainty of the will's freedom and gives a reason for withholding the further determination.
Freedom has not yet become its own content and end. Section 21 returns to this condition. -/
theorem abstractCertaintyOfFreedom :
    ∀ (W : Type) (arbitraryChoice certainOfFreedom freedomAsEnd freedomInTruth : W → Prop) (w :
      W), (arbitraryChoice w) → (∀ (u : W), (arbitraryChoice u) → (certainOfFreedom u) ∧
      ¬freedomAsEnd u) → (∀ (u : W), (freedomInTruth u) → (freedomAsEnd u)) → (certainOfFreedom w)
      ∧ ¬freedomInTruth w ∧ ¬(∀ (u : W), (certainOfFreedom u) → (freedomInTruth u)) := by
  intro W arbitraryChoice certainOfFreedom freedomAsEnd freedomInTruth w arbitrary reflect need
  obtain ⟨certain,absent⟩ := reflect w arbitrary
  have lack : ¬ freedomInTruth w := fun h => absent (need w h)
  exact ⟨certain,lack,fun enough => lack (enough w certain)⟩

/-- §§50–51, first printing, p. 55. Section 50 explains why priority in time adds little once
someone already owns the thing. Section 51 calls absence of an owner a negative condition of
taking possession. -/
theorem priorOwnershipExcludesATaking :
    ∀ (A X : Type) (owner openToFirstTaking : A → X → Prop) (ownerless : X → Prop), (∀ (i : A) (x
      : X), (openToFirstTaking i x) → (ownerless x)) → (∀ (x : X), (ownerless x) → ¬(∃ (j : A),
      (owner j x))) → ∀ (x : X), (∃ (a : A), (owner a x)) → ¬(∃ (b : A), (openToFirstTaking b x)) := by
  intro A X owner openToFirstTaking ownerless needed none x hasOwner another
  obtain ⟨b,h⟩ := another
  exact none x (needed b x h) hasOwner

/-- §62. For an exclusive use, the user of the whole and a user of a part coincide. -/

theorem all_use {entitled : A → X → Prop} {a b : A}
    (exclusive : ∀ i j x, entitled i x → entitled j x → i = j)
    (all : ∀ x, entitled a x) (part : ∃ x, entitled b x) : a = b := by
  obtain ⟨x, h⟩ := part
  exact exclusive a b x (all x) h

/-- §67. Retaining some personal activity rules out alienation of the whole. -/

theorem limited_service {sold : X → Prop} {person : X → Prop}
    (outside : ∃ x, person x ∧ ¬ sold x) : ¬ ∀ x, person x → sold x := by
  obtain ⟨x, mine, free⟩ := outside
  exact fun h => free (h x mine)

/-- §§75–76, first printing, pp. 78–79. In §76 the two consents that constitute the common
will in a gift are distributed over the parties. In exchange each will includes both moments.
The variables for the things allow us to follow the same thing from alienation to acceptance.
Value is taken up in §77. -/
theorem alienatingAndReceivingInExchange :
    ∀ (A X : Type) (cedes receives : A → X → Prop) (passesTo : A → A → X → Prop) (a b : A), (∀ (i
      j : A) (x : X), (passesTo i j x) → (cedes i x) ∧ (receives j x)) → (∃ (x : X), (passesTo a b
      x)) → (∃ (y : X), (passesTo b a y)) → ∃ (x y : X), ((cedes a x) ∧ (receives a y)) ∧ ((cedes
      b y) ∧ (receives b x)) := by
  intro A X cedes receives passesTo a b moments ab ba
  obtain ⟨x,hx⟩ := ab
  obtain ⟨y,hy⟩ := ba
  obtain ⟨outA,inB⟩ := moments a b x hx
  obtain ⟨outB,inA⟩ := moments b a y hy
  exact ⟨x,y,⟨outA,inA⟩,outB,inB⟩

/-- §§78–79, first printing, pp. 81–83. In §79 the possession still remaining until
performance is external in comparison to the common will. The premise is for a stipulation
that transfers this property, not an arbitrary expression of an intention. -/
theorem ownershipWhilePossessionRemainsWithTheOther :
    ∀ (A X : Type) (stipulated : A → A → X → Prop) (holds owns : A → X → Prop), (∀ (a b : A) (x :
      X), (stipulated a b x) → ¬owns a x ∧ (owns b x)) → ∀ (a b : A) (x : X), (stipulated a b x) →
      (holds a x) → (owns b x) ∧ a ≠ b ∧ (∃ (i : A), (holds i x) ∧ ¬owns i x) := by
  intro A X stipulated holds owns effect a b x done kept
  obtain ⟨no,yes⟩ := effect a b x done
  exact ⟨yes,fun eq => no (eq.symm ▸ yes),a,kept,no⟩

/-- §86, first printing, pp. 89–90. Hegel gives the absence of such a will as a reason in §86.
The second condition on the dispute states the absence of the combination of the two features.
The paragraph also mentions an acknowledged actuality before which the parties would have to
yield. -/
theorem rightAsAnOughtForTheParties :
    ∀ (D W : Type) (presentIn : W → D → Prop) (freeOfImmediateInterest aimsAtUniversalWill : W →
      Prop) (rightDemanded rightBeyondOught : D → Prop), (∀ (d : D), (rightBeyondOught d) → (∃ (w
      : W), (presentIn w d) ∧ (freeOfImmediateInterest w) ∧ (aimsAtUniversalWill w))) → ∀ (d : D),
      (rightDemanded d) → (∀ (w : W), (presentIn w d) → (freeOfImmediateInterest w) →
      ¬aimsAtUniversalWill w) → (rightDemanded d) ∧ ¬rightBeyondOught d := by
  intro D W presentIn freeOfImmediateInterest aimsAtUniversalWill rightDemanded rightBeyondOught requires d demand absent
  refine ⟨demand,?_⟩
  intro beyond
  obtain ⟨w,here,free,aim⟩ := requires d beyond
  exact absent w here free aim

/-- §§88–89, first printing, pp. 90–91. Section 89 introduces a demand. The predicates here
are all requirements concerning the exchange. Their actual fulfilment does not follow from
their being demanded. -/
theorem recognizableValueAndEffectiveRight :
    ∀ (X : Type) (fraud demandForRecognizableValue demandForEffectiveRight
      demandToRemoveArbitrariness : X → Prop), (∀ (x : X), (fraud x) → (demandForRecognizableValue
      x) ∧ (demandForEffectiveRight x)) → (∀ (x : X), (fraud x) → (demandToRemoveArbitrariness x))
      → (∃ (x : X), (fraud x)) → (∃ (x : X), (fraud x) ∧ (demandForRecognizableValue x) ∧
      (demandForEffectiveRight x) ∧ (demandToRemoveArbitrariness x)) := by
  intro X fraud demandForRecognizableValue demandForEffectiveRight demandToRemoveArbitrariness valueAndRight arbitrary one
  obtain ⟨x,h⟩ := one
  obtain ⟨v,r⟩ := valueAndRight x h
  exact ⟨x,h,v,r,arbitrary x h⟩

/-- §96, first printing, pp. 93–95. Hegel considers injury to the whole of such an existence
or to a part and asks which qualitative determination is affected. His examples of the whole
include murder, slavery and religious coercion. Here extent and kind concern the affected
existence. They are not units on a scale of punishments. -/
theorem extentAndKindOfInjury :
    ∀ (A E Q O : Type) (extent : A → E) (kind : A → Q) (objectiveDetermination : A → O), (∀ (x y :
      A), (objectiveDetermination x) = (objectiveDetermination y) → (extent x) = (extent y) ∧
      (kind x) = (kind y)) → ∀ (x y : A), ((extent x) ≠ (extent y) ∨ (kind x) ≠ (kind y)) →
      (objectiveDetermination x) ≠ (objectiveDetermination y) := by
  intro A E Q O extent kind objectiveDetermination relevant x y difference equal
  obtain ⟨e,q⟩ := relevant x y equal
  exact difference.elim (fun h => h e) (fun h => h q)

/-- §102, first printing, pp. 101–102. Hegel writes that revenge can descend from generation
to generation. For the induction we explicitly supply a succession of acts, each avenging the
previous injury. The source of the next grievance is what the avenger does. -/
theorem continuationOfRevenge :
    ∀ (A : Type) (injury privateAct : A → Prop) (revengeFor : A → A → Prop) (act : Nat → A),
      (injury ((act 0))) → (∀ (a b : A), (revengeFor b a) → (privateAct b)) → (∀ (a b : A),
      (injury a) → (revengeFor b a) → (privateAct b) → (injury b)) → (∀ (n : Nat), (injury ((act
      n))) → (revengeFor ((act (n + 1))) ((act n)))) → ∀ (n : Nat), (injury ((act n))) ∧
      (revengeFor ((act (n + 1))) ((act n))) := by
  intro A injury privateAct revengeFor act start personal renewed persists n
  induction n with
  | zero => exact ⟨start,persists 0 start⟩
  | succ n prev =>
    have nextInjury := renewed _ _ prev.1 prev.2 (personal _ _ prev.2)
    exact ⟨nextInjury,persists (n + 1) nextInjury⟩

/-- §118 remark, first printing, pp. 114–115. The remark says that lesser severity of what
follows may count in the criminal's favour and that more fully developed consequences count
against the crime. Reading the latter clause with the earlier limit on imputation constrains
the sense of development here. -/
theorem theEffectOfWhatActuallyFollows :
    ∀ (A C : Type) (crime : A → Prop) (developed merelyAttached ownEffect fallsTo : A → C → Prop),
      (∀ (a : A) (c : C), (crime a) → (developed a c) → (fallsTo a c)) → (∀ (a : A) (c : C),
      (fallsTo a c) → (ownEffect a c)) → (∀ (a : A) (c : C), (merelyAttached a c) → ¬ownEffect a
      c) → ∀ (a : A), (crime a) → ∀ (c : C), (developed a c) → (fallsTo a c) ∧ ¬merelyAttached a c := by
  intro A C crime developed merelyAttached ownEffect fallsTo charge limit foreignCause a offense c h
  have counted := charge a c offense h
  exact ⟨counted,fun alien => foreignCause a c alien (limit a c counted)⟩

/-- §§119–120 and §120 remark, first printing, pp. 116–118. Hegel states the right of
intention and the right of the objectivity of the action together. The attribution is
restricted to the agent as thinking. His remark discusses the diminished or absent capacity
for imputation in childhood and other conditions. -/
theorem theGeneralQualityInTheAgentsWill :
    ∀ (A D Q : Type) (actsAsThinking : A → D → Prop) (quality : D → Q → Prop) (knownAndWilled
      alreadyInWill : A → D → Q → Prop), (∀ (a : A) (d : D) (q : Q), (actsAsThinking a d) →
      (quality d q) → (knownAndWilled a d q)) → (∀ (a : A) (d : D) (q : Q), (knownAndWilled a d q)
      → (alreadyInWill a d q)) → ∀ (a : A) (d : D), (actsAsThinking a d) → ∀ (q : Q), (quality d
      q) → (knownAndWilled a d q) ∧ (alreadyInWill a d q) := by
  intro A D Q actsAsThinking quality knownAndWilled alreadyInWill objective subjective a d thinking q nature
  have attribution := objective a d q thinking nature
  exact ⟨attribution,subjective a d q attribution⟩

/-- §§106, 127–128, first printing, pp. 105–106, 123–124. Section 128 refers back to §§106 and
127. What came into view in necessity as the totality of particular interests also enters the
account of the existence of freedom. This is one of the steps leading to the good and
conscience. -/
theorem theExistenceOfFreedomInThePerson :
    ∀ (S L : Type) (particularWill : S → Prop) (lifeOf totalityOfInterests : L → S → Prop)
      (existenceOfFreedom : L → Prop), (∀ (l : L) (s : S), (lifeOf l s) → (totalityOfInterests l
      s)) → (∀ (l : L) (s : S), (particularWill s) → (totalityOfInterests l s) →
      (existenceOfFreedom l)) → ∀ (s : S), (particularWill s) → (∃ (l : L), (lifeOf l s)) → (∃ (l
      : L), (lifeOf l s) ∧ (totalityOfInterests l s) ∧ (existenceOfFreedom l)) := by
  intro S L particularWill lifeOf totalityOfInterests existenceOfFreedom whole freedom s w living
  obtain ⟨l,life⟩ := living
  have t := whole l s life
  exact ⟨l,life,t,freedom l s w t⟩

/-- §135 remark, first printing, pp. 130–132. In his criticism in §135 Hegel takes the
existence and respect of property as something already posited when theft is judged
contradictory. The proof makes that content an explicit premise. This is Hegel's account of
the step in his criticism. -/
theorem contradictionWithAPresupposedContent :
    ∀ (A P : Type) (theft : A → Prop) (respectForProperty : P) (violates conflictsWith : A → P →
      Prop) (presupposed : P → Prop), (∀ (a : A), (theft a) → (violates a respectForProperty)) →
      (∀ (a : A) (p : P), (presupposed p) → (violates a p) → (conflictsWith a p)) → (presupposed
      respectForProperty) → ∀ (a : A), (theft a) → (∃ (p : P), (presupposed p) ∧ (conflictsWith a
      p)) := by
  intro A P theft respectForProperty violates conflictsWith presupposed offense conflict fixed a stolen
  exact ⟨respectForProperty,fixed,conflict a respectForProperty fixed (offense a stolen)⟩

/-- §§142–143, first printing, p. 156. In the second movement of §142 Hegel speaks from the
side of self-consciousness. The ethical being in which it has its ground is also what moves it
as an end. The two sides are known in their unity in §143. -/
theorem ethicalBeingAsGroundAndEnd :
    ∀ (S E : Type) (ethicalBeing : E → Prop) (livesIn groundedIn movedBy : S → E → Prop), (∀ (s :
      S) (e : E), (ethicalBeing e) → (livesIn s e) → (groundedIn s e)) → (∀ (s : S) (e : E),
      (ethicalBeing e) → (livesIn s e) → (movedBy s e)) → ∀ (s : S), (∃ (e : E), (ethicalBeing e)
      ∧ (livesIn s e)) → (∃ (e : E), (ethicalBeing e) ∧ (groundedIn s e) ∧ (movedBy s e)) := by
  intro S E ethicalBeing livesIn groundedIn movedBy ground aim s inhabits
  obtain ⟨e,h,here⟩ := inhabits
  exact ⟨e,h,ground s e h here,aim s e h here⟩

/-- §§153–154, first printing, p. 163. Hegel has just related individuals' subjective freedom
to their belonging to ethical actuality. The reason he gives in §154 for the right to
particularity refers to the way ethical life itself appears. -/
theorem individualityInEthicalSubstance :
    ∀ (I E : Type) (belongsTo appearsInParticularityOf rightToParticularityIn : I → E → Prop), (∀
      (i : I) (e : E), (belongsTo i e) → (appearsInParticularityOf i e)) → (∀ (i : I) (e : E),
      (belongsTo i e) → (appearsInParticularityOf i e) → (rightToParticularityIn i e)) → ∀ (i :
      I), (∃ (e : E), (belongsTo i e)) → (∃ (e : E), (belongsTo i e) ∧ (rightToParticularityIn i
      e)) := by
  intro I E belongsTo appearsInParticularityOf rightToParticularityIn form right i member
  obtain ⟨e,h⟩ := member
  exact ⟨e,h,right i e h (form i e h)⟩

/-- §171, first printing, p. 176. In §171 Hegel assigns representation of the family and
principally the administration of its estate to the husband. The rule about common property
extends to every member. He adds that exercise of the power of disposal can come into conflict
with these rights. -/
theorem administrationOfTheCommonEstate :
    ∀ (F I G : Type) (head member : I → F → Prop) (estate : F → G → Prop) (administers
      rightInCommon personalProperty : I → G → Prop), (∀ (i : I) (f : F), (head i f) → (member i
      f)) → (∀ (i : I) (f : F) (g : G), (head i f) → (estate f g) → (administers i g)) → (∀ (i :
      I) (f : F) (g : G), (member i f) → (estate f g) → (rightInCommon i g) ∧ ¬personalProperty i
      g) → ∀ (i : I) (f : F) (g : G), (head i f) → (estate f g) → (administers i g) ∧
      (rightInCommon i g) ∧ ¬personalProperty i g := by
  intro F I G head member estate administers rightInCommon personalProperty belongs manages common i f g h home
  exact ⟨manages i f g h home,common i f g (belongs i f h) home⟩

/-- §§172, 177, first printing, pp. 177, 180–181. Section 172 gave the new family's
independence. Section 177 returns to it from the side of children reaching majority. Here the
new family is actually founded. The former family recedes to being the first ground and point
of departure. -/
theorem theFirstFamilyAsPointOfDeparture :
    ∀ (I F : Type) (firstFamily foundsNew substantialVocationIn pointOfDeparture : I → F → Prop)
      (independentOf : F → F → Prop), (∀ (i : I) (f g : F), (firstFamily i f) → (foundsNew i g) →
      (independentOf g f)) → (∀ (i : I) (f g : F), (firstFamily i f) → (foundsNew i g) →
      (substantialVocationIn i g) ∧ (pointOfDeparture i f)) → ∀ (i : I) (f : F), (firstFamily i f)
      → (∃ (g : F), (foundsNew i g)) → (pointOfDeparture i f) ∧ (∃ (g : F), (independentOf g f) ∧
      (substantialVocationIn i g)) := by
  intro I F firstFamily foundsNew substantialVocationIn pointOfDeparture independentOf newHome relations i f h founded
  obtain ⟨g,k⟩ := founded
  obtain ⟨v,p⟩ := relations i f g h k
  exact ⟨p,g,newHome i f g h k,v⟩

/-- §198. Production of what a particular person needs. -/
def Supplied (needs makes : A → X → Prop) (a : A) :=
  ∀ x, needs a x → ∃ b, makes b x

theorem division_of_labour {needs makes : A → X → Prop} {a : A}
    (specialised : ∃ x, needs a x ∧ ¬ makes a x)
    (met : Supplied needs makes a) :
    ∃ b, b ≠ a ∧ ∃ x, needs a x ∧ makes b x := by
  obtain ⟨x,hx,notOwn⟩ := specialised
  obtain ⟨b,hb⟩ := met x hx
  exact ⟨b, fun eq => notOwn (eq ▸ hb), x, hx, hb⟩

/-- §212, first printing, p. 210. The existential quantifier ranges over possibilities, not
over documented enactments. The second sentence of §212 permits this divergence because
contingency can enter in the positing of law. The first sentence makes being law necessary for
legal binding force here. -/
theorem anEnactedRuleCanDifferInContent :
    ∀ (L S : Type) (possible : S → Prop) (isLaw rightInItself : S → L → Prop), (∃ (s : S) (l : L),
      (possible s) ∧ (isLaw s l) ∧ ¬rightInItself s l) → ¬(∀ (s : S) (l : L), (possible s) →
      (isLaw s l) → (rightInItself s l)) := by
  intro L S possible isLaw rightInItself mayDiffer entails
  obtain ⟨s,l,can,law,diff⟩ := mayDiffer
  exact diff (entails s l can law)

/-- §220, first printing, pp. 218–219. The antecedents state the objective and subjective
bearings Hegel gives to the reconciliation. The terms for knowledge and protection belong to
his description of the offender's relation to the law. The proof establishes this identity of
reference. -/
theorem theLawOfTheOffender :
    ∀ (I L : Type) (executesAgainst knownTo protects bindingFor restoredInApplication : L → I →
      Prop), (∀ (l : L) (i : I), (executesAgainst l i) → (restoredInApplication l i)) → (∀ (l : L)
      (i : I), (executesAgainst l i) → (knownTo l i) ∧ (bindingFor l i) ∧ (protects l i)) → ∀ (i :
      I), (∃ (l : L), (executesAgainst l i)) → (∃ (l : L), (restoredInApplication l i) ∧ (knownTo
      l i) ∧ (bindingFor l i) ∧ (protects l i)) := by
  intro I L executesAgainst knownTo protects bindingFor restoredInApplication objective subjective i judgment
  obtain ⟨l,h⟩ := judgment
  exact ⟨l,objective l i h,subjective l i h⟩

/-- §§212, 215 and §215 remark, first printing, pp. 210, 213–214. Section 215 refers to the
right of self-consciousness in §132. In the remark Hegel cites laws hung beyond reading height
and law buried in a mass of specialist material in a foreign language. The inference bears on
the fulfilment of the requirement of publicity. -/
theorem thePublicKnowledgeRequiredByObligation :
    ∀ (L : Type) (legallyBinding enacted mustBeMadeKnown dutyOfPublicationMet accessibleToCitizens
      : L → Prop), (∀ (l : L), (legallyBinding l) → (enacted l)) → (∀ (l : L), (legallyBinding l)
      → (mustBeMadeKnown l)) → (∀ (l : L), (mustBeMadeKnown l) → (dutyOfPublicationMet l) →
      (accessibleToCitizens l)) → ∀ (l : L), (legallyBinding l) → ¬accessibleToCitizens l →
      (enacted l) ∧ (mustBeMadeKnown l) ∧ ¬dutyOfPublicationMet l := by
  intro L legallyBinding enacted mustBeMadeKnown dutyOfPublicationMet accessibleToCitizens positive required access l force cannot
  have duty := required l force
  exact ⟨positive l force,duty,fun met => cannot (access l duty met)⟩

/-- §245, first printing, pp. 232–233. This is the first branch of §245. Hegel names wealthy
hospitals, foundations and monasteries as possible sources. The second premise is his
assessment of a mode of provision in relation to the independence and honour of members of
civil society. -/
theorem provisionWithoutWork :
    ∀ (P : Type) (directChargeOnWealthy publicFunds adequate subsistenceSecured mediatedByWork
      conflictsWithIndependence : P → Prop), (∀ (p : P), ((directChargeOnWealthy p) ∨ (publicFunds
      p)) → (adequate p) → (subsistenceSecured p) ∧ ¬mediatedByWork p) → (∀ (p : P),
      (subsistenceSecured p) → ¬mediatedByWork p → (conflictsWithIndependence p)) → ∀ (p : P),
      ((directChargeOnWealthy p) ∨ (publicFunds p)) → (adequate p) → (subsistenceSecured p) ∧
      (conflictsWithIndependence p) := by
  intro P directChargeOnWealthy publicFunds adequate subsistenceSecured mediatedByWork conflictsWithIndependence direct assessment p source enough
  obtain ⟨secured,without⟩ := direct p source enough
  exact ⟨secured,assessment p secured without⟩

/-- §§252–253 and §253 remark, first printing, pp. 236–238. Hegel calls the corporation a
second family in §252. Section 253 refers back to §170 on a secure estate. Recognition of the
member's ability and way of getting on is what removes the need to demonstrate standing by
outward signs. -/
theorem aSecondFamilyAndRecognition :
    ∀ (C I : Type) (member protectedInContingency recognizedStanding needsFurtherDisplay : I → C →
      Prop), (∀ (i : I) (c : C), (member i c) → (protectedInContingency i c) ∧ (recognizedStanding
      i c)) → (∀ (i : I) (c : C), (recognizedStanding i c) → ¬needsFurtherDisplay i c) → ∀ (i : I)
      (c : C), (member i c) → (protectedInContingency i c) ∧ ¬needsFurtherDisplay i c := by
  intro C I member protectedInContingency recognizedStanding needsFurtherDisplay standing enough i c h
  obtain ⟨care,r⟩ := standing i c h
  exact ⟨care,enough i c r⟩

/-- §§155, 261 and §261 remark, first printing, pp. 164, 251–253. Hegel refers back to §155.
The remark to §261 distinguishes unity in the same relation from sameness of content. The
first two arguments are shared. The variables for what is owed and for the content of the
right can vary separately. -/
theorem theSameRelationOfDutyAndRight :
    ∀ (I R D : Type) (dutyIn rightIn : I → R → D → Prop), (∀ (i : I) (r : R) (d : D), (dutyIn i r
      d) → (∃ (e : D), (rightIn i r e))) → ∀ (i : I) (r : R), (∃ (d : D), (dutyIn i r d)) → (∃ (d
      e : D), (dutyIn i r d) ∧ (rightIn i r e)) := by
  intro I R D dutyIn rightIn together i r given
  obtain ⟨d,h⟩ := given
  obtain ⟨e,k⟩ := together i r d h
  exact ⟨d,e,h,k⟩

/-- §§273, 275, first printing, pp. 276–277, 282. Section 273 differentiates legislation,
government and princely power. In §275 the last decision distinguishes princely power but is
also one of three moments set out within it. The proof keeps this second attribution within
the same power. -/
theorem theThreeMomentsOfPrincelyPower :
    ∀ (P S : Type) (princelyPowerOf containsUniversalLaw containsDeliberation
      containsFinalDecision : P → S → Prop), (∀ (p : P) (s : S), (princelyPowerOf p s) →
      (containsUniversalLaw p s) ∧ (containsDeliberation p s)) → (∀ (p : P) (s : S),
      (princelyPowerOf p s) → (containsFinalDecision p s)) → ∀ (s : S), (∃ (p : P),
      (princelyPowerOf p s)) → (∃ (p : P), (princelyPowerOf p s) ∧ (containsUniversalLaw p s) ∧
      (containsDeliberation p s) ∧ (containsFinalDecision p s)) := by
  intro P S princelyPowerOf containsUniversalLaw containsDeliberation containsFinalDecision moments finalDecision s given
  obtain ⟨p,h⟩ := given
  obtain ⟨a,b⟩ := moments p s h
  exact ⟨p,h,a,b,finalDecision p s h⟩

/-- §§273, 287, first printing, pp. 276–277, 298. Section 273 named the subsumption of
particular spheres and cases. Section 287 includes continuing what is already decided and
names the judicial and police powers under government. Its account of execution presupposes a
decision. -/
theorem carryingOutWhatHasBeenDecided :
    ∀ (A : Type) (executesDecision maintainsLawOrInstitution subsumption workOfGovernment : A →
      Prop), (∀ (a : A), (executesDecision a) → (subsumption a)) → (∀ (a : A),
      (maintainsLawOrInstitution a) → (subsumption a)) → (∀ (a : A), (subsumption a) →
      (workOfGovernment a)) → ∀ (a : A), ((executesDecision a) ∨ (maintainsLawOrInstitution a)) →
      (workOfGovernment a) := by
  intro A executesDecision maintainsLawOrInstitution subsumption workOfGovernment execute preserve government a h
  exact government a (h.elim (execute a) (preserve a))

/-- §298, first printing, p. 306. In §298 the qualification insofern belongs to the statement
about direct determination. The paragraph mentions both further development of laws and the
progressive character of general governmental affairs. -/
theorem theConstitutionPresupposedByLegislation :
    ∀ (L C : Type) (partOf presupposes directlyDetermines developsThroughLegislation : L → C →
      Prop), (∀ (l : L) (c : C), (partOf l c) → (presupposes l c) ∧ (developsThroughLegislation l
      c)) → (∀ (l : L) (c : C), (presupposes l c) → ¬directlyDetermines l c) → ∀ (l : L) (c : C),
      (partOf l c) → ¬directlyDetermines l c ∧ (developsThroughLegislation l c) := by
  intro L C partOf presupposes directlyDetermines developsThroughLegislation constitution limit l c h
  obtain ⟨p,d⟩ := constitution l c h
  exact ⟨limit l c p,d⟩

/-- §333. The general prescription can remain in force while
    the relation conforming to the treaties gives way. -/
theorem treaty (ought conforms : X → Prop) (before after : X)
    (rule : ∀ x, ought x) (observed : conforms before)
    (lapse : ¬ conforms after) :
    (ought before ∧ conforms before) ∧ (ought after ∧ ¬ conforms after) :=
  ⟨⟨rule before, observed⟩,rule after,lapse⟩

/-- §347. The right in question is the one Hegel claims on
    behalf of a people as bearer of the present stage. -/
theorem stage_bearer (carries entitled : A → Prop)
    (standing : ∀ a, carries a → entitled a)
    (exclusion : ∀ a, carries a → ∀ b, b ≠ a → ¬ entitled b) :
    ∀ a b, carries a → carries b → b = a := by
  intro a b h k
  apply Classical.byContradiction
  intro other
  exact exclusion a h b other (standing b k)

/-- §§342–343. Spirit makes its earlier grasp of itself an object. -/
theorem grasping_anew (completed : X → Prop) (grasps higher : X → X → Prop)
    (again : ∀ x, completed x → ∃ y, grasps y x)
    (advance : ∀ y x, grasps y x → higher y x) :
    ∀ x, completed x → ∃ y, grasps y x ∧ higher y x := by
  intro x h
  obtain ⟨y,k⟩ := again x h
  exact ⟨y,k,advance y x k⟩

/-- §360, first printing, pp. 354–355. The final dative list specifies the complementary
manifestations of one and the same truth. It follows a different series in which Hegel speaks
of what self-consciousness finds in the state, in religion and in science. The proof records
shared reference within the final list. -/
theorem complementaryManifestationsInScience :
    ∀ (T M : Type) (comprehendedInScience : T → Prop) (manifestationOf : M → T → Prop) (state
      nature idealWorld : M), (∀ (t : T), (comprehendedInScience t) → (manifestationOf state t) ∧
      (manifestationOf nature t) ∧ (manifestationOf idealWorld t)) → (∃ (t : T),
      (comprehendedInScience t)) → (∃ (t : T), (manifestationOf state t) ∧ (manifestationOf nature
      t) ∧ (manifestationOf idealWorld t)) := by
  intro T M comprehendedInScience manifestationOf state nature idealWorld finalList science
  obtain ⟨t,h⟩ := science
  exact ⟨t,finalList t h⟩

/-- §§359–360. The temporal realm comes to rational law, the spiritual
    realm moves into worldly existence. Hegel takes this process to
    yield objective reconciliation and the state as actuality of reason. -/
theorem reconciliation (worldly lawful reconciled actual : X → Prop)
    (overcome : ∀ x, worldly x → lawful x → reconciled x)
    (state : ∀ x, reconciled x → actual x) :
    ∀ x, worldly x → lawful x → reconciled x ∧ actual x := by
  intro x h k
  have r := overcome x h k
  have a := state x r
  exact ⟨r,a⟩

end PhilosophyLean.RightDevelopment

namespace PhilosophyLean.Spirit.Immanent

/-! 序言。科学的开端、原则的发挥、知同实体的不相等及教养中的分离工作。 -/

/-- Preface, ¶¶12–14, GW 9, 15–16. The acorn in paragraph 12 stands for a beginning that is
itself the outcome of a long formation. Actuality requires the earlier shapes to develop again
in their new element. Paragraph 13 relates the elaboration of form to the possibility of
learning the science. -/
theorem aNewScienceAtItsFirstAppearance :
    ∀ (S F : Type) (firstAppearance conceptOfWhole fullyActual formed openToAll : S → Prop)
      (earlierShape developedAnew : S → F → Prop), (∀ (s : S), (firstAppearance s) →
      (conceptOfWhole s) ∧ ¬formed s) → (∀ (s : S), (fullyActual s) → (∀ (f : F), (earlierShape s
      f) → (developedAnew s f))) → (∀ (s : S), (openToAll s) → (formed s)) → (∀ (s : S),
      (firstAppearance s) → (∃ (f : F), (earlierShape s f) ∧ ¬developedAnew s f) → (conceptOfWhole
      s) ∧ ¬fullyActual s ∧ ¬openToAll s) := by
  intro S F firstAppearance conceptOfWhole fullyActual formed openToAll earlierShape developedAnew beginning reality intelligible s appears missing
  obtain ⟨concept,unformed⟩ := beginning s appears
  obtain ⟨f,earlier,still⟩ := missing
  exact ⟨concept,fun actual => still (reality s actual f earlier),fun openForm => unformed (intelligible s openForm)⟩

/-- Preface, ¶¶27–29, GW 9, 24–26. What once occupied mature minds becomes material for the
exercises and games of children. Hegel describes an individual traversing the contents of
shapes already traversed by spirit. The second acquisition works on what has already taken the
form of a simple determination of thought. -/
theorem theIndividualTravelsAnAlreadyWorkedPath :
    ∀ (F : Type) (stage pastForSpirit alreadyAcquired requiredOfIndividual abbreviated
      hasAppropriated madeForItself : F → Prop), (∀ (f : F), (stage f) → (pastForSpirit f) ∧
      (requiredOfIndividual f)) → (∀ (f : F), (pastForSpirit f) → (alreadyAcquired f) ∧
      (abbreviated f)) → (∀ (f : F), (alreadyAcquired f) → (abbreviated f) → (hasAppropriated f) →
      (madeForItself f)) → (∀ (f : F), (stage f) → (alreadyAcquired f) ∧ (abbreviated f) ∧
      (requiredOfIndividual f) ∧ ((hasAppropriated f) → (madeForItself f))) := by
  intro F stage pastForSpirit alreadyAcquired requiredOfIndividual abbreviated hasAppropriated madeForItself retraces inherited reversal f step
  obtain ⟨past,needed⟩ := retraces f step
  obtain ⟨possessed,short⟩ := inherited f past
  exact ⟨possessed,short,needed,reversal f possessed short⟩

/-- Preface, ¶20, GW 9, 19. Hegel compares the expression all animals with a zoology. Words
such as absolute and eternal are taken here as immediate names. The transition even to a
proposition contains a becoming other that has to be taken back. Whether the proposition
itself carries this through is considered in paragraph 23. -/
theorem fromAWordToAProposition :
    ∀ (W P : Type) (immediateWord expressesContents : W → Prop) (passesTo involvesOtherness
      mediates : W → P → Prop), (∀ (w : W), (immediateWord w) → ¬expressesContents w) → (∀ (w : W)
      (p : P), (passesTo w p) → (involvesOtherness w p)) → (∀ (w : W) (p : P), (involvesOtherness
      w p) → (mediates w p)) → (∀ (w : W) (p : P), (immediateWord w) → (passesTo w p) →
      ¬expressesContents w ∧ (involvesOtherness w p) ∧ (mediates w p)) := by
  intro W P immediateWord expressesContents passesTo involvesOtherness mediates name step movement w p immediate transition
  have other := step w p transition
  exact ⟨name w immediate,other,movement w p other⟩

/-- Preface, ¶24, GW 9, 21–22. Hegel calls attention to the positive side of a refutation
derived from the principle. Those engaged in refuting may attend only to their negative
activity. The inference concerns the progress of the argument even when this progress escapes
their notice. -/
theorem refutationFromThePrincipleItself :
    ∀ (P M : Type) (principleOnly deficient : P → Prop) (thoroughRefutation showsDefect fromWithin
      develops suppliesWhatLacks : M → P → Prop), (∀ (p : P), (principleOnly p) → (deficient p)) →
      (∀ (m : M) (p : P), (thoroughRefutation m p) → (showsDefect m p) ∧ (fromWithin m p)) → (∀ (m
      : M) (p : P), (showsDefect m p) → (fromWithin m p) → (develops m p)) → (∀ (m : M) (p : P),
      (develops m p) → (deficient p) → (suppliesWhatLacks m p)) → (∀ (m : M) (p : P),
      (principleOnly p) → (thoroughRefutation m p) → (showsDefect m p) ∧ (develops m p) ∧
      (suppliesWhatLacks m p)) := by
  intro P M principleOnly deficient thoroughRefutation showsDefect fromWithin develops suppliesWhatLacks first refute internal advance m p beginning challenge
  obtain ⟨shown,own⟩ := refute m p challenge
  have step := internal m p shown own
  exact ⟨shown,step,advance m p step (first p beginning)⟩

/-- Preface, ¶25, GW 9, 22. The spiritual content is distinguished from the activity producing
it. Hegel calls this self-production the pure concept. It becomes the objective element in
which spirit has its existence insofar as spirit is for itself also for its own self. This
last condition is required separately. -/
theorem spiritKnowsItsOwnProduction :
    ∀ (S G C : Type) (produces : S → G → C → Prop) (objectiveElement reflectedInExistence : S → G
      → Prop) (forUs forItself knowsItselfAsSpirit science : S → Prop), (∀ (s : S) (g : G) (c :
      C), (produces s g c) → (forUs s)) → (∀ (s : S) (g : G) (c : C), (produces s g c) →
      (forItself s) → (objectiveElement s g)) → (∀ (s : S) (g : G), (objectiveElement s g) →
      (reflectedInExistence s g)) → (∀ (s : S) (g : G), (reflectedInExistence s g) →
      (knowsItselfAsSpirit s)) → (∀ (s : S), (knowsItselfAsSpirit s) → (science s)) → (∀ (s : S)
      (g : G) (c : C), (produces s g c) → (forUs s) ∧ ((forItself s) → (objectiveElement s g) ∧
      (reflectedInExistence s g) ∧ (knowsItselfAsSpirit s) ∧ (science s))) := by
  intro S G C produces objectiveElement reflectedInExistence forUs forItself knowsItselfAsSpirit science observer objective reflection knowledge scientific s g c made
  refine ⟨observer s g c made,?_⟩
  intro itself
  have element := objective s g c made itself
  have reflected := reflection s g element
  have self := knowledge s g reflected
  exact ⟨element,reflected,self,scientific s self⟩

/-- Preface, ¶¶12–13, 20, GW 9, 15–16, 19. Paragraph 20 calls the true the whole and
immediately qualifies the whole as essence completing itself through its development. The
inference connects this qualification with the new beginning in paragraph 12 and the question
of the developed form in paragraph 13. -/
theorem theWholeThroughItsDevelopment :
    ∀ (S F : Type) (firstAppearance conceptOfWhole fullyActual formed openToAll truthAsWhole : S →
      Prop) (earlierShape developedAnew : S → F → Prop), (∀ (s : S), (firstAppearance s) →
      (conceptOfWhole s) ∧ ¬formed s) → (∀ (s : S), (fullyActual s) → (∀ (f : F), (earlierShape s
      f) → (developedAnew s f))) → (∀ (s : S), (openToAll s) → (formed s)) → (∀ (s : S),
      (truthAsWhole s) → (fullyActual s)) → (∀ (s : S), (firstAppearance s) → (∃ (f : F),
      (earlierShape s f) ∧ ¬developedAnew s f) → (conceptOfWhole s) ∧ ¬truthAsWhole s ∧ ¬openToAll
      s) := by
  intro S F firstAppearance conceptOfWhole fullyActual formed openToAll truthAsWhole earlierShape developedAnew beginning reality intelligible whole s appears missing
  obtain ⟨concept,still,closed⟩ := aNewScienceAtItsFirstAppearance S F firstAppearance conceptOfWhole fullyActual formed openToAll earlierShape developedAnew beginning reality intelligible s appears missing
  exact ⟨concept,fun truth => still (whole s truth),closed⟩

/-- Preface, ¶¶15–16, GW 9, 16–18. Hegel grants that the idea might itself be true. What
remains at the beginning is its development when the same motionless form is applied
externally to material already prepared and ordered. The premise concerns a repetition
exhausted by this application. -/
theorem repetitionOfTheOneFormula :
    ∀ (I D : Type) (repeatFormula developed : I → Prop) (apparent alreadyInMaterial fromIdea : I →
      D → Prop), (∀ (i : I) (d : D), (repeatFormula i) → (apparent i d) → (alreadyInMaterial i d)
      ∧ ¬fromIdea i d) → (∀ (i : I), (developed i) → (∃ (d : D), (apparent i d) ∧ (fromIdea i d)))
      → (∀ (i : I), (repeatFormula i) → (∃ (d : D), (apparent i d)) → (∃ (d : D), (apparent i d) ∧
      (alreadyInMaterial i d)) ∧ ¬developed i) := by
  intro I D repeatFormula developed apparent alreadyInMaterial fromIdea external development i repeats shown
  obtain ⟨d,sample⟩ := shown
  refine ⟨⟨d,sample,(external i d repeats sample).1⟩,?_⟩
  intro full
  obtain ⟨e,visible,own⟩ := development i full
  exact (external i e repeats visible).2 own

/-- Preface, ¶2, GW 9, 10. Hegel says that one could describe the blossom as refuting the bud.
He then speaks of the fluidity of the forms and their equal necessity in one life. The
inference depends on the organic unity, which is a further consideration beyond succession. -/
theorem budBlossomAndFruit :
    ∀ (F : Type) (displaces incompatible passesInto : F → F → Prop) (moment necessary : F → Prop)
      (bud blossom fruit : F), (displaces blossom bud) → (displaces fruit blossom) → (passesInto
      bud blossom) → (passesInto blossom fruit) → (∀ (x y : F), (displaces y x) → (incompatible x
      y)) → (∀ (x y : F), (passesInto x y) → (moment x) ∧ (moment y)) → (∀ (x : F), (moment x) →
      (necessary x)) → (incompatible bud blossom) ∧ (incompatible blossom fruit) ∧ (necessary bud)
      ∧ (necessary blossom) ∧ (necessary fruit) := by
  intro F displaces incompatible passesInto moment necessary bud blossom fruit flower harvest opens ripens excludes fluid within
  obtain ⟨early,middle⟩ := fluid bud blossom opens
  have late := (fluid blossom fruit ripens).2
  have a := within bud early
  have b := within blossom middle
  have c := within fruit late
  exact ⟨excludes bud blossom flower,excludes blossom fruit harvest,a,b,c⟩

/-- Preface, ¶37, GW 9, 29–30. The apparent defect of the two sides is called their soul or
what moves them. Hegel's further claim about the inequality of substance with itself enters
explicitly as a premise. Its identification with the first inequality turns what seemed an
activity against substance into its own act. -/
theorem inequalityAsTheMovementOfSubstance :
    ∀ (S D : Type) (betweenSelfAndObject internalInequality moves ownDoing : S → D → Prop)
      (showsItselfSubject : S → Prop), (∀ (s : S) (d : D), (betweenSelfAndObject s d) → (moves s
      d) ∧ (internalInequality s d)) → (∀ (s : S) (d : D), (internalInequality s d) → (moves s d)
      → (ownDoing s d)) → (∀ (s : S) (d : D), (ownDoing s d) → (showsItselfSubject s)) → (∀ (s :
      S), (∃ (d : D), (betweenSelfAndObject s d)) → (∃ (d : D), (betweenSelfAndObject s d) ∧
      (internalInequality s d) ∧ (ownDoing s d)) ∧ (showsItselfSubject s)) := by
  intro S D betweenSelfAndObject internalInequality moves ownDoing showsItselfSubject difference immanent active s disparity
  obtain ⟨d,between⟩ := disparity
  obtain ⟨moving,internal⟩ := difference s d between
  have act := immanent s d internal moving
  exact ⟨⟨d,between,internal,act⟩,active s d act⟩

/-- Preface, ¶¶38–39, GW 9, 30–31. Hegel concedes that one can know falsely. He describes an
equality that has come to be and rejects the image of slag thrown away from the pure metal.
The passage from a given inequality to equality is a condition on the development considered
here. -/
theorem equalityThatHasComeToBe :
    ∀ (K D : Type) (trueAsResult : K → Prop) (knowsFalsely inequality distinguishing equalityFrom
      retainedAsNegative : K → D → Prop), (∀ (k : K) (d : D), (knowsFalsely k d) → (inequality k
      d)) → (∀ (k : K) (d : D), (inequality k d) → (distinguishing k d)) → (∀ (k : K) (d : D),
      (distinguishing k d) → (equalityFrom k d) → (trueAsResult k) ∧ (retainedAsNegative k d)) →
      (∀ (k : K), (∃ (d : D), (knowsFalsely k d) ∧ (equalityFrom k d)) → (trueAsResult k) ∧ (∃ (d
      : D), (inequality k d) ∧ (distinguishing k d) ∧ (equalityFrom k d) ∧ (retainedAsNegative k
      d))) := by
  intro K D trueAsResult knowsFalsely inequality distinguishing equalityFrom retainedAsNegative initial separates achieved k experience
  obtain ⟨d,wrong,becomes⟩ := experience
  have gap := initial k d wrong
  have act := separates k d gap
  obtain ⟨truth,within⟩ := achieved k d act becomes
  exact ⟨truth,d,gap,act,becomes,within⟩

/-- Preface, ¶39, GW 9, 30–31. Hegel distinguishes a moment of differentiation in the true
from a purported constituent that would still count as false. The expressions for the two
terms denote what each is outside their unity. The image of oil and water occurs in his
criticism of finding some truth in every falsehood. -/
theorem theFalseAsFalse :
    ∀ (D : Type) (retainedAsNegative othernessSublated remainsAsFalse standsApart merelyMixed : D
      → Prop), (∀ (d : D), (remainsAsFalse d) → (standsApart d)) → (∀ (d : D), (merelyMixed d) →
      (standsApart d)) → (∀ (d : D), (othernessSublated d) → ¬standsApart d) → (∀ (d : D),
      (retainedAsNegative d) → (othernessSublated d) → (retainedAsNegative d) ∧ ¬remainsAsFalse d
      ∧ ¬merelyMixed d) := by
  intro D retainedAsNegative othernessSublated remainsAsFalse standsApart merelyMixed falseAsSuch mixture removed d negative united
  have together := removed d united
  exact ⟨negative,fun h => together (falseAsSuch d h),fun h => together (mixture d h)⟩

/-- Preface, ¶¶31–32, GW 9, 26–28. Familiar terms such as subject and object stand fixed as
points of departure and return. Hegel credits the understanding with the labour of separation.
His description of what was bound in a whole acquiring a separate existence is applied to a
dependent moment in such an analysis. -/
theorem analysisOfTheFamiliar :
    ∀ (R M : Type) (analysed : R → Prop) (separatedOut sameForm fixedThought dependentInWhole
      standsOnItsOwn workOfUnderstanding : R → M → Prop), (∀ (r : R), (analysed r) → (∃ (m : M),
      (separatedOut r m) ∧ (dependentInWhole r m) ∧ ¬sameForm r m)) → (∀ (r : R) (m : M),
      (separatedOut r m) → (fixedThought r m) ∧ (workOfUnderstanding r m)) → (∀ (r : R) (m : M),
      (dependentInWhole r m) → (workOfUnderstanding r m) → (standsOnItsOwn r m)) → (∀ (r : R),
      (analysed r) → (∃ (m : M), (dependentInWhole r m) ∧ ¬sameForm r m ∧ (fixedThought r m) ∧
      (standsOnItsOwn r m))) := by
  intro R M analysed separatedOut sameForm fixedThought dependentInWhole standsOnItsOwn workOfUnderstanding analysis terms power r work
  obtain ⟨m,part,bound,altered⟩ := analysis r work
  obtain ⟨fixed,separated⟩ := terms r m part
  exact ⟨m,bound,altered,fixed,power r m bound separated⟩

/-- Preface, ¶24, GW 9, 21–22. Hegel reverses the direction taken in considering refutation.
What the positive exposition negates is the one-sided form of the principle, its being as yet
immediate or merely a purpose. Calling it the beginning states more precisely what the
exposition shows. -/
theorem carryingOutTheBeginning :
    ∀ (P M : Type) (ground immediate : P → Prop) (worksOut mediates leavesImmediate
      showsAsBeginning : M → P → Prop), (∀ (m : M) (p : P), (worksOut m p) → (mediates m p)) → (∀
      (m : M) (p : P), (immediate p) → (mediates m p) → ¬leavesImmediate m p) → (∀ (m : M) (p :
      P), (ground p) → (worksOut m p) → ¬leavesImmediate m p → (showsAsBeginning m p)) → (∀ (p :
      P), (ground p) → (immediate p) → (∃ (m : M), (worksOut m p)) → (∃ (m : M), (worksOut m p) ∧
      (mediates m p) ∧ ¬leavesImmediate m p ∧ (showsAsBeginning m p))) := by
  intro P M ground immediate worksOut mediates leavesImmediate showsAsBeginning unfolds transforms exhibits p basis first undertaking
  obtain ⟨m,positive⟩ := undertaking
  have through := unfolds m p positive
  have negative := transforms m p first through
  exact ⟨m,positive,through,negative,exhibits m p basis positive negative⟩

end PhilosophyLean.Spirit.Immanent

namespace PhilosophyLean.RightDevelopment.Execution

/-- §3 remark, first printing, pp. 8–9. The remark recalls the cultivation and settlement of
waste land and the preservation of learning. Hegel limits the inference from changed
circumstances to those very respects. The claim concerns the need for the institution to
render the services. -/
theorem serviceInChangedConditions :
    ∀ (S : Type) (served neededThen neededNow supportsContinuance : S → Prop), (∃ (s : S), (served
      s) ∧ (neededThen s)) → (∀ (s : S), (served s) → ¬neededNow s) → (∀ (s : S),
      (supportsContinuance s) → (neededNow s)) → (∃ (s : S), (served s) ∧ (neededThen s) ∧
      ¬neededNow s) ∧ ¬(∃ (s : S), (served s) ∧ (supportsContinuance s)) := by
  intro S served neededThen neededNow supportsContinuance service change ground
  obtain ⟨s,performed,once⟩ := service
  refine ⟨⟨s,performed,once,change s performed⟩,?_⟩
  rintro ⟨x,did,reason⟩
  exact change x did (ground x reason)

/-- §5 remark, first printing, p. 17. Hegel takes general equality and a universal religious
life as examples. The passage turns on the particularization of institutions and individuals
that a positive actuality would immediately bring with it. The practical implication about
willing the conditions is made explicit here. -/
theorem negativeFreedomAndInstitutions :
    ∀ (O : Type) (required differentiated willed : O → Prop) (willsEqualityAsActual : Prop), (∃ (o
      : O), (required o) ∧ (differentiated o)) → (willsEqualityAsActual → ∀ (o : O), (required o)
      → (willed o)) → (∀ (o : O), (differentiated o) → ¬willed o) → (∃ (o : O), (required o) ∧
      ¬willed o) ∧ ¬willsEqualityAsActual := by
  intro O required differentiated willed actual instanceOfOrder means rejects
  obtain ⟨o,needed,diff⟩ := instanceOfOrder
  have no := rejects o diff
  exact ⟨⟨o,needed,no⟩,fun h => no (means h o needed)⟩

/-- §8, first printing, pp. 20–21. The standpoint in §8 is the formal will as self-
consciousness, which finds an external world before it. The reformulation keeps the activity
and its particular means together. The existence of mediation is a premise. -/
theorem mediationOfASubjectiveEnd :
    ∀ (E A M : Type) (translated : E → Prop) (activity : E → A → Prop) (uses : A → M → Prop)
      (serves : M → E → Prop), (∀ (e : E), (translated e) → (∃ (a : A) (m : M), (activity e a) ∧
      (uses a m) ∧ (serves m e))) → ∀ (e : E), (translated e) → (∃ (m : M), (serves m e) ∧ (∃ (a :
      A), (activity e a) ∧ (uses a m))) := by
  intro E A M translated activity uses serves mediation e done
  obtain ⟨a,m,aim,use,means⟩ := mediation e done
  exact ⟨m,means,a,aim,use⟩

/-- §10 remark, first printing, pp. 21–22. The remark makes both points expressly. It
anticipates the natural will and formal right as cases in which what something is in itself
has a shape of its own. -/
theorem existenceOfTheFirstShape :
    ∀ (F K : Type) (firstShape existsAsShape : F → Prop) (stopsAt : K → F → Prop) (knowsInTruth :
      K → Prop) (k : K), (∃ (f : F), (firstShape f) ∧ (stopsAt k f)) → (∀ (f : F), (firstShape f)
      → (existsAsShape f)) → (∀ (j : K) (f : F), (firstShape f) → (stopsAt j f) → ¬knowsInTruth j)
      → (∃ (f : F), (existsAsShape f) ∧ (stopsAt k f)) ∧ ¬knowsInTruth k := by
  intro F K firstShape existsAsShape stopsAt knowsInTruth k stage existsShape shortOfTruth
  obtain ⟨f,initial,stops⟩ := stage
  exact ⟨⟨f,existsShape f initial,stops⟩,shortOfTruth k f initial stops⟩

/-- §§8–9, first printing, pp. 20–21. Section 9 expressly refers to the form in §8. Here the
argument runs from the executed end to the activity and means involved in its execution,
without any assumption that every represented end can be realized. -/
theorem meansUsedToExecuteThisEnd :
    ∀ (C A M : Type) (inner executed : C → Prop) (act : C → A → Prop) (uses : A → M → Prop)
      (serves : M → C → Prop) (c : C), (inner c) → (executed c) → (∀ (e : C), (executed e) → (∃ (a
      : A) (m : M), (act e a) ∧ (uses a m) ∧ (serves m e))) → (∃ (m : M), (serves m c) ∧ (inner c)
      ∧ (∃ (a : A), (act c a) ∧ (uses a m))) := by
  intro C A M inner executed act uses serves c thought done mediation
  obtain ⟨m,servesThis,work⟩ := mediationOfASubjectiveEnd C A M executed act uses serves mediation c done
  exact ⟨m,servesThis,thought,work⟩

/-- §§10–11, first printing, pp. 21–22. The immediate content in §11 includes drives, desires
and inclinations. Hegel traces the content to the rationality of the will while describing its
present form as immediacy. The contrast is indexed to this stage. -/
theorem immediacyOfNaturalWill :
    ∀ (C : Type) (naturalDrive rationalInItself rationalInForm : C → Prop), (∃ (x : C),
      (naturalDrive x)) → (∀ (x : C), (naturalDrive x) → (rationalInItself x) ∧ ¬rationalInForm x)
      → (∃ (x : C), (rationalInItself x) ∧ ¬rationalInForm x) ∧ ¬(∀ (x : C), (rationalInItself x)
      → (rationalInForm x)) := by
  intro C naturalDrive rationalInItself rationalInForm present content
  obtain ⟨x,hx⟩ := present
  obtain ⟨r,n⟩ := content x hx
  exact ⟨⟨x,r,n⟩,fun all => n (all x r)⟩

end PhilosophyLean.RightDevelopment.Execution

namespace PhilosophyLean.Spirit.Exposition

/-! 序言中的数学证明、导论中的经验以及第一章的「这个」。 -/

/-- Preface, ¶42, GW 9, 31–32. Knowing Euclid's theorems by heart and finding a relation by
measuring many right triangles illustrate what would fall short. Hegel assigns the difference
made by the proof to the geometer's relation to the result and distinguishes this from the
content of the theorem. -/
theorem theProofAndTheGeometer :
    ∀ (G T P : Type) (knowsAsGeometer seesAsTrue : G → T → Prop) (understands : G → P → Prop)
      (proofOf isMomentOfContent : P → T → Prop), (∀ (g : G) (t : T), (knowsAsGeometer g t) → (∃
      (p : P), (proofOf p t) ∧ (understands g p))) → (∀ (g : G) (t : T) (p : P), (proofOf p t) →
      (understands g p) → (seesAsTrue g t)) → (∀ (p : P) (t : T), (proofOf p t) →
      ¬isMomentOfContent p t) → (∀ (g : G) (t : T), (knowsAsGeometer g t) → (seesAsTrue g t) ∧ (∃
      (p : P), (proofOf p t) ∧ (understands g p) ∧ ¬isMomentOfContent p t)) ∧ (∀ (g : G) (t : T),
      (∀ (p : P), (proofOf p t) → ¬understands g p) → ¬knowsAsGeometer g t) := by
  intro G T P knowsAsGeometer seesAsTrue understands proofOf isMomentOfContent needs insight external
  constructor
  · intro g t knows
    obtain ⟨p,proves,grasps⟩ := needs g t knows
    exact ⟨insight g t p proves grasps,p,proves,grasps,external p t proves⟩
  · intro g t missing knows
    obtain ⟨p,proves,grasps⟩ := needs g t knows
    exact missing p proves grasps

/-- Preface, ¶¶42–44, GW 9, 31–33. The parts cease to appear as parts of the original whole
during the construction. Hegel calls attention both to the altered content along the way and
to the prescription of these particular lines, whose purpose is apparent only in retrospect. -/
theorem theTriangleInTheConstruction :
    ∀ (T C F : Type) (usedFor splits restoredAtEnd followsFromConcept aptInProof : C → T → Prop)
      (otherFigure : F → T → Prop) (assignsPiecesTo : C → F → Prop), (∀ (c : C) (t : T), (usedFor
      c t) → (splits c t) ∧ (restoredAtEnd c t)) → (∀ (c : C) (t : T), (splits c t) → (∃ (f : F),
      (otherFigure f t) ∧ (assignsPiecesTo c f))) → (∀ (c : C) (t : T), (usedFor c t) →
      ¬followsFromConcept c t ∧ (aptInProof c t)) → (∀ (c : C) (t : T), (usedFor c t) → (∃ (f :
      F), (otherFigure f t) ∧ (assignsPiecesTo c f)) ∧ (restoredAtEnd c t) ∧ ¬followsFromConcept c
      t ∧ (aptInProof c t)) := by
  intro T C F usedFor splits restoredAtEnd followsFromConcept aptInProof constructionParts assignment dismember places prescribed c t used
  obtain ⟨parts,restored⟩ := dismember c t used
  obtain ⟨other,changed⟩ := prescribed c t used
  exact ⟨places c t parts,restored,other,changed⟩

/-- Introduction, ¶¶78–79, 87, GW 9, 56–57, 60–61. Natural consciousness experiences the loss
of its truth. Hegel distinguishes a result determined by what has been negated from sheer
nothing. Paragraph 87 returns to paragraph 79, explicitly identifying in this result what was
true in the previous knowing. -/
theorem theNothingOfThisKnowing :
    ∀ (S R D : Type) (resultOf : R → S → Prop) (trueIn : S → D → Prop) (nothingOf : R → S → Prop)
      (retains : R → D → Prop) (newShape : R → S → Prop), (∀ (r : R) (s : S), (resultOf r s) →
      (nothingOf r s)) → (∀ (r : R) (s : S) (d : D), (nothingOf r s) → (trueIn s d) → (retains r
      d)) → (∀ (r : R) (s : S), (nothingOf r s) → (∃ (t : S), (newShape r t))) → (∀ (s : S) (r :
      R), (resultOf r s) → (∃ (d : D), (trueIn s d)) → (∃ (d : D), (trueIn s d) ∧ (retains r d)) ∧
      (∃ (t : S), (newShape r t))) := by
  intro S R D resultOf trueIn nothingOf retains newShape determinate content transition s r fromThis earlier
  obtain ⟨d,valid⟩ := earlier
  have negative := determinate r s fromThis
  exact ⟨⟨d,valid,content r s d negative valid⟩,transition r s negative⟩

/-- Introduction, ¶¶86–88, GW 9, 60–61. Hegel calls the movement in which a new object arises
experience. Our addition is the consideration of how it comes to be through a reversal of
consciousness. The transition is not itself given as such to the consciousness undergoing this
experience. -/
theorem theNewObjectAndItsComingToBe :
    ∀ (O : Type) (firstObject reducedToKnowing givenAsObject : O → Prop) (beingForConsciousness
      newObject containsNegation genesisForUs genesisForIt : O → O → Prop), (∀ (x : O),
      (firstObject x) → (reducedToKnowing x) ∧ (∃ (y : O), (beingForConsciousness x y))) → (∀ (x y
      : O), (reducedToKnowing x) → (beingForConsciousness x y) → (newObject x y) ∧
      (containsNegation x y)) → (∀ (x y : O), (newObject x y) → (givenAsObject y) ∧ (genesisForUs
      x y) ∧ ¬genesisForIt x y) → (∀ (x : O), (firstObject x) → (∃ (y : O), (beingForConsciousness
      x y) ∧ (newObject x y) ∧ (containsNegation x y) ∧ (givenAsObject y) ∧ (genesisForUs x y) ∧
      ¬genesisForIt x y)) := by
  intro O firstObject reducedToKnowing givenAsObject beingForConsciousness newObject containsNegation genesisForUs genesisForIt experience reversal standpoint x first
  obtain ⟨known,y,forIt⟩ := experience x first
  obtain ⟨next,negative⟩ := reversal x y known forIt
  exact ⟨y,forIt,next,negative,standpoint x y next⟩

/-- I, ¶¶100–103, GW 9, 66–67. The house is asserted as what is here in explicit denial of the
tree. Hegel insists that both speakers appeal to the same immediacy and certainty. The
conclusion concerns that appeal as a ground for the exclusive determination of the here. -/
theorem theSameAssuranceOfSeeing :
    ∀ (I D : Type) (seesHere assures : I → D → Prop) (warrantedBySight holdsAsHere : D → Prop)
      (tree house : D), (∃ (i : I), (seesHere i tree) ∧ (assures i tree)) → (∃ (j : I), (seesHere
      j house) ∧ (assures j house)) → (∀ (i : I) (d : D), (seesHere i d) → (assures i d) →
      (warrantedBySight d)) → ((holdsAsHere house) → ¬holdsAsHere tree) → (warrantedBySight tree)
      ∧ (warrantedBySight house) ∧ ¬(∀ (d : D), (warrantedBySight d) → (holdsAsHere d)) := by
  intro I D seesHere assures warrantedBySight holdsAsHere tree house first second appeal excludes
  obtain ⟨i,saw,said⟩ := first
  obtain ⟨j,sawAgain,saidAgain⟩ := second
  have a := appeal i tree saw said
  have b := appeal j house sawAgain saidAgain
  exact ⟨a,b,fun all => excludes (all house b) (all tree a)⟩

/-- I, ¶¶103–107, GW 9, 66–68. Hegel has us enter the very time and place of the certainty in
question. The two negations occur in pointing itself. The movement back to the first
assertion, now understood as a result, is an explicit premise about this movement. -/
theorem theNowAsShownAndAsHavingBeen :
    ∀ (A : Type) (pointsToNow claimsBeing showsAsPast cancelsFirst deniesPastAsBeing returnsToNow
      reflected : A → Prop), (∀ (a : A), (pointsToNow a) → (claimsBeing a) ∧ (showsAsPast a)) → (∀
      (a : A), (claimsBeing a) → (showsAsPast a) → (cancelsFirst a)) → (∀ (a : A), (showsAsPast a)
      → (deniesPastAsBeing a)) → (∀ (a : A), (cancelsFirst a) → (deniesPastAsBeing a) →
      (returnsToNow a)) → (∀ (a : A), (returnsToNow a) → (cancelsFirst a) → (reflected a)) → (∀ (a
      : A), (pointsToNow a) → (showsAsPast a) ∧ (cancelsFirst a) ∧ (deniesPastAsBeing a) ∧
      (returnsToNow a) ∧ (reflected a)) := by
  intro A pointsToNow claimsBeing showsAsPast cancelsFirst deniesPastAsBeing returnsToNow reflected indicating passing noLonger doubleNegation result a act
  obtain ⟨isNow,was⟩ := indicating a act
  have first := passing a isNow was
  have second := noLonger a was
  have back := doubleNegation a first second
  exact ⟨was,first,second,back,result a back first⟩

/-- I, ¶108, GW 9, 68. The point intended in showing gives way to a movement through many
heres. Hegel names front and back, above and below, right and left. He then repeats the
determination within the above itself. -/
theorem theHereContainsOtherHeres :
    ∀ (H : Type) (upper lower contains : H → H → Prop) (held : H → Prop) (h : H), (held h) → (∀ (a
      : H), (held a) → (∃ (u d : H), (upper a u) ∧ (lower a d) ∧ u ≠ d)) → (∀ (a u : H), (upper a
      u) → (contains a u) ∧ (held u)) → (∀ (a d : H), (lower a d) → (contains a d)) → (∃ (u d :
      H), u ≠ d ∧ (contains h u) ∧ (contains h d) ∧ (∃ (p q : H), p ≠ q ∧ (contains u p) ∧
      (contains u q))) := by
  intro H upper lower contains held h shown sides above below
  obtain ⟨u,d,up,down,different⟩ := sides h shown
  obtain ⟨top,hold⟩ := above h u up
  obtain ⟨p,q,upAgain,downAgain,distinct⟩ := sides u hold
  exact ⟨u,d,different,top,below h d down,p,q,distinct,(above u p upAgain).1,below u q downAgain⟩

/-- I, ¶107, GW 9, 68. The day is Hegel's example of one now that is many nows. He repeats the
point within an hour. Two distinct members suffice to exhibit a plurality at each level. The
inference uses temporal inclusion across these levels. -/
theorem theManyNowsWithinTheDay :
    ∀ (N : Type) (within : N → N → Prop) (hour minute : N → Prop) (day : N), (∃ (h k : N), (hour
      h) ∧ (hour k) ∧ h ≠ k ∧ (within h day) ∧ (within k day)) → (∀ (h : N), (hour h) → (∃ (m n :
      N), (minute m) ∧ (minute n) ∧ m ≠ n ∧ (within m h) ∧ (within n h))) → (∀ (m h : N), (within
      m h) → (within h day) → (within m day)) → (∃ (h k : N), (hour h) ∧ (hour k) ∧ h ≠ k ∧
      (within h day) ∧ (within k day) ∧ (∃ (m n : N), (minute m) ∧ (minute n) ∧ m ≠ n ∧ (within m
      h) ∧ (within n h) ∧ (within m day) ∧ (within n day))) := by
  intro N within hour minute day hours minutes inclusion
  obtain ⟨h,k,a,b,different,first,second⟩ := hours
  obtain ⟨m,n,u,v,distinct,left,right⟩ := minutes h a
  exact ⟨h,k,a,b,different,first,second,m,n,u,v,distinct,left,right,inclusion m h left first,inclusion n h right first⟩

/-- I, ¶¶108–110, GW 9, 68–70. Hegel remarks that this sheet here is quite another than the
one above. The description is taken only for what it says. He then returns to the movement of
showing a here and ends with the transition from sense-certainty to perception. -/
theorem sayingAndShowingThisSheetOfPaper :
    ∀ (P H : Type) (paper calledThisSheet perceived : P → Prop) (shownHere : P → H → Prop)
      (contains : H → H → Prop) (universalHere : H → Prop) (first second : P), (paper first) →
      (paper second) → first ≠ second → (∀ (p : P), (paper p) → (calledThisSheet p)) → (∀ (p : P)
      (h : H), (shownHere p h) → (∃ (x y : H), x ≠ y ∧ (contains h x) ∧ (contains h y))) → (∀ (h x
      y : H), x ≠ y → (contains h x) → (contains h y) → (universalHere h)) → (∀ (p : P) (h : H),
      (shownHere p h) → (universalHere h) → (perceived p)) → (∃ (h : H), (shownHere first h)) →
      (calledThisSheet first) ∧ (calledThisSheet second) ∧ ¬(∀ (p : P), (calledThisSheet p) → p =
      first) ∧ (∃ (h : H), (shownHere first h) ∧ (universalHere h)) ∧ (perceived first) := by
  intro P H paper calledThisSheet perceived shownHere contains universalHere first second sheet earlier different phrase showing unity takes offered
  obtain ⟨h,points⟩ := offered
  obtain ⟨x,y,distinct,one,another⟩ := showing first h points
  have here := unity h x y distinct one another
  have other := phrase second earlier
  exact ⟨phrase first sheet,other,fun all => different (all second other).symm,⟨h,points,here⟩,takes first h points here⟩

end PhilosophyLean.Spirit.Exposition

namespace PhilosophyLean.Spirit.Perception

/-! 第二章。性质在同一个这里的共存，知觉者的归属判断与物的规定性。 -/

/-- II, ¶111, GW 9, 71. In the emergence of the universal as the principle of perception,
Hegel identifies perceiving with the movement of pointing and the object with that movement
taken as simple. The biconditional gives the shared content of the two descriptions at the
level of their moments. -/
theorem theMomentsOfPerceivingAndItsObject :
    ∀ (A O M : Type) (objectOf : A → O → Prop) (shown unfolds : A → M → Prop) (collected : O → M →
      Prop), (∀ (a : A) (m : M), (unfolds a m) ↔ (shown a m)) → (∀ (a : A) (o : O), (objectOf a o)
      → (∀ (m : M), (collected o m) ↔ (shown a m))) → (∀ (a : A) (o : O), (objectOf a o) → (∀ (m :
      M), (unfolds a m) ↔ (collected o m))) := by
  intro A O M objectOf shown unfolds collected movement unity a o together m
  exact (movement a m).trans (unity a o together m).symm

/-- II, ¶¶112–113, GW 9, 71–72. Hegel's double sense of sublating is both negating and
keeping. He locates the emergence of a determinate property in this universal immediacy as it
expresses mediation. A property in the fuller account requires the distinction of the one and
the also. -/
theorem theSensibleInTheSublatedThis :
    ∀ (S R : Type) (negatesThis preservesImmediacy preservesAsSingular sensibleUniversal : R → S →
      Prop) (sublation : R → S → Prop), (∀ (r : R) (s : S), (sublation r s) → (negatesThis r s) ∧
      (preservesImmediacy r s)) → (∀ (r : R) (s : S), (negatesThis r s) → ¬preservesAsSingular r
      s) → (∀ (r : R) (s : S), (preservesImmediacy r s) → (negatesThis r s) → (sensibleUniversal r
      s)) → (∀ (r : R), (∃ (s : S), (sublation r s)) → (∃ (s : S), (preservesImmediacy r s) ∧
      ¬preservesAsSingular r s ∧ (sensibleUniversal r s))) := by
  intro S R negatesThis preservesImmediacy preservesAsSingular sensibleUniversal sublation both negation mediation r event
  obtain ⟨s,raised⟩ := event
  obtain ⟨removed,kept⟩ := both r s raised
  exact ⟨s,kept,negation r s removed,mediation r s kept removed⟩

/-- II, ¶113, GW 9, 72. Hegel describes the properties as interpenetrating without altering
one another. The premise that each is everywhere in the same here is taken from his
description of the salt. The conclusion concerns their joint presence in his sense of here. -/
theorem thePropertiesThroughoutThisSalt :
    ∀ (H P : Type) (withinSalt : H → Prop) (atHere : H → P → Prop) (propertyOfSalt : P → Prop)
      (white sharp cubic weight : P), (propertyOfSalt white) → (propertyOfSalt sharp) →
      (propertyOfSalt cubic) → (propertyOfSalt weight) → (∀ (p : P), (propertyOfSalt p) → (∀ (h :
      H), (withinSalt h) → (atHere h p))) → (∀ (h : H), (withinSalt h) → (atHere h white) ∧
      (atHere h sharp) ∧ (atHere h cubic) ∧ (atHere h weight)) := by
  intro H P withinSalt atHere propertyOfSalt white sharp cubic weight color taste form heaviness throughout h here
  exact ⟨throughout white color h here,throughout sharp taste h here,throughout cubic form h here,throughout weight heaviness h here⟩

/-- II, ¶¶113–115, 120, GW 9, 72–73, 76. The relation of white to sharp comes from paragraph
113. The exclusion in the one is developed in paragraphs 114 and 115. White in opposition to
black is named in paragraph 120. The application makes explicit that exclusion is taken in the
same respect throughout this here. -/
theorem whitenessSharpnessAndTheExclusionOfBlack :
    ∀ (H P : Type) (withinSalt : H → Prop) (atHere : H → P → Prop) (propertyOfSalt : P → Prop)
      (opposed : P → P → Prop) (white sharp cubic weight black : P), (propertyOfSalt white) →
      (propertyOfSalt sharp) → (propertyOfSalt cubic) → (propertyOfSalt weight) → (∀ (p : P),
      (propertyOfSalt p) → (∀ (h : H), (withinSalt h) → (atHere h p))) → (∀ (h : H) (p q : P),
      (withinSalt h) → (atHere h p) → (opposed p q) → ¬atHere h q) → (opposed white black) → (∀ (h
      : H), (withinSalt h) → (atHere h white) ∧ (atHere h sharp) ∧ (atHere h cubic) ∧ (atHere h
      weight) ∧ ¬opposed white sharp ∧ ¬atHere h black) := by
  intro H P withinSalt atHere propertyOfSalt opposed white sharp cubic weight black color taste form heaviness throughout excludes colorContrast h here
  obtain ⟨w,s,c,d⟩ := thePropertiesThroughoutThisSalt H P withinSalt atHere propertyOfSalt white sharp cubic weight color taste form heaviness throughout h here
  obtain ⟨apart,absent⟩ := theAlsoAndTheExcludingOne P (atHere h) opposed white sharp black (fun p q => excludes h p q here) w s colorContrast
  exact ⟨w,s,c,d,apart,absent⟩

/-- II, ¶¶118–119, GW 9, 75–76. In trying to hold fast to the unity of the thing,
consciousness takes itself to be the general medium in which these properties fall apart. This
is the move of paragraph 119. Paragraph 120 reconsiders the source of their determinacy. -/
theorem eyeTongueAndTouch :
    ∀ (S P : Type) (presentTo : P → S → Prop) (separatedInPerceiver : P → P → Prop)
      (perceiverAsMedium thingKeptOne : P → P → P → Prop) (eye tongue touch : S) (white sharp
      cubic : P), (presentTo white eye) → (presentTo sharp tongue) → (presentTo cubic touch) → eye
      ≠ tongue → eye ≠ touch → tongue ≠ touch → (∀ (p q : P) (s t : S), (presentTo p s) →
      (presentTo q t) → s ≠ t → (separatedInPerceiver p q)) → (∀ (p q r : P),
      (separatedInPerceiver p q) → (separatedInPerceiver p r) → (separatedInPerceiver q r) →
      (perceiverAsMedium p q r)) → (∀ (p q r : P), (perceiverAsMedium p q r) → (thingKeptOne p q
      r)) → (perceiverAsMedium white sharp cubic) ∧ (thingKeptOne white sharp cubic) := by
  intro S P presentTo separatedInPerceiver perceiverAsMedium thingKeptOne eye tongue touch white sharp cubic sees tastes feels visual other tactile separates medium holds
  have first := separates white sharp eye tongue sees tastes visual
  have second := separates white cubic eye touch sees feels other
  have third := separates sharp cubic tongue touch tastes feels tactile
  have gathers := medium white sharp cubic first second third
  exact ⟨gathers,holds white sharp cubic gathers⟩

/-- II, ¶¶120–122, GW 9, 76–77. Hegel now attributes plurality to the thing. He explicitly
requires that a property be the thing's own and that determinacy involve several distinct
properties. In the next turn consciousness takes on their unification and introduces the
qualification in so far as. -/
theorem theThingExcludesThroughItsDeterminacy :
    ∀ (T P : Type) (one : T → Prop) (excludes : T → T → Prop) (own : T → P → Prop) (distinguishes
      : P → T → T → Prop), (∀ (t : T), (one t)) → (∀ (x y : T), (excludes x y) → (∃ (p : P), (own
      x p) ∧ (distinguishes p x y))) → (∀ (x : T) (p : P), (own x p) → (∃ (q : P), (own x q) ∧ q ≠
      p)) → (∀ (x y : T), (excludes x y) → (one x) ∧ (one y) ∧ (∃ (p q : P), (own x p) ∧ (own x q)
      ∧ p ≠ q ∧ (distinguishes p x y))) := by
  intro T P one excludes own distinguishes shared character many x y apart
  obtain ⟨p,basic,special⟩ := character x y apart
  obtain ⟨q,other,different⟩ := many x p basic
  exact ⟨shared x,shared y,p,q,basic,other,Ne.symm different,special⟩

/-- II, ¶¶123–126, GW 9, 77–78. The attempt to distribute the conflict between separate things
leaves each with its own distinguishing character. In paragraph 125 Hegel explicitly construes
the self-subsistence of the one as excluding relation to others. The negative conclusion
depends on that construal. -/
theorem thePropertyOnWhichIndependenceFounders :
    ∀ (T P : Type) (character : T → P → Prop) (opposesBy relatesBy : T → T → P → Prop)
      (independent : T → Prop), (∀ (x : T) (p : P), (character x p) → (∃ (y : T), x ≠ y ∧
      (opposesBy x y p))) → (∀ (x y : T) (p : P), (opposesBy x y p) → (relatesBy x y p)) → (∀ (x y
      : T) (p : P), (independent x) → x ≠ y → ¬relatesBy x y p) → (∀ (x : T) (p : P), (character x
      p) → (∃ (y : T), x ≠ y ∧ (opposesBy x y p) ∧ (relatesBy x y p)) ∧ ¬independent x) := by
  intro T P character opposesBy relatesBy independent difference connection alone x p own
  obtain ⟨y,other,opposition⟩ := difference x p own
  have relation := connection x y p opposition
  exact ⟨⟨y,other,opposition,relation⟩,fun h => alone x y p h other relation⟩

/-- II, ¶¶124, 127–128, GW 9, 77–79. Paragraph 124 leaves the thing with two qualifications of
unequal value. That their distinction survives only in words when the inessential is itself
necessary is a substantive premise from paragraph 127. The conclusion follows its effect on
the final in so far as in paragraph 128. -/
theorem theNecessaryButInessentialManifold :
    ∀ (T D : Type) (furtherManifold necessary calledInessential canBeAbsent merelyVerbal : T → D →
      Prop) (lastQualification : T → Prop), (∀ (t : T) (d : D), (furtherManifold t d) → (necessary
      t d) ∧ (calledInessential t d)) → (∀ (t : T) (d : D), (necessary t d) → ¬canBeAbsent t d) →
      (∀ (t : T) (d : D), (furtherManifold t d) → (calledInessential t d) → (necessary t d) →
      (merelyVerbal t d)) → (∀ (t : T) (d : D), (merelyVerbal t d) → ¬lastQualification t) → (∀ (t
      : T), (∃ (d : D), (furtherManifold t d)) → (∃ (d : D), (calledInessential t d) ∧
      ¬canBeAbsent t d ∧ (merelyVerbal t d)) ∧ ¬lastQualification t) := by
  intro T D furtherManifold necessary calledInessential canBeAbsent merelyVerbal lastQualification assignment cannotLack inWords losesGround t manifold
  obtain ⟨d,further⟩ := manifold
  obtain ⟨needed,name⟩ := assignment t d further
  have distinction := inWords t d further name needed
  exact ⟨⟨d,name,cannotLack t d needed,distinction⟩,losesGround t d distinction⟩

/-- II, ¶¶128–130, GW 9, 79–80. The final qualification in so far as would assign being for
itself and being for another to different respects. Paragraph 128 places them in the same
respect. The passage to the unconditioned universal in paragraph 129 enters as a further
premise concerning the unity of these moments. -/
theorem forItselfInBeingForAnother :
    ∀ (T R : Type) (forItself forAnother : T → R → Prop) (inUnity unconditioned : T → Prop), (∀ (t
      : T) (r : R), (forItself t r) → (forAnother t r)) → (∀ (t : T) (r : R), (forAnother t r) →
      (forItself t r)) → (∀ (t : T) (r : R), (forItself t r) → (forAnother t r) → (inUnity t)) →
      (∀ (t : T), (inUnity t) → (unconditioned t)) → (∀ (t : T) (r : R), (forItself t r) ∨
      (forAnother t r) → (forItself t r) ∧ (forAnother t r) ∧ (inUnity t) ∧ (unconditioned t)) := by
  intro T R forItself forAnother inUnity unconditioned outward inward together universal t r either
  have both : forItself t r ∧ forAnother t r := by
    cases either with
    | inl own => exact ⟨own,outward t r own⟩
    | inr other => exact ⟨inward t r other,other⟩
  have unity := together t r both.1 both.2
  exact ⟨both.1,both.2,unity,universal t unity⟩

end PhilosophyLean.Spirit.Perception

namespace PhilosophyLean.Spirit.Force

/-! 第三章。无条件的普遍者，力的表现与相互激发，现象同内在。 -/

/-- III, ¶¶132–134, GW 9, 82–83. Understanding first has the result as an object. Hegel then
asks what the result already contains in itself. The unity of the opposed moments first looks
like a feature of form alone. Paragraph 134 explicitly considers an attempted exception on the
side of content. -/
theorem theUnconditionedUniversalAsContent :
    ∀ (C F : Type) (content : C → Prop) (particularMode : C → F → Prop) (beingForSelf
      beingForAnother united : F → Prop) (returnsToUniversal : C → Prop), (∀ (c : C), (content c)
      → (∃ (f : F), (particularMode c f) ∧ (beingForSelf f) ∧ (beingForAnother f))) → (∀ (f : F),
      (beingForSelf f) → (beingForAnother f) → (united f)) → (∀ (c : C) (f : F), (particularMode c
      f) → (united f) → (returnsToUniversal c)) → (∀ (c : C), (content c) → (returnsToUniversal
      c)) ∧ ¬(∃ (c : C), (content c) ∧ ¬returnsToUniversal c) := by
  intro C F content particularMode beingForSelf beingForAnother united returnsToUniversal modes essence returnTo
  have every : ∀ c, content c → returnsToUniversal c := by
    intro c given
    obtain ⟨f,mode,own,other⟩ := modes c given
    exact returnTo c f mode (essence f own other)
  refine ⟨every,?_⟩
  rintro ⟨c,given,outside⟩
  exact outside (every c given)

/-- III, ¶¶135–136, GW 9, 83–85. The one of perception and the medium of many matters appear
as sides passing into each other. The transitions run from unity to unfolding and from
unfolding to reduction. The same manifold enters both. -/
theorem theMediumAndTheReflectedOne :
    ∀ (F M : Type) (mediumOf spreadOf broughtIntoOne reducedToUnity : F → M → Prop) (issuesIn
      returnsTo : F → M → Prop) (movementOfForce : F → Prop), (∀ (f : F) (m : M), (mediumOf f m) →
      (spreadOf f m) ∧ (broughtIntoOne f m)) → (∀ (f : F) (m : M), (spreadOf f m) →
      (broughtIntoOne f m) → (reducedToUnity f m)) → (∀ (f : F) (m : M), (reducedToUnity f m) →
      (mediumOf f m) → (issuesIn f m)) → (∀ (f : F) (m : M), (spreadOf f m) → (reducedToUnity f m)
      → (returnsTo f m)) → (∀ (f : F) (m : M), (issuesIn f m) → (returnsTo f m) → (movementOfForce
      f)) → (∀ (f : F), (∃ (m : M), (mediumOf f m)) → (∃ (m : M), (spreadOf f m) ∧ (reducedToUnity
      f m) ∧ (issuesIn f m) ∧ (returnsTo f m)) ∧ (movementOfForce f)) := by
  intro F M mediumOf spreadOf broughtIntoOne reducedToUnity issuesIn returnsTo movementOfForce expansion reduction outward inward force f origin
  obtain ⟨m,medium⟩ := origin
  obtain ⟨many,one⟩ := expansion f m medium
  have reduced := reduction f m many one
  have out := outward f m reduced medium
  have back := inward f m many reduced
  exact ⟨⟨m,many,reduced,out,back⟩,force f m out back⟩

/-- III, ¶136, GW 9, 83–85. Hegel distinguishes expression from force proper and immediately
adds that force must express itself and is within itself in expression. At this point we still
have the concept of force. The following movement concerns how its moments acquire and lose
separate subsistence. -/
theorem forceInItsExpression :
    ∀ (F E : Type) (withdrawn : F → Prop) (expressionOf remainsWithin spreadingOfMatters : E → F →
      Prop), (∀ (f : F), (withdrawn f) → (∃ (e : E), (expressionOf e f))) → (∀ (e : E) (f : F),
      (expressionOf e f) → (spreadingOfMatters e f) ∧ (remainsWithin e f)) → (∀ (f : F),
      (withdrawn f) → (∃ (e : E), (expressionOf e f) ∧ (spreadingOfMatters e f) ∧ (remainsWithin e
      f))) ∧ ¬(∃ (f : F), (withdrawn f) ∧ (∀ (e : E), ¬expressionOf e f)) := by
  intro F E withdrawn expressionOf remainsWithin spreadingOfMatters mustExpress twoMoments
  constructor
  · intro f inward
    obtain ⟨e,shows⟩ := mustExpress f inward
    exact ⟨e,shows,twoMoments e f shows⟩
  · rintro ⟨f,inward,none⟩
    obtain ⟨e,shows⟩ := mustExpress f inward
    exact none e shows

/-- III, ¶137, GW 9, 85. Hegel tracks what seems to approach force from outside. Both the
medium of the matters and the unity that cancels their separate subsistence initially take
this form. The two necessities, expression and unity, belong to force itself. -/
theorem theTwoSolicitations :
    ∀ (F : Type) (initiallyOne mediumAppearsOther mustExpress solicitedToExpress becomesMedium
      oneAppearsOther mustBeOne solicitedToReturn returnsWithin : F → Prop), (∀ (f : F),
      (initiallyOne f) → (mediumAppearsOther f) ∧ (mustExpress f)) → (∀ (f : F),
      (mediumAppearsOther f) → (mustExpress f) → (solicitedToExpress f) ∧ (becomesMedium f)) → (∀
      (f : F), (becomesMedium f) → (oneAppearsOther f) ∧ (mustBeOne f)) → (∀ (f : F),
      (oneAppearsOther f) → (mustBeOne f) → (solicitedToReturn f) ∧ (returnsWithin f)) → (∀ (f :
      F), (initiallyOne f) → (solicitedToExpress f) ∧ (becomesMedium f) ∧ (oneAppearsOther f) ∧
      (solicitedToReturn f) ∧ (returnsWithin f)) := by
  intro F initiallyOne mediumAppearsOther mustExpress solicitedToExpress becomesMedium oneAppearsOther mustBeOne solicitedToReturn returnsWithin first expands second contracts f initial
  obtain ⟨appears,required⟩ := first f initial
  obtain ⟨out,medium⟩ := expands f appears required
  obtain ⟨other,unity⟩ := second f medium
  obtain ⟨back,inward⟩ := contracts f other unity
  exact ⟨out,medium,other,back,inward⟩

/-- III, ¶¶137–138, GW 9, 85–86. Hegel identifies the supposed other as itself force by the
alternation of these two forms. He distinguishes two forces with the same concept. Their
appearance as completely self-subsistent is the next matter to be examined. -/
theorem theOtherIsItselfForce :
    ∀ (F : Type) (solicitsExpression solicitsReturn : F → F → Prop) (asMedium asOne formsPass
      force : F → Prop), (∀ (x y : F), (solicitsExpression y x) → (asMedium y)) → (∀ (x y : F),
      (solicitsReturn y x) → (asOne y)) → (∀ (y : F), (asMedium y) → (asOne y) → (formsPass y) →
      (force y)) → (∀ (x y : F), (force x) → x ≠ y → (solicitsExpression y x) → (solicitsReturn y
      x) → (formsPass y) → (force y) ∧ (∃ (a b : F), a ≠ b ∧ (force a) ∧ (force b))) := by
  intro F solicitsExpression solicitsReturn asMedium asOne formsPass force outward inward nature x y one distinct opens gathers passing
  have another := nature y (outward x y opens) (inward x y gathers) passing
  exact ⟨another,x,y,distinct,one,another⟩

/-- III, ¶¶138–139, GW 9, 85–86. In Hegel's example what appears as the medium is a medium
only through the force driven back into itself. This force makes the former a medium and so is
itself soliciting. The premise about receiving a role is the ground for the exchange in this
particular movement. -/
theorem solicitedToSolicit :
    ∀ (F : Type) (solicits givenRoleBy : F → F → Prop), (∀ (x y : F), (solicits x y) →
      (givenRoleBy x y)) → (∀ (x y : F), (givenRoleBy x y) → (solicits y x)) → (∀ (x y : F),
      (solicits x y) → (givenRoleBy x y) ∧ (solicits y x) ∧ (givenRoleBy y x)) := by
  intro F solicits givenRoleBy depends gives x y first
  have fromOther := depends x y first
  have reverse := gives x y fromOther
  exact ⟨fromOther,reverse,depends y x reverse⟩

/-- III, ¶¶139–140, 148, GW 9, 86–87, 90–91. Hegel first describes how the soliciting force
appears as medium. He then distinguishes what is seen in the movement from the identity of the
differences of form and content for us. The result concerns each partner in its successive
determinations within the exchange. -/
theorem formAndContentInThePlayOfForces :
    ∀ (F : Type) (solicits givenRoleBy : F → F → Prop) (active passive withdrawn medium : F → F →
      Prop), (∀ (x y : F), (solicits x y) → (givenRoleBy x y)) → (∀ (x y : F), (givenRoleBy x y) →
      (solicits y x)) → (∀ (x y : F), (solicits x y) → (active x y) ∧ (passive y x)) → (∀ (x y :
      F), (active x y) → (withdrawn x y)) → (∀ (x y : F), (passive x y) → (medium x y)) → (∀ (x y
      : F), (solicits x y) → ((withdrawn x y) ∧ (medium y x)) ∧ ((withdrawn y x) ∧ (medium x y))) := by
  intro F solicits givenRoleBy active passive withdrawn medium depends gives form negative spread x y first
  have reverse := (solicitedToSolicit F solicits givenRoleBy depends gives x y first).2.1
  obtain ⟨acts,receives⟩ := form x y first
  obtain ⟨actsAgain,receivesAgain⟩ := form y x reverse
  exact ⟨⟨negative x y acts,spread y x receives⟩,negative y x actsAgain,spread x y receivesAgain⟩

/-- III, ¶¶139–141, GW 9, 86–87. Paragraph 141 strengthens the account of the exchanged roles.
Hegel extends dependence to what the forces themselves are. This extension appears as a
separate premise. It underlies his rejection of fixed extremes sending out only an external
property to meet. -/
theorem theForcesAreWhatTheyAreInContact :
    ∀ (F D : Type) (solicits givenRoleBy : F → F → Prop) (essential heldApart : F → D → Prop)
      (through : F → F → D → Prop), (∀ (x y : F), (solicits x y) → (givenRoleBy x y)) → (∀ (x y :
      F), (givenRoleBy x y) → (solicits y x)) → (∀ (x y : F) (d : D), (givenRoleBy x y) →
      (essential x d) → (through x y d)) → (∀ (x y : F) (d : D), (through x y d) → ¬heldApart x d)
      → (∀ (x y : F), (solicits x y) → ¬(∃ (d : D), (essential x d) ∧ (heldApart x d)) ∧ ¬(∃ (d :
      D), (essential y d) ∧ (heldApart y d))) := by
  intro F D solicits givenRoleBy essential heldApart through depends gives contact inseparable x y first
  obtain ⟨a,_,b⟩ := solicitedToSolicit F solicits givenRoleBy depends gives x y first
  have neither : ∀ u v, givenRoleBy u v → ¬∃ d, essential u d ∧ heldApart u d := by
    rintro u v role ⟨d,what,apart⟩
    exact inseparable u v d (contact u v d role what) apart
  exact ⟨neither x y a,neither y x b⟩

/-- III, ¶¶144–146, GW 9, 89–90. Hegel says the result here is the same as that of a sighted
person in pure darkness or in pure light. His account locates the reason in the emptiness of
the inner as first determined. He suspends judgment on any supposed limitation of reason. -/
theorem theEmptyBeyond :
    ∀ (I D : Type) (mereBeyond empty : I → Prop) (determinateContent knownIn : I → D → Prop), (∀
      (i : I), (mereBeyond i) → (empty i)) → (∀ (i : I) (d : D), (empty i) → ¬determinateContent i
      d) → (∀ (i : I) (d : D), (knownIn i d) → (determinateContent i d)) → (∀ (i : I), (mereBeyond
      i) → ¬(∃ (d : D), (knownIn i d))) := by
  intro I D mereBeyond empty determinateContent knownIn beyond void knowledge i first
  rintro ⟨d,known⟩
  exact void i d (beyond i first) (knowledge i d known)

/-- III, ¶¶143–148, GW 9, 88–91. The play of forces is the middle term between understanding
and the inner. The qualification appearance as appearance refers to the sensible and perceived
world as sublated. Hegel distinguishes this from taking it as the immediate reality of sense-
certainty. -/
theorem appearanceFillsTheInner :
    ∀ (I A : Type) (inner : I → Prop) (arisesFrom mediatedBy filledBy : I → A → Prop)
      (appearanceAsAppearance : A → Prop), (∀ (i : I), (inner i) → (∃ (a : A), (arisesFrom i a) ∧
      (appearanceAsAppearance a))) → (∀ (i : I) (a : A), (arisesFrom i a) → (mediatedBy i a)) → (∀
      (i : I) (a : A), (mediatedBy i a) → (appearanceAsAppearance a) → (filledBy i a)) → (∀ (i :
      I), (inner i) → (∃ (a : A), (appearanceAsAppearance a) ∧ (arisesFrom i a) ∧ (mediatedBy i a)
      ∧ (filledBy i a))) := by
  intro I A inner arisesFrom mediatedBy filledBy appearanceAsAppearance origin middle content i inside
  obtain ⟨a,born,appearance⟩ := origin i inside
  have link := middle i a born
  exact ⟨a,appearance,born,link,content i a link appearance⟩

end PhilosophyLean.Spirit.Force

namespace PhilosophyLean.RightDevelopment.Choice

/-- §§12–13, first printing, pp. 23–24. Section 12 locates indeterminacy both in the
multiplicity of drives and in the many objects and modes of satisfaction of each. The relation
to a possible satisfaction leaves its achievement open. -/
theorem resolvingTheDoubleIndeterminacy :
    ∀ (W D O M : Type) (actualWill resolves : W → Prop) (takesUp : W → D → Prop) (settles : W → D
      → O → M → Prop) (satisfies : D → O → M → Prop), (∀ (w : W), (actualWill w) → (resolves w)) →
      (∀ (w : W), (resolves w) → (∃ (d : D), (takesUp w d) ∧ (∃ (o : O) (m : M), (settles w d o
      m)))) → (∀ (w : W) (d : D) (o : O) (m : M), (settles w d o m) → (satisfies d o m)) → ∀ (w :
      W), (actualWill w) → (∃ (d : D) (o : O) (m : M), (takesUp w d) ∧ (satisfies d o m) ∧
      (settles w d o m)) := by
  intro W D O M actualWill resolves takesUp settles satisfies decide specify fitting w actual
  obtain ⟨d,drive,o,m,chosen⟩ := specify w (decide w actual)
  exact ⟨d,o,m,drive,fitting w d o m chosen,chosen⟩

/-- §16, first printing, p. 26. In §16 the will may relinquish a choice and go beyond any
substitute indefinitely. The induction concerns each replacement in the sequence. The premise
about replacement records why Hegel still calls every such content finite. -/
theorem replacingAnyChosenContent :
    ∀ (C : Type) (given finiteContent : C → Prop) (replaces : C → C → Prop) (chosen : Nat → C),
      (given ((chosen 0))) → (∀ (n : Nat), (replaces ((chosen n)) ((chosen (n + 1))))) → (∀ (x y :
      C), (given x) → (replaces x y) → (given y)) → (∀ (x : C), (given x) → (finiteContent x)) → ∀
      (n : Nat), (given ((chosen n))) ∧ (finiteContent ((chosen n))) := by
  intro C given finiteContent replaces chosen first steps stays limit n
  have each : ∀ k, given (chosen k) := by
    intro k
    induction k with
    | zero => exact first
    | succ k ih => exact stays _ _ ih (steps k)
  exact ⟨each n,limit _ (each n)⟩

/-- §§14–15, first printing, pp. 24–25. Section 14 says that the I is bound to content, though
not to this or that particular one. The dependence and the freedom to abstract belong equally
to arbitrary choice in §15. -/
theorem dependenceInChoosing :
    ∀ (D C : Type) (decision : D → Prop) (chooses : D → C → Prop) (given mayRelinquish : C →
      Prop), (∀ (d : D), (decision d) → (∃ (x : C), (chooses d x) ∧ (given x))) → (∀ (x : C),
      (given x) → (mayRelinquish x)) → ∀ (d : D), (decision d) → (∃ (x : C), (chooses d x) ∧
      (given x) ∧ (mayRelinquish x)) ∧ ¬(∀ (x : C), (chooses d x) → ¬given x) := by
  intro D C decision chooses given mayRelinquish depends withdraw d choice
  obtain ⟨x,taken,material⟩ := depends d choice
  exact ⟨⟨x,taken,material,withdraw x material⟩,fun none => none x taken material⟩

/-- §17, first printing, pp. 26–27. Hegel writes of subordination or sacrifice and then of the
drive's lack of a measure within itself. The argument uses the case of sacrifice. No weights
are assigned to the drives. -/
theorem interferenceOfDrives :
    ∀ (D S : Type) (satisfied yields : D → S → Prop) (x y : D), (∀ (s : S), (satisfied x s) →
      (yields y s)) → (∀ (s : S), (yields y s) → ¬satisfied y s) → ¬(∃ (s : S), (satisfied x s) ∧
      (satisfied y s)) := by
  intro D S satisfied yields x y cost sacrifice
  rintro ⟨s,one,other⟩
  exact sacrifice s (cost s one) other

/-- §§19–20, first printing, pp. 27–28. Section 19 states the demand that drives be grasped as
a rational system. Section 20 describes reflection on drives, means and consequences in
relation to happiness. Refined here denotes only what this external comparison accomplishes. -/
theorem reflectionAndPurification :
    ∀ (D H : Type) (reflected formallyUniversal refined : D → Prop) (comparesWith : D → H → Prop)
      (happiness : H), (∀ (d : D), (reflected d) → (comparesWith d happiness)) → (∀ (d : D),
      (reflected d) → (comparesWith d happiness) → (formallyUniversal d)) → (∀ (d : D),
      (formallyUniversal d) → (refined d)) → ∀ (d : D), (reflected d) → (comparesWith d happiness)
      ∧ (formallyUniversal d) ∧ (refined d) := by
  intro D H reflected formallyUniversal refined comparesWith happiness compare form educate d h
  have related := compare d h
  have universal := form d h related
  exact ⟨related,universal,educate d universal⟩

/-- §§21, 27–29, first printing, pp. 28–29, 33–34. Hegel connects the will's having itself for
its end with the two senses of objectivity in §27. The antecedent about existence is retained
when applying §29. A purpose alone does not supply its fulfillment. -/
theorem rightAsExistenceOfFreeWill :
    ∀ (W S : Type) (free : W → Prop) (systemOf aimsAtActuality existenceOf rightOf : W → S → Prop)
      (w : W) (s : S), (free w) → (systemOf w s) → (∀ (u : W) (x : S), (free u) → (systemOf u x) →
      (aimsAtActuality u x)) → (∀ (u : W) (x : S), (free u) → (existenceOf u x) → (rightOf u x)) →
      (aimsAtActuality w s) ∧ ((existenceOf w s) → (rightOf w s)) := by
  intro W S free systemOf aimsAtActuality existenceOf rightOf w s hw hs purpose right
  exact ⟨purpose w s hw hs,fun actual => right w s hw actual⟩

/-- §32 and remark, first printing, pp. 37–38. In the remark Hegel names property right,
contract and morality. He distinguishes their status in the development of the concept from
the appearance of the moments as shapes in their own right. The historical assertion is his
premise. -/
theorem familyAndItsPresuppositions :
    ∀ (F : Type) (presupposes : F → F → Prop) (priorInConcept earlierAsShape : F → F → Prop)
      (family : F), (∃ (x : F), (presupposes family x) ∧ ¬earlierAsShape x family) → (∀ (x : F),
      (presupposes family x) → (priorInConcept x family)) → (∃ (x : F), (priorInConcept x family)
      ∧ ¬earlierAsShape x family) ∧ ¬(∀ (x : F), (priorInConcept x family) → (earlierAsShape x
      family)) := by
  intro F presupposes priorInConcept earlierAsShape family relation order
  obtain ⟨x,h,n⟩ := relation
  have prior := order x h
  exact ⟨⟨x,prior,n⟩,fun all => n (all x prior)⟩

end PhilosophyLean.RightDevelopment.Choice

namespace PhilosophyLean.RightDevelopment.Personality

/-- §§34–35, 37, first printing, pp. 41–43. Section 34 supplies the determinate purposes of
the particular will. Section 37 keeps particularity in the consciousness of the will as a
whole and explains the scope of formal right with reference to its absence from abstract
personality. -/
theorem particularityOfTheIndividual :
    ∀ (A C : Type) (purpose inConsciousness inAbstractPersonality : A → C → Prop) (a : A), (∃ (x :
      C), (purpose a x)) → (∀ (i : A) (x : C), (purpose i x) → (inConsciousness i x)) → (∀ (i : A)
      (x : C), (purpose i x) → ¬inAbstractPersonality i x) → (∃ (x : C), (inConsciousness a x) ∧
      ¬inAbstractPersonality a x) ∧ ¬(∀ (x : C), (inConsciousness a x) → (inAbstractPersonality a
      x)) := by
  intro A C purpose inConsciousness inAbstractPersonality a actual within outside
  obtain ⟨x,h⟩ := actual
  have here := within a x h
  have beyond := outside a x h
  exact ⟨⟨x,here,beyond⟩,fun all => beyond (all x here)⟩

/-- §§35–36, first printing, pp. 41–42. In §35 the subject knows itself in its finitude as
infinite, universal and free. The remark specifies the self-consciousness in question. The
final step uses the opening of §36. -/
theorem personInFinitude :
    ∀ (A : Type) (finiteIndividual knowsAsFreeI person capacityForRight : A → Prop) (a : A),
      (finiteIndividual a) → (knowsAsFreeI a) → (∀ (i : A), (knowsAsFreeI i) → (person i)) → (∀ (i
      : A), (person i) → (capacityForRight i)) → (finiteIndividual a) ∧ (person a) ∧
      (capacityForRight a) := by
  intro A finiteIndividual knowsAsFreeI person capacityForRight a finite knows subject right
  have p := subject a knows
  exact ⟨finite,p,right a p⟩

/-- §36, first printing, p. 42. Hegel states the command in the singular. To obtain the two
directed relations one applies it to each addressee with the other's personality supplied by
the first clause in the other's case. -/
theorem respectForOtherPersons :
    ∀ (A : Type) (person complies : A → Prop) (respectsAsPerson : A → A → Prop), (∀ (x : A),
      (complies x) → (person x) ∧ (∀ (y : A), (person y) → y ≠ x → (respectsAsPerson x y))) → ∀ (a
      b : A), a ≠ b → (complies a) → (complies b) → (respectsAsPerson a b) ∧ (respectsAsPerson b
      a) := by
  intro A person complies respectsAsPerson command a b different ca cb
  obtain ⟨pa,ra⟩ := command a ca
  obtain ⟨pb,rb⟩ := command b cb
  exact ⟨ra b pb (Ne.symm different),rb a pa different⟩

/-- §38, first printing, p. 43. The last sentence of §38 relates the positive form of a
command to its ultimate content. One prohibition is chosen for the command before considering
the various actions. A violation concerns personality or what follows from it. -/
theorem prohibitionUnderlyingACommand :
    ∀ (C P A : Type) (command : C → Prop) (grounds : P → C → Prop) (requires violates : P → A →
      Prop) (follows : C → A → Prop), (∀ (c : C), (command c) → (∃ (p : P), (grounds p c) ∧ (∀ (a
      : A), (follows c a) → (requires p a)))) → (∀ (p : P) (a : A), (requires p a) → ¬violates p
      a) → ∀ (c : C), (command c) → (∃ (p : P), (grounds p c) ∧ (∀ (a : A), (violates p a) →
      ¬follows c a)) := by
  intro C P A command grounds requires violates follows basis excludes c positive
  obtain ⟨p,ground,content⟩ := basis c positive
  exact ⟨p,ground,fun a offense kept => excludes p a (content a kept) offense⟩

/-- §§37–38, first printing, p. 43. In relation to the richer content of concrete action Hegel
calls this legal determination a permission or authorization. Positive action here denotes
that further determinate content. The constraint of nonviolation is taken from the next
sentence. -/
theorem permissionInRelationToConcreteAction :
    ∀ (A : Type) (positiveAction permitted violatesPersonality requiredByAbstractRight : A →
      Prop), (∀ (a : A), (requiredByAbstractRight a) → ¬positiveAction a) → (∀ (a : A), (permitted
      a) → ¬violatesPersonality a) → ∀ (a : A), (positiveAction a) → (permitted a) →
      ¬requiredByAbstractRight a ∧ ¬violatesPersonality a := by
  intro A positiveAction permitted violatesPersonality requiredByAbstractRight limit safe a positive may
  exact ⟨fun must => limit a must positive,safe a may⟩

/-- §§39, 41–42, first printing, pp. 43–44, 47. Section 39 describes personality giving itself
reality. Section 41 specifies why what makes up the sphere is separable at this stage. The
argument presupposes that the sphere in question is the one proper to immediate personality. -/
theorem externalRealityOfPersonality :
    ∀ (A X : Type) (realized : A → Prop) (sphere separable : A → X → Prop) (external : X → Prop),
      (∀ (a : A), (realized a) → (∃ (x : X), (sphere a x))) → (∀ (a : A) (x : X), (sphere a x) →
      (separable a x) ∧ (external x)) → ∀ (a : A), (realized a) → (∃ (x : X), (sphere a x) ∧
      (separable a x) ∧ (external x)) := by
  intro A X realized sphere separable external need form a actual
  obtain ⟨x,h⟩ := need a actual
  exact ⟨x,h,form a x h⟩

/-- §§40, 71, 74, first printing, pp. 44, 75–76, 78. Section 40 introduces the common will.
Section 74 says one willing comes to decision only insofar as the other is present. The
relinquishing in this argument is confined to this contractual relation. -/
theorem theCommonWillInTransfer :
    ∀ (A X : Type) (transfer givesUp accepts : A → A → X → Prop), (∀ (a b : A) (x : X), (transfer
      a b x) → (givesUp a b x)) → (∀ (a b : A) (x : X), (givesUp a b x) → (accepts b a x)) → ∀ (a
      b : A), (∃ (x : X), (transfer a b x)) → (∃ (x : X), (transfer a b x) ∧ (givesUp a b x) ∧
      (accepts b a x)) := by
  intro A X transfer givesUp accepts alienation together a b existsTransfer
  obtain ⟨x,moved⟩ := existsTransfer
  have relinquish := alienation a b x moved
  exact ⟨x,moved,relinquish,together a b x relinquish⟩

/-- §§40, 75, 81, first printing, pp. 44, 78, 86–87. Hegel's outline in §40 passes from the
common will in contract to the difference within the will. Sections 75 and 81 spell out how
particularity persists in the parties who have jointly posited an identical will. -/
theorem commonWillAndParticularWill :
    ∀ (W : Type) (contractual positedTogether universalInItself particular : W → Prop), (∃ (w :
      W), (contractual w)) → (∀ (w : W), (contractual w) → (positedTogether w) ∧ (particular w)) →
      (∀ (w : W), (contractual w) → ¬universalInItself w) → (∃ (w : W), (positedTogether w) ∧
      (particular w) ∧ ¬universalInItself w) ∧ ¬(∀ (w : W), (positedTogether w) →
      (universalInItself w)) := by
  intro W contractual positedTogether universalInItself particular existsWill form scope
  obtain ⟨w,h⟩ := existsWill
  obtain ⟨both,p⟩ := form w h
  have n := scope w h
  exact ⟨⟨w,both,p,n⟩,fun all => n (all w both)⟩

/-- §40 remark, first printing, pp. 45–46. In criticizing the division of rights Hegel asks
what follows from only a person owing and acquiring a contractual right to performance. He
specifies the object as something external that the person can alienate. -/
theorem performanceDueUnderAContract :
    ∀ (A X : Type) (owes : A → A → X → Prop) (objectOfClaim : A → X → Prop) (alienableBy : X → A →
      Prop) (personOf : X → A → Prop), (∀ (a b : A) (x : X), (owes a b x) → (objectOfClaim b x) ∧
      (alienableBy x a)) → (∀ (x : X) (a : A), (alienableBy x a) → ¬personOf x a) → ∀ (a b : A),
      (∃ (x : X), (owes a b x)) → (∃ (x : X), (owes a b x) ∧ (objectOfClaim b x) ∧ ¬personOf x a) := by
  intro A X owes objectOfClaim alienableBy personOf contract limit a b debt
  obtain ⟨x,h⟩ := debt
  obtain ⟨claim,alienable⟩ := contract a b x h
  exact ⟨x,h,claim,limit x a alienable⟩

end PhilosophyLean.RightDevelopment.Personality

namespace PhilosophyLean.RightDevelopment.Property

variable {A X : Type}

/-- §§41–43, first printing, pp. 47–48. Section 42 calls the immediately external a thing,
unfree, impersonal and without right. The scope of immediate externality comes from §41.
Section 43 considers the further case of something that can become external through the will. -/
theorem thingsAsExternalToThePerson :
    ∀ (X : Type) (immediatelyExternal thing personal bearerOfRight : X → Prop), (∀ (x : X),
      (immediatelyExternal x) → (thing x)) → (∀ (x : X), (thing x) → ¬personal x ∧ ¬bearerOfRight
      x) → ∀ (x : X), (personal x) ∨ (bearerOfRight x) → ¬immediatelyExternal x := by
  intro X immediatelyExternal thing personal bearerOfRight external scope x status h
  obtain ⟨impersonal,without⟩ := scope x (external x h)
  exact status.elim impersonal without

/-- §43 remark, first printing, pp. 48–49. Hegel mentions arts, sciences, sermons and
inventions. Using distinct variables for the ability and its expression records the mediation
through which something inward enters contractual dealings. -/
theorem externalExpressionOfAnAbility :
    ∀ (C X : Type) (inner : C → Prop) (expression : C → X → Prop) (external alienable
      treatedAsThing : X → Prop) (c : C), (inner c) → (∃ (x : X), (expression c x) ∧ (alienable
      x)) → (∀ (a : C) (x : X), (inner a) → (expression a x) → (external x)) → (∀ (x : X),
      (external x) → (alienable x) → (treatedAsThing x)) → (∃ (x : X), (expression c x) ∧
      (external x) ∧ (alienable x) ∧ (treatedAsThing x)) := by
  intro C X inner expression external alienable treatedAsThing c skill work expressed juridical
  obtain ⟨x,h,transfer⟩ := work
  have ext := expressed c x skill h
  exact ⟨x,h,ext,transfer,juridical x ext transfer⟩

/-- §§40, 43, 67, first printing, pp. 46, 48–49, 69–70. The remark to §43 refers the passage
of intellectual property into externality to the treatment of alienation. Section 67 expressly
includes individual productions. The inference to the object of a contractual claim also uses
the close of the remark to §40. -/
theorem particularProductOfSkill :
    ∀ (A X : Type) (product objectOfClaim : A → X → Prop) (alienable personOf : X → A → Prop)
      (owes : A → A → X → Prop) (a b : A), (∃ (x : X), (product a x) ∧ (owes a b x)) → (∀ (i j :
      A) (x : X), (owes i j x) → (objectOfClaim j x) ∧ (alienable x i)) → (∀ (x : X) (i : A),
      (alienable x i) → ¬personOf x i) → (∃ (x : X), (product a x) ∧ (objectOfClaim b x) ∧
      ¬personOf x a) := by
  intro A X product objectOfClaim alienable personOf owes a b work claim keep
  obtain ⟨x,made,owesIt⟩ := work
  obtain ⟨right,give⟩ := claim a b x owesIt
  exact ⟨x,made,right,keep x a give⟩

/-- §§43 remark, 175, first printing, pp. 49, 179. Hegel's statement about Roman law in §43 is
taken as his report. He condemns the assignment there. Section 175 explains his judgment by
the child's freedom in itself. -/
theorem childrenAndTheFathersPossession :
    ∀ (A : Type) (childOf treatedAsOwned : A → A → Prop) (freeInItself : A → Prop) (mayBeOwned : A
      → A → Prop) (c f : A), (childOf c f) → (treatedAsOwned c f) → (∀ (x y : A), (childOf x y) →
      (freeInItself x)) → (∀ (x y : A), (childOf x y) → (freeInItself x) → ¬mayBeOwned x y) →
      (treatedAsOwned c f) ∧ (freeInItself c) ∧ ¬mayBeOwned c f := by
  intro A childOf treatedAsOwned freeInItself mayBeOwned c f child practice freedom right
  have h := freedom c f child
  exact ⟨practice,h,right c f child h⟩

/-- §§45, 49, first printing, pp. 50–51, 54–55. Section 49 lists particular purposes, needs,
choice, talents and external circumstances. The conditional makes explicit how the
reconstruction moves from the place of these particulars to legal contingency at this stage. -/
theorem whatAndHowMuchIsPossessed :
    ∀ (D : Type) (determinesHolding includedInPersonality : D → Prop) (fixedByAbstractRight :
      Prop), (∃ (d : D), (determinesHolding d) ∧ ¬includedInPersonality d) → (fixedByAbstractRight
      → ∀ (d : D), (determinesHolding d) → (includedInPersonality d)) → ¬fixedByAbstractRight := by
  intro D determinesHolding includedInPersonality fixedByAbstractRight dependence needs fixed
  obtain ⟨d,h,outside⟩ := dependence
  exact outside (needs fixed d h)

/-- §46 and remark, first printing, pp. 51–52. The qualification in §46 concerns the nature of
the object. The opening of the remark gives a limit by mentioning uses of elemental objects
that cannot be individualized as private possessions. -/
theorem dissolubleCommunityOfProperty :
    ∀ (A X : Type) (common canBeHeldSeparately dissoluble : X → Prop) (hasShare
      freeToLeaveShareInCommon : A → X → Prop), (∀ (x : X), (common x) → (canBeHeldSeparately x) →
      (dissoluble x)) → (∀ (i : A) (x : X), (dissoluble x) → (hasShare i x) →
      (freeToLeaveShareInCommon i x)) → ∀ (x : X), (common x) → (canBeHeldSeparately x) →
      (dissoluble x) ∧ (∀ (i : A), (hasShare i x) → (freeToLeaveShareInCommon i x)) := by
  intro A X common canBeHeldSeparately dissoluble hasShare freeToLeaveShareInCommon condition choice x shared several
  have can := condition x shared several
  exact ⟨can,fun i part => choice i x can part⟩

/-- §§47–48 and §48 remark, first printing, pp. 52–53. In the remark to §48 Hegel says that
withdrawing is my will and that for another I am present in my body. The qualification about
chains concerns the first claim. -/
theorem violenceDoneToTheBody :
    ∀ (A B : Type) (embodiedIn : A → B → Prop) (canWithdrawInChains : A → Prop) (violenceToBody :
      A → B → Prop) (violenceToPerson : A → A → Prop) (a b : A) (body : B), (embodiedIn a body) →
      (canWithdrawInChains a) → (violenceToBody b body) → (∀ (x y : A) (z : B), (embodiedIn x z) →
      (violenceToBody y z) → (violenceToPerson y x)) → (canWithdrawInChains a) ∧ (violenceToPerson
      b a) := by
  intro A B embodiedIn canWithdrawInChains violenceToBody violenceToPerson a b body here capacity attack person
  exact ⟨capacity,person a b body here attack⟩

/-- §§50–51, first printing, p. 55. Section 50 gives the reason for priority in time. In §51
Hegel calls the absence of an owner a negative condition and also requires that the will take
a recognizable form. The taking here is appropriation by first possession. -/
theorem outwardActOfTakingPossession :
    ∀ (A X : Type) (takes acquires recognizable alreadyOwnedBy : A → X → Prop), (∀ (a : A) (x :
      X), (acquires a x) → (takes a x)) → (∀ (a : A) (x : X), (takes a x) → (recognizable a x) ∧
      ¬(∃ (b : A), (alreadyOwnedBy b x))) → ∀ (a : A) (x : X), (acquires a x) → (recognizable a x)
      ∧ (∀ (b : A), ¬alreadyOwnedBy b x) := by
  intro A X takes acquires recognizable alreadyOwnedBy necessary condition a x acquired
  obtain ⟨seen,none⟩ := condition a x (necessary a x acquired)
  exact ⟨seen,fun b old => none ⟨b,old⟩⟩

/-- §§54–56, first printing, pp. 57–59. Section 56 says formation makes this determination
externally self-subsistent. An occasion of absence makes the temporal implication explicit.
Hegel mentions cultivation and the care of animals as forms of the activity. -/
theorem givingFormToAnObject :
    ∀ (X T : Type) (formed : X → Prop) (persists present : X → T → Prop) (x : X), (formed x) → (∀
      (y : X), (formed y) → (∃ (t : T), (persists y t) ∧ ¬present y t)) → ¬(∀ (t : T), (persists x
      t) → (present x t)) := by
  intro X T formed persists present x work enduring always
  obtain ⟨t,here,away⟩ := enduring x work
  exact away (always t here)

/-- §§48, 57, first printing, pp. 53, 59–60. Section 48 anticipates §57 when it says the body
has to be taken into possession to be a willing organ. In §57 the same process is also
considered as actualizing what the person is in concept. -/
theorem takingPossessionOfOneself :
    ∀ (A C : Type) (cultivated knowsAsFree selfPossession : A → Prop) (potential actualized : A →
      C → Prop) (a : A), (cultivated a) → (knowsAsFree a) → (∀ (i : A), (cultivated i) →
      (knowsAsFree i) → (selfPossession i)) → (∀ (i : A), (selfPossession i) → (∃ (c : C),
      (potential i c) ∧ (actualized i c))) → (selfPossession a) ∧ (∃ (c : C), (potential a c) ∧
      (actualized a c)) := by
  intro A C cultivated knowsAsFree selfPossession potential actualized a practice knows take realize
  have owns := take a practice knows
  exact ⟨owns,realize a owns⟩

/-- §57 remark, first printing, pp. 60–61. The remark expressly includes arbitrary choice in
the standpoint under criticism. It locates the struggle for recognition and subjection in an
earlier appearance of spirit, referring the reader to the Phenomenology and the Encyclopaedia. -/
theorem theStandpointOfClaimsForSlavery :
    ∀ (R : Type) (plea treatsAsNaturalOnly givesGroundInRight : R → Prop) (consent : R), (plea
      consent) → (∀ (r : R), (plea r) → (treatsAsNaturalOnly r)) → (∀ (r : R),
      (treatsAsNaturalOnly r) → ¬givesGroundInRight r) → ¬givesGroundInRight consent ∧ ¬(∃ (r :
      R), (plea r) ∧ (givesGroundInRight r)) := by
  intro R plea treatsAsNaturalOnly givesGroundInRight consent included standpoint excludes
  have none : ∀ r, plea r → ¬ givesGroundInRight r := fun r p => excludes r (standpoint r p)
  exact ⟨none consent included,fun ⟨r,p,h⟩ => none r p h⟩

/-- §§58–60, first printing, pp. 61–63. The act in §60 has a significance that extends beyond
the particular product. Hegel mentions restraint to preserve renewal as a possible
circumstance. The formula concerns what the seizure signifies. -/
theorem aSignOfTakingTheUnderlyingSource :
    ∀ (U X : Type) (continuingNeed repeatedUse circumstances signOfGeneralTaking : U → Prop)
      (source signifiesTaking : U → X → Prop) (u : U), (continuingNeed u) → (repeatedUse u) →
      (circumstances u) → (∀ (v : U), (continuingNeed v) → (repeatedUse v) → (circumstances v) →
      (signOfGeneralTaking v)) → (∀ (v : U) (x : X), (signOfGeneralTaking v) → (source v x) →
      (signifiesTaking v x)) → (∃ (x : X), (source u x)) → (signOfGeneralTaking u) ∧ (∃ (x : X),
      (source u x) ∧ (signifiesTaking u x)) := by
  intro U X continuingNeed repeatedUse circumstances signOfGeneralTaking source signifiesTaking u need repeated context scope reach basis
  have sign := scope u need repeated context
  obtain ⟨x,origin⟩ := basis
  exact ⟨sign,x,origin,reach u x sign origin⟩

/-- §62. A holder of title has some use. Exclusiveness and the existence of a holder
    are express hypotheses for the inference to title from the entirety of use. -/

theorem entire_use {right : A → X → Prop} {title : A → Prop} {a : A}
    (exclusive : ∀ i j x, right i x → right j x → i = j)
    (all : ∀ x, right a x) (substantial : ∀ i, title i → ∃ x, right i x)
    (existsOwner : ∃ i, title i) : ∀ b, title b ↔ b = a := by
  have unique : ∀ i, title i → i = a :=
    fun i holds => (all_use exclusive all (substantial i holds)).symm
  obtain ⟨i,hi⟩ := existsOwner
  have ha : title a := unique i hi ▸ hi
  exact fun b => ⟨unique b,fun eq => eq.symm ▸ ha⟩

/-- §§61–62, first printing, pp. 63–64. Hegel describes an impenetrable but empty will left in
a thing wholly penetrated by my own will. The second conditional specifies how he reaches the
negative side of his formulation of the contradiction. -/
theorem theEmptyWillOfAnother :
    ∀ (A X : Type) (allUse abstractTitle objectivelyPresent : A → X → Prop) (a b : A) (x : X), a ≠
      b → (allUse a x) → (∀ (i : A) (y : X), (allUse i y) → (objectivelyPresent i y)) → (∀ (i j :
      A) (y : X), i ≠ j → (allUse i y) → (abstractTitle j y) → ¬objectivelyPresent i y) →
      (objectivelyPresent a x) ∧ ¬abstractTitle b x := by
  intro A X allUse abstractTitle objectivelyPresent a b x different entirety positive negative
  have here := positive a x entirety
  exact ⟨here,fun title => negative a b x different entirety title here⟩

/-- §63, first printing, p. 66. In §63 Hegel moves from quantitatively determinate utility in
meeting a specific need to need in general. He calls the universality of the thing in which
one abstracts from the specific quality its value. No price or unit of account is given here. -/
theorem comparingThingsThroughNeeds :
    ∀ (X N : Type) (useful : X → N → Prop) (needsComparable : N → N → Prop) (thingsComparable : X
      → X → Prop) (x y : X) (m n : N), (useful x m) → (useful y n) → m ≠ n → (needsComparable m n)
      → (∀ (a b : X) (i j : N), (useful a i) → (useful b j) → (needsComparable i j) →
      (thingsComparable a b)) → (∃ (i j : N), i ≠ j ∧ (useful x i) ∧ (useful y j) ∧
      (needsComparable i j)) ∧ (thingsComparable x y) := by
  intro X N useful needsComparable thingsComparable x y m n hx hy different comparable move
  exact ⟨⟨m,n,different,hx,hy,comparable⟩,move x y m n hx hy comparable⟩

/-- §64 and remark, first printing, pp. 66–67. Section 64 treats marks as external
circumstances, and makes their significance depend on the continued presence of the will. The
duration sufficient for prescription is not specified. The time domain stands for the relevant
period. -/
theorem continuedExpressionOfTheWill :
    ∀ (X T : Type) (marked abandoned ownerless : X → Prop) (expression : X → T → Prop), (∀ (x :
      X), ¬(∃ (t : T), (expression x t)) → (abandoned x)) → (∀ (x : X), (abandoned x) → (ownerless
      x)) → ∀ (x : X), (marked x) → ¬(∃ (t : T), (expression x t)) → (marked x) ∧ (ownerless x) := by
  intro X T marked abandoned ownerless expression absent vacated x sign no
  exact ⟨sign,vacated x (absent x no)⟩

/-- §§65–66, first printing, pp. 67–69. Section 65 covers abandoning a thing and yielding it
to another will. The move to §66 depends on what constitutes one's very person and the
universal essence of self-consciousness. Its nonexternality is explicit as a premise. -/
theorem whatCanBeAlienated :
    ∀ (X : Type) (alienable externalByNature constitutesPerson : X → Prop), (∀ (x : X), (alienable
      x) → (externalByNature x)) → (∀ (x : X), (constitutesPerson x) → ¬externalByNature x) → ∀ (x
      : X), (constitutesPerson x) → ¬alienable x := by
  intro X alienable externalByNature constitutesPerson only outside x essential may
  exact outside x essential (only x may)

/-- §§66–67, first printing, pp. 68–70. The conjunction follows §67. Hegel calls general
activity and actuality the substance of those manifestations. The condition excluding the
alienation of personality is drawn from §66. -/
theorem allOfOnesWorkingTime :
    ∀ (G : Type) (allWorkingTime allProducts conveysPersonality rightfulGrant : G → Prop), (∀ (g :
      G), (allWorkingTime g) → (allProducts g) → (conveysPersonality g)) → (∀ (g : G),
      (rightfulGrant g) → ¬conveysPersonality g) → ∀ (g : G), (allWorkingTime g) → (allProducts g)
      → (conveysPersonality g) ∧ ¬rightfulGrant g := by
  intro G allWorkingTime allProducts conveysPersonality rightfulGrant substance limit g time production
  have gives := substance g time production
  exact ⟨gives,fun valid => limit g valid gives⟩

/-- §67 and remark, first printing, pp. 69–70. The remark expressly recalls §61 on the
relation of the substance of a thing to its use. In the present argument it is my ability
whose use is in view. The totality of a power's manifestations is the power itself. -/
theorem aLimitedUseOfMyPowers :
    ∀ (U : Type) (alienableUse distinctFromPower quantitativelyLimited : U → Prop), (∀ (x : U),
      (alienableUse x) → (distinctFromPower x)) → (∀ (x : U), (distinctFromPower x) →
      (quantitativelyLimited x)) → ∀ (x : U), ¬quantitativelyLimited x → ¬alienableUse x := by
  intro U alienableUse distinctFromPower quantitativelyLimited outside bound x unlimited allowed
  exact unlimited (bound x (outside x allowed))

/-- §§68–69, first printing, pp. 70–72. Section 68 describes acquisition of the means of
producing further copies along with a copy of the appropriate kind. Section 69 distinguishes
ownership of this copy from ownership of the general way of reproducing such things.
Reservation by the author is possible and is assumed here. -/
theorem copyAndModeOfReproduction :
    ∀ (A X M : Type) (fullUseAndValue ownsCopy : A → X → Prop) (modeOf : M → X → Prop)
      (possessesMode reserves ownsMode : A → M → Prop) (reader author : A) (copy : X) (mode : M),
      (modeOf mode copy) → (fullUseAndValue reader copy) → (reserves author mode) → (∀ (i : A) (x
      : X), (fullUseAndValue i x) → (ownsCopy i x)) → (∀ (i : A) (x : X) (m : M), (fullUseAndValue
      i x) → (modeOf m x) → (possessesMode i m)) → (∀ (i : A) (m : M), (reserves i m) → (ownsMode
      i m)) → (ownsCopy reader copy) ∧ (possessesMode reader mode) ∧ (ownsMode author mode) := by
  intro A X M fullUseAndValue ownsCopy modeOf possessesMode reserves ownsMode reader author copy mode ofCopy use keep ownership acquisition retained
  exact ⟨ownership reader copy use,acquisition reader copy mode use ofCopy,retained author mode keep⟩

/-- §69 remark, first printing, pp. 72–74. The parenthesis in the remark explains why the
communication of a work of thought involves intellectual activity by the recipient. Hegel goes
on to the variations that can occur when what was learned is expressed again. -/
theorem thinkingThroughWhatOneLearns :
    ∀ (A T : Type) (graspsAnothersThought thinksItThrough learns : A → T → Prop), (∀ (a : A) (t :
      T), (graspsAnothersThought a t) → (thinksItThrough a t)) → (∀ (a : A) (t : T),
      (thinksItThrough a t) → (learns a t)) → ∀ (a : A) (t : T), (graspsAnothersThought a t) →
      (thinksItThrough a t) ∧ (learns a t) := by
  intro A T graspsAnothersThought thinksItThrough learns grasp study a t h
  have thought := grasp a t h
  exact ⟨thought,study a t thought⟩

/-- §71 remark, first printing, pp. 75–76. The last lines of the remark speak of what is
already presupposed in contract. Hegel points back to §35 and the remark to §57. The two
directions of recognition here belong to the parties to one contract. -/
theorem recognitionPriorToTheContract :
    ∀ (P : Type) (contract asPerson asOwner : P → P → Prop), (∀ (a b : P), (contract a b) →
      (asPerson a b) ∧ (asPerson b a)) → (∀ (a b : P), (contract a b) → (asOwner a b) ∧ (asOwner b
      a)) → ∀ (a b : P), (contract a b) → ((asPerson a b) ∧ (asOwner a b)) ∧ ((asPerson b a) ∧
      (asOwner b a)) := by
  intro P contract asPerson asOwner persons owners a b done
  obtain ⟨ab,ba⟩ := persons a b done
  obtain ⟨one,two⟩ := owners a b done
  exact ⟨⟨ab,one⟩,ba,two⟩

end PhilosophyLean.RightDevelopment.Property

namespace PhilosophyLean.Spirit.ForceLaw

/-! 第三章。特定的规律、普遍吸引、正负电、运动与说明。 -/

/-- III, ¶150, GW 9, 91–92. Hegel calls the tranquil realm of laws understanding's first
truth. He immediately qualifies its reach by observing that a law has ever different actuality
in different circumstances. The inference depends on his reading of this variation as a side
still outside the inner. -/
theorem aLawAmidChangingCircumstances :
    ∀ (L E C : Type) (presentIn exhausts : L → E → Prop) (circumstanceOf : C → E → Prop)
      (variesWith outsideInner : L → C → Prop), (∀ (l : L) (e : E) (c : C), (presentIn l e) →
      (circumstanceOf c e) → (variesWith l c) → (outsideInner l c)) → (∀ (l : L) (e : E),
      (exhausts l e) → (∀ (c : C), (circumstanceOf c e) → ¬outsideInner l c)) → (∀ (l : L) (e :
      E), (presentIn l e) → (∃ (c : C), (circumstanceOf c e) ∧ (variesWith l c)) → (∃ (c : C),
      (circumstanceOf c e) ∧ (outsideInner l c)) ∧ ¬exhausts l e) := by
  intro L E C presentIn exhausts circumstanceOf variesWith outsideInner remainder full l e present variation
  obtain ⟨c,situation,changes⟩ := variation
  have left := remainder l e c present situation changes
  exact ⟨⟨c,situation,left⟩,fun all => full l e all c situation left⟩

/-- III, ¶¶150–151, GW 9, 91–93. The loss of specific determinations is Hegel's premise
concerning this formulation of general attraction. He attaches positive importance to the
assertion that all actuality is lawful. The difference stated is the abiding difference of
each thing from another in paragraph 150. -/
theorem fallingBodiesAndCelestialMotion :
    ∀ (L D A : Type) (expressesLaw : L → L → Prop) (requires expresses : L → D → Prop)
      (statesDifference : L → A → A → Prop) (statesLawfulness : L → A → Prop) (general falling
      celestial : L), (∀ (l : L), (expressesLaw general l) → (∀ (d : D), (requires l d) →
      (expresses general d))) → (∃ (d : D), (requires falling d) ∧ ¬expresses general d) → (∃ (d :
      D), (requires celestial d) ∧ ¬expresses general d) → (∀ (a : A), (∃ (b : A), a ≠ b ∧
      (statesDifference general a b))) → (∀ (l : L) (a b : A), a ≠ b → (statesDifference l a b) →
      (statesLawfulness l a)) → ¬expressesLaw general falling ∧ ¬expressesLaw general celestial ∧
      (∀ (a : A), (statesLawfulness general a)) := by
  intro L D A expressesLaw requires expresses statesDifference statesLawfulness general falling celestial adequate lostFall lostSky attraction conceptOfLaw
  have lost : ∀ l, (∃ d, requires l d ∧ ¬expresses general d) → ¬expressesLaw general l := by
    rintro l ⟨d,needed,missing⟩ full
    exact missing (adequate l full d needed)
  refine ⟨lost falling lostFall,lost celestial lostSky,?_⟩
  intro a
  obtain ⟨b,other,abiding⟩ := attraction a
  exact conceptOfLaw general a b other abiding

/-- III, ¶152, GW 9, 93–94. Hegel's necessity here is conditional on positing one of the two
opposed determinations. The quantifiers range over the determinations so posited. Whether
electricity taken as simple force must divide in this way is a further matter in the same
paragraph. -/
theorem positiveElectricityInRelationToNegative :
    ∀ (E : Type) (positive negative : E → Prop) (opposedTo : E → E → Prop), (∀ (p : E), (positive
      p) → (∃ (n : E), (negative n) ∧ (opposedTo p n))) → (∀ (n : E), (negative n) → (∃ (p : E),
      (positive p) ∧ (opposedTo p n))) → ((∃ (p : E), (positive p)) ↔ (∃ (n : E), (negative n))) ∧
      ((∃ (p : E), (positive p)) → (∃ (p n : E), (positive p) ∧ (negative n) ∧ (opposedTo p n))) := by
  intro E positive negative opposedTo positiveNeeds negativeNeeds
  have pair : (∃ p, positive p) → ∃ p n, positive p ∧ negative n ∧ opposedTo p n := by
    rintro ⟨p,yes⟩
    obtain ⟨n,other,opposition⟩ := positiveNeeds p yes
    exact ⟨p,n,yes,other,opposition⟩
  refine ⟨⟨?_,?_⟩,pair⟩
  · intro h
    obtain ⟨_,n,_,no,_⟩ := pair h
    exact ⟨n,no⟩
  · rintro ⟨n,no⟩
    obtain ⟨p,yes,_⟩ := negativeNeeds n no
    exact ⟨p,yes⟩

/-- III, ¶152, GW 9, 93–94. Hegel changes the sense of being in the argument to existence as
such. The premise about definition concerns that existence. In the first alternative Hegel
explicitly takes mere discovery to leave electricity without necessity. In the second the
dependence is on other forces. -/
theorem theExistenceOfElectricityAndItsDefinition :
    ∀ (E F : Type) (definedByPolarity merelyFound necessaryByDefinition necessaryExistence
      externalNecessity returnsToManyLaws : E → Prop) (throughOtherForce : E → F → Prop), (∀ (e :
      E), (definedByPolarity e) → ¬necessaryByDefinition e) → (∀ (e : E), (merelyFound e) →
      ¬necessaryExistence e) → (∀ (e : E) (f : F), (throughOtherForce e f) → (externalNecessity
      e)) → (∀ (e : E), (externalNecessity e) → (returnsToManyLaws e)) → (∀ (e : E),
      (definedByPolarity e) → (merelyFound e) ∨ (∃ (f : F), (throughOtherForce e f)) →
      ¬necessaryByDefinition e ∧ (¬necessaryExistence e ∨ ((externalNecessity e) ∧
      (returnsToManyLaws e)))) := by
  intro E F definedByPolarity merelyFound necessaryByDefinition necessaryExistence externalNecessity returnsToManyLaws throughOtherForce definition discovery outside plurality e poles casesGiven
  refine ⟨definition e poles,?_⟩
  cases casesGiven with
  | inl actual => exact Or.inl (discovery e actual)
  | inr other =>
    obtain ⟨f,through⟩ := other
    have external := outside e f through
    exact Or.inr ⟨external,plurality e external⟩

/-- III, ¶153, GW 9, 94. Hegel distinguishes the seeming necessity of a division in motion
from that of the parts for each other. His appeal here is to the way these terms are
represented. For distance and speed the text explicitly gives only one direction. -/
theorem timeSpaceAndThePartsOfMotion :
    ∀ (M : Type) (conceivableWithout intrinsicallyRequires : M → M → Prop) (time space distance
      speed : M), (conceivableWithout space time) → (conceivableWithout time space) →
      (conceivableWithout distance speed) → (∀ (x y : M), (intrinsicallyRequires x y) →
      ¬conceivableWithout x y) → ¬intrinsicallyRequires space time ∧ ¬intrinsicallyRequires time
      space ∧ ¬intrinsicallyRequires distance speed := by
  intro M conceivableWithout intrinsicallyRequires time space distance speed withoutTime withoutSpace withoutSpeed necessity
  have separate : ∀ x y, conceivableWithout x y → ¬intrinsicallyRequires x y :=
    fun x y alone needs => necessity x y needs alone
  exact ⟨separate space time withoutTime,separate time space withoutSpace,separate distance speed withoutSpeed⟩

/-- III, ¶¶154–155, GW 9, 94–95. The opposed electricities emerge and disappear into one
another. This is what the law states and is also how the force is described through its
expression. Hegel now turns to the movement of understanding itself in making and cancelling
the distinction. -/
theorem lightningInTheExplanation :
    ∀ (A C : Type) (content : A → C → Prop) (distinguishes cancelsDifference : A → A → Prop) (law
      force expression : A), (distinguishes law force) → (∀ (c : C), (content force c) ↔ (content
      expression c)) → (∀ (c : C), (content expression c) ↔ (content law c)) → (∀ (x y : A),
      (distinguishes x y) → (∀ (c : C), (content x c) ↔ (content y c)) → (cancelsDifference x y))
      → (∀ (c : C), (content law c) ↔ (content force c)) ∧ ¬(∃ (c : C), (content force c) ∧
      ¬content law c) ∧ (cancelsDifference law force) := by
  intro A C content distinguishes cancelsDifference law force expression divided expresses repeats cancels
  have same : ∀ c, content law c ↔ content force c := fun c => ((expresses c).trans (repeats c)).symm
  refine ⟨same,?_,cancels law force divided same⟩
  rintro ⟨c,claim,beyond⟩
  exact beyond ((same c).mpr claim)

end PhilosophyLean.Spirit.ForceLaw

namespace PhilosophyLean.RightDevelopment.Contract

open Property

/-- §§71–72, first printing, pp. 75–77. Section 71 looks at property as the existence of a
will for another will. The other person involved in the mediation remains the same through the
determination of the common will. -/
theorem mediationThroughTheWillOfAnother :
    ∀ (A X : Type) (propertyByContract : A → X → Prop) (mediatedBy willInCommon : A → X → A →
      Prop), (∀ (a : A) (x : X), (propertyByContract a x) → (∃ (b : A), b ≠ a ∧ (mediatedBy a x
      b))) → (∀ (a b : A) (x : X), (propertyByContract a x) → (mediatedBy a x b) → (willInCommon a
      x b)) → ∀ (a : A) (x : X), (propertyByContract a x) → (∃ (b : A), b ≠ a ∧ (mediatedBy a x b)
      ∧ (willInCommon a x b)) := by
  intro A X propertyByContract mediatedBy willInCommon other common a x h
  obtain ⟨b,diff,m⟩ := other a x h
  exact ⟨b,diff,m,common a b x h m⟩

/-- §§72–75, first printing, pp. 77–78. Section 73 expressly holds together the identity of
the will in this respect and the distinct will of each party. The shared term denotes the
transfer, which §74 describes as a relinquishing and accepting. -/
theorem theTwoWillsInTheAgreement :
    ∀ (W X : Type) (relates : W → W → X → Prop) (intends : W → X → Prop) (a b : W) (x : X),
      (relates a b x) → (∀ (i j : W) (e : X), (relates i j e) → (intends i e) ∧ (intends j e)) →
      (∀ (i j : W) (e : X), (relates i j e) → i ≠ j) → (∃ (e : X), (intends a e) ∧ (intends b e))
      ∧ a ≠ b := by
  intro W X relates intends a b x agreement common distinct
  exact ⟨⟨x,common a b x agreement⟩,distinct a b x agreement⟩

/-- §§65–67, 75, first printing, pp. 67–70, 78. Section 75 refers back to the discussion of
alienation beginning at §65. Applying that earlier result here supplies the limitation on the
object of the contract. -/
theorem alienabilityOfTheContractualObject :
    ∀ (X : Type) (mayBeContracted alienable externalByNature constitutesPerson : X → Prop), (∀ (x
      : X), (mayBeContracted x) → (alienable x)) → (∀ (x : X), (alienable x) → (externalByNature
      x)) → (∀ (x : X), (constitutesPerson x) → ¬externalByNature x) → ∀ (x : X),
      (constitutesPerson x) → ¬mayBeContracted x := by
  intro X mayBeContracted alienable externalByNature constitutesPerson contract outside internal x self can
  exact whatCanBeAlienated X alienable externalByNature constitutesPerson outside internal x self (contract x can)

/-- §§76–77, first printing, pp. 79–80. Hegel calls value what remains identical in the
exchange despite the external difference of the things. In this arithmetic reading v and w
measure the goods, a and b the respective unchanged remainders. The equality concerns the
exchange as characterized in §77. -/
theorem theValueRetainedInExchange :
    ∀ (v w a b : Nat), (a + v = a + w ∧ b + w = b + v) ↔ v = w := by
  intro v w a b
  constructor
  · intro h
    exact Nat.add_left_cancel h.1
  · intro eq
    subst w
    exact ⟨rfl,rfl⟩

/-- §77 remark. The loss beyond half in whole units, including the strict boundary. -/
def BeyondHalf (outgoing incoming : Nat) := 2 * (outgoing - incoming) > outgoing

theorem loss_boundary (v w n : Nat) :
    (BeyondHalf v w ↔ w + w < v) ∧
    (¬ BeyondHalf (2 * (n+1)) (n+1) ∧ 2 * (n+1) ≠ n+1) ∧
    BeyondHalf (2 * (n+1) + 1) (n+1) := by
  unfold BeyondHalf
  omega

/-- §§78–79 and §79 remark, first printing, pp. 81–83. Hegel distinguishes a still alterable
promise from the expression of a common will already formed. The case is the transfer in §79
before the special arrangements discussed at the end of its remark. -/
theorem obligationUponStipulation :
    ∀ (C T : Type) (stipulated completed bound noDiscretion : C → T → Prop) (c : C) (t : T),
      (stipulated c t) → ¬completed c t → (∀ (k : C) (s : T), (stipulated k s) → (bound k s) ∧
      (noDiscretion k s)) → (bound c t) ∧ (noDiscretion c t) ∧ ¬(∀ (s : T), (bound c s) →
      (completed c s)) := by
  intro C T stipulated completed bound noDiscretion c t said pending force
  obtain ⟨must,gone⟩ := force c t said
  exact ⟨must,gone,fun prior => pending (prior t must)⟩

/-- §79 remark, first printing, pp. 82–83. Hegel attributes the condition about the beginning
of performance to Fichte. He answers by pointing to the common will that has already acquired
existence in stipulation. The proof uses a contract in which the interval between stipulation
and performance occurs. -/
theorem theBeginningOfPerformance :
    ∀ (C : Type) (stipulated otherHasBegun legallyBound : C → Prop), (∀ (c : C), (stipulated c) →
      (legallyBound c)) → (∃ (c : C), (stipulated c) ∧ ¬otherHasBegun c) → ¬(∀ (c : C),
      (legallyBound c) → (otherHasBegun c)) := by
  intro C stipulated otherHasBegun legallyBound immediate one required
  obtain ⟨c,done,notYet⟩ := one
  exact notYet (required c (immediate c done))

/-- §80 C, first printing, p. 86. Hegel distinguishes the value of the property due from both
the specific character of the thing pledged and any excess value. The reconstruction concerns
the latter. It makes no assumption about sale or realization of the pledge. -/
theorem valueSecuredByAPledge :
    ∀ (V : Type) (partOfPledge withinDebt secured retained : V → Prop), (∀ (v : V), (partOfPledge
      v) → ((secured v) ↔ (withinDebt v))) → (∀ (v : V), (partOfPledge v) → ¬withinDebt v →
      (retained v)) → (∃ (v : V), (partOfPledge v) ∧ ¬withinDebt v) → (∃ (v : V), (partOfPledge v)
      ∧ (retained v) ∧ ¬secured v) := by
  intro V partOfPledge withinDebt secured retained extent reserve excess
  obtain ⟨v,h,outside⟩ := excess
  exact ⟨v,h,reserve v h outside,fun right => outside ((extent v h).mp right)⟩

end PhilosophyLean.RightDevelopment.Contract

namespace PhilosophyLean.RightDevelopment.Wrong

/-- §§81–82, first printing, pp. 86–88. Section 81 calls the agreement of the particular will
with the will in itself contingent. Section 82 describes the opposition as the passage to
wrong. The possibility of opposition is taken as the content of the contingency here. -/
theorem aParticularWillInConflictWithRight :
    ∀ (W S : Type) (positedInContract : W → Prop) (possible : W → S → Prop) (opposesRight wrong :
      W → S → Prop) (w : W), (positedInContract w) → (∀ (v : W), (positedInContract v) → (∃ (s :
      S), (possible v s) ∧ (opposesRight v s))) → (∀ (v : W) (s : S), (opposesRight v s) → (wrong
      v s)) → (∃ (s : S), (possible w s) ∧ (wrong w s)) ∧ ¬(∀ (s : S), (possible w s) →
      ¬opposesRight w s) := by
  intro W S positedInContract possible opposesRight wrong w joined contingent opposition
  obtain ⟨s,h,clash⟩ := contingent w joined
  exact ⟨⟨s,h,opposition w s clash⟩,fun rulesOut => rulesOut s h clash⟩

/-- §§84–85, first printing, p. 89. Hegel identifies taking possession and contract as grounds
of right. In the collision envisaged in §84 the parties regard the very same thing as their
own. The grounds are retained separately when the claims are stated. -/
theorem differentGroundsForOneThing :
    ∀ (A X G : Type) (ground claimsOn : A → X → G → Prop) (a b : A) (x : X), a ≠ b → (∃ (g h : G),
      g ≠ h ∧ (ground a x g) ∧ (ground b x h)) → (∀ (i : A) (y : X) (g : G), (ground i y g) →
      (claimsOn i y g)) → ∃ (i j : A) (g h : G), i ≠ j ∧ g ≠ h ∧ (claimsOn i x g) ∧ (claimsOn j x
      h) := by
  intro A X G ground claimsOn a b x two support asserts
  obtain ⟨g,h,diff,ga,hb⟩ := support
  exact ⟨a,b,g,h,two,diff,asserts a x g ga,asserts b x h hb⟩

/-- §§85–86, first printing, pp. 89–90. The dispute in §85 concerns subsumption under the
property of one party or the other. The assumption of exclusive entitlement is limited to the
case of these competing claims. The parties' recognition of right persists in the dispute. -/
theorem whatIsContestedInACivilDispute :
    ∀ (A X : Type) (claims entitled : A → X → Prop) (acceptsCriterion : A → Prop) (a b : A) (x :
      X), a ≠ b → (claims a x) → (claims b x) → (acceptsCriterion a) → (acceptsCriterion b) → (∀
      (i j : A), (entitled i x) → (entitled j x) → i = j) → (acceptsCriterion a) ∧
      (acceptsCriterion b) ∧ ¬(∀ (i : A), (claims i x) → (entitled i x)) := by
  intro A X claims entitled acceptsCriterion a b x two ca cb ra rb one
  exact ⟨ra,rb,fun all => two (one a b (all a ca) (all b cb))⟩

/-- §§87–89, first printing, pp. 90–91. In §88 misleading the recipient about value and about
ownership are possibilities. The variables concern the truth of the appearances in this
exchange. The construction does not define every legal element of fraud. -/
theorem theFalseAppearanceInExchange :
    ∀ (C : Type) (consent apparentValue apparentTitle fairValue validTitle fullRight : C → Prop)
      (c : C), (consent c) → (((apparentValue c) ∧ ¬fairValue c) ∨ ((apparentTitle c) ∧
      ¬validTitle c)) → (∀ (k : C), (fullRight k) → (fairValue k) ∧ (validTitle k)) → (consent c)
      ∧ ¬fullRight c := by
  intro C consent apparentValue apparentTitle fairValue validTitle fullRight c agrees deception need
  refine ⟨agrees,fun holds => ?_⟩
  obtain ⟨v,t⟩ := need c holds
  rcases deception with ⟨_,falseValue⟩ | ⟨_,falseTitle⟩
  · exact falseValue v
  · exact falseTitle t

/-- §§90–91, first printing, pp. 91–92. Section 91 draws on §§5 and 7. It treats the
withdrawal of the will as a condition. The judgment in §48 about violence by another to my
body still applies. -/
theorem coercionAndWithdrawal :
    ∀ (C : Type) (physicalSubjection withdraws willCoerced : C → Prop) (c : C),
      (physicalSubjection c) → (withdraws c) → (∀ (s : C), (willCoerced s) → ¬withdraws s) →
      (physicalSubjection c) ∧ ¬willCoerced c := by
  intro C physicalSubjection withdraws willCoerced c under retreat condition
  exact ⟨under,fun forced => condition c forced retreat⟩

/-- §§92–94, first printing, pp. 92–93. Section 92 treats coercion in the abstract. Section 93
calls it necessary in the determinate role of cancelling an initial coercion. Section 94
describes the preservation of freedom in a thing, giving the application here. The object and
original act stay fixed. -/
theorem theSecondCoercion :
    ∀ (A X : Type) (first : A → X → Prop) (preserves : A → X → A → Prop) (force external : A →
      Prop) (cancels necessaryAgainst : A → A → Prop), (∀ (b : A) (x : X) (a : A), (first a x) →
      (preserves b x a) → (external b) ∧ (force b) ∧ (cancels b a)) → (∀ (b a : A) (x : X), (first
      a x) → (force b) → (cancels b a) → (necessaryAgainst b a)) → ∀ (a b : A) (x : X), (first a
      x) → (preserves b x a) → (external b) ∧ (cancels b a) ∧ (necessaryAgainst b a) := by
  intro A X first preserves force external cancels necessaryAgainst form second a b x h protects
  obtain ⟨act,used,ends⟩ := form b x a h protects
  exact ⟨act,ends,second b a x h used ends⟩

/-- §97, first printing, p. 95. Section 97 distinguishes the positive external existence of a
violation from its nullity in itself. To speak of an actual restoration requires an act of
removal, here given explicitly. -/
theorem manifestationOfTheNullityOfAnInjury :
    ∀ (I A : Type) (actualInjury nullInItself : I → Prop) (removes manifestsNullity restoresRight
      : A → I → Prop) (i : I), (actualInjury i) → (nullInItself i) → (∃ (a : A), (removes a i)) →
      (∀ (a : A) (j : I), (actualInjury j) → (nullInItself j) → (removes a j) → (manifestsNullity
      a j)) → (∀ (a : A) (j : I), (manifestsNullity a j) → (restoresRight a j)) → (∃ (a : A),
      (removes a i) ∧ (manifestsNullity a i) ∧ (restoresRight a i)) := by
  intro I A actualInjury nullInItself removes manifestsNullity restoresRight i outward nullity redress showNull restore
  obtain ⟨a,h⟩ := redress
  have manifest := showNull a i outward nullity h
  exact ⟨a,h,manifest,restore a i manifest⟩

/-- §§85, 95–96, first printing, pp. 89, 93–95. Hegel refers to §85 in §95. The scope of what
is negated differs. The following paragraph adds the quantitative and qualitative extent of
the injury to the will in its existence. -/
theorem denialOfCapacityInCrime :
    ∀ (A : Type) (crime civilDispute contestsParticular deniesCapacity : A → Prop), (∀ (x : A),
      (crime x) → (contestsParticular x) ∧ (deniesCapacity x)) → (∀ (x : A), (civilDispute x) →
      ¬deniesCapacity x) → ∀ (x : A), (crime x) → (contestsParticular x) ∧ (deniesCapacity x) ∧
      ¬civilDispute x := by
  intro A crime civilDispute contestsParticular deniesCapacity violation dispute x committed
  obtain ⟨part,capacity⟩ := violation x committed
  exact ⟨part,capacity,fun civil => dispute x civil capacity⟩

/-- §98 and remark, first printing, pp. 95–96. Section 98 qualifies compensation by its
possibility. In the remark Hegel considers destruction and other irreparable injuries. The
argument keeps the existence of civil redress conditional. -/
theorem replacementByValue :
    ∀ (D R : Type) (irreparableInKind : D → Prop) (civilRedress compensates replacesByValue : R →
      D → Prop), (∀ (r : R) (d : D), (civilRedress r d) → (compensates r d)) → (∀ (r : R) (d : D),
      (compensates r d) → (irreparableInKind d) → (replacesByValue r d)) → ∀ (d : D),
      (irreparableInKind d) → (∃ (r : R), (civilRedress r d)) → (∃ (r : R), (civilRedress r d) ∧
      (replacesByValue r d)) := by
  intro D R irreparableInKind civilRedress compensates replacesByValue form value d lost redressed
  obtain ⟨r,h⟩ := redressed
  exact ⟨r,h,value r d (form r d h) lost⟩

/-- §99, first printing, p. 96. Hegel distinguishes the will in itself, the negative effect
for others and the positive existence of the infringement. Removal here means the cancellation
he describes in relation to the offending will as existent. -/
theorem existenceOfTheWrongInTheOffendersWill :
    ∀ (C W : Type) (infringementHasExistence offendersParticularWill : C → W → Prop) (removal
      rightRestored : C → Prop) (c : C), (∃ (w : W), (infringementHasExistence c w)) → (∀ (w : W),
      (infringementHasExistence c w) → (offendersParticularWill c w)) → (∀ (w : W),
      (infringementHasExistence c w) → (offendersParticularWill c w) → (removal c) →
      (rightRestored c)) → (∃ (w : W), (offendersParticularWill c w) ∧ (infringementHasExistence c
      w)) ∧ ((removal c) → (rightRestored c)) := by
  intro C W infringementHasExistence offendersParticularWill removal rightRestored c positive only restoration
  obtain ⟨w,h⟩ := positive
  have offender := only w h
  exact ⟨⟨w,offender,h⟩,restoration w h offender⟩

/-- §100, first printing, p. 98. Hegel says the law is acknowledged in the action itself. The
normative passage from this recognition to permissible subsumption is an explicit premise. No
subsequent assent by the offender is assumed. -/
theorem lawAcknowledgedInTheDeed :
    ∀ (A D L : Type) (deedAsRational : A → D → Prop) (laysDown : D → L → Prop)
      (acknowledgesForSelf mayBeSubsumed : A → L → Prop) (a : A) (d : D), (deedAsRational a d) →
      (∀ (i : A) (x : D), (deedAsRational i x) → (∃ (l : L), (laysDown x l) ∧ (acknowledgesForSelf
      i l))) → (∀ (i : A) (l : L), (acknowledgesForSelf i l) → (mayBeSubsumed i l)) → (∃ (l : L),
      (laysDown d l) ∧ (acknowledgesForSelf a l) ∧ (mayBeSubsumed a l)) := by
  intro A D L deedAsRational laysDown acknowledgesForSelf mayBeSubsumed a d act general subsume
  obtain ⟨l,given,ack⟩ := general a d act
  exact ⟨l,given,ack,subsume a l ack⟩

/-- §101 and remark, first printing, pp. 99–101. Hegel mentions theft, robbery, fines and
imprisonment. What they have in common makes comparison possible. Finding an approximation to
equal value is the further task he assigns to the understanding. -/
theorem comparabilityInRespectOfInjury :
    ∀ (A : Type) (injury : A → Prop) (sameSpecificForm comparableInValue : A → A → Prop) (theft
      fine : A), (injury theft) → (injury fine) → ¬sameSpecificForm theft fine → (∀ (a b : A),
      (injury a) → (injury b) → (comparableInValue a b)) → (comparableInValue theft fine) ∧
      ¬sameSpecificForm theft fine := by
  intro A injury sameSpecificForm comparableInValue theft fine taken penalty unlike compare
  exact ⟨compare theft fine taken penalty,unlike⟩

/-- §102, first printing, pp. 101–102. Section 102 locates the contradiction in the way the
wrong is undone. The expression newInjury records the injury made by that very act. Whether
another party goes on to avenge it is a further matter. -/
theorem revengeAsANewInjury :
    ∀ (I A : Type) (revengeFor : A → I → Prop) (retributive justInContent privateAct : A → Prop)
      (newInjury : A → I → Prop), (∀ (a : A), (retributive a) → (justInContent a)) → (∀ (a : A) (i
      : I), (revengeFor a i) → (privateAct a)) → (∀ (a : A) (i : I), (revengeFor a i) →
      (privateAct a) → (∃ (j : I), (newInjury a j))) → ∀ (a : A) (i : I), (revengeFor a i) →
      (retributive a) → (justInContent a) ∧ (∃ (j : I), (newInjury a j)) := by
  intro I A revengeFor retributive justInContent privateAct newInjury content privateWill injury a i h pays
  exact ⟨content a pays,injury a i h (privateWill a i h)⟩

/-- §§103–105, first printing, pp. 102–105. In §104 personality, which the will simply is in
abstract right, becomes its object. Section 105 calls the determination of the person as
subject a result of this reflection. The proof records that the same will and personality
occur throughout. -/
theorem thePersonalityOfTheWillAsItsObject :
    ∀ (W P : Type) (personalityOf takesAsObject : W → P → Prop) (reflected subject : W → Prop), (∀
      (w : W), (reflected w) → (∃ (p : P), (personalityOf w p))) → (∀ (w : W) (p : P), (reflected
      w) → (personalityOf w p) → (takesAsObject w p)) → (∀ (w : W) (p : P), (reflected w) →
      (personalityOf w p) → (takesAsObject w p) → (subject w)) → ∀ (w : W), (reflected w) →
      (subject w) ∧ (∃ (p : P), (personalityOf w p) ∧ (takesAsObject w p)) := by
  intro W P personalityOf takesAsObject reflected subject has own principle w back
  obtain ⟨p,h⟩ := has w back
  have relates := own w p back h
  exact ⟨principle w p back h relates,p,h,relates⟩

end PhilosophyLean.RightDevelopment.Wrong

namespace PhilosophyLean.Spirit.InvertedWorld

/-! 第三章。第二条规律，颠倒的世界，内在差别与自我意识。 -/

/-- III, ¶¶155–156, GW 9, 95–96. Understanding has itself been the site of the movement of
explanation. The passage from this movement to a law of the inner depends on the claim in
paragraph 156 that the concept as concept of understanding is the very inner of things. -/
theorem theChangeInExplanationBecomesALaw :
    ∀ (M D : Type) (makes cancels sameContent : M → D → Prop) (pureChange inUnderstanding inInner
      lawOfInner : M → Prop), (∀ (m : M) (d : D), (makes m d) → (cancels m d) → (sameContent m d)
      → (pureChange m)) → (∀ (m : M), (inUnderstanding m) → (pureChange m) → (inInner m)) → (∀ (m
      : M), (inInner m) → (pureChange m) → (lawOfInner m)) → (∀ (m : M), (inUnderstanding m) → (∃
      (d : D), (makes m d) ∧ (cancels m d) ∧ (sameContent m d)) → (pureChange m) ∧ (inInner m) ∧
      (lawOfInner m)) := by
  intro M D makes cancels sameContent pureChange inUnderstanding inInner lawOfInner movement identity legislation m explains act
  obtain ⟨d,setApart,removed,unchanged⟩ := act
  have pure := movement m d setApart removed unchanged
  have inner := identity m explains pure
  exact ⟨pure,inner,legislation m inner pure⟩

/-- III, ¶156, GW 9, 96. Hegel turns back to the play of forces to describe the second law.
The attraction of what was repelled is grounded in the fact that it is the same which repelled
itself. This premise gives the direction of the return. -/
theorem theLikeRepelsItself :
    ∀ (U D : Type) (divides appearsIndependent sameInEssence attracts cancelled : U → D → Prop),
      (∀ (u : U) (d : D), (divides u d) → (appearsIndependent u d) ∧ (sameInEssence u d)) → (∀ (u
      : U) (d : D), (sameInEssence u d) → (attracts u d)) → (∀ (u : U) (d : D), (divides u d) →
      (attracts u d) → (cancelled u d)) → (∀ (u : U), (∃ (d : D), (divides u d)) → (∃ (d : D),
      (divides u d) ∧ (appearsIndependent u d) ∧ (attracts u d) ∧ (cancelled u d))) := by
  intro U D divides appearsIndependent sameInEssence attracts cancelled split pull resolves u event
  obtain ⟨d,division⟩ := event
  obtain ⟨appears,same⟩ := split u d division
  have drawn := pull u d same
  exact ⟨d,division,appears,drawn,resolves u d division drawn⟩

/-- III, ¶¶156–157, GW 9, 96–97. The first realm of laws had left change on the side of the
perceived world. The second law takes this change into the inner. Hegel calls its constancy a
constancy of inconstancy and identifies this as the principle of the inverted world. -/
theorem theConstancyOfInconstancy :
    ∀ (L : Type) (law constant fixedDifference likeBecomesUnlike unlikeBecomesLike
      constancyOfChange : L → Prop) (reverses : L → L → Prop) (first second : L), (law second) →
      (fixedDifference first) → (likeBecomesUnlike second) → (unlikeBecomesLike second) → (∀ (l :
      L), (law l) → (constant l)) → (∀ (l : L), (constant l) → (likeBecomesUnlike l) →
      (unlikeBecomesLike l) → (constancyOfChange l)) → (∀ (x y : L), (fixedDifference x) →
      (likeBecomesUnlike y) → (unlikeBecomesLike y) → (reverses y x)) → (reverses second first) ∧
      (constant second) ∧ (constancyOfChange second) := by
  intro L law constant fixedDifference likeBecomesUnlike unlikeBecomesLike constancyOfChange reverses first second asLaw fixed out back stable meaning inversion
  have holds := stable second asLaw
  exact ⟨inversion first second fixed out back,holds,meaning second holds out back⟩

/-- III, ¶¶158–159, GW 9, 97–98. Paragraph 158 introduces the reversal through examples. In
paragraph 159 Hegel returns to the actual magnet and the same electric pile in order to remove
the picture of opposites fixed in two distinct worlds. The names of the poles follow his
terminology. -/
theorem oppositePolesOnTheSameMagnet :
    ∀ (B P : Type) (onBody : B → P → Prop) (opposite : P → P → Prop) (magnet column : B) (north
      south oxygen hydrogen : P), (onBody magnet south) → (onBody magnet north) → (opposite south
      north) → (onBody column hydrogen) → (onBody column oxygen) → (opposite hydrogen oxygen) → (∀
      (p : P), (p = south ∨ p = hydrogen) → (∃ (b : B) (q : P), (onBody b p) ∧ (opposite p q) ∧
      (onBody b q))) := by
  intro B P onBody opposite magnet column north south oxygen hydrogen s n ns h o oh p either
  cases either with
  | inl southern => exact ⟨magnet,north,southern.symm ▸ s,southern.symm ▸ ns,n⟩
  | inr hydrogenPole => exact ⟨column,oxygen,hydrogenPole.symm ▸ h,hydrogenPole.symm ▸ oh,o⟩

/-- III, ¶¶158–159, GW 9, 97–98. Paragraph 158 gives successive pictures of revenge, self-
destruction and pardon. In paragraph 159 Hegel locates the reversal in actual punishment
itself. The end of each activity concerns this movement of the law against the individual and
of the individual against the law. -/
theorem actualPunishmentAndTheRestoredLaw :
    ∀ (C P L : Type) (violates : C → L → Prop) (punishes : P → C → Prop) (reconciles realizesLaw
      punitiveActivityEnds individualOppositionEnds lawAtRest : P → L → Prop), (∀ (c : C) (p : P)
      (l : L), (violates c l) → (punishes p c) → (reconciles p l)) → (∀ (p : P) (l : L),
      (reconciles p l) → (realizesLaw p l) ∧ (individualOppositionEnds p l)) → (∀ (p : P) (l : L),
      (realizesLaw p l) → (punitiveActivityEnds p l)) → (∀ (p : P) (l : L), (realizesLaw p l) →
      (punitiveActivityEnds p l) → (lawAtRest p l)) → (∀ (c : C) (l : L), (violates c l) → (∃ (p :
      P), (punishes p c)) → (∃ (p : P), (punishes p c) ∧ (reconciles p l) ∧ (realizesLaw p l) ∧
      (punitiveActivityEnds p l) ∧ (individualOppositionEnds p l) ∧ (lawAtRest p l))) := by
  intro C P L violates punishes reconciles realizesLaw punitiveActivityEnds individualOppositionEnds lawAtRest restoration actuality cancels validity c l crime penalized
  obtain ⟨p,penalty⟩ := penalized
  have peace := restoration c p l crime penalty
  obtain ⟨done,individual⟩ := actuality p l peace
  have ended := cancels p l done
  exact ⟨p,penalty,peace,done,ended,individual,validity p l done ended⟩

/-- III, ¶¶160–161, GW 9, 98–99. Hegel removes the picture of the two terms each fixed in its
own element. Their relation is constitutive of what each is as an opposite. The premise about
having the other within is specific to internal difference and is reiterated at the end of
paragraph 161. -/
theorem theOppositeHasItsOtherInIt :
    ∀ (T : Type) (oppositeTerm : T → Prop) (opposed hasOtherWithin unitedWith : T → T → Prop), (∀
      (x : T), (oppositeTerm x) → (∃ (y : T), (opposed x y) ∧ (opposed y x))) → (∀ (x y : T),
      (opposed x y) → (hasOtherWithin x y)) → (∀ (x y : T), (hasOtherWithin x y) → (hasOtherWithin
      y x) → (unitedWith x y)) → (∀ (x : T), (oppositeTerm x) → (∃ (y : T), (opposed x y) ∧
      (hasOtherWithin x y) ∧ (hasOtherWithin y x) ∧ (unitedWith x y))) := by
  intro T oppositeTerm opposed hasOtherWithin unitedWith opposition internal unity x term
  obtain ⟨y,forward,backward⟩ := opposition x term
  have a := internal x y forward
  have b := internal y x backward
  exact ⟨y,forward,a,b,unity x y a b⟩

/-- III, ¶162, GW 9, 99–100. Hegel explicitly addresses the question of how difference could
come out of pure self-equality. The exclusion of difference has already put it to one side.
The unity now confronting it is the abstraction of simplicity. -/
theorem unitySetBesideDifference :
    ∀ (U D : Type) (excludes setsBeside oneSide : U → D → Prop) (alreadyDivided absoluteEssence :
      U → Prop), (∀ (u : U) (d : D), (excludes u d) → (setsBeside u d)) → (∀ (u : U) (d : D),
      (setsBeside u d) → (oneSide u d)) → (∀ (u : U) (d : D), (oneSide u d) → (alreadyDivided u) ∧
      ¬absoluteEssence u) → (∀ (u : U), (∃ (d : D), (excludes u d)) → (∃ (d : D), (excludes u d) ∧
      (oneSide u d)) ∧ (alreadyDivided u) ∧ ¬absoluteEssence u) := by
  intro U D excludes setsBeside oneSide alreadyDivided absoluteEssence exclusion facing divided u apart
  obtain ⟨d,leftOut⟩ := apart
  have side := facing u d (exclusion u d leftOut)
  exact ⟨⟨d,leftOut,side⟩,divided u d side⟩

/-- III, ¶162, GW 9, 99–100. The closing sentences of paragraph 162 draw both consequences.
The first uses the account of the abstract unity already opposed to difference. The second
starts from becoming equal, which puts itself over against division. -/
theorem divisionAndTheReturnToEquality :
    ∀ (U D : Type) (excludes setsBeside oneSide : U → D → Prop) (alreadyDivided absoluteEssence
      dividesItself cancelsDivision becomesEqual : U → Prop), (∀ (u : U) (d : D), (excludes u d) →
      (setsBeside u d)) → (∀ (u : U) (d : D), (setsBeside u d) → (oneSide u d)) → (∀ (u : U) (d :
      D), (oneSide u d) → (alreadyDivided u) ∧ ¬absoluteEssence u) → (∀ (u : U), (dividesItself u)
      → (alreadyDivided u) → (cancelsDivision u)) → (∀ (u : U), (becomesEqual u) → (∃ (d : D),
      (setsBeside u d))) → (∀ (u : U), (dividesItself u) → (∃ (d : D), (excludes u d)) →
      (cancelsDivision u)) ∧ (∀ (u : U), (becomesEqual u) → (alreadyDivided u)) := by
  intro U D excludes setsBeside oneSide alreadyDivided absoluteEssence dividesItself cancelsDivision becomesEqual exclusion facing divided negates opposite
  constructor
  · intro u act outside
    have before := (unitySetBesideDifference U D excludes setsBeside oneSide alreadyDivided absoluteEssence exclusion facing divided u outside).2.1
    exact negates u act before
  · intro u returns
    obtain ⟨d,beside⟩ := opposite u returns
    exact (divided u d (facing u d beside)).1

/-- III, ¶¶154–155, 163–164, GW 9, 94–95, 100–102. Hegel names positive and negative
electricity, distance, speed and attraction among understanding's objects. Paragraph 163
returns to the movement of paragraph 154. The proviso that this movement as such is not yet
the object of understanding is given explicitly. -/
theorem theMovementOfExplanationAndItsObject :
    ∀ (A C : Type) (content : A → C → Prop) (distinguishes cancelsDifference
      describesSelfConsciousness movementAsObject : A → A → Prop) (takesAsObject : C → Prop) (law
      force expression : A), (distinguishes law force) → (∀ (c : C), (content force c) ↔ (content
      expression c)) → (∀ (c : C), (content expression c) ↔ (content law c)) → (∀ (x y : A),
      (distinguishes x y) → (∀ (c : C), (content x c) ↔ (content y c)) → (cancelsDifference x y))
      → (∀ (x y : A), (distinguishes x y) → (cancelsDifference x y) → (describesSelfConsciousness
      x y)) → (∃ (c : C), (content law c) ∧ (takesAsObject c)) → ¬movementAsObject law force →
      (describesSelfConsciousness law force) ∧ (∃ (c : C), (content law c) ∧ (content force c) ∧
      (takesAsObject c)) ∧ ¬movementAsObject law force := by
  intro A C content distinguishes cancelsDifference describesSelfConsciousness movementAsObject takesAsObject law force expression divided expresses repeats cancels account object still
  obtain ⟨same,_,removed⟩ := PhilosophyLean.Spirit.ForceLaw.lightningInTheExplanation A C content distinguishes cancelsDifference law force expression divided expresses repeats cancels
  obtain ⟨c,statement,seen⟩ := object
  exact ⟨account law force divided removed,⟨c,statement,(same c).mp statement,seen⟩,still⟩

/-- III, ¶¶163–165, GW 9, 100–102. Hegel now speaks in the first person. The difference is
present for me as immediately cancelled. This describes self-consciousness as a new shape,
while the truth of the preceding shapes as self-consciousness is at first present only for us. -/
theorem distinguishingMyselfFromMyself :
    ∀ (I D : Type) (infinityAsObject selfConscious : I → Prop) (distinguishesItself
      knowsNoSeparation reflectionInOtherness : I → D → Prop), (∀ (i : I), (infinityAsObject i) →
      (∃ (d : D), (distinguishesItself i d) ∧ (knowsNoSeparation i d))) → (∀ (i : I) (d : D),
      (distinguishesItself i d) → (knowsNoSeparation i d) → (reflectionInOtherness i d)) → (∀ (i :
      I) (d : D), (reflectionInOtherness i d) → (selfConscious i)) → (∀ (i : I), (infinityAsObject
      i) → (∃ (d : D), (distinguishesItself i d) ∧ (knowsNoSeparation i d) ∧
      (reflectionInOtherness i d)) ∧ (selfConscious i)) := by
  intro I D infinityAsObject selfConscious distinguishesItself knowsNoSeparation reflectionInOtherness infinity reflection awareness i object
  obtain ⟨d,distinction,same⟩ := infinity i object
  have returned := reflection i d distinction same
  exact ⟨⟨d,distinction,same,returned⟩,awareness i d returned⟩

end PhilosophyLean.Spirit.InvertedWorld

namespace PhilosophyLean.RightDevelopment.Morality

/-- §§105–106, first printing, pp. 105–106. In §105 the will reflects into itself and the
person is determined as a subject. The last sentence of §106 states a necessary condition of
actuality. The existential quantifier carries along the will in which freedom has its
existence. -/
theorem actualityInSubjectiveWill :
    ∀ (F W : Type) (actual : F → Prop) (inWill : F → W → Prop) (subjective selfRelated : W →
      Prop), (∀ (f : F), (actual f) → (∃ (w : W), (inWill f w) ∧ (subjective w))) → (∀ (w : W),
      (subjective w) → (selfRelated w)) → ∀ (f : F), (actual f) → (∃ (w : W), (inWill f w) ∧
      (selfRelated w)) := by
  intro F W actual inWill subjective selfRelated onlyIn reflects f h
  obtain ⟨w,there,subj⟩ := onlyIn f h
  exact ⟨w,there,reflects w subj⟩

/-- §§107–108, first printing, pp. 106–107. The two predicates for what is the will's own and
how it is present to itself there unfold the final clause of §107. Acknowledgement here is
construed under this right. Section 108 leaves conformity with the concept of will as a
demand. -/
theorem whatTheWillAcknowledgesAsItsOwn :
    ∀ (W C : Type) (acknowledges itsOwn findsItselfIn : W → C → Prop), (∀ (w : W) (c : C),
      (acknowledges w c) → (itsOwn w c)) → (∀ (w : W) (c : C), (itsOwn w c) → (findsItselfIn w c))
      → ∀ (w : W) (c : C), ¬findsItselfIn w c → ¬acknowledges w c := by
  intro W C acknowledges itsOwn findsItselfIn right present w c absent ack
  exact absent (present w c (right w c ack))

/-- §§109–110, first printing, pp. 107–108. The content that stays the same through the change
of form is called the purpose in §109. Section 110 adds that I am present to myself in it even
insofar as it has acquired external objectivity. Only what counts as execution of that purpose
is included. -/
theorem theSameContentAsInnerAndExecutedPurpose :
    ∀ (W I E C : Type) (inner : I → C) (outer : E → C) (purposeOf : W → I → Prop) (executes : E →
      I → Prop) (mineInExecution : W → E → Prop), (∀ (e : E) (i : I), (executes e i) → (outer e) =
      (inner i)) → (∀ (w : W) (i : I) (e : E), (purposeOf w i) → (executes e i) → (mineInExecution
      w e)) → ∀ (w : W) (i : I), (purposeOf w i) → (∃ (e : E), (executes e i)) → (∃ (e : E),
      (executes e i) ∧ (mineInExecution w e) ∧ (inner i) = (outer e)) := by
  intro W I E C inner outer purposeOf executes mineInExecution retained mine w i aim realized
  obtain ⟨e,done⟩ := realized
  exact ⟨e,done,mine w i e aim done,(retained e i done).symm⟩

/-- §§108, 111, first printing, pp. 107, 108–109. Hegel places both clauses in §111, linking
the second to the still formal character of subjective will. A possibility is registered by a
case left open for this content. The argument makes no claim of actual failure. -/
theorem adequacyAsADemand :
    ∀ (C S : Type) (contentOfFormalWill oughtToConform : C → Prop) (possible conforms : C → S →
      Prop), (∀ (c : C), (contentOfFormalWill c) → (oughtToConform c)) → (∀ (c : C),
      (contentOfFormalWill c) → (∃ (s : S), (possible c s) ∧ ¬conforms c s)) → ∀ (c : C),
      (contentOfFormalWill c) → (oughtToConform c) ∧ ¬(∀ (s : S), (possible c s) → (conforms c s)) := by
  intro C S contentOfFormalWill oughtToConform possible conforms demand mayFail c h
  obtain ⟨s,p,n⟩ := mayFail c h
  exact ⟨demand c h,fun all => n (all s p)⟩

/-- §§110–113, first printing, pp. 108–110. The relation to others in §112 arises in giving
the purpose an existence beyond my immediate individuality. Section 113 collects the three
determinations of action. The proof preserves their common bearer and leaves the content of
the relation to others open. -/
theorem actionKnownAsMineAndRelatedToOtherWills :
    ∀ (W A : Type) (actionOf knownAsMine relatedToOthers : W → A → Prop) (hasOught : A → Prop), (∀
      (w : W) (a : A), (actionOf w a) → (knownAsMine w a) ∧ (hasOught a)) → (∀ (w : W) (a : A),
      (actionOf w a) → (relatedToOthers w a)) → ∀ (w : W), (∃ (a : A), (actionOf w a)) → (∃ (a :
      A), (actionOf w a) ∧ (knownAsMine w a) ∧ (hasOught a) ∧ (relatedToOthers w a)) := by
  intro W A actionOf knownAsMine relatedToOthers hasOught first other w someAct
  obtain ⟨a,act⟩ := someAct
  exact ⟨a,act,(first w a act).1,(first w a act).2,other w a act⟩

/-- §115 and remark, first printing, pp. 112–113. In the remark the French Revolution is the
example of a rich event. Hegel allows a condition, ground or cause of one circumstance to
count as having contributed. This is the broad use of Schuld at the start of the discussion. -/
theorem circumstancesOfAnEvent :
    ∀ (E C M : Type) (circumstanceOf : C → E → Prop) (contributesTo : M → C → Prop) (hasAShare : M
      → E → Prop) (e : E), (∀ (m : M) (c : C), (circumstanceOf c e) → (contributesTo m c) →
      (hasAShare m e)) → (∃ (m n : M) (c d : C), m ≠ n ∧ (circumstanceOf c e) ∧ (circumstanceOf d
      e) ∧ (contributesTo m c) ∧ (contributesTo n d)) → ¬(∃ (m : M), ∀ (n : M), (hasAShare n e) →
      n = m) := by
  intro E C M circumstanceOf contributesTo hasAShare e share several unique
  obtain ⟨m,n,c,d,diff,ce,de,mc,nd⟩ := several
  obtain ⟨one,only⟩ := unique
  exact diff ((only m (share m c ce mc)).trans (only n (share n d de nd)).symm)

/-- §116, first printing, p. 113. The first premise restricts the case to the operation of the
thing itself. The degree to which it is subject to my control and attention matters for the
burden that falls on me. No formula for calculating the burden is given. -/
theorem harmCausedByMyThings :
    ∀ (A X H D : Type) (owner : A → X → Prop) (causedBy : H → X → Prop) (myOwnDeed : A → H → Prop)
      (scopeOfControl : A → X → D) (chargedInViewOf : A → H → D → Prop), (∀ (a : A) (x : X) (h :
      H), (owner a x) → (causedBy h x) → ¬myOwnDeed a h) → (∀ (a : A) (x : X) (h : H), (owner a x)
      → (causedBy h x) → (chargedInViewOf a h ((scopeOfControl a x)))) → ∀ (a : A) (h : H), (∃ (x
      : X), (owner a x) ∧ (causedBy h x)) → ¬myOwnDeed a h ∧ (∃ (x : X), (owner a x) ∧ (causedBy h
      x) ∧ (chargedInViewOf a h ((scopeOfControl a x)))) := by
  intro A X H D owner causedBy myOwnDeed scopeOfControl chargedInViewOf external charge a h arose
  obtain ⟨x,own,cause⟩ := arose
  exact ⟨external a x h own cause,x,own,cause,charge a x h own cause⟩

/-- §117, first printing, p. 113. Hegel allows the circumstances to contain more than the
agent represented. Here d picks out what in the deed is at issue, and presupposes relates just
this aspect to what must be known for it. The conclusion is limited to this aspect. -/
theorem knowledgeOfThePresuppositions :
    ∀ (A D C : Type) (imputed withinPurpose : A → D → Prop) (presupposes : D → C → Prop)
      (knownInPurpose : A → C → Prop), (∀ (a : A) (d : D), (imputed a d) → (withinPurpose a d)) →
      (∀ (a : A) (d : D) (c : C), (withinPurpose a d) → (presupposes d c) → (knownInPurpose a c))
      → ∀ (a : A) (d : D), (∃ (c : C), (presupposes d c) ∧ ¬knownInPurpose a c) → ¬imputed a d := by
  intro A D C imputed withinPurpose presupposes knownInPurpose right knows a d missing h
  obtain ⟨c,required,unknown⟩ := missing
  exact unknown (knows a d c (right a d h) required)

/-- §§117–118 and §118 remark, first printing, pp. 113–115. Oedipus appears at the end of the
remark. Hegel says that heroic self-consciousness has not yet reflected on the distinction
between the entire deed and action in relation to purpose and knowledge. The second premise
comes from §117. The comparison is conditional on an aspect that exceeds the purpose. -/
theorem theWholeDeedInHeroicSelfConsciousness :
    ∀ (A D C : Type) (heroic : A → Prop) (deedOf : D → A → Prop) (belongsTo : C → D → Prop)
      (takesOn withinPurpose imputedUnderRightOfKnowledge : A → C → Prop), (∀ (a : A) (d : D),
      (heroic a) → (deedOf d a) → (∀ (c : C), (belongsTo c d) → (takesOn a c))) → (∀ (a : A) (c :
      C), (imputedUnderRightOfKnowledge a c) → (withinPurpose a c)) → ∀ (a : A) (d : D), (heroic
      a) → (deedOf d a) → (∃ (c : C), (belongsTo c d) ∧ ¬withinPurpose a c) → (∃ (c : C), (takesOn
      a c) ∧ ¬imputedUnderRightOfKnowledge a c) := by
  intro A D C heroic deedOf belongsTo takesOn withinPurpose imputedUnderRightOfKnowledge whole limit a d h mine part
  obtain ⟨c,hd,outside⟩ := part
  exact ⟨c,whole a d h mine c hd,fun charged => outside (limit a c charged)⟩

/-- §118 and remark, first printing, pp. 113–114. The premise concerns what Hegel calls
remote, foreign consequences. He immediately discusses the indeterminacy in distinguishing
necessary and contingent effects in the finite world. The proof presumes a consequence has
already been identified as foreign. -/
theorem consequencesAndExternalForces :
    ∀ (A C : Type) (consequence itsOwn addedFromOutside chargeable : A → C → Prop), (∀ (a : A) (c
      : C), (addedFromOutside a c) → (consequence a c) ∧ ¬itsOwn a c) → (∀ (a : A) (c : C),
      (chargeable a c) → (itsOwn a c)) → ∀ (a : A), (∃ (c : C), (addedFromOutside a c)) → (∃ (c :
      C), (consequence a c) ∧ ¬chargeable a c) := by
  intro A C consequence itsOwn addedFromOutside chargeable foreignEffect limit a extra
  obtain ⟨c,e⟩ := extra
  obtain ⟨effect,alien⟩ := foreignEffect a c e
  exact ⟨c,effect,fun attributed => alien (limit a c attributed)⟩

/-- §118 remark, first printing, p. 114. The remark objects to a principle of disregarding
consequences. The ground for this objection is that in its immanent consequences the action
displays its own nature. -/
theorem consequencesManifestingTheAction :
    ∀ (A C : Type) (unfolds manifests mayDisregard : A → C → Prop), (∀ (a : A) (c : C), (unfolds a
      c) → (manifests a c)) → (∀ (a : A) (c : C), (manifests a c) → ¬mayDisregard a c) → ∀ (a :
      A), (∃ (c : C), (unfolds a c)) → ¬(∀ (c : C), (unfolds a c) → (mayDisregard a c)) := by
  intro A C unfolds manifests mayDisregard shows matters a one all
  obtain ⟨c,h⟩ := one
  exact matters a c (shows a c h) (all c h)

end PhilosophyLean.RightDevelopment.Morality

namespace PhilosophyLean.RightDevelopment.Intention

/-- §119 remark, first printing, pp. 116–117. Hegel contrasts a bare report of contact with
one small point and the judgment giving the deed its general predicate. The capacity for
extension is attributed to the wood in his example. The formalization concerns the character
of the action, leaving the actual extent of a fire undetermined. -/
theorem thePointOfWoodOnFire :
    ∀ (A X : Type) (arson : A → Prop) (ignites includesSpread : A → X → Prop) (wood
      capableOfSpreading : X → Prop), (∀ (a : A), (arson a) → (∃ (x : X), (wood x) ∧ (ignites a
      x))) → (∀ (x : X), (wood x) → (capableOfSpreading x)) → (∀ (a : A) (x : X), (arson a) →
      (ignites a x) → (capableOfSpreading x) → (includesSpread a x)) → ∀ (a : A), (arson a) → (∃
      (x : X), (ignites a x) ∧ (includesSpread a x)) := by
  intro A X arson ignites includesSpread wood capableOfSpreading point material nature a act
  obtain ⟨x,w,fire⟩ := point a act
  exact ⟨x,fire,nature a x act fire (material x w)⟩

/-- §119 remark, first printing, p. 117. The example immediately after the point of wood
concerns what individuality means in a living being. The restriction to murder is retained in
the premise connecting the injury to the organ with the injury to life. -/
theorem injuryToLifeInTheOrgan :
    ∀ (A X L : Type) (murder : A → Prop) (injures : A → X → Prop) (organOf lifePresentIn : X → L →
      Prop) (injuresLife : A → L → Prop), (∀ (a : A), (murder a) → (∃ (x : X) (l : L), (injures a
      x) ∧ (organOf x l))) → (∀ (x : X) (l : L), (organOf x l) → (lifePresentIn x l)) → (∀ (a : A)
      (x : X) (l : L), (murder a) → (injures a x) → (lifePresentIn x l) → (injuresLife a l)) → ∀
      (a : A), (murder a) → (∃ (x : X) (l : L), (injures a x) ∧ (organOf x l) ∧ (injuresLife a l)) := by
  intro A X L murder injures organOf lifePresentIn injuresLife point present harm a h
  obtain ⟨x,l,wound,organ⟩ := point a h
  exact ⟨x,l,wound,organ,harm a x l h wound (present x l organ)⟩

/-- §§121–123, first printing, pp. 118–119. Section 122 says a finite end can in turn be
reduced to a means, and so on without end. The induction constructs a segment of any specified
length. It assigns no rank to the purposes. Section 123 goes on to the particular content of
the ends. -/
theorem finitePurposesAsMeans :
    ∀ (P : Type) (finiteEnd : P → Prop) (canServe : P → P → Prop) (p : P), (finiteEnd p) → (∀ (q :
      P), (finiteEnd q) → (∃ (r : P), (finiteEnd r) ∧ (canServe q r))) → ∀ (n : Nat), ∃ (f : Nat →
      P), (f 0) = p ∧ (finiteEnd ((f n))) ∧ (∀ (i : Nat), i < n → (canServe ((f i)) ((f (i +
      1))))) := by
  intro P finiteEnd canServe p hp more n
  induction n with
  | zero => exact ⟨fun _ => p,rfl,hp,fun i h => False.elim (Nat.not_lt_zero i h)⟩
  | succ n ih =>
    obtain ⟨f,start,last,steps⟩ := ih
    obtain ⟨r,fin,next⟩ := more (f n) last
    let g := fun i => if i = n + 1 then r else f i
    refine ⟨g,?_,?_,?_⟩
    · simpa [g] using start
    · simpa [g] using fin
    · intro i h
      by_cases eq : i = n
      · subst i
        have ne : n ≠ n + 1 := by omega
        simpa [g,ne] using next
      · have lt : i < n := by omega
        have ne : i ≠ n + 1 := by omega
        have ne' : i + 1 ≠ n + 1 := by omega
        simpa only [g,if_neg ne,if_neg ne'] using steps i lt

/-- §124 and remark, first printing, pp. 119–121. Hegel expressly rejects the mutual exclusion
of objective and subjective purposes. He also criticizes the further inference that an
objective end was merely a means to the satisfaction that accompanied its achievement. The
proof concerns the first claim. -/
theorem satisfactionInAValidPurpose :
    ∀ (A E : Type) (valid : E → Prop) (executes satisfiedIn : A → E → Prop), (∀ (a : A) (e : E),
      (executes a e) → (valid e) → (satisfiedIn a e)) → ∀ (a : A), (∃ (e : E), (executes a e) ∧
      (valid e)) → ¬(∀ (e : E), (executes a e) → (satisfiedIn a e) → ¬valid e) := by
  intro A E valid executes satisfiedIn both a done excludes
  obtain ⟨e,act,good⟩ := done
  exact excludes e act (both a e act good) good

/-- §§125–126, first printing, pp. 121–123. Section 125 expands the particular purpose to the
welfare of others. Section 126 expressly applies the limit to both. The remark specifies the
standpoint of formal right and particular welfare from which this claim is made. -/
theorem welfareAsAnIntention :
    ∀ (A I : Type) (intentionOf : I → A → Prop) (ownWelfare othersWelfare welfare : I → Prop)
      (wrong : A → Prop) (justifies : I → A → Prop), (∀ (i : I), (ownWelfare i) ∨ (othersWelfare
      i) → (welfare i)) → (∀ (a : A) (i : I), (wrong a) → (intentionOf i a) → (welfare i) →
      ¬justifies i a) → ∀ (a : A), (wrong a) → ¬(∃ (i : I), (intentionOf i a) ∧ ((ownWelfare i) ∨
      (othersWelfare i)) ∧ (justifies i a)) := by
  intro A I intentionOf ownWelfare othersWelfare welfare wrong justifies includes limit a h one
  obtain ⟨i,aim,good,defense⟩ := one
  exact limit a i h aim (includes i good) defense

/-- §127, first printing, p. 123. Hegel gathers the particular interests of natural will into
personal existence as life. What is at stake for life is the entire loss of right. The second
premise formulates his judgment of right in that situation. It gives no decision procedure for
ranking possible remedies. -/
theorem theClaimOfLifeInExtremeDanger :
    ∀ (L P : Type) (inExtremity totalLoss : L → Prop) (propertyOfAnother limitedInjury : P → Prop)
      (collision rightOfNecessity : L → P → Prop), (∀ (l : L), (inExtremity l) → (totalLoss l)) →
      (∀ (l : L) (p : P), (inExtremity l) → (propertyOfAnother p) → (collision l p) → (totalLoss
      l) → (limitedInjury p) → (rightOfNecessity l p)) → ∀ (l : L), (inExtremity l) → (∃ (p : P),
      (propertyOfAnother p) ∧ (collision l p) ∧ (limitedInjury p)) → (∃ (p : P), (collision l p) ∧
      (rightOfNecessity l p)) := by
  intro L P inExtremity totalLoss propertyOfAnother limitedInjury collision rightOfNecessity life claim l danger one
  obtain ⟨p,other,clash,limited⟩ := one
  exact ⟨p,clash,claim l p danger other clash (life l danger) limited⟩

/-- §§95, 127, first printing, pp. 93–94, 123. The end of §127 expressly preserves the
capacity for right of the person injured in this property. This allows a precise comparison
with the denial of that capacity in the account of crime in §95. -/
theorem recognitionOfTheInjuredOwner :
    ∀ (C A : Type) (necessity : C → Prop) (ownerInjured capacityRecognized capacityDenied : C → A
      → Prop), (∀ (c : C) (a : A), (necessity c) → (ownerInjured c a) → (capacityRecognized c a))
      → (∀ (c : C) (a : A), (capacityRecognized c a) → ¬capacityDenied c a) → ∀ (c : C),
      (necessity c) → (∃ (a : A), (ownerInjured c a)) → (∃ (a : A), (ownerInjured c a) ∧
      (capacityRecognized c a) ∧ ¬capacityDenied c a) := by
  intro C A necessity ownerInjured capacityRecognized capacityDenied limited excludes c need someOwner
  obtain ⟨a,injured⟩ := someOwner
  have recognized := limited c a need injured
  exact ⟨a,injured,recognized,excludes c a recognized⟩

/-- §127 remark, first printing, pp. 123–124. Hegel lists tools of a trade, agricultural
implements and clothing. He includes provision for subsistence even in accordance with the
debtor's station. The proof takes the identification of the means to be retained as given. -/
theorem retainingTheMeansOfLivelihood :
    ∀ (D X : Type) (inEstate neededForLivelihood leftToDebtor collected : D → X → Prop), (∀ (d :
      D) (x : X), (inEstate d x) → (neededForLivelihood d x) → (leftToDebtor d x)) → (∀ (d : D) (x
      : X), (leftToDebtor d x) → ¬collected d x) → ∀ (d : D), (∃ (x : X), (inEstate d x) ∧
      (neededForLivelihood d x)) → ¬(∀ (x : X), (inEstate d x) → (collected d x)) := by
  intro D X inEstate neededForLivelihood leftToDebtor collected reserve exclude d need full
  obtain ⟨x,asset,necessary⟩ := need
  exact exclude d x (reserve d x asset necessary) (full x asset)

end PhilosophyLean.RightDevelopment.Intention

namespace PhilosophyLean.RightDevelopment.Conscience

/-- §§128–130, first printing, pp. 124–126. Section 129 says the moments are preserved in
their essence as their independent standing is sublated. Section 130 explicitly states both
exclusions and qualifies welfare as universal in accordance with freedom. The proof uses these
as necessary conditions. -/
theorem whatIsPreservedInTheGood :
    ∀ (G : Type) (good includesRight includesWelfare : G → Prop), (∀ (g : G), (good g) →
      (includesRight g)) → (∀ (g : G), (good g) → (includesWelfare g)) → ∀ (g : G),
      ((includesWelfare g) ∧ ¬includesRight g) ∨ ((includesRight g) ∧ ¬includesWelfare g) → ¬good
      g := by
  intro G good includesRight includesWelfare right welfare g lacks h
  cases lacks with
  | inl first => exact first.2 (right g h)
  | inr second => exact second.2 (welfare g h)

/-- §§129–131, first printing, pp. 125–126. The final clause of §131 makes subjective will the
mediation of the good. The demands that precede it bear on what this will ought to do. The
premises keep actuality and obligation distinct. -/
theorem theWillThroughWhichTheGoodIsActual :
    ∀ (G W : Type) (actualGood : G → Prop) (mediatedBy : G → W → Prop) (subjective : W → Prop)
      (oughtToAimAt oughtToAccomplish : W → G → Prop), (∀ (g : G), (actualGood g) → (∃ (w : W),
      (subjective w) ∧ (mediatedBy g w))) → (∀ (g : G) (w : W), (subjective w) → (mediatedBy g w)
      → (oughtToAimAt w g) ∧ (oughtToAccomplish w g)) → ∀ (g : G), (actualGood g) → (∃ (w : W),
      (mediatedBy g w) ∧ (oughtToAimAt w g) ∧ (oughtToAccomplish w g)) := by
  intro G W actualGood mediatedBy subjective oughtToAimAt oughtToAccomplish through demand g real
  obtain ⟨w,subj,mediates⟩ := through g real
  exact ⟨w,mediates,demand g w subj mediates⟩

/-- §132 and remark, first printing, pp. 126–129. Hegel distinguishes insight into the good
from the knowledge considered in §117. In the judicial context he introduces acquaintance with
the binding law, then discusses publicity of laws and common customs. The proof states what
knowledge is in question, leaving actual knowledge open. -/
theorem knowledgeOfLawInJudicialImputation :
    ∀ (A D L : Type) (judicial : A → D → Prop) (lawInForceFor : L → D → Prop) (knowledgeAtIssue
      familiarityAtIssue : A → L → Prop), (∀ (a : A) (d : D) (l : L), (judicial a d) →
      (lawInForceFor l d) → (knowledgeAtIssue a l)) → (∀ (a : A) (l : L), (knowledgeAtIssue a l) →
      (familiarityAtIssue a l)) → ∀ (a : A) (d : D), (judicial a d) → (∃ (l : L), (lawInForceFor l
      d)) → (∃ (l : L), (lawInForceFor l d) ∧ (familiarityAtIssue a l)) := by
  intro A D L judicial lawInForceFor knowledgeAtIssue familiarityAtIssue law sense a d context existsLaw
  obtain ⟨l,applies⟩ := existsLaw
  exact ⟨l,applies,sense a l (law a d l context applies)⟩

/-- §§133–135, first printing, pp. 129–131. In §134 Hegel explicitly asks what duty is. Doing
right and taking care for one's own welfare and that of others are the first determinations
mentioned. The opening sentence of §135 says these determinations are not contained in duty
itself. -/
theorem theDeterminatePurposeOfAnAct :
    ∀ (A C : Type) (action : A → Prop) (specificContent : A → C → Prop) (givenByDutyAlone : C →
      Prop), (∀ (a : A), (action a) → (∃ (c : C), (specificContent a c))) → (∀ (a : A) (c : C),
      (action a) → (specificContent a c) → ¬givenByDutyAlone c) → ∀ (a : A), (action a) → ¬(∀ (c :
      C), (specificContent a c) → (givenByDutyAlone c)) := by
  intro A C action specificContent givenByDutyAlone has lacks a act all
  obtain ⟨c,required⟩ := has a act
  exact lacks a c act required (all c required)

/-- §§136–139, first printing, pp. 132–135. In §137 true conscience is the disposition to will
what is good in and for itself. The determination of its content matters here. Hegel locates
the system of these principles and its unity with subjective knowledge in ethical life. -/
theorem conscienceAndDeterminatePrinciples :
    ∀ (S P : Type) (trueConscience : S → Prop) (fixedPrincipleOf : P → S → Prop) (objective : P →
      Prop), (∀ (s : S), (trueConscience s) → (∃ (p : P), (fixedPrincipleOf p s))) → (∀ (s : S) (p
      : P), (trueConscience s) → (fixedPrincipleOf p s) → (objective p)) → ∀ (s : S), ¬(∃ (p : P),
      (fixedPrincipleOf p s) ∧ (objective p)) → ¬trueConscience s := by
  intro S P trueConscience fixedPrincipleOf objective principles determinate s absent trueOf
  obtain ⟨p,h⟩ := principles s trueOf
  exact absent ⟨p,h,determinate s p trueOf h⟩

/-- §140 and remark a–b, first printing, pp. 137–140. Hegel distinguishes the knowledge of the
universal, the contrary particular willing, and the comparison by which the subject knows its
own willing as evil. The formula reads these as a joint characterization in this passage. The
final predicate includes the untruthfulness of the appearance presented to others. -/
theorem badConscienceAndTheAppearanceOfGoodness :
    ∀ (A D : Type) (knowsTheUniversal willsWhatOpposesIt compares badConscience
      presentsAsGoodToOthers hypocrisy : A → D → Prop), (∀ (a : A) (d : D), (badConscience a d) ↔
      (knowsTheUniversal a d) ∧ (willsWhatOpposesIt a d) ∧ (compares a d)) → (∀ (a : A) (d : D),
      (hypocrisy a d) ↔ (badConscience a d) ∧ (presentsAsGoodToOthers a d)) → ∀ (a : A) (d : D),
      (hypocrisy a d) ↔ ((knowsTheUniversal a d) ∧ (willsWhatOpposesIt a d) ∧ (compares a d)) ∧
      (presentsAsGoodToOthers a d) := by
  intro A D knowsTheUniversal willsWhatOpposesIt compares badConscience presentsAsGoodToOthers hypocrisy elements appearance a d
  rw [appearance a d, elements a d]

/-- §140 remark c, first printing, pp. 140–141. The first premise reports the position under
discussion. Hegel illustrates it with the opinion of a theologian and other judgments that are
known to diverge from it. He then notes the choice involved in taking a particular reason as
decisive. -/
theorem aGroundInTheAccountOfProbabilism :
    ∀ (A G : Type) (available inFavour : A → G → Prop) (atOdds : G → G → Prop) (permitted
      conscienceAtRest : A → Prop), (∀ (a : A), (∃ (g : G), (available a g) ∧ (inFavour a g)) →
      (permitted a) ∧ (conscienceAtRest a)) → ∀ (a : A), (∃ (g h : G), (available a g) ∧ (inFavour
      a g) ∧ (available a h) ∧ (atOdds g h)) → (permitted a) ∧ (conscienceAtRest a) ∧ (∃ (g h :
      G), (available a g) ∧ (available a h) ∧ (atOdds g h)) := by
  intro A G available inFavour atOdds permitted conscienceAtRest rule a grounds
  obtain ⟨g,h,haveG,forG,haveH,differ⟩ := grounds
  obtain ⟨allowed,rest⟩ := rule a ⟨g,haveG,forG⟩
  exact ⟨allowed,rest,g,h,haveG,haveH,differ⟩

/-- §140 remark d, first printing, pp. 141–143. Hegel himself gives this example. The second
premise is the step he criticizes, from a positive aspect that the subject takes as its
intention to the determination of the action as good. -/
theorem stealingToGiveToThePoor :
    ∀ (A : Type) (steals intendsAlms positiveIntention countedAsGood : A → Prop), (∀ (a : A),
      (intendsAlms a) → (positiveIntention a)) → (∀ (a : A), (positiveIntention a) →
      (countedAsGood a)) → (∃ (a : A), (steals a) ∧ (intendsAlms a)) → (∃ (a : A), (steals a) ∧
      (countedAsGood a)) := by
  intro A steals intendsAlms positiveIntention countedAsGood alms test fact
  obtain ⟨a,theft,aim⟩ := fact
  exact ⟨a,theft,test a (alms a aim)⟩

/-- §140 remark d, first printing, pp. 143–145. Hegel first specifies the sense in which the
value of a means is given in its end. The maxim under discussion is then applied to what would
injure something sacred in itself. The second premise interprets his reference to the
determinate objective boundary of crime. -/
theorem aCrimeAsAMeans :
    ∀ (A E : Type) (crime : A → Prop) (usedFor mereMeansTo hasItsValueOnlyFrom : A → E → Prop), (∀
      (a : A) (e : E), (mereMeansTo a e) → (hasItsValueOnlyFrom a e)) → (∀ (a : A) (e : E), (crime
      a) → ¬hasItsValueOnlyFrom a e) → ∀ (e : E), (∃ (a : A), (crime a) ∧ (usedFor a e)) → ¬(∀ (a
      : A), (usedFor a e) → (mereMeansTo a e)) := by
  intro A E crime usedFor mereMeansTo hasItsValueOnlyFrom means bound e one all
  obtain ⟨a,offense,use⟩ := one
  exact bound a e offense (means a e (all a use))

/-- §140 remark e, first printing, pp. 145–148. Hegel refers to the law presupposed in
speaking of error. He goes on to consider how a law could still be a measure if its binding
character depended entirely on its being taken into my conviction. -/
theorem lawAndThePossibilityOfError :
    ∀ (C L : Type) (canErr : C → Prop) (standardFor : L → C → Prop) (independent : L → Prop), (∀
      (c : C), (canErr c) → (∃ (l : L), (standardFor l c) ∧ (independent l))) → (∃ (c : C),
      (canErr c)) → ¬(∀ (l : L) (c : C), (standardFor l c) → ¬independent l) := by
  intro C L canErr standardFor independent needs one denies
  obtain ⟨c,h⟩ := one
  obtain ⟨l,measure,valid⟩ := needs c h
  exact denies l c measure valid

/-- §140 remark e, first printing, p. 149. At the end of e Hegel applies the proposed
principle to what others do in response to my act. What they regard as criminal is the very
act in question. He then describes how justice would appear to me as someone else's conviction
and as external force. -/
theorem applyingTheAppealToConvictionToOthers :
    ∀ (A D : Type) (actOf : D → A → Prop) (convincedOfCrime treatsAsCrime justifiedInTreatment : A
      → D → Prop), (∀ (i : A) (d : D), (convincedOfCrime i d) → (treatsAsCrime i d) →
      (justifiedInTreatment i d)) → ∀ (a : A) (d : D), (actOf d a) → (∃ (b : A), b ≠ a ∧
      (convincedOfCrime b d) ∧ (treatsAsCrime b d)) → (∃ (b : A), b ≠ a ∧ (actOf d a) ∧
      (treatsAsCrime b d) ∧ (justifiedInTreatment b d)) := by
  intro A D actOf convincedOfCrime treatsAsCrime justifiedInTreatment rule a d mine others
  obtain ⟨b,other,believes,treats⟩ := others
  exact ⟨b,other,mine,treats,rule b d believes treats⟩

/-- §140 remark f, first printing, pp. 149–153. The opening lines of f distinguish the
conversational practice Hegel attributes to Socrates. The stance described on p. 152 includes
the subject's enjoyment of its own superiority to the law. The formula is limited to how the
subject understands its power to decide. -/
theorem knowingTheLawAndHoldingItAtADistance :
    ∀ (S L D : Type) (ironicStance knowsLaw : S → L → Prop) (decides : S → L → D → Prop)
      (takesItselfFreeToDecide : S → L → D → Prop), (∀ (s : S) (l : L), (ironicStance s l) →
      (knowsLaw s l)) → (∀ (s : S) (l : L) (d : D), (ironicStance s l) → (decides s l d) → (∃ (e :
      D), d ≠ e ∧ (takesItselfFreeToDecide s l e))) → ∀ (s : S) (l : L), (ironicStance s l) → (∃
      (d : D), (decides s l d)) → (knowsLaw s l) ∧ (∃ (d e : D), (decides s l d) ∧ d ≠ e ∧
      (takesItselfFreeToDecide s l e)) := by
  intro S L D ironicStance knowsLaw decides takesItselfFreeToDecide knows canVary s l stance given
  obtain ⟨d,act⟩ := given
  obtain ⟨e,diff,possibility⟩ := canVary s l d stance act
  exact ⟨knows s l stance,d,e,act,diff,possibility⟩

/-- §141 and remark, first printing, pp. 153–155. Section 141 then identifies ethical life as
the concrete identity of the good and subjective will. The formula takes a determination
common to the two as a premise. Hegel refers the fuller account of the transition to the
Logic. -/
theorem determinationsOfTheGoodAndOfConscience :
    ∀ (D : Type) (determinationOfGood fromTheGoodItself determinationOfConscience universallyValid
      objective : D → Prop), (∀ (d : D), (determinationOfGood d) → (fromTheGoodItself d)) → (∀ (d
      : D), (determinationOfConscience d) → (universallyValid d) ∧ (objective d)) → (∃ (d : D),
      (determinationOfGood d) ∧ (determinationOfConscience d)) → (∃ (d : D), (fromTheGoodItself d)
      ∧ (universallyValid d) ∧ (objective d)) := by
  intro D determinationOfGood fromTheGoodItself determinationOfConscience universallyValid objective good conscience shared
  obtain ⟨d,g,c⟩ := shared
  exact ⟨d,good d g,conscience d c⟩

/-- §142, first printing, p. 156. The possessive in the reference to action in §142 points
back to the self-consciousness in which the good is known and willed. The common witness
records that connection. -/
theorem theLivingGoodInSelfConsciousness :
    ∀ (G S : Type) (livingGood : G → Prop) (activeIn knows wills realizes : S → G → Prop), (∀ (g :
      G), (livingGood g) → (∃ (s : S), (activeIn s g))) → (∀ (s : S) (g : G), (activeIn s g) →
      (knows s g) ∧ (wills s g)) → (∀ (s : S) (g : G), (activeIn s g) → (realizes s g)) → ∀ (g :
      G), (livingGood g) → (∃ (s : S), (knows s g) ∧ (wills s g) ∧ (realizes s g)) := by
  intro G S livingGood activeIn knows wills realizes place conscious acts g h
  obtain ⟨s,active⟩ := place g h
  obtain ⟨k,w⟩ := conscious s g active
  exact ⟨s,k,w,acts s g active⟩

end PhilosophyLean.RightDevelopment.Conscience

namespace PhilosophyLean.Spirit.SelfConsciousness

variable {A O : Type}

/-! Hegel, *Phänomenologie des Geistes*, GW 9, pp. 103–116.

The reconstruction separates what the text attributes to consciousness from what is
available only “for us.”  In particular, the existence of another self-consciousness
does not yet supply recognition.  Reciprocity, survival through negation, and the
servant's fear/service/formative labour are represented as explicit premises.
-/

/-- IV, ¶167, GW 9, 104. Hegel describes what is missing if the I merely distinguishes itself
from itself. Its difference vanishes as soon as it arises. He invokes the movement of return
from otherness to explain why a difference must also be there for consciousness. -/
theorem returnFromOtherness :
    ∀ (S D : Type) (selfAware returns : S → Prop) (distinguishes subsists : S → D → Prop) (s : S),
      (∀ (x : S), (selfAware x) → (returns x)) → (∀ (x : S), (returns x) → (∃ (d : D),
      (distinguishes x d) ∧ (subsists x d))) → (∀ (d : D), (distinguishes s d) → ¬subsists s d) →
      ¬returns s ∧ ¬selfAware s := by
  intro S D selfAware returns distinguishes subsists s movement needs vanishes
  have noReturn : ¬returns s := by
    intro h
    obtain ⟨d,diff,there⟩ := needs s h
    exact vanishes d diff there
  exact ⟨noReturn,fun h => noReturn (movement s h)⟩

/-- IV, ¶167, GW 9, 103–104. Hegel names the being of what is meant, the singularity and
universality of perception, and the empty inner of understanding. They persist in self-
consciousness as its own distinctions. The change concerns their status for consciousness. -/
theorem preservedAsMoments :
    ∀ (D : Type) (earlier retained moment essential : D → Prop), (∀ (d : D), (earlier d) →
      (retained d)) → (∀ (d : D), (earlier d) → (retained d) → (moment d)) → (∀ (d : D), (moment
      d) → ¬essential d) → (∀ (d : D), (earlier d) → (retained d) ∧ ¬essential d) := by
  intro D earlier retained moment essential keep status change d old
  have present := keep d old
  exact ⟨present,change d (status d old present)⟩

/-- IV, ¶¶167–168, GW 9, 104–105. At the end of paragraph 167 the first object is contrasted
with the self as essence. Paragraph 168 follows that first object. Its reflection into itself
is initially for us. The subject will experience its independence in satisfaction. -/
theorem objectOfDesireIsLiving :
    ∀ (A O : Type) (immediate negativeFor : A → O → Prop) (reflects living independent : O → Prop)
      (a : A), (∃ (o : O), (immediate a o)) → (∀ (o : O), (immediate a o) → (negativeFor a o) ∧
      (reflects o)) → (∀ (o : O), (reflects o) → (living o)) → (∀ (o : O), (living o) →
      (independent o)) → (∃ (o : O), (immediate a o) ∧ (negativeFor a o) ∧ (living o) ∧
      (independent o)) := by
  intro A O immediate negativeFor reflects living independent a givenObject account life stands
  obtain ⟨o,here⟩ := givenObject
  obtain ⟨marked,reflected⟩ := account o here
  have alive := life o reflected
  exact ⟨o,here,marked,alive,stands o alive⟩

/-- IV, ¶¶169–172, GW 9, 105–107. The individual sustains itself by consuming what it
excludes. It thereby removes the opposition through which it was for itself. Hegel's further
step is that dissolution is itself a differentiation of the living substance. Both claims
concern one life-process. -/
theorem lifeArticulatesItself :
    ∀ (P F : Type) (maintains consumesOther dissolves takesShape : P → F → Prop) (divides : P →
      Prop) (p : P), (∃ (f : F), (maintains p f)) → (∀ (f : F), (maintains p f) → (consumesOther p
      f)) → (∀ (f : F), (consumesOther p f) → (dissolves p f)) → (∀ (f : F), (dissolves p f) →
      (divides p)) → (∀ (q : P), (divides q) → (∃ (g : F), (takesShape q g))) → (∃ (f g : F),
      (maintains p f) ∧ (dissolves p f) ∧ (takesShape p g)) := by
  intro P F maintains consumesOther dissolves takesShape divides p kept use endOpp divide form
  obtain ⟨f,here⟩ := kept
  have dissolved := endOpp f (use f here)
  obtain ⟨g,shaped⟩ := form p (divide f dissolved)
  exact ⟨f,g,here,dissolved,shaped⟩

/-- ¶¶174–175. Satisfaction depends on the object it cancels. -/
def Satisfaction (present cancelled : O → Prop) :=
  ∃ o, present o ∧ cancelled o

theorem desire_depends_on_its_object (present cancelled : O → Prop)
    (through : ∀ o, cancelled o → present o) :
    Satisfaction present cancelled ↔ ∃ o, cancelled o :=
  ⟨fun ⟨x,_,h⟩ => ⟨x,h⟩, fun ⟨x,h⟩ => ⟨x,through x h,h⟩⟩

/-- ¶175. Both the object and desire recur. No identity of tokens is assumed. -/
theorem independent_object_regenerates {present cancelled later : O → Prop}
    (desire : Prop) (s : Satisfaction present cancelled)
    (renew : ∀ o, cancelled o → desire ∧ ∃ y, later y) :
    desire ∧ ∃ x y, present x ∧ cancelled x ∧ later y := by
  obtain ⟨x,h,c⟩ := s
  obtain ⟨d,y,hy⟩ := renew x c
  exact ⟨d,x,y,h,c,hy⟩

/-- IV, ¶176, GW 9, 108. Hegel grants that even a merely living shape cancels its independence
in the life-process. What ceases with the difference is the shape as this independent shape.
His argument turns on what continues in negation. -/
theorem disappearanceOfTheLivingShape :
    ∀ (O : Type) (merelyLiving cancels remains adequate : O → Prop), (∀ (x : O), (merelyLiving x)
      → (cancels x) → ¬remains x) → (∀ (x : O), (adequate x) → (cancels x) ∧ (remains x)) → (∃ (x
      : O), (merelyLiving x) ∧ (cancels x)) → (∃ (x : O), (cancels x) ∧ ¬remains x) ∧ (∀ (x : O),
      (adequate x) → ¬merelyLiving x) := by
  intro O merelyLiving cancels remains adequate lost need actual
  obtain ⟨x,shape,act⟩ := actual
  refine ⟨⟨x,act,lost x shape act⟩,?_⟩
  intro y h live
  exact lost y live (need y h).1 (need y h).2

/-- IV, ¶¶175–177, GW 9, 108–109. Desire has experienced its dependence on the object. Hegel
now requires negation by the object itself with independence retained in negation. He calls
such an object a living self-consciousness. The two have yet to undergo the movement of
recognition. -/
theorem satisfactionInAnotherSelf :
    ∀ (A : Type) (satisfiedIn otherFor : A → A → Prop) (negatesItself independentInNegation
      selfConscious : A → Prop) (a : A), (∀ (x : A), (satisfiedIn a x) → (otherFor a x) ∧
      (negatesItself x)) → (∀ (x : A), (satisfiedIn a x) → (negatesItself x) →
      (independentInNegation x)) → (∀ (x : A), (negatesItself x) → (independentInNegation x) →
      (selfConscious x)) → (∀ (x : A), (satisfiedIn a x) → (otherFor a x) ∧ (selfConscious x)) := by
  intro A satisfiedIn otherFor negatesItself independentInNegation selfConscious a need stay account x h
  obtain ⟨other,neg⟩ := need x h
  exact ⟨other,account x neg (stay x h neg)⟩

/-- IV A, ¶¶182–184, GW 9, 110. Hegel first narrates the movement as the act of one side. He
then specifies what each does, what it asks of the other and what it sees the other do. The
same action description connects these three clauses. -/
theorem actionAskedOfTheOther :
    ∀ (A D : Type) (enacted : A → A → Prop) (asks sees : A → A → D → Prop) (does : A → D → Prop),
      (∀ (x y : A) (d : D), (enacted x y) → (asks x y d) → (does x d)) → (∀ (x y : A) (d : D),
      (enacted x y) → (does x d) → (sees x y d)) → (∀ (x y : A) (d : D), (sees x y d) → (does y
      d)) → (∀ (a b : A) (d : D), (enacted a b) → (asks a b d) → (does a d) ∧ (does b d) ∧ (sees a
      b d)) := by
  intro A D enacted asks sees does own attends fact a b d joint demand
  have performed := own a b d joint demand
  have observed := attends a b d joint performed
  exact ⟨performed,fact a b d observed,observed⟩

/-- IV A, ¶¶182–183, GW 9, 110. Hegel calls a unilateral action futile because the other is
independently for itself. The first side can do what it asks and still lacks the other side's
act. The conclusion concerns completion of the shared movement. -/
theorem onePartyCannotPerformForBoth :
    ∀ (A D : Type) (enacted : A → A → Prop) (asks sees : A → A → D → Prop) (does : A → D → Prop)
      (a b : A) (d : D), (∀ (x y : A) (u : D), (enacted x y) → (asks x y u) → (does x u)) → (∀ (x
      y : A) (u : D), (enacted x y) → (does x u) → (sees x y u)) → (∀ (x y : A) (u : D), (sees x y
      u) → (does y u)) → (asks a b d) → (does a d) → ¬does b d → (does a d) ∧ ¬enacted a b ∧ ¬sees
      a b d := by
  intro A D enacted asks sees does a b d own attends fact demand did missing
  have required := actionAskedOfTheOther A D enacted asks sees does own attends fact
  exact ⟨did,fun h => missing (required a b d h demand).2.1,fun h => missing (fact a b d h)⟩

/-- IV A, ¶¶179–181, 184, GW 9, 109–110. Hegel explains the double meaning of return before
redescribing the movement as the action of both. The first gets itself back and gives the
other self-consciousness back to itself because it cancels its own being in the other. -/
theorem returnAlsoReleasesTheOther :
    ∀ (A : Type) (findsSelfIn cancelsOtherness cancelsBeingIn returnsThrough releases : A → A →
      Prop), (∀ (x y : A), (findsSelfIn x y) → (cancelsOtherness x y) → (cancelsBeingIn x y)) → (∀
      (x y : A), (cancelsOtherness x y) → (returnsThrough x y)) → (∀ (x y : A), (cancelsBeingIn x
      y) → (releases x y)) → (∀ (a b : A), (findsSelfIn a b) → (cancelsOtherness a b) →
      (returnsThrough a b) ∧ (releases a b)) := by
  intro A findsSelfIn cancelsOtherness cancelsBeingIn returnsThrough releases inOther returns free a b finds act
  exact ⟨returns a b act,free a b (inOther a b finds act)⟩

/-- IV A, ¶¶185–186, GW 9, 110–111. Paragraph 185 announces the appearance of inequality.
Hegel begins his account of the encounter with a condition shared by the two individuals. Each
is sunk in life for the other and has yet to exhibit itself to the other as pure being-for-
self. -/
theorem certaintyBeforeTheTest :
    ∀ (A : Type) (certain : A → Prop) (appearsAsThing showsIndependence verified : A → A → Prop)
      (a b : A), (certain a) → (certain b) → (appearsAsThing a b) → (appearsAsThing b a) → (∀ (x y
      : A), (appearsAsThing x y) → ¬showsIndependence x y) → (∀ (x y : A), (verified x y) →
      (showsIndependence y x)) → ((certain a) ∧ ¬verified a b) ∧ ((certain b) ∧ ¬verified b a) := by
  intro A certain appearsAsThing showsIndependence verified a b ca cb ab ba immediate needs
  exact ⟨⟨ca,fun h => immediate b a ba (needs a b h)⟩,
    ⟨cb,fun h => immediate a b ab (needs b a h)⟩⟩

/-- IV A, ¶¶187–189, GW 9, 111–112. Death is a natural negation. It destroys the independence
that the negation of consciousness would preserve. Hegel describes the failure as a breakdown
of the exchange in which each gives the other back to itself. -/
theorem deathEndsTheExchange :
    ∀ (A : Type) (falls survives : A → Prop) (returnsThrough achieved : A → A → Prop) (a b : A),
      (∀ (x : A), (falls x) → ¬survives x) → (∀ (x y : A), (returnsThrough x y) → (survives x) ∧
      (survives y)) → (∀ (x y : A), (achieved x y) → (returnsThrough x y)) → ((falls a) ∨ (falls
      b)) → ¬returnsThrough a b ∧ ¬returnsThrough b a ∧ ¬achieved a b ∧ ¬achieved b a := by
  intro A falls survives returnsThrough achieved a b death needs exchange fatal
  have lost : ¬(survives a ∧ survives b) :=
    fun h => fatal.elim (fun f => death a f h.1) (fun f => death b f h.2)
  have left : ¬returnsThrough a b := fun h => lost (needs a b h)
  have right : ¬returnsThrough b a := fun h => lost (needs b a h).symm
  exact ⟨left,right,fun h => left (exchange a b h),fun h => right (exchange b a h)⟩

/-- IV A, ¶¶186–188, GW 9, 111–112. Hegel explicitly allows that an individual who has not
risked life may be recognized as a person. His qualification concerns the truth of that
recognition as recognition of an independent self-consciousness. The domain here includes the
case he allows. -/
theorem riskingLifeAndBeingRecognizedAsAPerson :
    ∀ (A : Type) (asPerson asIndependent provedFreedom risked : A → Prop), (∀ (x : A),
      (asIndependent x) → (provedFreedom x)) → (∀ (x : A), (provedFreedom x) → (risked x)) → (∃ (x
      : A), (asPerson x) ∧ ¬risked x) → (∃ (x : A), (asPerson x) ∧ ¬asIndependent x) ∧ (∀ (x : A),
      (asIndependent x) → (risked x)) := by
  intro A asPerson asIndependent provedFreedom risked recognition test possible
  obtain ⟨x,person,safe⟩ := possible
  have must := fun y h => test y (recognition y h)
  exact ⟨⟨x,person,fun h => safe (must x h)⟩,must⟩

/-- IV A, ¶¶190–192, GW 9, 113–114. Hegel finds a moment of recognition in the servant's own
action on himself. The missing moment concerns what the lord does to himself and what the
servant does to the lord. The action here is the setting aside of a claim to independent
being-for-self. -/
theorem unequalActionInLordship :
    ∀ (A : Type) (setsAside proper : A → A → Prop) (lord servant : A), (setsAside lord servant) →
      (setsAside servant servant) → (∀ (x y : A), (proper x y) → (setsAside x y) → (setsAside x
      x)) → (∀ (x y : A), (proper x y) → (setsAside y y) → (setsAside y x)) → ((proper lord
      servant) → (setsAside lord lord) ∧ (setsAside servant lord)) ∧ (¬setsAside lord lord ∨
      ¬setsAside servant lord → ¬proper lord servant) := by
  intro A setsAside proper lord servant ls ss first second
  have both : proper lord servant → setsAside lord lord ∧ setsAside servant lord :=
    fun h => ⟨first lord servant h ls,second lord servant h ss⟩
  exact ⟨both,fun missing h => missing.elim (fun no => no (both h).1) (fun no => no (both h).2)⟩

/-- ¶190. In enjoyment mediated by service, the servant works on what
    still has independence for him. The mediating relation is explicit. -/
theorem mediated_enjoyment (enjoys works resists : O → Prop)
    (via : O → O → Prop) (o : O) (use : enjoys o)
    (middle : ∀ x, enjoys x → ∃ y, via x y ∧ works y)
    (stands : ∀ y, works y → resists y) :
    ∃ y, via o y ∧ works y ∧ resists y := by
  obtain ⟨y,m,w⟩ := middle o use
  exact ⟨y,m,w,stands y w⟩

/-- ¶192. The very consciousness from which the lord's certainty comes
    is dependent. This is a claim about the relation just described. -/
theorem dependent_confirmation (confirms independent : A → Prop)
    (actual : ∃ s, confirms s) (bound : ∀ s, confirms s → ¬ independent s) :
    (∃ s, confirms s ∧ ¬ independent s) ∧ ¬ ∃ s, confirms s ∧ independent s := by
  obtain ⟨s,h⟩ := actual
  exact ⟨⟨s,h,bound s h⟩,fun ⟨t,q,i⟩ => bound t q i⟩

/-- IV A, ¶¶190, 195, GW 9, 113–115. The side of the thing's independence fell to the servant
in the account of enjoyment. Hegel now appeals to this very independence to explain why the
negative relation takes objective form and persists. -/
theorem labourHoldsBackDisappearance :
    ∀ (A O F : Type) (works negates stands : A → O → Prop) (gives : A → O → F → Prop) (lasts : O →
      F → Prop) (a : A), (∃ (o : O), (works a o)) → (∀ (o : O), (works a o) → (negates a o) ∧
      (stands a o)) → (∀ (o : O), (negates a o) → (stands a o) → (∃ (f : F), (gives a o f))) → (∀
      (o : O) (f : F), (stands a o) → (gives a o f) → (lasts o f)) → (∃ (o : O) (f : F), (works a
      o) ∧ (negates a o) ∧ (stands a o) ∧ (gives a o f) ∧ (lasts o f)) := by
  intro A O F works negates stands gives lasts a labour relation shapes endures
  obtain ⟨o,worked⟩ := labour
  obtain ⟨negative,independent⟩ := relation o worked
  obtain ⟨f,form⟩ := shapes o negative independent
  exact ⟨o,f,worked,negative,independent,form,endures o f independent form⟩

/-- ¶¶194–196. Fear concerns the whole being of this consciousness.
    In service its attachments are worked through. In shaping the thing
    it comes to see its own activity in an enduring form. -/
theorem fear_service_formation_are_jointly_required
    (reflection fear service forming lived visible : Prop)
    (depth : reflection → fear) (actual : reflection → lived)
    (object : reflection → visible) (throughService : lived → service)
    (throughForm : visible → forming) :
    reflection → fear ∧ service ∧ forming :=
  fun h => ⟨depth h,throughService (actual h),throughForm (object h)⟩

theorem fear_alone_is_formal (fear service lived : Prop) (felt : fear)
    (requiresService : lived → service) (absent : ¬ service) : fear ∧ ¬ lived :=
  ⟨felt,fun h => absent (requiresService h)⟩

theorem fear_without_formation (fear forming visible : Prop) (felt : fear)
    (requiresForm : visible → forming) (absent : ¬ forming) : fear ∧ ¬ visible :=
  ⟨felt,fun h => absent (requiresForm h)⟩

end PhilosophyLean.Spirit.SelfConsciousness

namespace PhilosophyLean.RightDevelopment.EthicalLife

/-- §§144–145, first printing, pp. 156–157. The premise speaks of the distinctions of ethical
substance determined by the concept. The next paragraph calls the system of these
determinations its rationality. Existing enactments are not used to define that system. -/
theorem theDeterminateContentOfEthicalLife :
    ∀ (S D : Type) (concrete : S → Prop) (distinguishes lawOrInstitution : S → D → Prop)
      (determinedByConcept fixedContent : D → Prop), (∀ (s : S), (concrete s) → (∃ (d : D),
      (distinguishes s d) ∧ (determinedByConcept d))) → (∀ (s : S) (d : D), (distinguishes s d) →
      (determinedByConcept d) → (fixedContent d) ∧ (lawOrInstitution s d)) → ∀ (s : S), (concrete
      s) → (∃ (d : D), (determinedByConcept d) ∧ (fixedContent d) ∧ (lawOrInstitution s d)) := by
  intro S D concrete distinguishes lawOrInstitution determinedByConcept fixedContent differences form s h
  obtain ⟨d,part,determined⟩ := differences s h
  exact ⟨d,determined,form s d part determined⟩

/-- §145, first printing, p. 157. In §145 Hegel calls the powers moments of a sphere of
necessity. The individuals in whom these powers appear are the individuals just named in his
account of their operation. -/
theorem ethicalPowersInTheLivesOfIndividuals :
    ∀ (E I : Type) (ethicalPower : E → Prop) (governs appearsIn actualIn : E → I → Prop), (∀ (e :
      E) (i : I), (ethicalPower e) → (governs e i) → (appearsIn e i) ∧ (actualIn e i)) → ∀ (e :
      E), (ethicalPower e) → (∃ (i : I), (governs e i)) → (∃ (i : I), (governs e i) ∧ (appearsIn e
      i) ∧ (actualIn e i)) := by
  intro E I ethicalPower governs appearsIn actualIn presence e h someLife
  obtain ⟨i,life⟩ := someLife
  exact ⟨i,life,presence e i h life⟩

/-- §§146–147, first printing, pp. 157–158. The pronoun at the start of §147 refers to the
substance, laws and powers of §146. Hegel describes the relation in terms of the subject's
feeling of itself and calls it even more immediate than trust. -/
theorem theSubjectsOwnEthicalBeing :
    ∀ (S D : Type) (knownAsEthical selfStandingFor ownEssenceFor atHomeIn : S → D → Prop), (∀ (s :
      S) (d : D), (knownAsEthical s d) → (selfStandingFor s d) ∧ (ownEssenceFor s d)) → (∀ (s : S)
      (d : D), (knownAsEthical s d) → (ownEssenceFor s d) → (atHomeIn s d)) → ∀ (s : S) (d : D),
      (knownAsEthical s d) → (selfStandingFor s d) ∧ (atHomeIn s d) := by
  intro S D knownAsEthical selfStandingFor ownEssenceFor atHomeIn object lives s d h
  obtain ⟨standing,own⟩ := object s d h
  exact ⟨standing,lives s d h own⟩

/-- §148 and remark, first printing, pp. 158–159. The remark explains why the ensuing
development of ethical relations does not append a separate sentence to each relation saying
that this determination is a duty. The first premise expresses the connection used in this
explanation. -/
theorem dutiesOfEthicalRelations :
    ∀ (I R D : Type) (standsIn : I → R → Prop) (determines : R → D → Prop) (substantialFor
      bindingDuty : I → D → Prop), (∀ (i : I) (r : R) (d : D), (standsIn i r) → (determines r d) →
      (substantialFor i d)) → (∀ (i : I) (d : D), (substantialFor i d) → (bindingDuty i d)) → ∀ (i
      : I) (d : D), (∃ (r : R), (standsIn i r) ∧ (determines r d)) → (bindingDuty i d) := by
  intro I R D standsIn determines substantialFor bindingDuty relation duty i d inContext
  obtain ⟨r,member,content⟩ := inContext
  exact duty i d (relation i r d member content)

/-- §149, first printing, pp. 159–160. Hegel explains in what respect binding duty may appear
as a limitation. He then names dependence on mere impulse, the burden of reflecting on what
ought to be or may be done, and indeterminacy that never reaches action. Two of these are
represented in the premises. -/
theorem freedomInDuty :
    ∀ (I D : Type) (actsInDuty freedFromDependence freedFromIndeterminacy substantiveFreedom : I →
      D → Prop), (∀ (i : I) (d : D), (actsInDuty i d) → (freedFromDependence i d) ∧
      (freedFromIndeterminacy i d)) → (∀ (i : I) (d : D), (actsInDuty i d) → (freedFromDependence
      i d) → (freedFromIndeterminacy i d) → (substantiveFreedom i d)) → ∀ (i : I), (∃ (d : D),
      (actsInDuty i d)) → (∃ (d : D), (actsInDuty i d) ∧ (substantiveFreedom i d)) := by
  intro I D actsInDuty freedFromDependence freedFromIndeterminacy substantiveFreedom release freedom i one
  obtain ⟨d,act⟩ := one
  obtain ⟨first,second⟩ := release i d act
  exact ⟨d,act,freedom i d act first second⟩

/-- §150 and remark, first printing, pp. 160–162. Section 150 calls this simple conformity
Rechtschaffenheit. The restriction to the person's own relations matters in both formulations.
Hegel then treats virtue in exceptional circumstances and actual collisions. -/
theorem rectitudeInOnesRelations :
    ∀ (I R D : Type) (belongs : I → R → Prop) (dutyOf : R → D → Prop) (meets : I → D → Prop)
      (rectitude : I → Prop), (∀ (i : I), (rectitude i) ↔ (∀ (r : R) (d : D), (belongs i r) →
      (dutyOf r d) → (meets i d))) → ∀ (i : I), (rectitude i) ↔ (∀ (d : D), (∃ (r : R), (belongs i
      r) ∧ (dutyOf r d)) → (meets i d)) := by
  intro I R D belongs dutyOf meets rectitude reading i
  rw [reading i]
  constructor
  · intro each d someRelation
    obtain ⟨r,h,k⟩ := someRelation
    exact each r d h k
  · intro all r d h k
    exact all d ⟨r,h,k⟩

/-- §151, first printing, p. 162. The order of the sentence matters. The common mode of action
is called Sitte, and its Gewohnheit is a second nature. The proof uses habituation as a
condition. The passage supplies no numerical threshold of repetitions. -/
theorem customAndSecondNature :
    ∀ (I M : Type) (ethical commonWayOfActing custom : M → Prop) (habitualFor secondNatureFor : M
      → I → Prop), (∀ (m : M), (ethical m) → (commonWayOfActing m) → (custom m)) → (∀ (m : M) (i :
      I), (custom m) → (habitualFor m i) → (secondNatureFor m i)) → ∀ (i : I), (∃ (m : M),
      (ethical m) ∧ (commonWayOfActing m) ∧ (habitualFor m i)) → (∃ (m : M), (custom m) ∧
      (secondNatureFor m i)) := by
  intro I M ethical commonWayOfActing custom habitualFor secondNatureFor form nature i one
  obtain ⟨m,ethic,shared,habit⟩ := one
  have practice := form m ethic shared
  exact ⟨m,practice,nature m i practice habit⟩

/-- §152, first printing, pp. 162–163. The scope of the universal is the point of this
inference. Hegel speaks of the subsistence of all the particular ends. The premise supplies
one universal for them together. -/
theorem theEndsOfEthicalCharacter :
    ∀ (S P U : Type) (ethicalCharacter : S → Prop) (particularEnd : S → P → Prop)
      (knowsAsMovingEnd : S → U → Prop) (grounded : P → U → Prop), (∀ (s : S), (ethicalCharacter
      s) → (∃ (u : U), (knowsAsMovingEnd s u) ∧ (∀ (p : P), (particularEnd s p) → (grounded p
      u)))) → ∀ (s : S), (ethicalCharacter s) → ∀ (p q : P), (particularEnd s p) → (particularEnd
      s q) → (∃ (u : U), (knowsAsMovingEnd s u) ∧ (grounded p u) ∧ (grounded q u)) := by
  intro S P U ethicalCharacter particularEnd knowsAsMovingEnd grounded content s h p q one other
  obtain ⟨u,knows,all⟩ := content s h
  exact ⟨u,knows,all p one,all q other⟩

/-- §153 and remark, first printing, p. 163. The remark recounts a father's question about his
son's education. Hegel attributes the reply to a Pythagorean and notes other attributions. The
first premise is the reading that connects this reply to the preceding paragraph. -/
theorem citizenshipAndEthicalEducation :
    ∀ (I S : Type) (citizenOf : I → S → Prop) (goodLaws : S → Prop) (belongsToEthicalActuality
      freedomFulfilled : I → Prop), (∀ (i : I) (s : S), (citizenOf i s) → (goodLaws s) →
      (belongsToEthicalActuality i)) → (∀ (i : I), (belongsToEthicalActuality i) →
      (freedomFulfilled i)) → ∀ (i : I), (∃ (s : S), (citizenOf i s) ∧ (goodLaws s)) →
      (freedomFulfilled i) := by
  intro I S citizenOf goodLaws belongsToEthicalActuality freedomFulfilled membership right i place
  obtain ⟨s,citizen,law⟩ := place
  exact right i (membership i s citizen law)

/-- §155, first printing, p. 164. The two clauses in §155 keep the person fixed. This reading
preserves the subject of attribution and leaves open which rights and which duties the person
has. No matching of particular claims to particular duties is assumed. -/
theorem rightsAndDutiesInEthicalLife :
    ∀ (I R D : Type) (ethicalMember : I → Prop) (hasRight : I → R → Prop) (hasDuty : I → D →
      Prop), (∀ (i : I) (d : D), (ethicalMember i) → (hasDuty i d) → (∃ (r : R), (hasRight i r)))
      → (∀ (i : I) (r : R), (ethicalMember i) → (hasRight i r) → (∃ (d : D), (hasDuty i d))) → ∀
      (i : I), (ethicalMember i) → ((∃ (r : R), (hasRight i r)) ↔ (∃ (d : D), (hasDuty i d))) := by
  intro I R D ethicalMember hasRight hasDuty fromDuty fromRight i member
  constructor
  · intro right
    obtain ⟨r,h⟩ := right
    exact fromRight i r member h
  · intro duty
    obtain ⟨d,h⟩ := duty
    exact fromDuty i d member h

/-- §155, first printing, p. 164. The phrase gegen dasselbe refers back to the very right I
have. The variables preserve both this reference and the change from I to another in the
sentence on abstract right. -/
theorem theOtherPersonsDutyInAbstractRight :
    ∀ (I R : Type) (abstractRightOf owesRespectFor : I → R → Prop), (∀ (i : I) (r : R),
      (abstractRightOf i r) → (∃ (j : I), j ≠ i ∧ (owesRespectFor j r))) → ∀ (i : I), (∃ (r : R),
      (abstractRightOf i r)) → (∃ (j : I) (r : R), j ≠ i ∧ (abstractRightOf i r) ∧ (owesRespectFor
      j r)) := by
  intro I R abstractRightOf owesRespectFor other i mine
  obtain ⟨r,belongs⟩ := mine
  obtain ⟨j,diff,respect⟩ := other i r belongs
  exact ⟨j,r,diff,belongs,respect⟩

/-- §§156–157, first printing, pp. 164–165. After naming the actual spirit of a family and a
people, §157 sets out the movement through family, civil society and state. The formula
expands the description of civil society. The text also mentions an external order for
particular and common interests. -/
theorem needsAndLegalRelationsInCivilSociety :
    ∀ (S I : Type) (civilSociety : S → Prop) (memberOf independent joinedByNeeds joinedByLaw : I →
      S → Prop), (∀ (s : S) (i : I), (civilSociety s) → (memberOf i s) → (independent i s)) → (∀
      (s : S) (i : I), (civilSociety s) → (memberOf i s) → (joinedByNeeds i s) ∧ (joinedByLaw i
      s)) → ∀ (s : S), (civilSociety s) → (∃ (i : I), (memberOf i s)) → (∃ (i : I), (memberOf i s)
      ∧ (independent i s) ∧ (joinedByNeeds i s) ∧ (joinedByLaw i s)) := by
  intro S I civilSociety memberOf independent joinedByNeeds joinedByLaw individual joined s civil one
  obtain ⟨i,h⟩ := one
  exact ⟨i,h,individual s i civil h,joined s i civil h⟩

end PhilosophyLean.RightDevelopment.EthicalLife

namespace PhilosophyLean.RightDevelopment.Family

/-- §§158–160, first printing, pp. 166–167. Section 158 speaks of the member's life in a unity
felt as love. Section 159 names assets, maintenance and costs of education when it turns to
what can be received separately. The movement into dissolution matters here, before any
completed division. -/
theorem theOutwardClaimOfASeparatingMember :
    ∀ (F I R : Type) (familyRight separateClaim : I → F → R → Prop) (enteringDissolution : F →
      Prop) (independentPerson : I → F → Prop) (outward : R → Prop), (∀ (i : I) (f : F) (r : R),
      (familyRight i f r) → (separateClaim i f r) → (enteringDissolution f) ∧ (independentPerson i
      f) ∧ (outward r)) → ∀ (i : I) (f : F), (∃ (r : R), (familyRight i f r) ∧ (separateClaim i f
      r)) → (enteringDissolution f) ∧ (independentPerson i f) ∧ (∃ (r : R), (familyRight i f r) ∧
      (outward r)) := by
  intro F I R familyRight separateClaim enteringDissolution independentPerson outward form i f claim
  obtain ⟨r,h,k⟩ := claim
  obtain ⟨d,p,o⟩ := form i f r h k
  exact ⟨d,p,r,h,o⟩

/-- §§161–163, first printing, pp. 168–170. The free consent of §162 has a content, to
constitute one person. The attribution of an end belongs to §163, where Hegel sets out love,
trust and a sharing of the whole of individual existence. It concerns the ethical relation
described there. -/
theorem theContentOfConsentInMarriage :
    ∀ (M I : Type) (marriage : M → Prop) (spouse consentsFreelyToUnity treatsUnityAsEnd sharesLife
      : I → M → Prop), (∀ (m : M) (i : I), (marriage m) → (spouse i m) → (consentsFreelyToUnity i
      m) ∧ (treatsUnityAsEnd i m)) → (∀ (m : M) (i : I), (spouse i m) → (treatsUnityAsEnd i m) →
      (sharesLife i m)) → ∀ (m : M), (marriage m) → (∃ (i : I), (spouse i m)) → (∃ (i : I),
      (spouse i m) ∧ (consentsFreelyToUnity i m) ∧ (sharesLife i m)) := by
  intro M I marriage spouse consentsFreelyToUnity treatsUnityAsEnd sharesLife beginning shared m bond pair
  obtain ⟨i,h⟩ := pair
  obtain ⟨c,e⟩ := beginning m i bond h
  exact ⟨i,h,c,shared m i h e⟩

/-- §164, first printing, pp. 170–171. Hegel invokes §§78–79 to explain what the sign,
language, accomplishes. It is in the declaration and its recognition that marriage is formally
concluded. The use of a contract to explain a function of language is limited by the remark to
§163. -/
theorem theDeclarationInTheMarriageCeremony :
    ∀ (M C : Type) (constituted : M → Prop) (priorCeremony solemnDeclaration confirmedByFamily
      confirmedByCommunity : C → M → Prop), (∀ (m : M), (constituted m) → (∃ (c : C),
      (priorCeremony c m))) → (∀ (c : C) (m : M), (priorCeremony c m) → (solemnDeclaration c m) ∧
      (confirmedByFamily c m) ∧ (confirmedByCommunity c m)) → ∀ (m : M), (constituted m) → (∃ (c :
      C), (solemnDeclaration c m) ∧ (confirmedByFamily c m) ∧ (confirmedByCommunity c m)) := by
  intro M C constituted priorCeremony solemnDeclaration confirmedByFamily confirmedByCommunity prior content m given
  obtain ⟨c,h⟩ := prior m given
  exact ⟨c,content c m h⟩

/-- §§165–166 and §166 remark, first printing, pp. 172–174. AssignedToFamily refers to the
role Hegel assigns to the woman in §166. He assigns life in the state, science and work in the
external world to the man. He interprets the piety of Sophocles' Antigone in the remark. The
attribution belongs to his account throughout. -/
theorem theWomanAndPietyInHegelsAccount :
    ∀ (I F : Type) (assignedToFamily dispositionOfPiety feelingOfEthicalUnity : I → F → Prop), (∀
      (i : I) (f : F), (assignedToFamily i f) → (dispositionOfPiety i f)) → (∀ (i : I) (f : F),
      (dispositionOfPiety i f) → (feelingOfEthicalUnity i f)) → ∀ (i : I), (∃ (f : F),
      (assignedToFamily i f)) → (∃ (f : F), (assignedToFamily i f) ∧ (feelingOfEthicalUnity i f)) := by
  intro I F assignedToFamily dispositionOfPiety feelingOfEthicalUnity vocation felt i bond
  obtain ⟨f,h⟩ := bond
  exact ⟨f,h,felt i f (vocation i f h)⟩

/-- §167, first printing, p. 174. The time is fixed. The second premise unpacks the work done
by ausschließende Einzelheit in Hegel's argument. He calls the personality that gives itself
an excluding individuality. Exclusiveness is needed in addition to the reciprocal form. -/
theorem undividedDevotionOfThePerson :
    ∀ (I : Type) (marriedTo givesSelfUndividedlyTo : I → I → Prop), (∀ (i j : I), (marriedTo i j)
      → (givesSelfUndividedlyTo i j) ∧ (givesSelfUndividedlyTo j i)) → (∀ (i j k : I),
      (givesSelfUndividedlyTo i j) → (givesSelfUndividedlyTo i k) → j = k) → ∀ (i j k : I),
      (marriedTo i j) → ((marriedTo i k) ∨ (marriedTo k i)) → j = k := by
  intro I marriedTo givesSelfUndividedlyTo reciprocal exclusive i j k ij other
  apply exclusive i j k (reciprocal i j ij).1
  exact other.elim (fun h => (reciprocal i k h).1) (fun h => (reciprocal k i h).2)

/-- §168, first printing, pp. 174–175. The first premise conveys his characterization of a
naturally united circle familiar in all particulars. It carries the burden of the application
to blood relatives. The passage supplies no calculation of degrees of kinship. -/
theorem theFamiliarCircleAndFreeDevotion :
    ∀ (I : Type) (alreadyOneCircle ownPersonBefore marriageAsFreeAct : I → I → Prop), (∀ (i j :
      I), (alreadyOneCircle i j) → ¬ownPersonBefore i j) → (∀ (i j : I), (marriageAsFreeAct i j) →
      (ownPersonBefore i j) ∧ (ownPersonBefore j i)) → ∀ (i j : I), (alreadyOneCircle i j) →
      ¬marriageAsFreeAct i j ∧ ¬marriageAsFreeAct j i := by
  intro I alreadyOneCircle ownPersonBefore marriageAsFreeAct familiar requires i j circle
  exact ⟨fun m => familiar i j circle (requires i j m).1,fun m => familiar i j circle (requires j i m).2⟩

/-- §§169–170, first printing, pp. 175–176. Section 169 specifies in what sense property can
give the family external reality. Section 170 introduces the need for lasting possession and
the change of acquisition into concern for something common. The existence of adequate
provision remains conditional. -/
theorem theContinuingPersonAndItsMeans :
    ∀ (F G : Type) (family continuingPerson : F → Prop) (externalRealityIn estateOf
      securedForCommonUse : F → G → Prop), (∀ (f : F), (family f) → (continuingPerson f)) → (∀ (f
      : F) (g : G), (continuingPerson f) → (externalRealityIn f g) → (estateOf f g)) → (∀ (f : F)
      (g : G), (estateOf f g) → (securedForCommonUse f g)) → ∀ (f : F), (family f) → (∃ (g : G),
      (externalRealityIn f g)) → (∃ (g : G), (externalRealityIn f g) ∧ (securedForCommonUse f g)) := by
  intro F G family continuingPerson externalRealityIn estateOf securedForCommonUse continuing reality safe f h provision
  obtain ⟨g,k⟩ := provision
  exact ⟨g,k,safe f g (reality f g (continuing f h) k)⟩

/-- §172, first printing, p. 177. In §172 the connection with the earlier houses rests on
blood relationship. Hegel gives ethical love as the basis of the new family and goes on to
discuss how a person's property is connected with the marriage. -/
theorem theNewFamilyAndTheHousesOfOrigin :
    ∀ (F M : Type) (foundedBy : F → M → Prop) (houseOfOrigin independentOf bloodTie : F → F →
      Prop), (∀ (f h : F) (m : M), (foundedBy f m) → (houseOfOrigin h f) → (independentOf f h)) →
      (∀ (f h : F), (houseOfOrigin h f) → (bloodTie f h)) → ∀ (f : F) (m : M), (foundedBy f m) →
      (∃ (h : F), (houseOfOrigin h f)) → (∃ (h : F), (independentOf f h) ∧ (bloodTie f h)) := by
  intro F M foundedBy houseOfOrigin independentOf bloodTie free kin f m marriage home
  obtain ⟨h,orig⟩ := home
  exact ⟨h,free f h m marriage orig,kin f h orig⟩

/-- §173, first printing, p. 178. The unity that is inward disposition and exists separately
in the spouses becomes an object for them. The variable for this unity is indexed to the
marriage. The last sentence of §173 looks at the generation of parents and children from the
natural side. -/
theorem theUnityOfMarriageAsAnObjectOfLove :
    ∀ (M C U : Type) (childOf : C → M → Prop) (unity : M → U) (embodies : C → U → Prop)
      (lovedAsTheirUnity : M → C → Prop), (∀ (c : C) (m : M), (childOf c m) → (embodies c ((unity
      m)))) → (∀ (c : C) (m : M), (childOf c m) → (embodies c ((unity m))) → (lovedAsTheirUnity m
      c)) → ∀ (m : M), (∃ (c : C), (childOf c m)) → (∃ (c : C), (childOf c m) ∧ (embodies c
      ((unity m))) ∧ (lovedAsTheirUnity m c)) := by
  intro M C U childOf unity embodies lovedAsTheirUnity existsIn love m family
  obtain ⟨c,h⟩ := family
  have e := existsIn c m h
  exact ⟨c,h,e,love c m h e⟩

/-- §§171, 174, first printing, pp. 176, 178. Entitlement is distinguished from actual
receipt. Hegel refers back to the common family estate. He gives neither an allocation to each
child nor a monetary test of adequate provision. -/
theorem aChildsClaimOnTheCommonEstate :
    ∀ (I F G : Type) (child member : I → F → Prop) (commonEstate : F → G → Prop)
      (entitledToSupport entitledToEducation individuallyOwns : I → G → Prop), (∀ (c : I) (f : F),
      (child c f) → (member c f)) → (∀ (i : I) (f : F) (g : G), (member i f) → (commonEstate f g)
      → ¬individuallyOwns i g) → (∀ (c : I) (f : F) (g : G), (child c f) → (commonEstate f g) →
      (entitledToSupport c g) ∧ (entitledToEducation c g)) → ∀ (c : I) (f : F), (child c f) → (∃
      (g : G), (commonEstate f g)) → (∃ (g : G), (commonEstate f g) ∧ (entitledToSupport c g) ∧
      (entitledToEducation c g) ∧ ¬individuallyOwns c g) := by
  intro I F G child member commonEstate entitledToSupport entitledToEducation individuallyOwns kin share rights c f h goods
  obtain ⟨g,e⟩ := goods
  obtain ⟨u,v⟩ := rights c f g h e
  exact ⟨g,e,u,v,share c f g (kin c f h) e⟩

/-- §174, first printing, p. 178. The restriction is specific to the parents' right to
services. The next sentences refer their direction of the child's choice to discipline and
education, and distinguish the purpose of punishment here from justice as such. -/
theorem theLimitOnChildrensServices :
    ∀ (I F S : Type) (childOf : I → F → Prop) (owedBy : S → I → F → Prop) (commonCare : S → F →
      Prop), (∀ (s : S) (i : I) (f : F), (childOf i f) → (owedBy s i f) → (commonCare s f)) → ∀ (s
      : S) (f : F), ¬commonCare s f → ¬(∃ (i : I), (childOf i f) ∧ (owedBy s i f)) := by
  intro I F S childOf owedBy commonCare limited s f outside existsChild
  obtain ⟨i,h,work⟩ := existsChild
  exact outside (limited s i f h work)

/-- §175 and remark, first printing, pp. 179–180. Section 175 takes the life of children to be
the immediate existence of their freedom. It describes an early life of love, trust and
obedience and then the end of raising them to independence. The conclusion about leaving
concerns a capacity. -/
theorem childhoodAndTheEndOfEducation :
    ∀ (I : Type) (child freeInItself ownedAsThing educatedToFreedom independent ableToLeave : I →
      Prop), (∀ (i : I), (child i) → (freeInItself i)) → (∀ (i : I), (freeInItself i) →
      ¬ownedAsThing i) → (∀ (i : I), (educatedToFreedom i) → (independent i)) → (∀ (i : I),
      (independent i) → (ableToLeave i)) → ∀ (i : I), (child i) → ¬ownedAsThing i ∧
      ((educatedToFreedom i) → (ableToLeave i)) := by
  intro I child freeInItself ownedAsThing educatedToFreedom independent ableToLeave free noProperty grown can i h
  exact ⟨noProperty i (free i h),fun e => can i (grown i e)⟩

/-- §176, first printing, p. 180. Hegel calls this party a dritte sittliche Autorität and
explicitly distinguishes passing moods from total estrangement. EstablishesEstrangement means
an actual ascertainment of the latter. The passage specifies no length of observation. -/
theorem findingOfCompleteEstrangement :
    ∀ (M T : Type) (mayDissolve : M → Prop) (temporaryOnly : M → Prop) (thirdEthicalParty : T →
      Prop) (establishesEstrangement : T → M → Prop), (∀ (m : M), (mayDissolve m) → (∃ (t : T),
      (thirdEthicalParty t) ∧ (establishesEstrangement t m))) → (∀ (m : M) (t : T),
      (thirdEthicalParty t) → (establishesEstrangement t m) → ¬temporaryOnly m) → ∀ (m : M),
      (temporaryOnly m) → ¬mayDissolve m := by
  intro M T mayDissolve temporaryOnly thirdEthicalParty establishesEstrangement prior distinguishes m mood allowed
  obtain ⟨t,third,h⟩ := prior m allowed
  exact distinguishes m t third h mood

/-- §§175, 177, first printing, pp. 179–181. Hegel places this recognition within what he
calls the ethical dissolution of the family. He describes the new family with sons as heads
and daughters as wives. The formula takes only the capacities he names for both and makes
recognition at majority an explicit further condition. -/
theorem majorityAndTheCapacityToFoundAFamily :
    ∀ (I : Type) (raisedToFreedom ableToLeave majorityRecognized legalPerson capableOfProperty
      capableOfFoundingFamily : I → Prop), (∀ (i : I), (raisedToFreedom i) → (ableToLeave i)) → (∀
      (i : I), (raisedToFreedom i) → (majorityRecognized i) → (legalPerson i) ∧ (capableOfProperty
      i) ∧ (capableOfFoundingFamily i)) → ∀ (i : I), (raisedToFreedom i) → (ableToLeave i) ∧
      ((majorityRecognized i) → (legalPerson i) ∧ (capableOfProperty i) ∧ (capableOfFoundingFamily
      i)) := by
  intro I raisedToFreedom ableToLeave majorityRecognized legalPerson capableOfProperty capableOfFoundingFamily leaves recognition i educated
  exact ⟨leaves i educated,recognition i educated⟩

/-- §178 and remark, first printing, p. 181. The remark considers the suggestion that death
leaves the goods without an owner and that relatives are simply the people most likely to take
them first. The premise linking common status to the absence of a vacancy spells out the force
of Hegel's objection. -/
theorem inheritanceOfAnEstateAlreadyCommon :
    ∀ (I G : Type) (entersByInheritance alreadyCommonTo takesAsOwnerless : I → G → Prop)
      (ownerless : G → Prop), (∀ (i : I) (g : G), (entersByInheritance i g) → (alreadyCommonTo i
      g)) → (∀ (i : I) (g : G), (alreadyCommonTo i g) → ¬ownerless g) → (∀ (i : I) (g : G),
      (takesAsOwnerless i g) → (ownerless g)) → ∀ (g : G), (∃ (i : I), (entersByInheritance i g))
      → ¬(∃ (j : I), (takesAsOwnerless j g)) := by
  intro I G entersByInheritance alreadyCommonTo takesAsOwnerless ownerless shared held vacant g inheritance taking
  obtain ⟨i,heir⟩ := inheritance
  obtain ⟨j,first⟩ := taking
  exact held i g (shared i g heir) (vacant j g first)

/-- §§178–179 and §179 remark, first printing, pp. 181–182. The declaration is the particular
one Hegel describes, involving friends and acquaintances in a testament. The formula concerns
the disposition in the instrument. In the remark he discusses how the prospect of such a
disposition may influence the very formation of the circle. -/
theorem friendsNamedInAWill :
    ∀ (I C T : Type) (treatsAsFamily : I → C → Prop) (makesDeclaration designates : T → I → C →
      Prop) (providesForSuccession : T → C → Prop), (∀ (t : T) (i : I) (c : C), (makesDeclaration
      t i c) → (treatsAsFamily i c) ∧ (designates t i c)) → (∀ (t : T) (i : I) (c : C),
      (designates t i c) → (providesForSuccession t c)) → ∀ (i : I) (c : C), (∃ (t : T),
      (makesDeclaration t i c)) → (treatsAsFamily i c) ∧ (∃ (t : T), (designates t i c) ∧
      (providesForSuccession t c)) := by
  intro I C T treatsAsFamily makesDeclaration designates providesForSuccession declares effect i c instrument
  obtain ⟨t,h⟩ := instrument
  obtain ⟨f,d⟩ := declares t i c h
  exact ⟨f,t,d,effect t i c d⟩

/-- §180 and remark, first printing, p. 182. Section 180 allows some discretion in view of the
legal independence of the members of a family, referring back to §177. It limits such
distinctions. The formula takes preserving the relation as necessary for their admissibility. -/
theorem discretionWithinTheFamily :
    ∀ (W F : Type) (distinguishesHeirs admissible impairsFamilyRelation : W → F → Prop), (∀ (w :
      W) (f : F), (distinguishesHeirs w f) → (admissible w f) → ¬impairsFamilyRelation w f) → ∀ (f
      : F), (∃ (w : W), (distinguishesHeirs w f) ∧ (impairsFamilyRelation w f)) → (∃ (w : W),
      (distinguishesHeirs w f) ∧ ¬admissible w f) := by
  intro W F distinguishesHeirs admissible impairsFamilyRelation limit f given
  obtain ⟨w,d,harm⟩ := given
  exact ⟨w,d,fun ok => limit w f d ok harm⟩

/-- §180 remark, first printing, pp. 184–185. The proof collects the two applications of §62
made here. Hegel also invokes §§172 and 177 on founding an actual family, then refers the
reader to §306 for a political determination of primogeniture. -/
theorem theHouseAndTheExistingFamily :
    ∀ (W : Type) (excludesDaughtersForSons excludesOthersForEldest preservesHouse
      injuresFreedomOfProperty : W → Prop), (∀ (w : W), (preservesHouse w) →
      (excludesDaughtersForSons w) → (injuresFreedomOfProperty w)) → (∀ (w : W), (preservesHouse
      w) → (excludesOthersForEldest w) → (injuresFreedomOfProperty w)) → ∀ (w : W),
      (preservesHouse w) → ((excludesDaughtersForSons w) ∨ (excludesOthersForEldest w)) →
      (injuresFreedomOfProperty w) := by
  intro W excludesDaughtersForSons excludesOthersForEldest preservesHouse injuresFreedomOfProperty sons eldest w house exclusion
  exact exclusion.elim (sons w house) (eldest w house)

/-- §180 remark and §§305–306, first printing, pp. 185, 314–315. The last sentence of the
remark to §180 directs the reader to §306. Hegel seeks independence even from these members'
own discretion. He restricts both disposition and succession for the members called to this
particular position. -/
theorem thePoliticalQualificationOfPrimogeniture :
    ∀ (I G : Type) (calledToPoliticalPosition : I → Prop) (estate freelyDisposableInFull
      boundByPrimogeniture : I → G → Prop), (∀ (i : I) (g : G), (calledToPoliticalPosition i) →
      (estate i g) → (boundByPrimogeniture i g)) → (∀ (i : I) (g : G), (boundByPrimogeniture i g)
      → ¬freelyDisposableInFull i g) → ∀ (i : I), (calledToPoliticalPosition i) → (∃ (g : G),
      (estate i g)) → (∃ (g : G), (estate i g) ∧ (boundByPrimogeniture i g) ∧
      ¬freelyDisposableInFull i g) := by
  intro I G calledToPoliticalPosition estate freelyDisposableInFull boundByPrimogeniture law limit i political landed
  obtain ⟨g,h⟩ := landed
  have p := law i g political h
  exact ⟨g,h,p,limit i g p⟩

/-- §§172, 181, first printing, pp. 177, 185–186. The domain is the plurality that emerges
from the family by the principle of personality. Hegel then describes how particularity
relates to a universality that is still inward and calls this the world of appearance of
ethical life, civil society. -/
theorem theMultiplicityOfIndependentFamilies :
    ∀ (F : Type) (family independentPerson : F → Prop) (externalTo : F → F → Prop), (∀ (f : F),
      (family f) → (independentPerson f)) → (∀ (f g : F), (independentPerson f) →
      (independentPerson g) → f ≠ g → (externalTo f g)) → (∃ (f g : F), (family f) ∧ (family g) ∧
      f ≠ g) → (∃ (f g : F), (family f) ∧ (family g) ∧ (externalTo f g) ∧ (externalTo g f)) := by
  intro F family independentPerson externalTo separate outside many
  obtain ⟨f,g,a,b,diff⟩ := many
  exact ⟨f,g,a,b,outside f g (separate f a) (separate g b) diff,outside g f (separate g b) (separate f a) (Ne.symm diff)⟩

end PhilosophyLean.RightDevelopment.Family

namespace PhilosophyLean.RightDevelopment.CivilSociety

/-- §§182–183, first printing, pp. 187–188. The predicates concern the three terms of §183
together. Section 182 describes the particular person pursuing a particular end through others
and through the form of universality. The relation in §183 is to the system as a whole. -/
theorem subsistenceWithinTheSystemOfDependence :
    ∀ (I : Type) (securedInCivilSociety boundUpWithAll mediatedByOthers : I → Prop), (∀ (i : I),
      (securedInCivilSociety i) → (boundUpWithAll i)) → (∀ (i : I), (boundUpWithAll i) →
      (mediatedByOthers i)) → ∀ (i : I), (securedInCivilSociety i) → (boundUpWithAll i) ∧
      (mediatedByOthers i) := by
  intro I securedInCivilSociety boundUpWithAll mediatedByOthers needs through i holds
  have link := needs i holds
  exact ⟨link,through i link⟩

/-- §§184–185, first printing, p. 188. Section 185 calls the satisfaction of necessary as well
as contingent needs contingent. The second premise takes one implication of this expression.
It introduces possible circumstances without asserting actual deprivation in a given case. -/
theorem contingencyEvenOfNecessaryNeeds :
    ∀ (N C : Type) (necessaryNeed dependentOnContingency : N → Prop) (possibleFor satisfied : N →
      C → Prop), (∀ (n : N), (necessaryNeed n) → (dependentOnContingency n)) → (∀ (n : N),
      (dependentOnContingency n) → (∃ (c : C), (possibleFor n c) ∧ ¬satisfied n c)) → ∀ (n : N),
      (necessaryNeed n) → ¬(∀ (c : C), (possibleFor n c) → (satisfied n c)) := by
  intro N C necessaryNeed dependentOnContingency possibleFor satisfied exposed mayFail n h guaranteed
  obtain ⟨c,can,unmet⟩ := mayFail n (exposed n h)
  exact unmet (guaranteed c can)

/-- §§186–187, first printing, pp. 190–191. The two sentences of §187 give a further account
of the same process from the side of the Idea. The private persons see the universal as a
means. Hegel expressly says that the interest of the Idea in this process need not be in their
consciousness as such members. -/
theorem theEducationOfPrivatePersons :
    ∀ (I : Type) (attainsInterest memberOfChain universalKnowing universalWilling universalActing
      formallyEducated : I → Prop), (∀ (i : I), (attainsInterest i) → (memberOfChain i) ∧
      (universalKnowing i) ∧ (universalWilling i) ∧ (universalActing i)) → (∀ (i : I),
      (universalKnowing i) → (universalWilling i) → (formallyEducated i)) → ∀ (i : I),
      (attainsInterest i) → (formallyEducated i) ∧ (memberOfChain i) ∧ (universalActing i) := by
  intro I attainsInterest memberOfChain universalKnowing universalWilling universalActing formallyEducated conditions formation i attained
  obtain ⟨part,k,w,a⟩ := conditions i attained
  exact ⟨formation i k w,part,a⟩

/-- §§192–193, first printing, p. 196. Section 192 first describes recognition in relations
among individuals. Section 193 relates it to means, possession and modes of satisfaction.
Seeking equality and seeking distinction are each called a source. No exclusive division of
motives is assumed. -/
theorem socialNeedsAndTheirDiffusion :
    ∀ (N : Type) (imitation distinction sourceOfMultiplication sourceOfDiffusion : N → Prop), (∀
      (n : N), (imitation n) → (sourceOfMultiplication n) ∧ (sourceOfDiffusion n)) → (∀ (n : N),
      (distinction n) → (sourceOfMultiplication n) ∧ (sourceOfDiffusion n)) → ∀ (n : N),
      ((imitation n) ∨ (distinction n)) → (sourceOfMultiplication n) ∧ (sourceOfDiffusion n) := by
  intro N imitation distinction sourceOfMultiplication sourceOfDiffusion copy differ n motive
  exact motive.elim (copy n) (differ n)

/-- §§190–191, first printing, pp. 195–196. Section 190 describes the articulation of a
concrete need into aspects. In §191 the means and ways of satisfying these particularized
needs themselves become ends and needs. The proof records one such turn, retaining the same
means throughout. -/
theorem meansThatBecomeFurtherNeeds :
    ∀ (N : Type) (particularNeed relativeEnd abstractNeed : N → Prop) (meansFor : N → N → Prop),
      (∀ (n m : N), (particularNeed n) → (meansFor m n) → (relativeEnd m) ∧ (abstractNeed m)) → ∀
      (n : N), (particularNeed n) → (∃ (m : N), (meansFor m n)) → (∃ (m : N), (meansFor m n) ∧
      (relativeEnd m) ∧ (abstractNeed m)) := by
  intro N particularNeed relativeEnd abstractNeed meansFor turn n part given
  obtain ⟨m,h⟩ := given
  exact ⟨m,h,turn n m part h⟩

/-- §§189, 196–197, first printing, pp. 194, 198. Section 196 describes the processing of what
nature immediately provides. The value and fitness here are those of the resulting means.
Section 197 then describes practical education through attention to the material and
especially to the choices of others. -/
theorem theMeansFashionedByLabour :
    ∀ (N M W : Type) (forNeed : M → N → Prop) (formedBy : M → W → Prop) (valueByLabour : M → W →
      Prop) (suited : M → N → Prop), (∀ (m : M) (w : W) (n : N), (formedBy m w) → (forNeed m n) →
      (valueByLabour m w) ∧ (suited m n)) → ∀ (n : N), (∃ (m : M) (w : W), (formedBy m w) ∧
      (forNeed m n)) → (∃ (m : M), (suited m n) ∧ (∃ (w : W), (formedBy m w) ∧ (valueByLabour m
      w))) := by
  intro N M W forNeed formedBy valueByLabour suited formation n made
  obtain ⟨m,w,h,purpose⟩ := made
  obtain ⟨value,fit⟩ := formation m w n h purpose
  exact ⟨m,fit,w,h,value⟩

/-- §198, first printing, p. 199. The last sentence of §198 concerns what the work becomes
capable of in the course of this development. The modal predicate records the possibility of
the worker withdrawing. No machine or actual displacement is posited. -/
theorem thePossibilityOfMachineWork :
    ∀ (W : Type) (abstractedProduction increasinglyMechanical replaceableByMachine : W → Prop), (∀
      (w : W), (abstractedProduction w) → (increasinglyMechanical w)) → (∀ (w : W),
      (increasinglyMechanical w) → (replaceableByMachine w)) → ∀ (w : W), (abstractedProduction w)
      → (increasinglyMechanical w) ∧ (replaceableByMachine w) := by
  intro W abstractedProduction increasinglyMechanical replaceableByMachine mechanical possible w h
  have m := mechanical w h
  exact ⟨m,possible w m⟩

/-- §199, first printing, pp. 199–200. The first sentence describes contribution to others as
taking place precisely in the pursuit of one's own ends. The second refers to §170 in speaking
of a general and continuing stock of resources and relates its maintenance to acquisition by
work. -/
theorem privateAcquisitionAndCommonResources :
    ∀ (I W : Type) (acquiresByWork contributesToOthers maintainsAndIncreasesResources : I → W →
      Prop) (inReciprocalDependence : I → Prop), (∀ (i : I) (w : W), (inReciprocalDependence i) →
      (acquiresByWork i w) → (contributesToOthers i w)) → (∀ (i : I) (w : W),
      (inReciprocalDependence i) → (acquiresByWork i w) → (maintainsAndIncreasesResources i w)) →
      ∀ (i : I), (inReciprocalDependence i) → (∃ (w : W), (acquiresByWork i w)) → (∃ (w : W),
      (acquiresByWork i w) ∧ (contributesToOthers i w) ∧ (maintainsAndIncreasesResources i w)) := by
  intro I W acquiresByWork contributesToOthers maintainsAndIncreasesResources inReciprocalDependence others general i system paid
  obtain ⟨w,h⟩ := paid
  exact ⟨w,h,others i w system h,general i w system h⟩

/-- §§199–200, first printing, pp. 199–200. The two occurrences of capital are connected by
jenes in §200. The predicates report dependencies. The text mentions differences in natural
dispositions as well as in the development of those dispositions. -/
theorem theConditionsOfParticipation :
    ∀ (I : Type) (capitalConditionsParticipation skillConditionsParticipation
      capitalConditionsSkill circumstancesConditionSkill participatesInSystem : I → Prop), (∀ (i :
      I), (participatesInSystem i) → (capitalConditionsParticipation i) ∧
      (skillConditionsParticipation i)) → (∀ (i : I), (participatesInSystem i) →
      (capitalConditionsSkill i) ∧ (circumstancesConditionSkill i)) → ∀ (i : I),
      (participatesInSystem i) → ((capitalConditionsParticipation i) ∧ (capitalConditionsSkill i))
      ∧ ((skillConditionsParticipation i) ∧ (circumstancesConditionSkill i)) := by
  intro I capitalConditionsParticipation skillConditionsParticipation capitalConditionsSkill circumstancesConditionSkill participatesInSystem share skills i h
  obtain ⟨capital,skill⟩ := share i h
  obtain ⟨means,chance⟩ := skills i h
  exact ⟨⟨capital,means⟩,skill,chance⟩

/-- §§201–204, first printing, pp. 201–203. After grouping needs, means, work and forms of
education in §201, Hegel distinguishes the estates. In §204 he mentions work on individual
request, production for a wider demand and exchange chiefly through money. -/
theorem theSubsistenceOfTheCommercialEstate :
    ∀ (I : Type) (craft manufacture trade industrialEstate livelihoodMediatedByOthers : I → Prop),
      (∀ (i : I), (craft i) → (industrialEstate i)) → (∀ (i : I), (manufacture i) →
      (industrialEstate i)) → (∀ (i : I), (trade i) → (industrialEstate i)) → (∀ (i : I),
      (industrialEstate i) → (livelihoodMediatedByOthers i)) → ∀ (i : I), ((craft i) ∨
      (manufacture i) ∨ (trade i)) → (livelihoodMediatedByOthers i) := by
  intro I craft manufacture trade industrialEstate livelihoodMediatedByOthers artisans factories merchants mediated i job
  apply mediated i
  exact job.elim (artisans i) (fun h => h.elim (factories i) (merchants i))

/-- §205, first printing, p. 203. The disjunction occurs in §205 itself. It names the means by
which those attending to the general interests of society are to be relieved. The conclusion
concerns an obligation of the state that calls for their activity. -/
theorem provisionForTheUniversalEstate :
    ∀ (I : Type) (universalEstate toBeReleasedFromDirectWork privateMeans stateCompensationDue : I
      → Prop), (∀ (i : I), (universalEstate i) → (toBeReleasedFromDirectWork i)) → (∀ (i : I),
      (toBeReleasedFromDirectWork i) → ((privateMeans i) ∨ (stateCompensationDue i))) → ∀ (i : I),
      (universalEstate i) → ¬privateMeans i → (stateCompensationDue i) := by
  intro I universalEstate toBeReleasedFromDirectWork privateMeans stateCompensationDue free means i member without
  exact (means i (free i member)).elim (fun h => False.elim (without h)) (fun h => h)

/-- §§201–202, 206, first printing, pp. 201, 204–205. Section 206 distinguishes the division
into estates from an individual's coming to belong to one. Nature, birth and circumstances
also have an influence. The expression appearsAsOwnWork reports the form membership takes for
subjective consciousness. -/
theorem anIndividualsMembershipOfAnEstate :
    ∀ (I S : Type) (belongs mediatedByChoice appearsAsOwnWork : I → S → Prop), (∀ (i : I) (s : S),
      (belongs i s) → (mediatedByChoice i s)) → (∀ (i : I) (s : S), (belongs i s) →
      (mediatedByChoice i s) → (appearsAsOwnWork i s)) → ∀ (i : I), (∃ (s : S), (belongs i s)) →
      (∃ (s : S), (belongs i s) ∧ (mediatedByChoice i s) ∧ (appearsAsOwnWork i s)) := by
  intro I S belongs mediatedByChoice appearsAsOwnWork choice appears i membership
  obtain ⟨s,h⟩ := membership
  have c := choice i s h
  exact ⟨s,h,c,appears i s h c⟩

/-- §207, first printing, p. 205. Here occupationalHonour refers to the full description of
rectitude and the honour of one's estate in §207. Recognition refers to the individual as a
member in this activity. The formula is a reading of that description. -/
theorem standingThroughOnesOccupation :
    ∀ (I S : Type) (occupationalHonour sustainsMembership recognizedBySelf recognizedByOthers : I
      → S → Prop), (∀ (i : I) (s : S), (occupationalHonour i s) → (sustainsMembership i s) ∧
      (recognizedBySelf i s) ∧ (recognizedByOthers i s)) → ∀ (i : I), (∃ (s : S),
      (occupationalHonour i s)) → (∃ (s : S), (sustainsMembership i s) ∧ (recognizedBySelf i s) ∧
      (recognizedByOthers i s)) := by
  intro I S occupationalHonour sustainsMembership recognizedBySelf recognizedByOthers account i honour
  obtain ⟨s,h⟩ := honour
  exact ⟨s,account i s h⟩

/-- §§188, 208–210, first printing, pp. 192–193, 206–207. Section 188 introduced the
administration of justice after the system of needs. Section 208 resumes the transition.
Sections 209–210 connect the actuality of right with its being known, willed and effective as
universally valid. -/
theorem theProtectionOfProperty :
    ∀ (R : Type) (propertyRightHere protectedByJustice objectivelyActual knownAsValid : R → Prop),
      (∀ (r : R), (propertyRightHere r) → (protectedByJustice r) ∧ (objectivelyActual r)) → (∀ (r
      : R), (objectivelyActual r) → (knownAsValid r)) → ∀ (r : R), (propertyRightHere r) →
      (protectedByJustice r) ∧ (knownAsValid r) := by
  intro R propertyRightHere protectedByJustice objectivelyActual knownAsValid property actuality r h
  obtain ⟨p,a⟩ := property r h
  exact ⟨p,actuality r a⟩

end PhilosophyLean.RightDevelopment.CivilSociety

namespace PhilosophyLean.RightDevelopment.Justice

/-- §209 and remark, first printing, p. 207. Hegel names Jews, Catholics, Protestants, Germans
and Italians. The proof uses no information about which description applies. The final lines
of the remark qualify a fixation on this consciousness when set against concrete political
life. -/
theorem regardedAsAPersonInVirtueOfBeingHuman :
    ∀ (I : Type) (human regardedAsPerson jewish catholic protestant german italian : I → Prop), (∀
      (i : I), (human i) → (regardedAsPerson i)) → ∀ (p : I → Prop), (p = jewish ∨ p = catholic ∨
      p = protestant ∨ p = german ∨ p = italian) → ∀ (i : I), (human i) ∧ (p i) →
      (regardedAsPerson i) := by
  intro I human regardedAsPerson jewish catholic protestant german italian rule p _ i h
  exact rule i h.1

/-- §211 remark, first printing, pp. 208–209. Hegel contests a supposed advantage of custom as
having entered into life. He goes on to distinguish a mere collection of customs from a code
that grasps and expresses principles in their universality and determinacy. -/
theorem customaryRightAndItsWrittenCollection :
    ∀ (L P : Type) (lawInForce isCustomOf writtenAndCollected : L → P → Prop), (∀ (l : L) (p : P),
      (lawInForce l p) → (writtenAndCollected l p) → (isCustomOf l p)) → ∀ (p : P), (∃ (l : L),
      (lawInForce l p) ∧ (writtenAndCollected l p)) → (∃ (l : L), (writtenAndCollected l p) ∧
      (isCustomOf l p)) := by
  intro L P lawInForce isCustomOf writtenAndCollected persists p given
  obtain ⟨l,h,c⟩ := given
  exact ⟨l,c,persists l p h c⟩

/-- §§159, 213, first printing, pp. 166–167, 211. In §213 Hegel refers to §159, where a family
member's right takes a separate form in such matters as maintenance and the costs of
education. The limitation is on aspects of the relation. It does not classify the family as a
whole. -/
theorem theLegalSideOfFamilyRelations :
    ∀ (R D : Type) (foundedOnLove : R → Prop) (aspectOf subjectToLegislation abstractRightIn
      purelyMoral : D → R → Prop), (∀ (r : R) (d : D), (foundedOnLove r) → (aspectOf d r) →
      (subjectToLegislation d r) → (abstractRightIn d r)) → (∀ (r : R) (d : D), (purelyMoral d r)
      → ¬subjectToLegislation d r) → ∀ (r : R), (foundedOnLove r) → (∃ (d : D), (aspectOf d r) ∧
      (subjectToLegislation d r)) → (∃ (d : D), (aspectOf d r) ∧ (abstractRightIn d r) ∧
      ¬purelyMoral d r) := by
  intro R D foundedOnLove aspectOf subjectToLegislation abstractRightIn purelyMoral limited outside r family law
  obtain ⟨d,h,k⟩ := law
  exact ⟨d,h,limited r d family h k,fun moral => outside r d moral k⟩

/-- §214 and remark, first printing, pp. 211–213. The alternatives in the remark include
thirty-nine and forty strokes and a year or three hundred and sixty-four days of imprisonment.
The proof concerns the gap between lying within a range and fixing the quantity. The demand to
bring deliberation to an end is a premise. -/
theorem theLastQuantitativeDecision :
    ∀ (Q : Type) (withinLimit decided : Q → Prop), (∃ (x y : Q), (withinLimit x) ∧ (withinLimit y)
      ∧ x ≠ y) → (∀ (x y : Q), (decided x) → (decided y) → x = y) → ∀ (x : Q), (decided x) → (∃ (y
      : Q), (withinLimit y) ∧ y ≠ x ∧ ¬decided y) := by
  intro Q withinLimit decided openRange unique x chosen
  obtain ⟨a,b,ha,hb,diff⟩ := openRange
  have other : ∃ y, withinLimit y ∧ y ≠ x := by
    by_cases h : a = x
    · exact ⟨b,hb,fun e => diff (h.trans e.symm)⟩
    · exact ⟨a,ha,h⟩
  obtain ⟨y,h,ne⟩ := other
  exact ⟨y,h,ne,fun fixed => ne (unique y x fixed chosen)⟩

/-- §216 and remark, first printing, pp. 214–215. Section 216 locates the continuing need for
new determinations in the specialization of principles. The further detail quantified here is
possible. The right to have a complete public code remains in place. -/
theorem generalPrinciplesAndFurtherSpecification :
    ∀ (C P D : Type) (code admitsFurtherSpecification : C → Prop) (principleIn : P → C → Prop)
      (furtherDetail : D → C → Prop) (specifiesWithoutReplacing : D → P → Prop), (∀ (c : C), (code
      c) → (admitsFurtherSpecification c)) → (∀ (c : C), (admitsFurtherSpecification c) → (∃ (p :
      P) (d : D), (principleIn p c) ∧ (furtherDetail d c) ∧ (specifiesWithoutReplacing d p))) → ∀
      (c : C), (code c) → (∃ (p : P), (principleIn p c) ∧ (∃ (d : D), (furtherDetail d c) ∧
      (specifiesWithoutReplacing d p))) := by
  intro C P D code admitsFurtherSpecification principleIn furtherDetail specifiesWithoutReplacing openTo detail c h
  obtain ⟨p,d,hp,hd,s⟩ := detail c (openTo c h)
  exact ⟨p,hp,d,hd,s⟩

/-- §217 and remark, first printing, pp. 215–216. The variable for the formalities ranges over
the set required for the acquisition taken as a whole. Hegel names contract alongside them. He
explains the form of the right by its existence in the general will and knowledge. -/
theorem proofAndLegalEfficacyOfAcquisition :
    ∀ (A F : Type) (acquisitionInDueForm : A → Prop) (formalityOf makesProvable givesLegalForce :
      F → A → Prop), (∀ (a : A), (acquisitionInDueForm a) → (∃ (f : F), (formalityOf f a))) → (∀
      (f : F) (a : A), (formalityOf f a) → (makesProvable f a) ∧ (givesLegalForce f a)) → ∀ (a :
      A), (acquisitionInDueForm a) → (∃ (f : F), (formalityOf f a) ∧ (makesProvable f a) ∧
      (givesLegalForce f a)) := by
  intro A F acquisitionInDueForm formalityOf makesProvable givesLegalForce present functions a h
  obtain ⟨f,k⟩ := present a h
  exact ⟨f,k,functions f a k⟩

/-- §218 and remark, first printing, pp. 216–217. The remark refers back to §96 on measuring
an injury in its existence. The quality or magnitude of danger for civil society varies with
the condition of society. The predicate for mitigation records the comparative direction
stated in the text. -/
theorem thePublicAspectOfAnOffence :
    ∀ (A S : Type) (crimeIn injuresGeneralConcern reducedExternalWeight mitigatedPunishment : A →
      S → Prop) (secureInItself : S → Prop), (∀ (a : A) (s : S), (crimeIn a s) →
      (injuresGeneralConcern a s)) → (∀ (a : A) (s : S), (crimeIn a s) → (secureInItself s) →
      (reducedExternalWeight a s)) → (∀ (a : A) (s : S), (reducedExternalWeight a s) →
      (mitigatedPunishment a s)) → ∀ (a : A) (s : S), (crimeIn a s) → (secureInItself s) →
      (injuresGeneralConcern a s) ∧ (mitigatedPunishment a s) := by
  intro A S crimeIn injuresGeneralConcern reducedExternalWeight mitigatedPunishment secureInItself publicAspect secure milder a s act enough
  exact ⟨publicAspect a s act,milder a s (secure a s act enough)⟩

/-- §§102, 219–220, first printing, pp. 101–102, 217–219. The response includes pursuit and
sanction. Hegel refers directly to revenge in §102. The premise concerns what assumes
actuality in the court in his account. He proceeds to explain the reconciliation of right with
itself from the side of law and of the offender. -/
theorem prosecutionByTheInjuredUniversal :
    ∀ (A : Type) (pursuedByCourt pursuedByInjuredUniversal punishment privateRevenge : A → Prop),
      (∀ (a : A), (pursuedByCourt a) → (pursuedByInjuredUniversal a)) → (∀ (a : A),
      (pursuedByInjuredUniversal a) → (punishment a) ∧ ¬privateRevenge a) → ∀ (a : A),
      (pursuedByCourt a) → (punishment a) ∧ ¬privateRevenge a := by
  intro A pursuedByCourt pursuedByInjuredUniversal punishment privateRevenge court response a h
  exact response a (court a h)

/-- §221, first printing, p. 219. The scope of nur in §221 is given by the member's disputed
right. The formula keeps the requirement about that right distinct from the member's right and
duty of appearing. -/
theorem rightAndDutyToAppear :
    ∀ (I R : Type) (member rightToAppear dutyToAppear : I → Prop) (inDispute toObtainOnlyFromCourt
      : I → R → Prop), (∀ (i : I), (member i) → (rightToAppear i) ∧ (dutyToAppear i)) → (∀ (i : I)
      (r : R), (member i) → (inDispute i r) → (toObtainOnlyFromCourt i r)) → ∀ (i : I), (member i)
      → (rightToAppear i) ∧ (dutyToAppear i) ∧ (∀ (r : R), (inDispute i r) →
      (toObtainOnlyFromCourt i r)) := by
  intro I R member rightToAppear dutyToAppear inDispute toObtainOnlyFromCourt standing court i h
  obtain ⟨r,d⟩ := standing i h
  exact ⟨r,d,fun x => court i x h⟩

/-- §§222, 226, first printing, pp. 219, 221. The steps of §222 enable the parties to bring
their evidence and reasons to bear and the judge to learn the case. Section 226 refers back to
these rights when assigning direction of the proceedings to the legally trained judge. -/
theorem proceduralActsAsRights :
    ∀ (A : Type) (presentingEvidence givingLegalGrounds proceduralRight mustBeRegulated : A →
      Prop), (∀ (a : A), (presentingEvidence a) → (proceduralRight a)) → (∀ (a : A),
      (givingLegalGrounds a) → (proceduralRight a)) → (∀ (a : A), (proceduralRight a) →
      (mustBeRegulated a)) → ∀ (a : A), ((presentingEvidence a) ∨ (givingLegalGrounds a)) →
      (proceduralRight a) ∧ (mustBeRegulated a) := by
  intro A presentingEvidence givingLegalGrounds proceduralRight mustBeRegulated evidence grounds rule a act
  have h := act.elim (evidence a) (grounds a)
  exact ⟨h,rule a h⟩

/-- §§222–223, first printing, pp. 219–220. The subdivision is that of procedural acts and
their corresponding rights. The phrase liableToAbuse retains Hegel's qualification that the
formalism can be made an instrument of wrong. The next sentence of the paragraph introduces a
required preliminary step. -/
theorem theFragmentationOfProcedure :
    ∀ (P : Type) (fragmentedCourse meansExternalToEnd liableToAbuse : P → Prop), (∀ (p : P),
      (fragmentedCourse p) → (meansExternalToEnd p)) → (∀ (p : P), (fragmentedCourse p) →
      (liableToAbuse p)) → (∃ (p : P), (fragmentedCourse p)) → (∃ (p : P), (meansExternalToEnd p)
      ∧ (liableToAbuse p)) := by
  intro P fragmentedCourse meansExternalToEnd liableToAbuse external misuse given
  obtain ⟨p,h⟩ := given
  exact ⟨p,external p h,misuse p h⟩

/-- §223, first printing, pp. 219–220. The time variable for the preliminary stage takes
submission to the tribunal and the attempt together. Hegel mentions arbitration and a court of
conciliation. What he requires at this point is the attempt. -/
theorem theAttemptAtSettlement :
    ∀ (P T : Type) (mayProceed : P → T → Prop) (submitsToSimpleCourt attemptsSettlement : P → T →
      Prop) (earlier : T → T → Prop), (∀ (p : P) (t : T), (mayProceed p t) → (∃ (s : T), (earlier
      s t) ∧ (submitsToSimpleCourt p s) ∧ (attemptsSettlement p s))) → ∀ (p : P) (t : T), (∀ (s :
      T), (earlier s t) → ¬attemptsSettlement p s) → ¬mayProceed p t := by
  intro P T mayProceed submitsToSimpleCourt attemptsSettlement earlier prior p t none advance
  obtain ⟨s,h,_,k⟩ := prior p t advance
  exact none s h k

/-- §§215, 224, first printing, pp. 213, 220. Section 224 explicitly refers to the publicity
of laws in §215. The particular content interests the parties. The universal content, the
right in the case and its determination, concerns everyone. Publicity is the possibility of
knowing the course of the proceedings. -/
theorem publicityOfTheParticularProceeding :
    ∀ (C : Type) (applicationOfLaw generalInterest rightToKnowCourse rightToKnowGrounds : C →
      Prop), (∀ (c : C), (applicationOfLaw c) → (generalInterest c)) → (∀ (c : C),
      (applicationOfLaw c) → (generalInterest c) → (rightToKnowCourse c) ∧ (rightToKnowGrounds c))
      → ∀ (c : C), (applicationOfLaw c) → (rightToKnowCourse c) ∧ (rightToKnowGrounds c) := by
  intro C applicationOfLaw generalInterest rightToKnowCourse rightToKnowGrounds concernsAll access c h
  exact access c h (concernsAll c h)

/-- §225, first printing, pp. 220–221. The variables f and g range over functions in the
process of judgment. Hegel speaks of different functions, including qualification in the first
aspect. The remark discusses how functions were distributed in Roman proceedings. -/
theorem factsAndSubsumptionInTheJudgment :
    ∀ (C F : Type) (judged qualified : C → Prop) (establishesFacts subsumes : F → C → Prop), (∀ (c
      : C), (judged c) → (∃ (f : F), (establishesFacts f c) ∧ (qualified c)) ∧ (∃ (g : F),
      (subsumes g c))) → (∀ (c : C) (f g : F), (establishesFacts f c) → (subsumes g c) → f ≠ g) →
      ∀ (c : C), (judged c) → (qualified c) ∧ (∃ (f g : F), f ≠ g ∧ (establishesFacts f c) ∧
      (subsumes g c)) := by
  intro C F judged qualified establishesFacts subsumes aspects different c finished
  obtain ⟨⟨f,h,q⟩,g,k⟩ := aspects c finished
  exact ⟨q,f,g,different c f g h k,h,k⟩

/-- §§225–226, first printing, p. 221. Section 226 identifies the second function of §225 as a
special task of the legally trained judge. It specifies what has to have happened to the
empirical appearance of the case by the time it is ready for that task. -/
theorem preparingTheCaseForSubsumption :
    ∀ (C J : Type) (subsumptionBy : J → C → Prop) (readyForApplication establishedFact
      generallyQualified : C → Prop), (∀ (j : J) (c : C), (subsumptionBy j c) →
      (readyForApplication c)) → (∀ (c : C), (readyForApplication c) → (establishedFact c) ∧
      (generallyQualified c)) → ∀ (c : C), (∃ (j : J), (subsumptionBy j c)) → (establishedFact c)
      ∧ (generallyQualified c) := by
  intro C J subsumptionBy readyForApplication establishedFact generallyQualified prior prepared c judged
  obtain ⟨j,h⟩ := judged
  exact prepared c (prior j c h)

/-- §225 remark, first printing, p. 221. Hegel illustrates the distinction of functions by the
praetor's determination in case the matter is thus and so and the appointment of a judex to
examine that matter. The conclusion needs the result of the examination. -/
theorem aConditionalDecisionByThePraetor :
    ∀ (C J : Type) (decisionApplies factsAsSpecified : C → Prop) (investigates
      establishesCondition : J → C → Prop), (∀ (c : C), (factsAsSpecified c) → (decisionApplies
      c)) → (∀ (j : J) (c : C), (investigates j c) → (establishesCondition j c) →
      (factsAsSpecified c)) → ∀ (c : C), (∃ (j : J), (investigates j c) ∧ (establishesCondition j
      c)) → (factsAsSpecified c) ∧ (decisionApplies c) := by
  intro C J decisionApplies factsAsSpecified investigates establishesCondition determination finds c investigation
  obtain ⟨j,h,k⟩ := investigation
  have fact := finds j c h k
  exact ⟨fact,determination c fact⟩

/-- §227 and remark, first printing, pp. 222–223. The remark includes drawing inferences and
combining statements, testimony and circumstances. Hegel's conclusion that conviction and
conscience are final here is stated in the second premise. The reference to the oath concerns
evidence resting on the assurances of others. -/
theorem empiricalEvidenceAndConviction :
    ∀ (C E : Type) (factualDecision : C → Prop) (basedOn empiricalMaterialOf : E → C → Prop)
      (involvesConviction : C → Prop), (∀ (c : C), (factualDecision c) → (∃ (e : E), (basedOn e c)
      ∧ (empiricalMaterialOf e c))) → (∀ (c : C) (e : E), (factualDecision c) → (basedOn e c) →
      (empiricalMaterialOf e c) → (involvesConviction c)) → ∀ (c : C), (factualDecision c) → (∃ (e
      : E), (basedOn e c)) ∧ (involvesConviction c) := by
  intro C E factualDecision basedOn empiricalMaterialOf involvesConviction evidence conviction c h
  obtain ⟨e,k,m⟩ := evidence c h
  exact ⟨⟨e,k⟩,conviction c e h k m⟩

/-- §228 and remark, first printing, pp. 223–224. The first two connections concern
subsumption of the qualified case. The third refers back to the first aspect in §225. Hegel
relates this trust especially to similarity of standing between the party and those deciding. -/
theorem thePartysRightInTheJudgment :
    ∀ (C : Type) (lawKnown proceedingPublic trustInDeciders rightAsToLaw rightAsToApplication
      rightAsToFacts : C → Prop), (∀ (c : C), (lawKnown c) → (rightAsToLaw c)) → (∀ (c : C),
      (proceedingPublic c) → (rightAsToApplication c)) → (∀ (c : C), (trustInDeciders c) →
      (rightAsToFacts c)) → ∀ (c : C), (lawKnown c) → (proceedingPublic c) → (trustInDeciders c) →
      (rightAsToLaw c) ∧ (rightAsToApplication c) ∧ (rightAsToFacts c) := by
  intro C lawKnown proceedingPublic trustInDeciders rightAsToLaw rightAsToApplication rightAsToFacts law hearing trust c k p t
  exact ⟨law c k,hearing c p,trust c t⟩

/-- §§229–230, first printing, pp. 225–226. Section 229 restricts the unity achieved in
adjudication to the particular case and abstract right. Section 230 turns to what right actual
in particularity contains, including the security of livelihood. The conclusion is relative to
that description. -/
theorem securityOfPersonAndOfSubsistence :
    ∀ (I : Type) (rightActualInParticularLife personAndPropertySecure livelihoodSecure
      welfareTreatedAsRight : I → Prop), (∀ (i : I), (rightActualInParticularLife i) →
      (personAndPropertySecure i) ∧ (livelihoodSecure i) ∧ (welfareTreatedAsRight i)) → ∀ (i : I),
      ¬livelihoodSecure i → ¬rightActualInParticularLife i := by
  intro I rightActualInParticularLife personAndPropertySecure livelihoodSecure welfareTreatedAsRight includes i insecure actual
  exact insecure (includes i actual).2.1

end PhilosophyLean.RightDevelopment.Justice

namespace PhilosophyLean.Spirit.SelfConsciousness

variable {A O C : Type}

/-! GW 9, pp. 116–124.  The following reconstruction keeps apart (i) what the
servile consciousness has achieved, (ii) what is only available “for us,” and
(iii) the additional identifications needed for the transitions to Stoicism,
Scepticism, and the unhappy consciousness. -/

/-- ¶196. Skill extends to some objects and fails on others. -/
theorem skill_over_some_is_not_universal (masters : A → O → Prop) (a : A)
    (someSkill : ∃ o, masters a o) (limit : ∃ o, ¬ masters a o) :
    (∃ x y, masters a x ∧ ¬ masters a y ∧ x ≠ y) ∧ ¬ ∀ o, masters a o := by
  obtain ⟨x,h⟩ := someSkill
  obtain ⟨y,k⟩ := limit
  exact ⟨⟨x,y,h,k,fun e => k (e ▸ h)⟩,fun all => k (all y)⟩

/-- ¶¶194, 196. What trembles is whatever was fixed in consciousness.
    A remaining attachment limits the scope of this experience. -/
theorem partial_fear {D : Type} (fixed shaken : A → D → Prop) (a : A)
    (whole : A → Prop) (depth : ∀ p, whole p → ∀ d, fixed p d → shaken p d)
    (someFear : ∃ d, fixed a d ∧ shaken a d)
    (persists : ∃ d, fixed a d ∧ ¬ shaken a d) :
    (∃ d, fixed a d ∧ shaken a d) ∧ ¬ whole a := by
  obtain ⟨d,h,k⟩ := persists
  exact ⟨someFear,fun w => k (depth a w d h)⟩

/-- ¶197. The servant encounters his own form in the thing and being
    for itself in the lord. The text identifies the two 'for us'.
    A common description follows under that identification. -/
theorem form_for_us (form self : C) (inThing inLord : C → Prop)
    (labour : inThing form) (lordship : inLord self)
    (forUs : form = self) :
    (∃ c, inThing c ∧ inLord c) ∧
      (∀ description : C → Prop, description form ↔ description self) := by
  cases forUs
  exact ⟨⟨_,labour,lordship⟩,fun _ => Iff.rfl⟩

/-- IV B, ¶197, GW 9, 116–117. A concept has determinate content. Hegel locates freedom in
being immediately at one with the content as grasped. In the case of a representation one
would still need to recall separately that it is one's representation. -/
theorem atHomeInTheConcept :
    ∀ (A O C : Type) (thinks atHome freeIn : A → O → Prop) (content : O → C → Prop) (grasps
      immediatelyOwn : A → C → Prop), (∀ (a : A) (o : O), (thinks a o) → (∃ (c : C), (content o c)
      ∧ (grasps a c))) → (∀ (a : A) (c : C), (grasps a c) → (immediatelyOwn a c)) → (∀ (a : A) (o
      : O) (c : C), (content o c) → (immediatelyOwn a c) → (atHome a o)) → (∀ (a : A) (o : O),
      (thinks a o) → (atHome a o) → (freeIn a o)) → (∀ (a : A) (o : O), (thinks a o) → (freeIn a
      o) ∧ (∃ (c : C), (content o c) ∧ (grasps a c) ∧ (immediatelyOwn a c))) := by
  intro A O C thinks atHome freeIn content grasps immediatelyOwn thinking mine together free a o h
  obtain ⟨c,specific,known⟩ := thinking a o h
  have own := mine a c known
  exact ⟨free a o h (together a o c specific own),c,specific,known,own⟩

/-- IV B, ¶200, GW 9, 118. Hegel distinguishes the tasks of the acting and the thinking
individual. When asked for a criterion the Stoic appeals to rationality. Thought abstracted
from the manifold has its determinacy given to it. This is the premise on which Hegel
criticizes the reply. -/
theorem contentForActionAndThought :
    ∀ (C : Type) (suppliedByThought givenFromOutside good trueContent : C → Prop) (guidesAction
      graspsWorld : Prop), (guidesAction → (∃ (c : C), (good c) ∧ (suppliedByThought c))) →
      (graspsWorld → (∃ (c : C), (trueContent c) ∧ (suppliedByThought c))) → (∀ (c : C), (good c)
      ∨ (trueContent c) → (givenFromOutside c)) → (∀ (c : C), (givenFromOutside c) →
      ¬suppliedByThought c) → ¬guidesAction ∧ ¬graspsWorld := by
  intro C suppliedByThought givenFromOutside good trueContent guidesAction graspsWorld action world givenContent external
  constructor
  · intro h
    obtain ⟨c,worth,origin⟩ := action h
    exact external c (givenContent c (Or.inl worth)) origin
  · intro h
    obtain ⟨c,truth,origin⟩ := world h
    exact external c (givenContent c (Or.inr truth)) origin

/-- IV B, ¶¶200–201, GW 9, 118–119. The expression “alien” shifts its application in paragraph
200. A content ceases to stand over against consciousness as an alien being when thought. The
determinate concept retains as alien the very determinacy that it receives. This supplies the
premise about the source of content in the preceding argument. -/
theorem determinacyOfTheGivenConcept :
    ∀ (C D : Type) (thought alienBeing good trueContent suppliedByThought : C → Prop)
      (determinedBy : C → D → Prop) (given : D → Prop) (guidesAction graspsWorld : Prop), (∀ (c :
      C), (good c) ∨ (trueContent c) → (thought c)) → (∀ (c : C), (thought c) → ¬alienBeing c) →
      (∀ (c : C), (thought c) → (∃ (d : D), (determinedBy c d))) → (∀ (c : C) (d : D), (thought c)
      → (determinedBy c d) → (given d)) → (∀ (c : C) (d : D), (determinedBy c d) → (given d) →
      ¬suppliedByThought c) → (guidesAction → (∃ (c : C), (good c) ∧ (suppliedByThought c))) →
      (graspsWorld → (∃ (c : C), (trueContent c) ∧ (suppliedByThought c))) → (∀ (c : C), (thought
      c) → ¬alienBeing c ∧ (∃ (d : D), (determinedBy c d) ∧ (given d))) ∧ ¬guidesAction ∧
      ¬graspsWorld := by
  intro C D thought alienBeing good trueContent suppliedByThought determinedBy given guidesAction graspsWorld considers remove determinate source external action world
  have receives : ∀ c, thought c → ¬alienBeing c ∧ ∃ d, determinedBy c d ∧ given d := by
    intro c h
    obtain ⟨d,specific⟩ := determinate c h
    exact ⟨remove c h,d,specific,source c d h specific⟩
  refine ⟨receives,contentForActionAndThought C suppliedByThought
    (fun c => ∃ d, determinedBy c d ∧ given d) good trueContent guidesAction graspsWorld
    action world (fun c h => (receives c (considers c h)).2) ?_⟩
  intro c h
  obtain ⟨d,specific,received⟩ := h
  exact external c d specific received

/-- IV B, ¶¶202–204, GW 9, 119–120. Hegel names perception and the attempts to hold fast to a
truth in danger of being lost. In scepticism consciousness itself carries out the negative
movement. That movement concerns its own comportment towards what passes for real. -/
theorem negatingHowTheObjectCounts :
    ∀ (A O R : Type) (questions : A → O → Prop) (takesAsReal : A → O → R → Prop) (setsAside : A →
      R → Prop) (a : A), (∀ (o : O), (questions a o) → (∃ (r : R), (takesAsReal a o r))) → (∀ (o :
      O) (r : R), (questions a o) → (takesAsReal a o r) → (setsAside a r)) → (∀ (o : O),
      (questions a o) → (∃ (r : R), (takesAsReal a o r) ∧ (setsAside a r))) := by
  intro A O R questions takesAsReal setsAside a attitude scope o h
  obtain ⟨r,how⟩ := attitude o h
  exact ⟨r,how,scope o r h how⟩

/-- IV B, ¶205, GW 9, 121. Hegel begins with the existence of the utterance that pronounces
absolute vanishing. In the examples that follow, seeing and hearing are activities the speaker
actually engages in. Declaring them null is a judgment of the subject concerning them. -/
theorem speakingAndSeeing :
    ∀ (A E K : Type) (proclaimsVanishing : A → E → Prop) (declaresNull : A → K → Prop) (engages :
      A → K → Prop) (does : A → E → Prop) (occurs : E → Prop) (a : A) (seeing hearing : K), (∃ (e
      : E), (proclaimsVanishing a e)) → (∀ (e : E), (proclaimsVanishing a e) → (does a e)) → (∀ (e
      : E), (does a e) → (occurs e)) → ((declaresNull a seeing) ∧ (declaresNull a hearing)) →
      ((engages a seeing) ∧ (engages a hearing)) → (∃ (e : E), (proclaimsVanishing a e) ∧ (does a
      e) ∧ (occurs e)) ∧ (∀ (k : K), k = seeing ∨ k = hearing → (declaresNull a k) ∧ (engages a
      k)) := by
  intro A E K proclaimsVanishing declaresNull engages does occurs a seeing hearing saying deed actual denial practice
  obtain ⟨e,says⟩ := saying
  have speaks := deed e says
  refine ⟨⟨e,says,speaks,actual e speaks⟩,?_⟩
  intro k casesOf
  rcases casesOf with rfl | rfl
  · exact ⟨denial.1,practice.1⟩
  · exact ⟨denial.2,practice.2⟩

/-- IV B, ¶¶204–205, GW 9, 120–121. The sceptic's tranquillity is sustained in the movement
that makes fixed determinations vanish. Hegel traces the return to contingency to the fact
that this activity of negating always has particular things to deal with. -/
theorem tranquillityInNegation :
    ∀ (A D : Type) (assured : A → Prop) (negates occupiedWith : A → D → Prop) (contingent : D →
      Prop), (∀ (a : A), (assured a) → (∃ (d : D), (contingent d) ∧ (negates a d))) → (∀ (a : A)
      (d : D), (negates a d) → (occupiedWith a d)) → (∀ (a : A), (assured a) → (∃ (d : D),
      (contingent d) ∧ (negates a d) ∧ (occupiedWith a d))) := by
  intro A D assured negates occupiedWith contingent movement concerns a calm
  obtain ⟨d,detail,act⟩ := movement a calm
  exact ⟨d,detail,act,concerns a d act⟩

/-- IV B, ¶205, GW 9, 121. Hegel's second turn is prompted by confronting the sceptic with the
inequality just asserted. The connection between the turns is the particular assertion taken
up again. What returns is the assertion of equality. -/
theorem answeringWhatWasJustSaid :
    ∀ (U : Type) (equalClaim unequalClaim putToSceptic : U → Prop) (answer : U → U → Prop) (u :
      U), (equalClaim u) → (putToSceptic u) → (∀ (x : U), (equalClaim x) → (putToSceptic x) → (∃
      (y : U), (answer y x) ∧ (unequalClaim y))) → (∀ (y : U), (answer y u) → (unequalClaim y) →
      (putToSceptic y)) → (∀ (y : U), (unequalClaim y) → (putToSceptic y) → (∃ (z : U), (answer z
      y) ∧ (equalClaim z))) → (∃ (v w : U), (answer v u) ∧ (unequalClaim v) ∧ (putToSceptic v) ∧
      (answer w v) ∧ (equalClaim w)) := by
  intro U equalClaim unequalClaim putToSceptic answer u given shown first confront second
  obtain ⟨v,vu,inequality⟩ := first u given shown
  have challenge := confront v vu inequality
  obtain ⟨w,wv,equality⟩ := second v inequality challenge
  exact ⟨v,w,vu,inequality,challenge,wv,equality⟩

/-- IV B, ¶¶207–209, GW 9, 122–123. Victory turns into defeat because the ascent is itself the
act of this consciousness. The individual it seeks to be rid of reappears in its very
consciousness of the unchangeable. The quantifiers range over the experience Hegel is
describing. -/
theorem individualityInTheAscent :
    ∀ (A E : Type) (rises consciousOfSelf : A → E → Prop) (presentTo asIndividual : A → E → Prop)
      (a : A), (∀ (e : E), (rises a e) → (consciousOfSelf a e)) → (∀ (e : E), (rises a e) →
      (consciousOfSelf a e) → (asIndividual a e)) → (∀ (e : E), (presentTo a e) → (rises a e)) →
      (∃ (e : E), (presentTo a e)) → (∃ (e : E), (presentTo a e) ∧ (asIndividual a e)) ∧ ¬(∃ (e :
      E), (presentTo a e) ∧ ¬asIndividual a e) := by
  intro A E rises consciousOfSelf presentTo asIndividual a own individual ascent experienced
  have both : ∀ e, presentTo a e → asIndividual a e :=
    fun e h => individual e (ascent e h) (own e (ascent e h))
  obtain ⟨e,h⟩ := experienced
  exact ⟨⟨e,h,both e h⟩,fun ⟨f,p,missing⟩ => missing (both f p)⟩

/-- IV B, ¶¶210–211, GW 9, 123. In the second of Hegel's three descriptions the unchangeable
appears as an individual like the one seeking it. The third says that this individual finds
itself in the unchangeable. Paragraph 211 explicitly limits what has so far emerged to
appearances for the divided consciousness. -/
theorem thisIndividualInTheUnchangeable :
    ∀ (A E : Type) (appearsIn : E → A → Prop) (findsSelf reconciled : A → E → Prop) (a : A) (u v :
      E), (∃ (b : A), (appearsIn u b)) → ¬appearsIn u a → (findsSelf a v) → (∀ (x : A) (e : E),
      (findsSelf x e) → (appearsIn e x) ∧ (reconciled x e)) → (∃ (b : A), b ≠ a ∧ (appearsIn u b))
      ∧ ¬findsSelf a u ∧ u ≠ v ∧ (appearsIn v a) ∧ (reconciled a v) := by
  intro A E appearsIn findsSelf reconciled a u v embodied other found meaning
  obtain ⟨b,there⟩ := embodied
  obtain ⟨own,peace⟩ := meaning a v found
  have notYet : ¬findsSelf a u := fun h => other (meaning a u h).1
  exact ⟨⟨b,fun eq => other (eq ▸ there),there⟩,notYet,fun eq => other (eq.symm ▸ own),own,peace⟩

/-- IV B, ¶¶212–213, GW 9, 123–124. In paragraph 212 taking a sensible individual shape seems
to bring the unchangeable nearer. Hegel locates the obstacle to present union in the very
shape that gave rise to the hope. The restriction concerns the attempt to possess this
sensible individual. -/
theorem hopeAndDistanceInOneShape :
    ∀ (F : Type) (shape groundsHope contingent fulfils : F → Prop), (∃ (f : F), (shape f)) → (∀ (f
      : F), (shape f) → (groundsHope f) ∧ (contingent f)) → (∀ (f : F), (contingent f) → ¬fulfils
      f) → (∃ (f : F), (shape f) ∧ (groundsHope f) ∧ ¬fulfils f) ∧ ¬(∃ (f : F), (shape f) ∧
      (fulfils f)) := by
  intro F shape groundsHope contingent fulfils appears twoSides barrier
  obtain ⟨f,shown⟩ := appears
  obtain ⟨hope,actual⟩ := twoSides f shown
  exact ⟨⟨f,shown,hope,barrier f actual⟩,fun ⟨g,h,done⟩ => barrier g (twoSides g h).2 done⟩

/-- IV B, ¶212, GW 9, 124. Hegel specifies a temporal loss and a continuing spatial distance.
The domain is restricted to the individual manifestation sought by this consciousness. Both
determinations are taken from his account of that relation. -/
theorem distanceOfTheSensibleIndividual :
    ∀ (O T : Type) (sensible : O → Prop) (appeared vanished remote presentHere presentNow : O → T
      → Prop) (before : T → T → Prop) (now : T), (∀ (x : O), (sensible x) → (∃ (t : T), (before t
      now) ∧ (appeared x t) ∧ (remote x t))) → (∀ (x : O) (t : T), (sensible x) → (before t now) →
      (appeared x t) → (vanished x now)) → (∀ (x : O) (t : T), (sensible x) → (before t now) →
      (remote x t) → (remote x now)) → (∀ (x : O), (presentHere x now) → ¬remote x now) → (∀ (x :
      O), (presentNow x now) → ¬vanished x now) → (∀ (x : O), (sensible x) → (∃ (t : T), (before t
      now) ∧ (appeared x t)) ∧ (vanished x now) ∧ (remote x now) ∧ ¬presentHere x now ∧
      ¬presentNow x now) := by
  intro O T sensible appeared vanished remote presentHere presentNow before now past gone persists here current x actual
  obtain ⟨t,earlier,was,far⟩ := past x actual
  have lost := gone x t actual earlier was
  have still := persists x t actual earlier far
  exact ⟨⟨t,earlier,was⟩,lost,still,fun h => here x h still,fun h => current x h lost⟩

end PhilosophyLean.Spirit.SelfConsciousness

namespace PhilosophyLean.RightDevelopment.PublicCare

/-- §§231–232, first printing, pp. 226–227. Hegel includes both relations to other individuals
and relations to public arrangements serving a common end. The formula concerns the former,
and the class of relations in which the effect has become contingent for the agent. -/
theorem theExternalRelationsOfPrivateActs :
    ∀ (A I : Type) (permittedInItself : A → Prop) (hasExternalRelationTo possiblyHarms : A → I →
      Prop) (effectBeyondControl : A → Prop), (∀ (a : A) (i : I), (permittedInItself a) →
      (hasExternalRelationTo a i) → (effectBeyondControl a) ∧ (possiblyHarms a i)) → ∀ (a : A),
      (permittedInItself a) → (∃ (i : I), (hasExternalRelationTo a i)) → (effectBeyondControl a) ∧
      (∃ (i : I), (hasExternalRelationTo a i) ∧ (possiblyHarms a i)) := by
  intro A I permittedInItself hasExternalRelationTo possiblyHarms effectBeyondControl outward a h link
  obtain ⟨i,k⟩ := link
  obtain ⟨b,m⟩ := outward a i h k
  exact ⟨b,i,k,m⟩

/-- §§232–233, first printing, pp. 226–227. In §233 Hegel says that causing no harm is equally
a contingency. The proof makes the scope of the two occurrences of possibility explicit. He
goes on to connect this with the ground of penal regulation by the police. -/
theorem theContingencyOfAbsenceOfHarm :
    ∀ (A C : Type) (possibleFor harmful : C → A → Prop), ∀ (a : A), (∃ (c : C), (possibleFor c a)
      ∧ (harmful c a)) → (∃ (c : C), (possibleFor c a) ∧ ¬harmful c a) → ¬(∀ (c : C), (possibleFor
      c a) → ¬harmful c a) ∧ ¬(∀ (c : C), (possibleFor c a) → (harmful c a)) := by
  intro A C possibleFor harmful a harm safe
  obtain ⟨c,h,k⟩ := harm
  obtain ⟨d,u,v⟩ := safe
  exact ⟨fun never => never c h k,fun always => v (always d u)⟩

/-- §234, first printing, p. 227. Hegel names customs, the spirit of the constitution, the
current state and the present danger. The change in the requirement for the same action is an
explicit condition of this inference, not an example attributed to him. -/
theorem theCircumstancesOfSupervision :
    ∀ (A C : Type) (conditionsApply toSupervise : A → C → Prop), (∃ (a : A) (c d : C),
      (conditionsApply a c) ∧ (conditionsApply a d) ∧ (toSupervise a c) ∧ ¬toSupervise a d) → ¬(∃
      (rule : A → Prop), ∀ (a : A) (c : C), (conditionsApply a c) → ((rule a) ↔ (toSupervise a
      c))) := by
  intro A C conditionsApply toSupervise varies uniform
  obtain ⟨a,c,d,h,k,yes,no⟩ := varies
  obtain ⟨rule,correct⟩ := uniform
  exact no ((correct a d k).mp ((correct a c h).mpr yes))

/-- §235, first printing, pp. 227–228. Section 235 refers to procuring and exchanging the
means of satisfaction and to shortening inquiries and negotiations. In this setting an affair
for all can be the business of one. Hegel also speaks of facilities for shared use. -/
theorem sharedProvisionForDailyNeeds :
    ∀ (B I : Type) (handlesForAll : I → B → Prop) (commonBusiness publicOversightDue
      publicProvisionDue : B → Prop), (∀ (i : I) (b : B), (handlesForAll i b) → (commonBusiness
      b)) → (∀ (b : B), (commonBusiness b) → (publicOversightDue b) ∧ (publicProvisionDue b)) → ∀
      (b : B), (∃ (i : I), (handlesForAll i b)) → (publicOversightDue b) ∧ (publicProvisionDue b) := by
  intro B I handlesForAll commonBusiness publicOversightDue publicProvisionDue common requires b handled
  obtain ⟨i,h⟩ := handled
  exact requires b (common i b h)

/-- §236, first printing, p. 228. Hegel speaks of the right of the public not to be cheated
and the examination of goods as a common affair. He also mentions regulation of prices for
articles of the most common necessity. The proof concerns permission for inspection. -/
theorem publiclyOfferedGoodsOfDailyUse :
    ∀ (G : Type) (dailyUse publiclyDisplayedForSale offeredToPublic mayBeInspectedForPublic : G →
      Prop), (∀ (g : G), (dailyUse g) → (publiclyDisplayedForSale g) → (offeredToPublic g)) → (∀
      (g : G), (dailyUse g) → (offeredToPublic g) → (mayBeInspectedForPublic g)) → ∀ (g : G),
      (dailyUse g) → (publiclyDisplayedForSale g) → (offeredToPublic g) ∧ (mayBeInspectedForPublic
      g) := by
  intro G dailyUse publiclyDisplayedForSale offeredToPublic mayBeInspectedForPublic offer inspect g daily displayed
  have publicOffer := offer g daily displayed
  exact ⟨publicOffer,inspect g daily publicOffer⟩

/-- §§200, 237, first printing, pp. 200, 229. Hegel returns in §237 to the possibility of
sharing in the general resources. The qualification concerns the individual side and names
skill, health and capital. He also calls the public security itself incomplete. -/
theorem generalSecurityAndTheConditionsOfParticipation :
    ∀ (I : Type) (opportunitySecured subjectToContingency assuredRegardlessOfCircumstances : I →
      Prop), (∀ (i : I), (opportunitySecured i) → (subjectToContingency i)) → (∀ (i : I),
      (subjectToContingency i) → ¬assuredRegardlessOfCircumstances i) → ∀ (i : I),
      (opportunitySecured i) → ¬assuredRegardlessOfCircumstances i := by
  intro I opportunitySecured subjectToContingency assuredRegardlessOfCircumstances remains limits i h
  exact limits i (remains i h)

/-- §238, first printing, pp. 229–230. The first premise condenses the account of civil
society separating members of the family as independent persons, substituting its own
conditions of subsistence and making the family dependent on them. The subject of both final
clauses is kept fixed. -/
theorem theIndividualAsAChildOfCivilSociety :
    ∀ (I F : Type) (memberOf : I → F → Prop) (familyDepends : F → Prop) (childOfSociety
      hasRightsAgainstSociety societyHasClaimsOn : I → Prop), (∀ (i : I) (f : F), (memberOf i f) →
      (familyDepends f) → (childOfSociety i)) → (∀ (i : I), (childOfSociety i) →
      (hasRightsAgainstSociety i) ∧ (societyHasClaimsOn i)) → ∀ (i : I), (∃ (f : F), (memberOf i
      f) ∧ (familyDepends f)) → (hasRightsAgainstSociety i) ∧ (societyHasClaimsOn i) := by
  intro I F memberOf familyDepends childOfSociety hasRightsAgainstSociety societyHasClaimsOn position relations i family
  obtain ⟨f,h,d⟩ := family
  exact relations i (position i f h d)

/-- §239, first printing, p. 230. Section 239 describes the right and duty of civil society in
the character of a universal family. The passage mentions education completed by others than
the parents as a particularly important occasion for oversight. -/
theorem theEducationalTaskOfCivilSociety :
    ∀ (E : Type) (qualifiesForMembership commonProvisionPossible oversightDue commonProvisionDue :
      E → Prop), (∀ (e : E), (qualifiesForMembership e) → (oversightDue e)) → (∀ (e : E),
      (qualifiesForMembership e) → (commonProvisionPossible e) → (commonProvisionDue e)) → ∀ (e :
      E), (qualifiesForMembership e) → (oversightDue e) ∧ ((commonProvisionPossible e) →
      (commonProvisionDue e)) := by
  intro E qualifiesForMembership commonProvisionPossible oversightDue commonProvisionDue oversight provide e h
  exact ⟨oversight e h,provide e h⟩

/-- §240, first printing, p. 230. The triggering condition includes the loss of security
through dissipation. Hegel specifies that the action taken in the person's stead is to carry
out both the end of society and that of the person. -/
theorem dissipationAndGuardianship :
    ∀ (I F : Type) (member dissipatesSecurityOfBoth : I → F → Prop) (rightToPlaceUnderGuardianship
      dutyToPlaceUnderGuardianship toActInTheirStead : I → Prop), (∀ (i : I) (f : F), (member i f)
      → (dissipatesSecurityOfBoth i f) → (rightToPlaceUnderGuardianship i) ∧
      (dutyToPlaceUnderGuardianship i)) → (∀ (i : I), (dutyToPlaceUnderGuardianship i) →
      (toActInTheirStead i)) → ∀ (i : I), (∃ (f : F), (member i f) ∧ (dissipatesSecurityOfBoth i
      f)) → (rightToPlaceUnderGuardianship i) ∧ (dutyToPlaceUnderGuardianship i) ∧
      (toActInTheirStead i) := by
  intro I F member dissipatesSecurityOfBoth rightToPlaceUnderGuardianship dutyToPlaceUnderGuardianship toActInTheirStead guard act i given
  obtain ⟨f,h,d⟩ := given
  obtain ⟨right,duty⟩ := guard i f h d
  exact ⟨right,duty,act i duty⟩

/-- §241, first printing, pp. 230–231. Hegel mentions skill and education, justice, health
care and often even religious consolation. The existential claim takes a consequence of
varying degrees of deprivation. On the broader family tie the first printing points to §281,
read here with the later transcription as §181. -/
theorem needsThatPersistInPoverty :
    ∀ (I B : Type) (inPoverty retainsSocialNeeds : I → Prop) (socialBenefit : B → Prop)
      (accessImpaired : I → B → Prop), (∀ (i : I), (inPoverty i) → (retainsSocialNeeds i)) → (∀ (i
      : I), (inPoverty i) → (∃ (b : B), (socialBenefit b) ∧ (accessImpaired i b))) → (∃ (i : I),
      (inPoverty i)) → (∃ (i : I) (b : B), (retainsSocialNeeds i) ∧ (socialBenefit b) ∧
      (accessImpaired i b)) := by
  intro I B inPoverty retainsSocialNeeds socialBenefit accessImpaired still deprived poverty
  obtain ⟨i,h⟩ := poverty
  obtain ⟨b,k,lack⟩ := deprived i h
  exact ⟨i,b,still i h,k,lack⟩

/-- §242 and remark, first printing, p. 231. Hegel mentions the circumstances of the person in
distress and feeling and love. Because aid of this kind depends on contingency, society seeks
the common element of need and relief. In the remark he mentions public institutions for the
poor, hospitals and street lighting. -/
theorem generalProvisionAndPersonalAssistance :
    ∀ (D : Type) (particularDistress callsForPersonalHelp hasGeneralProvision helpStillHasAPlace :
      D → Prop), (∀ (d : D), (particularDistress d) → (callsForPersonalHelp d)) → (∀ (d : D),
      (hasGeneralProvision d) → (callsForPersonalHelp d) → (helpStillHasAPlace d)) → (∃ (d : D),
      (particularDistress d) ∧ (hasGeneralProvision d)) → (∃ (d : D), (hasGeneralProvision d) ∧
      (helpStillHasAPlace d)) := by
  intro D particularDistress callsForPersonalHelp hasGeneralProvision helpStillHasAPlace personal place situation
  obtain ⟨d,h,p⟩ := situation
  exact ⟨d,p,place d p (personal d h)⟩

/-- §§243–244, first printing, p. 232. Section 243 relates the narrowing of labour to
dependence and hardship. In §244 the phrase und damit connects the loss of feeling with the
fall below a social measure. Both are retained in the antecedent. The variable ranges over
social situations, not individuals. -/
theorem theFormationHegelCallsPoebel :
    ∀ (S : Type) (massBelowUsualSubsistence lossOfSenseOfRightAndHonour formationOfPoebel
      easierConcentration : S → Prop), (∀ (s : S), (massBelowUsualSubsistence s) →
      (lossOfSenseOfRightAndHonour s) → (formationOfPoebel s)) → (∀ (s : S), (formationOfPoebel s)
      → (easierConcentration s)) → ∀ (s : S), (massBelowUsualSubsistence s) →
      (lossOfSenseOfRightAndHonour s) → (formationOfPoebel s) ∧ (easierConcentration s) := by
  intro S massBelowUsualSubsistence lossOfSenseOfRightAndHonour formationOfPoebel easierConcentration formation concentration s fall loss
  have h := formation s fall loss
  exact ⟨h,concentration s h⟩

/-- §245. Accounting for an increase in demand as well as an increase in production. -/

theorem excess_grows {output demand : Nat} (prior : demand ≤ output)
    (extra absorbed : Nat) :
    output - demand < output + extra - (demand + absorbed) ↔ absorbed < extra := by
  omega

/-- §245, first printing, pp. 232–233. Hegel considers direct maintenance at the usual
standard of living and subsistence mediated by work. He connects the former with a cost to
independence and honour and the latter with a growth of output where productive consumers are
already relatively scarce. The last inference depends on the circumstances in §245. -/
theorem provisionAndItsConsequences :
    ∀ (M : Type) (direct byWork secured withoutWork conflicts moreGoods worsens : M → Prop), (∀ (m
      : M), (direct m) → (secured m) ∧ (withoutWork m)) → (∀ (m : M), (secured m) → (withoutWork
      m) → (conflicts m)) → (∀ (m : M), (byWork m) → (moreGoods m)) → (∀ (m : M), (byWork m) →
      (moreGoods m) → (worsens m)) → ∀ (m : M), (direct m) ∨ (byWork m) → ((direct m) ∧ (secured
      m) ∧ (conflicts m)) ∨ ((byWork m) ∧ (moreGoods m) ∧ (worsens m)) := by
  intro M direct byWork secured withoutWork conflicts moreGoods worsens supply independence production aggravation m proposal
  rcases proposal with d | w
  · obtain ⟨s,h⟩ := supply m d
    exact Or.inl ⟨d,s,independence m s h⟩
  · have more := production m w
    exact Or.inr ⟨w,more,aggravation m w more⟩

/-- §246, first printing, pp. 233–234. Section 246 describes the peoples among whom this
particular civil society seeks consumers. The relative clause links their lesser supply to the
very means that the society has in excess. Hegel also mentions a difference in industrial
skill. The verb at the end is to seek. -/
theorem thePeoplesAmongWhomConsumersAreSought :
    ∀ (P G : Type) (seeksAmong lessIndustry : P → Prop) (inSurplus : G → Prop) (lessOf : P → G →
      Prop), (∃ (p : P), (seeksAmong p) ∧ ((∃ (g : G), (inSurplus g) ∧ (lessOf p g)) ∨
      (lessIndustry p))) ↔ (∃ (p : P) (g : G), (seeksAmong p) ∧ (inSurplus g) ∧ (lessOf p g)) ∨ (∃
      (p : P), (seeksAmong p) ∧ (lessIndustry p)) := by
  intro P G seeksAmong lessIndustry inSurplus lessOf
  constructor
  · rintro ⟨p,aim,⟨g,many,fewer⟩ | industry⟩
    · exact Or.inl ⟨p,g,aim,many,fewer⟩
    · exact Or.inr ⟨p,aim,industry⟩
  · rintro (⟨p,g,aim,many,fewer⟩ | ⟨p,aim,industry⟩)
    · exact ⟨p,aim,Or.inl ⟨g,many,fewer⟩⟩
    · exact ⟨p,aim,Or.inr industry⟩

/-- §§246–247, first printing, pp. 233–234. Section 246 speaks of seeking, and specifies
peoples considered to have less of certain means or industrial skill. Section 247 turns to the
sea, risk and the intercourse of distant lands through contract. The success of the search
remains open. -/
theorem theSearchForConsumersAbroad :
    ∀ (S P G : Type) (hasSurplus : S → G → Prop) (seeksConsumers seeksSubsistenceByTrade : S → P →
      G → Prop) (abroad : S → P → Prop), (∀ (s : S) (p : P) (g : G), (hasSurplus s g) → (abroad s
      p) → (seeksConsumers s p g) → (seeksSubsistenceByTrade s p g)) → ∀ (s : S) (g : G),
      (hasSurplus s g) → (∃ (p : P), (abroad s p) ∧ (seeksConsumers s p g)) → (∃ (p : P), (abroad
      s p) ∧ (seeksConsumers s p g) ∧ (seeksSubsistenceByTrade s p g)) := by
  intro S P G hasSurplus seeksConsumers seeksSubsistenceByTrade abroad aim s g enough search
  obtain ⟨p,a,c⟩ := search
  exact ⟨p,a,c,aim s p g enough a c⟩

end PhilosophyLean.RightDevelopment.PublicCare

namespace PhilosophyLean.RightDevelopment.Incorporation

/-- §248, first printing, p. 235. The population variable ranges over parts of the population.
The subject of the second effect is the developed civil society of which §248 speaks. These
effects are attributed to Hegel's account, limited to the parties he describes here. -/
theorem colonizationAsDescribedInTheText :
    ∀ (S L I : Type) (colonizes newDemandAndField : S → L → Prop) (partOfPopulation : I → S →
      Prop) (returnsToFamilyPrinciple : I → L → Prop), (∀ (s : S) (l : L), (colonizes s l) → (∃ (i
      : I), (partOfPopulation i s) ∧ (returnsToFamilyPrinciple i l))) → (∀ (s : S) (l : L),
      (colonizes s l) → (newDemandAndField s l)) → ∀ (s : S), (∃ (l : L), (colonizes s l)) → (∃ (l
      : L) (i : I), (partOfPopulation i s) ∧ (returnsToFamilyPrinciple i l) ∧ (newDemandAndField s
      l)) := by
  intro S L I colonizes newDemandAndField partOfPopulation returnsToFamilyPrinciple settlers home s movement
  obtain ⟨l,h⟩ := movement
  obtain ⟨i,fromS,back⟩ := settlers s l h
  exact ⟨l,i,fromS,back,home s l h⟩

/-- §§249–251, first printing, pp. 235–236. Hegel locates the corporation primarily in
industry and trade. What is alike in a branch of work comes to exist as common in the
association. The range of its end is stated in the last clause of §251. -/
theorem theCommonEndWithinABranch :
    ∀ (I C E : Type) (member : I → C → Prop) (commonEnd : C → E → Prop) (pursues : I → E → Prop)
      (withinTrade : C → E → Prop), (∀ (i : I) (c : C) (e : E), (member i c) → (commonEnd c e) →
      (pursues i e)) → (∀ (c : C) (e : E), (commonEnd c e) → (withinTrade c e)) → ∀ (i : I) (c :
      C), (member i c) → (∃ (e : E), (commonEnd c e)) → (∃ (e : E), (commonEnd c e) ∧ (pursues i
      e) ∧ (withinTrade c e)) := by
  intro I C E member commonEnd pursues withinTrade aim limit i c h purpose
  obtain ⟨e,k⟩ := purpose
  exact ⟨e,k,aim i c e h k,limit c e k⟩

/-- §252, first printing, pp. 236–237. Hegel places the corporation under public supervision
and includes care for its members and education for membership. The predicates refer to
admission in the exercise of the right as described. They give no formula for fixing how many
are to be admitted. -/
theorem theConditionsOfAdmission :
    ∀ (C I : Type) (admissionUnderRule competent upright : C → I → Prop) (numberWithinLimit : C →
      Prop), (∀ (c : C) (i : I), (admissionUnderRule c i) → (competent c i) ∧ (upright c i)) → (∀
      (c : C) (i : I), (admissionUnderRule c i) → (numberWithinLimit c)) → ∀ (c : C), (∃ (i : I),
      (admissionUnderRule c i)) → (numberWithinLimit c) ∧ (∃ (i : I), (admissionUnderRule c i) ∧
      (competent c i) ∧ (upright c i)) := by
  intro C I admissionUnderRule competent upright numberWithinLimit qualities size c admitted
  obtain ⟨i,h⟩ := admitted
  exact ⟨size c i h,i,h,qualities c i h⟩

/-- §§254–255, first printing, pp. 238–239. Section 254 describes in what sense exercise of
skill is restricted. Section 255 calls the corporation the second ethical root of the state
after the family. It locates the realization of particular welfare as a right in this union. -/
theorem exercisingSkillForACommonEnd :
    ∀ (I C : Type) (exerciseInCorporation recognizedAndSecure worksForCommonEnd welfareAsRight : I
      → C → Prop), (∀ (i : I) (c : C), (exerciseInCorporation i c) → (recognizedAndSecure i c) ∧
      (worksForCommonEnd i c)) → (∀ (i : I) (c : C), (exerciseInCorporation i c) → (welfareAsRight
      i c)) → ∀ (i : I), (∃ (c : C), (exerciseInCorporation i c)) → (∃ (c : C),
      (recognizedAndSecure i c) ∧ (worksForCommonEnd i c) ∧ (welfareAsRight i c)) := by
  intro I C exerciseInCorporation recognizedAndSecure worksForCommonEnd welfareAsRight work welfare i participation
  obtain ⟨c,h⟩ := participation
  obtain ⟨a,b⟩ := work i c h
  exact ⟨c,a,b,welfare i c h⟩

/-- §256 and remark, first printing, pp. 239–240. Hegel speaks of the course of the scientific
concept and then of actuality. The first premise refers to the specific development described
in the remark, beginning in immediate ethical life and passing through the differentiation in
civil society. -/
theorem theStateAsResultAndGround :
    ∀ (S F C : Type) (appearsAsResult shownAsGround : S → Prop) (developmentWithin : F → C → S →
      Prop) (presupposedBy : S → F → C → Prop), (∀ (s : S), (appearsAsResult s) → (shownAsGround
      s)) → (∀ (s : S) (f : F) (c : C), (shownAsGround s) → (developmentWithin f c s) →
      (presupposedBy s f c)) → ∀ (s : S), (appearsAsResult s) → (∃ (f : F) (c : C),
      (developmentWithin f c s)) → (shownAsGround s) ∧ (∃ (f : F) (c : C), (developmentWithin f c
      s) ∧ (presupposedBy s f c)) := by
  intro S F C appearsAsResult shownAsGround developmentWithin presupposedBy ground real s result development
  obtain ⟨f,c,h⟩ := development
  have g := ground s result
  exact ⟨g,f,c,h,real s f c g h⟩

end PhilosophyLean.RightDevelopment.Incorporation

namespace PhilosophyLean.RightDevelopment.StateIdea

/-- §260, first printing, p. 251. The first clause locates the development of personal
individuality and interests in family and civil society. The subsequent reference to
knowledge, will and action concerns these very individuals. The formula records the common
subject of these clauses. -/
theorem theDevelopmentOfParticularInterests :
    ∀ (I S : Type) (concreteFreedom : S → Prop) (member particularInterestsDevelop
      rightAcknowledged knowinglyActsForWhole : I → S → Prop), (∀ (s : S) (i : I),
      (concreteFreedom s) → (member i s) → (particularInterestsDevelop i s) ∧ (rightAcknowledged i
      s)) → (∀ (s : S) (i : I), (concreteFreedom s) → (member i s) → (knowinglyActsForWhole i s))
      → ∀ (s : S), (concreteFreedom s) → (∃ (i : I), (member i s)) → (∃ (i : I),
      (particularInterestsDevelop i s) ∧ (rightAcknowledged i s) ∧ (knowinglyActsForWhole i s)) := by
  intro I S concreteFreedom member particularInterestsDevelop rightAcknowledged knowinglyActsForWhole personal common s h population
  obtain ⟨i,k⟩ := population
  obtain ⟨d,r⟩ := personal s i h k
  exact ⟨i,d,r,common s i h k⟩

/-- §260, first printing, p. 251. The formulation takes the necessity expressed in weder das
Allgemeine ohne das besondere Interesse, Wissen und Wollen. It uses a minimal existential
reading of participation. Hegel goes on to speak of the strength and depth of the principle of
modern states. -/
theorem theParticularInTheActualityOfTheUniversal :
    ∀ (S I : Type) (universalCarriedOut : S → Prop) (contributes interested knows wills : I → S →
      Prop), (∀ (s : S), (universalCarriedOut s) → (∃ (i : I), (contributes i s) ∧ (interested i
      s) ∧ (knows i s) ∧ (wills i s))) → ∀ (s : S), (∀ (i : I), (contributes i s) → (interested i
      s) → (knows i s) → ¬wills i s) → ¬universalCarriedOut s := by
  intro S I universalCarriedOut contributes interested knows wills requires s missing realized
  obtain ⟨i,c,p,k,w⟩ := requires s realized
  exact missing i c p k w

/-- §257, first printing, p. 241. The predicates concern Hegel's description of ethical spirit
here. He calls the state the essence, end and product of the individual's activity. The
relation of finding substantial freedom includes his reference to the individual's
disposition. -/
theorem customAndTheActivityOfIndividuals :
    ∀ (S I : Type) (ethicalState immediateExistenceInCustom : S → Prop) (memberOf
      mediatesByKnowingAndActing findsSubstantialFreedomIn : I → S → Prop), (∀ (s : S),
      (ethicalState s) → (immediateExistenceInCustom s)) → (∀ (s : S) (i : I), (ethicalState s) →
      (memberOf i s) → (mediatesByKnowingAndActing i s) ∧ (findsSubstantialFreedomIn i s)) → ∀ (s
      : S), (ethicalState s) → (∃ (i : I), (memberOf i s)) → (immediateExistenceInCustom s) ∧ (∃
      (i : I), (mediatesByKnowingAndActing i s) ∧ (findsSubstantialFreedomIn i s)) := by
  intro S I ethicalState immediateExistenceInCustom memberOf mediatesByKnowingAndActing findsSubstantialFreedomIn custom individual s h population
  obtain ⟨i,k⟩ := population
  exact ⟨custom s h,i,individual s i h k⟩

/-- §258 and remark, first printing, pp. 241–242. The variables refer to accounts of the
state. The remark presents this consequence as following from conflating the state with civil
society. Hegel has just called membership the highest duty of individuals. -/
theorem theInferenceAboutOptionalMembership :
    ∀ (S : Type) (reducesStateToProtection privateInterestFinal membershipOptional : S → Prop), (∀
      (s : S), (reducesStateToProtection s) → (privateInterestFinal s)) → (∀ (s : S),
      (privateInterestFinal s) → (membershipOptional s)) → ∀ (s : S), (reducesStateToProtection s)
      → (privateInterestFinal s) ∧ (membershipOptional s) := by
  intro S reducesStateToProtection privateInterestFinal membershipOptional reduction optional s h
  have p := reduction s h
  exact ⟨p,optional s p⟩

/-- §258 remark, first printing, p. 243. Hegel gives Rousseau credit for making will the
principle and identifies the further determination that draws his criticism. This is Hegel's
characterization in §258. The proof leaves the accuracy of his reading of Rousseau open. -/
theorem hegelOnTheGeneralWillInRousseau :
    ∀ (T : Type) (takesWillAsPrinciple commonElementOfIndividualWills contractualUnion
      dependsOnConsent : T → Prop), (∀ (t : T), (takesWillAsPrinciple t) →
      (commonElementOfIndividualWills t) → (contractualUnion t)) → (∀ (t : T), (contractualUnion
      t) → (dependsOnConsent t)) → ∀ (t : T), (takesWillAsPrinciple t) →
      (commonElementOfIndividualWills t) → (contractualUnion t) ∧ (dependsOnConsent t) := by
  intro T takesWillAsPrinciple commonElementOfIndividualWills contractualUnion dependsOnConsent contract consent t will common
  have c := contract t will common
  exact ⟨c,consent t c⟩

/-- §261 remark, first printing, p. 253. The first premise reports Hegel's wording in this
argument on the principle of personal freedom. He expressly excludes religious duties from
this discussion. Neither premises nor conclusion concerns the work demanded of enslaved people
as a matter of fact. -/
theorem theRestrictionOnTheSentenceAboutSlaves :
    ∀ (I D : Type) (slave enjoysRights : I → Prop) (duty : I → D → Prop) (inScope : D → Prop), (∀
      (i : I), (slave i) → ¬enjoysRights i) → (∀ (i : I) (d : D), (inScope d) → (duty i d) →
      (enjoysRights i)) → ∀ (i : I), (slave i) → ¬(∃ (d : D), (inScope d) ∧ (duty i d)) := by
  intro I D slave enjoysRights duty inScope noRights joined i h obligation
  obtain ⟨d,r,k⟩ := obligation
  exact noRights i h (joined i d r k)

/-- §261 remark, first printing, pp. 252–253. Hegel cites the son's relation to the father and
the citizen's relation to prince and government. The premise isolates one direction in which
contents may differ. The conclusion needs no claim about all the other contents in that
relation. -/
theorem differentContentsWithinOneRelation :
    ∀ (I R D : Type) (dutyIn rightIn : I → R → D → Prop), ∀ (i : I) (r : R), (∃ (d : D), (dutyIn i
      r d) ∧ ¬rightIn i r d) → (∃ (e : D), (rightIn i r e)) → (∃ (d e : D), (dutyIn i r d) ∧
      (rightIn i r e) ∧ d ≠ e) := by
  intro I R D dutyIn rightIn i r difference right
  obtain ⟨d,h,no⟩ := difference
  obtain ⟨e,k⟩ := right
  exact ⟨d,e,h,k,fun eq => no (eq.symm ▸ k)⟩

/-- §261 remark, first printing, pp. 253–254. Here performing a duty means performing the
services and tasks for the state discussed at the end of the remark. Protection includes
person and property. The text adds attention to the individual's particular welfare. -/
theorem theCitizenInTheFulfilmentOfDuty :
    ∀ (I S : Type) (performsDuty protectedAsCitizen awareOfMembership helpsMaintain : I → S →
      Prop), (∀ (i : I) (s : S), (performsDuty i s) → (protectedAsCitizen i s) ∧
      (awareOfMembership i s)) → (∀ (i : I) (s : S), (performsDuty i s) → (helpsMaintain i s)) → ∀
      (s : S), (∃ (i : I), (performsDuty i s)) → (∃ (i : I), (protectedAsCitizen i s) ∧
      (awareOfMembership i s) ∧ (helpsMaintain i s)) := by
  intro I S performsDuty protectedAsCitizen awareOfMembership helpsMaintain citizen state s work
  obtain ⟨i,h⟩ := work
  obtain ⟨protection,k⟩ := citizen i s h
  exact ⟨i,protection,k,state i s h⟩

/-- §§262–265, first printing, pp. 254–255. The reference is to institutions in the spheres of
family and civil society in §§262–264. Hegel mentions both the individual's essential self-
consciousness in these institutions and activity for a common end in the corporation. -/
theorem institutionsAndPoliticalConfidence :
    ∀ (S B : Type) (institutionsOf realizeParticularFreedom basisOfTrust pillarsOfPublicFreedom :
      B → S → Prop), (∀ (b : B) (s : S), (institutionsOf b s) → (realizeParticularFreedom b s)) →
      (∀ (b : B) (s : S), (institutionsOf b s) → (realizeParticularFreedom b s) → (basisOfTrust b
      s) ∧ (pillarsOfPublicFreedom b s)) → ∀ (s : S), (∃ (b : B), (institutionsOf b s)) → (∃ (b :
      B), (realizeParticularFreedom b s) ∧ (basisOfTrust b s) ∧ (pillarsOfPublicFreedom b s)) := by
  intro S B institutionsOf realizeParticularFreedom basisOfTrust pillarsOfPublicFreedom actual ground s arrangements
  obtain ⟨b,h⟩ := arrangements
  have f := actual b s h
  exact ⟨b,f,ground b s h f⟩

/-- §§267–269 and §268 remark, first printing, pp. 255–257. The confidence concerns one's own
substantial and particular interest being preserved in the end of the state. In the remark
Hegel derives willingness for exceptional effort from habitual consciousness in ordinary life.
What follows is a disposition to act. -/
theorem patriotismInOrdinaryLife :
    ∀ (I S : Type) (politicalDisposition groundedInInstitutions habitualTrust
      readinessForExceptionalEffort : I → S → Prop), (∀ (i : I) (s : S), (politicalDisposition i
      s) → (groundedInInstitutions i s) ∧ (habitualTrust i s)) → (∀ (i : I) (s : S),
      (habitualTrust i s) → (readinessForExceptionalEffort i s)) → ∀ (i : I) (s : S),
      (politicalDisposition i s) → (groundedInInstitutions i s) ∧ (readinessForExceptionalEffort i
      s) := by
  intro I S politicalDisposition groundedInInstitutions habitualTrust readinessForExceptionalEffort practice ready i s h
  obtain ⟨g,t⟩ := practice i s h
  exact ⟨g,ready i s t⟩

end PhilosophyLean.RightDevelopment.StateIdea

namespace PhilosophyLean.RightDevelopment.PublicFaith

/-- §§269–270, first printing, pp. 257–258. Section 269 names the different powers and their
activities. Section 270 returns to the end of the state and to the spirit that knows and wills
itself. The last qualification concerns the determinate relations to which the act pertains. -/
theorem theStatesKnowledgeOfCircumstances :
    ∀ (S A C : Type) (actionOf byKnownEndsAndLaws : A → S → Prop) (concerns : A → C → Prop)
      (knowsCircumstances : S → C → Prop), (∀ (a : A) (s : S), (actionOf a s) →
      (byKnownEndsAndLaws a s)) → (∀ (a : A) (s : S) (c : C), (actionOf a s) → (concerns a c) →
      (knowsCircumstances s c)) → ∀ (a : A) (s : S), (actionOf a s) → (byKnownEndsAndLaws a s) ∧
      (∀ (c : C), (concerns a c) → (knowsCircumstances s c)) := by
  intro S A C actionOf byKnownEndsAndLaws concerns knowsCircumstances principles circumstances a s h
  exact ⟨principles a s h,fun c => circumstances a s c h⟩

/-- §270 remark, first printing, pp. 259–261. The formula stays within the relation to God as
unrestricted ground described in this passage. Hegel goes on to describe what it means to call
religion a foundation and to discuss the determinate existence of the state and its
organization. -/
theorem lawsAndDutiesInReligiousConsciousness :
    ∀ (X : Type) (law duty relatedToAbsolute highestConfirmation highestBindingForce : X → Prop),
      (∀ (x : X), ((law x) ∨ (duty x)) → (relatedToAbsolute x)) → (∀ (x : X), ((law x) ∨ (duty x))
      → (relatedToAbsolute x) → (highestConfirmation x) ∧ (highestBindingForce x)) → ∀ (x : X),
      ((law x) ∨ (duty x)) → (highestConfirmation x) ∧ (highestBindingForce x) := by
  intro X law duty relatedToAbsolute highestConfirmation highestBindingForce refers religious x h
  exact religious x h (refers x h)

/-- §270 remark and footnote, first printing, pp. 263–264. The note on Quakers and Anabaptists
mentions exemption from the oath in private dealings and substitution of another service for
defence. The latter case is modeled. What counts as a substitute is an express condition. -/
theorem substitutionForDirectService :
    ∀ (I D P : Type) (directDuty : D → Prop) (substitutesFor : P → D → Prop) (renders : I → P →
      Prop) (fulfilsIndirectly : I → D → Prop), (∀ (i : I) (p : P) (d : D), (directDuty d) →
      (substitutesFor p d) → (renders i p) → (fulfilsIndirectly i d)) → ∀ (i : I) (d : D),
      (directDuty d) → (∃ (p : P), (substitutesFor p d) ∧ (renders i p)) → (fulfilsIndirectly i d) := by
  intro I D P directDuty substitutesFor renders fulfilsIndirectly accepted i d h performed
  obtain ⟨p,k,r⟩ := performed
  exact accepted i p d h k r

/-- §§209, 270 footnote, first printing, pp. 207, 264–265. Hegel invokes §209 on being human
first of all. He presents accord in thought and disposition as something also asked of every
other citizen. Both links are his expectation here. The proof states what follows given these
links, without using accord as a qualification for rights. -/
theorem civilRightsAndTheSenseOfBeingALegalPerson :
    ∀ (I : Type) (civilRightsGranted feelsRecognizedAsLegalPerson accordInDisposition : I → Prop),
      (∀ (i : I), (civilRightsGranted i) → (feelsRecognizedAsLegalPerson i)) → (∀ (i : I),
      (feelsRecognizedAsLegalPerson i) → (accordInDisposition i)) → ∀ (i : I), (civilRightsGranted
      i) → (feelsRecognizedAsLegalPerson i) ∧ (accordInDisposition i) := by
  intro I civilRightsGranted feelsRecognizedAsLegalPerson accordInDisposition recognition accord i rights
  have h := recognition i rights
  exact ⟨h,accord i h⟩

/-- §270 remark, first printing, pp. 263–265. In the first printing the sentence crosses the
long footnote on pp. 263–265. The predicates for law and worldly relations refer to this
outward existence. The restriction on entering into inner representation occurs earlier on p.
263. -/
theorem theCommunitysPropertyAndItsOutwardActs :
    ∀ (C : Type) (holdsProperty conductsWorship hasMinisters worldlyRelations underStateLaw : C →
      Prop), (∀ (c : C), (holdsProperty c) → (conductsWorship c) → (hasMinisters c) →
      (worldlyRelations c)) → (∀ (c : C), (worldlyRelations c) → (underStateLaw c)) → ∀ (c : C),
      (holdsProperty c) → (conductsWorship c) → (hasMinisters c) → (worldlyRelations c) ∧
      (underStateLaw c) := by
  intro C holdsProperty conductsWorship hasMinisters worldlyRelations underStateLaw enters law c owns worship staff
  have e := enters c owns worship staff
  exact ⟨e,law c e⟩

/-- §270 remark, first printing, pp. 265–266, 268–269. Hegel expressly mentions churches with
worship alone or with teaching in a secondary position. The passage on entry into the sphere
of the state has conditions both on the act of teaching and on what the teaching concerns. -/
theorem teachingAsAnExpression :
    ∀ (T : Type) (churchTeaching expression concernsEthicalPrinciples entersSphereOfState : T →
      Prop), (∀ (t : T), (churchTeaching t) → (expression t)) → (∀ (t : T), (churchTeaching t) →
      (expression t) → (concernsEthicalPrinciples t) → (entersSphereOfState t)) → ∀ (t : T),
      (churchTeaching t) → (concernsEthicalPrinciples t) → (expression t) ∧ (entersSphereOfState
      t) := by
  intro T churchTeaching expression concernsEthicalPrinciples entersSphereOfState teaches enters t h p
  have e := teaches t h
  exact ⟨e,enters t h e p⟩

/-- §270 remark, first printing, p. 263. The phrase zu irgendeiner qualifies the community.
Actual affiliation in the conclusion is conditional on the requirement's being met. The next
passage considers what an organized and strong state can tolerate. -/
theorem belongingToACommunityAndInnerBelief :
    ∀ (I C : Type) (memberOfState fulfilsAffiliation : I → Prop) (belongsTo
      stateMayDetermineInnerContent : I → C → Prop), (∀ (i : I), (memberOfState i) →
      (fulfilsAffiliation i) → (∃ (c : C), (belongsTo i c))) → (∀ (i : I) (c : C), (memberOfState
      i) → (belongsTo i c) → ¬stateMayDetermineInnerContent i c) → ∀ (i : I), (memberOfState i) →
      (fulfilsAffiliation i) → (∃ (c : C), (belongsTo i c) ∧ ¬stateMayDetermineInnerContent i c) := by
  intro I C memberOfState fulfilsAffiliation belongsTo stateMayDetermineInnerContent requirement limit i h met
  obtain ⟨c,k⟩ := requirement i h met
  exact ⟨c,k,limit i c h k⟩

/-- §270 remark, first printing, pp. 272–273. These are the necessity claims near the end of
the remark. The second premise takes the direction of nur ... insofern. Hegel says the state
gains and gives existence to universality of thought over the particular churches. -/
theorem theDivisionWithinTheEcclesiasticalSphere :
    ∀ (S : Type) (stateAsSelfKnowingEthicalActuality distinctFromFormOfBelief
      ecclesiasticalDivision : S → Prop), (∀ (s : S), (stateAsSelfKnowingEthicalActuality s) →
      (distinctFromFormOfBelief s)) → (∀ (s : S), (distinctFromFormOfBelief s) →
      (ecclesiasticalDivision s)) → ∀ (s : S), (stateAsSelfKnowingEthicalActuality s) →
      (ecclesiasticalDivision s) := by
  intro S stateAsSelfKnowingEthicalActuality distinctFromFormOfBelief ecclesiasticalDivision form onlyWhen s h
  exact onlyWhen s (form s h)

end PhilosophyLean.RightDevelopment.PublicFaith

namespace PhilosophyLean.RightDevelopment.Constitution

variable {A X : Type}

/-- §§271–272, 275, first printing, pp. 273–274, 282. Section 272 calls each power in this
respect itself the totality. Section 275 refers back to it in finding the universality of laws
and deliberation in the princely power alongside final decision. -/
theorem theOtherMomentsWithinAPower :
    ∀ (P M : Type) (power : P → Prop) (constitutionalMoment : M → Prop) (properTo operativeWithin
      : M → P → Prop), (∀ (p : P) (m : M), (power p) → (constitutionalMoment m) → ¬properTo m p →
      (operativeWithin m p)) → ∀ (p : P), (power p) → (∃ (m : M), (constitutionalMoment m) ∧
      ¬properTo m p) → (∃ (m : M), (constitutionalMoment m) ∧ ¬properTo m p ∧ (operativeWithin m
      p)) := by
  intro P M power constitutionalMoment properTo operativeWithin whole p h other
  obtain ⟨m,k,d⟩ := other
  exact ⟨m,k,d,whole p m h k d⟩

/-- §286 and remark, first printing, pp. 295–297. Section 286 applies this to the objective
guarantee of princely power. The remark contrasts the preservation of a part on its own with
the activity of a member in its own sphere that sustains the other members as well. -/
theorem preservationByFulfillingOnesOwnFunction :
    ∀ (O : Type) (member fulfilsSphere : O → Prop) (preserves : O → O → Prop), (∀ (x y : O),
      (member x) → (member y) → x ≠ y → (fulfilsSphere x) → (preserves x y)) → ∀ (x y : O),
      (member x) → (member y) → x ≠ y → (fulfilsSphere x) → (fulfilsSphere y) → (preserves x y) ∧
      (preserves y x) := by
  intro O member fulfilsSphere preserves organism x y a b d f g
  exact ⟨organism x y a b d f,organism y x b a (Ne.symm d) g⟩

/-- §§198, 289–290, first printing, pp. 199, 299–300. Hegel refers to the division of labour
in §198. In §290 he sets out a task for organizing public offices. The predicates for the two
levels of overview state the arrangement required by that task. -/
theorem divisionOfAdministrativeWork :
    ∀ (B A : Type) (branch : B → Prop) (handles : A → B → Prop) (inLocalOverview inHighestOverview
      : A → B → Prop), (∀ (b : B), (branch b) → (∃ (a : A), (handles a b))) → (∀ (a : A) (b : B),
      (handles a b) → (inLocalOverview a b) ∧ (inHighestOverview a b)) → ∀ (b : B), (branch b) →
      (∃ (a : A), (handles a b) ∧ (inLocalOverview a b) ∧ (inHighestOverview a b)) := by
  intro B A branch handles inLocalOverview inHighestOverview offices coordination b h
  obtain ⟨a,k⟩ := offices b h
  exact ⟨a,k,coordination a b k⟩

/-- §272 remark, first printing, pp. 275–276. Hegel distinguishes the essential
differentiation of powers from the interpretation of their independence that he criticizes.
The first premise reports his account of the consequences, with the executive and legislative
powers as his example. -/
theorem absoluteIndependenceOfThePowers :
    ∀ (S : Type) (powersAbsolutelyIndependent stateDestroyed stateContinues
      struggleForSubordination : S → Prop), (∀ (s : S), (powersAbsolutelyIndependent s) →
      ((stateDestroyed s) ∨ (struggleForSubordination s))) → (∀ (s : S), (stateContinues s) →
      ¬stateDestroyed s) → ∀ (s : S), (powersAbsolutelyIndependent s) → (stateContinues s) →
      (struggleForSubordination s) := by
  intro S powersAbsolutelyIndependent stateDestroyed stateContinues struggleForSubordination alternatives remains s split enduring
  exact (alternatives s split).elim (fun h => False.elim (remains s enduring h)) (fun h => h)

/-- §273 remark and §274, first printing, pp. 280–281. The remark explicitly takes up the
question of who is to make the constitution. This inference is his treatment of the branch in
which a constitution is already presupposed. Section 274 relates its actuality to the self-
consciousness of the people. -/
theorem constitutionalChangeInAnExistingState :
    ∀ (P A : Type) (hasConstitution : P → Prop) (makingConstitution altersExisting
      mustFollowConstitution : A → P → Prop), (∀ (p : P) (a : A), (hasConstitution p) →
      (makingConstitution a p) → (altersExisting a p)) → (∀ (p : P) (a : A), (hasConstitution p) →
      (altersExisting a p) → (mustFollowConstitution a p)) → ∀ (p : P) (a : A), (hasConstitution
      p) → (makingConstitution a p) → (altersExisting a p) ∧ (mustFollowConstitution a p) := by
  intro P A hasConstitution makingConstitution altersExisting mustFollowConstitution means manner p a existsAlready making
  have h := means p a existsAlready making
  exact ⟨h,manner p a existsAlready h⟩

/-- §§276–278, first printing, pp. 282–283. Hegel assigns the business to the state as an
essential moment of it. He then distinguishes the individual's objective qualities from
immediate personality. The exclusion of private ownership is stated in the second premise, as
it is in the final sentence of §277. -/
theorem publicBusinessAndTheOfficeHolder :
    ∀ (I O : Type) (publicBusiness : O → Prop) (conducts linkedByObjectiveQualities privatelyOwns
      : I → O → Prop), (∀ (i : I) (o : O), (publicBusiness o) → (conducts i o) →
      (linkedByObjectiveQualities i o)) → (∀ (o : O), (publicBusiness o) → ∀ (i : I),
      ¬privatelyOwns i o) → ∀ (o : O), (publicBusiness o) → (∃ (i : I), (conducts i o)) → (∃ (i :
      I), (conducts i o) ∧ (linkedByObjectiveQualities i o) ∧ ¬privatelyOwns i o) := by
  intro I O publicBusiness conducts linkedByObjectiveQualities privatelyOwns qualities state o h holder
  obtain ⟨i,k⟩ := holder
  exact ⟨i,k,qualities i o h k,state o h i⟩

/-- §278. The dependence of an office on the whole is at stake even
    when its concrete exercise has been assigned to an individual.
    The two exclusions in this description concern the standing of
    the office, not an official's discretion on a particular occasion. -/
def InternalSovereignty (office : A → Prop)
    (independent privateWill : A → Prop) :=
  ∀ i, office i → ¬ independent i ∧ ¬ privateWill i

theorem public_functions (office independent privateWill : A → Prop) :
    InternalSovereignty office independent privateWill ↔
    (∀ i, office i → ¬ independent i) ∧ (∀ i, office i → ¬ privateWill i) := by
  constructor
  · intro h
    constructor
    · exact fun i u => (h i u).1
    · exact fun i u => (h i u).2
  · rintro ⟨h,k⟩ i u
    constructor
    · exact h i u
    · exact k i u

/-- §279. The subjectivity of the final decision and its separate,
    personal embodiment are two steps. The latter is a premise Hegel
    uses in identifying the individual monarch. -/
theorem decisive_subject (decisive personal : X → Prop)
    (embodies : A → X → Prop)
    (decision : ∃ m, decisive m)
    (subjectivity : ∀ m, decisive m → personal m)
    (individual : ∀ m, personal m → ∃ a, embodies a m) :
    ∃ a m, decisive m ∧ personal m ∧ embodies a m := by
  obtain ⟨m,h⟩ := decision
  have s := subjectivity m h
  obtain ⟨a,k⟩ := individual m s
  exact ⟨a,m,h,s,k⟩

/-- §280. Hegel describes this transition as speculative.
    The last step records his specification of natural immediacy
    as determination by birth. -/
theorem birth (monarch immediate natural byBirth : A → Prop)
    (simple : ∀ a, monarch a → immediate a)
    (nature : ∀ a, immediate a → natural a)
    (designation : ∀ a, natural a → byBirth a) :
    ∀ a, monarch a → byBirth a := by
  intro a h
  have i := simple a h
  have n := nature a i
  have b := designation a n
  exact b

/-- §281. A vacancy, a fixed succession, and the resulting exclusion
    of factional competition for the throne. The implication in the
    second premise is Hegel's claim about this consequence. -/
theorem vacancy (vacant fixed rivalry : X → Prop)
    (succession : ∀ x, vacant x → fixed x)
    (effect : ∀ x, vacant x → fixed x → ¬ rivalry x) :
    ¬ ∃ x, vacant x ∧ rivalry x := by
  rintro ⟨x,v,r⟩
  exact effect x v (succession x v) r

/-- §281 remark. For an argument invoking public welfare, Hegel
    distinguishes the end invoked from the middle terms by which
    a particular conclusion is reached. The alternative middle
    terms and their results are given, not generated by the proof. -/
def Consequence (admissible : X → Prop)
    (yields : X → A → Prop) (a : A) :=
  ∃ m, admissible m ∧ yields m a

theorem different_consequences (admissible : X → Prop)
    (yields : X → A → Prop)
    (heredity : A)
    (caseFor : Consequence admissible yields heredity)
    (other : ∃ m a, admissible m ∧ yields m a ∧ a ≠ heredity) :
    Consequence admissible yields heredity ∧
    ¬ ∀ a, Consequence admissible yields a → a = heredity := by
  obtain ⟨m,a,h,k,d⟩ := other
  refine ⟨caseFor,?_⟩
  intro unique
  exact d (unique a ⟨m,h,k⟩)

/-- §282. Trace the attribution of the power of pardon.
    The premise about undoing names the power of spirit as
    exercised through forgiving and forgetting. -/
theorem right_of_pardon (sovereign undo pardon : A → Prop)
    (manifest : ∀ a, sovereign a → undo a)
    (exercise : ∀ a, undo a → pardon a)
    (prerogative : ∀ a, undo a → sovereign a) :
    (∀ a, sovereign a → pardon a) ∧
    (∀ a, ¬ sovereign a → ¬ undo a) := by
  constructor
  · intro a h
    exact exercise a (manifest a h)
  · intro a h u
    exact h (prerogative a u)

/-- §§283–284. Advisers lay before the monarch the matter for
    decision together with its objective grounds. Here the relation
    'submitted' records a particular officer and a particular case.
    The responsibility in question attaches to the objective part. -/
theorem advice (submitted objective accountable : A → X → Prop)
    (brief : ∀ a x, submitted a x → objective a x)
    (answer : ∀ a x, objective a x → accountable a x) :
    ∀ x, (∃ a, submitted a x) →
      ∃ a, submitted a x ∧ objective a x ∧ accountable a x := by
  intro x reports
  obtain ⟨a,h⟩ := reports
  have o := brief a x h
  exact ⟨a,h,o,answer a x o⟩

/-- §284. Hegel restricts this accountability to the advisory
    bodies and persons. The role of making the final decision as
    such is outside the advisory role. The formula is about those
    capacities, even where the same person does other things.
    It records the constitutional argument as Hegel gives it. -/
theorem final_capacity (advisory accountable : A → Prop)
    (finalRole : A)
    (limit : ∀ a, accountable a → advisory a)
    (distinct : ¬ advisory finalRole) :
    ¬ accountable finalRole ∧
    ∀ a, accountable a → a ≠ finalRole := by
  have exempt : ¬ accountable finalRole := by
    intro h
    exact distinct (limit finalRole h)
  refine ⟨exempt,?_⟩
  intro a h equal
  exact exempt (equal ▸ h)

end PhilosophyLean.RightDevelopment.Constitution

namespace PhilosophyLean.Spirit.Passage

/-- IV B, ¶¶222–223, GW 9, 128–129. Paragraph 222 calls giving thanks the individual's own
doing. The two occurrences of agency belong to the deed and to the act of thanking for it. The
movement thus returns to individuality even in the acknowledgment meant to set it aside. -/
theorem givingThanksIsAnAct :
    ∀ (A E : Type) (thanksFor : A → A → E → E → Prop) (performed credited feelsOwnActivity : A → E
      → Prop) (a u : A), (∀ (e t : E), (thanksFor a u e t) → (credited u e) ∧ (performed a t)) →
      (∀ (e : E), (performed a e) → (feelsOwnActivity a e)) → (∃ (e t : E), (performed a e) ∧
      (thanksFor a u e t)) → (∃ (e t : E), (performed a e) ∧ (credited u e) ∧ (thanksFor a u e t)
      ∧ (performed a t) ∧ (feelsOwnActivity a t)) := by
  intro A E thanksFor performed credited feelsOwnActivity a u meaning feels offered
  obtain ⟨e,t,done,gives⟩ := offered
  obtain ⟨credit,act⟩ := meaning e t gives
  exact ⟨e,t,done,credit,gives,act,feels t act⟩

/-- IV B, ¶¶227–229, GW 9, 129–130. Hegel speaks of relinquishing the freedom of decision and
with it the guilt of the action. The inference records the standpoint of this consciousness.
The objective side of action is discussed separately. -/
theorem decisionAndResponsibility :
    ∀ (A E : Type) (follows entrusts shiftsGuilt : A → A → E → Prop) (decidesForItself : A → E →
      Prop) (i : A), (∀ (m : A) (e : E), (follows i m e) → (entrusts i m e)) → (∀ (m : A) (e : E),
      (entrusts i m e) → ¬decidesForItself i e ∧ (shiftsGuilt i m e)) → (∀ (e : E), (∃ (m : A),
      (follows i m e)) → ¬decidesForItself i e ∧ (∃ (m : A), (follows i m e) ∧ (shiftsGuilt i m
      e))) := by
  intro A E follows entrusts shiftsGuilt decidesForItself i obeys decision e counsel
  obtain ⟨m,acts⟩ := counsel
  obtain ⟨notOwn,responsible⟩ := decision m e (obeys m e acts)
  exact ⟨notOwn,m,acts,responsible⟩

/-- IV B–V, ¶¶230–231, GW 9, 131–132. In paragraph 230 the positive significance of
relinquishing the individual will is explicit at the level of the concept. For this
consciousness it is the will of the other extreme conveyed as counsel. Universal here concerns
the will posited in the act of renunciation. -/
theorem universalWillAsCounsel :
    ∀ (E M : Type) (sacrifices givesUpWill universalInItself takenAsAnothers seesAsOwn : E → Prop)
      (advises : M → E → Prop), (∀ (e : E), (sacrifices e) → (givesUpWill e)) → (∀ (e : E),
      (givesUpWill e) → (universalInItself e) ∧ (takenAsAnothers e)) → (∀ (e : E),
      (takenAsAnothers e) → ¬seesAsOwn e ∧ (∃ (m : M), (advises m e))) → (∀ (e : E), (sacrifices
      e) → (universalInItself e) ∧ ¬seesAsOwn e ∧ (∃ (m : M), (advises m e))) := by
  intro E M sacrifices givesUpWill universalInItself takenAsAnothers seesAsOwn advises sacrifice meaning mediation e act
  obtain ⟨positive,other⟩ := meaning e (sacrifice e act)
  exact ⟨positive,mediation e other⟩

/-- V A a, ¶¶251–252, GW 9, 143–144. After the example of electricity Hegel turns to acid and
base. The point of the neutral product is that their relation belongs to their very being.
Separation cannot give them the standing of a tooth or claw that one can point out on its own. -/
theorem acidAndBaseInTheProcess :
    ∀ (M P : Type) (opposed : M → M → Prop) (enters : M → P → Prop) (neutralProduct : P → Prop)
      (remainsSeparate : M → P → Prop) (acid base : M), (opposed acid base) → (∀ (a b : M),
      (opposed a b) → (∃ (p : P), (enters a p) ∧ (enters b p) ∧ (neutralProduct p))) → (∀ (x : M)
      (p : P), (enters x p) → (neutralProduct p) → ¬remainsSeparate x p) → (∃ (p : P), (enters
      acid p) ∧ (enters base p) ∧ (neutralProduct p) ∧ ¬remainsSeparate acid p ∧ ¬remainsSeparate
      base p) := by
  intro M P opposed enters neutralProduct remainsSeparate acid base pair common change
  obtain ⟨p,a,b,product⟩ := common acid base pair
  exact ⟨p,a,b,product,change acid p a product,change base p b product⟩

/-- V A a, ¶¶267–271, GW 9, 151–153. Paragraph 270 argues for the inseparability of reflection
and reaction. Paragraph 271 compares the enlargement of a hole with the increase in what has
been removed. Treating both magnitudes as the magnitude of one and the same reality is the
additional premise for Hegel's quantitative conclusion. -/
theorem reflectionAndReaction :
    ∀ (E M : Type) (sensitive irritable reflects reacts organic : E → Prop) (sensitivity
      irritability magnitude : E → M) (grows : M → M → Prop), (∀ (e : E), (sensitive e) →
      (reflects e) ∧ (reacts e)) → (∀ (e : E), (irritable e) → (reacts e) ∧ (reflects e)) → (∀ (e
      : E), (reflects e) → (reacts e) → (organic e)) → (∀ (e : E), (organic e) → (sensitivity e) =
      (magnitude e)) → (∀ (e : E), (organic e) → (irritability e) = (magnitude e)) → (∀ (e : E),
      (sensitive e) ∨ (irritable e) → (organic e) ∧ (sensitivity e) = (irritability e)) ∧ (∀ (e f
      : E), (organic e) → (organic f) → ((grows ((sensitivity e)) ((sensitivity f))) ↔ (grows
      ((irritability e)) ((irritability f))))) := by
  intro E M sensitive irritable reflects reacts organic sensitivity irritability magnitude grows first second unity measureS measureI
  have same : ∀ e, organic e → sensitivity e = irritability e :=
    fun e h => (measureS e h).trans (measureI e h).symm
  constructor
  · intro e h
    have both : reflects e ∧ reacts e := h.elim (first e) (fun i => (second e i).symm)
    have active := unity e both.1 both.2
    exact ⟨active,same e active⟩
  · intro e f left right
    rw [same e left,same f right]

/-- V A c, ¶335, GW 9, 185–186. The murderer in Hegel's example also has other traits and
other elevations and depressions. In paragraph 335 the arbitrary choice runs both from the
disposition to the sites and back from a site to the traits. Eligibility records only this
choice under the stated rule. -/
theorem freedomOfPairingSitesAndTraits :
    ∀ (A S T : Type) (hasSite : A → S → Prop) (hasTrait : A → T → Prop) (eligible : T → S → Prop)
      (a : A) (s r : S) (murderous other : T), s ≠ r → murderous ≠ other → (hasSite a s) →
      (hasSite a r) → (hasTrait a murderous) → (hasTrait a other) → (∀ (t : T) (p : S), (hasTrait
      a t) → (hasSite a p) → (eligible t p)) → ¬(∀ (p : S), (eligible murderous p) → p = s) ∧ ¬(∀
      (t : T), (eligible t s) → t = murderous) := by
  intro A S T hasSite hasTrait eligible a s r murderous other sites traits first second urge another pair
  exact ⟨fun unique => sites (unique r (pair murderous r urge second)).symm,
    fun unique => traits (unique other (pair other s another first)).symm⟩

/-- V A c, ¶¶337–338, GW 9, 186–187. Hegel recalls that actual occurrences provided the
observer with the ground for the law. In the conflicting observation a mere possibility now
counts for as much. The proof keeps the proposed mark fixed and distinguishes what the
observer reports from the explanation supplied after the fact. -/
theorem unfulfilledDispositionAndTheLaw :
    ∀ (A M : Type) (marked : A → M → Prop) (actual disposition undeveloped : A → Prop) (m : M), (∃
      (a : A), (marked a m) ∧ (actual a)) → (∃ (a : A), (marked a m) ∧ ¬actual a) → (∀ (a : A),
      (marked a m) → ¬actual a → (disposition a) ∧ (undeveloped a)) → (∃ (a b : A), a ≠ b ∧
      (marked a m) ∧ (marked b m) ∧ (actual a) ∧ (disposition b) ∧ (undeveloped b) ∧ ¬actual b) ∧
      ¬(∀ (a : A), (marked a m) → (actual a)) := by
  intro A M marked actual disposition undeveloped m original conflicting excuse
  obtain ⟨a,first,trait⟩ := original
  obtain ⟨b,second,absent⟩ := conflicting
  obtain ⟨possible,latent⟩ := excuse b second absent
  have different : a ≠ b := fun eq => absent (eq ▸ trait)
  exact ⟨⟨a,b,different,first,second,trait,possible,latent,absent⟩,fun law => absent (law b second)⟩

/-- V B a, ¶¶362–363, GW 9, 199–200. Hegel specifies the end as the realization of this
individual self in an other. What actually becomes an object for the self is the unity of both
independent self-consciousnesses. This is the sense in which attaining the end sublates it. -/
theorem theEndAttainedInEnjoyment :
    ∀ (A E : Type) (enjoysWith united : A → A → E → Prop) (realized appearsAlone universal : A → E
      → Prop), (∀ (a b : A) (e : E), (enjoysWith a b e) → (realized a e) ∧ (united a b e)) → (∀ (a
      b : A) (e : E), (united a b e) → ¬appearsAlone a e ∧ (universal a e)) → (∀ (a b : A) (e :
      E), (enjoysWith a b e) → (realized a e) ∧ ¬appearsAlone a e ∧ (universal a e)) := by
  intro A E enjoysWith united realized appearsAlone universal pleasure content a b e h
  obtain ⟨achieved,both⟩ := pleasure a b e h
  exact ⟨achieved,content a b e both⟩

/-- V C a, ¶¶413–414, GW 9, 224–225. For the consciousness Hegel calls honest, the
disappearance of the work itself can count as its doing. The individual provoked others to
bring it about. Hegel compares the satisfaction with a naughty child's pleasure at being the
cause of the slap received. -/
theorem satisfactionInTheVanishingWork :
    ∀ (A W : Type) (produces provokesOthers countsAsOwn satisfied : A → W → Prop) (destroyed : W →
      Prop) (a : A), (∃ (w : W), (produces a w) ∧ (destroyed w) ∧ (provokesOthers a w)) → (∀ (w :
      W), (destroyed w) → (provokesOthers a w) → (countsAsOwn a w)) → (∀ (w : W), (countsAsOwn a
      w) → (satisfied a w)) → (∃ (w : W), (produces a w) ∧ (destroyed w) ∧ (countsAsOwn a w) ∧
      (satisfied a w)) := by
  intro A W produces provokesOthers countsAsOwn satisfied destroyed a loss prompted pleasure
  obtain ⟨w,made,gone,caused⟩ := loss
  have own := prompted w gone caused
  exact ⟨w,made,gone,own,pleasure w own⟩

/-- V C c, ¶430, GW 9, 233. Hegel considers the community of goods as a way to make provision
general and lasting. What is at issue is the share each needs. The incompatibility is
conditional on needs requiring different shares. Equality here concerns shares under the
proposed principle of division. -/
theorem divisionInTheCommunityOfGoods :
    ∀ (A S : Type) (fits : A → S → Prop) (share : A → S) (a b : A), (∀ (s : S), (fits a s) → ¬fits
      b s) → ((∀ (x : A), (fits x ((share x)))) → (share a) ≠ (share b)) ∧ ((share a) = (share b)
      → ¬(∀ (x : A), (fits x ((share x))))) := by
  intro A S fits share a b differ
  have unequal : (∀ x, fits x (share x)) → share a ≠ share b := by
    intro exactNeed same
    have h := exactNeed b
    rw [← same] at h
    exact differ (share a) (exactNeed a) h
  exact ⟨unequal,fun same all => unequal all same⟩

/-- V C c, ¶431, GW 9, 233–234. Hegel says that equality with all is contained in my being
recognized and calls it the opposite of exclusion. The last conditional isolates the step from
equal standing in recognition to the exclusion of another from this particular thing. -/
theorem recognitionAndExclusionInProperty :
    ∀ (A O : Type) (owns excluded : A → O → Prop) (acknowledges : A → A → O → Prop) (equalStanding
      : A → A → Prop) (a b : A) (o : O), a ≠ b → (owns a o) → (∀ (x : A), x ≠ a → (owns a o) →
      (acknowledges x a o) ∧ (excluded x o)) → (∀ (x : A), (acknowledges x a o) → (equalStanding a
      x)) → ((equalStanding a b) ∧ (excluded b o)) ∧ ((∀ (x : A), (equalStanding a x) → ¬excluded
      x o) → False) := by
  intro A O owns excluded acknowledges equalStanding a b o distinct title property parity
  obtain ⟨recognition,out⟩ := property b (Ne.symm distinct) title
  have equal := parity b recognition
  exact ⟨⟨equal,out⟩,fun opposite => opposite b equal out⟩

/-- V C c, ¶437, GW 9, 236–237. Hegel calls a change of view free of contradiction and
compares it with the shift involved in making a gift. The other's title is already the basis
of the relation of deposit. The two claims apply to the custodian's changed view and to the
deposit respectively. -/
theorem changeOfViewAboutADeposit :
    ∀ (D : Type) (deposit belongsToOther treatsAsOthers keeps consistentWithView respectsTitle : D
      → Prop), (∀ (x : D), (deposit x) → (belongsToOther x)) → (∀ (x : D), (keeps x) →
      ¬treatsAsOthers x → (consistentWithView x)) → (∀ (x : D), (belongsToOther x) → (keeps x) →
      ¬respectsTitle x) → (∃ (x : D), (deposit x) ∧ (keeps x) ∧ ¬treatsAsOthers x) → (∃ (x : D),
      (belongsToOther x) ∧ (consistentWithView x) ∧ ¬respectsTitle x) ∧ ¬(∀ (x : D),
      (consistentWithView x) → (respectsTitle x)) := by
  intro D deposit belongsToOther treatsAsOthers keeps consistentWithView respectsTitle basis coherent violation instanceOf
  obtain ⟨x,held,retained,revised⟩ := instanceOf
  have owner := basis x held
  have fits := coherent x retained revised
  have breach := violation x owner retained
  exact ⟨⟨x,owner,fits,breach⟩,fun all => breach (all x fits)⟩

/-- VI A a, ¶¶452–453, GW 9, 244–245. Hegel corrects his own wording in paragraph 452. The
family snatches its member from destruction, or more precisely takes the deed of destruction
upon itself, since the dissolution is necessary. The dead individual is thereby raised to
universal individuality. -/
theorem theFamilyTakesOverTheDeed :
    ∀ (A E : Type) (kin : A → A → Prop) (naturalEnd necessaryDissolution raised : A → E → Prop)
      (buries takesOver : A → A → E → Prop) (consciousAct : A → E → Prop) (r d : A) (e : E), (kin
      r d) → (naturalEnd d e) → (necessaryDissolution d e) → (buries r d e) → (∀ (x y : A) (t :
      E), (kin x y) → (buries x y t) → (necessaryDissolution y t) → (takesOver x y t)) → (∀ (x y :
      A) (t : E), (takesOver x y t) → (consciousAct x t)) → (∀ (x y : A) (t : E), (naturalEnd y t)
      → (takesOver x y t) → (consciousAct x t) → (raised y t)) → (naturalEnd d e) ∧ (takesOver r d
      e) ∧ (consciousAct r e) ∧ (raised d e) := by
  intro A E kin naturalEnd necessaryDissolution raised buries takesOver consciousAct r d e relation endOfLife necessity burial assumes action elevates
  have deed := assumes r d e relation burial necessity
  have aware := action r d e deed
  exact ⟨endOfLife,deed,aware,elevates r d e endOfLife deed aware⟩

/-- VI A b, ¶¶469–471, GW 9, 255–256. Hegel distinguishes a right that lay hidden from what
happens with Antigone. She already knows the opposing power and takes it to be force and
wrong. The accomplished deed reverses this estimate. Acknowledgment is of a power in her own
ethical essence. -/
theorem acknowledgingTheInjuredLaw :
    ∀ (A L D : Type) (knowsBefore regardsAsForce ownsAsLaw : A → L → Prop) (does acknowledgesGuilt
      : A → D → Prop) (injures revealsPower : D → L → Prop) (a : A) (l : L) (d : D), (knowsBefore
      a l) → (regardsAsForce a l) → (does a d) → (injures d l) → (∀ (x : D) (m : L), (injures x m)
      → (revealsPower x m)) → (∀ (b : A) (x : D) (m : L), (does b x) → (revealsPower x m) →
      (ownsAsLaw b m)) → (∀ (b : A) (x : D) (m : L), (does b x) → (injures x m) → (ownsAsLaw b m)
      → (acknowledgesGuilt b x)) → (knowsBefore a l) ∧ (regardsAsForce a l) ∧ (ownsAsLaw a l) ∧
      (acknowledgesGuilt a d) := by
  intro A L D knowsBefore regardsAsForce ownsAsLaw does acknowledgesGuilt injures revealsPower a l d knew estimate act hurt shows reverses guilt
  have owned := reverses a d l act (shows d l hurt)
  exact ⟨knew,estimate,owned,guilt a d l act hurt owned⟩

/-- VI A b, ¶473, GW 9, 256–257. Paragraph 473 characterizes the government as the simple self
of the spirit of the people and explicitly excludes a doubling of its individuality. Birth
order supplies a natural difference which has no force as a distinction of right for the
brothers. -/
theorem equalRightOfTheBrothers :
    ∀ (A : Type) (brothers earlier equalRight : A → A → Prop) (claims governs : A → Prop) (a b :
      A), (brothers a b) → (earlier a b) → (claims a) → (∀ (x y : A), (earlier x y) → x ≠ y) → (∀
      (x y : A), (brothers x y) → (earlier x y) → (equalRight x y)) → (∀ (x y : A), (equalRight x
      y) → (claims x) → (claims y)) → (∀ (x y : A), (governs x) → (governs y) → x = y) →
      (equalRight a b) ∧ (claims b) ∧ ¬(∀ (x : A), (claims x) → (governs x)) := by
  intro A brothers earlier equalRight claims governs a b kin order first distinct parity same unity
  have right := parity a b kin order
  have second := same a b right first
  exact ⟨right,second,fun all => distinct a b order (unity a b (all a first) (all b second))⟩

/-- VI A b, ¶¶473–474, GW 9, 257–258. The brothers have destroyed each other when the
government distinguishes the defender from the attacker. Paragraph 474 locates the root of the
public spirit's strength in what the public law has dishonoured. The punishment is taken from
this narrative. -/
theorem denialOfTheLastHonour :
    ∀ (C A : Type) (attacks : A → C → Prop) (deniesHonour violatesPiety : C → A → Prop)
      (restsOnPiety underminesItself : C → Prop) (city : C) (brother : A), (attacks brother city)
      → (restsOnPiety city) → (∀ (a : A), (attacks a city) → (deniesHonour city a)) → (∀ (a : A),
      (deniesHonour city a) → (violatesPiety city a)) → (∀ (a : A), (restsOnPiety city) →
      (violatesPiety city a) → (underminesItself city)) → (deniesHonour city brother) ∧
      (violatesPiety city brother) ∧ (underminesItself city) := by
  intro C A attacks deniesHonour violatesPiety restsOnPiety underminesItself city brother attack root punishment breach loss
  have refusal := punishment brother attack
  have wrong := breach brother refusal
  exact ⟨refusal,wrong,loss brother root wrong⟩

/-- VI B I a, ¶¶496–498, GW 9, 271–272. Individual action is subjected to obedience, while
wealth affords enjoyment. Assessed in terms of universal essence, state power organizes and
sustains common action, while enjoyment of wealth is transient and individual. Both modes of
judgment employ the principle given in paragraph 496. -/
theorem twoJudgmentsOfStateAndWealth :
    ∀ (P S : Type) (findsSelf findsOpposite good bad : S → P → Prop) (individual substantial : S)
      (state wealth : P), (findsOpposite individual state) → (findsSelf individual wealth) →
      (findsSelf substantial state) → (findsOpposite substantial wealth) → (∀ (s : S) (p : P),
      (findsSelf s p) → (good s p)) → (∀ (s : S) (p : P), (findsOpposite s p) → (bad s p)) → ((bad
      individual state) ∧ (good individual wealth)) ∧ ((good substantial state) ∧ (bad substantial
      wealth)) := by
  intro P S findsSelf findsOpposite good bad individual substantial state wealth obeys enjoys organized passing positive negative
  exact ⟨⟨negative individual state obeys,positive individual wealth enjoys⟩,
    ⟨positive substantial state organized,negative substantial wealth passing⟩⟩

/-- VI B I a, ¶¶499–501, GW 9, 272–273. In paragraph 499 the modes of judging are themselves
judged. Both measures are moments of actual consciousness. Hegel now distinguishes the shapes
according to how each relates to both powers and spells out their conduct in paragraphs 500
and 501. -/
theorem judgingTheRelationItself :
    ∀ (A P : Type) (findsSelf findsOpposite serves thanks hates despises : A → P → Prop) (noble
      base : A → Prop) (state wealth : P), (∀ (a : A), (noble a) → (findsSelf a state) ∧
      (findsSelf a wealth)) → (∀ (a : A), (base a) → (findsOpposite a state) ∧ (findsOpposite a
      wealth)) → (∀ (a : A), (findsSelf a state) → (serves a state)) → (∀ (a : A), (findsSelf a
      wealth) → (thanks a wealth)) → (∀ (a : A), (findsOpposite a state) → (hates a state)) → (∀
      (a : A), (findsOpposite a wealth) → (despises a wealth)) → (∀ (a : A), (noble a) → (serves a
      state) ∧ (thanks a wealth)) ∧ (∀ (a : A), (base a) → (hates a state) ∧ (despises a wealth)) := by
  intro A P findsSelf findsOpposite serves thanks hates despises noble base state wealth first second obey grateful enemy contempt
  constructor
  · intro a h
    obtain ⟨s,w⟩ := first a h
    exact ⟨obey a s,grateful a w⟩
  · intro a h
    obtain ⟨s,w⟩ := second a h
    exact ⟨enemy a s,contempt a w⟩

/-- VI B II a, ¶549, GW 9, 297–298. Hegel qualifies “only through” with “or rather, not
without.” The activity of the community is an essential moment of the spirit of the community.
The correction explicitly concerns whether this activity can be made the only ground of the
essence. -/
theorem activityOfTheCommunity :
    ∀ (E A : Type) (asSpirit : E → Prop) (produces acts soleGround : A → E → Prop) (alsoInItself :
      E → Prop) (community : A), (∀ (e : E), (asSpirit e) → (produces community e) ∧ (alsoInItself
      e)) → (∀ (e : E), (produces community e) → (acts community e)) → (∀ (e : E), (alsoInItself
      e) → ¬soleGround community e) → (∀ (e : E), (asSpirit e) → (acts community e) ∧ ¬soleGround
      community e) ∧ (∀ (e : E), ¬acts community e → ¬asSpirit e) := by
  intro E A asSpirit produces acts soleGround alsoInItself community spirit activity further
  have both := fun e h => And.intro (activity e (spirit e h).1) (further e (spirit e h).2)
  exact ⟨both,fun e absent h => absent (both e h).1⟩

/-- VI B II a, ¶¶569–571, GW 9, 308–310. In paragraph 570 enlightenment criticizes the
disproportion between a single fast and the intended liberation from enjoyment as such.
Paragraph 571 turns to enlightenment's emphasis on the inner intention. Hegel observes that
this leaves out the actual accomplishment. The proof applies both considerations to the stated
aim of showing oneself free. -/
theorem theScopeOfRenunciation :
    ∀ (A E : Type) (renounces merelyParticular : A → E → Prop) (aims remainsAttached showsFreedom
      intentionAlone carriedOut : A → Prop), (∀ (a : A) (e : E), (renounces a e) →
      (merelyParticular a e) → (remainsAttached a)) → (∀ (a : A), (showsFreedom a) →
      ¬remainsAttached a ∧ (carriedOut a)) → (∀ (a : A), (intentionAlone a) → ¬carriedOut a) → (∀
      (a : A) (e : E), (aims a) → (renounces a e) → (merelyParticular a e) → (aims a) ∧
      (remainsAttached a) ∧ ¬showsFreedom a) ∧ (∀ (a : A), (aims a) → (intentionAlone a) → (aims
      a) ∧ ¬carriedOut a ∧ ¬showsFreedom a) := by
  intro A E renounces merelyParticular aims remainsAttached showsFreedom intentionAlone carriedOut partialAct freedom inward
  constructor
  · intro a e goal abstains limited
    have still := partialAct a e abstains limited
    exact ⟨goal,still,fun h => (freedom a h).1 still⟩
  · intro a goal only
    have omitted := inward a only
    exact ⟨goal,omitted,fun h => omitted (freedom a h).2⟩

/-- VI B III, ¶591, GW 9, 320. In paragraph 591 the government appears as the victorious
faction through what it actually does. The will confronting it has yet to act. Hegel goes on
to describe the effect of suspicion. The premise about that effect is specific to this
relation under absolute freedom and does not follow from the particularity of a decision
alone. -/
theorem governmentAsTheVictoriousFaction :
    ∀ (G D A : Type) (governs faction : G → Prop) (orders excludes particularWill : G → D → Prop)
      (opposes intentionOnly outwardGround suspected treatedAsGuilty : G → A → Prop), (∀ (g : G),
      (governs g) → (∃ (d : D), (orders g d))) → (∀ (g : G) (d : D), (orders g d) → (excludes g d)
      ∧ (particularWill g d)) → (∀ (g : G) (d : D), (excludes g d) → (particularWill g d) →
      (faction g)) → (∀ (g : G) (a : A), (governs g) → (opposes g a) → (intentionOnly g a)) → (∀
      (g : G) (a : A), (intentionOnly g a) → ¬outwardGround g a) → (∀ (g : G) (a : A), (faction g)
      → (opposes g a) → ¬outwardGround g a → (suspected g a) → (treatedAsGuilty g a)) → (∀ (g :
      G), (governs g) → (faction g) ∧ (∃ (d : D), (orders g d) ∧ (excludes g d) ∧ (particularWill
      g d)) ∧ (∀ (a : A), (opposes g a) → (suspected g a) → ¬outwardGround g a ∧ (treatedAsGuilty
      g a))) := by
  intro G D A governs faction orders excludes particularWill opposes intentionOnly outwardGround suspected treatedAsGuilty decision effects division opposition intention suspicion g rules
  obtain ⟨d,act⟩ := decision g rules
  obtain ⟨excluded,particular⟩ := effects g d act
  have party := division g d excluded particular
  refine ⟨party,⟨d,act,excluded,particular⟩,?_⟩
  intro a opposed underSuspicion
  have absent := intention g a (opposition g a rules opposed)
  exact ⟨absent,suspicion g a party opposed absent underSuspicion⟩

/-- VI C a, ¶¶612–615, GW 9, 331–332. Paragraph 613 moves from the absence of moral perfection
to the absence of moral actuality by requiring conformity with unmixed duty. The first
proposition in paragraph 612 asserted an actual moral consciousness. Its restoration in
paragraph 615 is qualified by representation. -/
theorem actualityAndTheDemandForPerfection :
    ∀ (A : Type) (actual moral perfect harmonious : A → Prop), (∀ (a : A), (actual a) →
      ¬harmonious a) → (∀ (a : A), (perfect a) → (harmonious a)) → ¬(∃ (a : A), (actual a) ∧
      (perfect a)) ∧ ((∀ (a : A), (moral a) → (perfect a)) → ¬(∃ (a : A), (actual a) ∧ (moral a))) := by
  intro A actual moral perfect harmonious disharmony complete
  have first : ¬ ∃ a, actual a ∧ perfect a := by
    rintro ⟨a,real,p⟩
    exact disharmony a real (complete a p)
  refine ⟨first,?_⟩
  rintro strict ⟨a,real,m⟩
  exact first ⟨a,real,strict a m⟩

/-- VI C b, ¶¶618–621, GW 9, 333–335. Hegel begins with the unity achieved in a particular
deed. He then considers the highest good as a state in which nature already accords with the
moral law. The inference about the disappearance of action concerns that latter state. -/
theorem actionAndTheHighestGood :
    ∀ (D S : Type) (accomplished presentHarmony : D → Prop) (highestGood requiresChange
      moralAction : S → Prop), (∃ (d : D), (accomplished d)) → (∀ (d : D), (accomplished d) →
      (presentHarmony d)) → (∀ (s : S), (moralAction s) → (requiresChange s)) → (∀ (s : S),
      (highestGood s) → ¬requiresChange s) → (∃ (d : D), (accomplished d) ∧ (presentHarmony d)) ∧
      (∀ (s : S), (highestGood s) → ¬moralAction s) := by
  intro D S accomplished presentHarmony highestGood requiresChange moralAction deed present needs complete
  obtain ⟨d,done⟩ := deed
  exact ⟨⟨d,done,present d done⟩,fun s good acting => complete s good (needs s acting)⟩

/-- VI C c, ¶¶665–666, GW 9, 358–359. Hegel says that the judging consciousness cannot deny
the aspect under which the action is taken as duty. It singles out the individual's share and
interprets this as an inner motive. The result concerns what the moral valet ascribes. It
leaves the actor's actual motives open. -/
theorem theValetOfMorality :
    ∀ (D A : Type) (acts : A → D → Prop) (dutyAspect particular selfEnjoyment fame
      ascribedHappiness ascribedAmbition : D → Prop), (∀ (a : A) (d : D), (acts a d) → (dutyAspect
      d) ∧ (particular d)) → (∀ (a : A) (d : D), (acts a d) → (particular d) → (selfEnjoyment d))
      → (∀ (d : D), (selfEnjoyment d) → (ascribedHappiness d)) → (∀ (d : D), (particular d) →
      (fame d) → (ascribedAmbition d)) → (∀ (a : A) (d : D), (acts a d) → (dutyAspect d) ∧
      (selfEnjoyment d) ∧ (ascribedHappiness d) ∧ ((fame d) → (ascribedAmbition d))) := by
  intro D A acts dutyAspect particular selfEnjoyment fame ascribedHappiness ascribedAmbition aspects feeling interest reputation a d deed
  obtain ⟨duty,own⟩ := aspects a d deed
  have enjoyment := feeling a d deed own
  exact ⟨duty,enjoyment,interest d enjoyment,reputation d own⟩

/-- VI C c, ¶¶666–667, GW 9, 359–360. The confessing consciousness has already given up its
isolated being for self in speech. Hegel locates the contradiction of the hard heart in
withholding from the other's speech the standing it assigns to the speech of its own judgment. -/
theorem refusalOfTheConfession :
    ∀ (A U : Type) (confession judgment : A → U → Prop) (acknowledges : A → U → Prop)
      (relinquishes : A → U → Prop) (sameMeasure : A → Prop) (a b : A) (u v : U), (confession a u)
      → (judgment b v) → (acknowledges b v) → ¬acknowledges b u → (∀ (x : A) (w : U), (confession
      x w) → (relinquishes x w)) → (∀ (x y : A) (w z : U), (sameMeasure y) → (judgment y z) →
      (acknowledges y z) → (relinquishes x w) → (acknowledges y w)) → (relinquishes a u) ∧
      ¬acknowledges b u ∧ ¬sameMeasure b := by
  intro A U confession judgment acknowledges relinquishes sameMeasure a b u v said judged accepted refused releases consistency
  have givenUp := releases a u said
  exact ⟨givenUp,refused,fun h => refused (consistency a b u v h judged accepted givenUp)⟩

/-- VI C c, ¶¶669–670, GW 9, 360–361. The necessity of the breaking of the hard heart is
explained in paragraph 670. The actor presents itself as universal in relinquishing its
particular actuality, so the universal consciousness sees itself there. The premises specify
this transition beyond the earlier refusal. -/
theorem theJudgeRecognizesItself :
    ∀ (A : Type) (confesses givesUpDeed pardons givesUpJudgment recognizes seesSelfIn : A → A →
      Prop) (a b : A), (∀ (x y : A), (confesses x y) → (givesUpDeed x y)) → (∀ (y x : A), (pardons
      y x) → (givesUpJudgment y x)) → (∀ (x y : A), (givesUpDeed x y) → (givesUpJudgment y x) →
      (recognizes x y) ∧ (recognizes y x)) → (∀ (x y : A), (givesUpDeed x y) → (seesSelfIn y x)) →
      (∀ (y x : A), (seesSelfIn y x) → (pardons y x)) → (confesses a b) → (seesSelfIn b a) ∧
      (pardons b a) ∧ (givesUpJudgment b a) ∧ (recognizes a b) ∧ (recognizes b a) := by
  intro A confesses givesUpDeed pardons givesUpJudgment recognizes seesSelfIn a b release forgive together reflection change avow
  have seen := reflection a b (release a b avow)
  have pardon := change b a seen
  have accord := theWordOfReconciliation A confesses givesUpDeed pardons givesUpJudgment recognizes release forgive together a b avow pardon
  exact ⟨seen,pardon,accord.2⟩

/-- VII–VII A, ¶¶681–684, GW 9, 366–370. Hegel distinguishes the forms contained in spirit for
us from the determination in which spirit knows itself. In paragraph 684 he invokes his own
characterization of a religion in which incarnation is represented while the corresponding
reconciliation is absent. The inference takes that characterization as a premise. -/
theorem religionAndItsDeterminingShape :
    ∀ (R F : Type) (occurs enacted principle borneOut : R → F → Prop), (∀ (r : R) (f : F),
      (principle r f) → (borneOut r f)) → (∀ (r : R) (f : F), (borneOut r f) → (enacted r f)) → (∃
      (r : R) (f : F), (occurs r f) ∧ ¬enacted r f) → (∃ (r : R) (f : F), (occurs r f) ∧ ¬borneOut
      r f ∧ ¬principle r f) ∧ ¬(∀ (r : R) (f : F), (occurs r f) → (principle r f)) := by
  intro R F occurs enacted principle borneOut ground actual instanceOf
  obtain ⟨r,f,seen,absent⟩ := instanceOf
  have unsupported : ¬ borneOut r f := fun h => absent (actual r f h)
  have secondary : ¬ principle r f := fun h => unsupported (ground r f h)
  exact ⟨⟨r,f,seen,unsupported,secondary⟩,fun rule => secondary (rule r f seen)⟩

/-- VII A c–VII B, ¶¶696–699, GW 9, 375–376. The two presentations in paragraphs 695 and 696
distribute inwardness and existence differently. The mixed figures of paragraph 697 speak a
difficult wisdom. Paragraph 698 describes spirit meeting spirit when a self-expressing
interior answers the artificer's activity. -/
theorem theArtificerMeetsAnExpressiveInterior :
    ∀ (A W : Type) (makes encounters : A → W → Prop) (combines expressesItself : W → Prop) (artist
      : A → Prop) (a : A), (∃ (w : W), (makes a w) ∧ (combines w)) → (∀ (w : W), (combines w) →
      (expressesItself w)) → (∀ (x : A) (w : W), (makes x w) → (expressesItself w) → (encounters x
      w)) → (∀ (x : A) (w : W), (encounters x w) → (artist x)) → (artist a) ∧ (∃ (w : W), (makes a
      w) ∧ (expressesItself w) ∧ (encounters a w)) := by
  intro A W makes encounters combines expressesItself artist a work speech meet transition
  obtain ⟨w,made,joined⟩ := work
  have speaks := speech w joined
  have answer := meet a w made speaks
  exact ⟨transition a w answer,w,made,speaks,answer⟩

/-- VII B a, ¶¶717–718, GW 9, 383–384. Hegel first describes the owner's relinquishment and
the prior self-offering of the essence in animal or fruit. He then distinguishes the offering
wholly assigned to the underworld from the one prepared for the feast. The conclusion concerns
the latter. -/
theorem offeringAndTheSacrificialMeal :
    ∀ (A O : Type) (offers relinquishes prepares enjoys knowsUnity : A → O → Prop) (embodied : O →
      Prop) (a : A), (∃ (x : O), (offers a x) ∧ (prepares a x)) → (∀ (x : O), (offers a x) →
      (relinquishes a x) ∧ (embodied x)) → (∀ (x : O), (prepares a x) → (enjoys a x)) → (∀ (x :
      O), (embodied x) → (enjoys a x) → (knowsUnity a x)) → (∃ (x : O), (offers a x) ∧
      (relinquishes a x) ∧ (embodied x) ∧ (enjoys a x) ∧ (knowsUnity a x)) := by
  intro A O offers relinquishes prepares enjoys knowsUnity embodied a feast offering meal unity
  obtain ⟨x,given,prepared⟩ := feast
  obtain ⟨released,present⟩ := offering x given
  have enjoyed := meal x prepared
  exact ⟨x,given,released,present,enjoyed,unity x present enjoyed⟩

/-- VII B c, ¶¶729–731, GW 9, 389–391. In Hegel's account the substantial powers acquire
individual shape and hence the principle of action. The epic can then assign one and the same
deed to gods and to mortals. The apparent redundancy belongs to this distribution of the unity
of acting in representation. -/
theorem oneDeedOfGodsAndMortals :
    ∀ (D : Type) (epic undertakenByMortals directedByGods ownHumanAct ownDivineAct
      humanEffortRedundant divineEffortRedundant : D → Prop), (∀ (d : D), (epic d) →
      (undertakenByMortals d) ∧ (directedByGods d)) → (∀ (d : D), (undertakenByMortals d) →
      (ownHumanAct d)) → (∀ (d : D), (directedByGods d) → (ownDivineAct d)) → (∀ (d : D),
      (ownHumanAct d) → (divineEffortRedundant d)) → (∀ (d : D), (ownDivineAct d) →
      (humanEffortRedundant d)) → (∀ (d : D), (epic d) → (ownHumanAct d) ∧ (ownDivineAct d) ∧
      (divineEffortRedundant d) ∧ (humanEffortRedundant d)) := by
  intro D epic undertakenByMortals directedByGods ownHumanAct ownDivineAct humanEffortRedundant divineEffortRedundant story human divine first second d narrated
  obtain ⟨undertaken,directed⟩ := story d narrated
  have people := human d undertaken
  have gods := divine d directed
  exact ⟨people,gods,first d people,second d gods⟩

/-- VII B c, ¶¶736–738, GW 9, 393–395. Paragraph 736 explicitly returns to the account of
ethical substance. Its powers are those of family and state. Hegel adds the distinction in
respect of knowledge. In paragraph 738 the deed turns the right of the character into the
right of the opposed power. -/
theorem disclosureInTragicAction :
    ∀ (D L : Type) (united : L → L → Prop) (executesAgainst : D → L → L → Prop) (fulfils injures
      rouses known hidden revealed : D → L → Prop) (d : D) (l m : L), (united l m) →
      (executesAgainst d l m) → (∀ (x : D) (a b : L), (executesAgainst x a b) → (fulfils x a) ∧
      (injures x b)) → (∀ (x : D) (a b : L), (united a b) → (fulfils x a) → (injures x b) →
      (rouses x b)) → (known d l) → (hidden d m) → (∀ (x : D) (b : L), (rouses x b) → (revealed x
      b)) → ((known d l) ∧ (fulfils d l)) ∧ ((hidden d m) ∧ (injures d m) ∧ (revealed d m)) := by
  intro D L united executesAgainst fulfils injures rouses known hidden revealed d l m bond act effect rebound aware unseen disclosure
  obtain ⟨done,hurt,awake⟩ := theOtherLawRousedByTheDeed D L united executesAgainst fulfils injures rouses d l m bond act effect rebound
  exact ⟨⟨aware,done⟩,⟨unseen,hurt,disclosure d m awake⟩⟩

/-- VII C, ¶¶763–766, GW 9, 407–409. Paragraph 766 distinguishes the simplicity of the concept
from the beginning as first historical appearance. The reduction that Hegel criticizes strips
away the representations of the community and its activity toward them, whereas the spirit's
becoming subject takes place in that community. -/
theorem theFirstAppearanceAndTheLifeOfSpirit :
    ∀ (A : Type) (reducesToOrigin retainsCommunityActivity graspsLife graspsConcept : A → Prop),
      (∀ (a : A), (reducesToOrigin a) → ¬retainsCommunityActivity a) → (∀ (a : A), (graspsLife a)
      → (retainsCommunityActivity a)) → (∀ (a : A), (graspsConcept a) → (graspsLife a)) → (∀ (a :
      A), (reducesToOrigin a) → ¬graspsLife a ∧ ¬graspsConcept a) := by
  intro A reducesToOrigin retainsCommunityActivity graspsLife graspsConcept reduction life concept a first
  have lacks : ¬ graspsLife a := fun understood => reduction a first (life a understood)
  exact ⟨lacks,fun h => lacks (concept a h)⟩

/-- VII C, ¶¶777, 782–783, GW 9, 413–418. In representation the turning inward of the natural
self was the actuality of evil. Paragraph 783 takes up this movement in the element of self-
consciousness as the thought of evil. Hegel qualifies the departure from nature as a departure
from natural existence known as evil. -/
theorem knowingEvilAsTheFirstMoment :
    ∀ (E : Type) (turnsInward knowsNaturalAsEvil leavesImmediacy dyingToSin firstMoment : E →
      Prop), (∀ (e : E), (turnsInward e) → (knowsNaturalAsEvil e)) → (∀ (e : E), (turnsInward e) →
      (knowsNaturalAsEvil e) → (leavesImmediacy e)) → (∀ (e : E), (leavesImmediacy e) →
      (dyingToSin e)) → (∀ (e : E), (dyingToSin e) → (firstMoment e)) → (∀ (e : E), (turnsInward
      e) → (knowsNaturalAsEvil e) ∧ (dyingToSin e) ∧ (firstMoment e)) := by
  intro E turnsInward knowsNaturalAsEvil leavesImmediacy dyingToSin firstMoment thought departure dying beginning e inward
  have known := thought e inward
  have death := dying e (departure e inward known)
  exact ⟨known,death,beginning e death⟩

/-- VII C, ¶787, GW 9, 420–421. Hegel says that the community feels eternal love and that
reconciliation is in its heart. In its consciousness the positive significance of its activity
is still the deed of another. The two temporal distances articulate this division. -/
theorem reconciliationAsDistant :
    ∀ (C : Type) (reconciledInItself ascribesToOther recognizesInOwnAct otherInPast ownInFuture
      presentAsSpirit : C → Prop), (∀ (c : C), (ascribesToOther c) → ¬recognizesInOwnAct c ∧
      (otherInPast c)) → (∀ (c : C), (reconciledInItself c) → ¬recognizesInOwnAct c → (ownInFuture
      c)) → (∀ (c : C), (ownInFuture c) → ¬presentAsSpirit c) → (∀ (c : C), (reconciledInItself c)
      → (ascribesToOther c) → (otherInPast c) ∧ (ownInFuture c) ∧ ¬presentAsSpirit c) := by
  intro C reconciledInItself ascribesToOther recognizesInOwnAct otherInPast ownInFuture presentAsSpirit attribution prospect present c unity other
  obtain ⟨missed,past⟩ := attribution c other
  have future := prospect c unity missed
  exact ⟨past,future,present c future⟩

/-- VIII, ¶¶789–793, GW 9, 422–425. Hegel recalls the object as immediate thing, as relation
and as essence. In paragraph 793 these determinations recur within reconciliation. The
transition from recognizing another to knowing the individual self in the other, and the
further significance of this knowing for both, are separate premises in this reading. -/
theorem forgivenessAndTheUnityOfTheMoments :
    ∀ (A : Type) (confesses givesUpDeed pardons givesUpJudgment recognizes knowsSelf
      knowsUniversal existenceAsKnowing : A → A → Prop) (a b : A), (∀ (x y : A), (confesses x y) →
      (givesUpDeed x y)) → (∀ (y x : A), (pardons y x) → (givesUpJudgment y x)) → (∀ (x y : A),
      (givesUpDeed x y) → (givesUpJudgment y x) → (recognizes x y) ∧ (recognizes y x)) → (∀ (x y :
      A), (givesUpDeed x y) → (givesUpJudgment y x) → (existenceAsKnowing x y)) → (∀ (x y : A),
      (recognizes x y) → (knowsSelf x y)) → (∀ (x y : A), (knowsSelf x y) → (knowsSelf y x) →
      (knowsUniversal x y)) → (confesses a b) → (pardons b a) → (existenceAsKnowing a b) ∧
      ((knowsSelf a b) ∧ (knowsSelf b a)) ∧ ((knowsUniversal a b) ∧ (knowsUniversal b a)) := by
  intro A confesses givesUpDeed pardons givesUpJudgment recognizes knowsSelf knowsUniversal existenceAsKnowing a b release forgive together immediate individual universal avow pardon
  have accord := theWordOfReconciliation A confesses givesUpDeed pardons givesUpJudgment recognizes release forgive together a b avow pardon
  obtain ⟨one,other,forward,backward⟩ := accord
  have x := individual a b forward
  have y := individual b a backward
  exact ⟨immediate a b one other,⟨x,y⟩,universal a b x y,universal b a y x⟩

/-- VIII, ¶¶805–806, GW 9, 431–433. Hegel says that existing spirit is neither richer nor
poorer in content than science. Each abstract moment has a corresponding shape of appearing
spirit. The inference isolates the direction from the moments of science to those shapes. -/
theorem aShapeForEachMomentOfScience :
    ∀ (M F C : Type) (moment : M → Prop) (corresponds : M → F → Prop) (content : M → C → Prop)
      (appears : F → C → Prop), (∀ (m : M), (moment m) → (∃ (f : F), (corresponds m f))) → (∀ (m :
      M) (f : F) (c : C), (corresponds m f) → (content m c) → (appears f c)) → (∀ (c : C), (∃ (m :
      M), (moment m) ∧ (content m c)) → (∃ (f : F), (appears f c))) := by
  intro M F C moment corresponds content appears shape expression c h
  obtain ⟨m,part,has⟩ := h
  obtain ⟨f,relation⟩ := shape m part
  exact ⟨f,expression m f c relation has⟩

/-- VIII, ¶808, GW 9, 433–434. The previous existence, born anew out of knowing, is a new
world and shape of spirit. The appearance of beginning entirely afresh is compatible with
inheriting the world of one's predecessor. The premise about the higher beginning follows
Hegel's description of recollection as the higher form of substance. -/
theorem beginningAnewInRecollection :
    ∀ (S F : Type) (knowsSubstance returns : S → Prop) (inhabits leaves entrusts preserved : S → F
      → Prop) (succeeds inherits : S → S → Prop) (startsAnew higher : S → Prop), (∀ (s : S),
      (knowsSubstance s) → (returns s)) → (∀ (s : S) (f : F), (returns s) → (inhabits s f) →
      (leaves s f) ∧ (entrusts s f)) → (∀ (s : S) (f : F), (entrusts s f) → (preserved s f)) → (∀
      (s t : S) (f : F), (succeeds t s) → (leaves s f) → (preserved s f) → (inherits t s) ∧
      (startsAnew t)) → (∀ (s t : S), (inherits t s) → (startsAnew t) → (higher t)) → (∀ (s t : S)
      (f : F), (knowsSubstance s) → (inhabits s f) → (succeeds t s) → (inherits t s) ∧ (startsAnew
      t) ∧ (higher t)) := by
  intro S F knowsSubstance returns inhabits leaves entrusts preserved succeeds inherits startsAnew higher knowing movement memory successor formation s t f complete here after
  obtain ⟨left,kept⟩ := theVanishedExistencePreserved S F knowsSubstance returns inhabits leaves entrusts preserved knowing movement memory s f complete here
  obtain ⟨received,fresh⟩ := successor s t f after left kept
  exact ⟨received,fresh,formation s t received fresh⟩

end PhilosophyLean.Spirit.Passage

namespace PhilosophyLean.RightDevelopment.LastPart

/-- §§291–292, first printing, pp. 300–301. Section 291 speaks of knowledge and demonstration
of the requisite ability as the objective condition opening the general estate to citizens.
Section 292 takes up the subjective side of joining a particular person to a post. -/
theorem theProofOfCapacityForOffice :
    ∀ (I O : Type) (provedCapacity eligible appointed : I → O → Prop), (∀ (i : I) (o : O),
      (provedCapacity i o) → (eligible i o)) → (∀ (i : I) (o : O), (appointed i o) →
      (provedCapacity i o)) → ∀ (o : O), (∃ (i : I), (appointed i o)) → (∃ (i : I), (appointed i
      o) ∧ (provedCapacity i o) ∧ (eligible i o)) := by
  intro I O provedCapacity eligible appointed opens requires o filled
  obtain ⟨i,h⟩ := filled
  have p := requires i o h
  exact ⟨i,h,p,opens i o p⟩

/-- §§293–294, first printing, pp. 301–302. Section 293 speaks first of the authorities to
which particular business is entrusted. Section 294 turns to individuals bound to an office on
the condition of fulfilling their duties. Entrusted means a relation of this latter kind in
force. -/
theorem theDutiesAndRightsOfOffice :
    ∀ (I O : Type) (entrusted performanceIsDuty officeIsRight sustenanceSecured : I → O → Prop),
      (∀ (i : I) (o : O), (entrusted i o) → (performanceIsDuty i o) ∧ (officeIsRight i o)) → (∀ (i
      : I) (o : O), (entrusted i o) → (sustenanceSecured i o)) → ∀ (i : I), (∃ (o : O), (entrusted
      i o)) → (∃ (o : O), (performanceIsDuty i o) ∧ (officeIsRight i o) ∧ (sustenanceSecured i o)) := by
  intro I O entrusted performanceIsDuty officeIsRight sustenanceSecured relation support i given
  obtain ⟨o,h⟩ := given
  obtain ⟨d,r⟩ := relation i o h
  exact ⟨o,d,r,support i o h⟩

/-- §294 remark, first printing, pp. 302–303. Hegel explicitly includes both in dienstwidrige
Handlung. His explanation concerns the value of public service as such, with references to
§§75, 77 and 95. The claim about injury to the universal is his assessment of this type of
breach. -/
theorem failureToPerformAPublicDuty :
    ∀ (A : Type) (nonperformance contraryAct breachOfOffice injuresUniversalContent : A → Prop),
      (∀ (a : A), (nonperformance a) → (breachOfOffice a)) → (∀ (a : A), (contraryAct a) →
      (breachOfOffice a)) → (∀ (a : A), (breachOfOffice a) → (injuresUniversalContent a)) → ∀ (a :
      A), ((nonperformance a) ∨ (contraryAct a)) → (injuresUniversalContent a) := by
  intro A nonperformance contraryAct breachOfOffice injuresUniversalContent omit act harm a h
  exact harm a (h.elim (omit a) (act a))

/-- §§309–311. The same deputy brings knowledge of the particular sphere
    and is charged with deliberating on the common interest. -/
theorem deputy {S A : Type} (sent familiar : S → A → Prop) (common : A → Prop)
    (seats : ∀ s, ∃ a, sent s a)
    (knowledge : ∀ s a, sent s a → familiar s a)
    (task : ∀ s a, sent s a → common a) :
    ∀ s, ∃ a, sent s a ∧ familiar s a ∧ common a := by
  intro s
  obtain ⟨a,h⟩ := seats s
  exact ⟨a,h,knowledge s a h,task s a h⟩

/-- §319 remark. The ground on which the spark falls affects its danger. -/
theorem spark {G D : Type} (danger : G → D) (powder earth : G)
    (differs : danger powder ≠ danger earth) : ¬ ∃ d, ∀ g, danger g = d := by
  rintro ⟨d,h⟩
  exact differs ((h powder).trans (h earth).symm)

/-- §324 remark. The particular thing sacrificed is itself at issue. -/
theorem sacrifice {A : Type} (atStake taken kept : A → Prop)
    (cost : ∀ x, taken x → ¬ kept x) (loss : ∃ x, atStake x ∧ taken x) :
    ¬ ∀ x, atStake x → kept x := by
  obtain ⟨x,h,k⟩ := loss
  exact fun all => cost x k (all x h)

/-- §§333–334. Consent to arbitration is a particular accord.
    The restriction on ways of deciding the dispute is stated separately. -/
theorem means_of_decision {O : Type} (openTo agreed decided war : O → Prop)
    (consent arbitration : Prop) (requiresConsent : arbitration → consent)
    (refusal : ¬ consent)
    (only : ∀ o, openTo o → ¬ agreed o → decided o → war o)
    (possible : ∃ o, openTo o ∧ ¬ agreed o ∧ decided o) :
    ¬ arbitration ∧ ∃ o, openTo o ∧ ¬ agreed o ∧ decided o ∧ war o := by
  obtain ⟨o,h,k,d⟩ := possible
  exact ⟨fun a => refusal (requiresConsent a),o,h,k,d,only o h k d⟩

/-- §§346–347. This reading takes distinct epochs to have distinct principles. -/
theorem once_in_history {N E P : Type} (carries : N → E → Prop) (p : E → P)
    (single : ∀ n i j, carries n i → carries n j → p i = p j)
    (stages : ∀ i j, p i = p j → i = j) :
    ∀ n i j, carries n i → carries n j → i = j :=
  fun n i j h k => stages i j (single n i j h k)

/-- §353. The fourth principle presupposes an opposition from which spirit returns. -/
theorem fourth_principle {S : Type} (fourth : S → Prop) (returns : S → S → Prop)
    (opposition : S → Prop) (x : S)
    (path : ∀ s, fourth s → ∃ t, returns s t)
    (fromWhere : ∀ s t, returns s t → opposition t) (h : fourth x) :
    ∃ t, opposition t ∧ returns x t := by
  obtain ⟨t,k⟩ := path x h
  exact ⟨t,fromWhere x t k,k⟩

/-- §360. The one truth is presented in distinct forms. -/
theorem forms_of_truth {T : Type} (actual represented understood : T → Prop)
    (t : T) (state : actual t) (religion : represented t) (science : understood t) :
    ∃ u, actual u ∧ represented u ∧ understood u :=
  ⟨t,state,religion,science⟩

end PhilosophyLean.RightDevelopment.LastPart

namespace PhilosophyLean.Spirit.Devotion

open SelfConsciousness
variable {A X Y Z : Type}

/-- IV B, ¶¶216–218, GW 9, 125–126. Hegel extends the difficulty to the grave itself. What is
given up is seeking the individual as an actual sensible object or holding on to it as
vanished. Only then is consciousness capable of finding individuality as universal. -/
theorem relinquishingTheGrave :
    ∀ (O : Type) (present sensible lasting : O → Prop) (grave : O) (relinquishes canFindUniversal
      : Prop), (present grave) → (sensible grave) → (∀ (x : O), (sensible x) → ¬lasting x) →
      ((present grave) → ¬lasting grave → relinquishes) → (relinquishes → canFindUniversal) →
      ((present grave) ∧ ¬lasting grave) ∧ relinquishes ∧ canFindUniversal := by
  intro O present sensible lasting grave relinquishes canFindUniversal here actual passing learns capable
  have loss := passing grave actual
  have letsGo := learns here loss
  exact ⟨⟨here,loss⟩,letsGo,capable letsGo⟩

/-- IV B, ¶¶219–221, GW 9, 127–128. The world is sacred to this consciousness as a shape of
the unchangeable. On the active side the change is the individual's doing, but the powers at
work count for it as a gift. This prepares the attribution of the whole movement to the other
extreme. -/
theorem powersAndWorldAsGifts :
    ∀ (A O K : Type) (changes : A → O → Prop) (uses : A → O → K → Prop) (relinquished : O → Prop)
      (granted : A → K → Prop) (a : A), (∀ (x : O), (changes a x) → (relinquished x)) → (∀ (x :
      O), (changes a x) → (∃ (k : K), (uses a x k))) → (∀ (x : O) (k : K), (uses a x k) → (granted
      a k)) → (∀ (x : O), (changes a x) → (relinquished x) ∧ (∃ (k : K), (uses a x k) ∧ (granted a
      k))) := by
  intro A O K changes uses relinquished granted a world power gift x act
  obtain ⟨k,employed⟩ := power x act
  exact ⟨world x act,k,employed,gift x k employed⟩

/-- IV B, ¶¶224–226, GW 9, 129. In paragraph 225 the struggle itself gives the animal
functions a central place in the individual's concern. Paragraph 226 takes up this very effort
to annihilate its actual existence and specifies what mediates it. The relation thus
established is positive in itself. -/
theorem absorbedInCombatingItself :
    ∀ (F : Type) (bodily seesEnemy combats dwellsOn important thinksOfUnchangeable related : F →
      Prop), (∃ (f : F), (bodily f) ∧ (seesEnemy f)) → (∀ (f : F), (bodily f) → (seesEnemy f) →
      (combats f)) → (∀ (f : F), (combats f) → (dwellsOn f) ∧ (thinksOfUnchangeable f)) → (∀ (f :
      F), (dwellsOn f) → (important f)) → (∀ (f : F), (thinksOfUnchangeable f) → (related f)) → (∃
      (f : F), (bodily f) ∧ (combats f) ∧ (dwellsOn f) ∧ (important f) ∧ (related f)) := by
  intro F bodily seesEnemy combats dwellsOn important thinksOfUnchangeable related encounter fight effort matters relation
  obtain ⟨f,physical,enemy⟩ := encounter
  have struggle := fight f physical enemy
  obtain ⟨attention,thought⟩ := effort f struggle
  exact ⟨f,physical,struggle,attention,matters f attention,relation f thought⟩

/-- IV B, ¶¶228–229, GW 9, 130. Paragraph 228 follows the deed from the willing of the agent
to what is still the agent's own on the side of the object. Paragraph 229 lists a positive
undertaking along with the three renunciations and says that only actual sacrifice verifies
self-renunciation. -/
theorem renouncingMoreThanDecision :
    ∀ (E : Type) (obeys yieldsDecision keepsFruit yieldsPossession forgoesEnjoyment unfamiliarWork
      complete relinquished : E → Prop), (∀ (e : E), (obeys e) → (yieldsDecision e)) → (∀ (e : E),
      (keepsFruit e) → ¬yieldsPossession e) → (∀ (e : E), (complete e) → (yieldsDecision e) ∧
      (yieldsPossession e) ∧ (forgoesEnjoyment e) ∧ (unfamiliarWork e)) → (∀ (e : E),
      (relinquished e) → (complete e)) → (∀ (e : E), (obeys e) → (keepsFruit e) → (yieldsDecision
      e) ∧ ¬relinquished e) ∧ (∀ (e : E), (relinquished e) → (yieldsDecision e) ∧
      (yieldsPossession e) ∧ (forgoesEnjoyment e) ∧ (unfamiliarWork e)) := by
  intro E obeys yieldsDecision keepsFruit yieldsPossession forgoesEnjoyment unfamiliarWork complete relinquished follow retain moments requiresSacrifice
  have allMoments := fun e h => moments e (requiresSacrifice e h)
  exact ⟨fun e h k => ⟨follow e h,fun r => retain e k (allMoments e r).2.1⟩,allMoments⟩

/-- IV B–V, ¶¶227, 230–231, GW 9, 129–132. At the opening of chapter V the middle that knows
both extremes relates them. The content it expresses differs with the addressee. Hegel
identifies the unity conscious of both in the middle of the syllogism. -/
theorem whatTheMiddleSaysToEach :
    ∀ (A C : Type) (speaksTo : A → A → C → Prop) (knows : A → A → Prop) (mediates : A → A → A →
      Prop) (i u : A) (renunciation reconciliation : C), (∃ (m : A), (mediates m i u)) → (∀ (m :
      A), (mediates m i u) → (speaksTo m u renunciation) ∧ (speaksTo m i reconciliation)) → (∀ (m
      a : A) (c : C), (mediates m i u) → (speaksTo m a c) → (knows m a)) → (∃ (m : A), (mediates m
      i u) ∧ (speaksTo m u renunciation) ∧ (speaksTo m i reconciliation) ∧ (knows m i) ∧ (knows m
      u)) := by
  intro A C speaksTo knows mediates i u renunciation reconciliation middle message insight
  obtain ⟨m,h⟩ := middle
  obtain ⟨toU,toI⟩ := message m h
  exact ⟨m,h,toU,toI,insight m i reconciliation h toI,insight m u renunciation h toU⟩

/-- V, ¶¶233–234, GW 9, 133–134. Reason appeals to the self-consciousness of each
consciousness. Hegel points out that the appeal also sanctions the certainty of an other. The
reflection out of this opposed certainty is precisely the path omitted when idealism begins
with its assertion. -/
theorem immediacyOfTheTwoAssurances :
    ∀ (C : Type) (immediate warranted : C → Prop) (i other : C), i ≠ other → (immediate i) →
      (immediate other) → (∀ (c : C), (immediate c) → (warranted c)) → (warranted i) ∧ (warranted
      other) ∧ ¬(∀ (c : C), (warranted c) → c = i) := by
  intro C immediate warranted i other distinct own alien appeal
  have h := appeal other alien
  exact ⟨appeal i own,h,fun only => distinct (only other h).symm⟩

/-- V, ¶¶238–239, GW 9, 136–137. The empty idealism of paragraph 238 claims to have exhibited
complete reality by calling things sensations or representations. Their manifold first enters
through an alien impulse. Hegel uses that dependence to explain why this idealism must also be
absolute empiricism. -/
theorem contentOfTheEmptyMine :
    ∀ (C S : Type) (differentiated derivesFromI : C → Prop) (requires : C → S → Prop) (foreign : S
      → Prop), (∃ (c : C), (differentiated c)) → (∀ (c : C), (differentiated c) → (∃ (s : S),
      (requires c s) ∧ (foreign s))) → (∀ (c : C) (s : S), (derivesFromI c) → (requires c s) →
      ¬foreign s) → (∃ (c : C) (s : S), (differentiated c) ∧ (requires c s) ∧ (foreign s) ∧
      ¬derivesFromI c) ∧ ¬(∀ (c : C), (differentiated c) → (derivesFromI c)) := by
  intro C S differentiated derivesFromI requires foreign someContent impulse alone
  obtain ⟨c,h⟩ := someContent
  obtain ⟨s,needs,alien⟩ := impulse c h
  have limit : ¬ derivesFromI c := fun origin => alone c s origin needs alien
  exact ⟨⟨c,s,h,needs,alien,limit⟩,fun all => limit (all c h)⟩

/-- V A a, ¶¶246–248, GW 9, 140–142. Hegel asks what distinguishes things in their own right.
In the transitions encountered in the natural kinds, observation finds joined what it had
taken to be separate and separate what it had reckoned together. Both reports concern the
classification already made. -/
theorem transitionsAmongMarks :
    ∀ (M O : Type) (separated grouped : M → M → Prop) (bears : O → M → Prop) (fixed : Prop), (∃ (a
      b : M) (x : O), (separated a b) ∧ (bears x a) ∧ (bears x b)) → (∃ (c d : M) (y : O),
      (grouped c d) ∧ (bears y c) ∧ ¬bears y d) → (fixed → (∀ (a b : M) (x : O), (separated a b) →
      (bears x a) → ¬bears x b) ∧ (∀ (c d : M) (y : O), (grouped c d) → (bears y c) → (bears y
      d))) → ¬(∀ (a b : M) (x : O), (separated a b) → (bears x a) → ¬bears x b) ∧ ¬(∀ (c d : M) (y
      : O), (grouped c d) → (bears y c) → (bears y d)) ∧ ¬fixed := by
  intro M O separated grouped bears fixed together apart full
  obtain ⟨a,b,x,h,ha,hb⟩ := together
  obtain ⟨c,d,y,k,hc,hd⟩ := apart
  have clash := fun (f : ∀ a b x, separated a b → bears x a → ¬ bears x b) => f a b x h ha hb
  have gap := fun (g : ∀ c d y, grouped c d → bears y c → bears y d) => hd (g c d y k hc)
  exact ⟨clash,gap,fun valid => clash (full valid).1⟩

/-- V A a, ¶251, GW 9, 143–144. The observation of what happens under varying circumstances
has the inner significance of finding the pure conditions of the law. The names glass
electricity and resin electricity record an initial appearance from which Hegel says the two
moments are freed. -/
theorem electricityReleasedFromItsMaterial :
    ∀ (P K : Type) (moment purified : P → Prop) (firstAppearsIn tiedTo : P → K → Prop) (positive
      negative : P) (glass resin : K), (moment positive) → (moment negative) → (firstAppearsIn
      positive glass) → (firstAppearsIn negative resin) → (∀ (p : P), (moment p) → (purified p)) →
      (∀ (p : P) (k : K), (purified p) → ¬tiedTo p k) → ((firstAppearsIn positive glass) ∧ ¬tiedTo
      positive glass) ∧ ((firstAppearsIn negative resin) ∧ ¬tiedTo negative resin) ∧ ¬(∃ (k : K),
      (tiedTo positive k) ∨ (tiedTo negative k)) := by
  intro P K moment purified firstAppearsIn tiedTo positive negative glass resin pos neg initialP initialN experiment free
  have p := fun k => free positive k (experiment positive pos)
  have n := fun k => free negative k (experiment negative neg)
  refine ⟨⟨initialP,p glass⟩,⟨initialN,n resin⟩,?_⟩
  rintro ⟨k,h⟩
  exact h.elim (p k) (n k)

/-- V A a, ¶¶254–257, GW 9, 145–147. Hegel distinguishes the organic unity that binds its
determinations from a thing that loses itself in its relation to the other. Self-maintenance
makes the result also the first term of the process. What the organism produces is already
there. -/
theorem organismAsItsOwnEnd :
    ∀ (O E : Type) (organic : O → Prop) (acts maintains begins results realizesItself : O → E →
      Prop), (∀ (x : O) (e : E), (organic x) → (acts x e) → (maintains x e)) → (∀ (x : O) (e : E),
      (maintains x e) → (begins x e) ∧ (results x e)) → (∀ (x : O) (e : E), (begins x e) →
      (results x e) → (realizesItself x e)) → (∀ (x : O) (e : E), (organic x) → (acts x e) →
      (begins x e) ∧ (results x e) ∧ (realizesItself x e)) := by
  intro O E organic acts maintains begins results realizesItself preservation terms purpose x e life act
  obtain ⟨first,last⟩ := terms x e (preservation x e life act)
  exact ⟨first,last,purpose x e first last⟩

/-- V A a, ¶¶258–260, GW 9, 147–149. Paragraph 259 says that the return into itself can be
observed. The observer separates what is seen from the concept of purpose and takes the
activity to be indifferent to its result. The first three premises retain the account of self-
maintenance. -/
theorem purposeInWhatIsObserved :
    ∀ (O E : Type) (organic : O → Prop) (acts maintains begins results realizesItself
      observesMaintenance putsEndOutside graspsEndWithin : O → E → Prop), (∀ (x : O) (e : E),
      (organic x) → (acts x e) → (maintains x e)) → (∀ (x : O) (e : E), (maintains x e) → (begins
      x e) ∧ (results x e)) → (∀ (x : O) (e : E), (begins x e) → (results x e) → (realizesItself x
      e)) → (∀ (x : O) (e : E), (observesMaintenance x e) → (putsEndOutside x e)) → (∀ (x : O) (e
      : E), (putsEndOutside x e) → ¬graspsEndWithin x e) → (∃ (x : O) (e : E), (organic x) ∧ (acts
      x e) ∧ (observesMaintenance x e)) → (∃ (x : O) (e : E), (observesMaintenance x e) ∧
      (realizesItself x e) ∧ ¬graspsEndWithin x e) := by
  intro O E organic acts maintains begins results realizesItself observesMaintenance putsEndOutside graspsEndWithin preservation terms purpose projects misses seen
  obtain ⟨x,e,life,act,observed⟩ := seen
  have reached := organismAsItsOwnEnd O E organic acts maintains begins results realizesItself preservation terms purpose x e life act
  exact ⟨x,e,observed,reached.2.2,misses x e (projects x e observed)⟩

end PhilosophyLean.Spirit.Devotion

namespace PhilosophyLean.RightDevelopment.Ministry

/-- §§288–289, first printing, pp. 298–299. Hegel refers to the trust of members of the estate
or municipality and to the place of these bodies in the state. He says im allgemeinen and
describes a mixture of election and higher confirmation and determination. -/
theorem fillingOfficesOfLocalBodies :
    ∀ (O : Type) (concernsParticularInterests subordinateToState electionInvolved
      higherConfirmationInvolved : O → Prop), (∀ (o : O), (concernsParticularInterests o) →
      (electionInvolved o)) → (∀ (o : O), (subordinateToState o) → (higherConfirmationInvolved o))
      → ∀ (o : O), (concernsParticularInterests o) → (subordinateToState o) → (electionInvolved o)
      ∧ (higherConfirmationInvolved o) := by
  intro O concernsParticularInterests subordinateToState electionInvolved higherConfirmationInvolved elect higher o a b
  exact ⟨elect o a,higher o b⟩

/-- §295, first printing, pp. 303–304. The first premise limits the domain to the conduct for
which this supplementation operates. Hegel names hierarchy and responsibility on one side and
the rights of municipalities and corporations on the other. The conclusion is a restraint, not
a judgment that abuse never occurs. -/
theorem supplementingSupervisionFromAbove :
    ∀ (A : Type) (individualAct reachedFromAbove coveredByLocalRights restraintOnArbitrariness : A
      → Prop), (∀ (a : A), (individualAct a) → ¬reachedFromAbove a → (coveredByLocalRights a)) →
      (∀ (a : A), (coveredByLocalRights a) → (restraintOnArbitrariness a)) → ∀ (a : A),
      (individualAct a) → ¬reachedFromAbove a → (restraintOnArbitrariness a) := by
  intro A individualAct reachedFromAbove coveredByLocalRights restraintOnArbitrariness supplement checks a h gap
  exact checks a (supplement a h gap)

/-- §§296–297, first printing, pp. 304–305. Section 296 mentions education in thought and
ethical life alongside the size of the state. Section 297 places government members and
officials in the middle estate. The institutional check in the second premise is directed at
the position of that estate as a whole. -/
theorem theFormationOfOfficialConduct :
    ∀ (I : Type) (worksOnGeneralConcerns habitOfPublicBusiness belongsToMiddleEstate
      institutionsInForce checkedAgainstIsolation : I → Prop), (∀ (i : I), (worksOnGeneralConcerns
      i) → (habitOfPublicBusiness i)) → (∀ (i : I), (belongsToMiddleEstate i) →
      (institutionsInForce i) → (checkedAgainstIsolation i)) → ∀ (i : I), (worksOnGeneralConcerns
      i) → (belongsToMiddleEstate i) → (institutionsInForce i) → (habitOfPublicBusiness i) ∧
      (checkedAgainstIsolation i) := by
  intro I worksOnGeneralConcerns habitOfPublicBusiness belongsToMiddleEstate institutionsInForce checkedAgainstIsolation habits checks i work estate safeguards
  exact ⟨habits i work,checks i estate safeguards⟩

/-- §§291–292, first printing, pp. 300–301. In §292 Hegel speaks of one person being chosen
from several without any absolutely determinate preference among them. The uniqueness
condition refers to the same appointment at the same time. -/
theorem appointmentAmongSeveralCapablePeople :
    ∀ (I O : Type) (capable appointed : I → O → Prop), (∀ (i j : I) (o : O), (appointed i o) →
      (appointed j o) → i = j) → ∀ (o : O), (∃ (i j : I), (capable i o) ∧ (capable j o) ∧ i ≠ j) →
      (∃ (i : I), (appointed i o)) → (∃ (j : I), (capable j o) ∧ ¬appointed j o) := by
  intro I O capable appointed unique o many filled
  obtain ⟨a,b,u,v,d⟩ := many
  obtain ⟨i,h⟩ := filled
  by_cases e : a = i
  · exact ⟨b,v,fun k => d (e.trans (unique i b o h k))⟩
  · exact ⟨a,u,fun k => e (unique a i o k h)⟩

/-- §299 and remark, first printing, pp. 306–308. Section 299 speaks of money as the existing
general value of things and services. The only-if direction is given by kann nur. The remark
places the duty of defence in the following division of the book. -/
theorem reducingPublicContributionsToMoney :
    ∀ (P : Type) (justlyDetermined mediatedByChoice expressedInMoney : P → Prop), (∀ (p : P),
      (justlyDetermined p) → (mediatedByChoice p) → (expressedInMoney p)) → ∀ (p : P),
      ¬expressedInMoney p → ¬((justlyDetermined p) ∧ (mediatedByChoice p)) := by
  intro P justlyDetermined mediatedByChoice expressedInMoney requires p other both
  exact other (requires p both.1 both.2)

/-- §§300–302 and §302 remark, first printing, pp. 308–312. Section 300 includes the
monarchical and governmental moments in legislation alongside the estates. Section 301 names
formal subjective freedom. Section 302 puts the estates between government and the people
differentiated into particular spheres. -/
theorem theEstatesAsAMediatingOrgan :
    ∀ (B : Type) (organInLegislation mediates attendsToGeneralBusiness attendsToSpecialInterests :
      B → Prop), (∀ (b : B), (organInLegislation b) → (mediates b)) → (∀ (b : B), (mediates b) →
      (attendsToGeneralBusiness b) ∧ (attendsToSpecialInterests b)) → ∀ (b : B),
      (organInLegislation b) → (attendsToGeneralBusiness b) ∧ (attendsToSpecialInterests b) := by
  intro B organInLegislation mediates attendsToGeneralBusiness attendsToSpecialInterests organic requires b h
  exact requires b (organic b h)

end PhilosophyLean.RightDevelopment.Ministry

namespace PhilosophyLean.RightDevelopment.Deputation

open Constitution

variable {X A : Type}

/-- §§304–307, first printing, pp. 314–316. In §304 Hegel calls for a moment of mediation on
the side of the estates. Sections 305–307 take up land, the family and the restrictions
attached to this political position. The scope is the particular part of an estate designated
for the task. -/
theorem theLandedEstateAndItsPoliticalFunction :
    ∀ (I : Type) (belongsToDesignatedPart estateInalienable calledByBirth providesMediation : I →
      Prop), (∀ (i : I), (belongsToDesignatedPart i) → (estateInalienable i)) → (∀ (i : I),
      (belongsToDesignatedPart i) → (calledByBirth i) ∧ (providesMediation i)) → ∀ (i : I),
      (belongsToDesignatedPart i) → (estateInalienable i) ∧ (calledByBirth i) ∧ (providesMediation
      i) := by
  intro I belongsToDesignatedPart estateInalienable calledByBirth providesMediation land position i h
  exact ⟨land i h,position i h⟩

/-- §§303, 308, first printing, pp. 312–313, 316–317. Section 303 takes up the political
significance of the private estate. Section 308 says that the mobile side of civil society
enters through deputies sent from its already constituted associations, municipalities and
corporations. -/
theorem deputationThroughExistingAssociations :
    ∀ (B R : Type) (constitutedBody gainsPoliticalConnection : B → Prop) (deputedBy : R → B →
      Prop), (∀ (b : B) (r : R), (constitutedBody b) → (deputedBy r b) → (gainsPoliticalConnection
      b)) → (∃ (r : R) (b : B), (constitutedBody b) ∧ (deputedBy r b)) → (∃ (b : B),
      (constitutedBody b) ∧ (gainsPoliticalConnection b) ∧ (∃ (r : R), (deputedBy r b))) := by
  intro B R constitutedBody gainsPoliticalConnection deputedBy political sending
  obtain ⟨r,b,h,k⟩ := sending
  exact ⟨b,h,political b r h k,r,k⟩

/-- §311 and remark, first printing, pp. 319–320. Hegel mentions trade and manufacturing. He
calls representation a right of each major branch and speaks of the presence of the interest
itself in the representative. The conclusion requires that the branch have this
representation. -/
theorem representationOfABranch :
    ∀ (R B : Type) (represents belongsTo knowsNeedsOf interestPresentIn : R → B → Prop), (∀ (r :
      R) (b : B), (represents r b) → (belongsTo r b) ∧ (knowsNeedsOf r b)) → (∀ (r : R) (b : B),
      (represents r b) → (interestPresentIn r b)) → ∀ (b : B), (∃ (r : R), (represents r b)) → (∃
      (r : R), (belongsTo r b) ∧ (knowsNeedsOf r b) ∧ (interestPresentIn r b)) := by
  intro R B represents belongsTo knowsNeedsOf interestPresentIn qualification presence b represented
  obtain ⟨r,h⟩ := represented
  obtain ⟨m,k⟩ := qualification r b h
  exact ⟨r,m,k,presence r b h⟩

/-- §309, first printing, p. 318. The remark about instructions occurs in §309 itself. The
assembly is to be a meeting in which members inform and persuade each other. The formula
concerns the assigned task of a deputy in this account. -/
theorem deliberationAndInstructions :
    ∀ (I A : Type) (servesAsDeputy calledToDeliberate merelyCarriesInstructions : I → A → Prop),
      (∀ (i : I) (a : A), (servesAsDeputy i a) → (calledToDeliberate i a)) → (∀ (i : I) (a : A),
      (calledToDeliberate i a) → ¬merelyCarriesInstructions i a) → ∀ (a : A), (∃ (i : I),
      (servesAsDeputy i a)) → (∃ (i : I), (calledToDeliberate i a) ∧ ¬merelyCarriesInstructions i
      a) := by
  intro I A servesAsDeputy calledToDeliberate merelyCarriesInstructions attends deliberation a represented
  obtain ⟨i,h⟩ := represented
  have k := attends i a h
  exact ⟨i,k,deliberation i a k⟩

/-- §§309, 311, first printing, pp. 318–320. Hegel gives the aim of deliberation and decision
on general affairs before returning to the deputy's place within a branch. The conclusion
connects these specifications without predicting how anyone votes. -/
theorem theInterestRepresentedInDeliberation :
    ∀ (I B : Type) (sentFrom bringsInterestOf : I → B → Prop) (chargedWithCommonAffairs : I →
      Prop), (∀ (i : I) (b : B), (sentFrom i b) → (bringsInterestOf i b)) → (∀ (i : I) (b : B),
      (sentFrom i b) → (chargedWithCommonAffairs i)) → ∀ (b : B), (∃ (i : I), (sentFrom i b)) → (∃
      (i : I), (bringsInterestOf i b) ∧ (chargedWithCommonAffairs i)) := by
  intro I B sentFrom bringsInterestOf chargedWithCommonAffairs industry publicEnd b body
  obtain ⟨i,h⟩ := body
  exact ⟨i,industry i b h,publicEnd i b h⟩

/-- §310 and remark, first printing, pp. 318–319. Hegel names disposition, skill and knowledge
of the institutions and interests of state and civil society. The scope is the second part of
the estates. His word vornehmlich identifies a principal source of assurance. -/
theorem experienceOfActualAdministration :
    ∀ (I A : Type) (testedInOffice acquiredInBusiness : I → A → Prop) (knowledgeOfInstitutions
      evidenceOfFitness : I → Prop), (∀ (i : I) (a : A), (testedInOffice i a) →
      (acquiredInBusiness i a) → (knowledgeOfInstitutions i) ∧ (evidenceOfFitness i)) → ∀ (i : I),
      (∃ (a : A), (testedInOffice i a) ∧ (acquiredInBusiness i a)) → (knowledgeOfInstitutions i) ∧
      (evidenceOfFitness i) := by
  intro I A testedInOffice acquiredInBusiness knowledgeOfInstitutions evidenceOfFitness guarantee i proof
  obtain ⟨a,h,k⟩ := proof
  exact guarantee i a h k

/-- §311 remark, first printing, p. 320. The transitions are Hegel's claims in the last
sentence of the remark, especially about large states. The expression widespreadAbstention
captures the extent implied in his inference. He gives no turnout threshold. -/
theorem abstentionInALargeElectorate :
    ∀ (E : Type) (individualVoteOfLittleEffect indifferenceToVoting widespreadAbstention
      choiceFallsToFew : E → Prop), (∀ (e : E), (individualVoteOfLittleEffect e) →
      (indifferenceToVoting e)) → (∀ (e : E), (indifferenceToVoting e) → (widespreadAbstention e))
      → (∀ (e : E), (widespreadAbstention e) → (choiceFallsToFew e)) → ∀ (e : E),
      (individualVoteOfLittleEffect e) → (widespreadAbstention e) ∧ (choiceFallsToFew e) := by
  intro E individualVoteOfLittleEffect indifferenceToVoting widespreadAbstention choiceFallsToFew small absent concentrates e h
  have a := absent e (small e h)
  exact ⟨a,concentrates e a⟩

/-- §§312–313, first printing, p. 321. The domain is the assembly in §312 with the two aspects
named in §§305 and 308. The last premise is one effect Hegel attributes to separation in §313.
He places particular weight on the changed relation to the government. -/
theorem theMediatingMomentAndTheTwoChambers :
    ∀ (A : Type) (distinctMediatingMoment separateExistence twoChambers
      greaterSecurityOfDeliberation : A → Prop), (∀ (a : A), (distinctMediatingMoment a) →
      (separateExistence a)) → (∀ (a : A), (separateExistence a) → (twoChambers a)) → (∀ (a : A),
      (twoChambers a) → (greaterSecurityOfDeliberation a)) → ∀ (a : A), (distinctMediatingMoment
      a) → (twoChambers a) ∧ (greaterSecurityOfDeliberation a) := by
  intro A distinctMediatingMoment separateExistence twoChambers greaterSecurityOfDeliberation organ divide mature a h
  have two := divide a (organ a h)
  exact ⟨two,mature a two⟩

/-- §§301, 314, first printing, pp. 308–309, 321–322. Section 314 returns to §301. The
involvement at issue is that of members of civil society who do not take part in government.
The two effects are attached to publicity and to participation respectively. -/
theorem publicKnowledgeOfTheProceedings :
    ∀ (A : Type) (publicProceedings extendsKnowledge participationInCommonAffairs
      givesFormToFreedom : A → Prop), (∀ (a : A), (publicProceedings a) → (extendsKnowledge a)) →
      (∀ (a : A), (participationInCommonAffairs a) → (givesFormToFreedom a)) → ∀ (a : A),
      (publicProceedings a) → (participationInCommonAffairs a) → (extendsKnowledge a) ∧
      (givesFormToFreedom a) := by
  intro A publicProceedings extendsKnowledge participationInCommonAffairs givesFormToFreedom publicMeeting participation a h k
  exact ⟨publicMeeting a h,participation a k⟩

/-- §§314–315, first printing, pp. 321–322. Hegel attributes these educational effects to
publicity. The word ability concerns judgment about the state and its affairs. A further
effect he mentions is the opportunity for officials to develop and display their talents. -/
theorem learningToJudgePublicAffairs :
    ∀ (A : Type) (opportunityForKnowledge insightIntoPublicAffairs capacityForJudgment
      knowledgeOfOfficialsWork : A → Prop), (∀ (a : A), (opportunityForKnowledge a) →
      (insightIntoPublicAffairs a) ∧ (knowledgeOfOfficialsWork a)) → (∀ (a : A),
      (insightIntoPublicAffairs a) → (capacityForJudgment a)) → ∀ (a : A),
      (opportunityForKnowledge a) → (capacityForJudgment a) ∧ (knowledgeOfOfficialsWork a) := by
  intro A opportunityForKnowledge insightIntoPublicAffairs capacityForJudgment knowledgeOfOfficialsWork education judgment a h
  obtain ⟨k,f⟩ := education a h
  exact ⟨judgment a k,f⟩

/-- §§302, 313, first printing, pp. 311–312, 321. Hegel qualifies the case in which the
intermediary is on the side of the second estate. The predicates preserve erscheint in his
account of the appearance of impartiality. Weight refers to the standing of an opinion in
relation to government. -/
theorem theConditionsOfTheMediatingFunction :
    ∀ (A : Type) (divisionOfChambers mediatorJoinsSecond appearsLessPartial viewHasGreaterWeight :
      A → Prop), (∀ (a : A), (divisionOfChambers a) → (mediatorJoinsSecond a) →
      (appearsLessPartial a)) → (∀ (a : A), (appearsLessPartial a) → (viewHasGreaterWeight a)) → ∀
      (a : A), (divisionOfChambers a) → (mediatorJoinsSecond a) → (appearsLessPartial a) ∧
      (viewHasGreaterWeight a) := by
  intro A divisionOfChambers mediatorJoinsSecond appearsLessPartial viewHasGreaterWeight appearance weight a chambers supports
  have h := appearance a chambers supports
  exact ⟨h,weight a h⟩

/-- §§316–318, first printing, pp. 322–325. Section 317 mentions principles of justice and
real needs, and errors in concrete reasoning about events and arrangements. Section 318
assigns the two evaluations to the basis and the concrete consciousness and expression
respectively. Public opinion here is taken together as in §316. -/
theorem publicOpinionAndItsModesOfExpression :
    ∀ (P : Type) (publicOpinion hasSubstantialBasis contingentExpression respectedForBasis
      disdainedForExpression : P → Prop), (∀ (p : P), (publicOpinion p) → (hasSubstantialBasis p)
      ∧ (contingentExpression p)) → (∀ (p : P), (hasSubstantialBasis p) → (respectedForBasis p)) →
      (∀ (p : P), (contingentExpression p) → (disdainedForExpression p)) → ∀ (p : P),
      (publicOpinion p) → (respectedForBasis p) ∧ (disdainedForExpression p) := by
  intro P publicOpinion hasSubstantialBasis contingentExpression respectedForBasis disdainedForExpression both respect disdain p h
  obtain ⟨b,e⟩ := both p h
  exact ⟨respect p b,disdain p e⟩

/-- §319, first printing, p. 325. The premise includes the specified quality of deliberation.
Section 319 also gives a direct safeguard in legal and police provisions. In the remark Hegel
relates the danger of an utterance to the disposition of those among whom it takes effect. -/
theorem indirectSecurityOfPublicCommunication :
    ∀ (S : Type) (rationalConstitution governmentFirm informedDeliberationsPublic
      expressionHarmless indirectSecurity : S → Prop), (∀ (s : S), (rationalConstitution s) →
      (governmentFirm s) → (informedDeliberationsPublic s) → (expressionHarmless s)) → (∀ (s : S),
      (expressionHarmless s) → (indirectSecurity s)) → ∀ (s : S), (rationalConstitution s) →
      (governmentFirm s) → (informedDeliberationsPublic s) → (indirectSecurity s) := by
  intro S rationalConstitution governmentFirm informedDeliberationsPublic expressionHarmless indirectSecurity harmless security s law stable hearing
  exact security s (harmless s law stable hearing)

/-- §320 returns to §279. In the moment of final decision, the subjectivity
    identified with the substantial will takes a personal form. -/
theorem princely_power (united personal : X → Prop)
    (embodies : A → X → Prop)
    (decision : ∃ m, united m)
    (asSubject : ∀ m, united m → personal m)
    (asPerson : ∀ m, personal m → ∃ a, embodies a m) :
    ∃ a m, embodies a m ∧ united m := by
  obtain ⟨a,m,h,_,k⟩ :=
    decisive_subject united personal embodies decision asSubject asPerson
  exact ⟨a,m,k,h⟩

end PhilosophyLean.RightDevelopment.Deputation
