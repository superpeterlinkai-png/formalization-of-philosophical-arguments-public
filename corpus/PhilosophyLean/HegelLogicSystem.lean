/-!
# 黑格尔《逻辑学》与《哲学全书》两部书的论证重构

沿用德文版 GW 印刷页和原著段号。工作用的 TEI 和本地 HTML 未随库分发。
GW 11（1812、1813）及 GW 12（1816）以正文为限，GW 12 第 255 页后的附录另计。
GW 20 据 1830 年版。以下使用正文及作者附释，后编的 Zusätze 另有来源。

两部书分别立论。同一数学结构在第二部书再用时，重述该处的解释前提。
《逻辑学》各条从本段的规定和例证取出可单列的推论，卷页随条标出。
证明所用的形式前提见各条的类型。数学例证中另加的计量方法和定义
只用于相应的计算。各书的上下文与所据的德文短句见逐条读本。
-/

namespace PhilosophyLean.HegelLogic

/-! ## 《逻辑学》初版（GW 11、12）中的开端和方法

序言从内容自身的运动说明科学的进展。纯知有《精神现象学》所述的来历，
从纯知回到简单的直接性，才有逻辑学所取的纯有。导论又把结果的内容
同它否定的那一项联系起来。末章再从方法的全程说明开端怎样得到根据。 -/

/-- GW 11, 7–8, 15–16. The restriction concerns taking a rule as a settled ground of the
exposition. In the preface Hegel calls the activity that produces the determinations the immanent
soul of the content. -/
theorem theMethodIsPartOfWhatLogicMustGround :
    ∀ (F : Type) (formOfThought methodOfScience contentOfLogic needsGroundingWithin
      presupposedAsValid : F → Prop), (∀ (f : F), (formOfThought f) ∨ (methodOfScience f) →
      (contentOfLogic f)) → (∀ (f : F), (contentOfLogic f) → (needsGroundingWithin f)) → (∀ (f :
      F), (needsGroundingWithin f) → ¬presupposedAsValid f) → (∀ (f : F), (formOfThought f) ∨
      (methodOfScience f) → (needsGroundingWithin f) ∧ ¬presupposedAsValid f) := by
  intro F formOfThought methodOfScience contentOfLogic needsGroundingWithin presupposedAsValid internal grounds later f h
  have need := grounds f (internal f h)
  exact ⟨need,later f need⟩

/-- GW 11, 20–21, 33–36. The first account on page 33 looks back to the Phenomenology. Page 36
identifies the very unity in which knowing has disappeared as the content to be taken immediately. -/
theorem pureKnowledgeAndTheImmediacyOfItsContent :
    ∀ (K C : Type) (resultOfConsciousness pureKnowledge : K → Prop) (itsContent standsApart
      addsADetermination : K → C → Prop) (simpleImmediacy pureBeing mediatedAsResult : C → Prop),
      (∀ (k : K), (resultOfConsciousness k) → (pureKnowledge k) → (∃ (c : C), (itsContent k c) ∧
      (mediatedAsResult c))) → (∀ (k : K) (c : C), (pureKnowledge k) → (itsContent k c) →
      (simpleImmediacy c) ∧ ¬standsApart k c) → (∀ (k : K) (c : C), (addsADetermination k c) →
      (standsApart k c)) → (∀ (c : C), (simpleImmediacy c) → (pureBeing c)) → (∀ (k : K),
      (resultOfConsciousness k) → (pureKnowledge k) → (∃ (c : C), (itsContent k c) ∧
      (mediatedAsResult c) ∧ (pureBeing c) ∧ ¬addsADetermination k c)) := by
  intro K C resultOfConsciousness pureKnowledge itsContent standsApart addsADetermination simpleImmediacy pureBeing mediatedAsResult origin unity further immediate k history pure
  obtain ⟨c,h,via⟩ := origin k history pure
  obtain ⟨simple,within⟩ := unity k c pure h
  exact ⟨c,h,via,immediate c simple,fun a => within (further k c a)⟩

/-- GW 11, 24–25. The second premise gives Hegel’s explanation of a result as containing that from
which it results. The same x occurs as the source, the term negated and a moment retained in the
result. -/
theorem theNegationOfThisParticularContent :
    ∀ (C : Type) (dissolves emptyNothing : C → Prop) (resultsFrom negates contains : C → C →
      Prop), (∀ (x : C), (dissolves x) → (∃ (r : C), (resultsFrom r x) ∧ (negates r x))) → (∀ (r x
      : C), (resultsFrom r x) → (contains r x)) → (∀ (r : C), (emptyNothing r) → (∀ (x : C),
      ¬contains r x)) → (∀ (x : C), (dissolves x) → (∃ (r : C), (resultsFrom r x) ∧ (negates r x)
      ∧ (contains r x) ∧ ¬emptyNothing r)) := by
  intro C dissolves emptyNothing resultsFrom negates contains own source empty x h
  obtain ⟨r,a,b⟩ := own x h
  have kept := source r x a
  exact ⟨r,a,b,kept,fun e => empty r e x kept⟩

/- C22–24 对开端、纯有与纯无所取的模型。比较的范围是所列的规定。
Contrast 把对外和内部的区别列尽，Analysis 另给每种区别与中介的关系。
原文第 33 页从不同者的联系谈中介，第 43–44 页才分别讲纯有和纯无。 -/

variable {X F S : Type}

def EmptyContent (p : F → Prop) := ∀ f, ¬ p f

def SameContent (p q : F → Prop) := ∀ f, p f ↔ q f

def Difference (p q : F → Prop) := ∃ f, p f ∧ ¬ q f

inductive Contrast where
  | outward
  | within

structure Analysis (p : F → Prop) where
  divides : F → Contrast → Prop
  mediated : Contrast → Prop
  marked : ∀ i, p i → ∃ mode, divides i mode
  relates : ∀ i mode, divides i mode → mediated mode

def Unmediated {p : F → Prop} (a : Analysis p) :=
  ¬ a.mediated .outward ∧ ¬ a.mediated .within

/-- GW 11, 33, 36–38. C22. The argument about the beginning is modeled with two modes of
distinction. Every positive determination must yield a distinction, and each such distinction
would require mediation. -/
theorem unmediatedBeginning {p : F → Prop} (a : Analysis p) (first : Unmediated a) :
    EmptyContent p := by
  intro i hi
  obtain ⟨mode, cuts⟩ := a.marked i hi
  have med := a.relates i mode cuts
  cases mode with
  | outward => exact first.1 med
  | within => exact first.2 med

/-- GW 11, 36–38. Hegel’s example is the analysis of the familiar representation of a beginning.
The result here would have to be justified within the very exposition that was to begin with it. -/
theorem theMovementThatMakesAConcreteUnityNecessary :
    ∀ (U M : Type) (concrete necessaryUnity result absoluteBeginning : U → Prop) (formedBy : U → M
      → Prop) (motionOfMoments : M → Prop), (∀ (u : U), (concrete u) → (necessaryUnity u) → (∃ (m
      : M), (motionOfMoments m) ∧ (formedBy u m))) → (∀ (u : U) (m : M), (motionOfMoments m) →
      (formedBy u m) → (result u)) → (∀ (u : U), (absoluteBeginning u) → ¬result u) → (∀ (u : U),
      (concrete u) → (necessaryUnity u) → (result u) ∧ ¬absoluteBeginning u) := by
  intro U M concrete necessaryUnity result absoluteBeginning formedBy motionOfMoments produced consequence first u c h
  obtain ⟨m,p,q⟩ := produced u c h
  have r := consequence u m p q
  exact ⟨r,fun a => first u a r⟩

/-- GW 11, 43–44. Given the absence of every listed determination on either side, pure being and
pure nothing agree with respect to each of them. This supplies the extensional step in C23 and
C24. -/
theorem noCriterion {being nothing : F → Prop}
    (b : EmptyContent being) (n : EmptyContent nothing) :
    SameContent being nothing ∧ ¬ Difference being nothing := by
  constructor
  · exact fun f => ⟨fun h => (b f h).elim, fun h => (n f h).elim⟩
  · rintro ⟨f, yes, _⟩
    exact b f yes

/-- GW 11, 33, 43–44. C23. The absence of determinations for pure nothing comes from section B.
This premise joins the result for the beginning in C22 to give agreement of the listed
determinations. -/
theorem fromOpeningToSameness {being nothing : F → Prop}
    (a : Analysis being) (first : Unmediated a) (empty : EmptyContent nothing) :
    SameContent being nothing ∧ ¬ Difference nothing being :=
  ⟨(noCriterion (unmediatedBeginning a first) empty).1,
   (noCriterion empty (unmediatedBeginning a first)).2⟩

/-- GW 11, 44–45. Here pure means taken in abstraction from all such reference, as at the start of
the first remark on becoming. Relatedness is an explicit determination in the expression nonbeing. -/
theorem nothingOfSomethingAndNonbeing :
    ∀ (N X : Type) (pure determinateNothing nonbeing relatedToBeing inBecoming : N → Prop)
      (nothingOf : N → X → Prop) (determinateSomething : X → Prop), (∀ (n : N) (x : X), (nothingOf
      n x) → (determinateSomething x) → (determinateNothing n)) → (∀ (n : N), (nonbeing n) →
      (relatedToBeing n)) → (∀ (n : N), (nonbeing n) → (relatedToBeing n) → (inBecoming n)) → (∀
      (n : N), (pure n) → ¬determinateNothing n ∧ ¬relatedToBeing n) → (∀ (n : N) (x : X),
      (nothingOf n x) → (determinateSomething x) → ¬pure n) ∧ (∀ (n : N), (nonbeing n) →
      (inBecoming n) ∧ ¬pure n) := by
  intro N X pure determinateNothing nonbeing relatedToBeing inBecoming nothingOf determinateSomething special refers already initial
  exact ⟨fun n x h s p => (initial n p).1 (special n x h s),fun n h => ⟨already n h (refers n h),fun p => (initial n p).2 (refers n h)⟩⟩

/- 两个名称对应两个位置。这里额外给出位置之间的关系。
原文区分内容的空与两者各自消逝在对方中的运动，另见 Opening。 -/

inductive Pole where
  | being
  | nothing
  deriving DecidableEq

def BothWays (r : Pole → Pole → Prop) :=
  r .nothing .being ∧ r .being .nothing

/-- GW 11, 44, 49–51. C24. The model fixes two positions with empty contents and varies a
separately supplied relation. In the text each vanishes immediately in the other. -/
theorem transitionUnderdetermined :
    ∃ v : Pole → Bool → Prop, SameContent (v .being) (v .nothing) ∧
      ∃ r s, BothWays r ∧ ¬ BothWays s := by
  let v : Pole → Bool → Prop := fun _ _ => False
  have eqv : ∀ x y, SameContent (v x) (v y) :=
    fun _ _ => (noCriterion (fun _ h => h) (fun _ h => h)).1
  exact ⟨v, eqv .being .nothing, fun x y => SameContent (v x) (v y) ∧ x ≠ y,
    fun x y => SameContent (v x) (v y) ∧ x = y,
    ⟨⟨eqv .nothing .being, by decide⟩, ⟨eqv .being .nothing, by decide⟩⟩, fun h => by cases h.1.2⟩

/-- GW 11, 48–49. Contains concerns the two determinations actually named. Omits concerns what is
explicitly asserted of them. Hegel makes this distinction between what is in the sentence and what
the form of judgment says. -/
theorem twoDeterminationsInOneJudgment :
    ∀ (J : Type) (saysIdentity namesBoth containsDistinction omitsDistinction adequateToMovement :
      J → Prop), (∀ (j : J), (namesBoth j) → (containsDistinction j)) → (∀ (j : J), (saysIdentity
      j) → (omitsDistinction j) → ¬adequateToMovement j) → (∀ (j : J), (saysIdentity j) →
      (namesBoth j) → (omitsDistinction j) → (containsDistinction j) ∧ ¬adequateToMovement j) := by
  intro J saysIdentity namesBoth containsDistinction omitsDistinction adequateToMovement both expression j same two missing
  exact ⟨both j two,expression j same missing⟩

/-- GW 11, 43, 50–51. The first premise renders the move made in reflection. What has no further
content and the indeterminacy that reflection sets against determinacy occupy different places in
the formulation. -/
theorem theDeterminationOfIndeterminacy :
    ∀ (X D : Type) (indeterminate : X → Prop) (absenceOfDetermination : D → X → Prop)
      (opposedToDetermination determinedByOpposition negative : D → Prop), (∀ (x : X),
      (indeterminate x) → (∃ (d : D), (absenceOfDetermination d x) ∧ (opposedToDetermination d)))
      → (∀ (d : D), (opposedToDetermination d) → (determinedByOpposition d)) → (∀ (d : D),
      (determinedByOpposition d) → (negative d)) → (∀ (x : X), (indeterminate x) → (∃ (d : D),
      (absenceOfDetermination d x) ∧ (determinedByOpposition d) ∧ (negative d))) := by
  intro X D indeterminate absenceOfDetermination opposedToDetermination determinedByOpposition negative reflects determines negation x h
  obtain ⟨d,a,b⟩ := reflects x h
  have c := determines d b
  exact ⟨d,a,c,negation d c⟩

/-- GW 11, 34–35, 50–51. The exclusion is drawn on the conception of an absolute beginning at
issue on pages 50 and 51. The dependence concerns the relation of reflection to what it reflects
upon. -/
theorem theNewBeginningRefersToTheFirst :
    ∀ (B : Type) (newBeginning absolute presupposed : B → Prop) (reflectsOn refersTo : B → B →
      Prop) (first reflection : B), (newBeginning reflection) → (reflectsOn reflection first) → (∀
      (x y : B), (reflectsOn x y) → (refersTo x y)) → (∀ (x y : B), (refersTo x y) → (presupposed
      y)) → (∀ (x : B), (absolute x) → (∀ (y : B), ¬refersTo x y)) → (newBeginning reflection) ∧
      (presupposed first) ∧ ¬absolute reflection := by
  intro B newBeginning absolute presupposed reflectsOn refersTo first reflection fresh looks relation assumes initial
  have r := relation reflection first looks
  exact ⟨fresh,assumes reflection first r,fun a => initial reflection a first r⟩

/-- GW 11, 52–53. The alternatives summarize the stages of Hegel’s discussion of the claim that
being is the absolute. The intermediate form being is is treated according to whether its last
word contributes anything. -/
theorem retainingTheAssertionOfBeing :
    ∀ (E : Type) (assertion differentPredicate relatedToOther tautology saysNothing bareUtterance
      spokenBySubject empiricalExistence : E → Prop), (∀ (e : E), (assertion e) →
      (differentPredicate e) ∨ (tautology e) ∨ (bareUtterance e)) → (∀ (e : E),
      (differentPredicate e) → (relatedToOther e)) → (∀ (e : E), (tautology e) → (saysNothing e))
      → (∀ (e : E), (bareUtterance e) → (spokenBySubject e)) → (∀ (e : E), (spokenBySubject e) →
      (empiricalExistence e)) → (∀ (e : E), (assertion e) → ¬relatedToOther e → ¬saysNothing e →
      (bareUtterance e) ∧ (empiricalExistence e)) := by
  intro E assertion differentPredicate relatedToOther tautology saysNothing bareUtterance spokenBySubject empiricalExistence kinds other empty says existsHere e first noOther noIdle
  have bare : bareUtterance e := by
    rcases kinds e first with d|t|b
    · exact False.elim (noOther (other e d))
    · exact False.elim (noIdle (empty e t))
    · exact b
  exact ⟨bare,existsHere e (says e bare)⟩

/-- GW 11, 53. The being ascribed to the act and the object in that act are kept apart. The second
premise states Hegel’s reading of a relation as already including unity. -/
theorem nothingAsAnObjectOfThinking :
    ∀ (A O : Type) (occurs : A → Prop) (thinks : A → O → Prop) (relatedToBeingOf distinguishedFrom
      unityInRelation : O → A → Prop) (nothing : O), (∀ (a : A) (x : O), (occurs a) → (thinks a x)
      → (relatedToBeingOf x a)) → (∀ (x : O) (a : A), (relatedToBeingOf x a) → (unityInRelation x
      a)) → (∀ (a : A), (occurs a) → (thinks a nothing) → (distinguishedFrom nothing a) →
      (distinguishedFrom nothing a) ∧ (relatedToBeingOf nothing a) ∧ (unityInRelation nothing a)) := by
  intro A O occurs thinks relatedToBeingOf distinguishedFrom unityInRelation nothing relation unity a actual thought apart
  have r := relation a nothing actual thought
  exact ⟨apart,r,unity nothing a r⟩

/-- GW 11, 49, 54. The predicates concern what the sentences express. These are not four
object-level propositions asserted together. That the conjunction leaves out the movement is
Hegel’s own assessment on page 54. -/
theorem whatTheTwoPairsOfSentencesExpress :
    ∀ (E : Type) (saysIdentity saysDifference expressesBoth expressesTheirMovement : E → Prop)
      (firstPair bothPairs becoming : E), (saysIdentity firstPair) → ¬saysDifference firstPair →
      (saysIdentity bothPairs) → (saysDifference bothPairs) → ¬expressesTheirMovement bothPairs →
      (expressesTheirMovement becoming) → (∀ (e : E), (expressesBoth e) ↔ (saysIdentity e) ∧
      (saysDifference e)) → ((saysIdentity firstPair) ∧ ¬expressesBoth firstPair) ∧ (expressesBoth
      bothPairs) ∧ ¬expressesTheirMovement bothPairs ∧ bothPairs ≠ becoming := by
  intro E saysIdentity saysDifference expressesBoth expressesTheirMovement firstPair bothPairs becoming first missing same different apart motion both
  refine ⟨⟨first, fun h => missing ((both firstPair).mp h).2⟩,(both bothPairs).mpr ⟨same,different⟩,apart,?_⟩
  intro eq
  exact apart (eq.symm ▸ motion)

/-- GW 11, 56–57. The account of belonging without separate subsistence condenses the description
of each term as vanishing in its unity with the other. -/
theorem howBothBelongToBecoming :
    ∀ (X : Type) (inUnityWith : X → X → Prop) (belongs subsistsAlone moment : X → Prop) (being
      nothing : X), (inUnityWith being nothing) → (inUnityWith nothing being) → (∀ (x y : X),
      (inUnityWith x y) → (belongs x) ∧ ¬subsistsAlone x) → (∀ (x : X), (moment x) ↔ (belongs x) ∧
      ¬subsistsAlone x) → (moment being) ∧ (moment nothing) ∧ ¬((subsistsAlone being) ∨
      (subsistsAlone nothing)) := by
  intro X inUnityWith belongs subsistsAlone moment being nothing bn nb within asMoment
  have b := within being nothing bn
  have n := within nothing being nb
  exact ⟨(asMoment being).mpr b,(asMoment nothing).mpr n,fun h => h.elim b.2 n.2⟩

/-- GW 11, 56–57. Both directions are textual premises. The further premise takes seriously the
predication that nothing itself is the transition into being and likewise for being. No second
action from outside is required. -/
theorem eachDirectionContainsItsOwnReversal :
    ∀ (X : Type) (passesInto isItselfTransitionTo : X → X → Prop) (being nothing : X), (passesInto
      being nothing) → (passesInto nothing being) → (∀ (x y : X), (passesInto x y) →
      (isItselfTransitionTo x y)) → (∃ (x : X), (passesInto being x) ∧ (isItselfTransitionTo x
      being)) ∧ (∃ (x : X), (passesInto nothing x) ∧ (isItselfTransitionTo x nothing)) := by
  intro X passesInto isItselfTransitionTo being nothing ceasing arising itself
  exact ⟨⟨nothing,ceasing,itself nothing being arising⟩,⟨being,arising,itself being nothing ceasing⟩⟩

/-- GW 11, 67–68. The interchange of roles at a common limit is a premise from the second step of
the argument on page 68. The first step gives cessation only on the side of the other. -/
theorem theOtherIsItselfSomething :
    ∀ (X L : Type) (something : X → Prop) (against : L → X → X → Prop) (endsAt : X → L → Prop), (∀
      (l : L) (x y : X), (against l x y) → (something y) → (against l y x)) → (∀ (l : L) (x y :
      X), (against l x y) → (endsAt y l)) → (∀ (l : L) (x y : X), (against l x y) → (something y)
      → (endsAt y l) ∧ (endsAt x l)) := by
  intro X L something against endsAt reciprocal stop l x y lim s
  exact ⟨stop l x y lim,stop l y x (reciprocal l x y lim s)⟩

/-- GW 11, 121, 125–126. The common unit expresses continuity in discrete magnitude. The positions
of the ones are left distinct from the units they exemplify. -/
theorem theSameUnitInTheMany :
    ∀ (U I : Type) (unitOf : I → U) (u : U), (∀ (i : I), (unitOf i) = u) → (∀ (i j : I), (unitOf
      i) = (unitOf j)) := by
  intro U I unitOf u common i j
  exact (common i).trans (common j).symm

/- 计量的合并和缩放。单位由自然数表示。 -/

def measured (unit count : Nat) := unit * count

/-- GW 11, 126, 131–132, 180–181. Measuring a sum of counts in the same unit agrees with adding
the separate totals. -/
theorem sameUnit (u a b : Nat) :
    measured u (a+b) = measured u a + measured u b :=
  Nat.mul_add u a b

/-- GW 11, 185–186. Multiplying a unit by a factor has the same effect as multiplying the count by
it. When a quantity supplies both the unit and the count, scaling both multiplies the result by
the square of that factor. -/
theorem ratios (u n k : Nat) :
    measured (u*k) n = measured u (k*n) ∧
    measured (u*k) (u*k) = measured u u * (k*k) := by
  unfold measured
  constructor
  · exact Nat.mul_assoc _ _ _
  · rw [Nat.mul_assoc u k (u*k), ← Nat.mul_assoc k u k,
        Nat.mul_comm k u, Nat.mul_assoc u k k, ← Nat.mul_assoc u u (k*k)]

/- 在可判定的有限序列中写出越过质的界限的一步。 -/

def Limit (q : X → Prop) (x y : X) := q x ∧ ¬ q y

def Knot (q : Nat → Prop) (n : Nat) := Limit q n (n+1)

/-- GW 11, 216–217. With a decidable quality present at the first index and absent at a later one,
some intervening step passes from its presence to its absence. -/
theorem aKnot (q : Nat → Prop) [DecidablePred q] (start : q 0)
    (n : Nat) (finish : ¬ q n) : ∃ k, k < n ∧ Knot q k := by
  induction n with
  | zero => exact (finish start).elim
  | succ n ih =>
    by_cases h : q n
    · exact ⟨n, Nat.lt_succ_self n, h, finish⟩
    · obtain ⟨k, lt, node⟩ := ih h
      exact ⟨k, Nat.lt_succ_of_lt lt, node⟩

/-- GW 11, 219–220. The first premise is Hegel's political example in the sphere of being. The
formula supplies neither a numerical limit nor a general comparison of constitutions. -/
theorem sameConstitutionAtAnotherExtent :
    ∀ (S C : Type) (constitution : S → C) (beyond strong disintegrates : S → Prop) (earlier
      enlarged : S), (∀ (s : S), (constitution s) = (constitution earlier) → (beyond s) →
      (disintegrates s)) → (∀ (s : S), (disintegrates s) → ¬strong s) → (strong earlier) →
      (constitution enlarged) = (constitution earlier) → (beyond enlarged) → ¬beyond earlier ∧
      (disintegrates enlarged) ∧ ¬strong enlarged ∧ earlier ≠ enlarged := by
  intro S C law beyond strong breaks earlier enlarged ruin incompatible vigor same exceeded
  have now := ruin enlarged same exceeded
  have lost := incompatible enlarged now
  exact ⟨fun h => incompatible earlier (ruin earlier rfl h) vigor,now,lost,fun h => lost (h ▸ vigor)⟩

/-- GW 11, 279–281. The same term, counterpart and respect occur in both requirements. The proof
concerns their fixed independent standing, not the disappearance of the terms or a denial of their
relation. -/
theorem exclusionOfItsOwnIndependence :
    ∀ (D R : Type) (opposed : D → D → Prop) (fixedAlone : D → R → Prop) (includes excludes : D → D
      → R → Prop), (∀ (x y : D) (r : R), (opposed x y) → (fixedAlone x r) → (includes x y r)) → (∀
      (x y : D) (r : R), (opposed x y) → (fixedAlone x r) → (excludes x y r)) → (∀ (x y : D) (r :
      R), (excludes x y r) → ¬includes x y r) → (∀ (x y : D) (r : R), (opposed x y) → ¬fixedAlone
      x r) := by
  intro D R opposed fixed includes excludes needs castsOut incompatible x y r opposition stands
  exact incompatible x y r (castsOut x y r opposition stands) (needs x y r opposition stands)

/-- GW 11, 281–282, 291. The excluded determination is the posited independence at issue in the
passage. The account of self-return and its identification with ground are substantive premises.
They do not follow from logical inconsistency alone. -/
theorem oppositionReturnsIntoGround :
    ∀ (E D : Type) (excludes positsAsItsOwn sublates : E → D → Prop) (returnsToItself ground : E →
      Prop), (∀ (e : E) (d : D), (excludes e d) → (positsAsItsOwn e d) ∧ (sublates e d)) → (∀ (e :
      E) (d : D), (positsAsItsOwn e d) → (sublates e d) → (returnsToItself e)) → (∀ (e : E),
      (returnsToItself e) → (∃ (d : D), (excludes e d)) → (ground e)) → (∀ (e : E) (d : D),
      (excludes e d) → (returnsToItself e) ∧ (ground e)) := by
  intro E D excludes sets sublates returns ground own unites identifies e d action
  obtain ⟨p,s⟩ := own e d action
  have back := unites e d p s
  exact ⟨back,identifies e back ⟨d,action⟩⟩

/-- GW 11, 304–305. Sameness of content is Hegel's diagnosis of this particular answer. The
relation of giving a ground is not identified with the symmetric relation of having the same
content. -/
theorem attractiveForceWithTheContentOfMotion :
    ∀ (D : Type) (motion attraction : D → Prop), (∀ (d : D), (motion d) → (attraction d)) → (∀ (d
      : D), (attraction d) → (motion d)) → (∀ (p : D → Prop), (∀ (d : D), (motion d) → (p d)) ↔ (∀
      (d : D), (attraction d) → (p d))) ∧ ¬(∃ (d : D), (attraction d) ∧ ¬motion d) := by
  intro D motion attraction reflected repeated
  exact ⟨fun p => ⟨fun h d a => h d (repeated d a),fun h d m => h d (reflected d m)⟩,
    fun ⟨d,a,no⟩ => no (repeated d a)⟩

/-- GW 11, 317–320. The premises articulate completeness and relevance separately. The formula
concerns how content is distributed. It does not produce the matter's form from a collection of
circumstances. -/
theorem contentDispersedAmongConditions :
    ∀ (C D : Type) (condition : C → Prop) (contains relevant : C → D → Prop) (content : D → Prop),
      (∀ (d : D), (content d) → (∃ (c : C), (condition c) ∧ (contains c d) ∧ (relevant c d))) → (∀
      (c : C) (d : D), (condition c) → (contains c d) → (relevant c d) → (content d)) → (∀ (d :
      D), (content d) ↔ (∃ (c : C), (condition c) ∧ (contains c d) ∧ (relevant c d))) ∧ (∀ (d :
      D), ¬content d → (∀ (c : C), (condition c) → (contains c d) → ¬relevant c d)) := by
  intro C D condition has relevant content all fits
  refine ⟨fun d => ⟨all d,?_⟩,fun d no c hc hd rel => no (fits c d hc hd rel)⟩
  rintro ⟨c,hc,hd,rel⟩
  exact fits c d hc hd rel

/-- GW 11, 345–346. The comparison is made at the first presentation of law as the resting content
of appearance. The movement is a feature of form, not a missing item of empirical data. -/
theorem lawWithinAppearance :
    ∀ (D : Type) (law appearance movement : D → Prop), (∀ (d : D), (law d) → (appearance d)) → (∀
      (d : D), (movement d) → (appearance d) ∧ ¬law d) → (∃ (d : D), (movement d)) → (∃ (d : D),
      (appearance d) ∧ ¬law d) ∧ (∀ (p : D → Prop), (∀ (d : D), (appearance d) → (p d)) → (∀ (d :
      D), (law d) → (p d))) := by
  intro D law appearance movement within moves given
  obtain ⟨d,h⟩ := given
  exact ⟨⟨d,moves d h⟩,fun _ p d inLaw => p d (within d inLaw)⟩

/-- GW 11, 355–357. The two content inclusions are premises distinct from mutual conditioning.
Taking the parts together already invokes the unity that the formula of equality sets out to
describe. -/
theorem wholeAndPartsConditionEachOther :
    ∀ (P D : Type) (part : P → Prop) (whole : Prop) (inWhole inPartsTogether inUnity : D → Prop),
      (whole → (∃ (p : P), (part p))) → (∀ (p : P), (part p) → whole) → (∀ (d : D), (inWhole d) →
      (inPartsTogether d)) → (∀ (d : D), (inPartsTogether d) → (inWhole d)) → (∀ (d : D),
      (inPartsTogether d) ↔ (inUnity d)) → (whole ↔ (∃ (p : P), (part p))) ∧ (∀ (d : D), (inWhole
      d) ↔ (inUnity d)) := by
  intro P D part whole inWhole inParts inUnity requires parts cover within together
  exact ⟨⟨requires,fun ⟨p,h⟩ => parts p h⟩,
    fun d => Iff.trans ⟨cover d,within d⟩ (together d)⟩

/-- GW 11, 366–368. The first characterization concerns the unity and the second the way its sides
subsist. The proof uses Hegel's own retrospective example in the remark, before the more developed
identity of inner and outer. -/
theorem theRelationAtItsBeginning :
    ∀ (R : Type) (initial mediatedByForce unityInnerOnly sidesExternal : R → Prop), (∀ (r : R),
      (initial r) → ¬mediatedByForce r) → (∀ (r : R), (initial r) → ¬mediatedByForce r →
      (unityInnerOnly r)) → (∀ (r : R), (unityInnerOnly r) → (sidesExternal r)) → (∀ (r : R),
      (initial r) → (unityInnerOnly r) ∧ (sidesExternal r)) := by
  intro R initial mediated inner external first undeveloped apart r start
  have within := undeveloped r start (first r start)
  exact ⟨within,apart r within⟩

/-- GW 11, 386–388. The rule carrying complete conditions into actuality is a premise. The
conclusion holds the conditions of this particular matter fixed and does not require sameness of
every incidental circumstance. -/
theorem actualityOfTheFullConditions :
    ∀ (I X : Type) (condition : I → Prop) (present : X → I → Prop) (actual : X → Prop) (here : X),
      (∀ (x : X), (∀ (i : I), (condition i) → (present x i)) → (actual x)) → (∀ (i : I),
      (condition i) → (present here i)) → (actual here) ∧ (∀ (y : X), (∀ (i : I), (condition i) →
      ((present here i) ↔ (present y i))) → (actual y)) := by
  intro I X condition present actual here enough full
  exact ⟨enough here full,fun y same => enough y (fun i hi => (same i hi).mp (full i hi))⟩

/-- GW 11, 388–389. Variation of an indispensable condition gives a specific reading of
contingency at the point of departure. The argument is conditional and does not deduce varying
circumstances from the mere definition of necessity. -/
theorem contingentPointOfDeparture :
    ∀ (I X : Type) (condition : I → Prop) (present : X → I → Prop) (actual : X → Prop) (here : X),
      (∀ (x : X), (∀ (i : I), (condition i) → (present x i)) → (actual x)) → (∀ (i : I),
      (condition i) → (present here i)) → (∃ (i : I), (condition i) ∧ (∀ (x : X), (actual x) →
      (present x i)) ∧ (∃ (z : X), ¬present z i)) → (∀ (y : X), (∀ (i : I), (condition i) →
      ((present here i) ↔ (present y i))) → (actual y)) ∧ (∃ (z : X), ¬actual z ∧ z ≠ here) := by
  intro I X needed hereAt actual here law full contingent
  obtain ⟨i,need,indispensable,z,missing⟩ := contingent
  have fixed := actualityOfTheFullConditions I X needed hereAt actual here law full
  exact ⟨fixed.2,⟨z,fun h => missing (indispensable z h),
    fun e => missing (e.symm ▸ full i need)⟩⟩

/-- GW 11, 398–399. The two sorts distinguish the water from its presentation as cause and effect.
The premise of identity of content is Hegel's reading of the example. -/
theorem theSameWaterAsRainAndWetness :
    ∀ (W F : Type) (water : F → W) (independent propertyOfAnother : F → Prop) (rain wetness : F),
      (water rain) = (water wetness) → (independent rain) → (propertyOfAnother wetness) → (∀ (f :
      F), (propertyOfAnother f) → ¬independent f) → rain ≠ wetness ∧ (∃ (w : W), (water rain) = w
      ∧ (water wetness) = w) ∧ (∀ (p : W → Prop), (p ((water rain))) ↔ (p ((water wetness)))) := by
  intro W F water independent property rain wet same thing adjective excludes
  have no := excludes wet adjective
  exact ⟨fun e => no (e ▸ thing),⟨water wet,same,rfl⟩,fun p => by rw [same]⟩

/-- GW 11, 406–407. The shared effect is explicit. The implication from its cancellation to
reaction directed at the first cause is Hegel's substantive premise for conditioned causality. -/
theorem reactionAgainstTheFirstCause :
    ∀ (S E : Type) (acts : S → S → E → Prop) (cancels : S → E → Prop) (reacts : S → S → Prop)
      (cause passive : S → Prop), (∀ (a b : S) (e : E), (acts a b e) → (passive b) ∧ (cancels b
      e)) → (∀ (a b : S) (e : E), (acts a b e) → (cancels b e) → (reacts b a)) → (∀ (b a : S),
      (reacts b a) → (cause b) ∧ (passive a)) → (∀ (a b : S) (e : E), (acts a b e) → (passive b) ∧
      (cause b) ∧ (reacts b a) ∧ (passive a)) := by
  intro S E acts cancels reacts cause passive effect reversal roles a b e h
  obtain ⟨recipient,removed⟩ := effect a b e h
  have back := reversal a b e h removed
  have next := roles b a back
  exact ⟨recipient,next.1,back,next.2⟩

/-! ## 《主观逻辑》中的判断、推论和理念

选言判断要求属的种已经分尽，并且各个种互相排斥。这里分列三项关系，
以下分别用它们处理从属到种、从种到属和选言推论。 -/

def Requires (p q : X → Prop) := ∀ x, p x → q x

structure Division (genus : X → Prop) (species : S → X → Prop) : Prop where
  total : ∀ x, genus x → ∃ s, species s x
  within : ∀ s x, species s x → genus x
  apart : ∀ s t x, species s x → species t x → s = t

variable {genus : X → Prop} {species : S → X → Prop}

/-- GW 12, 37–38, 80–83. In an exhaustive division with mutually exclusive species, each member of
the genus belongs to exactly one species. -/
theorem uniqueSpecies (d : Division genus species) {x : X} (g : genus x) :
    ∃ s, species s x ∧ ∀ t, species t x → t = s := by
  obtain ⟨s, h⟩ := d.total x g
  exact ⟨s, h, fun t ht => d.apart t s x ht h⟩

/-- GW 12, 68–70. This is the contrast Hegel draws in illustrating negative and negatively
infinite judgement. It concerns the stipulated acts and their relation to right. -/
theorem denialOfATitleAndOfRight :
    ∀ (A : Type) (civilDispute crime deniesClaim acknowledgesRight deniesRight : A → Prop), (∀ (a
      : A), (civilDispute a) → (deniesClaim a) ∧ (acknowledgesRight a)) → (∀ (a : A), (crime a) →
      (deniesClaim a) ∧ (deniesRight a)) → (∀ (a : A), (deniesRight a) → ¬acknowledgesRight a) →
      (∀ (a b : A), (civilDispute a) → (crime b) → (deniesClaim a) ∧ (deniesClaim b) ∧
      (acknowledgesRight a) ∧ ¬acknowledgesRight b ∧ a ≠ b) := by
  intro A civil crime denial acknowledges deniesRight title violates excludes a b dispute offence
  obtain ⟨part,right⟩ := title a dispute
  obtain ⟨also,all⟩ := violates b offence
  have no := excludes b all
  exact ⟨part,also,right,no,fun e => no (e ▸ right)⟩

/-- GW 12, 72–74. A proper name here stands for a single individual. The first clause concerns the
passage's plurality of subjects. It makes no numerical claim about the extension of a particular
judgement in formal logic. -/
theorem notSeveralCaiuses :
    ∀ (X : Type) (person : X → Prop) (caius : X), (∀ (group : X → Prop), (∀ (x : X), (group x) →
      (person x)) → (∃ (x y : X), (group x) ∧ (group y) ∧ x ≠ y) → (∃ (z : X), (group z) ∧ (person
      z) ∧ z ≠ caius)) ∧ ¬(∃ (x y : X), x = caius ∧ y = caius ∧ x ≠ y) := by
  intro X person caius
  constructor
  · intro group human several
    obtain ⟨x,y,hx,hy,ne⟩ := several
    by_cases e : x=caius
    · exact ⟨y,hy,human y hy,fun h => ne (e.trans h.symm)⟩
    · exact ⟨x,hx,human x hx,e⟩
  · rintro ⟨x,y,h,k,ne⟩
    exact ne (h.trans k.symm)

/-- GW 12, 85–88. The universal condition is one interpretation of correspondence between
constitution and concept. Extracting a defect from failure of the judgement uses classical
reasoning. Hegel gives no list of construction requirements. -/
theorem theHouseAsItOughtToBe :
    ∀ (H D : Type) (ought actual : H → D → Prop) (good : H → Prop), (∀ (h : H), (good h) ↔ (∀ (d :
      D), (ought h d) → (actual h d))) → (∀ (h : H), (¬good h ↔ (∃ (d : D), (ought h d) ∧ ¬actual
      h d))) := by
  intro H D ought actual good fits h
  constructor
  · intro no
    exact Classical.byContradiction (fun none => no ((fits h).mpr
      (fun d req => Classical.byContradiction (fun missing => none ⟨d,req,missing⟩))))
  · rintro ⟨d,req,absent⟩ yes
    exact absent ((fits h).mp yes d req)

/-- GW 12, 93–95. Given membership of an individual in a species and the predication of a property
of every member of that species, the property holds of the individual. -/
theorem firstFigure {x : X} {s : S} {q : X → Prop}
    (minor : species s x) (major : Requires (species s) q) : q x := major x minor

/-- GW 12, 99–102. This takes just the positive part of the particular conclusion. Reading some as
less than all would require the further negative determination discussed on page 73. -/
theorem oneIndividualMediatesAParticularConclusion :
    ∀ (X : Type) (b a : X → Prop) (e : X), (b e) → (a e) → (∃ (x : X), (b x) ∧ (a x)) ∧ (∃ (x :
      X), (a x) ∧ (b x)) ∧ ¬(∀ (x : X), (b x) → ¬a x) := by
  intro X b a e hb ha
  exact ⟨⟨e,hb,ha⟩,⟨e,ha,hb⟩,fun all => all e hb ha⟩

/-- GW 12, 104–105. Equality of the magnitudes of two things to the magnitude of a common third
implies equality of their magnitudes. -/
theorem quantityOnly (size : X → Nat) {x y m : X}
    (a : size x = size m) (b : size y = size m) : size x = size y := a.trans b.symm

/-- GW 12, 113–115. The mark and genus are fixed. The converse uses classical reasoning. This
makes explicit the commitment concerning further cases in Hegel's account of induction. -/
theorem inductionAndTheRemainingCases :
    ∀ (X : Type) (genus perceived mark : X → Prop), (∀ (x : X), (genus x) → (perceived x) → (mark
      x)) → ((∀ (x : X), (genus x) → (mark x)) ↔ ¬(∃ (x : X), (genus x) ∧ ¬perceived x ∧ ¬mark x)) := by
  intro X genus seen mark observed
  constructor
  · rintro all ⟨x,g,_,no⟩
    exact no (all x g)
  · intro none x gx
    exact Classical.byContradiction (fun no =>
      none ⟨x,gx,fun yes => no (observed x gx yes),no⟩)

/-- GW 12, 115–117. The existential premise gives the particular determination a generic ground.
Hegel leaves it unsettled whether habitation is due to this nature or to the particularity of
Earth. -/
theorem theEarthAsIndividualAndAsGenus :
    ∀ (X G : Type) (kind : X → G) (inhabited : X → Prop) (earth moon : X), (inhabited earth) →
      (kind earth) = (kind moon) → (∃ (ground : G → Prop), ((inhabited earth) → (ground ((kind
      earth)))) ∧ (∀ (x : X), (ground ((kind x))) → (inhabited x))) → (inhabited moon) ∧ (∀ (x :
      X), (kind x) = (kind earth) → (inhabited x)) := by
  intro X G kind inhabited earth moon h same
  rintro ⟨ground,toKind,fromKind⟩
  have k := toKind h
  exact ⟨fromKind moon (same ▸ k),fun x hx => fromKind x (hx.symm ▸ k)⟩

/-- GW 12, 81, 124–125. In an exhaustive division, a member of the genus excluded from every other
species belongs to the indicated species. A property predicated of that species then applies to
the member. -/
theorem disjunctive (d : Division genus species) {x : X} {s : S}
    [DecidableEq S] (gx : genus x) (exclude : ∀ t, t ≠ s → ¬ species t x)
    {q : X → Prop} (major : Requires (species s) q) : species s x ∧ q x := by
  obtain ⟨t, h, _⟩ := uniqueSpecies d gx
  have selected : species s x := by
    by_cases eq : t = s
    · exact eq ▸ h
    · exact (exclude t eq h).elim
  exact ⟨selected, firstFigure selected major⟩

/-! ### 机械的传达、化学过程与目的 -/

/-- GW 12, 137–139. A determination as borne by a particular object and its universal form are
recorded separately. The common form is a premise about the communication. -/
theorem communicationAndParticularization :
    ∀ (X D U : Type) (bears : X → D → Prop) (form : D → U) (communicated : X → X → D → Prop), (∀
      (x y : X) (d : D), (communicated x y d) → (bears x d)) → (∀ (x y : X) (d : D), (communicated
      x y d) → (∃ (e : D), (bears y e) ∧ (form e) = (form d))) → (∀ (x y : X) (d : D),
      (communicated x y d) → (∃ (u : U), (∃ (e : D), (bears x e) ∧ (form e) = u) ∧ (∃ (f : D),
      (bears y f) ∧ (form f) = u))) := by
  intro X D U bears form sent source reception x y d h
  obtain ⟨e,he,eq⟩ := reception x y d h
  exact ⟨form d,⟨d,source x y d h,rfl⟩,⟨e,he,eq⟩⟩

/-- GW 12, 149–151. The first premise separates retained capacity from present tension. Only the
properties Hegel assigns to the ingredients as tense are at issue. -/
theorem theIngredientsOfANeutralProduct :
    ∀ (I P D : Type) (ingredient tense canRecover : I → P → Prop) (neutral : P → Prop)
      (characteristic : D → Prop) (exhibits : I → P → D → Prop), (∀ (p : P) (i : I), (neutral p) →
      (ingredient i p) → ¬tense i p ∧ (canRecover i p)) → (∀ (i : I) (p : P) (d : D),
      (characteristic d) → (exhibits i p d) → (tense i p)) → (∀ (p : P) (i : I), (neutral p) →
      (ingredient i p) → (canRecover i p) ∧ (∀ (d : D), (characteristic d) → ¬exhibits i p d)) := by
  intro I P D ingredient tense canRecover neutral characteristic exhibits product needs p i n member
  obtain ⟨gone,able⟩ := product p i n member
  exact ⟨able,fun d hd h => gone (needs i p d hd h)⟩

/-- GW 12, 162–166. The premises read the means as an interposed object and the action as the kind
of external work described on page 166. Exposure to wear need not mean immediate consumption. -/
theorem theObjectInterposedAsAMeans :
    ∀ (P O : Type) (actsThrough : P → O → O → Prop) (determines : P → O → Prop) (actsOn : O → O →
      Prop) (exposed : O → Prop) (finiteWork : P → O → Prop), (∀ (p : P) (o : O), (finiteWork p o)
      → (∃ (m : O), m ≠ o ∧ (actsThrough p m o))) → (∀ (p : P) (m o : O), (actsThrough p m o) →
      (determines p m) ∧ (actsOn m o)) → (∀ (m o : O), (actsOn m o) → (exposed m)) → (∀ (p : P) (o
      : O), (finiteWork p o) → (∃ (m : O), m ≠ o ∧ (determines p m) ∧ (actsOn m o) ∧ (exposed m))) := by
  intro P O through determines actsOn exposed work tool mediates wear p o h
  obtain ⟨m,ne,hm⟩ := tool p o h
  obtain ⟨directed,act⟩ := mediates p m o hm
  exact ⟨m,ne,directed,act,wear m o act⟩

/-! ### 生命、认识和实践理念 -/

/-- GW 12, 187–189. The repeated argument in the production relation records individual identity
through reproduction in the sense of page 189. -/
theorem assimilationAndSelfReproduction :
    ∀ (L O : Type) (appropriates assimilates uses : L → O → Prop) (produces : L → O → L → Prop),
      (∀ (l : L) (o : O), (appropriates l o) → (assimilates l o) ∧ (uses l o)) → (∀ (l : L) (o :
      O), (assimilates l o) → (produces l o l)) → (∀ (l : L), (∃ (o : O), (appropriates l o)) → (∃
      (o : O), (appropriates l o) ∧ (uses l o) ∧ (produces l o l))) := by
  intro L O takes assimilates uses produces appropriation returns l
  rintro ⟨o,h⟩
  obtain ⟨a,m⟩ := appropriation l o h
  exact ⟨o,h,m,returns l o a⟩

/-- GW 12, 189–190. This records the doubling and reciprocity in the immediate genus relation. The
individual has another living individual for its object at this stage. -/
theorem theGenusInAnotherLivingIndividual :
    ∀ (X G : Type) (kind : X → G) (related : X → X → Prop), (∀ (x y : X), (related x y) → (kind x)
      = (kind y) ∧ x ≠ y) → (∀ (x y : X), (related x y) → (related y x)) → (∀ (x : X), (∃ (y : X),
      (related x y)) → (∃ (g : G) (y : X), (kind x) = g ∧ (kind y) = g ∧ x ≠ y ∧ (related x y) ∧
      (related y x))) := by
  intro X G kind related same reciprocal x
  rintro ⟨y,h⟩
  obtain ⟨eq,diff⟩ := same x y h
  exact ⟨kind x,y,rfl,eq.symm,diff,h,reciprocal x y h⟩

/-- GW 12, 215, 217–219. Given a division, a predicate holds throughout the genus exactly when it
holds throughout each species. -/
theorem byDivision (d : Division genus species) (p : X → Prop) :
    Requires genus p ↔ ∀ s, Requires (species s) p := by
  constructor
  · exact fun all s x hx => all x (d.within s x hx)
  · intro casesByKind x gx
    obtain ⟨s, hs, _⟩ := uniqueSpecies d gx
    exact firstFigure hs (casesByKind s)

/-- GW 12, 231–233. Here blocked represents the limiting case of impossibility on page 233. The
premise concerns a particular situation at the stage where the world is still taken as
independently given. -/
theorem theGoodAndTheWorldItPresupposes :
    ∀ (P W : Type) (valid : P → Prop) (attempt blocked carriedOut : P → W → Prop), (∀ (p : P) (w :
      W), (blocked p w) → ¬carriedOut p w) → (∀ (p : P), (valid p) → (∃ (w : W), (attempt p w) ∧
      (blocked p w)) → (∃ (w : W), (attempt p w) ∧ (valid p) ∧ ¬carriedOut p w) ∧ ¬(∀ (w : W),
      (attempt p w) → (carriedOut p w))) := by
  intro P W valid attempt blocked carriedOut prevents p h
  rintro ⟨w,act,obstacle⟩
  have unfulfilled := prevents p w obstacle
  exact ⟨⟨w,act,h,unfulfilled⟩,fun all => unfulfilled (all w act)⟩

/-- GW 12, 233–236. The first premise concerns the transformation in Hegel's argument on page 235.
The second states the return of cognition. These are claims about the result of this mediation. -/
theorem cognitionRestoredInTheResultOfAction :
    ∀ (P W : Type) (changes achievedIn knownIn : P → W → Prop) (objective : W → Prop), (∀ (p : P)
      (w : W), (changes p w) → (achievedIn p w) ∧ (objective w)) → (∀ (p : P) (w : W), (objective
      w) → (achievedIn p w) → (knownIn p w)) → (∀ (p : P), (∃ (w : W), (changes p w)) → (∃ (w :
      W), (objective w) ∧ (achievedIn p w) ∧ (knownIn p w))) := by
  intro P W changes achieved known objective transformed cognition p
  rintro ⟨w,h⟩
  obtain ⟨done,obj⟩ := transformed p w h
  exact ⟨w,obj,done,cognition p w obj done⟩

/-! ### 方法中向前的规定与对开端的奠基 -/

/-- GW 12, 249–250. The reading concerns explicit content. Retaining the beginning is a relation
to it as a moment of the result and is distinct from attributing its determinations to the result. -/
theorem enrichmentOfTheBeginningInItsResult :
    ∀ (X D : Type) (result : X → X → Prop) (content acquired : X → D → Prop) (retains : X → X →
      Prop), (∀ (a r : X), (result a r) → (retains r a)) → (∀ (a r : X), (result a r) → (∃ (d :
      D), (acquired r d) ∧ ¬content a d)) → (∀ (r : X) (d : D), (acquired r d) → (content r d)) →
      (∀ (a r : X), (result a r) → (retains r a) ∧ r ≠ a ∧ (∃ (d : D), (content r d) ∧ ¬content a
      d)) := by
  intro X D result content acquired retains keeps enriches shows a r h
  obtain ⟨d,new,missing⟩ := enriches a r h
  have now := shows r d new
  exact ⟨keeps a r h,fun same => missing (same ▸ now),d,now,missing⟩

/-- GW 12, 250–252. The backward reference is to the beginning whose ground is exhibited. The
premises are drawn from the account of determinations as reflections into self on page 251. -/
theorem furtherDeterminationAndGroundingTheBeginning :
    ∀ (X D : Type) (advance : X → D → Prop) (reflects : D → Prop) (grounds : D → X → Prop), (∀ (a
      : X) (d : D), (advance a d) → (reflects d)) → (∀ (a : X) (d : D), (advance a d) → (reflects
      d) → (grounds d a)) → (∀ (a : X), (∃ (d : D), (advance a d)) → (∃ (d : D), (advance a d) ∧
      (reflects d) ∧ (grounds d a))) := by
  intro X D advance reflects grounds inward back a
  rintro ⟨d,h⟩
  have r := inward a d h
  exact ⟨d,h,r,back a d h r⟩

end PhilosophyLean.HegelLogic

namespace PhilosophyLean.HegelEncyclopedia

open PhilosophyLean.HegelLogic

/-! ## 《哲学全书》1830 年第三版（GW 20）

按正文及作者附释给出过渡所据的各项规定。论证的范围取决于声明中的前提。
第 185 节的前提倍增另见 HegelSyllogism。第 189 节逐格说明中介，
第 575 至 577 节分别写到自然、精神和自知的理性。C16–C18 依次读 §17 和 §574、§189、§§575–577。 -/

variable {A B C X S : Type}

-- §8. 自由、精神、神属于意识的经验，感性经验不能尽其范围。
theorem experienceWider {conscious experienced sensible : X → Prop}
    (enters : Requires conscious experienced) (case : ∃ x, conscious x ∧ ¬ sensible x) :
    Difference experienced sensible := by
  obtain ⟨x, aware, notSensed⟩ := case
  exact ⟨x, enters x aware, notSensed⟩

/-- §14, GW 20, 56. Hegel connects the systematic character of science with the way concrete
truth unfolds within itself and holds itself together in unity. Reading the determination of
its own differences as part of this unfolding supplies the second premise. -/
theorem determinationsOfTheConcrete :
    ∀ (T D : Type) (concreteTruth unfolds holdsTogether : T → Prop) (difference determined : T → D
      → Prop), (∀ (t : T), (concreteTruth t) → (unfolds t) ∧ (holdsTogether t)) → (∀ (t : T),
      (unfolds t) → (∀ (d : D), (difference t d) → (determined t d))) → ∀ (t : T), (concreteTruth
      t) → (holdsTogether t) ∧ (∀ (d : D), (difference t d) → (determined t d)) := by
  intro T D concreteTruth unfolds holdsTogether difference determined whole develops t h
  exact ⟨(whole t h).2,develops t (whole t h).1⟩

/-- §§28–29, GW 20, 70–71. The omitted determination spells out Hegel's characterization of the
predicate as limited even in relation to the wealth of the representation. The claim concerns
the use of each predicate by itself. -/
theorem theLimitedContentOfAPredicate :
    ∀ (S P D : Type) (finitePredicate exhausts : P → S → Prop) (inRepresentation : S → D → Prop)
      (expresses : P → D → Prop), (∀ (p : P) (s : S), (finitePredicate p s) → (∃ (d : D),
      (inRepresentation s d) ∧ ¬expresses p d)) → (∀ (p : P) (s : S), (exhausts p s) → (∀ (d : D),
      (inRepresentation s d) → (expresses p d))) → (∀ (p : P) (s : S), (finitePredicate p s) →
      ¬exhausts p s) := by
  intro S P D finitePredicate exhausts inRepresentation expresses limited complete p s pred all
  obtain ⟨d,present,missing⟩ := limited p s pred
  exact missing (complete p s all d present)

/-- §§38–39, GW 20, 75–77. Hegel distinguishes a great multitude of similar perceptions from
universality and an observed succession from a necessary connection. The conclusion concerns the
proposed derivation of the form of a law from such perception alone. -/
theorem repeatedPerceptionsAndNecessity :
    ∀ (P : Type) (manyAlike observedSequence warrantsUniversality warrantsNecessity warrantsLaw :
      P → Prop), (∀ (p : P), (manyAlike p) → ¬warrantsUniversality p) → (∀ (p : P),
      (observedSequence p) → ¬warrantsNecessity p) → (∀ (p : P), (warrantsLaw p) →
      (warrantsUniversality p) ∧ (warrantsNecessity p)) → (∀ (p : P), (manyAlike p) ∨
      (observedSequence p) → ¬warrantsLaw p) := by
  intro P manyAlike observedSequence warrantsUniversality warrantsNecessity warrantsLaw multitude succession needs p basis law
  obtain ⟨all,necessary⟩ := needs p law
  rcases basis with alike | order
  · exact multitude p alike all
  · exact succession p order necessary

/-- §§43–44, GW 20, 80–81. The condition on the use of categories is taken from §43. The
exclusion of the absolute from what is given in perception is a separate premise stated in §44. -/
theorem theLimitOfTheUseOfCategories :
    ∀ (C O : Type) (category : C → Prop) (determines raisesToExperience : C → O → Prop)
      (givenInPerception : O → Prop) (absolute : O), (∀ (c : C) (x : O), (category c) →
      (determines c x) → (givenInPerception x)) → (∀ (c : C) (x : O), (category c) →
      (givenInPerception x) → (determines c x) → (raisesToExperience c x)) → ¬givenInPerception
      absolute → (∀ (c : C), (category c) → (∀ (x : O), (determines c x) → (raisesToExperience c
      x)) ∧ ¬determines c absolute) := by
  intro C O category determines raisesToExperience givenInPerception absolute requires objective absent c cat
  exact ⟨fun x h => objective c x cat (requires c x cat h) h,fun h => absent (requires c absolute cat h)⟩

/-- §§65–66, GW 20, 106–108. The central point of §66 is the production of this immediacy by the
mediated activity. The mediation concerns the knowledge now at hand. Both the activity and the
dependence on it are required. -/
theorem immediacyAsTheResultOfMediation :
    ∀ (K A : Type) (readilyPresent acquiredThroughMediation : K → Prop) (resultsFrom : K → A →
      Prop) (mediatedActivity : A → Prop), (∀ (k : K) (a : A), (resultsFrom k a) →
      (mediatedActivity a) → (acquiredThroughMediation k)) → (∀ (k : K), (readilyPresent k) → (∃
      (a : A), (resultsFrom k a) ∧ (mediatedActivity a)) → (readilyPresent k) ∧
      (acquiredThroughMediation k) ∧ ¬(∀ (x : K), (readilyPresent x) → ¬acquiredThroughMediation
      x)) := by
  intro K A readilyPresent acquiredThroughMediation resultsFrom mediatedActivity production k present history
  obtain ⟨a,result,activity⟩ := history
  have mediated := production k a result activity
  exact ⟨present,mediated,fun excludes => excludes k present mediated⟩

/-- §§89–90, GW 20, 128–130. The last condition is attached to the same determination. Hegel
specifies the moment of reflection in moving from determinate being to a determinate entity. -/
theorem theQualityOfDeterminateBeing :
    ∀ (X D : Type) (determinateBeing something : X → Prop) (hasImmediateDetermination quality
      reflectedIn : X → D → Prop), (∀ (x : X), (determinateBeing x) → (∃ (d : D),
      (hasImmediateDetermination x d))) → (∀ (x : X) (d : D), (hasImmediateDetermination x d) →
      (quality x d)) → (∀ (x : X) (d : D), (determinateBeing x) → (quality x d) → (reflectedIn x
      d) → (something x)) → (∀ (x : X), (determinateBeing x) → (∃ (d : D),
      (hasImmediateDetermination x d) ∧ (quality x d) ∧ ((reflectedIn x d) → (something x)))) := by
  intro X D determinateBeing something hasImmediateDetermination quality reflectedIn determined immediate reflected x h
  obtain ⟨d,present⟩ := determined x h
  have q := immediate x d present
  exact ⟨d,present,q,reflected x d h q⟩

/-- §100, GW 20, 136. The claim concerns the exclusive treatment of quantity leading to the
antinomy of divisibility in §100, remark 2. No mathematical theory of divisibility is assumed. -/
theorem theOneSidedDivisionOfSpaceAndTime :
    ∀ (Q : Type) (continuous discrete plurality commonUnit takenAsContinuousOnly
      takenAsDiscreteOnly adequate : Q → Prop), (∀ (q : Q), (continuous q) → (plurality q)) → (∀
      (q : Q), (plurality q) → (discrete q)) → (∀ (q : Q), (discrete q) → (commonUnit q)) → (∀ (q
      : Q), (commonUnit q) → (continuous q)) → (∀ (q : Q), (adequate q) → (takenAsContinuousOnly
      q) → (continuous q) ∧ ¬discrete q) → (∀ (q : Q), (adequate q) → (takenAsDiscreteOnly q) →
      (discrete q) ∧ ¬continuous q) → (∀ (q : Q), (takenAsContinuousOnly q) ∨ (takenAsDiscreteOnly
      q) → ¬adequate q) := by
  intro Q continuous discrete plurality commonUnit takenAsContinuousOnly takenAsDiscreteOnly adequate many separate unit continuity left right q h full
  have both : continuous q ↔ discrete q := ⟨fun c => separate q (many q c),fun d => continuity q (unit q d)⟩
  rcases h with c | d
  · obtain ⟨hc,hd⟩ := left q full c
    exact hd (both.mp hc)
  · obtain ⟨hd,hc⟩ := right q full d
    exact hc (both.mpr hd)

/-- §§107–109, GW 20, 141. The second premise reads the initial sense of the measureless in
§109. A change of quality is required in addition to a change of magnitude. The text supplies no
general numerical boundary. -/
theorem quantitativeAlterationAsAChangeOfQuality :
    ∀ (X Q M : Type) (quality : X → Q) (magnitude : X → M) (underRule : X → Prop) (boundQuality :
      Q) (beyondMeasure : X → X → Prop), (∀ (x : X), (underRule x) → (quality x) = boundQuality) →
      (∀ (x y : X), (underRule x) → (magnitude x) ≠ (magnitude y) → ¬underRule y → (beyondMeasure
      x y)) → (∀ (x y : X), (underRule x) → (magnitude x) ≠ (magnitude y) → (quality x) ≠ (quality
      y) → ¬underRule y ∧ (beyondMeasure x y)) := by
  intro X Q M quality magnitude underRule boundQuality beyondMeasure attached beyond x y hx quantity different
  have outside : ¬underRule y := fun hy => different ((attached x hx).trans (attached y hy).symm)
  exact ⟨outside,beyond x y hx quantity outside⟩

/-- §§119–121, GW 20, 149–152. The existential dependencies concern opposed terms, whereas
exclusion concerns a determination at one position. In §§120–121 the treatment of the two as
self-subsistent gives way to ground as the unity of identity and difference. -/
theorem eachOppositeHasItsOwnOther :
    ∀ (X : Type) (positive negative : X → Prop) (opposed : X → X → Prop), (∀ (x : X), (positive x)
      → ¬negative x) → (∀ (x : X), (positive x) → (∃ (y : X), (opposed x y) ∧ (negative y))) → (∀
      (y : X), (negative y) → (∃ (x : X), (opposed x y) ∧ (positive x))) → ((∃ (x : X), (positive
      x)) ↔ (∃ (y : X), (negative y))) ∧ (∀ (x : X), (positive x) → (∃ (y : X), (opposed x y) ∧
      (negative y) ∧ x ≠ y)) := by
  intro X positive negative opposed excludes needsNegative needsPositive
  constructor
  · constructor
    · rintro ⟨x,h⟩
      obtain ⟨y,_,n⟩ := needsNegative x h
      exact ⟨y,n⟩
    · rintro ⟨y,h⟩
      obtain ⟨x,_,p⟩ := needsPositive y h
      exact ⟨x,p⟩
  · intro x p
    obtain ⟨y,r,n⟩ := needsNegative x p
    exact ⟨y,r,n,fun e => excludes x p (e.symm ▸ n)⟩

/-- §§134–136, GW 20, 159–161. The premise takes the plurality of distinct parts in §135
seriously. The conclusion concerns something as a part, leaving open its subsistence when
considered separately as a whole. -/
theorem thePartsInTheirRelationToOneAnother :
    ∀ (X : Type) (whole : X → Prop) (partOf joins : X → X → Prop), (∀ (p w : X), (partOf p w) →
      (whole w)) → (∀ (p w : X), (partOf p w) → (∃ (q : X), (partOf q w) ∧ p ≠ q ∧ (joins p q))) →
      (∀ (p : X), (∃ (w : X), (partOf p w)) → (∃ (q w : X), (whole w) ∧ (partOf p w) ∧ (partOf q
      w) ∧ p ≠ q ∧ (joins p q))) ∧ (∀ (p : X), (∀ (q : X), ¬joins p q) → ¬(∃ (w : X), (partOf p
      w))) := by
  intro X whole partOf joins total related
  constructor
  · rintro p ⟨w,h⟩
    obtain ⟨q,k,d,j⟩ := related p w h
    exact ⟨q,w,total p w h,h,k,d,j⟩
  · rintro p alone ⟨w,h⟩
    obtain ⟨q,_,_,j⟩ := related p w h
    exact alone q j

/-- §§136–142, GW 20, 160–164. The equality of content is the step from §§137–138 to §139.
Manifestation concerns the developed relation. In §140 the corresponding outward existence in
the human example is action. -/
theorem theManifestationOfForce :
    ∀ (F E C : Type) (actualForce returns : F → Prop) (manifestation : E → F → Prop) (inner : F →
      C → Prop) (outer : E → C → Prop), (∀ (f : F), (actualForce f) → (∃ (e : E), (manifestation e
      f))) → (∀ (f : F) (e : E), (manifestation e f) → (returns f)) → (∀ (f : F) (e : E),
      (manifestation e f) → (∀ (c : C), (inner f c) ↔ (outer e c))) → (∀ (f : F), (actualForce f)
      → (returns f) ∧ (∃ (e : E), (manifestation e f) ∧ (∀ (c : C), (inner f c) ↔ (outer e c)))) ∧
      (∀ (f : F) (c : C), (actualForce f) → (inner f c) → (∃ (e : E), (manifestation e f) ∧ (outer
      e c))) := by
  intro F E C actualForce returns manifestation inner outer expressed mediation content
  constructor
  · intro f a
    obtain ⟨e,m⟩ := expressed f a
    exact ⟨mediation f e m,e,m,content f e m⟩
  · intro f c a h
    obtain ⟨e,m⟩ := expressed f a
    exact ⟨e,m,(content f e m c).mp h⟩

/-- §§146–149, GW 20, 166–169. The first premise takes activity to be actual given the complete
conditions in the necessity described in §§147–148. This is stronger than the availability of
isolated materials. The thing as initially internal is itself presupposed. -/
theorem theUseOfTheConditionsGivesTheThingExistence :
    ∀ (X C A : Type) (condition : C → X → Prop) (available : C → Prop) (atWork : A → X → Prop)
      (usesUp : A → C → Prop) (realized : X → Prop), (∀ (x : X), (∀ (c : C), (condition c x) →
      (available c)) → (∃ (a : A), (atWork a x))) → (∀ (x : X) (a : A), (atWork a x) → (∀ (c : C),
      (condition c x) → (usesUp a c))) → (∀ (x : X) (a : A), (atWork a x) → (∀ (c : C), (condition
      c x) → (usesUp a c)) → (realized x)) → (∀ (x : X), (∀ (c : C), (condition c x) → (available
      c)) → (∃ (a : A), (atWork a x) ∧ (∀ (c : C), (condition c x) → (usesUp a c))) ∧ (realized
      x)) := by
  intro X C A condition available atWork usesUp realized activity use external x all
  obtain ⟨a,h⟩ := activity x all
  have material := use x a h
  exact ⟨⟨a,h,material⟩,external x a h material⟩

/-- §§153–156, GW 20, 170–174. The premise connecting activity to reaction concerns the specific
account in §154. Both determinations apply in different respects in this interaction. -/
theorem reactingAsSubstance :
    ∀ (S : Type) (substance active passive : S → Prop) (actsOn reactsTo : S → S → Prop), (∀ (a b :
      S), (actsOn a b) → (passive b)) → (∀ (b : S), (substance b) → (active b)) → (∀ (a b : S),
      (actsOn a b) → (active b) → (reactsTo b a)) → (∀ (a b : S), (reactsTo b a) → (actsOn b a)) →
      (∀ (a b : S), (substance a) → (substance b) → (actsOn a b) → (passive b) ∧ (active b) ∧
      (reactsTo b a) ∧ (passive a) ∧ (active a)) := by
  intro S substance active passive actsOn reactsTo suffers acts reaction responds a b sa sb h
  have ab := acts b sb
  have back := reaction a b h ab
  exact ⟨suffers a b h,ab,back,suffers b a (responds a b back),acts a sa⟩

-- §§177、191. 属的诸种穷尽时，逐一排除其他各项可以定出所余的一种。
theorem judgmentByKind {g : X → Prop} {k : S → X → Prop} (d : Division g k)
    {s : S} {x : X} (gx : g x) (other : ∀ t, t ≠ s → ¬ k t x)
    [DecidableEq S] : k s x := by
  exact (disjunctive d gx other (d.within s)).1

namespace ThroughTheSystem

/-- §189. Each link is named for the pair of determinations it connects.
The orientation of a sentence is not recorded in the name of a link. -/
inductive ConceptLink where
  | EB
  | BA
  | EA

/-- The three forms in §§183, 186 and 187. -/
inductive MediatingFigure where
  | EBA
  | AEB
  | BAE

def firstPremise : MediatingFigure → ConceptLink
  | .EBA => .EB
  | .AEB => .EA
  | .BAE => .BA

def secondPremise : MediatingFigure → ConceptLink
  | .EBA => .BA
  | .AEB => .EB
  | .BAE => .EA

def mediatedLink : MediatingFigure → ConceptLink
  | .EBA => .EA
  | .AEB => .BA
  | .BAE => .EB

end ThroughTheSystem

open ThroughTheSystem

/-- §§183, 185–189, GW 20, 193–198. In E–B–A the link E–B is mediated in the third figure and
B–A in the second. The connection between two determinations is recorded without the order of
predication. The other figures have the corresponding dependencies. -/
theorem premiseMediationByAnotherFigure :
    ∀ (f g : MediatingFigure), ((mediatedLink g) = (firstPremise f) ∨ (mediatedLink g) =
      (secondPremise f)) ↔ g ≠ f := by
  intro f g
  cases f <;> cases g <;> simp [mediatedLink,firstPremise,secondPremise]

/-- §§183, 186–189, GW 20, 193, 195–198. E–B–A connects E with A, A–E–B connects A with B and
B–A–E connects B with E. Each of the three pairs occurs as the mediated link of just one
figure in this enumeration. -/
theorem identifyingTheMediatingFigure :
    ∀ (f g : MediatingFigure), (mediatedLink f) = (mediatedLink g) → f = g := by
  intro f g
  cases f <;> cases g <;> simp [mediatedLink]

/-- §§189–190, GW 20, 197–199. The premise concerns allness as described in §190. An empirical
warrant is supposed to rest on individual findings. The instances Hegel singles out are the
mortality of Gaius and the conductivity of copper. -/
theorem whatAnEmpiricalMajorPremisePresupposes :
    ∀ (X : Type) (kind ascertained : X → Prop) (warrantedMajor : Prop), (warrantedMajor → (∀ (a :
      X), (kind a) → (ascertained a))) → (∀ (x : X), (kind x) → (warrantedMajor → (ascertained x))
      ∧ (¬ascertained x → ¬warrantedMajor)) := by
  intro X kind ascertained warrantedMajor every x instanceOfKind
  have already := fun h => every h x instanceOfKind
  exact ⟨already,fun unknown h => unknown (already h)⟩

/-- §§197–198, GW 20, 206–207. The first mediation is stated in §197. In §198 Hegel gives both
the separating and the unifying aspect of the other two. The variables range over the three
determinations in absolute mechanism. The first argument is the middle. -/
theorem theThreeMiddlesOfAbsoluteMechanism :
    ∀ (O : Type) (central dependent universalGravity : O → Prop) (divides relates mediates : O → O
      → O → Prop) (absolute relative objects : O), (central absolute) → (universalGravity
      absolute) → (central relative) → (dependent relative) → (dependent objects) → (∀ (a r o :
      O), (central a) → (central r) → (dependent r) → (dependent o) → (mediates r a o)) → (∀ (a r
      o : O), (central a) → (central r) → (dependent o) → (divides o a r) ∧ (relates o a r)) → (∀
      (a r o : O), (universalGravity a) → (central r) → (dependent o) → (divides a r o) ∧ (relates
      a r o)) → (∀ (m x y : O), (divides m x y) → (relates m x y) → (mediates m x y)) → (mediates
      relative absolute objects) ∧ (mediates objects absolute relative) ∧ (mediates absolute
      relative objects) := by
  intro O central dependent universalGravity divides relates mediates absolute relative objects center gravity rel depRel depObj first second third middle
  obtain ⟨d₁,r₁⟩ := second absolute relative objects center rel depObj
  obtain ⟨d₂,r₂⟩ := third absolute relative objects gravity rel depObj
  exact ⟨first absolute relative objects center rel depRel depObj,middle objects absolute relative d₁ r₁,middle absolute relative objects d₂ r₂⟩

/-- §§200–203, GW 20, 207–208. The second premise expresses what it takes for a process to
separate the neutral product. Hegel stresses the externality of the two processes to each other
in §§202–203. -/
theorem separationIsExternalToNeutralization :
    ∀ (P O : Type) (neutralizes separates containsPrincipleOfSeparation : P → O → Prop) (neutral :
      O → Prop), (∀ (p : P) (x : O), (neutralizes p x) → (neutral x) ∧
      ¬containsPrincipleOfSeparation p x) → (∀ (q : P) (x : O), (separates q x) →
      (containsPrincipleOfSeparation q x)) → (∀ (p q : P) (x : O), (neutralizes p x) → (separates
      q x) → (neutral x) ∧ p ≠ q) := by
  intro P O neutralizes separates containsPrincipleOfSeparation neutral product division p q x h k
  obtain ⟨n,absent⟩ := product p x h
  have present := division q x k
  exact ⟨n,fun e => absent (e.symm ▸ present)⟩

/-- §§209–212, GW 20, 213–214. In §211 Hegel traces the continuing series of ends. The last
premise introduces his reading of it in §212. The object counts as merely ideal insofar as it
figures only as means or material. -/
theorem aRealizedFiniteEndIsAvailableForOtherEnds :
    ∀ (P O : Type) (finite : P → Prop) (realizedIn externallyFormed : P → O → Prop) (meansFor
      materialFor : O → P → Prop) (merelyIdeal : O → Prop), (∀ (p : P) (x : O), (finite p) →
      (realizedIn p x) → (externallyFormed p x)) → (∀ (p : P) (x : O), (externallyFormed p x) → (∃
      (q : P), p ≠ q ∧ ((meansFor x q) ∨ (materialFor x q)))) → (∀ (x : O) (q : P), ((meansFor x
      q) ∨ (materialFor x q)) → (merelyIdeal x)) → (∀ (p : P) (x : O), (finite p) → (realizedIn p
      x) → (∃ (q : P), p ≠ q ∧ ((meansFor x q) ∨ (materialFor x q)) ∧ (merelyIdeal x))) := by
  intro P O finite realizedIn externallyFormed meansFor materialFor merelyIdeal external available ideal p x f h
  obtain ⟨q,distinct,roles⟩ := available p x (external p x f h)
  exact ⟨q,distinct,roles,ideal x q roles⟩

/-- §§216–222, GW 20, 219–221. The last premise follows §218 on the unity of the members'
activities. Reproduction here means self-maintenance in the first process. The generation of a
living individual belongs to the process of the genus in §221. -/
theorem theLivingSubjectReproducesItself :
    ∀ (L M A : Type) (living : L → Prop) (memberOf : M → L → Prop) (performs : M → A → Prop)
      (belongsTo : A → L → Prop) (reproduces : L → L → Prop), (∀ (s : L), (living s) → (∃ (m : M)
      (a : A), (memberOf m s) ∧ (performs m a))) → (∀ (m : M) (a : A) (s : L), (memberOf m s) →
      (performs m a) → (belongsTo a s)) → (∀ (s : L), (living s) → (∀ (m : M) (a : A), (memberOf m
      s) → (performs m a) → (belongsTo a s)) → (reproduces s s)) → (∀ (s : L), (living s) → (∃ (m
      : M) (a : A), (memberOf m s) ∧ (performs m a) ∧ (belongsTo a s)) ∧ (reproduces s s)) := by
  intro L M A living memberOf performs belongsTo reproduces activity belongs unity s h
  obtain ⟨m,a,part,does⟩ := activity s h
  exact ⟨⟨m,a,part,does,belongs m a s part does⟩,unity s h (fun u v hu hv => belongs u v s hu hv)⟩

/-- §§223–225, 233–235, GW 20, 221–223, 227–228. The transition in §234 concerns the activity
through which the opposition itself falls away. The endlessly renewed ought describes the finite
stance from which this account departs. -/
theorem theGoodAndThePresuppositionOfKnowing :
    ∀ (A : Type) (realizesGood overcomesSubjectivity recallsObjectiveTruth practical
      theoreticalMoment unity : A → Prop), (∀ (a : A), (realizesGood a) → (practical a) ∧
      (overcomesSubjectivity a)) → (∀ (a : A), (overcomesSubjectivity a) → (recallsObjectiveTruth
      a)) → (∀ (a : A), (recallsObjectiveTruth a) → (theoreticalMoment a)) → (∀ (a : A),
      (practical a) → (theoreticalMoment a) → (unity a)) → (∀ (a : A), (realizesGood a) →
      (practical a) ∧ (theoreticalMoment a) ∧ (unity a)) := by
  intro A realizesGood overcomesSubjectivity recallsObjectiveTruth practical theoreticalMoment unity act returnTo know together a h
  obtain ⟨p,o⟩ := act a h
  have t := know a (returnTo a o)
  exact ⟨p,t,together a p t⟩

/-- §§247–249, GW 20, 237–239. The domain is the bearer of development in nature. The third
premise spells out the force of merely inward. Section 249 places the necessary sequence of the
stages in the idea, then limits the scope of existing metamorphosis. -/
theorem developmentAndExistingMetamorphosis :
    ∀ (X : Type) (metamorphosis developmentOfConcept merelyInward existingAsSuch livingIndividual
      : X → Prop), (∀ (x : X), (metamorphosis x) → (developmentOfConcept x)) → (∀ (x : X),
      (developmentOfConcept x) → (merelyInward x) ∨ (livingIndividual x)) → (∀ (x : X),
      (merelyInward x) → ¬existingAsSuch x) → (∀ (x : X), (metamorphosis x) → (existingAsSuch x) →
      (livingIndividual x)) := by
  intro X metamorphosis developmentOfConcept merelyInward existingAsSuch livingIndividual development forms inward x change existsAsSuch
  rcases forms x (development x change) with hidden | alive
  · exact False.elim (inward x hidden existsAsSuch)
  · exact alive

/-- §§258–261, GW 20, 247, 249, 251–252. The second premise is the passage from one place to
another in §261. The formula concerns place within Hegel's conceptual development and supplies
no kinematical law of a moving body. -/
theorem thePlaceAsASpatialNow :
    ∀ (P : Type) (place spatialNow vanishes : P → Prop) (renewedAt motion : P → P → Prop), (∀ (p :
      P), (place p) → (spatialNow p)) → (∀ (p : P), (spatialNow p) → (vanishes p) ∧ (∃ (q : P),
      (place q) ∧ p ≠ q ∧ (renewedAt p q))) → (∀ (p q : P), (vanishes p) → (renewedAt p q) →
      (motion p q)) → (∀ (p : P), (place p) → (∃ (q : P), p ≠ q ∧ (spatialNow q) ∧ (motion p q))) := by
  intro P place spatialNow vanishes renewedAt motion temporal passes movement p h
  obtain ⟨gone,q,there,diff,new⟩ := passes p (temporal p h)
  exact ⟨q,diff,temporal q there,movement p q gone new⟩

/-- §§263–265, GW 20, 256–258. The two grounds concern mass and bodily individuality
respectively. The common motion here is the moment of communication of motion, with no
assumption about velocities after impact. -/
theorem communicationOfMotionAndResistance :
    ∀ (B : Type) (individualBody : B → Prop) (inMovingContact onlyMassDifference momentaryWhole
      commonMotion resists : B → B → Prop), (∀ (a b : B), (inMovingContact a b) →
      (onlyMassDifference a b) ∧ (individualBody a) ∧ (individualBody b)) → (∀ (a b : B),
      (inMovingContact a b) → (onlyMassDifference a b) → (momentaryWhole a b)) → (∀ (a b : B),
      (momentaryWhole a b) → (commonMotion a b)) → (∀ (a b : B), (inMovingContact a b) →
      (individualBody a) → (individualBody b) → (resists a b) ∧ (resists b a)) → (∀ (a b : B),
      (inMovingContact a b) → (momentaryWhole a b) ∧ (commonMotion a b) ∧ (resists a b) ∧ (resists
      b a)) := by
  intro B individualBody inMovingContact onlyMassDifference momentaryWhole commonMotion resists bodies join share oppose a b h
  obtain ⟨quantity,one,other⟩ := bodies a b h
  have whole := join a b h quantity
  exact ⟨whole,share a b whole,oppose a b h one other⟩

def FallLaw (distance : Nat → Nat) (c : Nat) := ∀ t, distance t = c * (t*t)

-- §§267–268　落体｜从路程与时间平方成比例，推出时间扩大 k 倍时路程扩大 k² 倍。
theorem fallScaling {d : Nat → Nat} {c : Nat} (law : FallLaw d c) (t k : Nat) :
    d (t*k) = d t * (k*k) := by
  rw [law, law]
  have square : t*k*(t*k) = t*t*(k*k) := (ratios t 0 k).2
  rw [square, Nat.mul_assoc c (t*t) (k*k)]

-- §270. 距离与周期分别乘 k² 和 k³ 时，两边同乘 k⁶。
theorem orbitScaling (d t c k : Nat) (law : d*d*d = c*(t*t)) :
    (d*(k*k))*(d*(k*k))*(d*(k*k)) = c*((t*(k*k*k))*(t*(k*k*k))) := by
  calc
    _ = (d*d*d)*((k*k*k)*(k*k*k)) := by
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ = _ := by
      rw [law]
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- §293 的重量与体积比。用交叉乘积比较两个正体积的样本。 -/
def EqualDensity (w v u z : Nat) := 0 < v ∧ 0 < z ∧ w*z = u*v

-- §§290–294　比重｜重量与体积按同一正数放大，两个样本保持相等的比重。
theorem densityScaling (w : Nat) {v k : Nat} (hv : 0 < v) (hk : 0 < k) :
    EqualDensity w v (w*k) (v*k) := by
  refine ⟨hv, Nat.mul_pos hv hk, ?_⟩
  simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

-- §§293、303. 正重量保持不变而体积增加时，前后的比重不能相等。
theorem expansionAltersDensity {w v z : Nat} (hw : 0 < w) (expand : v < z) :
    ¬ EqualDensity w v w z :=
  fun same => (Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left expand hw)) same.2.2.symm

/-- §§202–203, 329, 335–337, GW 20, 208, 329–330, 342–345. The second premise specializes the
account of self-renewal to the proposed endpoint. It addresses the finite particular process as
such. Section 336 then reconsiders the whole process in which the presupposed conditions
themselves become products. -/
theorem theChemicalProcessAndSelfRenewal :
    ∀ (P B : Type) (finiteChemical organic : P → Prop) (neutralProduct resumesIn : P → B → Prop),
      (∀ (p : P), (finiteChemical p) → (∃ (b : B), (neutralProduct p b) ∧ ¬resumesIn p b)) → (∀ (p
      : P), (organic p) → (∀ (b : B), (neutralProduct p b) → (resumesIn p b))) → (∀ (p : P),
      (finiteChemical p) → ¬organic p) := by
  intro P B finiteChemical organic neutralProduct resumesIn extinguished restores p h living
  obtain ⟨b,n,cold⟩ := extinguished p h
  exact cold (restores p living b n)

/-- §§337–342, GW 20, 344–347. Immediate shape refers to the geological organism in §338.
Section 342 describes the powers of this nature as condition, stimulus and material of the
living organism's process. -/
theorem theEarthAsPresuppositionOfLivingActivity :
    ∀ (X : Type) (living selfMediating immediateShape : X → Prop) (presupposes drawsMaterialFrom :
      X → X → Prop) (earth subject : X), (immediateShape earth) → (living subject) → (∀ (x : X),
      (living x) → (selfMediating x)) → (∀ (x : X), (immediateShape x) → ¬selfMediating x) → (∀ (s
      : X), (living s) → (presupposes s earth) ∧ (drawsMaterialFrom s earth)) → (presupposes
      subject earth) ∧ (drawsMaterialFrom subject earth) ∧ ¬living earth ∧ subject ≠ earth := by
  intro X living selfMediating immediateShape presupposes drawsMaterialFrom earth subject ground alive process direct needs
  obtain ⟨p,m⟩ := needs subject alive
  have absent : ¬living earth := fun h => direct earth ground (process earth h)
  exact ⟨p,m,absent,fun e => absent (e ▸ alive)⟩

/-- §§343–344, GW 20, 348–349. The double status of the bud comes from §343. Section 344
connects the formation of the individual with the process of its genus. Survival after physical
detachment is not a premise. -/
theorem theBudIsAlsoAWholePlant :
    ∀ (P : Type) (plant developingBud : P → Prop) (partOf producedByGrowthOf : P → P → Prop)
      (producesIndividuals : P → Prop), (∀ (b p : P), (developingBud b) → (partOf b p) → (plant p)
      → (plant b) ∧ (producedByGrowthOf b p)) → (∀ (b p : P), (plant b) → (producedByGrowthOf b p)
      → (producesIndividuals p)) → (∀ (p : P), (plant p) → (∃ (b : P), (developingBud b) ∧ (partOf
      b p)) → (∃ (b : P), (partOf b p) ∧ (plant b) ∧ (producedByGrowthOf b p)) ∧
      (producesIndividuals p)) := by
  intro P plant developingBud partOf producedByGrowthOf producesIndividuals bud reproduction p h hasBud
  obtain ⟨b,g,k⟩ := hasBud
  obtain ⟨whole,grown⟩ := bud b p g k h
  exact ⟨⟨b,k,whole,grown⟩,reproduction b p whole grown⟩

/-- §§359–362, 366, GW 20, 358–362, 365–366. The inadequacy concerns the scope of this
particular realization. The link from that inadequacy to recurrent need is taken from §362.
Section 366 describes the animal's production of itself in this process as self-maintenance. -/
theorem needReturnsAfterParticularSatisfaction :
    ∀ (A S : Type) (satisfaction hereAndNow fallsShort : A → S → Prop) (need : A → S → Prop)
      (after : S → S → Prop), (∀ (a : A) (s : S), (satisfaction a s) → (hereAndNow a s)) → (∀ (a :
      A) (s : S), (hereAndNow a s) → (fallsShort a s)) → (∀ (a : A) (s : S), (satisfaction a s) →
      (fallsShort a s) → (∃ (t : S), (after t s) ∧ (need a t))) → (∀ (a : A) (s : S),
      (satisfaction a s) → (fallsShort a s) ∧ (∃ (t : S), (after t s) ∧ (need a t))) := by
  intro A S satisfaction hereAndNow fallsShort need after particular limited recurrent a s h
  have partialFit := limited a s (particular a s h)
  exact ⟨partialFit,recurrent a s h partialFit⟩

/-- §§367, 369–370, GW 20, 366, 369–370. The proof tracks one relation of offspring to parent.
Hegel calls the recurrence of immediate individuality in reproduction a bad infinity and adds
the qualification concerning individuals with no higher determination. -/
theorem theGenusInTheOffspring :
    ∀ (I G : Type) (offspringOf : I → I → Prop) (belongsTo : I → G → Prop) (immediateIndividual
      perishable : I → Prop), (∀ (p c : I) (g : G), (offspringOf c p) → (belongsTo p g) →
      (belongsTo c g) ∧ c ≠ p ∧ (immediateIndividual c)) → (∀ (c : I), (immediateIndividual c) →
      (perishable c)) → (∀ (p c : I) (g : G), (belongsTo p g) → (offspringOf c p) → (∃ (i : I), i
      ≠ p ∧ (belongsTo i g) ∧ (perishable i))) ∧ (∀ (p c : I) (g : G), (belongsTo p g) →
      (offspringOf c p) → (belongsTo c g) ∧ (perishable c)) := by
  intro I G offspringOf belongsTo immediateIndividual perishable generation finite
  constructor
  · intro p c g h born
    obtain ⟨same,diff,one⟩ := generation p c g born h
    exact ⟨c,diff,same,finite c one⟩
  · intro p c g h born
    obtain ⟨same,_,one⟩ := generation p c g born h
    exact ⟨same,finite c one⟩

/-- §§409–410, GW 20, 414–417. Not being absorbed is compatible with still feeling an affection,
as the example of cold makes clear. Openness is the freedom gained in relation to this
determination in §410. -/
theorem habitLeavesRoomForFurtherActivity :
    ∀ (S D : Type) (habitual possessed absorbs openToFurtherActivity : S → D → Prop), (∀ (s : S)
      (d : D), (habitual s d) → (possessed s d) ∧ ¬absorbs s d) → (∀ (s : S) (d : D), (possessed s
      d) → ¬absorbs s d → (openToFurtherActivity s d)) → (∀ (s : S) (d : D), (habitual s d) →
      (possessed s d) ∧ (openToFurtherActivity s d)) := by
  intro S D habitual possessed absorbs openToFurtherActivity secondNature available s d h
  obtain ⟨owns,free⟩ := secondNature s d h
  exact ⟨owns,available s d owns free⟩

/-- §§410–412, GW 20, 418–421. The two clauses follow the main text and the qualification in the
remark. Hegel calls language a more adequate expression of spirit after describing bodily
expression as its first appearance. -/
theorem theBodyAsTheSoulsFirstSign :
    ∀ (B : Type) (appropriatedBody naturalShape signOfSoul indefiniteSign
      expressesSpiritAsUniversal : B → Prop), (∀ (b : B), (appropriatedBody b) → (signOfSoul b) ∧
      (naturalShape b)) → (∀ (b : B), (signOfSoul b) → (naturalShape b) → (indefiniteSign b)) → (∀
      (b : B), (indefiniteSign b) → ¬expressesSpiritAsUniversal b) → (∀ (b : B), (appropriatedBody
      b) → (signOfSoul b) ∧ ¬expressesSpiritAsUniversal b) := by
  intro B appropriatedBody naturalShape signOfSoul indefiniteSign expressesSpiritAsUniversal body immediate limited b h
  obtain ⟨sign,nature⟩ := body b h
  exact ⟨sign,limited b (immediate b sign nature)⟩

/-- §§420–423, GW 20, 425–427. The domain is the appearance grasped by understanding in §422.
The content retained is its internal difference. Section 423 finds the necessity of the law in
the presence of one determination within the other. -/
theorem theInnerDifferenceOfTheLaw :
    ∀ (A D : Type) (variesInto : A → A → Prop) (contains innerDifference belongsToLaw : A → D →
      Prop), (∀ (a : A), (∃ (d : D), (innerDifference a d))) → (∀ (a : A) (d : D),
      (innerDifference a d) → (contains a d) ∧ (belongsToLaw a d)) → (∀ (a b : A) (d : D),
      (variesInto a b) → (innerDifference a d) → (innerDifference b d)) → (∀ (a b : A),
      (variesInto a b) → (∃ (d : D), (contains a d) ∧ (contains b d) ∧ (belongsToLaw a d) ∧
      (belongsToLaw b d))) := by
  intro A D variesInto contains innerDifference belongsToLaw has law constant a b h
  obtain ⟨d,i⟩ := has a
  obtain ⟨x,u⟩ := law a d i
  obtain ⟨y,v⟩ := law b d (constant a b d h i)
  exact ⟨d,x,y,u,v⟩

/-- 承认者的活动须以其有生命为条件。把双方各自承认对方记为互认。
§436 的「知道自己被承认」还需要自知层次，以下不把事实与自知等同。 -/
def Mutual (recognizes : X → X → Prop) (x y : X) :=
  recognizes x y ∧ recognizes y x

-- §432. 一方死亡使相互承认失去必要条件。
theorem deathBlocksRecognition {alive : X → Prop} {r : X → X → Prop}
    (livingSubject : ∀ a b, r a b → alive a) {x y : X} (lost : ¬ alive y) :
    ¬ Mutual r x y := fun h => lost (livingSubject y x h.2)

/-- §§432–434, GW 20, 431–432. One-sided recognition belongs to the account of submission in
§433. The last two premises follow §434, where preservation of the servant's life bears on
provision for needs. -/
theorem theOneSidedOutcomeOfTheStruggle :
    ∀ (S : Type) (yieldsTo recognizes serves mustPreserve commonCare : S → S → Prop) (remainsAlive
      : S → Prop), (∀ (a b : S), (yieldsTo a b) → (remainsAlive a) ∧ (recognizes a b) ∧
      ¬recognizes b a ∧ (serves a b)) → (∀ (a b : S), (serves a b) → (mustPreserve b a)) → (∀ (a b
      : S), (serves a b) → (mustPreserve b a) → (commonCare a b)) → (∀ (a b : S), (yieldsTo a b) →
      (remainsAlive a) ∧ (recognizes a b) ∧ ¬recognizes b a ∧ (mustPreserve b a) ∧ (commonCare a
      b)) := by
  intro S yieldsTo recognizes serves mustPreserve commonCare remainsAlive submit preserve care a b h
  obtain ⟨alive,one,unequal,service⟩ := submit a b h
  have needed := preserve a b service
  exact ⟨alive,one,unequal,needed,care a b service needed⟩

/-- §§451–455, GW 20, 445–449. The premises follow the distinction between Eigentum and Besitz
in §454. Subsumption is a separate premise. The last step anticipates the activity of
reproductive imagination in §455. -/
theorem theImageAndTheReturnedIntuition :
    ∀ (I V C : Type) (image : I → C → Prop) (intuits : V → C → Prop) (retained atDisposal
      reproducible : I → Prop) (subsumed recognizes confirms : V → I → Prop), (∀ (i : I) (v : V)
      (c : C), (retained i) → (image i c) → (intuits v c) → (subsumed v i) → (recognizes v i) ∧
      (confirms v i)) → (∀ (i : I) (v : V), (retained i) → (confirms v i) → (atDisposal i)) → (∀
      (i : I), (atDisposal i) → (reproducible i)) → (∀ (i : I), (retained i) → (∃ (c : C) (v : V),
      (image i c) ∧ (intuits v c) ∧ (subsumed v i)) → (∃ (v : V) (c : C), (recognizes v i) ∧
      (confirms v i) ∧ (image i c) ∧ (intuits v c)) ∧ (atDisposal i) ∧ (reproducible i)) := by
  intro I V C image intuits retained atDisposal reproducible subsumed recognizes confirms recollect possession reproduce i kept present
  obtain ⟨c,v,stored,seen,taken⟩ := present
  obtain ⟨known,verified⟩ := recollect i v c kept stored seen taken
  have ready := possession i v kept verified
  exact ⟨⟨v,c,known,verified,stored,seen⟩,ready,reproduce i ready⟩

/-- §§460–464, GW 20, 459–463. The name is taken as understood, as in Hegel's example of the
lion. The relation refers to a given learned connection and places no uniqueness condition on
the names in a language. -/
theorem theNameAsAnImagelessRepresentation :
    ∀ (N C : Type) (retains lastingConnection knowsContentByName : N → C → Prop) (recallsName : C
      → N → Prop) (requiresImage : N → C → Prop), (∀ (n : N) (c : C), (retains n c) →
      (lastingConnection n c)) → (∀ (n : N) (c : C), (lastingConnection n c) → (knowsContentByName
      n c) ∧ (recallsName c n)) → (∀ (n : N) (c : C), (knowsContentByName n c) → ¬requiresImage n
      c) → (∀ (n : N) (c : C), (retains n c) → (knowsContentByName n c) ∧ (recallsName c n) ∧
      ¬requiresImage n c) := by
  intro N C retains lastingConnection knowsContentByName recallsName requiresImage memory reproduce withoutImage n c h
  obtain ⟨knows,recalls⟩ := reproduce n c (memory n c h)
  exact ⟨knows,recalls,withoutImage n c knows⟩

/-- §§472–473, 475, GW 20, 469–470, 472–473. What is merely found may meet a need. The
restrictive condition concerns satisfaction of the will as self-determination, the point of
§473. -/
theorem willingTheAgreementOfPurposeAndExistence :
    ∀ (W E : Type) (satisfiedAsWill merelyFound broughtAbout inAgreement : W → E → Prop), (∀ (w :
      W) (e : E), (satisfiedAsWill w e) → (broughtAbout w e)) → (∀ (w : W) (e : E), (broughtAbout
      w e) → (inAgreement w e)) → (∀ (w : W) (e : E), (merelyFound w e) → ¬broughtAbout w e) → (∀
      (w : W) (e : E), (satisfiedAsWill w e) → (inAgreement w e) ∧ ¬merelyFound w e) ∧ (∀ (w : W)
      (e : E), (merelyFound w e) → ¬satisfiedAsWill w e) := by
  intro W E satisfiedAsWill merelyFound broughtAbout inAgreement selfDetermined achieves found
  constructor
  · intro w e h
    have act := selfDetermined w e h
    exact ⟨achieves w e act,fun f => found w e f act⟩
  · exact fun w e f h => found w e f (selfDetermined w e h)

/-- §§468, 480–484, GW 20, 465, 475–476, 478–479. The final premise concerns the purpose of the
will in §§483–484. The conclusion concerns its aim. The actual world of freedom requires the
determinations of objective spirit. -/
theorem freedomAsTheWillsOwnKnownEnd :
    ∀ (W : Type) (freedomAsEnd knowsFreedom theoretical practical aimsAtObjectiveWorld : W →
      Prop), (∀ (w : W), (freedomAsEnd w) → (knowsFreedom w)) → (∀ (w : W), (knowsFreedom w) →
      (theoretical w)) → (∀ (w : W), (freedomAsEnd w) → (practical w)) → (∀ (w : W), (practical w)
      → (freedomAsEnd w) → (aimsAtObjectiveWorld w)) → (∀ (w : W), (freedomAsEnd w) → (theoretical
      w) ∧ (practical w) ∧ (aimsAtObjectiveWorld w)) := by
  intro W freedomAsEnd knowsFreedom theoretical practical aimsAtObjectiveWorld concept knows willing objectivity w h
  have p := willing w h
  exact ⟨knows w (concept w h),p,objectivity w p h⟩

/-- §486, GW 20, 479–481. The premises identify the substantive content under each description.
Hegel's examples indicate the mediation by which the exercise of rights returns to those who
have discharged their duties. -/
theorem oneContentAsRightAndDuty :
    ∀ (P C : Type) (right duty freedomIn : P → C → Prop), (∀ (p : P) (c : C), (right p c) ↔
      (freedomIn p c)) → (∀ (p : P) (c : C), (duty p c) ↔ (freedomIn p c)) → (∀ (p : P), (∀ (c :
      C), (right p c) ↔ (duty p c)) ∧ (¬(∃ (c : C), (right p c)) ↔ ¬(∃ (c : C), (duty p c)))) := by
  intro P C right duty freedomIn existsAs toBeRealized p
  have same (c : C) := (existsAs p c).trans (toBeRealized p c).symm
  refine ⟨same,?_,?_⟩
  · rintro none ⟨c,h⟩
    exact none ⟨c,(same c).mpr h⟩
  · rintro none ⟨c,h⟩
    exact none ⟨c,(same c).mp h⟩

/-- §§489–492, GW 20, 482–483. The subject is transfer by contract. The premises distinguish
relinquishing from acquiring, each related to the same object. -/
theorem twoWillsInTheTransferOfProperty :
    ∀ (P X : Type) (transfer : P → P → X → Prop) (withdraws takesIn willsRelease willsAcquisition
      : P → X → Prop), (∀ (p q : P) (x : X), (transfer p q x) → (withdraws p x) ∧ (takesIn q x)) →
      (∀ (p : P) (x : X), (withdraws p x) → (willsRelease p x)) → (∀ (q : P) (x : X), (takesIn q
      x) → (willsAcquisition q x)) → (∀ (p q : P) (x : X), (transfer p q x) → (willsRelease p x) ∧
      (willsAcquisition q x)) := by
  intro P X transfer withdraws takesIn willsRelease willsAcquisition change out into p q x t
  obtain ⟨a,b⟩ := change p q x t
  exact ⟨out p x a,into q x b⟩

/-- §493, GW 20, 483–484. Priority as a ground is taken to be transitive and irreflexive. The
final premise is the supposition Hegel rejects in §493. The text also mentions infinite division
of the thing, labour and time. -/
theorem theRegressOfPerformanceAsGround :
    ∀ (E : Type) (before : E → E → Prop) (valid performance : E → Prop), (∀ (a : E), ¬before a a)
      → (∀ (a b c : E), (before a b) → (before b c) → (before a c)) → (∀ (e : E), (performance e)
      → (∃ (v : E), (before v e) ∧ (valid v))) → (∀ (v : E), (valid v) → (∃ (e : E), (before e v)
      ∧ (performance e))) → (∀ (e : E), (performance e) → (∃ (x : E), (performance x) ∧ (before x
      e) ∧ x ≠ e)) ∧ ¬(∃ (e : E), (performance e) ∧ (∀ (x : E), (performance x) → ¬before x e)) := by
  intro E before valid performance strict trans performanceNeeds validityNeeds
  have step : ∀ e, performance e → ∃ x, performance x ∧ before x e ∧ x ≠ e := by
    intro e he
    obtain ⟨v,vEarlier,hv⟩ := performanceNeeds e he
    obtain ⟨x,xEarlier,hx⟩ := validityNeeds v hv
    have prior := trans x v e xEarlier vEarlier
    refine ⟨x,hx,prior,?_⟩
    intro eq
    subst x
    exact strict e prior
  refine ⟨step,?_⟩
  rintro ⟨e,he,first⟩
  obtain ⟨x,hx,prior,_⟩ := step e he
  exact first x hx prior

/-- §§497–499, GW 20, 485–486. Respecting the content means affirming right in itself, even
where its application is disputed. Crime is used here in the restricted sense of §499. -/
theorem appearanceAndContentInFraud :
    ∀ (A : Type) (willsSemblance acknowledgesForm respectsContent innocentWrong crime : A → Prop),
      (∀ (a : A), (willsSemblance a) → (acknowledgesForm a) ∧ ¬respectsContent a) → (∀ (a : A),
      (innocentWrong a) → (respectsContent a)) → (∀ (a : A), (crime a) → ¬acknowledgesForm a) → (∀
      (a : A), (willsSemblance a) → (acknowledgesForm a) ∧ ¬respectsContent a ∧ ¬innocentWrong a ∧
      ¬crime a) := by
  intro A willsSemblance acknowledgesForm respectsContent innocentWrong crime fraud unintentional violent a h
  obtain ⟨form,denial⟩ := fraud a h
  exact ⟨form,denial,fun i => denial (unintentional a i),fun c => violent a c form⟩

/-- §§503–505, GW 20, 488–491. These predicates concern the immediate purpose in §504. The
essential determination of the act as a whole comes under intention in §505. -/
theorem theDeedAndWhatTheAgentAcknowledges :
    ∀ (E : Type) (broughtAbout deed acknowledged known willed : E → Prop), (∀ (e : E),
      (broughtAbout e) → (deed e)) → (∀ (e : E), (acknowledged e) → (known e) ∧ (willed e)) → (∀
      (e : E), (broughtAbout e) → (¬known e ∨ ¬willed e) → (deed e) ∧ ¬acknowledged e) := by
  intro E broughtAbout deed acknowledged known willed effects own e caused lacks
  refine ⟨effects e caused, fun h => ?_⟩
  obtain ⟨k,w⟩ := own e h
  exact lacks.elim (fun no => no k) (fun no => no w)

/-- §508, GW 20, 492. The quantifiers over resolutions concern the collision in §508. The
premise about absolute validity explicates what the exclusion undoes at this stage of morality. -/
theorem dutyExcludedInAResolution :
    ∀ (D A : Type) (duty : D → Prop) (resolution : A → Prop) (takesUp : A → D → Prop) (absolute :
      D → Prop), (∀ (d : D) (a : A), (absolute d) → (resolution a) → (takesUp a d)) → (∀ (a : A),
      (resolution a) → (∃ (d : D), (duty d) ∧ ¬takesUp a d)) → (∀ (a : A), (resolution a) → (∃ (d
      : D), (duty d) ∧ ¬takesUp a d ∧ ¬absolute d)) := by
  intro D A duty resolution takesUp absolute must excludes a r
  obtain ⟨d,h,out⟩ := excludes a r
  exact ⟨d,h,out,fun v => out (must d a v r)⟩

/-- §§521–522, GW 20, 497–498. The premise concerns education that has reached its end. The last
predicate records a vocation in Hegel's account, not the eventual establishment of a household. -/
theorem educationAndLeavingTheFamily :
    ∀ (P F : Type) (raisedToIndependence leaves : P → F → Prop) (independent calledToFoundAFamily
      : P → Prop), (∀ (p : P) (f : F), (raisedToIndependence p f) → (independent p)) → (∀ (p : P)
      (f : F), (raisedToIndependence p f) → (independent p) → (leaves p f)) → (∀ (p : P) (f : F),
      (independent p) → (leaves p f) → (calledToFoundAFamily p)) → (∀ (p : P) (f : F),
      (raisedToIndependence p f) → (leaves p f) ∧ (calledToFoundAFamily p)) := by
  intro P F raisedToIndependence leaves independent calledToFoundAFamily birth exit vocation p f h
  have i := birth p f h
  have l := exit p f h i
  exact ⟨l,vocation p f i l⟩

/-- §§525–526, GW 20, 499. The last predicate concerns the possibility of replacing this labour.
All causal premises belong to Hegel's account of the historical forms of labour he discusses. -/
theorem theNarrowingOfSkillInDividedLabour :
    ∀ (A : Type) (abstractLabour uniform singleSkill higherOutput dependence mechanical
      replaceable : A → Prop), (∀ (a : A), (abstractLabour a) → (uniform a) ∧ (singleSkill a)) →
      (∀ (a : A), (uniform a) → (higherOutput a)) → (∀ (a : A), (singleSkill a) → (dependence a) ∧
      (mechanical a)) → (∀ (a : A), (mechanical a) → (replaceable a)) → (∀ (a : A),
      (abstractLabour a) → (higherOutput a) ∧ (dependence a) ∧ (replaceable a)) := by
  intro A abstractLabour uniform singleSkill higherOutput dependence mechanical replaceable division ease limit machine a h
  obtain ⟨u,s⟩ := division a h
  obtain ⟨d,m⟩ := limit a s
  exact ⟨ease a u,d,machine a m⟩

/-- §§530–531, GW 20, 503–505. The divergence is conditional. It is limited to the evidence
available in the proceeding. Section 531 speaks of a possible difference between right in itself
and provable right. -/
theorem rightInItselfAndThePossibilityOfProof :
    ∀ (C E : Type) (rightInItself establishedInCourt : C → Prop) (available proves : E → C →
      Prop), (∀ (c : C), (establishedInCourt c) → (∃ (e : E), (available e c) ∧ (proves e c))) →
      (∀ (c : C), (rightInItself c) → (∀ (e : E), (available e c) → ¬proves e c) → (rightInItself
      c) ∧ ¬establishedInCourt c) := by
  intro C E rightInItself establishedInCourt available proves proof c valid none
  refine ⟨valid,fun h => ?_⟩
  obtain ⟨e,a,p⟩ := proof c h
  exact none e a p

/-- §§532–534, GW 20, 505–507. Hegel calls the purpose relatively universal. The premises
describe the corporation in this function and refer to the specific branch of activity in which
its members are engaged. -/
theorem securityThroughTheCorporation :
    ∀ (P B E : Type) (member securedBy : P → B → Prop) (commonAim : B → E → Prop) (actsFor : P → E
      → Prop) (beyondPrivate : P → Prop), (∀ (p : P) (b : B), (member p b) → (securedBy p b) ∧ (∃
      (e : E), (commonAim b e) ∧ (actsFor p e))) → (∀ (p : P) (b : B) (e : E), (member p b) →
      (commonAim b e) → (actsFor p e) → (beyondPrivate p)) → (∀ (p : P) (b : B), (member p b) →
      (securedBy p b) ∧ (beyondPrivate p) ∧ (∃ (e : E), (commonAim b e) ∧ (actsFor p e))) := by
  intro P B E member securedBy commonAim actsFor beyondPrivate role serves p b h
  obtain ⟨secured,e,goal,act⟩ := role p b h
  exact ⟨secured,serves p b e h goal act,e,goal,act⟩

/-- §§539–540, GW 20, 509, 513–514. The function gives each people its own principles taken
together. Consciousness is the definite self-consciousness of the spirit of a people in §540.
Both directions express presupposition. -/
theorem constitutionalLifeAndConsciousPrinciples :
    ∀ (P C R : Type) (constitutionOf : C → P → Prop) (principlesOf : P → R) (consciousOf : P → R →
      Prop) (embodiedIn : R → C → Prop), (∀ (p : P) (c : C), (constitutionOf c p) → (consciousOf p
      ((principlesOf p)))) → (∀ (p : P), (consciousOf p ((principlesOf p))) → (∃ (c : C),
      (constitutionOf c p) ∧ (embodiedIn ((principlesOf p)) c))) → (∀ (p : P), ((consciousOf p
      ((principlesOf p))) ↔ (∃ (c : C), (constitutionOf c p))) ∧ ((∃ (c : C), (constitutionOf c
      p)) → (∃ (c : C), (constitutionOf c p) ∧ (embodiedIn ((principlesOf p)) c)))) := by
  intro P C R constitutionOf principlesOf consciousOf embodiedIn requires actual p
  have spirit : (∃ c, constitutionOf c p) → consciousOf p (principlesOf p) := by
    rintro ⟨c,h⟩
    exact requires p c h
  refine ⟨⟨?_,spirit⟩,fun h => actual p (spirit h)⟩
  intro known
  obtain ⟨c,h,_⟩ := actual p known
  exact ⟨c,h⟩

/-- §§545–547, GW 20, 522–523. Both restrictions are Hegel's account of the effects of taking
the recognition of states as a principle. Possibility of peace is a constraint on conduct during
conflict. -/
theorem recognitionAndThePossibilityOfPeace :
    ∀ (A : Type) (withinLawOfNations presupposesRecognition leavesPeacePossible
      distinguishesPrivatePersons : A → Prop), (∀ (a : A), (withinLawOfNations a) →
      (presupposesRecognition a)) → (∀ (a : A), (presupposesRecognition a) → (leavesPeacePossible
      a) ∧ (distinguishesPrivatePersons a)) → (∀ (a : A), (¬leavesPeacePossible a ∨
      ¬distinguishesPrivatePersons a) → ¬withinLawOfNations a) := by
  intro A withinLawOfNations presupposesRecognition leavesPeacePossible distinguishesPrivatePersons principle respects a failure lawful
  obtain ⟨peace,privatePersons⟩ := respects a (principle a lawful)
  exact failure.elim (fun no => no peace) (fun no => no privatePersons)

/-- §§548–550, GW 20, 523–524, 529. The restriction to one stage belongs to §549. A bearer is a
particular national spirit taken in its qualitative determination. It is not a population
identified across historical changes. -/
theorem theStageBorneByAParticularPeople :
    ∀ (P S : Type) (bears : P → S → Prop) (passesBeyond : S → S → Prop), (∀ (p : P) (a b : S),
      (bears p a) → (bears p b) → a = b) → (∀ (a b : S), (passesBeyond a b) → a ≠ b) → (∀ (p q :
      P) (a b : S), (bears p a) → (passesBeyond a b) → (bears q b) → ¬bears p b ∧ p ≠ q) := by
  intro P S bears passesBeyond stage changes p q a b first movement next
  have passed : ¬bears p b := fun h => changes a b movement (stage p a b first h)
  exact ⟨passed,fun equal => passed (equal.symm ▸ next)⟩

/-- §§554–555, GW 20, 542–543. The premises refer to subjective consciousness of absolute
spirit. They characterize the purpose of worship and leave the realization of that purpose open. -/
theorem faithAndTheEndOfWorship :
    ∀ (F C W : Type) (certainty containsOpposition : F → C → Prop) (cultus : W → F → Prop)
      (aimsToConfirm aimsAtReconciliation : W → C → Prop), (∀ (f : F) (c : C), (certainty f c) →
      (containsOpposition f c)) → (∀ (w : W) (f : F) (c : C), (cultus w f) → (containsOpposition f
      c) → (aimsToConfirm w c)) → (∀ (w : W) (c : C), (aimsToConfirm w c) → (aimsAtReconciliation
      w c)) → (∀ (w : W) (f : F) (c : C), (cultus w f) → (certainty f c) → (aimsToConfirm w c) ∧
      (aimsAtReconciliation w c)) := by
  intro F C W certainty containsOpposition cultus aimsToConfirm aimsAtReconciliation relation confirm concrete w f c devotion belief
  have verifies := confirm w f c devotion (relation f c belief)
  exact ⟨verifies,concrete w c verifies⟩

/-- §§556–558, GW 20, 543–544. The restriction to spirit’s own body explains the priority of the
human figure in §558. The final premise applies to this figure Hegel’s broader account of the
meaning of natural forms for art. The remark takes up imitation. -/
theorem theHumanFigureAsTheBodilyExpressionOfSpirit :
    ∀ (F : Type) (humanFigure spiritsOwnBody intuitiveExpression naturalShape
      understoodInItsMeaning : F → Prop), (∀ (f : F), (intuitiveExpression f) → (spiritsOwnBody
      f)) → (∀ (f : F), (spiritsOwnBody f) → (humanFigure f)) → (∀ (f : F), (humanFigure f) →
      (naturalShape f)) → (∀ (f : F), (naturalShape f) → (intuitiveExpression f) →
      (understoodInItsMeaning f)) → (∀ (f : F), (intuitiveExpression f) → (humanFigure f) ∧
      (understoodInItsMeaning f)) := by
  intro F humanFigure spiritsOwnBody intuitiveExpression naturalShape understoodInItsMeaning requires embodied natural significance f h
  have figure := embodied f (requires f h)
  exact ⟨figure,significance f (natural f figure) h⟩

/-- §§566–569, GW 20, 551–552. The move from negativity to return is Hegel's account of the
process. The formula treats both death and self-identity in negativity as conditions in that
account. -/
theorem theObjectiveUnityOfUniversalAndIndividual :
    ∀ (C : Type) (sonInTime immediateUnity death identityInNegativity unityForItself
      objectiveReconciliation : C → Prop), (∀ (c : C), (sonInTime c) → (immediateUnity c)) → (∀ (c
      : C), (death c) → (identityInNegativity c) → (immediateUnity c) → (unityForItself c)) → (∀
      (c : C), (unityForItself c) → (objectiveReconciliation c)) → (∀ (c : C), (sonInTime c) →
      (death c) → (identityInNegativity c) → (immediateUnity c) ∧ (unityForItself c) ∧
      (objectiveReconciliation c)) := by
  intro C sonInTime immediateUnity death identityInNegativity unityForItself objectiveReconciliation first returns whole c incarnate dies remains
  have i := first c incarnate
  have u := returns c dies remains i
  exact ⟨i,u,whole c u⟩

/-- §§569–570, GW 20, 552–553. The first premise takes faith in its active sense in §570. The
relinquishment of one's immediate will remains a condition of the conclusion. -/
theorem theUnityBelievedAndKnownAsOnesOwn :
    ∀ (P U : Type) (initiallyOther believes followsExample knowsUnion : P → U → Prop)
      (relinquishesOwnWill : P → Prop) (accomplished : U → Prop), (∀ (p : P) (u : U), (believes p
      u) → (accomplished u) → (followsExample p u)) → (∀ (p : P) (u : U), (followsExample p u) →
      (relinquishesOwnWill p) → (knowsUnion p u)) → (∀ (p : P), (∃ (u : U), (initiallyOther p u) ∧
      (accomplished u) ∧ (believes p u)) → (relinquishesOwnWill p) → (∃ (u : U), (initiallyOther p
      u) ∧ (accomplished u) ∧ (followsExample p u) ∧ (knowsUnion p u))) := by
  intro P U initiallyOther believes followsExample knowsUnion relinquishesOwnWill accomplished pattern recognizes p h givesUp
  obtain ⟨u,other,done,faith⟩ := h
  have follows := pattern p u faith done
  exact ⟨u,other,done,follows,recognizes p u follows givesUp⟩

/-- §§572–573, GW 20, 554–555. The domain is restricted to the determinations of absolute spirit
in §572. The passage from necessity to freedom within conceptual knowledge is a substantive
premise, as it is in Hegel's logic. -/
theorem theConceptOfArtAndReligion :
    ∀ (D : Type) (artistic religious unitedInIntuition comprehended knownNecessary knownFree : D →
      Prop), (∀ (d : D), ((artistic d) ∨ (religious d)) → (unitedInIntuition d)) → (∀ (d : D),
      (unitedInIntuition d) → (comprehended d)) → (∀ (d : D), (comprehended d) → (knownNecessary
      d)) → (∀ (d : D), (comprehended d) → (knownNecessary d) → (knownFree d)) → (∀ (d : D),
      ((artistic d) ∨ (religious d)) → (comprehended d) ∧ (knownNecessary d) ∧ (knownFree d)) := by
  intro D artistic religious unitedInIntuition comprehended knownNecessary knownFree intuition thought necessary free d h
  have t := thought d (intuition d h)
  have n := necessary d t
  exact ⟨t,n,free d t n⟩

/-- §§17, 574, GW 20, 59, 569. Section 17 requires the standpoint that first appears immediate
to become the final result within science. Section 574 describes the logical as the
universality confirmed in concrete content as its actuality. Reading this as the fulfilment of
§17 gives the second premise. -/
theorem theStandpointRecoveredInScience :
    ∀ (P C : Type) (opening immediateAtFirst lastResult : P → Prop) (confirmedIn : P → C → Prop),
      (∀ (p : P), (opening p) → (immediateAtFirst p) ∧ (lastResult p)) → (∀ (p : P), (opening p) →
      (lastResult p) → (∃ (c : C), (confirmedIn p c))) → ∀ (p : P), (opening p) → (∃ (c : C),
      (immediateAtFirst p) ∧ (lastResult p) ∧ (confirmedIn p c)) := by
  intro P C opening immediateAtFirst lastResult confirmedIn position vindicated p start
  obtain ⟨initial,result⟩ := position p start
  obtain ⟨c,h⟩ := vindicated p start result
  exact ⟨c,initial,result,h⟩

/-- §189, GW 20, 197–198. In §189 each premise of the first figure receives its mediation in
one of the other two. They in turn presuppose the other figures. Following the mediation of
both premises, starting with any one figure, brings all three into consideration. -/
theorem theCircleOfMediations :
    ∀ (included : MediatingFigure → Prop), (∃ (f : MediatingFigure), (included f)) → (∀ (f :
      MediatingFigure), (included f) → (∃ (g h : MediatingFigure), (included g) ∧ (included h) ∧
      (mediatedLink g) = (firstPremise f) ∧ (mediatedLink h) = (secondPremise f))) → ∀ (j :
      MediatingFigure), (included j) := by
  intro included start closed j
  obtain ⟨f,hf⟩ := start
  obtain ⟨g,h,hg,hh,a,b⟩ := closed f hf
  have split : j = f ∨ j ≠ f := by
    cases j <;> cases f <;> simp
  rcases split with eq | ne
  · exact eq.symm ▸ hf
  · rcases (premiseMediationByAnotherFigure f j).mpr ne with e | e
    · exact (identifyingTheMediatingFigure g j (a.trans e.symm)) ▸ hg
    · exact (identifyingTheMediatingFigure h j (b.trans e.symm)) ▸ hh

/-- §§575–577, GW 20, 569–571. The first two appearances are the very ones to which §577
refers back. The third middle is self-knowing reason. The final premise spells out what the
third syllogism says about spirit, nature and the two appearances. -/
theorem natureAndSpiritInTheThreeSyllogisms :
    ∀ (S T : Type) (middle presupposed universalEnd manifestation : S → T → Prop) (one two three :
      S) (nature spirit reason : T), (middle one nature) → (middle two spirit) → (presupposed two
      nature) → (middle three reason) → (∀ (r : T), (middle three r) → (presupposed three spirit)
      ∧ (universalEnd three nature) ∧ (manifestation one r) ∧ (manifestation two r)) → (∃ (n s r :
      T), (middle one n) ∧ (presupposed two n) ∧ (universalEnd three n) ∧ (middle two s) ∧
      (presupposed three s) ∧ (middle three r) ∧ (manifestation one r) ∧ (manifestation two r)) := by
  intro S T middle presupposed universalEnd manifestation one two three nature spirit reason n s pres r roles
  obtain ⟨sp,na,a,b⟩ := roles reason r
  exact ⟨nature,spirit,reason,n,pres,na,s,sp,r,a,b⟩

end PhilosophyLean.HegelEncyclopedia


namespace PhilosophyLean.HegelEncyclopedia.Introduction

/-- Preface to the second edition, GW 20, 11–12. Hegel reads Spinoza here. The absence of a
distinction in God is traced to the exclusion of evil. To represent the charge against Spinoza
the last premise takes identifying good and evil in God to involve placing evil in God. -/
theorem evilOnlyInDivision :
    ∀ (X : Type) (unity goodItself divided evilPresent distinction identityOfGoodAndEvil : X →
      Prop) (god human : X), (unity god) → (distinction human) → (∀ (x : X), (unity x) →
      (goodItself x) ∧ ¬divided x) → (∀ (x : X), (evilPresent x) → (divided x)) → (∀ (x : X),
      (distinction x) → (evilPresent x)) → (∀ (x : X), (identityOfGoodAndEvil x) → (evilPresent
      x)) → (goodItself god) ∧ ¬evilPresent god ∧ ¬identityOfGoodAndEvil god ∧ ¬distinction god ∧
      (evilPresent human) ∧ (divided human) := by
  intro X unity goodItself divided evilPresent distinction identityOfGoodAndEvil god human divine humanDifference undivided evil difference identity
  obtain ⟨good,together⟩ := undivided god divine
  have excluded : ¬evilPresent god := fun e => together (evil god e)
  have present := difference human humanDifference
  exact ⟨good,excluded,fun h => excluded (identity god h),fun h => excluded (difference god h),present,evil human present⟩

/-- §10, GW 20, 50–51. The remark distinguishes this examination from inspection of an ordinary
instrument. The issue is priority over any exercise of cognition. Hegel allows that the capacity
of philosophical thinking must be justified within philosophy. -/
theorem examiningCognitionIsKnowing :
    ∀ (A : Type) (justifiesCapacity investigatesCognition knows beforeAllKnowing : A → Prop), (∀
      (a : A), (justifiesCapacity a) → (investigatesCognition a)) → (∀ (a : A),
      (investigatesCognition a) → (knows a)) → (∀ (a : A), (beforeAllKnowing a) → ¬knows a) → (∀
      (a : A), (justifiesCapacity a) → (knows a) ∧ ¬beforeAllKnowing a) := by
  intro A justifiesCapacity investigatesCognition knows beforeAllKnowing requires examining prior a justify
  have act := examining a (requires a justify)
  exact ⟨act,fun p => prior a p act⟩

/-- §§14–15, GW 20, 56. In §15 the reason for exceeding the limitation of the element is the
totality of the individual circle. The status of each circle as a necessary moment is another
explicit claim in the paragraph. -/
theorem theCircleOfCircles :
    ∀ (S E : Type) (part whole necessaryMoment : S → Prop) (inElement exceeds : S → E → Prop)
      (groundsWider : S → S → Prop), (∀ (s : S), (part s) → (whole s) ∧ (∃ (e : E), (inElement s
      e))) → (∀ (s : S) (e : E), (whole s) → (inElement s e) → (exceeds s e)) → (∀ (s : S) (e :
      E), (exceeds s e) → (∃ (t : S), (groundsWider s t))) → (∀ (s : S), (part s) →
      (necessaryMoment s)) → (∀ (s : S), (part s) → (whole s) ∧ (necessaryMoment s) ∧ (∃ (e : E)
      (t : S), (inElement s e) ∧ (exceeds s e) ∧ (groundsWider s t))) := by
  intro S E part whole necessaryMoment inElement exceeds groundsWider circle totality further needed s member
  obtain ⟨full,e,own⟩ := circle s member
  have beyond := totality s e full own
  obtain ⟨t,wider⟩ := further s e beyond
  exact ⟨full,needed s member,e,t,own,beyond,wider⟩

/-- §§17–18, GW 20, 59–60. In §17 the starting point must become the final result in science
itself. The opening of §18 marks the following division as anticipatory. Giving the division
here means exhibiting its necessity from the idea. -/
theorem theDivisionAsAnticipated :
    ∀ (W I : Type) (givesDivision exhibitsIdea : W → I → Prop) (wholeScience preliminary : W →
      Prop), (∀ (w : W) (i : I), (givesDivision w i) → (exhibitsIdea w i)) → (∀ (w : W) (i : I),
      (exhibitsIdea w i) → (wholeScience w)) → (∀ (w : W), (preliminary w) → ¬wholeScience w) → (∀
      (w : W) (i : I), (givesDivision w i) → (wholeScience w)) ∧ (∀ (w : W) (i : I), (preliminary
      w) → ¬givesDivision w i) := by
  intro W I givesDivision exhibitsIdea wholeScience preliminary grasp full initial
  have need : ∀ w i, givesDivision w i → wholeScience w := fun w i h => full w i (grasp w i h)
  exact ⟨need,fun w i first h => initial w first (need w i h)⟩

/-- §§17, 236, 574, GW 20, 59, 228, 569. The first premise concerns the self-thinking Idea at
the conclusion of the entire system. The second states how the demand of §17 is met. The
immediate form of the beginning has changed. -/
theorem theLogicalAsTheResultOfScience :
    ∀ (I C : Type) (initialLogical selfThinking resultOfScience : I → Prop) (actualIn confirmedIn
      : I → C → Prop), (∀ (i : I), (selfThinking i) → (∃ (c : C), (actualIn i c) ∧ (confirmedIn i
      c))) → (∀ (i : I) (c : C), (initialLogical i) → (actualIn i c) → (confirmedIn i c) →
      (resultOfScience i)) → (∀ (i : I), (initialLogical i) → (selfThinking i) → (resultOfScience
      i) ∧ (∃ (c : C), (actualIn i c) ∧ (confirmedIn i c))) := by
  intro I C initialLogical selfThinking resultOfScience actualIn confirmedIn concrete returns i first thought
  obtain ⟨c,a,b⟩ := concrete i thought
  exact ⟨returns i c first a b,c,a,b⟩

/-- §§18, 244, 247, 575, GW 20, 59–60, 231, 237, 569–570. The first two premises read §§18, 244
and 247 together with §575. The last premise follows the concluding clause in 1830. Hegel
specifies what is posited in one extreme without naming that extreme here. -/
theorem natureAsTheMiddleOfTheFirstSyllogism :
    ∀ (L N S : Type) (becomesNature : L → N → Prop) (becomesSpirit : N → S → Prop)
      (ideaInOtherness independentThird : N → Prop) (joins outwardTransition courseOfNecessity
      freedomPositedAtOneExtreme : L → N → S → Prop), (∀ (l : L) (n : N), (becomesNature l n) →
      (ideaInOtherness n)) → (∀ (n : N), (ideaInOtherness n) → ¬independentThird n) → (∀ (l : L)
      (n : N) (s : S), (becomesNature l n) → (becomesSpirit n s) → (joins l n s) ∧
      (outwardTransition l n s)) → (∀ (l : L) (n : N) (s : S), (outwardTransition l n s) →
      (courseOfNecessity l n s) ∧ (freedomPositedAtOneExtreme l n s)) → (∀ (l : L) (s : S), (∃ (n
      : N), (becomesNature l n) ∧ (becomesSpirit n s)) → (∃ (n : N), (joins l n s) ∧
      (ideaInOtherness n) ∧ ¬independentThird n ∧ (outwardTransition l n s) ∧ (courseOfNecessity l
      n s) ∧ (freedomPositedAtOneExtreme l n s))) := by
  intro L N S becomesNature becomesSpirit ideaInOtherness independentThird joins outwardTransition courseOfNecessity freedomPositedAtOneExtreme nature within first appears l s throughNature
  obtain ⟨n,ln,ns⟩ := throughNature
  have idea := nature l n ln
  obtain ⟨middle,form⟩ := first l n s ln ns
  exact ⟨n,middle,idea,within n idea,form,appears l n s form⟩

/-- §§381, 576, GW 20, 381–382, 570. Cognition is restricted to science as it appears in the
second syllogism. The two predicates concerning freedom come from the concluding clause of the
1830 text. -/
theorem spiritAsTheMiddleOfTheSecondSyllogism :
    ∀ (N S L K : Type) (presupposes : S → N → Prop) (joins : S → N → L → Prop) (cognitionOf : K →
      S → Prop) (aimsAtFreedom pathToFreedom : K → Prop), (∀ (s : S) (n : N) (l : L), (joins s n
      l) → (presupposes s n)) → (∀ (s : S) (n : N) (l : L), (joins s n l) → (∃ (k : K),
      (cognitionOf k s))) → (∀ (k : K) (s : S), (cognitionOf k s) → (aimsAtFreedom k) ∧
      (pathToFreedom k)) → (∀ (n : N) (l : L), (∃ (s : S), (joins s n l)) → (∃ (s : S) (k : K),
      (presupposes s n) ∧ (joins s n l) ∧ (cognitionOf k s) ∧ (aimsAtFreedom k) ∧ (pathToFreedom
      k))) := by
  intro N S L K presupposes joins cognitionOf aimsAtFreedom pathToFreedom nature science freedom n l h
  obtain ⟨s,m⟩ := h
  obtain ⟨k,c⟩ := science s n l m
  exact ⟨s,k,nature s n l m,m,c,freedom k s c⟩

end PhilosophyLean.HegelEncyclopedia.Introduction


namespace PhilosophyLean.HegelLogic.Opening

/-! ## 纯无、空的直观和命题的表达 -/

/-- GW 11, 50. The terms describe seeing as imagined in Hegel’s illustration. He uses the image to
reverse the intended appeal to a familiar sensible difference. -/
theorem whatCanBeSeenInLightAndDarkness :
    ∀ (V O : Type) (pureLight pureDarkness determinedLight determinedDarkness : V → Prop)
      (distinguishes : V → O → Prop), (∀ (v : V) (o : O), (distinguishes v o) → (determinedLight
      v) ∨ (determinedDarkness v)) → (∀ (v : V), (pureLight v) ∨ (pureDarkness v) →
      ¬determinedLight v ∧ ¬determinedDarkness v) → (∀ (a b : V), (pureLight a) → (pureDarkness b)
      → ¬(∃ (o : O), (distinguishes a o)) ∧ ¬(∃ (o : O), (distinguishes b o))) := by
  intro V O pureLight pureDarkness determinedLight determinedDarkness distinguishes visible pure a b light dark
  have empty (v : V) (h : pureLight v ∨ pureDarkness v) : ¬∃ o, distinguishes v o := by
    rintro ⟨o,d⟩
    obtain ⟨p,q⟩ := pure v h
    exact (visible v o d).elim p q
  exact ⟨empty a (.inl light),empty b (.inr dark)⟩

/-- GW 11, 43–44. Here an act is taken in respect of what it presents. The second and third
premises spell out the identification on page 44. The last states the respect in which sameness
follows. -/
theorem theSameEmptyIntuition :
    ∀ (A C : Type) (intuitsOrThinks : A → C → Prop) (emptyAct : A → Prop) (expressedBy : C → A →
      Prop) (sameIndeterminacy : C → C → Prop) (being nothing : C), (∃ (a : A), (intuitsOrThinks a
      nothing)) → (∀ (a : A), (intuitsOrThinks a nothing) → (emptyAct a) ∧ (expressedBy nothing
      a)) → (∀ (a : A), (emptyAct a) → (expressedBy being a)) → (∀ (x y : C) (a : A), (emptyAct a)
      → (expressedBy x a) → (expressedBy y a) → (sameIndeterminacy x y)) → (∃ (a : A), (emptyAct
      a) ∧ (expressedBy being a) ∧ (expressedBy nothing a)) ∧ (sameIndeterminacy being nothing) := by
  intro A C intuitsOrThinks emptyAct expressedBy sameIndeterminacy being nothing meaningful empty pure common
  obtain ⟨a,h⟩ := meaningful
  obtain ⟨bare,n⟩ := empty a h
  have b := pure a bare
  exact ⟨⟨a,bare,b,n⟩,common being nothing a bare b n⟩

/-- GW 11, 54. The reference of the subject has changed to a concrete empirical thing. The
requirement on the ground is the one Hegel gives for understanding this thing through it. -/
theorem theGroundOfAConcreteThing :
    ∀ (G X D : Type) (concrete : X → Prop) (grounds : G → X → Prop) (determinationOf : D → X →
      Prop) (contains : G → D → Prop) (bareAbstraction : G → Prop), (∀ (x : X), (concrete x) → (∃
      (d : D), (determinationOf d x))) → (∀ (g : G) (x : X) (d : D), (grounds g x) →
      (determinationOf d x) → (contains g d)) → (∀ (g : G), (bareAbstraction g) → (∀ (d : D),
      ¬contains g d)) → (∀ (g : G) (x : X), (bareAbstraction g) → (concrete x) → ¬grounds g x) := by
  intro G X D concrete grounds determinationOf contains bareAbstraction someD complete empty g x abstracted real sufficient
  obtain ⟨d,h⟩ := someD x real
  exact empty g abstracted d (complete g x d sufficient h)

/-- GW 11, 55–56. The characterization of beginning and ceasing comes from the preceding analysis.
That either occurs is what Hegel says ordinary representation itself concedes. -/
theorem presupposingAbsoluteSeparation :
    ∀ (E : Type) (beginning cessation unityOfBeingAndNothing : E → Prop) (absoluteSeparation :
      Prop), (∀ (e : E), (beginning e) ∨ (cessation e) → (unityOfBeingAndNothing e)) →
      (absoluteSeparation → (∀ (e : E), ¬unityOfBeingAndNothing e)) → (∃ (e : E), (beginning e) ∨
      (cessation e)) → (∃ (e : E), (unityOfBeingAndNothing e)) ∧ ¬absoluteSeparation := by
  intro E beginning cessation unityOfBeingAndNothing absoluteSeparation unity excludes occurs
  obtain ⟨e,a⟩ := occurs
  have h := unity e a
  exact ⟨⟨e,h⟩,fun sep => excludes sep e h⟩

end PhilosophyLean.HegelLogic.Opening


namespace PhilosophyLean.HegelEncyclopedia.Preliminary

/-- §20, GW 20, 62–65. Hegel calls the connection in representation a mere also. The absence of
an internal link concerns how these predicates are presented. The understanding goes on to
introduce relations of necessity among isolated determinations. -/
theorem connectedByTheBareAlso :
    ∀ (P S : Type) (ascribed : S → P → Prop) (merelyAdded shareSubject standApart
      internallyConnected : P → P → Prop) (god : S) (creator wise powerful : P), (ascribed god
      creator) → (ascribed god wise) → (ascribed god powerful) → (merelyAdded creator wise) →
      (merelyAdded wise powerful) → (∀ (s : S) (p q : P), (ascribed s p) → (ascribed s q) →
      (shareSubject p q)) → (∀ (p q : P), (merelyAdded p q) → (standApart p q)) → (∀ (p q : P),
      (standApart p q) → ¬internallyConnected p q) → (shareSubject creator wise) ∧ (shareSubject
      wise powerful) ∧ ¬internallyConnected creator wise ∧ ¬internallyConnected wise powerful := by
  intro P S ascribed merelyAdded shareSubject standApart internallyConnected god creator wise powerful a b c ab bc common separate external
  exact ⟨common god creator wise a b,common god wise powerful b c,external creator wise (separate creator wise ab),external wise powerful (separate wise powerful bc)⟩

/-- §20, GW 20, 62–65. The shared applicability of I is what Hegel calls an external form of
universality. The later account of I as pure relation to self requires abstraction from all
particularity as well. -/
theorem theUniversalityOfSayingI :
    ∀ (S : Type) (saysI : S → Prop) (means : S → S → Prop) (fallsUnderI : S → Prop), (∀ (s : S),
      (saysI s) → (means s s) ∧ (∀ (u : S), u ≠ s → ¬means s u)) → (∀ (s : S), (saysI s) →
      (fallsUnderI s)) → (∀ (a b : S), (saysI a) → (saysI b) → a ≠ b → (means a a) ∧ ¬means a b ∧
      (means b b) ∧ ¬means b a ∧ (fallsUnderI a) ∧ (fallsUnderI b)) := by
  intro S saysI means fallsUnderI intended everyone a b sa sb distinct
  obtain ⟨ownA,excludeA⟩ := intended a sa
  obtain ⟨ownB,excludeB⟩ := intended b sb
  exact ⟨ownA,excludeA b (Ne.symm distinct),ownB,excludeB a distinct,everyone a sa,everyone b sb⟩

/-- §§21–22, GW 20, 65–66. The modification in §22 concerns the manner in which the content was
first felt, intuited or represented. The requirement that its true nature comes to consciousness
through reflection is a substantive premise. -/
theorem reflectionChangesTheInitialForm :
    ∀ (O F : Type) (initial alteredByReflection : O → F → Prop) (natureAppears reflected : O →
      Prop), (∀ (x : O), (natureAppears x) → (reflected x)) → (∀ (x : O), (reflected x) → (∃ (f :
      F), (initial x f) ∧ (alteredByReflection x f))) → (∀ (x : O), (natureAppears x) → (∃ (f :
      F), (initial x f) ∧ (alteredByReflection x f))) ∧ (∀ (x : O), (∀ (f : F), (initial x f) →
      ¬alteredByReflection x f) → ¬natureAppears x) := by
  intro O F initial alteredByReflection natureAppears reflected requires change
  have mediation := fun x h => change x (requires x h)
  refine ⟨mediation,?_⟩
  intro x unchanged visible
  obtain ⟨f,original,altered⟩ := mediation x visible
  exact unchanged f original altered

/-- §§21–24, GW 20, 65–68. Hegel attributes the product to me in my simple universality. The
premise about freedom concerns the activity of the thinking I described in §23. The term
objective thought is introduced in §24. -/
theorem myThinkingAndTheNatureOfTheThing :
    ∀ (A O T : Type) (reflectionOn : A → O → Prop) (produces : A → T → Prop) (expressesNature : T
      → O → Prop) (mine freeActivity : A → Prop) (productOfMyThinking objectiveThought : T →
      Prop), (∀ (a : A) (x : O), (reflectionOn a x) → (∃ (t : T), (produces a t) ∧
      (expressesNature t x))) → (∀ (a : A), (mine a) → (freeActivity a)) → (∀ (a : A) (t : T),
      (freeActivity a) → (produces a t) → (productOfMyThinking t)) → (∀ (t : T) (x : O),
      (productOfMyThinking t) → (expressesNature t x) → (objectiveThought t)) → (∀ (a : A) (x :
      O), (reflectionOn a x) → (mine a) → (∃ (t : T), (productOfMyThinking t) ∧ (expressesNature t
      x) ∧ (objectiveThought t))) := by
  intro A O T reflectionOn produces expressesNature mine freeActivity productOfMyThinking objectiveThought result free own objective a x act me
  obtain ⟨t,made,nature⟩ := result a x act
  have product := own a t (free a me) made
  exact ⟨t,product,nature,objective t x product nature⟩

/-- §25, GW 20, 68–69. The two forms concern a lasting opposition to the objective and a
limitation of content which holds determinations apart from one another and from the absolute.
The adequacy requirement spells out the step to Hegel's conclusion. -/
theorem thoughtConfinedToFiniteDeterminations :
    ∀ (T D : Type) (uses : T → D → Prop) (subjectiveOnly limitedContent fixedOpposition
      adequateToTruth : D → Prop) (truthEnters : T → Prop), (∀ (d : D), (subjectiveOnly d) ∨
      (limitedContent d) → (fixedOpposition d)) → (∀ (d : D), (fixedOpposition d) →
      ¬adequateToTruth d) → (∀ (t : T), (truthEnters t) → (∃ (d : D), (uses t d) ∧
      (adequateToTruth d))) → (∀ (t : T), (∀ (d : D), (uses t d) → (subjectiveOnly d) ∨
      (limitedContent d)) → ¬truthEnters t) := by
  intro T D uses subjectiveOnly limitedContent fixedOpposition adequateToTruth truthEnters finite fails need t confined enters
  obtain ⟨d,used,adequate⟩ := need t enters
  exact fails d (finite d (confined d used)) adequate

/-- §§20, 29, GW 20, 62–65, 71. The remedy of many names addresses the limited content of a
single predicate. The inference instead draws on the further observation about the link among
these determinations. The remark's attribution of this remedy is Hegel's. -/
theorem manyNamesOfTheSameSubject :
    ∀ (S P : Type) (nameOf : P → S → Prop) (differsInContent linkedBySubject takenExternally : P →
      P → Prop), (∀ (s : S) (p q : P), (nameOf p s) → (nameOf q s) → (linkedBySubject p q)) → (∀
      (p q : P), (linkedBySubject p q) → (differsInContent p q) → (takenExternally p q)) → (∀ (s :
      S), (∃ (p q : P), (nameOf p s) ∧ (nameOf q s) ∧ (differsInContent p q)) → (∃ (p q : P),
      (nameOf p s) ∧ (nameOf q s) ∧ (linkedBySubject p q) ∧ (takenExternally p q))) := by
  intro S P nameOf differsInContent linkedBySubject takenExternally common external s pair
  obtain ⟨p,q,a,b,different⟩ := pair
  have joined := common s p q a b
  exact ⟨p,q,a,b,joined,external p q joined different⟩

/-- §§30–31, GW 20, 71–72. Hegel sets the use of ready-made subjects in §30 beside the work done
by the predicate in §31. The example is the statement that God is eternal. The conclusion
concerns what the initial representation supplies before this work is done. -/
theorem theSubjectDeterminedByItsPredicate :
    ∀ (S P : Type) (measures suppliesDetermination : S → P → Prop) (fixedBefore needsThought : S →
      Prop), (∀ (s : S) (p : P), (suppliesDetermination s p) → (needsThought s)) → (∀ (s : S),
      (needsThought s) → ¬fixedBefore s) → (∀ (s : S) (p : P), (measures s p) →
      (suppliesDetermination s p) → (measures s p) ∧ (needsThought s) ∧ ¬fixedBefore s) := by
  intro S P measures suppliesDetermination fixedBefore needsThought throughPredicate notYet s p criterion gives
  have need := throughPredicate s p gives
  exact ⟨criterion,need,notYet s need⟩

/-- §36, GW 20, 74. The remark on natural theology describes the quantitative raising of an
attribute to an eminent sense. That this procedure destroys its determinacy is Hegel's
assessment. The demand for infinity is distinct from the attribution of a finite relation. -/
theorem divineAttributesRaisedBeyondDetermination :
    ∀ (P : Type) (relatesToFinite finiteInKind requiredInfinite raisedWithoutLimit indeterminate
      keepsItsContent nameRemains : P → Prop), (∀ (p : P), (relatesToFinite p) → (finiteInKind p))
      → (∀ (p : P), (finiteInKind p) → (requiredInfinite p) → (raisedWithoutLimit p)) → (∀ (p :
      P), (raisedWithoutLimit p) → (indeterminate p)) → (∀ (p : P), (indeterminate p) →
      ¬keepsItsContent p ∧ (nameRemains p)) → (∀ (p : P), (relatesToFinite p) → (requiredInfinite
      p) → (finiteInKind p) ∧ ¬keepsItsContent p ∧ (nameRemains p)) := by
  intro P relatesToFinite finiteInKind requiredInfinite raisedWithoutLimit indeterminate keepsItsContent nameRemains relation reply raised empty p finite required
  have limited := relation p finite
  exact ⟨limited,empty p (raised p (reply p limited required))⟩

/-- §39, GW 20, 76–77. The last step follows the consequence Hegel draws for laws of right and
ethical life in the remark. It requires the further account of a merely subjective habit given
in the body of the paragraph. -/
theorem lawsReducedToHabit :
    ∀ (L : Type) (universalLaw justifiedInPerception validOnThisBasis merelyHabitual
      objectiveOnThisBasis : L → Prop), (∀ (l : L), (universalLaw l) → ¬justifiedInPerception l) →
      (∀ (l : L), (validOnThisBasis l) → (justifiedInPerception l)) → (∀ (l : L), (universalLaw l)
      → ¬validOnThisBasis l → (merelyHabitual l)) → (∀ (l : L), (merelyHabitual l) →
      ¬objectiveOnThisBasis l) → (∀ (l : L), (universalLaw l) → ¬validOnThisBasis l ∧
      (merelyHabitual l) ∧ ¬objectiveOnThisBasis l) := by
  intro L universalLaw justifiedInPerception validOnThisBasis merelyHabitual objectiveOnThisBasis limit criterion habit subjective l law
  have no : ¬validOnThisBasis l := fun h => limit l law (criterion l h)
  have custom := habit l law no
  exact ⟨no,custom,subjective l custom⟩

end PhilosophyLean.HegelEncyclopedia.Preliminary

namespace PhilosophyLean.HegelEncyclopedia.Critical

/-- §42, GW 20, 79–80. Hegel's account of pure apperception here concerns the unity effected by
the I. How the determinate categories are found is taken up separately in the remark. -/
theorem formsOfOriginalCombination :
    ∀ (M C W : Type) (manifold : M → Prop) (unifies : C → M → Prop) (modeOf : W → C → M → Prop)
      (originalConnection : C → M → Prop) (category : W → Prop), (∀ (c : C) (m : M), (manifold m)
      → (unifies c m) → (originalConnection c m)) → (∀ (c : C) (m : M), (originalConnection c m) →
      (∃ (w : W), (modeOf w c m))) → (∀ (w : W) (c : C) (m : M), (modeOf w c m) → (category w)) →
      (∀ (m : M) (c : C), (manifold m) → (unifies c m) → (originalConnection c m) ∧ (∃ (w : W),
      (modeOf w c m) ∧ (category w))) := by
  intro M C W manifold unifies modeOf originalConnection category apperception mode forms m c varied one
  have connected := apperception c m varied one
  obtain ⟨w,h⟩ := mode c m connected
  exact ⟨connected,w,h,forms w c m h⟩

/-- §§39–41, GW 20, 76–79. Hegel reports two scopes of the contrast between subjectivity and
objectivity in §41. The attribution to spontaneity uses the premise in §40 and concerns the
universal and necessary relations found in experience. -/
theorem spontaneityAndTheFormOfExperience :
    ∀ (D : Type) (formOfExperience fromPerception fromSpontaneity objectiveWithinExperience
      subjectiveAgainstThingInItself : D → Prop), (∀ (d : D), (formOfExperience d) →
      ¬fromPerception d) → (∀ (d : D), (formOfExperience d) → ¬fromPerception d → (fromSpontaneity
      d)) → (∀ (d : D), (formOfExperience d) → (fromSpontaneity d) → (objectiveWithinExperience
      d)) → (∀ (d : D), (formOfExperience d) → (subjectiveAgainstThingInItself d)) → (∀ (d : D),
      (formOfExperience d) → (fromSpontaneity d) ∧ (objectiveWithinExperience d) ∧
      (subjectiveAgainstThingInItself d)) := by
  intro D formOfExperience fromPerception fromSpontaneity objectiveWithinExperience subjectiveAgainstThingInItself perceptual origin within whole d form
  have source := origin d form (perceptual d form)
  exact ⟨source,within d form source,whole d form⟩

/-- §42, GW 20, 79–80. This is Hegel's criticism of the manner in which he takes Kant to have
found the categories. He credits Fichte with the demand to exhibit their necessity. The
empirical status of the list is an interpretive premise of that criticism. -/
theorem categoriesAndTheGivenFormsOfJudgment :
    ∀ (C J : Type) (borrowedFrom : C → J → Prop) (listed : J → Prop) (enumeratedOnly
      deducedFromThinking shownNecessary : C → Prop), (∀ (c : C) (j : J), (borrowedFrom c j) →
      (listed j) → (enumeratedOnly c)) → (∀ (c : C), (enumeratedOnly c) → ¬deducedFromThinking c)
      → (∀ (c : C), (shownNecessary c) → (deducedFromThinking c)) → (∀ (c : C), (∃ (j : J),
      (borrowedFrom c j) ∧ (listed j)) → (enumeratedOnly c) ∧ ¬shownNecessary c) := by
  intro C J borrowedFrom listed enumeratedOnly deducedFromThinking shownNecessary basis noDeduction requires c origin
  obtain ⟨j,fromTable,entry⟩ := origin
  have list := basis c j fromTable entry
  exact ⟨list,fun necessary => noDeduction c list (requires c necessary)⟩

/-- §§44–46, GW 20, 80–82. The negative characterization of the thing in itself is itself
familiar, according to the remark on §44. The demand in §46 instead concerns the determinate
connections of the object. The range of determinations here is restricted to what has been
removed. -/
theorem theBeyondAsAProductOfAbstraction :
    ∀ (O D : Type) (retains : O → D → Prop) (abstractedFromAll productOfThought knownAsBeyond
      knownInContent : O → Prop), (∀ (x : O), (abstractedFromAll x) → (∀ (d : D), ¬retains x d)) →
      (∀ (x : O), (abstractedFromAll x) → (productOfThought x)) → (∀ (x : O), (productOfThought x)
      → (∀ (d : D), ¬retains x d) → (knownAsBeyond x)) → (∀ (x : O), (knownInContent x) → (∃ (d :
      D), (retains x d))) → (∀ (x : O), (abstractedFromAll x) → (productOfThought x) ∧
      (knownAsBeyond x) ∧ ¬knownInContent x) := by
  intro O D retains abstractedFromAll productOfThought knownAsBeyond knownInContent remove thought negative cognition x abstracted
  have empty := remove x abstracted
  have formed := thought x abstracted
  refine ⟨formed,negative x formed empty,?_⟩
  intro known
  obtain ⟨d,content⟩ := cognition x known
  exact empty d content

/-- §47, GW 20, 82–84. The remark on §47 compares the third substitution with Hegel’s account of
Kantian experience. The inference identifies a shared difference between the determinations. It
leaves the legitimacy of the particular substitution open. -/
theorem theChangeOfDeterminationsInPsychologyAndExperience :
    ∀ (D : Type) (empirical thoughtDetermination : D → Prop) (substitutes experience converts : D
      → D → Prop) (sameI numericalIdentity : D), (empirical sameI) → (thoughtDetermination
      numericalIdentity) → (substitutes sameI numericalIdentity) → (∀ (p q : D), (empirical p) →
      (thoughtDetermination q) → p ≠ q) → (∀ (p q : D), (experience p q) → (empirical p) ∧
      (thoughtDetermination q) ∧ (converts p q)) → (∃ (p q : D), (experience p q)) → ((substitutes
      sameI numericalIdentity) ∧ sameI ≠ numericalIdentity) ∧ (∃ (p q : D), (experience p q) ∧
      (converts p q) ∧ p ≠ q) := by
  intro D empirical thoughtDetermination substitutes experience converts sameI numericalIdentity perceived thought substitution differ formation someExperience
  obtain ⟨p,q,occurs⟩ := someExperience
  obtain ⟨source,target,change⟩ := formation p q occurs
  exact ⟨⟨substitution,differ sameI numericalIdentity perceived thought⟩,p,q,occurs,change,differ p q source target⟩

/-- §§46, 48, GW 20, 82, 84–85. The opposed judgments are represented as assertions that reason
is required to make about the same object. In the remark Hegel argues that referring the
difficulty to the use of the categories leaves its necessity in place. -/
theorem reasonAndNecessaryAntinomy :
    ∀ (A J : Type) (thinksWorld usesCategories : A → Prop) (mustAssert : A → J → Prop) (opposed :
      J → J → Prop), (∀ (a : A), (thinksWorld a) → (usesCategories a)) → (∀ (a : A), (thinksWorld
      a) → (usesCategories a) → (∃ (p q : J), (opposed p q) ∧ (mustAssert a p) ∧ (mustAssert a
      q))) → (∀ (a : A), (thinksWorld a) → (∃ (p q : J), (opposed p q) ∧ (mustAssert a p) ∧
      (mustAssert a q))) ∧ (∀ (a : A), ¬usesCategories a → ¬thinksWorld a) := by
  intro A J thinksWorld usesCategories mustAssert opposed necessary antinomy
  exact ⟨fun a h => antinomy a h (necessary a h),fun a omit h => omit (necessary a h)⟩

/-- §§49–50, GW 20, 86–89. In the remark on §50 Hegel contrasts how the proofs present the point
of departure with what thinking does to the empirical form of that beginning. Cancelling the
mediation concerns the world as a supposedly abiding ground of God. -/
theorem theMediationOfTheAscent :
    ∀ (W : Type) (startingPoint contingent hasBeing trueBeing mediatesAsVanishing
      mediationCancelled : W → Prop), (∀ (w : W), (contingent w) → ¬trueBeing w) → (∀ (w : W),
      (startingPoint w) → (hasBeing w) → ¬trueBeing w → (mediatesAsVanishing w)) → (∀ (w : W),
      (mediatesAsVanishing w) → (mediationCancelled w)) → (∀ (w : W), (startingPoint w) →
      (hasBeing w) → (contingent w) → (hasBeing w) ∧ ¬trueBeing w ∧ (mediatesAsVanishing w) ∧
      (mediationCancelled w)) := by
  intro W startingPoint contingent hasBeing trueBeing mediatesAsVanishing mediationCancelled appearance link cancel world first being chance
  have untrue := appearance world chance
  have vanishing := link world first being untrue
  exact ⟨being,untrue,vanishing,cancel world vanishing⟩

/-- §51, GW 20, 90–92. The remark on §51 calls this a formal determination. The identification
with being is Hegel's own premise. Being here is distinguished from the sensible existence of
the sheet of paper he mentions. -/
theorem theConceptAndThePoorestDetermination :
    ∀ (C D : Type) (concept : C → Prop) (contains : C → D → Prop) (throughSublatedMediation
      immediateSelfRelation : D → Prop) (being : D), (∀ (c : C), (concept c) → (∃ (d : D),
      (contains c d) ∧ (throughSublatedMediation d))) → (∀ (d : D), (throughSublatedMediation d) →
      (immediateSelfRelation d)) → (∀ (d : D), (immediateSelfRelation d) → d = being) → (∀ (c :
      C), (concept c) → (contains c being)) := by
  intro C D concept contains throughSublatedMediation immediateSelfRelation being minimum immediate sense c given
  obtain ⟨d,within,emerges⟩ := minimum c given
  exact (sense d (immediate d emerges)) ▸ within

/-- §§178–180, GW 20, 189–191. The variable for constitution concerns the house as constituted
in the relevant respect. Hegel puts this specification in the subject in §179, then makes its
mediating role explicit in §180. This proof takes the affirmative branch. -/
theorem theConstitutionOfThisHouse :
    ∀ (H D G : Type) (ofKind : H → G → Prop) (constituted : H → D → Prop) (fits : D → G → Prop)
      (mediates : D → H → G → Prop) (goodAs : H → G → Prop) (house : H) (kind : G), (ofKind house
      kind) → (∀ (x : H) (g : G) (d : D), (ofKind x g) → (constituted x d) → (mediates d x g)) →
      (∀ (d : D) (x : H) (g : G), (mediates d x g) → (fits d g) → (goodAs x g)) → (∃ (d : D),
      (constituted house d) ∧ (fits d kind)) → (∃ (d : D), (constituted house d) ∧ (mediates d
      house kind) ∧ (fits d kind) ∧ (goodAs house kind)) := by
  intro H D G ofKind constituted fits mediates goodAs house kind isHouse link judge constitution
  obtain ⟨d,specific,agrees⟩ := constitution
  have m := link house kind d isHouse specific
  exact ⟨d,specific,m,agrees,judge d house kind m agrees⟩

/-- §§236, 243–244, 247–248, GW 20, 228, 231, 237–238. The resolve is taken from §244. The
passage to the natural sphere is articulated through §247, where externality is constitutive of
nature itself and goes beyond a relation to the idea or spirit. -/
theorem theIdeaReleasesItselfAsNature :
    ∀ (I N : Type) (selfThinking resolvesOnOtherness : I → Prop) (releasedAs ideaInOtherness : I →
      N → Prop) (essentiallyExternal : N → Prop), (∀ (i : I), (selfThinking i) →
      (resolvesOnOtherness i) → (∃ (n : N), (releasedAs i n))) → (∀ (i : I) (n : N), (releasedAs i
      n) → (ideaInOtherness i n)) → (∀ (i : I) (n : N), (ideaInOtherness i n) →
      (essentiallyExternal n)) → (∀ (i : I), (selfThinking i) → (resolvesOnOtherness i) → (∃ (n :
      N), (releasedAs i n) ∧ (ideaInOtherness i n) ∧ (essentiallyExternal n))) := by
  intro I N selfThinking resolvesOnOtherness releasedAs ideaInOtherness essentiallyExternal freedom form nature i thinks resolves
  obtain ⟨n,r⟩ := freedom i thinks resolves
  have o := form i n r
  exact ⟨n,r,o,nature i n o⟩

end PhilosophyLean.HegelEncyclopedia.Critical

namespace PhilosophyLean.HegelEncyclopedia.Harmony

/-- §§53–54, GW 20, 92–93. Hegel moves from the formal criterion of noncontradiction to what
makes this reason practical. Objectivity is demanded here. He returns to the postulate and its
relation to the state of the world in §§59–60. -/
theorem practicalReasonDemandsTheGoodInTheWorld :
    ∀ (A : Type) (practical setsGood demandsExternalExistence demandsObjectivity merelyInward : A
      → Prop), (∀ (a : A), (practical a) → (setsGood a) ∧ (demandsExternalExistence a)) → (∀ (a :
      A), (demandsExternalExistence a) → (demandsObjectivity a)) → (∀ (a : A), (merelyInward a) →
      ¬demandsObjectivity a) → (∀ (a : A), (practical a) → (setsGood a) ∧ (demandsObjectivity a) ∧
      ¬merelyInward a) := by
  intro A practical setsGood demandsExternalExistence demandsObjectivity merelyInward whatIsPractical external only a reason
  obtain ⟨good,world⟩ := whatIsPractical a reason
  have demand := external a world
  exact ⟨good,demand,fun h => only a h demand⟩

/-- §§55–56, GW 20, 93–95. The example is restricted to the unity described in §55. Hegel
remarks in §56 that finding such unity in finite appearances still leaves its status as truth
unrecognized. -/
theorem theParticularInAnIntuitiveUnderstanding :
    ∀ (U P : Type) (experiencedInArtOrLife : U → P → Prop) (determinesParticular : U → P → Prop)
      (abstractIdentity concreteUniversal : U → Prop), (∀ (u : U) (p : P), (experiencedInArtOrLife
      u p) → (determinesParticular u p)) → (∀ (u : U) (p : P), (abstractIdentity u) →
      ¬determinesParticular u p) → (∀ (u : U) (p : P), (determinesParticular u p) →
      (concreteUniversal u)) → (∀ (u : U), (∃ (p : P), (experiencedInArtOrLife u p)) →
      (concreteUniversal u) ∧ ¬abstractIdentity u) := by
  intro U P experiencedInArtOrLife determinesParticular abstractIdentity concreteUniversal principle abstract concrete u witnessed
  obtain ⟨p,seen⟩ := witnessed
  have determines := principle u p seen
  exact ⟨concrete u p determines,fun h => abstract u p h determines⟩

/-- §56, GW 20, 94–95. The premise concerns an actual exercise of the capacity for producing
aesthetic ideas. The qualification about conceptual expression belongs to the account of the
free imagination in §56. -/
theorem theGeniusAndTheAestheticIdea :
    ∀ (G R C : Type) (exercisesGenius : G → Prop) (produces : G → R → Prop) (aestheticIdea
      servesIdea givesThought : R → Prop) (expressesContent : C → R → Prop), (∀ (g : G),
      (exercisesGenius g) → (∃ (r : R), (produces g r) ∧ (aestheticIdea r))) → (∀ (r : R),
      (aestheticIdea r) → (servesIdea r) ∧ (givesThought r) ∧ (∀ (c : C), ¬expressesContent c r))
      → (∀ (g : G), (exercisesGenius g) → (∃ (r : R), (produces g r) ∧ (servesIdea r) ∧
      (givesThought r) ∧ ¬(∃ (c : C), (expressesContent c r)))) := by
  intro G R C exercisesGenius produces aestheticIdea servesIdea givesThought expressesContent create sense g active
  obtain ⟨r,made,idea⟩ := create g active
  obtain ⟨serves,thought,inexpressible⟩ := sense r idea
  exact ⟨r,made,serves,thought,fun ⟨c,says⟩ => inexpressible c says⟩

/-- §§57–58, GW 20, 95. The premise about distinct members belongs to Hegel's presentation of
internal purposiveness. In §58 he points out a tension with treating purpose solely as a
representation in the judging subject. -/
theorem theMembersOfALivingWhole :
    ∀ (L M : Type) (living immanentPurpose externalFormOnly : L → Prop) (memberOf : M → L → Prop)
      (meansFor endFor : M → M → Prop), (∀ (l : L), (living l) → (immanentPurpose l)) → (∀ (l :
      L), (externalFormOnly l) → ¬immanentPurpose l) → (∀ (l : L) (x y : M), (immanentPurpose l) →
      (memberOf x l) → (memberOf y l) → x ≠ y → (meansFor x y)) → (∀ (x y : M), (meansFor x y) →
      (endFor y x)) → (∀ (l : L) (x y : M), (living l) → (memberOf x l) → (memberOf y l) → x ≠ y →
      ¬externalFormOnly l ∧ (meansFor x y) ∧ (endFor x y) ∧ (meansFor y x) ∧ (endFor y x)) := by
  intro L M living immanentPurpose externalFormOnly memberOf meansFor endFor alive outside serves purpose l x y life a b distinct
  have within := alive l life
  have xy := serves l x y within a b distinct
  have yx := serves l y x within b a (Ne.symm distinct)
  exact ⟨fun h => outside l h within,xy,purpose y x yx,yx,purpose x y xy⟩

/-- §§54, 59, GW 20, 93, 96. The sentence in §59 is conditional. Hegel calls the power God.
Treating the two acts as acts of the same power is part of the description of the idea and
supplies no independent proof of its actuality. -/
theorem thePowerThatSetsAndRealizesTheEnd :
    ∀ (A E W : Type) (onTheUnrestrictedIdea : E → W → Prop) (sets : A → E → Prop) (realizes : A →
      E → W → Prop) (objectiveIn : E → W → Prop) (divinePower : A → Prop), (∀ (e : E) (w : W),
      (onTheUnrestrictedIdea e w) → (∃ (a : A), (divinePower a) ∧ (sets a e) ∧ (realizes a e w)))
      → (∀ (a : A) (e : E) (w : W), (realizes a e w) → (objectiveIn e w)) → (∀ (e : E) (w : W),
      (onTheUnrestrictedIdea e w) → (objectiveIn e w) ∧ (∃ (a : A), (divinePower a) ∧ (sets a e) ∧
      (realizes a e w))) := by
  intro A E W onTheUnrestrictedIdea sets realizes objectiveIn divinePower idea actual e w whole
  obtain ⟨a,divine,setsEnd,realizesEnd⟩ := idea e w whole
  exact ⟨actual a e w realizesEnd,a,divine,setsEnd,realizesEnd⟩

/-- §60, GW 20, 96–99. This is the Kant passage quoted by Hegel in the note to §60. Compare
Critique of Judgment §88, AA 5, 454.34–455.04. It sets a restriction on the employment of the
concept. -/
theorem thePracticalUseOfFinalEnd :
    ∀ (U E : Type) (useOf : U → E → Prop) (finalEnd : E → Prop) (moralUse
      theoreticalJudgmentOfNature : U → Prop), (∀ (u : U) (e : E), (finalEnd e) → (useOf u e) →
      (moralUse u)) → (∀ (u : U), (theoreticalJudgmentOfNature u) → ¬moralUse u) → (∀ (e : E),
      (finalEnd e) → ¬(∃ (u : U), (useOf u e) ∧ (theoreticalJudgmentOfNature u))) := by
  intro U E useOf finalEnd moralUse theoreticalJudgmentOfNature restriction distinct e endGiven
  rintro ⟨u,used,theory⟩
  exact distinct u theory (restriction u e endGiven used)

/-- §§59–60, GW 20, 96–99. The formula explicates the scope of agreement in the opening sentence
of §60. Quantification over the events of this world is the chosen rendering of the plural.
Realization of the agreement is not asserted. -/
theorem conformityToOurMorality :
    ∀ (E W V : Type) (ourGood : E → Prop) (inHarmonyWith stateConforms : W → E → Prop) (eventIn :
      V → W → Prop) (eventConforms : V → E → Prop), (∀ (w : W) (e : E), (ourGood e) →
      ((inHarmonyWith w e) ↔ (stateConforms w e) ∧ (∀ (v : V), (eventIn v w) → (eventConforms v
      e)))) → (∀ (w : W) (e : E), (ourGood e) → (inHarmonyWith w e) → (stateConforms w e) ∧ ¬(∃ (v
      : V), (eventIn v w) ∧ ¬eventConforms v e)) := by
  intro E W V ourGood inHarmonyWith stateConforms eventIn eventConforms sense w e moral harmony
  obtain ⟨state,events⟩ := (sense w e moral).mp harmony
  exact ⟨state,fun ⟨v,occurs,without⟩ => without (events v occurs)⟩

/-- §60, GW 20, 96–99. Hegel calls the infinite progress the contradiction perpetuated. The
first premise spells out the repeated deferral involved in this reading. The result is
conditional on deferral at every stage. -/
theorem postponingTheHarmony :
    ∀ (S : Type) (stage stillOught fulfilled tension : S → Prop) (later : S → S → Prop), (∀ (s :
      S), (stage s) → (stillOught s) ∧ ¬fulfilled s ∧ (∃ (t : S), (later s t) ∧ (stage t))) → (∀
      (s : S), (stillOught s) → ¬fulfilled s → (tension s)) → (∀ (s : S), (stage s) → (tension s)
      ∧ (∃ (t : S), (later s t) ∧ (tension t))) := by
  intro S stage stillOught fulfilled tension later progress conflict s here
  obtain ⟨ought,unreal,t,after,there⟩ := progress s here
  obtain ⟨again,openEnd,_⟩ := progress t there
  exact ⟨conflict s ought unreal,t,after,conflict t again openEnd⟩

/-- §60, GW 20, 96–99. The remark distinguishes a limit for us from a limit recognized by the
subject itself. Hegel understands the latter comparison to involve the idea of the universal,
the whole and the complete. -/
theorem knowingALimitationAsSuch :
    ∀ (C L I : Type) (knowsLimit : C → L → Prop) (comparesWith : C → L → I → Prop) (ideaOfWhole :
      I → Prop) (present : C → I → Prop) (beyondLimit : C → L → Prop), (∀ (c : C) (l : L),
      (knowsLimit c l) → (∃ (i : I), (comparesWith c l i) ∧ (ideaOfWhole i))) → (∀ (c : C) (l : L)
      (i : I), (comparesWith c l i) → (present c i)) → (∀ (c : C) (l : L) (i : I), (comparesWith c
      l i) → (ideaOfWhole i) → (beyondLimit c l)) → (∀ (c : C) (l : L), (knowsLimit c l) → (∃ (i :
      I), (ideaOfWhole i) ∧ (present c i) ∧ (comparesWith c l i)) ∧ (beyondLimit c l)) := by
  intro C L I knowsLimit comparesWith ideaOfWhole present beyondLimit compare available beyond c l recognized
  obtain ⟨i,relation,whole⟩ := compare c l recognized
  exact ⟨⟨i,whole,available c l i relation,relation⟩,beyond c l i relation whole⟩

/-- §60, GW 20, 96–99. The remark on §60 attributes to Kant the awakening of this consciousness
of inwardness. The conditional combines the limits of abstract inwardness with the refusal of
what remains external to reason. It leaves the positive source of determinate content open. -/
theorem theIndependenceOfReason :
    ∀ (D : Type) (knowledge moralLaw producedByAbstractReason external acceptedByReason : D →
      Prop), (∀ (d : D), (knowledge d) ∨ (moralLaw d) → ¬producedByAbstractReason d) → (∀ (d : D),
      (external d) → ¬acceptedByReason d) → (∀ (d : D), (knowledge d) ∨ (moralLaw d) →
      (acceptedByReason d) → ¬producedByAbstractReason d ∧ ¬external d) := by
  intro D knowledge moralLaw producedByAbstractReason external acceptedByReason abstract refusal d content accepts
  exact ⟨abstract d content,fun other => refusal d other accepts⟩

/-- §60, GW 20, 96–99. The remark on §60 uses pain to bring out the presence, in one subject, of
a universality extending beyond the particular determination felt as negative. The premises
apply to the self-maintenance of a living being in this context. -/
theorem painInTheLivingSubject :
    ∀ (S D : Type) (pain negativeParticular persistsIn : S → D → Prop) (senseOfLife : S → Prop)
      (tensionWithin : S → D → Prop), (∀ (s : S) (d : D), (pain s d) → (negativeParticular s d) ∧
      (persistsIn s d)) → (∀ (s : S) (d : D), (persistsIn s d) → (senseOfLife s)) → (∀ (s : S) (d
      : D), (senseOfLife s) → (negativeParticular s d) → (tensionWithin s d)) → (∀ (s : S), (∃ (d
      : D), (pain s d)) → (senseOfLife s) ∧ (∃ (d : D), (persistsIn s d) ∧ (negativeParticular s
      d) ∧ (tensionWithin s d))) := by
  intro S D pain negativeParticular persistsIn senseOfLife tensionWithin hurt living opposition s experienced
  obtain ⟨d,h⟩ := experienced
  obtain ⟨against,stays⟩ := hurt s d h
  have life := living s d stays
  exact ⟨life,d,stays,against,opposition s d life against⟩

/-- §60, GW 20, 96–99. The distinction between the content of the harmony and the status
assigned to it follows Hegel's formulation. The lack of reality is attached to what merely ought
to be in this passage. -/
theorem theHarmonyAsAnOught :
    ∀ (H : Type) (overcomesOpposition merelyOught merelyBelieved certainty objective
      oppositionReinstated : H → Prop), (∀ (h : H), (merelyOught h) → ¬objective h) → (∀ (h : H),
      (merelyBelieved h) → (certainty h)) → (∀ (h : H), (certainty h) → ¬objective h →
      (oppositionReinstated h)) → (∀ (h : H), (overcomesOpposition h) → (merelyOught h) →
      (merelyBelieved h) → (overcomesOpposition h) ∧ (certainty h) ∧ ¬objective h ∧
      (oppositionReinstated h)) := by
  intro H overcomesOpposition merelyOught merelyBelieved certainty objective oppositionReinstated ought belief divide h content duty faith
  have sure := belief h faith
  have unreal := ought h duty
  exact ⟨content,sure,unreal,divide h sure unreal⟩

end PhilosophyLean.HegelEncyclopedia.Harmony

namespace PhilosophyLean.HegelLogic.ReturnAndLimit

/-! ## 变的消逝，定在、界限与无限 -/

/-- GW 11, 250–252. The second premise is restricted to positing reflection. The last premise
spells out what Hegel calls presupposition on page 251. Independence concerns the source of this
return. -/
theorem theImmediatePresupposedOnlyInReturning :
    ∀ (R I : Type) (returnsFrom posits suspendsItsPositingOf presupposes independentOf : R → I →
      Prop), (∀ (r : R) (i : I), (returnsFrom r i) → (posits r i)) → (∀ (r : R) (i : I), (posits r
      i) → (suspendsItsPositingOf r i) ∧ ¬independentOf r i) → (∀ (r : R) (i : I), (posits r i) →
      (suspendsItsPositingOf r i) → (presupposes r i)) → (∀ (r : R) (i : I), (returnsFrom r i) →
      (presupposes r i) ∧ (posits r i) ∧ ¬independentOf r i) := by
  intro R I returnsFrom posits suspendsItsPositingOf presupposes independentOf cameToBe selfNegation asPresupposition r i ret
  have p := cameToBe r i ret
  obtain ⟨s,n⟩ := selfNegation r i p
  exact ⟨asPresupposition r i p s,p,n⟩

/-- GW 11, 251–252. The common witness expresses the point of the Gegenstoß. Arising here is the
constitution of a presupposition in reflection. -/
theorem goingBeyondWhatReflectionFinds :
    ∀ (R I : Type) (finds leaves arisesInLeaving arrivesAt : R → I → Prop), (∀ (r : R) (x : I),
      (finds r x) → (leaves r x)) → (∀ (r : R) (x : I), (finds r x) → (leaves r x) →
      (arisesInLeaving r x)) → (∀ (r : R) (x : I), (arisesInLeaving r x) → (arrivesAt r x)) → (∀
      (r : R), (∃ (x : I), (finds r x)) → (∃ (x : I), (finds r x) ∧ (leaves r x) ∧ (arrivesAt r
      x))) := by
  intro R I finds leaves arisesInLeaving arrivesAt departs arises reaches r h
  obtain ⟨x,f⟩ := h
  have d := departs r x f
  exact ⟨x,f,d,reaches r x (arises r x f d)⟩

/-- GW 11, 252–253. Restrict F to the two respects named in the account of the middle. The
exclusions represent the first, external way of taking the relation, which Hegel proceeds to
examine. -/
theorem theMiddleInExternalReflection :
    ∀ (X F : Type) (has : X → F → Prop) (given reflection middle : X) (immediacy determination :
      F), (has given immediacy) → ¬has given determination → (has reflection determination) → ¬has
      reflection immediacy → (∀ (f : F), (has given f) ∨ (has reflection f) → (has middle f)) →
      ((has middle immediacy) ∧ (has middle determination)) ∧ middle ≠ given ∧ middle ≠ reflection := by
  intro X F has given reflection middle immediacy determination gi gn rd rn joins
  have i := joins immediacy (.inl gi)
  have d := joins determination (.inr rd)
  exact ⟨⟨i,d⟩,fun e => gn (e ▸ d),fun e => rn (e ▸ i)⟩

/-- GW 11, 57. The first premise retains the unity of both moments in the result. The negative
conclusion about becoming alone would leave the positive content of the result unsettled. -/
theorem theVanishingOfVanishing :
    ∀ (R : Type) (resultOfBecoming differencePersists becomingPersists unity quietUnity : R →
      Prop), (∀ (r : R), (resultOfBecoming r) → (unity r) ∧ ¬differencePersists r) → (∀ (r : R),
      (becomingPersists r) → (differencePersists r)) → (∀ (r : R), (unity r) → ¬becomingPersists r
      → (quietUnity r)) → (∀ (r : R), (resultOfBecoming r) → ¬becomingPersists r ∧ (quietUnity r)) := by
  intro R resultOfBecoming differencePersists becomingPersists unity quietUnity result depends atRest r h
  obtain ⟨u,n⟩ := result r h
  have gone : ¬becomingPersists r := fun q => n (depends r q)
  exact ⟨gone,atRest r u gone⟩

/-- GW 11, 57–58. The immediacy belongs to the unity in the result. It is not the separate
immediacy lost by each sublated moment. The last premise follows Hegel’s introduction of Daseyn on
page 57. -/
theorem theImmediacyOfDeterminateBeing :
    ∀ (X : Type) (keptIn : X → X → Prop) (immediateUnity determinateBeing abstractNothing : X →
      Prop) (being nothing result : X), (keptIn being result) → (keptIn nothing result) →
      (immediateUnity result) → (∀ (x : X), (abstractNothing x) → (∀ (m : X), ¬keptIn m x)) → (∀
      (x : X), (immediateUnity x) → (keptIn being x) → (keptIn nothing x) → (determinateBeing x))
      → (determinateBeing result) ∧ ¬abstractNothing result ∧ (∃ (m : X), (keptIn m result)) := by
  intro X keptIn immediateUnity determinateBeing abstractNothing being nothing result b n u empty dasein
  exact ⟨dasein result u b n,fun h => empty result h being b,being,b⟩

/-- GW 11, 68–69. The witness y is taken from the account of being within itself on pages 67–68.
The proof shows the need for a limit, leaving open how a particular quality is specified. -/
theorem beingThisSomethingRequiresItsLimit :
    ∀ (X L : Type) (isThis beingWithinSelf : X → Prop) (otherCeasesIn : X → X → Prop)
      (limitAgainst : L → X → X → Prop), (∀ (x : X), (isThis x) → (beingWithinSelf x)) → (∀ (x :
      X), (beingWithinSelf x) → (∃ (y : X), (otherCeasesIn y x))) → (∀ (x y : X), (otherCeasesIn y
      x) → (∃ (l : L), (limitAgainst l x y))) → (∀ (x : X), (isThis x) → (∃ (y : X) (l : L),
      (otherCeasesIn y x) ∧ (limitAgainst l x y))) := by
  intro X L isThis beingWithinSelf otherCeasesIn limitAgainst within neg lim x h
  obtain ⟨y,o⟩ := neg x (within x h)
  obtain ⟨l,b⟩ := lim x y o
  exact ⟨y,l,o,b⟩

/-- GW 11, 68–69. Hegel’s description of a boundary as both termination and element is the premise
used at each step. Element here names a constitutive principle. No decomposition into point sets
is assumed. -/
theorem thePointWhereTheLineBegins :
    ∀ (X : Type) (boundaryOf endsAt beginsAt elementOf : X → X → Prop) (point line surface solid :
      X), (boundaryOf point line) → (boundaryOf line surface) → (boundaryOf surface solid) → (∀ (x
      y : X), (boundaryOf x y) → (endsAt y x) ∧ (elementOf x y)) → (beginsAt line point) →
      ((endsAt line point) ∧ (beginsAt line point)) ∧ ((elementOf point line) ∧ (elementOf
      line surface)) ∧ (elementOf surface solid) := by
  intro X boundaryOf endsAt beginsAt elementOf point line surface solid p l s principle start
  obtain ⟨stop,part⟩ := principle point line p
  exact ⟨⟨stop,start⟩,⟨part,(principle line surface l).2⟩,(principle surface solid s).2⟩

/-- GW 11, 70–72. Q is restricted to the determinations Hegel treats as constitutive in this
account of quality. The converse in the first premise reads page 72 as requiring what belongs to
the thing in these respects to be present in its constitution. -/
theorem constitutionAlsoBelongsToTheThing :
    ∀ (X Q : Type) (constitution belongsToNature : X → Q → Prop) (sameNature : X → X → Prop), (∀
      (x : X) (q : Q), (constitution x q) ↔ (belongsToNature x q)) → (∀ (x y : X), (sameNature x
      y) → (∀ (q : Q), (belongsToNature x q) → (belongsToNature y q))) → (∀ (x y : X) (q : Q),
      (constitution x q) → ¬constitution y q → ¬sameNature x y) := by
  intro X Q constitution belongsToNature sameNature corresponds preserves x y q before after same
  exact after ((corresponds y q).mpr (preserves x y same q ((corresponds x q).mp before)))

/-- GW 11, 71. The two clauses follow the example of herbs. The same determination, not merely
some further one, must be manifested in the relation. -/
theorem aPlantsPropertyInRelationToOtherThings :
    ∀ (X Q : Type) (characteristicOf : Q → X → Prop) (manifestInRelation : Q → X → X → Prop)
      (propertyOf : Q → X → Prop), (∀ (q : Q) (x : X), (propertyOf q x) ↔ (characteristicOf q x) ∧
      (∃ (y : X), (manifestInRelation q x y))) → (∀ (x : X), (∃ (q : Q) (y : X), (characteristicOf
      q x) ∧ (manifestInRelation q x y)) ↔ (∃ (q : Q), (propertyOf q x))) := by
  intro X Q characteristicOf manifestInRelation propertyOf account x
  constructor
  · rintro ⟨q,y,c,m⟩
    exact ⟨q,(account q x).mpr ⟨c,y,m⟩⟩
  · rintro ⟨q,h⟩
    obtain ⟨c,y,m⟩ := (account q x).mp h
    exact ⟨q,y,c,m⟩

/-- GW 11, 74–75. The single q is essential. Hegel says the determination is and is not in one and
the same respect. Distinct predicates for the two descriptions preserve the common reference but
formalize only part of that claim. -/
theorem theSameDeterminationInOughtAndRestriction :
    ∀ (X Q : Type) (ought ownDetermination presentAsNonBeing beyond restriction : X → Q → Prop),
      (∀ (x : X) (q : Q), (ought x q) → (ownDetermination x q) ∧ (presentAsNonBeing x q)) → (∀ (x
      : X) (q : Q), (ought x q) → (beyond x q)) → (∀ (x : X) (q : Q), (ownDetermination x q) →
      (presentAsNonBeing x q) → (beyond x q) → (restriction x q)) → (∀ (x : X), (∃ (q : Q), (ought
      x q)) → (∃ (q : Q), (ownDetermination x q) ∧ (restriction x q) ∧ (beyond x q))) := by
  intro X Q ought ownDetermination presentAsNonBeing beyond restriction two transcends asRestriction x h
  obtain ⟨q,o⟩ := h
  obtain ⟨d,n⟩ := two x q o
  have b := transcends x q o
  exact ⟨q,d,asRestriction x q d n b,b⟩

/-- GW 11, 75. The predicates record Hegel’s reasons for each saying. The formal conclusion
concerns the availability of the two reasons, without identifying ability with any particular
relation of accessibility. -/
theorem theTwoSayingsAboutAbility :
    ∀ (X Q : Type) (ought beyond remainsRestriction : X → Q → Prop) (groundForCan groundForCannot
      : X → Prop), (∀ (x : X) (q : Q), (ought x q) → (beyond x q) ∧ (remainsRestriction x q)) → (∀
      (x : X), (∃ (q : Q), (beyond x q)) → (groundForCan x)) → (∀ (x : X), (∃ (q : Q),
      (remainsRestriction x q)) → (groundForCannot x)) → (∀ (x : X), (∃ (q : Q), (ought x q)) →
      (groundForCan x) ∧ (groundForCannot x)) := by
  intro X Q ought beyond remainsRestriction groundForCan groundForCannot two positive negative x h
  obtain ⟨q,o⟩ := h
  obtain ⟨b,r⟩ := two x q o
  exact ⟨positive x ⟨q,b⟩,negative x ⟨q,r⟩⟩

/-- GW 11, 68, 76–77. This reconstruction supplies the bridge from the discussion of limited
individuals to the assertion about substance. It yields incompatibility with plurality. Existence
is a separate commitment. -/
theorem boundedIndividualsAndOneSubstance :
    ∀ (X L : Type) (substance subsistsThroughItself : X → Prop) (setsLimit : X → X → L → Prop)
      (dependsOn : X → X → Prop), (∀ (x : X), (substance x) → (subsistsThroughItself x)) → (∀ (x y
      : X), (substance x) → (substance y) → x ≠ y → (∃ (l : L), (setsLimit x y l))) → (∀ (x y : X)
      (l : L), (setsLimit x y l) → (dependsOn x y)) → (∀ (x y : X), (dependsOn x y) →
      ¬subsistsThroughItself x) → (∀ (x y : X), (substance x) → (substance y) → ¬(x ≠ y)) := by
  intro X L substance subsistsThroughItself setsLimit dependsOn itself apart bounds excludes x y sx sy d
  obtain ⟨l,b⟩ := apart x y sx sy d
  exact excludes x y (bounds x y l b) (itself x sx)

/-- GW 11, 65, 76. The scope of every negation is made explicit by requiring a reality of which it
is a limit. The last premise reads determinacy as negation in Hegel’s discussion of Spinoza. -/
theorem theSumOfDeterminateRealities :
    ∀ (R L : Type) (retained determinateReality : R → Prop) (limitOf : L → R → Prop)
      (includedNegation : L → Prop), (∀ (r : R), (determinateReality r) → (retained r)) → (∀ (r :
      R), (determinateReality r) → (∃ (l : L), (limitOf l r))) → (∀ (l : L) (r : R), (retained r)
      → (limitOf l r) → (includedNegation l)) → (∀ (r : R), (determinateReality r) → (∃ (l : L),
      (limitOf l r) ∧ (includedNegation l))) ∧ (∀ (l : L), (∃ (r : R), (determinateReality r) ∧
      (limitOf l r)) → (includedNegation l)) := by
  intro R L retained determinateReality limitOf includedNegation keep bounded neg
  constructor
  · intro r d
    obtain ⟨l,h⟩ := bounded r d
    exact ⟨l,h,neg l r (keep r d) h⟩
  · rintro l ⟨r,d,h⟩
    exact neg l r (keep r d) h

/-- GW 11, 80–81. The natural number counts repetitions of going beyond and finding a limit again.
There is no numerical measure of the limits, and a new occurrence need not have a new qualitative
content. -/
theorem theNewLimitAgainToBeSurpassed :
    ∀ (X : Type) (limit beyond : X → Prop) (crosses yields : X → X → Prop) (after : Nat → X →
      Prop), (∀ (x : X), (limit x) → (∃ (y : X), (crosses x y) ∧ (beyond y))) → (∀ (y : X),
      (beyond y) → (∃ (x : X), (yields y x) ∧ (limit x))) → (∃ (x : X), (after 0 x) ∧ (limit x)) →
      (∀ (n : Nat) (x y z : X), (after n x) → (crosses x y) → (yields y z) → (after (n + 1) z)) →
      (∀ (n : Nat), (∃ (x y : X), (after n x) ∧ (limit x) ∧ (crosses x y) ∧ (beyond y))) := by
  intro X limit beyond crosses yields after go arise start extend n
  induction n with
  | zero =>
    obtain ⟨x,a,l⟩ := start
    obtain ⟨y,c,b⟩ := go x l
    exact ⟨x,y,a,l,c,b⟩
  | succ n ih =>
    obtain ⟨x,y,a,_,c,b⟩ := ih
    obtain ⟨z,r,l⟩ := arise y b
    obtain ⟨w,d,t⟩ := go z l
    exact ⟨z,w,extend n x y z a c r,l,d,t⟩

/-- GW 11, 81–82. The last premise reads the very same going beyond from both sides. Containment
means that the other enters into the determination in question. The return to self further
requires the negation of otherness. -/
theorem howEachContainsItsOther :
    ∀ (X : Type) (finite infinite : X → Prop) (goesBeyond contains : X → X → Prop), (∀ (f : X),
      (finite f) → (∃ (i : X), (infinite i) ∧ (goesBeyond i f))) → (∀ (i : X), (infinite i) → (∃
      (f : X), (finite f) ∧ (goesBeyond i f))) → (∀ (i f : X), (goesBeyond i f) → (contains f i) ∧
      (contains i f)) → (∀ (f : X), (finite f) → (∃ (i : X), (infinite i) ∧ (contains f i) ∧
      (contains i f))) ∧ (∀ (i : X), (infinite i) → (∃ (f : X), (finite f) ∧ (contains i f) ∧
      (contains f i))) := by
  intro X finite infinite goesBeyond contains fin inf asMoments
  constructor
  · intro f h
    obtain ⟨i,iInf,g⟩ := fin f h
    exact ⟨i,iInf,asMoments i f g⟩
  · intro i h
    obtain ⟨f,fFin,g⟩ := inf i h
    exact ⟨f,fFin,(asMoments i f g).2,(asMoments i f g).1⟩

end PhilosophyLean.HegelLogic.ReturnAndLimit

namespace PhilosophyLean.HegelLogic.OneAndMany

/-! ## 一与多，排斥与吸引 -/

/-- GW 11, 87–88. The two clauses present a philosophical gloss on the question about quality.
Their shared x captures the point of the example. -/
theorem whatKindOfThing :
    ∀ (X Q : Type) (asksFor determinationOf forOne : Q → X → Prop), (∀ (q : Q) (x : X), (asksFor q
      x) → (determinationOf q x)) → (∀ (q : Q) (x : X), (asksFor q x) → (forOne q x)) → (∀ (x :
      X), (∃ (q : Q), (asksFor q x)) → (∃ (q : Q), (determinationOf q x) ∧ (forOne q x))) := by
  intro X Q asksFor determinationOf forOne ofThing forThing x h
  obtain ⟨q,a⟩ := h
  exact ⟨q,ofThing q x a,forThing q x a⟩

/-- GW 11, 88, 90. The last premise states the positive reading of the other which is present
without a separate existence. The absence of a limit supplies the negative step. -/
theorem noIndependentOtherForTheInfinite :
    ∀ (X : Type) (infinite independentExistence : X → Prop) (otherFor limits sublatedIn : X → X →
      Prop), (∀ (x y : X), (otherFor y x) → (independentExistence y) → (limits y x)) → (∀ (x : X),
      (infinite x) → (∀ (y : X), ¬limits y x)) → (∀ (x y : X), (otherFor y x) →
      ¬independentExistence y → (sublatedIn y x)) → (∀ (x y : X), (infinite x) → (otherFor y x) →
      ¬independentExistence y ∧ (sublatedIn y x)) := by
  intro X infinite independentExistence otherFor limits sublatedIn bound free kept x y i o
  have n : ¬independentExistence y := fun d => free x i y (bound x y o d)
  exact ⟨n,kept x y o n⟩

/-- GW 11, 91–92. The initial premise takes over the identification of the negation on page 92. It
does not identify the one with the void without qualification. -/
theorem oneAndVoidAsTheSameNegation :
    ∀ (X N : Type) (asBeing asNonBeing hasNegation : X → N → Prop) (one void : X), (∃ (n : N),
      (asBeing one n) ∧ (asNonBeing void n)) → (∀ (x : X) (n : N), (asBeing x n) ∨ (asNonBeing x
      n) → (hasNegation x n)) → (∃ (n : N), (hasNegation one n) ∧ (hasNegation void n) ∧ (asBeing
      one n) ∧ (asNonBeing void n)) := by
  intro X N asBeing asNonBeing hasNegation one void both form
  obtain ⟨n,b,v⟩ := both
  exact ⟨n,form one n (.inl b),form void n (.inr v),b,v⟩

/-- GW 11, 93. The last premise is a requirement on an explanation of motion in this passage. The
further interpretation of the void as negativity belongs to Hegel’s own assessment of atomism. -/
theorem theVoidAsSourceOfMotion :
    ∀ (A S : Type) (movesInto : A → S → Prop) (empty : S → Prop) (motionPresupposed
      accountsForOrigin : A → Prop), (∀ (a : A) (s : S), (movesInto a s) → (empty s)) → (∀ (a :
      A), (∃ (s : S), (movesInto a s)) → (motionPresupposed a)) → (∀ (a : A), (accountsForOrigin
      a) → ¬motionPresupposed a) → (∀ (a : A), (∃ (s : S), (movesInto a s)) → (∃ (s : S), (empty
      s) ∧ (movesInto a s)) ∧ ¬accountsForOrigin a) := by
  intro A S movesInto empty motionPresupposed accountsForOrigin free assumes requires a h
  obtain ⟨s,m⟩ := h
  exact ⟨⟨s,free a s m,m⟩,fun g => requires a g (assumes a ⟨s,m⟩)⟩

/-- GW 11, 92, 94. Sameness concerns the determination one. No premise identifies the immediate
ones with one another as individuals. -/
theorem whatIsRepelledIsAgainOne :
    ∀ (X : Type) (one : X → Prop) (repelsFromItself hasSameDetermination passesIntoOpposite : X →
      X → Prop), (∀ (x y : X), (one x) → (repelsFromItself x y) → (one y)) → (∀ (x y : X), (one x)
      → (one y) → (hasSameDetermination x y)) → (∀ (x y : X), (passesIntoOpposite x y) →
      ¬hasSameDetermination x y) → (∀ (x y : X), (one x) → (repelsFromItself x y) → (one y) ∧
      ¬passesIntoOpposite x y) := by
  intro X one repelsFromItself hasSameDetermination passesIntoOpposite again same opposite x y h r
  have a := again x y h r
  exact ⟨a,fun p => opposite x y p (same x y h a)⟩

/-- GW 11, 94–95. The first premise states the source of plurality. The second marks the initial
abstraction of the immediate ones before Hegel turns to reciprocal repulsion. -/
theorem pluralityInSelfRepulsion :
    ∀ (X : Type) (one generatesPlurality : X → Prop) (otherImmediateOne limits isForAnother : X →
      X → Prop), (∀ (x : X), (one x) → (generatesPlurality x)) → (∀ (x y : X), (otherImmediateOne
      y x) → ¬isForAnother x y) → (∀ (x y : X), (limits y x) → (isForAnother x y)) → (∀ (x : X),
      (one x) → (generatesPlurality x) ∧ (∀ (y : X), (otherImmediateOne y x) → ¬limits y x)) := by
  intro X one generatesPlurality otherImmediateOne limits isForAnother fromItself apart relation x h
  exact ⟨fromItself x h,fun y other l => apart x y other (relation x y l)⟩

/-- GW 11, 96. The argument needs the two determinations together. Self-repulsion is read as
exclusion of another only after they have been brought together in the same term. -/
theorem theRepelledOneAsOther :
    ∀ (X : Type) (immediateOne : X → Prop) (repelsFromItself isNonBeingOf otherOne excludes : X →
      X → Prop), (∀ (x y : X), (repelsFromItself x y) → (immediateOne y) ∧ (isNonBeingOf y x)) →
      (∀ (x y : X), (immediateOne y) → (isNonBeingOf y x) → (otherOne y x)) → (∀ (x y : X),
      (repelsFromItself x y) → (otherOne y x) → (excludes x y)) → (∀ (x : X), (∃ (y : X),
      (repelsFromItself x y)) → (∃ (y : X), (immediateOne y) ∧ (otherOne y x) ∧ (excludes x y))) := by
  intro X immediateOne repelsFromItself isNonBeingOf otherOne excludes both other external x h
  obtain ⟨y,r⟩ := h
  obtain ⟨i,n⟩ := both x y r
  have o := other x y i n
  exact ⟨y,i,o,external x y r o⟩

/-- GW 11, 96–97. The first premise is restricted to reciprocal exclusion. The reversal of
arguments in the second records whose being for another is at issue. -/
theorem howEachOneBecomesForAnother :
    ∀ (X : Type) (excludes forAnother : X → X → Prop), (∀ (x y : X), (excludes x y) → (excludes y
      x)) → (∀ (x y : X), (excludes x y) → (forAnother y x)) → (∀ (x y : X), (excludes x y) →
      (forAnother x y) ∧ (forAnother y x)) := by
  intro X excludes forAnother reciprocal sets x y h
  exact ⟨sets y x (reciprocal x y h),sets x y h⟩

/-- GW 11, 97. The positive relations come from reciprocal exclusion. Cancellation in the one’s
self-relation is a further textual premise, indexed by the same other in each case. -/
theorem forAnotherInTheOtherAndSublatedAtHome :
    ∀ (X : Type) (excludes forAnother cancelsInItself : X → X → Prop), (∀ (x y : X), (excludes x
      y) → (excludes y x)) → (∀ (x y : X), (excludes x y) → (forAnother y x)) → (∀ (x y : X),
      (excludes x y) → (forAnother x y) → (cancelsInItself x y)) → (∀ (x y : X), (excludes x y) →
      ((forAnother x y) ∧ (cancelsInItself x y)) ∧ ((forAnother y x) ∧ (cancelsInItself y x))) := by
  intro X excludes forAnother cancelsInItself reciprocal sets cancels x y h
  obtain ⟨a,b⟩ := howEachOneBecomesForAnother X excludes forAnother reciprocal sets x y h
  exact ⟨⟨a,cancels x y h a⟩,⟨b,cancels y x (reciprocal x y h) b⟩⟩

/-- GW 11, 97–98. The last premise gives the meaning assigned here to repulsion of repulsion. It
is a relation between the same ones that excluded each other. -/
theorem repulsionOfRepulsion :
    ∀ (X : Type) (excludes forAnother cancelsInItself attracts : X → X → Prop), (∀ (x y : X),
      (excludes x y) → (excludes y x)) → (∀ (x y : X), (excludes x y) → (forAnother y x)) → (∀ (x
      y : X), (excludes x y) → (forAnother x y) → (cancelsInItself x y)) → (∀ (x y : X),
      (forAnother x y) → (cancelsInItself x y) → (attracts x y)) → (∀ (x y : X), (excludes x y) →
      (attracts x y) ∧ (attracts y x)) := by
  intro X excludes forAnother cancelsInItself attracts reciprocal sets cancels attraction x y h
  obtain ⟨⟨a,c⟩,⟨b,d⟩⟩ := forAnotherInTheOtherAndSublatedAtHome X excludes forAnother cancelsInItself reciprocal sets cancels x y h
  exact ⟨attraction x y a c,attraction y x b d⟩

/-- GW 11, 99–100. The moments here are the immediate ones as sublated in the return. The
continuity premise expresses the interpretation Hegel gives to this coming together on page 100. -/
theorem theOneThatReturnsFromMany :
    ∀ (X : Type) (returnsFromMany attractingOne immediateOnly continuous : X → Prop) (momentIn : X
      → X → Prop), (∀ (x : X), (attractingOne x) → (returnsFromMany x)) → (∀ (x : X),
      (returnsFromMany x) → (∃ (y : X), (momentIn y x))) → (∀ (x : X), (immediateOnly x) → (∀ (y :
      X), ¬momentIn y x)) → (∀ (x : X), (returnsFromMany x) → (continuous x)) → (∀ (x : X),
      (attractingOne x) → (continuous x) ∧ ¬immediateOnly x ∧ (∃ (y : X), (momentIn y x))) := by
  intro X returnsFromMany attractingOne immediateOnly continuous momentIn returns keeps simple joins x a
  have r := returns x a
  obtain ⟨y,m⟩ := keeps x r
  exact ⟨joins x r,fun i => simple x i y m,y,m⟩

/-- GW 11, 100, 102. The difference would have to precede the relation of attraction. The proof
uses classical reasoning to pass from the impossibility of a non-attracting one to attraction by
each. -/
theorem allOnesEquallyAttract :
    ∀ (X : Type) (one attracts : X → Prop) (immediateDifference : X → X → Prop), (∀ (x y : X),
      (one x) → (one y) → (attracts x) → ¬attracts y → (immediateDifference x y)) → (∀ (x y : X),
      (one x) → (one y) → ¬immediateDifference x y) → (∃ (x : X), (one x) ∧ (attracts x)) → (∀ (y
      : X), (one y) → (attracts y)) := by
  intro X one attracts immediateDifference needs none existsOne y hy
  obtain ⟨x,hx,a⟩ := existsOne
  exact Classical.byContradiction (fun h => none x y hx hy (needs x y hx hy a h))

/-- GW 11, 100–101. The conclusion uses the characterization of preservation on page 101. It
concerns the many as themselves attracting, rather than a persistence of their initial immediacy. -/
theorem howTheManyArePreserved :
    ∀ (X : Type) (one attracts preserved : X → Prop) (immediateDifference : X → X → Prop), (∀ (x y
      : X), (one x) → (one y) → (attracts x) → ¬attracts y → (immediateDifference x y)) → (∀ (x y
      : X), (one x) → (one y) → ¬immediateDifference x y) → (∃ (x : X), (one x) ∧ (attracts x)) →
      (∀ (x : X), (one x) → (attracts x) → (preserved x)) → (∀ (x : X), (one x) → (attracts x) ∧
      (preserved x)) := by
  intro X one attracts preserved immediateDifference needs none existsOne kept x h
  have a := allOnesEquallyAttract X one attracts immediateDifference needs none existsOne x h
  exact ⟨a,kept x h a⟩

/-- GW 11, 101. The two premises about the other give one common determination. Hegel next
considers the being for another which the first one itself receives. -/
theorem whatExclusionDoes :
    ∀ (X : Type) (repels attracts excludes preservesItselfAgainst setsAsBeingForAnother : X → X →
      Prop), (∀ (x y : X), (repels x y) → (excludes x y)) → (∀ (x y : X), (excludes x y) →
      (setsAsBeingForAnother x y)) → (∀ (x y : X), (attracts x y) → (preservesItselfAgainst x y))
      → (∀ (x y : X), (preservesItselfAgainst x y) → (setsAsBeingForAnother x y)) → (∀ (x y : X),
      (repels x y) ∨ (attracts x y) → (setsAsBeingForAnother x y)) := by
  intro X repels attracts excludes preservesItselfAgainst setsAsBeingForAnother rep exclude att preserve x y h
  exact h.elim (fun r => exclude x y (rep x y r)) (fun a => preserve x y (att x y a))

/-- GW 11, 101. The two conclusions concern different terms. The one sets a determination in the
other and sublates what is thereby set in itself. -/
theorem whatTheOneCancelsInItself :
    ∀ (X : Type) (repels attracts excludes preservesItselfAgainst setsAsBeingForAnother
      cancelsItsOwnBeingForAnother : X → X → Prop), (∀ (x y : X), (repels x y) → (excludes x y)) →
      (∀ (x y : X), (excludes x y) → (setsAsBeingForAnother x y)) → (∀ (x y : X), (attracts x y) →
      (preservesItselfAgainst x y)) → (∀ (x y : X), (preservesItselfAgainst x y) →
      (setsAsBeingForAnother x y)) → (∀ (x y : X), (repels x y) → (cancelsItsOwnBeingForAnother x
      y)) → (∀ (x y : X), (attracts x y) → (cancelsItsOwnBeingForAnother x y)) → (∀ (x y : X),
      (repels x y) ∨ (attracts x y) → (setsAsBeingForAnother x y) ∧ (cancelsItsOwnBeingForAnother
      x y)) := by
  intro X repels attracts excludes preservesItselfAgainst setsAsBeingForAnother cancelsItsOwnBeingForAnother rep exclude att preserve cancelR cancelA x y h
  have prior := whatExclusionDoes X repels attracts excludes preservesItselfAgainst setsAsBeingForAnother rep exclude att preserve x y h
  exact ⟨prior,h.elim (cancelR x y) (cancelA x y)⟩

/-- GW 11, 101. The middle premise is Hegel’s explicit inclusion of all the ones. The conclusion
concerns the status of this one as an immediate one. -/
theorem theOneIncludedAmongTheMany :
    ∀ (X : Type) (one amongMany sublated resultOfAttraction : X → Prop), (∀ (x : X),
      (resultOfAttraction x) → (one x)) → (∀ (x : X), (one x) → (amongMany x)) → (∀ (x : X),
      (amongMany x) → (sublated x)) → (∀ (x : X), (resultOfAttraction x) → (amongMany x) ∧
      (sublated x)) ∧ ¬(∃ (x : X), (resultOfAttraction x) ∧ ¬sublated x) := by
  intro X one amongMany sublated resultOfAttraction becomes allOnes cancel
  have included : ∀ x, resultOfAttraction x → amongMany x ∧ sublated x := by
    intro x r
    have m := allOnes x (becomes x r)
    exact ⟨m,cancel x m⟩
  exact ⟨included,fun ⟨x,r,n⟩ => n (included x r).2⟩

/-- GW 11, 101–102. The second premise is restricted to the positing of this being for another. It
supplies the inference from the fate of a determination to that of the act. -/
theorem howAttractionSublatesItsOwnAct :
    ∀ (A Q : Type) (attraction : A → Prop) (posits sublates : A → Q → Prop) (sublatesAct : A → A →
      Prop), (∀ (a : A), (attraction a) → (∃ (q : Q), (posits a q) ∧ (sublates a q))) → (∀ (a b :
      A) (q : Q), (sublates a q) → (posits b q) → (sublatesAct a b)) → (∀ (a : A), (attraction a)
      → (sublatesAct a a)) := by
  intro A Q attraction posits sublates sublatesAct both act a h
  obtain ⟨q,p,s⟩ := both a h
  exact act a a q s p

/-- GW 11, 102–104. This is Hegel’s reconstruction of Kant. The third premise denies matter under
repulsion without attraction. The direction of inference is from matter to the forces, with a
classical step for attraction. -/
theorem inferringTheForcesFromGivenMatter :
    ∀ (X : Type) (matter impenetrable repulsion attraction : X → Prop), (∀ (x : X), (matter x) →
      (impenetrable x)) → (∀ (x : X), (impenetrable x) → (repulsion x)) → (∀ (x : X), (repulsion
      x) → ¬attraction x → ¬matter x) → (∀ (x : X), (matter x) → (repulsion x) ∧ (attraction x)) := by
  intro X matter impenetrable repulsion attraction touch rep alone x m
  have r := rep x (touch x m)
  exact ⟨r,Classical.byContradiction (fun no => alone x r no m)⟩

/-- GW 11, 104. The third premise is Hegel’s proposal that extension and cohesion make attraction
as available to reflection as impenetrability makes repulsion. -/
theorem extensionAndCohesionAlsoPerceived :
    ∀ (X : Type) (perceivedMatter perceivedImpenetrability perceivedExtension perceivedCohesion
      repulsion attraction : X → Prop), (∀ (x : X), (perceivedMatter x) →
      (perceivedImpenetrability x) ∧ (perceivedExtension x) ∧ (perceivedCohesion x)) → (∀ (x : X),
      (perceivedImpenetrability x) → (repulsion x)) → (∀ (x : X), (perceivedExtension x) →
      (perceivedCohesion x) → (attraction x)) → (∀ (x : X), (perceivedMatter x) → (repulsion x) ∧
      (attraction x)) := by
  intro X perceivedMatter perceivedImpenetrability perceivedExtension perceivedCohesion repulsion attraction senses rep att x m
  obtain ⟨i,e,c⟩ := senses x m
  exact ⟨rep x i,att x e c⟩

/-- GW 11, 105–106. The collapse premise belongs to the spatial picture considered by Hegel. The
conclusion uses classical reasoning and retains the very part that was given apart from the
centre. -/
theorem distinctPartsWithinTheSphereOfAttraction :
    ∀ (X P : Type) (attracted repelled : X → Prop) (place : X → P) (centre : P), (∀ (x : X),
      (attracted x) → ¬repelled x → (place x) = centre) → (∃ (x : X), (attracted x) ∧ (place x) ≠
      centre) → (∃ (x : X), (attracted x) ∧ (place x) ≠ centre ∧ (repelled x)) := by
  intro X P attracted repelled place centre collapse separate
  obtain ⟨x,a,n⟩ := separate
  exact ⟨x,a,n,Classical.byContradiction (fun h => n (collapse x a h))⟩

/-- GW 11, 106–107. The first two premises report the account Hegel is examining. The other two
read empty space in terms of the earlier logical relation of the ones. -/
theorem actingAcrossEmptySpace :
    ∀ (X : Type) (attraction repulsion leavesSpaceEmpty fillsSpace maintainsNegativeRelation
      removesNegativeRelation : X → Prop), (∀ (x : X), (attraction x) → (leavesSpaceEmpty x)) → (∀
      (x : X), (repulsion x) → (fillsSpace x)) → (∀ (x : X), (leavesSpaceEmpty x) →
      (maintainsNegativeRelation x)) → (∀ (x : X), (fillsSpace x) → (removesNegativeRelation x)) →
      (∀ (x : X), (attraction x) → (maintainsNegativeRelation x)) ∧ (∀ (x : X), (repulsion x) →
      (removesNegativeRelation x)) := by
  intro X attraction repulsion leavesSpaceEmpty fillsSpace maintainsNegativeRelation removesNegativeRelation leaves fills negative gone
  exact ⟨fun x a => negative x (leaves x a),fun x r => gone x (fills x r)⟩

/-- GW 11, 107. The two accounts are assumed on Hegel’s testimony. No orbital dynamics is supplied
on this page to establish their equal admissibility. -/
theorem contraryAssignmentsOfTheIncreasingForce :
    ∀ (E F : Type) (explainsUnequalSpeed : E → Prop) (increases decreases : E → F → Prop) (a b :
      E) (centripetal centrifugal : F), (∀ (e : E) (f : F), (increases e f) → ¬decreases e f) →
      (explainsUnequalSpeed a) → (explainsUnequalSpeed b) → (increases a centripetal) → (decreases
      a centrifugal) → (increases b centrifugal) → (decreases b centripetal) → ¬(∀ (e : E),
      (explainsUnequalSpeed e) → (increases e centripetal)) ∧ ¬(∀ (e : E), (explainsUnequalSpeed
      e) → (increases e centrifugal)) ∧ a ≠ b ∧ centripetal ≠ centrifugal := by
  intro E F explainsUnequalSpeed increases decreases a b centripetal centrifugal conflict ea eb ia da ib db
  exact ⟨fun h => conflict b centripetal (h b eb) db,fun h => conflict a centrifugal (h a ea) da,fun eq => conflict a centrifugal (eq.symm ▸ ib) da,fun eq => conflict a centripetal ia (eq.symm ▸ da)⟩

/-- GW 11, 109–110. The predicates name the uses of this land contrasted in Hegel’s example. Their
exclusion is local to a change described as the field becoming a meadow or a forest. -/
theorem theFieldAfterItsBoundaryIsMoved :
    ∀ (X : Type) (field meadow forest : X → Prop) (altersExtentOnly : X → X → Prop), (∀ (x y : X),
      (field x) → (altersExtentOnly x y) → (field y)) → (∀ (y : X), (meadow y) ∨ (forest y) →
      ¬field y) → (∀ (x y : X), (field x) → (meadow y) ∨ (forest y) → ¬altersExtentOnly x y) := by
  intro X field meadow forest altersExtentOnly remains changed x y f h a
  exact changed y h (remains x y f a)

/-- GW 11, 110. The variation is restricted to the range Hegel calls a more or less intense red.
He supplies no numerical measure of that range. -/
theorem aRedThatVariesInIntensity :
    ∀ (X : Type) (red blue : X → Prop) (strongerRed weakerRed : X → X → Prop) (sample : X), (red
      sample) → (∀ (x y : X), (red x) → (strongerRed x y) ∨ (weakerRed x y) → (red y)) → (∀ (x :
      X), (blue x) → ¬red x) → (∀ (y : X), (strongerRed sample y) ∨ (weakerRed sample y) → (red y)
      ∧ ¬blue y) := by
  intro X red blue strongerRed weakerRed sample r remains distinct y h
  have s := remains sample y r h
  exact ⟨s,fun b => distinct y b s⟩

/-- GW 11, 110. The last two premises say how the use of a term in an explanation carries over its
own definitional commitments. -/
theorem greaterAndLessAlreadyUseMagnitude :
    ∀ (D : Type) (uses presupposes : D → D → Prop) (definition increase decrease greater less
      magnitude : D), ((uses definition increase) ∨ (uses definition decrease)) → (uses increase
      greater) → (uses decrease less) → (uses greater magnitude) → (uses less magnitude) → (∀ (x y
      : D), (uses x y) → (presupposes x y)) → (∀ (x y z : D), (uses x y) → (presupposes y z) →
      (presupposes x z)) → ((presupposes increase magnitude) ∧ (presupposes decrease magnitude)) ∧
      (presupposes definition magnitude) := by
  intro D uses presupposes definition increase decrease greater less magnitude eitherUse g l gm lm direct through
  have a := through increase greater magnitude g (direct greater magnitude gm)
  have b := through decrease less magnitude l (direct less magnitude lm)
  exact ⟨⟨a,b⟩,eitherUse.elim (fun h => through definition increase magnitude h a) (fun h => through definition decrease magnitude h b)⟩

/-- GW 11, 252–254. The premise about coincidence expresses Hegel's account of self-negating
positing. Immanence refers to the immediate itself. The examples of reflective judgement occur in
the subsequent remark. -/
theorem externalReflectionAndItsBeginning :
    ∀ (M D : Type) (beginsFrom positsAsOther negatesThisPositing coincidesWith immanentIn : M → D
      → Prop), (∀ (m : M) (d : D), (beginsFrom m d) → (positsAsOther m d) ∧ (negatesThisPositing m
      d)) → (∀ (m : M) (d : D), (positsAsOther m d) → (negatesThisPositing m d) → (coincidesWith m
      d)) → (∀ (m : M) (d : D), (coincidesWith m d) → (immanentIn m d)) → (∀ (m : M) (d : D),
      (beginsFrom m d) → (coincidesWith m d) ∧ (immanentIn m d)) := by
  intro M D starts posits cancels agrees internal action same inside m d h
  obtain ⟨p,n⟩ := action m d h
  have c := same m d p n
  exact ⟨c,inside m d c⟩

/-- GW 11, 255–257. Sublation in respect of positedness and subsistence through self-reflection
are separately specified. Neither is treated as the logical negation of the other. -/
theorem theTwoSidesOfReflectedDetermination :
    ∀ (D : Type) (reflected posited reflectedIntoSelf sublated subsists hasOthernessWithin : D →
      Prop), (∀ (d : D), (reflected d) → (posited d) ∧ (reflectedIntoSelf d)) → (∀ (d : D),
      (posited d) → (sublated d)) → (∀ (d : D), (reflectedIntoSelf d) → (subsists d)) → (∀ (d :
      D), (posited d) → (reflectedIntoSelf d) → (hasOthernessWithin d)) → (∀ (d : D), (reflected
      d) → (sublated d) ∧ (subsists d) ∧ (hasOthernessWithin d)) := by
  intro D reflected posited intoSelf sublated subsists within both suspended holds includes d h
  obtain ⟨p,r⟩ := both d h
  exact ⟨suspended d p,holds d r,includes d p r⟩

/-- GW 11, 95–96. This is Hegel’s reading of Leibniz. Independence comes from the premise about
internal development. The shared time marks the simultaneity he mentions. -/
theorem simultaneousChangesOfMonads :
    ∀ (M T : Type) (changes developsWithin : M → T → Prop) (arisesFromAnother : M → M → T → Prop),
      (∀ (m : M) (t : T), (changes m t) → (developsWithin m t)) → (∀ (m : M) (t : T),
      (developsWithin m t) → (∀ (k : M), k ≠ m → ¬arisesFromAnother m k t)) → (∀ (x y : M) (t :
      T), x ≠ y → (changes x t) → (changes y t) → ¬arisesFromAnother x y t ∧ ¬arisesFromAnother y
      x t) := by
  intro M T changes developsWithin arisesFromAnother internal free x y t ne a b
  exact ⟨free x t (internal x t a) y (Ne.symm ne),free y t (internal y t b) x ne⟩

end PhilosophyLean.HegelLogic.OneAndMany

namespace PhilosophyLean.HegelEncyclopedia.DirectKnowledge

/-- §§61–62, GW 20, 100–102. The remark on §62 reports the polemic Hegel attributes to Jacobi.
Mediation is restricted there to mediation by something else. The result concerns the content
supplied by explanation so restricted. -/
theorem conditionedConditions :
    ∀ (X : Type) (explained conditioned unconditioned : X → Prop) (conditionOf : X → X → Prop), (∀
      (x : X), (explained x) → (∃ (y : X), (conditionOf y x) ∧ y ≠ x)) → (∀ (x y : X),
      (conditionOf y x) → (conditioned y)) → (∀ (y : X), (unconditioned y) → ¬conditioned y) → (∀
      (x : X), (explained x) → (∃ (y : X), (conditionOf y x) ∧ y ≠ x ∧ (conditioned y)) ∧ ¬(∃ (z :
      X), (conditionOf z x) ∧ (unconditioned z))) := by
  intro X explained conditioned unconditioned conditionOf explanation depends excludes x known
  obtain ⟨y,link,other⟩ := explanation x known
  exact ⟨⟨y,link,other,depends x y link⟩,fun ⟨z,rel,u⟩ => excludes z u (depends x z rel)⟩

/-- §§62–63, GW 20, 100–103. The exclusion of mediation belongs to the position Hegel is
presenting. He later challenges this restriction. Faith here is the designation given to
immediate knowledge of God in §63. -/
theorem faithAsImmediateKnowledge :
    ∀ (K : Type) (knowsGod finiteContent mediated immediate faith knowledge : K → Prop), (∀ (k :
      K), (mediated k) → (finiteContent k)) → (∀ (k : K), (knowsGod k) → (knowledge k) ∧
      ¬finiteContent k) → (∀ (k : K), (knowledge k) → ¬mediated k → (immediate k)) → (∀ (k : K),
      (knowsGod k) → (immediate k) → (faith k)) → (∀ (k : K), (knowsGod k) → ¬mediated k ∧
      (immediate k) ∧ (faith k) ∧ (knowledge k)) := by
  intro K knowsGod finiteContent mediated immediate faith knowledge finite divine classify name k knows
  obtain ⟨cognition,infinite⟩ := divine k knows
  have no : ¬mediated k := fun h => infinite (finite k h)
  have direct := classify k cognition no
  exact ⟨no,direct,name k knows direct,cognition⟩

/-- §66, GW 20, 107–108. The example supplies the specific history required for the account of
acquired immediacy. No claim is made about the history of every possible solution. -/
theorem theMathematiciansReadySolution :
    ∀ (K A : Type) (readilyPresent acquiredThroughMediation familiarSolution : K → Prop)
      (resultsFrom : K → A → Prop) (analysis mediatedActivity : A → Prop), (∀ (k : K) (a : A),
      (resultsFrom k a) → (mediatedActivity a) → (acquiredThroughMediation k)) → (∀ (k : K),
      (familiarSolution k) → (readilyPresent k) ∧ (∃ (a : A), (resultsFrom k a) ∧ (analysis a))) →
      (∀ (a : A), (analysis a) → (mediatedActivity a)) → (∃ (k : K), (familiarSolution k)) → (∃ (k
      : K), (familiarSolution k) ∧ (readilyPresent k) ∧ (acquiredThroughMediation k)) ∧ ¬(∀ (x :
      K), (readilyPresent x) → ¬acquiredThroughMediation x) := by
  intro K A readilyPresent acquiredThroughMediation familiarSolution resultsFrom analysis mediatedActivity product familiar complex existsSolution
  obtain ⟨k,known⟩ := existsSolution
  obtain ⟨ready,a,fromAnalysis,process⟩ := familiar k known
  obtain ⟨direct,acquired,compatible⟩ := immediacyAsTheResultOfMediation K A readilyPresent acquiredThroughMediation resultsFrom mediatedActivity product k ready ⟨a,fromAnalysis,complex a process⟩
  exact ⟨⟨k,known,direct,acquired⟩,compatible⟩

/-- §§67–68, GW 20, 108–110. Hegel invokes education as a necessary condition and mentions the
continuing obligation attached to baptism. This premise goes beyond the claim that some
acquisition once preceded an immediate conviction. -/
theorem educationAndImmediateConviction :
    ∀ (K E : Type) (religiousOrEthical conscious immediate : K → Prop) (requiresFormation
      mediatedBy : K → E → Prop), (∀ (k : K), (religiousOrEthical k) → (conscious k) → (∃ (e : E),
      (requiresFormation k e))) → (∀ (k : K) (e : E), (requiresFormation k e) → (mediatedBy k e))
      → (∀ (k : K), (religiousOrEthical k) → (conscious k) → (immediate k) → (immediate k) ∧ (∃ (e
      : E), (requiresFormation k e) ∧ (mediatedBy k e))) := by
  intro K E religiousOrEthical conscious immediate requiresFormation mediatedBy education mediation k religious known direct
  obtain ⟨e,needed⟩ := education k religious known
  exact ⟨direct,e,needed,mediation k e needed⟩

/-- §§64, 69–70, GW 20, 104–106, 110–111. The two premises identifying the other term are
specific to this unity. The argument in §70 concerns the relation between the determinations
inside what is described as immediate knowledge. -/
theorem theIdeaAndBeingThroughOneAnother :
    ∀ (D : Type) (trueInUnity trueAlone : D → Prop) (needsOther mediatedThrough : D → D → Prop)
      (idea being : D), (trueInUnity idea) → (trueInUnity being) → ¬trueAlone idea → ¬trueAlone
      being → ((trueInUnity idea) → ¬trueAlone idea → (needsOther idea being)) → ((trueInUnity
      being) → ¬trueAlone being → (needsOther being idea)) → (∀ (x y : D), (needsOther x y) →
      (mediatedThrough x y)) → (mediatedThrough idea being) ∧ (mediatedThrough being idea) := by
  intro D trueInUnity trueAlone needsOther mediatedThrough idea being thought actual thoughtAlone beingAlone dependsI dependsB mediation
  exact ⟨mediation idea being (dependsI thought thoughtAlone),mediation being idea (dependsB actual beingAlone)⟩

/-- §71, GW 20, 111–113. The remark distinguishes agreement as a fact from comprehending why a
content is necessary. The antecedent grants universal agreement without taking Hegel's
historical examples as evidence for it. -/
theorem consensusAndNecessity :
    ∀ (P C : Type) (finds : P → C → Prop) (agreement presumption separatesContingent
      knowsNecessary : C → Prop), (∀ (c : C), (∀ (p : P), (finds p c)) → (agreement c)) → (∀ (c :
      C), (agreement c) → (presumption c)) → (∀ (c : C), (knowsNecessary c) → (separatesContingent
      c)) → (∀ (c : C), (∀ (p : P), (finds p c)) → ¬separatesContingent c → (presumption c) ∧
      ¬knowsNecessary c) := by
  intro P C finds agreement presumption separatesContingent knowsNecessary common weight reflection c all omitted
  exact ⟨weight c (common c all),fun h => omitted (reflection c h)⟩

/-- §§73–74, GW 20, 113–114. The exclusion of mediation is a condition of the restricted
position described in §73. Section 74 brings mediation into the content of knowledge of God as
spirit. -/
theorem knowingGodAsSpirit :
    ∀ (K : Type) (knowsAsSpirit knowsSelfMediation includesMediation knowsOnlyThatGodIs : K →
      Prop), (∀ (k : K), (knowsAsSpirit k) → (knowsSelfMediation k)) → (∀ (k : K),
      (knowsSelfMediation k) → (includesMediation k)) → (∀ (k : K), (knowsOnlyThatGodIs k) →
      ¬includesMediation k) → (∀ (k : K), (knowsAsSpirit k) → (includesMediation k)) ∧ (∀ (k : K),
      (knowsOnlyThatGodIs k) → ¬knowsAsSpirit k) := by
  intro K knowsAsSpirit knowsSelfMediation includesMediation knowsOnlyThatGodIs spirit content bare
  have needed := fun k h => content k (spirit k h)
  exact ⟨needed,fun k only h => bare k only (needed k h)⟩

/-- §§74–75, GW 20, 114–115. The transition to self-mediation requires the further premise taken
from the close of §74. This is the sense in which Hegel can speak of mediation cancelling itself
in §75. -/
theorem mediationThatSublatesItself :
    ∀ (C : Type) (trueContent finite mediatedByAnother selfMediating immediateSelfRelation : C →
      Prop), (∀ (c : C), (trueContent c) → ¬finite c) → (∀ (c : C), (mediatedByAnother c) →
      (finite c)) → (∀ (c : C), (trueContent c) → ¬mediatedByAnother c → (selfMediating c)) → (∀
      (c : C), (selfMediating c) → (immediateSelfRelation c)) → (∀ (c : C), (trueContent c) →
      ¬mediatedByAnother c ∧ (selfMediating c) ∧ (immediateSelfRelation c)) := by
  intro C trueContent finite mediatedByAnother selfMediating immediateSelfRelation infinite external inner immediate c truth
  have no : ¬mediatedByAnother c := fun h => infinite c truth (external c h)
  have self := inner c truth no
  exact ⟨no,self,immediate c self⟩

end PhilosophyLean.HegelEncyclopedia.DirectKnowledge

namespace PhilosophyLean.HegelLogic.PureQuantity

/-! ## 纯量与可分性。第二二律背反对读康德《纯粹理性批判》 -/

/-- GW 11, 113. The premises state why Hegel treats time as continuous in its passing. The
predicate of pure quantity selects the aspect in which space and time are examples here. -/
theorem spaceAndTimeAsExamplesOfPureQuantity :
    ∀ (X : Type) (externalToItself uninterrupted vanishingOfVanishing renewsItself
      exhibitsPureQuantity : X → Prop) (space time : X), (externalToItself space) → (uninterrupted
      space) → (externalToItself time) → (vanishingOfVanishing time) → (∀ (x : X),
      (vanishingOfVanishing x) → (renewsItself x)) → (∀ (x : X), (renewsItself x) → (uninterrupted
      x)) → (∀ (x : X), (externalToItself x) → (uninterrupted x) → (exhibitsPureQuantity x)) →
      (exhibitsPureQuantity space) ∧ (exhibitsPureQuantity time) := by
  intro X externalToItself uninterrupted vanishingOfVanishing renewsItself exhibitsPureQuantity space time se sc te v renew flow sample
  exact ⟨sample space se sc,sample time te (flow time (renew time v))⟩

/-- GW 11, 108–109, 111. Joined names the unity reached in the discussion of attraction.
Continuity here means the self-equality of what is outside itself in the many. -/
theorem attractionAsContinuityInQuantity :
    ∀ (X : Type) (joined many selfEqual uninterrupted continuous : X → Prop), (∀ (x : X), (joined
      x) → (many x) ∧ (selfEqual x)) → (∀ (x : X), (joined x) → (uninterrupted x)) → (∀ (x : X),
      (many x) → (selfEqual x) → (uninterrupted x) → (continuous x)) → (∀ (x : X), (joined x) →
      (continuous x) ∧ (many x)) := by
  intro X joined many selfEqual uninterrupted continuous unity noBreak account x j
  obtain ⟨m,s⟩ := unity x j
  exact ⟨account x m s (noBreak x j),m⟩

/-- GW 11, 111–112. The first premise restricts discretion to the moment of the continuous
quantity under discussion. The second makes explicit why the earlier figure of ones in the void no
longer applies. -/
theorem discretionAsDistinguishability :
    ∀ (X : Type) (discreteMoment distinguishable separatedByVoid interrupted : X → Prop), (∀ (x :
      X), (discreteMoment x) → (distinguishable x) ∧ ¬interrupted x) → (∀ (x : X),
      (separatedByVoid x) → (interrupted x)) → (∀ (x : X), (discreteMoment x) → (distinguishable
      x) ∧ ¬separatedByVoid x) := by
  intro X discreteMoment distinguishable separatedByVoid interrupted here gap x h
  obtain ⟨d,c⟩ := here x h
  exact ⟨d,fun v => c (gap x v)⟩

/-- GW 11, 112–113. M indexes ways of considering the same quantity. The six descriptions are
taken from the Latin quoted by Hegel, who introduces it as a contrast between conception and mere
representation. -/
theorem quantityInImaginationAndIntellect :
    ∀ (M : Type) (finite divisible composite infinite unique indivisible : M → Prop)
      (inImagination asSubstance : M), (finite inImagination) → (divisible inImagination) →
      (composite inImagination) → (infinite asSubstance) → (unique asSubstance) → (indivisible
      asSubstance) → (∀ (m : M), (indivisible m) → ¬divisible m) → ((finite inImagination) ∧
      (composite inImagination)) ∧ ((infinite asSubstance) ∧ (unique asSubstance)) ∧ inImagination
      ≠ asSubstance := by
  intro M finite divisible composite infinite unique indivisible inImagination asSubstance f d c i u n excludes
  exact ⟨⟨f,c⟩,⟨i,u⟩,fun eq => excludes asSubstance n (eq ▸ d)⟩

/-- GW 11, 113. The common witness belongs to Hegel’s own gloss. Leibniz’s sentence as quoted only
calls real identity not altogether improbable. -/
theorem matterAsQuantityInExternalExistence :
    ∀ (F X : Type) (thoughtDetermination inExternalExistence : F → X → Prop) (determinationOf : F
      → X → Prop) (quantity matter : X), (∃ (d : F), (thoughtDetermination d quantity) ∧
      (inExternalExistence d matter)) → (∀ (d : F) (x : X), (thoughtDetermination d x) ∨
      (inExternalExistence d x) → (determinationOf d x)) → (∃ (d : F), (determinationOf d
      quantity) ∧ (determinationOf d matter) ∧ (inExternalExistence d matter)) := by
  intro F X thoughtDetermination inExternalExistence determinationOf quantity matter same form
  obtain ⟨d,q,m⟩ := same
  exact ⟨d,form d quantity (.inl q),form d matter (.inr m),m⟩

/-- GW 11, 115–116. The second premise concerns explaining composition as such. Hegel allows that
in the case of a particular compound the constituent named may itself be composite. -/
theorem whatTheInkAnswerRepeats :
    ∀ (X : Type) (composite callsForExplanation settlesCompositionAsSuch : X → Prop)
      (proposedAsConstituent : X → X → Prop), (∀ (x : X), (composite x) → (callsForExplanation x))
      → (∀ (x y : X), (proposedAsConstituent y x) → (settlesCompositionAsSuch y) →
      ¬callsForExplanation y) → (∀ (x y : X), (composite x) → (proposedAsConstituent y x) →
      (composite y) → (callsForExplanation x) ∧ (callsForExplanation y) ∧
      ¬settlesCompositionAsSuch y) := by
  intro X composite callsForExplanation settlesCompositionAsSuch proposedAsConstituent asks settles x y cx yx cy
  have c := asks y cy
  exact ⟨asks x cx,c,fun h => settles x y yx h c⟩

/-- GW 11, 116–117. This inference isolates the commitment in the parenthesis identified by Hegel.
It establishes a simple remainder. A distribution of such parts over every given composite is a
further claim. -/
theorem whatRemainsWhenCompositionIsRemoved :
    ∀ (X S : Type) (stripped : S → Prop) (substantial simple composite : X → Prop) (remains : S →
      X → Prop), (∃ (s : S), (stripped s)) → (∀ (s : S), (stripped s) → (∃ (x : X), (substantial
      x) ∧ (remains s x))) → (∀ (s : S) (x : X), (stripped s) → (remains s x) → ¬composite x) → (∀
      (x : X), (substantial x) → ¬composite x → (simple x)) → (∃ (s : S) (x : X), stripped s ∧ substantial x ∧ remains s x ∧
      (simple x)) := by
  intro X S stripped substantial simple composite remains possible stays gone basic
  obtain ⟨s,p⟩ := possible
  obtain ⟨x,h,r⟩ := stays s p
  exact ⟨s,x,p,h,r,basic x h (gone s x p r)⟩

/-- GW 11, 117–118. The dependencies record Hegel’s reading of the parenthesis and the closing
sentence. Calling a relation contingent and calling it an external state are taken to carry the
same commitment here. -/
theorem theClaimUsedAgainInTheConclusion :
    ∀ (P : Type) (presupposes : P → P → Prop) (conclusion simplicity removal contingency : P),
      (presupposes conclusion simplicity) → (presupposes simplicity removal) → (presupposes
      removal contingency) → (∀ (a b c : P), (presupposes a b) → (presupposes b c) → (presupposes
      a c)) → (presupposes simplicity contingency) ∧ (presupposes conclusion contingency) := by
  intro P presupposes conclusion simplicity removal contingency a b c trans
  have used := trans simplicity removal contingency b c
  exact ⟨used,trans conclusion simplicity contingency a used⟩

/-- GW 11, 118–119. X ranges over the real constituents posited in the spatial argument. The
passage from occupying space to having a manifold within oneself is an explicit premise from the
quoted antithesis. -/
theorem anAllegedlySimplePartOccupyingSpace :
    ∀ (X : Type) (substantialPart occupiesSpace manifold composite simple : X → Prop), (∀ (x : X),
      (substantialPart x) → (occupiesSpace x)) → (∀ (x : X), (occupiesSpace x) → (manifold x)) →
      (∀ (x : X), (manifold x) → (composite x)) → (∀ (x : X), (simple x) → ¬composite x) → (∀ (x :
      X), (substantialPart x) → ¬simple x) := by
  intro X substantialPart occupiesSpace manifold composite simple spatial many comp excludes x p s
  exact excludes x s (comp x (many x (spatial x p)))

/-- GW 11, 118–119. The third premise belongs to Hegel’s criticism. Kant’s own note at AA III 305
concerns appearances and the conditions that make them possible. -/
theorem whatIsExternalToTheSubstances :
    ∀ (R : Type) (externalToSubstance determinesNature : R → Prop) (conditionOf : R → R → Prop)
      (composition spatiality : R), (externalToSubstance composition) → (conditionOf spatiality
      composition) → (∀ (r : R), (conditionOf r composition) → (externalToSubstance composition) →
      (externalToSubstance r)) → (∀ (r : R), (externalToSubstance r) → ¬determinesNature r) →
      (externalToSubstance spatiality) ∧ ¬determinesNature spatiality := by
  intro R externalToSubstance determinesNature conditionOf composition spatiality ext cond carries outside
  have s := carries spatiality cond ext
  exact ⟨s,outside spatiality s⟩

/-- GW 11, 116–120. The two inferences share their predicates for simple and composite. The
conclusion specifies where their domains must come apart if both are used, a point illuminated by
Kant’s notes at AA III 304–305. -/
theorem whatItTakesToApplyBothArgumentsToTheSameThing :
    ∀ (X S : Type) (stripped : S → Prop) (substantial simple composite : X → Prop) (remains : S →
      X → Prop) (spatialPart occupiesSpace manifold : X → Prop), (∃ (s : S), (stripped s)) → (∀ (s
      : S), (stripped s) → (∃ (x : X), (substantial x) ∧ (remains s x))) → (∀ (s : S) (x : X),
      (stripped s) → (remains s x) → ¬composite x) → (∀ (x : X), (substantial x) → ¬composite x →
      (simple x)) → (∀ (x : X), (spatialPart x) → (occupiesSpace x)) → (∀ (x : X), (occupiesSpace
      x) → (manifold x)) → (∀ (x : X), (manifold x) → (composite x)) → (∀ (x : X), (simple x) →
      ¬composite x) → (∃ (x : X), (substantial x) ∧ (simple x) ∧ ¬spatialPart x) := by
  intro X S stripped substantial simple composite remains spatialPart occupiesSpace manifold possible stays gone basic spatial many comp excludes
  obtain ⟨_,x,_,q,_,s⟩ := whatRemainsWhenCompositionIsRemoved X S stripped substantial simple composite remains possible stays gone basic
  exact ⟨x,q,s,fun p => anAllegedlySimplePartOccupyingSpace X spatialPart occupiesSpace manifold composite simple spatial many comp excludes x p s⟩

/-- GW 11, 117–119. This distinction comes from Kant’s note at AA III 304, lines 3–11, read
alongside Hegel’s objection on page 117. Separate givenness here means independently of this
whole, at least in thought. -/
theorem compositionAndThePartsOfSpace :
    ∀ (X : Type) (constituentOfComposite spatialPart separatelyGiven possibleOnlyWithinWhole : X →
      Prop), (∀ (x : X), (constituentOfComposite x) → (separatelyGiven x)) → (∀ (x : X),
      (spatialPart x) → (possibleOnlyWithinWhole x)) → (∀ (x : X), (possibleOnlyWithinWhole x) →
      ¬separatelyGiven x) → (∀ (x : X), (spatialPart x) → ¬constituentOfComposite x) := by
  intro X constituentOfComposite spatialPart separatelyGiven possibleOnlyWithinWhole independent whole excludes x part elem
  exact excludes x (whole x part) (independent x elem)

/-- GW 11, 118–119. The dependency is Kant’s, AA III 304, lines 12–16. The premise about the
disappearance of space is also taken from the note to the thesis. -/
theorem thePointRequiresASpace :
    ∀ (P S : Type) (pointRemains : P → Prop) (spaceRemains : S → Prop) (boundaryOf : P → S →
      Prop), (∀ (p : P), (pointRemains p) → (∃ (s : S), (spaceRemains s) ∧ (boundaryOf p s))) →
      ¬(∃ (s : S), (spaceRemains s)) → ¬(∃ (p : P), (pointRemains p)) := by
  intro P S pointRemains spaceRemains boundaryOf needs noSpace h
  obtain ⟨p,r⟩ := h
  obtain ⟨s,rem,_⟩ := needs p r
  exact noSpace ⟨s,rem⟩

/-- GW 11, 119. Compare Hegel’s remark on microscopes and knives with the second part of Kant’s
antithesis at AA III 303, lines 3–22. The inference concerns what a perception can establish. -/
theorem whatWouldCertifyAbsoluteSimplicity :
    ∀ (P : Type) (noManifoldNoticed showsImpossibilityOfManifold certifiesSimplicity : P → Prop),
      (∀ (p : P), (certifiesSimplicity p) → (showsImpossibilityOfManifold p)) → (∀ (p : P),
      (noManifoldNoticed p) → ¬showsImpossibilityOfManifold p) → (∀ (p : P), (noManifoldNoticed p)
      → ¬certifiesSimplicity p) := by
  intro P noManifoldNoticed showsImpossibilityOfManifold certifiesSimplicity needed insufficient p n h
  exact insufficient p n (needed p h)

/-- GW 11, 119–120. The relation is possible proper parthood. Reapplying the divisibility premise
to a possible part never requires an actual completed division into parts. -/
theorem divisionWithoutAnUltimateAtom :
    ∀ (X : Type) (withinContinuum indivisible : X → Prop) (possiblePart : X → X → Prop), (∀ (x :
      X), (withinContinuum x) → (∃ (y : X), (possiblePart y x) ∧ (withinContinuum y))) → (∀ (x :
      X), (indivisible x) → (∀ (y : X), ¬possiblePart y x)) → (∀ (x : X), (withinContinuum x) → (∃
      (y : X), (possiblePart y x) ∧ ¬indivisible y)) := by
  intro X withinContinuum indivisible possiblePart divides atomic x c
  obtain ⟨y,p,d⟩ := divides x c
  obtain ⟨z,q,_⟩ := divides y d
  exact ⟨y,p,fun a => atomic y a z q⟩

/-- GW 11, 112, 122. Places are used to express the scope of Hegel’s allenthalben. The inference
does not assume an actual decomposition of the continuum into ones. -/
theorem onePossibleThroughoutTheContinuum :
    ∀ (X P : Type) (continuous retainsPrincipleOfOne : X → Prop) (placeIn canSetOneAt : P → X →
      Prop), (∀ (x : X), (continuous x) → (retainsPrincipleOfOne x)) → (∀ (x : X),
      (retainsPrincipleOfOne x) → (∀ (p : P), (placeIn p x) → (canSetOneAt p x))) → (∀ (x : X),
      (continuous x) → ¬(∃ (p : P), (placeIn p x) ∧ ¬canSetOneAt p x)) := by
  intro X P continuous retainsPrincipleOfOne placeIn canSetOneAt keeps allPlaces x c h
  obtain ⟨p,i,n⟩ := h
  exact n (allPlaces x (keeps x c) p i)

/-- GW 11, 121–122. The two routes depend on what Hegel says respectively about the possibility of
the one and the equality of the many ones. -/
theorem bothMagnitudesContainBothMoments :
    ∀ (X : Type) (continuousMagnitude discreteMagnitude hasContinuity hasDiscretion hasCommonUnit
      makesOnePossible : X → Prop), (∀ (x : X), (continuousMagnitude x) → (hasContinuity x) ∧
      (makesOnePossible x)) → (∀ (x : X), (discreteMagnitude x) → (hasDiscretion x) ∧
      (hasCommonUnit x)) → (∀ (x : X), (makesOnePossible x) → (hasDiscretion x)) → (∀ (x : X),
      (hasCommonUnit x) → (hasContinuity x)) → (∀ (x : X), (continuousMagnitude x) ∨
      (discreteMagnitude x) → (hasContinuity x) ∧ (hasDiscretion x)) := by
  intro X continuousMagnitude discreteMagnitude hasContinuity hasDiscretion hasCommonUnit makesOnePossible c d one unit x h
  rcases h with a|b
  · obtain ⟨u,v⟩ := c x a
    exact ⟨u,one x v⟩
  · obtain ⟨u,v⟩ := d x b
    exact ⟨unit x v,u⟩

/-- GW 11, 119. Kant distinguishes the concept required in pure thought from what can be given in
an empirical intuition, AA III 305. The concept is granted here without deciding questions about
things in themselves. -/
theorem whatTheSpatialConditionAppliesTo :
    ∀ (X : Type) (empiricalWhole conceptOfSimple intuitionOfSimple simplePartGiven : X → Prop), (∀
      (x : X), (empiricalWhole x) → (simplePartGiven x) → (intuitionOfSimple x)) → (∀ (x : X),
      (empiricalWhole x) → ¬intuitionOfSimple x) → (∀ (x : X), (empiricalWhole x) →
      (conceptOfSimple x) → (conceptOfSimple x) ∧ ¬simplePartGiven x) := by
  intro X empiricalWhole conceptOfSimple intuitionOfSimple simplePartGiven needs noIntuition x empirical concept
  exact ⟨concept,fun part => noIntuition x empirical (needs x empirical part)⟩

/-- GW 11, 122–123. The inference is restricted to the point at which the continuous unity itself
is determined through the one. The last premise states what counts as its limit. -/
theorem aLimitOnTheContinuityOfTheMany :
    ∀ (X L : Type) (discrete : X → Prop) (itsOne negatesAtUnity isLimitOn : L → X → Prop), (∀ (x :
      X), (discrete x) → (∃ (l : L), (itsOne l x))) → (∀ (l : L) (x : X), (itsOne l x) →
      (negatesAtUnity l x)) → (∀ (l : L) (x : X), (itsOne l x) → (negatesAtUnity l x) → (isLimitOn
      l x)) → (∀ (x : X), (discrete x) → (∃ (l : L), (itsOne l x) ∧ (isLimitOn l x))) := by
  intro X L discrete itsOne negatesAtUnity isLimitOn principle neg limit x h
  obtain ⟨l,p⟩ := principle x h
  exact ⟨l,p,limit l x p (neg l x p)⟩

/-- GW 11, 123–125. The first two premises express the two sides of the account using terms inside
and beyond a given enclosing limit. The presentation is restricted to a nonempty amount. -/
theorem continuityExtendsBeyondAnEnclosingLimit :
    ∀ (X L U : Type) (limitOn : L → X → Prop) (encloses beyond : L → U → Prop)
      (belongsToContinuity : U → X → Prop), (∀ (l : L) (x : X), (limitOn l x) → (∃ (i : U),
      (encloses l i) ∧ (belongsToContinuity i x))) → (∀ (l : L) (x : X), (limitOn l x) → (∃ (j :
      U), (beyond l j) ∧ (belongsToContinuity j x))) → (∀ (l : L) (i : U), (beyond l i) →
      ¬encloses l i) → (∀ (l : L) (x : X), (limitOn l x) → (∃ (i j : U), (encloses l i) ∧
      ¬encloses l j ∧ (belongsToContinuity i x) ∧ (belongsToContinuity j x) ∧ i ≠ j)) := by
  intro X L U limitOn encloses beyond belongsToContinuity inside outside apart l x h
  obtain ⟨i,e,a⟩ := inside l x h
  obtain ⟨j,b,c⟩ := outside l x h
  have n := apart l j b
  exact ⟨i,j,e,n,a,c,fun eq => n (eq ▸ e)⟩

end PhilosophyLean.HegelLogic.PureQuantity

namespace PhilosophyLean.HegelEncyclopedia.LogicEntry

/-- §76, GW 20, 115–116. In §76 Hegel describes external things as transient and the existence
attributed to them as separable from their essence. The condition on necessary existence draws
on the preceding point about inseparability. -/
theorem theContingentExistenceOfExternalThings :
    ∀ (X : Type) (externalThing contingentExistence separableFromConcept necessaryExistence : X →
      Prop), (∀ (x : X), (externalThing x) → (contingentExistence x)) → (∀ (x : X),
      (contingentExistence x) → (separableFromConcept x)) → (∀ (x : X), (necessaryExistence x) →
      ¬separableFromConcept x) → (∀ (x : X), (externalThing x) → (contingentExistence x) ∧
      (separableFromConcept x) ∧ ¬necessaryExistence x) := by
  intro X externalThing contingentExistence separableFromConcept necessaryExistence transient contingent necessary x thing
  have chance := transient x thing
  have apart := contingent x chance
  exact ⟨chance,apart,fun h => necessary x h apart⟩

/-- §§76–77, GW 20, 115–117. The last two premises spell out the restriction Hegel reports in
§77, point 1. The limitation concerns knowledge of God. The second point expressly allows
ordinary scientific knowledge of finite things to continue. -/
theorem fromImmediateBeginningToFurtherKnowledge :
    ∀ (P S : Type) (startsFrom developsBeyond remainsAt : P → S → Prop)
      (restrictsMediationToFinite : P → Prop) (cartesian modern : P) (start : S), (startsFrom
      cartesian start) → (startsFrom modern start) → (developsBeyond cartesian start) →
      (restrictsMediationToFinite modern) → (∀ (p : P), (startsFrom p start) →
      (restrictsMediationToFinite p) → (remainsAt p start)) → (∀ (p : P), (remainsAt p start) →
      ¬developsBeyond p start) → (startsFrom cartesian start) ∧ (startsFrom modern start) ∧
      (developsBeyond cartesian start) ∧ (remainsAt modern start) ∧ ¬developsBeyond modern start := by
  intro P S startsFrom developsBeyond remainsAt restrictsMediationToFinite cartesian modern start a b further restriction require stay
  have modernRemains := require modern b restriction
  exact ⟨a,b,further,modernRemains,stay modern modernRemains⟩

/-- §77, GW 20, 116–117. The clause that this standpoint knows no other method is explicit in
§77. It is needed to move from the rejection of a particular method to the rejection of all
methods in that domain. -/
theorem theOnlyMethodKnown :
    ∀ (M : Type) (known usedForFinite admittedForInfinite : M → Prop) (ordinary : M),
      (usedForFinite ordinary) → ¬admittedForInfinite ordinary → (∀ (m : M), (admittedForInfinite
      m) → (known m)) → (∀ (m : M), (known m) → m = ordinary) → (∃ (m : M), (usedForFinite m)) ∧
      ¬(∃ (m : M), (admittedForInfinite m)) := by
  intro M known usedForFinite admittedForInfinite ordinary finite refuse knownIfAdmitted only
  refine ⟨⟨ordinary,finite⟩,?_⟩
  rintro ⟨m,suitable⟩
  exact refuse ((only m (knownIfAdmitted m suitable)) ▸ suitable)

/-- §§65, 78, GW 20, 106–107, 117–118. Hegel names the specific presupposition first and then
extends the requirement to presuppositions drawn from representation or thought. Setting it
aside here concerns its status at the entrance to science. -/
theorem settingAsideThePresupposedOpposition :
    ∀ (P : Type) (assumption mustBeExamined settledAtEntry setAside : P → Prop) (incompatibility :
      P), (assumption incompatibility) → (∀ (p : P), (assumption p) → (mustBeExamined p)) → (∀ (p
      : P), (mustBeExamined p) → ¬settledAtEntry p) → (∀ (p : P), (assumption p) → ¬settledAtEntry
      p → (setAside p)) → (mustBeExamined incompatibility) ∧ ¬settledAtEntry incompatibility ∧
      (setAside incompatibility) := by
  intro P assumption mustBeExamined settledAtEntry setAside incompatibility given examine openAtStart withhold
  have need := examine incompatibility given
  have start := openAtStart incompatibility need
  exact ⟨need,start,withhold incompatibility given start⟩

/-- §78, GW 20, 117–118. Hegel locates the freedom to abstract from everything in this resolve.
His example is the asserted incompatibility of an independent immediacy with an equally
independent mediation. -/
theorem settingAsideAssumptionsAtEntry :
    ∀ (D : Type) (assumed mustExamine setAside heldAsSettled : D → Prop) (resolvesToThinkPurely :
      Prop), (∀ (d : D), (assumed d) → (mustExamine d)) → (resolvesToThinkPurely → (∀ (d : D),
      (assumed d) → (setAside d))) → (∀ (d : D), (setAside d) → ¬heldAsSettled d) →
      resolvesToThinkPurely → (∀ (d : D), (assumed d) → (mustExamine d) ∧ ¬heldAsSettled d) := by
  intro D assumed mustExamine setAside heldAsSettled resolvesToThinkPurely pending freedom suspend resolve d h
  exact ⟨pending d h,suspend d (freedom resolve d h)⟩

/-- §§80–81, GW 20, 118–119. The decisive premise is Hegel's account of limitedness as the
negation belonging to the determination itself. The form of opposition and the particular
transition have to emerge in each sphere. -/
theorem theLimitAsTheDeterminationsOwnNegation :
    ∀ (D : Type) (finite limited selfNegating : D → Prop) (passesInto opposed : D → D → Prop), (∀
      (d : D), (finite d) → (limited d)) → (∀ (d : D), (limited d) → (selfNegating d)) → (∀ (d :
      D), (selfNegating d) → (∃ (e : D), (opposed d e) ∧ (passesInto d e))) → (∀ (d : D), (finite
      d) → (selfNegating d) ∧ (∃ (e : D), (opposed d e) ∧ (passesInto d e))) := by
  intro D finite limited selfNegating passesInto opposed limits negation transition d f
  have own := negation d (limits d f)
  exact ⟨own,transition d own⟩

/-- §§79–83, GW 20, 118–120. The division in §83 concerns thought as immediate, reflected and
mediated, and returned into itself. The claim that every logical reality has all three sides is
the anticipatory statement in §79. -/
theorem theMomentsAcrossTheDivisions :
    ∀ (C : Type) (immediate mediated returned logical understanding dialectical speculative : C →
      Prop), (∀ (c : C), (immediate c) ∨ (mediated c) ∨ (returned c) → (logical c)) → (∀ (c : C),
      (logical c) → (understanding c) ∧ (dialectical c) ∧ (speculative c)) → (∀ (sphere : C →
      Prop), (∀ (c : C), (sphere c) → (immediate c) ∨ (mediated c) ∨ (returned c)) → (∃ (c : C),
      (sphere c)) → (∃ (c : C), (sphere c) ∧ (understanding c) ∧ (dialectical c) ∧ (speculative
      c))) := by
  intro C immediate mediated returned logical understanding dialectical speculative division moments sphere part inhabited
  obtain ⟨c,inside⟩ := inhabited
  exact ⟨c,inside,moments c (division c (part c inside))⟩

/-- §§81–82, GW 20, 119–120. The retention premise articulates the force of result in §82. The
determination is retained in its negation. Its original claim to hold independently is not
reinstated. -/
theorem whatRemainsInDeterminateNegation :
    ∀ (R D : Type) (result emptyNothing hasContent : R → Prop) (negates contains : R → D → Prop),
      (∀ (r : R), (result r) → (∃ (d : D), (negates r d))) → (∀ (r : R) (d : D), (result r) →
      (negates r d) → (contains r d)) → (∀ (r : R) (d : D), (contains r d) → (hasContent r)) → (∀
      (r : R), (emptyNothing r) → ¬hasContent r) → (∀ (r : R), (result r) → (∃ (d : D), (negates r
      d) ∧ (contains r d)) ∧ (hasContent r) ∧ ¬emptyNothing r) := by
  intro R D result emptyNothing hasContent negates contains determined retained content empty r h
  obtain ⟨d,negative⟩ := determined r h
  have present := retained r d h negative
  have positive := content r d present
  exact ⟨⟨d,negative,present⟩,positive,fun e => empty r e positive⟩

/-- §§79–82, GW 20, 118–120. The predicates concern ways of grasping the result. The skeptical
treatment abstracts from its content. The result itself remains determinate in the account of
§82. -/
theorem isolatingTheDialecticalMoment :
    ∀ (R : Type) (isolatedDialectic merelyNegativeReading acknowledgesContent positiveResult : R →
      Prop), (∀ (r : R), (isolatedDialectic r) → (merelyNegativeReading r)) → (∀ (r : R),
      (merelyNegativeReading r) → ¬acknowledgesContent r) → (∀ (r : R), (positiveResult r) →
      (acknowledgesContent r)) → (∀ (r : R), (isolatedDialectic r) → ¬positiveResult r) ∧ (∀ (r :
      R), (positiveResult r) → ¬isolatedDialectic r) := by
  intro R isolatedDialectic merelyNegativeReading acknowledgesContent positiveResult skeptical abstracted recognizes
  have excludes := fun r h p => abstracted r (skeptical r h) (recognizes r p)
  exact ⟨excludes,fun r p h => excludes r h p⟩

end PhilosophyLean.HegelEncyclopedia.LogicEntry

namespace PhilosophyLean.HegelLogic.Quantum

/-! ## 定量、数和量的无限性 -/

/-- GW 11, 123–124. The two ways of bounding are the ones specified for continuous and discrete
magnitude on page 124. The number is introduced later as the fully determinate quantum. -/
theorem howEachMagnitudeBecomesAQuantum :
    ∀ (X L : Type) (limitsContinuity limitsMany limitOn : L → X → Prop) (quantum : X → Prop), (∀
      (l : L) (x : X), (limitsContinuity l x) ∨ (limitsMany l x) → (limitOn l x)) → (∀ (x : X),
      (quantum x) ↔ (∃ (l : L), (limitOn l x))) → (∀ (x : X), (∃ (l : L), (limitsContinuity l x))
      ∨ (∃ (l : L), (limitsMany l x)) → (quantum x)) := by
  intro X L limitsContinuity limitsMany limitOn quantum bound account x h
  apply (account x).mpr
  rcases h with ⟨l,c⟩|⟨l,m⟩
  · exact ⟨l,bound l x (.inl c)⟩
  · exact ⟨l,bound l x (.inr m)⟩

/-- GW 11, 125–126. List length models Anzahl. The theorem concerns finite repetitions of a common
unit and gives no order to the units beyond that needed for enumeration. -/
theorem theManyAreTheBoundaryOfTheNumber :
    ∀ (U : Type) (unit : U) (m n : Nat), (List.length ((List.replicate m unit))) = (List.length
      ((List.replicate n unit))) ↔ m = n := by
  intro U unit m n
  rw [List.length_replicate,List.length_replicate]

/-- GW 11, 126, 131. This counting lemma represents the two roles of a number, once as a plurality
of units and again as one unit for counting. Grouping is an arithmetical illustration. -/
theorem countingSeveralEqualGroups :
    ∀ (U : Type) (unit : U) (m n : Nat), (List.length ((List.join ((List.replicate n
      ((List.replicate m unit))))))) = m * n := by
  intro U unit m n
  induction n with
  | zero => exact (Nat.mul_zero m).symm
  | succ n ih =>
    change (List.replicate m unit ++ (List.replicate n (List.replicate m unit)).join).length = m * (n+1)
    rw [List.length_append,List.length_replicate,ih,Nat.mul_succ,Nat.add_comm]

/-- GW 11, 126. The two counts take different units, a ten in the first and the original one in
the second. -/
theorem oneTenAndTenOnes :
    ∀ (U : Type) (u : U), (List.length ((List.replicate 1 ((List.replicate 10 u))))) = 1 ∧
      (List.length ((List.join ((List.replicate 1 ((List.replicate 10 u))))))) = 10 := by
  intro U u
  exact ⟨List.length_replicate _ _,(countingSeveralEqualGroups U u 10 1).trans (Nat.mul_one _)⟩

/-- GW 11, 126. Ten and a hundred are Hegel’s examples. Their regrouping illustrates how a
determinate number can serve as a unit. -/
theorem aHundredAsTenTens :
    ∀ (U : Type) (u : U), (List.length ((List.join ((List.replicate 10 ((List.replicate 10
      u))))))) = (List.length ((List.replicate 100 u))) ∧ (List.length ((List.replicate 10
      ((List.replicate 10 u))))) = 10 := by
  intro U u
  exact ⟨(countingSeveralEqualGroups U u 10 10).trans (List.length_replicate 100 u).symm,List.length_replicate _ _⟩

/-- GW 11, 126, 131–132. Concatenation records the arithmetic of counting a common unit. It
expresses no condition on whether given physical magnitudes can be added. -/
theorem joiningNumbersOfOneUnit :
    ∀ (U : Type) (u : U) (m n : Nat), (List.replicate m u) ++ (List.replicate n u) =
      (List.replicate (m + n) u) := by
  intro U u m n
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.succ_add]
    exact congrArg (List.cons u) ih

/-- GW 11, 126, 131–132. The positive size of the common unit licenses cancellation. The grouping
is a finite arithmetic reading of number as both unit and count. -/
theorem whichCountIsFixedByTheUnit :
    ∀ (U : Type) (u : U) (m a b : Nat), 0 < m → ((List.length ((List.join ((List.replicate a
      ((List.replicate m u))))))) = (List.length ((List.join ((List.replicate b ((List.replicate m
      u))))))) ↔ a = b) := by
  intro U u m a b positive
  rw [countingSeveralEqualGroups,countingSeveralEqualGroups]
  exact ⟨fun h => Nat.mul_left_cancel positive h,congrArg (Nat.mul m)⟩

/-- GW 11, 126–127. The contrast is drawn from the examples Ein Zehen and Ein Hundert. The common
one here is the form of taking a whole as one. -/
theorem theDeterminateCountWithinTheNumber :
    ∀ (U : Type) (u : U), (List.length ((List.replicate 1 ((List.replicate 10 u))))) =
      (List.length ((List.replicate 1 ((List.replicate 100 u))))) ∧ (List.length ((List.replicate
      10 u))) ≠ (List.length ((List.replicate 100 u))) := by
  intro U u
  constructor
  · exact (List.length_replicate _ _).trans (List.length_replicate _ _).symm
  · intro e
    have h := (theManyAreTheBoundaryOfTheNumber U u 10 100).mp e
    exact (by decide : (10 : Nat) ≠ 100) h

/-- GW 11, 126, 180–181. This is an arithmetic illustration of unit and amount. The two
inequalities are needed for strict comparison of the counts, not for equality of the measured
totals. -/
theorem increasingTheUnitChangesTheCount :
    ∀ (u k n : Nat), (measured (u * k) n) = (measured u (k * n)) ∧ (1 < k → 0 < n → n < k * n) := by
  intro u k n
  refine ⟨Nat.mul_assoc _ _ _,?_⟩
  intro h p
  have more := Nat.mul_lt_mul_of_pos_right h p
  rw [Nat.one_mul] at more
  exact more

/-- GW 11, 127–128. The proof uses only equality and a point on the circle. It isolates the
comparison Hegel mentions without attempting to define the entire locus. -/
theorem theCircleWithoutANumericalRadius :
    ∀ (P D : Type) (onCircle : P → Prop) (distanceFromCentre : P → D), (∃ (p : P), (onCircle p)) →
      ((∀ (p q : P), (onCircle p) → (onCircle q) → (distanceFromCentre p) = (distanceFromCentre
      q)) ↔ (∃ (r : D), (∀ (p : P), (onCircle p) → (distanceFromCentre p) = r))) := by
  intro P D onCircle distanceFromCentre nonempty
  constructor
  · intro eq
    obtain ⟨p,h⟩ := nonempty
    exact ⟨distanceFromCentre p,fun q u => eq q p u h⟩
  · rintro ⟨r,one⟩ p q a b
    exact (one p a).trans (one q b).symm

/-- GW 11, 128. Each side is listed once. This is the numerical ingredient in the two
descriptions, not a construction of the figures. -/
theorem triangleAndQuadrilateralRequireANumber :
    ∀ (S E : Type) (sides : S → (List E)) (triangle quadrilateral : S → Prop), (∀ (x : S),
      (triangle x) → (List.length ((sides x))) = 3) → (∀ (x : S), (quadrilateral x) → (List.length
      ((sides x))) = 4) → (∀ (x y : S), (triangle x) → (quadrilateral y) → (List.length ((sides
      x))) < (List.length ((sides y))) ∧ x ≠ y) := by
  intro S E sides triangle quadrilateral three four x y a b
  have lt : (sides x).length < (sides y).length := by
    rw [three x a,four y b]
    decide
  exact ⟨lt,fun eq => Nat.ne_of_lt lt (congrArg (fun z => (sides z).length) eq)⟩

/-- GW 11, 128–129. The third premise interprets the indifference of numerical units in this
passage. The conclusion concerns the choice of a connection, not the validity of a result under an
operation already chosen. -/
theorem theRelationsUsedInCalculation :
    ∀ (R C : Type) (uses : C → R → Prop) (calculation : C → Prop) (numericalRelation
      introducedByReflection requiredByUnits : R → Prop), (∀ (c : C) (r : R), (calculation c) →
      (uses c r) → (numericalRelation r)) → (∀ (r : R), (numericalRelation r) →
      (introducedByReflection r)) → (∀ (r : R), (introducedByReflection r) → ¬requiredByUnits r) →
      (∀ (c : C), (calculation c) → ¬(∃ (r : R), (uses c r) ∧ (requiredByUnits r))) := by
  intro R C uses calculation numericalRelation introducedByReflection requiredByUnits numerical placed indifferent c h given
  obtain ⟨r,u,n⟩ := given
  exact indifferent r (placed r (numerical c r h u)) n

/-- GW 11, 130. The first premise is granted for the purpose of considering this particular
description of calculation. The other applications are Hegel’s. -/
theorem calculationReadingAndWriting :
    ∀ (A : Type) (determinesMultiplicityByIdentity thinking : A → Prop) (calculation reading
      writing : A), (∀ (a : A), (determinesMultiplicityByIdentity a) → (thinking a)) →
      (determinesMultiplicityByIdentity calculation) → (determinesMultiplicityByIdentity reading)
      → (determinesMultiplicityByIdentity writing) → (thinking calculation) ∧ (thinking reading) ∧
      (thinking writing) := by
  intro A determinesMultiplicityByIdentity thinking calculation reading writing ground c r w
  exact ⟨ground calculation c,ground reading r,ground writing w⟩

/-- GW 11, 129–130. The premise about the numerical one is the reason Hegel gives here. The
difficulty concerns the presentation of a movement of thought in numbers. -/
theorem whyOneAndThreeResistTheTransition :
    ∀ (N : Type) (numericalOne : N → Prop) (internalRelation showsTransitionTo : N → N → Prop)
      (one three : N), (numericalOne one) → one ≠ three → (∀ (x y : N), (numericalOne x) → x ≠ y →
      ¬internalRelation x y) → (∀ (x y : N), (showsTransitionTo x y) → (internalRelation x y)) →
      ¬showsTransitionTo one three := by
  intro N numericalOne internalRelation showsTransitionTo one three n d no needs t
  exact no one three n d (needs one three t)

variable {X : Type}

def repeatUnit (u : Nat) : List X → Nat
  | [] => 0
  | _ :: xs => u + repeatUnit u xs

/-- GW 11, 126, 131–132. If the values of enumerations add under concatenation and each unit has
the same value, any enumeration contributes that value multiplied by its length. -/
theorem repeatedCounting (u : Nat) (v : List X → Nat)
    (append : ∀ a b, v (a ++ b) = v a + v b)
    (each : ∀ x, v [x] = u) (xs : List X) :
    v xs = repeatUnit u xs ∧ repeatUnit u xs = measured u xs.length := by
  induction xs with
  | nil =>
    have e : v [] = v [] + v [] := append [] []
    exact ⟨show v [] = 0 by omega,(Nat.mul_zero u).symm⟩
  | cons x xs ih =>
    have e : v (x :: xs) = v [x] + v xs := append [x] xs
    rw [e,each,ih.1,repeatUnit,ih.2,List.length_cons,Nat.succ_eq_add_one,sameUnit]
    exact ⟨rfl,by unfold measured; rw [Nat.mul_one,Nat.add_comm]⟩

/-- GW 11, 131–132. Positivity enables cancellation after the enumeration has been reduced to the
product of the common unit and the count. -/
theorem theAmountInAnExtensiveQuantum :
    ∀ (X : Type) (u : Nat) (v : (List X) → Nat), (∀ (a b : (List X)), (v (a ++ b)) = (v a) + (v
      b)) → (∀ (x : X), (v (x :: [])) = u) → 0 < u → (∀ (a b : (List X)), (v a) = (v b) ↔
      (List.length a) = (List.length b)) := by
  intro X u v joins single positive a b
  obtain ⟨av,am⟩ := repeatedCounting u v joins single a
  obtain ⟨bv,bm⟩ := repeatedCounting u v joins single b
  rw [av,am,bv,bm]
  exact ⟨fun h => Nat.mul_left_cancel positive h,congrArg (Nat.mul u)⟩

/-- GW 11, 132–133. The function to degrees represents the passage as already made. Its numerical
premise follows Hegel’s claim that the degree contains the same determinacy that belonged to the
amount. -/
theorem gatheringTheManyIntoOneDegree :
    ∀ (X D : Type) (asDegree : (List X) → D) (numberOf : D → Nat), (∀ (a : (List X)), (numberOf
      ((asDegree a))) = (List.length a)) → (∀ (a b : (List X)), (asDegree a) = (asDegree b) →
      (List.length a) = (List.length b)) ∧ (∀ (x : X) (a : (List X)), (asDegree (x :: a)) ≠
      (asDegree a)) := by
  intro X D asDegree numberOf retained
  have eq : ∀ a b, asDegree a = asDegree b → a.length = b.length := by
    intro a b h
    exact (retained a).symm.trans ((congrArg numberOf h).trans (retained b))
  exact ⟨eq,fun x a h => Nat.succ_ne_self _ (eq (x :: a) a h)⟩

/-- GW 11, 133–134. The singleton counts how many degrees are named each time. The number attached
to the degree expresses its own position on the scale. -/
theorem theTenthAndTheTwentieth :
    ∀ (D : Type) (expressedNumber : D → Nat) (tenth twentieth : D), (expressedNumber tenth) = 10 →
      (expressedNumber twentieth) = 20 → ((List.length (tenth :: [])) = (List.length (twentieth ::
      []))) ∧ (expressedNumber tenth) < (expressedNumber twentieth) ∧ tenth ≠ twentieth := by
  intro D expressedNumber tenth twentieth a b
  have lt : expressedNumber tenth < expressedNumber twentieth := by
    rw [a,b]
    decide
  exact ⟨rfl,lt,fun eq => Nat.ne_of_lt lt (congrArg expressedNumber eq)⟩

/-- GW 11, 135–136. Starting at one and counting without gaps are explicit arithmetic conventions
for Hegel’s examples in the number system. This argument does not assume a discrete scale of
physical intensities. -/
theorem theTenthNumberIsTen :
    ∀ (valueAt : Nat → Nat), (valueAt 1) = 1 → (∀ (n : Nat), 0 < n → (valueAt (n + 1)) = (valueAt
      n) + 1) → (∀ (n : Nat), 0 < n → (valueAt n) = n) ∧ (valueAt 10) = 10 ∧ (valueAt 100) = 100 := by
  intro valueAt first next
  have atAll : ∀ n, 0 < n → valueAt n = n := by
    intro n
    induction n with
    | zero => intro h; exact False.elim (Nat.lt_irrefl _ h)
    | succ n ih =>
      intro _
      cases n with
      | zero => exact first
      | succ k =>
        have p := Nat.succ_pos k
        exact (next _ p).trans (congrArg Nat.succ (ih p))
  exact ⟨atAll,atAll 10 (by decide),atAll 100 (by decide)⟩

/-- GW 11, 133–135. The second premise follows the relocation of plurality in this passage, from a
multitude inside an extensive magnitude to a relation to other intensities on the scale. -/
theorem theDegreeDeterminedAmongOtherDegrees :
    ∀ (D : Type) (determinate simple : D → Prop) (dependsForNumberOn insideAsPart inRelationTo : D
      → D → Prop), (∀ (d : D), (determinate d) → (∃ (e : D), e ≠ d ∧ (dependsForNumberOn d e))) → (∀ (d e
      : D), (dependsForNumberOn d e) → (insideAsPart e d) ∨ (inRelationTo d e)) → (∀ (d : D),
      (simple d) → (∀ (e : D), ¬insideAsPart e d)) → (∀ (d : D), (simple d) → (determinate d) → (∃
      (e : D), e ≠ d ∧ (dependsForNumberOn d e) ∧ (inRelationTo d e) ∧ ¬insideAsPart e d)) := by
  intro D determinate simple dependsForNumberOn insideAsPart inRelationTo needs kinds single d s q
  obtain ⟨e,other,n⟩ := needs d q
  have no := single d s e
  exact ⟨e,other,n,(kinds d e n).resolve_left no,no⟩

/-- GW 11, 134–135. The premise relating the degree to its own amount is Hegel’s positive claim in
this passage. The neighbouring degrees supply the comparisons. -/
theorem theTwentiethHasTwentyOfItsOwn :
    ∀ (D U : Type) (number : D → Nat) (asAmount : D → (List U)) (nineteenth twentieth twentyFirst
      : D), (number nineteenth) = 19 → (number twentieth) = 20 → (number twentyFirst) = 21 → (∀ (d
      : D), (List.length ((asAmount d))) = (number d)) → (number nineteenth) < (number twentieth)
      ∧ (number twentieth) < (number twentyFirst) ∧ (List.length ((asAmount twentieth))) = 20 := by
  intro D U number asAmount nineteenth twentieth twentyFirst a b c own
  rw [a,b,c,own,b]
  decide

/-- GW 11, 136. A denotes arc lengths counted in whole degrees. The arithmetic uses additive
concatenation, with no reduction modulo a full turn. -/
theorem theDegreeOfACircleAsUnit :
    ∀ (A : Type) (numberOfDegrees : A → Nat) (joinArcs : A → A → A) (oneDegree : A),
      (numberOfDegrees oneDegree) = 1 → (∀ (a b : A), (numberOfDegrees ((joinArcs a b))) =
      (numberOfDegrees a) + (numberOfDegrees b)) → (∀ (a : A), (numberOfDegrees ((joinArcs a
      oneDegree))) = (numberOfDegrees a) + 1 ∧ (joinArcs a oneDegree) ≠ a) := by
  intro A numberOfDegrees joinArcs oneDegree unit add a
  have h := add a oneDegree
  rw [unit] at h
  exact ⟨h,fun eq => Nat.succ_ne_self _ (h.symm.trans (congrArg numberOfDegrees eq))⟩

/-- GW 11, 135–136. Q concerns magnitude as such. The equivalence in the third premise concerns
the availability of the two forms. It leaves the relations of whole to parts and force to
manifestation for the later discussion. -/
theorem quantityInAccountsOfTheFillingOfSpace :
    ∀ (Q : Type) (countOfParts degreeOfForce extensive intensive : Q → Prop), (∀ (q : Q),
      (countOfParts q) → (extensive q)) → (∀ (q : Q), (degreeOfForce q) → (intensive q)) → (∀ (q :
      Q), (extensive q) ↔ (intensive q)) → (∀ (q : Q), (countOfParts q) ∨ (degreeOfForce q) →
      (extensive q) ∧ (intensive q)) := by
  intro Q countOfParts degreeOfForce extensive intensive ex deg both q h
  rcases h with c|d
  · have a := ex q c
    exact ⟨a,(both q).mp a⟩
  · have a := deg q d
    exact ⟨(both q).mpr a,a⟩

/-- GW 11, 137. The comparison is Hegel’s historical example. Only strictness of longer and
narrower is required in addition to the stated response of each indicator. -/
theorem mercuryAndClayAtHigherTemperature :
    ∀ (T L W : Type) (hotter : T → T → Prop) (longer : L → L → Prop) (narrower : W → W → Prop)
      (length : T → L) (width : T → W), (∀ (u : L), ¬longer u u) → (∀ (v : W), ¬narrower v v) → (∀
      (a b : T), (hotter a b) → (longer ((length a)) ((length b))) ∧ (narrower ((width a)) ((width
      b)))) → (∀ (a b : T), (hotter a b) → (length a) ≠ (length b) ∧ (width a) ≠ (width b)) := by
  intro T L W hotter longer narrower length width noLength noWidth response a b h
  obtain ⟨l,w⟩ := response a b h
  constructor
  · intro eq
    rw [eq] at l
    exact noLength _ l
  · intro eq
    rw [eq] at w
    exact noWidth _ w

/-- GW 11, 137. The two amounts are separate witnesses. Hegel gives a further extensive
manifestation of the pressure without specifying a numerical law between the two weights. -/
theorem weightPressureAndDisplacement :
    ∀ (M D : Type) (weighs canMove : M → Nat → Prop) (exerts : M → D → Prop), (∀ (m : M), (∃ (p :
      Nat), (weighs m p)) → (∃ (d : D), (exerts m d))) → (∀ (m : M) (d : D), (exerts m d) → (∃ (q
      : Nat), (canMove m q))) → (∀ (m : M) (p : Nat), (weighs m p) → (∃ (d : D) (q : Nat), (exerts
      m d) ∧ (canMove m q))) := by
  intro M D weighs canMove exerts pressure moves m p w
  obtain ⟨d,e⟩ := pressure m ⟨p,w⟩
  obtain ⟨q,c⟩ := moves m d e
  exact ⟨d,q,e,c⟩

/-- GW 11, 137–138. The last premise is essential. It gives the force of must change in the text.
The conclusion concerns the transition of a determination, with no duration or empirical law of
change. -/
theorem theDegreeAsABecomingLimit :
    ∀ (Q : Type) (degree externalToItself : Q → Prop) (isDeterminedIn passesInto : Q → Q → Prop),
      (∀ (q : Q), (degree q) → (∃ (r : Q), q ≠ r ∧ (isDeterminedIn q r))) → (∀ (q r : Q), q ≠ r →
      (isDeterminedIn q r) → (externalToItself q)) → (∀ (q : Q), (externalToItself q) → (∃ (r :
      Q), q ≠ r ∧ (passesInto q r))) → (∀ (q : Q), (degree q) → (externalToItself q) ∧ (∃ (r : Q),
      q ≠ r ∧ (passesInto q r))) := by
  intro Q degree externalToItself isDeterminedIn passesInto determination external change q d
  obtain ⟨r,ne,b⟩ := determination q d
  have e := external q r ne b
  exact ⟨e,change q e⟩

/-- GW 11, 138–139. This consequence needs closure under alteration as well as the account of a
quantum as a limit that drives itself beyond itself. Both increase and decrease fall within the
account. -/
theorem theChangedLimitIsAQuantumAgain :
    ∀ (Q : Type) (quantum : Q → Prop) (becomes : Q → Q → Prop), (∀ (q : Q), (quantum q) → (∃ (r :
      Q), (becomes q r) ∧ q ≠ r)) → (∀ (q r : Q), (quantum q) → (becomes q r) → (quantum r)) → (∀
      (q r : Q), (quantum q) → (becomes q r) → (quantum r) ∧ (∃ (s : Q), (becomes r s) ∧ r ≠ s ∧
      (quantum s))) := by
  intro Q quantum becomes other again q r h b
  have a := again q r h b
  obtain ⟨s,c,n⟩ := other r a
  exact ⟨a,s,c,n,again r s a c⟩

/-- GW 11, 139–141. The premise that the quantitative beyond is itself a quantum expresses the
continuity Hegel stresses here. -/
theorem theQuantitativeBeyondContinuesTheLimit :
    ∀ (Q : Type) (quantum limited : Q → Prop) (beyond : Q → Q → Prop), (∀ (q : Q), (quantum q) →
      (limited q) ∧ (∃ (r : Q), (beyond r q))) → (∀ (q r : Q), (quantum q) → (beyond r q) →
      (quantum r)) → (∀ (q : Q), (quantum q) → (∃ (r : Q), (beyond r q) ∧ (limited r) ∧ (∃ (s :
      Q), (beyond s r)))) := by
  intro Q quantum limited beyond bound continuation q h
  obtain ⟨r,b⟩ := (bound q h).2
  exact ⟨r,b,bound r (continuation q r h b)⟩

/-- GW 11, 140–142. The chosen progression records repeated going beyond. Its indices count steps
only. Recurrence concerns the same determination of being a quantum, independently of any
recurrence of values. -/
theorem whyProgressRepeatsTheDetermination :
    ∀ (Q : Type) (quantum : Q → Prop) (beyond : Q → Q → Prop) (stage : Nat → Q), (quantum ((stage
      0))) → (∀ (n : Nat), (beyond ((stage (n + 1))) ((stage n)))) → (∀ (q r : Q), (quantum q) →
      (beyond r q) → (quantum r)) → (∀ (n : Nat), (quantum ((stage n))) ∧ (∃ (r : Q), (quantum r)
      ∧ (beyond r ((stage n))))) := by
  intro Q quantum beyond stage start step again
  have each : ∀ n, quantum (stage n) := by
    intro n
    induction n with
    | zero => exact start
    | succ n ih => exact again _ _ ih (step n)
  exact fun n => ⟨each n,stage (n+1),each (n+1),step n⟩

/- 用自然数对表示分数。proper 要求分子分母均正，
below 与 sameRatio 按交叉乘积比较大小和相等。 -/

def below (x y : Nat × Nat) := x.1 * y.2 < y.1 * x.2

def proper (x : Nat × Nat) := 0 < x.1 ∧ 0 < x.2

def sameRatio (x y : Nat × Nat) := x.1 * y.2 = y.1 * x.2

/-- GW 11, 141–142. For any ratio of two positive integers one can exhibit both a strictly smaller
and a strictly larger positive ratio. -/
theorem neitherExtreme (x : Nat × Nat) (ok : proper x) :
    ∃ a b, proper a ∧ proper b ∧ below a x ∧ below x b := by
  exact ⟨(x.1,x.2+1),(x.1+1,x.2),⟨ok.1,Nat.succ_pos _⟩,⟨Nat.succ_pos _,ok.2⟩,
    Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) ok.1,
    Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) ok.2⟩

/-- GW 11, 141–142. Every unit fraction with denominator n plus one admits a smaller positive
ratio. The sequence of these fractions eventually falls below each given positive ratio. -/
theorem everSmaller :
    (∀ n, ∃ a, proper a ∧ below a (1,n+1)) ∧
    ∀ b, proper b → ∃ N, ∀ n, N ≤ n → below (1,n+1) b := by
  constructor
  · intro n
    obtain ⟨a,_,pa,_,lt,_⟩ := neitherExtreme (1,n+1) ⟨Nat.zero_lt_one,Nat.succ_pos _⟩
    exact ⟨a,pa,lt⟩
  · intro b pb
    refine ⟨b.2,fun n le => ?_⟩
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ pb.1)
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le le) pb.1)

/-- GW 11, 143–144. The predicates concern what astronomy has understood in its objects. Counting
additional stars does not occur in the premises that support this judgement. -/
theorem lawsAndMeasuresInAstronomy :
    ∀ (S L : Type) (discovers : S → L → Prop) (measureOrLaw rationalRelation : L → Prop)
      (exhibitsRationalInfinite : S → Prop), (∀ (l : L), (measureOrLaw l) → (rationalRelation l))
      → (∀ (s : S), (∃ (l : L), (discovers s l) ∧ (rationalRelation l)) →
      (exhibitsRationalInfinite s)) → (∀ (s : S), (∃ (l : L), (discovers s l) ∧ (measureOrLaw l))
      → (exhibitsRationalInfinite s)) := by
  intro S L discovers measureOrLaw rationalRelation exhibitsRationalInfinite relation ground s h
  obtain ⟨l,d,m⟩ := h
  exact ground s ⟨l,d,relation l m⟩

/-- GW 11, 144–146. This is Hegel’s analysis of the opposition underlying the moral progress
described here. The two limitations concern the same act of determination. -/
theorem willingAgainstSensibility :
    ∀ (W N : Type) (determines limitsNature : W → N → Prop) (independent persists : N → Prop)
      (limitsWill : N → W → Prop), (∀ (w : W) (n : N), (determines w n) → (limitsNature w n)) → (∀
      (w : W) (n : N), (limitsNature w n) → (independent n) → (persists n)) → (∀ (w : W) (n : N),
      (determines w n) → (persists n) → (limitsWill n w)) → (∀ (w : W) (n : N), (determines w n) →
      (independent n) → (limitsNature w n) ∧ (persists n) ∧ (limitsWill n w)) := by
  intro W N determines limitsNature independent persists limitsWill limit stays affects w n a i
  have l := limit w n a
  have p := stays w n l i
  exact ⟨l,p,affects w n a p⟩

/-- GW 11, 146. The model takes the version of predominance stated in terms of greater amounts. It
isolates the prior distinction of the factors. Their essential unity is a further issue in Hegel’s
discussion. -/
theorem predominancePresupposesTheTwoFactors :
    ∀ (S F : Type) (amount : S → F → Nat) (left right : S) (a b : F), (amount left b) < (amount
      left a) → (amount right a) < (amount right b) → a ≠ b ∧ left ≠ right := by
  intro S F amount left right a b l r
  constructor
  · intro eq
    subst b
    exact Nat.lt_irrefl _ l
  · intro eq
    subst right
    exact Nat.lt_irrefl _ (Nat.lt_trans l r)

/-- GW 11, 147. The inference from elapsed time to completed synthesis is made explicit as a
premise of the quoted thesis. The proof of a beginning uses classical reasoning. -/
theorem aBeginningAndAnElapsedWorldSeries :
    ∀ (T : Type) (given pastElapsed infinitePast synthesisCompleted : T → Prop) (hasBeginning :
      Prop), (∃ (t : T), (given t)) → (∀ (t : T), (given t) → (pastElapsed t)) → (∀ (t : T),
      ¬hasBeginning → (given t) → (infinitePast t)) → (∀ (t : T), (pastElapsed t) →
      (synthesisCompleted t)) → (∀ (t : T), (infinitePast t) → ¬synthesisCompleted t) →
      hasBeginning := by
  intro T given pastElapsed infinitePast synthesisCompleted hasBeginning now elapsed endless done cannot
  obtain ⟨t,g⟩ := now
  exact Classical.byContradiction (fun n => cannot t (endless t n g) (done t (elapsed t g)))

/-- GW 11, 148–149. The second and third premises state Hegel’s reading of completion as a break
in time. This is his objection to the temporal argument, not a further premise affirmed by Kant. -/
theorem aNowThatRelatesPastAndFuture :
    ∀ (T : Type) (relatesPastToFuture continues completedAt qualitativeEnd : T → Prop), (∀ (t :
      T), (relatesPastToFuture t) → (continues t)) → (∀ (t : T), (completedAt t) → (qualitativeEnd
      t)) → (∀ (t : T), (qualitativeEnd t) → ¬continues t) → (∀ (t : T), (relatesPastToFuture t) →
      ¬qualitativeEnd t ∧ ¬completedAt t) := by
  intro T relatesPastToFuture continues completedAt qualitativeEnd links requires breaks t rel
  have no : ¬qualitativeEnd t := fun e => breaks t e (links t rel)
  exact ⟨no,fun d => no (requires t d)⟩

/-- GW 11, 148. The final premise uses Hegel’s interpretation of a time unrelated to the past. The
same point is used as both end and beginning. -/
theorem aQualitativeEndAlreadyPositsABeginning :
    ∀ (T : Type) (given completesPast breaksContinuity futureIndependentOfPast absoluteBeginning :
      T → Prop), (∃ (t : T), (given t) ∧ (completesPast t)) → (∀ (t : T), (completesPast t) →
      (breaksContinuity t)) → (∀ (t : T), (breaksContinuity t) → (futureIndependentOfPast t)) → (∀
      (t : T), (futureIndependentOfPast t) → (absoluteBeginning t)) → (∃ (t : T), (given t) ∧
      (completesPast t) ∧ (absoluteBeginning t)) := by
  intro T given completesPast breaksContinuity futureIndependentOfPast absoluteBeginning now stop cut start
  obtain ⟨t,g,e⟩ := now
  exact ⟨t,g,e,start t (cut t (stop t e))⟩

/-- GW 11, 147–148. The second premise is the step Hegel describes as reducing the spatial proof
to the temporal one. Its assumptions about how a whole is given are visible in the formula. -/
theorem howTheSpatialThesisUsesTime :
    ∀ (W : Type) (spatiallyInfinite givenAsComplete requiresInfiniteSynthesis infiniteTimeElapsed
      : W → Prop), (∀ (w : W), (spatiallyInfinite w) → (requiresInfiniteSynthesis w)) → (∀ (w :
      W), (givenAsComplete w) → (requiresInfiniteSynthesis w) → (infiniteTimeElapsed w)) → (∀ (w :
      W), ¬infiniteTimeElapsed w) → (∀ (w : W), (givenAsComplete w) → ¬spatiallyInfinite w) := by
  intro W spatiallyInfinite givenAsComplete requiresInfiniteSynthesis infiniteTimeElapsed synth elapsed no w g inf
  exact no w (elapsed w g (synth w inf))

/-- GW 11, 149. The second premise states the requirement of a preceding condition which Hegel
singles out in the argument of the antithesis. The time indexed here is the one that would precede
the beginning. -/
theorem aBeginningInEmptyTime :
    ∀ (T : Type) (emptyTime distinguishesExistence beginningThere : T → Prop) (worldBegins :
      Prop), (worldBegins → (∃ (t : T), (emptyTime t) ∧ (beginningThere t))) → (∀ (t : T),
      (beginningThere t) → (distinguishesExistence t)) → (∀ (t : T), (emptyTime t) →
      ¬distinguishesExistence t) → ¬worldBegins := by
  intro T emptyTime distinguishesExistence beginningThere worldBegins prior needs none h
  obtain ⟨t,e,b⟩ := prior h
  exact none t e (needs t b)

/-- GW 11, 149–150. Reading a relation as continued occupation is Hegel’s interpretive step. The
conclusion excludes the proposed conjunction of determinations. -/
theorem theWorldInRelationToEmptySpace :
    ∀ (S : Type) (beyondWorld empty relatedToWorld occupied : S → Prop), (∀ (s : S), (beyondWorld
      s) → (empty s) ∧ (relatedToWorld s)) → (∀ (s : S), (relatedToWorld s) → (occupied s)) → (∀
      (s : S), (empty s) → ¬occupied s) → ¬(∃ (s : S), (beyondWorld s)) := by
  intro S beyondWorld empty relatedToWorld occupied beyond fills free h
  obtain ⟨s,b⟩ := h
  obtain ⟨e,r⟩ := beyond s b
  exact free s e (fills s r)

/-- GW 11, 150. This is Kant’s argument at AA III 352, lines 22–30, read beside Hegel’s account on
page 150. The last premise states what would have to be covered before one could claim completion. -/
theorem aPerceptionThatWouldBoundTheRegress :
    ∀ (S P : Type) (bounds covered mustReach : P → S → Prop) (mayCountComplete : S → Prop), (∀ (s
      : S), (mayCountComplete s) → (∃ (p : P), (bounds p s))) → (∀ (p : P) (s : S), (bounds p s) →
      ¬covered p s ∧ (mustReach p s)) → (∀ (s : S), (mayCountComplete s) → (∀ (p : P), (mustReach
      p s) → (covered p s))) → (∀ (s : S), ¬mayCountComplete s) := by
  intro S P bounds covered mustReach mayCountComplete needs further complete s h
  obtain ⟨p,b⟩ := needs s h
  obtain ⟨n,m⟩ := further p s b
  exact n (complete s h p m)

def enlarge (k : Nat) (x : Nat × Nat) := (k*x.1,k*x.2)

/-- GW 11, 153, 179–181. Multiplying both positive terms by the same integer greater than one
strictly increases both and preserves their ratio. -/
theorem proportionalReturn (x : Nat × Nat) (ok : proper x) :
    ∀ k, 1 < k → proper (enlarge k x) ∧ x.1 < (enlarge k x).1 ∧
      x.2 < (enlarge k x).2 ∧ sameRatio x (enlarge k x) := by
  intro k big
  have pos := Nat.lt_trans Nat.zero_lt_one big
  refine ⟨⟨Nat.mul_pos pos ok.1,Nat.mul_pos pos ok.2⟩,?_,?_,?_⟩
  · simpa [enlarge] using Nat.mul_lt_mul_of_pos_right big ok.1
  · simpa [enlarge] using Nat.mul_lt_mul_of_pos_right big ok.2
  · unfold sameRatio enlarge
    dsimp only
    rw [Nat.mul_left_comm,Nat.mul_assoc]

/-- GW 11, 153, 179–181. Two ratios of positive integers agree exactly when suitable positive
multiples of the pairs coincide term by term. -/
theorem commonExpansion {a b : Nat × Nat} (pa : proper a) (pb : proper b) :
    sameRatio a b ↔ ∃ k l : Nat, 0 < k ∧ 0 < l ∧ enlarge k a = enlarge l b := by
  constructor
  · intro h
    refine ⟨b.2,a.2,pb.2,pa.2,Prod.ext ?_ (Nat.mul_comm _ _)⟩
    exact (Nat.mul_comm _ _).trans (h.trans (Nat.mul_comm _ _))
  · rintro ⟨k,l,hk,_,eq⟩
    have p : k*a.1 = l*b.1 := congrArg Prod.fst eq
    have q : k*a.2 = l*b.2 := congrArg Prod.snd eq
    apply Nat.mul_left_cancel hk
    calc
      k * (a.1 * b.2) = k*a.1*b.2 := (Nat.mul_assoc _ _ _).symm
      _ = l*b.1*b.2 := by rw [p]
      _ = b.1*(l*b.2) := by rw [Nat.mul_assoc,Nat.mul_left_comm]
      _ = b.1*(k*a.2) := by rw [q]
      _ = k*(b.1*a.2) := Nat.mul_left_comm _ _ _

/-- GW 11, 150–152. The two negations are related by their common middle term. The conclusion
restores the determination quantum, without equating the two particular quanta. -/
theorem howTheBeyondItselfIsNegated :
    ∀ (X : Type) (quantum : X → Prop) (beyond negates newLimitOf : X → X → Prop), (∀ (x : X),
      (quantum x) → (∃ (y : X), (beyond y x))) → (∀ (x y : X), (beyond y x) → (negates y x) ∧ (∃
      (z : X), (newLimitOf z y) ∧ (quantum z))) → (∀ (y z : X), (newLimitOf z y) → (negates z y))
      → (∀ (x : X), (quantum x) → (∃ (y z : X), (negates y x) ∧ (negates z y) ∧ (quantum z))) := by
  intro X quantum beyond negates newLimitOf has first next x q
  obtain ⟨y,b⟩ := has x q
  obtain ⟨n,z,l,r⟩ := first x y b
  exact ⟨y,z,n,next y z l,r⟩

/-- GW 11, 152–153. The predicates apply to quanta at the end of the account of quantitative
infinity. The last premise introduces ratio in the general sense here, prior to its division into
forms. -/
theorem theQualitativeDeterminationOfRatio :
    ∀ (X : Type) (determinateThroughOther indifferentToOther : X → X → Prop)
      (qualitativelyDetermined inRatio : X → Prop), (∀ (x y : X), (determinateThroughOther x y) →
      ¬indifferentToOther x y) → (∀ (x y : X), (determinateThroughOther x y) → ¬indifferentToOther
      x y → (qualitativelyDetermined x)) → (∀ (x : X), (qualitativelyDetermined x) → (inRatio x))
      → (∀ (x : X), (∃ (y : X), (determinateThroughOther x y)) → (qualitativelyDetermined x) ∧
      (inRatio x)) := by
  intro X determinateThroughOther indifferentToOther qualitativelyDetermined inRatio essential quality relation x h
  obtain ⟨y,d⟩ := h
  have q := quality x y d (essential x y d)
  exact ⟨q,relation x q⟩

/-- GW 11, 153, 179–181. With a positive pair, keeping the ratio and one term fixed requires the
other term to remain fixed as well. -/
theorem otherTermMatters (a b c : Nat) (pa : 0 < a) (pb : 0 < b) :
    (sameRatio (a,b) (a,c) ↔ b = c) ∧
    (sameRatio (a,b) (c,b) ↔ a = c) := by
  refine ⟨⟨fun h => (Nat.mul_left_cancel pa h).symm,?_⟩,
    ⟨fun h => Nat.mul_right_cancel pb h,?_⟩⟩
  · rintro rfl
    rfl
  · rintro rfl
    rfl

/-- GW 11, 180–181. The direct ratio is restricted here to one with an integral exponent.
Positivity of the unit supplies cancellation in the uniqueness statement. -/
theorem theExponentWhenTheUnitIsOne :
    ∀ (unit amount exponent : Nat), 0 < unit → ((sameRatio ((amount , unit)) ((exponent , 1))) ↔
      amount = (measured exponent unit)) ∧ ((sameRatio ((amount , unit)) ((exponent , 1))) → (∀ (b
      : Nat), (sameRatio ((amount , unit)) ((b , 1))) → exponent = b)) := by
  intro unit amount exponent p
  have reduction (k : Nat) : sameRatio (amount,unit) (k,1) ↔ amount = measured k unit := by
    change amount * 1 = k * unit ↔ amount = k * unit
    rw [Nat.mul_one]
  exact ⟨reduction exponent,fun h b hb => Nat.mul_right_cancel p (((reduction exponent).mp h).symm.trans ((reduction b).mp hb))⟩

/-- GW 11, 180–181. A function on natural numbers is additive exactly when it sends each n to n
times its value at one. -/
theorem additiveRatio (f : Nat → Nat) :
    (∀ a b, f (a+b) = f a + f b) ↔ ∀ n, f n = measured (f 1) n := by
  constructor
  · intro add n
    induction n with
    | zero =>
      have h : f 0 = f 0 + f 0 := add 0 0
      rw [measured,Nat.mul_zero]
      omega
    | succ n ih =>
      rw [add,ih,sameUnit]
      unfold measured
      rw [Nat.mul_one]
  · intro rule a b
    rw [rule (a+b),sameUnit,rule a,rule b]

end PhilosophyLean.HegelLogic.Quantum

namespace PhilosophyLean.HegelEncyclopedia.BeingEntry

/-- §§81, 84, GW 20, 119, 121. This combines the general characterization in §81 with the
specific form taken by difference in being. Reciprocal otherness does not require the transition
itself to reverse. -/
theorem theFormOfFurtherDeterminationInBeing :
    ∀ (D : Type) (inBeing : D → Prop) (unfoldsInto opposed other passesInto : D → D → Prop), (∀ (d
      e : D), (unfoldsInto d e) → (opposed d e) ∧ (passesInto d e)) → (∀ (d e : D), (inBeing d) →
      (inBeing e) → (opposed d e) → (other d e) ∧ (other e d)) → (∀ (d e : D), (inBeing d) →
      (inBeing e) → (unfoldsInto d e) → (passesInto d e) ∧ (other d e) ∧ (other e d)) := by
  intro D inBeing unfoldsInto opposed other passesInto dialectic difference d e hd he step
  obtain ⟨op,moves⟩ := dialectic d e step
  exact ⟨moves,difference d e hd he op⟩

/-- §84, GW 20, 121. The same advance is taken in both respects. The conditional on totality
follows the last sentence of §84, anticipating the transition in §§110–111. -/
theorem oneAdvanceDevelopsTheConceptAndDeepensBeing :
    ∀ (S : Type) (advanceInBeing explicitConcept unfoldsConcept deepensBeing totality
      immediacySublated : S → Prop), (∀ (s : S), (advanceInBeing s) → (explicitConcept s) ∧
      (deepensBeing s)) → (∀ (s : S), (explicitConcept s) → (unfoldsConcept s)) → (∀ (s : S),
      (unfoldsConcept s) → (totality s) → (immediacySublated s)) → (∀ (s : S), (advanceInBeing s)
      → (unfoldsConcept s) ∧ (deepensBeing s) ∧ ((totality s) → (immediacySublated s))) := by
  intro S advanceInBeing explicitConcept unfoldsConcept deepensBeing totality immediacySublated advance unfold culmination s h
  obtain ⟨explicit,deep⟩ := advance s h
  have u := unfold s explicit
  exact ⟨u,deep,culmination s u⟩

/-- §85, GW 20, 121–122. This reads Hegel's explanation of the third determination together with
the initial simplicity of the first. The predicates for positions concern the moments of a
logical sphere described in §85. -/
theorem theReturnToSimpleSelfRelation :
    ∀ (D : Type) (first second third simpleRelation returnsFromDifference sphereInDifference
      definesAbsolute definesFinite : D → Prop), (∀ (d : D), (first d) → (simpleRelation d)) → (∀
      (d : D), (third d) → (returnsFromDifference d)) → (∀ (d : D), (returnsFromDifference d) →
      (simpleRelation d)) → (∀ (d : D), (second d) → (sphereInDifference d)) → (∀ (d : D),
      (simpleRelation d) → (definesAbsolute d)) → (∀ (d : D), (sphereInDifference d) →
      (definesFinite d)) → (∀ (d : D), (first d) ∨ (third d) → (definesAbsolute d)) ∧ (∀ (d : D),
      (second d) → (definesFinite d)) := by
  intro D first second third simpleRelation returnsFromDifference sphereInDifference definesAbsolute definesFinite begins back simple difference absolute finite
  refine ⟨?_,fun d h => finite d (difference d h)⟩
  intro d h
  exact absolute d (h.elim (begins d) (fun endStep => simple d (back d endStep)))

/-- §§31, 85, GW 20, 71–72, 121–122. The premise on contributions explicates the restricted
treatment of the metaphysical definition in §85. It would need reconsideration for a judgment
whose subject is already determined. -/
theorem thePredicateExpressesTheMetaphysicalDefinition :
    ∀ (S P D : Type) (subjectContributes : S → D → Prop) (predicateExpresses : P → D → Prop)
      (judgmentExpresses : S → P → D → Prop) (indeterminate : S → Prop), (∀ (s : S) (p : P) (d :
      D), (judgmentExpresses s p d) ↔ (subjectContributes s d) ∨ (predicateExpresses p d)) → (∀ (s
      : S), (indeterminate s) → (∀ (d : D), ¬subjectContributes s d)) → (∀ (s : S), (indeterminate
      s) → (∀ (p : P) (d : D), (judgmentExpresses s p d) ↔ (predicateExpresses p d))) := by
  intro S P D subjectContributes predicateExpresses judgmentExpresses indeterminate content bare s h p d
  apply (content s p d).trans
  exact ⟨fun alternatives => alternatives.elim (fun first => (bare s h d first).elim) id, Or.inr⟩

/-- §86, GW 20, 122–123. The alternatives are the readings of I = I and intellectual intuition
considered in the remark. Treating them solely as immediate reduces them to being by an explicit
premise from §86. -/
theorem whyMediatedFormsPresupposeABeginning :
    ∀ (F : Type) (mediated firstBeginning takenImmediately pureBeing : F → Prop) (presupposes : F
      → F → Prop), (∀ (f : F), (mediated f) → (∃ (a : F), (presupposes f a))) → (∀ (f : F),
      (firstBeginning f) → (∀ (a : F), ¬presupposes f a)) → (∀ (f : F), (takenImmediately f) →
      (pureBeing f)) → (∀ (f : F), (mediated f) → ¬firstBeginning f) ∧ (∀ (f : F), ((mediated f) ∨
      (takenImmediately f)) → (firstBeginning f) → (pureBeing f)) := by
  intro F mediated firstBeginning takenImmediately pureBeing presupposes prior first immediate
  have excludes : ∀ f, mediated f → ¬firstBeginning f := by
    intro f m start
    obtain ⟨a,assumed⟩ := prior f m
    exact first f start a assumed
  exact ⟨excludes,fun f alternatives start => alternatives.elim (fun m => (excludes f m start).elim) (immediate f)⟩

/-- §§86–87, GW 20, 122–124. The remark describes both as attempts to find a fixed determination
of being against nothing. Determinability itself is already more specific than sheer
indeterminacy. -/
theorem fixingBeingChangesTheBeginning :
    ∀ (X D : Type) (constantInChange determinableMatter firstBeing : X → Prop) (further : X → D →
      Prop), (∀ (x : X), (constantInChange x) → (∃ (d : D), (further x d))) → (∀ (x : X),
      (determinableMatter x) → (∃ (d : D), (further x d))) → (∀ (x : X), (firstBeing x) → (∀ (d :
      D), ¬further x d)) → (∀ (x : X), (constantInChange x) ∨ (determinableMatter x) → ¬firstBeing
      x) := by
  intro X D constantInChange determinableMatter firstBeing further abiding matter pure x h beginning
  obtain ⟨d,more⟩ := h.elim (abiding x) (matter x)
  exact pure x beginning d more

/-- §§87–88, GW 20, 123–124. The two applications to a single determination represent the
analytical move described at the start of §88. The equivalence concerns the respects specified
here. Difference and becoming remain to be expressed. -/
theorem pureAbstractionAsImmediateNegativity :
    ∀ (D : Type) (being abstraction absoluteNegative immediate selfEqual nothing : D → Prop), (∀
      (d : D), (being d) → (abstraction d) ∧ (immediate d)) → (∀ (d : D), (abstraction d) →
      (absoluteNegative d)) → (∀ (d : D), (absoluteNegative d) → (immediate d) → (nothing d)) → (∀
      (d : D), (nothing d) → (immediate d) ∧ (selfEqual d)) → (∀ (d : D), (immediate d) →
      (selfEqual d) → (being d)) → (∀ (d : D), (being d) ↔ (nothing d)) := by
  intro D being abstraction absoluteNegative immediate selfEqual nothing pure negative forward equal backward d
  constructor
  · intro b
    obtain ⟨ab,i⟩ := pure d b
    exact forward d (negative d ab) i
  · intro n
    obtain ⟨i,s⟩ := equal d n
    exact backward d i s

/-- §§87–88, GW 20, 123–125. Opposition is Hegel's explicit second claim in §88, remark 1. The
class of determinations is restricted to those available in the immediate beginning. A further
concrete difference changes the subject. -/
theorem anUnexpressedDifferenceAtTheBeginning :
    ∀ (P : Type) (marksBeing marksNothing expressesDifference : P → Prop) (opposed : Prop),
      opposed → (∀ (p : P), (marksBeing p) ↔ (marksNothing p)) → (∀ (p : P), (expressesDifference
      p) → ((marksBeing p) ∧ ¬marksNothing p) ∨ ((marksNothing p) ∧ ¬marksBeing p)) → opposed ∧
      ¬(∃ (p : P), (expressesDifference p)) := by
  intro P marksBeing marksNothing expressesDifference opposed contrast shared distinguishes
  refine ⟨contrast,?_⟩
  rintro ⟨p,h⟩
  rcases distinguishes p h with ⟨b,n⟩ | ⟨n,b⟩
  · exact n ((shared p).mp b)
  · exact b ((shared p).mpr n)

/-- §88, GW 20, 125–126. The formula treats the first class of examples in §88, remark 2. The
second concerns ends and ideas essential in themselves, for which bare being and nonbeing are
inadequate. -/
theorem thePresupposedEndsOfAConcreteContent :
    ∀ (O E : Type) (useMatters purelyAbstract : O → Prop) (dependsOn : O → E → Prop) (presupposed
      : E → Prop), (∀ (o : O), (useMatters o) → (∃ (e : E), (dependsOn o e) ∧ (presupposed e))) →
      (∀ (o : O), (purelyAbstract o) → (∀ (e : E), (presupposed e) → ¬dependsOn o e)) → (∀ (o :
      O), (useMatters o) → ¬purelyAbstract o) ∧ (∀ (o : O), (∀ (e : E), (dependsOn o e) →
      ¬presupposed e) → ¬useMatters o) := by
  intro O E useMatters purelyAbstract dependsOn presupposed purpose abstractly
  constructor
  · intro o matters pure
    obtain ⟨e,depends,valid⟩ := purpose o matters
    exact abstractly o pure e valid depends
  · intro o none matters
    obtain ⟨e,depends,valid⟩ := purpose o matters
    exact none e depends valid

end PhilosophyLean.HegelEncyclopedia.BeingEntry

namespace PhilosophyLean.HegelLogic.InfiniteMath

open PhilosophyLean.HegelLogic
open PhilosophyLean.HegelLogic.Quantum

/-! ## 无限量的数学例子、量比和尺度 -/

/-- GW 11, 153–155. The witness is drawn from the purpose Hegel gives for introducing the
infinite. A separate issue is whether an agreement of answers justifies the manner of calculation. -/
theorem resultsThatTheOrdinaryMethodCannotSupply :
    ∀ (R : Type) (sought obtainableByOrdinaryMethod checkedByAgreement : R → Prop), (∃ (r : R),
      (sought r) ∧ ¬obtainableByOrdinaryMethod r) → (∀ (r : R), (checkedByAgreement r) →
      (obtainableByOrdinaryMethod r)) → (∃ (r : R), (sought r) ∧ ¬checkedByAgreement r) ∧ ¬(∀ (r :
      R), (sought r) → (checkedByAgreement r)) := by
  intro R sought obtainableByOrdinaryMethod checkedByAgreement aims needs
  obtain ⟨r,s,n⟩ := aims
  have none : ¬checkedByAgreement r := fun c => n (needs r c)
  exact ⟨⟨r,s,none⟩,fun all => none (all r s)⟩

/-- GW 11, 154–155. The assumptions retain the increment as a quantity. Hegel goes on to examine
whether the operation actually concerns a ratio of vanishing quantities instead. -/
theorem theApparentInexactnessOfDroppingATerm :
    ∀ (Q : Type) (add : Q → Q → Q) (zero : Q), (∀ (x : Q), (add x zero) = x) → (∀ (x y z : Q),
      (add x y) = (add x z) → y = z) → (∀ (x h : Q), (add x h) = x ↔ h = zero) := by
  intro Q add zero neutral cancel x h
  constructor
  · intro e
    exact cancel x h zero (e.trans (neutral x).symm)
  · intro e
    exact e.symm ▸ neutral x

/-- GW 11, 155–157. Each positive ratio can be exceeded and diminished. For positive integral
units, a multiple of either exceeds any given multiple of the other. Their multiples have no
common finite upper bound. -/
theorem exchangeUnits (u v : Nat) (pu : 0 < u) (pv : 0 < v) :
    (∀ x, proper x → ¬ ((∀ y, proper y → ¬ below x y) ∨
      (∀ y, proper y → ¬ below y x))) ∧
    (∀ n, ∃ m, measured u n < measured v m) ∧
    (∀ m, ∃ n, measured v m < measured u n) ∧
    ¬ ∃ k, ∀ n, measured u n ≤ k := by
  have more (w : Nat) (p : 0 < w) (k : Nat) : ∃ n, k < measured w n :=
    ⟨k+1,Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ p)⟩
  refine ⟨?_,fun n => more v pv _,fun m => more u pu _,?_⟩
  · intro x px maxmin
    obtain ⟨a,b,pa,pb,lo,hi⟩ := neitherExtreme x px
    exact maxmin.elim (fun top => top b pb hi) (fun bot => bot a pa lo)
  · rintro ⟨k,bound⟩
    obtain ⟨n,big⟩ := more u pu k
    exact Nat.not_le_of_lt big (bound n)

/-- GW 11, 156–157. For a positive integral unit every finite multiple is surpassed by a number,
but there is no number surpassing all the multiples. -/
theorem scopeOfCounting (u : Nat) (pu : 0 < u) :
    (∀ n, ∃ i, measured u n < i) ∧
    ¬ ∃ i, ∀ n, measured u n < i := by
  refine ⟨fun n => ⟨_,Nat.lt_succ_self _⟩,?_⟩
  rintro ⟨i,never⟩
  exact (exchangeUnits u u pu pu).2.2.2 ⟨i,fun n => Nat.le_of_lt (never n)⟩

/-- GW 11, 158, 163. With a positive denominator a fraction equals two sevenths exactly when its
terms are two and seven times the same positive integer. -/
theorem seventhRepresentatives (a b : Nat) (pb : 0 < b) :
    sameRatio (a,b) (2,7) ↔ ∃ k, 0 < k ∧ a = 2*k ∧ b = 7*k := by
  change a*7 = 2*b ↔ _
  constructor
  · intro eq
    exact ⟨a/2,by omega,by omega,by omega⟩
  · rintro ⟨k,_,rfl,rfl⟩
    omega

/-- GW 11, 158, 163. The witnesses are twice and seven times the successor of the given bound.
Their numerical differences disappear only with respect to the fraction represented. -/
theorem theExamplesFourFourteenthsAndSixTwentyFirsts :
    ∀ (n : Nat), (sameRatio ((4 , 14)) ((2 , 7))) ∧ (sameRatio ((6 , 21)) ((2 , 7))) ∧ (∃ (a b :
      Nat), n < a ∧ n < b ∧ (sameRatio ((a , b)) ((2 , 7)))) := by
  intro n
  refine ⟨by unfold sameRatio; decide,by unfold sameRatio; decide,2*(n+1),7*(n+1),by omega,by omega,?_⟩
  exact (seventhRepresentatives _ _ (by omega)).mpr ⟨n+1,Nat.succ_pos _,rfl,rfl⟩

/- 七分之二的小数，余数和每一次截断所定的区间。 -/

def digits (n : Nat) := (2*10^n)/7
def rest (n : Nat) := (2*10^n)%7

/-- GW 11, 159–160. Long division gives the first six digits 285714. Six further steps restore the
current remainder and append the corresponding six-digit block. -/
theorem decimalCycle (n : Nat) :
    digits 6 = 285714 ∧ rest (n+6) = rest n ∧
    digits (n+6) = 1000000*digits n + (1000000*rest n)/7 := by
  have eq : 2*10^(n+6) = 7*(1000000*digits n) + 1000000*rest n := by
    rw [Nat.pow_add,← Nat.mul_assoc,Nat.mul_comm (2 * 10^n),
      ← Nat.div_add_mod (2*10^n) 7,Nat.mul_add,Nat.mul_left_comm _ 7]
    rfl
  refine ⟨by decide,?_,?_⟩
  · unfold rest
    rw [Nat.pow_add,← Nat.mul_assoc,Nat.mul_mod _ (10^6),
      show 10^6%7 = 1 by decide,Nat.mul_one,Nat.mod_mod]
  · change (2*10^(n+6))/7 = _
    rw [eq,Nat.mul_add_div (by decide : 0 < 7)]

/-- GW 11, 159–161. After n decimal digits the accumulated integer D and the remainder r satisfy
7D + r = 2 times ten to the n, with r strictly between zero and seven. Every truncation falls
short. -/
theorem decimalShortfall (n : Nat) :
    7*digits n + rest n = 2*10^n ∧ 0 < rest n ∧ rest n < 7 ∧
    below (digits n,10^n) (2,7) := by
  have eq : 7*digits n + rest n = 2*10^n := Nat.div_add_mod _ _
  have small : rest n < 7 := Nat.mod_lt _ (by decide)
  have nonzero : 0 < rest n := by
    clear eq small
    induction n with
    | zero => decide
    | succ n ih =>
      have h : rest n < 7 := Nat.mod_lt _ (by decide)
      change 0 < 2*10^(n+1)%7
      rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_mod _ 10,show 10%7=3 by decide]
      change 0 < rest n * 3 % 7
      omega
  refine ⟨eq,nonzero,small,?_⟩
  change digits n * 7 < 2 * 10^n
  omega

/-- GW 11, 159–160. For each positive rational tolerance all sufficiently long truncations have
smaller errors. No truncation is exact. -/
theorem decimalPrecision (e : Nat × Nat) (pe : proper e) :
    (∃ N, ∀ n, N ≤ n → below (rest n,7*10^n) e) ∧ (∀ n, ¬ sameRatio (digits n,10^n) (2,7)) := by
  refine ⟨⟨e.2,fun n hn => ?_⟩,fun n => Nat.ne_of_lt (decimalShortfall n).2.2.2⟩
  have grow : n < 10^n := by
    clear hn
    induction n with
    | zero => decide
    | succ m ih => rw [Nat.pow_succ]; omega
  obtain ⟨_,_,small,_⟩ := decimalShortfall n
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt hn grow)
      (decimalShortfall n).2.1)
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt small))
      (Nat.le_mul_of_pos_left _ pe.1))

def fitsDigits (a b : Nat) :=
  ∀ n, b*digits n ≤ a*10^n ∧ a*10^n < b*(digits n + 1)

/-- GW 11, 159–161. A nonnegative rational number belongs to every interval determined by the
decimal prefixes exactly when it equals two sevenths. -/
theorem allDigits (a b : Nat) (pb : 0 < b) :
    fitsDigits a b ↔ sameRatio (a,b) (2,7) := by
  have cell (n : Nat) : 7*(b*digits n) ≤ 2*(b*10^n) ∧
      2*(b*10^n) < 7*(b*digits n)+7*b := by
    obtain ⟨eq,_,small,_⟩ := decimalShortfall n
    have bounds := congrArg (b*·) eq
    dsimp only at bounds
    rw [Nat.mul_add,Nat.mul_left_comm b 7,Nat.mul_left_comm b 2] at bounds
    have rem := Nat.mul_lt_mul_of_pos_left small pb
    rw [Nat.mul_comm b 7] at rem
    have positive := Nat.zero_le (b*rest n)
    omega
  change fitsDigits a b ↔ a*7=2*b
  constructor
  · intro fits
    let n := 7*b
    have hn : n < 10^n := by
      suffices ∀ i : Nat, i < 10^i from this _
      intro i
      induction i with
      | zero => decide
      | succ i ih => rw [Nat.pow_succ]; omega
    obtain ⟨lo,hi⟩ := cell n
    obtain ⟨p,q⟩ := fits n
    rw [Nat.mul_add,Nat.mul_one] at q
    have step (x y : Nat) (h : x < y) : x*10^n + 10^n ≤ y*10^n := by
      simpa only [Nat.succ_mul] using Nat.mul_le_mul_right (10^n) h
    rcases Nat.lt_trichotomy (a*7) (2*b) with lt | eq | gt
    · have far := step _ _ lt
      rw [Nat.mul_comm a 7,Nat.mul_assoc 7,Nat.mul_assoc 2] at far
      omega
    · exact eq
    · have far := step _ _ gt
      rw [Nat.mul_comm a 7,Nat.mul_assoc 7,Nat.mul_assoc 2] at far
      omega
  · intro eq n
    obtain ⟨lo,hi⟩ := cell n
    have same := congrArg (· * 10^n) eq
    dsimp only at same
    rw [Nat.mul_comm a 7,Nat.mul_assoc 7,Nat.mul_assoc 2] at same
    rw [Nat.mul_add,Nat.mul_one]
    omega

def partialPowers (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => partialPowers a n + a^n

/-- GW 11, 159–161. With S the sum of the first n powers starting at a to the zero, S plus a to
the n equals one plus a times S. -/
theorem finitePowers (a n : Nat) :
    partialPowers a n + a^n = 1 + a * partialPowers a n := by
  induction n with
  | zero => simp [partialPowers]
  | succ n ih =>
    rw [partialPowers,Nat.pow_succ,Nat.mul_add,← Nat.add_assoc,← ih,Nat.mul_comm (a^n)]

/-- GW 11, 159–161. This substitutes one half into Hegel’s example. Reversing the order of the
numerators after clearing the common denominator gives the finite power sum with base two. -/
theorem theRemainingPartOfTheHalvingSeries :
    ∀ (n : Nat), (partialPowers 2 (n + 1)) + 1 = 2 * 2 ^ n ∧ (partialPowers 2 (n + 1)) < 2 * 2 ^ n
      ∧ (∀ (b : Nat), 0 < b → b ≤ n → (below ((1 , 2 ^ n)) ((1 , b)))) := by
  intro n
  have eq : partialPowers 2 (n+1) + 1 = 2 * 2^n := by
    have h := finitePowers 2 (n+1)
    rw [Nat.pow_succ] at h
    omega
  have grow (i : Nat) : i < 2^i := by
    induction i with
    | zero => decide
    | succ i ih => rw [Nat.pow_succ]; omega
  refine ⟨eq,by omega,?_⟩
  intro b _ le
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt le (grow n)) Nat.zero_lt_one

def innerPoint (x y d : Nat) :=
  x*x + y*y + 4*(d*d) = 4*x*d + d*d

def radial (n : Nat) := (n*n+9,n*n+1)

/-- GW 11, 161–163. In an illustrative pair of circles of radii four and one with centres at the
origin and at (2,0), the specified rational points on the inner circle have squared distances from
the outer centre equal to (n²+9)/(n²+1), between one and sixteen. -/
theorem twoCircles (n : Nat) :
    let x := n*n+3
    let y := 2*n
    let d := n*n+1
    innerPoint x y d ∧ sameRatio (x*x+y*y,d*d) (radial n) ∧
      below (1,1) (radial n) ∧ below (radial n) (16,1) := by
  dsimp only
  have norm : (n*n+3)*(n*n+3)+2*n*(2*n) = (n*n+9)*(n*n+1) := by
    rw [show 2*n*(2*n) = 4*(n*n) from (ratios 2 0 n).2]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  refine ⟨?_,?_,?_,?_⟩
  · unfold innerPoint
    rw [norm,Nat.mul_assoc 4]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  · change _ * (n*n+1) = (n*n+9) * _
    rw [norm,Nat.mul_assoc]
  · unfold below radial; dsimp; have := Nat.zero_le (n*n); omega
  · unfold below radial; dsimp; have := Nat.zero_le (n*n); omega

/-- GW 11, 162–163. For m less than n the squared distance at n is strictly less than that at m.
The bounded family therefore displays infinitely many distinct values. -/
theorem unequalRadii {m n : Nat} (less : m < n) : below (radial n) (radial m) := by
  have sq := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right m (Nat.le_of_lt less))
    (Nat.mul_lt_mul_of_pos_left less (Nat.lt_of_le_of_lt (Nat.zero_le _) less))
  unfold below radial
  dsimp only
  rw [Nat.add_mul,Nat.add_mul (m*m),Nat.mul_add (n*n),Nat.mul_add (m*m),
    Nat.mul_comm (n*n) (m*m)]
  omega

def parabola (p : Nat) (v : Nat × Nat) := v.2*v.2 = p*v.1

/-- GW 11, 163–164. For two positive integral solutions of y squared equals p times x with the
same p, equality of the direct ratios holds exactly when the solutions coincide. -/
theorem changingRatio {p : Nat} {a b : Nat × Nat} (pa : proper a) (pb : proper b)
    (ha : parabola p a) (hb : parabola p b) :
    sameRatio a b ↔ a = b := by
  constructor
  · intro same
    unfold sameRatio at same
    unfold parabola at ha hb
    have scaled := congrArg (p*·) same
    dsimp only at scaled
    rw [← Nat.mul_assoc,← Nat.mul_assoc,← ha,← hb,Nat.mul_assoc,
      Nat.mul_assoc b.2,Nat.mul_comm b.2 a.2] at scaled
    have ey := Nat.mul_right_cancel (Nat.mul_pos pa.2 pb.2) scaled
    rw [ey] at same
    exact Prod.ext (Nat.mul_right_cancel pb.2 same) ey
  · rintro rfl
    rfl

/-- GW 11, 163–164. The family (pn²,pn) supplies positive integral points for positive p and n.
Over the naturals y is unique when it exists, but for p equal to one and x equal to two it does
not exist. Over the integers two values square to four. -/
theorem branchCondition (p : Nat) (pos : 0 < p) :
    (∀ n, 0 < n → proper (p*(n*n),p*n) ∧ parabola p (p*(n*n),p*n)) ∧
    (∀ x y z, parabola p (x,y) → parabola p (x,z) → y = z) ∧
    (¬ ∃ y, parabola 1 (2,y)) ∧
    (∃ y z : Int, y ≠ z ∧ y*y = 4 ∧ z*z = 4) := by
  have strict (a b : Nat) (lt : a < b) : a*a < b*b :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.le_of_lt lt))
      (Nat.mul_lt_mul_of_pos_left lt (Nat.lt_of_le_of_lt (Nat.zero_le _) lt))
  refine ⟨?_,?_,?_,⟨2,-2,by decide,by decide,by decide⟩⟩
  · intro n pn
    refine ⟨⟨Nat.mul_pos pos (Nat.mul_pos pn pn),Nat.mul_pos pos pn⟩,?_⟩
    exact ((ratios p 0 n).2).trans (Nat.mul_assoc _ _ _)
  · intro x y z hy hz
    have eq : y*y = z*z := Eq.trans hy (Eq.symm hz)
    rcases Nat.lt_trichotomy y z with h | h | h
    · exact (Nat.ne_of_lt (strict y z h) eq).elim
    · exact h
    · exact (Nat.ne_of_lt (strict z y h) eq.symm).elim
  · rintro ⟨y,hy⟩
    change y*y = 2 at hy
    by_cases small : y ≤ 1
    · have := Nat.mul_le_mul small small; omega
    · have big : 2 ≤ y := by omega
      have := Nat.mul_le_mul big big; omega

/-- GW 11, 163–164. The abscissae are chosen from actual positive solutions so that neither
calculation needs an assumption that all natural numbers occur as abscissae. -/
theorem lineAndParabolaAtTwoAbscissae :
    ∀ (a p : Nat) (u v : Nat × Nat), (proper u) → (proper v) → (parabola p u) → (parabola p v) →
      (Prod.fst u) ≠ (Prod.fst v) → (sameRatio ((a * (Prod.fst u) , (Prod.fst u))) ((a * (Prod.fst
      v) , (Prod.fst v)))) ∧ ¬sameRatio u v := by
  intro a p u v pu pv hu hv diff
  constructor
  · change a * u.1 * v.1 = a * v.1 * u.1
    rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm u.1]
  · intro same
    exact diff (congrArg Prod.fst ((changingRatio pu pv hu hv).mp same))

def upperApproach (r : Nat → Nat × Nat) (p : Nat × Nat) :=
  0 < p.2 ∧ ∀ k : Nat, ∃ N, ∀ n, N ≤ n →
    ∃ e : Nat, (r n).1*p.2 = p.1*(r n).2+e ∧ e*k < (r n).2*p.2

def secant (y n : Nat) := (2*y*(n+1)+1,n+1)

/-- GW 11, 165–167. For d equal to n plus one, increasing y by one over d in x equals y squared
gives the difference quotient (2yd+1)/d. It is strictly greater than 2y and decreases at each
step. -/
theorem squareSecant (y n : Nat) :
    let d := n+1
    (y*d+1)*(y*d+1) = (y*d)*(y*d)+(secant y n).1 ∧
    sameRatio ((secant y n).1*d,d*d) (secant y n) ∧
    below (2*y,1) (secant y n) ∧
    below (secant y (n+1)) (secant y n) := by
  unfold below secant
  dsimp only
  refine ⟨?_,Nat.mul_assoc _ _ _,?_,?_⟩
  · rw [Nat.add_mul,Nat.mul_add,Nat.mul_assoc 2]
    omega
  · omega
  · rw [Nat.add_mul,Nat.add_mul (2*y*(n+1)),Nat.mul_right_comm (2*y)]
    omega

/-- GW 11, 166–167. The square difference quotients approach 2y from above. Both increments
eventually fall below any given positive rational bound. -/
theorem disappearingPair (y : Nat) :
    upperApproach (secant y) (2*y,1) ∧
    ∀ b, proper b → ∃ N, ∀ n, N ≤ n →
      below (1,n+1) b ∧ below ((secant y n).1,(n+1)*(n+1)) b := by
  refine ⟨⟨Nat.zero_lt_one,fun k => ⟨k,fun n hn => ⟨1,by simp [secant],?_⟩⟩⟩,?_⟩
  · simp [secant, Nat.lt_succ_of_le hn]
  · intro b ok
    obtain ⟨M,small⟩ := everSmaller.2 b ok
    refine ⟨M+(2*y+1)*b.2,fun n hn => ⟨small n (Nat.le_trans (Nat.le_add_right _ _) hn),?_⟩⟩
    have top : 2*y*(n+1)+1 ≤ (2*y+1)*(n+1) := by
      rw [Nat.add_mul,Nat.one_mul]; omega
    have edge : (2*y+1)*b.2 < n+1 := by omega
    have large := Nat.mul_lt_mul_of_pos_right edge (Nat.succ_pos n)
    rw [Nat.mul_right_comm (2*y+1)] at large
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right b.2 top) large)
      (Nat.le_mul_of_pos_left _ ok.1)

/-- GW 11, 166–167. A sequence of ratios approaching two targets from above in the specified sense
forces equality of the targets by cross multiplication. -/
theorem uniqueApproach {r : Nat → Nat × Nat} {p q : Nat × Nat}
    (hp : upperApproach r p) (hq : upperApproach r q) : sameRatio p q := by
  obtain ⟨m,hm⟩ := hp.2 (p.2*q.2)
  obtain ⟨n,hn⟩ := hq.2 (p.2*q.2)
  obtain ⟨a,ea,la⟩ := hm (m+n) (Nat.le_add_right _ _)
  obtain ⟨b,eb,lb⟩ := hn (m+n) (Nat.le_add_left _ _)
  rw [Nat.mul_comm p.2,← Nat.mul_assoc] at la
  rw [← Nat.mul_assoc] at lb
  have s := Nat.lt_of_mul_lt_mul_right la
  have t := Nat.lt_of_mul_lt_mul_right lb
  have close : p.1*q.2*(r (m+n)).2 + a*q.2 = q.1*p.2*(r (m+n)).2 + b*p.2 := by
    rw [Nat.mul_right_comm p.1,Nat.mul_right_comm q.1,← Nat.add_mul,← Nat.add_mul,
        ← ea,← eb,Nat.mul_right_comm]
  have sep (u v : Nat) (h : u < v) :
      u*(r (m+n)).2 + (r (m+n)).2 ≤ v*(r (m+n)).2 := by
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right (r (m+n)).2 h
  unfold sameRatio
  rcases Nat.lt_trichotomy (p.1*q.2) (q.1*p.2) with h | h | h
  · have := sep _ _ h
    have nonneg := Nat.zero_le (b*p.2)
    omega
  · exact h
  · have := sep _ _ h
    have nonneg := Nat.zero_le (a*q.2)
    omega

/-- GW 11, 165, 169–170. The first clause concerns a polynomial equation, which degenerates at
zero. The second uses positive target denominators in the definition of approach. -/
theorem whatIsLostWhenBothTermsAreWrittenAsZero :
    (∀ (p : Nat × Nat), (sameRatio ((0 , 0)) p)) ∧ ¬(∃ (q : Nat × Nat), (upperApproach ((secant
      1)) q) ∧ (upperApproach ((secant 2)) q)) := by
  refine ⟨fun p => by simp [sameRatio],?_⟩
  rintro ⟨q,h,k⟩
  have firstRatio : q.1*1 = 2*q.2 := uniqueApproach h (disappearingPair 1).1
  have secondRatio : q.1*1 = 4*q.2 := uniqueApproach k (disappearingPair 2).1
  have := h.1
  omega

/-- GW 11, 168–169. Represent the heights and the allowance by integral multiples of a common
unit. The allowance illustrates the empirical sense of accuracy in Wolff’s example. -/
theorem wolffsGrainOfSand :
    ∀ (height grain tolerance : Nat), 0 < grain → grain ≤ height → grain ≤ tolerance → (height -
      grain) + tolerance ≥ height ∧ height - grain < height := by
  intro height grain tolerance positive within allowance
  omega

/- 自然数多项式增量中一次项的系数。式中把余项写成步长平方的倍数。 -/

def first (f : Nat → Nat) (x d : Nat) :=
  ∀ h, ∃ r : Nat, f (x+h) = f x + h*(d+h*r)

/-- GW 11, 171, 174. If for every natural increment h the change can be written as h times d plus
h squared times a natural remainder, d is unique. -/
theorem firstUnique {f : Nat → Nat} {x d e : Nat} (fd : first f x d)
    (fe : first f x e) : d = e := by
  let h := d+e+1
  obtain ⟨u,hu⟩ := fd h
  obtain ⟨v,hv⟩ := fe h
  have same : d+h*u = e+h*v :=
    Nat.mul_left_cancel (Nat.succ_pos _) (Nat.add_left_cancel (hu.symm.trans hv))
  have rem := congrArg (· % h) same
  dsimp only at rem
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega : d<h),Nat.mod_eq_of_lt (by omega : e<h)] at rem
  exact rem

/-- GW 11, 171–174. For functions satisfying the algebraic first-order condition at the same
point, the coefficient of their sum is the sum of their coefficients. -/
theorem firstSum {f g : Nat → Nat} {x d e : Nat} (fd : first f x d)
    (ge : first g x e) : first (fun u => f u + g u) x (d+e) := by
  intro h
  obtain ⟨a,ha⟩ := fd h
  obtain ⟨b,hb⟩ := ge h
  refine ⟨a+b,?_⟩
  dsimp only
  rw [ha,hb]
  simp only [Nat.mul_add,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]

/-- GW 11, 172–174. For two expansions at the same point the product coefficient is the original
value of each factor times the coefficient of the other, added together. -/
theorem firstProduct {f g : Nat → Nat} {x d e : Nat} (fd : first f x d)
    (ge : first g x e) : first (fun u => f u * g u) x (g x*d + f x*e) := by
  intro h
  obtain ⟨a,ha⟩ := fd h
  obtain ⟨b,hb⟩ := ge h
  refine ⟨g x*a + f x*b + (d+h*a)*(e+h*b),?_⟩
  dsimp only
  rw [ha,hb]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
    Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]

/-- GW 11, 172, 174. The identity function has coefficient one with zero remainder, so the two
terms of the product rule coincide. -/
theorem theSquareFromTheProductRule :
    ∀ (x : Nat), (first (fun (u : Nat) => u * u) x (2 * x)) := by
  intro x
  have i : first (fun u => u) x 1 := by
    intro h
    exact ⟨0,by simp⟩
  have square := firstProduct i i
  simpa only [Nat.mul_one,Nat.two_mul] using square

/-- GW 11, 171, 175. The last substitution is in the expression after cancellation. The example
illustrates the order of Landen’s operations as reported through Lagrange. -/
theorem equatingTheArgumentsAfterDivision :
    ∀ (x h : Nat), (x + h) * (x + h) = x * x + h * ((x + h) + x) ∧ (0 < h → (∀ (d : Nat), (x + h)
      * (x + h) = x * x + h * d → d = (x + h) + x)) ∧ (x + 0) + x = 2 * x := by
  intro x h
  have identity : (x+h)*(x+h) = x*x + h*((x+h)+x) := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm x h]
    omega
  refine ⟨identity,?_,by rw [Nat.add_zero,Nat.two_mul]⟩
  intro p d eq
  exact Nat.mul_left_cancel p (Nat.add_left_cancel (eq.symm.trans identity))

/-- GW 11, 172–173. For a product with central factors x and y the symmetric difference,
multiplied by four, is four times ya plus xb taken together. The forward difference from those
same letters, multiplied by four, adds another 4ab. They coincide exactly when a or b vanishes. -/
theorem centeredProduct (x y a b : Int) :
    let mid := (2*x+a)*(2*y+b) - (2*x-a)*(2*y-b)
    let forward := (x+a)*(y+b) - x*y
    mid = 4*(y*a+x*b) ∧ 4*forward = mid + 4*(a*b) ∧
      (mid = 4*forward ↔ a = 0 ∨ b = 0) := by
  dsimp only
  rw [← Int.mul_eq_zero]
  simp only [Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub,Int.mul_assoc,
    Int.mul_left_comm a 2 y,Int.mul_comm a y]
  omega

/-- GW 11, 172–174. With increments ha and hb, the forward product includes the term h²ab. Its
first-order coefficient is exactly the coefficient in h times the sum ya plus xb. -/
theorem sameLinearPart (x y a b : Nat) :
    let k := y*a + x*b
    first (fun h => (x+h*a)*(y+h*b)) 0 k ∧
    first (fun h => h*k) 0 k ∧
    (∀ h, (x+h*a)*(y+h*b) = x*y+h*k+h*h*(a*b)) := by
  have linear (u v : Nat) : first (fun h => u+h*v) 0 v := by
    intro h; exact ⟨0,by simp⟩
  refine ⟨?_,fun h => ⟨0,by simp⟩,fun h => ?_⟩
  · simpa using firstProduct (linear x a) (linear y b)
  · simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm,
      Nat.mul_comm,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

/-- GW 11, 173. The quadratic expression is an illustration. The coefficient of t squared is kept
separate from acceleration itself, which in the usual convention is twice this coefficient. -/
theorem whichTermMattersForTheMotion :
    ∀ (x v a : Nat), (first (fun (t : Nat) => x + t * v + t * t * a) 0 v) ∧ (∀ (t : Nat), 0 < t →
      (∀ (b : Nat), x + t * v + t * t * a = x + t * v + t * t * b → a = b)) ∧ (0 < a → (∀ (t :
      Nat), 0 < t → x + t * v < x + t * v + t * t * a)) := by
  intro x v a
  refine ⟨?_,?_,?_⟩
  · intro h
    refine ⟨a,?_⟩
    simp only [Nat.zero_add,Nat.zero_mul,Nat.add_zero,Nat.mul_add,Nat.add_assoc,Nat.mul_assoc]
  · intro t p b e
    exact Nat.mul_left_cancel (Nat.mul_pos p p) (Nat.add_left_cancel e)
  · intro pos t p
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.mul_pos p p) pos)

/-- GW 11, 172–174. For a positive integral power, the algebraic first-order condition holds
exactly for the exponent times the preceding power of the argument. -/
theorem powerCoefficient (n x d : Nat) :
    first (fun u => u^(n+1)) x d ↔ d = (n+1)*x^n := by
  have idFirst : first (fun u => u) x 1 := fun h => ⟨0,by simp⟩
  have formula (m : Nat) : first (fun u => u^(m+1)) x ((m+1)*x^m) := by
    induction m with
    | zero => simpa using idFirst
    | succ m ih =>
      have step := firstProduct ih idFirst
      have eq : x*((m+1)*x^m) + x^(m+1)*1 = (m+1+1)*x^(m+1) := by
        rw [Nat.mul_left_comm x,Nat.mul_comm x (x^m),← Nat.pow_succ,
          Nat.mul_one,Nat.succ_mul (m+1)]
      rw [eq] at step
      exact step
  exact ⟨fun fd => firstUnique fd (formula n),fun eq => eq.symm ▸ formula n⟩

/-- GW 11, 173–175. For k greater than one the square of one over k lies strictly between zero and
two over k. The first-order coefficient of the square is two at one and zero at zero. -/
theorem dominantTerm (k : Nat) (large : 1 < k) :
    let h2 := (1,k*k)
    below h2 (2,k) ∧ below (0,k) h2 ∧
    first (fun u => u^2) 1 2 ∧ first (fun u => u^2) 0 0 := by
  refine ⟨?_,?_,(powerCoefficient 1 1 2).mpr rfl,(powerCoefficient 1 0 0).mpr rfl⟩
  · change 1*k < 2*(k*k)
    have pk : 0 < k := by omega
    have twice := Nat.mul_lt_mul_of_pos_right (by decide : 1 < 2) (Nat.mul_pos pk pk)
    rw [Nat.one_mul] at twice
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right large pk) twice
  · change 0*(k*k) < 1*k
    omega

/-- GW 11, 175–177. The curve (3t,4t+t²) and its tangent model (3t,4t) have the same two
first-order coefficients at zero. No positive integral parameter gives a chord in that exact
direction. The coefficients form the legs of a 3–4–5 triangle, and exchanging them changes their
ratio. -/
theorem tangentAndChord :
    let x := fun t : Nat => 3*t
    let y := fun t : Nat => 4*t+t*t
    let tangentY := fun t : Nat => 4*t
    first x 0 3 ∧ first y 0 4 ∧ first tangentY 0 4 ∧
      (∀ t, 0 < t → ¬ sameRatio (x t,y t) (3,4)) ∧
      (∀ a b, first x 0 a → first y 0 b →
        a*a+b*b=5*5 ∧ ¬ sameRatio (a,b) (b,a)) := by
  have lx : first (fun t => 3*t) 0 3 := fun h => ⟨0,by simp [Nat.mul_comm]⟩
  have cy : first (fun t => 4*t+t*t) 0 4 := fun h =>
    ⟨1,by simp [Nat.mul_add,Nat.mul_comm]⟩
  refine ⟨lx,cy,fun h => ⟨0,by simp [Nat.mul_comm]⟩,?_,?_⟩
  · intro t pt h
    change 3*t*4 = 3*(4*t+t*t) at h
    rw [Nat.mul_add,Nat.mul_assoc 3 t,Nat.mul_comm t 4] at h
    exact (Nat.ne_of_lt (Nat.lt_add_of_pos_right (Nat.mul_pos
      (by decide : 0 < 3) (Nat.mul_pos pt pt)))) h
  · intro a b ax by'
    rw [firstUnique ax lx,firstUnique by' cy]
    unfold sameRatio; decide

/-- GW 11, 175–177. This computes the special case of equal components. A vanishing increment by
itself gives no equality of the two directional components. -/
theorem exchangingAbscissaAndOrdinate :
    ∀ (x y : Nat), 0 < x → 0 < y → ((sameRatio ((x , y)) ((y , x))) ↔ x = y) := by
  intro x y px py
  constructor
  · intro h
    change x*x = y*y at h
    rcases Nat.lt_trichotomy x y with lt|eq|gt
    · have s := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left lt px) (Nat.mul_le_mul_right y (Nat.le_of_lt lt))
      exact False.elim (Nat.ne_of_lt s h)
    · exact eq
    · have s := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left gt py) (Nat.mul_le_mul_right x (Nat.le_of_lt gt))
      exact False.elim (Nat.ne_of_lt s h.symm)
  · rintro rfl
    rfl

/-- GW 11, 177–178. Q is restricted to the qualitative grounds of the physical relations discussed
here. The alternatives concern Hegel’s account of applied mathematics. His historical judgement of
Newton is a separate question. -/
theorem thePhysicalDeterminationsInAMathematicalProof :
    ∀ (L Q : Type) (physicalLaw : L → Prop) (requires assumesEmpirically : L → Q → Prop)
      (derivedFromMathematics : Q → Prop), (∀ (l : L), (physicalLaw l) → (∃ (q : Q), (requires l
      q))) → (∀ (l : L) (q : Q), (requires l q) → (assumesEmpirically l q) ∨
      (derivedFromMathematics q)) → (∀ (q : Q), ¬derivedFromMathematics q) → (∀ (l : L),
      (physicalLaw l) → (∃ (q : Q), (requires l q) ∧ (assumesEmpirically l q))) := by
  intro L Q physicalLaw requires assumesEmpirically derivedFromMathematics depends sources external l law
  obtain ⟨q,r⟩ := depends l law
  exact ⟨q,r,(sources l q r).resolve_right (external q)⟩

/-- GW 11, 179–180. The arithmetic realizes the common exponent of a direct ratio by a natural
multiplier. The two positive units allow cancellation. -/
theorem oneExponentForBothTerms :
    ∀ (u v m : Nat), 0 < u → 0 < v → (sameRatio (((measured m u) , u)) (((measured m v) , v))) ∧
      (∀ (n : Nat), (sameRatio (((measured m u) , u)) (((measured n v) , v))) → m = n) := by
  intro u v m pu pv
  have common : m*u*v = m*v*u := by
    rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm u v]
  refine ⟨common,?_⟩
  intro n h
  change m*u*v = n*v*u at h
  exact Nat.mul_right_cancel pv (Nat.mul_right_cancel pu (common.symm.trans h))

/-- GW 11, 180–181. A map on natural numbers is additive exactly when it sends zero to zero and
the ratio of value to argument is constant on positive arguments. -/
theorem directLaw (f : Nat → Nat) :
    (∀ a b, f (a+b) = f a + f b) ↔
      f 0=0 ∧ ∀ a b, 0 < a → 0 < b → sameRatio (f a,a) (f b,b) := by
  rw [additiveRatio]
  constructor
  · intro rule
    refine ⟨by rw [rule]; simp [measured],fun a b _ _ => ?_⟩
    rw [rule a,rule b]
    exact Nat.mul_right_comm _ _ _
  · rintro ⟨zero,rule⟩ n
    cases n with
    | zero => simp [measured,zero]
    | succ n =>
      have law : f (n+1)*1 = f 1*(n+1) := rule _ _ (Nat.succ_pos n) Nat.zero_lt_one
      rwa [Nat.mul_one] at law

/-- GW 11, 158, 181. A ratio m to one fixes its numerator at m. A fraction with natural numerator
can have the value two sevenths exactly for positive denominators divisible by seven. -/
theorem numericalOne (m : Nat) :
    (∀ a, sameRatio (a,1) (m,1) ↔ a=m) ∧
    (∀ b, 0<b → ((∃ a, sameRatio (a,b) (2,7)) ↔ ∃ k, 0<k ∧ b=7*k)) ∧
    ¬ ∃ a, sameRatio (a,1) (2,7) := by
  refine ⟨fun a => by simp [sameRatio],?_,?_⟩
  · intro b pos
    constructor
    · rintro ⟨a,h⟩
      obtain ⟨k,p,_,r⟩ := (seventhRepresentatives a b pos).mp h
      exact ⟨k,p,r⟩
    · rintro ⟨k,p,r⟩
      exact ⟨2*k,(seventhRepresentatives _ b pos).mpr ⟨k,p,rfl,r⟩⟩
  · rintro ⟨a,h⟩
    obtain ⟨k,_,_,r⟩ := (seventhRepresentatives a 1 Nat.zero_lt_one).mp h
    omega

/-- GW 11, 181. With multiplier m fixed, adding k to the unit increases the product by km. For
positive k this increase equals k exactly at m equal to one. Common positive scaling preserves the
ratio. -/
theorem proportionalChange (u m k t : Nat) (pk : 0 < k) :
    measured (u+k) m = measured u m + k*m ∧
    (measured (u+k) m = measured u m + k ↔ m=1) ∧
    (0<u → 0<t → sameRatio (measured (t*u) m,t*u) (measured u m,u)) := by
  unfold measured
  refine ⟨Nat.add_mul _ _ _,?_,?_⟩
  · rw [Nat.add_mul]
    constructor
    · intro h
      exact Nat.mul_left_cancel pk ((Nat.add_left_cancel h).trans (Nat.mul_one k).symm)
    · rintro rfl; simp
  · intro _ _
    unfold sameRatio
    dsimp only
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

/- GW 11 第 182、184 页把反比的指数写成两项的和。次版（GW 21 第
313、315 页）写成两项的积。下面先用定积的一个例子，再算初版的定和。 -/

/-- GW 11, 182–184. With product six, either term determines the other where it exists. Increasing
one decreases the other. The pairs can nevertheless have different sums. -/
theorem reverseOrder :
    let r := fun a b : Nat => a*b=6
    (∀ a b, r a b → r b a) ∧
    (∀ a b c, r a b → r a c → b=c) ∧
    (∀ a b c d, r a b → r c d → a<c → d<b) ∧
    ∃ a b c d, r a b ∧ r c d ∧ a<c ∧ a+b≠c+d := by
  dsimp only
  refine ⟨fun a b h => (Nat.mul_comm b a).trans h,?_,?_,⟨1,6,2,3,by decide⟩⟩
  · intro a b c hab hac
    have pa : 0<a := Nat.pos_of_ne_zero (fun h => by rw [h,Nat.zero_mul] at hab; contradiction)
    exact Nat.mul_left_cancel pa (hab.trans hac.symm)
  · intro a b c d hab hcd lt
    have pb : 0<b := Nat.pos_of_ne_zero (fun h => by rw [h,Nat.mul_zero] at hab; contradiction)
    apply Nat.lt_of_mul_lt_mul_left (a := c)
    rw [hcd,← hab]
    exact Nat.mul_lt_mul_of_pos_right lt pb

def transfer (a b c d : Nat) :=
  ∃ k : Nat, c=a+k ∧ b=d+k

/-- GW 11, 182–184. Equal sums of natural pairs are equivalent to obtaining one pair from the
other by moving the same amount from its second term to its first, in one orientation or the
other. -/
theorem conservedSum (a b c d : Nat) :
    a+b=c+d ↔ transfer a b c d ∨ transfer c d a b := by
  constructor
  · intro h
    by_cases forward : a ≤ c
    · exact .inl ⟨c-a,by omega,by omega⟩
    · exact .inr ⟨a-c,by omega,by omega⟩
  · rintro (⟨k,first,second⟩|⟨k,first,second⟩) <;> omega

/-- GW 11, 182–184. This reads the 1812 phrase about how much is gained and lost by way of the
explicit sum on page 184. -/
theorem theExtentOfReciprocalIncreaseAndDecrease :
    ∀ (a b c d k : Nat), a + b = c + d → (c = a + k ↔ b = d + k) ∧ (a < c ↔ d < b) ∧ (a = c ↔ b =
      d) := by
  intro a b c d k whole
  omega

/-- GW 11, 183–184. With fixed positive integral sum, a positive integral complement keeps the
first term at least one below the whole. Positive rational complements permit arbitrary approach,
and a zero complement permits attainment. -/
theorem wholeAndApproach (q : Nat) (pq : 0<q) :
    (∀ a b : Nat, 0<b → a+b=q → a+1≤q) ∧
    (∀ n, q*(n+1)+q=q*(n+2) ∧ below (q*(n+1),n+2) (q,1) ∧
      below (q*(n+1),n+2) (q*(n+2),n+3)) ∧
    (∀ e, proper e → ∃ N, ∀ n, N≤n → below (q,n+2) e) ∧
    (∃ a b, a+b=q ∧ a=q) := by
  refine ⟨fun a b p eq => by omega,?_,?_,⟨q,0,rfl,rfl⟩⟩
  · intro n
    refine ⟨(Nat.mul_succ _ _).symm,?_,?_⟩
    · change q*(n+1)*1 < q*(n+2)
      rw [Nat.mul_one]
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) pq
    · change q*(n+1)*(n+3) < q*(n+2)*(n+2)
      rw [Nat.mul_assoc,Nat.mul_assoc]
      apply Nat.mul_lt_mul_of_pos_left _ pq
      rw [Nat.mul_succ (n+1) (n+2),Nat.succ_mul (n+1) (n+2)]
      omega
  · intro e pe
    refine ⟨q*e.2,fun n hn => ?_⟩
    exact Nat.lt_of_lt_of_le (show q*e.2<n+2 by omega) (Nat.le_mul_of_pos_left _ pe.1)

/-- GW 11, 183–184. The total remains fixed throughout. The strict bound is used to keep the other
side positive. -/
theorem eachSideAsWhatTheOtherLacks :
    ∀ (q a : Nat), a < q → 0 < q - a ∧ a + (q - a) = q ∧ (∀ (b : Nat), a + b = q → b = q - a) ∧ q
      - (q - a) = a := by
  intro q a lt
  exact ⟨by omega,by omega,fun b sum => by omega,by omega⟩

/-- GW 11, 184–185. The proof gives the complementary roles after the transfer. Identity of unit
and amount belongs to the next determination in Hegel’s account of powers. -/
theorem restoringTheWholeThroughTheOtherSide :
    ∀ (whole a b k : Nat), a + b = whole → k ≤ b → (a + k) + (b - k) = whole ∧ whole - (a + k) = b
      - k ∧ whole - (b - k) = a + k := by
  intro whole a b k sum bound
  omega

/-- GW 11, 185. This is the square case of Hegel’s description. The unit is specified before
inferring the count, and positivity allows cancellation. -/
theorem whenTheCountIsTheUnitItself :
    ∀ (u n : Nat), 0 < u → ((measured u n) = u ^ 2 ↔ n = u) := by
  intro u n p
  change u*n = u^2 ↔ n = u
  rw [Nat.pow_two]
  exact ⟨Nat.mul_left_cancel p,congrArg (Nat.mul u)⟩

/-- GW 11, 185–186. The comparison holds for a square formed from the original unit as its own
count. The proof uses the scaling identity and cancels the new unit. -/
theorem scalingTheSameUnitAndCount :
    ∀ (u k n : Nat), 0 < u → 0 < k → ((measured (u * k) n) = (measured u u) * (k * k) ↔ n = u * k) := by
  intro u k n p q
  rw [← (ratios u n k).2]
  exact ⟨Nat.mul_left_cancel (Nat.mul_pos p q),congrArg (Nat.mul (u*k))⟩

/-- GW 11, 187–188. The second premise states Hegel’s reason for limiting what the symbol can
express. It concerns the kind of difference expressed by a power. -/
theorem whatPowersExpressAboutQuantity :
    ∀ (D : Type) (expressesUnitAndCount determinationOfQuantity expressesConceptAsSuch
      containsProperNegativity : D → Prop), (∀ (d : D), (expressesUnitAndCount d) →
      (determinationOfQuantity d)) → (∀ (d : D), (determinationOfQuantity d) →
      ¬containsProperNegativity d) → (∀ (d : D), (expressesConceptAsSuch d) →
      (containsProperNegativity d)) → (∀ (d : D), (expressesUnitAndCount d) →
      (determinationOfQuantity d) ∧ ¬expressesConceptAsSuch d) := by
  intro D expressesUnitAndCount determinationOfQuantity expressesConceptAsSuch containsProperNegativity quantity lacks needs d e
  have q := quantity d e
  exact ⟨q,fun c => lacks d q (needs d c)⟩

/-- GW 11, 190, 192–193. Excess and deficiency refer to going beyond the measure, not to every
increase or decrease. The predicates presuppose the same thing and the same quality throughout. -/
theorem qualityBoundToItsMeasure :
    ∀ (X : Type) (hasQuality excess deficiency : X → Prop), (∀ (x : X), (excess x) → ¬hasQuality
      x) → (∀ (x : X), (deficiency x) → ¬hasQuality x) → (∀ (x : X), (hasQuality x) → ¬excess x ∧
      ¬deficiency x) ∧ (∀ (x y : X), (hasQuality x) → ((excess y) ∨ (deficiency y)) → x ≠ y ∧
      ¬hasQuality y) := by
  intro X q high low above below
  have lost (x : X) (h : high x ∨ low x) : ¬q x := h.elim (above x) (below x)
  exact ⟨fun x hx => ⟨fun h => above x h hx,fun h => below x h hx⟩,fun x y hx hy =>
    ⟨fun e => lost y hy (e ▸ hx),lost y hy⟩⟩

/-- GW 11, 193. The length and the place where it is taken stay fixed. Pairs with positive
denominators express fractional units. -/
theorem choosingAPartOfThePendulum :
    ∀ (length m n : Nat), 0 < length → 0 < m → 0 < n → (sameRatio ((length * m , m)) ((length , 1))) ∧
      (sameRatio ((length * n , n)) ((length , 1))) ∧ ((sameRatio ((length , m)) ((length , n))) ↔ m = n) ∧ ((below ((length , m))
      ((length , n))) ↔ n < m) := by
  intro length m n pos pm _
  refine ⟨?_,?_,(otherTermMatters _ _ _ pos pm).1,?_⟩
  · exact Nat.mul_one (length*m)
  · exact Nat.mul_one (length*n)
  · exact ⟨fun h => Nat.lt_of_mul_lt_mul_left h,fun h => Nat.mul_lt_mul_of_pos_left h pos⟩

/-- GW 11, 193. When a common positive unit is replaced by another, the ordering and equality of
the two readings are preserved. A positive quantity has the same reading in both units just when
they are equal. -/
theorem measuringStick (a b u v : Nat) (pu : 0<u) (pv : 0<v) :
    (below (a,u) (b,u) ↔ below (a,v) (b,v)) ∧
    (sameRatio (a,u) (b,u) ↔ sameRatio (a,v) (b,v)) ∧
    (0 < a → (sameRatio (a,u) (a,v) ↔ u=v)) := by
  refine ⟨⟨fun h => Nat.mul_lt_mul_of_pos_right (Nat.lt_of_mul_lt_mul_right h) pv,
    fun h => Nat.mul_lt_mul_of_pos_right (Nat.lt_of_mul_lt_mul_right h) pu⟩,
    ⟨fun h => congrArg (· * v) (Nat.mul_right_cancel pu h),
     fun h => congrArg (· * u) (Nat.mul_right_cancel pv h)⟩,
    fun pa => (otherTermMatters _ _ _ pa pu).1⟩

/-- GW 11, 194–195. A constant increment at each step is equivalent to the formula giving the
initial value plus the step count measured in that increment. -/
theorem equalSteps (f : Nat → Nat) (v : Nat) :
    (∀ n, f (n+1)=f n+v) ↔ ∀ n, f n = f 0 + measured v n := by
  constructor
  · intro law n
    induction n with
    | zero => simp [measured]
    | succ n ih => rw [law,ih,sameUnit,Nat.add_assoc]; simp [measured]
  · intro form n
    rw [form (n+1),form n,sameUnit,Nat.add_assoc]; simp [measured]

/-- GW 11, 194–195, 199. Successive squares differ by twice the index plus one, and consecutive
differences differ by two. There is no constant first difference and no constant multiplier of the
index yielding all the squares. -/
theorem specifiedSteps (n : Nat) :
    (n+1)^2=n^2+(2*n+1) ∧
    (n+2)^2+(n^2)=(n+1)^2+(n+1)^2+2 ∧
    (¬ ∃ v, ∀ i : Nat, (i+1)^2=i^2+v) ∧
    (¬ ∃ k, ∀ i : Nat, i^2=measured k i) := by
  have step (i : Nat) : (i+1)^2=i^2+(2*i+1) := by
    rw [Nat.pow_two,Nat.pow_two,Nat.add_mul,Nat.mul_add]; omega
  refine ⟨step _,?_,?_,?_⟩
  · rw [step (n+1),step n]; omega
  · rintro ⟨v,h⟩
    have h₀ := h 0
    have h₁ := h 1
    rw [step 0] at h₀
    rw [step 1] at h₁
    omega
  · rintro ⟨k,h⟩
    have one : 1=k*1 := h 1
    have two : 4=k*2 := h 2
    omega

/-- GW 11, 197. The calculation assumes unequal ratios at the two comparisons. It tests
constancy of the ratio across those comparisons. The thermal data enter as assumptions. -/
theorem capacitiesAtDifferentTemperatures :
    ∀ (heatA heatB : Nat → Nat) (s t : Nat), 0 < (heatB s) → 0 < (heatB t) → ¬(sameRatio (((heatA
      s) , (heatB s))) (((heatA t) , (heatB t)))) → ¬(∃ (p q : Nat), 0 < q ∧ (∀ (u : Nat), 0 <
      (heatB u) → (sameRatio (((heatA u) , (heatB u))) ((p , q))))) := by
  intro a b s t ps pt diff
  rintro ⟨p,q,pq,law⟩
  have hs : a s*q=p*b s := law s ps
  have ht : a t*q=p*b t := law t pt
  apply diff
  change a s*b t=a t*b s
  apply Nat.mul_right_cancel pq
  rw [Nat.mul_right_comm (a s),Nat.mul_right_comm (a t),hs,ht,Nat.mul_right_comm p]

/-- GW 11, 197. Equally spaced inputs are indexed by natural numbers. Unequal increments are
expressed by cross addition to avoid truncated subtraction. The claim about a curve is limited
here to failure of an arithmetic progression. -/
theorem curvatureUnderEqualIncrements :
    ∀ (body : Nat → Nat) (s t : Nat), (body (s + 1)) + (body t) ≠ (body (t + 1)) + (body s) → ¬(∃
      (v : Nat), ∀ (i : Nat), (body i) = (body 0) + (measured v i)) := by
  intro body s t unequal
  rintro ⟨v,law⟩
  have step := (equalSteps body v).mpr law
  exact unequal (by rw [step s,step t]; omega)

/-- GW 11, 197–198. Both sides now vary. The identity compares positive-denominator ratios on a
chosen numerical scale and makes no assumption that a physical temperature scale has a natural
zero. -/
theorem airItselfHasASpecificTemperature :
    ∀ (air body : Nat → Nat) (s t : Nat), 0 < (air s) → 0 < (air t) → 0 < (body s) → ((sameRatio
      (((body s) , (air s))) (((body t) , (air t)))) ↔ (sameRatio (((body t) , (body s))) (((air
      t) , (air s))))) := by
  intro air body s t _ _ _
  change body s*air t=body t*air s ↔ body t*air s=air t*body s
  rw [Nat.mul_comm (air t),eq_comm]

/-- GW 11, 199. Three integer values suffice to exhibit the difference of the two progressions.
The formula also rules out equally increasing roots for an arithmetic progression of their
squares. -/
theorem choosingTheRootOrTheSquare :
    ∀ (a b c d : Nat), 0 < d → b = a + d → c = b + d → a ^ 2 + c ^ 2 = b ^ 2 + b ^ 2 + 2 * (d ^ 2)
      ∧ a ^ 2 + c ^ 2 ≠ b ^ 2 + b ^ 2 := by
  intro a b c d pos hb hc
  have step (x : Nat) : (x+d)^2=x^2+(x*d+x*d)+d^2 := by
    rw [Nat.pow_two,Nat.pow_two,Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_add d,Nat.mul_comm d x]
    omega
  have diff : a^2+c^2=b^2+b^2+2*d^2 := by
    rw [hc,step b,hb,step a,Nat.add_mul,Nat.pow_two d]
    omega
  exact ⟨diff,by have h : 0<d^2 := Nat.pow_pos pos; omega⟩

/-- GW 11, 199–200. Time is the denominator. The calculation compares two ways of relating the
quantities. It does not derive Hegel's account of their qualitative significance. -/
theorem velocityAsDistancePerTime :
    ∀ (s t k d : Nat), 0 < t → 0 < k → ((sameRatio ((s , t)) ((d , t * k))) ↔ d = s * k) ∧ (0 < s
      → 1 < k → s * k < s * (k * k)) := by
  intro s t k d pt pk
  refine ⟨?_,fun ps big => Nat.mul_lt_mul_of_pos_left ?_ ps⟩
  · change s*(t*k)=d*t ↔ d=s*k
    rw [Nat.mul_comm t k,← Nat.mul_assoc]
    exact ⟨fun h => (Nat.mul_right_cancel pt h).symm,fun h => h ▸ rfl⟩
  · simpa using Nat.mul_lt_mul_of_pos_right big pk

/-- GW 11, 200–201. Under the fall law, scaling time by k scales distance by its square. A
relation equating distance cubed to b times period squared is preserved when the period is
multiplied by k cubed and the distance by k squared. For positive distance and period the
coefficient is positive and equals its reciprocal exactly when it is one. -/
theorem twoLaws (s : Nat → Nat) (a b d t k : Nat)
    (fall : ∀ n, s n=a*(n*n)) (orbit : d*d*d=b*(t*t)) :
    s (t*k)=s t*(k*k) ∧
    (d*(k*k))*(d*(k*k))*(d*(k*k))=b*((t*(k*k*k))*(t*(k*k*k))) ∧
    (0<t → 0<d → 0<b ∧ sameRatio (d*d*d,t*t) (b,1) ∧
      (sameRatio (d*d*d,t*t) (1,b) ↔ b=1)) := by
  refine ⟨PhilosophyLean.HegelEncyclopedia.fallScaling fall t k,
    PhilosophyLean.HegelEncyclopedia.orbitScaling d t b k orbit,?_⟩
  intro pt pd
  have pb : 0<b := by
    have nonzero := Nat.mul_pos (Nat.mul_pos pd pd) pd
    rw [orbit] at nonzero
    exact Nat.pos_of_ne_zero (fun h => by rw [h,Nat.zero_mul] at nonzero; omega)
  refine ⟨pb,?_⟩
  unfold sameRatio
  dsimp only
  rw [Nat.mul_one,orbit,Nat.one_mul,Nat.mul_right_comm b]
  refine ⟨rfl,⟨?_,?_⟩⟩
  · intro eq
    have unit : b*b=1 := Nat.mul_right_cancel (Nat.mul_pos pt pt)
      (eq.trans (Nat.one_mul _).symm)
    have := Nat.le_mul_of_pos_left b pb
    omega
  · rintro rfl; simp

def pairOfMeasures (u v n : Nat) := (measured u (n*n),measured v n)

/-- GW 11, 202–203. For quantities u times n squared and v times n with positive units and
positive count, the ratio of the first to the square of the second is u to v squared. The simple
ratio agrees for two positive counts only when the counts agree, and the first quantity does not
simply double from one to two. -/
theorem countAndUnits (u v : Nat) (pu : 0<u) (pv : 0<v) :
    (∀ n, 0<n → sameRatio ((pairOfMeasures u v n).1,(pairOfMeasures u v n).2^2) (u,v*v)) ∧
    (∀ m n, 0<m → 0<n →
      (sameRatio (pairOfMeasures u v m) (pairOfMeasures u v n) ↔ m=n)) ∧
    (pairOfMeasures u v 2).1 ≠ (pairOfMeasures u v 1).1 * 2 := by
  refine ⟨?_,?_,?_⟩
  · intro n _
    change u*(n*n)*(v*v)=u*((v*n)^2)
    rw [Nat.pow_two,show v*n*(v*n)=v*v*(n*n) from (ratios v 0 n).2,Nat.mul_assoc,
      Nat.mul_comm (n*n)]
  · intro m n pm pn
    constructor
    · intro eq
      change u*(m*m)*(v*n)=u*(n*n)*(v*m) at eq
      have factor (i j : Nat) : u*(i*i)*(v*j)=i*((u*v)*(i*j)) := by
        simp only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]
      rw [factor m n,factor n m,Nat.mul_comm n m] at eq
      exact Nat.mul_right_cancel (Nat.mul_pos (Nat.mul_pos pu pv) (Nat.mul_pos pm pn)) eq
    · rintro rfl; rfl
  · change u*4 ≠ u*1*2
    omega

/-- GW 11, 202–203. At a count of one each quantity amounts to one of its own units. For a count
greater than one a positive distance unit multiplied by the squared count gives more than
multiplying the same unit by the count alone. -/
theorem oneTimeUnit (u v : Nat) (pu : 0<u) :
    pairOfMeasures u v 1=(measured u 1,measured v 1) ∧
    ∀ n, 1<n → measured u n < (pairOfMeasures u v n).1 := by
  refine ⟨rfl,fun n big => ?_⟩
  have gt := Nat.mul_lt_mul_of_pos_right big (Nat.lt_trans Nat.zero_lt_one big)
  rw [Nat.one_mul] at gt
  exact Nat.mul_lt_mul_of_pos_left gt pu

/-- GW 11, 203–204. This calculation combines the square progression with the fixed pair of units.
It does not assign the same distance to successive time intervals. -/
theorem unitPersistsThroughTheSeries :
    ∀ (u v n : Nat), (Prod.fst ((pairOfMeasures u v (n + 1)))) = (Prod.fst ((pairOfMeasures u v
      n))) + (measured u (2 * n + 1)) ∧ (Prod.snd ((pairOfMeasures u v (n + 1)))) = (Prod.snd
      ((pairOfMeasures u v n))) + v := by
  intro u v n
  have h := (specifiedSteps n).1
  rw [Nat.pow_two,Nat.pow_two] at h
  change u*((n+1)*(n+1))=u*(n*n)+u*(2*n+1) ∧ v*(n+1)=v*n+v
  rw [h,Nat.mul_add,Nat.mul_add v,Nat.mul_one]
  exact ⟨rfl,rfl⟩

end PhilosophyLean.HegelLogic.InfiniteMath

namespace PhilosophyLean.HegelEncyclopedia.DeterminateBeing

/-- §§87–88, GW 20, 123, 125–126. For §88 this concerns the same determination in being and
nothing. The premise gives Hegel's requirement on a necessary exposition. It supplies no
converse from mere inclusion to a necessary step. -/
theorem puttingWhatTheConceptContains :
    ∀ (C D : Type) (contains makesExplicit : C → D → Prop) (necessaryStep : C → C → Prop), (∀ (c e
      : C) (d : D), (necessaryStep c e) → (makesExplicit e d) → (contains c d)) → (∀ (a b r : C),
      (necessaryStep a r) → (necessaryStep b r) → (∀ (d : D), (makesExplicit r d) → (contains a d)
      ∧ (contains b d))) ∧ (∀ (a r : C), (∃ (d : D), (makesExplicit r d) ∧ ¬contains a d) →
      ¬necessaryStep a r) := by
  intro C D contains makesExplicit necessaryStep analysis
  refine ⟨fun a b r left right d h => ⟨analysis a r d left h,analysis b r d right h⟩,?_⟩
  rintro a r ⟨d,h,new⟩ step
  exact new (analysis a r d step h)

/-- §88, GW 20, 126–127. The objection is quoted in the third remark on §88. Hegel explains the
report by a failure to recognize an example in a representation one already possesses. -/
theorem beingAndNothingInTheRepresentationOfBecoming :
    ∀ (P : Type) (possessed becoming containsBeing containsNothing undivided presentsUnity : P →
      Prop), (∃ (p : P), (possessed p) ∧ (becoming p)) → (∀ (p : P), (becoming p) → (containsBeing
      p) ∧ (containsNothing p) ∧ (undivided p)) → (∀ (p : P), (containsBeing p) → (containsNothing
      p) → (undivided p) → (presentsUnity p)) → (∃ (p : P), (possessed p) ∧ (presentsUnity p)) ∧
      ¬(∀ (p : P), (possessed p) → ¬presentsUnity p) := by
  intro P possessed becoming containsBeing containsNothing undivided presentsUnity familiar analysis unity
  obtain ⟨p,haveIt,b⟩ := familiar
  obtain ⟨being,nothing,together⟩ := analysis p b
  have u := unity p being nothing together
  exact ⟨⟨p,haveIt,u⟩,fun lacks => lacks p haveIt u⟩

/-- §88, GW 20, 127. The two predicates on being keep the qualifications already and not yet
apart. The relation to the further course is the extra feature that the word beginning
expresses. -/
theorem beginningAlreadyContainsBeing :
    ∀ (B X : Type) (begins alreadyContainsBeing fullyThere merelyNothingOf pointsBeyond : B → X →
      Prop), (∀ (b : B) (x : X), (begins b x) → ¬fullyThere b x ∧ (alreadyContainsBeing b x) ∧
      (pointsBeyond b x)) → (∀ (b : B) (x : X), (merelyNothingOf b x) → ¬alreadyContainsBeing b x)
      → (∀ (b : B) (x : X), (begins b x) → ¬((fullyThere b x) ∨ (merelyNothingOf b x)) ∧
      (alreadyContainsBeing b x) ∧ (pointsBeyond b x)) := by
  intro B X begins alreadyContainsBeing fullyThere merelyNothingOf pointsBeyond opening empty b x h
  obtain ⟨notYet,already,next⟩ := opening b x h
  exact ⟨fun either => either.elim notYet (fun none => empty b x none already),already,next⟩

/-- §88, GW 20, 127–128. The criterion concerns the expression of this speculative result in
§88, remark 4. Hegel notes that difference is implied even in the sentence of identity. What is
missing there is its explicit acknowledgment. -/
theorem theExpressionBecoming :
    ∀ (E : Type) (expressesUnity expressesDifference unrest adequate : E → Prop) (sameness
      becoming : E), (expressesUnity sameness) → ¬expressesDifference sameness → (expressesUnity
      becoming) → (unrest becoming) → (∀ (e : E), (unrest e) → (expressesDifference e)) → (∀ (e :
      E), (adequate e) ↔ (expressesUnity e) ∧ (expressesDifference e)) → ¬adequate sameness ∧
      (adequate becoming) ∧ ¬(∀ (e : E), (expressesUnity e) → (adequate e)) := by
  intro E expressesUnity expressesDifference unrest adequate sameness becoming same missing one motion distinction criterion
  have lacks := fun h => missing (((criterion sameness).mp h).2)
  exact ⟨lacks,(criterion becoming).mpr ⟨one,distinction becoming motion⟩,fun enough => lacks (enough sameness same)⟩

/-- §88, GW 20, 128. Remark 5 varies the placement of only. The formula distinguishes the
directions of these claims and tests their effect on the two transitions without reducing
becoming to a truth table. -/
theorem theTwoDirectionsExcludedByPersistence :
    ∀ (X : Type) (isSomething isNothing : X → Prop) (becomes : X → X → Prop), (∀ (x : X),
      (isNothing x) → ¬isSomething x) → ((∀ (x y : X), (becomes x y) → (isNothing x) → (isNothing
      y)) ∨ (∀ (x y : X), (becomes x y) → (isSomething y) → (isSomething x))) → (∀ (x y : X),
      (becomes x y) → (isSomething x) → (isSomething y)) → (∀ (x y : X), (becomes x y) →
      ¬(((isNothing x) ∧ (isSomething y)) ∨ ((isSomething x) ∧ (isNothing y)))) := by
  intro X isSomething isNothing becomes excludes origin persists x y h
  rintro (⟨nothing,something⟩ | ⟨something,nothing⟩)
  · rcases origin with nothingFromNothing | somethingOnlyFromSomething
    · exact excludes y (nothingFromNothing x y h nothing) something
    · exact excludes x nothing (somethingOnlyFromSomething x y h something)
  · exact excludes y nothing (persists x y h something)

/-- §§82, 88–89, GW 20, 120, 124, 128–129. Negating refers to the loss of their immediacy.
Containment refers to their status as moments. The argument applies §82 as §89 directs, leaving
the form of being taken by the result to the next step. -/
theorem whatBecomingLeavesInDeterminateBeing :
    ∀ (R D : Type) (result emptyNothing hasContent : R → Prop) (negates contains : R → D → Prop)
      (being nothing : D) (determinate : R), (∀ (r : R), (result r) → (∃ (d : D), (negates r d)))
      → (∀ (r : R) (d : D), (result r) → (negates r d) → (contains r d)) → (∀ (r : R) (d : D),
      (contains r d) → (hasContent r)) → (∀ (r : R), (emptyNothing r) → ¬hasContent r) → (result
      determinate) → (negates determinate being) → (negates determinate nothing) → (contains
      determinate being) ∧ (contains determinate nothing) ∧ ¬emptyNothing determinate := by
  intro R D result emptyNothing hasContent negates contains being nothing determinate specific retains content empty h b n
  have conclusion := LogicEntry.whatRemainsInDeterminateNegation R D result emptyNothing hasContent negates contains specific retains content empty determinate h
  exact ⟨retains determinate being h b,retains determinate nothing h n,conclusion.2.2⟩

/-- §§90–92, GW 20, 129–130. The predicates concern the negation as a form of determinate being
in §91. Being-for-another here is distinct from the moment of being-in-itself. -/
theorem othernessBelongsToTheQuality :
    ∀ (X D : Type) (quality negativeMoment otherness ownDetermination : X → D → Prop) (forAnother
      : X → Prop), (∀ (x : X) (q : D), (quality x q) → (∃ (d : D), (negativeMoment x d) ∧
      (ownDetermination x d))) → (∀ (x : X) (d : D), (negativeMoment x d) → (otherness x d)) → (∀
      (x : X) (d : D), (otherness x d) → (ownDetermination x d) → (forAnother x)) → (∀ (x : X) (q
      : D), (quality x q) → (forAnother x) ∧ (∃ (d : D), (negativeMoment x d) ∧ (otherness x d) ∧
      (ownDetermination x d))) := by
  intro X D quality negativeMoment otherness ownDetermination forAnother included determinate relation x q h
  obtain ⟨d,neg,own⟩ := included x q h
  have other := determinate x d neg
  exact ⟨relation x d other own,d,neg,other,own⟩

/-- §§92–93, GW 20, 130. The premise relating the limit to quality reads determinacy as negation
in §92. The transition from having otherness as a moment to being alterable is a substantive
step in Hegel's text. -/
theorem finitudeAndChangeBelongToSomething :
    ∀ (X D : Type) (something finite alterable : X → Prop) (quality ownLimit ownOtherness : X → D
      → Prop), (∀ (x : X), (something x) → (∃ (d : D), (quality x d))) → (∀ (x : X) (d : D),
      (quality x d) → (ownLimit x d)) → (∀ (x : X) (d : D), (ownLimit x d) → (finite x) ∧
      (ownOtherness x d)) → (∀ (x : X) (d : D), (ownOtherness x d) → (alterable x)) → (∀ (x : X),
      (something x) → (finite x) ∧ (alterable x) ∧ (∃ (d : D), (quality x d) ∧ (ownLimit x d) ∧
      (ownOtherness x d))) := by
  intro X D something finite alterable quality ownLimit ownOtherness has bound limited change x h
  obtain ⟨d,q⟩ := has x h
  have limit := bound x d q
  obtain ⟨f,o⟩ := limited x d limit
  exact ⟨f,change x d o,d,q,limit,o⟩

variable {X : Type}

/-- §§93–94，页130–131。只要求每次仍可从某物走向另一个某物。
由局部的存在条件构造任意给定长度的过程，尚不用选择一条无穷序列。 -/
def steps (r : X → X → Prop) : Nat → X → X → Prop
  | 0, x, z => x = z
  | n+1, x, z => ∃ y, r x y ∧ x ≠ y ∧ steps r n y z
theorem alwaysAnother (p : X → Prop) (r : X → X → Prop)
    (again : ∀ x, p x → ∃ y, r x y ∧ x ≠ y ∧ p y) (n : Nat) :
    ∀ x, p x → ∃ y, steps r n x y ∧ p y := by
  induction n with
  | zero => exact fun x h => ⟨x,rfl,h⟩
  | succ n ih =>
    intro x hx
    obtain ⟨y,hxy,d,hy⟩ := again x hx
    obtain ⟨z,go,hz⟩ := ih y hy
    exact ⟨z,⟨y,hxy,d,go⟩,hz⟩

/-- §§93–95, GW 20, 130–133. Hegel restricts the comparison to this single determination. The
self-relation he identifies concerns being an other in the transition. The formula does not
identify the two individuals. -/
theorem otherToOneAnotherInThePassage :
    ∀ (X : Type) (passesInto otherTo : X → X → Prop) (other : X → Prop), (∀ (x y : X), (passesInto
      x y) → (otherTo y x)) → (∀ (x y : X), (otherTo x y) → (otherTo y x)) → (∀ (x : X), (other x)
      ↔ (∃ (y : X), (otherTo x y))) → (∀ (x y : X), (passesInto x y) → (otherTo x y) ∧ (otherTo y
      x) ∧ (other x) ∧ (other y)) := by
  intro X passesInto otherTo other passage reciprocal account x y h
  have right := passage x y h
  have left := reciprocal y x right
  exact ⟨left,right,(account x).mpr ⟨y,left⟩,(account y).mpr ⟨x,right⟩⟩

/-- §95, GW 20, 131–133. Beside designates the relation of mutually exclusive and independently
subsisting particulars in the dualism criticized by Hegel. Infinite denotes what would actually
meet the demand of infinity. -/
theorem theInfiniteBesideTheFiniteIsLimited :
    ∀ (X : Type) (finite infinite : X → Prop) (beside bounds : X → X → Prop), (∀ (x y : X),
      (beside x y) → (bounds y x)) → (∀ (x y : X), (bounds y x) → (finite x)) → (∀ (x : X),
      (infinite x) → ¬finite x) → (∀ (x y : X), (beside x y) → (finite x) ∧ ¬infinite x) ∧ (∀ (x :
      X), (infinite x) → ¬(∃ (y : X), (finite y) ∧ (beside x y))) := by
  intro X finite infinite beside bounds particular limited unlimited
  have constrained := fun x y h => limited x y (particular x y h)
  refine ⟨fun x y h => ⟨constrained x y h,fun i => unlimited x i (constrained x y h)⟩,?_⟩
  rintro x i ⟨y,_,h⟩
  exact unlimited x i (constrained x y h)

/-- §95, GW 20, 131–133. The premise on affirmation takes Hegel's account of the negation of
negation as the ground for self-maintenance. The chemical example illustrates loss on both
sides. Its scope is limited accordingly. -/
theorem whatIsSublatedInTrueInfinity :
    ∀ (X : Type) (oneSided maintainsItself losesIndependence affirmative : X → Prop) (finite
      trueInfinite : X), (oneSided finite) → (affirmative trueInfinite) → (∀ (x : X), (oneSided x)
      → (losesIndependence x)) → (∀ (x : X), (affirmative x) → (maintainsItself x)) → (∀ (x : X),
      (maintainsItself x) → ¬losesIndependence x) → (losesIndependence finite) ∧ (maintainsItself
      trueInfinite) ∧ ¬oneSided trueInfinite ∧ ¬((losesIndependence finite) ∧ (losesIndependence
      trueInfinite)) := by
  intro X oneSided maintainsItself losesIndependence affirmative finite trueInfinite limited positive sublated self stable
  have remains := self trueInfinite positive
  have intact := stable trueInfinite remains
  exact ⟨sublated finite limited,remains,fun h => intact (sublated trueInfinite h),fun h => intact h.2⟩

end PhilosophyLean.HegelEncyclopedia.DeterminateBeing

namespace PhilosophyLean.HegelEncyclopedia.QualityAndQuantity

/-- §§96–97, GW 20, 133–134. The production of plurality is contained in the second premise.
Hegel distinguishes this positing from the subsequent mutual exclusion of ones already there. -/
theorem repulsionPositsManyOnes :
    ∀ (X : Type) (one selfDifferentiating : X → Prop) (repels excludes : X → X → Prop), (∀ (x :
      X), (one x) → (selfDifferentiating x)) → (∀ (x : X), (selfDifferentiating x) → (∃ (y : X),
      (one y) ∧ x ≠ y ∧ (repels x y))) → (∀ (x y : X), (one x) → (one y) → (repels x y) →
      (excludes x y) ∧ (excludes y x)) → (∀ (x : X), (one x) → (∃ (y : X), (one y) ∧ x ≠ y ∧
      (excludes x y) ∧ (excludes y x))) := by
  intro X one selfDifferentiating repels excludes negative posits together x h
  obtain ⟨y,hy,diff,r⟩ := posits x (negative x h)
  exact ⟨y,hy,diff,together x y h hy r⟩

/-- §§97–98, GW 20, 134–135. The move from equal determination to self-relation belongs to the
argument of §98. Attraction and repulsion here are logical determinations. The remark later
considers atomistic accounts in physics and politics. -/
theorem attractionWithinRepulsion :
    ∀ (X : Type) (one relatedToItself attraction : X → Prop) (repels relates : X → X → Prop), (∀
      (x y : X), (repels x y) → (relates x y)) → (∀ (x y : X), (one x) → (one y) → (relates x y) →
      (relatedToItself x)) → (∀ (x : X), (relatedToItself x) → (attraction x)) → (∀ (x : X), (one
      x) → (∃ (y : X), (one y) ∧ (repels x y)) → (relatedToItself x) ∧ (attraction x)) := by
  intro X one relatedToItself attraction repels relates negative same attracts x h other
  obtain ⟨y,hy,r⟩ := other
  have self := same x y h hy (negative x y r)
  exact ⟨self,attracts x self⟩

/-- §§98–99, GW 20, 134–136. The predicate is restricted to increase or decrease indifferent to
the quality. The house and the color red in §99 illustrate this possibility. Measure in §108
introduces its qualification. -/
theorem quantityLeavesTheQualityIntact :
    ∀ (X Q M : Type) (quality : X → Q) (magnitude : X → M) (quantitativeChange : X → X → Prop), (∀
      (x y : X), (quantitativeChange x y) → (quality x) = (quality y) ∧ (magnitude x) ≠ (magnitude
      y)) → (∀ (x y : X), (quantitativeChange x y) → (∃ (q : Q), (quality x) = q ∧ (quality y) = q
      ∧ (∃ (m n : M), (magnitude x) = m ∧ (magnitude y) = n ∧ m ≠ n))) ∧ (∀ (x y : X), (quality x)
      ≠ (quality y) → ¬quantitativeChange x y) := by
  intro X Q M quality magnitude quantitativeChange indifferent
  constructor
  · intro x y h
    obtain ⟨same,diff⟩ := indifferent x y h
    exact ⟨quality x,rfl,same.symm,magnitude x,magnitude y,rfl,rfl,diff⟩
  · exact fun x y diff h => diff (indifferent x y h).1

/-- §102. 以自然数表示共同单位，把同一单位重复相加。 -/
def count : List Nat → Nat
  | [] => 0
  | x :: xs => x + count xs
theorem equalBlocks (n u : Nat) : count (List.replicate n u) = n*u := by
  induction n with
  | zero => exact (Nat.zero_mul u).symm
  | succ n ih =>
    change u + count (List.replicate n u) = (n+1)*u
    rw [ih,Nat.succ_mul,Nat.add_comm]

/-- §100, GW 20, 136. The predicates express determinations found in one whole, not competing
modern definitions of continuous and discrete mathematical spaces. -/
theorem continuityAndDiscretenessOfTheSameWhole :
    ∀ (Q : Type) (continuous discrete plurality commonUnit : Q → Prop), (∀ (q : Q), (continuous q)
      → (plurality q)) → (∀ (q : Q), (plurality q) → (discrete q)) → (∀ (q : Q), (discrete q) →
      (commonUnit q)) → (∀ (q : Q), (commonUnit q) → (continuous q)) → (∀ (q : Q), (continuous q)
      ↔ (discrete q)) ∧ (∀ (q : Q), (continuous q) ∨ (discrete q) → (plurality q) ∧ (commonUnit
      q)) := by
  intro Q continuous discrete plurality commonUnit many separated unit continuity
  have both : ∀ q, continuous q ↔ discrete q :=
    fun q => ⟨fun c => separated q (many q c),fun d => continuity q (unit q d)⟩
  refine ⟨both,?_⟩
  intro q h
  have c := h.elim id (both q).mpr
  exact ⟨many q c,unit q ((both q).mp c)⟩

-- §102. 先分加数相同或不同，再分相同加数与项数是否相等。
theorem rowsOfNumbers (row : List Nat) (nonempty : row ≠ []) :
    (∃ x y, x ∈ row ∧ y ∈ row ∧ x ≠ y) ∨
    (∃ u, row = List.replicate row.length u ∧ row.length ≠ u) ∨
    row = List.replicate row.length row.length := by
  cases row with
  | nil => exact (nonempty rfl).elim
  | cons a xs =>
    by_cases various : ∃ x y, x ∈ a::xs ∧ y ∈ a::xs ∧ x ≠ y
    · exact Or.inl various
    have uniform : ∀ x, x ∈ a::xs → x = a := fun x hx =>
      Classical.byContradiction (fun h => various ⟨x,a,hx,List.mem_cons_self _ _,h⟩)
    have flat (ys : List Nat) (h : ∀ x, x ∈ ys → x = a) :
        ys = List.replicate ys.length a := by
      induction ys with
      | nil => rfl
      | cons b bs ih =>
        change b::bs = a::List.replicate bs.length a
        have head := h b (List.mem_cons_self _ _)
        have tail := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
        exact (congrArg (fun c => c::bs) head).trans (congrArg (List.cons a) tail)
    have e := flat (a::xs) uniform
    by_cases square : (a::xs).length = a
    · exact Or.inr (Or.inr (e.trans (congrArg (List.replicate (a::xs).length) square.symm)))
    · exact Or.inr (Or.inl ⟨a,e,square⟩)

/-- §102, GW 20, 137–138. The final calculation expresses further raising to a power as repeated
multiplication. The representation of counting uses finite lists of natural numbers. -/
theorem countingTheUnitAndTheNumberOfUnits :
    ∀ (n u k : Nat), (count ((List.replicate n 1))) = n ∧ (count ((List.replicate n u))) = (count
      ((List.replicate u n))) ∧ (count ((List.replicate n n))) = n ^ 2 ∧ (count ((List.replicate n
      (n ^ k)))) = n ^ (k + 1) := by
  intro n u k
  refine ⟨(equalBlocks n 1).trans (Nat.mul_one n),(equalBlocks n u).trans ((Nat.mul_comm n u).trans (equalBlocks u n).symm),(equalBlocks n n).trans (Nat.pow_two n).symm,?_⟩
  exact (equalBlocks n (n^k)).trans ((Nat.mul_comm _ _).trans (Nat.pow_succ n k).symm)

/-- §102, GW 20, 137–138. Hegel indicates corresponding inverse operations. The three uniqueness
statements make the cases precise for natural numbers and include the positivity needed to
cancel a multiplicative unit. -/
theorem resolvingByTheSameDeterminations :
    ∀ (a b u : Nat), (∀ (i j : Nat), a + i = b → a + j = b → i = j) ∧ (0 < u → (∀ (i j : Nat),
      (count ((List.replicate i u))) = b → (count ((List.replicate j u))) = b → i = j)) ∧ (∀ (i j
      : Nat), (count ((List.replicate i i))) = b → (count ((List.replicate j j))) = b → i = j) := by
  intro a b u
  refine ⟨fun i j hi hj => Nat.add_left_cancel (hi.trans hj.symm),?_,?_⟩
  · intro positive i j hi hj
    have same := (equalBlocks i u).symm.trans ((hi.trans hj.symm).trans (equalBlocks j u))
    exact Nat.mul_right_cancel positive same
  · intro i j hi hj
    have same := (equalBlocks i i).symm.trans ((hi.trans hj.symm).trans (equalBlocks j j))
    have larger : ∀ x y : Nat, x < y → x*x < y*y := by
      intro x y h
      exact Nat.mul_lt_mul_of_lt_of_le h (Nat.le_of_lt h) (Nat.lt_of_le_of_lt (Nat.zero_le _) h)
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact ((Nat.ne_of_lt (larger i j h)) same).elim
    · exact h
    · exact ((Nat.ne_of_lt (larger j i h)) same.symm).elim

end PhilosophyLean.HegelEncyclopedia.QualityAndQuantity

namespace PhilosophyLean.HegelEncyclopedia.QualityAndQuantity

/-- §§100, 103, GW 20, 136, 139. The premise takes the two aspects of the limit together as §103
and its remark do. The multiplicity of the limit is not a choice of units on a measuring scale. -/
theorem theWholeQuantumAndItsLimit :
    ∀ (Q B : Type) (limitOf : B → Q → Prop) (asMany asSimple : B → Prop) (extensive intensive : Q
      → Prop), (∀ (q : Q), (∃ (b : B), (limitOf b q) ∧ (asMany b) ∧ (asSimple b))) → (∀ (q : Q) (b
      : B), (limitOf b q) → (asMany b) → (extensive q)) → (∀ (q : Q) (b : B), (limitOf b q) →
      (asSimple b) → (intensive q)) → (∀ (q : Q), (extensive q) ∧ (intensive q)) ∧ ¬(∃ (q : Q),
      ((extensive q) ∧ ¬intensive q) ∨ ((intensive q) ∧ ¬extensive q)) := by
  intro Q B limitOf asMany asSimple extensive intensive aspects extension degree
  have both : ∀ q, extensive q ∧ intensive q := by
    intro q
    obtain ⟨b,l,m,s⟩ := aspects q
    exact ⟨extension q b l m,degree q b l s⟩
  refine ⟨both,?_⟩
  rintro ⟨q,⟨_,noDegree⟩ | ⟨_,noExtent⟩⟩
  · exact noDegree (both q).2
  · exact noExtent (both q).1

/-- §104, GW 20, 139–140. The second application exhibits the recurrence of the same
determination described in §104. The claim concerns dependence on another magnitude. Hegel
mentions both increase and decrease. -/
theorem degreeAndItsDeterminationInOtherMagnitudes :
    ∀ (Q : Type) (quantum simpleLimit : Q → Prop) (determinedIn : Q → Q → Prop), (∀ (q : Q),
      (quantum q) → (simpleLimit q) ∧ (∃ (r : Q), q ≠ r ∧ (quantum r) ∧ (determinedIn q r))) → (∀
      (q : Q), (quantum q) → (∃ (r s : Q), (simpleLimit q) ∧ (determinedIn q r) ∧ q ≠ r ∧
      (simpleLimit r) ∧ (determinedIn r s) ∧ r ≠ s ∧ (quantum s))) ∧ ¬(∃ (q : Q), (quantum q) ∧ (∀
      (r : Q), (determinedIn q r) → q = r)) := by
  intro Q quantum simpleLimit determinedIn outside
  constructor
  · intro q h
    obtain ⟨l,r,d,hr,a⟩ := outside q h
    obtain ⟨m,s,e,hs,b⟩ := outside r hr
    exact ⟨r,s,l,a,d,m,b,e,hs⟩
  · rintro ⟨q,h,alone⟩
    obtain ⟨_,r,d,_,a⟩ := outside q h
    exact d (alone r a)

variable {Q : Type}

/-- §105. 以正分母的自然数对计算比。共同比例放大不改变取值，
便足以借通分证明等比取值相同。 -/
theorem readByRatio (read : Nat → Nat → Q) :
    (∀ a b k, 0 < b → 0 < k → read (a*k) (b*k) = read a b) ↔
    (∀ a b c d, 0 < b → 0 < d → a*d = c*b → read a b = read c d) := by
  constructor
  · intro scale a b c d hb hd same
    calc
      read a b = read (a*d) (b*d) := (scale a b d hb hd).symm
      _ = read (c*b) (d*b) := by rw [same,Nat.mul_comm b d]
      _ = read c d := scale c d b hd hb
  · intro ratio a b k hb hk
    exact ratio _ _ _ _ (Nat.mul_pos hb hk) hb (by rw [Nat.mul_assoc,Nat.mul_comm k b])

/-- §§107–108, GW 20, 141. The existential premise takes up the capacity for increase or
decrease in §108. The measure in its function as a rule is distinct from any one magnitude at
which it holds. -/
theorem increaseWithinAMeasure :
    ∀ (X Q M : Type) (quality : X → Q) (magnitude : X → M) (merelyQuantitative sameMeasure : X → X
      → Prop), (∀ (x y : X), (merelyQuantitative x y) → (quality x) = (quality y) ∧ (magnitude x)
      ≠ (magnitude y)) → (∀ (x y : X), (merelyQuantitative x y) → (sameMeasure x y)) → (∃ (x y :
      X), (merelyQuantitative x y)) → (∃ (x y : X), (sameMeasure x y) ∧ (quality x) = (quality y)
      ∧ (magnitude x) ≠ (magnitude y)) := by
  intro X Q M quality magnitude merelyQuantitative sameMeasure indifferent survives varies
  obtain ⟨x,y,h⟩ := varies
  obtain ⟨same,diff⟩ := indifferent x y h
  have unchanged := survives x y h
  exact ⟨x,y,unchanged,same,diff⟩

/-- §109, GW 20, 141. The decisive premise in §109 attributes quality to the other quantitative
relation itself. The relative phrase of the first is retained in the two-place predicate. -/
theorem theMeasurelessIsAgainAMeasure :
    ∀ (R : Type) (measure quantitativeRatio qualitative : R → Prop) (measurelessFor : R → R →
      Prop), (∀ (a b : R), (measure a) → (measurelessFor b a) → (quantitativeRatio b) ∧
      (qualitative b)) → (∀ (r : R), (quantitativeRatio r) → (qualitative r) → (measure r)) → (∀
      (a b : R), (measure a) → (measurelessFor b a) → (measure b)) ∧ (∀ (a : R), (measure a) → ¬(∃
      (b : R), (measurelessFor b a) ∧ ¬measure b)) := by
  intro R measure quantitativeRatio qualitative measurelessFor other definition
  have again : ∀ a b, measure a → measurelessFor b a → measure b := by
    intro a b h beyond
    obtain ⟨ratio,quality⟩ := other a b h beyond
    exact definition b ratio quality
  refine ⟨again,?_⟩
  rintro a h ⟨b,beyond,none⟩
  exact none (again a b h beyond)

/-- §§109–110, GW 20, 141–142. Section 110 takes this preservation in the negation to be the
sublation of the immediacy of the unity. What persists is the unity, not a particular magnitude
or quality. -/
theorem theImmediacySublatedInMeasure :
    ∀ (R : Type) (measure quantitativeRatio qualitative unity : R → Prop) (measurelessFor negates
      : R → R → Prop), (∀ (a b : R), (measure a) → (measurelessFor b a) → (quantitativeRatio b) ∧
      (qualitative b)) → (∀ (r : R), (quantitativeRatio r) → (qualitative r) → (measure r)) → (∀
      (r : R), (measure r) → (unity r)) → (∀ (a b : R), (measurelessFor b a) → (negates b a)) → (∀
      (a b : R), (measure a) → (measurelessFor b a) → (negates b a) ∧ (unity a) ∧ (unity b)) := by
  intro R measure quantitativeRatio qualitative unity measurelessFor negates other definition together negative a b h beyond
  have later := (theMeasurelessIsAgainAMeasure R measure quantitativeRatio qualitative measurelessFor other definition).1 a b h beyond
  exact ⟨negative a b beyond,together a h,together b later⟩

/-- §§110–111, GW 20, 141–142. The transitions from the restoration of measure to self-mediation
and from self-mediation to essence are interpretive premises drawn from the end of the doctrine
of being. The subject here is the unity of quality and quantity. -/
theorem immediacyMediatedWithItself :
    ∀ (U : Type) (immediateUnity restoredInNegation immediacySublated selfMediated essence : U →
      Prop), (∀ (u : U), (immediateUnity u) → (restoredInNegation u) → (immediacySublated u)) → (∀
      (u : U), (restoredInNegation u) → (immediacySublated u) → (selfMediated u)) → (∀ (u : U),
      (selfMediated u) → (essence u)) → (∀ (u : U), (immediateUnity u) → (restoredInNegation u) →
      (immediacySublated u) ∧ (selfMediated u) ∧ (essence u)) := by
  intro U immediateUnity restoredInNegation immediacySublated selfMediated essence loses mediates definition u first again
  have gone := loses u first again
  have self := mediates u again gone
  exact ⟨gone,self,definition u self⟩

end PhilosophyLean.HegelEncyclopedia.QualityAndQuantity

namespace PhilosophyLean.HegelLogic.RealMeasure

open PhilosophyLean.HegelLogic
open PhilosophyLean.HegelLogic.Quantum
open PhilosophyLean.HegelLogic.InfiniteMath

/-! ## 实在尺度、节点线和从尺度到本质的过渡 -/

variable {A B : Type}

/-- GW 11, 206–207, 214–215. If two positive volumes have unequal weights per unit volume, adding
both the weights and the volumes gives a ratio strictly between the original ratios. With the
total weight fixed, another positive total volume gives the same result exactly when it is the sum
of the original volumes. -/
theorem combinedWeight (a b u v : Nat) (lt : a < b) (pu : 0 < u) (pv : 0 < v) :
    let w := a*u+b*v
    sameRatio (a*u,u) (a,1) ∧ sameRatio (b*v,v) (b,1) ∧
    below (a,1) (w,u+v) ∧ below (w,u+v) (b,1) ∧
    ∀ d, 0<d → (sameRatio (w,d) (w,u+v) ↔ d=u+v) := by
  have pos : 0 < a*u+b*v := Nat.add_pos_right _
    (Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) lt) pv)
  dsimp only
  unfold sameRatio below
  dsimp only
  rw [Nat.mul_one,Nat.mul_one,Nat.mul_one,Nat.mul_add a,Nat.mul_add b]
  refine ⟨rfl,rfl,Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right lt pv) _,
    Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right lt pu) _,fun d _ => ?_⟩
  exact ⟨fun e => (Nat.mul_left_cancel pos e).symm,fun e => by rw [e]⟩

/-- GW 11, 214–215. The combined weight is held fixed. The text reports a difference in volume.
Its two possible directions are worked out here. -/
theorem densityOfTheMixture :
    ∀ (w u v d : Nat), 0 < w → 0 < u → 0 < v → 0 < d → (d < u + v ↔ (below ((w , u + v)) ((w ,
      d)))) ∧ (u + v < d ↔ (below ((w , d)) ((w , u + v)))) ∧ (d ≠ u + v → ¬(sameRatio ((w , d))
      ((w , u + v)))) := by
  intro w u v d pw _ _ _
  exact ⟨⟨fun h => Nat.mul_lt_mul_of_pos_left h pw,fun h => Nat.lt_of_mul_lt_mul_left h⟩,
    ⟨fun h => Nat.mul_lt_mul_of_pos_left h pw,fun h => Nat.lt_of_mul_lt_mul_left h⟩,
    fun h e => h (Nat.mul_left_cancel pw e).symm⟩

/-- GW 11, 207–208, 212–213. The possibility of several neutralizations and the different entries
are taken from Hegel's account. Uniqueness refers only to the amount for a given partner with the
same acid unit. -/
theorem oneSubstanceAndItsSeries :
    ∀ (B : Type) (neutral : B → Nat → Prop) (amount : B → Nat), (∀ (b : B), (neutral b ((amount
      b)))) → (∀ (b : B) (m n : Nat), (neutral b m) → (neutral b n) → m = n) → (∃ (b c : B),
      (amount b) ≠ (amount c)) → (∃ (b c : B), b ≠ c ∧ (neutral b ((amount b))) ∧ (neutral c
      ((amount c)))) ∧ ¬(∃ (n : Nat), ∀ (b : B), (neutral b n)) := by
  intro B neutral amount ready unique diff
  obtain ⟨b,c,ne⟩ := diff
  refine ⟨⟨b,c,fun h => ne (congrArg amount h),ready b,ready c⟩,?_⟩
  rintro ⟨n,all⟩
  exact ne ((unique b _ n (ready b) (all b)).trans (unique c n _ (all c) (ready c)))

def commonSeries (t : A → B → Nat) :=
  ∀ i k j l, sameRatio (t i j,t i l) (t k j,t k l)

/-- 第213页行13–25。原文有「如果发生分离」的限制。这里先设
能作完全交叉交换，酸、碱各自全数进入指定的一份新产物。u、v 为两份
碱量，原来两份酸量由表算出。第一份新产物恰好中和时，另一份也中和。
没有把比较数相等写进这个条件。 -/
def exchangeAt (t : A → B → Nat) (i k : A) (j l : B) :=
  ∀ u v : Nat, 0<u → 0<v → t i j*u=t i l*v → t k l*v=t k j*u

/-- GW 11, 213. For a positive table of required amounts, universal conditional balance after
complete exchange of the two partners is equivalent to a common ratio between any two columns
across rows. -/
theorem exchangeTest (t : A → B → Nat) (pos : ∀ i j, 0<t i j) :
    (∀ i k j l, exchangeAt t i k j l) ↔ commonSeries t := by
  constructor
  · intro law i k j l
    have h := law i k j l (t i l) (t i j) (pos i l) (pos i j) (Nat.mul_comm _ _)
    exact (Nat.mul_comm (t i j) (t k l)).trans h
  · intro ratios i k j l u v _ _ first
    have e : t i j*t k l=t k j*t i l := ratios i k j l
    apply Nat.mul_left_cancel (pos i l)
    calc
      t i l*(t k l*v) = t k l*(t i l*v) := Nat.mul_left_comm _ _ _
      _ = t k l*(t i j*u) := by rw [first]
      _ = t k j*t i l*u := by rw [← Nat.mul_assoc,Nat.mul_comm (t k l),e]
      _ = t i l*(t k j*u) := by rw [Nat.mul_comm (t k j),Nat.mul_assoc]

/-- GW 11, 213. The premise concerns only instances of separation. The two balance equations add a
definite allocation of both products. Extension to all pairs requires suitable instances or
further comparisons. -/
theorem separationAndBothProducts :
    ∀ (A B : Type) (t : A → B → Nat) (separates : A → A → B → B → Nat → Nat → Prop), (∀ (i k : A)
      (j l : B) (u v : Nat), (separates i k j l u v) → (t i j) * u = (t i l) * v ∧ (t k l) * v =
      (t k j) * u) → (∀ (i k : A) (j l : B), (∃ (u v : Nat), 0 < u ∧ 0 < v ∧ (separates i k j l u
      v)) → (sameRatio (((t i j) , (t i l))) (((t k j) , (t k l))))) := by
  intro A B t separates law i k j l found
  obtain ⟨u,v,pu,_,h⟩ := found
  obtain ⟨first,second⟩ := law i k j l u v h
  change t i j*t k l=t k j*t i l
  apply Nat.mul_right_cancel pu
  rw [Nat.mul_right_comm (t i j),Nat.mul_right_comm (t k j),first,← second]
  simp only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]

/-- GW 11, 208–209, 213. For a positive table with a chosen row and column, balance on all
exchanges involving these references is equivalent to a common ratio between any two columns
across rows, and to the corresponding reference cross products. The common-ratio property passes
to the transposed table. -/
theorem referenceSeries (t : A → B → Nat) (pos : ∀ i j, 0<t i j) (a : A) (b : B) :
    ((∀ i j, exchangeAt t i a j b) ↔ commonSeries t) ∧
    (commonSeries t → commonSeries (fun j i => t i j)) ∧
    (commonSeries t ↔ ∀ i j, t i j*t a b=t a j*t i b) := by
  have restore (h : ∀ i j, t i j*t a b=t a j*t i b) : commonSeries t := by
    intro i k j l
    change t i j*t k l = t k j*t i l
    apply Nat.mul_right_cancel (Nat.mul_pos (pos a b) (pos a b))
    have rearrange (x y d : Nat) : x*y*(d*d)=x*d*(y*d) := by
      simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    rw [rearrange,rearrange,h,h,h,h]
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  refine ⟨⟨?_,fun law i j => (exchangeTest t pos).mpr law i a j b⟩,
    ?_,⟨fun c i j => c i a j b,restore⟩⟩
  · intro localTest
    apply restore
    intro i j
    exact (Nat.mul_comm _ _).trans
      (localTest i j _ _ (pos i b) (pos i j) (Nat.mul_comm _ _))
  · intro c j l i k
    exact Eq.trans (c i k j l) (Nat.mul_comm _ _)

/-- GW 11, 208–209. With common column ratios in a positive table, equality or strict inequality
between two rows at one column is equivalent to that comparison at every column. The ratio of the
two rows is constant across columns. -/
theorem compareRows {t : A → B → Nat} (pos : ∀ i j, 0<t i j)
    (law : commonSeries t) (i k : A) (b : B) :
    (t i b=t k b ↔ ∀ j, t i j=t k j) ∧
    (t i b<t k b ↔ ∀ j, t i j<t k j) ∧
    (∀ j l, sameRatio (t i j,t k j) (t i l,t k l)) := by
  have h (j : B) : t i j*t k b=t k j*t i b := law i k j b
  refine ⟨⟨?_,fun all => all b⟩,⟨?_,fun all => all b⟩,
    fun j l => (referenceSeries t pos i b).2.1 law j l i k⟩
  · intro eq j
    apply Nat.mul_right_cancel (pos k b)
    rw [h,eq]
  · intro lt j
    apply Nat.lt_of_mul_lt_mul_right (a:=t k b)
    rw [h]
    exact Nat.mul_lt_mul_of_pos_left lt (pos k j)

/-- GW 11, 210–211, 213. This is a consequence of the view Hegel reports before presenting
Berthollet's qualification. Sufficiency is relative to the given base. No minimum-total rule is
used. -/
theorem strongerAcidAndSufficientAmount :
    ∀ (A : Type) (closer : A → A → Prop) (available needed : A → Nat) (acts excluded : A → Prop),
      (∀ (a b : A), (closer a b) → (needed a) ≤ (available a) → (acts a) ∧ (excluded b)) → (∀ (b :
      A), (excluded b) → ¬acts b) → (∀ (a b : A), (closer a b) → ((needed a) ≤ (available a) →
      (acts a) ∧ ¬acts b) ∧ ((acts b) → (available a) < (needed a))) := by
  intro A closer available needed acts excluded choice out a b more
  have enough (h : needed a ≤ available a) : acts a ∧ ¬acts b :=
    ⟨(choice a b more h).1,out b (choice a b more h).2⟩
  exact ⟨enough,fun active => Nat.lt_of_not_ge (fun h => (enough h).2 active)⟩

/-- GW 11, 213–214. Taking a product is a reading of the compound ratio in Hegel's report of
Berthollet, subject to the absence of the obstacles discussed next. -/
theorem massAndSaturatingPower :
    ∀ (a b x y : Nat), 0 < a → 0 < b → 0 < x → 0 < y → (proper ((a * x , b * y))) ∧ (a * x = b * y
      ↔ (sameRatio ((a , b)) ((y , x)))) ∧ (b * y < a * x ↔ (below ((y , x)) ((a , b)))) ∧ (b < a
      → a * x = b * y → x < y) := by
  intro a b x y pa pb px py
  refine ⟨⟨Nat.mul_pos pa px,Nat.mul_pos pb py⟩,?_,?_,?_⟩
  · change a*x=b*y ↔ a*x=y*b
    rw [Nat.mul_comm b y]
  · change b*y<a*x ↔ y*b<a*x
    rw [Nat.mul_comm b y]
  · intro stronger eq
    have h := Nat.mul_lt_mul_of_pos_right stronger px
    rw [eq] at h
    exact Nat.lt_of_mul_lt_mul_left h

/-- GW 11, 214. The domain keeps the agents and their available quantities fixed. Absence of
obstruction presupposes removal of all relevant obstacles. The example supplies no universal law
about the effect of heating. -/
theorem removalOfTheObstacle :
    ∀ (C : Type) (obstructs weakerActs : C → Prop) (before after : C), (∀ (c : C), (obstructs c) →
      ¬weakerActs c) → (∀ (c : C), ¬obstructs c → (weakerActs c)) → (obstructs before) →
      ¬obstructs after → ¬weakerActs before ∧ (weakerActs after) ∧ before ≠ after ∧ ¬(∀ (c : C),
      ¬weakerActs c) := by
  intro C obstruction acts before after blocks restores was now
  have off := blocks before was
  have onNow := restores after now
  exact ⟨off,onNow,fun h => off (h.symm ▸ onNow),fun h => h after onNow⟩

/-- GW 11, 216–217. A first departure only concerns the initial range. Later samples may exhibit
other transitions. No monotonicity of the quality is imposed. -/
theorem firstDepartureFromARange :
    ∀ (q : Nat → Prop) (_inst : (DecidablePred q)) (n : Nat), (q 0) → ¬q n → (∃ (k : Nat), k < n ∧
      (∀ (i : Nat), i ≤ k → (q i)) ∧ (Knot q k) ∧ (∀ (j : Nat), (Knot q j) → k ≤ j)) := by
  intro q inst n first last
  have cut (m : Nat) : (∀ i, i ≤ m → q i) ∨
      ∃ k, k < m ∧ (∀ i, i ≤ k → q i) ∧ Knot q k := by
    induction m with
    | zero => left; intro i le; exact (show 0=i by omega) ▸ first
    | succ m ih =>
      rcases ih with all | ⟨k,lt,rest⟩
      · cases inst (m+1) with
        | isTrue h =>
          left
          intro i le
          rcases Nat.eq_or_lt_of_le le with eq | less
          · exact eq.symm ▸ h
          · exact all i (by omega)
        | isFalse h => exact Or.inr ⟨m,Nat.lt_succ_self _,all,all _ (Nat.le_refl _),h⟩
      · exact Or.inr ⟨k,by omega,rest⟩
  obtain ⟨k,lt,all,node⟩ := (cut n).resolve_left (fun h => last (h n (Nat.le_refl _)))
  exact ⟨k,lt,all,node,fun _ other => Nat.le_of_not_lt (fun e => other.2 (all _ e))⟩

/-- GW 11, 217. Two positive fractions can lie on opposite sides of one and closer than any
prescribed positive fraction. Every positive fraction below one admits another strictly between it
and one. -/
theorem closeToBoundary :
    (∀ e, proper e → ∃ n : Nat, 0<n ∧
      below (n,n+1) (1,1) ∧ below (1,1) (n+2,n+1) ∧ below (2,n+1) e) ∧
    (∀ x, proper x → below x (1,1) →
      ∃ z, proper z ∧ below x z ∧ below z (1,1)) := by
  constructor
  · intro e he
    refine ⟨2*e.2,Nat.mul_pos (by decide) he.2,?_,?_,?_⟩
    · simp [below]
    · simp [below]
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ he.1)
  · rintro ⟨a,b⟩ _ h
    have h' : a<b := by simpa [below] using h
    refine ⟨(a+1,b+1),⟨Nat.succ_pos _,Nat.succ_pos _⟩,?_,?_⟩
    · change a*(b+1)<(a+1)*b
      rw [Nat.mul_succ,Nat.succ_mul]; omega
    · simpa [below] using Nat.succ_lt_succ h'

/-- GW 11, 217–218. Consecutive squares differ by twice the earlier root plus one, and no
intervening integer is a square. There also exists a multiple of two that is not a square. -/
theorem squareGaps (n : Nat) :
    (n+1)^2=n^2+2*n+1 ∧
    (∀ i, n^2<i → i<(n+1)^2 → ¬∃ r : Nat, i=r^2) ∧
    (∃ i : Nat, (∃ k, i=2*k) ∧ ¬∃ r : Nat, i=r^2) := by
  have gap (m : Nat) : ∀ i, m^2<i → i<(m+1)^2 → ¬∃ r : Nat, i=r^2 := by
    rintro i low high ⟨r,rfl⟩
    rcases Nat.lt_or_ge m r with big | small
    · exact (Nat.not_le_of_lt high) (Nat.pow_le_pow_left big 2)
    · exact (Nat.not_le_of_lt low) (Nat.pow_le_pow_left small 2)
  exact ⟨by rw [(specifiedSteps n).1,Nat.add_assoc],gap n,
    ⟨2,⟨1,rfl⟩,gap 1 2 (by decide) (by decide)⟩⟩

/-- GW 11, 218. A product is tied to its own assigned proportion as in the historical example.
Integers index the ordered proportions. The exclusion covers the chosen family only. -/
theorem productsAtDefiniteProportions :
    ∀ (P : Type) (forms : P → Nat → Prop) (ratio : P → Nat) (a b : P), (∀ (p : P) (n : Nat),
      (forms p n) → n = (ratio p)) → (forms a ((ratio a))) → (forms b ((ratio b))) → (ratio a) <
      (ratio b) → (∀ (p : P), (ratio p) ≤ (ratio a) ∨ (ratio b) ≤ (ratio p)) → a ≠ b ∧ (forms a
      ((ratio a))) ∧ ¬(forms b ((ratio a))) ∧ (forms b ((ratio b))) ∧ ¬(forms a ((ratio b))) ∧ (∀
      (n : Nat), (ratio a) < n → n < (ratio b) → ¬(∃ (p : P), (forms p n))) := by
  intro P forms ratio a b atOnly formedA formedB lt consecutive
  refine ⟨fun h => (Nat.ne_of_lt lt) (congrArg ratio h),
    formedA,fun h => Nat.ne_of_lt lt (atOnly _ _ h),
    formedB,fun h => Nat.ne_of_lt lt (atOnly _ _ h).symm,?_⟩
  rintro n lo hi ⟨p,h⟩
  have eq := atOnly _ _ h
  have bound := consecutive p
  omega

/-- GW 11, 219. The shock maps one state to the next. The premises describe the reported case. No
rule is assumed for other temperatures or for all specimens of water. -/
theorem waterAtTheIcePoint :
    ∀ (S : Type) (atIcePoint still liquid hard : S → Prop) (jar : S → S), (∀ (s : S), (atIcePoint
      s) → (still s) → (liquid s)) → (∀ (s : S), (atIcePoint s) → (still s) → (liquid s) → (hard
      ((jar s)))) → (∀ (s : S), (hard s) → ¬liquid s) → (∀ (s : S), (atIcePoint s) → (still s) →
      (liquid s) ∧ ¬hard s ∧ (hard ((jar s))) ∧ ¬(liquid ((jar s))) ∧ s ≠ (jar s)) := by
  intro S ice still liquid hard jar rests turns incompatible s atIce atRest
  have fluid := rests s atIce atRest
  have frozen := turns s atIce atRest fluid
  have lost := incompatible _ frozen
  exact ⟨fluid,fun h => incompatible s h fluid,frozen,lost,fun h => lost (h ▸ fluid)⟩

/-- GW 11, 219. The premise gives the small thing actual determinate existence. Hegel
distinguishes this from being contained in something else in itself. -/
theorem smallAlreadyExistingAndComingToBe :
    ∀ (S : Type) (existsThere perceptible tooSmall : S → Prop) (before after : S), (∀ (s : S),
      (tooSmall s) → (existsThere s) ∧ ¬perceptible s) → (∀ (s : S), (perceptible s) →
      (existsThere s)) → (tooSmall before) → (perceptible after) → (¬perceptible before ∧
      (perceptible after)) ∧ ((existsThere before) ∧ (existsThere after)) ∧ ¬(¬existsThere before
      ∧ (existsThere after)) := by
  intro S existsThere perceptible small before after unseen visible was now
  obtain ⟨there,notYet⟩ := unseen before was
  exact ⟨⟨notYet,now⟩,⟨there,visible after now⟩,fun h => h.1 there⟩

/-- GW 11, 217, 220. Indices order the stages of the progression. The proof addresses the bad
infinity discussed first, before Hegel treats the negation of the progression itself. -/
theorem renewedMeasureAfterTheMeasureless :
    ∀ (specific : Nat → Prop), (specific 0) → (∀ (i : Nat), (specific i) → (∃ (j : Nat), i < j ∧
      ¬specific j)) → (∀ (j : Nat), ¬specific j → (∃ (k : Nat), j < k ∧ (specific k))) → (∀ (n :
      Nat), ∃ (i j k : Nat), n ≤ i ∧ (specific i) ∧ i < j ∧ ¬specific j ∧ j < k ∧ (specific k)) := by
  intro specific start lose returnTo n
  have later (m : Nat) : ∃ i, m ≤ i ∧ specific i := by
    induction m with
    | zero => exact ⟨0,Nat.le_refl _,start⟩
    | succ m ih =>
      obtain ⟨i,le,hi⟩ := ih
      obtain ⟨j,lt,hj⟩ := lose i hi
      obtain ⟨k,gt,hk⟩ := returnTo j hj
      exact ⟨k,by omega,hk⟩
  obtain ⟨i,le,hi⟩ := later n
  obtain ⟨j,lt,hj⟩ := lose i hi
  obtain ⟨k,gt,hk⟩ := returnTo j hj
  exact ⟨i,j,k,le,hi,lt,hj,gt,hk⟩

/-- GW 11, 220–222. The incompatibility concerns the specific and the merely quantitative in these
transitions. The absolute unity Hegel goes on to discuss is not assigned to either term. -/
theorem neitherSideSubsistsByItself :
    ∀ (D : Type) (specific merelyQuantitative absolute : D → Prop) (passes : D → D → Prop), (∀ (x
      : D), (specific x) → ¬merelyQuantitative x) → (∀ (x : D), (specific x) → (∃ (y : D), (passes
      x y) ∧ (merelyQuantitative y))) → (∀ (x : D), (merelyQuantitative x) → (∃ (y : D), (passes x
      y) ∧ (specific y))) → (∀ (x y : D), (absolute x) → (passes x y) → x = y) → (∀ (x : D),
      ((specific x) ∨ (merelyQuantitative x)) → ¬absolute x) := by
  intro D specific mere absolute passes distinct out back final x hx abs
  rcases hx with hs | hm
  · obtain ⟨y,step,other⟩ := out x hs
    exact distinct y (final x y abs step ▸ hs) other
  · obtain ⟨y,step,other⟩ := back x hm
    exact distinct y other (final x y abs step ▸ hm)

/-- GW 11, 222–223. The identity through transition that Hegel argues for is used as a premise.
The two sorts distinguish states from what remains the same in them. -/
theorem whatChangesIsAState :
    ∀ (S X : Type) (bearer : S → X) (transition : S → S → Prop) (quality : S → Prop), (∀ (a b :
      S), (transition a b) → (bearer a) = (bearer b)) → (∀ (a b : S), (transition a b) → (quality
      a) → ¬quality b → a ≠ b ∧ (∃ (x : X), (bearer a) = x ∧ (bearer b) = x) ∧ ¬(∀ (s : S),
      (bearer s) = (bearer a) → (quality s))) := by
  intro S X bearer passes quality same a b step yes no
  have h := same a b step
  exact ⟨fun e => no (e ▸ yes),⟨bearer b,h,rfl⟩,fun all => no (all b h.symm)⟩

/-- GW 11, 224–225. The argument concerns indifference as first stated on page 224. Taking the
difference back into the unity changes that determination. -/
theorem indifferenceStillHasTheDifferenceOverAgainstIt :
    ∀ (U : Type) (indifferent differenceOutside containsNegativity absolute : U → Prop), (∀ (x :
      U), (indifferent x) → (differenceOutside x)) → (∀ (x : U), (differenceOutside x) →
      ¬containsNegativity x) → (∀ (x : U), (absolute x) → (containsNegativity x)) → (∀ (x : U),
      (indifferent x) → (differenceOutside x) ∧ ¬absolute x) := by
  intro U indifferent outside negative absolute faces lacks needs x hx
  exact ⟨faces x hx,fun h => lacks x (faces x hx) (needs x h)⟩

/-- GW 11, 226–228. The crucial premise applies reciprocal dependence to every part of either
magnitude, including any excess. Dependence of the two factors taken as wholes would be weaker. -/
theorem noExcessOutsideTheRelation :
    ∀ (a b : Nat) (outsideA outsideB : Prop), (b < a → outsideA) → (a < b → outsideB) → ¬outsideA
      → ¬outsideB → a = b ∧ (∀ (c d : Nat), c = d → a + b = c + d → a = c ∧ b = d) := by
  intro a b outA outB surplusA surplusB noneA noneB
  have eq : a=b := Nat.le_antisymm (Nat.le_of_not_lt (fun h => noneA (surplusA h)))
    (Nat.le_of_not_lt (fun h => noneB (surplusB h)))
  exact ⟨eq,fun c d h total => by omega⟩

/-- GW 11, 226–227. For two pairs with the same sum and with the second term of the first pair
positive, equality of the cross products is equivalent to equality term by term. -/
theorem sumAndProportion (a b c d : Nat) (pb : 0<b) (whole : a+b=c+d) :
    sameRatio (a,b) (c,d) ↔ a=c ∧ b=d := by
  constructor
  · intro ratio
    have eq : a*(a+b)=c*(a+b) := by
      calc
        a*(a+b) = a*(c+d) := by rw [whole]
        _ = c*(a+b) := by
          rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm a c]
          exact congrArg (c*a+·) ratio
    have same := Nat.mul_right_cancel (Nat.add_pos_right a pb) eq
    omega
  · rintro ⟨rfl,rfl⟩; rfl

/-- GW 11, 227. The decrease under predominance is a separate premise. Termination uses whole
units. The text speaks of accelerated decrease, whose rate is not modeled here. -/
theorem predominanceAndAbsorption :
    ∀ (a b : Nat → Nat), (b 0) < (a 0) → (∀ (i : Nat), (a i) + (b i) = (a 0) + (b 0)) → (∀ (i :
      Nat), (b i) < (a i) → 0 < (b i) → (b (i + 1)) < (b i)) → (∃ (k : Nat), k ≤ (b 0) ∧ (b k) = 0
      ∧ (a k) = (a 0) + (b 0) ∧ (∀ (j : Nat), j < k → (b j) < (a j) ∧ (b (j + 1)) < (b j) ∧ (a j)
      < (a (j + 1)))) := by
  intro a b initial sum decline
  let history := fun k : Nat => ∀ j, j < k → b j < a j ∧ b (j+1) < b j ∧ a j < a (j+1)
  have bound (n : Nat) : (∃ k, k ≤ n ∧ b k = 0 ∧ history k) ∨
      (history n ∧ b n < a n ∧ n+b n ≤ b 0) := by
    induction n with
    | zero => exact Or.inr ⟨fun j h => False.elim (Nat.not_lt_zero j h),initial,by omega⟩
    | succ n ih =>
      rcases ih with ⟨k,le,zero,H⟩ | ⟨H,gt,le⟩
      · exact Or.inl ⟨k,by omega,zero,H⟩
      · by_cases z : b n = 0
        · exact Or.inl ⟨n,by omega,z,H⟩
        · have dec := decline n gt (Nat.pos_of_ne_zero z)
          have sn := sum n
          have sn' := sum (n+1)
          refine Or.inr ⟨?_,by omega,by omega⟩
          intro j hj
          by_cases hjn : j=n
          · subst j; exact ⟨gt,dec,by omega⟩
          · exact H j (by omega)
  rcases bound (b 0) with ⟨k,le,z,H⟩ | ⟨H,_,le⟩
  · exact ⟨k,le,z,by have := sum k; omega,H⟩
  · exact ⟨b 0,Nat.le_refl _,by omega,by have := sum (b 0); omega,H⟩

/-- GW 11, 228–229. This states the persistence assumption required for Hegel's objection to the
two-force explanation. The implication concerns the assumed account and does not derive the
trajectory of a planet. -/
theorem reversalNearPerihelion :
    ∀ (inward outward : Nat → Nat) (external : Nat → Prop) (n : Nat), (outward 0) < (inward 0) →
      (∀ (i : Nat), ¬external i → (outward i) < (inward i) → (inward i) ≤ (inward (i + 1)) ∧
      (outward (i + 1)) ≤ (outward i)) → (inward n) ≤ (outward n) → (∃ (j : Nat), j < n ∧
      (external j)) := by
  intro inward outward external n start persist reverse
  apply Classical.byContradiction
  intro absent
  have stays (m : Nat) (le : m ≤ n) : outward m < inward m := by
    induction m with
    | zero => exact start
    | succ m ih =>
      have prev := ih (by omega)
      obtain ⟨inc,dec⟩ := persist m (fun h => absent ⟨m,le,h⟩) prev
      omega
  exact Nat.not_le_of_lt (stays n (Nat.le_refl _)) reverse

/-- GW 11, 226–227, 230. The factor need not perish in every sense. What it loses is its
independent status as this factor over against another, as in the discussion of the whole on page
227. -/
theorem negationOfTheOtherFactor :
    ∀ (F : Type) (opposed depends : F → F → Prop) (remains specific : F → Prop), (∀ (x y : F),
      (opposed x y) → (depends x y) ∧ (depends y x)) → (∀ (x y : F), (depends x y) → (specific x)
      → (remains y)) → (∀ (x y : F), (opposed x y) → (¬remains y → ¬specific x) ∧ (¬remains x →
      ¬specific y)) := by
  intro F opposed depends remains specific both needs x y pair
  obtain ⟨xy,yx⟩ := both x y pair
  exact ⟨fun gone kept => gone (needs x y xy kept),fun gone kept => gone (needs y x yx kept)⟩

/-- GW 11, 230–231. Negation and sublation are relations among determinations. The witness
identifies the intermediate determination in the expression negation of negation. No logical
double-negation rule is used. -/
theorem firstImmediacyAsANegation :
    ∀ (D : Type) (immediate determinate : D → Prop) (negationOf sublates : D → D → Prop) (first
      indifference result : D), (∀ (x : D), (immediate x) → (determinate x)) → (∀ (x : D),
      (immediate x) → (determinate x) → (negationOf x indifference)) → (immediate first) →
      (sublates result first) → (∃ (x : D), (immediate x) ∧ (determinate x) ∧ (negationOf x
      indifference) ∧ (sublates result x)) := by
  intro D immediate determinate neg sub first indiff result bounded negative start undone
  have d := bounded first start
  exact ⟨first,start,d,negative first start d,undone⟩

/-- GW 11, 242. The relations here mean dependence on an external operation and being merely for
another. The inference is restricted to the product of abstraction, not the essence reached by the
movement of being. -/
theorem anEssenceMadeByAbstraction :
    ∀ (X : Type) (throughAnotherAlone merelyForAnother facesExternally : X → X → Prop) (inItself
      forItself : X → Prop) (remainder abstraction other : X), (∀ (x y : X), (throughAnotherAlone
      x y) → x ≠ y → ¬inItself x) → (∀ (x y : X), (facesExternally x y) → (merelyForAnother x y))
      → (∀ (x y : X), (merelyForAnother x y) → x ≠ y → ¬forItself x) → (throughAnotherAlone
      remainder abstraction) → remainder ≠ abstraction → (facesExternally remainder other) →
      remainder ≠ other → ¬inItself remainder ∧ (merelyForAnother remainder other) ∧ ¬forItself
      remainder := by
  intro X through forAnother confronts inside itself rem abstraction other alien forIt relation made diff stands ne
  have outward := forIt rem other stands
  exact ⟨alien rem abstraction made diff,outward,relation rem other outward ne⟩

/-- GW 11, 231–232, 241. Hegel's identification of the movement is a premise drawn from the end of
the first book and the opening of the second. The order is not a temporal succession. -/
theorem theMovementOfBeingItself :
    ∀ (M D : Type) (starts endsAt belongsTo : M → D → Prop) (returnIntoSelf wayOfKnowing : M →
      Prop) (being essence : D), (∀ (m : M), (returnIntoSelf m) → (starts m being) ∧ (endsAt m
      essence)) → (∀ (m : M), (returnIntoSelf m) → (belongsTo m being)) → (∃ (m : M),
      (wayOfKnowing m) ∧ (returnIntoSelf m)) → (∃ (m : M), (wayOfKnowing m) ∧ (starts m being) ∧
      (endsAt m essence) ∧ (belongsTo m being)) := by
  intro M D starts endsAt belongs returns way being essence route own witness
  obtain ⟨m,knowledge,movement⟩ := witness
  obtain ⟨fromBeing,toEssence⟩ := route m movement
  have internal := own m movement
  exact ⟨m,knowledge,fromBeing,toEssence,internal⟩

/-- GW 11, 241–242. The second premise specifies merely relative removal as described here. A
nonempty stock of determinations is needed for the existential conclusion. -/
theorem abstractionRemovesOnlyRelatively :
    ∀ (D : Type) (given removed retainedInUnity stillIs : D → Prop), (∀ (d : D), (given d) →
      (removed d)) → (∀ (d : D), (removed d) → ¬retainedInUnity d ∧ (stillIs d)) → (∃ (d : D),
      (given d)) → ¬(∃ (d : D), (given d) ∧ (retainedInUnity d)) ∧ (∃ (d : D), (given d) ∧
      (stillIs d) ∧ ¬retainedInUnity d) := by
  intro D given removed inside still all relative found
  obtain ⟨d,hd⟩ := found
  have outside := relative d (all d hd)
  exact ⟨fun ⟨e,he,kept⟩ => (relative e (all e he)).1 kept,⟨d,hd,outside.2,outside.1⟩⟩

/-- GW 11, 242–243. The implications follow the development described in the passage. They do not
identify what essence contains in itself at the outset with what is already explicitly posited
then. -/
theorem determinationsPositedByEssence :
    ∀ (D : Type) (implicit distinguished posited relatedToUnity independent : D → Prop), (∀ (d :
      D), (implicit d) → (distinguished d)) → (∀ (d : D), (distinguished d) → (posited d)) → (∀ (d
      : D), (posited d) → (relatedToUnity d) ∧ ¬independent d) → (∀ (d : D), (implicit d) →
      (posited d) ∧ (relatedToUnity d) ∧ ¬independent d) := by
  intro D implicit distinguished posited related independent separates sets tied d hd
  have p := sets d (separates d hd)
  exact ⟨p,tied d p⟩

/-- GW 11, 244–245. The example of varying respects is a premise in Hegel's account of the
external division of a determinate being. The conclusion is confined to this initial way of
distinguishing the essential. -/
theorem essentialInAGivenRespect :
    ∀ (C R : Type) (essential inessential : C → R → Prop), (∀ (c : C) (r : R), (inessential c r) →
      ¬essential c r) → (∃ (c : C) (r s : R), (essential c r) ∧ (inessential c s)) → (∃ (c : C) (r
      s : R), r ≠ s ∧ (essential c r) ∧ ¬essential c s) ∧ ¬(∃ (p : C → Prop), ∀ (c : C) (r : R),
      (essential c r) ↔ (p c)) := by
  intro C R essential inessential exclusive different
  obtain ⟨c,r,s,yes,no⟩ := different
  have neg := exclusive c s no
  refine ⟨⟨c,r,s,fun e => neg (e ▸ yes),yes,neg⟩,?_⟩
  rintro ⟨p,h⟩
  exact neg ((h c s).mpr ((h c r).mp yes))

/-- GW 11, 246–247. This formalizes Hegel's account of sceptical seeming. The determinations and
their difference are retained under the transfer. Withholding an assertion of being is not an
assertion of non-being. -/
theorem scepticalSeemingRetainsItsContent :
    ∀ (D : Type) (given inSeeming immediatelyThere : D → Prop) (other : D → D → Prop), (∀ (x : D),
      (given x) → (inSeeming x)) → (∀ (x : D), (inSeeming x) → (immediatelyThere x)) → (∃ (x y :
      D), (given x) ∧ (given y) ∧ (other x y)) → (∃ (x y : D), (inSeeming x) ∧ (inSeeming y) ∧
      (immediatelyThere x) ∧ (immediatelyThere y) ∧ (other x y)) := by
  intro D given seeming immediate other accepts direct rich
  obtain ⟨x,y,xGiven,yGiven,diff⟩ := rich
  have sx := accepts x xGiven
  have sy := accepts y yGiven
  exact ⟨x,y,sx,sy,direct x sx,direct y sy,diff⟩

/-- GW 11, 247–248. Each identification is taken from the account on pages 247–248. The domain is
that of determinations. The formula does not equate seeming as a whole with either single moment. -/
theorem theTwoMomentsOfSeeming :
    ∀ (D : Type) (momentOfSeeming ofEssence : D → Prop) (nullity immediacy negativity
      equalityWithSelf : D), (∀ (d : D), (momentOfSeeming d) → d = nullity ∨ d = immediacy) →
      nullity = negativity → immediacy = equalityWithSelf → (ofEssence negativity) → (ofEssence
      equalityWithSelf) → (∀ (d : D), (momentOfSeeming d) → (ofEssence d)) := by
  intro D seeming essence nullity immediate negative equality both first second neg eq d hd
  rcases both d hd with h | h
  · exact (h.trans first).symm ▸ neg
  · exact (h.trans second).symm ▸ eq

/-- GW 11, 249–252. Cancellation here applies to the positing as such. It is represented as a
relation distinct from logical denial of the fact that reflection posits the immediate. -/
theorem positingThatPresupposes :
    ∀ (M D : Type) (returnsFrom posits suspendsItsPositing presupposes : M → D → Prop), (∀ (m : M)
      (d : D), (returnsFrom m d) → (posits m d)) → (∀ (m : M) (d : D), (returnsFrom m d) →
      (suspendsItsPositing m d)) → (∀ (m : M) (d : D), (posits m d) → (suspendsItsPositing m d) →
      (presupposes m d)) → (∀ (m : M) (d : D), (returnsFrom m d) → (presupposes m d) ∧ (posits m
      d)) := by
  intro M D returnsFrom posits suspends presupposes sets cancels becomes m d start
  have p := sets m d start
  exact ⟨becomes m d p (cancels m d start),p⟩

end PhilosophyLean.HegelLogic.RealMeasure

namespace PhilosophyLean.HegelEncyclopedia.ThroughTheSystem

/-- §§183, 185–189, GW 20, 193–198. The links record the pair of determinations joined. Their
names leave the order of predication aside, as in the description of mediation in §189. The
result identifies dependencies among the figures. -/
theorem theFiguresMediateOneAnothersPremises :
    ∀ (f : MediatingFigure), ∃ (g h : MediatingFigure), f ≠ g ∧ f ≠ h ∧ g ≠ h ∧ (firstPremise f) =
      (mediatedLink g) ∧ (secondPremise f) = (mediatedLink h) ∧ ((firstPremise g) = (mediatedLink
      f) ∨ (secondPremise g) = (mediatedLink f)) ∧ ((firstPremise h) = (mediatedLink f) ∨
      (secondPremise h) = (mediatedLink f)) := by
  intro f
  cases f with
  | EBA => exact ⟨.BAE,.AEB,(fun h => nomatch h),(fun h => nomatch h),(fun h => nomatch h),rfl,rfl,Or.inr rfl,Or.inl rfl⟩
  | AEB => exact ⟨.EBA,.BAE,(fun h => nomatch h),(fun h => nomatch h),(fun h => nomatch h),rfl,rfl,Or.inr rfl,Or.inl rfl⟩
  | BAE => exact ⟨.AEB,.EBA,(fun h => nomatch h),(fun h => nomatch h),(fun h => nomatch h),rfl,rfl,Or.inr rfl,Or.inl rfl⟩

/-- §§113, 115, GW 20, 144, 146–147. The comparison is between what is explicitly expressed in
the two positions of the sentence. The mark of difference is a further expressed determination.
Hegel illustrates this point with planets, magnetism and spirit. -/
theorem theSubjectAndPredicateOfAbstractIdentity :
    ∀ (S D : Type) (subject predicate : S → D → Prop) (mereRepetition givesDifference : S → Prop),
      (∀ (s : S), (mereRepetition s) → (∀ (d : D), (predicate s d) → (subject s d))) → (∀ (s : S),
      (givesDifference s) → (∃ (d : D), (predicate s d) ∧ ¬subject s d)) → (∀ (s : S),
      (mereRepetition s) → ¬givesDifference s) := by
  intro S D subject predicate mereRepetition givesDifference repeats difference s h distinct
  obtain ⟨d,p,n⟩ := difference s distinct
  exact n (repeats s h d p)

/-- §119, GW 20, 149–151. The example uses Hegel's sense of opposition between these
determinations. The formal argument does not replace either determination with the logical
negation of the other. -/
theorem centerAndCircumferenceInTheConceptOfACircle :
    ∀ (C D : Type) (essential belongs : C → D → Prop) (opposed : D → D → Prop) (circle : C)
      (center circumference : D), (essential circle center) → (essential circle circumference) →
      (opposed center circumference) → (∀ (c : C) (d : D), (essential c d) → (belongs c d)) → ¬(∀
      (c : C) (x y : D), (opposed x y) → (belongs c x) → ¬belongs c y) := by
  intro C D essential belongs opposed circle center circumference first second against has excludes
  exact excludes circle center circumference against (has circle center first) (has circle circumference second)

/-- §§147–149, GW 20, 167–169. The thing is presupposed as internal and possible. Its actuality
is the result. The same name in the formula marks the identity of the content across these
moments. -/
theorem theThingItselfAmongItsConditions :
    ∀ (X : Type) (condition : X → X → Prop) (presupposed actual : X → Prop) (thing : X),
      (condition thing thing) → ((∀ (c : X), (condition c thing) → (presupposed c)) → (actual
      thing)) → ((∀ (c : X), (condition c thing) → (presupposed c)) ↔ (presupposed thing) ∧ (∀ (c
      : X), (condition c thing) → c ≠ thing → (presupposed c))) ∧ ((presupposed thing) → (∀ (c :
      X), (condition c thing) → c ≠ thing → (presupposed c)) → (actual thing)) := by
  intro X condition presupposed actual thing included necessity
  have full : presupposed thing → (∀ c, condition c thing → c ≠ thing → presupposed c) → ∀ c, condition c thing → presupposed c := by
    intro inside rest c h
    by_cases eq : c = thing
    · exact eq.symm ▸ inside
    · exact rest c h eq
  exact ⟨⟨fun all => ⟨all thing included,fun c h _ => all c h⟩,fun h => full h.1 h.2⟩,fun inside rest => necessity (full inside rest)⟩

/-- §§155–159, GW 20, 173–176. Reciprocal action is taken in the developed sense of §§156–157.
The move to freedom is the stated identification of this independence with freedom. It is not a
property inferred from the symmetry of a relation. -/
theorem independenceInReciprocalAction :
    ∀ (R : Type) (reciprocalAction setsItsDifference remainsWithItself necessityRevealed
      freeSelfRelation : R → Prop), (∀ (r : R), (reciprocalAction r) → (setsItsDifference r)) → (∀
      (r : R), (reciprocalAction r) → (remainsWithItself r)) → (∀ (r : R), (setsItsDifference r) →
      (remainsWithItself r) → (necessityRevealed r)) → (∀ (r : R), (necessityRevealed r) →
      (remainsWithItself r) → (freeSelfRelation r)) → (∀ (r : R), (reciprocalAction r) →
      (necessityRevealed r) ∧ (freeSelfRelation r)) := by
  intro R reciprocalAction setsItsDifference remainsWithItself necessityRevealed freeSelfRelation posits remains reveals freedom r h
  have own := remains r h
  have clear := reveals r (posits r h) own
  exact ⟨clear,freedom r clear own⟩

variable {X Y : Type}

/-- §173. 「玫瑰不红」仍以颜色为范围。用可空的颜色值把这项条件列出来。 -/
theorem rose (color : X → Option Y) (red : Y) (x : X) (neg : color x ≠ some red) :
    (∃ c, color x = some c ∧ c ≠ red) ↔ color x ≠ none := by
  constructor
  · rintro ⟨c,h,_⟩
    rw [h]; simp
  · intro h
    cases e : color x with
    | none => exact (h e).elim
    | some c => exact ⟨c,rfl,fun t => neg (t ▸ e)⟩

/-- §184, GW 20, 194. The second condition repeats the demand at the supporting aspect. The
claim concerns the dependence of such justifications on particular determinations. Hegel does
not require an infinite stock of distinct aspects. -/
theorem groundingTheSelectionOfAMiddleTerm :
    ∀ (D : Type) (belongsToSubject claimedEssential : D → Prop) (supports : D → D → Prop), (∀ (d :
      D), (claimedEssential d) → (∃ (e : D), (belongsToSubject e) ∧ (supports e d))) → (∀ (d : D),
      (claimedEssential d) → (∀ (e : D), (belongsToSubject e) → (supports e d) → (claimedEssential
      e)) → (∃ (e f : D), (belongsToSubject e) ∧ (supports e d) ∧ (belongsToSubject f) ∧ (supports
      f e))) := by
  intro D belongsToSubject claimedEssential supports needs d h repeats
  obtain ⟨e,b,s⟩ := needs d h
  obtain ⟨f,c,t⟩ := needs e (repeats e b s)
  exact ⟨e,f,b,s,c,t⟩

/-- §193, GW 20, 201–203. The two conditional premises explicate the quoted argument, including
quod maius est. The proof records its reductio. Hegel's criticism concerns the unity of thought
and objectivity presupposed in the conception of perfection. -/
theorem anselmOnWhatCannotBeInThoughtAlone :
    ∀ (X : Type) (inThought inReality conceivableAsReal : X → Prop) (greaterConceivable : X → X →
      Prop) (greatest : X), (inThought greatest) → (∀ (y : X), ¬greaterConceivable y greatest) →
      (∀ (x : X), (inThought x) → ¬inReality x → (conceivableAsReal x)) → (∀ (x : X), (inThought
      x) → ¬inReality x → (conceivableAsReal x) → (∃ (y : X), (greaterConceivable y x))) →
      ¬((inThought greatest) ∧ ¬inReality greatest) ∧ ¬¬inReality greatest := by
  intro X inThought inReality conceivableAsReal greaterConceivable greatest thought highest possible greater
  have excluded : ¬(inThought greatest ∧ ¬inReality greatest) := by
    rintro ⟨h,n⟩
    obtain ⟨y,above⟩ := greater greatest h n (possible greatest h n)
    exact highest y above
  exact ⟨excluded,fun h => excluded ⟨thought,h⟩⟩

/-- §§237–243, GW 20, 228–231. The second premise follows the explicit gloss on aufgehoben in
§242. The force of the first depends on the double movement of §241, in which each side
overcomes its own one-sidedness. -/
theorem bothMomentsPreservedInTheEnd :
    ∀ (M U : Type) (opposed : M → M → Prop) (completes : U → M → M → Prop) (sublates preserves
      asMoment : U → M → Prop), (∀ (u : U) (a b : M), (completes u a b) → (opposed b a) →
      (sublates u a) ∧ (sublates u b)) → (∀ (u : U) (m : M), (sublates u m) → (preserves u m) ∧
      (asMoment u m)) → (∀ (u : U) (a b : M), (completes u a b) → (opposed b a) → (preserves u a)
      ∧ (preserves u b) ∧ (asMoment u a) ∧ (asMoment u b)) := by
  intro M U opposed completes sublates preserves asMoment result sense u a b h n
  obtain ⟨first,second⟩ := result u a b h n
  obtain ⟨ka,ma⟩ := sense u a first
  obtain ⟨kb,mb⟩ := sense u b second
  exact ⟨ka,kb,ma,mb⟩

end PhilosophyLean.HegelEncyclopedia.ThroughTheSystem

namespace PhilosophyLean.HegelEncyclopedia.ThroughTheSystem

/-- §246, GW 20, 236. The last premise follows the distinction in the remark to §246. Hegel
treats empirical physics as a condition of the formation of natural philosophy and assigns the
ground of necessity to the concept. -/
theorem empiricalPhysicsAndTheExpositionOfNature :
    ∀ (D E : Type) (expounded articulatedByConcept : D → Prop) (named shownToCorrespond
      groundOfNecessity : E → D → Prop), (∀ (d : D), (expounded d) → (articulatedByConcept d)) →
      (∀ (d : D), (expounded d) → (∃ (e : E), (named e d) ∧ (shownToCorrespond e d))) → (∀ (e : E)
      (d : D), (articulatedByConcept d) → (shownToCorrespond e d) → ¬groundOfNecessity e d) → (∀
      (d : D), (expounded d) → (∃ (e : E), (named e d) ∧ (shownToCorrespond e d) ∧
      ¬groundOfNecessity e d)) := by
  intro D E expounded articulatedByConcept named shownToCorrespond groundOfNecessity concept empirical ground d h
  obtain ⟨e,pointed,shown⟩ := empirical d h
  exact ⟨e,pointed,shown,ground e d (concept d h) shown⟩

/-- §§261, 265, GW 20, 252–253, 257–258. This gives the proportional substitution described in
§261 for positive integral data. The product represents the scalar magnitude of motion in §265. -/
theorem massAndSpeedInTheQuantityOfMotion :
    ∀ (m v w k : Nat), 0 < m → ((m * v = (m * k) * w) ↔ v = k * w) ∧ (0 < w → 1 < k → v = k * w →
      m < m * k ∧ w < v ∧ m * v = (m * k) * w) := by
  intro m v w k hm
  have same : m * v = m * k * w ↔ v = k * w := by
    constructor
    · exact fun e => Nat.mul_left_cancel hm (e.trans (Nat.mul_assoc m k w))
    · exact fun e => (congrArg (m * ·) e).trans (Nat.mul_assoc m k w).symm
  refine ⟨same,?_⟩
  intro hw hk e
  have mass := Nat.mul_lt_mul_of_pos_left hk hm
  have speed := Nat.mul_lt_mul_of_pos_right hk hw
  rw [Nat.mul_one] at mass
  rw [Nat.one_mul,← e] at speed
  exact ⟨mass,speed,same.mpr e⟩

/-- §267, GW 20, 261–264. The expansion illustrates the footnote on Lagrange in §267. The square
law is given before the calculation. The proof uses natural numbers and finite increments. -/
theorem theTwoTermsOfTheFallIncrement :
    ∀ (s : Nat → Nat) (b : Nat), (∀ (t : Nat), (s t) = b * (t * t)) → (∀ (t h : Nat), (s (t + h))
      = (s t) + (2 * b * t) * h + b * (h * h)) := by
  intro s b law t h
  rw [law,law,Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_add]
  have a : b * (h*t) = b * (t*h) := congrArg (b * ·) (Nat.mul_comm h t)
  have c : 2*b*t*h = b*(t*h) + b*(t*h) := by
    rw [Nat.mul_assoc 2 b t,Nat.mul_assoc 2 (b*t) h,Nat.mul_assoc b t h,Nat.two_mul]
  rw [a,c]
  omega

/-- §§277–278, GW 20, 280–282. The premises on brightness and darkness reproduce the historical
account in the remark. The calculation transmits plane relations through the two reflections. It
does not infer a general optical law from geometry. -/
theorem planesOfTwoReflections :
    ∀ (P : Type) (perpendicular : P → P → Prop) (fullBrightness darkness : Prop) (firstIn firstOut
      secondIn secondOut : P), firstIn = firstOut → secondIn = secondOut → (fullBrightness →
      firstOut = secondIn) → ((perpendicular firstOut secondIn) → darkness) → (∀ (p : P),
      ¬perpendicular p p) → (fullBrightness → firstIn = secondOut) ∧ ((perpendicular firstIn
      secondOut) → darkness ∧ ¬fullBrightness) := by
  intro P perpendicular fullBrightness darkness firstIn firstOut secondIn secondOut one two bright dark irreflexive
  subst firstIn
  subst secondOut
  exact ⟨bright,fun h => ⟨dark h,fun f => irreflexive secondIn (bright f ▸ h)⟩⟩

/-- §§281–286, GW 20, 285–288. The rule for moments concerns the elements treated in §286. The
account moves from their development as moments of the concept to their existence in the process
of the earth. -/
theorem theElementsWithinTheMeteorologicalProcess :
    ∀ (E P : Type) (element : E → Prop) (momentOf subsistsIn producedIn : E → P → Prop)
      (earthProcess : P), (∀ (e : E), (element e) → (momentOf e earthProcess)) → (∀ (e : E) (p :
      P), (momentOf e p) → (subsistsIn e p) ∧ (producedIn e p)) → (∀ (e f : E), (element e) →
      (element f) → (∃ (p : P), (momentOf e p) ∧ (momentOf f p) ∧ (subsistsIn e p) ∧ (producedIn e
      p) ∧ (subsistsIn f p) ∧ (producedIn f p))) := by
  intro E P element momentOf subsistsIn producedIn earthProcess moments existence e f he hf
  have a := moments e he
  have b := moments f hf
  obtain ⟨s,t⟩ := existence e earthProcess a
  exact ⟨earthProcess,a,b,s,t,existence f earthProcess b⟩

/-- §§293, 301, GW 20, 292–293, 299–300. Holding area and weight fixed is an added condition for
comparison. The 1830 printing on pages 298–299 reads von jener ... vermindert, von dieser
vermehrt. The linked modern transcription reverses the pronouns. The calculation concerns
specific gravity alone. -/
theorem densityOnTheTwoSidesOfABendingRod :
    ∀ (w a inner rest outer : Nat), 0 < w → 0 < a → 0 < inner → inner < rest → rest < outer → 0 <
      a * inner ∧ a * inner < a * rest ∧ a * rest < a * outer ∧ w * (a * inner) < w * (a * rest) ∧
      w * (a * rest) < w * (a * outer) := by
  intro w a inner rest outer weight area length shorter longer
  have small := Nat.mul_lt_mul_of_pos_left shorter area
  have large := Nat.mul_lt_mul_of_pos_left longer area
  exact ⟨Nat.mul_pos area length,small,large,Nat.mul_lt_mul_of_pos_left small weight,Nat.mul_lt_mul_of_pos_left large weight⟩

/-- §§298–302, GW 20, 295, 297–300. The second step states the decisive interpretation in §302.
The warming of sounding, struck or rubbed bodies is offered as its appearance. The text gives no
quantitative heat law here. -/
theorem theNegationInTheAlternationOfSound :
    ∀ (B : Type) (sounding alternation negatesSpecificSubsistence realIdealityOfDensityAndCohesion
      heat : B → Prop), (∀ (b : B), (sounding b) → (alternation b)) → (∀ (b : B), (alternation b)
      → (negatesSpecificSubsistence b)) → (∀ (b : B), (negatesSpecificSubsistence b) →
      (realIdealityOfDensityAndCohesion b)) → (∀ (b : B), (realIdealityOfDensityAndCohesion b) →
      (heat b)) → (∀ (b : B), (sounding b) → (negatesSpecificSubsistence b) ∧ (heat b)) := by
  intro B sounding alternation negatesSpecificSubsistence realIdealityOfDensityAndCohesion heat sound negation real warmth b h
  have change := negation b (sound b h)
  exact ⟨change,warmth b (real b change)⟩

/-- §§312–314, GW 20, 307–310. Section 314 presents this relation as the determination of
likeness and extends the same account to the pole used for comparison. The proof uses one common
pole as witness, as the text does. -/
theorem likePolesByTheirRelationToAThird :
    ∀ (P : Type) (attracts repels like : P → P → Prop) (determinedByInteraction : P → Prop), (∀ (x
      y : P), (like x y) → (∃ (z : P), ((attracts z x) ∧ (attracts z y)) ∨ ((repels z x) ∧ (repels
      z y)))) → (∀ (z p : P), ((attracts z p) ∨ (repels z p)) → (determinedByInteraction z)) → (∀
      (x y : P), (like x y) → (∃ (z : P), (((attracts z x) ∧ (attracts z y)) ∨ ((repels z x) ∧
      (repels z y))) ∧ (determinedByInteraction z))) := by
  intro P attracts repels like determinedByInteraction criterion relative x y h
  obtain ⟨z,common⟩ := criterion x y h
  have relation : attracts z x ∨ repels z x := common.elim (fun a => Or.inl a.1) (fun r => Or.inr r.1)
  exact ⟨z,common,relative z x relation⟩

/-- §§312–314, GW 20, 307–310. The main text describes the activity of the two ends on a third,
the remark the reverse direction. Reciprocity and the exclusion of simultaneous attraction and
repulsion in the same comparison are stated explicitly. -/
theorem theOppositeActionsOfTheTwoEnds :
    ∀ (P : Type) (attracts repels like : P → P → Prop) (x y z : P), ((like x y) → ((attracts z x)
      ∧ (attracts z y)) ∨ ((repels z x) ∧ (repels z y))) → (∀ (a b : P), (attracts a b) →
      (attracts b a)) → (∀ (a b : P), (repels a b) → (repels b a)) → (∀ (a b : P), (attracts a b)
      → ¬repels a b) → (attracts x z) → (repels y z) → ¬like x y ∧ x ≠ y := by
  intro P attracts repels like x y z similar mutualAttraction mutualRepulsion apart a r
  have ax := mutualAttraction x z a
  have ry := mutualRepulsion y z r
  constructor
  · intro same
    rcases similar same with ⟨_,ay⟩ | ⟨rx,_⟩
    · exact apart z y ay ry
    · exact apart z x ax rx
  · exact fun eq => apart x z a (eq.symm ▸ r)

/-- §§323–325, GW 20, 324–327. The restriction to the electrical relation is important in
§§323–325. Hegel cites the condition of the surfaces among the factors affecting the signs of
electricity. -/
theorem theSurfaceInElectricalTension :
    ∀ (B : Type) (electricalContact communicatesDifference remainsSeparate tension
      involvesWholeNature : B → B → Prop), (∀ (x y : B), (electricalContact x y) →
      (communicatesDifference x y) ∧ (remainsSeparate x y)) → (∀ (x y : B),
      (communicatesDifference x y) → (remainsSeparate x y) → (tension x y)) → (∀ (x y : B),
      (electricalContact x y) → (remainsSeparate x y) → ¬involvesWholeNature x y) → (∀ (x y : B),
      (electricalContact x y) → (tension x y) ∧ ¬involvesWholeNature x y) := by
  intro B electricalContact communicatesDifference remainsSeparate tension involvesWholeNature contact strained surface x y h
  obtain ⟨difference,separate⟩ := contact x y h
  exact ⟨strained x y difference separate,surface x y h separate⟩

/-- §§328–329, 335, GW 20, 328–330, 342–343. The two roles belong to the same body in distinct
processes. Section 329 describes each process as beginning from outside and expiring in its
product. -/
theorem productsAsConditionsOfAnotherProcess :
    ∀ (P B : Type) (conditionIn productOf : B → P → Prop) (takesBeginningFrom : P → B → Prop)
      (endsIn : P → B → Prop), (∀ (b : B) (p : P), (conditionIn b p) → (∃ (q : P), q ≠ p ∧
      (productOf b q))) → (∀ (b : B) (p : P), (conditionIn b p) → (takesBeginningFrom p b)) → (∀
      (b : B) (q : P), (productOf b q) → (endsIn q b)) → (∀ (b : B) (p : P), (conditionIn b p) →
      (∃ (q : P), q ≠ p ∧ (productOf b q) ∧ (endsIn q b) ∧ (takesBeginningFrom p b))) := by
  intro P B conditionIn productOf takesBeginningFrom endsIn complementary starts ends b p h
  obtain ⟨q,d,made⟩ := complementary b p h
  exact ⟨q,d,made,ends b q made,starts b p h⟩

/-- §§359–360, GW 20, 358–361. Going beyond is immanent in the subject in §359, whereas a mere
limit can be registered by an external comparison. Section 360 specifies the drive through the
content of the need. -/
theorem theFeelingOfLack :
    ∀ (X D : Type) (feelsLack limitedBy goesBeyond drivenToRemove : X → D → Prop) (living : X →
      Prop), (∀ (x : X) (d : D), (feelsLack x d) → (limitedBy x d) ∧ (goesBeyond x d)) → (∀ (x :
      X) (d : D), (limitedBy x d) → (goesBeyond x d) → (living x)) → (∀ (x : X) (d : D),
      (feelsLack x d) → (drivenToRemove x d)) → (∀ (x : X) (d : D), (feelsLack x d) → (living x) ∧
      (goesBeyond x d) ∧ (drivenToRemove x d)) ∧ (∀ (x : X), ¬living x → ¬(∃ (d : D), (feelsLack x
      d))) := by
  intro X D feelsLack limitedBy goesBeyond drivenToRemove living both subject drive
  have alive : ∀ x d, feelsLack x d → living x := by
    intro x d h
    exact subject x d (both x d h).1 (both x d h).2
  refine ⟨fun x d h => ⟨alive x d h,(both x d h).2,drive x d h⟩,?_⟩
  rintro x none ⟨d,h⟩
  exact none (alive x d h)

/-- §§375–376, 381, GW 20, 374–375, 381–382. The subject of the argument is subjectivity as
concept in the idea of life. Section 376 explicitly distinguishes this development from the
abstract side it calls the death of the natural. -/
theorem theConceptForItselfAtTheEndOfNature :
    ∀ (S : Type) (subjectivityOfLife immediacySublated unityWithItself conceptForItself spirit : S
      → Prop), (∀ (s : S), (subjectivityOfLife s) → (immediacySublated s) → (unityWithItself s)) →
      (∀ (s : S), (subjectivityOfLife s) → (unityWithItself s) → (conceptForItself s)) → (∀ (s :
      S), (conceptForItself s) → (unityWithItself s) → (spirit s)) → (∀ (s : S),
      (subjectivityOfLife s) → (immediacySublated s) → (unityWithItself s) ∧ (conceptForItself s)
      ∧ (spirit s)) := by
  intro S subjectivityOfLife immediacySublated unityWithItself conceptForItself spirit returnTo freeConcept truth s h gone
  have own := returnTo s h gone
  have free := freeConcept s h own
  exact ⟨own,free,truth s free own⟩

end PhilosophyLean.HegelEncyclopedia.ThroughTheSystem

namespace PhilosophyLean.HegelEncyclopedia.ThroughTheSystem

/-- §§380, 400, 447, GW 20, 381, 396–398, 443–444. First appearance is the sense Hegel gives to
source and origin in the remark. The example is his own appeal to the existence of bad feelings.
It does not deny the importance he attaches to the content being one's own. -/
theorem theFirstAppearanceOfAContentInFeeling :
    ∀ (C : Type) (appearsInFeeling firstAppearance evil good : C → Prop), (∀ (c : C),
      (appearsInFeeling c) → (firstAppearance c)) → (∃ (c : C), (appearsInFeeling c) ∧ (evil c)) →
      (∀ (c : C), (evil c) → ¬good c) → (∃ (c : C), (firstAppearance c) ∧ ¬good c) ∧ ¬(∀ (c : C),
      (appearsInFeeling c) → (good c)) := by
  intro C appearsInFeeling firstAppearance evil good first bad excludes
  obtain ⟨c,f,e⟩ := bad
  have n := excludes c e
  exact ⟨⟨c,first c f,n⟩,fun sufficient => n (sufficient c f)⟩

/-- §§403, 453–454, GW 20, 401–402, 446–448. The inference from recurrence to prior retention
follows Hegel's account in §403. He leaves open whether possession continues after this
recurrence. Section 454 returns to the distinction between property and possession in
recollection. -/
theorem forgottenRepresentationsCanReappear :
    ∀ (R : Type) (longForgotten recursInIllness retained presentBefore atDisposalBefore : R →
      Prop), (∃ (r : R), (longForgotten r) ∧ (recursInIllness r)) → (∀ (r : R), (longForgotten r)
      → ¬presentBefore r ∧ ¬atDisposalBefore r) → (∀ (r : R), (recursInIllness r) → (retained r))
      → (∃ (r : R), (retained r) ∧ ¬presentBefore r ∧ ¬atDisposalBefore r ∧ (recursInIllness r)) ∧
      ¬(∀ (r : R), (retained r) → (atDisposalBefore r)) := by
  intro R longForgotten recursInIllness retained presentBefore atDisposalBefore caseFound absent preserves
  obtain ⟨r,f,h⟩ := caseFound
  obtain ⟨unseen,unavailable⟩ := absent r f
  have kept := preserves r h
  exact ⟨⟨r,kept,unseen,unavailable,h⟩,fun accessible => unavailable (accessible r kept)⟩

/-- §§418, 448–449, GW 20, 424–425, 444–445. In §418 the first relation is relative externality.
Sections 448–449 treat space and time as forms in which intelligence intuits. The formula keeps
both determinations of the same content in view. -/
theorem hereAndNowBelongToIntuition :
    ∀ (C : Type) (asObjectForConsciousness externalToConsciousness inSpaceAndTime hereAndNow
      intuited : C → Prop), (∀ (c : C), (asObjectForConsciousness c) → (externalToConsciousness
      c)) → (∀ (c : C), (hereAndNow c) → (inSpaceAndTime c)) → (∀ (c : C), (inSpaceAndTime c) →
      (intuited c)) → (∀ (c : C), (asObjectForConsciousness c) → (hereAndNow c) →
      (externalToConsciousness c) ∧ (intuited c)) := by
  intro C asObjectForConsciousness externalToConsciousness inSpaceAndTime hereAndNow intuited relative particular forms c object location
  exact ⟨relative c object,forms c (particular c location)⟩

/-- §§434–435, GW 20, 431–432. The first line of argument concerns the provision for the future
in §434. The second takes the account of service in §435 as an additional premise. Hegel links
it with fear of the master in his discussion of the beginning of wisdom. -/
theorem durableMeansAndWorkInService :
    ∀ (S O : Type) (serves commonCare : S → S → Prop) (worksOn preserves lastingMeansFor : S → O →
      Prop) (overcomesImmediateDesire : S → Prop), (∀ (s m : S), (serves s m) → (commonCare s m))
      → (∀ (s m : S), (commonCare s m) → (∃ (o : O), (worksOn s o) ∧ (preserves s o))) → (∀ (s :
      S) (o : O), (worksOn s o) → (preserves s o) → (lastingMeansFor s o)) → (∀ (s m : S) (o : O),
      (serves s m) → (worksOn s o) → (overcomesImmediateDesire s)) → (∀ (s m : S), (serves s m) →
      (∃ (o : O), (worksOn s o) ∧ (preserves s o) ∧ (lastingMeansFor s o)) ∧
      (overcomesImmediateDesire s)) := by
  intro S O serves commonCare worksOn preserves lastingMeansFor overcomesImmediateDesire care provision endures works s m h
  obtain ⟨o,formed,saved⟩ := provision s m (care s m h)
  exact ⟨⟨o,formed,saved,endures s o formed saved⟩,works s m o h formed⟩

/-- §§436, 515, GW 20, 432–433, 495. The first premise uses knowledge in the factive sense. The
second is the qualification in the text. Knowing oneself recognized is stronger than the mere
occurrence of recognition. -/
theorem knowingOneselfRecognizedInAFreeOther :
    ∀ (S : Type) (knowsRecognition recognizes knowsFree : S → S → Prop), (∀ (x y : S),
      (knowsRecognition x y) → (recognizes y x)) → (∀ (x y : S), (knowsRecognition x y) →
      (recognizes x y) ∧ (knowsFree x y)) → (∀ (x y : S), (knowsRecognition x y) → (recognizes x
      y) ∧ (recognizes y x) ∧ (knowsFree x y)) ∧ (∀ (x y : S), ¬recognizes x y → ¬knowsRecognition
      x y) := by
  intro S knowsRecognition recognizes knowsFree factive condition
  constructor
  · intro x y h
    obtain ⟨own,free⟩ := condition x y h
    exact ⟨own,factive x y h,free⟩
  · exact fun x y absent h => absent (condition x y h).1

/-- §§458–459, GW 20, 451–452, 455–457. The condition on defining content applies to names
intended to function as definitions. Hegel uses changing chemical and mineralogical names when
discussing the demand for a complete written system of concepts. -/
theorem changingClassificationsAndChemicalNames :
    ∀ (O D N : Type) (accordingTo : O → D → N → Prop) (expresses : N → D → Prop), (∀ (x : O) (d :
      D) (n : N), (accordingTo x d n) → (expresses n d)) → (∀ (n : N) (d e : D), (expresses n d) →
      (expresses n e) → d = e) → (∀ (x : O) (d e : D) (n m : N), (accordingTo x d n) →
      (accordingTo x e m) → d ≠ e → n ≠ m) := by
  intro O D N accordingTo expresses names fixed x d e n m old new changed same
  subst m
  exact changed (fixed n d e (names x d n old) (names x e n new))

/-- §459, GW 20, 455–458. The premises come from two places in the remark on §459. The first
describes the organization of alphabetic writing. The second concerns the acquired habit of
reading. -/
theorem signsOfSignsAndFluentReading :
    ∀ (W S M : Type) (writtenWord : W → Prop) (marksSound : W → S → Prop) (soundSignifies : S → M
      → Prop) (fluent needsConsciousSound : W → Prop), (∀ (w : W), (writtenWord w) → (∃ (s : S),
      (marksSound w s) ∧ (∃ (m : M), (soundSignifies s m)))) → (∀ (w : W), (fluent w) →
      ¬needsConsciousSound w) → (∀ (w : W), (writtenWord w) → (fluent w) → (∃ (s : S) (m : M),
      (marksSound w s) ∧ (soundSignifies s m)) ∧ ¬needsConsciousSound w) := by
  intro W S M writtenWord marksSound soundSignifies fluent needsConsciousSound script habit w text reads
  obtain ⟨s,makes,m,refers⟩ := script w text
  exact ⟨⟨s,m,makes,refers⟩,habit w reads⟩

/-- §§462, 492–494, GW 20, 459–461, 483–484. Section 493 refers to §462 on the word in
representation. This example concerns the will directed to an external thing. Section 494
distinguishes performance as a consequence from the substantial act of stipulation. -/
theorem theWordAsDeedInStipulation :
    ∀ (C W : Type) (stipulated givesUp receives binding performanceOwed : C → Prop) (expressionOf
      complete countsAsDeed : W → C → Prop), (∀ (c : C), (stipulated c) → (givesUp c) ∧ (receives
      c) ∧ (∃ (w : W), (expressionOf w c))) → (∀ (w : W) (c : C), (expressionOf w c) → (givesUp c)
      → (receives c) → (complete w c)) → (∀ (w : W) (c : C), (complete w c) → (countsAsDeed w c))
      → (∀ (w : W) (c : C), (countsAsDeed w c) → (binding c)) → (∀ (c : C), (binding c) →
      (performanceOwed c)) → (∀ (c : C), (stipulated c) → (∃ (w : W), (expressionOf w c) ∧
      (complete w c) ∧ (countsAsDeed w c)) ∧ (binding c) ∧ (performanceOwed c)) := by
  intro C W stipulated givesUp receives binding performanceOwed expressionOf complete countsAsDeed agreement exhaustive word effective owed c h
  obtain ⟨outgoing,incoming,w,speech⟩ := agreement c h
  have stated := exhaustive w c speech outgoing incoming
  have act := word w c stated
  have valid := effective w c act
  exact ⟨⟨w,speech,stated,act⟩,valid,owed c valid⟩

/-- §§476–480, GW 20, 473–475. The second premise draws on the final clause of §479. Section 480
calls this universality of content abstract and represented as an ought. -/
theorem theContentOfHappinessInTheDrives :
    ∀ (W D C : Type) (countsAsHappiness : W → C → Prop) (driveOf : D → W → Prop) (supplies : D → C
      → Prop) (selectedByFeeling : W → D → Prop), (∀ (w : W) (c : C), (countsAsHappiness w c) → (∃
      (d : D), (driveOf d w) ∧ (supplies d c))) → (∀ (w : W) (c : C) (d : D), (countsAsHappiness w
      c) → (driveOf d w) → (supplies d c) → (selectedByFeeling w d)) → (∀ (w : W) (c : C),
      (countsAsHappiness w c) → (∃ (d : D), (driveOf d w) ∧ (selectedByFeeling w d) ∧ (supplies d
      c))) := by
  intro W D C countsAsHappiness driveOf supplies selectedByFeeling contents chooses w c h
  obtain ⟨d,p,s⟩ := contents w c h
  exact ⟨d,p,chooses w c d h p s,s⟩

end PhilosophyLean.HegelEncyclopedia.ThroughTheSystem

namespace PhilosophyLean.HegelEncyclopedia.ThroughTheSystem

/-- §§486, 489, GW 20, 479–482. The obligation of the owner is to possess as a person. The
particular thing in which to place one's will remains contingent. -/
theorem theOwnersDutyAndRespectByOthers :
    ∀ (P X : Type) (owns dutyAsPerson : P → X → Prop) (other : P → P → Prop) (mustRespect : P → P
      → X → Prop), (∀ (p : P) (x : X), (owns p x) → (dutyAsPerson p x)) → (∀ (p q : P) (x : X),
      (dutyAsPerson p x) → (other q p) → (mustRespect q p x)) → (∀ (p : P) (x : X), (owns p x) →
      (dutyAsPerson p x) ∧ (∀ (q : P), (other q p) → (mustRespect q p x))) := by
  intro P X owns dutyAsPerson other mustRespect own respect p x h
  have d := own p x h
  exact ⟨d,fun q o => respect p q x d o⟩

/-- §§500–501, 531, GW 20, 486–487, 504–505. Judicial response is restricted to the
disinterested third judgment in the passage. The premises describe what makes repetition
possible without predicting an actual sequence of reprisals. -/
theorem revengeAsARenewedInjury :
    ∀ (E : Type) (replyTo : E → E → Prop) (privateInterest injury revenge judicial punishment : E
      → Prop), (∀ (e : E), (revenge e) → (privateInterest e)) → (∀ (e x : E), (injury x) →
      (replyTo e x) → (privateInterest e) → (injury e)) → (∀ (e : E), (judicial e) →
      ¬privateInterest e ∧ (punishment e)) → (∀ (e x : E), (injury x) → (replyTo e x) → ((revenge
      e) → (injury e)) ∧ ((judicial e) → (punishment e) ∧ ¬revenge e)) := by
  intro E replyTo privateInterest injury revenge judicial punishment personal again court e x hurt response
  constructor
  · exact fun h => again e x hurt response (personal e h)
  · intro h
    obtain ⟨without,p⟩ := court e h
    exact ⟨p,fun r => without (personal e r)⟩

/-- §§514–517, GW 20, 495–496. Each person may stand in several relations. Duty concerns the
substantive requirements of these relations as described in §516. -/
theorem dutiesWithinEthicalRelations :
    ∀ (P R D : Type) (standsIn : P → R → Prop) (callsFor : R → D → Prop) (duty doesAsOwn : P → D →
      Prop) (ethicalDisposition : P → Prop), (∀ (p : P) (d : D), (duty p d) ↔ (∃ (r : R),
      (standsIn p r) ∧ (callsFor r d))) → (∀ (p : P) (d : D), (ethicalDisposition p) → (duty p d)
      → (doesAsOwn p d)) → (∀ (p : P) (r : R) (d : D), (ethicalDisposition p) → (standsIn p r) →
      (callsFor r d) → (duty p d) ∧ (doesAsOwn p d)) := by
  intro P R D standsIn callsFor duty doesAsOwn ethicalDisposition relation conduct p r d disposition part task
  have h := (relation p d).mpr ⟨r,part,task⟩
  exact ⟨h,conduct p d disposition h⟩

/-- §§514–515, GW 20, 495. The second premise carries Hegel's claim about the product. The
conclusion identifies the whole in the two relations to the same activity. -/
theorem provisionForOneselfAndTheCommonProduct :
    ∀ (P W A : Type) (activityForSelf : P → A → Prop) (presupposes contributesTo : A → W → Prop)
      (member : P → W → Prop), (∀ (p : P) (a : A), (activityForSelf p a) → (∃ (w : W), (member p
      w) ∧ (presupposes a w))) → (∀ (p : P) (a : A) (w : W), (activityForSelf p a) → (member p w)
      → (presupposes a w) → (contributesTo a w)) → (∀ (p : P) (a : A), (activityForSelf p a) → (∃
      (w : W), (member p w) ∧ (presupposes a w) ∧ (contributesTo a w))) := by
  intro P W A activityForSelf presupposes contributesTo member depends common p a h
  obtain ⟨w,m,b⟩ := depends p a h
  exact ⟨w,m,b,common p a w h m b⟩

/-- §§524, 533, GW 20, 498–499, 506. The scope is the exchange described in §524. The production
of a particular item of exchange stands for the recurrent supply of exchangeable means by
labour. -/
theorem acquiringTheMeansOfSatisfaction :
    ∀ (P G : Type) (acquires owns consentsToTransfer produces exchangeableFor : P → G → Prop)
      (offeredFor : G → G → Prop), (∀ (p : P) (x : G), (acquires p x) → (∃ (q : P), (owns q x) ∧
      (consentsToTransfer q x))) → (∀ (p : P) (x : G), (acquires p x) → (exchangeableFor p x)) →
      (∀ (p : P) (x : G), (exchangeableFor p x) → (∃ (y : G), (produces p y) ∧ (offeredFor y x)))
      → (∀ (p : P) (x : G), (acquires p x) → (∃ (q : P) (y : G), (owns q x) ∧ (consentsToTransfer
      q x) ∧ (produces p y) ∧ (offeredFor y x))) := by
  intro P G acquires owns consentsToTransfer produces exchangeableFor offeredFor consent means labour p x h
  obtain ⟨q,o,c⟩ := consent p x h
  obtain ⟨y,m,f⟩ := labour p x (means p x h)
  exact ⟨q,y,o,c,m,f⟩

/-- §529, GW 20, 501–503. Taking the midpoint makes the repeated subdivision in §529 explicit.
The legal thesis that the concept alone cannot settle the precise term, and that a decision is
essential, belongs to the text. Arithmetic concerns only the supply of finer distinctions. -/
theorem furtherSubdivisionOfTheTerm :
    ∀ (a b : Nat), 0 < b → a < 3 * b → (∃ (c d : Nat), 0 < d ∧ a * d < c * b ∧ c < 3 * d) := by
  intro a b pos lt
  refine ⟨a + 3*b,b + b,Nat.add_pos_left pos b,?_,?_⟩
  · rw [Nat.mul_add,Nat.add_mul]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right lt pos) _
  · rw [Nat.mul_add]
    exact Nat.add_lt_add_right lt _

/-- §531, GW 20, 504–505. The conclusion concerns a properly constituted judicial decision.
Section 531 gives the separation of the two functions greater importance than the further
institutional step of assigning them to separate panels. -/
theorem findingFactsAndApplyingLaw :
    ∀ (C F L J : Type) (verdict : C → L → Prop) (factFinding : J → C → F → Prop) (applies : J → L
      → F → Prop) (differentFunctions exercisedSeparately : J → J → Prop), (∀ (c : C) (l : L),
      (verdict c l) → (∃ (f : F) (a b : J), (factFinding a c f) ∧ (applies b l f))) → (∀ (f : F)
      (c : C) (l : L) (a b : J), (factFinding a c f) → (applies b l f) → (differentFunctions a b))
      → (∀ (a b : J), (differentFunctions a b) → (exercisedSeparately a b)) → (∀ (c : C) (l : L),
      (verdict c l) → (∃ (f : F) (a b : J), (factFinding a c f) ∧ (applies b l f) ∧
      (exercisedSeparately a b))) := by
  intro C F L J verdict factFinding applies differentFunctions exercisedSeparately components separateKinds duty c l v
  obtain ⟨f,a,b,found,applied⟩ := components c l v
  have kinds := separateKinds f c l a b found applied
  exact ⟨f,a,b,found,applied,duty a b kinds⟩

/-- §§541–542, GW 20, 514–516. The decisive premise about actual individuality is stated
independently of the unity of the state's will. The subsequent argument for hereditary
succession lies outside the conclusion. -/
theorem actualIndividualityOfTheDecidingWill :
    ∀ (S P : Type) (developed unifiedWill actualSubjectivity monarchy : S → Prop)
      (bearsFinalDecision : P → S → Prop), (∀ (s : S), (developed s) → (unifiedWill s)) → (∀ (s :
      S), (developed s) → (unifiedWill s) → (actualSubjectivity s)) → (∀ (s : S),
      (actualSubjectivity s) → (∃ (p : P), (bearsFinalDecision p s) ∧ (∀ (q : P),
      (bearsFinalDecision q s) → q = p))) → (∀ (s : S) (p : P), (bearsFinalDecision p s) → (∀ (q :
      P), (bearsFinalDecision q s) → q = p) → (monarchy s)) → (∀ (s : S), (developed s) →
      (monarchy s) ∧ (∃ (p : P), (bearsFinalDecision p s) ∧ (∀ (q : P), (bearsFinalDecision q s) →
      q = p))) := by
  intro S P developed unifiedWill actualSubjectivity monarchy bearsFinalDecision unity real individual monarchical s h
  obtain ⟨p,d,one⟩ := individual s (real s h (unity s h))
  exact ⟨monarchical s p d one,p,d,one⟩

/-- §§545, 547, GW 20, 522–523. The distinction concerns the normative duration of an agreement
and the ground of its efficacy. It predicts no breach. -/
theorem thePermanenceRequiredOfPeaceTreaties :
    ∀ (T R : Type) (peaceTreaty oughtToLast : T → Prop) (stipulates : T → R → Prop)
      (basedOnTreaties hasFullActuality : R → Prop), (∀ (t : T), (peaceTreaty t) → (oughtToLast
      t)) → (∀ (t : T) (r : R), (peaceTreaty t) → (stipulates t r) → (basedOnTreaties r)) → (∀ (r
      : R), (basedOnTreaties r) → ¬hasFullActuality r) → (∀ (t : T) (r : R), (peaceTreaty t) →
      (stipulates t r) → (oughtToLast t) ∧ ¬hasFullActuality r) := by
  intro T R peaceTreaty oughtToLast stipulates basedOnTreaties hasFullActuality durable positive limited t r accord specifies
  exact ⟨durable t accord,limited r (positive t r accord specifies)⟩

/-- §549, GW 20, 525–527. The object may be Rome or the decline of the empire. In this part of
the remark Hegel argues from the admitted subject of a history. The end of world history itself
calls for a philosophical argument. -/
theorem theObjectOfAHistoryAndItsSelectionOfEvents :
    ∀ (H O E : Type) (subjectOf guidingEnd : H → O → Prop) (importantIn : E → H → Prop) (bearsOn :
      E → O → Prop), (∀ (h : H), (∃ (o : O), (subjectOf h o))) → (∀ (h : H) (o : O), (subjectOf h
      o) → (guidingEnd h o)) → (∀ (h : H) (o : O) (e : E), (guidingEnd h o) → (importantIn e h) →
      (bearsOn e o)) → (∀ (h : H), (∃ (o : O), (subjectOf h o) ∧ (guidingEnd h o) ∧ (∀ (e : E),
      (importantIn e h) → (bearsOn e o)))) := by
  intro H O E subjectOf guidingEnd importantIn bearsOn object purpose relevant h
  obtain ⟨o,s⟩ := object h
  have g := purpose h o s
  exact ⟨o,s,g,fun e i => relevant h o e g i⟩

/-- §552, GW 20, 530–533. The second premise states the speculative sense of priority in §552.
The third draws on the state's relation to ethical life. True religion carries the condition
that its Idea of God is true. -/
theorem religionAsTheTruthOfEthicalLife :
    ∀ (R E S : Type) (trueReligion : R → Prop) (arisesFrom truthOf : R → E → Prop) (realizes : S →
      E → Prop) (substantialGround : R → S → Prop), (∀ (r : R), (trueReligion r) → (∃ (e : E),
      (arisesFrom r e))) → (∀ (r : R) (e : E), (trueReligion r) → (arisesFrom r e) → (truthOf r
      e)) → (∀ (r : R) (e : E) (s : S), (truthOf r e) → (realizes s e) → (substantialGround r s))
      → (∀ (r : R), (trueReligion r) → (∃ (e : E), (arisesFrom r e) ∧ (truthOf r e) ∧ (∀ (s : S),
      (realizes s e) → (substantialGround r s)))) := by
  intro R E S trueReligion arisesFrom truthOf realizes substantialGround source priority ground r h
  obtain ⟨e,out⟩ := source r h
  have content := priority r e h out
  exact ⟨e,out,content,fun s actual => ground r e s content actual⟩

/-- §552, GW 20, 535–537. The second and third premises state Hegel's strong assumptions in the
case he describes. The conclusion is about lasting application under those conditions. -/
theorem conscienceAndTheEnactmentOfLaws :
    ∀ (L P : Type) (endures conflictsWithReligion : L → Prop) (chargedWith canSustain
      conscienceOpposed : P → L → Prop), (∀ (l : L), (endures l) → (∃ (p : P), (chargedWith p l) ∧
      (canSustain p l))) → (∀ (p : P) (l : L), (chargedWith p l) → (conflictsWithReligion l) →
      (conscienceOpposed p l)) → (∀ (p : P) (l : L), (conscienceOpposed p l) → ¬canSustain p l) →
      (∀ (l : L), (conflictsWithReligion l) → ¬endures l) := by
  intro L P endures conflictsWithReligion chargedWith canSustain conscienceOpposed execution conflict constraint l h lasts
  obtain ⟨p,job,can⟩ := execution l lasts
  exact constraint p l (conflict p l job h) can

end PhilosophyLean.HegelEncyclopedia.ThroughTheSystem

namespace PhilosophyLean.HegelEncyclopedia.ThroughTheSystem

/-- §§561–562, GW 20, 546–548. Section 561 discusses classical reconciliation and symbolic
striving. Section 562 introduces another kind of inadequacy. The same limitation of external
shape has a different ground in the two cases. -/
theorem classicalBeautyAndTheTwoKindsOfInadequacy :
    ∀ (W : Type) (classical symbolic romantic immediateReconciliation beautyComplete stillSeeking
      adequateOnlyWithin outwardlyAdequate : W → Prop), (∀ (w : W), (classical w) →
      (immediateReconciliation w)) → (∀ (w : W), (classical w) → (immediateReconciliation w) →
      (beautyComplete w)) → (∀ (w : W), (symbolic w) → (stillSeeking w)) → (∀ (w : W),
      (stillSeeking w) → ¬outwardlyAdequate w) → (∀ (w : W), (romantic w) → (adequateOnlyWithin
      w)) → (∀ (w : W), (adequateOnlyWithin w) → ¬stillSeeking w ∧ ¬outwardlyAdequate w) → (∀ (c s
      r : W), (classical c) → (symbolic s) → (romantic r) → (beautyComplete c) ∧ ((stillSeeking s)
      ∧ ¬outwardlyAdequate s) ∧ ((adequateOnlyWithin r) ∧ ¬stillSeeking r ∧ ¬outwardlyAdequate r)) := by
  intro W classical symbolic romantic immediateReconciliation beautyComplete stillSeeking adequateOnlyWithin outwardlyAdequate peace complete search lacks inner inward c s r hc hs hr
  have seeks := search s hs
  have within := inner r hr
  exact ⟨complete c hc (peace c hc),⟨seeks,lacks s seeks⟩,within,inward r within⟩

/-- §§563–564, GW 20, 549–550. Self-manifestation is written with the same term as agent and
content. The first premise is the crucial step in Hegel's account of spirit as knowledge. -/
theorem spiritManifestsItselfToSpirit :
    ∀ (R S : Type) (hasAbsoluteContent revealedBy : R → S → Prop) (manifests : S → S → R → Prop),
      (∀ (r : R) (s : S), (hasAbsoluteContent r s) → (manifests s s r)) → (∀ (r : R) (s : S),
      (manifests s s r) → (revealedBy r s)) → (∀ (r : R), (∃ (s : S), (hasAbsoluteContent r s)) →
      (∃ (s : S), (hasAbsoluteContent r s) ∧ (manifests s s r) ∧ (revealedBy r s))) := by
  intro R S hasAbsoluteContent revealedBy manifests itself revelation r h
  obtain ⟨s,c⟩ := h
  have m := itself r s c
  exact ⟨s,c,m,revelation r s m⟩

/-- §§565–566, 571, GW 20, 551, 553–554. The domain consists of moments in the same mediation of
spirit with itself. The second and third premises distinguish retaining an articulation from
grasping its inner connection. -/
theorem successionInRepresentationAndConnectionInThought :
    ∀ (M W : Type) (inRepresentation inThought : M → W → Prop) (successive : M → M → W → Prop)
      (knownConnected : M → M → W → Prop), (∀ (a b : M) (w : W), (successive a b w) →
      (inRepresentation a w) ∧ (inRepresentation b w)) → (∀ (a : M) (w : W), (inRepresentation a
      w) → (inThought a w)) → (∀ (a b : M) (w : W), (inThought a w) → (inThought b w) →
      (knownConnected a b w)) → (∀ (a b : M) (w : W), (successive a b w) → (inThought a w) ∧
      (inThought b w) ∧ (knownConnected a b w)) := by
  intro M W inRepresentation inThought successive knownConnected appears retained connection a b w h
  obtain ⟨x,y⟩ := appears a b w h
  have first := retained a w x
  have second := retained b w y
  exact ⟨first,second,connection a b w first second⟩

/-- §§554–555, 573, GW 20, 542–543, 556–557. The finitude concerns the form of expression. The
remark goes on to describe how spirit holds fast to its speculative content even at the cost of
inconsistency with those categories. -/
theorem theWitnessOfSpiritInHumanUnderstanding :
    ∀ (C F : Type) (witnessed articulated : C → Prop) (uses : C → F → Prop) (ordinaryUnderstanding
      finite : F → Prop), (∀ (c : C), (witnessed c) → (articulated c) → (∃ (f : F), (uses c f) ∧
      (ordinaryUnderstanding f))) → (∀ (f : F), (ordinaryUnderstanding f) → (finite f)) → (∀ (c :
      C), (witnessed c) → (articulated c) → (∃ (f : F), (uses c f) ∧ (finite f))) := by
  intro C F witnessed articulated uses ordinaryUnderstanding finite first limit c h a
  obtain ⟨f,u,o⟩ := first c h a
  exact ⟨f,u,limit f o⟩

/-- §§570–571, GW 20, 553–554. The predicates concern interpretations of the result in the
remark on irony. The decisive premise identifies mastery over an arbitrarily chosen content with
arbitrariness of thinking. -/
theorem objectivityInTheResultOfMediation :
    ∀ (K : Type) (result knowsUnfolding merelyFormal disposableContent arbitrary freeThinking : K
      → Prop), (∀ (k : K), (result k) → ¬knowsUnfolding k → (merelyFormal k)) → (∀ (k : K),
      (merelyFormal k) → (disposableContent k)) → (∀ (k : K), (disposableContent k) → (arbitrary
      k)) → (∀ (k : K), (freeThinking k) → ¬arbitrary k) → (∀ (k : K), (result k) →
      ¬knowsUnfolding k → (arbitrary k) ∧ ¬freeThinking k) := by
  intro K result knowsUnfolding merelyFormal disposableContent arbitrary freeThinking vacuous controls caprice free k h lacks
  have a := caprice k (controls k (vacuous k h lacks))
  exact ⟨a,fun f => free k f a⟩

/-- §§572–573, GW 20, 554–557. This is a reading of the scope of the qualification in §573.
Further content refers only to what lies beyond religion in these fields. The distinct forms of
knowing the shared content remain to be explained. -/
theorem philosophicalContentBeyondTheReligiousSphere :
    ∀ (C : Type) (philosophical religious furtherNature furtherFiniteSpirit : C → Prop), (∀ (c :
      C), (religious c) → (philosophical c)) → (∀ (c : C), (philosophical c) → (religious c) ∨
      (furtherNature c) ∨ (furtherFiniteSpirit c)) → (∀ (c : C), ((furtherNature c) ∨
      (furtherFiniteSpirit c)) → (philosophical c) ∧ ¬religious c) → (∀ (c : C), ((philosophical
      c) ∧ ¬religious c ↔ (furtherNature c) ∨ (furtherFiniteSpirit c)) ∧ ((religious c) ↔
      (philosophical c) ∧ ¬furtherNature c ∧ ¬furtherFiniteSpirit c)) := by
  intro C philosophical religious furtherNature furtherFiniteSpirit shared range extra c
  constructor
  · constructor
    · rintro ⟨h,no⟩
      exact (range c h).elim (fun r => False.elim (no r)) id
    · exact extra c
  · constructor
    · exact fun r => ⟨shared c r,fun n => (extra c (.inl n)).2 r,fun s => (extra c (.inr s)).2 r⟩
    · rintro ⟨h,n,s⟩
      rcases range c h with r | m | f
      · exact r
      · exact False.elim (n m)
      · exact False.elim (s f)

/-- §573, GW 20, 559–560. The fourth and fifth premises spell out Hegel's construal of the
comparison with the sun in his quotation from the tenth lesson of the Bhagavad Gita. The next
clause separately names the moon. -/
theorem theSunAmongTheHeavenlyBodies :
    ∀ (X : Type) (heavenlyBody singledOut namedInThisComparison : X → Prop) (sun : X),
      (heavenlyBody sun) → (singledOut sun) → (∃ (x : X), (heavenlyBody x) ∧ x ≠ sun) → (∀ (x :
      X), (heavenlyBody x) → (singledOut x) → x = sun) → (∀ (x : X), (heavenlyBody x) →
      ((namedInThisComparison x) ↔ (singledOut x))) → (namedInThisComparison sun) ∧ (∃ (x : X),
      (heavenlyBody x) ∧ ¬namedInThisComparison x) ∧ ¬(∀ (x : X), (heavenlyBody x) →
      (namedInThisComparison x)) := by
  intro X heavenlyBody singledOut namedInThisComparison sun body selected another sole name
  obtain ⟨x,other,diff⟩ := another
  have notNamed : ¬namedInThisComparison x := fun h => diff (sole x other ((name x other).mp h))
  exact ⟨(name sun body).mpr selected,⟨x,other,notNamed⟩,fun all => notNamed (all x other)⟩

/-- §573, GW 20, 560–562. The distinction between the whole and the empirical multiplicity is
Hegel's interpretation of the passage he quotes from the seventh chapter of the Bhagavad Gita.
Dependence alone would leave out his premise about accidents. -/
theorem theOneAndTheManyInTheImageOfPearls :
    ∀ (X : Type) (finite accidental substantial divine : X → Prop) (dependsOn : X → X → Prop) (one
      : X), (divine one) → (∀ (x : X), (divine x) → (substantial x)) → (∀ (x : X), (finite x) →
      (accidental x) ∧ (dependsOn x one)) → (∀ (x : X), (accidental x) → ¬substantial x) → (∀ (x :
      X), (finite x) → (dependsOn x one) ∧ x ≠ one ∧ ¬divine x) := by
  intro X finite accidental substantial divine dependsOn one god substance many accident x h
  obtain ⟨a,d⟩ := many x h
  have no : ¬divine x := fun own => accident x a (substance x own)
  exact ⟨d,fun e => no (e.symm ▸ god),no⟩

/-- §§575–577, GW 20, 569–571. In §577 the two appearances are identified by the explicit
reference to §§575 and 576. The same spirit and nature that stand at the two extremes here serve
as middle terms in the two preceding syllogisms. The last premise states how Hegel reads the
Idea’s self-division. -/
theorem theTwoManifestationsOfSelfKnowingReason :
    ∀ (R S N F : Type) (selfKnowing : R → Prop) (middleOfThird : R → S → N → Prop)
      (spiritPresupposed subjectiveActivity : R → S → Prop) (natureAsExtreme objectiveProcess : R
      → N → Prop) (natureMediates : F → N → Prop) (spiritMediates : F → S → Prop) (dividesInto : R
      → F → F → Prop) (manifestationOf : F → R → Prop), (∀ (r : R), (selfKnowing r) → (∃ (s : S)
      (n : N), (middleOfThird r s n))) → (∀ (r : R) (s : S) (n : N), (middleOfThird r s n) →
      (spiritPresupposed r s) ∧ (natureAsExtreme r n)) → (∀ (r : R) (s : S) (n : N),
      (spiritPresupposed r s) → (natureAsExtreme r n) → (subjectiveActivity r s) ∧
      (objectiveProcess r n) ∧ (∃ (f g : F), (natureMediates f n) ∧ (spiritMediates g s) ∧
      (dividesInto r f g))) → (∀ (r : R) (f g : F), (dividesInto r f g) → (manifestationOf f r) ∧
      (manifestationOf g r)) → (∀ (r : R), (selfKnowing r) → (∃ (s : S) (n : N) (f g : F),
      (middleOfThird r s n) ∧ (spiritPresupposed r s) ∧ (subjectiveActivity r s) ∧
      (natureAsExtreme r n) ∧ (objectiveProcess r n) ∧ (natureMediates f n) ∧ (spiritMediates g s)
      ∧ (dividesInto r f g) ∧ (manifestationOf f r) ∧ (manifestationOf g r))) := by
  intro R S N F selfKnowing middleOfThird spiritPresupposed subjectiveActivity natureAsExtreme objectiveProcess natureMediates spiritMediates dividesInto manifestationOf middle roles division manifests r h
  obtain ⟨s,n,m⟩ := middle r h
  obtain ⟨p,e⟩ := roles r s n m
  obtain ⟨subjective,objective,f,g,first,second,d⟩ := division r s n p e
  obtain ⟨one,two⟩ := manifests r f g d
  exact ⟨s,n,f,g,m,p,subjective,e,objective,first,second,d,one,two⟩

/-- §§236–237, 243, 574, 577, GW 20, 228–229, 231, 569–571. The appeal to method is a reading of
§577 in light of §§237 and 243. The two premises that support the identity of the movement are
stated explicitly. The result concerns the self-thinking Idea of §§236 and 574. -/
theorem theMovementOfTheConceptAsKnowing :
    ∀ (I M : Type) (selfKnowingIdea : I → Prop) (movementOfContent immanentMethod
      activityOfKnowing : M → I → Prop), (∀ (i : I), (selfKnowingIdea i) → (∃ (m : M),
      (movementOfContent m i))) → (∀ (m : M) (i : I), (selfKnowingIdea i) → (movementOfContent m
      i) → (immanentMethod m i)) → (∀ (m : M) (i : I), (selfKnowingIdea i) → (immanentMethod m i)
      → (activityOfKnowing m i)) → (∀ (i : I), (selfKnowingIdea i) → (∃ (m : M),
      (movementOfContent m i) ∧ (immanentMethod m i) ∧ (activityOfKnowing m i))) := by
  intro I M selfKnowingIdea movementOfContent immanentMethod activityOfKnowing develops method knows i h
  obtain ⟨m,d⟩ := develops i h
  have f := method m i h d
  exact ⟨m,d,f,knows m i h f⟩

/-- §§267, 270, GW 20, 264, 268, 274–275. All ratios are compared by cross products. The
identification of A over T squared as a measure of gravity follows the argument in §270. This
rearrangement concerns orbital parameters and does not establish a law for the instantaneous
radius along an ellipse. -/
theorem keplersRatioAndTheInverseSquare :
    ∀ (a b t u : Nat), 0 < a → 0 < b → 0 < t → 0 < u → a * a * a * (u * u) = b * b * b * (t * t) →
      (a * (u * u)) * (a * a) = (b * (t * t)) * (b * b) ∧ (a < b → b * (t * t) < a * (u * u)) ∧ (b
      < a → a * (u * u) < b * (t * t)) := by
  intro a b t u ha hb ht hu law
  have comparison : a * (u*u) * (a*a) = b * (t*t) * (b*b) := by
    calc
      _ = a*a*a*(u*u) := by ac_rfl
      _ = b*b*b*(t*t) := law
      _ = _ := by ac_rfl
  have reverse : ∀ x y v w : Nat, 0 < y → 0 < v → x * (w*w) * (x*x) = y * (v*v) * (y*y) → x < y → y*(v*v) < x*(w*w) := by
    intro x y v w py pv cmp lt
    have squares : x*x < y*y := Nat.mul_lt_mul_of_lt_of_le lt (Nat.le_of_lt lt) py
    have pos := Nat.mul_pos py (Nat.mul_pos pv pv)
    have grows := Nat.mul_lt_mul_of_pos_left squares pos
    rw [← cmp] at grows
    exact Nat.lt_of_mul_lt_mul_right grows
  exact ⟨comparison,reverse a b t u hb ht comparison,reverse b a u t ha hu comparison.symm⟩

end PhilosophyLean.HegelEncyclopedia.ThroughTheSystem

namespace PhilosophyLean.HegelLogic.Mediation

/-! ## 本质的反思、根据和现实性（GW 11，1813） -/

variable {X : Type}

/-- GW 11, 258–260, 270. The first premise is the isolated reading criticized in this passage. It
is stronger than reflexivity of equality. -/
theorem theReadingThatSeparatesTheLaws :
    ∀ (A : Type) (selfIdentical : A → Prop) (differs : A → A → Prop), (∀ (x y : A), (selfIdentical
      x) → ¬differs x y) → (∀ (x : A), (selfIdentical x)) → ¬(∃ (x y : A), (differs x y)) := by
  rintro A same differs excludes all ⟨x,y,d⟩
  exact excludes x y (all x) d

/-- GW 11, 263–264. The premises concern the proposed abstraction to identity alone. They are
drawn from the concrete application discussed by Hegel. -/
theorem experienceAndAbstractIdentity :
    ∀ (D : Type) (inExperience retained difference : D → Prop), (∀ (d : D), (retained d) →
      (inExperience d)) → (∀ (d : D), (difference d) → ¬retained d) → (∃ (d : D), (inExperience d)
      ∧ (difference d)) → (∃ (d : D), (inExperience d) ∧ ¬retained d) ∧ ¬(∀ (d : D), (inExperience
      d) ↔ (retained d)) ∧ (∀ (d : D), (retained d) → (inExperience d) ∧ ¬difference d) := by
  intro D experience retained diff taken removed found
  obtain ⟨d,old,h⟩ := found
  have gone := removed d h
  exact ⟨⟨d,old,gone⟩,fun same => gone ((same d).mp old),
    fun x hx => ⟨taken x hx,fun xd => removed x xd hx⟩⟩

/-- GW 11, 276–277. For a positive length the return over the same distance leaves zero net
displacement. Counting both traversals gives twice the length. The single length lies strictly
between these totals. -/
theorem oneRoad (d : Nat) (h : 0 < d) :
    d-d=0 ∧ d+d=2*d ∧ d-d < d ∧ d < d+d := by omega

/-- GW 11, 277–278. The proof uses integer multiplication. Hegel discusses what a justification of
the signs must take into account and identifies the mistaken positive square explicitly. -/
theorem signsInMultiplication :
    ∀ (a : Int), 0 < a → (- a) * a = - (a * a) ∧ a * (- a) = - (a * a) ∧ a * (- a) ≠ a * a ∧ (- a)
      * (- a) = a * a := by
  intro a pos
  have sq := Int.mul_pos pos pos
  exact ⟨Int.neg_mul _ _,Int.mul_neg _ _,by rw [Int.mul_neg]; omega,by rw [Int.neg_mul,Int.mul_neg,Int.neg_neg]⟩

/-- GW 11, 288. Nonidentity is required within the particular comparison. A place may be above one
place and below another. -/
theorem aboveAndBelowInOneRelation :
    ∀ (P : Type) (above : P → P → Prop) (upper lower : P → Prop), (∀ (x : P), (upper x) ↔ (∃ (y :
      P), (above x y))) → (∀ (y : P), (lower y) ↔ (∃ (x : P), (above x y))) → (∀ (x : P), ¬above x
      x) → (∀ (x : P), (upper x) → (∃ (y : P), (lower y) ∧ x ≠ y ∧ (above x y))) ∧ (∀ (y : P),
      (lower y) → (∃ (x : P), (upper x) ∧ x ≠ y ∧ (above x y))) := by
  intro P above upper lower up down apart
  constructor
  · intro x hx
    obtain ⟨y,h⟩ := (up x).mp hx
    exact ⟨y,(down y).mpr ⟨x,h⟩,fun e => apart y (e ▸ h),h⟩
  · intro y hy
    obtain ⟨x,h⟩ := (down y).mp hy
    exact ⟨x,(up x).mpr ⟨y,h⟩,fun e => apart y (e ▸ h),h⟩

/-- GW 11, 284. If one case lacks both virtue and vice, the absence of virtue does not entail
vice. -/
theorem lackIsNotVice {virtue vice : X → Prop} {x : X}
    (innocent : ¬ virtue x ∧ ¬ vice x) : ¬ Requires (fun y => ¬ virtue y) vice :=
  fun h => innocent.2 (h x innocent.1)

/-- GW 11, 288. The premise reads father in the father–son relation of this example. A person may
be a son in another relation. No disjoint classes of fathers and sons are assumed. -/
theorem fatherInRelationToSon :
    ∀ (P : Type) (man father son : P → Prop) (fatherOf : P → P → Prop), (∀ (x : P), (father x) ↔
      (man x) ∧ (∃ (y : P), (fatherOf x y) ∧ (son y))) → (∀ (x : P), ¬fatherOf x x) → (∀ (x : P),
      (father x) → (man x) ∧ (∃ (y : P), y ≠ x ∧ (fatherOf x y) ∧ (son y))) ∧ (∀ (x : P), (man x)
      → ¬(∃ (y : P), (fatherOf x y) ∧ (son y)) → ¬father x) := by
  intro P man father son relation role irreflexive
  constructor
  · intro x hx
    obtain ⟨m,y,edge,s⟩ := (role x).mp hx
    exact ⟨m,y,fun e => irreflexive x (e ▸ edge),edge,s⟩
  · intro x _ absent h
    exact absent ((role x).mp h).2

/-- GW 11, 297–299. This reconstructs the parenthesis on page 297. The subsequent account of the
activity of form and matter goes beyond this observation. -/
theorem seeingDeterminateMatter :
    ∀ (M F : Type) (seen felt determinate abstractMatter : M → Prop) (hasForm : M → F → Prop), (∀
      (m : M), (seen m) ∨ (felt m) → (determinate m)) → (∀ (m : M), (determinate m) → (∃ (f : F),
      (hasForm m f))) → (∀ (m : M), (abstractMatter m) → ¬(∃ (f : F), (hasForm m f))) → (∀ (m :
      M), (seen m) ∨ (felt m) → (∃ (f : F), (hasForm m f)) ∧ ¬abstractMatter m) ∧ (∀ (m : M),
      (abstractMatter m) → ¬seen m ∧ ¬felt m) := by
  intro M F seen felt determinate abstractMatter hasForm senses form empty
  have has (m : M) (h : seen m ∨ felt m) := form m (senses m h)
  exact ⟨fun m h => ⟨has m h,fun bare => empty m bare (has m h)⟩,fun m bare =>
    ⟨fun s => empty m bare (has m (Or.inl s)),fun f => empty m bare (has m (Or.inr f))⟩⟩

/-- GW 11, 309. The assignment of one arrangement to the house and not to the stone is a reading
of Hegel's example. The inference uses a requirement for sufficiency of weight by itself. -/
theorem theWeightOfHouseAndStone :
    ∀ (X D : Type) (heavy : X → Prop) (has : X → D → Prop) (groundedInWeight : D → Prop) (house
      stone : X) (arrangement : D), (heavy house) → (heavy stone) → (has house arrangement) → ¬has
      stone arrangement → (∀ (d : D), (groundedInWeight d) → (∀ (x : X), (heavy x) → (has x d))) →
      house ≠ stone ∧ ¬groundedInWeight arrangement ∧ (∃ (x : X), (heavy x) ∧ (has x arrangement)
      ∧ ¬groundedInWeight arrangement) := by
  intro X D heavy has grounded house stone arrangement hh hs plan lacks suff
  have no := fun h => lacks (suff arrangement h stone hs)
  exact ⟨fun e => lacks (e ▸ plan),no,house,hh,plan,no⟩

/-- GW 11, 310–311. The choice of retribution illustrates the alternatives named by Hegel. The
independence of the other aspects as regards grounding is a textual premise, not a consequence of
their mere difference. -/
theorem severalGroundsOfPunishment :
    ∀ (D : Type) (inPunishment takenAsGround : D → Prop) (grounds : D → D → Prop) (retribution
      deterrence : D), (inPunishment retribution) → (inPunishment deterrence) → retribution ≠
      deterrence → (takenAsGround retribution) → (∀ (d : D), (inPunishment d) → d ≠ retribution →
      ¬grounds retribution d) → (∃ (g d : D), (takenAsGround g) ∧ (inPunishment g) ∧ (inPunishment
      d) ∧ ¬grounds g d) ∧ ¬(∀ (d : D), (inPunishment d) → (grounds retribution d)) := by
  intro D inPunishment selected grounds retribution deterrence punishment warning diff chosen additional
  have no := additional deterrence warning diff.symm
  exact ⟨⟨retribution,deterrence,chosen,punishment,warning,no⟩,fun h => no (h deterrence warning)⟩

/-- GW 11, 330–331. The corresponding constitution of the other is necessary here. Nothing in the
proof makes it a sufficient condition of manifestation. -/
theorem propertyInRelationToAnotherThing :
    ∀ (X P : Type) (shows : X → P → X → Prop) (possesses suited : X → P → Prop), (∀ (x y : X) (p :
      P), (shows x p y) → x ≠ y ∧ (possesses x p) ∧ (suited y p)) → (∀ (x y : X) (p : P), ¬suited y p →
      ¬shows x p y) ∧ (∀ (x : X) (p : P), (∃ (y : X), (shows x p y)) → (possesses x p) ∧ (∃ (y :
      X), x ≠ y ∧ (suited y p))) := by
  intro X P shows possesses suited requires
  exact ⟨fun x y p unfit manifests => unfit (requires x y p manifests).2.2,
    fun x p ⟨y,h⟩ => ⟨(requires x y p h).2.1,y,(requires x y p h).1,(requires x y p h).2.2⟩⟩

/-- GW 11, 338–339. Occupying the same point is a premise of Hegel's account of the thing. It is
stronger than sharing a volume, as in the example of water vapour in air. -/
theorem matterAtTheSamePoint :
    ∀ (M P : Type) (occupies : M → P → Prop) (penetrates : M → M → P → Prop) (a b : M), a ≠ b → (∀
      (x y : M) (p : P), x ≠ y → (occupies x p) → (occupies y p) → (penetrates x y p)) → (∃ (p :
      P), (occupies a p) ∧ (occupies b p)) → (∃ (p : P), (penetrates a b p) ∧ (penetrates b a p))
      ∧ ¬(∀ (p : P), (occupies a p) → ¬occupies b p) := by
  intro M P occupies penetrates a b diff entry found
  obtain ⟨p,here,there⟩ := found
  exact ⟨⟨p,entry a b p diff here there,entry b a p diff.symm there here⟩,
    fun apart => apart p here there⟩

/-- GW 11, 346–347. Setting one time equal to one fixes the coefficient. This calculation
reformulates the empirical law. Hegel says the law as such still lacks the proof of its necessity. -/
theorem theProportionInTheLawOfFall :
    ∀ (s : Nat → Nat), (∀ (t u : Nat), 0 < t → 0 < u → (s t) * u ^ 2 = (s u) * t ^ 2) ↔ (∀ (t :
      Nat), 0 < t → (s t) = (s 1) * t ^ 2) := by
  intro s
  constructor
  · intro ratios t pt
    simpa using ratios t 1 pt Nat.zero_lt_one
  · intro law t u pt pu
    rw [law t pt,law u pu,Nat.mul_right_comm]

/-- GW 11, 350–352. The claim that mediation through a dependent other is return into self is
taken from page 351. The illustrations of magnetic poles and electricities supply the inversion,
not a calculation of the result. -/
theorem theInversionOfTheTwoWorlds :
    ∀ (W : Type) (standsThrough : W → W → Prop) (appearing essential : W → Prop) (manifest
      inverted : W), (∀ (w v : W), (standsThrough w v) → (appearing w)) → (∀ (w v : W),
      (standsThrough w v) → (standsThrough v w) → (essential w)) → (standsThrough manifest
      inverted) → (standsThrough inverted manifest) → ((appearing manifest) ∧ (essential
      manifest)) ∧ ((essential inverted) ∧ (appearing inverted)) := by
  intro W through appearance essential manifest inverted form reflected there back
  exact ⟨⟨form _ _ there,reflected _ _ there back⟩,reflected _ _ back there,form _ _ back⟩

/-- GW 11, 358–359. Being a constituent of a prior whole and being considered as a part in the new
regard are distinguished. The restriction to two roles is explicit in Hegel's reconstruction of
this regress. -/
theorem aPartTakenOnItsOwnBecomesWhole :
    ∀ (X : Type) (whole part onItsOwn relatedToWhole : X → Prop) (hasPart : X → X → Prop), (∀ (x :
      X), (part x) → (relatedToWhole x)) → (∀ (x : X), (onItsOwn x) → ¬relatedToWhole x ∧ ((whole
      x) ∨ (part x))) → (∀ (x : X), (whole x) → (∃ (y : X), (hasPart x y))) → (∀ (x y : X),
      (hasPart x y) → (onItsOwn y) → ¬part y ∧ (whole y) ∧ (∃ (z : X), (hasPart y z))) := by
  intro X whole part separate related contains needs alone split x y _ viewed
  obtain ⟨outside,alternatives⟩ := alone y viewed
  have no := fun h => outside (needs y h)
  have yes := alternatives.resolve_right no
  exact ⟨no,yes,split y yes⟩

/-- GW 11, 362–364. The return of solicitation to the same pair is the decisive premise on page
363. Solicited activity concerns the force's own manifestation. -/
theorem eachForceSolicitsItsSolicitation :
    ∀ (F : Type) (solicits solicitedBy actsThrough : F → F → Prop), (∀ (x y : F), (solicits x y) →
      (solicitedBy x y)) → (∀ (x y : F), (solicitedBy x y) → (solicits y x)) → (∀ (x y : F),
      (solicits x y) → (solicitedBy x y) → (actsThrough x y)) → (∀ (x y : F), (solicits x y) →
      (solicitedBy x y) ∧ (solicits y x) ∧ (solicitedBy y x) ∧ (actsThrough x y) ∧ (actsThrough y
      x)) := by
  intro F solicits receives acts conditioned source own x y xy
  have rx := conditioned x y xy
  have yx := source x y rx
  have ry := conditioned y x yx
  exact ⟨rx,yx,ry,own x y xy rx,own y x yx ry⟩

/-- GW 11, 374–375. The proof treats the third consideration on page 375, concerning the source of
the initial determination. The account of mode as self-manifestation uses this result and the
preceding analysis of mode. -/
theorem theModeAsTheAbsolutesOwnMovement :
    ∀ (D : Type) (stationaryIdentity isAttribute determinedWithin startingPoint : D → Prop), (∀ (d
      : D), (stationaryIdentity d) → (isAttribute d)) → (∀ (d : D), (isAttribute d) →
      (determinedWithin d)) → (∃ (d : D), (startingPoint d) ∧ (stationaryIdentity d)) → (∃ (d :
      D), (startingPoint d) ∧ (isAttribute d) ∧ (determinedWithin d)) ∧ ¬(∀ (d : D),
      (startingPoint d) → ¬determinedWithin d) := by
  intro D identity isAttribute internal start attr belongs beginning
  obtain ⟨d,first,same⟩ := beginning
  have a := attr d same
  have own := belongs d a
  exact ⟨⟨d,first,a,own⟩,fun all => all d first own⟩

/-- GW 11, 388–389. The argument concerns how the presupposition enters necessity. Contingency of
this actuality and its import for the form are the two interpretive premises, distinct from the
limitation of any particular content. -/
theorem contingencyWithinRealNecessity :
    ∀ (N C : Type) (realNecessity contingencyInForm : N → Prop) (presupposes : N → C → Prop)
      (actual possibilityOfAnother contingent : C → Prop), (∀ (n : N), (realNecessity n) → (∃ (c :
      C), (presupposes n c) ∧ (actual c) ∧ (possibilityOfAnother c))) → (∀ (c : C), (actual c) →
      (possibilityOfAnother c) → (contingent c)) → (∀ (n : N) (c : C), (presupposes n c) →
      (contingent c) → (contingencyInForm n)) → (∀ (n : N), (realNecessity n) → (∃ (c : C),
      (presupposes n c) ∧ (contingent c)) ∧ (contingencyInForm n)) := by
  intro N C necessary inForm presupposes actual possible contingent starts limited form n h
  obtain ⟨c,pre,now,other⟩ := starts n h
  have chance := limited c now other
  exact ⟨⟨c,pre,chance⟩,form n c pre chance⟩

/-- GW 11, 402–403. The steps from finitude to positedness and to effect are premises of this
specific regress. This proof does not assume that successive causes are numerically distinct. -/
theorem finiteCauseInTurnAnEffect :
    ∀ (X : Type) (causes : X → X → Prop) (finite posited effect : X → Prop), (∀ (x y : X), (causes
      x y) → (finite x)) → (∀ (x : X), (finite x) → (posited x)) → (∀ (x : X), (posited x) →
      (effect x)) → (∀ (x : X), (effect x) → (∃ (z : X), (causes z x))) → (∀ (x y : X), (causes x
      y) → (effect x) ∧ (∃ (z : X), (causes z x) ∧ (effect z))) := by
  intro X causes finite posited effect bounded dependent made origin x y h
  have asEffect (a b : X) (act : causes a b) := made a (dependent a (bounded a b act))
  have ex := asEffect x y h
  obtain ⟨z,hz⟩ := origin x ex
  exact ⟨ex,z,hz,asEffect z x hz⟩

/-- GW 11, 407–409. The identification of revealed necessity with freedom is a premise from the
transition to the concept. Neither a repeated effect nor a two-step return alone expresses it. -/
theorem necessityRevealedInReciprocity :
    ∀ (R : Type) (reciprocal causeRelatesToSelf merelyExternal innerIdentityManifest free : R →
      Prop), (∀ (r : R), (reciprocal r) → (causeRelatesToSelf r) ∧ ¬merelyExternal r) → (∀ (r :
      R), (causeRelatesToSelf r) → ¬merelyExternal r → (innerIdentityManifest r)) → (∀ (r : R),
      (innerIdentityManifest r) → (free r)) → (∀ (r : R), (reciprocal r) → (causeRelatesToSelf r)
      ∧ (innerIdentityManifest r) ∧ (free r)) := by
  intro R reciprocal self external revealed free relation manifests freedom r h
  obtain ⟨own,notExternal⟩ := relation r h
  have openIdentity := manifests r own notExternal
  exact ⟨own,openIdentity,freedom r openIdentity⟩

end PhilosophyLean.HegelLogic.Mediation

namespace PhilosophyLean.HegelLogic.Mediation

/-! ## 概念的普遍性和判断（GW 12，1816） -/

variable {X I : Type}

/-- GW 12, 12–15. The immanent development is a premise taken from the transition at the end of
the Doctrine of Essence. The description of refutation concerns Hegel's treatment of Spinoza here. -/
theorem substanceInTheGenesisOfTheConcept :
    ∀ (S : Type) (essential necessary higher refutedFromWithin : S → Prop) (developsInto : S → S →
      Prop) (substance concept : S), (essential substance) → (necessary substance) → (developsInto
      substance concept) → (higher concept) → (∀ (s : S), (essential s) → (necessary s) → (∃ (t :
      S), (developsInto s t) ∧ (higher t)) → (refutedFromWithin s)) → (essential substance) ∧
      (necessary substance) ∧ (refutedFromWithin substance) := by
  intro S essential necessary higher refuted develops substance concept first second passage high criterion
  exact ⟨first,second,criterion substance first second ⟨concept,passage,high⟩⟩

/-- GW 12, 26–27. This is Hegel's inference about a purely empty form. Kant distinguishes a
general material criterion from necessary formal conditions in the Critique of Pure Reason, AA
III, 79–80. -/
theorem emptyFormAndAgreement :
    ∀ (K O : Type) (trueKnowledge emptyForm : K → Prop) (hasObject agrees : K → O → Prop), (∀ (k :
      K), (trueKnowledge k) → (∃ (o : O), (agrees k o))) → (∀ (k : K) (o : O), (agrees k o) →
      (hasObject k o)) → (∀ (k : K), (emptyForm k) → ¬(∃ (o : O), (hasObject k o))) → (∀ (k : K),
      (emptyForm k) → ¬(∃ (o : O), (agrees k o)) ∧ ¬trueKnowledge k) := by
  intro K O truth emptyForm object agrees needs requires none k h
  have no : ¬∃ o, agrees k o := fun ⟨o,a⟩ => none k h ⟨o,requires k o a⟩
  exact ⟨no,fun t => no (needs k t)⟩

/-- GW 12, 37–38. This is the extensional consequence of a division already made. It does not
derive the differences from the universal itself, which is the further task on page 38. -/
theorem theSameGenusInItsSpecies :
    ∀ (X S : Type) (genus : X → Prop) (species : S → X → Prop), (∀ (s : S) (x : X), (species s x)
      → (genus x)) → (∀ (s t : S) (x : X), (species s x) → (species t x) → s = t) → (∀ (s t : S)
      (x y : X), s ≠ t → (species s x) → (species t y) → (genus x) ∧ (genus y) ∧ ¬species t x ∧
      ¬species s y) := by
  intro X S genus species inside apart s t x y diff a b
  exact ⟨inside s x a,inside t y b,fun h => diff (apart _ _ _ a h),fun h => diff (apart _ _ _ h b)⟩

/-- GW 12, 47–48. The premise that the drawn elements leave this relation external expresses
Hegel's assessment of the notation under discussion. The conclusion concerns drawings with this
limitation. -/
theorem whatTheDiagramLeavesExternal :
    ∀ (C F D : Type) (internal : C → D → Prop) (intrinsicToFigure : F → D → Prop) (draw : C → F)
      (x y : C) (d : D), (internal x d) → ((internal x d) → (internal y d)) → ¬(intrinsicToFigure
      ((draw y)) d) → (internal y d) ∧ ¬(∀ (z : C) (p : D), (internal z p) → (intrinsicToFigure
      ((draw z)) p)) := by
  intro C F D internal drawn draw x y d h shared external
  have other := shared h
  exact ⟨other,fun all => external (all y d other)⟩

/-- GW 12, 61–62. The domain consists of the determinations of the concrete thing. The predicate
selects one, as in Hegel's example of fragrance. -/
theorem fragranceOfTheRose :
    ∀ (D : Type) (ofRose expressed : D → Prop) (fragrance : D), (ofRose fragrance) → (∀ (d : D),
      (expressed d) ↔ d = fragrance) → (∃ (d : D), (ofRose d) ∧ d ≠ fragrance) → (∀ (d : D),
      (expressed d) → (ofRose d)) ∧ (∃ (d : D), (ofRose d) ∧ ¬expressed d) ∧ (expressed fragrance) := by
  intro D rose expressed fragrance fragrant singles other
  obtain ⟨d,hd,ne⟩ := other
  exact ⟨fun x hx => ((singles x).mp hx).symm ▸ fragrant,
    ⟨d,hd,fun h => ne ((singles d).mp h)⟩,(singles fragrance).mpr rfl⟩

/-- GW 12, 68–70. The existence of a colour is explicitly presupposed in the text. The inference
does not require a list of colours or assignment of exactly one colour. -/
theorem anotherColourOfTheRose :
    ∀ (C : Type) (hasColour : C → Prop) (red : C), (∃ (c : C), (hasColour c)) → ¬hasColour red →
      (∃ (c : C), c ≠ red ∧ (hasColour c)) := by
  intro C has red given no
  obtain ⟨c,colour⟩ := given
  exact ⟨c,fun h => no (h ▸ colour),colour⟩

/-- GW 12, 73. The restriction to less than all is written as an additional premise in reading
Hegel's particular judgement. The move from not all to a negative instance uses classical
reasoning. -/
theorem particularJudgementIncludesItsRestriction :
    ∀ (X : Type) (person happy : X → Prop), (∃ (x : X), (person x) ∧ (happy x)) → ¬(∀ (x : X),
      (person x) → (happy x)) → (∃ (x y : X), (person x) ∧ (person y) ∧ (happy x) ∧ ¬happy y ∧ x ≠
      y) := by
  intro X person happy someHappy notEvery
  obtain ⟨x,hx,yes⟩ := someHappy
  have other : ∃ y, person y ∧ ¬happy y := Classical.byContradiction (fun none =>
    notEvery (fun y hy => Classical.byContradiction (fun no => none ⟨y,hy,no⟩)))
  obtain ⟨y,hy,no⟩ := other
  exact ⟨x,y,hx,hy,yes,no,fun h => no (h ▸ yes)⟩

/-- GW 12, 74–75. This models the case Hegel specifies, in which each new term depends on its
predecessor through the same operation. The proof uses the general rule at every step. No
polynomial identity is assumed. -/
theorem theSameRuleForFurtherTerms :
    ∀ (A B : Type) (step : A → A) (next : B → B) (f : A → B) (a : Nat → A) (b : Nat → B), (∀ (x :
      A), (f ((step x))) = (next ((f x)))) → (f ((a 0))) = (b 0) → (∀ (n : Nat), (a (n + 1)) =
      (step ((a n)))) → (∀ (n : Nat), (b (n + 1)) = (next ((b n)))) → (∀ (n : Nat), (f ((a n))) =
      (b n)) := by
  intro A B step next f a b rule start left right n
  induction n with
  | zero => exact start
  | succ n ih => rw [left,right,rule,ih]

/-- GW 12, 79, 121–122. The rule is rendered as implication. Affirmation of the antecedent is
supplied separately, as in the hypothetical syllogism. The necessary character of the connection
is not derived by this rendering. -/
theorem whatTheHypotheticalJudgementPosits :
    ∀ (P Q : Prop), (P → Q) → ((P ∧ (P → Q)) ↔ (P ∧ Q)) ∧ (¬Q → ¬P) := by
  intro P Q link
  exact ⟨⟨fun h => ⟨h.1,h.2 h.1⟩,fun h => ⟨h.1,link⟩⟩,fun no yes => no (link yes)⟩

/-- GW 12, 86–89. The comparison unpacks the earlier house example. Including all the requirements
of the second subject in the first is an explicit condition of the comparison. -/
theorem theGroundInTheSubjectsConstitution :
    ∀ (X D : Type) (ought constitution : X → D → Prop) (good : X → Prop) (x : X), (∀ (a : X),
      (good a) ↔ (∀ (d : D), (ought a d) → (constitution a d))) → ((∀ (d : D), (ought x d) →
      (constitution x d)) → (good x)) ∧ (∀ (y : X), (good x) → ¬good y → (∀ (d : D), (ought y d) →
      (ought x d)) → (∃ (d : D), (ought y d) ∧ (constitution x d) ∧ ¬constitution y d)) := by
  intro X D ought actual good x fits
  refine ⟨(fits x).mpr,?_⟩
  intro y yes no common
  obtain ⟨d,req,missing⟩ := (theHouseAsItOughtToBe X D ought actual good fits y).mp no
  exact ⟨d,req,(fits x).mp yes d (common d req),missing⟩

/-! ### 推论各格、类比和选言推论 -/

/-- GW 12, 95–96. Hegel offers green as a possibility. The conditional uses that case and
distinguishes the two applications from present colour without supplying a theory of paint. -/
theorem theRepaintedWall :
    ∀ (X C : Type) (painted : X → C → Prop) (appears : X → C) (w : X) (blue yellow green : C),
      (painted w blue) → (painted w yellow) → (appears w) = green → green ≠ blue → green ≠ yellow
      → ¬(∀ (x : X), (painted x blue) → (appears x) = blue) ∧ ¬(∀ (x : X), (painted x yellow) →
      (appears x) = yellow) := by
  intro X C painted appears wall blue yellow green b y g gb gy
  exact ⟨fun rule => gb (g.symm.trans (rule wall b)),fun rule => gy (g.symm.trans (rule wall y))⟩

/-- GW 12, 102–104. Terms are read extensionally. The second conclusion exhibits the
convertibility of the negative relation in this figure. -/
theorem negativeConclusionOfTheThirdFigure :
    ∀ (X : Type) (e a b : X → Prop), (∀ (x : X), (e x) → (a x)) → (∀ (x : X), (b x) → ¬a x) → (∀
      (x : X), (e x) → ¬b x) ∧ (∀ (x : X), (b x) → ¬e x) := by
  intro X e a b under outside
  exact ⟨fun x hx hb => outside x hb (under x hx),fun x hb hx => outside x hb (under x hx)⟩

/-- GW 12, 104–105. The distinction of shape comes from the example. As in the mathematical
syllogism above, the values used for comparison are natural numbers. -/
theorem triangleAndSquareEqualInMagnitude :
    ∀ (X S : Type) (size : X → Nat) (shape : X → S) (triangle square middle : X), (size triangle)
      = (size middle) → (size square) = (size middle) → (shape triangle) ≠ (shape square) → (size
      triangle) = (size square) ∧ triangle ≠ square := by
  intro X S size shape triangle square middle t s diff
  exact ⟨quantityOnly size t s,fun h => diff (congrArg shape h)⟩

/-- GW 12, 110. The second premise is quoted within Hegel's historical discussion of Ploucquet's
calculus. The conclusion retains Hegel's parenthetical restriction in full. -/
theorem humanityRestrictedByTheSubject :
    ∀ (X : Type) (christian human jewish : X → Prop), (∀ (x : X), (christian x) → (human x)) → (∀
      (x : X), (jewish x) → ¬christian x) → (∀ (x : X), (christian x) ↔ (human x) ∧ (christian x))
      ∧ (∀ (x : X), (jewish x) → ¬((human x) ∧ (christian x))) := by
  intro X christian human jewish people apart
  exact ⟨fun x => ⟨fun h => ⟨people x h,h⟩,fun h => h.2⟩,fun x h both => apart x h both.2⟩

/-- GW 12, 111–113. For a human Cajus the universal judgment divides into Cajus's mortality and
that of every other human being. -/
theorem caseInMajor (human mortal : X → Prop) (c : X) (hc : human c) :
    (∀ x, human x → mortal x) ↔ (mortal c ∧ ∀ x, x ≠ c → human x → mortal x) := by
  constructor
  · exact fun h => ⟨h c hc,fun x _ => h x⟩
  · rintro ⟨a,b⟩ x hx
    exact Classical.byCases (fun e : x = c => e.symm ▸ a) (fun n => b x n hx)

/-- GW 12, 117–118. For the converse reconstruction of a condition, use the presence of a positive
member. This recovers an extension. It does not establish that the predicate belongs to the nature
of the genus. -/
theorem predicateMediatedThroughTheGenus :
    ∀ (X G : Type) (kind : X → G) (p : X → Prop), (∀ (x y : X), (kind x) = (kind y) → (p x) → (p
      y)) ↔ (∃ (inKind : G → Prop), (∀ (x : X), (p x) → (inKind ((kind x)))) ∧ (∀ (x : X), (inKind
      ((kind x))) → (p x))) := by
  intro X G kind p
  constructor
  · intro passes
    exact ⟨fun g => ∃ x, kind x = g ∧ p x,fun x h => ⟨x,rfl,h⟩,fun y ⟨x,e,h⟩ => passes x y e h⟩
  · rintro ⟨k,up,down⟩ x y same h
    exact down y (same ▸ up x h)

/-- GW 12, 121–123. The reading of A as all conditions together is stated separately from the
hypothetical judgment. The actuality of those conditions is an additional premise. -/
theorem actualConditionsOfTheHypotheticalSyllogism :
    ∀ (I : Type) (required holds : I → Prop) (a b : Prop), (a → b) → (a ↔ (∀ (i : I), (required i)
      → (holds i))) → (∀ (i : I), (required i) → (holds i)) → a ∧ b := by
  intro I required holds a b major reading given
  have minor := reading.mpr given
  exact ⟨minor,major minor⟩

/-- GW 12, 123–125. If one alternative holds and no two distinct alternatives do, each alternative
holds exactly when all the others are excluded. -/
theorem disjunctiveMiddle (p : I → Prop) (cover : ∃ i, p i)
    (apart : ∀ i j, p i → p j → i = j) (i : I) :
    p i ↔ (∀ j, j ≠ i → ¬ p j) := by
  constructor
  · exact fun a j n b => n (apart j i b a)
  · intro h
    obtain ⟨j,b⟩ := cover
    have eq : j = i := Classical.byContradiction (fun n => h j n b)
    exact eq ▸ b

/-- GW 12, 124–126. This recovers the role of the genus within the specific determination. The
transition to objectivity on page 126 also concerns what mediation has become. -/
theorem theGenusPresentInTheMediatedDetermination :
    ∀ (X I : Type) (genus : X → Prop) (species : I → X → Prop), (∀ (x : X), (genus x) → (∃ (i :
      I), (species i x))) → (∀ (i : I) (x : X), (species i x) → (genus x)) → (∀ (i j : I) (x : X),
      (species i x) → (species j x) → i = j) → (∀ (i : I) (x : X), (species i x) ↔ (genus x) ∧ (∀
      (j : I), j ≠ i → ¬species j x)) := by
  intro X I genus species cover within apart i x
  have atGenus (gx : genus x) := disjunctiveMiddle (fun j => species j x)
    (cover x gx) (fun j k => apart j k x) i
  exact ⟨fun h => ⟨within i x h,(atGenus (within i x h)).mp h⟩,fun h => (atGenus h.1).mpr h.2⟩

/-- GW 12, 127–129. This is conditional on the passage's account of knowing through works. It does
not infer an instance of sensible existence from the mere name or from the logical form of
predication. -/
theorem knowingTheLivingGodInHisWorks :
    ∀ (W D : Type) (work : W → Prop) (revealedIn : D → W → Prop) (divineAttribute : D → Prop)
      (beingIn : W → Prop), (∀ (d : D), (divineAttribute d) → (∃ (w : W), (work w) ∧ (revealedIn d
      w))) → (∀ (w : W), (work w) → (beingIn w)) → (∀ (d : D), (divineAttribute d) → (∃ (w : W),
      (work w) ∧ (revealedIn d w) ∧ (beingIn w))) := by
  intro W D work revealed attr beingIn source contains d hd
  obtain ⟨w,hw,h⟩ := source d hd
  exact ⟨w,hw,h,contains w hw⟩

end PhilosophyLean.HegelLogic.Mediation

namespace PhilosophyLean.HegelLogic.Mediation

/-! ## 机械、化学和目的关系，生命与认识 -/

variable {X A : Type}

/-- GW 12, 138–139. The response with the recipient's share belongs to the reading of the second
moment on page 139. No numerical law of impact is assumed. -/
theorem reactionAndTheSpecificShare :
    ∀ (X D U : Type) (share : X → D) (form : D → U) (action : X → X → D → Prop), (∀ (x y : X) (d :
      D), (action x y d) → (form ((share y))) = (form d)) → (∀ (x y : X) (d : D), (action x y d) →
      (action y x ((share y)))) → (∀ (x y : X) (d : D), (action x y d) → (action y x ((share y)))
      ∧ (form ((share x))) = (form ((share y))) ∧ (form ((share x))) = (form d)) := by
  intro X D U share form action receive react x y d h
  have response := react x y d h
  have back := receive y x (share y) response
  exact ⟨response,back,back.trans (receive x y d h)⟩

/-- GW 12, 140–141. If communication requires a common sphere and resistance requires
communication, different spheres preclude both resistance and communication. -/
theorem resistance (domain : X → A) (send resist : X → X → Prop)
    (same : ∀ x y, send x y → domain x = domain y)
    (needs : ∀ x y, resist x y → send x y) (x y : X)
    (apart : domain x ≠ domain y) : ¬ resist x y ∧ ¬ send x y :=
  ⟨fun h => apart (same x y (needs x y h)),fun h => apart (same x y h)⟩

/-- GW 12, 143–145. This is the second of the three syllogisms on page 144. The two relations
remain explicit so that the mediating individual can be identified. -/
theorem relativeCentresMediateDependentObjects :
    ∀ (X : Type) (relative dependent : X → Prop) (under : X → X → Prop) (centre : X), (∀ (r : X),
      (relative r) → (under r centre)) → (∀ (x : X), (dependent x) → (∃ (r : X), (relative r) ∧
      (under x r))) → (∀ (x : X), (dependent x) → (∃ (r : X), (relative r) ∧ (under x r) ∧ (under
      r centre))) := by
  intro X relative dependent under centre higher lower x hx
  obtain ⟨r,hr,xr⟩ := lower x hx
  exact ⟨r,hr,xr,higher r hr⟩

/-- GW 12, 146–148. The objectification of the difference and its role in directing striving are
distinct premises from the transition to chemism. -/
theorem theOpposedObjectOfStriving :
    ∀ (X D : Type) (bears : X → D → Prop) (opposed : D → D → Prop) (seeks : X → X → Prop), (∀ (x :
      X) (d : D), (bears x d) → (∃ (e : D), (opposed d e) ∧ (∃ (y : X), y ≠ x ∧ (bears y e)))) → (∀ (x y :
      X) (d e : D), (bears x d) → (opposed d e) → (bears y e) → y ≠ x → (seeks x y)) → (∀ (x : X) (d : D),
      (bears x d) → (∃ (y : X) (e : D), y ≠ x ∧ (seeks x y) ∧ (bears y e) ∧ (opposed d e))) := by
  intro X D bears opposed seeks objective directed x d hx
  obtain ⟨e,op,y,ne,hy⟩ := objective x d hx
  exact ⟨y,e,ne,directed x y d e hx op hy ne,hy,op⟩

/-- GW 12, 150–153. Hegel limits this dependence to the process which presupposes the difference
and is extinguished in its product. The third syllogism concerns the production of a
presupposition. -/
theorem redifferentiationOfTheNeutralProduct :
    ∀ (P A : Type) (product divides : P → Prop) (worksOn : A → P → Prop) (external : A → Prop), (∀
      (p : P), (product p) → (divides p) → (∃ (a : A), (worksOn a p) ∧ (external a))) → (∀ (p :
      P), (product p) → (∀ (a : A), (worksOn a p) → ¬external a) → ¬divides p) := by
  intro P A product divides worksOn external needs p hp no h
  obtain ⟨a,ha,outside⟩ := needs p hp h
  exact no a ha outside

/-- GW 12, 151–153. The change in the second part and its new receptivity are premises of this
historical example. The statement is restricted to this body and this partner. -/
theorem differentiatedDegreesOfOxidation :
    ∀ (B P D : Type) (part : P → B → Prop) (higher lower : P → Prop) (readyAtFirst readyAfter : P
      → D → Prop) (body : B) (other : D), (∃ (p : P), (part p body) ∧ (higher p)) → (∀ (p : P),
      (part p body) → (higher p) → (∃ (q : P), (part q body) ∧ q ≠ p ∧ (lower q))) → (∀ (q : P),
      (part q body) → (lower q) → ¬readyAtFirst q other ∧ (readyAfter q other)) → (∃ (p q : P),
      (part p body) ∧ (part q body) ∧ p ≠ q ∧ (higher p) ∧ (lower q) ∧ ¬readyAtFirst q other ∧
      (readyAfter q other)) := by
  intro B P D part higher lower first after body other
  rintro ⟨p,hp,up⟩ paired enables
  obtain ⟨q,hq,diff,down⟩ := paired p hp up
  exact ⟨p,q,hp,hq,Ne.symm diff,up,down,enables q hq down⟩

/-- GW 12, 157–159. The second conjunct follows Kant's clarification at AA V, 387–388. It states
the joint demand, leaving open Hegel's further criticism about the truth of the principles. -/
theorem objectivePrinciplesAndReflectiveMaxims :
    ∀ (X : Type) (material mechanicallyPossible seekMechanism seekEnds : X → Prop), ¬((∀ (x : X),
      (material x) → (mechanicallyPossible x)) ∧ (∃ (x : X), (material x) ∧ ¬mechanicallyPossible
      x)) ∧ (((∀ (x : X), (material x) → (seekMechanism x)) ∧ (∃ (x : X), (material x) ∧ (seekEnds
      x))) → (∃ (x : X), (material x) ∧ (seekMechanism x) ∧ (seekEnds x))) := by
  intro X material possible mechanical final
  constructor
  · rintro ⟨all,x,m,no⟩
    exact no (all x m)
  · rintro ⟨all,x,m,ends⟩
    exact ⟨x,m,all x m,ends⟩

/-- GW 12, 166. The comparison is made at the indicated time after enjoyment. The greater worth
Hegel ascribes to the means also depends on his account of rationality preserving itself through
externality. -/
theorem thePloughAndTheEnjoymentItPrepares :
    ∀ (X : Type) (prepares : X → X → Prop) (implement enjoyment remains : X → Prop) (plough : X),
      (implement plough) → (∃ (x : X), (enjoyment x) ∧ (prepares plough x)) → (∀ (m x : X),
      (implement m) → (enjoyment x) → (prepares m x) → (remains m) ∧ ¬remains x) → (∃ (x : X),
      (enjoyment x) ∧ (prepares plough x) ∧ (remains plough) ∧ ¬remains x ∧ plough ≠ x) := by
  intro X prepares implement enjoyment remains plough tool
  rintro ⟨x,hx,forX⟩ lasts
  obtain ⟨yes,no⟩ := lasts plough x tool hx forX
  exact ⟨x,hx,forX,yes,no,fun h => no (h ▸ yes)⟩

/-- GW 12, 168–169. The second premise is restricted to the working parts in the house and clock
examples. It concerns the use of an already produced object. -/
theorem theUseAndWearOfTheFinishedObject :
    ∀ (O C : Type) (part : C → O → Prop) (serves worn : C → Prop) (inUse : O → Prop), (∀ (x : O),
      (inUse x) → (∃ (c : C), (part c x) ∧ (serves c))) → (∀ (c : C), (serves c) → (worn c)) → (∀
      (x : O), (inUse x) → (∃ (c : C), (part c x) ∧ (serves c) ∧ (worn c)) ∧ ¬(∀ (c : C), (part c
      x) → ¬worn c)) := by
  intro O C part serves worn inUse function wear x use
  obtain ⟨c,hc,works⟩ := function x use
  have h := wear c works
  exact ⟨⟨c,hc,works,h⟩,fun none => none c hc h⟩

/-- GW 12, 175–176. The passage offers a limiting case without a scale. Recovering the positive
conclusion from the two negative conditions uses classical reasoning. -/
theorem theWorstStateWhileItStillExists :
    ∀ (S : Type) (subsists someCorrespondence disintegrates : S → Prop), (∀ (s : S),
      ¬someCorrespondence s → (disintegrates s)) → (∀ (s : S), (disintegrates s) → ¬subsists s) →
      (∀ (s : S), (subsists s) → ¬disintegrates s ∧ (someCorrespondence s)) := by
  intro S subsists someCorrespondence disintegrates split lost s h
  have intact := fun breaks => lost s breaks h
  exact ⟨intact,Classical.byContradiction (fun none => intact (split s none))⟩

/-- GW 12, 183–184. The separation premise concerns the relation of this part to this organism.
The proof requires no claim about the loss of the organism as a whole. -/
theorem aLimbSeparatedFromTheLivingIndividual :
    ∀ (L O : Type) (limbOf within separatedFrom : L → O → Prop) (mechanical chemical : L → Prop),
      (∀ (l : L) (o : O), (limbOf l o) → (within l o)) → (∀ (l : L) (o : O), (separatedFrom l o) →
      ¬within l o ∧ (mechanical l) ∧ (chemical l)) → (∀ (l : L) (o : O), (separatedFrom l o) →
      ¬limbOf l o ∧ (mechanical l) ∧ (chemical l)) := by
  intro L O limb within separated mechanical chemical need leaves l o h
  obtain ⟨gone,relations⟩ := leaves l o h
  exact ⟨fun functioning => gone (need l o functioning),relations⟩

/-- GW 12, 187–188. Division, continued identity and feeling concern one living subject. Hegel's
description of contradiction is represented through these relations. -/
theorem painAsFeltDivision :
    ∀ (L D : Type) (division endures feels pain : L → D → Prop) (impulse : L → Prop), (∀ (l : L)
      (d : D), (division l d) → (endures l d) → (feels l d) → (pain l d)) → (∀ (l : L) (d : D),
      (pain l d) → (impulse l)) → (∀ (l : L), (∃ (d : D), (division l d) ∧ (endures l d) ∧ (feels
      l d)) → (∃ (d : D), (division l d) ∧ (endures l d) ∧ (pain l d)) ∧ (impulse l)) := by
  intro L D division endures feels pain impulse character starts l
  rintro ⟨d,split,kept,felt⟩
  have hurts := character l d split kept felt
  exact ⟨⟨d,split,kept,hurts⟩,starts l d hurts⟩

/-- GW 12, 190–191. Here germOf concerns individuality in the undeveloped form of the germ. The
formulation takes the first aspect of Hegel's account on page 191. -/
theorem generationAndTheReturnToImmediacy :
    ∀ (G S L : Type) (generates : G → S → Prop) (germOf : S → L → Prop) (member : L → G → Prop)
      (immediate : L → Prop), (∀ (g : G) (s : S), (generates g s) → (∃ (l : L), (germOf s l) ∧
      (member l g))) → (∀ (s : S) (l : L), (germOf s l) → (immediate l)) → (∀ (g : G), (∃ (s : S),
      (generates g s)) → (∃ (l : L), (member l g) ∧ (immediate l) ∧ (∃ (s : S), (generates g s) ∧
      (germOf s l)))) := by
  intro G S L generates germOf member immediate production form g
  rintro ⟨s,h⟩
  obtain ⟨l,ofL,belongs⟩ := production g s h
  exact ⟨l,belongs,form s l ofL,s,h,ofL⟩

/-- GW 12, 191–192. The second premise states the identification in the opening of the chapter on
cognition. Internal distinction is recorded as a relation, compatible here with the identity of
the concept. -/
theorem theConceptAsItsOwnObject :
    ∀ (C : Type) (distinguished objectOf : C → C → Prop) (knowing universal : C → Prop), (∀ (c :
      C), (knowing c) → (∃ (d : C), (distinguished c d) ∧ (universal d))) → (∀ (c d : C), (knowing
      c) → (distinguished c d) → (universal d) → (objectOf c d) ∧ d = c) → (∀ (c : C), (knowing c)
      → (objectOf c c) ∧ (universal c) ∧ (∃ (d : C), (distinguished c d) ∧ (objectOf c d) ∧
      (universal d))) := by
  intro C distinguished objectOf knowing universal distinction reflection c h
  obtain ⟨d,dist,u⟩ := distinction c h
  obtain ⟨obj,same⟩ := reflection c d h dist u
  exact ⟨same ▸ obj,same ▸ u,d,dist,obj,u⟩

end PhilosophyLean.HegelLogic.Mediation

namespace PhilosophyLean.HegelLogic.Mediation

/-! ## 分析和综合，善的理念与绝对理念 -/

/-- GW 12, 202–204. Analysis is read here as the development of a determination in the object,
with its abstract form supplied in knowing. The two attributions therefore concern different
aspects of one result. -/
theorem theTwoMomentsOfAnalysis :
    ∀ (O D F : Type) (analysis : O → D → F → Prop) (belongs : D → O → Prop) (abstracted : D → F →
      Prop) (inKnowing : F → Prop), (∀ (o : O) (d : D) (f : F), (analysis o d f) → (belongs d o) ∧
      (abstracted d f)) → (∀ (d : D) (f : F), (abstracted d f) → (inKnowing f)) → (∀ (o : O) (d :
      D), (∃ (f : F), (analysis o d f)) → (belongs d o) ∧ (∃ (f : F), (analysis o d f) ∧
      (inKnowing f))) := by
  intro O D F analysis belongs abstracted inKnowing extracts form o d
  rintro ⟨f,h⟩
  obtain ⟨obj,abs⟩ := extracts o d f h
  exact ⟨obj,f,h,form d f abs⟩

def countOn (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => Nat.succ (countOn x n)

/-- GW 12, 205–207. Counting on by n successive units from x yields x plus n. In particular,
counting seven more units from five yields twelve. -/
theorem countContinuously :
    (∀ x n, countOn x n = x + n) ∧ countOn 5 7 = 12 := by
  refine ⟨?_,rfl⟩
  intro x n
  induction n with
  | zero => rfl
  | succ n h => exact congrArg Nat.succ h

/-- GW 12, 212–213. The mark is the earlobe in Hegel's report of Blumenbach. The result concerns
distinction by a mark. The required explanation from the whole constitution is a further demand. -/
theorem aDistinctiveMarkInTheDefinitionOfMan :
    ∀ (X : Type) (animal human mark : X → Prop), (∀ (x : X), (human x) → (animal x) ∧ (mark x)) →
      (∀ (x : X), (animal x) → ¬human x → ¬mark x) → (∀ (x : X), (human x) ↔ (animal x) ∧ (mark
      x)) := by
  intro X animal human mark common absent x
  exact ⟨common x,fun h => Classical.byContradiction (fun other => absent x h.1 other h.2)⟩

/-- GW 12, 218–219. Species are the objects of classification. The argument concerns the
predicament of a classification based on one empirical mark. -/
theorem aNewSpeciesAndTheEarlierGenericMark :
    ∀ (X : Type) (oldGenus revisedGenus mark : X → Prop) (s : X), (∀ (x : X), (oldGenus x) → (mark
      x)) → ¬mark s → ¬oldGenus s ∧ ((revisedGenus s) → ¬(∀ (x : X), (revisedGenus x) → (mark x))
      ∧ ¬(∀ (x : X), (revisedGenus x) ↔ (oldGenus x))) := by
  intro X old revised mark s required lacks
  have out := fun h => lacks (required s h)
  exact ⟨out,fun included => ⟨fun all => lacks (all s included),fun same => out ((same s).mp included)⟩⟩

/-- GW 12, 222–224. The geometrical theorem and the correspondence of parts are explicit premises.
The result isolates the dependence that Hegel reads through the construction. -/
theorem theDeterminingPartsOfTheTriangle :
    ∀ (T L A : Type) (sideOne sideTwo base : T → L) (included left right : T → A) (congruent : T →
      T → Prop), (∀ (x y : T), (sideOne x) = (sideOne y) → (sideTwo x) = (sideTwo y) → (included
      x) = (included y) → (congruent x y)) → (∀ (x y : T), (congruent x y) → (base x) = (base y) ∧
      (left x) = (left y) ∧ (right x) = (right y)) → (∀ (x y : T), (sideOne x) = (sideOne y) →
      (sideTwo x) = (sideTwo y) → (included x) = (included y) → (base x) = (base y) ∧ (left x) =
      (left y) ∧ (right x) = (right y)) := by
  intro T L A one two base included left right congruent criterion parts x y s t angle
  exact parts x y (criterion x y s t angle)

/-- GW 12, 227–228. The restriction is on the presentation of aspects of a single concrete
experience. The premise of a recalcitrant aspect is conditional. -/
theorem theSideOfExperienceAdmittedByTheTheory :
    ∀ (E D : Type) (belongs shown : E → D → Prop) (fits : D → Prop), (∀ (e : E) (d : D), (shown e
      d) → (fits d)) → (∀ (e : E), (∃ (d : D), (belongs e d) ∧ ¬fits d) → (∃ (d : D), (belongs e
      d) ∧ ¬shown e d ∧ ¬fits d) ∧ ¬(∀ (d : D), (belongs e d) → (shown e d))) := by
  intro E D belongs shown fits restriction e
  rintro ⟨d,h,no⟩
  have omitted := fun yes => no (restriction e d yes)
  exact ⟨⟨d,h,omitted,no⟩,fun all => omitted (all d h)⟩

/-- GW 12, 232–233. The exclusion premise specifies the strong case of collision. The possibility
mentioned by Hegel is taken conditionally and no ranking of goods is supplied. -/
theorem collisionAmongParticularGoods :
    ∀ (P W : Type) (good : P → Prop) (realized : P → W → Prop) (conflicts : P → P → Prop), (∀ (p q
      : P) (w : W), (conflicts p q) → (realized q w) → ¬realized p w) → (∀ (p q : P), (good p) →
      (good q) → (conflicts p q) → (∃ (w : W), (realized q w)) → (∃ (w : W), (realized q w) ∧
      ¬realized p w) ∧ ¬(∃ (w : W), ∀ (r : P), (good r) → (realized r w))) := by
  intro P W good realized conflicts excludes p q hp hq conflict
  rintro ⟨w,h⟩
  exact ⟨⟨w,h,excludes p q w conflict h⟩,fun ⟨v,all⟩ => excludes p q v conflict (all q hq) (all p hp)⟩

/-- GW 12, 234–235. The starting view treats the purpose as still unrealized. Appearance to the
acting subject is kept distinct from the actuality of execution. -/
theorem repeatingThePresuppositionAfterAction :
    ∀ (P : Type) (executed initialView forgottenChange appearsIsolated : P → Prop), (∀ (p : P),
      (executed p) → (initialView p) → (forgottenChange p)) → (∀ (p : P), (executed p) →
      (initialView p) → (appearsIsolated p)) → (∀ (p : P), (executed p) → ((initialView p) →
      (forgottenChange p) ∧ (appearsIsolated p)) ∧ (¬forgottenChange p → ¬initialView p)) := by
  intro P done starting forgot isolated source effect p h
  exact ⟨fun view => ⟨source p h view,effect p h view⟩,fun retained view => retained (source p h view)⟩

/-- GW 12, 241–242. The production of a further determination and its efficacy are premises. Using
one determination in both roles records the passage's account of the analytic and synthetic
moments. -/
theorem theFurtherDeterminationOfTheInitialUniversal :
    ∀ (U D : Type) (initial : U → Prop) (further immanent : U → D → Prop) (appearsOtherThrough : U
      → D → Prop), (∀ (u : U), (initial u) → (∃ (d : D), (further u d))) → (∀ (u : U) (d : D),
      (further u d) → (immanent u d)) → (∀ (u : U) (d : D), (further u d) → (immanent u d) →
      (appearsOtherThrough u d)) → (∀ (u : U), (initial u) → (∃ (d : D), (further u d) ∧ (immanent
      u d) ∧ (appearsOtherThrough u d))) := by
  intro U D initial further immanent other progress find shows u h
  obtain ⟨d,hd⟩ := progress u h
  have inner := find u d hd
  exact ⟨d,hd,inner,shows u d hd inner⟩

/-- GW 12, 244–245. The premise about retention is Hegel's substantive claim. Being retained in
the result is distinguished from the first determination as it stood originally. -/
theorem theOtherOfThisFirstDetermination :
    ∀ (X D : Type) (otherOf : X → X → Prop) (determination retained : X → D → Prop) (mediated : X
      → Prop), (∀ (x y : X), (otherOf y x) → (mediated y)) → (∀ (x y : X) (d : D), (otherOf y x) →
      (determination x d) → (retained y d)) → (∀ (x y : X), (otherOf y x) → (∃ (d : D),
      (determination x d)) → (mediated y) ∧ (∃ (d : D), (determination x d) ∧ (retained y d)) ∧
      ¬(∀ (d : D), ¬retained y d)) := by
  intro X D other determination retained mediated relation keep x y op
  rintro ⟨d,h⟩
  have saved := keep x y d op h
  exact ⟨relation x y op,⟨d,h,saved⟩,fun empty => empty d saved⟩

/-- GW 12, 245–248. The return to immediacy and the gathering of both moments are stated as
premises of this reconstruction. Unity is expressed as a relation of the result to each moment. -/
theorem theSecondNegationAndTheTwoMoments :
    ∀ (X : Type) (negativeOf unifies : X → X → Prop) (mediating immediate : X → Prop), (∀ (m a :
      X), (negativeOf m a) → (mediating m)) → (∀ (r m : X), (negativeOf r m) → (mediating m) →
      (immediate r)) → (∀ (a m r : X), (negativeOf m a) → (negativeOf r m) → (unifies r a) ∧
      (unifies r m)) → (∀ (a m r : X), (negativeOf m a) → (negativeOf r m) → (immediate r) ∧
      (unifies r a) ∧ (unifies r m)) := by
  intro X negative unifies mediating immediate middle restores together a m r first second
  exact ⟨restores r m second (middle m a first),together a m r first second⟩

/-- GW 12, 248–250. The second premise concerns the simple self-relation of the result in the
absolute method. Can begin marks a capacity, as on page 248. -/
theorem aDerivedContentAsANewBeginning :
    ∀ (X : Type) (resultOf : X → X → Prop) (simple canBegin derived : X → Prop), (∀ (r a : X),
      (resultOf r a) → (simple r) ∧ (derived r)) → (∀ (r : X), (simple r) → (canBegin r)) → (∀ (a
      : X), (∃ (r : X), (resultOf r a)) → (∃ (r : X), (resultOf r a) ∧ (canBegin r) ∧ (simple r) ∧
      (derived r))) := by
  intro X resultOf simple canBegin derived form opens a
  rintro ⟨r,h⟩
  obtain ⟨s,d⟩ := form r a h
  exact ⟨r,h,opens r s,s,d⟩

/-- GW 12, 251–253. The premises articulate Hegel's account of a member of the system. The
conclusion and beginning relations share a content without imposing an external succession rule. -/
theorem eachScienceShowsItsSuccessorInItsConclusion :
    ∀ (S C : Type) (conclusion beginning : S → C → Prop) (returnsToStart : C → S → Prop), (∀ (s :
      S) (c : C), (conclusion s c) → (returnsToStart c s)) → (∀ (s : S) (c : C), (conclusion s c)
      → (returnsToStart c s) → (∃ (t : S), t ≠ s ∧ (beginning t c))) → (∀ (s : S), (∃ (c : C), (conclusion
      s c)) → (∃ (c : C) (t : S), t ≠ s ∧ (conclusion s c) ∧ (returnsToStart c s) ∧ (beginning t c))) := by
  intro S C conclusion beginning returns back opens s
  rintro ⟨c,h⟩
  have r := back s c h
  obtain ⟨t,ne,b⟩ := opens s c h r
  exact ⟨c,t,ne,h,r,b⟩

/-- GW 12, 252–253. The connection between freedom and this form of externality is an explicit
premise from page 253. The passage treats the determination as a free release, distinct from the
earlier transition of the subjective concept to objectivity. -/
theorem natureAsTheFreelyReleasedIdea :
    ∀ (I : Type) (absoluteIdea free inImmediateBeing totality nature externalInSpaceAndTime : I →
      Prop), (∀ (i : I), (absoluteIdea i) → (free i) ∧ (totality i)) → (∀ (i : I), (totality i) →
      (inImmediateBeing i) → (nature i)) → (∀ (i : I), (free i) → (nature i) →
      (externalInSpaceAndTime i)) → (∀ (i : I), (absoluteIdea i) → (inImmediateBeing i) → (nature
      i) ∧ (totality i) ∧ (externalInSpaceAndTime i)) := by
  intro I idea free immediate totality nature external constitution form release i h being
  obtain ⟨liberty,all⟩ := constitution i h
  have n := form i all being
  exact ⟨n,all,release i liberty n⟩

end PhilosophyLean.HegelLogic.Mediation

namespace PhilosophyLean.HegelLogic.Mediation

/-! ## GW 12 所收附稿

第 259–298 页论机械性、化学性、有机体和认识。第 299 页起另收论推论的附稿。
两处都按附稿的上下文读。1816 年书末放出自然的段落止于第 253 页。 -/

/-- GW 12, 273–274. This is the specific rest in which the process sustains itself in the
manuscript printed as a supplement on pages 259–298. The claim concerns the character of the
activity. -/
theorem theRestInWhichTheProcessMaintainsItself :
    ∀ (X : Type) (organic outward selfMaintenance essentialRest recommencement : X → Prop), (∀ (x
      : X), (organic x) → (outward x) → (selfMaintenance x) ∧ (essentialRest x)) → (∀ (x : X),
      (essentialRest x) → (recommencement x)) → (∀ (x : X), (organic x) → (outward x) →
      (selfMaintenance x) ∧ (essentialRest x) ∧ (recommencement x)) := by
  intro X organic outward maintenance rest begins relation renews x live moves
  obtain ⟨kept,still⟩ := relation x live moves
  exact ⟨kept,still,renews x still⟩

/-- GW 12, 299–300, 309. Rose ranges over the subject of this example. Particular conversion adds
an explicit existence condition. The comet on page 309 belongs to the later discussion of
induction. -/
theorem theRoseAndTheDeterminationOfColour :
    ∀ (X : Type) (rose red coloured : X → Prop), (∀ (x : X), (rose x) → (red x)) → (∀ (x : X),
      (red x) → (coloured x)) → (∀ (x : X), (rose x) → (coloured x)) ∧ (∀ (x : X), (rose x) ↔
      (rose x) ∧ (red x) ∧ (coloured x)) ∧ ((∃ (x : X), (rose x)) → (∃ (x : X), (coloured x) ∧
      (rose x))) := by
  intro X rose red coloured minor major
  constructor
  · exact fun x h => major x (minor x h)
  · constructor
    · exact fun x => ⟨fun h => ⟨h,minor x h,major x (minor x h)⟩,fun h => h.1⟩
    · rintro ⟨x,h⟩
      exact ⟨x,major x (minor x h),h⟩

end PhilosophyLean.HegelLogic.Mediation

namespace PhilosophyLean.HegelEncyclopedia.Essence

/-- §§112–114, GW 20, 143–145. The other is taken as posited and mediated within reflection. The
scope of the third premise is the determinations in this sphere. The remark contrasts their
immanent negativity with the result of external abstraction. -/
theorem relationToSelfThroughAMediatedOther :
    ∀ (X : Type) (essence selfRelated posited mediated : X → Prop) (relatedTo : X → X → Prop), (∀
      (x : X), (essence x) → (selfRelated x)) → (∀ (x : X), (essence x) → (selfRelated x) → (∃ (y
      : X), (relatedTo x y) ∧ (posited y))) → (∀ (y : X), (posited y) → (mediated y)) → (∀ (x :
      X), (essence x) → (selfRelated x) ∧ (∃ (y : X), (relatedTo x y) ∧ (mediated y))) ∧ (∀ (x :
      X), (∀ (y : X), (relatedTo x y) → ¬mediated y) → ¬essence x) := by
  intro X essence selfRelated posited mediated relatedTo self through other
  have reflected : ∀ x, essence x → selfRelated x ∧ ∃ y, relatedTo x y ∧ mediated y := by
    intro x e
    have s := self x e
    obtain ⟨y,r,p⟩ := through x e s
    exact ⟨s,y,r,other y p⟩
  refine ⟨reflected,?_⟩
  intro x removed e
  obtain ⟨y,r,m⟩ := (reflected x e).2
  exact removed y r m

/-- §§116–118, GW 20, 147–149. The universal attribution is the claim whose meaning Hegel
examines. The second premise follows his move from the thing's own determinacy to determinate
difference in his reading of Leibniz. -/
theorem comparisonAndDeterminateDifference :
    ∀ (X : Type) (merelyCompared belongsToThing determinateDifference : X → Prop), (∀ (x : X),
      (merelyCompared x) → ¬belongsToThing x) → (∀ (x : X), (belongsToThing x) →
      (determinateDifference x)) → (∀ (x : X), (belongsToThing x)) → (∀ (x : X),
      (determinateDifference x) ∧ ¬merelyCompared x) := by
  intro X merelyCompared belongsToThing determinateDifference external own universal x
  exact ⟨own x (universal x),fun c => external x c (universal x)⟩

/-- §119, GW 20, 149–151. Signed addition and taking the magnitude give different operations.
The common six miles in the text is the distance retained in either direction, not the distance
obtained by adding the two routes. -/
theorem sixMilesWithEitherDirection :
    ∀ (west east : Int), west = 6 → east = - 6 → west ≠ east ∧ west + east = 0 ∧ (Int.natAbs west)
      = 6 ∧ (Int.natAbs east) = 6 := by
  rintro _ _ rfl rfl
  decide

/-- §§121–122, GW 20, 152–153. The first premise takes good in Hegel’s expressly abstract sense.
His example with the will specifies a way a reason can become effective. The uptake of the
reason has to be given separately. -/
theorem aGroundBecomingAnActiveMotive :
    ∀ (R W : Type) (affirmative goodReason activeMotive cause effective : R → Prop) (takesUp : W →
      R → Prop), (∀ (r : R), (affirmative r) → (goodReason r)) → (∀ (w : W) (r : R), (goodReason
      r) → (takesUp w r) → (activeMotive r)) → (∀ (r : R), (activeMotive r) → (cause r)) → (∀ (r :
      R), (cause r) → (effective r)) → (∀ (r : R), (affirmative r) → (goodReason r) ∧ (∀ (w : W),
      (takesUp w r) → (activeMotive r) ∧ (cause r) ∧ (effective r))) := by
  intro R W affirmative goodReason activeMotive cause effective takesUp good adopted acts result r a
  have reason := good r a
  refine ⟨reason,?_⟩
  intro w uptake
  have motive := adopted w r reason uptake
  have productive := acts r motive
  exact ⟨motive,productive,result r productive⟩

/-- §§123–130, GW 20, 153–157. The transition to appearance is an explicit premise from §130.
The two descriptions of the matter mark the shift of the ground of subsistence between §§125 and
127, brought together in §130. -/
theorem theThingAndTheIndependenceOfItsMatters :
    ∀ (T M : Type) (thing appearance : T → Prop) (constitutes independentMatter reducedToProperty
      : M → T → Prop), (∀ (t : T), (thing t) → (∃ (m : M), (constitutes m t))) → (∀ (m : M) (t :
      T), (constitutes m t) → (independentMatter m t)) → (∀ (m : M) (t : T), (thing t) →
      (constitutes m t) → (reducedToProperty m t)) → (∀ (t : T) (m : M), (independentMatter m t) →
      (reducedToProperty m t) → (appearance t)) → (∀ (t : T), (thing t) → (∃ (m : M),
      (independentMatter m t) ∧ (reducedToProperty m t)) ∧ (appearance t)) := by
  intro T M thing appearance constitutes independentMatter reducedToProperty constituted independent unity transition t h
  obtain ⟨m,part⟩ := constituted t h
  have a := independent m t part
  have b := unity m t h part
  exact ⟨⟨m,a,b⟩,transition t m a b⟩

/-- §§131–132, GW 20, 157–158. The two applications expose the reason for the continuation of
mediation. Section 132 also collects this mediation into the unity of a world of appearance. -/
theorem appearanceHasItsGroundInAnotherAppearance :
    ∀ (X : Type) (appearance determinationOfForm : X → Prop) (groundOf : X → X → Prop), (∀ (x :
      X), (appearance x) → (∃ (y : X), (groundOf y x) ∧ (determinationOfForm y))) → (∀ (x y : X),
      (appearance x) → (groundOf y x) → (determinationOfForm y) → (appearance y)) → (∀ (x : X),
      (appearance x) → (∃ (y z : X), (groundOf y x) ∧ (appearance y) ∧ (groundOf z y) ∧
      (appearance z))) ∧ ¬(∃ (x : X), (appearance x) ∧ (∀ (y : X), (groundOf y x) → ¬appearance
      y)) := by
  intro X appearance determinationOfForm groundOf ground appears
  have again : ∀ x, appearance x → ∃ y, groundOf y x ∧ appearance y := by
    intro x h
    obtain ⟨y,g,f⟩ := ground x h
    exact ⟨y,g,appears x y h g f⟩
  constructor
  · intro x h
    obtain ⟨y,g,a⟩ := again x h
    obtain ⟨z,f,b⟩ := again y a
    exact ⟨y,z,g,a,f,b⟩
  · rintro ⟨x,h,apart⟩
    obtain ⟨y,g,a⟩ := again x h
    exact apart y g a

/-- §§133–134, GW 20, 158–159. The two quantifiers represent the two determinations of form in
§133. They impose no requirement that two independently existing forms be attached to the
content. -/
theorem theFormThatConstitutesContent :
    ∀ (C F : Type) (content : C → Prop) (reflectedForm internalTo externalTo : F → C → Prop), (∀
      (c : C), (content c) → (∃ (f : F), (reflectedForm f c))) → (∀ (f : F) (c : C),
      (reflectedForm f c) → (internalTo f c)) → (∀ (c : C), (content c) → (∃ (f : F), (externalTo
      f c))) → (∀ (c : C), (content c) → (∃ (f : F), (internalTo f c) ∧ (reflectedForm f c)) ∧ (∃
      (g : F), (externalTo g c))) ∧ ¬(∃ (c : C), (content c) ∧ (∀ (f : F), ¬internalTo f c)) := by
  intro C F content reflectedForm internalTo externalTo reflected inside outside
  have inner : ∀ c, content c → ∃ f, internalTo f c ∧ reflectedForm f c := by
    intro c h
    obtain ⟨f,r⟩ := reflected c h
    exact ⟨f,inside f c r,r⟩
  refine ⟨fun c h => ⟨inner c h,outside c h⟩,?_⟩
  rintro ⟨c,h,none⟩
  obtain ⟨f,i,_⟩ := inner c h
  exact none f i

end PhilosophyLean.HegelEncyclopedia.Essence

namespace PhilosophyLean.HegelLogic.Comparison

/-! ## 同一、差异、比较和对立 -/

/-- GW 11, 241–242, 260–261. The proof uses the earlier account of abstraction. An independently
existing remainder differs from the retention of a determination as a moment. -/
theorem identityProducedWithinReflection :
    ∀ (D : Type) (given removed retainedInUnity standsOutside sublatesItself : D → Prop), (∀ (d :
      D), (given d) → (removed d)) → (∀ (d : D), (removed d) → ¬retainedInUnity d ∧ (standsOutside
      d)) → (∃ (d : D), (given d)) → (∀ (d : D), (sublatesItself d) → ¬standsOutside d) → (∃ (d :
      D), (given d) ∧ (standsOutside d) ∧ ¬sublatesItself d) ∧ ¬(∀ (d : D), (given d) →
      (sublatesItself d)) := by
  intro D given removed inside outside sublates all moved found noOutside
  obtain ⟨d,hd,out,_⟩ := (PhilosophyLean.HegelLogic.RealMeasure.abstractionRemovesOnlyRelatively
    D given removed inside outside all moved found).2
  have notSelf := fun h => noOutside d h out
  exact ⟨⟨d,hd,out,notSelf⟩,fun every => notSelf (every d hd)⟩

/-- GW 11, 266. The same respect appears on both sides of the comparison. This is one form of
determinate difference, not a reduction of absolute difference to comparison. -/
theorem differenceInACommonRespect :
    ∀ (X R : Type) (has : X → R → Prop) (x y : X), (∃ (r : R), (has x r) ∧ ¬has y r) → x ≠ y ∧ (∃
      (r : R), ¬((has x r) ↔ (has y r))) := by
  intro X R has x y h
  obtain ⟨r,hx,hy⟩ := h
  exact ⟨fun e => hy (e ▸ hx),⟨r,fun h => hy (h.mp hx)⟩⟩

/-- GW 11, 262, 266. The premises carry the two applications on pages 262 and 266. The relation of
being a moment records a role in reflection. It is not strict inclusion of parts. -/
theorem identityAsWholeAndMoment :
    ∀ (D : Type) (reflects whole : D → Prop) (momentOf otherMoment : D → D → Prop) (identity
      difference : D), (∀ (x : D), (reflects x) → (whole x) ∧ (momentOf x x)) → (∀ (x y : D),
      (whole x) → (otherMoment x y) → (momentOf y x)) → (reflects identity) → (reflects
      difference) → (otherMoment identity difference) → (otherMoment difference identity) →
      ((whole identity) ∧ (momentOf identity identity) ∧ (momentOf difference identity)) ∧ ((whole
      difference) ∧ (momentOf difference difference) ∧ (momentOf identity difference)) := by
  intro D reflection whole inWhole other identity difference self contains i d id di
  have a := self identity i
  have b := self difference d
  exact ⟨⟨a.1,a.2,contains _ _ a.1 id⟩,⟨b.1,b.2,contains _ _ b.1 di⟩⟩

/-- GW 11, 261–262. This is the act of distinguishing within identity described in the passage.
The last premise makes explicit the dependence that supports Hegel's inference from cancellation
of the other to cancellation of the distinction. -/
theorem distinguishingCancelsItself :
    ∀ (D : Type) (distinguishes positsNonbeingOf sublatesOther : D → D → Prop)
      (remainsAsDifference : D → Prop), (∀ (m x : D), (distinguishes m x) → (positsNonbeingOf m
      x)) → (∀ (m x : D), (positsNonbeingOf m x) → (sublatesOther m x)) → (∀ (m x : D),
      (distinguishes m x) → (remainsAsDifference m) → ¬sublatesOther m x) → (∀ (m x : D),
      (distinguishes m x) → (sublatesOther m x) ∧ ¬remainsAsDifference m) := by
  intro D separates sets cancels stands neg gone needs m x h
  have sub := gone m x (neg m x h)
  exact ⟨sub,fun kept => needs m x h kept sub⟩

/-- GW 11, 264. A repeated predicate is represented by conjunction with itself. This captures the
lack of added determination. The sentence's opening and the disappointed expectation belong to
Hegel's discussion of its form. -/
theorem thePlantIsAPlant :
    ∀ (X : Type) (plant further : X → Prop), (∀ (x : X), (plant x) → (plant x)) ∧ ((∀ (x : X),
      (plant x) ∧ (plant x) → (further x)) ↔ (∀ (x : X), (plant x) → (further x))) := by
  intro X plant further
  exact ⟨fun _ h => h,⟨fun twice x h => twice x ⟨h,h⟩,fun once x h => once x h.1⟩⟩

/-- GW 11, 265–266. The logical occurrence of negation is isolated here. Hegel's further claim
that the expression exhibits the movement of reflection is not a theorem of predicate logic. -/
theorem theNegationRefersToTheSameA :
    ∀ (X : Type) (a : X → Prop), (∀ (x : X), ¬((a x) ∧ ¬a x)) ∧ (∀ (x : X), (a x) → ¬¬a x) ∧ (∀ (x
      y : X), (a x) → ¬a y → x ≠ y) := by
  intro X a
  exact ⟨fun _ h => h.2 h.1,fun _ h n => n h,fun _ _ h n e => n (e ▸ h)⟩

/-- GW 11, 268–269. The same pair of subjects is retained across the comparison. The proof
concerns the distinction made by external reflection. Hegel next examines the relation between
equality and inequality themselves. -/
theorem aspectsInOneComparison :
    ∀ (A I B : Type) (f : I → A → B) (x y : A), (∃ (i : I), (f i x) = (f i y)) → (∃ (j : I), (f j
      x) ≠ (f j y)) → x ≠ y ∧ (∃ (i j : I), i ≠ j ∧ (f i x) = (f i y) ∧ (f j x) ≠ (f j y)) := by
  intro A I B f x y same unlike
  obtain ⟨i,s⟩ := same
  obtain ⟨j,u⟩ := unlike
  exact ⟨fun e => u (congrArg (f j) e),⟨i,j,fun e => u (e ▸ s),s,u⟩⟩

/-- GW 11, 270–271. Extracting a differing respect from failure of universal agreement uses
classical reasoning. The formula unpacks the principle whose proof Hegel calls for. It does not
assert that all things satisfy it. -/
theorem noTwoThingsCompletelyAlike :
    ∀ (A I B : Type) (f : I → A → B), (∀ (x y : A), x ≠ y → ¬(∀ (i : I), (f i x) = (f i y))) ↔ (∀
      (x y : A), x ≠ y → (∃ (i : I), (f i x) ≠ (f i y))) := by
  intro A I B f
  constructor
  · intro h x y ne
    exact Classical.byContradiction (fun none =>
      h x y ne (fun i => Classical.byContradiction (fun diff => none ⟨i,diff⟩)))
  · intro h x y ne all
    obtain ⟨i,diff⟩ := h x y ne
    exact diff (all i)

/-- GW 11, 271–272. Their agreement is supplied by their shared determination as one thing each.
The difference uses the extra proposition discussed in the anecdote. It is not inferred merely
from there being two. -/
theorem bothThingsAreOneEach :
    ∀ (A I B : Type) (f : I → A → B) (thing : A → Prop) (asOne : I) (one : B) (x y : A), (∀ (z :
      A), (thing z) → (f asOne z) = one) → (thing x) → (thing y) → x ≠ y → (∀ (a b : A), a ≠ b →
      ¬(∀ (i : I), (f i a) = (f i b))) → (∃ (i : I), i ≠ asOne ∧ (f asOne x) = (f asOne y) ∧ (f i
      x) ≠ (f i y)) := by
  intro A I B f thing asOne one x y common tx ty distinct unlike
  have agree := (common x tx).trans (common y ty).symm
  obtain ⟨i,ne⟩ := (noTwoThingsCompletelyAlike A I B f).mp unlike x y distinct
  exact ⟨i,fun h => ne (h.symm ▸ agree),agree,ne⟩

end PhilosophyLean.HegelLogic.Comparison
