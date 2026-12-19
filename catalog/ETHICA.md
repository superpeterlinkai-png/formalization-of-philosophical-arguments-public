# Spinoza · Ethica

[Index](INDEX.md) · [Selected proofs](texts/Spinoza.md) · [Notation and scope](../corpus/ethics/README.md)

[Foundations](#foundations) · [I](#part-i) · [II](#part-ii) · [III](#part-iii) · [IV](#part-iv) · [V](#part-v)

The five parts contain 259 numbered propositions. Each entry links to the Latin heading, the demonstration and a Lean definition. The SPN links open separate arguments about the passage. A citation can refer to a corollary or scholium under the cited number.

## Tests of the displayed formulae

A **target** concludes the displayed formula under the stated hypotheses. A **consequence** uses it to prove a further result. A **countermodel** makes the indicated conclusion false while preserving the premises shown in Lean. [Model scope](../corpus/ethics/README.md#tests-in-the-register)

[IIIad6](#iiiad6) · [Ip6](#ip6) · [Ip14](#ip14) · [IIp7](#iip7) · [IIp40](#iip40) · [IIIp8](#iiip8) · [IIIp17](#iiip17) · [IVp14](#ivp14) · [IVp66](#ivp66) · [Vp21](#vp21) · [Vp23](#vp23) · [Vp34](#vp34)

## Foundations

[Foundations](#foundations) · [I](#part-i) · [II](#part-ii) · [III](#part-iii) · [IV](#part-iv) · [V](#part-v)

Definitions, axioms and postulates, including the physical excursus after IIp13 and the definitions of the affects at the end of Part III. [Numbering](../corpus/ethics/README.md#numbering)

### Id1

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def11) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L803)

~~~text
∀ x, SelfCause(x) ↔ EssenceEntailsBeing(x)
~~~

### Id2

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def11) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L806)

~~~text
∀ x, FiniteInKind(x) ↔ (∃ y, y ≠ x ∧ SameNature(x,y) ∧ CanLimit(y,x))
~~~

### Id3

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def11) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L810)

~~~text
∀ x, Sub(x) ↔ In(x,x) ∧ ConceivedThroughSelf(x)
~~~

### Id4

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def11) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L813)

~~~text
∀ x a, Attr(x,a) ↔ Sub(x) ∧ IntellectPerceivesAsConstitutingEssence(a,x)
~~~

### Id5

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def11) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L817)

~~~text
∀ x, Mode(x) ↔ (∃ y, y ≠ x ∧ In(x,y) ∧ ConceivedThrough(x,y))
~~~

### Id6

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def11) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L821)

~~~text
Sub(God) ∧ AbsolutelyInfinite(God) ∧ InfinitelyManyAttributes(God) ∧ (∀ a, Attr(God,a) →
ExpressesEternalInfiniteEssence(a))
~~~

### Id7

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#exp30) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L826)

~~~text
∀ x, (Free(x) ↔ ExistsByOwnNecessity(x) ∧ SelfDeterminedAlone(x)) ∧ (Compelled(x) ↔
ExternallyDeterminedToBeingAndAction(x))
~~~

### Id8

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#exp30) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L830)

~~~text
∀ x, Eternal(x) ↔ ExistenceFollowsFromDefinitionAlone(x)
~~~

### Ia1

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#exp43) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L833)

~~~text
∀ x, Exists(x) → In(x,x) ∨ (∃ y, y ≠ x ∧ In(x,y))
~~~

### Ia2

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#exp43) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L837)

~~~text
∀ x, ¬(∃ y, y ≠ x ∧ ConceivedThrough(x,y)) → ConceivedThroughSelf(x)
~~~

### Ia3

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#exp43) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L841)

~~~text
∀ x y, (DeterminateCause(x,y) → Necessary(EffectFollows(y))) ∧ (¬(∃ z,
DeterminateCause(z,y)) → ¬Possible(EffectFollows(y)))
~~~

### Ia4

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#exp43) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L846)

~~~text
∀ x y, Causes(x,y) → DependsOn(KnowledgeOf(y),KnowledgeOf(x)) ∧
Involves(KnowledgeOf(y),KnowledgeOf(x))
~~~

### Ia5

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#exp43) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L850)

~~~text
∀ x y, ¬Common(x,y) → ¬ConceivedThrough(x,y) ∧ ¬Involves(ConceptOf(x),ConceptOf(y))
~~~

### Ia6

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#exp43) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L854)

~~~text
∀ i, TrueIdea(i) → AgreesWith(i,ObjectOf(i))
~~~

### Ia7

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#exp43) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L857)

~~~text
∀ x, ConceivableAsAbsent(x) → ¬EssenceEntailsBeing(x)
~~~

### IId1

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def1406) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L860)

~~~text
∀ x, Body(x) ↔ ModeUnder(x,Extension) ∧ DeterminatelyExpressesDivineEssence(x)
~~~

### IId2

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def1406) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L864)

~~~text
∀ x y, BelongsToEssence(x,y) ↔ GivenTogetherNecessarily(x,y) ∧
RemovedTogetherNecessarily(x,y)
~~~

### IId3

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def1406) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L868)

~~~text
∀ i, Idea(i) ↔ (∃ m, Mind(m) ∧ FormsAsThinking(m,i))
~~~

### IId4

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def1406) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L871)

~~~text
∀ i, AdequateIdea(i) ↔ Idea(i) ∧ HasAllIntrinsicMarksOfTruth(i)
~~~

### IId5

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def1406) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L875)

~~~text
∀ x, DurationOf(x) = IndefiniteContinuationOfExistence(x)
~~~

### IId6

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def1406) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L878)

~~~text
Reality = Perfection
~~~

### IId7

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def1406) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L881)

~~~text
∀ x, Singular(x) ↔ FiniteDeterminate(x)
~~~

### IIa1

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#axi1436) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L884)

~~~text
∀ x, Human(x) → ¬EssenceEntailsNecessaryExistence(x)
~~~

### IIa2

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#axi1436) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L887)

~~~text
∀ x, Human(x) → Thinks(x)
~~~

### IIa3

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#axi1436) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L890)

~~~text
∀ m x, (NonIdeationalThoughtOf(m,x) → HasIdeaOf(m,x)) ∧
Possible(IdeaWithoutOtherModes(m,x))
~~~

### IIa4

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#axi1436) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L894)

~~~text
∃ b, Body(b) ∧ PerceivedAsMultiplyAffected(b)
~~~

### IIa5

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#axi1436) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L897)

~~~text
∀ x, Singular(x) ∧ SensedOrPerceivedByUs(x) → Body(x) ∨ ModeUnder(x,Thought)
~~~

### IIpost1

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#pos1955) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L901)

~~~text
∀ b, HumanBody(b) → ComposedOfManyDiverseComplexIndividuals(b)
~~~

### IIpost2

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#pos1955) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L904)

~~~text
∀ b, HumanBody(b) → HasFluidSoftAndHardParts(b)
~~~

### IIpost3

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#pos1955) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L907)

~~~text
∀ b, HumanBody(b) → MultiplyAffectedFromOutside(b) ∧ (∀ x, Component(x,b) →
MultiplyAffectedFromOutside(x))
~~~

### IIpost4

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#pos1955) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L911)

~~~text
∀ b, HumanBody(b) → PreservationNeedsManyRegeneratingBodies(b)
~~~

### IIpost5

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#pos1955) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L914)

~~~text
∀ x y b, RepeatedFluidImpactOnSoftPart(x,y,b) → ChangesSurfaceOf(x,y) ∧
LeavesTraceOn(x,y)
~~~

### IIpost6

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#pos1955) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L918)

~~~text
∀ b, HumanBody(b) → CanMoveAndArrangeExternalBodiesInManyWays(b)
~~~

### IIId1

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def3196) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L921)

~~~text
∀ c e, Causes(c,e) → (AdequateCause(c,e) ↔ ClearlyUnderstoodThrough(e,c)) ∧
(PartialCause(c,e) ↔ ¬ClearlyUnderstoodThroughAlone(e,c))
~~~

### IIId2

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def3196) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L926)

~~~text
∀ x e, EventInOrFrom(e,x) → (ActsIn(x,e) ↔ AdequateCause(x,e)) ∧ (PassiveIn(x,e) ↔
PartialCause(x,e))
~~~

### IIId3

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def3196) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L930)

~~~text
∀ a, Affect(a) ↔ BodilyPowerChangeWithItsIdea(a)
~~~

### IIIpost1

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#pos3211) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L933)

~~~text
∀ b, HumanBody(b) → Possible(PowerRaised(b)) ∧ Possible(PowerLowered(b)) ∧
Possible(AffectedWithoutPowerChange(b))
~~~

### IIIpost2

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#pos3211) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L938)

~~~text
∀ b, HumanBody(b) → Possible(ManyChangesWithRetainedTracesAndImages(b))
~~~

### IVd1

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def5476) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L942)

~~~text
∀ x, Good(x) ↔ CertainlyKnownUsefulToUs(x)
~~~

### IVd2

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def5476) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L945)

~~~text
∀ x, Bad(x) ↔ CertainlyKnownToPreventAttainingAGood(x)
~~~

### IVd3

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def5476) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L948)

~~~text
∀ x, Singular(x) → (ContingentByEssenceAlone(x) ↔ ¬EssenceEntailsBeing(x) ∧
¬EssenceExcludesBeing(x))
~~~

### IVd4

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def5476) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L952)

~~~text
∀ x, Singular(x) → (PossibleRelativeToCauses(x) ↔
UnknownWhetherCausesDeterminedToProduce(x))
~~~

### IVd5

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def5476) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L956)

~~~text
∀ a b, ConflictingAffects(a,b) ↔ Affect(a) ∧ Affect(b) ∧ PullInDifferentDirections(a,b)
~~~

### IVd6

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#210) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L960)

~~~text
∀ a, TemporallyQualifiedAffect(a) ↔ Affect(a) ∧ RelatedToPastPresentOrFutureImage(a)
~~~

### IVd7

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#210) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L964)

~~~text
∀ x, EndForWhichWeAct(x) → IsDesire(x)
~~~

### IVd8

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#210) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L967)

~~~text
∀ m, Human(m) → VirtueOf(m) = PowerOfActingFromOwnNature(m)
~~~

### IVa1

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#210) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L970)

~~~text
∀ x, Singular(x) → (∃ y, Singular(y) ∧ Stronger(y,x) ∧ Possible(Destroys(y,x)))
~~~

### Va1

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#axi7707) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L974)

~~~text
∀ x a b, OpposedActionsIn(a,b,x) → Necessary(ChangeUntilOppositionCeases(a,b,x))
~~~

### Va2

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#axi7707) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L978)

~~~text
∀ x y, Causes(x,y) ∧ ExplainsEssence(x,y) → DefinesPowerOf(PowerOf(x),y)
~~~

### IIIad1

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#190) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L982)

~~~text
∀ a, IsDesire(a) ↔ HumanEssenceDeterminedToActionByAffection(a)
~~~

### IIIad2

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#191) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L985)

~~~text
∀ a, IsJoy(a) ↔ TransitionToGreaterPerfection(a)
~~~

### IIIad3

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#191) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L988)

~~~text
∀ a, IsSadness(a) ↔ TransitionToLesserPerfection(a)
~~~

### IIIad4

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#191) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L991)

~~~text
∀ a, Wonder(a) ↔ FixedImageWithoutAssociations(a)
~~~

### IIIad5

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#192) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L994)

~~~text
∀ a, Contempt(a) ↔ ImaginesAbsencesMoreThanPresences(a)
~~~

### IIIad6

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#192) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L997)

~~~text
∀ a, IsLove(a) ↔ IsJoy(a) ∧ WithIdeaOfExternalCause(a)
~~~

**Consequence** · [Love as transition with an idea of the cause](../corpus/ethics/Bridges.lean#L88)

### IIIad7

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#193) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1000)

~~~text
∀ a, IsHate(a) ↔ IsSadness(a) ∧ WithIdeaOfExternalCause(a)
~~~

### IIIad8

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#193) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1004)

~~~text
∀ a, Inclination(a) ↔ IsJoy(a) ∧ WithIdeaOfAccidentalCause(a)
~~~

### IIIad9

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#193) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1008)

~~~text
∀ a, Aversion(a) ↔ IsSadness(a) ∧ WithIdeaOfAccidentalCause(a)
~~~

### IIIad10

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#193) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1012)

~~~text
∀ a, Devotion(a) ↔ IsLove(a) ∧ DirectedToAdmiredPerson(a)
~~~

### IIIad11

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#193) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1016)

~~~text
∀ a, Derision(a) ↔ IsJoy(a) ∧ FromImaginedContemptibleFeatureOfHatedObject(a)
~~~

### IIIad12

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#194) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1020)

~~~text
∀ a, IsHope(a) ↔ IsJoy(a) ∧ Inconstant(a) ∧ FromDoubtfulPastOrFuture(a)
~~~

### IIIad13

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#194) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1024)

~~~text
∀ a, IsFear(a) ↔ IsSadness(a) ∧ Inconstant(a) ∧ FromDoubtfulPastOrFuture(a)
~~~

### IIIad14

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#194) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1028)

~~~text
∀ a, Confidence(a) ↔ IsJoy(a) ∧ FromPastOrFutureWithDoubtRemoved(a)
~~~

### IIIad15

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#194) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1032)

~~~text
∀ a, Despair(a) ↔ IsSadness(a) ∧ FromPastOrFutureWithDoubtRemoved(a)
~~~

### IIIad16

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#195) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1036)

~~~text
∀ a, Gaudium(a) ↔ IsJoy(a) ∧ WithIdeaOfUnexpectedPast(a)
~~~

### IIIad17

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#195) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1039)

~~~text
∀ a, Remorse(a) ↔ IsSadness(a) ∧ WithIdeaOfUnexpectedPast(a)
~~~

### IIIad18

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#195) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1043)

~~~text
∀ a, IsPity(a) ↔ IsSadness(a) ∧ WithIdeaOfHarmToSimilarOther(a)
~~~

### IIIad19

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#195) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1047)

~~~text
∀ a, IsFavour(a) ↔ IsLove(a) ∧ DirectedToSomeoneBenefitingAnother(a)
~~~

### IIIad20

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#195) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1051)

~~~text
∀ a, Indignation(a) ↔ IsHate(a) ∧ DirectedToSomeoneHarmingAnother(a)
~~~

### IIIad21

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#195) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1055)

~~~text
∀ a, OverestimationAffect(a) ↔ OvervaluesAnotherFromLove(a)
~~~

### IIIad22

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#195) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1058)

~~~text
∀ a, UnderestimationAffect(a) ↔ UndervaluesAnotherFromHate(a)
~~~

### IIIad23

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#196) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1061)

~~~text
∀ a, Envy(a) ↔ IsHate(a) ∧ SadAtOthersSuccessAndGladAtMisfortune(a)
~~~

### IIIad24

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#196) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1065)

~~~text
∀ a, Compassion(a) ↔ IsLove(a) ∧ GladAtOthersSuccessAndSadAtMisfortune(a)
~~~

### IIIad25

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#196) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1069)

~~~text
∀ a, SelfContentment(a) ↔ IsJoy(a) ∧ FromContemplatingSelfAndPower(a)
~~~

### IIIad26

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#196) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1073)

~~~text
∀ a, IsHumility(a) ↔ IsSadness(a) ∧ FromContemplatingOwnWeakness(a)
~~~

### IIIad27

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#197) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1077)

~~~text
∀ a, IsRepentance(a) ↔ IsSadness(a) ∧ WithIdeaOfOwnActBelievedFree(a)
~~~

### IIIad28

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#197) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1081)

~~~text
∀ a, IsPride(a) ↔ OvervaluesSelfFromSelfLove(a)
~~~

### IIIad29

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#198) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1084)

~~~text
∀ a, SelfAbasement(a) ↔ UndervaluesSelfFromSadness(a)
~~~

### IIIad30

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#199) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1087)

~~~text
∀ a, IsGlory(a) ↔ IsJoy(a) ∧ FromOwnActImaginedPraised(a)
~~~

### IIIad31

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#199) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1091)

~~~text
∀ a, Shame(a) ↔ IsSadness(a) ∧ FromOwnActImaginedBlamed(a)
~~~

### IIIad32

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#199) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1095)

~~~text
∀ a, Longing(a) ↔ IsDesire(a) ∧ SustainedByMemoryAndCheckedByOtherMemories(a)
~~~

### IIIad33

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#200) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1099)

~~~text
∀ a, Emulation(a) ↔ IsDesire(a) ∧ FromImaginingTheSameDesireInOthers(a)
~~~

### IIIad34

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#200) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1103)

~~~text
∀ a, Gratitude(a) ↔ DesireOrEndeavourToReturnLovingBenefit(a)
~~~

### IIIad35

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#200) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1106)

~~~text
∀ a, Benevolence(a) ↔ IsDesire(a) ∧ ToBenefitPersonPitied(a)
~~~

### IIIad36

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#200) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1110)

~~~text
∀ a, Anger(a) ↔ IsDesire(a) ∧ FromHateToHarmHatedPerson(a)
~~~

### IIIad37

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#201) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1114)

~~~text
∀ a, Revenge(a) ↔ IsDesire(a) ∧ ToHarmInReturnFromReciprocalHate(a)
~~~

### IIIad38

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#201) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1118)

~~~text
∀ a, Cruelty(a) ↔ IsDesire(a) ∧ ToHarmOneLovedOrPitied(a)
~~~

### IIIad39

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#201) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1122)

~~~text
∀ a, Timidity(a) ↔ IsDesire(a) ∧ ToAvoidGreaterFearedEvilByLesser(a)
~~~

### IIIad40

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#201) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1126)

~~~text
∀ a, Daring(a) ↔ IsDesire(a) ∧ ToActDespiteDangerFearedByPeers(a)
~~~

### IIIad41

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#201) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1130)

~~~text
∀ a, Cowardice(a) ↔ DesireCheckedByFearOfDangerPeersFace(a)
~~~

### IIIad42

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#201) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1133)

~~~text
∀ a, Consternation(a) ↔ AvoidanceCheckedByWonderAtFearedEvil(a)
~~~

### IIIad43

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#202) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1136)

~~~text
∀ a, Courtesy(a) ↔ IsDesire(a) ∧ ToPleaseAndAvoidDispleasingOthers(a)
~~~

### IIIad44

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#202) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1140)

~~~text
∀ a, Ambition(a) ↔ ImmoderateDesireForGlory(a)
~~~

### IIIad45

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#202) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1143)

~~~text
∀ a, Gluttony(a) ↔ ImmoderateDesireOrLoveOfFeasting(a)
~~~

### IIIad46

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#202) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1146)

~~~text
∀ a, Drunkenness(a) ↔ ImmoderateDesireAndLoveOfDrinking(a)
~~~

### IIIad47

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#202) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1149)

~~~text
∀ a, Avarice(a) ↔ ImmoderateDesireAndLoveOfWealth(a)
~~~

### IIIad48

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#202) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1152)

~~~text
∀ a, Lust(a) ↔ DesireAndLoveOfBodilyUnion(a)
~~~

### IIIgd1

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#203) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1155)

~~~text
∀ a, Passion(a) ↔ ConfusedIdeaAffirmingChangedBodilyForce(a) ∧
DeterminesThoughtInOneDirection(a)
~~~

### IIphys1

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#axi1817) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1159)

~~~text
∀ x, Body(x) → Moving(x) ∨ AtRest(x)
~~~

### IIphys2

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#axi1818) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1162)

~~~text
∀ x, Body(x) → AdmitsVariationInSpeed(x)
~~~

### IIphys3

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#axi1863) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1165)

~~~text
∀ x y, ExternalAffectionBy(x,y) → DependsOnBothNatures(x,y)
~~~

### IIphys4

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#axi1869) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1168)

~~~text
∀ x y, Moving(x) ∧ AtRest(y) ∧ StrikesWithoutDisplacing(x,y) → Rebounds(x) ∧
EqualAnglesOfIncidenceAndReflection(x,y)
~~~

### IIphys5

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#axi1886) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1172)

~~~text
∀ x y, LargerContactSurfaces(x,y) → HarderToRearrange(x,y)
~~~

### IIind1

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#axi1869) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1175)

~~~text
∀ x, CompositeIndividual(x) ↔ ConstrainedTogether(x) ∨ CommunicateMotionInFixedRatio(x)
~~~

### IIlem1

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#lem1820) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1179)

~~~text
∀ x y, DifferentBodies(x,y) → DistinguishedByMotionRestOrSpeed(x,y) ∧
¬DistinguishedBySubstance(x,y)
~~~

### IIlem2

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#lem1827) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1183)

~~~text
∀ x y, Body(x) ∧ Body(y) → Common(x,y)
~~~

### IIlem3

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#lem1832) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1186)

~~~text
∀ x, Body(x) ∧ (Moving(x) ∨ AtRest(x)) → (∃ y, Body(y) ∧ y ≠ x ∧
DeterminesMotionOrRest(y,x))
~~~

### IIlem4

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#lem1895) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1190)

~~~text
∀ x, ReplacedByEquallyManyLikeParts(x) → RetainsNatureAndForm(x)
~~~

### IIlem5

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#lem1906) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1193)

~~~text
∀ x, PartsResizedPreservingMotionRestRatio(x) → RetainsNatureAndForm(x)
~~~

### IIlem6

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#lem1914) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1197)

~~~text
∀ x, PartsRedirectedPreservingCommunication(x) → RetainsNatureAndForm(x)
~~~

### IIlem7

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#lem1923) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1201)

~~~text
∀ x, WholeMotionVariesWithPartsAndRelationsPreserved(x) → RetainsNatureAndForm(x)
~~~

## Part I

*De Deo*

[Foundations](#foundations) · [I](#part-i) · [II](#part-ii) · [III](#part-iii) · [IV](#part-iv) · [V](#part-v)

[Ip1](#ip1) · [Ip2](#ip2) · [Ip3](#ip3) · [Ip4](#ip4) · [Ip5](#ip5) · [Ip6](#ip6) · [Ip7](#ip7) · [Ip8](#ip8) · [Ip9](#ip9) · [Ip10](#ip10)

[Ip11](#ip11) · [Ip12](#ip12) · [Ip13](#ip13) · [Ip14](#ip14) · [Ip15](#ip15) · [Ip16](#ip16) · [Ip17](#ip17) · [Ip18](#ip18) · [Ip19](#ip19) · [Ip20](#ip20)

[Ip21](#ip21) · [Ip22](#ip22) · [Ip23](#ip23) · [Ip24](#ip24) · [Ip25](#ip25) · [Ip26](#ip26) · [Ip27](#ip27) · [Ip28](#ip28) · [Ip29](#ip29) · [Ip30](#ip30)

[Ip31](#ip31) · [Ip32](#ip32) · [Ip33](#ip33) · [Ip34](#ip34) · [Ip35](#ip35) · [Ip36](#ip36)

### Ip1

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit60) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem61) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1205)

Selected references  [Id3](#id3) · [Id5](#id5)

Related tests  [SPN-001](texts/Spinoza.md#spn-001)

~~~text
∀ x y, Sub(x) ∧ ModeOf(y,x) → PriorByNature(x,y)
~~~

### Ip2

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit62) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem63) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1208)

Selected references  [Id3](#id3)

Related tests  [SPN-002](texts/Spinoza.md#spn-002)

~~~text
∀ x y, Sub(x) ∧ Sub(y) ∧ DisjointAttrs(x,y) → ¬Common(x,y)
~~~

### Ip3

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit67) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem68) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1212)

Selected references  [Ia5](#ia5) · [Ia4](#ia4)

Related tests  [SPN-003](texts/Spinoza.md#spn-003)

~~~text
∀ x y, ¬Common(x,y) → ¬Possible(Causes(x,y))
~~~

### Ip4

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit72) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem74) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1215)

Selected references  [Ia1](#ia1) · [Id3](#id3) · [Id5](#id5) · [Id4](#id4)

Related tests  [SPN-004](texts/Spinoza.md#spn-004) · [SPN-005](texts/Spinoza.md#spn-005)

~~~text
∀ x y, x ≠ y → DiffByAttr(x,y) ∨ DiffByMode(x,y)
~~~

### Ip5

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit84) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem86) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1218)

Selected references  [Ip4](#ip4) · [Ip1](#ip1) · [Id3](#id3) · [Ia6](#ia6)

Related tests  [SPN-006](texts/Spinoza.md#spn-006) · [SPN-021](texts/Spinoza.md#spn-021) · [SPN-022](texts/Spinoza.md#spn-022) · [SPN-023](texts/Spinoza.md#spn-023)

~~~text
¬Possible(∃ x y a, Sub(x) ∧ Sub(y) ∧ x ≠ y ∧ Attr(x,a) ∧ Attr(y,a))
~~~

### Ip6

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit96) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem97) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1222)

Selected references  [Ip5](#ip5) · [Ip2](#ip2) · [Ip3](#ip3)

Related tests  [SPN-007](texts/Spinoza.md#spn-007) · [SPN-008](texts/Spinoza.md#spn-008)

~~~text
∀ x y, Sub(x) ∧ Sub(y) ∧ x ≠ y → ¬Possible(Produces(y,x))
~~~

**Target** · [Non-production of substances](../corpus/ethics/Bridges.lean#L13)

### Ip7

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit113) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem114) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1226)

Selected references  [Ip6](#ip6) · [Id1](#id1)

Related tests  [SPN-009](texts/Spinoza.md#spn-009) · [SPN-010](texts/Spinoza.md#spn-010)

~~~text
∀ x, Sub(x) → EssenceEntailsBeing(x)
~~~

### Ip8

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit119) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem120) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1229)

Selected references  [Ip5](#ip5) · [Ip7](#ip7) · [Id2](#id2)

Related tests  [SPN-011](texts/Spinoza.md#spn-011)

~~~text
∀ x, Sub(x) → Necessary(Infinite(x))
~~~

### Ip9

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit216) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem217) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1232)

Selected references  [Id4](#id4)

Related tests  [SPN-012](texts/Spinoza.md#spn-012)

~~~text
∀ x y, MoreReality(x,y) → MoreAttributes(x,y)
~~~

### Ip10

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit219) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem220) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1235)

Selected references  [Id4](#id4) · [Id3](#id3)

Related tests  [SPN-013](texts/Spinoza.md#spn-013)

~~~text
∀ x a, Sub(x) ∧ Attr(x,a) → Necessary(ConceivedThroughSelf(a))
~~~

### Ip11

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit248) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem250) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1239)

Selected references  [Ia7](#ia7) · [Ip7](#ip7) · [Id6](#id6) · [Ip2](#ip2) · [Ia1](#ia1)

Related tests  [SPN-014](texts/Spinoza.md#spn-014)

~~~text
Necessary(Exists(God))
~~~

### Ip12

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit341) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem343) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1242)

Selected references  [Ip8](#ip8) · [Ip6](#ip6) · [Ip5](#ip5) · [Ip2](#ip2) · [Id4](#id4) · [Ip10](#ip10) · [Ip7](#ip7)

Related tests  [SPN-015](texts/Spinoza.md#spn-015)

~~~text
∀ x a, Sub(x) ∧ Attr(x,a) → ¬TrulyConceivable(EntailsDivisibility(a,x))
~~~

### Ip13

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit358) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem359) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1246)

Selected references  [Ip5](#ip5) · [Ip11](#ip11)

Related tests  [SPN-016](texts/Spinoza.md#spn-016)

~~~text
∀ x, Sub(x) ∧ AbsolutelyInfinite(x) → Indivisible(x)
~~~

### Ip14

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit375) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem376) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1249)

Selected references  [Id6](#id6) · [Ip11](#ip11) · [Ip5](#ip5)

Related tests  [SPN-017](texts/Spinoza.md#spn-017) · [SPN-018](texts/Spinoza.md#spn-018)

~~~text
∀ x, Sub(x) ∧ (Exists(x) ∨ Conceivable(x)) → x = God
~~~

**Target** · [Uniqueness from unrestricted coverage](../corpus/ethics/Bridges.lean#L31)

**Target** · [Existence and conceivability treated separately](../corpus/ethics/Bridges.lean#L47)

**Countermodel** · [Infinitely many attributes with one omitted](../corpus/ethics/Models.lean#L41)

### Ip15

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit394) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem395) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1253)

Selected references  [Ip14](#ip14) · [Id3](#id3) · [Id5](#id5) · [Ia1](#ia1)

Related tests  [SPN-019](texts/Spinoza.md#spn-019) · [SPN-020](texts/Spinoza.md#spn-020) · [SPN-024](texts/Spinoza.md#spn-024)

~~~text
∀ x, (Exists(x) → In(x,God)) ∧ ¬Possible(BeingWithout(x,God) ∨ ConceivedWithout(x,God))
~~~

### Ip16

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit542) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem544) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1258)

Selected references  [Id6](#id6)

Related tests  [SPN-025](texts/Spinoza.md#spn-025) · [SPN-026](texts/Spinoza.md#spn-026)

~~~text
∀ x, WithinInfiniteIntellect(x) → Necessary(FollowsFromNature(x,God))
~~~

### Ip17

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit563) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem564) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1262)

Selected references  [Ip16](#ip16) · [Ip15](#ip15)

Related tests  [SPN-027](texts/Spinoza.md#spn-027)

~~~text
ActsFromOwnLawsAlone(God) ∧ ¬(∃ x, Compels(x,God))
~~~

### Ip18

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit665) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem668) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1266)

Selected references  [Ip15](#ip15) · [Ip16](#ip16) · [Ip14](#ip14) · [Id3](#id3)

Related tests  [SPN-028](texts/Spinoza.md#spn-028)

~~~text
∀ x, Exists(x) → ImmanentCause(God,x) ∧ ¬TransientCause(God,x)
~~~

### Ip19

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit676) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem677) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1270)

Selected references  [Id6](#id6) · [Ip11](#ip11) · [Ip7](#ip7) · [Id8](#id8) · [Id4](#id4)

Related tests  [SPN-029](texts/Spinoza.md#spn-029)

~~~text
∀ a, Eternal(God) ∧ (Attr(God,a) → Eternal(a))
~~~

### Ip20

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit695) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem696) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1274)

Selected references  [Ip19](#ip19) · [Id8](#id8) · [Id4](#id4)

Related tests  [SPN-030](texts/Spinoza.md#spn-030)

~~~text
ExistenceOf(God) = EssenceOf(God)
~~~

### Ip21

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit712) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem715) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1277)

Selected references  [Ip11](#ip11) · [Id2](#id2) · [Ip20](#ip20)

Related tests  [SPN-031](texts/Spinoza.md#spn-031)

~~~text
∀ a x, Attr(God,a) ∧ FollowsAbsolutely(x,a) → EternalThrough(x,a) ∧ InfiniteThrough(x,a)
~~~

### Ip22

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit758) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem761) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1281)

Selected references  [Ip21](#ip21)

Related tests  [SPN-032](texts/Spinoza.md#spn-032)

~~~text
∀ a m x, Attr(God,a) ∧ ModifiedBy(a,m) ∧ NecessaryInfiniteVia(m,a) ∧
FollowsViaModification(x,a,m) → NecessaryInfiniteVia(x,a)
~~~

### Ip23

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit764) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem768) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1286)

Selected references  [Id5](#id5) · [Ip15](#ip15) · [Id8](#id8) · [Id6](#id6) · [Ip19](#ip19) · [Ip21](#ip21) · [Ip22](#ip22)

Related tests  [SPN-033](texts/Spinoza.md#spn-033)

~~~text
∀ x, Mode(x) ∧ NecessaryInfinite(x) → Necessary(∃ a, Attr(God,a) ∧
(FollowsAbsolutely(x,a) ∨ (∃ m, NecessaryInfiniteVia(m,a) ∧
FollowsViaModification(x,a,m))))
~~~

### Ip24

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit784) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem785) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1291)

Selected references  [Id1](#id1)

Related tests  [SPN-034](texts/Spinoza.md#spn-034)

~~~text
∀ x, Produces(God,x) → ¬EssenceEntailsBeing(x)
~~~

### Ip25

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit798) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem799) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1294)

Selected references  [Ia4](#ia4) · [Ip15](#ip15)

Related tests  [SPN-035](texts/Spinoza.md#spn-035) · [SPN-036](texts/Spinoza.md#spn-036)

~~~text
∀ x, Thing(x) → Efficient(God,ExistenceOf(x)) ∧ Efficient(God,EssenceOf(x))
~~~

### Ip26

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit814) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem817) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1298)

Selected references  [Ip25](#ip25) · [Ip16](#ip16)

Related tests  [SPN-037](texts/Spinoza.md#spn-037)

~~~text
∀ x a, (DeterminedTo(x,a) → Necessary(Determines(God,x,a))) ∧ (¬Determines(God,x,a) →
¬Possible(Determines(x,x,a)))
~~~

### Ip27

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit826) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem828) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1303)

Selected references  [Ia3](#ia3)

Related tests  [SPN-038](texts/Spinoza.md#spn-038)

~~~text
∀ x a, Determines(God,x,a) → ¬Possible(SelfUndoesDetermination(x,a))
~~~

### Ip28

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit831) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem839) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1307)

Selected references  [Ip26](#ip26) · [Ip24](#ip24) · [Ip21](#ip21) · [Ia1](#ia1) · [Id3](#id3) · [Id5](#id5) · [Ip25](#ip25) · [Ip22](#ip22)

Related tests  [SPN-039](texts/Spinoza.md#spn-039) · [SPN-040](texts/Spinoza.md#spn-040) · [SPN-041](texts/Spinoza.md#spn-041)

~~~text
∀ x, FiniteDeterminate(x) ∧ (Exists(x) ∨ DeterminedToAct(x)) → (∃ y, y ≠ x ∧
FiniteDeterminate(y) ∧ Exists(y) ∧ DeterminesBeingAndAction(y,x))
~~~

### Ip29

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit880) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem882) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1312)

Selected references  [Ip15](#ip15) · [Ip11](#ip11) · [Ip16](#ip16) · [Ip21](#ip21) · [Ip27](#ip27) · [Ip24](#ip24) · [Ip26](#ip26)

Related tests  [SPN-042](texts/Spinoza.md#spn-042)

~~~text
∀ x, Thing(x) → ¬Contingent(x) ∧ DeterminedByDivineNecessity(x)
~~~

### Ip30

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit916) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem918) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1316)

Selected references  [Ia6](#ia6) · [Ip14](#ip14) · [Ip15](#ip15)

Related tests  [SPN-043](texts/Spinoza.md#spn-043)

~~~text
∀ i x, ActualIntellect(i) → ComprehendsDivineAttributesAndModes(i) ∧ (Understands(i,x) →
Attr(God,x) ∨ ModeOf(x,God))
~~~

### Ip31

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit928) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem933) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1321)

Selected references  [Id5](#id5) · [Ip15](#ip15) · [Id6](#id6) · [Ip29](#ip29)

Related tests  [SPN-044](texts/Spinoza.md#spn-044)

~~~text
∀ x, (ActualIntellect(x) ∨ Will(x) ∨ IsDesire(x) ∨ Love(x)) → NaturaNaturata(x) ∧
¬NaturaNaturans(x)
~~~

### Ip32

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit951) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem952) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1325)

Selected references  [Ip28](#ip28) · [Ip23](#ip23) · [Id7](#id7)

Related tests  [SPN-045](texts/Spinoza.md#spn-045)

~~~text
∀ x, Will(x) → ¬FreeCause(x) ∧ NecessaryCause(x)
~~~

### Ip33

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit984) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem985) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1328)

Selected references  [Ip16](#ip16) · [Ip29](#ip29) · [Ip11](#ip11) · [Ip14](#ip14)

Related tests  [SPN-046](texts/Spinoza.md#spn-046) · [SPN-047](texts/Spinoza.md#spn-047)

~~~text
¬Possible(OtherProductionByGod ∨ OtherOrderOfProduction)
~~~

### Ip34

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1110) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1113) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1332)

Selected references  [Ip11](#ip11) · [Ip16](#ip16)

Related tests  [SPN-048](texts/Spinoza.md#spn-048)

~~~text
PowerOf(God) = EssenceOf(God)
~~~

### Ip35

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1118) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1119) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1335)

Selected references  [Ip34](#ip34)

Related tests  [SPN-049](texts/Spinoza.md#spn-049)

~~~text
∀ x, ConceivedInDivinePower(x) → Necessary(Exists(x))
~~~

### Ip36

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1123) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1124) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1339)

Selected references  [Ip25](#ip25) · [Ip34](#ip34) · [Ip16](#ip16)

Related tests  [SPN-050](texts/Spinoza.md#spn-050)

~~~text
∀ x, Exists(x) → (∃ y, EffectOfNature(y,x))
~~~

## Part II

*De natura et origine mentis*

[Foundations](#foundations) · [I](#part-i) · [II](#part-ii) · [III](#part-iii) · [IV](#part-iv) · [V](#part-v)

[IIp1](#iip1) · [IIp2](#iip2) · [IIp3](#iip3) · [IIp4](#iip4) · [IIp5](#iip5) · [IIp6](#iip6) · [IIp7](#iip7) · [IIp8](#iip8) · [IIp9](#iip9) · [IIp10](#iip10)

[IIp11](#iip11) · [IIp12](#iip12) · [IIp13](#iip13) · [IIp14](#iip14) · [IIp15](#iip15) · [IIp16](#iip16) · [IIp17](#iip17) · [IIp18](#iip18) · [IIp19](#iip19) · [IIp20](#iip20)

[IIp21](#iip21) · [IIp22](#iip22) · [IIp23](#iip23) · [IIp24](#iip24) · [IIp25](#iip25) · [IIp26](#iip26) · [IIp27](#iip27) · [IIp28](#iip28) · [IIp29](#iip29) · [IIp30](#iip30)

[IIp31](#iip31) · [IIp32](#iip32) · [IIp33](#iip33) · [IIp34](#iip34) · [IIp35](#iip35) · [IIp36](#iip36) · [IIp37](#iip37) · [IIp38](#iip38) · [IIp39](#iip39) · [IIp40](#iip40)

[IIp41](#iip41) · [IIp42](#iip42) · [IIp43](#iip43) · [IIp44](#iip44) · [IIp45](#iip45) · [IIp46](#iip46) · [IIp47](#iip47) · [IIp48](#iip48) · [IIp49](#iip49)

### IIp1

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1450) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1451) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1342)

Selected references  [Ip25](#ip25) · [Id5](#id5) · [Id6](#id6)

Related tests  [SPN-053](texts/Spinoza.md#spn-053)

~~~text
Attr(God,Thought)
~~~

### IIp2

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1468) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1471) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1345)

Selected references  [IIp1](#iip1)

Related tests  [SPN-054](texts/Spinoza.md#spn-054)

~~~text
Attr(God,Extension)
~~~

### IIp3

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1473) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1475) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1348)

Selected references  [IIp1](#iip1) · [Ip16](#ip16) · [Ip35](#ip35) · [Ip15](#ip15)

~~~text
Necessary(∃ i, IdeaInGod(i) ∧ Represents(i,EssenceOf(God)) ∧ (∀ x,
NecessaryConsequenceOfGod(x) → Represents(i,x)))
~~~

### IIp4

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1509) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1510) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1353)

Selected references  [Ip30](#ip30) · [Ip14](#ip14)

~~~text
∀ i j, InfiniteIdeaOfGod(i) ∧ InfiniteIdeaOfGod(j) → i = j
~~~

### IIp5

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1516) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1521) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1356)

Selected references  [IIp3](#iip3) · [Ip25](#ip25) · [Ip10](#ip10) · [Ia4](#ia4)

~~~text
∀ i a, Idea(i) → FormalCauseUnder(i,God,Thought) ∧ (FormalCauseUnder(i,God,a) → a =
Thought) ∧ ¬Efficient(ObjectOf(i),FormalBeing(i))
~~~

### IIp6

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1538) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1541) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1361)

Selected references  [Ip10](#ip10) · [Ia4](#ia4)

Related tests  [SPN-055](texts/Spinoza.md#spn-055)

~~~text
∀ x a b, ModeUnder(x,a) → FormalCauseUnder(x,God,a) ∧ (FormalCauseUnder(x,God,b) → b =
a)
~~~

### IIp7

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1553) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1554) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1365)

Selected references  [Ia4](#ia4)

Related tests  [SPN-056](texts/Spinoza.md#spn-056) · [SPN-057](texts/Spinoza.md#spn-057)

~~~text
OrderAndConnection(Ideas) = OrderAndConnection(Things)
~~~

**Target** · [From causal dependence to identity of orders](../corpus/ethics/Bridges.lean#L64)

**Countermodel** · [A dependence with no corresponding causal edge](../corpus/ethics/Models.lean#L83)

### IIp8

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1593) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1598) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1368)

Selected references  [IIp7](#iip7)

~~~text
∀ x, Singular(x) ∧ ¬Exists(x) →
ContainmentCorresponds(IdeaOf(x),InfiniteIdea,FormalEssence(x),DivineAttributes)
~~~

### IIp9

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1624) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1630) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1373)

Selected references  [IIp8](#iip8) · [IIp6](#iip6) · [Ip28](#ip28) · [IIp7](#iip7)

~~~text
∀ x, Singular(x) ∧ Exists(x) → RegressOfIdeaCauses(IdeaOf(x)) ∧ (∃ y, Singular(y) ∧
Exists(y) ∧ OtherDeterminingIdea(IdeaOf(y),IdeaOf(x)) ∧
CauseAsModified(God,IdeaOf(x),IdeaOf(y)))
~~~

### IIp10

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1655) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1657) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1379)

Selected references  [Ip7](#ip7) · [IId2](#iid2) · [IIa1](#iia1)

Related tests  [SPN-058](texts/Spinoza.md#spn-058) · [SPN-059](texts/Spinoza.md#spn-059)

~~~text
∀ x, Human(x) → ¬SubstantialBeingEssentialTo(x)
~~~

### IIp11

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1712) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1714) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1382)

Selected references  [IIp10](#iip10) · [IIa2](#iia2) · [IIa3](#iia3) · [IIp8](#iip8) · [Ip21](#ip21) · [Ip22](#ip22) · [IIa1](#iia1)

Related tests  [SPN-060](texts/Spinoza.md#spn-060)

~~~text
∀ m, HumanMind(m) → (∃ x, Singular(x) ∧ Exists(x) ∧ FirstConstituent(m) = IdeaOf(x))
~~~

### IIp12

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1745) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1751) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1386)

Selected references  [IIp9](#iip9) · [IIp11](#iip11)

~~~text
∀ m e, HumanMind(m) ∧ HappensIn(e,ObjectOf(m)) → Necessary(Perceives(m,e))
~~~

### IIp13

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1764) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1766) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1390)

Selected references  [IIp9](#iip9) · [IIp11](#iip11) · [IIa4](#iia4) · [Ip36](#ip36) · [IIp12](#iip12) · [IIa5](#iia5)

Related tests  [SPN-061](texts/Spinoza.md#spn-061)

~~~text
∀ m, HumanMind(m) → ObjectOf(m) = BodyOf(m) ∧ Exists(BodyOf(m)) ∧
ModeUnder(BodyOf(m),Extension)
~~~

### IIp14

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1971) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1973) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1394)

Selected references  [IIp12](#iip12) · [IIp13](#iip13) · [IIpost3](#iipost3) · [IIpost6](#iipost6)

~~~text
∀ m n, HumanMind(m) → ManyPerceptionsPossible(m) ∧ (HumanMind(n) ∧
MoreDispositions(BodyOf(m),BodyOf(n)) → GreaterPerceptiveCapacity(m,n))
~~~

### IIp15

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1981) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1983) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1399)

Selected references  [IIp13](#iip13) · [IIp8](#iip8) · [IIp7](#iip7) · [IIpost1](#iipost1)

~~~text
∀ m, HumanMind(m) → ¬Simple(m) ∧ ComposedOfManyIdeas(m)
~~~

### IIp16

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1991) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1996) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1403)

Selected references  [Ia4](#ia4) · [IIp13](#iip13) · [IIphys3](#iiphys3)

Related tests  [SPN-062](texts/Spinoza.md#spn-062)

~~~text
∀ e b x, ExternalAffection(e,b,x) → Involves(IdeaOf(e),NatureOf(b)) ∧
Involves(IdeaOf(e),NatureOf(x))
~~~

### IIp17

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2010) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2015) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1407)

Selected references  [IIp12](#iip12) · [IIp16](#iip16)

~~~text
∀ m e x, HumanMind(m) ∧ ExternalAffection(e,BodyOf(m),x) →
PresentedUntilExclusion(m,x,e)
~~~

### IIp18

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2083) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2086) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1411)

Selected references  [IIp17](#iip17)

Related tests  [SPN-063](texts/Spinoza.md#spn-063)

~~~text
∀ m x y, OnceAffectedTogether(BodyOf(m),x,y) ∧ LaterImagines(m,x) →
ImmediatelyRecalls(m,y)
~~~

### IIp19

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2128) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2132) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1415)

Selected references  [IIp13](#iip13) · [IIp9](#iip9) · [IIp7](#iip7) · [IIp11](#iip11) · [IIp12](#iip12) · [IIp16](#iip16) · [IIp17](#iip17) · [IIpost4](#iipost4)

~~~text
∀ m, HumanMind(m) ∧ (Knows(m,BodyOf(m)) ∨ KnowsExistence(m,BodyOf(m))) →
ViaAffectionIdeas(m,BodyOf(m))
~~~

### IIp20

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2152) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2155) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1419)

Selected references  [IIp1](#iip1) · [IIp3](#iip3) · [IIp11](#iip11) · [IIp9](#iip9) · [IIp7](#iip7)

~~~text
∀ m, HumanMind(m) → IdeaInGod(IdeaOf(m)) ∧
SameDerivationInGod(IdeaOf(m),IdeaOf(BodyOf(m)))
~~~

### IIp21

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2167) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2168) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1423)

Selected references  [IIp12](#iip12) · [IIp13](#iip13)

~~~text
∀ m, HumanMind(m) → SameUnion(IdeaOf(m),m,m,BodyOf(m))
~~~

### IIp22

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2188) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2189) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1427)

Selected references  [IIp12](#iip12) · [IIp11](#iip11) · [IIp21](#iip21) · [IIp20](#iip20)

~~~text
∀ m e, HumanMind(m) ∧ BodilyAffectionOf(e,m) → Perceives(m,e) ∧ Perceives(m,IdeaOf(e))
~~~

### IIp23

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2202) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2203) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1431)

Selected references  [IIp20](#iip20) · [IIp19](#iip19) · [IIp11](#iip11) · [IIp16](#iip16) · [IIp13](#iip13) · [IIp22](#iip22)

Related tests  [SPN-064](texts/Spinoza.md#spn-064)

~~~text
∀ m, HumanMind(m) ∧ Knows(m,m) → PerceivesIdeasOfBodilyAffections(m)
~~~

### IIp24

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2221) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2223) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1435)

Selected references  [IIp3](#iip3) · [IIp9](#iip9) · [IIp7](#iip7) · [IIp13](#iip13) · [IIp11](#iip11) · [IIind1](#iiind1) · [IIpost1](#iipost1) · [IIlem4](#iilem4) · [IIphys3](#iiphys3)

~~~text
∀ m x, HumanMind(m) ∧ Component(x,BodyOf(m)) → ¬AdequateKnowledge(m,x)
~~~

### IIp25

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2248) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2250) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1439)

Selected references  [IIp16](#iip16) · [IIp9](#iip9) · [IIp7](#iip7)

~~~text
∀ e b x, ExternalAffection(e,b,x) → ¬InvolvesAdequateKnowledge(IdeaOf(e),x)
~~~

### IIp26

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2263) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2265) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1443)

Selected references  [IIp7](#iip7) · [IIp13](#iip13) · [IIp16](#iip16)

~~~text
∀ m x, HumanMind(m) ∧ PerceivesExternalAsExisting(m,x) → ViaAffectionIdeas(m,x)
~~~

### IIp27

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2283) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2285) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1447)

Selected references  [IIp16](#iip16) · [IIp25](#iip25)

~~~text
∀ b e, HumanBody(b) ∧ AffectionOf(e,b) → ¬InvolvesAdequateKnowledge(IdeaOf(e),b)
~~~

### IIp28

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2294) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2296) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1451)

Selected references  [IIp16](#iip16) · [IIp24](#iip24) · [IIp25](#iip25) · [IIpost3](#iipost3)

~~~text
∀ m e, HumanMind(m) ∧ BodilyAffectionOf(e,m) → ConfusedInIsolation(IdeaOf(e),m)
~~~

### IIp29

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2317) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2319) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1455)

Selected references  [IIp27](#iip27) · [IIp13](#iip13) · [Ia6](#ia6)

~~~text
∀ m e, HumanMind(m) ∧ BodilyAffectionOf(e,m) →
¬InvolvesAdequateKnowledge(IdeaOf(IdeaOf(e)),m)
~~~

### IIp30

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2353) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2355) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1459)

Selected references  [IIa1](#iia1) · [Ip21](#ip21) · [Ip28](#ip28) · [IIp9](#iip9) · [IIp11](#iip11)

~~~text
∀ m, HumanMind(m) → OnlyInadequateKnowledge(m,DurationOf(BodyOf(m)))
~~~

### IIp31

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2373) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2375) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1463)

Selected references  [Ip28](#ip28) · [IIp30](#iip30)

~~~text
∀ m x, HumanMind(m) ∧ ExternalSingular(x,m) → OnlyInadequateKnowledge(m,DurationOf(x))
~~~

### IIp32

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#116) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2395) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1467)

Selected references  [IIp7](#iip7) · [Ia6](#ia6)

~~~text
∀ i, Idea(i) → TrueIn(i,God)
~~~

### IIp33

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2399) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2400) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1470)

Selected references  [IIp32](#iip32) · [Ip15](#ip15)

~~~text
∀ i, Idea(i) → ¬(∃ x, PositiveIn(x,i) ∧ GroundOfFalsity(x,i))
~~~

### IIp34

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2407) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2408) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1474)

Selected references  [IIp11](#iip11) · [IIp32](#iip32)

Related tests  [SPN-065](texts/Spinoza.md#spn-065)

~~~text
∀ m i, HumanMind(m) ∧ AdequateIn(i,m) → TrueIdea(i)
~~~

### IIp35

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2415) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2419) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1477)

Selected references  [IIp33](#iip33)

Related tests  [SPN-066](texts/Spinoza.md#spn-066) · [SPN-067](texts/Spinoza.md#spn-067)

~~~text
∀ i, Idea(i) → (FalseIdea(i) ↔ InadequateWithPrivation(i))
~~~

### IIp36

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2450) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2454) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1480)

Selected references  [Ip15](#ip15) · [IIp32](#iip32) · [IIp7](#iip7) · [IIp24](#iip24) · [IIp28](#iip28) · [IIp6](#iip6)

~~~text
∀ i j, InadequateIdea(i) ∧ AdequateIdea(j) → SameNecessity(i,j)
~~~

### IIp37

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2462) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2465) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1484)

Selected references  [IId2](#iid2)

~~~text
∀ x y, CommonToAll(x) ∧ EquallyInPartAndWhole(x) ∧ Singular(y) →
¬ConstitutesEssence(x,y)
~~~

### IIp38

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2471) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2473) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1488)

Selected references  [IIp7](#iip7) · [IIp16](#iip16) · [IIp25](#iip25) · [IIp27](#iip27) · [IIp12](#iip12) · [IIp13](#iip13) · [IIp11](#iip11)

~~~text
∀ x, CommonToAll(x) ∧ EquallyInPartAndWhole(x) → OnlyConceivableAdequately(x)
~~~

### IIp39

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2494) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2498) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1492)

Selected references  [IIp7](#iip7) · [IIp16](#iip16) · [IIp13](#iip13) · [IIp11](#iip11)

~~~text
∀ x m, SharedPeculiarityOfHabitualBodies(x,m) ∧ EquallyThroughoutThoseBodies(x,m) →
AdequateIn(IdeaOf(x),m)
~~~

### IIp40

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2519) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2521) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1496)

Selected references  [IIp11](#iip11)

Related tests  [SPN-068](texts/Spinoza.md#spn-068)

~~~text
∀ i m, FollowsFromAdequateIdeas(i,m) → AdequateIn(i,m)
~~~

**Consequence** · [Truth of a consequence of adequate ideas](../corpus/ethics/Bridges.lean#L81)

### IIp41

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2625) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2629) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1499)

Selected references  [IIp35](#iip35) · [IIp34](#iip34) · [IIp40](#iip40)

Related tests  [SPN-069](texts/Spinoza.md#spn-069)

~~~text
∀ k, (GroundsError(k) → FirstKind(k)) ∧ ((SecondKind(k) ∨ ThirdKind(k)) →
Necessary(TrueCognition(k)))
~~~

### IIp42

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2636) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2638) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1503)

Selected references  [IIp40](#iip40)

~~~text
∀ k, KindOfKnowledge(k) → (TeachesTruthDistinction(k) ↔ (SecondKind(k) ∨ ThirdKind(k)))
~~~

### IIp43

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2643) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2645) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1507)

Selected references  [IIp11](#iip11) · [IIp20](#iip20) · [IIp34](#iip34)

Related tests  [SPN-070](texts/Spinoza.md#spn-070)

~~~text
∀ m i t, HasTrueIdeaAt(m,i,t) → KnowsItTrueAt(m,i,t) ∧ ¬Possible(DoubtsTruthAt(m,i,t))
~~~

### IIp44

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2708) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2710) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1511)

Selected references  [IIp41](#iip41) · [Ia6](#ia6) · [Ip29](#ip29)

~~~text
∀ m x, ConsidersByReason(m,x) → SeesAsNecessary(m,x) ∧ ¬SeesAsContingent(m,x)
~~~

### IIp45

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2771) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2773) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1515)

Selected references  [IIp8](#iip8) · [Ip15](#ip15) · [IIp6](#iip6) · [Ia4](#ia4) · [Id6](#id6)

~~~text
∀ x, Singular(x) ∧ Exists(x) →
Necessary(Involves(IdeaOf(x),EternalInfiniteEssenceOfGod))
~~~

### IIp46

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2794) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2796) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1519)

Selected references  [IIp45](#iip45) · [IIp38](#iip38)

~~~text
∀ i, Idea(i) → AdequateAndPerfect(DivineKnowledgeIn(i))
~~~

### IIp47

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2806) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2807) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1522)

Selected references  [IIp22](#iip22) · [IIp23](#iip23) · [IIp19](#iip19) · [IIp16](#iip16) · [IIp17](#iip17) · [IIp45](#iip45) · [IIp46](#iip46)

~~~text
∀ m, HumanMind(m) → AdequateKnowledge(m,EternalInfiniteEssenceOfGod)
~~~

### IIp48

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2846) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2849) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1526)

Selected references  [IIp11](#iip11) · [Ip17](#ip17) · [Ip28](#ip28)

~~~text
∀ m v, Mind(m) → ¬AbsoluteWillIn(m) ∧ (VolitionIn(v,m) → (∃ c, DeterminesVolition(c,v) ∧
RegressOfCauses(c)))
~~~

### IIp49

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2886) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2888) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1530)

Selected references  [IIp48](#iip48) · [IIa3](#iia3) · [IId2](#iid2)

Related tests  [SPN-071](texts/Spinoza.md#spn-071) · [SPN-072](texts/Spinoza.md#spn-072)

~~~text
∀ v m, VolitionIn(v,m) → (∃ i, IdeaIn(i,m) ∧ InvolvesAsIdea(i,v))
~~~

## Part III

*De origine et natura affectuum*

[Foundations](#foundations) · [I](#part-i) · [II](#part-ii) · [III](#part-iii) · [IV](#part-iv) · [V](#part-v)

[IIIp1](#iiip1) · [IIIp2](#iiip2) · [IIIp3](#iiip3) · [IIIp4](#iiip4) · [IIIp5](#iiip5) · [IIIp6](#iiip6) · [IIIp7](#iiip7) · [IIIp8](#iiip8) · [IIIp9](#iiip9) · [IIIp10](#iiip10)

[IIIp11](#iiip11) · [IIIp12](#iiip12) · [IIIp13](#iiip13) · [IIIp14](#iiip14) · [IIIp15](#iiip15) · [IIIp16](#iiip16) · [IIIp17](#iiip17) · [IIIp18](#iiip18) · [IIIp19](#iiip19) · [IIIp20](#iiip20)

[IIIp21](#iiip21) · [IIIp22](#iiip22) · [IIIp23](#iiip23) · [IIIp24](#iiip24) · [IIIp25](#iiip25) · [IIIp26](#iiip26) · [IIIp27](#iiip27) · [IIIp28](#iiip28) · [IIIp29](#iiip29) · [IIIp30](#iiip30)

[IIIp31](#iiip31) · [IIIp32](#iiip32) · [IIIp33](#iiip33) · [IIIp34](#iiip34) · [IIIp35](#iiip35) · [IIIp36](#iiip36) · [IIIp37](#iiip37) · [IIIp38](#iiip38) · [IIIp39](#iiip39) · [IIIp40](#iiip40)

[IIIp41](#iiip41) · [IIIp42](#iiip42) · [IIIp43](#iiip43) · [IIIp44](#iiip44) · [IIIp45](#iiip45) · [IIIp46](#iiip46) · [IIIp47](#iiip47) · [IIIp48](#iiip48) · [IIIp49](#iiip49) · [IIIp50](#iiip50)

[IIIp51](#iiip51) · [IIIp52](#iiip52) · [IIIp53](#iiip53) · [IIIp54](#iiip54) · [IIIp55](#iiip55) · [IIIp56](#iiip56) · [IIIp57](#iiip57) · [IIIp58](#iiip58) · [IIIp59](#iiip59)

### IIIp1

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3222) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3225) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1534)

Selected references  [IIp40](#iip40) · [IIp11](#iip11) · [Ip36](#ip36) · [IIId1](#iiid1) · [IIp9](#iip9) · [IIId2](#iiid2)

Related tests  [SPN-073](texts/Spinoza.md#spn-073) · [SPN-076](texts/Spinoza.md#spn-076)

~~~text
∀ m i, HumanMind(m) → (AdequateIn(i,m) → Necessary(ActiveInRespect(m,i))) ∧
(InadequateIn(i,m) → Necessary(PassiveInRespect(m,i)))
~~~

### IIIp2

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3257) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3259) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1539)

Selected references  [IIp6](#iip6) · [IId1](#iid1) · [IIp11](#iip11)

Related tests  [SPN-074](texts/Spinoza.md#spn-074)

~~~text
∀ b m, BodyMindPair(b,m) → ¬Possible(DeterminesThought(b,m)) ∧
¬Possible(DeterminesBody(m,b))
~~~

### IIIp3

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3396) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3400) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1543)

Selected references  [IIp11](#iip11) · [IIp13](#iip13) · [IIp15](#iip15) · [IIp38](#iip38) · [IIp29](#iip29) · [IIIp1](#iiip1)

Related tests  [SPN-075](texts/Spinoza.md#spn-075)

~~~text
∀ x, (MentalAction(x) → FromAdequateIdeasAlone(x)) ∧ (Passion(x) →
FromInadequateIdeasAlone(x))
~~~

### IIIp4

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3420) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3421) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1547)

Related tests  [SPN-077](texts/Spinoza.md#spn-077)

~~~text
∀ c x, Destroys(c,x) → ExternalTo(c,x)
~~~

### IIIp5

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3427) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3431) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1550)

Selected references  [IIIp4](#iiip4)

Related tests  [SPN-078](texts/Spinoza.md#spn-078)

~~~text
∀ x y, Possible(Destroys(x,y)) → ContraryInThatRespect(x,y) ∧
¬CoexistInSameSubjectAsSuch(x,y)
~~~

### IIIp6

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3436) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3437) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1554)

Selected references  [Ip25](#ip25) · [Ip34](#ip34) · [IIIp4](#iiip4) · [IIIp5](#iiip5)

Related tests  [SPN-079](texts/Spinoza.md#spn-079) · [SPN-080](texts/Spinoza.md#spn-080)

~~~text
∀ x, Thing(x) → StrivesAsFarAsItCanToPersist(x)
~~~

### IIIp7

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3447) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3449) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1557)

Selected references  [Ip36](#ip36) · [Ip29](#ip29) · [IIIp6](#iiip6)

Related tests  [SPN-081](texts/Spinoza.md#spn-081)

~~~text
∀ x, Thing(x) → Conatus(x) = ActualEssence(x)
~~~

### IIIp8

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3459) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3461) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1560)

Selected references  [IIIp4](#iiip4)

Related tests  [SPN-082](texts/Spinoza.md#spn-082) · [SPN-083](texts/Spinoza.md#spn-083)

~~~text
∀ x, Thing(x) → IndefiniteDurationInvolved(Conatus(x)) ∧
¬FiniteDurationInvolved(Conatus(x))
~~~

**Consequence** · [Duration involved in actual essence](../corpus/ethics/Bridges.lean#L106)

### IIIp9

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3471) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3474) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1564)

Selected references  [IIIp3](#iiip3) · [IIIp7](#iiip7) · [IIIp8](#iiip8) · [IIp23](#iip23)

Related tests  [SPN-084](texts/Spinoza.md#spn-084)

~~~text
∀ m i, Mind(m) ∧ (ClearIn(i,m) ∨ ConfusedIn(i,m)) → StrivesIndefinitely(m) ∧
AwareOf(m,Conatus(m))
~~~

### IIIp10

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3498) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3500) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1568)

Selected references  [IIIp5](#iiip5) · [IIp9](#iip9) · [IIp11](#iip11) · [IIp13](#iip13) · [IIIp7](#iiip7)

~~~text
∀ m i, HumanMind(m) ∧ ExcludesBeingOf(i,BodyOf(m)) → ¬Possible(IdeaIn(i,m)) ∧
ContraryTo(i,m)
~~~

### IIIp11

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3511) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3514) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1572)

Selected references  [IIp7](#iip7) · [IIp14](#iip14)

Related tests  [SPN-085](texts/Spinoza.md#spn-085)

~~~text
∀ m x d, HumanMind(m) ∧ AltersBodilyPower(x,BodyOf(m),d) →
AltersThinkingPower(IdeaOf(x),m,d)
~~~

### IIIp12

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3561) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3563) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1576)

Selected references  [IIp17](#iip17) · [IIp7](#iip7) · [IIIp11](#iiip11) · [IIIp6](#iiip6) · [IIIp9](#iiip9) · [IIIpost1](#iiipost1)

~~~text
∀ x m, SupportsPower(x,BodyOf(m)) → StrivesToImagine(m,x)
~~~

### IIIp13

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3578) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3581) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1579)

Selected references  [IIIp12](#iiip12) · [IIp17](#iip17) · [IIIp9](#iiip9)

~~~text
∀ m x, Imagines(m,x) ∧ HindersPower(x,BodyOf(m)) → StrivesToRecallExcluders(m,x)
~~~

### IIIp14

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3602) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3604) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1583)

Selected references  [IIp18](#iip18) · [IIp16](#iip16) · [IIId3](#iiid3)

Related tests  [SPN-086](texts/Spinoza.md#spn-086)

~~~text
∀ m a b, OnceCoaffected(m,a,b) ∧ LaterAffected(m,a) → AlsoAffected(m,b)
~~~

### IIIp15

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3613) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3614) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1587)

Selected references  [IIIp14](#iiip14) · [IIIp11](#iiip11) · [IIIpost1](#iiipost1)

Related tests  [SPN-087](texts/Spinoza.md#spn-087)

~~~text
∀ x, Thing(x) → Possible(AccidentalCause(x,Joy) ∨ AccidentalCause(x,Sadness) ∨
AccidentalCause(x,Desire))
~~~

### IIIp16

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3651) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3657) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1592)

Selected references  [IIIp14](#iiip14) · [IIIp15](#iiip15)

~~~text
∀ m x y, ImaginedSimilarity(m,x,y) → (HabitualJoyFrom(m,y) → Loves(m,x)) ∧
(HabitualSadnessFrom(m,y) → Hates(m,x))
~~~

### IIIp17

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3667) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3670) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1596)

Selected references  [IIIp13](#iiip13) · [IIIp16](#iiip16)

~~~text
∀ m x y, HabitualSadnessFrom(m,x) ∧ EquallyJoyfulAnalogue(m,y,x) ∧
ImaginedSimilarity(m,x,y) → Hates(m,x) ∧ Loves(m,x)
~~~

**Consequence** · [Mixed affects on imagining destruction](../corpus/ethics/Bridges.lean#L95)

### IIIp18

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3700) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3702) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1600)

Selected references  [IIp17](#iip17) · [IIp44](#iip44) · [IIp16](#iip16)

~~~text
∀ i x, PastOrFutureImage(i,x) → SameJoyOrSadnessAsPresentImage(i,x)
~~~

### IIIp19

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3745) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3747) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1603)

Selected references  [IIIp12](#iiip12) · [IIIp13](#iiip13) · [IIp17](#iip17) · [IIIp11](#iiip11)

~~~text
∀ m x, Loves(m,x) → (ImaginesDestroyed(m,x) → Saddened(m)) ∧ (ImaginesPreserved(m,x) →
Rejoices(m))
~~~

### IIIp20

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3761) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3762) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1607)

Selected references  [IIIp13](#iiip13) · [IIIp11](#iiip11)

~~~text
∀ m x, Hates(m,x) ∧ ImaginesDestroyed(m,x) → Rejoices(m)
~~~

### IIIp21

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3771) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3775) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1610)

Selected references  [IIIp19](#iiip19) · [IIIp11](#iiip11)

~~~text
∀ m x a, Loves(m,x) ∧ ImaginesJoyOrSadness(m,x,a) →
SharesAffectWithMatchingIntensityOrder(m,x,a)
~~~

### IIIp22

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3792) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3795) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1614)

Selected references  [IIIp21](#iiip21) · [IIIp13](#iiip13)

~~~text
∀ m x y, Loves(m,x) → (ImaginesGladdening(m,y,x) → Loves(m,y)) ∧
(ImaginesSaddening(m,y,x) → Hates(m,y))
~~~

### IIIp23

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3816) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3822) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1618)

Selected references  [IIIp11](#iiip11) · [IIIp20](#iiip20) · [IIIp13](#iiip13)

~~~text
∀ m x a, Hates(m,x) ∧ ImaginesJoyOrSadness(m,x,a) →
OppositeAffectWithMatchingIntensityOrder(m,x,a)
~~~

### IIIp24

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3840) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3843) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1622)

Selected references  [IIIp22](#iiip22)

~~~text
∀ m x y, Hates(m,x) → (ImaginesGladdening(m,y,x) → Hates(m,y)) ∧
(ImaginesSaddening(m,y,x) → Loves(m,y))
~~~

### IIIp25

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3850) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3853) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1626)

Selected references  [IIIp21](#iiip21) · [IIIp12](#iiip12) · [IIp17](#iip17) · [IIIp13](#iiip13)

~~~text
∀ x m y, (x = m ∨ Loves(m,x)) → (ImaginesGladdening(m,y,x) → StrivesToAffirmOf(m,y,x)) ∧
(ImaginesSaddening(m,y,x) → StrivesToDenyOf(m,y,x))
~~~

### IIIp26

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3864) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3867) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1631)

Selected references  [IIIp23](#iiip23) · [IIIp25](#iiip25) · [IIIp21](#iiip21)

~~~text
∀ m x y, Hates(m,x) → (ImaginesSaddening(m,y,x) → StrivesToAffirmOf(m,y,x)) ∧
(ImaginesGladdening(m,y,x) → StrivesToDenyOf(m,y,x))
~~~

### IIIp27

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3884) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3887) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1636)

Selected references  [IIp17](#iip17) · [IIp16](#iip16) · [IIIp23](#iiip23)

Related tests  [SPN-088](texts/Spinoza.md#spn-088)

~~~text
∀ m x a, LikeSelf(m,x) ∧ PreviouslyNeutral(m,x) ∧ ImaginesAffected(m,x,a) →
SimilarlyAffected(m,a)
~~~

### IIIp28

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3936) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3941) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1640)

Selected references  [IIIp12](#iiip12) · [IIp17](#iip17) · [IIp7](#iip7) · [IIp11](#iip11) · [IIIp9](#iiip9) · [IIIp13](#iiip13) · [IIIp20](#iiip20)

~~~text
∀ m x, (SeenAsPromotingJoy(m,x) → StrivesToRealize(m,x)) ∧ (SeenAsOpposingJoy(m,x) →
StrivesToRemoveOrDestroy(m,x))
~~~

### IIIp29

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3958) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3961) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1644)

Selected references  [IIIp27](#iiip27) · [IIIp13](#iiip13) · [IIIp28](#iiip28)

~~~text
∀ m x, (ImaginesPublicJoyAt(m,x) → StrivesToDo(m,x)) ∧ (ImaginesPublicAversionTo(m,x) →
AverseToDoing(m,x))
~~~

### IIIp30

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3978) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3983) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1648)

Selected references  [IIIp27](#iiip27) · [IIp19](#iip19) · [IIp23](#iip23)

~~~text
∀ m x, Did(m,x) → (ImaginesPublicJoyAt(m,x) → RejoicesWithIdeaOfSelfAsCause(m)) ∧
(ImaginesPublicSadnessAt(m,x) → SaddenedWithIdeaOfSelfAsCause(m))
~~~

### IIIp31

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4011) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4016) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1653)

Selected references  [IIIp27](#iiip27) · [IIIp17](#iiip17)

~~~text
∀ m n x, (ImaginesConcordantAttitude(m,n,x) → Reinforced(m,x)) ∧
(ImaginesOpposedLoveAndAversion(m,n,x) → Vacillates(m,x))
~~~

### IIIp32

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4039) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4041) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1657)

Selected references  [IIIp27](#iiip27) · [IIIp28](#iiip28)

~~~text
∀ x m n, ExclusiveGood(x) ∧ ImaginesEnjoying(m,n,x) → StrivesToPreventPossession(m,n,x)
~~~

### IIIp33

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4065) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4067) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1661)

Selected references  [IIIp12](#iiip12) · [IIIp29](#iiip29) · [IIIp13](#iiip13)

~~~text
∀ m x, LikeSelf(m,x) ∧ Loves(m,x) → StrivesForReciprocalLove(m,x)
~~~

### IIIp34

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4076) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4078) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1665)

Selected references  [IIIp33](#iiip33) · [IIIp13](#iiip13) · [IIIp11](#iiip11) · [IIIp30](#iiip30)

~~~text
∀ m x t u, Loves(m,x) ∧ ImaginesStrongerReturn(m,x,t,u) → GreaterGlory(m,t,u)
~~~

### IIIp35

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4090) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4093) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1669)

Selected references  [IIIp34](#iiip34) · [IIIp30](#iiip30) · [IIIp28](#iiip28) · [IIIp31](#iiip31) · [IIIp11](#iiip11) · [IIIp13](#iiip13) · [IIIp15](#iiip15) · [IIIp23](#iiip23)

~~~text
∀ m x y, Loves(m,x) ∧ ImaginesRivalBondAtLeastAsClose(m,x,y) ∧ FormerlyExclusive(m,x) →
Hates(m,x) ∧ Envies(m,y)
~~~

### IIIp36

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4131) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4133) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1673)

Selected references  [IIIp15](#iiip15) · [IIIp28](#iiip28)

~~~text
∀ m x t, RecallsFormerDelight(m,x,t) → DesiresWithSameCircumstances(m,x,t)
~~~

### IIIp37

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4151) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4153) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1677)

Selected references  [IIIp11](#iiip11) · [IIIp7](#iiip7) · [IIIp5](#iiip5) · [IIIp9](#iiip9)

~~~text
∀ a b x y, GreaterJoySadnessLoveOrHate(a,b) ∧ DesiresArisingRespectively(x,y,a,b) →
Stronger(x,y)
~~~

### IIIp38

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4175) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4178) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1681)

Selected references  [IIIp13](#iiip13) · [IIIp28](#iiip28) · [IIIp21](#iiip21) · [IIIp37](#iiip37) · [IIIp33](#iiip33) · [IIIp23](#iiip23) · [IIIp11](#iiip11)

~~~text
∀ m x, CompleteReversalToHate(m,x) ∧ EqualOtherCauses(m,x) →
MoreHatredThanWithoutLove(m,x) ∧ HatredIncreasesWithPriorLove(m,x)
~~~

### IIIp39

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4197) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4202) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1685)

Selected references  [IIIp13](#iiip13) · [IIIp28](#iiip28) · [IIIp37](#iiip37)

~~~text
∀ m x, (Hates(m,x) ∧ ¬FearsWorseFromHarm(m,x) → StrivesToHarm(m,x)) ∧ (Loves(m,x) ∧
¬FearsWorseFromBenefit(m,x) → StrivesToBenefit(m,x))
~~~

### IIIp40

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4242) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4244) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1690)

Selected references  [IIIp27](#iiip27) · [IIIp13](#iiip13)

~~~text
∀ m x, ImaginesHatedBy(m,x) ∧ ¬ThinksGaveCause(m,x) → Hates(m,x)
~~~

### IIIp41

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4283) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4286) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1694)

Selected references  [IIIp40](#iiip40)

~~~text
∀ m x, ImaginesLovedBy(m,x) ∧ ¬ThinksGaveCause(m,x) → Loves(m,x)
~~~

### IIIp42

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4307) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4309) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1698)

Selected references  [IIIp33](#iiip33) · [IIIp34](#iiip34) · [IIIp30](#iiip30) · [IIIp12](#iiip12) · [IIIp19](#iiip19)

~~~text
∀ m x, BenefitsFromLoveOrHopeOfGlory(m,x) ∧ SeesIngratitude(m,x) → Saddened(m)
~~~

### IIIp43

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4320) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4321) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1702)

Selected references  [IIIp40](#iiip40) · [IIIp30](#iiip30) · [IIIp29](#iiip29) · [IIIp41](#iiip41) · [IIIp37](#iiip37) · [IIIp26](#iiip26)

~~~text
∀ m x, (ReciprocalHate(m,x) → HatredGrows(m,x)) ∧ (Hates(m,x) →
Possible(LoveRemovesHate(m,x)))
~~~

### IIIp44

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4337) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4339) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1706)

Selected references  [IIIp13](#iiip13) · [IIIp37](#iiip37)

~~~text
∀ m x, HateCompletelyOvercomeByLove(m,x) → Loves(m,x) ∧ MoreLoveThanWithoutHate(m,x)
~~~

### IIIp45

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4363) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4365) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1710)

Selected references  [IIIp40](#iiip40) · [IIIp13](#iiip13) · [IIIp21](#iiip21)

~~~text
∀ m x y, LikeSelf(m,x) ∧ LikeSelf(m,y) ∧ Loves(m,y) ∧ ImaginesHating(m,x,y) → Hates(m,x)
~~~

### IIIp46

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4373) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4378) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1714)

Selected references  [IIIp16](#iiip16)

~~~text
∀ m x g a y, AffectedUnderForeignGroupDescription(m,x,g,a) ∧ Member(y,g) → (a = Joy →
Loves(m,y)) ∧ (a = Sadness → Hates(m,y))
~~~

### IIIp47

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4380) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4382) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1719)

Selected references  [IIIp27](#iiip27)

~~~text
∀ m x, JoyAtImaginedHarmToHated(m,x) → Saddened(m)
~~~

### IIIp48

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4414) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4418) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1722)

Selected references  [IIIp13](#iiip13)

~~~text
∀ a m x, LoveOrHateOf(a,m,x) → (CauseReassigned(a,x) → Dissolved(a)) ∧ (CauseShared(a,x)
→ Diminished(a))
~~~

### IIIp49

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4427) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4429) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1726)

Selected references  [Id7](#id7) · [IIIp13](#iiip13) · [IIIp48](#iiip48)

~~~text
∀ a b, EqualCausalGround(a,b) ∧ MatchedLoveOrHate(a,b) ∧ ObjectImaginedFree(a) ∧
ObjectImaginedNecessary(b) → Stronger(a,b)
~~~

### IIIp50

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4444) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4445) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1730)

Selected references  [IIIp15](#iiip15) · [IIIp18](#iiip18)

~~~text
∀ x, Thing(x) → Possible(AccidentalCause(x,Hope) ∨ AccidentalCause(x,Fear))
~~~

### IIIp51

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4471) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4474) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1734)

Selected references  [IIp13](#iip13) · [IIpost3](#iipost3) · [IIphys3](#iiphys3)

~~~text
Possible(∃ m n x, m ≠ n ∧ DifferentlyAffectedBy(m,n,x)) ∧ Possible(∃ m x t u, t ≠ u ∧
AffectedDifferentlyOverTime(m,x,t,u))
~~~

### IIIp52

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4520) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4525) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1739)

Selected references  [IIp18](#iip18)

~~~text
∀ m x y, (PreviouslySeenWithOthers(m,x) ∨ OnlyCommonTraitsImagined(m,x)) ∧
SingularityImagined(m,y) → ContemplatesLonger(m,y,x)
~~~

### IIIp53

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4580) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4582) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1743)

Selected references  [IIp19](#iip19) · [IIp23](#iip23) · [IIIp11](#iiip11)

~~~text
∀ m, ContemplatesSelfAndPower(m) → Rejoices(m) ∧ JoyGrowsWithDistinctness(m)
~~~

### IIIp54

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4598) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4599) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1747)

Selected references  [IIIp7](#iiip7)

~~~text
∀ m x, StrivesToImagine(m,x) → AffirmsActingPowerOfMind(x,m)
~~~

### IIIp55

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4606) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4607) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1750)

Selected references  [IIIp54](#iiip54) · [IIIp11](#iiip11)

~~~text
∀ m, ImaginesImpotence(m) → Saddened(m)
~~~

### IIIp56

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4676) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4681) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1753)

Selected references  [IIIp11](#iiip11) · [IIIp1](#iiip1) · [IIIp3](#iiip3) · [IIp40](#iip40) · [IIp17](#iip17) · [IIIp9](#iiip9)

~~~text
∀ a, BasicOrDerivativeAffect(a) → AsManySpeciesAsAffectingObjects(a)
~~~

### IIIp57

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4746) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4748) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1756)

Selected references  [IIIp9](#iiip9) · [IIIp11](#iiip11)

~~~text
∀ x y a b, Individuals(x,y) ∧ CorrespondingAffects(a,b,x,y) →
DifferenceTracksEssences(a,b,x,y)
~~~

### IIIp58

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4794) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4797) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1760)

Selected references  [IIIp53](#iiip53) · [IIp43](#iip43) · [IIp40](#iip40) · [IIIp1](#iiip1) · [IIIp9](#iiip9)

Related tests  [SPN-089](texts/Spinoza.md#spn-089)

~~~text
(∃ a, ActiveJoy(a)) ∧ (∃ b, ActiveDesire(b))
~~~

### IIIp59

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4812) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4814) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1763)

Selected references  [IIIp11](#iiip11) · [IIIp1](#iiip1) · [IIIp58](#iiip58)

Related tests  [SPN-090](texts/Spinoza.md#spn-090)

~~~text
∀ a, ActiveAffect(a) → RelatedTo(a,Joy) ∨ RelatedTo(a,Desire)
~~~

## Part IV

*De servitute humana*

[Foundations](#foundations) · [I](#part-i) · [II](#part-ii) · [III](#part-iii) · [IV](#part-iv) · [V](#part-v)

[IVp1](#ivp1) · [IVp2](#ivp2) · [IVp3](#ivp3) · [IVp4](#ivp4) · [IVp5](#ivp5) · [IVp6](#ivp6) · [IVp7](#ivp7) · [IVp8](#ivp8) · [IVp9](#ivp9) · [IVp10](#ivp10)

[IVp11](#ivp11) · [IVp12](#ivp12) · [IVp13](#ivp13) · [IVp14](#ivp14) · [IVp15](#ivp15) · [IVp16](#ivp16) · [IVp17](#ivp17) · [IVp18](#ivp18) · [IVp19](#ivp19) · [IVp20](#ivp20)

[IVp21](#ivp21) · [IVp22](#ivp22) · [IVp23](#ivp23) · [IVp24](#ivp24) · [IVp25](#ivp25) · [IVp26](#ivp26) · [IVp27](#ivp27) · [IVp28](#ivp28) · [IVp29](#ivp29) · [IVp30](#ivp30)

[IVp31](#ivp31) · [IVp32](#ivp32) · [IVp33](#ivp33) · [IVp34](#ivp34) · [IVp35](#ivp35) · [IVp36](#ivp36) · [IVp37](#ivp37) · [IVp38](#ivp38) · [IVp39](#ivp39) · [IVp40](#ivp40)

[IVp41](#ivp41) · [IVp42](#ivp42) · [IVp43](#ivp43) · [IVp44](#ivp44) · [IVp45](#ivp45) · [IVp46](#ivp46) · [IVp47](#ivp47) · [IVp48](#ivp48) · [IVp49](#ivp49) · [IVp50](#ivp50)

[IVp51](#ivp51) · [IVp52](#ivp52) · [IVp53](#ivp53) · [IVp54](#ivp54) · [IVp55](#ivp55) · [IVp56](#ivp56) · [IVp57](#ivp57) · [IVp58](#ivp58) · [IVp59](#ivp59) · [IVp60](#ivp60)

[IVp61](#ivp61) · [IVp62](#ivp62) · [IVp63](#ivp63) · [IVp64](#ivp64) · [IVp65](#ivp65) · [IVp66](#ivp66) · [IVp67](#ivp67) · [IVp68](#ivp68) · [IVp69](#ivp69) · [IVp70](#ivp70)

[IVp71](#ivp71) · [IVp72](#ivp72) · [IVp73](#ivp73)

### IVp1

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5520) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5521) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1767)

Selected references  [IIp35](#iip35) · [IIp33](#iip33) · [IIp32](#iip32) · [IIIp4](#iiip4)

~~~text
∀ i x, FalseIdea(i) ∧ PositiveIn(x,i) → ¬RemovedByTruthAsSuch(x)
~~~

### IVp2

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5562) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5564) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1771)

Selected references  [IIId2](#iiid2) · [IIId1](#iiid1)

~~~text
∀ x, Human(x) → PassiveInsofarDependentPartOfNature(x)
~~~

### IVp3

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5570) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5572) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1774)

Selected references  [IVa1](#iva1)

Related tests  [SPN-091](texts/Spinoza.md#spn-091)

~~~text
∀ x, Human(x) → LimitedPersistencePower(x) ∧ SurpassedWithoutBoundByExternalPowers(x)
~~~

### IVp4

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5578) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5583) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1778)

Selected references  [Ip24](#ip24) · [IIIp7](#iiip7) · [Ip34](#ip34) · [IIIp4](#iiip4) · [IIIp6](#iiip6) · [IVp3](#ivp3) · [Ip16](#ip16) · [Ip21](#ip21)

~~~text
∀ x, Human(x) → PartOfNature(x) ∧ ¬Possible(OnlySelfExplainedChanges(x))
~~~

### IVp5

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5621) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5624) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1782)

Selected references  [IIId1](#iiid1) · [IIId2](#iiid2) · [IIIp7](#iiip7) · [IIp16](#iip16)

~~~text
∀ a m, PassionOf(a,m) → MeasuredByRelativeExternalPower(a,m) ∧
¬MeasuredByOwnStrivingAlone(a,m)
~~~

### IVp6

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5631) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5633) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1786)

Selected references  [IVp5](#ivp5) · [IVp3](#ivp3)

~~~text
∀ m, Human(m) → Possible(∃ a, PassionOf(a,m) ∧ OverpowersOtherActivity(a,m) ∧
PersistsStubbornly(a,m))
~~~

### IVp7

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5639) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5641) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1790)

Selected references  [IVp5](#ivp5) · [IIp6](#iip6) · [IIIp5](#iiip5) · [IIp12](#iip12) · [IVa1](#iva1) · [IIIgd1](#iiigd1)

Related tests  [SPN-092](texts/Spinoza.md#spn-092) · [SPN-095](texts/Spinoza.md#spn-095) · [SPN-130](texts/Spinoza.md#spn-130)

~~~text
∀ a b, Affect(a) ∧ RestrainedOrRemovedBy(a,b) → Affect(b) ∧ ContraryTo(b,a) ∧
Stronger(b,a)
~~~

### IVp8

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5669) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5671) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1794)

Selected references  [IVd1](#ivd1) · [IVd2](#ivd2) · [IIIp7](#iiip7) · [IIIp11](#iiip11) · [IIp22](#iip22) · [IIp21](#iip21) · [IIIgd1](#iiigd1)

~~~text
∀ m, (KnowledgeOfGood(m) = ConsciousJoy(m)) ∧ (KnowledgeOfEvil(m) = ConsciousSadness(m))
~~~

### IVp9

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5690) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5692) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1798)

Selected references  [IIp17](#iip17) · [IIp16](#iip16) · [IIIgd1](#iiigd1)

~~~text
∀ a b, SameAffectContrasted(a,b) ∧ CauseImaginedPresent(a) ∧ CauseImaginedAbsent(b) →
Stronger(a,b)
~~~

### IVp10

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5722) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5727) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1802)

Selected references  [IVp9](#ivp9)

~~~text
∀ a b, SameObjectAndTemporalDirection(a,b) ∧ ImaginedTemporallyNearer(a,b) →
Stronger(a,b)
~~~

### IVp11

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5740) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5743) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1806)

Selected references  [Ip33](#ip33) · [IVp9](#ivp9)

~~~text
∀ a b, OtherThingsEqual(a,b) ∧ ObjectImaginedNecessary(a) ∧
ObjectImaginedNonNecessary(b) → Stronger(a,b)
~~~

### IVp12

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5752) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5755) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1810)

Selected references  [IVd3](#ivd3) · [IVd4](#ivd4) · [IIIp18](#iiip18)

~~~text
∀ a b, OtherThingsEqual(a,b) ∧ BothKnownAbsent(a,b) ∧ ObjectImaginedPossible(a) ∧
ObjectImaginedContingent(b) → Stronger(a,b)
~~~

### IVp13

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5780) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5782) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1815)

Selected references  [IVd3](#ivd3) · [IIp18](#iip18) · [IIp17](#iip17) · [IVp9](#ivp9)

~~~text
∀ a b, OtherThingsEqual(a,b) ∧ ObjectImaginedPast(a) ∧ AbsentContingentObject(b) →
Stronger(a,b)
~~~

### IVp14

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5796) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5798) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1819)

Selected references  [IVp1](#ivp1) · [IVp8](#ivp8) · [IVp7](#ivp7) · [IIIgd1](#iiigd1)

Related tests  [SPN-093](texts/Spinoza.md#spn-093)

~~~text
∀ k a, TrueMoralKnowledge(k) ∧ Affect(a) → ¬RestrainsAsTruth(k,a) ∧ (Restrains(k,a) →
OperatesAsAffect(k))
~~~

**Target** · [Two respects in which knowledge can be considered](../corpus/ethics/Bridges.lean#L116)

**Countermodel** · [Holding strength fixed while changing explanatory respect](../corpus/ethics/Models.lean#L147)

### IVp15

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5808) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5811) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1823)

Selected references  [IVp8](#ivp8) · [IIIp37](#iiip37) · [IIIp3](#iiip3) · [IIId2](#iiid2) · [IIIp7](#iiip7) · [IVp5](#ivp5) · [IVp3](#ivp3) · [IVp7](#ivp7) · [IIIad1](#iiiad1)

Related tests  [SPN-094](texts/Spinoza.md#spn-094)

~~~text
∀ d, DesireFromTrueMoralKnowledge(d) → Possible(CheckedByManyPassionateDesires(d))
~~~

### IVp16

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5831) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5834) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1827)

Selected references  [IVp9](#ivp9) · [IVp15](#ivp15)

~~~text
∀ d, FutureMoralDesire(d) → MoreEasilyCheckedByPresentPleasures(d)
~~~

### IVp17

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5846) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5849) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1830)

Selected references  [IVp16](#ivp16) · [IVp12](#ivp12)

~~~text
∀ d, ContingentMoralDesire(d) → StillMoreEasilyCheckedByPresentDesires(d)
~~~

### IVp18

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5867) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5869) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1834)

Selected references  [IIIp7](#iiip7) · [IIIp11](#iiip11) · [IIIad1](#iiiad1)

~~~text
∀ a b, OtherThingsEqual(a,b) ∧ DesireFromJoy(a) ∧ DesireFromSadness(b) → Stronger(a,b)
~~~

### IVp19

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5942) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5944) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1838)

Selected references  [IVp8](#ivp8) · [IIIp28](#iiip28) · [IIIp9](#iiip9) · [IIIad1](#iiiad1)

~~~text
∀ m x, (JudgesGood(m,x) → Necessary(SeeksByNature(m,x))) ∧ (JudgesBad(m,x) →
Necessary(AvoidsByNature(m,x)))
~~~

### IVp20

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5955) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5959) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1842)

Selected references  [IVd8](#ivd8) · [IIIp7](#iiip7) · [IIIp4](#iiip4) · [IIIp6](#iiip6)

~~~text
∀ m n, (GreaterPowerAndStrivingToPersist(m,n) → MoreVirtuous(m,n)) ∧
(NeglectsPreservation(m) → ImpotentInThatRespect(m))
~~~

### IVp21

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5986) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5988) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1846)

Selected references  [IIIp7](#iiip7) · [IIIad1](#iiiad1)

~~~text
∀ m, DesiresBlessedActivityAndLife(m) → DesiresActualExistenceAndActivity(m)
~~~

### IVp22

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5995) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5996) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1850)

Selected references  [IIIp7](#iiip7) · [IVd8](#ivd8)

~~~text
∀ v, Virtue(v) → ¬ConceivablyPriorTo(v,SelfPreservingStriving)
~~~

### IVp23

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6006) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6011) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1854)

Selected references  [IIIp1](#iiip1) · [IIId1](#iiid1) · [IIId2](#iiid2) · [IVd8](#ivd8)

Related tests  [SPN-096](texts/Spinoza.md#spn-096)

~~~text
∀ m x, ActsAbsolutelyFromVirtue(m,x) → DeterminedByUnderstanding(m,x) ∧
¬DeterminedAsInadequate(m,x)
~~~

### IVp24

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6022) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6025) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1858)

Selected references  [IVd8](#ivd8) · [IIIp3](#iiip3) · [IVp22](#ivp22)

Related tests  [SPN-097](texts/Spinoza.md#spn-097)

~~~text
∀ m x, ActsAbsolutelyFromVirtue(m,x) ↔
RationalSelfPreservingActivityForOwnAdvantage(m,x)
~~~

### IVp25

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6033) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6034) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1862)

Selected references  [IIIp7](#iiip7) · [IIIp6](#iiip6) · [IVp22](#ivp22)

~~~text
∀ m, StrivesToPersist(m) → ¬ForSakeOfSomethingElse(Conatus(m))
~~~

### IVp26

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6047) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6050) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1866)

Selected references  [IIIp7](#iiip7) · [IIIp6](#iiip6) · [IIIp9](#iiip9) · [IIp40](#iip40) · [IVp22](#ivp22) · [IVp25](#ivp25) · [IVd1](#ivd1)

~~~text
∀ m x, (RationalAim(m,x) → x = Understanding) ∧ (RationallyJudgedUseful(m,x) →
PromotesUnderstanding(x))
~~~

### IVp27

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6069) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6071) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1870)

Selected references  [IVp26](#ivp26) · [IIp41](#iip41) · [IIp43](#iip43) · [IIp40](#iip40)

~~~text
∀ x, (CertainlyKnownGood(x) → PromotesUnderstanding(x)) ∧ (CertainlyKnownBad(x) →
CanHinderUnderstanding(x))
~~~

### IVp28

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6084) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6085) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1874)

Selected references  [Id6](#id6) · [Ip15](#ip15) · [IVp26](#ivp26) · [IVp27](#ivp27) · [IVd1](#ivd1) · [IIIp1](#iiip1) · [IIIp3](#iiip3) · [IVp23](#ivp23)

Related tests  [SPN-098](texts/Spinoza.md#spn-098)

~~~text
HighestGoodOfMind = KnowledgeOfGod ∧ HighestVirtueOfMind = KnowingGod
~~~

### IVp29

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6098) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6102) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1878)

Selected references  [IIp10](#iip10) · [Ip28](#ip28) · [IIp6](#iip6) · [IVp8](#ivp8) · [IIIp11](#iiip11)

~~~text
∀ x m, (WhollyDifferent(x,m) → ¬HelpsOrHindersPower(x,m)) ∧ ((GoodFor(x,m) ∨
BadFor(x,m)) → Common(x,m))
~~~

### IVp30

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6120) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6122) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1882)

Selected references  [IVp8](#ivp8) · [IIIp11](#iiip11) · [IIIp4](#iiip4) · [IIIp5](#iiip5)

~~~text
∀ x m, ¬BadByWhatIsShared(x,m) ∧ (BadFor(x,m) → ContraryInThatRespect(x,m))
~~~

### IVp31

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6134) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6135) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1886)

Selected references  [IVp30](#ivp30) · [IIIp6](#iiip6)

~~~text
∀ x m, AgreesInNature(x,m) → Necessary(GoodInThatRespect(x,m))
~~~

### IVp32

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6159) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6161) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1890)

Selected references  [IIIp7](#iiip7) · [IIIp3](#iiip3)

~~~text
∀ m n, BothSubjectToPassions(m,n) → ¬AgreementGroundedInPassivity(m,n)
~~~

### IVp33

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6179) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6182) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1894)

Selected references  [IIId1](#iiid1) · [IIId2](#iiid2) · [IIIp7](#iiip7) · [IIIp56](#iiip56) · [IIIp51](#iiip51)

~~~text
Possible(DiversityThroughPassions) ∧ Possible(InconstancyThroughPassions)
~~~

### IVp34

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6194) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6196) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1898)

Selected references  [IIIp16](#iiip16) · [IIIp32](#iiip32) · [IIIp55](#iiip55) · [IIIp40](#iiip40) · [IIIp39](#iiip39) · [IVp30](#ivp30) · [IIIp59](#iiip59)

~~~text
Possible(∃ m n, BothSubjectToPassions(m,n) ∧ MutuallyOpposed(m,n))
~~~

### IVp35

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6235) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6237) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1902)

Selected references  [IVp33](#ivp33) · [IVp34](#ivp34) · [IIIp3](#iiip3) · [IIId2](#iiid2) · [IVp19](#ivp19) · [IIp41](#iip41) · [IVp31](#ivp31)

Related tests  [SPN-100](texts/Spinoza.md#spn-100)

~~~text
∀ m n, BothGuidedByReason(m,n) → Necessary(AgreeInNatureAsRational(m,n))
~~~

### IVp36

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6299) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6301) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1906)

Selected references  [IVp24](#ivp24) · [IVp26](#ivp26) · [IVp28](#ivp28) · [IIp47](#iip47)

Related tests  [SPN-099](texts/Spinoza.md#spn-099) · [SPN-102](texts/Spinoza.md#spn-102)

~~~text
CommonToAll(HighestGoodOfVirtuous) ∧ Possible(AllEquallyEnjoy(HighestGoodOfVirtuous))
~~~

### IVp37

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6324) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6327) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1910)

Selected references  [IVp35](#ivp35) · [IVp19](#ivp19) · [IVp24](#ivp24) · [IVp26](#ivp26) · [IIp11](#iip11) · [IIp47](#iip47) · [Ip15](#ip15) · [IIIp31](#iiip31) · [IVp36](#ivp36) · [IIIp37](#iiip37) · [IIIad1](#iiiad1)

Related tests  [SPN-101](texts/Spinoza.md#spn-101)

~~~text
∀ m x, PursuesVirtue(m) ∧ DesiresGoodForSelf(m,x) → DesiresForOthers(m,x) ∧
DesireGrowsWithKnowledgeOfGod(m,x)
~~~

### IVp38

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6469) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6475) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1914)

Selected references  [IIp14](#iip14) · [IVp26](#ivp26) · [IVp27](#ivp27)

~~~text
∀ x m, ((ExpandsCapacityToAffect(x,m) ∨ ExpandsCapacityToBeAffected(x,m)) →
UsefulTo(x,m) ∧ UseTracksCapacityGain(x,m)) ∧ (ReducesBodilyCapacity(x,m) →
HarmfulTo(x,m))
~~~

### IVp39

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6483) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6487) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1919)

Selected references  [IIp13](#iip13) · [IVp38](#ivp38) · [IIpost4](#iipost4) · [IIind1](#iiind1) · [IIpost3](#iipost3) · [IIpost6](#iipost6)

~~~text
∀ x m, (PreservesMotionRestRatio(x,m) → GoodFor(x,m)) ∧ (ChangesMotionRestRatio(x,m) →
BadFor(x,m))
~~~

### IVp40

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6531) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6534) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1923)

Selected references  [IVp35](#ivp35) · [IVp26](#ivp26) · [IVp27](#ivp27)

~~~text
∀ x, (PromotesConcord(x) → Useful(x)) ∧ (IntroducesCivicDiscord(x) → Bad(x))
~~~

### IVp41

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6539) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6540) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1927)

Selected references  [IIIp11](#iiip11) · [IVp38](#ivp38)

~~~text
DirectlyGood(Joy) ∧ ¬DirectlyBad(Joy) ∧ DirectlyBad(Sadness)
~~~

### IVp42

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6546) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6548) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1931)

Selected references  [IIIp11](#iiip11) · [IVp39](#ivp39) · [IVp38](#ivp38)

~~~text
¬Possible(Excessive(Cheerfulness)) ∧ AlwaysGood(Cheerfulness) ∧ AlwaysBad(Melancholy)
~~~

### IVp43

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6563) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6565) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1935)

Selected references  [IIIp11](#iiip11) · [IVp6](#ivp6) · [IVp38](#ivp38) · [IVp41](#ivp41) · [IVp5](#ivp5) · [IVp3](#ivp3)

~~~text
Possible(Excessive(LocalPleasure) ∧ Bad(LocalPleasure)) ∧ ((Bad(LocalPleasure) ∨
BadInRespect(Joy)) → Possible(GoodAsCheck(Pain,TheExcess)))
~~~

### IVp44

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6583) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6584) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1941)

Selected references  [IIIp11](#iiip11) · [IVp43](#ivp43) · [IIIp37](#iiip37) · [IVp6](#ivp6) · [IIIad6](#iiiad6)

~~~text
Possible(Excessive(LoveAffect)) ∧ Possible(Excessive(Desire))
~~~

### IVp45

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6618) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6619) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1945)

Selected references  [IIIp39](#iiip39) · [IVp37](#ivp37)

~~~text
¬Possible(Good(Hatred))
~~~

### IVp46

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6665) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6667) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1948)

Selected references  [IVp45](#ivp45) · [IVp19](#ivp19) · [IVp37](#ivp37) · [IIIp43](#iiip43) · [IIIp44](#iiip44) · [IIIp59](#iiip59)

~~~text
∀ m n, GuidedByReason(m) ∧ HostileTo(n,m) →
StrivesAsAbleToRepayWithLoveOrGenerosity(m,n)
~~~

### IVp47

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6687) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6690) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1952)

Selected references  [IVp41](#ivp41) · [IVp43](#ivp43) · [IIIad12](#iiiad12) · [IIIad13](#iiiad13)

~~~text
¬Possible(GoodInItself(Hope)) ∧ ¬Possible(GoodInItself(Fear))
~~~

### IVp48

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6706) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6707) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1956)

Selected references  [IVp26](#ivp26) · [IVp27](#ivp27) · [IIIad21](#iiiad21) · [IIIad22](#iiiad22)

~~~text
AlwaysBad(Overestimation) ∧ AlwaysBad(Underestimation)
~~~

### IVp49

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6710) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6711) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1959)

Selected references  [IIIp41](#iiip41) · [IIIp25](#iiip25) · [IIIad30](#iiiad30) · [IIIad28](#iiiad28)

~~~text
∀ m n, Overestimates(m,n) ∧ PerceivesOverestimation(n,m) → ReadilyMakesProud(n)
~~~

### IVp50

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6720) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6721) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1963)

Selected references  [IVp41](#ivp41) · [IIIp27](#iiip27) · [IVp37](#ivp37) · [IVp27](#ivp27) · [IIIad18](#iiiad18)

~~~text
∀ m, GuidedByReason(m) → BadInItselfFor(Pity,m) ∧ UselessInItselfFor(Pity,m)
~~~

### IVp51

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6750) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6751) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1967)

Selected references  [IIIp59](#iiip59) · [IIIp3](#iiip3) · [IVp37](#ivp37) · [IIIp11](#iiip11) · [IIIad19](#iiiad19)

~~~text
CompatibleWithReason(Favour) ∧ Possible(ArisesFromReason(Favour))
~~~

### IVp52

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6770) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6772) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1971)

Selected references  [IIIp3](#iiip3) · [IIp40](#iip40) · [IIp43](#iip43) · [IIId2](#iiid2) · [IIIad25](#iiiad25)

~~~text
∀ x, Possible(∃ y, SelfContentment(y) ∧ ArisesFromReason(y)) ∧
(HighestSelfContentment(x) → ArisesFromReason(x))
~~~

### IVp53

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6795) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6796) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1976)

Selected references  [IIIp7](#iiip7) · [IIIp55](#iiip55) · [IVp26](#ivp26) · [IIIad26](#iiiad26)

~~~text
¬Virtue(Humility) ∧ ¬ArisesFromReason(Humility)
~~~

### IVp54

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6813) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6815) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1979)

Selected references  [IVp53](#ivp53) · [IIIad27](#iiiad27)

~~~text
∀ m, ¬Virtue(Repentance) ∧ ¬ArisesFromReason(Repentance) ∧ (Repents(m) →
DoublyPowerless(m))
~~~

### IVp55

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6834) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6835) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1983)

Selected references  [IIIad28](#iiiad28) · [IIIad29](#iiiad29)

~~~text
∀ m, (ExtremePride(m) ∨ ExtremeSelfAbasement(m)) → ExtremeSelfIgnorance(m)
~~~

### IVp56

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6837) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6840) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1987)

Selected references  [IVp22](#ivp22) · [IVp24](#ivp24) · [IIp43](#iip43) · [IVd8](#ivd8) · [IVp55](#ivp55)

~~~text
∀ m, (ExtremePride(m) ∨ ExtremeSelfAbasement(m)) → IndicatesExtremeMentalImpotence(m)
~~~

### IVp57

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6858) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6859) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1991)

Selected references  [IIIp13](#iiip13) · [IIIad28](#iiiad28) · [IIIad6](#iiiad6)

~~~text
∀ m, Proud(m) → LikesFlatterersPresent(m) ∧ HatesGenerousPresent(m)
~~~

### IVp58

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6912) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6913) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1995)

Selected references  [IVp37](#ivp37) · [IIIad30](#iiiad30)

~~~text
CompatibleWithReason(Glory) ∧ Possible(ArisesFromReason(Glory))
~~~

### IVp59

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6949) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6951) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1999)

Selected references  [IIIp3](#iiip3) · [IIId2](#iiid2) · [IVp41](#ivp41) · [IVp43](#ivp43) · [IVp45](#ivp45) · [IVp19](#ivp19)

~~~text
∀ m x, DeterminedToActionByPassion(m,x) →
Possible(DeterminedByReasonWithoutPassion(m,x))
~~~

### IVp60

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7001) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7006) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2003)

Selected references  [IVp6](#ivp6) · [IIIp6](#iiip6) · [IIIp7](#iiip7) · [IIIp12](#iiip12)

~~~text
∀ d m, DesireFromPartialJoyOrSadness(d,m) → ¬ConsidersWholeAdvantage(d,m)
~~~

### IVp61

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7025) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7026) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2007)

Selected references  [IIIp3](#iiip3) · [IIId2](#iiid2) · [IIIad1](#iiiad1)

~~~text
∀ d, RationalDesire(d) → ¬Possible(Excessive(d))
~~~

### IVp62

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7041) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7043) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2010)

Selected references  [IIp44](#iip44) · [IIp43](#iip43) · [IIp41](#iip41) · [IId4](#iid4)

~~~text
∀ a b, RationalTemporalVariants(a,b) → EquallyAffected(a,b)
~~~

### IVp63

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7079) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7080) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2013)

Selected references  [IIIp3](#iiip3) · [IIIp59](#iiip59) · [IIIad13](#iiiad13)

~~~text
∀ m, GuidedByFear(m) ∧ DoesGoodToAvoidEvil(m) → ¬GuidedByReason(m)
~~~

### IVp64

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7109) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7110) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2017)

Selected references  [IVp8](#ivp8) · [IIIp6](#iiip6) · [IIIp7](#iiip7) · [IIId2](#iiid2) · [IIIp3](#iiip3) · [IIp29](#iip29) · [IIIad3](#iiiad3)

~~~text
∀ k, KnowledgeOfEvilToken(k) → InadequateCognition(k)
~~~

### IVp65

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7121) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7122) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2020)

Selected references  [IVp63](#ivp63)

~~~text
∀ m x y, GuidedByReason(m) → (GreaterGood(x,y) → Prefers(m,x,y)) ∧ (LesserEvil(x,y) →
Prefers(m,x,y))
~~~

### IVp66

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7137) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7139) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2024)

Selected references  [IVp62](#ivp62) · [IVp65](#ivp65)

~~~text
∀ m x y, GuidedByReason(m) → (GreaterFutureGoodVsPresent(x,y) → Prefers(m,x,y)) ∧
(LesserPresentEvilVsFuture(x,y) → Prefers(m,x,y))
~~~

**Target** · [Preference across times](../corpus/ethics/Bridges.lean#L135)

### IVp67

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7162) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7164) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2029)

Selected references  [IVp63](#ivp63) · [IVp24](#ivp24)

~~~text
∀ m, FreeHuman(m) → ThinksLeastOf(m,Death) ∧ MeditatesOnLifeNotDeath(m)
~~~

### IVp68

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7171) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7173) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2033)

Selected references  [IVp64](#ivp64)

~~~text
∀ m, BornFreeAndStillFree(m) → ¬FormsConceptOfGoodOrEvil(m)
~~~

### IVp69

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7202) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7203) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2036)

Selected references  [IVp7](#ivp7) · [IVp5](#ivp5) · [IVp3](#ivp3) · [IIIp59](#iiip59) · [IIIad40](#iiiad40) · [IIIad41](#iiiad41)

~~~text
∀ m, FreeHuman(m) → EqualVirtueInAvoidingAndOvercomingDanger(m)
~~~

### IVp70

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7220) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7223) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2039)

Selected references  [IIIp39](#iiip39) · [IIIp42](#iiip42) · [IVp37](#ivp37)

~~~text
∀ m, FreeAmongIgnorant(m) → TriesAsAbleToDeclineTheirBenefits(m)
~~~

### IVp71

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7246) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7247) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2042)

Selected references  [IVp35](#ivp35) · [IVp37](#ivp37) · [IIIad34](#iiiad34)

~~~text
∀ m n, MostGratefulToEachOther(m,n) → FreeHuman(m) ∧ FreeHuman(n)
~~~

### IVp72

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7267) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7268) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2046)

Selected references  [IVp24](#ivp24) · [IVp31](#ivp31)

~~~text
∀ m, FreeHuman(m) → NeverActsDeceitfully(m) ∧ AlwaysActsInGoodFaith(m)
~~~

### IVp73

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7285) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7289) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2050)

Selected references  [IVp63](#ivp63) · [IVp66](#ivp66) · [IVp37](#ivp37)

Related tests  [SPN-103](texts/Spinoza.md#spn-103) · [SPN-104](texts/Spinoza.md#spn-104)

~~~text
∀ m, GuidedByReason(m) → FreerUnderCommonDecisionThanAlone(m)
~~~

## Part V

*De potentia intellectus*

[Foundations](#foundations) · [I](#part-i) · [II](#part-ii) · [III](#part-iii) · [IV](#part-iv) · [V](#part-v)

[Vp1](#vp1) · [Vp2](#vp2) · [Vp3](#vp3) · [Vp4](#vp4) · [Vp5](#vp5) · [Vp6](#vp6) · [Vp7](#vp7) · [Vp8](#vp8) · [Vp9](#vp9) · [Vp10](#vp10)

[Vp11](#vp11) · [Vp12](#vp12) · [Vp13](#vp13) · [Vp14](#vp14) · [Vp15](#vp15) · [Vp16](#vp16) · [Vp17](#vp17) · [Vp18](#vp18) · [Vp19](#vp19) · [Vp20](#vp20)

[Vp21](#vp21) · [Vp22](#vp22) · [Vp23](#vp23) · [Vp24](#vp24) · [Vp25](#vp25) · [Vp26](#vp26) · [Vp27](#vp27) · [Vp28](#vp28) · [Vp29](#vp29) · [Vp30](#vp30)

[Vp31](#vp31) · [Vp32](#vp32) · [Vp33](#vp33) · [Vp34](#vp34) · [Vp35](#vp35) · [Vp36](#vp36) · [Vp37](#vp37) · [Vp38](#vp38) · [Vp39](#vp39) · [Vp40](#vp40)

[Vp41](#vp41) · [Vp42](#vp42)

### Vp1

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7713) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7716) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2053)

Selected references  [IIp7](#iip7) · [IIp6](#iip6) · [IIp18](#iip18) · [IIIp2](#iiip2)

~~~text
∀ m, HumanMind(m) → SameOrderingOfThoughtsAndBodilyAffections(m,BodyOf(m))
~~~

### Vp2

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7725) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7731) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2057)

Selected references  [IIIad6](#iiiad6) · [IIIad7](#iiiad7)

~~~text
∀ a x, DetachedAndReassociated(a,x) → DissolvedLoveHateAndVacillationToward(a,x)
~~~

### Vp3

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7737) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7739) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2061)

Selected references  [IIp21](#iip21) · [IIIp3](#iiip3) · [IIIgd1](#iiigd1)

Related tests  [SPN-105](texts/Spinoza.md#spn-105) · [SPN-127](texts/Spinoza.md#spn-127)

~~~text
∀ a m t, Passion(a) ∧ FormsClearDistinctIdeaAt(m,a,t) → CeasesToBePassiveAt(a,t)
~~~

### Vp4

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7748) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7750) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2065)

Selected references  [IIp38](#iip38) · [IIp12](#iip12) · [IIp13](#iip13) · [IIlem2](#iilem2)

Related tests  [SPN-106](texts/Spinoza.md#spn-106) · [SPN-107](texts/Spinoza.md#spn-107)

~~~text
∀ e, BodilyAffection(e) → Possible(∃ i, ClearDistinctConceptOf(i,e))
~~~

### Vp5

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7803) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7806) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2069)

Selected references  [IIIp49](#iiip49) · [IVp11](#ivp11) · [IIp35](#iip35)

~~~text
∀ a b, SimplyImaginedWithoutModalQualification(a) ∧ OtherThingsEqual(a,b) →
AtLeastAsStrong(a,b)
~~~

### Vp6

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7817) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7819) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2073)

Selected references  [Ip29](#ip29) · [Ip28](#ip28) · [Vp5](#vp5) · [IIIp48](#iiip48)

~~~text
∀ m n, UnderstandsMoreAsNecessary(m,n) → MorePowerOverAffects(m,n) ∧ SuffersLess(m,n)
~~~

### Vp7

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7841) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7844) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2077)

Selected references  [IIp17](#iip17) · [IVp6](#ivp6) · [IVp9](#ivp9) · [IIp40](#iip40) · [IIp38](#iip38) · [Va1](#va1)

~~~text
∀ a b, RationalAffect(a) ∧ AffectTowardAbsentSingular(b) → StrongerOverTime(a,b)
~~~

### Vp8

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7867) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7868) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2081)

Selected references  [IIIp7](#iiip7) · [IVp5](#ivp5)

~~~text
∀ a b, MoreConcurrentExcitingCauses(a,b) → Stronger(a,b)
~~~

### Vp9

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7874) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7879) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2084)

Selected references  [IVp26](#ivp26) · [IVp27](#ivp27) · [IIIp7](#iiip7) · [IIp11](#iip11) · [IIIp48](#iiip48)

~~~text
∀ a b, EqualIntensity(a,b) ∧ MoreDistinctCausesConsideredTogether(a,b) →
LessHarmful(a,b) ∧ LessPassiveUnder(a,b) ∧ LessPerCause(a,b)
~~~

### Vp10

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7897) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7900) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2089)

Selected references  [IVp30](#ivp30) · [IVp27](#ivp27) · [IVp26](#ivp26) · [IIp40](#iip40) · [IIp47](#iip47) · [Vp1](#vp1)

~~~text
∀ m t, UntroubledByContraryAffects(m,t) → CanOrderBodilyAffectionsByIntellect(m,t)
~~~

### Vp11

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7984) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7986) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2093)

Selected references  [Vp8](#vp8)

~~~text
∀ x y, ImageRelatedToMoreThings(x,y) → MoreFrequent(x,y) ∧ OccupiesMindMore(x,y)
~~~

### Vp12

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7992) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7994) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2097)

Selected references  [IIp40](#iip40) · [Vp11](#vp11) · [IIp18](#iip18)

~~~text
∀ x y, ClearDistinctObjectImage(x) ∧ OtherImage(y) → EasierToAssociateWith(x,y)
~~~

### Vp13

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8005) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8006) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2101)

Selected references  [IIp18](#iip18)

~~~text
∀ x y, LinkedToMoreImages(x,y) → MoreFrequent(x,y)
~~~

### Vp14

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8009) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8011) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2104)

Selected references  [Vp4](#vp4) · [Ip15](#ip15)

Related tests  [SPN-108](texts/Spinoza.md#spn-108)

~~~text
∀ m, Mind(m) → Possible(∀ e, BodilyAffectionOf(e,m) → ReferredToIdeaOfGod(m,e))
~~~

### Vp15

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8015) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8017) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2108)

Selected references  [IIIp53](#iiip53) · [Vp14](#vp14) · [IIIad6](#iiiad6)

Related tests  [SPN-109](texts/Spinoza.md#spn-109)

~~~text
∀ m, ClearlyUnderstandsSelfAndAffects(m) → Loves(m,God) ∧ LoveTracksUnderstanding(m,God)
~~~

### Vp16

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8023) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8024) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2112)

Selected references  [Vp14](#vp14) · [Vp15](#vp15) · [Vp11](#vp11)

~~~text
∀ a, LoveFromClearSelfUnderstanding(a) → Necessary(OccupiesMindMost(a))
~~~

### Vp17

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8029) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8031) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2116)

Selected references  [IIp32](#iip32) · [IId4](#iid4) · [Ip20](#ip20) · [IIIgd1](#iiigd1) · [IIIad2](#iiiad2) · [IIIad3](#iiiad3)

Related tests  [SPN-110](texts/Spinoza.md#spn-110)

~~~text
Passionless(God) ∧ ¬AffectedBy(God,Joy) ∧ ¬AffectedBy(God,Sadness)
~~~

### Vp18

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8043) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8044) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2120)

Selected references  [IIp46](#iip46) · [IIp47](#iip47) · [IIIp3](#iiip3) · [IIIp59](#iiip59) · [IIIad7](#iiiad7)

~~~text
∀ m, Human(m) → ¬Possible(Hates(m,God))
~~~

### Vp19

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8060) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8061) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2124)

Selected references  [Vp17](#vp17) · [IIIp19](#iiip19) · [IIIp28](#iiip28)

~~~text
∀ m, Loves(m,God) → ¬Possible(StrivesForReciprocalLove(m,God))
~~~

### Vp20

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8066) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8069) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2128)

Selected references  [IVp28](#ivp28) · [IVp36](#ivp36) · [IVp37](#ivp37) · [Vp18](#vp18) · [IIIp35](#iiip35) · [IIIp31](#iiip31) · [IIIad23](#iiiad23)

~~~text
∀ a, LoveFromClearSelfUnderstanding(a) → ¬Possible(TaintedByEnvyOrJealousy(a)) ∧
StrengthenedByImaginedFellowship(a)
~~~

### Vp21

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8152) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8154) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2132)

Selected references  [IIp8](#iip8) · [IIp26](#iip26) · [IIp17](#iip17) · [IIp18](#iip18)

Related tests  [SPN-111](texts/Spinoza.md#spn-111)

~~~text
∀ m t, ImaginesOrRemembersAt(m,t) → BodyEnduresAt(BodyOf(m),t)
~~~

**Countermodel** · [Change recall while fixing the eternal remainder](../corpus/ethics/Models.lean#L113)

### Vp22

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8165) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8167) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2136)

Selected references  [Ip25](#ip25) · [Ia4](#ia4) · [Ip16](#ip16) · [IIp3](#iip3)

~~~text
∀ b, HumanBody(b) → Necessary(∃ i, IdeaInGod(i) ∧ ExpressesEternalAspectOfEssence(i,b))
~~~

### Vp23

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8174) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8176) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2140)

Selected references  [Vp22](#vp22) · [IIp13](#iip13) · [IIp8](#iip8)

Related tests  [SPN-112](texts/Spinoza.md#spn-112) · [SPN-113](texts/Spinoza.md#spn-113)

~~~text
∀ m, HumanMind(m) → ¬Possible(WhollyDestroyedWithBody(m)) ∧ (∃ x, RemainsOf(x,m) ∧
Eternal(x))
~~~

**Consequence** · [An eternal remainder without recall](../corpus/ethics/Bridges.lean#L151)

### Vp24

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8210) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8212) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2144)

Selected references  [Ip25](#ip25)

~~~text
∀ m n, MoreUnderstandingOfSingulars(m,n) → MoreUnderstandingOfGod(m,n)
~~~

### Vp25

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8214) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8215) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2147)

Selected references  [IIp40](#iip40) · [Vp24](#vp24) · [IVp28](#ivp28) · [IVd8](#ivd8) · [IIIp7](#iiip7)

Related tests  [SPN-114](texts/Spinoza.md#spn-114)

~~~text
HighestStrivingOfMind = ThirdKindUnderstanding ∧ HighestVirtueOfMind =
ThirdKindUnderstanding
~~~

### Vp26

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8226) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8228) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2151)

Selected references  [IIIad1](#iiiad1)

~~~text
∀ m n, MoreAptForThirdKind(m,n) → GreaterDesireForThirdKind(m,n)
~~~

### Vp27

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8234) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8235) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2154)

Selected references  [IVp28](#ivp28) · [Vp25](#vp25) · [Vp24](#vp24) · [IIp43](#iip43) · [IIIad2](#iiiad2) · [IIIad25](#iiiad25)

Related tests  [SPN-115](texts/Spinoza.md#spn-115)

~~~text
∀ m, ThirdKindUnderstandingIn(m) → HighestSelfContentmentArises(m)
~~~

### Vp28

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8247) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8249) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2157)

Selected references  [IIp40](#iip40) · [IIIad1](#iiiad1)

Related tests  [SPN-116](texts/Spinoza.md#spn-116)

~~~text
¬Possible(Generates(FirstKindKnowledge,DesireForThirdKind)) ∧
Possible(Generates(SecondKindKnowledge,DesireForThirdKind))
~~~

### Vp29

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8263) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8266) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2162)

Selected references  [Vp21](#vp21) · [IIp26](#iip26) · [Id8](#id8) · [IIp44](#iip44) · [Vp23](#vp23) · [IIp13](#iip13)

~~~text
∀ m x, UnderstandsEternally(m,x) → ThroughEternalBodilyEssence(m,x) ∧
¬ThroughPresentBodilyExistence(m,x)
~~~

### Vp30

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8293) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8296) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2166)

Selected references  [Id8](#id8)

~~~text
∀ m, KnowsSelfAndBodyEternally(m) → Necessary(Knows(m,God)) ∧ KnowsInAndThroughGod(m)
~~~

### Vp31

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8304) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8306) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2170)

Selected references  [Vp29](#vp29) · [Vp21](#vp21) · [Vp23](#vp23) · [Vp30](#vp30) · [IIp46](#iip46) · [IIp40](#iip40) · [IIId1](#iiid1)

~~~text
∀ k m, ThirdKindKnowledgeOf(k,m) → FormalCauseAsEternal(m,k)
~~~

### Vp32

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8332) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8334) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2173)

Selected references  [Vp27](#vp27) · [Vp30](#vp30) · [IIIad25](#iiiad25)

Related tests  [SPN-117](texts/Spinoza.md#spn-117)

~~~text
∀ m x, UnderstandsByThirdKind(m,x) → DelightsIn(m,x) ∧
AccompaniedByIdeaOfGodAsCause(m,x)
~~~

### Vp33

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8347) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8350) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2177)

Selected references  [Vp31](#vp31) · [Ia3](#ia3)

Related tests  [SPN-118](texts/Spinoza.md#spn-118)

~~~text
∀ a, IntellectualLoveFromThirdKind(a) → Eternal(a)
~~~

### Vp34

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8364) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8365) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2180)

Selected references  [IIp17](#iip17) · [IIp16](#iip16) · [Vp21](#vp21) · [IIIgd1](#iiigd1)

~~~text
∀ m t, SubjectToPassionsAt(m,t) → BodyEnduresAt(BodyOf(m),t)
~~~

**Target** · [Embodied passions](../corpus/ethics/Bridges.lean#L144)

### Vp35

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8384) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8385) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2183)

Selected references  [Id6](#id6) · [IId6](#iid6) · [IIp3](#iip3) · [Ip11](#ip11) · [Id1](#id1) · [Vp32](#vp32)

Related tests  [SPN-119](texts/Spinoza.md#spn-119)

~~~text
(∃ a, IntellectualLoveOf(a,God,God) ∧ Infinite(a))
~~~

### Vp36

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8391) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8396) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2186)

Selected references  [Vp32](#vp32) · [IIIp3](#iiip3) · [Ip25](#ip25) · [IIp11](#iip11) · [Vp35](#vp35)

Related tests  [SPN-120](texts/Spinoza.md#spn-120) · [SPN-121](texts/Spinoza.md#spn-121)

~~~text
∀ m a, HumanMind(m) ∧ IntellectualLoveOfMindTowardGod(m,a) → a =
DivineSelfLoveAsExplainedThroughEternalEssenceOf(m) ∧ PartOf(a,InfiniteDivineLove)
~~~

### Vp37

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8437) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8441) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2191)

Selected references  [Vp33](#vp33) · [Vp29](#vp29)

~~~text
∀ a x, IntellectualLoveFromThirdKind(a) ∧ Thing(x) → ¬ContraryTo(x,a) ∧
¬Possible(Removes(x,a))
~~~

### Vp38

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8452) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8455) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2195)

Selected references  [IIp11](#iip11) · [Vp23](#vp23) · [Vp29](#vp29) · [Vp37](#vp37) · [IVp30](#ivp30)

Related tests  [SPN-122](texts/Spinoza.md#spn-122)

~~~text
∀ m n, MoreUnderstoodBySecondAndThirdKinds(m,n) → LessPassivityToBadAffects(m,n) ∧
LessFearOfDeath(m,n)
~~~

### Vp39

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8475) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8478) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2199)

Selected references  [IVp38](#ivp38) · [IVp30](#ivp30) · [Vp10](#vp10) · [Vp14](#vp14) · [Vp15](#vp15) · [Vp16](#vp16) · [Vp33](#vp33)

~~~text
∀ m, Human(m) ∧ HighlyCapableBody(BodyOf(m)) → GreatestPartEternal(MindOf(m))
~~~

### Vp40

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8515) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8517) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2203)

Selected references  [IId6](#iid6) · [IIIp3](#iiip3)

~~~text
∀ x y, (MorePerfect(x,y) → MoreActive(x,y) ∧ LessPassive(x,y)) ∧ (MoreActive(x,y) →
MorePerfect(x,y))
~~~

### Vp41

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8539) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8542) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2207)

Selected references  [IVp22](#ivp22) · [IVp24](#ivp24)

Related tests  [SPN-123](texts/Spinoza.md#spn-123)

~~~text
EvenWithoutKnowingEternity(Primary(Piety) ∧ Primary(Religion) ∧ Primary(StrengthOfMind)
∧ Primary(Generosity))
~~~

### Vp42

[Latin](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8576) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8579) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2212)

Selected references  [Vp36](#vp36) · [Vp32](#vp32) · [IIIp59](#iiip59) · [IIIp3](#iiip3) · [IVd8](#ivd8) · [Vp3](#vp3) · [Vp38](#vp38)

Related tests  [SPN-124](texts/Spinoza.md#spn-124) · [SPN-125](texts/Spinoza.md#spn-125) · [SPN-126](texts/Spinoza.md#spn-126) · [SPN-128](texts/Spinoza.md#spn-128) · [SPN-129](texts/Spinoza.md#spn-129) · [SPN-131](texts/Spinoza.md#spn-131) · [SPN-133](texts/Spinoza.md#spn-133) · [SPN-134](texts/Spinoza.md#spn-134)

~~~text
Blessedness = VirtueItself ∧ ¬RewardOf(Blessedness,VirtueItself) ∧
¬BecauseOf(EnjoyBlessedness,RestrainAppetites) ∧
BecauseOf(CanRestrainAppetites,EnjoyBlessedness)
~~~
