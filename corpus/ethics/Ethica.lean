/-! Generated from foundations.jsonl and propositions.jsonl by index.py.
Each declaration defines a proposition relative to an interpretation.
Proofs of selected conditional reconstructions are in ../chapters/Spinoza.lean.
-/
namespace Ethica.Text

inductive Prop0 where
  | DiversityThroughPassions
  | InconstancyThroughPassions
  | OtherOrderOfProduction
  | OtherProductionByGod

inductive Prop1 where
  | AbsentContingentObject
  | AbsoluteWillIn
  | AbsolutelyInfinite
  | ActiveAffect
  | ActsFromOwnLawsAlone
  | ActualIntellect
  | AdequateAndPerfect
  | AdequateIdea
  | AdmitsVariationInSpeed
  | Affect
  | AffectTowardAbsentSingular
  | AffectedWithoutPowerChange
  | AllEquallyEnjoy
  | AltersOrAssistsOrRestrainsPower
  | AlwaysActsInGoodFaith
  | AlwaysBad
  | AlwaysGood
  | Ambition
  | Anger
  | AppetiteForTheAction
  | ArisesFromReason
  | AsManySpeciesAsAffectingObjects
  | AtRest
  | Avarice
  | Aversion
  | AvoidanceCheckedByWonderAtFearedEvil
  | Bad
  | BadInRespect
  | BasicOrDerivativeAffect
  | Benevolence
  | BeyondDistinctTemporalRange
  | BodilyAffection
  | Body
  | BornFreeAndStillFree
  | CanHinderUnderstanding
  | CanMoveAndArrangeExternalBodiesInManyWays
  | CauseImaginedAbsent
  | CauseImaginedPresent
  | CertainlyKnownBad
  | CertainlyKnownGood
  | CertainlyKnownToPreventAttainingAGood
  | CertainlyKnownUsefulToUs
  | CheckedByManyPassionateDesires
  | ClearlyUnderstandsSelfAndAffects
  | CommonToAll
  | CommunicateMotionInFixedRatio
  | Compassion
  | CompatibleWithReason
  | Compelled
  | ComposedOfManyDiverseComplexIndividuals
  | ComposedOfManyIdeas
  | CompositeIndividual
  | ComprehendsDivineAttributesAndModes
  | Conceivable
  | ConceivableAsAbsent
  | ConceivedInDivinePower
  | ConceivedThroughSelf
  | Confidence
  | ConfusedIdeaAffirmingChangedBodilyForce
  | ConstrainedTogether
  | ContemplatesSelfAndPower
  | Contempt
  | Contingent
  | ContingentByEssenceAlone
  | ContingentMoralDesire
  | Courtesy
  | Cowardly
  | Cruelty
  | Daring
  | Derision
  | DesireAndLoveOfBodilyUnion
  | DesireCheckedByFearOfDangerPeersFace
  | DesireFromJoy
  | DesireFromSadness
  | DesireFromTrueMoralKnowledge
  | DesireOrEndeavourToReturnLovingBenefit
  | DesiresActualExistenceAndActivity
  | DesiresBlessedActivityAndLife
  | Despair
  | DeterminatelyExpressesDivineEssence
  | DeterminedByDivineNecessity
  | DeterminedToAct
  | DeterminesThoughtInOneDirection
  | Devotion
  | Diminished
  | DirectedToAdmiredPerson
  | DirectedToSomeoneBenefitingAnother
  | DirectedToSomeoneHarmingAnother
  | DirectlyBad
  | DirectlyGood
  | Dissolved
  | DoesGoodToAvoidEvil
  | DoublyPowerless
  | Drunkenness
  | EffectFollows
  | Emulation
  | EndForWhichWeAct
  | Envy
  | EqualVirtueInAvoidingAndOvercomingDanger
  | EquallyInPartAndWhole
  | EssenceEntailsBeing
  | EssenceEntailsNecessaryExistence
  | Eternal
  | Excessive
  | ExclusiveGood
  | ExistenceConceivedAsFollowingNecessarilyFromDefinition
  | Exists
  | ExistsByOwnNecessity
  | ExpressesEternalInfiniteEssence
  | ExternallyDeterminedToBeingAndAction
  | ExtremePride
  | ExtremeSelfAbasement
  | ExtremeSelfIgnorance
  | FalseIdea
  | FindNecessityOfAbsenceInEssence
  | FindNecessityOfBeingInEssence
  | FiniteDeterminate
  | FiniteDurationInvolved
  | FiniteInKind
  | FirstKind
  | FixedImageWithoutAssociations
  | ForSakeOfSomethingElse
  | FormsConceptOfGoodOrEvil
  | Free
  | FreeAmongIgnorant
  | FreeCause
  | FreeHuman
  | FreerUnderCommonDecisionThanAlone
  | FromAdequateIdeasAlone
  | FromContemplatingOwnWeakness
  | FromContemplatingSelfAndPower
  | FromDoubtfulPastOrFuture
  | FromHateToHarmHatedPerson
  | FromImaginedContemptibleFeatureOfHatedObject
  | FromImaginingTheSameDesireInOthers
  | FromInadequateIdeasAlone
  | FromOwnActImaginedPraised
  | FromPastOrFutureWithDoubtRemoved
  | FutureMoralDesire
  | Gaudium
  | GladAtOthersSuccessAndSadAtMisfortune
  | Gluttony
  | Good
  | GoodInItself
  | Gratitude
  | GreatestPartEternal
  | GroundsError
  | GuidedByFear
  | GuidedByReason
  | HasAllIntrinsicMarksOfTruth
  | HasFluidSoftAndHardParts
  | HatesGenerousPresent
  | HighestSelfContentment
  | HighestSelfContentmentArises
  | HighlyCapableBody
  | Human
  | HumanBody
  | HumanEssenceDeterminedToActionByAffection
  | HumanMind
  | Idea
  | IdeaInGod
  | Image
  | ImageOfClearlyUnderstoodObject
  | ImaginesAbsencesMoreThanPresences
  | ImaginesImpotence
  | ImmoderateDesireAndLoveOfDrinking
  | ImmoderateDesireAndLoveOfWealth
  | ImmoderateDesireForGlory
  | ImmoderateDesireOrLoveOfFeasting
  | ImpotentInThatRespect
  | InConsternation
  | InadequateCognition
  | InadequateIdea
  | InadequateWithPrivation
  | Inclination
  | Inconstant
  | IndefiniteDurationInvolved
  | IndicatesExtremeMentalImpotence
  | Indignation
  | Indivisible
  | Infinite
  | InfiniteIdeaOfGod
  | InfinitelyManyAttributes
  | IntellectualLoveFromThirdKind
  | IntroducesCivicDiscord
  | IsDesire
  | IsFavour
  | IsFear
  | IsGlory
  | IsHate
  | IsHope
  | IsHumility
  | IsJoy
  | IsLove
  | IsPity
  | IsPride
  | IsRepentance
  | IsSadness
  | JoyGrowsWithDistinctness
  | KindOfKnowledge
  | KnowledgeOfEvilToken
  | KnowsInAndThroughGod
  | KnowsSelfAndBodyEternally
  | LikesFlatterersPresent
  | LimitedPersistencePower
  | Longing
  | Love
  | LoveFromClearSelfUnderstanding
  | Lust
  | ManyChangesWithRetainedTracesAndImages
  | ManyPerceptionsPossible
  | MeditatesOnLifeNotDeath
  | MentalAction
  | Mind
  | Mode
  | MoreEasilyCheckedByPresentPleasures
  | Moving
  | MultiplyAffectedFromOutside
  | NaturaNaturans
  | NaturaNaturata
  | NecessaryCause
  | NecessaryConsequenceOfGod
  | NecessaryInfinite
  | NeglectsPreservation
  | NeverActsDeceitfully
  | ObjectImaginedContingent
  | ObjectImaginedFree
  | ObjectImaginedNecessary
  | ObjectImaginedNonNecessary
  | ObjectImaginedPast
  | ObjectImaginedPossible
  | OccupiesMindMost
  | OnlyConceivableAdequately
  | OnlySelfExplainedChanges
  | OperatesAsAffect
  | OtherImage
  | OverestimationAffect
  | OvervaluesAnotherFromLove
  | OvervaluesSelfFromSelfLove
  | PartOfNature
  | PartsRedirectedPreservingCommunication
  | PartsResizedPreservingMotionRestRatio
  | Passion
  | Passionless
  | PassiveInsofarDependentPartOfNature
  | PerceivedAsMultiplyAffected
  | PerceivesIdeasOfBodilyAffections
  | PossibleRelativeToCauses
  | PowerLowered
  | PowerRaised
  | PreservationNeedsManyRegeneratingBodies
  | Primary
  | PromotesConcord
  | PromotesUnderstanding
  | Proud
  | PursuesVirtue
  | RationalAffect
  | RationalDesire
  | ReadilyMakesProud
  | Rebounds
  | RegressOfCauses
  | RegressOfIdeaCauses
  | Rejoices
  | RejoicesWithIdeaOfSelfAsCause
  | RelatedInPartFourToStrengthOrGenerosity
  | RelatedToPastPresentOrFutureImage
  | Remorse
  | RemovedByTruthAsSuch
  | Repents
  | ReplacedByEquallyManyLikeParts
  | RetainsNatureAndForm
  | Revenge
  | SadAtOthersSuccessAndGladAtMisfortune
  | Saddened
  | SaddenedWithIdeaOfSelfAsCause
  | SecondKind
  | SelfAbasement
  | SelfCause
  | SelfContentment
  | SelfDeterminedAlone
  | SensedOrPerceivedByUs
  | Shame
  | Simple
  | SimplyImaginedWithoutModalQualification
  | Singular
  | StillMoreEasilyCheckedByPresentDesires
  | StrengthenedByImaginedFellowship
  | StrivesAsFarAsItCanToPersist
  | StrivesIndefinitely
  | StrivesToPersist
  | Sub
  | SubstantialBeingEssentialTo
  | SurpassedWithoutBoundByExternalPowers
  | SustainedByMemoryAndCheckedByOtherMemories
  | TaintedByEnvyOrJealousy
  | TeachesTruthDistinction
  | TemporallyQualifiedAffect
  | Thing
  | Thinks
  | ThirdKind
  | ThirdKindUnderstandingIn
  | Timidity
  | ToActDespiteDangerFearedByPeers
  | ToAvoidGreaterFearedEvilByLesser
  | ToBenefitPersonPitied
  | ToHarmInReturnFromReciprocalHate
  | ToHarmOneLovedOrPitied
  | ToPleaseAndAvoidDispleasingOthers
  | TransitionToGreaterPerfection
  | TransitionToLesserPerfection
  | TriesAsAbleToDeclineTheirBenefits
  | TrueCognition
  | TrueIdea
  | TrueMoralKnowledge
  | UnderestimationAffect
  | UndervaluesAnotherFromHate
  | UndervaluesSelfFromSadness
  | UnknownWhetherCausesDeterminedToProduce
  | Useful
  | Virtue
  | WholeMotionVariesWithPartsAndRelationsPreserved
  | WhollyDestroyedWithBody
  | Will
  | WithIdeaOfAccidentalCause
  | WithIdeaOfActImaginedBlamed
  | WithIdeaOfExternalCause
  | WithIdeaOfHarmToOtherImaginedSimilar
  | WithIdeaOfOwnActBelievedFree
  | WithIdeaOfUnexpectedPast
  | WithinInfiniteIntellect
  | Wonder

inductive Prop2 where
  | AccidentalCause
  | AccompaniedByIdeaOfGodAsCause
  | ActiveInRespect
  | ActsAbsolutelyFromVirtue
  | ActsIn
  | AdequateCause
  | AdequateIn
  | AdequateKnowledge
  | AffectedBy
  | AffectionOf
  | AffirmsActingPowerOfMind
  | AgreeInNatureAsRational
  | AgreementGroundedInPassivity
  | AgreesInNature
  | AgreesWith
  | AlsoAffected
  | AtLeastAsStrong
  | Attr
  | AverseToDoing
  | AvoidsByNature
  | AwareOf
  | BadByWhatIsShared
  | BadFor
  | BadInItselfFor
  | BecauseOf
  | BeingWithout
  | BelongsToEssence
  | BenefitsFromLoveOrHopeOfGlory
  | BodilyAffectionOf
  | BodyEnduresAt
  | BodyMindPair
  | BothGuidedByReason
  | BothKnownAbsent
  | BothSubjectToPassions
  | CanBeClearlyAndDistinctlyPerceivedThrough
  | CanBeUnderstoodThroughAlone
  | CanLimit
  | CanOrderBodilyAffectionsByIntellect
  | CannotBeOrBeConceivedWithout
  | CauseReassigned
  | CauseShared
  | Causes
  | CeasesToBePassiveAt
  | ChangesMotionRestRatio
  | ChangesSurfaceOf
  | ClearAndDistinctIn
  | ClearDistinctConceptOf
  | CoexistInSameSubjectAsSuch
  | Common
  | Compels
  | CompleteReversalToHate
  | Component
  | ConceivablyPriorTo
  | ConceivedThrough
  | ConceivedWithout
  | ConflictingAffects
  | ConfusedIn
  | ConfusedInIsolation
  | ConsidersByReason
  | ConsidersWholeAdvantage
  | ConstitutesEssence
  | ContraryInThatRespect
  | ContraryTo
  | CountedAsOneSingularInThatAction
  | DefinesPowerOf
  | DelightsIn
  | DependsOn
  | DependsOnBothNatures
  | DesireFromPartialJoyOrSadness
  | DesireGrowsWithKnowledgeOfGod
  | DesiresForOthers
  | DesiresGoodForSelf
  | Destroys
  | DetachedAndReassociated
  | DeterminateCause
  | DeterminedAsInadequate
  | DeterminedByReasonWithoutPassion
  | DeterminedByUnderstanding
  | DeterminedTo
  | DeterminedToActionByPassion
  | DeterminesBeingAndAction
  | DeterminesBody
  | DeterminesMotionOrRest
  | DeterminesThought
  | DeterminesVolition
  | Did
  | DiffByAttr
  | DiffByMode
  | DifferentBodies
  | DisjointAttrs
  | DissolvedLoveHateAndVacillationToward
  | DistinguishedByMotionRestOrSpeed
  | DistinguishedBySubstance
  | EffectOfNature
  | Efficient
  | EntailsDivisibility
  | Envies
  | EqualAnglesOfIncidenceAndReflection
  | EqualCausalGround
  | EqualIntensity
  | EqualOtherCauses
  | EquallyAffected
  | EquallyThroughoutThoseBodies
  | EternalThrough
  | EventInOrFrom
  | ExcludesBeingOf
  | ExpandsCapacityToAffect
  | ExpandsCapacityToBeAffected
  | ExplainsEssence
  | ExpressesEternalAspectOfEssence
  | ExternalAffectionBy
  | ExternalSingular
  | ExternalTo
  | FearsWorseFromBenefit
  | FearsWorseFromHarm
  | FollowsAbsolutely
  | FollowsFromAdequateIdeas
  | FollowsFromNature
  | FormalCauseAsEternal
  | FormedByUsAsConceptOf
  | FormerlyExclusive
  | FormsAsThinking
  | Generates
  | GivenTogetherNecessarily
  | GoodAsCheck
  | GoodFor
  | GoodInThatRespect
  | GreaterDesireForThirdKind
  | GreaterFutureGoodVsPresent
  | GreaterGood
  | GreaterJoySadnessLoveOrHate
  | GreaterPerceptiveCapacity
  | GreaterPowerAndStrivingToPersist
  | GroundOfFalsity
  | HabitualJoyFrom
  | HabitualSadnessFrom
  | HappensIn
  | HarderToRearrange
  | HarmfulTo
  | HasIdeaOf
  | HateCompletelyOvercomeByLove
  | Hates
  | HatredGrows
  | HatredIncreasesWithPriorLove
  | HelpsOrHindersPower
  | HindersPower
  | HostileTo
  | IdeaIn
  | IdeaWithoutOtherModes
  | ImageRelatedToMoreThings
  | ImaginedEquallyDistantInTime
  | ImaginedTemporallyNearer
  | Imagines
  | ImaginesDestroyed
  | ImaginesHatedBy
  | ImaginesLovedBy
  | ImaginesOrRemembersAt
  | ImaginesPreserved
  | ImaginesPublicAversionTo
  | ImaginesPublicJoyAt
  | ImaginesPublicSadnessAt
  | ImmanentCause
  | ImmediatelyRecalls
  | In
  | InadequateIn
  | Individuals
  | IndividualsJointlyCauseOneEffect
  | InfiniteThrough
  | IntellectPerceivesAsConstitutingEssence
  | IntellectualLoveOfMindTowardGod
  | Involves
  | InvolvesAdequateKnowledge
  | InvolvesAsIdea
  | JoyAtImaginedHarmToHated
  | JudgesBad
  | JudgesGood
  | Knows
  | KnowsExistence
  | LargerContactSurfaces
  | LaterAffected
  | LaterImagines
  | LessFearOfDeath
  | LessHarmful
  | LessPassive
  | LessPassiveUnder
  | LessPassivityToBadAffects
  | LessPerCause
  | LesserEvil
  | LesserPresentEvilVsFuture
  | LikeSelf
  | LinkedToMoreImages
  | LoveRemovesHate
  | LoveTracksUnderstanding
  | Loves
  | MatchedLoveOrHate
  | MeasuredByOwnStrivingAlone
  | MeasuredByRelativeExternalPower
  | Member
  | ModeOf
  | ModeUnder
  | ModifiedBy
  | MoreActive
  | MoreAptForThirdKind
  | MoreAttributes
  | MoreConcurrentExcitingCauses
  | MoreDispositions
  | MoreDistinctCausesConsideredTogether
  | MoreFrequent
  | MoreHatredThanWithoutLove
  | MoreLoveThanWithoutHate
  | MorePerfect
  | MorePowerOverAffects
  | MoreReality
  | MoreUnderstandingOfGod
  | MoreUnderstandingOfSingulars
  | MoreUnderstoodBySecondAndThirdKinds
  | MoreVirtuous
  | MostGratefulToEachOther
  | MutuallyOpposed
  | NecessaryInfiniteVia
  | NonIdeationalThoughtOf
  | OccupiesMindMore
  | OnlyCommonTraitsImagined
  | OnlyInadequateKnowledge
  | OtherDeterminingIdea
  | OtherThingsEqual
  | Overestimates
  | OverpowersOtherActivity
  | PartOf
  | PartialCause
  | PassionOf
  | PassiveIn
  | PassiveInRespect
  | PastOrFutureImage
  | Perceives
  | PerceivesExternalAsExisting
  | PerceivesOverestimation
  | PersistsStubbornly
  | PositiveIn
  | PreservesMotionRestRatio
  | PreviouslyNeutral
  | PreviouslySeenWithOthers
  | PriorByNature
  | Produces
  | PullInDifferentDirections
  | RationalAim
  | RationalSelfPreservingActivityForOwnAdvantage
  | RationalTemporalVariants
  | RationallyJudgedUseful
  | ReciprocalHate
  | ReducesBodilyCapacity
  | ReferredToIdeaOfGod
  | Reinforced
  | RelatedTo
  | RemainsOf
  | RemovedTogetherNecessarily
  | Removes
  | Represents
  | RestrainedOrRemovedBy
  | Restrains
  | RestrainsAsTruth
  | RewardOf
  | SameAffectContrasted
  | SameDerivationInGod
  | SameJoyOrSadnessAsPresentImage
  | SameNature
  | SameNecessity
  | SameObjectAndTemporalDirection
  | SameOrderingOfThoughtsAndBodilyAffections
  | SeeksByNature
  | SeenAsOpposingJoy
  | SeenAsPromotingJoy
  | SeesAsContingent
  | SeesAsNecessary
  | SeesIngratitude
  | SelfUndoesDetermination
  | SharedPeculiarityOfHabitualBodies
  | SimilarlyAffected
  | SingularityImagined
  | StrikesWithoutDisplacing
  | StrivesAsAbleToRepayWithLoveOrGenerosity
  | StrivesForReciprocalLove
  | StrivesToBenefit
  | StrivesToDo
  | StrivesToHarm
  | StrivesToImagine
  | StrivesToRealize
  | StrivesToRecallExcluders
  | StrivesToRemoveOrDestroy
  | Stronger
  | StrongerOverTime
  | SubjectToPassionsAt
  | SuffersLess
  | SupportsPower
  | ThinksGaveCause
  | ThinksLeastOf
  | ThirdKindKnowledgeOf
  | ThroughEternalBodilyEssence
  | ThroughPresentBodilyExistence
  | TransientCause
  | Understands
  | UnderstandsByThirdKind
  | UnderstandsEternally
  | UnderstandsMoreAsNecessary
  | UntroubledByContraryAffects
  | UseTracksCapacityGain
  | UsefulTo
  | UselessInItselfFor
  | Vacillates
  | ViaAffectionIdeas
  | VolitionIn
  | WhollyDifferent

inductive Prop3 where
  | AffectionTogetherWithIdea
  | AltersBodilyPower
  | AltersThinkingPower
  | CauseAsModified
  | ChangeUntilOppositionCeases
  | ContemplatesLonger
  | DesiresWithSameCircumstances
  | Determines
  | DifferentlyAffectedBy
  | DoubtsTruthAt
  | EquallyJoyfulAnalogue
  | ExternalAffection
  | FollowsViaModification
  | FormalCauseUnder
  | FormsClearDistinctIdeaAt
  | GreaterGlory
  | HasTrueIdeaAt
  | ImaginedSimilarity
  | ImaginesAffected
  | ImaginesConcordantAttitude
  | ImaginesEnjoying
  | ImaginesGladdening
  | ImaginesHating
  | ImaginesJoyOrSadness
  | ImaginesOpposedLoveAndAversion
  | ImaginesRivalBondAtLeastAsClose
  | ImaginesSaddening
  | IntellectualLoveOf
  | KnowsItTrueAt
  | LeavesTraceOfOn
  | LoveOrHateOf
  | MoreEasilyJoinedToThan
  | OnceAffectedTogether
  | OnceCoaffected
  | OpposedActionsIn
  | OppositeAffectWithMatchingIntensityOrder
  | Prefers
  | PresentedUntilExclusion
  | RecallsFormerDelight
  | SharesAffectWithMatchingIntensityOrder
  | StrivesToAffirmOf
  | StrivesToDenyOf
  | StrivesToPreventPossession

inductive Prop4 where
  | AffectedDifferentlyOverTime
  | AffectedUnderForeignGroupDescription
  | ContainmentCorresponds
  | CorrespondingAffects
  | DesiresArisingRespectively
  | DifferenceTracksEssences
  | ExternalBodyDrivesFluidAgainstSoftRepeatedly
  | ImaginesStrongerReturn
  | SameUnion

inductive Term0 where
  | Blessedness
  | CanRestrainAppetites
  | Cheerfulness
  | Death
  | Desire
  | DesireForThirdKind
  | DivineAttributes
  | EnjoyBlessedness
  | EternalInfiniteEssenceOfGod
  | Extension
  | Favour
  | Fear
  | FirstKindKnowledge
  | Glory
  | God
  | Hatred
  | HighestGoodOfMind
  | HighestGoodOfVirtuous
  | HighestStrivingOfMind
  | HighestVirtueOfMind
  | Hope
  | Humility
  | Ideas
  | InfiniteDivineLove
  | InfiniteIdea
  | Joy
  | KnowingGod
  | KnowledgeOfGod
  | LocalPleasure
  | LoveAffect
  | Melancholy
  | Overestimation
  | Pain
  | Perfection
  | Piety
  | Pity
  | Reality
  | Religion
  | Repentance
  | RestrainAppetites
  | Sadness
  | SecondKindKnowledge
  | SelfPreservingStriving
  | TheExcess
  | Things
  | ThirdKindUnderstanding
  | Thought
  | Underestimation
  | Understanding
  | VirtueItself

inductive Term1 where
  | ActualEssence
  | AsReferredToGod
  | BodyOf
  | Conatus
  | ConceptOf
  | ConsciousJoy
  | ConsciousSadness
  | DivineKnowledgeIn
  | DivineSelfLoveAsExplainedThroughEternalEssenceOf
  | DurationOf
  | EssenceOf
  | ExistenceOf
  | FirstConstituent
  | FormalBeing
  | FormalEssence
  | IdeaOf
  | IndefiniteContinuationOfExistence
  | KnowledgeOf
  | KnowledgeOfEvil
  | KnowledgeOfGood
  | MindOf
  | NatureOf
  | ObjectOf
  | OrderAndConnection
  | PowerOf
  | PowerOfActingFromOwnNature
  | VirtueOf

structure Language (D W : Type) where
  prop0 : Prop0 → W → Prop
  prop1 : Prop1 → D → W → Prop
  prop2 : Prop2 → D → D → W → Prop
  prop3 : Prop3 → D → D → D → W → Prop
  prop4 : Prop4 → D → D → D → D → W → Prop
  term0 : Term0 → D
  term1 : Term1 → D → D
  EvenWithoutKnowingEternity : (W → Prop) → W → Prop
  Necessary : (W → Prop) → W → Prop
  Possible : (W → Prop) → W → Prop
  TrulyConceivable : (W → Prop) → W → Prop

-- Id1 · Opera II, p. 45
def Id1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .SelfCause x w) ↔ (s.prop1 .EssenceEntailsBeing x w)))

-- Id2 · Opera II, p. 45
def Id2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .FiniteInKind x w) ↔ (∃ y : D, ((y ≠ x) ∧ ((s.prop2 .SameNature x y w) ∧ (s.prop2
    .CanLimit y x w))))))

-- Id3 · Opera II, p. 45
def Id3 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Sub x w) ↔ ((s.prop2 .In x x w) ∧ (s.prop1 .ConceivedThroughSelf x w))))

-- Id4 · Opera II, p. 45
def Id4 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x a : D, ((s.prop2 .Attr x a w) ↔ ((s.prop1 .Sub x w) ∧ (s.prop2
    .IntellectPerceivesAsConstitutingEssence a x w))))

-- Id5 · Opera II, p. 45
def Id5 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Mode x w) ↔ (∃ y : D, ((y ≠ x) ∧ ((s.prop2 .In x y w) ∧ (s.prop2
    .ConceivedThrough x y w))))))

-- Id6 · Opera II, p. 45
def Id6 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((s.prop1 .Sub (s.term0 .God) w) ∧ ((s.prop1 .AbsolutelyInfinite (s.term0 .God) w) ∧ ((s.prop1
    .InfinitelyManyAttributes (s.term0 .God) w) ∧ (∀ a : D, ((s.prop2 .Attr (s.term0 .God) a w) →
    (s.prop1 .ExpressesEternalInfiniteEssence a w))))))

-- Id7 · Opera II, p. 46
def Id7 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, (((s.prop1 .Free x w) ↔ ((s.prop1 .ExistsByOwnNecessity x w) ∧ (s.prop1 .SelfDeterminedAlone
    x w))) ∧ ((s.prop1 .Compelled x w) ↔ (s.prop1 .ExternallyDeterminedToBeingAndAction x w))))

-- Id8 · Opera II, p. 46
def Id8 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Eternal x w) ↔ (s.prop1 .ExistenceConceivedAsFollowingNecessarilyFromDefinition x
    w)))

-- Ia1 · Opera II, p. 46
def Ia1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Exists x w) → ((s.prop2 .In x x w) ∨ (∃ y : D, ((y ≠ x) ∧ (s.prop2 .In x y
    w))))))

-- Ia2 · Opera II, p. 46
def Ia2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((¬ (s.Possible (fun w1 => (∃ y : D, ((y ≠ x) ∧ (s.prop2 .ConceivedThrough x y w1)))) w)) →
    (s.Necessary (fun w1 => (s.prop1 .ConceivedThroughSelf x w1)) w)))

-- Ia3 · Opera II, p. 46
def Ia3 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, (((s.prop2 .DeterminateCause x y w) → (s.Necessary (fun w1 => (s.prop1 .EffectFollows y
    w1)) w)) ∧ ((¬ (∃ z : D, (s.prop2 .DeterminateCause z y w))) → (¬ (s.Possible (fun w1 => (s.prop1
    .EffectFollows y w1)) w)))))

-- Ia4 · Opera II, p. 46
def Ia4 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, ((s.prop2 .Causes x y w) → ((s.prop2 .DependsOn (s.term1 .KnowledgeOf y) (s.term1
    .KnowledgeOf x) w) ∧ (s.prop2 .Involves (s.term1 .KnowledgeOf y) (s.term1 .KnowledgeOf x) w))))

-- Ia5 · Opera II, p. 46
def Ia5 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, ((¬ (s.prop2 .Common x y w)) → ((¬ (s.prop2 .ConceivedThrough x y w)) ∧ (¬ (s.prop2
    .Involves (s.term1 .ConceptOf x) (s.term1 .ConceptOf y) w)))))

-- Ia6 · Opera II, p. 47
def Ia6 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ i : D, ((s.prop1 .TrueIdea i w) → (s.prop2 .AgreesWith i (s.term1 .ObjectOf i) w)))

-- Ia7 · Opera II, p. 47
def Ia7 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .ConceivableAsAbsent x w) → (¬ (s.prop1 .EssenceEntailsBeing x w))))

-- IId1 · Opera II, p. 84
def IId1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Body x w) ↔ ((s.prop2 .ModeUnder x (s.term0 .Extension) w) ∧ (s.prop1
    .DeterminatelyExpressesDivineEssence x w))))

-- IId2 · Opera II, p. 84
def IId2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, ((s.prop2 .BelongsToEssence x y w) ↔ ((s.prop2 .GivenTogetherNecessarily x y w) ∧
    ((s.prop2 .RemovedTogetherNecessarily x y w) ∧ ((s.prop2 .CannotBeOrBeConceivedWithout x y w) ∧
    (s.prop2 .CannotBeOrBeConceivedWithout y x w))))))

-- IId3 · Opera II, p. 84
def IId3 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ i : D, ((s.prop1 .Idea i w) ↔ (∃ m : D, ((s.prop1 .Mind m w) ∧ (s.prop2 .FormsAsThinking m i w)))))

-- IId4 · Opera II, p. 85
def IId4 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ i : D, ((s.prop1 .AdequateIdea i w) ↔ ((s.prop1 .Idea i w) ∧ (s.prop1 .HasAllIntrinsicMarksOfTruth
    i w))))

-- IId5 · Opera II, p. 85
def IId5 {D W : Type} (s : Language D W) (_w : W) : Prop :=
  (∀ x : D, ((s.term1 .DurationOf x) = (s.term1 .IndefiniteContinuationOfExistence x)))

-- IId6 · Opera II, p. 85
def IId6 {D W : Type} (s : Language D W) (_w : W) : Prop :=
  ((s.term0 .Reality) = (s.term0 .Perfection))

-- IId7 · Opera II, p. 85
def IId7 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((∀ x : D, ((s.prop1 .Singular x w) ↔ (s.prop1 .FiniteDeterminate x w))) ∧ (∀ g e : D, ((s.prop2
    .IndividualsJointlyCauseOneEffect g e w) → (s.prop2 .CountedAsOneSingularInThatAction g e w))))

-- IIa1 · Opera II, p. 85
def IIa1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Human x w) → (¬ (s.prop1 .EssenceEntailsNecessaryExistence x w))))

-- IIa2 · Opera II, p. 85
def IIa2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Human x w) → (s.prop1 .Thinks x w)))

-- IIa3 · Opera II, p. 85
def IIa3 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((∀ m x : D, ((s.prop2 .NonIdeationalThoughtOf m x w) → (s.prop2 .HasIdeaOf m x w))) ∧ (s.Possible
    (fun w1 => (∃ m x : D, ((s.prop2 .HasIdeaOf m x w1) ∧ (s.prop2 .IdeaWithoutOtherModes m x w1)))) w))

-- IIa4 · Opera II, p. 86
def IIa4 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∃ b : D, ((s.prop1 .Body b w) ∧ (s.prop1 .PerceivedAsMultiplyAffected b w)))

-- IIa5 · Opera II, p. 86
def IIa5 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, (((s.prop1 .Singular x w) ∧ (s.prop1 .SensedOrPerceivedByUs x w)) → ((s.prop1 .Body x w) ∨
    (s.prop2 .ModeUnder x (s.term0 .Thought) w))))

-- IIpost1 · Opera II, p. 102
def IIpost1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ b : D, ((s.prop1 .HumanBody b w) → (s.prop1 .ComposedOfManyDiverseComplexIndividuals b w)))

-- IIpost2 · Opera II, p. 102
def IIpost2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ b : D, ((s.prop1 .HumanBody b w) → (s.prop1 .HasFluidSoftAndHardParts b w)))

-- IIpost3 · Opera II, p. 102
def IIpost3 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ b : D, ((s.prop1 .HumanBody b w) → ((s.prop1 .MultiplyAffectedFromOutside b w) ∧ (∀ x : D,
    ((s.prop2 .Component x b w) → (s.prop1 .MultiplyAffectedFromOutside x w))))))

-- IIpost4 · Opera II, p. 102
def IIpost4 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ b : D, ((s.prop1 .HumanBody b w) → (s.prop1 .PreservationNeedsManyRegeneratingBodies b w)))

-- IIpost5 · Opera II, p. 102
def IIpost5 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y b c : D, (((s.prop1 .HumanBody b w) ∧ (s.prop4 .ExternalBodyDrivesFluidAgainstSoftRepeatedly c
    x y b w)) → ((s.prop2 .ChangesSurfaceOf x y w) ∧ (s.prop3 .LeavesTraceOfOn x c y w))))

-- IIpost6 · Opera II, p. 103
def IIpost6 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ b : D, ((s.prop1 .HumanBody b w) → (s.prop1 .CanMoveAndArrangeExternalBodiesInManyWays b w)))

-- IIId1 · Opera II, p. 139
def IIId1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ c e : D, ((s.prop2 .Causes c e w) → (((s.prop2 .AdequateCause c e w) ↔ (s.prop2
    .CanBeClearlyAndDistinctlyPerceivedThrough e c w)) ∧ ((s.prop2 .PartialCause c e w) ↔ (¬ (s.prop2
    .CanBeUnderstoodThroughAlone e c w))))))

-- IIId2 · Opera II, p. 139
def IIId2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x e : D, ((s.prop2 .EventInOrFrom e x w) → (((s.prop2 .ActsIn x e w) ↔ (s.prop2 .AdequateCause x e
    w)) ∧ ((s.prop2 .PassiveIn x e w) ↔ (s.prop2 .PartialCause x e w)))))

-- IIId3 · Opera II, p. 139
def IIId3 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Affect a w) ↔ (∃ e : D, ((s.prop1 .BodilyAffection e w) ∧ ((s.prop1
    .AltersOrAssistsOrRestrainsPower e w) ∧ (s.prop3 .AffectionTogetherWithIdea a e (s.term1 .IdeaOf e)
    w))))))

-- IIIpost1 · Opera II, p. 139
def IIIpost1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ b : D, ((s.prop1 .HumanBody b w) → ((s.Possible (fun w1 => (s.prop1 .PowerRaised b w1)) w) ∧
    ((s.Possible (fun w1 => (s.prop1 .PowerLowered b w1)) w) ∧ (s.Possible (fun w1 => (s.prop1
    .AffectedWithoutPowerChange b w1)) w)))))

-- IIIpost2 · Opera II, p. 139
def IIIpost2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ b : D, ((s.prop1 .HumanBody b w) → (s.Possible (fun w1 => (s.prop1
    .ManyChangesWithRetainedTracesAndImages b w1)) w)))

-- IVd1 · Opera II, p. 209
def IVd1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Good x w) ↔ (s.prop1 .CertainlyKnownUsefulToUs x w)))

-- IVd2 · Opera II, p. 209
def IVd2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Bad x w) ↔ (s.prop1 .CertainlyKnownToPreventAttainingAGood x w)))

-- IVd3 · Opera II, p. 209
def IVd3 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Singular x w) → ((s.prop1 .ContingentByEssenceAlone x w) ↔ ((¬ (s.prop1
    .FindNecessityOfBeingInEssence x w)) ∧ (¬ (s.prop1 .FindNecessityOfAbsenceInEssence x w))))))

-- IVd4 · Opera II, p. 209
def IVd4 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Singular x w) → ((s.prop1 .PossibleRelativeToCauses x w) ↔ (s.prop1
    .UnknownWhetherCausesDeterminedToProduce x w))))

-- IVd5 · Opera II, p. 209
def IVd5 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a b : D, ((s.prop2 .ConflictingAffects a b w) ↔ ((s.prop1 .Affect a w) ∧ ((s.prop1 .Affect b w) ∧
    (s.prop2 .PullInDifferentDirections a b w)))))

-- IVd6 · Opera II, p. 210
def IVd6 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((∀ a : D, ((s.prop1 .TemporallyQualifiedAffect a w) ↔ ((s.prop1 .Affect a w) ∧ (s.prop1
    .RelatedToPastPresentOrFutureImage a w)))) ∧ (∀ x y : D, (((s.prop1 .BeyondDistinctTemporalRange x
    w) ∧ (s.prop1 .BeyondDistinctTemporalRange y w)) → (s.prop2 .ImaginedEquallyDistantInTime x y w))))

-- IVd7 · Opera II, p. 210
def IVd7 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .EndForWhichWeAct x w) → (s.prop1 .AppetiteForTheAction x w)))

-- IVd8 · Opera II, p. 210
def IVd8 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .Human m w) → ((s.term1 .VirtueOf m) = (s.term1 .PowerOfActingFromOwnNature m))))

-- IVa1 · Opera II, p. 210
def IVa1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Singular x w) → (∃ y : D, ((s.prop1 .Singular y w) ∧ ((s.prop2 .Stronger y x w) ∧
    (s.Possible (fun w1 => (s.prop2 .Destroys y x w1)) w))))))

-- Va1 · Opera II, p. 281
def Va1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x a b : D, ((s.prop3 .OpposedActionsIn a b x w) → (s.Necessary (fun w1 => (s.prop3
    .ChangeUntilOppositionCeases a b x w1)) w)))

-- Va2 · Opera II, p. 281
def Va2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, (((s.prop2 .Causes x y w) ∧ (s.prop2 .ExplainsEssence x y w)) → (s.prop2 .DefinesPowerOf
    (s.term1 .PowerOf x) y w)))

-- IIIad1 · Opera II, p. 190
def IIIad1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .IsDesire a w) ↔ (s.prop1 .HumanEssenceDeterminedToActionByAffection a w)))

-- IIIad2 · Opera II, p. 191
def IIIad2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .IsJoy a w) ↔ (s.prop1 .TransitionToGreaterPerfection a w)))

-- IIIad3 · Opera II, p. 191
def IIIad3 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .IsSadness a w) ↔ (s.prop1 .TransitionToLesserPerfection a w)))

-- IIIad4 · Opera II, p. 191
def IIIad4 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Wonder a w) ↔ (s.prop1 .FixedImageWithoutAssociations a w)))

-- IIIad5 · Opera II, p. 192
def IIIad5 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Contempt a w) ↔ (s.prop1 .ImaginesAbsencesMoreThanPresences a w)))

-- IIIad6 · Opera II, p. 192
def IIIad6 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .IsLove a w) ↔ ((s.prop1 .IsJoy a w) ∧ (s.prop1 .WithIdeaOfExternalCause a w))))

-- IIIad7 · Opera II, p. 193
def IIIad7 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .IsHate a w) ↔ ((s.prop1 .IsSadness a w) ∧ (s.prop1 .WithIdeaOfExternalCause a
    w))))

-- IIIad8 · Opera II, p. 193
def IIIad8 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Inclination a w) ↔ ((s.prop1 .IsJoy a w) ∧ (s.prop1 .WithIdeaOfAccidentalCause a
    w))))

-- IIIad9 · Opera II, p. 193
def IIIad9 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Aversion a w) ↔ ((s.prop1 .IsSadness a w) ∧ (s.prop1 .WithIdeaOfAccidentalCause a
    w))))

-- IIIad10 · Opera II, p. 193
def IIIad10 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Devotion a w) ↔ ((s.prop1 .IsLove a w) ∧ (s.prop1 .DirectedToAdmiredPerson a
    w))))

-- IIIad11 · Opera II, p. 193
def IIIad11 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Derision a w) ↔ ((s.prop1 .IsJoy a w) ∧ (s.prop1
    .FromImaginedContemptibleFeatureOfHatedObject a w))))

-- IIIad12 · Opera II, p. 194
def IIIad12 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .IsHope a w) ↔ ((s.prop1 .IsJoy a w) ∧ ((s.prop1 .Inconstant a w) ∧ (s.prop1
    .FromDoubtfulPastOrFuture a w)))))

-- IIIad13 · Opera II, p. 194
def IIIad13 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .IsFear a w) ↔ ((s.prop1 .IsSadness a w) ∧ ((s.prop1 .Inconstant a w) ∧ (s.prop1
    .FromDoubtfulPastOrFuture a w)))))

-- IIIad14 · Opera II, p. 194
def IIIad14 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Confidence a w) ↔ ((s.prop1 .IsJoy a w) ∧ (s.prop1
    .FromPastOrFutureWithDoubtRemoved a w))))

-- IIIad15 · Opera II, p. 194
def IIIad15 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Despair a w) ↔ ((s.prop1 .IsSadness a w) ∧ (s.prop1
    .FromPastOrFutureWithDoubtRemoved a w))))

-- IIIad16 · Opera II, p. 195
def IIIad16 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Gaudium a w) ↔ ((s.prop1 .IsJoy a w) ∧ (s.prop1 .WithIdeaOfUnexpectedPast a w))))

-- IIIad17 · Opera II, p. 195
def IIIad17 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Remorse a w) ↔ ((s.prop1 .IsSadness a w) ∧ (s.prop1 .WithIdeaOfUnexpectedPast a
    w))))

-- IIIad18 · Opera II, p. 195
def IIIad18 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .IsPity a w) ↔ ((s.prop1 .IsSadness a w) ∧ (s.prop1
    .WithIdeaOfHarmToOtherImaginedSimilar a w))))

-- IIIad19 · Opera II, p. 195
def IIIad19 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .IsFavour a w) ↔ ((s.prop1 .IsLove a w) ∧ (s.prop1
    .DirectedToSomeoneBenefitingAnother a w))))

-- IIIad20 · Opera II, p. 195
def IIIad20 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Indignation a w) ↔ ((s.prop1 .IsHate a w) ∧ (s.prop1
    .DirectedToSomeoneHarmingAnother a w))))

-- IIIad21 · Opera II, p. 195
def IIIad21 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .OverestimationAffect a w) ↔ (s.prop1 .OvervaluesAnotherFromLove a w)))

-- IIIad22 · Opera II, p. 195
def IIIad22 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .UnderestimationAffect a w) ↔ (s.prop1 .UndervaluesAnotherFromHate a w)))

-- IIIad23 · Opera II, p. 196
def IIIad23 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Envy a w) ↔ ((s.prop1 .IsHate a w) ∧ (s.prop1
    .SadAtOthersSuccessAndGladAtMisfortune a w))))

-- IIIad24 · Opera II, p. 196
def IIIad24 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Compassion a w) ↔ ((s.prop1 .IsLove a w) ∧ (s.prop1
    .GladAtOthersSuccessAndSadAtMisfortune a w))))

-- IIIad25 · Opera II, p. 196
def IIIad25 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .SelfContentment a w) ↔ ((s.prop1 .IsJoy a w) ∧ (s.prop1
    .FromContemplatingSelfAndPower a w))))

-- IIIad26 · Opera II, p. 196
def IIIad26 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .IsHumility a w) ↔ ((s.prop1 .IsSadness a w) ∧ (s.prop1
    .FromContemplatingOwnWeakness a w))))

-- IIIad27 · Opera II, p. 197
def IIIad27 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .IsRepentance a w) ↔ ((s.prop1 .IsSadness a w) ∧ (s.prop1
    .WithIdeaOfOwnActBelievedFree a w))))

-- IIIad28 · Opera II, p. 197
def IIIad28 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .IsPride a w) ↔ (s.prop1 .OvervaluesSelfFromSelfLove a w)))

-- IIIad29 · Opera II, p. 198
def IIIad29 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .SelfAbasement a w) ↔ (s.prop1 .UndervaluesSelfFromSadness a w)))

-- IIIad30 · Opera II, p. 199
def IIIad30 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .IsGlory a w) ↔ ((s.prop1 .IsJoy a w) ∧ (s.prop1 .FromOwnActImaginedPraised a
    w))))

-- IIIad31 · Opera II, p. 199
def IIIad31 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Shame a w) ↔ ((s.prop1 .IsSadness a w) ∧ (s.prop1 .WithIdeaOfActImaginedBlamed a
    w))))

-- IIIad32 · Opera II, p. 199
def IIIad32 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Longing a w) ↔ ((s.prop1 .IsDesire a w) ∧ (s.prop1
    .SustainedByMemoryAndCheckedByOtherMemories a w))))

-- IIIad33 · Opera II, p. 200
def IIIad33 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Emulation a w) ↔ ((s.prop1 .IsDesire a w) ∧ (s.prop1
    .FromImaginingTheSameDesireInOthers a w))))

-- IIIad34 · Opera II, p. 200
def IIIad34 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Gratitude a w) ↔ (s.prop1 .DesireOrEndeavourToReturnLovingBenefit a w)))

-- IIIad35 · Opera II, p. 200
def IIIad35 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Benevolence a w) ↔ ((s.prop1 .IsDesire a w) ∧ (s.prop1 .ToBenefitPersonPitied a
    w))))

-- IIIad36 · Opera II, p. 200
def IIIad36 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Anger a w) ↔ ((s.prop1 .IsDesire a w) ∧ (s.prop1 .FromHateToHarmHatedPerson a
    w))))

-- IIIad37 · Opera II, p. 201
def IIIad37 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Revenge a w) ↔ ((s.prop1 .IsDesire a w) ∧ (s.prop1
    .ToHarmInReturnFromReciprocalHate a w))))

-- IIIad38 · Opera II, p. 201
def IIIad38 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Cruelty a w) ↔ ((s.prop1 .IsDesire a w) ∧ (s.prop1 .ToHarmOneLovedOrPitied a
    w))))

-- IIIad39 · Opera II, p. 201
def IIIad39 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Timidity a w) ↔ ((s.prop1 .IsDesire a w) ∧ (s.prop1
    .ToAvoidGreaterFearedEvilByLesser a w))))

-- IIIad40 · Opera II, p. 201
def IIIad40 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Daring a w) ↔ ((s.prop1 .IsDesire a w) ∧ (s.prop1
    .ToActDespiteDangerFearedByPeers a w))))

-- IIIad41 · Opera II, p. 201
def IIIad41 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .Human m w) → ((s.prop1 .Cowardly m w) ↔ (s.prop1
    .DesireCheckedByFearOfDangerPeersFace m w))))

-- IIIad42 · Opera II, p. 201
def IIIad42 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .Human m w) → ((s.prop1 .InConsternation m w) ↔ (s.prop1
    .AvoidanceCheckedByWonderAtFearedEvil m w))))

-- IIIad43 · Opera II, p. 202
def IIIad43 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Courtesy a w) ↔ ((s.prop1 .IsDesire a w) ∧ (s.prop1
    .ToPleaseAndAvoidDispleasingOthers a w))))

-- IIIad44 · Opera II, p. 202
def IIIad44 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Ambition a w) ↔ (s.prop1 .ImmoderateDesireForGlory a w)))

-- IIIad45 · Opera II, p. 202
def IIIad45 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Gluttony a w) ↔ (s.prop1 .ImmoderateDesireOrLoveOfFeasting a w)))

-- IIIad46 · Opera II, p. 202
def IIIad46 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Drunkenness a w) ↔ (s.prop1 .ImmoderateDesireAndLoveOfDrinking a w)))

-- IIIad47 · Opera II, p. 202
def IIIad47 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Avarice a w) ↔ (s.prop1 .ImmoderateDesireAndLoveOfWealth a w)))

-- IIIad48 · Opera II, p. 202
def IIIad48 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Lust a w) ↔ (s.prop1 .DesireAndLoveOfBodilyUnion a w)))

-- IIIgd1 · Opera II, p. 203
def IIIgd1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Passion a w) ↔ ((s.prop1 .ConfusedIdeaAffirmingChangedBodilyForce a w) ∧ (s.prop1
    .DeterminesThoughtInOneDirection a w))))

-- IIphys1 · Opera II, p. 97
def IIphys1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Body x w) → ((s.prop1 .Moving x w) ∨ (s.prop1 .AtRest x w))))

-- IIphys2 · Opera II, p. 97
def IIphys2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Body x w) → (s.prop1 .AdmitsVariationInSpeed x w)))

-- IIphys3 · Opera II, p. 99
def IIphys3 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, ((s.prop2 .ExternalAffectionBy x y w) → (s.prop2 .DependsOnBothNatures x y w)))

-- IIphys4 · Opera II, p. 99
def IIphys4 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, (((s.prop1 .Moving x w) ∧ ((s.prop1 .AtRest y w) ∧ (s.prop2 .StrikesWithoutDisplacing x y
    w))) → ((s.prop1 .Rebounds x w) ∧ (s.prop2 .EqualAnglesOfIncidenceAndReflection x y w))))

-- IIphys5 · Opera II, p. 100
def IIphys5 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, ((s.prop2 .LargerContactSurfaces x y w) → (s.prop2 .HarderToRearrange x y w)))

-- IIind1 · Opera II, p. 99
def IIind1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .CompositeIndividual x w) ↔ ((s.prop1 .ConstrainedTogether x w) ∨ (s.prop1
    .CommunicateMotionInFixedRatio x w))))

-- IIlem1 · Opera II, p. 97
def IIlem1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, ((s.prop2 .DifferentBodies x y w) → ((s.prop2 .DistinguishedByMotionRestOrSpeed x y w) ∧
    (¬ (s.prop2 .DistinguishedBySubstance x y w)))))

-- IIlem2 · Opera II, p. 98
def IIlem2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, (((s.prop1 .Body x w) ∧ (s.prop1 .Body y w)) → (s.prop2 .Common x y w)))

-- IIlem3 · Opera II, p. 98
def IIlem3 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, (((s.prop1 .Body x w) ∧ ((s.prop1 .Moving x w) ∨ (s.prop1 .AtRest x w))) → (∃ y : D,
    ((s.prop1 .Body y w) ∧ ((y ≠ x) ∧ (s.prop2 .DeterminesMotionOrRest y x w))))))

-- IIlem4 · Opera II, p. 100
def IIlem4 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .ReplacedByEquallyManyLikeParts x w) → (s.prop1 .RetainsNatureAndForm x w)))

-- IIlem5 · Opera II, p. 100
def IIlem5 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .PartsResizedPreservingMotionRestRatio x w) → (s.prop1 .RetainsNatureAndForm x
    w)))

-- IIlem6 · Opera II, p. 101
def IIlem6 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .PartsRedirectedPreservingCommunication x w) → (s.prop1 .RetainsNatureAndForm x
    w)))

-- IIlem7 · Opera II, p. 101
def IIlem7 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .WholeMotionVariesWithPartsAndRelationsPreserved x w) → (s.prop1
    .RetainsNatureAndForm x w)))

-- Ip1 · Opera II, p. 47
def Ip1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, (((s.prop1 .Sub x w) ∧ (s.prop2 .ModeOf y x w)) → (s.prop2 .PriorByNature x y w)))

-- Ip2 · Opera II, p. 47
def Ip2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, (((s.prop1 .Sub x w) ∧ ((s.prop1 .Sub y w) ∧ (s.prop2 .DisjointAttrs x y w))) → (¬
    (s.prop2 .Common x y w))))

-- Ip3 · Opera II, p. 47
def Ip3 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, ((¬ (s.prop2 .Common x y w)) → (¬ (s.Possible (fun w1 => (s.prop2 .Causes x y w1)) w))))

-- Ip4 · Opera II, p. 47
def Ip4 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, (((s.prop1 .Thing x w) ∧ ((s.prop1 .Thing y w) ∧ (x ≠ y))) → ((s.prop2 .DiffByAttr x y w)
    ∨ (s.prop2 .DiffByMode x y w))))

-- Ip5 · Opera II, p. 48
def Ip5 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (¬ (s.Possible (fun w1 => (∃ x y a : D, ((s.prop1 .Sub x w1) ∧ ((s.prop1 .Sub y w1) ∧ ((x ≠ y) ∧
    ((s.prop2 .Attr x a w1) ∧ (s.prop2 .Attr y a w1))))))) w))

-- Ip6 · Opera II, p. 48
def Ip6 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, (((s.prop1 .Sub x w) ∧ ((s.prop1 .Sub y w) ∧ (x ≠ y))) → (¬ (s.Possible (fun w1 =>
    (s.prop2 .Produces y x w1)) w))))

-- Ip7 · Opera II, p. 49
def Ip7 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Sub x w) → (s.prop1 .EssenceEntailsBeing x w)))

-- Ip8 · Opera II, p. 49
def Ip8 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Sub x w) → (s.Necessary (fun w1 => (s.prop1 .Infinite x w1)) w)))

-- Ip9 · Opera II, p. 51
def Ip9 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, ((s.prop2 .MoreReality x y w) → (s.prop2 .MoreAttributes x y w)))

-- Ip10 · Opera II, p. 51
def Ip10 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x a : D, (((s.prop1 .Sub x w) ∧ (s.prop2 .Attr x a w)) → (s.Necessary (fun w1 => (s.prop1
    .ConceivedThroughSelf a w1)) w)))

-- Ip11 · Opera II, p. 52
def Ip11 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (s.Necessary (fun w1 => (s.prop1 .Exists (s.term0 .God) w1)) w)

-- Ip12 · Opera II, p. 55
def Ip12 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x a : D, (((s.prop1 .Sub x w) ∧ (s.prop2 .Attr x a w)) → (¬ (s.TrulyConceivable (fun w1 => (s.prop2
    .EntailsDivisibility a x w1)) w))))

-- Ip13 · Opera II, p. 55
def Ip13 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, (((s.prop1 .Sub x w) ∧ (s.prop1 .AbsolutelyInfinite x w)) → (s.prop1 .Indivisible x w)))

-- Ip14 · Opera II, p. 56
def Ip14 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, (((s.prop1 .Sub x w) ∧ ((s.prop1 .Exists x w) ∨ (s.prop1 .Conceivable x w))) → (x = (s.term0
    .God))))

-- Ip15 · Opera II, p. 56
def Ip15 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, (((s.prop1 .Exists x w) → (s.prop2 .In x (s.term0 .God) w)) ∧ (¬ (s.Possible (fun w1 =>
    ((s.prop2 .BeingWithout x (s.term0 .God) w1) ∨ (s.prop2 .ConceivedWithout x (s.term0 .God) w1)))
    w))))

-- Ip16 · Opera II, p. 60
def Ip16 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .WithinInfiniteIntellect x w) → (s.Necessary (fun w1 => (s.prop2
    .FollowsFromNature x (s.term0 .God) w1)) w)))

-- Ip17 · Opera II, p. 61
def Ip17 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((s.prop1 .ActsFromOwnLawsAlone (s.term0 .God) w) ∧ (¬ (∃ x : D, (s.prop2 .Compels x (s.term0 .God)
    w))))

-- Ip18 · Opera II, p. 63
def Ip18 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Exists x w) → ((s.prop2 .ImmanentCause (s.term0 .God) x w) ∧ (¬ (s.prop2
    .TransientCause (s.term0 .God) x w)))))

-- Ip19 · Opera II, p. 64
def Ip19 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((s.prop1 .Eternal (s.term0 .God) w) ∧ (∀ a : D, ((s.prop2 .Attr (s.term0 .God) a w) → (s.prop1
    .Eternal a w))))

-- Ip20 · Opera II, p. 64
def Ip20 {D W : Type} (s : Language D W) (_w : W) : Prop :=
  ((s.term1 .ExistenceOf (s.term0 .God)) = (s.term1 .EssenceOf (s.term0 .God)))

-- Ip21 · Opera II, p. 65
def Ip21 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a x : D, (((s.prop2 .Attr (s.term0 .God) a w) ∧ (s.prop2 .FollowsAbsolutely x a w)) → ((s.prop2
    .EternalThrough x a w) ∧ (s.prop2 .InfiniteThrough x a w))))

-- Ip22 · Opera II, p. 66
def Ip22 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a m x : D, (((s.prop2 .Attr (s.term0 .God) a w) ∧ ((s.prop2 .ModifiedBy a m w) ∧ ((s.prop2
    .NecessaryInfiniteVia m a w) ∧ (s.prop3 .FollowsViaModification x a m w)))) → (s.prop2
    .NecessaryInfiniteVia x a w)))

-- Ip23 · Opera II, p. 66
def Ip23 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, (((s.prop1 .Mode x w) ∧ (s.prop1 .NecessaryInfinite x w)) → (s.Necessary (fun w1 => (∃ a :
    D, ((s.prop2 .Attr (s.term0 .God) a w1) ∧ ((s.prop2 .FollowsAbsolutely x a w1) ∨ (∃ m : D, ((s.prop2
    .ModifiedBy a m w1) ∧ ((s.prop2 .NecessaryInfiniteVia m a w1) ∧ (s.prop3 .FollowsViaModification x a
    m w1)))))))) w)))

-- Ip24 · Opera II, p. 67
def Ip24 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop2 .Produces (s.term0 .God) x w) → (¬ (s.prop1 .EssenceEntailsBeing x w))))

-- Ip25 · Opera II, p. 67
def Ip25 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Thing x w) → ((s.prop2 .Efficient (s.term0 .God) (s.term1 .ExistenceOf x) w) ∧
    (s.prop2 .Efficient (s.term0 .God) (s.term1 .EssenceOf x) w))))

-- Ip26 · Opera II, p. 68
def Ip26 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x a : D, (((s.prop2 .DeterminedTo x a w) → (s.Necessary (fun w1 => (s.prop3 .Determines (s.term0
    .God) x a w1)) w)) ∧ ((¬ (s.prop3 .Determines (s.term0 .God) x a w)) → (¬ (s.Possible (fun w1 =>
    (s.prop3 .Determines x x a w1)) w)))))

-- Ip27 · Opera II, p. 68
def Ip27 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x a : D, ((s.prop3 .Determines (s.term0 .God) x a w) → (¬ (s.Possible (fun w1 => (s.prop2
    .SelfUndoesDetermination x a w1)) w))))

-- Ip28 · Opera II, p. 69
def Ip28 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, (((s.prop1 .FiniteDeterminate x w) ∧ ((s.prop1 .Exists x w) ∨ (s.prop1 .DeterminedToAct x
    w))) → (∃ y : D, ((y ≠ x) ∧ ((s.prop1 .FiniteDeterminate y w) ∧ ((s.prop1 .Exists y w) ∧ (s.prop2
    .DeterminesBeingAndAction y x w)))))))

-- Ip29 · Opera II, p. 70
def Ip29 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Thing x w) → ((¬ (s.prop1 .Contingent x w)) ∧ (s.prop1
    .DeterminedByDivineNecessity x w))))

-- Ip30 · Opera II, p. 71
def Ip30 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ i x : D, ((s.prop1 .ActualIntellect i w) → ((s.prop1 .ComprehendsDivineAttributesAndModes i w) ∧
    ((s.prop2 .Understands i x w) → ((s.prop2 .Attr (s.term0 .God) x w) ∨ (s.prop2 .ModeOf x (s.term0
    .God) w))))))

-- Ip31 · Opera II, p. 71
def Ip31 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, (((s.prop1 .ActualIntellect x w) ∨ ((s.prop1 .Will x w) ∨ ((s.prop1 .IsDesire x w) ∨
    (s.prop1 .Love x w)))) → ((s.prop1 .NaturaNaturata x w) ∧ (¬ (s.prop1 .NaturaNaturans x w)))))

-- Ip32 · Opera II, p. 72
def Ip32 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Will x w) → ((¬ (s.prop1 .FreeCause x w)) ∧ (s.prop1 .NecessaryCause x w))))

-- Ip33 · Opera II, p. 73
def Ip33 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (¬ (s.Possible (fun w1 => ((s.prop0 .OtherProductionByGod w1) ∨ (s.prop0 .OtherOrderOfProduction w1)))
    w))

-- Ip34 · Opera II, p. 76
def Ip34 {D W : Type} (s : Language D W) (_w : W) : Prop :=
  ((s.term1 .PowerOf (s.term0 .God)) = (s.term1 .EssenceOf (s.term0 .God)))

-- Ip35 · Opera II, p. 77
def Ip35 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .ConceivedInDivinePower x w) → (s.Necessary (fun w1 => (s.prop1 .Exists x w1))
    w)))

-- Ip36 · Opera II, p. 77
def Ip36 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Exists x w) → (∃ y : D, (s.prop2 .EffectOfNature y x w))))

-- IIp1 · Opera II, p. 86
def IIp1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (s.prop2 .Attr (s.term0 .God) (s.term0 .Thought) w)

-- IIp2 · Opera II, p. 86
def IIp2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (s.prop2 .Attr (s.term0 .God) (s.term0 .Extension) w)

-- IIp3 · Opera II, p. 87
def IIp3 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (s.Necessary (fun w1 => (∃ i : D, ((s.prop1 .IdeaInGod i w1) ∧ ((s.prop2 .Represents i (s.term1
    .EssenceOf (s.term0 .God)) w1) ∧ (∀ x : D, ((s.prop1 .NecessaryConsequenceOfGod x w1) → (s.prop2
    .Represents i x w1))))))) w)

-- IIp4 · Opera II, p. 88
def IIp4 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ i j : D, (((s.prop1 .InfiniteIdeaOfGod i w) ∧ (s.prop1 .InfiniteIdeaOfGod j w)) → (i = j)))

-- IIp5 · Opera II, p. 88
def IIp5 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ i a : D, ((s.prop1 .Idea i w) → ((s.prop3 .FormalCauseUnder i (s.term0 .God) (s.term0 .Thought) w)
    ∧ (((s.prop3 .FormalCauseUnder i (s.term0 .God) a w) → (a = (s.term0 .Thought))) ∧ (¬ (s.prop2
    .Efficient (s.term1 .ObjectOf i) (s.term1 .FormalBeing i) w))))))

-- IIp6 · Opera II, p. 89
def IIp6 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x a b : D, ((s.prop2 .ModeUnder x a w) → ((s.prop3 .FormalCauseUnder x (s.term0 .God) a w) ∧
    ((s.prop3 .FormalCauseUnder x (s.term0 .God) b w) → (b = a)))))

-- IIp7 · Opera II, p. 89
def IIp7 {D W : Type} (s : Language D W) (_w : W) : Prop :=
  ((s.term1 .OrderAndConnection (s.term0 .Ideas)) = (s.term1 .OrderAndConnection (s.term0 .Things)))

-- IIp8 · Opera II, p. 90
def IIp8 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, (((s.prop1 .Singular x w) ∧ (¬ (s.prop1 .Exists x w))) → (s.prop4 .ContainmentCorresponds
    (s.term1 .IdeaOf x) (s.term0 .InfiniteIdea) (s.term1 .FormalEssence x) (s.term0 .DivineAttributes)
    w)))

-- IIp9 · Opera II, p. 91
def IIp9 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, (((s.prop1 .Singular x w) ∧ (s.prop1 .Exists x w)) → ((s.prop1 .RegressOfIdeaCauses (s.term1
    .IdeaOf x) w) ∧ (∃ y : D, ((s.prop1 .Singular y w) ∧ ((s.prop1 .Exists y w) ∧ ((s.prop2
    .OtherDeterminingIdea (s.term1 .IdeaOf y) (s.term1 .IdeaOf x) w) ∧ (s.prop3 .CauseAsModified
    (s.term0 .God) (s.term1 .IdeaOf x) (s.term1 .IdeaOf y) w))))))))

-- IIp10 · Opera II, p. 92
def IIp10 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Human x w) → (¬ (s.prop1 .SubstantialBeingEssentialTo x w))))

-- IIp11 · Opera II, p. 94
def IIp11 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .HumanMind m w) → (∃ x : D, ((s.prop1 .Singular x w) ∧ ((s.prop1 .Exists x w) ∧
    ((s.term1 .FirstConstituent m) = (s.term1 .IdeaOf x)))))))

-- IIp12 · Opera II, p. 95
def IIp12 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m e : D, (((s.prop1 .HumanMind m w) ∧ (s.prop2 .HappensIn e (s.term1 .ObjectOf m) w)) →
    (s.Necessary (fun w1 => (s.prop2 .Perceives m e w1)) w)))

-- IIp13 · Opera II, p. 96
def IIp13 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .HumanMind m w) → (((s.term1 .ObjectOf m) = (s.term1 .BodyOf m)) ∧ ((s.prop1
    .Exists (s.term1 .BodyOf m) w) ∧ (s.prop2 .ModeUnder (s.term1 .BodyOf m) (s.term0 .Extension) w)))))

-- IIp14 · Opera II, p. 103
def IIp14 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m n : D, ((s.prop1 .HumanMind m w) → ((s.prop1 .ManyPerceptionsPossible m w) ∧ (((s.prop1
    .HumanMind n w) ∧ (s.prop2 .MoreDispositions (s.term1 .BodyOf m) (s.term1 .BodyOf n) w)) → (s.prop2
    .GreaterPerceptiveCapacity m n w)))))

-- IIp15 · Opera II, p. 103
def IIp15 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .HumanMind m w) → ((¬ (s.prop1 .Simple m w)) ∧ (s.prop1 .ComposedOfManyIdeas m
    w))))

-- IIp16 · Opera II, p. 103
def IIp16 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ e b x : D, (((s.prop1 .HumanBody b w) ∧ (s.prop3 .ExternalAffection e b x w)) → ((s.prop2 .Involves
    (s.term1 .IdeaOf e) (s.term1 .NatureOf b) w) ∧ (s.prop2 .Involves (s.term1 .IdeaOf e) (s.term1
    .NatureOf x) w))))

-- IIp17 · Opera II, p. 104
def IIp17 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m e x : D, (((s.prop1 .HumanMind m w) ∧ (s.prop3 .ExternalAffection e (s.term1 .BodyOf m) x w)) →
    (s.prop3 .PresentedUntilExclusion m x e w)))

-- IIp18 · Opera II, p. 106
def IIp18 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x y : D, (((s.prop1 .HumanMind m w) ∧ ((x ≠ y) ∧ (s.prop3 .OnceAffectedTogether (s.term1 .BodyOf
    m) x y w))) → (((s.prop2 .LaterImagines m x w) → (s.prop2 .ImmediatelyRecalls m y w)) ∧ ((s.prop2
    .LaterImagines m y w) → (s.prop2 .ImmediatelyRecalls m x w)))))

-- IIp19 · Opera II, p. 107
def IIp19 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, (((s.prop1 .HumanMind m w) ∧ ((s.prop2 .Knows m (s.term1 .BodyOf m) w) ∨ (s.prop2
    .KnowsExistence m (s.term1 .BodyOf m) w))) → (s.prop2 .ViaAffectionIdeas m (s.term1 .BodyOf m) w)))

-- IIp20 · Opera II, p. 108
def IIp20 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .HumanMind m w) → ((s.prop1 .IdeaInGod (s.term1 .IdeaOf m) w) ∧ (s.prop2
    .SameDerivationInGod (s.term1 .IdeaOf m) (s.term1 .IdeaOf (s.term1 .BodyOf m)) w))))

-- IIp21 · Opera II, p. 109
def IIp21 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .HumanMind m w) → (s.prop4 .SameUnion (s.term1 .IdeaOf m) m m (s.term1 .BodyOf m)
    w)))

-- IIp22 · Opera II, p. 109
def IIp22 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m e : D, (((s.prop1 .HumanMind m w) ∧ (s.prop2 .BodilyAffectionOf e m w)) → ((s.prop2 .Perceives m
    e w) ∧ (s.prop2 .Perceives m (s.term1 .IdeaOf e) w))))

-- IIp23 · Opera II, p. 110
def IIp23 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, (((s.prop1 .HumanMind m w) ∧ (s.prop2 .Knows m m w)) → (s.prop1
    .PerceivesIdeasOfBodilyAffections m w)))

-- IIp24 · Opera II, p. 110
def IIp24 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, (((s.prop1 .HumanMind m w) ∧ (s.prop2 .Component x (s.term1 .BodyOf m) w)) → (¬ (s.prop2
    .AdequateKnowledge m x w))))

-- IIp25 · Opera II, p. 111
def IIp25 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ e b x : D, (((s.prop1 .HumanBody b w) ∧ (s.prop3 .ExternalAffection e b x w)) → (¬ (s.prop2
    .InvolvesAdequateKnowledge (s.term1 .IdeaOf e) x w))))

-- IIp26 · Opera II, p. 112
def IIp26 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, (((s.prop1 .HumanMind m w) ∧ (s.prop2 .PerceivesExternalAsExisting m x w)) → (s.prop2
    .ViaAffectionIdeas m x w)))

-- IIp27 · Opera II, p. 112
def IIp27 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ b e : D, (((s.prop1 .HumanBody b w) ∧ (s.prop2 .AffectionOf e b w)) → (¬ (s.prop2
    .InvolvesAdequateKnowledge (s.term1 .IdeaOf e) b w))))

-- IIp28 · Opera II, p. 113
def IIp28 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m e : D, (((s.prop1 .HumanMind m w) ∧ (s.prop2 .BodilyAffectionOf e m w)) → (s.prop2
    .ConfusedInIsolation (s.term1 .IdeaOf e) m w)))

-- IIp29 · Opera II, p. 113
def IIp29 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m e : D, (((s.prop1 .HumanMind m w) ∧ (s.prop2 .BodilyAffectionOf e m w)) → (¬ (s.prop2
    .InvolvesAdequateKnowledge (s.term1 .IdeaOf (s.term1 .IdeaOf e)) m w))))

-- IIp30 · Opera II, p. 114
def IIp30 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .HumanMind m w) → (s.prop2 .OnlyInadequateKnowledge m (s.term1 .DurationOf
    (s.term1 .BodyOf m)) w)))

-- IIp31 · Opera II, p. 115
def IIp31 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, (((s.prop1 .HumanMind m w) ∧ (s.prop2 .ExternalSingular x m w)) → (s.prop2
    .OnlyInadequateKnowledge m (s.term1 .DurationOf x) w)))

-- IIp32 · Opera II, p. 116
def IIp32 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ i : D, ((s.prop1 .Idea i w) → (s.prop1 .TrueIdea (s.term1 .AsReferredToGod i) w)))

-- IIp33 · Opera II, p. 116
def IIp33 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ i : D, ((s.prop1 .Idea i w) → (¬ (∃ x : D, ((s.prop2 .PositiveIn x i w) ∧ (s.prop2 .GroundOfFalsity
    x i w))))))

-- IIp34 · Opera II, p. 116
def IIp34 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m i : D, (((s.prop1 .HumanMind m w) ∧ (s.prop2 .AdequateIn i m w)) → (s.prop1 .TrueIdea i w)))

-- IIp35 · Opera II, p. 116
def IIp35 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ i : D, ((s.prop1 .Idea i w) → ((s.prop1 .FalseIdea i w) ↔ (s.prop1 .InadequateWithPrivation i w))))

-- IIp36 · Opera II, p. 117
def IIp36 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ i j : D, (((s.prop1 .InadequateIdea i w) ∧ (s.prop1 .AdequateIdea j w)) → (s.prop2 .SameNecessity i
    j w)))

-- IIp37 · Opera II, p. 118
def IIp37 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, (((s.prop1 .CommonToAll x w) ∧ ((s.prop1 .EquallyInPartAndWhole x w) ∧ (s.prop1 .Singular
    y w))) → (¬ (s.prop2 .ConstitutesEssence x y w))))

-- IIp38 · Opera II, p. 118
def IIp38 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, (((s.prop1 .CommonToAll x w) ∧ (s.prop1 .EquallyInPartAndWhole x w)) → (s.prop1
    .OnlyConceivableAdequately x w)))

-- IIp39 · Opera II, p. 119
def IIp39 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x m : D, (((s.prop2 .SharedPeculiarityOfHabitualBodies x m w) ∧ (s.prop2
    .EquallyThroughoutThoseBodies x m w)) → (s.prop2 .AdequateIn (s.term1 .IdeaOf x) m w)))

-- IIp40 · Opera II, p. 120
def IIp40 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ i m : D, ((s.prop2 .FollowsFromAdequateIdeas i m w) → (s.prop2 .AdequateIn i m w)))

-- IIp41 · Opera II, p. 122
def IIp41 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ k : D, (((s.prop1 .GroundsError k w) → (s.prop1 .FirstKind k w)) ∧ (((s.prop1 .SecondKind k w) ∨
    (s.prop1 .ThirdKind k w)) → (s.Necessary (fun w1 => (s.prop1 .TrueCognition k w1)) w))))

-- IIp42 · Opera II, p. 123
def IIp42 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ k : D, ((s.prop1 .KindOfKnowledge k w) → ((((s.prop1 .SecondKind k w) ∨ (s.prop1 .ThirdKind k w)) →
    (s.prop1 .TeachesTruthDistinction k w)) ∧ ((s.prop1 .FirstKind k w) → (¬ (s.prop1
    .TeachesTruthDistinction k w))))))

-- IIp43 · Opera II, p. 123
def IIp43 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m i t : D, ((s.prop3 .HasTrueIdeaAt m i t w) → ((s.prop3 .KnowsItTrueAt m i t w) ∧ (¬ (s.Possible
    (fun w1 => (s.prop3 .DoubtsTruthAt m i t w1)) w)))))

-- IIp44 · Opera II, p. 125
def IIp44 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, ((s.prop2 .ConsidersByReason m x w) → ((s.prop2 .SeesAsNecessary m x w) ∧ (¬ (s.prop2
    .SeesAsContingent m x w)))))

-- IIp45 · Opera II, p. 127
def IIp45 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((((s.prop1 .Body x w) ∨ (s.prop1 .Singular x w)) ∧ (s.prop1 .Exists x w)) → (s.Necessary
    (fun w1 => (s.prop2 .Involves (s.term1 .IdeaOf x) (s.term0 .EternalInfiniteEssenceOfGod) w1)) w)))

-- IIp46 · Opera II, p. 127
def IIp46 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ i : D, ((s.prop1 .Idea i w) → (s.prop1 .AdequateAndPerfect (s.term1 .DivineKnowledgeIn i) w)))

-- IIp47 · Opera II, p. 128
def IIp47 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .HumanMind m w) → (s.prop2 .AdequateKnowledge m (s.term0
    .EternalInfiniteEssenceOfGod) w)))

-- IIp48 · Opera II, p. 129
def IIp48 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m v : D, ((s.prop1 .Mind m w) → ((¬ (s.prop1 .AbsoluteWillIn m w)) ∧ ((s.prop2 .VolitionIn v m w) →
    (∃ c : D, ((s.prop2 .DeterminesVolition c v w) ∧ (s.prop1 .RegressOfCauses c w)))))))

-- IIp49 · Opera II, p. 130
def IIp49 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ v m : D, ((s.prop2 .VolitionIn v m w) → (∃ i : D, ((s.prop2 .IdeaIn i m w) ∧ (s.prop2
    .InvolvesAsIdea i v w)))))

-- IIIp1 · Opera II, p. 140
def IIIp1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m i : D, ((s.prop1 .HumanMind m w) → (((s.prop2 .AdequateIn i m w) → (s.Necessary (fun w1 =>
    (s.prop2 .ActiveInRespect m i w1)) w)) ∧ ((s.prop2 .InadequateIn i m w) → (s.Necessary (fun w1 =>
    (s.prop2 .PassiveInRespect m i w1)) w)))))

-- IIIp2 · Opera II, p. 141
def IIIp2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ b m : D, ((s.prop2 .BodyMindPair b m w) → ((¬ (s.Possible (fun w1 => (s.prop2 .DeterminesThought b
    m w1)) w)) ∧ (¬ (s.Possible (fun w1 => (s.prop2 .DeterminesBody m b w1)) w)))))

-- IIIp3 · Opera II, p. 144
def IIIp3 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, (((s.prop1 .MentalAction x w) → (s.prop1 .FromAdequateIdeasAlone x w)) ∧ ((s.prop1 .Passion
    x w) → (s.prop1 .FromInadequateIdeasAlone x w))))

-- IIIp4 · Opera II, p. 145
def IIIp4 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (¬ (s.Possible (fun w1 => (∃ c x : D, ((s.prop2 .Destroys c x w1) ∧ (¬ (s.prop2 .ExternalTo c x
    w1))))) w))

-- IIIp5 · Opera II, p. 145
def IIIp5 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, ((s.Possible (fun w1 => (s.prop2 .Destroys x y w1)) w) → ((s.prop2 .ContraryInThatRespect
    x y w) ∧ (¬ (s.prop2 .CoexistInSameSubjectAsSuch x y w)))))

-- IIIp6 · Opera II, p. 146
def IIIp6 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Thing x w) → (s.prop1 .StrivesAsFarAsItCanToPersist x w)))

-- IIIp7 · Opera II, p. 146
def IIIp7 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Thing x w) → ((s.term1 .Conatus x) = (s.term1 .ActualEssence x))))

-- IIIp8 · Opera II, p. 147
def IIIp8 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Thing x w) → ((s.prop1 .IndefiniteDurationInvolved (s.term1 .Conatus x) w) ∧ (¬
    (s.prop1 .FiniteDurationInvolved (s.term1 .Conatus x) w)))))

-- IIIp9 · Opera II, p. 147
def IIIp9 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m i : D, (((s.prop1 .Mind m w) ∧ ((s.prop2 .ClearAndDistinctIn i m w) ∨ (s.prop2 .ConfusedIn i m
    w))) → ((s.prop1 .StrivesIndefinitely m w) ∧ (s.prop2 .AwareOf m (s.term1 .Conatus m) w))))

-- IIIp10 · Opera II, p. 148
def IIIp10 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m i : D, (((s.prop1 .HumanMind m w) ∧ (s.prop2 .ExcludesBeingOf i (s.term1 .BodyOf m) w)) → ((¬
    (s.Possible (fun w1 => (s.prop2 .IdeaIn i m w1)) w)) ∧ (s.prop2 .ContraryTo i m w))))

-- IIIp11 · Opera II, p. 148
def IIIp11 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x d : D, (((s.prop1 .HumanMind m w) ∧ (s.prop3 .AltersBodilyPower x (s.term1 .BodyOf m) d w)) →
    (s.prop3 .AltersThinkingPower (s.term1 .IdeaOf x) m d w)))

-- IIIp12 · Opera II, p. 150
def IIIp12 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x m : D, ((s.prop2 .SupportsPower x (s.term1 .BodyOf m) w) → (s.prop2 .StrivesToImagine m x w)))

-- IIIp13 · Opera II, p. 150
def IIIp13 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, (((s.prop2 .Imagines m x w) ∧ (s.prop2 .HindersPower x (s.term1 .BodyOf m) w)) → (s.prop2
    .StrivesToRecallExcluders m x w)))

-- IIIp14 · Opera II, p. 151
def IIIp14 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m a b : D, ((s.prop3 .OnceCoaffected m a b w) → (((s.prop2 .LaterAffected m a w) → (s.prop2
    .AlsoAffected m b w)) ∧ ((s.prop2 .LaterAffected m b w) → (s.prop2 .AlsoAffected m a w)))))

-- IIIp15 · Opera II, p. 151
def IIIp15 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Thing x w) → (s.Possible (fun w1 => ((s.prop2 .AccidentalCause x (s.term0 .Joy)
    w1) ∨ ((s.prop2 .AccidentalCause x (s.term0 .Sadness) w1) ∨ (s.prop2 .AccidentalCause x (s.term0
    .Desire) w1)))) w)))

-- IIIp16 · Opera II, p. 152
def IIIp16 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x y : D, ((s.prop3 .ImaginedSimilarity m x y w) → (((s.prop2 .HabitualJoyFrom m y w) → (s.prop2
    .Loves m x w)) ∧ ((s.prop2 .HabitualSadnessFrom m y w) → (s.prop2 .Hates m x w)))))

-- IIIp17 · Opera II, p. 153
def IIIp17 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x y : D, (((s.prop2 .HabitualSadnessFrom m x w) ∧ ((s.prop3 .EquallyJoyfulAnalogue m y x w) ∧
    (s.prop3 .ImaginedSimilarity m x y w))) → ((s.prop2 .Hates m x w) ∧ (s.prop2 .Loves m x w))))

-- IIIp18 · Opera II, p. 154
def IIIp18 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ i x : D, ((s.prop2 .PastOrFutureImage i x w) → (s.prop2 .SameJoyOrSadnessAsPresentImage i x w)))

-- IIIp19 · Opera II, p. 155
def IIIp19 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, ((s.prop2 .Loves m x w) → (((s.prop2 .ImaginesDestroyed m x w) → (s.prop1 .Saddened m w))
    ∧ ((s.prop2 .ImaginesPreserved m x w) → (s.prop1 .Rejoices m w)))))

-- IIIp20 · Opera II, p. 156
def IIIp20 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, (((s.prop2 .Hates m x w) ∧ (s.prop2 .ImaginesDestroyed m x w)) → (s.prop1 .Rejoices m w)))

-- IIIp21 · Opera II, p. 156
def IIIp21 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x a : D, (((s.prop2 .Loves m x w) ∧ (s.prop3 .ImaginesJoyOrSadness m x a w)) → (s.prop3
    .SharesAffectWithMatchingIntensityOrder m x a w)))

-- IIIp22 · Opera II, p. 157
def IIIp22 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x y : D, ((s.prop2 .Loves m x w) → (((s.prop3 .ImaginesGladdening m y x w) → (s.prop2 .Loves m y
    w)) ∧ ((s.prop3 .ImaginesSaddening m y x w) → (s.prop2 .Hates m y w)))))

-- IIIp23 · Opera II, p. 157
def IIIp23 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x a : D, (((s.prop2 .Hates m x w) ∧ (s.prop3 .ImaginesJoyOrSadness m x a w)) → (s.prop3
    .OppositeAffectWithMatchingIntensityOrder m x a w)))

-- IIIp24 · Opera II, p. 158
def IIIp24 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x y : D, ((s.prop2 .Hates m x w) → (((s.prop3 .ImaginesGladdening m y x w) → (s.prop2 .Hates m y
    w)) ∧ ((s.prop3 .ImaginesSaddening m y x w) → (s.prop2 .Loves m y w)))))

-- IIIp25 · Opera II, p. 159
def IIIp25 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x m y : D, (((x = m) ∨ (s.prop2 .Loves m x w)) → (((s.prop3 .ImaginesGladdening m y x w) → (s.prop3
    .StrivesToAffirmOf m y x w)) ∧ ((s.prop3 .ImaginesSaddening m y x w) → (s.prop3 .StrivesToDenyOf m y
    x w)))))

-- IIIp26 · Opera II, p. 159
def IIIp26 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x y : D, ((s.prop2 .Hates m x w) → (((s.prop3 .ImaginesSaddening m y x w) → (s.prop3
    .StrivesToAffirmOf m y x w)) ∧ ((s.prop3 .ImaginesGladdening m y x w) → (s.prop3 .StrivesToDenyOf m
    y x w)))))

-- IIIp27 · Opera II, p. 160
def IIIp27 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x a : D, (((s.prop2 .LikeSelf m x w) ∧ ((s.prop2 .PreviouslyNeutral m x w) ∧ (s.prop3
    .ImaginesAffected m x a w))) → (s.prop2 .SimilarlyAffected m a w)))

-- IIIp28 · Opera II, p. 161
def IIIp28 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, (((s.prop2 .SeenAsPromotingJoy m x w) → (s.prop2 .StrivesToRealize m x w)) ∧ ((s.prop2
    .SeenAsOpposingJoy m x w) → (s.prop2 .StrivesToRemoveOrDestroy m x w))))

-- IIIp29 · Opera II, p. 162
def IIIp29 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, (((s.prop2 .ImaginesPublicJoyAt m x w) → (s.prop2 .StrivesToDo m x w)) ∧ ((s.prop2
    .ImaginesPublicAversionTo m x w) → (s.prop2 .AverseToDoing m x w))))

-- IIIp30 · Opera II, p. 163
def IIIp30 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, ((s.prop2 .Did m x w) → (((s.prop2 .ImaginesPublicJoyAt m x w) → (s.prop1
    .RejoicesWithIdeaOfSelfAsCause m w)) ∧ ((s.prop2 .ImaginesPublicSadnessAt m x w) → (s.prop1
    .SaddenedWithIdeaOfSelfAsCause m w)))))

-- IIIp31 · Opera II, p. 164
def IIIp31 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m n x : D, (((s.prop3 .ImaginesConcordantAttitude m n x w) → (s.prop2 .Reinforced m x w)) ∧
    ((s.prop3 .ImaginesOpposedLoveAndAversion m n x w) → (s.prop2 .Vacillates m x w))))

-- IIIp32 · Opera II, p. 165
def IIIp32 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x m n : D, (((s.prop1 .ExclusiveGood x w) ∧ (s.prop3 .ImaginesEnjoying m n x w)) → (s.prop3
    .StrivesToPreventPossession m n x w)))

-- IIIp33 · Opera II, p. 165
def IIIp33 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, (((s.prop2 .LikeSelf m x w) ∧ (s.prop2 .Loves m x w)) → (s.prop2 .StrivesForReciprocalLove
    m x w)))

-- IIIp34 · Opera II, p. 166
def IIIp34 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x t u : D, (((s.prop2 .Loves m x w) ∧ (s.prop4 .ImaginesStrongerReturn m x t u w)) → (s.prop3
    .GreaterGlory m t u w)))

-- IIIp35 · Opera II, p. 166
def IIIp35 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x y : D, (((s.prop2 .Loves m x w) ∧ ((s.prop3 .ImaginesRivalBondAtLeastAsClose m x y w) ∧
    (s.prop2 .FormerlyExclusive m x w))) → ((s.prop2 .Hates m x w) ∧ (s.prop2 .Envies m y w))))

-- IIIp36 · Opera II, p. 167
def IIIp36 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x t : D, ((s.prop3 .RecallsFormerDelight m x t w) → (s.prop3 .DesiresWithSameCircumstances m x t
    w)))

-- IIIp37 · Opera II, p. 168
def IIIp37 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a b x y : D, (((s.prop2 .GreaterJoySadnessLoveOrHate a b w) ∧ (s.prop4 .DesiresArisingRespectively
    x y a b w)) → (s.prop2 .Stronger x y w)))

-- IIIp38 · Opera II, p. 169
def IIIp38 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, (((s.prop2 .CompleteReversalToHate m x w) ∧ (s.prop2 .EqualOtherCauses m x w)) → ((s.prop2
    .MoreHatredThanWithoutLove m x w) ∧ (s.prop2 .HatredIncreasesWithPriorLove m x w))))

-- IIIp39 · Opera II, p. 169
def IIIp39 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, ((((s.prop2 .Hates m x w) ∧ (¬ (s.prop2 .FearsWorseFromHarm m x w))) → (s.prop2
    .StrivesToHarm m x w)) ∧ (((s.prop2 .Loves m x w) ∧ (¬ (s.prop2 .FearsWorseFromBenefit m x w))) →
    (s.prop2 .StrivesToBenefit m x w))))

-- IIIp40 · Opera II, p. 171
def IIIp40 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, (((s.prop2 .ImaginesHatedBy m x w) ∧ (¬ (s.prop2 .ThinksGaveCause m x w))) → (s.prop2
    .Hates m x w)))

-- IIIp41 · Opera II, p. 172
def IIIp41 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, (((s.prop2 .ImaginesLovedBy m x w) ∧ (¬ (s.prop2 .ThinksGaveCause m x w))) → (s.prop2
    .Loves m x w)))

-- IIIp42 · Opera II, p. 173
def IIIp42 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, (((s.prop2 .BenefitsFromLoveOrHopeOfGlory m x w) ∧ (s.prop2 .SeesIngratitude m x w)) →
    (s.prop1 .Saddened m w)))

-- IIIp43 · Opera II, p. 173
def IIIp43 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, (((s.prop2 .ReciprocalHate m x w) → (s.prop2 .HatredGrows m x w)) ∧ ((s.prop2 .Hates m x
    w) → (s.Possible (fun w1 => (s.prop2 .LoveRemovesHate m x w1)) w))))

-- IIIp44 · Opera II, p. 174
def IIIp44 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, ((s.prop2 .HateCompletelyOvercomeByLove m x w) → ((s.prop2 .Loves m x w) ∧ (s.prop2
    .MoreLoveThanWithoutHate m x w))))

-- IIIp45 · Opera II, p. 175
def IIIp45 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x y : D, (((s.prop2 .LikeSelf m x w) ∧ ((s.prop2 .LikeSelf m y w) ∧ ((s.prop2 .Loves m y w) ∧
    (s.prop3 .ImaginesHating m x y w)))) → (s.prop2 .Hates m x w)))

-- IIIp46 · Opera II, p. 175
def IIIp46 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x g a : D, ((s.prop4 .AffectedUnderForeignGroupDescription m x g a w) → (((a = (s.term0 .Joy)) →
    ((s.prop2 .Loves m x w) ∧ (∀ y : D, ((s.prop2 .Member y g w) → (s.prop2 .Loves m y w))))) ∧ ((a =
    (s.term0 .Sadness)) → ((s.prop2 .Hates m x w) ∧ (∀ y : D, ((s.prop2 .Member y g w) → (s.prop2 .Hates
    m y w))))))))

-- IIIp47 · Opera II, p. 175
def IIIp47 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, ((s.prop2 .JoyAtImaginedHarmToHated m x w) → (s.prop1 .Saddened m w)))

-- IIIp48 · Opera II, p. 176
def IIIp48 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a m x : D, ((s.prop3 .LoveOrHateOf a m x w) → (((s.prop2 .CauseReassigned a x w) → (s.prop1
    .Dissolved a w)) ∧ ((s.prop2 .CauseShared a x w) → (s.prop1 .Diminished a w)))))

-- IIIp49 · Opera II, p. 177
def IIIp49 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a b : D, (((s.prop2 .EqualCausalGround a b w) ∧ ((s.prop2 .MatchedLoveOrHate a b w) ∧ ((s.prop1
    .ObjectImaginedFree a w) ∧ (s.prop1 .ObjectImaginedNecessary b w)))) → (s.prop2 .Stronger a b w)))

-- IIIp50 · Opera II, p. 177
def IIIp50 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Thing x w) → (s.Possible (fun w1 => ((s.prop2 .AccidentalCause x (s.term0 .Hope)
    w1) ∨ (s.prop2 .AccidentalCause x (s.term0 .Fear) w1))) w)))

-- IIIp51 · Opera II, p. 178
def IIIp51 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((s.Possible (fun w1 => (∃ m n x : D, ((m ≠ n) ∧ (s.prop3 .DifferentlyAffectedBy m n x w1)))) w) ∧
    (s.Possible (fun w1 => (∃ m x t u : D, ((t ≠ u) ∧ (s.prop4 .AffectedDifferentlyOverTime m x t u
    w1)))) w))

-- IIIp52 · Opera II, p. 179
def IIIp52 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x y : D, ((((s.prop2 .PreviouslySeenWithOthers m x w) ∨ (s.prop2 .OnlyCommonTraitsImagined m x
    w)) ∧ (s.prop2 .SingularityImagined m y w)) → (s.prop3 .ContemplatesLonger m y x w)))

-- IIIp53 · Opera II, p. 181
def IIIp53 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .ContemplatesSelfAndPower m w) → ((s.prop1 .Rejoices m w) ∧ (s.prop1
    .JoyGrowsWithDistinctness m w))))

-- IIIp54 · Opera II, p. 182
def IIIp54 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, ((s.prop2 .StrivesToImagine m x w) → (s.prop2 .AffirmsActingPowerOfMind x m w)))

-- IIIp55 · Opera II, p. 182
def IIIp55 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .ImaginesImpotence m w) → (s.prop1 .Saddened m w)))

-- IIIp56 · Opera II, p. 184
def IIIp56 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .BasicOrDerivativeAffect a w) → (s.prop1 .AsManySpeciesAsAffectingObjects a w)))

-- IIIp57 · Opera II, p. 186
def IIIp57 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y a b : D, (((s.prop2 .Individuals x y w) ∧ (s.prop4 .CorrespondingAffects a b x y w)) → (s.prop4
    .DifferenceTracksEssences a b x y w)))

-- IIIp58 · Opera II, p. 187
def IIIp58 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((∃ a : D, ((s.prop1 .IsJoy a w) ∧ (s.prop1 .ActiveAffect a w))) ∧ (∃ b : D, ((s.prop1 .IsDesire b w)
    ∧ (s.prop1 .ActiveAffect b w))))

-- IIIp59 · Opera II, p. 188
def IIIp59 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .ActiveAffect a w) → ((s.prop2 .RelatedTo a (s.term0 .Joy) w) ∨ (s.prop2
    .RelatedTo a (s.term0 .Desire) w))))

-- IVp1 · Opera II, p. 211
def IVp1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ i x : D, (((s.prop1 .FalseIdea i w) ∧ (s.prop2 .PositiveIn x i w)) → (¬ (s.prop1
    .RemovedByTruthAsSuch x w))))

-- IVp2 · Opera II, p. 212
def IVp2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Human x w) → (s.prop1 .PassiveInsofarDependentPartOfNature x w)))

-- IVp3 · Opera II, p. 212
def IVp3 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Human x w) → ((s.prop1 .LimitedPersistencePower x w) ∧ (s.prop1
    .SurpassedWithoutBoundByExternalPowers x w))))

-- IVp4 · Opera II, p. 212
def IVp4 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Human x w) → ((¬ (s.Possible (fun w1 => (¬ (s.prop1 .PartOfNature x w1))) w)) ∧
    (¬ (s.Possible (fun w1 => (s.prop1 .OnlySelfExplainedChanges x w1)) w)))))

-- IVp5 · Opera II, p. 214
def IVp5 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a m : D, ((s.prop2 .PassionOf a m w) → ((s.prop2 .MeasuredByRelativeExternalPower a m w) ∧ (¬
    (s.prop2 .MeasuredByOwnStrivingAlone a m w)))))

-- IVp6 · Opera II, p. 214
def IVp6 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .Human m w) → (s.Possible (fun w1 => (∃ a : D, ((s.prop2 .PassionOf a m w1) ∧
    ((s.prop2 .OverpowersOtherActivity a m w1) ∧ (s.prop2 .PersistsStubbornly a m w1))))) w)))

-- IVp7 · Opera II, p. 214
def IVp7 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a b : D, (((s.prop1 .Affect a w) ∧ (s.prop2 .RestrainedOrRemovedBy a b w)) → ((s.prop1 .Affect b w)
    ∧ ((s.prop2 .ContraryTo b a w) ∧ (s.prop2 .Stronger b a w)))))

-- IVp8 · Opera II, p. 215
def IVp8 {D W : Type} (s : Language D W) (_w : W) : Prop :=
  (∀ m : D, (((s.term1 .KnowledgeOfGood m) = (s.term1 .ConsciousJoy m)) ∧ ((s.term1 .KnowledgeOfEvil m)
    = (s.term1 .ConsciousSadness m))))

-- IVp9 · Opera II, p. 216
def IVp9 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a b : D, (((s.prop2 .SameAffectContrasted a b w) ∧ ((s.prop1 .CauseImaginedPresent a w) ∧ (s.prop1
    .CauseImaginedAbsent b w))) → (s.prop2 .Stronger a b w)))

-- IVp10 · Opera II, p. 217
def IVp10 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a b : D, (((s.prop2 .SameObjectAndTemporalDirection a b w) ∧ (s.prop2 .ImaginedTemporallyNearer a b
    w)) → (s.prop2 .Stronger a b w)))

-- IVp11 · Opera II, p. 217
def IVp11 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a b : D, (((s.prop2 .OtherThingsEqual a b w) ∧ ((s.prop1 .ObjectImaginedNecessary a w) ∧ (s.prop1
    .ObjectImaginedNonNecessary b w))) → (s.prop2 .Stronger a b w)))

-- IVp12 · Opera II, p. 218
def IVp12 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a b : D, (((s.prop2 .OtherThingsEqual a b w) ∧ ((s.prop2 .BothKnownAbsent a b w) ∧ ((s.prop1
    .ObjectImaginedPossible a w) ∧ (s.prop1 .ObjectImaginedContingent b w)))) → (s.prop2 .Stronger a b
    w)))

-- IVp13 · Opera II, p. 219
def IVp13 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a b : D, (((s.prop2 .OtherThingsEqual a b w) ∧ ((s.prop1 .ObjectImaginedPast a w) ∧ (s.prop1
    .AbsentContingentObject b w))) → (s.prop2 .Stronger a b w)))

-- IVp14 · Opera II, p. 219
def IVp14 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ k a : D, (((s.prop1 .TrueMoralKnowledge k w) ∧ (s.prop1 .Affect a w)) → ((¬ (s.prop2
    .RestrainsAsTruth k a w)) ∧ ((s.prop2 .Restrains k a w) → (s.prop1 .OperatesAsAffect k w)))))

-- IVp15 · Opera II, p. 220
def IVp15 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ d : D, ((s.prop1 .DesireFromTrueMoralKnowledge d w) → (s.Possible (fun w1 => (s.prop1
    .CheckedByManyPassionateDesires d w1)) w)))

-- IVp16 · Opera II, p. 220
def IVp16 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ d : D, ((s.prop1 .FutureMoralDesire d w) → (s.prop1 .MoreEasilyCheckedByPresentPleasures d w)))

-- IVp17 · Opera II, p. 221
def IVp17 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ d : D, ((s.prop1 .ContingentMoralDesire d w) → (s.prop1 .StillMoreEasilyCheckedByPresentDesires d
    w)))

-- IVp18 · Opera II, p. 221
def IVp18 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a b : D, (((s.prop2 .OtherThingsEqual a b w) ∧ ((s.prop1 .DesireFromJoy a w) ∧ (s.prop1
    .DesireFromSadness b w))) → (s.prop2 .Stronger a b w)))

-- IVp19 · Opera II, p. 223
def IVp19 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, (((s.prop2 .JudgesGood m x w) → (s.Necessary (fun w1 => (s.prop2 .SeeksByNature m x w1))
    w)) ∧ ((s.prop2 .JudgesBad m x w) → (s.Necessary (fun w1 => (s.prop2 .AvoidsByNature m x w1)) w))))

-- IVp20 · Opera II, p. 224
def IVp20 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m n : D, (((s.prop2 .GreaterPowerAndStrivingToPersist m n w) → (s.prop2 .MoreVirtuous m n w)) ∧
    ((s.prop1 .NeglectsPreservation m w) → (s.prop1 .ImpotentInThatRespect m w))))

-- IVp21 · Opera II, p. 225
def IVp21 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .DesiresBlessedActivityAndLife m w) → (s.prop1 .DesiresActualExistenceAndActivity
    m w)))

-- IVp22 · Opera II, p. 225
def IVp22 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ v : D, ((s.prop1 .Virtue v w) → (¬ (s.prop2 .ConceivablyPriorTo v (s.term0 .SelfPreservingStriving)
    w))))

-- IVp23 · Opera II, p. 225
def IVp23 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, ((s.prop2 .ActsAbsolutelyFromVirtue m x w) → ((s.prop2 .DeterminedByUnderstanding m x w) ∧
    (¬ (s.prop2 .DeterminedAsInadequate m x w)))))

-- IVp24 · Opera II, p. 226
def IVp24 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, ((s.prop2 .ActsAbsolutelyFromVirtue m x w) ↔ (s.prop2
    .RationalSelfPreservingActivityForOwnAdvantage m x w)))

-- IVp25 · Opera II, p. 226
def IVp25 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .StrivesToPersist m w) → (¬ (s.prop1 .ForSakeOfSomethingElse (s.term1 .Conatus m)
    w))))

-- IVp26 · Opera II, p. 227
def IVp26 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, (((s.prop2 .RationalAim m x w) → (x = (s.term0 .Understanding))) ∧ ((s.prop2
    .RationallyJudgedUseful m x w) → (s.prop1 .PromotesUnderstanding x w))))

-- IVp27 · Opera II, p. 227
def IVp27 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, (((s.prop1 .CertainlyKnownGood x w) → (s.prop1 .PromotesUnderstanding x w)) ∧ ((s.prop1
    .CertainlyKnownBad x w) → (s.prop1 .CanHinderUnderstanding x w))))

-- IVp28 · Opera II, p. 228
def IVp28 {D W : Type} (s : Language D W) (_w : W) : Prop :=
  (((s.term0 .HighestGoodOfMind) = (s.term0 .KnowledgeOfGod)) ∧ ((s.term0 .HighestVirtueOfMind) =
    (s.term0 .KnowingGod)))

-- IVp29 · Opera II, p. 228
def IVp29 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x m : D, ((((s.prop1 .Singular x w) ∧ (s.prop2 .WhollyDifferent x m w)) → (¬ (s.prop2
    .HelpsOrHindersPower x m w))) ∧ (((s.prop2 .GoodFor x m w) ∨ (s.prop2 .BadFor x m w)) → (s.prop2
    .Common x m w))))

-- IVp30 · Opera II, p. 229
def IVp30 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x m : D, ((¬ (s.prop2 .BadByWhatIsShared x m w)) ∧ ((s.prop2 .BadFor x m w) → (s.prop2
    .ContraryInThatRespect x m w))))

-- IVp31 · Opera II, p. 229
def IVp31 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x m : D, ((s.prop2 .AgreesInNature x m w) → (s.Necessary (fun w1 => (s.prop2 .GoodInThatRespect x m
    w1)) w)))

-- IVp32 · Opera II, p. 230
def IVp32 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m n : D, ((s.prop2 .BothSubjectToPassions m n w) → (¬ (s.prop2 .AgreementGroundedInPassivity m n
    w))))

-- IVp33 · Opera II, p. 231
def IVp33 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((s.Possible (fun w1 => (s.prop0 .DiversityThroughPassions w1)) w) ∧ (s.Possible (fun w1 => (s.prop0
    .InconstancyThroughPassions w1)) w))

-- IVp34 · Opera II, p. 231
def IVp34 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (s.Possible (fun w1 => (∃ m n : D, ((s.prop1 .Human m w1) ∧ ((s.prop1 .Human n w1) ∧ ((m ≠ n) ∧
    ((s.prop2 .BothSubjectToPassions m n w1) ∧ (s.prop2 .MutuallyOpposed m n w1))))))) w)

-- IVp35 · Opera II, p. 232
def IVp35 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m n : D, ((s.prop2 .BothGuidedByReason m n w) → (s.Necessary (fun w1 => (s.prop2
    .AgreeInNatureAsRational m n w1)) w)))

-- IVp36 · Opera II, p. 234
def IVp36 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((s.prop1 .CommonToAll (s.term0 .HighestGoodOfVirtuous) w) ∧ (s.Possible (fun w1 => (s.prop1
    .AllEquallyEnjoy (s.term0 .HighestGoodOfVirtuous) w1)) w))

-- IVp37 · Opera II, p. 235
def IVp37 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, (((s.prop1 .PursuesVirtue m w) ∧ (s.prop2 .DesiresGoodForSelf m x w)) → ((s.prop2
    .DesiresForOthers m x w) ∧ (s.prop2 .DesireGrowsWithKnowledgeOfGod m x w))))

-- IVp38 · Opera II, p. 239
def IVp38 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x m : D, ((((s.prop2 .ExpandsCapacityToAffect x m w) ∨ (s.prop2 .ExpandsCapacityToBeAffected x m
    w)) → ((s.prop2 .UsefulTo x m w) ∧ (s.prop2 .UseTracksCapacityGain x m w))) ∧ ((s.prop2
    .ReducesBodilyCapacity x m w) → (s.prop2 .HarmfulTo x m w))))

-- IVp39 · Opera II, p. 239
def IVp39 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x m : D, (((s.prop2 .PreservesMotionRestRatio x m w) → (s.prop2 .GoodFor x m w)) ∧ ((s.prop2
    .ChangesMotionRestRatio x m w) → (s.prop2 .BadFor x m w))))

-- IVp40 · Opera II, p. 241
def IVp40 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, (((s.prop1 .PromotesConcord x w) → (s.prop1 .Useful x w)) ∧ ((s.prop1
    .IntroducesCivicDiscord x w) → (s.prop1 .Bad x w))))

-- IVp41 · Opera II, p. 241
def IVp41 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((s.prop1 .DirectlyGood (s.term0 .Joy) w) ∧ ((¬ (s.prop1 .DirectlyBad (s.term0 .Joy) w)) ∧ (s.prop1
    .DirectlyBad (s.term0 .Sadness) w)))

-- IVp42 · Opera II, p. 241
def IVp42 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((¬ (s.Possible (fun w1 => (s.prop1 .Excessive (s.term0 .Cheerfulness) w1)) w)) ∧ ((s.prop1
    .AlwaysGood (s.term0 .Cheerfulness) w) ∧ (s.prop1 .AlwaysBad (s.term0 .Melancholy) w)))

-- IVp43 · Opera II, p. 242
def IVp43 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((s.Possible (fun w1 => ((s.prop1 .Excessive (s.term0 .LocalPleasure) w1) ∧ (s.prop1 .Bad (s.term0
    .LocalPleasure) w1))) w) ∧ (((s.prop1 .Bad (s.term0 .LocalPleasure) w) ∨ (s.prop1 .BadInRespect
    (s.term0 .Joy) w)) → (s.Possible (fun w1 => (s.prop2 .GoodAsCheck (s.term0 .Pain) (s.term0
    .TheExcess) w1)) w)))

-- IVp44 · Opera II, p. 242
def IVp44 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((s.Possible (fun w1 => (s.prop1 .Excessive (s.term0 .LoveAffect) w1)) w) ∧ (s.Possible (fun w1 =>
    (s.prop1 .Excessive (s.term0 .Desire) w1)) w))

-- IVp45 · Opera II, p. 243
def IVp45 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (¬ (s.Possible (fun w1 => (s.prop1 .Good (s.term0 .Hatred) w1)) w))

-- IVp46 · Opera II, p. 245
def IVp46 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m n : D, (((s.prop1 .GuidedByReason m w) ∧ (s.prop2 .HostileTo n m w)) → (s.prop2
    .StrivesAsAbleToRepayWithLoveOrGenerosity m n w)))

-- IVp47 · Opera II, p. 245
def IVp47 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((¬ (s.Possible (fun w1 => (s.prop1 .GoodInItself (s.term0 .Hope) w1)) w)) ∧ (¬ (s.Possible (fun w1 =>
    (s.prop1 .GoodInItself (s.term0 .Fear) w1)) w)))

-- IVp48 · Opera II, p. 246
def IVp48 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((s.prop1 .AlwaysBad (s.term0 .Overestimation) w) ∧ (s.prop1 .AlwaysBad (s.term0 .Underestimation) w))

-- IVp49 · Opera II, p. 246
def IVp49 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m n : D, (((s.prop2 .Overestimates m n w) ∧ (s.prop2 .PerceivesOverestimation n m w)) → (s.prop1
    .ReadilyMakesProud n w)))

-- IVp50 · Opera II, p. 247
def IVp50 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .GuidedByReason m w) → ((s.prop2 .BadInItselfFor (s.term0 .Pity) m w) ∧ (s.prop2
    .UselessInItselfFor (s.term0 .Pity) m w))))

-- IVp51 · Opera II, p. 248
def IVp51 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((s.prop1 .CompatibleWithReason (s.term0 .Favour) w) ∧ (s.Possible (fun w1 => (s.prop1
    .ArisesFromReason (s.term0 .Favour) w1)) w))

-- IVp52 · Opera II, p. 248
def IVp52 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((s.Possible (fun w1 => (∃ y : D, ((s.prop1 .SelfContentment y w1) ∧ (s.prop1 .ArisesFromReason y
    w1)))) w) ∧ (∀ x : D, ((s.prop1 .HighestSelfContentment x w) → (s.prop1 .ArisesFromReason x w))))

-- IVp53 · Opera II, p. 249
def IVp53 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((¬ (s.prop1 .Virtue (s.term0 .Humility) w)) ∧ (¬ (s.prop1 .ArisesFromReason (s.term0 .Humility) w)))

-- IVp54 · Opera II, p. 250
def IVp54 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((¬ (s.prop1 .Virtue (s.term0 .Repentance) w)) ∧ ((¬ (s.prop1 .ArisesFromReason (s.term0
    .Repentance) w)) ∧ ((s.prop1 .Repents m w) → (s.prop1 .DoublyPowerless m w)))))

-- IVp55 · Opera II, p. 250
def IVp55 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, (((s.prop1 .ExtremePride m w) ∨ (s.prop1 .ExtremeSelfAbasement m w)) → (s.prop1
    .ExtremeSelfIgnorance m w)))

-- IVp56 · Opera II, p. 250
def IVp56 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, (((s.prop1 .ExtremePride m w) ∨ (s.prop1 .ExtremeSelfAbasement m w)) → (s.prop1
    .IndicatesExtremeMentalImpotence m w)))

-- IVp57 · Opera II, p. 251
def IVp57 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .Proud m w) → ((s.prop1 .LikesFlatterersPresent m w) ∧ (s.prop1
    .HatesGenerousPresent m w))))

-- IVp58 · Opera II, p. 253
def IVp58 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((s.prop1 .CompatibleWithReason (s.term0 .Glory) w) ∧ (s.Possible (fun w1 => (s.prop1
    .ArisesFromReason (s.term0 .Glory) w1)) w))

-- IVp59 · Opera II, p. 254
def IVp59 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, ((s.prop2 .DeterminedToActionByPassion m x w) → (s.Possible (fun w1 => (s.prop2
    .DeterminedByReasonWithoutPassion m x w1)) w)))

-- IVp60 · Opera II, p. 255
def IVp60 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ d m : D, ((s.prop2 .DesireFromPartialJoyOrSadness d m w) → (¬ (s.prop2 .ConsidersWholeAdvantage d m
    w))))

-- IVp61 · Opera II, p. 256
def IVp61 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ d : D, ((s.prop1 .RationalDesire d w) → (¬ (s.Possible (fun w1 => (s.prop1 .Excessive d w1)) w))))

-- IVp62 · Opera II, p. 257
def IVp62 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a b : D, ((s.prop2 .RationalTemporalVariants a b w) → (s.prop2 .EquallyAffected a b w)))

-- IVp63 · Opera II, p. 258
def IVp63 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, (((s.prop1 .GuidedByFear m w) ∧ (s.prop1 .DoesGoodToAvoidEvil m w)) → (¬ (s.prop1
    .GuidedByReason m w))))

-- IVp64 · Opera II, p. 259
def IVp64 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ k : D, ((s.prop1 .KnowledgeOfEvilToken k w) → (s.prop1 .InadequateCognition k w)))

-- IVp65 · Opera II, p. 259
def IVp65 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x y : D, ((s.prop1 .GuidedByReason m w) → (((s.prop2 .GreaterGood x y w) → (s.prop3 .Prefers m x
    y w)) ∧ ((s.prop2 .LesserEvil x y w) → (s.prop3 .Prefers m x y w)))))

-- IVp66 · Opera II, p. 260
def IVp66 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x y : D, ((s.prop1 .GuidedByReason m w) → (((s.prop2 .GreaterFutureGoodVsPresent x y w) →
    (s.prop3 .Prefers m x y w)) ∧ ((s.prop2 .LesserPresentEvilVsFuture x y w) → (s.prop3 .Prefers m x y
    w)))))

-- IVp67 · Opera II, p. 261
def IVp67 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .FreeHuman m w) → ((s.prop2 .ThinksLeastOf m (s.term0 .Death) w) ∧ (s.prop1
    .MeditatesOnLifeNotDeath m w))))

-- IVp68 · Opera II, p. 261
def IVp68 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .BornFreeAndStillFree m w) → (¬ (s.prop1 .FormsConceptOfGoodOrEvil m w))))

-- IVp69 · Opera II, p. 262
def IVp69 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .FreeHuman m w) → (s.prop1 .EqualVirtueInAvoidingAndOvercomingDanger m w)))

-- IVp70 · Opera II, p. 262
def IVp70 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .FreeAmongIgnorant m w) → (s.prop1 .TriesAsAbleToDeclineTheirBenefits m w)))

-- IVp71 · Opera II, p. 263
def IVp71 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m n : D, ((s.prop2 .MostGratefulToEachOther m n w) → ((s.prop1 .FreeHuman m w) ∧ (s.prop1
    .FreeHuman n w))))

-- IVp72 · Opera II, p. 264
def IVp72 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .FreeHuman m w) → ((s.prop1 .NeverActsDeceitfully m w) ∧ (s.prop1
    .AlwaysActsInGoodFaith m w))))

-- IVp73 · Opera II, p. 264
def IVp73 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .GuidedByReason m w) → (s.prop1 .FreerUnderCommonDecisionThanAlone m w)))

-- Vp1 · Opera II, p. 281
def Vp1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .HumanMind m w) → (s.prop2 .SameOrderingOfThoughtsAndBodilyAffections m (s.term1
    .BodyOf m) w)))

-- Vp2 · Opera II, p. 281
def Vp2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a x : D, ((s.prop2 .DetachedAndReassociated a x w) → (s.prop2
    .DissolvedLoveHateAndVacillationToward a x w)))

-- Vp3 · Opera II, p. 282
def Vp3 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a m t : D, (((s.prop1 .Passion a w) ∧ (s.prop3 .FormsClearDistinctIdeaAt m a t w)) → (s.prop2
    .CeasesToBePassiveAt a t w)))

-- Vp4 · Opera II, p. 282
def Vp4 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ e : D, ((s.prop1 .BodilyAffection e w) → (s.Possible (fun w1 => (∃ i : D, ((s.prop2
    .FormedByUsAsConceptOf i e w1) ∧ (s.prop2 .ClearDistinctConceptOf i e w1)))) w)))

-- Vp5 · Opera II, p. 284
def Vp5 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a b : D, (((s.prop1 .SimplyImaginedWithoutModalQualification a w) ∧ (s.prop2 .OtherThingsEqual a b
    w)) → (s.prop2 .AtLeastAsStrong a b w)))

-- Vp6 · Opera II, p. 284
def Vp6 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m n : D, ((s.prop2 .UnderstandsMoreAsNecessary m n w) → ((s.prop2 .MorePowerOverAffects m n w) ∧
    (s.prop2 .SuffersLess m n w))))

-- Vp7 · Opera II, p. 285
def Vp7 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a b : D, (((s.prop1 .RationalAffect a w) ∧ (s.prop1 .AffectTowardAbsentSingular b w)) → (s.prop2
    .StrongerOverTime a b w)))

-- Vp8 · Opera II, p. 286
def Vp8 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a b : D, ((s.prop2 .MoreConcurrentExcitingCauses a b w) → (s.prop2 .Stronger a b w)))

-- Vp9 · Opera II, p. 286
def Vp9 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a b : D, (((s.prop2 .EqualIntensity a b w) ∧ (s.prop2 .MoreDistinctCausesConsideredTogether a b w))
    → ((s.prop2 .LessHarmful a b w) ∧ ((s.prop2 .LessPassiveUnder a b w) ∧ (s.prop2 .LessPerCause a b
    w)))))

-- Vp10 · Opera II, p. 287
def Vp10 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m t : D, ((s.prop2 .UntroubledByContraryAffects m t w) → (s.prop2
    .CanOrderBodilyAffectionsByIntellect m t w)))

-- Vp11 · Opera II, p. 289
def Vp11 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, ((s.prop2 .ImageRelatedToMoreThings x y w) → ((s.prop2 .MoreFrequent x y w) ∧ (s.prop2
    .OccupiesMindMore x y w))))

-- Vp12 · Opera II, p. 289
def Vp12 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ i x y : D, (((s.prop1 .Image i w) ∧ ((s.prop1 .ImageOfClearlyUnderstoodObject x w) ∧ (s.prop1
    .OtherImage y w))) → (s.prop3 .MoreEasilyJoinedToThan i x y w)))

-- Vp13 · Opera II, p. 290
def Vp13 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, ((s.prop2 .LinkedToMoreImages x y w) → (s.prop2 .MoreFrequent x y w)))

-- Vp14 · Opera II, p. 290
def Vp14 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .Mind m w) → (s.Possible (fun w1 => (∀ e : D, ((s.prop2 .BodilyAffectionOf e m w1)
    → (s.prop2 .ReferredToIdeaOfGod m e w1)))) w)))

-- Vp15 · Opera II, p. 290
def Vp15 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .ClearlyUnderstandsSelfAndAffects m w) → ((s.prop2 .Loves m (s.term0 .God) w) ∧
    (s.prop2 .LoveTracksUnderstanding m (s.term0 .God) w))))

-- Vp16 · Opera II, p. 290
def Vp16 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .LoveFromClearSelfUnderstanding a w) → (s.Necessary (fun w1 => (s.prop1
    .OccupiesMindMost a w1)) w)))

-- Vp17 · Opera II, p. 291
def Vp17 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((s.prop1 .Passionless (s.term0 .God) w) ∧ ((¬ (s.prop2 .AffectedBy (s.term0 .God) (s.term0 .Joy) w))
    ∧ (¬ (s.prop2 .AffectedBy (s.term0 .God) (s.term0 .Sadness) w))))

-- Vp18 · Opera II, p. 291
def Vp18 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .Human m w) → (¬ (s.Possible (fun w1 => (s.prop2 .Hates m (s.term0 .God) w1))
    w))))

-- Vp19 · Opera II, p. 292
def Vp19 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop2 .Loves m (s.term0 .God) w) → (¬ (s.Possible (fun w1 => (s.prop2
    .StrivesForReciprocalLove m (s.term0 .God) w1)) w))))

-- Vp20 · Opera II, p. 292
def Vp20 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .LoveFromClearSelfUnderstanding a w) → ((¬ (s.Possible (fun w1 => (s.prop1
    .TaintedByEnvyOrJealousy a w1)) w)) ∧ (s.prop1 .StrengthenedByImaginedFellowship a w))))

-- Vp21 · Opera II, p. 294
def Vp21 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m t : D, ((s.prop2 .ImaginesOrRemembersAt m t w) → (s.prop2 .BodyEnduresAt (s.term1 .BodyOf m) t
    w)))

-- Vp22 · Opera II, p. 295
def Vp22 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ b : D, ((s.prop1 .HumanBody b w) → (s.Necessary (fun w1 => (∃ i : D, ((s.prop1 .IdeaInGod i w1) ∧
    (s.prop2 .ExpressesEternalAspectOfEssence i b w1)))) w)))

-- Vp23 · Opera II, p. 295
def Vp23 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .HumanMind m w) → ((¬ (s.Possible (fun w1 => (s.prop1 .WhollyDestroyedWithBody m
    w1)) w)) ∧ (∃ x : D, ((s.prop2 .RemainsOf x m w) ∧ (s.prop1 .Eternal x w))))))

-- Vp24 · Opera II, p. 296
def Vp24 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m n : D, ((s.prop2 .MoreUnderstandingOfSingulars m n w) → (s.prop2 .MoreUnderstandingOfGod m n w)))

-- Vp25 · Opera II, p. 296
def Vp25 {D W : Type} (s : Language D W) (_w : W) : Prop :=
  (((s.term0 .HighestStrivingOfMind) = (s.term0 .ThirdKindUnderstanding)) ∧ ((s.term0
    .HighestVirtueOfMind) = (s.term0 .ThirdKindUnderstanding)))

-- Vp26 · Opera II, p. 297
def Vp26 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m n : D, ((s.prop2 .MoreAptForThirdKind m n w) → (s.prop2 .GreaterDesireForThirdKind m n w)))

-- Vp27 · Opera II, p. 297
def Vp27 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .ThirdKindUnderstandingIn m w) → (s.prop1 .HighestSelfContentmentArises m w)))

-- Vp28 · Opera II, p. 297
def Vp28 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((¬ (s.Possible (fun w1 => (s.prop2 .Generates (s.term0 .FirstKindKnowledge) (s.term0
    .DesireForThirdKind) w1)) w)) ∧ (s.Possible (fun w1 => (s.prop2 .Generates (s.term0
    .SecondKindKnowledge) (s.term0 .DesireForThirdKind) w1)) w))

-- Vp29 · Opera II, p. 298
def Vp29 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, ((s.prop2 .UnderstandsEternally m x w) → ((s.prop2 .ThroughEternalBodilyEssence m x w) ∧
    (¬ (s.prop2 .ThroughPresentBodilyExistence m x w)))))

-- Vp30 · Opera II, p. 299
def Vp30 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .KnowsSelfAndBodyEternally m w) → ((s.Necessary (fun w1 => (s.prop2 .Knows m
    (s.term0 .God) w1)) w) ∧ (s.prop1 .KnowsInAndThroughGod m w))))

-- Vp31 · Opera II, p. 299
def Vp31 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ k m : D, ((s.prop2 .ThirdKindKnowledgeOf k m w) → (s.prop2 .FormalCauseAsEternal m k w)))

-- Vp32 · Opera II, p. 300
def Vp32 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, ((s.prop2 .UnderstandsByThirdKind m x w) → ((s.prop2 .DelightsIn m x w) ∧ (s.prop2
    .AccompaniedByIdeaOfGodAsCause m x w))))

-- Vp33 · Opera II, p. 300
def Vp33 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .IntellectualLoveFromThirdKind a w) → (s.prop1 .Eternal a w)))

-- Vp34 · Opera II, p. 301
def Vp34 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m t : D, ((s.prop2 .SubjectToPassionsAt m t w) → (s.prop2 .BodyEnduresAt (s.term1 .BodyOf m) t w)))

-- Vp35 · Opera II, p. 302
def Vp35 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∃ a : D, ((s.prop3 .IntellectualLoveOf a (s.term0 .God) (s.term0 .God) w) ∧ (s.prop1 .Infinite a w)))

-- Vp36 · Opera II, p. 302
def Vp36 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m a : D, (((s.prop1 .HumanMind m w) ∧ (s.prop2 .IntellectualLoveOfMindTowardGod m a w)) → ((a =
    (s.term1 .DivineSelfLoveAsExplainedThroughEternalEssenceOf m)) ∧ (s.prop2 .PartOf a (s.term0
    .InfiniteDivineLove) w))))

-- Vp37 · Opera II, p. 303
def Vp37 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a x : D, (((s.prop1 .IntellectualLoveFromThirdKind a w) ∧ (s.prop1 .Thing x w)) → ((¬ (s.prop2
    .ContraryTo x a w)) ∧ (¬ (s.Possible (fun w1 => (s.prop2 .Removes x a w1)) w)))))

-- Vp38 · Opera II, p. 304
def Vp38 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m n : D, ((s.prop2 .MoreUnderstoodBySecondAndThirdKinds m n w) → ((s.prop2
    .LessPassivityToBadAffects m n w) ∧ (s.prop2 .LessFearOfDeath m n w))))

-- Vp39 · Opera II, p. 304
def Vp39 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, (((s.prop1 .Human m w) ∧ (s.prop1 .HighlyCapableBody (s.term1 .BodyOf m) w)) → (s.prop1
    .GreatestPartEternal (s.term1 .MindOf m) w)))

-- Vp40 · Opera II, p. 306
def Vp40 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, (((s.prop2 .MorePerfect x y w) → ((s.prop2 .MoreActive x y w) ∧ (s.prop2 .LessPassive x y
    w))) ∧ ((s.prop2 .MoreActive x y w) → (s.prop2 .MorePerfect x y w))))

-- Vp41 · Opera II, p. 306
def Vp41 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (s.EvenWithoutKnowingEternity (fun w1 => ((s.prop1 .Primary (s.term0 .Piety) w1) ∧ ((s.prop1 .Primary
    (s.term0 .Religion) w1) ∧ (∀ x : D, ((s.prop1 .RelatedInPartFourToStrengthOrGenerosity x w1) →
    (s.prop1 .Primary x w1)))))) w)

-- Vp42 · Opera II, p. 307
def Vp42 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (((s.term0 .Blessedness) = (s.term0 .VirtueItself)) ∧ ((¬ (s.prop2 .RewardOf (s.term0 .Blessedness)
    (s.term0 .VirtueItself) w)) ∧ ((¬ (s.prop2 .BecauseOf (s.term0 .EnjoyBlessedness) (s.term0
    .RestrainAppetites) w)) ∧ (s.prop2 .BecauseOf (s.term0 .CanRestrainAppetites) (s.term0
    .EnjoyBlessedness) w))))

end Ethica.Text
