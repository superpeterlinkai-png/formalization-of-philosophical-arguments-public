/-! Generated from propositions.jsonl by index.py.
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
  | ActiveDesire
  | ActiveJoy
  | ActsFromOwnLawsAlone
  | ActualIntellect
  | AdequateAndPerfect
  | AdequateIdea
  | AdmitsVariationInSpeed
  | Affect
  | AffectTowardAbsentSingular
  | AffectedWithoutPowerChange
  | AllEquallyEnjoy
  | AlwaysActsInGoodFaith
  | AlwaysBad
  | AlwaysGood
  | Ambition
  | Anger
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
  | BodilyAffection
  | BodilyPowerChangeWithItsIdea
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
  | ClearDistinctObjectImage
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
  | Consternation
  | ConstrainedTogether
  | ContemplatesSelfAndPower
  | Contempt
  | Contingent
  | ContingentByEssenceAlone
  | ContingentMoralDesire
  | Courtesy
  | Cowardice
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
  | EssenceExcludesBeing
  | Eternal
  | Excessive
  | ExclusiveGood
  | ExistenceFollowsFromDefinitionAlone
  | Exists
  | ExistsByOwnNecessity
  | ExpressesEternalInfiniteEssence
  | ExternallyDeterminedToBeingAndAction
  | ExtremePride
  | ExtremeSelfAbasement
  | ExtremeSelfIgnorance
  | FalseIdea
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
  | FromOwnActImaginedBlamed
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
  | ImaginesAbsencesMoreThanPresences
  | ImaginesImpotence
  | ImmoderateDesireAndLoveOfDrinking
  | ImmoderateDesireAndLoveOfWealth
  | ImmoderateDesireForGlory
  | ImmoderateDesireOrLoveOfFeasting
  | ImpotentInThatRespect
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
  | WithIdeaOfExternalCause
  | WithIdeaOfHarmToSimilarOther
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
  | CanLimit
  | CanOrderBodilyAffectionsByIntellect
  | CauseReassigned
  | CauseShared
  | Causes
  | CeasesToBePassiveAt
  | ChangesMotionRestRatio
  | ChangesSurfaceOf
  | ClearDistinctConceptOf
  | ClearIn
  | ClearlyUnderstoodThrough
  | ClearlyUnderstoodThroughAlone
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
  | EasierToAssociateWith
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
  | LeavesTraceOn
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
  | TrueIn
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
  | LoveOrHateOf
  | OnceAffectedTogether
  | OnceCoaffected
  | OpposedActionsIn
  | OppositeAffectWithMatchingIntensityOrder
  | Prefers
  | PresentedUntilExclusion
  | RecallsFormerDelight
  | RepeatedFluidImpactOnSoftPart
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
  | Generosity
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
  | StrengthOfMind
  | TheExcess
  | Things
  | ThirdKindUnderstanding
  | Thought
  | Underestimation
  | Understanding
  | VirtueItself

inductive Term1 where
  | ActualEssence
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

def Id1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .SelfCause x w) ↔ (s.prop1 .EssenceEntailsBeing x w)))

def Id2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .FiniteInKind x w) ↔ (∃ y : D, ((y ≠ x) ∧ ((s.prop2 .SameNature x y w) ∧ (s.prop2
    .CanLimit y x w))))))

def Id3 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Sub x w) ↔ ((s.prop2 .In x x w) ∧ (s.prop1 .ConceivedThroughSelf x w))))

def Id4 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x a : D, ((s.prop2 .Attr x a w) ↔ ((s.prop1 .Sub x w) ∧ (s.prop2
    .IntellectPerceivesAsConstitutingEssence a x w))))

def Id5 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Mode x w) ↔ (∃ y : D, ((y ≠ x) ∧ ((s.prop2 .In x y w) ∧ (s.prop2
    .ConceivedThrough x y w))))))

def Id6 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((s.prop1 .Sub (s.term0 .God) w) ∧ ((s.prop1 .AbsolutelyInfinite (s.term0 .God) w) ∧ ((s.prop1
    .InfinitelyManyAttributes (s.term0 .God) w) ∧ (∀ a : D, ((s.prop2 .Attr (s.term0 .God) a w) →
    (s.prop1 .ExpressesEternalInfiniteEssence a w))))))

def Id7 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, (((s.prop1 .Free x w) ↔ ((s.prop1 .ExistsByOwnNecessity x w) ∧ (s.prop1 .SelfDeterminedAlone
    x w))) ∧ ((s.prop1 .Compelled x w) ↔ (s.prop1 .ExternallyDeterminedToBeingAndAction x w))))

def Id8 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Eternal x w) ↔ (s.prop1 .ExistenceFollowsFromDefinitionAlone x w)))

def Ia1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Exists x w) → ((s.prop2 .In x x w) ∨ (∃ y : D, ((y ≠ x) ∧ (s.prop2 .In x y
    w))))))

def Ia2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((¬ (∃ y : D, ((y ≠ x) ∧ (s.prop2 .ConceivedThrough x y w)))) → (s.prop1
    .ConceivedThroughSelf x w)))

def Ia3 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, (((s.prop2 .DeterminateCause x y w) → (s.Necessary (fun w1 => (s.prop1 .EffectFollows y
    w1)) w)) ∧ ((¬ (∃ z : D, (s.prop2 .DeterminateCause z y w))) → (¬ (s.Possible (fun w1 => (s.prop1
    .EffectFollows y w1)) w)))))

def Ia4 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, ((s.prop2 .Causes x y w) → ((s.prop2 .DependsOn (s.term1 .KnowledgeOf y) (s.term1
    .KnowledgeOf x) w) ∧ (s.prop2 .Involves (s.term1 .KnowledgeOf y) (s.term1 .KnowledgeOf x) w))))

def Ia5 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, ((¬ (s.prop2 .Common x y w)) → ((¬ (s.prop2 .ConceivedThrough x y w)) ∧ (¬ (s.prop2
    .Involves (s.term1 .ConceptOf x) (s.term1 .ConceptOf y) w)))))

def Ia6 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ i : D, ((s.prop1 .TrueIdea i w) → (s.prop2 .AgreesWith i (s.term1 .ObjectOf i) w)))

def Ia7 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .ConceivableAsAbsent x w) → (¬ (s.prop1 .EssenceEntailsBeing x w))))

def IId1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Body x w) ↔ ((s.prop2 .ModeUnder x (s.term0 .Extension) w) ∧ (s.prop1
    .DeterminatelyExpressesDivineEssence x w))))

def IId2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, ((s.prop2 .BelongsToEssence x y w) ↔ ((s.prop2 .GivenTogetherNecessarily x y w) ∧ (s.prop2
    .RemovedTogetherNecessarily x y w))))

def IId3 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ i : D, ((s.prop1 .Idea i w) ↔ (∃ m : D, ((s.prop1 .Mind m w) ∧ (s.prop2 .FormsAsThinking m i w)))))

def IId4 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ i : D, ((s.prop1 .AdequateIdea i w) ↔ ((s.prop1 .Idea i w) ∧ (s.prop1 .HasAllIntrinsicMarksOfTruth
    i w))))

def IId5 {D W : Type} (s : Language D W) (_w : W) : Prop :=
  (∀ x : D, ((s.term1 .DurationOf x) = (s.term1 .IndefiniteContinuationOfExistence x)))

def IId6 {D W : Type} (s : Language D W) (_w : W) : Prop :=
  ((s.term0 .Reality) = (s.term0 .Perfection))

def IId7 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Singular x w) ↔ (s.prop1 .FiniteDeterminate x w)))

def IIa1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Human x w) → (¬ (s.prop1 .EssenceEntailsNecessaryExistence x w))))

def IIa2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Human x w) → (s.prop1 .Thinks x w)))

def IIa3 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, (((s.prop2 .NonIdeationalThoughtOf m x w) → (s.prop2 .HasIdeaOf m x w)) ∧ (s.Possible (fun
    w1 => (s.prop2 .IdeaWithoutOtherModes m x w1)) w)))

def IIa4 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∃ b : D, ((s.prop1 .Body b w) ∧ (s.prop1 .PerceivedAsMultiplyAffected b w)))

def IIa5 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, (((s.prop1 .Singular x w) ∧ (s.prop1 .SensedOrPerceivedByUs x w)) → ((s.prop1 .Body x w) ∨
    (s.prop2 .ModeUnder x (s.term0 .Thought) w))))

def IIpost1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ b : D, ((s.prop1 .HumanBody b w) → (s.prop1 .ComposedOfManyDiverseComplexIndividuals b w)))

def IIpost2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ b : D, ((s.prop1 .HumanBody b w) → (s.prop1 .HasFluidSoftAndHardParts b w)))

def IIpost3 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ b : D, ((s.prop1 .HumanBody b w) → ((s.prop1 .MultiplyAffectedFromOutside b w) ∧ (∀ x : D,
    ((s.prop2 .Component x b w) → (s.prop1 .MultiplyAffectedFromOutside x w))))))

def IIpost4 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ b : D, ((s.prop1 .HumanBody b w) → (s.prop1 .PreservationNeedsManyRegeneratingBodies b w)))

def IIpost5 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y b : D, ((s.prop3 .RepeatedFluidImpactOnSoftPart x y b w) → ((s.prop2 .ChangesSurfaceOf x y w) ∧
    (s.prop2 .LeavesTraceOn x y w))))

def IIpost6 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ b : D, ((s.prop1 .HumanBody b w) → (s.prop1 .CanMoveAndArrangeExternalBodiesInManyWays b w)))

def IIId1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ c e : D, ((s.prop2 .Causes c e w) → (((s.prop2 .AdequateCause c e w) ↔ (s.prop2
    .ClearlyUnderstoodThrough e c w)) ∧ ((s.prop2 .PartialCause c e w) ↔ (¬ (s.prop2
    .ClearlyUnderstoodThroughAlone e c w))))))

def IIId2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x e : D, ((s.prop2 .EventInOrFrom e x w) → (((s.prop2 .ActsIn x e w) ↔ (s.prop2 .AdequateCause x e
    w)) ∧ ((s.prop2 .PassiveIn x e w) ↔ (s.prop2 .PartialCause x e w)))))

def IIId3 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Affect a w) ↔ (s.prop1 .BodilyPowerChangeWithItsIdea a w)))

def IIIpost1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ b : D, ((s.prop1 .HumanBody b w) → ((s.Possible (fun w1 => (s.prop1 .PowerRaised b w1)) w) ∧
    ((s.Possible (fun w1 => (s.prop1 .PowerLowered b w1)) w) ∧ (s.Possible (fun w1 => (s.prop1
    .AffectedWithoutPowerChange b w1)) w)))))

def IIIpost2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ b : D, ((s.prop1 .HumanBody b w) → (s.Possible (fun w1 => (s.prop1
    .ManyChangesWithRetainedTracesAndImages b w1)) w)))

def IVd1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Good x w) ↔ (s.prop1 .CertainlyKnownUsefulToUs x w)))

def IVd2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Bad x w) ↔ (s.prop1 .CertainlyKnownToPreventAttainingAGood x w)))

def IVd3 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Singular x w) → ((s.prop1 .ContingentByEssenceAlone x w) ↔ ((¬ (s.prop1
    .EssenceEntailsBeing x w)) ∧ (¬ (s.prop1 .EssenceExcludesBeing x w))))))

def IVd4 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Singular x w) → ((s.prop1 .PossibleRelativeToCauses x w) ↔ (s.prop1
    .UnknownWhetherCausesDeterminedToProduce x w))))

def IVd5 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a b : D, ((s.prop2 .ConflictingAffects a b w) ↔ ((s.prop1 .Affect a w) ∧ ((s.prop1 .Affect b w) ∧
    (s.prop2 .PullInDifferentDirections a b w)))))

def IVd6 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .TemporallyQualifiedAffect a w) ↔ ((s.prop1 .Affect a w) ∧ (s.prop1
    .RelatedToPastPresentOrFutureImage a w))))

def IVd7 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .EndForWhichWeAct x w) → (s.prop1 .IsDesire x w)))

def IVd8 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .Human m w) → ((s.term1 .VirtueOf m) = (s.term1 .PowerOfActingFromOwnNature m))))

def IVa1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Singular x w) → (∃ y : D, ((s.prop1 .Singular y w) ∧ ((s.prop2 .Stronger y x w) ∧
    (s.Possible (fun w1 => (s.prop2 .Destroys y x w1)) w))))))

def Va1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x a b : D, ((s.prop3 .OpposedActionsIn a b x w) → (s.Necessary (fun w1 => (s.prop3
    .ChangeUntilOppositionCeases a b x w1)) w)))

def Va2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, (((s.prop2 .Causes x y w) ∧ (s.prop2 .ExplainsEssence x y w)) → (s.prop2 .DefinesPowerOf
    (s.term1 .PowerOf x) y w)))

def IIIad1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .IsDesire a w) ↔ (s.prop1 .HumanEssenceDeterminedToActionByAffection a w)))

def IIIad2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .IsJoy a w) ↔ (s.prop1 .TransitionToGreaterPerfection a w)))

def IIIad3 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .IsSadness a w) ↔ (s.prop1 .TransitionToLesserPerfection a w)))

def IIIad4 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Wonder a w) ↔ (s.prop1 .FixedImageWithoutAssociations a w)))

def IIIad5 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Contempt a w) ↔ (s.prop1 .ImaginesAbsencesMoreThanPresences a w)))

def IIIad6 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .IsLove a w) ↔ ((s.prop1 .IsJoy a w) ∧ (s.prop1 .WithIdeaOfExternalCause a w))))

def IIIad7 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .IsHate a w) ↔ ((s.prop1 .IsSadness a w) ∧ (s.prop1 .WithIdeaOfExternalCause a
    w))))

def IIIad8 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Inclination a w) ↔ ((s.prop1 .IsJoy a w) ∧ (s.prop1 .WithIdeaOfAccidentalCause a
    w))))

def IIIad9 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Aversion a w) ↔ ((s.prop1 .IsSadness a w) ∧ (s.prop1 .WithIdeaOfAccidentalCause a
    w))))

def IIIad10 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Devotion a w) ↔ ((s.prop1 .IsLove a w) ∧ (s.prop1 .DirectedToAdmiredPerson a
    w))))

def IIIad11 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Derision a w) ↔ ((s.prop1 .IsJoy a w) ∧ (s.prop1
    .FromImaginedContemptibleFeatureOfHatedObject a w))))

def IIIad12 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .IsHope a w) ↔ ((s.prop1 .IsJoy a w) ∧ ((s.prop1 .Inconstant a w) ∧ (s.prop1
    .FromDoubtfulPastOrFuture a w)))))

def IIIad13 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .IsFear a w) ↔ ((s.prop1 .IsSadness a w) ∧ ((s.prop1 .Inconstant a w) ∧ (s.prop1
    .FromDoubtfulPastOrFuture a w)))))

def IIIad14 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Confidence a w) ↔ ((s.prop1 .IsJoy a w) ∧ (s.prop1
    .FromPastOrFutureWithDoubtRemoved a w))))

def IIIad15 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Despair a w) ↔ ((s.prop1 .IsSadness a w) ∧ (s.prop1
    .FromPastOrFutureWithDoubtRemoved a w))))

def IIIad16 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Gaudium a w) ↔ ((s.prop1 .IsJoy a w) ∧ (s.prop1 .WithIdeaOfUnexpectedPast a w))))

def IIIad17 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Remorse a w) ↔ ((s.prop1 .IsSadness a w) ∧ (s.prop1 .WithIdeaOfUnexpectedPast a
    w))))

def IIIad18 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .IsPity a w) ↔ ((s.prop1 .IsSadness a w) ∧ (s.prop1 .WithIdeaOfHarmToSimilarOther
    a w))))

def IIIad19 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .IsFavour a w) ↔ ((s.prop1 .IsLove a w) ∧ (s.prop1
    .DirectedToSomeoneBenefitingAnother a w))))

def IIIad20 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Indignation a w) ↔ ((s.prop1 .IsHate a w) ∧ (s.prop1
    .DirectedToSomeoneHarmingAnother a w))))

def IIIad21 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .OverestimationAffect a w) ↔ (s.prop1 .OvervaluesAnotherFromLove a w)))

def IIIad22 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .UnderestimationAffect a w) ↔ (s.prop1 .UndervaluesAnotherFromHate a w)))

def IIIad23 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Envy a w) ↔ ((s.prop1 .IsHate a w) ∧ (s.prop1
    .SadAtOthersSuccessAndGladAtMisfortune a w))))

def IIIad24 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Compassion a w) ↔ ((s.prop1 .IsLove a w) ∧ (s.prop1
    .GladAtOthersSuccessAndSadAtMisfortune a w))))

def IIIad25 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .SelfContentment a w) ↔ ((s.prop1 .IsJoy a w) ∧ (s.prop1
    .FromContemplatingSelfAndPower a w))))

def IIIad26 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .IsHumility a w) ↔ ((s.prop1 .IsSadness a w) ∧ (s.prop1
    .FromContemplatingOwnWeakness a w))))

def IIIad27 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .IsRepentance a w) ↔ ((s.prop1 .IsSadness a w) ∧ (s.prop1
    .WithIdeaOfOwnActBelievedFree a w))))

def IIIad28 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .IsPride a w) ↔ (s.prop1 .OvervaluesSelfFromSelfLove a w)))

def IIIad29 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .SelfAbasement a w) ↔ (s.prop1 .UndervaluesSelfFromSadness a w)))

def IIIad30 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .IsGlory a w) ↔ ((s.prop1 .IsJoy a w) ∧ (s.prop1 .FromOwnActImaginedPraised a
    w))))

def IIIad31 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Shame a w) ↔ ((s.prop1 .IsSadness a w) ∧ (s.prop1 .FromOwnActImaginedBlamed a
    w))))

def IIIad32 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Longing a w) ↔ ((s.prop1 .IsDesire a w) ∧ (s.prop1
    .SustainedByMemoryAndCheckedByOtherMemories a w))))

def IIIad33 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Emulation a w) ↔ ((s.prop1 .IsDesire a w) ∧ (s.prop1
    .FromImaginingTheSameDesireInOthers a w))))

def IIIad34 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Gratitude a w) ↔ (s.prop1 .DesireOrEndeavourToReturnLovingBenefit a w)))

def IIIad35 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Benevolence a w) ↔ ((s.prop1 .IsDesire a w) ∧ (s.prop1 .ToBenefitPersonPitied a
    w))))

def IIIad36 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Anger a w) ↔ ((s.prop1 .IsDesire a w) ∧ (s.prop1 .FromHateToHarmHatedPerson a
    w))))

def IIIad37 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Revenge a w) ↔ ((s.prop1 .IsDesire a w) ∧ (s.prop1
    .ToHarmInReturnFromReciprocalHate a w))))

def IIIad38 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Cruelty a w) ↔ ((s.prop1 .IsDesire a w) ∧ (s.prop1 .ToHarmOneLovedOrPitied a
    w))))

def IIIad39 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Timidity a w) ↔ ((s.prop1 .IsDesire a w) ∧ (s.prop1
    .ToAvoidGreaterFearedEvilByLesser a w))))

def IIIad40 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Daring a w) ↔ ((s.prop1 .IsDesire a w) ∧ (s.prop1
    .ToActDespiteDangerFearedByPeers a w))))

def IIIad41 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Cowardice a w) ↔ (s.prop1 .DesireCheckedByFearOfDangerPeersFace a w)))

def IIIad42 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Consternation a w) ↔ (s.prop1 .AvoidanceCheckedByWonderAtFearedEvil a w)))

def IIIad43 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Courtesy a w) ↔ ((s.prop1 .IsDesire a w) ∧ (s.prop1
    .ToPleaseAndAvoidDispleasingOthers a w))))

def IIIad44 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Ambition a w) ↔ (s.prop1 .ImmoderateDesireForGlory a w)))

def IIIad45 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Gluttony a w) ↔ (s.prop1 .ImmoderateDesireOrLoveOfFeasting a w)))

def IIIad46 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Drunkenness a w) ↔ (s.prop1 .ImmoderateDesireAndLoveOfDrinking a w)))

def IIIad47 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Avarice a w) ↔ (s.prop1 .ImmoderateDesireAndLoveOfWealth a w)))

def IIIad48 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Lust a w) ↔ (s.prop1 .DesireAndLoveOfBodilyUnion a w)))

def IIIgd1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Passion a w) ↔ ((s.prop1 .ConfusedIdeaAffirmingChangedBodilyForce a w) ∧ (s.prop1
    .DeterminesThoughtInOneDirection a w))))

def IIphys1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Body x w) → ((s.prop1 .Moving x w) ∨ (s.prop1 .AtRest x w))))

def IIphys2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Body x w) → (s.prop1 .AdmitsVariationInSpeed x w)))

def IIphys3 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, ((s.prop2 .ExternalAffectionBy x y w) → (s.prop2 .DependsOnBothNatures x y w)))

def IIphys4 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, (((s.prop1 .Moving x w) ∧ ((s.prop1 .AtRest y w) ∧ (s.prop2 .StrikesWithoutDisplacing x y
    w))) → ((s.prop1 .Rebounds x w) ∧ (s.prop2 .EqualAnglesOfIncidenceAndReflection x y w))))

def IIphys5 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, ((s.prop2 .LargerContactSurfaces x y w) → (s.prop2 .HarderToRearrange x y w)))

def IIind1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .CompositeIndividual x w) ↔ ((s.prop1 .ConstrainedTogether x w) ∨ (s.prop1
    .CommunicateMotionInFixedRatio x w))))

def IIlem1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, ((s.prop2 .DifferentBodies x y w) → ((s.prop2 .DistinguishedByMotionRestOrSpeed x y w) ∧
    (¬ (s.prop2 .DistinguishedBySubstance x y w)))))

def IIlem2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, (((s.prop1 .Body x w) ∧ (s.prop1 .Body y w)) → (s.prop2 .Common x y w)))

def IIlem3 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, (((s.prop1 .Body x w) ∧ ((s.prop1 .Moving x w) ∨ (s.prop1 .AtRest x w))) → (∃ y : D,
    ((s.prop1 .Body y w) ∧ ((y ≠ x) ∧ (s.prop2 .DeterminesMotionOrRest y x w))))))

def IIlem4 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .ReplacedByEquallyManyLikeParts x w) → (s.prop1 .RetainsNatureAndForm x w)))

def IIlem5 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .PartsResizedPreservingMotionRestRatio x w) → (s.prop1 .RetainsNatureAndForm x
    w)))

def IIlem6 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .PartsRedirectedPreservingCommunication x w) → (s.prop1 .RetainsNatureAndForm x
    w)))

def IIlem7 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .WholeMotionVariesWithPartsAndRelationsPreserved x w) → (s.prop1
    .RetainsNatureAndForm x w)))

def Ip1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, (((s.prop1 .Sub x w) ∧ (s.prop2 .ModeOf y x w)) → (s.prop2 .PriorByNature x y w)))

def Ip2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, (((s.prop1 .Sub x w) ∧ ((s.prop1 .Sub y w) ∧ (s.prop2 .DisjointAttrs x y w))) → (¬
    (s.prop2 .Common x y w))))

def Ip3 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, ((¬ (s.prop2 .Common x y w)) → (¬ (s.Possible (fun w1 => (s.prop2 .Causes x y w1)) w))))

def Ip4 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, ((x ≠ y) → ((s.prop2 .DiffByAttr x y w) ∨ (s.prop2 .DiffByMode x y w))))

def Ip5 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (¬ (s.Possible (fun w1 => (∃ x y a : D, ((s.prop1 .Sub x w1) ∧ ((s.prop1 .Sub y w1) ∧ ((x ≠ y) ∧
    ((s.prop2 .Attr x a w1) ∧ (s.prop2 .Attr y a w1))))))) w))

def Ip6 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, (((s.prop1 .Sub x w) ∧ ((s.prop1 .Sub y w) ∧ (x ≠ y))) → (¬ (s.Possible (fun w1 =>
    (s.prop2 .Produces y x w1)) w))))

def Ip7 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Sub x w) → (s.prop1 .EssenceEntailsBeing x w)))

def Ip8 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Sub x w) → (s.Necessary (fun w1 => (s.prop1 .Infinite x w1)) w)))

def Ip9 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, ((s.prop2 .MoreReality x y w) → (s.prop2 .MoreAttributes x y w)))

def Ip10 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x a : D, (((s.prop1 .Sub x w) ∧ (s.prop2 .Attr x a w)) → (s.Necessary (fun w1 => (s.prop1
    .ConceivedThroughSelf a w1)) w)))

def Ip11 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (s.Necessary (fun w1 => (s.prop1 .Exists (s.term0 .God) w1)) w)

def Ip12 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x a : D, (((s.prop1 .Sub x w) ∧ (s.prop2 .Attr x a w)) → (¬ (s.TrulyConceivable (fun w1 => (s.prop2
    .EntailsDivisibility a x w1)) w))))

def Ip13 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, (((s.prop1 .Sub x w) ∧ (s.prop1 .AbsolutelyInfinite x w)) → (s.prop1 .Indivisible x w)))

def Ip14 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, (((s.prop1 .Sub x w) ∧ ((s.prop1 .Exists x w) ∨ (s.prop1 .Conceivable x w))) → (x = (s.term0
    .God))))

def Ip15 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, (((s.prop1 .Exists x w) → (s.prop2 .In x (s.term0 .God) w)) ∧ (¬ (s.Possible (fun w1 =>
    ((s.prop2 .BeingWithout x (s.term0 .God) w1) ∨ (s.prop2 .ConceivedWithout x (s.term0 .God) w1)))
    w))))

def Ip16 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .WithinInfiniteIntellect x w) → (s.Necessary (fun w1 => (s.prop2
    .FollowsFromNature x (s.term0 .God) w1)) w)))

def Ip17 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((s.prop1 .ActsFromOwnLawsAlone (s.term0 .God) w) ∧ (¬ (∃ x : D, (s.prop2 .Compels x (s.term0 .God)
    w))))

def Ip18 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Exists x w) → ((s.prop2 .ImmanentCause (s.term0 .God) x w) ∧ (¬ (s.prop2
    .TransientCause (s.term0 .God) x w)))))

def Ip19 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .Eternal (s.term0 .God) w) ∧ ((s.prop2 .Attr (s.term0 .God) a w) → (s.prop1
    .Eternal a w))))

def Ip20 {D W : Type} (s : Language D W) (_w : W) : Prop :=
  ((s.term1 .ExistenceOf (s.term0 .God)) = (s.term1 .EssenceOf (s.term0 .God)))

def Ip21 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a x : D, (((s.prop2 .Attr (s.term0 .God) a w) ∧ (s.prop2 .FollowsAbsolutely x a w)) → ((s.prop2
    .EternalThrough x a w) ∧ (s.prop2 .InfiniteThrough x a w))))

def Ip22 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a m x : D, (((s.prop2 .Attr (s.term0 .God) a w) ∧ ((s.prop2 .ModifiedBy a m w) ∧ ((s.prop2
    .NecessaryInfiniteVia m a w) ∧ (s.prop3 .FollowsViaModification x a m w)))) → (s.prop2
    .NecessaryInfiniteVia x a w)))

def Ip23 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, (((s.prop1 .Mode x w) ∧ (s.prop1 .NecessaryInfinite x w)) → (s.Necessary (fun w1 => (∃ a :
    D, ((s.prop2 .Attr (s.term0 .God) a w1) ∧ ((s.prop2 .FollowsAbsolutely x a w1) ∨ (∃ m : D, ((s.prop2
    .NecessaryInfiniteVia m a w1) ∧ (s.prop3 .FollowsViaModification x a m w1))))))) w)))

def Ip24 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop2 .Produces (s.term0 .God) x w) → (¬ (s.prop1 .EssenceEntailsBeing x w))))

def Ip25 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Thing x w) → ((s.prop2 .Efficient (s.term0 .God) (s.term1 .ExistenceOf x) w) ∧
    (s.prop2 .Efficient (s.term0 .God) (s.term1 .EssenceOf x) w))))

def Ip26 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x a : D, (((s.prop2 .DeterminedTo x a w) → (s.Necessary (fun w1 => (s.prop3 .Determines (s.term0
    .God) x a w1)) w)) ∧ ((¬ (s.prop3 .Determines (s.term0 .God) x a w)) → (¬ (s.Possible (fun w1 =>
    (s.prop3 .Determines x x a w1)) w)))))

def Ip27 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x a : D, ((s.prop3 .Determines (s.term0 .God) x a w) → (¬ (s.Possible (fun w1 => (s.prop2
    .SelfUndoesDetermination x a w1)) w))))

def Ip28 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, (((s.prop1 .FiniteDeterminate x w) ∧ ((s.prop1 .Exists x w) ∨ (s.prop1 .DeterminedToAct x
    w))) → (∃ y : D, ((y ≠ x) ∧ ((s.prop1 .FiniteDeterminate y w) ∧ ((s.prop1 .Exists y w) ∧ (s.prop2
    .DeterminesBeingAndAction y x w)))))))

def Ip29 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Thing x w) → ((¬ (s.prop1 .Contingent x w)) ∧ (s.prop1
    .DeterminedByDivineNecessity x w))))

def Ip30 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ i x : D, ((s.prop1 .ActualIntellect i w) → ((s.prop1 .ComprehendsDivineAttributesAndModes i w) ∧
    ((s.prop2 .Understands i x w) → ((s.prop2 .Attr (s.term0 .God) x w) ∨ (s.prop2 .ModeOf x (s.term0
    .God) w))))))

def Ip31 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, (((s.prop1 .ActualIntellect x w) ∨ ((s.prop1 .Will x w) ∨ ((s.prop1 .IsDesire x w) ∨
    (s.prop1 .Love x w)))) → ((s.prop1 .NaturaNaturata x w) ∧ (¬ (s.prop1 .NaturaNaturans x w)))))

def Ip32 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Will x w) → ((¬ (s.prop1 .FreeCause x w)) ∧ (s.prop1 .NecessaryCause x w))))

def Ip33 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (¬ (s.Possible (fun w1 => ((s.prop0 .OtherProductionByGod w1) ∨ (s.prop0 .OtherOrderOfProduction w1)))
    w))

def Ip34 {D W : Type} (s : Language D W) (_w : W) : Prop :=
  ((s.term1 .PowerOf (s.term0 .God)) = (s.term1 .EssenceOf (s.term0 .God)))

def Ip35 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .ConceivedInDivinePower x w) → (s.Necessary (fun w1 => (s.prop1 .Exists x w1))
    w)))

def Ip36 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Exists x w) → (∃ y : D, (s.prop2 .EffectOfNature y x w))))

def IIp1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (s.prop2 .Attr (s.term0 .God) (s.term0 .Thought) w)

def IIp2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (s.prop2 .Attr (s.term0 .God) (s.term0 .Extension) w)

def IIp3 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (s.Necessary (fun w1 => (∃ i : D, ((s.prop1 .IdeaInGod i w1) ∧ ((s.prop2 .Represents i (s.term1
    .EssenceOf (s.term0 .God)) w1) ∧ (∀ x : D, ((s.prop1 .NecessaryConsequenceOfGod x w1) → (s.prop2
    .Represents i x w1))))))) w)

def IIp4 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ i j : D, (((s.prop1 .InfiniteIdeaOfGod i w) ∧ (s.prop1 .InfiniteIdeaOfGod j w)) → (i = j)))

def IIp5 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ i a : D, ((s.prop1 .Idea i w) → ((s.prop3 .FormalCauseUnder i (s.term0 .God) (s.term0 .Thought) w)
    ∧ (((s.prop3 .FormalCauseUnder i (s.term0 .God) a w) → (a = (s.term0 .Thought))) ∧ (¬ (s.prop2
    .Efficient (s.term1 .ObjectOf i) (s.term1 .FormalBeing i) w))))))

def IIp6 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x a b : D, ((s.prop2 .ModeUnder x a w) → ((s.prop3 .FormalCauseUnder x (s.term0 .God) a w) ∧
    ((s.prop3 .FormalCauseUnder x (s.term0 .God) b w) → (b = a)))))

def IIp7 {D W : Type} (s : Language D W) (_w : W) : Prop :=
  ((s.term1 .OrderAndConnection (s.term0 .Ideas)) = (s.term1 .OrderAndConnection (s.term0 .Things)))

def IIp8 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, (((s.prop1 .Singular x w) ∧ (¬ (s.prop1 .Exists x w))) → (s.prop4 .ContainmentCorresponds
    (s.term1 .IdeaOf x) (s.term0 .InfiniteIdea) (s.term1 .FormalEssence x) (s.term0 .DivineAttributes)
    w)))

def IIp9 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, (((s.prop1 .Singular x w) ∧ (s.prop1 .Exists x w)) → ((s.prop1 .RegressOfIdeaCauses (s.term1
    .IdeaOf x) w) ∧ (∃ y : D, ((s.prop1 .Singular y w) ∧ ((s.prop1 .Exists y w) ∧ ((s.prop2
    .OtherDeterminingIdea (s.term1 .IdeaOf y) (s.term1 .IdeaOf x) w) ∧ (s.prop3 .CauseAsModified
    (s.term0 .God) (s.term1 .IdeaOf x) (s.term1 .IdeaOf y) w))))))))

def IIp10 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Human x w) → (¬ (s.prop1 .SubstantialBeingEssentialTo x w))))

def IIp11 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .HumanMind m w) → (∃ x : D, ((s.prop1 .Singular x w) ∧ ((s.prop1 .Exists x w) ∧
    ((s.term1 .FirstConstituent m) = (s.term1 .IdeaOf x)))))))

def IIp12 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m e : D, (((s.prop1 .HumanMind m w) ∧ (s.prop2 .HappensIn e (s.term1 .ObjectOf m) w)) →
    (s.Necessary (fun w1 => (s.prop2 .Perceives m e w1)) w)))

def IIp13 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .HumanMind m w) → (((s.term1 .ObjectOf m) = (s.term1 .BodyOf m)) ∧ ((s.prop1
    .Exists (s.term1 .BodyOf m) w) ∧ (s.prop2 .ModeUnder (s.term1 .BodyOf m) (s.term0 .Extension) w)))))

def IIp14 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m n : D, ((s.prop1 .HumanMind m w) → ((s.prop1 .ManyPerceptionsPossible m w) ∧ (((s.prop1
    .HumanMind n w) ∧ (s.prop2 .MoreDispositions (s.term1 .BodyOf m) (s.term1 .BodyOf n) w)) → (s.prop2
    .GreaterPerceptiveCapacity m n w)))))

def IIp15 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .HumanMind m w) → ((¬ (s.prop1 .Simple m w)) ∧ (s.prop1 .ComposedOfManyIdeas m
    w))))

def IIp16 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ e b x : D, ((s.prop3 .ExternalAffection e b x w) → ((s.prop2 .Involves (s.term1 .IdeaOf e) (s.term1
    .NatureOf b) w) ∧ (s.prop2 .Involves (s.term1 .IdeaOf e) (s.term1 .NatureOf x) w))))

def IIp17 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m e x : D, (((s.prop1 .HumanMind m w) ∧ (s.prop3 .ExternalAffection e (s.term1 .BodyOf m) x w)) →
    (s.prop3 .PresentedUntilExclusion m x e w)))

def IIp18 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x y : D, (((s.prop3 .OnceAffectedTogether (s.term1 .BodyOf m) x y w) ∧ (s.prop2 .LaterImagines m
    x w)) → (s.prop2 .ImmediatelyRecalls m y w)))

def IIp19 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, (((s.prop1 .HumanMind m w) ∧ ((s.prop2 .Knows m (s.term1 .BodyOf m) w) ∨ (s.prop2
    .KnowsExistence m (s.term1 .BodyOf m) w))) → (s.prop2 .ViaAffectionIdeas m (s.term1 .BodyOf m) w)))

def IIp20 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .HumanMind m w) → ((s.prop1 .IdeaInGod (s.term1 .IdeaOf m) w) ∧ (s.prop2
    .SameDerivationInGod (s.term1 .IdeaOf m) (s.term1 .IdeaOf (s.term1 .BodyOf m)) w))))

def IIp21 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .HumanMind m w) → (s.prop4 .SameUnion (s.term1 .IdeaOf m) m m (s.term1 .BodyOf m)
    w)))

def IIp22 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m e : D, (((s.prop1 .HumanMind m w) ∧ (s.prop2 .BodilyAffectionOf e m w)) → ((s.prop2 .Perceives m
    e w) ∧ (s.prop2 .Perceives m (s.term1 .IdeaOf e) w))))

def IIp23 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, (((s.prop1 .HumanMind m w) ∧ (s.prop2 .Knows m m w)) → (s.prop1
    .PerceivesIdeasOfBodilyAffections m w)))

def IIp24 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, (((s.prop1 .HumanMind m w) ∧ (s.prop2 .Component x (s.term1 .BodyOf m) w)) → (¬ (s.prop2
    .AdequateKnowledge m x w))))

def IIp25 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ e b x : D, ((s.prop3 .ExternalAffection e b x w) → (¬ (s.prop2 .InvolvesAdequateKnowledge (s.term1
    .IdeaOf e) x w))))

def IIp26 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, (((s.prop1 .HumanMind m w) ∧ (s.prop2 .PerceivesExternalAsExisting m x w)) → (s.prop2
    .ViaAffectionIdeas m x w)))

def IIp27 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ b e : D, (((s.prop1 .HumanBody b w) ∧ (s.prop2 .AffectionOf e b w)) → (¬ (s.prop2
    .InvolvesAdequateKnowledge (s.term1 .IdeaOf e) b w))))

def IIp28 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m e : D, (((s.prop1 .HumanMind m w) ∧ (s.prop2 .BodilyAffectionOf e m w)) → (s.prop2
    .ConfusedInIsolation (s.term1 .IdeaOf e) m w)))

def IIp29 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m e : D, (((s.prop1 .HumanMind m w) ∧ (s.prop2 .BodilyAffectionOf e m w)) → (¬ (s.prop2
    .InvolvesAdequateKnowledge (s.term1 .IdeaOf (s.term1 .IdeaOf e)) m w))))

def IIp30 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .HumanMind m w) → (s.prop2 .OnlyInadequateKnowledge m (s.term1 .DurationOf
    (s.term1 .BodyOf m)) w)))

def IIp31 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, (((s.prop1 .HumanMind m w) ∧ (s.prop2 .ExternalSingular x m w)) → (s.prop2
    .OnlyInadequateKnowledge m (s.term1 .DurationOf x) w)))

def IIp32 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ i : D, ((s.prop1 .Idea i w) → (s.prop2 .TrueIn i (s.term0 .God) w)))

def IIp33 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ i : D, ((s.prop1 .Idea i w) → (¬ (∃ x : D, ((s.prop2 .PositiveIn x i w) ∧ (s.prop2 .GroundOfFalsity
    x i w))))))

def IIp34 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m i : D, (((s.prop1 .HumanMind m w) ∧ (s.prop2 .AdequateIn i m w)) → (s.prop1 .TrueIdea i w)))

def IIp35 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ i : D, ((s.prop1 .Idea i w) → ((s.prop1 .FalseIdea i w) ↔ (s.prop1 .InadequateWithPrivation i w))))

def IIp36 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ i j : D, (((s.prop1 .InadequateIdea i w) ∧ (s.prop1 .AdequateIdea j w)) → (s.prop2 .SameNecessity i
    j w)))

def IIp37 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, (((s.prop1 .CommonToAll x w) ∧ ((s.prop1 .EquallyInPartAndWhole x w) ∧ (s.prop1 .Singular
    y w))) → (¬ (s.prop2 .ConstitutesEssence x y w))))

def IIp38 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, (((s.prop1 .CommonToAll x w) ∧ (s.prop1 .EquallyInPartAndWhole x w)) → (s.prop1
    .OnlyConceivableAdequately x w)))

def IIp39 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x m : D, (((s.prop2 .SharedPeculiarityOfHabitualBodies x m w) ∧ (s.prop2
    .EquallyThroughoutThoseBodies x m w)) → (s.prop2 .AdequateIn (s.term1 .IdeaOf x) m w)))

def IIp40 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ i m : D, ((s.prop2 .FollowsFromAdequateIdeas i m w) → (s.prop2 .AdequateIn i m w)))

def IIp41 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ k : D, (((s.prop1 .GroundsError k w) → (s.prop1 .FirstKind k w)) ∧ (((s.prop1 .SecondKind k w) ∨
    (s.prop1 .ThirdKind k w)) → (s.Necessary (fun w1 => (s.prop1 .TrueCognition k w1)) w))))

def IIp42 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ k : D, ((s.prop1 .KindOfKnowledge k w) → ((s.prop1 .TeachesTruthDistinction k w) ↔ ((s.prop1
    .SecondKind k w) ∨ (s.prop1 .ThirdKind k w)))))

def IIp43 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m i t : D, ((s.prop3 .HasTrueIdeaAt m i t w) → ((s.prop3 .KnowsItTrueAt m i t w) ∧ (¬ (s.Possible
    (fun w1 => (s.prop3 .DoubtsTruthAt m i t w1)) w)))))

def IIp44 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, ((s.prop2 .ConsidersByReason m x w) → ((s.prop2 .SeesAsNecessary m x w) ∧ (¬ (s.prop2
    .SeesAsContingent m x w)))))

def IIp45 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, (((s.prop1 .Singular x w) ∧ (s.prop1 .Exists x w)) → (s.Necessary (fun w1 => (s.prop2
    .Involves (s.term1 .IdeaOf x) (s.term0 .EternalInfiniteEssenceOfGod) w1)) w)))

def IIp46 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ i : D, ((s.prop1 .Idea i w) → (s.prop1 .AdequateAndPerfect (s.term1 .DivineKnowledgeIn i) w)))

def IIp47 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .HumanMind m w) → (s.prop2 .AdequateKnowledge m (s.term0
    .EternalInfiniteEssenceOfGod) w)))

def IIp48 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m v : D, ((s.prop1 .Mind m w) → ((¬ (s.prop1 .AbsoluteWillIn m w)) ∧ ((s.prop2 .VolitionIn v m w) →
    (∃ c : D, ((s.prop2 .DeterminesVolition c v w) ∧ (s.prop1 .RegressOfCauses c w)))))))

def IIp49 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ v m : D, ((s.prop2 .VolitionIn v m w) → (∃ i : D, ((s.prop2 .IdeaIn i m w) ∧ (s.prop2
    .InvolvesAsIdea i v w)))))

def IIIp1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m i : D, ((s.prop1 .HumanMind m w) → (((s.prop2 .AdequateIn i m w) → (s.Necessary (fun w1 =>
    (s.prop2 .ActiveInRespect m i w1)) w)) ∧ ((s.prop2 .InadequateIn i m w) → (s.Necessary (fun w1 =>
    (s.prop2 .PassiveInRespect m i w1)) w)))))

def IIIp2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ b m : D, ((s.prop2 .BodyMindPair b m w) → ((¬ (s.Possible (fun w1 => (s.prop2 .DeterminesThought b
    m w1)) w)) ∧ (¬ (s.Possible (fun w1 => (s.prop2 .DeterminesBody m b w1)) w)))))

def IIIp3 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, (((s.prop1 .MentalAction x w) → (s.prop1 .FromAdequateIdeasAlone x w)) ∧ ((s.prop1 .Passion
    x w) → (s.prop1 .FromInadequateIdeasAlone x w))))

def IIIp4 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ c x : D, ((s.prop2 .Destroys c x w) → (s.prop2 .ExternalTo c x w)))

def IIIp5 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, ((s.Possible (fun w1 => (s.prop2 .Destroys x y w1)) w) → ((s.prop2 .ContraryInThatRespect
    x y w) ∧ (¬ (s.prop2 .CoexistInSameSubjectAsSuch x y w)))))

def IIIp6 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Thing x w) → (s.prop1 .StrivesAsFarAsItCanToPersist x w)))

def IIIp7 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Thing x w) → ((s.term1 .Conatus x) = (s.term1 .ActualEssence x))))

def IIIp8 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Thing x w) → ((s.prop1 .IndefiniteDurationInvolved (s.term1 .Conatus x) w) ∧ (¬
    (s.prop1 .FiniteDurationInvolved (s.term1 .Conatus x) w)))))

def IIIp9 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m i : D, (((s.prop1 .Mind m w) ∧ ((s.prop2 .ClearIn i m w) ∨ (s.prop2 .ConfusedIn i m w))) →
    ((s.prop1 .StrivesIndefinitely m w) ∧ (s.prop2 .AwareOf m (s.term1 .Conatus m) w))))

def IIIp10 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m i : D, (((s.prop1 .HumanMind m w) ∧ (s.prop2 .ExcludesBeingOf i (s.term1 .BodyOf m) w)) → ((¬
    (s.Possible (fun w1 => (s.prop2 .IdeaIn i m w1)) w)) ∧ (s.prop2 .ContraryTo i m w))))

def IIIp11 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x d : D, (((s.prop1 .HumanMind m w) ∧ (s.prop3 .AltersBodilyPower x (s.term1 .BodyOf m) d w)) →
    (s.prop3 .AltersThinkingPower (s.term1 .IdeaOf x) m d w)))

def IIIp12 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x m : D, ((s.prop2 .SupportsPower x (s.term1 .BodyOf m) w) → (s.prop2 .StrivesToImagine m x w)))

def IIIp13 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, (((s.prop2 .Imagines m x w) ∧ (s.prop2 .HindersPower x (s.term1 .BodyOf m) w)) → (s.prop2
    .StrivesToRecallExcluders m x w)))

def IIIp14 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m a b : D, (((s.prop3 .OnceCoaffected m a b w) ∧ (s.prop2 .LaterAffected m a w)) → (s.prop2
    .AlsoAffected m b w)))

def IIIp15 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Thing x w) → (s.Possible (fun w1 => ((s.prop2 .AccidentalCause x (s.term0 .Joy)
    w1) ∨ ((s.prop2 .AccidentalCause x (s.term0 .Sadness) w1) ∨ (s.prop2 .AccidentalCause x (s.term0
    .Desire) w1)))) w)))

def IIIp16 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x y : D, ((s.prop3 .ImaginedSimilarity m x y w) → (((s.prop2 .HabitualJoyFrom m y w) → (s.prop2
    .Loves m x w)) ∧ ((s.prop2 .HabitualSadnessFrom m y w) → (s.prop2 .Hates m x w)))))

def IIIp17 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x y : D, (((s.prop2 .HabitualSadnessFrom m x w) ∧ ((s.prop3 .EquallyJoyfulAnalogue m y x w) ∧
    (s.prop3 .ImaginedSimilarity m x y w))) → ((s.prop2 .Hates m x w) ∧ (s.prop2 .Loves m x w))))

def IIIp18 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ i x : D, ((s.prop2 .PastOrFutureImage i x w) → (s.prop2 .SameJoyOrSadnessAsPresentImage i x w)))

def IIIp19 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, ((s.prop2 .Loves m x w) → (((s.prop2 .ImaginesDestroyed m x w) → (s.prop1 .Saddened m w))
    ∧ ((s.prop2 .ImaginesPreserved m x w) → (s.prop1 .Rejoices m w)))))

def IIIp20 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, (((s.prop2 .Hates m x w) ∧ (s.prop2 .ImaginesDestroyed m x w)) → (s.prop1 .Rejoices m w)))

def IIIp21 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x a : D, (((s.prop2 .Loves m x w) ∧ (s.prop3 .ImaginesJoyOrSadness m x a w)) → (s.prop3
    .SharesAffectWithMatchingIntensityOrder m x a w)))

def IIIp22 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x y : D, ((s.prop2 .Loves m x w) → (((s.prop3 .ImaginesGladdening m y x w) → (s.prop2 .Loves m y
    w)) ∧ ((s.prop3 .ImaginesSaddening m y x w) → (s.prop2 .Hates m y w)))))

def IIIp23 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x a : D, (((s.prop2 .Hates m x w) ∧ (s.prop3 .ImaginesJoyOrSadness m x a w)) → (s.prop3
    .OppositeAffectWithMatchingIntensityOrder m x a w)))

def IIIp24 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x y : D, ((s.prop2 .Hates m x w) → (((s.prop3 .ImaginesGladdening m y x w) → (s.prop2 .Hates m y
    w)) ∧ ((s.prop3 .ImaginesSaddening m y x w) → (s.prop2 .Loves m y w)))))

def IIIp25 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x m y : D, (((x = m) ∨ (s.prop2 .Loves m x w)) → (((s.prop3 .ImaginesGladdening m y x w) → (s.prop3
    .StrivesToAffirmOf m y x w)) ∧ ((s.prop3 .ImaginesSaddening m y x w) → (s.prop3 .StrivesToDenyOf m y
    x w)))))

def IIIp26 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x y : D, ((s.prop2 .Hates m x w) → (((s.prop3 .ImaginesSaddening m y x w) → (s.prop3
    .StrivesToAffirmOf m y x w)) ∧ ((s.prop3 .ImaginesGladdening m y x w) → (s.prop3 .StrivesToDenyOf m
    y x w)))))

def IIIp27 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x a : D, (((s.prop2 .LikeSelf m x w) ∧ ((s.prop2 .PreviouslyNeutral m x w) ∧ (s.prop3
    .ImaginesAffected m x a w))) → (s.prop2 .SimilarlyAffected m a w)))

def IIIp28 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, (((s.prop2 .SeenAsPromotingJoy m x w) → (s.prop2 .StrivesToRealize m x w)) ∧ ((s.prop2
    .SeenAsOpposingJoy m x w) → (s.prop2 .StrivesToRemoveOrDestroy m x w))))

def IIIp29 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, (((s.prop2 .ImaginesPublicJoyAt m x w) → (s.prop2 .StrivesToDo m x w)) ∧ ((s.prop2
    .ImaginesPublicAversionTo m x w) → (s.prop2 .AverseToDoing m x w))))

def IIIp30 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, ((s.prop2 .Did m x w) → (((s.prop2 .ImaginesPublicJoyAt m x w) → (s.prop1
    .RejoicesWithIdeaOfSelfAsCause m w)) ∧ ((s.prop2 .ImaginesPublicSadnessAt m x w) → (s.prop1
    .SaddenedWithIdeaOfSelfAsCause m w)))))

def IIIp31 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m n x : D, (((s.prop3 .ImaginesConcordantAttitude m n x w) → (s.prop2 .Reinforced m x w)) ∧
    ((s.prop3 .ImaginesOpposedLoveAndAversion m n x w) → (s.prop2 .Vacillates m x w))))

def IIIp32 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x m n : D, (((s.prop1 .ExclusiveGood x w) ∧ (s.prop3 .ImaginesEnjoying m n x w)) → (s.prop3
    .StrivesToPreventPossession m n x w)))

def IIIp33 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, (((s.prop2 .LikeSelf m x w) ∧ (s.prop2 .Loves m x w)) → (s.prop2 .StrivesForReciprocalLove
    m x w)))

def IIIp34 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x t u : D, (((s.prop2 .Loves m x w) ∧ (s.prop4 .ImaginesStrongerReturn m x t u w)) → (s.prop3
    .GreaterGlory m t u w)))

def IIIp35 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x y : D, (((s.prop2 .Loves m x w) ∧ ((s.prop3 .ImaginesRivalBondAtLeastAsClose m x y w) ∧
    (s.prop2 .FormerlyExclusive m x w))) → ((s.prop2 .Hates m x w) ∧ (s.prop2 .Envies m y w))))

def IIIp36 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x t : D, ((s.prop3 .RecallsFormerDelight m x t w) → (s.prop3 .DesiresWithSameCircumstances m x t
    w)))

def IIIp37 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a b x y : D, (((s.prop2 .GreaterJoySadnessLoveOrHate a b w) ∧ (s.prop4 .DesiresArisingRespectively
    x y a b w)) → (s.prop2 .Stronger x y w)))

def IIIp38 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, (((s.prop2 .CompleteReversalToHate m x w) ∧ (s.prop2 .EqualOtherCauses m x w)) → ((s.prop2
    .MoreHatredThanWithoutLove m x w) ∧ (s.prop2 .HatredIncreasesWithPriorLove m x w))))

def IIIp39 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, ((((s.prop2 .Hates m x w) ∧ (¬ (s.prop2 .FearsWorseFromHarm m x w))) → (s.prop2
    .StrivesToHarm m x w)) ∧ (((s.prop2 .Loves m x w) ∧ (¬ (s.prop2 .FearsWorseFromBenefit m x w))) →
    (s.prop2 .StrivesToBenefit m x w))))

def IIIp40 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, (((s.prop2 .ImaginesHatedBy m x w) ∧ (¬ (s.prop2 .ThinksGaveCause m x w))) → (s.prop2
    .Hates m x w)))

def IIIp41 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, (((s.prop2 .ImaginesLovedBy m x w) ∧ (¬ (s.prop2 .ThinksGaveCause m x w))) → (s.prop2
    .Loves m x w)))

def IIIp42 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, (((s.prop2 .BenefitsFromLoveOrHopeOfGlory m x w) ∧ (s.prop2 .SeesIngratitude m x w)) →
    (s.prop1 .Saddened m w)))

def IIIp43 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, (((s.prop2 .ReciprocalHate m x w) → (s.prop2 .HatredGrows m x w)) ∧ ((s.prop2 .Hates m x
    w) → (s.Possible (fun w1 => (s.prop2 .LoveRemovesHate m x w1)) w))))

def IIIp44 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, ((s.prop2 .HateCompletelyOvercomeByLove m x w) → ((s.prop2 .Loves m x w) ∧ (s.prop2
    .MoreLoveThanWithoutHate m x w))))

def IIIp45 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x y : D, (((s.prop2 .LikeSelf m x w) ∧ ((s.prop2 .LikeSelf m y w) ∧ ((s.prop2 .Loves m y w) ∧
    (s.prop3 .ImaginesHating m x y w)))) → (s.prop2 .Hates m x w)))

def IIIp46 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x g a y : D, (((s.prop4 .AffectedUnderForeignGroupDescription m x g a w) ∧ (s.prop2 .Member y g
    w)) → (((a = (s.term0 .Joy)) → (s.prop2 .Loves m y w)) ∧ ((a = (s.term0 .Sadness)) → (s.prop2 .Hates
    m y w)))))

def IIIp47 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, ((s.prop2 .JoyAtImaginedHarmToHated m x w) → (s.prop1 .Saddened m w)))

def IIIp48 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a m x : D, ((s.prop3 .LoveOrHateOf a m x w) → (((s.prop2 .CauseReassigned a x w) → (s.prop1
    .Dissolved a w)) ∧ ((s.prop2 .CauseShared a x w) → (s.prop1 .Diminished a w)))))

def IIIp49 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a b : D, (((s.prop2 .EqualCausalGround a b w) ∧ ((s.prop2 .MatchedLoveOrHate a b w) ∧ ((s.prop1
    .ObjectImaginedFree a w) ∧ (s.prop1 .ObjectImaginedNecessary b w)))) → (s.prop2 .Stronger a b w)))

def IIIp50 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Thing x w) → (s.Possible (fun w1 => ((s.prop2 .AccidentalCause x (s.term0 .Hope)
    w1) ∨ (s.prop2 .AccidentalCause x (s.term0 .Fear) w1))) w)))

def IIIp51 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((s.Possible (fun w1 => (∃ m n x : D, ((m ≠ n) ∧ (s.prop3 .DifferentlyAffectedBy m n x w1)))) w) ∧
    (s.Possible (fun w1 => (∃ m x t u : D, ((t ≠ u) ∧ (s.prop4 .AffectedDifferentlyOverTime m x t u
    w1)))) w))

def IIIp52 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x y : D, ((((s.prop2 .PreviouslySeenWithOthers m x w) ∨ (s.prop2 .OnlyCommonTraitsImagined m x
    w)) ∧ (s.prop2 .SingularityImagined m y w)) → (s.prop3 .ContemplatesLonger m y x w)))

def IIIp53 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .ContemplatesSelfAndPower m w) → ((s.prop1 .Rejoices m w) ∧ (s.prop1
    .JoyGrowsWithDistinctness m w))))

def IIIp54 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, ((s.prop2 .StrivesToImagine m x w) → (s.prop2 .AffirmsActingPowerOfMind x m w)))

def IIIp55 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .ImaginesImpotence m w) → (s.prop1 .Saddened m w)))

def IIIp56 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .BasicOrDerivativeAffect a w) → (s.prop1 .AsManySpeciesAsAffectingObjects a w)))

def IIIp57 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y a b : D, (((s.prop2 .Individuals x y w) ∧ (s.prop4 .CorrespondingAffects a b x y w)) → (s.prop4
    .DifferenceTracksEssences a b x y w)))

def IIIp58 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((∃ a : D, (s.prop1 .ActiveJoy a w)) ∧ (∃ b : D, (s.prop1 .ActiveDesire b w)))

def IIIp59 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .ActiveAffect a w) → ((s.prop2 .RelatedTo a (s.term0 .Joy) w) ∨ (s.prop2
    .RelatedTo a (s.term0 .Desire) w))))

def IVp1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ i x : D, (((s.prop1 .FalseIdea i w) ∧ (s.prop2 .PositiveIn x i w)) → (¬ (s.prop1
    .RemovedByTruthAsSuch x w))))

def IVp2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Human x w) → (s.prop1 .PassiveInsofarDependentPartOfNature x w)))

def IVp3 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Human x w) → ((s.prop1 .LimitedPersistencePower x w) ∧ (s.prop1
    .SurpassedWithoutBoundByExternalPowers x w))))

def IVp4 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.prop1 .Human x w) → ((s.prop1 .PartOfNature x w) ∧ (¬ (s.Possible (fun w1 => (s.prop1
    .OnlySelfExplainedChanges x w1)) w)))))

def IVp5 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a m : D, ((s.prop2 .PassionOf a m w) → ((s.prop2 .MeasuredByRelativeExternalPower a m w) ∧ (¬
    (s.prop2 .MeasuredByOwnStrivingAlone a m w)))))

def IVp6 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .Human m w) → (s.Possible (fun w1 => (∃ a : D, ((s.prop2 .PassionOf a m w1) ∧
    ((s.prop2 .OverpowersOtherActivity a m w1) ∧ (s.prop2 .PersistsStubbornly a m w1))))) w)))

def IVp7 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a b : D, (((s.prop1 .Affect a w) ∧ (s.prop2 .RestrainedOrRemovedBy a b w)) → ((s.prop1 .Affect b w)
    ∧ ((s.prop2 .ContraryTo b a w) ∧ (s.prop2 .Stronger b a w)))))

def IVp8 {D W : Type} (s : Language D W) (_w : W) : Prop :=
  (∀ m : D, (((s.term1 .KnowledgeOfGood m) = (s.term1 .ConsciousJoy m)) ∧ ((s.term1 .KnowledgeOfEvil m)
    = (s.term1 .ConsciousSadness m))))

def IVp9 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a b : D, (((s.prop2 .SameAffectContrasted a b w) ∧ ((s.prop1 .CauseImaginedPresent a w) ∧ (s.prop1
    .CauseImaginedAbsent b w))) → (s.prop2 .Stronger a b w)))

def IVp10 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a b : D, (((s.prop2 .SameObjectAndTemporalDirection a b w) ∧ (s.prop2 .ImaginedTemporallyNearer a b
    w)) → (s.prop2 .Stronger a b w)))

def IVp11 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a b : D, (((s.prop2 .OtherThingsEqual a b w) ∧ ((s.prop1 .ObjectImaginedNecessary a w) ∧ (s.prop1
    .ObjectImaginedNonNecessary b w))) → (s.prop2 .Stronger a b w)))

def IVp12 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a b : D, (((s.prop2 .OtherThingsEqual a b w) ∧ ((s.prop2 .BothKnownAbsent a b w) ∧ ((s.prop1
    .ObjectImaginedPossible a w) ∧ (s.prop1 .ObjectImaginedContingent b w)))) → (s.prop2 .Stronger a b
    w)))

def IVp13 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a b : D, (((s.prop2 .OtherThingsEqual a b w) ∧ ((s.prop1 .ObjectImaginedPast a w) ∧ (s.prop1
    .AbsentContingentObject b w))) → (s.prop2 .Stronger a b w)))

def IVp14 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ k a : D, (((s.prop1 .TrueMoralKnowledge k w) ∧ (s.prop1 .Affect a w)) → ((¬ (s.prop2
    .RestrainsAsTruth k a w)) ∧ ((s.prop2 .Restrains k a w) → (s.prop1 .OperatesAsAffect k w)))))

def IVp15 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ d : D, ((s.prop1 .DesireFromTrueMoralKnowledge d w) → (s.Possible (fun w1 => (s.prop1
    .CheckedByManyPassionateDesires d w1)) w)))

def IVp16 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ d : D, ((s.prop1 .FutureMoralDesire d w) → (s.prop1 .MoreEasilyCheckedByPresentPleasures d w)))

def IVp17 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ d : D, ((s.prop1 .ContingentMoralDesire d w) → (s.prop1 .StillMoreEasilyCheckedByPresentDesires d
    w)))

def IVp18 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a b : D, (((s.prop2 .OtherThingsEqual a b w) ∧ ((s.prop1 .DesireFromJoy a w) ∧ (s.prop1
    .DesireFromSadness b w))) → (s.prop2 .Stronger a b w)))

def IVp19 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, (((s.prop2 .JudgesGood m x w) → (s.Necessary (fun w1 => (s.prop2 .SeeksByNature m x w1))
    w)) ∧ ((s.prop2 .JudgesBad m x w) → (s.Necessary (fun w1 => (s.prop2 .AvoidsByNature m x w1)) w))))

def IVp20 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m n : D, (((s.prop2 .GreaterPowerAndStrivingToPersist m n w) → (s.prop2 .MoreVirtuous m n w)) ∧
    ((s.prop1 .NeglectsPreservation m w) → (s.prop1 .ImpotentInThatRespect m w))))

def IVp21 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .DesiresBlessedActivityAndLife m w) → (s.prop1 .DesiresActualExistenceAndActivity
    m w)))

def IVp22 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ v : D, ((s.prop1 .Virtue v w) → (¬ (s.prop2 .ConceivablyPriorTo v (s.term0 .SelfPreservingStriving)
    w))))

def IVp23 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, ((s.prop2 .ActsAbsolutelyFromVirtue m x w) → ((s.prop2 .DeterminedByUnderstanding m x w) ∧
    (¬ (s.prop2 .DeterminedAsInadequate m x w)))))

def IVp24 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, ((s.prop2 .ActsAbsolutelyFromVirtue m x w) ↔ (s.prop2
    .RationalSelfPreservingActivityForOwnAdvantage m x w)))

def IVp25 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .StrivesToPersist m w) → (¬ (s.prop1 .ForSakeOfSomethingElse (s.term1 .Conatus m)
    w))))

def IVp26 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, (((s.prop2 .RationalAim m x w) → (x = (s.term0 .Understanding))) ∧ ((s.prop2
    .RationallyJudgedUseful m x w) → (s.prop1 .PromotesUnderstanding x w))))

def IVp27 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, (((s.prop1 .CertainlyKnownGood x w) → (s.prop1 .PromotesUnderstanding x w)) ∧ ((s.prop1
    .CertainlyKnownBad x w) → (s.prop1 .CanHinderUnderstanding x w))))

def IVp28 {D W : Type} (s : Language D W) (_w : W) : Prop :=
  (((s.term0 .HighestGoodOfMind) = (s.term0 .KnowledgeOfGod)) ∧ ((s.term0 .HighestVirtueOfMind) =
    (s.term0 .KnowingGod)))

def IVp29 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x m : D, (((s.prop2 .WhollyDifferent x m w) → (¬ (s.prop2 .HelpsOrHindersPower x m w))) ∧
    (((s.prop2 .GoodFor x m w) ∨ (s.prop2 .BadFor x m w)) → (s.prop2 .Common x m w))))

def IVp30 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x m : D, ((¬ (s.prop2 .BadByWhatIsShared x m w)) ∧ ((s.prop2 .BadFor x m w) → (s.prop2
    .ContraryInThatRespect x m w))))

def IVp31 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x m : D, ((s.prop2 .AgreesInNature x m w) → (s.Necessary (fun w1 => (s.prop2 .GoodInThatRespect x m
    w1)) w)))

def IVp32 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m n : D, ((s.prop2 .BothSubjectToPassions m n w) → (¬ (s.prop2 .AgreementGroundedInPassivity m n
    w))))

def IVp33 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((s.Possible (fun w1 => (s.prop0 .DiversityThroughPassions w1)) w) ∧ (s.Possible (fun w1 => (s.prop0
    .InconstancyThroughPassions w1)) w))

def IVp34 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (s.Possible (fun w1 => (∃ m n : D, ((s.prop2 .BothSubjectToPassions m n w1) ∧ (s.prop2
    .MutuallyOpposed m n w1)))) w)

def IVp35 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m n : D, ((s.prop2 .BothGuidedByReason m n w) → (s.Necessary (fun w1 => (s.prop2
    .AgreeInNatureAsRational m n w1)) w)))

def IVp36 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((s.prop1 .CommonToAll (s.term0 .HighestGoodOfVirtuous) w) ∧ (s.Possible (fun w1 => (s.prop1
    .AllEquallyEnjoy (s.term0 .HighestGoodOfVirtuous) w1)) w))

def IVp37 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, (((s.prop1 .PursuesVirtue m w) ∧ (s.prop2 .DesiresGoodForSelf m x w)) → ((s.prop2
    .DesiresForOthers m x w) ∧ (s.prop2 .DesireGrowsWithKnowledgeOfGod m x w))))

def IVp38 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x m : D, ((((s.prop2 .ExpandsCapacityToAffect x m w) ∨ (s.prop2 .ExpandsCapacityToBeAffected x m
    w)) → ((s.prop2 .UsefulTo x m w) ∧ (s.prop2 .UseTracksCapacityGain x m w))) ∧ ((s.prop2
    .ReducesBodilyCapacity x m w) → (s.prop2 .HarmfulTo x m w))))

def IVp39 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x m : D, (((s.prop2 .PreservesMotionRestRatio x m w) → (s.prop2 .GoodFor x m w)) ∧ ((s.prop2
    .ChangesMotionRestRatio x m w) → (s.prop2 .BadFor x m w))))

def IVp40 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, (((s.prop1 .PromotesConcord x w) → (s.prop1 .Useful x w)) ∧ ((s.prop1
    .IntroducesCivicDiscord x w) → (s.prop1 .Bad x w))))

def IVp41 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((s.prop1 .DirectlyGood (s.term0 .Joy) w) ∧ ((¬ (s.prop1 .DirectlyBad (s.term0 .Joy) w)) ∧ (s.prop1
    .DirectlyBad (s.term0 .Sadness) w)))

def IVp42 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((¬ (s.Possible (fun w1 => (s.prop1 .Excessive (s.term0 .Cheerfulness) w1)) w)) ∧ ((s.prop1
    .AlwaysGood (s.term0 .Cheerfulness) w) ∧ (s.prop1 .AlwaysBad (s.term0 .Melancholy) w)))

def IVp43 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((s.Possible (fun w1 => ((s.prop1 .Excessive (s.term0 .LocalPleasure) w1) ∧ (s.prop1 .Bad (s.term0
    .LocalPleasure) w1))) w) ∧ (((s.prop1 .Bad (s.term0 .LocalPleasure) w) ∨ (s.prop1 .BadInRespect
    (s.term0 .Joy) w)) → (s.Possible (fun w1 => (s.prop2 .GoodAsCheck (s.term0 .Pain) (s.term0
    .TheExcess) w1)) w)))

def IVp44 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((s.Possible (fun w1 => (s.prop1 .Excessive (s.term0 .LoveAffect) w1)) w) ∧ (s.Possible (fun w1 =>
    (s.prop1 .Excessive (s.term0 .Desire) w1)) w))

def IVp45 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (¬ (s.Possible (fun w1 => (s.prop1 .Good (s.term0 .Hatred) w1)) w))

def IVp46 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m n : D, (((s.prop1 .GuidedByReason m w) ∧ (s.prop2 .HostileTo n m w)) → (s.prop2
    .StrivesAsAbleToRepayWithLoveOrGenerosity m n w)))

def IVp47 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((¬ (s.Possible (fun w1 => (s.prop1 .GoodInItself (s.term0 .Hope) w1)) w)) ∧ (¬ (s.Possible (fun w1 =>
    (s.prop1 .GoodInItself (s.term0 .Fear) w1)) w)))

def IVp48 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((s.prop1 .AlwaysBad (s.term0 .Overestimation) w) ∧ (s.prop1 .AlwaysBad (s.term0 .Underestimation) w))

def IVp49 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m n : D, (((s.prop2 .Overestimates m n w) ∧ (s.prop2 .PerceivesOverestimation n m w)) → (s.prop1
    .ReadilyMakesProud n w)))

def IVp50 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .GuidedByReason m w) → ((s.prop2 .BadInItselfFor (s.term0 .Pity) m w) ∧ (s.prop2
    .UselessInItselfFor (s.term0 .Pity) m w))))

def IVp51 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((s.prop1 .CompatibleWithReason (s.term0 .Favour) w) ∧ (s.Possible (fun w1 => (s.prop1
    .ArisesFromReason (s.term0 .Favour) w1)) w))

def IVp52 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x : D, ((s.Possible (fun w1 => (∃ y : D, ((s.prop1 .SelfContentment y w1) ∧ (s.prop1
    .ArisesFromReason y w1)))) w) ∧ ((s.prop1 .HighestSelfContentment x w) → (s.prop1 .ArisesFromReason
    x w))))

def IVp53 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((¬ (s.prop1 .Virtue (s.term0 .Humility) w)) ∧ (¬ (s.prop1 .ArisesFromReason (s.term0 .Humility) w)))

def IVp54 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((¬ (s.prop1 .Virtue (s.term0 .Repentance) w)) ∧ ((¬ (s.prop1 .ArisesFromReason (s.term0
    .Repentance) w)) ∧ ((s.prop1 .Repents m w) → (s.prop1 .DoublyPowerless m w)))))

def IVp55 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, (((s.prop1 .ExtremePride m w) ∨ (s.prop1 .ExtremeSelfAbasement m w)) → (s.prop1
    .ExtremeSelfIgnorance m w)))

def IVp56 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, (((s.prop1 .ExtremePride m w) ∨ (s.prop1 .ExtremeSelfAbasement m w)) → (s.prop1
    .IndicatesExtremeMentalImpotence m w)))

def IVp57 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .Proud m w) → ((s.prop1 .LikesFlatterersPresent m w) ∧ (s.prop1
    .HatesGenerousPresent m w))))

def IVp58 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((s.prop1 .CompatibleWithReason (s.term0 .Glory) w) ∧ (s.Possible (fun w1 => (s.prop1
    .ArisesFromReason (s.term0 .Glory) w1)) w))

def IVp59 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, ((s.prop2 .DeterminedToActionByPassion m x w) → (s.Possible (fun w1 => (s.prop2
    .DeterminedByReasonWithoutPassion m x w1)) w)))

def IVp60 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ d m : D, ((s.prop2 .DesireFromPartialJoyOrSadness d m w) → (¬ (s.prop2 .ConsidersWholeAdvantage d m
    w))))

def IVp61 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ d : D, ((s.prop1 .RationalDesire d w) → (¬ (s.Possible (fun w1 => (s.prop1 .Excessive d w1)) w))))

def IVp62 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a b : D, ((s.prop2 .RationalTemporalVariants a b w) → (s.prop2 .EquallyAffected a b w)))

def IVp63 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, (((s.prop1 .GuidedByFear m w) ∧ (s.prop1 .DoesGoodToAvoidEvil m w)) → (¬ (s.prop1
    .GuidedByReason m w))))

def IVp64 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ k : D, ((s.prop1 .KnowledgeOfEvilToken k w) → (s.prop1 .InadequateCognition k w)))

def IVp65 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x y : D, ((s.prop1 .GuidedByReason m w) → (((s.prop2 .GreaterGood x y w) → (s.prop3 .Prefers m x
    y w)) ∧ ((s.prop2 .LesserEvil x y w) → (s.prop3 .Prefers m x y w)))))

def IVp66 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x y : D, ((s.prop1 .GuidedByReason m w) → (((s.prop2 .GreaterFutureGoodVsPresent x y w) →
    (s.prop3 .Prefers m x y w)) ∧ ((s.prop2 .LesserPresentEvilVsFuture x y w) → (s.prop3 .Prefers m x y
    w)))))

def IVp67 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .FreeHuman m w) → ((s.prop2 .ThinksLeastOf m (s.term0 .Death) w) ∧ (s.prop1
    .MeditatesOnLifeNotDeath m w))))

def IVp68 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .BornFreeAndStillFree m w) → (¬ (s.prop1 .FormsConceptOfGoodOrEvil m w))))

def IVp69 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .FreeHuman m w) → (s.prop1 .EqualVirtueInAvoidingAndOvercomingDanger m w)))

def IVp70 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .FreeAmongIgnorant m w) → (s.prop1 .TriesAsAbleToDeclineTheirBenefits m w)))

def IVp71 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m n : D, ((s.prop2 .MostGratefulToEachOther m n w) → ((s.prop1 .FreeHuman m w) ∧ (s.prop1
    .FreeHuman n w))))

def IVp72 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .FreeHuman m w) → ((s.prop1 .NeverActsDeceitfully m w) ∧ (s.prop1
    .AlwaysActsInGoodFaith m w))))

def IVp73 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .GuidedByReason m w) → (s.prop1 .FreerUnderCommonDecisionThanAlone m w)))

def Vp1 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .HumanMind m w) → (s.prop2 .SameOrderingOfThoughtsAndBodilyAffections m (s.term1
    .BodyOf m) w)))

def Vp2 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a x : D, ((s.prop2 .DetachedAndReassociated a x w) → (s.prop2
    .DissolvedLoveHateAndVacillationToward a x w)))

def Vp3 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a m t : D, (((s.prop1 .Passion a w) ∧ (s.prop3 .FormsClearDistinctIdeaAt m a t w)) → (s.prop2
    .CeasesToBePassiveAt a t w)))

def Vp4 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ e : D, ((s.prop1 .BodilyAffection e w) → (s.Possible (fun w1 => (∃ i : D, (s.prop2
    .ClearDistinctConceptOf i e w1))) w)))

def Vp5 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a b : D, (((s.prop1 .SimplyImaginedWithoutModalQualification a w) ∧ (s.prop2 .OtherThingsEqual a b
    w)) → (s.prop2 .AtLeastAsStrong a b w)))

def Vp6 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m n : D, ((s.prop2 .UnderstandsMoreAsNecessary m n w) → ((s.prop2 .MorePowerOverAffects m n w) ∧
    (s.prop2 .SuffersLess m n w))))

def Vp7 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a b : D, (((s.prop1 .RationalAffect a w) ∧ (s.prop1 .AffectTowardAbsentSingular b w)) → (s.prop2
    .StrongerOverTime a b w)))

def Vp8 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a b : D, ((s.prop2 .MoreConcurrentExcitingCauses a b w) → (s.prop2 .Stronger a b w)))

def Vp9 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a b : D, (((s.prop2 .EqualIntensity a b w) ∧ (s.prop2 .MoreDistinctCausesConsideredTogether a b w))
    → ((s.prop2 .LessHarmful a b w) ∧ ((s.prop2 .LessPassiveUnder a b w) ∧ (s.prop2 .LessPerCause a b
    w)))))

def Vp10 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m t : D, ((s.prop2 .UntroubledByContraryAffects m t w) → (s.prop2
    .CanOrderBodilyAffectionsByIntellect m t w)))

def Vp11 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, ((s.prop2 .ImageRelatedToMoreThings x y w) → ((s.prop2 .MoreFrequent x y w) ∧ (s.prop2
    .OccupiesMindMore x y w))))

def Vp12 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, (((s.prop1 .ClearDistinctObjectImage x w) ∧ (s.prop1 .OtherImage y w)) → (s.prop2
    .EasierToAssociateWith x y w)))

def Vp13 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, ((s.prop2 .LinkedToMoreImages x y w) → (s.prop2 .MoreFrequent x y w)))

def Vp14 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .Mind m w) → (s.Possible (fun w1 => (∀ e : D, ((s.prop2 .BodilyAffectionOf e m w1)
    → (s.prop2 .ReferredToIdeaOfGod m e w1)))) w)))

def Vp15 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .ClearlyUnderstandsSelfAndAffects m w) → ((s.prop2 .Loves m (s.term0 .God) w) ∧
    (s.prop2 .LoveTracksUnderstanding m (s.term0 .God) w))))

def Vp16 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .LoveFromClearSelfUnderstanding a w) → (s.Necessary (fun w1 => (s.prop1
    .OccupiesMindMost a w1)) w)))

def Vp17 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((s.prop1 .Passionless (s.term0 .God) w) ∧ ((¬ (s.prop2 .AffectedBy (s.term0 .God) (s.term0 .Joy) w))
    ∧ (¬ (s.prop2 .AffectedBy (s.term0 .God) (s.term0 .Sadness) w))))

def Vp18 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .Human m w) → (¬ (s.Possible (fun w1 => (s.prop2 .Hates m (s.term0 .God) w1))
    w))))

def Vp19 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop2 .Loves m (s.term0 .God) w) → (¬ (s.Possible (fun w1 => (s.prop2
    .StrivesForReciprocalLove m (s.term0 .God) w1)) w))))

def Vp20 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .LoveFromClearSelfUnderstanding a w) → ((¬ (s.Possible (fun w1 => (s.prop1
    .TaintedByEnvyOrJealousy a w1)) w)) ∧ (s.prop1 .StrengthenedByImaginedFellowship a w))))

def Vp21 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m t : D, ((s.prop2 .ImaginesOrRemembersAt m t w) → (s.prop2 .BodyEnduresAt (s.term1 .BodyOf m) t
    w)))

def Vp22 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ b : D, ((s.prop1 .HumanBody b w) → (s.Necessary (fun w1 => (∃ i : D, ((s.prop1 .IdeaInGod i w1) ∧
    (s.prop2 .ExpressesEternalAspectOfEssence i b w1)))) w)))

def Vp23 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .HumanMind m w) → ((¬ (s.Possible (fun w1 => (s.prop1 .WhollyDestroyedWithBody m
    w1)) w)) ∧ (∃ x : D, ((s.prop2 .RemainsOf x m w) ∧ (s.prop1 .Eternal x w))))))

def Vp24 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m n : D, ((s.prop2 .MoreUnderstandingOfSingulars m n w) → (s.prop2 .MoreUnderstandingOfGod m n w)))

def Vp25 {D W : Type} (s : Language D W) (_w : W) : Prop :=
  (((s.term0 .HighestStrivingOfMind) = (s.term0 .ThirdKindUnderstanding)) ∧ ((s.term0
    .HighestVirtueOfMind) = (s.term0 .ThirdKindUnderstanding)))

def Vp26 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m n : D, ((s.prop2 .MoreAptForThirdKind m n w) → (s.prop2 .GreaterDesireForThirdKind m n w)))

def Vp27 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .ThirdKindUnderstandingIn m w) → (s.prop1 .HighestSelfContentmentArises m w)))

def Vp28 {D W : Type} (s : Language D W) (w : W) : Prop :=
  ((¬ (s.Possible (fun w1 => (s.prop2 .Generates (s.term0 .FirstKindKnowledge) (s.term0
    .DesireForThirdKind) w1)) w)) ∧ (s.Possible (fun w1 => (s.prop2 .Generates (s.term0
    .SecondKindKnowledge) (s.term0 .DesireForThirdKind) w1)) w))

def Vp29 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, ((s.prop2 .UnderstandsEternally m x w) → ((s.prop2 .ThroughEternalBodilyEssence m x w) ∧
    (¬ (s.prop2 .ThroughPresentBodilyExistence m x w)))))

def Vp30 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, ((s.prop1 .KnowsSelfAndBodyEternally m w) → ((s.Necessary (fun w1 => (s.prop2 .Knows m
    (s.term0 .God) w1)) w) ∧ (s.prop1 .KnowsInAndThroughGod m w))))

def Vp31 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ k m : D, ((s.prop2 .ThirdKindKnowledgeOf k m w) → (s.prop2 .FormalCauseAsEternal m k w)))

def Vp32 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m x : D, ((s.prop2 .UnderstandsByThirdKind m x w) → ((s.prop2 .DelightsIn m x w) ∧ (s.prop2
    .AccompaniedByIdeaOfGodAsCause m x w))))

def Vp33 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a : D, ((s.prop1 .IntellectualLoveFromThirdKind a w) → (s.prop1 .Eternal a w)))

def Vp34 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m t : D, ((s.prop2 .SubjectToPassionsAt m t w) → (s.prop2 .BodyEnduresAt (s.term1 .BodyOf m) t w)))

def Vp35 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∃ a : D, ((s.prop3 .IntellectualLoveOf a (s.term0 .God) (s.term0 .God) w) ∧ (s.prop1 .Infinite a w)))

def Vp36 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m a : D, (((s.prop1 .HumanMind m w) ∧ (s.prop2 .IntellectualLoveOfMindTowardGod m a w)) → ((a =
    (s.term1 .DivineSelfLoveAsExplainedThroughEternalEssenceOf m)) ∧ (s.prop2 .PartOf a (s.term0
    .InfiniteDivineLove) w))))

def Vp37 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ a x : D, (((s.prop1 .IntellectualLoveFromThirdKind a w) ∧ (s.prop1 .Thing x w)) → ((¬ (s.prop2
    .ContraryTo x a w)) ∧ (¬ (s.Possible (fun w1 => (s.prop2 .Removes x a w1)) w)))))

def Vp38 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m n : D, ((s.prop2 .MoreUnderstoodBySecondAndThirdKinds m n w) → ((s.prop2
    .LessPassivityToBadAffects m n w) ∧ (s.prop2 .LessFearOfDeath m n w))))

def Vp39 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ m : D, (((s.prop1 .Human m w) ∧ (s.prop1 .HighlyCapableBody (s.term1 .BodyOf m) w)) → (s.prop1
    .GreatestPartEternal (s.term1 .MindOf m) w)))

def Vp40 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (∀ x y : D, (((s.prop2 .MorePerfect x y w) → ((s.prop2 .MoreActive x y w) ∧ (s.prop2 .LessPassive x y
    w))) ∧ ((s.prop2 .MoreActive x y w) → (s.prop2 .MorePerfect x y w))))

def Vp41 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (s.EvenWithoutKnowingEternity (fun w1 => ((s.prop1 .Primary (s.term0 .Piety) w1) ∧ ((s.prop1 .Primary
    (s.term0 .Religion) w1) ∧ ((s.prop1 .Primary (s.term0 .StrengthOfMind) w1) ∧ (s.prop1 .Primary
    (s.term0 .Generosity) w1))))) w)

def Vp42 {D W : Type} (s : Language D W) (w : W) : Prop :=
  (((s.term0 .Blessedness) = (s.term0 .VirtueItself)) ∧ ((¬ (s.prop2 .RewardOf (s.term0 .Blessedness)
    (s.term0 .VirtueItself) w)) ∧ ((¬ (s.prop2 .BecauseOf (s.term0 .EnjoyBlessedness) (s.term0
    .RestrainAppetites) w)) ∧ (s.prop2 .BecauseOf (s.term0 .CanRestrainAppetites) (s.term0
    .EnjoyBlessedness) w))))

end Ethica.Text
