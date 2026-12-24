# Spinoza · Ethica

[Index](INDEX.md) · [Selected proofs](texts/Spinoza.md) · [Notation and scope](../corpus/ethics/README.md)

[Foundations](#foundations) · [I](#part-i) · [II](#part-ii) · [III](#part-iii) · [IV](#part-iv) · [V](#part-v)

The 259 propositions and 111 foundations below pair the Latin text with a proposed formula. Page numbers refer to Opera II. The Latin link opens the heading or the group containing it. Each numbered proposition also links to its demonstration. The SPN links open separate arguments about the passage. A citation can refer to a corollary or scholium under the cited number.

## Tests of the displayed formulae

A **target** concludes the displayed formula under the stated hypotheses. A **consequence** uses it to prove a further result. A **countermodel** makes the indicated conclusion false while preserving the premises shown in Lean. [Model scope](../corpus/ethics/README.md#tests-in-the-register)

[IIIad6](#iiiad6) · [Ip6](#ip6) · [Ip14](#ip14) · [IIp7](#iip7) · [IIp32](#iip32) · [IIp40](#iip40) · [IIIp8](#iiip8) · [IIIp17](#iiip17) · [IVp14](#ivp14) · [IVp66](#ivp66) · [Vp21](#vp21) · [Vp23](#vp23) · [Vp34](#vp34)

## Foundations

[Foundations](#foundations) · [I](#part-i) · [II](#part-ii) · [III](#part-iii) · [IV](#part-iv) · [V](#part-v)

Definitions, axioms and postulates, including the physical excursus after IIp13 and the definitions of the affects at the end of Part III. [Numbering](../corpus/ethics/README.md#numbering)

### Id1

[Latin · p. 45](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def11) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L811)

> Per causam sui intelligo id, cujus essentia involvit existentiam, sive id, cujus natura non potest concipi, nisi existens.

~~~text
∀ x, SelfCause(x) ↔ EssenceEntailsBeing(x)
~~~

### Id2

[Latin · p. 45](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def11) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L815)

> Ea res dicitur in suo genere finita, quae alia ejusdem naturae terminari potest. Ex. gr. corpus dicitur finitum, quia aliud semper majus concipimus. Sic cogitatio alia cogitatione terminatur. At corpus non terminatur cogitatione, nec cogitatio corpore.

~~~text
∀ x, FiniteInKind(x) ↔ (∃ y, y ≠ x ∧ SameNature(x,y) ∧ CanLimit(y,x))
~~~

### Id3

[Latin · p. 45](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def11) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L820)

> Per substantiam intelligo id, quod in se est, et per se concipitur: hoc est id, cujus conceptus non indiget conceptu alterius rei, a quo formari debeat.

~~~text
∀ x, Sub(x) ↔ In(x,x) ∧ ConceivedThroughSelf(x)
~~~

### Id4

[Latin · p. 45](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def11) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L824)

> Per attributum intelligo id, quod intellectus de substantia percipit, tanquam ejusdem essentiam constituens.

~~~text
∀ x a, Attr(x,a) ↔ Sub(x) ∧ IntellectPerceivesAsConstitutingEssence(a,x)
~~~

### Id5

[Latin · p. 45](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def11) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L829)

> Per modum intelligo substantiae affectiones, sive id, quod in alio est, per quod etiam concipitur.

~~~text
∀ x, Mode(x) ↔ (∃ y, y ≠ x ∧ In(x,y) ∧ ConceivedThrough(x,y))
~~~

### Id6

[Latin · p. 45](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def11) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L834)

> Per Deum intelligo ens absolute infinitum, hoc est, substantiam constantem infinitis attributis, quorum unumquodque aeternam, et infinitam essentiam exprimit.

The following explanation adds that whatever expresses essence and involves no negation belongs to the absolutely infinite. The primitive AbsolutelyInfinite leaves the force of this clause open. The two proofs and the model at Ip14 examine how it bears on the available attributes.

~~~text
Sub(God) ∧ AbsolutelyInfinite(God) ∧ InfinitelyManyAttributes(God) ∧ (∀ a, Attr(God,a) →
ExpressesEternalInfiniteEssence(a))
~~~

### Id7

[Latin · p. 46](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#exp30) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L840)

> Ea res libera dicitur, quae ex sola suae natura necessitate existit, et a se sola ad agendum determinatur: Necessaria autem, vel potius coacta, quae ab alio determinatur ad existendum, et operandum certa, ac determinata ratione.

~~~text
∀ x, (Free(x) ↔ ExistsByOwnNecessity(x) ∧ SelfDeterminedAlone(x)) ∧ (Compelled(x) ↔
ExternallyDeterminedToBeingAndAction(x))
~~~

### Id8

[Latin · p. 46](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#exp30) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L845)

> Per aeternitatem intelligo ipsam existentiam, quatenus ex sola rei aeternae definitione necessario sequi concipitur.

The subject here is existence considered as following necessarily from a definition. The explanation that follows distinguishes this conception from duration, even duration without beginning or end.

~~~text
∀ x, Eternal(x) ↔ ExistenceConceivedAsFollowingNecessarilyFromDefinition(x)
~~~

### Ia1

[Latin · p. 46](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#exp43) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L850)

> Omnia, quae sunt, vel in se, vel in alio sunt.

~~~text
∀ x, Exists(x) → In(x,x) ∨ (∃ y, y ≠ x ∧ In(x,y))
~~~

### Ia2

[Latin · p. 46](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#exp43) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L855)

> Id, quod per aliud non potest concipi, per se concipi debet.

The words “non potest” concern whether conception through another is possible. Merely lacking a recorded instance of such a conception would be weaker. This reading takes “debet” in the consequent as necessity.

~~~text
∀ x, ¬Possible(∃ y, y ≠ x ∧ ConceivedThrough(x,y)) → Necessary(ConceivedThroughSelf(x))
~~~

### Ia3

[Latin · p. 46](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#exp43) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L860)

> Ex data causa determinata necessario sequitur effectus, et contra, si nulla detur determinata causa, impossibile est, ut effectus sequatur.

~~~text
∀ x y, (DeterminateCause(x,y) → Necessary(EffectFollows(y))) ∧ (¬(∃ z,
DeterminateCause(z,y)) → ¬Possible(EffectFollows(y)))
~~~

### Ia4

[Latin · p. 46](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#exp43) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L866)

> Effectus cognitio a cognitione causae dependet, et eandem involvit.

~~~text
∀ x y, Causes(x,y) → DependsOn(KnowledgeOf(y),KnowledgeOf(x)) ∧
Involves(KnowledgeOf(y),KnowledgeOf(x))
~~~

### Ia5

[Latin · p. 46](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#exp43) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L871)

> Quae nihil commune cum se invicem habent, etiam per se invicem intelligi non possunt, sive conceptus unius alterius conceptum non involvit.

~~~text
∀ x y, ¬Common(x,y) → ¬ConceivedThrough(x,y) ∧ ¬Involves(ConceptOf(x),ConceptOf(y))
~~~

### Ia6

[Latin · p. 47](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#exp43) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L876)

> Idea vera debet cum suo ideato convenire.

The formula reads agreement with the object as a requirement on a true idea. The direction in which IIp32 uses agreement calls for a separate examination.

~~~text
∀ i, TrueIdea(i) → AgreesWith(i,ObjectOf(i))
~~~

### Ia7

[Latin · p. 47](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#exp43) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L880)

> Quicquid, ut non existens, potest concipi, ejus essentia non involvit existentiam.

~~~text
∀ x, ConceivableAsAbsent(x) → ¬EssenceEntailsBeing(x)
~~~

### IId1

[Latin · p. 84](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def1406) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L884)

> Per corpus intelligo modum, qui Dei essentiam, quatenus, ut res extensa, consideratur, certo, et determinato modo exprimit; vid. Coroll. Prop. 25. p. I.

~~~text
∀ x, Body(x) ↔ ModeUnder(x,Extension) ∧ DeterminatelyExpressesDivineEssence(x)
~~~

### IId2

[Latin · p. 84](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def1406) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L889)

> Ad essentiam alicujus rei id pertinere dico, quo dato res necessario ponitur, et quo sublato res necessario tollitur; vel id, sine quo res, et vice versa quod sine re nec esse, nec concipi potest.

The restatement following “vel” makes dependence reciprocal and mentions both being and conceiving. The formula spells out the two directions. It leaves open how to pass between the two formulations.

~~~text
∀ x y, BelongsToEssence(x,y) ↔ GivenTogetherNecessarily(x,y) ∧
RemovedTogetherNecessarily(x,y) ∧ CannotBeOrBeConceivedWithout(x,y) ∧
CannotBeOrBeConceivedWithout(y,x)
~~~

### IId3

[Latin · p. 84](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def1406) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L895)

> Per ideam intelligo Mentis conceptum, quem Mens format, propterea quod res est cogitans.

~~~text
∀ i, Idea(i) ↔ (∃ m, Mind(m) ∧ FormsAsThinking(m,i))
~~~

### IId4

[Latin · p. 85](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def1406) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L899)

> Per ideam adaequatam intelligo ideam, quae, quatenus in se sine relatione ad objectum consideratur, omnes verae ideae proprietates, sive denominationes intrinsecas habet.

~~~text
∀ i, AdequateIdea(i) ↔ Idea(i) ∧ HasAllIntrinsicMarksOfTruth(i)
~~~

### IId5

[Latin · p. 85](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def1406) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L904)

> Duratio est indefinita existendi continuatio.

~~~text
∀ x, DurationOf(x) = IndefiniteContinuationOfExistence(x)
~~~

### IId6

[Latin · p. 85](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def1406) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L908)

> Per realitatem, et perfectionem idem intelligo.

~~~text
Reality = Perfection
~~~

### IId7

[Latin · p. 85](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def1406) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L912)

> Per res singulares intelligo res, quae finitae sunt, et determinatam habent existentiam. Quod si plura individua in una actione ita concurrant, ut omnia simul unius effectus sint causa, eadem omnia eatenus, ut unam rem singularem, considero.

In the second sentence several individuals can count as one singular thing insofar as they concur in producing a single effect. The group and its joint action enter separately, so the formula makes no claim about their unity in another action.

~~~text
(∀ x, Singular(x) ↔ FiniteDeterminate(x)) ∧ (∀ g e,
IndividualsJointlyCauseOneEffect(g,e) → CountedAsOneSingularInThatAction(g,e))
~~~

### IIa1

[Latin · p. 85](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#axi1436) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L917)

> Hominis essentia non involvit necessariam existentiam, hoc est, ex naturae ordine, tam fieri potest, ut hic, et ille homo existat, quam ut non existat.

~~~text
∀ x, Human(x) → ¬EssenceEntailsNecessaryExistence(x)
~~~

### IIa2

[Latin · p. 85](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#axi1436) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L921)

> Homo cogitat.

~~~text
∀ x, Human(x) → Thinks(x)
~~~

### IIa3

[Latin · p. 85](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#axi1436) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L925)

> Modi cogitandi, ut amor, cupiditas, vel quicunque nomine affectus animi insigniuntur, non dantur, nisi in eodem Individuo detur idea rei amatae, desideratae, etc. At idea dari potest, quamvis nullus alius detur cogitandi modus.

Love or desire requires the idea of its object in the same individual. The last sentence allows an idea without another mode of thought. A possible instance suffices here. Requiring this possibility separately for every pair of objects would go further.

~~~text
(∀ m x, NonIdeationalThoughtOf(m,x) → HasIdeaOf(m,x)) ∧ Possible(∃ m x, HasIdeaOf(m,x) ∧
IdeaWithoutOtherModes(m,x))
~~~

### IIa4

[Latin · p. 86](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#axi1436) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L930)

> Nos corpus quoddam multis modis affici sentimus.

~~~text
∃ b, Body(b) ∧ PerceivedAsMultiplyAffected(b)
~~~

### IIa5

[Latin · p. 86](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#axi1436) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L934)

> Nullas res singulares praeter corpora, et cogitandi modos, sentimus, nec percipimus.

~~~text
∀ x, Singular(x) ∧ SensedOrPerceivedByUs(x) → Body(x) ∨ ModeUnder(x,Thought)
~~~

### IIpost1

[Latin · p. 102](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#pos1955) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L939)

> Corpus humanum componitur ex plurimis (diversae naturae) individuis, quorum unumquodque valde compositum est.

~~~text
∀ b, HumanBody(b) → ComposedOfManyDiverseComplexIndividuals(b)
~~~

### IIpost2

[Latin · p. 102](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#pos1955) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L943)

> Individuorum, ex quibus Corpus humanum componitur, quaedam fluida, quaedam mollia, et quaedam denique dura sunt.

~~~text
∀ b, HumanBody(b) → HasFluidSoftAndHardParts(b)
~~~

### IIpost3

[Latin · p. 102](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#pos1955) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L947)

> Individua, Corpus humanum componentia, et consequenter ipsum humanum Corpus a corporibus externis plurimis modis afficitur.

~~~text
∀ b, HumanBody(b) → MultiplyAffectedFromOutside(b) ∧ (∀ x, Component(x,b) →
MultiplyAffectedFromOutside(x))
~~~

### IIpost4

[Latin · p. 102](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#pos1955) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L952)

> Corpus humanum indiget, ut conservetur, plurimis aliis corporibus, a quibus continuo quasi regeneratur.

~~~text
∀ b, HumanBody(b) → PreservationNeedsManyRegeneratingBodies(b)
~~~

### IIpost5

[Latin · p. 102](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#pos1955) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L956)

> Cum Corporis humani pars fluida a corpore externo determinatur, ut in aliam mollem saepe impingat, ejus plenum mutat, et veluti quaedam corporis externi impellentis vestigia eidem imprimit.

The fluid part x repeatedly strikes the soft part y of body b under the impulse of the external body c. The trace on y is a trace of that external body. The notation separates the body leaving its mark from the part that actually strikes.

~~~text
∀ x y b c, HumanBody(b) ∧ ExternalBodyDrivesFluidAgainstSoftRepeatedly(c,x,y,b) →
ChangesSurfaceOf(x,y) ∧ LeavesTraceOfOn(x,c,y)
~~~

### IIpost6

[Latin · p. 103](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#pos1955) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L961)

> Corpus humanum potest corpora externa plurimis modis movere, plurimisque modis disponere.

~~~text
∀ b, HumanBody(b) → CanMoveAndArrangeExternalBodiesInManyWays(b)
~~~

### IIId1

[Latin · p. 139](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def3196) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L965)

> Causam adaequatam appello eam, cujus effectus potest clare, et distincte per eandem percipi. Inadaequatam autem, seu partialem illam voco, cujus effectus per ipsam solam intelligi nequit.

Spinoza asks whether the effect can be perceived clearly through the cause. For a partial cause the text explicitly mentions the insufficiency of that cause on its own. The formula keeps these two tests separate.

~~~text
∀ c e, Causes(c,e) → (AdequateCause(c,e) ↔
CanBeClearlyAndDistinctlyPerceivedThrough(e,c)) ∧ (PartialCause(c,e) ↔
¬CanBeUnderstoodThroughAlone(e,c))
~~~

### IIId2

[Latin · p. 139](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def3196) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L971)

> Nos tum agere dico, cum aliquid in nobis, aut extra nos fit, cujus adaequata sumus causa, hoc est (per Defin. praeced.) cum ex nostra natura aliquid in nobis, aut extra nos sequitur, quod per eandem solam potest clare, et distincte intelligi. At contra nos pati dico, cum in nobis aliquid fit, vel ex nostra natura aliquid sequitur, cujus nos non, nisi partialis, sumus causa.

~~~text
∀ x e, EventInOrFrom(e,x) → (ActsIn(x,e) ↔ AdequateCause(x,e)) ∧ (PassiveIn(x,e) ↔
PartialCause(x,e))
~~~

### IIId3

[Latin · p. 139](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def3196) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L976)

> Per Affectum intelligo Corporis affectiones, quibus ipsius Corporis agendi potentia augetur, vel minuitur, juvatur, vel coërcetur, et simul harum affectionum ideas. Si itaque alicujus harum affectionum adaequata possimus esse causa, tum per Affectum actionem intelligo, alias passionem.

The definition joins a bodily affection and its idea. The further classification into action and passion asks whether we can be the adequate cause of such an affection. This formula covers the first sentence.

~~~text
∀ a, Affect(a) ↔ (∃ e, BodilyAffection(e) ∧ AltersOrAssistsOrRestrainsPower(e) ∧
AffectionTogetherWithIdea(a,e,IdeaOf(e)))
~~~

### IIIpost1

[Latin · p. 139](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#pos3211) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L982)

> Corpus humanum potest multis affici modis, quibus ipsius agendi potentia augetur, vel minuitur, et etiam aliis, qui ejusdem agendi potentiam nec majorem, nec minorem reddunt.

~~~text
∀ b, HumanBody(b) → Possible(PowerRaised(b)) ∧ Possible(PowerLowered(b)) ∧
Possible(AffectedWithoutPowerChange(b))
~~~

### IIIpost2

[Latin · p. 139](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#pos3211) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L988)

> Corpus humanum multas pati potest mutationes, et nihilominus retinere objectorum impressiones, seu vestigia (de quibus vide Post. 5. p. 2.), et consequenter easdem rerum imagines; quarum Defin. vide Schol. Prop. 17. p. 2.

~~~text
∀ b, HumanBody(b) → Possible(ManyChangesWithRetainedTracesAndImages(b))
~~~

### IVd1

[Latin · p. 209](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def5476) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L993)

> Per bonum id intelligam, quod certo scimus nobis esse utile.

~~~text
∀ x, Good(x) ↔ CertainlyKnownUsefulToUs(x)
~~~

### IVd2

[Latin · p. 209](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def5476) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L997)

> Per malum autem id, quod certo scimus impedire, quominus boni alicujus simus compotes.

~~~text
∀ x, Bad(x) ↔ CertainlyKnownToPreventAttainingAGood(x)
~~~

### IVd3

[Latin · p. 209](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def5476) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1001)

> Res singulares voco contingentes, quatenus, dum ad earum solam essentiam attendimus, nihil invenimus, quod earum existentiam necessario ponat, vel quod ipsam necessario secludat.

The phrase “nihil invenimus” describes what we find on considering essence alone. The qualification is important beside Ip29, where contingency in nature is excluded.

~~~text
∀ x, Singular(x) → (ContingentByEssenceAlone(x) ↔ ¬FindNecessityOfBeingInEssence(x) ∧
¬FindNecessityOfAbsenceInEssence(x))
~~~

### IVd4

[Latin · p. 209](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def5476) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1006)

> Easdem res singulares voco possibiles, quatenus, dum ad causas, ex quibus produci debent, attendimus, nescimus, an ipsae determinatae sint ad easdem producendum.

~~~text
∀ x, Singular(x) → (PossibleRelativeToCauses(x) ↔
UnknownWhetherCausesDeterminedToProduce(x))
~~~

### IVd5

[Latin · p. 209](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#def5476) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1011)

> Per contrarios affectus in seqq. intelligam eos, qui hominem diversum trahunt, quamvis ejusdem sint generis, ut luxuries, et avaritia, quae amoris sunt species; nec natura, sed per accidens sunt contrarii.

~~~text
∀ a b, ConflictingAffects(a,b) ↔ Affect(a) ∧ Affect(b) ∧ PullInDifferentDirections(a,b)
~~~

### IVd6

[Latin · p. 210](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#210) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1016)

> Quid per affectum erga rem futuram, praesentem, et praeteritam intelligam, explicui in Schol. 1. et 2. Prop. 18. p. 3. quod vide. Sed venit hic praeterea notandum, quod ut loci, sic etiam temporis distantiam non, nisi usque ad certum quendam limitem, possumus distincte imaginari; hoc est, sicut omnia illa objecta, quae ultra ducentos pedes a nobis distant, seu quorum distantia a loco, in quo sumus, illam superat, quam distincte imaginamur, aeque longe a nobis distare, et perinde, ac si in eodem plano essent, imaginari solemus; sic etiam objecta, quorum existendi tempus longiore a praesenti intervallo abesse imaginamur, quam quod distincte imaginari solemus, omnia aeque longe a praesenti distare imaginamur, et ad unum quasi temporis momentum referimus.

After referring to the scholia of IIIp18 Spinoza compares time to spatial distance. Beyond the range of distinct imagination, different distances can appear equal. The model adds this limit without assigning it a numerical value.

~~~text
(∀ a, TemporallyQualifiedAffect(a) ↔ Affect(a) ∧ RelatedToPastPresentOrFutureImage(a)) ∧
(∀ x y, BeyondDistinctTemporalRange(x) ∧ BeyondDistinctTemporalRange(y) →
ImaginedEquallyDistantInTime(x,y))
~~~

### IVd7

[Latin · p. 210](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#210) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1022)

> Per finem, cujus causa aliquid facimus, appetitum intelligo.

The word here is “appetitum”. In the explanation of IIIad1 Spinoza discusses the relation between appetite and desire. The present entry names appetite directly.

~~~text
∀ x, EndForWhichWeAct(x) → AppetiteForTheAction(x)
~~~

### IVd8

[Latin · p. 210](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#210) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1026)

> Per virtutem, et potentiam idem intelligo, hoc est (per Prop. 7. p. 3.) virtus, quatenus ad hominem refertur, est ipsa hominis essentia, seu natura, quatenus potestatem habet, quaedam efficiendi, quae per solas ipsius naturae leges possunt intelligi.

~~~text
∀ m, Human(m) → VirtueOf(m) = PowerOfActingFromOwnNature(m)
~~~

### IVa1

[Latin · p. 210](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#210) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1030)

> Nulla res singularis in rerum natura datur, qua potentior, et fortior non detur alia. Sed quacunque data datur alia potentior, a qua illa data potest destrui.

~~~text
∀ x, Singular(x) → (∃ y, Singular(y) ∧ Stronger(y,x) ∧ Possible(Destroys(y,x)))
~~~

### Va1

[Latin · p. 281](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#axi7707) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1035)

> Si in eodem subjecto duae contrariae actiones excitentur, debebit necessario vel in utraque, vel in una sola mutatio fieri, donec desinant contrariae esse.

~~~text
∀ x a b, OpposedActionsIn(a,b,x) → Necessary(ChangeUntilOppositionCeases(a,b,x))
~~~

### Va2

[Latin · p. 281](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#axi7707) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1040)

> Effectus potentia definitur potentia ipsius causae, quatenus ejus essentia per ipsius causae essentiam explicatur, vel definitur.

~~~text
∀ x y, Causes(x,y) ∧ ExplainsEssence(x,y) → DefinesPowerOf(PowerOf(x),y)
~~~

### IIIad1

[Latin · p. 190](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#190) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1045)

> Cupiditas est ipsa hominis essentia, quatenus ex data quacunque ejus affectione determinata concipitur ad aliquid agendum.

~~~text
∀ a, IsDesire(a) ↔ HumanEssenceDeterminedToActionByAffection(a)
~~~

### IIIad2

[Latin · p. 191](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#191) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1049)

> Laetitia est hominis transitio a minore ad majorem perfectionem.

~~~text
∀ a, IsJoy(a) ↔ TransitionToGreaterPerfection(a)
~~~

### IIIad3

[Latin · p. 191](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#191) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1053)

> Tristitia est hominis transitio a majore ad minorem perfectionem.

~~~text
∀ a, IsSadness(a) ↔ TransitionToLesserPerfection(a)
~~~

### IIIad4

[Latin · p. 191](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#191) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1057)

> Admiratio est rei alicujus imaginatio, in qua Mens defixa propterea manet, quia haec singularis imaginatio nullam cum reliquis habet connexionem. Vide Prop. 52. cum ejusd. Schol.

~~~text
∀ a, Wonder(a) ↔ FixedImageWithoutAssociations(a)
~~~

### IIIad5

[Latin · p. 192](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#192) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1061)

> Contemptus est rei alicujus imaginatio, quae Mentem adeo parum tangit, ut ipsa Mens ex rei praesentia magis moveatur ad ea imaginandum, quae in ipsa re non sunt, quam quae in ipsa sunt.

~~~text
∀ a, Contempt(a) ↔ ImaginesAbsencesMoreThanPresences(a)
~~~

### IIIad6

[Latin · p. 192](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#192) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1065)

> Amor est Laetitia, concomitante idea causae externae.

~~~text
∀ a, IsLove(a) ↔ IsJoy(a) ∧ WithIdeaOfExternalCause(a)
~~~

**Consequence** · [Love as transition with an idea of the cause](../corpus/ethics/Bridges.lean#L102)

### IIIad7

[Latin · p. 193](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#193) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1069)

> Odium est Tristitia, concomitante idea causae externae.

~~~text
∀ a, IsHate(a) ↔ IsSadness(a) ∧ WithIdeaOfExternalCause(a)
~~~

### IIIad8

[Latin · p. 193](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#193) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1074)

> Propensio est Laetitia, concomitante idea alicujus rei, quae per accidens causa est Laetitiae.

~~~text
∀ a, Inclination(a) ↔ IsJoy(a) ∧ WithIdeaOfAccidentalCause(a)
~~~

### IIIad9

[Latin · p. 193](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#193) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1079)

> Aversio est Tristitia, concomitante idea alicujus rei, quae per accidens causa est Tristitiae. De his vide Schol. Prop. 15. hujus.

~~~text
∀ a, Aversion(a) ↔ IsSadness(a) ∧ WithIdeaOfAccidentalCause(a)
~~~

### IIIad10

[Latin · p. 193](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#193) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1084)

> Devotio est Amor erga eum, quem admiramur.

~~~text
∀ a, Devotion(a) ↔ IsLove(a) ∧ DirectedToAdmiredPerson(a)
~~~

### IIIad11

[Latin · p. 193](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#193) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1089)

> Irrisio est Laetitia orta ex eo, quod aliquid, quod contemnimus, in re, quam odimus, inesse imaginamur.

~~~text
∀ a, Derision(a) ↔ IsJoy(a) ∧ FromImaginedContemptibleFeatureOfHatedObject(a)
~~~

### IIIad12

[Latin · p. 194](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#194) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1094)

> Spes est inconstans Laetitia, orta ex idea rei futurae, vel praeteritae, de cujus eventu aliquatenus dubitamus.

~~~text
∀ a, IsHope(a) ↔ IsJoy(a) ∧ Inconstant(a) ∧ FromDoubtfulPastOrFuture(a)
~~~

### IIIad13

[Latin · p. 194](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#194) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1099)

> Metus est inconstans Tristitia, orta ex idea rei futurae, vel praeteritae, de cujus eventu aliquatenus dubitamus. Vide de his Schol. 2. Prop. 18. hujus.

~~~text
∀ a, IsFear(a) ↔ IsSadness(a) ∧ Inconstant(a) ∧ FromDoubtfulPastOrFuture(a)
~~~

### IIIad14

[Latin · p. 194](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#194) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1104)

> Securitas est Laetitia, orta ex idea rei futurae, vel praeteritae, de qua dubitandi causa sublata est.

~~~text
∀ a, Confidence(a) ↔ IsJoy(a) ∧ FromPastOrFutureWithDoubtRemoved(a)
~~~

### IIIad15

[Latin · p. 194](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#194) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1109)

> Desperatio est Tristitia, orta ex idea rei futurae, vel praeteritae, de qua dubitandi causa sublata est.

~~~text
∀ a, Despair(a) ↔ IsSadness(a) ∧ FromPastOrFutureWithDoubtRemoved(a)
~~~

### IIIad16

[Latin · p. 195](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#195) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1114)

> Gaudium est Laetitia, concomitante idea rei praeteritae, quae praeter Spem evenit.

~~~text
∀ a, Gaudium(a) ↔ IsJoy(a) ∧ WithIdeaOfUnexpectedPast(a)
~~~

### IIIad17

[Latin · p. 195](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#195) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1118)

> Conscientiae morsus est Tristitia, concomitante idea rei praeteritae, quae praeter Spem evenit.

~~~text
∀ a, Remorse(a) ↔ IsSadness(a) ∧ WithIdeaOfUnexpectedPast(a)
~~~

### IIIad18

[Latin · p. 195](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#195) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1123)

> Commiseratio est Tristitia, concomitante idea mali, quod alteri, quem nobis similem esse imaginamur, evenit. Vid. Schol. Prop. 22. et Schol. Prop. 27. hujus.

Similarity is attributed in imagination. The person need only be imagined like us.

~~~text
∀ a, IsPity(a) ↔ IsSadness(a) ∧ WithIdeaOfHarmToOtherImaginedSimilar(a)
~~~

### IIIad19

[Latin · p. 195](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#195) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1128)

> Favor est Amor erga aliquem, qui alteri benefecit.

~~~text
∀ a, IsFavour(a) ↔ IsLove(a) ∧ DirectedToSomeoneBenefitingAnother(a)
~~~

### IIIad20

[Latin · p. 195](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#195) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1133)

> Indignatio est Odium erga aliquem, qui alteri malefecit.

~~~text
∀ a, Indignation(a) ↔ IsHate(a) ∧ DirectedToSomeoneHarmingAnother(a)
~~~

### IIIad21

[Latin · p. 195](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#195) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1138)

> Existimatio est de aliquo prae Amore plus justo sentire.

~~~text
∀ a, OverestimationAffect(a) ↔ OvervaluesAnotherFromLove(a)
~~~

### IIIad22

[Latin · p. 195](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#195) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1142)

> Despectus est de aliquo prae Odio minus justo sentire.

~~~text
∀ a, UnderestimationAffect(a) ↔ UndervaluesAnotherFromHate(a)
~~~

### IIIad23

[Latin · p. 196](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#196) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1146)

> Invidia est Odium, quatenus hominem ita afficit, ut ex alterius felicitate contristetur, et contra, ut ex alterius malo gaudeat.

~~~text
∀ a, Envy(a) ↔ IsHate(a) ∧ SadAtOthersSuccessAndGladAtMisfortune(a)
~~~

### IIIad24

[Latin · p. 196](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#196) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1151)

> Misericordia est Amor, quatenus hominem ita afficit, ut ex bono alterius gaudeat, et contra ut ex alterius malo contristetur.

The electronic text prints XIV at “Misericordia”. The register follows the sequence of definitions and identifies this one by its opening word.

~~~text
∀ a, Compassion(a) ↔ IsLove(a) ∧ GladAtOthersSuccessAndSadAtMisfortune(a)
~~~

### IIIad25

[Latin · p. 196](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#196) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1156)

> Acquiescentia in se ipso est Laetitia, orta ex eo, quod homo se ipsum, suamque agendi potentiam contemplatur.

~~~text
∀ a, SelfContentment(a) ↔ IsJoy(a) ∧ FromContemplatingSelfAndPower(a)
~~~

### IIIad26

[Latin · p. 196](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#196) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1161)

> Humilitas est Tristitia, orta ex eo, quod homo suam impotentiam, sive imbecillitatem contemplatur.

~~~text
∀ a, IsHumility(a) ↔ IsSadness(a) ∧ FromContemplatingOwnWeakness(a)
~~~

### IIIad27

[Latin · p. 197](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#197) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1166)

> Poenitentia est Tristitia, concomitante idea alicujus facti, quod nos ex libero Mentis decreto fecisse credimus.

The electronic text prints XVII at “Poenitentia”. The register follows the sequence of definitions and identifies this one by its opening word.

~~~text
∀ a, IsRepentance(a) ↔ IsSadness(a) ∧ WithIdeaOfOwnActBelievedFree(a)
~~~

### IIIad28

[Latin · p. 197](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#197) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1171)

> Superbia est de se prae amore sui plus justo sentire.

The electronic text prints VIII at “Superbia”. The register follows the sequence of definitions and identifies this one by its opening word.

~~~text
∀ a, IsPride(a) ↔ OvervaluesSelfFromSelfLove(a)
~~~

### IIIad29

[Latin · p. 198](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#198) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1175)

> Abjectio est de se prae Tristitia minus justo sentire.

~~~text
∀ a, SelfAbasement(a) ↔ UndervaluesSelfFromSadness(a)
~~~

### IIIad30

[Latin · p. 199](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#199) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1179)

> Gloria est Laetitia, concomitante idea alicujus nostrae actionis, quam alios laudare imaginamur.

~~~text
∀ a, IsGlory(a) ↔ IsJoy(a) ∧ FromOwnActImaginedPraised(a)
~~~

### IIIad31

[Latin · p. 199](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#199) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1184)

> Pudor est Tristitia, concomitante idea alicujus actionis, quam alios vituperare imaginamur.

The preceding definition of glory explicitly says “nostrae actionis”. This line says “alicujus actionis”. The formula leaves the agent of the act unspecified.

~~~text
∀ a, Shame(a) ↔ IsSadness(a) ∧ WithIdeaOfActImaginedBlamed(a)
~~~

### IIIad32

[Latin · p. 199](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#199) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1189)

> Desiderium est Cupiditas, sive Appetitus re aliqua potiundi, quae ejusdem rei memoria fovetur, et simul aliarum rerum memoria, quae ejusdem rei appetendae existentiam secludunt, coërcetur.

~~~text
∀ a, Longing(a) ↔ IsDesire(a) ∧ SustainedByMemoryAndCheckedByOtherMemories(a)
~~~

### IIIad33

[Latin · p. 200](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#200) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1194)

> Aemulatio est alicujus rei Cupiditas, quae nobis ingeneratur ex eo, quod alios eandem Cupiditatem habere imaginamur.

~~~text
∀ a, Emulation(a) ↔ IsDesire(a) ∧ FromImaginingTheSameDesireInOthers(a)
~~~

### IIIad34

[Latin · p. 200](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#200) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1199)

> Gratia, seu Gratitudo est Cupiditas, seu Amoris studium, quo ei benefacere conamur, qui in nos pari amoris affectu beneficium contulit. Vide Prop. 39. cum Schol. Prop. 41. hujus.

~~~text
∀ a, Gratitude(a) ↔ DesireOrEndeavourToReturnLovingBenefit(a)
~~~

### IIIad35

[Latin · p. 200](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#200) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1203)

> Benevolentia est Cupiditas benefaciendi ei, cujus nos miseret. Vide Schol. Prop. 27. hujus.

~~~text
∀ a, Benevolence(a) ↔ IsDesire(a) ∧ ToBenefitPersonPitied(a)
~~~

### IIIad36

[Latin · p. 200](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#200) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1208)

> Ira est Cupiditas, qua ex Odio incitamur ad illi, quem odimus, malum inferendum. Vide Prop. 39. hujus.

~~~text
∀ a, Anger(a) ↔ IsDesire(a) ∧ FromHateToHarmHatedPerson(a)
~~~

### IIIad37

[Latin · p. 201](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#201) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1213)

> Vindicta est Cupiditas, qua ex reciproco Odio concitamur ad malum inferendum ei, qui nobis pari affectu damnum intulit. Vide 2. Coroll. Prop. 40. hujus cum ejusdem Schol.

~~~text
∀ a, Revenge(a) ↔ IsDesire(a) ∧ ToHarmInReturnFromReciprocalHate(a)
~~~

### IIIad38

[Latin · p. 201](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#201) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1218)

> Crudelitas, seu Saevitia est Cupiditas, qua aliquis concitatur ad malum inferendum ei, quem amamus, vel cujus nos miseret.

~~~text
∀ a, Cruelty(a) ↔ IsDesire(a) ∧ ToHarmOneLovedOrPitied(a)
~~~

### IIIad39

[Latin · p. 201](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#201) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1223)

> Timor est Cupiditas majus, quod metuimus, malum minore vitandi. Vide Schol. Prop. 39. hujus.

~~~text
∀ a, Timidity(a) ↔ IsDesire(a) ∧ ToAvoidGreaterFearedEvilByLesser(a)
~~~

### IIIad40

[Latin · p. 201](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#201) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1228)

> Audacia est Cupiditas, qua aliquis incitatur ad aliquid agendum cum periculo, quod ejus aequales subire metuunt.

~~~text
∀ a, Daring(a) ↔ IsDesire(a) ∧ ToActDespiteDangerFearedByPeers(a)
~~~

### IIIad41

[Latin · p. 201](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#201) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1233)

> Pusillanimitas dicitur de eo, cujus Cupiditas coërcetur timore periculi, quod ejus aequales subire audent.

“Dicitur de eo” describes the person whose desire is checked. The comparison is with what that person’s peers dare to face.

~~~text
∀ m, Human(m) → (Cowardly(m) ↔ DesireCheckedByFearOfDangerPeersFace(m))
~~~

### IIIad42

[Latin · p. 201](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#201) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1238)

> Consternatio dicitur de eo, cujus Cupiditas malum vitandi coërcetur admiratione mali, quod timet.

The predicate applies to the person whose desire to avoid the feared evil is checked by wonder at that very evil.

~~~text
∀ m, Human(m) → (InConsternation(m) ↔ AvoidanceCheckedByWonderAtFearedEvil(m))
~~~

### IIIad43

[Latin · p. 202](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#202) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1243)

> Humanitas, seu Modestia est Cupiditas ea faciendi, quae hominibus placent, et omittendi, quae displicent.

~~~text
∀ a, Courtesy(a) ↔ IsDesire(a) ∧ ToPleaseAndAvoidDispleasingOthers(a)
~~~

### IIIad44

[Latin · p. 202](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#202) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1248)

> Ambitio est immodica gloriae Cupiditas.

~~~text
∀ a, Ambition(a) ↔ ImmoderateDesireForGlory(a)
~~~

### IIIad45

[Latin · p. 202](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#202) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1252)

> Luxuria est immoderata convivandi Cupiditas, vel etiam Amor.

~~~text
∀ a, Gluttony(a) ↔ ImmoderateDesireOrLoveOfFeasting(a)
~~~

### IIIad46

[Latin · p. 202](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#202) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1256)

> Ebrietas est immoderata potandi Cupiditas, et Amor.

~~~text
∀ a, Drunkenness(a) ↔ ImmoderateDesireAndLoveOfDrinking(a)
~~~

### IIIad47

[Latin · p. 202](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#202) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1260)

> Avaritia est immoderata divitiarum Cupiditas, et Amor.

~~~text
∀ a, Avarice(a) ↔ ImmoderateDesireAndLoveOfWealth(a)
~~~

### IIIad48

[Latin · p. 202](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#202) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1264)

> Libido est etiam Cupiditas, et Amor in commiscendis corporibus.

~~~text
∀ a, Lust(a) ↔ DesireAndLoveOfBodilyUnion(a)
~~~

### IIIgd1

[Latin · p. 203](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#203) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1268)

> Affectus, qui animi Pathema dicitur, est confusa idea, qua Mens majorem, vel minorem sui Corporis, vel alicujus ejus partis existendi vim, quam antea, affirmat, et qua data ipsa Mens ad hoc potius, quam ad illud cogitandum determinatur.

~~~text
∀ a, Passion(a) ↔ ConfusedIdeaAffirmingChangedBodilyForce(a) ∧
DeterminesThoughtInOneDirection(a)
~~~

### IIphys1

[Latin · p. 97](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#axi1817) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1273)

> Omnia corpora vel moventur, vel quiescunt.

Spinoza explicitly lists motion and rest. The inclusive disjunction records coverage. It leaves open the conditions under which the same body could be described in both ways.

~~~text
∀ x, Body(x) → Moving(x) ∨ AtRest(x)
~~~

### IIphys2

[Latin · p. 97](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#axi1818) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1277)

> Unumquodque corpus jam tardius, jam celerius movetur.

~~~text
∀ x, Body(x) → AdmitsVariationInSpeed(x)
~~~

### IIphys3

[Latin · p. 99](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#axi1863) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1281)

> Omnes modi, quibus corpus aliquod ab alio afficitur corpore, ex natura corporis affecti, et simul ex natura corporis afficientis sequuntur; ita ut unum, idemque corpus diversimode moveatur pro diversitate naturae corporum moventium, et contra ut diversa corpora ab uno, eodem que corpore diversimode moveantur.

~~~text
∀ x y, ExternalAffectionBy(x,y) → DependsOnBothNatures(x,y)
~~~

### IIphys4

[Latin · p. 99](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#axi1869) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1285)

> Cum corpus motum alteri quiescenti, quod dimovere nequit, impingit, reflectitur, ut moveri pergat, et angulus lineae motus reflectionis cum plano corporis quiescentis, cui impegit, aequalis erit angulo, quem linea motus incidentiae cum eodem plano efficit.

~~~text
∀ x y, Moving(x) ∧ AtRest(y) ∧ StrikesWithoutDisplacing(x,y) → Rebounds(x) ∧
EqualAnglesOfIncidenceAndReflection(x,y)
~~~

### IIphys5

[Latin · p. 100](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#axi1886) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1290)

> Quo partes individui, vel corporis compositi secundum majores vel minores, superficies sibi invicem incumbunt, eo difficilius, vel facilius cogi possunt, ut situm suum mutent, et consequenter eo difficilius, vel facilius effici potest, ut ipsum individuum aliam figuram induat. Atque hinc corpora, quorum partes secundum magnas superficies invicem incumbunt, dura, quorum autem partes secundum parvas, mollia, et quorum denique partes inter se moventur, fluida vocabo.

~~~text
∀ x y, LargerContactSurfaces(x,y) → HarderToRearrange(x,y)
~~~

### IIind1

[Latin · p. 99](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#axi1869) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1294)

> Cum corpora aliquot ejusdem, aut diversae magnitudinis a reliquis ita coërcentur, ut invicem incumbant, vel si eodem, aut diversis celeritatis gradibus moventur ut motus suos invicem certa quadam ratione communicent, illa corpora invicem unita dicemus, et omnia simul unum corpus, sive Individuum componere, quod a reliquis per hanc corporum unionem distinguitur.

~~~text
∀ x, CompositeIndividual(x) ↔ ConstrainedTogether(x) ∨ CommunicateMotionInFixedRatio(x)
~~~

### IIlem1

[Latin · p. 97](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#lem1820) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1299)

> Corpora ratione motus, et quietis, celeritatis, et tarditatis, et non ratione substantiae ab invicem distinguuntur.

~~~text
∀ x y, DifferentBodies(x,y) → DistinguishedByMotionRestOrSpeed(x,y) ∧
¬DistinguishedBySubstance(x,y)
~~~

### IIlem2

[Latin · p. 98](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#lem1827) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1304)

> Omnia corpora in quibusdam conveniunt.

~~~text
∀ x y, Body(x) ∧ Body(y) → Common(x,y)
~~~

### IIlem3

[Latin · p. 98](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#lem1832) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1308)

> Corpus motum, vel quiescens ad motum, vel quietem determinari debuit ab alio corpore, quod etiam ad motum, vel quietem determinatum fuit ab alio, et illud iterum ab alio, et sic in infinitum.

The statement repeats the determination by another body indefinitely. This formula expresses one repeatable step. Even if IIphys1 makes the step applicable to each new body, the formula by itself allows a cycle.

~~~text
∀ x, Body(x) ∧ (Moving(x) ∨ AtRest(x)) → (∃ y, Body(y) ∧ y ≠ x ∧
DeterminesMotionOrRest(y,x))
~~~

### IIlem4

[Latin · p. 100](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#lem1895) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1313)

> Si corporis, sive Individui, quod ex pluribus corporibus componitur, quaedam corpora segregentur, et simul totidem alia ejusdem naturae eorum loco succedant, retinebit Individuum suam naturam, uti antea, absque ulla ejus formae mutatione.

~~~text
∀ x, ReplacedByEquallyManyLikeParts(x) → RetainsNatureAndForm(x)
~~~

### IIlem5

[Latin · p. 100](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#lem1906) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1317)

> Si partes, Individuum componentes, majores, minoresve evadant, ea tamen proportione, ut omnes eandem, ut antea, ad invicem motus, et quietis rationem servent, retinebit itidem Individuum suam naturam, ut antea, absque ulla formae mutatione.

~~~text
∀ x, PartsResizedPreservingMotionRestRatio(x) → RetainsNatureAndForm(x)
~~~

### IIlem6

[Latin · p. 101](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#lem1914) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1322)

> Si corpora quaedam, Individuum componentia, motum, quem versus unam partem habent, aliam versus flectere cogantur, at ita ut motus suos continuare possint, atque invicem eadem \[eadam\], qua antea, ratione communicare, retinebit itidem individuum suam naturam, absque ulla formae mutatione.

~~~text
∀ x, PartsRedirectedPreservingCommunication(x) → RetainsNatureAndForm(x)
~~~

### IIlem7

[Latin · p. 101](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#lem1923) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1327)

> Retinet praeterea Individuum, sic compositum, suam naturam, sive id secundum totum moveatur, sive quiescat, sive versus hanc, sive versus illam partem moveatur, dummodo unaquaeque pars motum suum retineat, eumque, uti antea, reliquis communicet.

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

[Latin · p. 47](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit60) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem61) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1332)

> Substantia prior est natura suis affectionibus.

Selected references  [Id3](#id3) · [Id5](#id5)

Related tests  [SPN-001](texts/Spinoza.md#spn-001)

~~~text
∀ x y, Sub(x) ∧ ModeOf(y,x) → PriorByNature(x,y)
~~~

### Ip2

[Latin · p. 47](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit62) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem63) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1336)

> Duae substantiae, diversa attributa habentes, nihil inter se commune habent.

The formula reads “diversa attributa” as having no attribute in common. The demonstration appeals to the conception of each substance through itself. A difference in one attribute alone would be a weaker condition.

Selected references  [Id3](#id3)

Related tests  [SPN-002](texts/Spinoza.md#spn-002)

~~~text
∀ x y, Sub(x) ∧ Sub(y) ∧ DisjointAttrs(x,y) → ¬Common(x,y)
~~~

### Ip3

[Latin · p. 47](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit67) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem68) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1341)

> Quae res nihil commune inter se habent, earum una alterius causa esse non potest.

Selected references  [Ia5](#ia5) · [Ia4](#ia4)

Related tests  [SPN-003](texts/Spinoza.md#spn-003)

~~~text
∀ x y, ¬Common(x,y) → ¬Possible(Causes(x,y))
~~~

### Ip4

[Latin · p. 47](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit72) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem74) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1345)

> Duae, aut plures res distinctae, vel inter se distinguuntur ex diversitate attributorum substantiarum, vel ex diversitate earundem affectionum.

The demonstration speaks of distinct things outside the intellect. The guard restricts the comparison to things in the model, which also contains codes for kinds, quantities and other terms.

Selected references  [Ia1](#ia1) · [Id3](#id3) · [Id5](#id5) · [Id4](#id4)

Related tests  [SPN-004](texts/Spinoza.md#spn-004)

~~~text
∀ x y, Thing(x) ∧ Thing(y) ∧ x ≠ y → DiffByAttr(x,y) ∨ DiffByMode(x,y)
~~~

### Ip5

[Latin · p. 48](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit84) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem86) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1350)

> In rerum natura non possunt dari duae, aut plures substantiae ejusdem naturae, sive attributi.

Selected references  [Ip4](#ip4) · [Ip1](#ip1) · [Id3](#id3) · [Ia6](#ia6)

Related tests  [SPN-005](texts/Spinoza.md#spn-005) · [SPN-006](texts/Spinoza.md#spn-006) · [SPN-021](texts/Spinoza.md#spn-021) · [SPN-022](texts/Spinoza.md#spn-022) · [SPN-023](texts/Spinoza.md#spn-023)

~~~text
¬Possible(∃ x y a, Sub(x) ∧ Sub(y) ∧ x ≠ y ∧ Attr(x,a) ∧ Attr(y,a))
~~~

### Ip6

[Latin · p. 48](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit96) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem97) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1355)

> Una substantia non potest produci ab alia substantia.

Selected references  [Ip5](#ip5) · [Ip2](#ip2) · [Ip3](#ip3)

Related tests  [SPN-007](texts/Spinoza.md#spn-007) · [SPN-008](texts/Spinoza.md#spn-008)

~~~text
∀ x y, Sub(x) ∧ Sub(y) ∧ x ≠ y → ¬Possible(Produces(y,x))
~~~

**Target** · [Non-production of substances](../corpus/ethics/Bridges.lean#L13)

### Ip7

[Latin · p. 49](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit113) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem114) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1360)

> Ad naturam substantiae pertinet existere.

Selected references  [Ip6](#ip6) · [Id1](#id1)

Related tests  [SPN-009](texts/Spinoza.md#spn-009) · [SPN-010](texts/Spinoza.md#spn-010)

~~~text
∀ x, Sub(x) → EssenceEntailsBeing(x)
~~~

### Ip8

[Latin · p. 49](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit119) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem120) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1364)

> Omnis substantia est necessario infinita.

Selected references  [Ip5](#ip5) · [Ip7](#ip7) · [Id2](#id2)

Related tests  [SPN-011](texts/Spinoza.md#spn-011)

~~~text
∀ x, Sub(x) → Necessary(Infinite(x))
~~~

### Ip9

[Latin · p. 51](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit216) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem217) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1368)

> Quo plus realitatis, aut esse unaquaeque res habet, eo plura attributa ipsi competunt.

Selected references  [Id4](#id4)

Related tests  [SPN-012](texts/Spinoza.md#spn-012)

~~~text
∀ x y, MoreReality(x,y) → MoreAttributes(x,y)
~~~

### Ip10

[Latin · p. 51](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit219) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem220) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1372)

> Unumquodque unius substantiae attributum per se concipi debet.

Selected references  [Id4](#id4) · [Id3](#id3)

Related tests  [SPN-013](texts/Spinoza.md#spn-013)

~~~text
∀ x a, Sub(x) ∧ Attr(x,a) → Necessary(ConceivedThroughSelf(a))
~~~

### Ip11

[Latin · p. 52](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit248) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem250) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1377)

> Deus, sive substantia constans infinitis attributis, quorum unumquodque aeternam, et infinitam essentiam exprimit, necessario existit.

Selected references  [Ia7](#ia7) · [Ip7](#ip7) · [Id6](#id6) · [Ip2](#ip2) · [Ia1](#ia1)

Related tests  [SPN-014](texts/Spinoza.md#spn-014)

~~~text
Necessary(Exists(God))
~~~

### Ip12

[Latin · p. 55](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit341) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem343) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1381)

> Nullum substantiae attributum potest vere concipi, ex quo sequatur, substantiam posse dividi.

Selected references  [Ip8](#ip8) · [Ip6](#ip6) · [Ip5](#ip5) · [Ip2](#ip2) · [Id4](#id4) · [Ip10](#ip10) · [Ip7](#ip7)

Related tests  [SPN-015](texts/Spinoza.md#spn-015)

~~~text
∀ x a, Sub(x) ∧ Attr(x,a) → ¬TrulyConceivable(EntailsDivisibility(a,x))
~~~

### Ip13

[Latin · p. 55](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit358) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem359) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1386)

> Substantia absolute infinita est indivisibilis.

Selected references  [Ip5](#ip5) · [Ip11](#ip11)

Related tests  [SPN-016](texts/Spinoza.md#spn-016)

~~~text
∀ x, Sub(x) ∧ AbsolutelyInfinite(x) → Indivisible(x)
~~~

### Ip14

[Latin · p. 56](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit375) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem376) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1390)

> Praeter Deum nulla dari, neque concipi potest substantia.

The demonstration considers another substance that exists and then one that can be conceived. It says that a substance conceived would have to be conceived as existing. The second proof below gives this transition its own premise.

Selected references  [Id6](#id6) · [Ip11](#ip11) · [Ip5](#ip5)

Related tests  [SPN-017](texts/Spinoza.md#spn-017) · [SPN-018](texts/Spinoza.md#spn-018)

~~~text
∀ x, Sub(x) ∧ (Exists(x) ∨ Conceivable(x)) → x = God
~~~

**Target** · [Uniqueness from unrestricted coverage](../corpus/ethics/Bridges.lean#L31)

**Target** · [Existence and conceivability treated separately](../corpus/ethics/Bridges.lean#L47)

**Countermodel** · [Infinitely many attributes with one omitted](../corpus/ethics/Models.lean#L41)

### Ip15

[Latin · p. 56](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit394) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem395) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1395)

> Quicquid est, in Deo est, et nihil sine Deo esse, neque concipi potest.

Selected references  [Ip14](#ip14) · [Id3](#id3) · [Id5](#id5) · [Ia1](#ia1)

Related tests  [SPN-019](texts/Spinoza.md#spn-019) · [SPN-020](texts/Spinoza.md#spn-020) · [SPN-024](texts/Spinoza.md#spn-024)

~~~text
∀ x, (Exists(x) → In(x,God)) ∧ ¬Possible(BeingWithout(x,God) ∨ ConceivedWithout(x,God))
~~~

### Ip16

[Latin · p. 60](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit542) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem544) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1401)

> Ex necessitate divinae naturae, infinita infinitis modis (hoc est, omnia, quae sub intellectum infinitum cadere possunt) sequi debent.

Selected references  [Id6](#id6)

Related tests  [SPN-025](texts/Spinoza.md#spn-025) · [SPN-026](texts/Spinoza.md#spn-026)

~~~text
∀ x, WithinInfiniteIntellect(x) → Necessary(FollowsFromNature(x,God))
~~~

### Ip17

[Latin · p. 61](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit563) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem564) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1406)

> Deus ex solis suae naturae legibus, et a nemine coactus agit.

Selected references  [Ip16](#ip16) · [Ip15](#ip15)

Related tests  [SPN-027](texts/Spinoza.md#spn-027)

~~~text
ActsFromOwnLawsAlone(God) ∧ ¬(∃ x, Compels(x,God))
~~~

### Ip18

[Latin · p. 63](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit665) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem668) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1411)

> Deus est omnium rerum causa immanens, non vero transiens.

Selected references  [Ip15](#ip15) · [Ip16](#ip16) · [Ip14](#ip14) · [Id3](#id3)

Related tests  [SPN-028](texts/Spinoza.md#spn-028)

~~~text
∀ x, Exists(x) → ImmanentCause(God,x) ∧ ¬TransientCause(God,x)
~~~

### Ip19

[Latin · p. 64](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit676) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem677) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1416)

> Deus, sive omnia Dei attributa sunt aeterna.

The eternity of God is stated once. The universal quantifier covers each attribute of God.

Selected references  [Id6](#id6) · [Ip11](#ip11) · [Ip7](#ip7) · [Id8](#id8) · [Id4](#id4)

Related tests  [SPN-029](texts/Spinoza.md#spn-029)

~~~text
Eternal(God) ∧ (∀ a, Attr(God,a) → Eternal(a))
~~~

### Ip20

[Latin · p. 64](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit695) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem696) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1421)

> Dei existentia, ejusque essentia unum et idem sunt.

Selected references  [Ip19](#ip19) · [Id8](#id8) · [Id4](#id4)

Related tests  [SPN-030](texts/Spinoza.md#spn-030)

~~~text
ExistenceOf(God) = EssenceOf(God)
~~~

### Ip21

[Latin · p. 65](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit712) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem715) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1425)

> Omnia, quae ex absoluta natura alicujus attributi Dei sequuntur, semper, et infinita existere debuerunt, sive per idem attributum aeterna, et infinita sunt.

Selected references  [Ip11](#ip11) · [Id2](#id2) · [Ip20](#ip20)

Related tests  [SPN-031](texts/Spinoza.md#spn-031)

~~~text
∀ a x, Attr(God,a) ∧ FollowsAbsolutely(x,a) → EternalThrough(x,a) ∧ InfiniteThrough(x,a)
~~~

### Ip22

[Latin · p. 66](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit758) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem761) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1430)

> Quicquid ex aliquo Dei attributo, quatenus modificatum est tali modificatione, quae et necessario, et infinita per idem existit, sequitur, debet quoque et necessario, et infinitum existere.

Selected references  [Ip21](#ip21)

Related tests  [SPN-032](texts/Spinoza.md#spn-032)

~~~text
∀ a m x, Attr(God,a) ∧ ModifiedBy(a,m) ∧ NecessaryInfiniteVia(m,a) ∧
FollowsViaModification(x,a,m) → NecessaryInfiniteVia(x,a)
~~~

### Ip23

[Latin · p. 66](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit764) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem768) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1436)

> Omnis modus, qui et necessario, et infinitus existit, necessario sequi debuit, vel ex absoluta natura alicujus attributi Dei, vel ex aliquo attributo modificato modificatione, quae et necessario, et infinita existit.

The second route refers to the attribute as modified by a modification which exists necessarily and infinitely. This repeats the relation to the attribute used in Ip22.

Selected references  [Id5](#id5) · [Ip15](#ip15) · [Id8](#id8) · [Id6](#id6) · [Ip19](#ip19) · [Ip21](#ip21) · [Ip22](#ip22)

Related tests  [SPN-033](texts/Spinoza.md#spn-033)

~~~text
∀ x, Mode(x) ∧ NecessaryInfinite(x) → Necessary(∃ a, Attr(God,a) ∧
(FollowsAbsolutely(x,a) ∨ (∃ m, ModifiedBy(a,m) ∧ NecessaryInfiniteVia(m,a) ∧
FollowsViaModification(x,a,m))))
~~~

### Ip24

[Latin · p. 67](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit784) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem785) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1443)

> Rerum a Deo productarum essentia non involvit existentiam.

Selected references  [Id1](#id1)

Related tests  [SPN-034](texts/Spinoza.md#spn-034)

~~~text
∀ x, Produces(God,x) → ¬EssenceEntailsBeing(x)
~~~

### Ip25

[Latin · p. 67](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit798) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem799) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1447)

> Deus non tantum est causa efficiens rerum existentiae, sed etiam essentiae.

Selected references  [Ia4](#ia4) · [Ip15](#ip15)

Related tests  [SPN-035](texts/Spinoza.md#spn-035) · [SPN-036](texts/Spinoza.md#spn-036)

~~~text
∀ x, Thing(x) → Efficient(God,ExistenceOf(x)) ∧ Efficient(God,EssenceOf(x))
~~~

### Ip26

[Latin · p. 68](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit814) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem817) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1452)

> Res, quae ad aliquid operandum determinata est, a Deo necessario sic fuit determinata; et, quae a Deo non est determinata, non potest se ipsam ad operandum determinare.

Selected references  [Ip25](#ip25) · [Ip16](#ip16)

Related tests  [SPN-037](texts/Spinoza.md#spn-037)

~~~text
∀ x a, (DeterminedTo(x,a) → Necessary(Determines(God,x,a))) ∧ (¬Determines(God,x,a) →
¬Possible(Determines(x,x,a)))
~~~

### Ip27

[Latin · p. 68](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit826) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem828) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1458)

> Res, quae a Deo ad aliquid operandum determinata est, se ipsam indeterminatam reddere non potest.

Selected references  [Ia3](#ia3)

Related tests  [SPN-038](texts/Spinoza.md#spn-038)

~~~text
∀ x a, Determines(God,x,a) → ¬Possible(SelfUndoesDetermination(x,a))
~~~

### Ip28

[Latin · p. 69](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit831) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem839) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1463)

> Quodcunque singulare, sive quaevis res, quae finita est, et determinatam habet existentiam, non potest existere, nec ad operandum determinari, nisi ad existendum, et operandum determinetur ab alia causa, quae etiam finita est, et determinatam habet existentiam: et rursus haec causa non potest etiam existere, neque ad operandum determinari, nisi ab alia, quae etiam finita est, et determinatam habet existentiam, determinatur ad existendum, et operandum, et sic in infinitum.

The determining cause again has finite, determinate existence, so the condition applies afresh. This is a local predecessor requirement. A proof that all the successive causes are distinct would require additional premises.

Selected references  [Ip26](#ip26) · [Ip24](#ip24) · [Ip21](#ip21) · [Ia1](#ia1) · [Id3](#id3) · [Id5](#id5) · [Ip25](#ip25) · [Ip22](#ip22)

Related tests  [SPN-039](texts/Spinoza.md#spn-039) · [SPN-040](texts/Spinoza.md#spn-040) · [SPN-041](texts/Spinoza.md#spn-041)

~~~text
∀ x, FiniteDeterminate(x) ∧ (Exists(x) ∨ DeterminedToAct(x)) → (∃ y, y ≠ x ∧
FiniteDeterminate(y) ∧ Exists(y) ∧ DeterminesBeingAndAction(y,x))
~~~

### Ip29

[Latin · p. 70](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit880) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem882) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1469)

> In rerum natura nullum datur contingens, sed omnia ex necessitate divinae naturae determinata sunt ad certo modo existendum, et operandum.

Selected references  [Ip15](#ip15) · [Ip11](#ip11) · [Ip16](#ip16) · [Ip21](#ip21) · [Ip27](#ip27) · [Ip24](#ip24) · [Ip26](#ip26)

Related tests  [SPN-042](texts/Spinoza.md#spn-042)

~~~text
∀ x, Thing(x) → ¬Contingent(x) ∧ DeterminedByDivineNecessity(x)
~~~

### Ip30

[Latin · p. 71](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit916) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem918) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1474)

> Intellectus actu finitus, aut actu infinitus Dei attributa, Deique affectiones comprehendere debet, et nihil aliud.

Selected references  [Ia6](#ia6) · [Ip14](#ip14) · [Ip15](#ip15)

Related tests  [SPN-043](texts/Spinoza.md#spn-043)

~~~text
∀ i x, ActualIntellect(i) → ComprehendsDivineAttributesAndModes(i) ∧ (Understands(i,x) →
Attr(God,x) ∨ ModeOf(x,God))
~~~

### Ip31

[Latin · p. 71](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit928) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem933) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1480)

> Intellectus actu, sive is finitus sit, sive infinitus, ut et voluntas, cupiditas, amor etc. Naturam naturatam, non vero ad naturantem referri debent.

Selected references  [Id5](#id5) · [Ip15](#ip15) · [Id6](#id6) · [Ip29](#ip29)

Related tests  [SPN-044](texts/Spinoza.md#spn-044)

~~~text
∀ x, (ActualIntellect(x) ∨ Will(x) ∨ IsDesire(x) ∨ Love(x)) → NaturaNaturata(x) ∧
¬NaturaNaturans(x)
~~~

### Ip32

[Latin · p. 72](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit951) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem952) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1485)

> Voluntas non potest vocari causa libera, sed tantum necessaria.

Selected references  [Ip28](#ip28) · [Ip23](#ip23) · [Id7](#id7)

Related tests  [SPN-045](texts/Spinoza.md#spn-045)

~~~text
∀ x, Will(x) → ¬FreeCause(x) ∧ NecessaryCause(x)
~~~

### Ip33

[Latin · p. 73](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit984) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem985) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1489)

> Res nullo alio modo, neque alio ordine a Deo produci potuerunt, quam productae sunt.

Selected references  [Ip16](#ip16) · [Ip29](#ip29) · [Ip11](#ip11) · [Ip14](#ip14)

Related tests  [SPN-046](texts/Spinoza.md#spn-046) · [SPN-047](texts/Spinoza.md#spn-047)

~~~text
¬Possible(OtherProductionByGod ∨ OtherOrderOfProduction)
~~~

### Ip34

[Latin · p. 76](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1110) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1113) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1494)

> Dei potentia est ipsa ipsius essentia.

Selected references  [Ip11](#ip11) · [Ip16](#ip16)

Related tests  [SPN-048](texts/Spinoza.md#spn-048)

~~~text
PowerOf(God) = EssenceOf(God)
~~~

### Ip35

[Latin · p. 77](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1118) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1119) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1498)

> Quicquid concipimus in Dei potestate esse, id necessario est.

Selected references  [Ip34](#ip34)

Related tests  [SPN-049](texts/Spinoza.md#spn-049)

~~~text
∀ x, ConceivedInDivinePower(x) → Necessary(Exists(x))
~~~

### Ip36

[Latin · p. 77](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1123) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1124) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1503)

> Nihil existit, ex cujus natura aliquis effectus non sequatur.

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

[Latin · p. 86](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1450) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1451) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1507)

> Cogitatio attributum Dei est, sive Deus est res cogitans.

Selected references  [Ip25](#ip25) · [Id5](#id5) · [Id6](#id6)

Related tests  [SPN-053](texts/Spinoza.md#spn-053)

~~~text
Attr(God,Thought)
~~~

### IIp2

[Latin · p. 86](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1468) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1471) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1511)

> Extensio attributum Dei est, sive Deus est res extensa.

Selected references  [IIp1](#iip1)

Related tests  [SPN-054](texts/Spinoza.md#spn-054)

~~~text
Attr(God,Extension)
~~~

### IIp3

[Latin · p. 87](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1473) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1475) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1515)

> In Deo datur necessario idea, tam ejus essentiae, quam omnium, quae ex ipsius essentia necessario sequuntur.

Selected references  [IIp1](#iip1) · [Ip16](#ip16) · [Ip35](#ip35) · [Ip15](#ip15)

~~~text
Necessary(∃ i, IdeaInGod(i) ∧ Represents(i,EssenceOf(God)) ∧ (∀ x,
NecessaryConsequenceOfGod(x) → Represents(i,x)))
~~~

### IIp4

[Latin · p. 88](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1509) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1510) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1521)

> Idea Dei, ex qua infinita infinitis modis sequuntur, unica tantum esse potest.

The formula reads “unica tantum” as at most one. IIp3 supplies a separate claim about existence.

Selected references  [Ip30](#ip30) · [Ip14](#ip14)

~~~text
∀ i j, InfiniteIdeaOfGod(i) ∧ InfiniteIdeaOfGod(j) → i = j
~~~

### IIp5

[Latin · p. 88](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1516) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1521) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1525)

> Esse formale idearum Deum, quatenus tantum, ut res cogitans, consideratur, pro causa agnoscit, et non, quatenus alio attributo explicatur. Hoc est, tam Dei attributorum, quam rerum singularium ideae non ipsa ideata, sive res perceptas pro causa efficiente agnoscunt, sed ipsum Deum, quatenus est res cogitans.

Selected references  [IIp3](#iip3) · [Ip25](#ip25) · [Ip10](#ip10) · [Ia4](#ia4)

~~~text
∀ i a, Idea(i) → FormalCauseUnder(i,God,Thought) ∧ (FormalCauseUnder(i,God,a) → a =
Thought) ∧ ¬Efficient(ObjectOf(i),FormalBeing(i))
~~~

### IIp6

[Latin · p. 89](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1538) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1541) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1531)

> Cujuscunque attributi modi Deum, quatenus tantum sub illo attributo, cujus modi sunt, et non, quatenus sub ullo alio consideratur, pro causa habent.

Selected references  [Ip10](#ip10) · [Ia4](#ia4)

Related tests  [SPN-055](texts/Spinoza.md#spn-055)

~~~text
∀ x a b, ModeUnder(x,a) → FormalCauseUnder(x,God,a) ∧ (FormalCauseUnder(x,God,b) → b =
a)
~~~

### IIp7

[Latin · p. 89](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1553) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1554) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1536)

> Ordo, et connexio idearum idem est, ac ordo et connexio rerum.

Selected references  [Ia4](#ia4)

Related tests  [SPN-056](texts/Spinoza.md#spn-056) · [SPN-057](texts/Spinoza.md#spn-057)

~~~text
OrderAndConnection(Ideas) = OrderAndConnection(Things)
~~~

**Target** · [From causal dependence to identity of orders](../corpus/ethics/Bridges.lean#L64)

**Countermodel** · [A dependence with no corresponding causal edge](../corpus/ethics/Models.lean#L83)

### IIp8

[Latin · p. 90](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1593) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1598) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1540)

> Ideae rerum singularium, sive modorum non existentium ita debent comprehendi in Dei infinita idea, ac rerum singularium, sive modorum essentiae formales in Dei attributis continentur.

Selected references  [IIp7](#iip7)

~~~text
∀ x, Singular(x) ∧ ¬Exists(x) →
ContainmentCorresponds(IdeaOf(x),InfiniteIdea,FormalEssence(x),DivineAttributes)
~~~

### IIp9

[Latin · p. 91](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1624) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1630) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1546)

> Idea rei singularis, actu existentis, Deum pro causa habet, non quatenus infinitus est, sed quatenus alia rei singularis actu existentis idea affectus consideratur, cujus etiam Deus est causa, quatenus alia tertia affectus est, et sic in infinitum.

Selected references  [IIp8](#iip8) · [IIp6](#iip6) · [Ip28](#ip28) · [IIp7](#iip7)

~~~text
∀ x, Singular(x) ∧ Exists(x) → RegressOfIdeaCauses(IdeaOf(x)) ∧ (∃ y, Singular(y) ∧
Exists(y) ∧ OtherDeterminingIdea(IdeaOf(y),IdeaOf(x)) ∧
CauseAsModified(God,IdeaOf(x),IdeaOf(y)))
~~~

### IIp10

[Latin · p. 92](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1655) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1657) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1553)

> Ad essentiam hominis non pertinet esse substantiae, sive substantia formam hominis non constituit.

Selected references  [Ip7](#ip7) · [IId2](#iid2) · [IIa1](#iia1)

Related tests  [SPN-058](texts/Spinoza.md#spn-058) · [SPN-059](texts/Spinoza.md#spn-059)

~~~text
∀ x, Human(x) → ¬SubstantialBeingEssentialTo(x)
~~~

### IIp11

[Latin · p. 94](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1712) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1714) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1557)

> Primum, quod actuale Mentis humanae esse constituit, nihil aliud est, quam idea rei alicujus singularis actu existenti.

Selected references  [IIp10](#iip10) · [IIa2](#iia2) · [IIa3](#iia3) · [IIp8](#iip8) · [Ip21](#ip21) · [Ip22](#ip22) · [IIa1](#iia1)

Related tests  [SPN-060](texts/Spinoza.md#spn-060)

~~~text
∀ m, HumanMind(m) → (∃ x, Singular(x) ∧ Exists(x) ∧ FirstConstituent(m) = IdeaOf(x))
~~~

### IIp12

[Latin · p. 95](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1745) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1751) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1562)

> Quicquid in objecto ideae, humanam Mentem constituentis, contingit, id ab humana Mente debet percipi, sive ejus rei dabitur in Mente necessario idea: hoc est, si objectum ideae, humanam Mentem constituentis, sit corpus, nihil in eo corpore poterit contingere, quod a Mente non percipiatur.

Selected references  [IIp9](#iip9) · [IIp11](#iip11)

~~~text
∀ m e, HumanMind(m) ∧ HappensIn(e,ObjectOf(m)) → Necessary(Perceives(m,e))
~~~

### IIp13

[Latin · p. 96](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1764) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1766) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1567)

> Objectum ideae, humanam Mentem constituentis, est Corpus, sive certus extensionis modus actu existens, et nihil aliud.

Selected references  [IIp9](#iip9) · [IIp11](#iip11) · [IIa4](#iia4) · [Ip36](#ip36) · [IIp12](#iip12) · [IIa5](#iia5)

Related tests  [SPN-061](texts/Spinoza.md#spn-061)

~~~text
∀ m, HumanMind(m) → ObjectOf(m) = BodyOf(m) ∧ Exists(BodyOf(m)) ∧
ModeUnder(BodyOf(m),Extension)
~~~

### IIp14

[Latin · p. 103](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1971) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1973) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1572)

> Mens humana apta est ad plurima percipiendum, et eo aptior, quo ejus Corpus pluribus modis disponi potest.

Selected references  [IIp12](#iip12) · [IIp13](#iip13) · [IIpost3](#iipost3) · [IIpost6](#iipost6)

~~~text
∀ m n, HumanMind(m) → ManyPerceptionsPossible(m) ∧ (HumanMind(n) ∧
MoreDispositions(BodyOf(m),BodyOf(n)) → GreaterPerceptiveCapacity(m,n))
~~~

### IIp15

[Latin · p. 103](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1981) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1983) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1578)

> Idea, quae esse formale humanae Mentis constituit, non est simplex, sed ex plurimis ideis composita.

Selected references  [IIp13](#iip13) · [IIp8](#iip8) · [IIp7](#iip7) · [IIpost1](#iipost1)

~~~text
∀ m, HumanMind(m) → ¬Simple(m) ∧ ComposedOfManyIdeas(m)
~~~

### IIp16

[Latin · p. 103](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit1991) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem1996) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1583)

> Idea cujuscunque modi, quo Corpus humanum a corporibus externis afficitur, involvere debet naturam Corporis humani, et simul naturam corporis externi.

The physical axiom in the demonstration ranges over bodies generally. The conclusion here concerns the human body and the external body affecting it.

Selected references  [Ia4](#ia4) · [IIp13](#iip13) · [IIphys3](#iiphys3)

Related tests  [SPN-062](texts/Spinoza.md#spn-062)

~~~text
∀ e b x, HumanBody(b) ∧ ExternalAffection(e,b,x) → Involves(IdeaOf(e),NatureOf(b)) ∧
Involves(IdeaOf(e),NatureOf(x))
~~~

### IIp17

[Latin · p. 104](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2010) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2015) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1589)

> Si humanum Corpus affectum est modo, qui naturam Corporis alicujus externi involvit, Mens humana idem corpus externum, ut actu existens, vel ut sibi praesens, contemplabitur, donec Corpus afficiatur affectu, qui ejusdem corporis existentiam, vel praesentiam secludat.

Selected references  [IIp12](#iip12) · [IIp16](#iip16)

~~~text
∀ m e x, HumanMind(m) ∧ ExternalAffection(e,BodyOf(m),x) →
PresentedUntilExclusion(m,x,e)
~~~

### IIp18

[Latin · p. 106](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2083) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2086) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1594)

> Si corpus humanum a duobus, vel pluribus corporibus simul affectum fuerit semel, ubi Mens postea eorum aliquod imaginabitur, statim et aliorum recordabitur.

For two bodies encountered together the later image can be of either. Both directions of recall are explicit, so the formula needs no symmetry assumption about the order in which the original encounter was recorded.

Selected references  [IIp17](#iip17)

Related tests  [SPN-063](texts/Spinoza.md#spn-063)

~~~text
∀ m x y, HumanMind(m) ∧ x ≠ y ∧ OnceAffectedTogether(BodyOf(m),x,y) →
(LaterImagines(m,x) → ImmediatelyRecalls(m,y)) ∧ (LaterImagines(m,y) →
ImmediatelyRecalls(m,x))
~~~

### IIp19

[Latin · p. 107](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2128) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2132) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1600)

> Mens humana ipsum humanum Corpus non cognoscit, nec ipsum existere scit, nisi per ideas affectionum, quibus Corpus afficitur.

Selected references  [IIp13](#iip13) · [IIp9](#iip9) · [IIp7](#iip7) · [IIp11](#iip11) · [IIp12](#iip12) · [IIp16](#iip16) · [IIp17](#iip17) · [IIpost4](#iipost4)

~~~text
∀ m, HumanMind(m) ∧ (Knows(m,BodyOf(m)) ∨ KnowsExistence(m,BodyOf(m))) →
ViaAffectionIdeas(m,BodyOf(m))
~~~

### IIp20

[Latin · p. 108](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2152) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2155) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1605)

> Mentis humanae datur etiam in Deo idea, sive cognitio, quae in Deo eodem modo sequitur, et ad Deum eodem modo refertur, ac idea sive cognitio corporis humani.

Selected references  [IIp1](#iip1) · [IIp3](#iip3) · [IIp11](#iip11) · [IIp9](#iip9) · [IIp7](#iip7)

~~~text
∀ m, HumanMind(m) → IdeaInGod(IdeaOf(m)) ∧
SameDerivationInGod(IdeaOf(m),IdeaOf(BodyOf(m)))
~~~

### IIp21

[Latin · p. 109](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2167) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2168) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1610)

> Haec Mentis idea eodem modo unita est Menti, ac ipsa Mens unita est Corpori.

Selected references  [IIp12](#iip12) · [IIp13](#iip13)

~~~text
∀ m, HumanMind(m) → SameUnion(IdeaOf(m),m,m,BodyOf(m))
~~~

### IIp22

[Latin · p. 109](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2188) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2189) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1615)

> Mens humana non tantum Corporis affectiones, sed etiam harum affectionum ideas percipit.

Selected references  [IIp12](#iip12) · [IIp11](#iip11) · [IIp21](#iip21) · [IIp20](#iip20)

~~~text
∀ m e, HumanMind(m) ∧ BodilyAffectionOf(e,m) → Perceives(m,e) ∧ Perceives(m,IdeaOf(e))
~~~

### IIp23

[Latin · p. 110](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2202) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2203) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1620)

> Mens se ipsam non cognoscit, nisi quatenus Corporis affectionum ideas percipit.

Selected references  [IIp20](#iip20) · [IIp19](#iip19) · [IIp11](#iip11) · [IIp16](#iip16) · [IIp13](#iip13) · [IIp22](#iip22)

Related tests  [SPN-064](texts/Spinoza.md#spn-064)

~~~text
∀ m, HumanMind(m) ∧ Knows(m,m) → PerceivesIdeasOfBodilyAffections(m)
~~~

### IIp24

[Latin · p. 110](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2221) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2223) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1625)

> Mens humana partium, Corpus humanum componentium, adaequatam cognitionem non involvit.

Selected references  [IIp3](#iip3) · [IIp9](#iip9) · [IIp7](#iip7) · [IIp13](#iip13) · [IIp11](#iip11) · [IIind1](#iiind1) · [IIpost1](#iipost1) · [IIlem4](#iilem4) · [IIphys3](#iiphys3)

~~~text
∀ m x, HumanMind(m) ∧ Component(x,BodyOf(m)) → ¬AdequateKnowledge(m,x)
~~~

### IIp25

[Latin · p. 111](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2248) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2250) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1630)

> Idea cujuscunque affectionis Corporis humani adaequatam corporis externi cognitionem non involvit.

The idea in question belongs to an affection of the human body. The conclusion concerns what it involves about the external body.

Selected references  [IIp16](#iip16) · [IIp9](#iip9) · [IIp7](#iip7)

~~~text
∀ e b x, HumanBody(b) ∧ ExternalAffection(e,b,x) →
¬InvolvesAdequateKnowledge(IdeaOf(e),x)
~~~

### IIp26

[Latin · p. 112](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2263) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2265) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1635)

> Mens humana nullum corpus externum, ut actu existens, percipit, nisi per ideas affectionum sui Corporis.

Selected references  [IIp7](#iip7) · [IIp13](#iip13) · [IIp16](#iip16)

~~~text
∀ m x, HumanMind(m) ∧ PerceivesExternalAsExisting(m,x) → ViaAffectionIdeas(m,x)
~~~

### IIp27

[Latin · p. 112](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2283) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2285) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1640)

> Idea cujuscunque affectionis Corporis humani adaequatam ipsius humani Corporis cognitionem non involvit.

Selected references  [IIp16](#iip16) · [IIp25](#iip25)

~~~text
∀ b e, HumanBody(b) ∧ AffectionOf(e,b) → ¬InvolvesAdequateKnowledge(IdeaOf(e),b)
~~~

### IIp28

[Latin · p. 113](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2294) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2296) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1645)

> Ideae affectionum Corporis humani, quatenus ad humanam Mentem tantum referuntur, non sunt clarae, et distinctae, sed confusae.

Selected references  [IIp16](#iip16) · [IIp24](#iip24) · [IIp25](#iip25) · [IIpost3](#iipost3)

~~~text
∀ m e, HumanMind(m) ∧ BodilyAffectionOf(e,m) → ConfusedInIsolation(IdeaOf(e),m)
~~~

### IIp29

[Latin · p. 113](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2317) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2319) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1650)

> Idea ideae cujuscunque affectionis Corporis humani adaequatam humanae Mentis cognitionem non involvit.

Selected references  [IIp27](#iip27) · [IIp13](#iip13) · [Ia6](#ia6)

~~~text
∀ m e, HumanMind(m) ∧ BodilyAffectionOf(e,m) →
¬InvolvesAdequateKnowledge(IdeaOf(IdeaOf(e)),m)
~~~

### IIp30

[Latin · p. 114](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2353) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2355) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1655)

> Nos de duratione nostri Corporis nullam, nisi admodum inadaequatam cognitionem habere possumus.

Selected references  [IIa1](#iia1) · [Ip21](#ip21) · [Ip28](#ip28) · [IIp9](#iip9) · [IIp11](#iip11)

~~~text
∀ m, HumanMind(m) → OnlyInadequateKnowledge(m,DurationOf(BodyOf(m)))
~~~

### IIp31

[Latin · p. 115](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2373) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2375) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1660)

> Nos de duratione rerum singularium, quae extra nos sunt, nullam, nisi admodum inadaequatam cognitionem habere possumus.

Selected references  [Ip28](#ip28) · [IIp30](#iip30)

~~~text
∀ m x, HumanMind(m) ∧ ExternalSingular(x,m) → OnlyInadequateKnowledge(m,DurationOf(x))
~~~

### IIp32

[Latin · p. 116](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#116) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2395) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1665)

> Omnes ideae, quatenus ad Deum referuntur, verae sunt.

Page 116 prints “Propositio xXXii.” just above the linked demonstration. The qualification “quatenus ad Deum referuntur” concerns the idea as referred to God. The term AsReferredToGod records this aspect without requiring a second idea. Spinoza invokes the corollary of IIp7 for agreement and Ia6 for truth. The two tests below examine the step from agreement to truth.

Selected references  [IIp7](#iip7) · [Ia6](#ia6)

~~~text
∀ i, Idea(i) → TrueIdea(AsReferredToGod(i))
~~~

**Target** · [Agreement of ideas referred to God and the step to truth](../corpus/ethics/Bridges.lean#L83)

**Countermodel** · [What the one-way reading of Ia6 allows](../corpus/ethics/Models.lean#L117)

### IIp33

[Latin · p. 116](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2399) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2400) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1669)

> Nihil in ideis positivum est, propter quod falsae dicuntur.

Selected references  [IIp32](#iip32) · [Ip15](#ip15)

~~~text
∀ i, Idea(i) → ¬(∃ x, PositiveIn(x,i) ∧ GroundOfFalsity(x,i))
~~~

### IIp34

[Latin · p. 116](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2407) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2408) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1674)

> Omnis idea, quae in nobis est absoluta, sive adaequata, et perfecta, vera est.

Selected references  [IIp11](#iip11) · [IIp32](#iip32)

Related tests  [SPN-065](texts/Spinoza.md#spn-065)

~~~text
∀ m i, HumanMind(m) ∧ AdequateIn(i,m) → TrueIdea(i)
~~~

### IIp35

[Latin · p. 116](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2415) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2419) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1678)

> Falsitas consistit in cognitionis privatione, quam ideae inadaequatae, sive mutilatae, et confusae involvunt.

Selected references  [IIp33](#iip33)

Related tests  [SPN-066](texts/Spinoza.md#spn-066) · [SPN-067](texts/Spinoza.md#spn-067)

~~~text
∀ i, Idea(i) → (FalseIdea(i) ↔ InadequateWithPrivation(i))
~~~

### IIp36

[Latin · p. 117](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2450) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2454) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1682)

> Ideae inadaequatae, et confusae eadem necessitate consequuntur, ac adaequatae, sive clarae, ac distinctae ideae.

Selected references  [Ip15](#ip15) · [IIp32](#iip32) · [IIp7](#iip7) · [IIp24](#iip24) · [IIp28](#iip28) · [IIp6](#iip6)

~~~text
∀ i j, InadequateIdea(i) ∧ AdequateIdea(j) → SameNecessity(i,j)
~~~

### IIp37

[Latin · p. 118](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2462) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2465) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1687)

> Id, quod omnibus commune (de his vide supra Lemma 2), quodque aeque in parte, ac in toto est, nullius rei singularis essentiam constituit.

Selected references  [IId2](#iid2)

~~~text
∀ x y, CommonToAll(x) ∧ EquallyInPartAndWhole(x) ∧ Singular(y) →
¬ConstitutesEssence(x,y)
~~~

### IIp38

[Latin · p. 118](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2471) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2473) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1692)

> Illa, quae omnibus communia, quaeque aeque in parte, ac in toto sunt, non possunt concipi, nisi adaequate.

Selected references  [IIp7](#iip7) · [IIp16](#iip16) · [IIp25](#iip25) · [IIp27](#iip27) · [IIp12](#iip12) · [IIp13](#iip13) · [IIp11](#iip11)

~~~text
∀ x, CommonToAll(x) ∧ EquallyInPartAndWhole(x) → OnlyConceivableAdequately(x)
~~~

### IIp39

[Latin · p. 119](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2494) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2498) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1697)

> Id, quod Corpori humano, et quibusdam corporibus externis, a quibus Corpus humanum affici solet, commune est et, proprium, quodque in cujuscunque horum parte aeque, ac in toto est, ejus etiam idea erit in Mente adaequata.

Selected references  [IIp7](#iip7) · [IIp16](#iip16) · [IIp13](#iip13) · [IIp11](#iip11)

~~~text
∀ x m, SharedPeculiarityOfHabitualBodies(x,m) ∧ EquallyThroughoutThoseBodies(x,m) →
AdequateIn(IdeaOf(x),m)
~~~

### IIp40

[Latin · p. 120](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2519) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2521) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1702)

> Quaecumque ideae in Mente sequuntur ex ideis, quae in ipsa sunt adaequatae, sunt etiam adaequatae.

Selected references  [IIp11](#iip11)

Related tests  [SPN-068](texts/Spinoza.md#spn-068)

~~~text
∀ i m, FollowsFromAdequateIdeas(i,m) → AdequateIn(i,m)
~~~

**Consequence** · [Truth of a consequence of adequate ideas](../corpus/ethics/Bridges.lean#L95)

### IIp41

[Latin · p. 122](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2625) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2629) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1706)

> Cognitio primi generis unica est falsitatis causa, secundi autem, et tertii est necessario vera.

Selected references  [IIp35](#iip35) · [IIp34](#iip34) · [IIp40](#iip40)

Related tests  [SPN-069](texts/Spinoza.md#spn-069)

~~~text
∀ k, (GroundsError(k) → FirstKind(k)) ∧ ((SecondKind(k) ∨ ThirdKind(k)) →
Necessary(TrueCognition(k)))
~~~

### IIp42

[Latin · p. 123](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2636) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2638) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1711)

> Secundi, et tertii, et non primi generis cognitio docet nos verum a falso distinguere.

The statement names the second, third and first kinds. The formula treats the first explicitly, leaving open the classification of any further codes in the domain.

Selected references  [IIp40](#iip40)

~~~text
∀ k, KindOfKnowledge(k) → ((SecondKind(k) ∨ ThirdKind(k)) → TeachesTruthDistinction(k))
∧ (FirstKind(k) → ¬TeachesTruthDistinction(k))
~~~

### IIp43

[Latin · p. 123](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2643) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2645) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1717)

> Qui veram habet ideam, simul scit se veram habere ideam, nec de rei veritate potest dubitare.

Selected references  [IIp11](#iip11) · [IIp20](#iip20) · [IIp34](#iip34)

Related tests  [SPN-070](texts/Spinoza.md#spn-070)

~~~text
∀ m i t, HasTrueIdeaAt(m,i,t) → KnowsItTrueAt(m,i,t) ∧ ¬Possible(DoubtsTruthAt(m,i,t))
~~~

### IIp44

[Latin · p. 125](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2708) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2710) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1722)

> De natura Rationis non est res, ut contingentes, sed, ut necessarias, contemplari.

Selected references  [IIp41](#iip41) · [Ia6](#ia6) · [Ip29](#ip29)

~~~text
∀ m x, ConsidersByReason(m,x) → SeesAsNecessary(m,x) ∧ ¬SeesAsContingent(m,x)
~~~

### IIp45

[Latin · p. 127](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2771) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2773) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1727)

> Unaquaeque cujuscunque corporis, vel rei singularis, actu existentis, idea Dei aeternam, et infinitam essentiam necessario involvit.

Both bodies and singular things are named. The common domain leaves their exact relation to one another open.

Selected references  [IIp8](#iip8) · [Ip15](#ip15) · [IIp6](#iip6) · [Ia4](#ia4) · [Id6](#id6)

~~~text
∀ x, (Body(x) ∨ Singular(x)) ∧ Exists(x) →
Necessary(Involves(IdeaOf(x),EternalInfiniteEssenceOfGod))
~~~

### IIp46

[Latin · p. 127](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2794) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2796) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1732)

> Cognitio aeternae, et infinitae essentiae Dei, quam unaquaeque idea involvit, est adaequata, et perfecta.

Selected references  [IIp45](#iip45) · [IIp38](#iip38)

~~~text
∀ i, Idea(i) → AdequateAndPerfect(DivineKnowledgeIn(i))
~~~

### IIp47

[Latin · p. 128](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2806) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2807) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1736)

> Mens humana adaequatam habet cognitionem aeternae, et infinitae essentiae Dei.

Selected references  [IIp22](#iip22) · [IIp23](#iip23) · [IIp19](#iip19) · [IIp16](#iip16) · [IIp17](#iip17) · [IIp45](#iip45) · [IIp46](#iip46)

~~~text
∀ m, HumanMind(m) → AdequateKnowledge(m,EternalInfiniteEssenceOfGod)
~~~

### IIp48

[Latin · p. 129](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2846) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2849) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1741)

> In Mente nulla est absoluta, sive libera voluntas; sed Mens ad hoc, vel illud volendum determinatur a causa, quae etiam ab alia determinata est, et haec iterum ab alia, et sic in infinitum.

Selected references  [IIp11](#iip11) · [Ip17](#ip17) · [Ip28](#ip28)

~~~text
∀ m v, Mind(m) → ¬AbsoluteWillIn(m) ∧ (VolitionIn(v,m) → (∃ c, DeterminesVolition(c,v) ∧
RegressOfCauses(c)))
~~~

### IIp49

[Latin · p. 130](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit2886) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem2888) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1746)

> In Mente nulla datur volitio, sive affirmatio, et negatio praeter illam, quam idea, quatenus idea est, involvit.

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

[Latin · p. 140](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3222) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3225) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1751)

> Mens nostra quaedam agit, quaedam vero patitur, nempe quatenus adaequatas habet ideas, eatenus quaedam necessario agit, et quatenus ideas habet inadaequatas, eatenus necessario quaedam patitur.

Selected references  [IIp40](#iip40) · [IIp11](#iip11) · [Ip36](#ip36) · [IIId1](#iiid1) · [IIp9](#iip9) · [IIId2](#iiid2)

Related tests  [SPN-073](texts/Spinoza.md#spn-073) · [SPN-076](texts/Spinoza.md#spn-076)

~~~text
∀ m i, HumanMind(m) → (AdequateIn(i,m) → Necessary(ActiveInRespect(m,i))) ∧
(InadequateIn(i,m) → Necessary(PassiveInRespect(m,i)))
~~~

### IIIp2

[Latin · p. 141](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3257) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3259) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1757)

> Nec Corpus Mentem ad cogitandum, nec Mens Corpus ad motum, neque ad quietem, nec ad aliquid (si quid est) aliud determinare potest.

Selected references  [IIp6](#iip6) · [IId1](#iid1) · [IIp11](#iip11)

Related tests  [SPN-074](texts/Spinoza.md#spn-074)

~~~text
∀ b m, BodyMindPair(b,m) → ¬Possible(DeterminesThought(b,m)) ∧
¬Possible(DeterminesBody(m,b))
~~~

### IIIp3

[Latin · p. 144](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3396) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3400) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1762)

> Mentis actiones ex solis ideis adaequatis oriuntur; passiones autem a solis inadaequatis pendent.

Selected references  [IIp11](#iip11) · [IIp13](#iip13) · [IIp15](#iip15) · [IIp38](#iip38) · [IIp29](#iip29) · [IIIp1](#iiip1)

Related tests  [SPN-075](texts/Spinoza.md#spn-075)

~~~text
∀ x, (MentalAction(x) → FromAdequateIdeasAlone(x)) ∧ (Passion(x) →
FromInadequateIdeasAlone(x))
~~~

### IIIp4

[Latin · p. 145](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3420) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3421) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1767)

> Nulla res, nisi a causa externa, potest destrui.

“Potest destrui” concerns what could destroy a thing. The formula rules out a possible instance of destruction by a cause that is internal in that circumstance.

Related tests  [SPN-077](texts/Spinoza.md#spn-077)

~~~text
¬Possible(∃ c x, Destroys(c,x) ∧ ¬ExternalTo(c,x))
~~~

### IIIp5

[Latin · p. 145](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3427) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3431) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1772)

> Res eatenus contrariae sunt naturae, hoc est, eatenus in eodem subjecto esse nequeunt, quatenus una alteram potest destruere.

Selected references  [IIIp4](#iiip4)

Related tests  [SPN-078](texts/Spinoza.md#spn-078)

~~~text
∀ x y, Possible(Destroys(x,y)) → ContraryInThatRespect(x,y) ∧
¬CoexistInSameSubjectAsSuch(x,y)
~~~

### IIIp6

[Latin · p. 146](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3436) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3437) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1777)

> Unaquaeque res, quantum in se est, in suo esse perseverare conatur.

Selected references  [Ip25](#ip25) · [Ip34](#ip34) · [IIIp4](#iiip4) · [IIIp5](#iiip5)

Related tests  [SPN-079](texts/Spinoza.md#spn-079) · [SPN-080](texts/Spinoza.md#spn-080)

~~~text
∀ x, Thing(x) → StrivesAsFarAsItCanToPersist(x)
~~~

### IIIp7

[Latin · p. 146](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3447) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3449) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1781)

> Conatus, quo unaquaeque res in suo esse perseverare conatur, nihil est praeter ipsius rei actualem essentiam.

Selected references  [Ip36](#ip36) · [Ip29](#ip29) · [IIIp6](#iiip6)

Related tests  [SPN-081](texts/Spinoza.md#spn-081)

~~~text
∀ x, Thing(x) → Conatus(x) = ActualEssence(x)
~~~

### IIIp8

[Latin · p. 147](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3459) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3461) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1785)

> Conatus, quo unaquaeque res in suo esse perseverare conatur, nullum tempus finitum, sed indefinitum involvit.

Selected references  [IIIp4](#iiip4)

Related tests  [SPN-082](texts/Spinoza.md#spn-082) · [SPN-083](texts/Spinoza.md#spn-083)

~~~text
∀ x, Thing(x) → IndefiniteDurationInvolved(Conatus(x)) ∧
¬FiniteDurationInvolved(Conatus(x))
~~~

**Consequence** · [Duration involved in actual essence](../corpus/ethics/Bridges.lean#L120)

### IIIp9

[Latin · p. 147](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3471) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3474) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1790)

> Mens tam quatenus claras, et distinctas, quam quatenus confusas habet ideas, conatur in suo esse perseverare indefinita quadam duratione, et hujus sui conatus est conscia.

The passage includes clear and distinct ideas as well as confused ones. Awareness of striving applies in either case.

Selected references  [IIIp3](#iiip3) · [IIIp7](#iiip7) · [IIIp8](#iiip8) · [IIp23](#iip23)

Related tests  [SPN-084](texts/Spinoza.md#spn-084)

~~~text
∀ m i, Mind(m) ∧ (ClearAndDistinctIn(i,m) ∨ ConfusedIn(i,m)) → StrivesIndefinitely(m) ∧
AwareOf(m,Conatus(m))
~~~

### IIIp10

[Latin · p. 148](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3498) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3500) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1795)

> Idea, quae Corporis nostri existentiam secludit, in nostra Mente dari nequit, sed eidem est contraria.

Selected references  [IIIp5](#iiip5) · [IIp9](#iip9) · [IIp11](#iip11) · [IIp13](#iip13) · [IIIp7](#iiip7)

~~~text
∀ m i, HumanMind(m) ∧ ExcludesBeingOf(i,BodyOf(m)) → ¬Possible(IdeaIn(i,m)) ∧
ContraryTo(i,m)
~~~

### IIIp11

[Latin · p. 148](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3511) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3514) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1800)

> Quicquid Corporis nostri agendi potentiam auget, vel minuit, juvat, vel coërcet, ejusdem rei idea Mentis nostrae cogitandi potentiam auget vel minuit, juvat, vel coërcet.

Selected references  [IIp7](#iip7) · [IIp14](#iip14)

Related tests  [SPN-085](texts/Spinoza.md#spn-085)

~~~text
∀ m x d, HumanMind(m) ∧ AltersBodilyPower(x,BodyOf(m),d) →
AltersThinkingPower(IdeaOf(x),m,d)
~~~

### IIIp12

[Latin · p. 150](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3561) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3563) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1805)

> Mens, quantum potest, ea imaginari conatur, quae Corporis agendi potentiam augent, vel juvant.

Selected references  [IIp17](#iip17) · [IIp7](#iip7) · [IIIp11](#iiip11) · [IIIp6](#iiip6) · [IIIp9](#iiip9) · [IIIpost1](#iiipost1)

~~~text
∀ x m, SupportsPower(x,BodyOf(m)) → StrivesToImagine(m,x)
~~~

### IIIp13

[Latin · p. 150](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3578) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3581) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1809)

> Cum Mens ea imaginatur, quae Corporis agendi potentiam minuunt, vel coërcent, conatur quantum potest, rerum recordari, quae horum existentiam secludunt.

Selected references  [IIIp12](#iiip12) · [IIp17](#iip17) · [IIIp9](#iiip9)

~~~text
∀ m x, Imagines(m,x) ∧ HindersPower(x,BodyOf(m)) → StrivesToRecallExcluders(m,x)
~~~

### IIIp14

[Latin · p. 151](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3602) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3604) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1814)

> Si Mens duobus affectibus simul affecta semel fuit, ubi postea eorum alterutro afficietur, afficietur etiam altero.

“Alterutro” allows either of the two affects to recur first. The two implications state what follows in each case for the same original encounter.

Selected references  [IIp18](#iip18) · [IIp16](#iip16) · [IIId3](#iiid3)

Related tests  [SPN-086](texts/Spinoza.md#spn-086)

~~~text
∀ m a b, OnceCoaffected(m,a,b) → (LaterAffected(m,a) → AlsoAffected(m,b)) ∧
(LaterAffected(m,b) → AlsoAffected(m,a))
~~~

### IIIp15

[Latin · p. 151](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3613) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3614) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1819)

> Res quaecumque potest esse per accidens causa Laetitiae, Tristitiae, vel Cupiditatis.

Selected references  [IIIp14](#iiip14) · [IIIp11](#iiip11) · [IIIpost1](#iiipost1)

Related tests  [SPN-087](texts/Spinoza.md#spn-087)

~~~text
∀ x, Thing(x) → Possible(AccidentalCause(x,Joy) ∨ AccidentalCause(x,Sadness) ∨
AccidentalCause(x,Desire))
~~~

### IIIp16

[Latin · p. 152](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3651) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3657) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1825)

> Ex eo solo, quod rem aliquam aliquid habere imaginamur simile objecto, quod Mentem Laetitia, vel Tristitia afficere solet, quamvis id, in quo res objecto est similis, non sit horum affectuum afficiens causa, eam tamen amabimus, vel odio habebimus.

Selected references  [IIIp14](#iiip14) · [IIIp15](#iiip15)

~~~text
∀ m x y, ImaginedSimilarity(m,x,y) → (HabitualJoyFrom(m,y) → Loves(m,x)) ∧
(HabitualSadnessFrom(m,y) → Hates(m,x))
~~~

### IIIp17

[Latin · p. 153](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3667) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3670) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1830)

> Si rem, quae nos Tristitiae affectu afficere solet, aliquid habere imaginamur simile alteri, quae nos aeque magno Laetitiae affectu solet afficere, eandem odio habebimus, et simul amabimus.

Love and hatred for the same thing are both affirmed here. The consequence below combines them with the two responses to imagined destruction in IIIp19 and IIIp20.

Selected references  [IIIp13](#iiip13) · [IIIp16](#iiip16)

~~~text
∀ m x y, HabitualSadnessFrom(m,x) ∧ EquallyJoyfulAnalogue(m,y,x) ∧
ImaginedSimilarity(m,x,y) → Hates(m,x) ∧ Loves(m,x)
~~~

**Consequence** · [Mixed affects on imagining destruction](../corpus/ethics/Bridges.lean#L109)

### IIIp18

[Latin · p. 154](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3700) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3702) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1835)

> Homo ex imagine rei praeteritae, aut futurae eodem Laetitiae, et Tristitiae affectu afficitur, ac ex imagine rei praesentis.

Selected references  [IIp17](#iip17) · [IIp44](#iip44) · [IIp16](#iip16)

~~~text
∀ i x, PastOrFutureImage(i,x) → SameJoyOrSadnessAsPresentImage(i,x)
~~~

### IIIp19

[Latin · p. 155](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3745) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3747) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1839)

> Qui id, quod amat, destrui imaginatur, contristabitur; si autem conservari, laetabitur.

Selected references  [IIIp12](#iiip12) · [IIIp13](#iiip13) · [IIp17](#iip17) · [IIIp11](#iiip11)

~~~text
∀ m x, Loves(m,x) → (ImaginesDestroyed(m,x) → Saddened(m)) ∧ (ImaginesPreserved(m,x) →
Rejoices(m))
~~~

### IIIp20

[Latin · p. 156](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3761) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3762) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1844)

> Qui id, quod odio habet, destrui imaginatur, laetabitur.

Selected references  [IIIp13](#iiip13) · [IIIp11](#iiip11)

~~~text
∀ m x, Hates(m,x) ∧ ImaginesDestroyed(m,x) → Rejoices(m)
~~~

### IIIp21

[Latin · p. 156](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3771) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3775) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1848)

> Qui id, quod amat, Laetitia, vel Tristitia affectum imaginatur, Laetitia etiam, vel Tristitia afficietur; et uterque hic affectus major, aut minor erit in amante, prout uterque major, aut minor est in re amata.

Selected references  [IIIp19](#iiip19) · [IIIp11](#iiip11)

~~~text
∀ m x a, Loves(m,x) ∧ ImaginesJoyOrSadness(m,x,a) →
SharesAffectWithMatchingIntensityOrder(m,x,a)
~~~

### IIIp22

[Latin · p. 157](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3792) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3795) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1853)

> Si aliquem imaginamur Laetitia afficere rem, quam amamus, Amore erga eum afficiemur. Si contra eundem imaginamur Tristitia eandem afficere, econtra Odio etiam contra ipsum afficiemur.

Selected references  [IIIp21](#iiip21) · [IIIp13](#iiip13)

~~~text
∀ m x y, Loves(m,x) → (ImaginesGladdening(m,y,x) → Loves(m,y)) ∧
(ImaginesSaddening(m,y,x) → Hates(m,y))
~~~

### IIIp23

[Latin · p. 157](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3816) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3822) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1858)

> Qui id, quod odio habet, Tristitia affectum imaginatur, laetabitur; si contra idem Laetitia affectum esse imaginetur, contristabitur; et uterque hic affectus major, aut minor erit, prout ejus contrarius major aut minor, est in eo, quod odio habet.

Selected references  [IIIp11](#iiip11) · [IIIp20](#iiip20) · [IIIp13](#iiip13)

~~~text
∀ m x a, Hates(m,x) ∧ ImaginesJoyOrSadness(m,x,a) →
OppositeAffectWithMatchingIntensityOrder(m,x,a)
~~~

### IIIp24

[Latin · p. 158](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3840) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3843) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1863)

> Si aliquem imaginamur Laetitia afficere rem, quam odio habemus, Odio etiam erga eum afficiemur. Si contra eundem imaginamur Tristitia eandem rem afficere, Amore erga ipsum afficiemur.

Selected references  [IIIp22](#iiip22)

~~~text
∀ m x y, Hates(m,x) → (ImaginesGladdening(m,y,x) → Hates(m,y)) ∧
(ImaginesSaddening(m,y,x) → Loves(m,y))
~~~

### IIIp25

[Latin · p. 159](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3850) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3853) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1868)

> Id omne de nobis, deque re amata affirmare conamur, quod nos, vel rem amatam Laetitia afficere, imaginamur; et contra id omne negare, quod nos, vel rem amatam Tristitia afficere, imaginamur.

Selected references  [IIIp21](#iiip21) · [IIIp12](#iiip12) · [IIp17](#iip17) · [IIIp13](#iiip13)

~~~text
∀ x m y, (x = m ∨ Loves(m,x)) → (ImaginesGladdening(m,y,x) → StrivesToAffirmOf(m,y,x)) ∧
(ImaginesSaddening(m,y,x) → StrivesToDenyOf(m,y,x))
~~~

### IIIp26

[Latin · p. 159](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3864) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3867) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1874)

> Id omne de re, quam odio habemus, affirmare conamur, quod ipsam Tristitia afficere imaginamur, et id contra negare, quod ipsam Laetitia afficere imaginamur.

Selected references  [IIIp23](#iiip23) · [IIIp25](#iiip25) · [IIIp21](#iiip21)

~~~text
∀ m x y, Hates(m,x) → (ImaginesSaddening(m,y,x) → StrivesToAffirmOf(m,y,x)) ∧
(ImaginesGladdening(m,y,x) → StrivesToDenyOf(m,y,x))
~~~

### IIIp27

[Latin · p. 160](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3884) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3887) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1880)

> Ex eo, quod rem nobis similem, et quam nullo affectu prosecuti sumus, aliquo affectu affici imaginamur, eo ipso simili affectu afficimur.

Selected references  [IIp17](#iip17) · [IIp16](#iip16) · [IIIp23](#iiip23)

Related tests  [SPN-088](texts/Spinoza.md#spn-088)

~~~text
∀ m x a, LikeSelf(m,x) ∧ PreviouslyNeutral(m,x) ∧ ImaginesAffected(m,x,a) →
SimilarlyAffected(m,a)
~~~

### IIIp28

[Latin · p. 161](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3936) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3941) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1885)

> Id omne, quod ad Laetitiam conducere imaginamur, conamur promovere, ut fiat; quod vero eidem repugnare, sive ad Tristitiam conducere imaginamur, amovere vel destruere conamur.

Selected references  [IIIp12](#iiip12) · [IIp17](#iip17) · [IIp7](#iip7) · [IIp11](#iip11) · [IIIp9](#iiip9) · [IIIp13](#iiip13) · [IIIp20](#iiip20)

~~~text
∀ m x, (SeenAsPromotingJoy(m,x) → StrivesToRealize(m,x)) ∧ (SeenAsOpposingJoy(m,x) →
StrivesToRemoveOrDestroy(m,x))
~~~

### IIIp29

[Latin · p. 162](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3958) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3961) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1890)

> Nos id omne etiam agere conabimur, quod homines cum Laetitia aspicere imaginamur, et contra id agere aversabimur, quod homines aversari imaginamur.

Selected references  [IIIp27](#iiip27) · [IIIp13](#iiip13) · [IIIp28](#iiip28)

~~~text
∀ m x, (ImaginesPublicJoyAt(m,x) → StrivesToDo(m,x)) ∧ (ImaginesPublicAversionTo(m,x) →
AverseToDoing(m,x))
~~~

### IIIp30

[Latin · p. 163](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit3978) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem3983) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1895)

> Si quis aliquid egit, quod reliquos Laetitia afficere imaginatur, is Laetitia, concomitante idea sui, tanquam causa, afficietur; sive se ipsum cum Laetitia contemplabitur. Si contra aliquid egit, quod reliquos Tristitia afficere imaginatur, se ipsum cum Tristitia contra contemplabitur.

Selected references  [IIIp27](#iiip27) · [IIp19](#iip19) · [IIp23](#iip23)

~~~text
∀ m x, Did(m,x) → (ImaginesPublicJoyAt(m,x) → RejoicesWithIdeaOfSelfAsCause(m)) ∧
(ImaginesPublicSadnessAt(m,x) → SaddenedWithIdeaOfSelfAsCause(m))
~~~

### IIIp31

[Latin · p. 164](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4011) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4016) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1901)

> Si aliquem imaginamur amare, vel cupere, vel odio habere aliquid, quod ipsi amamus, cupimus, vel odio habemus, eo ipso rem constantius amabimus, etc. Si autem id, quod amamus, eum aversari imaginamur, vel contra, tum animi fluctuationem patiemur.

Selected references  [IIIp27](#iiip27) · [IIIp17](#iiip17)

~~~text
∀ m n x, (ImaginesConcordantAttitude(m,n,x) → Reinforced(m,x)) ∧
(ImaginesOpposedLoveAndAversion(m,n,x) → Vacillates(m,x))
~~~

### IIIp32

[Latin · p. 165](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4039) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4041) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1906)

> Si aliquem re aliqua, qua unus solus potiri potest, gaudere imaginamur, conabimur efficere, ne ille illa re potiatur.

Selected references  [IIIp27](#iiip27) · [IIIp28](#iiip28)

~~~text
∀ x m n, ExclusiveGood(x) ∧ ImaginesEnjoying(m,n,x) → StrivesToPreventPossession(m,n,x)
~~~

### IIIp33

[Latin · p. 165](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4065) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4067) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1911)

> Cum rem nobis similem amamus, conamur, quantum possumus, efficere, ut nos contra amet.

Selected references  [IIIp12](#iiip12) · [IIIp29](#iiip29) · [IIIp13](#iiip13)

~~~text
∀ m x, LikeSelf(m,x) ∧ Loves(m,x) → StrivesForReciprocalLove(m,x)
~~~

### IIIp34

[Latin · p. 166](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4076) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4078) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1916)

> Quo majori affectu rem amatam erga nos affectam esse imaginamur, eo magis gloriabimur.

Selected references  [IIIp33](#iiip33) · [IIIp13](#iiip13) · [IIIp11](#iiip11) · [IIIp30](#iiip30)

~~~text
∀ m x t u, Loves(m,x) ∧ ImaginesStrongerReturn(m,x,t,u) → GreaterGlory(m,t,u)
~~~

### IIIp35

[Latin · p. 166](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4090) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4093) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1921)

> Si quis imaginatur rem amatam eodem, vel arctiore vinculo Amicitiae, quo ipse eadem solus potiebatur, alium sibi jungere, Odio erga ipsam rem amatam afficietur, et illi alteri invidebit.

Selected references  [IIIp34](#iiip34) · [IIIp30](#iiip30) · [IIIp28](#iiip28) · [IIIp31](#iiip31) · [IIIp11](#iiip11) · [IIIp13](#iiip13) · [IIIp15](#iiip15) · [IIIp23](#iiip23)

~~~text
∀ m x y, Loves(m,x) ∧ ImaginesRivalBondAtLeastAsClose(m,x,y) ∧ FormerlyExclusive(m,x) →
Hates(m,x) ∧ Envies(m,y)
~~~

### IIIp36

[Latin · p. 167](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4131) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4133) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1926)

> Qui rei, qua semel delectatus est, recordatur, cupit eadem cum iisdem potiri circumstantiis, ac cum primo ipsa delectatus est.

Selected references  [IIIp15](#iiip15) · [IIIp28](#iiip28)

~~~text
∀ m x t, RecallsFormerDelight(m,x,t) → DesiresWithSameCircumstances(m,x,t)
~~~

### IIIp37

[Latin · p. 168](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4151) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4153) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1931)

> Cupiditas, quae prae Tristitia, vel Laetitia, praeque Odio, vel Amore oritur, eo est major, quo affectus major est.

Selected references  [IIIp11](#iiip11) · [IIIp7](#iiip7) · [IIIp5](#iiip5) · [IIIp9](#iiip9)

~~~text
∀ a b x y, GreaterJoySadnessLoveOrHate(a,b) ∧ DesiresArisingRespectively(x,y,a,b) →
Stronger(x,y)
~~~

### IIIp38

[Latin · p. 169](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4175) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4178) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1936)

> Si quis rem amatam odio habere inceperit, ita ut Amor plane aboleatur, eandem majore odio, ex pari causa prosequetur, quam si ipsam nunquam amavisset, et eo majori, quo Amor antea major fuerat.

Selected references  [IIIp13](#iiip13) · [IIIp28](#iiip28) · [IIIp21](#iiip21) · [IIIp37](#iiip37) · [IIIp33](#iiip33) · [IIIp23](#iiip23) · [IIIp11](#iiip11)

~~~text
∀ m x, CompleteReversalToHate(m,x) ∧ EqualOtherCauses(m,x) →
MoreHatredThanWithoutLove(m,x) ∧ HatredIncreasesWithPriorLove(m,x)
~~~

### IIIp39

[Latin · p. 169](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4197) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4202) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1941)

> Qui aliquem Odio habet, ei malum inferre conabitur, nisi ex eo majus sibi malum oriri timeat; et contra, qui aliquem amat, ei eadem lege benefacere conabitur.

Selected references  [IIIp13](#iiip13) · [IIIp28](#iiip28) · [IIIp37](#iiip37)

~~~text
∀ m x, (Hates(m,x) ∧ ¬FearsWorseFromHarm(m,x) → StrivesToHarm(m,x)) ∧ (Loves(m,x) ∧
¬FearsWorseFromBenefit(m,x) → StrivesToBenefit(m,x))
~~~

### IIIp40

[Latin · p. 171](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4242) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4244) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1947)

> Qui se odio haberi ab aliquo imaginatur, nec se ullam odii causam illi dedisse credit, eundem odio contra habebit.

Selected references  [IIIp27](#iiip27) · [IIIp13](#iiip13)

~~~text
∀ m x, ImaginesHatedBy(m,x) ∧ ¬ThinksGaveCause(m,x) → Hates(m,x)
~~~

### IIIp41

[Latin · p. 172](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4283) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4286) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1952)

> Si quis ab aliquo se amari imaginatur, nec se ullam ad id causam dedisse credit (quod per Coroll. Prop. 15. et per Prop. 16. hujus fieri potest), eundem contra amabit.

Selected references  [IIIp40](#iiip40)

~~~text
∀ m x, ImaginesLovedBy(m,x) ∧ ¬ThinksGaveCause(m,x) → Loves(m,x)
~~~

### IIIp42

[Latin · p. 173](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4307) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4309) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1957)

> Qui in aliquem, Amore, aut spe Gloriae motus, beneficium contulit, contristabitur, si viderit, beneficium ingrato animo accipi.

Selected references  [IIIp33](#iiip33) · [IIIp34](#iiip34) · [IIIp30](#iiip30) · [IIIp12](#iiip12) · [IIIp19](#iiip19)

~~~text
∀ m x, BenefitsFromLoveOrHopeOfGlory(m,x) ∧ SeesIngratitude(m,x) → Saddened(m)
~~~

### IIIp43

[Latin · p. 173](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4320) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4321) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1962)

> Odium reciproco odio augetur, et Amore contra deleri potest.

Selected references  [IIIp40](#iiip40) · [IIIp30](#iiip30) · [IIIp29](#iiip29) · [IIIp41](#iiip41) · [IIIp37](#iiip37) · [IIIp26](#iiip26)

~~~text
∀ m x, (ReciprocalHate(m,x) → HatredGrows(m,x)) ∧ (Hates(m,x) →
Possible(LoveRemovesHate(m,x)))
~~~

### IIIp44

[Latin · p. 174](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4337) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4339) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1967)

> Odium, quod Amore plane vincitur, in Amorem transit; et Amor propterea major est, quam si Odium non praecessisset.

Selected references  [IIIp13](#iiip13) · [IIIp37](#iiip37)

~~~text
∀ m x, HateCompletelyOvercomeByLove(m,x) → Loves(m,x) ∧ MoreLoveThanWithoutHate(m,x)
~~~

### IIIp45

[Latin · p. 175](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4363) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4365) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1972)

> Si quis aliquem sibi similem Odio in rem sibi similem, quam amat, affectum esse imaginatur, eum odio habebit.

Selected references  [IIIp40](#iiip40) · [IIIp13](#iiip13) · [IIIp21](#iiip21)

~~~text
∀ m x y, LikeSelf(m,x) ∧ LikeSelf(m,y) ∧ Loves(m,y) ∧ ImaginesHating(m,x,y) → Hates(m,x)
~~~

### IIIp46

[Latin · p. 175](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4373) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4378) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1977)

> Si quis ab aliquo cujusdam classis, sive nationis a sua diversae, Laetitia, vel Tristitia affectus fuerit, concomitante ejus idea, sub nomine universali classis, vel nationis, tanquam causa: is non tantum illum, sed omnes ejusdem classis, vel nationis amabit, vel odio habebit.

The description of the cause invokes a class or nation. The conclusion mentions the individual and then extends the response to all members of the group. Both are recorded even if the interpretation omits a membership fact for that individual.

Selected references  [IIIp16](#iiip16)

~~~text
∀ m x g a, AffectedUnderForeignGroupDescription(m,x,g,a) → (a = Joy → Loves(m,x) ∧ (∀ y,
Member(y,g) → Loves(m,y))) ∧ (a = Sadness → Hates(m,x) ∧ (∀ y, Member(y,g) →
Hates(m,y)))
~~~

### IIIp47

[Latin · p. 175](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4380) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4382) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1984)

> Laetitia, quae ex eo oritur, quod scilicet rem, quam odimus, destrui, aut alio malo affici imaginamur, non oritur absque ulla animi Tristitia.

The joy described here can carry sadness with it. The proof in the text invokes IIIp27 and considers the likeness to us of the person imagined to suffer.

Selected references  [IIIp27](#iiip27)

~~~text
∀ m x, JoyAtImaginedHarmToHated(m,x) → Saddened(m)
~~~

### IIIp48

[Latin · p. 176](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4414) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4418) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1988)

> Amor, et Odium, ex. gr. erga Petrum destruitur, si Tristitia, quam hoc, et Laetitia, quam ille involvit, ideae alterius causae jungatur; et eatenus uterque diminuitur, quatenus imaginamur Petrum non solum fuisse alterutrius causam.

Selected references  [IIIp13](#iiip13)

~~~text
∀ a m x, LoveOrHateOf(a,m,x) → (CauseReassigned(a,x) → Dissolved(a)) ∧ (CauseShared(a,x)
→ Diminished(a))
~~~

### IIIp49

[Latin · p. 177](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4427) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4429) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1993)

> Amor, et Odium erga rem, quam liberam esse imaginamur, major ex pari causa uterque debet esse, quam erga necessariam.

Selected references  [Id7](#id7) · [IIIp13](#iiip13) · [IIIp48](#iiip48)

~~~text
∀ a b, EqualCausalGround(a,b) ∧ MatchedLoveOrHate(a,b) ∧ ObjectImaginedFree(a) ∧
ObjectImaginedNecessary(b) → Stronger(a,b)
~~~

### IIIp50

[Latin · p. 177](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4444) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4445) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L1998)

> Res quaecunque potest esse per accidens Spei, aut Metus causa.

Selected references  [IIIp15](#iiip15) · [IIIp18](#iiip18)

~~~text
∀ x, Thing(x) → Possible(AccidentalCause(x,Hope) ∨ AccidentalCause(x,Fear))
~~~

### IIIp51

[Latin · p. 178](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4471) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4474) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2003)

> Diversi homines ab uno, eodemque objecto diversimode affici possunt, et unus, idemque homo, ab uno eodemque objecto potest diversis temporibus diversimode affici.

Selected references  [IIp13](#iip13) · [IIpost3](#iipost3) · [IIphys3](#iiphys3)

~~~text
Possible(∃ m n x, m ≠ n ∧ DifferentlyAffectedBy(m,n,x)) ∧ Possible(∃ m x t u, t ≠ u ∧
AffectedDifferentlyOverTime(m,x,t,u))
~~~

### IIIp52

[Latin · p. 179](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4520) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4525) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2009)

> Objectum, quod simul cum aliis antea vidimus, vel quod nihil habere imaginamur, nisi quod commune est pluribus, non tamdiu contemplabimur, ac illud, quod aliquid singulare habere imaginamur.

Selected references  [IIp18](#iip18)

~~~text
∀ m x y, (PreviouslySeenWithOthers(m,x) ∨ OnlyCommonTraitsImagined(m,x)) ∧
SingularityImagined(m,y) → ContemplatesLonger(m,y,x)
~~~

### IIIp53

[Latin · p. 181](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4580) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4582) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2014)

> Cum Mens se ipsam, suamque agendi potentiam contemplatur, laetatur, et eo magis, quo se, suamque agendi potentiam distinctius imaginatur.

Selected references  [IIp19](#iip19) · [IIp23](#iip23) · [IIIp11](#iiip11)

~~~text
∀ m, ContemplatesSelfAndPower(m) → Rejoices(m) ∧ JoyGrowsWithDistinctness(m)
~~~

### IIIp54

[Latin · p. 182](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4598) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4599) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2019)

> Mens ea tantum imaginari conatur, quae ipsius agendi potentiam ponunt.

Selected references  [IIIp7](#iiip7)

~~~text
∀ m x, StrivesToImagine(m,x) → AffirmsActingPowerOfMind(x,m)
~~~

### IIIp55

[Latin · p. 182](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4606) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4607) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2023)

> Cum Mens suam impotentiam imaginatur, eo ipso contristatur.

Selected references  [IIIp54](#iiip54) · [IIIp11](#iiip11)

~~~text
∀ m, ImaginesImpotence(m) → Saddened(m)
~~~

### IIIp56

[Latin · p. 184](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4676) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4681) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2027)

> Laetitiae, Tristitiae, et Cupiditatis et consequenter uniuscujusque affectus, qui ex his componitur, ut animi fluctuationis, vel qui ab his derivatur, nempe Amoris, Odii, Spei, Metus, etc. tot species dantur, quot sunt species objectorum, a quibus afficimur.

Selected references  [IIIp11](#iiip11) · [IIIp1](#iiip1) · [IIIp3](#iiip3) · [IIp40](#iip40) · [IIp17](#iip17) · [IIIp9](#iiip9)

~~~text
∀ a, BasicOrDerivativeAffect(a) → AsManySpeciesAsAffectingObjects(a)
~~~

### IIIp57

[Latin · p. 186](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4746) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4748) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2031)

> Quilibet uniuscujusque individui affectus ab affectu alterius tantum discrepat, quantum essentia unius ab essentia alterius differt.

Selected references  [IIIp9](#iiip9) · [IIIp11](#iiip11)

~~~text
∀ x y a b, Individuals(x,y) ∧ CorrespondingAffects(a,b,x,y) →
DifferenceTracksEssences(a,b,x,y)
~~~

### IIIp58

[Latin · p. 187](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4794) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4797) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2036)

> Praeter Laetitiam, et Cupiditatem, quae passiones sunt, alii laetitiae, et Cupiditatis affectus dantur, qui ad nos, quatenus agimus, referuntur.

Spinoza claims there are joys and desires that belong to us insofar as we act. The two witnesses now use the same predicates as the definitions of joy and desire and the following proposition on active affects.

Selected references  [IIIp53](#iiip53) · [IIp43](#iip43) · [IIp40](#iip40) · [IIIp1](#iiip1) · [IIIp9](#iiip9)

Related tests  [SPN-089](texts/Spinoza.md#spn-089)

~~~text
(∃ a, IsJoy(a) ∧ ActiveAffect(a)) ∧ (∃ b, IsDesire(b) ∧ ActiveAffect(b))
~~~

### IIIp59

[Latin · p. 188](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit4812) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem4814) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2041)

> Inter omnes affectus, qui ad Mentem, quatenus agit, referuntur, nulli sunt, quam qui ad Laetitiam, vel Cupiditatem referuntur.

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

[Latin · p. 211](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5520) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5521) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2046)

> Nihil, quod idea falsa positivum habet, tollitur praesentia veri, quatenus verum.

Selected references  [IIp35](#iip35) · [IIp33](#iip33) · [IIp32](#iip32) · [IIIp4](#iiip4)

~~~text
∀ i x, FalseIdea(i) ∧ PositiveIn(x,i) → ¬RemovedByTruthAsSuch(x)
~~~

### IVp2

[Latin · p. 212](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5562) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5564) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2051)

> Nos eatenus patimur, quatenus Naturae sumus pars, quae per se absque aliis non potest concipi.

Selected references  [IIId2](#iiid2) · [IIId1](#iiid1)

~~~text
∀ x, Human(x) → PassiveInsofarDependentPartOfNature(x)
~~~

### IVp3

[Latin · p. 212](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5570) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5572) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2055)

> Vis, qua homo in existendo perseverat, limitata est, et a potentia causarum externarum infinite superatur.

Selected references  [IVa1](#iva1)

Related tests  [SPN-091](texts/Spinoza.md#spn-091)

~~~text
∀ x, Human(x) → LimitedPersistencePower(x) ∧ SurpassedWithoutBoundByExternalPowers(x)
~~~

### IVp4

[Latin · p. 212](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5578) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5583) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2060)

> Fieri non potest, ut homo non sit Naturae pars, et ut nullas possit pati mutationes nisi, quae per solam suam naturam possint intelligi, quarumque adaequata sit causa.

The opening “Fieri non potest” governs the claim about being part of nature as well as the claim about changes. Each excluded possibility has its own scope here.

Selected references  [Ip24](#ip24) · [IIIp7](#iiip7) · [Ip34](#ip34) · [IIIp4](#iiip4) · [IIIp6](#iiip6) · [IVp3](#ivp3) · [Ip16](#ip16) · [Ip21](#ip21)

~~~text
∀ x, Human(x) → ¬Possible(¬PartOfNature(x)) ∧ ¬Possible(OnlySelfExplainedChanges(x))
~~~

### IVp5

[Latin · p. 214](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5621) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5624) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2065)

> Vis, et incrementum cujuscunque passionis, ejusque in existendo perseverantia non definitur potentia, qua nos in existendo perseverare conamur, sed causae externae potentia cum nostra comparata.

Selected references  [IIId1](#iiid1) · [IIId2](#iiid2) · [IIIp7](#iiip7) · [IIp16](#iip16)

~~~text
∀ a m, PassionOf(a,m) → MeasuredByRelativeExternalPower(a,m) ∧
¬MeasuredByOwnStrivingAlone(a,m)
~~~

### IVp6

[Latin · p. 214](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5631) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5633) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2070)

> Vis, alicujus passionis, seu affectus reliquas hominis actiones, seu potentiam superare potest, ita ut affectus pertinaciter homini adhaereat.

Selected references  [IVp5](#ivp5) · [IVp3](#ivp3)

~~~text
∀ m, Human(m) → Possible(∃ a, PassionOf(a,m) ∧ OverpowersOtherActivity(a,m) ∧
PersistsStubbornly(a,m))
~~~

### IVp7

[Latin · p. 214](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5639) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5641) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2075)

> Affectus nec coërceri, nec tolli potest, nisi per affectum contrarium, et fortiorem affectu coërcendo.

Selected references  [IVp5](#ivp5) · [IIp6](#iip6) · [IIIp5](#iiip5) · [IIp12](#iip12) · [IVa1](#iva1) · [IIIgd1](#iiigd1)

Related tests  [SPN-092](texts/Spinoza.md#spn-092) · [SPN-095](texts/Spinoza.md#spn-095) · [SPN-130](texts/Spinoza.md#spn-130)

~~~text
∀ a b, Affect(a) ∧ RestrainedOrRemovedBy(a,b) → Affect(b) ∧ ContraryTo(b,a) ∧
Stronger(b,a)
~~~

### IVp8

[Latin · p. 215](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5669) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5671) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2080)

> Cognitio boni, et mali nihil aliud est, quam Laetitiae, vel Tristitiae affectus, quatenus ejus sumus conscii.

Selected references  [IVd1](#ivd1) · [IVd2](#ivd2) · [IIIp7](#iiip7) · [IIIp11](#iiip11) · [IIp22](#iip22) · [IIp21](#iip21) · [IIIgd1](#iiigd1)

~~~text
∀ m, (KnowledgeOfGood(m) = ConsciousJoy(m)) ∧ (KnowledgeOfEvil(m) = ConsciousSadness(m))
~~~

### IVp9

[Latin · p. 216](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5690) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5692) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2085)

> Affectus, cujus causam in praesenti nobis adesse imaginamur, fortior est, quam si eandem non adesse imaginaremur.

Selected references  [IIp17](#iip17) · [IIp16](#iip16) · [IIIgd1](#iiigd1)

~~~text
∀ a b, SameAffectContrasted(a,b) ∧ CauseImaginedPresent(a) ∧ CauseImaginedAbsent(b) →
Stronger(a,b)
~~~

### IVp10

[Latin · p. 217](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5722) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5727) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2090)

> Erga rem futuram, quam cito affuturam imaginamur, intensius afficimur, quam si ejus existendi tempus longius a praesenti distare imaginaremur; et memoria rei, quam non diu praeteriisse imaginamur, intensius etiam afficimur, quam si eandem diu praeteriisse imaginaremur.

Selected references  [IVp9](#ivp9)

~~~text
∀ a b, SameObjectAndTemporalDirection(a,b) ∧ ImaginedTemporallyNearer(a,b) →
Stronger(a,b)
~~~

### IVp11

[Latin · p. 217](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5740) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5743) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2095)

> Affectus erga rem, quam ut necessariam imaginamur, caeteris paribus, intensior est, quam erga possibilem, vel contingentem, sive non necessariam.

Selected references  [Ip33](#ip33) · [IVp9](#ivp9)

~~~text
∀ a b, OtherThingsEqual(a,b) ∧ ObjectImaginedNecessary(a) ∧
ObjectImaginedNonNecessary(b) → Stronger(a,b)
~~~

### IVp12

[Latin · p. 218](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5752) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5755) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2100)

> Affectus erga rem, quam scimus in praesenti non existere, et quam ut possibilem imaginamur, caeteris paribus, intensior est, quam erga contingentem.

Selected references  [IVd3](#ivd3) · [IVd4](#ivd4) · [IIIp18](#iiip18)

~~~text
∀ a b, OtherThingsEqual(a,b) ∧ BothKnownAbsent(a,b) ∧ ObjectImaginedPossible(a) ∧
ObjectImaginedContingent(b) → Stronger(a,b)
~~~

### IVp13

[Latin · p. 219](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5780) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5782) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2106)

> Affectus erga rem contingentem, quam scimus in praesenti non existere, caeteris paribus remissior est, quam affectus erga rem praeteritam.

Selected references  [IVd3](#ivd3) · [IIp18](#iip18) · [IIp17](#iip17) · [IVp9](#ivp9)

~~~text
∀ a b, OtherThingsEqual(a,b) ∧ ObjectImaginedPast(a) ∧ AbsentContingentObject(b) →
Stronger(a,b)
~~~

### IVp14

[Latin · p. 219](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5796) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5798) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2111)

> Vera boni, et mali cognitio, quatenus vera, nullum affectum coërcere potest, sed tantum, quatenus ut affectus consideratur.

Selected references  [IVp1](#ivp1) · [IVp8](#ivp8) · [IVp7](#ivp7) · [IIIgd1](#iiigd1)

Related tests  [SPN-093](texts/Spinoza.md#spn-093)

~~~text
∀ k a, TrueMoralKnowledge(k) ∧ Affect(a) → ¬RestrainsAsTruth(k,a) ∧ (Restrains(k,a) →
OperatesAsAffect(k))
~~~

**Target** · [Two respects in which knowledge can be considered](../corpus/ethics/Bridges.lean#L130)

**Countermodel** · [Holding strength fixed while changing explanatory respect](../corpus/ethics/Models.lean#L179)

### IVp15

[Latin · p. 220](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5808) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5811) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2116)

> Cupiditas, quae ex vera boni, et mali cognitione oritur, multis aliis Cupiditatibus, quae ex affectibus, quibus conflictamur, oriuntur, restingui vel coërceri potest.

Selected references  [IVp8](#ivp8) · [IIIp37](#iiip37) · [IIIp3](#iiip3) · [IIId2](#iiid2) · [IIIp7](#iiip7) · [IVp5](#ivp5) · [IVp3](#ivp3) · [IVp7](#ivp7) · [IIIad1](#iiiad1)

Related tests  [SPN-094](texts/Spinoza.md#spn-094)

~~~text
∀ d, DesireFromTrueMoralKnowledge(d) → Possible(CheckedByManyPassionateDesires(d))
~~~

### IVp16

[Latin · p. 220](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5831) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5834) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2121)

> Cupiditas, quae ex cognitione boni, et mali, quatenus haec cognitio futurum respicit, oritur, facilius rerum Cupiditate, quae in praesentia suaves sunt, coërceri, vel restingui potest.

Selected references  [IVp9](#ivp9) · [IVp15](#ivp15)

~~~text
∀ d, FutureMoralDesire(d) → MoreEasilyCheckedByPresentPleasures(d)
~~~

### IVp17

[Latin · p. 221](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5846) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5849) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2125)

> Cupiditas, quae oritur ex vera boni, et mali cognitione, quatenus haec circa res contingentes versatur, multo adhuc facilius coërceri potest, Cupiditate rerum, quae praesentes sunt.

Selected references  [IVp16](#ivp16) · [IVp12](#ivp12)

~~~text
∀ d, ContingentMoralDesire(d) → StillMoreEasilyCheckedByPresentDesires(d)
~~~

### IVp18

[Latin · p. 221](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5867) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5869) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2130)

> Cupiditas, quae ex Laetitia oritur, caeteris paribus, fortior est Cupiditate, quae ex Tristitia oritur.

Selected references  [IIIp7](#iiip7) · [IIIp11](#iiip11) · [IIIad1](#iiiad1)

~~~text
∀ a b, OtherThingsEqual(a,b) ∧ DesireFromJoy(a) ∧ DesireFromSadness(b) → Stronger(a,b)
~~~

### IVp19

[Latin · p. 223](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5942) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5944) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2135)

> Id unusquisque ex legibus suae naturae necessario appetit, vel aversatur, quod bonum, vel malum esse judicat.

Selected references  [IVp8](#ivp8) · [IIIp28](#iiip28) · [IIIp9](#iiip9) · [IIIad1](#iiiad1)

~~~text
∀ m x, (JudgesGood(m,x) → Necessary(SeeksByNature(m,x))) ∧ (JudgesBad(m,x) →
Necessary(AvoidsByNature(m,x)))
~~~

### IVp20

[Latin · p. 224](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5955) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5959) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2140)

> Quo magis unusquisque suum utile quaerere, hoc est, suum esse conservare conatur, et potest, eo magis virtute praeditus est; et contra quatenus unusquisque suum utile, hoc est, suum esse conservare negligit, eatenus est impotens.

Selected references  [IVd8](#ivd8) · [IIIp7](#iiip7) · [IIIp4](#iiip4) · [IIIp6](#iiip6)

~~~text
∀ m n, (GreaterPowerAndStrivingToPersist(m,n) → MoreVirtuous(m,n)) ∧
(NeglectsPreservation(m) → ImpotentInThatRespect(m))
~~~

### IVp21

[Latin · p. 225](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5986) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5988) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2145)

> Nemo potest cupere beatum esse, bene agere, et bene vivere, qui simul non cupiat, esse, agere, et vivere, hoc est, actu existere.

Selected references  [IIIp7](#iiip7) · [IIIad1](#iiiad1)

~~~text
∀ m, DesiresBlessedActivityAndLife(m) → DesiresActualExistenceAndActivity(m)
~~~

### IVp22

[Latin · p. 225](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit5995) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem5996) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2150)

> Nulla virtus potest prior hac (nempe conatu sese conservandi) concipi.

Selected references  [IIIp7](#iiip7) · [IVd8](#ivd8)

~~~text
∀ v, Virtue(v) → ¬ConceivablyPriorTo(v,SelfPreservingStriving)
~~~

### IVp23

[Latin · p. 225](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6006) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6011) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2155)

> Homo, quatenus ad aliquid agendum determinatur ex eo, quod ideas habet inadaequatas, non potest absolute dici, ex virtute agere; sed tantum, quatenus determinatur ex eo, quod intelligit.

Selected references  [IIIp1](#iiip1) · [IIId1](#iiid1) · [IIId2](#iiid2) · [IVd8](#ivd8)

Related tests  [SPN-096](texts/Spinoza.md#spn-096)

~~~text
∀ m x, ActsAbsolutelyFromVirtue(m,x) → DeterminedByUnderstanding(m,x) ∧
¬DeterminedAsInadequate(m,x)
~~~

### IVp24

[Latin · p. 226](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6022) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6025) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2160)

> Ex virtute absolute agere nihil aliud in nobis est, quam ex ductu rationis agere, vivere, suum esse conservare (haec tria idem significant), idque ex fundamento proprium utile quaerendi.

Selected references  [IVd8](#ivd8) · [IIIp3](#iiip3) · [IVp22](#ivp22)

Related tests  [SPN-097](texts/Spinoza.md#spn-097)

~~~text
∀ m x, ActsAbsolutelyFromVirtue(m,x) ↔
RationalSelfPreservingActivityForOwnAdvantage(m,x)
~~~

### IVp25

[Latin · p. 226](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6033) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6034) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2165)

> Nemo suum esse alterius rei causa conservare conatur.

Selected references  [IIIp7](#iiip7) · [IIIp6](#iiip6) · [IVp22](#ivp22)

~~~text
∀ m, StrivesToPersist(m) → ¬ForSakeOfSomethingElse(Conatus(m))
~~~

### IVp26

[Latin · p. 227](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6047) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6050) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2170)

> Quicquid ex ratione conamur, nihil aliud est, quam intelligere; nec Mens, quatenus ratione utitur aliud, sibi utile esse judicat, nisi id, quod ad intelligendum conducit.

Selected references  [IIIp7](#iiip7) · [IIIp6](#iiip6) · [IIIp9](#iiip9) · [IIp40](#iip40) · [IVp22](#ivp22) · [IVp25](#ivp25) · [IVd1](#ivd1)

~~~text
∀ m x, (RationalAim(m,x) → x = Understanding) ∧ (RationallyJudgedUseful(m,x) →
PromotesUnderstanding(x))
~~~

### IVp27

[Latin · p. 227](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6069) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6071) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2175)

> Nihil certo scimus bonum, aut malum esse, nisi id, quod ad intelligendum revera conducit, vel quod impedire potest, quominus intelligamus.

Selected references  [IVp26](#ivp26) · [IIp41](#iip41) · [IIp43](#iip43) · [IIp40](#iip40)

~~~text
∀ x, (CertainlyKnownGood(x) → PromotesUnderstanding(x)) ∧ (CertainlyKnownBad(x) →
CanHinderUnderstanding(x))
~~~

### IVp28

[Latin · p. 228](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6084) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6085) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2180)

> Summum Mentis bonum est Dei cognitio, et summa Mentis virtus Deum cognoscere.

Selected references  [Id6](#id6) · [Ip15](#ip15) · [IVp26](#ivp26) · [IVp27](#ivp27) · [IVd1](#ivd1) · [IIIp1](#iiip1) · [IIIp3](#iiip3) · [IVp23](#ivp23)

Related tests  [SPN-098](texts/Spinoza.md#spn-098)

~~~text
HighestGoodOfMind = KnowledgeOfGod ∧ HighestVirtueOfMind = KnowingGod
~~~

### IVp29

[Latin · p. 228](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6098) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6102) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2185)

> Res quaecunque singularis, cujus natura a nostra prorsus est diversa, nostram agendi potentiam nec juvare, nec coërcere potest, et absolute res nulla potest nobis bona, aut mala esse, nisi commune aliquid nobiscum habeat.

The first clause concerns singular things wholly different in nature from us. The second broadens the claim to anything good or bad for us.

Selected references  [IIp10](#iip10) · [Ip28](#ip28) · [IIp6](#iip6) · [IVp8](#ivp8) · [IIIp11](#iiip11)

~~~text
∀ x m, (Singular(x) ∧ WhollyDifferent(x,m) → ¬HelpsOrHindersPower(x,m)) ∧ ((GoodFor(x,m)
∨ BadFor(x,m)) → Common(x,m))
~~~

### IVp30

[Latin · p. 229](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6120) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6122) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2191)

> Res nulla per id, quod cum nostra natura commune habet, potest esse mala; sed quatenus nobis mala est, eatenus est nobis contraria.

Selected references  [IVp8](#ivp8) · [IIIp11](#iiip11) · [IIIp4](#iiip4) · [IIIp5](#iiip5)

~~~text
∀ x m, ¬BadByWhatIsShared(x,m) ∧ (BadFor(x,m) → ContraryInThatRespect(x,m))
~~~

### IVp31

[Latin · p. 229](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6134) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6135) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2196)

> Quatenus res aliqua cum nostra natura convenit, eatenus necessario bona est.

Selected references  [IVp30](#ivp30) · [IIIp6](#iiip6)

~~~text
∀ x m, AgreesInNature(x,m) → Necessary(GoodInThatRespect(x,m))
~~~

### IVp32

[Latin · p. 230](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6159) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6161) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2201)

> Quatenus homines passionibus sunt obnoxii, non possunt eatenus dici, quod natura conveniant.

Selected references  [IIIp7](#iiip7) · [IIIp3](#iiip3)

~~~text
∀ m n, BothSubjectToPassions(m,n) → ¬AgreementGroundedInPassivity(m,n)
~~~

### IVp33

[Latin · p. 231](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6179) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6182) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2206)

> Homines natura discrepare possunt, quatenus affectibus, qui passiones sunt, conflictantur, et eatenus etiam unus, idemque homo varius est, et inconstans.

Selected references  [IIId1](#iiid1) · [IIId2](#iiid2) · [IIIp7](#iiip7) · [IIIp56](#iiip56) · [IIIp51](#iiip51)

~~~text
Possible(DiversityThroughPassions) ∧ Possible(InconstancyThroughPassions)
~~~

### IVp34

[Latin · p. 231](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6194) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6196) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2211)

> Quatenus homines affectibus, qui passiones sunt, conflictantur, possunt invicem esse contrarii.

The demonstration uses Peter and Paul to trace how one person’s sadness can lead to reciprocal hatred. The two people in this possibility claim are distinct.

Selected references  [IIIp16](#iiip16) · [IIIp32](#iiip32) · [IIIp55](#iiip55) · [IIIp40](#iiip40) · [IIIp39](#iiip39) · [IVp30](#ivp30) · [IIIp59](#iiip59)

~~~text
Possible(∃ m n, Human(m) ∧ Human(n) ∧ m ≠ n ∧ BothSubjectToPassions(m,n) ∧
MutuallyOpposed(m,n))
~~~

### IVp35

[Latin · p. 232](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6235) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6237) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2216)

> Quatenus homines ex ductu rationis vivunt, eatenus tantum natura semper necessario conveniunt.

The conclusion concerns agreement insofar as people live under the guidance of reason. The formula records the implication in that respect. It leaves open the extent of agreement for people whose conduct also has other causes.

Selected references  [IVp33](#ivp33) · [IVp34](#ivp34) · [IIIp3](#iiip3) · [IIId2](#iiid2) · [IVp19](#ivp19) · [IIp41](#iip41) · [IVp31](#ivp31)

Related tests  [SPN-100](texts/Spinoza.md#spn-100)

~~~text
∀ m n, BothGuidedByReason(m,n) → Necessary(AgreeInNatureAsRational(m,n))
~~~

### IVp36

[Latin · p. 234](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6299) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6301) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2221)

> Summum bonum eorum, qui virtutem sectantur, omnibus commune est, eoque omnes aeque gaudere possunt.

Selected references  [IVp24](#ivp24) · [IVp26](#ivp26) · [IVp28](#ivp28) · [IIp47](#iip47)

Related tests  [SPN-099](texts/Spinoza.md#spn-099) · [SPN-102](texts/Spinoza.md#spn-102)

~~~text
CommonToAll(HighestGoodOfVirtuous) ∧ Possible(AllEquallyEnjoy(HighestGoodOfVirtuous))
~~~

### IVp37

[Latin · p. 235](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6324) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6327) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2226)

> Bonum, quod unusquisque, qui sectatur virtutem, sibi appetit, reliquis hominibus etiam cupiet, et eo magis, quo majorem Dei habuerit cognitionem.

Selected references  [IVp35](#ivp35) · [IVp19](#ivp19) · [IVp24](#ivp24) · [IVp26](#ivp26) · [IIp11](#iip11) · [IIp47](#iip47) · [Ip15](#ip15) · [IIIp31](#iiip31) · [IVp36](#ivp36) · [IIIp37](#iiip37) · [IIIad1](#iiiad1)

Related tests  [SPN-101](texts/Spinoza.md#spn-101)

~~~text
∀ m x, PursuesVirtue(m) ∧ DesiresGoodForSelf(m,x) → DesiresForOthers(m,x) ∧
DesireGrowsWithKnowledgeOfGod(m,x)
~~~

### IVp38

[Latin · p. 239](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6469) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6475) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2231)

> Id, quod Corpus humanum ita disponit, ut pluribus modis possit affici, vel quod idem aptum reddit ad Corpora externa pluribus modis afficiendum, homini est utile; et eo utilius, quo Corpus ab eo aptius redditur, ut pluribus modis afficiatur, aliaque corpora afficiat, et contra id noxium est, quod Corpus ad haec minus aptum reddit.

Selected references  [IIp14](#iip14) · [IVp26](#ivp26) · [IVp27](#ivp27)

~~~text
∀ x m, ((ExpandsCapacityToAffect(x,m) ∨ ExpandsCapacityToBeAffected(x,m)) →
UsefulTo(x,m) ∧ UseTracksCapacityGain(x,m)) ∧ (ReducesBodilyCapacity(x,m) →
HarmfulTo(x,m))
~~~

### IVp39

[Latin · p. 239](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6483) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6487) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2237)

> Quae efficiunt, ut motus, et quietis ratio, quam Corporis humani partes ad invicem habent, conservetur, bona sunt; et ea contra mala, quae efficiunt, ut Corporis humani partes aliam ad invicem motus, et quietis habeant rationem.

Selected references  [IIp13](#iip13) · [IVp38](#ivp38) · [IIpost4](#iipost4) · [IIind1](#iiind1) · [IIpost3](#iipost3) · [IIpost6](#iipost6)

~~~text
∀ x m, (PreservesMotionRestRatio(x,m) → GoodFor(x,m)) ∧ (ChangesMotionRestRatio(x,m) →
BadFor(x,m))
~~~

### IVp40

[Latin · p. 241](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6531) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6534) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2242)

> Quae ad hominum communem Societatem conducunt, sive quae efficiunt, ut homines concorditer vivant, utilia sunt; et illa contra mala, quae discordiam in Civitatem inducunt.

Selected references  [IVp35](#ivp35) · [IVp26](#ivp26) · [IVp27](#ivp27)

~~~text
∀ x, (PromotesConcord(x) → Useful(x)) ∧ (IntroducesCivicDiscord(x) → Bad(x))
~~~

### IVp41

[Latin · p. 241](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6539) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6540) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2247)

> Laetitia directe mala non est, sed bona; Tristitia autem contra directe est mala.

Selected references  [IIIp11](#iiip11) · [IVp38](#ivp38)

~~~text
DirectlyGood(Joy) ∧ ¬DirectlyBad(Joy) ∧ DirectlyBad(Sadness)
~~~

### IVp42

[Latin · p. 241](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6546) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6548) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2252)

> Hilaritas excessum habere nequit, sed semper bona est, et contra Melancholia semper mala.

Selected references  [IIIp11](#iiip11) · [IVp39](#ivp39) · [IVp38](#ivp38)

~~~text
¬Possible(Excessive(Cheerfulness)) ∧ AlwaysGood(Cheerfulness) ∧ AlwaysBad(Melancholy)
~~~

### IVp43

[Latin · p. 242](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6563) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6565) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2257)

> Titillatio excessum habere potest, et mala esse; Dolor autem eatenus potest esse bonus, quatenus Titillatio, seu Laetitia est mala.

Selected references  [IIIp11](#iiip11) · [IVp6](#ivp6) · [IVp38](#ivp38) · [IVp41](#ivp41) · [IVp5](#ivp5) · [IVp3](#ivp3)

~~~text
Possible(Excessive(LocalPleasure) ∧ Bad(LocalPleasure)) ∧ ((Bad(LocalPleasure) ∨
BadInRespect(Joy)) → Possible(GoodAsCheck(Pain,TheExcess)))
~~~

### IVp44

[Latin · p. 242](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6583) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6584) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2264)

> Amor, et Cupiditas excessum habere possunt.

Selected references  [IIIp11](#iiip11) · [IVp43](#ivp43) · [IIIp37](#iiip37) · [IVp6](#ivp6) · [IIIad6](#iiiad6)

~~~text
Possible(Excessive(LoveAffect)) ∧ Possible(Excessive(Desire))
~~~

### IVp45

[Latin · p. 243](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6618) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6619) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2269)

> Odium nunquam potest esse bonum.

Selected references  [IIIp39](#iiip39) · [IVp37](#ivp37)

~~~text
¬Possible(Good(Hatred))
~~~

### IVp46

[Latin · p. 245](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6665) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6667) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2273)

> Qui ex ductu rationis vivit, quantum potest, conatur alterius in ipsum Odium, Iram, Contemptum, etc. Amore contra, sive Generositate compensare.

Selected references  [IVp45](#ivp45) · [IVp19](#ivp19) · [IVp37](#ivp37) · [IIIp43](#iiip43) · [IIIp44](#iiip44) · [IIIp59](#iiip59)

~~~text
∀ m n, GuidedByReason(m) ∧ HostileTo(n,m) →
StrivesAsAbleToRepayWithLoveOrGenerosity(m,n)
~~~

### IVp47

[Latin · p. 245](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6687) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6690) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2278)

> Spei, et Metus affectus non possunt esse per se boni.

Selected references  [IVp41](#ivp41) · [IVp43](#ivp43) · [IIIad12](#iiiad12) · [IIIad13](#iiiad13)

~~~text
¬Possible(GoodInItself(Hope)) ∧ ¬Possible(GoodInItself(Fear))
~~~

### IVp48

[Latin · p. 246](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6706) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6707) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2283)

> Affectus Existimationis, et Despectus semper mali sunt.

Selected references  [IVp26](#ivp26) · [IVp27](#ivp27) · [IIIad21](#iiiad21) · [IIIad22](#iiiad22)

~~~text
AlwaysBad(Overestimation) ∧ AlwaysBad(Underestimation)
~~~

### IVp49

[Latin · p. 246](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6710) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6711) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2287)

> Existimatio facile hominem, qui existimatur, superbum reddit.

The heading says that overestimation readily makes its object proud. The demonstration begins with our seeing someone esteem us too highly. The second premise in the formula comes from that step.

Selected references  [IIIp41](#iiip41) · [IIIp25](#iiip25) · [IIIad30](#iiiad30) · [IIIad28](#iiiad28)

~~~text
∀ m n, Overestimates(m,n) ∧ PerceivesOverestimation(n,m) → ReadilyMakesProud(n)
~~~

### IVp50

[Latin · p. 247](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6720) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6721) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2292)

> Commiseratio in homine, qui ex ductu rationis vivit, per se mala, et inutilis est.

Selected references  [IVp41](#ivp41) · [IIIp27](#iiip27) · [IVp37](#ivp37) · [IVp27](#ivp27) · [IIIad18](#iiiad18)

~~~text
∀ m, GuidedByReason(m) → BadInItselfFor(Pity,m) ∧ UselessInItselfFor(Pity,m)
~~~

### IVp51

[Latin · p. 248](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6750) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6751) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2297)

> Favor rationi non repugnat; sed cum eadem convenire, et ab eadem oriri potest.

Selected references  [IIIp59](#iiip59) · [IIIp3](#iiip3) · [IVp37](#ivp37) · [IIIp11](#iiip11) · [IIIad19](#iiiad19)

~~~text
CompatibleWithReason(Favour) ∧ Possible(ArisesFromReason(Favour))
~~~

### IVp52

[Latin · p. 248](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6770) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6772) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2302)

> Acquiescentia in se ipso ex ratione oriri potest, et ea sola acquiescentia, quae ex ratione oritur, summa est, quae potest dari.

One claim concerns the possible origin of self-contentment in reason. The word “sola” then restricts which self-contentment can be the highest.

Selected references  [IIIp3](#iiip3) · [IIp40](#iip40) · [IIp43](#iip43) · [IIId2](#iiid2) · [IIIad25](#iiiad25)

~~~text
Possible(∃ y, SelfContentment(y) ∧ ArisesFromReason(y)) ∧ (∀ x,
HighestSelfContentment(x) → ArisesFromReason(x))
~~~

### IVp53

[Latin · p. 249](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6795) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6796) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2307)

> Humilitas virtus non est, sive ex ratione non oritur.

Selected references  [IIIp7](#iiip7) · [IIIp55](#iiip55) · [IVp26](#ivp26) · [IIIad26](#iiiad26)

~~~text
¬Virtue(Humility) ∧ ¬ArisesFromReason(Humility)
~~~

### IVp54

[Latin · p. 250](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6813) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6815) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2311)

> Poenitentia virtus non est, sive ex ratione non oritur; sed is, quem facti poenitet, bis miser, seu impotens est.

Selected references  [IVp53](#ivp53) · [IIIad27](#iiiad27)

~~~text
∀ m, ¬Virtue(Repentance) ∧ ¬ArisesFromReason(Repentance) ∧ (Repents(m) →
DoublyPowerless(m))
~~~

### IVp55

[Latin · p. 250](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6834) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6835) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2316)

> Maxima Superbia, vel Abjectio est maxima sui ignorantia.

Selected references  [IIIad28](#iiiad28) · [IIIad29](#iiiad29)

~~~text
∀ m, (ExtremePride(m) ∨ ExtremeSelfAbasement(m)) → ExtremeSelfIgnorance(m)
~~~

### IVp56

[Latin · p. 250](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6837) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6840) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2321)

> Maxima Superbia, vel Abjectio maximam animi impotentiam indicat.

Selected references  [IVp22](#ivp22) · [IVp24](#ivp24) · [IIp43](#iip43) · [IVd8](#ivd8) · [IVp55](#ivp55)

~~~text
∀ m, (ExtremePride(m) ∨ ExtremeSelfAbasement(m)) → IndicatesExtremeMentalImpotence(m)
~~~

### IVp57

[Latin · p. 251](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6858) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6859) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2326)

> Superbus parasitorum, seu adulatorum praesentiam amat, generosorum autem odit.

Selected references  [IIIp13](#iiip13) · [IIIad28](#iiiad28) · [IIIad6](#iiiad6)

~~~text
∀ m, Proud(m) → LikesFlatterersPresent(m) ∧ HatesGenerousPresent(m)
~~~

### IVp58

[Latin · p. 253](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6912) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6913) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2331)

> Gloria rationi non repugnat, sed ab ea oriri potest.

Selected references  [IVp37](#ivp37) · [IIIad30](#iiiad30)

~~~text
CompatibleWithReason(Glory) ∧ Possible(ArisesFromReason(Glory))
~~~

### IVp59

[Latin · p. 254](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit6949) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem6951) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2336)

> Ad omnes actiones, ad quas ex affectu, qui passio est, determinamur, possumus absque eo a ratione determinari.

Selected references  [IIIp3](#iiip3) · [IIId2](#iiid2) · [IVp41](#ivp41) · [IVp43](#ivp43) · [IVp45](#ivp45) · [IVp19](#ivp19)

~~~text
∀ m x, DeterminedToActionByPassion(m,x) →
Possible(DeterminedByReasonWithoutPassion(m,x))
~~~

### IVp60

[Latin · p. 255](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7001) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7006) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2341)

> Cupiditas, quae oritur ex Laetitia, vel Tristitia, quae ad unam, vel ad aliquot, non autem ad omnes Corporis partes refertur, rationem utilitatis totius hominis non habet.

Selected references  [IVp6](#ivp6) · [IIIp6](#iiip6) · [IIIp7](#iiip7) · [IIIp12](#iiip12)

~~~text
∀ d m, DesireFromPartialJoyOrSadness(d,m) → ¬ConsidersWholeAdvantage(d,m)
~~~

### IVp61

[Latin · p. 256](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7025) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7026) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2346)

> Cupiditas, quae ex ratione oritur, excessum habere nequit.

Selected references  [IIIp3](#iiip3) · [IIId2](#iiid2) · [IIIad1](#iiiad1)

~~~text
∀ d, RationalDesire(d) → ¬Possible(Excessive(d))
~~~

### IVp62

[Latin · p. 257](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7041) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7043) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2350)

> Quatenus Mens ex rationis dictamine res concipit, aeque afficitur, sive idea sit rei futurae, vel praeteritae, sive praesentis.

Selected references  [IIp44](#iip44) · [IIp43](#iip43) · [IIp41](#iip41) · [IId4](#iid4)

~~~text
∀ a b, RationalTemporalVariants(a,b) → EquallyAffected(a,b)
~~~

### IVp63

[Latin · p. 258](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7079) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7080) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2354)

> Qui Metu ducitur, et bonum, ut malum vitet, agit, is ratione non ducitur.

Selected references  [IIIp3](#iiip3) · [IIIp59](#iiip59) · [IIIad13](#iiiad13)

~~~text
∀ m, GuidedByFear(m) ∧ DoesGoodToAvoidEvil(m) → ¬GuidedByReason(m)
~~~

### IVp64

[Latin · p. 259](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7109) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7110) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2359)

> Cognitio mali cognitio est inadaequata.

Selected references  [IVp8](#ivp8) · [IIIp6](#iiip6) · [IIIp7](#iiip7) · [IIId2](#iiid2) · [IIIp3](#iiip3) · [IIp29](#iip29) · [IIIad3](#iiiad3)

~~~text
∀ k, KnowledgeOfEvilToken(k) → InadequateCognition(k)
~~~

### IVp65

[Latin · p. 259](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7121) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7122) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2363)

> De duobus bonis majus, et de duobus malis minus ex rationis ductu sequemur.

Selected references  [IVp63](#ivp63)

~~~text
∀ m x y, GuidedByReason(m) → (GreaterGood(x,y) → Prefers(m,x,y)) ∧ (LesserEvil(x,y) →
Prefers(m,x,y))
~~~

### IVp66

[Latin · p. 260](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7137) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7139) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2368)

> Bonum majus futurum prae minore praesenti, et malum praesens minus prae majori futuro ex rationis ductu appetemus.

Selected references  [IVp62](#ivp62) · [IVp65](#ivp65)

~~~text
∀ m x y, GuidedByReason(m) → (GreaterFutureGoodVsPresent(x,y) → Prefers(m,x,y)) ∧
(LesserPresentEvilVsFuture(x,y) → Prefers(m,x,y))
~~~

**Target** · [Preference across times](../corpus/ethics/Bridges.lean#L149)

### IVp67

[Latin · p. 261](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7162) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7164) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2374)

> Homo liber de nulla re minus, quam de morte cogitat, et ejus sapientia non mortis, sed vitae meditatio est.

Selected references  [IVp63](#ivp63) · [IVp24](#ivp24)

~~~text
∀ m, FreeHuman(m) → ThinksLeastOf(m,Death) ∧ MeditatesOnLifeNotDeath(m)
~~~

### IVp68

[Latin · p. 261](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7171) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7173) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2379)

> Si homines liberi nascerentur, nullum boni, et mali formarent conceptum, quamdiu liberi essent.

The scholium explicitly calls the hypothesis false. The implication records what the demonstration draws from being born and remaining free. It makes no assertion that such a person exists.

Selected references  [IVp64](#ivp64)

~~~text
∀ m, BornFreeAndStillFree(m) → ¬FormsConceptOfGoodOrEvil(m)
~~~

### IVp69

[Latin · p. 262](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7202) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7203) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2383)

> Hominis liberi virtus aeque magna cernitur in declinandis, quam in superandis periculis.

Selected references  [IVp7](#ivp7) · [IVp5](#ivp5) · [IVp3](#ivp3) · [IIIp59](#iiip59) · [IIIad40](#iiiad40) · [IIIad41](#iiiad41)

~~~text
∀ m, FreeHuman(m) → EqualVirtueInAvoidingAndOvercomingDanger(m)
~~~

### IVp70

[Latin · p. 262](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7220) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7223) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2387)

> Homo liber, qui inter ignaros vivit, eorum, quantum potest, beneficia declinare studet.

Selected references  [IIIp39](#iiip39) · [IIIp42](#iiip42) · [IVp37](#ivp37)

~~~text
∀ m, FreeAmongIgnorant(m) → TriesAsAbleToDeclineTheirBenefits(m)
~~~

### IVp71

[Latin · p. 263](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7246) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7247) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2391)

> Soli homines liberi erga invicem gratißimi sunt.

Selected references  [IVp35](#ivp35) · [IVp37](#ivp37) · [IIIad34](#iiiad34)

~~~text
∀ m n, MostGratefulToEachOther(m,n) → FreeHuman(m) ∧ FreeHuman(n)
~~~

### IVp72

[Latin · p. 264](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7267) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7268) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2396)

> Homo liber nunquam dolo malo, sed semper cum fide agit.

Selected references  [IVp24](#ivp24) · [IVp31](#ivp31)

~~~text
∀ m, FreeHuman(m) → NeverActsDeceitfully(m) ∧ AlwaysActsInGoodFaith(m)
~~~

### IVp73

[Latin · p. 264](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7285) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7289) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2401)

> Homo qui ratione ducitur, magis in civitate, ubi ex communi decreto vivit, quam in solitudine, ubi sibi soli obtemperat, liber est.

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

[Latin · p. 281](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7713) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7716) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2405)

> Prout cogitationes, rerumque ideae ordinantur, et concatenantur in Mente, ita corporis affectiones, seu rerum imagines ad amussim ordinantur, et concatenantur in Corpore.

Selected references  [IIp7](#iip7) · [IIp6](#iip6) · [IIp18](#iip18) · [IIIp2](#iiip2)

~~~text
∀ m, HumanMind(m) → SameOrderingOfThoughtsAndBodilyAffections(m,BodyOf(m))
~~~

### Vp2

[Latin · p. 281](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7725) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7731) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2410)

> Si animi commotionem, seu affectum a causae externae cogitatione amoveamus, et aliis jungamus cogitationibus, tum Amor, seu Odium erga causam externam, ut et animi fluctuationes, quae ex his affectibus oriuntur, destruentur.

Selected references  [IIIad6](#iiiad6) · [IIIad7](#iiiad7)

~~~text
∀ a x, DetachedAndReassociated(a,x) → DissolvedLoveHateAndVacillationToward(a,x)
~~~

### Vp3

[Latin · p. 282](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7737) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7739) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2415)

> Affectus, qui passio est, desinit esse passio, simulatque ejus claram, et distinctam formamus ideam.

Selected references  [IIp21](#iip21) · [IIIp3](#iiip3) · [IIIgd1](#iiigd1)

Related tests  [SPN-105](texts/Spinoza.md#spn-105) · [SPN-127](texts/Spinoza.md#spn-127)

~~~text
∀ a m t, Passion(a) ∧ FormsClearDistinctIdeaAt(m,a,t) → CeasesToBePassiveAt(a,t)
~~~

### Vp4

[Latin · p. 282](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7748) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7750) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2420)

> Nulla est Corporis affectio, cujus aliquem clarum, et distinctum non possumus formare conceptum.

The word “aliquem” leaves room for some clear and distinct conception. The proposed concept is one we form in the possible case. The formula makes no demand for exhaustive knowledge of the affection.

Selected references  [IIp38](#iip38) · [IIp12](#iip12) · [IIp13](#iip13) · [IIlem2](#iilem2)

Related tests  [SPN-106](texts/Spinoza.md#spn-106) · [SPN-107](texts/Spinoza.md#spn-107)

~~~text
∀ e, BodilyAffection(e) → Possible(∃ i, FormedByUsAsConceptOf(i,e) ∧
ClearDistinctConceptOf(i,e))
~~~

### Vp5

[Latin · p. 284](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7803) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7806) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2425)

> Affectus erga rem, quam simpliciter, et non ut necessariam, neque ut possibilem, neque ut contingentem imaginamur, caeteris paribus, omnium est maximus.

Selected references  [IIIp49](#iiip49) · [IVp11](#ivp11) · [IIp35](#iip35)

~~~text
∀ a b, SimplyImaginedWithoutModalQualification(a) ∧ OtherThingsEqual(a,b) →
AtLeastAsStrong(a,b)
~~~

### Vp6

[Latin · p. 284](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7817) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7819) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2430)

> Quatenus Mens res omnes, ut necessarias intelligit, eatenus majorem in affectus potentiam habet, seu minus ab iisdem patitur.

Selected references  [Ip29](#ip29) · [Ip28](#ip28) · [Vp5](#vp5) · [IIIp48](#iiip48)

~~~text
∀ m n, UnderstandsMoreAsNecessary(m,n) → MorePowerOverAffects(m,n) ∧ SuffersLess(m,n)
~~~

### Vp7

[Latin · p. 285](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7841) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7844) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2435)

> Affectus, qui ex ratione oriuntur, vel excitantur, si ratio temporis habeatur, potentiores sunt iis, qui ad res singulares referuntur, quas ut absentes contemplamur.

Selected references  [IIp17](#iip17) · [IVp6](#ivp6) · [IVp9](#ivp9) · [IIp40](#iip40) · [IIp38](#iip38) · [Va1](#va1)

~~~text
∀ a b, RationalAffect(a) ∧ AffectTowardAbsentSingular(b) → StrongerOverTime(a,b)
~~~

### Vp8

[Latin · p. 286](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7867) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7868) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2440)

> Quo affectus aliquis a pluribus causis simul concurrentibus excitatur, eo major est.

Selected references  [IIIp7](#iiip7) · [IVp5](#ivp5)

~~~text
∀ a b, MoreConcurrentExcitingCauses(a,b) → Stronger(a,b)
~~~

### Vp9

[Latin · p. 286](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7874) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7879) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2444)

> Affectus, qui ad plures, et diversas causas refertur, quas Mens cum ipso affectu simul contemplatur, minus noxius est, et minus per ipsum patimur, et erga unamquamque causam minus afficimur, quam alius aeque magnus affectus, qui ad unam solam, vel pauciores causas refertur.

Selected references  [IVp26](#ivp26) · [IVp27](#ivp27) · [IIIp7](#iiip7) · [IIp11](#iip11) · [IIIp48](#iiip48)

~~~text
∀ a b, EqualIntensity(a,b) ∧ MoreDistinctCausesConsideredTogether(a,b) →
LessHarmful(a,b) ∧ LessPassiveUnder(a,b) ∧ LessPerCause(a,b)
~~~

### Vp10

[Latin · p. 287](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7897) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7900) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2450)

> Quamdiu affectibus, qui nostrae naturae sunt contrarii, non conflictamur, tamdiu potestatem habemus ordinandi, et concatenandi Corporis affectiones secundum ordinem ad intellectum.

Selected references  [IVp30](#ivp30) · [IVp27](#ivp27) · [IVp26](#ivp26) · [IIp40](#iip40) · [IIp47](#iip47) · [Vp1](#vp1)

~~~text
∀ m t, UntroubledByContraryAffects(m,t) → CanOrderBodilyAffectionsByIntellect(m,t)
~~~

### Vp11

[Latin · p. 289](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7984) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7986) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2455)

> Quo imago aliqua ad plures res refertur, eo frequentior est, seu saepius viget, et Mentem magis occupat.

Selected references  [Vp8](#vp8)

~~~text
∀ x y, ImageRelatedToMoreThings(x,y) → MoreFrequent(x,y) ∧ OccupiesMindMore(x,y)
~~~

### Vp12

[Latin · p. 289](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit7992) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem7994) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2460)

> Rerum imagines facilius imaginibus, quae ad res referuntur, quas clare, et distincte intelligimus, junguntur, quam aliis.

The image to be associated is held fixed. The comparison concerns the ease of joining it to an image of something clearly understood and the ease of joining it to another image.

Selected references  [IIp40](#iip40) · [Vp11](#vp11) · [IIp18](#iip18)

~~~text
∀ i x y, Image(i) ∧ ImageOfClearlyUnderstoodObject(x) ∧ OtherImage(y) →
MoreEasilyJoinedToThan(i,x,y)
~~~

### Vp13

[Latin · p. 290](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8005) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8006) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2465)

> Quo imago aliqua pluribus aliis juncta est, eo saepius viget.

Selected references  [IIp18](#iip18)

~~~text
∀ x y, LinkedToMoreImages(x,y) → MoreFrequent(x,y)
~~~

### Vp14

[Latin · p. 290](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8009) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8011) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2469)

> Mens efficere potest, ut omnes Corporis affectiones, seu rerum imagines ad Dei ideam referantur.

Selected references  [Vp4](#vp4) · [Ip15](#ip15)

Related tests  [SPN-108](texts/Spinoza.md#spn-108)

~~~text
∀ m, Mind(m) → Possible(∀ e, BodilyAffectionOf(e,m) → ReferredToIdeaOfGod(m,e))
~~~

### Vp15

[Latin · p. 290](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8015) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8017) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2474)

> Qui se, suosque affectus clare, et distincte intelligit, Deum amat, et eo magis, quo se, suosque affectus magis intelligit.

Selected references  [IIIp53](#iiip53) · [Vp14](#vp14) · [IIIad6](#iiiad6)

Related tests  [SPN-109](texts/Spinoza.md#spn-109)

~~~text
∀ m, ClearlyUnderstandsSelfAndAffects(m) → Loves(m,God) ∧ LoveTracksUnderstanding(m,God)
~~~

### Vp16

[Latin · p. 290](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8023) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8024) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2479)

> Hic erga Deum Amor Mentem maxime occupare debet.

Selected references  [Vp14](#vp14) · [Vp15](#vp15) · [Vp11](#vp11)

~~~text
∀ a, LoveFromClearSelfUnderstanding(a) → Necessary(OccupiesMindMost(a))
~~~

### Vp17

[Latin · p. 291](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8029) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8031) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2484)

> Deus expers est passionum, nec ullo Laetitiae, aut Tristitiae affectu afficitur.

Selected references  [IIp32](#iip32) · [IId4](#iid4) · [Ip20](#ip20) · [IIIgd1](#iiigd1) · [IIIad2](#iiiad2) · [IIIad3](#iiiad3)

Related tests  [SPN-110](texts/Spinoza.md#spn-110)

~~~text
Passionless(God) ∧ ¬AffectedBy(God,Joy) ∧ ¬AffectedBy(God,Sadness)
~~~

### Vp18

[Latin · p. 291](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8043) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8044) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2489)

> Nemo potest Deum odio habere.

Selected references  [IIp46](#iip46) · [IIp47](#iip47) · [IIIp3](#iiip3) · [IIIp59](#iiip59) · [IIIad7](#iiiad7)

~~~text
∀ m, Human(m) → ¬Possible(Hates(m,God))
~~~

### Vp19

[Latin · p. 292](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8060) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8061) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2494)

> Qui Deum amat, conari non potest, ut Deus ipsum contra amet.

Selected references  [Vp17](#vp17) · [IIIp19](#iiip19) · [IIIp28](#iiip28)

~~~text
∀ m, Loves(m,God) → ¬Possible(StrivesForReciprocalLove(m,God))
~~~

### Vp20

[Latin · p. 292](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8066) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8069) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2499)

> Hic erga Deum Amor, neque Invidiae, neque Zelotypiae affectu iniquinari potest; sed eo magis fovetur, quo plures homines eodem Amoris vinculo cum Deo junctos imaginamur.

Selected references  [IVp28](#ivp28) · [IVp36](#ivp36) · [IVp37](#ivp37) · [Vp18](#vp18) · [IIIp35](#iiip35) · [IIIp31](#iiip31) · [IIIad23](#iiiad23)

~~~text
∀ a, LoveFromClearSelfUnderstanding(a) → ¬Possible(TaintedByEnvyOrJealousy(a)) ∧
StrengthenedByImaginedFellowship(a)
~~~

### Vp21

[Latin · p. 294](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8152) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8154) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2504)

> Mens nihil imaginari potest, neque rerum praeteritarum recordari, nisi durante Corpore.

Imagining and remembering depend on the body’s actual duration. The formula concerns the exercise of either capacity at a time. It leaves open what else might remain of the mind.

Selected references  [IIp8](#iip8) · [IIp26](#iip26) · [IIp17](#iip17) · [IIp18](#iip18)

Related tests  [SPN-111](texts/Spinoza.md#spn-111)

~~~text
∀ m t, ImaginesOrRemembersAt(m,t) → BodyEnduresAt(BodyOf(m),t)
~~~

**Countermodel** · [Change recall while fixing the eternal remainder](../corpus/ethics/Models.lean#L145)

### Vp22

[Latin · p. 295](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8165) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8167) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2509)

> In Deo tamen datur necessario idea, quae hujus, et illius Corporis humani essentiam sub aeternitatis specie exprimit.

Selected references  [Ip25](#ip25) · [Ia4](#ia4) · [Ip16](#ip16) · [IIp3](#iip3)

~~~text
∀ b, HumanBody(b) → Necessary(∃ i, IdeaInGod(i) ∧ ExpressesEternalAspectOfEssence(i,b))
~~~

### Vp23

[Latin · p. 295](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8174) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8176) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2514)

> Mens humana non potest cum Corpore absolute destrui; sed ejus aliquid remanet, quod aeternum est.

An eternal remainder of the mind is affirmed. The predicate RemainsOf leaves its relation to memory open, as the comparison with Vp21 shows.

Selected references  [Vp22](#vp22) · [IIp13](#iip13) · [IIp8](#iip8)

Related tests  [SPN-112](texts/Spinoza.md#spn-112) · [SPN-113](texts/Spinoza.md#spn-113)

~~~text
∀ m, HumanMind(m) → ¬Possible(WhollyDestroyedWithBody(m)) ∧ (∃ x, RemainsOf(x,m) ∧
Eternal(x))
~~~

**Consequence** · [An eternal remainder without recall](../corpus/ethics/Bridges.lean#L165)

### Vp24

[Latin · p. 296](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8210) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8212) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2519)

> Quo magis res singulares intelligimus, eo magis Deum intelligimus.

Selected references  [Ip25](#ip25)

~~~text
∀ m n, MoreUnderstandingOfSingulars(m,n) → MoreUnderstandingOfGod(m,n)
~~~

### Vp25

[Latin · p. 296](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8214) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8215) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2523)

> Summus Mentis conatus, summaque virtus est res intelligere tertio cognitionis genere.

Selected references  [IIp40](#iip40) · [Vp24](#vp24) · [IVp28](#ivp28) · [IVd8](#ivd8) · [IIIp7](#iiip7)

Related tests  [SPN-114](texts/Spinoza.md#spn-114)

~~~text
HighestStrivingOfMind = ThirdKindUnderstanding ∧ HighestVirtueOfMind =
ThirdKindUnderstanding
~~~

### Vp26

[Latin · p. 297](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8226) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8228) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2528)

> Quo Mens aptior est ad res tertio cognitionis genere intelligendum, eo magis cupit, res eodem hoc cognitionis genere intelligere.

Selected references  [IIIad1](#iiiad1)

~~~text
∀ m n, MoreAptForThirdKind(m,n) → GreaterDesireForThirdKind(m,n)
~~~

### Vp27

[Latin · p. 297](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8234) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8235) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2532)

> Ex hoc tertio cognitionis genere summa, quae dari potest, Mentis acquiescentia oritur.

Selected references  [IVp28](#ivp28) · [Vp25](#vp25) · [Vp24](#vp24) · [IIp43](#iip43) · [IIIad2](#iiiad2) · [IIIad25](#iiiad25)

Related tests  [SPN-115](texts/Spinoza.md#spn-115)

~~~text
∀ m, ThirdKindUnderstandingIn(m) → HighestSelfContentmentArises(m)
~~~

### Vp28

[Latin · p. 297](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8247) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8249) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2536)

> Conatus, seu Cupiditas cognoscendi res tertio cognitionis genere, oriri non potest ex primo, at quidem ex secundo cognitionis genere.

Selected references  [IIp40](#iip40) · [IIIad1](#iiiad1)

Related tests  [SPN-116](texts/Spinoza.md#spn-116)

~~~text
¬Possible(Generates(FirstKindKnowledge,DesireForThirdKind)) ∧
Possible(Generates(SecondKindKnowledge,DesireForThirdKind))
~~~

### Vp29

[Latin · p. 298](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8263) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8266) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2542)

> Quicquid Mens sub specie aeternitatis intelligit, id ex eo non intelligit, quod Corporis praesentem actualem existentiam concipit, sed ex eo, quod Corporis essentiam concipit sub specie aeternitatis.

Selected references  [Vp21](#vp21) · [IIp26](#iip26) · [Id8](#id8) · [IIp44](#iip44) · [Vp23](#vp23) · [IIp13](#iip13)

~~~text
∀ m x, UnderstandsEternally(m,x) → ThroughEternalBodilyEssence(m,x) ∧
¬ThroughPresentBodilyExistence(m,x)
~~~

### Vp30

[Latin · p. 299](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8293) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8296) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2547)

> Mens nostra, quatenus se, et Corpus sub aeternitatis specie cognoscit, eatenus Dei cognitionem necessario habet, scitque se in Deo esse, et per Deum concipi.

Selected references  [Id8](#id8)

~~~text
∀ m, KnowsSelfAndBodyEternally(m) → Necessary(Knows(m,God)) ∧ KnowsInAndThroughGod(m)
~~~

### Vp31

[Latin · p. 299](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8304) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8306) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2552)

> Tertium cognitionis genus pendet a Mente, tanquam a formali causa, quatenus Mens ipsa aeterna est.

Selected references  [Vp29](#vp29) · [Vp21](#vp21) · [Vp23](#vp23) · [Vp30](#vp30) · [IIp46](#iip46) · [IIp40](#iip40) · [IIId1](#iiid1)

~~~text
∀ k m, ThirdKindKnowledgeOf(k,m) → FormalCauseAsEternal(m,k)
~~~

### Vp32

[Latin · p. 300](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8332) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8334) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2556)

> Quicquid intelligimus tertio cognitionis genere, eo delectamur, et quidem concomitante idea Dei, tanquam causa.

Selected references  [Vp27](#vp27) · [Vp30](#vp30) · [IIIad25](#iiiad25)

Related tests  [SPN-117](texts/Spinoza.md#spn-117)

~~~text
∀ m x, UnderstandsByThirdKind(m,x) → DelightsIn(m,x) ∧
AccompaniedByIdeaOfGodAsCause(m,x)
~~~

### Vp33

[Latin · p. 300](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8347) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8350) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2561)

> Amor Dei intellectualis, qui ex tertio cognitionis genere oritur, est aeternus.

Selected references  [Vp31](#vp31) · [Ia3](#ia3)

Related tests  [SPN-118](texts/Spinoza.md#spn-118)

~~~text
∀ a, IntellectualLoveFromThirdKind(a) → Eternal(a)
~~~

### Vp34

[Latin · p. 301](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8364) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8365) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2565)

> Mens non nisi durante corpore obnoxia est affectibus, qui ad paßiones referuntur.

Selected references  [IIp17](#iip17) · [IIp16](#iip16) · [Vp21](#vp21) · [IIIgd1](#iiigd1)

~~~text
∀ m t, SubjectToPassionsAt(m,t) → BodyEnduresAt(BodyOf(m),t)
~~~

**Target** · [Embodied passions](../corpus/ethics/Bridges.lean#L158)

### Vp35

[Latin · p. 302](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8384) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8385) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2569)

> Deus se ipsum Amore intellectuali infinito amat.

Selected references  [Id6](#id6) · [IId6](#iid6) · [IIp3](#iip3) · [Ip11](#ip11) · [Id1](#id1) · [Vp32](#vp32)

Related tests  [SPN-119](texts/Spinoza.md#spn-119)

~~~text
(∃ a, IntellectualLoveOf(a,God,God) ∧ Infinite(a))
~~~

### Vp36

[Latin · p. 302](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8391) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8396) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2573)

> Mentis Amor intellectualis erga Deum est ipse Dei Amor, quo Deus se ipsum amat, non quatenus infinitus est, sed quatenus per essentiam humanae Mentis, sub specie aeternitatis consideratam, explicari potest, hoc est, Mentis erga Deum Amor intellectualis pars est infiniti amoris, quo Deus se ipsum amat.

The identification with divine self-love carries a qualification about how that love is explained through the human mind’s essence. The second conjunct records the relation of part to whole.

Selected references  [Vp32](#vp32) · [IIIp3](#iiip3) · [Ip25](#ip25) · [IIp11](#iip11) · [Vp35](#vp35)

Related tests  [SPN-120](texts/Spinoza.md#spn-120) · [SPN-121](texts/Spinoza.md#spn-121)

~~~text
∀ m a, HumanMind(m) ∧ IntellectualLoveOfMindTowardGod(m,a) → a =
DivineSelfLoveAsExplainedThroughEternalEssenceOf(m) ∧ PartOf(a,InfiniteDivineLove)
~~~

### Vp37

[Latin · p. 303](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8437) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8441) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2579)

> Nihil in natura datur, quod huic Amori intellectuali sit contrarium, sive quod ipsum possit tollere.

Selected references  [Vp33](#vp33) · [Vp29](#vp29)

~~~text
∀ a x, IntellectualLoveFromThirdKind(a) ∧ Thing(x) → ¬ContraryTo(x,a) ∧
¬Possible(Removes(x,a))
~~~

### Vp38

[Latin · p. 304](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8452) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8455) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2584)

> Quo plures res secundo, et tertio cognitionis genere Mens intelligit, eo minus ipsa ab affectibus, qui mali sunt, patitur, et mortem minus timet.

Selected references  [IIp11](#iip11) · [Vp23](#vp23) · [Vp29](#vp29) · [Vp37](#vp37) · [IVp30](#ivp30)

Related tests  [SPN-122](texts/Spinoza.md#spn-122)

~~~text
∀ m n, MoreUnderstoodBySecondAndThirdKinds(m,n) → LessPassivityToBadAffects(m,n) ∧
LessFearOfDeath(m,n)
~~~

### Vp39

[Latin · p. 304](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8475) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8478) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2589)

> Qui Corpus ad plurima aptum habet, is Mentem habet, cujus maxima pars est aeterna.

Selected references  [IVp38](#ivp38) · [IVp30](#ivp30) · [Vp10](#vp10) · [Vp14](#vp14) · [Vp15](#vp15) · [Vp16](#vp16) · [Vp33](#vp33)

~~~text
∀ m, Human(m) ∧ HighlyCapableBody(BodyOf(m)) → GreatestPartEternal(MindOf(m))
~~~

### Vp40

[Latin · p. 306](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8515) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8517) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2594)

> Quo unaquaeque res plus perfectionis habet, eo magis agit, et minus patitur, et contra, quo magis agit, eo perfectior est.

Selected references  [IId6](#iid6) · [IIIp3](#iiip3)

~~~text
∀ x y, (MorePerfect(x,y) → MoreActive(x,y) ∧ LessPassive(x,y)) ∧ (MoreActive(x,y) →
MorePerfect(x,y))
~~~

### Vp41

[Latin · p. 306](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8539) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8542) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2599)

> Quamvis nesciremus, Mentem nostram aeternam esse, Pietatem tamen, et Religionem, et absolute omnia, quae ad Animositatem, et Generositatem referri ostendimus in Quarta Parte, prima haberemus.

The conclusion extends to everything shown in Part IV to fall under strength of mind and generosity. A quantified condition preserves that range within the counterfactual.

Selected references  [IVp22](#ivp22) · [IVp24](#ivp24)

Related tests  [SPN-123](texts/Spinoza.md#spn-123)

~~~text
EvenWithoutKnowingEternity(Primary(Piety) ∧ Primary(Religion) ∧ (∀ x,
RelatedInPartFourToStrengthOrGenerosity(x) → Primary(x)))
~~~

### Vp42

[Latin · p. 307](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#sit8576) · [Demonstratio](https://www.iliesi.cnr.it/spinoza/ethica/ethica_xhtml.html#dem8579) · [Lean 4 definition](../corpus/ethics/Ethica.lean#L2605)

> Beatitudo non est virtutis praemium, sed ipsa virtus; nec eadem gaudemus, quia libidines coërcemus; sed contra quia eadem gaudemus, ideo libidines coërcere possumus.

Spinoza gives the capacity to restrain the passions as a consequence of enjoying blessedness. The final pair of clauses distinguishes the actual restraint whose explanatory role he denies from the capacity whose source he identifies.

Selected references  [Vp36](#vp36) · [Vp32](#vp32) · [IIIp59](#iiip59) · [IIIp3](#iiip3) · [IVd8](#ivd8) · [Vp3](#vp3) · [Vp38](#vp38)

Related tests  [SPN-124](texts/Spinoza.md#spn-124) · [SPN-125](texts/Spinoza.md#spn-125) · [SPN-126](texts/Spinoza.md#spn-126) · [SPN-128](texts/Spinoza.md#spn-128) · [SPN-129](texts/Spinoza.md#spn-129) · [SPN-131](texts/Spinoza.md#spn-131) · [SPN-133](texts/Spinoza.md#spn-133) · [SPN-134](texts/Spinoza.md#spn-134)

~~~text
Blessedness = VirtueItself ∧ ¬RewardOf(Blessedness,VirtueItself) ∧
¬BecauseOf(EnjoyBlessedness,RestrainAppetites) ∧
BecauseOf(CanRestrainAppetites,EnjoyBlessedness)
~~~
