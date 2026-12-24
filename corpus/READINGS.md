# Reading the 56 cases in context

The C numbers identify the existing mathematical tests. Each entry starts with the passage and indicates what the corresponding test assumes or leaves open. The added proofs have their own names and audit.

## Kant · Critique of Pure Reason

### C01

A115–117, section III and the note at A117

At A115–117 Kant asks how sensibility, imagination and apperception cooperate in one experience. The note at A117 relates scattered empirical consciousness to one original consciousness. The common subject in this calculation is supplied at that point. The formula starts after the synthesis that makes such belonging possible.

[Original test · commonApperception](PhilosophyLean/KantCritiques.lean#L3961)

### C02

A177–178/B220, the principle of the analogies

Kant brings the apprehensions under rules that determine how appearances stand to one another in time. The Analogies take up persistence, succession and simultaneity. The numerical tag used here belongs to our illustration. Losing a tag cannot by itself explain the need for any particular rule.

[Original test · unitedYetUndetermined](PhilosophyLean/KantCritiques.lean#L7314)

### C03

A219–226/B266–273, the postulates of empirical thought

The second postulate connects actuality with the material conditions of experience. Perception of an effect can give access to something that is not immediately perceived. Closing a domain under given laws represents the reach of the inference after those laws have been specified.

[Original test · leastExtension](PhilosophyLean/KantCritiques.lean#L9582)

### C04

A225–226/B272–273, prior to perception and prior to experience

The attraction of iron filings makes Kant’s point about the timing of the judgment. We judge the magnetic matter to exist before perceiving it directly because we already have a perception linked to it by an empirical law. Remove that link and the indirect warrant goes with it.

[Original test · meetActual](PhilosophyLean/KantCritiques.lean#L9597)

### C05

A503/B531, the example of smell

At A503/B531 Kant changes the scope of the negation. A body with no smell can defeat both positive descriptions. The denial of the first description still holds of it. This prepares the distinction between contradictory and dialectically opposed judgments.

[Original test · neither](PhilosophyLean/KantCritiques.lean#L10550)

### C06

A504–506/B532–534, the magnitude of the world

In applying the example to the world Kant asks what entitled us to treat the series of appearances as an independently given whole. An indefinite continuation of the regress supplies no completed magnitude. The model isolates the presupposition shared by the two determinations.

[Original test · magnitude](PhilosophyLean/KantCritiques.lean#L10571)

## Kant · Critique of Practical Reason

### C07

Preface, pp. 4–5 n. See also §5, pp. 51–52.

Kant calls freedom the ground of the being of the moral law at AA 5:4 n. The later problem at AA 5:28–29 starts conditionally from the form of legislation. Varying a desire is our test of dependence. It presupposes that the law applies across the situations being compared.

[Original test · ratioEssendi](PhilosophyLean/KantCritiques.lean#L1641)

### C08

Preface, pp. 4–5 and note. See §6 n., pp. 52–54, and §7 n., p. 56.

The note at AA 5:4 gives the converse order for cognition. Under threat the witness judges himself capable of refusing because he recognises a duty. The two interpretations considered below compare theoretical evidence. The speaker’s own judgment is treated separately in threatenedWitness.

[Original test · ratioCognoscendi](PhilosophyLean/KantCritiques.lean#L1654) · [threatenedWitness](Passages.lean#L24)

### C09

Comparison for the note on p. 5. See also pp. 9–10.

Kant restricts what theoretical cognition can establish about freedom. We hold a record of antecedents fixed as a test of that restriction. The formal construction leaves the assignment of legislative authority free, so it cannot establish the practical reality of freedom.

[Original test · sameHistory](PhilosophyLean/KantCritiques.lean#L1698)

## Kant · Critique of the Power of Judgment

### C10

§§55–57, pp. 228–234, especially pp. 231–234

The antinomy arises because a judgment of taste solicits agreement even though a proof cannot compel assent. The difference between contesting a judgment and settling it by proof motivates the two uses of concept in §57.

[Original test · antinomyOfTaste](PhilosophyLean/KantCritiques.lean#L1196) · [dispute](Passages.lean#L42)

### C11

§57, pp. 232–234, why an obscure concept of perfection will not suffice

Kant considers whether an obscure concept of perfection could ground taste. Such a concept would still be determinable in principle. The proposed route to clarification below spells out a consequence required of that rival account.

[Original test · indeterminable](PhilosophyLean/KantCritiques.lean#L9247) · [dispute](Passages.lean#L42)

### C12

§57, pp. 233–236, resolving the conflict and identifying its ground

Kant can dissolve the contradiction by allowing an indeterminate ground. His suggestion of a supersensible substrate has a further interpretive role. A consistency argument on its own does not select the referent of that suggestion.

[Original test · resolutionWithoutIdentification](PhilosophyLean/KantCritiques.lean#L9273) · [dispute](Passages.lean#L42)

## Hegel · Phenomenology of Spirit

### C13

IV.A, GW 9, 109–114

Each consciousness sees the other acting as it acts and does what it demands of the other. Restricting a relation to its symmetric part preserves directed acts. The recognition of the other as recognising still requires an account of what each sees.

[Original test · mutual_maximal](PhilosophyLean/HegelSpiritRight.lean#L260) · [responseAtIssue](RevisitHegel.lean#L26)

### C14

IV.A, GW 9, 110–114

At GW 9, 112–114 the positions come apart. What the lord requires from the other and what he does himself are different. Removing the order of the names erases who meets a demand in this particular representation.

[Original test · one_sided](PhilosophyLean/HegelSpiritRight.lean#L268) · [responseAtIssue](RevisitHegel.lean#L26)

### C15

IV.A, GW 9, 112

Each risks life to demonstrate independence from it. Death removes the living consciousness from which acknowledgment was sought. Requiring a surviving participant on both sides expresses why the test defeats its own purpose.

[Original test · death_breaks_recognition](PhilosophyLean/HegelSpiritRight.lean#L275) · [pastAndPresent](RevisitHegel.lean#L39)

## Hegel · Encyclopedia of the Philosophical Sciences

### C16

§§574–577, the three middle terms

Hegel presents the syllogisms successively. What serves as middle changes from nature to spirit to the self-knowing idea. Cycling labels only recovers all three presentations when a rule connecting the distinct mediations has been supplied.

[Original test · circleCriterion](PhilosophyLean/HegelLogicSystem.lean#L1251) · [severalPresentations](RevisitHegel.lean#L59)

### C17

§§15, 189, 574–577, testing the circle

In §15 each part is itself a whole, developing further and breaking its own limits. A return to the first term can miss that development. The finite circuit tests a reading of return as traversal.

[Original test · oneReturnIsInsufficient](PhilosophyLean/HegelLogicSystem.lean#L1262) · [severalPresentations](RevisitHegel.lean#L59)

### C18

§§15, 574–577, conditions on the content of the system

The final syllogism makes the idea itself the middle. A test for preserving individual determinations depends on a prior account of which determinations the development must preserve. No criterion for that selection comes from a cycle of names.

[Original test · allLegsFaithful](PhilosophyLean/HegelLogicSystem.lean#L1270) · [severalPresentations](RevisitHegel.lean#L59)

## Hegel · Elements of the Philosophy of Right

### C19

§245, first printing, p. 233

In §245 providing more work would increase the quantity of goods in a society already facing overproduction and insufficient consumption. The calculation assumes how much extra demand accompanies that production. The chapter on civil society supplies no constant rate.

[Original test · excess_grows](PhilosophyLean/HegelSpiritRight.lean#L5475) · [workAndConsumption](RevisitHegel.lean#L88)

### C20

§245, first printing, pp. 232–233

Maintenance without work would deprive beneficiaries of the mediation of their subsistence by work and its accompanying sense of independence. Counting transfers can assess material provision while leaving this objection intact.

[Original test · relief_condition](PhilosophyLean/HegelSpiritRight.lean#L5486) · [workAtAnyDemand](RevisitHegel.lean#L103)

### C21

§245 and remark, first printing, p. 233

The two expedients in §245 respond to the difficulty within civil society. The following paragraphs turn to markets outside it. Keeping demand fixed for a calculation restricts the scope of the proposed remedy.

[Original test · work_alone](PhilosophyLean/HegelSpiritRight.lean#L5499) · [workAtAnyDemand](RevisitHegel.lean#L103)

## Hegel · Science of Logic

### C22

GW 11, 33, 36–38, the argument from the absolute beginning

The demand for an immediate beginning excludes determinations that presuppose mediation. The two familiar forms of difference are one account of how mediation could enter. An open family of modes lets the proof display exactly where coverage is needed.

[Original test · unmediatedBeginning](PhilosophyLean/HegelLogicSystem.lean#L92) · [beginningWithOpenModes](RevisitHegel.lean#L124)

### C23

GW 11, 33, 43–45, from the absolute beginning to sameness of content

The descriptions of pure being and pure nothing each withhold determinate content. Agreement on the recorded marks follows. The names still occupy different places in the exposition.

[Original test · fromOpeningToSameness](PhilosophyLean/HegelLogicSystem.lean#L124) · [forcedDestination](RevisitHegel.lean#L140)

### C24

GW 11, 44–45, sameness of content and transition

At GW 11, 44–45 Hegel speaks of each having already passed into the other. He subsequently rejects taking the terms as independently subsisting. The two freely selected relations below measure how little our bare list of marks says about this movement. The later test concerns a rule required to respect those marks.

[Original test · transitionUnderdetermined](PhilosophyLean/HegelLogicSystem.lean#L153) · [forcedDestination](RevisitHegel.lean#L140) · [twoPositions](RevisitHegel.lean#L159)

## Frege · The Foundations of Arithmetic

### C25

§88, pp. 100–101, especially p. 100 n. ** (Gutenberg n. 103). Compare §§74–78

Frege questions the idea that an analytic judgment merely extracts a mark from a subject concept. His geometrical comparison concerns the boundaries drawn by definitions. The footnote also covers disjunction. The test with zero and one uses earlier definitions to illustrate that argument.

[Original test · newBoundary](PhilosophyLean/FregeRussellBooks.lean#L4322)

### C26

§88, the limits of combining marks

Frege names continuity as a case in which the determinations work together. This pair of functions is our example of how assigning the same range can fail to capture the way inputs and outputs covary.

[Original test · richerTest](PhilosophyLean/FregeRussellBooks.lean#L11934)

### C27

§§88–90, original pp. 100–103 (PDF 123–126)

The point of §88 is that several definitions can jointly yield a consequence one cannot read off a list of marks. We use the dependence of one neighbourhood choice on another to illustrate this. Frege gives no neighbourhood proof of composition in §§88–90.

[Original test · composite](PhilosophyLean/FregeRussellBooks.lean#L11918)

### C28

§§88, 90, the preimage formulation

In our reconstruction of the example in §88 the order of the quantifiers matters. Replacing a neighbourhood contained in an inverse image with the whole inverse image uses upward closure. This is a requirement of the chosen mathematical language.

[Original test · inverseImage](PhilosophyLean/FregeRussellBooks.lean#L11948)

### C29

§90, testing the abbreviated formulation

The singleton family tests our abbreviation in case 28. It deliberately lacks upward closure. At §90 Frege is assessing the work still required to show that arithmetic is analytic. The example below concerns only our modern rendering of continuity.

[Original test · expansionLimit](PhilosophyLean/FregeRussellBooks.lean#L11958)

## Russell · Introduction to Mathematical Philosophy

### C30

Chapter XIV, p. 147, incompatibility

Russell chooses incompatibility as one possible primitive after describing truth functions. Reusing one argument gives negation, which in turn makes the other definitions available. He also mentions joint falsehood as an alternative primitive.

[Original test · incompatibilityBasis](PhilosophyLean/FregeRussellBooks.lean#L1080)

### C31

Chapter XIV, p. 148, principle (4)

A written disjunction puts its arguments in an order. Russell needs an explicit permutation to put a conditional in the order required by a later detachment. The fourth principle supplies that permutation inside the expression.

[Original test · fourth](PhilosophyLean/FregeRussellBooks.lean#L12037)

### C32

Chapter XIV, p. 149, principle (5)

The fifth principle permits one disjunct to be held fixed while an implication changes the other. Substituting the negation of the first antecedent prepares the conditional used as a premise on page 149.

[Original test · fifth](PhilosophyLean/FregeRussellBooks.lean#L12043)

### C33

Chapter XIV, pp. 149–150

Russell gives this proof to explain two uses of a principle of deduction. The instance of the fifth supplies a substantive premise. The instance of the fourth supplies the implication by which that premise is used.

[Original test · ordered_chain](PhilosophyLean/FregeRussellBooks.lean#L12048)

### C34

Compare chapter XIV, pp. 149–150

Our shorter proof starts with the two implications available separately. Russell is deriving a single nested implication from his stock of principles. Changing the available premises changes what the example teaches about detachment.

[Original test · implicationChain](PhilosophyLean/FregeRussellBooks.lean#L1099)

## Wittgenstein · Tractatus Logico-Philosophicus

### C35

4.01–4.0141, German PDF 110–111, English PDF 41–42

At 4.013–4.0141 the visible differences among signs prompt a question about their shared logical structure. Wittgenstein explains the internal similarity by a general rule of projection. The function here tests one condition on a rule for reading signs.

[Original test · usableRule](PhilosophyLean/LanguageConstruction.lean#L9598) · [fromGroove](Passages.lean#L66)

### C36

4.0141, the record, the symphony and the score

The musician reads a symphony from a score and a symphony can be derived from the groove. Applying the rule of projection gives notation again. We add a stronger question about retaining every distinction of the two inscriptions under translation.

[Original test · discAndScore](PhilosophyLean/LanguageConstruction.lean#L9612) · [returnToNotation](Passages.lean#L69)

### C37

4.0141–4.016, the meaning of recovery

The definite article in the German expression for deriving the score again leaves a choice of relevant differences. A transcriber can produce a playable score. Determining which manuscript was used at the recording session requires evidence of its provenance.

[Original test · oneWorkTwoSpellings](PhilosophyLean/LanguageConstruction.lean#L9621) · [exactOnProjected](Passages.lean#L75)

### C38

5–5.122

At 5.12 the truth grounds of the premise lie among those of its consequence. At 5.122 the sense of the consequence is contained in that of the premise. Complementing the sets illustrates how these directions can coexist under one interpretation of sense.

[Original test · senseInclusion](PhilosophyLean/LanguageConstruction.lean#L125)

### C39

5.11–5.1241, English PDF 58–59, German PDF 127–128

The conjunction at 5.1241 illustrates how a single proposition can affirm both propositions. The qualification concerning sense motivates checking that the proposed conjunction can be true and can be false.

[Original test · commonAssertion](PhilosophyLean/LanguageConstruction.lean#L1954)

## Carnap · The Logical Structure of the World

### C40

§181, printed p. 257, the apples

Carnap asks how arithmetic can enter a domain both parties initially recognise through empirical examples. A conflict with the three reports makes the arithmetical statement relevant. The criterion admits a question to the field of knowledge before its truth has been decided.

[Original test · apple_rule](PhilosophyLean/LanguageConstruction.lean#L9156) · [appleAdmission](Passages.lean#L92)

### C41

§181, printed p. 257, the apples

We vary the convention used to count the apples. Counting one apple in both stocks changes which reports conflict. This is a qualification of our use of the example. Carnap uses the original count to illustrate negative dependence.

[Original test · apples](PhilosophyLean/LanguageConstruction.lean#L10027) · [appleAdmission](Passages.lean#L92)

### C42

§181, printed pp. 256–258

Carnap proposes extending a shared starting field by both confirmation and contradiction, then repeating the procedure. Taking the least closed field spells out this iteration. A sentence can belong to it even when its negation is true.

[Original test · minimal](PhilosophyLean/LanguageConstruction.lean#L9131) · [extendByConflict](Passages.lean#L106)

### C43

§181, printed pp. 256–257, revelation

At §181 faith in a report can occasion further inquiry. To assess it one has to identify the claim that can be formulated and examined. An attitude of faith can remain an object of psychological study independently of that claim.

[Original test · contact](PhilosophyLean/LanguageConstruction.lean#L9149) · [extendByConflict](Passages.lean#L106)

### C44

§§181–183, printed pp. 256–260, especially pp. 257–258

Carnap asks whether an inexpressible intuition can answer a scientific question. He also expressly leaves its value in life open. The isolated class in the proof represents a stronger assumption about every route of dependence through expressible contents.

[Original test · island](PhilosophyLean/LanguageConstruction.lean#L9140) · [extendByConflict](Passages.lean#L106)

## MacFarlane · Assessment Sensitivity: Relative Truth and Its Applications

### C45

§1.4, pp. 21–23

MacFarlane keeps the flavour at the time of tasting fixed and allows the speaker’s tastes to change. A later retraction addresses the earlier assertion. This explains why the taste parameter at assessment cannot be replaced by the food’s present flavour. The fish sticks example is on pp. 13–14. Holding the flavour constant makes the change in the speaker’s assessment explicit.

[Taste.withdrawEarlier](Passages.lean#L163)

[Original test · extension_obstruction](PhilosophyLean/Assessment.lean#L29)

### C46

§1.4, pp. 21–23

The five desiderata in §1.4 include disagreement, the expression of an attitude and generality. The calculation compares specific assignments of an extension for assertion and retraction. Success on those two tests does not settle the other three.

[Original test · taste_comparison](PhilosophyLean/Assessment.lean#L39)

### C47

§1.4, pp. 21–23

At the time of use the two taste parameters can coincide. We extend the resulting agreement through a fragment of the language. To see the reason for introducing assessment, return to the same assertion after the speaker’s tastes have changed.

[Original test · diagonal_fragment](PhilosophyLean/Assessment.lean#L66)

## Brandom · From Empiricism to Expressivism: Brandom Reads Sellars

### C48

Chapter 7, pp. 243–244, 264 n. 39 and 269

Brandom treats the relevant respects of functional similarity as a parameter of dot quotation. The displayed token illustrates a role governed by norms. We enlarge the range of languages to see whether a proposed specification of that role survives the change.

[Original test · extend](PhilosophyLean/Brandom.lean#L3010) · [exchangeIllustration](Passages.lean#L123)

### C49

Chapter 7, pp. 243–244 and 269, read alongside chapter 5

The challenge on page 269 concerns a world without discursive beings. Quantifying over histories in which an expression occurs is one interpretation of the modal force of the reply. A universal conditional can hold in an empty history without explaining its truth there.

[Original test · stable](PhilosophyLean/Brandom.lean#L3023) · [exchangeIllustration](Passages.lean#L123)

### C50

Chapter 7, pp. 236–241, two objections and three essays

The early objections ask how the paraphrase travels between languages and how it can hold without actual speakers. On page 243 Brandom returns to the role of the illustrating expression. The example below tests a proposed respect of similarity that ignores a relevant difference in use.

[Original test · widening](PhilosophyLean/Brandom.lean#L3036) · [exchangeIllustration](Passages.lean#L123)

## Velleman · Foundations for Moral Relativism

### C51

Chapter 2, printed pp. 18–21, reconstructing a disposition

Velleman follows a player from a need to be intelligible to others to conduct suited to the avatar and eventually to traits the player avows. His analogy is someone growing into a suit. We ask an additional evidential question about dating the change from reports.

[Original test · allSamples](PhilosophyLean/RelativityBooks.lean#L6415) · [indexAvowal](Passages.lean#L145)

### C52

II, printed pp. 20–21, read with pp. 11 and 15

On page 21 the first-person avowal bears on whose thoughts and feelings animate a fictional body. The time at which shyness arose is our further question. The model stipulates that later reports track the trait reliably.

[Original test · stableHistories](PhilosophyLean/RelativityBooks.lean#L6444) · [indexAvowal](Passages.lean#L145)

### C53

Chapter 2, printed p. 21, completing the evidence

The endpoint test adds a persistence assumption to our account of observation. It can identify a change during an interval under that assumption. Explaining why living through an avatar might bring about the change requires the earlier argument about intelligibility.

[Original test · withinInterval](PhilosophyLean/RelativityBooks.lean#L6453) · [indexAvowal](Passages.lean#L145)

## Weatherson · Knowledge: A Human Interest Story

### C54

§9.6, printed pp. 235–237

In §9.6 the same observations are available twice. The second step treats a four-mile conclusion as though it supplied evidence to four miles. The intended final conclusion concerns the fifth mile, labelled B in the example.

[Original test · marginBreaksCut](PhilosophyLean/RelativityBooks.lean#L1191)

### C55

§9.6, the limit of the margin model

The fixed allowance is an idealisation of a short inductive step in a space of similarities. We vary this allowance to locate the failure of Cut in that model. Weatherson needs the possibility of a gap between short and long steps.

[Original test · cutBoundary](PhilosophyLean/RelativityBooks.lean#L1208)

### C56

§§9.6–9.7, printed pp. 237–239

Weatherson questions whether everything known can do the work of evidence. In §9.7 the example of a forgotten ground complicates equating basic knowledge with knowledge never acquired by inference. This proof addresses the reuse of one freshly inferred conclusion. In Bird’s case the inquirer remembers B after forgetting A, then learns C. Limiting the grounds for B to A and B yields a stronger result than leaving the possible grounds open.

[Evidence.rememberedConclusion](Passages.lean#L188) · [Evidence.openGrounds](Passages.lean#L203)

[Original test · inferredNotBasic](PhilosophyLean/RelativityBooks.lean#L1672)
