import PhilosophyLean.HegelLogicSystem

namespace Synthesis.Hegel
open PhilosophyLean.HegelLogic
open PhilosophyLean.HegelLogic.Mediation

/- In the Introduction to the Phenomenology a change is indexed by
   the test that yields it. Objects here are objects for consciousness. -/
structure Trial (T : Type) where
  fails : T → Prop
  altersKnowing : T → Prop
  altersObject : T → Prop
  altersMeasure : T → Prop
  successor : T → T → Prop
  containsLoss : T → T → Prop
  reconsider : ∀ t, fails t → altersKnowing t
  together : ∀ t, altersKnowing t → altersObject t
  criterion : ∀ t, fails t → altersObject t → altersMeasure t
  arises : ∀ t, fails t → altersKnowing t → altersObject t → ∃ u, successor t u
  negative : ∀ t u, successor t u → containsLoss u t

variable {T : Type}
theorem revisedTest (s : Trial T) (t : T) (h : s.fails t) :
    s.altersKnowing t ∧ s.altersObject t ∧ s.altersMeasure t := by
  have k := s.reconsider t h
  have o := s.together t k
  exact ⟨k,o,s.criterion t h o⟩

theorem experiencedObject (s : Trial T) (t : T) (h : s.fails t) :
    s.altersMeasure t ∧ ∃ u, s.successor t u ∧ s.containsLoss u t := by
  obtain ⟨k,o,c⟩ := revisedTest s t h
  obtain ⟨u,r⟩ := s.arises t h k o
  exact ⟨c,u,r,s.negative t u r⟩

-- GW 11, 33 takes the outcome of the whole course as given.
theorem pureKnowing (attained pure simple : Prop) (endOfCourse : attained)
    (outcome : attained → pure) (unity : pure → simple) :
    pure ∧ simple := ⟨outcome endOfCourse,unity (outcome endOfCourse)⟩


/- GW 11, 33–44. Only determinations admitted in the initial presentation
   count as marks. Equality of these tests does not supply a transition. -/
variable {D : Type} {being nothing : D → Prop}

theorem firstContent (a : Analysis being) (start : Unmediated a) :
    EmptyContent being :=
  unmediatedBeginning a start

theorem neitherDistinguished (a : Analysis being) (start : Unmediated a)
    (n : EmptyContent nothing) :
    SameContent being nothing ∧ ¬ Difference being nothing ∧ ¬ Difference nothing being := by
  have b := firstContent a start
  obtain ⟨eq,one⟩ := noCriterion b n
  exact ⟨eq,one,(noCriterion n b).2⟩

theorem contentAndMovement (a : Analysis being) (start : Unmediated a)
    (n : EmptyContent nothing) (passes : Pole → Pole → Prop) (movement : BothWays passes) :
    SameContent being nothing ∧
    ∀ x : Pole, ∃ y : Pole, y ≠ x ∧ passes x y ∧ passes y x := by
  refine ⟨(neitherDistinguished a start n).1,?_⟩
  intro x
  cases x with
  | being => exact ⟨.nothing,by decide,movement.2,movement.1⟩
  | nothing => exact ⟨.being,by decide,movement.1,movement.2⟩

theorem momentsOfBecoming (a : Analysis being) (start : Unmediated a)
    (n : EmptyContent nothing) (passes : Pole → Pole → Prop) (movement : BothWays passes)
    (belongs alone : Pole → Prop)
    (vanishes : ∀ x y, SameContent being nothing → passes x y → passes y x → belongs x ∧ ¬ alone x) :
    SameContent being nothing ∧ (∀ x, belongs x) ∧ ¬ ∃ x, alone x := by
  obtain ⟨same,both⟩ := contentAndMovement a start n passes movement
  have each : ∀ x, belongs x ∧ ¬ alone x := by
    intro x
    obtain ⟨y,_,h,k⟩ := both x
    exact vanishes x y same h k
  exact ⟨same,fun x => (each x).1, fun ⟨x,h⟩ => (each x).2 h⟩

-- GW 11, 57–59. The continued subsistence of the distinction is not
-- the inequality between two names for the moments.
structure Resolution (same : Prop) where
  passes : Pole → Pole → Prop
  movement : BothWays passes
  belongs : Pole → Prop
  apart : Pole → Prop
  vanishes : ∀ x y, same → passes x y → passes y x → belongs x ∧ ¬ apart x
  abidingDifference : Prop
  becomingStands : Prop
  needsDifference : becomingStands → abidingDifference
  losingDifference : ¬ abidingDifference
  atRest : Prop
  subsides : ¬ becomingStands → atRest
  retained : Pole → Prop
  keeps : ∀ x, atRest → belongs x → ¬ apart x → retained x
  immediateForm : Prop
  simplicity : atRest → retained .being → retained .nothing → immediateForm

theorem vanishingOfVanishing {same : Prop} (w : Resolution same) :
    ¬ w.becomingStands ∧ w.atRest := by
  have h : ¬ w.becomingStands := fun rests => w.losingDifference (w.needsDifference rests)
  exact ⟨h,w.subsides h⟩

theorem retainedInResult (a : Analysis being) (start : Unmediated a)
    (n : EmptyContent nothing) (w : Resolution (SameContent being nothing)) :
    ∀ x, w.retained x ∧ ¬ w.apart x := by
  obtain ⟨_,present,noApart⟩ := momentsOfBecoming a start n w.passes w.movement
    w.belongs w.apart w.vanishes
  intro x
  have neg : ¬ w.apart x := fun h => noApart ⟨x,h⟩
  exact ⟨w.keeps x (vanishingOfVanishing w).2 (present x) neg,neg⟩

def Dasein {same : Prop} (w : Resolution same) := w.immediateForm ∧ w.retained .being ∧ w.retained .nothing

theorem determinateBeing (a : Analysis being) (start : Unmediated a)
    (n : EmptyContent nothing) (w : Resolution (SameContent being nothing)) : Dasein w := by
  have keep := retainedInResult a start n w
  have b := (keep .being).1
  have z := (keep .nothing).1
  exact ⟨w.simplicity (vanishingOfVanishing w).2 b z,b,z⟩

theorem determinacyOfResult (a : Analysis being) (start : Unmediated a)
    (n : EmptyContent nothing) (w : Resolution (SameContent being nothing)) (content : D → Prop)
    (quality : Dasein w → ∃ d, content d) :
    w.immediateForm ∧ ∃ d, content d ∧ ¬ being d ∧
      ∀ study : Analysis content, ¬ Unmediated study := by
  have result := determinateBeing a start n w
  obtain ⟨d,h⟩ := quality result
  exact ⟨result.1,d,h,firstContent a start d,fun study plain => firstContent study plain d h⟩

-- GW 11, 245–249. The distinction of essential and unessential within
-- determinate being is indexed by the respect of the distinction.
theorem varyingRespect {R C : Type} (essential : R → C → Prop) (c : C)
    (variation : ∃ r s, essential r c ∧ ¬ essential s c) :
    ¬ ∃ fixed : C → Prop, ∀ r, essential r c ↔ fixed c := by
  rintro ⟨fixed,h⟩
  obtain ⟨r,s,pos,neg⟩ := variation
  exact neg ((h s).mpr ((h r).mp pos))

-- The two identifications at GW 11, 247–248 are inputs from the text.
-- Only the specified determinations of semblance are quantified over.
structure Semblance (T : Type) where
  appears : T → Prop
  nullity : T → Prop
  direct : T → Prop
  negativity : T → Prop
  selfEquality : T → Prop
  ofEssence : T → Prop
  account : ∀ t, appears t → nullity t ∨ direct t
  negative : ∀ t, nullity t → negativity t
  reflected : ∀ t, direct t → selfEquality t
  internal : ∀ t, negativity t ∨ selfEquality t → ofEssence t

theorem reflectedImmediacy {T : Type} (s : Semblance T) (t : T) (h : s.appears t) :
    s.negativity t ∨ s.selfEquality t :=
  (s.account t h).imp (s.negative t) (s.reflected t)

theorem withinEssence {T : Type} (s : Semblance T) :
    (∀ t, s.appears t → s.ofEssence t) ∧ ¬ ∃ t, s.appears t ∧ ¬ s.ofEssence t := by
  have inside := fun t h => s.internal t (reflectedImmediacy s t h)
  refine ⟨inside,?_⟩
  rintro ⟨t,h,outside⟩
  exact outside (inside t h)


/- GW 11, 317–320 and 386–388. Relevant content in the conditions,
   then presence of the entire set of conditions. -/
variable {I : Type} (required present : I → Prop)

theorem dispersedContent (part : D → Prop) (has relevant : I → D → Prop)
    (covered : ∀ d, part d → ∃ i, required i ∧ has i d ∧ relevant i d)
    (fits : ∀ i d, required i → has i d → relevant i d → part d)
    (full : ∀ i, required i → present i) :
    ∀ d, part d ↔ ∃ i, required i ∧ present i ∧ has i d ∧ relevant i d := by
  have h := (contentDispersedAmongConditions I D required has relevant part covered fits).1
  intro d
  constructor
  · intro hd
    obtain ⟨i,req,hc,rel⟩ := (h d).mp hd
    exact ⟨i,req,full i req,hc,rel⟩
  · rintro ⟨i,req,_,hc,rel⟩
    exact (h d).mpr ⟨i,req,hc,rel⟩

theorem hypothetical (A B : Prop) (major : A → B)
    (middle : A ↔ ∀ i, required i → present i)
    (minor : ∀ i, required i → present i) :
    A ∧ B :=
  actualConditionsOfTheHypotheticalSyllogism I required present A B major middle minor

theorem actualityAndContent (part : D → Prop) (has relevant : I → D → Prop)
    (covered : ∀ d, part d → ∃ i, required i ∧ has i d ∧ relevant i d)
    (fits : ∀ i d, required i → has i d → relevant i d → part d)
    (A B : Prop) (major : A → B) (middle : A ↔ ∀ i, required i → present i)
    (minor : ∀ i, required i → present i) :
    B ∧ ∀ d, part d ↔ ∃ i, required i ∧ present i ∧ has i d ∧ relevant i d := by
  obtain ⟨_,b⟩ := hypothetical required present A B major middle minor
  have all := dispersedContent required present part has relevant covered fits minor
  exact ⟨b,all⟩

/- GW 12, 80–83, 123–126, 215–219. -/
variable {X S : Type} {genus : X → Prop} {species : S → X → Prop}

theorem oneSpecies (div : Division genus species) (x : X) (gx : genus x) :
    ∃ i, species i x ∧ ∀ j, species j x → j = i :=
  uniqueSpecies div gx

theorem determinateMember (div : Division genus species) (x : X) (i : S) :
    species i x ↔ genus x ∧ ∀ j, j ≠ i → ¬ species j x := by
  constructor
  · intro hx
    exact ⟨div.within i x hx,fun j ne h => ne (div.apart j i x h hx)⟩
  · rintro ⟨gx,except⟩
    obtain ⟨j,h,_⟩ := oneSpecies div x gx
    have ji : j = i := Classical.byContradiction fun ne => except j ne h
    exact ji ▸ h

theorem mediatedPredicate (div : Division genus species) (p : X → Prop)
    (i : S) (major : Requires (species i) p) (x : X)
    (gx : genus x) (excludedOthers : ∀ j, j ≠ i → ¬ species j x) :
    species i x ∧ p x := by
  have chosen := (determinateMember div x i).mpr ⟨gx,excludedOthers⟩
  exact ⟨chosen,firstFigure chosen major⟩

theorem throughDivision (div : Division genus species) (p : X → Prop) :
    Requires genus p ↔ ∀ i, Requires (species i) p := by
  constructor
  · exact fun all i x h => all x (div.within i x h)
  · intro every x gx
    obtain ⟨i,h⟩ := div.total x gx
    exact every i x h

/- GW 12, 244–252. The relation negates is between determinations.
   The two occurrences of negation are not propositional complements. -/
structure Method (X D : Type) where
  negates : X → X → Prop
  gathers : X → X → Prop
  mediating : X → Prop
  immediate : X → Prop
  opens : X → Prop
  content : X → D → Prop
  advance : X → X → D → Prop
  reflects : D → Prop
  grounds : D → X → Prop
  middle : ∀ m a, negates m a → mediating m
  returns : ∀ r m, negates r m → mediating m → immediate r
  unites : ∀ a m r, negates m a → negates r m → gathers r a ∧ gathers r m
  restart : ∀ r, immediate r → opens r
  enrichment : ∀ a m r, negates m a → negates r m →
    ∃ d, advance a r d
  displayed : ∀ a r d, advance a r d → content r d ∧ ¬ content a d
  inward : ∀ a r d, advance a r d → reflects d
  grounding : ∀ a r d, advance a r d → reflects d → grounds d a

variable (m : Method X D)

theorem gatheredMoments (a b r : X) (one : m.negates b a) (two : m.negates r b) :
    m.immediate r ∧ m.gathers r a ∧ m.gathers r b :=
  theSecondNegationAndTheTwoMoments X m.negates m.gathers m.mediating m.immediate
    m.middle m.returns m.unites a b r one two

theorem opensAgain (a b r : X) (one : m.negates b a) (two : m.negates r b) :
    m.opens r ∧ m.gathers r a ∧ m.gathers r b ∧ r ≠ a := by
  obtain ⟨direct,ha,hb⟩ := gatheredMoments m a b r one two
  obtain ⟨d,next⟩ := m.enrichment a b r one two
  obtain ⟨h,absent⟩ := m.displayed a r d next
  exact ⟨m.restart r direct,ha,hb,fun same => absent (same ▸ h)⟩

theorem resultAndBeginning (a b r : X) (one : m.negates b a) (two : m.negates r b) :
    m.opens r ∧ m.gathers r a ∧ r ≠ a ∧
      ∃ d, m.content r d ∧ ¬ m.content a d ∧ m.reflects d ∧ m.grounds d a ∧ (∀ study : Analysis (m.content r), ¬ Unmediated study) := by
  obtain ⟨again,ha,_,different⟩ := opensAgain m a b r one two
  obtain ⟨d,next⟩ := m.enrichment a b r one two
  obtain ⟨h,absent⟩ := m.displayed a r d next
  have ref := m.inward a r d next
  have back := m.grounding a r d next ref
  refine ⟨again,ha,different,d,h,absent,ref,back,?_⟩
  exact fun study bare => firstContent study bare d h

-- Phenomenology §§183–191 and Encyclopaedia §§436, 490.
-- R(a,b) is directional. Reciprocity belongs to the relation at issue.
variable {Person : Type}
def reciprocal (R : Person → Person → Prop) (x y : Person) := R x y ∧ R y x

theorem recognitionInBoth (R freeFor knows : Person → Person → Prop)
    (account : ∀ x y, knows x y → R x y ∧ freeFor x y)
    (x y : Person) (first : knows x y) (second : knows y x) :
    reciprocal R x y ∧ reciprocal freeFor x y := by
  obtain ⟨a,b⟩ := account x y first
  obtain ⟨c,d⟩ := account y x second
  exact ⟨⟨a,c⟩,b,d⟩

theorem unequalRecognition (R freeFor knows : Person → Person → Prop)
    (account : ∀ x y, knows x y → R x y ∧ freeFor x y)
    (x y : Person) (lack : ¬ reciprocal R x y) :
    ¬ reciprocal knows x y :=
  fun h => lack (recognitionInBoth R freeFor knows account x y h.1 h.2).1

-- Right §§71, 74–75, 78–79. The two parties and the particular thing
-- are fixed by one transfer. Agreement is presupposed in a stipulation.
structure Transfer (A B : Type) where
  person : A → A → Prop
  owner : A → A → Prop
  contract : A → A → B → Prop
  gives : A → B → Prop
  accepts : A → B → Prop
  agreed : A → A → B → Prop
  performance : A → A → B → Prop
  bound : A → A → B → Prop
  passed : A → A → B → Prop
  recognition : ∀ x y t, contract x y t →
    reciprocal person x y ∧ reciprocal owner x y
  wills : ∀ x y t, contract x y t → gives x t ∧ accepts y t
  expression : ∀ x y t, agreed x y t → contract x y t
  effects : ∀ x y t, agreed x y t → passed x y t ∧ bound x y t

variable {Thing : Type} (tr : Transfer Person Thing)

theorem partiesToContract (x y : Person) (t : Thing) (h : tr.contract x y t) :
    reciprocal (fun a b => tr.person a b ∧ tr.owner a b) x y ∧
      tr.gives x t ∧ tr.accepts y t := by
  obtain ⟨persons,owners⟩ := tr.recognition x y t h
  exact ⟨⟨⟨persons.1,owners.1⟩,persons.2,owners.2⟩,tr.wills x y t h⟩

theorem consentOfRecipient (x y : Person) (t : Thing) (no : ¬ tr.accepts y t) :
    ¬ tr.contract x y t ∧ ¬ tr.agreed x y t := by
  have n : ¬ tr.contract x y t := fun h => no (tr.wills x y t h).2
  exact ⟨n,fun a => n (tr.expression x y t a)⟩

theorem pendingPerformance (x y : Person) (t : Thing)
    (h : tr.agreed x y t) (pending : ¬ tr.performance x y t) :
    tr.gives x t ∧ tr.accepts y t ∧ tr.passed x y t ∧ tr.bound x y t ∧
      ¬ tr.performance x y t := by
  obtain ⟨g,a⟩ := tr.wills x y t (tr.expression x y t h)
  obtain ⟨p,b⟩ := tr.effects x y t h
  exact ⟨g,a,p,b,pending⟩


-- §§76, 79 Anm., 80 B.1.b. Goods and price are the two performances
-- of this sale. No proviso makes one duty conditional on prior performance.
theorem beforeEitherBegins (x y : Person) (goods price : Thing)
    (begun : Person → Person → Thing → Prop)
    (finished : ∀ u v t, tr.performance u v t → begun u v t)
    (sale : tr.agreed x y goods) (purchase : tr.agreed y x price)
    (notSent : ¬ begun x y goods) (notPaid : ¬ begun y x price) :
    tr.passed x y goods ∧ tr.passed y x price ∧
    tr.bound x y goods ∧ tr.bound y x price ∧
    ¬ tr.performance x y goods ∧ ¬ tr.performance y x price ∧
    ¬ (tr.bound x y goods → begun y x price) ∧
    ¬ (tr.bound y x price → begun x y goods) := by
  obtain ⟨_,_,sold,deliver,goodsOutstanding⟩ := pendingPerformance tr x y goods sale
    (fun h => notSent (finished x y goods h))
  obtain ⟨_,_,priceTitle,pay,priceOutstanding⟩ := pendingPerformance tr y x price purchase
    (fun h => notPaid (finished y x price h))
  exact ⟨sold,priceTitle,deliver,pay,goodsOutstanding,priceOutstanding,
    fun h => notPaid (h deliver),fun h => notSent (h pay)⟩

-- §§79, 81. The two moments belong to the same parties.
theorem particularWills (x y : Person) (t : Thing)
    (particular : Person → Prop)
    (individuals : ∀ a b v, tr.contract a b v → particular a ∧ particular b)
    (agreement : tr.agreed x y t) (pending : ¬ tr.performance x y t) :
    particular x ∧ particular y ∧ tr.bound x y t ∧ ¬ tr.performance x y t := by
  obtain ⟨a,b⟩ := individuals x y t (tr.expression x y t agreement)
  exact ⟨a,b,(tr.effects x y t agreement).2,pending⟩

-- Right §§92–101. The same injury a is answered by b.
structure Penal (X : Type) where
  first : X → Prop
  againstRight : X → Prop
  crime : X → Prop
  cancels : X → X → Prop
  second : X → Prop
  required : X → Prop
  voidInItself : X → Prop
  restored : X → Prop
  equivalent : X → X → Prop
  breach : ∀ a, first a → againstRight a → crime a
  secondForce : ∀ b a, first a → cancels b a → second b
  necessary : ∀ b, second b → required b
  nullity : ∀ a, crime a → voidInItself a
  manifestation : ∀ a b, voidInItself a → cancels b a → restored a
  measure : ∀ a b, crime a → cancels b a → equivalent a b

variable {Act : Type} (j : Penal Act) (offence reply : Act)

-- §§79, 93 Anm. The first branch concerns the alienated thing,
-- the second the performance owed under this same stipulation.
theorem withholdingTheStipulated (x y : Person) (t : Thing)
    (agreement : tr.agreed x y t) (pending : ¬ tr.performance x y t)
    (retains refuses : Act → Person → Person → Thing → Prop) (violence : Act → Prop)
    (delinquent : retains offence x y t ∨ refuses offence x y t)
    (violation : ¬ tr.performance x y t →
      (tr.passed x y t ∧ retains offence x y t ∨ tr.bound x y t ∧ refuses offence x y t) →
      j.first offence ∨ violence offence) :
    j.first offence ∨ violence offence := by
  obtain ⟨_,_,right,due,notDone⟩ := pendingPerformance tr x y t agreement pending
  exact violation notDone (delinquent.imp (fun h => ⟨right,h⟩) (fun h => ⟨due,h⟩))

theorem coercionAgainstWithholding (x y : Person) (t : Thing)
    (agreement : tr.agreed x y t) (pending : ¬ tr.performance x y t)
    (retains refuses : Act → Person → Person → Thing → Prop) (violence : Act → Prop)
    (delinquent : retains offence x y t ∨ refuses offence x y t)
    (violation : ¬ tr.performance x y t →
      (tr.passed x y t ∧ retains offence x y t ∨ tr.bound x y t ∧ refuses offence x y t) →
      j.first offence ∨ violence offence) :
    (j.first offence ∧ (j.cancels reply offence → j.second reply ∧ j.required reply)) ∨
      violence offence := by
  have h := withholdingTheStipulated tr j offence x y t agreement pending
    retains refuses violence delinquent violation
  exact h.imp_left (fun f => ⟨f,fun c => ⟨j.secondForce reply offence f c,
    j.necessary reply (j.secondForce reply offence f c)⟩⟩)

theorem secondCoercion (f : j.first offence) (r : j.againstRight offence)
    (c : j.cancels reply offence) :
    j.crime offence ∧ j.second reply ∧ j.required reply := by
  have h := j.secondForce reply offence f c
  exact ⟨j.breach offence f r,h,j.necessary reply h⟩

-- GW 12, 69–70, with Right §§84–85 and 95.
-- The predicates concern the scope of the negation in each act.
structure NegativeJudgment (A : Type) where
  deniesTitle : A → Prop
  keepsRight : A → Prop
  deniesRight : A → Prop
  negative : A → Prop
  infinite : A → Prop
  limited : ∀ a, deniesTitle a → keepsRight a → negative a
  complete : ∀ a, infinite a → deniesTitle a ∧ deniesRight a

variable (judgment : NegativeJudgment Act)

theorem disputeOverTitle (claims : Act → Prop)
    (conflict : ∀ a, claims a → judgment.deniesTitle a ∧ judgment.keepsRight a)
    (suit : claims offence) :
    judgment.keepsRight offence ∧ judgment.negative offence := by
  obtain ⟨n,p⟩ := conflict offence suit
  exact ⟨p,judgment.limited offence n p⟩

theorem crimeAsJudgment (f : j.first offence) (r : j.againstRight offence)
    (c : j.cancels reply offence)
    (reading : ∀ a, j.crime a → judgment.infinite a) :
    judgment.deniesTitle offence ∧ judgment.deniesRight offence ∧
      j.second reply ∧ j.required reply := by
  obtain ⟨v,s,n⟩ := secondCoercion j offence reply f r c
  obtain ⟨d,g⟩ := judgment.complete offence (reading offence v)
  exact ⟨d,g,s,n⟩

theorem restorationOfRight (f : j.first offence) (r : j.againstRight offence)
    (c : j.cancels reply offence) :
    j.required reply ∧ j.restored offence ∧ j.equivalent offence reply := by
  obtain ⟨v,_,need⟩ := secondCoercion j offence reply f r c
  exact ⟨need,j.manifestation offence reply (j.nullity offence v) c,j.measure offence reply v c⟩

theorem lawInTheAct {Rule : Type} (sets accepts mayApply : Act → Rule → Prop)
    (rational : Act → Prop)
    (legislates : ∀ a, j.crime a → rational a → ∃ l, sets a l ∧ accepts a l)
    (subsumption : ∀ a l, sets a l → accepts a l → mayApply a l)
    (f : j.first offence) (r : j.againstRight offence) (a : rational offence) :
    ∃ l, sets offence l ∧ accepts offence l ∧ mayApply offence l := by
  obtain ⟨l,h,k⟩ := legislates offence (j.breach offence f r) a
  exact ⟨l,h,k,subsumption _ _ h k⟩

-- §102. Each additional step is conditional on a further private response.
theorem renewalOfInjury (injury privateAct : Act → Prop)
    (again : ∀ b a, injury a → j.cancels b a → privateAct b → injury b)
    (acts : Nat → Act) (initial : injury (acts 0)) (n : Nat)
    (steps : ∀ k, k < n → j.cancels (acts (k+1)) (acts k) ∧ privateAct (acts (k+1))) :
    injury (acts n) := by
  induction n with
  | zero => exact initial
  | succ n ih =>
    obtain ⟨h,p⟩ := steps n (Nat.lt_succ_self n)
    exact again _ _ (ih (fun k l => steps k (Nat.lt_trans l (Nat.lt_succ_self n)))) h p

theorem publicProsecution (f : j.first offence) (r : j.againstRight offence)
    (c : j.cancels reply offence) (court privateAct punishment : Act → Prop)
    (impartial : ∀ a, court a → ¬ privateAct a)
    (penalty : ∀ a b, j.restored a → j.cancels b a → court b → punishment b)
    (heard : court reply) :
    punishment reply ∧ ¬ privateAct reply ∧ j.equivalent offence reply := by
  obtain ⟨_,restored,measure⟩ := restorationOfRight j offence reply f r c
  exact ⟨penalty offence reply restored c heard,impartial reply heard,measure⟩

-- §135. The nonexistence of property has no internal contradiction.
-- No domain of all possible moral maxims is added here.
theorem contentOfContradiction (excludedByForm internallyContradictory respect theft conflict : Prop)
    (noProperty : ¬internallyContradictory)
    (requires : excludedByForm → internallyContradictory)
    (positive : respect → theft → conflict) :
    ¬excludedByForm ∧ (respect → theft → conflict) :=
  ⟨fun h => noProperty (requires h),positive⟩

-- §§141–148. The concrete identity is the result stated in §141.
structure Ethical (D : Type) where
  concrete : Prop
  enacted : Prop
  groundOfAction : Prop
  substance : D → Prop
  fixedContent : D → Prop
  relation : D → Prop
  obligation : D → Prop
  livingGood : concrete → enacted ∧ groundOfAction
  objective : ∀ d, concrete → substance d → fixedContent d
  binds : ∀ d, fixedContent d → relation d → obligation d

variable {Determination : Type}
theorem needsOfTheGood (good conscience determines universal objective : Prop)
    (first : good → determines) (other : conscience → universal ∧ objective)
    (both : good ∧ conscience) : determines ∧ universal ∧ objective :=
  ⟨first both.1,other both.2⟩

theorem livingGood (eth : Ethical Determination) (same : eth.concrete)
    (d : Determination) (objective : eth.substance d) :
    eth.enacted ∧ eth.groundOfAction ∧ eth.fixedContent d :=
  ⟨(eth.livingGood same).1,(eth.livingGood same).2,eth.objective d same objective⟩

theorem ethicalDuty (eth : Ethical Determination) (same : eth.concrete)
    (d : Determination) (objective : eth.substance d) (forMe : eth.relation d) :
    eth.fixedContent d ∧ eth.obligation d := by
  have h := eth.objective d same objective
  exact ⟨h,eth.binds d h forMe⟩

-- §135 read with §§71, 217. Keep the formality at civil law explicit.
theorem propertyInJudgment (x y : Person) (t : Thing) (deal : tr.contract x y t)
    (forms respect theft conflict noPropertyExcluded contradiction : Prop)
    (civil : tr.contract x y t → forms → respect)
    (valid : forms) (consistent : ¬contradiction)
    (formal : noPropertyExcluded → contradiction)
    (wrong : respect → theft → conflict) :
    tr.owner x y ∧ tr.owner y x ∧ ¬noPropertyExcluded ∧ (theft → conflict) := by
  have both := (partiesToContract tr x y t deal).1
  have h := contentOfContradiction noPropertyExcluded contradiction respect theft conflict
    consistent formal wrong
  exact ⟨both.1.2,both.2.2,h.1,h.2 (civil deal valid)⟩

-- §§141–148. Need and completion of a determination remain distinct.
theorem fromGoodToDuty (good conscience determines universal objective : Prop)
    (first : good → determines) (other : conscience → universal ∧ objective)
    (both : good ∧ conscience)
    (eth : Ethical Determination) (identity : eth.concrete)
    (d : Determination) (law : eth.substance d) (relation : eth.relation d) :
    (determines ∧ universal ∧ objective) ∧
      eth.enacted ∧ eth.fixedContent d ∧ eth.obligation d := by
  have demand := needsOfTheGood good conscience determines universal objective first other both
  have duty := ethicalDuty eth identity d law relation
  exact ⟨demand,(livingGood eth identity d law).1,duty⟩

-- §218 specifies the party injured. §220 refers explicitly back to §102.
theorem injuryToThePublic (f : j.first offence) (r : j.againstRight offence)
    (c : j.cancels reply offence) (court privateAct punishment : Act → Prop)
    (impartial : ∀ a, court a → ¬ privateAct a)
    (penalty : ∀ a b, j.restored a → j.cancels b a → court b → punishment b)
    (inLaw publicInjury prosecution : Prop)
    (standing : inLaw → j.crime offence → publicInjury)
    (office : publicInjury → prosecution → court reply)
    (valid : inLaw) (takenUp : prosecution) :
    publicInjury ∧ punishment reply ∧ ¬privateAct reply ∧ j.equivalent offence reply := by
  have hurt := standing valid (secondCoercion j offence reply f r c).1
  exact ⟨hurt,publicProsecution j offence reply f r c court privateAct punishment
    impartial penalty (office hurt takenUp)⟩

-- §214. The two numbers are Hegel's own illustration of the limit.
theorem neighbouringMeasures (within : Nat → Prop)
    (a : within 40) (b : within 39) :
    ¬ ∃ n, ∀ m, within m ↔ m = n := by
  rintro ⟨n,h⟩
  exact (by decide : (40 : Nat) ≠ 39) (((h 40).mp a).trans ((h 39).mp b).symm)

theorem definiteSentence (within decided : Nat → Prop)
    (a : within 40) (b : within 39) (chosen : ∃ n, decided n)
    (bounds : ∀ n, decided n → within n)
    (one : ∀ m n, decided m → decided n → m = n) :
    ∃ n, decided n ∧ within n ∧ ¬ ∀ m, within m → decided m := by
  obtain ⟨n,h⟩ := chosen
  refine ⟨n,h,bounds n h,fun all => neighbouringMeasures within a b ?_⟩
  exact ⟨n,fun m => ⟨fun k => one m n (all m k) h,fun e => e.symm ▸ bounds n h⟩⟩

-- §§222,225–227. Preparation and submission of a particular case.
structure Hearing (A : Type) where
  evidence : A → Prop
  found : A → Prop
  qualified : A → Prop
  ready : A → Prop
  applyLaw : A → Prop
  decision : A → Prop
  proof : ∀ x, found x → evidence x
  prepare : ∀ x, found x → qualified x → ready x
  application : ∀ x, decision x → ready x ∧ applyLaw x

variable (hearing : Hearing Act)

theorem findingTheCase (fact : hearing.found offence) (kind : hearing.qualified offence) :
    hearing.evidence offence ∧ hearing.ready offence ∧
      (¬hearing.applyLaw offence → ¬hearing.decision offence) :=
  ⟨hearing.proof offence fact,hearing.prepare offence fact kind,
    fun absent h => absent (hearing.application offence h).2⟩

theorem caseUnderLaw (fact : hearing.found offence) (kind : hearing.qualified offence)
    (f : j.first offence) (r : j.againstRight offence) (c : j.cancels reply offence)
    (court privateAct punishment : Act → Prop)
    (impartial : ∀ a, court a → ¬ privateAct a)
    (penalty : ∀ a b, j.restored a → j.cancels b a → court b → punishment b)
    (judge : hearing.ready offence → hearing.applyLaw offence → court reply)
    (applyNow : hearing.applyLaw offence) :
    hearing.evidence offence ∧ punishment reply ∧ ¬privateAct reply ∧
    j.equivalent offence reply := by
  obtain ⟨e,p,_⟩ := findingTheCase offence hearing fact kind
  exact ⟨e,publicProsecution j offence reply f r c court privateAct punishment
    impartial penalty (judge p applyNow)⟩

-- §§224,228. Each protection is tied to the relevant act.
theorem publicProcedure (known openCourt confidence law application facts : Prop)
    (text : known → law) (access : openCourt → application)
    (judges : confidence → facts) (k : known) (o : openCourt) :
    law ∧ application ∧ (confidence → facts) :=
  ⟨text k,access o,judges⟩

theorem civilReparation (damage replaceable lost due value : Prop)
    (redress : damage → replaceable → due)
    (substitution : due → lost → value) :
    damage ∧ replaceable ∧ lost → due ∧ value :=
  fun h => ⟨redress h.1 h.2.1,substitution (redress h.1 h.2.1) h.2.2⟩

theorem damageAndOffence (f : j.first offence) (r : j.againstRight offence)
    (c : j.cancels reply offence) (damage replaceable lost due value : Prop)
    (redress : damage → replaceable → due) (substitution : due → lost → value)
    (also : damage ∧ replaceable ∧ lost) :
    (due ∧ value) ∧ j.restored offence ∧ j.equivalent offence reply := by
  have legal := restorationOfRight j offence reply f r c
  exact ⟨civilReparation damage replaceable lost due value redress substitution also,legal.2⟩

theorem attemptBeforeSuit (proceed forum trySettlement : Prop)
    (obligation : proceed → forum ∧ trySettlement) :
    (¬ forum ∨ ¬ trySettlement) → ¬ proceed :=
  fun n h => n.elim (fun a => a (obligation h).1) (fun b => b (obligation h).2)

theorem confidenceInFinders (known openCourt confidence law application facts : Prop)
    (text : known → law) (access : openCourt → application)
    (judges : confidence → facts) (k : known) (o : openCourt) (trust : confidence)
    (fact : hearing.found offence) (kind : hearing.qualified offence) :
    hearing.evidence offence ∧ hearing.ready offence ∧ law ∧ application ∧ facts ∧
      (¬ hearing.applyLaw offence → ¬ hearing.decision offence) := by
  obtain ⟨l,a,b⟩ := publicProcedure known openCourt confidence law application facts
    text access judges k o
  obtain ⟨e,ready,need⟩ := findingTheCase offence hearing fact kind
  exact ⟨e,ready,l,a,b trust,need⟩

theorem sentenceInCourt (fact : hearing.found offence) (kind : hearing.qualified offence)
    (f : j.first offence) (r : j.againstRight offence) (c : j.cancels reply offence)
    (court privateAct punishment : Act → Prop)
    (impartial : ∀ a, court a → ¬ privateAct a)
    (penalty : ∀ a b, j.restored a → j.cancels b a → court b → punishment b)
    (judge : hearing.ready offence → hearing.applyLaw offence → court reply)
    (applyNow : hearing.applyLaw offence)
    (within decided : Nat → Prop) (a : within 40) (b : within 39)
    (amount : punishment reply → ∃ n, decided n)
    (bounds : ∀ n, decided n → within n)
    (one : ∀ u v, decided u → decided v → u = v) :
    j.equivalent offence reply ∧ ¬ privateAct reply ∧
      ∃ n, decided n ∧ within n ∧ ¬ ∀ m, within m → decided m := by
  obtain ⟨_,p,notPrivate,measure⟩ := caseUnderLaw j offence reply hearing fact kind
    f r c court privateAct punishment impartial penalty judge applyNow
  exact ⟨measure,notPrivate,definiteSentence within decided a b (amount p) bounds one⟩

-- §§222–226. Only a civil suit taking the extended procedural route.
theorem decisionAfterAttempt (proceed forum attempt : Prop)
    (obligation : proceed → forum ∧ attempt)
    (course : hearing.decision offence → proceed)
    (fact : hearing.found offence) (kind : hearing.qualified offence) :
    hearing.evidence offence ∧ hearing.ready offence ∧
      (¬ forum ∨ ¬ attempt ∨ ¬ hearing.applyLaw offence → ¬ hearing.decision offence) := by
  obtain ⟨e,p,law⟩ := findingTheCase offence hearing fact kind
  refine ⟨e,p,?_⟩
  intro missing decision
  have stop := attemptBeforeSuit proceed forum attempt obligation
  rcases missing with f|a|h
  · exact stop (.inl f) (course decision)
  · exact stop (.inr a) (course decision)
  · exact law h decision

-- §§158, 175, 177. Recognition at majority concerns standing and
-- capacity. Ownership by contract requires its own determinations.
structure Family (A : Type) where
  adult : A → Prop
  legal : A → Prop
  ableToOwn : A → Prop
  ableToFound : A → Prop
  release : ∀ x, adult x → legal x ∧ ableToOwn x ∧ ableToFound x

theorem independentPerson (u : Family Person) (x : Person) (h : u.adult x) :
    u.legal x ∧ u.ableToOwn x ∧ u.ableToFound x ∧
    ∀ y t, tr.contract x y t → tr.owner y x ∧ tr.person y x := by
  obtain ⟨a,b,c⟩ := u.release x h
  refine ⟨a,b,c,?_⟩
  intro y t contract
  exact ((partiesToContract tr x y t contract).1.2).symm

structure Labour (P : Type) where
  earns : P → Prop
  linked : P → Prop
  contributes : P → Prop
  sustains : P → Prop
  tied : ∀ p, earns p → linked p
  exchange : ∀ p, linked p → earns p → contributes p
  stock : ∀ p, earns p → contributes p → sustains p

variable {P : Type}
theorem ownAndOthers (s : Labour P) (p : P) (h : s.earns p) :
    s.linked p ∧ s.contributes p :=
  ⟨s.tied p h,s.exchange p (s.tied p h) h⟩

theorem commonResources (s : Labour P) (p : P) (h : s.earns p) :
    s.linked p ∧ s.contributes p ∧ s.sustains p := by
  obtain ⟨dep,give⟩ := ownAndOthers s p h
  exact ⟨dep,give,s.stock p h give⟩

-- Enz. §§525–526. Mechanisation here is a possibility.
theorem divisionOfLabour (singled divided uniform increased restricted dependent
    mechanical replaceable : Prop) (h : singled)
    (partition : singled → divided) (abstraction : divided → uniform)
    (effect : uniform → increased ∧ restricted)
    (dependence : restricted → dependent)
    (mechanism : restricted → mechanical)
    (possible : mechanical → replaceable) :
    divided ∧ increased ∧ dependent ∧ replaceable := by
  have d := partition h
  obtain ⟨more,limited⟩ := effect (abstraction d)
  exact ⟨d,more,dependence limited,possible (mechanism limited)⟩

-- §§251–255. This is the case of a recognized member who also
-- earns a living through the system of needs.
structure Guild (P : Type) where
  member : P → Prop
  commonEnd : P → Prop
  acknowledged : P → Prop
  supported : P → Prop
  shared : ∀ p, member p → commonEnd p
  family : ∀ p, member p → acknowledged p ∧ supported p

theorem corporateMember (s : Labour P) (u : Guild P)
    (p : P) (h : s.earns p) (member : u.member p) :
    s.linked p ∧ s.sustains p ∧ u.commonEnd p ∧ u.acknowledged p ∧ u.supported p := by
  obtain ⟨link,_,stock⟩ := commonResources s p h
  exact ⟨link,stock,u.shared p member,u.family p member⟩

-- §256. Only the order between these determinations varies.
inductive OrderOfPresentation where | concept | actuality

theorem stateAsGround {C : Type} (first : OrderOfPresentation → C → Prop)
    (state : C) (result : ¬ first .concept state) (ground : first .actuality state) :
    ¬ ∃ fixed : C → Prop, ∀ r, first r state ↔ fixed state :=
  varyingRespect first state ⟨.actuality,.concept,ground,result⟩

-- §§257, 260. Keep the universal end the same in both conclusions.
theorem publicEnd (eth : Ethical Determination) (state : Prop)
    (realizes : state → eth.concrete)
    (d : Determination) (objective : eth.substance d) (forMe : eth.relation d)
    (particular recognized works : Prop)
    (freedom : state → particular ∧ recognized ∧ works)
    (h : state) :
    eth.obligation d ∧ particular ∧ recognized ∧ works :=
  ⟨(ethicalDuty eth (realizes h) d objective forMe).2,freedom h⟩

-- §§150, 155, 255, 261, 264. Fix the individual p throughout.
-- A right is obtained in this relation, not a right with the duty's content.
theorem activityInCorporation (s : Labour P) (u : Guild P)
    (p : P) (h : s.earns p) (member : u.member p)
    (eth : Ethical Determination) (state : Prop) (realizes : state → eth.concrete)
    (d : Determination) (objective : eth.substance d)
    (inOffice : u.member p → u.commonEnd p → eth.relation d)
    (particular recognized works right : Prop)
    (freedom : state → particular ∧ recognized ∧ works)
    (unity : state → eth.obligation d → right)
    (actual : state) :
    s.sustains p ∧ u.supported p ∧ eth.obligation d ∧ right ∧ works := by
  obtain ⟨_,stock,shared,_,family⟩ := corporateMember s u p h member
  obtain ⟨duty,_,_,acts⟩ := publicEnd eth state realizes d objective
    (inOffice member shared) particular recognized works freedom actual
  exact ⟨stock,family,duty,unity actual duty,acts⟩

-- §§302, 308–311: the office's two requirements concern the same representative.
theorem membersInTheEstates (s : Labour P) (u : Guild P)
    (p : P) (earns : s.earns p) (member : u.member p)
    (deputed familiar universal mandated political : P → Prop)
    (elected : deputed p)
    (seat : ∀ q, u.member q → deputed q → political q)
    (localKnowledge : ∀ q, political q → familiar q)
    (charge : ∀ q, deputed q → universal q ∧ ¬ mandated q) :
    s.sustains p ∧ u.commonEnd p ∧ political p ∧ familiar p ∧ universal p ∧ ¬mandated p := by
  obtain ⟨_,stock,aim,_⟩ := corporateMember s u p earns member
  have place := seat p member elected
  exact ⟨stock,aim,place,localKnowledge p place,charge p elected⟩

theorem mediatingEstates (aware legislative twoSided : Prop)
    (required : twoSided → aware ∧ legislative)
    (notHeard : ¬aware ∨ ¬legislative) : ¬twoSided := by
  intro h
  exact notHeard.elim (fun n => n (required h).1) (fun n => n (required h).2)

-- §§275,279–280. The final act and the person in whom it exists.
structure Crown (A : Type) where
  last : A → Prop
  individual : A → Prop
  natural : A → Prop
  birth : A → Prop
  actor : ∃ x, last x
  subject : ∀ x, last x → individual x
  immediate : ∀ x, individual x → natural x
  succession : ∀ x, natural x → birth x

variable {Office : Type} (king : Crown Office)

theorem monarchByBirth :
    ∃ x, king.last x ∧ king.individual x ∧ king.natural x ∧ king.birth x := by
  obtain ⟨x,h⟩ := king.actor
  have a := king.subject x h
  have b := king.immediate x a
  exact ⟨x,h,a,b,king.succession x b⟩

theorem groundsAndDecision (advises grounds answerable : Office → Prop)
    (council : ∃ a, advises a)
    (presents : ∀ a, advises a → grounds a)
    (account : ∀ a, advises a → grounds a → answerable a)
    (exempt : ∀ x, king.last x → ¬ answerable x) :
    ∃ x a, king.last x ∧ king.birth x ∧ grounds a ∧ answerable a ∧ x ≠ a := by
  obtain ⟨x,h,_,_,b⟩ := monarchByBirth king
  obtain ⟨a,c⟩ := council
  have g := presents a c
  have r := account a c g
  exact ⟨x,a,h,b,g,r,fun e => exempt x h (e.symm ▸ r)⟩

theorem legislativeMoments (whole finalAct advice estates aware legislative : Prop)
    (assembly : whole → finalAct ∧ advice ∧ estates)
    (both : estates → aware ∧ legislative) :
    (whole → finalAct ∧ advice ∧ aware ∧ legislative) ∧
    (¬aware ∨ ¬legislative → ¬whole) := by
  exact ⟨fun h => ⟨(assembly h).1,(assembly h).2.1,both (assembly h).2.2⟩,
    fun lost h => mediatingEstates aware legislative estates both lost (assembly h).2.2⟩

theorem responsibilityInLegislation (whole finalAct advice estates aware legislative : Prop)
    (assembly : whole → finalAct ∧ advice ∧ estates)
    (both : estates → aware ∧ legislative)
    (advises grounds answerable : Office → Prop)
    (council : advice → ∃ a, advises a)
    (presents : ∀ a, advises a → grounds a)
    (account : ∀ a, advises a → grounds a → answerable a)
    (exempt : ∀ x, king.last x → ¬ answerable x)
    (w : whole) :
    aware ∧ legislative ∧ finalAct ∧
    ∃ x a, king.last x ∧ king.birth x ∧ grounds a ∧ answerable a ∧ x ≠ a := by
  obtain ⟨f,v,i,g⟩ :=
    (legislativeMoments whole finalAct advice estates aware legislative assembly both).1 w
  exact ⟨i,g,f,groundsAndDecision king advises grounds answerable (council v)
    presents account exempt⟩

theorem remediesForAbuse (hierarchy responsible localRights fromAbove fromBelow : Prop)
    (order : hierarchy ∧ responsible → fromAbove)
    (voice : localRights → fromBelow) :
    hierarchy ∧ responsible ∧ localRights → fromAbove ∧ fromBelow :=
  fun h => ⟨order ⟨h.1,h.2.1⟩,voice h.2.2⟩

theorem theMiddleEstate (hierarchy responsible localRights fromAbove fromBelow : Prop)
    (order : hierarchy ∧ responsible → fromAbove) (voice : localRights → fromBelow)
    (sovereignty isolated arbitrary : Prop)
    (restrain : sovereignty ∧ localRights → ¬ isolated ∧ ¬ arbitrary) :
    hierarchy ∧ responsible ∧ localRights ∧ sovereignty →
    fromAbove ∧ fromBelow ∧ ¬ isolated ∧ ¬ arbitrary := by
  rintro ⟨h,r,l,s⟩
  obtain ⟨a,b⟩ := remediesForAbuse hierarchy responsible localRights fromAbove
    fromBelow order voice ⟨h,r,l⟩
  exact ⟨a,b,restrain ⟨s,l⟩⟩

-- §§301, 308–311. The deputy comes from the organized civil sphere.
theorem interestsOfTheDeputy (u : Guild P) (p : P)
    (member : u.member p)
    (deputy informed universal mandated political concrete contribution : P → Prop)
    (chosen : deputy p) (seat : ∀ q, u.member q → deputy q → political q)
    (knowledge : ∀ q, political q → informed q)
    (charge : ∀ q, deputy q → universal q ∧ ¬ mandated q)
    (insight : ∀ q, deputy q → concrete q → contribution q) (sees : concrete p) :
    informed p ∧ universal p ∧ ¬ mandated p ∧ contribution p := by
  obtain ⟨v,n⟩ := charge p chosen
  exact ⟨knowledge p (seat p member chosen),v,n,insight _ chosen sees⟩

theorem chambers (land movable mediates separate divided : Prop)
    (apart : land → movable → mediates → separate)
    (form : land → movable → separate → divided) :
    land ∧ movable ∧ mediates → separate ∧ divided :=
  fun ⟨l,m,k⟩ => ⟨apart l m k,form l m (apart l m k)⟩

theorem supportOfTheOtherHouse (land movable mediates separate divided : Prop)
    (apart : land → movable → mediates → separate)
    (form : land → movable → separate → divided)
    (mature lessDirect agrees impartial weight : Prop)
    (instances : divided → mature ∧ lessDirect)
    (sides : separate → agrees → impartial)
    (greater : impartial → weight)
    (given : land ∧ movable ∧ mediates) :
    mature ∧ lessDirect ∧ (agrees → impartial ∧ weight) := by
  obtain ⟨a,b⟩ := chambers land movable mediates separate divided apart form given
  exact ⟨(instances b).1,(instances b).2,fun h => ⟨sides a h,greater (sides a h)⟩⟩

-- §§301, 314–315. Participation belongs to the estates. The insight
-- developed by publicity belongs to public opinion in this setting.
theorem knowledgeThroughPublicity
    (participation openMeeting wider trueThought insight judgement : Prop)
    (spread : participation → openMeeting → wider)
    (learn : wider → trueThought ∧ insight)
    (education : trueThought → insight → judgement)
    (part : participation) (publicity : openMeeting) :
    wider ∧ trueThought ∧ insight ∧ judgement := by
  have k := spread part publicity
  obtain ⟨t,i⟩ := learn k
  exact ⟨k,t,i,education t i⟩

theorem anticipationOfCriticism {A : Type} (official deputy exposed care : A → Prop)
    (observers : ∀ x, official x ∨ deputy x → exposed x)
    (pressure : ∀ x, exposed x → care x) :
    ∀ x, (official x → care x) ∧ (deputy x → care x) :=
  fun x => ⟨fun h => pressure x (observers x (.inl h)),fun h => pressure x (observers x (.inr h))⟩

theorem civilScrutiny (hierarchy responsible localRights fromAbove fromBelow : Prop)
    (order : hierarchy ∧ responsible → fromAbove) (voice : localRights → fromBelow)
    (sovereignty isolated arbitrary : Prop)
    (restrain : sovereignty ∧ localRights → ¬ isolated ∧ ¬ arbitrary)
    (y : P) (official deputy exposed care concrete contribution : P → Prop)
    (insight : ∀ q, deputy q → concrete q → contribution q) (sees : concrete y)
    (observers : ∀ x, official x ∨ deputy x → exposed x)
    (pressure : ∀ x, exposed x → care x) (x : P)
    (serves : official x) (sits : deputy y)
    (h : hierarchy ∧ responsible ∧ localRights ∧ sovereignty) :
    fromAbove ∧ fromBelow ∧ ¬ isolated ∧ ¬ arbitrary ∧ contribution y ∧ care x ∧ care y := by
  obtain ⟨a,b,c,d⟩ := theMiddleEstate hierarchy responsible localRights fromAbove fromBelow
    order voice sovereignty isolated arbitrary restrain h
  have f := anticipationOfCriticism official deputy exposed care observers pressure
  have info := insight y sits sees
  exact ⟨a,b,c,d,info,(f x).1 serves,(f y).2 sits⟩

theorem judgementOfOpinion (basis expressed essential accidental respect disregard : Prop)
    (content : basis → essential) (appearance : expressed → accidental)
    (honour : essential → respect) (discount : accidental → disregard) :
    basis ∧ expressed → essential ∧ accidental ∧ respect ∧ disregard := by
  intro g
  have s := content g.1
  have a := appearance g.2
  exact ⟨s,a,honour s,discount a⟩

-- §§305–308 and 312. L and B are contributions to deliberation.
-- B is instantiated at the representative place in question.
structure LandedEstate where
  familyLand : Prop
  entail : Prop
  ownWill : Prop
  independent : Prop
  settled : Prop
  position : Prop
  mediation : Prop
  principle : familyLand → ownWill
  estate : entail → independent
  status : ownWill → independent → settled
  place : settled → position ∧ mediation

variable (landed : LandedEstate)

theorem placeOfTheFirstEstate (f : landed.familyLand) (e : landed.entail) :
    landed.independent ∧ landed.position ∧ landed.mediation := by
  have i := landed.estate e
  exact ⟨i, landed.place (landed.status (landed.principle f) i)⟩

-- §303 refers the second estate back to the labour mediating particular needs.
theorem deliberationByDeputies (s : Labour P) (u : Guild P) (p : P)
    (earns : s.earns p) (member : u.member p)
    (deputy familiar universal mandated political : P → Prop)
    (chosen : deputy p) (seat : ∀ q, u.member q → deputy q → political q)
    (knowledge : ∀ q, political q → familiar q)
    (charge : ∀ q, deputy q → universal q ∧ ¬ mandated q)
    (f : landed.familyLand) (e : landed.entail)
    (otherSeats separate divided : Prop) (others : otherSeats)
    (apart : landed.position → (political p ∧ otherSeats) → landed.mediation → separate)
    (form : landed.position → (political p ∧ otherSeats) → separate → divided)
    (mature lessDirect agrees impartial weight : Prop)
    (instances : divided → mature ∧ lessDirect)
    (sides : separate → agrees → impartial) (greater : impartial → weight) :
    (s.sustains p ∧ u.commonEnd p ∧ familiar p ∧ universal p ∧ ¬ mandated p) ∧
    mature ∧ lessDirect ∧ (agrees → impartial ∧ weight) := by
  obtain ⟨stock,aim,politics,knows,general,free⟩ :=
    membersInTheEstates s u p earns member deputy familiar universal mandated political
      chosen seat knowledge charge
  obtain ⟨_,l,m⟩ := placeOfTheFirstEstate landed f e
  exact ⟨⟨stock,aim,knows,general,free⟩,
    supportOfTheOtherHouse landed.position (political p ∧ otherSeats) landed.mediation
      separate divided apart form mature lessDirect agrees impartial weight instances
      sides greater ⟨l,⟨politics,others⟩,m⟩⟩


-- §§316–318. The ability to judge better in §315 concerns the
-- educated public. The criterion of distinction is a different matter.
theorem basisOfOpinion (publicOpinion basis expressed essential accidental respect disregard : Prop)
    (twoAspects : publicOpinion → basis ∧ expressed)
    (content : basis → essential) (appearance : expressed → accidental)
    (honour : essential → respect) (discount : accidental → disregard)
    (criterion elevation independent deed : Prop)
    (lacks : publicOpinion → ¬ criterion ∧ ¬ elevation)
    (condition : ¬ criterion ∧ ¬ elevation → deed → independent)
    (h : publicOpinion) :
    respect ∧ disregard ∧ (deed → independent) := by
  obtain ⟨_,_,r,d⟩ := judgementOfOpinion basis expressed essential accidental respect
    disregard content appearance honour discount (twoAspects h)
  exact ⟨r,d,condition (lacks h)⟩

-- §318. The public's subsequent recognition concerns the achievement.
theorem laterRecognition (publicOpinion basis expressed essential accidental respect disregard : Prop)
    (twoAspects : publicOpinion → basis ∧ expressed)
    (content : basis → essential) (appearance : expressed → accidental)
    (honour : essential → respect) (discount : accidental → disregard)
    (criterion elevation independent deed : Prop)
    (lacks : publicOpinion → ¬ criterion ∧ ¬ elevation)
    (condition : ¬ criterion ∧ ¬ elevation → deed → independent)
    (accepted acknowledged familiar : Prop)
    (eventually : publicOpinion → deed → accepted ∧ acknowledged ∧ familiar)
    (o : publicOpinion) (g : deed) :
    respect ∧ disregard ∧ independent ∧ accepted ∧ acknowledged ∧ familiar := by
  obtain ⟨r,d,free⟩ := basisOfOpinion publicOpinion basis expressed essential accidental
    respect disregard twoAspects content appearance honour discount criterion elevation
    independent deed lacks condition o
  exact ⟨r,d,free g,eventually o g⟩

-- §§315–318. The same public opinion acquires insight and still
-- lacks a criterion of distinction within itself.
theorem judgingTheAffairsOfState {O : Type}
    (participation openMeeting wider : Prop)
    (opinion trueThought insight canJudge : O → Prop)
    (s : O) (o : opinion s)
    (spread : participation → openMeeting → wider)
    (learn : wider → ∀ t, opinion t → trueThought t ∧ insight t)
    (education : ∀ t, opinion t → trueThought t → insight t → canJudge t)
    (part : participation) (publicity : openMeeting)
    (basis expressed essential accidental respect disregard : Prop)
    (twoAspects : opinion s → basis ∧ expressed)
    (content : basis → essential) (appearance : expressed → accidental)
    (honour : essential → respect) (discount : accidental → disregard)
    (criterion elevation independent deed : Prop)
    (lacks : opinion s → ¬ criterion ∧ ¬ elevation)
    (condition : ¬ criterion ∧ ¬ elevation → deed → independent) :
    canJudge s ∧ respect ∧ disregard ∧ ¬ criterion ∧ ¬ elevation ∧ (¬ independent → ¬ deed) := by
  have j := (knowledgeThroughPublicity participation openMeeting wider (trueThought s)
    (insight s) (canJudge s) spread (fun h => learn h s o) (education s o)
    part publicity).2.2.2
  obtain ⟨r,d,n⟩ := basisOfOpinion (opinion s) basis expressed essential accidental
    respect disregard twoAspects content appearance honour discount criterion elevation
    independent deed lacks condition o
  exact ⟨j,r,d,(lacks o).1,(lacks o).2,fun no g => no (n g)⟩

theorem securityOfCommunication (rules direct rational firm openMeeting insight
    slight indifferent harmless indirect : Prop)
    (law : rules → direct) (hearing : openMeeting → insight → slight)
    (social : rational → firm → slight → indifferent → harmless)
    (protection : harmless → indirect) :
    rules ∧ rational ∧ firm ∧ openMeeting ∧ insight ∧ indifferent → direct ∧ indirect :=
  fun ⟨r,c,f,o,i,d⟩ => ⟨law r,protection (social c f (hearing o i) d)⟩

-- §319 adds the expression of informed judgement in the assembly.
theorem educatedPublic
    (participation openMeeting wider trueThought insight judgement : Prop)
    (spread : participation → openMeeting → wider)
    (learn : wider → trueThought ∧ insight)
    (education : trueThought → insight → judgement)
    (part : participation) (publicity : openMeeting)
    (rules direct rational firm voicedInsight slight indifferent harmless indirect : Prop)
    (law : rules → direct) (hearing : openMeeting → voicedInsight → slight)
    (social : rational → firm → slight → indifferent → harmless)
    (protection : harmless → indirect) (conditions : rules ∧ rational ∧ firm ∧ voicedInsight ∧ indifferent) :
    judgement ∧ direct ∧ indirect := by
  have educated := knowledgeThroughPublicity participation openMeeting wider trueThought
    insight judgement spread learn education part publicity
  obtain ⟨r,c,f,i,d⟩ := conditions
  exact ⟨educated.2.2.2, securityOfCommunication rules direct rational firm openMeeting
    voicedInsight slight indifferent harmless indirect law hearing social protection ⟨r,c,f,publicity,i,d⟩⟩

-- §319 Anm. links the danger of an actual speech offence explicitly to §218.
theorem injuryByPublication (f : j.first offence) (r : j.againstRight offence)
    (c : j.cancels reply offence) (court privateAct punishment : Act → Prop)
    (impartial : ∀ a, court a → ¬ privateAct a)
    (penalty : ∀ a b, j.restored a → j.cancels b a → court b → punishment b)
    (inLaw publicInjury prosecution : Prop)
    (standing : inLaw → j.crime offence → publicInjury)
    (office : publicInjury → prosecution → court reply)
    (valid : inLaw) (takenUp : prosecution)
    (dangerRelevant speechEffect audienceMatters : Prop)
    (socialRisk : publicInjury → dangerRelevant)
    (ground : dangerRelevant → speechEffect → audienceMatters) (speech : speechEffect) :
    audienceMatters ∧ punishment reply ∧ ¬privateAct reply ∧ j.equivalent offence reply := by
  obtain ⟨injury,law⟩ := injuryToThePublic j offence reply f r c court privateAct punishment
    impartial penalty inLaw publicInjury prosecution standing office valid takenUp
  exact ⟨ground (socialRisk injury) speech,law⟩

-- §§278–279, 321–322, 329 and Enc. §544. The person is supplied by the
-- internal constitution. The scope of external action comes from §329.
structure External where
  stateAsOne : Prop
  actsAsOne : Office → Prop
  foreign : Office → Prop
  treaty : Office → Prop
  exclusion : Prop
  independent : Prop
  subject : stateAsOne → ∀ x, king.last x → king.individual x → actsAsOne x
  power : ∀ x, actsAsOne x → foreign x
  representation : ∀ x, foreign x → treaty x
  negative : stateAsOne → exclusion
  outward : exclusion → independent

variable (ext : External king)

theorem stateAsIndividual (united : ext.stateAsOne) :
    ext.independent ∧ ∃ x, king.last x ∧ ext.actsAsOne x ∧ ext.foreign x ∧ ext.treaty x := by
  obtain ⟨x,h,i,_,_⟩ := monarchByBirth king
  have a := ext.subject united x h i
  have p := ext.power x a
  exact ⟨ext.outward (ext.negative united),x,h,a,p,ext.representation x p⟩

-- §§320–321. The subjectivity in the two clauses is the same.
-- The actuality of the state's individuality still requires §§278–279.
theorem subjectivityOfTheState {S : Type} (s : S) (united : ext.stateAsOne)
    (basis expressed essential accidental respect disregard : Prop)
    (content : basis → essential) (appearance : expressed → accidental)
    (honour : essential → respect) (discount : accidental → disregard)
    (given : basis ∧ expressed)
    (assertion outer : S → Prop) (actual : S → Office → Prop)
    (claim : assertion s) (extreme : accidental → assertion s → outer s)
    (embodied : ∀ x, king.last x → ext.actsAsOne x → actual s x) :
    respect ∧ disregard ∧ outer s ∧
    ∃ x, king.last x ∧ ext.actsAsOne x ∧ actual s x := by
  obtain ⟨_,a,r,d⟩ := judgementOfOpinion basis expressed essential accidental
    respect disregard content appearance honour discount given
  obtain ⟨_,x,l,h,_,_⟩ := stateAsIndividual king ext united
  exact ⟨r,d,extreme a claim,x,l,h,embodied x l h⟩

theorem authorityInExternalAffairs (united : ext.stateAsOne)
    {Measure : Type} (warOrPeace individual legislative : Measure → Prop)
    (occasion : ∀ t, warOrPeace t → individual t)
    (scope : ∀ t, legislative t → ¬ individual t) :
    ∃ x, ext.foreign x ∧ ext.treaty x ∧ ∀ t, warOrPeace t → ¬ legislative t := by
  obtain ⟨_,x,_,_,p,treaty⟩ := stateAsIndividual king ext united
  exact ⟨x,p,treaty,fun t h l => scope t l (occasion t h)⟩

-- We fix a pair of states. Recognition is indexed by the recognizing state.
structure Dealings (S : Type) where
  independent : S → S → Prop
  claim : S → S → Prop
  accepts : S → S → Prop
  willing : S → S → Prop
  assurance : S → S → Prop
  entitled : ∀ x y, independent x y → claim x y
  will : ∀ x y, accepts y x → willing y x
  guarantee : ∀ x y, accepts y x → assurance x y

variable {Nation : Type} (d : Dealings Nation) (a b : Nation)

-- §§322, 329, 331. The argument starts with the state taken above.
-- Its external office is domestic in origin. The other state has a will of its own.
theorem claimToRecognition (united : ext.stateAsOne)
    (pairing : ext.independent → d.independent a b) :
    (∃ x, king.last x ∧ ext.foreign x ∧ ext.treaty x) ∧
      d.claim a b ∧ (¬ d.willing b a ∨ ¬ d.assurance a b → ¬ d.accepts b a) := by
  obtain ⟨i,x,last,_,foreign,treaty⟩ := stateAsIndividual king ext united
  exact ⟨⟨x,last,foreign,treaty⟩,d.entitled a b (pairing i),fun n h =>
    n.elim (fun w => w (d.will a b h)) (fun g => g (d.guarantee a b h))⟩

-- §333, Enc. §§545,547. Obligations and their realization have separate predicates.
theorem keepingTreaties (accord obligation carried particularA particularB : Prop)
    (binding : accord → obligation)
    (wills : reciprocal d.independent a b → carried → particularA ∧ particularB)
    (sovereign : reciprocal d.independent a b) (signed : accord) :
    obligation ∧ (¬ particularA ∨ ¬ particularB → ¬ carried) := by
  refine ⟨binding signed,fun n h => ?_⟩
  exact n.elim (fun x => x (wills sovereign h).1) (fun y => y (wills sovereign h).2)

theorem termsOfPeace (peace powers : Prop)
    (settlement : peace → reciprocal d.accepts a b ∧ powers) (h : peace) :
    reciprocal d.willing a b ∧ reciprocal d.assurance a b ∧ powers := by
  obtain ⟨⟨p,q⟩,terms⟩ := settlement h
  exact ⟨⟨d.will b a p,d.will a b q⟩,⟨d.guarantee a b q,d.guarantee b a p⟩,terms⟩

-- Enc. §547 calls peace settlements positive treaties. The right r is
-- singled out among the particular powers fixed by this settlement.
theorem peaceAsTreaty {Right : Type} (peace lasting kept : Prop)
    (fixes realized : Right → Prop) (givesEffect : Nation → Right → Prop)
    (settlement : peace → reciprocal d.accepts a b ∧ (lasting ∧ ∃ r, fixes r))
    (binding : peace → kept)
    (wills : ∀ r, fixes r → reciprocal d.independent a b →
      realized r → givesEffect a r ∧ givesEffect b r)
    (independent : reciprocal d.independent a b) (h : peace) :
    reciprocal d.willing a b ∧ reciprocal d.assurance a b ∧ lasting ∧ kept ∧
    ∃ r, fixes r ∧ (¬ givesEffect a r ∨ ¬ givesEffect b r → ¬ realized r) := by
  obtain ⟨w,g,l,r,f⟩ := termsOfPeace d a b peace (lasting ∧ ∃ r, fixes r) settlement h
  have both := keepingTreaties d a b peace kept (realized r) (givesEffect a r)
    (givesEffect b r) binding (wills r f) independent h
  exact ⟨w,g,l,both.1,r,f,both.2⟩

theorem limitsOfWar (war bond provisional peace envoys limitsOnTargets : Prop)
    (remains : reciprocal d.accepts a b → war → bond)
    (passing : bond → provisional)
    (limit : provisional → peace)
    (respected : peace → envoys)
    (spared : peace → limitsOnTargets)
    (regard : reciprocal d.accepts a b) (hostility : war) :
    bond ∧ provisional ∧ peace ∧ envoys ∧ limitsOnTargets := by
  have h := remains regard hostility
  have t := passing h
  have p := limit t
  exact ⟨h,t,p,respected p,spared p⟩

-- §334 makes war necessary for a decision in this stated case.
-- No occurrence of war follows merely from a disputed treaty.
theorem decisionInDispute (dispute agreement decision war : Prop)
    (onlyByWar : dispute → ¬ agreement → decision → war)
    (bond provisional possible envoys limitsOnTargets : Prop)
    (remains : reciprocal d.accepts a b → war → bond)
    (passing : bond → provisional)
    (limit : provisional → possible)
    (respected : possible → envoys)
    (spared : possible → limitsOnTargets)
    (regard : reciprocal d.accepts a b) (issue : dispute) (no : ¬ agreement) :
    decision → war ∧ provisional ∧ possible ∧ envoys ∧ limitsOnTargets := by
  intro resolved
  have w := onlyByWar issue no resolved
  have h := limitsOfWar d a b war bond provisional possible envoys limitsOnTargets
    remains passing limit respected spared regard w
  exact ⟨w,h.2⟩

-- The same two states figure at both stages. Their standing in war
-- and the recognition fixed by the peace are indexed separately.
theorem peaceInWar (war bond provisional possible envoys limitsOnTargets : Prop)
    (remains : reciprocal d.accepts a b → war → bond)
    (passing : bond → provisional)
    (limit : provisional → possible)
    (respected : possible → envoys)
    (spared : possible → limitsOnTargets)
    (hostility : war) (recognized : reciprocal d.accepts a b)
    (later : Dealings Nation) {Right : Type} (peace lasting kept : Prop)
    (fixes realized : Right → Prop) (givesEffect : Nation → Right → Prop)
    (settlement : peace → reciprocal later.accepts a b ∧ (lasting ∧ ∃ r, fixes r))
    (binding : peace → kept)
    (wills : ∀ r, fixes r → reciprocal later.independent a b →
      realized r → givesEffect a r ∧ givesEffect b r) :
    possible ∧ envoys ∧ limitsOnTargets ∧
      (reciprocal later.independent a b → peace → reciprocal later.willing a b ∧ reciprocal later.assurance a b ∧
        lasting ∧ kept ∧ ∃ r, fixes r ∧
          (¬ givesEffect a r ∨ ¬ givesEffect b r → ¬ realized r)) := by
  have hit := limitsOfWar d a b war bond provisional possible envoys limitsOnTargets
    remains passing limit respected spared recognized hostility
  exact ⟨hit.2.2.1,hit.2.2.2.1,hit.2.2.2.2,
    peaceAsTreaty later a b peace lasting kept fixes realized givesEffect
      settlement binding wills⟩

-- §§329, 334, 338 and Encyclopaedia §547. In the first state a,
-- relations with b through envoys fall to the power identified in §329.
-- The later settlement is conditional. Neither offices nor recognition
-- are transported from the time of the dispute into the later treaty.
theorem envoysOfTheState {Envoy : Type} (united : ext.stateAsOne)
    (mission : Office → Envoy → Prop) (respect : Envoy → Prop)
    (dispute agreement decision war bond provisional possible targets : Prop)
    (onlyByWar : dispute → ¬ agreement → decision → war)
    (remains : reciprocal d.accepts a b → war → bond)
    (passing : bond → provisional)
    (limit : provisional → possible)
    (respected : possible → ∀ x, ext.foreign x → ∀ e, mission x e → respect e)
    (spared : possible → targets)
    (regard : reciprocal d.accepts a b) (issue : dispute) (no : ¬ agreement)
    (later : Dealings Nation) {Right : Type} (peace lasting kept : Prop)
    (fixes realized : Right → Prop) (givesEffect : Nation → Right → Prop)
    (settlement : peace → reciprocal later.accepts a b ∧ (lasting ∧ ∃ r, fixes r))
    (binding : peace → kept)
    (wills : ∀ r, fixes r → reciprocal later.independent a b →
      realized r → givesEffect a r ∧ givesEffect b r) :
    ∃ x, king.last x ∧ ext.foreign x ∧ ext.treaty x ∧
      (decision → war ∧ possible ∧ (∀ e, mission x e → respect e) ∧ targets ∧
        (reciprocal later.independent a b → peace →
          reciprocal later.willing a b ∧ reciprocal later.assurance a b ∧
          lasting ∧ kept ∧ ∃ r, fixes r ∧
            (¬ givesEffect a r ∨ ¬ givesEffect b r → ¬ realized r))) := by
  obtain ⟨_,x,last,_,foreign,treaty⟩ := stateAsIndividual king ext united
  refine ⟨x,last,foreign,treaty,?_⟩
  intro j
  have w := onlyByWar issue no j
  obtain ⟨k,env,c,h⟩ := peaceInWar d a b war bond provisional possible _ targets
    remains passing limit respected spared w regard later peace lasting kept
    fixes realized givesEffect settlement binding wills
  exact ⟨w,k,env x foreign,c,h⟩

-- Philosophy of Right §§279 Remark, 344, 348. The person who leads
-- the action is not thereby identified with the constitutional sovereign.
structure HistoricalWork (A P O : Type) where
  historical : A → Prop
  action : A → Prop
  leads : P → A → Prop
  instrument : P → A → Prop
  immediate : P → A → Prop
  hidden : P → A → Prop
  object : P → A → Prop
  aim : P → A → Prop
  inHistory : ∀ a, historical a → action a
  head : ∀ a, action a → ∃ p, leads p a
  work : ∀ a p, historical a → leads p a → instrument p a
  bearer : ∀ a p, historical a → leads p a → immediate p a
  implicitWork : ∀ a p, immediate p a → hidden p a
  aims : ∀ a p, hidden p a → ¬object p a ∧ ¬aim p a
  posterity : O → Prop
  glory : O → P → A → Prop
  credit : O → P → A → Prop
  formalShare : P → A → Prop
  publicReward : ∀ a p, historical a → leads p a →
    ∃ o, posterity o ∧ glory o p a ∧ ¬credit o p a
  reward : ∀ a p o, instrument p a → glory o p a → formalShare p a

variable {Act Agent Public : Type} (h : HistoricalWork Act Agent Public)

theorem headOfAnAction (a : Act) (w : h.historical a) :
    ∃ p, h.leads p a ∧ h.instrument p a ∧ h.immediate p a ∧ h.hidden p a ∧ ¬h.object p a ∧ ¬h.aim p a := by
  obtain ⟨p,l⟩ := h.head a (h.inHistory a w)
  have t := h.work a p w l
  have i := h.bearer a p w l
  have u := h.implicitWork a p i
  exact ⟨p,l,t,i,u,h.aims a p u⟩

-- Encyclopaedia §551 explains the form of the reward attested in §348.
theorem fameInPosterity (a : Act) (w : h.historical a) :
    ∃ p o, h.leads p a ∧ ¬h.aim p a ∧ h.posterity o ∧ h.glory o p a ∧
      ¬h.credit o p a ∧ h.formalShare p a := by
  obtain ⟨p,l,t,_,_,_,n⟩ := headOfAnAction h a w
  obtain ⟨o,s,g,c⟩ := h.publicReward a p w l
  exact ⟨p,o,l,n,s,g,c,h.reward a p o t g⟩

-- §§316–318 apply to posterity's public opinion as a whole.
-- A particular award of fame is not assigned to either evaluation here.
theorem judgementInPosterity (a : Act) (w : h.historical a)
    (basis expressed essential accidental respect disregard criterion elevation : Public → Prop)
    (two : ∀ o, h.posterity o → basis o ∧ expressed o)
    (content : ∀ o, basis o → essential o) (appearance : ∀ o, expressed o → accidental o)
    (honour : ∀ o, essential o → respect o) (discount : ∀ o, accidental o → disregard o)
    (lacks : ∀ o, h.posterity o → ¬criterion o ∧ ¬elevation o) :
    ∃ p o, h.glory o p a ∧ ¬h.credit o p a ∧ h.formalShare p a ∧
      respect o ∧ disregard o ∧ ¬criterion o ∧ ¬elevation o := by
  obtain ⟨p,o,_,_,s,g,c,f⟩ := fameInPosterity h a w
  obtain ⟨_,_,r,d⟩ := judgementOfOpinion (basis o) (expressed o) (essential o)
    (accidental o) (respect o) (disregard o) (content o) (appearance o)
    (honour o) (discount o) (two o s)
  exact ⟨p,o,g,c,f,r,d,lacks o s⟩

-- Phenomenology ¶¶665–666, Philosophy of Right §124 Remark.
-- The rejected inference has the consequence alone as its ground.
theorem judgementFromFame (a : Act) (w : h.historical a)
    (imputes consequence warrantsOnlyAim : Agent → Act → Prop)
    (reading : ∀ p o, h.glory o p a → imputes p a)
    (result : ∀ p o, h.glory o p a → h.formalShare p a → consequence p a)
    (critique : ∀ p, consequence p a → ¬ warrantsOnlyAim p a) :
    ∃ p o, h.glory o p a ∧ imputes p a ∧ consequence p a ∧ ¬ warrantsOnlyAim p a := by
  obtain ⟨p,o,_,_,_,g,_,f⟩ := fameInPosterity h a w
  have c := result p o g f
  exact ⟨p,o,g,reading p o g,c,critique p c⟩

-- Phenomenology §§788, 798, 805 and Science of Logic, GW 11:33.
-- The argument tracks a content through changes of form.
structure Knowing (C : Type) where
  presented : C → Prop
  shapedAsSelf : C → Prop
  comprehended : C → Prop
  endOfCourse : C → Prop
  pure : C → Prop
  simple : C → Prop
  completion : ∀ c, shapedAsSelf c → comprehended c
  concept : ∀ c, comprehended c → endOfCourse c
  outcome : ∀ c, endOfCourse c → pure c
  unity : ∀ c, pure c → simple c

variable {Content : Type} (w : Knowing Content)

theorem conceptAsElement (c : Content) (pres : w.presented c) (self : w.shapedAsSelf c) :
    w.presented c ∧ w.comprehended c ∧ w.endOfCourse c := by
  have h := w.completion c self
  exact ⟨pres,h,w.concept c h⟩

theorem returnToLogic (c : Content) (pres : w.presented c) (self : w.shapedAsSelf c) :
    w.presented c ∧ w.comprehended c ∧ w.pure c ∧ w.simple c := by
  obtain ⟨r,k,e⟩ := conceptAsElement w c pres self
  exact ⟨r,k,pureKnowing _ _ _ e (w.outcome c) (w.unity c)⟩

-- §572 applies both determinations to the same differentiated content.
theorem artAndReligion {C : Type} (inUnity distinct necessary free : C → Prop)
    (differentiated : ∀ c, inUnity c → distinct c → necessary c)
    (seenFree : ∀ c, inUnity c → necessary c → free c) :
    ∀ c, inUnity c → distinct c → necessary c ∧ free c := by
  intro c h d
  have n := differentiated c h d
  exact ⟨n,seenFree c h n⟩


-- A first presentation and the determination reached at the end are
-- compared for the role they occupy, not identified as contents.
theorem circleOfScience (a b r : X) (one : m.negates b a) (two : m.negates r b)
    (standpoint : X → T) (returnToStart : standpoint r = standpoint a) :
    standpoint r = standpoint a ∧ r ≠ a ∧ m.opens r ∧
      ∃ d, m.grounds d a ∧ m.content r d ∧ ¬ m.content a d := by
  obtain ⟨op,_,diff,d,here,there,_,ground,_⟩ :=
    resultAndBeginning m a b r one two
  exact ⟨returnToStart,diff,op,d,ground,here,there⟩

-- §§244, 381, 575–577. Each edge is an occurrence of a passage
-- in this exposition. The third middle is reason knowing itself.
structure Figures (Y : Type) where
  logic : Y
  nature : Y
  spirit : Y
  reason : Y
  passes : Y → Y → Prop
  presupposes : Y → Y → Prop
  joins : Y → Y → Y → Prop
  manifests : Y → Y → Y → Y → Prop
  release : passes logic nature
  returnFrom : passes nature spirit
  reflection : presupposes spirit nature ∧ joins nature spirit logic
  first : passes logic nature → passes nature spirit → joins logic nature spirit
  third : joins spirit reason nature
  prior : joins logic nature spirit → manifests reason logic nature spirit
  latter : joins nature spirit logic → manifests reason nature spirit logic

variable {Y : Type}
theorem natureInTheMiddle (f : Figures Y) :
    f.passes f.logic f.nature ∧ f.passes f.nature f.spirit ∧
    f.joins f.logic f.nature f.spirit :=
  ⟨f.release,f.returnFrom,f.first f.release f.returnFrom⟩

theorem spiritualReflection (f : Figures Y) :
    f.joins f.logic f.nature f.spirit ∧ f.presupposes f.spirit f.nature ∧
    f.joins f.nature f.spirit f.logic :=
  ⟨(natureInTheMiddle f).2.2,f.reflection⟩

theorem knowingReason (f : Figures Y) :
    f.joins f.spirit f.reason f.nature ∧
    f.manifests f.reason f.logic f.nature f.spirit ∧
    f.manifests f.reason f.nature f.spirit f.logic := by
  obtain ⟨one,_,two⟩ := spiritualReflection f
  exact ⟨f.third,f.prior one,f.latter two⟩

def middleOf (f : Figures Y) (y : Y) := ∃ x z, f.joins x y z

theorem allMiddles (f : Figures Y) :
    ∀ y, y = f.nature ∨ y = f.spirit ∨ y = f.reason → middleOf f y := by
  obtain ⟨one,_,two⟩ := spiritualReflection f
  intro y h
  rcases h with rfl|rfl|rfl
  · exact ⟨_,_,one⟩
  · exact ⟨_,_,two⟩
  · exact ⟨_,_,f.third⟩

-- §§249, 252, 271. Succession here belongs to the exposition.
inductive Stage where | mechanics | physics | organics
structure Nature where
  determinedFromWithin : Prop
  qualified : Prop
  proceeds : Stage → Stage → Prop
  mechanicalResult : determinedFromWithin → qualified
  physics : qualified → proceeds .mechanics .physics
  returnToSelf : Prop
  life : Prop
  organicResult : returnToSelf → life
  organics : life → proceeds .physics .organics

theorem qualifiedMatter (n : Nature) (form : n.determinedFromWithin) :
    n.qualified ∧ n.proceeds .mechanics .physics :=
  ⟨n.mechanicalResult form,n.physics (n.mechanicalResult form)⟩

-- §336. A condition that occurs as a product at another stage
-- has a different status as an immediate presupposition there.
theorem chemicalRoles {R C : Type} (prior result : R → C → Prop) (r t : R) (c : C)
    (h : prior r c) (k : result t c)
    (derived : ∀ i x, result i x → ¬ prior i x) :
    r ≠ t ∧ ¬ ∃ fixed : C → Prop, ∀ i, prior i c ↔ fixed c := by
  have miss := derived t c k
  exact ⟨fun eq => miss (eq ▸ h),varyingRespect prior c ⟨r,t,h,miss⟩⟩

theorem stagesOfNature (n : Nature) (form : n.determinedFromWithin)
    (process : n.returnToSelf) :
    n.proceeds .mechanics .physics ∧ n.proceeds .physics .organics ∧ n.life := by
  have l := n.organicResult process
  exact ⟨(qualifiedMatter n form).2,n.organics l,l⟩

-- Encyclopaedia §261: place as spatial now, movement, matter.
theorem placeAndMatter (spatial temporal exchange movement unity matter : Prop)
    (vanishes : spatial ∧ temporal → exchange)
    (passage : exchange → movement)
    (returns : movement → unity) (actual : unity → matter)
    (here : spatial ∧ temporal) : movement ∧ unity ∧ matter := by
  have h := passage (vanishes here)
  exact ⟨h,returns h,actual (returns h)⟩

theorem systemOfBodies (n : Nature) (gravity distinctBodies system : Prop)
    (difference : gravity → distinctBodies)
    (unity : gravity → distinctBodies → system)
    (totality : system → n.determinedFromWithin)
    (realized : gravity) :
    distinctBodies ∧ system ∧ n.qualified ∧ n.proceeds .mechanics .physics := by
  have d := difference realized
  have s := unity realized d
  exact ⟨d,s,qualifiedMatter n (totality s)⟩

-- §§298–299. Restoration of cohesion belongs to the same body.
theorem resonance {Body : Type} (negated restored alternating sounding : Body → Prop)
    (elastic : ∀ x, negated x → restored x)
    (vibration : ∀ x, negated x → restored x → alternating x)
    (tone : ∀ x, alternating x → sounding x) (x : Body) (h : negated x) :
    restored x ∧ alternating x ∧ sounding x := by
  have r := elastic x h
  have a := vibration x h r
  exact ⟨r,a,tone x a⟩

-- §§302–303. Hegel's conceptual transition, not a rate law.
theorem heatInSound {Body : Type}
    (negated restored alternating sounding realLoss heat expands : Body → Prop)
    (elastic : ∀ x, negated x → restored x)
    (vibration : ∀ x, negated x → restored x → alternating x)
    (tone : ∀ x, alternating x → sounding x)
    (transition : ∀ x, alternating x → realLoss x)
    (warmth : ∀ x, realLoss x → heat x)
    (space : ∀ x, heat x → expands x) (x : Body) (h : negated x) :
    sounding x ∧ heat x ∧ expands x := by
  obtain ⟨_,a,s⟩ := resonance negated restored alternating sounding elastic vibration tone x h
  have w := warmth x (transition x a)
  exact ⟨s,w,space x w⟩

theorem livingReturn (n : Nature) (external reproduced kind : Prop)
    (assimilation : external → reproduced)
    (self : reproduced → n.returnToSelf)
    (genus : reproduced → kind)
    (form : n.determinedFromWithin) (work : external) :
    n.proceeds .mechanics .physics ∧ n.proceeds .physics .organics ∧ n.life ∧ kind := by
  have r := assimilation work
  obtain ⟨m,p,l⟩ := stagesOfNature n form (self r)
  exact ⟨m,p,l,genus r⟩

-- §§366,369–370. The result of reproduction is itself individual.
theorem genusInAnother (n : Nature) (external reproduced kind need : Prop)
    (assimilation : external → reproduced) (self : reproduced → n.returnToSelf)
    (genus : reproduced → kind) (work : external)
    (inadequate lack drive : Prop)
    (felt : kind → inadequate → need) (tension : need → lack)
    (impulse : lack → drive) (one : inadequate)
    : n.life ∧ need ∧ drive := by
  have r := assimilation work
  have l := n.organicResult (self r)
  have g := genus r
  exact ⟨l,felt g one,impulse (tension (felt g one))⟩

theorem productOfGenus {A : Type} (offspring : A → A → Prop)
    (individual transient : A → Prop)
    (product : ∀ x y, offspring x y → individual y)
    (development : ∀ y, individual y → transient y)
    (x y : A) (h : offspring x y) :
    individual y ∧ transient y := ⟨product _ _ h,development _ (product _ _ h)⟩

theorem recurringFinitude {A : Type} (offspring : A → A → Prop)
    (individual transient : A → Prop)
    (product : ∀ x y, offspring x y → individual y)
    (development : ∀ y, individual y → transient y)
    (line : Nat → A) (n : Nat)
    (produced : ∀ k, k < n → offspring (line k) (line (k+1))) :
    ∀ k, k < n → transient (line (k+1)) ∧ individual (line (k+1)) := by
  intro k h
  obtain ⟨a,b⟩ := productOfGenus offspring individual transient product development
    _ _ (produced k h)
  exact ⟨b,a⟩

-- §§371–374. Only organs of the given organism are quantified over.
theorem fixedActivity {O : Type} (affected persists hampers : O → Prop) (ill : Prop)
    (blocks : ∀ x, affected x → persists x → hampers x)
    (condition : (∃ x, affected x ∧ persists x ∧ hampers x) → ill)
    (w : ∃ x, affected x ∧ persists x) :
    ill ∧ ∃ x, hampers x := by
  obtain ⟨x,a,p⟩ := w
  have h := blocks x a p
  exact ⟨condition ⟨x,a,p,h⟩,x,h⟩

theorem recoveryBegun {O : Type} (affected persists hampers : O → Prop)
    (ill fever beginning overcome succumb : Prop)
    (blocks : ∀ x, affected x → persists x → hampers x)
    (condition : (∃ x, affected x ∧ persists x ∧ hampers x) → ill)
    (w : ∃ x, affected x ∧ persists x)
    (response : ill → fever → beginning)
    (finite : ill → overcome ∧ succumb) (sign : fever) :
    beginning ∧ overcome ∧ succumb := by
  have disease := (fixedActivity affected persists hampers ill blocks condition w).1
  exact ⟨response disease sign,finite disease⟩

theorem formInMatter (heat dissolution immanent shape spatial : Prop)
    (undo : heat → dissolution) (total : dissolution → immanent)
    (immediate : immanent → shape) (together : shape → spatial) :
    heat → immanent ∧ shape ∧ spatial := by
  intro h
  have f := total (undo h)
  exact ⟨f,immediate f,together (immediate f)⟩

theorem heatAndShape {Body : Type}
    (negated restored alternating sounding realLoss heat expands : Body → Prop)
    (elastic : ∀ x, negated x → restored x)
    (vibration : ∀ x, negated x → restored x → alternating x)
    (tone : ∀ x, alternating x → sounding x)
    (transition : ∀ x, alternating x → realLoss x)
    (warmth : ∀ x, realLoss x → heat x)
    (space : ∀ x, heat x → expands x) (x : Body) (h : negated x)
    (dissolution immanent shape spatial : Prop)
    (undo : heat x → dissolution) (total : dissolution → immanent)
    (immediate : immanent → shape) (together : shape → spatial) :
    sounding x ∧ expands x ∧ immanent ∧ shape ∧ spatial := by
  obtain ⟨s,w,e⟩ := heatInSound negated restored alternating sounding realLoss heat expands
    elastic vibration tone transition warmth space x h
  exact ⟨s,e,formInMatter (heat x) dissolution immanent shape spatial
    undo total immediate together w⟩

inductive OrganicMoment where | sensibility | irritability | reproduction
inductive OrganicSystem where | nerves | blood | digestion

def realised : OrganicMoment → OrganicSystem
  | .sensibility => .nerves
  | .irritability => .blood
  | .reproduction => .digestion

theorem systemsInEachPart {O : Type} (member : O → Prop)
    (linked : O → OrganicSystem → Prop)
    (penetration : ∀ x, member x → ∀ m, linked x (realised m)) :
    ∀ x, member x → ∀ s, linked x s := by
  intro x h s
  cases s with
  | nerves => exact penetration x h .sensibility
  | blood => exact penetration x h .irritability
  | digestion => exact penetration x h .reproduction

theorem organInIllness {O : Type} (member : O → Prop)
    (linked : O → OrganicSystem → Prop)
    (penetration : ∀ x, member x → ∀ m, linked x (realised m))
    (affected persists hampers : O → Prop) (ill : Prop)
    (blocks : ∀ x, affected x → persists x → hampers x)
    (condition : (∃ x, affected x ∧ persists x ∧ hampers x) → ill)
    (w : ∃ x, member x ∧ affected x ∧ persists x) :
    ill ∧ ∃ x, (∀ s, linked x s) ∧ hampers x := by
  obtain ⟨x,m,a,p⟩ := w
  have disease := (fixedActivity affected persists hampers ill blocks condition ⟨x,a,p⟩).1
  exact ⟨disease,x,systemsInEachPart member linked penetration x m,blocks x a p⟩

theorem restorationOfCirculation (fixedAgain restored : Prop)
    (flow : restored → ¬ fixedAgain) : fixedAgain → ¬ restored :=
  fun f h => flow h f

theorem signsAndRecovery {O : Type} (affected persists hampers : O → Prop)
    (ill fever beginning overcome succumb : Prop)
    (blocks : ∀ x, affected x → persists x → hampers x)
    (condition : (∃ x, affected x ∧ persists x ∧ hampers x) → ill)
    (w : ∃ x, affected x ∧ persists x)
    (response : ill → fever → beginning)
    (finite : ill → overcome ∧ succumb) (sign : fever)
    (fixedAgain restored : O → Prop) (flow : ∀ x, restored x → ¬ fixedAgain x) :
    beginning ∧ overcome ∧ succumb ∧
      ∃ x, affected x ∧ persists x ∧ hampers x ∧ (fixedAgain x → ¬ restored x) := by
  obtain ⟨a,b,c⟩ := recoveryBegun affected persists hampers ill fever beginning
    overcome succumb blocks condition w response finite sign
  obtain ⟨x,e,p⟩ := w
  exact ⟨a,b,c,x,e,p,blocks x e p,restorationOfCirculation (fixedAgain x) (restored x) (flow x)⟩

theorem generationAndFinitude (n : Nature) (external reproduced kind need : Prop)
    (assimilation : external → reproduced) (self : reproduced → n.returnToSelf)
    (genus : reproduced → kind) (work : external)
    (inadequate lack drive : Prop)
    (felt : kind → inadequate → need) (tension : need → lack)
    (impulse : lack → drive) (one : inadequate)
    {A : Type} (offspring : A → A → Prop) (individual transient : A → Prop)
    (product : ∀ x y, offspring x y → individual y)
    (development : ∀ y, individual y → transient y)
    (line : Nat → A) (m : Nat)
    (completed : Prop) (issue : completed → offspring (line 0) (line 1))
    (further : ∀ k, 0 < k → k < m+1 → offspring (line k) (line (k+1))) :
    n.life ∧ need ∧ drive ∧ (completed → ∀ k, k < m+1 →
      transient (line (k+1)) ∧ individual (line (k+1))) := by
  obtain ⟨l,b,d⟩ := genusInAnother n external reproduced kind need assimilation self
    genus work inadequate lack drive felt tension impulse one
  refine ⟨l,b,d,fun h => recurringFinitude offspring individual transient product development
    line (m+1) ?_⟩
  intro k t
  cases k with
  | zero => exact issue h
  | succ i => exact further _ (Nat.zero_lt_succ i) t


-- §§370, 374–375. Both capacities belong to this finite organism.
theorem finiteEvenInRecovery {A O : Type}
    (offspring : A → A → Prop) (individual transient : A → Prop)
    (product : ∀ x y, offspring x y → individual y)
    (development : ∀ y, individual y → transient y)
    (x y : A) (born : offspring x y)
    (affected persists hampers : O → Prop)
    (ill overcome succumb : A → Prop) (fever beginning : Prop)
    (blocks : ∀ o, affected o → persists o → hampers o)
    (condition : (∃ o, affected o ∧ persists o ∧ hampers o) → ill y)
    (w : ∃ o, affected o ∧ persists o)
    (response : ill y → fever → beginning)
    (finite : ∀ t, individual t → ill t → overcome t ∧ succumb t)
    (sign : fever) :
    beginning ∧ overcome y ∧ succumb y ∧ transient y := by
  obtain ⟨one,ends⟩ := productOfGenus offspring individual transient product development x y born
  obtain ⟨a,b,c⟩ := recoveryBegun affected persists hampers (ill y) fever beginning
    (overcome y) (succumb y) blocks condition w response (finite y one) sign
  exact ⟨a,b,c,ends⟩

-- §§313–315
theorem endsOfMagnetism {Pole : Type} (x y : Pole) (pull push : Pole → Prop)
    (near : pull x) (far : push y) (apart : ∀ p, pull p → ¬ push p) : x ≠ y :=
  fun same => apart x near (same.symm ▸ far)

theorem crystallized (product crystal neutral surface interior : Prop)
    (asProduct : product → crystal)
    (poles : crystal → neutral) (form : crystal → surface ∧ interior)
    (finished : product) :
    crystal ∧ neutral ∧ surface ∧ interior := by
  have h := asProduct finished
  exact ⟨h,poles h,form h⟩

-- §§312–316. Polarity concerns one and the same third body.
-- "finished" records the passage of an activity into its product.
structure Formation (Pole : Type) where
  active : Prop
  pull : Pole → Prop
  push : Pole → Prop
  apart : ∀ p, pull p → ¬ push p
  pair : active → ∃ x y, pull x ∧ push y
  finished : Prop
  crystal : Prop
  neutral : Prop
  surface : Prop
  interior : Prop
  product : finished → crystal
  poles : crystal → neutral
  form : crystal → surface ∧ interior
  atRest : Pole → Pole → Prop
  cancelled : ∀ x y, x ≠ y → pull x → push y → neutral → atRest x y

variable {Pole : Type} (g : Formation Pole)

theorem differencesInForm (stage : g.active) :
    ∃ x y, x ≠ y ∧ g.pull x ∧ g.push y := by
  obtain ⟨x,y,i,j⟩ := g.pair stage
  exact ⟨x,y,endsOfMagnetism x y g.pull g.push i j g.apart,i,j⟩

-- §§309–312 Anm. Real shape beyond mere brittleness contains the principle.
-- The abstract activity's free existence remains an express condition.
theorem principleOfTheShape (n : Nature)
    (heat dissolution inner shape spatial beyondBrittle principle free : Prop)
    (undo : heat → dissolution) (total : dissolution → inner)
    (immediate : inner → shape) (together : shape → spatial)
    (determination : inner → n.determinedFromWithin)
    (hasPrinciple : shape → beyondBrittle → principle)
    (abstractForm : principle → free → g.active) (w : heat) :
    n.qualified ∧ n.proceeds .mechanics .physics ∧ spatial ∧
      (beyondBrittle → principle ∧ (free → ∃ x y, x ≠ y ∧ g.pull x ∧ g.push y)) := by
  obtain ⟨i,k,p⟩ := formInMatter heat dissolution inner shape spatial undo total
    immediate together w
  obtain ⟨m,r⟩ := qualifiedMatter n (determination i)
  refine ⟨m,r,p,fun realShape => ?_⟩
  have h := hasPrinciple k realShape
  exact ⟨h,fun f => differencesInForm g (abstractForm h f)⟩

-- GW 11, 351 n.; GW 9, 97–98; §312 Anm. No assignment of the north
-- pole to the attracting end for an unspecified third body.
theorem polesOnOneMagnet {Body : Type} (bearer : Pole → Body)
    (opposite together : Pole → Pole → Prop)
    (sides : ∀ x y, x ≠ y → g.pull x → g.push y → opposite x y)
    (same : ∀ x y, opposite x y → bearer x = bearer y)
    (middle : ∀ x y, opposite x y → together x y)
    (a : g.active) :
    ∃ x y, x ≠ y ∧ opposite x y ∧ bearer x = bearer y ∧ together x y := by
  obtain ⟨x,y,d,l,r⟩ := differencesInForm g a
  have rel := sides x y d l r
  exact ⟨x,y,d,rel,same x y rel,middle x y rel⟩


theorem differencesInCrystal (stage : g.active) (result : g.finished) :
    g.crystal ∧ g.surface ∧ g.interior ∧ ∃ x y, x ≠ y ∧ g.atRest x y := by
  obtain ⟨x,y,d,i,j⟩ := differencesInForm g stage
  obtain ⟨k,p,f,l⟩ := crystallized g.finished g.crystal g.neutral
    g.surface g.interior g.product g.poles g.form result
  exact ⟨k,f,l,x,y,d,g.cancelled x y d i j p⟩

-- §§316–319. Each property is also a relation to an element.
theorem bodyAsMedium (result : g.finished)
    (pure uniform toLight transparent medium : Prop)
    (homogeneous : g.crystal → g.neutral → g.interior → pure → uniform)
    (relation : g.crystal → toLight)
    (clarity : toLight → uniform → transparent ∧ medium)
    (clean : pure) :
    toLight ∧ transparent ∧ medium := by
  obtain ⟨k,p,_,i⟩ := crystallized g.finished g.crystal g.neutral
    g.surface g.interior g.product g.poles g.form result
  exact ⟨relation k,clarity (relation k) (homogeneous k p i clean)⟩

theorem twoDeterminationsOfVisibility (transparent medium deviantCore internal visibility double : Prop)
    (comparison : medium → deviantCore → internal)
    (place : internal → visibility)
    (further : transparent → visibility → double) :
    transparent ∧ medium ∧ deviantCore → internal ∧ double := by
  rintro ⟨t,m,n⟩
  have h := comparison m n
  exact ⟨h,further t (place h)⟩

theorem doubleInCrystal (result : g.finished)
    (pure uniform toLight transparent medium : Prop)
    (homogeneous : g.crystal → g.neutral → g.interior → pure → uniform)
    (relation : g.crystal → toLight)
    (clarity : toLight → uniform → transparent ∧ medium) (clean : pure)
    (deviantCore internal visibility double : Prop)
    (comparison : medium → deviantCore → internal)
    (place : internal → visibility)
    (further : transparent → visibility → double) (inner : deviantCore) :
    internal ∧ double := by
  obtain ⟨_,t,m⟩ := bodyAsMedium g result pure uniform toLight transparent
    medium homogeneous relation clarity clean
  exact twoDeterminationsOfVisibility transparent medium deviantCore internal
    visibility double comparison place further ⟨t,m,inner⟩

-- §§321–325. First take bodies in relation to the elements, then to one another.
structure ParticularBody where
  shaped : Prop
  particular : Prop
  properties : Prop
  smell : Prop
  taste : Prop
  air : Prop
  water : Prop
  differentiated : shaped → particular
  held : particular → properties
  volatilizes : properties → smell → air
  soluble : properties → taste → water
  contact : Prop
  different : Prop
  separate : Prop
  tension : Prop
  light : Prop
  transfer : properties → contact → different
  opposed : different → separate → tension
  manifested : tension → light
  sinks : Prop
  flash : Prop
  concussion : Prop
  discharge : light → sinks → flash ∧ concussion
  dependent : Prop
  whole : Prop
  chemical : Prop
  bodily : properties → dependent → whole
  development : whole → chemical

variable (bdy : ParticularBody)

theorem propertiesTowardsElements (s : bdy.shaped) :
    bdy.properties ∧ (bdy.smell → bdy.air) ∧ (bdy.taste → bdy.water) := by
  have p := bdy.held (bdy.differentiated s)
  exact ⟨p,bdy.volatilizes p,bdy.soluble p⟩

theorem tensionBetweenBodies (s : bdy.shaped) (c : bdy.contact) (i : bdy.separate) :
    bdy.tension ∧ bdy.light ∧ (bdy.sinks → bdy.flash ∧ bdy.concussion) := by
  have p := (propertiesTowardsElements bdy s).1
  have t := bdy.opposed (bdy.transfer p c) i
  exact ⟨t,bdy.manifested t,bdy.discharge (bdy.manifested t)⟩

theorem processOfTheWhole (s : bdy.shaped) (d : bdy.dependent) :
    bdy.whole ∧ bdy.chemical := by
  have w := bdy.bodily (propertiesTowardsElements bdy s).1 d
  exact ⟨w,bdy.development w⟩

theorem physicsOfForm (result : g.finished)
    (formed : g.crystal → g.surface → g.interior → bdy.shaped)
    (c : bdy.contact) (i : bdy.separate) (d : bdy.dependent) :
    bdy.tension ∧ bdy.light ∧ bdy.whole ∧ bdy.chemical := by
  obtain ⟨k,_,f,l⟩ := crystallized g.finished g.crystal g.neutral
    g.surface g.interior g.product g.poles g.form result
  have s := formed k f l
  obtain ⟨t,w,_⟩ := tensionBetweenBodies bdy s c i
  exact ⟨t,w,processOfTheWhole bdy s d⟩

-- §§325, 328–330. Electrical tension comes from §324. A metal, water,
-- and air enter in §330, as do the conditions for the medium to act.
theorem tensionInMetals (s : bdy.shaped) (c : bdy.contact) (i : bdy.separate)
    (metals water air active realized reaction : Prop)
    (medium : metals → water → air → active)
    (develop : bdy.tension → active → realized)
    (transition : realized → reaction)
    (m : metals) (w : water) (a : air) :
    bdy.tension ∧ realized ∧ reaction := by
  have t := (tensionBetweenBodies bdy s c i).1
  have r := develop t (medium m w a)
  exact ⟨t,r,transition r⟩

-- Enc. Logic §§200–202, recalled in Nature §328.
structure Chemical where
  opposed : Prop
  process : Prop
  product : Prop
  neutral : Prop
  loses : Prop
  principle : Prop
  separable : Prop
  tension : opposed → process
  outcome : process → product ∧ neutral
  suspended : product → neutral → loses
  lacks : product → neutral → ¬ principle
  possible : neutral → ¬ principle → separable

variable (z : Chemical)
theorem neutralProduct (h : z.opposed) :
    z.product ∧ z.neutral ∧ z.loses ∧ ¬ z.principle ∧ z.separable := by
  obtain ⟨p,n⟩ := z.outcome (z.tension h)
  have a := z.lacks p n
  exact ⟨p,n,z.suspended p n,a,z.possible n a⟩

theorem acidAndAlkali (acid alkali salt : Prop)
    (difference : acid → alkali → z.opposed)
    (concrete : acid → alkali → z.product → z.neutral → salt)
    (a : acid) (b : alkali) :
    salt ∧ ¬ z.principle ∧ z.separable := by
  obtain ⟨p,n,_,f,d⟩ := neutralProduct z (difference a b)
  exact ⟨concrete a b p n,f,d⟩

theorem unionWithSeparation {A : Type} (divides unites towardsUnion moment : A → Prop)
    (withUnion : ∀ x, divides x → unites x)
    (withSeparation : ∀ x, towardsUnion x → moment x)
    (r t : A) (d : divides r) (a : towardsUnion t) :
    unites r ∧ moment t :=
  ⟨withUnion r d,withSeparation t a⟩

theorem conditionAtAnotherStage {R C : Type} (prior result : R → C → Prop)
    (r : R) (c : C) (initial : prior r c)
    (reduced : ∃ t, result t c)
    (derived : ∀ i x, result i x → ¬ prior i x) :
    (∃ t, t ≠ r ∧ result t c) ∧ ¬ ∃ fixed : C → Prop, ∀ i, prior i c ↔ fixed c := by
  obtain ⟨t,h⟩ := reduced
  have p := chemicalRoles prior result r t c initial h derived
  exact ⟨⟨t,Ne.symm p.1,h⟩,p.2⟩

-- §329: one and the same neutral body in two particular processes.
structure Reaction (R C : Type) where
  prior : R → C → Prop
  result : R → C → Prop
  derived : ∀ i x, result i x → ¬ prior i x
  divides : R → Prop
  unites : R → Prop
  towardsUnion : R → Prop
  moment : R → Prop
  withUnion : ∀ x, divides x → unites x
  withSeparation : ∀ x, towardsUnion x → moment x

variable {Run Substance : Type} (y : Reaction Run Substance)

theorem formationAndExchange (r t : Run) (c : Substance)
    (acid alkali salt : Prop) (difference : acid → alkali → z.opposed)
    (concrete : acid → alkali → z.product → z.neutral → salt)
    (a : acid) (b : alkali)
    (formation : salt → y.result t c ∧ y.towardsUnion t)
    (second : y.prior r c)
    (affinity water : Prop) (w : water) (pair : affinity)
    (cleavage : y.prior r c → z.separable → water → affinity → y.divides r) :
    t ≠ r ∧ y.unites r ∧ y.moment t ∧ ¬ ∃ fixed : Substance → Prop,
      ∀ i, y.prior i c ↔ fixed c := by
  obtain ⟨s,_,k⟩ := acidAndAlkali z acid alkali salt difference concrete a b
  obtain ⟨made,toward⟩ := formation s
  obtain ⟨diff,dep⟩ := chemicalRoles y.prior y.result r t c second made y.derived
  obtain ⟨mix,sep⟩ := unionWithSeparation y.divides y.unites y.towardsUnion y.moment
    y.withUnion y.withSeparation r t (cleavage second k w pair) toward
  exact ⟨diff.symm,mix,sep,dep⟩

-- §329 and §335. The next process does not start up of itself.
theorem finiteChemism (chemical immediate external finished restarts : Prop)
    (bodies : chemical → immediate)
    (conditions : immediate → external)
    (diesOut : external → finished → ¬ restarts) :
    chemical → external ∧ (finished → ¬ restarts) :=
  fun h => ⟨conditions (bodies h),diesOut (conditions (bodies h))⟩

-- §§363–366
theorem assimilationOfFood (assimilation unity mechanical chemical external : Prop)
    (turn : assimilation → unity) (outside : mechanical ∨ chemical → external)
    (lack : external → ¬ unity) :
    assimilation → unity ∧ ¬ mechanical ∧ ¬ chemical :=
  fun a => ⟨turn a,fun m => lack (outside (.inl m)) (turn a),
    fun c => lack (outside (.inr c)) (turn a)⟩

theorem digestiveMediation (assimilation higher direct mediated digestion water fire : Prop)
    (moments : assimilation → direct ∧ (higher → mediated))
    (process : mediated → digestion) (forms : digestion → water ∧ fire)
    (a : assimilation) (s : higher) : direct ∧ digestion ∧ water ∧ fire := by
  obtain ⟨d,h⟩ := moments a
  have g := process (h s)
  exact ⟨d,g,forms g⟩

theorem animalReturns (engagement conflict overcome discharge reproduced : Prop)
    (itself : engagement → conflict) (negate : conflict → overcome)
    (two : overcome → discharge ∧ reproduced) :
    engagement → conflict ∧ discharge ∧ reproduced :=
  fun h => ⟨itself h,two (negate (itself h))⟩

theorem lifeFromReproduction (n : Nature)
    (engagement conflict overcome discharge reproduced kind : Prop)
    (itself : engagement → conflict) (negate : conflict → overcome)
    (two : overcome → discharge ∧ reproduced)
    (self : reproduced → n.returnToSelf) (genus : reproduced → kind)
    (form : n.determinedFromWithin) (work : engagement) :
    discharge ∧ n.proceeds .mechanics .physics ∧ n.proceeds .physics .organics ∧
    n.life ∧ kind := by
  have back := animalReturns engagement conflict overcome discharge reproduced itself negate two
  exact ⟨(back work).2.1,livingReturn n engagement reproduced kind
    (fun h => (back h).2.2) self genus form work⟩

-- §§329, 335, 362–363. The chemical characterization is applied to
-- assimilation itself. Mechanical acquisition can still precede it.
theorem unityOfAssimilation (assimilation unity mechanical chemical immediate
    external : Prop)
    (turn : assimilation → unity)
    (apart : mechanical → external)
    (bodies : chemical → immediate)
    (conditions : immediate → external)
    (lack : external → ¬ unity)
    (a : assimilation) :
    unity ∧ ¬ mechanical ∧ ¬ chemical :=
  assimilationOfFood assimilation unity mechanical chemical external turn
    (fun cases => cases.elim apart (fun h => conditions (bodies h)))
    lack a

-- §§364–365 with Enc. Logic §§208–209. "asMeans" and "second" mark
-- the positions to which the author refers the actions.
structure Feeding where
  assimilation : Prop
  higher : Prop
  direct : Prop
  mediated : Prop
  digestion : Prop
  water : Prop
  fire : Prop
  moments : assimilation → direct ∧ (higher → mediated)
  process : mediated → digestion
  forms : digestion → water ∧ fire
  asMeans : Prop
  second : Prop
  correspond : direct → asMeans
  engagement : Prop
  conflict : Prop
  overcome : Prop
  discharge : Prop
  reproduced : Prop
  outward : digestion → engagement
  activity : engagement → second
  itself : engagement → conflict
  negate : conflict → overcome
  two : overcome → discharge ∧ reproduced

variable (feed : Feeding)
theorem livingMeans (a : feed.assimilation) (h : feed.higher) :
    feed.asMeans ∧ feed.digestion ∧ feed.water ∧ feed.fire ∧ feed.engagement ∧ feed.second := by
  obtain ⟨d,m,w,f⟩ := digestiveMediation feed.assimilation feed.higher feed.direct
    feed.mediated feed.digestion feed.water feed.fire feed.moments feed.process feed.forms a h
  exact ⟨feed.correspond d,m,w,f,feed.outward m,feed.activity (feed.outward m)⟩

theorem outwardActivityAsObject (a : feed.assimilation) (h : feed.higher) :
    feed.asMeans ∧ feed.engagement ∧ feed.conflict ∧ feed.discharge ∧ feed.reproduced := by
  obtain ⟨u,_,_,_,e,_⟩ := livingMeans feed a h
  exact ⟨u,e,animalReturns feed.engagement feed.conflict feed.overcome feed.discharge
    feed.reproduced feed.itself feed.negate feed.two e⟩

-- §§336–337 specify return to the beginning in the developed process.
-- Here §365 supplies just that return for the animal's assimilation.
theorem unityInTheReturn (n : Nature) (a : feed.assimilation) (h : feed.higher)
    (self : feed.reproduced → n.returnToSelf)
    (unity mechanical chemical immediate external : Prop)
    (subjective : n.returnToSelf → unity)
    (apart : mechanical → external)
    (bodies : chemical → immediate)
    (conditions : immediate → external)
    (lack : external → ¬ unity) :
    n.life ∧ unity ∧ ¬ mechanical ∧ ¬ chemical := by
  have back : feed.assimilation → n.returnToSelf :=
    fun x => self (outwardActivityAsObject feed x h).2.2.2.2
  exact ⟨n.organicResult (back a),
    unityOfAssimilation feed.assimilation unity mechanical chemical immediate external
      (fun x => subjective (back x)) apart bodies conditions lack a⟩


theorem chyleAndBlood (a : feed.assimilation) (h : feed.higher)
    (chyle duct blood : Prop)
    (product : feed.digestion → chyle)
    (receives : chyle → duct) (passes : duct → blood) :
    chyle ∧ duct ∧ blood := by
  have d := feed.process ((feed.moments a).2 h)
  have l := product d
  exact ⟨l,receives l,passes (receives l)⟩

-- §365 Anm. The comparison concerns the product alone.
theorem lymphInBothProcesses {Matter : Type} (a : feed.assimilation) (h : feed.higher)
    (chyle lymph : Matter) (madeDigestively madeDirectly : Matter → Prop)
    (duct blood : Prop)
    (product : feed.digestion → madeDigestively chyle)
    (receives : madeDigestively chyle → duct) (passes : duct → blood)
    (same : chyle = lymph) (immediate : feed.direct → madeDirectly lymph) :
    madeDigestively chyle ∧ madeDirectly chyle ∧ blood := by
  obtain ⟨g,_,b⟩ := chyleAndBlood feed a h (madeDigestively chyle) duct blood
    product receives passes
  exact ⟨g,same.symm ▸ immediate (feed.moments a).1,b⟩

-- §354 b-c. The source of nourishment is the circulating blood.
theorem nourishmentOfMembers {O : Type} (member : O → Prop)
    (linked : O → OrganicSystem → Prop)
    (penetration : ∀ x, member x → ∀ m, linked x (realised m))
    (a : feed.assimilation) (h : feed.higher)
    (chyle duct blood : Prop)
    (product : feed.digestion → chyle)
    (receives : chyle → duct) (passes : duct → blood)
    (circulating : Prop) (flow : circulating)
    (draws : O → Prop)
    (nourishes : ∀ x, member x → linked x .blood → circulating → draws x) :
    blood ∧ ∀ x, member x → linked x .digestion ∧ draws x := by
  have linkedTo := systemsInEachPart member linked penetration
  have entry := (chyleAndBlood feed a h chyle duct blood product receives passes).2.2
  exact ⟨entry,fun x m => ⟨linkedTo x m .digestion,nourishes x m (linkedTo x m .blood) flow⟩⟩

-- Logic §§217–220 and Nature §§352, 363, 365–366. The second
-- process concerns external objectivity. Its result in §365 has
-- the form of the first. The same individual occurs in both.
theorem reproductionOfTheIndividual (n : Nature)
    (a : feed.assimilation) (h : feed.higher)
    (self : feed.reproduced → n.returnToSelf) (form : n.determinedFromWithin)
    (unity mechanical chemical immediate external : Prop)
    (subjective : n.returnToSelf → unity)
    (apart : mechanical → external)
    (bodies : chemical → immediate) (conditions : immediate → external)
    (lack : external → ¬ unity)
    (first kind : Prop)
    (back : feed.reproduced → first)
    (asGenus : first → feed.assimilation ∧ unity → kind) :
    ¬ mechanical ∧ ¬ chemical ∧ feed.discharge ∧
      n.proceeds .mechanics .physics ∧ n.proceeds .physics .organics ∧
      n.life ∧ kind := by
  obtain ⟨_,u,m,c⟩ := unityInTheReturn feed n a h self unity mechanical chemical immediate
    external subjective apart bodies conditions lack
  have genus : feed.reproduced → kind := fun r => asGenus (back r) ⟨a,u⟩
  have e := (livingMeans feed a h).2.2.2.2.1
  exact ⟨m,c,lifeFromReproduction n feed.engagement feed.conflict feed.overcome feed.discharge
    feed.reproduced kind feed.itself feed.negate feed.two self genus form e⟩

-- §§376, 381, 575–576. The middle of the first syllogism is
-- presupposed by spirit in the second.

theorem natureAndSpirit (f : Figures Y) (account : Y → Nature)
    (form : (account f.nature).determinedFromWithin)
    (process : (account f.nature).returnToSelf) :
    ∃ y, f.joins f.logic y f.spirit ∧
      (account y).proceeds .mechanics .physics ∧
      (account y).proceeds .physics .organics ∧ (account y).life ∧
      f.presupposes f.spirit y ∧ f.joins y f.spirit f.logic := by
  obtain ⟨a,b,l⟩ := stagesOfNature (account f.nature) form process
  obtain ⟨j,h,k⟩ := spiritualReflection f
  exact ⟨f.nature,j,a,b,l,h,k⟩

theorem assimilationInTheMiddle (f : Figures Y) (account : Y → Nature)
    (a : feed.assimilation) (h : feed.higher)
    (form : (account f.nature).determinedFromWithin)
    (self : feed.reproduced → (account f.nature).returnToSelf) :
    ∃ y, f.joins f.logic y f.spirit ∧
      (account y).proceeds .mechanics .physics ∧
      (account y).proceeds .physics .organics ∧ (account y).life ∧
      f.presupposes f.spirit y ∧ f.joins y f.spirit f.logic := by
  have r := (outwardActivityAsObject feed a h).2.2.2.2
  exact natureAndSpirit f account form (self r)

end Synthesis.Hegel
