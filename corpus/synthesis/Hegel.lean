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
    (vanishes : ∀ x y, passes x y → belongs x ∧ ¬ alone x) :
    SameContent being nothing ∧ (∀ x, belongs x) ∧ ¬ ∃ x, alone x := by
  obtain ⟨same,both⟩ := contentAndMovement a start n passes movement
  have each : ∀ x, belongs x ∧ ¬ alone x := by
    intro x
    obtain ⟨y,_,h,_⟩ := both x
    exact vanishes x y h
  exact ⟨same,fun x => (each x).1, fun ⟨x,h⟩ => (each x).2 h⟩

-- GW 11, 57–59. The continued subsistence of the distinction is not
-- the inequality between two names for the moments.
structure Resolution where
  passes : Pole → Pole → Prop
  movement : BothWays passes
  belongs : Pole → Prop
  apart : Pole → Prop
  vanishes : ∀ x y, passes x y → belongs x ∧ ¬ apart x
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

theorem vanishingOfVanishing (w : Resolution) :
    ¬ w.becomingStands ∧ w.atRest := by
  have h : ¬ w.becomingStands := fun rests => w.losingDifference (w.needsDifference rests)
  exact ⟨h,w.subsides h⟩

theorem retainedInResult (a : Analysis being) (start : Unmediated a)
    (n : EmptyContent nothing) (w : Resolution) :
    ∀ x, w.retained x ∧ ¬ w.apart x := by
  obtain ⟨_,present,noApart⟩ := momentsOfBecoming a start n w.passes w.movement
    w.belongs w.apart w.vanishes
  intro x
  have neg : ¬ w.apart x := fun h => noApart ⟨x,h⟩
  exact ⟨w.keeps x (vanishingOfVanishing w).2 (present x) neg,neg⟩

def Dasein (w : Resolution) := w.immediateForm ∧ w.retained .being ∧ w.retained .nothing

theorem determinateBeing (a : Analysis being) (start : Unmediated a)
    (n : EmptyContent nothing) (w : Resolution) : Dasein w := by
  have keep := retainedInResult a start n w
  have b := (keep .being).1
  have z := (keep .nothing).1
  exact ⟨w.simplicity (vanishingOfVanishing w).2 b z,b,z⟩

theorem determinacyOfResult (a : Analysis being) (start : Unmediated a)
    (n : EmptyContent nothing) (w : Resolution) (content : D → Prop)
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
  obtain ⟨a,b⟩ := hypothetical required present A B major middle minor
  have all := dispersedContent required present part has relevant covered fits (middle.mp a)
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
    obtain ⟨i,_,only⟩ := oneSpecies div x gx
    exact (mediatedPredicate div p i (every i) x gx
      (fun j ne h => ne (only j h))).2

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

theorem resultAndBeginning (a b r : X) (one : m.negates b a) (two : m.negates r b)
    (opening : Analysis (m.content a)) (start : Unmediated opening) :
    m.opens r ∧ m.gathers r a ∧ r ≠ a ∧
      ∃ d, m.content r d ∧ ¬ m.content a d ∧ m.reflects d ∧ m.grounds d a ∧ (∀ study : Analysis (m.content r), ¬ Unmediated study) := by
  obtain ⟨again,ha,_,different⟩ := opensAgain m a b r one two
  obtain ⟨d,next⟩ := m.enrichment a b r one two
  have h := (m.displayed a r d next).1
  have ref := m.inward a r d next
  have back := m.grounding a r d next ref
  refine ⟨again,ha,different,d,h,firstContent opening start d,ref,back,?_⟩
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
  have n : ¬ tr.contract x y t := fun h => no (partiesToContract tr x y t h).2.2
  exact ⟨n,fun a => n (tr.expression x y t a)⟩

theorem pendingPerformance (x y : Person) (t : Thing)
    (h : tr.agreed x y t) (pending : ¬ tr.performance x y t) :
    tr.gives x t ∧ tr.accepts y t ∧ tr.passed x y t ∧ tr.bound x y t ∧
      ¬ tr.performance x y t := by
  obtain ⟨_,g,a⟩ := partiesToContract tr x y t (tr.expression x y t h)
  obtain ⟨p,b⟩ := tr.effects x y t h
  exact ⟨g,a,p,b,pending⟩


-- §§79, 81. The two moments belong to the same parties.
theorem particularWills (x y : Person) (t : Thing)
    (particular : Person → Prop)
    (individuals : ∀ a b v, tr.contract a b v → particular a ∧ particular b)
    (agreement : tr.agreed x y t) (pending : ¬ tr.performance x y t) :
    particular x ∧ particular y ∧ tr.bound x y t ∧ ¬ tr.performance x y t := by
  obtain ⟨a,b⟩ := individuals x y t (tr.expression x y t agreement)
  obtain ⟨_,_,_,d,n⟩ := pendingPerformance tr x y t agreement pending
  exact ⟨a,b,d,n⟩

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

theorem secondCoercion (f : j.first offence) (r : j.againstRight offence)
    (c : j.cancels reply offence) :
    j.crime offence ∧ j.second reply ∧ j.required reply := by
  have h := j.secondForce reply offence f c
  exact ⟨j.breach offence f r,h,j.necessary reply h⟩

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
  have h := (livingGood eth same d objective).2.2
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
    hearing.evidence offence ∧ law ∧ application ∧ facts ∧
      (¬ hearing.applyLaw offence → ¬ hearing.decision offence) := by
  obtain ⟨l,a,b⟩ := publicProcedure known openCourt confidence law application facts
    text access judges k o
  obtain ⟨e,_,need⟩ := findingTheCase offence hearing fact kind
  exact ⟨e,l,a,b trust,need⟩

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
theorem interestsOfTheDeputy (s : Labour P) (u : Guild P) (p : P)
    (income : s.earns p) (member : u.member p)
    (deputy informed universal mandated political concrete contribution : P → Prop)
    (chosen : deputy p) (seat : ∀ q, u.member q → deputy q → political q)
    (knowledge : ∀ q, political q → informed q)
    (charge : ∀ q, deputy q → universal q ∧ ¬ mandated q)
    (insight : ∀ q, informed q → concrete q → contribution q) (sees : concrete p) :
    universal p ∧ ¬ mandated p ∧ contribution p := by
  obtain ⟨_,_,_,i,v,n⟩ := membersInTheEstates s u p income member deputy informed universal
    mandated political chosen seat knowledge charge
  exact ⟨v,n,insight _ i sees⟩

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

theorem knowledgeThroughPublicity (whole finalAct advice estates aware legislative : Prop)
    (assembly : whole → finalAct ∧ advice ∧ estates)
    (both : estates → aware ∧ legislative)
    (openMeeting wider judgement : Prop)
    (spread : estates → openMeeting → wider) (education : wider → judgement)
    (w : whole) (publicity : openMeeting) :
    aware ∧ legislative ∧ wider ∧ judgement := by
  obtain ⟨_,_,i,g⟩ := (legislativeMoments whole finalAct advice estates aware legislative assembly both).1 w
  have h := spread (assembly w).2.2 publicity
  exact ⟨i,g,h,education h⟩

theorem anticipationOfCriticism {A : Type} (official deputy exposed care : A → Prop)
    (observers : ∀ x, official x ∨ deputy x → exposed x)
    (pressure : ∀ x, exposed x → care x) :
    ∀ x, (official x → care x) ∧ (deputy x → care x) :=
  fun x => ⟨fun h => pressure x (observers x (.inl h)),fun h => pressure x (observers x (.inr h))⟩

theorem civilScrutiny (hierarchy responsible localRights fromAbove fromBelow : Prop)
    (order : hierarchy ∧ responsible → fromAbove) (voice : localRights → fromBelow)
    (sovereignty isolated arbitrary : Prop)
    (restrain : sovereignty ∧ localRights → ¬ isolated ∧ ¬ arbitrary)
    (s : Labour P) (u : Guild P) (y : P) (income : s.earns y) (member : u.member y)
    (official deputy exposed care informed universal mandated political concrete contribution : P → Prop)
    (seat : ∀ q, u.member q → deputy q → political q)
    (knowledge : ∀ q, political q → informed q)
    (charge : ∀ q, deputy q → universal q ∧ ¬ mandated q)
    (insight : ∀ q, informed q → concrete q → contribution q) (sees : concrete y)
    (observers : ∀ x, official x ∨ deputy x → exposed x)
    (pressure : ∀ x, exposed x → care x) (x : P)
    (serves : official x) (sits : deputy y)
    (h : hierarchy ∧ responsible ∧ localRights ∧ sovereignty) :
    fromAbove ∧ fromBelow ∧ ¬ isolated ∧ ¬ arbitrary ∧ contribution y ∧ care x ∧ care y := by
  obtain ⟨a,b,c,d⟩ := theMiddleEstate hierarchy responsible localRights fromAbove fromBelow
    order voice sovereignty isolated arbitrary restrain h
  have f := anticipationOfCriticism official deputy exposed care observers pressure
  have info := (interestsOfTheDeputy s u y income member deputy informed universal mandated
    political concrete contribution sits seat knowledge charge insight sees).2.2
  exact ⟨a,b,c,d,info,(f x).1 serves,(f y).2 sits⟩

theorem judgementOfOpinion (basis expressed essential accidental respect disregard : Prop)
    (content : basis → essential) (appearance : expressed → accidental)
    (honour : essential → respect) (discount : accidental → disregard) :
    basis ∧ expressed → respect ∧ disregard :=
  fun h => ⟨honour (content h.1),discount (appearance h.2)⟩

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
    (opening : Analysis (m.content a)) (start : Unmediated opening)
    (standpoint : X → T) (returnToStart : standpoint r = standpoint a) :
    standpoint r = standpoint a ∧ r ≠ a ∧ m.opens r ∧
      ∃ d, m.grounds d a ∧ m.content r d ∧ ¬ m.content a d := by
  obtain ⟨op,_,diff,d,here,there,_,ground,_⟩ :=
    resultAndBeginning m a b r one two opening start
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
  obtain ⟨three,_,_⟩ := knowingReason f
  intro y h
  rcases h with rfl|rfl|rfl
  · exact ⟨_,_,one⟩
  · exact ⟨_,_,two⟩
  · exact ⟨_,_,three⟩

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
    (genus : reproduced → kind) (form : n.determinedFromWithin) (work : external)
    (inadequate lack drive : Prop)
    (felt : kind → inadequate → need) (tension : need → lack)
    (impulse : lack → drive) (one : inadequate)
    : n.life ∧ need ∧ drive := by
  obtain ⟨_,_,l,g⟩ := livingReturn n external reproduced kind assimilation self genus form work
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
    (genus : reproduced → kind) (form : n.determinedFromWithin) (work : external)
    (inadequate lack drive : Prop)
    (felt : kind → inadequate → need) (tension : need → lack)
    (impulse : lack → drive) (one : inadequate)
    {A : Type} (offspring : A → A → Prop) (individual transient : A → Prop)
    (product : ∀ x y, offspring x y → individual y)
    (development : ∀ y, individual y → transient y)
    (line : Nat → A) (m : Nat)
    (completed : Prop) (issue : drive ∧ completed → offspring (line 0) (line 1))
    (further : ∀ k, 0 < k → k < m+1 → offspring (line k) (line (k+1))) :
    n.life ∧ need ∧ (completed → ∀ k, k < m+1 →
      transient (line (k+1)) ∧ individual (line (k+1))) := by
  obtain ⟨l,b,d⟩ := genusInAnother n external reproduced kind need assimilation self
    genus form work inadequate lack drive felt tension impulse one
  refine ⟨l,b,fun h => recurringFinitude offspring individual transient product development
    line (m+1) ?_⟩
  intro k t
  cases k with
  | zero => exact issue ⟨d,h⟩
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
    beginning ∧ overcome y ∧ succumb y ∧ transient y ∧
    ¬ (∀ t, overcome t → ¬ transient t) := by
  obtain ⟨one,ends⟩ := productOfGenus offspring individual transient product development x y born
  obtain ⟨a,b,c⟩ := recoveryBegun affected persists hampers (ill y) fever beginning
    (overcome y) (succumb y) blocks condition w response (finite y one) sign
  exact ⟨a,b,c,ends,fun cancel => cancel y b ends⟩

-- §§313–315
theorem endsOfMagnetism {Pole : Type} (x y : Pole) (pull push : Pole → Prop)
    (near : pull x) (far : push y) (apart : ∀ p, pull p → ¬ push p) : x ≠ y :=
  fun same => apart x near (same.symm ▸ far)

theorem crystallized (heat dissolution immanent shape spatial : Prop)
    (undo : heat → dissolution) (total : dissolution → immanent)
    (immediate : immanent → shape) (together : shape → spatial)
    (product crystal neutral surface interior : Prop)
    (asProduct : spatial → product → crystal)
    (poles : crystal → neutral) (form : crystal → surface ∧ interior)
    (warm : heat) (finished : product) :
    crystal ∧ neutral ∧ surface ∧ interior := by
  have place := (formInMatter heat dissolution immanent shape spatial undo total
    immediate together warm).2.2
  have h := asProduct place finished
  exact ⟨h,poles h,form h⟩

theorem unionWithSeparation {A : Type} (divides unites towardsUnion moment : A → Prop)
    (withUnion : ∀ x, divides x → unites x)
    (withSeparation : ∀ x, towardsUnion x → moment x) :
    ¬ (∃ x, divides x ∧ ¬ unites x) ∧ ¬ (∃ x, towardsUnion x ∧ ¬ moment x) :=
  ⟨fun ⟨x,d,n⟩ => n (withUnion x d),fun ⟨x,u,n⟩ => n (withSeparation x u)⟩

theorem conditionAtAnotherStage {R C : Type} (prior result : R → C → Prop)
    (r : R) (c : C) (initial : prior r c)
    (reduced : ∃ t, result t c)
    (derived : ∀ i x, result i x → ¬ prior i x) :
    (∃ t, t ≠ r ∧ result t c) ∧ ¬ ∃ fixed : C → Prop, ∀ i, prior i c ↔ fixed c := by
  obtain ⟨t,h⟩ := reduced
  have p := chemicalRoles prior result r t c initial h derived
  exact ⟨⟨t,Ne.symm p.1,h⟩,p.2⟩

-- §§363–366
theorem assimilationOfFood (assimilation unity mechanical chemical external : Prop)
    (turn : assimilation → unity) (outside : mechanical ∨ chemical → external)
    (lack : external → ¬ unity) :
    assimilation → unity ∧ ¬ mechanical ∧ ¬ chemical :=
  fun a => ⟨turn a,fun m => lack (outside (.inl m)) (turn a),
    fun c => lack (outside (.inr c)) (turn a)⟩

theorem digestiveMediation (assimilation direct mediated digestion water fire : Prop)
    (moments : assimilation → direct ∧ mediated)
    (process : mediated → digestion) (forms : digestion → water ∧ fire)
    (a : assimilation) : direct ∧ digestion ∧ water ∧ fire := by
  obtain ⟨d,h⟩ := moments a
  have g := process h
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

end Synthesis.Hegel
