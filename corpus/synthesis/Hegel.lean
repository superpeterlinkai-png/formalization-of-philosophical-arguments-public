import PhilosophyLean.HegelLogicSystem

namespace Synthesis.Hegel
open PhilosophyLean.HegelLogic
open PhilosophyLean.HegelLogic.Mediation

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
    B ∧ ∀ d, part d → ∃ i, required i ∧ present i ∧ has i d ∧ relevant i d := by
  obtain ⟨a,b⟩ := hypothetical required present A B major middle minor
  have all := dispersedContent required present part has relevant covered fits (middle.mp a)
  exact ⟨b,fun d => (all d).mp⟩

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

end Synthesis.Hegel
