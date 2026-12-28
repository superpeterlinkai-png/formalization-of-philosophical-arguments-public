import chapters.Spinoza

namespace Synthesis.Spinoza
open Roundtrip.Spinoza
set_option autoImplicit false

variable {X A E I H : Type} {m : P1Lang X A E}

-- Ip5 is a starting proposition here. Do not infer it from the definition of attribute.
def SameAttribute (m : P1Lang X A E) : Prop :=
  ∀ x y a, m.Sub x → m.Sub y → m.actual x → m.actual y →
    m.attr x a → m.attr y a → x = y

theorem necessarySubstance (base : P1Base m) (x : X) (sub : m.Sub x) :
    m.entailsBeing x ∧ m.Necessary x ∧ m.actual x := by
  have being := p1Being base sub
  have necessary : m.Necessary x := fun notThere => base.a7 x notThere being
  exact ⟨being, necessary, base.realize x necessary⟩

theorem onlySubstance (base : P1Base m) (five : SameAttribute m) :
    m.actual m.god ∧ ∀ x, m.Sub x → x = m.god := by
  have g := (necessarySubstance base m.god base.d6).2.2
  refine ⟨g, ?_⟩
  intro x sub
  obtain ⟨a, ofX⟩ := base.hasAttr x sub
  exact five x m.god a sub base.d6 (necessarySubstance base x sub).2.2 g
    ofX (base.covers x a sub ofX)

theorem inAndThrough (base : P1Base m) (five : SameAttribute m) :
    ∀ x, m.actual x ∨ m.conceivable x → m.inOf x m.god ∧ m.through x m.god := by
  have only := (onlySubstance base five).2
  intro x given
  rcases base.division x given with sub | ⟨y,sy,_,inside,via⟩
  · exact (only x sub) ▸ (show m.inOf x x ∧ m.through x x from ⟨sub.1,sub.2.1⟩)
  · exact (only y sy) ▸ (show m.inOf x y ∧ m.through x y from ⟨inside,via⟩)

abbrev Production (m : P1Lang X A E) := P1Flow m

-- Ip16. 'property' indexes what a definition yields under a given attribute.
theorem infiniteWays (f : P1Flow m)
    (many : ∀ as' : List A, ∃ a, m.attr m.god a ∧ a ∉ as')
    (rich : ∀ a, m.attr m.god a → ∀ xs : List X, ∃ x, f.property a x ∧ x ∉ xs) :
    ∀ (as' : List A) (xs : List X), ∃ a x, m.attr m.god a ∧ a ∉ as' ∧
      f.property a x ∧ x ∉ xs ∧ f.follows x := by
  intro attrs xs
  obtain ⟨a,attr,fresh⟩ := many attrs
  obtain ⟨x,prop,new⟩ := rich a attr xs
  exact ⟨a,x,attr,fresh,prop,new,f.deduction a x attr prop⟩

theorem infiniteIntellect (f : P1Flow m) :
    ∀ x, f.field x → f.follows x ∧ m.causes m.god x :=
  fun _ hx => p1Consequence f hx

theorem immanentCause (base : P1Base m) (five : SameAttribute m) (prod : Production m) :
    (∀ x, m.actual x → m.inOf x m.god ∧ m.causes m.god x) ∧
    ¬∃ x, m.Sub x ∧ x ≠ m.god := by
  constructor
  · intro x h
    have inside := (inAndThrough base five x (.inl h)).1
    exact ⟨inside, (infiniteIntellect prod x (prod.included x h)).2⟩
  · exact fun ⟨x,s,d⟩ => d ((onlySubstance base five).2 x s)

-- TTP VI. L ranges over universal laws. A happening is considered as a
-- determination of nature, not as the narrator's interpretation of it.
structure Order (m : P1Lang X A E) (L : Type) where
  decree : L → Prop
  opposes : X → L → Prop
  againstNature : X → Prop
  laws : ∀ l, decree l
  contrary : ∀ x l, decree l → opposes x l → againstNature x
  consistent : ∀ x, m.causes m.god x → ¬againstNature x

theorem universalLaws {L : Type} (base : P1Base m) (five : SameAttribute m)
    (prod : Production m) (o : Order m L) :
    ∀ x, m.actual x → ∀ l, ¬o.opposes x l := by
  intro x hx l breach
  have cause := ((immanentCause base five prod).1 x hx).2
  exact o.consistent x cause (o.contrary x l (o.laws l) breach)

theorem miracleReport {L R : Type} (base : P1Base m) (five : SameAttribute m)
    (prod : Production m) (o : Order m L)
    (miracle familiarAccount : R → X → Prop)
    (sense : ∀ r x, miracle r x → ¬familiarAccount r x) :
    ∀ r x, m.actual x → miracle r x →
      ¬familiarAccount r x ∧ ∀ l, ¬o.opposes x l :=
  fun r x hx story => ⟨sense r x story, universalLaws base five prod o x hx⟩

-- The domain of "ofThing" is restricted to ideas of actual singulars.
structure Ideas (m : P1Lang X A E) (I H : Type) where
  ofThing : I → X → Prop
  presents : I → X → Prop
  modeOf : X → A → Prop
  byAttribute : X → A → Prop
  includes : I → A → Prop
  essence : I → X → Prop
  inMind : H → I → Prop
  adequate : H → X → Prop
  content : ∀ i x, ofThing i x → m.actual x ∧ presents i x ∧ ∃ a, modeOf x a
  localCause : ∀ x a, modeOf x a → m.through x m.god → m.attr m.god a ∧ byAttribute x a
  causeIdea : ∀ i x a, presents i x → byAttribute x a → includes i a
  expression : ∀ i a, includes i a → m.attr m.god a → essence i m.god

def InEvery (m : P1Lang X A E) (b : Ideas m I H) (y : X) :=
  ∀ i x, b.ofThing i x → b.essence i y

theorem ideaOfSingular (base : P1Base m) (five : SameAttribute m)
    (b : Ideas m I H) : InEvery m b m.god := by
  intro i x ix
  obtain ⟨real, presents, a, mode⟩ := b.content i x ix
  have via := (inAndThrough base five x (.inl real)).2
  obtain ⟨attr, cause⟩ := b.localCause x a mode via
  exact b.expression i a (b.causeIdea i x a presents cause) attr

-- IIp13. Keep the effect of a proposed additional object distinct from
-- the affections of the body already felt.
structure Embodiment (b : Ideas m I H) (D : Type) where
  body : X
  mind : I
  affection : D → Prop
  perceived : D → Prop
  effect : X → D → Prop
  felt : ∃ d, affection d ∧ perceived d
  absent : ¬b.ofThing mind body → ∀ d, affection d → ¬perceived d
  produces : ∀ x, m.actual x → ∃ d, effect x d
  aware : ∀ x d, b.ofThing mind x → effect x d → perceived d
  other : ∀ x d, b.ofThing mind x → x ≠ body → effect x d → ¬perceived d
  individual : I → X
  extended : X → Prop
  mode : extended body
  expression : ∀ i x, b.ofThing i x → extended x → individual i = x

variable {D : Type} {b : Ideas m I H}

theorem objectOfMind (u : Embodiment b D) :
    b.ofThing u.mind u.body ∧ m.actual u.body ∧
    ∀ x, b.ofThing u.mind x → x = u.body := by
  obtain ⟨d,change,known⟩ := u.felt
  have body : b.ofThing u.mind u.body := Classical.byContradiction
    fun missing => u.absent missing d change known
  refine ⟨body,(b.content _ _ body).1,?_⟩
  intro x obj
  obtain ⟨e,result⟩ := u.produces x (b.content _ _ obj).1
  exact Classical.byContradiction fun ne => u.other x e obj ne result (u.aware x e obj result)

theorem oneIndividual (base : P1Base m) (five : SameAttribute m) (u : Embodiment b D) :
    u.individual u.mind = u.body ∧ b.essence u.mind m.god ∧
    ∀ x, b.ofThing u.mind x → u.individual u.mind = x := by
  obtain ⟨obj,_,only⟩ := objectOfMind u
  have eq := u.expression _ _ obj u.mode
  exact ⟨eq,ideaOfSingular base five b _ _ obj,fun x other => eq.trans (only x other).symm⟩

structure Common (b : Ideas m I H) : Prop where
  perceives : ∀ h, ∃ i x, b.inMind h i ∧ b.ofThing i x
  parts : ∀ y, InEvery m b y → ∀ h i x, b.inMind h i → b.ofThing i x →
    b.essence i y → b.adequate h y

theorem knowledgeInEach (base : P1Base m) (five : SameAttribute m)
    (b : Ideas m I H) (common : Common b) : ∀ h, b.adequate h m.god := by
  intro h
  obtain ⟨i,x,own,ix⟩ := common.perceives h
  have allIdeas := ideaOfSingular base five b
  exact common.parts m.god allIdeas h i x own ix (allIdeas i x ix)

-- IIIp4–6, fixing one singular thing. 'together' is inherence in one subject.
structure Preservation (D : Type) where
  affirmed : Prop
  inside : D → Prop
  destroys : D → Prop
  together : D → Prop
  power : Prop
  opposes : D → Prop
  definition : affirmed
  excludes : ∀ d, inside d → destroys d → ¬ affirmed
  contained : ∀ d, together d → inside d
  expression : power
  opposition : ∀ d, power → destroys d → ¬ together d → opposes d

theorem incompatible {D : Type} (p : Preservation D) :
    ∀ d, p.destroys d → ¬ p.inside d ∧ ¬ p.together d := by
  intro d h
  have ext := p3External p.inside p.destroys p.affirmed p.definition p.excludes d h
  exact ⟨ext,fun common => ext (p.contained d common)⟩

def Strives {D : Type} (p : Preservation D) :=
  p.power ∧ ∀ d, p.destroys d → p.opposes d

theorem perseverance {D : Type} (p : Preservation D) : Strives p :=
  ⟨p.expression,fun d h => p.opposition d p.expression h (incompatible p d h).2⟩

-- IVp22 applies IIIp7 to the very essence expressed by virtue (IVd8).
theorem noEarlierVirtue {D Y : Type} (p : Preservation D)
    (effort essence : Y) (virtue : Y → Prop) (before : Y → Y → Prop)
    (actual : Strives p → effort = essence)
    (d8 : ∀ v, virtue v → v = essence)
    (irreflexive : ¬ before essence essence) :
    effort = essence ∧ ¬ ∃ v, virtue v ∧ before v effort := by
  have same := actual (perseverance p)
  refine ⟨same,?_⟩
  rintro ⟨v,h,prior⟩
  rw [same,d8 v h] at prior
  exact irreflexive prior

-- One activity of one mind, considered in just the respect specified.
structure RationalAction where
  a : P4Motive
  reason : Prop
  ownGood : Prop
  seek : Prop
  rational : reason ↔ a.adequate
  basis : a.virtue → ownGood
  aim : reason → seek

theorem byReason (r : RationalAction) : r.a.virtue ↔ r.reason ∧ r.ownGood :=
  p4reason r.a r.reason r.ownGood r.rational r.basis

theorem seeksUnderstanding (r : RationalAction) :
    r.a.virtue → r.reason ∧ r.seek := by
  intro v
  have h := ((byReason r).mp v).1
  exact ⟨h,r.aim h⟩

def Highest (m : P1Lang X A E) (le : X → X → Prop) (y : X) :=
  m.conceivable y ∧ ∀ x, m.conceivable x → le x y

structure Value (m : P1Lang X A E) where
  le : X → X → Prop
  knowable : m.conceivable m.god
  rank : ∀ x, m.conceivable x → m.through x m.god → le x m.god

theorem highestKnowledge (base : P1Base m) (five : SameAttribute m)
    (v : Value m) : Highest m v.le m.god := by
  refine ⟨v.knowable, ?_⟩
  intro x cx
  exact v.rank x cx (inAndThrough base five x (.inr cx)).2

theorem commonGood (base : P1Base m) (five : SameAttribute m)
    (b : Ideas m I H) (common : Common b) (v : Value m) :
    ∃ y, Highest m v.le y ∧ ∀ h, b.adequate h y :=
  ⟨m.god, highestKnowledge base five v, knowledgeInEach base five b common⟩

-- IVp37. What benefits an agent, and willing for others, have a separate argument.
theorem understandingForOthers (r : RationalAction)
    (benefit wantReason wantInsight : H → Prop)
    (useful : ∀ h, benefit h)
    (pursuit : ∀ h, r.reason → benefit h → wantReason h)
    (goal : ∀ h, wantReason h → wantInsight h) :
    r.a.virtue → r.seek ∧ ∀ h, wantInsight h := by
  intro virt
  obtain ⟨rational,aim⟩ := seeksUnderstanding r virt
  exact ⟨aim,fun h => goal h (pursuit h rational (useful h))⟩

-- Vp14. The mind can form some clear and distinct concept of each
-- affection. It is the affection itself to which Ip15 is applied.
theorem referImages (base : P1Base m) (five : SameAttribute m)
    (image : X → Prop) (canForm : X → I → Prop) (canRefer : X → X → Prop)
    (partialClear : ∀ x, image x → ∃ i, canForm x i)
    (conceivable : ∀ x i, canForm x i → m.conceivable x)
    (refer : ∀ x i z, canForm x i → m.through x z → canRefer x z) :
    ∀ x, image x → canRefer x m.god := by
  intro x ix
  obtain ⟨i,form⟩ := partialClear x ix
  have through := (inAndThrough base five x (.inr (conceivable x i form))).2
  exact refer x i m.god form through

-- Vp22–23. An idea of the body's essence is distinguished from the
-- idea of its existence as durational. Neither is a temporal index.
structure Eternity (f : P1Flow m) (u : Embodiment b D) where
  nature : X → X
  conceived : X → X → Prop
  expresses : I → X → Prop
  belongs : I → I → Prop
  eternal : I → Prop
  temporal : I → Prop
  scope : ∀ x, m.actual x → f.field (nature x)
  dependence : ∀ x, m.causes m.god x → conceived x m.god
  idea : ∀ x, f.follows x → ∃ i, expresses i x
  part : ∀ i x, b.ofThing u.mind x → expresses i (nature x) → belongs i u.mind
  necessary : ∀ i x, expresses i x → conceived x m.god → f.follows x → eternal i
  noTime : ∀ i, eternal i → ¬temporal i

variable {f : P1Flow m} {u : Embodiment b D}

theorem essenceOfBody (e : Eternity f u) :
    ∃ i, e.expresses i (e.nature u.body) ∧
      e.conceived (e.nature u.body) m.god ∧ f.follows (e.nature u.body) := by
  obtain ⟨necessary,cause⟩ := infiniteIntellect f _ (e.scope _ (objectOfMind u).2.1)
  obtain ⟨i,rep⟩ := e.idea _ necessary
  exact ⟨i,rep,e.dependence _ cause,necessary⟩

theorem eternalInMind (e : Eternity f u) :
    ∃ i, e.expresses i (e.nature u.body) ∧ e.belongs i u.mind ∧
      e.eternal i ∧ ¬e.temporal i := by
  obtain ⟨i,rep,via,necessary⟩ := essenceOfBody e
  have et := e.necessary _ _ rep via necessary
  exact ⟨i,rep,e.part _ _ (objectOfMind u).1 rep,et,e.noTime i et⟩

theorem knowledgeOfBody (base : P1Base m) (five : SameAttribute m)
    (e : Eternity f u) (knows : I → X → Prop)
    (reflects : ∀ i, e.belongs i u.mind → e.expresses i (e.nature u.body) →
      e.eternal i → b.essence u.mind m.god → knows i m.god) :
    ∃ i, e.belongs i u.mind ∧ e.eternal i ∧
      e.expresses i (e.nature (u.individual u.mind)) ∧ knows i m.god := by
  obtain ⟨same,involves,_⟩ := oneIndividual base five u
  obtain ⟨i,rep,part,et,_⟩ := eternalInMind e
  exact ⟨i,part,et,same.symm ▸ rep,reflects _ part rep et involves⟩

-- Vp25–32. "third" is an exercise of intuition, not the mere availability of its starting point.
structure Intuition (v : Value m) where
  third : Prop
  reaches : X → Prop
  joy : Prop
  aware : Prop
  ideaOfCause : Prop
  love : Prop
  object : third → reaches m.god
  delight : ∀ y, reaches y → Highest m v.le y → joy
  reflection : third → aware
  cause : third → aware → ideaOfCause
  definition : love ↔ joy ∧ ideaOfCause

theorem satisfaction (base : P1Base m) (five : SameAttribute m)
    (v : Value m) (t : Intuition v) : t.third → t.joy ∧ t.aware :=
  fun third => ⟨t.delight m.god (t.object third) (highestKnowledge base five v),
    t.reflection third⟩

theorem loveFromKnowledge (base : P1Base m) (five : SameAttribute m)
    (v : Value m) (t : Intuition v) : t.third → t.love := by
  intro third
  obtain ⟨joy, self⟩ := satisfaction base five v t third
  exact t.definition.mpr ⟨joy,t.cause third self⟩

-- Vp33 invokes Ia3 twice. The relation is restricted to consequences
-- of a determinate cause considered under the same aspect.
theorem eternalLove {Y : Type} (base : P1Base m) (five : SameAttribute m)
    (v : Value m) (t : Intuition v) (e : Eternity f u) (knows : I → X → Prop)
    (reflects : ∀ i, e.belongs i u.mind → e.expresses i (e.nature u.body) →
      e.eternal i → b.essence u.mind m.god → knows i m.god)
    (aspect : I → Y) (cognition affection : Y) (eternal : Y → Prop)
    (follows : Y → Y → Prop)
    (mind : ∀ i, e.eternal i → eternal (aspect i))
    (formal : ∀ i, e.belongs i u.mind → e.expresses i (e.nature (u.individual u.mind)) →
      knows i m.god → e.eternal i → t.third → follows (aspect i) cognition)
    (arises : t.third → t.love → follows cognition affection)
    (effect : ∀ x y, follows x y → eternal x → eternal y) :
    t.third → t.love ∧ eternal affection := by
  intro third
  obtain ⟨i,part,et,rep,know⟩ := knowledgeOfBody base five e knows reflects
  have source := effect _ _ (formal i part rep know et third) (mind i et)
  have love := loveFromKnowledge base five v t third
  exact ⟨love,effect _ _ (arises third love) source⟩

-- Vp32c goes from an exercise of intuitive cognition to love. Vp42
-- invokes the origin of this love in such cognition. This does not
-- infer a present exercise of cognition from the enjoyment of love.
theorem blessedActivity (base : P1Base m) (five : SameAttribute m)
    (v : Value m) (t : Intuition v) (a : P4Motive) (blessed fromThird : Prop)
    (identity : blessed ↔ t.love) (origin : t.love → fromThird)
    (fromAdequacy : fromThird → a.adequate) :
    (t.third → blessed) ∧ (blessed → a.acting ∧ a.virtue) := by
  refine ⟨fun third => identity.mpr (loveFromKnowledge base five v t third), ?_⟩
  intro enjoy
  have source := origin (identity.mp enjoy)
  have active := a.doing (fromAdequacy source)
  exact ⟨active,a.d8.mpr active⟩

-- This is the comparative conclusion. The indices are states of the same mind.
theorem strengthOfRestraint {S : Type}
    (enjoy understand command suffer : S → S → Prop)
    (insight : ∀ x y, enjoy x y → understand x y)
    (power : ∀ x y, understand x y → command x y)
    (less : ∀ x y, understand x y → suffer x y) :
    ∀ x y, enjoy x y → understand x y ∧ command x y ∧ suffer x y :=
  p5comparisons enjoy understand command suffer insight power less

-- Vp42, atque adeo. Applying the comparisons to the appetites is explicit.
theorem powerOverAppetites {S : Type}
    (enjoy understand command sufferLess : S → S → Prop) (canRestrain : S → Prop)
    (insight : ∀ x y, enjoy x y → understand x y)
    (power : ∀ x y, understand x y → command x y)
    (less : ∀ x y, understand x y → sufferLess x y)
    (application : ∀ x y, command x y → sufferLess x y → canRestrain x) :
    ∀ x y, enjoy x y → understand x y ∧ canRestrain x := by
  intro x y h
  obtain ⟨u,p,l⟩ := strengthOfRestraint enjoy understand command sufferLess insight power less x y h
  exact ⟨u,application x y p l⟩

-- TTP XVI and TP II.2–5. The act is indexed by the natural individual
-- whose determinate power is in view. No success of preservation is inferred.
theorem naturalEffort {D : Type} (p : Preservation D) {B : Type}
    (can right : B → Prop) (extent : ∀ b, right b ↔ can b)
    (e : B) (expression : Strives p → can e) :
    Strives p ∧ right e := by
  have effort := perseverance p
  exact ⟨effort,(extent e).mpr (expression effort)⟩

theorem appetiteAndRight {D : Type} (p : Preservation D) {B : Type}
    (can right : B → Prop) (extent : ∀ b, right b ↔ can b)
    (e : B) (expression : Strives p → can e)
    (driven : B → Prop) (effect : ∀ b, Strives p → driven b → can b) :
    right e ∧ ∀ b, driven b → right b := by
  obtain ⟨effort,own⟩ := naturalEffort p can right extent e expression
  exact ⟨own,fun b d => (extent b).mpr (effect b effort d)⟩

-- TP II.13,16–17 and III.2. The comparison only transports an order.
-- The increase in the power of the allies is TP's own claim.
theorem allies {B L : Type} (power right : B → L) (lt : L → L → Prop)
    (measure : ∀ x, right x = power x)
    (x y joint : B) (allied : Prop)
    (increase : allied → lt (power x) (power joint) ∧ lt (power y) (power joint))
    (formed : allied) :
    lt (right x) (right joint) ∧ lt (right y) (right joint) := by
  rw [measure x,measure y,measure joint]
  exact increase formed

theorem civilExtent {B L : Type} (power right : B → L) (lt : L → L → Prop)
    (measure : ∀ x, right x = power x)
    (x y joint : B) (allied : Prop)
    (increase : allied → lt (power x) (power joint) ∧ lt (power y) (power joint))
    (formed : allied) (oneMind : Prop) (civil : L)
    (definition : oneMind → civil = right joint) (united : oneMind) :
    civil = power joint ∧ lt (right x) civil ∧ lt (right y) civil := by
  rw [definition united]
  exact ⟨measure joint,allies power right lt measure x y joint allied increase formed⟩

-- TP III.8. The important quantifier is "no one", not one objector.
theorem outsideCommand {Person Act : Type}
    (subject : Act → Prop) (moved : Person → Act → Prop)
    (means : ∀ a, subject a → ∃ x, moved x a) :
    ∀ a, (∀ x, ¬ moved x a) → ¬subject a := by
  intro a none claimed
  obtain ⟨x,h⟩ := means a claimed
  exact none x h

theorem judgmentKept {Person Act : Type}
    (subject : Act → Prop) (moved : Person → Act → Prop)
    (means : ∀ a, subject a → ∃ x, moved x a)
    (cede : Act) (cannot : ∀ x, ¬moved x cede) (transfer : Person → Prop)
    (inherent : ∀ x, ¬transfer x) :
    ¬subject cede ∧ ¬∃ x, transfer x :=
  ⟨outsideCommand subject moved means cede cannot,fun ⟨x,h⟩ => inherent x h⟩

-- TTP XX. Keep the conditions on both the manner of speaking and conduct.
structure Repeal where
  reasoned : Prop
  proposes : Prop
  submits : Prop
  obeys : Prop
  maySpeak : Prop
  serves : Prop
  liberty : reasoned → submits → obeys → maySpeak
  service : reasoned → proposes → submits → obeys → serves

theorem reasonedSpeech (r : Repeal) (a : r.reasoned) (s : r.submits) (o : r.obeys) :
    r.maySpeak ∧ r.obeys :=
  ⟨r.liberty a s o,o⟩

theorem repealProposal (r : Repeal) (a : r.reasoned) (p : r.proposes)
    (s : r.submits) (o : r.obeys) : r.maySpeak ∧ r.serves := by
  obtain ⟨say,obedience⟩ := reasonedSpeech r a s o
  exact ⟨say,r.service a p s obedience⟩

end Synthesis.Spinoza
