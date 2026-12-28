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

end Synthesis.Spinoza
