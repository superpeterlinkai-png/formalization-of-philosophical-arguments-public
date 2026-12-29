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

-- Ip21: in both arguments the alleged limit would leave the attribute
-- given without what was to follow necessarily from it.
theorem excludedLimit {Case : Type} (given contains : Case → Prop)
    (always : ∀ t, given t) (follows : ∀ t, given t → contains t)
    (bounded : Prop) (beyond : bounded → ∃ t, ¬contains t) :
    ¬bounded := by
  intro h
  obtain ⟨t,without⟩ := beyond h
  exact without (follows t (always t))

structure Consequence (X A : Type) where
  fromSource : A → Option X → X → Prop
  finiteInKind : X → Prop
  limitedDuration : X → Prop
  lasting : X → Prop
  aspect : Type
  time : Type
  given : A → Option X → aspect → Prop
  existsAt : A → Option X → time → Prop
  contains : aspect → X → Prop
  present : time → X → Prop
  inherited : ∀ a k x, fromSource a k x → ∀ r, given a k r → contains r x
  persisting : ∀ a k x, fromSource a k x → ∀ t, existsAt a k t → present t x
  sameKind : ∀ a k x, fromSource a k x → finiteInKind x →
    ∃ r, given a k r ∧ ¬ contains r x
  beyond : ∀ x, limitedDuration x → ∃ t, ¬present t x
  eternal : ∀ a k x, fromSource a k x → ¬limitedDuration x → lasting x

def Unbounded (z : Consequence X A) (x : X) :=
  ¬z.finiteInKind x ∧ z.lasting x

theorem limitsOfConsequence (z : Consequence X A) (a : A) (k : Option X) (x : X)
    (follows : z.fromSource a k x) (stays : ∀ t, z.existsAt a k t) :
    Unbounded z x := by
  refine ⟨?_,z.eternal a k x follows ?_⟩
  · intro finite
    obtain ⟨r,h,n⟩ := z.sameKind a k x follows finite
    exact n (z.inherited a k x follows r h)
  · exact excludedLimit _ _ stays (z.persisting a k x follows) _ (z.beyond x)

theorem immediately (z : Consequence X A) (a : A) (x : X)
    (stays : ∀ t, z.existsAt a none t)
    (direct : z.fromSource a none x) : Unbounded z x :=
  limitsOfConsequence z a none x direct stays

theorem byModification (z : Consequence X A) (a : A) (x y : X)
    (stays : Unbounded z y → ∀ t, z.existsAt a (some y) t)
    (through : z.fromSource a (some y) x)
    (mode : Unbounded z y) : Unbounded z x :=
  limitsOfConsequence z a (some y) x through (stays mode)

theorem sourceOfMode (base : P1Base m) (five : SameAttribute m)
    (z : Consequence X A) (x : X)
    (existsMode : m.actual x) (unbounded : Unbounded z x)
    (expressed : m.through x m.god → Unbounded z x →
      ∃ a, m.attr m.god a ∧ (z.fromSource a none x ∨
        ∃ y, z.fromSource a none y ∧ z.fromSource a (some y) x))
    (stays : ∀ a, m.attr m.god a → ∀ t, z.existsAt a none t) :
    ∃ a, m.attr m.god a ∧ (z.fromSource a none x ∨
      ∃ y, Unbounded z y ∧ z.fromSource a (some y) x) := by
  obtain ⟨a,attrOf,origin⟩ :=
    expressed (inAndThrough base five x (.inl existsMode)).2 unbounded
  refine ⟨a,attrOf,?_⟩
  rcases origin with direct | ⟨y,h,k⟩
  · exact .inl direct
  · exact .inr ⟨y,immediately z a y (stays a attrOf) h,k⟩

-- I.28. Distinguish the absolute attribute, the attribute under an
-- infinite modification, and the case still left to be determined.
structure Particulars (m : P1Lang X A E) (z : Consequence X A) where
  fixed : X → Prop
  actual : ∀ x, fixed x → m.actual x
  limited : ∀ x, fixed x → z.finiteInKind x
  alternatives : ∀ x, fixed x → m.causes m.god x →
    ∃ a, m.attr m.god a ∧
      (z.fromSource a none x ∨ ∃ y, z.fromSource a (some y) x ∧
        (Unbounded z y ∨ (fixed y ∧ y ≠ x)))
  absolute : ∀ a, m.attr m.god a → ∀ t, z.existsAt a none t
  mediated : ∀ a y, Unbounded z y → ∀ t, z.existsAt a (some y) t

def determines (m : P1Lang X A E) (z : Consequence X A) (y x : X) :=
  y ≠ x ∧ ∃ a, m.attr m.god a ∧ z.fromSource a (some y) x

variable {z : Consequence X A}

theorem excludedSources (s : Particulars m z) (x : X) (h : s.fixed x)
    (a : A) (attr : m.attr m.god a) :
    ¬z.fromSource a none x ∧
      ∀ y, z.fromSource a (some y) x → ¬Unbounded z y :=
  ⟨fun q => (immediately z a x (s.absolute a attr) q).1 (s.limited x h),
   fun y q mode =>
    (byModification z a x y (s.mediated a y) q mode).1 (s.limited x h)⟩

theorem particularCause (base : P1Base m) (five : SameAttribute m)
    (prod : Production m) (s : Particulars m z) (x : X) (h : s.fixed x) :
    ∃ y, s.fixed y ∧ determines m z y x := by
  have g := ((immanentCause base five prod).1 x (s.actual x h)).2
  obtain ⟨a,attr,step⟩ := s.alternatives x h g
  obtain ⟨direct,mediated⟩ := excludedSources s x h a attr
  obtain ⟨y,q,alt⟩ := step.resolve_left direct
  obtain ⟨bound,distinct⟩ := alt.resolve_left (mediated y q)
  exact ⟨y,bound,distinct,a,attr,q⟩

-- The count is the number of determinations traced, without a time index.
inductive Traced {U : Type} (p : U → Prop) (r : U → U → Prop)
    (x : U) : Nat → U → Prop
  | beginAt (h : p x) : Traced p r x 0 x
  | next {n y w} : Traced p r x n y → p w → r w y → Traced p r x (n+1) w

theorem repeatedDetermination {U : Type} (p : U → Prop) (r : U → U → Prop)
    (repeatable : ∀ x, p x → ∃ y, p y ∧ r y x)
    (x : U) (h : p x) (n : Nat) :
    ∃ y, Traced p r x n y ∧ p y ∧ ∃ w, p w ∧ r w y := by
  induction n with
  | zero => exact ⟨x,.beginAt h,h,repeatable x h⟩
  | succ n ih =>
    obtain ⟨y,path,_,w,pw,a⟩ := ih
    exact ⟨w,.next path pw a,pw,repeatable w pw⟩

theorem finiteSeries (base : P1Base m) (five : SameAttribute m) (prod : Production m)
    (s : Particulars m z) (x : X) (h : s.fixed x) (n : Nat) :
    ∃ y, Traced s.fixed (determines m z) x n y ∧ s.fixed y ∧
      ∃ w, s.fixed w ∧ determines m z w y :=
  repeatedDetermination _ _ (particularCause base five prod s) x h n

theorem neverRemote (base : P1Base m) (five : SameAttribute m) (prod : Production m)
    (s : Particulars m z) (remote : X → X → Prop)
    (disjoined : ∀ y x, remote y x → ¬m.inOf x y)
    (x : X) (h : s.fixed x) (n : Nat) :
    ∃ y, Traced s.fixed (determines m z) x n y ∧ ¬remote m.god y ∧
     m.causes m.god y ∧ ∃ w, s.fixed w ∧ determines m z w y := by
  obtain ⟨y,path,part,further⟩ := finiteSeries base five prod s x h n
  obtain ⟨inside,cause⟩ := (immanentCause base five prod).1 _ (s.actual y part)
  exact ⟨y,path,fun rem => disjoined _ _ rem inside,cause,further⟩

theorem determinationOfAction (fixed setsSelf undoes : X → Prop)
    (absent : ∀ x, ¬fixed x → ¬setsSelf x)
    (given : ∀ x, fixed x → ¬undoes x) :
    ∀ x, (setsSelf x → fixed x) ∧ (undoes x → ¬fixed x) :=
  fun x => ⟨fun h => Classical.byContradiction fun n => absent x n h,
            fun h y => given x y h⟩

structure Necessitation (m : P1Lang X A E) (prod : Production m) where
  determined : X → Prop
  canUndo : X → Prop
  selfSet : X → Prop
  contingent : X → Prop
  operation : ∀ x, m.Mode x → prod.follows x → determined x
  first : ∀ x, ¬determined x → ¬selfSet x
  next : ∀ x, determined x → ¬canUndo x
  modal : ∀ x, m.Mode x → prod.follows x → determined x → ¬canUndo x → ¬contingent x
  divine : m.Necessary m.god → ¬contingent m.god

theorem existenceAndAction (base : P1Base m) (five : SameAttribute m)
    (prod : Production m) (d : Necessitation m prod) :
    ∀ x, m.actual x → ¬d.contingent x ∧
      (m.Mode x → prod.follows x ∧ d.determined x ∧ ¬d.canUndo x) := by
  intro x hx
  have step : m.Mode x → prod.follows x ∧ d.determined x ∧ ¬d.canUndo x := by
    intro a
    have fromGod := (infiniteIntellect prod x (prod.included x hx)).1
    have fixed := d.operation x a fromGod
    exact ⟨fromGod,fixed,fun h => (determinationOfAction _ _ _ d.first d.next x).2 h fixed⟩
  refine ⟨?_,step⟩
  rcases base.division x (.inl hx) with sub | mode
  · rw [(onlySubstance base five).2 _ sub]
    exact d.divine (necessarySubstance base m.god base.d6).2.1
  · obtain ⟨f,g,h⟩ := step mode
    exact d.modal x mode f g h

theorem intellectualObject (base : P1Base m) (five : SameAttribute m)
    (objective : X → Prop) (trueOf : ∀ x, objective x → m.actual x) :
    ∀ x, objective x → (x = m.god ∨ m.Mode x) ∧ m.inOf x m.god ∧ m.through x m.god := by
  intro x h
  have existsNow := trueOf _ h
  exact ⟨(base.division x (.inl existsNow)).imp ((onlySubstance base five).2 x) id,
    inAndThrough base five x (.inl existsNow)⟩

theorem producedNature (base : P1Base m) (five : SameAttribute m)
    (thought produced : X → Prop)
    (particular : ∀ x, thought x → m.Mode x)
    (asEffect : ∀ x, m.Mode x → m.inOf x m.god → m.through x m.god → produced x) :
    ∀ x, thought x → produced x ∧ x ≠ m.god := by
  intro x h
  have q := particular x h
  obtain ⟨y,sy,diff,inside,via⟩ := q
  have same := (onlySubstance base five).2 y sy
  subst y
  exact ⟨asEffect x (particular x h) inside via,diff⟩

theorem volition (base : P1Base m) (five : SameAttribute m)
    (prod : Production m) (s : Particulars m z) (w : X) (finite : s.fixed w)
    (free : X → Prop)
    (requires : ∀ x y, determines m z y x → ¬free x) :
    ¬free w ∧ ∀ n, ∃ y, Traced s.fixed (determines m z) w n y ∧ ¬free y := by
  obtain ⟨v,_,r⟩ := particularCause base five prod s w finite
  refine ⟨requires w v r,fun n => ?_⟩
  obtain ⟨y,t,_,u,_,q⟩ := finiteSeries base five prod s w finite n
  exact ⟨y,t,requires y u q⟩

theorem necessityOfWill (base : P1Base m) (five : SameAttribute m)
    (prod : Production m) (s : Particulars m z)
    (will infinite free byThought : X → Prop)
    (casesOf : ∀ x, will x → s.fixed x ∨ infinite x)
    (underAttr : ∀ x, infinite x → byThought x)
    (need : ∀ x, byThought x → ¬free x)
    (requires : ∀ x y, determines m z y x → ¬free x) :
    ¬∃ w, will w ∧ free w := by
  rintro ⟨w,h,l⟩
  rcases casesOf _ h with p|q
  · exact (volition base five prod s w p free requires).1 l
  · exact need w (underAttr w q) l

theorem noOtherOrder (base : P1Base m) (five : SameAttribute m)
    (prod : Production m) (d : Necessitation m prod)
    (different : Prop)
    (change : (∀ x, m.actual x → m.Mode x → prod.follows x ∧ d.determined x) →
      different → ∃ y, m.Sub y ∧ y ≠ m.god) :
    ¬different := by
  intro h
  obtain ⟨y,sub,other⟩ := change (fun x hx p =>
    let t := (existenceAndAction base five prod d x hx).2 p
    ⟨t.1,t.2.1⟩) h
  exact other ((onlySubstance base five).2 _ sub)

theorem eternalDecrees {established perfect before : Prop}
    (inconstant : ¬established → ¬perfect) (complete : perfect)
    (timeless : established → ¬before) :
    established ∧ ¬before := by
  have h := Classical.byContradiction fun n => inconstant n complete
  exact ⟨h,timeless h⟩

theorem anotherIntellect {decree intellect will actual essence : Prop}
    (meaning : decree → intellect ∧ will) (now : actual)
    (identity : actual → intellect → will → essence) :
    decree → intellect ∧ will ∧ essence := by
  intro d
  obtain ⟨i,w⟩ := meaning d
  exact ⟨i,w,identity now i w⟩

theorem decreeAndSubstance (base : P1Base m) (five : SameAttribute m)
    {decree intellect will actual essence otherwiseMade : Prop}
    (meaning : decree → intellect ∧ will) (now : actual)
    (identity : actual → intellect → will → essence)
    (other : essence → ∃ x, m.Sub x ∧ x ≠ m.god)
    (depends : otherwiseMade → decree) :
    ¬decree ∧ ¬otherwiseMade := by
  have fixed : ¬decree := by
    intro d
    obtain ⟨x,s,ne⟩ := other (anotherIntellect meaning now identity d).2.2
    exact ne ((onlySubstance base five).2 x s)
  exact ⟨fixed,fun h => fixed (depends h)⟩

theorem perfectionAtWill (base : P1Base m) (five : SameAttribute m)
    {reverse intellect will actual essence : Prop}
    (wanted : reverse → will) (understood : reverse → will → intellect)
    (now : actual) (identity : actual → intellect → will → essence)
    (other : essence → ∃ x, m.Sub x ∧ x ≠ m.god) :
    ¬reverse := by
  intro h
  have w := wanted h
  obtain ⟨x,s,n⟩ := other (identity now (understood h w) w)
  exact n ((onlySubstance base five).2 x s)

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

-- IIp3: the same idea extends to all the consequences identified in Ip16.
theorem inexhaustibleIdea (base : P1Base m) (five : SameAttribute m)
    (prod : P1Flow m)
    (many : ∀ as' : List A, ∃ a, m.attr m.god a ∧ a ∉ as')
    (rich : ∀ a, m.attr m.god a → ∀ xs : List X, ∃ x, prod.property a x ∧ x ∉ xs)
    (idea : X) (inPower : X → Prop) (ofThing : X → X → Prop)
    (thought : inPower idea ∧ ofThing idea m.god ∧ ∀ x, prod.follows x → ofThing idea x)
    (realized : ∀ i, inPower i → m.actual i) :
    m.inOf idea m.god ∧ ofThing idea m.god ∧ ∀ (l : List A) (k : List X),
      ∃ a x, m.attr m.god a ∧ a ∉ l ∧ prod.property a x ∧ x ∉ k ∧
        m.causes m.god x ∧ ofThing idea x := by
  refine ⟨(inAndThrough base five idea (.inl (realized _ thought.1))).1,thought.2.1,?_⟩
  intro l k
  obtain ⟨a,x,att,fresh,p,new,h⟩ := infiniteWays prod many rich l k
  exact ⟨a,x,att,fresh,p,new,prod.efficient _ h,thought.2.2 _ h⟩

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

-- Vp38. No numerical measure of a part of a mind is introduced.
theorem lessExposed {S : Type} (understands remains unharmed suffers fears : S → S → Prop)
    (essence : ∀ x y, understands x y → remains x y)
    (immune : ∀ x y, remains x y → unharmed x y)
    (passion : ∀ x y, unharmed x y → suffers x y)
    (death : ∀ x y, unharmed x y → fears x y)
    (x y : S) (more : understands x y) :
    remains x y ∧ unharmed x y ∧ suffers x y ∧ fears x y := by
  have r := essence _ _ more
  have a := immune _ _ r
  exact ⟨r,a,passion x y a,death x y a⟩

-- Vp39. Arranging the affections and being able to refer each image.
theorem aptBody (base : P1Base m) (five : SameAttribute m)
    (image : X → Prop) (canForm : X → I → Prop) (canRefer : X → X → Prop)
    (fit little order : Prop)
    (four : fit → little) (ten : little → order)
    (partialClear : order → ∀ x, image x → ∃ i, canForm x i)
    (conceivable : ∀ x i, canForm x i → m.conceivable x)
    (refer : ∀ x i z, canForm x i → m.through x z → canRefer x z)
    (able : fit) : order ∧ ∀ x, image x → canRefer x m.god := by
  have h := ten (four able)
  exact ⟨h,referImages base five image canForm canRefer (partialClear h) conceivable refer⟩

theorem largestPart (base : P1Base m) (five : SameAttribute m)
    (image : X → Prop) (canForm : X → I → Prop) (canRefer : X → X → Prop)
    (fit little order love occupies most : Prop)
    (four : fit → little) (ten : little → order)
    (partialClear : order → ∀ x, image x → ∃ i, canForm x i)
    (conceivable : ∀ x i, canForm x i → m.conceivable x)
    (refer : ∀ x i z, canForm x i → m.through x z → canRefer x z)
    (fifteen : order → (∀ x, image x → canRefer x m.god) → love)
    (sixteen : love → occupies)
    (thirtyThree : love → occupies → most)
    (able : fit) : love ∧ occupies ∧ most := by
  obtain ⟨arrange,all⟩ := aptBody base five image canForm canRefer fit little order
    four ten partialClear conceivable refer able
  have loves := fifteen arrange all
  have full := sixteen loves
  exact ⟨loves,full,thirtyThree loves full⟩

theorem morePerfect {S : Type} (perfect real acts suffers : S → S → Prop)
    (six : ∀ x y, perfect x y ↔ real x y)
    (three : ∀ x y, real x y → acts x y ∧ suffers x y)
    (back : ∀ x y, acts x y → real x y)
    (x y : S) : (perfect x y ↔ acts x y) ∧ (perfect x y → suffers x y) :=
  ⟨⟨fun h => (three _ _ ((six _ _).mp h)).1,fun h => (six _ _).mpr (back _ _ h)⟩,
   fun h => (three _ _ ((six _ _).mp h)).2⟩

theorem intellectAndImagination {S : Type} (e : Eternity f u)
    (perfect real acts suffers : S → S → Prop)
    (six : ∀ x y, perfect x y ↔ real x y)
    (three : ∀ x y, real x y → acts x y ∧ suffers x y)
    (back : ∀ x y, acts x y → real x y)
    (intellect imagination : S)
    (contrast : ∀ i, e.belongs i u.mind → e.eternal i → acts intellect imagination) :
    perfect intellect imagination ∧ suffers intellect imagination := by
  obtain ⟨i,_,part,et,_⟩ := eternalInMind e
  obtain ⟨eq,h⟩ := morePerfect perfect real acts suffers six three back intellect imagination
  have above := eq.mpr (contrast i part et)
  exact ⟨above,h above⟩

-- V.40s. The modes under consideration are eternal, without an
-- attribution of infinity to each of them separately.
structure ThoughtModes (e : Eternity f u) (S : Type) where
  understands : S
  mode : S → Prop
  fixes : S → S → Prop
  intellect : S → Prop
  aspect : ∀ i, e.belongs i u.mind → e.eternal i → mode understands
  further : ∀ x, mode x → ∃ y, mode y ∧ y ≠ x ∧ fixes y x
  together : ∀ x, intellect x ↔ mode x

theorem understandingMode {S : Type} (e : Eternity f u) (a : ThoughtModes e S) :
    a.mode a.understands ∧ a.intellect a.understands := by
  obtain ⟨i,_,part,et,_⟩ := eternalInMind e
  have h := a.aspect i part et
  exact ⟨h,(a.together _).mpr h⟩

theorem infiniteIntellectOfGod {S : Type} (e : Eternity f u) (a : ThoughtModes e S)
    (n : Nat) :
    ∃ y, Traced a.mode (fun v u => v ≠ u ∧ a.fixes v u) a.understands n y ∧ a.intellect y ∧
      ∃ w, a.intellect w ∧ w ≠ y ∧ a.fixes w y := by
  obtain ⟨y,path,hy,w,hw,d⟩ :=
    repeatedDetermination a.mode (fun v u => v ≠ u ∧ a.fixes v u) a.further _ (understandingMode e a).1 n
  exact ⟨y,path,(a.together _).mpr hy,w,(a.together _).mpr hw,d⟩

theorem wholeAndSeries {S : Type} (e : Eternity f u) (a : ThoughtModes e S)
    (members : S → Prop)
    (collected : ∀ y, members y ↔ ∃ n, Traced a.mode (fun v u => v ≠ u ∧ a.fixes v u) a.understands n y) :
    ∀ y, members y → a.intellect y := by
  intro y h
  obtain ⟨_,path⟩ := (collected _).mp h
  apply (a.together _).mpr
  cases path with
  | beginAt first => exact first
  | next _ part _ => exact part

theorem tracedThought (base : P1Base m) (five : SameAttribute m)
    (e : Eternity f u) (a : ThoughtModes e X) (members : X → Prop)
    (collected : ∀ y, members y ↔ ∃ n, Traced a.mode (fun v u => v ≠ u ∧ a.fixes v u) a.understands n y)
    (produced : X → Prop) (particular : ∀ x, a.mode x → m.Mode x)
    (asEffect : ∀ x, m.Mode x → m.inOf x m.god → m.through x m.god → produced x) :
    (∀ y, members y → a.intellect y ∧ produced y ∧ y ≠ m.god) ∧
      ∀ n, ∃ y, Traced a.mode (fun v u => v ≠ u ∧ a.fixes v u) a.understands n y ∧ members y ∧ produced y ∧ ∃ w, a.intellect w ∧ w ≠ y ∧ a.fixes w y := by
  have each : ∀ y, members y → a.intellect y ∧ produced y ∧ y ≠ m.god := by
    intro y h
    have q := wholeAndSeries e a members collected y h
    exact ⟨q,producedNature base five _ _ particular asEffect y ((a.together y).mp q)⟩
  refine ⟨each,fun n => ?_⟩
  obtain ⟨y,t,_,further⟩ := infiniteIntellectOfGod e a n
  have hy := (collected y).mpr ⟨n,t⟩
  exact ⟨y,t,hy,(each _ hy).2.1,further⟩

theorem respondingToHatred (r : RationalAction)
    (avoid other canExtinguish turn kindness : Prop)
    (evil : r.reason → avoid) (also : r.reason → avoid → other)
    (powerOfLove : canExtinguish) (love : r.reason → other → canExtinguish → turn)
    (generous : turn → kindness) :
    r.a.virtue → other ∧ turn ∧ kindness := by
  intro v
  have h := ((byReason r).mp v).1
  have care := also h (evil h)
  have response := love h care powerOfLove
  exact ⟨care,response,generous response⟩

theorem withoutKnowledgeOfEternity (r : RationalAction)
    (benefit wantReason wantInsight : H → Prop) (useful : ∀ h, benefit h)
    (pursuit : ∀ h, r.reason → benefit h → wantReason h)
    (goal : ∀ h, wantReason h → wantInsight h)
    (help piety generosity : Prop)
    (others : r.reason → (∀ h, wantInsight h) → help)
    (pious : r.reason → help → piety)
    (kind : r.reason → help → generosity) :
    r.a.virtue → r.ownGood ∧ r.seek ∧ (∀ h, wantInsight h) ∧ piety ∧ generosity := by
  intro v
  obtain ⟨q,own⟩ := (byReason r).mp v
  obtain ⟨seek,wish⟩ := understandingForOthers r benefit wantReason wantInsight useful pursuit goal v
  have desire := others q wish
  exact ⟨own,seek,wish,pious q desire,kind q desire⟩

theorem firmnessOfMind (r : RationalAction) {strive firm : Prop}
    (keep : r.reason → r.ownGood → strive)
    (name : r.reason → strive → firm) :
    r.a.virtue → strive ∧ firm := by
  intro v
  obtain ⟨q,o⟩ := (byReason r).mp v
  exact ⟨keep q o,name q (keep q o)⟩

theorem desireForAnother (base : P1Base m) (five : SameAttribute m)
    (b : Ideas m I H) (common : Common b) (h : H) (r : RationalAction)
    (benefit wantReason wantInsight : H → Prop) (useful : ∀ y, benefit y)
    (pursuit : ∀ y, r.reason → benefit y → wantReason y)
    (goal : ∀ y, wantReason y → wantInsight y) :
    r.a.virtue → r.seek ∧ (∀ y, wantInsight y) ∧ b.adequate h m.god := by
  intro v
  obtain ⟨s,t⟩ := understandingForOthers r benefit wantReason wantInsight useful pursuit goal v
  exact ⟨s,t,knowledgeInEach base five b common h⟩

theorem inSoFarAsWeKnowGod (base : P1Base m) (five : SameAttribute m)
    (b : Ideas m I H) (common : Common b) (h : H) (r : RationalAction)
    (benefit wantReason wantInsight : H → Prop) (useful : ∀ y, benefit y)
    (pursuit : ∀ y, r.reason → benefit y → wantReason y)
    (goal : ∀ y, wantReason y → wantInsight y)
    {cause religion : Prop}
    (asKnown : b.adequate h m.god → cause → (∀ y, wantInsight y) → religion) :
    r.a.virtue → r.seek ∧ (∀ y, wantInsight y) ∧ (cause → religion) := by
  intro v
  obtain ⟨s,t,k⟩ := desireForAnother base five b common h r benefit wantReason wantInsight
    useful pursuit goal v
  exact ⟨s,t,fun c => asKnown k c t⟩

theorem fortitudeInLife (r : RationalAction) {firm avoid : Prop}
    (keep : r.reason → r.ownGood → avoid)
    (name : r.reason → avoid → firm)
    (other canExtinguish turn kindness : Prop)
    (also : r.reason → avoid → other)
    (power : canExtinguish) (love : r.reason → other → canExtinguish → turn)
    (generous : turn → kindness) :
    r.a.virtue → firm ∧ other ∧ turn ∧ kindness := by
  intro v
  obtain ⟨a,f⟩ := firmnessOfMind r keep name v
  exact ⟨f,respondingToHatred r avoid other canExtinguish turn kindness
    (fun _ => a) also power love generous v⟩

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
