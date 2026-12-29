import chapters.Leibniz

namespace Synthesis.Leibniz
open Roundtrip.Leibniz
set_option autoImplicit false

variable {X K F V W G : Type}

-- The simples quantified over here are created simples, as in §10.
structure Created (X K : Type) where
  composite : X → Prop
  simple : X → Prop
  extended : X → Prop
  part : X → X → Prop
  changes : X → Prop
  origin : K → X → Prop
  internal : K → X → Prop
  aggregate : ∀ x, composite x → ∃ y, simple y ∧ part y x
  noParts : ∀ y, simple y → ¬ ∃ z, part z y
  divisible : ∀ y, extended y → ∃ z, part z y
  change : ∀ y, simple y → changes y
  sources : ∀ y, changes y → ∃ k, origin k y
  closed : ∀ y k, simple y → ¬ internal k y → ¬ origin k y

theorem unextendedPart (c : Created X K) (x : X) (hx : c.composite x) :
    ∃ y, c.part y x ∧ c.simple y ∧ ¬ c.extended y := by
  obtain ⟨y,s,p⟩ := c.aggregate x hx
  exact ⟨y,p,s,fun e => c.noParts y s (c.divisible y e)⟩

def FromWithin (c : Created X K) (y : X) :=
  c.simple y ∧ ¬ c.extended y ∧ c.changes y ∧ ∃ k, c.origin k y ∧ c.internal k y

theorem innerChange (c : Created X K) (x : X) (hx : c.composite x) :
    ∃ y, c.part y x ∧ FromWithin c y := by
  obtain ⟨y,p,s,n⟩ := unextendedPart c x hx
  exact ⟨y,p,s,n,sourceOfChange _ _ _ _ c.change c.sources c.closed y s⟩

-- Two places in a comparison of states, not minimal temporal atoms.
def Many (det : X → F → Prop) (y : X) :=
  ∃ i j, det y i ∧ det y j ∧ i ≠ j

theorem plurality (c : Created X K) (x : X) (hx : c.composite x)
    (det : X → F → Prop) (early late : X → F → V)
    (gradual : ∀ y, c.simple y → c.changes y →
      (∃ i, det y i ∧ early y i = late y i) ∧ (∃ j, det y j ∧ early y j ≠ late y j)) :
    ∃ y, c.part y x ∧ FromWithin c y ∧ Many det y ∧ ¬ ∃ z, c.part z y := by
  obtain ⟨y,p,a⟩ := innerChange c x hx
  obtain ⟨⟨i,di,same⟩,⟨j,dj,diff⟩⟩ := gradual y a.1 a.2.2.1
  refine ⟨y,p,a,⟨i,j,di,dj,?_⟩,c.noParts y a.1⟩
  intro eq
  subst j
  exact diff same

-- §§14–15 supply the interpretation of the plurality and its transformation.
theorem perceptionAndAppetite (c : Created X K) (x : X) (hx : c.composite x)
    (det : X → F → Prop) (early late : X → F → V)
    (gradual : ∀ y, c.simple y → c.changes y →
      (∃ i, det y i ∧ early y i = late y i) ∧ (∃ j, det y j ∧ early y j ≠ late y j))
    (represents : X → Prop) (perceives : X → Prop) (appetite : K → X → Prop)
    (representation : ∀ y, c.simple y → Many det y → represents y)
    (meaning : ∀ y, c.simple y → represents y → perceives y)
    (transition : ∀ y k, perceives y → c.origin k y → c.internal k y → appetite k y) :
    ∃ y, c.part y x ∧ perceives y ∧ ∃ k, c.internal k y ∧ appetite k y := by
  obtain ⟨y,p,h,many,_⟩ := plurality c x hx det early late gradual
  obtain ⟨k,source,own⟩ := h.2.2.2
  have mind := meaning y h.1 (representation y h.1 many)
  exact ⟨y,p,mind,k,own,transition y k mind source own⟩

-- §23 uses immediate precedence, not a claim that awareness persists.
theorem perceptionBeforeReturn {T : Type} (perceives aware : T → Prop)
    (previous : T → T → Prop)
    (includes : ∀ t, aware t → perceives t)
    (natural : ∀ t u, previous t u → perceives u → perceives t)
    (t u : T) (prior : previous t u) (faint : ¬ aware t) (returned : aware u) :
    perceives t ∧ ¬ aware t ∧ perceives u := by
  have now := includes u returned
  exact ⟨natural t u prior now,faint,now⟩

-- §§29–30. 'knows' abbreviates the cognition of necessary and eternal truths.
structure Reflection (X : Type) where
  knows : X → Prop
  spirit : X → Prop
  abstracts : X → Prop
  reflects : X → Prop
  self : X → Prop
  objects : X → Prop
  rational : ∀ x, knows x → spirit x
  rise : ∀ x, knows x → abstracts x → reflects x
  ego : ∀ x, reflects x → self x
  supplies : ∀ x, reflects x → objects x

theorem subjectsOfReason (r : Reflection X) (x : X) (h : r.knows x) (abs : r.abstracts x) :
    r.spirit x ∧ r.self x ∧ r.objects x := by
  have act := r.rise x h abs
  exact ⟨r.rational x h,r.ego x act,r.supplies x act⟩

-- The reason for the series and the local reasons of its members have different scope.
structure Grounds (G : Type) where
  ultimate : G → Prop
  contingent : G → Prop
  necessary : G → Prop
  further : G → G → Prop
  localReason : ∀ x, contingent x → ∃ y, further y x
  last : ∀ x, ultimate x → ¬ ∃ y, further y x
  -- Reconstruct §37–38 by extending the division of truths (§33)
  -- to proposed grounds. An ultimate ground for the whole is an input.
  division : ∀ x, ¬ necessary x → contingent x

theorem outsideSeries (g : Grounds G) (wholeHasGround : ∃ z, g.ultimate z) :
    ∃ z, g.ultimate z ∧ g.necessary z ∧ ¬ g.contingent z := by
  obtain ⟨z,endOf,notC,step⟩ :=
    beyondTheSeries _ _ _ _ wholeHasGround g.localReason g.last
  exact ⟨z,endOf,step (fun h => g.localReason z (g.division z h)),notC⟩

structure Choice (g : Grounds G) (W : Type) where
  makes : G → W → Prop
  chosen : G → W → Prop
  atLeast : W → W → Prop
  production : ∀ z, g.ultimate z → g.necessary z → ∃ w, makes z w
  goodness : ∀ z w, g.ultimate z → g.necessary z → makes z w → chosen z w
  wisdom : ∀ z w, g.ultimate z → g.necessary z → chosen z w → ∀ v, atLeast w v

def Realized {g : Grounds G} (c : Choice g W) (z : G) (w : W) :=
  g.ultimate z ∧ g.necessary z ∧ c.makes z w ∧ ∀ v, c.atLeast w v

theorem actualOptimum (g : Grounds G) (wholeHasGround : ∃ z, g.ultimate z)
    (c : Choice g W) : ∃ z w, Realized c z w := by
  obtain ⟨z,u,n,_⟩ := outsideSeries g wholeHasGround
  obtain ⟨w,made⟩ := c.production z u n
  exact ⟨z,w,u,n,made,c.wisdom z w u n (c.goodness z w u n made)⟩

-- Third paper §§2,5–8. 'preference' means a sufficient reason to choose
-- the given world over the other. 'atLeast' alone does not establish it.
def Decides {g : Grounds G} (c : Choice g W) (preference : G → W → W → Prop) :=
  ∀ z w v, c.chosen z w → w ≠ v → preference z w v

theorem reasonForPreference {g : Grounds G} (c : Choice g W)
    (preference : G → W → W → Prop) (psr : Decides c preference)
    {z : G} {w : W} (actual : Realized c z w) (v : W)
    (none : ¬ preference z w v) : w = v := by
  have chose := c.goodness z w actual.1 actual.2.1 actual.2.2.1
  exact Classical.byContradiction fun distinct => none (psr z w v chose distinct)

structure Displacement {g : Grounds G} (c : Choice g W)
    (preference : G → W → W → Prop) where
  absolute : Prop
  sameOrder : W → W → Prop
  shift : ∀ z w, Realized c z w → absolute → ∃ v, w ≠ v ∧ sameOrder w v
  symmetry : ∀ z w v, Realized c z w → absolute → sameOrder w v → ¬ preference z w v

theorem unchangedOrder (g : Grounds G) (wholeHasGround : ∃ z, g.ultimate z)
    (c : Choice g W) (preference : G → W → W → Prop) (psr : Decides c preference)
    (d : Displacement c preference) : ¬d.absolute := by
  obtain ⟨z,w,h⟩ := actualOptimum g wholeHasGround c
  intro abs
  obtain ⟨v,diff,same⟩ := d.shift z w h abs
  exact diff (reasonForPreference c preference psr h v (d.symmetry z w v h abs same))

-- Fifth paper §47. F indexes the fixed bodies, V the respects in
-- which the two relations agree. R indexes individual affections.
theorem samePlace {R P : Type} (owner : R → X) (profile : R → F → V)
    (place : R → P)
    (coincide : ∀ r s, (∀ i, profile r i = profile s i) → place r = place s)
    (r s : R) (distinct : owner r ≠ owner s) (agree : ∀ i, profile r i = profile s i) :
    place r = place s ∧ r ≠ s :=
  ⟨coincide r s agree, fun e => distinct (congrArg owner e)⟩

-- §§51–57. The relation is directed: y is accommodated to x.
structure Accommodation {g : Grounds G} (c : Choice g W) (X : Type) where
  belongs : W → X → Prop
  adjusted : W → X → X → Prop
  expresses : W → X → X → Prop
  order : ∀ z w, c.makes z w → ∀ x y, belongs w x → belongs w y →
    x ≠ y → adjusted w y x
  mirror : ∀ w x y, adjusted w y x → expresses w x y

def Mirrors {g : Grounds G} {c : Choice g W} (a : Accommodation c X) (w : W) :=
  ∀ x y, a.belongs w x → a.belongs w y → x ≠ y → a.expresses w x y

theorem mirrorsInTheChosenWorld (g : Grounds G) (wholeHasGround : ∃ z, g.ultimate z)
    (c : Choice g W) (a : Accommodation c X) :
    ∃ z w, Realized c z w ∧ Mirrors a w := by
  obtain ⟨z,w,best⟩ := actualOptimum g wholeHasGround c
  refine ⟨z,w,best,?_⟩
  intro x y hx hy ne
  exact a.mirror w x y (a.order z w best.2.2.1 x y hx hy ne)

-- §§2, 47, 56. Locate the composite of §2 in the world under
-- discussion. Its simple constituents belong to this same world.
def HasComposite {g : Grounds G} {c : Choice g W}
    (a : Accommodation c X) (d : Created X K) (w : W) :=
  ∃ u, d.composite u ∧ ∀ y, d.simple y → d.part y u → a.belongs w y

theorem commonUniverse (g : Grounds G) (wholeHasGround : ∃ z, g.ultimate z)
    (c : Choice g W) (a : Accommodation c X) (d : Created X K)
    (here : ∀ z w, c.makes z w → HasComposite a d w) :
    ∃ z w, Realized c z w ∧ Mirrors a w ∧
      ∃ y, a.belongs w y ∧ FromWithin d y := by
  obtain ⟨z,w,best,mirrors⟩ := mirrorsInTheChosenWorld g wholeHasGround c a
  obtain ⟨u,compound,parts⟩ := here z w best.2.2.1
  obtain ⟨y,part,inner⟩ := innerChange d u compound
  exact ⟨z,w,best,mirrors,y,parts y inner.1 part,inner⟩

-- Monadology §§62–70. B indexes living bodies, X their entelechies.
structure Organism {g : Grounds G} {c : Choice g W}
    (a : Accommodation c X) (B : Type) where
  lead : B → X
  organic : B → Prop
  ordered : X → Prop
  within : B → B → Prop
  own : ∀ w x, a.belongs w x → ∃ b, lead b = x
  order : ∀ z w, c.makes z w → ∀ x, a.belongs w x →
    (∀ y, a.belongs w y → x ≠ y → a.expresses w x y) → ordered x
  machine : ∀ b, ordered (lead b) → organic b
  members : ∀ w b, a.belongs w (lead b) → organic b →
    ∃ r, within r b ∧ a.belongs w (lead r) ∧ lead r ≠ lead b

def Organized {g : Grounds G} {c : Choice g W} {a : Accommodation c X}
    {B : Type} (o : Organism a B) (w : W) (b : B) :=
  a.belongs w (o.lead b) ∧ o.ordered (o.lead b) ∧ o.organic b

theorem dominant {B : Type} (g : Grounds G) (wholeHasGround : ∃ z, g.ultimate z)
    (c : Choice g W) (a : Accommodation c X) (d : Created X K)
    (here : ∀ z w, c.makes z w → HasComposite a d w) (o : Organism a B) :
    ∃ z w, Realized c z w ∧ Mirrors a w ∧
      (∃ b, Organized o w b ∧ FromWithin d (o.lead b)) ∧
      ∀ r, a.belongs w (o.lead r) → Organized o w r := by
  obtain ⟨z,w,best,mirror,y,there,inner⟩ := commonUniverse g wholeHasGround c a d here
  have every : ∀ r, a.belongs w (o.lead r) → Organized o w r := by
    intro r h
    have order := o.order z w best.2.2.1 _ h (fun t ht => mirror _ t h ht)
    exact ⟨h,order,o.machine r order⟩
  obtain ⟨b,own⟩ := o.own w y there
  subst y
  exact ⟨z,w,best,mirror,⟨b,every b there,inner⟩,every⟩

inductive LivingDepth {B : Type} (step : B → B → Prop) : B → Nat → B → Prop
  | start {b} : LivingDepth step b 0 b
  | within {b n r s} : LivingDepth step b n r → step s r → LivingDepth step b (n+1) s

theorem subordinateLives {B : Type} (g : Grounds G) (wholeHasGround : ∃ z, g.ultimate z)
    (c : Choice g W) (a : Accommodation c X) (d : Created X K)
    (here : ∀ z w, c.makes z w → HasComposite a d w) (o : Organism a B) :
    ∃ z w b, Realized c z w ∧ FromWithin d (o.lead b) ∧
    ∀ n, ∃ r s, LivingDepth o.within b n r ∧ o.within s r ∧
      Organized o w r ∧ Organized o w s ∧ o.lead s ≠ o.lead r ∧
      a.expresses w (o.lead r) (o.lead s) := by
  obtain ⟨z,w,best,mirror,⟨b,org,inner⟩,every⟩ :=
    dominant g wholeHasGround c a d here o
  have layers (n : Nat) : ∃ r, LivingDepth o.within b n r ∧ Organized o w r := by
    induction n with
    | zero => exact ⟨b,.start,org⟩
    | succ n ih =>
      obtain ⟨r,path,h⟩ := ih
      obtain ⟨s,sub,there,_⟩ := o.members w r h.1 h.2.2
      exact ⟨s,.within path sub,every s there⟩
  refine ⟨z,w,b,best,inner,?_⟩
  intro n
  obtain ⟨r,path,h⟩ := layers n
  obtain ⟨s,sub,there,ne⟩ := o.members w r h.1 h.2.2
  exact ⟨r,s,path,sub,h,every s there,ne,mirror _ _ h.1 there ne.symm⟩

-- §§65–68. A material portion can contain living beings without
-- itself counting as one of the living things that it contains.
structure Portion (F B : Type) where
  part : F → F → Prop
  movement : F → Prop
  divides : ∀ f, ∃ q, part q f ∧ movement q
  contains : F → B → Prop
  life : ∀ f, ∃ y, contains f y

theorem subsistingDivision {B : Type} (p : Portion F B) (f : F) (n : Nat) :
    ∃ r q y, LivingDepth p.part f n r ∧ p.part q r ∧ p.movement q ∧ p.contains q y := by
  have layer : ∃ r, LivingDepth p.part f n r := by
    induction n with
    | zero => exact ⟨f,.start⟩
    | succ n ih =>
      obtain ⟨u,h⟩ := ih
      obtain ⟨r,a,_⟩ := p.divides u
      exact ⟨r,.within h a⟩
  obtain ⟨r,h⟩ := layer
  obtain ⟨q,a,b⟩ := p.divides r
  obtain ⟨y,l⟩ := p.life q
  exact ⟨r,q,y,h,a,b,l⟩

theorem waterBetweenFish {B : Type} (p : Portion F B) (water : F)
    (fish : F → Prop) (liquid : ¬fish water) (n : Nat) :
    ¬fish water ∧ ∃ r q y, LivingDepth p.part water n r ∧ p.part q r ∧
      p.movement q ∧ p.contains q y :=
  ⟨liquid,subsistingDivision p water n⟩

theorem inEveryDrop {B : Type} (g : Grounds G) (wholeHasGround : ∃ z, g.ultimate z)
    (c : Choice g W) (a : Accommodation c X) (d : Created X K)
    (here : ∀ z w, c.makes z w → HasComposite a d w) (o : Organism a B)
    (p : Portion F B) (drop : B → F → Prop) :
    ∃ z w b, Realized c z w ∧ ∀ n, ∃ r s, LivingDepth o.within b n r ∧
      o.within s r ∧ o.lead s ≠ o.lead r ∧ Organized o w s ∧
      ∀ f, drop s f → ∀ j, ∃ u q y, LivingDepth p.part f j u ∧ p.part q u ∧
        p.movement q ∧ p.contains q y := by
  obtain ⟨z,w,b,h,_,layers⟩ := subordinateLives g wholeHasGround c a d here o
  refine ⟨z,w,b,h,?_⟩
  intro n
  obtain ⟨r,s,path,memb,_,organized,diff,_⟩ := layers n
  exact ⟨r,s,path,memb,diff,organized,fun f _ j => subsistingDivision p f j⟩

theorem confusedShoal {B : Type} (p : Portion F B) (pond : F)
    (fish seen : B → Prop) (existsFish : ∃ y, p.contains pond y ∧ fish y) (stir : Prop) (appearance : stir)
    (distance : ∀ y, p.contains pond y → fish y → ¬seen y) :
    stir ∧ (∃ y, p.contains pond y ∧ fish y ∧ ¬seen y) ∧ ¬∀ y, p.contains pond y → fish y → seen y := by
  obtain ⟨y,h,f⟩ := existsFish
  exact ⟨appearance,⟨y,h,f,distance y h f⟩,fun discern => distance y h f (discern y h f)⟩

theorem senseAndMemory (gathered stronger distinctTrace echo sensation : Prop)
    (union : gathered → stronger) (adjustment : stronger → distinctTrace)
    (sense : sensation ↔ distinctTrace ∧ echo) (rays : gathered) :
    distinctTrace ∧ (sensation ↔ echo) :=
  have h := adjustment (union rays)
  ⟨h,fun s => (sense.mp s).2,fun e => sense.mpr ⟨h,e⟩⟩

theorem ownBodyInEachLayer {B : Type} (g : Grounds G) (wholeHasGround : ∃ z, g.ultimate z)
    (c : Choice g W) (a : Accommodation c X) (d : Created X K)
    (here : ∀ z w, c.makes z w → HasComposite a d w) (o : Organism a B)
    (marked : X → B → Prop)
    (own : ∀ w y, Organized o w y → marked (o.lead y) y) :
    ∃ z w b, Realized c z w ∧ ∀ n, ∃ r s, LivingDepth o.within b n r ∧ o.within s r ∧
      marked (o.lead r) r ∧ marked (o.lead s) s ∧ o.lead s ≠ o.lead r ∧
      a.expresses w (o.lead r) (o.lead s) := by
  obtain ⟨z,w,b,best,_,layers⟩ := subordinateLives g wholeHasGround c a d here o
  refine ⟨z,w,b,best,fun n => ?_⟩
  obtain ⟨r,s,t,h,x,y,m,q⟩ := layers n
  exact ⟨r,s,t,h,own w _ x,own w _ y,m,q⟩

theorem pondAtADistance {B : Type} (g : Grounds G) (wholeHasGround : ∃ z, g.ultimate z)
    (c : Choice g W) (a : Accommodation c X) (d : Created X K)
    (here : ∀ z w, c.makes z w → HasComposite a d w) (o : Organism a B)
    (p : Portion F B) (pond : F) (fish seen : B → Prop)
    (existsFish : ∃ y, p.contains pond y ∧ fish y) (stir : Prop) (appearance : stir)
    (distance : ∀ y, p.contains pond y → fish y → ¬seen y)
    (present : ∀ z w, Realized c z w → ∀ y, p.contains pond y → fish y → a.belongs w (o.lead y)) :
    ∃ z w y, Realized c z w ∧ stir ∧ p.contains pond y ∧ fish y ∧ ¬seen y ∧
      Organized o w y ∧ ∃ s, o.within s y ∧ o.lead s ≠ o.lead y ∧ Organized o w s := by
  obtain ⟨z,w,best,_,_,every⟩ := dominant g wholeHasGround c a d here o
  obtain ⟨h,⟨y,u,f,n⟩,_⟩ := confusedShoal p pond fish seen existsFish stir appearance distance
  have org := every y (present z w best y u f)
  obtain ⟨s,inside,belong,diff⟩ := o.members w y org.1 org.2.2
  exact ⟨z,w,y,best,h,u,f,n,org,s,inside,diff,every s belong⟩

theorem hundredThousandWaves (perceived : Fin 100000 → Prop) (roar : Prop)
    (nothing : (∀ i, ¬perceived i) → ¬roar) (heard : roar) :
    ∃ i, perceived i :=
  Classical.byContradiction fun n => nothing (fun i h => n ⟨i,h⟩) heard

theorem everyWave (wave heard alone : X → Prop) (roar : Prop)
    (part : ∀ i, wave i → roar → heard i)
    (faint : ∀ i, wave i → ¬alone i) :
    roar → ∀ i, wave i → heard i ∧ ¬alone i :=
  fun h i w => ⟨part i w h,faint i w⟩

theorem unitedUndulations (wave heard alone : X → Prop) (roar : Prop)
    (part : ∀ i, wave i → roar → heard i)
    (faint : ∀ i, wave i → ¬alone i)
    (gathered stronger marked echo : Prop)
    (union : gathered → stronger) (adjustment : stronger → marked)
    (sense : roar ↔ marked ∧ echo) (together : gathered) (memory : echo) :
    marked ∧ roar ∧ ∀ i, wave i → heard i ∧ ¬alone i := by
  obtain ⟨t,h⟩ := senseAndMemory gathered stronger marked echo roar union adjustment sense together
  exact ⟨t,h.mpr memory,everyWave wave heard alone roar part faint (h.mpr memory)⟩

theorem wakingAtANoise {T : Type} (perceives aware : T → Prop) (previous : T → T → Prop)
    (includes : ∀ t, aware t → perceives t)
    (natural : ∀ t u, previous t u → perceives u → perceives t)
    (t u : T) (prior : previous t u) (faint : ¬aware t)
    (start waking : Prop) (incipient : waking → start) (returned : waking → aware u)
    (awakened : waking) :
    start ∧ perceives t ∧ ¬aware t ∧ perceives u :=
  ⟨incipient awakened, perceptionBeforeReturn perceives aware previous includes natural t u
    prior faint (returned awakened)⟩

theorem oneOfTheIndistinctSounds (perceived alone : Fin 100000 → Prop)
    (gathered stronger marked echo roar : Prop)
    (union : gathered → stronger) (adjustment : stronger → marked)
    (sense : roar ↔ marked ∧ echo) (together : gathered) (memory : echo)
    (nothing : (∀ i, ¬perceived i) → ¬roar) (faint : ∀ i, ¬alone i) :
    roar ∧ ∃ i, perceived i ∧ ¬alone i := by
  have h := (senseAndMemory gathered stronger marked echo roar union adjustment sense together).2.mpr memory
  obtain ⟨i,p⟩ := hundredThousandWaves perceived roar nothing h
  exact ⟨h,i,p,faint i⟩

theorem remindedOfTheSound {T : Type} (hint remember : T → T → Prop)
    (perceives aware : T → Prop) (t u : T)
    (notice : hint t u → remember t u)
    (former : remember t u → perceives t)
    (event : hint t u) (miss : ¬aware t) :
    remember t u ∧ perceives t ∧ ¬aware t :=
  ⟨notice event,former (notice event),miss⟩

theorem retainedAcrossWaking {T : Type} (perceives aware : T → Prop) (previous : T → T → Prop)
    (includes : ∀ t, aware t → perceives t)
    (natural : ∀ t u, previous t u → perceives u → perceives t)
    (t u : T) (prior : previous t u) (faint : ¬aware t) (returned : aware u)
    (trace linked : T → T → Prop)
    (preserve : ∀ i j, previous i j → perceives i → ¬aware i → perceives j → trace i j)
    (connect : ∀ i j, trace i j → linked i j) :
    perceives t ∧ trace t u ∧ linked t u := by
  obtain ⟨p,n,q⟩ := perceptionBeforeReturn perceives aware previous includes natural t u prior faint returned
  have h := preserve t u prior p n q
  exact ⟨p,h,connect t u h⟩

theorem whenRecallIsMissing {T : Type} (perceives aware : T → Prop) (previous : T → T → Prop)
    (includes : ∀ t, aware t → perceives t)
    (natural : ∀ t u, previous t u → perceives u → perceives t)
    (t u : T) (prior : previous t u) (faint : ¬aware t) (returned : aware u)
    (trace linked known remember : T → T → Prop)
    (preserve : ∀ i j, previous i j → perceives i → ¬aware i → perceives j → trace i j)
    (connect : ∀ i j, trace i j → linked i j)
    (readable : ∀ i j, trace i j → known i j) (forgotten : ¬remember t u) :
    known t u ∧ linked t u ∧ ¬(∀ i j, linked i j → remember i j) := by
  obtain ⟨_,h,l⟩ := retainedAcrossWaking perceives aware previous includes natural t u
    prior faint returned trace linked preserve connect
  exact ⟨readable t u h,l,fun f => forgotten (f t u l)⟩

theorem successiveActsOfReflection (owner : Nat → X) (close : Nat → Prop)
    (immediate : ∀ k, close k → owner (k+1) = owner k)
    (n : Nat) (chain : ∀ k, k < n → close k) :
    owner n = owner 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (immediate n (chain n (Nat.lt_succ_self n))).trans
      (ih (fun k h => chain k (Nat.lt_trans h (Nat.lt_succ_self n))))

theorem appearanceAndTruth (owner : Nat → X) (close : Nat → Prop)
    (immediate : ∀ k, close k → owner (k+1) = owner k)
    (n : Nat) (chain : ∀ k, k < n → close k)
    (appearance person : Nat → Nat → Prop)
    (joined : ∀ i j, owner i = owner j → appearance i j → person i j)
    (present : appearance n 0) :
    owner n = owner 0 ∧ person n 0 := by
  have e := successiveActsOfReflection owner close immediate n chain
  exact ⟨e,joined n 0 e present⟩

theorem illnessAndTestimony {reports physical moral memory : Prop}
    (prove : reports → physical ∧ moral) (trusted : reports)
    (gap : ¬memory) :
    physical ∧ moral ∧ ¬(moral → memory) :=
  ⟨(prove trusted).1,(prove trusted).2,fun h => gap (h (prove trusted).2)⟩

-- Discours de métaphysique §§34–35. When applied to the evidence
-- in the Essais the predicates express warranted attributions.
theorem knownAsOneself {person knows capable : Prop}
    (identity : person → knows) (bearing : knows → capable) :
    person → knows ∧ capable :=
  fun h => ⟨identity h,bearing (identity h)⟩

theorem aSoundRecollected {T : Type} (hint remember : T → T → Prop)
    (perceives aware : T → Prop) (t u : T)
    (notice : hint t u → remember t u)
    (former : remember t u → perceives t)
    (event : hint t u) (miss : ¬aware t)
    (looksBack moral : T → T → Prop)
    (recognized : remember t u → perceives t → looksBack u t)
    (evidence : looksBack u t → moral u t) :
    moral u t ∧ ¬aware t := by
  obtain ⟨r,p,n⟩ := remindedOfTheSound hint remember perceives aware t u notice former event miss
  exact ⟨evidence (recognized r p),n⟩

theorem recollectionAndSelf {T : Type} (hint remember : T → T → Prop)
    (perceives aware : T → Prop) (t u : T)
    (notice : hint t u → remember t u)
    (former : remember t u → perceives t)
    (event : hint t u) (miss : ¬aware t)
    (looksBack moral : T → T → Prop)
    (recognized : remember t u → perceives t → looksBack u t)
    (evidence : looksBack u t → moral u t)
    {knows capable : Prop} (identity : moral u t → knows) (bearing : knows → capable) :
    knows ∧ capable ∧ ¬aware t := by
  obtain ⟨m,n⟩ := aSoundRecollected hint remember perceives aware t u notice former
    event miss looksBack moral recognized evidence
  obtain ⟨k,q⟩ := knownAsOneself identity bearing m
  exact ⟨k,q,n⟩

theorem identityAfterIllness {reports physical moral memory knows capable : Prop}
    (prove : reports → physical ∧ moral) (trusted : reports) (gap : ¬memory)
    (identity : moral → knows) (bearing : knows → capable) :
    knows ∧ capable ∧ ¬(capable → memory) := by
  obtain ⟨_,m,n⟩ := illnessAndTestimony prove trusted gap
  obtain ⟨k,q⟩ := knownAsOneself identity bearing m
  exact ⟨k,q,fun h => n (fun prior => h (knownAsOneself identity bearing prior).2)⟩

theorem testimonyToAnAct {reports physical moral memory : Prop}
    (prove : reports → physical ∧ moral) (trusted : reports) (gap : ¬memory)
    (verified deliberate responsible : X → Prop)
    (d : X) (known : verified d) (intended : deliberate d)
    (judge : ∀ e, moral → verified e → deliberate e → responsible e) :
    responsible d ∧ ¬(responsible d → memory) := by
  have m := (illnessAndTestimony prove trusted gap).2.1
  have j := judge d m known intended
  exact ⟨j,fun h => gap (h j)⟩

theorem aDistantBelief (believes mistaken agreed enough : X → Prop)
    (d : X) (holds : believes d) (error : mistaken d) (alone : ¬agreed d)
    (immediate : X → Prop) (certain : ∀ e, immediate e → ¬mistaken e)
    (limit : ∀ e, mistaken e → ¬agreed e → ¬enough e) :
    ¬immediate d ∧ ¬∀ e, believes e → enough e :=
  ⟨fun h => certain d h error,fun h => limit d error alone (h d holds)⟩

theorem atALucidInterval {T : Type} (execute sensitive : T → Prop)
    (purpose : ∀ s, execute s → sensitive s) (t : T) (insufficient : ¬sensitive t) :
    ¬execute t :=
  fun h => insufficient (purpose t h)

theorem whatCouldBeAvoided (verified voluntary illness : X → Prop)
    (rather : X → X → Prop) (d n : X)
    (drunk : verified d) (sleep : verified n) (choice : voluntary d) (disease : illness n)
    (judgment : ∀ x y, verified x → verified y → voluntary x → illness y → rather x y) :
    ∃ x y, verified x ∧ verified y ∧ rather x y :=
  ⟨d,n,drunk,sleep,judgment d n drunk sleep choice disease⟩

-- II.27 §§9, 16, 22. Here the report really informs the subject about d.
-- The conclusion concerns the illness case, not a future judgment.
theorem learntWithoutRecollection {reports physical moral : Prop}
    (prove : reports → physical ∧ moral) (trusted : reports)
    (verified deliberate responsible memory learnt unknown : X → Prop)
    (d : X) (gap : ¬memory d) (known : verified d) (intended : deliberate d)
    (judge : ∀ e, moral → verified e → deliberate e → responsible e)
    (told : learnt d) (informed : ∀ e, learnt e → ¬unknown e) :
    ¬∀ e, responsible e → ¬unknown e → memory e := by
  obtain ⟨_,noRecall⟩ :=
    testimonyToAnAct prove trusted gap verified deliberate responsible d known intended judge
  exact fun h => noRecall (fun j => h d j (informed d told))

-- II.27 §22. X indexes imputations of past wickedness. S ranges over
-- the other created spirits. The judge's knowledge belongs to the fiction.
theorem judgmentAgainstWhatIsKnown {S : Type}
    (believes trueOf knowsContrary mayCondemn : X → Prop)
    (placed appears : S → X → Prop) (p : X)
    (fiction : believes p ∧ (∀ s, placed s p → appears s p) ∧
      ¬trueOf p ∧ knowsContrary p) :
    (¬∀ q, believes q → (∀ s, placed s q → appears s q) → trueOf q) ∧
    ((∀ q, believes q → (∀ s, placed s q → appears s q) → mayCondemn q) →
      ∃ q, ¬trueOf q ∧ knowsContrary q ∧ mayCondemn q) := by
  obtain ⟨self,others,wrong,known⟩ := fiction
  exact ⟨fun h => wrong (h p self others),
    fun h => ⟨p,wrong,known,h p self others⟩⟩

theorem ordinaryPunishment {memory traces others penalty : Prop}
    (limit : (¬(memory ∨ traces ∨ others)) → ¬penalty)
    (given : penalty) (forgotten : ¬memory) : traces ∨ others :=
  Classical.byContradiction fun n => limit (fun h => h.elim forgotten n) given

-- u ranges over possible ways the earlier deed could become known.
-- The witness makes no assertion of actual recollection or transmigration.
theorem aFormerLifeMadeKnown {Case : Type} (trace report : Case → Prop)
    {memory penalty sameSoul : Prop}
    (limit : ¬(memory ∨ (∃ u, trace u) ∨ (∃ u, report u)) → ¬penalty)
    (given : penalty) (forgotten : ¬memory) (retained : sameSoul)
    (person knows capable : Case → Prop)
    (recognize : ∀ u, sameSoul → trace u ∨ report u → person u)
    (identity : ∀ u, person u → knows u) (bearing : ∀ u, knows u → capable u) :
    ∃ u, (trace u ∨ report u) ∧ person u ∧ knows u ∧ capable u := by
  have source := ordinaryPunishment limit given forgotten
  have possible : ∃ u, trace u ∨ report u := by
    rcases source with ⟨u,h⟩ | ⟨u,h⟩
    · exact ⟨u,.inl h⟩
    · exact ⟨u,.inr h⟩
  obtain ⟨u,h⟩ := possible
  have m := recognize u retained h
  exact ⟨u,h,m,knownAsOneself (identity u) (bearing u) m⟩

-- §§71–72. The indices are successive partial alterations. The overlap
-- of neighbouring stages gives no fixed organ for all subsequent stages.
structure Changes (B O : Type) where
  organ : B → Nat → O → Prop
  wholeLoss : B → Nat → Prop
  forsaken : B → Nat → Prop
  gradual : ∀ b n, ¬wholeLoss b n
  test : ∀ b n, (∀ r, organ b n r → ¬organ b (n+1) r) → wholeLoss b n
  separation : ∀ b n, forsaken b n → wholeLoss b n

theorem overlapOfOrgans {B O : Type} (c : Changes B O) (b : B) (n : Nat) :
    (∃ r, c.organ b n r ∧ c.organ b (n+1) r) ∧ ¬c.forsaken b n := by
  refine ⟨?_,fun split => c.gradual b n (c.separation b n split)⟩
  apply Classical.byContradiction
  intro none
  exact c.gradual b n (c.test b n fun r l h => none ⟨r,l,h⟩)

theorem passingToAnotherBody {B O : Type} (c : Changes B O) (b : B)
    (passage : Nat → Prop) (abandons : ∀ n, passage n →
      ¬∃ o, c.organ b n o ∧ c.organ b (n+1) o) :
    ∀ n, ¬passage n :=
  fun n h => abandons n h (overlapOfOrgans c b n).1

theorem oneDepartingPart {O : Type} (material : Nat → O → Prop) (n : Nat)
    (lost : ∃ r, material n r ∧ ¬material (n+1) r) :
    ¬ (∀ r, material n r → material (n+1) r) ∧ material n ≠ material (n+1) := by
  obtain ⟨r,p,gone⟩ := lost
  exact ⟨fun retained => gone (retained r p),fun e => gone (e ▸ p)⟩

theorem partsInFlux {B O : Type} (c : Changes B O) (b : B)
    (material : B → Nat → O → Prop) (n : Nat)
    (lost : ∃ r, material b n r ∧ ¬material b (n+1) r)
    (added : ∃ r, ¬material b n r ∧ material b (n+1) r) :
    material b n ≠ material b (n+1) ∧
    (∃ r s, r ≠ s ∧ material b n r ∧ material b (n+1) s) ∧
    ∃ r, c.organ b n r ∧ c.organ b (n+1) r := by
  have different := (oneDepartingPart (material b) n lost).2
  obtain ⟨r,has,_⟩ := lost
  obtain ⟨s,new,arrived⟩ := added
  exact ⟨different,⟨r,s,fun h => new (h ▸ has),has,arrived⟩,
    (overlapOfOrgans c b n).1⟩

theorem partsAndSelf {O : Type} (material : Nat → O → Prop) (n : Nat)
    {same composite : Prop} (lost : composite → ∃ r, material n r ∧ ¬material (n+1) r)
    (kept : same)
    (whole : same → composite → ∀ r, material n r → material (n+1) r) : ¬composite := by
  exact fun c => (oneDepartingPart material n (lost c)).1 (whole kept c)

theorem fingerAndBody {O : Type} (material : Nat → O → Prop) (n : Nat)
    {same composite : Prop} (lost : composite → ∃ r, material n r ∧ ¬material (n+1) r)
    (kept : same)
    (whole : same → composite → ∀ r, material n r → material (n+1) r)
    (f : O) (mine partOfBody partOfSelf : O → Prop)
    (belongs : mine f) (member : partOfBody f) (shares : partOfSelf f → composite) :
    mine f ∧ partOfBody f ∧ ¬partOfSelf f :=
  ⟨belongs,member,fun p => partsAndSelf material n lost kept whole (shares p)⟩

theorem theSameSelfInReflection {O : Type} (owner : Nat → X) (close : Nat → Prop)
    (immediate : ∀ k, close k → owner (k+1) = owner k)
    (n : Nat) (chain : ∀ k, k < n → close k) (here : close n)
    (material : Nat → O → Prop) {composite : Prop}
    (lost : composite → ∃ r, material n r ∧ ¬material (n+1) r)
    (whole : owner (n+1) = owner n → composite → ∀ r, material n r → material (n+1) r)
    (f : O) (mine partOfBody partOfSelf : X → Nat → O → Prop)
    (belongs : mine (owner n) n f) (member : partOfBody (owner n) n f)
    (shares : partOfSelf (owner n) n f → composite) :
    mine (owner 0) n f ∧ partOfBody (owner 0) n f ∧ ¬partOfSelf (owner 0) n f := by
  have current := fingerAndBody material n lost (immediate n here) whole f
    (mine (owner n) n) (partOfBody (owner n) n) (partOfSelf (owner n) n)
    belongs member shares
  have same := successiveActsOfReflection owner close immediate n chain
  exact same ▸ current

theorem organismsInChange {B O : Type} (g : Grounds G) (wholeHasGround : ∃ z, g.ultimate z)
    (c : Choice g W) (a : Accommodation c X) (d : Created X K)
    (here : ∀ z w, c.makes z w → HasComposite a d w)
    (o : Organism a B) (q : Changes B O) :
    ∃ z w b, Realized c z w ∧ FromWithin d (o.lead b) ∧
    ∀ k n, ∃ r s, LivingDepth o.within b k r ∧ o.within s r ∧
      o.lead s ≠ o.lead r ∧ ¬q.forsaken s n ∧
      ∃ i, q.organ s n i ∧ q.organ s (n+1) i := by
  obtain ⟨z,w,b,best,inner,levels⟩ := subordinateLives g wholeHasGround c a d here o
  refine ⟨z,w,b,best,inner,?_⟩
  intro k n
  obtain ⟨r,s,path,member,_,_,ne,_⟩ := levels k
  have step := overlapOfOrgans q s n
  exact ⟨r,s,path,member,ne,step.2,step.1⟩

theorem survivalOfTheAnimal {B O : Type} (q : Changes B O) (b : B) (n : Nat)
    (preformed begins ends : Prop) (prior : preformed)
    (growth : preformed → ¬begins) (order : ¬begins → ¬ends) :
    ¬begins ∧ ¬ends ∧ ¬q.forsaken b n :=
  ⟨growth prior,order (growth prior),(overlapOfOrgans q b n).2⟩

-- Each finite observation index is covered. Time itself may be continuous.
theorem conformity {S B : Type} (g : Grounds G) (wholeHasGround : ∃ z, g.ultimate z)
    (c : Choice g W) (a : Accommodation c X)
    (soul : Nat → S) (body : Nat → B)
    (ends : S → S) (motions : B → B) (agree : W → S → B → Prop)
    (mental : ∀ n, soul (n+1) = ends (soul n))
    (physical : ∀ n, body (n+1) = motions (body n))
    (first : ∀ z w, c.makes z w → Mirrors a w → agree w (soul 0) (body 0))
    (harmony : ∀ z w, c.makes z w → ∀ s b, agree w s b → agree w (ends s) (motions b)) :
    ∃ z w, Realized c z w ∧ ∀ n, agree w (soul n) (body n) := by
  obtain ⟨z,w,best,mirror⟩ := mirrorsInTheChosenWorld g wholeHasGround c a
  have made := best.2.2.1
  exact ⟨z,w,best,concordantPaths soul body ends motions (agree w)
    mental physical (first z w made mirror) (harmony z w made)⟩

-- §§83–86. The capacities ascribed to spirits concern a particular creation.
-- Discours §§8,13. The scope here is predicates truly said of one subject.
structure Notion (F : Type) where
  holds : F → Prop
  explicitIn : F → Prop
  virtualIn : F → Prop
  whenImplicit : ∀ p, holds p → ¬explicitIn p → virtualIn p

def Contains (n : Notion F) (p : F) := n.explicitIn p ∨ n.virtualIn p

theorem truePredicate (n : Notion F) : ∀ p, n.holds p → Contains n p := by
  intro p h
  by_cases e : n.explicitIn p
  · exact .inl e
  · exact .inr (n.whenImplicit p h e)

theorem individualNotion (n : Notion F) (king : F → Prop)
    (incomplete : ∃ p, n.holds p ∧ ¬king p) :
    ∃ p, n.holds p ∧ Contains n p ∧ ¬king p := by
  obtain ⟨p,h,no⟩ := incomplete
  exact ⟨p,h,truePredicate n p h,no⟩

-- Monadology §9 supplies an intrinsic difference. Identify a true
-- predicate in the corresponding complete notion, in either direction.
theorem intrinsicDifference (n : X → Notion F) (internal : F → Prop)
    (difference : ∀ x y, x ≠ y → ∃ p, internal p ∧ ¬((n x).holds p ↔ (n y).holds p))
    (x y : X) (distinct : x ≠ y) :
    ∃ p, internal p ∧
      (((n x).holds p ∧ Contains (n x) p ∧ ¬(n y).holds p) ∨
       ((n y).holds p ∧ Contains (n y) p ∧ ¬(n x).holds p)) := by
  obtain ⟨p,h,d⟩ := difference x y distinct
  refine ⟨p,h,?_⟩
  by_cases a : (n x).holds p
  · exact .inl ⟨a,truePredicate _ p a,fun b => d ⟨fun _ => b,fun _ => a⟩⟩
  · have b : (n y).holds p := Classical.byContradiction fun nb =>
      d ⟨fun t => (a t).elim,fun t => (nb t).elim⟩
    exact .inr ⟨b,truePredicate _ p b,a⟩

theorem caesar (n : Notion F) (p : F) (event : n.holds p)
    (presupposes certain opposite necessary : Prop)
    (series : Contains n p → presupposes)
    (decrees : presupposes → certain ∧ opposite)
    (absolute : necessary → ¬opposite) :
    Contains n p ∧ certain ∧ opposite ∧ ¬necessary := by
  have member := truePredicate n p event
  obtain ⟨yes,possible⟩ := decrees (series member)
  exact ⟨member,yes,possible,fun must => absolute must possible⟩

-- The comparison quantifies over possible plans, as in Monadologie §53.
theorem lesserPlan (g : Grounds G) (wholeHasGround : ∃ z, g.ultimate z)
    (c : Choice g W) :
    ∃ z w, Realized c z w ∧ ∀ v, ¬c.atLeast v w → v ≠ w ∧ ¬c.chosen z v := by
  obtain ⟨z,w,best⟩ := actualOptimum g wholeHasGround c
  refine ⟨z,w,best,?_⟩
  intro v less
  constructor
  · rintro rfl
    exact less (best.2.2.2 v)
  · exact fun h => less (c.wisdom z v best.1 best.2.1 h w)

theorem presentThoughtOfAPastAct (n : Notion F)
    (believes agreed enough immediate : F → Prop) (thinking : F → F)
    (d : F) (holds : believes d) (error : ¬n.holds d) (alone : ¬agreed d)
    (certain : ∀ e, immediate e → n.holds e)
    (limit : ∀ e, ¬n.holds e → ¬agreed e → ¬enough e)
    (present : immediate (thinking d)) :
    thinking d ≠ d ∧ n.holds (thinking d) ∧ Contains n (thinking d) ∧
      ¬∀ e, believes e → enough e := by
  obtain ⟨remote,unsupported⟩ := aDistantBelief believes (fun e => ¬n.holds e)
    agreed enough d holds error alone immediate (fun e h n => n (certain e h)) limit
  have thought := certain (thinking d) present
  exact ⟨fun eq => remote (eq ▸ present),thought,truePredicate n _ thought,unsupported⟩

theorem dayAndNight (body conscious person : X → X → Prop)
    (criterion : ∀ x y, person x y ↔ conscious x y)
    (d n a b : X) (same : body d n) (separate : ¬conscious d n)
    (two : ¬body a b) (one : conscious a b) :
    (body d n ∧ ¬person d n) ∧ (¬body a b ∧ person a b) :=
  ⟨⟨same,fun h => separate ((criterion d n).mp h)⟩,two,(criterion a b).mpr one⟩

theorem anExchangeOfAppearances {changed inward outward conflict moral : Prop}
    (extraordinary : changed) (transfer : inward) (clash : inward → ¬outward → conflict)
    (coherent : ¬conflict) (follow : changed → inward → outward → moral) :
    outward ∧ moral := by
  have others := Classical.byContradiction fun n => coherent (clash transfer n)
  exact ⟨others,follow extraordinary transfer others⟩

theorem whatWouldBeMiraculous {inward traces split miracle : Prop}
    (remain : traces) (separate : inward → traces → split)
    (extraordinary : split → miracle) :
    inward → miracle :=
  fun h => extraordinary (separate h remain)

-- p describes the exchange of apperceptions in the supposition of §23.
-- Discours §16 restricts prediction of miracles by created reason.
theorem anExchangeInTheIndividualNotion (n : Notion F) (p : F)
    {changed outward conflict moral traces split miracle : Prop}
    (change : changed) (transfer : n.holds p)
    (clash : n.holds p → ¬outward → conflict)
    (coherent : ¬conflict) (follow : changed → n.holds p → outward → moral)
    (remain : traces) (separate : n.holds p → traces → split)
    (extraordinary : split → miracle)
    (foresees : X → F → Prop) (limit : ∀ s, miracle → ¬foresees s p) :
    moral ∧ Contains n p ∧ miracle ∧ ∀ s, ¬foresees s p := by
  have m := (anExchangeOfAppearances change transfer clash coherent follow).2
  have h := whatWouldBeMiraculous remain separate extraordinary transfer
  exact ⟨m,truePredicate n p transfer,h,fun s => limit s h⟩

def DifferIn (n : X → Notion F) (x y : X) (p : F) :=
  (n x).holds p ∧ Contains (n x) p ∧ ¬(n y).holds p

theorem twoGlobes (n : X → Notion F) (internal visible : F → Prop)
    (difference : ∀ a b, a ≠ b → ∃ p, internal p ∧ ¬((n a).holds p ↔ (n b).holds p))
    (x y : X) (distinct : x ≠ y) (same : ∀ p, visible p → ((n x).holds p ↔ (n y).holds p)) :
    ∃ p, internal p ∧ ¬visible p ∧ (DifferIn n x y p ∨ DifferIn n y x p) := by
  obtain ⟨p,i,h⟩ := intrinsicDifference n internal difference x y distinct
  refine ⟨p,i,fun v => ?_,h⟩
  exact h.elim (fun l => l.2.2 ((same p v).mp l.1)) (fun r => r.2.2 ((same p v).mpr r.1))

theorem differenceInTime {T : Type} (n : X → Notion F) (internal visible : F → Prop)
    (difference : ∀ a b, a ≠ b → ∃ p, internal p ∧ ¬((n a).holds p ↔ (n b).holds p))
    (x y : X) (distinct : x ≠ y) (same : ∀ p, visible p → ((n x).holds p ↔ (n y).holds p))
    (similar : T → Prop)
    (unfold : (∃ p, internal p ∧ ¬visible p ∧ (DifferIn n x y p ∨ DifferIn n y x p)) →
      ∃ t, ¬similar t) :
    ¬∀ t, similar t := by
  obtain ⟨t,h⟩ := unfold (twoGlobes n internal visible difference x y distinct same)
  exact fun all => h (all t)

-- Système nouveau §§14–15. Each series is ordered by its own law;
-- its correspondence at each observation is the extra claim of §14.
theorem regulatedAppearance {S B : Type} (g : Grounds G) (wholeHasGround : ∃ z, g.ultimate z)
    (c : Choice g W) (a : Accommodation c X)
    (soul : Nat → S) (body : Nat → B)
    (ends : S → S) (motions : B → B) (agree : W → S → B → Prop)
    (mental : ∀ n, soul (n+1) = ends (soul n))
    (physical : ∀ n, body (n+1) = motions (body n))
    (first : ∀ z w, c.makes z w → Mirrors a w → agree w (soul 0) (body 0))
    (harmony : ∀ z w, c.makes z w → ∀ s b, agree w s b → agree w (ends s) (motions b))
    (wills : S → Prop) (ready : B → Prop)
    (organism : ∀ w s b, agree w s b → wills s → ready b) :
    ∃ z w, Realized c z w ∧ ∀ n, wills (soul n) → agree w (soul n) (body n) ∧ ready (body n) := by
  obtain ⟨z,w,best,accord⟩ := conformity g wholeHasGround c a soul body ends motions
    agree mental physical first harmony
  refine ⟨z,w,best,?_⟩
  exact fun n wants => ⟨accord n,organism _ _ _ (accord n) wants⟩

-- Discours §17. Use lifting ability to calibrate the two falls.
theorem liftAndForce (lift : Nat → Nat → Nat)
    (returns : ∀ m v, lift m v = m*(v*v)) :
    lift 1 2 = lift 4 1 ∧ (1*2 : Nat) ≠ 4*1 ∧
      ¬∃ measure : Nat → Nat, ∀ m v, measure (lift m v) = m*v := by
  have equal : lift 1 2 = lift 4 1 := by
    rw [returns,returns]
  have ne := equalLiftUnequalMotion.2
  refine ⟨equal,ne,?_⟩
  rintro ⟨measure,rule⟩
  exact ne ((rule 1 2).symm.trans ((congrArg measure equal).trans (rule 4 1)))

theorem forceInCollision (a b v y x z : Int) (relative : v-y = z-x)
    (progress : a*v+b*y = a*x+b*z) :
    a*(v*v) + b*(y*y) = a*(x*x) + b*(z*z) := by
  have squares (r s : Int) : (r-s)*(r+s) = r*r-s*s := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm s r]
    omega
  have sums : v+x = z+y := by omega
  have diff : a*(v-x) = b*(z-y) := by
    rw [Int.mul_sub, Int.mul_sub]
    omega
  have prod : a*(v-x)*(v+x) = b*(z-y)*(z+y) := by rw [diff,sums]
  rw [Int.mul_assoc, Int.mul_assoc b, squares, squares, Int.mul_sub, Int.mul_sub] at prod
  omega

theorem rebound :
    (2 : Int)*(9*9) + 1*((-6)*(-6)) = 2*((-1)*(-1)) + 1*(14*14) ∧
    (2 : Int)*9 + 1*6 ≠ 2*1 + 1*14 :=
  ⟨forceInCollision 2 1 9 (-6) (-1) 14 (by decide) (by decide),by decide⟩

-- u and r are speeds at the two ends of a transition. Passage through
-- intermediate speeds is required, without assuming equal time intervals.
theorem hardGlobes {V : Type} (rest v x z : V)
    (force : V → V → Nat) (initial : force v rest ≠ force rest rest)
    (preserve : force v rest = force x z)
    (passes : V → V → Prop) (continuity : ∀ u r, u ≠ r → passes u r)
    (cannotCross : z = rest → x ≠ rest → x ≠ v) :
    (x ≠ rest ∨ z ≠ rest) ∧
    ¬(¬passes rest z ∧ ¬passes v x) := by
  constructor
  · by_cases hx : x = rest
    · exact .inr fun hz => initial (by rw [preserve,hx,hz])
    · exact .inl hx
  · rintro ⟨sudden,reverse⟩
    by_cases hz : z = rest
    · have rebounding : x ≠ rest := fun hx => initial (by rw [preserve,hx,hz])
      exact reverse (continuity v x (cannotCross hz rebounding).symm)
    · exact sudden (continuity rest z (Ne.symm hz))

-- Essay de dynamique. Constant motion, lengths and speeds in fixed
-- common units. Time times the action equals mass times distance squared.
def formalEffect (m s : Nat) := m*s
def action (m s v : Nat) := formalEffect m s * v

theorem actionAndTime (m s v t : Nat) (uniform : s = v*t) :
    action m s v = m*(v*v)*t ∧ action m s v*t = m*(s*s) := by
  constructor
  · unfold action formalEffect
    rw [uniform,Nat.mul_assoc m,Nat.mul_assoc v t v,Nat.mul_comm t v]
    simp only [Nat.mul_assoc]
  · unfold action formalEffect
    rw [Nat.mul_assoc (m*s) v t,←uniform,Nat.mul_assoc]

theorem sameLoad (m s v w t u : Nat)
    (first : s = v*t) (second : s = w*u) :
    action m s v * t = action m s w * u := by
  rw [(actionAndTime m s v t first).2,(actionAndTime m s w u second).2]

theorem hundredPounds :
    action 100 2 2 = 2 * action 100 2 1 := by
  have h := sameLoad 100 2 2 1 1 2 rfl rfl
  rw [Nat.mul_one,Nat.mul_comm _ 2] at h
  exact h

theorem actionAndLift (lift : Nat → Nat → Nat)
    (returns : ∀ m v, lift m v = m*(v*v)) (t : Nat) :
    action 1 (2*t) 2 = action 4 (1*t) 1 ∧
      ¬∃ measure : Nat → Nat, ∀ m v, measure (action m (v*t) v) = m*v := by
  obtain ⟨equal,ne,_⟩ := liftAndForce lift returns
  have same : action 1 (2*t) 2 = action 4 (1*t) 1 := by
    have force := ((returns 1 2).symm.trans equal).trans (returns 4 1)
    exact ((actionAndTime 1 _ 2 t rfl).1.trans (congrArg (fun f => f*t) force)).trans
      (actionAndTime 4 _ 1 t rfl).1.symm
  refine ⟨same,?_⟩
  rintro ⟨measure,rule⟩
  exact ne ((rule 1 2).symm.trans ((congrArg measure same).trans (rule 4 1)))

theorem forceAndInterval (f g t : Nat) (positive : 0 < t) : f*t = g*t ↔ f = g :=
  ⟨Nat.eq_of_mul_eq_mul_right positive,fun h => h ▸ rfl⟩

theorem motionWithoutJumps {V : Type} (rest v x z : V)
    (force : V → V → Nat) (initial : force v rest ≠ force rest rest)
    (t : Nat) (positive : 0 < t) (preserve : force v rest*t = force x z*t)
    (passes : V → V → Prop) (continuity : ∀ u r, u ≠ r → passes u r)
    (cannotCross : z = rest → x ≠ rest → x ≠ v) :
    (x ≠ rest ∨ z ≠ rest) ∧ (passes rest z ∨ passes v x) := by
  obtain ⟨one,both⟩ := hardGlobes rest v x z force initial
    ((forceAndInterval _ _ t positive).mp preserve) passes continuity cannotCross
  refine ⟨one,?_⟩
  by_cases h : passes rest z
  · exact .inl h
  · exact .inr (Classical.byContradiction fun n => both ⟨h,n⟩)

-- Signed products give the same action when direction is reversed.
theorem actionOfThePair (a b v y x z : Int) (t : Nat) (relative : v-y = z-x)
    (progress : a*v+b*y = a*x+b*z) :
    a*(v*v)*t + b*(y*y)*t = a*(x*x)*t + b*(z*z)*t := by
  rw [←Int.add_mul,←Int.add_mul,forceInCollision a b v y x z relative progress]

theorem equalTimesForCE (t : Nat) :
    action 2 (9*t) 9 + action 1 (6*t) 6 =
      action 2 (1*t) 1 + action 1 (14*t) 14 := by
  have total : 2*(9*9)+1*(6*6) = (2*(1*1) + 1*(14*14) : Nat) :=
    congrArg Int.toNat rebound.1
  have combine {a b c d : Nat} (x : a = b) (y : c = d) : a+c = b+d := by rw [x,y]
  have early := combine (actionAndTime 2 _ 9 t rfl).1 (actionAndTime 1 _ 6 t rfl).1
  have late := combine (actionAndTime 2 _ 1 t rfl).1 (actionAndTime 1 _ 14 t rfl).1
  exact early.trans ((Nat.add_mul _ _ t).symm.trans
    ((congrArg (fun f => f*t) total).trans ((Nat.add_mul _ _ t).trans late.symm)))

-- Essay de dynamique, absorption in soft bodies. Effects accounted
-- for by the small parts are excluded from the motion of the masses.
theorem absorbedForce (a b v y x z loss : Int)
    (balance : a*(v*v) + b*(y*y) = a*(x*x) + b*(z*z) + loss)
    (absorbed : 0 < loss) (progress : a*v+b*y = a*x+b*z) :
    a*(x*x) + b*(z*z) < a*(v*v) + b*(y*y) ∧ v-y ≠ z-x := by
  refine ⟨by omega,fun rel => ?_⟩
  have same := forceInCollision a b v y x z rel progress
  omega

theorem commonSpeed (a b v y c : Int) (progress : a*v+b*y = a*c+b*c) :
    (a+b)*c = a*v+b*y ∧ (0 < a+b → ∀ d, a*v+b*y = a*d+b*d → d = c) := by
  rw [←Int.add_mul] at progress
  refine ⟨progress.symm,?_⟩
  intro mass d eq
  rw [←Int.add_mul] at eq
  exact Int.eq_of_mul_eq_mul_left (by omega : a+b ≠ 0) (eq.symm.trans progress)

theorem aroundCenter (a v c : Int) :
    a*((v-c)*(v-c)) = a*(v*v) - (a*v)*c - (a*v)*c + (a*c)*c := by
  rw [Int.sub_mul,Int.mul_sub v,Int.mul_sub c,Int.mul_comm c v,
    Int.mul_sub,Int.mul_sub,Int.mul_sub,Int.mul_assoc a v,Int.mul_assoc a c]
  omega

theorem lossInClay (a b v y c : Int)
    (progress : a*v+b*y = a*c+b*c) :
    a*(v*v)+b*(y*y) = (a*c+b*c)*c + (a*((v-c)*(v-c)) + b*((y-c)*(y-c))) := by
  have h := congrArg (fun s => s*c) (commonSpeed a b v y c progress).1
  dsimp at h
  rw [Int.add_mul,Int.add_mul,Int.add_mul] at h
  rw [aroundCenter,aroundCenter,Int.add_mul]
  omega

theorem squareOfDeviation (a v c : Int) (mass : 0 < a) :
    0 ≤ a*((v-c)*(v-c)) ∧ (v ≠ c → 0 < a*((v-c)*(v-c))) := by
  have pos : v ≠ c → 0 < a*((v-c)*(v-c)) := by
    intro ne
    apply Int.mul_pos mass
    by_cases h : v > c
    · exact Int.mul_pos (by omega) (by omega)
    · have p : 0 < -(v-c) := by omega
      have sq := Int.mul_pos p p
      rwa [Int.neg_mul_neg] at sq
  refine ⟨?_,pos⟩
  by_cases e : v = c
  · simp [e]
  · have := pos e
    omega

theorem clayTogether (a b v y c : Int) (ma : 0 < a) (mb : 0 < b)
    (approach : y < v) (progress : a*v+b*y = a*c+b*c) :
    let loss := a*((v-c)*(v-c)) + b*((y-c)*(y-c))
    0 < loss ∧ a*(v*v)+b*(y*y) = a*(c*c)+b*(c*c)+loss ∧
      a*(c*c)+b*(c*c) < a*(v*v)+b*(y*y) ∧ v-y ≠ c-c := by
  intro loss
  have eq := lossInClay a b v y c progress
  rw [Int.add_mul,Int.mul_assoc a c,Int.mul_assoc b c] at eq
  obtain ⟨u,q⟩ := squareOfDeviation a v c ma
  obtain ⟨w,r⟩ := squareOfDeviation b y c mb
  have h : 0 < loss := by
    change 0 < a*((v-c)*(v-c)) + b*((y-c)*(y-c))
    by_cases e : v = c
    · have := r (by omega)
      omega
    · have := q e
      omega
  exact ⟨h,eq,absorbedForce a b v y c c loss eq h progress⟩

theorem hiddenAction (a b v y c : Int) (ma : 0 < a) (mb : 0 < b)
    (approach : y < v) (progress : a*v+b*y = a*c+b*c) (t : Nat) (duration : 0 < t) :
    ∃ l : Int, 0 < l*t ∧
      a*(v*v)*t+b*(y*y)*t = a*(c*c)*t+b*(c*c)*t+l*t := by
  obtain ⟨h,eq,_⟩ := clayTogether a b v y c ma mb approach progress
  refine ⟨_,Int.mul_pos h (by omega : (0:Int) < t),?_⟩
  rw [←Int.add_mul,eq,Int.add_mul,Int.add_mul]

theorem measuredSeparation (a b v y x z s : Int) (progress : a*v+b*y = a*x+b*z)
    (measured : z-x = s) :
    (a+b)*x = a*v+b*y-b*s ∧ (a+b)*z = a*v+b*y+a*s := by
  subst s
  rw [Int.add_mul,Int.add_mul,Int.mul_sub,Int.mul_sub]
  omega

theorem predictionForWood (a b v y s : Int) (ma : 0 < a) (mb : 0 < b)
    (x z u w : Int)
    (first : a*v+b*y = a*x+b*z) (gap : z-x = s)
    (second : a*v+b*y = a*u+b*w) (again : w-u = s) :
    x = u ∧ z = w := by
  obtain ⟨k,h⟩ := measuredSeparation a b v y x z s first gap
  obtain ⟨k',h'⟩ := measuredSeparation a b v y u w s second again
  have mass : a+b ≠ 0 := by omega
  exact ⟨Int.eq_of_mul_eq_mul_left mass (k.trans k'.symm),
    Int.eq_of_mul_eq_mul_left mass (h.trans h'.symm)⟩

theorem differenceOfForces (a b v y x z : Int)
    (progress : a*v+b*y = a*x+b*z) :
    a*(v*v)+b*(y*y) = a*(x*x)+b*(z*z) + a*(v-x)*((v-y)-(z-x)) := by
  have squares (r s : Int) : (r-s)*(r+s) = r*r-s*s := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm s r]
    omega
  have exchange : a*(v-x) = b*(z-y) := by
    rw [Int.mul_sub,Int.mul_sub]
    omega
  have split : (v-y)-(z-x) = (v+x)-(z+y) := by omega
  rw [split,Int.mul_sub,exchange,←exchange]
  rw [show a*(v-x)*(z+y) = b*(z-y)*(z+y) by rw [exchange],
    Int.mul_assoc a, Int.mul_assoc b, squares, squares, Int.mul_sub, Int.mul_sub]
  omega

theorem partlyElastic (a b v y x z : Int) (ma : 0 < a) (mb : 0 < b)
    (progress : a*v+b*y = a*x+b*z) (apart : 0 < z-x) (weaker : z-x < v-y) :
    x < v ∧ y < z ∧ 0 < a*(v-x)*((v-y)-(z-x)) ∧
      a*(x*x)+b*(z*z) < a*(v*v)+b*(y*y) ∧ v-y ≠ z-x := by
  have h := measuredSeparation a b v y x z (z-x) progress rfl
  have l : 0 < (a+b)*(v-x) := by
    have k := Int.mul_pos mb (show 0 < (v-y)+(z-x) by omega)
    rw [Int.mul_add,Int.mul_sub] at k
    rw [Int.mul_sub,Int.add_mul a b v]
    omega
  have mass : 0 < a+b := by omega
  have less : x < v := by
    apply Classical.byContradiction
    intro h'
    have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt mass) (show v-x ≤ 0 by omega)
    omega
  have other : y < z := by
    have k := Int.mul_pos ma (show 0 < (v-y)+(z-x) by omega)
    rw [Int.mul_add,Int.mul_sub] at k
    have l' : 0 < (a+b)*(z-y) := by
      rw [Int.mul_sub,Int.add_mul a b y]
      omega
    apply Classical.byContradiction
    intro h'
    have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt mass) (show z-y ≤ 0 by omega)
    omega
  have abs := Int.mul_pos (Int.mul_pos ma (show 0 < v-x by omega)) (show 0 < (v-y)-(z-x) by omega)
  exact ⟨less,other,abs,absorbedForce a b v y x z _ (differenceOfForces a b v y x z progress) abs progress⟩

theorem energyOfTheParts (a b v y x z : Int) (ma : 0 < a) (mb : 0 < b)
    (progress : a*v+b*y = a*x+b*z) (apart : 0 < z-x) (weaker : z-x < v-y)
    (loss t : Int) (given : loss = a*(v-x)*((v-y)-(z-x))) (positive : 0 < t) :
    0 < loss*t ∧ (a*(v*v)+b*(y*y))*t = (a*(x*x)+b*(z*z))*t + loss*t := by
  subst loss
  have h := (partlyElastic a b v y x z ma mb progress apart weaker).2.2.1
  refine ⟨Int.mul_pos h positive,?_⟩
  rw [differenceOfForces a b v y x z progress,Int.add_mul]

-- An isolated elastic encounter is a special case of the bodily history.
theorem preparedMotion {S B : Type} (g : Grounds G) (wholeHasGround : ∃ z, g.ultimate z)
    (c : Choice g W) (a : Accommodation c X)
    (soul : Nat → S) (body : Nat → B)
    (ends : S → S) (motions : B → B) (agree : W → S → B → Prop)
    (mental : ∀ n, soul (n+1) = ends (soul n))
    (physical : ∀ n, body (n+1) = motions (body n))
    (first : ∀ z w, c.makes z w → Mirrors a w → agree w (soul 0) (body 0))
    (harmony : ∀ z w, c.makes z w → ∀ s b, agree w s b → agree w (ends s) (motions b))
    (wills : S → Prop) (ready : B → Prop)
    (organism : ∀ w s b, agree w s b → wills s → ready b)
    (encounter : B → Prop) (u t : B → Int) (mass other : Int)
    (relative : ∀ b, encounter b → u b - t b = t (motions b) - u (motions b))
    (progress : ∀ b, encounter b → mass*u b + other*t b =
      mass*u (motions b) + other*t (motions b)) :
    ∃ z w, Realized c z w ∧ ∀ n, (wills (soul n) → agree w (soul n) (body n) ∧ ready (body n)) ∧
      (encounter (body n) →
      mass*(u (body n)*u (body n)) + other*(t (body n)*t (body n)) =
      mass*(u (body (n+1))*u (body (n+1))) + other*(t (body (n+1))*t (body (n+1)))) := by
  obtain ⟨z,w,best,steps⟩ := regulatedAppearance g wholeHasGround c a
    soul body ends motions agree mental physical first harmony wills ready organism
  refine ⟨z,w,best,?_⟩
  intro n
  refine ⟨steps n,?_⟩
  intro hit
  rw [physical]
  exact forceInCollision _ _ _ _ _ _ (relative _ hit) (progress _ hit)

structure City {g : Grounds G} {c : Choice g W} (a : Accommodation c X) (r : Reflection X) where
  image : G → X → Prop
  canStudy : W → X → Prop
  canImitate : W → X → Prop
  canAssociate : G → X → Prop
  divine : ∀ z w x, c.makes z w → a.belongs w x → r.spirit x →
    image z x ∧ canStudy w x ∧ canImitate w x
  relation : ∀ z w x, image z x → canStudy w x → canImitate w x → canAssociate z x

def Citizen {g : Grounds G} {c : Choice g W} (a : Accommodation c X) (r : Reflection X)
    (w : W) (x : X) := a.belongs w x ∧ r.spirit x

theorem imageOfMaker {g : Grounds G} {c : Choice g W} {a : Accommodation c X}
    {r : Reflection X} (city : City a r) {z : G} {w : W} (made : c.makes z w)
    (x : X) (member : Citizen a r w x) :
    city.image z x ∧ city.canAssociate z x := by
  obtain ⟨im,know,imitate⟩ := city.divine z w x made member.1 member.2
  exact ⟨im,city.relation z w x im know imitate⟩

theorem reflectiveMember {g : Grounds G} {c : Choice g W} {a : Accommodation c X}
    {r : Reflection X} (city : City a r) {z : G} {w : W} (made : c.makes z w)
    (x : X) (here : a.belongs w x) (h : r.knows x) (abs : r.abstracts x) :
    Citizen a r w x ∧ r.self x ∧ r.objects x ∧ city.canAssociate z x := by
  obtain ⟨spirit,self,objects⟩ := subjectsOfReason r x h abs
  have member : Citizen a r w x := ⟨here,spirit⟩
  exact ⟨member,self,objects,(imageOfMaker city made x member).2⟩

theorem spiritsInNature (g : Grounds G) (wholeHasGround : ∃ z, g.ultimate z)
    (c : Choice g W) (a : Accommodation c X)
    (r : Reflection X) (city : City a r) :
    ∃ z w, Realized c z w ∧ ∀ x, Citizen a r w x →
      (∀ y, a.belongs w y → x ≠ y → a.expresses w x y) ∧
      city.image z x ∧ city.canAssociate z x := by
  obtain ⟨z,w,best,mirrors⟩ := mirrorsInTheChosenWorld g wholeHasGround c a
  exact ⟨z,w,best,fun x m => ⟨fun y => mirrors x y m.1,imageOfMaker city best.2.2.1 x m⟩⟩

-- The second harmony in §87 is an additional claim. The witnesses below
-- express occurrence by natural means without assigning an immediate date.
theorem naturalMeans {D T : Type} {g : Grounds G} {c : Choice g W}
    {a : Accommodation c X} {r : Reflection X} (city : City a r)
    {z : G} {w : W} (made : c.makes z w)
    (good bad : X → D → Prop) (due : G → X → D → Prop)
    (natural realized : W → X → D → T → Prop)
    (law : ∀ x d, Citizen a r w x → city.canAssociate z x → good x d ∨ bad x d → due z x d)
    (harmony : ∀ x d, due z x d → ∃ t, natural w x d t ∧ realized w x d t) :
    ∀ x d, Citizen a r w x → good x d ∨ bad x d →
      ∃ t, natural w x d t ∧ realized w x d t := by
  intro x d member act
  exact harmony x d (law x d member (imageOfMaker city made x member).2 act)

-- Discours §12, read with §§34–36 and Monadologie §§83–90.
-- Only the conditional about deeds is at issue.
theorem capacityInTheCity {D T : Type} {g : Grounds G} {c : Choice g W}
    {a : Accommodation c X} {r : Reflection X} (city : City a r)
    {z : G} {w : W} (made : c.makes z w)
    (good bad : X → D → Prop) (due : G → X → D → Prop)
    (natural realized : W → X → D → T → Prop)
    (law : ∀ x d, Citizen a r w x → city.canAssociate z x → good x d ∨ bad x d → due z x d)
    (harmony : ∀ x d, due z x d → ∃ t, natural w x d t ∧ realized w x d t)
    (x : X) (here : a.belongs w x)
    {capable : Prop} (only : capable → r.spirit x)
    (power : capable) :
    Citizen a r w x ∧ city.canAssociate z x ∧
    ∀ d, good x d ∨ bad x d → ∃ t, natural w x d t ∧ realized w x d t := by
  have member : Citizen a r w x := ⟨here,only power⟩
  exact ⟨member,(imageOfMaker city made x member).2,
    fun d => naturalMeans city made good bad due natural realized law harmony x d member⟩

-- The subject actually recognizes a past perception. The sound itself
-- supplies no instance of a good or a bad deed.
theorem theListenerInTheCity {D T : Type} {g : Grounds G} {c : Choice g W}
    {a : Accommodation c X} {r : Reflection X} (city : City a r)
    {z : G} {w : W} (made : c.makes z w)
    (good bad : X → D → Prop) (due : G → X → D → Prop)
    (natural realized : W → X → D → T → Prop)
    (law : ∀ x d, Citizen a r w x → city.canAssociate z x → good x d ∨ bad x d → due z x d)
    (harmony : ∀ x d, due z x d → ∃ t, natural w x d t ∧ realized w x d t)
    (x : X) (here : a.belongs w x)
    {capable : Prop} (only : capable → r.spirit x)
    {I : Type} (hint remember : I → I → Prop)
    (perceives aware : I → Prop) (v u : I)
    (notice : hint v u → remember v u)
    (former : remember v u → perceives v)
    (event : hint v u) (miss : ¬aware v)
    (looksBack moral : I → I → Prop)
    (recognized : remember v u → perceives v → looksBack u v)
    (evidence : looksBack u v → moral u v)
    {knows : Prop} (identity : moral u v → knows) (bearing : knows → capable) :
    ¬aware v ∧ Citizen a r w x ∧ city.canAssociate z x ∧
    ∀ d, good x d ∨ bad x d → ∃ t, natural w x d t ∧ realized w x d t := by
  obtain ⟨_,q,n⟩ := recollectionAndSelf hint remember perceives aware v u notice former
    event miss looksBack moral recognized evidence identity bearing
  exact ⟨n,capacityInTheCity city made good bad due natural realized law harmony x here only q⟩

-- Essais II.27 §9: the earlier life really is learnt from others and
-- the rights retained. A report taken as credible can still be false.
theorem rightsDuringTheGap {D T : Type} {g : Grounds G} {c : Choice g W}
    {a : Accommodation c X} {r : Reflection X} (city : City a r)
    {z : G} {w : W} (made : c.makes z w)
    (good bad : X → D → Prop) (due : G → X → D → Prop)
    (natural realized : W → X → D → T → Prop)
    (law : ∀ x d, Citizen a r w x → city.canAssociate z x → good x d ∨ bad x d → due z x d)
    (harmony : ∀ x d, due z x d → ∃ t, natural w x d t ∧ realized w x d t)
    (x : X) (here : a.belongs w x)
    {capable : Prop} (only : capable → r.spirit x)
    {learned rights physical moral memory knows : Prop}
    (account : (learned ∧ physical) ∧ rights → moral)
    (past : learned ∧ physical) (kept : rights) (gap : ¬memory)
    (identity : moral → knows) (bearing : knows → capable) :
    ¬(capable → memory) ∧ Citizen a r w x ∧ city.canAssociate z x ∧
    ∀ d, good x d ∨ bad x d → ∃ t, natural w x d t ∧ realized w x d t := by
  have fact : (learned ∧ physical) ∧ rights → physical ∧ moral :=
    fun h => ⟨h.1.2,account h⟩
  obtain ⟨_,q,n⟩ := identityAfterIllness fact ⟨past,kept⟩ gap identity bearing
  exact ⟨n,capacityInTheCity city made good bad due natural realized law harmony x here only q⟩

theorem theSamePersonLater {D T : Type} {g : Grounds G} {c : Choice g W}
    {a : Accommodation c X} {r : Reflection X} (city : City a r)
    {z : G} {w : W} (made : c.makes z w)
    (good bad : X → D → Prop) (due : G → X → D → Prop)
    (natural realized : W → X → D → T → Prop)
    (law : ∀ x d, Citizen a r w x → city.canAssociate z x → good x d ∨ bad x d → due z x d)
    (harmony : ∀ x d, due z x d → ∃ t, natural w x d t ∧ realized w x d t)
    (owner : Nat → X) (close : Nat → Prop)
    (immediate : ∀ k, close k → owner (k+1) = owner k)
    (appearance person : Nat → Nat → Prop)
    (joined : ∀ i j, owner i = owner j → appearance i j → person i j)
    (knows capable : Nat → Prop) (identity : ∀ n, person n 0 → knows n)
    (bearing : ∀ n, knows n → capable n)
    (time : Nat → T) (here : a.belongs w (owner 0)) (h : r.knows (owner 0))
    (d : D) (act : good (owner 0) d ∨ bad (owner 0) d) :
    ∃ t, natural w (owner 0) d t ∧ ∀ n, time n = t → (∀ k, k < n → close k) →
      appearance n 0 → person n 0 ∧ capable n ∧ realized w (owner n) d (time n) := by
  have citizen : Citizen a r w (owner 0) := ⟨here,r.rational (owner 0) h⟩
  obtain ⟨t,nat,award⟩ := naturalMeans city made good bad due natural realized law harmony
    (owner 0) d citizen act
  refine ⟨t,nat,?_⟩
  intro n atTime path self
  obtain ⟨eq,same⟩ := appearanceAndTruth owner close immediate n path appearance person joined self
  rw [eq,atTime]
  exact ⟨same,(knownAsOneself (identity n) (bearing n) same).2,award⟩

-- Principes de la nature et de la grâce §§15–18.
theorem loveAndPleasure {g : Grounds G} {c : Choice g W} {a : Accommodation c X}
    {r : Reflection X} (city : City a r) {z : G} {w : W} (made : c.makes z w)
    (x : X) (member : Citizen a r w x) (pure joy : X → G → Prop)
    (perfect : G → Prop) (supreme : perfect z)
    (delight : ∀ y u, pure y u → perfect u → joy y u)
    (loves : pure x z) : city.canAssociate z x ∧ joy x z :=
  ⟨(imageOfMaker city made x member).2,delight x z loves supreme⟩

theorem tranquillity (love trust content peace : Prop)
    (confidence : love → trust) (now : trust → content) (quiet : trust → content → peace) :
    love → trust ∧ content ∧ peace := by
  intro h
  have f := confidence h
  exact ⟨f,now f,quiet f (now f)⟩

theorem progressOfHappiness {Stage : Type} (infinite : Prop) (limitless : infinite)
    (happy complete fulfilled : Stage → Prop) (further : Stage → Stage → Prop)
    (finite : infinite → ∀ s, ¬complete s)
    (full : ∀ s, fulfilled s → complete s)
    (progress : ∀ s, happy s → ∃ t, happy t ∧ further s t) :
    ∀ s, happy s → ¬fulfilled s ∧ ∃ t, happy t ∧ further s t ∧ ¬fulfilled t := by
  have more : ∀ s, ¬fulfilled s := fun s all => finite limitless s (full s all)
  intro s h
  obtain ⟨t,k,later⟩ := progress s h
  exact ⟨more s,t,k,later,more t⟩

theorem contentmentAndFuture {Stage : Type} (infinite : Prop) (limitless : infinite)
    (happy complete fulfilled : Stage → Prop) (further : Stage → Stage → Prop)
    (finite : infinite → ∀ s, ¬complete s)
    (full : ∀ s, fulfilled s → complete s)
    (progress : ∀ s, happy s → ∃ t, happy t ∧ further s t)
    (good love trust content peace : Prop)
    (confidence : love → trust) (now : trust → content) (quiet : trust → content → peace)
    (person : good) (loves : good → love) (future : Stage → Prop)
    (promise : content → ∃ s, future s ∧ happy s) :
    peace ∧ ∃ s, future s ∧ happy s ∧ ¬fulfilled s ∧
      ∃ t, happy t ∧ further s t ∧ ¬fulfilled t := by
  obtain ⟨_,c,q⟩ := tranquillity love trust content peace confidence now quiet (loves person)
  obtain ⟨s,f,h⟩ := promise c
  exact ⟨q,s,f,h,progressOfHappiness infinite limitless happy complete fulfilled further
    finite full progress s h⟩

end Synthesis.Leibniz
