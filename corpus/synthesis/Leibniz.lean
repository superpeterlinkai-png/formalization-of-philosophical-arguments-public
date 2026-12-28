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
  obtain ⟨z,w,best⟩ := actualOptimum g wholeHasGround c
  obtain ⟨u,compound,parts⟩ := here z w best.2.2.1
  obtain ⟨y,part,inner⟩ := innerChange d u compound
  refine ⟨z,w,best,?_,y,parts y inner.1 part,inner⟩
  intro s t hs ht ne
  exact a.mirror w s t (a.order z w best.2.2.1 s t hs ht ne)

-- A finite sequence of observations, not a discrete metaphysics of time.
theorem conformity {S B : Type} (g : Grounds G) (wholeHasGround : ∃ z, g.ultimate z)
    (c : Choice g W) (a : Accommodation c X) (d : Created X K)
    (here : ∀ z w, c.makes z w → HasComposite a d w)
    (soul : Nat → S) (body : Nat → B)
    (ends : S → S) (motions : B → B) (agree : W → S → B → Prop)
    (mental : ∀ n, soul (n+1) = ends (soul n))
    (physical : ∀ n, body (n+1) = motions (body n))
    (first : ∀ z w, c.makes z w → Mirrors a w → agree w (soul 0) (body 0))
    (harmony : ∀ z w, c.makes z w → ∀ s b, agree w s b → agree w (ends s) (motions b)) :
    ∃ z w, Realized c z w ∧ ∀ n, agree w (soul n) (body n) := by
  obtain ⟨z,w,best,mirror,_⟩ := commonUniverse g wholeHasGround c a d here
  have made := best.2.2.1
  exact ⟨z,w,best,concordantPaths soul body ends motions (agree w)
    mental physical (first z w made mirror) (harmony z w made)⟩

end Synthesis.Leibniz
