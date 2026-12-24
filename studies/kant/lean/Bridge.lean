import Reduct
import Legislation

set_option autoImplicit false
namespace Bridge
open KantActivity KantActivity.Rebuild KantTree Reduct
open PhilosophyLean.KantCritiques.KpV
variable {D : Sorts} {m : Model D} {s : D.Subject}
    {k : D.Fn → D.Cat} {d : TimeData D} {z : Substrate D}
    {A I : Type}

/-- A positive repair. No autonomy or F1--F4 premise occurs here.
    The final attribution of autonomy (F5) remains an explicit premise.
    All interpretations are one-way, which is enough for recovery. -/
structure Calibration (m : Model D) (s : D.Subject) (l : Legislation A I) : Prop where
  scope : m.fact s → Universal l.valid
  negative : Independent l.determines → m.noMatter s
  available : (∃ g, l.determines g) → m.determinable s
  positive : FormAlone l.determines → m.formAlone s

theorem recover (o : Core m s k d z) (t : A2 m s) (j : J2 m s)
    (l : Legislation A I) (c : Calibration m s l) (f : F5 m s) :
    Direct m s k d z := by
  obtain ⟨fo,neg⟩ := PhilosophyLean.KantCritiques.KpV.autonomy l (c.scope o.entry.p0)
  have yes := c.positive fo
  have h : Minus m s k d z := ⟨o,t,f yes,j⟩
  exact directIff.mpr ⟨h,(routeIff h).mpr
    (.inl ⟨c.negative neg,c.available l.determinate,yes⟩)⟩

/-- Agreement at the actual setting is too weak. All agents agree at true
    but the old countermodel admits this reading and fails both routes. -/
theorem actualInsufficient :
    ∃ l : Legislation Unit Bool,
      (∀ a, l.valid a true) ∧ ¬ Universal l.valid ∧
      (Independent l.determines → counter.noMatter ()) ∧
      ((∃ g, l.determines g) → counter.determinable ()) ∧
      (FormAlone l.determines → counter.formAlone ()) ∧
      F5 counter () ∧ Minus counter () id (Cuts.d true) (Cuts.sub true true) ∧
      ¬ Direct counter () id (Cuts.d true) (Cuts.sub true true) := by
  let v := fun (_ : Unit) (i : Bool) => i = true
  have mat : Material v := ⟨v,fun _ _ hv => hv,(),false,Bool.noConfusion⟩
  let l : Legislation Unit Bool := ⟨v,fun g => g = .matter,⟨.matter,rfl⟩,fun _ => mat⟩
  exact ⟨l,fun _ => rfl,materialCannotLegislate mat,fun h => h rfl,
    fun _ => trivial,fun _ => trivial,fun _ => rfl,strict.1,strict.2.2.1⟩

/-- Split the original 'same' clause into a second point of reference,
    identity of reference, and a law-based attribution. Only the cases
    used by the transition are required. -/
structure Transfer (m : Model D) (s : D.Subject) (z : Substrate D) (b : D.Inquiry → z.B) : Prop where
  m1 : M1 m s
  m2 : M2 m s
  limit : ∀ l, m.lawReflection s l → z.undetermined (z.base l)
  openTo : ∀ l, z.undetermined (z.base l) → m.presuppose s l → z.determinable (z.base l)
  link : ∀ l e, m.concernsRealization s l e → z.determinable (z.base l) → z.practical (z.base l) e → m.transition s l e

def IdentityAt (m : Model D) (s : D.Subject) (z : Substrate D) (b : D.Inquiry → z.B) :=
  ∀ l, m.lawReflection s l → b l = z.base l

def ByLaw (m : Model D) (s : D.Subject) (z : Substrate D) (b : D.Inquiry → z.B) :=
  ∀ l e, m.lawReflection s l → m.finalAim s e → m.concernsRealization s l e → z.determinable (z.base l) →
    m.needFit s e → z.practical (b l) e

theorem restricted (q7 : Q07 m s) (q13 : Q13 m s) (b : D.Inquiry → z.B)
    (h : Transfer m s z b) (eqref : IdentityAt m s z b) (law : ByLaw m s z b) :
    Q16 m s := by
  intro l e r a rel
  have det := h.openTo l (h.limit l r) (q13 l r)
  have pr := law l e r a rel det (h.m2 e (h.m1 e a q7.2))
  rw [eqref l r] at pr
  exact h.link l e rel det pr

theorem originalSuffices (h : Passage m s z) :
    Transfer m s z z.base ∧ IdentityAt m s z z.base ∧ ByLaw m s z z.base :=
  ⟨⟨h.m1,h.m2,h.limit,h.openTo,h.link⟩,fun _ _ => rfl,fun l e _ _ => h.same l e⟩

def stalled : Model Cuts.D :=
  { Cuts.v true true true with transition := fun _ _ _ => False }

def two (v : Bool) : Substrate Cuts.D :=
  ⟨Bool,fun _ => false,fun _ => True,fun _ => True,fun x _ => x = true ∧ v = true⟩

theorem setup (v : Bool) (b : Cuts.D.Inquiry → (two v).B) :
    Transfer stalled () (two v) b ∧ Q07 stalled () ∧ Q13 stalled () ∧
    stalled.reflect () () ∧ stalled.finalAim () () ∧ ¬ Q16 stalled () := by
  have p := (Cuts.background true true true).cross
  exact ⟨⟨p.m1,p.m2,fun _ _ => trivial,fun _ _ _ => trivial,
    fun _ _ _ _ x => Bool.noConfusion x.1⟩,
    ⟨rfl,rfl⟩,fun _ _ => rfl,trivial,trivial,fun h => h () () ⟨trivial,trivial⟩ trivial trivial⟩

theorem identityOnly :
    IdentityAt stalled () (two false) (fun _ => false) ∧
    ¬ ByLaw stalled () (two false) (fun _ => false) ∧ ¬ Q16 stalled () :=
  ⟨fun _ _ => rfl,fun h => Bool.noConfusion (h () () ⟨trivial,trivial⟩ trivial trivial trivial rfl).1,
    (setup false (fun _ => false)).2.2.2.2.2⟩

theorem attributionOnly :
    ByLaw stalled () (two true) (fun _ => true) ∧
    ¬ IdentityAt stalled () (two true) (fun _ => true) ∧ ¬ Q16 stalled () :=
  ⟨fun _ _ _ _ _ _ _ => ⟨rfl,rfl⟩,fun h => Bool.noConfusion (h () ⟨trivial,trivial⟩),
    (setup true (fun _ => true)).2.2.2.2.2⟩

/-- Two optional readings of the practical vocabulary, local to the subject.
    They are not part of the base signature or the assumptions of Reduct.strict. -/
def ToForm (m : Model D) (s : D.Subject) : Prop :=
  m.purePower s → m.formAlone s
def FromForm (m : Model D) (s : D.Subject) : Prop :=
  m.formAlone s → m.noMatter s ∧ m.determinable s

/-- If both connections are imposed on a model, expansion and the direct
    premise package hold in exactly the same cases. -/
theorem linkedIff (p : ToForm m s) (q : FromForm m s) :
    Expands m s k d z ↔ Direct m s k d z := by
  rw [expansionIff, directIff]
  constructor
  · intro h
    have form := p (h.1.entry.p1 h.1.entry.p0)
    obtain ⟨noMat,det⟩ := q form
    exact ⟨h, (routeIff h).mpr (.inl ⟨noMat,det,form⟩)⟩
  · exact fun h => h.1

theorem toFormAlone :
    ToForm counter () ∧ ¬ FromForm counter () ∧
    Expands counter () id (Cuts.d true) (Cuts.sub true true) ∧
    ¬ Direct counter () id (Cuts.d true) (Cuts.sub true true) :=
  ⟨fun _ => trivial, fun q => (q trivial).1, strict.2.1, strict.2.2.1⟩

def withoutForm : Model Cuts.D :=
  { Cuts.v true true true with formAlone := fun _ => False, lawful := fun _ => False }

theorem fromFormAlone :
    FromForm withoutForm () ∧ ¬ ToForm withoutForm () ∧
    Expands withoutForm () id (Cuts.d true) (Cuts.sub true true) ∧
    ¬ Direct withoutForm () id (Cuts.d true) (Cuts.sub true true) := by
  let v := Cuts.v true true true
  have h : Minus withoutForm () id (Cuts.d true) (Cuts.sub true true) :=
    varyRoute baseMinus v.noMatter v.determinable (fun _ => False)
      (fun _ => False) v.independent
  refine ⟨fun _ => ⟨trivial,trivial⟩, fun p => p trivial, expansionIff.mpr h, ?_⟩
  intro j
  rcases (routeIff h).mp (directIff.mp j).2 with u|v'
  · exact u.2.2
  · exact v'.1

end Bridge
