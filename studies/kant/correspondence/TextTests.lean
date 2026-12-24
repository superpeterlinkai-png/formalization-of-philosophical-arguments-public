import Bridge

/- Reading tests for specific passages. These are independent of the 261
   declarations in the English preprint. Assumptions retain their paper names. -/
set_option autoImplicit false
namespace TextTests
open KantActivity KantActivity.Rebuild KantTree
open PhilosophyLean.KantCritiques.KpV
variable {D : Sorts} {m : Model D} {s : D.Subject} {k : D.Fn → D.Cat}
  {d : TimeData D} {A I : Type}

-- KrV B162–163, B233–240. Preserve each field of TimeLinks except order.
structure OtherTime (m : Model D) (s : D.Subject) (k : D.Fn → D.Cat)
    (d : TimeData D) : Prop where
  c1 : C1 m s
  t2 : T2 m s
  t3 : T3 m s
  objChange : ∀ x, m.change s x → d.objective x
  general : ∀ x, d.objective x → m.temporal s x → m.apperception s x → d.governed x
  reference : ∀ x, d.governed x → m.determinate s x → m.enduringReference s x
  persist : ∀ x, m.enduringReference s x → m.judgmentFn s x d.persistentFn
  identify : ∀ x, m.enduringReference s x → m.category s x (k d.persistentFn) → m.substance s x
  bearer : ∀ x, m.change s x → m.substance s x → d.sameBearer x
  cause : ∀ x, m.ruleSuccession s x → m.judgmentFn s x d.causeFn
  causal : ∀ x, m.ruleSuccession s x → m.category s x (k d.causeFn) → m.causal s x
  coexists : ∀ x, d.together x → m.expObj s x ∧ d.objective x
  interact : ∀ x, d.together x → d.governed x → m.judgmentFn s x d.communityFn
  community : ∀ x, d.together x → m.category s x (k d.communityFn) → d.reciprocal x

def Order (m : Model D) (s : D.Subject) (d : TimeData D) :=
  ∀ x, d.governed x → d.sameBearer x → m.determinate s x → m.ruleSuccession s x

theorem splitTime : TimeLinks m s k d ↔ OtherTime m s k d ∧ Order m s d :=
  ⟨fun t => ⟨⟨t.c1,t.t2,t.t3,t.objChange,t.general,t.reference,t.persist,t.identify,
    t.bearer,t.cause,t.causal,t.coexists,t.interact,t.community⟩,t.order⟩,
   fun ⟨t,o⟩ => ⟨t.c1,t.t2,t.t3,t.objChange,t.general,t.reference,t.persist,t.identify,
    t.bearer,o,t.cause,t.causal,t.coexists,t.interact,t.community⟩⟩

def noOrder : Model Cuts.D :=
  { Cuts.v true true true with
    ruleSuccession := fun _ _ => False
    causal := fun _ _ => False }

theorem orderNeeded :
    Critiques.ApperceptionPremises noOrder () ∧ D3 noOrder () ∧ D4 noOrder () id ∧
    OtherTime noOrder () id (Cuts.d true) ∧ noOrder.change () () ∧
    Q03 noOrder () ∧ Q19 noOrder () ∧
    ¬ Order noOrder () (Cuts.d true) ∧ ¬ Q04 noOrder () := by
  have u : Critiques.ApperceptionPremises noOrder () :=
    ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ => rfl⟩
  have d3 : D3 noOrder () := fun _ h => ⟨.a,h⟩
  have d4 : D4 noOrder () id := fun _ _ h => h
  exact ⟨u,d3,d4,
    ⟨fun _ _ => ⟨trivial,trivial⟩, fun _ _ => trivial, fun _ _ => trivial,
     fun _ _ => trivial, fun _ _ _ h => h, fun _ h _ => h, fun _ h => h,
     fun _ _ h => h, fun _ _ h => h, fun _ h => False.elim h,
     fun _ h _ => False.elim h, fun _ _ => ⟨trivial,trivial⟩, fun _ _ h => h, fun _ _ h => h⟩,
    trivial,Critiques.category u d3 d4,fun _ _ => rfl,
    fun o => o () rfl rfl trivial,fun h => h () trivial⟩

-- KpV §§4–6. The range here is grounds of law, not psychological incentives.
-- Read d g as "g suffices as a determining ground for this law".
theorem sufficientNotExclusive :
    ∃ d : Ground → Prop, d .form ∧ d .matter ∧ ¬ FormAlone d :=
  ⟨fun _ => True,trivial,trivial,fun h => Ground.noConfusion ((h .matter).mp trivial)⟩

theorem exclusionRestores {d : Ground → Prop} (can : d .form) :
    FormAlone d ↔ ¬ d .matter :=
  reciprocal ⟨.form,can⟩

-- The strong reading explicitly supplies what P2 on its weak reading leaves open.
theorem freedomByExclusion {g : Ground → Prop}
    (fact : P0 m s) (power : P1 m s)
    (readPower : m.purePower s → g .form) (exclude : ¬ g .matter)
    (sectionFive : FormAlone g → m.freedom s) : Q06 m s :=
  sectionFive ((exclusionRestores (readPower (power fact))).mpr exclude)

-- Test the actual Q vocabulary with the same model in all conjuncts.
def weakWill : Model Cuts.D :=
  { Bridge.withoutForm with
    freedom := fun _ => False
    noMatter := fun _ => False
    autonomy := fun _ => False, universalTest := fun _ => False }

theorem weakPower :
    P0 weakWill () ∧ P1 weakWill () ∧ weakWill.purePower () ∧
    (weakWill.formAlone () → weakWill.freedom ()) ∧
    ¬ P2 weakWill () ∧ ¬ Q06 weakWill () :=
  ⟨trivial,fun _ => trivial,trivial,fun h => h,fun h => h trivial,fun h => h⟩

-- KpV §8 and the last step in Q07. Hold all prior KpV steps fixed.
def noAut : Model Cuts.D :=
  { Cuts.v true true true with autonomy := fun _ => False, universalTest := fun _ => False }

theorem selfLegislationNeeded :
    P0 noAut () ∧ P1 noAut () ∧ P2 noAut () ∧ Q06 noAut () ∧
    F3 noAut () ∧ F4 noAut () ∧ noAut.formAlone () ∧
    P3 noAut () ∧ ¬ F5 noAut () ∧ ¬ Q07 noAut () :=
  ⟨trivial,fun _ => trivial,fun _ => trivial,trivial,fun _ => ⟨trivial,trivial⟩,
   fun _ _ => trivial,trivial,fun h => h,fun h => h trivial,fun q => q.1⟩

-- KpV AA 5:34 and §7.3 of the paper. For unrestricted H this statement
-- has a constructive witness, unlike the negation of a universal statement.
theorem materialIffFailure {v : A → I → Prop} :
    Material v ↔ ∃ a i, ¬ v a i := by
  constructor
  · rintro ⟨_,needs,a,i,no⟩
    exact ⟨a,i,fun yes => no (needs a i yes)⟩
  · rintro ⟨a,i,no⟩
    exact ⟨v,fun _ _ h => h,a,i,no⟩

-- The investigator specifies h first. Compare one agent in two settings.
-- Need and ability are fixed by the choice of domain I.
def FixedDesire (v h : A → I → Prop) :=
  (∀ a i, v a i → h a i) ∧ ∃ a i j, v a i ∧ ¬ h a j

theorem fixedImpliesMaterial {v h : A → I → Prop} (d : FixedDesire v h) :
    Material v := by
  obtain ⟨need,a,_,j,_,no⟩ := d
  exact ⟨h,need,a,j,no⟩

-- An agent has pleasure at true, but validity holds at false only.
theorem failureDoesNotNameDesire :
    ∃ v : Unit → Bool → Prop, Material v ∧ v () false ∧ ¬ v () true ∧
      ¬ FixedDesire v (fun _ i => i = true) :=
  ⟨fun _ i => i = false,materialIffFailure.mpr ⟨(),true,Bool.noConfusion⟩,
    rfl,Bool.noConfusion,fun h => Bool.noConfusion (h.1 () false rfl)⟩

-- The sufficient direction of Proposition 9 still works with this restriction.
theorem fixedRecovery {v h : A → I → Prop} {g : Ground → Prop}
    (actualGround : ∃ x, g x) (dep : g .matter → FixedDesire v h)
    (valid : Universal v) : FormAlone g ∧ Independent g :=
  PhilosophyLean.KantCritiques.KpV.autonomy
    ⟨v,g,actualGround,fun matter => fixedImpliesMaterial (dep matter)⟩ valid

-- KU AA 5:196. Decompose Transfer to make its final premise visible.
variable {z : Substrate D} {b : D.Inquiry → z.B}
def Opens (m : Model D) (s : D.Subject) (z : Substrate D) :=
  M1 m s ∧ M2 m s ∧ (∀ l, m.lawReflection s l → z.undetermined (z.base l)) ∧
  (∀ l, z.undetermined (z.base l) → m.presuppose s l → z.determinable (z.base l))
def Link (m : Model D) (s : D.Subject) (z : Substrate D) :=
  ∀ l e, m.concernsRealization s l e → z.determinable (z.base l) → z.practical (z.base l) e → m.transition s l e

theorem splitTransfer :
    Bridge.Transfer m s z b ↔ Opens m s z ∧ Link m s z :=
  ⟨fun h => ⟨⟨h.m1,h.m2,h.limit,h.openTo⟩,h.link⟩,
   fun ⟨⟨a,c,x,y⟩,l⟩ => ⟨a,c,x,y,l⟩⟩

theorem linkNeeded :
    let v := Bridge.stalled
    let t := Cuts.sub true true
    Q07 v () ∧ Q13 v () ∧ Opens v () t ∧ Bridge.IdentityAt v () t t.base ∧
    Bridge.ByLaw v () t t.base ∧ v.lawReflection () () ∧ v.finalAim () () ∧ v.concernsRealization () () () ∧
    t.determinable (t.base ()) ∧ t.practical (t.base ()) () ∧
    ¬ Link v () t ∧ ¬ Q16 v () := by
  exact ⟨⟨rfl,rfl⟩,fun _ _ => rfl,
    ⟨fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => trivial,fun _ _ _ => rfl⟩,
    fun _ _ => rfl,fun _ _ _ _ _ _ _ => ⟨rfl,rfl⟩,⟨trivial,trivial⟩,trivial,trivial,rfl,⟨rfl,rfl⟩,
    fun link => link () () trivial rfl ⟨rfl,rfl⟩,fun q => q () () ⟨trivial,trivial⟩ trivial trivial⟩

end TextTests
