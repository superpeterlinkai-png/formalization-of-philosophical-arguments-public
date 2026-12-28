import Critiques

namespace Synthesis.Kant
open KantActivity KantActivity.Rebuild KantTree
variable {D : Sorts} {m : Model D} {s : D.Subject} {k : D.Fn → D.Cat}
  {d : TimeData D} {z : Substrate D}

theorem appearanceTime (a : T2 m s) (b : T3 m s) :
    ∀ x, m.expObj s x → m.temporal s x :=
  fun x e => b x (a x e)

theorem cognition (a : A1 m s) (t : T1 m s) (b : T2 m s) (c : T3 m s) :
    Q01 m s := by
  intro x known
  obtain ⟨given, think⟩ := a x known
  have e := t x given
  exact ⟨think,e,appearanceTime b c x e⟩

theorem outerAndLimit (a : T4 m s) (b : T5 m s) (c : T3 m s)
    (i : I1 m s) (j : I2 m s) : Q02 m s ∧ Q17 m s :=
  ⟨proveQ02 m s a b c,proveQ17 m s i j⟩

theorem unity (u : Critiques.ApperceptionPremises m s) :
    ∀ x, m.expObj s x → m.apperception s x :=
  fun x e => u.a2 x (u.d2 x (u.d1 x e))

theorem functions (u : Critiques.ApperceptionPremises m s) (a : D3 m s) (b : D4 m s k) :
    ∀ x, m.expObj s x → ∃ f, m.judgmentFn s x f ∧ m.category s x (k f) := by
  intro x e
  obtain ⟨f,h⟩ := a x (unity u x e)
  exact ⟨f,h,b x f h⟩

theorem category (u : Critiques.ApperceptionPremises m s) (a : D3 m s) (b : D4 m s k) :
    Q03 m s := by
  intro x e
  obtain ⟨f,_,h⟩ := functions u a b x e
  exact ⟨k f,h⟩

theorem validity (a : S1 m s) (b : S2 m s) : Q18 m s :=
  Critiques.objectiveValidity a b

theorem objectiveTime (u : Critiques.ApperceptionPremises m s) (t : TimeLinks m s k d) :
    ∀ x, m.expObj s x → d.objective x → d.governed x :=
  fun x e o => t.general x o (appearanceTime t.t2 t.t3 x e) (unity u x e)

theorem enduring (u : Critiques.ApperceptionPremises m s) (t : TimeLinks m s k d)
    (b : D4 m s k) : Q19 m s := by
  intro x ch
  obtain ⟨e,ord⟩ := t.c1 x ch
  have g := objectiveTime u t x e (t.objChange x ch)
  have ref := t.reference x g ord
  exact t.identify x ref (b x _ (t.persist x ref))

theorem orderedChange (u : Critiques.ApperceptionPremises m s) (t : TimeLinks m s k d)
    (b : D4 m s k) : Q04 m s := by
  intro x ch
  obtain ⟨e,ord⟩ := t.c1 x ch
  have bearer := t.bearer x ch (enduring u t b x ch)
  have seq := t.order x (objectiveTime u t x e (t.objChange x ch)) bearer ord
  exact t.causal x seq (b x _ (t.cause x seq))

theorem coexistence (u : Critiques.ApperceptionPremises m s) (t : TimeLinks m s k d)
    (b : D4 m s k) : ∀ x, d.together x → d.reciprocal x := by
  intro x co
  obtain ⟨e,o⟩ := t.coexists x co
  exact t.community x co (b x _ (t.interact x co (objectiveTime u t x e o)))

theorem regress (a : A3 m s) (r : R1 m s) : Q05 m s := Critiques.regress a r

theorem freeWill (f : P0 m s) (a : P1 m s) (b : P2 m s) : Q06 m s :=
  Critiques.freedom f a b

theorem legislation (f : P0 m s) (a : P1 m s) (b : P2 m s)
    (x : F3 m s) (y : F4 m s) (w : F5 m s) (t : P3 m s) : Q07 m s :=
  Critiques.autonomyKpV (freeWill f a b) x y w t

theorem causalityOfWill (h : Q06 m s) (x : F1 m s) (y : F2 m s) (t : P3 m s) :
    Q07 m s := Critiques.autonomy h x y t

-- Only the law's universal test is needed in the following applications.
structure Law (m : Model D) (s : D.Subject) : Prop where
  fact : P0 m s
  power : P1 m s
  independent : P2 m s
  matter : F3 m s
  form : F4 m s
  autonomy : F5 m s
  test : P3 m s

theorem testOfMaxims (l : Law m s) : m.universalTest s :=
  (legislation l.fact l.power l.independent l.matter l.form l.autonomy l.test).2

theorem endInItself (l : Law m s) (a : H1 m s) (b : H2 m s) (c : H3 m s) : Q08 m s :=
  fun y h => c y (b y (a y h) (testOfMaxims l))

theorem externalFreedom (a : L1 m s) (b : L2 m s) (c : L3 m s) : Q09 m s :=
  proveQ09 m s a b c

theorem civilState (a : L4 m s) (b : L5 m s) : Q10 m s := proveQ10 m s a b

theorem highestGood (l : Law m s) (a : G1 m s) : Q11 m s :=
  fun fin => a fin (testOfMaxims l)

theorem conditions (l : Law m s) (a : G1 m s) (b : G2 m s) (c : G3 m s) :
    m.finiteEnds s → m.holiness s ∧ m.proportion s :=
  Critiques.conditionsOfHighestGood (highestGood l a) b c

theorem progress (l : Law m s) (a : G1 m s) (b : G2 m s) (c : G3 m s)
    (g : G4 m s) (h : G5 m s) : m.finiteEnds s → m.immortality s :=
  fun fin => Critiques.immortality (conditions l a b c fin).1 g h

theorem proportion (l : Law m s) (a : G1 m s) (b : G2 m s) (c : G3 m s)
    (g : G6 m s) (h : G7 m s) : m.finiteEnds s → m.godPostulate s :=
  fun fin => Critiques.god (conditions l a b c fin).2 g h

theorem postulates (l : Law m s) (a : G1 m s) (b : G2 m s) (c : G3 m s)
    (g4 : G4 m s) (g5 : G5 m s) (g6 : G6 m s) (g7 : G7 m s) : Q12 m s :=
  fun fin => ⟨progress l a b c g4 g5 fin,proportion l a b c g6 g7 fin⟩

theorem duties (l : Law m s) (a : G1 m s) (b : G2 m s) (c : G3 m s)
    (g : G6 m s) (h : G7 m s) (r : G8 m s) : Q21 m s :=
  fun fin => r (proportion l a b c g h fin) (testOfMaxims l)

theorem reflection (a : J1 m s) (b : J2 m s) : Q13 m s :=
  Critiques.purposiveness a b

theorem assent (a : J3 m s) (b : J4 m s) : Q14 m s := Critiques.taste a b

theorem art (a : K1 m s) (b : K2 m s) : Q20 m s := Critiques.genius a b

theorem organism (a : J5 m s) (b : J6 m s) : Q15 m s := Critiques.naturalEnd a b

theorem commonGround (l : Law m s) (a : J1 m s) (b : J2 m s) (p : Passage m s z)
    (i : D.Inquiry) (e : D.End) (r : m.lawReflection s i) (f : m.finalAim s e)
    (c : m.concernsRealization s i e) :
    z.determinable (z.base i) ∧ z.practical (z.base i) e := by
  have det := p.openTo i (p.limit i r) (reflection a b i r)
  have fit := p.m2 e (p.m1 e f (testOfMaxims l))
  exact ⟨det,p.same i e c det fit⟩

theorem transition (l : Law m s) (a : J1 m s) (b : J2 m s) (p : Passage m s z) :
    Q16 m s := by
  intro i e r f c
  obtain ⟨det,pr⟩ := commonGround l a b p i e r f c
  exact p.link i e c det pr

end Synthesis.Kant
