import Origin

/- The three Critiques and the practical supplements.
   The propositions below are interpretive premises with their content specified
   in KantActivity.Rebuild, KantTree.TimeLinks and KantTree.Passage.
   No hypothesis about updating or preserving a state occurs in this argument.
   The protocol of Origin.lean is a separate, stronger reconstruction. -/
set_option autoImplicit false

namespace Critiques
open KantActivity KantActivity.Rebuild
open KantTree (TimeData TimeLinks Substrate Passage All21)

variable {D : Sorts} {m : Model D} {s : D.Subject} {k : D.Fn → D.Cat}
    {d : TimeData D} {z : Substrate D}

/- I. Kritik der reinen Vernunft -/

-- The premise A2 states the role of original apperception (B136–137, B143).
-- Perceptual apprehension gives the other two steps (B159–161).
structure ApperceptionPremises (m : Model D) (s : D.Subject) : Prop where
  d1 : D1 m s
  d2 : D2 m s
  a2 : A2 m s

structure TheoreticalPremises (m : Model D) (s : D.Subject) (k : D.Fn → D.Cat)
    (d : TimeData D) : Prop where
  a1 : A1 m s
  t1 : T1 m s
  t4 : T4 m s
  t5 : T5 m s
  i1 : I1 m s
  i2 : I2 m s
  unity : ApperceptionPremises m s
  d3 : D3 m s
  d4 : D4 m s k
  s1 : S1 m s
  s2 : S2 m s
  time : TimeLinks m s k d  -- includes C1, T2 and T3
  a3 : A3 m s
  r1 : R1 m s

-- Transcendental Aesthetic. The restriction concerns human forms of intuition.
theorem aesthetic (a1 : A1 m s) (t1 : T1 m s) (t2 : T2 m s) (t3 : T3 m s)
    (t4 : T4 m s) (t5 : T5 m s) (i1 : I1 m s) (i2 : I2 m s) :
    Q01 m s ∧ Q02 m s ∧ Q17 m s :=
  ⟨proveQ01 m s a1 t1 t2 t3, proveQ02 m s t4 t5 t3, proveQ17 m s i1 i2⟩

theorem apperception (u : ApperceptionPremises m s) (x : D.Content)
    (e : m.expObj s x) : m.apperception s x :=
  u.a2 x (u.d2 x (u.d1 x e))

-- Retain the same function f and its associated category k f.
theorem deduction (u : ApperceptionPremises m s) (d3 : D3 m s) (d4 : D4 m s k)
    (x : D.Content) (e : m.expObj s x) :
    ∃ f, m.judgmentFn s x f ∧ m.category s x (k f) := by
  obtain ⟨f,hf⟩ := d3 x (apperception u x e)
  exact ⟨f,hf,d4 x f hf⟩

-- Q03 retains existence alone. It cannot select any particular category.
theorem category (u : ApperceptionPremises m s) (d3 : D3 m s) (d4 : D4 m s k) :
    Q03 m s := by
  intro x e
  obtain ⟨f,_,hc⟩ := deduction u d3 d4 x e
  exact ⟨k f,hc⟩

-- The scope of the principle is possible experience (A158/B197).
theorem objectiveValidity (s1 : S1 m s) (s2 : S2 m s) : Q18 m s :=
  proveQ18 m s s1 s2

-- The Analogies concern objective temporal relations (A176/B218 ff.).
theorem ruleOfTime (u : ApperceptionPremises m s) (t : TimeLinks m s k d)
    (x : D.Content) (e : m.expObj s x) (o : d.objective x) : d.governed x :=
  t.general x o (t.t3 x (t.t2 x e)) (apperception u x e)

theorem persistence (u : ApperceptionPremises m s) (d4 : D4 m s k)
    (t : TimeLinks m s k d) : Q19 m s := by
  intro x change
  obtain ⟨e,order⟩ := t.c1 x change
  have governed := ruleOfTime u t x e (t.objChange x change)
  have ref := t.reference x governed order
  exact t.identify x ref (d4 x d.persistentFn (t.persist x ref))

-- The B-edition proof of the Second Analogy recalls the First (B233).
theorem succession (u : ApperceptionPremises m s) (d4 : D4 m s k)
    (t : TimeLinks m s k d) (q19 : Q19 m s) : Q04 m s := by
  intro x change
  obtain ⟨e,order⟩ := t.c1 x change
  have governed := ruleOfTime u t x e (t.objChange x change)
  have bearer := t.bearer x change (q19 x change)
  have seq := t.order x governed bearer order
  exact t.causal x seq (d4 x d.causeFn (t.cause x seq))

-- The Third Analogy has a distinct antecedent. It remains outside Q01–Q21.
theorem simultaneity (u : ApperceptionPremises m s) (d4 : D4 m s k)
    (t : TimeLinks m s k d) (x : D.Content) (co : d.together x) : d.reciprocal x := by
  obtain ⟨e,o⟩ := t.coexists x co
  have fn := t.interact x co (ruleOfTime u t x e o)
  exact t.community x co (d4 x d.communityFn fn)

-- The demand for the totality of conditions directs the regress.
theorem regress (a3 : A3 m s) (r1 : R1 m s) : Q05 m s :=
  proveQ05 m s a3 r1

structure KrV (m : Model D) (s : D.Subject) (d : TimeData D) : Prop where
  q01 : Q01 m s
  q02 : Q02 m s
  q17 : Q17 m s
  q03 : Q03 m s
  q18 : Q18 m s
  q19 : Q19 m s
  q04 : Q04 m s
  third : ∀ x, d.together x → d.reciprocal x
  q05 : Q05 m s

theorem theoretical (t : TheoreticalPremises m s k d) : KrV m s d := by
  obtain ⟨q01,q02,q17⟩ := aesthetic t.a1 t.t1 t.time.t2 t.time.t3 t.t4 t.t5 t.i1 t.i2
  have q19 := persistence t.unity t.d4 t.time
  exact ⟨q01,q02,q17,category t.unity t.d3 t.d4,objectiveValidity t.s1 t.s2,
    q19,succession t.unity t.d4 t.time q19,simultaneity t.unity t.d4 t.time,
    regress t.a3 t.r1⟩

/- II. Kritik der praktischen Vernunft -/

-- Either the argument from legislative form (KpV) or the argument from
-- lawful, independent causality (GMS) suffices for this reconstruction.
structure PracticalPremises (m : Model D) (s : D.Subject) : Prop where
  p0 : P0 m s
  p1 : P1 m s
  p2 : P2 m s
  route : (F3 m s ∧ F4 m s ∧ F5 m s) ∨ (F1 m s ∧ F2 m s)
  p3 : P3 m s
  g1 : G1 m s
  g2 : G2 m s
  g3 : G3 m s
  g4 : G4 m s
  g5 : G5 m s
  g6 : G6 m s
  g7 : G7 m s
  g8 : G8 m s

-- Consciousness of the moral law supplies the epistemic starting point.
theorem freedom (p0 : P0 m s) (p1 : P1 m s) (p2 : P2 m s) : Q06 m s :=
  proveQ06 m s p0 p1 p2

-- KpV, AA 5:27–29, 33.
theorem autonomyKpV (q06 : Q06 m s) (f3 : F3 m s) (f4 : F4 m s) (f5 : F5 m s)
    (p3 : P3 m s) : Q07 m s := by
  obtain ⟨nm,can⟩ := f3 q06
  have aut := f5 (f4 nm can)
  exact ⟨aut,p3 aut⟩

-- GMS, AA 4:446–447.
theorem autonomy (q06 : Q06 m s) (f1 : F1 m s) (f2 : F2 m s) (p3 : P3 m s) :
    Q07 m s := by
  obtain ⟨law,ind⟩ := f1 q06
  have aut := f2 law ind
  exact ⟨aut,p3 aut⟩

theorem highestGood (q07 : Q07 m s) (g1 : G1 m s) : Q11 m s :=
  fun fin => g1 fin q07.2

-- G2 is a substantive premise about practical possibility.
theorem conditionsOfHighestGood (q11 : Q11 m s) (g2 : G2 m s) (g3 : G3 m s)
    (fin : m.finiteEnds s) : m.holiness s ∧ m.proportion s :=
  g3 (g2 (q11 fin))

theorem immortality (h : m.holiness s) (g4 : G4 m s) (g5 : G5 m s) :
    m.immortality s := g5 (g4 h)

theorem god (p : m.proportion s) (g6 : G6 m s) (g7 : G7 m s) :
    m.godPostulate s := g7 (g6 p)

theorem postulates (q11 : Q11 m s) (g2 : G2 m s) (g3 : G3 m s)
    (g4 : G4 m s) (g5 : G5 m s) (g6 : G6 m s) (g7 : G7 m s) : Q12 m s := by
  intro fin
  obtain ⟨h,p⟩ := conditionsOfHighestGood q11 g2 g3 fin
  exact ⟨immortality h g4 g5,god p g6 g7⟩

-- This consequence uses the second postulate only (KpV AA 5:129).
theorem religion (q07 : Q07 m s) (q11 : Q11 m s) (g2 : G2 m s) (g3 : G3 m s)
    (g6 : G6 m s) (g7 : G7 m s) (g8 : G8 m s) : Q21 m s := by
  intro fin
  have p := (conditionsOfHighestGood q11 g2 g3 fin).2
  exact g8 (god p g6 g7) q07.2

structure KpV (m : Model D) (s : D.Subject) : Prop where
  q06 : Q06 m s
  q07 : Q07 m s
  q11 : Q11 m s
  q12 : Q12 m s
  q21 : Q21 m s

theorem practical (p : PracticalPremises m s) : KpV m s := by
  have q06 := freedom p.p0 p.p1 p.p2
  have q07 : Q07 m s := by
    rcases p.route with ⟨f3,f4,f5⟩ | ⟨f1,f2⟩
    · exact autonomyKpV q06 f3 f4 f5 p.p3
    · exact autonomy q06 f1 f2 p.p3
  have q11 := highestGood q07 p.g1
  exact ⟨q06,q07,q11,postulates q11 p.g2 p.g3 p.g4 p.g5 p.g6 p.g7,
    religion q07 q11 p.g2 p.g3 p.g6 p.g7 p.g8⟩

/- GMS and MS. Humanity as end and the juridical conditions of external freedom. -/

structure SupplementPremises (m : Model D) (s : D.Subject) : Prop where
  h1 : H1 m s
  h2 : H2 m s
  h3 : H3 m s
  l1 : L1 m s
  l2 : L2 m s
  l3 : L3 m s
  l4 : L4 m s
  l5 : L5 m s

theorem humanity (q07 : Q07 m s) (h1 : H1 m s) (h2 : H2 m s) (h3 : H3 m s) :
    Q08 m s :=
  fun y o => h3 y (h2 y (h1 y o) q07.2)

theorem right (l1 : L1 m s) (l2 : L2 m s) (l3 : L3 m s) (l4 : L4 m s)
    (l5 : L5 m s) : Q09 m s ∧ Q10 m s :=
  ⟨proveQ09 m s l1 l2 l3,proveQ10 m s l4 l5⟩

structure Supplements (m : Model D) (s : D.Subject) : Prop where
  q08 : Q08 m s
  q09 : Q09 m s
  q10 : Q10 m s

theorem supplements (q07 : Q07 m s) (a : SupplementPremises m s) :
    Supplements m s := by
  obtain ⟨q09,q10⟩ := right a.l1 a.l2 a.l3 a.l4 a.l5
  exact ⟨humanity q07 a.h1 a.h2 a.h3,q09,q10⟩

/- III. Kritik der Urteilskraft -/

structure JudgmentPremises (m : Model D) (s : D.Subject) (z : Substrate D) : Prop where
  j1 : J1 m s
  j2 : J2 m s
  j3 : J3 m s
  j4 : J4 m s
  k1 : K1 m s
  k2 : K2 m s
  j5 : J5 m s
  j6 : J6 m s
  passage : Passage m s z

theorem purposiveness (j1 : J1 m s) (j2 : J2 m s) : Q13 m s :=
  proveQ13 m s j1 j2

theorem taste (j3 : J3 m s) (j4 : J4 m s) : Q14 m s :=
  proveQ14 m s j3 j4

theorem genius (k1 : K1 m s) (k2 : K2 m s) : Q20 m s :=
  proveQ20 m s k1 k2

theorem naturalEnd (j5 : J5 m s) (j6 : J6 m s) : Q15 m s :=
  proveQ15 m s j5 j6

-- AA 5:196. All three predicates apply to the same substrate z.base l.
-- Passage.limit supplies the theoretical restriction separately.
theorem sameSubstrate (q07 : Q07 m s) (q13 : Q13 m s) (b : Passage m s z)
    (l : D.Inquiry) (e : D.End) (r : m.lawReflection s l) (a : m.finalAim s e)
    (rel : m.concernsRealization s l e) :
    z.undetermined (z.base l) ∧ z.determinable (z.base l) ∧ z.practical (z.base l) e := by
  have und := b.limit l r
  have det := b.openTo l und (q13 l r)
  have fit := b.m2 e (b.m1 e a q07.2)
  exact ⟨und,det,b.same l e rel det fit⟩

theorem transition (q07 : Q07 m s) (q13 : Q13 m s) (b : Passage m s z) : Q16 m s := by
  intro l e r a rel
  obtain ⟨_,det,pr⟩ := sameSubstrate q07 q13 b l e r a rel
  exact b.link l e rel det pr

structure KU (m : Model D) (s : D.Subject) : Prop where
  q13 : Q13 m s
  q14 : Q14 m s
  q20 : Q20 m s
  q15 : Q15 m s
  q16 : Q16 m s

theorem judgment (q07 : Q07 m s) (j : JudgmentPremises m s z) : KU m s := by
  have q13 := purposiveness j.j1 j.j2
  exact ⟨q13,taste j.j3 j.j4,genius j.k1 j.k2,naturalEnd j.j5 j.j6,
    transition q07 q13 j.passage⟩

/- The order of exposition and the order of logical dependence. -/

-- The Third Analogy is tracked in addition to the original list of 21 targets.
theorem chapters (t : TheoreticalPremises m s k d) (p : PracticalPremises m s)
    (a : SupplementPremises m s) (j : JudgmentPremises m s z) :
    KrV m s d ∧ KpV m s ∧ Supplements m s ∧ KU m s := by
  have pv := practical p
  exact ⟨theoretical t,pv,supplements pv.q07 a,judgment pv.q07 j⟩

-- Rearrange these chapter conclusions in the order of the original theorem.
theorem all21 (t : TheoreticalPremises m s k d) (p : PracticalPremises m s)
    (a : SupplementPremises m s) (j : JudgmentPremises m s z) : All21 m s := by
  obtain ⟨krv,kpv,more,ku⟩ := chapters t p a j
  exact ⟨⟨krv.q01,krv.q02,krv.q05,kpv.q06,more.q09,more.q10,
      ku.q14,ku.q15,krv.q17,krv.q18,ku.q20⟩,
    ⟨krv.q03,krv.q19,krv.q04⟩,
    ⟨kpv.q07,more.q08,kpv.q11,kpv.q12,kpv.q21⟩,ku.q13,ku.q16⟩

end Critiques
