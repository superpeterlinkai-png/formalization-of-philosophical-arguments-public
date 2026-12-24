import Article

/- Eliminate the activity vocabulary in Origin.Reading. The subject, the
   interpretation of every original predicate, the function-to-category
   assignment, the time data and the substratum data remain fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Reduct
open KantActivity KantActivity.Rebuild KantTree KantTree.Root KantTree.Origin

variable {D : Sorts} {G : Type} {m : Model D} {s : D.Subject}
    {k : D.Fn → D.Cat} {d : TimeData D} {z : Substrate D}
    {C : G → Task D → Prop} {first : D.Content → Nat} {rest : D.Content → List Nat}

/-- The fields common to the two reconstructions. Neither the two routes
    to autonomy nor A2, J2 or autonomy itself is included here. -/
structure Core (m : Model D) (s : D.Subject) (k : D.Fn → D.Cat)
    (d : TimeData D) (z : Substrate D) : Prop where
  d1 : D1 m s
  d2 : D2 m s
  d3 : D3 m s
  d4 : D4 m s k
  universal : P3 m s
  sys : J1 m s
  tm : TimeLinks m s k d
  cross : Passage m s z
  entry : Inputs m s
  more : Further m s

def Direct (m : Model D) (s : D.Subject) (k : D.Fn → D.Cat)
    (d : TimeData D) (z : Substrate D) : Prop :=
  Critiques.TheoreticalPremises m s k d ∧ Critiques.PracticalPremises m s ∧
  Critiques.SupplementPremises m s ∧ Critiques.JudgmentPremises m s z

def Route (m : Model D) (s : D.Subject) : Prop :=
  (F3 m s ∧ F4 m s ∧ F5 m s) ∨ (F1 m s ∧ F2 m s)

def Minus (m : Model D) (s : D.Subject) (k : D.Fn → D.Cat)
    (d : TimeData D) (z : Substrate D) : Prop :=
  Core m s k d z ∧ A2 m s ∧ m.autonomy s ∧ J2 m s

/-- This verifies against the actual four premise structures which
    clauses are retained in Minus. -/
theorem directIff : Direct m s k d z ↔ Minus m s k d z ∧ Route m s := by
  constructor
  · rintro ⟨t,p,u,j⟩
    refine ⟨⟨?_,t.unity.a2,(Critiques.practical p).q07.1,j.j2⟩,p.route⟩
    exact ⟨t.unity.d1,t.unity.d2,t.d3,t.d4,p.p3,j.j1,t.time,j.passage,
      ⟨t.a1,t.t1,t.time.t2,t.time.t3,t.t4,t.t5,t.a3,t.r1,p.p0,p.p1,p.p2,
       u.l1,u.l2,u.l3,u.l4,u.l5,j.j3,j.j4,j.j5,j.j6,t.i1,t.i2,t.s1,t.s2,j.k1,j.k2⟩,
      ⟨u.h1,u.h2,u.h3,p.g1,p.g2,p.g3,p.g4,p.g5,p.g6,p.g7,p.g8⟩⟩
  · rintro ⟨⟨h,a2,_,j2⟩,route⟩
    have i := h.entry
    have f := h.more
    exact ⟨⟨i.a1,i.t1,i.t4,i.t5,i.i1,i.i2,⟨h.d1,h.d2,a2⟩,h.d3,h.d4,
             i.s1,i.s2,h.tm,i.a3,i.r1⟩,
           ⟨i.p0,i.p1,i.p2,route,h.universal,f.g1,f.g2,f.g3,f.g4,f.g5,f.g6,f.g7,f.g8⟩,
           ⟨f.h1,f.h2,f.h3,i.l1,i.l2,i.l3,i.l4,i.l5⟩,
           ⟨h.sys,j2,i.j3,i.j4,i.k1,i.k2,i.j5,i.j6,h.cross⟩⟩

/-- With freedom and autonomy already secured, the two routes require
    exactly these disjunctive packages of intermediate conditions. -/
theorem routeIff (h : Minus m s k d z) :
    Route m s ↔ (m.noMatter s ∧ m.determinable s ∧ m.formAlone s) ∨
      (m.lawful s ∧ m.independent s) := by
  have i := h.1.entry
  have free := i.p2 (i.p1 i.p0)
  have aut := h.2.2.1
  constructor
  · rintro (⟨f3,f4,_⟩|⟨f1,_⟩)
    · obtain ⟨nm,det⟩ := f3 free
      exact .inl ⟨nm,det,f4 nm det⟩
    · exact .inr (f1 free)
  · rintro (⟨nm,det,form⟩|⟨law,ind⟩)
    · exact .inl ⟨fun _ => ⟨nm,det⟩,fun _ _ => form,fun _ => aut⟩
    · exact .inr ⟨fun _ => ⟨law,ind⟩,fun _ _ => aut⟩

def TheoryOK (C : G → Task D → Prop) (first : D.Content → Nat)
    (rest : D.Content → List Nat) (x : D.Content) : Prop :=
  ∃ y, ∀ n, n ∈ first x :: rest x → C y (.rep x n)

def PracticeOK (C : G → Task D → Prop) : Prop :=
  ∃ y, C y .incl ∧ C y .decree

def ReflectionOK (C : G → Task D → Prop) (l : D.Inquiry) : Prop :=
  ∃ y, C y (.start l) ∧ C y (.revise l)

def Separate (C : G → Task D → Prop) (first : D.Content → Nat)
    (rest : D.Content → List Nat) : Prop :=
  (∀ x, TheoryOK C first rest x) ∧ PracticeOK C ∧ ∀ l, ReflectionOK C l

/-- G, C and the indices are prescribed. Only the interpretive
    auxiliaries, including the two new predicates in Reading, vary. -/
def Admits (C : G → Task D → Prop) (first : D.Content → Nat)
    (rest : D.Content → List Nat) (m : Model D) (s : D.Subject)
    (k : D.Fn → D.Cat) (d : TimeData D) (z : Substrate D) : Prop :=
  ∃ (b : Grounds G) (a : Method D G), Nonempty (Reading C first rest m s k d b a z)

/-- The exact condition even if some groups are not satisfiable. -/
def Guarded (C : G → Task D → Prop) (first : D.Content → Nat)
    (rest : D.Content → List Nat) (m : Model D) (s : D.Subject)
    (k : D.Fn → D.Cat) (d : TimeData D) (z : Substrate D) : Prop :=
  Core m s k d z ∧
  (∀ x, TheoryOK C first rest x → m.oneInt s x → m.apperception s x) ∧
  (PracticeOK C → m.autonomy s) ∧
  (∀ l, ReflectionOK C l → m.seekOrder s l → m.presuppose s l)

theorem necessary (h : Admits C first rest m s k d z) :
    Guarded C first rest m s k d z := by
  obtain ⟨b,a,⟨r⟩⟩ := h
  refine ⟨⟨r.d1,r.d2,r.d3,r.d4,r.universal,r.sys,r.tm,r.cross,r.entry,r.more⟩,?_,?_,?_⟩
  · rintro x ⟨y,cover⟩ hx
    exact r.interpret x hx (r.origP2 x (r.sameI x hx y cover))
  · rintro ⟨y,hi,hd⟩
    have nm : ¬ b.matter y := fun h => r.vary y h hi
    have na : ¬ b.alien y := fun h => r.authority y h hd
    have fo := (r.split y).resolve_left (fun v => v.elim nm na)
    exact r.read y (r.entry.p2 (r.entry.p1 r.entry.p0)) nm na fo
  · rintro l ⟨y,hb,hr⟩ seek
    exact r.fit l y seek ((r.origin l y).resolve_left (fun h => r.early l y h hb))
      ((r.range l y).resolve_left (fun h => r.openLaw l y h hr))

/-- A canonical interpretation uses the actual satisfaction conditions.
    The reverse implication uses excluded middle for practical and
    reflective tests. No choices of state witnesses are required. -/
theorem sufficient (h : Guarded C first rest m s k d z) :
    Admits C first rest m s k d z := by
  obtain ⟨o,t,p,j⟩ := h
  refine ⟨⟨fun y => ¬ C y .incl, fun y => ¬ C y .decree,
           fun y => C y .incl ∧ C y .decree⟩,
          ⟨fun l y => ¬ C y (.start l), fun l y => ¬ C y (.revise l),
           fun l y => C y (.start l), fun l y => C y (.revise l)⟩,⟨?_⟩⟩
  refine ⟨TheoryOK C first rest, TheoryOK C first rest,
    fun _ _ y h => ⟨y,h⟩, fun _ h => h, fun x hx ht => t x ht hx,
    o.d1,o.d2,o.d3,o.d4,fun _ h => h,fun _ h => h,?_,
    fun y _ _ _ hf => p ⟨y,hf⟩,o.universal,
    fun _ _ h => h,fun _ _ h => h,
    fun l y => (Classical.em (C y (.start l))).symm,
    fun l y => (Classical.em (C y (.revise l))).symm,
    o.sys,fun l y seek a b => j l ⟨y,a,b⟩ seek,
    o.tm,o.cross,o.entry,o.more⟩
  intro y
  by_cases hi : C y .incl
  · by_cases hd : C y .decree
    · exact .inr ⟨hi,hd⟩
    · exact .inl (.inr hd)
  · exact .inl (.inl hi)

theorem guardedIff :
    Admits C first rest m s k d z ↔ Guarded C first rest m s k d z :=
  ⟨necessary,sufficient⟩

/-- Whenever Minus holds there is a constructive interpretation for
    every C, even when some groups lack a witness. -/
theorem anyRelation (h : Minus m s k d z) :
    Admits C first rest m s k d z := by
  obtain ⟨o,a2,aut,j2⟩ := h
  refine ⟨⟨fun _ => False,fun _ => False,fun _ => True⟩,
          ⟨fun _ _ => False,fun _ _ => False,fun _ _ => True,fun _ _ => True⟩,⟨?_⟩⟩
  exact ⟨m.apperception s,m.apperception s,fun x hx _ _ => a2 x hx,
    fun _ h => h,fun _ _ h => h,o.d1,o.d2,o.d3,o.d4,
    fun _ h _ => h,fun _ h _ => h,fun _ => Or.inr trivial,
    fun _ _ _ _ _ => aut,o.universal,fun _ _ h _ => h,fun _ _ h _ => h,
    fun _ _ => Or.inr trivial,fun _ _ => Or.inr trivial,
    o.sys,fun l _ seek _ _ => j2 l seek,o.tm,o.cross,o.entry,o.more⟩

theorem separateIff (w : Separate C first rest) :
    Admits C first rest m s k d z ↔ Minus m s k d z := by
  refine ⟨fun h => ?_,anyRelation⟩
  obtain ⟨o,t,p,j⟩ := necessary h
  exact ⟨o,fun x => t x (w.1 x),p w.2.1,fun l => j l (w.2.2 l)⟩


/-- Only finite coverage is used here, not a choice of realizing operations. -/
theorem separateOfExtension (g : G) (u : Uplus C) : Separate C first rest := by
  have cover (xs : List (Task D)) : ∃ y, Activity.Covers C y xs := by
    obtain ⟨y,_,h,_⟩ := Activity.finiteFrom u xs g trivial
    exact ⟨y,h⟩
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨y,h⟩ := cover ((first x :: rest x).map (Task.rep x))
    exact ⟨y,fun n hn => h _ (List.mem_map_of_mem _ hn)⟩
  · obtain ⟨y,h⟩ := cover [.incl,.decree]
    exact ⟨y,h _ (by simp),h _ (by simp)⟩
  · intro l
    obtain ⟨y,h⟩ := cover [.start l,.revise l]
    exact ⟨y,h _ (by simp),h _ (by simp)⟩

theorem fixedIff (g : G) (u : Uplus C) :
    Admits C first rest m s k d z ↔ Minus m s k d z :=
  separateIff (separateOfExtension g u)

def Expands (m : Model D) (s : D.Subject) (k : D.Fn → D.Cat)
    (d : TimeData D) (z : Substrate D) : Prop :=
  ∃ (G : Type) (_ : G) (C : G → Task D → Prop)
    (first : D.Content → Nat) (rest : D.Content → List Nat),
      Uplus C ∧ Admits C first rest m s k d z

def Singleton (m : Model D) (s : D.Subject) (k : D.Fn → D.Cat)
    (d : TimeData D) (z : Substrate D) : Prop :=
  ∃ C : Unit → Task D → Prop, Uplus C ∧
    Admits C (fun _ => 0) (fun _ => []) m s k d z

theorem singletonIff : Singleton m s k d z ↔ Minus m s k d z := by
  constructor
  · rintro ⟨_,u,h⟩
    exact (fixedIff () u).mp h
  · intro h
    exact ⟨fun _ _ => True,fun _ _ _ => ⟨(),trivial,trivial,fun _ _ => trivial⟩,
      anyRelation h⟩

theorem expansionIff : Expands m s k d z ↔ Minus m s k d z := by
  constructor
  · rintro ⟨_,g,_,_,_,u,h⟩
    exact (fixedIff g u).mp h
  · intro h
    obtain ⟨C,u,r⟩ := singletonIff.mpr h
    exact ⟨Unit,(),C,_,_,u,r⟩

/-- Q and the Third Analogy follow with no appeal to the dropped route. -/
theorem conclusions (h : Minus m s k d z) :
    All21 m s ∧ ∀ x, d.together x → d.reciprocal x := by
  obtain ⟨_,u,_,_,⟨r⟩⟩ := singletonIff.mpr h
  have a := fromOriginal () u r
  exact ⟨a.1,a.2.1⟩

/-- For any original subject, varying these five intermediate predicates
    conserves Minus. The other subjects are unconstrained by the theorem. -/
def replaceRoute (m : Model D) (n t f l i : D.Subject → Prop) : Model D :=
  { m with noMatter := n, determinable := t, formAlone := f,
           lawful := l, independent := i }

theorem varyRoute (h : Minus m s k d z) (n t f l i : D.Subject → Prop) :
    Minus (replaceRoute m n t f l i) s k d z := by
  obtain ⟨o,a2,au,j2⟩ := h
  have x := o.tm
  have y := o.cross
  have e := o.entry
  have q := o.more
  exact ⟨⟨o.d1,o.d2,o.d3,o.d4,o.universal,o.sys,
    ⟨x.c1,x.t2,x.t3,x.objChange,x.general,x.reference,x.persist,x.identify,x.bearer,
      x.order,x.cause,x.causal,x.coexists,x.interact,x.community⟩,
    ⟨y.m1,y.m2,y.limit,y.openTo,y.same,y.link⟩,
    ⟨e.a1,e.t1,e.t2,e.t3,e.t4,e.t5,e.a3,e.r1,e.p0,e.p1,e.p2,
      e.l1,e.l2,e.l3,e.l4,e.l5,e.j3,e.j4,e.j5,e.j6,e.i1,e.i2,e.s1,e.s2,e.k1,e.k2⟩,
    ⟨q.h1,q.h2,q.h3,q.g1,q.g2,q.g3,q.g4,q.g5,q.g6,q.g7,q.g8⟩⟩,
    a2,au,j2⟩

/-- A concrete old interpretation with true case antecedents. -/
theorem baseMinus :
    Minus (Cuts.v true true true) () id (Cuts.d true) (Cuts.sub true true) := by
  have c := Cuts.background true true true
  exact ⟨⟨c.t.d1,c.t.d2,c.t.d3,c.t.d4,c.p.universal,c.r.sys,
    c.tm,c.cross,c.entry,c.more⟩,fun _ _ => rfl,rfl,fun _ _ => rfl⟩

theorem baseDirect :
    Direct (Cuts.v true true true) () id (Cuts.d true) (Cuts.sub true true) :=
  directIff.mpr ⟨baseMinus,(routeIff baseMinus).mpr (.inr ⟨trivial,trivial⟩)⟩

def counter : Model Cuts.D :=
  { Cuts.v true true true with noMatter := fun _ => False, lawful := fun _ => False }

theorem strict :
    Minus counter () id (Cuts.d true) (Cuts.sub true true) ∧
    Expands counter () id (Cuts.d true) (Cuts.sub true true) ∧
    ¬ Direct counter () id (Cuts.d true) (Cuts.sub true true) ∧
    counter.expObj () () ∧ counter.reflect () () ∧ counter.finalAim () () := by
  let m := Cuts.v true true true
  have h : Minus counter () id (Cuts.d true) (Cuts.sub true true) :=
    varyRoute baseMinus (fun _ => False) m.determinable m.formAlone
      (fun _ => False) m.independent
  refine ⟨h,expansionIff.mpr h,?_,trivial,trivial,trivial⟩
  intro j
  rcases (routeIff h).mp (directIff.mp j).2 with u|v
  · exact u.1
  · exact v.1

end Reduct
