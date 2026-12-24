import Critiques
import Origin

set_option autoImplicit false
open KantActivity KantActivity.Rebuild KantTree KantTree.Root KantTree.Origin

namespace Article
variable {D : Sorts} {G : Type} {w : System D G} {m : Model D} {s : D.Subject}
    {k : D.Fn → D.Cat} {d : TimeData D} {b : Grounds G} {a : Method D G} {z : Substrate D}

/-- For one finite panel in the given system, local extension under the
    fixed-point interpretation is equivalent to the full joint conclusion.
    The context and the relevant inquiry and final end are used in the forward direction.
    For the converse the joint conclusion itself supplies a common witness. -/
theorem localIffSharedPass (h : Context w m s k d b a z)
    (x : D.Content) (l : D.Inquiry) (e : D.End) (ex : m.expObj s x) (re : m.lawReflection s l)
    (aim : m.finalAim s e) (rel : m.concernsRealization s l e) :
    Local (fun g i => Fixed w.act i g) (panel w x l) ↔ SharedPass w m s k b a z x l e := by
  rw [localIff _ _ w.initial]
  constructor
  · rintro ⟨y,hy⟩
    exact growToPassage h x l e ex re aim rel y hy
  · rintro ⟨y,hy,_⟩
    exact ⟨y,hy⟩

/-- Without interpretive premises, even an extension relation realized
    by the six-bit updates is compatible with failure of all 21 targets.
    The first component is obtained from the update law by Root.extension. -/
theorem extensionWithoutTargets :
    Uplus (fun g i => Fixed (Cuts.act true true true) i g) ∧
    Cuts.None21 Cuts.emptyInterpretation :=
  ⟨Root.extension _ Cuts.rootAlone.1, Cuts.rootAlone.2⟩

/-- Every interpretation satisfying the four direct premise packages admits
    an expansion with a one-element state space. No old parameter changes.
    The satisfaction relation and the interpretive data may be chosen here.
    This gives no existence claim for a prescribed family of updates. -/
theorem singletonExpansion (t : Critiques.TheoreticalPremises m s k d)
    (p : Critiques.PracticalPremises m s) (u : Critiques.SupplementPremises m s)
    (j : Critiques.JudgmentPremises m s z) :
    ∃ (C : Unit → Task D → Prop) (r : Grounds Unit) (a : Method D Unit),
      Uplus C ∧ Nonempty (Reading C (fun _ => 0) (fun _ => []) m s k d r a z) := by
  have au := (Critiques.practical p).q07.1
  refine ⟨fun _ _ => True, ⟨fun _ => False, fun _ => False, fun _ => True⟩,
    ⟨fun _ _ => False, fun _ _ => False, fun _ _ => True, fun _ _ => True⟩,
    fun _ _ _ => ⟨(),trivial,trivial,fun _ _ => trivial⟩, ⟨?_⟩⟩
  exact ⟨m.apperception s, m.apperception s,
    fun x hx _ _ => t.unity.a2 x hx, fun _ h => h, fun _ _ h => h,
    t.unity.d1, t.unity.d2, t.d3, t.d4, fun _ h _ => h, fun _ h _ => h,
    fun _ => Or.inr trivial, fun _ _ _ _ _ => au, p.p3, fun _ _ h _ => h,
    fun _ _ h _ => h, fun _ _ => Or.inr trivial, fun _ _ => Or.inr trivial,
    j.j1, fun l _ h _ _ => j.j2 l h, t.time, j.passage,
    ⟨t.a1,t.t1,t.time.t2,t.time.t3,t.t4,t.t5,t.a3,t.r1,p.p0,p.p1,p.p2,
     u.l1,u.l2,u.l3,u.l4,u.l5,j.j3,j.j4,j.j5,j.j6,t.i1,t.i2,t.s1,t.s2,j.k1,j.k2⟩,
    ⟨u.h1,u.h2,u.h3,p.g1,p.g2,p.g3,p.g4,p.g5,p.g6,p.g7,p.g8⟩⟩

end Article

