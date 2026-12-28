import PhilosophyLean.FregeRussellBooks

namespace Synthesis.Frege
open PhilosophyLean.Frege PhilosophyLean.Frege.Book

variable {A : Type}

/-- §§68, 73. Only the families actually obtained by equinumerosity
are reidentified as objects. The interpretation is explicit. -/
structure Representatives (A : Type) where
  rep : {e : (A → Prop) → Prop // ∃ f, numberExtension f = e} → A
  inj : ∀ x y, rep x = rep y → x = y

variable (r : Representatives A)

def num (F : A → Prop) := r.rep ⟨numberExtension F,F,rfl⟩
def zero := num r (fun a => a ≠ a)
def step (m n : A) :=
  ∃ (F : A → Prop) (a : A), F a ∧ num r (without F a) = m ∧ num r F = n
def initial (n x : A) := Reach (step r) x n
def natural (n : A) := Reach (step r) (zero r) n

theorem numberIdentity (F G : A → Prop) :
    num r F = num r G ↔ Equinumerous F G := by
  constructor
  · intro eq
    exact equinumerousOfEqualNumberExtensions (congrArg Subtype.val (r.inj _ _ eq))
  · intro h
    exact congrArg r.rep (subEquality (equalNumberExtensions h))

theorem countZero (F : A → Prop) : num r F = zero r ↔ ∀ x, ¬ F x := by
  constructor
  · intro eq x hx
    obtain ⟨m⟩ := (numberIdentity r F (fun a => a ≠ a)).mp eq
    obtain ⟨y,_⟩ := m.hasRight ⟨x,hx⟩
    exact y.property rfl
  · intro empty
    exact congrArg (num r) (funext fun x => propext
      ⟨fun h => (empty x h).elim, fun h => (h rfl).elim⟩)

theorem startsAtZero :
    (∀ x, ¬ step r x (zero r)) ∧ step r (zero r) (num r (fun a => a = zero r)) := by
  constructor
  · rintro _ ⟨F,a,ha,_,h⟩
    exact (countZero r F).mp h a ha
  · exact ⟨fun a => a = zero r,zero r,rfl,(countZero r _).mpr (fun _ h => h.2 h.1),rfl⟩

theorem twoDirections {a b c : A} :
    (step r a b → step r a c → b = c) ∧
    (step r b a → step r c a → b = c) := by
  constructor
  · rintro ⟨F,x,hx,fx,rfl⟩ ⟨G,y,hy,gy,rfl⟩
    exact (numberIdentity r F G).mpr
      (restorePoint hx hy ((numberIdentity r _ _).mp (fx.trans gy.symm)))
  · rintro ⟨F,x,hx,rfl,fx⟩ ⟨G,y,hy,rfl,gy⟩
    exact (numberIdentity r _ _).mpr
      (cancelPoint hx hy ((numberIdentity r F G).mp (fx.trans gy.symm)))

theorem noReturn {a : A} (h : natural r a) : ¬ Follows (step r) a a := by
  apply reachInduction h (fun x => ¬ Follows (step r) x x)
  · intro cycle
    obtain ⟨x,_,s⟩ := lastEdge cycle
    exact (startsAtZero r).1 x s
  · intro d t ih e cycle
    obtain ⟨k,path,s⟩ := lastEdge cycle
    have eq := (twoDirections r).2 e s
    subst k
    exact ih (prepend e path)

theorem deleteLast {d a : A} (ha : natural r a) (e : step r d a) :
    without (initial r a) a = initial r d := by
  funext x
  apply propext
  constructor
  · rintro ⟨path,ne⟩
    obtain ⟨y,part,last⟩ := lastEdge (path.resolve_left ne)
    have eq := (twoDirections r).2 last e
    exact eq ▸ part
  · intro path
    refine ⟨Or.inr (reachStep path e),?_⟩
    intro atEnd
    subst x
    exact noReturn r ha (reachStep path e)

theorem countSegment {n : A} (hn : natural r n) :
    step r n (num r (initial r n)) := by
  suffices natural r n ∧ step r n (num r (initial r n)) from this.2
  apply reachInduction hn (fun a => natural r a ∧ step r a (num r (initial r a)))
  · have eq : initial r (zero r) = (fun a => a = zero r) := by
      funext x
      apply propext
      refine ⟨?_,Or.inl⟩
      rintro (same|path)
      · exact same
      · obtain ⟨y,_,s⟩ := lastEdge path
        exact ((startsAtZero r).1 y s).elim
    rw [eq]
    exact ⟨Or.inl rfl,(startsAtZero r).2⟩
  · intro d a ih e
    have ha : natural r a := Or.inr (reachStep ih.1 e)
    refine ⟨ha,initial r a,a,Or.inl rfl,?_,rfl⟩
    rw [deleteLast r ha e]
    exact (twoDirections r).1 ih.2 e

theorem moveOnePlace :
    Equinumerous (natural r) (without (natural r) (zero r)) := by
  refine ⟨{ relates := fun x y => step r x.val y.val
            hasRight := ?_
            hasLeft := ?_
            uniqueRight := fun s t => subEquality ((twoDirections r).1 s t)
            uniqueLeft := fun s t => subEquality ((twoDirections r).2 s t) }⟩
  · intro x
    have s := countSegment r x.property
    exact ⟨⟨_,Or.inr (reachStep x.property s),fun e =>
      (startsAtZero r).1 _ (e ▸ s)⟩,s⟩
  · intro y
    obtain ⟨d,p,s⟩ := lastEdge (y.property.1.resolve_left (Ne.symm y.property.2))
    exact ⟨⟨d,p⟩,s⟩

theorem numberOfFinite :
    step r (num r (natural r)) (num r (natural r)) ∧
    ¬ natural r (num r (natural r)) := by
  have eq := (numberIdentity r _ _).mpr (moveOnePlace r)
  have s : step r (num r (natural r)) (num r (natural r)) :=
    ⟨natural r,zero r,Or.inl rfl,eq.symm,rfl⟩
  exact ⟨s,fun h => noReturn r h (edge s)⟩

end Synthesis.Frege
