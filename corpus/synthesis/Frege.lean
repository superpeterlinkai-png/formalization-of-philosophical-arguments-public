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

theorem oneObject (F : A → Prop) :
    num r F = num r (fun x => x = zero r) ↔
      ∃ a, F a ∧ ∀ x, F x → x = a := by
  have one := (startsAtZero r).2
  constructor
  · intro eq
    have nonempty : ∃ a, F a := by
      apply Classical.byContradiction
      intro empty
      have h := (countZero r F).mpr (fun x hx => empty ⟨x,hx⟩)
      exact (startsAtZero r).1 _ ((eq.symm.trans h) ▸ one)
    obtain ⟨a,ha⟩ := nonempty
    have s : step r (num r (without F a)) (num r (fun x => x = zero r)) :=
      ⟨F,a,ha,rfl,eq⟩
    have h := (countZero r _).mp ((twoDirections r).2 s one)
    exact ⟨a,ha,fun x hx => Classical.byContradiction (fun ne => h x ⟨hx,ne⟩)⟩
  · rintro ⟨a,ha,only⟩
    have empty := (countZero r (without F a)).mpr (fun x h => h.2 (only x h.1))
    exact (twoDirections r).1 ⟨F,a,ha,empty,rfl⟩ one

theorem earlierNumber (F : A → Prop) :
    num r F ≠ zero r ↔ ∃ m, step r m (num r F) := by
  constructor
  · intro ne
    apply Classical.byContradiction
    intro none
    exact ne ((countZero r F).mpr (fun a h => none ⟨_,F,a,h,rfl,rfl⟩))
  · rintro ⟨m,s⟩ eq
    exact (startsAtZero r).1 m (eq ▸ s)

section Sequence

variable {R : A → A → Prop} {x y z : A}

theorem inheritsAlong {P : A → Prop} (p : P x) (h : Hereditary R P)
    (f : Follows R x y) : P y :=
  f P (fun z e => h x z p e) h

theorem firstStep (e : R x y) : Follows R x y := edge e

theorem followsHereditary (R : A → A → Prop) (x : A) :
    Hereditary R (Follows R x) :=
  fun _ _ f e => followStep f e

theorem joinPaths (p : Follows R x y) (q : Follows R y z) : Follows R x z :=
  inheritsAlong p (followsHereditary R x) q

theorem extendPath (p : Reach R x y) (e : R y z) : Follows R x z := by
  rcases p with rfl|p
  · exact firstStep e
  · exact followsHereditary R x y z p e

end Sequence

theorem transmission (P : A → Prop) {a b : A}
    (p : P a) (her : Hereditary (step r) P) (path : Reach (step r) a b) : P b := by
  rcases path with eq|f
  · exact eq ▸ p
  · exact inheritsAlong p her f

theorem fromZero (P : A → Prop) (base : P (zero r))
    (her : Hereditary (step r) P) : ∀ n, natural r n → P n :=
  fun _ path => transmission r P base her path

theorem finalLink {a b : A} :
    Follows (step r) a b ↔ ∃ d, Reach (step r) a d ∧ step r d b := by
  constructor
  · intro h
    apply h (fun y => ∃ d, Reach (step r) a d ∧ step r d y)
    · exact fun _ e => ⟨a,Or.inl rfl,e⟩
    · rintro _ _ ⟨d,p,e⟩ f
      exact ⟨_,Or.inr (extendPath p e),f⟩
  · rintro ⟨d,p,e⟩
    exact extendPath p e

theorem noReturn {a : A} (h : natural r a) : ¬ Follows (step r) a a := by
  refine fromZero r (fun x => ¬ Follows (step r) x x) ?_ ?_ a h
  · intro cycle
    obtain ⟨x,_,s⟩ := (finalLink r).mp cycle
    exact (startsAtZero r).1 x s
  · intro d t ih e cycle
    obtain ⟨k,path,s⟩ := (finalLink r).mp cycle
    have eq := (twoDirections r).2 e s
    subst k
    apply ih
    rcases path with eq|f
    · subst t
      exact firstStep e
    · exact joinPaths (firstStep e) f

theorem deleteLast {d a : A} (ha : natural r a) (e : step r d a) :
    without (initial r a) a = initial r d := by
  funext x
  apply propext
  constructor
  · rintro ⟨path,ne⟩
    obtain ⟨y,part,last⟩ := (finalLink r).mp (path.resolve_left ne)
    have eq := (twoDirections r).2 last e
    exact eq ▸ part
  · intro path
    refine ⟨Or.inr (extendPath path e),?_⟩
    intro atEnd
    subst x
    exact noReturn r ha (extendPath path e)

theorem countSegment {n : A} (hn : natural r n) :
    step r n (num r (initial r n)) := by
  suffices natural r n ∧ step r n (num r (initial r n)) from this.2
  refine fromZero r (fun a => natural r a ∧ step r a (num r (initial r a))) ?_ ?_ n hn
  · have eq : initial r (zero r) = (fun a => a = zero r) := by
      funext x
      apply propext
      refine ⟨?_,Or.inl⟩
      rintro (same|path)
      · exact same
      · obtain ⟨y,_,s⟩ := (finalLink r).mp path
        exact ((startsAtZero r).1 y s).elim
    dsimp only
    rw [eq]
    exact ⟨Or.inl rfl,(startsAtZero r).2⟩
  · intro d a ih e
    have ha : natural r a := Or.inr (extendPath ih.1 e)
    refine ⟨ha,initial r a,a,Or.inl rfl,?_,rfl⟩
    rw [deleteLast r ha e]
    exact (twoDirections r).1 ih.2 e

theorem finiteSuccessor {n : A} (h : natural r n) :
    natural r (num r (initial r n)) ∧ num r (initial r n) ≠ n ∧
    ∀ x, step r n x ↔ x = num r (initial r n) := by
  have s := countSegment r h
  refine ⟨Or.inr (extendPath h s),?_,?_⟩
  · intro eq
    rw [eq] at s
    exact noReturn r h (firstStep s)
  exact fun x => ⟨fun t => (twoDirections r).1 t s,fun eq => eq.symm ▸ s⟩

theorem moveOnePlace :
    Equinumerous (natural r) (without (natural r) (zero r)) := by
  refine ⟨{ relates := fun x y => step r x.val y.val
            hasRight := ?_
            hasLeft := ?_
            uniqueRight := fun s t => subEquality ((twoDirections r).1 s t)
            uniqueLeft := fun s t => subEquality ((twoDirections r).2 s t) }⟩
  · intro x
    obtain ⟨h,_,unique⟩ := finiteSuccessor r x.property
    have s := (unique _).mpr rfl
    exact ⟨⟨_,h,fun e =>
      (startsAtZero r).1 _ (e ▸ s)⟩,s⟩
  · intro y
    obtain ⟨d,p,s⟩ := (finalLink r).mp (y.property.1.resolve_left (Ne.symm y.property.2))
    exact ⟨⟨d,p⟩,s⟩

theorem numberOfFinite :
    step r (num r (natural r)) (num r (natural r)) ∧
    ¬ natural r (num r (natural r)) := by
  have eq := (numberIdentity r _ _).mpr (moveOnePlace r)
  have s : step r (num r (natural r)) (num r (natural r)) :=
    ⟨natural r,zero r,Or.inl rfl,eq.symm,rfl⟩
  exact ⟨s,fun h => noReturn r h (firstStep s)⟩

theorem recognizeInfinite (F : A → Prop) :
    (num r F = num r (natural r) ↔ Equinumerous F (natural r)) ∧
    (Equinumerous F (natural r) → ¬ natural r (num r F)) := by
  have e := numberIdentity r F (natural r)
  refine ⟨e,fun h => ?_⟩
  rw [e.mpr h]
  exact (numberOfFinite r).2

theorem sameArgument {x y : A} (eq : x = y) (P : A → Prop) :
    P x ↔ P y := by rw [eq]

theorem substituteNumber (F G : A → Prop) :
    Equinumerous F G ↔ ∀ P : A → Prop, P (num r F) ↔ P (num r G) := by
  constructor
  · intro h
    exact sameArgument ((numberIdentity r F G).mpr h)
  · intro h
    exact (numberIdentity r F G).mp ((h (fun x => num r F = x)).mp rfl)

theorem countAgain (F G : A → Prop) (eq : Equinumerous F G)
    (hn : natural r (num r F)) :
    natural r (num r G) ∧ step r (num r G) (num r (initial r (num r F))) ∧
      num r (initial r (num r F)) = num r (initial r (num r G)) := by
  have sub := (substituteNumber r F G).mp eq
  have hg := (sub (natural r)).mp hn
  have next := (sub (fun x => step r x (num r (initial r (num r F))))).mp
    (countSegment r hn)
  exact ⟨hg,next,(twoDirections r).1 next (countSegment r hg)⟩


theorem indirectReplacement {Clause Thought : Type} (T : Clause → Thought)
    (B : Thought → Prop) {p q : Clause} (h : T p = T q) :
    B (T p) ↔ B (T q) := sameArgument h B

theorem numberMembership {F G : A → Prop} (h : num r F = num r G) :
    ∀ H, Equinumerous H F ↔ Equinumerous H G := by
  intro H
  rw [← numberIdentity r H F, ← numberIdentity r H G, h]

variable (e : (A → Prop) → A)

def diagonal (x : A) := ∃ G, e G = x ∧ ¬ G x
def d := e (diagonal e)

theorem diagonalInstance (h : ¬ diagonal e (d e)) : diagonal e (d e) :=
  ⟨diagonal e, rfl, h⟩

theorem exceptionAtExtension :
    ∃ G, e G = d e ∧ diagonal e (d e) ∧ ¬ G (d e) := by
  have hd : diagonal e (d e) :=
    Classical.byContradiction fun h => h (diagonalInstance e h)
  obtain ⟨G,h,hn⟩ := hd
  exact ⟨G,h,⟨G,h,hn⟩,hn⟩

theorem failureOfVb :
    ¬∀ P Q, e P = e Q → ∀ x, P x ↔ Q x := by
  obtain ⟨G,h,hD,hG⟩ := exceptionAtExtension e
  exact fun vb => hG ((vb G (diagonal e) h (d e)).mpr hD)

end Synthesis.Frege
