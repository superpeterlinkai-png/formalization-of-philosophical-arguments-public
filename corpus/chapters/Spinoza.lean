/-
  Spinoza, Ethica I. A conditional reconstruction.
  X ranges over candidates. A term of type X does not entail actual existence.
  D = definition, A = basic principle, P = proposition.
-/
namespace Roundtrip.Spinoza

structure P1Lang (X : Type) (A : Type) (E : Type) where
  god : X
  actual : X → Prop
  conceivable : X → Prop
  absentConceivable : X → Prop
  inOf : X → X → Prop
  through : X → X → Prop
  causes : X → X → Prop
  selfCause : X → Prop
  entailsBeing : X → Prop
  attr : X → A → Prop
  express : X → A → Prop
  essence : X → E
  identifies : A → E
  onlyModes : X → X → Prop

/-- D3. Through marks constitutive dependence of conception. -/
def P1Lang.Sub {X A E : Type} (m : P1Lang X A E) (x : X) := m.inOf x x ∧ m.through x x ∧ ∀ y, m.through x y → y = x
/-- D5, with a substantial bearer made explicit as in the proof of P15. -/
def P1Lang.Mode {X A E : Type} (m : P1Lang X A E) (x : X) :=
  ∃ y, m.Sub y ∧ x ≠ y ∧ m.inOf x y ∧ m.through x y

def P1Lang.Diff {X A E : Type} (m : P1Lang X A E) (x y : X) := ∃ a, ¬(m.attr x a ↔ m.attr y a)
def P1Lang.Necessary {X A E : Type} (m : P1Lang X A E) (x : X) := ¬m.absentConceivable x

/-- Extra reading of D4. One attribute determines an essence across bearers. -/
def P1Lang.Key {X A E : Type} (m : P1Lang X A E) := ∀ x a, m.Sub x → m.attr x a → m.essence x = m.identifies a

/-- These local assumptions have different textual standing. In particular
    division, discard, grounds, and realize are reconstruction choices. -/
structure P1Base {X A E : Type} (m : P1Lang X A E) : Prop where
  d1 : ∀ x, m.selfCause x ↔ m.entailsBeing x
  d6 : m.Sub m.god
  covers : ∀ x a, m.Sub x → m.attr x a → m.attr m.god a
  hasAttr : ∀ x, m.Sub x → ∃ a, m.attr x a
  division : ∀ x, m.actual x ∨ m.conceivable x → m.Sub x ∨ m.Mode x
  a4 : ∀ y x, m.causes y x → m.through x y
  a7 : ∀ x, m.absentConceivable x → ¬m.entailsBeing x
  exhaust : ∀ x y, m.actual x → m.actual y → m.Sub x → m.Sub y →
    (∀ a, m.attr x a ↔ m.attr y a) → ¬ m.onlyModes x y → x = y
  discard : ∀ x y, m.Sub x → m.Sub y → ¬m.onlyModes x y
  profile : ∀ x y, m.Sub x → m.Sub y → m.essence x = m.essence y →
    ∀ a, m.attr x a ↔ m.attr y a
  grounds : ∀ x, m.Sub x → m.selfCause x ∨ ∃ y, y ≠ x ∧ m.causes y x
  realize : ∀ x, m.Necessary x → m.actual x

-- Ip1. Priority is read as asymmetric conceptual dependence.
theorem p1Priority {X A E : Type} {m : P1Lang X A E} {x : X} (mode : m.Mode x) :
    ∃ y, m.Sub y ∧ m.inOf x y ∧ m.through x y ∧ ¬ m.through y x := by
  obtain ⟨y, sy, ne, inside, dep⟩ := mode
  exact ⟨y, sy, inside, dep, fun back => ne (sy.2.2 x back)⟩

-- Ip2. "Common" is restricted to a shared attribute or dependence
-- of one substantial concept on the other. D3 by itself fixes no such scope.
theorem p1Apart {X A E : Type} {m : P1Lang X A E} (h : P1Base m)
    (common : X → X → Prop)
    (scope : ∀ y x, common y x →
      (∃ a, m.attr y a ∧ m.attr x a) ∨ m.through y x ∨ m.through x y)
    {y x : X} (sy : m.Sub y) (sx : m.Sub x)
    (disjoint : ¬ ∃ a, m.attr y a ∧ m.attr x a) : ¬ common y x := by
  have ne : y ≠ x := by
    intro e
    obtain ⟨a,ha⟩ := h.hasAttr y sy
    exact disjoint ⟨a,ha,e ▸ ha⟩
  intro c
  rcases scope y x c with share | left | right
  · exact disjoint share
  · exact ne (sy.2.2 x left).symm
  · exact ne (sx.2.2 y right)

-- Ip3. A5 and A4 concern the same reading of conceptual involvement.
theorem p1NoCommon {X A E : Type} {m : P1Lang X A E} (h : P1Base m)
    (common : X → X → Prop) (a5 : ∀ y x, ¬ common y x → ¬ m.through x y)
    {y x : X} (apart : ¬ common y x) : ¬ m.causes y x :=
  fun edge => a5 y x apart (h.a4 y x edge)

-- Ip4. The criterion is local to the two actual substances under comparison.
-- The next step of Ip5 will dismiss a purely modal distinction. Neither
-- that dismissal nor the rest of the Part I assumptions is used here.
theorem p1Distinction {X A E : Type} {m : P1Lang X A E} {x y : X}
    (ex : m.actual x) (ey : m.actual y) (sx : m.Sub x) (sy : m.Sub y)
    (exhaust : m.actual x → m.actual y → m.Sub x → m.Sub y →
      (∀ a, m.attr x a ↔ m.attr y a) → ¬ m.onlyModes x y → x = y)
    (ne : x ≠ y) : m.Diff x y ∨ m.onlyModes x y := by
  apply Classical.or_iff_not_imp_left.mpr
  intro same
  apply Classical.byContradiction
  intro no
  exact ne (exhaust ex ey sx sy (fun a => Classical.byContradiction (fun h => same ⟨a,h⟩)) no)

-- P4, with the dismissal of purely modal differences in the proof of P5.
theorem p1Distinguish {X A E : Type} {m : P1Lang X A E} (h : P1Base m) {x y : X} (ex : m.actual x) (ey : m.actual y)
    (sx : m.Sub x) (sy : m.Sub y) (ne : x ≠ y) : m.Diff x y :=
  (p1Distinction ex ey sx sy (h.exhaust x y) ne).resolve_right (h.discard x y sx sy)

-- Two profiles can differ and yet overlap. The extra Key hypothesis matters.
theorem p1Shared {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key) {x y : X} {a : A}
    (ex : m.actual x) (ey : m.actual y) (sx : m.Sub x) (sy : m.Sub y)
    (hx : m.attr x a) (hy : m.attr y a) : x = y := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨b, mismatch⟩ := p1Distinguish h ex ey sx sy ne
  have eq := (key x a sx hx).trans (key y a sy hy).symm
  exact mismatch (h.profile x y sx sy eq b)

-- Ip6, main route. The Ip2 bridge concerns disjoint attribute profiles.
theorem p1NoProduction {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (common : X → X → Prop) (a5 : ∀ y x, ¬ common y x → ¬ m.through x y)
    (scope : ∀ y x, common y x →
      (∃ a, m.attr y a ∧ m.attr x a) ∨ m.through y x ∨ m.through x y)
    {y x : X} (ey : m.actual y) (ex : m.actual x)
    (sy : m.Sub y) (sx : m.Sub x) (ne : y ≠ x) : ¬ m.causes y x := by
  apply p1NoCommon h common a5
  apply p1Apart h common scope sy sx
  rintro ⟨a, ay, ax⟩
  exact ne (p1Shared h key ey ex sy sx ay ax)

-- P6 cor., alternative proof via A4 and D3. It does not invoke P5.
theorem p1External {X A E : Type} {m : P1Lang X A E} (h : P1Base m) {x y : X} (sx : m.Sub x)
    (ne : y ≠ x) : ¬m.causes y x :=
  fun cause => ne (sx.2.2 y (h.a4 y x cause))

theorem p1Being {X A E : Type} {m : P1Lang X A E} (h : P1Base m) {x : X} (sx : m.Sub x) : m.entailsBeing x := by
  apply (h.d1 x).mp
  rcases h.grounds x sx with self | ⟨y,ne,cause⟩
  · exact self
  · exact False.elim (p1External h sx ne cause)

-- P11, first demonstration. A7 concerns conceiving non-existence.
theorem p1Necessity {X A E : Type} {m : P1Lang X A E} (h : P1Base m) {x : X} (sx : m.Sub x) : m.Necessary x :=
  fun deny => h.a7 x deny (p1Being h sx)

-- Ip8. Finitude is limitation by a distinct bearer of the same kind.
theorem p1Unbounded {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (finite : X → Prop)
    (limit : ∀ x, m.Sub x → finite x → ∃ y a, m.Sub y ∧ y ≠ x ∧ m.attr y a ∧ m.attr x a)
    {x : X} (sx : m.Sub x) : ¬ finite x := by
  intro fin
  obtain ⟨y, a, sy, ne, ay, ax⟩ := limit x sx fin
  exact ne (p1Shared h key (h.realize y (p1Necessity h sy)) (h.realize x (p1Necessity h sx)) sy sx ay ax)

-- Ip9. Reality is compared by strict inclusion of expressed determinations.
-- The conclusion is an inclusion order, not a comparison of cardinalities.
theorem p1Reality {X A E : Type} (m : P1Lang X A E) (reality : X → E → Prop)
    (name : E → A) (expresses : ∀ x e, reality x e ↔ m.attr x (name e))
    (full : ∀ x a, m.attr x a → ∃ e, name e = a)
    {x y : X} (extendBy : ∀ e, reality x e → reality y e)
    (extra : ∃ e, reality y e ∧ ¬ reality x e) :
    (∀ a, m.attr x a → m.attr y a) ∧ ∃ a, m.attr y a ∧ ¬ m.attr x a := by
  obtain ⟨e,yes,no⟩ := extra
  refine ⟨?_, name e, (expresses y e).1 yes, fun hx => no ((expresses x e).2 hx)⟩
  intro a ha
  obtain ⟨b,rfl⟩ := full x a ha
  exact (expresses y b).1 (extendBy b ((expresses x b).2 ha))

-- Ip10. Independence of an attribute from other attributes is separate
-- from the question whether two attributes belong to one substance.
theorem p1Attribute {X A E : Type} {m : P1Lang X A E}
    (needs : A → A → Prop)
    (transfer : ∀ y a b, m.attr y a → needs a b → b ≠ a →
      ∃ z, z ≠ y ∧ m.through y z)
    {x : X} {a : A} (sx : m.Sub x) (ha : m.attr x a) :
    ∀ b, needs a b → b = a := by
  intro b req
  apply Classical.byContradiction
  intro ne
  obtain ⟨z,diff,dep⟩ := transfer x a b ha req ne
  exact diff (sx.2.2 z dep)

theorem p1God {X A E : Type} {m : P1Lang X A E} (h : P1Base m) : m.Necessary m.god := p1Necessity h h.d6

-- Ip12. If the parts retain substantial nature, production by the
-- whole is external production. Otherwise partition threatens existence.
theorem p1Partition {X A E : Type} {m : P1Lang X A E} (h : P1Base m)
    {x : X} (sx : m.Sub x) (entailsDivision : A → Prop)
    (dilemma : ∀ a, m.attr x a → entailsDivision a →
        (∃ y, m.Sub y ∧ x ≠ y ∧ m.causes x y) ∨ m.absentConceivable x) :
    ∀ a, m.attr x a → ¬ entailsDivision a := by
  intro a ha d
  rcases dilemma a ha d with ⟨y,sy,ne,c⟩ | loss
  · exact p1External h sy ne c
  · exact p1Necessity h sx loss

-- Ip13 asks whether the parts retain absolutely infinite nature.
-- The step from losing that nature to conceivable absence is in casesOfDivision.
theorem p1Indivisible {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (division : Prop)
    (casesOfDivision : division → (∃ x y a, m.Sub x ∧ m.Sub y ∧ x ≠ y ∧ m.attr x a ∧ m.attr y a)
      ∨ m.absentConceivable m.god) : ¬ division := by
  intro d
  rcases casesOfDivision d with ⟨x,y,a,sx,sy,ne,ax,ay⟩ | loss
  · exact ne (p1Shared h key (h.realize _ (p1Necessity h sx)) (h.realize _ (p1Necessity h sy)) sx sy ax ay)
  · exact p1God h loss

-- P14 first part. P11 supplies actuality only through the 'realize' rule.
theorem p1Actual {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key) {x : X}
    (ex : m.actual x) (sx : m.Sub x) : x = m.god := by
  obtain ⟨a,ha⟩ := h.hasAttr x sx
  exact p1Shared h key ex (h.realize _ (p1God h)) sx h.d6 ha (h.covers x a sx ha)

theorem p1Unique {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key) {x : X}
    (sx : m.Sub x) (given : m.actual x ∨ m.conceivable x) : x = m.god := by
  rcases given with ex | _
  · exact p1Actual h key ex sx
  · exact p1Actual h key (h.realize x (p1Necessity h sx)) sx

-- One bearer supplies both relations. They are distinct from identity.
theorem p1Dependence {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key) {x : X}
    (given : m.actual x ∨ m.conceivable x) : m.inOf x m.god ∧ m.through x m.god := by
  rcases h.division x given with sx | ⟨y,sy,_,inh,dep⟩
  · exact (p1Unique h key sx given) ▸ (show m.inOf x x ∧ m.through x x from ⟨sx.1,sx.2.1⟩)
  · have eq := p1Actual h key (h.realize y (p1Necessity h sy)) sy
    exact eq ▸ (show m.inOf x y ∧ m.through x y from ⟨inh,dep⟩)

-- Ip15. The two projections below restrict the stronger result to the stated clauses.
theorem p1Clauses {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key) :
    (∀ x, m.actual x → m.inOf x m.god) ∧
    (∀ x, m.conceivable x → m.through x m.god) :=
  ⟨fun _ ex => (p1Dependence h key (.inl ex)).1, fun _ c => (p1Dependence h key (.inr c)).2⟩

-- The label true represents God. The other label represents a mode in
-- one sample and a second substance in the other. God has every index. That
-- second substance has every positive one, so both profiles can be infinite.
def p1Sample (two : Bool) : P1Lang Bool Nat Bool where
  god := true
  actual := fun _ => True
  conceivable := fun _ => True
  absentConceivable := fun x => (x || two) = false
  inOf := fun x y => y = (x || !two)
  through := fun x y => y = (x || !two)
  causes := fun y x => y = (x || !two)
  selfCause := fun x => (x || two) = true
  entailsBeing := fun x => (x || two) = true
  attr := fun x a => x = true ∨ (two = true ∧ a ≠ 0)
  express := fun x a => x = false ∧ a = 0
  essence := id
  identifies := fun _ => true
  onlyModes := fun _ _ => False

theorem p1Variants (two : Bool) : P1Base (p1Sample two) := {
  d1 := fun _ => Iff.rfl
  d6 := by simp [P1Lang.Sub, p1Sample]
  covers := fun _ _ _ _ => .inl rfl
  hasAttr := by
    intro x sx
    refine ⟨1, ?_⟩
    cases two <;> cases x <;> simp_all [P1Lang.Sub, p1Sample]
  division := by
    intro x _
    cases two <;> cases x
    · exact .inr ⟨true, by simp [P1Lang.Sub, p1Sample], Bool.false_ne_true, rfl, rfl⟩
    all_goals left; simp [P1Lang.Sub, p1Sample]
  a4 := fun _ _ c => c
  a7 := by
    intro x no yes
    exact Bool.false_ne_true (no.symm.trans yes)
  exhaust := by
    intro x y _ _ _ _ eq _
    have zero := eq 0
    cases x <;> cases y <;> simp_all [p1Sample]
  discard := fun _ _ _ _ f => f
  profile := by
    intro x y _ _ e a
    change x = y at e
    cases e
    exact Iff.rfl
  grounds := by
    intro x sx
    left
    cases two <;> cases x <;> simp_all [P1Lang.Sub, p1Sample]
  realize := fun _ _ => trivial
}

-- All P1Base premises hold, as does P11. Without Key, P5, P14 and the
-- existence clause of P15 can fail together.
theorem p1Overlap :
    P1Base (p1Sample true) ∧ ¬(p1Sample true).Key ∧ (p1Sample true).Necessary (p1Sample true).god ∧
    (∃ x, (p1Sample true).Sub x ∧ (p1Sample true).actual x ∧ x ≠ (p1Sample true).god ∧
      (∃ a, (p1Sample true).attr x a ∧ (p1Sample true).attr (p1Sample true).god a) ∧ ¬(p1Sample true).inOf x (p1Sample true).god) := by
  have sub : (p1Sample true).Sub false := by simp [P1Lang.Sub, p1Sample]
  have atOne : (p1Sample true).attr false 1 := .inr ⟨rfl, by decide⟩
  exact ⟨p1Variants true, fun k => Bool.false_ne_true (k false 1 sub atOne), p1God (p1Variants true),
    false, sub, trivial, Bool.false_ne_true, ⟨1,atOne,.inl rfl⟩, Ne.symm Bool.false_ne_true⟩

-- Replacing the chosen lookup table cannot mend this example. Attribute
-- 1 would have to identify both true and false as a single essence.
theorem p1NoKey :
    ¬∃ f : Nat → Bool, ∀ x a, (p1Sample true).Sub x → (p1Sample true).attr x a → (p1Sample true).essence x = f a := by
  intro ⟨f,h⟩
  have s : (p1Sample true).Sub false := by simp [P1Lang.Sub, p1Sample]
  have a : false = f 1 := h false 1 s (.inr ⟨rfl, by decide⟩)
  have b : true = f 1 := h true 1 (p1Variants true).d6 (.inl rfl)
  exact Bool.false_ne_true (a.trans b.symm)

-- A nontrivial positive instance with a mode different from God.
theorem p1DistinctMode :
    P1Base (p1Sample false) ∧ (p1Sample false).Key ∧
    (∃ x, (p1Sample false).Mode x ∧ x ≠ (p1Sample false).god ∧ (p1Sample false).actual x ∧ (p1Sample false).inOf x (p1Sample false).god ∧ (p1Sample false).through x (p1Sample false).god) := by
  have k : (p1Sample false).Key := by
    intro x a _ attr
    exact attr.elim id (fun no => False.elim (Bool.false_ne_true no.1))
  have md : (p1Sample false).Mode false :=
    ⟨true, (p1Variants false).d6, Bool.false_ne_true, rfl, rfl⟩
  exact ⟨p1Variants false, k, false, md, Bool.false_ne_true, trivial,
    p1Dependence (p1Variants false) k (x := false) (.inl trivial)⟩
/-- Ip16. The link between a property deduced from a definition and
    an effect is explicit. "covers" is stronger than an infinite supply. -/
structure P1Flow {X A E : Type} (m : P1Lang X A E) where
  field : X → Prop
  property : A → X → Prop
  follows : X → Prop
  covers : ∀ x, field x → ∃ a, m.attr m.god a ∧ property a x
  deduction : ∀ a x, m.attr m.god a → property a x → follows x
  efficient : ∀ x, follows x → m.causes m.god x
  included : ∀ x, m.actual x → field x

theorem p1Consequence {X A E : Type} {m : P1Lang X A E} (f : P1Flow m)
    {x : X} (understood : f.field x) : f.follows x ∧ m.causes m.god x := by
  obtain ⟨a, attr, prop⟩ := f.covers x understood
  have follows := f.deduction a x attr prop
  exact ⟨follows, f.efficient x follows⟩

-- Infinitely many distinct outputs need not exhaust a domain.
theorem p1Omission :
    ∃ output : Nat → Nat, (∀ i j, output i = output j → i = j) ∧
      ∃ x, ∀ i, output i ≠ x := by
  exact ⟨Nat.succ, fun _ _ e => Nat.succ.inj e, 0, Nat.succ_ne_zero⟩

-- Ip17 and D7. "Forces" means constraint by something outside God.
theorem p1NoConstraint {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (f : P1Flow m) (forces : X → Prop)
    (outside : ∀ x, forces x → m.actual x ∧ ¬ m.inOf x m.god) :
    m.Necessary m.god ∧ (∀ x, f.field x → f.follows x) ∧ ¬ ∃ x, forces x := by
  refine ⟨p1God h, fun _ hx => (p1Consequence f hx).1, ?_⟩
  rintro ⟨x,hx⟩
  exact (outside x hx).2 ((p1Clauses h key).1 x (outside x hx).1)

theorem p1Immanent {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (f : P1Flow m) :
    (∀ x, m.actual x → m.causes m.god x ∧ m.inOf x m.god) ∧
    ¬ ∃ y, m.actual y ∧ m.Sub y ∧ y ≠ m.god := by
  refine ⟨fun x ex => ⟨(p1Consequence f (f.included x ex)).2, (p1Clauses h key).1 x ex⟩, ?_⟩
  rintro ⟨y,ey,sy,ne⟩
  exact ne (p1Actual h key ey sy)

-- Ip19. Eternity is understood by definition, not as endless time.
theorem p1Eternal {X A E : Type} {m : P1Lang X A E} (h : P1Base m)
    (eternal : X → Prop) (timeless : A → Prop)
    (d8 : ∀ x, m.entailsBeing x → eternal x)
    (d4 : ∀ x a, m.Sub x → m.attr x a → eternal x → timeless a) :
    eternal m.god ∧ ∀ a, m.attr m.god a → timeless a := by
  have et := d8 m.god (p1Being h h.d6)
  exact ⟨et,fun a ha => d4 m.god a h.d6 ha et⟩

-- Ip20. Equality of explanatory profiles is weaker than metaphysical identity.
theorem p1Identity {X A E : Type} {m : P1Lang X A E} (h : P1Base m)
    (eternal : X → Prop) (timeless : A → Prop)
    (d8 : ∀ x, m.entailsBeing x → eternal x)
    (d4 : ∀ x a, m.Sub x → m.attr x a → eternal x → timeless a)
    (nature being : A → Prop)
    (natureDef : ∀ a, nature a ↔ m.attr m.god a)
    (beingDef : ∀ a, being a ↔ m.attr m.god a ∧ timeless a) :
    ∀ a, nature a ↔ being a := by
  have et := (p1Eternal h eternal timeless d8 d4).2
  intro a
  rw [natureDef, beingDef]
  exact ⟨fun ha => ⟨ha,et a ha⟩, And.left⟩

-- Ip21 considers the idea of God in thought. The premises limit and time
-- specify how a boundary would leave thought present without this idea.
theorem p1Immediate {W : Type} (source result : W → Prop) (bounded ends : Prop)
    (follows : ∀ w, source w → result w)
    (limit : bounded → ∃ w, source w ∧ ¬ result w)
    (time : ends → ∃ w, source w ∧ ¬ result w) :
    ¬ bounded ∧ ¬ ends := by
  have impossible : ¬ ∃ w, source w ∧ ¬ result w := by
    rintro ⟨w,sw,no⟩
    exact no (follows w sw)
  exact ⟨fun b => impossible (limit b), fun e => impossible (time e)⟩

-- Ip22. The same test applies with the infinite modification present.
theorem p1Mediated {W : Type} (source modification result : W → Prop) (bounded ends : Prop)
    (stable : ∀ w, source w → modification w)
    (follows : ∀ w, source w → modification w → result w)
    (limit : bounded → ∃ w, source w ∧ ¬ result w)
    (time : ends → ∃ w, source w ∧ ¬ result w) :
    ¬ bounded ∧ ¬ ends :=
  p1Immediate source result bounded ends (fun w sw => follows w sw (stable w sw)) limit time

-- Ip23. A necessary infinite mode must be understood through an attribute.
-- The two ways of taking that attribute and the status of an intervening
-- modification are separate premises. No list of finite modes is needed.
theorem p1Origin {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (unlimited : X → Prop) (via immediate : X → A → Prop) (byMode : X → X → A → Prop)
    (viaAttr : ∀ x, m.Mode x → m.through x m.god → unlimited x →
      ∃ a, m.attr m.god a ∧ via x a)
    (routes : ∀ x a, via x a → immediate x a ∨ ∃ y, byMode x y a)
    (middle : ∀ x y a, unlimited x → byMode x y a → m.Mode y ∧ unlimited y)
    {x : X} (md : m.Mode x) (actual : m.actual x) (inf : unlimited x) :
    ∃ a, m.attr m.god a ∧ (immediate x a ∨ ∃ y, byMode x y a ∧ m.Mode y ∧ unlimited y) := by
  obtain ⟨a,ha,v⟩ := viaAttr x md (p1Dependence h key (.inl actual)).2 inf
  refine ⟨a,ha,?_⟩
  rcases routes x a v with direct | ⟨y, mediated⟩
  · exact Or.inl direct
  · exact Or.inr ⟨y, mediated, middle x y a inf mediated⟩

-- Ip24. Existence by essence differs from necessity through another cause.
theorem p1Produced {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (f : P1Flow m) (independent : ∀ y, m.selfCause y → m.Sub y)
    {x : X} (ex : m.actual x) (other : x ≠ m.god) :
    m.causes m.god x ∧ ¬ m.entailsBeing x := by
  exact ⟨((p1Immanent h key f).1 x ex).1,
    fun intrinsic => other (p1Actual h key ex (independent x ((h.d1 x).2 intrinsic)))⟩

-- Ip25 scholium. Represent the essence by an object in the range of
-- infinite intellect. This avoids inferring a converse of Ia4.
theorem p1EssenceCause {X A E : Type} {m : P1Lang X A E} (f : P1Flow m)
    (content : X → X) (within : ∀ x, m.actual x → f.field (content x))
    {x : X} (ex : m.actual x) :
    m.causes m.god x ∧ m.causes m.god (content x) :=
  ⟨(p1Consequence f (f.included x ex)).2,(p1Consequence f (within x ex)).2⟩

-- Ip25c. The mode's bearer is fixed by Ip14.
theorem p1Expression {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    {x : X} (actual : m.actual x) (mode : m.Mode x)
    (rule : ∀ y z, m.Sub z → m.inOf y z → y ≠ z → ∃ a, m.attr z a ∧ m.express y a) :
    ∃ a, m.attr m.god a ∧ m.express x a := by
  obtain ⟨z, sz, ne, _, _⟩ := mode
  have eq := p1Actual h key (h.realize z (p1Necessity h sz)) sz
  exact rule x m.god h.d6 (p1Dependence h key (.inl actual)).1 (eq ▸ ne)
/-- The reason for a particular determination is itself positive.
    W indexes admissible cases keeping the relevant causes in place. -/
structure P1Action {X A E : Type} (m : P1Lang X A E) (D W : Type) where
  determines : X → X → D → Prop
  does : W → X → D → Prop
  holds : W → X → Prop
  assigned : X → D → Prop
  positive : ∀ x d, assigned x d → ∃ r, m.actual r ∧ determines r x d
  persistence : ∀ r, m.causes m.god r → ∀ w, holds w r
  fixed : ∀ r x d, determines r x d → ∀ w, holds w r → does w x d

theorem p1Conditioned {X A E D W : Type} {m : P1Lang X A E}
    (f : P1Flow m) (u : P1Action m D W) (x : X) (d : D) (given : u.assigned x d) :
    ∃ r, m.causes m.god r ∧ u.determines r x d ∧ ∀ w, u.does w x d := by
  obtain ⟨r, er, det⟩ := u.positive x d given
  have cause := (p1Consequence f (f.included r er)).2
  exact ⟨r, cause, det, fun w => u.fixed r x d det w (u.persistence r cause w)⟩

/-- Three possible immediate sources. A bare attribute, an eternal
    modification, or another finite and determinate modification. -/
structure P1Order (X : Type) where
  finite : X → Prop
  infinite : X → Prop
  bare : X → Prop
  mediated : X → Prop
  prior : X → X → Prop
  sources : ∀ x, finite x → bare x ∨ mediated x ∨ ∃ y, finite y ∧ y ≠ x ∧ prior y x
  immediate : ∀ x, bare x → infinite x
  mediate : ∀ x, mediated x → infinite x
  exclude : ∀ x, finite x → ¬ infinite x

-- Ip27. Self-release would require an admissible case without the effect.
theorem p1NoRelease {X A E D W : Type} {m : P1Lang X A E}
    (f : P1Flow m) (u : P1Action m D W) (x : X) (d : D) (given : u.assigned x d)
    (release : Prop) (escape : release → ∃ w, ¬ u.does w x d) : ¬ release := by
  obtain ⟨_,_,_,all⟩ := p1Conditioned f u x d given
  intro r
  obtain ⟨w,no⟩ := escape r
  exact no (all w)

theorem p1Predecessor {X : Type} (o : P1Order X) {x : X} (finite : o.finite x) :
    ∃ y, o.finite y ∧ y ≠ x ∧ o.prior y x := by
  rcases o.sources x finite with a | b | h
  · exact False.elim (o.exclude x finite (o.immediate x a))
  · exact False.elim (o.exclude x finite (o.mediate x b))
  · exact h

def P1Order.depth {X : Type} (o : P1Order X) : Nat → X → Prop
  | 0, x => o.finite x
  | n + 1, x => ∃ y, o.finite y ∧ y ≠ x ∧ o.prior y x ∧ o.depth n y

-- No terminal predecessor. The proof allows repeated nodes.
theorem p1Regress {X : Type} (o : P1Order X) (n : Nat) (x : X)
    (finite : o.finite x) : o.depth n x := by
  induction n generalizing x with
  | zero => exact finite
  | succ n ih =>
    obtain ⟨y, fy, ne, edge⟩ := p1Predecessor o finite
    exact ⟨y, fy, ne, edge, ih y fy⟩

def p1Cycle : P1Order Bool where
  finite := fun _ => True
  infinite := fun _ => False
  bare := fun _ => False
  mediated := fun _ => False
  prior := fun y x => y ≠ x
  sources := by
    intro x _
    cases x
    · exact .inr (.inr ⟨true, trivial, Ne.symm Bool.false_ne_true, Ne.symm Bool.false_ne_true⟩)
    · exact .inr (.inr ⟨false, trivial, Bool.false_ne_true, Bool.false_ne_true⟩)
  immediate := fun _ t => t
  mediate := fun _ t => t
  exclude := fun _ _ t => t

theorem p1Recurrence :
    (∀ n, p1Cycle.depth n true) ∧ p1Cycle.prior true false ∧ p1Cycle.prior false true :=
  ⟨fun n => p1Regress p1Cycle n true trivial, Ne.symm Bool.false_ne_true, Bool.false_ne_true⟩

-- "Necessary by a cause" is evaluated only over the specified cases.
theorem p1Determinate {X A E D W : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (f : P1Flow m) (u : P1Action m D W) (x : X) (d : D)
    (actual : m.actual x) (act : u.assigned x d) :
    m.inOf x m.god ∧ ∀ w, u.holds w x ∧ u.does w x d := by
  obtain ⟨cause, inside⟩ := (p1Immanent h key f).1 x actual
  obtain ⟨_, _, _, fixed⟩ := p1Conditioned f u x d act
  exact ⟨inside, fun w => ⟨u.persistence x cause w, fixed w⟩⟩

-- Ip30. Represent the object of each actual intellection and classify it.
theorem p1Intellect {X A E I : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (object : I → X) (trueIdea : I → Prop)
    (a6 : ∀ i, trueIdea i → m.actual (object i))
    (expression : ∀ y z, m.Sub z → m.inOf y z → y ≠ z → ∃ a, m.attr z a ∧ m.express y a)
    {i : I} (hi : trueIdea i) :
    (object i = m.god ∧ ∃ a, m.attr m.god a) ∨
      (m.Mode (object i) ∧ ∃ a, m.attr m.god a ∧ m.express (object i) a) := by
  have ex := a6 i hi
  rcases h.division _ (.inl ex) with sub | md
  · exact Or.inl ⟨p1Actual h key ex sub,h.hasAttr _ h.d6⟩
  · exact Or.inr ⟨md,p1Expression h key ex md expression⟩

-- Ip31. The intellect in act belongs to produced nature.
theorem p1NaturaNaturata {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (f : P1Flow m) (intellect : X) (ex : m.actual intellect) (md : m.Mode intellect) :
    f.follows intellect ∧ m.inOf intellect m.god ∧ ¬ m.Sub intellect := by
  obtain ⟨y,_,_,through,back⟩ := p1Priority md
  exact ⟨(p1Consequence f (f.included _ ex)).1, (p1Clauses h key).1 _ ex,
    fun sub => back ((sub.2.2 y through).symm ▸ sub.2.1)⟩

-- Ip32. A finite volition has a finite predecessor. For this will alone,
-- the infinite case appeals to God as considered under thought.
theorem p1Will {X : Type} (o : P1Order X) (free : X → Prop)
    (independent : ∀ x, free x → ∀ y, o.prior y x → y = x)
    (will godThroughThought : X)
    (infiniteWill : o.infinite will → godThroughThought ≠ will ∧ o.prior godThroughThought will)
    (caseOf : o.finite will ∨ o.infinite will) :
    (∃ y, y ≠ will ∧ o.prior y will) ∧ ¬ free will := by
  have prior : ∃ y, y ≠ will ∧ o.prior y will := by
    rcases caseOf with fin | inf
    · obtain ⟨y,_,ne,edge⟩ := p1Predecessor o fin
      exact ⟨y,ne,edge⟩
    · exact ⟨godThroughThought,infiniteWill inf⟩
  refine ⟨prior, ?_⟩
  intro hf
  obtain ⟨y,ne,edge⟩ := prior
  exact ne (independent will hf y edge)

-- Ip33. Every admissible ordering is read off a conceivable substance.
-- The functional assignment is a separate explanatory premise.
theorem p1SingleOrder {X A E O : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (law : X → O) (admissible : O → Prop)
    (source : ∀ o, admissible o → ∃ x, m.Sub x ∧ m.conceivable x ∧ law x = o) :
    ∀ o, admissible o → o = law m.god := by
  intro o possible
  obtain ⟨x,sx,cx,eq⟩ := source o possible
  exact eq.symm.trans (congrArg law (p1Unique h key sx (.inr cx)))

-- Test the functional premise using the one-substance model.
theorem p1ManyOrders :
    P1Base (p1Sample false) ∧ (p1Sample false).Key ∧
    ∃ R : Bool → Bool → Prop, (∀ o, ∃ x, (p1Sample false).Sub x ∧ R x o) ∧
      R true false ∧ R true true ∧ false ≠ true := by
  obtain ⟨base, key, _⟩ := p1DistinctMode
  exact ⟨base, key, fun x _ => x = true, fun _ => ⟨true, base.d6, rfl⟩, rfl, rfl, Bool.false_ne_true⟩

-- Ip34. Test the identification extensionally on the intellect's domain.
theorem p1PowerProfile {X A E : Type} {m : P1Lang X A E} (h : P1Base m)
    (f : P1Flow m) (power : X → Prop)
    (acts : ∀ x, power x ↔ m.causes m.god x)
    (scope : ∀ x, m.causes m.god x → f.field x) :
    power m.god ∧ ∀ x, power x ↔ f.follows x := by
  have eq : ∀ x, power x ↔ f.follows x := by
    intro x
    exact ⟨fun p => (p1Consequence f (scope x ((acts x).1 p))).1,
      fun t => (acts x).2 (f.efficient x t)⟩
  exact ⟨(eq _).2 (p1Consequence f (f.included _ (h.realize _ (p1God h)))).1,eq⟩

-- Ip35. Apply the extensional reading under the same causal conditions.
theorem p1Power {X A E D W : Type} {m : P1Lang X A E} (f : P1Flow m)
    (u : P1Action m D W) (h : P1Base m) (power : X → Prop)
    (acts : ∀ x, power x ↔ m.causes m.god x) (scope : ∀ x, m.causes m.god x → f.field x)
    (x : X) (possible : power x) : ∀ w, u.holds w x :=
  u.persistence x (f.efficient x (((p1PowerProfile h f power acts scope).2 x).1 possible))

-- Ip36. The power expressed in a determinate way is taken to be productive.
theorem p1Effect {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (f : P1Flow m)
    (expression : ∀ y z, m.Sub z → m.inOf y z → y ≠ z → ∃ a, m.attr z a ∧ m.express y a)
    (productive : ∀ x a, m.attr m.god a → m.express x a → ∃ y, m.causes x y)
    {x : X} (ex : m.actual x) : ∃ y, m.causes x y := by
  rcases h.division x (.inl ex) with sub | md
  · have eq := p1Actual h key ex sub
    exact ⟨x,eq.symm ▸ (p1Consequence f (f.included x ex)).2⟩
  · obtain ⟨a,ha,expr⟩ := p1Expression h key ex md expression
    exact productive x a ha expr
-- Appendix. The argument from perfection turns on what an end requires.
theorem p1End {G : Type} (aim lack : G → Prop)
    (need : ∀ g, aim g → lack g) (perfect : ¬ ∃ g, lack g) : ¬ ∃ g, aim g := by
  rintro ⟨g, goal⟩
  exact perfect ⟨g,need g goal⟩

-- I Appendix, pp. 80–81. The wind and the journey have further causes.
-- Keep the admissibility of rival histories explicit. An unexplained event
-- alone supplies neither a competing history nor a purpose.
theorem p1Stone {H V P : Type} (allowed : H → Prop)
    (wind passer fall : H → V) (purpose : H → P)
    {x y : H} (hx : allowed x) (hy : allowed y)
    (w : wind x = wind y) (p : passer x = passer y) (f : fall x = fall y)
    (diverge : purpose x ≠ purpose y) :
    ¬ ∃ infer : V → V → V → P, ∀ h, allowed h → infer (wind h) (passer h) (fall h) = purpose h := by
  rintro ⟨infer, fits⟩
  apply diverge
  have same := fits x hx
  rw [w,p,f] at same
  exact same.symm.trans (fits y hy)

end Roundtrip.Spinoza

namespace Roundtrip.Spinoza

/- Part II. Explanatory dependence, object and idea.
   A mode is considered under a specified attribute. The restriction in
   p2Aspect identifies that attribute for this reading of the mode. -/
theorem p2Aspect {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (x : X) (a : A) (ex : m.actual x) (md : m.Mode x)
    (rule : ∀ y z, m.Sub z → m.inOf y z → y ≠ z → ∃ b, m.attr z b ∧ m.express y b)
    (fixed : ∀ b, m.express x b → b = a) : m.attr m.god a := by
  obtain ⟨b, att, expr⟩ := p1Expression h key ex md rule
  exact (fixed b expr) ▸ att

theorem p2Attributes {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (idea body : X) (thought extension : A)
    (rule : ∀ y z, m.Sub z → m.inOf y z → y ≠ z → ∃ b, m.attr z b ∧ m.express y b)
    (i : m.actual idea ∧ m.Mode idea ∧ ∀ b, m.express idea b → b = thought)
    (j : m.actual body ∧ m.Mode body ∧ ∀ b, m.express body b → b = extension) :
    m.attr m.god thought ∧ m.attr m.god extension :=
  ⟨p2Aspect h key idea thought i.1 i.2.1 rule i.2.2,
   p2Aspect h key body extension j.1 j.2.1 rule j.2.2⟩

-- IIp6 considers God under the attribute of the given mode. The labels
-- describe the respect in which each mode is considered.
theorem p2Within {M A : Type} (tag : M → A) (cause needs : M → M → Prop)
    (dep : ∀ x y, cause x y → needs y x)
    (self : ∀ x y, needs y x → tag x = tag y) :
    ∀ x y, tag x ≠ tag y → ¬ cause x y :=
  fun x y ne c => ne (self x y (dep x y c))

-- IIp7 appeals to dependence of an effect’s idea on knowledge of its cause.
-- This proves the forward direction. The following example tests its converse.
theorem p2Order {X A E I : Type} {m : P1Lang X A E} (h : P1Base m)
    (idea : X → I) (prior : I → I → Prop)
    (read : ∀ x y, m.through y x → prior (idea x) (idea y)) :
    ∀ x y, m.causes x y → prior (idea x) (idea y) :=
  fun x y c => read x y (h.a4 x y c)

theorem p2OrderGap :
    ∃ C D : Nat → Nat → Prop, C 0 1 ∧
      (∀ x y, C x y → D x y) ∧ D 0 2 ∧ ¬ C 0 2 := by
  refine ⟨fun x y => x = 0 ∧ y = 1, fun x y => x < y,
    ⟨rfl, rfl⟩, ?_, by decide, fun h => Nat.noConfusion (Nat.succ.inj h.2)⟩
  intro x y h
  rw [h.1, h.2]
  decide

theorem p2Human {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (x : X)
    (human : ¬ m.entailsBeing x) : ¬ m.Sub x :=
  fun sx => human (p1Being h sx)

theorem p2HumanMode {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (x : X) (human : ¬ m.entailsBeing x) (ex : m.actual x) :
    m.Mode x ∧ m.inOf x m.god ∧ m.through x m.god :=
  ⟨(h.division x (.inl ex)).resolve_left (p2Human h x human),
    p1Dependence h key (.inl ex)⟩

-- Distinguish the object of the constitutive idea from everything
-- incidentally represented by ideas of affections.
theorem p2Object {X : Type} (obj actual infinite : X → Prop)
    (basis : ∃ x, obj x) (present : ∀ x, obj x → actual x)
    (N : Prop) (contingent : ¬ N)
    (limit : ∀ x, obj x → infinite x → N) :
    ∃ x, obj x ∧ actual x ∧ ¬ infinite x := by
  obtain ⟨x, o⟩ := basis
  exact ⟨x, o, present x o, fun i => contingent (limit x o i)⟩

theorem p2Body {X J : Type} (obj actual infinite : X → Prop)
    (basis : ∃ x, obj x) (present : ∀ x, obj x → actual x)
    (N : Prop) (contingent : ¬ N) (limit : ∀ x, obj x → infinite x → N)
    (b : X) (occurs : X → J → Prop) (perceived : J → Prop)
    (sense : ∃ j, occurs b j ∧ perceived j)
    (exclude : ¬ obj b → ∀ j, occurs b j → ¬ perceived j)
    (perceive : ∀ x, obj x → ∀ j, occurs x j → perceived j)
    (outside : J → Prop) (limitSense : ∀ j, outside j → ¬ perceived j)
    (other : ∀ x, x ≠ b → obj x → ∃ j, occurs x j ∧ outside j) :
    (actual b ∧ ¬ infinite b) ∧ (∀ x, obj x ↔ x = b) ∧ ∀ j, occurs b j → perceived j := by
  obtain ⟨j, atB, felt⟩ := sense
  have ob : obj b := Classical.byContradiction (fun n => exclude n j atB felt)
  have unique : ∀ x, obj x → x = b := by
    intro x ox
    apply Classical.byContradiction
    intro ne
    obtain ⟨k, occ, foreign⟩ := other x ne ox
    exact limitSense k foreign (perceive x ox k occ)
  obtain ⟨x, ox, real, finite⟩ := p2Object obj actual infinite basis present N contingent limit
  have hb : actual b ∧ ¬ infinite b := (unique x ox) ▸ (And.intro real finite)
  exact ⟨hb, fun y => ⟨unique y, fun eq => eq.symm ▸ ob⟩, perceive b ob⟩

theorem p2Joint {X J : Type} (b x : X) (j : J)
    (fromBody involves : J → X → Prop) (joint : fromBody j b ∧ fromBody j x)
    (a4 : ∀ e y, fromBody e y → involves e y) : involves j b ∧ involves j x :=
  ⟨a4 j b joint.1, a4 j x joint.2⟩

-- IIp18. A cue reinstates a bodily disposition acquired in a joint encounter.
theorem p2Memory {T : Type} (link : T → T → Prop) (cue trace recall : T → Prop)
    (x y : T) (pair : link x y) (now : cue x) (mark : ∀ z, cue z → trace z)
    (restore : ∀ u v, link u v → trace u → trace v)
    (read : ∀ z, trace z → recall z) : recall y :=
  read y (restore x y pair (mark x now))

theorem p2Reflexive {J : Type} (aff perceived reflected : J → Prop) (self : Prop)
    (felt : ∃ j, aff j) (sense : ∀ j, aff j → perceived j)
    (again : ∀ j, perceived j → reflected j)
    (access : ∀ j, aff j → reflected j → self) :
    self ∧ ∃ j, aff j ∧ perceived j ∧ reflected j := by
  obtain ⟨j, a⟩ := felt
  have p := sense j a
  have r := again j p
  exact ⟨access j a r, j, a, p, r⟩

theorem p2True (A G T : Prop) (mind : A → G) (divine : G → T) : A → T :=
  fun a => divine (mind a)

-- IIp35s. The two times are before and after learning the distance of the sun.
theorem p2sun (image corrected : Bool → Prop) (seeing : ∀ t, image t)
    (before : ¬ corrected false) (after : corrected true) :
    (image false ∧ ¬ corrected false) ∧ (image true ∧ corrected true) :=
  ⟨⟨seeing false, before⟩, seeing true, after⟩

theorem p2ImageTest (image corrected : Bool → Prop) (seeing : ∀ t, image t)
    (before : ¬ corrected false) (after : corrected true) :
    ¬ ∃ F : Prop → Prop, ∀ t, F (image t) ↔ ¬ corrected t := by
  obtain ⟨⟨early, miss⟩, late, known⟩ := p2sun image corrected seeing before after
  rintro ⟨F, rule⟩
  have eq : image false = image true := propext ⟨fun _ => late, fun _ => early⟩
  exact (rule true).mp (eq ▸ (rule false).mpr miss) known

-- A finite, one-premise fragment of consequence. Each step must
-- represent an explanation adequate through this mind alone.
def P2Path {I : Type} (R : I → I → Prop) (i : I) : Nat → I → Prop
  | 0, j => i = j
  | n+1, j => ∃ k, P2Path R i n k ∧ R k j

theorem p2Common {I : Type} (common equalPart adequate : I → Prop) (R : I → I → Prop)
    (root : ∀ i, common i → equalPart i → adequate i)
    (step : ∀ i j, R i j → adequate i → adequate j)
    (i : I) (c : common i) (eq : equalPart i) (n : Nat) :
    ∀ j, P2Path R i n j → adequate j := by
  induction n with
  | zero =>
    intro j same
    exact (show i = j from same) ▸ root i c eq
  | succ n ih =>
    intro j route
    obtain ⟨k, path, last⟩ := route
    exact step k j last (ih k path)

theorem p2Higher (F S U A G T : Prop)
    (division : F ∨ S ∨ U) (higher : S ∨ U → A)
    (mind : A → G) (divine : G → T) : ((S ∨ U) → T) ∧ (¬ T → F) := by
  have right : S ∨ U → T := fun h => p2True A G T mind divine (higher h)
  exact ⟨right, fun n => division.resolve_right (fun h => n (right h))⟩

theorem p2Certainty {I : Type} (A G T : I → Prop) (again : I → I)
    (mind : ∀ i, A i → G i) (divine : ∀ i, G i → T i)
    (reflect : ∀ i, G i → A (again i)) (i : I) (a : A i) :
    T i ∧ A (again i) ∧ T (again i) := by
  have b := reflect i (mind i a)
  exact ⟨p2True _ _ _ (mind i) (divine i) a, b,
    p2True _ _ _ (mind _) (divine _) b⟩

-- IIp49, with the second formulation of IId2.
theorem p2EssenceOfIdea {X : Type} (being thought essential : X → X → Prop)
    (a i : X)
    (criterion : ∀ x y, being x y → thought x y → being y x → thought y x → essential x y)
    (ab : being a i) (atIdea : thought a i)
    (ib : being i a) (it : thought i a) :
    essential a i :=
  criterion a i ab atIdea ib it

-- IIp49. The last premise is restricted to this affirmation
-- and its idea. It expresses the reading of nec aliud praeter ipsam.
theorem p2ThisAffirmation {X : Type} (being thought essential : X → X → Prop)
    (a i : X)
    (criterion : ∀ x y, being x y → thought x y → being y x → thought y x → essential x y)
    (ab : being a i) (atIdea : thought a i)
    (ib : being i a) (it : thought i a)
    (nothingFurther : essential a i → a = i) :
    essential a i ∧ a = i := by
  have belongs := p2EssenceOfIdea being thought essential a i criterion ab atIdea ib it
  exact ⟨belongs, nothingFurther belongs⟩

/- Part III. Each active or passive determination is evaluated
   in one respect. The distinction does not partition persons. -/
theorem p3Effects {I J : Type} (A : I → Prop) (follows : I → J → Prop)
    (whole part : J → Prop)
    (productive : ∀ i, ∃ j, follows i j)
    (enough : ∀ i j, follows i j → A i → whole j)
    (others : ∀ i j, follows i j → ¬ A i → part j) :
    ∀ i, ∃ j, follows i j ∧ (A i → whole j) ∧ (¬ A i → part j) := by
  intro i
  obtain ⟨j, f⟩ := productive i
  exact ⟨j, f, enough i j f, others i j f⟩

theorem p3Distinct {M A : Type} (tag : M → A) (cause needs : M → M → Prop)
    (dep : ∀ x y, cause x y → needs y x)
    (self : ∀ x y, needs y x → tag x = tag y)
    (thinking bodilyChange : M) (diff : tag thinking ≠ tag bodilyChange) :
    ¬ cause thinking bodilyChange ∧ ¬ cause bodilyChange thinking := by
  have same := p2Within tag cause needs dep self
  exact ⟨same thinking bodilyChange diff, same bodilyChange thinking (Ne.symm diff)⟩

-- IIIp3 restricts the source argument to what follows from the mind as
-- proximate cause. Unclassified occurrences need no assigned source here.
theorem p3source (A I Act Pass : Prop) (origin : Act ∨ Pass → A ∨ I)
    (types : Act → ¬ Pass) (doing : A → Act) (suffering : I → Pass) :
    (Act ↔ A) ∧ (Pass ↔ I) := by
  constructor
  · exact ⟨fun a => (origin (.inl a)).resolve_right (fun i => types a (suffering i)), doing⟩
  · exact ⟨fun p => (origin (.inr p)).resolve_left (fun a => types (doing a) p), suffering⟩

-- Apply IIp40 to a chain of adequate ideas before invoking IIIp1.
theorem p3CommonAction {I J : Type} (common equalPart adequate : I → Prop) (R : I → I → Prop)
    (root : ∀ i, common i → equalPart i → adequate i)
    (step : ∀ i j, R i j → adequate i → adequate j)
    (i : I) (c : common i) (eq : equalPart i) (n : Nat) (j : I) (path : P2Path R i n j)
    (follows : I → J → Prop) (whole part : J → Prop)
    (productive : ∀ a, ∃ b, follows a b)
    (enough : ∀ a b, follows a b → adequate a → whole b)
    (others : ∀ a b, follows a b → ¬ adequate a → part b) :
    ∃ b, follows j b ∧ whole b := by
  have a := p2Common common equalPart adequate R root step i c eq n j path
  obtain ⟨b, f, w, _⟩ := p3Effects adequate follows whole part productive enough others j
  exact ⟨b, f, w a⟩

-- IIIp4 starts from what the definition of the thing affirms.
-- The conclusion excludes an internal destroyer. Externality needs its own reading.
theorem p3External {C : Type} (inside kills : C → Prop) (E : Prop)
    (affirm : E) (negate : ∀ c, inside c → kills c → ¬ E) :
    ∀ c, kills c → ¬ inside c :=
  fun c d i => negate c i d affirm

theorem p3Contrary {C : Type} (inside kills together : C → Prop) (E : Prop)
    (affirm : E) (negate : ∀ c, inside c → kills c → ¬ E)
    (share : ∀ c, together c → inside c) :
    ∀ c, kills c → ¬ together c :=
  fun c d t => p3External inside kills E affirm negate c d (share c t)

-- Active resistance is an interpretive step beyond incompatibility.
theorem p3Conatus {C : Type} (inside kills together resists : C → Prop) (E power : Prop)
    (affirm : E) (negate : ∀ c, inside c → kills c → ¬ E)
    (share : ∀ c, together c → inside c) (express : power)
    (bridge : ∀ c, power → kills c → ¬ together c → resists c) :
    power ∧ ∀ c, kills c → resists c :=
  ⟨express, fun c d => bridge c express d (p3Contrary inside kills together E affirm negate share c d)⟩

theorem p3ConatusGap :
    ∃ power : Prop, ∃ inside kills together resists : Bool → Prop,
      power ∧ (∀ c, kills c → ¬ inside c) ∧ (∀ c, together c → inside c) ∧
      (∀ c, kills c → ¬ together c) ∧ (∃ c, together c) ∧
      ∃ c, kills c ∧ ¬ resists c := by
  refine ⟨True, fun b => b = true, fun b => b = false, fun b => b = true, fun _ => False,
    trivial, ?_, fun _ a => a, ?_, ⟨true, rfl⟩, false, rfl, id⟩
  all_goals exact fun _ x y => Bool.false_ne_true (x.symm.trans y)

-- Distinguish equality of powers from mere coincidence of consequences.
theorem p3Essence {P F C : Type} (essence effort : P) (gives : P → F → Prop)
    (inside kills together resists : C → Prop) (E power : Prop)
    (affirm : E) (negate : ∀ c, inside c → kills c → ¬ E)
    (share : ∀ c, together c → inside c) (express : power)
    (bridge : ∀ c, power → kills c → ¬ together c → resists c)
    (fromEssence : power → (∀ c, kills c → resists c) → ∀ f, gives essence f → gives effort f)
    (bounded : ∀ f, gives effort f → gives essence f)
    (profile : ∀ u v, (∀ f, gives u f ↔ gives v f) → u = v) :
    effort = essence := by
  obtain ⟨p, r⟩ := p3Conatus inside kills together resists E power affirm negate share express bridge
  exact profile effort essence (fun f => ⟨bounded f, fromEssence p r f⟩)

-- Indefinite duration excludes an intrinsic expiry date.
theorem p3Indefinite {C : Type} (inside kills : C → Prop) (E : Prop)
    (affirm : E) (negate : ∀ c, inside c → kills c → ¬ E)
    (deadline : Nat → Prop)
    (expiry : ∀ t, deadline t → ∃ c, inside c ∧ kills c) :
    ¬ ∃ t, deadline t := by
  rintro ⟨t, d⟩
  obtain ⟨c, i, k⟩ := expiry t d
  exact p3External inside kills E affirm negate c k i

theorem p3FiniteLife :
    ∃ alive deadline : Nat → Prop, ∃ inside kills : Bool → Prop,
      (¬ ∃ t, deadline t) ∧ (∀ c, kills c → ¬ inside c) ∧
      (∀ t, alive t → ¬ alive (t+1) → ∃ c, kills c ∧ ¬ inside c) ∧ alive 0 ∧ ¬ alive 1 := by
  let i : Bool → Prop := fun c => c = true
  let d : Bool → Prop := fun c => c = false
  have oppose : ∀ c, i c → d c → ¬ True :=
    fun _ a b _ => Bool.false_ne_true (b.symm.trans a)
  exact ⟨fun t => t = 0, fun _ => False, i, d,
    p3Indefinite i d True trivial oppose (fun _ => False) (fun _ f => False.elim f),
    p3External i d True trivial oppose,
    fun _ _ _ => ⟨false, rfl, Bool.false_ne_true⟩, rfl, Nat.succ_ne_zero 0⟩

theorem p3Awareness {P F J C : Type} (essence effort : P) (gives : P → F → Prop)
    (inside kills together resists : C → Prop) (E power : Prop)
    (affirm : E) (negate : ∀ c, inside c → kills c → ¬ E)
    (share : ∀ c, together c → inside c) (express : power)
    (bridge : ∀ c, power → kills c → ¬ together c → resists c)
    (fromEssence : power → (∀ c, kills c → resists c) → ∀ f, gives essence f → gives effort f)
    (bounded : ∀ f, gives effort f → gives essence f)
    (profile : ∀ u v, (∀ f, gives u f ↔ gives v f) → u = v)
    (aware : P → Prop) (aff perceived reflected : J → Prop)
    (felt : ∃ j, aff j) (sense : ∀ j, aff j → perceived j)
    (again : ∀ j, perceived j → reflected j)
    (access : ∀ j, aff j → reflected j → aware essence) : aware effort := by
  have h := (p2Reflexive aff perceived reflected (aware essence) felt sense again access).1
  exact (p3Essence essence effort gives inside kills together resists E power
    affirm negate share express bridge fromEssence bounded profile).symm ▸ h

-- IIIp11: ejusdem rei idea. Track what affects the body and the idea
-- of that very thing. A change in either direction is conditional. The
-- correspondence of outcomes and the transfer of order are distinct inputs.
theorem p3Transition {C I B M : Type} (idea : C → I) (image : B → M)
    (acts : C → B → B) (responds : I → M → M)
    (gain : B → B → Prop) (increase : M → M → Prop)
    (parallel : ∀ c b, image (acts c b) = responds (idea c) (image b))
    (order : ∀ x y, gain x y → increase (image x) (image y))
    (strict : ∀ z, ¬ increase z z) (c : C) (b : B) :
    (gain b (acts c b) → increase (image b) (responds (idea c) (image b))) ∧
    (gain (acts c b) b → increase (responds (idea c) (image b)) (image b)) ∧
    (responds (idea c) (image b) = image b → ¬ gain b (acts c b) ∧ ¬ gain (acts c b) b) := by
  rw [← parallel c b]
  refine ⟨order _ _, order _ _, ?_⟩
  intro same
  constructor
  · intro h
    have k := order _ _ h
    rw [same] at k
    exact strict _ k
  · intro h
    have k := order _ _ h
    rw [same] at k
    exact strict _ k

theorem p3Association {T : Type} (link : T → T → Prop) (cue trace recall : T → Prop)
    (x y : T) (pair : link x y) (now : cue x) (mark : ∀ z, cue z → trace z)
    (restore : ∀ u v, link u v → trace u → trace v)
    (read : ∀ z, trace z → recall z)
    (affect : T → Prop) (renew : ∀ z, recall z → affect z) : affect y :=
  renew y (p2Memory link cue trace recall x y pair now mark restore read)

theorem p3Accident {T : Type} (link : T → T → Prop) (cue trace recall : T → Prop)
    (x y : T) (pair : link x y) (now : cue x) (mark : ∀ z, cue z → trace z)
    (restore : ∀ u v, link u v → trace u → trace v)
    (read : ∀ z, trace z → recall z)
    (affect : T → Prop) (renew : ∀ z, recall z → affect z)
    (moves : T → Prop) (neutral : ¬ moves x) (charged : moves y) :
    x ≠ y ∧ ¬ moves x ∧ ∃ z, affect z ∧ moves z :=
  ⟨fun eq => neutral (eq.symm ▸ charged), neutral,
   y, p3Association link cue trace recall x y pair now mark restore read affect renew, charged⟩

-- IIIp27. The imagined affect of the other and the affect felt by us
-- are compared by resemblance. Similarity of bodies alone cannot tell
-- us which affect is represented in the image.
theorem p3Imitation {X J F : Type} (b x : X) (j : J)
    (fromBody involves : J → X → Prop) (joint : fromBody j b ∧ fromBody j x)
    (a4 : ∀ e y, fromBody e y → involves e y)
    (similar : X → X → Prop) (prior : X → Prop) (like : similar b x) (neutral : ¬ prior x)
    (imagines : J → X → F → Prop) (felt : X → F → Prop)
    (expresses : J → F → Prop) (resembles : F → F → Prop) (f : F)
    (pictured : imagines j x f)
    (echo : ∀ e a, involves e b → involves e x → similar b x → ¬ prior x →
      imagines e x a → ∃ g, expresses e g ∧ resembles g a)
    (affection : ∀ g, expresses j g → felt b g) :
    ∃ g, felt b g ∧ resembles g f := by
  obtain ⟨inB, inX⟩ := p2Joint b x j fromBody involves joint a4
  obtain ⟨g, ours, alike⟩ := echo j f inB inX like neutral pictured
  exact ⟨g, affection g ours, alike⟩

theorem p3ActiveJoy {I : Type} (A G T : I → Prop) (again : I → I)
    (mind : ∀ i, A i → G i) (divine : ∀ i, G i → T i)
    (reflect : ∀ i, G i → A (again i)) (i : I) (a : A i)
    (active joy : I → Prop) (doing : ∀ j, A j → active j)
    (rejoice : ∀ j, T (again j) → joy j) :
    ∃ j, active j ∧ joy j :=
  ⟨i, doing i a, rejoice i (p2Certainty A G T again mind divine reflect i a).2.2⟩

theorem p3ActiveKinds {F : Type} (act joy desire pain loss : F → Prop)
    (kinds : ∀ x, joy x ∨ desire x ∨ pain x)
    (diminish : ∀ x, pain x → loss x)
    (active : ∀ x, act x → ¬ loss x) :
    ∀ x, act x → joy x ∨ desire x := by
  intro x a
  rcases kinds x with j | d | p
  · exact .inl j
  · exact .inr d
  · exact False.elim (active x a (diminish x p))

end Roundtrip.Spinoza

namespace Roundtrip.Spinoza

/- Part IV. A chain of greater powers need not be a scale with units. -/
def P4Chain {X : Type} (R : X → X → Prop) (x : X) : Nat → X → Prop
  | 0, y => x = y
  | n + 1, y => ∃ z, P4Chain R x n z ∧ R z y

theorem p4outside {X : Type} (R : X → X → Prop) (next : ∀ x, ∃ y, R x y)
    (x : X) (n : Nat) : ∃ y, P4Chain R x n y := by
  induction n with
  | zero => exact ⟨x, rfl⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨y, hy⟩ := next z
    exact ⟨y, z, hz, hy⟩

-- S acts on bodily modifications. C, O and R act on affective episodes.
theorem p4check {B F : Type} (body : F → B) (affect : F → Prop)
    (S T : B → B → Prop) (C O R : F → F → Prop)
    (trace : ∀ i j, C i j → S (body i) (body j) ∧ T (body i) (body j))
    (idea : ∀ i j, C i j → affect i)
    (opposite : ∀ i j, S (body i) (body j) → O i j)
    (power : ∀ i j, T (body i) (body j) → R i j) :
    ∀ i j, C i j → affect i ∧ O i j ∧ R i j := by
  intro i j hij
  obtain ⟨ho, hr⟩ := trace i j hij
  exact ⟨idea i j hij, opposite i j ho, power i j hr⟩

theorem p4truth {B F : Type} (body : F → B) (affect : F → Prop)
    (S T : B → B → Prop) (C O R : F → F → Prop)
    (trace : ∀ i j, C i j → S (body i) (body j) ∧ T (body i) (body j))
    (idea : ∀ i j, C i j → affect i)
    (opposite : ∀ i j, S (body i) (body j) → O i j)
    (power : ∀ i j, T (body i) (body j) → R i j)
    (truthAlone : F → Prop) (bare : ∀ i, truthAlone i → ¬ affect i) (k f : F) :
    (truthAlone k → ¬ C k f) ∧ (¬ R k f → ¬ C k f) := by
  have test := p4check body affect S T C O R trace idea opposite power k f
  exact ⟨fun a c => bare k a (test c).1, fun h c => h (test c).2.2⟩

-- The converse of the necessary condition in IVp7 is deliberately separate.
theorem p4overcome {F : Type} (intensity : F → Nat) (opposes checks : F → F → Prop)
    (limit : Nat) (d : F) (own : intensity d ≤ limit)
    (conflict : ∃ e, opposes e d ∧ limit < intensity e)
    (effective : ∀ i j, opposes i j → intensity j < intensity i → checks i j) :
    ∃ e, intensity d < intensity e ∧ checks e d := by
  obtain ⟨e, he, ht⟩ := conflict
  have h := Nat.lt_of_le_of_lt own ht
  exact ⟨e, h, effective e d he h⟩

theorem p4forceGap :
    ∃ O C : Nat → Nat → Prop, (∀ i j, C i j → O i j ∧ j < i) ∧
      (∃ i j, C i j) ∧ (∃ i j, O i j ∧ j < i ∧ ¬ C i j) := by
  refine ⟨fun i j => i ≠ j, fun i j => j + 1 < i, ?_, ⟨2, 0, by decide⟩,
    ⟨1, 0, by decide, by decide, by decide⟩⟩
  intro i j h
  change j + 1 < i at h
  exact ⟨Nat.ne_of_gt (Nat.lt_of_succ_lt h), Nat.lt_of_succ_lt h⟩

-- IVp23 and IIIp3. Only the action or passion in this respect requires a source.
-- A single mind can have many ideas of different kinds.
structure P4Motive where
  adequate : Prop
  inadequate : Prop
  acting : Prop
  passive : Prop
  virtue : Prop
  origin : acting ∨ passive → adequate ∨ inadequate
  types : acting → ¬ passive
  doing : adequate → acting
  suffering : inadequate → passive
  d8 : virtue ↔ acting

theorem p4virtue (m : P4Motive) :
    (m.virtue ↔ m.adequate) ∧ (m.inadequate → ¬ m.virtue) := by
  have h := p3source m.adequate m.inadequate m.acting m.passive m.origin
    m.types m.doing m.suffering
  exact ⟨m.d8.trans h.1, fun i v => m.types (m.d8.mp v) (h.2.mpr i)⟩

theorem p4reason (m : P4Motive) (reason interest : Prop)
    (understand : reason ↔ m.adequate) (foundation : m.virtue → interest) :
    m.virtue ↔ reason ∧ interest := by
  have h := (p4virtue m).1
  exact ⟨fun v => ⟨understand.mpr (h.mp v), foundation v⟩, fun p => h.mpr (understand.mp p.1)⟩

-- The objects in this comparison are objects of understanding.
-- The order on their cognitive value is a bridge beyond Ip15.
theorem p4highest {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (below : X → X → Prop) (knowable : m.conceivable m.god)
    (rank : ∀ x y, m.conceivable x → m.through x y → below x y) :
    m.conceivable m.god ∧ ∀ x, m.conceivable x → below x m.god := by
  exact ⟨knowable, fun x hx => rank x m.god hx ((p1Clauses h key).2 x hx)⟩

theorem p4shared {X A E H : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (below : X → X → Prop) (knowable : m.conceivable m.god)
    (rank : ∀ x y, m.conceivable x → m.through x y → below x y)
    (canKnow : H → X → Prop) (common : ∀ a, canKnow a m.god) :
    ∃ x, m.conceivable x ∧ (∀ y, m.conceivable y → below y x) ∧ ∀ a, canKnow a x := by
  have g := p4highest h key below knowable rank
  exact ⟨m.god, g.1, g.2, common⟩

theorem p4agreement {H D : Type} (reason : H → Prop) (does : H → D → Prop)
    (judges : H → D → Prop) (humanGood : D → Prop) (helps : D → H → Prop)
    (aim : ∀ a d, reason a → does a d → judges a d)
    (sound : ∀ a d, reason a → judges a d → humanGood d)
    (common : ∀ d, humanGood d → ∀ b, helps d b) :
    ∀ a b d, reason a → does a d → helps d b :=
  fun a b d ra ad => common d (sound a d ra (aim a d ra ad)) b

theorem p4others {H : Type} (m : P4Motive) (reason interest : Prop)
    (understand : reason ↔ m.adequate) (foundation : m.virtue → interest)
    (useful seekReason seekUnderstanding : H → Prop)
    (benefit : ∀ b, useful b) (pursuit : ∀ b, reason → useful b → seekReason b)
    (aim : ∀ b, seekReason b → seekUnderstanding b) :
    m.virtue → ∀ b, seekUnderstanding b := by
  intro v b
  have r := ((p4reason m reason interest understand foundation).mp v).1
  exact aim b (pursuit b r (benefit b))

theorem p4shareGap :
    ∃ canKnow wantsFor : Bool → Bool → Prop,
      (∀ a, canKnow a true) ∧ (∀ a, wantsFor a a) ∧ ¬ (∀ a b, wantsFor a b) := by
  refine ⟨fun _ g => g = true, fun a b => a = b, fun _ => rfl, fun _ => rfl, ?_⟩
  exact fun h => Bool.false_ne_true (h false true)

theorem p4citizen {H : Type} (m : P4Motive) (reason interest : Prop)
    (understand : reason ↔ m.adequate) (foundation : m.virtue → interest)
    (useful seekReason seekUnderstanding : H → Prop)
    (benefit : ∀ b, useful b) (pursuit : ∀ b, reason → useful b → seekReason b)
    (aim : ∀ b, seekReason b → seekUnderstanding b)
    (fear commonLaw : Prop) (fearful : fear → ¬ reason)
    (order : (∀ b, seekUnderstanding b) → commonLaw) :
    m.virtue → commonLaw ∧ ¬ fear := by
  intro v
  have g := p4others m reason interest understand foundation useful seekReason
    seekUnderstanding benefit pursuit aim v
  have r := ((p4reason m reason interest understand foundation).mp v).1
  exact ⟨order g, fun f => fearful f r⟩

-- A sufficient comparison of civil and solitary agency, separate from
-- wanting a common law. Inclusion and the extra opportunity are bridges.
theorem p4civilPower {D : Type} (alone civic : D → Prop)
    (preserve : ∀ d, alone d → civic d)
    (cooperate : ∃ d, civic d ∧ ¬ alone d) :
    (∀ d, alone d → civic d) ∧ ¬ (∀ d, civic d → alone d) := by
  obtain ⟨d, shared, unavailable⟩ := cooperate
  exact ⟨preserve, fun inverse => unavailable (inverse d shared)⟩

/- Part V. The same respect matters for predicating activity and passivity. -/
theorem p5clear (m : P4Motive) (clear : Prop) (identify : clear → m.adequate) :
    clear → m.acting ∧ ¬ m.passive := by
  have h := p3source m.adequate m.inadequate m.acting m.passive m.origin
    m.types m.doing m.suffering
  intro e
  have act := h.1.mpr (identify e)
  exact ⟨act, m.types act⟩

-- Vp4c: possumus. The case in which an aspect is clearly grasped
-- can differ from the present situation and may depend on the affect.
theorem p5aspects {F D W : Type} (aspect : F → D → Prop) (possible : F → W → Prop)
    (m : D → W → P4Motive) (clear : D → W → Prop)
    (someClear : ∀ f, ∃ d w, aspect f d ∧ possible f w ∧ clear d w)
    (identify : ∀ d w, clear d w → (m d w).adequate) :
    ∀ f, ∃ d w, aspect f d ∧ possible f w ∧ ¬ (m d w).passive := by
  intro f
  obtain ⟨d, w, fd, can, cd⟩ := someClear f
  exact ⟨d, w, fd, can, (p5clear (m d w) (clear d w) (identify d w) cd).2⟩

theorem p5partial :
    ∃ clear passive : Bool → Bool → Prop, (∀ f, ∃ d, clear f d) ∧
      (∀ f d, clear f d → ¬ passive f d) ∧ (∀ f, ∃ d, passive f d) :=
  ⟨fun f d => f = d, fun f d => f ≠ d, fun f => ⟨f, rfl⟩,
   fun _ _ h k => k h, fun f => ⟨!f, by cases f <;> decide⟩⟩

theorem p5towards {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (image : X → Prop) (canRefer : X → X → Prop)
    (access : ∀ x, image x → m.conceivable x)
    (refer : ∀ x y, image x → m.through x y → canRefer x y) :
    ∀ x, image x → canRefer x m.god :=
  fun x ix => refer x m.god ix ((p1Clauses h key).2 x (access x ix))

theorem p5self {X A E : Type} {m : P1Lang X A E} (h : P1Base m) (key : m.Key)
    (image : X → Prop) (canRefer : X → X → Prop)
    (access : ∀ x, image x → m.conceivable x)
    (refer : ∀ x y, image x → m.through x y → canRefer x y)
    (self joy cause love : Prop) (delight : self → joy)
    (occasion : self → ∃ x, image x ∧ (canRefer x m.god → cause))
    (loveDef : love ↔ joy ∧ cause) : self → love := by
  intro s
  obtain ⟨x, ix, tie⟩ := occasion s
  exact loveDef.mpr ⟨delight s, tie (p5towards h key image canRefer access refer x ix)⟩

theorem p5transition (rise fall joy pain ordinaryLove ordinaryHate : Prop)
    (fixed : ¬ (rise ∨ fall)) (joyDef : joy → rise) (painDef : pain → fall)
    (loving : ordinaryLove → joy) (hating : ordinaryHate → pain) :
    ¬ ordinaryLove ∧ ¬ ordinaryHate :=
  ⟨fun l => fixed (.inl (joyDef (loving l))), fun h => fixed (.inr (painDef (hating h)))⟩

-- Vp21 states the limit for imagining as well as for remembering.
theorem p5memory {T : Type} (body images recalls : T → Prop)
    (present : ∀ t, images t → body t) (trace : ∀ t, recalls t → images t) :
    ∀ t, ¬ body t → ¬ images t ∧ ¬ recalls t :=
  fun t nb => ⟨fun i => nb (present t i), fun r => nb (present t (trace t r))⟩

theorem p5remains {I : Type} (expresses inMind necessary eternal : I → Prop)
    (concept : ∃ i, expresses i ∧ necessary i)
    (belongs : ∀ i, expresses i → inMind i)
    (timeless : ∀ i, necessary i → eternal i) :
    ∃ i, inMind i ∧ eternal i := by
  obtain ⟨i, he, hn⟩ := concept
  exact ⟨i, belongs i he, timeless i hn⟩

theorem p5duration {I T : Type} (expresses inMind necessary eternal : I → Prop)
    (concept : ∃ i, expresses i ∧ necessary i)
    (belongs : ∀ i, expresses i → inMind i)
    (timeless : ∀ i, necessary i → eternal i)
    (body images recalls : T → Prop)
    (present : ∀ t, images t → body t) (trace : ∀ t, recalls t → images t) :
    (∃ i, inMind i ∧ eternal i) ∧ (∀ t, ¬ body t → ¬ recalls t) :=
  ⟨p5remains expresses inMind necessary eternal concept belongs timeless,
   fun t h => (p5memory body images recalls present trace t h).2⟩

-- Vp25 starts with what is known of singular things and refers to Vp24.
-- The comparison here already grants that intuition reaches the highest object.
structure P5Path {X A E : Type} (m : P1Lang X A E) where
  base : P1Base m
  key : m.Key
  below : X → X → Prop
  knowable : m.conceivable m.god
  rank : ∀ x y, m.conceivable x → m.through x y → below x y
  third : Prop
  reached : X → Prop
  intuition : third → reached m.god
  joy : Prop
  aware : Prop
  peak : ∀ x, reached x → (∀ y, m.conceivable y → below y x) → joy
  selfIdea : third → aware
  eternalCause : Prop
  reflect : third → aware → eternalCause
  intellectual : Prop
  love : intellectual ↔ joy ∧ eternalCause

theorem p5third {X A E : Type} {m : P1Lang X A E} (p : P5Path m) :
    p.third → p.reached m.god ∧ ∀ y, m.conceivable y → p.below y m.god :=
  fun t => ⟨p.intuition t, (p4highest p.base p.key p.below p.knowable p.rank).2⟩

theorem p5joy {X A E : Type} {m : P1Lang X A E} (p : P5Path m) :
    p.third → p.joy ∧ p.aware := by
  intro t
  obtain ⟨reaches, top⟩ := p5third p t
  exact ⟨p.peak m.god reaches top, p.selfIdea t⟩

-- Vp28 explicitly allows adequate ideas of the second and third kinds.
-- To isolate an initial source, separately exclude an appeal to intuition
-- already attained. This does not show every rational idea creates the desire.
theorem p5origin {I : Type} (first second third adequate leads : I → Prop)
    (higher : ∀ i, adequate i → second i ∨ third i)
    (confused : ∀ i, first i → ¬ adequate i) (requires : ∀ i, leads i → adequate i) :
    ∀ i, leads i → ¬ first i ∧ (second i ∨ third i) ∧ (¬ third i → second i) := by
  intro i grows
  have clear := requires i grows
  have alternatives := higher i clear
  exact ⟨fun f => confused i f clear, alternatives, alternatives.resolve_right⟩

theorem p5intellectual {X A E : Type} {m : P1Lang X A E} (p : P5Path m) :
    p.third → p.intellectual ∧ p.eternalCause := by
  intro t
  obtain ⟨j, a⟩ := p5joy p t
  have c := p.reflect t a
  exact ⟨p.love.mpr ⟨j, c⟩, c⟩

-- Bearers of eternity are distinct from truth values. The model explicitly
-- transfers eternity along the relevant necessary production.
theorem p5ever {X A E D : Type} {m : P1Lang X A E} (p : P5Path m)
    (eternal : D → Prop) (followsFrom : D → D → Prop) (knowing loving : D)
    (source : eternal knowing)
    (genesis : p.third → p.intellectual → followsFrom loving knowing)
    (transfer : ∀ f g, followsFrom f g → eternal g → eternal f) :
    p.third → p.intellectual ∧ eternal loving := by
  intro t
  have il := (p5intellectual p t).1
  exact ⟨il, transfer _ _ (genesis t il) source⟩

theorem p5selfLove (rise fall joy pain affection hatred : Prop)
    (fixed : ¬ (rise ∨ fall)) (joyDef : joy → rise) (painDef : pain → fall)
    (loving : affection → joy) (hating : hatred → pain)
    (full reflexive intellectual : Prop) (perfection : full)
    (cause : reflexive) (idea : intellectual ↔ full ∧ reflexive) :
    intellectual ∧ ¬ affection ∧ ¬ hatred :=
  ⟨idea.mpr ⟨perfection, cause⟩,
   p5transition rise fall joy pain affection hatred fixed joyDef painDef loving hating⟩

theorem p5part {X A E D : Type} {m : P1Lang X A E} (p : P5Path m)
    (human whole : D) (throughMind : D → D) (partOf : D → D → Prop)
    (expression : p.intellectual → p.eternalCause → human = throughMind whole)
    (restriction : ∀ d, partOf (throughMind d) d) :
    p.third → human = throughMind whole ∧ partOf human whole := by
  intro t
  obtain ⟨love, cause⟩ := p5intellectual p t
  have h := expression love cause
  exact ⟨h, h.symm ▸ restriction whole⟩

theorem p5wholeGap :
    ∃ throughMind : Bool → Bool, ∃ partOf : Bool → Bool → Prop,
      (∀ x, partOf (throughMind x) x) ∧
      ∃ h g, h = throughMind g ∧ partOf h g ∧ h ≠ g := by
  refine ⟨fun _ => false, fun x y => x = false ∨ x = y, fun _ => Or.inl rfl,
    false, true, rfl, Or.inl rfl, Bool.false_ne_true⟩

theorem p5exposure {D : Type} (knows persists exposed afraid : D → Nat)
    (growth : ∀ a b, knows a < knows b → persists a < persists b)
    (shelter : ∀ a b, persists a < persists b → exposed b < exposed a)
    (fear : ∀ a b, exposed b < exposed a → afraid b < afraid a) :
    ∀ a b, knows a < knows b → exposed b < exposed a ∧ afraid b < afraid a := by
  intro a b h
  have e := shelter a b (growth a b h)
  exact ⟨e, fear a b e⟩

-- Vp41 recalls an argument in Part IV already available before the claim of eternity.
theorem p5priority {H : Type} (m : P4Motive) (reason interest : Prop)
    (understand : reason ↔ m.adequate) (foundation : m.virtue → interest)
    (useful seekReason seekUnderstanding : H → Prop)
    (benefit : ∀ b, useful b) (pursuit : ∀ b, reason → useful b → seekReason b)
    (aim : ∀ b, seekReason b → seekUnderstanding b)
    (virt : m.virtue) : ∀ knowsEternity : Prop, ¬ knowsEternity → ∀ b, seekUnderstanding b :=
  fun _ _ => p4others m reason interest understand foundation useful seekReason
    seekUnderstanding benefit pursuit aim virt

-- Vp42 identifies blessedness with intellectual love. The implication to virtue
-- still needs the connection between this activity and adequate understanding.
theorem p5blessed {X A E : Type} {m : P1Lang X A E} (p : P5Path m) (a : P4Motive)
    (blessed : Prop) (identity : blessed ↔ p.intellectual)
    (throughThird : p.intellectual → p.third) (active : p.third → a.adequate) :
    (blessed ↔ p.third) ∧ (blessed → a.virtue) := by
  have h : blessed ↔ p.third :=
    ⟨fun b => throughThird (identity.mp b), fun t => identity.mpr (p5intellectual p t).1⟩
  exact ⟨h, fun b => (p4virtue a).1.mpr (active (h.mp b))⟩

theorem p5control {X A E : Type} {m : P1Lang X A E} (p : P5Path m) (a : P4Motive)
    (blessed : Prop) (identity : blessed ↔ p.intellectual)
    (throughThird : p.intellectual → p.third) (active : p.third → a.adequate)
    (understands canRestrain : Prop) (insight : p.third → understands)
    (capacity : understands → canRestrain) :
    blessed → a.virtue ∧ canRestrain := by
  obtain ⟨iffThird, virtue⟩ := p5blessed p a blessed identity throughThird active
  exact fun b => ⟨virtue b, capacity (insight (iffThird.mp b))⟩

-- Vp42, second step. Each relation compares the first case with
-- the second. More enjoyment concerns this intellectual love of God.
theorem p5comparisons {S : Type}
    (enjoy understand command sufferLess : S → S → Prop)
    (insight : ∀ x y, enjoy x y → understand x y)
    (power : ∀ x y, understand x y → command x y)
    (less : ∀ x y, understand x y → sufferLess x y) :
    ∀ x y, enjoy x y → understand x y ∧ command x y ∧ sufferLess x y := by
  intro x y h
  have better := insight x y h
  exact ⟨better, power x y better, less x y better⟩

end Roundtrip.Spinoza

namespace Roundtrip.Spinoza

-- Vp3c compares our knowledge of a particular affect. The indices are
-- comparison cases, and the ranks encode order alone.
theorem p5localPower {S F : Type} (know power suffer : S → F → Nat)
    (clarity : ∀ x y f, know x f < know y f →
      power x f < power y f ∧ suffer y f < suffer x f)
    (target : F → Prop) (u v : S)
    (elsewhere : ∀ f, target f ∨ know v f ≤ know u f)
    (gain : ∃ f, know u f < know v f) :
    ∃ f, target f ∧ power u f < power v f ∧ suffer v f < suffer u f := by
  obtain ⟨f, k⟩ := gain
  have hf : target f := (elsewhere f).resolve_right (Nat.not_le.mpr k)
  exact ⟨f, hf, clarity u v f k⟩

-- A controlled comparison for Vp42. Excluding gains elsewhere is a
-- sufficient condition for relevance, stronger than the text requires.
theorem p5measured {X A E S F : Type} {m : P1Lang X A E} (p : P5Path m)
    (a : P4Motive) (blessed : Prop) (identity : blessed ↔ p.intellectual)
    (throughThird : p.intellectual → p.third) (active : p.third → a.adequate)
    (know power suffer : S → F → Nat)
    (clarity : ∀ x y f, know x f < know y f →
      power x f < power y f ∧ suffer y f < suffer x f)
    (target : F → Prop) (u v : S)
    (elsewhere : ∀ f, target f ∨ know v f ≤ know u f)
    (gain : p.third → ∃ f, know u f < know v f) :
    blessed → a.virtue ∧ ∃ f, target f ∧ power u f < power v f ∧ suffer v f < suffer u f :=
  p5control p a blessed identity throughThird active _ _ gain
    (p5localPower know power suffer clarity target u v elsewhere)

theorem p5scopeGap :
    ∃ know power suffer : Bool → Bool → Nat, ∃ target : Bool → Prop,
      (∀ x y f, know x f < know y f →
        power x f < power y f ∧ suffer y f < suffer x f) ∧
      (∀ f, know false f ≤ know true f) ∧
      (∃ f, know false f < know true f) ∧
      (∃ f, target f) ∧ ¬ (∃ f, target f ∧ power false f < power true f) := by
  let k : Bool → Bool → Nat := fun s f => if s && !f then 1 else 0
  refine ⟨k, k, fun s f => 1 - k s f, fun f => f = true, ?_, ?_, ⟨false, ?_⟩,
    ⟨true, rfl⟩, ?_⟩
  · intro x y f
    cases x <;> cases y <;> cases f <;> simp [k]
  · intro f
    cases f <;> simp [k]
  · simp [k]
  · rintro ⟨f, rfl, h⟩
    exact Nat.lt_irrefl 0 h

-- IVp7 supplies only a necessary condition on actual checks.
theorem p5finitePower {S F : Type} (power : S → Nat) (force : F → Nat)
    (checks : S → F → Prop)
    (necessary : ∀ s f, checks s f → force f < power s)
    (unbounded : ∀ n, ∃ f, n ≤ force f) :
    (∀ s, ∃ f, ¬ checks s f) ∧ ¬ (∃ s, ∀ f, checks s f) := by
  have limit : ∀ s, ∃ f, ¬ checks s f := by
    intro s
    obtain ⟨f, hf⟩ := unbounded (power s)
    exact ⟨f, fun h => Nat.not_lt.mpr hf (necessary s f h)⟩
  refine ⟨limit, ?_⟩
  rintro ⟨s, h⟩
  obtain ⟨f, hf⟩ := limit s
  exact hf (h f)

-- In this example every demand can be met at some level. Each increase
-- checks something new, yet no single level checks everything.
theorem p5exerciseGap :
    ∃ checks : Nat → Nat → Prop,
      (∀ s f, checks s f → f < s) ∧
      (∀ s f, checks s f → checks (s + 1) f) ∧
      (∀ s, ∃ f, checks (s + 1) f ∧ ¬ checks s f) ∧
      (∀ f, ∃ s, checks s f) ∧ ¬ (∃ s, ∀ f, checks s f) := by
  refine ⟨fun s f => f < s, fun _ _ h => h, fun _ _ h => Nat.lt_succ_of_lt h,
    fun s => ⟨s, Nat.lt_succ_self s, Nat.lt_irrefl s⟩,
    fun f => ⟨f + 1, Nat.lt_succ_self f⟩, ?_⟩
  exact (p5finitePower (fun n => n) (fun n => n) (fun s f => f < s)
    (fun _ _ h => h) (fun n => ⟨n, Nat.le_refl n⟩)).2

-- The explanation of III, Definition of the Affects 48 varies the prospect
-- of secrecy. The two subjects agree in public and diverge in private.
theorem p5abstention :
    ∃ abstains : Bool → Bool → Bool, ∃ governs : Bool → Prop,
      (∀ x, governs x → ∀ secret, abstains x secret = true) ∧
      (∀ x, abstains x false = true) ∧ (∃ x, abstains x true = false) ∧
      ¬ (∃ judge : Bool → Prop, ∀ x, judge (abstains x false) ↔ governs x) := by
  refine ⟨fun x secret => !secret || x, fun x => x = true,
    ?_, fun _ => rfl, ⟨false, rfl⟩, ?_⟩
  · intro x h secret
    cases h
    cases secret <;> rfl
  · rintro ⟨judge, hj⟩
    exact Bool.false_ne_true ((hj false).mp ((hj true).mpr rfl))

-- Vp42. The final application to appetites has its own premise.
theorem p5powerOverAppetites {S : Type}
    (enjoy understand command sufferLess : S → S → Prop) (canRestrain : S → Prop)
    (insight : ∀ x y, enjoy x y → understand x y)
    (power : ∀ x y, understand x y → command x y)
    (less : ∀ x y, understand x y → sufferLess x y)
    (application : ∀ x y, command x y → sufferLess x y → canRestrain x) :
    ∀ x y, enjoy x y → understand x y ∧ canRestrain x := by
  intro x y h
  obtain ⟨u, p, l⟩ := p5comparisons enjoy understand command sufferLess insight power less x y h
  exact ⟨u, application x y p l⟩

-- Vp42. A conditional account of the final rejection of a reward.
-- source, exercise and noCycle are separate interpretive commitments.
theorem p5exerciseAndBlessedness {D : Type} (explains : D → D → Prop)
    (enjoyment capacity act : D)
    (source : explains enjoyment capacity)
    (exercise : explains capacity act)
    (through : ∀ x y z, explains x y → explains y z → explains x z)
    (noCycle : ¬ explains enjoyment enjoyment) :
    explains enjoyment act ∧ ¬ explains act enjoyment := by
  have forward := through _ _ _ source exercise
  exact ⟨forward, fun back => noCycle (through _ _ _ forward back)⟩

end Roundtrip.Spinoza
