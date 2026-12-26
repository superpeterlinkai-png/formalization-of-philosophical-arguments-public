namespace Read.Frege

/-- The three ways of reopening argument places in a sentence with a repeated name. -/
theorem cato :
    ∃ R : Nat → Nat → Prop, R 0 0 ∧
      (∃ x, R x 0 ∧ ¬ R 0 x ∧ ¬ R x x) ∧
      (∃ y, R 0 y ∧ ¬ R y 0 ∧ ¬ R y y) := by
  refine ⟨fun x y => (x = 0 ∧ (y = 0 ∨ y = 2)) ∨ (x = 1 ∧ y = 0),
    Or.inl ⟨rfl, Or.inl rfl⟩, ⟨1, Or.inr ⟨rfl,rfl⟩, ?_, ?_⟩,
    ⟨2, Or.inl ⟨rfl,Or.inr rfl⟩, ?_, ?_⟩⟩ <;> decide

/-- An example of nonemptiness with no selection of a privileged root. -/
theorem roots : (∃ z : Int, z * z = 4) ∧
    ¬ (∃ z : Int, z * z = 4 ∧ ∀ w : Int, w * w = 4 → w = z) := by
  refine ⟨⟨2, by decide⟩, ?_⟩
  rintro ⟨z, _, u⟩
  have h := u 2 (by decide)
  have k := u (-2) (by decide)
  omega

/-- Identity at the reference level and disagreement at the level of presentations. -/
theorem morning {S A : Type} (ref : S → A) (m e : S)
    (same : ref m = ref e) (diff : m ≠ e) :
    (∀ p : A → Prop, p (ref m) ↔ p (ref e)) ∧
    ∃ accepts : S → Prop, accepts m ∧ ¬ accepts e := by
  exact ⟨fun p => by rw [same], fun s => m = s, rfl, diff⟩

/-- Purposefully partial evaluation of a single ordinary predication. -/
def evaluate {A : Type} (p : A → Bool) (name : Option A) := name.map p

theorem odysseus {A : Type} (p : A → Bool) (name : Option A) :
    (evaluate p name = none ↔ name = none) ∧
    (evaluate p name = some false ↔ ∃ x, name = some x ∧ p x = false) := by
  cases name <;> simp [evaluate]

/-- The report may be correct about two thoughts differing in truth value. -/
theorem copernicus {T : Type} (bel trueOf : T → Prop) (a b : T)
    (ha : bel a) (hb : bel b) (na : ¬ trueOf a) (tb : trueOf b) :
    ¬ (∀ t, bel t → trueOf t) ∧ ¬ (∀ t, bel t → ¬ trueOf t) ∧ a ≠ b := by
  exact ⟨fun k => na (k a ha), fun k => k b hb tb, fun e => na (e.symm ▸ tb)⟩

/-- Only the direction from identity of extensions to agreement is needed. -/
theorem collision {A : Type} (ext : (A → Prop) → A) :
    ¬ ∀ P Q, ext P = ext Q → ∀ x, P x ↔ Q x := by
  intro agree
  let d := fun x => ∃ Q, ext Q = x ∧ ¬ Q x
  have h : ¬ d (ext d) := by
    rintro ⟨Q, eq, n⟩
    exact n ((agree d Q eq.symm (ext d)).mp ⟨Q,eq,n⟩)
  exact h ⟨d,rfl,h⟩

/-- Our displaced diagonal. The exception allowed by the 1903 repair is avoided. -/
theorem displaced {A : Type} (s : A → A) (inj : ∀ a b, s a = s b → a = b)
    (moves : ∀ a, s a ≠ a) (ext : (A → Prop) → A) :
    ¬ ∀ P Q, ext P = ext Q → ∀ x, x ≠ ext P → (P x ↔ Q x) := by
  intro agree
  let d := fun x => ∃ Q, s (ext Q) = x ∧ ¬ Q x
  have h : ¬ d (s (ext d)) := by
    rintro ⟨Q, eq, n⟩
    have e := inj _ _ eq
    exact n ((agree d Q e.symm _ (moves (ext d))).mp ⟨Q,eq,n⟩)
  exact h ⟨d,rfl,h⟩

def shift (d x y : Int) := y = x + d

theorem distances (a b x z : Int) :
    ((∃ y, shift a x y ∧ shift b y z) ↔ shift (a+b) x z) ∧
    (shift a x z ↔ shift (-a) z x) := by
  unfold shift
  constructor
  · constructor
    · rintro ⟨y, hy, hz⟩
      omega
    · intro h
      exact ⟨x + a, rfl, by omega⟩
  · constructor <;> intro h <;> omega

/-- Compare two definitions built from the full and truncated lists of marks. -/
theorem rectangle {A : Type} (par right : A → Prop) :
    (∀ x, (par x ∧ right x) ↔ right x) ↔ (∀ x, right x → par x) := by
  exact ⟨fun h x r => ((h x).mpr r).1, fun h x => ⟨And.right, fun r => ⟨h x r,r⟩⟩⟩

def indicated (uttered offset : Int) := uttered + offset

theorem foliage {Tree : Type} (green : Tree → Int → Prop) (t : Tree) (day : Int) :
    (green t (indicated day 0) ↔ green t (indicated (day+1) (-1))) ∧
    (¬ (∀ q : Tree → Int → Prop,
      q t (indicated day 0) ↔ q t (indicated (day+1) 0))) := by
  unfold indicated
  constructor
  · rw [show day + 1 + -1 = day + 0 by omega]
  · intro h
    have n := (h (fun _ d => d = day + 0)).mp rfl
    omega

/-- Distances from (0,0) and (1,0), then signed double area on this base. -/
def radii (x y : Int) := (x*x + y*y, (x-1)*(x-1) + y*y)
def signed (x y : Int) := 1*y - 0*x

theorem basePlane :
    (radii 0 1 = radii 0 (-1) ∧ (1 : Int) ≠ -1) ∧
    ∀ x y u v : Int, radii x y = radii u v → signed x y = signed u v →
      x = u ∧ y = v := by
  refine ⟨by decide, ?_⟩
  intro x y u v h k
  simp only [radii, Prod.mk.injEq, Int.sub_mul, Int.mul_sub, Int.mul_one, Int.one_mul] at h
  simp [signed] at k
  omega

/-- The order comparison allowed in the chosen integer test. -/
theorem squareNonneg (z : Int) : 0 ≤ z*z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have k : 0 ≤ -z := by omega
    rw [← Int.neg_mul_neg z z]
    exact Int.mul_nonneg k k

/-- Affine chart for the two circles with centres (0,0) and (0,-1).
    Put y = 2. The real and imaginary parts of x² have to be -1 and 0. -/
def squarePair (x y : Int) := (x*x-y*y, x*y+y*x)
theorem imaginary :
    (∀ t : Int, (t*t+4 = 3 ↔ t*t+9 = 8) ∧ t*t+4 ≠ 3) ∧
    squarePair 0 1 = (-1,0) ∧ squarePair 0 (-1) = (-1,0) ∧
    (1 : Int) ≠ -1 := by
  refine ⟨fun t => ?_,by decide⟩
  have := squareNonneg t
  omega

/-- In the 1879 conditional, knowledge of the compound does
    not settle either constituent in isolation. -/
theorem quadrature :
    (∃ q h : Prop, (q → h) ∧ q ∧ h) ∧
    (∃ q h : Prop, (q → h) ∧ ¬q ∧ ¬h) ∧
    (∃ q h : Prop, (q → h) ∧ ¬q ∧ h) :=
  ⟨⟨True,True,id,trivial,trivial⟩,⟨False,False,id,id,id⟩,
    ⟨False,True,fun _ => trivial,id,trivial⟩⟩

def fourth (x : Int) := (x*x)*(x*x)

/-- 1882, Über den Zweck der Begriffsschrift, pp. 104–105. -/
theorem powers :
    (∀ x : Int, x*x = 9 → fourth x = 81) ∧
    ((1:Int)*1 ≠ 9 ∧ fourth 1 ≠ 81 ∧ (1*1 = (9:Int) → fourth 1 = 81)) := by
  refine ⟨fun x eq => ?_,by decide⟩
  rw [fourth, eq]; decide

/-- The inner generality belongs to the antecedent. m = 17, x = 3. -/
theorem gothic :
    (∀ m : Int, (∀ x : Int, x*x = 4 → fourth x = m) → m = 16) ∧
    ¬ (∀ m x : Int, (x*x = 4 → fourth x = m) → m = 16) ∧
    (((3:Int)*3 = 4 → fourth 3 = 17) ∧ (17:Int) ≠ 16) := by
  refine ⟨fun m h => (h 2 rfl).symm,?_,by decide⟩
  intro h
  exact (by decide : (17:Int) ≠ 16) (h 17 3 (by decide))

/-- Check what happens if one uses integers as the domain in the
    square-root example. An existence premise restores the inference. -/
theorem emptyRadical :
    (∀ x : Int, (∃ a, a*a = x) → (∀ b, b*b = x → b = x) → x = 0) ∧
    ¬ (∀ x : Int, (∀ b, b*b = x → b = x) → x = 0) := by
  constructor
  · rintro x ⟨a,h⟩ u
    have ha := u a h
    have hb := u (-a) (by rw [Int.neg_mul_neg,h])
    omega
  · intro h
    apply (by decide : (-1:Int) ≠ 0)
    apply h
    intro a eq
    have := squareNonneg a
    omega

/-- Putting a universally satisfied predicate into a particular
    judgement, and asking what follows if the predicate is restricted. -/
theorem being {A : Type} (real : A → Prop) :
    ((∀ f : A → Prop, (∃ x, f x) ↔ ∃ x, real x ∧ f x) ↔ ∀ x, real x) ∧
    (∀ f : A → Prop, (∃ x, f x) ↔ ∃ x, x = x ∧ f x) := by
  constructor
  · constructor
    · intro h a
      obtain ⟨x,hx,rfl⟩ := (h (fun y => y = a)).mp ⟨a,rfl⟩
      exact hx
    · intro h f
      exact ⟨fun ⟨x,hx⟩ => ⟨x,h x,hx⟩,fun ⟨x,_,hx⟩ => ⟨x,hx⟩⟩
  · exact fun _ => ⟨fun ⟨x,hx⟩ => ⟨x,rfl,hx⟩,fun ⟨x,_,hx⟩ => ⟨x,hx⟩⟩

/-- The Iliad, counted in books and as one poem. No bijection of
    the two stipulated index sets. -/
theorem divided :
    (∃ index : Fin 24 → Fin 1, ∀ p, ∃ i, index i = p) ∧
    ¬ (∃ index : Fin 24 → Fin 1, ∀ i j, index i = index j → i = j) := by
  refine ⟨⟨fun _ => 0,fun p => ⟨0,?_⟩⟩,?_⟩
  · exact Fin.ext (by omega)
  · rintro ⟨f,u⟩
    have e : f 0 = f 1 := Fin.ext (by omega)
    exact (by decide : (0:Fin 24) ≠ 1) (u 0 1 e)

/-- The horizontal in Grundgesetze I, §§5–6. x is an object in this
    model, not a truth value by type. The vertical stroke is not coded. -/
inductive Item where
  | yes | no | numeral (n : Int)
  deriving DecidableEq

def horizontal : Item → Item
  | .yes => .yes
  | _ => .no

def stroke : Item → Item
  | .yes => .no
  | _ => .yes

theorem horizontalLaw (x : Item) :
    (horizontal x = x ↔ x = .yes ∨ x = .no) ∧
    horizontal (horizontal x) = horizontal x ∧ stroke (stroke x) = horizontal x ∧
    stroke (horizontal x) = stroke x ∧
    stroke (stroke (.numeral 2)) ≠ .numeral 2 := by
  cases x <;> simp [horizontal,stroke]

/-- §10. A recoding can preserve all pairwise identities. -/
theorem rename {F O : Type} (e : F → O) (s : O → O)
    (one : ∀ x y, s x = s y → x = y) (w : ∃ f, s (e f) ≠ e f) :
    (∀ f g, s (e f) = s (e g) ↔ e f = e g) ∧
    ¬ (∀ f x, s (e f) = x ↔ e f = x) := by
  obtain ⟨f,h⟩ := w
  exact ⟨fun x y => ⟨one _ _,congrArg s⟩,fun t => h ((t f (e f)).mpr rfl)⟩

/-- §10 note 1. A restricted fragment: include singletons and one
    empty concept, assume equality of extensions reflects membership.
    No need for an extension operation on all concepts. -/
theorem singleton {A : Type} (s : A → A) (empty : A)
    (separate : ∀ a, s a ≠ empty) :
    (∃ x, s x ≠ x) ∧ ¬ (∀ x, s x = x) :=
  ⟨⟨empty,separate empty⟩,fun h => separate empty (h empty)⟩

/-- §11. The fallback returns the supplied argument, which
    represents the value-range. No comprehension law is presupposed. -/
inductive Denotes (p : Int → Prop) (input : Int) : Int → Prop where
  | sole (x) (iffx : ∀ t, p t ↔ t = x) : Denotes p input x
  | unchanged (noneSuch : ¬ ∃ x, ∀ t, p t ↔ t = x) : Denotes p input input

theorem article (c d e : Int) :
    Denotes (fun x => x + 3 = 5) c 2 ∧
    Denotes (fun x => x*x = 1) d d ∧ Denotes (fun x => x ≠ x) e e := by
  refine ⟨.sole 2 (by intro t; omega),.unchanged ?_,.unchanged ?_⟩
  · rintro ⟨x,h⟩
    have ha := (h (-1)).mp (by decide)
    have hb := (h 1).mp (by decide)
    omega
  · rintro ⟨x,h⟩
    exact ((h x).mpr rfl) rfl

/-- A fragment of §31: any one restriction of a partial assignment
    may be total on old inputs without being total on new ones. -/
theorem enlarged :
    ∃ f : Bool → Option Bool, (∀ x, x = true → ∃ y, f x = some y) ∧
      ¬ (∀ x, ∃ y, f x = some y) := by
  refine ⟨fun x => if x then some true else none,?_,?_⟩
  · rintro x rfl
    exact ⟨true,rfl⟩
  · intro h
    obtain ⟨y,eq⟩ := h false
    cases eq

/-- Frege's 1906 criticism of Korselt's proposed test.
    A pair can sometimes be jointly true and sometimes fail to be
    jointly true, even where one claim entails the other. -/
theorem thresholds :
    (∃ a : Int, a > 1 ∧ a > 0) ∧ (∃ a : Int, ¬(a > 1 ∧ a > 0)) ∧
    (∀ a : Int, a > 1 → a > 0) ∧ ¬ (∀ a : Int, a > 0 → a > 1) := by
  exact ⟨⟨2,by decide⟩,⟨0,by decide⟩,by omega,by intro h; have := h 1 (by decide); omega⟩

/-- Both arguments are applications of the very same rule. -/
theorem berlin (inBerlin inRome guilty : Prop)
    (neg : ¬inBerlin → ¬guilty) (pos : inRome → ¬guilty) :
    (¬inBerlin → ¬guilty) ∧ (inRome → ¬guilty) ∧
    (¬inBerlin ∨ inRome → ¬guilty) :=
  ⟨fun h => neg h,fun h => pos h,fun h => h.elim neg pos⟩

/-- A single negative jury answer leaves three possible pairs. -/
def joint (a b : Bool) := a && b

theorem jury (a b : Bool) :
    (joint a b = false ↔ (a,b) = (false,false) ∨
      (a,b) = (true,false) ∨ (a,b) = (false,true)) ∧
    (joint a b = true ↔ a = true ∧ b = true) := by
  cases a <;> cases b <;> decide

/-- Use the author's order: the first slot is the consequent
    in the sixth combination. -/
def compound (a b : Bool) :=
  [a && b, !(a && b), !a && !b, !(!a && !b), !a && b, !(!a && b)]

theorem six (a b : Bool) :
    compound a b = [a && b, !a || !b, !(a || b), a || b, b && !a, !b || a] ∧
    (compound a b = compound b a ↔ a = b) := by
  cases a <;> cases b <;> decide

/-- The two occurrences in the relational reading need one and
    the same assignment. Merely finding some bearer of each fails. -/
theorem someone :
    (∀ p q : Bool → Prop, (∀ x, p x → q x) → (∃ x, p x) → ∃ x, q x) ∧
    ¬ (∀ p q : Bool → Prop, ((∃ x, p x) → ∃ y, q y) → ∀ x, p x → q x) := by
  refine ⟨fun _ _ h ⟨x,hx⟩ => ⟨x,h x hx⟩,?_⟩
  intro h
  exact (by decide : true ≠ false)
    (h (fun x => x = true) (fun y => y = false) (fun _ => ⟨false,rfl⟩) true rfl)

/-- Remove the extra map in displaced. From two distinguishable
    objects and the proposed coding itself, manufacture a moving
    injection. This is a reconstruction, not a proof from Frege's text. -/
theorem movingCode {A : Type} (u v : A) (diff : u ≠ v) (ext : (A → Prop) → A)
    (same : ∀ p q, (∀ t, p t ↔ q t) → ext p = ext q) :
    ¬ ∀ P Q, ext P = ext Q → ∀ x, x ≠ ext P → (P x ↔ Q x) := by
  intro agree
  let a := ext (fun _ => True)
  let h := fun x => ext (fun t => t = x)
  have off : h a ≠ a := by
    intro fixed
    have all : ∀ t, ¬¬t = a := by
      intro t neq
      exact neq ((agree (fun _ => True) (fun z => z = a)
        fixed.symm t neq).mp trivial)
    exact all u (fun hu => all v (fun hv => diff (hu.trans hv.symm)))
  let code := fun x t => t = x ∨ (h x = x ∧ t = a)
  let s := fun x => ext (code x)
  have move : ∀ x, s x ≠ x := by
    intro x fx
    have notfixed : h x ≠ x := by
      intro hx
      have ne : a ≠ x := fun eq => off (by rw [eq]; exact hx)
      have eq : ext (code x) = ext (fun z => z = x) := fx.trans hx.symm
      exact ne ((agree _ _ eq a (fun t => ne (t.trans fx))).mp (Or.inr ⟨hx,rfl⟩))
    have eq : s x = h x := same (code x) (fun z => z = x) (fun _ =>
      ⟨fun h' => h'.elim id (fun k => False.elim (notfixed k.1)),Or.inl⟩)
    exact notfixed (eq.symm.trans fx)
  have recover : ∀ x y, s x = s y → x = y ∨ x = a := by
    intro x y eq
    have m : code y x := (agree (code x) (code y) eq x
      (fun hx => move x hx.symm)).mp (Or.inl rfl)
    exact m.elim Or.inl (fun k => Or.inr k.2)
  have inj : ∀ x y, s x = s y → x = y := by
    intro x y e
    rcases recover x y e with hxy|hx
    · exact hxy
    rcases recover y x e.symm with hyx|hy
    · exact hyx.symm
    · exact hx.trans hy.symm
  exact displaced s inj move ext agree

/-- Even the conclusion about agreement alone suffices if
    extensionally equal predicates can be identified in Lean. -/
theorem twoObjects {A : Type} (u v : A) (diff : u ≠ v) (ext : (A → Prop) → A) :
    ¬ ∀ P Q, ext P = ext Q → ∀ x, x ≠ ext P → (P x ↔ Q x) :=
  movingCode u v diff ext fun _ _ h => congrArg ext (funext fun x => propext (h x))

/-- Concept fragment of the displayed V′, p. 262. Keep the two
    exceptions separate until identity has actually been given. -/
def revised {A : Type} (e : (A → Prop) → A) :=
  ∀ p q, e p = e q ↔ ∀ x, x ≠ e p → x ≠ e q → (p x ↔ q x)

theorem bound {A : Type} (e : (A → Prop) → A) (law : revised e) :
    ∀ u v : A, ¬ u ≠ v := by
  intro u v ne
  apply movingCode u v ne e (fun p q eq => (law p q).mpr (fun x _ _ => eq x))
  intro p q eq x away
  exact (law p q).mp eq x away (fun eq' => away (eq'.trans eq.symm))

/-- The one-object domain satisfies this fragment of V′. -/
theorem oneObject :
    ∃ e : (Unit → Prop) → Unit, revised e := by
  refine ⟨fun _ => (),fun _ _ => ⟨?_,fun _ => rfl⟩⟩
  rintro _ ⟨⟩ h
  exact False.elim (h rfl)

/-- The equality-producing direction by itself can hold even
    for a map that identifies all concepts. -/
theorem direction :
    ∃ e : (Bool → Prop) → Bool,
      (∀ p q, (∀ x, x ≠ e p → x ≠ e q → (p x ↔ q x)) → e p = e q) ∧
      ¬ (∀ p q, e p = e q → ∀ x, x ≠ e p → x ≠ e q → (p x ↔ q x)) := by
  refine ⟨fun _ => true,fun _ _ _ => rfl,?_⟩
  intro h
  exact (h (fun _ => True) (fun _ => False) rfl false
    (by decide) (by decide)).mp trivial

end Read.Frege

namespace Scope.Frege
open Read.Frege

/-- 已有一个整数满足条件，便断定那个整数由条件唯一确定。 -/
theorem altered_roots : ¬ (
    (∃ n : Int, n * n = 4) ∧ (∃ n : Int, n * n = 4 ∧ ∀ m : Int, m * m = 4 → m = n)) := by
  intro h
  obtain ⟨n,_,u⟩ := h.2
  exact (by decide : (2 : Int) ≠ -2)
    ((u 2 (by decide)).trans (u (-2) (by decide)).symm)

/-- 拿掉一假一真的前提，只凭 p、q 都被相信，就断定所信并非全真也并非全假，且 p、q 有别。 -/
theorem altered_copernicus : ¬ (
    ∀ {I : Type} (B V : I → Prop) (p q : I), B p → B q → ¬ (∀ x, B x → V x) ∧ ¬ (∀ x, B x → ¬ V x) ∧ p ≠ q) := by
  intro h
  have t := h (fun _ : Unit => True) (fun _ => True) () () trivial trivial
  exact t.1 (fun _ x => x)

end Scope.Frege
