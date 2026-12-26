import PhilosophyLean.FregeRussellBooks

/-!
《概念文字》1879 年本，25–88 页。按原次序重建 1–133。
这里有两种读法共用一份推演。L 可保存公式的树形，也可取逻辑解释。
每行必须对任意 L 适用。不能凭两个命题等真就把一个式子改写成另一个。
相等可用于项和可判断内容。全称式可约束项，也可约束一元性质。
这些是这段推演实际用到的类型。每个概括步骤仍使用 Lean 变量绑定。
-/
namespace FregeReplay
open PhilosophyLean.Frege.Book

structure Language where
  Obj : Type
  Form : Type
  cond : Form → Form → Form
  neg : Form → Form
  same : Obj → Obj → Form
  idem : Form → Form → Form
  objects : (Obj → Form) → Form
  predicates : ((Obj → Form) → Form) → Form

inductive Compare (L : Language) : Type → Type 1
  | obj : Compare L L.Obj
  | content : Compare L L.Form

inductive Bind (L : Language) : Type → Type 1
  | obj : Bind L L.Obj
  | property : Bind L (L.Obj → L.Form)

variable {L : Language} {A : Type}

def Compare.eq : Compare L A → A → A → L.Form
  | .obj => L.same
  | .content => L.idem

def Bind.close : Bind L A → (A → L.Form) → L.Form
  | .obj => L.objects
  | .property => L.predicates

inductive Proof (L : Language) : L.Form → Type 1 where
  | k {a b} : Proof L (L.cond a (L.cond b a))
  | s {a b c} : Proof L (L.cond (L.cond a (L.cond b c))
      (L.cond (L.cond a b) (L.cond a c)))
  | exchange {a b c} : Proof L (L.cond (L.cond a (L.cond b c)) (L.cond b (L.cond a c)))
  | contra {a b} : Proof L (L.cond (L.cond a b) (L.cond (L.neg b) (L.neg a)))
  | remove {a} : Proof L (L.cond (L.neg (L.neg a)) a)
  | put {a} : Proof L (L.cond a (L.neg (L.neg a)))
  | replace {X} (e : Compare L X) {x y} (P : X → L.Form) :
      Proof L (L.cond (e.eq x y) (L.cond (P x) (P y)))
  | refl {X} (e : Compare L X) (x : X) : Proof L (e.eq x x)
  | instanceOf {X} (q : Bind L X) (P : X → L.Form) (x : X) :
      Proof L (L.cond (q.close P) (P x))
  | mp {p q} : Proof L (L.cond p q) → Proof L p → Proof L q
  | g₀ {X} (q : Bind L X) {P : X → L.Form} :
      (∀ x, Proof L (P x)) → Proof L (q.close P)
  | g₁ {X} (q : Bind L X) {a} {P : X → L.Form} :
      (∀ x, Proof L (L.cond a (P x))) → Proof L (L.cond a (q.close P))
  | g₂ {X} (q : Bind L X) {a b} {P : X → L.Form} :
      (∀ x, Proof L (L.cond a (L.cond b (P x)))) →
        Proof L (L.cond a (L.cond b (q.close P)))

def semantics (X : Type) : Language where
  Obj := X
  Form := Prop
  cond a b := a → b
  neg := Not
  same := Eq
  idem := Eq
  objects P := ∀ x, P x
  predicates P := ∀ F, P F

/-- 忘掉证明数据，可回到旧演算。 -/
theorem forget {X : Type} {p : (semantics X).Form} (d : Proof (semantics X) p) : Original133.D p := by
  induction d using Proof.rec (L := semantics X) with
  | k => exact .k
  | s => exact .s
  | exchange => exact .exchange
  | contra => exact .contra
  | remove => exact .remove
  | put => exact .put
  | replace e P => cases e <;> exact .replace P
  | refl e x => cases e <;> exact .refl x
  | instanceOf q P x => cases q <;> exact .instanceOf P x
  | mp _ _ l r => exact .mp l r
  | g₀ q _ h => cases q <;> exact .g₀ h
  | g₁ q _ h => cases q <;> exact .g₁ h
  | g₂ q _ h => cases q <;> exact .g₂ h

local infixr:25 " ⟹ " => L.cond
local prefix:40 " ∼" => L.neg
local infix:50 " ≐ " => L.same
local infix:50 " ≡ₛ " => L.idem
open Proof
variable {a b c d e f : L.Form}

/- 14–16 节。条件式。-/
def n1 : Proof L (a ⟹ b ⟹ a) := k
def n2 : Proof L ((a ⟹ b ⟹ c) ⟹ (a ⟹ b) ⟹ a ⟹ c) := s
def n3 : Proof L ((b ⟹ c) ⟹ (a ⟹ b ⟹ c) ⟹ (a ⟹ b) ⟹ a ⟹ c) := mp n1 n2
def n4 : Proof L (((b ⟹ c) ⟹ a ⟹ b ⟹ c) ⟹ (b ⟹ c) ⟹ (a ⟹ b) ⟹ a ⟹ c) := mp n2 n3
def n5 : Proof L ((a ⟹ b) ⟹ (c ⟹ a) ⟹ c ⟹ b) := mp n4 n1
def n6 : Proof L ((a ⟹ b ⟹ c) ⟹ a ⟹ (d ⟹ b) ⟹ d ⟹ c) := mp n5 n5
def n7 : Proof L ((a ⟹ b) ⟹ (c ⟹ d ⟹ a) ⟹ c ⟹ d ⟹ b) := mp n6 n5
def n8 : Proof L ((a ⟹ b ⟹ c) ⟹ b ⟹ a ⟹ c) := exchange
def n9 : Proof L ((a ⟹ b) ⟹ (b ⟹ c) ⟹ a ⟹ c) := mp n8 n5
def n10 : Proof L (((a ⟹ b ⟹ c) ⟹ d) ⟹ (b ⟹ a ⟹ c) ⟹ d) := mp n9 n8
def n11 : Proof L (((a ⟹ b) ⟹ c) ⟹ b ⟹ c) := mp n9 n1
def n12 : Proof L ((a ⟹ b ⟹ c ⟹ d) ⟹ a ⟹ c ⟹ b ⟹ d) := mp n5 n8
def n13 : Proof L ((a ⟹ b ⟹ c ⟹ d) ⟹ c ⟹ a ⟹ b ⟹ d) := mp n12 n12
def n14 : Proof L ((a ⟹ b ⟹ c ⟹ d ⟹ e) ⟹ a ⟹ d ⟹ b ⟹ c ⟹ e) := mp n5 n13
def n15 : Proof L ((a ⟹ b ⟹ c ⟹ d ⟹ e) ⟹ d ⟹ a ⟹ b ⟹ c ⟹ e) := mp n12 n14
def n16 : Proof L ((a ⟹ b ⟹ c ⟹ d ⟹ e) ⟹ a ⟹ b ⟹ d ⟹ c ⟹ e) := mp n5 n12
def n17 : Proof L ((a ⟹ b ⟹ c ⟹ d) ⟹ b ⟹ c ⟹ a ⟹ d) := mp n16 n8
def n18 : Proof L ((a ⟹ b ⟹ c) ⟹ (d ⟹ a) ⟹ b ⟹ d ⟹ c) := mp n16 n5
def n19 : Proof L ((a ⟹ b ⟹ c) ⟹ (c ⟹ d) ⟹ a ⟹ b ⟹ d) := mp n18 n9
def n20 : Proof L ((a ⟹ b ⟹ c ⟹ d) ⟹ (d ⟹ e) ⟹ a ⟹ b ⟹ c ⟹ e) := mp n18 n19
def n21 : Proof L (((a ⟹ b) ⟹ c) ⟹ (a ⟹ d) ⟹ (d ⟹ b) ⟹ c) := mp n19 n9
def n22 : Proof L ((a ⟹ b ⟹ c ⟹ d ⟹ e ⟹ f) ⟹ a ⟹ b ⟹ c ⟹ e ⟹ d ⟹ f) := mp n5 n16
def n23 : Proof L ((a ⟹ b ⟹ c ⟹ d) ⟹ (e ⟹ a) ⟹ b ⟹ c ⟹ e ⟹ d) := mp n22 n18
def n24 : Proof L ((a ⟹ b) ⟹ a ⟹ c ⟹ b) := mp n12 n1
def n25 : Proof L ((a ⟹ b ⟹ c) ⟹ a ⟹ b ⟹ d ⟹ c) := mp n5 n24
def n26 : Proof L (a ⟹ b ⟹ b) := mp n8 n1
def n27 : Proof L (a ⟹ a) := mp (n26 (a := a ⟹ a ⟹ a)) n1

/-- 43 页的中间式还保留一个不会出现在结论中的 b。n27 取了 b 为 a。 -/
def withMiddle (a b : L.Form) : Proof L (a ⟹ a) := mp (n26 (a := a ⟹ b ⟹ a)) n1

/- 17–19 节。否定和分情况推理。-/
def n28 : Proof L ((a ⟹ b) ⟹ ∼b ⟹ ∼a) := contra
def n29 : Proof L ((a ⟹ b ⟹ c) ⟹ a ⟹ ∼c ⟹ ∼b) := mp n5 n28
def n30 : Proof L ((a ⟹ b ⟹ c) ⟹ b ⟹ ∼c ⟹ ∼a) := mp n10 n29
def n31 : Proof L (∼∼a ⟹ a) := remove
def n32 : Proof L ((a ⟹ b ⟹ ∼∼c) ⟹ a ⟹ b ⟹ c) := mp n7 n31
def n33 : Proof L ((∼a ⟹ b) ⟹ ∼b ⟹ a) := mp n32 n28
def n34 : Proof L ((a ⟹ ∼b ⟹ c) ⟹ a ⟹ ∼c ⟹ b) := mp n5 n33
def n35 : Proof L ((a ⟹ ∼b ⟹ c) ⟹ ∼c ⟹ a ⟹ b) := mp n12 n34
def n36 : Proof L (a ⟹ ∼a ⟹ b) := mp n34 n1
def n37 : Proof L (((∼a ⟹ b) ⟹ c) ⟹ a ⟹ c) := mp n9 n36
def n38 : Proof L (∼a ⟹ a ⟹ b) := mp n8 n36
def n39 : Proof L ((∼a ⟹ a) ⟹ ∼a ⟹ b) := mp n2 n38
def n40 : Proof L (∼a ⟹ (∼b ⟹ b) ⟹ b) := mp n35 n39
def n41 : Proof L (a ⟹ ∼∼a) := put
def n42 : Proof L (∼∼(a ⟹ a)) := mp n41 n27
def n43 : Proof L ((∼a ⟹ a) ⟹ a) := mp (n40 (a := ∼(a ⟹ a))) n42
def n44 : Proof L ((∼a ⟹ b) ⟹ (b ⟹ a) ⟹ a) := mp n21 n43
def n45 : Proof L ((a ⟹ ∼b ⟹ c) ⟹ a ⟹ (c ⟹ b) ⟹ b) := mp n5 n44
def n46 : Proof L ((∼a ⟹ b) ⟹ (a ⟹ b) ⟹ b) := mp n45 n33
def n47 : Proof L ((∼a ⟹ b) ⟹ (b ⟹ c) ⟹ (a ⟹ c) ⟹ c) := mp n21 n46
def n48 : Proof L ((a ⟹ ∼b ⟹ c) ⟹ (c ⟹ d) ⟹ (b ⟹ d) ⟹ a ⟹ d) := mp n23 n47
def n49 : Proof L ((∼a ⟹ b) ⟹ (a ⟹ c) ⟹ (b ⟹ c) ⟹ c) := mp n12 n47
def n50 : Proof L ((a ⟹ b) ⟹ (c ⟹ b) ⟹ (∼a ⟹ c) ⟹ b) := mp n17 n49
def n51 : Proof L ((a ⟹ b ⟹ c) ⟹ (d ⟹ c) ⟹ a ⟹ (∼b ⟹ d) ⟹ c) := mp n18 n50

/- 20–22 节。同一与全称。-/
section
variable (E : Compare L A) {x y : A}
def n52 (P : A → L.Form) : Proof L (E.eq x y ⟹ P x ⟹ P y) := replace E P
def n53 (P : A → L.Form) : Proof L (P x ⟹ E.eq x y ⟹ P y) := mp n8 (n52 E P)
def n54 (x : A) : Proof L (E.eq x x) := Proof.refl E x
def n55 : Proof L (E.eq x y ⟹ E.eq y x) := mp (n53 E (fun t => E.eq t x)) (n54 E x)
def n56 (P : A → L.Form) : Proof L ((E.eq y x ⟹ P y ⟹ P x) ⟹ E.eq x y ⟹ P y ⟹ P x) :=
  mp n9 (n55 E)
def n57 (P : A → L.Form) : Proof L (E.eq x y ⟹ P y ⟹ P x) := mp (n56 E P) (n52 E P)
end

section
variable (B : Bind L A) {x y : A} {P Q T : A → L.Form}
def n58 (P : A → L.Form) (x : A) : Proof L ((B.close (fun t => P t)) ⟹ P x) := instanceOf B P x
def n59 : Proof L (Q x ⟹ ∼P x ⟹ ∼(B.close (fun t => Q t ⟹ P t))) :=
  mp n30 (n58 B (fun t => Q t ⟹ P t) x)
def n60 : Proof L ((B.close (fun t => T t ⟹ Q t ⟹ P t)) ⟹ Q x ⟹ T x ⟹ P x) :=
  mp n12 (n58 B (fun t => T t ⟹ Q t ⟹ P t) x)
def n61 : Proof L ((P x ⟹ a) ⟹ (B.close (fun t => P t)) ⟹ a) := mp n9 (n58 B P x)
def n62 : Proof L (Q x ⟹ (B.close (fun t => Q t ⟹ P t)) ⟹ P x) :=
  mp n8 (n58 B (fun t => Q t ⟹ P t) x)
def n63 : Proof L (Q x ⟹ a ⟹ (B.close (fun t => Q t ⟹ P t)) ⟹ P x) := mp n24 (n62 B)
def n64 : Proof L ((T y ⟹ Q x) ⟹ (B.close (fun t => Q t ⟹ P t)) ⟹ T y ⟹ P x) := mp n18 (n62 B)
def n65 : Proof L ((B.close (fun t => T t ⟹ Q t)) ⟹ (B.close (fun t => Q t ⟹ P t)) ⟹ T x ⟹ P x) :=
  mp (n61 B (P := fun t => T t ⟹ Q t) (x := x)) (n64 B)
def n66 : Proof L ((B.close (fun t => Q t ⟹ P t)) ⟹ (B.close (fun t => T t ⟹ Q t)) ⟹ B.close (fun t => T t ⟹ P t)) :=
  mp n8 (g₂ B fun _ => (n65 B))
def n67 : Proof L ((a ⟹ b ⟹ B.close P) ⟹ a ⟹ b ⟹ P x) := mp n7 (n58 B P x)
def n68 (P : A → L.Form) (x : A) : Proof L ((B.close (fun t => P t)) ≡ₛ b ⟹ b ⟹ P x) :=
  mp (n67 B (P := P) (x := x)) (n57 .content (fun t : L.Form => t))
end

/- 24–27 节。先设遗传，再设第一层。-/
variable {x y z m v : L.Obj} {P Q T : L.Obj → L.Form} {R : L.Obj → L.Obj → L.Form}
def Y (R : L.Obj → L.Obj → L.Form) (x : L.Obj) (P : L.Obj → L.Form) :=
  L.objects (fun t => R x t ⟹ P t)
def H (R : L.Obj → L.Obj → L.Form) (P : L.Obj → L.Form) :=
  L.objects (fun x => P x ⟹ Y R x P)
def S (R : L.Obj → L.Obj → L.Form) (x y : L.Obj) :=
  L.predicates (fun P => H R P ⟹ Y R x P ⟹ P y)

def n69 : Proof L ((L.objects (fun t => P t ⟹ Y R t P)) ≡ₛ H R P) := n54 .content _
def n70 : Proof L (H R P ⟹ P x ⟹ Y R x P) :=
  mp (n68 .obj (fun t => P t ⟹ Y R t P) x) n69
def n71 : Proof L ((Y R x P ⟹ R x y ⟹ P y) ⟹ H R P ⟹ P x ⟹ R x y ⟹ P y) :=
  mp n19 n70
def n72 : Proof L (H R P ⟹ P x ⟹ R x y ⟹ P y) :=
  mp n71 (n58 .obj (fun t => R x t ⟹ P t) y)
def n73 : Proof L ((H R P ⟹ P x) ⟹ H R P ⟹ R x y ⟹ P y) := mp n2 n72
def n74 : Proof L (P x ⟹ H R P ⟹ R x y ⟹ P y) := mp n8 n72
def n75 : Proof L ((L.objects (fun t => P t ⟹ Y R t P)) ⟹ H R P) :=
  mp (n52 .content (fun t : L.Form => t)) n69
def n76 : Proof L ((L.predicates (fun P => H R P ⟹ Y R x P ⟹ P y)) ≡ₛ S R x y) := n54 .content _
def n77 : Proof L (S R x y ⟹ H R P ⟹ Y R x P ⟹ P y) :=
  mp (n68 .property (fun F => H R F ⟹ Y R x F ⟹ F y) P) n76
def n78 : Proof L (H R P ⟹ Y R x P ⟹ S R x y ⟹ P y) := mp n17 n77
def n79 : Proof L ((H R P ⟹ Y R x P) ⟹ H R P ⟹ S R x y ⟹ P y) := mp n2 n78
def n80 : Proof L ((P x ⟹ H R P ⟹ Y R x P) ⟹ P x ⟹ H R P ⟹ S R x y ⟹ P y) :=
  mp n5 n79
def n81 : Proof L (P x ⟹ H R P ⟹ S R x y ⟹ P y) :=
  mp n80 (g₂ .obj fun _ => n74)
def n82 : Proof L ((a ⟹ P x) ⟹ H R P ⟹ a ⟹ S R x y ⟹ P y) := mp n18 n81
def n83 : Proof L (H R (fun t => ∼P t ⟹ Q t) ⟹ P x ⟹ S R x y ⟹ ∼P y ⟹ Q y) :=
  mp (n82 (P := fun t => ∼P t ⟹ Q t)) n36
def n84 : Proof L (H R P ⟹ P x ⟹ S R x y ⟹ P y) := mp n8 n81

/- 28 节。严格跟随。-/
def n85 : Proof L (S R x y ⟹ Y R x P ⟹ H R P ⟹ P y) := mp n12 n77
def n86 : Proof L (((H R P ⟹ P y) ⟹ H R P ⟹ R y z ⟹ P z) ⟹
    S R x y ⟹ Y R x P ⟹ H R P ⟹ R y z ⟹ P z) := mp n19 n85
def n87 : Proof L (S R x y ⟹ Y R x P ⟹ H R P ⟹ R y z ⟹ P z) := mp n86 n73
def n88 : Proof L (R y z ⟹ S R x y ⟹ Y R x P ⟹ H R P ⟹ P z) := mp n15 n87
def n89 : Proof L ((L.predicates (fun P => H R P ⟹ Y R x P ⟹ P y)) ⟹ S R x y) :=
  mp (n52 .content (fun t : L.Form => t)) n76
def n90 : Proof L ((a ⟹ L.predicates (fun P => H R P ⟹ Y R x P ⟹ P y)) ⟹ a ⟹ S R x y) := mp n5 n89
def n91 : Proof L (R x y ⟹ S R x y) :=
  mp n90 (g₁ .property fun P => n63 .obj (Q := R x) (P := P))
def n92 : Proof L (x ≐ z ⟹ R x y ⟹ S R z y) :=
  mp (n53 .obj (fun t => R x y ⟹ S R t y)) n91
def n93 : Proof L ((L.predicates (fun P => Y R x P ⟹ H R P ⟹ P y)) ⟹ S R x y) :=
  mp n90 (g₁ .property fun _ => n60 .property (T := Y R x) (Q := H R) (P := fun F => F y))
def n94 : Proof L ((R y z ⟹ S R x y ⟹ L.predicates (fun P => Y R x P ⟹ H R P ⟹ P z)) ⟹
    R y z ⟹ S R x y ⟹ S R x z) := mp n7 n93
def n95 : Proof L (R y z ⟹ S R x y ⟹ S R x z) := mp n94 (g₂ .property fun _ => n88)
def n96 : Proof L (S R x y ⟹ R y z ⟹ S R x z) := mp n8 n95
def n97 : Proof L (H R (S R x)) := mp n75 (g₀ .obj fun _ => g₁ .obj fun _ => n96)
def n98 : Proof L (S R x y ⟹ S R y z ⟹ S R x z) := mp (n84 (P := S R x)) n97

/- 29–30 节。含首项的系列和比较性质。-/
def W (R : L.Obj → L.Obj → L.Form) (x z : L.Obj) := ∼S R x z ⟹ z ≐ x
def C (R : L.Obj → L.Obj → L.Form) (m t : L.Obj) := ∼S R t m ⟹ W R m t
def n99 : Proof L ((∼S R x z ⟹ z ≐ x) ≡ₛ W R x z) := n54 .content _
def n100 : Proof L (W R x z ⟹ ∼S R x z ⟹ z ≐ x) := mp (n57 .content (fun t : L.Form => t)) n99
def n101 : Proof L ((z ≐ x ⟹ R z v ⟹ S R x v) ⟹ (S R x z ⟹ R z v ⟹ S R x v) ⟹
    W R x z ⟹ R z v ⟹ S R x v) := mp n48 n100
def n102 : Proof L (W R x z ⟹ R z v ⟹ S R x v) := mp (mp n101 n92) n96
def n103 : Proof L ((z ≐ x ⟹ x ≐ z) ⟹ W R x z ⟹ ∼S R x z ⟹ x ≐ z) := mp n19 n100
def n104 : Proof L (W R x z ⟹ ∼S R x z ⟹ x ≐ z) := mp n103 (n55 .obj)
def n105 : Proof L ((∼S R x z ⟹ z ≐ x) ⟹ W R x z) := mp (n52 .content (fun t : L.Form => t)) n99
def n106 : Proof L (S R x z ⟹ W R x z) := mp n37 n105
def n107 : Proof L ((W R z y ⟹ R y v ⟹ S R z v) ⟹ W R z y ⟹ R y v ⟹ W R z v) :=
  mp n7 n106
def n108 : Proof L (W R z y ⟹ R y v ⟹ W R z v) := mp n107 n102
def n109 : Proof L (H R (W R x)) := mp n75 (g₀ .obj fun _ => g₁ .obj fun _ => n108)
def n110 : Proof L (Y R y (W R x) ⟹ S R y m ⟹ W R x m) := mp n78 n109
def n111 : Proof L (W R z y ⟹ R y v ⟹ ∼S R v z ⟹ W R z v) := mp n25 n108
def n112 : Proof L (z ≐ x ⟹ W R x z) := mp n11 n105
def n113 : Proof L ((W R z x ⟹ ∼S R z x ⟹ z ≐ x) ⟹ W R z x ⟹ ∼S R z x ⟹ W R x z) :=
  mp n7 n112
def n114 : Proof L (W R z x ⟹ C R x z) := mp n113 n104

/- 31 节。先约束输出，再约束输入。-/
def U (R : L.Obj → L.Obj → L.Form) :=
  L.objects (fun e => L.objects (fun d => R d e ⟹ L.objects (fun t => R d t ⟹ t ≐ e)))

def n115 : Proof L ((L.objects (fun e => L.objects (fun d => R d e ⟹ L.objects (fun t => R d t ⟹ t ≐ e)))) ≡ₛ U R) := n54 .content _
def n116 : Proof L (U R ⟹ L.objects (fun d => R d x ⟹ L.objects (fun t => R d t ⟹ t ≐ x))) :=
  mp (n68 .obj (fun e => L.objects (fun d => R d e ⟹ L.objects (fun t => R d t ⟹ t ≐ e))) x) n115
def n117 : Proof L (((L.objects (fun d => R d x ⟹ L.objects (fun t => R d t ⟹ t ≐ x))) ⟹
    R y x ⟹ L.objects (fun t => R y t ⟹ t ≐ x)) ⟹ U R ⟹ R y x ⟹ L.objects (fun t => R y t ⟹ t ≐ x)) :=
  mp n9 n116
def n118 : Proof L (U R ⟹ R y x ⟹ L.objects (fun t => R y t ⟹ t ≐ x)) :=
  mp n117 (n58 .obj (fun d => R d x ⟹ L.objects (fun t => R d t ⟹ t ≐ x)) y)
def n119 : Proof L (((L.objects (fun t => R y t ⟹ t ≐ x)) ⟹ R y v ⟹ v ≐ x) ⟹
    U R ⟹ R y x ⟹ R y v ⟹ v ≐ x) := mp n19 n118
def n120 : Proof L (U R ⟹ R y x ⟹ R y v ⟹ v ≐ x) :=
  mp n119 (n58 .obj (fun t => R y t ⟹ t ≐ x) v)
def n121 : Proof L ((v ≐ x ⟹ W R x v) ⟹ U R ⟹ R y x ⟹ R y v ⟹ W R x v) :=
  mp n20 n120
def n122 : Proof L (U R ⟹ R y x ⟹ R y v ⟹ W R x v) := mp n121 n112
def n123 : Proof L ((Y R y (W R x) ⟹ S R y m ⟹ W R x m) ⟹
    U R ⟹ R y x ⟹ S R y m ⟹ W R x m) := mp n19 (g₂ .obj fun _ => n122)
def n124 : Proof L (U R ⟹ R y x ⟹ S R y m ⟹ W R x m) := mp n123 n110
def n125 : Proof L ((W R x m ⟹ C R m x) ⟹ U R ⟹ R y x ⟹ S R y m ⟹ C R m x) :=
  mp n20 n124
def n126 : Proof L (U R ⟹ R y x ⟹ S R y m ⟹ C R m x) := mp n125 n114
def n127 : Proof L (U R ⟹ S R y m ⟹ R y x ⟹ C R m x) := mp n12 n126
def n128 : Proof L ((W R m y ⟹ R y x ⟹ C R m x) ⟹
    U R ⟹ C R m y ⟹ R y x ⟹ C R m x) := mp n51 n127
def n129 : Proof L (U R ⟹ C R m y ⟹ R y x ⟹ C R m x) := mp n128 n111
def n130 : Proof L (((L.objects (fun y => C R m y ⟹ Y R y (C R m))) ⟹ H R (C R m)) ⟹
    U R ⟹ H R (C R m)) := mp n9 (g₁ .obj fun _ => g₂ .obj fun _ => n129)
def n131 : Proof L (U R ⟹ H R (C R m)) := mp n130 n75
def n132 : Proof L ((H R (C R m) ⟹ S R x m ⟹ S R x y ⟹ C R m y) ⟹
    U R ⟹ S R x m ⟹ S R x y ⟹ C R m y) := mp n9 n131
def n133 : Proof L (U R ⟹ S R x m ⟹ S R x y ⟹ C R m y) :=
  mp n132 (n83 (P := fun t => S R t m) (Q := W R m))

/- 两个诊断。旧 D 是 Prop 上的谓词。从外部借命题外延性，可以把
   一个恒真式改写成另一个。这并非 1–133 的实际证法。 -/
theorem oldIdentity (p : Prop) :
    Original133.D ((p → p) = (¬¬(p → p))) := by
  have e : (p → p) = (¬¬(p → p)) :=
    propext ⟨fun h k => k h,fun _ => id⟩
  exact e ▸ (Original133.n54 (p → p))

/-- 用第二个分量记最外构造是否为条件。只用这个解释查同一规则的强弱。
    这套真值附带标签的解释不归给弗雷格。 -/
def marked : Language where
  Obj := Nat
  Form := Prop × Bool
  cond a b := (a.1 → b.1,true)
  neg a := (¬a.1,false)
  same x y := (x = y,false)
  idem a b := (a = b,false)
  objects P := (∀ x, (P x).1,false)
  predicates P := (∀ F, (P F).1,false)

theorem markedSound {p : marked.Form} (h : Proof marked p) : p.1 := by
  induction h using Proof.rec (L := marked) with
  | k => exact fun a _ => a
  | s => exact fun a b t => a t (b t)
  | exchange => exact fun h a b => h b a
  | contra => exact fun h a b => a (h b)
  | remove => exact Classical.byContradiction
  | put => exact fun a h => h a
  | replace e P => cases e <;> exact fun h x => h ▸ x
  | refl e _ => cases e <;> exact rfl
  | instanceOf q P t => cases q <;> exact fun h => h t
  | mp _ _ h i => exact h i
  | g₀ q _ h => cases q <;> exact h
  | g₁ q _ h => cases q <;> exact fun a x => h x a
  | g₂ q _ h => cases q <;> exact fun a b x => h x a b

/-- 式 27 与 42 可各自推出，其内容同一却不能以这些规则在任意记法中推出。 -/
theorem noUniformIdentity :
    ¬ ∀ (K : Language) (t : K.Form),
      Nonempty (Proof K (K.idem (K.cond t t) (K.neg (K.neg (K.cond t t))))) := by
  intro h
  obtain ⟨d⟩ := h marked (True,false)
  exact Bool.false_ne_true (congrArg Prod.snd (markedSound d).symm)

/- 把每次出现的项、关系、性质、条件、否定、内容同一和两个全称辖域
   写进树。非约束的名字与约束的层号用不同构造。 -/
inductive Term
  | free (i : Nat)
  | bound (level : Nat)
  deriving Repr, DecidableEq

inductive Formula
  | atom (i : Nat)
  | freePred (i : Nat) (x : Term)
  | pred (level : Nat) (x : Term)
  | rel (i : Nat) (x y : Term)
  | cond (a b : Formula)
  | neg (a : Formula)
  | same (x y : Term)
  | idem (a b : Formula)
  | allObj (a : Formula)
  | allPred (a : Formula)
  -- 核对缩写位置时保留四种符号。全展开时不使用它们。
  | heredity (body : Formula)
  | follows (x y : Term)
  | belongs (x y : Term)
  | functional
  deriving Repr, DecidableEq

def written : Language where
  Obj := Term
  Form := Nat → Formula
  cond a b d := .cond (a d) (b d)
  neg a d := .neg (a d)
  same x y _ := .same x y
  idem a b d := .idem (a d) (b d)
  objects P d := .allObj (P (.bound d) (d+1))
  predicates P d := .allPred (P (fun x _ => .pred d x) (d+1))

def edge (i : Nat) : written.Obj → written.Obj → written.Form :=
  fun x y _ => .rel i x y

def endLine (r : written.Obj → written.Obj → written.Form) (a b t : written.Obj) :
    written.Form :=
  written.cond (U (L := written) r)
    (written.cond (S (L := written) r a t)
      (written.cond (S (L := written) r a b) (C (L := written) r t b)))

/-- 用同一份带编号推演，先交付可读的树，再交付旧定义的推演标记。 -/
def tree133 : Proof written (endLine (edge 0) (.free 1) (.free 2) (.free 3)) :=
  n133 (L := written)

def readTree {f : written.Form} (_ : Proof written f) : Formula := f 0

theorem compare133 {X : Type} (r : X → X → Prop) (a b t : X) :
    Original133.D (Original133.U r → Original133.S r a t →
      Original133.S r a b → Original133.C r t b) :=
  forget (X := X) (n133 (L := semantics X))

end FregeReplay

/- 供审读器使用的另一套印刷记号。限于固定的二元关系 edge 0。
   形参的次序与同名定义一致，便于对实际类型做局部重标。 -/
namespace FregeReplay.Sign
abbrev Rel := written.Obj → written.Obj → written.Form

def H (_ : Language) (_ : Rel) (P : written.Obj → written.Form) : written.Form :=
  fun d => .heredity (P (.bound d) (d + 1))
def S (_ : Language) (_ : Rel) (x y : written.Obj) : written.Form :=
  fun _ => .follows x y
def W (_ : Language) (_ : Rel) (x y : written.Obj) : written.Form :=
  fun _ => .belongs x y
def U (_ : Language) (_ : Rel) : written.Form :=
  fun _ => .functional
def C (l : Language) (r : Rel) (m t : written.Obj) : written.Form :=
  written.cond (written.neg (S l r t m)) (W l r m t)
end FregeReplay.Sign

namespace FregeReplay
variable {L : Language} {p : L.Form}

structure Probe (L : Language) where
  o : L.Obj
  f : L.Obj → L.Form

def Probe.take (v : Probe L) {X : Type} : Bind L X → X
  | .obj => v.o
  | .property => v.f

/-- 展开共用子推演。每次概括只读一次任取的实例，分别给分离和概括权重。 -/
def weigh (v : Probe L) (m g : Nat) : {p : L.Form} → Proof L p → Nat
  | _, .mp a b => weigh v m g a + weigh v m g b + m
  | _, .g₀ q u => weigh v m g (u (v.take q)) + g
  | _, .g₁ q u => weigh v m g (u (v.take q)) + g
  | _, .g₂ q u => weigh v m g (u (v.take q)) + g
  | _, _ => 0

def count133 (v : Probe L) (r : L.Obj → L.Obj → L.Form) (x y t : L.Obj) :=
  weigh v 1 0 (n133 (L := L) (R := r) (x := x) (y := y) (m := t))

/- 《算术基础》104 页脚注。这里试两种可以逐层撤掉的省写。
   暂不复用已经写过的推演。每个省写在短证中按一步计。 -/
inductive Short (L : Language) : L.Form → Type 1
  | line {a} : Proof L a → Short L a
  | mp {a b} : Short L (L.cond a b) → Short L a → Short L b
  | join {x y z} : Short L (L.same x y) → Short L (L.same y z) → Short L (L.same x z)
  | compare {r x t y} :
      Short L (U r) → Short L (S r x t) → Short L (S r x y) → Short L (C r t y)

def unroll : {a : L.Form} → Short L a → Proof L a
  | _, .line t => t
  | _, .mp h f => .mp (unroll h) (unroll f)
  | _, @Short.join _ x _ _ e f => .mp (.mp (n52 .obj (fun t => L.same x t)) (unroll f)) (unroll e)
  | _, .compare u f g => .mp (.mp (.mp n133 (unroll u)) (unroll f)) (unroll g)

def shortSteps (v : Probe L) : {a : L.Form} → Short L a → Nat
  | _, .line t => weigh v 1 0 t
  | _, .mp h f => shortSteps v h + shortSteps v f + 1
  | _, .join h f => shortSteps v h + shortSteps v f + 1
  | _, .compare u f g => shortSteps v u + shortSteps v f + shortSteps v g + 1

def extra (v : Probe L) : {a : L.Form} → Short L a → Nat
  | _, .line _ => 0
  | _, .mp h f => extra v h + extra v f
  | _, .join h f => extra v h + extra v f + 1
  | _, @Short.compare _ r x t y u f g => extra v u + extra v f + extra v g + count133 v r x y t + 2

theorem weighMP (v : Probe L) {a b : L.Form} (d : Proof L (L.cond a b)) (e : Proof L a) :
    weigh v 1 0 (.mp d e) = weigh v 1 0 d + weigh v 1 0 e + 1 := rfl

theorem recovering (v : Probe L) (d : Short L p) :
    weigh v 1 0 (unroll d) = shortSteps v d + extra v d := by
  induction d with
  | line h => exact (Nat.add_zero _).symm
  | mp h f i j =>
    simp only [unroll, weighMP, shortSteps, extra, i, j]
    omega
  | @join x y z h f i j =>
    have zero : weigh v 1 0 (n52 (L := L) .obj (x := y) (y := z) (fun t => L.same x t)) = 0 := rfl
    simp only [unroll, weighMP, shortSteps, extra, i, j, zero]
    omega
  | @compare r x t y u f g i j k =>
    simp only [unroll, weighMP, shortSteps, extra, i, j, k, count133]
    omega
end FregeReplay

namespace FregeReplay
variable {L : Language} (v : Probe L) (m g : Nat)

theorem costMP {a b : L.Form} (d : Proof L (L.cond a b)) (e : Proof L a) :
    weigh v m g (.mp d e) = weigh v m g d + weigh v m g e + m := rfl

theorem cost0 {X : Type} (q : Bind L X) {P : X → L.Form} (u : ∀ x, Proof L (P x)) :
    weigh v m g (.g₀ q u) = weigh v m g (u (v.take q)) + g := rfl

theorem cost1 {X : Type} (q : Bind L X) {a : L.Form} {P : X → L.Form}
    (u : ∀ x, Proof L (L.cond a (P x))) :
    weigh v m g (.g₁ q u) = weigh v m g (u (v.take q)) + g := rfl

theorem cost2 {X : Type} (q : Bind L X) {a b : L.Form} {P : X → L.Form}
    (u : ∀ x, Proof L (L.cond a (L.cond b (P x)))) :
    weigh v m g (.g₂ q u) = weigh v m g (u (v.take q)) + g := rfl
end FregeReplay
