import PhilosophyLean.FregeRussellBooks

/- 罗素第 153–154 页和 C. I. Lewis 1912、1914、1918。
   先检验实际可用的推断，后用任意一些情形试读几个式子。 -/
namespace Recheck.Implication

open PhilosophyLean.Russell.Book
universe u
variable {W : Type u}

-- @2709 若已知 r 蕴涵非 s，可以换得 s 蕴涵非 r。|第 153 页。靠析取换序便知道这条推理保真，不必先决定 r、s 的真假。
theorem exchange {r s : Prop} (h : implies r (¬s)) : implies s (¬r) :=
  h.elim Or.inr Or.inl

-- @2709 p 假或 q 真时，实质蕴涵都可成立。|第 153 页。第一种情况下用不上真前件。第二种情形若靠已知的 q 才建立蕴涵，q 就非由此新知。
theorem easy (p q : Prop) : (¬p → implies p q) ∧ (q → implies p q) := ⟨Or.inl,Or.inr⟩

def Material (p q : W → Prop) (w : W) := implies (p w) (q w)
def Strict (p q : W → Prop) := ∀ w, p w → q w
def plus (p q : W → Prop) (w : W) := p w ∨ q w
def either (p q : W → Prop) (_ : W) := ∀ v, p v ∨ q v
def both (p q : W → Prop) (w : W) := p w ∧ q w
def together (p q : W → Prop) (_ : W) := ∃ v, p v ∧ q v
def neg (p : W → Prop) (w : W) := ¬ p w
variable {p q r : W → Prop}

-- @2709 假定排中律。每个情形中从 p 到 q 的实质蕴涵都成立，当且仅当 p 严格蕴涵 q。|反向取经典排中。限制在给定情形集合，不判断情形集合本身是否穷尽可能。
theorem allCases (em : ∀ a : Prop, a ∨ ¬ a) :
    (∀ w, Material p q w) ↔ Strict p q :=
  ⟨fun h w a => detachment a (h w),fun h w => (em (p w)).elim (fun a => Or.inr (h w a)) Or.inl⟩

-- @2709 每一情形实质蕴涵都真，未必能断定前件处处假或后件处处真。|前后件都取「此处为真位」。只知道条件式并没有交付同一个在所有情形都成立的选支。
theorem unknownSide :
    ∃ p q : Bool → Prop, (∀ w, Material p q w) ∧ ¬ (∀ w, ¬ p w) ∧ ¬ (∀ w, q w) := by
  let p := fun b : Bool => b = true
  refine ⟨p,p,?_,fun h => h true rfl,fun h => Bool.false_ne_true (h false)⟩
  intro b
  cases b
  · exact Or.inl Bool.false_ne_true
  · exact Or.inr rfl

-- @2709 在两个布尔情形上，可取 p、q 使命名为 true 的情形中 p、q 以及从 p 到 q 的实质蕴涵都真，但 p 不严格蕴涵 q。|把两个不同的情形同时收入。现实处可以已有真前件和真后件。
theorem oneCase :
    ∃ p q : Bool → Prop, p true ∧ q true ∧ Material p q true ∧ ¬ Strict p q :=
  ⟨fun _ => True,fun i => i = true,trivial,rfl,Or.inr rfl,
    fun h => Bool.false_ne_true (h false trivial)⟩

-- @2709 若 q 是处处成立的，任给 p 都严格蕴涵 q。若 p 无处成立，也能严格蕴涵每个 q。|1914 年第 246 页。这里比第一处的真假多管了其余各处。左右两路各自成立。
theorem extremes (p q : W → Prop) :
    ((∀ w, ¬ p w) → Strict p q) ∧ ((∀ w, q w) → Strict p q) :=
  ⟨fun h w t => (h w t).elim,fun h w _ => h w⟩

-- @2709 在排中律下，p 的否定严格蕴涵 p，当且仅当 p 在每个情形中为真。|1914 年第 245 页。双重否定消去在第一方向显式使用。
theorem denial (em : ∀ a : Prop, a ∨ ¬ a) :
    Strict (neg p) p ↔ ∀ w, p w :=
  ⟨fun h w => (em (p w)).elim id (h w),fun h w _ => h w⟩

-- @2673 两层析取里，若外层要求遍及情形而里层只在当前位置取析取，交换前两项可行。|试读 1914 年第 243 页 S9。每个位置都能单独重新分组。
theorem s9 (p q r : W → Prop) :
    Strict (either p (plus q r)) (either q (plus p r)) := by
  intro _ h w
  rcases h w with a|b|c
  · exact .inr (.inl a)
  · exact .inl b
  · exact .inr (.inr c)

def Eight (W : Type u) := ∀ p q r : W → Prop,
    Strict (either p (either q r)) (either q (either p r))

-- @2673 假定排中律。对情形域 W 而言，1914 年的 S8 式普遍成立，当且仅当 W 至多有一个情形。|第 243 页。这里明列命题取遍所有谓词和经典排中。只检验这个模型，并未证明作者原演算自身推出这个结论。
theorem s8Test (em : ∀ a : Prop, a ∨ ¬ a) :
    Eight W ↔ ∀ a b : W, a = b := by
  constructor
  · intro h a b
    let q := fun i => a = i
    have k := h (fun _ => False) q (neg q) a (fun _ => Or.inr (fun i => em (q i))) b
    exact k.resolve_right (fun u => (u a).elim id (fun n => n rfl))
  · intro h p q r v antecedent a
    rcases antecedent a with pa|joint
    · exact Or.inr (fun b => Or.inl (h a b ▸ pa))
    · rcases joint a with qa|ra
      · exact Or.inl qa
      · exact Or.inr (fun b => Or.inr (h a b ▸ ra))

-- @2673 两个真假位置，外项总假，中项在一个位置真，末项为中项的否定，S8 的换位即失败。|给出具体赋值。内层析取在所有情形都满足，换位后失掉这项条件。
theorem twoCases : ¬ Eight Bool := by
  intro h
  let q := fun i : Bool => i = true
  have pre (i : Bool) : q i ∨ neg q i := by
    cases i
    · exact Or.inr Bool.false_ne_true
    · exact Or.inl rfl
  rcases h (fun _ => False) q (neg q) true (fun _ => Or.inr pre) false with u|v
  · exact Bool.false_ne_true u
  · exact (v true).elim id (fun n => n rfl)

-- @2673 先让后两项共同为真，再问能否和第一项相容，前两项可以交换。|1918 年第 300–301 页 3·02、3·14。这里列出交换前两项的方向，证人仍是同一处。
theorem joint (p q r : W → Prop) :
    Strict (together p (both q r)) (together q (both p r)) :=
  fun _ ⟨w,a,b,c⟩ => ⟨w,b,a,c⟩

inductive Day where
  | tue
  | thu

def tuesday (w : Day) := w = .tue
def thursday (w : Day) := w = .thu
def fridayTomorrow (w : Day) := w = .thu

-- @2673 在星期二这一处，星期二与「星期四和明天是星期五相容」相容，却与「星期四且明天是星期五」不相容。星期四与「星期二和明天是星期五相容」也不相容。|1918 年第 300 页。取两个候选日已经够用。最后一项顺便检验把两层都当相容时不可随便换序。
theorem calendar :
    together tuesday (together thursday fridayTomorrow) .tue ∧
    ¬ together tuesday (both thursday fridayTomorrow) .tue ∧
    ¬ together thursday (together tuesday fridayTomorrow) .tue := by
  refine ⟨⟨.tue,rfl,.thu,rfl,rfl⟩,?_,?_⟩
  · rintro ⟨w,x,y,_⟩
    cases x.symm.trans y
  · rintro ⟨_,_,w,x,y⟩
    cases x.symm.trans y

end Recheck.Implication
