namespace Recheck.WeathersonStudy

/- 《内在性质与组合原则》§§3–5。X 是各可能世界中的对象。
   R a b 指 a 和 b 能在同一世界充当 T 所说的两件构成物。
   这里只取 n＝1，且假定有这样的世界。B 中的析取另列，以免暗用外延性。 -/
structure Family {X : Type} (R : X → X → Prop) (I : (X → Bool) → Prop) : Prop where
  neg : ∀ p, I p → I (fun x => !(p x))
  conj : ∀ p q, I p → I q → I (fun x => p x && q x)
  disj : ∀ p q, I p → I q → I (fun x => p x || q x)
  pair : ∀ p q, I p → I q → (∃ x, p x = true) → (∃ y, q y = true) →
    ∃ a b, R a b ∧ p a = true ∧ q b = true

def Together {X : Type} (R : X → X → Prop) (p q : X → Bool) : Prop :=
  ∃ I, Family R I ∧ I p ∧ I q

def Same {X : Type} (p q : X → Bool) (a x : X) : Prop :=
  p a = p x ∧ q a = q x

/-- 从 p 和它的否定里选出 x 所有的那一项。 -/
theorem literal {X : Type} {R : X → X → Prop} {I : (X → Bool) → Prop}
    (h : Family R I) (p : X → Bool) (hp : I p) (x : X) :
    ∃ t, I t ∧ t x = true ∧ ∀ a, t a = true → p a = p x := by
  cases e : p x with
  | true => exact ⟨p,hp,e,fun _ a => a⟩
  | false =>
    refine ⟨fun y => !(p y), h.neg _ hp, congrArg Bool.not e, ?_⟩
    intro a ha
    exact (Bool.not_not (p a)).symm.trans (congrArg Bool.not ha)

/-- 两个性质能同属一个满足 B、二物版 T 的集合，当且仅当任意两份已实现的
    取值组合都能在一对构成物上重现。反向构造由这些取值确定的一切性质。 -/
theorem criterion {X : Type} (R : X → X → Prop) (p q : X → Bool) :
    Together R p q ↔
      ∀ x y, ∃ a b, R a b ∧ Same p q a x ∧ Same p q b y := by
  constructor
  · rintro ⟨I,h,hp,hq⟩
    have test (x : X) : ∃ t, I t ∧ t x = true ∧ ∀ a, t a = true → Same p q a x := by
      obtain ⟨f,hf,fx,af⟩ := literal h p hp x
      obtain ⟨g,hg,gx,ag⟩ := literal h q hq x
      refine ⟨fun a => f a && g a, h.conj _ _ hf hg, by change (f x && g x) = true; rw [fx,gx]; rfl, ?_⟩
      intro a ha
      have both (u v : Bool) : (u && v) = true → u = true ∧ v = true := by
        cases u <;> cases v <;> decide
      have e := both _ _ ha
      exact ⟨af a e.1,ag a e.2⟩
    intro x y
    obtain ⟨f,hf,fx,af⟩ := test x
    obtain ⟨g,hg,gy,ag⟩ := test y
    obtain ⟨a,b,r,fa,gb⟩ := h.pair f g hf hg ⟨x,fx⟩ ⟨y,gy⟩
    exact ⟨a,b,r,af a fa,ag b gb⟩
  · intro realise
    let I (f : X → Bool) := ∀ a x, Same p q a x → f a = f x
    refine ⟨I,?_,fun _ _ h => h.1,fun _ _ h => h.2⟩
    constructor
    · exact fun _ h a x e => congrArg Bool.not (h a x e)
    · intro p q f g a x e
      change (p a && q a) = (p x && q x)
      rw [f a x e,g a x e]
    · intro p q f g a x e
      change (p a || q a) = (p x || q x)
      rw [f a x e,g a x e]
    · rintro f g hf hg ⟨x,hx⟩ ⟨y,hy⟩
      obtain ⟨a,b,r,ax,by'⟩ := realise x y
      exact ⟨a,b,r,(hf _ _ ax).trans hx,(hg _ _ by').trans hy⟩

/-- §4。整个世界无论取哪一件都同真同假的性质，
    若确能在不同世界分别取得两个值，便不能进入这种集合。 -/
theorem uniform {X : Type} (R : X → X → Prop) (p : X → Bool)
    (fixed : ∀ a b, R a b → p a = p b) (x y : X)
    (hx : p x = true) (hy : p y = false) : ¬ Together R p p := by
  intro h
  obtain ⟨a,b,r,ax,by'⟩ := (criterion _ _ _).mp h x y
  exact Bool.false_ne_true ((by'.1.trans hy).symm.trans
    ((fixed a b r).symm.trans (ax.1.trans hx)))

/-- §5。若在所有这样的有序对中，第一件的 p、q 都一致，
    则只要二者同属一个这样的集合，所有世界的每件物上也一致。 -/
theorem agreement {X : Type} (R : X → X → Prop) (p q : X → Bool)
    (inPairs : ∀ a b, R a b → p a = q a)
    (h : Together R p q) (x : X) : p x = q x := by
  obtain ⟨a,b,r,ax,_⟩ := (criterion _ _ _).mp h x x
  exact ax.1.symm.trans ((inPairs a b r).trans ax.2)

/-- 按 §5 字母约定，c 立方体、l 独处、m 无真部分、h 球体。 -/
def prose (c l m h : Bool) := (c && !(l && m)) || (l && m && h)
def displayed (c l m h : Bool) := (c && !(l && m)) || (l && c && h)

/-- 照排式，LCS 蕴涵是立方体。独处的简单球体检出两种读法的差别。 -/
theorem readings :
    (∀ c l m h, displayed c l m h = true → c = true) ∧
    prose false true true true = true ∧ displayed false true true true = false ∧
    displayed true true true false = false := by
  refine ⟨?_,rfl,rfl,rfl⟩
  intro c l m h
  cases c <;> cases l <;> cases m <;> cases h <;> decide

/- 例模。只给无真部分的立方体和球体。single 是独处的简单物。
   left 和 right 同记一对物体的两种形状，由构造子分出所在位置。 -/
inductive Item where
  | single (cube : Bool)
  | left (l r : Bool)
  | right (l r : Bool)
open Item

def mates : Item → Item → Prop
  | .left l r, .right u v | .right l r, .left u v => l = u ∧ r = v
  | _, _ => False

def shape : Item → Bool
  | .single c | .left c _ | .right _ c => c

def alone : Item → Bool
  | .single _ => true
  | _ => false

def applyRule (f : Bool → Bool → Bool → Bool → Bool) (x : Item) :=
  f (shape x) (alone x) true (!(shape x))

/-- 只要在成对的场合照形状取值，独处时如何赋值并不妨碍单独入选。 -/
theorem aloneAllowed (p : Item → Bool)
    (hl : ∀ l r, p (.left l r) = l) (hr : ∀ l r, p (.right l r) = r) :
    Together mates p p := by
  apply (criterion _ _ _).mpr
  intro x y
  exact ⟨left (p x) (p y),right (p x) (p y),⟨rfl,rfl⟩,
    ⟨hl _ _,hl _ _⟩,⟨hr _ _,hr _ _⟩⟩

/-- 两套规则若只在独处时改动形状的取值，哪怕只改一处，
    就不能与形状同属一个满足 B、二物版 T 的集合。 -/
theorem jointTest (p : Item → Bool)
    (hl : ∀ l r, p (.left l r) = l) (hr : ∀ l r, p (.right l r) = r) :
    Together mates p shape ↔ ∀ c, p (.single c) = c := by
  constructor
  · intro h c
    apply agreement mates p shape _ h (.single c)
    intro a b r
    cases a with
    | single _ => cases r
    | left _ _ => exact hl _ _
    | right _ _ => exact hr _ _
  · intro f
    apply (criterion _ _ _).mpr
    have eq (x : Item) : p x = shape x := by
      cases x with
      | single c => exact f c
      | left _ _ => exact hl _ _
      | right _ _ => exact hr _ _
    intro x y
    exact ⟨left (shape x) (shape y),right (shape x) (shape y),⟨rfl,rfl⟩,
      ⟨(hl _ _).trans (eq x).symm,rfl⟩,⟨(hr _ _).trans (eq y).symm,rfl⟩⟩

/-- 立方体、文字定义、网页排式各自能入选。后两者都不能与立方体同选。
    对网页排式，取独处的简单立方体作反向见证。 -/
theorem blocking :
    Together mates shape shape ∧
    Together mates (applyRule prose) (applyRule prose) ∧
    Together mates (applyRule displayed) (applyRule displayed) ∧
    ¬ Together mates (applyRule prose) shape ∧
    ¬ Together mates (applyRule displayed) shape := by
  have a : ∀ l r, applyRule prose (.left l r) = l := by
    intro l r; cases l <;> rfl
  have b : ∀ l r, applyRule prose (.right l r) = r := by
    intro l r; cases r <;> rfl
  have c : ∀ l r, applyRule displayed (.left l r) = l := by
    intro l r; cases l <;> rfl
  have d : ∀ l r, applyRule displayed (.right l r) = r := by
    intro l r; cases r <;> rfl
  exact ⟨aloneAllowed shape (fun _ _ => rfl) (fun _ _ => rfl),
    aloneAllowed _ a b,aloneAllowed _ c d,
    fun h => Bool.false_ne_true (((jointTest _ a b).mp h false).symm),
    fun h => Bool.false_ne_true ((jointTest _ c d).mp h true)⟩

/-! ## 析取的上界 -/

/- 《真、更真、最真》§3。这里直接按原文 ≥ 排列参数。
   与前面 T 的用法无关。ge a b 表示 a 至少和 b 一样真。 -/
def First {X : Type} (ge : X → X → Prop) (join : X → X → X) : Prop :=
  ∀ a b c, ge (join a b) c ↔ ∀ s, ge s a → ge s b → ge s c

/-- 按网页 A3 末行，从左到右的一向已足以使任何两句同样真。 -/
theorem asPrinted {X : Type} (ge : X → X → Prop) (join : X → X → X)
    (refl : ∀ a, ge a a) (trans : ∀ a b c, ge a b → ge b c → ge a c)
    (line : ∀ a b c, ge c (join a b) → ge c a ∧ ge b c) (a b : X) :
    ge b a := by
  obtain ⟨left,right⟩ := line a b _ (refl _)
  exact trans _ _ _ right left

/-- 另从 A3 首行推出按上界读法应有的末行。 -/
theorem fromFirst {X : Type} (ge : X → X → Prop) (join : X → X → X)
    (refl : ∀ a, ge a a) (trans : ∀ a b c, ge a b → ge b c → ge a c)
    (first : First ge join) (a b c : X) :
    ge c (join a b) ↔ ge c a ∧ ge c b := by
  constructor
  · intro h
    exact ⟨trans _ _ _ h ((first _ _ _).mpr fun _ x _ => x),
      trans _ _ _ h ((first _ _ _).mpr fun _ _ y => y)⟩
  · rintro ⟨ca,cb⟩
    exact (first _ _ _).mp (refl _) c ca cb

/-- 用任意多点上的成立情况作比较。此处的否定在每一点取反。 -/
def above {W : Type} (p q : W → Bool) := ∀ w, q w = true → p w = true
def either {W : Type} (p q : W → Bool) (w : W) := p w || q w
def opposite {W : Type} (p : W → Bool) (w : W) := !(p w)

/-- 逐点语义满足 A3 首行和由它读出的末行。 -/
theorem twoLines (W : Type) :
    First (@above W) either ∧
    ∀ p q r : W → Bool, above r (either p q) ↔ above r p ∧ above r q := by
  have first : First (@above W) either := by
    intro p q r
    have left : above (either p q) p := by
      intro w h
      unfold either
      rw [h]; rfl
    have right : above (either p q) q := by
      intro w h
      unfold either
      rw [h]; cases p w <;> rfl
    constructor
    · intro e s a b w rw'
      have split (x y : Bool) : (x || y) = true → x = true ∨ y = true := by
        cases x <;> cases y <;> decide
      exact (split _ _ (e w rw')).elim (a w) (b w)
    · exact fun h => h _ left right
  exact ⟨first,fromFirst _ _ (fun _ _ h => h)
    (fun _ _ _ f g w h => f w (g w h)) first⟩

/-- 两点各自取反。一个点真、另一个点假的句子，与自己的否定不可比。 -/
theorem incomparable :
    ¬ above (fun b : Bool => b) (opposite (fun b => b)) ∧
    ¬ above (opposite (fun b : Bool => b)) (fun b => b) :=
  ⟨fun h => Bool.false_ne_true (h false rfl),fun h => Bool.false_ne_true (h true rfl)⟩


end Recheck.WeathersonStudy
