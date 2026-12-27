import PhilosophyLean.FregeRussellBooks

/- 《数学哲学导论》第九章第 91、94–95 页。
   《数学原理》卷二 *166、*176、*186。用载集上的函数读首异位。
   反例中所有序列的载集都等于其关系的场。不把无坐标函数的单元类
   说成 *176·151 的空关系的场。 -/
namespace Recheck.Exponents
open PhilosophyLean.Russell.Book PhilosophyLean.Russell.Book.Infinite
open PhilosophyLean.Russell.Book.Likeness

universe u v w
variable {A : Type u} {B : Type v} {C : Type w}
variable {P : A → A → Prop} {Q : B → B → Prop} {R : C → C → Prop}

def Exp (P : A → A → Prop) (Q : B → B → Prop) (f g : B → A) :=
  ∃ b, P (f b) (g b) ∧ ∀ a, Q a b → a ≠ b → f a = g a

-- @2565 若指标良序，取值按严格全序比大小，首异位比较也给出严格全序。|只证明排得成序。没有推出函数也良序。
theorem ordered (p : Serial P) (q : WellOrdered Q) : Serial (Exp P Q) := by
  constructor
  · exact fun _ ⟨_,h,_⟩ => p.diverse _ h
  · rintro x y z ⟨i,h,u⟩ ⟨j,k,t⟩
    by_cases e : i=j
    · subst j
      exact ⟨i,p.trans h k,fun a r ne => (u a r ne).trans (t a r ne)⟩
    · rcases q.1.connected i j e with l|l
      · exact ⟨i,(t i l e) ▸ h,fun a r ne =>
          (u a r ne).trans (t a (q.1.trans r l)
            (by intro d; subst a; exact q.1.diverse j (q.1.trans r l)))⟩
      · exact ⟨j,(u j l (Ne.symm e)).symm ▸ k,fun a r ne =>
          (u a (q.1.trans r l) (by intro d; subst a; exact q.1.diverse i (q.1.trans r l))).trans (t a r ne)⟩
  · intro f g ne
    have miss : ∃ a, f a ≠ g a := by
      apply Classical.byContradiction
      exact fun no => ne (funext fun a => Classical.byContradiction fun u => no ⟨a,u⟩)
    obtain ⟨i,h,m⟩ := q.2 _ miss
    have u (a) (l : Q a i) : f a = g a :=
      Classical.byContradiction (fun k => m a k l)
    exact (p.connected _ _ h).imp (fun t => ⟨i,t,fun a l _ => u a l⟩)
      (fun t => ⟨i,t,fun a l _ => (u a l).symm⟩)

-- @2565 若外层关系 R 无自环，则任意 f、g 满足先按 Q 再按 R 取幂所得的关系，当且仅当把两表展开为以外层指标在前、内层指标在后的有序对作参数后，满足按 R、Q 的字典序积取幂所得的关系。|对应 *176·57。外层关系不自连。内层关系即使有回边也须保留异位限制。
theorem outerFirst (r : ∀ c, ¬ R c c) (f g : C → B → A) :
    Exp (Exp P Q) R f g ↔
      Exp P (lex R Q) (fun p => f p.1 p.2) (fun p => g p.1 p.2) := by
  constructor
  · rintro ⟨c,⟨b,t,u⟩,v⟩
    refine ⟨(c,b),t,?_⟩
    rintro ⟨z,y⟩ (h|⟨e,h⟩) ne
    · change R z c at h
      exact congrFun (v z h (fun d => r c (d ▸ h))) y
    · change z = c at e
      subst z
      exact u y h (fun k => ne (Prod.ext rfl k))
  · rintro ⟨⟨c,b⟩,t,v⟩
    refine ⟨c,⟨b,t,?_⟩,?_⟩
    · exact fun y l ne => v (c,y) (.inr ⟨rfl,l⟩) (fun e => ne (congrArg Prod.snd e))
    · exact fun z l ne => funext fun y => v (z,y) (.inl l) (fun e => ne (congrArg Prod.fst e))

-- @2565 给定 P、Q，若 R 无自环，则 (P 的 Q 次幂) 的 R 次幂与 P 的字典序积 R 乘 Q 次幂之间存在保持并反映关系的双射。|在带有给定载集的关系上给出保序的双射。未交换到 Q 乘 R。
theorem powerPower (P : A → A → Prop) (Q : B → B → Prop) (r : ∀ c, ¬ R c c) :
    Nonempty (Correlator (Exp (Exp P Q) R) (Exp P (lex R Q))) := by
  refine ⟨⟨fun f p => f p.1 p.2,?_,?_,outerFirst r⟩⟩
  · exact fun e => funext fun c => funext fun b => congrFun e (c,b)
  · exact fun f => ⟨fun c b => f (c,b),rfl⟩

-- @2565 任给三种关系 P、Q、R，把指标按先 Q 后 R 拼接，取以 P 为底的幂，所得关系与两个幂按先比 Q 表、相等再比 R 表组成的关系之间，有保持并反映关系的双射。|幂的比较要求某一位上有 P 关系，而先于它的其余各位对应相等。P 无自环时，作比较的那一位才一定有异。
theorem powerSum (P : A → A → Prop) (Q : B → B → Prop) (R : C → C → Prop) :
    Nonempty (Correlator (Exp P (join True Q R)) (lex (Exp P Q) (Exp P R))) := by
  let split := fun h : Sum B C → A => (fun b => h (.inl b),fun c => h (.inr c))
  refine ⟨⟨split,?_,?_,?_⟩⟩
  · intro h k e
    funext x
    cases x with
    | inl b => exact congrFun (congrArg Prod.fst e) b
    | inr c => exact congrFun (congrArg Prod.snd e) c
  · exact fun p => ⟨(fun | .inl b => p.1 b | .inr c => p.2 c),rfl⟩
  · intro f g
    constructor
    · rintro ⟨b|c,h,t⟩
      · exact Or.inl ⟨b,h,fun a l ne => t (.inl a) l (fun e => ne (Sum.inl.inj e))⟩
      · exact Or.inr ⟨funext fun a => t (.inl a) True.intro (fun e => Sum.noConfusion e),
          c,h,fun a l ne => t (.inr a) l (fun e => ne (Sum.inr.inj e))⟩
    · rintro (⟨b,h,t⟩|⟨e,c,h,t⟩)
      · refine ⟨.inl b,h,?_⟩
        rintro (a|a) l ne
        · exact t a l (fun e => ne (congrArg Sum.inl e))
        · exact False.elim l
      · refine ⟨.inr c,h,?_⟩
        rintro (a|a) l ne
        · exact congrFun e a
        · exact t a l (fun r => ne (congrArg Sum.inr r))

def bit (x y : Bool) := x = false ∧ y = true
def bits := Exp bit usual
def square := lex bit bit
def blocks := lex bits bits
def stream := Exp square usual

-- @2565 两个比特按假在前真在后的次序良序排列。|取两位是为保证关系的场确有两项。
theorem two : WellOrdered bit := by
  constructor
  · constructor
    · exact fun _ h => Bool.noConfusion (h.1.symm.trans h.2)
    · exact fun h t => ⟨h.1,t.2⟩
    · intro x y ne
      cases x <;> cases y <;> first | exact (ne rfl).elim | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩
  · intro F h
    by_cases e : F false
    · exact ⟨_,e,fun _ _ t => Bool.noConfusion t.2⟩
    · obtain ⟨x,f⟩ := h
      exact ⟨_,f,fun _ l t => e (t.1 ▸ l)⟩

-- @2565 按通常自然数次序作指标的比特表、两比特的字典序积、两张比特表的字典序积，以及以两比特的积为值并按自然数作指标的表，所定的四种关系全是严格全序。|一边先比第一整列，另一边逐行比两个格子。两边各自任给两张不同的表都能比。
theorem areOrders : Serial bits ∧ Serial square ∧ Serial blocks ∧ Serial stream := by
  have b := ordered two.1 natWell
  have s : Serial square := layersSerial two.1 (fun _ => two.1)
  exact ⟨b,s,layersSerial b (fun _ => b),ordered s natWell⟩

-- @2565 任给关系 P，以两项为指标的关系幂与用 P 作两层的字典序积之间，存在既保持又反映关系的双射。|此处以 false、true 指第一和第二位。
theorem twoPlaces (P : A → A → Prop) :
    Nonempty (Correlator (Exp P bit) (lex P P)) := by
  refine ⟨⟨fun f => (f false,f true),?_,?_,?_⟩⟩
  · intro f g e
    funext x
    cases x
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
  · exact fun p => ⟨(fun b => if b then p.2 else p.1),rfl⟩
  · intro f g
    constructor
    · rintro ⟨b,x,t⟩
      cases b with
      | false => exact .inl x
      | true => exact .inr ⟨t false ⟨rfl,rfl⟩ (by decide),x⟩
    · rintro (l|⟨e,r⟩)
      · exact ⟨false,l,fun _ h _ => Bool.noConfusion h.2⟩
      · refine ⟨true,r,?_⟩
        rintro b ⟨h,_⟩ _
        subst b
        exact e

-- @2565 若 P 和 Q 之间给定保持并反映关系的双射，则任取指标关系 R，在 P 的 R 次幂与 Q 的 R 次幂之间也存在保持并反映关系的双射。|指标关系保持原样。仅从目标表反查原像时取逆。
theorem onValues (m : Correlator P Q) (R : C → C → Prop) :
    Nonempty (Correlator (Exp P R) (Exp Q R)) := by
  refine ⟨⟨fun f c => m.map (f c),?_,?_,?_⟩⟩
  · exact fun e => funext fun c => m.inj (congrFun e c)
  · intro g
    exact ⟨fun c => Classical.choose (m.onto (g c)),
      funext fun c => Classical.choose_spec (m.onto (g c))⟩
  · intro f g
    exact ⟨fun ⟨b,l,h⟩ => ⟨b,(m.respects _ _).mp l,fun c t n => congrArg m.map (h c t n)⟩,
      fun ⟨b,l,h⟩ => ⟨b,(m.respects _ _).mpr l,fun c t n => m.inj (h c t n)⟩⟩

def pairDigit (d : Bool × Bool) : Nat := pairCode d.1.toNat d.2.toNat

def headCode (x : Nat → Bool × Bool) : Nat → Nat
  | 0 => 0
  | n+1 => pairCode (headCode x n) (pairDigit (x n))

-- @2565 两张逐行的表有相同的前 n 行码，则 n 以前每一行相同。|前缀长度另存。这里每行仅有四种可能。
theorem decode {x y : Nat → Bool × Bool} {n : Nat} (e : headCode x n = headCode y n) :
    ∀ i, i < n → x i = y i := by
  have digit : Inj pairDigit := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    obtain ⟨h₁,h₂⟩ := pairCodeInj h
    cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | contradiction
  induction n with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    obtain ⟨p,q⟩ := pairCodeInj e
    intro i l
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with t|rfl
    · exact ih p i t
    · exact digit q

def Breaks (x y : Nat → Bool × Bool) (k : Nat) :=
  square (x k) (y k) ∧ ∀ i, usual i k → i ≠ k → x i = y i

-- @2565 如果 x 与 y 在第 k 行分出先后，而 z 与 x 连第 k 行在内都相同，则 z 也先于 y。|所以隔开的许多区间不能共用同一份下端前缀。
theorem before {x y z : Nat → Bool × Bool} {k : Nat} (d : Breaks x y k)
    (e : headCode x (k+1) = headCode z (k+1)) : stream z y := by
  have p := decode e
  exact ⟨k,p k (Nat.lt_succ_self _) ▸ d.1,fun i l n =>
    (p i (Nat.lt_succ_of_lt l)).symm.trans (d.2 _ l n)⟩

-- @2565 无穷二值列没有到自然数的单射。|若有，结合谓词与二值列的配尽、单元子类的单射及双单射定理，会得到与对角论证冲突的配尽。
theorem manyRows : ¬ ∃ f : (Nat → Bool) → Nat, Inj f := by
  rintro ⟨f,i⟩
  obtain ⟨g,j,_⟩ := powerSetSize Nat
  exact (strictlyGreater Nat).2 (twoInjections (strictlyGreater Nat).1
    (g:=fun h => f (g h)) (fun _ _ e => j (i e)))

def low (a : Nat → Bool) := (a,fun _ : Nat => false)
def high (a : Nat → Bool) := (a,fun _ : Nat => true)

-- @2565 按列先后比较的表，不能保序嵌入按行比较的表。|每个第一列值都划出一个非退化区间。若有嵌入，每段会得到互异的有限前缀码，迫使二值列可数。
theorem noEmbedding : ¬ Embeds blocks stream := by
  rintro ⟨f,_,r⟩
  have ex (a) : ∃ k, Breaks (f (low a)) (f (high a)) k :=
    (r _ _).mp (Or.inr ⟨rfl,0,⟨rfl,rfl⟩,fun i l _ => (Nat.not_lt_zero i l).elim⟩)
  let k := fun a => Classical.choose (ex a)
  let code := fun a => pairCode (k a) (headCode (f (low a)) (k a+1))
  have disjoint {a b} (h : bits a b) (e : code a = code b) : False := by
    obtain ⟨d,p⟩ := pairCodeInj e
    change k a = k b at d
    change headCode _ (k a+1) = headCode _ (k b+1) at p
    rw [← d] at p
    have cross : stream (f (high a)) (f (low b)) := (r _ _).mp (Or.inl h)
    have s := areOrders.2.2.2
    have back := before (Classical.choose_spec (ex a)) p
    exact s.diverse _ (s.trans cross back)
  apply manyRows
  refine ⟨code,?_⟩
  intro a b e
  exact Classical.byContradiction fun ne => (areOrders.1.connected _ _ ne).elim
    (fun h => disjoint h e) (fun h => disjoint h e.symm)

-- @2565 两列无穷二值串与一列无穷二值对等多，按首异位比较却不同序。|同一反例也检验第 95 页所说不普遍成立的「同指数的两个幂相乘」。
theorem unequal :
    Same ((Nat → Bool) × (Nat → Bool)) (Nat → Bool × Bool) ∧
    ¬ Nonempty (Correlator (lex (Exp bit usual) (Exp bit usual))
      (Exp (lex bit bit) usual)) := by
  constructor
  · refine ⟨fun p i => (p.1 i,p.2 i),?_,fun g => ⟨(fun i => (g i).1,fun i => (g i).2),rfl⟩⟩
    exact fun _ _ e => Prod.ext (funext fun i => congrArg Prod.fst (congrFun e i))
      (funext fun i => congrArg Prod.snd (congrFun e i))
  · exact fun ⟨c⟩ => noEmbedding (correlates c)

-- @2565 以二项序作底、ω 作内指数、二项序作外指数，照《导论》第 95 页次序相乘，关系幂律失效。|右侧改按卷二 *176·57 调换指标积，前面的 powerPower 给出保序双射。本例连任意换一种配法也不能挽回原次序。
theorem printedFails :
    ¬ Nonempty (Correlator (Exp (Exp bit usual) bit) (Exp bit (lex usual bit))) := by
  rintro ⟨m⟩
  obtain ⟨c⟩ := twoPlaces bits
  obtain ⟨d⟩ := twoPlaces bit
  obtain ⟨a⟩ := powerPower bit bit natWell.1.diverse
  obtain ⟨b⟩ := onValues d usual
  exact unequal.2 ⟨(((c.reverse.compose m).compose a.reverse).compose b)⟩

def spike (n : Nat) (i : Nat) := decide (i=n)

-- @2565 无穷二值串上的次序 bits 不是良序。|证明选取只在一位写真的那些串，给出一个非空而没有首项的子类。
theorem notWell : ¬ WellOrdered bits := by
  intro h
  obtain ⟨_,⟨n,rfl⟩,least⟩ :=
    h.2 (fun f => ∃ n, f = spike n) ⟨_,0,rfl⟩
  refine least _ ⟨n+1,rfl⟩ ⟨n,?_,?_⟩
  · simp [spike,bit,Nat.ne_of_lt (Nat.lt_succ_self n)]
  · intro i l ne
    have less : i < n := l
    simp [spike,ne,Nat.ne_of_lt (Nat.lt_succ_of_lt less)]

open PhilosophyLean.Russell.Book.Kinds PhilosophyLean.Frege PhilosophyLean.Frege.Book

-- @2556 能嵌入某一良序的关系本身良序。|取任一非空子类的像。它的首项有原像。这里的嵌入两向保真。
theorem inheritWell (w : WellOrdered Q) (h : Embeds P Q) : WellOrdered P := by
  obtain ⟨f,j,r⟩ := h
  constructor
  · refine ⟨fun x p => w.1.diverse _ ((r _ _).mp p),
      fun a b => (r _ _).mpr (w.1.trans ((r _ _).mp a) ((r _ _).mp b)),?_⟩
    intro x y ne
    exact (w.1.connected (f x) (f y) (fun e => ne (j e))).imp (r _ _).mpr (r _ _).mpr
  · rintro D ⟨x,dx⟩
    obtain ⟨_,⟨a,da,rfl⟩,m⟩ := w.2 (fun b => ∃ t, D t ∧ f t = b) ⟨_,x,dx,rfl⟩
    exact ⟨a,da,fun y dy h => m (f y) ⟨y,dy,rfl⟩ ((r y a).mp h)⟩

-- @2556 通常次序的进列与倒排的进列皆成序列，按第 90 页的比较法两边都无法嵌入对方。|二者项数相同。将第 89 页的「最小」扩到一切无穷序列会碰到本例。
theorem opposed : Serial usual ∧ Serial (rev usual) ∧
    ¬ Embeds (rev usual) usual ∧ ¬ Embeds usual (rev usual) := by
  have h : ¬ Embeds (rev usual) usual := fun m => reverseNotWell (inheritWell natWell m)
  refine ⟨natWell.1,⟨Nat.lt_irrefl,fun a b => Nat.lt_trans b a,?_⟩,h,?_⟩
  · exact fun x y d => (natWell.1.connected y x (Ne.symm d))
  · rintro ⟨f,i,m⟩
    exact h ⟨f,i,fun x y => m y x⟩

-- @2556 当载集的数走有限次后继不能得到时，任意良序或与通常进列同序，或严格大于它。|逐一删去剩余部分的首项。Lean 用经典选取写出每一步唯一确定的首项。
theorem leastOrdinal (w : WellOrdered P)
    (h : ¬ InductiveNumber (numberExtension (fun _ : A => True))) :
    Nonempty (Correlator usual P) ∨ Smaller usual P := by
  have least (T : Noninductive A) := w.2 T.val (nonemptyOther T)
  let take := fun T : Noninductive A => (⟨_,(Classical.choose_spec (least T)).1⟩ : Subtype T.val)
  let S := stock take (⟨_,h⟩ : Noninductive A)
  let x := fun n => (take (S n)).val
  have low (n) (a : A) (i : (S n).val a) (d : a ≠ x n) : P (x n) a :=
    (w.1.connected a (x n) d).resolve_left ((Classical.choose_spec (least (S n))).2 a i)
  have rise (n k) (lt : n < k) : P (x n) (x k) := by
    have sub (b) (le : n < b) : ∀ a, (S b).val a → (S (n+1)).val a := by
      induction b with
      | zero => omega
      | succ b ih =>
        by_cases e : n = b
        · subst b
          exact fun _ t => t
        · exact fun a p => ih (by omega) a p.1
    have u := sub k lt _ (take (S k)).property
    exact low n _ u.1 u.2
  have j : Inj x := by
    intro n k e
    rcases Nat.lt_trichotomy n k with l|l|l
    · exact (w.1.diverse _ (e ▸ rise n k l : P (x k) (x k))).elim
    · exact l
    · exact (w.1.diverse _ (e ▸ rise k n l : P (x k) (x k))).elim
  have m (n k) : usual n k ↔ P (x n) (x k) := by
    refine ⟨rise n k,fun e => ?_⟩
    rcases Nat.lt_trichotomy n k with l|rfl|l
    · exact l
    · exact (w.1.diverse _ e).elim
    · exact (w.1.asymmetric _ _ e (rise k n l)).elim
  by_cases full : Onto x
  · exact Or.inl ⟨⟨x,fun e => j e,full,m⟩⟩
  obtain ⟨a,d⟩ : ∃ a, ∀ n, a ≠ x n := by
    apply Classical.byContradiction
    exact fun no => full fun b => Classical.byContradiction fun miss =>
      no ⟨b,fun n e => miss ⟨n,e.symm⟩⟩
  have remains (n) : (S n).val a := by
    induction n with
    | zero => exact True.intro
    | succ n ih => exact ⟨ih,d n⟩
  exact Or.inr (boundedCopy w j m a fun n => low n a (remains n) (d n))

-- @2557 严格全序上，每个尚有严格上界的选集都有紧接它的项，当且仅当每个非空子类有首项。|把空选集也列入左边。非空载集的首项正是紧接空集的项。康托尔 §12 先列首项，再由 A、B 联系两种表述。
theorem wellBySelection (s : Serial P) :
    (∀ D, (∃ x, After P D x) → ∃ x, Immediately P D x) ↔ WellOrdered P := by
  refine ⟨fun step => ⟨s,?_⟩,nextOfSelection⟩
  rintro F ⟨b,fb⟩
  let D := fun y => ∀ x, F x → P y x
  have up (x) (h : F x) : After P D x := fun _ d => d x h
  obtain ⟨a,h,k⟩ := step D ⟨b,up b fb⟩
  have m (x) (f : F x) := k x (up x f)
  refine ⟨a,?_,m⟩
  apply Classical.byContradiction
  intro n
  have d : D a := fun x f =>
    (s.connected a x (fun e => n (e.symm ▸ f))).resolve_right (m x f)
  exact s.diverse _ (h _ d)

-- @2556 任一严格小于普通进列的序，其载集只有归纳数那么多项。|故把第 89 页的「最小」弱读为无更小的无穷序型时，可以保留。反向进列与普通进列还可互不可比。
theorem minimal (p : Smaller P usual) :
    InductiveNumber (numberExtension (fun _ : A => True)) := by
  apply Classical.byContradiction
  intro inf
  rcases leastOrdinal (inheritWell natWell p.1) inf with ⟨⟨c⟩⟩|h
  · exact p.2 (correlates c)
  · exact p.2 h.1

abbrev Three := Sum Nat (Sum Nat Nat)
def three : Three → Three → Prop := join True usual (join True (rev usual) usual)
def segment (x : Three) := ∃ n, x = .inl n

-- @2557 一条进列接一条倒排进列再接一条进列，所得是严格全序，第一段的零在最前，每一项都有紧邻后项。第一段之后确有项，却没有紧接第一段的首项，且全序不是良序。|这是项目为检验定义设计的例子。只查首项和逐项的后继会漏掉整段。
theorem firstAndNext : Serial three ∧ (∀ y, ¬ three y (.inl 0)) ∧
    (∀ x, ∃ y, three x y ∧ ¬ ∃ z, three x z ∧ three z y) ∧
    (∃ y, After three segment y) ∧ (¬ ∃ y, Immediately three segment y) ∧
    ¬ WellOrdered three := by
  have u : ∃ y, After three segment y :=
    ⟨.inr (.inl 0),by rintro _ ⟨_,rfl⟩; exact True.intro⟩
  have t (n) : After three segment (.inr (.inl n)) := by
    rintro _ ⟨_,rfl⟩
    exact True.intro
  have k : ¬ ∃ y, Immediately three segment y := by
    rintro ⟨(n|(n|n)),h,r⟩
    · exact Nat.lt_irrefl n (h _ ⟨n,rfl⟩)
    · exact r _ (t (n+1)) (Nat.lt_succ_self n)
    · exact r _ (t 0) True.intro
  refine ⟨orderedSum natWell.1 (orderedSum opposed.2.1 natWell.1),?_,?_,u,k,
    fun w => k (nextOfSelection w segment u)⟩
  · rintro (y|y)
    · exact Nat.not_lt_zero y
    · exact id
  · rintro (n|(_|n))
    · refine ⟨.inl (n+1),Nat.lt_succ_self n,?_⟩
      rintro ⟨(z|z),h,l⟩ <;> simp [three,join,usual] at * <;> omega
    · rename_i n
      cases n with
      | zero =>
        refine ⟨.inr (.inr 0),True.intro,?_⟩
        rintro ⟨(z|(z|z)),h,l⟩ <;> simp [three,join,rev,usual] at * <;> omega
      | succ n =>
        refine ⟨.inr (.inl n),Nat.lt_succ_self n,?_⟩
        rintro ⟨(z|(z|z)),h,l⟩ <;> simp [three,join,rev,usual] at * <;> omega
    · refine ⟨.inr (.inr (n+1)),Nat.lt_succ_self n,?_⟩
      rintro ⟨(z|(z|z)),h,l⟩ <;> simp [three,join,rev,usual] at * <;> omega

-- @2558 严格全序允许对一切性质从首项和任意非空选集后的紧接项进行归纳，恰好当它是良序。|逆向为补证。假如非空的 F 没有首项，试验性质取「排在 F 的一切项以前」。
theorem byInduction (s : Serial P) : WellOrdered P ↔
    (∀ D : A → Prop, (∀ x, (∀ y, ¬ P y x) → D x) →
      (∀ H, (∃ y, H y) → Included H D → ∀ x, Immediately P H x → D x) → ∀ x, D x) := by
  refine ⟨selectionInduction,fun step => ⟨s,?_⟩⟩
  rintro F ⟨a,fa⟩
  apply Classical.byContradiction
  intro no
  let D := fun x => ∀ y, F y → P x y
  have test (x) (u : ∀ y, F y → ¬P y x) : D x := by
    intro y h
    exact (s.connected x y (fun e => no ⟨x,e.symm ▸ h,u⟩)).resolve_right (u y h)
  have all := step D (fun x u => test x (fun y _ => u y))
    (fun H _ sub x t => test x (fun y fy => t.2 y (fun z hz => sub z hz y fy)))
  exact s.diverse a (all a a fa)

end Recheck.Exponents
