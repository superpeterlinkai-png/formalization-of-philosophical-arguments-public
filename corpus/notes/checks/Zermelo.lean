import PhilosophyLean.FregeRussellBooks

/- Zermelo 1904，第 514–516 页。γ 以成员为左项。显式列出排中律。
   保留关系就可以从良序取代表，毋须把每个存在证明另行抽成函数。 -/
namespace Recheck.Zermelo
open PhilosophyLean.Frege PhilosophyLean.Frege.Book PhilosophyLean.Russell.Book
open PhilosophyLean.Russell.Book.Infinite PhilosophyLean.Russell.Book.Selections

universe u v
variable {A : Type u} {I : Type v}

abbrev EM := ∀ P : Prop, P ∨ ¬ P
abbrev Mark (A : Type u) := A → (A → Prop) → Prop
structure Choice (γ : Mark A) : Prop where
  live : ∀ P, (∃ x, P x) → ∃ x, γ x P
  inside : ∀ {x P}, γ x P → P x
  single : ∀ {x y P}, γ x P → γ y P → x = y

variable {γ : Mark A}

-- @2644 存在同一个选择关系为 A 的每一非空子类各选定唯一成员，当且仅当对任意同层指标域 I 及其索引的任意逐项非空子类族，都存在一个为该族每个指标各指定唯一成员的代表关系。|第 122–123 页。先确定整个关系，成员在左，每类恰取一员，容许各类共用。
theorem everyFamily : (∃ γ : Mark A, Choice γ) ↔
    ∀ (I : Type u) (F : I → A → Prop), (∀ i, ∃ a, F i a) → ∃ S, Represents F S := by
  constructor
  · rintro ⟨γ,h⟩ I F ne
    exact ⟨fun a i => γ a (F i), fun i => h.live (F i) (ne i),
      fun _ _ m => h.inside m, fun _ _ _ p q => h.single p q⟩
  intro h
  obtain ⟨S,total,inside,only⟩ := h (Live A) Subtype.val Subtype.property
  refine ⟨fun a P => ∃ n : ∃ x, P x, S a ⟨P,n⟩, ?_, ?_, ?_⟩
  · intro P n
    obtain ⟨a,m⟩ := total ⟨P,n⟩
    exact ⟨a,n,m⟩
  · rintro a P ⟨n,m⟩
    exact inside a ⟨P,n⟩ m
  · rintro a b P ⟨n,p⟩ ⟨_,q⟩
    exact only a b ⟨P,n⟩ p q

-- @2644 对非空子类所成的一个指标域有乘法公理，就有代表关系。|由给定函数取图。对空子类没有代表。
theorem ofPick (m : Multiplicative (Live A) A) : ∃ γ : Mark A, Choice γ := by
  obtain ⟨f,p⟩ := m Subtype.val Subtype.property
  refine ⟨fun a P => ∃ n : ∃ x, P x, f ⟨P,n⟩ = a, ?_, ?_, ?_⟩
  · exact fun P n => ⟨_,n,rfl⟩
  · rintro _ P ⟨n,rfl⟩
    exact p ⟨P,n⟩
  · rintro _ _ P ⟨_,rfl⟩ ⟨_,rfl⟩
    rfl

/- 第 514 页 3)。在原集合中截取任意一条合乎 γ 的良序。
   less 的两个端点须属于截出的集合。取余时却须从原集合减掉前段。 -/
structure Chain (γ : Mark A) where
  mem : A → Prop
  less : A → A → Prop
  ends : ∀ {x y}, less x y → mem x ∧ mem y
  irr : ∀ x, ¬ less x x
  trans : ∀ {x y z}, less x y → less y z → less x z
  cmp : ∀ {x y}, mem x → mem y → x ≠ y → less x y ∨ less y x
  first : ∀ P : A → Prop, (∃ x, mem x ∧ P x) →
    ∃ x, mem x ∧ P x ∧ ∀ y, P y → ¬ less y x
  picks : ∀ x, mem x → γ x (fun z => ¬ less z x)

def Matches (C D : Chain γ) (x : A) :=
  D.mem x ∧ ∀ y, C.less y x ↔ D.less y x

def Initial (C D : Chain γ) := ∀ x, C.mem x → Matches C D x

-- @2644 假定排中律，且 γ 对每一非空类恰好选出一个成员。同一 γ 下的任意两条合规良序，总有一条是另一条的初段，容许相等。|1904 年第 514–515 页第 5 步。取第一处分歧，再取另一序在共同前段之后的第一项，免去先比序型的引理。
theorem compareChains (em : EM) (g : Choice γ) (C D : Chain γ) :
    Initial C D ∨ Initial D C := by
  rcases em (∃ x, C.mem x ∧ ¬ Matches C D x) with ⟨x₀,h₀⟩ | all
  · obtain ⟨x,cx,bad,before⟩ := C.first (fun t => ¬ Matches C D t) ⟨x₀,h₀⟩
    have good : ∀ a, C.less a x → Matches C D a :=
      fun a ax => (em _).resolve_right fun b => before a b ax
    rcases em (∃ y, D.mem y ∧ ¬ C.less y x) with out | covered
    · obtain ⟨y,dy,outside,least⟩ := D.first (fun t => ¬ C.less t x) out
      have agree : ∀ a, C.less a x ↔ D.less a y := by
        intro a
        constructor
        · intro ax
          obtain ⟨da,eq⟩ := good a ax
          exact (D.cmp da dy (fun e => outside (e ▸ ax))).resolve_right
            (fun ya => outside (C.trans ((eq y).mpr ya) ax))
        · exact fun ay => (em _).resolve_right fun n => least a n ay
      have rem : (fun a => ¬ C.less a x) = (fun a => ¬ D.less a y) :=
        funext fun a => propext (not_congr (agree a))
      have xy := g.single (rem ▸ C.picks x cx : γ x (fun a => ¬ D.less a y)) (D.picks y dy)
      subst y
      exact False.elim (bad ⟨dy,agree⟩)
    right
    intro a da
    have ax : C.less a x := (em _).resolve_right fun n => covered ⟨a,da,n⟩
    exact ⟨(C.ends ax).1,fun y => ((good a ax).2 y).symm⟩
  exact Or.inl fun x cx => (em _).resolve_right fun n => all ⟨x,cx,n⟩

def Occurs (γ : Mark A) (x : A) := ∃ C : Chain γ, C.mem x
def Earlier (γ : Mark A) (y x : A) := ∃ C : Chain γ, C.less y x

-- @2644 在排中律下，设 γ 在每个非空类中恰选一个成员。若 x 出现在一条 γ 序里，则对每个 y，y 在这条序中先于 x，当且仅当有一条 γ 序让 y 先于 x。|第 515 页第 6 步。只在同一个 γ 下取并。
theorem agrees (em : EM) (g : Choice γ) (C : Chain γ) {x : A} (cx : C.mem x) (y : A) :
    C.less y x ↔ Earlier γ y x := by
  refine ⟨fun m => ⟨C,m⟩, ?_⟩
  rintro ⟨D,yx⟩
  rcases compareChains em g C D with h|h
  · exact ((h x cx).2 y).mpr yx
  · exact ((h x (D.ends yx).2).2 y).mp yx

/- 第 515 页第 7 步 I–IV。用包含任意一个候选者的 γ 序找到最小项。 -/
def fusion (em : EM) (g : Choice γ) : Chain γ where
  mem := Occurs γ
  less := Earlier γ
  ends := by
    rintro x y ⟨C,p⟩
    exact ⟨⟨C,(C.ends p).1⟩, C,(C.ends p).2⟩
  irr := by
    rintro x ⟨C,h⟩
    exact C.irr x h
  trans := by
    rintro x y z xy ⟨C,yz⟩
    exact ⟨C,C.trans ((agrees em g C (C.ends yz).1 x).mpr xy) yz⟩
  cmp := by
    rintro x y ⟨C,cx⟩ ⟨D,dy⟩ ne
    rcases compareChains em g C D with h|h
    · exact (D.cmp (h x cx).1 dy ne).imp (fun p => ⟨D,p⟩) (fun p => ⟨D,p⟩)
    · exact (C.cmp cx (h y dy).1 ne).imp (fun p => ⟨C,p⟩) (fun p => ⟨C,p⟩)
  first := by
    rintro P ⟨x,⟨C,cx⟩,px⟩
    obtain ⟨a,ca,pa,least⟩ := C.first P ⟨x,cx,px⟩
    exact ⟨a,⟨C,ca⟩,pa, fun y py p => least y py ((agrees em g C ca y).mpr p)⟩
  picks := by
    rintro x ⟨C,cx⟩
    have eq : (fun y => ¬ C.less y x) = (fun y => ¬ Earlier γ y x) :=
      funext fun y => propext (not_congr (agrees em g C cx y))
    exact eq ▸ C.picks x cx

/- 第 515–516 页 V。每条 γ 序只要余部非空就还能添上一项。 -/
def appendOne (em : EM) (g : Choice γ) (C : Chain γ) (z : A)
    (p : γ z (fun a => ¬ C.mem a)) : Chain γ where
  mem a := C.mem a ∨ a = z
  less a b := C.less a b ∨ C.mem a ∧ b = z
  ends := by
    rintro a b (ab|⟨ca,rfl⟩)
    · exact ⟨Or.inl (C.ends ab).1, Or.inl (C.ends ab).2⟩
    · exact ⟨Or.inl ca, Or.inr rfl⟩
  irr := by
    rintro a (aa|⟨ca,rfl⟩)
    · exact C.irr a aa
    · exact g.inside p ca
  trans := by
    rintro a b c (ab|⟨_,rfl⟩) (bc|⟨cb,rfl⟩)
    · exact Or.inl (C.trans ab bc)
    · exact Or.inr ⟨(C.ends ab).1,rfl⟩
    · exact False.elim (g.inside p (C.ends bc).1)
    · exact False.elim (g.inside p cb)
  cmp := by
    rintro a b (ca|rfl) (cb|rfl) ne
    · exact (C.cmp ca cb ne).imp Or.inl Or.inl
    · exact Or.inl (Or.inr ⟨ca,rfl⟩)
    · exact Or.inr (Or.inr ⟨cb,rfl⟩)
    · exact False.elim (ne rfl)
  first := by
    rintro P ⟨a,ca,pa⟩
    rcases em (∃ x, C.mem x ∧ P x) with yes|no
    · obtain ⟨x,cx,px,m⟩ := C.first P yes
      refine ⟨x,Or.inl cx,px,?_⟩
      rintro y py (yx|⟨_,rfl⟩)
      · exact m y py yx
      · exact g.inside p cx
    have az := ca.resolve_left (fun h => no ⟨a,h,pa⟩)
    refine ⟨a,Or.inr az,pa,?_⟩
    rintro y py (yx|⟨cy,_⟩)
    · exact no ⟨y,(C.ends yx).1,py⟩
    · exact no ⟨y,cy,py⟩
  picks := by
    rintro x (cx|rfl)
    · have e : (fun a => ¬ (C.less a x ∨ C.mem a ∧ x = z)) = (fun a => ¬ C.less a x) := by
        apply funext
        intro a
        apply propext
        exact ⟨fun h t => h (Or.inl t), fun h t =>
          (t.elim h (fun ⟨_,eq⟩ => g.inside p (eq ▸ cx)))⟩
      rw [e]
      exact C.picks x cx
    · have e : (fun a => ¬ (C.less a x ∨ C.mem a ∧ x = x)) = (fun a => ¬ C.mem a) := by
        apply funext
        intro a
        apply propext
        exact ⟨fun h ca => h (Or.inr ⟨ca,rfl⟩),
          fun h t => t.elim (fun ax => h (C.ends ax).1) (fun m => h m.1)⟩
      rw [e]
      exact p

-- @2644 在排中律下，若 γ 为每一非空类选出唯一的类内成员，每一项都出现在某个依 γ 形成的序中。|若漏掉任何项，从并的余部依 γ 只取一次。新序一旦成立，新项便已经在并中。
theorem exhausts (em : EM) (g : Choice γ) (x : A) : Occurs γ x := by
  refine (em _).resolve_right ?_
  intro out
  let C := fusion em g
  obtain ⟨z,p⟩ := g.live (fun a => ¬ C.mem a) ⟨x,out⟩
  exact g.inside p ⟨appendOne em g C z p,Or.inr rfl⟩

def Follows (γ : Mark A) (R : A → A → Prop) :=
  WellOrdered R ∧ ∀ x, γ x (fun y => ¬ R y x)

-- @2644 在排中律下，若 γ 为每个非空类恰选定一个成员，则由所有合规 γ 序的先后取并所得的 Earlier γ 本身是良序，并且每项 x 都是 γ 从所有不先于 x 的项中选出的成员。|罗素第 123 页的“直至取完”现在由并与添一项证明。A 可以为空，序的各点也可以有无穷多前项。
theorem wellOrder (em : EM) (g : Choice γ) : Follows γ (Earlier γ) := by
  let C := fusion em g
  have all : ∀ x, C.mem x := exhausts em g
  refine ⟨⟨⟨C.irr,C.trans,fun x y => C.cmp (all x) (all y)⟩,?_⟩,fun x => C.picks x (all x)⟩
  rintro P ⟨x,px⟩
  obtain ⟨a,_,pa,h⟩ := C.first P ⟨x,all x,px⟩
  exact ⟨a,pa,h⟩

def completeChain {R : A → A → Prop} (w : Follows γ R) : Chain γ where
  mem _ := True
  less := R
  ends _ := ⟨trivial,trivial⟩
  irr := w.1.1.diverse
  trans := w.1.1.trans
  cmp := fun _ _ => w.1.1.connected _ _
  first := by
    rintro P ⟨a,_,pa⟩
    obtain ⟨x,px,m⟩ := w.1.2 P ⟨a,pa⟩
    exact ⟨x,trivial,px,m⟩
  picks x _ := w.2 x

-- @2644 假定排中律，且 γ 为每个非空类恰选定一个成员。原域上每个依 γ 逐项取出的良序 R 都等于所有合规 γ 序先后关系的并 Earlier γ。|第 516 页。良序只询问各初段的补，γ 还要在其余非空子类上有值。
theorem determined (em : EM) (g : Choice γ) {R : A → A → Prop}
    (w : Follows γ R) : R = Earlier γ :=
  funext fun y => funext fun x => propext
    (agrees em g (completeChain w) (x:=x) trivial y)

def minimum (R : A → A → Prop) : Mark A := fun x P => P x ∧ ∀ y, P y → ¬ R y x

-- @2644 假定排中律。给定良序 R，取各非空子类的首项可得一个选择关系，且 R 确实依此关系逐项取出。|首项的存在来自良序，唯一来自可比性。第 123 页的等价在关系层成立。
theorem fromOrder (em : EM) {R : A → A → Prop} (w : WellOrdered R) :
    Choice (minimum R) ∧ Follows (minimum R) R := by
  refine ⟨⟨w.2,fun h => h.1,?_⟩,w,fun x => ⟨w.1.diverse x,fun _ h => h⟩⟩
  intro x y P p q
  -- 从严格全序的连接性只能直接取得双重否定。
  exact (em _).resolve_right fun ne =>
    (w.1.connected x y ne).elim (q.2 x p.1) (p.2 y q.1)

-- @2644 用显式排中律，非空子类的代表关系存在等价于全域可良序。|第 123 页。没有为代表关系另作函数抽取。
theorem zermelo (em : EM) :
    (∃ γ : Mark A, Choice γ) ↔ ∃ R : A → A → Prop, WellOrdered R := by
  constructor
  · rintro ⟨γ,h⟩
    exact ⟨_,(wellOrder em h).1⟩
  · rintro ⟨R,w⟩
    exact ⟨_,(fromOrder em w).1⟩

/- 第 516 页所保留的例外。三个位置 0 < 1 < 2。第二种选取在 {0,2} 上改取 2。 -/
inductive Place where | a | b | c
open Place
def rank : Place → Nat
  | a => 0
  | b => 1
  | c => 2
abbrev lt (x y : Place) := rank x < rank y

-- @2644 在排中律下，三个位置上的指定关系 lt 是良序。|显式讨论非空部类是否含头两项，不需要给所有部类预设判定函数。
theorem three (em : EM) : WellOrdered lt := by
  constructor
  · exact ⟨fun x => Nat.lt_irrefl _, fun p q => Nat.lt_trans p q, by
      intro x y n
      cases x <;> cases y <;> first | exact False.elim (n rfl) | decide⟩
  rintro P ⟨x,h⟩
  rcases em (P a) with pa|na
  · exact ⟨a,pa,fun y _ p => Nat.not_lt_zero _ p⟩
  rcases em (P b) with pb|nb
  · refine ⟨b,pb,?_⟩
    intro y py
    cases y
    · exact False.elim (na py)
    · decide
    · decide
  have pc : P c := by
    cases x
    · exact False.elim (na h)
    · exact False.elim (nb h)
    · exact h
  refine ⟨c,pc,?_⟩
  intro y py
  cases y
  · exact False.elim (na py)
  · exact False.elim (nb py)
  · decide

def hole (x : Place) := x = a ∨ x = c
def track : Mark Place := fun x P =>
  P = hole ∧ x = c ∨ P ≠ hole ∧ minimum lt x P

-- @2644 假定排中律。在给定三项序中，取首项的关系和 track 都是选择关系，二者不同，但按各自合规的序取得的先后关系都恰是原序 lt。|此处三个余部分别是全域、末两项、末项。原文没有指定这个例子。
theorem sameOrder (em : EM) :
    Choice (minimum lt) ∧ Choice track ∧ minimum lt ≠ track ∧
      Earlier (minimum lt) = lt ∧ Earlier track = lt := by
  obtain ⟨g,w⟩ := fromOrder em (three em)
  have t : Choice track := by
    constructor
    · intro P n
      rcases em (P = hole) with e|e
      · exact ⟨c, Or.inl ⟨e,rfl⟩⟩
      obtain ⟨x,h⟩ := g.live P n
      exact ⟨x, Or.inr ⟨e,h⟩⟩
    · rintro x P (⟨rfl,rfl⟩ | ⟨_,m⟩)
      · exact Or.inr rfl
      · exact m.1
    · rintro x y P (⟨e,h⟩|⟨n,m⟩) (⟨e',h'⟩|⟨n',m'⟩)
      · exact h.trans h'.symm
      · exact False.elim (n' e)
      · exact False.elim (n e')
      · exact g.single m m'
  have u : Follows track lt := by
    refine ⟨three em,fun x => Or.inr ⟨?_,w.2 x⟩⟩
    intro e
    cases x
    · have hb : hole b := Eq.mp (congrFun e b) (by decide : ¬ lt b a)
      rcases hb with q|q <;> cases q
    · exact Eq.mpr (congrFun e a) (Or.inl rfl : hole a) (by decide : lt a b)
    · exact Eq.mpr (congrFun e a) (Or.inl rfl : hole a) (by decide : lt a c)
  refine ⟨g,t,?_,(determined em g w).symm,(determined em t u).symm⟩
  intro e
  have h : minimum lt c hole := e.symm ▸ (Or.inl ⟨rfl,rfl⟩ : track c hole)
  exact h.2 a (Or.inl rfl) (by decide : lt a c)

-- @2642 假定排中律。按任意指标集 I 给同一域 A 的各份副本加标记，能同时从每份取出一员，当且仅当对于每个指标 A 都非空。|第 121 页。若有指标，只用一个元素。空指标时函数由空消去给出，底域也可以空。
theorem power (em : EM) (I : Type v) (A : Type u) :
    ProductNonzero (tagged (fun _ : I => fun _ : A => True)) ↔ (I → Nonempty A) := by
  constructor
  · rintro ⟨s,_⟩ i
    exact ⟨(s i).1⟩
  intro h
  rcases em (Nonempty I) with n|e
  · obtain ⟨i⟩ := n
    obtain ⟨a⟩ := h i
    exact ⟨fun j => (a,j),fun _ => ⟨rfl,trivial⟩⟩
  exact ⟨fun i => (e ⟨i⟩).elim,fun i => (e ⟨i⟩).elim⟩

-- @2642 空底域哪怕贴上不同指标，每个带标的类仍等于空类。|“复制品两两没有共同项”不蕴含它们作为类互异，非空才排除此情形。
theorem emptyCopies (i j : I) :
    tagged (fun _ : I => fun _ : Empty => True) i =
      tagged (fun _ : I => fun _ : Empty => True) j :=
  funext fun p => Empty.elim p.1

universe w
variable {D : I → Type u} {E : I → Type w}
abbrev BijAt (D : I → Type u) (E : I → Type w) (i : I) :=
  { f : D i → E i // Inj f ∧ Onto f }

-- @2645 只给定每对类之间各有双射，用以所有带标双射为候选的乘法公理，可统一选好逐项双射。|第 124 页手稿所说的选取。双方的类已经先按指标配好对，尚未要求有整体的双射。
theorem choosePairs (m : Multiplicative I (Sigma (BijAt D E)))
    (p : ∀ i, Same (D i) (E i)) : ∃ f : ∀ i, D i → E i, ∀ i, Inj (f i) ∧ Onto (f i) := by
  have ne : ∀ i, ∃ z : Sigma (BijAt D E), z.1 = i := by
    intro i
    obtain ⟨f,h⟩ := p i
    exact ⟨⟨i,⟨f,h⟩⟩,rfl⟩
  obtain ⟨s,pick⟩ := m (fun i z => z.1 = i) ne
  let b : ∀ i, BijAt D E i := fun i => (pick i : (s i).1 = i) ▸ (s i).2
  exact ⟨fun i => (b i).1,fun i => (b i).2⟩

-- @2645 以各对域之间的双射加上指标所得的总集为域。若其中任意一个按 I 索引、逐项非空的类族都能同时选取，且每个指标处的两域间都有双射，则两边带指标的总和之间也有双射。|第 124–125 页。选取完成后用原有的 assemble 逐项粘合。只给这条充分路线。
theorem together (m : Multiplicative I (Sigma (BijAt D E)))
    (p : ∀ i, Same (D i) (E i)) : Same (Sigma D) (Sigma E) := by
  obtain ⟨f,h⟩ := choosePairs m p
  exact assemble f (fun i => (h i).1) (fun i => (h i).2)

-- @2645 有限多对类各能配尽，带标总和可以配尽。|第 124 页。把指标取作 Fin n，原有的有限乘法引理足够。
theorem finiteSum {n : Nat} {B : Fin n → Type u} {C : Fin n → Type w}
    (p : ∀ i, Same (B i) (C i)) : Same (Sigma B) (Sigma C) :=
  together (finiteFactors n _) p

/- 《导论》第 122 页第一式仅规定交的大小，允许再有无关的成员。
   成员域、指标域同处第 u 层，带标复制后的积域仍在这一层。 -/
def OneInEach (F : I → A → Prop) (D : A → Prop) :=
  ∀ i, ∃ a, D a ∧ F i a ∧ ∀ b, D b → F i b → b = a

-- @2639 一个类同每区恰交于一员，截到全体选区之并，就只含这些代表。|第 122 页乘法公理的存在句没有必要另禁外人。对这个类本身是否等于代表全体，两种说法仍有别。
theorem removeOutsiders {F : I → A → Prop} {D : A → Prop} (h : OneInEach F D) :
    Seats F (fun a => D a ∧ ∃ i, F i a) := by
  refine ⟨fun _ t => t.2,?_⟩
  intro i
  obtain ⟨a,p,q,r⟩ := h i
  exact ⟨a,⟨p,i,q⟩,q,fun b m => r b m.1⟩

-- @2641 对任意族，存在代表关系等价于存在一个类，同每个带标的分支都恰有一个共同项。|《数学原理》卷一第 558–559 页及《导论》第 122 页。只问存在，没有先选代表函数。
theorem disjointize (F : I → A → Prop) :
    (∃ R, Represents F R) ↔ ∃ D, OneInEach (tagged F) D := by
  constructor
  · rintro ⟨R,total,inside,one⟩
    refine ⟨fun p => R p.1 p.2,?_⟩
    intro i
    obtain ⟨a,m⟩ := total i
    refine ⟨(a,i),m,⟨rfl,inside a i m⟩,?_⟩
    rintro ⟨b,j⟩ r h
    have eq : j = i := h.1
    subst j
    exact Prod.ext (one b a i r m) rfl
  rintro ⟨D,d⟩
  refine ⟨fun a i => D (a,i) ∧ F i a,?_,fun _ _ t => t.2,?_⟩
  · intro i
    obtain ⟨⟨a,j⟩,p,q,_⟩ := d i
    have eq : j = i := q.1
    subst j
    exact ⟨a,p,q.2⟩
  · intro a b i p q
    obtain ⟨_,_,_,only⟩ := d i
    exact congrArg Prod.fst ((only (a,i) p.1 ⟨rfl,p.2⟩).trans
      (only (b,i) q.1 ⟨rfl,q.2⟩).symm)

/- 量化层级 u 即定义所在的层级参数。 -/
def Exclusive : Prop :=
  ∀ (I A : Type u) (F : I → A → Prop), Apart F → (∀ i, ∃ a, F i a) → ∃ D, OneInEach F D

def Restricted : Prop :=
  ∀ (I A : Type u) (R : A → I → Prop) (K : I → Prop),
    (∀ i, K i → ∃ a, R a i) → ∃ S : A → I → Prop,
      (∀ a i, S a i → R a i) ∧ (∀ i, K i ↔ ∃ a, S a i) ∧
      ∀ a b i, S a i → S b i → a = b

-- @2644 每一互斥非空族有横截类，等价于每个域的非空子类有代表关系。|《数学原理》卷一第 564–565 页。逆推需要把成员域换成带指标的积域，故外面全称量化到域。
theorem exclusiveForm : Exclusive.{u} ↔ ∀ A : Type u, ∃ γ : Mark A, Choice γ := by
  constructor
  · intro m A
    apply everyFamily.mpr
    intro I F n
    apply (disjointize F).mpr
    apply m I (A × I) (tagged F) (markIndex F).1
    intro i
    obtain ⟨a,p⟩ := n i
    exact ⟨(a,i),rfl,p⟩
  intro h I A F apart n
  obtain ⟨R,total,inside,one⟩ := everyFamily.mp (h A) I F n
  refine ⟨fun a => ∃ i, R a i,?_⟩
  intro i
  obtain ⟨a,m⟩ := total i
  refine ⟨a,⟨i,m⟩,inside a i m,?_⟩
  rintro b ⟨j,t⟩ p
  exact one b a i (apart j i b (inside b j t) p ▸ t) m

-- @2644 每个关系都能在任意指定的右域子类上截出恰有一个左项的子关系，等价于每一域都能给出非空子类的代表。|第 122 页。右域只能是原右域的子类。保留右域相等，排除额外的配对。
theorem subrelation : Restricted.{u} ↔ ∀ A : Type u, ∃ γ : Mark A, Choice γ := by
  constructor
  · intro h A
    apply everyFamily.mpr
    intro I F p
    obtain ⟨S,r,k,o⟩ := h I A (fun a i => F i a) (fun _ => True) (fun i _ => p i)
    exact ⟨S,fun i => (k i).mp trivial,r,o⟩
  intro h I A R K p
  obtain ⟨γ,g⟩ := h A
  refine ⟨fun a i => K i ∧ γ a (fun x => R x i),fun _ _ t => g.inside t.2,?_,
    fun _ _ _ s t => g.single s.2 t.2⟩
  intro i
  refine ⟨?_,fun ⟨_,q,_⟩ => q⟩
  intro q
  obtain ⟨a,t⟩ := g.live (fun x => R x i) (p i q)
  exact ⟨a,q,t⟩

-- @2644 假定排中律。每个成员类都非空的两两互斥族都可取一个在各类中恰含一项的横截类，当且仅当每个域上都存在良序。|加上显式排中律。此处不预设任何已经良序的全集。
theorem allOrders (em : EM) : Exclusive.{u} ↔ ∀ A : Type u, ∃ R : A → A → Prop, WellOrdered R :=
  exclusiveForm.trans ⟨fun h A => (zermelo em).mp (h A),fun h A => (zermelo em).mpr (h A)⟩

/- 卷二第 69–70 页。选取项本身就是逐对的对应关系。 -/
variable {B : Type u} {J : Type u}

structure Pairs (P : A → Prop) (Q : B → Prop) (R : A → B → Prop) : Prop where
  within : ∀ {a b}, R a b → P a ∧ Q b
  left : ∀ a, P a → ∃ b, R a b
  right : ∀ b, Q b → ∃ a, R a b
  single : ∀ {a b c}, R a b → R a c → b = c
  inject : ∀ {a b c}, R b a → R c a → b = c

def members (F : J → A → Prop) (x : A) := ∃ i, F i x
def bundle (T : (A → B → Prop) → J → Prop) (a : A) (b : B) :=
  ∃ i R, T R i ∧ R a b

-- @2645 每边的类各自两两不交，若已有一个同时选定逐对双射关系的关系，所有入选的二元关系之并配尽两边的并。|卷二第 70 页的 ω 和关系之和。互斥性分别保证正向和反向唯一。
theorem glue {F : J → A → Prop} {G : J → B → Prop} (f : Apart F) (g : Apart G)
    {T : (A → B → Prop) → J → Prop} (h : Represents (fun i => Pairs (F i) (G i)) T) :
    Pairs (members F) (members G) (bundle T) := by
  obtain ⟨total,inside,one⟩ := h
  constructor
  · rintro a b ⟨i,R,t,r⟩
    have m := (inside R i t).within r
    exact ⟨⟨i,m.1⟩,i,m.2⟩
  · rintro a ⟨i,p⟩
    obtain ⟨R,t⟩ := total i
    obtain ⟨b,l⟩ := (inside R i t).left a p
    exact ⟨b,i,R,t,l⟩
  · rintro b ⟨i,p⟩
    obtain ⟨R,t⟩ := total i
    obtain ⟨a,l⟩ := (inside R i t).right b p
    exact ⟨a,i,R,t,l⟩
  · rintro a b c ⟨i,R,t,r⟩ ⟨j,S,u,s⟩
    have ij := f i j a ((inside R i t).within r).1 ((inside S j u).within s).1
    subst j
    have rs := one R S i t u
    subst S
    exact (inside R i t).single r s
  · rintro b a c ⟨i,R,t,r⟩ ⟨j,S,u,s⟩
    have ij := g i j b ((inside R i t).within r).2 ((inside S j u).within s).2
    subst j
    have rs := one R S i t u
    subst S
    exact (inside R i t).inject r s

-- @2645 互斥族已按指标配好，各对都有双射关系。给定互斥族的乘法公理，两并之间有双射关系。|第 124 页。两组的成员可以处在不同类型。此处直接处理裸的并，不把标签留给成员。
theorem logicalSum (m : Exclusive.{u}) {F : J → A → Prop} {G : J → B → Prop}
    (f : Apart F) (g : Apart G) (p : ∀ i, ∃ R, Pairs (F i) (G i) R) :
    ∃ S, Pairs (members F) (members G) S := by
  obtain ⟨T,h⟩ := everyFamily.mp (exclusiveForm.mp m (A → B → Prop))
    J (fun i => Pairs (F i) (G i)) p
  exact ⟨bundle T,glue f g h⟩

def SameList (s t : I → A) := ∀ a, (∃ i, s i = a) ↔ (∃ i, t i = a)

-- @2640 在排中律下，恰有两个选区时，两套不同的逐区人选能给出同一名单，当且仅当至少有两名相异的选民同时属于两个选区。|第 120 页。每区必选且只选一人。若一个位置变了，原来那人只能在另一位置重现。
theorem twoDistricts (em : EM) (F : Bool → A → Prop) :
    (∃ s t, Selector F s ∧ Selector F t ∧ s ≠ t ∧ SameList s t) ↔
    ∃ a b, a ≠ b ∧ (∀ i, F i a) ∧ ∀ i, F i b := by
  constructor
  · rintro ⟨s,t,f,g,ne,l⟩
    have atOne : ∃ i, s i ≠ t i := (em _).resolve_right fun n =>
      ne (funext fun i => (em _).resolve_right fun z => n ⟨i,z⟩)
    obtain ⟨i,d⟩ := atOne
    obtain ⟨j,a⟩ := (l (s i)).mp ⟨i,rfl⟩
    obtain ⟨k,b⟩ := (l (t i)).mpr ⟨i,rfl⟩
    have ji : j ≠ i := fun e => d ((congrArg t e).symm.trans a).symm
    have ki : k ≠ i := fun e => d ((congrArg s e).symm.trans b)
    have alt (v w : Bool) (n : w ≠ i) : v = i ∨ v = w := by
      cases i <;> cases v <;> cases w <;> first | exact Or.inl rfl | exact Or.inr rfl | exact False.elim (n rfl)
    refine ⟨s i,t i,d,?_,?_⟩
    · intro v
      rcases alt v j ji with rfl|rfl
      · exact f _
      · exact a ▸ g _
    · intro v
      rcases alt v k ki with rfl|rfl
      · exact g _
      · exact b ▸ f _
  rintro ⟨a,b,d,m,n⟩
  let s := fun i : Bool => if i then a else b
  refine ⟨s,fun i => s (!i),?_,?_,fun e => d (congrFun e true),?_⟩
  · intro i
    cases i
    · exact n _
    · exact m _
  · intro i
    cases i
    · exact m _
    · exact n _
  · intro x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨!i,by cases i <;> rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨!i,rfl⟩

def turn : Place → Place
  | a => b
  | b => c
  | c => a

-- @2640 有三个选区时，即便任意两区至多共有一员，逐区人选仍可能变化而总名单不变。|各区候选为本位与下一位，改选下一位后总名单仍为三人。这是对上一定理指标范围的检验。
theorem circuit :
    ∃ (F : Place → Place → Prop) (s t : Place → Place),
      (∀ i j x y, i ≠ j → F i x → F j x → F i y → F j y → x = y) ∧
      Selector F s ∧ Selector F t ∧ s ≠ t ∧ SameList s t := by
  let F := fun i x => x = i ∨ x = turn i
  refine ⟨F,id,turn,?_,fun _ => Or.inl rfl,fun _ => Or.inr rfl,?_,?_⟩
  · rintro i j x y n (u|u) h (v|v) k <;> subst x <;> subst y
    · rfl
    · rcases h with e|e <;> rcases k with f|f <;> cases i <;> cases j <;>
        first | exact False.elim (n rfl) | cases e <;> cases f
    · rcases h with e|e <;> rcases k with f|f <;> cases i <;> cases j <;>
        first | exact False.elim (n rfl) | cases e <;> cases f
    · rfl
  · intro e
    have t : a = b := congrFun e a
    cases t
  · intro x
    exact ⟨fun _ => ⟨turn (turn x),by cases x <;> rfl⟩,fun _ => ⟨x,rfl⟩⟩

-- @2655 假定排中律。指标域 I 与个体域 A 的乘法公理成立，当且仅当对 A 上每个以 I 为指标的类族都成立如下等价式，乘积为空当且仅当至少一个因子为空。|第 122 页的函数写法。另列排中律，检验没有用内置的选择来证明等价。
theorem empty (em : EM) :
    Multiplicative I A ↔ ∀ F : I → A → Prop, ¬ ProductNonzero F ↔ ∃ i, ∀ a, ¬ F i a := by
  constructor
  · intro h F
    constructor
    · intro p
      refine (em _).resolve_right fun n => p (h F ?_)
      exact fun i => (em _).resolve_right fun e => n ⟨i,fun a m => e ⟨a,m⟩⟩
    · rintro ⟨i,n⟩ ⟨s,g⟩
      exact n _ (g i)
  intro h F f
  refine (em _).resolve_right ?_
  intro n
  obtain ⟨i,e⟩ := (h F).mp n
  obtain ⟨x,p⟩ := f i
  exact e x p

end Recheck.Zermelo
