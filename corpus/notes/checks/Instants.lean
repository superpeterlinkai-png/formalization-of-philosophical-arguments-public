import PhilosophyLean.FregeRussellBooks

/- 《我们关于外间世界的知识》第四讲，1914 年维纳论文和
   罗素《论时间的经验》第 232–233 页。以事件为论域，逐条检验。
   P 表示 wholly precedes。O 为 simultaneous。这里不预设数轴、时间点、区间。-/
namespace Recheck.Instants
open PhilosophyLean.Russell.Book

universe u
variable {A : Type u} {P : A → A → Prop} {x y z w d : A}
def O (P : A → A → Prop) (x y : A) := ¬P x y ∧ ¬P y x

structure OrderFacts (P : A → A → Prop) : Prop where
  irr : ∀ x, ¬P x x
  tr : ∀ {x y z}, P x y → P y z → P x z

-- @2595 若重叠对称，完全在先排除重叠，不重叠的两项必有一个完全在先，重叠恰好等于两边均无箭头。|第四讲注 17 第一组条件加正文中的对称性。这里只消去重叠这个原语。
theorem eliminate (U : A → A → Prop) (s : ∀ x y, U x y → U y x)
    (n : ∀ x y, P x y → ¬U x y) (t : ∀ x y, ¬U x y → P x y ∨ P y x) :
    U x y ↔ O P x y :=
  ⟨fun h => ⟨fun p => n x y p h,fun p => n y x p (s x y h)⟩,
   fun h => Classical.byContradiction fun a => (t x y a).elim h.1 h.2⟩

def W (P : A → A → Prop) : Prop := ∀ {x y z w}, P x y → O P y z → P z w → P x w

-- @2595 在无自环、传递的条件下，维纳式传递等价于任两条箭头中至少有一条交叉箭头。|有向线段的终点与另一段起点若可比，用普通传递性或直接取已有箭头。此处允许全部事件进入论域。
theorem crossing (o : OrderFacts P) :
    W P ↔ ∀ a b c d, P a b → P c d → P a d ∨ P c b := by
  constructor
  · intro h a b c d ab cd
    by_cases cb : P c b
    · exact .inr cb
    by_cases bc : P b c
    · exact .inl (o.tr ab (o.tr bc cd))
    exact .inl (h ab ⟨bc,cb⟩ cd)
  · intro h a b c d ab q cd
    exact (h a b c d ab cd).resolve_right q.2

def Fixed (P : A → A → Prop) (I : A → Prop) :=
  ∀ x, I x ↔ ∀ y, I y → O P x y
abbrev Instant (P : A → A → Prop) := {I // Fixed P I}
def Before (I J : Instant P) := ∃ x y, I.val x ∧ J.val y ∧ P x y
variable {I J K : Instant P}

-- @2595 事件域有项时，满足罗素等式的类至少有一项。|空事件域单独会产生空的不动类。本节所有有限反例都有事件。
theorem inhabitedClass (I : Instant P) (x : A) : ∃ y, I.val y := by
  apply Classical.byContradiction
  intro h
  exact h ⟨x,(I.property x).mpr fun y t => False.elim (h ⟨y,t⟩)⟩

-- @2595 一个瞬间的任意两个成员都重叠。|同属一个固定瞬间与同属某瞬间有不同的量词位置。
theorem pair (a : I.val x) (b : I.val y) : O P x y :=
  (I.property x).mp a y b

-- @2595 一个瞬间不先于自身。|只需同一类中的事件两两重叠。
theorem noSelf (I : Instant P) : ¬Before I I := by
  rintro ⟨x,y,a,b,h⟩
  exact (pair (I:=I) a b).1 h

-- @2595 两瞬间互不在先时，前一个的成员全在后一个中。|用后者的极大性。两个方向的箭头都要排除。
theorem includeWhen (n : ¬Before I J) (m : ¬Before J I) (a : I.val x) : J.val x :=
  (J.property x).mpr fun _ b => ⟨fun t => n ⟨_,_,a,b,t⟩,fun t => m ⟨_,_,b,a,t⟩⟩

-- @2595 不同的瞬间总有一个在另一个之前。|这是含容的“或”，还未排除两个方向同时有箭头。
theorem connects (I J : Instant P) (h : I ≠ J) : Before I J ∨ Before J I := by
  by_cases n : Before I J
  · exact .inl n
  apply Or.inr
  exact Classical.byContradiction fun m => h (Subtype.eq (funext fun _ =>
    propext ⟨includeWhen n m,includeWhen m n⟩))

-- @2595 加入维纳式传递后，瞬间的在先关系是严格全序。|两条比较使用的中间事件可以不同。同处中间瞬间保证它们重叠，恰好够用。
theorem series (g : W P) : Serial (@Before A P) := by
  refine ⟨noSelf,?_,connects⟩
  rintro I J K ⟨x,y,a,b,p⟩ ⟨z,w,c,d,q⟩
  exact ⟨_,_,a,d,g p (pair (I:=J) b c) q⟩

def Covered (P : A → A → Prop) : Prop :=
  ∀ {x y}, O P x y → ∃ I : Instant P, I.val x ∧ I.val y

-- @2595 设事件的先后关系传递且无自环，每对重叠事件同处某个瞬间。若瞬间的先后构成严格全序，则事件的先后关系须满足维纳式传递。|两条交叉箭头都缺失时，两对交叉端点各能放进一个瞬间。两瞬间会互相在先。
theorem necessary (o : OrderFacts P) (c : Covered P) (s : Serial (@Before A P)) : W P := by
  apply (crossing o).mpr
  intro a b x y ab xy
  by_cases h : P a y
  · exact .inl h
  apply Or.inr
  apply Classical.byContradiction
  intro k
  obtain ⟨I,i,j⟩ := c (x:=a) (y:=y) ⟨h,fun ya => k (o.tr xy (o.tr ya ab))⟩
  obtain ⟨J,u,v⟩ := c (x:=x) (y:=b) ⟨k,fun bx => h (o.tr ab (o.tr bx xy))⟩
  exact s.asymmetric I J ⟨_,_,i,v,ab⟩ ⟨_,_,u,j,xy⟩

/- 《外间世界》第四讲的 initial contemporaries。 -/
def Initial (P : A → A → Prop) (d x : A) :=
  O P x d ∧ ∀ z, O P z d → ¬P z x
def L (P : A → A → Prop) :=
  ∀ {x d y}, O P x d → P x y → ∃ u, Initial P d u ∧ P u y

-- @2595 若没有事件先于自身，每件事都算它自己的一个最初同时者。|“最初”相对于与它重叠的事件来取。它不必是全域的极小元。
theorem itself (i : ∀ x, ¬P x x) (d : A) : Initial P d d :=
  ⟨⟨i d,i d⟩,fun _ h => h.1⟩

-- @2595 无自环并满足第四讲的条件 e 时，一个事件的最初同时者恰好构成一个瞬间。|不要求传递性。维纳第 448 页也把这一点从整组假设中分了出来。
theorem fixed (i : ∀ x, ¬P x x) (l : L P) (d : A) : Fixed P (Initial P d) := by
  intro x
  constructor
  · intro a y b
    exact ⟨b.2 x a.1,a.2 y b.1⟩
  · intro q
    refine ⟨q d (itself i d),?_⟩
    intro z zd zx
    obtain ⟨u,a,t⟩ := l zd zx
    exact (q u a).2 t

def start (i : ∀ x, ¬P x x) (l : L P) (d : A) : Instant P :=
  ⟨Initial P d,fixed i l d⟩

-- @2595 设先后关系无自环且满足条件 L。若瞬间 I 含 d，I 就不先于由 d 的最初同时者组成的瞬间。|若另有成列定理，这就给出了含 d 的首个瞬间。只看“不在它之前”仍然容许其他位置上的环路。
theorem first (i : ∀ x, ¬P x x) (l : L P) (t : I.val d) : ¬ Before I (start i l d) := by
  rintro ⟨x,y,a,b,p⟩
  exact b.2 x (pair (I:=I) a t) p

-- @2595 维纳式传递保证两件重叠的事件中，至少有一个是另一个的最初同时者。|若两边都失败，将有两项分别先于它们又与对方重叠，违反交叉性质。
theorem oneInitial (g : W P) (h : O P x y) : Initial P x y ∨ Initial P y x := by
  by_cases q : ∀ z, O P z y → ¬P z x
  · exact .inr ⟨h,q⟩
  apply Or.inl
  refine ⟨⟨h.2,h.1⟩,?_⟩
  intro a ax ay
  exact q (fun b by' bx => ax.1 (g ay ⟨by'.2,by'.1⟩ bx))

-- @2595 设无事件先于自身，且满足维纳式传递。再设 x 与 d 重叠且 x 先于 y 时，总有 d 的一个最初同时者先于 y。则每对重叠事件都同处某个瞬间。|可以直接取其中之一的开始，无需在任意相容族上选择极大扩张。
theorem covers (i : ∀ x, ¬P x x) (g : W P) (l : L P) : Covered P := by
  intro x y h
  rcases oneInitial g h with q|q
  · exact ⟨start i l x,itself i x,q⟩
  · exact ⟨start i l y,q,itself i y⟩

-- @2595 在上述条件下，事件完全在先恰好意味着第一个的每个瞬间都在第二个的每个瞬间之前。|反向分重叠和逆序两种可能。前者给同一瞬间，后者产生来回两条箭头。
theorem recovers (i : ∀ x, ¬P x x) (g : W P) (l : L P) :
    P x y ↔ ∀ I J : Instant P, I.val x → J.val y → Before I J := by
  refine ⟨fun t _ _ a b => ⟨_,_,a,b,t⟩,?_⟩
  intro h
  apply Classical.byContradiction
  intro n
  have k : ¬P y x := fun p => (series g).asymmetric _ _
    (h (start i l x) (start i l y) (itself i x) (itself i y)) ⟨y,x,itself i y,itself i x,p⟩
  obtain ⟨I,u,v⟩ := covers i g l ⟨n,k⟩
  exact noSelf I (h I I u v)

-- @2595 同一事件占据的瞬间在列中没有断口。|若中间瞬间有成员与该事件分离，一条反向箭头就会破坏成列性。这里直接从瞬间的严格全序出发。
theorem interval (s : Serial (@Before A P)) (a : I.val x) (b : K.val x)
    (p : Before I J) (q : Before J K) : J.val x :=
  (J.property x).mpr fun z t =>
    ⟨fun h => s.asymmetric J K q ⟨x,z,b,t,h⟩,fun h => s.asymmetric I J p ⟨z,x,t,a,h⟩⟩

def Filling (P : A → A → Prop) :=
  ∀ {x y}, P x y → ∃ u v, P x u ∧ O P u v ∧ P v y

-- @2595 设无事件先于自身。若 x 与 d 重叠且 x 先于 y，总有 d 的一个最初同时者先于 y。又设每当 x 先于 y，便有相互重叠的 u、v 使 x 先于 u 且 v 先于 y。在这些条件下，前后两瞬间之间总还有一个瞬间。|用 e 把第二件过渡事件换成第一件的最初同时者。这个存在式不单独保证成列，成列要另证。
theorem fills (i : ∀ x, ¬P x x) (l : L P) (f : Filling P) (p : Before I J) :
    ∃ K, Before I K ∧ Before K J := by
  obtain ⟨x,y,a,b,t⟩ := p
  obtain ⟨u,v,xu,h,vy⟩ := f t
  obtain ⟨w,c,wy⟩ := l (d:=u) ⟨h.2,h.1⟩ vy
  exact ⟨start i l u,⟨_,_,a,itself i u,xu⟩,_,_,c,b,wy⟩

/- 《论时间的经验》末两页所给另一组条件。Early 的两个分句要一起读。 -/
def Early (P : A → A → Prop) (u d : A) :=
  (∀ z, O P z u → O P z d) ∧ (∀ z, P z u → ¬O P z d)
def Beginning (P : A → A → Prop) (d x : A) := ∀ u, Early P u d → O P x u
def M (P : A → A → Prop) :=
  ∀ {x d y}, O P x d → P x y → ∃ u, Early P u d ∧ P u y

-- @2595 若无事件先于自身，且 x 是 d 的早期部分，则 x 是 d 的一个最初同时者。|“一切与它重叠的也和原事件重叠”作用在它自己上。第二分句给出极小性。
theorem earlyInitial (i : ∀ x, ¬P x x) (e : Early P x d) : Initial P d x :=
  ⟨e.1 x ⟨i x,i x⟩,fun z t p => e.2 z p t⟩

-- @2595 若事件的先后关系传递且无自环，且 x 是 d 的早期部分，则任一事件 z 先于 d 当且仅当 z 先于 x。|还使用完全在先的传递性。由此看到“早期”限制了哪一个端点。
theorem precursors (o : OrderFacts P) (e : Early P x d) : P z d ↔ P z x := by
  have a := (earlyInitial o.irr e).1
  constructor
  · intro p
    exact Classical.byContradiction fun n => (e.1 z ⟨n,fun q => a.1 (o.tr q p)⟩).1 p
  · intro p
    exact Classical.byContradiction fun n => e.2 z p ⟨n,fun q => a.2 (o.tr q p)⟩

-- @2595 设无事件先于自身。若每当 x 与 d 重叠而 x 先于 y 时，都有 d 的一个早期部分先于 y，那么在同样条件下也总有 d 的一个最初同时者先于 y。|同一见证够用。从最初同时者回推早期部分另有障碍。
theorem impliesL (i : ∀ x, ¬P x x) (m : M P) : L P := by
  intro x d y h p
  obtain ⟨u,e,t⟩ := m h p
  exact ⟨u,earlyInitial i e,t⟩

-- @2595 在无自环、传递和早期部分假定下，维纳式传递也成立。|若头尾相交，取尾项的早期部分先于第二项。它继承尾项的前件，迫使第三项先于第二项。用到了罗素在声称成列之后才加的条件。
theorem impliesW (o : OrderFacts P) (m : M P) : W P := by
  intro x y z w xy h zw
  apply Classical.byContradiction
  intro n
  have xw : O P x w := ⟨n,fun wx => h.2 (o.tr zw (o.tr wx xy))⟩
  obtain ⟨u,e,uy⟩ := m xw xy
  exact h.2 (o.tr ((precursors o e).mp zw) uy)

-- @2595 若无事件先于自身，且每当 x 与 d 重叠而 x 先于 y 时都有 d 的某个早期部分先于 y，则每个事件的开始恰是它的最初同时者全体。|定义“开始”量化到一切早期部分。原事件本身也算自己的早期部分。
theorem coincidences (i : ∀ x, ¬P x x) (m : M P) :
    Beginning P d = Initial P d := by
  funext x
  apply propext
  constructor
  · intro t
    refine ⟨t d ⟨fun _ h => h,fun _ p k => k.1 p⟩,?_⟩
    intro z zd zx
    obtain ⟨u,e,ux⟩ := m zd zx
    exact (t u e).2 ux
  · intro t u e
    exact ⟨fun p => e.2 x p t.1,t.2 u (earlyInitial i e).1⟩

-- @2595 设事件的先后关系传递且无自环，又若 x 与 d 重叠且 x 先于 y，就有 d 的早期部分先于 y。则瞬间构成严格全序，每对重叠事件同处某一瞬间，每个事件的开始都是瞬间且包含该事件。|最后的经验判断、记忆和“现在”的界限仍依原文处理。这个合取没有宣称瞬间稠密。
theorem result (o : OrderFacts P) (m : M P) :
    Serial (@Before A P) ∧ Covered P ∧ ∀ d, Fixed P (Beginning P d) ∧ Beginning P d d := by
  have g : W P := impliesW o m
  have l : L P := impliesL o.irr m
  refine ⟨series g,covers o.irr g l,?_⟩
  intro d
  rw [coincidences o.irr m]
  exact ⟨fixed o.irr l d,itself o.irr d⟩

/- 反例可取两条二元链。即使把两条链都加密，问题依旧。 -/
def Copies (P : A → A → Prop) (x y : Bool × A) :=
  x.1 = y.1 ∧ P x.2 y.2

-- @2595 将同一个严格全序复制两份，列内沿用原序，列间一概重叠，则合起来的先后关系仍传递且无自环。|以第一个坐标标明属于哪一列。在此关系中，重叠自动对称，每个事件与自己重叠。
theorem basic (o : Serial P) : OrderFacts (Copies P) :=
  ⟨fun _ t => o.diverse _ t.2,fun t h => ⟨t.1.trans h.1,o.trans t.2 h.2⟩⟩

def Across (a : Bool → A) (x : Bool × A) := x.2 = a x.1

-- @2595 把同一严格全序复制两份，列间一概重叠。从两列各任选一项，所得的事件组就构成一个瞬间。|若添加别的事件，必和自己同列的已选项分离。证明固定点等式的两个方向。
theorem transversal (o : Serial P) (a : Bool → A) : Fixed (Copies P) (Across a) := by
  intro x
  constructor
  · intro h y k
    change x.2 = a x.1 at h
    change y.2 = a y.1 at k
    have e : x.1 = y.1 → x.2 = y.2 := fun p => h.trans ((congrArg a p).trans k.symm)
    exact ⟨fun t => o.diverse y.2 (e t.1 ▸ t.2 : P y.2 y.2),
           fun t => o.diverse x.2 ((e t.1.symm).symm ▸ t.2 : P x.2 x.2)⟩
  · intro h
    have t := h (x.1,a x.1) rfl
    exact Classical.byContradiction fun ne => (o.connected x.2 (a x.1) ne).elim
      (fun p => t.1 ⟨rfl,p⟩) (fun p => t.2 ⟨rfl,p⟩)

-- @2595 把同一严格全序复制成两列，只保留各列内部的先后关系。如此得到的事件中，任一对重叠者都能同处某一瞬间。|同列时这两个事件相等。异列时各取给定的一个。
theorem both (o : Serial P) : Covered (Copies P) := by
  intro x y h
  let a := fun b => if b = x.1 then x.2 else y.2
  refine ⟨⟨Across a,transversal o a⟩,by simp [Across,a],?_⟩
  change y.2 = a y.1
  by_cases e : y.1 = x.1
  · simp only [a,if_pos e]
    exact Classical.byContradiction fun n => (o.connected _ _ n).elim
      (fun p => h.2 ⟨e,p⟩) (fun p => h.1 ⟨e.symm,p⟩)
  · simp [a,e]

-- @2595 把有首项 d 的同一严格全序复制两份，列间一概重叠。则每当 x 与某事件 e 重叠且 x 先于 y，就有 e 的一个最初同时者先于 y。|同列且重叠时取给定事件自己，异列时取较早事件所在列的首项。
theorem starts (o : Serial P) (f : ∀ z, ¬P z d) : L (Copies P) := by
  intro x t y h p
  by_cases e : x.1 = t.1
  · have a : x.2 = t.2 := Classical.byContradiction fun n => (o.connected _ _ n).elim
      (fun q => h.1 ⟨e,q⟩) (fun q => h.2 ⟨e.symm,q⟩)
    exact ⟨t,itself (basic o).irr t,⟨e.symm.trans p.1,a ▸ p.2⟩⟩
  · have b : P d y.2 := by
      by_cases a : d=x.2
      · exact a.symm ▸ p.2
      exact o.trans ((o.connected _ _ a).resolve_right (f _)) p.2
    exact ⟨(x.1,d),⟨⟨fun q => e q.1,fun q => e q.1.symm⟩,fun _ _ q => f _ q.2⟩,p.1,b⟩

-- @2595 只要原列有一对先后项，两份副本就有两个瞬间互相在先。|第一个瞬间选第一列早项及第二列晚项，第二个把早晚交换。两箭头分别来自各自的列。
theorem cycle (o : Serial P) (p : P x y) :
    ∃ I J : Instant (Copies P), Before I J ∧ Before J I := by
  let a := fun b : Bool => if b then y else x
  let b := fun b : Bool => if b then x else y
  exact ⟨⟨_,transversal o a⟩,⟨_,transversal o b⟩,
    ⟨(false,x),(false,y),rfl,rfl,rfl,p⟩,⟨(true,x),(true,y),rfl,rfl,rfl,p⟩⟩

-- @2595 复制两份假在前真在后的两项序，列间一概重叠。先后关系传递且无自环，若 x 与 d 重叠而 x 先于 y，总可取 d 的最初同时者先于 y。每对重叠事件共处某个瞬间，瞬间的先后却不构成严格全序。|缺少维纳式传递。这里检验的是原来的公设清单，不假定事件已经是同一根数轴上的区间。
theorem four :
    let P := Copies (fun a b : Bool => a=false ∧ b=true)
    OrderFacts P ∧ L P ∧ Covered P ∧ ¬Serial (@Before _ P) := by
  let R := fun a b : Bool => a=false ∧ b=true
  have o : Serial R :=
    ⟨by decide,by decide,by decide⟩
  obtain ⟨I,J,h,k⟩ := cycle o (x:=false) (y:=true) ⟨rfl,rfl⟩
  exact ⟨basic o,starts o (d:=false) (by decide),both o,fun s => s.asymmetric I J h k⟩

open PhilosophyLean.Russell.Book.Infinite PhilosophyLean.Russell.Book.Expansion

-- @2595 把同一稠密严格全序复制两份，列间一概重叠。在所得关系中，每当 x 先于 y，都有相互重叠的 u、v，使 x 先于 u 且 v 先于 y。|在同一列用一个中项同时担任两个角色，事件与自己重叠。
theorem copiesDense (o : Serial P) (d : Dense P) : Filling (Copies P) := by
  intro x y p
  obtain ⟨z,a,b⟩ := d p.2
  have i := (basic o).irr (x.1,z)
  exact ⟨(x.1,z),(x.1,z),⟨rfl,a⟩,⟨i,i⟩,p.1,b⟩

-- @2595 取两份依 before 排列的序，列间一概重叠。先后关系传递且无自环，若 x 与 d 重叠而 x 先于 y，便有 d 的一个最初同时者先于 y。每当 x 先于 y 都有重叠的 u、v 使 x 先于 u、v 先于 y。每对重叠事件共处某一瞬间，瞬间的先后却不构成严格全序。|取两份包括端点的实数段列。每份内部稠密。两份之间保持重叠，最小反例里的环依然存在。
theorem allThree :
    let P := Copies before
    OrderFacts P ∧ L P ∧ Filling P ∧ Covered P ∧ ¬Serial (@Before _ P) := by
  have f : ∀ z, ¬before z emptyCut := fun _ p => p.2 (fun _ h => False.elim h)
  obtain ⟨x,h⟩ := (pointOpen unity).1
  have p : before emptyCut (rationalCut unity) :=
    ⟨fun _ t => False.elim t,fun t => t x h⟩
  obtain ⟨I,J,a,b⟩ := cycle realSerial p
  exact ⟨basic realSerial,starts realSerial f,
    copiesDense realSerial (countableDense allCutsCantorian).2,both realSerial,
    fun s => s.asymmetric I J a b⟩

/- 四个闭区间 [0,1]、[1,2]、[2,3]、[3,4]。下标为左端点。 -/
def Chain (a b : Fin 4) := a.val + 1 < b.val

-- @2595 在首尾相接的四个闭区间上，以前一区间的右端点严格小于后一区间的左端点为在先。这一关系无自环且传递，满足维纳式传递和条件 L，却不满足早期部分假定 M。|四个首尾相接的闭区间。第 1 项与第 2 项重叠且先于第 3 项，能作最初同时者，但第 0 项与它重叠而不与第 2 项重叠。
theorem unequal :
    OrderFacts Chain ∧ W Chain ∧ L Chain ∧ ¬M Chain := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro a
    unfold Chain
    omega
  · intro a b c
    unfold Chain
    omega
  · intro a b c d
    unfold O Chain
    omega
  · intro x d y h p
    by_cases q : Chain d y
    · exact ⟨d,itself (by intro a;unfold Chain;omega) d,q⟩
    refine ⟨x,⟨h,?_⟩,p⟩
    intro z hz
    unfold O Chain at hz
    unfold Chain at p q ⊢
    omega
  · intro m
    obtain ⟨u,e,t⟩ := m (x:=1) (d:=2) (y:=3) (by unfold O Chain;decide) (by unfold Chain;decide)
    have a := e.1 0
    have b := (earlyInitial (P:=Chain) (by intro k;unfold Chain;omega) e).1
    unfold O Chain at a b
    unfold Chain at t
    omega

-- @2595 上例中，第 2 项的最初同时者组成瞬间，“与一切早期部分重叠者”却不构成瞬间。|第 2 项的早期部分只有它自己。第 1 项和第 3 项都与它重叠，却彼此分离。
theorem notBeginning : Fixed Chain (Initial Chain 2) ∧ ¬ Fixed Chain (Beginning Chain 2) := by
  refine ⟨fixed unequal.1.irr unequal.2.2.1 2,?_⟩
  intro h
  have i : Beginning Chain 2 1 := by unfold Beginning Early O Chain;decide
  have j : Beginning Chain 2 3 := by unfold Beginning Early O Chain;decide
  exact ((h 1).mp i 3 j).1 (by unfold Chain;decide)

/- 两段文字里的量词。第 218 页以同时经验的声音为例。第 229 页
   把共同归属于一个指定瞬间和归属于某个瞬间分别检验。 -/
def Gap (a b : Fin 5) := a.val + 2 < b.val
def Window (j : Fin 3) (x : Fin 5) := j.val ≤ x.val ∧ x.val ≤ j.val + 2

-- @2595 在五声模型里，连续三声组成的每一组都是极大的合听组。|第 218 页。“能一起经验”取为相差至多两个位置。这里不把合听解释成物理同时。
theorem window (j : Fin 3) : Fixed Gap (Window j) := by
  intro x
  constructor
  · intro p y q
    unfold Window at p q
    unfold O Gap
    omega
  · intro h
    have a := h ⟨j.val,by omega⟩ (by unfold Window;simp;omega)
    have b := h ⟨j.val+2,by omega⟩ (by unfold Window;simp;omega)
    simp only [O,Gap] at a b
    unfold Window
    omega

-- @2595 一个不动类包含在两两相容的一组中时，它已经是这一整组。|由定义中的反方向得到，无需计数。
theorem maximal {U V : A → Prop} (h : Fixed P U) (a : ∀ x, U x → V x)
    (b : ∀ x y, V x → V y → O P x y) : U = V :=
  funext fun x => propext ⟨a x,fun t => (h x).mpr fun y k => b x y t (a y k)⟩

-- @2595 在五声模型中，任意一组 U 是极大合听组，当且仅当它是三个连续三声窗口之一且包含第三声。|按第一声、末一声是否在组里分情形。只算完这五个位置及所定宽度，并未测定感觉时长。
theorem five {U : Fin 5 → Prop} :
    Fixed Gap U ↔ (∃ j, U = Window j) ∧ U 2 := by
  constructor
  · intro h
    have g : ∃ j, U = Window j := by
      have take (j) (a : ∀ x, U x → Window j x) : U = Window j :=
        maximal h a (fun x y p q => (window j x).mp p y q)
      by_cases a : U 0
      · refine ⟨0,take 0 ?_⟩
        intro x p
        have l := (h 0).mp a x p
        unfold O Gap at l
        unfold Window
        omega
      by_cases b : U 4
      · refine ⟨2,take 2 ?_⟩
        intro x p
        have l := (h 4).mp b x p
        unfold O Gap at l
        unfold Window
        omega
      refine ⟨1,take 1 ?_⟩
      intro x p
      have u : x ≠ 0 := fun e => a (e ▸ p)
      have v : x ≠ 4 := fun e => b (e ▸ p)
      unfold Window
      omega
    refine ⟨g,?_⟩
    obtain ⟨j,rfl⟩ := g
    unfold Window
    omega
  · rintro ⟨⟨j,rfl⟩,_⟩
    exact window j

def At (t : A → Prop) (x y : A) := t x ∧ t y
def Together (P : A → A → Prop) (x y : A) := ∃ t : Instant P, At t.val x y

-- @2595 同在指定的一组之内是传递的。|任一固定组都成立。两次使用同一组这一点不能省略。
theorem specific {t : A → Prop} (a : At t x y) (b : At t y z) : At t x z := ⟨a.1,b.2⟩

-- @2595 能同在某一组之内可以不传递。|第一、三声合听，第三、五声合听。首末两声不合听。相同量词位置也适用于第 229 页关于物理同时的讨论。
theorem someGroup : Together Gap 0 2 ∧ Together Gap 2 4 ∧ ¬Together Gap 0 4 := by
  refine ⟨⟨⟨_,window 0⟩,by change Window 0 0 ∧ Window 0 2;unfold Window;decide⟩,
          ⟨⟨_,window 2⟩,by change Window 2 2 ∧ Window 2 4;unfold Window;decide⟩,?_⟩
  rintro ⟨I,a,b⟩
  exact (pair (I:=I) a b).1 (by unfold Gap;decide)

-- @2595 若先后关系传递且无自环，d 与 x 和 z 分别重叠，且 x 先于 y、y 先于 z，则 d 也与 y 重叠。|第 231 页连续存在的一个受限读法。原文还使用可以伴有重叠的较早关系，两者不能随意替换。
theorem persists (o : OrderFacts P) (a : O P d x) (b : O P d z)
    (p : P x y) (q : P y z) : O P d y :=
  ⟨fun h => b.1 (o.tr h q),fun h => a.2 (o.tr p h)⟩

/- 第 229 页曾用“每个成员较早”，第 232 页改用“有两个成员完全分开”。
   较早按《外间世界》第四讲倒过来从瞬间定义，并容许持续。-/
def Earlier (P : A → A → Prop) (x y : A) :=
  ∃ I J : Instant P, I.val x ∧ J.val y ∧ Before I J
def EveryEarlier (I J : Instant P) := ∀ x y, I.val x → J.val y → Earlier P x y

-- @2595 若先后关系无自环，满足维纳式传递及最初同时者条件 L，则对不同瞬间 I、J，I 中每个事件相对 J 中每个事件都可找到所占瞬间来见证较早，当且仅当 I 先于 J。|把第四讲想要恢复的较早关系代入第 229 页。若瞬间反序，第 232 页的见证会排除一对事件的较早关系。
theorem distinct (i : ∀ x, ¬P x x) (g : W P) (l : L P) (ne : I ≠ J) :
    EveryEarlier I J ↔ Before I J := by
  constructor
  · intro h
    apply (connects _ _ ne).resolve_right
    rintro ⟨y,x,b,a,p⟩
    obtain ⟨K,T,u,v,t⟩ := h _ _ a b
    exact (series g).asymmetric K T t ((recovers i g l).mp p T K v u)
  · exact fun t _ _ a b => ⟨I,J,a,b,t⟩

/- 第 n 个短事件与第 n 个长事件同时开始。短事件即消失，长事件一直延续。
   还取全部长事件共在的一刻。只规定事件间箭头，不用外加的时刻实现这幅图。 -/
def Lasting (x y : Bool × Nat) := x.1=false ∧ x.2<y.2

-- @2595 长短两类事件的例子满足普通条件和早期部分假定。|要找给定事件的早期部分，就取同号的短事件。
theorem longFacts : OrderFacts Lasting ∧ M Lasting := by
  refine ⟨⟨fun _ p => Nat.lt_irrefl _ p.2,fun p q => ⟨p.1,Nat.lt_trans p.2 q.2⟩⟩,?_⟩
  intro x d y h t
  have le : d.2 ≤ x.2 := Nat.le_of_not_lt (fun a => h.1 ⟨t.1,a⟩)
  refine ⟨(false,d.2),⟨?_,?_⟩,rfl,Nat.lt_of_le_of_lt le t.2⟩
  · intro z a
    exact ⟨a.1,fun k => a.2 ⟨rfl,k.2⟩⟩
  · exact fun _ p k => k.1 p

-- @2595 全部长事件恰好构成一个瞬间。|每个短事件都先于下一个号的长事件，所以没有哪一个短事件能加进来。
theorem limitFixed : Fixed Lasting (fun x => x.1=true) := by
  intro x
  constructor
  · intro a y b
    exact ⟨fun t => Bool.noConfusion (a.symm.trans t.1),fun t => Bool.noConfusion (b.symm.trans t.1)⟩
  · intro h
    have n : x.1 ≠ false := fun q => (h (true,x.2+1) rfl).1 ⟨q,Nat.lt_succ_self _⟩
    cases e : x.1
    · exact False.elim (n e)
    · exact e

-- @2595 在这个瞬间上，用“一切成员都较早”的读法会得到自先，用“至少一对完全分开”不会。|每个长事件都占据一个更早的瞬间。只检验第 229 页一度考虑的办法和第四讲的较早关系合用时的效果。
theorem selfTest :
    ∃ I : Instant Lasting, EveryEarlier I I ∧ ¬Before I I := by
  let I : Instant Lasting := ⟨_,limitFixed⟩
  have i := longFacts.1.irr
  have l : L Lasting := impliesL i longFacts.2
  refine ⟨I,?_,noSelf I⟩
  intro x y _ b
  let t := (false,x.2)
  have a : Initial Lasting t x :=
    ⟨⟨fun h => Nat.lt_irrefl _ h.2,fun h => Nat.lt_irrefl _ h.2⟩,fun _ h => h.1⟩
  exact ⟨start i l t,I,a,b,t,(true,x.2+1),itself i t,rfl,rfl,Nat.lt_succ_self _⟩

end Recheck.Instants
