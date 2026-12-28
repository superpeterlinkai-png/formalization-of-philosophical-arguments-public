import PhilosophyLean.FregeRussellBooks

/- 狄尼 1878 年 §§29–31，《数学原理》卷二 *230–234 与《数学哲学导论》XI。
   同一符号换了所指的情况分别处理。主要比较全函数、严格全序。 -/
namespace Recheck.Limits
open PhilosophyLean.Russell.Book PhilosophyLean.Russell.Book.Oscillation
open PhilosophyLean.Russell.Book.Kinds PhilosophyLean.Russell.Book.Infinite
open PhilosophyLean.Russell.Book.Expansion PhilosophyLean.Russell.Book.Likeness
universe u v w
variable {A : Type u} {B : Type v} {Q : A → A → Prop} {P : B → B → Prop}
variable {a : A} {b : B} {f : A → B}

/- 狄尼第 37–38 页。两类邻域可以有不同的索引。
   取正半径时 N ε a t 就是偏移 t-a 的绝对值严格小于 ε。 -/
variable {I : Type w} {J : Type} {N : I → A → A → Prop} {M : J → B → B → Prop}

-- @2605 若 N 和 M 分别构成输入次序 Q 与输出次序 P 的区间邻域基，则 f 在 a 不连续，当且仅当存在围绕 f(a) 的一档输出容差，使 a 的每个输入邻域中都有一点，其函数值超出这档容差。|只假定两套邻域各与它那一列的开区间互相细化。否定整个全称，得到一个容差见证。
theorem failure (i : Basis Q N) (j : Basis P M) :
    ¬ ContinuousAt Q P f a ↔ ∃ σ, ∀ ε, ∃ t, N ε a t ∧ ¬M σ (f a) (f t) := by
  rw [prescribedTolerance i j]
  constructor
  · intro n
    apply Classical.byContradiction
    intro k
    apply n
    intro σ
    apply Classical.byContradiction
    intro q
    apply k
    refine ⟨σ,?_⟩
    intro ε
    exact Classical.byContradiction fun z => q ⟨ε,fun t h =>
      Classical.byContradiction fun r => z ⟨t,h,r⟩⟩
  · rintro ⟨σ,u⟩ h
    obtain ⟨ε,c⟩ := h σ
    obtain ⟨t,d,n⟩ := u ε
    exact n (c t d)

-- @2605 若输入邻域的档位域非空，且围绕 f(a) 的某一输出容差 s 容纳每个 f(t)，则并非对每一输出容差和每一输入档位都能在 a 的相应邻域里找到超出该容差的例子。|只需存在一个输入邻域。原文的有界函数可选足够大的正容差。
theorem wide [Nonempty I] (s : J) (h : ∀ t, M s (f a) (f t)) :
    ¬∀ σ, ∀ ε, ∃ t, N ε a t ∧ ¬M σ (f a) (f t) := by
  intro k
  obtain ⟨ε⟩ := ‹Nonempty I›
  obtain ⟨t,_,n⟩ := k s ε
  exact n (h t)

/- 开区间对比含端点的输入范围。输出的测试区间始终开。 -/
def Whole (Q : A → A → Prop) (P : B → B → Prop) (f : A → B) (a : A) :=
  ∀ l r, Interval P l r (f a) → ∃ u v, Interval Q u v a ∧
    ∀ t, Weak Q u t → Weak Q t v → Interval P l r (f t)

-- @2622 设输入带严格全序。若函数 f 在 a 的左右两侧均以 f(a) 为极限，则每个包住 f(a) 的开区间都包含某个包住 a 的闭区间上的全部函数值。|两边各有两个起点，分别并到较近的那个起点。比较《数学原理》第 728、741 页。
theorem closedInput (q : Serial Q) (h : Both Q P f a (f a)) : Whole Q P f a := by
  intro l r t
  obtain ⟨u,ua,i⟩ := combine q (h.1.1 l t.1) (h.1.2 r t.2)
  obtain ⟨v,av,j⟩ := combine (afterReversal q) (h.2.1 l t.1) (h.2.2 r t.2)
  refine ⟨u,v,⟨ua,av⟩,?_⟩
  intro x ux xv
  rcases weakOr q x a with (xa|rfl)|ax
  · exact i x ⟨ux,xa⟩
  · exact t
  · exact j x ⟨xv.imp id Eq.symm,ax⟩

-- @2623 设输入带严格全序 Q，函数值 f(a) 在 P 中有前项和后项。若每个包住 f(a) 的开区间都包含某个包住 a 的闭区间的全部像，则 f 在 a 处两侧都以 f(a) 为极限。|无需在自变量列中另外找靠近端点的新项。带端点的原区间已经给出半开尾段的起点。
theorem four (q : Serial Q) (p : Interior P (f a)) (h : Whole Q P f a) :
    Both Q P f a (f a) := by
  obtain ⟨⟨l,lb⟩,r,br⟩ := p
  have k (s t) (sb : P s (f a)) (bt : P (f a) t) :
      Finally Q a (fun x => Interval P s t (f x)) ∧
      Finally (rev Q) a (fun x => Interval P s t (f x)) := by
    obtain ⟨u,v,⟨ua,av⟩,i⟩ := h s t ⟨sb,bt⟩
    exact ⟨⟨u,ua,fun x hx => i x hx.1 (.inl (q.trans hx.2 av))⟩,
      ⟨v,av,fun x hx => i x (.inl (q.trans ua hx.2)) (hx.1.imp id Eq.symm)⟩⟩
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro s sb
    obtain ⟨u,ua,i⟩ := (k s r sb br).1
    exact ⟨u,ua,fun t ht => (i t ht).1⟩
  · intro t bt
    obtain ⟨u,ua,i⟩ := (k l t lb bt).1
    exact ⟨u,ua,fun x hx => (i x hx).2⟩
  · intro s sb
    obtain ⟨v,av,i⟩ := (k s r sb br).2
    exact ⟨v,av,fun t ht => (i t ht).1⟩
  · intro t bt
    obtain ⟨v,av,i⟩ := (k l t lb bt).2
    exact ⟨v,av,fun x hx => (i x hx).2⟩

-- @2623 设输入为严格全序，a 每一侧的项与 a 之间都还有项，且 f(a) 是值域内点。则 f 在 a 连续，当且仅当包含 f(a) 的每个开区间都含有某个包住 a 的闭区间的全部像。|输入开区间按《导论》第 115 页，输入闭区间按卷二第 728 页。仍假定自变量排成严格全序。
theorem choices (q : Serial Q) (d : Approached Q a) (e : Approached (rev Q) a)
    (i : Interior P (f a)) : ContinuousAt Q P f a ↔ Whole Q P f a :=
  ⟨fun h => closedInput q (fourFromInterval q d e i h),
   fun h => intervalFromFour q (four q i h)⟩

-- @2632 自然数上的恒等函数在一处通过开输入测试，却未通过含端点的输入测试。|开区间可以只剩一，含端点还得看零。一作自变量时有紧邻项，作函数值时也有。
theorem closedFails : ContinuousAt usual usual id 1 ∧ ¬Whole usual usual id 1 :=
  ⟨isolatedArgument.1,fun h => isolatedArgument.2
    (four natWell.1 ⟨⟨0,Nat.lt_succ_self _⟩,⟨2,Nat.lt_succ_self _⟩⟩ h)⟩

/- *234. 把输出阈值的非严格版本与严格版本分开。 -/
def Loose (Q : A → A → Prop) (P : B → B → Prop) (f : A → B) (a : A) (b : B) :=
  (∀ l, P l b → Finally Q a (fun x => Weak P l (f x))) ∧
  (∀ r, P b r → Finally Q a (fun x => Weak P (f x) r))

def Free (P : B → B → Prop) (b : B) := Approached P b ∧ Approached (rev P) b

-- @2636 若值序 P 是严格全序且 b 两侧均无紧邻项，则对 f 在 a 处以 b 为候选值的单侧检验，输出阈值留等号与取严格不等号等价。|从卷二第 725 页式 C 的带等号条件走到其下一行。须越过的界点给定后，另选一个更近的。
theorem tighten (p : Serial P) (i : Free P b) :
    Loose Q P f a b ↔ Side Q P f a b := by
  constructor
  · intro t
    constructor
    · intro z zb
      obtain ⟨c,zc,cb⟩ := i.1 z zb
      obtain ⟨y,ya,h⟩ := t.1 c cb
      exact ⟨y,ya,fun x e => beforeWeak p zc (h x e)⟩
    · intro z bz
      obtain ⟨c,cz,bc⟩ := i.2 z bz
      obtain ⟨y,ya,h⟩ := t.2 c bc
      exact ⟨y,ya,fun x e => weakBefore p (h x e) cz⟩
  · intro t
    constructor
    · intro z zb
      obtain ⟨y,ya,h⟩ := t.1 z zb
      exact ⟨y,ya,fun x e => Or.inl (h x e)⟩
    · intro z bz
      obtain ⟨y,ya,h⟩ := t.2 z bz
      exact ⟨y,ya,fun x e => Or.inl (h x e)⟩

-- @2636 以输入、值域上的自然数通常次序为准，在输入点一把一当作候选极限，常零函数通过非严格的单侧检验，却通不过严格检验。|当给定阈值恰为零，恒达到和终于严格超过有区别。这里输入和输出都取自然数。
theorem looseOnly :
    Loose usual usual (fun _ => 0) 1 1 ∧ ¬Side usual usual (fun _ => 0) 1 1 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro k h
    change k < 1 at h
    exact ⟨0,Nat.lt_succ_self _,fun _ _ => Or.inr (show k=0 by omega)⟩
  · intro k h
    change 1 < k at h
    exact ⟨0,Nat.lt_succ_self _,fun _ _ => Or.inl (show 0<k by omega)⟩
  · intro t
    obtain ⟨y,p,k⟩ := t.1 0 (Nat.lt_succ_self _)
    exact Nat.lt_irrefl _ (k y (tailStart p))

-- @2617 若输入和值域各成严格全序，且 f 在 a 处沿指定一侧以 b 为极限，则 b 是该侧最终下截段的上边界。|若 b 已在该段中，就用 b 作证。否则一段内值都严格低于 b，再从同一段找高于指定值的项。
theorem localEdge (q : Serial Q) (p : Serial P) (t : Side Q P f a b) :
    Boundary P (Ultimate Q P f a) b := by
  intro z
  constructor
  · intro zb
    by_cases h : Ultimate Q P f a b
    · exact ⟨b,h,zb⟩
    obtain ⟨y,k,j⟩ := combine q (t.1 z zb) ((outsideSection p).mp h)
    obtain ⟨u,v⟩ := j y (tailStart k)
    exact ⟨f y,(sectionCovers q p f a (f y)).resolve_right
      ((outsideSection (afterReversal p)).mpr (t.1 (f y) v)),u⟩
  · rintro ⟨c,k,zc⟩
    rcases weakOr p c b with cb|bc
    · exact beforeWeak p zc cb
    · exact False.elim (((outsideSection p).mpr (t.2 c bc)) k)

-- @2617 在两列都是严格全序时，严格的单侧条件恰好给出两条最终截段的同一边界。|补强正文 sameEdges。这里既没有假定所有极限都存在，也没有删掉卷二对连续点另列的限制。
theorem edges (q : Serial Q) (p : Serial P) :
    Side Q P f a b ↔ TwoEdges Q P f a b :=
  ⟨fun t => ⟨localEdge q p t,localEdge q (afterReversal p) ⟨t.2,t.1⟩⟩,
   fun t => ⟨fun _ e => beyondBoundary (afterReversal p) t.2 e,
     fun _ e => beyondBoundary p t.1 e⟩⟩

-- @2636 若输入与值域各成严格全序，f(a) 为值域内点，则每个包住 f(a) 的开区间都包含某个包住 a 的闭区间的全部像，当且仅当在输入正序和反序两侧分别取出的上下两界都是 f(a)。|用闭输入区间和严格的输出阈值。此处专门把两种端点条件分离，未把值无紧邻项写入定义。
theorem fourAt (q : Serial Q) (p : Serial P) (i : Interior P (f a)) :
    Whole Q P f a ↔ TwoEdges Q P f a (f a) ∧ TwoEdges (rev Q) P f a (f a) := by
  rw [← edges q p,← edges (afterReversal q) p]
  exact ⟨four q i,closedInput q⟩

-- @2636 若输入、值域各成严格全序，a 的任一前项或后项与 a 之间都还有项，且 f(a) 是值序内点，则 f 在 a 连续，当且仅当从左右分别取得的上下四个界都是 f(a)。|这是补强正文 fourEdges 的结果。不能从这里删去自变量的条件，见 closedFails。
theorem openFour (q : Serial Q) (p : Serial P) (d : Approached Q a)
    (e : Approached (rev Q) a) (i : Interior P (f a)) :
    ContinuousAt Q P f a ↔ TwoEdges Q P f a (f a) ∧ TwoEdges (rev Q) P f a (f a) :=
  (choices q d e i).trans (fourAt q p i)

/- 卷二第 699 页先取一切终于落入的类，再对它们所定的截段求交。
   这里把变元限在 a 以前，用来和第 110–111 页直接比较。 -/
def ThroughClasses (Q : A → A → Prop) (P : B → B → Prop) (f : A → B) (a : A) (z : B) :=
  ∀ U : B → Prop, Finally Q a (fun t => U (f t)) → ∃ v, U v ∧ Weak P z v

-- @2606 取所有从某处起容纳全部值的类，对相应下截段求交，恰好得到逐个尾段求出的最终下截段。|反向直接用一个尾段的值域作容纳类，不要求知道什么叫极限或有任何界。
theorem common (z : B) : ThroughClasses Q P f a z ↔ Ultimate Q P f a z := by
  constructor
  · intro h y ya
    obtain ⟨_,⟨t,k,rfl⟩,v⟩ := h (fun z => ∃ x, Tail Q a y x ∧ f x=z)
      ⟨y,ya,fun x e => ⟨x,e,rfl⟩⟩
    exact ⟨t,k,v⟩
  · rintro u _ ⟨y,ya,c⟩
    obtain ⟨x,k,v⟩ := u y ya
    exact ⟨_,c x k,v⟩

-- @2614 设值域带完备的严格全序 P。函数 f 在 a 处沿 Q 这一侧有极限值 b，当且仅当该侧的最终振荡类至多有一项。|从全称取界直接取得最终下截段的界，空和全的情形也算。与对有界非空子类才要求完备的 swingTest 分开。
theorem allClasses (p : Serial P) (c : Complete P) :
    (∃ b, Side Q P f a b) ↔ AtMostOne (Swing Q P f a) := by
  constructor
  · exact fun ⟨_,h⟩ => twoValuesPrevent p h
  · intro t
    obtain ⟨b,h⟩ := c (Ultimate Q P f a)
    exact ⟨b,sideFromEdge p t h⟩

-- @2614 设输入、值域都带严格全序，值域有界完备，点 a 有前项，且有上下两界夹住函数的全部取值，允许取到界。则函数沿输入次序在 a 处有单侧极限，当且仅当该侧的最终振荡类至多含一项。|取 a 以前任一项作起点即可得到所需局部有界性。这里还用到 a 确有前项。
theorem limited (q : Serial Q) (p : Serial P) (c : BoundedComplete P) (u : ∃ y, Q y a)
    (bound : ∃ l r, ∀ t, Weak P l (f t) ∧ Weak P (f t) r) :
    (∃ b, Side Q P f a b) ↔ AtMostOne (Swing Q P f a) := by
  obtain ⟨l,r,g⟩ := bound
  obtain ⟨y,k⟩ := u
  have t : BoundedHere Q P f a := ⟨l,r,y,k,fun x _ => g x⟩
  obtain ⟨b,h⟩ := edgeExists q p c t
  exact ⟨fun ⟨_,s⟩ => twoValuesPrevent p s,fun o => ⟨b,sideFromEdge p o h⟩⟩

-- @2620 若输入和值域各成严格全序，且 b 和 c 都是 f 在 a 处同一侧的严格单侧极限，则 b=c。|两列是严格全序即可。本条另由最终下截段的边界唯一性给出，去掉原证明的全局稠密条件。
theorem only (q : Serial Q) (p : Serial P) {c : B}
    (h : Side Q P f a b) (k : Side Q P f a c) : b=c :=
  boundaryUnique p (localEdge q p h) (localEdge q p k)

noncomputable def setAt (f : A → B) (a : A) (b : B) (t : A) :=
  @ite B (t=a) (Classical.propDecidable _) b (f t)

-- @2620 设输入带严格全序，a 的任一前项、后项与 a 之间都各有一项，且 b 在值序中有前项和后项。那么只把 f 在 a 处的值改为 b 后函数在 a 连续，当且仅当原函数在 a 两侧都趋于 b。|两侧须能向 a 逼近。左右极限都不用 a 处的值，区间连续要用该值。
theorem repair (q : Serial Q) (l : Approached Q a) (r : Approached (rev Q) a)
    (i : Interior P b) :
    ContinuousAt Q P (setAt f a b) a ↔ Both Q P f a b := by
  have eq : setAt f a b a=b := if_pos rfl
  rw [intervalTest q l r (eq.symm ▸ i),eq]
  have u (x) (h : Q x a) : setAt f a b x=f x := if_neg
    (fun e : x=a => q.diverse a (e ▸ h))
  have v (x) (h : rev Q x a) : setAt f a b x=f x := if_neg
    (fun e : x=a => q.diverse a (e ▸ h))
  exact ⟨fun t => ⟨sameOnSide u t.1,sameOnSide v t.2⟩,
    fun t => ⟨sameOnSide (fun x h => (u x h).symm) t.1,
      sameOnSide (fun x h => (v x h).symm) t.2⟩⟩

-- @2624 时间、位置各成严格全序，时刻 a 两侧均无紧邻项，f 从左趋于 b，位置 c 是内点。只把 a 时的位置改定为 c，所得函数在 a 连续，当且仅当 c 等于 b 且 f 从右也趋于 b。|每侧的条件都是，若有这一侧的项，则它和 a 之间还有一项。该侧为空时条件也成立。给定左极限就能限定当时可取的位置。另有相同的右极限，才足以使给定的位置恢复连续。
theorem positionWithLeftLimit (q : Serial Q) (p : Serial P) (l : Approached Q a)
    (r : Approached (rev Q) a) {c : B} (j : Interior P c) (h : Side Q P f a b) :
    ContinuousAt Q P (setAt f a c) a ↔ c = b ∧ Side (rev Q) P f a b :=
  (repair q l r j).trans ⟨fun t => ⟨only q p t.1 h,(only q p t.1 h) ▸ t.2⟩,fun ⟨e,k⟩ => e.symm ▸ And.intro h k⟩

/- 《导论》111 页从负侧看 sin(1/t)。用 u=−πt/2 给 t≤0 编址。
   u 是正比下段，去掉无穷大的全段，空段表示 0。-/
abbrev Half := {X : Reals // ∃ p, ¬X.val p}
def earlier (x y : Half) := before y.val x.val
def zero : Half := ⟨emptyCut,unity,fun h => h⟩
def step (n : Nat) : Point := atRatio ⟨1,2*n+1,by decide,Nat.succ_pos _⟩
def peak (n : Nat) : Half := ⟨rationalCut (step n),step n,pointSerial.diverse _⟩

-- @2602 所取半直线由负侧到零成严格全序。|以正比初段的真包含倒转次序。二分之 π 的缩放只用于给坐标作解释。
theorem scale : Serial earlier :=
  ⟨fun _ => realSerial.diverse _,fun h k => realSerial.trans k h,
    fun _ _ n => realSerial.connected _ _ (fun h => n (Subtype.eq h.symm))⟩

-- @2602 正奇数的倒数给出零以前的一条严格上升点列。|原来坐标是负的二除以奇数与 π 的乘积，随号增加向右走。
theorem up : Ascends earlier peak ∧ ∀ n, earlier (peak n) zero := by
  constructor
  · intro n
    apply (preservesOrder _ _).mpr
    apply pointLt.mpr
    simp [step]
    omega
  · intro n
    obtain ⟨p,h⟩ := (pointOpen (step n)).1
    exact ⟨fun _ v => False.elim v,fun k => k p h⟩

-- @2602 每个从负侧通向零的尾段最终会包含上述列的所有余项。|选一个落在给定正下段里的比，用其分母作起始号码。任意实数下段均可如此，未把邻域只限于有理点。
theorem arrive : ∀ y, earlier y zero → ∃ n, ∀ m, n≤m → Tail earlier zero y (peak m) := by
  intro y h
  obtain ⟨t,v⟩ : ∃ t, y.val.val t := Classical.byContradiction fun k =>
    h.2 (fun x u => k ⟨x,u⟩)
  obtain ⟨p,rfl⟩ := writePoint t
  refine ⟨p.n,?_⟩
  intro m j
  have k : lt (step m) (atRatio p) := by
    apply pointLt.mpr
    have z := Nat.mul_le_mul_right (2*m+1) p.pm
    simp at z ⊢
    omega
  refine ⟨Or.inl ⟨?_,fun u => pointSerial.asymmetric _ _ k (u _ v)⟩,up.2 m⟩
  intro x e
  exact y.val.property.1 _ _ (pointSerial.trans e k) v

-- @2602 若首个负侧峰点取下端值，每过一个半周期交换两端，且负侧值有此上下界，最终振荡就是闭区间而没有左极限。|此处将正弦的值界、初相与半周期反号明列为外部条件。趋近和交替步骤已证明，未在库内定义三角函数。
theorem phases {g : Half → B} {c : B} (p : Serial P) (bc : P b c)
    (bound : ∀ t, earlier t zero → Weak P b (g t) ∧ Weak P (g t) c)
    (first : g (peak 0)=b) (swap : B → B)
    (one : swap b=c) (two : swap c=b)
    (turn : ∀ n, g (peak (n+1))=swap (g (peak n))) :
    (∀ z, Swing earlier P g zero z ↔ Weak P b z ∧ Weak P z c) ∧
      ¬∃ z, Side earlier P g zero z := by
  apply alternatingPeaks p ⟨_,up.2 0⟩ bc bound peak arrive
  intro n
  have e : g (peak (2*n))=b := by
    induction n with
    | zero => exact first
    | succ n h => rw [Nat.mul_succ,turn,turn,h,one,two]
  exact ⟨e,by rw [turn,e,one]⟩

-- @2608 设值域带严格全序且 b 先于 c。可在所给半直线上取一个值仅限于 b 和 c 的函数，使它在零处的单侧最终振荡类恰为从 b 到 c 的整个闭区间，且它在这一侧没有极限。|第三个阈值若在两者之间，虽也在最终振荡中，却根本不是函数值。第 111 页的定义不要求取遍区间。
theorem twoOnly {c : B} (p : Serial P) (bc : P b c) :
    ∃ g : Half → B, (∀ x, g x=b ∨ g x=c) ∧
      (∀ z, Swing earlier P g zero z ↔ Weak P b z ∧ Weak P z c) ∧
      ¬∃ z, Side earlier P g zero z := by
  let F := fun t => ∃ n, t = peak (2*n)
  let g := fun t => @ite B (F t) (Classical.propDecidable _) b c
  have vals (x) : g x=b ∨ g x=c := by
    by_cases t : F x
    · exact .inl (if_pos t)
    exact .inr (if_neg t)
  refine ⟨g,vals,alternatingPeaks p ⟨_,up.2 0⟩ bc ?_ peak arrive ?_⟩
  · intro x _
    rcases vals x with h|h <;> rw [h]
    · exact ⟨Or.inr rfl,Or.inl bc⟩
    · exact ⟨Or.inl bc,Or.inr rfl⟩
  · intro n
    refine ⟨if_pos (show F _ from ⟨n,rfl⟩),if_neg ?_⟩
    rintro ⟨m,e⟩
    rcases Nat.lt_trichotomy (2*n+1) (2*m) with h|h|h
    · have k := ascendsAll scale up.1 h
      rw [e] at k
      exact scale.diverse _ k
    · omega
    · have k := ascendsAll scale up.1 h
      rw [e] at k
      exact scale.diverse _ k

/- 卷二 *234·64 右端的像类包含式，在严格全序和有唯一值的地方展开。
   y、y′ 要有值。R 的像只收确实由 R 给出的值。 -/
def ImageAt (Q : A → A → Prop) (P : B → B → Prop) (R : B → A → Prop) (a : A) (b : B) :=
  R b a ∧ ∀ l r, Interval P l r b → ∃ u v, Interval Q u v a ∧ (∃ s, R s u) ∧
    (∃ s, R s v) ∧ ∀ t z, Weak Q u t → Weak Q t v → R z t → Interval P l r z

-- @2625 对每项都有值且单值的图，闭输入区间上的像包含，等价于逐项控制同一区间的函数值。|R 的值写在左边，变元写在右边。这里还没有加上卷二对连续点所要求的值无紧邻项。
theorem imageTest {R : B → A → Prop} (s : OneMany R) (t : ∀ x, R (f x) x) :
    ImageAt Q P R a (f a) ↔ Whole Q P f a := by
  constructor
  · intro h l r e
    obtain ⟨u,v,k,_,_,p⟩ := h.2 l r e
    exact ⟨u,v,k,fun x d i => p x (f x) d i (t x)⟩
  · intro h
    refine ⟨t a,?_⟩
    intro l r e
    obtain ⟨u,v,k,p⟩ := h l r e
    exact ⟨u,v,k,⟨_,t u⟩,⟨_,t v⟩,fun x _ d i z => (s (t x) z) ▸ p x d i⟩

-- @2625 设输入为严格全序，R 单值且对每个 x 都有 R(f(x),x)，a 的任一前项或后项与 a 之间都有项，f(a) 是值序内点。则在 a、f(a) 处，R 的开输入区间逐点有值检验与闭输入区间像包含检验等价。|卷二与第 115 页的两种写法。若要加上值无紧邻项，两边都须加。
theorem compareGraphs {R : B → A → Prop} (q : Serial Q) (s : OneMany R)
    (t : ∀ x, R (f x) x) (d : Approached Q a) (e : Approached (rev Q) a)
    (i : Interior P (f a)) : GraphAt Q P R a (f a) ↔ ImageAt Q P R a (f a) :=
  (graphTest s t).trans ((choices q d e i).trans (imageTest s t).symm)

-- @2625 若输入带稠密严格全序 Q，a 在 Q 中有前项和后项，b 在 P 中也有前项和后项，则存在一个在 a 取值 b 的单值关系。给定 b 的任意开区间，可找包住 a 且端点有值的闭区间，使其全部已有的像落在给定区间。但不能对 b 的每个开区间都找到包住 a 的开区间，使其中每一点都有值落在给定区间。|自变量取稠密列，中间那一项就是考察处。差异只来自有无定义的量词，输出值也可取稠密列内点。
theorem partialMap (q : Serial Q) (d : Dense Q) (i : Interior Q a)
    (j : Interior P b) :
    ∃ R : B → A → Prop, OneMany R ∧ ImageAt Q P R a b ∧ ¬GraphAt Q P R a b := by
  obtain ⟨⟨l,la⟩,r,ar⟩ := i
  let R := fun z t => (t=l ∨ t=a ∨ t=r) ∧ z=b
  refine ⟨R,fun _ _ _ h k => h.2.trans k.2.symm,
    ⟨⟨.inr (.inl rfl),rfl⟩,?_⟩,?_⟩
  · intro x y e
    exact ⟨l,r,⟨la,ar⟩,⟨b,.inl rfl,rfl⟩,⟨b,.inr (.inr rfl),rfl⟩,
      fun _ _ _ _ h => h.2.symm ▸ e⟩
  · obtain ⟨⟨x,xb⟩,y,by'⟩ := j
    intro g
    obtain ⟨u,v,⟨ua,av⟩,k⟩ := g.2 x y ⟨xb,by'⟩
    obtain ⟨t,ut,lt',ta⟩ : ∃ t, Q u t ∧ Q l t ∧ Q t a := by
      rcases weakOr q u l with ul|lu
      · obtain ⟨t,m,n⟩ := d la
        exact ⟨t,weakBefore q ul m,m,n⟩
      · obtain ⟨t,m,n⟩ := d ua
        exact ⟨t,m,q.trans lu m,n⟩
    obtain ⟨_,⟨h,_⟩,_⟩ := k t ⟨ut,q.trans ta av⟩
    rcases h with h|h|h
    · exact q.diverse l (h ▸ lt')
    · exact q.diverse a (h ▸ ta)
    · exact q.asymmetric a r ar (h ▸ ta)

-- @2605 设输入、输出各成严格全序，a 两侧都有项且任一侧的项与 a 之间都有项，c 两侧也有项，b 先于 c，邻域系 N、M 分别构成相应的基。若 c 处的容差 s 容下 b、c，把常值 b 只在 a 改成 c 后，就有某一输出容差，使每个输入邻域都含超差点，又有一个输入邻域使全部值都合乎 s。|把德译本第 51 页的否定范围拆开。额外要求邻域系有一档能同时容下两个值，如通常正半径。
theorem oneBad {c : B} (q : Serial Q) (p : Serial P) (d : Approached Q a)
    (e : Approached (rev Q) a) (i : Interior Q a) (j : Interior P c) (t : P b c)
    (m : Basis Q N) (n : Basis P M) (s : J) (w : M s c b) (v : M s c c) :
    let g := setAt (fun _ => b) a c
    (∃ σ, ∀ ε, ∃ x, N ε a x ∧ ¬M σ (g a) (g x)) ∧
    (∃ ε, ∀ x, N ε a x → M s (g a) (g x)) := by
  let g := setAt (fun _ : A => b) a c
  have ga : g a=c := if_pos rfl
  constructor
  · apply (failure (a:=a) (f:=g) m n).mp
    intro h
    have k : Both Q P g a c := ga ▸ fourFromInterval q d e (ga.symm ▸ j) h
    have lift : Side Q P g a b := sameOnSide
      (fun x h => (show g x=b from if_neg (fun eq : x=a => q.diverse a (eq ▸ h))).symm)
      (fixedValue i.1 b)
    exact p.diverse c ((only q p lift k.1) ▸ t)
  · obtain ⟨⟨l,h⟩,r,k⟩ := i
    obtain ⟨ε,_⟩ := m.fits l r a ⟨h,k⟩
    refine ⟨ε,?_⟩
    intro x _
    change M s (g a) (g x)
    rw [ga]
    by_cases eq : x=a
    · simpa only [eq,ga] using v
    · have z : g x=b := if_neg eq
      rw [z]
      exact w

end Recheck.Limits
