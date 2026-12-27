import PhilosophyLean.FregeRussellBooks

/- 《数学哲学导论》第八、十二和十三章。有意不用 classical、Classical.choose 或 omega。
   保留第 13–17 页一一关系的写法。所有额外逻辑假设在定理类型里列明。 -/
namespace Recheck.Selections

open PhilosophyLean.Frege PhilosophyLean.Frege.Book PhilosophyLean.Russell.Book
open PhilosophyLean.Russell.Book.Infinite PhilosophyLean.Russell.Book.Selections

universe u v
variable {A : Type u} {B : Type v}
variable {F G : A → Prop} {a b : A} {n : Nat}
abbrev EM := ∀ P : Prop, P ∨ ¬ P

-- @2498 单元素域的恒等后继有消去性，却有不动点。|罗素第 78 页所谓 n−1 在零处还需另外处理。此域不满足零不是后继。
theorem cancellationAlone : Inj (fun x : Unit => x) ∧ ∃ x : Unit, id x = x :=
  ⟨fun _ _ e => e,(),rfl⟩

-- @2498 从没有前驱的起点沿单射走有限步，每个到达的点都不等于它的后继。|每步只消去一次后继。首步直接用起点条件，未用减法。
theorem nowhereFixed (f : A → A) (i : Inj f) (z : A) (miss : ∀ x, f x ≠ z)
    (x : A) (h : Posterity z f x) : f x ≠ x :=
  h (fun t => f t ≠ t) (miss _) (fun _ p e => p (i e))

-- @2499 明列排中律后，不动点禁令使每个归纳数都有成员类。|若类束没有成员，其后继也没有。这里按外延认束，毋须给全部归纳数一同挑代表。
theorem witness (em : EM) (p : Practical A) {N : Bundle A} (h : InductiveNumber N) :
    ∃ D, N D := by
  refine (em _).resolve_right ?_
  intro no
  apply p N h
  funext D
  exact propext ⟨fun ⟨_,_,t⟩ => False.elim (no ⟨_,t⟩),
    fun t => False.elim (no ⟨D,t⟩)⟩

-- @2523 翻转二值表的对角项所得的行，跟每一行在该行自己的位置有别。|康托尔第 77 页用区间。此处指标可任意，甚至可以为空。
theorem flipDiagonal (f : A → A → Bool) (x : A) :
    (fun t => !(f t t)) x ≠ f x x := by
  change (!(f x x)) ≠ f x x
  cases f x x <;> decide

-- @2523 取值为真的地方所成的类，在翻转对角值后恰好给出罗素漏配的子类。|从二值表读出谓词不必先替任意命题判真值。
theorem flipClass (f : A → A → Bool) (x : A) :
    (!(f x x)) = true ↔ ¬ (f x x = true) := by
  cases f x x <;> decide

-- @2522 给每个命题配一个判定项，等价于给命题域上的每个谓词配一张二值表。|说的是整个配法所成的类型有项。没有给出可执行的通用程序。
theorem uniformData :
    Nonempty (∀ p : Prop, Decidable p) ↔
    Nonempty (∀ P : Prop → Prop, {f : Prop → Bool // ∀ x, f x = true ↔ P x}) := by
  constructor
  · rintro ⟨d⟩
    refine ⟨fun P => ⟨fun p => @ite Bool (P p) (d _) true false,fun p => ?_⟩⟩
    change (@ite Bool (P p) (d _) true false) = true ↔ P p
    cases d (P p) with
    | isTrue h => exact ⟨fun _ => h, fun _ => rfl⟩
    | isFalse h => exact ⟨fun e => Bool.noConfusion e, fun k => (h k).elim⟩
  · rintro ⟨d⟩
    obtain ⟨f,t⟩ := d id
    refine ⟨fun p => ?_⟩
    have e : f p = true ↔ p := t p
    cases h : f p with
    | true => exact isTrue (e.mp h)
    | false => exact isFalse (fun hp => Bool.noConfusion (h.symm.trans (e.mpr hp)))

-- @2522 只用关系给命题配真值，处处有且仅有一个配值等价于排中律。|从关系提取一个以任意命题为输入的布尔函数另有要求。未断言这样的函数能由程序实际计算。
theorem truthRelation : EM ↔ ∀ p : Prop, ∃ b : Bool, (b = true ↔ p) ∧
    ∀ c : Bool, (c = true ↔ p) → c = b := by
  constructor
  · intro em p
    rcases em p with h|h
    · exact ⟨true,⟨fun _ => h,fun _ => rfl⟩,fun _ e => e.mpr h⟩
    · refine ⟨false,⟨fun e => Bool.noConfusion e,fun k => (h k).elim⟩,?_⟩
      intro c e
      cases c with
      | false => rfl
      | true => exact (h (e.mp rfl)).elim
  · intro t p
    obtain ⟨b,e,_⟩ := t p
    cases b with
    | false => exact Or.inr (fun h => Bool.noConfusion (e.mpr h))
    | true => exact Or.inl (e.mp rfl)

-- @2650 若一一配对中的两个成员相配，一并删去后仍然配尽两边。|沿原关系限制论域。证明确保任取的一项各有对应者，无须先抽出整体函数。
theorem peel (m : Matching (Subtype F) (Subtype G)) (x : Subtype F) (y : Subtype G)
    (xy : m.relates x y) : Equinumerous (without F x.val) (without G y.val) := by
  let l := fun z : Subtype (without F x.val) => (⟨z.val,z.property.1⟩ : Subtype F)
  let r := fun z : Subtype (without G y.val) => (⟨z.val,z.property.1⟩ : Subtype G)
  refine ⟨⟨fun s t => m.relates (l s) (r t),?_,?_,?_,?_⟩⟩
  · intro s
    obtain ⟨t,h⟩ := m.hasRight (l s)
    have ne : t ≠ y := fun e => s.property.2
      (congrArg Subtype.val (m.uniqueLeft (e ▸ h) xy))
    exact ⟨⟨t.val,t.property,fun e => ne (Subtype.eq e)⟩,h⟩
  · intro t
    obtain ⟨s,h⟩ := m.hasLeft (r t)
    have ne : s ≠ x := fun e => t.property.2
      (congrArg Subtype.val (m.uniqueRight (e ▸ h) xy))
    exact ⟨⟨s.val,s.property,fun e => ne (Subtype.eq e)⟩,h⟩
  · exact fun e h => Subtype.eq (congrArg (fun a : Subtype G => a.val) (m.uniqueRight e h))
  · exact fun e h => Subtype.eq (congrArg (fun a : Subtype F => a.val) (m.uniqueLeft e h))

-- @2650 假定排中律。若 a 属于 F、b 属于 G，且 F 去掉 a 后与 G 去掉 b 后等势，则 F 与 G 等势。|在新的一对和旧的关系之间作析取。要说明没有落单的项，用一次局部分类。
theorem extendPair (em : EM) (fa : F a) (gb : G b)
    (h : Equinumerous (without F a) (without G b)) : Equinumerous F G := by
  obtain ⟨m⟩ := h
  let R := fun (x : Subtype F) (y : Subtype G) => (x.val = a ∧ y.val = b) ∨
    ∃ (s : x.val ≠ a) (t : y.val ≠ b), m.relates ⟨x.val,x.property,s⟩ ⟨y.val,y.property,t⟩
  refine ⟨⟨R,?_,?_,?_,?_⟩⟩
  · intro x
    rcases em (x.val = a) with e|s
    · exact ⟨⟨b,gb⟩,Or.inl ⟨e,rfl⟩⟩
    · obtain ⟨y,hy⟩ := m.hasRight ⟨x.val,x.property,s⟩
      exact ⟨⟨y.val,y.property.1⟩,Or.inr ⟨s,y.property.2,hy⟩⟩
  · intro y
    rcases em (y.val = b) with e|t
    · exact ⟨⟨a,fa⟩,Or.inl ⟨rfl,e⟩⟩
    · obtain ⟨x,hx⟩ := m.hasLeft ⟨y.val,y.property,t⟩
      exact ⟨⟨x.val,x.property.1⟩,Or.inr ⟨x.property.2,t,hx⟩⟩
  · intro x y z e f
    rcases e with ⟨s,t⟩ | ⟨s,t,r⟩ <;> rcases f with ⟨u,w⟩ | ⟨u,w,q⟩
    · exact Subtype.eq (t.trans w.symm)
    · exact (u s).elim
    · exact (s u).elim
    · exact Subtype.eq (congrArg (fun a : Subtype (without G b) => a.val) (m.uniqueRight r q))
  · intro x y z e f
    rcases e with ⟨s,t⟩ | ⟨s,t,r⟩ <;> rcases f with ⟨u,w⟩ | ⟨u,w,q⟩
    · exact Subtype.eq (s.trans u.symm)
    · exact (w t).elim
    · exact (t w).elim
    · exact Subtype.eq (congrArg (fun a : Subtype (without F a) => a.val) (m.uniqueLeft r q))

-- @2650 按删去一项来数，能同数完的类配尽的类也能按同样的步数数完。|到后继步才局部取得被删点的配偶。
theorem carry (h : numeral A n F) (e : Equinumerous F G) : numeral A n G := by
  induction n generalizing F G with
  | zero =>
    obtain ⟨m⟩ := e
    apply (zeroClass _).mpr
    intro b hb
    obtain ⟨x,_⟩ := m.hasLeft ⟨b,hb⟩
    exact (zeroClass _).mp h _ x.property
  | succ k ih =>
    obtain ⟨a,ha,t⟩ := h
    obtain ⟨m⟩ := e
    obtain ⟨y,p⟩ := m.hasRight ⟨a,ha⟩
    exact ⟨y.val,y.property,ih t (peel m _ _ p)⟩

-- @2650 在排中律下，若 F 和 G 都恰有 n 项，则二者等势。|零步配两个空类。后继步逐次把一对放回。
theorem compareSize (em : EM) (h : numeral A n F) (t : numeral A n G) :
    Equinumerous F G := by
  induction n generalizing F G with
  | zero =>
    exact ⟨⟨fun _ _ => False,fun x => ((zeroClass _).mp h _ x.property).elim,
      fun y => ((zeroClass _).mp t _ y.property).elim,fun e => e.elim,fun e => e.elim⟩⟩
  | succ k ih =>
    obtain ⟨a,ha,f⟩ := h
    obtain ⟨b,hb,g⟩ := t
    exact extendPair em ha hb (ih f g)

-- @2650 假定排中律。类 F 的基数是归纳数，当且仅当存在自然数 k 使 F 恰有 k 项。|用后裔定义把归纳条件换成存在一个步数，在有代表的类束上解读。
theorem numbered (em : EM) : InductiveNumber (numberExtension F) ↔ ∃ k, numeral A k F := by
  constructor
  · intro h
    obtain ⟨k,e⟩ := h (fun N => ∃ i, numeral A i = N) ⟨0,rfl⟩
      (by rintro _ ⟨i,rfl⟩; exact ⟨i+1,rfl⟩)
    exact ⟨k,e.symm ▸ (show numberExtension F F from equinumerousOfEqualNumberExtensions rfl)⟩
  · rintro ⟨k,c⟩
    have eq : numberExtension F = numeral A k := by
      funext G
      exact propext ⟨fun ⟨m⟩ => carry c ⟨m.reverse⟩,fun t => compareSize em t c⟩
    rw [eq]
    exact numeralInductive _ _

-- @2651 假定排中律。若 F 恰有 n+1 项且 a 属于 F，则 F 去掉 a 后恰有 n 项。|用换序删除，不需要预先给出全类向有限序数的函数。
theorem erase (em : EM) (h : numeral A (n+1) F) (fa : F a) :
    numeral A n (without F a) := by
  induction n generalizing F with
  | zero =>
    obtain ⟨b,_,t⟩ := h
    have eq : a = b := (em _).resolve_right (fun ne => (zeroClass _).mp t a ⟨fa,ne⟩)
    exact eq.symm ▸ t
  | succ k ih =>
    obtain ⟨b,fb,t⟩ := h
    rcases em (a = b) with rfl|ne
    · exact t
    · have sw : without (without F a) b = without (without F b) a := by
        funext x
        exact propext ⟨fun u => ⟨⟨u.1.1,u.2⟩,u.1.2⟩,fun u => ⟨⟨u.1.1,u.2⟩,u.1.2⟩⟩
      exact ⟨b,⟨fb,Ne.symm ne⟩,sw.symm ▸ ih t ⟨fa,ne⟩⟩

-- @2536 假定排中律。若 G 包含于 F，且 F、G 各有 n 项，则 F 也包含于 G。|给出一方的删点次序，在另一方照删。
theorem noRoom (em : EM) (s : Included G F) (f : numeral A n F) (g : numeral A n G) :
    Included F G := by
  induction n generalizing F G with
  | zero => exact fun x h => ((zeroClass _).mp f x h).elim
  | succ k ih =>
    obtain ⟨b,gb,t⟩ := g
    have sub : Included (without G b) (without F b) := fun x h => ⟨s x h.1,h.2⟩
    intro x h
    exact (em (x = b)).elim (fun e => e.symm ▸ gb)
      (fun ne => (ih sub (erase em f (s _ gb)) t x ⟨h,ne⟩).1)

-- @2536 在排中律下，若 F 可与它的某个真子类一一配尽，F 的基数就不是归纳数。|这一方向只列出排中律。由对子类的有限归纳得出矛盾。
theorem noFinite (em : EM) (r : Reflects F) : ¬ InductiveNumber (numberExtension F) := by
  intro h
  obtain ⟨k,c⟩ := (numbered em).mp h
  obtain ⟨G,s,p,m⟩ := r
  exact p (noRoom em s c (carry c m))

-- @2650 假定排中律。若 F 的基数不是归纳数，则任给自然数 n，F 中都有一个恰含 n 项的子类。|每次删去一个见证后剩余仍非归纳。量词只许一次给一个步数。
theorem finitePart (em : EM) (n : Nat) (h : ¬ InductiveNumber (numberExtension F)) :
    ∃ D, numeral A n D ∧ Included D F := by
  induction n generalizing F with
  | zero =>
    exact ⟨fun _ => False,(zeroClass _).mpr (fun _ h => h),fun _ h => h.elim⟩
  | succ k ih =>
    have has : ∃ a, F a := (em _).resolve_right fun miss =>
      h ((numbered em).mpr ⟨0,(zeroClass _).mpr fun a fa => miss ⟨a,fa⟩⟩)
    obtain ⟨a,fa⟩ := has
    have left : ¬ InductiveNumber (numberExtension (without F a)) := by
      intro p
      obtain ⟨j,t⟩ := (numbered em).mp p
      exact h ((numbered em).mpr ⟨j+1,a,fa,t⟩)
    obtain ⟨G,t,sub⟩ := ih left
    have e : without (plusPoint G a) a = G := by
      funext x
      exact propext ⟨fun u => u.1.resolve_right u.2,fun v => ⟨Or.inl v,(sub x v).2⟩⟩
    exact ⟨plusPoint G a,⟨a,Or.inr rfl,e.symm ▸ t⟩,
      fun x s => s.elim (fun v => (sub x v).1) (fun u => u.symm ▸ fa)⟩

-- @2651 假定排中律。若 F 至多有 b 项而 G 恰有 n 项，则并集至多有 b+n 项。|只约束并集中数得完的子类。给定项数的类可以跟先前的类重叠。
theorem unionCap (em : EM) {b : Nat} (f : AtMost F b) (g : numeral A n G) :
    AtMost (fun x => F x ∨ G x) (b+n) := by
  induction n generalizing G with
  | zero =>
    exact fun k H h sub => f k H h fun x hx =>
      (sub x hx).elim id (fun p => ((zeroClass _).mp g _ p).elim)
  | succ k ih =>
    obtain ⟨a,_,t⟩ := g
    have cap := ih t
    intro m H h sub
    have inc : Included (without H a) (fun x => F x ∨ without G a x) :=
      fun x hx => (sub x hx.1).elim Or.inl (fun p => Or.inr ⟨p,hx.2⟩)
    rcases em (H a) with ha|ha
    · cases m with
      | zero => exact Nat.zero_le _
      | succ j => exact Nat.succ_le_succ (cap _ _ (erase em h ha) inc)
    · exact Nat.le_succ_of_le (cap m H h fun x hx =>
        inc _ ⟨hx,fun eq => ha (eq ▸ hx)⟩)

-- @2652 假定排中律。若从零起每个第 i 号类都恰有 i+1 项，则任取前 n 类，它们的并至多有从 1 到 n 的和那么多项。|下标从零起。前零类的并为空。
theorem budget (em : EM) (D : Nat → A → Prop) (size : ∀ i, numeral A (i+1) (D i))
    (n : Nat) : AtMost (seenBefore D n) (total n) := by
  induction n with
  | zero =>
    intro k H t sub
    cases k with
    | zero => exact Nat.le_refl _
    | succ k =>
      obtain ⟨a,ha,_⟩ := t
      obtain ⟨_,lt,_⟩ := sub a ha
      exact (Nat.not_lt_zero _ lt).elim
  | succ n ih =>
    intro k H t sub
    apply unionCap em ih (size n) k H t
    intro x hx
    obtain ⟨i,lt,p⟩ := sub x hx
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l|rfl
    · exact .inl ⟨i,l,p⟩
    · exact .inr p

def First (P : Nat → Prop) (k i : Nat) :=
  k ≤ i ∧ P i ∧ ∀ j, k ≤ j → P j → i ≤ j

-- @2653 在排中律下，若有不小于 k 的合格位置，就有最小的一个不小于 k 的合格位置。|存在量词留在命题里。没有从一族存在证明中提取函数。
theorem earliest (em : EM) (P : Nat → Prop) (k : Nat) (h : ∃ i, k ≤ i ∧ P i) :
    ∃ i, First P k i := by
  obtain ⟨i,l,t⟩ := h
  induction i using Nat.strongInductionOn with
  | ind i ih =>
    rcases em (∃ j, j < i ∧ k ≤ j ∧ P j) with ⟨j,s,m,u⟩|no
    · exact ih j s m u
    · exact ⟨i,l,t,fun j m u => Nat.le_of_not_lt (fun s => no ⟨j,s,m,u⟩)⟩

-- @2653 假定排中律。若从零起编号的每个第 i 号类恰有 i+1 项，则任给 n，都有 n 至 total(n) 之间的一个编号 i（含两端），使某项在第 i 号类中首次出现。|不能指定恰在该上界出现。保留首次时刻的关系形式。
theorem byThen (em : EM) (D : Nat → A → Prop) (size : ∀ i, numeral A (i+1) (D i))
    (n : Nat) : ∃ i, n ≤ i ∧ i ≤ total n ∧ ∃ a, Fresh D i a := by
  have extra : ∃ x, D (total n) x ∧ ¬ seenBefore D n x := by
    refine (em _).resolve_right ?_
    intro no
    apply Nat.not_succ_le_self (total n)
    exact budget em D size n _ _ (size (total n)) fun x hx =>
      (em _).resolve_right (fun absent => no ⟨x,hx,absent⟩)
  obtain ⟨x,p,miss⟩ := extra
  obtain ⟨i,_,q,least⟩ := earliest em (fun i => D i x) 0 ⟨_,Nat.zero_le _,p⟩
  exact ⟨i,Nat.le_of_not_lt (fun lt => miss ⟨i,lt,q⟩),least _ (Nat.zero_le _) p,x,q,
    fun j lt hj => Nat.not_le_of_lt lt (least j (Nat.zero_le _) hj)⟩

/- 第 129 页。保留有新项的那些位置。 -/
def Stage (P : Nat → Prop) : Nat → Nat → Prop
  | 0, i => First P 0 i
  | k+1, i => ∃ j, Stage P k j ∧ First P (j+1) i

variable {P : Nat → Prop} {k i j : Nat}

-- @2654 在排中律下，若每个 n 都有不小于 n 的合格位置，则筛后每个位次 k 都能找到相应的原位置。|逐个证明有位置，未调用一般选取算子。
theorem stageExists (em : EM) (many : ∀ n, ∃ t, n ≤ t ∧ P t) (k : Nat) :
    ∃ i, Stage P k i := by
  induction k with
  | zero => exact earliest em P 0 (many _)
  | succ k ih =>
    obtain ⟨i,t⟩ := ih
    obtain ⟨j,r⟩ := earliest em P (i+1) (many _)
    exact ⟨j,i,t,r⟩

-- @2654 筛后的位置一定合格。|零和后继两种定位法都保留原谓词。
theorem qualifies (h : Stage P k i) : P i := by
  cases k with
  | zero => exact h.2.1
  | succ k =>
    obtain ⟨_,_,t⟩ := h
    exact t.2.1

-- @2654 同一筛后位次不可能有两个原位置。|只用最早的位置相互比较。
theorem oneIndex (s : Stage P k i) (t : Stage P k j) : i = j := by
  have tie {n a b} (h : First P n a) (q : First P n b) :=
    Nat.le_antisymm (h.2.2 _ q.1 q.2.1) (q.2.2 _ h.1 h.2.1)
  induction k generalizing i j with
  | zero => exact tie s t
  | succ k ih =>
    obtain ⟨a,f,r⟩ := s
    obtain ⟨b,g,q⟩ := t
    exact tie r ((ih f g).symm ▸ q)

-- @2654 筛后位次严格上升时，原位置也严格上升。|各位次从既有位置后一个数起找，因而跳过的只能是筛去的位置。
theorem stageLT (l : k < n) (s : Stage P k i) (t : Stage P n j) : i < j := by
  induction n generalizing j with
  | zero => exact (Nat.not_lt_zero _ l).elim
  | succ n ih =>
    obtain ⟨b,g,q⟩ := t
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with u|rfl
    · exact Nat.lt_trans (ih u g) q.1
    · exact (oneIndex g s) ▸ q.1

-- @2654 在排中律下，若每个自然数 n 都有不小于它的合格位置 t，则对每个合格的原位置 i，存在一个阶段 k 在筛后的列中取到 i。|在它以前若还有合格位置，就从最早那个位置向后推进。
theorem everyIndex (em : EM) (many : ∀ n, ∃ t, n ≤ t ∧ P t) (p : P i) :
    ∃ k, Stage P k i := by
  have bound (n : Nat) (l : n ≤ i) :
      (∃ k, Stage P k i) ∨ ∃ j, Stage P n j ∧ n ≤ j ∧ j ≤ i := by
    induction n with
    | zero =>
      obtain ⟨j,h⟩ := earliest em _ 0 (many 0)
      exact Or.inr ⟨j,h,h.1,h.2.2 i l p⟩
    | succ n ih =>
      rcases ih (Nat.le_of_succ_le l) with done|⟨j,h,u,v⟩
      · exact Or.inl done
      · rcases Nat.lt_or_eq_of_le v with lt|rfl
        · obtain ⟨k,q⟩ := earliest em _ (j+1) (many _)
          exact Or.inr ⟨k,⟨j,h,q⟩,Nat.le_trans (Nat.succ_le_succ u) q.1,q.2.2 i lt p⟩
        · exact Or.inl ⟨_,h⟩
  rcases bound i (Nat.le_refl _) with done|⟨j,h,u,v⟩
  · exact done
  · exact ⟨i,Nat.le_antisymm v u ▸ h⟩

def Moves (f : Nat → A) (x y : A) :=
  (∃ n, x = f n ∧ y = f (n+1)) ∨ ((∀ n, x ≠ f n) ∧ x = y)

-- @2537 在排中律下，若序列 f 各项都属于 F 且两两相异，则 F 与删掉 f(0) 以后的类等势。|列上的项各进一位，列外原位配对。关系定义无需把列中各项反查成下标函数。
theorem shift (em : EM) (f : Nat → A) (mem : ∀ n, F (f n)) (inj : Inj f) :
    Equinumerous F (without F (f 0)) := by
  refine ⟨⟨fun x y => Moves f x.val y.val,?_,?_,?_,?_⟩⟩
  · intro x
    rcases em (∃ n, x.val = f n) with ⟨n,e⟩|no
    · exact ⟨⟨_,mem (n+1),fun t => Nat.succ_ne_zero n (inj t)⟩,Or.inl ⟨n,e,rfl⟩⟩
    · exact ⟨⟨_,x.property,fun t => no ⟨0,t⟩⟩,Or.inr ⟨fun n t => no ⟨n,t⟩,rfl⟩⟩
  · intro y
    rcases em (∃ n, y.val = f n) with ⟨n,e⟩|no
    · cases n with
      | zero => exact (y.property.2 e).elim
      | succ n => exact ⟨⟨_,mem n⟩,Or.inl ⟨n,rfl,e⟩⟩
    · exact ⟨⟨_,y.property.1⟩,Or.inr ⟨fun n t => no ⟨n,t⟩,rfl⟩⟩
  · intro x y z l r
    rcases l with ⟨m,a,b⟩|⟨c,e⟩ <;> rcases r with ⟨k,g,h⟩|⟨d,t⟩
    · have eq := inj (a.symm.trans g)
      exact Subtype.eq (b.trans ((congrArg (fun n => f (n+1)) eq).trans h.symm))
    · exact (d m a).elim
    · exact (c k g).elim
    · exact Subtype.eq (e.symm.trans t)
  · intro x y z l r
    rcases l with ⟨m,a,b⟩|⟨c,e⟩ <;> rcases r with ⟨k,g,h⟩|⟨d,t⟩
    · have eq := Nat.succ.inj (inj (b.symm.trans h))
      exact Subtype.eq (a.trans ((congrArg f eq).trans g.symm))
    · exact (d (m+1) (t.trans b)).elim
    · exact (c (k+1) (e.trans h)).elim
    · exact Subtype.eq (e.trans t.symm)

-- @2654 假定排中律，且域 A 的所有子类所成的域上，每个以自然数为指标的逐项非空族都可同时选取。若 F 的基数不是归纳数，则有一列 F 的子类，第 i 号恰有 i+1 项。|这条定理的选择前提只作用于子类族，尚未取出其中的成员。
theorem blocks (em : EM) (classes : Multiplicative Nat (A → Prop))
    (h : ¬ InductiveNumber (numberExtension F)) :
    ∃ D : Nat → A → Prop, ∀ i, numeral A (i+1) (D i) ∧ Included (D i) F :=
  classes (fun i D => numeral A (i+1) D ∧ Included D F)
    (fun i => finitePart em (i+1) h)

def NewAt (D : Nat → A → Prop) (k : Nat) (x : A) :=
  ∃ i, Stage (fun j => ∃ y, Fresh D j y) k i ∧ Fresh D i x

-- @2654 假定排中律。若从零编号的第 i 号类都恰有 i+1 项，依次筛出有新项的各类并各自只取新项，则所得类列每项非空，且两两不交。|从首次出现的定义得到互斥，尚未取代表。
theorem newGroups (em : EM) (D : Nat → A → Prop) (size : ∀ i, numeral A (i+1) (D i)) :
    (∀ k, ∃ x, NewAt D k x) ∧ Apart (NewAt D) := by
  constructor
  · intro k
    have many (n : Nat) : ∃ i, n ≤ i ∧ ∃ x, Fresh D i x := by
      obtain ⟨i,l,_,t⟩ := byThen em D size n
      exact ⟨i,l,t⟩
    obtain ⟨i,s⟩ := stageExists em many k
    obtain ⟨x,t⟩ := qualifies s
    exact ⟨x,i,s,t⟩
  · rintro k n x ⟨i,s,u⟩ ⟨j,t,v⟩
    have eq := freshDisjoint D _ _ _ u v
    rcases Nat.lt_trichotomy k n with l|e|l
    · exact (Nat.ne_of_lt (stageLT l s t) eq).elim
    · exact e
    · exact (Nat.ne_of_lt (stageLT l t s) eq.symm).elim

-- @2654 假定排中律且 A 上任意按自然数编号的逐项非空类族都能同时选取。若有一列 F 的子类，从零起每个第 i 号子类恰有 i+1 项，则存在从自然数到 A 的单射，所取各值都在 F 内。|这次的选择只作用于对象。所给子类要全都位于原类之内。
theorem points (em : EM) (members : Multiplicative Nat A) (D : Nat → A → Prop)
    (h : ∀ i, numeral A (i+1) (D i) ∧ Included (D i) F) :
    ∃ f : Nat → A, (∀ n, F (f n)) ∧ Inj f := by
  obtain ⟨all,apart⟩ := newGroups em D fun i => (h i).1
  obtain ⟨f,p⟩ := members (NewAt D) all
  refine ⟨f,?_,?_⟩
  · intro n
    obtain ⟨i,_,t⟩ := p n
    exact (h i).2 _ t.1
  · exact fun i j e => apart i j _ (p i) (e.symm ▸ p j)

-- @2654 在排中律和两项明列的可数选择条件下，类同某真部分配尽恰好等价于它的数非归纳。|选择只用于反向。沿罗素第 127–130 页选子类、筛去无新项者、选成员。内核无隐用的选择公理。
theorem twice (em : EM) (classes : Multiplicative Nat (A → Prop))
    (members : Multiplicative Nat A) :
    Reflects F ↔ ¬ InductiveNumber (numberExtension F) := by
  refine ⟨noFinite em,?_⟩
  intro h
  obtain ⟨D,t⟩ := blocks em classes h
  obtain ⟨f,p,i⟩ := points em members D t
  exact ⟨without F (f 0),fun _ k => k.1,fun s => (s _ (p 0)).2 rfl,shift em f p i⟩

-- @2650 假定排中律。若 F 恰有 n 项，F 中任一有确定有限项数的子类都至多有 n 项。|从空类的界开始使用并集上界。
theorem bounded (em : EM) (h : numeral A n F) : AtMost F n := by
  have empty : AtMost (fun _ : A => False) 0 := by
    intro k D h sub
    cases k with
    | zero => exact Nat.le_refl _
    | succ k =>
      obtain ⟨a,p,_⟩ := h
      exact (sub _ p).elim
  intro k G g inc
  exact Nat.zero_add n ▸ unionCap em empty h k G g (fun x hx => Or.inr (inc x hx))

-- @2650 假定排中律。若同一个类 F 恰有 n 项又恰有 k 项，则 n=k。|这使不同步数对应的子类族互斥。对无代表的数束不能援引。
theorem sizeUnique (em : EM) (h : numeral A n F) (g : numeral A k F) : n = k :=
  Nat.le_antisymm (bounded em g _ _ h (fun _ => id)) (bounded em h _ _ g (fun _ => id))

def Family (F : A → Prop) (n : Nat) (D : A → Prop) := numeral A n D ∧ Included D F

-- @2650 在排中律下，若 F 的基数不是归纳数，则以 F 的子类为成员的所有类族所成的域与它的某个真子类等势。|每个步数指向一个子类族，零对应只收空类的族。这里只给了排中律。
theorem higher (em : EM) (h : ¬ InductiveNumber (numberExtension F)) :
    Reflects (fun C : (A → Prop) → Prop => ∀ D, C D → Included D F) := by
  let P := fun C : (A → Prop) → Prop => ∀ D, C D → Included D F
  have mem (n) : P (Family F n) := fun _ s => s.2
  have j : Inj (Family F) := by
    intro i k e
    obtain ⟨D,d⟩ := finitePart em i h
    have d' : Family F k D := e ▸ (show Family F i D from d)
    exact sizeUnique em d.1 d'.1
  exact ⟨without P (Family F 0),fun _ t => t.1,fun u => (u _ (mem 0)).2 rfl,
    shift em _ mem j⟩

-- @2654 假定排中律，且域 A 的子类所成的域上每个以自然数为指标的逐项非空族都能同时选取。若 F 的基数不是归纳数，则 F 的所有子类所成的类与它的某个真子类等势。|各子类大小互异即足够，尚未使用新项的互斥性。
theorem middle (em : EM) (classes : Multiplicative Nat (A → Prop))
    (h : ¬ InductiveNumber (numberExtension F)) :
    Reflects (fun D => Included D F) := by
  obtain ⟨D,t⟩ := blocks em classes h
  let P := fun G => Included G F
  have mem (n) : P (D n) := (t n).2
  have j : Inj D := fun i k e => Nat.succ.inj
    (sizeUnique em (t i).1 (show numeral A (k+1) (D i) from e.symm ▸ (t k).1))
  exact ⟨without P (D 0),fun _ s => s.1,fun u => (u _ (mem 0)).2 rfl,
    shift em _ mem j⟩

/- 第 127 页「含有 ℵ₀ 项的子类」。沿用一一关系表示，无须提取序列函数。 -/
structure Listed (F : A → Prop) (T : Nat → A → Prop) : Prop where
  live : ∀ n, ∃ x, T n x
  inside : ∀ n x, T n x → F x
  single : ∀ n x y, T n x → T n y → x = y
  apart : Apart T

def Chain (R : A → A → Prop) (z : A) : Nat → A → Prop
  | 0, x => z = x
  | k+1, x => ∃ y, Chain R z k y ∧ R y x

-- @2537 假定排中律。若 F 和它的某一真子类等势，则有一个按自然数列举的关系，使各位置恰有一个 F 的成员且不同位置的成员互异。|见证只作关系，未借选择把整条关系强制转成函数。
theorem extract (em : EM) (r : Reflects F) : ∃ T, Listed F T := by
  obtain ⟨G,sub,proper,⟨m⟩⟩ := r
  have lost : ∃ z, F z ∧ ¬ G z :=
    (em _).resolve_right fun no => proper fun x h =>
      (em _).resolve_right (fun u => no ⟨x,h,u⟩)
  obtain ⟨z,fz,gz⟩ := lost
  let R := fun x y => ∃ (s : F x) (t : G y), m.relates ⟨x,s⟩ ⟨y,t⟩
  have inside (n x) (p : Chain R z n x) : F x := by
    cases n with
    | zero => exact (show z = x from p) ▸ fz
    | succ n =>
      obtain ⟨_,_,_,g,_⟩ := p
      exact sub x g
  refine ⟨Chain R z,?_,inside,?_,?_⟩
  · intro n
    induction n with
    | zero => exact ⟨z,rfl⟩
    | succ n ih =>
      obtain ⟨x,hx⟩ := ih
      obtain ⟨y,t⟩ := m.hasRight ⟨x,inside n x hx⟩
      exact ⟨y.val,x,hx,inside n x hx,y.property,t⟩
  · intro n x y s t
    induction n generalizing x y with
    | zero => exact (show z = x from s).symm.trans t
    | succ n ih =>
      obtain ⟨a,u,_,_,p⟩ := s
      obtain ⟨b,v,_,_,q⟩ := t
      cases ih a b u v
      exact congrArg (fun z : Subtype G => z.val) (m.uniqueRight p q)
  · intro n k x s t
    induction n generalizing k x with
    | zero =>
      cases k with
      | zero => rfl
      | succ k =>
        obtain ⟨_,_,_,g,_⟩ := t
        exact (gz ((show z = x from s).symm ▸ g)).elim
    | succ n ih =>
      obtain ⟨a,u,_,g,p⟩ := s
      cases k with
      | zero => exact (gz ((show z = x from t).symm ▸ g)).elim
      | succ k =>
        obtain ⟨b,v,_,_,q⟩ := t
        have e : a = b := congrArg (fun t : Subtype F => t.val) (m.uniqueLeft p q)
        exact congrArg Nat.succ (ih k _ u (e.symm ▸ v))

-- @2537 在排中律下，类 F 同自身某个真子类等势，当且仅当有一个按自然数列举的关系，每个位置恰列一个 F 的成员，不同位置列出的成员互异。|两边均用一一关系，不把函数抽取藏入等价式。为辨别列内列外明列排中律。
theorem relationTest (em : EM) : Reflects F ↔ ∃ T, Listed F T := by
  refine ⟨extract em,?_⟩
  rintro ⟨T,h⟩
  obtain ⟨a,t⟩ := h.live 0
  let S := fun x y => (∃ n, T n x ∧ T (n+1) y) ∨ ((∀ n, ¬ T n x) ∧ x = y)
  refine ⟨without F a,fun _ q => q.1,fun sub => (sub _ (h.inside 0 _ t)).2 rfl,
    ⟨⟨fun x y => S x.val y.val,?_,?_,?_,?_⟩⟩⟩
  · intro x
    rcases em (∃ n, T n x.val) with ⟨n,g⟩|no
    · obtain ⟨y,p⟩ := h.live (n+1)
      have ne : y ≠ a := fun e => Nat.succ_ne_zero n (h.apart _ _ _ p (e.symm ▸ t))
      exact ⟨⟨y,h.inside _ _ p,ne⟩,Or.inl ⟨n,g,p⟩⟩
    · exact ⟨⟨_,x.property,fun e => no ⟨0,e.symm ▸ t⟩⟩,
        Or.inr ⟨fun n g => no ⟨n,g⟩,rfl⟩⟩
  · intro y
    rcases em (∃ n, T n y.val) with ⟨n,g⟩|no
    · cases n with
      | zero => exact (y.property.2 (h.single _ _ _ g t)).elim
      | succ n =>
        obtain ⟨x,p⟩ := h.live n
        exact ⟨⟨x,h.inside _ _ p⟩,Or.inl ⟨n,p,g⟩⟩
    · exact ⟨⟨_,y.property.1⟩,Or.inr ⟨fun n g => no ⟨n,g⟩,rfl⟩⟩
  · intro x y z l r
    rcases l with ⟨m,p,q⟩|⟨c,e⟩ <;> rcases r with ⟨k,g,u⟩|⟨d,w⟩
    · cases h.apart _ _ _ p g
      exact Subtype.eq (h.single _ _ _ q u)
    · exact (d m p).elim
    · exact (c k g).elim
    · exact Subtype.eq (e.symm.trans w)
  · intro x y z l r
    rcases l with ⟨m,p,q⟩|⟨c,e⟩ <;> rcases r with ⟨k,g,u⟩|⟨d,w⟩
    · cases Nat.succ.inj (h.apart _ _ _ q u)
      exact Subtype.eq (h.single _ _ _ p g)
    · exact (d _ (w.symm ▸ q)).elim
    · exact (c _ (e.symm ▸ u)).elim
    · exact Subtype.eq (e.trans w.symm)

/- 第 126–127 页。一双袜子的两只只作为一对给出。此处在原对象上计数，
   因而要求各双互斥。若先附上双号，此条件便自动成立。 -/
def Flag (R : A → Nat → Prop) (x : A) (i : Nat) (b : Bool) :=
  b = true ↔ R x i

def code (i : Nat) : Bool → Nat
  | true => 2*i
  | false => 2*i+1

-- @2646 每个自然数都记着某一双及这双中的一个位置。|偶数在先，奇数随后。尚未把袜子安排进位置。
theorem allCodes (n : Nat) : ∃ i b, code i b = n := by
  induction n with
  | zero => exact ⟨0,true,rfl⟩
  | succ n ih =>
    obtain ⟨i,b,rfl⟩ := ih
    cases b with
    | true => exact ⟨i,false,rfl⟩
    | false => exact ⟨i+1,true,Nat.mul_succ _ _⟩

-- @2646 先后两个位置及双号由总编号唯一确定。|本步只对自然数作消去。
theorem uniqueCode {i k : Nat} {b c : Bool} (e : code i b = code k c) :
    i=k ∧ b=c := by
  have bound (j) (d : Bool) : 2*j ≤ code j d ∧ code j d < 2*(j+1) := by
    rw [Nat.mul_succ]
    cases d with
    | true => exact ⟨Nat.le_refl _,Nat.lt_succ_of_le (Nat.le_succ _)⟩
    | false => exact ⟨Nat.le_succ _,Nat.lt_succ_self _⟩
  have earlier {j l} (d q) (h : j < l) : code j d < code l q :=
    Nat.lt_of_lt_of_le (bound j d).2
      (Nat.le_trans (Nat.mul_le_mul_left 2 h) (bound l q).1)
  rcases Nat.lt_trichotomy i k with lt|rfl|gt
  · exact (Nat.ne_of_lt (earlier b c lt) e).elim
  · refine ⟨rfl,?_⟩
    cases b <;> cases c
    · rfl
    · exact (Nat.succ_ne_self _ e).elim
    · exact (Nat.succ_ne_self _ e.symm).elim
    · rfl
  · exact (Nat.ne_of_lt (earlier c b gt) e.symm).elim

variable {D : Nat → A → Prop} {R : A → Nat → Prop}

-- @2646 给定选择关系后，同双中占同一位置的袜子相同。|选中者的唯一性靠关系，余者的唯一性另靠每双恰有两项。
theorem onePlace (pair : Two (D i)) (rep : Represents D R)
    {x y : A} (fx : D i x) (fy : D i y) (same : R x i ↔ R y i) : x = y := by
  obtain ⟨z,t⟩ := rep.1 i
  have fz := rep.2.1 _ _ t
  obtain ⟨s,u,_,h⟩ := pair
  rcases (h _).mp fx with rfl|rfl <;> rcases (h _).mp fy with rfl|rfl
  · rfl
  · rcases (h _).mp fz with rfl|rfl
    · exact rep.2.2 _ _ _ t (same.mp t)
    · exact rep.2.2 _ _ _ (same.mpr t) t
  · rcases (h _).mp fz with rfl|rfl
    · exact rep.2.2 _ _ _ (same.mpr t) t
    · exact rep.2.2 _ _ _ t (same.mp t)
  · rfl

-- @2646 有代表关系时每双两个位置都有袜子。|从未选中的另一只取得局部见证，无需把各双另一只组成一个选择函数。
theorem occupied (pair : Two (D i)) (rep : Represents D R) (b : Bool) :
    ∃ x, D i x ∧ Flag R x i b := by
  obtain ⟨z,t⟩ := rep.1 i
  have fz := rep.2.1 _ _ t
  cases b with
  | true => exact ⟨z,fz,fun _ => t,fun _ => rfl⟩
  | false =>
    obtain ⟨s,u,ne,h⟩ := pair
    rcases (h _).mp fz with rfl|rfl
    · exact ⟨u,(h _).mpr (.inr rfl),fun e => Bool.noConfusion e,
        fun r => (ne (rep.2.2 _ _ _ t r)).elim⟩
    · exact ⟨s,(h _).mpr (.inl rfl),fun e => Bool.noConfusion e,
        fun r => (ne (rep.2.2 _ _ _ r t)).elim⟩

def Row (D : Nat → A → Prop) (R : A → Nat → Prop) (n : Nat) (x : A) := ∃ i, D i x ∧
    ∃ b, code i b = n ∧ Flag R x i b

def Counted (D : Nat → A → Prop) (T : Nat → A → Prop) :=
  Listed (fun x => ∃ i, D i x) T ∧ ∀ i x, D i x → ∃ n, T n x

-- @2646 假定排中律。各双恰有两只且各双分离，R 在每双中指定一只。将第 i 双选中的排在 2i，另一只排在 2i+1，就按自然数逐只列尽了这些袜子且无重复。|到证明每只恰好在某一处时，明列排中律。双号从零起。
theorem countSocks (em : EM) (pairs : ∀ i, Two (D i)) (ap : Apart D)
    (rep : Represents D R) : Counted D (Row D R) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro n
    obtain ⟨i,b,t⟩ := allCodes n
    obtain ⟨x,h,f⟩ := occupied (pairs i) rep b
    exact ⟨x,i,h,b,t,f⟩
  · exact fun _ _ ⟨i,h,_⟩ => ⟨i,h⟩
  · rintro n x y ⟨i,h,b,e,t⟩ ⟨k,g,c,r,u⟩
    obtain ⟨rfl,rfl⟩ := uniqueCode (e.trans r.symm)
    exact onePlace (pairs _) rep h g (Iff.trans (Iff.symm t) u)
  · rintro n k x ⟨i,h,b,e,t⟩ ⟨j,g,c,r,u⟩
    cases ap _ _ _ h g
    have eq : b = c := by
      have a : b = true ↔ c = true := Iff.trans t (Iff.symm u)
      cases b <;> cases c
      · rfl
      · exact Bool.noConfusion (a.mpr rfl)
      · exact Bool.noConfusion (a.mp rfl)
      · rfl
    exact e.symm.trans ((congrArg (code i) eq).trans r)
  · intro i x h
    obtain ⟨b,t,_⟩ := truthRelation.mp em (R x i)
    exact ⟨_,i,h,b,rfl,t⟩

def EarlierMember (D : Nat → A → Prop) (T : Nat → A → Prop) (x : A) (i : Nat) :=
  D i x ∧ ∃ n, T n x ∧ ∀ m y, T m y → D i y → n ≤ m

-- @2646 反过来，有全体袜子的一一编号，每双中编号较小者给出选择关系。|局部比较两个编号即可，既不用排中律也不要求双与双分离。
theorem selectSocks (pairs : ∀ i, Two (D i)) {T : Nat → A → Prop} (t : Counted D T) :
    Represents D (EarlierMember D T) := by
  refine ⟨?_,fun _ _ h => h.1,?_⟩
  · intro i
    obtain ⟨a,b,_,p⟩ := pairs i
    have fa := (p a).mpr (.inl rfl)
    have fb := (p b).mpr (.inr rfl)
    obtain ⟨m,r⟩ := t.2 _ _ fa
    obtain ⟨n,s⟩ := t.2 _ _ fb
    have low {k} (l : k ≤ m) (u : k ≤ n) (j y) (v : T j y) (g : D i y) : k ≤ j := by
      rcases (p y).mp g with rfl|rfl
      · exact t.1.apart _ _ _ r v ▸ l
      · exact t.1.apart _ _ _ s v ▸ u
    rcases Nat.le_total m n with l|l
    · exact ⟨a,fa,m,r,low (Nat.le_refl _) l⟩
    · exact ⟨b,fb,n,s,low l (Nat.le_refl _)⟩
  · rintro x y i ⟨f,m,s,u⟩ ⟨g,n,r,v⟩
    have e := Nat.le_antisymm (u n _ r g) (v m _ s f)
    exact t.1.single _ _ _ s (e.symm ▸ r)

-- @2646 在排中律下，给定可列多双互不相交的袜子，存在逐双的选择关系恰当存在逐只的一一编号关系。|定理比较两种存在要求。未先假设其中任何一个存在。
theorem socks (em : EM) (pairs : ∀ i, Two (D i)) (ap : Apart D) :
    (∃ R, Represents D R) ↔ ∃ T, Counted D T :=
  ⟨fun ⟨_,r⟩ => ⟨_,countSocks em pairs ap r⟩,
    fun ⟨_,t⟩ => ⟨_,selectSocks pairs t⟩⟩

def AllMaps (f : Nat → Nat) (y : Nat) := ∀ n, ∃ x, iter f n x = y

-- @2508 起点不低于 k，且从 k 起每次至少加一，则任一这类起点迭代 n 次的结果都不小于起点加 n。|单射和漏项本身不给这个下界。
theorem rises (f : Nat → Nat) (h : ∀ x, k ≤ x → x+1 ≤ f x) (n x : Nat)
    (l : k ≤ x) : x+n ≤ iter f n x := by
  induction n generalizing x with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have u := h x l
    have t := ih (f x) (Nat.le_trans (Nat.le_succ_of_le l) u)
    have e : x+(n+1) = x+1+n := (Nat.succ_add x n).symm
    exact e.symm ▸ Nat.le_trans (Nat.add_le_add_right u n) t

-- @2508 加一生成的每层地图里，没有共同的一项。|取比拟保留的数还深一层即可。每层单独都非空。
theorem successorMisses (y : Nat) : ¬ AllMaps Nat.succ y := by
  intro h
  obtain ⟨x,t⟩ := h (y+1)
  have s := rises Nat.succ (k:=0) (fun _ _ => Nat.le_refl _) (y+1) x (Nat.zero_le _)
  exact Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_add_left _ _) (t ▸ s))

-- @2508 对每个自然数 y，无论把加倍映射迭代多少次都能找到某个输入使结果为 y，当且仅当 y 是零。|罗伊斯说的是给定投影下的极限点。这里谈自然数上的交集，没有给它设距离。
theorem doubleKeeps (y : Nat) : AllMaps (fun x => 2*x) y ↔ y = 0 := by
  have z (n) : iter (fun x => 2*x) n 0 = 0 := by
    induction n with
    | zero => rfl
    | succ _ ih => exact ih
  constructor
  · intro h
    obtain ⟨x,t⟩ := h (y+1)
    cases x with
    | zero => exact t.symm.trans (z _)
    | succ x =>
      have inc (u) (pos : 1 ≤ u) : u+1 ≤ 2*u := by
        rw [Nat.two_mul]
        exact Nat.add_le_add_left pos _
      have s := rises _ inc (y+1) _ (Nat.succ_le_succ (Nat.zero_le x))
      exact (Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_add_left _ _) (t ▸ s))).elim
  · rintro rfl n
    exact ⟨0,z n⟩

/- 第十三章。无穷公理只要求逐个有代表。 -/
def Infinity (A : Type u) :=
  ∀ N : Bundle A, InductiveNumber N → ∃ F, N F

-- @2706 任一归纳束都由某个自然数步数给出。|第 131 页。以外部步数说明归纳数的范围，尚不保证不同步数给不同的束。
theorem steps {N : Bundle A} (h : InductiveNumber N) : ∃ k, numeral A k = N :=
  h (fun N => ∃ i, numeral A i = N) ⟨0,rfl⟩
    (by rintro _ ⟨i,rfl⟩; exact ⟨i+1,rfl⟩)

-- @2706 每一归纳束有代表，恰当固定个体域能满足每一项有限的计数要求。|第 131 页无穷公理的两种量词写法。并未把各个代表收成一个函数。
theorem allSizes : Infinity A ↔ ∀ k, ∃ F, numeral A k F := by
  refine ⟨fun h k => h _ (numeralInductive A k),?_⟩
  intro h N p
  obtain ⟨k,rfl⟩ := steps p
  exact h k

-- @2706 假定排中律，则无穷公理在域 A 上成立，当且仅当全体个体的基数不是归纳数。|第 131 页。由逐个有代表排除全域的任何有限上界，反向用第 127 页的逐个子类，不调用两次选择。
theorem world (em : EM) : Infinity A ↔ ¬ InductiveNumber (numberExtension (fun _ : A => True)) := by
  rw [allSizes]
  constructor
  · intro all h
    obtain ⟨k,u⟩ := (numbered em).mp h
    obtain ⟨F,f⟩ := all (k+1)
    exact Nat.not_succ_le_self _ (bounded em u _ F f (fun _ _ => trivial))
  intro h k
  obtain ⟨F,f,_⟩ := finitePart em k h
  exact ⟨F,f⟩

-- @2706 在排中律下，无穷公理成立，当且仅当域上的每个归纳数都与它的后继不同。|第 132 页。一旦有代表，步数唯一便排除自后继。
theorem practical (em : EM) : Infinity A ↔ Practical A := by
  constructor
  · intro h N p e
    obtain ⟨k,rfl⟩ := steps p
    obtain ⟨F,f⟩ := allSizes.mp h k
    have t : numeral A (k+1) F := Eq.mpr (congrFun e F) f
    exact Nat.succ_ne_self k (sizeUnique em t f)
  exact fun h _ p => witness em h p

-- @2656 在排中律下，每个归纳数束都有代表类，当且仅当自然数 n 取到的第 n 号数束两两不同。|第 131–132 页。比较发生在束上，排出来的一列没有直接选取一列个体。
theorem distinct (em : EM) : Infinity A ↔ Inj (numeral A) := by
  constructor
  · intro h n k e
    obtain ⟨F,f⟩ := allSizes.mp h n
    exact sizeUnique em f (show numeral A k F from e ▸ f)
  intro i
  apply (practical em).mpr
  intro N p e
  obtain ⟨k,rfl⟩ := steps p
  exact Nat.succ_ne_self k (i (x:=k+1) (y:=k) e)

-- @2656 假定排中律。无穷公理在域 A 上成立，当且仅当归纳数束的后继满足消去律。|第 131 页。反向须用零的代表排除零作后继。单有一般函数的可消去性并不够。
theorem cancel (em : EM) : Infinity A ↔ CancelLaw A := by
  constructor
  · intro h N M p q e
    obtain ⟨k,rfl⟩ := steps p
    obtain ⟨j,rfl⟩ := steps q
    exact congrArg (numeral A) (Nat.succ.inj ((distinct em).mp h (x:=k+1) (y:=j+1) e))
  intro law
  apply (practical em).mpr
  intro N p
  obtain ⟨k,rfl⟩ := steps p
  clear p
  induction k with
  | zero =>
    intro e
    have t : increment (numeral A 0) (fun _ => False) :=
      Eq.mpr (congrFun e _) ((zeroClass _).mpr fun _ => id)
    obtain ⟨_,h,_⟩ := t
    exact h
  | succ k ih =>
    exact fun e => ih (law _ _ (numeralInductive _ (k+1)) (numeralInductive _ k) e)

-- @2706 假定排中律。若 F 含 n+1 项，删去它的任一成员都得到 F 的 n 项子类，不同成员所对应的删后子类彼此不同。|第 131 页。删去者在所给类内。n 为零时这种删法只有一种结果。
theorem omissions (em : EM) (f : numeral A (n+1) F) :
    (∀ x : Subtype F, Family F n (without F x.1)) ∧
    Inj (fun x : Subtype F => without F x.1) := by
  refine ⟨fun x => ⟨erase em f x.2, fun _ t => t.1⟩,?_⟩
  intro a b h
  apply Subtype.eq
  refine (em _).resolve_right ?_
  intro ne
  have t : without F b.1 a.1 := ⟨a.2,ne⟩
  exact (Eq.mpr (congrFun h a.1) t : without F a.1 a.1).2 rfl

-- @2706 若排中律和域 A 上的无穷公理成立，则对任意自然数 n，能找到两个不同的 n 项子类，当且仅当 n 不为零。|第 131 页的 many 对零例外。零只收空类。
theorem many (em : EM) (h : Infinity A) (n : Nat) :
    (∃ F G, numeral A n F ∧ numeral A n G ∧ F ≠ G) ↔ n ≠ 0 := by
  constructor
  · rintro ⟨F,G,f,g,d⟩ rfl
    exact d (funext fun x => propext ⟨fun p => ((zeroClass F).mp f x p).elim,
      fun p => ((zeroClass G).mp g x p).elim⟩)
  intro ne
  cases n with
  | zero => exact False.elim (ne rfl)
  | succ k =>
    obtain ⟨F,f⟩ := allSizes.mp h (k+1+1)
    have c := f
    obtain ⟨a,fa,b,hb,_⟩ := f
    obtain ⟨m,i⟩ := omissions em c
    exact ⟨_,_,(m ⟨a,fa⟩).1,(m ⟨b,hb.1⟩).1,fun eq =>
      hb.2 (congrArg Subtype.val (i eq)).symm⟩

/- 第十三章。实际构造每一层的有限枚举。把第 133 页的数值与类型逐层对应。 -/
open PhilosophyLean.Russell.Book.Conclusion
variable {m : Nat}

def separate (i : Fin (m+m)) : Bool × Fin m :=
  if h : i.val < m then (true,⟨i.val,h⟩)
  else (false,⟨i.val - m,Nat.sub_lt_left_of_lt_add (Nat.le_of_not_gt h) i.isLt⟩)
def put (m : Nat) : Bool × Fin m → Fin (m+m)
  | (true,i) => ⟨i.val,Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
  | (false,i) => ⟨m+i.val,Nat.add_lt_add_left i.isLt _⟩

-- @2886 任取 2m 个位置中的 i，先拆成所属半段及段内位置，再按 put 的规则合回，所得位置就是 i。|第 133 页的计数。第二段先扣除第一段的长度。
theorem back (i : Fin (m+m)) : put m (separate i) = i := by
  unfold separate
  rcases Nat.lt_or_ge i.val m with h|h'
  · rw [dif_pos h]
    exact Fin.ext rfl
  · have h := Nat.not_lt_of_ge h'
    rw [dif_neg h]
    apply Fin.ext
    exact (Nat.add_comm _ _).trans (Nat.sub_add_cancel (Nat.le_of_not_gt h))

-- @2886 给一段和段内位置，能精确还原它们。|即使段长为零也成立，此时没有可输入的位置。
theorem forth (p : Bool × Fin m) : separate (put m p) = p := by
  rcases p with ⟨b,i⟩
  cases b
  · have h := Nat.not_lt_of_ge (Nat.le_add_right m i.val)
    simp only [separate,put,dif_neg h]
    exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel_left _ _))
  · simp only [separate,put,dif_pos i.isLt]

-- @2886 双倍长度的编号可以配给一个真假位及一个原编号。|不需要从有限域上的关系中抽出逆函数。
theorem double (m : Nat) : Same (Fin (m+m)) (Bool × Fin m) :=
  ⟨separate,fun i j e => (back i).symm.trans ((congrArg (put m) e).trans (back j)),
    fun p => ⟨put m p,forth p⟩⟩

def head (p : Bool × (Fin n → Prop)) : Fin (n+1) → Prop :=
  Fin.cases (p.1 = true) p.2

-- @2886 在排中律下，对任意自然数 n，大小为 2 的 n 次方的编号域与 n 个位置上的所有子类之间存在双射。|第 133 页。每添一个位置，把编号分为收它与不收它两段。只对给定子类逐步用排中律。
theorem finitePower (em : EM) (n : Nat) : Same (Fin (2^n)) (Fin n → Prop) := by
  induction n with
  | zero =>
    refine ⟨fun _ _ => False,?_,fun p => ⟨⟨0,Nat.zero_lt_succ _⟩,funext fun i => Fin.elim0 i⟩⟩
    intro i j _
    exact Fin.ext ((Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)).trans
      (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)).symm)
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_two]
    obtain ⟨f,inj,onto⟩ := ih
    apply (double _).compose
    refine ⟨fun t => head (t.1,f t.2),?_,?_⟩
    · rintro ⟨b,i⟩ ⟨c,j⟩ e
      apply Prod.ext
      · have e₀ : (b = true) = (c = true) := congrFun e 0
        cases b <;> cases c
        · rfl
        · exact (Bool.noConfusion (Eq.mpr e₀ rfl))
        · exact (Bool.noConfusion (Eq.mp e₀ rfl))
        · rfl
      · apply inj
        exact funext fun k => congrFun e k.succ
    intro P
    obtain ⟨i,hi⟩ := onto (fun j => P j.succ)
    have flag : ∃ b : Bool, (b = true) = P 0 := by
      rcases em (P 0) with h|h
      · exact ⟨true,propext ⟨fun _ => h,fun _ => rfl⟩⟩
      · exact ⟨false,propext ⟨fun e => Bool.noConfusion e,fun t => (h t).elim⟩⟩
    obtain ⟨b,t⟩ := flag
    refine ⟨(b,i),?_⟩
    funext j
    cases j using Fin.cases with
    | zero => exact t
    | succ j => exact congrFun hi j

-- @2497 若两个域间有双射，两域各自的所有子类之间也有双射。|按原像的存在来判断像中的成员，不需要给每个点另选逆像。
theorem powers (p : Same A B) : Same (A → Prop) (B → Prop) := by
  obtain ⟨f,inj,onto⟩ := p
  let image := fun (P : A → Prop) (b : B) => ∃ a, f a = b ∧ P a
  have eq (P : A → Prop) (a : A) : image P (f a) = P a :=
    propext ⟨fun ⟨_,e,q⟩ => inj e ▸ q, fun t => ⟨a,rfl,t⟩⟩
  refine ⟨image,fun P Q e => funext fun a =>
    (eq P a).symm.trans ((congrFun e (f a)).trans (eq Q a)),?_⟩
  intro Q
  refine ⟨fun a => Q (f a),?_⟩
  funext b
  obtain ⟨a,rfl⟩ := onto b
  exact eq (fun a => Q (f a)) a

def Layer (b : Nat) : Nat → Type
  | 0 => Fin b
  | i+1 => Layer b i → Prop

-- @2497 假定排中律。任给自然数 b、i，从 b 项起建的第 i 层与具有该层容量那么多项的有限编号域之间有双射。|第 133–134 页。每升一级取上一域所有谓词，有限步数在外部给定。
theorem capacityExact (em : EM) (b i : Nat) :
    Same (Fin (capacity b i)) (Layer b i) := by
  induction i with
  | zero => exact ⟨id,fun _ _ e => e,fun x => ⟨x,rfl⟩⟩
  | succ i ih => exact (finitePower em _).compose (powers ih)

def lists (f : Fin n → A) (x : A) := ∃ i, f i = x

-- @2707 一列 n 项互异的对象，它们所成的类落在第 n 束。|依次删掉列首。后继一步的存在断言不需要从承诺存在的各个对象中作选择。
theorem rangeSize {f : Fin n → A} (inj : Inj f) : numeral A n (lists f) := by
  induction n with
  | zero =>
    exact (zeroClass _).mpr fun _ ⟨i,_⟩ => Fin.elim0 i
  | succ n ih =>
    let g : Fin n → A := fun i => f i.succ
    have j : Inj g := fun _ _ e => Fin.ext (Nat.succ.inj (congrArg Fin.val (inj e)))
    have eq : without (lists f) (f 0) = lists g := by
      funext x
      apply propext
      constructor
      · rintro ⟨⟨i,rfl⟩,ne⟩
        cases i using Fin.cases with
        | zero => exact False.elim (ne rfl)
        | succ i => exact ⟨i,rfl⟩
      · rintro ⟨i,rfl⟩
        exact ⟨⟨i.succ,rfl⟩,fun e => Nat.succ_ne_zero i.val (congrArg Fin.val (inj e))⟩
    exact ⟨f 0,⟨0,rfl⟩,Eq.mpr (congrArg (numeral A n) eq) (ih j)⟩

-- @2497 在排中律下，对任意自然数 b、i，从 b 项起算的第 i 层的全域恰有该层容量那么多项。|把枚举的结论落到罗素的删项数束。
theorem atCapacity (em : EM) (b i : Nat) : numeral (Layer b i) (capacity b i) (fun _ => True) := by
  obtain ⟨f,j,o⟩ := capacityExact em b i
  have e : lists f = fun _ => True := funext fun x => propext ⟨fun _ => trivial,fun _ => o x⟩
  exact Eq.mp (congrArg (numeral _ _) e) (rangeSize j)

-- @2886 从任一有限底数起，第 n 层已经装得下 n 项。|第 134 页。只用自然数的加法和归纳，显式给出可用的层号。
theorem tall (b n : Nat) : n ≤ capacity b n := by
  have increase (k : Nat) : k < 2^k := by
    induction k with
    | zero => exact Nat.zero_lt_succ _
    | succ k ih =>
      rw [Nat.pow_succ,Nat.mul_two]
      exact Nat.add_le_add ih (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le k)) ih)
  induction n with
  | zero => exact Nat.zero_le _
  | succ n h => exact Nat.lt_of_le_of_lt h (increase _)

-- @2497 假定排中律。任给自然数 b 和 n，从 b 项的个体域起，能找到一层和该层的一个子类，使这个子类恰有 n 项。|第 134 页。先由层号给出容量界，再做出被计的类。
theorem reach (em : EM) (b n : Nat) : ∃ i, ∃ F, numeral (Layer b i) n F := by
  let i := n
  have h : n ≤ capacity b i := tall b n
  obtain ⟨f,j,_⟩ := capacityExact em b i
  let g : Fin n → Layer b i := fun a => f ⟨a.val,Nat.lt_of_lt_of_le a.isLt h⟩
  have l : Inj g := fun _ _ e => Fin.ext (congrArg (Fin.val (n:=capacity b i)) (j e))
  exact ⟨i,lists g,rangeSize l⟩

-- @2497 容量从零起按取二的幂递推，第一至第五层的容量依次为一、二、四、十六和六万五千五百三十六。|第 134 页。零个个体和一个空类相容。
theorem emptyStart : capacity 0 1 = 1 ∧ capacity 0 2 = 2 ∧ capacity 0 3 = 4 ∧
    capacity 0 4 = 16 ∧ capacity 0 5 = 65536 := by decide

-- @2657 九个个体之上有五百一十二个类，再上一层的项数用十进制写有一百五十五位。|第 133 页印本说约一百五十三位。用十的连续两个幂夹住二的五百一十二次幂。
theorem digits : capacity 9 1 = 512 ∧ capacity 9 2 = 2^512 ∧
    10^154 ≤ capacity 9 2 ∧ capacity 9 2 < 10^155 := by decide

-- @2497 假定排中律。对任意自然数 b、i、n，从 b 项起建的第 i 层有一个 n 项子类，当且仅当 n 不超过这一层的容量。|第 133–134 页。固定层上界和按需求取子类都用该层本身的谓词类型。
theorem exactLimit (em : EM) (b i n : Nat) :
    (∃ F, numeral (Layer b i) n F) ↔ n ≤ capacity b i := by
  constructor
  · rintro ⟨F,p⟩
    exact bounded em (atCapacity em b i) n F p (fun _ _ => trivial)
  intro h
  obtain ⟨f,j,_⟩ := capacityExact em b i
  let g : Fin n → Layer b i := fun a => f ⟨a.val,Nat.lt_of_lt_of_le a.isLt h⟩
  have l : Inj g := fun _ _ e => Fin.ext (congrArg (Fin.val (n:=capacity b i)) (j e))
  exact ⟨lists g,rangeSize l⟩

-- @2497 假定排中律。从任意 b 项的有限个体域起，任给自然数 n，都有某一层包含一个 n 项子类，却没有哪一层满足无穷公理。|第 134–135 页。第二个结论要求先固定层次。并未把各层的成员合成一个可计数的类。
theorem noSingleLevel (em : EM) (b : Nat) :
    (∀ n, ∃ i, ∃ F, numeral (Layer b i) n F) ∧ ¬ ∃ i, Infinity (Layer b i) := by
  refine ⟨reach em b,?_⟩
  rintro ⟨i,h⟩
  exact Nat.not_succ_le_self (capacity b i)
    ((exactLimit em b i _).mp (allSizes.mp h (capacity b i + 1)))

-- @2657 对任意自然数 n、k、q、a、b，若 10000k ≤ n ≤ 10000q 且 a ≤ 3010k、3011q < b，则 10 的 a 次方不超过 2 的 n 次方，而 2 的 n 次方严格小于 10 的 b 次方。|为第 133 页的下一层位数提供上下界，不需展开该层的项数。
theorem byTenThousands (n k q a b : Nat) (l : 10000*k ≤ n) (u : n ≤ 10000*q)
    (s : a ≤ 3010*k) (t : 3011*q < b) : 10^a ≤ 2^n ∧ 2^n < 10^b := by
  have lo : 10^3010 ≤ 2^10000 := by decide
  have hi : 2^10000 ≤ 10^3011 := by decide
  constructor
  · refine Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 10) s)
      (Nat.le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) l))
    rw [Nat.pow_mul,Nat.pow_mul]
    exact Nat.pow_le_pow_left lo k
  · refine Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) u)
      (Nat.lt_of_le_of_lt ?_ (Nat.pow_lt_pow_of_lt (by decide : 1 < 10) t))
    rw [Nat.pow_mul,Nat.pow_mul]
    exact Nat.pow_le_pow_left hi q

-- @2657 若 n=2⁵¹²，a=4035×10¹⁵⁰，b=4038×10¹⁵⁰，则 2 的 n 次方至少是 10 的 a 次方，严格小于 10 的 b 次方。|第 133 页估计约 3×10¹⁵²。这里比较的是十的幂，所以读位数时左开右闭。
theorem paper (n a b : Nat) (e : n = 2^512) (r : a = 4035*10^150) (s : b = 4038*10^150) :
    10^a ≤ 2^n ∧ 2^n < 10^b := by
  apply byTenThousands n (2^512 / 10000) (2^512 / 10000 + 1) a b
  · rw [e]; decide
  · rw [e]; decide
  · rw [r]; decide
  · rw [s]; decide

/- 第 138 页中两个读成 n = n+1 的式子。这里只谈归纳数束。 -/

-- @2708 在排中律下，对任意自然数 n，域 A 上的第 n 个归纳数束跟它的后继数束相等，当且仅当第 n 个数束没有代表类。|有限域用完后，空的是类束，跟把一个新项添给一个已给的无穷类有别。
theorem lost (em : EM) (n : Nat) :
    numeral A n = numeral A (n+1) ↔ ¬ ∃ F, numeral A n F := by
  constructor
  · rintro e ⟨F,f⟩
    exact Nat.succ_ne_self _ (sizeUnique em (show numeral A (n+1) F from e ▸ f) f)
  intro bad
  funext F
  exact propext ⟨fun f => (bad ⟨F,f⟩).elim,fun ⟨_,_,t⟩ => (bad ⟨_,t⟩).elim⟩

-- @2708 若 F 有 n 项而 k 不超过 n，则域中有一个恰含 k 项的类。|可以逐次删点。这里没有把全体代表收成一个选取函数。
theorem smaller (f : numeral A n F) (h : k ≤ n) : ∃ D, numeral A k D := by
  induction h generalizing F with
  | refl => exact ⟨F,f⟩
  | step _ ih =>
    obtain ⟨_,_,t⟩ := f
    exact ih t

def prefixList (A : Type u) (n : Nat) (i : Fin (n+1)) := numeral A i.val

-- @2656 在排中律下，任给自然数 n，从第零束到第 n 束彼此不同，当且仅当对每个小于 n 的自然数 i，域内都存在恰有 i 项的子类。|第 138 页。末项本身可恰好是第一个空束，末项与再下一项的差别尚未用到。
theorem prefixTest (em : EM) (n : Nat) :
    Inj (prefixList A n) ↔ ∀ i, i < n → ∃ F, numeral A i F := by
  constructor
  · intro inj i lt
    refine (em _).resolve_right fun bad => ?_
    have e := inj (x:=⟨i,Nat.lt_succ_of_lt lt⟩) (y:=⟨i+1,Nat.succ_lt_succ lt⟩)
      ((lost em i).mpr bad)
    exact Nat.succ_ne_self i (congrArg Fin.val e.symm)
  intro all i j e
  apply Fin.ext
  change numeral A i.val = numeral A j.val at e
  rcases Nat.lt_trichotomy i.val j.val with lt|eq|gt
  · obtain ⟨F,f⟩ := all _ (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ j.isLt))
    exact sizeUnique em f (show numeral A j.val F from e ▸ f)
  · exact eq
  · obtain ⟨F,f⟩ := all _ (Nat.lt_of_lt_of_le gt (Nat.le_of_lt_succ i.isLt))
    exact sizeUnique em (show numeral A i.val F from e.symm ▸ f) f

-- @2657 假定排中律。以九个个体为底域，从零至十的数束所成的类恰有十一项，第十和第十一号数束却相等。|数十一项时改在束的类型上取谓词，结论没有给个体域增添两项。
theorem eleven (em : EM) :
    numeral (Bundle (Fin 9)) 11 (lists (prefixList (Fin 9) 10)) ∧
    numeral (Fin 9) 10 = numeral (Fin 9) 11 := by
  refine ⟨rangeSize ((prefixTest em 10).mpr ?_),(lost em 10).mpr ?_⟩
  · intro i h
    exact (exactLimit em 9 0 i).mpr (Nat.le_of_lt_succ h)
  · exact fun yes => Nat.not_succ_le_self 9 ((exactLimit em 9 0 10).mp yes)

/- 第 138–140 页。区分波尔查诺 §13 和戴德金 §§64–66。 -/
inductive Content where
  | beginning
  | isTrue (ofWhat : Content)

def affirmed (p : Prop) : Content → Prop
  | .beginning => p
  | .isTrue a => affirmed p a

def deepen : Nat → Content
  | 0 => .beginning
  | i+1 => .isTrue (deepen i)

def depth : Content → Nat
  | .beginning => 0
  | .isTrue a => depth a + 1

-- @2706 从一项开始，每加一次断真，深度恰好增加一。|这里只存「关于什么」这一层结构。这个构造依赖一项内容与关于它的断真可以区分。
theorem depthTest (n : Nat) : depth (deepen n) = n := by
  induction n with
  | zero => rfl
  | succ i ih => exact congrArg Nat.succ ih

-- @2706 从同一真内容起步，随便给定一个有限数目，都有这么多互异真内容，且还剩一项在外。|对应波尔查诺第 13 节的余项。内容按内部结构认，所有项的真值相同。
theorem surplus {p : Prop} (h : p) (n : Nat) :
    ∃ F, numeral Content n F ∧ Included F (affirmed p) ∧
      ∃ a, affirmed p a ∧ ¬ F a := by
  have inj : Inj deepen := fun i j e =>
    (depthTest i).symm.trans ((congrArg depth e).trans (depthTest j))
  have ok (k : Nat) : affirmed p (deepen k) := by
    induction k with
    | zero => exact h
    | succ _ ih => exact ih
  let f := fun i : Fin n => deepen i.val
  refine ⟨lists f,rangeSize (fun _ _ e => Fin.ext (inj e)),?_,deepen n,ok n,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ok i.val
  · rintro ⟨i,e⟩
    exact Nat.ne_of_lt i.isLt (inj e)

-- @2706 在 Lean 自己的 Prop 里，所有为真的命题只给出一个元素。|命题外延规则把相互蕴涵的两项等同。不能拿这个域直接表示波尔查诺所谓真理自身的个体差异。
theorem truthAlone : numeral Prop 1 (fun p => p) := by
  refine ⟨True,trivial,(zeroClass _).mpr ?_⟩
  exact fun _ h => h.2 (propext ⟨fun _ => trivial,fun _ => h.1⟩)

-- @2706 若 p 为真，则任一从内容到 Prop 的译法 T，只要把 affirmed p 中的各项都译为真命题，就不可能是单射。|两个已足够，第一项跟它的第一次断真。这里考察的是保存同一性条件的困难。
theorem noCollapse {p : Prop} (h : p) (T : Content → Prop)
    (keep : Included (affirmed p) T) : ¬ Inj T := by
  intro inj
  have e : Content.beginning = Content.isTrue .beginning :=
    inj (propext ⟨fun _ => keep _ h,fun _ => keep _ h⟩)
  cases e

-- @2656 在同一系统里给每一项配一个互异的像，另有本系统的一项不在像中，便与自己的真部分配尽。|戴德金第 66 条。把定义域和值域都限制到可作我思想对象的东西。三个前提在这里都要交代。
theorem properImage (f : Subtype F → Subtype F) (j : Inj f) (z : Subtype F)
    (outside : ∀ x, f x ≠ z) : Reflects F := by
  let G := fun a => ∃ x, (f x).val = a
  have sub : Included G F := by
    rintro _ ⟨x,rfl⟩
    exact (f x).property
  refine ⟨G,sub,?_,⟨⟨fun x y => (f x).val = y.val,?_,?_,?_,?_⟩⟩⟩
  · intro p
    obtain ⟨x,e⟩ := p _ z.property
    exact outside x (Subtype.eq e)
  · exact fun x => ⟨⟨(f x).val,x,rfl⟩,rfl⟩
  · exact fun y => y.property
  · exact fun e d => Subtype.eq (e.symm.trans d)
  · exact fun e d => j (Subtype.eq (e.trans d.symm))

def leaveZero : Nat → Nat
  | 0 => 0
  | n+1 => n+2

-- @2656 自然数上的映射 leaveZero 是单射，把零留在原位，且没有一个数的像是一。|第 139 页。这里不动的是零，漏掉的是一。此例可见，证明像是真部分并不要求逐项相异。
theorem fixedYetMissing : Inj leaveZero ∧ leaveZero 0 = 0 ∧
    ∀ n, leaveZero n ≠ 1 := by
  refine ⟨?_,rfl,?_⟩
  · intro x y e
    cases x <;> cases y <;> simp_all [leaveZero]
  · intro n
    cases n <;> simp [leaveZero]

-- @2656 两项互换，没有一项送到自己，所有项仍然都被送到。|第 139 页。逐项相异不蕴含真部分，和上一例合读。
theorem exchanged : Inj Bool.not ∧ (∀ b, (!b) ≠ b) ∧ (∀ b, ∃ a, (!a) = b) :=
  ⟨fun x y e => by cases x <;> cases y <;> simp_all,
   fun b => by cases b <;> decide, fun b => ⟨!b,by cases b <;> rfl⟩⟩

/- 第 142–143 页。如果有最后的主体，向上各层的真假随之确定。 -/

-- @2707 假定排中律。若 F 恰有 n 项，则存在从 n 个编号到原域的单射，所列出的类恰为 F。|每给一个有限类只作有限次存在消去，不交付同时列举所有有限类的规则。
theorem listing (em : EM) (h : numeral A n F) : ∃ f : Fin n → A, Inj f ∧ lists f = F := by
  induction n generalizing F with
  | zero =>
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,funext fun x =>
      propext ⟨fun ⟨i,_⟩ => Fin.elim0 i,fun p => ((zeroClass F).mp h x p).elim⟩⟩
  | succ n ih =>
    obtain ⟨a,ha,t⟩ := h
    obtain ⟨f,j,e⟩ := ih t
    let g : Fin (n+1) → A := fun i => Fin.cases (motive:=fun _ => A) a f i
    have p (i) : without F a (f i) := e ▸ (show lists f (f i) from ⟨i,rfl⟩)
    refine ⟨g,?_,?_⟩
    · intro i k t
      cases i using Fin.cases <;> cases k using Fin.cases
      · rfl
      · exact ((p _).2 t.symm).elim
      · exact ((p _).2 t).elim
      · exact congrArg Fin.succ (j t)
    · funext x
      apply propext
      constructor
      · rintro ⟨i,rfl⟩
        cases i using Fin.cases
        · exact ha
        · exact (p _).1
      · intro hx
        rcases em (x = a) with rfl|ne
        · exact ⟨0,rfl⟩
        · obtain ⟨i,eq⟩ := (show lists f x from e.symm ▸ (show without F a x from ⟨hx,ne⟩))
          exact ⟨i.succ,eq⟩

-- @2497 在排中律下，域 A 上的无穷公理成立，当且仅当以 A 的所有子类为域时无穷公理也成立。|第 142–143 页。上推把每一项送到它的单元类，下推排除有限域的幂类有无限多项。未假定世界必有最后的个体层。
theorem liftTest (em : EM) : Infinity A ↔ Infinity (A → Prop) := by
  constructor
  · intro h
    apply allSizes.mpr
    intro n
    obtain ⟨F,p⟩ := allSizes.mp h n
    obtain ⟨f,j,_⟩ := listing em p
    let g := fun (i : Fin n) x => x = f i
    have inj : Inj g := fun i _ e => j (Eq.mp (congrFun e (f i)) rfl)
    exact ⟨_,rangeSize inj⟩
  intro h
  apply (world em).mpr
  intro finite
  obtain ⟨n,p⟩ := (numbered em).mp finite
  obtain ⟨f,j,e⟩ := listing em p
  have t : Same (Fin n) A := ⟨f,j,fun a => Eq.mpr (congrFun e a) trivial⟩
  obtain ⟨g,k,s⟩ := (finitePower em n).compose (powers t)
  have q : lists g = fun _ => True := funext fun x => propext ⟨fun _ => trivial,fun _ => s x⟩
  exact (world em).mp h ((numbered em).mpr ⟨_,Eq.mp (congrArg (numeral _ _) q) (rangeSize k)⟩)

def tier (A : Type u) : Nat → Type u
  | 0 => A
  | i+1 => tier A i → Prop

-- @2497 假定排中律。对任意底域 A 和自然数 k，无穷公理在 A 上成立，当且仅当它在 A 上方第 k 层成立。|每层可看作一个独立的类型，层号留在外面。没有给所有层求并。
theorem hierarchy (em : EM) (k : Nat) : Infinity A ↔ Infinity (tier A k) := by
  induction k with
  | zero => exact Iff.rfl
  | succ i ih => exact ih.trans (liftTest em)

variable {P : A → A → Prop}

-- @2497 一列中只要任意先后两项之间都还有一项，给定两个有先后的端点和任意有限数，就有这么多项落在开区间里。|第 134 页。每次只取当前两端之间的一项。未把无限次选点当作既有的序列。
theorem betweenMany (s : Serial P) (d : Dense P) (ab : P a b) (n : Nat) :
    ∃ F : A → Prop, numeral A n F ∧ ∀ x, F x → P a x ∧ P x b := by
  induction n generalizing a with
  | zero => exact ⟨fun _ => False,(zeroClass _).mpr fun _ => id,fun _ h => h.elim⟩
  | succ n ih =>
    obtain ⟨c,l,r⟩ := d ab
    obtain ⟨F,p,t⟩ := ih r
    let G x := x = c ∨ F x
    have u : without G c = F := by
      funext x
      apply propext
      constructor
      · exact fun h => h.1.resolve_left h.2
      · exact fun h => ⟨Or.inr h,fun e => s.diverse c (e ▸ (t x h).1)⟩
    refine ⟨G,⟨c,Or.inl rfl,Eq.mpr (congrArg (numeral A n) u) p⟩,?_⟩
    rintro x (rfl|h)
    · exact ⟨l,r⟩
    · exact ⟨s.trans l (t _ h).1,(t _ h).2⟩

-- @2497 有先后两项的稠密序，其项域满足无穷公理。|第 134 页。若不保证有一对先后项，空列也会满足每对之间还有项。
theorem denseInfinity (s : Serial P) (d : Dense P) (ab : P a b) : Infinity A := by
  apply allSizes.mpr
  intro n
  obtain ⟨F,p,_⟩ := betweenMany s d ab n
  exact ⟨F,p⟩

-- @2497 在排中律下，若全域的基数是归纳数，且严格全序中有两个不同的项，则有一对先后相接、中间没有其他项的项。|第 134 页。用排中律从不稠密返回有相邻项的见证。
theorem neighbors (em : EM) (s : Serial P) (ab : a ≠ b)
    (fin : InductiveNumber (numberExtension (fun _ : A => True))) :
    ∃ x y, P x y ∧ ¬ ∃ z, P x z ∧ P z y := by
  refine (em _).resolve_right fun no => ?_
  have d : Dense P := fun x y t => (em _).resolve_right (fun e => no ⟨x,y,t,e⟩)
  apply (world em).mp _ fin
  exact (s.connected a b ab).elim (denseInfinity s d) (denseInfinity s d)

end Recheck.Selections
