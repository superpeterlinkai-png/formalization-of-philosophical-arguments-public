import PhilosophyLean.FregeRussellBooks

/- 《数学哲学导论》第十五至十八章。同一变项、满足、描述和类。
   参照《数学原理》卷一初版和二版附录 B。 -/
namespace Recheck.Functions
open PhilosophyLean.Russell PhilosophyLean.Russell.Book
universe u v t
variable {A : Type u} {B : Type v} {F G : A → Prop}

-- @2711 若存在满足 F 的项或不存在这样的项，则 F 至少一次为真，当且仅当 F 并非处处为假。|第 160 页。反向所用的排中只涉及存在判断本身。取值域可空。
theorem sometimes (em : (∃ x, F x) ∨ ¬ ∃ x, F x) :
    (∃ x, F x) ↔ ¬ ∀ x, ¬ F x :=
  ⟨fun ⟨x,h⟩ all => all x h,fun h => em.resolve_right (fun n => h fun x t => n ⟨x,t⟩)⟩

-- @2712 若每一项都属于 F 或不属于 F，则「没有一个 F 是 G」与「F 和 G 没有共同实例」等价。|第 162 页。由没有共同实例转成逐项的实质蕴涵，用到逐处判定前件的条件。
theorem none (em : ∀ x, F x ∨ ¬ F x) :
    AllAre F (fun x => ¬ G x) ↔ ¬ SomeAre F G := by
  exact ⟨fun a ⟨x,f,g⟩ => detachment f (a x) g, fun no x =>
    (em x).elim (fun f => Or.inr (fun g => no ⟨x,f,g⟩)) Or.inl⟩

-- @2712 假定排中律。有些 F 不是 G，当且仅当并非所有 F 都是 G。|第 162–164 页。先反设无见证，再逐处得到后件的双重否定。这里把排中列明。
theorem someNot (em : ∀ P : Prop, P ∨ ¬P) :
    SomeAre F (fun x => ¬ G x) ↔ ¬ AllAre F G := by
  refine ⟨fun ⟨x,f,ng⟩ a => ng (detachment f (a x)),?_⟩
  intro no
  refine (em _).resolve_right fun bad => no fun x => ?_
  exact (em (F x)).elim (fun f =>
    Or.inr ((em _).resolve_right fun ng => bad ⟨x,f,ng⟩)) Or.inl

-- @2661 设对每一项 x 都有 F 适用于 x 或不适用于 x。「无论 G 如何，若所有 F 都是 G 则有些 G 是 F」成立，当且仅当 F 有实例。|第 164 页。正向拿自身作另一词项，需实质自蕴涵。反向交付见证。
theorem conversion (em : ∀ x, F x ∨ ¬F x) :
    (∀ G, AllAre F G → SomeAre G F) ↔ ∃ x, F x := by
  constructor
  · intro conv
    obtain ⟨x,f,_⟩ := conv F (fun x => (em x).elim Or.inr Or.inl)
    exact ⟨x,f⟩
  · rintro ⟨x,f⟩ G all
    exact ⟨x,detachment f (all x),f⟩

-- @2661 两端有共同实例，还可以中项空缺。|第 164 页。要反驳一条普遍规则，空中项本身只照顾前提，还要安排结论失败。
theorem accident : ∃ M F G : Unit → Prop, AllAre M F ∧ AllAre M G ∧
    (¬ ∃ x, M x) ∧ SomeAre F G :=
  ⟨fun _ => False,fun _ => True,fun _ => True,fun _ => .inr trivial,fun _ => .inr trivial,
    fun ⟨_,h⟩ => h,(),trivial,trivial⟩

def Must (bag white : A → Prop) := ∀ x, bag x → white x
def May (bag white : A → Prop) := ∃ x, bag x ∧ white x
def Cannot (bag white : A → Prop) := ∀ x, bag x → ¬ white x

-- @2711 从所有球都白得出可能是白球，对任意颜色条件皆有效，恰好当袋里有球。|第 165 页的抽球已给了一个见证。这里把它从普遍条件中分开。
theorem hasBall (bag : A → Prop) :
    (∀ white, Must bag white → May bag white) ↔ ∃ x, bag x := by
  constructor
  · intro h
    obtain ⟨x,b,_⟩ := h (fun _ => True) (fun _ _ => trivial)
    exact ⟨x,b⟩
  · rintro ⟨x,b⟩ _ all
    exact ⟨x,b,all x b⟩

-- @2711 若 a 在袋中且袋中球必白，则可能取到白球，且「不可能取到白球」不成立。|第 165 页的 sometimes 包括 always 在内。若想要互斥的第三种，要另要求也有不白的球。
theorem overlap {bag white : A → Prop} {a : A} (b : bag a) (h : Must bag white) :
    May bag white ∧ ¬ Cannot bag white :=
  ⟨⟨a,b,h a b⟩,fun k => k a b (h a b)⟩

-- @2711 在排中律下，袋中可能取到白球而不一定取到白球，当且仅当袋中有白球也有非白球。|从非全称取得另一个见证时用经典排中。没有要求白球和非白球机会一样大。
theorem mixed (em : ∀ p : Prop, p ∨ ¬ p) (bag white : A → Prop) :
    May bag white ∧ ¬ Must bag white ↔ May bag white ∧ May bag (fun x => ¬ white x) := by
  constructor
  · rintro ⟨m,no⟩
    exact ⟨m,(someNot em).mpr fun all => no fun x h => detachment h (all x)⟩
  · rintro ⟨m,x,h,p⟩
    exact ⟨m,fun n => p (n x h)⟩

-- @2711 若 F 包含在 G 中，且在 G 中必为白，则在 F 中也必为白。又可在两个布尔对象上取 F、G 和白色条件，使 F 包含在 G 中且 F 非空，在 G 中可能取到白球，在 F 中却不可能取到白球。|第 165 页。限制在仍有对象的新域也能失去白球。这里变化的是未定的 x 可取哪些值。
theorem shrink : (∀ F G white : A → Prop, (∀ x, F x → G x) → Must G white → Must F white) ∧
    (∃ F G white : Bool → Prop, (∀ x, F x → G x) ∧ (∃ x, F x) ∧
      May G white ∧ Cannot F white) := by
  refine ⟨fun _ _ _ h p x f => p x (h x f),fun i => i = false,fun _ => True,
    fun i => i = true,fun _ _ => trivial,⟨false,rfl⟩,⟨true,trivial,rfl⟩,?_⟩
  rintro _ rfl
  exact Bool.false_ne_true

def Only (F : A → Prop) (a : A) := ∀ x, F x ↔ x = a

-- @2680 任给 a。把由 F 作出的摹状词放进任一谓词 G，结果都与 G(a) 等值，当且仅当 a 是唯一满足 F 的项。|第 176–178 页。反方向只要取「等于 a」，不必给空描述补一个默认对象。
theorem asName (a : A) :
    (∀ G, descriptionHolds F G ↔ G a) ↔ Only F a := by
  constructor
  · intro h
    obtain ⟨b,p,e⟩ := (h (fun x => x = a)).mpr rfl
    exact e ▸ p
  · exact fun p _ => ⟨fun ⟨b,q,g⟩ => ((p b).mp ((q b).mpr rfl)) ▸ g, fun g => ⟨a,p,g⟩⟩

-- @2686 「y 的父亲有钱」这类说法能对每个 y 用某个对象来代，当且仅当对每个 y 相关者有且只有一个。|第 180 页。这还没要求一个函数一次取齐所有 y 的父亲。
theorem father (R : A → B → Prop) :
    (∀ y, ∃ x, ∀ G, descriptionHolds (fun a => R a y) G ↔ G x) ↔
    ∀ y, ∃ x, Only (fun a => R a y) x :=
  ⟨fun h y => let ⟨x,p⟩ := h y; ⟨x,(asName _).mp p⟩,
   fun h y => let ⟨x,p⟩ := h y; ⟨x,(asName _).mpr p⟩⟩

-- @2686 若先交来整条函数，它处处可以代入描述的充要条件是原关系恰为其图。|第 180 页。R 把被描述的一端放在左边，函数从右边的 y 出发。
theorem graph (R : A → B → Prop) (f : B → A) :
    (∀ y G, descriptionHolds (fun a => R a y) G ↔ G (f y)) ↔
    ∀ y x, R x y ↔ x = f y :=
  ⟨fun h y => (asName _).mp (h y),fun h y => (asName _).mpr (h y)⟩

-- @2663 多于一个满足者时，整句外否定为真，把否定放进述谓所得的描述句为假。|第 179 页用没有国王的例子。这里检验同样缺乏唯一指称的另一端。
theorem tooMany {a b : A} (f : F a) (g : F b) (e : a ≠ b) (P : A → Prop) :
    ¬ descriptionHolds F P ∧ ¬ descriptionHolds F (fun x => ¬ P x) := by
  have h (C) : ¬ descriptionHolds F C :=
    fun ⟨_,u,_⟩ => e (((u a).mp f).trans ((u b).mp g).symm)
  exact ⟨h _,h _⟩

-- @2713 固定一个述谓，在其肯定描述句真伪可分的条件下，两种否定互推恰当描述有唯一满足者。|第 179 页。若连这个判定前提也不想给，对全部述谓量化，见 RevisitLanguage 的另一证。
theorem scopeIff (d : descriptionHolds F G ∨ ¬ descriptionHolds F G) :
    ((¬ descriptionHolds F G) ↔ descriptionHolds F (fun x => ¬ G x)) ↔ ∃ a, Only F a := by
  refine ⟨?_,fun e => scopeAtUnique e G⟩
  intro h
  rcases d with ⟨a,p,_⟩|no
  · exact ⟨a,p⟩
  · obtain ⟨a,p,_⟩ := h.mp no
    exact ⟨a,p⟩

-- @2681 在两种案情和四名候选者上，可安排每案都有唯一作案者且他满足两条线索。有一名候选者只符合第一条，另有一名只符合第二条，没有谁是两案共同的作案者。|第 178 页。这回没有把线索取作真常项。A、B 是人身上的两个特征，两个布尔坐标合起来标记四个嫌疑人。
theorem twoClues :
    ∃ (who : Bool → Bool × Bool → Prop) (a b : Bool × Bool → Prop),
    (∀ w, descriptionHolds (who w) (fun x => a x ∧ b x)) ∧
    (∃ x, a x ∧ ¬ b x) ∧ (∃ y, ¬ a y ∧ b y) ∧ ¬ ∃ x, ∀ w, who w x := by
  refine ⟨fun w x => x = (w,w),fun x => x.1 = true ∨ x.2 = false,
    fun x => x.1 = false ∨ x.2 = true,?_,?_,?_,?_⟩
  · intro w
    refine ⟨(w,w),fun _ => Iff.rfl,?_⟩
    cases w <;> decide
  · exact ⟨(true,false),by decide⟩
  · exact ⟨(false,true),by decide⟩
  · rintro ⟨_,h⟩
    exact Bool.false_ne_true (congrArg Prod.fst ((h false).symm.trans (h true)))

/- 第 185、188–193 页。在给定层次能区别个体，对归纳还保证了什么？ -/
open PhilosophyLean.Russell.Book.Conclusion

variable {D : Type t} {sat : D → A → Prop}

def Restricted (sat : D → A → Prop) (a : A) (s : A → A) (x : A) :=
  ∀ d, sat d a → (∀ b, sat d b → sat d (s b)) → sat d x

-- @2714 对一切性质作后裔检验通过，在任意选定的代表范围内也通过。|第 185 页。缩小可用的性质范围，所认下的后裔只会增多。
theorem fewer {a x : A} {s : A → A} (h : Posterity a s x) : Restricted sat a s x :=
  fun d => h (sat d)

-- @2714 可化归足以把限制了范围的后裔检验还原。|第 191 页。用同一外延代表传递起点、后继条件和结论，不需要同时指定所有代表。
theorem restore (red : Reducible sat) (a : A) (s : A → A) (x : A) :
    Restricted sat a s x ↔ Posterity a s x := by
  refine ⟨?_,fewer⟩
  intro h P start step
  obtain ⟨d,u⟩ := red P
  exact (u x).mp (h d ((u a).mpr start) (fun b p => (u _).mpr (step b ((u b).mp p))))

-- @2714 在固定起点、后继下，能表示后裔这一性质本身就足以还原这次检验。|第 185 页的具体用途。无需从这一个用途倒推出全域可化归。
theorem localTest (a : A) (s : A → A) (x : A) (d : D)
    (u : Presents sat (Posterity a s) d) : Restricted sat a s x ↔ Posterity a s x := by
  refine ⟨?_,fewer⟩
  intro h
  refine (u x).mp (h d ((u a).mpr fun _ start _ => start) ?_)
  exact fun b p => (u _).mpr (fun P m n => n b ((u b).mp p P m n))

-- @2714 假定排中律。给定始项 a 和后继操作 s，受限的遗传性质检验逐项认准 a 的全部后裔，当且仅当每个非后裔都可被某个可用的性质排除，这个性质须适用于 a 并在取后继时保持。|通常无须同一个性质排除全部非后裔。列明排中律，用于把反例化成存在见证。
theorem barriers (em : ∀ C : Prop, C ∨ ¬ C) (a : A) (s : A → A) :
    (∀ x, Restricted sat a s x ↔ Posterity a s x) ↔
    (∀ x, ¬ Posterity a s x → ∃ d, sat d a ∧ (∀ b, sat d b → sat d (s b)) ∧ ¬ sat d x) := by
  constructor
  · intro h x bad
    refine (em _).resolve_right fun no => bad ((h x).mp ?_)
    exact fun d start step => (em _).resolve_right (fun n => no ⟨d,start,step,n⟩)
  intro h x
  refine ⟨fun t => (em _).resolve_right ?_,fewer⟩
  intro bad
  obtain ⟨d,u,v,w⟩ := h x bad
  exact w (t d u v)

/- 一条从零开始的列和一条向两头没有尽头的列。
   a0 → a1 → …      … → l1 → l0 → r0 → r1 → …
   这只是对若干条件的测试，不是分支类型论的模型。 -/
inductive Place where
  | a (n : Nat)
  | l (n : Nat)
  | r (n : Nat)

open Place
def step : Place → Place
  | a n => a (n+1)
  | l (n+1) => l n
  | l 0 => r 0
  | r n => r (n+1)

def level : Place → Nat
  | a n | l n | r n => n

def Tail (P : Place → Prop) (n : Nat) :=
  ∃ c : Prop, ∀ x, n ≤ level x → (P x ↔ c)
def Available (P : Place → Prop) := ∃ n, Tail P n
abbrev Test := {P // Available P}
def see (d : Test) (x : Place) := d.val x

-- @2684 两列的后继没有相撞，没有前项到达首项，其他每一项都有前项。|这使下面的差异不能简单归因于多一个起点。第二列没有第一项。
theorem successive :
    (∀ x y, step x = step y → x = y) ∧ (∀ x, step x ≠ a 0) ∧
    (∀ y, y ≠ a 0 → ∃ x, step x = y) := by
  constructor
  · intro x y e
    cases x <;> cases y <;> simp_all [step] <;>
      split at e <;> simp_all [step] <;> split at e <;> simp_all [step]
  constructor
  · intro x
    cases x with
    | l k => cases k <;> simp [step]
    | _ => simp [step]
  intro y ne
  cases y with
  | a n =>
    cases n with
    | zero => exact (ne rfl).elim
    | succ n => exact ⟨a n,rfl⟩
  | l n => exact ⟨l (n+1),rfl⟩
  | r n =>
    cases n with
    | zero => exact ⟨l 0,rfl⟩
    | succ n => exact ⟨r n,rfl⟩

-- @2684 这个性质库能单独挑出任何给定的一项。|取严格超过它下标的界。远端同假的性质足够。
theorem singleton (x : Place) : Available (fun y => y = x) :=
  ⟨level x + 1,False,fun _ l => ⟨fun e => Nat.not_succ_le_self _ (e ▸ l),False.elim⟩⟩

-- @2684 对库中所有性质都无差别的两个个体相同。|直接用只认第二个个体的性质。
theorem separated (x y : Place) (h : ∀ d, see d x ↔ see d y) : x = y :=
  (h ⟨_,singleton y⟩).mpr rfl

-- @2684 真、假常项都在库内。|这里还排除了仅仅遗漏空类造成的差异。
theorem constant (c : Prop) : Available (fun _ => c) := ⟨0,c,fun _ _ => Iff.rfl⟩

-- @2684 库中取两个性质作任意二元真值运算，仍留在库中。|取两个界之和作新界，用命题外延性传递真值。包括补、交和并。
theorem boolean {P Q : Place → Prop} (f : Available P) (g : Available Q)
    (op : Prop → Prop → Prop) : Available (fun x => op (P x) (Q x)) := by
  obtain ⟨n,c,t⟩ := f
  obtain ⟨m,d,u⟩ := g
  refine ⟨n+m,op c d,?_⟩
  intro x l
  change op (P x) (Q x) ↔ op c d
  rw [propext (t x (Nat.le_trans (Nat.le_add_right _ _) l)),
      propext (u x (Nat.le_trans (Nat.le_add_left _ _) l))]

def First : Place → Prop
  | a _ => True
  | _ => False

-- @2684 若性质取遍，零的后裔恰好落在第一列。|这里仍用书里的遗传条件定义后裔。反向逐次取后继。
theorem onlyFirst (x : Place) : Posterity (a 0) step x ↔ First x := by
  constructor
  · intro h
    apply h First trivial
    rintro (_|_|_) m
    · trivial
    · exact m.elim
    · exact m.elim
  intro p P start next
  cases x with
  | a n =>
    induction n with
    | zero => exact start
    | succ n ih => exact next (a n) (ih trivial)
  | _ => exact p.elim

-- @2684 只收下标够大后取同一真值的性质，第一列就没有同外延代表。|这次失掉的是一整列，尽管每个单项都可以表示。
theorem noFirst : ¬ ∃ d, Presents see First d := by
  rintro ⟨⟨P,n,c,t⟩,u⟩
  have b : c := (t (a n) (Nat.le_refl n)).mp ((u _).mpr trivial)
  exact (u (l n)).mp ((t (l n) (Nat.le_refl n)).mpr b)

-- @2684 在这两列上，不能给每一种性质都在允许的检验项中找到外延相同的代表。|下面换掉第二列的后继，仍使用这个库。
theorem missingFirst : ¬ Reducible see := fun red => noFirst (red First)

-- @2684 受限检验把两条列上的每一项都当作第一列首项的后裔。|含首项的遗传性质已含全部第一列成员。界后同真，遂含第二列任意远的左端。沿后继可以从那里走回任一处。
theorem bothTracks (x : Place) : Restricted see (a 0) step x := by
  rintro ⟨P,n,c,t⟩ start next
  change P (a 0) at start
  change ∀ y, P y → P (step y) at next
  change P x
  have allA (j : Nat) : P (a j) := (onlyFirst (a j)).mpr trivial P start next
  have h := (t (a n) (Nat.le_refl _)).mp (allA n)
  have leftSide (k i : Nat) (hi : n ≤ i + k) : P (l i) := by
    induction k generalizing i with
    | zero => exact (t (l i) hi).mpr h
    | succ k ih =>
      have e : i+1+k = i+(k+1) := Nat.add_right_comm _ _ _ |>.trans (Nat.add_assoc _ _ _)
      exact next (l (i+1)) (ih (i+1) (e.symm ▸ hi))
  have allL (j) := leftSide n j (Nat.le_add_left _ _)
  cases x with
  | a j => exact allA j
  | l j => exact allL j
  | r j =>
    induction j with
    | zero => exact next (l 0) (allL 0)
    | succ j ih => exact next (r j) ih

-- @2684 仅用可用性质时，第二列的 r₀ 通过了后裔检验，用全部性质时通不过。|第 185 页和第 191 页的关系。此反例只排除以个体分离和有限布尔封闭来保证那项归纳。
theorem extra :
    Restricted see (a 0) step (r 0) ∧ ¬ Posterity (a 0) step (r 0) :=
  ⟨bothTracks _,(onlyFirst _).mp⟩

-- @2684 旧后继的原像也留在性质库里。|即使允许把 P(x) 改写成 P(后继 x)，这个反例仍然成立。只须把界调高一格。
theorem preimage {P : Place → Prop} (h : Available P) :
    Available (fun x => P (step x)) := by
  obtain ⟨n,c,t⟩ := h
  refine ⟨n+1,c,fun x l => t _ ?_⟩
  cases x with
  | l k =>
    cases k with
    | zero => exact (Nat.not_succ_le_zero _ l).elim
    | succ k => exact Nat.le_of_succ_le_succ l
  | _ => exact Nat.le_succ_of_le (Nat.le_of_succ_le l)

def paired : Place → Place
  | a n => a (n+1)
  | l n => r n
  | r n => l n

-- @2684 保留每个位置，改把第二列同下标的两项互换，所得后继仍是单射，仍恰好漏掉首项，也没有不动点。|只改变第二列的后继关系，供下条比较。
theorem alternate :
    (∀ x y, paired x = paired y → x = y) ∧ (∀ x, paired x ≠ a 0) ∧
    (∀ y, y ≠ a 0 → ∃ x, paired x = y) ∧ (∀ x, paired x ≠ x) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x y t
    cases x <;> cases y <;> simp_all [paired]
  · intro x
    cases x <;> simp [paired]
  · intro y t
    cases y with
    | a k =>
      cases k with
      | zero => exact (t rfl).elim
      | succ k => exact ⟨a k,rfl⟩
    | r k => exact ⟨l k,rfl⟩
    | l k => exact ⟨r k,rfl⟩
  · intro x
    cases x <;> simp [paired,Nat.succ_ne_self]

def exceptPair (k : Nat) (x : Place) := x ≠ l k ∧ x ≠ r k

-- @2684 每一对可以由一个包含起点的可用遗传性质排除。|不同的成对位置可以用不同的性质。没有一条性质必须将它们全排掉。
theorem skipPair (k : Nat) :
    Available (exceptPair k) ∧ exceptPair k (a 0) ∧
    ∀ y, exceptPair k y → exceptPair k (paired y) := by
  refine ⟨boolean (singleton (l k)) (singleton (r k)) (fun p q => ¬p ∧ ¬q),?_,?_⟩
  · simp [exceptPair]
  intro y
  cases y <;> simp [exceptPair,paired]

-- @2684 任取位置 x。以 a(0) 为起点、paired 为后继，x 通过性质库 see 的受限检验当且仅当 x 是真正的后裔，而 x 是这一后裔当且仅当它位于第一列。|第一列本身仍无代表。把能表示全部性质、能表示这个后裔类、能得到恰当检验结果三个要求分别检查。
theorem enough (x : Place) :
    (Restricted see (a 0) paired x ↔ Posterity (a 0) paired x) ∧
    (Posterity (a 0) paired x ↔ First x) := by
  have out (k : Nat) (h : Restricted see (a 0) paired x) : exceptPair k x :=
    h ⟨_,(skipPair k).1⟩ (skipPair k).2.1 (skipPair k).2.2
  have u : Restricted see (a 0) paired x → First x := by
    intro h
    cases x with
    | a _ => trivial
    | l k => exact (out k h).1 rfl
    | r k => exact (out k h).2 rfl
  have t : First x → Posterity (a 0) paired x := by
    intro f P h s
    clear out u
    cases x with
    | a n =>
      induction n with
      | zero => exact h
      | succ n ih => exact s (a n) (ih trivial)
    | _ => exact f.elim
  exact ⟨⟨fun h => t (u h),fewer⟩,⟨fun h => u (fewer h),t⟩⟩

/- 第 204 页注 43 回指《数学原理》卷一。这里用谓词外延代替类记法。
   特别留意原书 ∃!α 是 α 非空，不是说只有一个。 -/

def Passage (A : Type u) := ∀ P : A → Prop, (∀ x, P x) → ∃ x, P x
def NotBoth (A : Type u) := ∀ P : A → Prop, (∀ x, ¬P x) → ¬ ∀ x, P x
def Diff (A : Type u) := ∀ P : A → Prop, ¬ ∀ x, (¬ P x) ↔ P x

-- @2667 全称实例化与从实例推出存在，各自写成带自由参数的函数时，空域上也成立。|对照原理 10·1 和 10·24。这里把任取 y 明写成一个输入。还没有提供一个 y。
theorem parameter (P : A → Prop) :
    (∀ y, (∀ x, P x) → P y) ∧ (∀ y, P y → ∃ x, P x) :=
  ⟨fun y h => h y,fun y h => ⟨y,h⟩⟩

-- @2667 任取一个实参，将上两步接起来，可把每一个全称真送到至少一次真。|第 149 页 10·25。若要取消对象前提，须另论是否允许没有取值。
theorem through (a : A) : Passage A :=
  fun P h => (parameter P).2 a ((parameter P).1 a h)

-- @2667 对所有谓词都准从全称推出存在，等价于该类型非空。|用真常项就读出必要条件。没有把非空放入量词定义。
theorem needsOne : Passage A ↔ Nonempty A :=
  ⟨fun h => let ⟨x,_⟩ := h (fun _ => True) (fun _ => trivial); ⟨x⟩,
   fun ⟨x⟩ => through x⟩

-- @2667 如果有全称到存在的过渡，处处为假就排掉处处为真。|原理 10·251。拿到一个实例才会有矛盾。
theorem incompatibleUniversals (h : Passage A) : NotBoth A := by
  intro P no yes
  obtain ⟨x,p⟩ := h P yes
  exact no x p

-- @2667 由两个全称不能并存得到任一类与补类不同。|原理 22·351。把不可能逐点成立的条件当作待检验的谓词。
theorem notOwnComplement (h : NotBoth A) : Diff A := by
  intro P
  apply h (fun x => (¬ P x) ↔ P x)
  intro x e
  have n : ¬ P x := fun p => e.mpr p p
  exact n (e.mp n)

-- @2667 若域 A 上任一谓词都不与其否定处处等值，则空类和全类在 A 上不处处等值。|原理 24·1。从补类那条取全类为例。空个体域上不能省去前提。
theorem distinctTop (h : Diff A) : ¬ ∀ _ : A, False ↔ True :=
  fun same => h (fun _ => True) fun x =>
    ⟨fun _ => trivial, fun yes _ => (same x).mpr yes⟩

-- @2667 没有成员与外延恰好是空类等价。|原理 24·51。无需先断言类型中有个体。
theorem emptyIff (P : A → Prop) : (¬ ∃ x, P x) ↔ ∀ x, P x ↔ False :=
  ⟨fun no x => ⟨fun p => no ⟨x,p⟩,False.elim⟩,fun h ⟨x,p⟩ => (h x).mp p⟩

-- @2667 若域 A 上任一谓词从全称成立都能推出存在实例，且「A 至少有一项」满足排中律，则 A 至少有一项。|原理 24·52 回指的较长路线。末步明列对这个存在句作双重否定消去的条件。
theorem universalHasMember (h : Passage A)
    (d : (∃ _ : A, True) ∨ ¬ ∃ _ : A, True) : ∃ _ : A, True := by
  have z := distinctTop (notOwnComplement (incompatibleUniversals h))
  exact d.resolve_right fun no => z (fun x => ((emptyIff _).mp no x).symm)

-- @2667 在空域上，任一谓词都容许对给定的 y 从全称得到该例，也可从该例推出存在。「全称蕴含存在」「全都不满足就不可能全都满足」「谓词和它的否定不可能处处等价」这三条通则却都不成立。|对原理第 239 页实变项的解释作对照。参数位置量化后，与有名称可填的情形不同。
theorem noArgument : (∀ P : Empty → Prop,
      (∀ y, (∀ x, P x) → P y) ∧ (∀ y, P y → ∃ x, P x)) ∧
    ¬ Passage Empty ∧ ¬ NotBoth Empty ∧ ¬ Diff Empty :=
  ⟨parameter,(fun h => let ⟨x⟩ := needsOne.mp h; nomatch x),
    fun h => h (fun _ => True) (fun x => nomatch x) (fun _ => trivial),
    fun h => h (fun _ => True) (fun x => nomatch x)⟩

-- @2667 个体只有一个时，过渡成立，能找到两个外延不同的类。|卷一第 220 页。上层的两个取值可以共用同一个个体域。再多的个体不能单凭这条过渡取出。
theorem oneObject : Passage Unit ∧ (∀ a b : Unit, a = b) ∧
    ∃ P Q : Unit → Prop, ¬ ∀ x, P x ↔ Q x := by
  exact ⟨through (),fun _ _ => rfl,fun _ => False, fun _ => True,
    distinctTop (notOwnComplement (incompatibleUniversals (through ())))⟩

-- @2667 过渡也容许至少两个不同的个体。|特意换成布尔域，检验 24·52 不能读成恰好一个。
theorem manyObjects : Passage Bool ∧ ∃ a b : Bool, a ≠ b :=
  ⟨through false, false, true, Bool.false_ne_true⟩

-- @2685 空域的谓词仍有且只有一个外延。|第 204 页。把谓词视作函数，按外延认同。「没有个体」不等于一个性质变量的值也没有。
theorem onePredicate :
    ∃ f : Empty → Prop, ∀ g : Empty → Prop, g = f :=
  ⟨fun _ => True,fun _ => funext (fun x => nomatch x)⟩

/- 《数学原理》卷一第二版，附录 B，653–654 页。
   星号 89·16 的证明中 (3) 和 (4) 两步。用普通外延表示类，
   哪些关于类的性质可以参与检验，留作一个单独的参数。 -/

def addOne (p : A → Prop) (y : A) (z : A) : Prop := p z ∨ z = y
def part (p q : A → Prop) := ∀ x, p x → q x
def misses (p q : A → Prop) := ∃ x, p x ∧ ¬ q x
def grows (K : (A → Prop) → Prop) :=
  K (fun _ => False) ∧ ∀ p y, K p → K (addOne p y)

-- @2714 α 有成员在 β 外，α 包含在 β 加 y 里面，α 仍可能不等于 β 加 y。|二版 654 页 89·16 证明第 (3) 行。两种颜色各取一个，令 y 是红色。这里的包含容许相等。
theorem printedThree : ∃ (p q : Bool → Prop) (y : Bool),
    misses p q ∧ part p (addOne q y) ∧ p ≠ addOne q y := by
  refine ⟨fun z => z = true,fun z => z = false,true,
    ⟨true,rfl,Ne.symm Bool.false_ne_true⟩,fun _ e => .inr e,?_⟩
  intro e
  have h : addOne (fun z => z = false) true false := .inl rfl
  rw [← e] at h
  exact Bool.false_ne_true h

-- @2714 若 α 有成员不属 β，且 α 包含在 β 添入 y 所得的类中，则 y 属于 α，并且 α 等于 β 添入 y 所得的类当且仅当 β 包含于 α。|加上这个条件能补这一步。若只想说 y 在 α 中，则无须加。
theorem conditionThree {p q : A → Prop} {y : A}
    (m : misses p q) (s : part p (addOne q y)) :
    p y ∧ (p = addOne q y ↔ part q p) := by
  obtain ⟨x,h,n⟩ := m
  have v : p y := ((s x h).resolve_left n) ▸ h
  refine ⟨v,fun e x u => e.symm ▸ (show addOne q y x from .inl u),?_⟩
  intro t
  funext z
  apply propext
  exact ⟨s z,fun h => h.elim (t z) (fun e => e.symm ▸ v)⟩

def allPlaces (_ : Place) := True
def exceptStart (x : Place) := x ≠ a 0

-- @2714 远处取同一真值的性质组成的那一族含空类，任一成员添一点后还在族中。|第 653 页给出这两项要求。这里把上一节用过的性质拿来作类。
theorem growsAvailable : grows Available :=
  ⟨constant False, fun _ y h => boolean h (singleton y) Or⟩

-- @2714 远处取同一真值的类组成的族含空类，容许逐点添加。族中不收第一列 α，收去掉第一列起点后的全域 β。α 有成员在 β 外。把这一点添回 β，所得的类仍在族中，含尽 α 且不等于 α。|二版 654 页第 (4) 行的遗传步骤。这里 μ 取 Available，α 是第一列，β 是只缺首项的全体。没有声称可在分支类型论的指定阶写出这个 μ。
theorem printedFour : grows Available ∧ ¬ Available First ∧
    Available exceptStart ∧ misses First exceptStart ∧
    Available (addOne exceptStart (a 0)) ∧ First ≠ addOne exceptStart (a 0) ∧
    ¬ misses First (addOne exceptStart (a 0)) := by
  have v : Available exceptStart :=
    ⟨1,True,fun x h => ⟨fun _ => trivial,fun _ e => Nat.not_succ_le_zero 0 (show 1 ≤ level (a 0) from e ▸ h)⟩⟩
  refine ⟨growsAvailable,fun w => noFirst ⟨⟨First,w⟩,fun _ => Iff.rfl⟩,
    v,⟨a 0,trivial,fun z => z rfl⟩,growsAvailable.2 _ _ v,?_,?_⟩
  · intro e
    have h : addOne exceptStart (a 0) (r 0) := .inl (by intro z; cases z)
    exact (show First (r 0) from e.symm ▸ h)
  rintro ⟨(_|_|_),f,n⟩
  · rename_i i
    cases i with
    | zero => exact n (.inr rfl)
    | succ _ => exact n (.inl (fun e => Nat.succ_ne_zero _ (Place.a.inj e)))
  · exact f
  · exact f

def inductiveIn (bank : ((A → Prop) → Prop) → Prop) (p : A → Prop) :=
  ∀ K, bank K → grows K → K p

def cut (p q : A → Prop) (x : A) := p x ∧ q x
def testOn (K : (A → Prop) → Prop) (p : A → Prop) :=
  fun q => K (cut p q)

-- @2714 若对每一项都有它属于 α 或不属于 α，且 K 收空类、对添加一点封闭，则由「与 α 的交属于 K」选出的类族也有这两项性质。|每一点先分它在不在 α 中。只用 α 在逐点的可判性。
theorem cutGrows (p : A → Prop) (d : ∀ x, p x ∨ ¬ p x)
    (K : (A → Prop) → Prop) (g : grows K) :
    grows (testOn K p) := by
  unfold testOn
  constructor
  · change K (fun x => p x ∧ False)
    simpa using g.1
  intro q y h
  rcases d y with u|v
  · have e : cut p (addOne q y) = addOne (cut p q) y := by
      funext x; apply propext
      constructor
      · rintro ⟨a,b|b⟩
        · exact .inl ⟨a,b⟩
        · exact .inr b
      · rintro (⟨a,b⟩|rfl)
        · exact ⟨a,.inl b⟩
        · exact ⟨u,.inr rfl⟩
    rw [e]
    exact g.2 _ y h
  have e : cut p (addOne q y) = cut p q := by
    funext x; apply propext
    constructor
    · rintro ⟨a,b⟩
      exact ⟨a,b.resolve_right (fun e => v (e ▸ a))⟩
    exact fun a => ⟨a.1, .inl a.2⟩
  rw [e]; exact h

-- @2714 若 p 是 q 的子类，每一项都属于 p 或不属于 p，性质库中每个含空类且对添加一点封闭的检验 K 换成「与 p 的交属于 K」后仍在库内，且 q 对该库归纳，那么 p 对该库也归纳。|二版 654 页 89·17 的一种条件证明。只须确保原来就准用且容许添加的 K，可以同 α 取交来检验。未消除阶的限制。
theorem subsetTest {bank : ((A → Prop) → Prop) → Prop} {p q : A → Prop}
    (u : part p q) (d : ∀ x, p x ∨ ¬ p x)
    (admits : ∀ K, bank K → grows K → bank (testOn K p))
    (h : inductiveIn bank q) : inductiveIn bank p := by
  intro K ok g
  have m : K (cut p q) := h _ (admits K ok g) (cutGrows p d K g)
  have e : cut p q = p :=
    funext fun x => propext ⟨And.left,fun t => ⟨t,u x t⟩⟩
  exact e ▸ m

-- @2714 假定排中律，并允许使用所有检验。若 p 非归纳而 q 归纳，便至少有一项属于 p 而不属于 q。|二版 654 页 89·16 的全域外延读法。用排中律找出不在 γ 中的见证。
theorem fullTest (em : ∀ b : Prop, b ∨ ¬ b) {p q : A → Prop}
    (n : ¬ inductiveIn (fun _ => True) p)
    (h : inductiveIn (fun _ => True) q) : misses p q := by
  apply (em _).resolve_right
  intro m
  exact n (subsetTest (fun x t => (em _).resolve_right (fun k => m ⟨x,t,k⟩))
    (fun _ => em _) (fun _ _ _ => trivial) h)

-- @2714 若可表示的子类包括空类并对添加一点封闭，且「可表示」属于所选的性质库，那么按该库检验为归纳的任一类 p 都可由某个 d 表示。|设低层类含空类而且对添一项封闭，高层能检验「有低层代表」。那么通过高层归纳的类都有低层代表。
theorem represented {bank : ((A → Prop) → Prop) → Prop}
    {p : A → Prop} (r : grows (fun q => ∃ d, Presents sat q d))
    (k : bank (fun q => ∃ d, Presents sat q d))
    (h : inductiveIn bank p) : ∃ d, Presents sat p d := h _ k r

/- 一个有限观察的范围。除问这个类是否远处取定同一真值，
   还可以任看有限多个位置。只对远处真值取定的类约束观察。 -/

def Visible (K : (Place → Prop) → Prop) :=
  ∃ l : List Place, ∀ p q, Available p → Available q →
    (∀ x, x ∈ l → (p x ↔ q x)) → (K p ↔ K q)

-- @2714 任一位置是否入类，都是可用的检验。|把这个位置列入名单就够。名单不要求互异。
theorem lookHere (x : Place) : Visible (fun p => p x) :=
  ⟨[x],fun _ _ _ _ h => h _ (by simp)⟩

-- @2714 有无低层代表也是可用的检验。|这里只需在有代表的两个类上答案相同，故取空名单。低层正是远处取同一真值的类。
theorem visibleAvailable : Visible Available :=
  ⟨[],fun _ _ a b _ => ⟨fun _ => b,fun _ => a⟩⟩

-- @2714 对这批检验作任意二元真值运算仍可用。|同时给出两份有限名单。
theorem logic {K H : (Place → Prop) → Prop}
    (k : Visible K) (h : Visible H) (op : Prop → Prop → Prop) :
    Visible (fun p => op (K p) (H p)) := by
  obtain ⟨l,u⟩ := k
  obtain ⟨r,v⟩ := h
  refine ⟨l ++ r,fun p q a b e => ?_⟩
  have uk := u p q a b (fun x g => e x (List.mem_append_of_mem_left r g))
  have vh := v p q a b (fun x g => e x (List.mem_append_of_mem_right l g))
  change op (K p) (H p) ↔ op (K q) (H q)
  rw [propext uk,propext vh]

-- @2714 若在可用的类中，检验 K 的结果由某张有限位置名单上的取值决定，则对任意固定位置 x，「给类添上 x 再作 K 检验」的结果也由某张有限位置名单上的取值决定。|所加的位置任给，与是否在名单中无关。
theorem afterAdd {K : (Place → Prop) → Prop} (h : Visible K) (x : Place) :
    Visible (fun p => K (addOne p x)) := by
  obtain ⟨l,u⟩ := h
  refine ⟨l,fun p q a b e => u _ _ (growsAvailable.2 p x a)
    (growsAvailable.2 q x b) ?_⟩
  intro z f
  unfold addOne
  rw [e z f]

-- @2714 限制到任何有低层代表的 α，所得的新检验仍在范围中。|正是用这条性质调用 subsetTest。它未必容许任意的 α。
theorem visibleCut {K : (Place → Prop) → Prop} (h : Visible K)
    {p : Place → Prop} (a : Available p) : Visible (testOn K p) := by
  obtain ⟨l,u⟩ := h
  refine ⟨l,fun q r b c e => u _ _ (boolean a b And) (boolean a c And) ?_⟩
  intro z f
  unfold cut
  rw [e z f]

-- @2714 任意可用检验若收空类且容许逐项添加，就得收下全体位置。|同它观察的那张有限名单上的项全都添完，所见已同全体相同。没有用归纳数遍历全体位置。
theorem passAll : inductiveIn Visible allPlaces := by
  rintro K ⟨l,v⟩ g
  have b : ∀ r : List Place, ∃ p, Available p ∧ K p ∧ ∀ x, x ∈ r → p x := by
    intro r
    induction r with
    | nil => exact ⟨_,growsAvailable.1,g.1,by simp⟩
    | cons x r ih =>
      obtain ⟨p,a,k,s⟩ := ih
      refine ⟨_,growsAvailable.2 p x a,g.2 p x k,?_⟩
      intro y f
      rcases List.mem_cons.mp f with e|u
      · exact .inr e
      · exact .inl (s _ u)
  obtain ⟨p,a,k,s⟩ := b l
  exact (v p allPlaces a (constant True)
    (fun x h => ⟨fun _ => trivial,fun _ => s x h⟩)).mp k

-- @2714 全体通过而子类第一列不通过。把「有低层代表」改问到第一列的交上，新检验已超出范围。|二版 654 页。反例只针对这里指定的有限观察范围，不能代替对书中三阶类全体的分析。
theorem firstFails : inductiveIn Visible allPlaces ∧ part First allPlaces ∧
    ¬ inductiveIn Visible First ∧ ¬ Visible (testOn Available First) := by
  have t : ¬ inductiveIn Visible First :=
    fun h => printedFour.2.1 (h _ visibleAvailable growsAvailable)
  refine ⟨passAll,fun _ _ => trivial, t, ?_⟩
  intro v
  have d : ∀ x, First x ∨ ¬ First x := by
    intro x
    cases x <;> simp [First]
  have k : Available (cut First allPlaces) := passAll _ v (cutGrows _ d _ growsAvailable)
  have u : cut First allPlaces = First := by
    funext x
    simp [cut,allPlaces]
  exact printedFour.2.1 (u ▸ k)

-- @2714 对逐点可判的 α，通过这批归纳检验恰好等于 α 有低层代表，也恰好等于允许把所有检验限制到它上面。|「允许」是说限制后仍可用。取全体位置作 γ，故不指定有限大小的上界。
theorem exactRange (p : Place → Prop) (d : ∀ x, p x ∨ ¬ p x) :
    (inductiveIn Visible p ↔ Available p) ∧
    (Available p ↔ ∀ K, Visible K → Visible (testOn K p)) := by
  have a : inductiveIn Visible p → Available p :=
    fun h => h _ visibleAvailable growsAvailable
  have b : Available p → ∀ K, Visible K → Visible (testOn K p) :=
    fun h _ ok => visibleCut ok h
  have c : (∀ K, Visible K → Visible (testOn K p)) → inductiveIn Visible p :=
    fun v => subsetTest (fun _ _ => trivial) d (fun K ok _ => v K ok) passAll
  exact ⟨⟨a,fun h => c (b h)⟩,⟨b,fun h => a (c h)⟩⟩

-- @2714 同一层检验下，从 a 到 b 再从 b 到 c，可以直接传给 c。|二版 650 页 90·17 的处理。R 可有分支。这里仅看遗传条件，按导言暂省起点在关系域中的条件。
theorem relay (family : (A → Prop) → Prop) (R : A → A → Prop)
    (a b c : A) :
    let reaches := fun x y => ∀ P, family P →
      (∀ i j, R i j → P i → P j) → P x → P y
    reaches a b → reaches b c → reaches a c :=
  fun ab bc P v next aP => bc P v next (ab P v next aP)

-- @2714 一个并可以对后继封闭，每一个组成部分却都不封闭。|二版新导言第 xliv 页。0 和 1 对调时，取两个单元类为例。
theorem combined :
    let holds := fun P : Bool → Prop => ∀ i, P i → P (!i)
    (¬ holds (fun i => i = false)) ∧ (¬ holds (fun i => i = true)) ∧
    holds (fun i => i = false ∨ i = true) := by
  exact ⟨fun h => Bool.false_ne_true (h false rfl).symm,
    fun h => Bool.false_ne_true (h true rfl), fun i _ => by cases i <;> decide⟩

end Recheck.Functions
