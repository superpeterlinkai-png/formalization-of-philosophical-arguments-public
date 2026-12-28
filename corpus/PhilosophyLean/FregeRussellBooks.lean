import PhilosophyLean.FregeRussell

/-!
《算术基础》(1884) 和《数学哲学导论》(1920, 第二版) 的论证重建。
依德文节号和英文各章的例证定位。补写的推导和后加的例子详见各节。
§§55–57 追问如何从数词所在的语句中认出作为对象的数。下文先区分所计对象 A 与
数值 B。§77 把零本身放在概念下时，这里取 B = A。罗素第 II 章的类的类
可由谓词给出，取 B = (A → Prop) → Prop。两个设定何时支持“还有后继”见下。
-/

namespace PhilosophyLean.Frege.Book
open PhilosophyLean.Frege
universe u v
variable {A : Type u} {B : Type v}

/- 《算术基础》§§3–4。按证明追到初始真理，分别记普遍的逻辑律、
   属于某个领域的一般律和个别事实。尚非起点的判断没有 initial 值。
   树表示已成立的推理。引入依赖专门论证的定义时，展开式与论证定义
   可用的命题各占一枝。两类二前提过渡是本书读者采用的记法。 -/
inductive Origin where
  | logic
  | law
  | fact

structure Calculus (P : Type u) where
  initial : P → Option Origin
  introduces : P → P → P → Prop
  combines : P → P → P → Prop

inductive ProofTree {P : Type u} (S : Calculus P) : P → Type u
  | root {p k} : S.initial p = some k → ProofTree S p
  | define {b w p} : S.introduces b w p → ProofTree S b → ProofTree S w → ProofTree S p
  | infer {a b p} : S.combines a b p → ProofTree S a → ProofTree S b → ProofTree S p

def cited {P : Type u} {S : Calculus P} {p : P} : ProofTree S p → P → Prop
  | .root (p := a) _ => fun x => x = a
  | .define _ l r => fun x => cited l x ∨ cited r x
  | .infer _ l r => fun x => cited l x ∨ cited r x

def restsOn {P : Type u} {S : Calculus P} (bases : P → Prop) {p : P} (t : ProofTree S p) :=
  ∀ q, cited t q → bases q

def grounded {P : Type u} (S : Calculus P) (bases : P → Prop) (p : P) :=
  ∃ t : ProofTree S p, restsOn bases t

def Analytic {P : Type u} (S : Calculus P) (p : P) :=
  grounded S (fun q => S.initial q = some Origin.logic) p

def Apriori {P : Type u} (S : Calculus P) (p : P) :=
  grounded S (fun q => S.initial q ≠ some Origin.fact) p

def Aposteriori {P : Type u} (S : Calculus P) (p : P) :=
  Nonempty (ProofTree S p) ∧ ∀ t : ProofTree S p, ∃ q, cited t q ∧ S.initial q = some Origin.fact

def Synthetic {P : Type u} (S : Calculus P) (p : P) :=
  Nonempty (ProofTree S p) ∧ ∀ t : ProofTree S p, ∃ q, cited t q ∧ S.initial q ≠ some Origin.logic

/-- §§2–4, pp. 2–5, §12, p. 17. The tree includes any grounds needed to introduce definitions.
Its terminal premises have a single source each. A special general law would suffice for the a
priori classification but does not itself count as a logical law. -/
theorem logicalGroundsAreGeneral :
    ∀ (P : Type u) (S : (Calculus P)) (p : P), (Analytic S p) → (Apriori S p) ∧ ¬Aposteriori S p := by
  intro P S p h
  obtain ⟨t,ht⟩ := h
  have excludes (q : P) (hq : cited t q) : S.initial q ≠ some Origin.fact := by
    rw [ht q hq]
    intro e
    cases e
  refine ⟨⟨t,excludes⟩,?_⟩
  intro posterior
  obtain ⟨q,c,f⟩ := posterior.2 t
  exact excludes q c f

/-- §3, pp. 3–4, §12, p. 17. The restriction to a judgment with grounds respects Frege’s
refusal in §3 to classify an error in these terms. The inference to a particular cited fact
uses classical logic. -/
theorem factsIndispensable :
    ∀ (P : Type u) (S : (Calculus P)) (p : P), (Nonempty ((ProofTree S p))) → ((Aposteriori S p) ↔
      ¬Apriori S p) := by
  intro P S p hasProof
  constructor
  · rintro h ⟨t,ht⟩
    obtain ⟨q,hq,f⟩ := h.2 t
    exact ht q hq f
  · intro none
    refine ⟨hasProof,fun t => ?_⟩
    exact Classical.byContradiction fun h => none ⟨t,fun q c e => h ⟨q,c,e⟩⟩

/- §6。将莱布尼茨三项定义代回，留下加一时移括号这一步。 -/
theorem leibnizStep (op : A → A → A) (one two three four : A)
    (d₂ : two = op one one) (d₃ : three = op two one) (d₄ : four = op three one) :
    op two two = four ↔ op two (op one one) = op (op two one) one := by
  rw [d₄, d₃, d₂]

/-- §6, pp. 7–8. The added law is the form with final argument one used on p. 8. Its instance
at two and one supplies the line Frege inserts between the substitutions on p. 7. -/
theorem fourByUnitStep :
    ∀ (A : Type u) (add : A → A → A) (one two three four : A), two = (add one one) → three = (add
      two one) → four = (add three one) → (∀ (a b : A), (add a ((add b one))) = (add ((add a b))
      one)) → (add two two) = four := by
  intro A add one two three four d₂ d₃ d₄ step
  exact (leibnizStep add one two three four d₂ d₃ d₄).mpr (step two one)

/-- §10, pp. 14–16. The readings are indexed by sample depth. Only the increase is retained
from Frege’s example. He goes on to point out that the formation of numbers, unlike the
succession of strata, may afford a proof. -/
theorem temperatureBelowObservedDepth :
    ∀ (T : Type u) (warmer : T → T → Prop) (reading : Nat → T) (d : Nat), (∀ (t : T), ¬warmer t t)
      → (∀ (i : Nat), i < d → (warmer ((reading (i + 1))) ((reading i)))) → (∃ (t : T), (warmer t
      ((reading d)))) → (∃ (rise level : Nat → T), (∀ (i : Nat), i ≤ d → (rise i) = (reading i) ∧
      (level i) = (reading i)) ∧ (∀ (i : Nat), i ≤ d → (warmer ((rise (i + 1))) ((rise i)))) ∧
      ¬(warmer ((level (d + 1))) ((level d)))) := by
  intro T warmer reading d irref rises above
  obtain ⟨hot,h⟩ := above
  let fill (x : T) (i : Nat) := if i ≤ d then reading i else x
  refine ⟨fill hot,fill (reading d),fun i hi => ⟨if_pos hi,if_pos hi⟩,?_,?_⟩
  · intro i hi
    dsimp only [fill]
    rw [if_pos hi]
    by_cases hlt : i < d
    · rw [if_pos (show i+1 ≤ d from hlt)]
      exact rises i hlt
    · have e : i = d := by omega
      subst i
      rw [if_neg (Nat.not_succ_le_self d)]
      exact h
  · dsimp only [fill]
    rw [if_neg (Nat.not_succ_le_self d),if_pos (Nat.le_refl d)]
    exact irref _

/-- §§18–54. 一个共同的概念可有相异实例。若抹掉区别的标记充当完整的一一对应，
任意两个实例就须相同。§§43–46 的记号 1 与计数对象由此分开。 -/
theorem constantMarkFails {F : A → Prop} {x y : A}
    (hx : F x) (hy : F y) (hne : x ≠ y) (mark : A → B)
    (same : ∀ a b, F a → F b → mark a = mark b) :
    ¬ (∀ a b, F a → F b → mark a = mark b → a = b) :=
  fun faithful => hne (faithful x y hx hy (same x y hx hy))

def without (F : A → Prop) (a : A) : A → Prop := fun x => F x ∧ x ≠ a

/-- §§55–73. 不同解释的共同条件。除非给出具体构造，下文以 count 与 criterion
作为参数。criterion 只比较两个数，尚未给出“恺撒是否等于这个数”的判准。 -/
structure Counting (A : Type u) (B : Type v) where
  count : (A → Prop) → B
  criterion : ∀ F G, count F = count G ↔ Equinumerous F G

def extensionCounting (A : Type u) : Counting A ((A → Prop) → Prop) where
  count := numberExtension
  criterion _ _ := ⟨equinumerousOfEqualNumberExtensions, equalNumberExtensions⟩

/-- §56, p. 68, using §§68–73, pp. 79–87. Substitute the very same concept on both sides.
Identity matching forces any two numbers attributed to it to coincide. The existence premise
is supplied separately, and the proof selects representatives by choice. -/
theorem numericalAttributionIsSingleValued :
    ∀ (A : Type u) (B : Type v) (has : (A → Prop) → B → Prop), (∀ (F : A → Prop), ∃ (a : B), (has
      F a)) → ((∀ (F G : A → Prop) (a b : B), (has F a) → (has G b) → (a = b ↔ (Equinumerous F
      G))) ↔ (∃ (C : (Counting A B)), ∀ (F : A → Prop) (a : B), (has F a) ↔ a = (Counting.count C
      F))) := by
  intro A B has total
  constructor
  · intro criterion
    let value := fun F => Classical.choose (total F)
    have atF (F) : has F (value F) := Classical.choose_spec (total F)
    refine ⟨⟨value,fun F G => criterion F G _ _ (atF F) (atF G)⟩,fun F a => ?_⟩
    constructor
    · intro h
      exact (criterion F F a (value F) h (atF F)).mpr
        (((extensionCounting A).criterion F F).mp rfl)
    · rintro rfl
      exact atF F
  · rintro ⟨C,h⟩ F G a b fa gb
    rw [(h F _).mp fa,(h G _).mp gb]
    exact C.criterion F G

theorem subEquality {F : A → Prop} {x y : Subtype F} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

/-- 把任意双向唯一关系转为函数。这里只选择已经证明存在且唯一的像。 -/
noncomputable def imageOf {X Y : Type u} (m : Matching X Y) (x : X) : Y :=
  Classical.choose (m.hasRight x)

theorem atImage {X Y : Type u} (m : Matching X Y) (x : X) :
    m.relates x (imageOf m x) := Classical.choose_spec (m.hasRight x)

theorem imageInjective {X Y : Type u} (m : Matching X Y) {x y : X}
    (e : imageOf m x = imageOf m y) : x = y :=
  m.uniqueLeft (atImage m x) (e.symm ▸ atImage m y : m.relates y (imageOf m x))

theorem imageOnto {X Y : Type u} (m : Matching X Y) (y : Y) : ∃ x, imageOf m x = y := by
  obtain ⟨x,h⟩ := m.hasLeft y
  exact ⟨x,m.uniqueRight (atImage m x) h⟩

def graph {X Y : Type u} (f : X → Y) (inj : ∀ {x y}, f x = f y → x = y)
    (onto : ∀ y, ∃ x, f x = y) : Matching X Y where
  relates x y := f x = y
  hasRight _ := ⟨_,rfl⟩
  hasLeft := onto
  uniqueRight := fun h k => h.symm.trans k
  uniqueLeft := fun h k => inj (h.trans k.symm)

/- §78(5) 的两个方向。删点前先交换两个像，让欲删的点恰好对应。 -/
noncomputable def swap (a b x : A) : A := by
  letI := Classical.propDecidable
  exact if x = a then b else if x = b then a else x

theorem swapTwice (a b x : A) : swap a b (swap a b x) = x := by
  by_cases ha : x = a
  · subst x
    by_cases eq : b = a
    · subst b
      simp [swap]
    · simp [swap, eq]
  · by_cases hb : x = b
    · subst x
      simp [swap,ha]
    · simp [swap,ha,hb]

theorem cancelPoint {F G : A → Prop} {a b : A} (ha : F a) (hb : G b)
    (h : Equinumerous F G) : Equinumerous (without F a) (without G b) := by
  obtain ⟨m⟩ := h
  let a₀ : Subtype F := ⟨a,ha⟩
  let b₀ : Subtype G := ⟨b,hb⟩
  let s := swap (imageOf m a₀) b₀
  let f := fun x => s (imageOf m x)
  have inv (x) : s (s x) = x := swapTwice _ _ _
  have inj {x y} (e : f x = f y) : x = y :=
    imageInjective m ((inv _).symm.trans ((congrArg s e).trans (inv _)))
  have ab : f a₀ = b₀ := by simp [f,s,swap]
  let g : Subtype (without F a) → Subtype F := fun x => ⟨x.val,x.property.1⟩
  have miss (x : Subtype (without F a)) : (f (g x)).val ≠ b := by
    intro e
    have eq : f (g x) = b₀ := subEquality e
    exact x.property.2 (congrArg Subtype.val (inj (eq.trans ab.symm)))
  let cut : Subtype (without F a) → Subtype (without G b) :=
    fun x => ⟨(f (g x)).val,(f (g x)).property,miss x⟩
  refine ⟨graph cut ?_ ?_⟩
  · intro x y e
    have eq : f (g x) = f (g y) := subEquality (by have h := congrArg Subtype.val e; exact h)
    exact subEquality (by have h := congrArg Subtype.val (inj eq); exact h)
  · intro y
    let z : Subtype G := ⟨y.val,y.property.1⟩
    obtain ⟨x,hx⟩ := imageOnto m (s z)
    have eq : f x = z := (congrArg s hx).trans (inv z)
    have ne : x.val ≠ a := by
      intro e
      have e' : x = a₀ := subEquality e
      exact y.property.2 (congrArg Subtype.val (eq.symm.trans ((congrArg f e').trans ab)))
    exact ⟨⟨x.val,x.property,ne⟩, subEquality (by have h := congrArg Subtype.val eq; exact h)⟩

theorem restorePoint {F G : A → Prop} {a b : A} (ha : F a) (hb : G b)
    (h : Equinumerous (without F a) (without G b)) : Equinumerous F G := by
  letI := Classical.propDecidable
  obtain ⟨m⟩ := h
  let g : Subtype (without G b) → Subtype G := fun y => ⟨y.val,y.property.1⟩
  let f : Subtype F → Subtype G := fun x =>
    if e : x.val = a then ⟨b,hb⟩ else g (imageOf m ⟨x.val,x.property,e⟩)
  have hit (x : Subtype F) : (f x).val = b ↔ x.val = a := by
    by_cases e : x.val = a
    · simp [f,e]
    · simp only [f,dif_neg e]
      exact ⟨fun h' => False.elim ((imageOf m ⟨x.val,x.property,e⟩).property.2 h'),
             fun h' => False.elim (e h')⟩
  refine ⟨graph f ?_ ?_⟩
  · intro x y e
    by_cases ex : x.val = a
    · have ey := (hit y).mp ((congrArg Subtype.val e.symm).trans ((hit x).mpr ex))
      exact subEquality (ex.trans ey.symm)
    · have ey : y.val ≠ a := fun hy =>
        ex ((hit x).mp ((congrArg Subtype.val e).trans ((hit y).mpr hy)))
      simp only [f,dif_neg ex,dif_neg ey] at e
      have im : imageOf m ⟨x.val,x.property,ex⟩ = imageOf m ⟨y.val,y.property,ey⟩ :=
        subEquality (by have h := congrArg Subtype.val e; exact h)
      exact subEquality (by have h := congrArg Subtype.val (imageInjective m im); exact h)
  · intro y
    by_cases ey : y.val = b
    · exact ⟨⟨a,ha⟩,subEquality (((hit ⟨a,ha⟩).mpr rfl).trans ey.symm)⟩
    · obtain ⟨x,hx⟩ := imageOnto m ⟨y.val,y.property,ey⟩
      refine ⟨⟨x.val,x.property.1⟩,?_⟩
      simp only [f,dif_neg x.property.2]
      exact subEquality (by have h := congrArg Subtype.val hx; exact h)

namespace Counting
variable (C : Counting A B)
def zero : B := C.count (fun x => x ≠ x)
def Next (m n : B) : Prop :=
  ∃ (F : A → Prop) (a : A), F a ∧ C.count (without F a) = m ∧ C.count F = n

theorem zeroIff (F : A → Prop) : C.count F = C.zero ↔ ∀ a, ¬ F a := by
  rw [zero,C.criterion]
  constructor
  · rintro ⟨m⟩ a ha
    obtain ⟨y,_⟩ := m.hasRight ⟨a,ha⟩
    exact y.property rfl
  · intro h
    have e : F = (fun x => x ≠ x) := by
      funext x
      exact propext ⟨fun hx => False.elim (h x hx),fun hx => False.elim (hx rfl)⟩
    exact (C.criterion _ _).mp (congrArg C.count e)

theorem noBeforeZero {m : B} : ¬ C.Next m C.zero := by
  rintro ⟨F,x,hx,_,h⟩
  exact (C.zeroIff F).mp h x hx

theorem preceding (F : A → Prop) (h : C.count F ≠ C.zero) : ∃ m, C.Next m (C.count F) := by
  apply Classical.byContradiction
  intro bad
  exact h ((C.zeroIff F).mpr (fun x hx => bad ⟨_,F,x,hx,rfl,rfl⟩))

theorem nextUnique {m n k : B} (s : C.Next m n) (t : C.Next m k) : n = k := by
  obtain ⟨F,a,ha,fa,rfl⟩ := s
  obtain ⟨G,b,hb,gb,rfl⟩ := t
  exact (C.criterion F G).mpr (restorePoint ha hb ((C.criterion _ _).mp (fa.trans gb.symm)))

theorem previousUnique {m n k : B} (s : C.Next m k) (t : C.Next n k) : m = n := by
  obtain ⟨F,a,ha,rfl,fa⟩ := s
  obtain ⟨G,b,hb,rfl,gb⟩ := t
  exact (C.criterion _ _).mpr (cancelPoint ha hb ((C.criterion F G).mp (fa.trans gb.symm)))

/-- §53、§§74–75. 把存在说成对概念的数量断言。 -/
theorem existsIff (F : A → Prop) : (∃ x, F x) ↔ C.count F ≠ C.zero := by
  constructor
  · rintro ⟨x,h⟩ e
    exact (C.zeroIff F).mp e x h
  · intro h
    exact Classical.byContradiction fun hn =>
      h ((C.zeroIff F).mpr fun a ha => hn ⟨a,ha⟩)

theorem singletonStep (a : A) : C.Next C.zero (C.count (fun x => x = a)) :=
  ⟨fun x => x = a,a,rfl,(C.zeroIff _).mpr (fun _ h => h.2 h.1),rfl⟩

/-- §§77–78(1–4). 当 B = A 时可以取 a = 0。 -/
theorem oneIff (a : A) (F : A → Prop) :
    C.count F = C.count (fun x => x = a) ↔ (∃ x, F x) ∧ ∀ x y, F x → F y → x = y := by
  constructor
  · intro eq
    obtain ⟨m⟩ := (C.criterion _ _).mp eq
    obtain ⟨x,_⟩ := m.hasLeft ⟨a,rfl⟩
    refine ⟨⟨x.val,x.property⟩,?_⟩
    intro b c hb hc
    have e : imageOf m ⟨b,hb⟩ = imageOf m ⟨c,hc⟩ :=
      subEquality ((imageOf m ⟨b,hb⟩).property.trans (imageOf m ⟨c,hc⟩).property.symm)
    exact congrArg Subtype.val (imageInjective m e)
  · rintro ⟨⟨b,hb⟩,unique⟩
    exact C.nextUnique ⟨F,b,hb,(C.zeroIff _).mpr fun x h =>
      h.2 (unique x b h.1 hb),rfl⟩ (C.singletonStep a)
end Counting

/-- §22, pp. 28–29, cf. §46, pp. 59–60. The complete games are given as distinct groups of
cards. The argument needs only their distinctness. It does not specify the conventions for a
game or the point values in Skat. -/
theorem packAndCompleteGames :
    ∀ (A : Type u) (first second : A → Prop), first ≠ second → (∀ (x : A), (∃ (game : A → Prop),
      (game = first ∨ game = second) ∧ (game x)) ↔ (first x) ∨ (second x)) ∧ (numberExtension (fun
      (game : A → Prop) => game = first ∨ game = second)) ≠ (numberExtension (fun (pack : A →
      Prop) => pack = (fun (x : A) => (first x) ∨ (second x)))) := by
  intro A first second diff
  constructor
  · intro x
    constructor
    · rintro ⟨game,h,hx⟩
      rcases h with rfl | rfl
      · exact Or.inl hx
      · exact Or.inr hx
    · rintro (h|h)
      · exact ⟨first,Or.inl rfl,h⟩
      · exact ⟨second,Or.inr rfl,h⟩
  · intro eq
    let pack := fun x => first x ∨ second x
    let games := fun f : A → Prop => f = first ∨ f = second
    have uniq := (((extensionCounting (A → Prop)).oneIff pack games).mp eq).2
    exact diff (uniq first second (Or.inl rfl) (Or.inr rfl))

/- §§79–81. 严格的“跟随”从直接后继开始；把起点放回去才得到包含自身的系列。
   量化所有遗传性质，不以 Nat 上的路径长定义。 -/
def Hereditary (R : B → B → Prop) (P : B → Prop) : Prop :=
  ∀ x y, P x → R x y → P y

def Follows (R : B → B → Prop) (x y : B) : Prop :=
  ∀ P : B → Prop, (∀ z, R x z → P z) → Hereditary R P → P y

def Reach (R : B → B → Prop) (x y : B) : Prop := x = y ∨ Follows R x y

variable {R : B → B → Prop} {x y z : B}
theorem edge (e : R x y) : Follows R x y := fun _ first _ => first y e

theorem followStep (p : Follows R x y) (e : R y z) : Follows R x z :=
  fun P first step => step y z (p P first step) e

theorem reachStep (p : Reach R x y) (e : R y z) : Follows R x z := by
  rcases p with rfl | p
  · exact edge e
  · exact followStep p e

theorem reachInduction (p : Reach R x y) (P : B → Prop) (base : P x)
    (step : Hereditary R P) : P y := by
  rcases p with rfl | p
  · exact base
  · exact p P (fun z e => step x z base e) step

theorem followsTrans (p : Follows R x y) (q : Follows R y z) : Follows R x z :=
  q (Follows R x) (fun _ e => followStep p e) (fun _ _ a b => followStep a b)

/-- §86. 每一严格跟随的对象都有直接前项，故跨越无直接前项的极限点需要另一种序。 -/
theorem lastEdge (p : Follows R x y) : ∃ z, Reach R x z ∧ R z y := by
  apply p (fun y => ∃ z, Reach R x z ∧ R z y)
  · exact fun _ e => ⟨x,Or.inl rfl,e⟩
  · rintro _ _ ⟨a,h,e⟩ f
    exact ⟨_,Or.inr (reachStep h e),f⟩

theorem prepend (e : R x y) (p : Reach R y z) : Follows R x z := by
  rcases p with rfl | p
  · exact edge e
  · exact followsTrans (edge e) p

namespace Counting
variable (C : Counting A B)
def Finite (n : B) := Reach C.Next C.zero n

theorem finiteNext {m n} (hm : C.Finite m) (e : C.Next m n) : C.Finite n :=
  Or.inr (reachStep hm e)

theorem noCycle {n} (hn : C.Finite n) : ¬ Follows C.Next n n := by
  apply reachInduction hn (fun x => ¬ Follows C.Next x x)
  · intro cycle
    obtain ⟨_,_,e⟩ := lastEdge cycle
    exact C.noBeforeZero e
  · intro d a hd e cyc
    obtain ⟨k,p,f⟩ := lastEdge cyc
    have eq := C.previousUnique e f
    subst k
    exact hd (prepend e p)

/-- §83 的关键等式。先由最后一步的唯一性识别前项，再以无环性排除 a。 -/
theorem cutSegment {d a} (ha : C.Finite a) (e : C.Next d a) :
    without (fun x => Reach C.Next x a) a = (fun x => Reach C.Next x d) := by
  funext x
  apply propext
  constructor
  · rintro ⟨h,ne⟩
    obtain ⟨z,p,f⟩ := lastEdge (h.resolve_left ne)
    exact (C.previousUnique f e) ▸ p
  · intro p
    refine ⟨Or.inr (reachStep p e),?_⟩
    intro eq
    subst x
    exact C.noCycle ha (reachStep p e)
end Counting

section ObjectNumbers
variable (C : Counting A A)
def one := C.count (fun x => x = C.zero)
theorem afterZero {a} (h : C.Next C.zero a) : a = one C :=
  C.nextUnique h (C.singletonStep C.zero)

def nextCount (n : A) := C.count (fun x => Reach C.Next x n)

/-- §§82–83. 归纳命题须同时记录有限性，才能在传递一步时调用无环性。 -/
theorem noLast {n} (hn : C.Finite n) : C.Next n (nextCount C n) := by
  suffices h : C.Finite n ∧ C.Next n (nextCount C n) from h.2
  apply reachInduction hn (fun x => C.Finite x ∧ C.Next x (nextCount C x))
  · refine ⟨Or.inl rfl, _,C.zero,Or.inl rfl,(C.zeroIff _).mpr ?_,rfl⟩
    intro x hx
    obtain ⟨_,_,e⟩ := lastEdge (hx.1.resolve_left hx.2)
    exact C.noBeforeZero e
  · intro d a hd e
    have ha := C.finiteNext hd.1 e
    refine ⟨ha,fun x => Reach C.Next x a,a,Or.inl rfl,?_,rfl⟩
    rw [C.cutSegment ha e]
    exact C.nextUnique hd.2 e

/-- §84. 以直接后继把全体有限数和除零外的有限数配对。 -/
theorem shiftFinite : Equinumerous C.Finite (without C.Finite C.zero) := by
  refine ⟨{ relates := fun x y => C.Next x.val y.val
            hasRight := ?_
            hasLeft := ?_
            uniqueRight := fun e f => subEquality (C.nextUnique e f)
            uniqueLeft := fun e f => subEquality (C.previousUnique e f) }⟩
  · intro x
    have e := noLast C x.property
    refine ⟨⟨_,C.finiteNext x.property e,?_⟩,e⟩
    intro h
    exact C.noBeforeZero (h ▸ e)
  · intro y
    obtain ⟨z,p,e⟩ := lastEdge (y.property.1.resolve_left (Ne.symm y.property.2))
    exact ⟨⟨z,p⟩,e⟩

theorem infiniteCount : C.Next (C.count C.Finite) (C.count C.Finite) ∧
    ¬ C.Finite (C.count C.Finite) := by
  have e : C.Next (C.count C.Finite) (C.count C.Finite) :=
    ⟨C.Finite,C.zero,Or.inl rfl,((C.criterion _ _).mpr (shiftFinite C)).symm,rfl⟩
  exact ⟨e,fun h => C.noCycle h (edge e)⟩
end ObjectNumbers

/-- §§94–96. 在自然数中陈述要求不能生成见证。把论域移到整数后给出解。 -/
theorem subtractionExample : (¬ ∃ x : Nat, x+3 = 2) ∧ ∃ x : Int, x+3 = 2 := by
  constructor
  · rintro ⟨x,h⟩
    omega
  · exact ⟨-1,by decide⟩

/-- §§96–97. 对第二个要求直接检验不相容性。 -/
theorem conflictingSigns : ¬ ∃ x : Int, x + 1 = 2 ∧ x + 2 = 1 := by
  rintro ⟨x,h,k⟩
  omega

/-- §§97–103. 依 §100 的乘法规则给出一个整数坐标的局部模型。
两根不同，故方程的可满足性不足以使“那个平方根”成为唯一描述。 -/
def complexTimes (a b : Int × Int) :=
  (a.1*b.1 - a.2*b.2, a.1*b.2 + a.2*b.1)

def rootMinusOne (a : Int × Int) := complexTimes a a = (-1,0)

theorem twoRoots : (∃ x, rootMinusOne x) ∧
    ¬ (∀ x y, rootMinusOne x → rootMinusOne y → x = y) := by
  have p : rootMinusOne (0,1) := by unfold rootMinusOne; decide
  have q : rootMinusOne (0,-1) := by unfold rootMinusOne; decide
  exact ⟨⟨_,p⟩,fun h => (by decide : ((0,1) : Int × Int) ≠ (0,-1)) (h _ _ p q)⟩

/-- §101. 用有序对时，等式的两边可以分取实部和虚部。 -/
theorem realAndImaginary {a b c d : Int} :
    (a,b) = (c,d) ↔ a = c ∧ b = d := by
  constructor
  · exact fun e => ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- §§104、106–109. 对数的所有述谓可互换，恰好等于概念间有双向唯一对应。 -/
theorem recognition (C : Counting A B) (F G : A → Prop) :
    (∀ P : B → Prop, P (C.count F) ↔ P (C.count G)) ↔ Equinumerous F G := by
  rw [← C.criterion]
  exact ⟨fun h => (h (fun x => C.count F = x)).mp rfl,fun e _ => by rw [e]⟩
end PhilosophyLean.Frege.Book

namespace PhilosophyLean.Russell.Book
open PhilosophyLean.Frege PhilosophyLean.Frege.Book PhilosophyLean.Russell
universe u v w
variable {A : Type u} {B : Type v} {D : Type w}

/- I，第 5–8 页。罗素先列三项原始概念和五条原始命题，再用不同的进列解释数、零与后继。 -/
structure Arithmetic (A : Type u) where
  numbers : A → Prop
  first : A
  succ : A → A
  start : numbers first
  closed : ∀ x, numbers x → numbers (succ x)
  cancel : ∀ x y, numbers x → numbers y → succ x = succ y → x = y
  firstMissed : ∀ x, numbers x → succ x ≠ first
  induction : ∀ P : A → Prop, P first →
    (∀ x, numbers x → P x → P (succ x)) → ∀ x, numbers x → P x

/-- I. 任意起点和正步幅都满足五条，涵盖以 100 起算和偶数两个例子。 -/
def progression (k d : Nat) (hd : 0 < d) : Arithmetic Nat where
  numbers x := ∃ i, x = k + d*i
  first := k
  succ x := x+d
  start := ⟨0,by simp⟩
  closed := by
    rintro _ ⟨i,rfl⟩
    exact ⟨i+1,by rw [Nat.mul_succ,← Nat.add_assoc]⟩
  cancel _ _ _ _ := Nat.add_right_cancel
  firstMissed := by
    rintro _ ⟨i,rfl⟩
    change k + d*i + d ≠ k
    have hn := Nat.zero_le (d*i)
    omega
  induction := by
    rintro P init step _ ⟨i,rfl⟩
    induction i with
    | zero => simpa using init
    | succ i ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact step _ ⟨i,rfl⟩ ih
-- I，第 7 页。以一百起算和取全体偶数。
def shiftedSeries := progression 100 1 (by decide)
def evenSeries := progression 0 2 (by decide)

/-- I, pp. 7–8. On p. 7 Russell explains why the fourth axiom holds when the series begins at
100. Here we also compute the successor of 100 in his second example, where each step adds
two. -/
theorem numbersFromOneHundred :
    (Arithmetic.first shiftedSeries) = 100 ∧ ¬(Arithmetic.numbers shiftedSeries 99) ∧
      (Arithmetic.numbers shiftedSeries 100) ∧ (∀ (x : Nat), (Arithmetic.numbers shiftedSeries x)
      → (Arithmetic.succ shiftedSeries x) ≠ 100) ∧ (Arithmetic.first evenSeries) = 0 ∧
      (Arithmetic.numbers evenSeries 100) ∧ (Arithmetic.succ shiftedSeries 100) = 101 ∧
      (Arithmetic.succ evenSeries 100) = 102 := by
  refine ⟨rfl,?_,⟨0,rfl⟩,shiftedSeries.firstMissed,rfl,⟨50,rfl⟩,rfl,rfl⟩
  rintro ⟨i,h⟩
  omega

/- II. 以相似类的全体划分诸类。III 中的后继必须连空外延都能接受，
   所以此处以谓词类型表示候选数，并另用 IsNumber 限定已实现的基数。 -/
abbrev Bundle (A : Type u) := (A → Prop) → Prop
def IsNumber (n : Bundle A) := ∃ F, numberExtension F = n

theorem classTest (F G : A → Prop) :
    numberExtension F G ↔ numberExtension G = numberExtension F :=
  (extensionCounting A).criterion G F |>.symm

theorem overlapIsEquality {m n : Bundle A} (hm : IsNumber m) (hn : IsNumber n)
    (h : ∃ F, m F ∧ n F) : m = n := by
  obtain ⟨M,rfl⟩ := hm
  obtain ⟨N,rfl⟩ := hn
  obtain ⟨F,h₁,h₂⟩ := h
  exact ((classTest M F).mp h₁).symm.trans ((classTest N F).mp h₂)

/- III. 后继的类定义依 XIII 的明确措辞。取出一项后的类须属于原数。
   对有实例的后继，这与弗雷格 §76 的关系定义相合。 -/
def nilNumber (A : Type u) : Bundle A := (extensionCounting A).zero
def increment (n : Bundle A) : Bundle A := fun F => ∃ a, F a ∧ n (without F a)
def Posterity (z : A) (s : A → A) (x : A) :=
  ∀ P : A → Prop, P z → (∀ a, P a → P (s a)) → P x
def InductiveNumber (n : Bundle A) := Posterity (nilNumber A) increment n

theorem posterityReach (z : A) (s : A → A) (x : A) :
    Posterity z s x ↔ Reach (fun a b => s a = b) z x := by
  constructor
  · intro h
    exact h _ (Or.inl rfl) (fun _ p => Or.inr (reachStep p rfl))
  · intro h P init step
    exact reachInduction h P init (by rintro a _ ha rfl; exact step a ha)

theorem zeroClass (G : A → Prop) : nilNumber A G ↔ ∀ a, ¬ G a :=
  (classTest _ G).trans ((extensionCounting A).zeroIff G)

theorem incrementNeverZero (n : Bundle A) : increment n ≠ nilNumber A := by
  intro e
  have h := (zeroClass (fun _ : A => False)).mpr (fun _ => id)
  rw [← e] at h
  obtain ⟨_,bad,_⟩ := h
  exact bad

theorem incrementTest (F G : A → Prop) :
    increment (numberExtension F) G ↔
    (extensionCounting A).Next (numberExtension F) (numberExtension G) := by
  constructor
  · rintro ⟨a,ha,h⟩
    exact ⟨G,a,ha,(classTest _ _).mp h,rfl⟩
  · rintro ⟨H,a,ha,hm,hn⟩
    have eq : numberExtension H = numberExtension G := hn
    obtain ⟨m⟩ := equinumerousOfEqualNumberExtensions eq
    obtain ⟨b,_⟩ := m.hasRight ⟨a,ha⟩
    exact ⟨b.val,b.property,(classTest F _).mpr
      ((equalNumberExtensions (cancelPoint b.property ha ⟨m.reverse⟩)).trans hm)⟩

def plusPoint (F : A → Prop) (a : A) := fun x => F x ∨ x = a

theorem incrementRealized (F : A → Prop) (a : A) (ha : ¬ F a) :
    increment (numberExtension F) = numberExtension (plusPoint F a) := by
  have back : without (plusPoint F a) a = F := by
    funext x
    exact propext ⟨fun h => h.1.resolve_right h.2,
      fun h => ⟨Or.inl h,fun e => ha (e ▸ h)⟩⟩
  have t : (extensionCounting A).Next (numberExtension F)
      (numberExtension (plusPoint F a)) :=
    ⟨plusPoint F a,a,Or.inr rfl,congrArg numberExtension back,rfl⟩
  funext G
  apply propext
  rw [incrementTest,classTest]
  constructor
  · exact fun h => (extensionCounting A).nextUnique h t
  · intro e
    rw [e]
    exact t

/-- 用一个对象域内的无穷互异序列作无穷公理的充分条件。
第 III、XIII 章的论证不允许在计数途中更换个体类型。 -/
def Supply (F : A → Prop) :=
  ∃ f : Nat → A, (∀ i j, f i = f j → i = j) ∧ ∀ i, ¬ F (f i)

theorem representFinite (inf : Supply (fun _ : A => False)) {n : Bundle A}
    (h : InductiveNumber n) : ∃ F, numberExtension F = n ∧ Supply F := by
  apply h (fun k => ∃ F, numberExtension F = k ∧ Supply F)
  · refine ⟨fun _ => False,?_,inf⟩
    exact ((extensionCounting A).zeroIff _).mpr (fun _ => id)
  · rintro _ ⟨F,rfl,f,inj,avoid⟩
    refine ⟨_,(incrementRealized F (f 0) (avoid 0)).symm,fun i => f (i+1),?_,?_⟩
    · exact fun i j e => Nat.succ.inj (inj _ _ e)
    · intro i h'
      exact (Nat.succ_ne_zero i) (inj _ _ (h'.resolve_left (avoid _)))

theorem incrementCancel (inf : Supply (fun _ : A => False)) {n m : Bundle A}
    (hn : InductiveNumber n) (hm : InductiveNumber m) (e : increment n = increment m) :
    n = m := by
  obtain ⟨F,rfl,f,_,miss⟩ := representFinite inf hn
  obtain ⟨G,rfl,_⟩ := representFinite inf hm
  have h : increment (numberExtension F) (plusPoint F (f 0)) := by
    rw [incrementRealized F _ (miss 0)]
    exact (classTest _ _).mpr rfl
  have s := (incrementTest _ _).mp h
  rw [e] at h
  exact (extensionCounting A).previousUnique s ((incrementTest _ _).mp h)

theorem inductiveStep {n : Bundle A} (h : InductiveNumber n) : InductiveNumber (increment n) :=
  fun P init step => step n (h P init step)

/-- III 回到 I。前三章的自然数定义在同一对象类型内有无穷供应时满足五条。 -/
def cardinalArithmetic (inf : Supply (fun _ : A => False)) : Arithmetic (Bundle A) where
  numbers := InductiveNumber
  first := nilNumber A
  succ := increment
  start := fun _ init _ => init
  closed _ := inductiveStep
  cancel _ _ := incrementCancel inf
  firstMissed n _ := incrementNeverZero n
  induction := by
    intro P p step n h
    exact (h (fun m => InductiveNumber m ∧ P m) ⟨fun _ init _ => init,p⟩
      (fun m u => ⟨inductiveStep u.1,step m u.1 u.2⟩)).2

/- IV–VI. 以类型本身为所取的关系域；若只涉及部分个体，先取子类型。 -/
structure Serial (R : A → A → Prop) : Prop where
  diverse : ∀ x, ¬ R x x
  trans : ∀ {x y z}, R x y → R y z → R x z
  connected : ∀ x y, x ≠ y → R x y ∨ R y x

def square (R : A → A → Prop) (x z : A) := ∃ y, R x y ∧ R y z

theorem asymmetricSquare (R : A → A → Prop) :
    (∀ x y, R x y → ¬ R y x) ↔ ∀ x, ¬ square R x x := by
  constructor
  · rintro h x ⟨y,p,q⟩
    exact h x y p q
  · exact fun h x y p q => h x ⟨y,p,q⟩

theorem Serial.asymmetric {R : A → A → Prop} (s : Serial R) :
    ∀ x y, R x y → ¬ R y x :=
  (asymmetricSquare R).mpr (by rintro x ⟨y,p,q⟩; exact s.diverse x (s.trans p q))

/-- V. 一个给定自变量 y 所配的值 x 唯一时，描述函数的断言化成普通述谓。
    关系方向依原书，以值在前、变元在后。 -/
def OneMany (R : A → B → Prop) := ∀ ⦃x z y⦄, R x y → R z y → x = z

theorem descriptiveFunction {R : A → B → Prop} (h : OneMany R) {x y}
    (v : R x y) (P : A → Prop) : descriptionHolds (fun a => R a y) P ↔ P x := by
  rw [← threeClausesIffDescription]
  exact ⟨fun k => k.2.2 x v,fun p =>
    ⟨⟨x,v⟩,fun _ _ ha hb => h ha hb,fun _ ha => (h v ha) ▸ p⟩⟩

structure Correlator (R : A → A → Prop) (S : B → B → Prop) where
  map : A → B
  inj : ∀ {x y}, map x = map y → x = y
  onto : ∀ b, ∃ a, map a = b
  respects : ∀ x y, R x y ↔ S (map x) (map y)

variable {R : A → A → Prop} {S : B → B → Prop} {T : D → D → Prop}

def Correlator.compose (f : Correlator R S) (g : Correlator S T) : Correlator R T where
  map x := g.map (f.map x)
  inj e := f.inj (g.inj e)
  onto z := by
    obtain ⟨y,rfl⟩ := g.onto z
    obtain ⟨x,rfl⟩ := f.onto y
    exact ⟨x,rfl⟩
  respects x y := (f.respects x y).trans (g.respects _ _)

noncomputable def Correlator.reverse (c : Correlator R S) : Correlator S R where
  map b := Classical.choose (c.onto b)
  inj := by
    intro b d e
    exact (Classical.choose_spec (c.onto b)).symm.trans
      ((congrArg c.map e).trans (Classical.choose_spec (c.onto d)))
  onto a := ⟨c.map a,c.inj (Classical.choose_spec (c.onto _))⟩
  respects a b := by
    rw [c.respects,Classical.choose_spec (c.onto a),Classical.choose_spec (c.onto b)]

theorem Correlator.transfer (c : Correlator R S) (r : Serial R) : Serial S where
  diverse := by
    intro b
    obtain ⟨x,rfl⟩ := c.onto b
    exact fun h => r.diverse x ((c.respects _ _).mpr h)
  trans := by
    intro a b d
    obtain ⟨x,rfl⟩ := c.onto a
    obtain ⟨y,rfl⟩ := c.onto b
    obtain ⟨z,rfl⟩ := c.onto d
    rw [← c.respects,← c.respects,← c.respects]
    exact r.trans
  connected := by
    intro a b h
    obtain ⟨x,rfl⟩ := c.onto a
    obtain ⟨y,rfl⟩ := c.onto b
    rw [← c.respects,← c.respects]
    exact r.connected x y (fun e => h (congrArg _ e))

/-- VI. 对同一底域上的诸关系给出关系数的相等判准。 -/
def relationNumber (R : A → A → Prop) := fun S : A → A → Prop => Nonempty (Correlator R S)

theorem relationNumberIff (R Q : A → A → Prop) :
    relationNumber R = relationNumber Q ↔ Nonempty (Correlator R Q) := by
  constructor
  · intro e
    change relationNumber R Q
    rw [e]
    exact ⟨⟨id,fun h => h,fun a => ⟨a,rfl⟩,fun _ _ => Iff.rfl⟩⟩
  · rintro ⟨f⟩
    funext U
    apply propext
    constructor
    · rintro ⟨g⟩
      exact ⟨f.reverse.compose g⟩
    · rintro ⟨g⟩
      exact ⟨f.compose g⟩

/- VII. 比作为关系、无最大项的下段、复数的有序对解释。 -/
def ratio (m n x y : Nat) := n*x = m*y

theorem ratioOneOne {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    OneMany (ratio m n) ∧ OneMany (fun y x => ratio m n x y) :=
  ⟨fun _ _ _ e f => Nat.mul_left_cancel hn (e.trans f.symm),
   fun _ _ _ e f => Nat.mul_left_cancel hm (e.symm.trans f)⟩

def Segment (R : A → A → Prop) (F : A → Prop) :=
  (∀ x y, R x y → F y → F x) ∧ ∀ x, F x → ∃ y, F y ∧ R x y
def Included (F G : A → Prop) := ∀ x, F x → G x
def logicalSum (M : (A → Prop) → Prop) := fun x => ∃ F, M F ∧ F x

theorem compareSegments (r : Serial R) {F G} (f : Segment R F) (g : Segment R G) :
    Included F G ∨ Included G F := by
  by_cases h : ∃ a, F a ∧ ¬ G a
  · obtain ⟨a,fa,ga⟩ := h
    right
    intro x gx
    have ne : x ≠ a := fun e => ga (e ▸ gx)
    rcases r.connected x a ne with xa | ax
    · exact f.1 _ _ xa fa
    · exact False.elim (ga (g.1 _ _ ax gx))
  · exact Or.inl fun x fx => Classical.byContradiction fun nx => h ⟨x,fx,nx⟩

/-- VII. 一族下段的并仍是下段，并且是包含序的最小上界。此处允许空段与全段。 -/
theorem segmentSup {M : (A → Prop) → Prop} (h : ∀ F, M F → Segment R F) :
    Segment R (logicalSum M) ∧
    (∀ F, M F → Included F (logicalSum M)) ∧
    (∀ G, (∀ F, M F → Included F G) → Included (logicalSum M) G) := by
  refine ⟨⟨?_,?_⟩,fun F hf x fx => ⟨F,hf,fx⟩,?_⟩
  · rintro x y xy ⟨F,hf,fy⟩
    exact ⟨F,hf,(h F hf).1 x y xy fy⟩
  · rintro x ⟨F,hf,fx⟩
    obtain ⟨y,fy,xy⟩ := (h F hf).2 x fx
    exact ⟨y,⟨F,hf,fy⟩,xy⟩
  · rintro G upper x ⟨F,hf,fx⟩
    exact upper F hf x fx

/-- 有序对乘法在整数坐标的子例上给出 i² = −1。 -/
abbrev pairTimes := complexTimes

theorem imaginaryUnit : pairTimes (0,1) (0,1) = (-1,0) := by decide

/- VIII. 每个满足 I 的系统都与标准进列相似。索引不参与 II 的“数”的定义。 -/
namespace Arithmetic
variable (H : Arithmetic A)

def term : Nat → A
  | 0 => H.first
  | n+1 => H.succ (term n)

theorem termNumber (n : Nat) : H.numbers (H.term n) := by
  induction n with
  | zero => exact H.start
  | succ n ih => exact H.closed _ ih

theorem termInj {i j} (h : H.term i = H.term j) : i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => exact False.elim ((H.firstMissed _ (H.termNumber j)) h.symm)
  | succ i ih =>
    cases j with
    | zero => exact False.elim ((H.firstMissed _ (H.termNumber i)) h)
    | succ j =>
      exact congrArg Nat.succ (ih (H.cancel _ _ (H.termNumber i) (H.termNumber j) h))

theorem termOnto (x) (hx : H.numbers x) : ∃ i, H.term i = x := by
  apply H.induction (fun a => ∃ i, H.term i = a) ⟨0,rfl⟩ _ x hx
  rintro _ _ ⟨i,rfl⟩
  exact ⟨i+1,rfl⟩

def adjacency (x y : Subtype H.numbers) := H.succ x.val = y.val

def standard : Correlator (fun i j : Nat => i+1 = j) H.adjacency where
  map i := ⟨H.term i,H.termNumber i⟩
  inj h := H.termInj (congrArg Subtype.val h)
  onto := by
    intro x
    obtain ⟨n,h⟩ := H.termOnto x.val x.property
    exact ⟨n,subEquality h⟩
  respects i j := ⟨fun e => congrArg H.term e,fun h => H.termInj (i:=i+1) (j:=j) h⟩

theorem progressionsSimilar (K : Arithmetic B) :
    Nonempty (Correlator H.adjacency K.adjacency) :=
  ⟨H.standard.reverse.compose K.standard⟩

theorem reflexiveClass : Equinumerous H.numbers (without H.numbers H.first) := by
  let f : Subtype H.numbers → Subtype (without H.numbers H.first) :=
    fun x => ⟨H.succ x.val,H.closed _ x.property,H.firstMissed _ x.property⟩
  refine ⟨graph f ?_ ?_⟩
  · intro x y e
    exact subEquality (H.cancel _ _ x.property y.property (congrArg Subtype.val e))
  · intro y
    obtain ⟨i,h⟩ := H.termOnto y.val y.property.1
    cases i with
    | zero => exact False.elim (y.property.2 h.symm)
    | succ i => exact ⟨⟨_,H.termNumber i⟩,subEquality h⟩
end Arithmetic

theorem diagonal (f : A → A → Prop) : ¬ (∀ P : A → Prop, ∃ x, f x = P) := by
  intro onto
  obtain ⟨a,h⟩ := onto (fun x => ¬ f x x)
  have e : f a a ↔ ¬ f a a := Iff.of_eq (congrFun h a)
  have ne : ¬ f a a := fun p => e.mp p p
  exact ne (e.mpr ne)

/- IX. 把 2 移到末尾。用 Nat 含零的底域，最大项判别与起始编号无关。 -/
def toEnd (k x y : Nat) := x ≠ k ∧ (y = k ∨ x < y)
def usual (x y : Nat) := x < y

theorem movedOrder (k : Nat) : Serial (toEnd k) := by
  constructor
  · intro x h
    unfold toEnd at h
    omega
  · intro x y z h g
    unfold toEnd at *
    omega
  · intro x y h
    unfold toEnd
    omega

theorem rearranged : relationNumber usual ≠ relationNumber (toEnd 2) := by
  intro e
  obtain ⟨c⟩ := (relationNumberIff _ _).mp e
  obtain ⟨i,h⟩ := c.onto 2
  exact ((c.respects i (i+1)).mp (Nat.lt_succ_self i)).1 h

def WellOrdered (R : A → A → Prop) := Serial R ∧
  ∀ P : A → Prop, (∃ x, P x) → ∃ x, P x ∧ ∀ y, P y → ¬ R y x

theorem transfiniteInduction (w : WellOrdered R) (P : A → Prop)
    (step : ∀ x, (∀ y, R y x → P y) → P x) (x : A) : P x := by
  apply Classical.byContradiction
  intro nx
  obtain ⟨a,na,first⟩ := w.2 (fun z => ¬ P z) ⟨x,nx⟩
  exact na (step a (fun y ya => Classical.byContradiction fun ny => first y ny ya))

/- X. 边界的前项恰是由该类确定的段。 -/
def Boundary (R : A → A → Prop) (F : A → Prop) (b : A) :=
  ∀ x, R x b ↔ ∃ y, F y ∧ R x y

theorem boundaryUnique {F : A → Prop} {a b} (r : Serial R)
    (ha : Boundary R F a) (hb : Boundary R F b) : a = b := by
  apply Classical.byContradiction
  intro h
  rcases r.connected a b h with ab | ba
  · exact r.diverse a ((ha _).mpr ((hb _).mp ab))
  · exact r.diverse b ((hb _).mpr ((ha _).mp ba))

theorem maximumOrLimit (r : Serial R) {F : A → Prop} {b} (h : Boundary R F b) :
    (F b ∧ ∀ x, F x → ¬ R b x) ∨
    ((¬ F b) ∧ (∀ x, F x → R x b) ∧ ∀ x, R x b → ∃ y, F y ∧ R x y) := by
  have cap : ∀ x, F x → ¬ R b x := fun x hx e => r.diverse b ((h _).mpr ⟨x,hx,e⟩)
  by_cases hb : F b
  · exact Or.inl ⟨hb,cap⟩
  · refine Or.inr ⟨hb,?_,fun x => (h x).mp⟩
    intro x fx
    exact (r.connected x b (fun e => hb (e ▸ fx))).resolve_right (cap x fx)

/- XI. 按本章末的序区间定义处理内点。给出复合封闭以及相关映射的连续性；
   不借助度量。 -/
def Interval (R : A → A → Prop) (l r x : A) := R l x ∧ R x r
def ContinuousAt (R : A → A → Prop) (S : B → B → Prop) (f : A → B) (x : A) :=
  ∀ l r, Interval S l r (f x) → ∃ a b, Interval R a b x ∧
    ∀ y, Interval R a b y → Interval S l r (f y)

theorem continuousComposite {f : A → B} {g : B → D} {x}
    (hf : ContinuousAt R S f x) (hg : ContinuousAt S T g (f x)) :
    ContinuousAt R T (fun y => g (f y)) x := by
  intro l r inside
  obtain ⟨u,v,h,i⟩ := hg l r inside
  obtain ⟨a,b,p,q⟩ := hf u v h
  exact ⟨a,b,p,fun y hy => i _ (q _ hy)⟩

theorem correlatorContinuous (c : Correlator R S) (x : A) : ContinuousAt R S c.map x := by
  intro l r h
  obtain ⟨a,rfl⟩ := c.onto l
  obtain ⟨b,rfl⟩ := c.onto r
  exact ⟨a,b,⟨(c.respects _ _).mpr h.1,(c.respects _ _).mpr h.2⟩,
    fun _ p => ⟨(c.respects _ _).mp p.1,(c.respects _ _).mp p.2⟩⟩

/- XII. 选择关系与被选成员集合。先证等价关系，再单列实际选择所用的公理。 -/
def Selector (F : A → B → Prop) (s : A → B) := ∀ i, F i (s i)
def ProductNonzero (F : A → B → Prop) := ∃ s, Selector F s
def Multiplicative (A : Type u) (B : Type v) :=
  ∀ F : A → B → Prop, (∀ i, ∃ b, F i b) → ProductNonzero F

theorem zeroProduct :
    Multiplicative A B ↔ ∀ F : A → B → Prop,
    (¬ ProductNonzero F) ↔ ∃ i, ∀ b, ¬ F i b := by
  constructor
  · intro h F
    constructor
    · intro bad
      apply Classical.byContradiction
      intro hn
      apply bad (h F ?_)
      intro i
      exact Classical.byContradiction fun none => hn ⟨i,fun b hb => none ⟨b,hb⟩⟩
    · rintro ⟨i,empty⟩ ⟨s,hs⟩
      exact empty _ (hs i)
  · intro h F all
    apply Classical.byContradiction
    intro bad
    obtain ⟨i,empty⟩ := (h F).mp bad
    obtain ⟨b,hb⟩ := all i
    exact empty b hb

theorem chooseSelectors : Multiplicative A B :=
  fun _ h => ⟨fun i => Classical.choose (h i),fun i => Classical.choose_spec (h i)⟩

/-- 选项有交叠时两个选择函数的值域可能相同。例如从两个不同的三元子集中
各选一个，交换二者共有的 0 和 1。 -/
theorem sameSelection :
    ∃ (F : Bool → Nat → Prop) (s t : Bool → Nat),
      F true ≠ F false ∧ Selector F s ∧ Selector F t ∧ s ≠ t ∧
      ∀ b, (∃ i, s i = b) ↔ ∃ i, t i = b := by
  let F := fun i : Bool => fun b : Nat => b ≤ 1 ∨ b = (if i then 2 else 3)
  let s := fun i : Bool => if i then 0 else 1
  let t := fun i : Bool => s (!i)
  refine ⟨F,s,t,?_,?_,?_,?_,?_⟩
  · intro e
    have h : F true 2 := Or.inr rfl
    rw [e] at h
    exact (by decide : ¬ F false 2) h
  · intro i
    cases i <;> exact Or.inl (by decide)
  · intro i
    cases i <;> exact Or.inl (by decide)
  · intro e
    exact (by decide : s true ≠ t true) (congrFun e true)
  · intro b
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨!i,by simp [t]⟩
    · rintro ⟨i,rfl⟩
      exact ⟨!i,rfl⟩

/- XIII. 对象不足的精确分析。对任一归纳数，具有该数的两类若互含一个方向，
   便完全相同。用不同对象作删除点时，须调用 §78(5) 的换点证明。 -/
def Rigid (n : Bundle A) :=
  (∀ F G, n F → Equinumerous G F → n G) ∧
  (∀ F G, n F → n G → Included F G → Included G F)

theorem inductiveRigid {n : Bundle A} (h : InductiveNumber n) : Rigid n := by
  apply h Rigid
  · constructor
    · intro F G hf eq
      exact (classTest _ G).mpr ((equalNumberExtensions eq).trans ((classTest _ F).mp hf))
    · exact fun _ G _ hg _ x hx => False.elim ((zeroClass G).mp hg x hx)
  · intro k ih
    constructor
    · rintro F G ⟨a,fa,ha⟩ ⟨m⟩
      obtain ⟨b,_⟩ := m.hasLeft ⟨a,fa⟩
      exact ⟨b.val,b.property,ih.1 _ _ ha (cancelPoint b.property fa ⟨m⟩)⟩
    · rintro F G ⟨a,fa,ha⟩ ⟨b,gb,hb⟩ sub
      have ga := sub a fa
      have self : Equinumerous G G := equinumerousOfEqualNumberExtensions rfl
      have ka := ih.1 _ _ hb (cancelPoint ga gb self)
      have inc : Included (without F a) (without G a) := fun x t => ⟨sub x t.1,t.2⟩
      intro x gx
      by_cases e : x = a
      · exact e.symm ▸ fa
      · exact (ih.2 _ _ ha ka inc x ⟨gx,e⟩).1

def numeral (A : Type u) : Nat → Bundle A
  | 0 => nilNumber A
  | n+1 => increment (numeral A n)

theorem numeralInductive (A : Type u) (n : Nat) : InductiveNumber (numeral A n) := by
  induction n with
  | zero => exact fun _ z _ => z
  | succ n ih => exact inductiveStep ih

theorem initialFinite (k n : Nat) (hn : n ≤ k) :
    numeral (Fin k) n = numberExtension (fun i : Fin k => i.val < n) := by
  induction n with
  | zero =>
    exact (((extensionCounting (Fin k)).zeroIff _).mpr
      (fun i => Nat.not_lt_zero i.val)).symm
  | succ n ih =>
    let i : Fin k := ⟨n,hn⟩
    rw [numeral,ih (by omega),incrementRealized _ i (Nat.lt_irrefl n)]
    apply congrArg numberExtension
    funext j
    apply propext
    change (j.val < n ∨ j = i) ↔ j.val < n+1
    constructor
    · rintro (hj|rfl)
      · omega
      · exact Nat.lt_succ_self n
    · intro hj
      by_cases e : j.val = n
      · exact Or.inr (Fin.ext e)
      · exact Or.inl (by omega)

theorem exhausted (k : Nat) :
    numeral (Fin k) (k+1) = (fun _ => False) := by
  funext G
  apply propext
  constructor
  · rintro ⟨x,_,h⟩
    let U := fun _ : Fin k => True
    have card : numeral (Fin k) k U := by
      rw [initialFinite k k (Nat.le_refl _),classTest]
      apply congrArg numberExtension
      funext i
      exact propext ⟨fun _ => i.isLt,fun _ => True.intro⟩
    have sub : Included (without G x) U := fun _ _ => True.intro
    exact ((inductiveRigid (numeralInductive (Fin k) k)).2 _ _ h card sub x True.intro).2 rfl
  · exact False.elim

theorem failureAtCapacity (k : Nat) :
    numeral (Fin k) k ≠ numeral (Fin k) (k+1) ∧
    increment (numeral (Fin k) k) = increment (numeral (Fin k) (k+1)) := by
  constructor
  · rw [exhausted,initialFinite k k (Nat.le_refl _)]
    intro e
    have self : numberExtension (fun i : Fin k => i.val < k) (fun i : Fin k => i.val < k) :=
      (classTest _ _).mpr rfl
    rw [e] at self
    exact self
  · change numeral (Fin k) (k+1) = increment (numeral (Fin k) (k+1))
    rw [exhausted]
    funext F
    exact propext ⟨False.elim,by rintro ⟨_,_,h⟩; exact h⟩

theorem nineIndividuals :
    numeral (Fin 9) 9 ≠ numeral (Fin 9) 10 ∧
    increment (numeral (Fin 9) 9) = increment (numeral (Fin 9) 10) :=
  failureAtCapacity 9

theorem noUniversalMembership (member : A → A → Prop) :
    ¬ ∀ P : A → Prop, ∃ y, ∀ x, member x y ↔ P x := by
  intro comp
  apply diagonal (fun y x => member x y)
  intro P
  obtain ⟨y,h⟩ := comp P
  exact ⟨y,funext fun x => propext (h x)⟩

/- XIV，页 147。罗素选择不相容作一种原始联结词，也提到联合为假。此处只展开前者。 -/
def incompatible (p q : Prop) := ¬ (p ∧ q)

theorem incompatibilityBasis (p q : Prop) :
    (incompatible p p ↔ ¬ p) ∧
    (incompatible (incompatible p p) (incompatible q q) ↔ p ∨ q) ∧
    (incompatible p (incompatible q q) ↔ (p → q)) ∧
    (incompatible (incompatible p q) (incompatible p q) ↔ p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [incompatible,hp,hq]

def implies (p q : Prop) := ¬ p ∨ q

theorem detachment {p q : Prop} (h : p) (i : implies p q) : q :=
  i.resolve_left (fun np => np h)

/-- XIV. 第五条推论原则对析取的右项作代换。 -/
theorem liftImplication {p q : Prop} (r : Prop) (h : implies p q) :
    implies (r ∨ p) (r ∨ q) := by
  by_cases t : r ∨ p
  · exact Or.inr (t.elim Or.inl (fun a => Or.inr (detachment a h)))
  · exact Or.inl t
-- 页 149–150 的推导见 Conclusion.ordered_chain。这里把两项蕴涵各自作为已知前提。
theorem implicationChain {p q r : Prop} (pq : implies p q) (qr : implies q r) :
    implies p r := detachment pq (liftImplication (¬ p) qr)

/- XV. 同一变项的全称与存在量化。Darapti 须另有中项实例。 -/
def AllAre (F G : A → Prop) := ∀ x, implies (F x) (G x)
def SomeAre (F G : A → Prop) := ∃ x, F x ∧ G x

theorem universalDual (P : A → Prop) : (∀ x, P x) ↔ ¬ ∃ x, ¬ P x := by
  constructor
  · rintro h ⟨x,p⟩
    exact p (h x)
  · exact fun h x => Classical.byContradiction fun p => h ⟨x,p⟩

theorem darapti {M F G : A → Prop} (mf : AllAre M F) (mg : AllAre M G)
    (existence : ∃ x, M x) : SomeAre F G := by
  obtain ⟨x,hx⟩ := existence
  exact ⟨x,detachment hx (mf x),detachment hx (mg x)⟩

theorem emptyMiddle : ∃ M F G : Bool → Prop, AllAre M F ∧ AllAre M G ∧ ¬ SomeAre F G :=
  ⟨fun _ => False,fun x => x = true,fun x => x = false,fun _ => Or.inl id,
    fun _ => Or.inl id,by rintro ⟨x,rfl,h⟩; cases h⟩

/- XVI–XVII，页 175–180。这里借单元类的数重写描述句。罗素在 XVII 说明如何避开用“一”定义单元类的循环。 -/
theorem descriptionByNumber (F G : A → Prop) (a : A) :
    descriptionHolds F G ↔
    numberExtension F = numberExtension (fun x => x = a) ∧ AllAre F G := by
  rw [← threeClausesIffDescription]
  have h := (extensionCounting A).oneIff a F
  constructor
  · rintro ⟨ex,un,p⟩
    refine ⟨h.mpr ⟨ex,un⟩,?_⟩
    intro x
    exact (Classical.em (F x)).elim (fun f => Or.inr (p x f)) Or.inl
  · rintro ⟨e,g⟩
    exact ⟨(h.mp e).1,(h.mp e).2,fun x fx => detachment fx (g x)⟩
-- XVI，页 179。先否定整句时无王足以使否定为真。把否定移进述谓仍要求有且只有一位王。
theorem kingScope {F : A → Prop} (vacant : ∀ x, ¬ F x) (bald : A → Prop) :
    (¬ descriptionHolds F bald) ∧ ¬ descriptionHolds F (fun x => ¬ bald x) :=
  ⟨emptyDescription vacant _,emptyDescription vacant _⟩

/-- 有唯一实例足以交换否定的辖域。对所有述谓要求可交换的逆向见 RevisitLanguage.scopeForEveryPredicate。 -/
theorem scopeAtUnique {F : A → Prop} (ex : ∃ a, ∀ x, F x ↔ x = a) (P : A → Prop) :
    (¬ descriptionHolds F P) ↔ descriptionHolds F (fun x => ¬ P x) := by
  obtain ⟨a,ha⟩ := ex
  constructor
  · exact fun h => ⟨a,ha,fun p => h ⟨a,ha,p⟩⟩
  · rintro ⟨b,hb,nb⟩ ⟨c,hc,pc⟩
    have e := (hb c).mp ((hc c).mpr rfl)
    exact nb (e ▸ pc)

/- XVII. 保留同外延却有不同内涵的可能。D 是选定层级中谓词的编码；
   sat 是满足关系。Reducible 是显式条件，不从 Lean 的类型理论推出。 -/
def Presents (sat : D → A → Prop) (P : A → Prop) (d : D) := ∀ x, sat d x ↔ P x
def Reducible (sat : D → A → Prop) := ∀ P : A → Prop, ∃ d, Presents sat P d
def ClassPred (sat : D → A → Prop) (K : D → Prop) (P : A → Prop) :=
  ∃ d, Presents sat P d ∧ K d

theorem classInvariant (sat : D → A → Prop) (K : D → Prop) {P Q : A → Prop}
    (eq : ∀ x, P x ↔ Q x) : ClassPred sat K P ↔ ClassPred sat K Q := by
  constructor
  · rintro ⟨d,h,k⟩
    exact ⟨d,fun x => (h x).trans (eq x),k⟩
  · rintro ⟨d,h,k⟩
    exact ⟨d,fun x => (h x).trans (eq x).symm,k⟩

theorem reductionCriterion (sat : D → A → Prop) :
    Reducible sat ↔ ∀ P, ClassPred sat (fun _ => True) P := by
  constructor
  · intro h P
    obtain ⟨d,k⟩ := h P
    exact ⟨d,k,True.intro⟩
  · intro h P
    obtain ⟨d,k,_⟩ := h P
    exact ⟨d,k⟩

/-- 类的类重新解释 II 的“与 F 相似”。若选定层级可表示任意谓词，就能
在类语境中消去表面上的类名，保持原有的基数判断。 -/
theorem numberAsClass {sat : D → A → Prop} (r : Reducible sat) (F G : A → Prop) :
    ClassPred sat (fun d => Equinumerous (sat d) F) G ↔ numberExtension G = numberExtension F := by
  constructor
  · rintro ⟨d,h,eq⟩
    have e : sat d = G := funext fun x => propext (h x)
    rw [← e]
    exact equalNumberExtensions eq
  · intro h
    obtain ⟨d,p⟩ := r G
    refine ⟨d,p,?_⟩
    change Equinumerous (sat d) F
    rw [show sat d = G from funext fun x => propext (p x)]
    exact equinumerousOfEqualNumberExtensions h

/- XVIII. 全称形式的推论在空域仍成立。作为对照，后继的单射性在同一
定义下随个体域变化。两式都未使用个体名字。 -/
theorem formalChain {F G H : A → Prop} (fg : AllAre F G) (gh : AllAre G H) :
    AllAre F H := fun x => implicationChain (fg x) (gh x)

theorem emptyWorld (F G : Empty → Prop) : AllAre F G ∧ ¬ ∃ x, F x :=
  ⟨(fun x => nomatch x),by rintro ⟨x,_⟩; cases x⟩

def CancelLaw (A : Type u) := ∀ n m : Bundle A, InductiveNumber n → InductiveNumber m →
  increment n = increment m → n = m

theorem differentWorlds : CancelLaw Nat ∧ ¬ CancelLaw (Fin 9) := by
  constructor
  · exact fun _ _ => (cardinalArithmetic (A:=Nat)
      ⟨id,fun _ _ e => e,fun _ => id⟩).cancel _ _
  · intro law
    exact nineIndividuals.1 (law _ _ (numeralInductive _ 9)
      (numeralInductive _ 10) nineIndividuals.2)

end PhilosophyLean.Russell.Book

/-!
## 回到《算术基础》§§68、77：哪些外延可在原域中作对象？

以下是现代模型检验。取原域为 Lean 的 Nat，用罗素一节中已定义的类的类给
有限基数编号。先证每个有界概念的数是一个有限编号，再证其余概念可与 Nat
一一配对。于是只需给有限诸数及一个无穷数分配代码。这里用既有的无穷对象域、
自然数归纳和经典选择，不能用这一模型证明算术对逻辑的可还原性。
-/
namespace PhilosophyLean.Frege.Book.ObjectModel
universe u
open PhilosophyLean.Frege PhilosophyLean.Frege.Book PhilosophyLean.Russell.Book

def numbered (E : Bundle Nat) := ∃ n, E = numeral Nat n

theorem boundedNumbered (k : Nat) (F : Nat → Prop) (bound : ∀ x, F x → x < k) :
    numbered (numberExtension F) := by
  induction k generalizing F with
  | zero =>
    exact ⟨0,((extensionCounting Nat).zeroIff F).mpr
      (fun x hx => Nat.not_lt_zero x (bound x hx))⟩
  | succ k ih =>
    by_cases hk : F k
    · let G := without F k
      have gb : ∀ x, G x → x < k := by
        intro x hx
        have a := bound x hx.1
        have b := hx.2
        omega
      obtain ⟨n,e⟩ := ih G gb
      have eq : plusPoint G k = F := by
        funext x
        apply propext
        constructor
        · rintro (g|rfl)
          · exact g.1
          · exact hk
        · intro fx
          by_cases h : x = k
          · exact Or.inr h
          · exact Or.inl ⟨fx,h⟩
      refine ⟨n+1,?_⟩
      rw [numeral,← e,incrementRealized G k (fun h => h.2 rfl),eq]
    · apply ih F
      intro x hx
      have a := bound x hx
      have ne : x ≠ k := fun e => hk (e ▸ hx)
      omega

def Unbounded (F : Nat → Prop) := ∀ k, ∃ x, F x ∧ k ≤ x

theorem unboundedOfOther {F : Nat → Prop} (h : ¬ numbered (numberExtension F)) :
    Unbounded F := by
  intro k
  apply Classical.byContradiction
  intro bad
  apply h (boundedNumbered k F ?_)
  intro x hx
  exact Nat.lt_of_not_ge (fun e => bad ⟨x,hx,e⟩)

theorem leastWitness {P : Nat → Prop} (ex : ∃ x, P x) : ∃ x, P x ∧ ∀ y, P y → x ≤ y := by
  obtain ⟨n,h⟩ := ex
  induction n using Nat.strongInductionOn with
  | ind n ih =>
    by_cases earlier : ∃ j, j < n ∧ P j
    · obtain ⟨j,lt,hj⟩ := earlier
      exact ih j lt hj
    · exact ⟨n,h,fun j hj => Nat.le_of_not_lt (fun lt => earlier ⟨j,lt,hj⟩)⟩

variable {F : Nat → Prop}
noncomputable def leastAbove (h : Unbounded F) (k : Nat) :=
  Classical.choose (leastWitness (h k))

theorem leastAboveSpec (h : Unbounded F) (k : Nat) :
    (F (leastAbove h k) ∧ k ≤ leastAbove h k) ∧
    ∀ y, F y ∧ k ≤ y → leastAbove h k ≤ y :=
  Classical.choose_spec (leastWitness (h k))

noncomputable def listMembers (h : Unbounded F) : Nat → Nat
  | 0 => leastAbove h 0
  | n+1 => leastAbove h (listMembers h n + 1)

theorem listed (h : Unbounded F) (n : Nat) : F (listMembers h n) := by
  cases n with
  | zero => exact (leastAboveSpec h 0).1.1
  | succ n => exact (leastAboveSpec h _).1.1

theorem rising (h : Unbounded F) {i j : Nat} (lt : i < j) :
    listMembers h i < listMembers h j := by
  induction j with
  | zero => exact False.elim (Nat.not_lt_zero i lt)
  | succ j ih =>
    have step : listMembers h j < listMembers h (j+1) := (leastAboveSpec h _).1.2
    by_cases e : i = j
    · exact e.symm ▸ step
    · exact Nat.lt_trans (ih (by omega)) step

theorem listedAll (h : Unbounded F) (x) (hx : F x) : ∃ i, listMembers h i = x := by
  apply Classical.byContradiction
  intro missed
  have under (n : Nat) : listMembers h n < x := by
    have ne : listMembers h n ≠ x := fun e => missed ⟨n,e⟩
    induction n with
    | zero =>
      have le : listMembers h 0 ≤ x := (leastAboveSpec h 0).2 x ⟨hx,Nat.zero_le _⟩
      omega
    | succ n ih =>
      have lt := ih (fun e => missed ⟨n,e⟩)
      have le : listMembers h (n+1) ≤ x := (leastAboveSpec h _).2 x ⟨hx,lt⟩
      omega
  have grows (n : Nat) : n ≤ listMembers h n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.le_trans (Nat.succ_le_succ ih) (rising h (Nat.lt_succ_self n))
  exact Nat.not_lt_of_ge (grows x) (under x)

noncomputable def enumeration (h : Unbounded F) : Matching Nat (Subtype F) := by
  let f := fun n => (⟨listMembers h n,listed h n⟩ : Subtype F)
  refine graph f ?_ ?_
  · intro i j e
    have eq : listMembers h i = listMembers h j := congrArg Subtype.val e
    have a : ¬ i < j := fun l => Nat.ne_of_lt (rising h l) eq
    have b : ¬ j < i := fun l => Nat.ne_of_lt (rising h l) eq.symm
    omega
  · intro x
    obtain ⟨n,e⟩ := listedAll h _ x.property
    exact ⟨n,subEquality e⟩

theorem otherNumberUnique {G : Nat → Prop}
    (h : ¬ numbered (numberExtension F)) (g : ¬ numbered (numberExtension G)) :
    numberExtension F = numberExtension G :=
  equalNumberExtensions ⟨(enumeration (unboundedOfOther h)).reverse.compose
    (enumeration (unboundedOfOther g))⟩

/-- 编码只在数外延上要求单射。有限数 n 暂取 n+1，无有限编号的数取 0。 -/
noncomputable def code (E : Bundle Nat) : Nat := by
  letI := Classical.propDecidable
  exact if h : numbered E then Classical.choose h + 1 else 0

theorem codeTest (F G : Nat → Prop) :
    code (numberExtension F) = code (numberExtension G) ↔
    numberExtension F = numberExtension G := by
  refine ⟨?_,fun h => congrArg code h⟩
  intro e
  by_cases hf : numbered (numberExtension F)
  · by_cases hg : numbered (numberExtension G)
    · simp only [code,dif_pos hf,dif_pos hg,Nat.succ.injEq] at e
      exact (Classical.choose_spec hf).trans
        ((congrArg (numeral Nat) e).trans (Classical.choose_spec hg).symm)
    · simp [code,hf,hg] at e
  · by_cases hg : numbered (numberExtension G)
    · simp [code,hf,hg] at e
    · exact otherNumberUnique hf hg

/-- §68 的数外延经编码回到原域 Nat。等号判准来自编码在数外延上的单射性。 -/
noncomputable def sameDomain : Counting Nat Nat where
  count F := code (numberExtension F)
  criterion F G := (codeTest F G).trans ((extensionCounting Nat).criterion F G)

def natSeries := cardinalArithmetic (A:=Nat) ⟨id,fun _ _ h => h,fun _ => id⟩

theorem termIsNumeral (n : Nat) : natSeries.term n = numeral Nat n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Arithmetic.term,ih]
    rfl

theorem finiteCode (n : Nat) : code (numeral Nat n) = n+1 := by
  have h : numbered (numeral Nat n) := ⟨n,rfl⟩
  have eq : n = Classical.choose h :=
    natSeries.termInj ((termIsNumeral n).trans
      ((Classical.choose_spec h).trans (termIsNumeral _).symm))
  simp only [code,dif_pos h,← eq]

theorem zeroCode : sameDomain.zero = 1 := finiteCode 0

theorem numeralWitness (n : Nat) : ∃ F, numberExtension F = numeral Nat n := by
  obtain ⟨F,h,_⟩ := representFinite (A:=Nat)
    ⟨id,fun _ _ e => e,fun _ => id⟩ (numeralInductive Nat n)
  exact ⟨F,h⟩

theorem everyStep (n : Nat) : sameDomain.Next (n+1) (n+2) := by
  obtain ⟨F,ef⟩ := numeralWitness n
  obtain ⟨G,eg⟩ := numeralWitness (n+1)
  have inc : increment (numberExtension F) G := by
    rw [ef,← numeral,← eg]
    exact (classTest _ _).mpr rfl
  obtain ⟨a,ha,h⟩ := inc
  refine ⟨G,a,ha,?_,?_⟩
  · exact (congrArg code (((classTest _ _).mp h).trans ef)).trans (finiteCode n)
  · exact (congrArg code eg).trans (finiteCode (n+1))

/-- §77. 原域里的对象 1 是这套编码的零。概念“等于这个零”的数恰为对象 2。 -/
theorem oneCode : one sameDomain = 2 := by
  have s := everyStep 0
  exact (afterZero sameDomain (a:=2) (by rw [zeroCode]; exact s)).symm

theorem finiteCodes (x : Nat) : sameDomain.Finite (x+1) := by
  induction x with
  | zero => exact Or.inl zeroCode
  | succ n ih => exact sameDomain.finiteNext ih (everyStep n)

/-- §§82–84 的实例。所有有限数的数必须是代码 0，因为所有正代码已经是有限数。 -/
theorem infinityCode : sameDomain.count sameDomain.Finite = 0 ∧
    sameDomain.Next 0 0 ∧ ¬ sameDomain.Finite 0 := by
  have h := infiniteCount sameDomain
  have e : sameDomain.count sameDomain.Finite = 0 := by
    cases eq : sameDomain.count sameDomain.Finite with
    | zero => rfl
    | succ x => exact False.elim (h.2 (eq.symm ▸ finiteCodes x))
  rw [e] at h
  exact ⟨e,h⟩

/-- §68 的限制。若给所有二阶外延都分配彼此不同的原域代码，单个概念所成的
单元素类便已足够把全部一阶概念编码为对象，与对角论证矛盾。 -/
theorem noAllExtensions {A : Type u} (assign : Bundle A → A) :
    ¬ (∀ F G : A → Prop, assign (fun U => U = F) = assign (fun U => U = G) → F = G) ∧
    ¬ (∀ E H, assign E = assign H → E = H) := by
  let tag := fun F : A → Prop => assign (fun G => G = F)
  let read := fun a x => ∃ F, tag F = a ∧ F x
  suffices small : ¬ (∀ F G, tag F = tag G → F = G) by
    refine ⟨small, fun full => small (fun F G eq => ?_)⟩
    exact (Iff.of_eq (congrFun (full _ _ eq) F)).mp rfl
  intro inj
  apply diagonal read
  intro P
  refine ⟨tag P,?_⟩
  funext x
  apply propext
  constructor
  · rintro ⟨F,h,hx⟩
    have same : F = P := inj F P h
    exact same ▸ hx
  · exact fun hx => ⟨P,rfl,hx⟩

end PhilosophyLean.Frege.Book.ObjectModel

namespace PhilosophyLean.Frege.Book.ObjectModel
open PhilosophyLean.Frege PhilosophyLean.Frege.Book PhilosophyLean.Russell.Book
universe u
variable {A : Type u}

/-- 对任意原域，所需的附加条件恰好是数外延子类型到原域的单射。 -/
def EncodableNumbers (A : Type u) :=
  ∃ f : Subtype (@IsNumber A) → A, ∀ x y, f x = f y → x = y

theorem exactCondition : Nonempty (Counting A A) ↔ EncodableNumbers A := by
  constructor
  · rintro ⟨C⟩
    let rep := fun e : Subtype (@IsNumber A) => Classical.choose e.property
    have spec (e : Subtype (@IsNumber A)) : numberExtension (rep e) = e.val :=
      Classical.choose_spec e.property
    refine ⟨fun e => C.count (rep e),?_⟩
    intro x y h
    have eq := equalNumberExtensions ((C.criterion (rep x) (rep y)).mp h)
    exact subEquality ((spec x).symm.trans (eq.trans (spec y)))
  · rintro ⟨f,inj⟩
    let E := fun F : A → Prop => (⟨numberExtension F,F,rfl⟩ : Subtype (@IsNumber A))
    refine ⟨⟨fun F => f (E F),?_⟩⟩
    intro F G
    constructor
    · intro eq
      have e : numberExtension F = numberExtension G := congrArg Subtype.val (inj _ _ eq)
      exact equinumerousOfEqualNumberExtensions e
    · intro h
      exact congrArg f (subEquality (equalNumberExtensions h))

/-- 通过 §§82–83 的结论实例化罗素 I 的五条。用初段计数函数作后继，
它在有限数之外的取值不受进列公理限制。 -/
def fromFrege (C : Counting A A) : Arithmetic A where
  numbers := C.Finite
  first := C.zero
  succ := nextCount C
  start := Or.inl rfl
  closed _ h := C.finiteNext h (noLast C h)
  cancel := by
    intro m n hm hn e
    have a := noLast C hm
    rw [e] at a
    exact C.previousUnique a (noLast C hn)
  firstMissed := by
    intro x hx e
    have a := noLast C hx
    rw [e] at a
    exact C.noBeforeZero a
  induction := by
    intro P init step n hn
    suffices h : C.Finite n ∧ P n from h.2
    apply reachInduction hn (fun x => C.Finite x ∧ P x) ⟨Or.inl rfl,init⟩
    intro d a p da
    have e := C.nextUnique (noLast C p.1) da
    exact ⟨C.finiteNext p.1 da,e ▸ step d p.1 p.2⟩

theorem forcesInfinity (C : Counting A A) : Supply (fun _ : A => False) :=
  ⟨(fromFrege C).term,fun _ _ h => (fromFrege C).termInj h,fun _ => id⟩

/-- 任何有限原域都无法实现这样的数外延编码。这一方向从原域计数条件出发，
不预设该域有自然数列。经 §§82–83 得到进列，与罗素 XIII 的容量反例冲突。 -/
theorem finiteDomainImpossible (k : Nat) : ¬ EncodableNumbers (Fin k) := by
  intro enc
  obtain ⟨C⟩ := exactCondition.mpr enc
  have collapse := failureAtCapacity k
  exact collapse.1 (incrementCancel (forcesInfinity C)
    (numeralInductive _ k) (numeralInductive _ (k+1)) collapse.2)

/-- §§56, 68, 74–77, 107, pp. 68, 79–80, 87–90, 117, same-domain construction. Use the empty
concept for zero. For succession the same concept and the same deleted object witness both
readings. The objects counted remain fixed. -/
theorem zeroAndSuccessorUnderANewAssignment :
    ∀ (A : Type u) (K J : (Counting A A)) (f : A → A), (∀ (a b : A), (f a) = (f b) → a = b) → (∀
      (F : A → Prop), (Counting.count J F) = (f ((Counting.count K F)))) → (Counting.zero J) = (f
      ((Counting.zero K))) ∧ (∀ (a b : A), (Counting.Next K a b) ↔ (Counting.Next J ((f a)) ((f
      b)))) := by
  intro A K J f inj same
  refine ⟨same _,fun a b => ?_⟩
  constructor
  · rintro ⟨F,x,h,u,v⟩
    exact ⟨F,x,h,(same _).trans (congrArg f u),(same _).trans (congrArg f v)⟩
  · rintro ⟨F,x,h,u,v⟩
    exact ⟨F,x,h,inj _ _ ((same _).symm.trans u),inj _ _ ((same _).symm.trans v)⟩

end PhilosophyLean.Frege.Book.ObjectModel

namespace PhilosophyLean.Frege.Book.ObjectModel
open PhilosophyLean.Frege PhilosophyLean.Frege.Book

/-- §56 不仅问恺撒等于哪个数，还问他是不是数。这一编码用尽原域。 -/
theorem everyObjectIsNumber (x : Nat) : ∃ F, sameDomain.count F = x := by
  cases x with
  | zero => exact ⟨_,infinityCode.1⟩
  | succ n =>
    obtain ⟨F,e⟩ := numeralWitness n
    exact ⟨F,(congrArg code e).trans (finiteCode n)⟩

/-- 另一编码保留对象 0 不作数，其余每个代码顺移一位。 -/
noncomputable def spareObject : Counting Nat Nat where
  count F := sameDomain.count F + 1
  criterion F G := by rw [Nat.succ.injEq,sameDomain.criterion]

theorem caesarQuestion :
    (∀ F G, sameDomain.count F = sameDomain.count G ↔
            spareObject.count F = spareObject.count G) ∧
    (∃ F, sameDomain.count F = 0) ∧ ¬ ∃ F, spareObject.count F = 0 := by
  refine ⟨fun F G => (sameDomain.criterion F G).trans (spareObject.criterion F G).symm,
          everyObjectIsNumber 0,?_⟩
  rintro ⟨F,h⟩
  exact Nat.succ_ne_zero _ h

end PhilosophyLean.Frege.Book.ObjectModel


namespace PhilosophyLean.Frege.Book.Admission
open PhilosophyLean.Frege.Book
universe u
/-- §§3–4, pp. 3–5, §90, p. 102. Each derivation is finite. At an introduction by definition
the second branch gives the grounds of admissibility and is traced as well. -/
theorem traceInitialTruths :
    ∀ (P : Type u) (S : (Calculus P)) (p : P) (t : (ProofTree S p)), (∃ (q : P), (cited t q)) ∧ (∀
      (q : P), (cited t q) → (∃ (k : Origin), (Calculus.initial S q) = (some k))) := by
  intro P S p t
  induction t with
  | @root p k e =>
    exact ⟨⟨p,rfl⟩,fun _ h => ⟨k,(show _ = p from h).symm ▸ e⟩⟩
  | define _ _ _ ih jh | infer _ _ _ ih jh =>
    obtain ⟨q,h⟩ := ih.1
    refine ⟨⟨q,Or.inl h⟩,fun x hx => ?_⟩
    exact Or.elim hx (ih.2 x) (jh.2 x)

/-- §§2–4, pp. 2–5, §90, p. 102. At a definition both the account of the defined expression
and the warrant for introducing it are preserved. The induction constructs a proof in the same
calculus. -/
theorem replaceTerminalGrounds :
    ∀ (P : Type u) (S : (Calculus P)) (p : P) (t : (ProofTree S p)) (bases : P → Prop), (∀ (q :
      P), (cited t q) → (grounded S bases q)) → (grounded S bases p) := by
  intro P S p t bases
  induction t with
  | @root p k e => exact fun h => h p rfl
  | define e _ _ il ir =>
    intro h
    obtain ⟨l,hl⟩ := il (fun q c => h q (Or.inl c))
    obtain ⟨r,hr⟩ := ir (fun q c => h q (Or.inr c))
    exact ⟨.define e l r,fun q c => Or.elim c (hl q) (hr q)⟩
  | infer e _ _ il ir =>
    intro h
    obtain ⟨l,hl⟩ := il (fun q c => h q (Or.inl c))
    obtain ⟨r,hr⟩ := ir (fun q c => h q (Or.inr c))
    exact ⟨.infer e l r,fun q c => Or.elim c (hl q) (hr q)⟩

/-- §§2–4, pp. 2–5, §90, p. 102. The substitution is performed at the terminal premises of the
exhibited tree. This does not assume that all the proposed premises are needed in it. -/
theorem groundThroughIntermediateClaims :
    ∀ (P : Type u) (S : (Calculus P)) (intermediate bases : P → Prop) (p : P), (grounded S
      intermediate p) → (∀ (q : P), (intermediate q) → (grounded S bases q)) → (grounded S bases
      p) := by
  intro P S middle bases p h justify
  obtain ⟨t,uses⟩ := h
  exact replaceTerminalGrounds P S p t bases (fun q hq => justify q (uses q hq))

/-- §3, p. 4, §6, p. 8. The equivalence concerns this particular final step. It applies when a
separate justification is required, as in the discussion of the existence and uniqueness
needed for a sum. -/
theorem groundsOfDefinition :
    ∀ (P : Type u) (S : (Calculus P)) (body warrant p : P) (step : (Calculus.introduces S body
      warrant p)) (bases : P → Prop), (∃ (t : (ProofTree S body)) (u : (ProofTree S warrant)),
      (restsOn bases ((ProofTree.define step t u)))) ↔ (grounded S bases body) ∧ (grounded S bases
      warrant) := by
  intro P S body warrant p step bases
  constructor
  · rintro ⟨t,u,ht⟩
    exact ⟨⟨t,fun q c => ht q (Or.inl c)⟩,⟨u,fun q c => ht q (Or.inr c)⟩⟩
  · rintro ⟨⟨t,a⟩,⟨u,b⟩⟩
    exact ⟨t,u,fun q h => Or.elim h (a q) (b q)⟩

/-- §3, pp. 3–4, §12, p. 17. This is a classification of judgments having a derivation in the
given calculus. The analytic case uses only logical grounds after the justification of
definitions is included. -/
theorem classesOfEstablishedTruth :
    ∀ (P : Type u) (S : (Calculus P)) (p : P), (Nonempty ((ProofTree S p))) → ((Analytic S p) ∧
      (Apriori S p)) ∨ ((Synthetic S p) ∧ (Apriori S p)) ∨ ((Synthetic S p) ∧ (Aposteriori S p)) := by
  intro P S p hasProof
  by_cases a : Analytic S p
  · exact Or.inl ⟨a,(logicalGroundsAreGeneral _ _ _ a).1⟩
  have syn : Synthetic S p := by
    refine ⟨hasProof,fun t => ?_⟩
    exact Classical.byContradiction fun hn => a ⟨t,fun q c =>
      Classical.byContradiction fun h => hn ⟨q,c,h⟩⟩
  by_cases g : Apriori S p
  · exact Or.inr (Or.inl ⟨syn,g⟩)
  · exact Or.inr (Or.inr ⟨syn,(factsIndispensable _ _ _ hasProof).mpr g⟩)

/-- §6 第 8 页，PDF 31。沿正数段从正单位起编号，右下标加一对应取紧邻后项。
格拉斯曼 1861 年本第 7–9、15、17 条合读的双向列见 notes/checks/Frege.lean。 -/
def rightStep (op : Nat → Nat → Nat) :=
  ∀ a b, op a (b+1) = op a b + 1

/-- §6, p. 8 and footnote, Grassmann (1861), nos. 7–9, 15. Index zero names the positive unit.
The second index counts successor steps from it. Grassmann's earlier clause on adding the unit
determines the remaining initial values. -/
theorem valuesFromUnit :
    ∀ (f : Nat → Nat → Nat), (rightStep f) ↔ (∀ (a b : Nat), (f a b) = (f a 0) + b) := by
  intro f
  constructor
  · intro h a b
    induction b with
    | zero => rfl
    | succ b ih => exact (h a b).trans (congrArg Nat.succ ih)
  · intro h a b
    rw [h a (b+1),h a b,Nat.add_assoc]

/-- §6 第 8 页。补入首项条款后同时构造运算、证明唯一。归纳用 Lean 自然数。 -/
theorem additionAdmission :
    ∃ f, (rightStep f ∧ ∀ a, f a 0 = a+1) ∧
      ∀ g, rightStep g → (∀ a, g a 0 = a+1) → g = f := by
  refine ⟨fun a b => a+1+b,⟨fun _ _ => rfl,fun _ => rfl⟩,?_⟩
  intro g s init
  funext a b
  exact ((valuesFromUnit g).mp s a b).trans (congrArg (fun t => t+b) (init a))

/-- §91 第 103–104 页，PDF 126–127。对照书中所引《概念文字》式 133。
若 x 有唯一的直接后继 y，则严格在 x 后的每一项均可从 y 达到（含 y）。 -/
theorem removeFirst {A : Type u} {R : A → A → Prop}
    (single : ∀ a b c, R a b → R a c → b = c) {x y z : A}
    (e : R x y) (p : Follows R x z) : Reach R y z :=
  p (Reach R y) (fun _ f => Or.inl (single _ _ _ e f))
    (fun _ _ h f => Or.inr (reachStep h f))

/-- §91 同页。比较从 x 出发的两项。无需预设无环性，三种情形不要求互斥。 -/
theorem formula133 {A : Type u} {R : A → A → Prop}
    (single : ∀ a b c, R a b → R a c → b = c) {x m y : A}
    (hm : Follows R x m) (hy : Follows R x y) :
    Follows R y m ∨ y = m ∨ Follows R m y := by
  have base : Follows R y x ∨ y = x ∨ Follows R x y := Or.inr (Or.inr hy)
  apply reachInduction (Or.inr hm : Reach R x m)
    (fun z => Follows R y z ∨ y = z ∨ Follows R z y) base
  intro a b h e
  rcases h with h | h | h
  · exact Or.inl (followStep h e)
  · exact Or.inl (reachStep (Or.inl h) e)
  · rcases removeFirst single e h with eq | after
    · exact Or.inr (Or.inl eq.symm)
    · exact Or.inr (Or.inr after)


/-- §17, pp. 23–24. Only the cited grounds have to be supplied. Special general laws left
unreduced in the calculus are carried as conditions along with particular facts. -/
theorem factsAsConditions :
    ∀ (P : Type u) (S : (Calculus P)) (v : P → Prop) (p : P) (t : (ProofTree S p)), (∀ (q : P),
      (Calculus.initial S q) = (some Origin.logic) → (v q)) → (∀ (a b q : P), (Calculus.introduces
      S a b q) → (v a) → (v b) → (v q)) → (∀ (a b q : P), (Calculus.combines S a b q) → (v a) → (v
      b) → (v q)) → (∀ (q : P), (cited t q) → (Calculus.initial S q) ≠ (some Origin.logic) → (v
      q)) → (v p) := by
  intro P S v p t logic defn combine
  induction t with
  | @root p k e =>
    intro h
    by_cases l : S.initial p = some Origin.logic
    · exact logic p l
    · exact h p rfl l
  | define step _ _ l r =>
    exact fun h => defn _ _ _ step (l fun q c => h q (Or.inl c)) (r fun q c => h q (Or.inr c))
  | infer step _ _ l r =>
    exact fun h => combine _ _ _ step (l fun q c => h q (Or.inl c)) (r fun q c => h q (Or.inr c))

end PhilosophyLean.Frege.Book.Admission


namespace PhilosophyLean.Russell.Book.Arithmetic
open PhilosophyLean.Frege.Book
universe u
variable {A : Type u} (H : Arithmetic A)
noncomputable section

/- I，第 19–20 段，第 5–6 页。
在“是数”的子类型内运算。standard 的逆映射只选取 termOnto 给出的索引，
其唯一性由 termInj 保障。归纳原理说明每项可达；构造函数还用到元语言的 Nat。 -/
def place (x : Subtype H.numbers) : Nat := H.standard.reverse.map x

theorem atPlace (x : Subtype H.numbers) : H.standard.map (H.place x) = x :=
  Classical.choose_spec (H.standard.onto x)

theorem placeAt (i : Nat) : H.place (H.standard.map i) = i :=
  H.standard.inj (H.atPlace _)

def origin : Subtype H.numbers := ⟨H.first,H.start⟩

def advance (x : Subtype H.numbers) : Subtype H.numbers :=
  ⟨H.succ x.val,H.closed _ x.property⟩

theorem placeAdvance (x : Subtype H.numbers) :
    H.place (H.advance x) = H.place x + 1 :=
  ((H.standard.reverse.respects x (H.advance x)).mp rfl).symm

theorem placeOrigin : H.place H.origin = 0 := H.placeAt 0

def plus (m n : Subtype H.numbers) : Subtype H.numbers :=
  H.standard.map (H.place m + H.place n)

def times (m n : Subtype H.numbers) : Subtype H.numbers :=
  H.standard.map (H.place m * H.place n)

/-- I，第 6 页。右项为零时取左项，右项走一步，和也走一步。 -/
theorem plusRec (m n : Subtype H.numbers) :
    H.plus m H.origin = m ∧ H.plus m (H.advance n) = H.advance (H.plus m n) := by
  unfold plus
  rw [H.placeOrigin,H.placeAdvance]
  exact ⟨H.atPlace m,rfl⟩

/-- I，第 6 页。原文只说可同法定义积。这里补写右乘数递归，
先固定上述加法，再从零出发，每次加上左乘数。 -/
theorem timesRec (m n : Subtype H.numbers) :
    H.times m H.origin = H.origin ∧
    H.times m (H.advance n) = H.plus (H.times m n) m := by
  unfold times plus
  rw [H.placeOrigin,H.placeAdvance,H.placeAt,Nat.mul_succ,Nat.mul_zero]
  exact ⟨rfl,rfl⟩

/-- I，第 6 页。补证递归的唯一性。右项在进列中任取，沿其索引归纳。 -/
theorem operationUnique (f g : Subtype H.numbers → Subtype H.numbers → Subtype H.numbers)
    (step : Subtype H.numbers → Subtype H.numbers → Subtype H.numbers)
    (init : ∀ m, f m H.origin = g m H.origin)
    (ff : ∀ m n, f m (H.advance n) = step m (f m n))
    (gg : ∀ m n, g m (H.advance n) = step m (g m n)) : f = g := by
  funext m n
  obtain ⟨i,rfl⟩ := H.standard.onto n
  induction i with
  | zero => exact init m
  | succ i ih =>
    change f m (H.advance (H.standard.map i)) = g m (H.advance (H.standard.map i))
    rw [ff,gg,ih]

theorem uniqueOperations
    (a b : Subtype H.numbers → Subtype H.numbers → Subtype H.numbers)
    (a₀ : ∀ m, a m H.origin = m)
    (a₁ : ∀ m n, a m (H.advance n) = H.advance (a m n))
    (b₀ : ∀ m, b m H.origin = H.origin)
    (b₁ : ∀ m n, b m (H.advance n) = a (b m n) m) :
    a = H.plus ∧ b = H.times := by
  have ha := H.operationUnique a H.plus (fun _ => H.advance)
    (fun m => (a₀ m).trans (H.plusRec m m).1.symm) a₁ (fun m n => (H.plusRec m n).2)
  subst a
  exact ⟨rfl,H.operationUnique b H.times (fun m z => H.plus z m)
    (fun m => (b₀ m).trans (H.timesRec m m).1.symm) b₁ (fun m n => (H.timesRec m n).2)⟩

/- I，第 7–8 页。任给无重复的无限序列，取值域为数类。对域外对象
所设的索引 0 只使后继成为总函数，五条只在像内检验。 -/
def lookup (x : Nat → A) (a : A) : Nat := by
  letI := Classical.propDecidable
  exact if p : ∃ n, x n = a then Classical.choose p else 0

theorem lookupAt (x : Nat → A) (inj : ∀ i j, x i = x j → i = j) (n : Nat) :
    lookup x (x n) = n := by
  have h : ∃ i, x i = x n := ⟨n,rfl⟩
  simp only [lookup,dif_pos h]
  exact inj _ _ (Classical.choose_spec h)

def ofSequence (x : Nat → A) (inj : ∀ i j, x i = x j → i = j) : Arithmetic A where
  numbers a := ∃ n, x n = a
  first := x 0
  succ a := x (lookup x a + 1)
  start := ⟨0,rfl⟩
  closed _ _ := ⟨_,rfl⟩
  cancel := by
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ h
    simp only [lookupAt x inj] at h
    exact congrArg x (Nat.succ.inj (inj _ _ h))
  firstMissed _ _ e := Nat.succ_ne_zero _ (inj _ _ e)
  induction := by
    rintro P h step _ ⟨i,rfl⟩
    induction i with
    | zero => exact h
    | succ n ih =>
      have next := step (x n) ⟨n,rfl⟩ ih
      simp only [lookupAt x inj] at next
      exact next

theorem sequenceTerms (x : Nat → A) (inj : ∀ i j, x i = x j → i = j) (n : Nat) :
    (ofSequence x inj).term n = x n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [term,ih]
    change x (lookup x (x i) + 1) = x (i + 1)
    rw [lookupAt x inj]

/-- I，第 9–10 页。把“若满足五条”与在给定对象域上构造实例分开。
可容纳一个进列的精确条件是有自然数到该域的单射。 -/
theorem existsIffSequence (D : Type u) :
    Nonempty (Arithmetic D) ↔ ∃ x : Nat → D, ∀ i j, x i = x j → i = j := by
  constructor
  · rintro ⟨K⟩
    exact ⟨K.term,fun _ _ e => K.termInj e⟩
  · rintro ⟨x,h⟩
    exact ⟨ofSequence x h⟩

end
end PhilosophyLean.Russell.Book.Arithmetic

namespace PhilosophyLean.Russell.Book
open PhilosophyLean.Frege PhilosophyLean.Frege.Book
universe u
variable {A : Type u}

/-- II，第 12–14 页。“列举”按已经写完的有限名单理解。用一个严格上界
从任意名单中找出漏项。自然数可按顺序编号与这种漏项相容。 -/
theorem finiteListMisses (l : List Nat) : ∃ n, ∀ m, m ∈ l → m < n := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons k xs ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨k+n+1,?_⟩
    intro m hm
    rcases List.mem_cons.mp hm with e|t
    · omega
    · have lt := h m t
      omega

/-- II，第 15–16 页。双向唯一只限制已有的配对。两个域的等式另外保证
两边无遗漏。把全域上的关系收紧到两类，或将子类型间的配对扩回全域。 -/
theorem similarByDomains (F G : A → Prop) :
    Equinumerous F G ↔ ∃ R : A → A → Prop, OneMany R ∧
      OneMany (fun y x => R x y) ∧
      (∀ x, F x ↔ ∃ y, R x y) ∧ (∀ y, G y ↔ ∃ x, R x y) := by
  constructor
  · rintro ⟨m⟩
    refine ⟨fun x y => ∃ hx : F x, ∃ hy : G y, m.relates ⟨x,hx⟩ ⟨y,hy⟩,?_,?_,?_,?_⟩
    · rintro x z y ⟨_,_,r⟩ ⟨_,_,s⟩
      exact congrArg Subtype.val (m.uniqueLeft r s)
    · rintro x z y ⟨_,_,r⟩ ⟨_,_,s⟩
      exact congrArg Subtype.val (m.uniqueRight r s)
    · intro x
      constructor
      · intro h
        obtain ⟨y,hy⟩ := m.hasRight ⟨x,h⟩
        exact ⟨y.val,h,y.property,hy⟩
      · rintro ⟨_,hx,_⟩
        exact hx
    · intro y
      constructor
      · intro h
        obtain ⟨x,hx⟩ := m.hasLeft ⟨y,h⟩
        exact ⟨x.val,x.property,h,hx⟩
      · rintro ⟨_,_,hy,_⟩
        exact hy
  · rintro ⟨R,l,r,d,c⟩
    refine ⟨⟨fun x y => R x.val y.val,?_,?_,fun u v => subEquality (r u v),
      fun u v => subEquality (l u v)⟩⟩
    · intro x
      obtain ⟨y,h⟩ := (d x.val).mp x.property
      exact ⟨⟨y,(c y).mpr ⟨_,h⟩⟩,h⟩
    · intro y
      obtain ⟨x,h⟩ := (c y.val).mp y.property
      exact ⟨⟨x,(d x).mpr ⟨_,h⟩⟩,h⟩

/-- II，第 18–19 页。要从“内部互似、外部无相似者”返回某一类的数，
须能在簇中取到代表。空簇真空地满足两条全称条件。 -/
theorem numberByBundle (b : Bundle A) :
    IsNumber b ↔ (∃ F, b F) ∧
      (∀ F G, b F → b G → Equinumerous F G) ∧
      (∀ F G, b F → Equinumerous G F → b G) := by
  constructor
  · rintro ⟨F,rfl⟩
    refine ⟨⟨F,(classTest F F).mpr rfl⟩,?_,?_⟩
    · intro G H g h
      exact equinumerousOfEqualNumberExtensions
        (((classTest F G).mp g).trans ((classTest F H).mp h).symm)
    · intro G H g h
      exact (classTest F H).mpr ((equalNumberExtensions h).trans ((classTest F G).mp g))
  · rintro ⟨⟨F,f⟩,same,all⟩
    exact ⟨F,funext fun G => propext ⟨all F G f,fun g => same G F g f⟩⟩

theorem emptyBundleFails (D : Type u) : ¬ IsNumber (fun _ : D → Prop => False) := by
  intro h
  obtain ⟨_,bad⟩ := ((numberByBundle _).mp h).1
  exact bad

/-- III，第 21 页。按 1920 年本的 less than 1000 逐字取界。
999 到 1000 反驳遗传性。空性质满足遗传条件，又不包含任何尾段。 -/
theorem hereditaryChecks :
    (¬ ∀ n : Nat, n < 1000 → n+1 < 1000) ∧
    ((∀ _ : Nat, False → False) ∧ ¬ ∃ k : Nat, ∀ n, k ≤ n → False) := by
  refine ⟨fun h => (Nat.lt_irrefl 1000) (h 999 (by decide)),fun _ => id,?_⟩
  rintro ⟨k,h⟩
  exact h k (Nat.le_refl _)

/-- III，第 21–23 页。元语言中独立指定“逐次可达”的解释；
取所有迭代值作遗传类，再对迭代次数作归纳。 -/
def walk (z : A) (s : A → A) : Nat → A
  | 0 => z
  | n+1 => s (walk z s n)

theorem posteritySteps (z : A) (s : A → A) (x : A) :
    Posterity z s x ↔ ∃ i, walk z s i = x := by
  constructor
  · intro h
    apply h (fun a => ∃ i, walk z s i = a) ⟨0,rfl⟩
    rintro _ ⟨i,rfl⟩
    exact ⟨i+1,rfl⟩
  · rintro ⟨i,rfl⟩ P p next
    induction i with
    | zero => exact p
    | succ i ih => exact next _ ih

/-- III，第 24 页。本章举十个体，区别于 XIII 的九个体。
候选 11 和 12 均为空簇，并非 II 章定义的数。 -/
theorem tenIndividuals :
    numeral (Fin 10) 10 ≠ numeral (Fin 10) 11 ∧
    numeral (Fin 10) 11 = numeral (Fin 10) 12 ∧
    ¬ IsNumber (numeral (Fin 10) 11) := by
  refine ⟨(failureAtCapacity 10).1,(failureAtCapacity 10).2,?_⟩
  exact (exhausted 10).symm ▸ emptyBundleFails (Fin 10)

/-- III，第 25–26 页。任意关系的祖先另要求起点出现在关系的某一端。 -/
def inField (R : A → A → Prop) (x : A) := (∃ y, R x y) ∨ ∃ y, R y x

def ancestorOf (R : A → A → Prop) (x y : A) :=
  inField R x ∧ ∀ P : A → Prop, Hereditary R P → P x → P y

theorem ancestorReach (R : A → A → Prop) (x y : A) :
    ancestorOf R x y ↔ inField R x ∧ Reach R x y := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨f,h (Reach R x) (fun _ _ p e => Or.inr (reachStep p e)) (Or.inl rfl)⟩
  · rintro ⟨f,h⟩
    exact ⟨f,fun P step p => reachInduction h P p step⟩

/-- III，第 25–26 页。用能沿一步关系保持的性质隔开两段；
不必先将分数列的省略号解释为一条穿过缺口的边。 -/
theorem separatedBranches (R : A → A → Prop) (left : A → Prop)
    (closed : Hereditary R left) {x y : A} (hx : left x) (hy : ¬ left y) :
    ¬ ancestorOf R x y := fun h => hy (h.2 left closed hx)

/-- III, pp. 27–28. Russell describes the impulse passing from each truck to the next as the
engine keeps pulling. Measuring time in whole ticks here allows unequal delays, each at least
one tick. Each truck has a starting time by hypothesis. -/
theorem trucksInMotion :
    ∀ (start : Nat → Nat), (∀ (i : Nat), (start i) < (start (i + 1))) → (∀ (i : Nat), ∃ (t : Nat),
      ∀ (j : Nat), j ≤ i → (start j) ≤ t) ∧ (∀ (t : Nat), ∃ (j : Nat), t < (start j)) := by
  intro start advance
  constructor
  · intro i
    refine ⟨start i,?_⟩
    intro j le
    induction le with
    | refl => exact Nat.le_refl _
    | @step k _ ih => exact Nat.le_trans ih (Nat.le_of_lt (advance k))
  · have lb : ∀ k, k ≤ start k := by
      intro k
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih => exact Nat.lt_of_le_of_lt ih (advance k)
    intro t
    exact ⟨t+1,lb (t+1)⟩

end PhilosophyLean.Russell.Book

namespace PhilosophyLean.Russell.Book
open PhilosophyLean.Frege PhilosophyLean.Frege.Book
universe u
variable {A : Type u}

/-- II，第 16–17 页。用 n 个位置的标签指代一至 n。
计数用掉的标签恰成该段，各步只增加一个新标签。 -/
def usedLabels {n : Nat} (tag : Fin n → A) := fun x => ∃ i, tag i = x

/-- II, pp. 16–17. Russell counts the numerals used up to and including the last numeral.
Position i represents i + 1. A label is supplied only for each of the n positions. At zero the
type of positions is empty. -/
theorem initialLabels :
    ∀ (A : Type u) (n : Nat) (tag : (Fin n) → A), (∀ (i j : (Fin n)), (tag i) = (tag j) → i = j) →
      (numberExtension ((usedLabels tag))) = (numeral A n) := by
  intro A n
  induction n with
  | zero =>
    intro tag _
    apply ((extensionCounting A).zeroIff _).mpr
    rintro a ⟨i,_⟩
    exact Fin.elim0 i
  | succ n ih =>
    intro tag inj
    let lift : Fin n → Fin (n+1) := fun i => ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩
    let last : Fin (n+1) := ⟨n,Nat.lt_succ_self n⟩
    let prior := fun i => tag (lift i)
    have hi : ∀ i j, prior i = prior j → i = j := by
      intro i j e
      exact Fin.ext (congrArg (fun v : Fin (n+1) => v.val) (inj _ _ e))
    have fresh : ¬ usedLabels prior (tag last) := by
      rintro ⟨i,e⟩
      have h : i.val = n := congrArg (fun v : Fin (n+1) => v.val) (inj _ _ e)
      exact Nat.ne_of_lt i.isLt h
    have ext : usedLabels tag = plusPoint (usedLabels prior) (tag last) := by
      funext x
      apply propext
      constructor
      · rintro ⟨i,rfl⟩
        by_cases e : i.val < n
        · exact Or.inl ⟨⟨i.val,e⟩,rfl⟩
        · exact Or.inr (congrArg tag (Fin.ext (show i.val = n by omega)))
      · rintro (⟨i,rfl⟩|rfl)
        · exact ⟨lift i,rfl⟩
        · exact ⟨last,rfl⟩
    rw [numeral,← ih prior hi,incrementRealized _ _ fresh,ext]

/-- II, pp. 16–17. The one-to-one correlation with the labels one through ten is Russell’s
example on p. 17. The argument uses similarity of classes. A finite count needs distinct
labels only in the part used. -/
theorem countedCollection :
    ∀ (A : Type u) (n : Nat) (tag : (Fin n) → A) (F : A → Prop), (∀ (i j : (Fin n)), (tag i) =
      (tag j) → i = j) → ((Equinumerous F ((usedLabels tag))) ↔ (numberExtension F) = (numeral A
      n)) := by
  intro A n tag F inj
  rw [← initialLabels A n tag inj]
  exact ⟨equalNumberExtensions,equinumerousOfEqualNumberExtensions⟩

/-- III，第 26 页。负、正两侧以二进幂分母的指数编码。两个位置
分别指 −1/8 与 1/8。负侧每次增大指数，正侧每次减小指数。 -/
def dyadicStep (x y : Bool × Nat) :=
  (x.1 = false ∧ y.1 = false ∧ y.2 = x.2+1) ∨
  (x.1 = true ∧ y.1 = true ∧ x.2 = y.2+1)

theorem eighthsSeparated :
    inField dyadicStep (false,3) ∧ inField dyadicStep (true,3) ∧
    ¬ ancestorOf dyadicStep (false,3) (true,3) := by
  refine ⟨Or.inl ⟨(false,4),Or.inl ⟨rfl,rfl,rfl⟩⟩,
    Or.inl ⟨(true,2),Or.inr ⟨rfl,rfl,rfl⟩⟩,?_⟩
  refine separatedBranches (x := (false,3)) (y := (true,3)) dyadicStep (fun z => z.1 = false) ?_ rfl (by decide)
  rintro x y hx (h|h)
  · exact h.2.1
  · exact False.elim (Bool.false_ne_true (hx.symm.trans h.1))

end PhilosophyLean.Russell.Book

namespace PhilosophyLean.Russell.Book.Arithmetic
open PhilosophyLean.Frege.Book.Admission
universe u
variable {A : Type u} (H : Arithmetic A)

/-- 对读弗雷格 §6（第 8 页）与罗素 I（第 6 页）。将正整数列的
第 a+1 项送到任意皮亚诺进列从零走 a+1 步处。保持加法恰好需要
弗雷格讨论的递推以及首项条件。这里比较两种编码，不向作者归属比较结论。 -/
theorem positiveTransport (f : Nat → Nat → Nat) :
    (∀ a b, H.standard.map (f a b + 1) =
      H.plus (H.standard.map (a+1)) (H.standard.map (b+1))) ↔
    rightStep f ∧ ∀ a, f a 0 = a+1 := by
  have reduce : ∀ a b, H.plus (H.standard.map (a+1)) (H.standard.map (b+1)) =
      H.standard.map (a + 1 + (b + 1)) := by
    intro a b
    unfold plus
    rw [H.placeAt, H.placeAt]
  constructor
  · intro h
    have coord : ∀ a b, f a b + 1 = a + 1 + (b + 1) :=
      fun a b => H.standard.inj ((h a b).trans (reduce a b))
    constructor
    · intro a b
      have := coord a b
      have := coord a (b+1)
      omega
    · intro a
      have := coord a 0
      omega
  · rintro ⟨recStep, first⟩ a b
    rw [reduce]
    apply congrArg H.standard.map
    induction b with
    | zero => rw [first]
    | succ b ih => rw [recStep, ih, Nat.add_assoc (a+1) (b+1) 1]

/-- 对读所用的正整数加法的存在和唯一性直接调用 §6 的结果。
它没有去掉元语言中对 Nat 的依赖。 -/
theorem positiveUnique :
    ∃ f : Nat → Nat → Nat,
      ∀ g : Nat → Nat → Nat,
        (∀ a b, H.standard.map (g a b + 1) =
          H.plus (H.standard.map (a+1)) (H.standard.map (b+1))) ↔ g = f := by
  obtain ⟨f,hf,unique⟩ := additionAdmission
  exact ⟨f, fun g => (H.positiveTransport g).trans
    ⟨fun h => unique g h.1 h.2, fun eq => eq.symm ▸ hf⟩⟩

end PhilosophyLean.Russell.Book.Arithmetic

namespace PhilosophyLean.Frege.Book.Measure
open PhilosophyLean.Frege PhilosophyLean.Frege.Book PhilosophyLean.Russell.Book
universe u v
variable {A : Type u} {B : Type v}

/-- §19，原页25–26。只取等倍数比较中的相等分支，限于可整量的正长度。
以正整数 m、k 同步试比两对量。这里已经使用自然数索引，并未给出数的起源。 -/
def equalTests (a u b v : Nat) : Prop :=
  ∀ m k : Nat, 0 < m → 0 < k → (m*a = k*u ↔ m*b = k*v)

theorem integralTest {n p u v : Nat} (hn : 0 < n) (hu : 0 < u) (hv : 0 < v) :
    equalTests (n*u) u (p*v) v ↔ n = p := by
  constructor
  · intro h
    have e := (h 1 n (by decide) hn).mp (Nat.one_mul _)
    rw [Nat.one_mul] at e
    exact (Nat.eq_of_mul_eq_mul_right hv e).symm
  · rintro rfl m k _ _
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact ⟨fun e => congrArg (fun z => z*v) (Nat.eq_of_mul_eq_mul_right hu e),
      fun e => congrArg (fun z => z*u) (Nat.eq_of_mul_eq_mul_right hv e)⟩

/-- §20, pp. 26–27, using §76, pp. 89–90. The objects counted are the acts of positing the
same object. The proof uses Frege’s later criterion for immediate succession, keeping the
content of the act fixed throughout. -/
theorem repetitionsOfOneObject :
    ∀ (A : Type u) (B : Type v) (C : (Counting A B)) (a b c : A), a ≠ b → a ≠ c → b ≠ c →
      (Counting.Next C ((Counting.count C (fun (i : A) => i = a))) ((Counting.count C (fun (i : A)
      => i = a ∨ i = b)))) ∧ (Counting.Next C ((Counting.count C (fun (i : A) => i = a ∨ i = b)))
      ((Counting.count C (fun (i : A) => i = a ∨ i = b ∨ i = c)))) := by
  intro A B C a b c ab ac bc
  constructor
  · refine ⟨fun i => i = a ∨ i = b,b,Or.inr rfl,?_,rfl⟩
    apply congrArg C.count
    funext i
    exact propext ⟨fun h => h.1.resolve_right h.2,fun e => ⟨Or.inl e,e.symm ▸ ab⟩⟩
  · refine ⟨fun i => i = a ∨ i = b ∨ i = c,c,Or.inr (Or.inr rfl),?_,rfl⟩
    apply congrArg C.count
    funext i
    apply propext
    constructor
    · rintro ⟨h,d⟩
      exact h.elim Or.inl (fun k => Or.inr (k.resolve_right d))
    · rintro (rfl|rfl)
      · exact ⟨Or.inl rfl,ac⟩
      · exact ⟨Or.inr (Or.inl rfl),bc⟩

/-- §25, pp. 32–33. Each single boot is represented by its singleton. This lets us apply the
grouping argument of §22 directly to the example in §25. -/
theorem bootsAndPair :
    ∀ (A : Type u) (left right : A), left ≠ right → (∀ (x : A), (∃ (boot : A → Prop), (boot = (fun
      (y : A) => y = left) ∨ boot = (fun (y : A) => y = right)) ∧ (boot x)) ↔ x = left ∨ x =
      right) ∧ (numberExtension (fun (boot : A → Prop) => boot = (fun (y : A) => y = left) ∨ boot
      = (fun (y : A) => y = right))) ≠ (numberExtension (fun (pair : A → Prop) => pair = (fun (y :
      A) => y = left ∨ y = right))) := by
  intro A left right ne
  apply packAndCompleteGames
  intro eq
  exact ne ((Iff.of_eq (congrFun eq left)).mp rfl)

/-- §24, p. 32, using §§71–73, pp. 83–87. Four is taken from the example sentence on p. 32.
The result is conditional on the correspondence and makes no attribution of a particular
inventory of figures to Aristotle. -/
theorem fourFiguresAndTheirSigns :
    ∀ (Sign Figure : Type), (Nonempty ((Matching Sign Figure))) → ((Nonempty ((Matching Sign ((Fin
      4))))) ↔ (Nonempty ((Matching Figure ((Fin 4)))))) := by
  rintro Sign Figure ⟨denotes⟩
  constructor
  · rintro ⟨four⟩
    exact ⟨denotes.reverse.compose four⟩
  · rintro ⟨four⟩
    exact ⟨denotes.compose four⟩

theorem countThroughSigns (C : Counting A B) (F G : A → Prop)
    (name : Subtype F → Subtype G) (faithful : ∀ i j, name i = name j → i = j)
    (full : ∀ y, ∃ i, name i = y) : C.count F = C.count G :=
  (C.criterion F G).mpr ⟨graph name (fun e => faithful _ _ e) full⟩

/-- §26, pp. 35–36. The pair in Frege’s example is point and plane. Only the incidence
statement about four points is translated here. -/
theorem coplanarityAndConcurrentPlanes :
    ∀ (Point Plane OtherPoint OtherPlane : Type u) (on : Point → Plane → Prop) (lies : OtherPoint
      → OtherPlane → Prop) (asPlane : Point → OtherPlane) (asPoint : Plane → OtherPoint), (∀ (x :
      Point) (s : Plane), (on x s) ↔ (lies ((asPoint s)) ((asPlane x)))) → (∀ (y : OtherPoint), ∃
      (s : Plane), (asPoint s) = y) → (∀ (a b c d : Point), (∃ (s : Plane), (on a s) ∧ (on b s) ∧
      (on c s) ∧ (on d s)) ↔ (∃ (y : OtherPoint), (lies y ((asPlane a))) ∧ (lies y ((asPlane b)))
      ∧ (lies y ((asPlane c))) ∧ (lies y ((asPlane d))))) := by
  intro P H Q K on lies asPlane asPoint inc cover a b c d
  constructor
  · rintro ⟨s,ha,hb,hc,hd⟩
    exact ⟨asPoint s,(inc a s).mp ha,(inc b s).mp hb,(inc c s).mp hc,(inc d s).mp hd⟩
  · rintro ⟨y,ha,hb,hc,hd⟩
    obtain ⟨s,rfl⟩ := cover y
    exact ⟨s,(inc a s).mpr ha,(inc b s).mpr hb,(inc c s).mpr hc,(inc d s).mpr hd⟩

/-- §27, pp. 36–38, using §§68–73, pp. 79–87. The two maps express the separate roles of
belonging to a thinker and presenting a number. The equality criterion for numbers comes from
the later account. -/
theorem imagesOfTheSameNumber :
    ∀ (A Person Image : Type u) (B : Type v) (C : (Counting A B)) (F G : A → Prop) (owner : Image
      → Person) (meant : Image → B) (mine yours : Image), (owner mine) ≠ (owner yours) → (meant
      mine) = (Counting.count C F) → (meant yours) = (Counting.count C G) → (Equinumerous F G) →
      mine ≠ yours ∧ (meant mine) = (meant yours) := by
  intro A Person Image B C F G owner meant mine yours diff a b pair
  exact ⟨fun e => diff (congrArg owner e),a.trans (((C.criterion F G).mpr pair).trans b.symm)⟩

/-- §28，原页38–39。把“多数”明确作至少两个不同实例，精确求出其适用范围。 -/
theorem plurality (C : Counting A B) (a : A) (F : A → Prop) :
    (∃ x y, F x ∧ F y ∧ x ≠ y) ↔
      C.count F ≠ C.zero ∧ C.count F ≠ C.count (fun i => i = a) := by
  constructor
  · rintro ⟨x,y,hx,hy,d⟩
    exact ⟨(C.existsIff F).mp ⟨x,hx⟩, fun e => d (((C.oneIff a F).mp e).2 x y hx hy)⟩
  · rintro ⟨h,k⟩
    apply Classical.byContradiction
    intro missing
    exact k ((C.oneIff a F).mpr ⟨(C.existsIff F).mpr h,fun x y hx hy =>
      Classical.byContradiction fun d => missing ⟨x,y,hx,hy,d⟩⟩)

/-- §§56、68，同一个原域内把某个数的代码和指定对象互换，判准依旧。
无需把域换成带布尔标记的积。 -/
noncomputable def reassign (C : Counting A A) (x y : A) : Counting A A where
  count F := swap x y (C.count F)
  criterion F G := by
    constructor
    · intro e
      exact (C.criterion F G).mp ((swapTwice x y _).symm.trans
        ((congrArg (swap x y) e).trans (swapTwice x y _)))
    · exact fun h => congrArg (swap x y) ((C.criterion F G).mpr h)

theorem fixedDomainCaesar (C : Counting A A) (F : A → Prop) (caesar : A) :
    ∃ D E : Counting A A, D.count F = caesar ∧ E.count F ≠ caesar := by
  have d : C.zero ≠ one C := fun h =>
    C.noBeforeZero (show C.Next C.zero C.zero from by
      have e : C.Next C.zero (one C) := C.singletonStep C.zero
      rw [← h] at e
      exact e)
  have put (x : A) : (reassign C (C.count F) x).count F = x := by
    simp [reassign,swap]
  by_cases h : C.zero = caesar
  · exact ⟨_,reassign C (C.count F) (one C),put caesar,fun e => d (h.trans (e.symm.trans (put (one C))))⟩
  · exact ⟨_,reassign C (C.count F) C.zero,put caesar,fun e => h ((put C.zero).symm.trans e)⟩

/-- §69。等数概念的外延间不存在真包含。取 G 本身作检验项即可。 -/
theorem inclusionCollapses (F G : A → Prop) :
    (∀ H, numberExtension G H → numberExtension F H) ↔
      numberExtension G = numberExtension F := by
  constructor
  · exact fun h => (classTest F G).mp (h G ((classTest G G).mpr rfl))
  · exact fun e H => (Iff.of_eq (congrFun e H)).mp

/-- §29，原页39–41。分配地说每人各为一人，并不能把合类的数也读作一。 -/
theorem distributiveFails (C : Counting A B) {s t : A} (d : s ≠ t) :
    (∀ x, C.count (fun y => y = x) = C.count (fun y => y = s)) ∧
    C.count (fun y => y = s ∨ y = t) ≠ C.count (fun y => y = s) := by
  constructor
  · exact fun x => C.nextUnique (C.singletonStep x) (C.singletonStep s)
  · exact ((plurality C s _).mp ⟨s,t,Or.inl rfl,Or.inr rfl,d⟩).2

/-- Begriffsschrift §§24, 26, pp. 58, 62 n. *, cf. Grundlagen §91, p. 103. The order of the
two arguments is Frege’s on p. 58. His note on p. 62 includes branching family trees among
series. Formula (133) adds single-valuedness to what is required to form such a series. -/
theorem branchesOfAFamily :
    ∀ (A : Type u) (child : A → A → Prop) (parent y z : A), (child parent y) → (child parent z) →
      y ≠ z → (Follows child parent y) ∧ (Follows child parent z) ∧ ¬(∀ (p m n : A), (child p m) →
      (child p n) → m = n) := by
  intro A child parent y z hy hz different
  exact ⟨edge hy,edge hz,fun single => different (single parent y z hy hz)⟩

end PhilosophyLean.Frege.Book.Measure

namespace PhilosophyLean.Frege.Book.Units
open PhilosophyLean.Frege PhilosophyLean.Frege.Book PhilosophyLean.Russell.Book
universe u v
variable {A : Type u} {B : Type v}

/-- §§31–32，原页41–43。即使排除空概念，逐一检验对象是否具备某种性状，
也不能充当“恰有一个”的充分必要判准。 -/
theorem noIndividualTest (C : Counting A B) {a b : A} (d : a ≠ b) :
    ¬ ∃ P : A → Prop, ∀ F : A → Prop, (∃ x, F x) →
      (C.count F = C.count (fun x => x = a) ↔ ∀ x, F x → P x) := by
  rintro ⟨P,h⟩
  have all (x : A) : P x :=
    (h (fun i => i = x) ⟨x,rfl⟩).mp
      ((C.oneIff a _).mpr ⟨⟨x,rfl⟩,fun _ _ e f => e.trans f.symm⟩) x rfl
  let F := fun i => i = a ∨ i = b
  have many := (Measure.plurality C a F).mp ⟨a,b,Or.inl rfl,Or.inr rfl,d⟩
  exact many.2 ((h F ⟨a,Or.inl rfl⟩).mpr (fun x _ => all x))

/-- §33，原页44。按题意每天等长且分成二十四小时。 -/
def hourCode (p : Fin 3 × Fin 24) : Fin 72 := ⟨p.1.val*24+p.2.val, by omega⟩

theorem wholeDays : Nonempty (Matching (Fin 3 × Fin 24) (Fin 72)) := by
  refine ⟨graph hourCode ?_ ?_⟩
  · rintro ⟨a,b⟩ ⟨c,d⟩ h
    have e := congrArg Fin.val h
    change a.val*24+b.val=c.val*24+d.val at e
    have ha : a=c := Fin.ext (by omega)
    have hb : b=d := Fin.ext (by omega)
    rw [ha,hb]
  · intro y
    refine ⟨(⟨y.val/24,by omega⟩,⟨y.val%24,by omega⟩),Fin.ext ?_⟩
    change y.val/24*24+y.val%24=y.val
    omega

/-- §§34–35, pp. 44–46. The predicate is restricted to these two cats. The difference in
colour is used only to distinguish the two instances. The count then uses the definition of
succession in §76. -/
theorem whiteAndBlackCat :
    ∀ (A : Type u) (B : Type v) (C : (Counting A B)) (cat white black : A → Prop) (p q : A), (cat
      p) → (cat q) → (white p) → (black q) → ((black q) → ¬white q) → p ≠ q ∧ (Counting.Next C
      ((Counting.count C (fun (x : A) => x = p))) ((Counting.count C (fun (x : A) => (cat x) ∧ (x
      = p ∨ x = q))))) := by
  intro A B C cat white black p q cp cq wp bq nq
  have ne : p ≠ q := fun e => nq bq (e ▸ wp)
  refine ⟨ne,fun x => cat x ∧ (x = p ∨ x = q),q,⟨cq,Or.inr rfl⟩,?_,rfl⟩
  apply congrArg C.count
  funext x
  apply propext
  constructor
  · exact fun h => h.1.2.resolve_right h.2
  · rintro rfl
    exact ⟨⟨cp,Or.inl rfl⟩,ne⟩

/-- §§36–38, pp. 47–50. Frege reads “one and one and one” as an enumeration when “and” has the
force that it has between two names. The plus sign in the equation on p. 50 is used
differently. -/
theorem oneNamedThreeTimes :
    ∀ (A : Type u) (B : Type v) (C : (Counting A B)) (x y z : A), (Counting.count C (fun (a : A)
      => a = x ∨ a = y ∨ a = z)) = (Counting.count C (fun (a : A) => a = x)) ↔ x = y ∧ y = z := by
  intro A B C x y z
  rw [C.oneIff]
  constructor
  · rintro ⟨_,h⟩
    exact ⟨h x y (Or.inl rfl) (Or.inr (Or.inl rfl)),
      h y z (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))⟩
  · rintro ⟨rfl,rfl⟩
    simp

/-- §56 的模型检验。顺着原域中已有的无穷列右移，列外固定。 -/
noncomputable def shift (f : Nat → A) (x : A) : A := by
  letI := Classical.propDecidable
  exact if h : ∃ i, f i = x then f ((Classical.choose h)+1) else x

theorem shiftProperties (f : Nat → A) (inj : ∀ i j, f i = f j → i = j) :
    (∀ x y, shift f x = shift f y → x = y) ∧ (∀ x, shift f x ≠ f 0) := by
  have atN (n : Nat) : shift f (f n) = f (n+1) := by
    have h : ∃ i, f i = f n := ⟨n,rfl⟩
    have e := inj _ _ (Classical.choose_spec h)
    simp only [shift,dif_pos h,e]
  have off (x : A) (h : ¬ ∃ i, f i = x) : shift f x = x := by
    simp only [shift,dif_neg h]
  constructor
  · intro x y e
    by_cases hx : ∃ i, f i = x
    · obtain ⟨i,rfl⟩ := hx
      rw [atN] at e
      by_cases hy : ∃ j, f j = y
      · obtain ⟨j,rfl⟩ := hy
        rw [atN] at e
        exact congrArg f (Nat.succ.inj (inj _ _ e))
      · rw [off _ hy] at e
        exact False.elim (hy ⟨_,e⟩)
    · rw [off _ hx] at e
      by_cases hy : ∃ j, f j = y
      · obtain ⟨j,rfl⟩ := hy
        rw [atN] at e
        exact False.elim (hx ⟨_,e.symm⟩)
      · exact e.trans (off _ hy)
  · intro x e
    by_cases hx : ∃ i, f i = x
    · obtain ⟨i,rfl⟩ := hx
      rw [atN] at e
      exact Nat.succ_ne_zero i (inj _ _ e)
    · rw [off _ hx] at e
      exact hx ⟨_,e.symm⟩

/-- §§56、68。任给同域计数实现和固定对象，保留原域与等数判准，
一种解释以该对象为指定概念的数，另一种使它彻底离开计数值域。 -/
theorem caesarRange (C : Counting A A) (F : A → Prop) (caesar : A) :
    ∃ D E : Counting A A, D.count F = caesar ∧ ∀ G, E.count G ≠ caesar := by
  obtain ⟨D,_,yes,_⟩ := Measure.fixedDomainCaesar C F caesar
  obtain ⟨f,inj,_⟩ := ObjectModel.forcesInfinity C
  obtain ⟨cancel,miss⟩ := shiftProperties f inj
  let J : Counting A A :=
    { count := fun G => shift f (C.count G)
      criterion := fun G H => ⟨fun e => (C.criterion G H).mp (cancel _ _ e),
        fun h => congrArg (shift f) ((C.criterion G H).mpr h)⟩ }
  refine ⟨D,Measure.reassign J (f 0) caesar,yes,?_⟩
  intro G e
  have eq := congrArg (swap (f 0) caesar) e
  change swap (f 0) caesar (swap (f 0) caesar (shift f (C.count G))) = _ at eq
  rw [swapTwice] at eq
  have h : swap (f 0) caesar caesar = f 0 := by
    by_cases d : caesar = f 0 <;> simp [swap,d]
  exact miss _ (eq.trans h)

end PhilosophyLean.Frege.Book.Units

namespace PhilosophyLean.Russell.Book.Orders
open PhilosophyLean.Frege.Book PhilosophyLean.Russell.Book
universe u
variable {A : Type u} (H : Arithmetic A)

/-- IV，第1–5、33–35段，第 29–30、34–35 页。依 III 的遗传性质定义严格小于。
H 可直接取补入无穷供应的 cardinalArithmetic。 -/
def magnitude (x y : Subtype H.numbers) := Posterity (H.advance x) H.advance y

theorem magnitudePlace (x y : Subtype H.numbers) :
    magnitude H x y ↔ H.place x < H.place y := by
  constructor
  · intro h
    apply h (fun z => H.place x < H.place z)
    · rw [H.placeAdvance]
      omega
    · intro z hz
      rw [H.placeAdvance]
      omega
  · intro h
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show H.place x + 1 ≤ H.place y from h)
    intro P start step
    have all (i : Nat) : P (H.standard.map (H.place x + 1 + i)) := by
      induction i with
      | zero => rw [Nat.add_zero,← H.placeAdvance,H.atPlace]; exact start
      | succ i ih =>
        have a := step _ ih
        rw [← H.atPlace (H.advance _),H.placeAdvance,H.placeAt] at a
        exact a
    rw [← H.atPlace y,e]
    exact all k

theorem placeSeparation {x y : Subtype H.numbers} (d : x ≠ y) :
    H.place x ≠ H.place y :=
  fun e => d ((H.atPlace x).symm.trans ((congrArg H.standard.map e).trans (H.atPlace y)))

theorem naturalSerial : Serial (magnitude H) where
  diverse x e := (Nat.lt_irrefl _) ((magnitudePlace H x x).mp e)
  trans := by
    intro x y z h k
    rw [magnitudePlace] at h k ⊢
    exact Nat.lt_trans h k
  connected x y d := by
    rw [magnitudePlace,magnitudePlace]
    have h := placeSeparation H d
    omega

/-- 同一自然数子类型，余数较大的组先行，各组内仍按大小排列。 -/
def oddsFirst (x y : Subtype H.numbers) :=
  H.place y % 2 < H.place x % 2 ∨
  (H.place x % 2 = H.place y % 2 ∧ H.place x < H.place y)

theorem oddSerial : Serial (oddsFirst H) where
  diverse x := by unfold oddsFirst; omega
  trans := by
    intro x y z h k
    unfold oddsFirst at h k ⊢
    omega
  connected x y d := by
    have h := placeSeparation H d
    unfold oddsFirst
    omega

theorem sameFieldReverse :
    (∀ x, inField (magnitude H) x ∧ inField (oddsFirst H) x) ∧
    (∃ x y, magnitude H x y ∧ oddsFirst H y x) ∧
    magnitude H ≠ oddsFirst H := by
  have p : magnitude H H.origin (H.advance H.origin) := fun _ h _ => h
  have q : oddsFirst H (H.advance H.origin) H.origin := by
    unfold oddsFirst
    rw [H.placeAdvance,H.placeOrigin]
    decide
  refine ⟨?_,⟨_,_,p,q⟩,fun eq => (oddSerial H).asymmetric _ _ (eq ▸ p) q⟩
  intro x
  constructor
  · exact Or.inl ⟨H.advance x, fun _ h _ => h⟩
  · refine Or.inl ⟨H.advance (H.advance x),?_⟩
    unfold oddsFirst
    rw [H.placeAdvance,H.placeAdvance]
    omega

/-- IV，第 29–30、34 页。更强区分。先奇后偶序中，零有前项而无紧邻前项。 -/
theorem gapAtZero :
    (∃ x, oddsFirst H x H.origin) ∧
    ∀ x, oddsFirst H x H.origin → ∃ y, oddsFirst H x y ∧ oddsFirst H y H.origin := by
  constructor
  · refine ⟨H.advance H.origin,?_⟩
    unfold oddsFirst
    rw [H.placeAdvance,H.placeOrigin]
    decide
  · intro x h
    refine ⟨H.advance (H.advance x),?_⟩
    unfold oddsFirst at h ⊢
    rw [H.placeOrigin] at h
    simp only [H.placeOrigin,H.placeAdvance]
    omega

/-- IV，第11–25段，第 32–34 页。补出“包含其平方”与非自反的组合等价。 -/
theorem squareTest (R : A → A → Prop) :
    ((∀ x, ¬ R x x) ∧ (∀ x y z, R x y → R y z → R x z)) ↔
      (∀ x z, square R x z → R x z ∧ x ≠ z) := by
  constructor
  · rintro ⟨d,t⟩ x z ⟨y,p,q⟩
    exact ⟨t _ _ _ p q,fun e => d x (e.symm ▸ t x y z p q)⟩
  · intro h
    exact ⟨fun x e => (h x x ⟨x,e,e⟩).2 rfl, fun x y z p q => (h x z ⟨y,p,q⟩).1⟩

/-- IV，第 32–34 页。两条互不相交的亲缘支系、≤、大于或小于。
第三例取两个方向的边，合成会落回起点。第一例的两点都在实际关系域中。 -/
def branches (x y : Bool × Nat) := x.1 = y.1 ∧ x.2 < y.2

theorem independent :
    ((∀ x, ¬ branches x x) ∧ (∀ x y z, branches x y → branches y z → branches x z) ∧
      (∀ x, inField branches x) ∧ ¬ Serial branches) ∧
    ((∀ x y z : Nat, x ≤ y → y ≤ z → x ≤ z) ∧
      (∀ x y : Nat, x ≠ y → x ≤ y ∨ y ≤ x) ∧ ¬ Serial (fun x y : Nat => x ≤ y)) ∧
    ((∀ x : Nat, ¬ x ≠ x) ∧ (∀ x y : Nat, x ≠ y → x ≠ y ∨ y ≠ x) ∧
      ¬ Serial (fun x y : Nat => x ≠ y)) := by
  refine ⟨⟨fun _ e => Nat.lt_irrefl _ e.2,
    fun _ _ _ p q => ⟨p.1.trans q.1,Nat.lt_trans p.2 q.2⟩,
    fun x => Or.inl ⟨(x.1,x.2+1),rfl,Nat.lt_succ_self _⟩,?_⟩,
    ⟨fun _ _ _ => Nat.le_trans,fun x y _ => Nat.le_total x y,
      fun s => s.diverse 0 (Nat.le_refl _)⟩,
    ⟨fun _ h => h rfl,fun _ _ d => Or.inl d,?_⟩⟩
  · intro s
    rcases s.connected (false,0) (true,0) (by decide) with e | e
    · exact Bool.false_ne_true e.1
    · exact Bool.false_ne_true e.1.symm
  · intro s
    exact s.diverse 0 (s.trans (show (0 : Nat) ≠ 1 by decide) (by decide))

/-- IV，第36–43段，第 35–37 页。复用弗雷格 §91 讨论的公式133。限制到从根可达者，
连通性由单值取得。正祖先关系成序恰好还要求可达部分无环。 -/
def onPosterity (R : A → A → Prop) (a : A) (x y : Subtype (Reach R a)) :=
  Follows R x.val y.val

theorem ancestralOrder (R : A → A → Prop) (a : A)
    (single : ∀ x y z, R x y → R x z → y = z) :
    Serial (onPosterity R a) ↔ ∀ x, Reach R a x → ¬ Follows R x x := by
  constructor
  · exact fun s x p => s.diverse ⟨x,p⟩
  · intro noLoop
    refine ⟨fun x => noLoop x.val x.property, fun p q => followsTrans p q,?_⟩
    intro x y d
    have ne : x.val ≠ y.val := fun e => d (subEquality e)
    change Follows R x.val y.val ∨ Follows R y.val x.val
    rcases x.property with ex | px
    · rw [← ex]
      exact Or.inl (y.property.resolve_left (fun e => ne (ex.symm.trans e)))
    rcases y.property with ey | py
    · rw [← ey]
      exact Or.inr px
    rcases Admission.formula133 single px py with p | e | q
    · exact Or.inr p
    · exact False.elim (ne e.symm)
    · exact Or.inl q

/-- IV，第44段，第 37–38 页。稠密性蕴涵没有紧邻对，故由紧邻生成的严格后裔为空。 -/
def consecutive (R : A → A → Prop) (x y : A) :=
  R x y ∧ ¬ ∃ z, R x z ∧ R z y

theorem denseFailure (R : A → A → Prop)
    (dense : ∀ x y, R x y → ∃ z, R x z ∧ R z y) (x y : A) :
    ¬ Follows (consecutive R) x y :=
  fun h => h (fun _ => False) (fun z e => e.2 (dense x z e.1)) (fun _ _ p _ => p)

/-- IV，第53–59段，第 39–40 页。B a x b 的中项 x 介于两端。
第5条的结论是 b 在 a 和 y 之间。这里完整列出七条，随后区分实际依赖。 -/
structure SixLaws (B : A → A → A → Prop) : Prop where
  ends : ∀ {a x b}, B a x b → a ≠ b
  turn : ∀ {a x b}, B a x b → B b x a
  near : ∀ {a x b}, B a x b → x ≠ a
  inner : ∀ {a x b y}, B a x b → B a y x → B a y b
  inside : ∀ {a b x y}, B a x b → B a y b → x = y ∨ B a x y ∨ B y x b
  ray : ∀ {a b x y}, B a b x → B a b y → x = y ∨ B b x y ∨ B b y x

-- 条件 1–4、6、7 构成 SixLaws。在此另列条件 5。
structure BetweenLaws (B : A → A → A → Prop) extends SixLaws B : Prop where
  extend : ∀ {a x b y}, B a x b → B x b y → B a b y

variable {B : A → A → A → Prop} {a b x y z : A}
theorem clash (T : SixLaws B) (p : B a x y) (q : B a y x) : False :=
  T.near (T.turn (T.inner p q)) rfl

/-- IV，第46、48–51、60段。将五区编号 0 至 4。第一项使用端点交换后的写法。 -/
inductive Zone (B : A → A → A → Prop) (a b x : A) : Nat → Prop where
  | west (h : B b a x) : Zone B a b x 0
  | atA (h : x = a) : Zone B a b x 1
  | middle (h : B a x b) : Zone B a b x 2
  | atB (h : x = b) : Zone B a b x 3
  | east (h : B a b x) : Zone B a b x 4

def line (B : A → A → A → Prop) (a b x : A) := ∃ i, Zone B a b x i

theorem uniqueRegion (T : SixLaws B) (d : a ≠ b) {i j} (hp : Zone B a b x i) (hq : Zone B a b x j) :
    i = j := by
  cases hp with
  | west p =>
    cases hq with
    | west q => rfl
    | atA q => exact False.elim (T.near (T.turn p) q.symm)
    | middle q => exact False.elim (clash T p (T.turn q))
    | atB q => exact False.elim (T.ends p q.symm)
    | east q => exact False.elim (clash T (T.turn p) (T.turn q))
  | atA p =>
    cases hq with
    | west q => exact False.elim (T.near (T.turn q) p.symm)
    | atA q => rfl
    | middle q => exact False.elim (T.near q p)
    | atB q => exact False.elim (d (p.symm.trans q))
    | east q => exact False.elim (T.ends q p.symm)
  | middle p =>
    cases hq with
    | west q => exact False.elim (clash T q (T.turn p))
    | atA q => exact False.elim (T.near p q)
    | middle q => rfl
    | atB q => exact False.elim (T.near (T.turn p) q)
    | east q => exact False.elim (clash T p q)
  | atB p =>
    cases hq with
    | west q => exact False.elim (T.ends q p.symm)
    | atA q => exact False.elim (d (q.symm.trans p))
    | middle q => exact False.elim (T.near (T.turn q) p)
    | atB q => rfl
    | east q => exact False.elim (T.near (T.turn q) p.symm)
  | east p =>
    cases hq with
    | west q => exact False.elim (clash T (T.turn q) (T.turn p))
    | atA q => exact False.elim (T.ends p q.symm)
    | middle q => exact False.elim (clash T q p)
    | atB q => exact False.elim (T.near (T.turn p) q.symm)
    | east q => rfl

/-- IV，第61–67段。规则1、4、7给出区内方向。两个锚点区内无严格关系。 -/
def localLeft (B : A → A → A → Prop) (a b : A) : Nat → A → A → Prop
  | 0, x, y => B x y a
  | 2, x, y => B x y b
  | 4, x, y => B b x y
  | _, _, _ => False

theorem middleCompare (T : SixLaws B) (p : B a x b) (q : B a y b) (d : x ≠ y) :
    B x y b ∨ B y x b := by
  rcases T.inside p q with e | h | h
  · exact False.elim (d e)
  · rcases T.inside q p with e | k | k
    · exact False.elim (d e.symm)
    · exact False.elim (clash T h k)
    · exact Or.inl k
  · exact Or.inr h

theorem localCompare (T : SixLaws B) {i} (p : Zone B a b x i) (q : Zone B a b y i) (d : x ≠ y) :
    localLeft B a b i x y ∨ localLeft B a b i y x := by
  cases p <;> cases q
  · rename_i hp hq
    rcases T.ray hp hq with e | h | h
    · exact False.elim (d e)
    · exact Or.inr (T.turn h)
    · exact Or.inl (T.turn h)
  · rename_i hp hq
    exact False.elim (d (hp.trans hq.symm))
  · rename_i hp hq
    exact middleCompare T hp hq d
  · rename_i hp hq
    exact False.elim (d (hp.trans hq.symm))
  · rename_i hp hq
    exact (T.ray hp hq).resolve_left d

theorem localTrans (T : SixLaws B) {i} (r : Zone B a b x i)
    (h : localLeft B a b i x y) (k : localLeft B a b i y z) : localLeft B a b i x z := by
  cases r
  · exact T.turn (T.inner (T.turn h) (T.turn k))
  · exact False.elim h
  · exact T.turn (T.inner (T.turn h) (T.turn k))
  · exact False.elim h
  · exact T.inner k h

theorem localIrrefl (T : SixLaws B) {i} (r : Zone B a b x i) : ¬ localLeft B a b i x x := by
  intro h
  cases r
  · exact T.near h rfl
  · exact h
  · exact T.near h rfl
  · exact h
  · exact T.near (T.turn h) rfl

/-- IV，第61–68段。规则2、3、5、6合写为区号的严格递增。只比较直线上的点。 -/
def leftOf (B : A → A → A → Prop) (a b : A) (x y : Subtype (line B a b)) :=
  ∃ i j, Zone B a b x.val i ∧ Zone B a b y.val j ∧
    (i < j ∨ (i = j ∧ localLeft B a b i x.val y.val))

theorem lineSerial (T : SixLaws B) (d : a ≠ b) : Serial (leftOf B a b) where
  diverse := by
    rintro x ⟨i,j,p,q,h⟩
    have e := uniqueRegion T d p q
    subst j
    exact localIrrefl T p ((h.resolve_left (Nat.lt_irrefl i)).2)
  trans := by
    rintro x y z ⟨i,j,p,q,h⟩ ⟨k,l,r,s,g⟩
    have e := uniqueRegion T d q r
    subst k
    refine ⟨i,l,p,s,?_⟩
    rcases h with h | ⟨e,h⟩
    · rcases g with g | ⟨f,_⟩
      · exact Or.inl (Nat.lt_trans h g)
      · exact Or.inl (f ▸ h)
    · subst j
      rcases g with g | ⟨f,k⟩
      · exact Or.inl g
      · exact Or.inr ⟨f,localTrans T p h k⟩
  connected := by
    intro x y ne
    obtain ⟨i,p⟩ := x.property
    obtain ⟨j,q⟩ := y.property
    rcases Nat.lt_trichotomy i j with h | e | h
    · exact Or.inl ⟨i,j,p,q,Or.inl h⟩
    · subst j
      rcases localCompare T p q (fun f => ne (subEquality f)) with h | h
      · exact Or.inl ⟨i,i,p,q,Or.inr ⟨rfl,h⟩⟩
      · exact Or.inr ⟨i,i,q,p,Or.inr ⟨rfl,h⟩⟩
    · exact Or.inr ⟨j,i,q,p,Or.inl h⟩

/-- IV，第60段。锚点本身属于所定义的直线，无需先假定中段有点。 -/
def anchorA (B : A → A → A → Prop) (a b : A) : Subtype (line B a b) :=
  ⟨a,1,.atA rfl⟩

def anchorB (B : A → A → A → Prop) (a b : A) : Subtype (line B a b) :=
  ⟨b,3,.atB rfl⟩

theorem forwardAnchors (B : A → A → A → Prop) (a b : A) :
    leftOf B a b (anchorA B a b) (anchorB B a b) :=
  ⟨1,3,.atA rfl,.atB rfl,Or.inl (by decide)⟩

/-- 左于的实际关系域也恰好覆盖直线。用第二锚点见证第一锚点，
其余点与第一锚点可比。不借稠密性。 -/
theorem fullLine (T : SixLaws B) (d : a ≠ b) (x : Subtype (line B a b)) :
    inField (leftOf B a b) x := by
  by_cases e : x = anchorA B a b
  · subst x
    exact Or.inl ⟨_,forwardAnchors B a b⟩
  · rcases (lineSerial T d).connected x _ e with h | h
    · exact Or.inl ⟨_,h⟩
    · exact Or.inr ⟨_,h⟩

/-- IV，第48、60–68段。生成的序恰好取回原来的开区间。 -/
theorem recoveredMiddle (T : SixLaws B) (d : a ≠ b) (x : Subtype (line B a b)) :
    (leftOf B a b (anchorA B a b) x ∧ leftOf B a b x (anchorB B a b)) ↔
    B a x.val b := by
  constructor
  · rintro ⟨⟨i,j,p,q,h⟩,⟨k,l,r,s,g⟩⟩
    have e : i = 1 := uniqueRegion T d p (.atA rfl)
    have f : l = 3 := uniqueRegion T d s (.atB rfl)
    have w := uniqueRegion T d q r
    subst i
    subst l
    subst k
    have low : 1 < j := h.resolve_right (fun u => u.2)
    have high : j < 3 := by
      rcases g with g | ⟨eq,inc⟩
      · exact g
      · subst j
        exact False.elim inc
    have eq : j = 2 := by omega
    subst j
    cases q
    assumption
  · intro h
    exact ⟨⟨1,2,.atA rfl,.middle h,Or.inl (by decide)⟩,
      ⟨2,3,.middle h,.atB rfl,Or.inl (by decide)⟩⟩

/-- IV，第57、60段。第5条的另一作用。取最左区与最右区各一点，
原三项关系也把两个锚点都列入两点之间。仅有分区比较时不曾调用此条。 -/
theorem outerSpan (T : BetweenLaws B) (p : B b a x) (q : B a b y) :
    B x a y ∧ B x b y :=
  ⟨T.turn (T.extend (T.turn q) p), T.extend (T.turn p) q⟩

/-- 锚点相异是第60段固定先后的条件。一旦合并，两锚点仍按区号比较，
却成为同一对象，因而立即违反非自反性。 -/
theorem anchorCondition (T : SixLaws B) :
    Serial (leftOf B a b) ↔ a ≠ b := by
  constructor
  · intro order eq
    have same : anchorA B a b = anchorB B a b := subEquality eq
    have h := forwardAnchors B a b
    rw [same] at h
    exact order.diverse _ h
  · exact lineSerial T

end PhilosophyLean.Russell.Book.Orders

namespace PhilosophyLean.Russell.Book.Orders
open PhilosophyLean.Russell.Book

/-- 第 IV 章条件 5 的精确作用。条件 2 可交换端点，条件 5 恰补齐两外点
之间的两条介于判断。反向只须取后一个判断。 -/
theorem outerSpanCriterion {A : Type} {B : A → A → A → Prop} (T : SixLaws B) :
    BetweenLaws B ↔ ∀ a b x y, B b a x → B a b y → B x a y ∧ B x b y := by
  constructor
  · exact fun L _ _ _ _ p q => outerSpan L p q
  · intro h
    exact ⟨T, fun {a x b y} p q => (h x b a y (T.turn p) q).2⟩

/- 仅有两段重叠的三点资料。west–first–second 与 first–second–east
都允许交换端点，不给最外两点指定任何中间项。 -/
inductive Site where
  | west | first | second | east
  deriving DecidableEq
open Site

inductive Sparse : Site → Site → Site → Prop where
  | left : Sparse west first second
  | leftRev : Sparse second first west
  | right : Sparse first second east
  | rightRev : Sparse east second first

theorem sparseSix : SixLaws Sparse where
  ends := by intro _ _ _ p; cases p <;> decide
  near := by intro _ _ _ p; cases p <;> decide
  turn := by intro _ _ _ p; cases p <;> constructor
  inner := by intro _ _ _ _ p q; cases p <;> cases q
  inside := by intro _ _ _ _ p q; cases p <;> cases q <;> exact Or.inl rfl
  ray := by intro _ _ _ _ p q; cases p <;> cases q <;> exact Or.inl rfl

/-- 取内部两点作锚，四点都落在所生的序里。改以两端作锚，
同一介于关系给出的直线上却没有第一内点。第 5 条独立于其余六条。 -/
theorem changingAnchors :
    (∀ x, line Sparse first second x) ∧
    Serial (leftOf Sparse first second) ∧
    ¬line Sparse west east first ∧ ¬BetweenLaws Sparse := by
  refine ⟨?_,lineSerial sparseSix (by decide),?_,?_⟩
  · intro x
    cases x with
    | west => exact ⟨0,.west .leftRev⟩
    | first => exact ⟨1,.atA rfl⟩
    | second => exact ⟨3,.atB rfl⟩
    | east => exact ⟨4,.east .right⟩
  · rintro ⟨_,h⟩
    cases h with
    | west h => cases h
    | atA h => cases h
    | middle h => cases h
    | atB h => cases h
    | east h => cases h
  · intro h
    have p := h.extend Sparse.left Sparse.right
    cases p

end PhilosophyLean.Russell.Book.Orders

namespace PhilosophyLean.Frege.Book.Concepts
open PhilosophyLean.Frege PhilosophyLean.Frege.Book
universe u v
variable {A : Type u} {B : Type v}

/- §§37–39。把三项列举推广到任意非空的一族名称。 -/
theorem coalescence (C : Counting A B) {I : Type v} (name : I → A) (i : I) :
    C.count (fun x => ∃ j, name j = x) = C.count (fun x => x = name i) ↔
      ∀ j, name j = name i := by
  rw [C.oneIff]
  constructor
  · exact fun h j => h.2 _ _ ⟨j,rfl⟩ ⟨i,rfl⟩
  · intro h
    refine ⟨⟨_,i,rfl⟩,?_⟩
    rintro _ _ ⟨j,rfl⟩ ⟨k,rfl⟩
    exact (h j).trans (h k).symm

/-- §§38、42–43。列出实际逐一标过的对象。列表保留顺序，谓词只记哪些对象出现过。
使用后文的直接后继关系检验表长的意义，未把计数过程充作数的定义。 -/
def entries : List A → A → Prop
  | [], _ => False
  | a :: xs, x => x = a ∨ entries xs x

def once : List A → Prop
  | [] => True
  | a :: xs => ¬ entries xs a ∧ once xs

theorem freshStep (C : Counting A B) {a : A} {xs : List A} (h : ¬ entries xs a) :
    C.Next (C.count (entries xs)) (C.count (entries (a :: xs))) := by
  refine ⟨_,a,Or.inl rfl,?_,rfl⟩
  apply congrArg C.count
  funext y
  apply propext
  constructor
  · rintro ⟨rfl | e,d⟩
    · exact False.elim (d rfl)
    · exact e
  · exact fun e => ⟨Or.inr e,fun d => h (d ▸ e)⟩

/-- 同一列表中没有重计时，两个所计概念的数相等，恰当且仅当标记次数相等。 -/
theorem countByStrokes (C : Counting A B) {xs ys : List A} (hx : once xs) (hy : once ys) :
    C.count (entries xs) = C.count (entries ys) ↔ xs.length = ys.length := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact iff_of_true rfl rfl
    | cons b ys =>
      apply iff_of_false _ (by simp)
      intro e
      have s := freshStep C hy.1
      rw [← e, (C.zeroIff (entries [])).mpr (fun _ => id)] at s
      exact C.noBeforeZero s
  | cons a xs ih =>
    cases ys with
    | nil =>
      apply iff_of_false _ (by simp)
      intro e
      have s := freshStep C hx.1
      rw [e, (C.zeroIff (entries [])).mpr (fun _ => id)] at s
      exact C.noBeforeZero s
    | cons b ys =>
      have l := freshStep C hx.1
      have r := freshStep C hy.1
      simp only [List.length_cons,Nat.succ.injEq]
      rw [← ih hx.2 hy.2]
      constructor
      · intro e
        rw [e] at l
        exact C.previousUnique l r
      · intro e
        rw [e] at l
        exact C.nextUnique l r

/-- §38，原页49。把带撇号对象的减法解释成从原集合删除对应物。
这样的删除无法降为只依赖两个计数值的二元运算。 -/
theorem removalNotSubtraction (C : Counting Nat B) :
    ¬ ∃ op : B → B → B, ∀ xs ys : List Nat, once xs → once ys →
      op (C.count (entries xs)) (C.count (entries ys)) =
        C.count (fun i => entries xs i ∧ ¬ entries ys i) := by
  rintro ⟨op,h⟩
  have e := (countByStrokes C (xs:=[2,3]) (ys:=[4,5])
    (by simp [once,entries]) (by simp [once,entries])).mpr rfl
  have l := h [1,2,3] [2,3] (by simp [once,entries]) (by simp [once,entries])
  have r := h [1,2,3] [4,5] (by simp [once,entries]) (by simp [once,entries])
  rw [e,r] at l
  have single : (fun i => entries [1,2,3] i ∧ ¬ entries [2,3] i) =
      (fun i : Nat => i = 1) := by
    funext i
    simp [entries]
    omega
  rw [single] at l
  have bad := ((C.oneIff 1 _).mp l).2 1 2 (by simp [entries]) (by simp [entries])
  omega

/-- §38, pp. 49–50. The three roots are exactly those given in §38. The correspondence counts
distinct roots, while the addition uses their values. -/
theorem threeRootsAndEleven :
    ∀ (B : Type v) (C : (Counting Nat B)), (Counting.count C ((entries (2 :: 5 :: 4 :: [])))) =
      (Counting.count C ((entries (1 :: 2 :: 3 :: [])))) ∧ 2 + 5 + 4 = 11 ∧ 2 + 5 + 4 ≠ 1 + 1 + 1 := by
  intro B C
  exact ⟨(countByStrokes C (xs:=[2,5,4]) (ys:=[1,2,3])
    (by simp [once,entries]) (by simp [once,entries])).mpr rfl,rfl,by decide⟩

/-- §§40–41，原页51–54。数字只作位置编码。等数不限制两时刻的正间隔。 -/
theorem intervalFree (C : Counting Nat B) (i j : Nat) :
    C.count (entries [0,i+1]) = C.count (entries [0,j+1]) :=
  (countByStrokes C (by simp [once,entries]) (by simp [once,entries])).mpr rfl

/-- §§42–43，原页54–55。逐项记号本身即使等长，若容许重计，所指可有不同的数。 -/
theorem unfaithfulStrokes (C : Counting A B) {a b : A} (ne : a ≠ b) :
    [a,a].length = [a,b].length ∧ C.count (entries [a,a]) ≠ C.count (entries [a,b]) := by
  refine ⟨rfl,?_⟩
  have e : entries [a,a] = (fun x => x = a) := by funext x; simp [entries]
  rw [e]
  intro h
  exact ne (((C.oneIff a _).mp h.symm).2 a b (Or.inl rfl) (Or.inr (Or.inl rfl)))

/- §43，原页 54–55。施罗德引文用 1 和 + 两个字形。
   加号把一道道划记隔开。空表表示什么都不写。 -/
inductive Stroke where
  | one
  | plus

def writing : Nat → List Stroke
  | 0 => []
  | 1 => [.one]
  | n+2 => .one :: .plus :: writing (n+1)

def readOnes : List Stroke → Nat
  | [] => 0
  | .one :: xs => readOnes xs + 1
  | .plus :: xs => readOnes xs

theorem readWriting (n : Nat) : readOnes (writing n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ k => exact congrArg Nat.succ ih

theorem sameWriting (C : Counting A B) {xs ys : List A} (hx : once xs) (hy : once ys) :
    writing xs.length = writing ys.length ↔ C.count (entries xs) = C.count (entries ys) := by
  rw [countByStrokes C hx hy]
  constructor
  · intro e
    have h := congrArg readOnes e
    rwa [readWriting,readWriting] at h
  · exact congrArg writing

/-- §44，原页56。若两名所指确实各是极且相异，要从相异推进到恰有两极，
还须排除其他极。计数相等反过来也能推出穷尽性。 -/
theorem poles (C : Counting A B) (F : A → Prop) {n s : A} (hn : F n) (hs : F s)
    (d : n ≠ s) :
    C.count F = C.count (entries [n,s]) ↔ ∀ x, F x → x = n ∨ x = s := by
  constructor
  · intro e x hx
    by_cases q : x = n
    · exact Or.inl q
    have u : C.Next (C.count (without F n)) (C.count F) := ⟨F,n,hn,rfl,rfl⟩
    rw [e] at u
    have eq := C.previousUnique u (freshStep C (a:=n) (xs:=[s]) (by simp [entries,d]))
    have single : entries [s] = (fun i => i = s) := by funext i; simp [entries]
    rw [single] at eq
    exact Or.inr (((C.oneIff s _).mp eq).2 x s ⟨hx,q⟩ ⟨hs,d.symm⟩)
  · intro cover
    apply congrArg C.count
    funext x
    simp only [entries,or_false]
    exact propext ⟨cover x,fun h => h.elim (fun e => e.symm ▸ hn) (fun e => e.symm ▸ hs)⟩

/-- §§44–45，原页56–59。若仅保留成对的差异事实，空概念与单例连差异的
两端都不能提供。即使把全部有名的差异都给出，仍然无法由此恢复数。 -/
def distinctPairs (F : A → Prop) : A → A → Prop := fun x y => F x ∧ F y ∧ x ≠ y

theorem noPairReader (C : Counting A B) (a : A) :
    ¬ ∃ read : (A → A → Prop) → B, ∀ F, read (distinctPairs F) = C.count F := by
  rintro ⟨read,h⟩
  have e : distinctPairs (fun x : A => x ≠ x) = distinctPairs (fun x => x = a) := by
    funext x y
    exact propext ⟨fun m => False.elim (m.1 rfl),
      fun m => False.elim (m.2.2 (m.1.trans m.2.1.symm))⟩
  have eq := (h _).symm.trans ((congrArg read e).trans (h _))
  exact (C.zeroIff _).mp eq.symm a rfl

/-- §44，原页56末至57首。每添一项就增加与先前各项的一次不重复比较。 -/
def pairChecks : Nat → Nat
  | 0 => 0
  | n+1 => pairChecks n + n

theorem pairFormula (n : Nat) : 2 * pairChecks (n+1) = (n+1)*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairChecks,Nat.mul_add,ih,Nat.succ_mul (n+1),Nat.mul_succ (n+1)]
    omega


/-- §44。若名称可以同指，恰好两极也不迫使这两个名称各占一极。
反向以第三极作反例。这里考察弱语义，未以方位含义指定两名的所指。 -/
theorem poleCountermodels (C : Counting Nat B) :
    (∃ (F : Nat → Prop) (n s : Nat), F n ∧ F s ∧ n ≠ s ∧
      C.count F ≠ C.count (entries [0,1])) ∧
    (∃ (F : Nat → Prop) (n s : Nat), F n ∧ F s ∧ n = s ∧
      C.count F = C.count (entries [0,1])) := by
  constructor
  · refine ⟨fun _ => True,0,1,True.intro,True.intro,by decide,?_⟩
    intro h
    have e := (poles C (fun _ => True) (n:=0) (s:=1) True.intro True.intro
      (by decide)).mp h 2 True.intro
    omega
  · exact ⟨entries [0,1],0,0,Or.inl rfl,Or.inl rfl,rfl,rfl⟩

/-- §46，原页 59–60。数值若变，必有某个对象的隶属发生变化。 -/
theorem membershipChange (C : Counting A B) {T : Type v} (memberOf : T → A → Prop)
    (t r : T) (diff : C.count (memberOf t) ≠ C.count (memberOf r)) :
    ∃ x, ¬ (memberOf t x ↔ memberOf r x) := by
  apply Classical.byContradiction
  intro no
  apply diff
  apply congrArg C.count
  funext x
  exact propext (Classical.byContradiction (fun e => no ⟨x,e⟩))

/-- §46, pp. 59–60. The utterance time varies, while the time to which membership is referred
is fixed. Equality of the extensions suffices for equality of the numbers. -/
theorem membershipAtTheTurnOf1883 :
    ∀ (A : Type u) (B Time : Type v) (C : (Counting A B)) (member thenMember : Time → A → Prop)
      (berlin1883 : Time), (∀ (t : Time) (x : A), (thenMember t x) ↔ (member berlin1883 x)) → (∀
      (t r : Time), (Counting.count C ((thenMember t))) = (Counting.count C ((thenMember r)))) := by
  intro A B Time C member thenMember berlin1883 fixed t r
  apply congrArg C.count
  funext x
  exact propext ((fixed t x).trans (fixed r x).symm)

/-- §47, pp. 60–61. The instance premise is exactly the further premise Frege identifies. The
claim about the content of the universal judgment is independent of the observations that
establish it. -/
theorem aWhaleBeforeUs :
    ∀ (A : Type u) (whale mammal : A → Prop) (a : A), (∀ (x : A), (whale x) → (mammal x)) → (whale
      a) → (mammal a) := by
  intro A whale mammal a subsumption instanceOfWhale
  exact subsumption a instanceOfWhale

/-- §49, p. 62, using §76, pp. 89–90. The example is Spinoza’s as quoted by Frege. The proof
uses the common concept of a coin in the hand and removes the imperial, in accordance with
§76. -/
theorem twoCoinsInHand :
    ∀ (A : Type u) (B : Type v) (C : (Counting A B)) (held coin : A → Prop) (sesterce imperial :
      A), sesterce ≠ imperial → (∀ (x : A), (held x) ↔ x = sesterce ∨ x = imperial) → (coin
      sesterce) → (coin imperial) → (Counting.Next C ((Counting.count C (fun (x : A) => x =
      sesterce))) ((Counting.count C (fun (x : A) => (held x) ∧ (coin x))))) := by
  intro A B C held coin s i d hand sCoin iCoin
  refine ⟨fun x => held x ∧ coin x,i,⟨(hand i).mpr (Or.inr rfl),iCoin⟩,?_,rfl⟩
  apply congrArg C.count
  funext x
  apply propext
  constructor
  · exact fun h => ((hand x).mp h.1.1).resolve_right h.2
  · rintro rfl
    exact ⟨⟨(hand _).mpr (Or.inl rfl),sCoin⟩,d⟩

/-- §52，原页64。“四匹骏马”的四不能充当逐一检验的形容词。
以下选定任何至少有两个实例的目标概念，并容许只在非空子概念上检验此翻译。 -/
theorem noNumericalAdjective (C : Counting A B) (F : A → Prop) {a b : A}
    (fa : F a) (fb : F b) (d : a ≠ b) :
    ¬ ∃ P : A → Prop, ∀ G : A → Prop, (∃ x, G x) → (∀ x, G x → F x) →
      (C.count G = C.count F ↔ ∀ x, G x → P x) := by
  rintro ⟨P,h⟩
  have all := (h F ⟨a,fa⟩ (fun _ => id)).mp rfl
  have e := (h (fun x => x = a) ⟨a,rfl⟩ (fun x eq => eq.symm ▸ fa)).mpr
    (fun _ eq => eq.symm ▸ all a fa)
  exact (Measure.plurality C a F).mp ⟨a,b,fa,fb,d⟩ |>.2 e.symm

/-- §53, p. 64, using §§74–75, pp. 87–89. The geometric laws enter as premises. Measures are
integral in a common unit with positive measure for a right angle. The proof allows the right
angle at any vertex. -/
theorem zeroRightEquilateralTriangles :
    ∀ (A : Type u) (B : Type v) (C : (Counting A B)) (triangle equilateral : A → Prop) (p q r : A
      → Nat) (right : Nat), 0 < right → (∀ (x : A), (triangle x) → (p x) + (q x) + (r x) = right +
      right) → (∀ (x : A), (triangle x) → (equilateral x) → (p x) = (q x) ∧ (q x) = (r x)) →
      (Counting.count C (fun (x : A) => (triangle x) ∧ (equilateral x) ∧ ((p x) = right ∨ (q x) =
      right ∨ (r x) = right))) = (Counting.zero C) := by
  intro A B C triangle equilateral p q r right pos sum angles
  apply (C.zeroIff _).mpr
  rintro x ⟨t,e,h⟩
  have k := sum x t
  have a := angles x t e
  omega

/-- §53, p. 65, using §§75–78, pp. 88–91. The mark applies to any instance already given.
Getting an instance or proving it unique uses the separate cardinal criteria. The singleton at
a represents one. -/
theorem existenceAndTheMarks :
    ∀ (A : Type u) (B : Type v) (C : (Counting A B)) (F mark : A → Prop) (a : A), (∀ (x : A), (F
      x) → (mark x)) → ((∃ (x : A), (F x) ∧ (mark x)) ↔ (Counting.count C F) ≠ (Counting.zero C))
      ∧ ((∃ (x : A), (F x) ∧ (mark x) ∧ (∀ (y : A), (F y) → y = x)) ↔ (Counting.count C F) =
      (Counting.count C (fun (x : A) => x = a))) := by
  intro A B C F mark a has
  rw [← C.existsIff,C.oneIff]
  constructor
  · exact ⟨fun ⟨x,h,_⟩ => ⟨x,h⟩,fun ⟨x,h⟩ => ⟨x,h,has x h⟩⟩
  · constructor
    · rintro ⟨x,h,_,uniq⟩
      exact ⟨⟨x,h⟩,fun y z k l => (uniq y k).trans (uniq z l).symm⟩
    · rintro ⟨⟨x,h⟩,uniq⟩
      exact ⟨x,h,has x h,fun y k => uniq y x k h⟩

/-- §53。若高阶概念是“恰有一例”，则地球的卫星概念可落入它；
天体概念即使是后者的上位概念，也未必落入。此处把天体中另有一物明列为前提。 -/
theorem secondOrderMembership (C : Counting A B) (moon body : A → Prop) {a b : A}
    (only : ∀ x, moon x ↔ x = a) (incl : ∀ x, moon x → body x) (other : body b) (d : a ≠ b) :
    C.count moon = C.count (fun x => x = a) ∧
    C.count body ≠ C.count (fun x => x = a) := by
  have ha := (only a).mpr rfl
  exact ⟨congrArg C.count (funext fun x => propext (only x)),
    ((Measure.plurality C a body).mp ⟨a,b,incl a ha,other,d⟩).2⟩


/-- §54，原页66。若概念有无穷多互异实例，删去一个仍然如此。
只在序列遇到被删点的情况下截取它之后的尾列。 -/
def endless (F : A → Prop) :=
  ∃ f : Nat → A, (∀ i, F (f i)) ∧ ∀ i j, f i = f j → i = j

theorem removeFromEndless {F : A → Prop} (h : endless F) (x : A) :
    endless (without F x) := by
  obtain ⟨f,hf,inj⟩ := h
  by_cases hx : ∃ i, f i = x
  · obtain ⟨i,rfl⟩ := hx
    refine ⟨fun j => f (i+1+j),fun j => ⟨hf _,?_⟩,?_⟩
    · intro e
      have eq := inj _ _ e
      omega
    · intro j k e
      have eq := inj _ _ e
      omega
  · exact ⟨f,fun i => ⟨hf i,fun e => hx ⟨i,e⟩⟩,inj⟩

theorem transferEndless {F G : A → Prop} (same : Equinumerous F G) (h : endless F) :
    endless G := by
  obtain ⟨m⟩ := same
  obtain ⟨f,hf,inj⟩ := h
  let g := fun i => imageOf m ⟨f i,hf i⟩
  refine ⟨fun i => (g i).val,fun i => (g i).property,?_⟩
  intro i j e
  have eq : g i = g j := subEquality e
  exact inj i j (congrArg Subtype.val (imageInjective m eq))

/-- 调用后文有限数的定义。对零起始的后继链作归纳，
每步先转移到该步见证的概念上，再删去新增的一例。 -/
theorem finiteBound (C : Counting A B) {n : B} (fin : C.Finite n) :
    ∀ F, C.count F = n → ¬ endless F := by
  apply reachInduction fin (fun k => ∀ F, C.count F = k → ¬ endless F)
  · rintro F h ⟨f,hf,_⟩
    exact (C.zeroIff F).mp h _ (hf 0)
  · rintro i j ih ⟨G,a,_,prev,total⟩ F eq long
    have m := (C.criterion F G).mp (eq.trans total.symm)
    exact ih _ prev (removeFromEndless (transferEndless m long) a)

/-- §54。解释“任意分割”为从每一符合概念的实例均能再取一个合格的真部分。
真部分关系补设为传递、反自反。用经典选择逐次截取，得互异的实例。 -/
theorem descent (F : A → Prop) (part : A → A → Prop)
    (ir : ∀ a, ¬ part a a) (tr : ∀ a b c, part a b → part b c → part a c)
    (start : ∃ a, F a) (split : ∀ a, F a → ∃ b, F b ∧ part b a) : endless F := by
  obtain ⟨a,ha⟩ := start
  let smaller := fun x : Subtype F =>
    (⟨Classical.choose (split x.val x.property),
      (Classical.choose_spec (split x.val x.property)).1⟩ : Subtype F)
  let f : Nat → Subtype F := fun n => Nat.rec ⟨a,ha⟩ (fun _ x => smaller x) n
  have step (i : Nat) : part (f (i+1)).val (f i).val :=
    (Classical.choose_spec (split (f i).val (f i).property)).2
  have chain (i j : Nat) (lt : i < j) : part (f j).val (f i).val := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases eq : i = j
      · subst i
        exact step j
      · exact tr _ _ _ (step j) (ih (by omega))
  refine ⟨fun i => (f i).val,fun i => (f i).property,?_⟩
  intro i j eq
  change (f i).val = (f j).val at eq
  have l : ¬ i < j := by
    intro h
    have e := chain i j h
    rw [eq] at e
    exact ir _ e
  have r : ¬ j < i := by
    intro h
    have e := chain j i h
    rw [eq] at e
    exact ir _ e
  omega

theorem divisibilityExcludesFinite (C : Counting A B) (F : A → Prop) (part : A → A → Prop)
    (ir : ∀ a, ¬ part a a) (tr : ∀ a b c, part a b → part b c → part a c)
    (start : ∃ a, F a) (split : ∀ a, F a → ∃ b, F b ∧ part b a) :
    ¬ C.Finite (C.count F) :=
  fun fin => finiteBound C fin F rfl (descent F part ir tr start split)

/-- §54, p. 66. This spells out the restriction on arbitrary division under an irreflexive and
transitive proper-part relation. It concerns division into further instances of this very
concept. -/
theorem anUndividedInstance :
    ∀ (A : Type u) (B : Type v) (C : (Counting A B)) (F : A → Prop) (part : A → A → Prop), (∀ (a :
      A), ¬part a a) → (∀ (a b c : A), (part a b) → (part b c) → (part a c)) → (∃ (a : A), (F a))
      → (Counting.Finite C ((Counting.count C F))) → (∃ (a : A), (F a) ∧ ¬(∃ (b : A), (F b) ∧
      (part b a))) := by
  intro A B C F part ir tr has fin
  apply Classical.byContradiction
  intro no
  exact divisibilityExcludesFinite C F part ir tr has
    (fun a ha => Classical.byContradiction fun h => no ⟨a,ha,h⟩) fin

end PhilosophyLean.Frege.Book.Concepts

namespace PhilosophyLean.Russell.Book.Kinds

open PhilosophyLean.Frege PhilosophyLean.Frege.Book PhilosophyLean.Russell
open PhilosophyLean.Russell.Book.Orders
universe u v w
variable {A : Type u} {B : Type v} {C : Type w}

def rev (R : A → B → Prop) (b : B) (a : A) := R a b
def product (R : A → B → Prop) (S : B → C → Prop) (x : A) (z : C) :=
  ∃ y, R x y ∧ S y z
def dom (R : A → B → Prop) (a : A) := ∃ b, R a b
def Pairing (R : A → B → Prop) := OneMany R ∧ OneMany (rev R)

/- 第 IV 章第43段，第 36–37 页。反转严格后裔关系由遗传定义直接证明，
   不把任意关系改成全域函数。包括出发点的宽关系照旧用 Reach。 -/
theorem backwards {R : A → A → Prop} {x y : A} (h : Follows R x y) :
    Follows (rev R) y x :=
  h (fun t => Follows (rev R) t x)
    (fun _ e => edge e) (fun _ _ p e => prepend e (Or.inr p))

def around (R : A → A → Prop) (a x : A) := Reach R a x ∨ Reach (rev R) a x

def through (R : A → A → Prop) (a : A) (x y : Subtype (around R a)) :=
  Follows R x.val y.val

/- 后裔对与祖先对分别调用第四章的成序判据，后者须将关系反转。
   跨两侧的比较只用传递性。若起点孤立，取含起点的单项序；
   第三章另限起点须在关系域内时，只在该条件下应用。 -/
theorem bothSides (R : A → A → Prop) (a : A) (p : Pairing R) :
    Serial (through R a) ↔ ∀ x, around R a x → ¬ Follows R x x := by
  constructor
  · exact fun s x hx => s.diverse ⟨x,hx⟩
  intro no
  have forward := (ancestralOrder R a (fun _ _ _ h k => p.2 h k)).mpr
    (fun x e => no x (Or.inl e))
  have past := (ancestralOrder (rev R) a (fun _ _ _ h k => p.1 h k)).mpr
    (fun x e loop => no x (Or.inr e) (backwards loop))
  have bridge : ∀ x y, Reach (rev R) a x → Reach R a y → x ≠ y → Follows R x y := by
    rintro x y (ex | hx) (ey | hy) d
    · exact False.elim (d (ex.symm.trans ey))
    · exact ex ▸ hy
    · exact ey ▸ backwards hx
    · exact followsTrans (backwards hx) hy
  refine ⟨fun x => no x.val x.property,fun h k => followsTrans h k,?_⟩
  intro x y d
  have ne : x.val ≠ y.val := fun e => d (subEquality e)
  rcases x.property with fx | bx <;> rcases y.property with fy | byy
  · exact forward.connected ⟨_,fx⟩ ⟨_,fy⟩ (fun e => ne (by have h := congrArg Subtype.val e; exact h))
  · exact Or.inr (bridge _ _ byy fx (Ne.symm ne))
  · exact Or.inl (bridge _ _ bx fy ne)
  · rcases past.connected ⟨_,bx⟩ ⟨_,byy⟩ (fun e => ne (by have h := congrArg Subtype.val e; exact h)) with h|k
    · exact Or.inr (backwards (show Follows (rev R) x.val y.val from h))
    · exact Or.inl (backwards (show Follows (rev R) y.val x.val from k))

/- 第 V 章第3段，第 42–43 页。只采用原例的二组互斥和跨组条件。
   不把原书所据婚姻制度当成逻辑事实。 -/
def side (R : A → A → Prop) (L : A → Prop) (x y : A) := L x ∧ R x y

theorem partition (R : A → A → Prop) (L D : A → Prop)
    (sym : ∀ x y, R x y → R y x)
    (apart : ∀ x, L x → ¬ D x)
    (cross : ∀ x y, R x y → (L x ∧ D y) ∨ (D x ∧ L y)) :
    (∀ x y, R x y ↔ side R L x y ∨ side R D x y) ∧
    (∀ x y, side R L x y ↔ side R D y x) ∧
    (∀ x z, ¬ square (side R L) x z) ∧ (∀ x z, ¬ square (side R D) x z) := by
  have target : ∀ x y, side R L x y → D y :=
    fun x y h => ((cross x y h.2).resolve_right (fun t => apart x h.1 t.1)).2
  have other : ∀ x y, side R D x y → L y :=
    fun x y h => ((cross x y h.2).resolve_left (fun t => apart x t.1 h.1)).2
  refine ⟨fun x y => ⟨fun h => (cross x y h).imp (fun t => ⟨t.1,h⟩)
    (fun t => ⟨t.1,h⟩),fun h => h.elim And.right And.right⟩,?_,?_,?_⟩
  · exact fun x y => ⟨fun h => ⟨target _ _ h,sym _ _ h.2⟩,
      fun h => ⟨other _ _ h,sym _ _ h.2⟩⟩
  · exact fun _ _ ⟨y,h,k⟩ => apart y k.1 (target _ _ h)
  · exact fun _ _ ⟨y,h,k⟩ => apart y (other _ _ h) k.1

/- 任何三异项的序都有两步链，故上述任一侧都不能成为这种序。 -/
theorem threeTerms {R : A → A → Prop} (s : Serial R) (x y z : A)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : ∃ a b, square R a b := by
  have insert : ∀ a b c, R a b → a ≠ c → b ≠ c → ∃ u v, square R u v := by
    intro a b c ab ac bc
    rcases s.connected a c ac with h|h
    · rcases s.connected b c bc with k|k
      · exact ⟨a,c,b,ab,k⟩
      · exact ⟨a,b,c,h,k⟩
    · exact ⟨c,b,a,h,ab⟩
  exact (s.connected x y xy).elim
    (fun h => insert x y z h xz yz) (fun h => insert y x z h yz xz)

/- 第4段，第 43–44 页。任一对称而非自反的关系给定额外序就可定向，
   不要求原来具有自然大小次序。该结论不保证定向结果本身成序。 -/
def forget (R : A → A → Prop) (x y : A) := R x y ∨ R y x

theorem orient (S R : A → A → Prop) (sym : ∀ a b, S a b → S b a)
    (irr : ∀ a, ¬ S a a) (order : Serial R) :
    ∃ T, (∀ x y, T x y → ¬ T y x) ∧ (∀ x y, S x y ↔ forget T x y) := by
  refine ⟨fun x y => S x y ∧ R x y,fun _ _ h k => order.asymmetric _ _ h.2 k.2,?_⟩
  intro x y
  constructor
  · intro h
    exact (order.connected x y (fun e => irr y (e ▸ h))).imp
      (fun r => ⟨h,r⟩) (fun r => ⟨sym _ _ h,r⟩)
  · exact fun h => h.elim And.left (fun k => sym _ _ k.1)

/- 两种序不只是关系域相同，连去掉方向后的每一条边也相同。 -/
theorem lostDirection (H : Arithmetic A) :
    forget (magnitude H) = forget (oddsFirst H) ∧ magnitude H ≠ oddsFirst H := by
  have all {X : Type u} {R : X → X → Prop} (s : Serial R) (x y : X) :
      forget R x y ↔ x ≠ y := by
    refine ⟨?_,s.connected x y⟩
    intro h e
    subst y
    exact s.diverse x (h.elim id id)
  refine ⟨?_,(sameFieldReverse H).2.2⟩
  funext x y
  exact propext ((all (naturalSerial H) x y).trans (all (oddSerial H) x y).symm)

/- 第5段，第 44 页。“同一谓词”或“谓词有别”都对称；
   补设关系有实例，避免将空关系误排除。 -/
theorem labelLimit {R : A → A → Prop} (asym : ∀ a b, R a b → ¬ R b a)
    (actual : ∃ a b, R a b) (label : A → B) :
    ¬ (∀ a b, R a b ↔ label a = label b) ∧
    ¬ (∀ a b, R a b ↔ label a ≠ label b) := by
  obtain ⟨a,b,h⟩ := actual
  exact ⟨fun eq => asym a b h ((eq b a).mpr ((eq a b).mp h).symm),
    fun ne => asym a b h ((ne b a).mpr (Ne.symm ((ne a b).mp h)))⟩

/- 第6段，第 45 页。把每个 y 关联到恰好一个类。原关系可逐项
   恢复，但第二步使用成员关系，第一项的类型也已改变。 -/
def groupOf (R : A → B → Prop) (F : A → Prop) (y : B) :=
  ∀ x, F x ↔ R x y

theorem classReplacement (R : A → B → Prop) :
    OneMany (groupOf R) ∧ (∀ y, dom (rev (groupOf R)) y) ∧
    (∀ x y, R x y ↔ product (fun a (F : A → Prop) => F a) (groupOf R) x y) := by
  have whole : ∀ y, groupOf R (fun x => R x y) y := fun _ _ => Iff.rfl
  refine ⟨?_,fun y => ⟨_,whole y⟩,?_⟩
  · intro F G y f g
    exact funext fun x => propext ((f x).trans (g x).symm)
  · exact fun x y => ⟨fun h => ⟨_,h,whole y⟩,fun ⟨_,hx,f⟩ => (f x).mp hx⟩

/- 第6段。第四章的数序实例。下于同一项的两个数已经足以否定
   一对多，但由各项给出的前项类反能唯一标定该项。 -/
theorem lowerCuts (H : Arithmetic A) :
    ¬ OneMany (magnitude H) ∧ Pairing (groupOf (magnitude H)) := by
  have s := naturalSerial H
  have lt (x : Subtype H.numbers) : magnitude H x (H.advance x) := fun _ h _ => h
  have both : OneMany (rev (groupOf (magnitude H))) := by
    intro a b F ha hb
    change groupOf _ F a at ha
    change groupOf _ F b at hb
    by_cases e : a = b
    · exact e
    rcases s.connected a b e with h|h
    · exact False.elim (s.diverse a ((ha a).mp ((hb a).mpr h)))
    · exact False.elim (s.diverse b ((hb b).mp ((ha b).mpr h)))
  have h := lt H.origin
  have k := lt (H.advance H.origin)
  exact ⟨fun unique => s.diverse H.origin (by
    have e := unique (s.trans h k) k
    rw [← e] at h
    exact h),
    (classReplacement _).1,both⟩

/- 第7–9段，第 45–47 页。沿第一项是值、第二项是自变量的约定。
   直接在原域表达描述句，无对象时不指定默认值。 -/
theorem argumentsAndValues (R : A → B → Prop) (h : OneMany R) :
    (∀ y, descriptionHolds (fun a => R a y) (fun _ => True) ↔ dom (rev R) y) ∧
    (∀ x, dom R x ↔ ∃ y, descriptionHolds (fun a => R a y) (fun a => a = x)) := by
  constructor
  · intro y
    constructor
    · rintro ⟨a,unique,_⟩
      exact ⟨a,(unique a).mpr rfl⟩
    · rintro ⟨x,hx⟩
      exact (descriptiveFunction h hx _).mpr True.intro
  · intro x
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨y,(descriptiveFunction h hy (fun a => a = x)).mpr rfl⟩
    · rintro ⟨y,a,f,rfl⟩
      exact ⟨y,(f a).mpr rfl⟩

/- 第10段，第 47–48 页。不同出发者的后项类不交。去掉“不同”
   则任何非空关系都不合格。 -/
theorem disjointFibres (R : A → B → Prop) :
    OneMany R ↔ ∀ x z, x ≠ z → ¬ ∃ y, R x y ∧ R z y := by
  constructor
  · exact fun h _ _ ne ⟨_,l,r⟩ => ne (h l r)
  · intro h x z y l r
    by_cases e : x = z
    · exact e
    · exact False.elim (h x z e ⟨y,l,r⟩)

def restrictedId (F : A → Prop) (x z : A) := F x ∧ x = z

/- 先走 R 再反向走。书中蕴含同一，限定于实际正域便得等号。
   对逆关系再用一次，得双向唯一。 -/
theorem roundTrip (R : A → B → Prop) :
    OneMany R ↔ product R (rev R) = restrictedId (dom R) := by
  constructor
  · intro h
    funext x z
    apply propext
    constructor
    · rintro ⟨y,l,r⟩
      exact ⟨⟨y,l⟩,h l r⟩
    · rintro ⟨⟨y,l⟩,rfl⟩
      exact ⟨y,l,l⟩
  · intro eq x z y l r
    have h : product R (rev R) x z := ⟨y,l,r⟩
    rw [eq] at h
    exact h.2

theorem twoTrips (R : A → B → Prop) :
    Pairing R ↔ product R (rev R) = restrictedId (dom R) ∧
      product (rev R) R = restrictedId (dom (rev R)) :=
  and_congr (roundTrip R) (roundTrip (rev R))

/- 第10段末。家谱取 0、1 是兄弟，0 有两个互为兄弟的儿子 2、3。
   依本段前文明定的乘法方向，先父母后兄弟得 0 到 3；
   先兄弟后父母得 1 到 3。具体反驳末句的两项等同。 -/
theorem kinship :
    ∃ parent brother : Nat → Nat → Prop,
      product parent brother 0 3 ∧ ¬ product brother parent 0 3 ∧
      product brother parent 1 3 ∧ ¬ parent 1 3 ∧
      product parent brother ≠ product brother parent := by
  let p : Nat → Nat → Prop := fun x y => x = 0 ∧ (y = 2 ∨ y = 3)
  let b : Nat → Nat → Prop := fun x y =>
    x ≠ y ∧ ((x < 2 ∧ y < 2) ∨ (2 ≤ x ∧ x < 4 ∧ 2 ≤ y ∧ y < 4))
  have yes : product p b 0 3 := ⟨2,by decide,by decide⟩
  have no : ¬ product b p 0 3 := fun ⟨_,bro,par⟩ => bro.1 par.1.symm
  exact ⟨p,b,yes,no,⟨0,by decide,by decide⟩,by decide,fun eq => no (eq ▸ yes)⟩

/- 第11–14段，第 48–50 页。R 的方向在此由旧项指向它的新项。
   将双向唯一与正、逆域合用，回接第二章的类相似判据。 -/
def row (D : A → Prop) (f : A → A) (x y : A) := D x ∧ f x = y
def entries (D : A → Prop) (f : A → A) (y : A) := ∃ x, D x ∧ f x = y

theorem table (D : A → Prop) (f : A → A)
    (inj : ∀ x z, D x → D z → f x = f z → x = z) :
    Pairing (row D f) ∧ dom (row D f) = D ∧
    dom (rev (row D f)) = entries D f ∧ Equinumerous D (entries D f) := by
  have l : OneMany (row D f) :=
    fun x z _ a b => inj x z a.1 b.1 (a.2.trans b.2.symm)
  have r : OneMany (rev (row D f)) := fun _ _ _ a b => a.2.symm.trans b.2
  have field : ∀ x, D x ↔ dom (row D f) x :=
    fun _ => ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h⟩ => h.1⟩
  exact ⟨⟨l,r⟩,funext (fun x => propext (field x).symm),rfl,
    (similarByDomains _ _).mpr ⟨_,l,r,field,fun _ => Iff.rfl⟩⟩

/- 第12段。按 data-tex 逐项比较三个像列与原列，交集保留原顺序。 -/
def ten : List Nat := [1,2,3,4,5,6,7,8,9,10]
def overlap (f : Nat → Nat) := ten.filter (fun n => (ten.map f).contains n)

theorem tenOverlaps :
    ten.map Nat.succ = [2,3,4,5,6,7,8,9,10,11] ∧
    ten.map (fun n => 2*n) = [2,4,6,8,10,12,14,16,18,20] ∧
    ten.map (fun n => n*n) = [1,4,9,16,25,36,49,64,81,100] ∧
    overlap Nat.succ = [2,3,4,5,6,7,8,9,10] ∧
    overlap (fun n => 2*n) = [2,4,6,8,10] ∧
    overlap (fun n => n*n) = [1,4,9] := by decide

/- 正整数从 1 起，第三章归纳数从 0 起。让底域为 n ≥ k，
   k 取 0 或 1。平方的严格递增不依赖实数运算。 -/
theorem squareRises {m n : Nat} (lt : m < n) : m*m < n*n :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left m (Nat.le_of_lt lt))
    (Nat.mul_lt_mul_of_pos_right lt (Nat.lt_of_le_of_lt (Nat.zero_le _) lt))

def properRow (k : Nat) (f : Nat → Nat) :=
  let D := fun n => k ≤ n
  Pairing (row D f) ∧ Equinumerous D (entries D f) ∧
    Included (entries D f) D ∧ ∃ y, D y ∧ ¬ entries D f y

theorem skip (k : Nat) (f : Nat → Nat) (grows : ∀ x z, x < z → f x < f z)
    (closed : ∀ x, k ≤ x → k ≤ f x)
    (miss : ∃ y, k ≤ y ∧ ∀ x, k ≤ x → f x ≠ y) : properRow k f := by
  have unique : ∀ x z, f x = f z → x = z := by
    intro x z e
    rcases Nat.lt_trichotomy x z with l|q|r
    · exact False.elim ((Nat.ne_of_lt (grows _ _ l)) e)
    · exact q
    · exact False.elim ((Nat.ne_of_lt (grows _ _ r)) e.symm)
  obtain ⟨pair,_,_,same⟩ := table (fun n => k ≤ n) f (fun x z _ _ => unique x z)
  obtain ⟨y,hy,no⟩ := miss
  refine ⟨pair,same,?_,y,hy,fun ⟨x,hx,e⟩ => no x hx e⟩
  rintro _ ⟨x,hx,rfl⟩
  exact closed x hx

theorem threeRows (k : Nat) (start : k ≤ 1) :
    properRow k Nat.succ ∧ properRow k (fun n => 2*n) ∧
    properRow k (fun n => n*n) := by
  refine ⟨skip k _ (fun x z h => Nat.succ_lt_succ h) (fun _ _ => by omega)
    ⟨k,Nat.le_refl _,fun _ _ => by omega⟩,
    skip k _ (fun x z h => by omega) (fun x h => by omega)
      ⟨1,start,fun x _ => by omega⟩,skip k _ (fun _ _ h => squareRises h) ?_ ?_⟩
  · intro x hx
    by_cases zero : x = 0
    · subst x
      exact hx
    · have h := squareRises (show 0 < x by omega)
      change 0 < x*x at h
      omega
  · refine ⟨2,by omega,?_⟩
    intro x _
    by_cases h : 1 < x
    · have le := Nat.mul_le_mul (show 2 ≤ x from h) (show 2 ≤ x from h)
      change 4 ≤ x*x at le
      omega
    · have le := Nat.mul_le_mul (show x ≤ 1 by omega) (show x ≤ 1 by omega)
      change x*x ≤ 1 at le
      omega

/- 正整数表中的缺项与含零的整列具体区分开。 -/
theorem firstEntry :
    ¬ dom (row (fun n => 1 ≤ n) Nat.succ) 0 ∧
    dom (row (fun _ : Nat => True) Nat.succ) 0 ∧
    ¬ entries (fun _ => True) Nat.succ 0 ∧
    entries (fun _ => True) (fun n => 2*n) 0 ∧
    entries (fun _ => True) (fun n => n*n) 0 :=
  ⟨fun ⟨_,h⟩ => Nat.not_succ_le_zero _ h.1,⟨1,True.intro,rfl⟩,
   fun ⟨n,_,e⟩ => Nat.succ_ne_zero n e,⟨0,True.intro,rfl⟩,⟨0,True.intro,rfl⟩⟩

/- 第15段，第 50–51 页。置换是正、逆域恰为 D 的一一关系。
   将“组成群”补至结合、单位与逆。限定的恒等关系有意保留
   是 D 的成员这一条件，以容许 D 只是全域的一个真部分。 -/
def PermOn (D : A → Prop) (R : A → A → Prop) :=
  Pairing R ∧ dom R = D ∧ dom (rev R) = D

theorem revPerm {D : A → Prop} {R : A → A → Prop} (h : PermOn D R) :
    PermOn D (rev R) :=
  ⟨⟨h.1.2,h.1.1⟩,h.2.2,h.2.1⟩

theorem composeOne {R : A → B → Prop} {S : B → C → Prop}
    (l : OneMany R) (r : OneMany S) : OneMany (product R S) := by
  rintro x z y ⟨i,xi,iy⟩ ⟨j,zj,jy⟩
  cases r iy jy
  exact l xi zj

theorem compositeDomain {D : A → Prop} {R S : A → A → Prop}
    (r : PermOn D R) (s : PermOn D S) : dom (product R S) = D := by
  funext x
  apply propext
  constructor
  · rintro ⟨_,y,xy,_⟩
    exact (Iff.of_eq (congrFun r.2.1 x)).mp ⟨y,xy⟩
  · intro hx
    obtain ⟨y,xy⟩ := (Iff.of_eq (congrFun r.2.1 x)).mpr hx
    have hy := (Iff.of_eq (congrFun r.2.2 y)).mp ⟨x,xy⟩
    obtain ⟨z,yz⟩ := (Iff.of_eq (congrFun s.2.1 y)).mpr hy
    exact ⟨z,y,xy,yz⟩

theorem revProduct (R : A → B → Prop) (S : B → C → Prop) :
    rev (product R S) = product (rev S) (rev R) := by
  funext x z
  exact propext ⟨fun ⟨y,l,r⟩ => ⟨y,r,l⟩,fun ⟨y,r,l⟩ => ⟨y,l,r⟩⟩

theorem composePerm {D : A → Prop} {R S : A → A → Prop}
    (r : PermOn D R) (s : PermOn D S) : PermOn D (product R S) := by
  refine ⟨⟨composeOne r.1.1 s.1.1,?_⟩,compositeDomain r s,?_⟩
  · rw [revProduct]
    exact composeOne s.1.2 r.1.2
  · rw [revProduct]
    exact compositeDomain (revPerm s) (revPerm r)

theorem associate {E : Type u} (R : A → B → Prop) (S : B → C → Prop)
    (T : C → E → Prop) : product (product R S) T = product R (product S T) := by
  funext x z
  exact propext ⟨fun ⟨k,⟨i,l,m⟩,r⟩ => ⟨i,l,k,m,r⟩,
    fun ⟨i,l,k,m,r⟩ => ⟨k,⟨i,l,m⟩,r⟩⟩

theorem unitInverse {D : A → Prop} {R : A → A → Prop} (r : PermOn D R) :
    PermOn D (restrictedId D) ∧
    product (restrictedId D) R = R ∧ product R (restrictedId D) = R ∧
    PermOn D (rev R) ∧ product R (rev R) = restrictedId D ∧
    product (rev R) R = restrictedId D := by
  obtain ⟨left,right⟩ := (twoTrips R).mp r.1
  rw [r.2.1] at left
  rw [r.2.2] at right
  have inv := revPerm r
  have unit := composePerm r inv
  rw [left] at unit
  refine ⟨unit,?_,?_,inv,left,right⟩
  · funext x z
    apply propext
    constructor
    · rintro ⟨y,⟨_,rfl⟩,h⟩
      exact h
    · exact fun h => ⟨x,⟨(Iff.of_eq (congrFun r.2.1 x)).mp ⟨z,h⟩,rfl⟩,h⟩
  · funext x z
    apply propext
    constructor
    · rintro ⟨y,h,_,rfl⟩
      exact h
    · exact fun h => ⟨z,h,(Iff.of_eq (congrFun r.2.2 z)).mp ⟨x,h⟩,rfl⟩

/- 第15段的六行依 EPUB 排列，第三行先于第四行。 -/
inductive Letter where
  | a | b | c
  deriving DecidableEq

open Letter

def six : List (Letter × Letter × Letter) :=
  [(a,b,c),(a,c,b),(b,c,a),(b,a,c),(c,a,b),(c,b,a)]

def atPosition (p : Letter × Letter × Letter) : Letter → Letter
  | a => p.1
  | b => p.2.1
  | c => p.2.2

theorem sixExactly (x y z : Letter) :
    (x,y,z) ∈ six ↔ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  cases x <;> cases y <;> cases z <;> decide

theorem sixPerm {p : Letter × Letter × Letter} (h : p ∈ six) :
    PermOn (fun _ => True) (fun i x => atPosition p i = x) := by
  obtain ⟨x,y,z⟩ := p
  obtain ⟨xy,xz,yz⟩ := (sixExactly x y z).mp h
  have inj : ∀ i j, atPosition (x,y,z) i = atPosition (x,y,z) j → i = j := by
    intro i j
    cases i <;> cases j <;> simp [atPosition,xy,xz,yz,Ne.symm xy,Ne.symm xz,Ne.symm yz]
  have all : ∀ t : Letter, t = x ∨ t = y ∨ t = z := by
    intro t
    cases x <;> cases y <;> cases z <;> cases t <;> simp_all
  refine ⟨⟨fun _ _ _ h k => inj _ _ (h.trans k.symm),fun _ _ _ h k => h.symm.trans k⟩,?_,?_⟩
  · funext i
    exact propext ⟨fun _ => True.intro,fun _ => ⟨_,rfl⟩⟩
  · funext t
    apply propext
    refine ⟨fun _ => True.intro,fun _ => ?_⟩
    rcases all t with rfl|rfl|rfl
    · exact ⟨a,rfl⟩
    · exact ⟨b,rfl⟩
    · exact ⟨c,rfl⟩

/- 任意取两行。先从第一行的字母反查位置，再取第二行同位置的
   字母。此置换由三处配对唯一确定。 -/
theorem rearrange {p q : Letter × Letter × Letter} (hp : p ∈ six) (hq : q ∈ six) :
    ∃ R : Letter → Letter → Prop, PermOn (fun _ => True) R ∧
      (∀ i, R (atPosition p i) (atPosition q i)) ∧
      ∀ S, PermOn (fun _ => True) S →
        (∀ i, S (atPosition p i) (atPosition q i)) → S = R := by
  let P := fun i x => atPosition p i = x
  let Q := fun i x => atPosition q i = x
  have r : PermOn (fun _ => True) (product (rev P) Q) :=
    composePerm (revPerm (sixPerm hp)) (sixPerm hq)
  have atI : ∀ i, product (rev P) Q (atPosition p i) (atPosition q i) :=
    fun i => ⟨i,rfl,rfl⟩
  refine ⟨_,r,atI,?_⟩
  intro S s pairs
  funext x y
  have d : dom (rev P) x := (Iff.of_eq (congrFun (sixPerm hp).2.2 x)).mpr True.intro
  obtain ⟨i,h⟩ := d
  change atPosition p i = x at h
  subst x
  apply propext
  constructor
  · intro xy
    have e : atPosition q i = y := s.1.2 (pairs i) xy
    exact e ▸ atI i
  · intro xy
    have e : atPosition q i = y := r.1.2 (atI i) xy
    exact e ▸ pairs i

/- 第4段，第 43–44 页。检验仅凭不等关系给出定向，要求结果在保持
   不等的重新命名下不变。两元素交换已能否定这种定向的存在。 -/
theorem noPreferredSense :
    ¬ ∃ T : Bool → Bool → Prop,
      (∀ x y, T x y → ¬ T y x) ∧ (∀ x y, x ≠ y ↔ forget T x y) ∧
      (∀ f : Bool → Bool, (∀ x y, x ≠ y ↔ f x ≠ f y) →
        ∀ x y, T x y → T (f x) (f y)) := by
  intro ⟨T,asym,all,rename⟩
  have swap := rename Bool.not (by intro x y; cases x <;> cases y <;> decide)
  rcases (all false true).mp Bool.false_ne_true with h|h
  · exact asym false true h (swap _ _ h)
  · exact asym true false h (swap _ _ h)

/- 第5段，第 44 页。更强的单标签读法并非只要求对称。
   在实际域上，对称传递关系可用后项类作同一标签。 -/
theorem commonPredicate (R : A → A → Prop) (sym : ∀ x y, R x y → R y x)
    (tr : ∀ x y z, R x y → R y z → R x z)
    {x : A} (active : inField R x) (y : A) : R x y ↔ R x = R y := by
  constructor
  · intro e
    exact funext fun z => propext
      ⟨tr _ _ _ (sym _ _ e),tr _ _ _ e⟩
  · intro same
    have self : R x x := by
      rcases active with ⟨z,h⟩|⟨z,h⟩
      · exact tr _ _ _ h (sym _ _ h)
      · exact tr _ _ _ (sym _ _ h) h
    exact sym _ _ ((Iff.of_eq (congrFun same x)).mp self)

/- 第5段。三点中只令 0 和 1 不相容，按对象分别赋单标签，
   第三点与两端都相容将迫使两端同标签。这里只检验把不相容
   收窄为标签不同的方案。 -/
theorem singleDifference :
    ∃ R : Nat → Nat → Prop, (∀ x y, R x y → R y x) ∧ (∀ x, ¬ R x x) ∧
      (∀ label : Nat → B, ¬ ∀ x y, R x y ↔ label x ≠ label y) := by
  let R : Nat → Nat → Prop := fun x y => x + y = 1
  refine ⟨R,fun x y h => by change x + y = 1 at h; change y + x = 1; omega,fun x => by change ¬ x + x = 1; omega,?_⟩
  intro f test
  have e (x : Nat) : f x = f 2 := by
    by_cases h : f x = f 2
    · exact h
    have bad := (test x 2).mpr h
    change x + 2 = 1 at bad
    omega
  exact (test 0 1).mp rfl ((e 0).trans (e 1).symm)

end PhilosophyLean.Russell.Book.Kinds

namespace PhilosophyLean.Frege.Book.Context
open PhilosophyLean.Frege PhilosophyLean.Frege.Book
universe u v w
variable {A : Type u} {B : Type v} {N : Type w}

/-- §§55–56，原页67–68。只按删项逐个解释含具体数词的整句。
n 是元语言里的步数。这里没有把数引入被计数的对象域。 -/
def says : Nat → (A → Prop) → Prop
  | 0, F => ∀ x, ¬ F x
  | n+1, F => ∃ a, F a ∧ says n (without F a)

theorem saysOne (F : A → Prop) :
    says 1 F ↔ (¬ ∀ x, ¬ F x) ∧ ∀ x y, F x → F y → x = y := by
  constructor
  · rintro ⟨a,ha,rest⟩
    have all (x) (hx : F x) : x = a :=
      Classical.byContradiction fun d => rest x ⟨hx,d⟩
    exact ⟨fun h => h a ha,fun x y hx hy => (all x hx).trans (all y hy).symm⟩
  · rintro ⟨has,unique⟩
    apply Classical.byContradiction
    intro no
    exact has (fun x hx => no ⟨x,hx,fun y hy => hy.2 (unique y x hy.1 hx)⟩)

/-- §§55–56, pp. 67–68. Frege expressly grants this successive explanation in §56. The
quantifier ranges over steps in forming the expressions. No exhaustion of the object domain by
those expressions is assumed. -/
theorem clausesForSuccessiveNumerals :
    ∀ (A : Type u) (N : Type v) (has : (A → Prop) → N → Prop) (term : Nat → N), (∀ (F : A → Prop),
      (has F ((term 0))) ↔ (∀ (x : A), ¬F x)) → (∀ (F : A → Prop) (n : Nat), (has F ((term (n +
      1)))) ↔ (∃ (x : A), (F x) ∧ (has ((without F x)) ((term n))))) → (∀ (n : Nat) (F : A →
      Prop), (has F ((term n))) ↔ (says n F)) := by
  intro A N has term base step n
  induction n with
  | zero => exact base
  | succ n ih =>
    intro F
    rw [step]
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨x,hx,(ih _).mp h⟩
    · rintro ⟨x,hx,h⟩
      exact ⟨x,hx,(ih _).mpr h⟩

/-- §§55–57 回读 §§76–83。这里借用后文的后继定理和同域计数，
把逐句递推换成对象等式。这些输入超出 §55 的尝试。 -/
theorem saysIffCount (C : Counting A A) (n : Nat) (F : A → Prop) :
    says n F ↔ C.count F = (ObjectModel.fromFrege C).term n := by
  induction n generalizing F with
  | zero => exact (C.zeroIff F).symm
  | succ n ih =>
    have step : C.Next ((ObjectModel.fromFrege C).term n)
        ((ObjectModel.fromFrege C).term (n+1)) :=
      noLast C ((ObjectModel.fromFrege C).termNumber n)
    constructor
    · rintro ⟨x,hx,h⟩
      exact C.nextUnique ⟨F,x,hx,(ih _).mp h,rfl⟩ step
    · intro e
      rw [← e] at step
      have nz : C.count F ≠ C.zero := by
        intro z
        rw [z] at step
        exact C.noBeforeZero step
      obtain ⟨x,hx⟩ := (C.existsIff F).mpr nz
      exact ⟨x,hx,(ih _).mpr (C.previousUnique ⟨F,x,hx,rfl,rfl⟩ step)⟩

open PhilosophyLean.Frege.Book.Concepts

/-- §58, pp. 69–70, using §55, p. 67. The proof lists G, o, l and d, and removes them one
after another. No letter recurs in this word, so the predicate of occurring letters suffices
for this example. -/
theorem fourLettersInGold :
    (List.length ((String.toList ("Gold")))) = 4 ∧ (once ((String.toList ("Gold")))) ∧ (says 4
      ((entries ((String.toList ("Gold")))))) := by
  change ['G','o','l','d'].length = 4 ∧ Concepts.once ['G','o','l','d'] ∧
    says 4 (Concepts.entries ['G','o','l','d'])
  refine ⟨rfl,by simp [Concepts.once,Concepts.entries],'G',by simp [Concepts.entries],
    'o',by simp [without,Concepts.entries],'l',by simp [without,Concepts.entries],
    'd',by simp [without,Concepts.entries],?_⟩
  rintro x ⟨⟨⟨⟨h,a⟩,b⟩,c⟩,d⟩
  rcases h with h|h|h|h|h
  · exact a h
  · exact b h
  · exact c h
  · exact d h
  · exact h

/- §§60、62–67。一个有限句法片段。左支是“a 的方向”或“F 的数”，
   右支是一般专名。两支的所指同属 B，故可以提出混合等式。
   这里对整句给真值条件，不把真值等价等同于历史文本所谓 Sinn 相同。 -/
inductive Sentence (A : Type u) (N : Type w) where
  | eq (l r : Sum A N)
  | absurd
  | imp (p q : Sentence A N)

def value (d : A → B) (name : N → B) : Sum A N → B
  | .inl x => d x
  | .inr n => name n

def truth (d : A → B) (name : N → B) : Sentence A N → Prop
  | .eq l r => value d name l = value d name r
  | .absurd => False
  | .imp p q => truth d name p → truth d name q

/-- 暂只比较同类的项。名字与名字的等式可以和方向等式共同进入假言句。 -/
def internal : Sentence A N → Prop
  | .eq (.inl _) (.inl _) => True
  | .eq (.inr _) (.inr _) => True
  | .eq _ _ => False
  | .absurd => True
  | .imp p q => internal p ∧ internal q

def presents (R : A → A → Prop) (d : A → B) := ∀ x y, R x y ↔ d x = d y

/-- §§62–65，原页73–77，注86。无论等式出现于条件还是后件，
两个实现都同意片段内的每个非混合句。 -/
theorem internalAgreement {R : A → A → Prop} {d e : A → B}
    (l : presents R d) (r : presents R e) (name : N → B)
    (p : Sentence A N) (ok : internal p) : truth d name p ↔ truth e name p := by
  induction p with
  | eq x y =>
    cases x <;> cases y
    · exact (l _ _).symm.trans (r _ _)
    · exact False.elim ok
    · exact False.elim ok
    · exact Iff.rfl
  | absurd => exact Iff.rfl
  | imp p q hp hq =>
    have a := hp ok.1
    have b := hq ok.2
    exact ⟨fun f x => b.mp (f (a.mpr x)),fun f x => b.mpr (f (a.mp x))⟩

/-- §64，原页74–75。两线皆平行于第三线便相互平行，是把平行
重写成方向相等所必需的条件。加上自身平行，又足以给出§68的外延实现。 -/
def conditions (R : A → A → Prop) :=
  (∀ x, R x x) ∧ ∀ x y z, R x z → R y z → R x y

def extent (R : A → A → Prop) (x : A) := fun t => R t x

theorem necessary {R : A → A → Prop} {d : A → B} (h : presents R d) : conditions R :=
  ⟨fun x => (h x x).mpr rfl,fun x y z a b =>
    (h x y).mpr (((h x z).mp a).trans ((h y z).mp b).symm)⟩

theorem directionTest (R : A → A → Prop) :
    presents R (extent R) ↔ conditions R := by
  refine ⟨necessary,?_⟩
  rintro ⟨self,common⟩ x y
  constructor
  · intro xy
    have yx := common y x y (self y) xy
    exact funext fun z => propext ⟨fun zx => common z y x zx yx,
      fun zy => common z x y zy xy⟩
  · exact fun e => (Iff.of_eq (congrFun e x)).mp (self x)

/-- §64, p. 75. Frege explicitly states this conditional on p. 75. The argument uses
transitivity and symmetry of equality to explain the dependence of the proposed analysis on
the geometric law. -/
theorem parallelToAThirdLine :
    ∀ (Line : Type u) (Direction : Type v) (parallel : Line → Line → Prop) (a b c : Line),
      (parallel a c) → (parallel b c) → ¬parallel a b → ¬(∃ (d : Line → Direction), (presents
      parallel d)) := by
  intro Line Direction parallel a b c ac bc notAB
  rintro ⟨d,criterion⟩
  exact notAB ((necessary criterion).2 a b c ac bc)

/-- §65。拟以 P 给方向增加述谓。P 真能写成方向本身的一个性质，
当且仅当更换平行的代表线不影响 P。只保证值域内有确定用法。 -/
theorem admissiblePredicate {R : A → A → Prop} {d : A → B}
    (h : presents R d) (P : A → Prop) :
    (∃ Q : B → Prop, ∀ x, P x ↔ Q (d x)) ↔
      ∀ x y, R x y → (P x ↔ P y) := by
  constructor
  · rintro ⟨Q,k⟩ x y xy
    rw [k x,k y,(h x y).mp xy]
  · intro inv
    refine ⟨fun b => ∃ x, d x = b ∧ P x,fun x => ⟨fun p => ⟨x,rfl,p⟩,?_⟩⟩
    rintro ⟨y,e,p⟩
    exact (inv y x ((h y x).mpr e)).mp p

/-- §65，注86。用指定特称项占一个可重复出现的空位。其余方向项和
专名统一由 name 赋值。允许混合等式，固定解释后仍能作保真替换。 -/
theorem replaceEverywhere {R : A → A → Prop} {d : A → B} (h : presents R d)
    (name : N → B) (x y : A) :
    R x y ↔ ∀ p : Sentence (Option A) N,
      truth (fun a => d (a.getD x)) name p ↔ truth (fun a => d (a.getD y)) name p := by
  constructor
  · intro xy p
    have same : (fun a : Option A => d (a.getD x)) = (fun a => d (a.getD y)) := by
      funext a
      cases a
      · exact (h x y).mp xy
      · rfl
    exact Iff.of_eq (congrArg (fun f => truth f name p) same)
  · intro all
    exact (h x y).mpr ((all (.eq (.inl (some x)) (.inl none))).mp rfl)

/-- §66, pp. 77–78. This displays the equality involving q that has to be used again on the
right. Frege’s objection concerns attempting to introduce this very sort of judgment by the
proposed test. -/
theorem recognitionOfADirection :
    ∀ (Line : Type u) (A : Type v) (parallel : Line → Line → Prop) (direction : Line → A),
      (presents parallel direction) → (∀ (axis : Line) (q : A), (direction axis) = q ↔ (∃ (b :
      Line), (direction b) = q ∧ (parallel axis b))) := by
  intro Line A parallel direction criterion axis q
  constructor
  · exact fun e => ⟨axis,e,(criterion axis axis).mpr rfl⟩
  · rintro ⟨b,h,r⟩
    exact ((criterion axis b).mp r).trans h

/-- §56 问恺撒是否为数。以下借 §§62、66 的重认问题，把 §56 的尝试加强为同域计数。
保留普通专名的解释、数与数的等式及其条件句，只改变混合等式的真值。 -/
theorem caesarSentences (C : Counting A A) (name : N → A) (c : N) (F : A → Prop) :
    ∃ D E : Counting A A,
      (∀ p, internal p → (truth D.count name p ↔ truth E.count name p)) ∧
      truth D.count name (.eq (.inl F) (.inr c)) ∧
      ∀ G, ¬ truth E.count name (.eq (.inl G) (.inr c)) := by
  obtain ⟨D,E,hit,miss⟩ := Units.caesarRange C F (name c)
  exact ⟨D,E,internalAgreement (R:=Equinumerous)
    (fun x y => (D.criterion x y).symm) (fun x y => (E.criterion x y).symm) name,hit,miss⟩

/-- §67。检查一个出现的项由哪种形式引进，恰在两支所指互不相交时
才给出所指的性质。把这条件预先加上，已经排除待解释的混合等式。 -/
theorem nameForm (d : A → B) (name : N → B) :
    (∃ Q : B → Prop, (∀ x, Q (d x)) ∧ ∀ n, ¬ Q (name n)) ↔
      ∀ x n, d x ≠ name n := by
  constructor
  · rintro ⟨Q,yes,no⟩ x n e
    exact no n (e ▸ yes x)
  · intro disjoint
    exact ⟨fun b => ∃ x, d x = b,fun x => ⟨x,rfl⟩,fun n ⟨x,e⟩ => disjoint x n e⟩

end PhilosophyLean.Frege.Book.Context

namespace PhilosophyLean.Frege.Book.Correspondence
open PhilosophyLean.Frege PhilosophyLean.Frege.Book
open PhilosophyLean.Russell.Book
universe u v
variable {A : Type u} {B : Type v}

/-- §68, p. 80 n., §73, p. 86. Concepts are supplied separately from their extensions. The
proof identifies their extensions, without an inference to identity of concepts. -/
theorem countingCoextensiveConcepts :
    ∀ (A : Type u) (Concept : Type v) (falls : Concept → A → Prop) (F G : Concept), (∀ (x : A),
      (falls F x) ↔ (falls G x)) → (numberExtension ((falls F))) = (numberExtension ((falls G))) ∧
      (∀ (H : Concept), (Equinumerous ((falls H)) ((falls F))) ↔ (Equinumerous ((falls H)) ((falls
      G)))) := by
  intro A Concept falls F G same
  have e : falls F = falls G := funext fun x => propext (same x)
  rw [e]
  exact ⟨rfl,fun _ => Iff.rfl⟩

/-- §68, pp. 79–80 and n., §73, p. 86. The argument uses identity matching on F. It does not
need a one-to-one correspondence between concepts and their extensions. -/
theorem comparisonWithEveryConcept :
    ∀ (A : Type u) (Concept : Type v) (falls : Concept → A → Prop) (F G : Concept), (∀ (H :
      Concept), (Equinumerous ((falls H)) ((falls F))) ↔ (Equinumerous ((falls H)) ((falls G)))) ↔
      (numberExtension ((falls F))) = (numberExtension ((falls G))) := by
  intro A Concept falls F G
  constructor
  · intro h
    apply equalNumberExtensions
    exact (h F).mp (((extensionCounting A).criterion _ _).mp rfl)
  · intro eq H
    exact Iff.of_eq (congrFun eq (falls H))

/-- §69，原页80–81。任一数外延都真包含空外延。原域非空时，
它又真包含于全外延，且全外延也不是数。 -/
theorem outsideExtents (a : A) (F : A → Prop) :
    (∃ H, numberExtension F H) ∧ (∃ H, ¬ numberExtension F H) ∧
    ¬ IsNumber (fun _ : A → Prop => False) ∧ ¬ IsNumber (fun _ : A → Prop => True) := by
  have miss (G : A → Prop) : ∃ H, ¬ numberExtension G H := by
    let C := extensionCounting A
    by_cases h : C.count G = C.zero
    · refine ⟨fun x => x = a,fun same => ?_⟩
      have e : C.count (fun x => x = a) = C.zero := ((classTest _ _).mp same).trans h
      exact (C.zeroIff _).mp e a rfl
    · exact ⟨fun x => x ≠ x,fun same => h ((classTest _ _).mp same).symm⟩
  refine ⟨⟨F,(classTest F F).mpr rfl⟩,miss F,emptyBundleFails A,?_⟩
  rintro ⟨G,h⟩
  obtain ⟨H,no⟩ := miss G
  exact no ((Iff.of_eq (congrFun h H)).mpr True.intro)

/-- §§70–71。量化原域而保留 F、G 的限制。先列双向覆盖，
再另列 §72 关于任意 d、a、e、b 的两条唯一性。 -/
def covers (F G : A → Prop) (R : A → A → Prop) :=
  (∀ x, F x → ∃ y, G y ∧ R x y) ∧ (∀ y, G y → ∃ x, F x ∧ R x y)

def uniqueBoth (R : A → A → Prop) :=
  (∀ d a e, R d a → R d e → a = e) ∧ (∀ d b a, R d a → R b a → d = b)

theorem noCounterinstance (F G : A → Prop) (R : A → A → Prop) :
    covers F G R ↔
      (∀ x, ¬ (F x ∧ ∀ y, G y → ¬ R x y)) ∧
      (∀ y, ¬ (G y ∧ ∀ x, F x → ¬ R x y)) := by
  constructor
  · rintro ⟨l,r⟩
    constructor
    · rintro x ⟨f,none⟩
      obtain ⟨y,g,xy⟩ := l x f
      exact none y g xy
    · rintro y ⟨g,none⟩
      obtain ⟨x,f,xy⟩ := r y g
      exact none x f xy
  · rintro ⟨l,r⟩
    exact ⟨fun x f => Classical.byContradiction fun no =>
      l x ⟨f,fun y g xy => no ⟨y,g,xy⟩⟩,fun y g => Classical.byContradiction fun no =>
      r y ⟨g,fun x f xy => no ⟨x,f,xy⟩⟩⟩

/-- §72。全域关系可以限制到两个子类型。反向把子类型之外的配对全部删空。
因此两种存在断言等价。若坚持使用原来给定的同一个关系，
限制后的唯一性仍容许域外分叉，见 RevisitLanguage.restrictOneRelation。 -/
theorem unrestricted (F G : A → Prop) :
    Equinumerous F G ↔ ∃ R, covers F G R ∧ uniqueBoth R := by
  constructor
  · rintro ⟨m⟩
    let R := fun x y => ∃ (f : F x) (g : G y), m.relates ⟨x,f⟩ ⟨y,g⟩
    refine ⟨R,⟨?_,?_⟩,?_,?_⟩
    · intro x f
      obtain ⟨y,r⟩ := m.hasRight ⟨x,f⟩
      exact ⟨y.val,y.property,f,y.property,r⟩
    · intro y g
      obtain ⟨x,r⟩ := m.hasLeft ⟨y,g⟩
      exact ⟨x.val,x.property,x.property,g,r⟩
    · rintro _ _ _ ⟨_,_,r⟩ ⟨_,_,s⟩
      exact congrArg Subtype.val (m.uniqueRight r s)
    · rintro _ _ _ ⟨_,_,r⟩ ⟨_,_,s⟩
      exact congrArg Subtype.val (m.uniqueLeft r s)
  · rintro ⟨R,⟨l,r⟩,u,v⟩
    refine ⟨{ relates := fun x y => R x.val y.val
              hasRight := ?_
              hasLeft := ?_
              uniqueRight := fun h k => subEquality (u _ _ _ h k)
              uniqueLeft := fun h k => subEquality (v _ _ _ h k) }⟩
    · intro x
      obtain ⟨y,g,xy⟩ := l x.val x.property
      exact ⟨⟨y,g⟩,xy⟩
    · intro y
      obtain ⟨x,f,xy⟩ := r y.val y.property
      exact ⟨⟨x,f⟩,xy⟩

/-- §§70–72, pp. 81–85. The knife fills the first place in the relation of being to the right
of. Frege treats the arrangement as one-to-one. The proof states the uniqueness requirements
separately, as in §72. -/
theorem knivesBesidePlates :
    ∀ (A : Type u) (knife plate : A → Prop) (rightOf : A → A → Prop), (∀ (p : A), (plate p) → (∃
      (k : A), (knife k) ∧ (rightOf k p))) → (∀ (k : A), (knife k) → (∃ (p : A), (plate p) ∧
      (rightOf k p))) → (uniqueBoth rightOf) → (Equinumerous knife plate) ∧ (numberExtension
      knife) = (numberExtension plate) := by
  intro A knife plate rightOf eachPlate eachKnife unique
  have matching := (unrestricted knife plate).mpr ⟨rightOf,⟨eachKnife,eachPlate⟩,unique⟩
  exact ⟨matching,equalNumberExtensions matching⟩

/-- §73，原页86图式 H ψ F φ G。两条全域关系的合成仍然双向唯一。
合成定义本身不必把中项限制在 F，两个覆盖前提已能给出符合 F 的见证。 -/
theorem middle {H F G : A → Prop} {ψ φ : A → A → Prop}
    (l : covers H F ψ) (r : covers F G φ) (u : uniqueBoth ψ) (v : uniqueBoth φ) :
    let T := fun c b => ∃ a, ψ c a ∧ φ a b
    covers H G T ∧ uniqueBoth T := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro c hc
    obtain ⟨a,fa,ca⟩ := l.1 c hc
    obtain ⟨b,gb,ab⟩ := r.1 a fa
    exact ⟨b,gb,a,ca,ab⟩
  · intro b gb
    obtain ⟨a,fa,ab⟩ := r.2 b gb
    obtain ⟨c,hc,ca⟩ := l.2 a fa
    exact ⟨c,hc,a,ca,ab⟩
  · rintro c b d ⟨x,cx,xb⟩ ⟨y,cy,yd⟩
    cases u.1 _ _ _ cx cy
    exact v.1 _ _ _ xb yd
  · rintro c d b ⟨x,cx,xb⟩ ⟨y,dy,yb⟩
    cases v.2 _ _ _ xb yb
    exact u.2 _ _ _ cx dy

/-- §§68、72–73，含注90。将按原文写的四个条件接到旧有数外延的正逆证明。 -/
theorem fregeCriterion (F G : A → Prop) :
    numberExtension F = numberExtension G ↔ ∃ R, covers F G R ∧ uniqueBoth R :=
  ((extensionCounting A).criterion F G).trans (unrestricted F G)

/-- §74，注91，原页87–88。用分子、分母为自然数的正真分数作检验，
不要求既约。构造更大的真分数 (a+1)/(b+1)。 -/
def greatestProper (p : Nat × Nat) :=
  0 < p.1 ∧ p.1 < p.2 ∧
    ∀ a b : Nat, 0 < a → a < b → a * p.2 ≤ p.1 * b

theorem noGreatestProper (C : Counting (Nat × Nat) B) :
    (¬ ∃ p, greatestProper p) ∧ C.count greatestProper = C.zero := by
  have none : ∀ p, ¬ greatestProper p := by
    rintro ⟨a,b⟩ ⟨_,lt,top⟩
    change a < b at lt
    have bad : (a+1)*b ≤ a*(b+1) := top (a+1) (b+1) (Nat.succ_pos _) (Nat.succ_lt_succ lt)
    rw [Nat.succ_mul,Nat.mul_succ] at bad
    omega
  exact ⟨fun ⟨p,h⟩ => none p h,(C.zeroIff _).mpr none⟩

/-- §75。F 为空时，两边覆盖对给定的任一 R 都恰好要求 G 也为空。
恒等关系独立地满足双向唯一。 -/
theorem emptyWitness {F : A → Prop} (h : ∀ x, ¬ F x) (G : A → Prop) :
    (∀ R, covers F G R ↔ ∀ y, ¬ G y) ∧ uniqueBoth (@Eq A) ∧
    (Equinumerous F G ↔ ∀ y, ¬ G y) := by
  have cov (R) : covers F G R ↔ ∀ y, ¬ G y := by
    constructor
    · intro c y g
      obtain ⟨x,f,_⟩ := c.2 y g
      exact h x f
    · exact fun k => ⟨fun x f => False.elim (h x f),fun y g => False.elim (k y g)⟩
  have u : uniqueBoth (@Eq A) :=
    ⟨fun _ _ _ l r => l.symm.trans r,fun _ _ _ l r => l.trans r.symm⟩
  rw [unrestricted]
  exact ⟨cov,u,fun ⟨_,p,_⟩ => (cov _).mp p,fun e => ⟨Eq,(cov _).mpr e,u⟩⟩

/-- §78(5–6), pp. 91–92, using §§75–76, pp. 88–90. This combines items 5 and 6 of §78 with the
absence of a predecessor of zero. It applies to any number of a concept. -/
theorem immediatePredecessorExactlyOffZero :
    ∀ (A : Type u) (B : Type v) (C : (Counting A B)), (uniqueBoth ((Counting.Next C))) ∧ (∀ (F : A
      → Prop), (Counting.count C F) ≠ (Counting.zero C) ↔ (∃ (m : B), (Counting.Next C m
      ((Counting.count C F))) ∧ (∀ (k : B), (Counting.Next C k ((Counting.count C F))) → k = m))) := by
  intro A B C
  refine ⟨⟨fun _ _ _ => C.nextUnique,fun _ _ _ => C.previousUnique⟩,fun F => ?_⟩
  constructor
  · intro h
    obtain ⟨m,e⟩ := C.preceding F h
    exact ⟨m,e,fun _ k => C.previousUnique k e⟩
  · rintro ⟨m,e,_⟩ z
    exact C.noBeforeZero (z ▸ e)

end PhilosophyLean.Frege.Book.Correspondence

namespace PhilosophyLean.Frege.Book.Series
open PhilosophyLean.Frege PhilosophyLean.Frege.Book
universe u v
variable {A : Type u} {B : Type v}

/-- §§79–80。以元语言的自然数记录实际走过的步数，零步允许停在起点。 -/
def travel (R : A → A → Prop) (x : A) : Nat → A → Prop
  | 0, y => x = y
  | k+1, y => ∃ z, travel R x k z ∧ R z y

theorem pathIff (R : A → A → Prop) (x y : A) :
    Follows R x y ↔ ∃ k, travel R x (k+1) y := by
  constructor
  · intro f
    apply f (fun z => ∃ k, travel R x (k+1) z)
    · exact fun z e => ⟨0,x,rfl,e⟩
    · rintro a b ⟨k,t⟩ e
      exact ⟨k+1,a,t,e⟩
  · rintro ⟨k,t⟩
    induction k generalizing y with
    | zero =>
      obtain ⟨z,s,e⟩ := t
      change x = z at s
      subst z
      exact edge e
    | succ k ih =>
      obtain ⟨z,s,e⟩ := t
      exact followStep (ih _ s) e

/-- 有有限步路径并不意味着某一给定时限内可以走到。 -/
theorem tooFar (limit : Nat) :
    let R := fun x y : Nat => x+1 = y
    Follows R 0 (limit+1) ∧ ∀ k, k ≤ limit → ¬ travel R 0 k (limit+1) := by
  let R := fun x y : Nat => x+1 = y
  have count (k y) : travel R 0 k y ↔ k = y := by
    induction k generalizing y with
    | zero => exact Iff.rfl
    | succ k ih =>
      constructor
      · rintro ⟨z,p,e⟩
        exact (congrArg Nat.succ ((ih z).mp p)).trans e
      · exact fun e => ⟨k,(ih k).mpr rfl,e⟩
  exact ⟨(pathIff _ _ _).mpr ⟨limit,(count _ _).mpr rfl⟩,
    fun k l p => Nat.not_succ_le_self limit (Nat.le_trans (Nat.le_of_eq ((count k _).mp p).symm) l)⟩

/-- §81，注95。即使末项不是数，非严格系列仍含末项本身。
所有严格路径的末项都是某个概念的数。 -/
theorem outsider (C : Counting A B) (b : B) (outside : ∀ F, C.count F ≠ b) :
    (fun x => Reach C.Next x b) = (fun x => x = b) ∧ ∀ n, ¬ C.Next b n := by
  constructor
  · funext x
    apply propext
    refine ⟨?_,Or.inl⟩
    rintro (e|p)
    · exact e
    · obtain ⟨_,_,F,_,_,_,e⟩ := lastEdge p
      exact False.elim (outside F e)
  · rintro _ ⟨F,a,_,e,_⟩
    exact outside (without F a) e

/-- §§82–84。将“以 n 结尾的系列之数直接继 n”推至 ∞₁ 会怎样？
∞₁ 直接继自身，故其直接前项只能是自身。严格跟随的定义给出
前项链反向封闭的结论，不能只用最后一条边就断定整条路径只有一个对象。 -/
theorem fixedEnd (C : Counting A B) {k : B} (loop : C.Next k k) :
    (fun x => Reach C.Next x k) = (fun x => x = k) := by
  funext x
  apply propext
  refine ⟨?_,Or.inl⟩
  rintro (e|p)
  · exact e
  · exact p (fun y => y = k → x = k)
      (fun _ e h => C.previousUnique (h ▸ e) loop)
      (fun _ _ step e h => step (C.previousUnique (h ▸ e) loop)) rfl

theorem finiteRestriction (C : Counting A A) :
    let k := C.count C.Finite
    C.Next k k ∧ nextCount C k = one C ∧ ¬ C.Next k (nextCount C k) := by
  let k := C.count C.Finite
  obtain ⟨loop,inf⟩ := infiniteCount C
  have h : nextCount C k = one C := by
    unfold nextCount
    rw [fixedEnd C loop]
    exact afterZero C (C.singletonStep k)
  refine ⟨loop,h,?_⟩
  intro claimed
  have eq : k = one C := (C.nextUnique loop claimed).trans h
  have fin : C.Finite (one C) := C.finiteNext (Or.inl rfl) (C.singletonStep C.zero)
  apply inf
  change C.Finite k
  rw [eq]
  exact fin

/-- §86，原页98。“positiven ganzen Zahlen”与紧接的 0 例分开检验。
k 指定下界。奇数段和偶数段各按原顺序，奇数整段先于偶数整段。 -/
def oddFirst (k x y : Nat) :=
  k ≤ x ∧ k ≤ y ∧ (y%2 < x%2 ∨ (y%2 = x%2 ∧ x < y))

def adjacent (R : A → A → Prop) (x y : A) :=
  R x y ∧ ¬ ∃ z, R x z ∧ R z y

theorem firstEven (k t : Nat) (low : k ≤ 1) (first : k ≤ t)
    (even : t%2 = 0) (small : t ≤ k+1) :
    oddFirst k 13 t ∧ (∀ x, ¬ adjacent (oddFirst k) x t) ∧
    ¬ Follows (adjacent (oddFirst k)) 13 t := by
  have no (x) : ¬ adjacent (oddFirst k) x t := by
    rintro ⟨p,immediate⟩
    unfold oddFirst at p
    apply immediate
    refine ⟨x+2,?_,?_⟩ <;> unfold oddFirst <;> omega
  refine ⟨by unfold oddFirst; omega,no,?_⟩
  intro follows
  obtain ⟨x,_,e⟩ := lastEdge follows
  exact no x e

theorem twoReadings :
    (oddFirst 0 13 0 ∧ ¬ Follows (adjacent (oddFirst 0)) 13 0) ∧
    (¬ oddFirst 1 13 0 ∧ oddFirst 1 13 2 ∧ ¬ Follows (adjacent (oddFirst 1)) 13 2) := by
  have a := firstEven 0 0 (by decide) (by decide) rfl (by decide)
  have b := firstEven 1 2 (by decide) (by decide) rfl (by decide)
  exact ⟨⟨a.1,a.2.2⟩,fun h => Nat.not_succ_le_zero _ h.2.1,b.1,b.2.2⟩

/-- §9, p. 13, §§17, 87, pp. 23–24, 99. This restricts the measurements to whole units at a
common scale. The arithmetic is independent of the empirical premise required for this
particular application. -/
theorem sevenMeasuresOfLiquid :
    ∀ (A : Type u) (volume : A → Nat) (first second mixture : A), (volume first) = 5 → (volume
      second) = 2 → ((volume mixture) = 7 ↔ (volume mixture) = (volume first) + (volume second)) := by
  intro A volume first second mixture h k
  rw [h,k]

/-- §88，原页100–101，注103。限定“并列标志”为用给定的一元标志
反复取交和并。与之前已经给出的二元关系作比较。 -/
inductive Marks (I : Type u) where
  | atom (i : I)
  | meet (m n : Marks I)
  | join (m n : Marks I)

def satisfies {I : Type u} (test : I → B → Prop) (x : B) : Marks I → Prop
  | .atom i => test i x
  | .meet m n => satisfies test x m ∧ satisfies test x n
  | .join m n => satisfies test x m ∨ satisfies test x n

theorem sameMarks {I : Type u} (test : I → B → Prop) (x y : B)
    (same : ∀ i, test i x ↔ test i y) (m : Marks I) :
    satisfies test x m ↔ satisfies test y m := by
  induction m with
  | atom i => exact same i
  | meet _ _ l r => exact and_congr l r
  | join _ _ l r => exact or_congr l r

def usedMark {I : Type u} (i : I) : Marks I → Prop
  | .atom j => i = j
  | .meet m n => usedMark i m ∨ usedMark i n
  | .join m n => usedMark i m ∨ usedMark i n
def boundaryAt (N : (A → Prop) → Prop) (x : A) (P : A → Prop) :=
  ∀ U, N U → ∃ y, U y ∧ ¬(P y ↔ P x)

/-- §88, pp. 99–101, p. 100 n. **. Frege’s geometrical comparison is rendered locally. At a
boundary point membership varies in every neighbourhood. Finite intersection of neighbourhoods
lets us combine two local constancy claims. -/
theorem boundaryFromConstituentMarks :
    ∀ (A I : Type u) (test : I → A → Prop) (N : (A → Prop) → Prop) (x : A) (m : (Marks I)), (∀ (U
      V : A → Prop), (N U) → (N V) → (N (fun (y : A) => (U y) ∧ (V y)))) → (boundaryAt N x (fun (y
      : A) => (satisfies test y m))) → (∃ (i : I), (usedMark i m) ∧ (boundaryAt N x ((test i)))) := by
  intro A I test N x m inter
  have split (P Q S : A → Prop) (preserve : ∀ y, (P y ↔ P x) → (Q y ↔ Q x) → (S y ↔ S x))
      (h : boundaryAt N x S) : boundaryAt N x P ∨ boundaryAt N x Q := by
    by_cases l : boundaryAt N x P
    · exact Or.inl l
    right
    intro V hv
    apply Classical.byContradiction
    intro stable
    apply l
    intro U hu
    obtain ⟨y,⟨a,b⟩,change⟩ := h _ (inter U V hu hv)
    refine ⟨y,a,fun p => change (preserve y p ?_)⟩
    exact Classical.byContradiction fun q => stable ⟨y,b,q⟩
  induction m with
  | atom i => exact fun h => ⟨i,rfl,h⟩
  | meet m n l r =>
    intro h
    rcases split (fun y => satisfies test y m) (fun y => satisfies test y n)
        (fun y => satisfies test y (.meet m n)) (fun _ => and_congr) h with a|b
    · obtain ⟨i,u,v⟩ := l a
      exact ⟨i,Or.inl u,v⟩
    · obtain ⟨i,u,v⟩ := r b
      exact ⟨i,Or.inr u,v⟩
  | join m n l r =>
    intro h
    rcases split (fun y => satisfies test y m) (fun y => satisfies test y n)
        (fun y => satisfies test y (.join m n)) (fun _ => or_congr) h with a|b
    · obtain ⟨i,u,v⟩ := l a
      exact ⟨i,Or.inl u,v⟩
    · obtain ⟨i,u,v⟩ := r b
      exact ⟨i,Or.inr u,v⟩

end PhilosophyLean.Frege.Book.Series

namespace PhilosophyLean.Frege.Book.Other
open PhilosophyLean.Frege PhilosophyLean.Frege.Book
universe u v
variable {A : Type u} {B : Type v}

/-- §§94, 97, 102, pp. 105–106, 108, 112, Euclid I.18. For a fixed triangle with AC longer
than AB take the cut and the joining line as existence premises. The angle facts are also
premises. Only the use of the two constructions and the comparison are proved here. -/
theorem euclidCutAndJoin :
    ∀ (P L M V : Type u) (A B C : P) (between : P → P → P → Prop) (length : P → P → M) (joins : L
      → P → P → Prop) (angle : P → P → P → V) (larger : V → V → Prop), (∃ (D : P), (between A D C)
      ∧ (length A D) = (length A B)) → (∀ (D : P), (between A D C) → (∃ (l : L), (joins l B D))) →
      (∀ (D : P) (l : L), (between A D C) → (joins l B D) → (length A D) = (length A B) → (angle A
      B D) = (angle A D B)) → (∀ (D : P) (l : L), (between A D C) → (joins l B D) → (larger
      ((angle A D B)) ((angle A C B))) ∧ (larger ((angle A B C)) ((angle A B D)))) → (∀ (x y z :
      V), (larger x y) → (larger y z) → (larger x z)) → (larger ((angle A B C)) ((angle A C B))) := by
  intro P L M V A B C between length joins angle larger cut connect bases compare trans
  obtain ⟨D,onAC,eq⟩ := cut
  obtain ⟨l,bd⟩ := connect D onAC
  obtain ⟨exterior,part⟩ := compare D l onAC bd
  rw [bases D l onAC bd eq] at part
  exact trans _ _ _ part exterior

/-- §96。即便容许扩域，只要保留 1+1=2、2+1≠1 和结合律，
两式便不能同有一解。无需假定全域有唯一的减法。 -/
theorem conflictingExtension (add : A → A → A) (u d : A)
    (twice : add u u = d) (three : add d u ≠ u)
    (assoc : ∀ x y z, add (add x y) z = add x (add y z)) :
    ¬ ∃ x, add x u = d ∧ add x d = u := by
  rintro ⟨x,h,k⟩
  apply three
  rw [← h,assoc,twice,k]

def coordinateSum (plus : A → A → A) (z w : A × A) :=
  (plus z.1 w.1, plus z.2 w.2)

/-- §96, pp. 107–108, cf. §§100–101, pp. 110–111. The contradiction uses associativity, one
plus one equals two, and two plus one differs from one. No assumption about a choice of square
root is involved. -/
theorem simultaneousComplexSums :
    ∀ (K : Type u) (plus : K → K → K) (zero one two : K), (plus one one) = two → (plus two one) ≠
      one → (∀ (a b c : K), (plus ((plus a b)) c) = (plus a ((plus b c)))) → ¬(∃ (z : K × K),
      (coordinateSum plus z ((one , zero))) = (two , zero) ∧ (coordinateSum plus z ((two , zero)))
      = (one , zero)) := by
  intro K plus zero one two eq ne assoc
  rintro ⟨z,h,k⟩
  exact conflictingExtension plus one two eq ne assoc
    ⟨z.1,congrArg Prod.fst h,congrArg Prod.fst k⟩

/-- §§98–99。将单值逆运算强化成在全域上每个右平移都可唯一逆解。
这里预先给出整数域，考察运算的确定性。 -/
def additionTest (op : Int → Int → Int) :=
  (∀ x y z, op (op x y) z = op x (op y z)) ∧
  (∀ x y, op x y = op y x) ∧
  (∀ b c, ∃ x, op x b = c ∧ ∀ y, op y b = c → y = x)

theorem translations (k : Int) : additionTest (fun a b => a+b+k) := by
  unfold additionTest
  dsimp
  refine ⟨?_,?_,?_⟩
  · intro x y z
    omega
  · intro x y
    omega
  · intro b c
    exact ⟨c-b-k,by omega,fun y h => by omega⟩

theorem fiveOrSix :
    ∃ f g, additionTest f ∧ additionTest g ∧ f 2 3 = 5 ∧ g 2 3 = 6 :=
  ⟨_,_,translations 0,translations 1,by decide,by decide⟩

/-- §§100–101。有序对用原书的乘法。若编码保留乘法，比较实部
再比较与 i 相乘后的实部，即可完全恢复整数坐标。 -/
theorem realPartTest (encode : Int × Int → A) (mul : A → A → A)
    (product : ∀ x y, encode (complexTimes x y) = mul (encode x) (encode y)) :
    (∀ x y, encode x = encode y → x.1 = y.1) ↔
    (∀ x y, encode x = encode y → x = y) := by
  constructor
  · rintro real ⟨a,b⟩ ⟨c,d⟩ e
    have h := real _ _ (show encode (complexTimes (a,b) (0,1)) =
        encode (complexTimes (c,d) (0,1)) by rw [product,product,e])
    simp [complexTimes] at h
    exact realAndImaginary.mpr ⟨real _ _ e,by omega⟩
  · exact fun inj x y e => congrArg Prod.fst (inj x y e)

/-- §104，原页114。用任一满足递推的表来解释幂。
这里给定自然数和乘法，证明存在、正性与唯一性，不展开原书的巨大幂塔。 -/
def powerAt (a n y : Nat) :=
  ∃ f : Nat → Nat, f 0 = 1 ∧ (∀ i, f (i+1) = f i * a) ∧ f n = y

theorem uniquePower (a n : Nat) (ha : 0 < a) :
    ∃ y, 0 < y ∧ powerAt a n y ∧ ∀ z, powerAt a n z → z = y := by
  refine ⟨a^n,?_,⟨fun i => a^i,rfl,fun i => Nat.pow_succ a i,rfl⟩,?_⟩
  · induction n with
    | zero => exact Nat.zero_lt_one
    | succ n ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih ha
  · rintro z ⟨f,base,step,rfl⟩
    induction n with
    | zero => exact base
    | succ n ih => rw [step,ih,Nat.pow_succ]

/-- §104。以非负分数示范作者尚待实行的方案。
用分子和分母减一编码，每个分母均正。原书没有写出下面的构造。 -/
def ratioEq (p q : Nat × Nat) := p.1 * (q.2+1) = q.1 * (p.2+1)

theorem fractionExtent :
    Context.presents ratioEq (Context.extent ratioEq) := by
  apply (Context.directionTest _).mpr
  refine ⟨fun _ => rfl,?_⟩
  intro x y z xz yz
  unfold ratioEq at *
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos z.2)
  calc
    x.1 * (y.2 + 1) * (z.2 + 1) = x.1 * (z.2 + 1) * (y.2 + 1) := Nat.mul_right_comm _ _ _
    _ = z.1 * (x.2 + 1) * (y.2 + 1) := by rw [xz]
    _ = z.1 * (y.2 + 1) * (x.2 + 1) := Nat.mul_right_comm _ _ _
    _ = y.1 * (z.2 + 1) * (x.2 + 1) := by rw [yz]
    _ = y.1 * (x.2 + 1) * (z.2 + 1) := Nat.mul_right_comm _ _ _

/-- §107。若普通专名所指已给为任意二阶外延，即便不是数，
仍可不借数词改写混合等式。能否让所有所指都有这种表示则是另一个问题。 -/
theorem mixedExtent (F : A → Prop) (q : (A → Prop) → Prop) :
    numberExtension F = q ↔
      ∀ H, q H ↔ ∃ R, Correspondence.covers H F R ∧ Correspondence.uniqueBoth R := by
  constructor
  · rintro rfl H
    exact Correspondence.unrestricted H F
  · exact fun all => funext fun H => propext
      ((Correspondence.unrestricted H F).trans (all H).symm)

end PhilosophyLean.Frege.Book.Other

namespace PhilosophyLean.Russell.Book.Likeness
open PhilosophyLean.Frege PhilosophyLean.Frege.Book
open PhilosophyLean.Russell.Book.Kinds PhilosophyLean.Russell.Book.Orders
universe u v w w2
variable {A : Type u} {B : Type v} {C : Type w}
variable {P : A → A → Prop} {Q : B → B → Prop} {S : A → B → Prop}
variable {F : A → Prop} {G : B → Prop}

/- VI 第1–4段，第 52–53 页。正域这个关系本身的左项是类，右项是关系。
   每个类都是该类上恒等关系的正域。Lean 的分型只记录此区别，
   不把罗素关于何种对象能合为一个类的主张当作 Lean 内的禁令。 -/
def isDomain (F : A → Prop) (R : A → A → Prop) := dom R = F

theorem domainExample (F : A → Prop) (R : A → A → Prop) :
    dom isDomain F ∧ dom (rev isDomain) R := by
  refine ⟨⟨restrictedId F,?_⟩,⟨dom R,rfl⟩⟩
  funext x
  exact propext ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨x,h,rfl⟩⟩

/- P 和 Q 各自同型，A 与 B 可不同。S 从 P 的项走向 Q 的项。
   对应的整域条件、保持及反映分别给出，允许随后改取子域。 -/
def Matches (F : A → Prop) (G : B → Prop) (S : A → B → Prop) :=
  Pairing S ∧ (∀ x, dom S x ↔ F x) ∧ (∀ z, dom (rev S) z ↔ G z)

def Preserves (P : A → A → Prop) (Q : B → B → Prop) (S : A → B → Prop) :=
  ∀ ⦃x y z w⦄, S x z → S y w → P x y → Q z w

def Aligned (P : A → A → Prop) (Q : B → B → Prop) (S : A → B → Prop) :=
  Preserves P Q S ∧ Preserves Q P (rev S)

theorem pairTest :
    Aligned P Q S ↔ ∀ ⦃x y z w⦄, S x z → S y w → (P x y ↔ Q z w) :=
  ⟨fun h _ _ _ _ i j => ⟨h.1 i j,h.2 i j⟩,
    fun h => ⟨fun _ _ _ _ i j => (h i j).mp,fun _ _ _ _ i j => (h i j).mpr⟩⟩

/- VI 第5段图1，第 53–54 页。按第五章的先后次序先走 S，末步逆走 S。 -/
def OrdinalLink (P : A → A → Prop) (Q : B → B → Prop) (S : A → B → Prop) :=
  Pairing S ∧ (∀ z, dom (rev S) z ↔ inField Q z) ∧
    P = product S (product Q (rev S))

def Like (P : A → A → Prop) (Q : B → B → Prop) :=
  ∃ S, OrdinalLink P Q S

/- 第6段没有另写 S 的正域。沿 P 的任一端可找到 S 的对应物。
   反向由 Q 的任一端出发，用逆域覆盖把另一端也带回来。 -/
theorem recoveredDomain (h : OrdinalLink P Q S) (x : A) :
    dom S x ↔ inField P x := by
  obtain ⟨_,c,rfl⟩ := h
  constructor
  · rintro ⟨z,xz⟩
    rcases (c z).mp ⟨x,xz⟩ with ⟨w,zw⟩ | ⟨w,wz⟩
    · obtain ⟨y,yw⟩ := (c w).mpr (Or.inr ⟨z,zw⟩)
      exact Or.inl ⟨y,z,xz,w,zw,yw⟩
    · obtain ⟨y,yw⟩ := (c w).mpr (Or.inl ⟨z,wz⟩)
      exact Or.inr ⟨y,w,yw,z,wz,xz⟩
  · rintro (⟨_,z,xz,_⟩ | ⟨_,_,_,w,_,xw⟩)
    · exact ⟨z,xz⟩
    · exact ⟨w,xw⟩

theorem figureOne :
    OrdinalLink P Q S ↔ Matches (inField P) (inField Q) S ∧ Aligned P Q S := by
  constructor
  · intro h
    refine ⟨⟨h.1,recoveredDomain h,h.2.1⟩,?_⟩
    obtain ⟨pair,_,rfl⟩ := h
    constructor
    · rintro x y z w xz yw ⟨u,xu,v,uv,yv⟩
      cases pair.2 xz xu
      cases pair.2 yw yv
      exact uv
    · exact fun z w x y xz yw zw => ⟨z,xz,w,zw,yw⟩
  · rintro ⟨⟨p,d,c⟩,f,b⟩
    refine ⟨p,c,?_⟩
    funext x y
    apply propext
    constructor
    · intro xy
      obtain ⟨z,xz⟩ := (d x).mpr (Or.inl ⟨y,xy⟩)
      obtain ⟨w,yw⟩ := (d y).mpr (Or.inr ⟨x,xy⟩)
      exact ⟨z,xz,w,f xz yw xy,yw⟩
    · exact fun ⟨_,xz,_,zw,yw⟩ => b xz yw zw

/- 取子类型才可引用早先全域上的 Correlator。关系转成函数时显式用选择。 -/
def onClass (P : A → A → Prop) (F : A → Prop) (x y : Subtype F) := P x.val y.val
def onField (P : A → A → Prop) := onClass P (inField P)

theorem fieldBridge :
    Like P Q ↔ Nonempty (Correlator (onField P) (onField Q)) := by
  constructor
  · rintro ⟨S,h⟩
    obtain ⟨⟨p,d,c⟩,t⟩ := figureOne.mp h
    have f : ∀ x : Subtype (inField P), ∃ z : Subtype (inField Q), S x.val z.val := by
      intro x
      obtain ⟨z,xz⟩ := (d x.val).mpr x.property
      exact ⟨⟨z,(c z).mp ⟨_,xz⟩⟩,xz⟩
    let m := fun x => Classical.choose (f x)
    have hm : ∀ x, S x.val (m x).val := fun x => Classical.choose_spec (f x)
    refine ⟨⟨m,?_,?_,fun x y => pairTest.mp t (hm x) (hm y)⟩⟩
    · intro x y e
      have u := hm x
      rw [e] at u
      exact subEquality (p.1 u (hm y))
    · intro z
      obtain ⟨x,xz⟩ := (c z.val).mpr z.property
      let a : Subtype (inField P) := ⟨x,(d x).mp ⟨_,xz⟩⟩
      exact ⟨a,subEquality (p.2 (hm a) xz)⟩
  · rintro ⟨m⟩
    let T := fun x z => ∃ hx : inField P x, (m.map ⟨x,hx⟩).val = z
    refine ⟨T,figureOne.mpr ⟨⟨⟨?_,?_⟩,?_,?_⟩,pairTest.mpr ?_⟩⟩
    · rintro x y z ⟨hx,e⟩ ⟨hy,g⟩
      exact congrArg Subtype.val (m.inj (subEquality (e.trans g.symm)))
    · rintro z w x ⟨hx,e⟩ ⟨_,g⟩
      exact e.symm.trans g
    · exact fun _ => ⟨fun ⟨_,hx,_⟩ => hx,fun hx => ⟨_,hx,rfl⟩⟩
    · intro z
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact (m.map ⟨x,hx⟩).property
      · intro hz
        obtain ⟨x,hx⟩ := m.onto ⟨z,hz⟩
        exact ⟨x.val,x.property,congrArg Subtype.val hx⟩
    · rintro x y z w ⟨hx,rfl⟩ ⟨hy,rfl⟩
      exact m.respects ⟨x,hx⟩ ⟨y,hy⟩

/- 地图例的一个模型。取同一方格上任意原点偏移及两轴正整数放大倍数。
   只把实际画出的点计入图域。下列坐标检验只涉及南北、东西两项比较。 -/
def draw (a b m n : Nat) (p : Nat × Nat) :=
  (a + (m+1)*p.1, b + (n+1)*p.2)

theorem mapAxes (a b m n : Nat) (x y : Nat × Nat) :
    (draw a b m n x = draw a b m n y ↔ x = y) ∧
    (y.2 < x.2 ↔ (draw a b m n y).2 < (draw a b m n x).2) ∧
    (x.1 < y.1 ↔ (draw a b m n x).1 < (draw a b m n y).1) := by
  have axis (c k i j : Nat) : i < j ↔ c+(k+1)*i < c+(k+1)*j := by
    constructor
    · exact fun h => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h (Nat.succ_pos k)) _
    · intro h
      exact Nat.lt_of_not_ge (fun g => Nat.not_le_of_lt h
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ g) _))
  refine ⟨⟨?_,congrArg _⟩,axis _ _ _ _,axis _ _ _ _⟩
  intro e
  exact Prod.ext (Nat.mul_left_cancel (Nat.succ_pos m)
    (Nat.add_left_cancel (congrArg Prod.fst e))) (Nat.mul_left_cancel (Nat.succ_pos n)
    (Nat.add_left_cancel (congrArg Prod.snd e)))

/- 第9–12段。旧传递定理携带成序三条件。另把一对多和一一逐项传递。 -/
theorem oneManyImage (m : Correlator P Q) (u : OneMany P) : OneMany Q := by
  intro x y z
  obtain ⟨i,rfl⟩ := m.onto x
  obtain ⟨j,rfl⟩ := m.onto y
  obtain ⟨k,rfl⟩ := m.onto z
  exact fun h g => congrArg m.map (u ((m.respects i k).mpr h) ((m.respects j k).mpr g))

theorem structuralTests (m : Correlator P Q) :
    (Serial P ↔ Serial Q) ∧ (OneMany P ↔ OneMany Q) ∧ (Pairing P ↔ Pairing Q) := by
  have b : OneMany P ↔ OneMany Q := ⟨oneManyImage m,oneManyImage m.reverse⟩
  let t : Correlator (rev P) (rev Q) :=
    ⟨m.map,m.inj,m.onto,fun i j => m.respects j i⟩
  exact ⟨⟨m.transfer,m.reverse.transfer⟩,b,and_congr b ⟨oneManyImage t,oneManyImage t.reverse⟩⟩

/- 第9–12、28段。选取一个明确的“可传译”范围。一个二元谓词、同一、
   否定、合取和全称量词。新约束变量占第0位，原环境的下标依次后移。 -/
inductive SentencePart where
  | edge (i j : Nat)
  | same (i j : Nat)
  | neg (p : SentencePart)
  | both (p q : SentencePart)
  | every (p : SentencePart)

def bindAt (x : A) (e : Nat → A) : Nat → A
  | 0 => x
  | i+1 => e i

def readAs (P : A → A → Prop) (e : Nat → A) : SentencePart → Prop
  | .edge i j => P (e i) (e j)
  | .same i j => e i = e j
  | .neg p => ¬ readAs P e p
  | .both p q => readAs P e p ∧ readAs P e q
  | .every p => ∀ x, readAs P (bindAt x e) p

theorem translation (m : Correlator P Q) (p : SentencePart) (e : Nat → A) :
    readAs P e p ↔ readAs Q (m.map ∘ e) p := by
  induction p generalizing e with
  | edge i j => exact m.respects _ _
  | same i j => exact ⟨congrArg m.map,fun h => m.inj h⟩
  | neg p ih => exact not_congr (ih e)
  | both p q ih jh => exact and_congr (ih e) (jh e)
  | every p ih =>
    have step (x : A) : readAs P (bindAt x e) p ↔
        readAs Q (bindAt (m.map x) (m.map ∘ e)) p := by
      have same : m.map ∘ bindAt x e = bindAt (m.map x) (m.map ∘ e) := by
        funext i
        cases i <;> rfl
      rw [ih,same]
    constructor
    · intro h y
      obtain ⟨x,rfl⟩ := m.onto y
      exact (step x).mp (h x)
    · exact fun h x => (step x).mpr (h (m.map x))

/- 第13–17、27段。按实际关系域，重建在同一类型中收集相似关系的类。
   对原有全底域版本，先表明两个关系对所有项都有实例时可直接使用。 -/
def structureOf (P : A → A → Prop) := fun R : A → A → Prop => Like P R

theorem fieldNumber (P R : A → A → Prop) :
    structureOf P = structureOf R ↔ Like P R := by
  constructor
  · intro e
    change structureOf P R
    rw [e]
    exact fieldBridge.mpr ⟨⟨id,fun h => h,fun x => ⟨x,rfl⟩,fun _ _ => Iff.rfl⟩⟩
  · intro h
    obtain ⟨m⟩ := fieldBridge.mp h
    funext U
    apply propext
    change Like P U ↔ Like R U
    rw [fieldBridge,fieldBridge]
    exact ⟨fun ⟨t⟩ => ⟨m.reverse.compose t⟩,fun ⟨t⟩ => ⟨m.compose t⟩⟩

def fullLift (h : ∀ x, inField P x) : Correlator P (onField P) where
  map x := ⟨x,h x⟩
  inj := fun e => congrArg Subtype.val e
  onto x := ⟨x.val,rfl⟩
  respects _ _ := Iff.rfl

theorem fullComparison {R : A → A → Prop} (p : ∀ x, inField P x) (r : ∀ x, inField R x) :
    structureOf P = structureOf R ↔ relationNumber P = relationNumber R := by
  rw [fieldNumber,fieldBridge,relationNumberIff]
  exact ⟨fun ⟨m⟩ => ⟨((fullLift p).compose m).compose (fullLift r).reverse⟩,
    fun ⟨m⟩ => ⟨((fullLift p).reverse.compose m).compose (fullLift r)⟩⟩

theorem cardinalConsequence {R : A → A → Prop} (h : Like P R) :
    numberExtension (inField P) = numberExtension (inField R) := by
  obtain ⟨S,hS⟩ := h
  obtain ⟨⟨p,d,c⟩,_⟩ := figureOne.mp hS
  exact equalNumberExtensions ((similarByDomains _ _).mpr
    ⟨S,p.1,p.2,fun x => (d x).symm,fun z => (c z).symm⟩)

/- 即使全底域大小不同，两个空关系的实际关系域仍都为空。 -/
theorem isolatedMatter :
    Like (fun _ _ : Unit => False) (fun _ _ : Bool => False) ∧
    ¬ Nonempty (Correlator (fun _ _ : Unit => False) (fun _ _ : Bool => False)) := by
  constructor
  · refine ⟨fun _ _ => False,figureOne.mpr ?_⟩
    simp [Matches,Pairing,OneMany,dom,rev,inField,Aligned,Preserves]
  · rintro ⟨m⟩
    obtain ⟨⟨⟩,e⟩ := m.onto true
    obtain ⟨⟨⟩,g⟩ := m.onto false
    exact Bool.noConfusion (e.symm.trans g)

/- 第18段，第 56–57 页。有限性用第三章的归纳基数表达。
   对被比较的两个域除去各自的首项，再把它们配回。归纳到只剩一项时，
   继续保留指定的类 F，不能用空关系的实际关系域取代它。 -/
def LeastIn (P : A → A → Prop) (F : A → Prop) (a : A) :=
  F a ∧ ∀ x, without F a x → P a x

theorem dropSerial (s : Serial (onClass P F)) (a : A) :
    Serial (onClass P (without F a)) := by
  let i : Subtype (without F a) → Subtype F := fun x => ⟨x.val,x.property.1⟩
  exact ⟨fun x => s.diverse (i x),
    fun {x y z} => s.trans (x:=i x) (y:=i y) (z:=i z),
    fun x y d => s.connected (i x) (i y) (fun e => d (subEquality (congrArg (fun t : Subtype F => t.val) e)))⟩

theorem firstExists (n : Nat) (h : numeral A (n+1) F) (s : Serial (onClass P F)) :
    ∃ a, LeastIn P F a := by
  induction n generalizing F with
  | zero =>
    obtain ⟨a,fa,t⟩ := h
    exact ⟨a,fa,fun x hx => False.elim ((zeroClass _).mp t x hx)⟩
  | succ n ih =>
    obtain ⟨a,fa,t⟩ := h
    obtain ⟨b,⟨fb,ne⟩,l⟩ := ih t (dropSerial s a)
    let i : Subtype F := ⟨a,fa⟩
    let j : Subtype F := ⟨b,fb⟩
    rcases s.connected i j (fun e => ne (congrArg Subtype.val e.symm)) with ab|ba
    · refine ⟨a,fa,?_⟩
      intro x hx
      by_cases e : x = b
      · exact e.symm ▸ (show P a b from ab)
      · exact s.trans (x:=i) (y:=j) (z:=⟨x,hx.1⟩) ab (l x ⟨hx,e⟩)
    · refine ⟨b,fb,?_⟩
      intro x hx
      by_cases e : x = a
      · exact e.symm ▸ (show P b a from ba)
      · exact l x ⟨⟨hx.1,e⟩,hx.2⟩

theorem deleteAny {n : Nat} (h : numeral A (n+1) F) {a} (fa : F a) :
    numeral A n (without F a) := by
  obtain ⟨b,fb,t⟩ := h
  exact (inductiveRigid (numeralInductive A n)).1 _ _ t
    (cancelPoint fa fb (equinumerousOfEqualNumberExtensions rfl))

theorem firstHasNoEarlier (s : Serial (onClass P F)) {a x} (l : LeastIn P F a)
    (hx : without F a x) : ¬ P x a :=
  s.asymmetric ⟨a,l.1⟩ ⟨x,hx.1⟩ (l.2 x hx)

theorem addFirst {a : A} {b : B} (p : Serial (onClass P F)) (q : Serial (onClass Q G))
    (l : LeastIn P F a) (r : LeastIn Q G b)
    (m : Matches (without F a) (without G b) S) (t : Aligned P Q S) :
    ∃ T, Matches F G T ∧ Aligned P Q T := by
  have left : ∀ {x z}, S x z → without F a x :=
    fun {_ _} h => (m.2.1 _).mp ⟨_,h⟩
  have right : ∀ {x z}, S x z → without G b z :=
    fun {_ _} h => (m.2.2 _).mp ⟨_,h⟩
  let T := fun x z => (x = a ∧ z = b) ∨ S x z
  refine ⟨T,⟨⟨?_,?_⟩,?_,?_⟩,pairTest.mpr ?_⟩
  · rintro x y z (⟨e,g⟩|h) (⟨i,j⟩|k)
    · exact e.trans i.symm
    · exact False.elim ((right k).2 g)
    · exact False.elim ((right h).2 j)
    · exact m.1.1 h k
  · rintro x y z (⟨e,g⟩|h) (⟨i,j⟩|k)
    · exact g.trans j.symm
    · exact False.elim ((left k).2 e)
    · exact False.elim ((left h).2 i)
    · exact m.1.2 h k
  · intro x
    constructor
    · rintro ⟨_,⟨e,_⟩|h⟩
      · exact e.symm ▸ l.1
      · exact (left h).1
    · intro hx
      by_cases e : x = a
      · exact ⟨b,Or.inl ⟨e,rfl⟩⟩
      obtain ⟨z,k⟩ := (m.2.1 x).mpr ⟨hx,e⟩
      exact ⟨z,Or.inr k⟩
  · intro z
    constructor
    · rintro ⟨_,⟨_,e⟩|h⟩
      · exact e.symm ▸ r.1
      · exact (right h).1
    · intro hz
      by_cases e : z = b
      · exact ⟨a,Or.inl ⟨rfl,e⟩⟩
      obtain ⟨x,k⟩ := (m.2.2 z).mpr ⟨hz,e⟩
      exact ⟨x,Or.inr k⟩
  · rintro x y z w (⟨rfl,rfl⟩|h) (⟨e,g⟩|k)
    · subst y
      subst w
      exact iff_of_false (p.diverse ⟨_,l.1⟩) (q.diverse ⟨_,r.1⟩)
    · exact iff_of_true (l.2 _ (left k)) (r.2 _ (right k))
    · subst y
      subst w
      exact iff_of_false (firstHasNoEarlier p l (left h)) (firstHasNoEarlier q r (right h))
    · exact pairTest.mp t h k

theorem equalFinite (n : Nat) (f : numeral A n F) (g : numeral B n G)
    (p : Serial (onClass P F)) (q : Serial (onClass Q G)) :
    ∃ S, Matches F G S ∧ Aligned P Q S := by
  induction n generalizing F G with
  | zero =>
    refine ⟨fun _ _ => False,⟨⟨fun _ _ _ h => False.elim h,fun _ _ _ h => False.elim h⟩,
      fun x => iff_of_false (fun ⟨_,h⟩ => h) ((zeroClass _).mp f x),
      fun z => iff_of_false (fun ⟨_,h⟩ => h) ((zeroClass _).mp g z)⟩,
      fun _ _ _ _ h => False.elim h,fun _ _ _ _ h => False.elim h⟩
  | succ n ih =>
    obtain ⟨a,l⟩ := firstExists n f p
    obtain ⟨b,r⟩ := firstExists n g q
    obtain ⟨_,m,t⟩ := ih (deleteAny f l.1) (deleteAny g r.1) (dropSerial p a) (dropSerial q b)
    exact addFirst p q l r m t

theorem finiteSerial {R : A → A → Prop} (n : Nat) (f : numeral A n (inField P))
    (p : Serial (onField P)) (r : Serial (onField R)) :
    structureOf P = structureOf R ↔ numberExtension (inField P) = numberExtension (inField R) := by
  rw [fieldNumber]
  refine ⟨cardinalConsequence,?_⟩
  intro e
  have g := (inductiveRigid (numeralInductive A n)).1 _ _ f
    (equinumerousOfEqualNumberExtensions e.symm)
  obtain ⟨S,h⟩ := equalFinite n f g p r
  exact ⟨S,figureOne.mpr h⟩

/- 第18段末。把自然数 n、n+1、… 放在前面，在末尾接 n−1、…、0。
   对同一无穷底域构造整族不同的序。末尾的这些项能逐一反向辨认。 -/
def tailOrder (n x y : Nat) :=
  (n ≤ x ∧ (y < n ∨ x < y)) ∨ (x < n ∧ y < x)

theorem tailSerial (n : Nat) : Serial (tailOrder n) ∧ ∀ x, inField (tailOrder n) x := by
  constructor
  · constructor
    · intro x
      unfold tailOrder
      omega
    · intro x y z
      unfold tailOrder
      omega
    · intro x y
      unfold tailOrder
      omega
  · intro x
    by_cases e : n ≤ x
    · exact Or.inl ⟨x+1,Or.inl ⟨e,Or.inr (Nat.lt_succ_self _)⟩⟩
    · exact Or.inr ⟨n,Or.inl ⟨Nat.le_refl _,Or.inl (Nat.lt_of_not_ge e)⟩⟩

theorem tailBound {n k : Nat} (m : Correlator (tailOrder n) (tailOrder k)) : k ≤ n := by
  have fixed : ∀ i, i < k → ∀ x, m.map x = i → x = i ∧ x < n := by
    intro i
    induction i using Nat.strongInductionOn with
    | _ i ih =>
      intro hi x hx
      have back : ∀ y, tailOrder n x y → y < i := by
        intro y xy
        have g := (m.respects x y).mp xy
        rw [hx] at g
        have lt : m.map y < i := by unfold tailOrder at g; omega
        have e := (ih _ lt (Nat.lt_trans lt hi) y rfl).1
        exact e.symm ▸ lt
      have nx : x < n := by
        apply Nat.lt_of_not_ge
        intro ne
        have b := back (x+i+1) (Or.inl ⟨ne,Or.inr (by omega)⟩)
        omega
      have a : x ≤ i := by
        apply Nat.le_of_not_gt
        intro t
        exact Nat.lt_irrefl _ (back i (Or.inr ⟨nx,t⟩))
      have b : i ≤ x := by
        apply Nat.le_of_not_gt
        intro t
        obtain ⟨y,hy⟩ := m.onto x
        have e := (ih _ t (Nat.lt_trans t hi) y hy).1
        subst y
        omega
      exact ⟨Nat.le_antisymm a b,nx⟩
  apply Nat.le_of_not_gt
  intro nz
  obtain ⟨x,hx⟩ := m.onto n
  obtain ⟨e,h⟩ := fixed n nz x hx
  omega

theorem infinitelyMany (n k : Nat) :
    structureOf (tailOrder n) = structureOf (tailOrder k) ↔ n = k := by
  rw [fullComparison (tailSerial n).2 (tailSerial k).2,relationNumberIff]
  constructor
  · rintro ⟨m⟩
    exact Nat.le_antisymm (tailBound m.reverse) (tailBound m)
  · rintro rfl
    exact ⟨⟨id,fun h => h,fun x => ⟨x,rfl⟩,fun _ _ => Iff.rfl⟩⟩

/- 第19段，第 57–58 页。以不同标签实现互不相交。A、B 分别取原序的实际
   关系域（必要时先用 onField）。以 t 指示要不要补入所有左项到右项的边。 -/
def join (t : Prop) (P : A → A → Prop) (Q : B → B → Prop) :
    Sum A B → Sum A B → Prop
  | .inl x, .inl y => P x y
  | .inr x, .inr y => Q x y
  | .inl _, .inr _ => t
  | .inr _, .inl _ => False

theorem orderedSum (p : Serial P) (q : Serial Q) : Serial (join True P Q) := by
  constructor
  · rintro (x | y)
    · exact p.diverse x
    · exact q.diverse y
  · rintro (x|x) (y|y) (z|z) h g <;> simp only [join] at *
    all_goals first | exact p.trans h g | exact q.trans h g | exact True.intro |
      exact False.elim h | exact False.elim g
  · rintro (x|x) (y|y) ne
    · exact p.connected x y (fun e => ne (congrArg _ e))
    · exact Or.inl True.intro
    · exact Or.inr True.intro
    · exact q.connected x y (fun e => ne (congrArg _ e))

theorem bareUnion (P : A → A → Prop) (Q : B → B → Prop) (a : A) (b : B) :
    ¬ Serial (join False P Q) :=
  fun s => (s.connected (.inl a) (.inr b) (by intro e; cases e)).elim id id

def mappedJoin {D : Type w2} {U : C → C → Prop} {V : D → D → Prop}
    (f : Correlator P U) (g : Correlator Q V) :
    Correlator (join True P Q) (join True U V) where
  map
    | .inl x => .inl (f.map x)
    | .inr y => .inr (g.map y)
  inj := by
    rintro (x|x) (y|y) e
    · exact congrArg Sum.inl (f.inj (Sum.inl.inj e))
    · cases e
    · cases e
    · exact congrArg Sum.inr (g.inj (Sum.inr.inj e))
  onto := by
    rintro (x|y)
    · obtain ⟨a,rfl⟩ := f.onto x
      exact ⟨.inl a,rfl⟩
    · obtain ⟨b,rfl⟩ := g.onto y
      exact ⟨.inr b,rfl⟩
  respects := by
    rintro (x|x) (y|y)
    · exact f.respects x y
    · exact Iff.rfl
    · exact Iff.rfl
    · exact g.respects x y

theorem sumOfNumbers {U : A → A → Prop} {V : B → B → Prop}
    (f : relationNumber P = relationNumber U) (g : relationNumber Q = relationNumber V) :
    relationNumber (join True P Q) = relationNumber (join True U V) := by
  obtain ⟨m⟩ := (relationNumberIff _ _).mp f
  obtain ⟨t⟩ := (relationNumberIff _ _).mp g
  exact (relationNumberIff _ _).mpr ⟨mappedJoin m t⟩

theorem orderMatters :
    relationNumber (join True usual (rev usual)) ≠
      relationNumber (join True (rev usual) usual) := by
  intro e
  obtain ⟨m⟩ := (relationNumberIff _ _).mp e
  have least : ∀ x, ¬ join True usual (rev usual) x (.inl 0) := by
    rintro (x|x)
    · exact Nat.not_lt_zero _
    · exact id
  have prior : ∀ z, ∃ w, join True (rev usual) usual w z := by
    rintro (z|z)
    · exact ⟨.inl (z+1),Nat.lt_succ_self _⟩
    · exact ⟨.inl 0,True.intro⟩
  obtain ⟨w,h⟩ := prior (m.map (.inl 0))
  obtain ⟨x,rfl⟩ := m.onto w
  exact least x ((m.respects _ _).mpr h)

/- 第20–22段及第 58 页脚注，第 58–59 页。按第四章的参数次序，把 xB(y,z)
   写成 U y x z。原段没有重写 one-one，这里沿用本章二元情形的一一要求，
   将两类型取为已选定的点域，不扩大到椭圆几何。 -/
structure BetweenMap (U : A → A → A → Prop) (V : B → B → B → Prop) where
  point : A → B
  inj : ∀ {x y}, point x = point y → x = y
  onto : ∀ y, ∃ x, point x = y
  agrees : ∀ a x b, U a x b ↔ V (point a) (point x) (point b)

variable {U : A → A → A → Prop} {V : B → B → B → Prop}

theorem zoneImage (f : BetweenMap U V) (a b x : A) (i : Nat) :
    Zone U a b x i ↔ Zone V (f.point a) (f.point b) (f.point x) i := by
  constructor
  · intro h
    cases h with
    | west h => exact .west ((f.agrees _ _ _).mp h)
    | atA h => exact .atA (congrArg _ h)
    | middle h => exact .middle ((f.agrees _ _ _).mp h)
    | atB h => exact .atB (congrArg _ h)
    | east h => exact .east ((f.agrees _ _ _).mp h)
  · intro h
    cases h with
    | west h => exact .west ((f.agrees _ _ _).mpr h)
    | atA h => exact .atA (f.inj h)
    | middle h => exact .middle ((f.agrees _ _ _).mpr h)
    | atB h => exact .atB (f.inj h)
    | east h => exact .east ((f.agrees _ _ _).mpr h)

theorem lineImage (f : BetweenMap U V) (a b x : A) :
    line U a b x ↔ line V (f.point a) (f.point b) (f.point x) :=
  ⟨fun ⟨i,h⟩ => ⟨i,(zoneImage f _ _ _ i).mp h⟩,
    fun ⟨i,h⟩ => ⟨i,(zoneImage f _ _ _ i).mpr h⟩⟩

theorem localImage (f : BetweenMap U V) (a b x y : A) (i : Nat) :
    localLeft U a b i x y ↔ localLeft V (f.point a) (f.point b) i (f.point x) (f.point y) := by
  match i with
  | 0 => exact f.agrees x y a
  | 2 => exact f.agrees x y b
  | 4 => exact f.agrees b x y
  | 1 | 3 | _+5 => exact Iff.rfl

def lineMap (f : BetweenMap U V) (a b : A) :
    Correlator (leftOf U a b) (leftOf V (f.point a) (f.point b)) where
  map x := ⟨f.point x.val,(lineImage f _ _ _).mp x.property⟩
  inj h := subEquality (f.inj (congrArg Subtype.val h))
  onto := by
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := f.onto y
    exact ⟨⟨x,(lineImage f _ _ _).mpr hy⟩,rfl⟩
  respects := by
    intro x y
    constructor
    · rintro ⟨i,j,l,r,k⟩
      refine ⟨i,j,(zoneImage f _ _ _ _).mp l,(zoneImage f _ _ _ _).mp r,?_⟩
      exact k.imp id (fun t => ⟨t.1,(localImage f _ _ _ _ i).mp t.2⟩)
    · rintro ⟨i,j,l,r,k⟩
      refine ⟨i,j,(zoneImage f _ _ _ _).mpr l,(zoneImage f _ _ _ _).mpr r,?_⟩
      exact k.imp id (fun t => ⟨t.1,(localImage f _ _ _ _ i).mpr t.2⟩)

theorem lineTransfer (f : BetweenMap U V) (h : SixLaws U) {a b : A} (ne : a ≠ b) :
    Serial (leftOf V (f.point a) (f.point b)) :=
  (lineMap f a b).transfer (lineSerial h ne)

/- 第23–24段。父亲例中先后位次有别。只刻画外延相同，不涉及概念同一。 -/
def couples (P : A → A → Prop) (e : A × A) := P e.1 e.2

theorem sameExtension (P R : A → A → Prop) :
    couples P = couples R ↔ ∀ x y, P x y ↔ R x y := by
  constructor
  · exact fun e x y => Iff.of_eq (congrFun e (x,y))
  · intro h
    funext t
    exact propext (h _ _)

/- 第25–27段，第 60–61 页。a 到 e 编作 0 到 4。图2印出的七条箭头
   与正文次序一致。新增 0→4 之后，0 指向每个异点，旧图没有这样的点。 -/
def seven (x y : Fin 5) :=
  (x = 0 ∧ (y = 1 ∨ y = 2 ∨ y = 3)) ∨ (x = 1 ∧ y = 2) ∨
    (x = 2 ∧ y = 4) ∨ (x = 3 ∧ (y = 2 ∨ y = 4))

def eight (x y : Fin 5) := seven x y ∨ (x = 0 ∧ y = 4)

theorem sameEnds :
    dom seven = dom eight ∧ dom (rev seven) = dom (rev eight) ∧
    (∀ x, inField seven x) ∧ (∀ x, inField eight x) := by
  have d : ∀ x, dom seven x ↔ dom eight x := by
    intro x
    refine ⟨fun ⟨y,h⟩ => ⟨y,Or.inl h⟩,?_⟩
    rintro ⟨y,h|⟨rfl,_⟩⟩
    · exact ⟨y,h⟩
    · exact ⟨1,by unfold seven; decide⟩
  have r : ∀ x, dom (rev seven) x ↔ dom (rev eight) x := by
    intro x
    refine ⟨fun ⟨y,h⟩ => ⟨y,Or.inl h⟩,?_⟩
    rintro ⟨y,h|⟨_,rfl⟩⟩
    · exact ⟨y,h⟩
    · exact ⟨2,by unfold rev seven; decide⟩
  have f : ∀ x, inField seven x := by
    have sides : ∀ x, seven x 1 ∨ seven 0 x ∨ seven 2 x := by unfold seven; decide
    intro x
    rcases sides x with a|a|a
    · exact Or.inl ⟨1,a⟩
    · exact Or.inr ⟨0,a⟩
    · exact Or.inr ⟨2,a⟩
  exact ⟨funext (fun x => propext (d x)),funext (fun x => propext (r x)),f,
    fun x => (f x).imp (d x).mp (r x).mp⟩

theorem arrowsOneWay :
    Matches (inField seven) (inField eight) Eq ∧
    Preserves seven eight Eq ∧ ¬ Preserves eight seven Eq := by
  obtain ⟨_,_,f,g⟩ := sameEnds
  refine ⟨⟨⟨fun _ _ _ e h => e.trans h.symm,fun _ _ _ e h => e.symm.trans h⟩,
    fun x => iff_of_true ⟨_,rfl⟩ (f x),fun y => iff_of_true ⟨_,rfl⟩ (g y)⟩,?_,?_⟩
  · rintro x y _ _ rfl rfl h
    exact Or.inl h
  · intro b
    have h : seven 0 4 := b rfl rfl (Or.inr ⟨rfl,rfl⟩)
    exact (by unfold seven; decide : ¬ seven 0 4) h

theorem figureTwo :
    structureOf seven ≠ structureOf eight ∧ ¬ Like seven eight := by
  have no : ¬ ∃ x, ∀ y, x ≠ y → seven x y := by
    have t : ∀ x, ¬ ∀ y, x ≠ y → seven x y := by unfold seven; decide
    exact fun ⟨x,h⟩ => t x h
  have all : ∀ y, (0 : Fin 5) ≠ y → eight 0 y := by unfold eight seven; decide
  have diff : structureOf seven ≠ structureOf eight := by
    intro h
    obtain ⟨m⟩ := (relationNumberIff _ _).mp
      ((fullComparison sameEnds.2.2.1 sameEnds.2.2.2).mp h)
    obtain ⟨x,hx⟩ := m.onto 0
    refine no ⟨x,?_⟩
    intro y ne
    apply (m.respects _ _).mpr
    rw [hx]
    exact all _ (fun e => ne (m.inj (hx.trans e)))
  exact ⟨diff,fun h => diff ((fieldNumber _ _).mpr h)⟩

/- 第6段逆域条件仍须保留。若它也删掉，空 S 能让空关系与一条
   自环通过其余所有检验。 -/
theorem uncoveredLoop :
    ∃ P Q S : Unit → Unit → Prop,
      Pairing S ∧ (∀ x, dom S x ↔ inField P x) ∧
      P = product S (product Q (rev S)) ∧ ¬ Like P Q := by
  let F : Unit → Unit → Prop := fun _ _ => False
  let T : Unit → Unit → Prop := fun _ _ => True
  refine ⟨F,T,F,?_,?_,?_,?_⟩
  · exact ⟨fun _ _ _ h => False.elim h,fun _ _ _ h => False.elim h⟩
  · simp [dom,inField,F]
  · funext x y
    simp [F,product]
  · rintro ⟨S,h⟩
    obtain ⟨x,xz⟩ := (h.2.1 ()).mpr (Or.inl ⟨(),True.intro⟩)
    exact (figureOne.mp h).2.2 xz xz True.intro

/- 第19段。和式改括号时只重贴三组标签，保留所有组内与组间关系。 -/
def regroup : Sum (Sum A B) C → Sum A (Sum B C)
  | .inl (.inl x) => .inl x
  | .inl (.inr y) => .inr (.inl y)
  | .inr z => .inr (.inr z)

theorem sumAssociative (P : A → A → Prop) (Q : B → B → Prop) (R : C → C → Prop) :
    Nonempty (Correlator (join True (join True P Q) R) (join True P (join True Q R))) := by
  refine ⟨⟨regroup,?_,?_,?_⟩⟩
  · rintro ((x|x)|x) ((y|y)|y) e <;> simp [regroup] at *
    all_goals exact e
  · rintro (x|(y|z))
    · exact ⟨.inl (.inl x),rfl⟩
    · exact ⟨.inl (.inr y),rfl⟩
    · exact ⟨.inr z,rfl⟩
  · rintro ((x|x)|x) ((y|y)|y) <;> exact Iff.rfl

/- 第27段。若可共用一幅图，将一边的配图与另一边的反向配图复合；
   反过来可取第二个关系本身作图。 -/
theorem commonMap (P : A → A → Prop) (Q : B → B → Prop) :
    Like P Q ↔ ∃ R : B → B → Prop, Like P R ∧ Like Q R := by
  constructor
  · exact fun h => ⟨Q,h,(fieldNumber Q Q).mp rfl⟩
  · rintro ⟨_,h,k⟩
    obtain ⟨f⟩ := fieldBridge.mp h
    obtain ⟨g⟩ := fieldBridge.mp k
    exact fieldBridge.mpr ⟨f.compose g.reverse⟩

/- 第28段。将差异相应解作异项仍异，甚至另加原有箭头全部保留，
   仍会改变一个只用二元关系和同一写成的无名对象断言。 -/
def universalSource : SentencePart :=
  .neg (.every (.neg (.every (.neg (.both (.neg (.same 1 0)) (.neg (.edge 1 0)))))))

/-- VI, pp. 60–61. The diagram and the addition of ae are Russell’s. We express the change
without naming any point. The formula uses equality, one binary relation, negation,
conjunction and universal quantification. -/
theorem sourceInTheTwoMaps :
    (∀ (A : Type u) (P : A → A → Prop) (e : Nat → A), (readAs P e universalSource) ↔ (∃ (x : A), ∀
      (y : A), x ≠ y → (P x y))) ∧ (∀ (e : Nat → (Fin 5)), (Matches ((inField seven)) ((inField
      eight)) Eq) ∧ (Preserves seven eight Eq) ∧ ¬readAs seven e universalSource ∧ (readAs eight e
      universalSource)) := by
  have meaning : ∀ (A : Type u) (P : A → A → Prop) (e : Nat → A),
      readAs P e universalSource ↔ ∃ x, ∀ y, x ≠ y → P x y := by
    intro A P _e
    change (¬ ∀ x, ¬ ∀ y, ¬ (x ≠ y ∧ ¬ P x y)) ↔ _
    constructor
    · intro h
      apply Classical.byContradiction
      intro no
      exact h (fun x hx => no ⟨x,fun y ne =>
        Classical.byContradiction (fun n => hx y ⟨ne,n⟩)⟩)
    · rintro ⟨x,h⟩ no
      exact no x (fun y t => t.2 (h y t.1))
  refine ⟨meaning,?_⟩
  intro e
  refine ⟨arrowsOneWay.1,arrowsOneWay.2.1,?_,?_⟩
  · change ¬ (¬ ∀ x, ¬ ∀ y, ¬ (x ≠ y ∧ ¬ seven x y))
    have t : ∀ x, ¬ ∀ y, x ≠ y → seven x y := by unfold seven; decide
    intro bad
    apply bad
    intro x h
    exact t x (fun y ne => Classical.byContradiction (fun k => h y ⟨ne,k⟩))
  · change ¬ ∀ x, ¬ ∀ y, ¬ (x ≠ y ∧ ¬ eight x y)
    have h : ∀ y, (0 : Fin 5) ≠ y → eight 0 y := by unfold eight seven; decide
    exact fun no => no 0 (fun y t => t.2 (h y t.1))

/-- VI, pp. 53–55, 61–62. Russell argues on pp. 61–62 that the structural propositions known
of phenomena transfer to their objective counterparts. We take likeness as a premise, restrict
quantification to the two fields, and use the language of identity and one binary relation. -/
theorem translationOnFields :
    ∀ (A : Type u) (B : Type v) (P : A → A → Prop) (Q : B → B → Prop), (Like P Q) → (∃ (f :
      (Subtype ((inField P))) → (Subtype ((inField Q)))), (∀ (x y : (Subtype ((inField P)))), (f
      x) = (f y) → x = y) ∧ (∀ (y : (Subtype ((inField Q)))), ∃ (x : (Subtype ((inField P)))), (f
      x) = y) ∧ (∀ (p : SentencePart) (e : Nat → (Subtype ((inField P)))), (readAs ((onField P)) e
      p) ↔ (readAs ((onField Q)) (f ∘ e) p))) := by
  intro A B P Q h
  obtain ⟨m⟩ := fieldBridge.mp h
  exact ⟨m.map,fun _ _ e => m.inj e,m.onto,translation m⟩

end PhilosophyLean.Russell.Book.Likeness

/-!
§68 原页 79–80 注、§69 原页 80–81 及 §107 原页 117。原书把外延之义视作已知。
以下只检验给定解释在同一个对象域内能做什么。允许的二阶外延可以比数外延多，
但并无一条从“知道何谓外延”推出任意二阶外延都有原域对象的规则。
-/
namespace PhilosophyLean.Frege.Book.ExtensionTest
open PhilosophyLean.Frege PhilosophyLean.Russell.Book
universe u
variable {A : Type u}

/-- E a H 说 H 是对象 a 表示的外延的成员。要求每个数外延恰有一个代表。
无须假定每个外延都有代表，也未预设任意两个非数对象可用这组问题区分。 -/
def Represents (E : A → Bundle A) :=
  ∀ F : A → Prop, ∃ a, E a = numberExtension F ∧ ∀ b, E b = numberExtension F → b = a

/-- §107。若成员问句已有独立解释，它能把一般对象的混合等式确定到什么程度？ -/
theorem fixedReading (E : A → Bundle A) :
    Represents E ↔ ∃ C : Counting A A, ∀ F a,
      C.count F = a ↔ ∀ H, E a H ↔
        ∃ R, Correspondence.covers H F R ∧ Correspondence.uniqueBoth R := by
  constructor
  · intro rep
    let c := fun F => Classical.choose (rep F)
    have spec (F) : E (c F) = numberExtension F := (Classical.choose_spec (rep F)).1
    have exactAt (F a) : c F = a ↔ numberExtension F = E a :=
      ⟨fun h => (spec F).symm.trans (congrArg E h),
       fun h => ((Classical.choose_spec (rep F)).2 a h.symm).symm⟩
    refine ⟨⟨c,?_⟩,fun F a => (exactAt F a).trans (Other.mixedExtent F (E a))⟩
    intro F G
    rw [exactAt, spec]
    exact (extensionCounting A).criterion F G
  · rintro ⟨C,h⟩ F
    have test (a) : C.count F = a ↔ numberExtension F = E a :=
      (h F a).trans (Other.mixedExtent F (E a)).symm
    exact ⟨C.count F,((test _).mp rfl).symm,fun _ e => ((test _).mpr e.symm).symm⟩

/-- 反过来用计数值定义成员问句，便总能满足上述要求。此方向已用了同域计数。 -/
def fromCount (C : Counting A A) (a : A) : Bundle A := fun H => C.count H = a

theorem readBack (C : Counting A A) (F : A → Prop) (a : A) :
    fromCount C a = numberExtension F ↔ C.count F = a := by
  constructor
  · intro e
    exact (Iff.of_eq (congrFun e F)).mpr ((C.criterion F F).mp rfl)
  · rintro rfl
    exact funext fun H => propext (C.criterion H F)

theorem representable : (∃ E : A → Bundle A, Represents E) ↔ ObjectModel.EncodableNumbers A := by
  rw [← ObjectModel.exactCondition]
  constructor
  · rintro ⟨E,r⟩
    obtain ⟨C,_⟩ := (fixedReading E).mp r
    exact ⟨C⟩
  · rintro ⟨C⟩
    exact ⟨fromCount C,fun F =>
      ⟨C.count F,(readBack _ _ _).mpr rfl,fun _ h => ((readBack _ _ _).mp h).symm⟩⟩

/-- §§68, 107, pp. 79–80, 117. In the reverse construction a plays the role of the common
number. Its identity is fixed by any one concept in the family. -/
theorem membersOfACountedFamily :
    ∀ (A : Type u) (C : (Counting A A)) (a : A) (F : A → Prop), (fromCount C a F) → (∀ (H : A →
      Prop), (fromCount C a H) ↔ (Equinumerous H F)) := by
  intro A C a F h H
  exact Iff.of_eq (congrFun ((readBack C F a).mpr h) H)

/-- §68, p. 80, §107, p. 117. Each candidate F can be checked against the same criterion. This
spells out the condition for the given object to be among the values of this count. -/
theorem extensionsFromTheCount :
    ∀ (A : Type u) (C : (Counting A A)) (a : A), (∃ (F : A → Prop), (fromCount C a) =
      (numberExtension F)) ↔ (∃ (F : A → Prop), (Counting.count C F) = a) := by
  intro A C a
  constructor
  · rintro ⟨F,h⟩
    exact ⟨F,(readBack C F a).mp h⟩
  · rintro ⟨F,h⟩
    exact ⟨F,(readBack C F a).mpr h⟩

/-- §§68, 107, pp. 79–80, 117. The existence qualification matters for objects to which no
concept is assigned. For an actual common member both equalities concern the very same count. -/
theorem aCommonConceptDeterminesTheNumber :
    ∀ (A : Type u) (C : (Counting A A)) (a b : A), (∃ (F : A → Prop), (fromCount C a F) ∧
      (fromCount C b F)) ↔ a = b ∧ (∃ (F : A → Prop), (Counting.count C F) = a) := by
  intro A C a b
  constructor
  · rintro ⟨F,h,k⟩
    exact ⟨Eq.trans (Eq.symm h) k,F,h⟩
  · rintro ⟨rfl,F,h⟩
    exact ⟨F,h,h⟩

/-- §§68–69, pp. 79–81, §107, p. 117. The representative is recovered by applying the count to
F. If a second object represents the same extension, both families contain F, which forces the
two objects to coincide. -/
theorem numberExtensionsHaveRepresentatives :
    ∀ (A : Type u) (C : (Counting A A)), (Represents ((fromCount C))) ∧ (∀ (F : A → Prop) (a : A),
      (fromCount C a) = (numberExtension F) ↔ (Counting.count C F) = a) := by
  intro A C
  refine ⟨fun F => ?_,readBack C⟩
  refine ⟨C.count F,(readBack C F _).mpr rfl,fun b hb => ?_⟩
  exact ((aCommonConceptDeterminesTheNumber A C b (C.count F)).mp
    ⟨F,(readBack C F b).mp hb,rfl⟩).1

/-- §§68–69, pp. 79–81. For the reverse implication choose a member F. Mutual equinumerosity
and closure identify all and only the concepts equinumerous with F. -/
theorem whichFamiliesAreNumbers :
    ∀ (A : Type u) (family : (A → Prop) → Prop), (∃ (F : A → Prop), family = (numberExtension F))
      ↔ (∃ (F : A → Prop), (family F)) ∧ (∀ (F G : A → Prop), (family F) → (family G) →
      (Equinumerous F G)) ∧ (∀ (F G : A → Prop), (family F) → (Equinumerous F G) → (family G)) := by
  intro A family
  let C := extensionCounting A
  constructor
  · rintro ⟨F,rfl⟩
    refine ⟨⟨F,(C.criterion F F).mp rfl⟩,?_,?_⟩
    · intro G H g h
      exact (C.criterion G H).mp (((C.criterion G F).mpr g).trans ((C.criterion H F).mpr h).symm)
    · intro G H g h
      exact (C.criterion H F).mp (((C.criterion G H).mpr h).symm.trans ((C.criterion G F).mpr g))
  · rintro ⟨⟨F,hF⟩,same,closed⟩
    refine ⟨F,funext fun G => propext ⟨fun h => same G F h hF,fun h => ?_⟩⟩
    exact closed F G hF ((C.criterion F G).mp ((C.criterion G F).mpr h).symm)

/-- §69, p. 81, using §§74–77, pp. 87–90. The union contains a concept with no instances and a
concept with one instance. Those two concepts are not equinumerous, violating the condition in
§69. -/
theorem extensionContainingZeroAndOne :
    ∀ (A : Type u) (a : A), let Z : A → Prop := fun (x : A) => x ≠ x; let U : A → Prop := fun (x :
      A) => x = a; let E : (A → Prop) → Prop := fun (H : A → Prop) => (numberExtension Z H) ∨
      (numberExtension U H); (∀ (H : A → Prop), (numberExtension Z H) → (E H)) ∧ (E U) ∧
      ¬numberExtension Z U ∧ ¬(∃ (F : A → Prop), E = (numberExtension F)) := by
  intro A a
  let Z := fun x : A => x ≠ x
  let U := fun x : A => x = a
  let C := extensionCounting A
  have z : Equinumerous Z Z := (C.criterion Z Z).mp rfl
  have u : Equinumerous U U := (C.criterion U U).mp rfl
  have ne : ¬ Equinumerous U Z := fun h => (C.zeroIff U).mp ((C.criterion U Z).mpr h) a rfl
  refine ⟨fun _ => Or.inl,Or.inr u,ne,?_⟩
  intro h
  exact ne (((whichFamiliesAreNumbers A _).mp h).2.1 U Z (Or.inr u) (Or.inl z))

/-- §69, pp. 80–81. The two directions of inclusion use the same result of §69. Containment
between number extensions entails equality. -/
theorem properExtentIsNotANumber :
    ∀ (A : Type u) (F : A → Prop) (E : (A → Prop) → Prop), ((∀ (H : A → Prop), (numberExtension F
      H) → (E H)) ∨ (∀ (H : A → Prop), (E H) → (numberExtension F H))) → E ≠ (numberExtension F) →
      ¬(∃ (G : A → Prop), E = (numberExtension G)) := by
  intro A F E inclusion different
  rintro ⟨G,rfl⟩
  apply different
  rcases inclusion with left|right
  · exact ((Measure.inclusionCollapses G F).mp left).symm
  · exact (Measure.inclusionCollapses F G).mp right

/-- §107, p. 117, using §§68–69, pp. 79–81. This expresses the negative mixed judgment by
giving a witness to disagreement. The implication from inequality to a distinguishing member
uses classical logic. -/
theorem unequalByMembership :
    ∀ (A : Type u) (E : A → (A → Prop) → Prop) (a : A) (F : A → Prop), (numberExtension F) ≠ (E a)
      ↔ (∃ (H : A → Prop), ((Equinumerous H F) ∧ ¬E a H) ∨ ((E a H) ∧ ¬Equinumerous H F)) := by
  intro A E a F
  constructor
  · intro diff
    apply Classical.byContradiction
    intro no
    apply diff
    funext H
    apply propext
    constructor
    · exact fun h => Classical.byContradiction fun k => no ⟨H,Or.inl ⟨h,k⟩⟩
    · exact fun h => Classical.byContradiction fun k => no ⟨H,Or.inr ⟨h,k⟩⟩
  · rintro ⟨H,h⟩ e
    have same := Iff.of_eq (congrFun e H)
    rcases h with ⟨l,r⟩|⟨l,r⟩
    · exact r (same.mp l)
    · exact r (same.mpr l)

end PhilosophyLean.Frege.Book.ExtensionTest

/-!
《算术基础》§91 原页 103–104 所引 Frege, Begriffsschrift, Halle 1879。
原件 SUB Göttingen, 8 PHIL II 845, PPN538957069，原页 55–88（馆藏 PDF 66–99）。
https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=97
式 133 见第 86 页，德文释语跨至第 87 页，87–88 页用表可逆查前件。
参校 Heck, A Note on the Major Results of Begriffsschrift, §2，
https://rkheck.frege.org/philosophy/pdf/notes/begriffsschrift.pdf#page=5 。

这里译写系列论的主要推断。字母、同一式两端及条件次序有时重排。
逐式的条件次序见下文 Original133.n。字母代入、记号与推演步骤见 notes/Replay.md。
-/
namespace PhilosophyLean.Frege.Book.Begriffsschrift
universe u
variable {A : Type u} {R : A → A → Prop} {x y z m : A} {P : A → Prop}

def First (R : A → A → Prop) (x : A) (P : A → Prop) := ∀ z, R x z → P z
def Unique (R : A → A → Prop) := ∀ x y z, R x y → R x z → y = z

/-- 以条件与否定书写析取。式 99 的特例为“若没有严格跟随，则相同”。 -/
def EitherOf (a b : Prop) := ¬ a → b
def Weak (R : A → A → Prop) (x y : A) := EitherOf (Follows R x y) (x = y)
def Comparable (R : A → A → Prop) (m t : A) :=
  EitherOf (Follows R t m) (Weak R m t)

theorem unpack (p q : Prop) : EitherOf p q ↔ p ∨ q := by
  constructor
  · intro h
    by_cases e : p
    · exact Or.inl e
    · exact Or.inr (h e)
  · exact fun h no => h.resolve_left no

theorem weakMeaning : Weak R x y ↔ Reach R x y :=
  (unpack _ _).trans (Or.comm)

theorem comparisonMeaning :
    Comparable R m y ↔ Follows R y m ∨ y = m ∨ Follows R m y := by
  unfold Comparable
  rw [unpack,weakMeaning,Reach,eq_comm (a := m)]

/-- 式 69–75，原页 55–60。遗传性的展开、实例化与反向收拢。 -/
theorem inheritance :
    Hereditary R P ↔ ∀ a, P a → First R a P :=
  ⟨fun h a ha b e => h a b ha e,fun h a b ha e => h a ha b e⟩

/-- 式 76–77，原页 60–62。先将跟随的定义实例化到指定性质。 -/
theorem line77 (p : Follows R x y) (step : Hereditary R P) (start : First R x P) :
    P y := p P start step

/-- 式 78–81，原页 63。遗传性与起点有 P 给出第一层的全称判断。 -/
theorem line81 (p : Follows R x y) (step : Hereditary R P) (base : P x) :
    P y := line77 p step (inheritance.mp step x base)

/-- Begriffsschrift §27, p. 64, (82), shortened derivation. Formula (82) inserts a condition a
that implies P at x. Formula (83) uses h at x in this position and substitutes the whole
conditional property. -/
theorem supplyTheInitialProperty82 :
    ∀ (A : Type u) (R : A → A → Prop) (x y : A) (P : A → Prop) (a : Prop), (a → (P x)) →
      (Hereditary R P) → a → (Follows R x y) → (P y) := by
  intro A R x y P a start step given after
  exact line81 after step (start given)

/-- 式 83，原页 65。起点有 h，按式 36 推出复合性质在起点成立。 -/
theorem line83 (h g : A → Prop)
    (step : Hereditary R (fun t => EitherOf (h t) (g t)))
    (p : Follows R x y) (hx : h x) : EitherOf (h y) (g y) :=
  supplyTheInitialProperty82 A R x y (fun t => EitherOf (h t) (g t)) (h x)
    (fun a no => False.elim (no a)) step hx p

/-- 式 85–88，原页 66–67。在定义内部多走一步，保留任意的 P 作参数。 -/
theorem line88 (e : R y z) (p : Follows R x y) (step : Hereditary R P)
    (first : First R x P) : P z := step y z (line77 p step first) e

/-- 式 89–91，原页 68–69。直接后项自动满足对第一层作出的要求。 -/
theorem line91 (e : R y z) : Follows R y z := fun _ first _ => first z e

theorem line92 (e : R y z) (same : x = y) : Follows R x z :=
  same.symm ▸ line91 e

/-- 式 93–96，原页 70–71。把式 88 对 P 普遍化，再按定义读成跟随。 -/
theorem line96 (e : R y z) (p : Follows R x y) : Follows R x z :=
  fun _ first step => line88 e p step first

/-- Begriffsschrift §29, pp. 72–73, (102), shortened derivation. Both cases of formula (102)
are used. If y already follows x, append a step by (96). Otherwise y coincides with x and (92)
applies. -/
theorem stepInside102 :
    ∀ (A : Type u) (R : A → A → Prop) (x y z : A), (Weak R x y) → (R y z) → (Follows R x z) := by
  intro A R x y z member step
  by_cases p : Follows R x y
  · exact line96 step p
  · exact line92 step (member p)

/-- Begriffsschrift §30, p. 73, (105), shortened derivation. This contracts the left side of
formula (99). Symmetry of identity is needed here only because the short proof writes the
identity in reverse order. -/
theorem foldWeak105 :
    ∀ (A : Type u) (R : A → A → Prop) (x z : A), (¬Follows R x z → z = x) → (Weak R x z) := by
  intro A R x z recover denied
  exact (recover denied).symm

/-- Begriffsschrift §30, pp. 73–74, (106)–(107), shortened derivation. Use the implication in
(106) by applying (105) to the consequence that follows on denying a given strict follower.
Formula (107) still has the entire inference to strict following as an antecedent. -/
theorem changeConclusion107 :
    ∀ (A : Type u) (R : A → A → Prop) (x y z : A), ((Weak R x y) → (R y z) → (Follows R x z)) →
      (Weak R x y) → (R y z) → (Weak R x z) := by
  intro A R x y z strict member step
  have h := strict member step
  exact foldWeak105 A R x z (fun no => False.elim (no h))

theorem line108 (e : R y z) (w : Weak R x y) : Weak R x z :=
  changeConclusion107 A R x y z (stepInside102 A R x y z) w e

/-- 式 109，原页 74。含起点的系列本身是可代入的遗传性质。 -/
theorem line109 (R : A → A → Prop) (m : A) : Hereditary R (Weak R m) :=
  inheritance.mpr fun _ w _ e => line108 e w

/-- Begriffsschrift §30, p. 75, (110), shortened derivation. Formula (109) gives the
hereditary property. Apply (77) at m with the first layer based at y. In (124), single-
valuedness will supply that first layer. -/
theorem transferMembership110 :
    ∀ (A : Type u) (R : A → A → Prop) (x y m : A), (First R y ((Weak R x))) → (Follows R y m) →
      (Weak R x m) := by
  intro A R x y m first after
  exact line77 after (line109 R x) first

/-- Begriffsschrift §30, p. 75, (111), shortened derivation. On p. 75 Frege applies (25) to
(108) to obtain (111). In the shorter proof the membership statement already available from
(108) receives an extra antecedent by (1). -/
theorem compareFromMembership111 :
    ∀ (A : Type u) (R : A → A → Prop) (x z m : A), (Weak R m x) → (R x z) → ¬Follows R z m → (Weak
      R m z) := by
  intro A R x z m member step _
  exact line108 step member

theorem line112 (h : x = y) : Weak R x y := fun _ => h
/-- Begriffsschrift §30, p. 76, (113), shortened derivation. Here the antecedent later
supplied by (104) is retained as a whole. Use (112) to turn its identity conclusion into the
required membership. -/
theorem reversedMembership113 :
    ∀ (A : Type u) (R : A → A → Prop) (z m : A), ((Weak R z m) → ¬Follows R z m → z = m) → (Weak R
      z m) → ¬Follows R z m → (Weak R m z) := by
  intro A R z m getEq member denied
  exact line112 (getEq member denied).symm

/-- 式 114，原页 76–77。已知 m 在以 z 为首的系列中。若不严格在 z 之后，
用同一的对称性把两端倒转。 -/
theorem line114 (h : Weak R z m) : Comparable R m z :=
  reversedMembership113 A R z m (fun w no => w no) h

/-- 式 115–120，原页 77–78。eindeutig 限制两个可能的输出，无存在要求。 -/
theorem line120 (u : Unique R) (e : R x z) (a : R x y) : z = y :=
  u x z y e a

theorem line122 (u : Unique R) (e : R x z) : First R x (Weak R z) :=
  fun _ a => line112 (line120 u e a)

/-- 式 123–124，原页 79–80。式 122 给出第一层，用 110 传至 m。 -/
theorem line124 (e : R x z) (u : Unique R) (p : Follows R x m) : Weak R z m :=
  transferMembership110 A R z x m (line122 u e) p

theorem line125 (e : R x z) (u : Unique R)
    (pass : Weak R z m → Comparable R m z) (p : Follows R x m) :
    Comparable R m z := pass (line124 e u p)

theorem line126 (e : R x z) (u : Unique R) (p : Follows R x m) :
    Comparable R m z := line125 e u line114 p

theorem line127 (e : R x z) (u : Unique R) (no : ¬ Follows R z m)
    (p : Follows R x m) : Weak R m z := line126 e u p no

/-- Begriffsschrift, p. 50, (51), cf. §31, p. 83, (128). The fourth premise is the form of
disjunction Frege uses in comparison. Formula (128) takes a to be single-valuedness. The
shorter proof uses a classical split on b. -/
theorem combineUnderA51 :
    ∀ (a b c d : Prop), (a → b → c) → (d → c) → a → (¬b → d) → c := by
  intro a b c d first second given other
  by_cases hb : b
  · exact first given hb
  · exact second (other hb)

/-- Begriffsschrift §31, p. 83, (128), shortened derivation. In formula (51) take b as m
following x, d as membership of x in the series beginning with m, and c as the conditional
from the direct step to comparison. Formula (127) supplies the first route. -/
theorem combineComparisons128 :
    ∀ (A : Type u) (R : A → A → Prop) (x z m : A), ((Weak R m x) → (R x z) → (Comparable R m z)) →
      (Unique R) → (Comparable R m x) → (R x z) → (Comparable R m z) := by
  intro A R x z m second
  exact combineUnderA51 (Unique R) (Follows R x m) (R x z → Comparable R m z) (Weak R m x)
    (fun u after step no => line127 step u no after) second

theorem line129 (e : R x z) (u : Unique R) (d : Comparable R m x) :
    Comparable R m z := combineComparisons128 A R x z m
      (compareFromMembership111 A R x z m) u d e

/-- Begriffsschrift §31, p. 84, (130), shortened derivation. Generalize the two argument
positions in formula (129). The initial implication is left for the application of (75) in the
next step. -/
theorem collectComparison130 :
    ∀ (A : Type u) (R : A → A → Prop) (m : A), ((∀ (x : A), (Comparable R m x) → (First R x
      ((Comparable R m)))) → (Hereditary R ((Comparable R m)))) → (Unique R) → (Hereditary R
      ((Comparable R m))) := by
  intro A R m collect single
  exact collect (fun _ given _ step => line129 step single given)

theorem line131 (u : Unique R) (m : A) : Hereditary R (Comparable R m) :=
  collectComparison130 A R m inheritance.mpr u

/-- Begriffsschrift §31, p. 86, (132), shortened derivation. Formula (131) supplies heredity.
Formula (132) retains the conditional that (83) supplies at the final step, with m following x
before y following x. -/
theorem insertHeredity132 :
    ∀ (A : Type u) (R : A → A → Prop) (x y m : A), ((Hereditary R ((Comparable R m))) → (Follows R
      x m) → (Follows R x y) → (Comparable R m y)) → (Unique R) → (Follows R x m) → (Follows R x
      y) → (Comparable R m y) := by
  intro A R x y m useStep single
  exact useStep (line131 single m)

theorem line133 (u : Unique R) (py : Follows R x y) (pm : Follows R x m) :
    Comparable R m y :=
  insertHeredity132 A R x y m
    (fun step a b => line83 (fun t => Follows R t m) (Weak R m) step b a) u pm py

theorem reading1884 (u : Unique R) (pm : Follows R x m) (py : Follows R x y) :
    Follows R y m ∨ y = m ∨ Follows R m y :=
  comparisonMeaning.mp (line133 u py pm)

/-- §§83–84, pp. 96–97, cf. §91, p. 103. Section 84 specifies the meaning of the equation with
infinity-one by two-way matching. The remaining two conjuncts record what the argument about
the number of finite numbers has already established. -/
theorem numberOfFiniteNumbers :
    ∀ (A : Type u) (C : (Counting A A)) (F : A → Prop), (Equinumerous F ((Counting.Finite C))) ↔
      (Counting.count C F) = (Counting.count C ((Counting.Finite C))) ∧ (Follows ((Counting.Next
      C)) ((Counting.count C F)) ((Counting.count C F))) ∧ ¬(Counting.Finite C ((Counting.count C
      F))) := by
  intro A C F
  constructor
  · intro pair
    have eq := (C.criterion _ _).mpr pair
    rw [eq]
    exact ⟨rfl, line91 (infiniteCount C).1, (infiniteCount C).2⟩
  · exact fun h => (C.criterion _ _).mp h.1

/-- Begriffsschrift §24, pp. 55–58, (69). The two letters in Frege’s example are ordered so
that the second person is a child of the first. This unpacks the abbreviation in (69) using
the example on p. 58. -/
theorem humanityIsHereditary :
    ∀ (A : Type u) (child : A → A → Prop) (human : A → Prop), (Hereditary child human) ↔ (∀ (m n :
      A), (human m) → (child m n) → (human n)) := by
  intro A child human
  rw [inheritance]
  exact ⟨fun h m n hm e => h m hm n e,fun h m hm n e => h m n hm e⟩

open PhilosophyLean.Frege.Book.Concepts
def takeBean (pile rest : A → Prop) : Prop := ∃ a, pile a ∧ rest = without pile a

/-- Begriffsschrift §27, p. 64, after (81). The clause ‘and nothing else’ on p. 64 requires
equality of the remainder with the collection obtained by removal. The order of the list
merely specifies a bean to be taken away. -/
theorem discardNamedBean :
    ∀ (A : Type u) (a : A) (xs : (List A)), ¬entries xs a → (takeBean ((entries ((List.cons a
      xs)))) ((entries xs))) := by
  intro A a xs fresh
  refine ⟨a,Or.inl rfl,?_⟩
  funext b
  apply propext
  constructor
  · intro h
    exact ⟨Or.inr h,fun e => fresh (e ▸ h)⟩
  · rintro ⟨same|h,diff⟩
    · exact False.elim (diff same)
    · exact h

/-- Begriffsschrift §§24, 26–27, pp. 58, 62, 64. Use the reading of the parent-child example
on p. 58 as the hereditary premise of formula (81). A relation can have more than one direct
result here, as the note on p. 62 illustrates. -/
theorem descentFromHumanParents :
    ∀ (A : Type u) (child : A → A → Prop) (human : A → Prop) (parent desc : A), (∀ (m n : A),
      (human m) → (child m n) → (human n)) → (human parent) → (Follows child parent desc) → (human
      desc) := by
  intro A child human parent desc children start after
  exact line81 after ((humanityIsHereditary A child human).mpr children) start

/-- Begriffsschrift §27, p. 64, after (81). This supplies the route presupposed by the
application on p. 64. Including the start allows the one-bean case at the base of the
induction. -/
theorem reachOneBean :
    ∀ (A : Type u) (a : A) (xs : (List A)), (once ((List.cons a xs))) → (∃ (b : A), (Reach
      takeBean ((entries ((List.cons a xs)))) (fun (t : A) => t = b))) := by
  intro A a xs
  induction xs generalizing a with
  | nil =>
    intro _
    refine ⟨a,Or.inl ?_⟩
    funext b
    exact propext ⟨fun h => h.elim id False.elim,Or.inl⟩
  | cons d tail ih =>
    intro once
    have start := edge (discardNamedBean A a (d :: tail) once.1)
    obtain ⟨b,reach⟩ := ih d once.2
    refine ⟨b,Or.inr ?_⟩
    rcases reach with equal|after
    · rw [← equal]
      exact start
    · exact followsTrans start after

/-- Begriffsschrift §27, p. 64, after (81). Frege explicitly questions the universal premise
because in some cases the predicate is indeterminate. The proof treats the application as
conditional. Listing the distinct beans lets us derive both endpoints without assuming a
numerical boundary for a heap. -/
theorem heapAfterRemovals :
    ∀ (A : Type u) (a : A) (xs : (List A)) (heap : (A → Prop) → Prop), (once ((List.cons a xs))) →
      (heap ((entries ((List.cons a xs))))) → (Hereditary takeBean heap) → (∃ (b : A), (heap (fun
      (t : A) => t = b))) ∧ (heap (fun (_ : A) => False)) := by
  intro A a xs heap distinct start pass
  obtain ⟨b,atOne⟩ := reachOneBean A a xs distinct
  have one := reachInduction atOne heap start pass
  have last : takeBean (fun t => t = b) (fun _ => False) := by
    refine ⟨b,rfl,?_⟩
    funext t
    exact propext ⟨False.elim,fun h => h.2 h.1⟩
  exact ⟨⟨b,one⟩,pass _ _ one last⟩

end PhilosophyLean.Frege.Book.Begriffsschrift

namespace PhilosophyLean.Russell.Book.Expansion
open PhilosophyLean.Frege PhilosophyLean.Frege.Book PhilosophyLean.Russell.Book.Kinds
universe u
variable {A : Type u}

/- VII 1–3，第 63–64 页。正数的值在前，变元在后。
   m 计添项的次数。每一步仅用第二、三章的类与抽项关系，不要求
   原类有限。若底域用尽，关系并不许诺还可添项。 -/
def forward : Nat → Bundle A → Bundle A → Prop
  | 0, x, y => IsNumber y ∧ x = y
  | m+1, x, y => ∃ z, forward m z y ∧ (extensionCounting A).Next z x

def backward (m : Nat) : Bundle A → Bundle A → Prop := rev (forward m)

theorem signedPairing (m : Nat) : Pairing (forward (A := A) m) := by
  induction m with
  | zero => exact ⟨fun _ _ _ p q => p.2.trans q.2.symm,fun _ _ _ p q => p.2.symm.trans q.2⟩
  | succ m ih =>
    constructor
    · rintro x x' y ⟨z,p,h⟩ ⟨w,q,k⟩
      cases ih.1 p q
      exact (extensionCounting A).nextUnique h k
    · rintro y y' x ⟨z,p,h⟩ ⟨w,q,k⟩
      cases (extensionCounting A).previousUnique h k
      exact ih.2 p q

theorem signedUnit {x y : Bundle A} :
    forward 1 x y ↔ (extensionCounting A).Next y x := by
  constructor
  · rintro ⟨_,⟨_,rfl⟩,h⟩
    exact h
  · intro h
    refine ⟨y,⟨?_,rfl⟩,h⟩
    obtain ⟨F,a,_,e,_⟩ := h
    exact ⟨without F a,e⟩

theorem signReversal (m : Nat) :
    Pairing (backward (A := A) m) ∧ rev (backward (A := A) m) = forward m :=
  ⟨⟨(signedPairing m).2,(signedPairing m).1⟩,rfl⟩

theorem finiteReading (m n x : Nat) (inf : Supply (fun _ : A => False)) :
    forward m (numeral A x) (numeral A n) ↔ x = n+m := by
  have rep (k : Nat) : IsNumber (numeral A k) := by
    obtain ⟨F,h,_⟩ := representFinite inf (numeralInductive A k)
    exact ⟨F,h⟩
  have step (k : Nat) : (extensionCounting A).Next (numeral A k) (numeral A (k+1)) := by
    obtain ⟨F,e⟩ := rep k
    obtain ⟨G,t⟩ := rep (k+1)
    rw [← e,← t]
    apply (incrementTest F G).mp
    rw [e]
    change numeral A (k+1) G
    rw [← t]
    exact (classTest G G).mpr rfl
  have computed (j : Nat) : forward j (numeral A (n+j)) (numeral A n) := by
    induction j with
    | zero => exact ⟨rep n,rfl⟩
    | succ j ih => exact ⟨_,ih,step (n+j)⟩
  constructor
  · intro h
    have e := (signedPairing m).1 h (computed m)
    have term (k) : (cardinalArithmetic inf).term k = numeral A k := by
      induction k with
      | zero => rfl
      | succ k ih => exact congrArg increment ih
    exact (cardinalArithmetic inf).termInj ((term x).trans (e.trans (term (n+m)).symm))
  · rintro rfl
    exact computed m

/- VII 4–8，第 64–65 页。原式 xn = ym，旧定义将因子交换为 nx = my。 -/
theorem converseRatio (m n : Nat) : rev (ratio m n) = ratio n m := by
  funext x y
  exact propext ⟨Eq.symm,Eq.symm⟩

theorem denominatorOne (m x y : Nat) : ratio m 1 x y ↔ x = m*y := by
  simp [ratio]

theorem copyOfInteger {m p : Nat} : ratio m 1 = ratio p 1 ↔ m = p := by
  constructor
  · intro e
    have h := (denominatorOne m m 1).mpr (by simp)
    rw [e] at h
    simpa using (denominatorOne _ _ _).mp h
  · rintro rfl
    rfl

theorem extremeRatios {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    ratio 0 n = (fun x _ => x = 0) ∧ ratio m 0 = (fun _ y => y = 0) := by
  constructor
  · funext x y
    apply propext
    simp [ratio]
    exact ⟨fun h => Nat.mul_left_cancel hn (h.trans (Nat.mul_zero n).symm),
      fun h => by rw [h,Nat.mul_zero]⟩
  · funext x y
    apply propext
    simp [ratio,eq_comm]
    exact ⟨fun h => Nat.mul_left_cancel hm (h.trans (Nat.mul_zero m).symm),
      fun h => by rw [h,Nat.mul_zero]⟩

theorem oneDirection {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    (OneMany (ratio 0 n) ∧ ¬ OneMany (rev (ratio 0 n))) ∧
    (OneMany (rev (ratio m 0)) ∧ ¬ OneMany (ratio m 0)) := by
  rw [(extremeRatios hm hn).1,(extremeRatios hm hn).2]
  exact ⟨⟨fun _ _ _ h k => h.trans k.symm,fun h => Nat.zero_ne_one
    (h (x:=0) (z:=1) (y:=0) rfl rfl)⟩,
    ⟨fun _ _ _ h k => h.trans k.symm,fun h => Nat.zero_ne_one
    (h (x:=0) (z:=1) (y:=0) rfl rfl)⟩⟩

theorem bothZero :
    (∀ x y, ratio 0 0 x y) ∧ ¬ OneMany (ratio 0 0) ∧ ¬ OneMany (rev (ratio 0 0)) := by
  have h : ∀ x y, ratio 0 0 x y := by simp [ratio]
  exact ⟨h,fun p => Nat.zero_ne_one (p (h 0 0) (h 1 0)),
    fun p => Nat.zero_ne_one (p (h 0 0) (h 0 1))⟩

theorem zeroExcluded {m n : Nat} : Pairing (ratio m n) ↔ 0 < m ∧ 0 < n := by
  constructor
  · intro h
    constructor
    · cases m with
      | zero => exact False.elim (Nat.zero_ne_one
          (h.2 (x:=0) (z:=1) (y:=0) (by simp [rev,ratio]) (by simp [rev,ratio])))
      | succ m => exact Nat.succ_pos m
    · cases n with
      | zero => exact False.elim (Nat.zero_ne_one
          (h.1 (x:=0) (z:=1) (y:=0) (by simp [ratio]) (by simp [ratio])))
      | succ n => exact Nat.succ_pos n
  · exact fun h => ratioOneOne h.1 h.2

/- VII 9，第 65–66 页。先排除 (0,0)。类中取出的代表并不唯一。
   比作为关系，因而须验证换代表不改变严格比较。 -/
def Valid (m n : Nat) := 0 < m ∨ 0 < n
variable {a b c d e f : Nat}

theorem crossTrans (v : Valid c d) (h : a*d = c*b) (k : c*f = e*d) : a*f = e*b := by
  rcases v with vc | vd
  · apply Nat.mul_left_cancel vc
    calc
      _ = a*(c*f) := by ac_rfl
      _ = a*(e*d) := by rw [k]
      _ = e*(a*d) := by ac_rfl
      _ = e*(c*b) := by rw [h]
      _ = _ := by ac_rfl
  · apply Nat.mul_left_cancel vd
    calc
      _ = (a*d)*f := by ac_rfl
      _ = (c*b)*f := by rw [h]
      _ = (c*f)*b := by ac_rfl
      _ = (e*d)*b := by rw [k]
      _ = _ := by ac_rfl

theorem sameRatio (v : Valid a b) (w : Valid c d) :
    ratio a b = ratio c d ↔ a*d = c*b := by
  constructor
  · intro eq
    have h : ratio a b a b := Nat.mul_comm _ _
    rw [eq] at h
    exact (Nat.mul_comm a d).trans h
  · intro eq
    funext x y
    apply propext
    unfold ratio
    rw [Nat.mul_comm b x,Nat.mul_comm d x]
    exact ⟨fun h => crossTrans v h eq,fun h => crossTrans w h eq.symm⟩

theorem positiveFactors (h : a*b < c*d) : 0 < c ∧ 0 < d := by
  cases c <;> cases d <;> simp_all <;> exact Nat.not_lt_zero _ h

theorem chainCross (h : a*d < c*b) (k : c*f < e*d) : a*f < e*b := by
  apply Nat.lt_of_mul_lt_mul_left (a:=d)
  calc
    _ = (a*d)*f := by ac_rfl
    _ ≤ (c*b)*f := Nat.mul_le_mul_right f (Nat.le_of_lt h)
    _ = (c*f)*b := by ac_rfl
    _ < (e*d)*b := Nat.mul_lt_mul_of_pos_right k (positiveFactors h).2
    _ = _ := by ac_rfl

theorem replaceRight (h : a*d < c*b) (k : c*f = e*d) (v : Valid e f) :
    a*f < e*b := by
  have pc := (positiveFactors h).1
  have pe : 0 < e := by
    rcases v with he | hf
    · exact he
    · exact (positiveFactors (a:=0) (b:=0) (c:=e) (d:=d)
        (by rw [← k]; exact Nat.mul_pos pc hf)).1
  apply Nat.lt_of_mul_lt_mul_left (a:=c)
  calc
    _ = a*(c*f) := by ac_rfl
    _ = a*(e*d) := by rw [k]
    _ = (a*d)*e := by ac_rfl
    _ < (c*b)*e := Nat.mul_lt_mul_of_pos_right h pe
    _ = _ := by ac_rfl

theorem replaceLeft (k : a*d = c*b) (v : Valid a b) (h : c*f < e*d) :
    a*f < e*b := by
  have t := replaceRight (a:=f) (b:=e) (c:=d) (d:=c) (e:=b) (f:=a)
    (by rw [Nat.mul_comm f,Nat.mul_comm d]; exact h)
    (by rw [Nat.mul_comm d,Nat.mul_comm b]; exact k) (Or.symm v)
  simpa [Nat.mul_comm] using t

structure RatioObject where
  line : Nat → Nat → Prop
  represented : ∃ m n, Valid m n ∧ line = ratio m n

def fraction (a b : Nat) (v : Valid a b) : RatioObject :=
  ⟨ratio a b,a,b,v,rfl⟩

theorem representatives (x : RatioObject) :
    ∃ m n, ∃ v : Valid m n, x = fraction m n v := by
  obtain ⟨s,m,n,v,rfl⟩ := x
  exact ⟨m,n,v,rfl⟩

theorem sameObject {v : Valid a b} {w : Valid c d} :
    fraction a b v = fraction c d w ↔ a*d = c*b := by
  constructor
  · intro h
    exact (sameRatio v w).mp (congrArg RatioObject.line h)
  · intro h
    have eq := (sameRatio v w).mpr h
    have ext {x y : RatioObject} (t : x.line = y.line) : x = y := by
      cases x
      cases y
      cases t
      rfl
    exact ext eq

def precedes (x y : RatioObject) :=
  ∃ m n p q, x.line m n ∧ y.line p q ∧ m*q < p*n

theorem compareFractions {v : Valid a b} {w : Valid c d} :
    precedes (fraction a b v) (fraction c d w) ↔ a*d < c*b := by
  constructor
  · rintro ⟨m,n,p,q,h,k,l⟩
    have e1 : a*n = m*b := Eq.trans (Eq.symm (show b*m = a*n from h)) (Nat.mul_comm _ _)
    have e2 : p*d = c*q := Eq.trans (Nat.mul_comm _ _) k
    exact replaceLeft e1 v (replaceRight l e2 w)
  · exact fun h => ⟨a,b,c,d,Nat.mul_comm _ _,Nat.mul_comm _ _,h⟩

theorem serialFractions : Serial precedes := by
  constructor
  · intro x
    obtain ⟨a,b,v,rfl⟩ := representatives x
    exact fun h => Nat.lt_irrefl _ (compareFractions.mp h)
  · intro x y z h k
    obtain ⟨a,b,v,rfl⟩ := representatives x
    obtain ⟨c,d,w,rfl⟩ := representatives y
    obtain ⟨e,f,t,rfl⟩ := representatives z
    exact compareFractions.mpr (chainCross (compareFractions.mp h) (compareFractions.mp k))
  · intro x y h
    obtain ⟨a,b,v,rfl⟩ := representatives x
    obtain ⟨c,d,w,rfl⟩ := representatives y
    exact (Nat.lt_or_gt_of_ne (fun e => h (sameObject.mpr e))).imp
      compareFractions.mpr compareFractions.mpr

def bottom : RatioObject := fraction 0 1 (Or.inr (by decide))
def top : RatioObject := fraction 1 0 (Or.inl (by decide))

theorem extremes (x : RatioObject) :
    (x = bottom ∨ precedes bottom x) ∧ (x = top ∨ precedes x top) := by
  obtain ⟨m,n,v,rfl⟩ := representatives x
  unfold bottom top
  rw [sameObject,compareFractions,sameObject,compareFractions]
  simp
  omega

theorem mediant (h : a*d < c*b) :
    a*(b+d) < (a+c)*b ∧ (a+c)*d < c*(b+d) := by
  simp only [Nat.add_mul,Nat.mul_add]
  exact ⟨Nat.add_lt_add_left h _,Nat.add_lt_add_right h _⟩

theorem compact (x y : RatioObject) (h : precedes x y) :
    ∃ z, precedes x z ∧ precedes z y := by
  obtain ⟨a,b,v,rfl⟩ := representatives x
  obtain ⟨c,d,w,rfl⟩ := representatives y
  have i := compareFractions.mp h
  have p := (positiveFactors i).1
  exact ⟨fraction (a+c) (b+d) (Or.inl (by omega)),
    compareFractions.mpr (mediant i).1,compareFractions.mpr (mediant i).2⟩

theorem noEndpoints (pa : 0 < a) (pb : 0 < b) :
    precedes (fraction a (2*b) (Or.inl pa)) (fraction a b (Or.inl pa)) ∧
    precedes (fraction a b (Or.inl pa)) (fraction (2*a) b (Or.inr pb)) := by
  rw [compareFractions,compareFractions]
  exact ⟨Nat.mul_lt_mul_of_pos_left (by omega) pa,Nat.mul_lt_mul_of_pos_right (by omega) pb⟩

/- VII 9–10，注16。每次在前一项与右端间取一个中项。
   这是在已给出 Nat 的元理论中展示的单射，非从有限对象域推出无穷。 -/
theorem insideInfinite {x y : RatioObject} (h : precedes x y) :
    ∃ g : Nat → RatioObject, (∀ i, precedes x (g i) ∧ precedes (g i) y) ∧
      ∀ i j, g i = g j → i = j := by
  let I := {z // precedes z y}
  have step (z : I) : ∃ w : I, precedes z.val w.val := by
    obtain ⟨w,l,r⟩ := compact _ _ z.property
    exact ⟨⟨w,r⟩,l⟩
  let seq : Nat → I := Nat.rec ⟨x,h⟩ (fun _ z => Classical.choose (step z))
  have inc (k) : precedes (seq k).val (seq (k+1)).val := Classical.choose_spec (step (seq k))
  have mono (i j : Nat) (lt : i < j) : precedes (seq i).val (seq j).val := by
    induction j with
    | zero => exact False.elim (Nat.not_lt_zero _ lt)
    | succ j ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l|rfl
      · exact serialFractions.trans (ih l) (inc j)
      · exact inc i
  refine ⟨fun i => (seq (i+1)).val,fun i => ⟨mono 0 (i+1) (Nat.succ_pos _),(seq (i+1)).property⟩,?_⟩
  intro i j eq
  change (seq (i+1)).val = (seq (j+1)).val at eq
  rcases Nat.lt_trichotomy i j with lt|e|gt
  · exact False.elim (serialFractions.diverse _ (eq ▸ mono _ _ (Nat.succ_lt_succ lt)))
  · exact e
  · exact False.elim (serialFractions.diverse _ (eq ▸ mono _ _ (Nat.succ_lt_succ gt)))

/- VII 12。偶性先给换位后的下一候选 n/p，再给同时折半的候选 p/q。
   对分母作强归纳，无须预设最简项存在。 -/
theorem evenSquare (h : a*a = 2*b) : ∃ p, a = 2*p := by
  have e := Nat.mul_mod a a 2
  rw [h,Nat.mul_mod_right] at e
  have h0 : a%2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one a with l | r
    · exact l
    · rw [r] at e
      contradiction
  exact ⟨a/2,by omega⟩

theorem halfStep (h : a*a = 2*(b*b)) : ∃ p, a = 2*p ∧ b*b = 2*(p*p) := by
  obtain ⟨p,rfl⟩ := evenSquare h
  exact ⟨p,rfl,Nat.mul_left_cancel (by decide : 0 < 2)
    (h.symm.trans (by ac_rfl))⟩

theorem bothEven (h : a*a = 2*(b*b)) :
    ∃ p q, a = 2*p ∧ b = 2*q ∧ p*p = 2*(q*q) := by
  obtain ⟨p,ha,k⟩ := halfStep h
  obtain ⟨q,hb,l⟩ := halfStep k
  exact ⟨p,q,ha,hb,l⟩

theorem noRoot (pb : 0 < b) : a*a ≠ 2*(b*b) := by
  induction b using Nat.strongInductionOn generalizing a with
  | ind b ih =>
    intro h
    obtain ⟨p,q,_,rfl,t⟩ := bothEven h
    exact ih q (by omega) (by omega) t

/- VII 14–15。补出有理运算：T(m,n)=(m+2n,m+n)。
   一次 T 交换平方误差的正负且保留误差分子。两次 T 留在原侧。 -/
theorem flipError (m n : Nat) :
    (m+2*n)*(m+2*n)+m*m = 2*((m+n)*(m+n))+2*(n*n) := by
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm n m, Nat.mul_left_comm m 2, Nat.mul_left_comm n 2]
  omega

theorem improve (m n : Nat) :
    let t := m+2*n+2*(m+n)
    let s := m+2*n+(m+n)
    (t*t + 2*(n*n) = 2*(s*s) + m*m) ∧
      (m*s < t*n ↔ m*m < 2*(n*n)) ∧ (t*n < m*s ↔ 2*(n*n) < m*m) := by
  have h := flipError m n
  have k := flipError (m+2*n) (m+n)
  constructor
  · dsimp
    omega
  · dsimp
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm n m, Nat.mul_left_comm m 2, Nat.mul_left_comm n 2]
    omega

/- VII 15–16、31–43。按第43段的回限，在实数的定义里删去零与无穷。
   Pos 是一种写法，Point 才是所写的同一个比。 -/
structure Pos where
  m : Nat
  n : Nat
  pm : 0 < m
  pn : 0 < n

def asRatio (p : Pos) := fraction p.m p.n (Or.inl p.pm)
abbrev Point := {r : RatioObject // ∃ p : Pos, r = asRatio p}
def atRatio (p : Pos) : Point := ⟨asRatio p,p,rfl⟩
def lt (x y : Point) := precedes x.val y.val

theorem writePoint (x : Point) : ∃ p : Pos, x = atRatio p := by
  obtain ⟨p,h⟩ := x.property
  exact ⟨p,Subtype.eq h⟩

theorem pointEq {p q : Pos} : atRatio p = atRatio q ↔ p.m*q.n = q.m*p.n :=
  ⟨fun h => (sameObject (v:=Or.inl p.pm) (w:=Or.inl q.pm)).mp (congrArg Subtype.val h),
   fun h => Subtype.eq ((sameObject (v:=Or.inl p.pm) (w:=Or.inl q.pm)).mpr h)⟩

theorem pointLt {p q : Pos} : lt (atRatio p) (atRatio q) ↔ p.m*q.n < q.m*p.n :=
  compareFractions (v:=Or.inl p.pm) (w:=Or.inl q.pm)

theorem pointSerial : Serial lt :=
  ⟨fun _ => serialFractions.diverse _,fun h k => serialFractions.trans h k,
    fun x y ne => serialFractions.connected x.val y.val (fun e => ne (Subtype.eq e))⟩

theorem pointDense {x y : Point} (h : lt x y) : ∃ z, lt x z ∧ lt z y := by
  obtain ⟨p,rfl⟩ := writePoint x
  obtain ⟨q,rfl⟩ := writePoint y
  have i := mediant (pointLt.mp h)
  exact ⟨atRatio ⟨p.m+q.m,p.n+q.n,Nat.add_pos_left p.pm _,Nat.add_pos_left p.pn _⟩,
    pointLt.mpr i.1,pointLt.mpr i.2⟩

theorem pointOpen (x : Point) : (∃ y, lt y x) ∧ ∃ y, lt x y := by
  obtain ⟨p,rfl⟩ := writePoint x
  have h := noEndpoints p.pm p.pn
  exact ⟨⟨atRatio ⟨p.m,2*p.n,p.pm,Nat.mul_pos (by decide) p.pn⟩,h.1⟩,
    ⟨atRatio ⟨2*p.m,p.n,Nat.mul_pos (by decide) p.pm,p.pn⟩,h.2⟩⟩

theorem squareDown (pb : 0 < b) (h : a*d ≤ c*b) (s : c*c < 2*(d*d)) :
    a*a < 2*(b*b) := by
  apply Nat.lt_of_mul_lt_mul_right (a:=d*d)
  calc
    _ = (a*d)*(a*d) := by ac_rfl
    _ ≤ (c*b)*(c*b) := Nat.mul_le_mul h h
    _ = (c*c)*(b*b) := by ac_rfl
    _ < 2*(d*d)*(b*b) := Nat.mul_lt_mul_of_pos_right s (Nat.mul_pos pb pb)
    _ = _ := by ac_rfl

def lower (x : Point) := ∃ p, x = atRatio p ∧ p.m*p.m < 2*(p.n*p.n)

theorem lowerTest {p : Pos} : lower (atRatio p) ↔ p.m*p.m < 2*(p.n*p.n) :=
  ⟨fun ⟨_,h,s⟩ => squareDown p.pn (Nat.le_of_eq (pointEq.mp h)) s,fun s => ⟨p,rfl,s⟩⟩

theorem upperTest {p : Pos} : ¬ lower (atRatio p) ↔ 2*(p.n*p.n) < p.m*p.m := by
  rw [lowerTest]
  have k := noRoot (a:=p.m) p.pn
  omega

def closer (p : Pos) : Pos :=
  ⟨p.m+2*p.n+2*(p.m+p.n),p.m+2*p.n+(p.m+p.n),
    Nat.add_pos_left (Nat.add_pos_left p.pm _) _,
    Nat.add_pos_left (Nat.add_pos_left p.pm _) _⟩

theorem closerBelow {p : Pos} (h : lower (atRatio p)) :
    lower (atRatio (closer p)) ∧ lt (atRatio p) (atRatio (closer p)) := by
  have t := lowerTest.mp h
  have k := improve p.m p.n
  refine ⟨lowerTest.mpr ?_,pointLt.mpr (k.2.1.mpr t)⟩
  simp only [closer]
  dsimp at k
  omega

theorem closerAbove {p : Pos} (h : ¬ lower (atRatio p)) :
    ¬ lower (atRatio (closer p)) ∧ lt (atRatio (closer p)) (atRatio p) := by
  have t := upperTest.mp h
  have k := improve p.m p.n
  refine ⟨upperTest.mpr ?_,pointLt.mpr (k.2.2.mpr t)⟩
  simp only [closer]
  dsimp at k
  omega

theorem squareCut : Segment lt lower ∧
    ∀ x, ¬ lower x → ∃ y, ¬ lower y ∧ lt y x := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x y h k
    obtain ⟨p,rfl⟩ := writePoint x
    obtain ⟨q,rfl⟩ := writePoint y
    exact lowerTest.mpr (squareDown p.pn (Nat.le_of_lt (pointLt.mp h)) (lowerTest.mp k))
  · intro x h
    obtain ⟨p,rfl⟩ := writePoint x
    exact ⟨_,closerBelow h⟩
  · intro x h
    obtain ⟨p,rfl⟩ := writePoint x
    exact ⟨_,closerAbove h⟩

/- VII 20–26，第 69–71 页。先依原文只量及关系域中的项。
   限到每项都在域中的序后，才与第十章已有的 Boundary 比较。 -/
variable {R : A → A → Prop} {F : A → Prop}
def lastOf (R : A → A → Prop) (F : A → Prop) (z : A) :=
  F z ∧ inField R z ∧ ∀ y, F y → ¬ R z y
def upperLimit (R : A → A → Prop) (F : A → Prop) (z : A) :=
  (¬ ∃ y, lastOf R F y) ∧ (∀ y, F y → inField R y → R y z) ∧
    ∀ x, inField R x → R x z → ∃ y, F y ∧ R x y

theorem borderTest (s : Serial R) (full : ∀ x, inField R x) (z : A) :
    Boundary R F z ↔ lastOf R F z ∨ upperLimit R F z := by
  constructor
  · intro h
    rcases maximumOrLimit s h with ⟨fz,k⟩|⟨_,u,v⟩
    · exact Or.inl ⟨fz,full z,k⟩
    · refine Or.inr ⟨?_,fun x fx _ => u x fx,fun x _ => v x⟩
      rintro ⟨x,fx,_,max⟩
      obtain ⟨y,fy,xy⟩ := v x (u x fx)
      exact max y fy xy
  · rintro (⟨fz,_,max⟩|⟨_,u,v⟩) x
    · refine ⟨fun h => ⟨z,fz,h⟩,?_⟩
      rintro ⟨y,fy,xy⟩
      by_cases e : y = z
      · exact e ▸ xy
      · exact s.trans xy ((s.connected y z e).resolve_right (max y fy))
    · exact ⟨v x (full x),fun ⟨y,fy,xy⟩ => s.trans xy (u y fy (full y))⟩

theorem afterReversal (s : Serial R) : Serial (rev R) :=
  ⟨s.diverse,fun h k => s.trans k h,fun x y h => (s.connected x y h).symm⟩

theorem segmentBorder (h : Segment R F) (z : A) :
    Boundary R F z ↔ ∀ x, R x z ↔ F x :=
  ⟨fun b x => (b x).trans ⟨fun ⟨y,fy,xy⟩ => h.1 x y xy fy,h.2 x⟩,
    fun b x => (b x).trans ⟨h.2 x,fun ⟨y,fy,xy⟩ => h.1 x y xy fy⟩⟩

theorem gapCriterion (s : Serial R) (h : Segment R F)
    (k : ∀ x, ¬ F x → ∃ y, ¬ F y ∧ R y x) : ¬ ∃ z, Boundary R F z := by
  rintro ⟨z,b⟩
  have u := (segmentBorder h z).mp b
  obtain ⟨y,ny,yz⟩ := k z (fun fz => s.diverse z ((u z).mpr fz))
  exact ny ((u y).mp yz)

theorem squareGap :
    (¬ ∃ z, Boundary lt lower z) ∧
    (¬ ∃ z, Boundary (rev lt) (fun x => ¬ lower x) z) := by
  obtain ⟨seg,k⟩ := squareCut
  refine ⟨gapCriterion pointSerial seg k,
    gapCriterion (afterReversal pointSerial) ⟨?_,k⟩ ?_⟩
  · exact fun x y yx ny fx => ny (seg.1 y x yx fx)
  · intro x h
    obtain ⟨y,hy,xy⟩ := seg.2 x (Classical.byContradiction h)
    exact ⟨y,fun k => k hy,xy⟩

theorem consecutiveSplit (n : Nat) :
    lastOf (fun x y : Nat => x < y) (fun x => x ≤ n) n ∧
    lastOf (fun x y : Nat => y < x) (fun x => n < x) (n+1) ∧
    ¬ ∃ x, n < x ∧ x < n+1 := by
  exact ⟨⟨Nat.le_refl _,Or.inl ⟨n+1,Nat.lt_succ_self n⟩,fun _ l => Nat.not_lt_of_ge l⟩,
    ⟨Nat.lt_succ_self _,Or.inl ⟨n,Nat.lt_succ_self _⟩,fun _ l => Nat.not_lt_of_ge l⟩,
    fun ⟨_,h,k⟩ => Nat.not_lt_of_ge h k⟩

/- VII 16、18、26。取任意比 z，可特取 1/1。左含 z 时右段以 z 为下极限；
   沿逆序使用同一引理得到另一种切法。 -/
theorem endpointSplit (s : Serial R) (dense : ∀ {x y}, R x y → ∃ z, R x z ∧ R z y)
    (full : ∀ x, inField R x) (z : A) :
    lastOf R (fun x => ¬ R z x) z ∧ upperLimit (rev R) (fun x => R z x) z := by
  refine ⟨⟨s.diverse z,full z,fun _ h => h⟩,?_,fun _ h _ => h,?_⟩
  · rintro ⟨x,zx,_,last⟩
    obtain ⟨w,zw,wx⟩ := dense zx
    exact last w zw wx
  · intro x _ zx
    exact dense zx

def onePos : Pos := ⟨1,1,by decide,by decide⟩
def unity : Point := atRatio onePos

theorem splitAtOne :
    (lastOf lt (fun x => ¬ lt unity x) unity ∧
      upperLimit (rev lt) (fun x => lt unity x) unity) ∧
    (lastOf (rev lt) (fun x => ¬ lt x unity) unity ∧
      upperLimit lt (fun x => lt x unity) unity) := by
  refine ⟨endpointSplit pointSerial (fun h => pointDense h)
    (fun x => Or.inl (pointOpen x).2) unity,
    endpointSplit (afterReversal pointSerial) ?_ (fun x => Or.inl (pointOpen x).1) unity⟩
  intro x y h
  obtain ⟨z,yz,zx⟩ := pointDense h
  exact ⟨z,zx,yz⟩

/- VII 31–40。真包含成为段的序。证明并段既是上确界又满足边界
   的逐项判准，另辨认平方小于 2 的有理实数所成之类的上极限。 -/
abbrev Cut (R : A → A → Prop) := {F : A → Prop // Segment R F}
def part (X Y : Cut R) := Included X.val Y.val ∧ ¬ Included Y.val X.val

theorem partSerial (s : Serial R) : Serial (part (R:=R)) := by
  constructor
  · exact fun X h => h.2 h.1
  · intro X Y Z h k
    exact ⟨fun x fx => k.1 x (h.1 x fx),fun i => h.2 (fun x fy => i x (k.1 x fy))⟩
  · intro X Y ne
    have anti (h : Included X.val Y.val) (k : Included Y.val X.val) : False :=
      ne (Subtype.eq (funext (fun x => propext ⟨h x,k x⟩)))
    rcases compareSegments s X.property Y.property with h|k
    · exact Or.inl ⟨h,anti h⟩
    · exact Or.inr ⟨k,fun h => anti h k⟩

def cutUnion (M : Cut R → Prop) : Cut R :=
  ⟨fun x => ∃ X, M X ∧ X.val x,by
    constructor
    · rintro x y h ⟨X,t,k⟩
      exact ⟨X,t,X.property.1 _ _ h k⟩
    · rintro x ⟨X,t,k⟩
      obtain ⟨y,l,r⟩ := X.property.2 x k
      exact ⟨y,⟨X,t,l⟩,r⟩⟩

theorem unionBorder (s : Serial R) (M : Cut R → Prop) : Boundary part M (cutUnion M) := by
  intro X
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    apply h.2
    rintro x ⟨Y,my,fy⟩
    rcases compareSegments s X.property Y.property with xy|yx
    · exact Classical.byContradiction fun nx =>
        bad ⟨Y,my,xy,fun yx => nx (yx x fy)⟩
    · exact yx x fy
  · rintro ⟨Y,my,xy,nyx⟩
    exact ⟨fun x fx => ⟨Y,my,xy x fx⟩,fun h => nyx (fun x fy => h x ⟨Y,my,fy⟩)⟩

def rationalCut (r : Point) : Cut lt :=
  ⟨fun x => lt x r,fun _ _ h k => pointSerial.trans h k,by
    intro x h
    obtain ⟨z,xz,zr⟩ := pointDense h
    exact ⟨z,zr,xz⟩⟩

theorem rationalCharacter (X : Cut lt) (r : Point) :
    Boundary lt X.val r ↔ X = rationalCut r := by
  rw [segmentBorder X.property]
  exact ⟨fun h => Subtype.eq (funext (fun x => propext (h x).symm)),
    fun e => by rw [e]; exact fun _ => Iff.rfl⟩

theorem preservesOrder (x y : Point) : part (rationalCut x) (rationalCut y) ↔ lt x y := by
  constructor
  · intro h
    by_cases e : x = y
    · exact False.elim ((partSerial pointSerial).diverse _ (e ▸ h))
    exact (pointSerial.connected x y e).resolve_right (fun yx => h.2
      (fun _ zy => pointSerial.trans zy yx))
  · intro xy
    exact ⟨fun _ zx => pointSerial.trans zx xy,fun h => pointSerial.diverse x (h x xy)⟩

theorem properFractions (p : Pos) : (rationalCut unity).val (atRatio p) ↔ p.m < p.n := by
  change lt (atRatio p) (atRatio onePos) ↔ _
  rw [pointLt]
  simp [onePos]

def rootCut : Cut lt := ⟨lower,squareCut.1⟩
def rationalBelow (Y : Cut lt) := ∃ x, lower x ∧ Y = rationalCut x

theorem rootUnion : cutUnion rationalBelow = rootCut := by
  apply Subtype.eq
  funext x
  apply propext
  constructor
  · rintro ⟨Y,⟨y,hy,rfl⟩,xy⟩
    exact squareCut.1.1 x y xy hy
  · intro hx
    obtain ⟨y,hy,xy⟩ := squareCut.1.2 x hx
    exact ⟨rationalCut y,⟨y,hy,rfl⟩,xy⟩

theorem rootAsLimit : upperLimit part rationalBelow rootCut ∧
    ¬ ∃ x, rootCut = rationalCut x := by
  have irr : ¬ ∃ x, rootCut = rationalCut x := by
    rintro ⟨x,e⟩
    exact squareGap.1 ⟨x,(rationalCharacter _ _).mpr e⟩
  have b := unionBorder pointSerial rationalBelow
  rw [rootUnion] at b
  have top (Y) (hy : rationalBelow Y) : part Y rootCut := by
    obtain ⟨x,hx,rfl⟩ := hy
    exact ⟨fun z zx => squareCut.1.1 z x zx hx,
      fun h => pointSerial.diverse x (h x hx)⟩
  refine ⟨⟨?_,fun Y hy _ => top Y hy,fun X _ => (b X).mp⟩,irr⟩
  rintro ⟨Y,hy,_,last⟩
  obtain ⟨Z,hz,yz⟩ := (b Y).mp (top Y hy)
  exact last Z hz yz

/- VII 11、41–43。先在正的有限比上计算。把分数的写法换掉，
   运算所得的比不变。接着证明所有逐项和、积各自已经构成段，
   不把“取下闭包”暗加在定义里。 -/
def plus (p q : Pos) : Pos :=
  ⟨p.m*q.n+q.m*p.n,p.n*q.n,Nat.add_pos_left (Nat.mul_pos p.pm q.pn) _,
    Nat.mul_pos p.pn q.pn⟩
def times (p q : Pos) : Pos :=
  ⟨p.m*q.m,p.n*q.n,Nat.mul_pos p.pm q.pm,Nat.mul_pos p.pn q.pn⟩
def over (p q : Pos) : Pos :=
  ⟨p.m*q.n,p.n*q.m,Nat.mul_pos p.pm q.pn,Nat.mul_pos p.pn q.pm⟩

theorem posExt {p q : Pos} (m : p.m = q.m) (n : p.n = q.n) : p = q := by
  cases p
  cases q
  cases m
  cases n
  rfl

theorem plusComm (p q : Pos) : plus p q = plus q p :=
  posExt (Nat.add_comm _ _) (Nat.mul_comm _ _)

theorem timesComm (p q : Pos) : times p q = times q p :=
  posExt (Nat.mul_comm _ _) (Nat.mul_comm _ _)

theorem addComparison (p q r : Pos) :
    lt (atRatio (plus p r)) (atRatio (plus q r)) ↔ lt (atRatio p) (atRatio q) := by
  rw [pointLt,pointLt]
  simp only [plus,Nat.add_mul]
  rw [show r.m*p.n*(q.n*r.n) = r.m*q.n*(p.n*r.n) by ac_rfl,
    show p.m*r.n*(q.n*r.n) = p.m*q.n*(r.n*r.n) by ac_rfl,
    show q.m*r.n*(p.n*r.n) = q.m*p.n*(r.n*r.n) by ac_rfl]
  exact ⟨fun h => Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_right h),
    fun h => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos r.pn r.pn)) _⟩

theorem productComparison (p q r : Pos) :
    lt (atRatio (times p r)) (atRatio (times q r)) ↔ lt (atRatio p) (atRatio q) := by
  rw [pointLt,pointLt]
  simp only [times]
  rw [show p.m*r.m*(q.n*r.n) = p.m*q.n*(r.m*r.n) by ac_rfl,
    show q.m*r.m*(p.n*r.n) = q.m*p.n*(r.m*r.n) by ac_rfl]
  exact Nat.mul_lt_mul_right (Nat.mul_pos r.pm r.pn)

def Compatible (op : Pos → Pos → Pos) :=
  (∀ p q, op p q = op q p) ∧
  ∀ p q r, lt (atRatio (op p r)) (atRatio (op q r)) ↔ lt (atRatio p) (atRatio q)

variable {op : Pos → Pos → Pos}

theorem independent (s : Compatible op) {p q t u : Pos}
    (h : atRatio p = atRatio q) (k : atRatio t = atRatio u) :
    atRatio (op p t) = atRatio (op q u) := by
  have fix {x y : Pos} (z : Pos) (e : atRatio x = atRatio y) :
      atRatio (op x z) = atRatio (op y z) := by
    apply Classical.byContradiction
    intro ne
    rcases pointSerial.connected _ _ ne with l|l
    · exact pointSerial.diverse _ (e ▸ (s.2 _ _ _).mp l)
    · exact pointSerial.diverse _ (e ▸ (s.2 _ _ _).mp l)
  rw [fix t h,s.1 q t,s.1 q u]
  exact fix q k

def increase (r : Pos) (y x : Point) :=
  ∃ p, x = atRatio p ∧ y = atRatio (plus p r)

theorem positiveShift (r : Pos) : Pairing (increase r) ∧
    ∀ x, ∃ y, increase r y x := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro y z x ⟨p,rfl,rfl⟩ ⟨q,h,rfl⟩
    exact independent (op:=plus) ⟨plusComm,addComparison⟩ h rfl
  · rintro x z y ⟨p,rfl,rfl⟩ ⟨q,rfl,h⟩
    apply Classical.byContradiction
    intro ne
    rcases pointSerial.connected _ _ ne with l|l
    · exact pointSerial.diverse _ (h ▸ (addComparison p q r).mpr l)
    · exact pointSerial.diverse _ (h ▸ (addComparison q p r).mpr l)
  · intro x
    obtain ⟨p,rfl⟩ := writePoint x
    exact ⟨_,p,rfl,rfl⟩

/-- VII, pp. 64–66. Russell introduces the infinite endpoint on p. 65 and gives the addition
rule on p. 66. We apply that rule at both endpoints, taking a pair as valid when at least one
component is positive. -/
theorem sumAtInfinity :
    ∀ (a b c d : Nat), (Valid a b) → (Valid c d) → ((¬(Valid (a * d + c * b) (b * d)) ↔ b = 0 ∧ d
      = 0) ∧ (b = 0 → d = 0 → (∀ (x y : Nat), (ratio (a * d + c * b) (b * d) x y)))) := by
  intro a b c d v w
  constructor
  · constructor
    · intro bad
      constructor
      · apply Classical.byContradiction
        intro h
        have pos := Nat.pos_of_ne_zero h
        exact bad (w.elim (fun k => Or.inl (Nat.add_pos_right _ (Nat.mul_pos k pos)))
          (fun k => Or.inr (Nat.mul_pos pos k)))
      · apply Classical.byContradiction
        intro h
        have pos := Nat.pos_of_ne_zero h
        exact bad (v.elim (fun k => Or.inl (Nat.add_pos_left (Nat.mul_pos k pos) _))
          (fun k => Or.inr (Nat.mul_pos k pos)))
    · rintro ⟨rfl,rfl⟩
      simp [Valid]
  · rintro rfl rfl
    simp [ratio]

theorem cancelOver (x y : Pos) : atRatio (times (over x y) y) = atRatio x := by
  rw [pointEq]
  simp only [times,over]
  ac_rfl

theorem distribute (k x y : Pos) :
    atRatio (plus (times k x) (times k y)) = atRatio (times k (plus x y)) := by
  rw [pointEq]
  simp only [times,plus,Nat.add_mul,Nat.mul_add]
  congr 1 <;> ac_rfl

theorem scaleLess {x y : Pos} (h : lt (atRatio x) (atRatio y)) (p : Pos) :
    lt (atRatio (times (over x y) p)) (atRatio p) := by
  have small : lt (atRatio (over x y)) (atRatio onePos) := by
    rw [pointLt] at *
    simpa [onePos,over,Nat.mul_comm] using h
  have e : times onePos p = p := posExt (Nat.one_mul _) (Nat.one_mul _)
  have t := (productComparison (over x y) onePos p).mpr small
  rw [e] at t
  exact t

def Splits (op : Pos → Pos → Pos) :=
  ∀ p q z, lt (atRatio z) (atRatio (op p q)) →
    ∃ u v, lt (atRatio u) (atRatio p) ∧
      (lt (atRatio v) (atRatio q) ∨ v = q) ∧ atRatio z = atRatio (op u v)

theorem splitsSum : Splits plus := by
  intro p q z h
  exact ⟨_,_,scaleLess h p,Or.inl (scaleLess h q),
    ((distribute (over z (plus p q)) p q).trans (cancelOver z (plus p q))).symm⟩

theorem splitsProduct : Splits times := by
  intro p q z h
  refine ⟨over z q,q,(productComparison _ _ q).mp ?_,Or.inr rfl,(cancelOver z q).symm⟩
  rw [cancelOver]
  exact h

def values (op : Pos → Pos → Pos) (X Y : Cut lt) (z : Point) :=
  ∃ p q, X.val (atRatio p) ∧ Y.val (atRatio q) ∧ z = atRatio (op p q)

theorem valuesClosed (compat : Compatible op) (split : Splits op) (X Y : Cut lt) :
    Segment lt (values op X Y) := by
  constructor
  · rintro z t h ⟨p,q,x,y,rfl⟩
    obtain ⟨r,rfl⟩ := writePoint z
    obtain ⟨u,v,i,j,k⟩ := split p q r h
    refine ⟨u,v,X.property.1 _ _ i x,?_,k⟩
    rcases j with j|rfl
    · exact Y.property.1 _ _ j y
    · exact y
  · rintro z ⟨p,q,x,y,rfl⟩
    obtain ⟨w,hw,ltw⟩ := X.property.2 _ x
    obtain ⟨r,rfl⟩ := writePoint w
    exact ⟨_,⟨r,q,hw,y,rfl⟩,(compat.2 _ _ _).mpr ltw⟩

theorem cutOperations (X Y : Cut lt) :
    Segment lt (values plus X Y) ∧ Segment lt (values times X Y) :=
  ⟨valuesClosed ⟨plusComm,addComparison⟩ splitsSum X Y,
   valuesClosed ⟨timesComm,productComparison⟩ splitsProduct X Y⟩

def emptyCut : Cut lt :=
  ⟨fun _ => False,fun _ _ _ h => h,fun _ h => False.elim h⟩

/-- VII, pp. 72–74. On p. 74 Russell excludes zero and infinity from the series of ratios. We
work with open lower segments of the positive finite ratios and allow the empty segment. Here
we check what the sum on p. 73 gives for that segment. -/
theorem emptySegmentSums :
    ∀ (X : (Cut lt)), (∀ (op : Pos → Pos → Pos), (values op emptyCut X) = (Subtype.val emptyCut))
      ∧ ((values plus emptyCut X) = (Subtype.val X) ↔ (Subtype.val X) = (Subtype.val emptyCut)) := by
  intro X
  have h : ∀ op, values op emptyCut X = emptyCut.val :=
    fun _ => funext fun _ => propext ⟨fun ⟨_,_,e,_⟩ => e,fun e => False.elim e⟩
  exact ⟨h,by rw [h plus,eq_comm]⟩

/- VII 14–15 的量词次序。选一族下近似 p，平方误差为 1/n²。
   对应的上近似 T(p) 误差为 1/(m+n)²，两比相差 1/(n(m+n))。
   对任给的正比作误差限，三件事从同一项起都满足。 -/
def opposite (p : Pos) : Pos :=
  ⟨p.m+2*p.n,p.m+p.n,Nat.add_pos_left p.pm _,Nat.add_pos_left p.pm _⟩
def approximant : Nat → Pos
  | 0 => onePos
  | i+1 => closer (approximant i)

theorem unitError (i : Nat) :
    let p := approximant i
    p.m*p.m + 1 = 2*(p.n*p.n) ∧ i < p.n := by
  induction i with
  | zero => decide
  | succ i ih =>
    have h := (improve (approximant i).m (approximant i).n).1
    have m := (approximant i).pm
    simp only [approximant,closer] at *
    omega

theorem bracket (i : Nat) :
    let p := approximant i
    let q := opposite p
    q.m*q.m = 2*(q.n*q.n)+1 ∧ p.m*q.n+1 = q.m*p.n ∧
    lt (atRatio p) (atRatio (approximant (i+1))) ∧
    lt (atRatio (opposite (approximant (i+1)))) (atRatio q) := by
  let p := approximant i
  have err : p.m*p.m + 1 = 2*(p.n*p.n) := (unitError i).1
  have t := flipError p.m p.n
  have eq : (opposite p).m*(opposite p).m = 2*((opposite p).n*(opposite p).n)+1 := by
    simp only [opposite]
    omega
  refine ⟨eq,?_,(closerBelow (p:=p) (lowerTest.mpr (by omega))).2,?_⟩
  · change p.m*(p.m+p.n)+1 = (p.m+2*p.n)*p.n
    rw [Nat.mul_add,Nat.add_mul,Nat.mul_assoc 2]
    omega
  · have k := closerAbove (p:=opposite p) (upperTest.mpr (by omega))
    exact k.2

theorem eventualAccuracy (ε : Pos) :
    ∃ N, ∀ i, N ≤ i →
      let p := approximant i
      let q := opposite p
      ε.n < ε.m*(p.n*p.n) ∧ ε.n < ε.m*(q.n*q.n) ∧ ε.n < ε.m*(p.n*q.n) := by
  refine ⟨ε.n,?_⟩
  intro i hi
  let p := approximant i
  let q := opposite p
  have h : ε.n < p.n := Nat.lt_of_le_of_lt hi (unitError i).2
  have k : ε.n < q.n := Nat.lt_of_lt_of_le h (Nat.le_add_left _ _)
  have bound {a b : Nat} (u : ε.n < a) (v : 0 < b) : ε.n < ε.m*(a*b) := by
    have w := Nat.mul_le_mul (show 1 ≤ ε.m from ε.pm)
      (Nat.mul_le_mul (Nat.le_refl a) (show 1 ≤ b from v))
    simpa using Nat.lt_of_lt_of_le (show ε.n < 1*(a*1) by simpa using u) w
  exact ⟨bound h p.pn,bound k q.pn,bound h q.pn⟩

/- VII 46–47。这里把标量运算及所需的几条规律列为参数。
   由有序对规则求 i²，只用下列条件，无须先把数对当实数。 -/
structure ScalarRules (A : Type u) where
  zero : A
  unit : A
  add : A → A → A
  sub : A → A → A
  mul : A → A → A
  zeroSum : add zero zero = zero
  subZero : ∀ x, sub x zero = x
  mulZero : ∀ x, mul x zero = zero
  zeroMul : ∀ x, mul zero x = zero
  unitSq : mul unit unit = unit

variable (D : ScalarRules A)
def realCopy (D : ScalarRules A) (x : A) := (x,D.zero)
def imagCopy (D : ScalarRules A) (y : A) := (D.zero,y)
def pairSum (D : ScalarRules A) (p q : A × A) := (D.add p.1 q.1,D.add p.2 q.2)
def pairProduct (D : ScalarRules A) (p q : A × A) :=
  (D.sub (D.mul p.1 q.1) (D.mul p.2 q.2),D.add (D.mul p.1 q.2) (D.mul q.1 p.2))

theorem coordinateTest (x y z t : A) : (x,y) = (z,t) ↔ x = z ∧ y = t :=
  ⟨fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,fun ⟨i,j⟩ => by rw [i,j]⟩

theorem imaginaryProduct (y t : A) :
    pairProduct D (imagCopy D y) (imagCopy D t) = realCopy D (D.sub D.zero (D.mul y t)) := by
  simp [pairProduct,imagCopy,realCopy,D.zeroMul,D.zeroSum]

theorem imaginarySquare :
    pairProduct D (imagCopy D D.unit) (imagCopy D D.unit) =
      realCopy D (D.sub D.zero D.unit) := by
  rw [imaginaryProduct,D.unitSq]

theorem realEmbedding (x z : A) :
    (realCopy D x = realCopy D z ↔ x = z) ∧
    pairSum D (realCopy D x) (realCopy D z) = realCopy D (D.add x z) ∧
    pairProduct D (realCopy D x) (realCopy D z) = realCopy D (D.mul x z) := by
  simp [pairSum,pairProduct,realCopy,D.mulZero,D.subZero,D.zeroSum]

/- VII 49–50。Fin n 的位置 i 对应书中 i+1，值在前、下标在后。
   逆域覆盖 1 至 n；不同位置允许出现同一值。 -/
variable {n : Nat}
def coordinates (v : Fin n → A) (x : A) (i : Fin n) := x = v i

theorem indexedTuple (S : A → Fin n → Prop) :
    (OneMany S ∧ ∀ i, dom (rev S) i) ↔ ∃ v, S = coordinates v := by
  constructor
  · rintro ⟨h,c⟩
    let v := fun i => Classical.choose (c i)
    have hv (i) : S (v i) i := Classical.choose_spec (c i)
    refine ⟨v,?_⟩
    funext x i
    exact propext ⟨fun t => h t (hv i),fun e => by rw [show x = v i from e]; exact hv i⟩
  · rintro ⟨v,rfl⟩
    exact ⟨fun _ _ _ h k => h.trans k.symm,fun i => ⟨v i,rfl⟩⟩

theorem equalCoordinates (x : A) :
    let S := coordinates (fun _ : Fin 2 => x)
    (OneMany S ∧ ∀ i, dom (rev S) i) ∧ ¬ Pairing S := by
  refine ⟨(indexedTuple _).mpr ⟨_,rfl⟩,?_⟩
  intro h
  exact (by decide : (0 : Fin 2) ≠ 1) (h.2 (x:=0) (z:=1) (y:=x) rfl rfl)

/- 把第14段的上下逼近用于第37段和第43段：逐项积的定义确实
   使所构造的无理段的平方等于 2/1 所对应的有理实数。 -/
def twoPos : Pos := ⟨2,1,by decide,by decide⟩

theorem squareTest (p : Pos) :
    lt (atRatio (times p p)) (atRatio twoPos) ↔ lower (atRatio p) := by
  rw [pointLt,lowerTest]
  simp [times,twoPos]

theorem squareCofinal (z : Pos) (h : lt (atRatio z) (atRatio twoPos)) :
    ∃ p, lower (atRatio p) ∧ lt (atRatio z) (atRatio (times p p)) := by
  have hz : z.m < 2*z.n := by
    rw [pointLt] at h
    simpa [twoPos] using h
  let p := approximant z.n
  have h1 : p.m*p.m + 1 = 2*(p.n*p.n) := (unitError z.n).1
  have h2 : z.n < p.n := (unitError z.n).2
  have h3 : z.n < p.n*p.n := Nat.lt_of_lt_of_le h2
    (by simpa using Nat.mul_le_mul (Nat.le_refl p.n) (show 1 ≤ p.n from p.pn))
  have h4 : (z.m+1)*(p.n*p.n) ≤ (p.m*p.m+1)*z.n := by
    rw [h1,show 2*(p.n*p.n)*z.n = 2*z.n*(p.n*p.n) by ac_rfl]
    exact Nat.mul_le_mul_right _ hz
  rw [Nat.succ_mul,Nat.succ_mul] at h4
  exact ⟨p,lowerTest.mpr (by omega),pointLt.mpr
    (show z.m*(p.n*p.n) < p.m*p.m*z.n by omega)⟩

theorem rootSquared :
    values times rootCut rootCut = (rationalCut (atRatio twoPos)).val := by
  funext z
  apply propext
  constructor
  · rintro ⟨p,q,hp,hq,rfl⟩
    by_cases e : atRatio p = atRatio q
    · have h := independent (op:=times) ⟨timesComm,productComparison⟩ e (rfl : atRatio q = _)
      rw [h]
      exact (squareTest q).mpr hq
    rcases pointSerial.connected _ _ e with l|l
    · exact pointSerial.trans ((productComparison p q q).mpr l) ((squareTest q).mpr hq)
    · rw [timesComm]
      exact pointSerial.trans ((productComparison q p p).mpr l) ((squareTest p).mpr hp)
  · intro h
    obtain ⟨r,rfl⟩ := writePoint z
    obtain ⟨p,hp,k⟩ := squareCofinal r h
    exact (cutOperations rootCut rootCut).2.1 _ _ k ⟨p,p,hp,hp,rfl⟩

end PhilosophyLean.Russell.Book.Expansion

/-!
《算术基础》§91 注106、107 回查《概念文字》初版（Halle 1879，SUB Göttingen
8 PHIL II 845，PPN538957069），尤见 §§6、11、13–31，原页 21–22、25–88。
https://gdz.sub.uni-goettingen.de/download/pdf/PPN538957069/PPN538957069.pdf#page=98

按原页 87–88 从左列式号向右查“在哪里用过”，再倒过来按正文逐式验算。下文
n1 至 n133 标原号。为便于检查，兼收未通往 133 的旁支。mp 先写条件句，
再写已断定的条件。原书缩写的双冒号也这样展开。拉丁字母覆盖全判断，代入用
定理的参数，德文字母及其辖域用局部 ∀。g₁、g₂ 的前置条件不依赖新变量。

可判断内容取 Prop，内容同一取等号，性质取整个谓词类型。69、76、99、115 设
缩写，展开后都用自同一。sound 只证从 D p 到 p。若从外部借命题外延性，
反向也能走，单看 D p 无法认定推演的来路。notes/Replay.lean 为每个原号另给出
保留构式的证明数据。tools/replay.py 复核本段两套证明的实际用法和图式的校读，
含 32、45、67 的特例。前段 line 号是转用旧定义、调过条件次序的简证。
-/
namespace PhilosophyLean.Frege.Book.Original133

/-- 九个起点、分离、三种实际用到的普遍化位置。 -/
inductive D : Prop → Prop
  | k {a b : Prop} : D (a → b → a)
  | s {a b c : Prop} : D ((a → b → c) → (a → b) → a → c)
  | exchange {a b c : Prop} : D ((a → b → c) → b → a → c)
  | contra {a b : Prop} : D ((a → b) → ¬b → ¬a)
  | remove {a : Prop} : D (¬¬a → a)
  | put {a : Prop} : D (a → ¬¬a)
  | replace {A : Type} {x y : A} (P : A → Prop) : D (x = y → P x → P y)
  | refl {A : Type} (x : A) : D (x = x)
  | instanceOf {A : Type} (P : A → Prop) (x : A) : D ((∀ t, P t) → P x)
  | mp {p q : Prop} : D (p → q) → D p → D q
  | g₀ {A : Type} {P : A → Prop} : (∀ x, D (P x)) → D (∀ x, P x)
  | g₁ {A : Type} {P : A → Prop} {a : Prop} :
      (∀ x, D (a → P x)) → D (a → ∀ x, P x)
  | g₂ {A : Type} {P : A → Prop} {a b : Prop} :
      (∀ x, D (a → b → P x)) → D (a → b → ∀ x, P x)

theorem sound {p} (d : D p) : p := by
  induction d with
  | k => exact fun x _ => x
  | s => exact fun f g x => f x (g x)
  | exchange => exact fun f y x => f x y
  | contra => exact fun f h x => h (f x)
  | remove => exact Classical.byContradiction
  | put => exact fun h n => n h
  | replace P => exact fun h x => h ▸ x
  | refl => exact rfl
  | instanceOf _ t => exact fun h => h t
  | mp _ _ f h => exact f h
  | g₀ _ h => exact h
  | g₁ _ h => exact fun a x => h x a
  | g₂ _ h => exact fun a b x => h x a b

open D
variable {a b c d e f : Prop}

/- §§14–16，原页 26–43。式 3–4 中把新前件专取为 b → c。
式 5、7、9、18–21 中哪些条件先出现，决定后面几次分离的顺序。 -/
theorem n1 : D (a → b → a) := k
theorem n2 : D ((a → b → c) → (a → b) → a → c) := s
theorem n3 : D ((b → c) → (a → b → c) → (a → b) → a → c) := mp n1 n2
theorem n4 : D (((b → c) → a → b → c) → (b → c) → (a → b) → a → c) := mp n2 n3
theorem n5 : D ((a → b) → (c → a) → c → b) := mp n4 n1
theorem n6 : D ((a → b → c) → a → (d → b) → d → c) := mp n5 n5
theorem n7 : D ((a → b) → (c → d → a) → c → d → b) := mp n6 n5
theorem n8 : D ((a → b → c) → b → a → c) := exchange
theorem n9 : D ((a → b) → (b → c) → a → c) := mp n8 n5
theorem n10 : D (((a → b → c) → d) → (b → a → c) → d) := mp n9 n8
theorem n11 : D (((a → b) → c) → b → c) := mp n9 n1
theorem n12 : D ((a → b → c → d) → a → c → b → d) := mp n5 n8
theorem n13 : D ((a → b → c → d) → c → a → b → d) := mp n12 n12
theorem n14 : D ((a → b → c → d → e) → a → d → b → c → e) := mp n5 n13
theorem n15 : D ((a → b → c → d → e) → d → a → b → c → e) := mp n12 n14
theorem n16 : D ((a → b → c → d → e) → a → b → d → c → e) := mp n5 n12
theorem n17 : D ((a → b → c → d) → b → c → a → d) := mp n16 n8
theorem n18 : D ((a → b → c) → (d → a) → b → d → c) := mp n16 n5
theorem n19 : D ((a → b → c) → (c → d) → a → b → d) := mp n18 n9
theorem n20 : D ((a → b → c → d) → (d → e) → a → b → c → e) := mp n18 n19
theorem n21 : D (((a → b) → c) → (a → d) → (d → b) → c) := mp n19 n9
theorem n22 : D ((a → b → c → d → e → f) → a → b → c → e → d → f) := mp n5 n16
theorem n23 : D ((a → b → c → d) → (e → a) → b → c → e → d) := mp n22 n18
theorem n24 : D ((a → b) → a → c → b) := mp n12 n1
theorem n25 : D ((a → b → c) → a → b → d → c) := mp n5 n24
theorem n26 : D (a → b → b) := mp n8 n1
theorem n27 : D (a → a) := mp (n26 (a := a → a → a)) n1

/- §§17–19，原页 43–50。式 31 消双否，式 41 引入双否。
式 48 与式 51 处理的分支条件次序不同，分别用于 101、128。 -/
theorem n28 : D ((a → b) → ¬b → ¬a) := contra
theorem n29 : D ((a → b → c) → a → ¬c → ¬b) := mp n5 n28
theorem n30 : D ((a → b → c) → b → ¬c → ¬a) := mp n10 n29
theorem n31 : D (¬¬a → a) := remove
theorem n32 : D ((a → b → ¬¬c) → a → b → c) := mp n7 n31
theorem n33 : D ((¬a → b) → ¬b → a) := mp n32 n28
theorem n34 : D ((a → ¬b → c) → a → ¬c → b) := mp n5 n33
theorem n35 : D ((a → ¬b → c) → ¬c → a → b) := mp n12 n34
theorem n36 : D (a → ¬a → b) := mp n34 n1
theorem n37 : D (((¬a → b) → c) → a → c) := mp n9 n36
theorem n38 : D (¬a → a → b) := mp n8 n36
theorem n39 : D ((¬a → a) → ¬a → b) := mp n2 n38
theorem n40 : D (¬a → (¬b → b) → b) := mp n35 n39
theorem n41 : D (a → ¬¬a) := put
theorem n42 : D (¬¬(a → a)) := mp n41 n27
theorem n43 : D ((¬a → a) → a) := mp (n40 (a := ¬(a → a))) n42
theorem n44 : D ((¬a → b) → (b → a) → a) := mp n21 n43
theorem n45 : D ((a → ¬b → c) → a → (c → b) → b) := mp n5 n44
theorem n46 : D ((¬a → b) → (a → b) → b) := mp n45 n33
theorem n47 : D ((¬a → b) → (b → c) → (a → c) → c) := mp n21 n46
theorem n48 : D ((a → ¬b → c) → (c → d) → (b → d) → a → d) := mp n23 n47
theorem n49 : D ((¬a → b) → (a → c) → (b → c) → c) := mp n12 n47
theorem n50 : D ((a → b) → (c → b) → (¬a → c) → b) := mp n17 n49
theorem n51 : D ((a → b → c) → (d → c) → a → (¬b → d) → c) := mp n18 n50

/- §§20–22，原页 50–54。式 57 反向替换。式 61 允许把一个实例
所能推出的结论接在一个全称条件之后。式 68 随后用于展开三个定义。 -/
variable {A : Type} {x y z m v : A} {P Q T : A → Prop}

theorem n52 (P : A → Prop) : D (x = y → P x → P y) := replace P
theorem n53 (P : A → Prop) : D (P x → x = y → P y) := mp n8 (n52 P)
theorem n54 (x : A) : D (x = x) := D.refl x
theorem n55 : D (x = y → y = x) := mp (n53 (fun t => t = x)) (n54 x)
theorem n56 (P : A → Prop) : D ((y = x → P y → P x) → x = y → P y → P x) :=
  mp n9 n55
theorem n57 (P : A → Prop) : D (x = y → P y → P x) := mp (n56 P) (n52 P)
theorem n58 (P : A → Prop) (x : A) : D ((∀ t, P t) → P x) := instanceOf P x
theorem n59 : D (Q x → ¬P x → ¬(∀ t, Q t → P t)) :=
  mp n30 (n58 (fun t => Q t → P t) x)
theorem n60 : D ((∀ t, T t → Q t → P t) → Q x → T x → P x) :=
  mp n12 (n58 (fun t => T t → Q t → P t) x)
theorem n61 : D ((P x → a) → (∀ t, P t) → a) := mp n9 (n58 P x)
theorem n62 : D (Q x → (∀ t, Q t → P t) → P x) :=
  mp n8 (n58 (fun t => Q t → P t) x)
theorem n63 : D (Q x → a → (∀ t, Q t → P t) → P x) := mp n24 n62
theorem n64 : D ((T y → Q x) → (∀ t, Q t → P t) → T y → P x) := mp n18 n62
theorem n65 : D ((∀ t, T t → Q t) → (∀ t, Q t → P t) → T x → P x) :=
  mp (n61 (P := fun t => T t → Q t) (x := x)) n64
theorem n66 : D ((∀ t, Q t → P t) → (∀ t, T t → Q t) → ∀ t, T t → P t) :=
  mp n8 (g₂ fun _ => n65)
theorem n67 : D ((a → b → ∀ t, P t) → a → b → P x) := mp n7 (n58 P x)
theorem n68 (P : A → Prop) (x : A) : D ((∀ t, P t) = b → b → P x) :=
  mp (n67 (P := P) (x := x)) (n57 (fun t : Prop => t))

/- §§24–27，原页 55–67。Y 为第一层，H 为遗传，S 为跟随（允许环）。
75 据同页上方 69 的 d、a 辖域校读，见 notes/Replay.md。76 先遗传再第一层。 -/
variable {R : A → A → Prop}
def Y (R : A → A → Prop) (x : A) (P : A → Prop) := ∀ t, R x t → P t
def H (R : A → A → Prop) (P : A → Prop) := ∀ x, P x → Y R x P
def S (R : A → A → Prop) (x y : A) := ∀ P, H R P → Y R x P → P y

theorem n69 : D ((∀ t, P t → Y R t P) = H R P) := n54 _
theorem n70 : D (H R P → P x → Y R x P) :=
  mp (n68 (fun t => P t → Y R t P) x) n69
theorem n71 : D ((Y R x P → R x y → P y) → H R P → P x → R x y → P y) :=
  mp n19 n70
theorem n72 : D (H R P → P x → R x y → P y) :=
  mp n71 (n58 (fun t => R x t → P t) y)
theorem n73 : D ((H R P → P x) → H R P → R x y → P y) := mp n2 n72
theorem n74 : D (P x → H R P → R x y → P y) := mp n8 n72
theorem n75 : D ((∀ t, P t → Y R t P) → H R P) :=
  mp (n52 (fun t : Prop => t)) n69
theorem n76 : D ((∀ P, H R P → Y R x P → P y) = S R x y) := n54 _
theorem n77 : D (S R x y → H R P → Y R x P → P y) :=
  mp (n68 (fun F => H R F → Y R x F → F y) P) n76
theorem n78 : D (H R P → Y R x P → S R x y → P y) := mp n17 n77
theorem n79 : D ((H R P → Y R x P) → H R P → S R x y → P y) := mp n2 n78
theorem n80 : D ((P x → H R P → Y R x P) → P x → H R P → S R x y → P y) :=
  mp n5 n79
theorem n81 : D (P x → H R P → S R x y → P y) :=
  mp n80 (g₂ fun _ => n74)
theorem n82 : D ((a → P x) → H R P → a → S R x y → P y) := mp n18 n81
theorem n83 : D (H R (fun t => ¬P t → Q t) → P x → S R x y → ¬P y → Q y) :=
  mp (n82 (P := fun t => ¬P t → Q t)) n36
theorem n84 : D (H R P → P x → S R x y → P y) := mp n8 n81

/- §§27–28，原页 66–71。式 88 与 96 之间须交换两个条件并对性质普遍化。
式 97、98 是严格跟随的遗传性和传递性，原页 88 表中 98 不再作前件。 -/
theorem n85 : D (S R x y → Y R x P → H R P → P y) := mp n12 n77
theorem n86 : D (((H R P → P y) → H R P → R y z → P z) →
    S R x y → Y R x P → H R P → R y z → P z) := mp n19 n85
theorem n87 : D (S R x y → Y R x P → H R P → R y z → P z) := mp n86 n73
theorem n88 : D (R y z → S R x y → Y R x P → H R P → P z) := mp n15 n87
theorem n89 : D ((∀ P, H R P → Y R x P → P y) → S R x y) :=
  mp (n52 (fun t : Prop => t)) n76
theorem n90 : D ((a → ∀ P, H R P → Y R x P → P y) → a → S R x y) := mp n5 n89
theorem n91 : D (R x y → S R x y) :=
  mp n90 (g₁ fun P => n63 (Q := R x) (P := P))
theorem n92 : D (x = z → R x y → S R z y) :=
  mp (n53 (fun t => R x y → S R t y)) n91
theorem n93 : D ((∀ P, Y R x P → H R P → P y) → S R x y) :=
  mp n90 (g₁ fun _ => n60 (T := Y R x) (Q := H R) (P := fun F => F y))
theorem n94 : D ((R y z → S R x y → ∀ P, Y R x P → H R P → P z) →
    R y z → S R x y → S R x z) := mp n7 n93
theorem n95 : D (R y z → S R x y → S R x z) := mp n94 (g₂ fun _ => n88)
theorem n96 : D (S R x y → R y z → S R x z) := mp n8 n95
theorem n97 : D (H R (S R x)) := mp n75 (g₀ fun _ => g₁ fun _ => n96)
theorem n98 : D (S R x y → S R y z → S R x z) := mp (n84 (P := S R x)) n97

/- §§29–30，原页 71–77。W 记属于以 x 为首的系列。比较性质 C 同时
用两个方向，弱关系的等式先写末项在左，式 104 才以式 55 调换它。 -/
def W (R : A → A → Prop) (x z : A) := ¬S R x z → z = x
def C (R : A → A → Prop) (m t : A) := ¬S R t m → W R m t
theorem n99 : D ((¬S R x z → z = x) = W R x z) := n54 _
theorem n100 : D (W R x z → ¬S R x z → z = x) := mp (n57 (fun t : Prop => t)) n99
theorem n101 : D ((z = x → R z v → S R x v) → (S R x z → R z v → S R x v) →
    W R x z → R z v → S R x v) := mp n48 n100
theorem n102 : D (W R x z → R z v → S R x v) := mp (mp n101 n92) n96
theorem n103 : D ((z = x → x = z) → W R x z → ¬S R x z → x = z) := mp n19 n100
theorem n104 : D (W R x z → ¬S R x z → x = z) := mp n103 n55
theorem n105 : D ((¬S R x z → z = x) → W R x z) := mp (n52 (fun t : Prop => t)) n99
theorem n106 : D (S R x z → W R x z) := mp n37 n105
theorem n107 : D ((W R z y → R y v → S R z v) → W R z y → R y v → W R z v) :=
  mp n7 n106
theorem n108 : D (W R z y → R y v → W R z v) := mp n107 n102
theorem n109 : D (H R (W R x)) := mp n75 (g₀ fun _ => g₁ fun _ => n108)
theorem n110 : D (Y R y (W R x) → S R y m → W R x m) := mp n78 n109
theorem n111 : D (W R z y → R y v → ¬S R v z → W R z v) := mp n25 n108
theorem n112 : D (z = x → W R x z) := mp n11 n105
theorem n113 : D ((W R z x → ¬S R z x → z = x) → W R z x → ¬S R z x → W R x z) :=
  mp n7 n112
theorem n114 : D (W R z x → C R x z) := mp n113 n104

/- §31，原页 77–87。先依式 115 的量词次序固定输出 x，再取输入 y。
式 125 所接的式 20 在正文原页 81 可核。用表仅作反查，分离以正文为准。 -/
def U (R : A → A → Prop) := ∀ e d, R d e → ∀ t, R d t → t = e

theorem n115 : D ((∀ e d, R d e → ∀ t, R d t → t = e) = U R) := n54 _
theorem n116 : D (U R → ∀ d, R d x → ∀ t, R d t → t = x) :=
  mp (n68 (fun e => ∀ d, R d e → ∀ t, R d t → t = e) x) n115
theorem n117 : D (((∀ d, R d x → ∀ t, R d t → t = x) →
    R y x → ∀ t, R y t → t = x) → U R → R y x → ∀ t, R y t → t = x) :=
  mp n9 n116
theorem n118 : D (U R → R y x → ∀ t, R y t → t = x) :=
  mp n117 (n58 (fun d => R d x → ∀ t, R d t → t = x) y)
theorem n119 : D (((∀ t, R y t → t = x) → R y v → v = x) →
    U R → R y x → R y v → v = x) := mp n19 n118
theorem n120 : D (U R → R y x → R y v → v = x) :=
  mp n119 (n58 (fun t => R y t → t = x) v)
theorem n121 : D ((v = x → W R x v) → U R → R y x → R y v → W R x v) :=
  mp n20 n120
theorem n122 : D (U R → R y x → R y v → W R x v) := mp n121 n112
theorem n123 : D ((Y R y (W R x) → S R y m → W R x m) →
    U R → R y x → S R y m → W R x m) := mp n19 (g₂ fun _ => n122)
theorem n124 : D (U R → R y x → S R y m → W R x m) := mp n123 n110
theorem n125 : D ((W R x m → C R m x) → U R → R y x → S R y m → C R m x) :=
  mp n20 n124
theorem n126 : D (U R → R y x → S R y m → C R m x) := mp n125 n114
theorem n127 : D (U R → S R y m → R y x → C R m x) := mp n12 n126
theorem n128 : D ((W R m y → R y x → C R m x) →
    U R → C R m y → R y x → C R m x) := mp n51 n127
theorem n129 : D (U R → C R m y → R y x → C R m x) := mp n128 n111
theorem n130 : D (((∀ y, C R m y → Y R y (C R m)) → H R (C R m)) →
    U R → H R (C R m)) := mp n9 (g₁ fun _ => g₂ fun _ => n129)
theorem n131 : D (U R → H R (C R m)) := mp n130 n75
theorem n132 : D ((H R (C R m) → S R x m → S R x y → C R m y) →
    U R → S R x m → S R x y → C R m y) := mp n9 n131
theorem n133 : D (U R → S R x m → S R x y → C R m y) :=
  mp n132 (n83 (P := fun t => S R t m) (Q := W R m))

/- 从原式到《算术基础》的表述。不调用简证 line133。 -/
open Begriffsschrift

theorem inheritanceOrder : H R P ↔ Hereditary R P :=
  ⟨fun h u w p r => h u p w r,fun h u p w r => h u w p r⟩
theorem strictOrder : S R x y ↔ Follows R x y :=
  ⟨fun h P first step => h P (inheritanceOrder.mpr step) first,
   fun h P step first => h P first (inheritanceOrder.mp step)⟩
theorem singleOrder : U R ↔ Unique R :=
  ⟨fun h d t e r q => h e d q t r, fun h e d q t r => h d t e r q⟩
theorem includeOrder : W R x y ↔ Reach R x y := by
  unfold W Reach
  rw [← strictOrder,← eq_comm (a := x),Or.comm]
  exact unpack _ _

theorem backTo1884 (u : Unique R) (hm : Follows R x m) (hy : Follows R x y) :
    Follows R y m ∨ y = m ∨ Follows R m y := by
  have comp := sound n133 (singleOrder.mpr u) (strictOrder.mpr hm) (strictOrder.mpr hy)
  rcases (unpack _ _).mp comp with before | weak
  · exact Or.inl (strictOrder.mp before)
  · rcases includeOrder.mp weak with e | later
    · exact Or.inr (Or.inl e.symm)
    · exact Or.inr (Or.inr later)

/-- 回接 §§78、82–84。从同一项出发，在有限项处才可借无环性得出严格排他。
两项相等时，若还有任一方向的严格跟随，也会给出回环。 -/
theorem exclusiveOnFinite (K : Counting A A) (hy : Follows K.Next x y)
    (hm : Follows K.Next x m) (fy : K.Finite y) :
    (Follows K.Next y m ∧ y ≠ m ∧ ¬Follows K.Next m y) ∨
    (y = m ∧ ¬Follows K.Next y m ∧ ¬Follows K.Next m y) ∨
    (Follows K.Next m y ∧ y ≠ m ∧ ¬Follows K.Next y m) := by
  have nc := K.noCycle fy
  rcases backTo1884 (R := K.Next) (fun _ _ _ p q => K.nextUnique p q) hm hy with h | h | h
  · exact Or.inl ⟨h,fun e => nc (e.symm ▸ h),fun q => nc (followsTrans h q)⟩
  · subst m
    exact Or.inr (Or.inl ⟨rfl,nc,nc⟩)
  · exact Or.inr (Or.inr ⟨h,fun e => nc (e.symm ▸ h),fun q => nc (followsTrans q h)⟩)
end PhilosophyLean.Frege.Book.Original133

/- §§68–69、73、107。由等数配对考察替换。下文另用有首项的单向序列构成数外延。 -/
namespace PhilosophyLean.Frege.Book.Independent
open PhilosophyLean.Frege ExtensionTest ObjectModel
variable {A : Type} {F G T : A → Prop}

theorem reflMatch (F : A → Prop) : Equinumerous F F :=
  ⟨graph id (fun h => h) (fun x => ⟨x,rfl⟩)⟩
theorem symmMatch (fg : Equinumerous F G) : Equinumerous G F :=
  fg.elim fun h => ⟨h.reverse⟩
theorem chainMatch (fg : Equinumerous F G) (gt : Equinumerous G T) : Equinumerous F T :=
  fg.elim fun h => gt.elim fun k => ⟨h.compose k⟩

/-- §73, pp. 85–86, §107, p. 117. For necessity compare F with itself. For sufficiency compose
the given pairing in either direction. -/
theorem sameComparisonsOfNumber :
    ∀ (A : Type) (F G : A → Prop), (∀ (H : A → Prop), (Equinumerous H F) ↔ (Equinumerous H G)) ↔
      (Equinumerous F G) := by
  intro A F G
  constructor
  · exact fun h => (h F).mp (reflMatch F)
  · exact fun fg H => ⟨fun hf => chainMatch hf fg,fun hg => chainMatch hg (symmMatch fg)⟩

/-- §§65, 107, pp. 76–77, 116–117. The test is restricted to number identities, the starting
point recalled in §107. The justification uses the composition of one-to-one correspondences. -/
theorem substitutionInNumberIdentities :
    ∀ (A : Type) (C : (Counting A A)) (F G : A → Prop), (Equinumerous F G) ↔ (∀ (H : A → Prop),
      (Counting.count C H) = (Counting.count C F) ↔ (Counting.count C H) = (Counting.count C G)) := by
  intro A C F G
  rw [← sameComparisonsOfNumber A F G]
  constructor
  · intro h H
    exact (C.criterion H F).trans ((h H).trans (C.criterion H G).symm)
  · intro h H
    exact (C.criterion H F).symm.trans ((h H).trans (C.criterion H G))

/-- 明列所加结构。没有给每个概念指定一个数，也没有给外延指定代码。
全体性质上的归纳已经很强，不能说它来自 §§68、107。 -/
structure Ray (A : Type) where
  root : A
  step : A → A
  cancel : ∀ x y, step x = step y → x = y
  missed : ∀ x, step x ≠ root
  exhaust : ∀ P : A → Prop, P root → (∀ x, P x → P (step x)) → ∀ x, P x

namespace Ray
variable (L : Ray A)
def before (t x : A) := Follows (fun a b => L.step a = b) t x
def sectionAt (a t : A) := a = L.root ∨ ∃ x, a = L.step x ∧ L.before t x
def read (a : A) (F : A → Prop) := Equinumerous F (L.sectionAt a)

/- 以下才用元语言的 Nat 验证上述定义。 -/
def pos : Nat → A
  | 0 => L.root
  | n+1 => L.step (pos n)
theorem posInj {m n} (e : L.pos m = L.pos n) : m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => exact False.elim (L.missed _ e.symm)
  | succ m ih =>
    cases n with
    | zero => exact False.elim (L.missed _ e)
    | succ n => exact congrArg Nat.succ (ih (L.cancel _ _ e))

theorem posOnto : ∀ a, ∃ n, L.pos n = a :=
  L.exhaust (fun a => ∃ n, L.pos n = a) ⟨0,rfl⟩
    (by rintro _ ⟨n,rfl⟩; exact ⟨n+1,rfl⟩)

theorem beforeIff (i j : Nat) : L.before (L.pos i) (L.pos j) ↔ i < j := by
  constructor
  · intro h
    obtain ⟨n,lt,e⟩ := h (fun t => ∃ n, i < n ∧ L.pos n = t)
      (fun _ e => ⟨i+1,Nat.lt_succ_self _,e⟩)
      (by rintro _ _ ⟨n,lt,rfl⟩ r; exact ⟨n+1,Nat.lt_succ_of_lt lt,r⟩)
    exact L.posInj e ▸ lt
  · intro lt
    induction j with
    | zero => exact False.elim (Nat.not_lt_zero _ lt)
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | h
      · exact edge rfl
      · exact followStep (ih h) rfl

def full : Nat → Prop := fun _ => True
def cut (n i : Nat) := i < n
def model : Nat → Nat → Prop
  | 0 => full
  | n+1 => cut n

theorem sectionTest (k : Nat) : (fun i => L.sectionAt (L.pos k) (L.pos i)) = model k := by
  funext i
  apply propext
  cases k with
  | zero => exact ⟨fun _ => True.intro,fun _ => Or.inl rfl⟩
  | succ n =>
    constructor
    · rintro (e|⟨x,e,h⟩)
      · exact False.elim (L.missed _ e)
      · have ex : L.pos n = x := L.cancel _ _ e
        exact (L.beforeIff i n).mp (ex.symm ▸ h)
    · exact fun h => Or.inr ⟨_,rfl,(L.beforeIff i n).mpr h⟩

def pull (F : A → Prop) (n : Nat) := F (L.pos n)
def transport (F : A → Prop) : Matching (Subtype (L.pull F)) (Subtype F) :=
  graph (fun t => ⟨L.pos t.val,t.property⟩)
    (fun e => subEquality (L.posInj (congrArg Subtype.val e)))
    (by rintro ⟨x,h⟩; obtain ⟨i,rfl⟩ := L.posOnto x; exact ⟨⟨i,h⟩,rfl⟩)
theorem atIndex (k : Nat) (F : A → Prop) :
    L.read (L.pos k) F ↔ Equinumerous (L.pull F) (model k) := by
  rw [← L.sectionTest k]
  constructor
  · rintro ⟨h⟩
    exact ⟨((L.transport F).compose h).compose (L.transport _).reverse⟩
  · rintro ⟨h⟩
    exact ⟨((L.transport F).reverse.compose h).compose (L.transport (L.sectionAt (L.pos k)))⟩

theorem deleteTop (n : Nat) : without (cut (n+1)) n = cut n := by
  funext x
  apply propext
  simp only [without,cut]
  omega

theorem noEmpty {G : Nat → Prop} {x} (h : G x) : ¬Equinumerous (cut 0) G := by
  rintro ⟨m⟩
  obtain ⟨y,_⟩ := m.hasLeft ⟨x,h⟩
  exact Nat.not_lt_zero _ y.property

theorem distinctCuts {m n} (h : Equinumerous (cut m) (cut n)) : m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => exact False.elim (noEmpty (G := cut (n+1)) (x := n) (Nat.lt_succ_self n) h)
  | succ m ih =>
    cases n with
    | zero => exact False.elim (noEmpty (G := cut (m+1)) (x := m) (Nat.lt_succ_self m) (symmMatch h))
    | succ n =>
      have q := cancelPoint (F := cut (m+1)) (G := cut (n+1))
        (Nat.lt_succ_self m) (Nat.lt_succ_self n) h
      rw [deleteTop,deleteTop] at q
      exact congrArg Nat.succ (ih q)

theorem wholeMatch {F : Nat → Prop} (u : Unbounded F) : Equinumerous F full :=
  ⟨(enumeration u).reverse.compose (enumeration (F := full) (fun k => ⟨k,True.intro,Nat.le_refl _⟩))⟩

theorem infiniteNotCut (n : Nat) : ¬Equinumerous (cut n) full := by
  induction n with
  | zero => exact noEmpty (x := 0) True.intro
  | succ n ih =>
    intro h
    have q := cancelPoint (F := cut (n+1)) (G := full) (a := n) (b := 0)
      (Nat.lt_succ_self _) True.intro h
    rw [deleteTop] at q
    exact ih (chainMatch q (wholeMatch (fun k => ⟨k+1,⟨True.intro,Nat.succ_ne_zero _⟩,Nat.le_succ _⟩)))

theorem uniqueIndex {k l} (h : Equinumerous (model k) (model l)) : k = l := by
  cases k <;> cases l
  · rfl
  · exact False.elim (infiniteNotCut _ (symmMatch h))
  · exact False.elim (infiniteNotCut _ h)
  · exact congrArg Nat.succ (distinctCuts h)

theorem boundedCut {F : Nat → Prop} (n : Nat) (b : ∀ x, F x → x < n) :
    ∃ k, Equinumerous F (cut k) := by
  induction n generalizing F with
  | zero =>
    have eq : F = cut 0 := funext fun x => propext
      ⟨b x,fun bad => False.elim (Nat.not_lt_zero x bad)⟩
    rw [eq]
    exact ⟨0,reflMatch _⟩
  | succ n ih =>
    by_cases h : F n
    · obtain ⟨k,e⟩ := ih (F := without F n) (by
        intro x hx
        have l := b x hx.1
        have d := hx.2
        omega)
      refine ⟨k+1,restorePoint (b := k) h (Nat.lt_succ_self _) ?_⟩
      rw [deleteTop]
      exact e
    · apply ih
      intro x fx
      have l := b _ fx
      have d : x ≠ n := fun e => h (e ▸ fx)
      omega

theorem findIndex (F : Nat → Prop) : ∃ k, Equinumerous F (model k) := by
  by_cases u : Unbounded F
  · exact ⟨0,wholeMatch u⟩
  · have bounded : ∃ n, ∀ x, F x → x < n := by
      apply Classical.byContradiction
      intro no
      apply u
      intro k
      apply Classical.byContradiction
      intro miss
      exact no ⟨k,fun x h => Nat.lt_of_not_ge (fun l => miss ⟨x,h,l⟩)⟩
    obtain ⟨n,b⟩ := bounded
    obtain ⟨k,e⟩ := boundedCut n b
    exact ⟨k+1,e⟩

theorem member (F : A → Prop) (x : A) :
    L.read x = numberExtension F ↔ L.read x F := by
  constructor
  · intro h
    rw [h]
    exact reflMatch F
  · intro h
    exact (equalNumberExtensions h).symm

theorem independentReading : Represents L.read := by
  intro F
  obtain ⟨k,e⟩ := findIndex (L.pull F)
  refine ⟨L.pos k,(L.member _ _).mpr ((L.atIndex _ _).mpr e),?_⟩
  intro b hb
  obtain ⟨j,rfl⟩ := L.posOnto b
  have t := (L.atIndex _ _).mp ((L.member _ _).mp hb)
  exact congrArg L.pos (uniqueIndex (chainMatch (symmMatch t) e))

theorem countAfterReading : ∃ K : Counting A A, ∀ F x,
    K.count F = x ↔ Equinumerous F (L.sectionAt x) := by
  obtain ⟨K,h⟩ := (fixedReading L.read).mp L.independentReading
  exact ⟨K,fun F x => (h F x).trans
    ((Other.mixedExtent F (L.read x)).symm.trans (eq_comm.trans (L.member F x)))⟩

end Ray

end PhilosophyLean.Frege.Book.Independent

namespace PhilosophyLean.Frege.Book.Independent.Ray
open PhilosophyLean.Frege
variable {A : Type} (L : Ray A)

/-- 新读法的“全体”由首项代表，零由它的直接后项代表。再次
按 §77 以这个零为对象组成单例，可算出一，不必事先给它取名。 -/
theorem locateValues : ∃ K : Counting A A, K.count (fun _ => True) = L.root ∧
    K.zero = L.step L.root ∧ one K = L.step (L.step L.root) ∧
    ∀ a, ∃ F, K.count F = a := by
  obtain ⟨K,h⟩ := L.countAfterReading
  have mt : L.sectionAt (L.pos 1) = (fun x => x ≠ x) := by
    funext a
    obtain ⟨i,rfl⟩ := L.posOnto a
    have e := congrFun (L.sectionTest 1) i
    exact e.trans (propext ⟨fun j => False.elim (Nat.not_lt_zero i j),fun ne => False.elim (ne rfl)⟩)
  have first : L.sectionAt (L.pos 2) = (fun x => x = L.root) := by
    funext a
    obtain ⟨i,rfl⟩ := L.posOnto a
    have e := congrFun (L.sectionTest 2) i
    apply e.trans
    apply propext
    change i < 1 ↔ L.pos i = L.pos 0
    exact ⟨fun l => congrArg L.pos (by omega), fun m => by have := L.posInj m; omega⟩
  have z : K.zero = L.step L.root := by
    change K.count _ = L.pos 1
    rw [← mt]
    exact (h _ _).mpr (reflMatch _)
  refine ⟨K,?_,z,?_,fun a => ⟨_,(h _ _).mpr (reflMatch _)⟩⟩
  · apply (h _ _).mpr
    have e : L.sectionAt L.root = (fun _ => True) :=
      funext fun _ => propext ⟨fun _ => True.intro,fun _ => Or.inl rfl⟩
    rw [e]
    exact reflMatch _
  · have oneAt := K.singletonStep L.root
    have e : K.count (fun x => x = L.root) = L.pos 2 := by
      rw [← first]
      exact (h _ _).mpr (reflMatch _)
    exact (afterZero K oneAt).symm.trans e

/-- §§76, 82–83, pp. 89, 94–96, model. Delete term n from the segment of length n + 1. The two
counts now stand in exactly the relation of §76. -/
theorem sectionSuccessor :
    ∀ (A : Type) (L : (Ray A)) (K : (Counting A A)), (∀ (F : A → Prop) (x : A), (Counting.count K
      F) = x ↔ (Equinumerous F ((sectionAt L x)))) → (∀ (n : Nat), (Counting.Next K ((pos L (n +
      1))) ((pos L (n + 2))))) := by
  intro A L K bySection n
  have mem (j i : Nat) : L.sectionAt (L.pos (j+1)) (L.pos i) ↔ i < j :=
    Iff.of_eq (congrFun (L.sectionTest (j+1)) i)
  have del : without (L.sectionAt (L.pos (n+2))) (L.pos n) = L.sectionAt (L.pos (n+1)) := by
    funext x
    obtain ⟨i,rfl⟩ := L.posOnto x
    apply propext
    have eq : L.pos i = L.pos n ↔ i = n := ⟨L.posInj,congrArg L.pos⟩
    simp only [without,mem,ne_eq,eq]
    omega
  refine ⟨_,L.pos n,(mem (n+1) n).mpr (Nat.lt_succ_self _),?_,(bySection _ _).mpr (reflMatch _)⟩
  rw [del]
  exact (bySection _ _).mpr (reflMatch _)


/-- §§76, 83–84, pp. 89, 95–97, model. A finite initial segment followed by an extra term
realizes §76. Thus every position after the root is finite. Apply §84 to exclude those
positions for the number of finite numbers. -/
theorem finiteNumbersAtRoot :
    ∀ (A : Type) (L : (Ray A)) (K : (Counting A A)), (∀ (F : A → Prop) (x : A), (Counting.count K
      F) = x ↔ (Equinumerous F ((sectionAt L x)))) → (Counting.count K ((Counting.Finite K))) =
      (root L) ∧ (Counting.Next K ((root L)) ((root L))) ∧ ¬(Counting.Finite K ((root L))) := by
  intro A L K bySection
  have finite (n : Nat) : K.Finite (L.pos (n+1)) := by
    induction n with
    | zero =>
      have z : L.pos 1 = K.zero := by
        have e := (bySection _ (L.pos 1)).mpr (reflMatch _)
        apply e.symm.trans
        apply (K.zeroIff _).mpr
        intro x hx
        obtain ⟨i,rfl⟩ := L.posOnto x
        exact Nat.not_lt_zero i ((Iff.of_eq (congrFun (L.sectionTest 1) i)).mp hx)
      rw [z]
      exact Or.inl rfl
    | succ n ih => exact K.finiteNext ih (sectionSuccessor A L K bySection n)
  have inf := infiniteCount K
  have e : K.count K.Finite = L.root := by
    obtain ⟨n,h⟩ := L.posOnto (K.count K.Finite)
    cases n with
    | zero => exact h.symm
    | succ n => exact False.elim (inf.2 (h ▸ finite n))
  rw [e] at inf
  exact ⟨e,inf⟩
end PhilosophyLean.Frege.Book.Independent.Ray

/-!
§§95–101、104、109。弗雷格要求的再认条件。以下构造为补试，不归作他的证明。
用前文非负分数的写法。无理数例借本项目罗素 VII 的正有理段作现代模型，
不对两书的历史关系作推断。
-/
namespace PhilosophyLean.Frege.Book.NewNumbers
open Other PhilosophyLean.Russell.Book.Expansion

abbrev Pair := Nat × Nat
def den (p : Pair) := p.2 + 1
def add (p q : Pair) : Pair := (p.1*den q + q.1*den p,den p*den q - 1)
def mul (p q : Pair) : Pair := (p.1*q.1,den p*den q - 1)
def image (p : Pair) := Context.extent ratioEq p
theorem sameImage (p q : Pair) : image p = image q ↔ p.1*den q = q.1*den p :=
  (fractionExtent p q).symm
theorem denominator (p q : Pair) : den (add p q) = den p*den q ∧ den (mul p q) = den p*den q := by
  have l : 0 < (p.2+1)*(q.2+1) := Nat.mul_pos (Nat.succ_pos p.2) (Nat.succ_pos q.2)
  simp only [add,mul,den]
  omega
theorem changeNames {p q s t : Pair} (a : image p = image s) (b : image q = image t) :
    image (add p q) = image (add s t) ∧ image (mul p q) = image (mul s t) := by
  rw [sameImage] at a b
  rw [sameImage,sameImage,(denominator p q).1,(denominator s t).1,
    (denominator p q).2,(denominator s t).2]
  simp only [add,mul,Nat.add_mul]
  constructor
  · have agree : ∀ x y z t : Nat, x = z → y = t → x+y = z+t := by
      rintro _ _ _ _ rfl rfl
      rfl
    apply agree
    · calc
        _ = (p.1*den s)*(den q*den t) := by ac_rfl
        _ = _ := by rw [a]; ac_rfl
    · calc
        _ = (q.1*den t)*(den p*den s) := by ac_rfl
        _ = _ := by rw [b]; ac_rfl
  · calc
      _ = (p.1*den s)*(q.1*den t) := by ac_rfl
      _ = _ := by rw [a,b]; ac_rfl

theorem oldFraction (p : Pair) (n : Nat) :
    image p = image (n,0) ↔ p.1 = n*den p := by
  rw [sameImage]
  simp [den]

def diff (p : Pair) : Int := (p.1 : Int) - p.2
def sameDiff (p q : Pair) := p.1 + q.2 = q.1 + p.2
def addDiff (p q : Pair) : Pair := (p.1+q.1,p.2+q.2)
theorem differences (p q : Pair) :
    (sameDiff p q ↔ diff p = diff q) ∧ diff (addDiff p q) = diff p + diff q ∧
    (∀ n : Nat, diff p = n ↔ p.1 = n+p.2) ∧
    (∀ x : Int, x + p.2 = p.1 ↔ x = diff p) := by
  simp only [diff,sameDiff,addDiff]
  refine ⟨by omega,by omega,fun _ => by omega,fun _ => by omega⟩

theorem differenceExtent : Context.presents sameDiff (Context.extent sameDiff) :=
  (Context.directionTest _).mpr (Context.necessary (d := diff) (fun p q => (differences p q).1))
theorem negativeSolution :
    Context.extent sameDiff (2,3) = Context.extent sameDiff (0,1) ∧
    (∀ n : Nat, diff (2,3) ≠ n) ∧ (∀ x : Int, x + 3 = 2 ↔ x = diff (2,3)) := by
  refine ⟨(differenceExtent _ _).mp (by rfl),?_,(differences (2,3) (0,1)).2.2.2⟩
  intro n h
  have eq := ((differences (2,3) (0,1)).2.2.1 n).mp h
  simp at eq

/-- 比较一个差和一个非负分数，不先把两类表示当成不交。 -/
theorem mixedDifference (p q : Pair) : (∃ n : Nat, diff p = n ∧ image q = image (n,0)) ↔
    q.1 + p.2 * den q = p.1 * den q := by
  constructor
  · rintro ⟨n,e,h⟩
    rw [(oldFraction _ _).mp h,((differences p p).2.2.1 n).mp e,Nat.add_mul]
  · intro h
    have le : p.2 ≤ p.1 := by
      apply Nat.le_of_not_gt
      intro lt
      have l := Nat.mul_lt_mul_of_pos_right lt (show 0 < den q from Nat.succ_pos _)
      omega
    refine ⟨p.1-p.2,((differences p p).2.2.1 _).mpr (by omega),(oldFraction _ _).mpr ?_⟩
    apply Nat.add_right_cancel (m := p.2 * den q)
    rw [h,← Nat.add_mul,Nat.sub_add_cancel le]

def toCut (p : Pair) : Cut lt :=
  if h : 0 < p.1 then rationalCut (atRatio ⟨p.1,den p,h,Nat.succ_pos _⟩) else emptyCut

theorem positiveNonempty (r : Point) : rationalCut r ≠ emptyCut := by
  intro e
  obtain ⟨x,hx⟩ := (pointOpen r).1
  exact (show (rationalCut r).val x from hx) |> fun hx => (show emptyCut.val x from e ▸ hx)

theorem onRationals (x y : Point) : rationalCut x = rationalCut y ↔ x = y := by
  refine ⟨?_,congrArg rationalCut⟩
  intro e
  apply Classical.byContradiction
  intro ne
  rcases pointSerial.connected _ _ ne with l|l
  · have t := (preservesOrder _ _).mpr l
    rw [e] at t
    exact (partSerial pointSerial).diverse _ t
  · have t := (preservesOrder _ _).mpr l
    rw [e] at t
    exact (partSerial pointSerial).diverse _ t

theorem cutIdentity (p q : Pair) : toCut p = toCut q ↔ image p = image q := by
  rw [sameImage,toCut,toCut]
  split <;> rename_i hp <;> split <;> rename_i hq
  · rw [onRationals,pointEq]
  · have z : q.1 = 0 := by omega
    have pos := Nat.mul_pos hp (show 0 < den q from Nat.succ_pos _)
    exact iff_of_false (positiveNonempty _) (by rw [z,Nat.zero_mul]; omega)
  · have z : p.1 = 0 := by omega
    have pos := Nat.mul_pos hq (show 0 < den p from Nat.succ_pos _)
    exact iff_of_false (Ne.symm (positiveNonempty _)) (by rw [z,Nat.zero_mul]; omega)
  · simp [show p.1 = 0 by omega,show q.1 = 0 by omega]

theorem irrationalWitness : (∀ p, rootCut ≠ toCut p) ∧
    values times rootCut rootCut = (toCut (2,0)).val := by
  constructor
  · intro p
    unfold toCut
    split
    · exact fun e => rootAsLimit.2 ⟨_,e⟩
    · intro e
      have h : rootCut.val unity := lowerTest.mpr (by decide)
      rw [e] at h
      exact h
  · exact rootSquared

variable {K B : Type} (D : ScalarRules K)
def fregeProduct (p q : K × K) :=  -- §100，111 页，ad + bc。罗素第 75 页次序是 ad + cb。
  (D.sub (D.mul p.1 q.1) (D.mul p.2 q.2), D.add (D.mul p.1 q.2) (D.mul p.2 q.1))
theorem complexReading (right : ∀ x, D.mul x D.unit = x)
    (neg : ∀ x, D.sub D.zero (D.sub D.zero x) = x)
    (encode : K × K → B) (timesB : B → B → B)
    (product : ∀ x y, encode (fregeProduct D x y) = timesB (encode x) (encode y))
    (real : ∀ x y, encode x = encode y → x.1 = y.1) :
    (∀ x y, encode x = encode y ↔ x = y) ∧
    (∀ p a, encode p = encode (realCopy D a) ↔ p.1 = a ∧ p.2 = D.zero) := by
  have faithful (x y : K × K) (e : encode x = encode y) : x = y := by
    let i := imagCopy D D.unit
    have h := real (fregeProduct D x i) (fregeProduct D y i) (by rw [product,product,e])
    simp only [i,imagCopy,fregeProduct,D.mulZero,right] at h
    exact Prod.ext (real _ _ e) ((neg _).symm.trans ((congrArg (D.sub D.zero) h).trans (neg _)))
  refine ⟨fun x y => ⟨faithful x y,congrArg encode⟩,?_⟩
  intro p a
  exact ⟨fun e => ⟨congrArg Prod.fst (faithful _ _ e),congrArg Prod.snd (faithful _ _ e)⟩,
    fun h => congrArg encode (Prod.ext h.1 h.2)⟩

/-- §§100–101, p. 111, conditional calculation. Only the extraction of the real equation from
the complex one is formalized. The notation c(n), s(n) stands for the two coordinates, and the
complex identity remains a premise. -/
theorem cosineMultipleStep :
    ∀ (K B : Type) (D : (ScalarRules K)) (encode : K × K → B) (timesB : B → B → B) (c s : Nat →
      K), (∀ (x y : K × K), (encode ((fregeProduct D x y))) = (timesB ((encode x)) ((encode y))))
      → (∀ (x y : K × K), (encode x) = (encode y) → (Prod.fst x) = (Prod.fst y)) → (∀ (n : Nat),
      (encode (((c (n + 1)) , (s (n + 1))))) = (timesB ((encode (((c n) , (s n))))) ((encode (((c
      1) , (s 1))))))) → (∀ (n : Nat), (c (n + 1)) = (ScalarRules.sub D ((ScalarRules.mul D ((c
      n)) ((c 1)))) ((ScalarRules.mul D ((s n)) ((s 1)))))) := by
  intro K B D encode timesB c s product real mult n
  have expr := (mult n).trans (product (c n,s n) (c 1,s 1)).symm
  exact real _ _ expr

/-- §104 回到 §68。把已指定的混合比较交给任意共同对象域。
同一关系的自反及“同与第三者相同”足够给出外延解释；若要求旧名
的指称也不变，所有已有比较必须已经符合旧名的同一性。 -/
theorem mixedTest {O N : Type} (names : O → B) (R : Sum O N → Sum O N → Prop) :
    (∃ d : Sum O N → Sum B (Sum O N → Prop), Context.presents R d ∧
      ∀ a, d (.inl a) = .inl (names a)) ↔
    Context.conditions R ∧ ∀ a b, R (.inl a) (.inl b) ↔ names a = names b := by
  constructor
  · rintro ⟨d,h,old⟩
    refine ⟨Context.necessary h,fun a b => ?_⟩
    rw [h,old,old,Sum.inl.injEq]
  · rintro ⟨good,old⟩
    let E := Context.extent R
    have repr : Context.presents R E := (Context.directionTest _).mpr good
    let seen := fun t => ∃ a, E t = E (.inl a)
    letI := Classical.propDecidable
    let value : (Sum O N → Prop) → Sum B (Sum O N → Prop) :=
      fun e => if h : ∃ a, e = E (.inl a) then .inl (names (Classical.choose h)) else .inr e
    have atOld (t) (a) (e : E t = E (.inl a)) : value (E t) = .inl (names a) := by
      have hit : ∃ b, E t = E (.inl b) := ⟨_,e⟩
      simp only [value,dif_pos hit,Sum.inl.injEq]
      exact (old _ _).mp ((repr _ _).mpr ((Classical.choose_spec hit).symm.trans e))
    have fresh (t) (h : ¬seen t) : value (E t) = .inr (E t) := dif_neg h
    refine ⟨fun t => value (E t),fun x y => ?_,fun a => atOld _ a rfl⟩
    rw [repr]
    refine ⟨congrArg value,?_⟩
    intro eq
    change value (E x) = value (E y) at eq
    by_cases hx : seen x
    · obtain ⟨a,ea⟩ := hx
      rw [atOld _ a ea] at eq
      by_cases hy : seen y
      · obtain ⟨b,eb⟩ := hy
        rw [atOld _ b eb] at eq
        exact ea.trans (((repr _ _).mp ((old a b).mpr (Sum.inl.inj eq))).trans eb.symm)
      · rw [fresh _ hy] at eq
        contradiction
    · rw [fresh _ hx] at eq
      by_cases hy : seen y
      · obtain ⟨b,eb⟩ := hy
        rw [atOld _ b eb] at eq
        contradiction
      · rw [fresh _ hy] at eq
        exact Sum.inr.inj eq

end PhilosophyLean.Frege.Book.NewNumbers

/- §§11–17。感觉引发思考、证明所引的事实、记号的应用。 -/
namespace PhilosophyLean.Frege.Book.Discovery
open Context Concepts
variable {A B N : Type}

/-- §§11, 17, 77, pp. 17, 23, 90–91. Only statements reporting the observations can be cited
in this representation. The sensory events themselves belong to the account of discovery. -/
theorem occasionsOutsideTheProof :
    ∀ (P : Type) (S : (Calculus P)) (p : P) (report : P → Prop), (∀ (q : P), (report q) →
      (Calculus.initial S q) = (some Origin.fact)) → (Apriori S p) → (∃ (t : (ProofTree S p)),
      (restsOn (fun (q : P) => ¬report q) t)) := by
  intro P S p report fact a
  obtain ⟨t,h⟩ := a
  exact ⟨t,fun q c r => h q c (fact q r)⟩

open Series (Marks satisfies)

/-- §§12–13, pp. 18–20, cf. §88, p. 100. This narrows the representative role in §13 to a
class of predicates. It uses the conjunctions and disjunctions mentioned in §88 and the
footnote there. -/
theorem propertiesOfAnArbitraryPoint :
    ∀ (A I : Type) (mark : I → A → Prop) (x : A), (∀ (i : I) (y : A), (mark i x) ↔ (mark i y)) →
      (∀ (m : (Marks I)), (satisfies mark x m) ↔ (∀ (y : A), (satisfies mark y m))) := by
  intro A I mark x same m
  exact ⟨fun h y => (Series.sameMarks mark x y (fun i => same i y) m).mp h,fun h => h x⟩

/-- §10, pp. 14–15, §13, p. 20. Frege quotes Leibniz on even numbers and triangular numbers in
§10. Comparing these two properties makes concrete the qualification in §13 about a number
representing others. -/
theorem triangularThreeAndSix :
    3 = 1 + 2 ∧ 6 = 1 + 2 + 3 ∧ (∃ (n : Nat), 6 = n + n) ∧ ¬(∃ (n : Nat), 3 = n + n) := by
  refine ⟨rfl,rfl,⟨3,rfl⟩,?_⟩
  rintro ⟨n,h⟩
  omega

/-- §14, pp. 20–21. This gives a sufficient semantic condition for the independence argument.
Providing an interpretation for a particular geometry is a separate part of such an argument. -/
theorem independenceOfAGeometricAxiom :
    ∀ (P : Type) (S : (Calculus P)) (other v : P → Prop) (p : P), (∀ (q : P), (Calculus.initial S
      q) = (some Origin.logic) → (v q)) → (∀ (a b q : P), (Calculus.introduces S a b q) → (v a) →
      (v b) → (v q)) → (∀ (a b q : P), (Calculus.combines S a b q) → (v a) → (v b) → (v q)) → (∀
      (q : P), (other q) → (v q)) → ¬v p → ¬(grounded S (fun (q : P) => (Calculus.initial S q) =
      (some Origin.logic) ∨ (other q)) p) := by
  intro P S other v p logic defn combine ok bad
  rintro ⟨t,h⟩
  apply bad
  exact Admission.factsAsConditions P S v p t logic defn combine
    (fun q c nonlogical => ok q ((h q c).resolve_left nonlogical))

/-- §16 回读 §§59–61。给两类词换记号，沿整句递归。
包括一侧为普通名字的等式。 -/
def renameTerm {X Y : Type} (g : A → X) (h : N → Y) : Sum A N → Sum X Y
  | .inl x => .inl (g x)
  | .inr n => .inr (h n)

def change {X Y : Type} (g : A → X) (h : N → Y) : Sentence A N → Sentence X Y
  | .eq l r => .eq (renameTerm g h l) (renameTerm g h r)
  | .absurd => .absurd
  | .imp p q => .imp (change g h p) (change g h q)

theorem changeTruth {X Y : Type} (g : A → X) (h : N → Y) (u : X → B) (v : Y → B)
    (p : Sentence A N) :
    truth u v (change g h p) ↔ truth (u ∘ g) (v ∘ h) p := by
  induction p with
  | eq l r => cases l <;> cases r <;> exact Iff.rfl
  | absurd => exact Iff.rfl
  | imp p q l r => exact ⟨fun f x => r.mp (f (l.mpr x)),fun f x => r.mpr (f (l.mp x))⟩

/-- §§58–60, pp. 70–72, using §§74–75, pp. 87–89. The predicate concerns visibility at the
time of the judgment. A cloudy sky is Frege’s example of an image that might prompt this
judgment, not one of its logical constituents. -/
theorem noVisibleStars :
    ∀ (A B : Type) (C : (Counting A B)) (star visible : A → Prop), (Counting.count C (fun (x : A)
      => (star x) ∧ (visible x))) = (Counting.zero C) ↔ (∀ (x : A), (star x) → ¬visible x) := by
  intro A B C star visible
  rw [C.zeroIff]
  exact ⟨fun h x s v => h x ⟨s,v⟩,fun h x t => h x t.1 t.2⟩

/-- §31, pp. 41–42, using §§55–56, pp. 67–68. The predicates are restricted to the incidents
Frege describes. The statement identifies what the two cases have in common. Frege’s doubt
about the animal’s awareness of it remains a judgment about the animal. -/
theorem oneDogAndOneCat :
    ∀ (Animal : Type) (bites chased : Animal → Prop) (dog cat : Animal), dog ≠ cat → (∀ (x :
      Animal), (bites x) ↔ x = dog) → (∀ (x : Animal), (chased x) ↔ x = cat) → bites ≠ chased ∧
      (says 1 bites) ∧ (says 1 chased) ∧ (Equinumerous bites chased) := by
  intro Animal bites chased dog cat diff first second
  have eq₁ : bites = (fun x => x = dog) := funext fun x => propext (first x)
  have eq₂ : chased = (fun x => x = cat) := funext fun x => propext (second x)
  rw [eq₁,eq₂]
  refine ⟨fun eq => diff ((Iff.of_eq (congrFun eq dog)).mp rfl),
    ⟨dog,rfl,fun _ h => h.2 h.1⟩,⟨cat,rfl,fun _ h => h.2 h.1⟩,?_⟩
  have e := (extensionCounting Animal).oneIff cat (fun x => x = dog)
  exact ((extensionCounting Animal).criterion _ _).mp
    (e.mpr ⟨⟨dog,rfl⟩,fun _ _ a b => a.trans b.symm⟩)

/-- §44，补一个允许逐步留下记录的算法。后来的同一对象若已经出现，
就不再增添。元语言中的相等判定是这个算法额外所需的能力。 -/
def record [DecidableEq A] : List A → List A
  | [] => []
  | a :: l => if a ∈ record l then record l else a :: record l

theorem asMember (l : List A) (a : A) : entries l a ↔ a ∈ l := by
  induction l with
  | nil => simp [entries]
  | cons y l ih => simp [entries,ih]

theorem recordTest [DecidableEq A] (l : List A) :
    once (record l) ∧ entries (record l) = entries l := by
  induction l with
  | nil => exact ⟨True.intro,rfl⟩
  | cons a l ih =>
    rw [record]
    split
    · rename_i old
      have ha := (asMember _ _).mpr old
      rw [ih.2] at ha
      refine ⟨ih.1,ih.2.trans (funext fun x => propext ?_)⟩
      exact ⟨Or.inr,fun h => h.elim (fun e => e.symm ▸ ha) id⟩
    · rename_i fresh
      exact ⟨⟨fun h => fresh ((asMember _ _).mp h),ih.1⟩,
        funext fun _ => by simp only [entries,ih.2]⟩

theorem recordLength [DecidableEq A] (K : Counting A B) (l k : List A) :
    (record l).length = (record k).length ↔ K.count (entries l) = K.count (entries k) := by
  rw [← (countByStrokes K (recordTest l).1 (recordTest k).1),
    (recordTest l).2,(recordTest k).2]

/-- §54。固定四个字母位置。按字母各成一组，按音节合成一组。
表示同一批位置的两个概念都覆盖所有位置，只有后者可以说“一”。 -/
theorem wordZahl :
    ∃ letters syllables : (Fin 4 → Prop) → Prop,
    (∀ x, (∃ F, letters F ∧ F x) ∧ (∃ F, syllables F ∧ F x)) ∧
    ¬says 1 letters ∧ says 1 syllables ∧
    ∀ F, letters F → ¬syllables F := by
  let all := fun _ : Fin 4 => True
  let single := fun x : Fin 4 => fun y => y = x
  refine ⟨fun F => ∃ x, F = single x,fun F => F = all,
    fun x => ⟨⟨_,⟨x,rfl⟩,rfl⟩,⟨_,rfl,True.intro⟩⟩,?_,
    ⟨_,rfl,fun _ h => h.2 h.1⟩,?_⟩
  · intro h
    have e := ((saysOne _).mp h).2 _ _ ⟨0,rfl⟩ ⟨1,rfl⟩
    exact (show (0 : Fin 4) ≠ 1 by decide) ((Iff.of_eq (congrFun e 0)).mp rfl)
  · rintro _ ⟨x,rfl⟩ h
    have eq (t) : t = x := (Iff.of_eq (congrFun h t)).mpr True.intro
    exact (show (0 : Fin 4) ≠ 1 by decide) ((eq 0).trans (eq 1).symm)
end PhilosophyLean.Frege.Book.Discovery

namespace PhilosophyLean.Russell.Book.Infinite
open PhilosophyLean.Frege PhilosophyLean.Frege.Book PhilosophyLean.Frege.Book.ObjectModel
open PhilosophyLean.Russell.Book.Kinds PhilosophyLean.Russell.Book.Likeness
open PhilosophyLean.Russell.Book.Expansion
universe u v w
variable {A : Type u} {B : Type v} {C : Type w}
variable {F G : A → Prop} {R : A → A → Prop}

/- VIII 1–5。把“不等于自己的后继”与后继消去分开。
   反向利用类的后继定义。若有归纳数没有代表，它就等于空簇，后继也空。 -/
def Practical (A : Type u) :=
  ∀ n : Bundle A, InductiveNumber n → increment n ≠ n

theorem peanoNoFixed (H : Arithmetic A) (x : A) (hx : H.numbers x) : H.succ x ≠ x := by
  obtain ⟨i,rfl⟩ := H.termOnto x hx
  exact fun e => Nat.succ_ne_self i (H.termInj (i:=i+1) (j:=i) e)

theorem practicalWitness (p : Practical A) {n : Bundle A} (h : InductiveNumber n) :
    ∃ F, n F := by
  apply Classical.byContradiction
  intro miss
  apply p n h
  funext F
  exact propext ⟨fun ⟨a,_,k⟩ => False.elim (miss ⟨_,k⟩),fun k => False.elim (miss ⟨F,k⟩)⟩

theorem practicalCancel (p : Practical A) {n m : Bundle A}
    (hn : InductiveNumber n) (hm : InductiveNumber m) (e : increment n = increment m) :
    n = m := by
  obtain ⟨F,f⟩ := practicalWitness p (inductiveStep hn)
  have g : increment m F := e ▸ f
  obtain ⟨a,fa,na⟩ := f
  obtain ⟨b,fb,mb⟩ := g
  have same : Equinumerous F F := equinumerousOfEqualNumberExtensions rfl
  have ma := (inductiveRigid hm).1 _ _ mb (cancelPoint fa fb same)
  have rep {k : Bundle A} (hk : InductiveNumber k) {G} (gk : k G) :
      k = numberExtension G := by
    apply hk (fun j => ∀ H, j H → j = numberExtension H) _ _ G gk
    · exact fun H hh => ((classTest _ H).mp hh).symm
    · rintro i ih H ⟨x,hx,h⟩
      rw [ih _ h,incrementRealized _ x (fun z => z.2 rfl)]
      apply congrArg numberExtension
      funext y
      apply propext
      constructor
      · rintro (⟨hy,_⟩|rfl)
        · exact hy
        · exact hx
      · intro hy
        exact (Classical.em (y=x)).elim Or.inr (fun d => Or.inl ⟨hy,d⟩)
  exact (rep hn na).trans (rep hm ma).symm

def byPractical (p : Practical A) : Arithmetic (Bundle A) where
  numbers := InductiveNumber
  first := nilNumber A
  succ := increment
  start := fun _ h _ => h
  closed _ := inductiveStep
  cancel _ _ := practicalCancel p
  firstMissed n _ := incrementNeverZero n
  induction := by
    intro P init step n h
    exact (h (fun i => InductiveNumber i ∧ P i) ⟨fun _ z _ => z,init⟩
      (fun i u => ⟨inductiveStep u.1,step i u.1 u.2⟩)).2

theorem initialCount (H : Arithmetic A) (n : Nat) :
    numberExtension (fun x => ∃ i, i ≤ n ∧ H.term i = x) = numeral A (n+1) := by
  have all (k : Nat) :
      numberExtension (fun x => ∃ i, i < k ∧ H.term i = x) = numeral A k := by
    induction k with
    | zero =>
      exact ((extensionCounting A).zeroIff _).mpr (fun _ ⟨_,h,_⟩ => Nat.not_lt_zero _ h)
    | succ k ih =>
      have fresh : ¬ ∃ i, i < k ∧ H.term i = H.term k :=
        fun ⟨_,lt,e⟩ => Nat.ne_of_lt lt (H.termInj e)
      rw [numeral,← ih,incrementRealized (fun x => ∃ i, i < k ∧ H.term i = x) (H.term k) fresh]
      apply congrArg numberExtension
      funext x
      apply propext
      constructor
      · rintro ⟨i,lt,rfl⟩
        by_cases eq : i = k
        · exact Or.inr (congrArg H.term eq)
        · exact Or.inl ⟨i,by omega,rfl⟩
      · rintro (⟨i,lt,rfl⟩|rfl)
        · exact ⟨i,by omega,rfl⟩
        · exact ⟨k,Nat.lt_succ_self _,rfl⟩
  simpa only [Nat.lt_succ_iff] using all (n+1)

theorem finiteLast (n : Nat) (h : numeral A (n+1) F) (s : Serial (onClass R F)) :
    ∃ a, F a ∧ ∀ x, without F a x → R x a :=
  firstExists (P:=rev R) n h (afterReversal s)

/- VIII 6–12。Same 比较实际项类，可跨类型。回到同型的数时用 II 的外延。 -/
def Inj (f : A → B) := ∀ ⦃x y⦄, f x = f y → x = y
def Onto (f : A → B) := ∀ y, ∃ x, f x = y
def Same (A : Type u) (B : Type v) := ∃ f : A → B, Inj f ∧ Onto f

theorem Same.reverse (h : Same A B) : Same B A := by
  obtain ⟨f,i,o⟩ := h
  let g := fun y => Classical.choose (o y)
  have back (y : B) : f (g y) = y := Classical.choose_spec (o y)
  exact ⟨g,fun x y e => (back x).symm.trans ((congrArg f e).trans (back y)),
    fun x => ⟨f x,i (back _)⟩⟩

theorem Same.compose (h : Same A B) (k : Same B C) : Same A C := by
  obtain ⟨f,i,o⟩ := h
  obtain ⟨g,j,p⟩ := k
  refine ⟨fun x => g (f x),fun _ _ e => i (j e),?_⟩
  intro z
  obtain ⟨y,rfl⟩ := p z
  obtain ⟨x,rfl⟩ := o y
  exact ⟨x,rfl⟩

theorem sameNumber : Same (Subtype F) (Subtype G) ↔ numberExtension F = numberExtension G := by
  constructor
  · rintro ⟨f,i,o⟩
    exact equalNumberExtensions ⟨graph f (fun h => i h) o⟩
  · intro h
    obtain ⟨m⟩ := equinumerousOfEqualNumberExtensions h
    exact ⟨imageOf m,fun _ _ => imageInjective m,imageOnto m⟩

/- 双单射推出双射，补写所需的集合论步骤。先找从 g 未命中的点出发、
   对 g ∘ f 封闭的最小类。外部使用 g 的唯一原像。 -/
theorem twoInjections {f : A → B} {g : B → A} (i : Inj f) (j : Inj g) : Same A B := by
  letI := Classical.propDecidable
  let D := fun x => ∀ P : A → Prop, (∀ a, (¬ ∃ b, g b = a) → P a) →
    (∀ a, P a → P (g (f a))) → P x
  have step {a} (h : D a) : D (g (f a)) :=
    fun P start next => next _ (h P start next)
  have back {b} (h : D (g b)) : ∃ a, D a ∧ f a = b := by
    have l := h (fun x => D x ∧ ∀ t, g t = x → ∃ a, D a ∧ f a = t)
      (fun x miss => ⟨fun _ start _ => start x miss,fun t e => False.elim (miss ⟨t,e⟩)⟩)
      (fun x hx => ⟨step hx.1,fun _ e => ⟨x,hx.1,(j e).symm⟩⟩)
    exact l.2 b rfl
  have src (a) (h : ¬ D a) : ∃ b, g b = a :=
    Classical.byContradiction fun miss => h (fun _ start _ => start _ miss)
  let t := fun x => if h : D x then f x else Classical.choose (src x h)
  have yes {x} (h : D x) : t x = f x := dif_pos h
  have no {x} (h : ¬ D x) : g (t x) = x := by
    simp only [t,dif_neg h]
    exact Classical.choose_spec (src x h)
  refine ⟨t,?_,?_⟩
  · intro x y e
    by_cases l : D x
    · rw [yes l] at e
      by_cases r : D y
      · rw [yes r] at e
        exact i e
      · exact False.elim (r ((congrArg g e).trans (no r) ▸ step l))
    · by_cases r : D y
      · rw [yes r] at e
        exact False.elim (l ((congrArg g e.symm).trans (no l) ▸ step r))
      · exact (no l).symm.trans ((congrArg g e).trans (no r))
  · intro y
    by_cases h : D (g y)
    · obtain ⟨x,hx,e⟩ := back h
      exact ⟨x,(yes hx).trans e⟩
    · exact ⟨g y,j (no h)⟩

def Reflects (F : A → Prop) := ∃ G, Included G F ∧ ¬ Included F G ∧ Equinumerous F G

theorem reflectionTest : Reflects F ↔ increment (numberExtension F) = numberExtension F := by
  constructor
  · rintro ⟨G,sub,miss,m⟩
    obtain ⟨a,fa,ga⟩ : ∃ a, F a ∧ ¬ G a := by
      apply Classical.byContradiction
      exact fun no => miss (fun x fx => Classical.byContradiction fun k => no ⟨x,fx,k⟩)
    obtain ⟨f,i,_⟩ := sameNumber.mpr (equalNumberExtensions m)
    let g : Subtype F → Subtype (without F a) := fun x =>
      ⟨(f x).val,sub _ (f x).property,fun e => ga (e ▸ (f x).property)⟩
    have gi : Inj g := fun _ _ e => i (Subtype.eq (congrArg (fun x : Subtype (without F a) => x.val) e))
    have revI : Inj (fun x : Subtype (without F a) => (⟨x.val,x.property.1⟩ : Subtype F)) :=
      fun _ _ e => Subtype.eq (congrArg (fun x : Subtype F => x.val) e)
    have h := sameNumber.mp (twoInjections gi revI)
    have restore : plusPoint (without F a) a = F := by
      funext x
      apply propext
      constructor
      · rintro (⟨fx,_⟩|rfl)
        · exact fx
        · exact fa
      · exact fun fx => (Classical.em (x=a)).elim Or.inr (fun d => Or.inl ⟨fx,d⟩)
    exact (congrArg increment h).trans
      ((incrementRealized _ a (fun z => z.2 rfl)).trans (congrArg numberExtension restore))
  · intro eq
    have h : increment (numberExtension F) F := eq.symm ▸ (classTest F F).mpr rfl
    obtain ⟨a,fa,u⟩ := h
    obtain ⟨m⟩ := u
    exact ⟨without F a,fun _ t => t.1,fun bad => (bad a fa).2 rfl,⟨m.reverse⟩⟩

theorem reflectInfinite (r : Reflects F) : ¬ InductiveNumber (numberExtension F) := by
  rintro h
  obtain ⟨G,sub,miss,⟨m⟩⟩ := r
  exact miss ((inductiveRigid h).2 _ _ ⟨m.reverse⟩ ((classTest F F).mpr rfl) sub)

theorem wholeSequence (H : Arithmetic A) :
    Reflects H.numbers ∧ ¬ InductiveNumber (numberExtension H.numbers) :=
  let h : Reflects H.numbers := ⟨_,fun _ t => t.1,fun bad => (bad _ H.start).2 rfl,H.reflexiveClass⟩
  ⟨h,reflectInfinite h⟩

theorem alephDistinct (p : Practical A) :
    ¬ InductiveNumber (numberExtension (InductiveNumber (A:=A))) :=
  (wholeSequence (byPractical p)).2

theorem externalPoint (a : A) (fresh : ¬ F a) :
    Reflects F ↔ Equinumerous F (plusPoint F a) := by
  rw [reflectionTest,incrementRealized _ a fresh]
  exact ⟨fun e => equinumerousOfEqualNumberExtensions e.symm,fun h => (equalNumberExtensions h).symm⟩

theorem removeOne (r : Reflects F) {a} (fa : F a) :
    Equinumerous F (without F a) := by
  have h : increment (numberExtension F) F := by
    rw [reflectionTest.mp r]
    exact (classTest F F).mpr rfl
  obtain ⟨b,fb,m⟩ := h
  obtain ⟨n⟩ := m
  exact ⟨n.reverse.compose (Classical.choice (cancelPoint fb fa
    (equinumerousOfEqualNumberExtensions rfl)))⟩


/- VIII 10–12。把英格兰地图的两项理想化条件分开，逐次像严格缩小。 -/
def iter (f : A → A) : Nat → A → A
  | 0, x => x
  | n+1, x => iter f n (f x)

theorem nestedMaps {f : A → A} (i : Inj f) (a : A) (miss : ∀ x, f x ≠ a) (n : Nat) :
    Included (fun y => ∃ x, iter f (n+1) x = y) (fun y => ∃ x, iter f n x = y) ∧
    ¬ (∃ x, iter f (n+1) x = iter f n a) := by
  have inj (k) : Inj (iter f k) := by
    induction k with
    | zero => exact fun _ _ e => e
    | succ k ih => exact fun _ _ e => i (ih e)
  exact ⟨fun _ ⟨x,e⟩ => ⟨f x,e⟩,fun ⟨x,e⟩ => miss x (inj n e)⟩

theorem mapExamples (n x : Nat) :
    iter Nat.succ n x = x+n ∧ iter (fun y : Nat => 2*y) n x = 2^n*x := by
  induction n generalizing x with
  | zero => simp [iter]
  | succ n ih =>
    rw [iter,(ih _).1,iter,(ih _).2,Nat.pow_succ,Nat.mul_assoc]
    exact ⟨by omega,rfl⟩

theorem countedPart {f : A → B} (i : Inj f) :
    Same A (Subtype (fun y => ∃ x, f x = y)) := by
  refine ⟨fun x => ⟨f x,x,rfl⟩,fun _ _ e => i (congrArg Subtype.val e),?_⟩
  rintro ⟨_,x,rfl⟩
  exact ⟨x,rfl⟩

theorem evenExample :
    Same Nat (Subtype (fun y => ∃ x : Nat, 2*x = y)) ∧ ¬ (∃ x : Nat, 2*x = 1) :=
  ⟨countedPart (f:=fun x : Nat => 2*x) (fun _ _ => Nat.mul_left_cancel (by decide)),
    by rintro ⟨x,e⟩; omega⟩

/- VIII 13–24。由原关系定义取得五条，避免直接把进列定义为皮亚诺系统。 -/
structure Progress (R : A → A → Prop) (a : A) : Prop where
  paired : Pairing R
  first : dom R a
  missed : ¬ dom (rev R) a
  only : ∀ x, dom R x → ¬ dom (rev R) x → x = a
  generated : ∀ x, dom R x ↔ Reach R a x

variable {a : A}

theorem closedDomain (p : Progress R a) {x y : A} (xy : R x y) : dom R y :=
  (p.generated y).mpr (Or.inr (reachStep ((p.generated x).mp ⟨y,xy⟩) xy))

theorem fieldOfProgress (p : Progress R a) : inField R = dom R := by
  funext x
  apply propext
  exact ⟨fun h => h.elim id (fun ⟨_,e⟩ => closedDomain p e),Or.inl⟩

noncomputable def takeStep (R : A → A → Prop) (x : A) := by
  letI := Classical.propDecidable
  exact if h : dom R x then Classical.choose h else x

theorem stepSpec {x : A} (hx : dom R x) : R x (takeStep R x) := by
  simp only [takeStep,dif_pos hx]
  exact Classical.choose_spec hx

noncomputable def fromProgress (p : Progress R a) : Arithmetic A where
  numbers := dom R
  first := a
  succ := takeStep R
  start := p.first
  closed _ hx := closedDomain p (stepSpec hx)
  cancel := by
    intro x y hx hy eq
    have e := stepSpec hx
    rw [eq] at e
    exact p.paired.1 e (stepSpec hy)
  firstMissed := by
    intro x hx eq
    exact p.missed ⟨x,eq ▸ stepSpec hx⟩
  induction := by
    intro P start next x hx
    refine reachInduction ((p.generated x).mp hx) P start ?_
    intro y z py yz
    have hy : dom R y := ⟨z,yz⟩
    have e : takeStep R y = z := p.paired.2 (y:=y) (stepSpec (R:=R) hy) yz
    exact e ▸ next y hy py

def generatedBy (H : Arithmetic A) (x y : A) := H.numbers x ∧ H.succ x = y

theorem recoverRelation (p : Progress R a) : generatedBy (fromProgress p) = R := by
  funext x y
  apply propext
  exact ⟨fun ⟨hx,e⟩ => e ▸ stepSpec hx,
    fun h => ⟨⟨y,h⟩,p.paired.2 (y:=x) (stepSpec (R:=R) ⟨y,h⟩) h⟩⟩

theorem progressionOf (H : Arithmetic A) : Progress (generatedBy H) H.first := by
  constructor
  · exact ⟨fun _ _ _ h g => H.cancel _ _ h.1 g.1 (h.2.trans g.2.symm),
      fun _ _ _ h g => h.2.symm.trans g.2⟩
  · exact ⟨_,H.start,rfl⟩
  · exact fun ⟨_,hx,e⟩ => H.firstMissed _ hx e
  · rintro x ⟨_,hx,_⟩ miss
    obtain ⟨k,rfl⟩ := H.termOnto _ hx
    cases k with
    | zero => rfl
    | succ k => exact False.elim (miss ⟨_,H.termNumber k,rfl⟩)
  · intro x
    constructor
    · rintro ⟨_,hx,_⟩
      exact H.induction (Reach (generatedBy H) H.first) (Or.inl rfl)
        (fun _ hu r => Or.inr (reachStep r ⟨hu,rfl⟩)) _ hx
    · intro h
      have k := reachInduction h H.numbers H.start
        (by rintro x _ _ ⟨hx,rfl⟩; exact H.closed x hx)
      exact ⟨_,k,rfl⟩

theorem orderedProgress (H : Arithmetic A) : Nonempty (Correlator usual (Orders.magnitude H)) :=
  ⟨⟨H.standard.map,H.standard.inj,H.standard.onto,by
    intro i j
    rw [Orders.magnitudePlace,H.placeAt,H.placeAt]
    exact Iff.rfl⟩⟩

def AlephZero (F : A → Prop) := Same Nat (Subtype F)

theorem arrangeIff : AlephZero F ↔ ∃ R a, Progress R a ∧ dom R = F := by
  constructor
  · rintro ⟨f,i,o⟩
    let x := fun n => (f n).val
    have distinct : ∀ k j, x k = x j → k = j := fun _ _ h => i (Subtype.eq h)
    let H := Arithmetic.ofSequence x distinct
    refine ⟨_,_,progressionOf H,?_⟩
    funext a
    apply propext
    constructor
    · rintro ⟨_,⟨k,rfl⟩,_⟩
      exact (f k).property
    · intro ha
      obtain ⟨k,e⟩ := o ⟨a,ha⟩
      exact ⟨_,⟨k,congrArg Subtype.val e⟩,rfl⟩
  · rintro ⟨R,a,p,rfl⟩
    let m := (fromProgress p).standard
    exact ⟨m.map,fun _ _ => m.inj,m.onto⟩

theorem alephClass (h : AlephZero F) : numberExtension F G ↔ AlephZero G :=
  ⟨fun m => Same.compose h (sameNumber.mpr (equalNumberExtensions m).symm),
   fun k => equinumerousOfEqualNumberExtensions (sameNumber.mp (Same.compose (Same.reverse k) h))⟩

/- VIII 25。保留非空条件。说“仍是进列”时，在所留项间重取紧邻。 -/
theorem thinOrder {D : Nat → Prop} (h : Unbounded D) :
    Nonempty (Correlator usual (onClass usual D)) := by
  have refl {i j} (lt : listMembers h i < listMembers h j) : i < j := by
    by_cases d : j < i
    · exact False.elim (Nat.lt_asymm (rising h d) lt)
    by_cases e : i = j
    · subst i
      exact False.elim (Nat.lt_irrefl _ lt)
    omega
  refine ⟨⟨fun n => ⟨listMembers h n,listed h n⟩,?_,?_,fun _ _ => ⟨rising h,refl⟩⟩⟩
  · intro i j e
    have eq : listMembers h i = listMembers h j := congrArg Subtype.val e
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun p => Nat.ne_of_lt (rising h p) eq.symm)
    · exact Nat.le_of_not_gt (fun p => Nat.ne_of_lt (rising h p) eq)
  · intro x
    obtain ⟨j,e⟩ := listedAll h _ x.property
    exact ⟨j,Subtype.eq e⟩

theorem noLastThin {D : Nat → Prop} (start : ∃ x, D x)
    (next : ∀ x, D x → ∃ y, D y ∧ x < y) : Nonempty (Correlator usual (onClass usual D)) := by
  apply thinOrder
  intro k
  induction k with
  | zero =>
    obtain ⟨x,h⟩ := start
    exact ⟨x,h,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨x,hx,ge⟩ := ih
    obtain ⟨y,hy,lt⟩ := next _ hx
    exact ⟨y,hy,by omega⟩

/-- VIII, p. 84. Russell says a progression remains a progression when every other term is
omitted. We retain the even terms, compare them in their inherited order, and determine all
adjacent pairs in that order. -/
theorem neighboursAmongEvens :
    ∀ (i j : Nat), 2 * i + 1 ≠ 2 * j ∧ ((2 * i < 2 * j ∧ ¬(∃ (k : Nat), 2 * i < 2 * k ∧ 2 * k < 2
      * j)) ↔ j = i + 1) := by
  intro i j
  refine ⟨by omega,?_⟩
  constructor
  · rintro ⟨h,no⟩
    by_cases e : j = i + 1
    · exact e
    · exact False.elim (no ⟨i+1,by omega,by omega⟩)
  · rintro rfl
    refine ⟨by omega,?_⟩
    rintro ⟨k,h,t⟩
    omega

/- VIII 26。序码按分子分母之和，再按分子。选第一次出现，防止同一比重复。 -/
def pairCode (m n : Nat) := (m+n)*(m+n)+m

theorem earlierSum {m n p q : Nat} (h : m+n < p+q) : pairCode m n < pairCode p q := by
  have k := Nat.mul_le_mul h h
  rw [Nat.mul_succ,Nat.succ_mul] at k
  unfold pairCode
  omega

theorem codeOrder (m n p q : Nat) : pairCode m n < pairCode p q ↔
    m+n < p+q ∨ (m+n = p+q ∧ m < p) := by
  rcases Nat.lt_trichotomy (m+n) (p+q) with h|h|h
  · exact ⟨fun _ => Or.inl h,fun _ => earlierSum h⟩
  · unfold pairCode
    rw [h]
    omega
  · exact ⟨fun t => False.elim (Nat.lt_asymm (earlierSum h) t),fun _ => by omega⟩

theorem pairCodeInj {m n p q : Nat} (eq : pairCode m n = pairCode p q) : m=p ∧ n=q := by
  have l := mt (codeOrder m n p q).mpr (Nat.not_lt_of_ge (Nat.le_of_eq eq.symm))
  have r := mt (codeOrder p q m n).mpr (Nat.not_lt_of_ge (Nat.le_of_eq eq))
  omega

def occurs (x : Point) (k : Nat) := ∃ p, x = atRatio p ∧ pairCode p.m p.n = k

theorem firstOccurrence (x : Point) : ∃ k, occurs x k ∧ ∀ l, occurs x l → k ≤ l := by
  apply leastWitness
  obtain ⟨p,rfl⟩ := writePoint x
  exact ⟨_,p,rfl,rfl⟩

noncomputable def rank (x : Point) := Classical.choose (firstOccurrence x)

theorem rankInj : Inj rank := by
  intro x y e
  obtain ⟨⟨m,n,hm,hn⟩,a,b⟩ := (Classical.choose_spec (firstOccurrence x)).1
  obtain ⟨⟨p,q,hp,hq⟩,c,d⟩ := (Classical.choose_spec (firstOccurrence y)).1
  obtain ⟨eq1,eq2⟩ := pairCodeInj (b.trans (e.trans d.symm))
  dsimp only at eq1 eq2
  subst p q
  exact a.trans c.symm

def intRatio (k : Nat) := atRatio ⟨k+1,1,Nat.succ_pos _,by decide⟩

theorem ranksUnbounded : Unbounded (fun k => ∃ x, rank x = k) := by
  intro k
  refine ⟨_,⟨intRatio k,rfl⟩,?_⟩
  obtain ⟨p,h,e⟩ := (Classical.choose_spec (firstOccurrence (intRatio k))).1
  have eq := pointEq.mp h
  simp only [Nat.mul_one] at eq
  have b := Nat.mul_le_mul_left (k+1) p.pn
  rw [Nat.mul_one,eq] at b
  change k ≤ rank (intRatio k)
  change pairCode p.m p.n = rank (intRatio k) at e
  unfold pairCode at e
  rw [← e]
  exact Nat.le_trans (Nat.le_trans (Nat.le_succ k) b) (Nat.le_add_left _ _)

theorem ratioProgression :
    Nonempty (Correlator usual (fun x y => rank x < rank y)) := by
  obtain ⟨h⟩ := thinOrder ranksUnbounded
  let D := fun k => ∃ x, rank x = k
  let c : Correlator (fun x y => rank x < rank y) (onClass usual D) :=
    ⟨fun x => ⟨_,x,rfl⟩,fun e => rankInj (congrArg Subtype.val e),
      by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩,fun _ _ => Iff.rfl⟩
  exact ⟨h.compose c.reverse⟩

theorem ratiosCounted : Same Nat Point := by
  obtain ⟨h⟩ := ratioProgression
  exact ⟨h.map,fun _ _ => h.inj,h.onto⟩


/- VIII 27–30。β 不需要有成员。先把每一个点嵌到它的单集，再作对角。
   用二值函数说明何以写成 2 的幂。 -/
theorem powerSetSize (A : Type u) : Same (A → Prop) (A → Bool) := by
  letI := Classical.propDecidable
  let f := fun (P : A → Prop) x => if P x then true else false
  have read (P : A → Prop) (x) : f P x = true ↔ P x := by simp [f]
  refine ⟨f,?_,?_⟩
  · intro P Q e
    funext x
    exact propext ((read P x).symm.trans (e ▸ read Q x))
  · intro g
    refine ⟨fun x => g x = true,?_⟩
    funext x
    simp only [f]
    by_cases h : g x = true
    · rw [if_pos h,h]
    · rw [if_neg h]
      cases e : g x
      · rfl
      · exact False.elim (h e)

theorem strictlyGreater (A : Type u) :
    Inj (fun x : A => fun y => y = x) ∧ ¬ Same A (A → Prop) := by
  refine ⟨fun x y e => (Iff.of_eq (congrFun e x)).mp rfl,?_⟩
  rintro ⟨f,_,onto⟩
  exact diagonal f onto

theorem missingEmpty :
    (fun x : A => ¬ (fun y => y = x) x) = (fun _ => False) :=
  funext fun _ => propext ⟨fun h => h rfl,False.elim⟩

/- VIII 27、30，回用 VII。为了检验实数的势，补作嵌套开区间的编码。
   一个码位只决定下一个区间选在分点之下或在更高的一个分点之上。
   无须把十进制写法相同与所代表的实数相同混为一谈。 -/
abbrev Interval (R : A → A → Prop) := {p : A × A // R p.1 p.2}
def Dense (R : A → A → Prop) := ∀ ⦃x y⦄, R x y → ∃ z, R x z ∧ R z y
variable (d : Dense R)

noncomputable def pivot (I : Interval R) := Classical.choose (d I.property)
theorem splitInside (I : Interval R) :
    R I.val.1 (pivot d I) ∧ R (pivot d I) I.val.2 := Classical.choose_spec (d I.property)

noncomputable def upperHalf (I : Interval R) : Interval R :=
  ⟨(pivot d I,I.val.2),(splitInside d I).2⟩

noncomputable def branch (I : Interval R) (p : Prop) : Interval R := by
  letI := Classical.propDecidable
  exact if p then upperHalf d (upperHalf d I) else ⟨(I.val.1,pivot d I),(splitInside d I).1⟩

noncomputable def box (I : Interval R) (P : Nat → Prop) : Nat → Interval R
  | 0 => I
  | n+1 => branch d (box I P n) (P n)

variable (s : Serial R) (I : Interval R) (P : Nat → Prop)
def coded (x : A) := ∃ n, R x (box d I P n).val.1

theorem outside {n k : Nat} (le : n ≤ k) :
    (∀ x, R (box d I P k).val.1 x → R (box d I P n).val.1 x) ∧
    (∀ x, R x (box d I P k).val.2 → R x (box d I P n).val.2) := by
  induction k with
  | zero =>
    have eq : n = 0 := by omega
    subst n
    exact ⟨fun _ h => h,fun _ h => h⟩
  | succ k ih =>
    by_cases same : n = k+1
    · rw [same]
      exact ⟨fun _ h => h,fun _ h => h⟩
    have g := ih (by omega)
    rw [box]
    by_cases h : P k
    · simp only [branch,if_pos h]
      exact ⟨fun x e => g.1 x (s.trans (splitInside d (box d I P k)).1
        (s.trans (splitInside d (upperHalf d (box d I P k))).1 e)),g.2⟩
    · simp only [branch,if_neg h]
      exact ⟨g.1,fun x e => g.2 x (s.trans e (splitInside d (box d I P k)).2)⟩

theorem roof (n k : Nat) : R (box d I P n).val.1 (box d I P k).val.2 := by
  rcases Nat.le_total n k with h|h
  · exact (outside d s I P h).1 _ (box d I P k).property
  · exact (outside d s I P h).2 _ (box d I P n).property

theorem readBit (n : Nat) : coded d I P (pivot d (box d I P n)) ↔ P n := by
  constructor
  · rintro ⟨k,h⟩
    apply Classical.byContradiction
    intro no
    have u := roof d s I P k (n+1)
    rw [show box d I P (n+1) = branch d (box d I P n) (P n) from rfl] at u
    simp only [branch,if_neg no] at u
    exact s.asymmetric _ _ h u
  · intro h
    refine ⟨n+1,?_⟩
    rw [box]
    simp only [branch,if_pos h]
    exact (splitInside d (upperHalf d _)).1

theorem codeSegment : Segment R (coded d I P) := by
  constructor
  · rintro x y xy ⟨n,h⟩
    exact ⟨n,s.trans xy h⟩
  · rintro x ⟨n,h⟩
    obtain ⟨y,xy,yt⟩ := d h
    exact ⟨y,⟨n,yt⟩,xy⟩

theorem differentCuts : Inj (coded d I) := by
  intro U V eq
  have agree (n) : box d I U n = box d I V n ∧ (U n ↔ V n) := by
    induction n with
    | zero =>
      exact ⟨rfl,((readBit d s I U 0).symm.trans (by rw [eq]; exact readBit d s I V 0))⟩
    | succ n ih =>
      have boxes : box d I U (n+1) = box d I V (n+1) := by
        rw [box,box,ih.1,propext ih.2]
      exact ⟨boxes,(readBit d s I U _).symm.trans (by rw [eq,boxes]; exact readBit d s I V _)⟩
  exact funext fun n => propext (agree n).2


/- 任意一对比之间就足以容纳这些互异的非空、非全段，端点不影响势。
   反向按比的完备名单逐位读出所属关系。 -/
theorem codedBetween :
    Included (fun x => R x I.val.1) (coded d I P) ∧
    Included (coded d I P) (fun x => R x I.val.2) :=
  ⟨fun _ h => ⟨0,h⟩,fun _ ⟨n,h⟩ => s.trans h (roof d s I P n 0)⟩

def denseRatios : Dense lt := fun _ _ h => pointDense h

theorem cutsIntoBits : ∃ f : Cut lt → (Nat → Prop), Inj f := by
  obtain ⟨r,_,o⟩ := ratiosCounted
  refine ⟨fun X n => X.val (r n),?_⟩
  intro X Y eq
  apply Subtype.eq
  funext p
  obtain ⟨n,rfl⟩ := o p
  exact congrFun eq n

def cutCode (J : Interval lt) (U : Nat → Prop) : Cut lt :=
  ⟨coded denseRatios J U,codeSegment denseRatios pointSerial J U⟩

theorem continuum (J : Interval lt) : Same (Nat → Prop) (Cut lt) := by
  obtain ⟨_,j⟩ := cutsIntoBits
  exact twoInjections (f:=cutCode J)
    (fun _ _ e => differentCuts denseRatios pointSerial J (congrArg Subtype.val e)) j

theorem strictInterval {x y : Point} (h : lt x y) :
    Same (Nat → Prop) (Subtype (fun X : Cut lt => part (rationalCut x) X ∧ part X (rationalCut y))) := by
  obtain ⟨u,xu,uy⟩ := pointDense h
  obtain ⟨v,uv,vy⟩ := pointDense uy
  let J : Interval lt := ⟨(u,v),uv⟩
  have within (U : Nat → Prop) : part (rationalCut x) (cutCode J U) ∧
      part (cutCode J U) (rationalCut y) := by
    obtain ⟨l,r⟩ := codedBetween denseRatios pointSerial J U
    have a := (preservesOrder x u).mpr xu
    have b := (preservesOrder v y).mpr vy
    exact ⟨⟨fun z hz => l _ (a.1 z hz),fun t => a.2 (fun z hz => t z (l z hz))⟩,
      ⟨fun z hz => b.1 z (r z hz),fun t => b.2 (fun z hz => r z (t z hz))⟩⟩
  obtain ⟨g,j⟩ := cutsIntoBits
  let D := fun X : Cut lt => part (rationalCut x) X ∧ part X (rationalCut y)
  have back : Inj (fun X : Subtype D => g X.val) := fun _ _ e => Subtype.eq (j e)
  have forward : Inj (fun U => (⟨cutCode J U,within U⟩ : Subtype D)) := by
    intro U V e
    exact differentCuts denseRatios pointSerial J
      (congrArg (fun X : Subtype D => X.val.val) e)
  exact twoInjections forward back

theorem differentCardinals : ¬ Same Point (Cut lt) := by
  intro h
  obtain ⟨p,hp⟩ := (pointOpen unity).2
  exact (strictlyGreater Nat).2 (Same.compose (Same.compose ratiosCounted h)
    (Same.reverse (continuum ⟨(unity,p),hp⟩)))

/- VIII 30–37。这里的加法及乘法以不交和与直积表示，幂以函数集表示。 -/
theorem countPairs : Same (Nat × Nat) Nat :=
  twoInjections (f:=fun p => pairCode p.1 p.2) (g:=fun n => (n,0))
    (fun _ _ e => Prod.ext (pairCodeInj e).1 (pairCodeInj e).2)
    (fun _ _ e => congrArg Prod.fst e)

theorem plusFinite (n : Nat) : Same (Sum Nat (Fin n)) Nat := by
  let f : Sum Nat (Fin n) → Nat := fun x => match x with | .inl i => n+i | .inr j => j.val
  refine ⟨f,?_,?_⟩
  · rintro (i|i) (j|j) e <;> simp only [f] at e
    · exact congrArg Sum.inl (Nat.add_left_cancel e)
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext e)
  · intro y
    by_cases h : y < n
    · exact ⟨.inr ⟨y,h⟩,rfl⟩
    · exact ⟨.inl (y-n),Nat.add_sub_of_le (Nat.le_of_not_gt h)⟩

theorem timesFinite (n : Nat) : Same (Nat × Fin (n+1)) Nat := by
  have l : Inj (fun p : Nat × Fin (n+1) => pairCode p.1 p.2.val) :=
    fun _ _ e => Prod.ext (pairCodeInj e).1 (Fin.ext (pairCodeInj e).2)
  exact twoInjections l (g:=fun k => (k,(0 : Fin (n+1)))) (fun _ _ e => congrArg Prod.fst e)

theorem positivePower (n : Nat) : Same (Fin (n+1) → Nat) Nat := by
  have upper (k : Nat) : ∃ f : (Fin k → Nat) → Nat, Inj f := by
    induction k with
    | zero =>
      refine ⟨fun _ => 0,?_⟩
      intro f g _
      funext i
      exact Fin.elim0 i
    | succ k ih =>
      obtain ⟨f,j⟩ := ih
      refine ⟨fun p => pairCode (p 0) (f (fun i => p i.succ)),?_⟩
      intro p q e
      obtain ⟨z,t⟩ := pairCodeInj e
      have h := j t
      funext i
      exact Fin.cases z (fun k => congrFun h k) i
  obtain ⟨_,j⟩ := upper (n+1)
  exact twoInjections j (g:=fun k _ => k) (fun _ _ e => congrFun e 0)

/-- VIII, p. 86. Russell’s formula on p. 86 is stated for any inductive number. With zero
included as in Chapter III, the empty function supplies the exceptional case. The induction
starts at one. -/
theorem countableFinitePower :
    (∀ (n : Nat), (Same ((Fin n) → Nat) Nat) ↔ 0 < n) ∧ (Same ((Fin 0) → Nat) Unit) := by
  have eq : ∀ a b : Fin 0 → Nat, a = b := fun _ _ => funext fun i => Fin.elim0 i
  constructor
  · intro n
    cases n with
    | zero =>
      constructor
      · rintro ⟨f,_,o⟩
        obtain ⟨a,ha⟩ := o 0
        obtain ⟨b,hb⟩ := o 1
        exact False.elim (Nat.zero_ne_one (ha.symm.trans ((congrArg f (eq a b)).trans hb)))
      · intro h
        exact False.elim (Nat.lt_irrefl 0 h)
    | succ k => exact ⟨fun _ => Nat.succ_pos k,fun _ => positivePower k⟩
  · exact ⟨fun _ => (),fun a b _ => eq a b,fun _ => ⟨Fin.elim0,rfl⟩⟩

theorem cutOff (n : Nat) :
    AlephZero (fun i : Nat => n ≤ i) ∧
    numberExtension (fun i : Nat => ¬ n ≤ i) = numeral Nat n := by
  constructor
  · refine ⟨fun k => ⟨n+k,Nat.le_add_right _ _⟩,?_,?_⟩
    · exact fun _ _ e => Nat.add_left_cancel (congrArg Subtype.val e)
    · exact fun k => ⟨k.val-n,Subtype.eq (Nat.add_sub_of_le k.property)⟩
  · have eq : (fun i : Nat => ¬ n ≤ i) = (fun i => i < n) :=
      funext fun _ => propext (by omega)
    rw [eq]
    clear eq
    induction n with
    | zero => exact ((extensionCounting Nat).zeroIff _).mpr (fun _ => Nat.not_lt_zero _)
    | succ n ih =>
      rw [numeral,← ih,incrementRealized (fun i => i<n) n (Nat.lt_irrefl n)]
      apply congrArg numberExtension
      funext i
      apply propext
      unfold plusPoint
      omega

theorem removeOdds : ∃ M : Nat → Prop, AlephZero M ∧ AlephZero (fun x => ¬ M x) := by
  let M := fun x => ∃ n : Nat, 2*n+1 = x
  have e : (fun x => ¬ M x) = (fun x => ∃ n : Nat, 2*n = x) := by
    funext x
    apply propext
    constructor
    · intro h
      refine ⟨x/2,?_⟩
      have k : 2*(x/2)+1 ≠ x := fun e => h ⟨_,e⟩
      omega
    · rintro ⟨n,rfl⟩ ⟨k,b⟩
      omega
  refine ⟨M,countedPart (f:=fun n : Nat => 2*n+1) ?_,e.symm ▸ evenExample.1⟩
  intro x y h
  change 2*x+1 = 2*y+1 at h
  omega

theorem multipleRoots : Same (Nat → Bool) (Nat → Nat) ∧ ¬ Same Bool Nat := by
  let code := fun (f : Nat → Nat) (n : Nat) => ∃ k, pairCode k (f k) = n
  have ci : Inj code := by
    intro f g h
    funext n
    have k : code g (pairCode n (f n)) := by rw [← h]; exact ⟨n,rfl⟩
    obtain ⟨j,e⟩ := k
    obtain ⟨rfl,t⟩ := pairCodeInj e
    exact t.symm
  have lo : Inj (fun (f : Nat → Bool) n => (if f n then 1 else 0 : Nat)) := by
    intro f g e
    funext n
    have h := congrFun e n
    cases q : f n <;> cases z : g n <;> simp [q,z] at *
  obtain ⟨f,i,_⟩ := powerSetSize Nat
  refine ⟨twoInjections lo (g:=fun g => f (code g)) (fun _ _ e => ci (i e)),?_⟩
  rintro ⟨g,_,o⟩
  obtain ⟨x,h⟩ := o (g false + g true + 1)
  cases x <;> omega


/- VIII 38–40。反映性正好给出一列互异的项。反过来从非归纳性构造
   这样的列时，把所需选取函数作为显式条件，并单独列出 Lean 的经典实例。 -/
theorem orbit {f : A → A} (i : Inj f) (z : A) (miss : ∀ x, f x ≠ z) :
    Inj (walk z f) := by
  intro n k e
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => exact False.elim (miss _ e.symm)
  | succ n ih =>
    cases k with
    | zero => exact False.elim (miss _ e)
    | succ k => exact congrArg Nat.succ (ih (i e))

theorem containsAleph (r : Reflects F) : ∃ f : Nat → Subtype F, Inj f := by
  obtain ⟨G,sub,miss,m⟩ := r
  obtain ⟨a,ha,ga⟩ : ∃ x, F x ∧ ¬ G x := by
    apply Classical.byContradiction
    exact fun no => miss (fun x fx => Classical.byContradiction fun bad => no ⟨x,fx,bad⟩)
  obtain ⟨f,i,_⟩ := sameNumber.mpr (equalNumberExtensions m)
  let g := fun x => (⟨(f x).val,sub _ (f x).property⟩ : Subtype F)
  have gi : Inj g := fun _ _ h => i (Subtype.eq (congrArg (fun t : Subtype F => t.val) h))
  refine ⟨_,orbit gi ⟨a,ha⟩ ?_⟩
  intro x e
  have eq : (f x).val = a := congrArg (fun t : Subtype F => t.val) e
  exact ga (eq ▸ (f x).property)

theorem shiftRange (x : Nat → Subtype F) (i : Inj x) : Reflects F := by
  letI := Classical.propDecidable
  let g := fun t : Subtype F => if h : ∃ n, x n = t then x ((Classical.choose h)+1) else t
  have hit (n) : g (x n) = x (n+1) := by
    have h : ∃ k, x k = x n := ⟨n,rfl⟩
    simp only [g,dif_pos h,i (Classical.choose_spec h)]
  have fix (t : Subtype F) (h : ¬ ∃ n, x n = t) : g t = t := dif_neg h
  have gi : Inj g := by
    intro s t e
    by_cases hs : ∃ n, x n = s
    · obtain ⟨n,rfl⟩ := hs
      rw [hit] at e
      by_cases ht : ∃ n, x n = t
      · obtain ⟨m,rfl⟩ := ht
        rw [hit] at e
        exact congrArg x (Nat.succ.inj (i e))
      · exact False.elim (ht ⟨_,e.trans (fix _ ht)⟩)
    · rw [fix _ hs] at e
      by_cases ht : ∃ n, x n = t
      · obtain ⟨m,rfl⟩ := ht
        rw [hit] at e
        exact False.elim (hs ⟨_,e.symm⟩)
      · exact e.trans (fix _ ht)
  let D := fun a => ∃ t, (g t).val = a
  refine ⟨D,fun _ ⟨t,e⟩ => e ▸ (g t).property,?_,?_⟩
  · intro all
    obtain ⟨t,e⟩ := all _ (x 0).property
    have h : g t = x 0 := Subtype.eq e
    by_cases ht : ∃ n, x n = t
    · obtain ⟨n,rfl⟩ := ht
      rw [hit] at h
      exact Nat.succ_ne_zero _ (i h)
    · exact ht ⟨0,h.symm.trans (fix _ ht)⟩
  · refine ⟨graph (fun t => ⟨(g t).val,t,rfl⟩) ?_ ?_⟩
    · exact fun e => gi (Subtype.eq (congrArg (fun t : Subtype D => t.val) e))
    · rintro ⟨_,t,rfl⟩
      exact ⟨t,rfl⟩

abbrev Noninductive (A : Type u) := {F : A → Prop // ¬ InductiveNumber (numberExtension F)}

theorem nonemptyOther (T : Noninductive A) : ∃ a, T.val a := by
  apply Classical.byContradiction
  intro h
  have e : numberExtension T.val = nilNumber A :=
    ((extensionCounting A).zeroIff _).mpr (fun a ha => h ⟨a,ha⟩)
  apply T.property
  rw [e]
  exact numeralInductive A 0

def removeFrom (T : Noninductive A) (x : Subtype T.val) : Noninductive A :=
  ⟨without T.val x.val,by
    intro h
    apply T.property
    have e : plusPoint (without T.val x.val) x.val = T.val := by
      funext t
      apply propext
      exact ⟨fun s => s.elim (fun u => u.1) (fun eq => eq.symm ▸ x.property),
        fun ht => (Classical.em (t = x.val)).elim Or.inr (fun ne => Or.inl ⟨ht,ne⟩)⟩
    have k := inductiveStep h
    rw [incrementRealized _ x.val (fun t => t.2 rfl),e] at k
    exact k⟩

def stock (take : ∀ T : Noninductive A, Subtype T.val) (T : Noninductive A) :
    Nat → Noninductive A
  | 0 => T
  | n+1 => removeFrom (stock take T n) (take _)

theorem reflectionWithSelections (take : ∀ T : Noninductive A, Subtype T.val)
    (h : ¬ InductiveNumber (numberExtension F)) : Reflects F := by
  let S := stock take (⟨F,h⟩ : Noninductive A)
  let x := fun n => take (S n)
  have sub (n k) (le : n ≤ k) : Included (S k).val (S n).val := by
    induction k with
    | zero =>
      have e : n = 0 := by omega
      rw [e]
      exact fun _ => id
    | succ k ih =>
      by_cases e : n = k+1
      · rw [e]
        exact fun _ => id
      · exact fun a p => ih (by omega) a p.1
  have diff (n k) (lt : n < k) : (x k).val ≠ (x n).val :=
    (sub (n+1) k lt _ (x k).property).2
  refine shiftRange (fun n => ⟨(x n).val,sub 0 n (Nat.zero_le n) _ (x n).property⟩) ?_
  intro n k e
  have u : (x n).val = (x k).val := congrArg Subtype.val e
  rcases Nat.lt_trichotomy n k with lt|eq|lt
  · exact False.elim (diff _ _ lt u.symm)
  · exact eq
  · exact False.elim (diff _ _ lt u)

theorem classicalReflection :
    Reflects F ↔ ¬ InductiveNumber (numberExtension F) :=
  ⟨reflectInfinite,reflectionWithSelections (fun T =>
    ⟨Classical.choose (nonemptyOther T),Classical.choose_spec (nonemptyOther T)⟩)⟩


/- IX 1–8。严格比较所要求的是不能反向嵌入，仅仅不相似还不够。 -/
variable {S : B → B → Prop} {T : C → C → Prop}

def Embeds (R : A → A → Prop) (S : B → B → Prop) :=
  ∃ f : A → B, Inj f ∧ ∀ x y, R x y ↔ S (f x) (f y)
def Smaller (R : A → A → Prop) (S : B → B → Prop) := Embeds R S ∧ ¬ Embeds S R

theorem embedPart : Embeds R S ↔ ∃ D, Nonempty (Correlator R (onClass S D)) := by
  constructor
  · rintro ⟨f,i,m⟩
    refine ⟨fun b => ∃ a, f a = b,⟨⟨fun a => ⟨_,a,rfl⟩,
      fun e => i (congrArg Subtype.val e),?_,m⟩⟩⟩
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  · rintro ⟨D,⟨m⟩⟩
    exact ⟨fun x => (m.map x).val,fun _ _ e => m.inj (Subtype.eq e),m.respects⟩

theorem composeEmb (p : Embeds R S) (q : Embeds S T) : Embeds R T := by
  obtain ⟨f,i,h⟩ := p
  obtain ⟨g,j,k⟩ := q
  exact ⟨fun x => g (f x),fun _ _ e => i (j e),fun x y => (h x y).trans (k _ _)⟩

theorem correlates (m : Correlator R S) : Embeds R S := ⟨m.map,fun _ _ => m.inj,m.respects⟩

theorem copyComparison (m : Correlator R S) : Smaller R T ↔ Smaller S T :=
  ⟨fun h => ⟨composeEmb (correlates m.reverse) h.1,fun k => h.2 (composeEmb k (correlates m.reverse))⟩,
   fun h => ⟨composeEmb (correlates m) h.1,fun k => h.2 (composeEmb k (correlates m))⟩⟩

/- 原书从 1 数起。底层索引 i 代表 i+1，移到末尾的前 n 个偶数为
   索引 1、3、…、2n−1；其余照旧排在这些项之前。 -/
def finOrder (n : Nat) (x y : Fin n) := x.val < y.val
def omegaTail (n : Nat) := join True usual (finOrder n)
def twiceOmega := join True usual usual
def detached (n x : Nat) := x % 2 = 1 ∧ x < 2*n
def moved (n x y : Nat) :=
  (¬ detached n x ∧ detached n y) ∨ ((detached n x ↔ detached n y) ∧ x < y)
def placeLabel (n : Nat) : Sum Nat (Fin n) → Nat
  | .inl i => if i < n then 2*i else i+n
  | .inr j => 2*j.val+1

theorem finiteMove (n : Nat) : Nonempty (Correlator (omegaTail n) (moved n)) := by
  refine ⟨⟨placeLabel n,?_,?_,?_⟩⟩
  · rintro (i|i) (j|j) e <;> simp only [placeLabel] at e
    · apply congrArg Sum.inl
      split at e <;> split at e <;> omega
    · split at e <;> omega
    · split at e <;> omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  · intro k
    by_cases h : k < 2*n
    · by_cases e : k%2 = 1
      · exact ⟨.inr ⟨k/2,by omega⟩,by simp only [placeLabel]; omega⟩
      · exact ⟨.inl (k/2),by simp only [placeLabel]; rw [if_pos (by omega)]; omega⟩
    · exact ⟨.inl (k-n),by simp only [placeLabel]; rw [if_neg (by omega)]; omega⟩
  · rintro (i|i) (j|j) <;>
      simp only [omegaTail,join,usual,finOrder,moved,detached,placeLabel,true_iff,false_iff]
    · split <;> split <;> omega
    · split <;> omega
    · split <;> omega
    · omega

def oddBlock (x y : Nat) :=
  x % 2 < y % 2 ∨ (x%2 = y%2 ∧ x < y)
def blockLabel : Sum Nat Nat → Nat
  | .inl i => 2*i
  | .inr j => 2*j+1

theorem allMoves : Nonempty (Correlator twiceOmega oddBlock) := by
  refine ⟨⟨blockLabel,?_,?_,?_⟩⟩
  · rintro (i|i) (j|j) h <;> simp only [blockLabel] at h
    · exact congrArg Sum.inl (by omega)
    · omega
    · omega
    · exact congrArg Sum.inr (by omega)
  · intro k
    by_cases e : k%2 = 0
    · exact ⟨.inl (k/2),by simp only [blockLabel]; omega⟩
    · exact ⟨.inr (k/2),by simp only [blockLabel]; omega⟩
  · rintro (i|i) (j|j) <;> simp only [twiceOmega,join,usual,blockLabel,oddBlock,true_iff,false_iff] <;> omega

theorem stabilizes (x y n : Nat) (hx : x < 2*n) (hy : y < 2*n) :
    moved n x y ↔ oddBlock x y := by
  unfold moved detached oddBlock
  omega

theorem natWell : WellOrdered usual := by
  refine ⟨⟨Nat.lt_irrefl,fun h k => Nat.lt_trans h k,fun _ _ e => by unfold usual; omega⟩,?_⟩
  intro D h
  obtain ⟨n,t,l⟩ := leastWitness h
  exact ⟨n,t,fun x dx => Nat.not_lt_of_ge (l _ dx)⟩

theorem finWell (n : Nat) : WellOrdered (finOrder n) := by
  refine ⟨⟨fun _ => Nat.lt_irrefl _,fun h k => Nat.lt_trans h k,?_⟩,?_⟩
  · intro x y h
    unfold finOrder
    omega
  · intro D h
    have ex : ∃ i, ∃ x, D x ∧ x.val = i := by
      obtain ⟨x,hx⟩ := h
      exact ⟨_,x,hx,rfl⟩
    obtain ⟨_,⟨x,hx,rfl⟩,k⟩ := leastWitness ex
    exact ⟨x,hx,fun y hy => Nat.not_lt_of_ge (k _ ⟨y,hy,rfl⟩)⟩

theorem sumWell (w : WellOrdered R) (v : WellOrdered S) : WellOrdered (join True R S) := by
  refine ⟨orderedSum w.1 v.1,?_⟩
  intro D h
  by_cases l : ∃ x, D (.inl x)
  · obtain ⟨x,hx,low⟩ := w.2 _ l
    refine ⟨.inl x,hx,?_⟩
    rintro (y|y) hy
    · exact low y hy
    · exact id
  · have e : ∃ y, D (.inr y) := by
      obtain ⟨x,hx⟩ := h
      cases x with
      | inl x => exact False.elim (l ⟨x,hx⟩)
      | inr y => exact ⟨y,hx⟩
    obtain ⟨x,hx,low⟩ := v.2 _ e
    refine ⟨.inr x,hx,?_⟩
    rintro (y|y) hy
    · exact False.elim (l ⟨y,hy⟩)
    · exact low y hy

/- 若良序嵌入自身，任何一项都不可能被送到自身以前。否则取第一个
   反例，把单调性用在反例及其像上，又得到一个更早的反例。 -/
theorem neverEarlier (w : WellOrdered R) {f : A → A} (rise : ∀ x y, R x y → R (f x) (f y))
    (x : A) : ¬ R (f x) x :=
  transfiniteInduction w (fun a => ¬ R (f a) a)
    (fun y ih e => ih (f y) e (rise _ _ e)) x

theorem boundedCopy (w : WellOrdered S) {f : A → B}
    {P : A → A → Prop} (i : Inj f)
    (m : ∀ x y, P x y ↔ S (f x) (f y)) (z : B) (b : ∀ x, S (f x) z) :
    Smaller P S := by
  refine ⟨⟨f,i,m⟩,?_⟩
  rintro ⟨g,_,r⟩
  exact neverEarlier w (f:=fun y => f (g y))
    (fun _ _ e => (m _ _).mp ((r _ _).mp e)) z (b _)

theorem tailsStrict {n k : Nat} (lt : n < k) : Smaller (omegaTail n) (omegaTail k) := by
  let f : Sum Nat (Fin n) → Sum Nat (Fin k) := fun x => match x with
    | .inl i => .inl i
    | .inr j => .inr ⟨j.val,by omega⟩
  apply boundedCopy (sumWell natWell (finWell k)) (f:=f) _ _ (.inr ⟨n,lt⟩)
  · rintro (_|j)
    · exact True.intro
    · exact j.isLt
  · rintro (i|i) (j|j) h <;> simp [f] at h
    · exact congrArg Sum.inl h
    · exact congrArg Sum.inr (Fin.ext h)
  · rintro (i|i) (j|j) <;> exact Iff.rfl

theorem belowDouble (n : Nat) : Smaller (omegaTail n) twiceOmega := by
  let f : Sum Nat (Fin n) → Sum Nat Nat := fun x => match x with
    | .inl i => .inl i
    | .inr j => .inr j.val
  apply boundedCopy (sumWell natWell natWell) (f:=f) _ _ (.inr n)
  · rintro (_|j)
    · exact True.intro
    · exact j.isLt
  · rintro (i|i) (j|j) h <;> simp [f] at h
    · exact congrArg Sum.inl h
    · exact congrArg Sum.inr (Fin.ext h)
  · rintro (i|i) (j|j) <;> exact Iff.rfl

def single (_ _ : Unit) := False

theorem prependOne : Nonempty (Correlator (join True single usual) usual) := by
  let f : Sum Unit Nat → Nat := fun x => match x with | .inl _ => 0 | .inr k => k+1
  refine ⟨⟨f,?_,?_,?_⟩⟩
  · rintro (⟨⟩|i) (⟨⟩|j) e <;> simp [f] at *
    exact e
  · rintro (_|n)
    · exact ⟨.inl (),rfl⟩
    · exact ⟨.inr n,rfl⟩
  · rintro (⟨⟩|i) (⟨⟩|j) <;> simp [f,join,usual,single] <;> omega

theorem appendOne : Smaller usual (join True usual single) := by
  have one : WellOrdered single :=
    ⟨⟨fun _ => id,fun h => False.elim h,by rintro ⟨⟩ ⟨⟩ e; exact False.elim (e rfl)⟩,
      fun _ ⟨x,h⟩ => ⟨x,h,fun _ _ => id⟩⟩
  exact boundedCopy (sumWell natWell one) (f:=Sum.inl) (fun _ _ => Sum.inl.inj)
    (fun _ _ => Iff.rfl) (.inr ()) (fun _ => True.intro)


/- IX 8–11。第一因子定块的次序，第二因子定块内的次序。
   同一底域上允许各块取不同的序，以便核验第10段。 -/
def layers (R : A → A → Prop) (U : A → B → B → Prop) (x y : A × B) :=
  R x.1 y.1 ∨ (x.1 = y.1 ∧ U x.1 x.2 y.2)
def lex (R : A → A → Prop) (S : B → B → Prop) := layers R (fun _ => S)

theorem layersSerial (s : Serial R) {U : A → B → B → Prop} (t : ∀ i, Serial (U i)) :
    Serial (layers R U) := by
  constructor
  · rintro ⟨i,x⟩ (h|⟨_,h⟩)
    · exact s.diverse i h
    · exact (t i).diverse x h
  · rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩ h g
    simp only [layers] at *
    rcases h with h|⟨rfl,h⟩ <;> rcases g with g|⟨rfl,g⟩
    · exact Or.inl (s.trans h g)
    · exact Or.inl h
    · exact Or.inl g
    · exact Or.inr ⟨rfl,(t i).trans h g⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    by_cases e : i = j
    · subst j
      rcases (t i).connected x y (fun e => h (Prod.ext rfl e)) with k|k
      · exact Or.inl (Or.inr ⟨rfl,k⟩)
      · exact Or.inr (Or.inr ⟨rfl,k⟩)
    · exact (s.connected i j e).elim (fun k => Or.inl (Or.inl k)) (fun k => Or.inr (Or.inl k))

theorem layersWell (w : WellOrdered R) {U : A → B → B → Prop} (t : ∀ i, WellOrdered (U i)) :
    WellOrdered (layers R U) := by
  refine ⟨layersSerial w.1 (fun i => (t i).1),?_⟩
  rintro D ⟨⟨i,x⟩,h⟩
  obtain ⟨j,e,l⟩ := w.2 (fun a => ∃ y, D (a,y)) ⟨i,x,h⟩
  obtain ⟨y,dy,k⟩ := (t j).2 (fun y => D (j,y)) e
  refine ⟨(j,y),dy,?_⟩
  rintro ⟨a,b⟩ r z
  simp only [layers] at z
  rcases z with z|⟨rfl,z⟩
  · exact l a ⟨b,r⟩ z
  · exact k b r z

theorem couples : Nonempty (Correlator (lex usual (finOrder 2)) usual) := by
  refine ⟨⟨fun p => 2*p.1 + p.2.val,?_,?_,?_⟩⟩
  · rintro ⟨x,i⟩ ⟨y,j⟩ e
    simp only at e
    exact Prod.ext (show x=y by omega) (show i=j by omega)
  · intro k
    exact ⟨(k/2,⟨k%2,by omega⟩),Nat.div_add_mod k 2⟩
  · rintro ⟨x,i⟩ ⟨y,j⟩
    simp only [lex,layers,usual,finOrder]
    omega

theorem twoBlocks : Nonempty (Correlator twiceOmega (lex (finOrder 2) usual)) := by
  let f : Sum Nat Nat → Fin 2 × Nat := fun x => match x with
    | .inl n => (0,n)
    | .inr n => (1,n)
  refine ⟨⟨f,?_,?_,?_⟩⟩
  · rintro (x|x) (y|y) e <;> simp [f] at *
    · exact e
    · exact e
  · rintro ⟨i,k⟩
    by_cases e : i = 0
    · subst i
      exact ⟨.inl k,rfl⟩
    · have h : i = 1 := by omega
      subst i
      exact ⟨.inr k,rfl⟩
  · rintro (x|x) (y|y) <;> simp [f,twiceOmega,join,lex,layers,finOrder,usual]

theorem productOrder : Smaller (lex usual (finOrder 2)) (lex (finOrder 2) usual) := by
  obtain ⟨f⟩ := couples
  obtain ⟨g⟩ := twoBlocks
  apply (copyComparison f).mpr
  have h : Smaller usual twiceOmega :=
    boundedCopy (sumWell natWell natWell) (f:=Sum.inl) (fun _ _ => Sum.inl.inj)
      (fun _ _ => Iff.rfl) (.inr 0) (fun _ => True.intro)
  exact ⟨composeEmb h.1 (correlates g),fun q => h.2 (composeEmb (correlates g) q)⟩

theorem oddFactor (n : Nat) (pos : 0 < n) : ∃ i j : Nat, n = 2^i*(2*j+1) := by
  induction n using Nat.strongInductionOn with
  | _ n ih =>
    by_cases e : n%2 = 1
    · exact ⟨0,n/2,by simp only [Nat.pow_zero,Nat.one_mul]; omega⟩
    · obtain ⟨i,j,t⟩ := ih (n/2) (by omega) (by omega)
      exact ⟨i+1,j,by rw [Nat.pow_succ,Nat.mul_comm (2^i),Nat.mul_assoc,← t]; omega⟩

theorem differentLayers {i j x y : Nat} (h : i < j) :
    2^i*(2*x+1) ≠ 2^j*(2*y+1) := by
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le h
  have g : j = i + (k+1) := by omega
  rw [g,Nat.pow_add,Nat.mul_assoc,Nat.pow_succ,Nat.mul_comm (2^k),Nat.mul_assoc]
  intro eq
  have bad := Nat.mul_left_cancel (Nat.two_pow_pos i) eq
  omega

theorem squareLayers :
    Inj (fun p : Nat × Nat => 2^p.1*(2*p.2+1)) ∧
    (∀ n : Nat, 0 < n → ∃ p : Nat × Nat, 2^p.1*(2*p.2+1) = n) ∧
    WellOrdered (lex usual usual) := by
  refine ⟨?_,?_,layersWell natWell (fun _ => natWell)⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩ eq
    simp only at eq
    rcases Nat.lt_trichotomy i j with h|h|h
    · exact False.elim (differentLayers h eq)
    · subst j
      have k := Nat.mul_left_cancel (Nat.two_pow_pos i) eq
      exact Prod.ext rfl (show x=y by omega)
    · exact False.elim (differentLayers h eq.symm)
  · intro n hn
    obtain ⟨i,j,e⟩ := oddFactor n hn
    exact ⟨(i,j),e.symm⟩

theorem transferWell (m : Correlator R S) (w : WellOrdered R) : WellOrdered S := by
  refine ⟨m.transfer w.1,?_⟩
  rintro D ⟨y,dy⟩
  obtain ⟨x,rfl⟩ := m.onto y
  obtain ⟨a,da,l⟩ := w.2 (fun i => D (m.map i)) ⟨x,dy⟩
  refine ⟨m.map a,da,?_⟩
  intro z hz
  obtain ⟨t,rfl⟩ := m.onto z
  exact fun e => l t hz ((m.respects _ _).mpr e)

/- 第10段。给任一顺次列出的可数良序族，沿自然数依次把这些序接在一起。
   在新序中每一整块都严格早于下一块首项，因此新序不与表内任一项相似。
   用可数平方把底域压回 Nat，所得确实还是可数良序。 -/
theorem outgrows (U : Nat → Nat → Nat → Prop) (w : ∀ n, WellOrdered (U n)) :
    ∃ W : Nat → Nat → Prop, WellOrdered W ∧ ∀ n, Smaller (U n) W := by
  let V := layers usual U
  have v : WellOrdered V := layersWell natWell w
  obtain ⟨f,i,o⟩ := Same.reverse countPairs
  let W := fun x y => V (f x) (f y)
  let t : Correlator W V := ⟨f,fun e => i e,o,fun _ _ => Iff.rfl⟩
  refine ⟨W,transferWell t.reverse v,?_⟩
  intro n
  have b : Smaller (U n) V := by
    apply boundedCopy v (f:=fun k => (n,k)) _ _ (n+1,0)
    · exact fun _ => Or.inl (Nat.lt_succ_self n)
    · exact fun _ _ e => congrArg Prod.snd e
    · intro x y
      exact ⟨fun h => Or.inr ⟨rfl,h⟩,
        fun h => (h.resolve_left (Nat.lt_irrefl n)).2⟩
  exact ⟨composeEmb b.1 (correlates t.reverse),fun e => b.2 (composeEmb (correlates t.reverse) e)⟩

theorem unlistable (U : Nat → Nat → Nat → Prop) (w : ∀ n, WellOrdered (U n)) :
    ∃ W, WellOrdered W ∧ ∀ n, relationNumber (U n) ≠ relationNumber W := by
  obtain ⟨W,h,k⟩ := outgrows U w
  refine ⟨W,h,?_⟩
  intro n e
  obtain ⟨m⟩ := (relationNumberIff _ _).mp e
  exact (k n).2 (correlates m.reverse)


/- IX 12–16。把“在所选各项之后的第一项”写成严格上界类的最小项。
   原文先提首项，因而以下的遗传步骤只量及非空选择。 -/
def After (R : A → A → Prop) (D : A → Prop) (x : A) := ∀ y, D y → R y x
def Immediately (R : A → A → Prop) (D : A → Prop) (x : A) :=
  After R D x ∧ ∀ z, After R D z → ¬ R z x

theorem nextOfSelection (w : WellOrdered R) (D : A → Prop) (ex : ∃ x, After R D x) :
    ∃ x, Immediately R D x := w.2 _ ex

theorem selectionInduction (w : WellOrdered R) (P : A → Prop)
    (start : ∀ x, (∀ y, ¬ R y x) → P x)
    (step : ∀ D, (∃ x, D x) → Included D P → ∀ x, Immediately R D x → P x) (x : A) :
    P x := by
  apply transfiniteInduction w P _ x
  intro a ih
  by_cases h : ∃ y, R y a
  · exact step (fun y => R y a) h ih a
      ⟨fun _ e => e,fun z k za => w.1.diverse z (k z za)⟩
  · exact start a (fun y e => h ⟨y,e⟩)

theorem successorOnly :
    let R := join True usual single
    let D : Sum Nat Unit → Prop := fun x => ∃ n, x = .inl n
    D (.inl 0) ∧ (∀ x y, D x → R x y → (¬ ∃ z, R x z ∧ R z y) → D y) ∧
    (¬ D (.inr ())) ∧ Immediately R D (.inr ()) := by
  refine ⟨⟨0,rfl⟩,?_,?_,?_,?_⟩
  · rintro _ (k|⟨⟩) ⟨i,rfl⟩ _ no
    · exact ⟨k,rfl⟩
    · exact False.elim (no ⟨.inl (i+1),Nat.lt_succ_self _,True.intro⟩)
  · rintro ⟨_,e⟩
    cases e
  · rintro _ ⟨_,rfl⟩
    exact True.intro
  · rintro (i|⟨⟩) h
    · exact False.elim (Nat.lt_irrefl i (h _ ⟨i,rfl⟩))
    · exact id

theorem reverseNotWell : ¬ WellOrdered (rev usual) := by
  intro w
  obtain ⟨i,_,l⟩ := w.2 (fun _ => True) ⟨0,True.intro⟩
  exact l (i+1) True.intro (Nat.lt_succ_self i)

theorem noDenseWell (w : WellOrdered R) {x y} (e : R x y) : ¬ Dense R := by
  intro dense
  obtain ⟨a,h,first⟩ := w.2 (R x) ⟨y,e⟩
  obtain ⟨z,xz,za⟩ := dense h
  exact first z xz za

theorem denseCountable : ∃ W : Nat → Nat → Prop, Serial W ∧ Dense W ∧ ¬ WellOrdered W := by
  obtain ⟨f,i,o⟩ := ratiosCounted
  let W := fun x y => lt (f x) (f y)
  let c : Correlator W lt := ⟨f,fun e => i e,o,fun _ _ => Iff.rfl⟩
  refine ⟨W,c.reverse.transfer pointSerial,?_,?_⟩
  · intro x y h
    obtain ⟨z,u,v⟩ := pointDense h
    obtain ⟨k,rfl⟩ := o z
    exact ⟨k,u,v⟩
  · intro w
    obtain ⟨p,h⟩ := (pointOpen unity).2
    exact noDenseWell (transferWell c w) h denseRatios

/- 限定为有限小数。若允许所有无限小数，删点并不产生有限整数。
   采用间距 1/10ᵏ，取局部网格再细分一次，得到不以 0 结尾的项。 -/
theorem decimalBetween {a b k : Nat} (h : a < b) (h1 : b ≤ 10^k) :
    ∃ m : Nat, m%10 ≠ 0 ∧ m < 10^(k+1) ∧
      a*10^(k+1) < m*10^k ∧ m*10^k < b*10^(k+1) := by
  refine ⟨a*10+1,by omega,by rw [Nat.pow_succ]; omega,?_,?_⟩
  · rw [Nat.pow_succ,Nat.mul_comm (10^k),← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.pow_pos (by decide))
  · rw [Nat.pow_succ,Nat.mul_comm (10^k),← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))

/- IX 17–24。基数情形用明确的正逆配对，不诉诸有限性。
   序运算限用第六章的不交有序和与本章约定的按块乘积。 -/
theorem inversePair (f : A → B) (g : B → A) (l : ∀ x, g (f x) = x) (r : ∀ y, f (g y) = y) :
    Same A B :=
  ⟨f,fun x y e => (l x).symm.trans ((congrArg g e).trans (l y)),fun y => ⟨g y,r y⟩⟩

def changeSide : Sum A B → Sum B A
  | .inl a => .inr a
  | .inr b => .inl b

theorem cardComm (A : Type u) (B : Type v) :
    Same (Sum A B) (Sum B A) ∧ Same (A × B) (B × A) :=
  ⟨inversePair changeSide changeSide (by rintro (_|_) <;> rfl) (by rintro (_|_) <;> rfl),
   inversePair (fun p => (p.2,p.1)) (fun p => (p.2,p.1)) (fun _ => rfl) (fun _ => rfl)⟩

def regroup : Sum (Sum A B) C → Sum A (Sum B C)
  | .inl (.inl a) => .inl a
  | .inl (.inr b) => .inr (.inl b)
  | .inr c => .inr (.inr c)

def regroupBack : Sum A (Sum B C) → Sum (Sum A B) C
  | .inl a => .inl (.inl a)
  | .inr (.inl b) => .inl (.inr b)
  | .inr (.inr c) => .inr c

def spread : Sum A B × C → Sum (A × C) (B × C)
  | (.inl a,c) => .inl (a,c)
  | (.inr b,c) => .inr (b,c)
def gather : Sum (A × C) (B × C) → Sum A B × C
  | .inl (a,c) => (.inl a,c)
  | .inr (b,c) => (.inr b,c)

def isoFromPair (f : A → B) (g : B → A) (l : ∀ x, g (f x) = x) (r : ∀ y, f (g y) = y)
    (m : ∀ x y, R x y ↔ S (f x) (f y)) : Correlator R S :=
  ⟨f,fun {x y} e => (l x).symm.trans ((congrArg g e).trans (l y)),fun y => ⟨g y,r y⟩,m⟩

theorem sumAssoc (R : A → A → Prop) (S : B → B → Prop) (T : C → C → Prop) :
    Nonempty (Correlator (join True (join True R S) T) (join True R (join True S T))) :=
  ⟨isoFromPair regroup regroupBack
    (by rintro ((_ | _)|_) <;> rfl) (by rintro (_|(_|_)) <;> rfl)
    (by rintro ((_ | _)|_) ((_ | _)|_) <;> exact Iff.rfl)⟩

theorem lexAssoc (R : A → A → Prop) (S : B → B → Prop) (T : C → C → Prop) :
    Nonempty (Correlator (lex (lex R S) T) (lex R (lex S T))) := by
  refine ⟨isoFromPair (fun p => (p.1.1,p.1.2,p.2)) (fun p => ((p.1,p.2.1),p.2.2))
    (fun _ => rfl) (fun _ => rfl) ?_⟩
  rintro ⟨⟨a,b⟩,c⟩ ⟨⟨x,y⟩,z⟩
  simp only [lex,layers,Prod.mk.injEq]
  exact ⟨by rintro ((p|⟨e,q⟩)|⟨⟨e,h⟩,r⟩)
            · exact Or.inl p
            · exact Or.inr ⟨e,Or.inl q⟩
            · exact Or.inr ⟨e,Or.inr ⟨h,r⟩⟩,
    by rintro (p|⟨e,q|⟨h,r⟩⟩)
       · exact Or.inl (Or.inl p)
       · exact Or.inl (Or.inr ⟨e,q⟩)
       · exact Or.inr ⟨⟨e,h⟩,r⟩⟩

theorem sumFirst (R : A → A → Prop) (S : B → B → Prop) (T : C → C → Prop) :
    Nonempty (Correlator (lex (join True R S) T) (join True (lex R T) (lex S T))) := by
  refine ⟨isoFromPair spread gather (by rintro ⟨(_|_),_⟩ <;> rfl)
    (by rintro (⟨_,_⟩|⟨_,_⟩) <;> rfl) ?_⟩
  rintro ⟨(a|a),b⟩ ⟨(x|x),y⟩ <;> simp [lex,layers,join,spread]

theorem forgetOrder (c : Correlator R S) : Same A B := ⟨c.map,fun _ _ => c.inj,c.onto⟩

theorem cardAssocDistrib (A : Type u) (B : Type v) (C : Type w) :
    Same (Sum (Sum A B) C) (Sum A (Sum B C)) ∧ Same ((A × B) × C) (A × B × C) ∧
    Same (Sum A B × C) (Sum (A × C) (B × C)) := by
  let p := fun x y : A => x = y
  let q := fun x y : B => x = y
  let r := fun x y : C => x = y
  obtain ⟨i⟩ := sumAssoc p q r
  obtain ⟨j⟩ := lexAssoc p q r
  obtain ⟨k⟩ := sumFirst p q r
  exact ⟨forgetOrder i,forgetOrder j,forgetOrder k⟩

def combineFunctions (p : (B → A) × (C → A)) : Sum B C → A
  | .inl b => p.1 b
  | .inr c => p.2 c

theorem cardPowers (A : Type u) (B : Type v) (C : Type w) :
    Same ((B → A) × (C → A)) (Sum B C → A) ∧
    Same ((C → A) × (C → B)) (C → A × B) ∧
    Same (C → B → A) (B × C → A) := by
  refine ⟨inversePair combineFunctions (fun f => (fun x => f (.inl x),fun y => f (.inr y)))
      (fun _ => rfl) ?_,
    inversePair (fun p c => (p.1 c,p.2 c)) (fun f => (fun c => (f c).1,fun c => (f c).2))
      (fun _ => rfl) (fun _ => rfl),
    inversePair (fun f p => f p.2 p.1) (fun f c b => f (b,c)) (fun _ => rfl) (fun _ => rfl)⟩
  intro f
  funext z
  cases z <;> rfl


theorem sumSecondFails :
    ¬ Nonempty (Correlator (lex usual (join True single single))
      (join True (lex usual single) (lex usual single))) := by
  let h : Correlator (lex usual single) usual :=
    isoFromPair Prod.fst (fun n => (n,())) (fun _ => rfl) (fun _ => rfl)
      (by intro x y; simp [lex,layers,single])
  let f : Nat × Sum Unit Unit → Nat := fun p => match p.2 with
    | .inl _ => 2*p.1
    | .inr _ => 2*p.1+1
  have m : Embeds (lex usual (join True single single)) usual := by
    refine ⟨f,?_,?_⟩
    · rintro ⟨i,(⟨⟩|⟨⟩)⟩ ⟨j,(⟨⟩|⟨⟩)⟩ e <;> simp [f] at * <;> omega
    · rintro ⟨i,(⟨⟩|⟨⟩)⟩ ⟨j,(⟨⟩|⟨⟩)⟩ <;> simp [f,lex,layers,join,usual,single] <;> omega
  have less : Smaller usual twiceOmega :=
    boundedCopy (sumWell natWell natWell) (f:=Sum.inl) (fun _ _ => Sum.inl.inj)
      (fun _ _ => Iff.rfl) (.inr 0) (fun _ => True.intro)
  rintro ⟨g⟩
  exact less.2 (composeEmb (correlates (mappedJoin h h).reverse) (composeEmb (correlates g.reverse) m))


/- X 1–10。这里先不要求关系成序。极小项以及严格后项都明确限制在域内。 -/
def minimumAt (R : A → A → Prop) (F : A → Prop) := lastOf (rev R) F
def successors (R : A → A → Prop) (F : A → Prop) (x : A) :=
  inField R x ∧ ∀ y, F y → inField R y → R y x
def sequent (R : A → A → Prop) (F : A → Prop) := minimumAt R (successors R F)
def upper (R : A → A → Prop) (F : A → Prop) (x : A) :=
  (¬ ∃ y, lastOf R F y) ∧ sequent R F x

theorem finiteToInfinite :
    upper (join True usual single) (fun x => ∃ n, x = .inl n) (.inr ()) := by
  refine ⟨?_,⟨Or.inr ⟨.inl 0,True.intro⟩,?_⟩,Or.inl ⟨.inl 0,True.intro⟩,?_⟩
  · rintro ⟨_,⟨k,rfl⟩,_,last⟩
    exact last (.inl (k+1)) ⟨_,rfl⟩ (Nat.lt_succ_self k)
  · rintro _ ⟨_,rfl⟩ _
    exact True.intro
  · rintro (n|⟨⟩) h
    · exact False.elim (Nat.lt_irrefl n (h.2 _ ⟨n,rfl⟩ (Or.inl ⟨.inr (),True.intro⟩)))
    · exact id

theorem minimumUnique (conn : ∀ x y, inField R x → inField R y → x ≠ y → R x y ∨ R y x)
    {x y} (hx : minimumAt R F x) (hy : minimumAt R F y) : x = y := by
  apply Classical.byContradiction
  intro ne
  rcases conn x y hx.2.1.symm hy.2.1.symm ne with h|h
  · exact hy.2.2 x hx.1 h
  · exact hx.2.2 y hy.1 h

theorem brokenBranches :
    let Q := fun x y : Nat => (x=0 ∧ y=1) ∨ (x=2 ∧ y=3)
    upper Q (fun _ => False) 0 ∧ upper Q (fun _ => False) 2 := by
  let Q := fun x y : Nat => (x=0 ∧ y=1) ∨ (x=2 ∧ y=3)
  have u (x y : Nat) (p : Q x y) (m : ∀ z, ¬ Q z x) : upper Q (fun _ => False) x :=
    ⟨fun ⟨_,bad,_⟩ => bad,⟨Or.inl ⟨y,p⟩,fun _ h => False.elim h⟩,
      Or.inr ⟨y,p⟩,fun z _ => m z⟩
  exact ⟨u 0 1 (by decide) (by simp [Q]),u 2 3 (by decide) (by simp [Q])⟩

theorem sequentLimit (s : Serial R) (full : ∀ x, inField R x) (z : A) :
    upper R F z ↔ upperLimit R F z := by
  constructor
  · rintro ⟨none,⟨_,all⟩,_,low⟩
    refine ⟨none,all,?_⟩
    intro x fx xz
    apply Classical.byContradiction
    intro bad
    refine low x ⟨fx,?_⟩ xz
    intro y fy _
    by_cases h : y=x
    · subst y
      exact False.elim (none ⟨x,fy,fx,fun t ft e => bad ⟨t,ft,e⟩⟩)
    · exact (s.connected y x h).resolve_right (fun e => bad ⟨y,fy,e⟩)
  · rintro ⟨none,all,close⟩
    refine ⟨none,⟨full z,all⟩,(full z).symm,?_⟩
    intro x hx xz
    obtain ⟨y,fy,xy⟩ := close _ hx.1 xz
    exact s.asymmetric _ _ xy (hx.2 _ fy (full y))

theorem upperBoundary (s : Serial R) (full : ∀ x, inField R x) {z : A} :
    upper R F z ↔ Boundary R F z ∧ ¬ F z := by
  rw [sequentLimit s full]
  constructor
  · intro h
    exact ⟨(borderTest s full z).mpr (Or.inr h),fun hz => s.diverse z (h.2.1 z hz (full z))⟩
  · rintro ⟨b,k⟩
    exact ((borderTest s full z).mp b).resolve_left (fun h => k h.1)

/- 第11–16段。第七章的段还要求没有最大项。对非稠密序，
   以单独一个带紧邻前项的点生成的下类会违反这个条件。 -/
def below (R : A → A → Prop) (D : A → Prop) (x : A) := ∃ y, D y ∧ R x y

theorem recoverSegment (h : Segment R F) : below R F = F :=
  funext fun x => propext ⟨fun ⟨y,fy,e⟩ => h.1 _ y e fy,h.2 x⟩

theorem segmentWhenDense (s : Serial R) (d : Dense R) (F : A → Prop) :
    Segment R (below R F) := by
  refine ⟨fun _ _ e ⟨z,fz,h⟩ => ⟨z,fz,s.trans e h⟩,?_⟩
  rintro x ⟨y,fy,e⟩
  obtain ⟨z,l,r⟩ := d e
  exact ⟨z,⟨y,fy,r⟩,l⟩

theorem segmentException : ¬ Segment usual (below usual (fun n => n = 1)) := by
  intro h
  obtain ⟨x,⟨_,rfl,e⟩,k⟩ := h.2 0 ⟨1,rfl,Nat.lt_succ_self _⟩
  unfold usual at e k
  omega

theorem withoutMaximum (s : Serial R) (full : ∀ x, inField R x)
    (miss : ¬ ∃ x, lastOf R F x) : Included F (below R F) ∧ Segment R (below R F) := by
  have u : Included F (below R F) := by
    intro a fa
    exact Classical.byContradiction fun k =>
      miss ⟨a,fa,full a,fun y fy e => k ⟨y,fy,e⟩⟩
  exact ⟨u,fun _ _ e ⟨z,fz,h⟩ => ⟨z,fz,s.trans e h⟩,
    fun _ ⟨y,fy,e⟩ => ⟨y,u y fy,e⟩⟩

def nearing (n : Nat) : Point := atRatio
  ⟨2^(n+1)-1,2^(n+1),by rw [Nat.pow_succ]; have := Nat.two_pow_pos n; omega,Nat.two_pow_pos _⟩

theorem powersGrow (k : Nat) : k < 2^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

theorem dyadicBoundary : Boundary lt (fun z => ∃ n, z = nearing n) unity := by
  intro x
  obtain ⟨p,rfl⟩ := writePoint x
  have h : lt (atRatio p) unity ↔ p.m < p.n := properFractions p
  constructor
  · intro k
    refine ⟨_,⟨p.n,rfl⟩,pointLt.mpr ?_⟩
    simp only
    let t := 2^(p.n+1)
    have q : p.n < t := Nat.lt_trans (Nat.lt_succ_self _) (powersGrow _)
    have v := Nat.mul_le_mul_right t (h.mp k)
    rw [Nat.succ_mul] at v
    have e : t*p.n = (t-1)*p.n + p.n := by
      rw [← Nat.succ_mul,show (t-1).succ=t by omega]
    change p.m*t < (t-1)*p.n
    rw [Nat.mul_comm p.n t,e] at v
    omega
  · rintro ⟨_,⟨n,rfl⟩,e⟩
    apply pointSerial.trans e
    apply (properFractions _).mpr
    simp only
    have := Nat.two_pow_pos (n+1)
    omega

theorem dyadicLimit : upper lt (fun z => ∃ n, z = nearing n) unity := by
  apply (upperBoundary pointSerial (fun x => Or.inl (pointOpen x).2)).mpr
  refine ⟨dyadicBoundary,?_⟩
  rintro ⟨n,h⟩
  have e := pointEq.mp h
  simp [onePos] at e
  have := Nat.two_pow_pos (n+1)
  omega

/- 第17段。允许空子类时首项属于上导集，对偶地末项属于下导集。 -/
def derived (R : A → A → Prop) (D : A → Prop) (z : A) :=
  ∃ F, Included F D ∧ upper R F z

theorem limitPoint (s : Serial R) (full : ∀ x, inField R x) {z : A} :
    derived R F z ↔ ∀ x, R x z → ∃ y, F y ∧ R x y ∧ R y z := by
  constructor
  · rintro ⟨D,sub,h⟩ x e
    have g := (sequentLimit s full z).mp h
    obtain ⟨y,dy,xy⟩ := g.2.2 x (full x) e
    exact ⟨_,sub _ dy,xy,g.2.1 _ dy (full _)⟩
  · intro h
    refine ⟨fun y => F y ∧ R y z,fun _ k => k.1,(upperBoundary s full).mpr ⟨?_,fun t => s.diverse _ t.2⟩⟩
    intro x
    constructor
    · intro e
      obtain ⟨y,fy,xy,yz⟩ := h _ e
      exact ⟨y,⟨fy,yz⟩,xy⟩
    · exact fun ⟨_,k,e⟩ => s.trans e k.2

theorem noLowerExceptEnd (w : WellOrdered R) (full : ∀ x, inField R x) (x : A) :
    derived (rev R) (fun _ => True) x ↔ ∀ y, ¬ R x y := by
  rw [limitPoint (afterReversal w.1) (fun x => (full x).symm)]
  constructor
  · intro h y e
    obtain ⟨z,xz,k⟩ := w.2 (R x) ⟨y,e⟩
    obtain ⟨t,_,tz,xt⟩ := h z xz
    exact k _ xt tz
  · exact fun h y e => False.elim (h y e)

theorem denseDerived (s : Serial R) (full : ∀ x, inField R x) :
    Dense R ↔ ∀ x, derived R (fun _ => True) x := by
  constructor
  · intro h x
    apply (limitPoint s full).mpr
    intro y e
    obtain ⟨z,l,r⟩ := h e
    exact ⟨z,True.intro,l,r⟩
  · intro h x y e
    obtain ⟨z,_,l,r⟩ := (limitPoint s full).mp (h y) _ e
    exact ⟨z,l,r⟩


/- X 18–24、30–36。逐字的“每一个子类”也包括空类及整个底域。
   本模型保留空段与全段。把无界子类排除在外会改变端点条件。 -/
def Complete (R : A → A → Prop) := ∀ F, ∃ x, Boundary R F x
def Median (R : A → A → Prop) (D : A → Prop) :=
  ∀ ⦃x y⦄, R x y → ∃ z, D z ∧ R x z ∧ R z y
def Cantorian (R : A → A → Prop) :=
  Complete R ∧ ∃ D, AlephZero D ∧ Median R D

theorem ratioGap : Dense lt ∧ ¬ Complete lt :=
  ⟨denseRatios,fun h => squareGap.1 (h lower)⟩

theorem wellWithoutTop : WellOrdered usual ∧ ¬ Complete usual := by
  refine ⟨natWell,?_⟩
  intro h
  obtain ⟨n,b⟩ := h (fun _ => True)
  exact Nat.lt_irrefl n ((b n).mpr ⟨n+1,True.intro,Nat.lt_succ_self _⟩)

theorem wellBoundedClass (w : WellOrdered R) (cap : ∃ x, ∀ y, F y → ¬ R x y) :
    ∃ a, Boundary R F a := by
  obtain ⟨z,hz,first⟩ := w.2 _ cap
  refine ⟨z,?_⟩
  intro x
  constructor
  · intro xz
    apply Classical.byContradiction
    exact fun no => first x (fun y fy e => no ⟨y,fy,e⟩) xz
  · rintro ⟨y,fy,xy⟩
    by_cases e : y=z
    · exact e ▸ xy
    · exact w.1.trans xy ((w.1.connected y z e).resolve_right (hz y fy))

theorem completeReverse (s : Serial R) (c : Complete R) : Complete (rev R) := by
  intro F
  let D := fun x => ∀ y, F y → ¬ R y x
  obtain ⟨z,b⟩ := c D
  refine ⟨z,?_⟩
  intro x
  constructor
  · intro zx
    apply Classical.byContradiction
    intro none
    have dx : D x := fun y fy e => none ⟨y,fy,e⟩
    exact s.diverse _ ((b _).mpr ⟨x,dx,zx⟩)
  · rintro ⟨y,fy,yx⟩
    have u : ¬ R y z := by
      intro yz
      obtain ⟨t,dt,yt⟩ := (b _).mp yz
      exact dt y fy yt
    by_cases e : y=z
    · exact e ▸ (show R y x from yx)
    · exact s.trans ((s.connected z y (Ne.symm e)).resolve_right u) yx

theorem lexComplete (p : Serial R) (c : Complete R) (k : Complete S) :
    Complete (lex R S) := by
  intro D
  obtain ⟨a,left⟩ := c (fun x => ∃ y, D (x,y))
  obtain ⟨b,right⟩ := k (fun y => D (a,y))
  refine ⟨(a,b),?_⟩
  rintro ⟨x,y⟩
  constructor
  · rintro (e|⟨eq,t⟩)
    · obtain ⟨u,⟨v,dv⟩,xu⟩ := (left x).mp e
      exact ⟨(u,v),dv,Or.inl xu⟩
    · change x=a at eq
      subst x
      obtain ⟨v,dv,yv⟩ := (right y).mp t
      exact ⟨(a,v),dv,Or.inr ⟨rfl,yv⟩⟩
  · rintro ⟨⟨u,v⟩,dv,h⟩
    simp only [lex,layers] at *
    rcases h with e|⟨rfl,e⟩
    · exact Or.inl ((left x).mpr ⟨u,⟨v,dv⟩,e⟩)
    · by_cases t : x=a
      · subst x
        exact Or.inr ⟨rfl,(right y).mpr ⟨v,dv,e⟩⟩
      · exact Or.inl ((p.connected x a t).resolve_right
          (fun ax => p.diverse a ((left a).mpr ⟨x,⟨v,dv⟩,ax⟩)))

theorem lexDense (d : Dense R) (e : Dense S) : Dense (lex R S) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simp only [lex,layers] at h
  rcases h with k|⟨rfl,k⟩
  · obtain ⟨z,xz,zu⟩ := d k
    exact ⟨(z,y),Or.inl xz,Or.inl zu⟩
  · obtain ⟨z,yz,zv⟩ := e k
    exact ⟨(x,z),Or.inr ⟨rfl,yz⟩,Or.inr ⟨rfl,zv⟩⟩

theorem medianDense (h : Median R F) : Dense R := by
  intro x y xy
  obtain ⟨z,_,e⟩ := h xy
  exact ⟨z,e⟩

theorem countableDense (h : Cantorian R) : Complete R ∧ Dense R :=
  ⟨h.1,by obtain ⟨_,_,m⟩ := h.2; exact medianDense m⟩

abbrev Reals := Cut lt
def before := part (R:=lt)
def rationalReals (X : Reals) := ∃ x, rationalCut x = X
theorem realSerial : Serial before := partSerial pointSerial
theorem realComplete : Complete before := fun F => ⟨_,unionBorder pointSerial F⟩

theorem rationalMedian : Median before rationalReals := by
  intro X Y xy
  obtain ⟨a,ya,xa⟩ : ∃ a, Y.val a ∧ ¬ X.val a := by
    apply Classical.byContradiction
    exact fun k => xy.2 (fun a ha => Classical.byContradiction fun l => k ⟨a,ha,l⟩)
  obtain ⟨b,yb,ab⟩ := Y.property.2 a ya
  refine ⟨rationalCut b,⟨b,rfl⟩,⟨?_,fun t => xa (t _ ab)⟩,
    ⟨fun z zb => Y.property.1 _ b zb yb,fun t => pointSerial.diverse b (t b yb)⟩⟩
  intro z xz
  have d : z ≠ a := fun e => xa (e ▸ xz)
  exact pointSerial.trans ((pointSerial.connected z a d).resolve_right
    (fun az => xa (X.property.1 a z az xz))) ab

theorem allCutsCantorian : Cantorian before := by
  have i : Inj rationalCut := by
    intro x y e
    apply Classical.byContradiction
    intro d
    rcases pointSerial.connected _ _ d with h|h
    · exact realSerial.diverse _ (e ▸ (preservesOrder _ _).mpr h)
    · exact realSerial.diverse _ (e ▸ (preservesOrder _ _).mpr h)
  exact ⟨realComplete,rationalReals,Same.compose ratiosCounted (countedPart i),rationalMedian⟩

theorem strictContinuity :
    Serial (lex before before) ∧ Complete (lex before before) ∧ Dense (lex before before) ∧
    ¬ Cantorian (lex before before) := by
  have d := medianDense rationalMedian
  refine ⟨layersSerial realSerial (fun _ => realSerial),
    lexComplete realSerial realComplete realComplete,lexDense d d,?_⟩
  rintro ⟨_,M,⟨m,_,all⟩,h⟩
  obtain ⟨y,e⟩ := (pointOpen unity).2
  obtain ⟨f,_,o⟩ := Same.reverse (continuum ⟨(unity,y),e⟩)
  apply diagonal (fun n => f (m n).val.1)
  intro P
  obtain ⟨X,rfl⟩ := o P
  have edge : lex before before (X,rationalCut unity) (X,rationalCut y) :=
    Or.inr ⟨rfl,(preservesOrder _ _).mpr e⟩
  obtain ⟨⟨a,b⟩,hm,l,r⟩ := h edge
  obtain ⟨n,hn⟩ := all ⟨(a,b),hm⟩
  refine ⟨n,?_⟩
  rw [hn]
  apply congrArg f
  change a = X
  rcases l with l|⟨eq,_⟩
  · exact (r.elim (fun t => False.elim (realSerial.asymmetric _ _ l t)) (fun t => t.1))
  · exact eq.symm


/- X 24–36。以严格上升列的值域代表进列。给定可数中介类，
   从任一没有末项的非空子类中抽出一列，恰好生成同样的前项类。 -/
def Ascends (R : A → A → Prop) (f : Nat → A) := ∀ n, R (f n) (f (n+1))
def values (f : Nat → A) := fun x => ∃ n, f n = x
def SeqLimit (R : A → A → Prop) (x : A) :=
  ∃ f : Nat → A, Ascends R f ∧ upper R (values f) x
def ClosedSide (R : A → A → Prop) :=
  ∀ f : Nat → A, Ascends R f → ∃ x, upper R (values f) x
def Perfect (R : A → A → Prop) :=
  (∀ x, SeqLimit R x ∨ SeqLimit (rev R) x) ∧ ClosedSide R ∧ ClosedSide (rev R)
def CountedMedian (R : A → A → Prop) := ∃ D, AlephZero D ∧ Median R D

theorem medianReverse (h : CountedMedian R) : CountedMedian (rev R) := by
  obtain ⟨D,k,d⟩ := h
  refine ⟨D,k,?_⟩
  intro x y e
  obtain ⟨z,dz,yz,zx⟩ := d e
  exact ⟨z,dz,zx,yz⟩

theorem fullMedian (s : Serial R) (h : CountedMedian R) (x : A) : inField R x := by
  obtain ⟨D,⟨f,i,_⟩,_⟩ := h
  have t (y : A) (ne : x≠y) : inField R x :=
    (s.connected _ _ ne).elim (fun e => Or.inl ⟨_,e⟩) (fun e => Or.inr ⟨_,e⟩)
  by_cases e : x=(f 0).val
  · exact t (f 1).val (fun h => Nat.zero_ne_one (i (Subtype.eq (e.symm.trans h))))
  · exact t _ e

theorem ascendsAll (s : Serial R) {f : Nat → A} (h : Ascends R f) {i j} (lt : i < j) :
    R (f i) (f j) := by
  induction j with
  | zero => exact False.elim (Nat.not_lt_zero i lt)
  | succ j ih =>
    by_cases e : i=j
    · subst i
      exact h j
    · exact s.trans (ih (by omega)) (h j)

theorem cofinalList (s : Serial R) (m : CountedMedian R) (init : ∃ x, F x)
    (more : ∀ x, F x → ∃ y, F y ∧ R x y) :
    ∃ f : Nat → A, Ascends R f ∧ Included (values f) F ∧ below R (values f) = below R F := by
  obtain ⟨D,⟨g,_,o⟩,k⟩ := m
  have extend (n : Nat) (x : Subtype F) :
      ∃ y : Subtype F, R x.val y.val ∧ (below R F (g n).val → R (g n).val y.val) := by
    obtain ⟨a,fa,xa⟩ := more _ x.property
    by_cases b : below R F (g n).val
    · obtain ⟨z,fz,gz⟩ := b
      by_cases az : R a z
      · exact ⟨⟨z,fz⟩,s.trans xa az,fun _ => gz⟩
      · by_cases e : z=a
        · exact ⟨⟨a,fa⟩,xa,fun _ => e ▸ gz⟩
        · exact ⟨⟨a,fa⟩,xa,fun _ => s.trans gz ((s.connected _ _ e).resolve_right az)⟩
    · exact ⟨⟨a,fa⟩,xa,fun v => False.elim (b v)⟩
  obtain ⟨z,fz⟩ := init
  let l : Nat → Subtype F := Nat.rec ⟨z,fz⟩ (fun n x => Classical.choose (extend n x))
  let f := fun n => (l n).val
  have h (n : Nat) : R (f n) (f (n+1)) ∧ (below R F (g n).val → R (g n).val (f (n+1))) :=
    Classical.choose_spec (extend n (l n))
  refine ⟨f,fun n => (h n).1,fun _ ⟨n,e⟩ => e ▸ (l n).property,?_⟩
  funext x
  apply propext
  constructor
  · rintro ⟨_,⟨n,rfl⟩,p⟩
    exact ⟨_,(l n).property,p⟩
  · rintro ⟨y,fy,xy⟩
    obtain ⟨t,dt,xt,ty⟩ := k xy
    obtain ⟨n,e⟩ := o ⟨t,dt⟩
    have q := (h n).2
    rw [e] at q
    exact ⟨_,⟨n+1,rfl⟩,s.trans xt (q ⟨y,fy,ty⟩)⟩

theorem closedFromComplete (s : Serial R) (full : ∀ x, inField R x)
    (h : Complete R) : ClosedSide R := by
  intro f up
  obtain ⟨x,b⟩ := h (values f)
  refine ⟨x,(upperBoundary s full).mpr ⟨b,?_⟩⟩
  rintro ⟨n,rfl⟩
  exact s.diverse _ ((b _).mpr ⟨_,⟨n+1,rfl⟩,up n⟩)

theorem borderFromClosed (s : Serial R) (m : CountedMedian R) (c : ClosedSide R)
    (init : ∃ x, F x) : ∃ x, Boundary R F x := by
  by_cases h : ∃ x, lastOf R F x
  · obtain ⟨x,k⟩ := h
    exact ⟨_,(borderTest s (fullMedian s m) x).mpr (Or.inl k)⟩
  · obtain ⟨f,p,_,e⟩ := cofinalList s m init ((withoutMaximum s (fullMedian s m) h).1)
    obtain ⟨x,hx⟩ := c f p
    have b := ((upperBoundary s (fullMedian s m)).mp hx).1
    refine ⟨x,?_⟩
    intro y
    exact (b y).trans (Iff.of_eq (congrFun e y))

theorem everyApproach (s : Serial R) (m : CountedMedian R) (x : A) (p : ∃ y, R y x) :
    SeqLimit R x := by
  obtain ⟨D,k,h⟩ := m
  have d := medianDense h
  have a (y : A) (yx : R y x) : ∃ z, R z x ∧ R y z := by
    obtain ⟨z,yz,zx⟩ := d yx
    exact ⟨z,zx,yz⟩
  obtain ⟨f,up,sub,e⟩ := cofinalList s ⟨D,k,h⟩ p a
  refine ⟨f,up,(upperBoundary s (fullMedian s ⟨D,k,h⟩)).mpr ⟨?_,fun t => s.diverse _ (sub x t)⟩⟩
  exact fun y => (show R y x ↔ below R (fun z => R z x) y from
    ⟨a y,fun ⟨_,zx,yz⟩ => s.trans yz zx⟩).trans (Iff.of_eq (congrFun e.symm y))

theorem cantorTest (s : Serial R) : Cantorian R ↔ Perfect R ∧ CountedMedian R := by
  constructor
  · rintro ⟨c,m⟩
    have full := fullMedian s m
    refine ⟨⟨?_,closedFromComplete s full c,closedFromComplete (afterReversal s)
      (fun x => (full x).symm) (completeReverse s c)⟩,m⟩
    intro x
    rcases full x with h|h
    · exact Or.inr (everyApproach (afterReversal s) (medianReverse m) x h)
    · exact Or.inl (everyApproach s m x h)
  · rintro ⟨⟨_,c,k⟩,m⟩
    refine ⟨?_,m⟩
    intro D
    by_cases h : ∃ x, D x
    · exact borderFromClosed s m c h
    · have mt := medianReverse m
      obtain ⟨F,⟨f,_,_⟩,_⟩ := m
      obtain ⟨x,b⟩ := borderFromClosed (afterReversal s) mt k
        (F:=fun _ => True) ⟨(f 0).val,True.intro⟩
      refine ⟨x,?_⟩
      exact fun y => ⟨fun yx => False.elim (s.diverse x ((b x).mpr ⟨y,True.intro,yx⟩)),
        fun ⟨z,dz,_⟩ => False.elim (h ⟨z,dz⟩)⟩


/- 第24段，用每个比各有两张相邻副本来隔离循环 9 例的序结构。
   左副本可从左逼近，右副本可从右逼近，两副本中间却没有第三项。 -/
def splitOrder := lex lt (finOrder 2)

theorem splitOneSided : Serial splitOrder ∧ ¬ Dense splitOrder ∧
    ∀ x, derived splitOrder (fun _ => True) x ∨ derived (rev splitOrder) (fun _ => True) x := by
  have s : Serial splitOrder := layersSerial pointSerial (fun _ => (finWell 2).1)
  have full (x) : inField splitOrder x := by
    obtain ⟨z,xz⟩ := (pointOpen x.1).2
    exact Or.inl ⟨(z,0),Or.inl xz⟩
  refine ⟨s,?_,?_⟩
  · intro dense
    have e : splitOrder (unity,0) (unity,1) := Or.inr ⟨rfl,Nat.lt_succ_self 0⟩
    obtain ⟨⟨p,i⟩,l,r⟩ := dense e
    simp only [splitOrder,lex,layers,finOrder] at l r
    rcases l with l|⟨h,l⟩ <;> rcases r with r|⟨t,r⟩
    · exact pointSerial.asymmetric _ _ l r
    · exact pointSerial.diverse _ (t ▸ l)
    · exact pointSerial.diverse _ (h ▸ r)
    · omega
  · rintro ⟨p,i⟩
    by_cases e : i=0
    · left
      apply (limitPoint s full).mpr
      rintro ⟨q,j⟩ h
      simp only [splitOrder,lex,layers,finOrder] at h
      rcases h with h|⟨_,h⟩
      · obtain ⟨r,l,t⟩ := pointDense h
        exact ⟨(r,0),True.intro,Or.inl l,Or.inl t⟩
      · omega
    · right
      apply (limitPoint (afterReversal s) (fun x => (full x).symm)).mpr
      rintro ⟨q,j⟩ h
      simp only [rev,splitOrder,lex,layers,finOrder] at h
      rcases h with h|⟨_,h⟩
      · obtain ⟨r,l,t⟩ := pointDense h
        exact ⟨(r,0),True.intro,Or.inl t,Or.inl l⟩
      · omega

end PhilosophyLean.Russell.Book.Infinite

/- 《算术基础》§§17、67、77、88。条件式一段借用上文 1879 年式 1、2、5。 -/
namespace PhilosophyLean.Frege.Book.Recognition
open PhilosophyLean.Frege Original133
open Original133.D (mp)

/-- §§74–78, pp. 87–91, §88, p. 101. The displayed conjunction links the calculation in §77 to
§78(1). It instantiates the existential clause for immediate succession with the object zero
itself. -/
theorem oneFromRemovalOfZero :
    ∀ (A : Type) (C : (Counting A A)), (Counting.count C ((without (fun (x : A) => x =
      (Counting.zero C)) ((Counting.zero C))))) = (Counting.zero C) ∧ (Counting.Next C
      ((Counting.zero C)) ((one C))) ∧ (∀ (n : A), (Counting.Next C ((Counting.zero C)) n) ↔ n =
      (one C)) := by
  intro A C
  have z : C.count (without (fun x => x = C.zero) C.zero) = C.zero :=
    (C.zeroIff _).mpr (fun _ h => h.2 h.1)
  have step : C.Next C.zero (one C) := ⟨fun x => x = C.zero,C.zero,rfl,z,rfl⟩
  exact ⟨z,step,fun _ => ⟨afterZero C,fun e => e.symm ▸ step⟩⟩

/-- §§75–78, pp. 88–91, §88, p. 101. The forward proof uses existence and uniqueness in
§78(2–3). In the reverse direction the instance and the remainder witness the immediate
succession of the number of F to zero. -/
theorem removingTheOnlyObject :
    ∀ (A : Type) (C : (Counting A A)) (F : A → Prop), (Counting.count C F) = (one C) ↔ (∃ (x : A),
      (F x) ∧ (Counting.count C ((without F x))) = (Counting.zero C)) := by
  intro A C F
  constructor
  · intro h
    obtain ⟨⟨x,hx⟩,uniq⟩ := (C.oneIff C.zero F).mp h
    exact ⟨x,hx,(C.zeroIff _).mpr (fun y hy => hy.2 (uniq y x hy.1 hx))⟩
  · rintro ⟨x,hx,z⟩
    exact ((oneFromRemovalOfZero A C).2.2 _).mp ⟨F,x,hx,z,rfl⟩

/-- §17, pp. 23–24, with Begriffsschrift (2), (5). Formula (5) attaches h to the first premise
of the rule. Formula (2) then uses the other consequence of h. -/
theorem commonAntecedent :
    ∀ (a b p h : Prop), (D (a → b → p)) → (D (h → a)) → (D (h → b)) → (D (h → p)) := by
  intro a b p h step ha hb
  exact mp (mp n2 (mp (mp n5 step) ha)) hb

/-- §17, pp. 23–24, with Begriffsschrift (1), (2), (5). The letter h collects the outstanding
conditions. This reconstruction uses the propositions and rules in our typed reading of the
1879 calculus. It applies to rules and definition steps already rendered there. -/
theorem proofUnderACondition :
    ∀ (S : (Calculus Prop)) (h p : Prop) (t : (ProofTree S p)), (∀ (q : Prop), (Calculus.initial S
      q) = (some Origin.logic) → (D q)) → (∀ (a b q : Prop), (Calculus.introduces S a b q) ∨
      (Calculus.combines S a b q) → (D (a → b → q))) → (∀ (q : Prop), (cited t q) →
      (Calculus.initial S q) ≠ (some Origin.logic) → (D (h → q))) → (D (h → p)) ∧ ((D h) → (D p)) := by
  intro S h p t logic rule premise
  suffices claim : D (h → p) from ⟨claim,mp claim⟩
  induction t with
  | @root p k e =>
    by_cases l : S.initial p = some Origin.logic
    · exact mp n1 (logic p l)
    · exact premise p rfl l
  | define step _ _ l r =>
    exact commonAntecedent _ _ _ _ (rule _ _ _ (Or.inl step))
      (l fun q c => premise q (Or.inl c)) (r fun q c => premise q (Or.inr c))
  | infer step _ _ l r =>
    exact commonAntecedent _ _ _ _ (rule _ _ _ (Or.inr step))
      (l fun q c => premise q (Or.inl c)) (r fun q c => premise q (Or.inr c))

/-- §§76–78, pp. 89–91, §88, p. 101. This step uses uniqueness of the predecessor. The auxiliary
lemma uses uniqueness of the successor. These are the two directions of uniqueness in §78(5)
together with existence at one and the zero criterion. The final observation in §78
distinguishes uniqueness from the claim of existence at every term. -/
theorem predecessorOfOne :
    ∀ (A : Type) (C : (Counting A A)) (m : A), ((Counting.Next C m ((one C))) ↔ m = (Counting.zero
      C)) ∧ ¬(Counting.Next C m ((Counting.zero C))) := by
  intro A C m
  have step := (oneFromRemovalOfZero A C).2.1
  exact ⟨⟨fun prev => C.previousUnique prev step,fun e => e.symm ▸ step⟩,C.noBeforeZero⟩

/- §67 参看 §77。「等于 i」同「等于 j」两概念的数。 -/
def singled (i : Nat) := fun t => t = i
def object (i : Nat) := numberExtension (singled i)

theorem directComparison (i j : Nat) : object i = object j := by
  have uniq (a : Nat) (x y : Subtype (singled a)) : x = y :=
    subEquality (Eq.trans x.property (Eq.symm y.property))
  apply equalNumberExtensions
  exact ⟨graph (fun _ => ⟨j,rfl⟩) (fun _ => uniq _ _ _)
    (fun y => ⟨⟨i,rfl⟩,uniq _ _ y⟩)⟩

/-- §§67–68, pp. 78–80, §77, p. 90. This applies §67 to number extensions. An extensional
property survives substitution of the second presentation for the first, while the
specification of a particular singleton does not. -/
theorem differentWaysOfGivingOne :
    ∀ (i j : Nat), i ≠ j → (singled i) ≠ (singled j) ∧ (object i) = (object j) ∧ (∀ (P : ((Nat →
      Prop) → Prop) → Prop), (P ((object i))) ↔ (P ((object j)))) ∧ ¬(∃ (P : ((Nat → Prop) → Prop)
      → Prop), ∀ (k : Nat), (P ((object k))) ↔ (singled k) = (singled i)) := by
  intro i j ne
  have diff : singled i ≠ singled j := fun e => ne ((Iff.of_eq (congrFun e i)).mp rfl)
  have eq := directComparison i j
  refine ⟨diff,eq,fun P => Iff.of_eq (congrArg P eq),?_⟩
  rintro ⟨P,h⟩
  have pp : P (object i) := (h i).mpr rfl
  exact diff ((h j).mp (eq ▸ pp)).symm

/-- §§17、90–91，注107。允许把相等传递与式133的三次运用分离都写成
一次推理。新规则可以任意嵌套，用过它们的推演都能还原成原演算的推演。 -/
inductive Brief : Prop → Prop
  | old {p : Prop} : D p → Brief p
  | applyTo {p q : Prop} : Brief (p → q) → Brief p → Brief q
  | join {B : Type} {x y z : B} : Brief (x = y) → Brief (y = z) → Brief (x = z)
  | compare {B : Type} {R : B → B → Prop} {x m y} :
      Brief (U R) → Brief (S R x m) → Brief (S R x y) → Brief (C R m y)

theorem expand {p} (h : Brief p) : D p := by
  induction h with
  | old e => exact e
  | applyTo _ _ f u => exact mp f u
  | @join B x y z _ _ u v => exact mp (mp (n52 (fun t => x = t)) v) u
  | compare _ _ _ u v w => exact mp (mp (mp n133 u) v) w

theorem shorter (p : Prop) : Brief p ↔ D p := ⟨expand,Brief.old⟩

/-- §§6, 91, pp. 7–8, 104 n. *, cf. Begriffsschrift (52), (54). We apply the derived rule for
joining equalities to the calculation discussed on p. 7. Formula (52) makes both changes
within a sum explicit. The change of parentheses remains a separate premise. -/
theorem expandTheAdditionOfTwoAndTwo :
    ∀ (A : Type) (add : A → A → A) (one two three four : A), (Brief (two = (add one one))) →
      (Brief ((add two ((add one one))) = (add ((add two one)) one))) → (Brief ((add two one) =
      three)) → (Brief ((add three one) = four)) → (D ((add two two) = four)) := by
  intro A add one two three four d₂ step d₃ d₄
  have top : Brief (add two two = add two (add one one)) :=
    .applyTo (.applyTo (.old (n52 (fun t => add two two = add two t))) d₂)
      (.old (n54 (add two two)))
  have lower : Brief (add (add two one) one = add three one) :=
    .applyTo (.applyTo (.old (n52 (fun t => add (add two one) one = add t one))) d₃)
      (.old (n54 (add (add two one) one)))
  exact expand (.join (.join top step) (.join lower d₄))

end PhilosophyLean.Frege.Book.Recognition

/- §§56、68–69、73、79–81、107–108。先求外延的成员与严格跟随的条件，再给出列上计数的另一种解释。 -/
namespace PhilosophyLean.Frege.Book.Reserved
open PhilosophyLean.Frege Independent ExtensionTest Original133
variable {A : Type}

/-- §69。以 F 自身为例，从两个数外延的成员逐一相同推出等数。 -/
theorem members (F G : A → Prop) :
    (∀ H, numberExtension F H ↔ numberExtension G H) ↔ Equinumerous F G :=
  ⟨fun h => (h F).mp (reflMatch F),fun e => sameMembersOfNumberExtension e⟩

/-- §80 只要求把归纳施于所论系列。式84已给出严格后项上的推理，
式98允许略过中间项。两者均保持为条件证明。 -/
theorem restricted (R : A → A → Prop) (P : A → Prop) (x y z : A) :
    D (H R P → P x → S R x y → P y) ∧ D (S R x y → S R y z → S R x z) ∧
    (Hereditary R P → P x → Reach R x y → P y) := by
  refine ⟨n84,n98,?_⟩
  intro her base ry
  rcases ry with rfl|h
  · exact base
  · exact sound n84 (inheritanceOrder.mpr her) base (strictOrder.mpr h)

/-- 把“所有对象都能这样归纳”移至左端，恰好要有右端的穷尽。
此项没有随式84、98得到。 -/
theorem exhaustion (f : A → A) (r : A) :
    (∀ P : A → Prop, P r → (∀ x, P x → P (f x)) → ∀ x, P x) ↔
    ∀ x, Reach (fun u v => f u = v) r x := by
  constructor
  · intro all
    exact all (Reach (fun u v => f u = v) r) (Or.inl rfl)
      (fun _ h => Or.inr (reachStep h rfl))
  · intro cover P base step x
    exact (restricted _ P r x r).2.2 (by rintro a b h e; exact e ▸ step a h) base (cover x)

/- 先把每个初段的位置 i 移到 f i。未用位置没有成员。只需性质 f 是单射，
不用指定哪个 F 有多少项。 -/
variable (L : Ray A) (f : A → A)
def staged (a : A) (F : A → Prop) :=
  ∃ i, f i = a ∧ Equinumerous F (L.sectionAt i)

theorem atUsed (inj : ∀ x y, f x = f y → x = y) (i) :
    staged L f (f i) = L.read i := by
  funext F
  apply propext
  constructor
  · rintro ⟨j,h,m⟩
    exact inj j i h ▸ m
  · exact fun h => ⟨i,rfl,h⟩

theorem noEntry (a : A) :
    (∃ F, staged L f a F) ↔ ∃ i, f i = a := by
  constructor
  · exact fun ⟨_,i,e,_⟩ => ⟨i,e⟩
  · exact fun ⟨i,e⟩ => ⟨L.sectionAt i,i,e,reflMatch _⟩

theorem shifted (inj : ∀ x y, f x = f y → x = y) :
    Represents (staged L f) := by
  intro F
  obtain ⟨i,m,u⟩ := L.independentReading F
  refine ⟨f i,(atUsed L f inj i).trans m,?_⟩
  intro b eq
  have hit := (Iff.of_eq (congrFun eq F)).mpr (reflMatch F)
  obtain ⟨j,rfl⟩ := (noEntry L f b).mp ⟨F,hit⟩
  exact congrArg f (u _ ((atUsed L f inj _).symm.trans eq))

/-- 每个有成员的位置都恰表一个数外延。因而所得计数恰好以 f 的值域作值域。 -/
theorem countOnlyNow (inj : ∀ x y, f x = f y → x = y) :
    ∃ K : Counting A A, (∀ F a, K.count F = a ↔ staged L f a F) ∧
      ∀ a, (∃ F, K.count F = a) ↔ ∃ i, f i = a := by
  obtain ⟨K,h⟩ := (fixedReading _).mp (shifted L f inj)
  have criterion (F a) : K.count F = a ↔ staged L f a F := by
    rw [h,← Other.mixedExtent]
    constructor
    · exact fun e => (Iff.of_eq (congrFun e F)).mp (reflMatch F)
    · rintro ⟨i,rfl,r⟩
      rw [atUsed L f inj]
      exact equalNumberExtensions r
  refine ⟨K,criterion,fun a => ?_⟩
  exact (show (∃ F, K.count F = a) ↔ ∃ F, staged L f a F from
    ⟨fun ⟨F,m⟩ => ⟨F,(criterion F a).mp m⟩,fun ⟨F,m⟩ => ⟨F,(criterion F a).mpr m⟩⟩).trans
    (noEntry L f a)


/-- §§79–81, 107, pp. 92–94, 117, model. The exhaustion premise gives reachability from the
root. A distinct reachable term has a final step into it. -/
theorem stepRange :
    ∀ (A : Type) (L : (Ray A)) (a : A), (∃ (x : A), (Ray.step L x) = a) ↔ a ≠ (Ray.root L) := by
  intro A L a
  constructor
  · rintro ⟨x,rfl⟩
    exact L.missed x
  · intro ne
    have h := (exhaustion L.step L.root).mp L.exhaust a
    obtain ⟨x,_,e⟩ := lastEdge (h.resolve_left (Ne.symm ne))
    exact ⟨x,e⟩

/-- §§56, 68–69, 107, pp. 68, 80–81, 117, model. This specifies an interpretation for mixed
identities, including a named object outside the range. The arrangement of the given series is
an extra premise. -/
theorem shiftedNumberRange :
    ∀ (A : Type) (L : (Ray A)), ∃ (K : (Counting A A)), (∀ (F : A → Prop) (a : A), (Counting.count
      K F) = a ↔ (staged L ((Ray.step L)) a F)) ∧ (∀ (a : A), (∃ (F : A → Prop), (Counting.count K
      F) = a) ↔ a ≠ (Ray.root L)) := by
  intro A L
  obtain ⟨K,crit,ran⟩ := countOnlyNow L L.step L.cancel
  exact ⟨K,crit,fun a => (ran a).trans (stepRange A L a)⟩


/-- §§56, 68–69, 77, 107, pp. 68, 80–81, 90, 117, model. Use the range just computed. The
number of the singleton of the root immediately succeeds zero and hence is one by §77. -/
theorem nonNumberSingleton :
    ∀ (A : Type) (L : (Ray A)), ∃ (K : (Counting A A)), (∀ (F : A → Prop), (Counting.count K F) ≠
      (Ray.root L)) ∧ (Counting.count K (fun (x : A) => x = (Ray.root L))) = (one K) ∧ (one K) ≠
      (Ray.root L) := by
  intro A L
  obtain ⟨K,_,ran⟩ := shiftedNumberRange A L
  have miss (F) : K.count F ≠ L.root := fun h => (ran L.root).mp ⟨F,h⟩ rfl
  exact ⟨K,miss,afterZero K (K.singletonStep L.root),miss _⟩

end PhilosophyLean.Frege.Book.Reserved

/-!
§§95–104、109。以下是对再认要求的数学补证。沿用本项目另一书已验证的
正有理点和开下段。先排除没有上界的段，把空段当零，再由差和坐标解释各类名字。
这里没有用“任何要求都自动有解”，也没有把这套构造归作弗雷格的原证明。
-/
namespace PhilosophyLean.Frege.Book.Signed
open PhilosophyLean.Russell.Book PhilosophyLean.Russell.Book.Expansion
local notation "r" => atRatio
local infix:50 " ≺ " => lt

def sumCut (X Y : Cut lt) : Cut lt :=
  ⟨fun t => X.val t ∨ Y.val t ∨ values plus X Y t,by
    constructor
    · rintro x y h (hx|hy|hz)
      · exact Or.inl (X.property.1 x y h hx)
      · exact Or.inr (Or.inl (Y.property.1 x y h hy))
      · exact Or.inr (Or.inr ((cutOperations X Y).1.1 x y h hz))
    · rintro x (a|a|a)
      · obtain ⟨y,b,c⟩ := X.property.2 _ a
        exact ⟨y,Or.inl b,c⟩
      · obtain ⟨y,b,c⟩ := Y.property.2 _ a
        exact ⟨y,Or.inr (Or.inl b),c⟩
      · obtain ⟨y,b,c⟩ := (cutOperations X Y).1.2 _ a
        exact ⟨y,Or.inr (Or.inr b),c⟩⟩

def prodCut (X Y : Cut lt) : Cut lt := ⟨_,(cutOperations X Y).2⟩
theorem larger (p q : Pos) : r p ≺ r (plus p q) := by
  rw [pointLt]
  simp only [plus,Nat.add_mul]
  rw [show p.m*(p.n*q.n) = p.m*q.n*p.n by ac_rfl]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.mul_pos q.pm p.pn) p.pn)

theorem both {op : Pos → Pos → Pos} (c : Compatible op) {a b x y : Pos}
    (i : r a ≺ r x) (j : r b ≺ r y) : r (op a b) ≺ r (op x y) := by
  apply pointSerial.trans ((c.2 _ _ b).mpr i)
  rw [c.1 x b,c.1 x y]
  exact (c.2 _ _ x).mpr j

/-- 把“有上界”写入类型，防止无限段吸收任意增量。 -/
structure Magnitude where
  down : Cut lt
  bound : ∃ p : Pos, ∀ a : Pos, down.val (r a) → r a ≺ r p

abbrev M := Magnitude
def has (X : M) (p : Pos) := X.down.val (r p)
def below (p : Pos) : M := ⟨rationalCut (r p),p,fun _ h => h⟩
instance : OfNat M 0 := ⟨⟨emptyCut,onePos,fun _ h => False.elim h⟩⟩
instance : OfNat M 1 := ⟨below onePos⟩
instance : Add M := ⟨fun X Y => ⟨sumCut X.down Y.down,by
  obtain ⟨p,h⟩ := X.bound
  obtain ⟨q,k⟩ := Y.bound
  refine ⟨plus p q,?_⟩
  rintro a (u|v|⟨b,d,u,v,e⟩)
  · exact pointSerial.trans (h a u) (larger p q)
  · rw [plusComm]
    exact pointSerial.trans (k a v) (larger q p)
  · rw [e]
    exact both (op := plus) ⟨plusComm,addComparison⟩ (h b u) (k d v)⟩⟩

instance : Mul M := ⟨fun X Y => ⟨prodCut X.down Y.down,by
  obtain ⟨p,h⟩ := X.bound
  obtain ⟨q,k⟩ := Y.bound
  refine ⟨times p q,?_⟩
  rintro a ⟨b,d,u,v,e⟩
  rw [e]
  exact both (op := times) ⟨timesComm,productComparison⟩ (h b u) (k d v)⟩⟩

variable {X Y Z : M} {p q t : Pos}
theorem equal (h : ∀ a, has X a ↔ has Y a) : X = Y := by
  have e : X.down = Y.down := by
    apply Subtype.eq
    funext x
    obtain ⟨a,rfl⟩ := writePoint x
    exact propext (h a)
  cases X
  cases Y
  cases e
  rfl

theorem less (h : r p ≺ r q) (k : has X q) : has X p := X.down.property.1 _ _ h k
theorem move (h : r p = r q) (k : has X q) : has X p := by
  unfold has at *
  rw [h]
  exact k

theorem sumMem : has (X+Y) p ↔ has X p ∨ has Y p ∨
    ∃ a b, has X a ∧ has Y b ∧ r p = r (plus a b) := Iff.rfl
theorem prodMem : has (X*Y) p ↔
    ∃ a b, has X a ∧ has Y b ∧ r p = r (times a b) := Iff.rfl

theorem sumIn (a : has X p) (b : has Y q) : has (X+Y) (plus p q) :=
  sumMem.mpr (Or.inr (Or.inr ⟨p,q,a,b,rfl⟩))
theorem prodIn (a : has X p) (b : has Y q) : has (X*Y) (times p q) :=
  prodMem.mpr ⟨p,q,a,b,rfl⟩
theorem left (a : has X p) : has (X+Y) p := sumMem.mpr (Or.inl a)
theorem right (a : has Y p) : has (X+Y) p := sumMem.mpr (Or.inr (Or.inl a))
theorem sumFlip (h : has (X+Y) p) : has (Y+X) p := by
  rcases sumMem.mp h with a|b|⟨i,j,a,b,e⟩
  · exact right a
  · exact left b
  · rw [plusComm] at e
    exact move e (sumIn b a)
theorem sumComm (X Y : M) : X+Y = Y+X := equal (fun _ => ⟨sumFlip,sumFlip⟩)
theorem prodFlip (h : has (X*Y) p) : has (Y*X) p := by
  obtain ⟨i,j,a,b,e⟩ := prodMem.mp h
  rw [timesComm] at e
  exact move e (prodIn b a)
theorem prodComm (X Y : M) : X*Y = Y*X := equal (fun _ => ⟨prodFlip,prodFlip⟩)
theorem sumZero (X : M) : X+0 = X := by
  apply equal
  intro a
  refine ⟨fun h => ?_,left⟩
  rcases sumMem.mp h with h|h|⟨_,_,_,h,_⟩
  · exact h
  · exact False.elim h
  · exact False.elim h
theorem prodZero (X : M) : X*0 = 0 :=
  equal fun _ => ⟨fun h => by obtain ⟨_,_,_,b,_⟩ := prodMem.mp h; exact b,
    fun h => False.elim h⟩

theorem plusAssoc (a b d : Pos) : plus (plus a b) d = plus a (plus b d) := by
  apply posExt
  · simp only [plus,Nat.add_mul,Nat.mul_add]
    ac_rfl
  · simp only [plus]
    ac_rfl
theorem timesAssoc (a b d : Pos) : times (times a b) d = times a (times b d) :=
  posExt (Nat.mul_assoc _ _ _) (Nat.mul_assoc _ _ _)

theorem turnSum (h : has (X+(Y+Z)) p) : has ((X+Y)+Z) p := by
  rcases sumMem.mp h with a|b|⟨i,j,a,b,e⟩
  · exact left (left a)
  · rcases sumMem.mp b with b|d|⟨u,v,b,d,f⟩
    · exact left (right b)
    · exact right d
    · exact move f (sumIn (right b) d)
  · rcases sumMem.mp b with b|d|⟨u,v,b,d,f⟩
    · exact move e (left (sumIn a b))
    · exact move e (sumIn (left a) d)
    · have m := independent (op := plus) ⟨plusComm,addComparison⟩ (rfl : r i = _) f
      rw [← plusAssoc] at m
      exact move (e.trans m) (sumIn (sumIn a b) d)

theorem sumAssoc (X Y Z : M) : X+Y+Z = X+(Y+Z) := by
  apply equal
  intro a
  refine ⟨fun h => ?_,turnSum⟩
  rw [sumComm _ Z,sumComm X Y] at h
  rw [sumComm X _,sumComm Y Z]
  exact turnSum h
theorem turnProduct (h : has (X*(Y*Z)) p) : has ((X*Y)*Z) p := by
  obtain ⟨i,j,a,b,e⟩ := prodMem.mp h
  obtain ⟨u,v,b,d,f⟩ := prodMem.mp b
  have m := independent (op := times) ⟨timesComm,productComparison⟩ (rfl : r i = _) f
  rw [← timesAssoc] at m
  exact move (e.trans m) (prodIn (prodIn a b) d)

theorem productAssoc (X Y Z : M) : X*Y*Z = X*(Y*Z) := by
  apply equal
  intro a
  refine ⟨fun h => ?_,turnProduct⟩
  rw [prodComm _ Z,prodComm X Y] at h
  rw [prodComm X _,prodComm Y Z]
  exact turnProduct h

instance : Std.Associative (α:=M) (· + ·) := ⟨sumAssoc⟩
instance : Std.Commutative (α:=M) (· + ·) := ⟨sumComm⟩
instance : Std.Associative (α:=M) (· * ·) := ⟨productAssoc⟩
instance : Std.Commutative (α:=M) (· * ·) := ⟨prodComm⟩

theorem room (h : has X p) : ∃ b, has X b ∧ r p ≺ r b := by
  obtain ⟨v,a,b⟩ := X.down.property.2 _ h
  obtain ⟨w,rfl⟩ := writePoint v
  exact ⟨w,a,b⟩

theorem common (h : has X p) (k : has X q) :
    ∃ b, has X b ∧ r p ≺ r b ∧ r q ≺ r b := by
  by_cases e : r p = r q
  · obtain ⟨b,m,l⟩ := room h
    exact ⟨b,m,l,e ▸ l⟩
  rcases pointSerial.connected _ _ e with l|l
  · obtain ⟨b,m,n⟩ := room k
    exact ⟨b,m,pointSerial.trans l n,n⟩
  · obtain ⟨b,m,n⟩ := room h
    exact ⟨b,m,n,pointSerial.trans l n⟩

/-- 分配律的逆向。两项积原本可能取左因子的两个不同近似，
在该开下段中换一个共同的更大近似，才可合回一个积。 -/
theorem prodSum (X Y Z : M) : X*(Y+Z) = X*Y + X*Z := by
  apply equal
  intro w
  constructor
  · intro h
    obtain ⟨i,j,x,a,e⟩ := prodMem.mp h
    rcases sumMem.mp a with y|z|⟨u,v,y,z,f⟩
    · exact move e (left (prodIn x y))
    · exact move e (right (prodIn x z))
    · have m := independent (op := times) ⟨timesComm,productComparison⟩ (rfl : r i = _) f
      exact move ((e.trans m).trans (distribute i u v).symm) (sumIn (prodIn x y) (prodIn x z))
  · intro h
    rcases sumMem.mp h with h|h|⟨a,b,h,k,e⟩
    · obtain ⟨u,v,x,y,f⟩ := prodMem.mp h
      exact move f (prodIn x (left y))
    · obtain ⟨u,v,x,z,f⟩ := prodMem.mp h
      exact move f (prodIn x (right z))
    · obtain ⟨i,j,x,y,f⟩ := prodMem.mp h
      obtain ⟨u,v,t,z,g⟩ := prodMem.mp k
      obtain ⟨s,d,l,m⟩ := common x t
      have a' := (productComparison i s j).mpr l
      have b' := (productComparison u s v).mpr m
      rw [← f] at a'
      rw [← g] at b'
      exact move e (less (both (op:=plus) ⟨plusComm,addComparison⟩ a' b')
        (move (distribute s j v) (prodIn d (sumIn y z))))

theorem timesOne (a : Pos) : times a onePos = a := posExt (Nat.mul_one _) (Nat.mul_one _)
theorem overTest (a b c : Pos) : r (over a b) ≺ r c ↔ r a ≺ r (times c b) := by
  rw [← productComparison _ _ b,cancelOver]

theorem prodOne (X : M) : X*1 = X := by
  apply equal
  intro a
  constructor
  · intro h
    obtain ⟨i,j,x,y,e⟩ := prodMem.mp h
    have l := (productComparison j onePos i).mpr y
    rw [timesComm j,timesComm onePos,timesOne] at l
    exact move e (less l x)
  · intro h
    obtain ⟨b,x,l⟩ := room h
    have t : has 1 (over a b) := (overTest a b onePos).mpr
      (by rw [timesComm,timesOne]; exact l)
    have e := cancelOver a b
    rw [timesComm] at e
    exact move e.symm (prodIn x t)

theorem rationalSum (p q : Pos) : below p + below q = below (plus p q) := by
  apply equal
  intro a
  constructor
  · intro h
    change r a ≺ r (plus p q)
    rcases sumMem.mp h with h|h|⟨i,j,x,y,e⟩
    · exact pointSerial.trans h (larger p q)
    · rw [plusComm]
      exact pointSerial.trans h (larger q p)
    · rw [e]
      exact both (op := plus) ⟨plusComm,addComparison⟩ (a:=i) (b:=j) x y
  · intro h
    have l : r a ≺ r (plus p q) := h
    exact move ((distribute (over a (plus p q)) p q).trans (cancelOver a (plus p q))).symm
      (sumIn (scaleLess l p) (scaleLess l q))

theorem rationalProduct (p q : Pos) : below p * below q = below (times p q) := by
  apply equal
  intro a
  constructor
  · intro h
    obtain ⟨i,j,x,y,e⟩ := prodMem.mp h
    change r a ≺ r (times p q)
    rw [e]
    exact both (op := times) ⟨timesComm,productComparison⟩ (a:=i) (b:=j) x y
  · intro h
    obtain ⟨u,l,m⟩ := pointDense ((overTest a q p).mpr h)
    obtain ⟨i,rfl⟩ := writePoint u
    have j := (overTest a q i).mp l
    rw [timesComm] at j
    have n := (overTest a i q).mpr j
    have e := cancelOver a i
    rw [timesComm] at e
    exact move e.symm (prodIn m n)

/-- 正有理点间的实际差，给后面的消去法一个固定的增量。 -/
theorem gap (h : r p ≺ r q) : ∃ d, r (plus p d) = r q := by
  have k := pointLt.mp h
  let d : Pos := ⟨q.m*p.n - p.m*q.n, p.n*q.n,Nat.sub_pos_of_lt k,Nat.mul_pos p.pn q.pn⟩
  refine ⟨d,pointEq.mpr ?_⟩
  have eq : (plus p d).m = (q.m*p.n)*p.n := by
    simp only [plus,d]
    rw [show p.m*(p.n*q.n) = p.m*q.n*p.n by ac_rfl,← Nat.add_mul,
      Nat.add_sub_of_le (Nat.le_of_lt k)]
  rw [eq]
  simp only [plus,d]
  ac_rfl

theorem outside (h : has X p) (k : ¬has X q) : r p ≺ r q := by
  have ne : r p ≠ r q := fun e => k (move e.symm h)
  exact (pointSerial.connected _ _ ne).resolve_right (fun g => k (less g h))

/-- 每次加同一正有理增量的列不能留在一个有界段内。 -/
theorem escape (d : Pos) (first : has X d)
    (again : ∀ a, has X a → has X (plus a d)) : False := by
  let many := fun n : Nat => (⟨(n+1)*d.m,d.n,Nat.mul_pos (Nat.succ_pos n) d.pm,d.pn⟩ : Pos)
  have all (n : Nat) : has X (many n) := by
    induction n with
    | zero => exact move (congrArg atRatio (posExt (Nat.one_mul _) rfl)) first
    | succ n ih =>
      apply move _ (again _ ih)
      rw [pointEq]
      simp only [many,plus,Nat.succ_mul,Nat.add_mul]
      ac_rfl
  obtain ⟨b,u⟩ := X.bound
  have small := pointLt.mp (u _ (all (b.m*d.n)))
  change (b.m*d.n+1)*d.m*b.n < b.m*d.n at small
  have l := Nat.mul_le_mul_left (b.m*d.n+1) (Nat.mul_pos d.pm b.pn : 1 ≤ d.m*b.n)
  rw [Nat.mul_one,← Nat.mul_assoc] at l
  omega

theorem force (absent : ¬has Y p) (h : has (Y+Z) (plus p q)) : has Z q := by
  rcases sumMem.mp h with h|h|⟨i,j,a,b,e⟩
  · exact False.elim (absent (less (larger p q) h))
  · rw [plusComm] at h
    exact less (larger q p) h
  · have k := (addComparison i p j).mpr (outside a absent)
    rw [← e,plusComm p q,plusComm p j] at k
    exact less ((addComparison _ _ _).mp k) b

/-- 消去共同加数。若 X 在 Y 之外还有一点 p，就有 p+d 也在 X 内。
由 X+Z=Y+Z 先迫使 d 在 Z 内，再迫使每个已有点加 d 仍在 Z 内。 -/
theorem reflectSum (e : X+Z = Y+Z) (h : has X p) : has Y p := by
  apply Classical.byContradiction
  intro no
  obtain ⟨b,v,k⟩ := room h
  obtain ⟨d,g⟩ := gap k
  have m := move g v
  have first : has Z d := force no (e ▸ (left (Y:=Z) m))
  apply escape d first
  intro a u
  apply force no
  rw [← e,plusComm a d,← plusAssoc]
  exact sumIn m u

theorem cancel {X Y Z : M} (e : X+Z = Y+Z) : X = Y :=
  equal fun _ => ⟨reflectSum e,reflectSum e.symm⟩

/-- 有符号量。差 (a,b) 与差 (c,d) 相同，当且仅当 a+d=c+b。 -/
abbrev Raw := M × M
def balanced (x y : Raw) := x.1 + y.2 = y.1 + x.2
theorem balanceTrans {x y z : Raw} (h : balanced x y) (k : balanced y z) :
    balanced x z := by
  unfold balanced at *
  apply cancel (Z:=y.2)
  calc
    _ = x.1 + y.2 + z.2 := by ac_rfl
    _ = y.1 + z.2 + x.2 := by rw [h]; ac_rfl
    _ = _ := by rw [k]; ac_rfl

def congruence : Setoid Raw :=
  ⟨balanced,fun _ => rfl,fun e => Eq.symm e,fun h k => balanceTrans h k⟩
abbrev S := Quotient congruence
def pair (p : Raw) : S := Quotient.mk congruence p
def net (a b : M) := pair (a,b)
theorem compareNet (a b c d : M) : net a b = net c d ↔ a+d = c+b :=
  ⟨Quotient.exact,fun h => Quotient.sound h⟩

def addPair (x y : Raw) : Raw := (x.1+y.1,x.2+y.2)
def mulPair (x y : Raw) : Raw := (x.1*y.1+x.2*y.2,x.1*y.2+x.2*y.1)
def flip (p : Raw) : Raw := (p.2,p.1)
theorem addRight (z : Raw) {x y : Raw} (e : balanced x y) :
    balanced (addPair z x) (addPair z y) := by
  unfold balanced at *
  simp only [addPair]
  calc
    _ = z.1 + z.2 + (x.1 + y.2) := by ac_rfl
    _ = _ := by rw [e]; ac_rfl
theorem mulRight (z : Raw) {x y : Raw} (e : balanced x y) :
    balanced (mulPair z x) (mulPair z y) := by
  unfold balanced at *
  have a := congrArg (fun t => z.1*t) e
  have b := congrArg (fun t => z.2*t) e
  simp only [prodSum] at a b
  simp only [mulPair]
  calc
    _ = (z.1*x.1 + z.1*y.2) + (z.2*y.1 + z.2*x.2) := by ac_rfl
    _ = _ := by rw [a,← b]; ac_rfl

theorem addPairComm (p q : Raw) : addPair p q = addPair q p :=
  Prod.ext (sumComm _ _) (sumComm _ _)
theorem mulPairComm (p q : Raw) : mulPair p q = mulPair q p := by
  apply Prod.ext <;> simp only [mulPair] <;> ac_rfl
theorem respect {op : Raw → Raw → Raw} (comm : ∀ p q, op p q = op q p)
    (ok : ∀ z, ∀ {x y}, balanced x y → balanced (op z x) (op z y))
    {x y z w : Raw} (u : balanced x y) (v : balanced z w) : pair (op x z) = pair (op y w) := by
  apply Quotient.sound
  apply balanceTrans (y := op y z) _ (ok _ v)
  rw [comm x,comm y]
  exact ok z u

instance : Add S := ⟨Quotient.lift₂ (fun x y => pair (addPair x y))
  (fun _ _ _ _ h k => respect addPairComm addRight h k)⟩
instance : Mul S := ⟨Quotient.lift₂ (fun x y => pair (mulPair x y))
  (fun _ _ _ _ h k => respect mulPairComm mulRight h k)⟩
instance : Neg S := ⟨Quotient.lift (fun x => pair (flip x)) (by
  intro p q h
  apply Quotient.sound
  change p.2 + q.1 = q.2 + p.1
  rw [sumComm p.2,sumComm q.2]
  exact Eq.symm h)⟩
instance : Sub S := ⟨fun x y => x + -y⟩
def inc (X : M) : S := net X 0
instance : OfNat S 0 := ⟨inc 0⟩
instance : OfNat S 1 := ⟨inc 1⟩

theorem addNet (a b c d : M) : net a b + net c d = net (a+c) (b+d) := rfl
theorem mulNet (a b c d : M) :
    net a b * net c d = net (a*c+b*d) (a*d+b*c) := rfl
theorem negNet (a b : M) : -net a b = net b a := rfl
theorem extS (x : S) : ∃ a b, x = net a b := by
  induction x using Quotient.inductionOn with
  | _ p => exact ⟨p.1,p.2,rfl⟩
theorem sameInc (X Y : M) : inc X = inc Y ↔ X = Y := by
  rw [inc,inc,compareNet,sumZero,sumZero]
theorem incSum (X Y : M) : inc X + inc Y = inc (X+Y) := by
  rw [inc,inc,addNet,sumZero]
  rfl
theorem incProd (X Y : M) : inc X * inc Y = inc (X*Y) := by
  rw [inc,inc,mulNet,prodZero,prodZero,prodComm 0 Y,prodZero,sumZero,sumZero]
  rfl
theorem sumNull (x : S) : x+0=x := by
  obtain ⟨a,b,rfl⟩ := extS x
  change net a b + net 0 0 = _
  rw [addNet,sumZero,sumZero]
theorem commS (x y : S) : x+y=y+x := by
  obtain ⟨a,b,rfl⟩ := extS x
  obtain ⟨c,d,rfl⟩ := extS y
  rw [addNet,addNet,sumComm a c,sumComm b d]
theorem commP (x y : S) : x*y=y*x := by
  obtain ⟨a,b,rfl⟩ := extS x
  obtain ⟨c,d,rfl⟩ := extS y
  exact congrArg pair (mulPairComm (a,b) (c,d))
theorem prodNull (x : S) : x*0=0 := by
  obtain ⟨a,b,rfl⟩ := extS x
  change net a b * net 0 0 = net 0 0
  rw [mulNet,prodZero,prodZero,sumZero]
theorem prodUnit (x : S) : x*1=x := by
  obtain ⟨a,b,rfl⟩ := extS x
  change net a b * net 1 0 = _
  rw [mulNet,prodZero,prodZero,prodOne,prodOne,sumZero,sumComm (0 : M),sumZero]
theorem oppositeTwice (x : S) : - -x = x := by
  obtain ⟨a,b,rfl⟩ := extS x
  rfl
theorem cancelS (x : S) : x + -x = 0 := by
  obtain ⟨a,b,rfl⟩ := extS x
  change _ = net 0 0
  rw [negNet,addNet,compareNet,sumZero,sumComm 0,sumZero,sumComm]

theorem assocS (x y z : S) : x+y+z=x+(y+z) := by
  obtain ⟨a,b,rfl⟩ := extS x
  obtain ⟨c,d,rfl⟩ := extS y
  obtain ⟨u,v,rfl⟩ := extS z
  simp only [addNet,sumAssoc]
theorem sumProd (X Y Z : M) : (X+Y)*Z = X*Z + Y*Z := by
  rw [prodComm _ Z,prodSum,prodComm Z X,prodComm Z Y]
theorem assocP (x y z : S) : x*y*z=x*(y*z) := by
  obtain ⟨a,b,rfl⟩ := extS x
  obtain ⟨c,d,rfl⟩ := extS y
  obtain ⟨u,v,rfl⟩ := extS z
  simp only [mulNet,sumProd,prodSum]
  congr 1 <;> ac_rfl
theorem distS (x y z : S) : x*(y+z) = x*y+x*z := by
  obtain ⟨a,b,rfl⟩ := extS x
  obtain ⟨c,d,rfl⟩ := extS y
  obtain ⟨u,v,rfl⟩ := extS z
  simp only [addNet,mulNet,prodSum]
  congr 1 <;> ac_rfl
theorem nontrivial : (1 : S) ≠ 0 := by
  intro h
  have e := (sameInc 1 0).mp h
  obtain ⟨w,l⟩ := (pointOpen unity).1
  obtain ⟨a,rfl⟩ := writePoint w
  exact (show has 0 a from e ▸ (show has 1 a from l))

/-- 两个有上界的开下段取正差。用在较小段之外、在较大段之内的两点，
不要求较小段存在最后一点。 -/
def remainder (X Y : M) (p : Pos) := ∃ a, ¬has Y a ∧ has X (plus a p)

theorem remainderMove (e : r p = r q) (h : remainder X Y q) : remainder X Y p := by
  obtain ⟨a,b,c⟩ := h
  exact ⟨a,b,move (independent (op:=plus) ⟨plusComm,addComparison⟩ (rfl : r a = _) e) c⟩
theorem remainderOpen (h : remainder X Y p) : ∃ q, remainder X Y q ∧ r p ≺ r q := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨d,t,u⟩ := room c
  obtain ⟨e,v⟩ := gap u
  rw [plusAssoc] at v
  exact ⟨plus p e,⟨a,b,move v t⟩,larger p e⟩
theorem remainderLess (e : r p ≺ r q) (h : remainder X Y q) : remainder X Y p := by
  obtain ⟨a,b,c⟩ := h
  refine ⟨a,b,less ?_ c⟩
  rw [plusComm a,plusComm a]
  exact (addComparison p q a).mpr e
theorem remainderIn (h : remainder X Y p) : has X p := by
  obtain ⟨a,_,c⟩ := h
  rw [plusComm] at c
  exact less (larger _ _) c

/-- 把与表示无关的正有理点条件提升为有界开下段。 -/
def assemble (P : Pos → Prop) (down : ∀ {a b}, r a ≺ r b → P b → P a)
    (further : ∀ {a}, P a → ∃ b, P b ∧ r a ≺ r b)
    (bound : ∃ b, ∀ a, P a → r a ≺ r b) : M :=
  ⟨⟨fun x => ∃ a, P a ∧ x = r a,by
    constructor
    · rintro x y e ⟨b,h,rfl⟩
      obtain ⟨a,rfl⟩ := writePoint x
      exact ⟨a,down e h,rfl⟩
    · rintro x ⟨a,h,rfl⟩
      obtain ⟨b,m,k⟩ := further h
      exact ⟨_,⟨b,m,rfl⟩,k⟩⟩,by
    obtain ⟨b,h⟩ := bound
    refine ⟨b,?_⟩
    rintro a ⟨c,t,e⟩
    rw [e]
    exact h c t⟩

def residue (X Y : M) : M := assemble (remainder X Y) remainderLess remainderOpen (by
  obtain ⟨p,h⟩ := X.bound
  exact ⟨p,fun _ k => h _ (remainderIn k)⟩)

theorem residueMem : has (residue X Y) p ↔ remainder X Y p :=
  ⟨fun ⟨_,h,e⟩ => remainderMove e h,fun h => ⟨p,h,rfl⟩⟩

/-- 有上界的段一旦容纳 d，便有一个已在段内的 a 使 a+d 走到段外。 -/
theorem cross (h : has X p) : ∃ a, has X a ∧ ¬has X (plus a p) := by
  apply Classical.byContradiction
  exact fun no => escape p h (fun a ha => Classical.byContradiction fun bad => no ⟨a,ha,bad⟩)

theorem solveDifference (incY : ∀ a, has Y a → has X a) : Y + residue X Y = X := by
  apply equal
  intro a
  constructor
  · intro h
    rcases sumMem.mp h with h|h|⟨u,v,b,c,e⟩
    · exact incY _ h
    · exact remainderIn (residueMem.mp h)
    · obtain ⟨w,n,t⟩ := residueMem.mp c
      exact move e (less ((addComparison _ _ v).mpr (outside b n)) t)
  · intro h
    by_cases mem : has Y a
    · exact left mem
    obtain ⟨b,m,l⟩ := room h
    obtain ⟨d,g⟩ := gap l
    by_cases hd : has Y d
    · obtain ⟨u,hu,out⟩ := cross hd
      obtain ⟨v,f⟩ := gap (outside hu mem)
      have t : r (plus (plus u d) v) = r b := by
        rw [plusAssoc,plusComm d v,← plusAssoc]
        exact (independent (op:=plus) ⟨plusComm,addComparison⟩ f (rfl : r d = _)).trans g
      exact move f.symm (sumIn hu (residueMem.mpr ⟨_,out,move t m⟩))
    · rw [plusComm] at g
      exact right (residueMem.mpr ⟨d,hd,move g m⟩)

theorem signCases (x : S) : ∃ X, x = inc X ∨ x = -inc X := by
  obtain ⟨a,b,rfl⟩ := extS x
  rcases compareSegments pointSerial a.down.property b.down.property with l|l
  · refine ⟨residue b a,Or.inr ?_⟩
    rw [inc,negNet,compareNet,solveDifference (fun _ h => l _ h),sumComm 0,sumZero]
  · refine ⟨residue a b,Or.inl ?_⟩
    rw [inc,compareNet,sumZero,sumComm _ b,solveDifference (fun _ h => l _ h)]

theorem inhabited (h : X ≠ 0) : ∃ p, has X p := by
  apply Classical.byContradiction
  intro no
  exact h (equal fun p => ⟨fun t => False.elim (no ⟨p,t⟩),fun t => False.elim t⟩)

def inverseEntry (X : M) (p : Pos) :=
  ∃ a, ¬has X a ∧ r (times p a) ≺ r onePos

theorem inverseLess (e : r p ≺ r q) (h : inverseEntry X q) : inverseEntry X p := by
  obtain ⟨a,b,c⟩ := h
  exact ⟨a,b,pointSerial.trans ((productComparison p q a).mpr e) c⟩

theorem reciprocalTest (a p : Pos) :
    r (times p a) ≺ r onePos ↔ r p ≺ r (over onePos a) := by
  rw [← productComparison p _ a,cancelOver]

theorem inverseOpen (h : inverseEntry X p) : ∃ q, inverseEntry X q ∧ r p ≺ r q := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨t,m,n⟩ := pointDense ((reciprocalTest a p).mp c)
  obtain ⟨q,rfl⟩ := writePoint t
  exact ⟨q,⟨a,b,(reciprocalTest _ _).mpr n⟩,m⟩

def inverse (X : M) (nz : X ≠ 0) : M :=
  assemble (inverseEntry X) inverseLess inverseOpen (by
    obtain ⟨u,m⟩ := inhabited nz
    refine ⟨over onePos u,?_⟩
    rintro p ⟨a,b,c⟩
    rw [← reciprocalTest,timesComm]
    rw [timesComm] at c
    exact pointSerial.trans ((productComparison u a p).mpr (outside m b)) c)

theorem inverseMem (nz : X ≠ 0) : has (inverse X nz) p ↔ inverseEntry X p := by
  refine ⟨?_,fun h => ⟨p,h,rfl⟩⟩
  rintro ⟨q,⟨a,b,c⟩,e⟩
  refine ⟨a,b,?_⟩
  rw [independent (op:=times) ⟨timesComm,productComparison⟩ e (rfl : r a = _)]
  exact c

/-- 若 z<1，便能找段内点 x 和段外点 a 满足 a z<x。先取 b 在段内，
选 d>0 使 (b+d)z<b。此不等式对更大的点也成立。若从每个较大点
加 d 都不出段，就同有界性抵触。 -/
theorem bracketAt (nz : X ≠ 0) (small : r p ≺ r onePos) :
    ∃ x a, has X x ∧ ¬has X a ∧ r (times a p) ≺ r x := by
  obtain ⟨b,hb⟩ := inhabited nz
  have shrink (u) : r (times u p) ≺ r u := by
    have h := (productComparison _ _ u).mpr small
    rw [timesComm p,timesComm onePos,timesOne] at h
    exact h
  have room' : r b ≺ r (over b p) := by
    rw [← productComparison _ _ p,cancelOver]
    exact shrink b
  obtain ⟨u,bu,up⟩ := pointDense room'
  obtain ⟨v,rfl⟩ := writePoint u
  obtain ⟨d,bd⟩ := gap bu
  have step : r (times (plus b d) p) ≺ r b := by
    rw [← cancelOver b p,productComparison,bd]
    exact up
  have grow (x) (l : r b ≺ r x) : r (times (plus x d) p) ≺ r x := by
    obtain ⟨w,e⟩ := gap l
    have plusEq := independent (op:=plus) ⟨plusComm,addComparison⟩ e (rfl : r d = _)
    rw [plusAssoc,plusComm w d,← plusAssoc] at plusEq
    have timesEq := independent (op:=times) ⟨timesComm,productComparison⟩ plusEq (rfl : r p = _)
    rw [← timesEq,← e,timesComm _ p,← distribute,timesComm p,timesComm p]
    exact both (op:=plus) ⟨plusComm,addComparison⟩ step (shrink _)
  apply Classical.byContradiction
  intro no
  have more (a) (m : has X a) : has X (plus a d) := by
    obtain ⟨x,t,l,k⟩ := common hb m
    have y : has X (plus x d) := Classical.byContradiction
      (fun out => no ⟨x,_,t,out,grow _ l⟩)
    exact less ((addComparison a x d).mpr k) y
  have greater := more b hb
  rw [plusComm] at greater
  exact escape d (less (larger d b) greater) more

theorem reciprocal (nz : X ≠ 0) : X * inverse X nz = 1 := by
  apply equal
  intro p
  constructor
  · intro h
    obtain ⟨x,y,m,n,e⟩ := prodMem.mp h
    obtain ⟨a,b,c⟩ := (inverseMem nz).mp n
    change r p ≺ r onePos
    rw [e]
    rw [timesComm] at c
    exact pointSerial.trans ((productComparison x a y).mpr (outside m b)) c
  · intro h
    obtain ⟨x,a,m,n,k⟩ := bracketAt nz (p:=p) h
    have g : r (times (over p x) a) ≺ r onePos := by
      rw [← productComparison _ _ x,timesAssoc,timesComm a x,← timesAssoc]
      have e := independent (op:=times) ⟨timesComm,productComparison⟩
        (cancelOver p x) (rfl : r a = _)
      rw [e,timesComm p a,timesComm onePos,timesOne]
      exact k
    have e := cancelOver p x
    rw [timesComm] at e
    exact move e.symm (prodIn m ((inverseMem nz).mpr ⟨a,n,g⟩))

theorem twoNeg (x y : S) : (-x)*(-y) = x*y := by
  obtain ⟨a,b,rfl⟩ := extS x
  obtain ⟨c,d,rfl⟩ := extS y
  rw [negNet,negNet,mulNet,mulNet,sumComm (b*d),sumComm (b*c)]
theorem negLeft (x y : S) : (-x)*y = -(x*y) := by
  obtain ⟨a,b,rfl⟩ := extS x
  obtain ⟨c,d,rfl⟩ := extS y
  rw [negNet,mulNet,mulNet,negNet,sumComm (b*c),sumComm (b*d)]
theorem fieldInverse {x : S} (nz : x ≠ 0) : ∃ y : S, x*y=1 := by
  obtain ⟨X,rfl|rfl⟩ := signCases x
  · have d : X ≠ 0 := fun e => nz (congrArg inc e)
    exact ⟨inc (inverse X d),(incProd _ _).trans (congrArg inc (reciprocal d))⟩
  · have d : X ≠ 0 := by rintro rfl; exact nz rfl
    exact ⟨-inc (inverse X d),(twoNeg _ _).trans
      ((incProd _ _).trans (congrArg inc (reciprocal d)))⟩

theorem cancelP {x y z : S} (nz : x ≠ 0) (e : x*y=x*z) : y=z := by
  obtain ⟨u,g⟩ := fieldInverse nz
  have a := congrArg (fun t => t*u) e
  change x*y*u=x*z*u at a
  rw [commP x y,commP x z,assocP,assocP,g,prodUnit,prodUnit] at a
  exact a

theorem uniqueDivision (b c : S) (nz : b ≠ 0) :
    ∃ y, b*y=c ∧ ∀ z, b*z=c → z=y := by
  obtain ⟨u,h⟩ := fieldInverse nz
  have v : b*(u*c)=c := by rw [← assocP,h,commP,prodUnit]
  exact ⟨_,v,fun _ e => cancelP nz (e.trans v.symm)⟩

theorem squareNonnegative (x : S) : ∃ X, x*x = inc X := by
  obtain ⟨X,rfl|rfl⟩ := signCases x
  · exact ⟨_,incProd _ _⟩
  · exact ⟨_,(twoNeg _ _).trans (incProd _ _)⟩
theorem positiveSum {A B : M} (e : inc A + inc B = 0) : A = 0 ∧ B = 0 := by
  have u : A+B = 0 := (sameInc _ 0).mp ((incSum _ _).symm.trans e)
  refine ⟨equal fun _ => ⟨fun h => u ▸ left h,fun h => False.elim h⟩,
    equal fun _ => ⟨fun h => u ▸ right h,fun h => False.elim h⟩⟩

theorem sumSquares (x y : S) : x*x+y*y=0 ↔ x=0 ∧ y=0 := by
  constructor
  · intro e
    obtain ⟨A,a⟩ := squareNonnegative x
    obtain ⟨B,b⟩ := squareNonnegative y
    rw [a,b] at e
    obtain ⟨rfl,rfl⟩ := positiveSum e
    have z (t : S) (h : t*t=0) : t=0 := by
      by_cases k : t=0
      · exact k
      · exact cancelP k (h.trans (prodNull t).symm)
    exact ⟨z x a,z y b⟩
  · rintro ⟨rfl,rfl⟩
    rw [prodNull,sumNull]

def rules : ScalarRules S :=
  ⟨0,1,(· + ·),(· - ·),(· * ·),sumNull 0,sumNull,prodNull,
    fun x => (commP _ _).trans (prodNull x),prodUnit 1⟩

abbrev Complex := S × S
def real (x : S) : Complex := realCopy rules x
def imag (x : S) : Complex := imagCopy rules x

theorem complexTest : pairProduct rules (imag 1) (imag 1) = real (-1) ∧
    (∀ x y, real x = real y ↔ x = y) ∧
    (∀ x y, pairSum rules (real x) (real y) = real (x+y)) ∧
    ∀ x y, pairProduct rules (real x) (real y) = real (x*y) := by
  have n (x : S) : (0:S) - x = -x := (commS 0 _).trans (sumNull _)
  exact ⟨(imaginarySquare rules).trans (congrArg real (n _)),fun x y => (realEmbedding rules x y).1,
    fun x y => (realEmbedding rules x y).2.1,fun x y => (realEmbedding rules x y).2.2⟩

theorem invertComplex (z : Complex) (h : z ≠ real 0) :
    ∃ w, pairProduct rules z w = real 1 := by
  obtain ⟨x,y⟩ := z
  have nz : x*x+y*y ≠ 0 := fun e => h (Prod.ext ((sumSquares _ _).mp e).1 ((sumSquares _ _).mp e).2)
  obtain ⟨u,hu⟩ := fieldInverse nz
  refine ⟨(x*u,-(y*u)),?_⟩
  change (x*(x*u) + -(y*(-(y*u))),x*(-(y*u))+(x*u)*y) = ((1:S),(0:S))
  rw [commP y (-(y*u)),negLeft,oppositeTwice,commP (y*u) y,← assocP,← assocP]
  rw [commP x (-(y*u)),negLeft,commP (y*u) x,← assocP x y,assocP x u,commP u y,assocP x y]
  apply Prod.ext
  · change x*x*u+y*y*u=1
    rw [commP _ u,commP _ u,← distS,commP,hu]
  · change -(x*(y*u)) + x*(y*u) = 0
    rw [commS,cancelS]

/- 用前文已有的非负分数名。非零时沿用其开下段，零时用空段。 -/
open NewNumbers
def magnitude (p : Pair) : M := ⟨toCut p,by
  unfold toCut
  split
  · exact ⟨_,fun _ h => h⟩
  · exact ⟨onePos,fun _ h => False.elim h⟩⟩
theorem downEq (X Y : M) : X=Y ↔ X.down=Y.down :=
  ⟨congrArg Magnitude.down,fun e => equal fun a => by unfold has; rw [e]⟩
theorem magnitudeEq (p q : Pair) :
    magnitude p = magnitude q ↔ p.1 * den q = q.1 * den p :=
  (downEq _ _).trans ((cutIdentity _ _).trans (sameImage _ _))
theorem magnitudeZero {p : Pair} (h : p.1=0) : magnitude p = 0 := by
  rw [downEq]
  change toCut p = emptyCut
  simp [toCut,h]
def positive (p : Pair) (h : 0 < p.1) : Pos := ⟨p.1,den p,h,Nat.succ_pos _⟩
theorem magnitudePos {p : Pair} (h : 0 < p.1) : magnitude p = below (positive p h) := by
  rw [downEq]
  exact dif_pos h
theorem sameBelow {p q : Pos} (e : p.m=q.m) (f : p.n=q.n) : below p = below q :=
  congrArg below (posExt e f)

theorem addChange (p q : Pair) : magnitude (add p q) = magnitude p + magnitude q := by
  by_cases h : 0 < p.1
  · by_cases k : 0 < q.1
    · have n : 0 < (add p q).1 := Nat.add_pos_left (Nat.mul_pos h (Nat.succ_pos _)) _
      rw [magnitudePos n,magnitudePos h,magnitudePos k,rationalSum]
      exact sameBelow rfl (denominator p q).1
    · have e : q.1=0 := by omega
      rw [magnitudeZero e,sumZero,magnitudeEq,(denominator p q).1]
      simp only [add,e,Nat.zero_mul,Nat.add_zero]
      ac_rfl
  · have e : p.1=0 := by omega
    rw [magnitudeZero e,sumComm,sumZero,magnitudeEq,(denominator p q).1]
    simp only [add,e,Nat.zero_mul,Nat.zero_add]
    ac_rfl
theorem mulChange (p q : Pair) : magnitude (mul p q) = magnitude p * magnitude q := by
  by_cases h : 0 < p.1
  · by_cases k : 0 < q.1
    · have n : 0 < (mul p q).1 := Nat.mul_pos h k
      rw [magnitudePos n,magnitudePos h,magnitudePos k,rationalProduct]
      exact sameBelow rfl (denominator p q).2
    · have e : q.1=0 := by omega
      rw [magnitudeZero e,prodZero]
      exact magnitudeZero (by simp [mul,e])
  · have e : p.1=0 := by omega
    rw [magnitudeZero e,prodComm,prodZero]
    exact magnitudeZero (by simp [mul,e])

def whole (n : Nat) := magnitude (n,0)
def integer (p : Pair) := net (whole p.1) (whole p.2)
def fractionValue (p : Pair) := inc (magnitude p)
theorem wholeEq (m n : Nat) : whole m = whole n ↔ m=n := by
  simp [whole,magnitudeEq,den]
theorem wholePlus (m n : Nat) : whole m+whole n = whole (m+n) := by
  unfold whole
  rw [← addChange]
  simp [add,den]
theorem wholeTimes (m n : Nat) : whole m*whole n = whole (m*n) := by
  unfold whole
  rw [← mulChange]
  simp [mul,den]
theorem wholeNull : whole 0 = 0 := magnitudeZero rfl
theorem wholeUnit : whole 1 = 1 := magnitudePos (show 0 < ((1,0) : Pair).1 from Nat.zero_lt_one)

def crossProduct (p q : Pair) : Pair := (p.1*q.1+p.2*q.2,p.1*q.2+p.2*q.1)
theorem oldIntegers (p q : Pair) :
    (integer p = integer q ↔ sameDiff p q) ∧
    integer p + integer q = integer (addDiff p q) ∧
    integer p * integer q = integer (crossProduct p q) := by
  simp only [integer,addDiff,crossProduct,sameDiff,addNet,mulNet,compareNet,
    wholeTimes,wholePlus,wholeEq]
  simp

theorem oldFractions (p q : Pair) :
    (fractionValue p = fractionValue q ↔ image p = image q) ∧
    fractionValue p + fractionValue q = fractionValue (add p q) ∧
    fractionValue p * fractionValue q = fractionValue (mul p q) := by
  simp only [fractionValue,sameInc,magnitudeEq,sameImage,incSum,incProd,addChange,mulChange]
  simp

theorem divideFractions (p : Pair) :
    inc (whole (den p)) ≠ 0 ∧
    ∀ y : S, inc (whole (den p))*y = inc (whole p.1) ↔ y = fractionValue p := by
  have d : inc (whole (den p)) ≠ 0 := by
    intro e
    have eq := (sameInc _ _).mp (e.trans (congrArg inc wholeNull.symm))
    exact Nat.succ_ne_zero _ ((wholeEq _ _).mp eq)
  have ok : inc (whole (den p))*fractionValue p = inc (whole p.1) := by
    rw [fractionValue,incProd,sameInc,whole,whole,← mulChange,magnitudeEq,(denominator _ _).2]
    simp [mul,show den (p.1,0) = 1 from rfl,show den (den p,0) = 1 from rfl,Nat.mul_comm]
  exact ⟨d,fun _ => ⟨fun e => cancelP d (e.trans ok.symm),fun e => e.symm ▸ ok⟩⟩

theorem integerFraction (p q : Pair) :
    integer p = fractionValue q ↔ q.1 + p.2*den q = p.1*den q := by
  rw [integer,fractionValue,inc,compareNet,sumZero,whole,whole,← addChange,
    magnitudeEq,(denominator q (p.2,0)).1]
  simp only [add,show den (p.1,0) = 1 from rfl,show den (p.2,0) = 1 from rfl,Nat.mul_one]
  exact eq_comm

def root : M := ⟨rootCut,twoPos,by
  intro b k
  have d : ¬lower (r twoPos) := upperTest.mpr (by decide)
  have n : r b ≠ r twoPos := fun e => d (e ▸ (show lower (r b) from k))
  exact (pointSerial.connected _ _ n).resolve_right (fun f => d (squareCut.1.1 _ _ f k))⟩
theorem rootValue :
    inc root * inc root = inc (whole 2) ∧
    (∀ p, inc root ≠ fractionValue p ∧ inc root ≠ -fractionValue p) := by
  constructor
  · rw [incProd,sameInc,downEq]
    exact Subtype.eq irrationalWitness.2
  · intro p
    have nonrat (q) : root ≠ magnitude q :=
      fun e => irrationalWitness.1 q (congrArg Magnitude.down e)
    refine ⟨fun e => nonrat p ((sameInc _ _).mp e),?_⟩
    intro e
    have z := positiveSum (A:=root) (B:=magnitude p)
      (by rw [e,commS]; exact cancelS _)
    exact nonrat (0,0) (z.1.trans wholeNull.symm)

/-- 各种名字连同它们组成的式子。比较时先只在有界下段上计算。
一对差表示两个坐标。右坐标为零的旧名与一般复数名仍可彼此比较。 -/
inductive Name where
  | old (n : Nat)
  | difference (p : Pair)
  | ratio (p : Pair)
  | signed (a b : M)
  | coordinates (a b c d : M)
  | add (x y : Name)
  | minus (x : Name)
  | multiply (x y : Name)

abbrev Chart := Raw × Raw
def axis (p : Raw) : Chart := (p,(0,0))
def chart : Name → Chart
  | .old n => axis (whole n,0)
  | .difference p => axis (whole p.1,whole p.2)
  | .ratio p => axis (magnitude p,0)
  | .signed a b => axis (a,b)
  | .coordinates a b c d => ((a,b),(c,d))
  | .add x y =>
    (addPair (chart x).1 (chart y).1,addPair (chart x).2 (chart y).2)
  | .minus x => (flip (chart x).1,flip (chart x).2)
  | .multiply x y =>
    (addPair (mulPair (chart x).1 (chart y).1) (flip (mulPair (chart x).2 (chart y).2)),
     addPair (mulPair (chart x).1 (chart y).2) (mulPair (chart y).1 (chart x).2))

def denote (x : Name) : Complex := (pair (chart x).1,pair (chart x).2)
def test (x y : Name) := balanced (chart x).1 (chart y).1 ∧ balanced (chart x).2 (chart y).2

theorem reading (x y : Name) : test x y ↔ denote x = denote y :=
  ⟨fun h => Prod.ext (Quotient.sound h.1) (Quotient.sound h.2),fun e =>
    ⟨Quotient.exact (congrArg Prod.fst e),Quotient.exact (congrArg Prod.snd e)⟩⟩

theorem calculations (x y : Name) :
    denote (.add x y) = pairSum rules (denote x) (denote y) ∧
    denote (.minus x) = (-(denote x).1,-(denote x).2) ∧
    denote (.multiply x y) = pairProduct rules (denote x) (denote y) :=
  ⟨rfl,rfl,rfl⟩

theorem replaceNames {x y u v} (h : test x u) (k : test y v) :
    test (.add x y) (.add u v) ∧ test (.minus x) (.minus u) ∧
    test (.multiply x y) (.multiply u v) := by
  simp only [reading] at *
  rw [(calculations x y).1,(calculations u v).1,(calculations x y).2.1,
    (calculations u v).2.1,(calculations x y).2.2,(calculations u v).2.2,h,k]
  exact ⟨rfl,rfl,rfl⟩

theorem overlap (a b c d : M) (p q : Pair) :
    (test (.coordinates a b c d) (.signed a b) ↔ c=d) ∧
    (test (.difference p) (.ratio q) ↔ q.1 + p.2*den q = p.1*den q) ∧
    test (.multiply (.signed root 0) (.signed root 0)) (.old 2) ∧
    (∀ n, test (.old n) (.difference (n,0)) ∧ test (.old n) (.ratio (n,0))) := by
  refine ⟨?_,?_,?_,?_⟩
  · change (a+b=a+b ∧ c+0=0+d) ↔ _
    rw [sumZero,sumComm 0,sumZero]
    exact ⟨And.right,fun e => ⟨rfl,e⟩⟩
  · rw [reading]
    change real (integer p) = real (fractionValue q) ↔ _
    rw [complexTest.2.1,integerFraction]
  · rw [reading,(calculations _ _).2.2]
    change pairProduct rules (real (inc root)) (real (inc root)) = real (inc (whole 2))
    rw [complexTest.2.2.2,rootValue.1]
  · intro n
    simp only [reading]
    change real (inc (whole n)) = real (net (whole n) (whole 0)) ∧
      real (inc (whole n)) = real (inc (whole n))
    rw [wholeNull]
    exact ⟨rfl,rfl⟩

/-- §§68、104。兑现外延规定，并核验每个有符号坐标对都能由名字给出。 -/
theorem extents :
    Context.presents test (Context.extent test) ∧ ∀ z : Complex, ∃ x, denote x = z := by
  refine ⟨(Context.directionTest test).mpr (Context.necessary reading),?_⟩
  rintro ⟨x,y⟩
  obtain ⟨a,b,rfl⟩ := extS x
  obtain ⟨c,d,rfl⟩ := extS y
  exact ⟨.coordinates a b c d,rfl⟩

/- 旧对象的类型在此明确指定，一支为原有的自然数，一支为保留不作数的对象。
另把尚未如此区分的任意旧名字交给一个固定解释。 -/
variable {B O : Type}
abbrev Old (B : Type) := Sum Nat B
def oldValue : Old B → Sum Complex B
  | .inl n => .inl (denote (.old n))
  | .inr b => .inr b
theorem oldFaithful (x y : Old B) : oldValue x = oldValue y ↔ x=y := by
  cases x <;> cases y
  · rename_i n m
    rw [oldValue,oldValue,Sum.inl.injEq,Sum.inl.injEq]
    change real (inc (whole n)) = real (inc (whole m)) ↔ _
    rw [complexTest.2.1,sameInc,wholeEq]
  · simp [oldValue]
  · simp [oldValue]
  · simp [oldValue]

def mixed (old : O → Old B) : Sum O Name → Sum O Name → Prop
  | .inl u,.inl v => old u = old v
  | .inl u,.inr y => match old u with
    | .inl n => test (.old n) y
    | .inr _ => False
  | .inr x,.inl v => match old v with
    | .inl n => test x (.old n)
    | .inr _ => False
  | .inr x,.inr y => test x y

def combine (old : O → Old B) : Sum O Name → Sum Complex B
  | .inl u => oldValue (old u)
  | .inr y => .inl (denote y)

theorem mixedExact (old : O → Old B) : Context.presents (mixed old) (combine old) := by
  rintro (u|x) (v|y)
  · exact (oldFaithful _ _).symm
  · simp only [mixed,combine]
    cases old u with
    | inl n => exact (reading _ _).trans ⟨congrArg Sum.inl,Sum.inl.inj⟩
    | inr b => exact ⟨False.elim,fun h => nomatch h⟩
  · simp only [mixed,combine]
    cases old v with
    | inl n => exact (reading _ _).trans ⟨congrArg Sum.inl,Sum.inl.inj⟩
    | inr b => exact ⟨False.elim,fun h => nomatch h⟩
  · exact (reading _ _).trans ⟨congrArg Sum.inl,Sum.inl.inj⟩

theorem keepNames (old : O → Old B) :
    ∃ d : Sum O Name → Sum (Old B) (Sum O Name → Prop),
      Context.presents (mixed old) d ∧ ∀ u, d (.inl u) = .inl (old u) :=
  (mixedTest old _).mpr ⟨Context.necessary (mixedExact old),fun _ _ => Iff.rfl⟩

/-- 取共同域中的任意解释，在假言判断任一位置也可按上述检验换名。
倘若外加旧名没有事先同自然数和非数对象分清，这一构造不替人决定如何分。 -/
theorem inEverySentence (old : O → Old B) {x y : Sum O Name} :
    mixed old x y ↔ ∀ p : Context.Sentence (Option (Sum O Name)) O,
      Context.truth (fun z => combine old (z.getD x)) (oldValue ∘ old) p ↔
      Context.truth (fun z => combine old (z.getD y)) (oldValue ∘ old) p :=
  Context.replaceEverywhere (mixedExact old) (oldValue ∘ old) x y

end PhilosophyLean.Frege.Book.Signed

namespace PhilosophyLean.Frege.Book.Signed
open PhilosophyLean.Russell.Book PhilosophyLean.Russell.Book.Expansion

/-- 把有符号量的大小还原为可加一个非负段。只在此证明这个序下的完备性。
不把无界并所对应的额外末点当成普通实数。 -/
def le (x y : S) := ∃ X : M, x + inc X = y
variable {x y z : S} {U V : M}
theorem addCancel (x : S) (e : x+y=x+z) : y=z := by
  have h := congrArg (fun u => -x + u) e
  change -x+(x+y) = -x+(x+z) at h
  rwa [← assocS,← assocS,commS (-x) x,cancelS,commS 0 y,commS 0 z,sumNull,sumNull] at h

theorem shift (a x y : S) : le (a+x) (a+y) ↔ le x y := by
  constructor
  · rintro ⟨v,e⟩
    rw [assocS] at e
    exact ⟨v,addCancel _ e⟩
  · rintro ⟨v,e⟩
    exact ⟨v,(assocS _ _ _).trans (congrArg (fun t => a+t) e)⟩
theorem selfLe (x : S) : le x x := ⟨0,sumNull x⟩
theorem chain (e : le x y) (f : le y z) : le x z := by
  obtain ⟨a,rfl⟩ := e
  obtain ⟨b,rfl⟩ := f
  exact ⟨a+b,by rw [← incSum,assocS]⟩
theorem antisymm (e : le x y) (f : le y x) : x=y := by
  obtain ⟨a,rfl⟩ := e
  obtain ⟨b,e⟩ := f
  rw [assocS] at e
  have h := positiveSum (addCancel _ (e.trans (sumNull x).symm))
  rw [h.1]
  exact (sumNull _).symm

theorem comparable (x y : S) : le x y ∨ le y x := by
  obtain ⟨a,h|h⟩ := signCases (-x+y)
  · exact Or.inl ⟨a,by rw [← h,← assocS,cancelS,commS,sumNull]⟩
  · right
    refine ⟨a,?_⟩
    apply addCancel (-x)
    rw [← assocS,h,commS (-inc a),cancelS,commS,cancelS]

theorem multPositive (p : le 0 x) (q : le 0 y) : le 0 (x*y) := by
  obtain ⟨a,rfl⟩ := p
  obtain ⟨b,rfl⟩ := q
  refine ⟨a*b,?_⟩
  rw [commS 0,commS 0,commS 0,sumNull,sumNull,sumNull,incProd]

theorem asInclusion : le (inc U) (inc V) ↔ ∀ a, has U a → has V a := by
  constructor
  · rintro ⟨w,e⟩ a h
    rw [incSum,sameInc] at e
    exact e ▸ left h
  · intro h
    exact ⟨residue V U,(incSum _ _).trans (congrArg inc (solveDifference h))⟩

/-- 每个有界非负族的并段仍有同一个上界，且为上确界。 -/
theorem boundedUnion (P : M → Prop) (u : M) (bound : ∀ X, P X → le (inc X) (inc u)) :
    ∃ L : M, (∀ X, P X → le (inc X) (inc L)) ∧
      ∀ Y : M, (∀ X, P X → le (inc X) (inc Y)) → le (inc L) (inc Y) := by
  let T := fun X : Cut lt => ∃ a : M, P a ∧ X=a.down
  have sup (a) (h : (cutUnion T).val (atRatio a)) : has u a := by
    obtain ⟨_,⟨X,t,rfl⟩,b⟩ := h
    exact asInclusion.mp (bound X t) a b
  obtain ⟨p,hp⟩ := u.bound
  let L : M := ⟨cutUnion T,p,fun a h => hp a (sup a h)⟩
  refine ⟨L,fun X hx => asInclusion.mpr (fun a h => ⟨X.down,⟨X,hx,rfl⟩,h⟩),
    fun Y h => asInclusion.mpr ?_⟩
  intro a k
  obtain ⟨_,⟨X,t,rfl⟩,b⟩ := k
  exact asInclusion.mp (h X t) a b

/-- 从非空族中取一项作原点。较低者不影响上确界，其余各项都有非负差。
平移回来以后，以任意别的上界也能减去同一个原点来验证最小性。 -/
theorem complete (P : S → Prop) (nonempty : ∃ x, P x) (bounded : ∃ b, ∀ x, P x → le x b) :
    ∃ s, (∀ x, P x → le x s) ∧ ∀ t, (∀ x, P x → le x t) → le s t := by
  obtain ⟨a,pa⟩ := nonempty
  obtain ⟨b,hb⟩ := bounded
  obtain ⟨u,eu⟩ := hb a pa
  let T := fun X => P (a+inc X)
  have limit (X) (h : T X) : le (inc X) (inc u) :=
    (shift _ _ _).mp (eu.symm ▸ hb _ h)
  obtain ⟨L,up,least⟩ := boundedUnion T u limit
  refine ⟨a+inc L,?_,?_⟩
  · intro x px
    rcases comparable a x with k|k
    · obtain ⟨m,rfl⟩ := k
      exact (shift _ _ _).mpr (up m px)
    · exact chain k ⟨L,rfl⟩
  · intro t h
    obtain ⟨v,rfl⟩ := h a pa
    exact (shift _ _ _).mpr (least v (fun X hx => (shift _ _ _).mp (h _ hx)))

end PhilosophyLean.Frege.Book.Signed

namespace PhilosophyLean.Russell.Book.Oscillation
open PhilosophyLean.Russell.Book.Kinds PhilosophyLean.Russell.Book.Expansion
open PhilosophyLean.Russell.Book.Likeness
universe u v w
variable {A : Type u} {B : Type v} {I : Type w}
variable {Q : A → A → Prop} {P : B → B → Prop}
variable {a y x : A} {b c z : B} {f : A → B}

/- XI 12–19、24–28。Q 排变元，P 排值。按第24段，起点 y 计入，a 不计。
   在 a 之前总能再插入一点时，改取开区间不影响“终于”的真假。
   反转 Q 换趋近方向，反转 P 换所检验的值界。 -/
def Weak (Q : A → A → Prop) (x y : A) := Q x y ∨ x = y
def Tail (Q : A → A → Prop) (a y x : A) := Weak Q y x ∧ Q x a
def Finally (Q : A → A → Prop) (a : A) (H : A → Prop) :=
  ∃ y, Q y a ∧ ∀ x, Tail Q a y x → H x
def Approached (Q : A → A → Prop) (a : A) := ∀ y, Q y a → ∃ x, Q y x ∧ Q x a
def Interior (P : B → B → Prop) (b : B) := (∃ l, P l b) ∧ ∃ r, P b r
def Side (Q : A → A → Prop) (P : B → B → Prop) (f : A → B) (a : A) (b : B) :=
  (∀ l, P l b → Finally Q a (fun x => P l (f x))) ∧
  (∀ r, P b r → Finally Q a (fun x => P (f x) r))
def Both (Q : A → A → Prop) (P : B → B → Prop) (f : A → B) (a : A) (b : B) :=
  Side Q P f a b ∧ Side (rev Q) P f a b

theorem weakOr (q : Serial Q) (x y : A) : Weak Q x y ∨ Q y x := by
  by_cases e : x = y
  · exact Or.inl (Or.inr e)
  exact (q.connected x y e).imp Or.inl id

theorem weakNot (q : Serial Q) (h : Weak Q x y) : ¬ Q y x := by
  rcases h with h|rfl
  · exact q.asymmetric _ _ h
  · exact q.diverse _

theorem beforeWeak (q : Serial Q) {t : A} (h : Q t x) (k : Weak Q x y) : Q t y := by
  rcases k with k|rfl
  · exact q.trans h k
  · exact h

theorem weakBefore (q : Serial Q) {t : A} (h : Weak Q t x) (k : Q x y) : Q t y := by
  rcases h with h|rfl
  · exact q.trans h k
  · exact k

theorem tailStart (h : Q y a) : Tail Q a y y := ⟨Or.inr rfl,h⟩

theorem combine (q : Serial Q) {H K : A → Prop} (h : Finally Q a H) (k : Finally Q a K) :
    Finally Q a (fun x => H x ∧ K x) := by
  obtain ⟨u,hu,i⟩ := h
  obtain ⟨v,hv,j⟩ := k
  rcases weakOr q u v with (uv|rfl)|vu
  · exact ⟨v,hv,fun t e => ⟨i t ⟨Or.inl (beforeWeak q uv e.1),e.2⟩,j t e⟩⟩
  · exact ⟨u,hu,fun t e => ⟨i t e,j t e⟩⟩
  · exact ⟨u,hu,fun t e => ⟨i t e,j t ⟨Or.inl (beforeWeak q vu e.1),e.2⟩⟩⟩

theorem openTail (q : Serial Q) (d : Approached Q a) (H : A → Prop) :
    Finally Q a H ↔ ∃ y, Q y a ∧ ∀ x, Interval Q y a x → H x := by
  constructor
  · rintro ⟨u,h,i⟩
    exact ⟨u,h,fun t e => i t ⟨Or.inl e.1,e.2⟩⟩
  · rintro ⟨u,h,i⟩
    obtain ⟨v,uv,va⟩ := d u h
    exact ⟨v,va,fun t e => i t ⟨beforeWeak q uv e.1,e.2⟩⟩

/- XI 11、20、22、25–28、32。四个条件独立取起点，并到同一区间时
   要用变元的序。反向由开区间得到半开区间，需要能在 a 两边逼近。 -/
theorem intervalFromFour (q : Serial Q) (h : Both Q P f a (f a)) :
    ContinuousAt Q P f a := by
  intro l r bc
  obtain ⟨u,ua,i⟩ := combine q (h.1.1 l bc.1) (h.1.2 r bc.2)
  obtain ⟨v,av,j⟩ := combine (afterReversal q) (h.2.1 l bc.1) (h.2.2 r bc.2)
  refine ⟨u,v,⟨ua,av⟩,?_⟩
  intro t e
  rcases weakOr q t a with (ta|rfl)|at'
  · exact i t ⟨Or.inl e.1,ta⟩
  · exact bc
  · exact j t ⟨Or.inl e.2,at'⟩

theorem fourFromInterval (q : Serial Q) (d : Approached Q a) (e : Approached (rev Q) a)
    (p : Interior P (f a)) (h : ContinuousAt Q P f a) : Both Q P f a (f a) := by
  obtain ⟨⟨l,lb⟩,r,br⟩ := p
  have k (s t) (sb : P s (f a)) (bt : P (f a) t) :
      Finally Q a (fun x => Interval P s t (f x)) ∧
      Finally (rev Q) a (fun x => Interval P s t (f x)) := by
    obtain ⟨u,v,⟨ua,av⟩,i⟩ := h s t ⟨sb,bt⟩
    exact ⟨(openTail q d _).mpr ⟨u,ua,fun x hx => i x ⟨hx.1,q.trans hx.2 av⟩⟩,
      (openTail (afterReversal q) e _).mpr ⟨v,av,fun x hx => i x ⟨q.trans ua hx.2,hx.1⟩⟩⟩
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

theorem intervalTest (q : Serial Q) (d : Approached Q a) (e : Approached (rev Q) a)
    (p : Interior P (f a)) : ContinuousAt Q P f a ↔ Both Q P f a (f a) :=
  ⟨fourFromInterval q d e p,intervalFromFour q⟩

/- XI 6–10。电子转写第8段记号冲突。1920 年印本第 109–110 页为先 σ 后 ε，再遍取 δ。
   两条互含由邻域基提供，允许两个序使用不同的半径类型。 -/
structure Basis (Q : A → A → Prop) (N : I → A → A → Prop) : Prop where
  inside : ∀ x i, ∃ l r, Interval Q l r x ∧ ∀ t, Interval Q l r t → N i x t
  fits : ∀ l r x, Interval Q l r x → ∃ i, ∀ t, N i x t → Interval Q l r t

theorem prescribedTolerance {J : Type} {N : I → A → A → Prop} {M : J → B → B → Prop}
    (i : Basis Q N) (j : Basis P M) :
    ContinuousAt Q P f a ↔ ∀ σ, ∃ ε, ∀ t, N ε a t → M σ (f a) (f t) := by
  constructor
  · intro h σ
    obtain ⟨l,r,e,g⟩ := j.inside (f a) σ
    obtain ⟨u,v,s,k⟩ := h l r e
    obtain ⟨ε,p⟩ := i.fits u v a s
    exact ⟨ε,fun t n => g _ (k _ (p t n))⟩
  · intro h l r e
    obtain ⟨σ,p⟩ := j.fits l r _ e
    obtain ⟨ε,k⟩ := h σ
    obtain ⟨u,v,s,g⟩ := i.inside a ε
    exact ⟨u,v,s,fun t n => p _ (k _ (g t n))⟩

/- XI 13–20。最终段收 z，条件是每条尾段里有值至少为 z。
   最终上段反转值序。两次出现可用不同的变元。 -/
def Ultimate (Q : A → A → Prop) (P : B → B → Prop) (f : A → B) (a : A) (z : B) :=
  ∀ y, Q y a → ∃ x, Tail Q a y x ∧ Weak P z (f x)
def Swing (Q : A → A → Prop) (P : B → B → Prop) (f : A → B) (a : A) (z : B) :=
  Ultimate Q P f a z ∧ Ultimate Q (rev P) f a z

theorem outsideSection (p : Serial P) :
    ¬ Ultimate Q P f a z ↔ Finally Q a (fun x => P (f x) z) := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro k
    apply h
    intro y ya
    apply Classical.byContradiction
    intro g
    exact k ⟨y,ya,fun x t => (weakOr p z (f x)).resolve_left (fun e => g ⟨x,t,e⟩)⟩
  · rintro ⟨y,ya,k⟩ h
    obtain ⟨x,t,g⟩ := h y ya
    exact weakNot p g (k x t)

theorem sectionCovers (q : Serial Q) (p : Serial P) (f : A → B) (a : A) (z : B) :
    Ultimate Q P f a z ∨ Ultimate Q (rev P) f a z := by
  by_cases l : Ultimate Q P f a z
  · exact Or.inl l
  right
  apply Classical.byContradiction
  intro u
  obtain ⟨y,ya,k⟩ := combine q ((outsideSection p).mp l) ((outsideSection (afterReversal p)).mp u)
  exact p.asymmetric _ _ (k y (tailStart ya)).1 (k y (tailStart ya)).2

theorem sectionDown (p : Serial P) (h : Ultimate Q P f a b) (e : P z b) :
    Ultimate Q P f a z := by
  intro y ya
  obtain ⟨x,t,k⟩ := h y ya
  exact ⟨x,t,Or.inl (beforeWeak p e k)⟩

theorem sideBoundary (q : Serial Q) (p : Serial P) (d : Infinite.Dense P)
    (h : Side Q P f a b) : Boundary P (Ultimate Q P f a) b := by
  intro z
  constructor
  · intro zb
    obtain ⟨c,zc,cb⟩ := d zb
    refine ⟨c,(sectionCovers q p f a c).resolve_right ?_,zc⟩
    exact (outsideSection (afterReversal p)).mpr (h.1 c cb)
  · rintro ⟨c,k,zc⟩
    rcases weakOr p c b with cb|bc
    · exact beforeWeak p zc cb
    · exact False.elim (((outsideSection p).mpr (h.2 c bc)) k)

theorem reverseDense (d : Infinite.Dense P) : Infinite.Dense (rev P) := by
  intro x y e
  obtain ⟨z,i,j⟩ := d e
  exact ⟨z,j,i⟩

theorem beyondBoundary (p : Serial P) (h : Boundary P (Ultimate Q P f a) b) (e : P b c) :
    Finally Q a (fun x => P (f x) c) :=
  (outsideSection p).mp (fun g => p.diverse b ((h b).mpr ⟨c,g,e⟩))

def TwoEdges (Q : A → A → Prop) (P : B → B → Prop) (f : A → B) (a : A) (b : B) :=
  Boundary P (Ultimate Q P f a) b ∧ Boundary (rev P) (Ultimate Q (rev P) f a) b

theorem sameEdges (q : Serial Q) (p : Serial P) (d : Infinite.Dense P) :
    Side Q P f a b ↔ TwoEdges Q P f a b :=
  ⟨fun h => ⟨sideBoundary q p d h,sideBoundary q (afterReversal p) (reverseDense d) ⟨h.2,h.1⟩⟩,
   fun h => ⟨fun _ e => beyondBoundary (afterReversal p) h.2 e,fun _ e => beyondBoundary p h.1 e⟩⟩

theorem sideUnique (q : Serial Q) (p : Serial P) (d : Infinite.Dense P)
    (h : Side Q P f a b) (k : Side Q P f a c) : b = c :=
  boundaryUnique p (sideBoundary q p d h) (sideBoundary q p d k)

theorem fourEdges (q : Serial Q) (p : Serial P) (d : Infinite.Dense P)
    (l : Approached Q a) (r : Approached (rev Q) a) (i : Interior P (f a)) :
    ContinuousAt Q P f a ↔ TwoEdges Q P f a (f a) ∧ TwoEdges (rev Q) P f a (f a) := by
  rw [intervalTest q l r i]
  exact and_congr (sameEdges q p d) (sameEdges (afterReversal q) p d)

/- XI 20。最终振幅至多一项是必要条件。一项时可直接从该项推出极限。
   空时先取得一个界。为此只要求局部有界，并用值序中有上界非空类的完备性。 -/
def AtMostOne (D : B → Prop) := ∀ x y, D x → D y → x = y
def BoundedHere (Q : A → A → Prop) (P : B → B → Prop) (f : A → B) (a : A) :=
  ∃ l r, Finally Q a (fun x => Weak P l (f x) ∧ Weak P (f x) r)
def BoundedComplete (P : B → B → Prop) :=
  ∀ D : B → Prop, (∃ x, D x) → (∃ r, ∀ x, D x → Weak P x r) → ∃ b, Boundary P D b

theorem swingAtLimit (p : Serial P) (h : Side Q P f a b) (k : Swing Q P f a z) : z = b := by
  apply Classical.byContradiction
  intro ne
  rcases p.connected z b ne with zb|bz
  · exact ((outsideSection (afterReversal p)).mpr (h.1 z zb)) k.2
  · exact ((outsideSection p).mpr (h.2 z bz)) k.1

theorem twoValuesPrevent (p : Serial P) (h : Side Q P f a b) : AtMostOne (Swing Q P f a) :=
  fun _ _ i j => (swingAtLimit p h i).trans (swingAtLimit p h j).symm

theorem soleValue (p : Serial P) (one : AtMostOne (Swing Q P f a)) (k : Swing Q P f a b) :
    Side Q P f a b := by
  constructor
  · intro l lb
    apply (outsideSection (afterReversal p)).mp
    intro v
    exact p.diverse _ ((one l b ⟨sectionDown p k.1 lb,v⟩ k) ▸ lb)
  · intro r br
    apply (outsideSection p).mp
    intro u
    exact p.diverse _ ((one b r k ⟨u,sectionDown (afterReversal p) k.2 br⟩) ▸ br)

theorem sideFromEdge (p : Serial P) (one : AtMostOne (Swing Q P f a))
    (h : Boundary P (Ultimate Q P f a) b) : Side Q P f a b := by
  refine ⟨?_,fun _ e => beyondBoundary p h e⟩
  intro l lb
  obtain ⟨t,u,lt'⟩ := (h l).mp lb
  apply (outsideSection (afterReversal p)).mp
  intro v
  have eq := one l t ⟨sectionDown p u lt',v⟩ ⟨u,sectionDown (afterReversal p) v lt'⟩
  exact p.diverse t (eq ▸ lt')

theorem edgeExists (q : Serial Q) (p : Serial P) (comp : BoundedComplete P)
    (k : BoundedHere Q P f a) : ∃ b, Boundary P (Ultimate Q P f a) b := by
  obtain ⟨l,r,y,ya,j⟩ := k
  apply comp
  · refine ⟨l,?_⟩
    apply Classical.byContradiction
    intro n
    obtain ⟨x,xa,g⟩ := combine q (show Finally Q a (fun t => Weak P l (f t)) from
      ⟨y,ya,fun t e => (j t e).1⟩) ((outsideSection p).mp n)
    exact weakNot p (g x (tailStart xa)).1 (g x (tailStart xa)).2
  · refine ⟨r,?_⟩
    intro z h
    obtain ⟨t,e,k⟩ := h y ya
    exact (weakOr p z r).resolve_right (fun rz => weakNot p (j t e).2 (beforeWeak p rz k))

theorem boundedSide (q : Serial Q) (i : Interior P b) (h : Side Q P f a b) :
    BoundedHere Q P f a := by
  obtain ⟨⟨l,lb⟩,r,br⟩ := i
  obtain ⟨y,ya,k⟩ := combine q (h.1 _ lb) (h.2 _ br)
  exact ⟨l,r,y,ya,fun t e => ⟨Or.inl (k t e).1,Or.inl (k t e).2⟩⟩

theorem swingTest (q : Serial Q) (p : Serial P) (comp : BoundedComplete P)
    (i : ∀ t, Interior P t) :
    (∃ b, Side Q P f a b) ↔ BoundedHere Q P f a ∧ AtMostOne (Swing Q P f a) := by
  constructor
  · rintro ⟨b,h⟩
    exact ⟨boundedSide q (i b) h,twoValuesPrevent p h⟩
  · rintro ⟨k,one⟩
    obtain ⟨b,h⟩ := edgeExists q p comp k
    exact ⟨b,sideFromEdge p one h⟩

/- XI 21。E i 表示差额小于第 i 个允差。三条性质各自陈述允差和
   值序的关系，不假定任何函数收敛。第三条防止函数值逃到无穷远。 -/
structure Tolerances (P : B → B → Prop) (E : I → B → B → Prop) : Prop where
  small : ∀ i b, ∃ l r, Interval P l r b ∧
    ∀ x y, Interval P l r x → Interval P l r y → E i x y
  separate : ∀ l r, P l r → ∃ i, ∀ x y, Weak P x l → Weak P r y → ¬ E i x y
  bounded : ∃ i, ∀ x, ∃ l r, ∀ y, E i x y → Weak P l y ∧ Weak P y r

def Cauchy (Q : A → A → Prop) (E : I → B → B → Prop) (f : A → B) (a : A) :=
  ∀ i, ∃ y, Q y a ∧ ∀ t u, Tail Q a y t → Tail Q a y u → E i (f t) (f u)

theorem pairsNear (q : Serial Q) {E : I → B → B → Prop} (e : Tolerances P E)
    (h : Side Q P f a b) : Cauchy Q E f a := by
  intro i
  obtain ⟨l,r,j,k⟩ := e.small i b
  obtain ⟨y,ya,t⟩ := combine q (h.1 l j.1) (h.2 r j.2)
  exact ⟨y,ya,fun x z u v => k _ _ (t x u) (t z v)⟩

theorem pairBound {E : I → B → B → Prop} (e : Tolerances P E) (h : Cauchy Q E f a) :
    BoundedHere Q P f a := by
  obtain ⟨i,k⟩ := e.bounded
  obtain ⟨y,ya,t⟩ := h i
  obtain ⟨l,r,j⟩ := k (f y)
  exact ⟨l,r,y,ya,fun x u => j _ (t y x (tailStart ya) u)⟩

theorem narrowSwing (p : Serial P) {E : I → B → B → Prop} (e : Tolerances P E)
    (h : Cauchy Q E f a) : AtMostOne (Swing Q P f a) := by
  have g (l r) (k : Swing Q P f a l) (j : Swing Q P f a r) (lr : P l r) : False := by
    obtain ⟨i,v⟩ := e.separate l r lr
    obtain ⟨y,ya,t⟩ := h i
    obtain ⟨x,u,m⟩ := k.2 y ya
    obtain ⟨z,w,n⟩ := j.1 y ya
    exact v _ _ (m.imp id Eq.symm) n (t x z u w)
  intro l r k j
  exact Classical.byContradiction fun ne => (p.connected l r ne).elim (g l r k j) (g r l j k)

theorem cauchyTest (q : Serial Q) (p : Serial P) (comp : BoundedComplete P)
    {E : I → B → B → Prop} (e : Tolerances P E) :
    Cauchy Q E f a ↔ ∃ b, Side Q P f a b := by
  constructor
  · intro h
    obtain ⟨b,k⟩ := edgeExists q p comp (pairBound e h)
    exact ⟨b,sideFromEdge p (narrowSwing p e h) k⟩
  · exact fun ⟨_,h⟩ => pairsNear q e h

/- XI 4、5、15–19。交替达到两个端值，就能算出最终振幅所含的全部项。
   对正弦，须另证相位和有界性。式中没有预设任何最终段或极限。 -/
def Returns (Q : A → A → Prop) (f : A → B) (a : A) (b : B) :=
  ∀ y, Q y a → ∃ x, Tail Q a y x ∧ f x = b

theorem extremumSection (p : Serial P) (has : ∃ y, Q y a)
    (cap : ∀ x, Q x a → Weak P (f x) b) (often : Returns Q f a b) :
    Ultimate Q P f a z ↔ Weak P z b := by
  constructor
  · intro u
    obtain ⟨y,ya⟩ := has
    obtain ⟨x,t,k⟩ := u y ya
    exact (weakOr p _ _).resolve_right (fun bz => weakNot p (cap x t.2) (beforeWeak p bz k))
  · intro h y ya
    obtain ⟨x,t,k⟩ := often y ya
    exact ⟨x,t,k.symm ▸ h⟩

theorem fullSwing (p : Serial P) (has : ∃ y, Q y a)
    (range : ∀ x, Q x a → Weak P b (f x) ∧ Weak P (f x) c)
    (low : Returns Q f a b) (high : Returns Q f a c) (z : B) :
    Swing Q P f a z ↔ Weak P b z ∧ Weak P z c := by
  have h := extremumSection (z:=z) p has (fun x e => (range x e).2) high
  have k := extremumSection (z:=z) (afterReversal p) has
    (fun x e => ((range x e).1).imp id Eq.symm) low
  exact ⟨fun t => ⟨(k.mp t.2).imp id Eq.symm,h.mp t.1⟩,
    fun t => ⟨h.mpr t.2,k.mpr (t.1.imp id Eq.symm)⟩⟩

theorem alternatingPeaks (p : Serial P) (has : ∃ y, Q y a) (bc : P b c)
    (range : ∀ x, Q x a → Weak P b (f x) ∧ Weak P (f x) c)
    (u : Nat → A) (near : ∀ y, Q y a → ∃ n, ∀ m, n ≤ m → Tail Q a y (u m))
    (phases : ∀ n, f (u (2*n)) = b ∧ f (u (2*n+1)) = c) :
    (∀ z, Swing Q P f a z ↔ Weak P b z ∧ Weak P z c) ∧ ¬ ∃ z, Side Q P f a z := by
  have l : Returns Q f a b := by
    intro y ya
    obtain ⟨n,k⟩ := near y ya
    exact ⟨_,k (2*n) (by omega),(phases n).1⟩
  have r : Returns Q f a c := by
    intro y ya
    obtain ⟨n,k⟩ := near y ya
    exact ⟨_,k (2*n+1) (by omega),(phases n).2⟩
  have s := fullSwing p has range l r
  refine ⟨s,?_⟩
  rintro ⟨z,h⟩
  have e : b = c := twoValuesPrevent p h _ _ ((s b).mpr ⟨Or.inr rfl,Or.inl bc⟩)
    ((s c).mpr ⟨Or.inl bc,Or.inr rfl⟩)
  exact p.diverse c (e ▸ bc)

/- 第20段。“空”兼容恒等函数的通常左极限，也兼容无界上升。
   下面第二例在任一没有末项的值序后面添一点 a，以前每一点仍取它自身为值。 -/
theorem emptyAtIdentity (q : Serial Q) (d : Approached Q a) (h : ∃ y, Q y a) :
    Side Q Q id a a ∧ ∀ z, ¬ Swing Q Q id a z := by
  have e : Side Q Q id a a := by
    constructor
    · intro l la
      obtain ⟨x,lx,xa⟩ := d _ la
      exact ⟨x,xa,fun _ t => beforeWeak q lx t.1⟩
    · intro r ar
      obtain ⟨x,xa⟩ := h
      exact ⟨x,xa,fun _ t => q.trans t.2 ar⟩
  refine ⟨e,?_⟩
  intro z k
  obtain rfl := swingAtLimit q e k
  obtain ⟨x,xa⟩ := h
  obtain ⟨_,t,g⟩ := k.1 x xa
  exact weakNot q g t.2

def beyond (P : B → B → Prop) := join True P Infinite.single
def climbs (b : B) : Sum B Unit → B
  | .inl t => t
  | .inr _ => b

theorem emptyWithoutLimit (p : Serial P) (openRight : ∀ z, ∃ t, P z t) (b : B) :
    Serial (beyond P) ∧ Approached (beyond P) (.inr ()) ∧
    (∀ z, ¬ Swing (beyond P) P (climbs b) (.inr ()) z) ∧
    ¬ ∃ z, Side (beyond P) P (climbs b) (.inr ()) z := by
  have big : ∀ r, Finally (beyond P) (.inr ()) (fun x => P r (climbs b x)) := by
    intro r
    obtain ⟨t,rt⟩ := openRight r
    refine ⟨.inl t,True.intro,?_⟩
    rintro (x|x) ⟨k,h⟩
    · exact beforeWeak p rt (k.imp id Sum.inl.inj)
    · exact False.elim h
  have s : Serial (beyond P) :=
    orderedSum p ⟨fun _ => id,fun h _ => False.elim h,fun _ _ e => False.elim (e rfl)⟩
  refine ⟨s,?_,fun z k => ((outsideSection (afterReversal p)).mpr (big z)) k.2,?_⟩
  · rintro (t|t) h
    · obtain ⟨r,tr⟩ := openRight t
      exact ⟨.inl r,tr,True.intro⟩
    · exact False.elim h
  · rintro ⟨z,h⟩
    obtain ⟨r,zr⟩ := openRight z
    obtain ⟨x,xa,t⟩ := combine s (big r) (h.2 _ zr)
    exact p.asymmetric _ _ (t x (tailStart xa)).1 (t x (tailStart xa)).2

theorem fixedValue (h : ∃ y, Q y a) (b : B) : Side Q P (fun _ => b) a b := by
  obtain ⟨y,ya⟩ := h
  exact ⟨fun _ e => ⟨y,ya,fun _ _ => e⟩,fun _ e => ⟨y,ya,fun _ _ => e⟩⟩

theorem constantSwing (p : Serial P) (h : ∃ y, Q y a) (b z : B) :
    Swing Q P (fun _ => b) a z ↔ z = b := by
  refine ⟨swingAtLimit p (fixedValue h b),?_⟩
  rintro rfl
  exact ⟨fun y ya => ⟨y,tailStart ya,Or.inr rfl⟩,fun y ya => ⟨y,tailStart ya,Or.inr rfl⟩⟩

/- XI 4、21、29。只依赖相应开侧上的值，故改动 a 处不改变左右极限。 -/
theorem sameOnSide {g : A → B} (eq : ∀ x, Q x a → f x = g x) (h : Side Q P f a b) :
    Side Q P g a b := by
  constructor
  · intro l lb
    obtain ⟨y,ya,k⟩ := h.1 l lb
    exact ⟨y,ya,fun t e => (congrArg (P l) (eq t e.2)).mp (k t e)⟩
  · intro r br
    obtain ⟨y,ya,k⟩ := h.2 r br
    exact ⟨y,ya,fun t e => (congrArg (fun u => P u r) (eq t e.2)).mp (k t e)⟩

theorem jumps (q : Serial Q) (p : Serial P) (d : Infinite.Dense P)
    (i : Interior Q a) (l : Approached Q a) (r : Approached (rev Q) a)
    (bc : P b c) (j : Interior P c) :
    (∃ g : A → B, Side Q P g a b ∧ Side (rev Q) P g a c ∧ ¬ ContinuousAt Q P g a) ∧
    (∃ g : A → B, Both Q P g a b ∧ g a = c ∧ ¬ ContinuousAt Q P g a) := by
  letI := Classical.propDecidable
  have impossible (g : A → B) (h : Side Q P g a b) (e : g a = c) : ¬ ContinuousAt Q P g a := by
    intro k
    have t := (fourFromInterval q l r (e.symm ▸ j) k).1
    exact p.diverse _ (((sideUnique q p d h t).trans e) ▸ bc)
  constructor
  · let g := fun x => if Q x a then b else c
    have h : Side Q P g a b := sameOnSide (fun _ e => (if_pos e).symm) (fixedValue i.1 b)
    exact ⟨g,h,sameOnSide (fun _ e => (if_neg (q.asymmetric _ _ e)).symm) (fixedValue i.2 c),
      impossible g h (if_neg (q.diverse a))⟩
  · let g := fun x => if x = a then c else b
    have h : Side Q P g a b :=
      sameOnSide (fun x e => (if_neg (show x ≠ a from fun z => q.diverse a (z ▸ e))).symm) (fixedValue i.1 b)
    exact ⟨g,⟨h,sameOnSide (fun x e => (if_neg (show x ≠ a from fun z => q.diverse a (z ▸ e))).symm)
      (fixedValue i.2 b)⟩,if_pos rfl,impossible g h (if_pos rfl)⟩

/- XI 29–32。值在前，变元在后。若某一时刻并无任何值，
   “全区间有相应的值”与“只检查已有值的时刻”是不同要求。 -/
def GraphAt (Q : A → A → Prop) (P : B → B → Prop) (R : B → A → Prop) (a : A) (b : B) :=
  R b a ∧ ∀ l r, Interval P l r b → ∃ u v, Interval Q u v a ∧
    ∀ t, Interval Q u v t → ∃ z, R z t ∧ Interval P l r z

theorem graphTest {R : B → A → Prop} (uniq : OneMany R) (total : ∀ x, R (f x) x) :
    GraphAt Q P R a (f a) ↔ ContinuousAt Q P f a := by
  constructor
  · intro h l r e
    obtain ⟨u,v,s,k⟩ := h.2 _ _ e
    refine ⟨u,v,s,?_⟩
    intro t ht
    obtain ⟨z,g,i⟩ := k _ ht
    exact (uniq g (total t)) ▸ i
  · refine fun h => ⟨total a,?_⟩
    intro l r e
    obtain ⟨u,v,s,k⟩ := h _ _ e
    exact ⟨u,v,s,fun t ht => ⟨_,total t,k _ ht⟩⟩

/-- XI, pp. 113–115. Russell compares the position approached from below with the position at
the instant of the command. Here the path has a value at that instant. Its left limit is a
premise. The proof requires neither a constant earlier position nor a right limit. -/
theorem positionAtTheInstant :
    ∀ (A : Type u) (B : Type v) (Q : A → A → Prop) (P : B → B → Prop) (f : A → B) (a : A) (b : B),
      (Serial Q) → (Serial P) → (Approached Q a) → (Interior P ((f a))) → (Side Q P f a b) → b ≠
      (f a) → ¬ContinuousAt Q P f a := by
  intro A B Q P f a b q p near inside h ne cont
  obtain ⟨⟨l,lb⟩,r,br⟩ := inside
  have stays (s t) (ls : P s (f a)) (rt : P (f a) t) :
      Finally Q a (fun x => Interval P s t (f x)) := by
    obtain ⟨u,v,⟨ua,av⟩,i⟩ := cont s t ⟨ls,rt⟩
    exact (openTail q near _).mpr ⟨u,ua,fun x hx => i x ⟨hx.1,q.trans hx.2 av⟩⟩
  have atValue : Side Q P f a (f a) := by
    constructor
    · intro s ls
      obtain ⟨u,ua,i⟩ := stays s r ls br
      exact ⟨u,ua,fun x hx => (i x hx).1⟩
    · intro t rt
      obtain ⟨u,ua,i⟩ := stays l t lb rt
      exact ⟨u,ua,fun x hx => (i x hx).2⟩
  have apart (s t) (x : Side Q P f a s) (y : Side Q P f a t) (st : P s t) : False := by
    obtain ⟨u,ua,i⟩ := combine q (x.2 t st) (y.1 s st)
    obtain ⟨ut,su⟩ := i u (tailStart ua)
    obtain ⟨v,va,j⟩ := combine q (x.2 _ su) (y.1 _ ut)
    obtain ⟨vu,uv⟩ := j v (tailStart va)
    exact p.diverse _ (p.trans vu uv)
  exact (p.connected _ _ ne).elim (apart _ _ h atValue) (apart _ _ atValue h)

/- 第32段括注若照录为 xPx，严格序上每个区间都空。
   修作 xPz 后，开区间和第35段半开尾段在离散点仍有区别。 -/
theorem literalInterval (p : Serial P) (x y : B) : ¬ ∃ z, P x x ∧ P z y :=
  fun ⟨_,h,_⟩ => p.diverse x h

theorem isolatedArgument :
    ContinuousAt usual usual id 1 ∧ ¬ Both usual usual id 1 1 := by
  refine ⟨fun l r h => ⟨l,r,h,fun _ e => e⟩,?_⟩
  intro k
  obtain ⟨x,h,g⟩ := k.1.1 0 (Nat.lt_succ_self 0)
  have t : 0 < x := g x (tailStart h)
  change x < 1 at h
  omega

/- 第33段 up to and including y 的前缀读法，与第13段和第35段的
   [y,a) 在恒等函数上可分。 -/
def PrefixSection (Q : A → A → Prop) (P : B → B → Prop) (f : A → B) (a : A) (z : B) :=
  ∀ y, Q y a → ∃ x, Weak Q x y ∧ Weak P z (f x)

theorem prefixConflict (q : Serial Q) (za : Q x a) (h : ∃ t, Q t x) :
    Ultimate Q Q id a x ∧ ¬ PrefixSection Q Q id a x := by
  constructor
  · intro y ya
    rcases weakOr q y x with k|k
    · exact ⟨x,⟨k,za⟩,Or.inr rfl⟩
    · exact ⟨y,tailStart ya,Or.inl k⟩
  · obtain ⟨t,tx⟩ := h
    intro bad
    obtain ⟨z,k,j⟩ := bad t (q.trans tx za)
    exact weakNot q j (weakBefore q k tx)

/- 第24、35段的全尾与到 a 为止的局部尾。按第24段将二元关系读为 Q，
   α 保留为值类。下例中全尾终于进入 a 以后的类，左趋近从未进入。 -/
def EventuallyIn (Q : A → A → Prop) (f : A → B) (D : B → Prop) :=
  ∃ y, ∀ t, Weak Q y t → D (f t)

theorem globalVersusLocal (q : Serial Q) (a : A) :
    EventuallyIn Q id (Weak Q a) ∧ ¬ Finally Q a (fun t => Weak Q a (id t)) :=
  ⟨⟨a,fun _ h => h⟩,fun ⟨_,ya,k⟩ => weakNot q (k _ (tailStart ya)) ya⟩

/- 第37段若用 b 本身的严格后项，第25段允许的常值函数就遭排斥。 -/
theorem literalSuccessors (p : Serial P) (i : Interior Q a) (lb : P c b) :
    ContinuousAt Q P (fun _ => b) a ∧
    ¬ (∀ z, P z b → Finally Q a (fun _ => P b b)) := by
  obtain ⟨⟨l,la⟩,r,ar⟩ := i
  refine ⟨fun _ _ e => ⟨l,r,⟨la,ar⟩,fun _ _ => e⟩,?_⟩
  intro h
  obtain ⟨y,ya,k⟩ := h c lb
  exact p.diverse b (k y (tailStart ya))

/- 回看旧有 correlatorContinuous。严格保序加满射已足够。
   不要求满射，有保持连续的嵌入，也有跳跃的嵌入。 -/
theorem increasingOnto (q : Serial Q) (p : Serial P)
    (inc : ∀ x y, Q x y → P (f x) (f y)) (onto : ∀ y, ∃ x, f x = y) :
    ∀ a, ContinuousAt Q P f a := by
  have inj : Infinite.Inj f := by
    intro x y e
    apply Classical.byContradiction
    intro ne
    rcases q.connected x y ne with t|t
    · exact p.diverse _ (e ▸ inc _ _ t)
    · exact p.diverse _ (e ▸ inc _ _ t)
  have refl (x y) (h : P (f x) (f y)) : Q x y := by
    by_cases e : x = y
    · exact False.elim (p.diverse _ (e ▸ h))
    exact (q.connected x y e).resolve_right (fun t => p.asymmetric _ _ h (inc _ _ t))
  exact correlatorContinuous ⟨f,fun e => inj e,onto,fun x y => ⟨inc x y,refl x y⟩⟩

theorem unbrokenEmbedding (h : ∀ t, ∃ u, Q t u) (a : A) :
    (∀ t, ContinuousAt Q (join True Q Q) Sum.inl t) ∧
    ¬ (∀ z : Sum A A, ∃ t, Sum.inl t = z) := by
  constructor
  · rintro t (l|l) (r|r) e
    · exact ⟨l,r,e,fun _ k => k⟩
    · obtain ⟨s,ts⟩ := h t
      exact ⟨l,s,⟨e.1,ts⟩,fun _ k => ⟨k.1,True.intro⟩⟩
    · exact False.elim e.1
    · exact False.elim e.1
  · intro onto
    obtain ⟨t,k⟩ := onto (.inr a)
    cases k

theorem brokenEmbedding (q : Serial Q) (i : Interior Q a) (d : Approached Q a) :
    ∃ g : A → Sum A A, (∀ x y, Q x y ↔ join True Q Q (g x) (g y)) ∧
      ¬ ContinuousAt Q (join True Q Q) g a := by
  letI := Classical.propDecidable
  let g : A → Sum A A := fun t => if Q t a then .inl t else .inr t
  refine ⟨g,?_,?_⟩
  · intro x y
    by_cases l : Q x a <;> by_cases r : Q y a <;> simp only [g,l,r,if_true,if_false,join]
    · exact ⟨fun _ => True.intro,fun _ =>
        (q.connected x y (fun e => r (e ▸ l))).resolve_right (fun yx => r (q.trans yx l))⟩
    · exact ⟨fun xy => l (q.trans xy r),False.elim⟩
  · intro h
    obtain ⟨r,ar⟩ := i.2
    have b : Interval (join True Q Q) (.inl a) (.inr r) (g a) := by
      rw [show g a = .inr a from if_neg (q.diverse _)]
      exact ⟨True.intro,ar⟩
    obtain ⟨u,v,e,k⟩ := h _ _ b
    obtain ⟨x,ux,xa⟩ := d u e.1
    have t := (k x ⟨ux,q.trans xa e.2⟩).1
    rw [show g x = .inl x from if_pos xa] at t
    exact q.asymmetric _ _ xa t

/- 第39段。第七章的比均由两个正整数给出。每次二分仍得一比，
   同时没有一个正比能留在所有这些长度之下。 -/
def halfAt (n : Nat) := atRatio ⟨1,2^n,by decide,Nat.two_pow_pos _⟩

theorem finiteHalves :
    halfAt 0 = unity ∧ (∀ n, lt (halfAt (n+1)) (halfAt n)) ∧
    (∀ r, ∃ n, lt (halfAt n) r) ∧ ¬ ∃ r, ∀ n, Weak lt r (halfAt n) := by
  have below (r : Point) : ∃ n, lt (halfAt n) r := by
    obtain ⟨p,rfl⟩ := writePoint r
    refine ⟨p.n,pointLt.mpr ?_⟩
    change 1*p.n < p.m*2^p.n
    exact Nat.lt_of_lt_of_le (by simpa using Infinite.powersGrow p.n)
      (Nat.le_mul_of_pos_left _ p.pm)
  refine ⟨rfl,?_,below,?_⟩
  · intro n
    apply pointLt.mpr
    change 1*2^n < 1*2^(n+1)
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos n
    omega
  · rintro ⟨r,k⟩
    obtain ⟨n,e⟩ := below r
    exact weakNot pointSerial (k n) e

/- XI 4、22。把“多得多”按势的严格不等式检验。选第七章分割中
   两个有理端点之间的开区间作无端点的连续统。先在一般序上作证明。 -/
def Everywhere (Q : A → A → Prop) (f : A → A) := ∀ t, ContinuousAt Q Q f t
abbrev Good (Q : A → A → Prop) := Subtype (Everywhere Q)
abbrev Bad (Q : A → A → Prop) := Subtype (fun f => ¬ Everywhere Q f)
def Samples (Q : A → A → Prop) (s : Nat → A) := ∀ x y, Q x y → ∃ n, Q x (s n) ∧ Q (s n) y

theorem sampleDetermines (q : Serial Q) (i : ∀ x, Interior Q x)
    {s : Nat → A} (d : Samples Q s) {g h : A → A} (u : Everywhere Q g)
    (v : Everywhere Q h) (e : ∀ n, g (s n) = h (s n)) : g = h := by
  have sep (x : A) (g h : A → A) (u : Everywhere Q g) (v : Everywhere Q h)
      (e : ∀ n, g (s n) = h (s n)) (lt' : Q (g x) (h x)) : False := by
    obtain ⟨m,l,r⟩ := d _ _ lt'
    obtain ⟨a,ag⟩ := (i (g x)).1
    obtain ⟨b,hb⟩ := (i (h x)).2
    obtain ⟨u₁,u₂,w,k⟩ := u x a _ ⟨ag,l⟩
    obtain ⟨v₁,v₂,t,j⟩ := v x _ b ⟨r,hb⟩
    have a' : ∃ n, Q u₁ (s n) ∧ Q v₁ (s n) ∧ Q (s n) x := by
      rcases weakOr q u₁ v₁ with c|c
      · obtain ⟨n,p,hx⟩ := d _ _ t.1
        exact ⟨n,weakBefore q c p,p,hx⟩
      · obtain ⟨n,p,hx⟩ := d _ _ w.1
        exact ⟨n,p,q.trans c p,hx⟩
    obtain ⟨n,z,y,nx⟩ := a'
    have p := (k _ ⟨z,q.trans nx w.2⟩).2
    rw [e n] at p
    exact q.asymmetric _ _ p (j _ ⟨y,q.trans nx t.2⟩).1
  funext x
  exact Classical.byContradiction fun ne => (q.connected _ _ ne).elim (sep x g h u v e)
    (sep x h g v u (fun n => (e n).symm))

theorem packSequence (bits : Infinite.Same (Nat → Prop) A) :
    ∃ pack : (Nat → A) → A, Infinite.Inj pack := by
  have revBits := Infinite.Same.reverse bits
  obtain ⟨write,j,_⟩ := bits
  obtain ⟨read,k,_⟩ := revBits
  obtain ⟨pair,_,onto⟩ := Infinite.Same.reverse Infinite.countPairs
  refine ⟨fun f => write (fun n => read (f (pair n).1) (pair n).2),?_⟩
  intro f g h
  have t := j h
  funext n
  apply k
  funext m
  obtain ⟨l,e⟩ := onto (n,m)
  have z := congrFun t l
  rw [e] at z
  exact z

theorem continuousSize (q : Serial Q) (i : ∀ x, Interior Q x)
    {s : Nat → A} (d : Samples Q s) (bits : Infinite.Same (Nat → Prop) A) :
    Infinite.Same A (Good Q) := by
  obtain ⟨pack,k⟩ := packSequence bits
  have h (x : A) : Everywhere Q (fun _ => x) := by
    intro a l r e
    obtain ⟨⟨u,ua⟩,v,av⟩ := i a
    exact ⟨u,v,⟨ua,av⟩,fun _ _ => e⟩
  refine Infinite.twoInjections (f:=fun x => (⟨fun _ => x,h x⟩ : Good Q))
    (g:=fun f => pack (fun n => f.val (s n))) ?_ ?_
  · intro x y e
    exact congrArg (fun f : Good Q => f.val (s 0)) e
  · intro x y e
    exact Subtype.eq (sampleDetermines q i d x.property y.property (congrFun (k e)))

theorem discontinuousCoding (q : Serial Q) (i : ∀ x, Interior Q x)
    (d : Infinite.Dense Q) (place : A → A) (inj : Infinite.Inj place) (right : ∀ x, Q a (place x)) :
    ∃ code : (A → Prop) → Bad Q, Infinite.Inj code := by
  letI := Classical.propDecidable
  obtain ⟨l,la⟩ := (i a).1
  obtain ⟨r,ar⟩ := (i a).2
  let flag := fun (U : A → Prop) x => x = a ∨ ∃ t, place t = x ∧ U t
  let g := fun (U : A → Prop) x => if flag U x then a else l
  have bad (U) : ¬ Everywhere Q (g U) := by
    intro h
    have ga : g U a = a := if_pos (Or.inl rfl)
    obtain ⟨u,v,s,t⟩ := h a l r (ga.symm ▸ (show Interval Q l r a from ⟨la,ar⟩))
    obtain ⟨x,ux,xa⟩ := d s.1
    have n : ¬ flag U x := by
      rintro (rfl|⟨z,rfl,_⟩)
      · exact q.diverse _ xa
      · exact q.asymmetric _ _ xa (right z)
    have gx : g U x = l := if_neg n
    have k := (t x ⟨ux,q.trans xa s.2⟩).1
    exact q.diverse _ (gx ▸ k)
  have read (U : A → Prop) (x : A) : g U (place x) = a ↔ U x := by
    constructor
    · intro e
      by_cases f : flag U (place x)
      · rcases f with h|⟨t,h,v⟩
        · exact False.elim (q.diverse _ (h ▸ right x))
        · exact inj h ▸ v
      · have h : g U (place x) = l := if_neg f
        exact False.elim (q.diverse _ ((h.symm.trans e) ▸ la))
    · exact fun t => if_pos (Or.inr ⟨x,rfl,t⟩)
  refine ⟨fun U => ⟨g U,bad U⟩,?_⟩
  intro U V e
  have eq : g U = g V := congrArg Subtype.val e
  funext x
  exact propext ((read U x).symm.trans (eq.symm ▸ read V x))

theorem discontinuousSize (q : Serial Q) (i : ∀ x, Interior Q x)
    (d : Infinite.Dense Q) (bits : Infinite.Same (Nat → Prop) A)
    (place : A → A) (inj : Infinite.Inj place) (right : ∀ x, Q a (place x)) :
    Infinite.Same (A → Prop) (Bad Q) := by
  obtain ⟨_,k⟩ := discontinuousCoding q i d place inj right
  obtain ⟨pack,j⟩ := packSequence bits
  let pair := fun x y : A => pack (fun n => if n = 0 then x else y)
  let graph := fun (f : Bad Q) (x : A) => ∃ t, pair t (f.val t) = x
  refine Infinite.twoInjections k (g:=graph) ?_
  intro f g e
  apply Subtype.eq
  funext x
  have h : graph g (pair x (f.val x)) := by rw [← e]; exact ⟨x,rfl⟩
  obtain ⟨y,p⟩ := h
  have v := j p
  have yx : y = x := congrFun v 0
  subst y
  exact (congrFun v 1).symm

/- 从第十章的全段模型去掉两端，检查这里使用的有界完备性。 -/
abbrev Line (x y : Point) :=
  Subtype (fun X : Cut lt => part (rationalCut x) X ∧ part X (rationalCut y))
def prior {x y : Point} (s t : Line x y) := part s.val t.val

theorem lineSerial {x y : Point} : Serial (prior (x:=x) (y:=y)) :=
  ⟨fun _ => Infinite.realSerial.diverse _,fun h k => Infinite.realSerial.trans h k,
   fun s t h => Infinite.realSerial.connected s.val t.val (fun e => h (Subtype.eq e))⟩

theorem lineOpen {x y : Point} (t : Line x y) : Interior prior t := by
  have d := Infinite.medianDense Infinite.rationalMedian
  obtain ⟨u,xu,ut⟩ := d t.property.1
  obtain ⟨v,tv,vy⟩ := d t.property.2
  exact ⟨⟨⟨u,xu,Infinite.realSerial.trans ut t.property.2⟩,ut⟩,
    ⟨⟨v,Infinite.realSerial.trans t.property.1 tv,vy⟩,tv⟩⟩

theorem lineComplete {x y : Point} : BoundedComplete (prior (x:=x) (y:=y)) := by
  intro D h k
  obtain ⟨t,dt⟩ := h
  obtain ⟨r,j⟩ := k
  let F := fun v : Cut lt => ∃ z, D z ∧ z.val = v
  obtain ⟨u,b⟩ := Infinite.realComplete F
  have ux := (b _).mpr ⟨t.val,⟨t,dt,rfl⟩,t.property.1⟩
  have le : Weak Infinite.before u r.val := by
    apply (weakOr Infinite.realSerial _ _).resolve_right
    intro ru
    obtain ⟨_,⟨z,dz,rfl⟩,rz⟩ := (b _).mp ru
    exact weakNot lineSerial (j z dz) rz
  refine ⟨⟨u,ux,weakBefore Infinite.realSerial le r.property.2⟩,?_⟩
  intro v
  constructor
  · intro h
    obtain ⟨_,⟨z,dz,rfl⟩,k⟩ := (b _).mp h
    exact ⟨z,dz,k⟩
  · rintro ⟨z,dz,k⟩
    exact (b _).mpr ⟨z.val,⟨z,dz,rfl⟩,k⟩

theorem lineSamples {x y : Point} (xy : lt x y) : ∃ s : Nat → Line x y, Samples prior s := by
  letI := Classical.propDecidable
  obtain ⟨list,_,onto⟩ := Infinite.ratiosCounted
  obtain ⟨a,xa,ay⟩ := pointDense xy
  let start : Line x y := ⟨rationalCut a,(preservesOrder _ _).mpr xa,(preservesOrder _ _).mpr ay⟩
  let mid := fun t => part (rationalCut x) (rationalCut t) ∧ part (rationalCut t) (rationalCut y)
  let s := fun n => if h : mid (list n) then (⟨rationalCut (list n),h⟩ : Line x y) else start
  refine ⟨s,?_⟩
  intro u v e
  obtain ⟨_,⟨p,rfl⟩,l,r⟩ := Infinite.rationalMedian e
  obtain ⟨n,rfl⟩ := onto p
  have t : mid (list n) :=
    ⟨Infinite.realSerial.trans u.property.1 l,Infinite.realSerial.trans r v.property.2⟩
  refine ⟨n,?_⟩
  simp only [s,dif_pos t]
  exact ⟨l,r⟩

theorem moreDiscontinuous {x y : Point} (xy : lt x y) :
    let Q := prior (x:=x) (y:=y)
    Infinite.Same (Line x y) (Good Q) ∧ Infinite.Same (Line x y → Prop) (Bad Q) ∧
    ¬ Infinite.Same (Good Q) (Bad Q) := by
  obtain ⟨s,d⟩ := lineSamples xy
  have m : Infinite.Dense (prior (x:=x) (y:=y)) := by
    intro u v h
    obtain ⟨n,l,r⟩ := d _ _ h
    exact ⟨s n,l,r⟩
  obtain ⟨a,xa,ay⟩ := pointDense xy
  let t : Line x y := ⟨rationalCut a,(preservesOrder _ _).mpr xa,(preservesOrder _ _).mpr ay⟩
  obtain ⟨f,j,_⟩ := Infinite.Same.compose (Infinite.Same.reverse (Infinite.strictInterval xy))
    (Infinite.strictInterval ay)
  let place := fun z => (⟨(f z).val,Infinite.realSerial.trans t.property.1 (f z).property.1,
    (f z).property.2⟩ : Line x y)
  have k : Infinite.Inj place := fun _ _ e =>
    j (Subtype.eq (congrArg (fun u : Line x y => u.val) e))
  have p := continuousSize lineSerial lineOpen d (Infinite.strictInterval xy)
  have q := discontinuousSize lineSerial lineOpen m (Infinite.strictInterval xy)
    place k (a:=t) (fun z => (f z).property.1)
  exact ⟨p,q,fun e => (Infinite.strictlyGreater _).2
    (Infinite.Same.compose p (Infinite.Same.compose e (Infinite.Same.reverse q)))⟩

/- 第20段的反例也能在同一个无端点的实数序中实现。对 t<a 选在
   t 与 a 间的一项 s(m)，函数值取在 s(0),…,s(m) 之上。
   任意有限多个早期编号都能通过缩小左邻域排除。 -/
theorem aboveFinite (q : Serial Q) (s : Nat → A) (D : A → Prop) (init : ∃ x, D x)
    (more : ∀ x, D x → ∃ y, D y ∧ Q x y) (n : Nat) :
    ∃ y, D y ∧ ∀ k, k ≤ n → D (s k) → Q (s k) y := by
  have extend (n) (y) (dy : D y) : ∃ z, D z ∧ Q y z ∧ (D (s n) → Q (s n) z) := by
    by_cases e : D (s n)
    · rcases weakOr q y (s n) with l|r
      · obtain ⟨z,dz,h⟩ := more _ e
        exact ⟨z,dz,weakBefore q l h,fun _ => h⟩
      · obtain ⟨z,dz,h⟩ := more _ dy
        exact ⟨z,dz,h,fun _ => q.trans r h⟩
    · obtain ⟨z,dz,h⟩ := more _ dy
      exact ⟨z,dz,h,fun k => False.elim (e k)⟩
  induction n with
  | zero =>
    obtain ⟨x,dx⟩ := init
    obtain ⟨z,dz,_,h⟩ := extend 0 x dx
    exact ⟨z,dz,fun k e => (show k = 0 by omega).symm ▸ h⟩
  | succ n ih =>
    obtain ⟨x,dx,h⟩ := ih
    obtain ⟨z,dz,xz,k⟩ := extend (n+1) x dx
    refine ⟨z,dz,?_⟩
    intro j e dj
    by_cases t : j = n+1
    · exact k (t ▸ dj) |> fun w => t.symm ▸ w
    · exact q.trans (h j (by omega) dj) xz

theorem escapeInside (q : Serial Q) (i : ∀ x, Interior Q x) {s : Nat → A}
    (d : Samples Q s) (a : A) : ∃ g : A → A, ∀ z, Finally Q a (fun t => Q z (g t)) := by
  letI := Classical.propDecidable
  have top (n) := aboveFinite q s (fun _ => True) ⟨a,True.intro⟩
    (fun x _ => by obtain ⟨y,e⟩ := (i x).2; exact ⟨y,True.intro,e⟩) n
  let g := fun x => if h : Q x a then Classical.choose (top (Classical.choose (d _ _ h))) else a
  refine ⟨g,?_⟩
  intro z
  obtain ⟨b,zb⟩ := (i z).2
  obtain ⟨n,zn,_⟩ := d _ _ zb
  have more (x) (xa : Q x a) : ∃ t, Q t a ∧ Q x t := by
    obtain ⟨j,u,v⟩ := d _ _ xa
    exact ⟨_,v,u⟩
  obtain ⟨y,ya,k⟩ := aboveFinite q s (fun t => Q t a) (i a).1 more n
  refine ⟨y,ya,?_⟩
  intro x t
  let m := Classical.choose (d _ _ t.2)
  have mt : Q x (s m) ∧ Q (s m) a := Classical.choose_spec (d _ _ t.2)
  have nm : n ≤ m := Nat.le_of_not_gt fun mn =>
    weakNot q t.1 (q.trans mt.1 (k m (Nat.le_of_lt mn) mt.2))
  simp only [g,dif_pos t.2]
  exact q.trans zn ((Classical.choose_spec (top m)).2 n nm True.intro)

theorem emptyOnLine {x y : Point} (xy : lt x y) (a : Line x y) :
    BoundedComplete (prior (x:=x) (y:=y)) ∧
    ∃ g : Line x y → Line x y, (∀ z, ¬ Swing prior prior g a z) ∧
      ¬ ∃ z, Side prior prior g a z := by
  obtain ⟨_,d⟩ := lineSamples xy
  obtain ⟨g,k⟩ := escapeInside lineSerial lineOpen d a
  refine ⟨lineComplete,g,fun z h => ((outsideSection (afterReversal lineSerial)).mpr (k z)) h.2,?_⟩
  rintro ⟨z,h⟩
  obtain ⟨r,zr⟩ := (lineOpen z).2
  obtain ⟨t,ta,i⟩ := combine lineSerial (k r) (h.2 r zr)
  exact lineSerial.asymmetric _ _ (i t (tailStart ta)).1 (i t (tailStart ta)).2


/- XI 5。给出两种存在断言的例子。先把取两个值的函数的连续性
   化为区间内成员资格不变，再分别造出任意一组离散间断点和处处间断。 -/
noncomputable def indicator (D : A → Prop) (b c : B) (x : A) : B :=
  @ite B (D x) (Classical.propDecidable _) b c

theorem indicatorTest (p : Serial P) (i : ∀ b, Interior P b) (bc : P b c) (D : A → Prop) :
    ContinuousAt Q P (indicator D b c) a ↔
    ∃ l r, Interval Q l r a ∧ ∀ x, Interval Q l r x → (D x ↔ D a) := by
  letI := Classical.propDecidable
  constructor
  · intro h
    by_cases t : D a
    · obtain ⟨z,zb⟩ := (i b).1
      obtain ⟨l,r,w,k⟩ := h z c (by rw [indicator,if_pos t]; exact ⟨zb,bc⟩)
      refine ⟨l,r,w,fun x e => ⟨fun _ => t,fun _ => ?_⟩⟩
      apply Classical.byContradiction
      intro n
      have m := (k x e).2
      rw [indicator,if_neg n] at m
      exact p.diverse _ m
    · obtain ⟨z,cz⟩ := (i c).2
      obtain ⟨l,r,w,k⟩ := h b z (by rw [indicator,if_neg t]; exact ⟨bc,cz⟩)
      refine ⟨l,r,w,fun x e => ⟨?_,fun g => False.elim (t g)⟩⟩
      intro n
      have m := (k x e).1
      rw [indicator,if_pos n] at m
      exact False.elim (p.diverse _ m)
  · rintro ⟨l,r,w,k⟩ u v h
    refine ⟨l,r,w,?_⟩
    intro x e
    unfold indicator
    rw [propext (k x e)]
    exact h

theorem increasingList (q : Serial Q) (i : ∀ x, Interior Q x) {s : Nat → A} (d : Samples Q s) :
    ∃ u : Nat → A, Infinite.Ascends Q u ∧ ∀ x, ∃ n, Q x (u n) := by
  have step (n : Nat) (x) : ∃ y, Q x y ∧ Q (s n) y := by
    rcases weakOr q x (s n) with k|k
    · obtain ⟨y,e⟩ := (i (s n)).2
      exact ⟨y,weakBefore q k e,e⟩
    · obtain ⟨y,e⟩ := (i x).2
      exact ⟨y,e,q.trans k e⟩
  let u : Nat → A := Nat.rec (s 0) (fun m x => Classical.choose (step m x))
  have both (n) : Q (u n) (u (n+1)) ∧ Q (s n) (u (n+1)) := Classical.choose_spec (step n (u n))
  refine ⟨u,fun n => (both n).1,?_⟩
  intro x
  obtain ⟨y,e⟩ := (i x).2
  obtain ⟨n,k,_⟩ := d _ _ e
  exact ⟨n+1,q.trans k (both n).2⟩

theorem arbitraryBreaks (q : Serial Q) (i : ∀ x, Interior Q x) {s : Nat → A} (d : Samples Q s) :
    ∃ u : Nat → A, Infinite.Inj u ∧ ∀ K : Nat → Prop, ∃ g : A → A,
      ∀ x, ¬ ContinuousAt Q Q g x ↔ ∃ n, K n ∧ x = u n := by
  obtain ⟨u,asc,cof⟩ := increasingList q i d
  have isol (x) : ∃ l r, Interval Q l r x ∧ ∀ n, Interval Q l r (u n) → u n = x := by
    obtain ⟨m,xm,minimal⟩ := PhilosophyLean.Frege.Book.ObjectModel.leastWitness (cof x)
    have more (t) (h : Q t x) : ∃ z, Q z x ∧ Q t z := by
      obtain ⟨_,l,r⟩ := d _ _ h
      exact ⟨_,r,l⟩
    obtain ⟨l,lx,k⟩ := aboveFinite q u (fun z => Q z x) (i x).1 more m
    refine ⟨l,u m,⟨lx,xm⟩,?_⟩
    intro n w
    have nm : n < m := by
      rcases Nat.lt_trichotomy n m with h|h|h
      · exact h
      · exact False.elim (q.diverse _ (h ▸ w.2))
      · exact False.elim (q.asymmetric _ _ w.2 (Infinite.ascendsAll q asc h))
    apply Classical.byContradiction
    intro ne
    rcases q.connected _ _ ne with e|e
    · exact q.asymmetric _ _ w.1 (k n (Nat.le_of_lt nm) e)
    · exact Nat.not_le.mpr nm (minimal n e)
  have inj : Infinite.Inj u := by
    intro n m eq
    rcases Nat.lt_trichotomy n m with h|h|h
    · exact False.elim (q.diverse _ (eq ▸ Infinite.ascendsAll q asc h))
    · exact h
    · exact False.elim (q.diverse _ (eq ▸ Infinite.ascendsAll q asc h))
  refine ⟨u,inj,?_⟩
  intro K
  let D := fun x => ∃ n, K n ∧ x = u n
  refine ⟨indicator D (u 0) (u 1),?_⟩
  intro x
  change ¬ ContinuousAt Q Q _ x ↔ D x
  rw [indicatorTest q i (asc 0)]
  obtain ⟨l,r,w,t⟩ := isol x
  constructor
  · intro h
    apply Classical.byContradiction
    intro miss
    refine h ⟨l,r,w,?_⟩
    rintro y e
    constructor
    · rintro ⟨n,k,rfl⟩
      exact ⟨n,k,(t n e).symm⟩
    · exact fun k => False.elim (miss k)
  · rintro dx ⟨a',b',j,g⟩
    have both : ∃ z, Q l z ∧ Q a' z ∧ Q z x := by
      rcases weakOr q l a' with la|al
      · obtain ⟨_,az,zx⟩ := d _ _ j.1
        exact ⟨_,weakBefore q la az,az,zx⟩
      · obtain ⟨_,lz,zx⟩ := d _ _ w.1
        exact ⟨_,lz,q.trans al lz,zx⟩
    obtain ⟨z,lz,az,zx⟩ := both
    obtain ⟨n,_,rfl⟩ := (g z ⟨az,q.trans zx j.2⟩).mpr dx
    exact q.diverse _ (t n ⟨lz,q.trans zx w.2⟩ ▸ zx)

theorem outsideList {x y : Point} (s : Nat → Line x y) {l r : Line x y} (lr : prior l r) :
    ∃ z, Interval prior l r z ∧ ¬ ∃ n, s n = z := by
  obtain ⟨_,⟨a,rfl⟩,la,ar⟩ := Infinite.rationalMedian lr
  obtain ⟨_,⟨b,rfl⟩,ab,br⟩ := Infinite.rationalMedian ar
  obtain ⟨f,j,_⟩ := Infinite.strictInterval ((preservesOrder _ _).mp ab)
  let code := fun t => (⟨(f t).val,
    Infinite.realSerial.trans l.property.1 (Infinite.realSerial.trans la (f t).property.1),
    Infinite.realSerial.trans (f t).property.2 (Infinite.realSerial.trans br r.property.2)⟩ : Line x y)
  have inj : Infinite.Inj code := fun _ _ e =>
    j (Subtype.eq (congrArg (fun v : Line x y => v.val) e))
  apply Classical.byContradiction
  intro no
  let table := fun n k => ∃ U : Nat → Prop, code U = s n ∧ U k
  apply diagonal table
  intro U
  have h : Interval prior l r (code U) := ⟨Infinite.realSerial.trans la (f U).property.1,
    Infinite.realSerial.trans (f U).property.2 br⟩
  obtain ⟨n,e⟩ : ∃ n, s n = code U := Classical.byContradiction fun miss => no ⟨_,h,miss⟩
  refine ⟨n,?_⟩
  funext k
  exact propext ⟨fun ⟨_,g,t⟩ => inj (g.trans e) ▸ t,fun t => ⟨U,e.symm,t⟩⟩

theorem nowhereContinuous {x y : Point} (xy : lt x y) :
    ∃ g : Line x y → Line x y, ∀ t, ¬ ContinuousAt prior prior g t := by
  obtain ⟨s,d⟩ := lineSamples xy
  obtain ⟨r,sr⟩ := (lineOpen (s 0)).2
  let D := fun t => ∃ n, s n = t
  refine ⟨indicator D (s 0) r,?_⟩
  intro t
  rw [indicatorTest lineSerial lineOpen sr]
  rintro ⟨l,v,w,k⟩
  have lv := lineSerial.trans w.1 w.2
  obtain ⟨z,h,no⟩ := outsideList s lv
  obtain ⟨n,i⟩ := d _ _ lv
  exact no ((k z h).mpr ((k (s n) i).mp ⟨n,rfl⟩))


/- XI 20。非空时可以直接取振幅本身的上、下界。若振幅空，
   照此做会改变定义，须回到两个最终段。 -/
theorem edgeOfSwing (p : Serial P) (h : Boundary P (Ultimate Q P f a) b)
    (s : ∃ t, Swing Q P f a t) : Boundary P (Swing Q P f a) b := by
  obtain ⟨t,k⟩ := s
  intro w
  constructor
  · intro e
    rcases weakOr p t w with l|r
    · obtain ⟨u,i,wu⟩ := (h w).mp e
      exact ⟨u,⟨i,sectionDown (afterReversal p) k.2 (weakBefore p l wu)⟩,wu⟩
    · exact ⟨t,k,r⟩
  · exact fun ⟨u,i,e⟩ => (h _).mpr ⟨u,i.1,e⟩

theorem bothSwingEdges (p : Serial P) (h : Boundary P (Ultimate Q P f a) b)
    (k : Boundary (rev P) (Ultimate Q (rev P) f a) c) (s : ∃ t, Swing Q P f a t) :
    Boundary P (Swing Q P f a) b ∧ Boundary (rev P) (Swing Q P f a) c := by
  have flip : Swing Q (rev P) f a = Swing Q P f a := by
    funext t
    exact propext ⟨And.symm,And.symm⟩
  refine ⟨edgeOfSwing p h s,?_⟩
  rw [← flip]
  exact edgeOfSwing (afterReversal p) k (by rw [flip]; exact s)

theorem reverseComplete (p : Serial P) (k : BoundedComplete P) : BoundedComplete (rev P) := by
  rintro D ⟨x,dx⟩ ⟨l,h⟩
  let L := fun y => ∀ z, D z → Weak P y z
  obtain ⟨b,g⟩ := k L ⟨l,fun z dz => (h z dz).imp id Eq.symm⟩ ⟨x,fun _ e => e x dx⟩
  have lb : L b := by
    intro z dz
    apply (weakOr p _ _).resolve_right
    intro zb
    obtain ⟨t,f,zt⟩ := (g z).mp zb
    exact weakNot p (f z dz) zt
  refine ⟨b,?_⟩
  intro z
  constructor
  · intro bz
    apply Classical.byContradiction
    intro miss
    have u : L z := fun w dw => (weakOr p _ _).resolve_right (fun wz => miss ⟨w,dw,wz⟩)
    exact p.diverse _ ((g b).mpr ⟨z,u,bz⟩)
  · rintro ⟨t,dt,tz⟩
    exact weakBefore p (lb t dt) tz

theorem twoBoundsExist (q : Serial Q) (p : Serial P) (k : BoundedComplete P)
    (m : BoundedHere Q P f a) :
    ∃ b c, Boundary P (Ultimate Q P f a) b ∧ Boundary (rev P) (Ultimate Q (rev P) f a) c := by
  obtain ⟨b,h⟩ := edgeExists q p k m
  obtain ⟨l,r,y,ya,t⟩ := m
  have v : BoundedHere Q (rev P) f a :=
    ⟨r,l,y,ya,fun x e => ⟨(t x e).2.imp id Eq.symm,(t x e).1.imp id Eq.symm⟩⟩
  obtain ⟨c,j⟩ := edgeExists q (afterReversal p) (reverseComplete p k) v
  exact ⟨b,c,h,j⟩

/- XI 31–32。对任意关系，先要求端点本身相关。只在已知传递时省略该项。 -/
def RelatedAt (Q : A → A → Prop) (P : B → B → Prop) (R : B → A → Prop) (a : A) (b : B) :=
  R b a ∧ ∀ l r, P l r → Interval P l r b → ∃ u v, Q u v ∧ Interval Q u v a ∧
    ∀ t, Interval Q u v t → ∃ z, R z t ∧ Interval P l r z

theorem relatedEndpoints (qt : ∀ {x y z}, Q x y → Q y z → Q x z)
    (pt : ∀ {x y z}, P x y → P y z → P x z) {R : B → A → Prop} :
    RelatedAt Q P R a b ↔ GraphAt Q P R a b := by
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k,?_⟩
    intro l r i
    obtain ⟨u,v,_,w,g⟩ := h l r (pt i.1 i.2) i
    exact ⟨u,v,w,g⟩
  · rintro ⟨k,h⟩
    refine ⟨k,?_⟩
    intro l r _ i
    obtain ⟨u,v,w,g⟩ := h l r i
    exact ⟨u,v,qt w.1 w.2,w,g⟩

end PhilosophyLean.Russell.Book.Oscillation

namespace PhilosophyLean.Frege.Book.Definitions


/-- §§73, 76, 78, pp. 85–86, 89–92, read with §88, p. 101. Section 76 supplies an unspecified
concept with the number of G. A matching carries its distinguished object to G. Removing the
matched objects preserves equinumerosity. This is an application of several earlier
definitions in the sense of §88. -/
theorem successionByDeletingFromTheGivenConcept :
    ∀ (A B : Type) (C : (Counting A B)) (F G : A → Prop), (Counting.Next C ((Counting.count C F))
      ((Counting.count C G))) ↔ (∃ (x : A), (G x) ∧ (Equinumerous ((without G x)) F)) := by
  intro A B C F G
  constructor
  · rintro ⟨H,a,ha,rest,e⟩
    obtain ⟨m⟩ := (C.criterion H G).mp e
    obtain ⟨x,_⟩ := m.hasRight ⟨a,ha⟩
    have after := cancelPoint ha x.property (show Equinumerous H G from ⟨m⟩)
    exact ⟨x.val,x.property,(C.criterion _ _).mp (((C.criterion _ _).mpr after).symm.trans rest)⟩
  · rintro ⟨x,hx,e⟩
    exact ⟨G,x,hx,(C.criterion _ _).mpr e,rfl⟩


/-- §§53, 88, pp. 64–65, 99–100, using §§74–75, pp. 87–89. This applies Frege’s treatment of
existence in §53 to the judgment forms discussed in §88. The first quantifies over instances.
The second asserts that the combined concept has instances. -/
theorem universalAndExistentialJudgments :
    ∀ (A B : Type) (C : (Counting A B)) (F P : A → Prop), ((∀ (x : A), (F x) → (P x)) ↔
      (Counting.count C (fun (x : A) => (F x) ∧ ¬P x)) = (Counting.zero C)) ∧ ((∃ (x : A), (F x) ∧
      (P x)) ↔ (Counting.count C (fun (x : A) => (F x) ∧ (P x))) ≠ (Counting.zero C)) := by
  intro A B C F P
  refine ⟨?_,C.existsIff _⟩
  rw [C.zeroIff]
  constructor
  · exact fun h x hx => hx.2 (h x hx.1)
  · exact fun no x hx => Classical.byContradiction fun hp => no x ⟨hx,hp⟩

/-- §§76, 83–84, 88, pp. 89–90, 95–97, 101. Use the deletion criterion with F in both places.
Self-succession rules out finiteness by §83. Frege says in §84 that the number of finite
numbers follows itself. Deleting zero is our way of proving this by a single step. -/
theorem selfSuccessionAndInfinity :
    ∀ (A B : Type) (C : (Counting A B)) (F : A → Prop), (∃ (x : A), (F x) ∧ (Equinumerous
      ((without F x)) F)) ↔ (Counting.Next C ((Counting.count C F)) ((Counting.count C F))) ∧
      ¬(Counting.Finite C ((Counting.count C F))) := by
  intro A B C F
  rw [← successionByDeletingFromTheGivenConcept A B C F F]
  exact ⟨fun h => ⟨h,fun fin => C.noCycle fin (edge h)⟩,fun h => h.1⟩

/-- §§81–83, 91, pp. 94–96, 103–104, with Begriffsschrift (133), pp. 86–87. Frege cites
formula (133) for comparability after a common start. We apply it to finite numbers. Since
membership of the series includes identity, the proof treats zero separately, then uses
transitivity. -/
theorem nestedSegmentsOfFiniteNumbers :
    ∀ (A : Type) (C : (Counting A A)) (m y : A), (Counting.Finite C m) → (Counting.Finite C y) →
      (∀ (z : A), (Reach ((Counting.Next C)) z m) → (Reach ((Counting.Next C)) z y)) ∨ (∀ (z : A),
      (Reach ((Counting.Next C)) z y) → (Reach ((Counting.Next C)) z m)) := by
  intro A C m y fm fy
  have grow (a b : A) (h : Reach C.Next a b) : ∀ z, Reach C.Next z a → Reach C.Next z b := by
    intro z k
    rcases h with rfl|ab
    · exact k
    rcases k with rfl|za
    · exact Or.inr ab
    exact Or.inr (followsTrans za ab)
  rcases fm with rfl|hm
  · exact Or.inl (grow _ _ fy)
  rcases fy with rfl|hy
  · exact Or.inr (grow _ _ (Or.inr hm))
  rcases Original133.backTo1884 (R:=C.Next) (fun _ _ _ => C.nextUnique) hm hy with before|e|after
  · exact Or.inr (grow _ _ (Or.inr before))
  · exact Or.inr (grow _ _ (Or.inl e))
  · exact Or.inl (grow _ _ (Or.inr after))

end PhilosophyLean.Frege.Book.Definitions

namespace PhilosophyLean.Russell.Book.Conclusion
open PhilosophyLean.Russell PhilosophyLean.Frege

variable {I A D : Type}

/-- XII. A selector determines the range. Disjoint fibres recover its graph. -/
theorem recover {F : I → A → Prop} (sep : ∀ i j x, F i x → F j x → i = j)
    {f g : I → A} (p : Selector F f) (q : Selector F g)
    (same : ∀ x, (∃ i, f i = x) ↔ ∃ i, g i = x) : f = g := by
  funext i
  obtain ⟨j,h⟩ := (same (f i)).mp ⟨i,rfl⟩
  have e := sep i j (f i) (p i) (h ▸ q j)
  cases e
  exact h.symm

theorem tagged (F : I → A → Prop) :
    ProductNonzero F ↔ ProductNonzero (fun i (z : A × I) => F i z.1 ∧ z.2 = i) := by
  constructor
  · rintro ⟨f,h⟩; exact ⟨fun i => (f i,i),fun i => ⟨h i,rfl⟩⟩
  · rintro ⟨g,h⟩; exact ⟨fun i => (g i).1,fun i => (h i).1⟩

/-- A swap within one pair fixes the pair as a whole, but cannot fix a choice from it. -/
theorem sock_symmetry [DecidableEq I] (i : I) (choice : I → Bool) :
    (fun j => if j = i then !(choice j) else choice j) ≠ choice := by
  intro h
  have e := congrFun h i
  simp at e

/-- XII.39. Double the triangular sum, avoiding division in the induction. -/
def budget : Nat → Nat
  | 0 => 0
  | n+1 => budget n + (n+1)

theorem budget_exact (n : Nat) : 2 * budget n = n * (n+1) := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [budget, Nat.mul_add, h, Nat.succ_mul n (n+1+1), Nat.mul_succ n (n+1)]
    omega

/-- XII, pp. 129–130. After discarding stages with no new members, Russell removes earlier
members from each surviving class and chooses a representative from each remainder.
Disjointness makes the chosen representatives distinct. -/
theorem newRepresentatives :
    ∀ (A : Type) (G : Nat → A → Prop), (Multiplicative Nat A) → (∀ (n : Nat), ∃ (x : A), (G n x))
      → (∀ (i j : Nat) (x : A), (G i x) → (G j x) → i = j) → (∃ (f : Nat → A), (∀ (n : Nat), (G n
      ((f n)))) ∧ (∀ (i j : Nat), (f i) = (f j) → i = j)) := by
  intro A G ch existsNew new
  obtain ⟨f,s⟩ := ch G existsNew
  exact ⟨f,s,fun i j e => new i j _ (s i) (e.symm ▸ s j)⟩

/-- XIII.6–10. Each finite demand has a suitable level, with no uniform finite level. -/
def capacity (base : Nat) : Nat → Nat
  | 0 => base
  | n+1 => 2 ^ capacity base n

theorem large_enough (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n h => rw [Nat.pow_succ]; omega

theorem levels (b : Nat) :
    (∀ n, ∃ i, n ≤ capacity b i) ∧ ¬ ∃ i, ∀ n, n ≤ capacity b i := by
  constructor
  · intro n
    refine ⟨n,?_⟩
    induction n with
    | zero => exact Nat.zero_le _
    | succ n h => exact Nat.lt_of_le_of_lt h (large_enough (capacity b n))
  · rintro ⟨i,h⟩; exact Nat.not_succ_le_self _ (h (capacity b i + 1))

/-- XIV.23–41. Keep the fourth and fifth schemata distinct. -/
theorem fourth (p q r : Prop) : implies (p ∨ (q ∨ r)) (q ∨ (p ∨ r)) := by
  by_cases h : p ∨ (q ∨ r)
  · exact Or.inr (h.elim (fun hp => Or.inr (.inl hp))
      (fun t => t.elim Or.inl (fun hr => Or.inr (.inr hr))))
  · exact Or.inl h

theorem fifth (p q r : Prop) : implies (implies q r) (implies (p ∨ q) (p ∨ r)) := by
  by_cases h : implies q r
  · exact Or.inr (liftImplication p h)
  · exact Or.inl h

theorem ordered_chain (p q r : Prop) :
    implies (implies p q) (implies (implies q r) (implies p r)) :=
  detachment (fifth (¬p) q r) (fourth (¬ implies q r) (¬ implies p q) (implies p r))

def bar (p q : Bool) := !(p && q)

theorem nicod (p q r s t : Bool) :
    bar (bar p (bar q r)) (bar (bar t (bar t t))
      (bar (bar s q) (bar (bar p s) (bar p s)))) = true := by
  cases p <;> cases q <;> cases r <;> cases s <;> cases t <;> rfl

theorem nicod_step (p q r : Bool) (h : bar p (bar r q) = true) (hp : p = true) :
    q = true := by
  subst p; cases r <;> cases q <;> first | rfl | contradiction

/-- XV–XVI. -/
theorem common_argument :
    ∃ F G : Bool → Prop, (∃ x, F x) ∧ (∃ x, G x) ∧ ¬ ∃ x, F x ∧ G x := by
  exact ⟨fun x => x = true,fun x => x = false,⟨_,rfl⟩,⟨_,rfl⟩,by rintro ⟨_,rfl,e⟩; cases e⟩
-- XVI，页 167–168。“我遇到一个人”没有指明 Jones。这里给出可以遇到别人的一种情形。
theorem encounter :
    ∃ (human met : Bool → Prop) (jones : Bool),
      human jones ∧ (∃ x, human x ∧ met x) ∧ ¬ met jones :=
  ⟨fun _ => True,fun x => x = true,false,trivial,⟨true,trivial,rfl⟩,by decide⟩
-- 页 174–177。把描述代入同一式时，须有且仅有一人满足该描述。
theorem self_description (F : A → Prop) :
    descriptionHolds F (fun x => x = x) ↔ ∃ a, ∀ x, F x ↔ x = a :=
  ⟨fun ⟨a,h,_⟩ => ⟨a,h⟩,fun ⟨a,h⟩ => ⟨a,h,rfl⟩⟩
-- 页 178。此处 P 恒真。线索能排除某人而仍未锁定作案者的情形见 RevisitLanguage.informativeClue。
theorem clues :
    ∃ (who : Bool → Bool → Prop) (P : Bool → Prop),
    (∀ w, descriptionHolds (who w) P) ∧ ¬ ∃ c, ∀ w, who w c := by
  refine ⟨fun w x => x = w,fun _ => True,fun w => ⟨w,fun _ => Iff.rfl,trivial⟩,?_⟩
  rintro ⟨c,h⟩; exact Bool.noConfusion ((h false).symm.trans (h true))

/-- XVII. Derived extensional predicate as least invariant extension. -/
def close (sat : D → A → Prop) (K : D → Prop) (d : D) := ClassPred sat K (sat d)
def Stable (sat : D → A → Prop) (K : D → Prop) :=
  ∀ d e, (∀ x, sat d x ↔ sat e x) → K d → K e

theorem least (sat : D → A → Prop) (K : D → Prop) :
    Stable sat (close sat K) ∧ (∀ d, K d → close sat K d) ∧
    ∀ H, Stable sat H → (∀ d, K d → H d) → ∀ d, close sat K d → H d := by
  refine ⟨fun _ _ h => (classInvariant sat K h).mp,fun d h => ⟨d,fun _ => Iff.rfl,h⟩,?_⟩
  intro H ext incl d hd
  obtain ⟨e,s,t⟩ := hd
  exact ext e d s (incl _ t)

theorem phoenix :
    ∃ (sat : Bool → Unit → Prop) (belief : Bool → Prop),
      (∀ x, sat true x ↔ sat false x) ∧ ¬ belief false ∧ close sat belief false := by
  exact ⟨fun _ _ => True,fun d => d = true,fun _ => Iff.rfl,by decide,
    true,fun _ => Iff.rfl,rfl⟩

theorem separates_but_not_reducible :
    ∃ sat : Bool → Bool → Prop,
    (∀ a b, (∀ d, sat d a ↔ sat d b) → a = b) ∧ ¬ Reducible sat := by
  refine ⟨fun d x => x = d,fun a b h => (h b).mpr rfl,?_⟩
  intro R
  obtain ⟨d,h⟩ := R (fun _ => False)
  exact (h d).mp rfl

/-- XVIII. In an empty individual domain, properties can still be quantified over. -/
theorem higher_order :
    (¬ ∃ _ : Empty, True) ∧ (∃ f : Empty → Prop, ∀ x, f x) ∧
    ¬ (∀ f : Empty → Prop, ∃ x, f x) := by
  refine ⟨(by rintro ⟨x,_⟩; cases x), ⟨fun _ => True,fun _ => trivial⟩,?_⟩
  intro h; obtain ⟨x,_⟩ := h (fun _ => False); cases x

end PhilosophyLean.Russell.Book.Conclusion

namespace PhilosophyLean.Frege.Book.Signed
open PhilosophyLean.Russell.Book.Expansion

/- §§104、109。以下是对坐标解释的补证。先在前面已构造的有符号量中
   展开运算，然后把所得返还给名称的再认判准。 -/
local instance : Std.Associative (α:=S) (· + ·) := ⟨assocS⟩
local instance : Std.Commutative (α:=S) (· + ·) := ⟨commS⟩
local instance : Std.Associative (α:=S) (· * ·) := ⟨assocP⟩
local instance : Std.Commutative (α:=S) (· * ·) := ⟨commP⟩

theorem sumOpposite (x y : S) : -(x+y) = -x + -y := by
  apply addCancel (x+y)
  rw [cancelS]
  calc
    (0:S) = x + -x + (y + -y) := by rw [cancelS,cancelS,sumNull]
    _ = _ := by ac_rfl

theorem negSecond (x y : S) : x*(-y) = -(x*y) := by rw [commP,negLeft,commP y]
theorem rightSpread (x y z : S) : (x+y)*z = x*z + y*z := by
  rw [commP,distS,commP z,commP z]

local notation "cp" => pairProduct rules
local notation "cs" => pairSum rules
theorem scalarCoordinates (x y u v : S) :
    cp (x,y) (u,v) = (x*u + -(y*v),x*v + u*y) := rfl

theorem complexAssoc (a b c : Complex) : cp (cp a b) c = cp a (cp b c) := by
  obtain ⟨x,y⟩ := a
  obtain ⟨u,v⟩ := b
  obtain ⟨s,t⟩ := c
  simp only [scalarCoordinates, distS,rightSpread,negLeft,negSecond,sumOpposite,Prod.mk.injEq]
  constructor <;> ac_rfl

theorem complexComm (a b : Complex) : cp a b = cp b a := by
  obtain ⟨x,y⟩ := a
  obtain ⟨u,v⟩ := b
  rw [scalarCoordinates,scalarCoordinates,commP x u,commP y v,commS (x*v)]

theorem complexSpread (a b c : Complex) : cp a (cs b c) = cs (cp a b) (cp a c) := by
  obtain ⟨x,y⟩ := a
  obtain ⟨u,v⟩ := b
  obtain ⟨s,t⟩ := c
  change cp (x,y) (u+s,v+t) =
    (x*u + -(y*v) + (x*s + -(y*t)), x*v + u*y + (x*t + s*y))
  simp only [scalarCoordinates,distS,rightSpread,sumOpposite,Prod.mk.injEq]
  constructor <;> ac_rfl

theorem complexUnits (a : Complex) :
    cp a (real 1)=a ∧ cp a (real 0)=real 0 ∧ real 1 ≠ real 0 := by
  obtain ⟨x,y⟩ := a
  have n : -(0:S)=0 := rfl
  change (x*1 + -(y*0),x*0+1*y)=(x,y) ∧
    (x*0 + -(y*0),x*0+0*y)=((0:S),(0:S)) ∧ _
  rw [prodUnit,prodNull,prodNull,commP 1,prodUnit,commP 0,prodNull,n,
    commS 0 y,sumNull,sumNull,sumNull]
  exact ⟨rfl,rfl,fun e => nontrivial ((complexTest.2.1 _ _).mp e)⟩

theorem complexGroup (a b c : Complex) :
    cs (cs a b) c=cs a (cs b c) ∧ cs a b=cs b a ∧ cs a (real 0)=a ∧
    cs a (-a.1,-a.2)=real 0 :=
  ⟨Prod.ext (assocS _ _ _) (assocS _ _ _),Prod.ext (commS _ _) (commS _ _),
    Prod.ext (sumNull _) (sumNull _),Prod.ext (cancelS _) (cancelS _)⟩

theorem complexDivision (b c : Complex) (nz : b ≠ real 0) :
    ∃ q, cp b q=c ∧ ∀ p, cp b p=c → p=q := by
  obtain ⟨u,h⟩ := invertComplex b nz
  refine ⟨cp u c,?_,?_⟩
  · rw [← complexAssoc,h,complexComm]; exact (complexUnits _).1
  · intro p e
    rw [← e,← complexAssoc,complexComm u b,h,complexComm]
    exact (complexUnits _).1.symm

theorem complexZeroDivision (c : Complex) :
    ((∃ q, cp (real 0) q=c) ↔ c=real 0) ∧
    ¬∃ q, cp (real 0) q=c ∧ ∀ p, cp (real 0) p=c → p=q := by
  have z (q : Complex) : cp (real 0) q=real 0 :=
    (complexComm _ _).trans (complexUnits q).2.1
  refine ⟨⟨fun ⟨q,h⟩ => h.symm.trans (z q),fun e => ⟨c,(z c).trans e.symm⟩⟩,?_⟩
  rintro ⟨q,h,only⟩
  have e := (z q).symm.trans h
  exact (complexUnits q).2.2 ((only _ ((z _).trans e)).trans (only _ ((z _).trans e)).symm)

theorem allCoordinates (z : Complex) : ∃ n : Name, denote n=z := by
  obtain ⟨x,y⟩ := z
  obtain ⟨a,b,rfl⟩ := extS x
  obtain ⟨c,d,rfl⟩ := extS y
  exact ⟨.coordinates a b c d,rfl⟩

/-- 商的两种写法可以语法不同，必须通过原来的再认检验。 -/
theorem namedDivision (b c : Name) (nz : ¬ test b (.old 0)) :
    ∃ q r : Name, q≠r ∧ test (.multiply b q) c ∧ test (.multiply b r) c ∧
      ∀ p, test (.multiply b p) c ↔ test p q := by
  have z : denote (.old 0) = real 0 := by
    change (inc (whole 0),(0:S))=real 0
    rw [wholeNull]; rfl
  obtain ⟨u,h,k⟩ := complexDivision (denote b) (denote c)
    (fun e => nz ((reading _ _).mpr (e.trans z.symm)))
  obtain ⟨q,rfl⟩ := allCoordinates u
  let r := Name.add q (.old 0)
  have d : denote r=denote q := by
    rw [show r=Name.add q (.old 0) from rfl,(calculations _ _).1,z]
    exact (complexGroup _ (real 0) (real 0)).2.2.1
  have law (p : Name) : test (.multiply b p) c ↔ test p q := by
    rw [reading,reading,(calculations _ _).2.2]
    exact ⟨k _,fun e => by rw [e]; exact h⟩
  refine ⟨q,r,?_,(law q).mpr ((reading _ _).mpr rfl),(law r).mpr ((reading _ _).mpr d),law⟩
  intro eq
  have g := congrArg sizeOf eq
  simp [r] at g
  omega

end PhilosophyLean.Frege.Book.Signed

namespace PhilosophyLean.Russell.Book.Selections
open PhilosophyLean.Russell.Book.Infinite
universe u v w
variable {A : Type u} {B : Type v} {I : Type w}

/- XII 3。用单元类的位置区别两份，同一个对象可同时在两个加项中。 -/
def copy : Sum A A → (A → Prop) × (A → Prop)
  | .inl a => (fun x => x=a, fun _ => False)
  | .inr a => (fun _ => False, fun x => x=a)

/-- XII, pp. 117–118. Russell forms the two classes of ordered pairs and takes their union.
The side occupied by the singleton identifies the summand. Its sole member identifies the
element of A. -/
theorem orderedClassPairs :
    ∀ (A : Type u), (Inj ((copy (A := A)))) ∧ (∀ (p : (A → Prop) × (A → Prop)), (∃ (s : A ⊕ A),
      (copy s) = p) ↔ (∃ (a : A), p = (fun (x : A) => x = a , fun (x : A) => False) ∨ p = (fun (x
      : A) => False , fun (x : A) => x = a))) := by
  intro A
  constructor
  · intro x y e
    cases x <;> cases y <;> simp [copy] at e ⊢
    · exact (congrFun e _ ▸ rfl : _)
    · exact (Eq.mp (congrFun e.1 _ ) rfl : False)
    · exact (Eq.mp (congrFun e.2 _ ) rfl : False)
    · exact (congrFun e _ ▸ rfl : _)
  · intro p
    constructor
    · rintro ⟨s,rfl⟩
      cases s with
      | inl a => exact ⟨a,Or.inl rfl⟩
      | inr a => exact ⟨a,Or.inr rfl⟩
    · rintro ⟨a,e|e⟩
      · exact ⟨.inl a,e.symm⟩
      · exact ⟨.inr a,e.symm⟩

/- XII 8–15。先按原文的方向把成员放在关系左边，以每个选区为右项。
   前件要求每个选区有代表，后件排除多选及越界。 -/
def Represents (F : I → A → Prop) (R : A → I → Prop) :=
  (∀ i, ∃ a, R a i) ∧ (∀ a i, R a i → F i a) ∧
  ∀ a b i, R a i → R b i → a=b

def Seats (F : I → A → Prop) (D : A → Prop) :=
  (∀ a, D a → ∃ i, F i a) ∧
  ∀ i, ∃ a, D a ∧ F i a ∧ ∀ b, D b → F i b → b=a

def Apart (F : I → A → Prop) := ∀ i j a, F i a → F j a → i=j

variable {F : I → A → Prop}

theorem parliament (h : Apart F) (D : A → Prop) :
    Seats F D ↔ ∃ R, Represents F R ∧ (∀ a, D a ↔ ∃ i, R a i) ∧
      ∀ S, Represents F S → (∀ a, D a ↔ ∃ i, S a i) → S=R := by
  constructor
  · rintro ⟨inside,one⟩
    refine ⟨fun a i => D a ∧ F i a,⟨?_,fun _ _ e => e.2,?_⟩,?_,?_⟩
    · intro i
      obtain ⟨a,d,f,_⟩ := one i
      exact ⟨a,d,f⟩
    · intro a b i s t
      obtain ⟨_,_,_,only⟩ := one i
      exact (only a s.1 s.2).trans (only b t.1 t.2).symm
    · intro a
      exact ⟨fun d => (inside a d).elim (fun i f => ⟨i,d,f⟩),fun ⟨_,d,_⟩ => d⟩
    · intro S s eq
      funext a i
      apply propext
      refine ⟨fun e => ⟨(eq a).mpr ⟨i,e⟩,s.2.1 _ _ e⟩,?_⟩
      rintro ⟨d,f⟩
      obtain ⟨j,t⟩ := (eq a).mp d
      exact h j i a (s.2.1 _ _ t) f ▸ t
  · rintro ⟨R,r,eq,_⟩
    constructor
    · intro a d
      obtain ⟨i,t⟩ := (eq a).mp d
      exact ⟨i,r.2.1 _ _ t⟩
    · intro i
      obtain ⟨a,t⟩ := r.1 i
      refine ⟨a,(eq a).mpr ⟨i,t⟩,r.2.1 _ _ t,?_⟩
      intro b d f
      obtain ⟨j,u⟩ := (eq b).mp d
      exact r.2.2 b a i (h j i b (r.2.1 _ _ u) f ▸ u) t

/- XII 16–19。固定第二坐标，把普通函数与带标签的选择函数直接配对。
   空底数时，非空指数的各个空列作为集合会重合。 -/
def tagged (F : I → A → Prop) (i : I) (p : A × I) := p.2=i ∧ F i p.1

theorem markIndex (F : I → A → Prop) :
    Apart (tagged F) ∧ Same (Subtype (Selector F)) (Subtype (Selector (tagged F))) := by
  refine ⟨fun _ _ _ a b => a.1.symm.trans b.1,
    fun s => ⟨fun i => (s.val i,i),fun i => ⟨rfl,s.property i⟩⟩,?_,?_⟩
  · intro s t e
    exact Subtype.eq (congrArg (fun g : Subtype (Selector (tagged F)) => fun i => (g.val i).1) e)
  · intro s
    refine ⟨⟨fun i => (s.val i).1,fun i => (s.property i).2⟩,Subtype.eq ?_⟩
    funext i
    exact Prod.ext rfl (s.property i).1.symm

theorem powerWithoutChoice (I : Type w) (A : Type u) :
    ProductNonzero (tagged (fun _ : I => fun _ : A => True)) ↔ (I → Nonempty A) := by
  constructor
  · rintro ⟨s,_⟩ i
    exact ⟨(s i).1⟩
  · intro h
    by_cases e : Nonempty I
    · obtain ⟨i⟩ := e
      obtain ⟨a⟩ := h i
      exact ⟨fun j => (a,j),fun _ => ⟨rfl,trivial⟩⟩
    · exact ⟨fun i => (e ⟨i⟩).elim,fun i => (e ⟨i⟩).elim⟩

theorem finiteFactors (n : Nat) (A : Type u) : Multiplicative (Fin n) A := by
  induction n with
  | zero => exact fun _ _ => ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro F h
    obtain ⟨a,ha⟩ := h 0
    obtain ⟨s,hs⟩ := ih (fun i => F i.succ) (fun i => h i.succ)
    refine ⟨Fin.cases a s,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact ha
    | succ i => exact hs i

/- XII 25–28。对一个固定的成员域，只须能对全体非空子类同时取代表。
   逆向取这类子类自身为指标。 -/
abbrev Live (A : Type u) := {D : A → Prop // ∃ x, D x}

theorem allSubsets (A : Type u) :
    (∃ pick : Live A → A, ∀ D : Live A, D.val (pick D)) ↔
      (∀ I : Type u, Multiplicative I A) := by
  constructor
  · rintro ⟨pick,p⟩ I F h
    exact ⟨fun i => pick ⟨F i,h i⟩,fun i => p ⟨F i,h i⟩⟩
  · intro h
    exact h (Live A) (fun D => D.val) (fun D => D.property)

/- XII 31。只用已选定的逐项双射。指标间的对应在此已用来重排右列。 -/
theorem assemble {D : I → Type u} {E : I → Type v}
    (f : ∀ i, D i → E i) (j : ∀ i, Inj (f i)) (o : ∀ i, Onto (f i)) :
    Same (Sigma D) (Sigma E) := by
  refine ⟨fun x => ⟨x.1,f x.1 x.2⟩,?_,?_⟩
  · rintro ⟨i,x⟩ ⟨k,y⟩ e
    have eq : i=k := congrArg Sigma.fst e
    subst k
    have d : ∀ a b : Sigma E, a=b → HEq a.2 b.2 := by rintro _ _ rfl; rfl
    have h : f i x = f i y := eq_of_heq (d _ _ e)
    exact congrArg (Sigma.mk i) (j i h)
  · rintro ⟨i,y⟩
    obtain ⟨x,rfl⟩ := o i y
    exact ⟨⟨i,x⟩,rfl⟩

/- XII 33–35。每双的两只已给作局部存在断言。取得一只，就由唯一性
   定出另一只。反过来，给全体袜子互异的自然数编号即可选出编号小的。 -/
def Two (D : A → Prop) := ∃ a b, a≠b ∧ ∀ x, D x ↔ x=a ∨ x=b

theorem sockNumbers {F : Nat → A → Prop} (two : ∀ i, Two (F i)) :
    ProductNonzero F ↔ Same (Sigma fun i => Subtype (F i)) Nat := by
  constructor
  · rintro ⟨s,hs⟩
    have other (i : Nat) : ∃ y, F i y ∧ y≠s i := by
      obtain ⟨a,b,ne,p⟩ := two i
      rcases (p _).mp (hs i) with e|e
      · exact ⟨b,(p _).mpr (.inr rfl),e.symm ▸ Ne.symm ne⟩
      · exact ⟨a,(p _).mpr (.inl rfl),e.symm ▸ ne⟩
    let t := fun i => Classical.choose (other i)
    have ht (i) : F i (t i) ∧ t i ≠ s i := Classical.choose_spec (other i)
    let g := fun i (k : Fin 2) => (⟨if k.val=0 then s i else t i,
      by split <;> first | exact hs i | exact (ht i).1⟩ : Subtype (F i))
    have j (i) : Inj (g i) := by
      intro k l eq
      have e := congrArg Subtype.val eq
      simp only [g] at e
      split at e <;> split at e <;> first | exact Fin.ext (by omega) | exact ((ht i).2 e).elim | exact ((ht i).2 e.symm).elim
    have o (i) : Onto (g i) := by
      intro x
      by_cases e : x.val=s i
      · exact ⟨0,Subtype.eq e.symm⟩
      refine ⟨1,Subtype.eq ?_⟩
      change t i = x.val
      obtain ⟨a,b,_,p⟩ := two i
      have ne := (ht i).2
      rcases (p _).mp (hs i) with h|h <;> rcases (p _).mp (ht i).1 with k|k <;>
        rcases (p _).mp x.property with l|l <;> simp_all
    have pack : Same (Nat × Fin 2) (Sigma fun _ : Nat => Fin 2) :=
      ⟨fun x => ⟨x.1,x.2⟩, fun _ _ e => congrArg (fun x => (x.1,x.2)) e,
        fun x => ⟨(x.1,x.2),rfl⟩⟩
    exact (pack.compose (assemble g j o)).reverse.compose (timesFinite 1)
  · rintro ⟨r,j,_⟩
    have least (i : Nat) : ∃ x : Subtype (F i), ∀ y : Subtype (F i), r ⟨i,x⟩ ≤ r ⟨i,y⟩ := by
      obtain ⟨a,b,_,p⟩ := two i
      let u : Subtype (F i) := ⟨a,(p _).mpr (.inl rfl)⟩
      let v : Subtype (F i) := ⟨b,(p _).mpr (.inr rfl)⟩
      have pair (x : Subtype (F i)) : x=u ∨ x=v :=
        ((p _).mp x.property).imp (fun h => Subtype.eq h) (fun h => Subtype.eq h)
      rcases Nat.le_total (r ⟨i,u⟩) (r ⟨i,v⟩) with h|h
      · refine ⟨u,fun y => ?_⟩
        rcases pair y with rfl|rfl <;> first | exact Nat.le_refl _ | exact h
      · refine ⟨v,fun y => ?_⟩
        rcases pair y with rfl|rfl <;> first | exact Nat.le_refl _ | exact h
    have unique (i : Nat) : ∃ x : Subtype (F i), ∀ y : Subtype (F i), (∀ z : Subtype (F i), r ⟨i,y⟩ ≤ r ⟨i,z⟩) ↔ y=x := by
      obtain ⟨x,hx⟩ := least i
      refine ⟨x,fun y => ⟨fun hy => ?_,fun e => e.symm ▸ hx⟩⟩
      have e := j (Nat.le_antisymm (hy x) (hx y))
      exact Subtype.eq (congrArg (fun z : Sigma fun k => Subtype (F k) => z.2.val) e)
    exact ⟨fun i => (Classical.choose (unique i)).val,fun i => (Classical.choose (unique i)).property⟩

/- XII 37–40。直接路线的第二次选择。若有任意晚才初次出现的成员，
   依次取超过上一个首次时刻的最早时刻。这里将如何取得增列分开。 -/
def Fresh (D : Nat → A → Prop) (i : Nat) (x : A) :=
  D i x ∧ ∀ j, j<i → ¬D j x

theorem freshDisjoint (D : Nat → A → Prop) : Apart (Fresh D) := by
  intro i j x s t
  exact (Nat.lt_trichotomy i j).elim (fun h => (t.2 _ h s.1).elim)
    (fun h => h.elim id (fun h => (s.2 _ h t.1).elim))

theorem secondSelection {P : A → Prop} (select : Multiplicative Nat A)
    (D : Nat → A → Prop) (sub : ∀ i x, D i x → P x)
    (k : Nat → Nat) (j : Inj k) (hit : ∀ n, ∃ x, Fresh D (k n) x) :
    Reflects P := by
  obtain ⟨s,h⟩ := select (fun n => Fresh D (k n)) hit
  refine shiftRange (fun i => ⟨s i,sub _ _ (h i).1⟩) ?_
  intro i l eq
  have e : s i=s l := congrArg Subtype.val eq
  exact j (freshDisjoint D _ _ _ (h i) (e.symm ▸ h l))

def total : Nat → Nat
  | 0 => 0
  | n+1 => total n + (n+1)

theorem triangularCheck (n : Nat) : 2 * total n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,Nat.mul_add,ih,Nat.add_mul n 1 (n+1+1),Nat.mul_add n (n+1) 1]; omega

end PhilosophyLean.Russell.Book.Selections



namespace PhilosophyLean.Russell.Book.Selections
open PhilosophyLean.Russell.Book.Infinite
open PhilosophyLean.Frege PhilosophyLean.Frege.Book
universe u
variable {A : Type u}

/- XII 37–39，第 127–129 页。每个有限数各自可实现，尚未取得同时选出的子类序列。
沿用 VIII 的删点构造和 III 的归纳数。 -/
theorem arbitrarySize (n : Nat) (T : Noninductive A) :
    ∃ D, numeral A n D ∧ Included D T.val := by
  induction n generalizing T with
  | zero =>
    exact ⟨fun _ => False,(zeroClass _).mpr (fun _ h => h), fun _ h => h.elim⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := nonemptyOther T
    obtain ⟨D,d,sub⟩ := ih (removeFrom T ⟨a,ha⟩)
    have cut : without (plusPoint D a) a = D := by
      funext x
      apply propext
      exact ⟨fun h => h.1.elim id (fun e => (h.2 e).elim),fun hx => ⟨Or.inl hx,(sub x hx).2⟩⟩
    refine ⟨plusPoint D a,⟨a,Or.inr rfl,?_⟩,?_⟩
    · rw [cut]; exact d
    · intro x h
      exact h.elim (fun p => (sub x p).1) (fun e => e.symm ▸ ha)

/-- 只要求子类的上界，不先假定并集已有数值或互不相交。 -/
def AtMost (D : A → Prop) (b : Nat) :=
  ∀ n H, numeral A n H → Included H D → n ≤ b

theorem unionBound {D E : A → Prop} {b n : Nat} (d : AtMost D b)
    (e : numeral A n E) : AtMost (fun x => D x ∨ E x) (b+n) := by
  induction n generalizing E with
  | zero =>
    exact fun k H t sub => d k H t fun x h =>
      (sub x h).elim id (fun p => ((zeroClass E).mp e x p).elim)
  | succ n ih =>
    obtain ⟨a,_,e'⟩ := e
    have small := ih e'
    intro k H t sub
    have lift : Included (without H a) (fun x => D x ∨ without E a x) :=
      fun x h => (sub x h.1).elim Or.inl (fun p => Or.inr ⟨p,h.2⟩)
    by_cases ha : H a
    · cases k with
      | zero => exact Nat.zero_le _
      | succ k => exact Nat.succ_le_succ (small _ _ (Likeness.deleteAny t ha) lift)
    · exact Nat.le_succ_of_le (small k H t fun x hx =>
        lift _ ⟨hx,fun eq => ha (eq ▸ hx)⟩)

/-- 从 0 编号，D i 有 i+1 项。前 n 个类的并最多有 total n 项。 -/
def seenBefore (D : Nat → A → Prop) (n : Nat) (x : A) :=
  ∃ i, i < n ∧ D i x

theorem firstBound (D : Nat → A → Prop) (size : ∀ i, numeral A (i+1) (D i)) (n : Nat) :
    AtMost (seenBefore D n) (total n) := by
  induction n with
  | zero =>
    intro k H t sub
    cases k with
    | zero => exact Nat.le_refl _
    | succ k =>
      obtain ⟨a,ha,_⟩ := t
      obtain ⟨_,lt,_⟩ := sub a ha
      omega
  | succ n ih =>
    intro k H t sub
    apply unionBound ih (size n) k H t
    intro x hx
    obtain ⟨i,lt,p⟩ := sub x hx
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l|rfl
    · exact .inl ⟨i,l,p⟩
    · exact .inr p

/-- 不推出指定一层必定有新项。证明的是首次出现时刻的区间有界。 -/
theorem newBy (D : Nat → A → Prop) (size : ∀ i, numeral A (i+1) (D i)) (n : Nat) :
    ∃ i, n ≤ i ∧ i ≤ total n ∧ ∃ a, Fresh D i a := by
  have extra : ∃ x, D (total n) x ∧ ¬ seenBefore D n x := by
    apply Classical.byContradiction
    intro no
    exact Nat.not_succ_le_self _ (firstBound D size n _ _ (size (total n))
      fun x hx => Classical.byContradiction (fun absent => no ⟨x,hx,absent⟩))
  obtain ⟨x,hx,missing⟩ := extra
  obtain ⟨i,p,least⟩ := ObjectModel.leastWitness (P := fun i => D i x) ⟨_,hx⟩
  exact ⟨i,Nat.le_of_not_lt (fun lt => missing ⟨i,lt,p⟩),least _ hx,
    x,p,fun j lt h => Nat.not_le_of_lt lt (least j h)⟩

/-- 两次选择分别取有限子类和新成员。按最小首次时刻列举采用既有
ObjectModel 的定义，其实现用 Lean 的标准选择，故不是无选择公理的独立性证明。 -/
theorem doubleSelection (classes : Multiplicative Nat (A → Prop))
    (members : Multiplicative Nat A) (T : Noninductive A) : Reflects T.val := by
  obtain ⟨D,h⟩ := classes (fun i d => numeral A (i+1) d ∧ Included d T.val)
    (fun i => arbitrarySize (i+1) T)
  have many : ObjectModel.Unbounded (fun i => ∃ x, Fresh D i x) := by
    intro n
    obtain ⟨i,le,_,fresh⟩ := newBy D (fun i => (h i).1) n
    exact ⟨i,fresh,le⟩
  refine secondSelection members D (fun i => (h i).2) (ObjectModel.listMembers many) ?_
    (ObjectModel.listed many)
  intro i j eq
  rcases Nat.lt_trichotomy i j with lt|e|gt
  · exact (Nat.ne_of_lt (ObjectModel.rising many lt) eq).elim
  · exact e
  · exact (Nat.ne_of_lt (ObjectModel.rising many gt) eq.symm).elim

end PhilosophyLean.Russell.Book.Selections
