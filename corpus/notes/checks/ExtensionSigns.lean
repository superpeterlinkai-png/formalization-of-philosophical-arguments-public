/-! 《世界的逻辑构造》§§32–33，原页 42–44。
    X 只取准许的论元。M 是外延记号，L 是原有的谓词字母。 -/
namespace Recheck.ExtensionSigns

inductive Classes (M : Type) where
  | mark (a : M)
  | compl (a : Classes M)
  | meet (a b : Classes M)
  | join (a b : Classes M)

inductive Sentence (X M : Type) where
  | member (x : X) (a : Classes M)
  | included (a b : Classes M)
  | conj (p q : Sentence X M)
  | neg (p : Sentence X M)

/-- 目标式只留谓词应用、命题联结和对论元的一般蕴涵。 -/
inductive Plain (X L : Type) where
  | pred (a : L) (x : X)
  | neg (p : Plain X L)
  | both (p q : Plain X L)
  | either (p q : Plain X L)
  | general (p q : X → Plain X L)

variable {M L X : Type}

def holds (v : L → X → Prop) : Plain X L → Prop
  | .pred a x => v a x
  | .neg p => ¬holds v p
  | .both p q => holds v p ∧ holds v q
  | .either p q => holds v p ∨ holds v q
  | .general p q => ∀ x, holds v (p x) → holds v (q x)

def test (r : M → L) (x : X) : Classes M → Plain X L
  | .mark a => .pred (r a) x
  | .compl a => .neg (test r x a)
  | .meet a b => .both (test r x a) (test r x b)
  | .join a b => .either (test r x a) (test r x b)

def translate (r : M → L) : Sentence X M → Plain X L
  | .member x a => test r x a
  | .included a b => .general (fun x => test r x a) (fun x => test r x b)
  | .conj p q => .both (translate r p) (translate r q)
  | .neg p => .neg (translate r p)

variable {r s : M → L} {v : L → X → Prop}

def SameRange (v : L → X → Prop) (r s : M → L) :=
  ∀ a x, v (r a) x ↔ v (s a) x

-- @3210 若每个外延记号按 r 和 s 取得的谓词逐项同真，则任取准许的 x，对每个类式做归属检验的两种译文都同真。|类式用基本记号、取补、交和并递归构成。这个引理只需每处替换都满足同外延要求。
theorem membership (h : SameRange v r s) (x : X) (a : Classes M) :
    holds v (test r x a) ↔ holds v (test s x a) := by
  induction a with
  | mark a => exact h a x
  | compl _ i => exact not_congr i
  | meet _ _ i j => exact and_congr i j
  | join _ _ i j => exact or_congr i j

-- @3210 任取记号的译法 r 和类式 a、b，包含句的译文成立当且仅当每个通过 a 的归属检验的准许论元也通过 b 的检验。|此处依 §32 把 ⊂ 读作一般蕴涵，容许两个谓词同外延。
theorem general (v : L → X → Prop) (r : M → L) (a b : Classes M) :
    holds v (translate r (.included a b)) ↔
      ∀ x, holds v (test r x a) → holds v (test r x b) := Iff.rfl

-- @3210 若 r、s 为每个记号选的谓词逐项同真，则每个句子的两种译文在 v 下同真。|可用句式为归属、包含及其合取和否定。证明对句式递归，未先给外延记号单独的指称。
theorem invariant (h : SameRange v r s) (p : Sentence X M) :
    holds v (translate r p) ↔ holds v (translate s p) := by
  induction p with
  | member x a => exact membership h x a
  | included a b =>
    rw [general, general]
    exact forall_congr' fun x => imp_congr (membership h x a) (membership h x b)
  | conj _ _ i j => exact and_congr i j
  | neg _ i => exact not_congr i

-- @3210 对固定的 v、r、s，所有句子的两种译文同真，当且仅当每个记号在两种译法中所得谓词逐项同真。|必要方向只需每个基本归属句都在可用句式内。这是对所列语法的反推。
theorem exactCondition (v : L → X → Prop) (r s : M → L) :
    (∀ p, holds v (translate r p) ↔ holds v (translate s p)) ↔ SameRange v r s :=
  ⟨fun h a x => h (.member x (.mark a)), invariant⟩

-- @3210 对任意解释 v 和译法 r，把任一类式 a 放在包含号两端，所得句子的译文总成立。|用同一个类检验包含号是否暗中加入真包含。
theorem reflexive (v : L → X → Prop) (r : M → L) (a : Classes M) :
    holds v (translate r (.included a a)) := fun _ hx => hx

/-- 在大一点的对象域 U 中，先有准入依据才可读归属句。 -/
def admitted {U : Type} {ok : U → Prop} (v : L → Subtype ok → Prop)
    (r : M → L) (a : Classes M) (x : U) :=
  ∃ h : ok x, holds v (translate r (.member ⟨x,h⟩ a))

-- @3207 给定准入条件、论元域内的谓词解释 v 和译法 r，若类式 a 的归属检验在域内逐项满足排中律，则任取大域中的 x，x 属于 a 与其补类之并当且仅当 x 准许代入。|§33 第 44 页。准入条件外的项不能作检验。排中条件只对准入后这一个类式的检验提出。
theorem sphere {U : Type} {ok : U → Prop} (v : L → Subtype ok → Prop) (r : M → L)
    (a : Classes M) (dec : ∀ y, holds v (test r y a) ∨ ¬holds v (test r y a)) (x : U) :
    admitted v r (.join a (.compl a)) x ↔ ok x :=
  ⟨fun ⟨h,_⟩ => h, fun h => ⟨h,dec ⟨x,h⟩⟩⟩

-- @3207 若 x 不准代入，任给域内的解释 v、译法 r 和类式 a，x 既不以准许的论元身份属于 a，也不以此身份属于 a 的补类。|结论否定的是存在一项准入证明使归属检验成立。句中的谓词没有在域外取假。
theorem outside {U : Type} {ok : U → Prop} (v : L → Subtype ok → Prop) (r : M → L)
    (a : Classes M) (x : U) (h : ¬ok x) :
    ¬admitted v r a x ∧ ¬admitted v r (.compl a) x :=
  ⟨fun ⟨i,_⟩ => h i,fun ⟨i,_⟩ => h i⟩

inductive Word where
  | human
  | rationalAnimal
  | featherlessBiped

inductive Mark where
  | me

def fromWord (w : Word) : Mark → Word := fun _ => w
def exampleOf (d : X) : Sentence X Mark := .member d (.mark .me)

-- @3210 用「人」「有理性的动物」「无羽的两足动物」分别译唯一的记号 me 时，d ε me 分别译成相应谓词直接用于 d 的式子。|三项等式只按语法展开，不要求谓词恰好适用于同一批对象。
theorem threeVersions (d : X) :
    translate (fromWord .human) (exampleOf d) = .pred .human d ∧
    translate (fromWord .rationalAnimal) (exampleOf d) = .pred .rationalAnimal d ∧
    translate (fromWord .featherlessBiped) (exampleOf d) = .pred .featherlessBiped d :=
  ⟨rfl,rfl,rfl⟩

-- @3210 任给词项解释，假定「人」逐项与「有理性的动物」等值，也逐项与「无羽的两足动物」等值。对每个只用 me 作基本记号的句子，按「人」翻译的句子与分别按另两个词翻译的句子真值相同。|§33 明说为举例而假定。此处保留两项假定，不作生物学断言。
theorem threeReadings (v : Word → X → Prop)
    (h : ∀ x, v .human x ↔ v .rationalAnimal x)
    (j : ∀ x, v .human x ↔ v .featherlessBiped x) (p : Sentence X Mark) :
    (holds v (translate (fromWord .human) p) ↔ holds v (translate (fromWord .rationalAnimal) p)) ∧
    (holds v (translate (fromWord .human) p) ↔ holds v (translate (fromWord .featherlessBiped) p)) :=
  ⟨invariant (fun _ => h) p,invariant (fun _ => j) p⟩

-- @3210 给定 d，把同一句 d ε me 分别用「人」与「无羽的两足动物」回译，所得两个式子不相等。|检验的是式子的字面身份。两种谓词满足同外延假定时，字面差异仍在。
theorem different (d : X) :
    translate (fromWord .human) (exampleOf d) ≠
      translate (fromWord .featherlessBiped) (exampleOf d) := by
  intro eq
  change Plain.pred .human d = Plain.pred Word.featherlessBiped d at eq
  cases eq

/-- §32 页 43 在包含句中只替换一处时，两端可各自另选谓词。 -/
def implication (a b : L) : Plain X L :=
  .general (fun x => .pred a x) (fun x => .pred b x)

-- @3210 若 a 与 c、b 与 d 各自适用于完全相同的论元，则从 a 到 b 的一般蕴涵成立，当且仅当从 c 到 d 的一般蕴涵成立。|只换一端时，另一端取原谓词。即便两边原是同一谓词，也可在两处各选一个同外延的替代词。
theorem separateChoices (v : L → X → Prop) (a b c d : L)
    (left : ∀ x, v a x ↔ v c x) (right : ∀ x, v b x ↔ v d x) :
    holds v (implication a b) ↔ holds v (implication c d) :=
  ⟨fun h x hx => (right x).mp (h x ((left x).mpr hx)),
   fun h x hx => (right x).mpr (h x ((left x).mp hx))⟩

-- @3210 若每项是人当且仅当它是有理性的动物，且每项是人当且仅当它是无羽的两足动物，则每个有理性的动物都是无羽的两足动物。|把 me ⊂ me 两处分别还原。这里的论元只取同一论域 X 中的项。
theorem twoPlaces (v : Word → X → Prop)
    (h : ∀ x, v .human x ↔ v .rationalAnimal x)
    (j : ∀ x, v .human x ↔ v .featherlessBiped x) :
    holds v (implication .rationalAnimal .featherlessBiped) :=
  (separateChoices v .human .human .rationalAnimal .featherlessBiped h j).mp
    (reflexive v (fromWord .human) (.mark .me))

/- §37，一个整体可有几种分解。 -/
namespace Whole

variable {W I U : Type}

def corresponds (pieces : W → I → X → Prop) (k : X → Prop) (w : W) :=
  ∃ i, ∀ x, k x ↔ pieces w i x

def sameParts (pieces : W → I → X → Prop) :=
  ∀ w z i j, (∀ x, pieces w i x ↔ pieces z j x) → w = z

theorem atMostOne {pieces : W → I → X → Prop} (h : sameParts pieces)
    {k : X → Prop} {w z : W}
    (a : corresponds pieces k w) (b : corresponds pieces k z) : w = z := by
  obtain ⟨i,ai⟩ := a
  obtain ⟨j,bj⟩ := b
  exact h w z i j fun x => (ai x).symm.trans (bj x)

inductive Cut where
  | limbs
  | cells
  | atoms

/-- 在同一比较域 U 中试作同一性判断。 -/
def Identity (view : Cut → X → Prop) (asObject : (X → Prop) → U) (dog : U) (i : Cut) :=
  asObject (view i) = dog

def distinguishes (view : Cut → X → Prop) (asObject : (X → Prop) → U) :=
  ∀ i j, asObject (view i) = asObject (view j) → ∀ x, view i x ↔ view j x

def diverse (view : Cut → X → Prop) :=
  ∀ i j, i ≠ j → ∃ x, ¬ (view i x ↔ view j x)

variable {view : Cut → X → Prop} {asObject : (X → Prop) → U} {dog : U}

theorem noTwo (d : diverse view) (e : distinguishes view asObject)
    {i j : Cut} (a : Identity view asObject dog i) (b : Identity view asObject dog j) :
    i = j := by
  by_cases h : i = j
  · exact h
  obtain ⟨x,hx⟩ := d i j h
  exact (hx (e i j (Eq.trans a (Eq.symm b)) x)).elim

theorem notAll (d : diverse view) (e : distinguishes view asObject) (dog : U) :
    ¬∀ i, Identity view asObject dog i := by
  intro h
  have impossible := noTwo d e (h .limbs) (h .cells)
  cases impossible

/-- 把三种分解等格用于同一性判断，要求换一种分解后仍可作出该同一性判断。 -/
def alike (view : Cut → X → Prop) (asObject : (X → Prop) → U) (dog : U) :=
  ∀ i j, Identity view asObject dog i → Identity view asObject dog j

theorem none (d : diverse view) (e : distinguishes view asObject)
    (a : alike view asObject dog) (i : Cut) : ¬Identity view asObject dog i :=
  fun h => notAll d e dog (fun j => a i j h)

def singlePart (i x : Cut) := x = i

theorem oneCandidate :
    diverse singlePart ∧ distinguishes singlePart id ∧
    Identity singlePart id (singlePart .limbs) .limbs ∧
    ¬alike singlePart id (singlePart .limbs) := by
  have d : diverse singlePart :=
    fun i _ ne => ⟨i,fun h => ne (h.mp rfl)⟩
  have e : distinguishes singlePart id :=
    fun _ _ eq _ => Iff.of_eq (congrFun eq _)
  exact ⟨d,e,rfl,fun h => none d e h .limbs rfl⟩

end Whole
end Recheck.ExtensionSigns
