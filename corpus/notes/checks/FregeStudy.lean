namespace Recheck.FregeStudy

/- 《算术基本规律》卷二，后记第 262 页右栏及第 263 页左栏。
   只比较一对概念 P、Q 和各自所取的外延 a、b，无须给全部概念派对象。 -/
variable {X : Type}

/-- 文字中的两个从句分别排除本方向出发的那个概念的外延。 -/
def wording (P Q : X → Prop) (a b : X) :=
  (∀ x, x ≠ a → P x → Q x) ∧ (∀ x, x ≠ b → Q x → P x)

/-- 印式 V′ 在概念上的取值条件。 -/
def displayed (P Q : X → Prop) (a b : X) :=
  ∀ x, x ≠ a → x ≠ b → (P x ↔ Q x)

/-- 前一检验能给出后一检验。两处外延已同一时，后一检验也能给出前一检验。 -/
theorem comparison (P Q : X → Prop) (a b : X) :
    (wording P Q a b → displayed P Q a b) ∧
    (a = b → displayed P Q a b → wording P Q a b) := by
  refine ⟨fun h x u v => ⟨h.1 x u, h.2 x v⟩, ?_⟩
  rintro rfl h
  exact ⟨fun x u => (h x u u).mp, fun x u => (h x u u).mpr⟩

/-- 尚未断定 a = b 时，两种取值条件并不等价。让 P 只收 b，Q 为空。 -/
theorem beforeEquality (a b : X) (ne : a ≠ b) :
    displayed (fun x => x = b) (fun _ => False) a b ∧
    ¬ wording (fun x => x = b) (fun _ => False) a b :=
  ⟨fun _ _ v => ⟨v,False.elim⟩, fun h => h.1 b (Ne.symm ne) rfl⟩

/-- 卷一 §10 给真和假的两条约定都在卷二后记第 263 页保留。
    只要 P、Q 各自只收自己的外延，两种检验就都通过。
    若外延相异，印式右边推出相等的这一向已与约定冲突。 -/
theorem singletonClash (P Q : X → Prop) (a b : X) (ne : a ≠ b)
    (soleP : ∀ x, P x ↔ x = a) (soleQ : ∀ x, Q x ↔ x = b) :
    wording P Q a b ∧ displayed P Q a b ∧
    ¬ (wording P Q a b → a = b) ∧ ¬ (displayed P Q a b → a = b) := by
  have w : wording P Q a b :=
    ⟨fun x n h => False.elim (n ((soleP x).mp h)),
     fun x n h => False.elim (n ((soleQ x).mp h))⟩
  have d := (comparison P Q a b).1 w
  exact ⟨w,d,fun rule => ne (rule w),fun rule => ne (rule d)⟩

/-- 只保留 Va 与 V′b、V′c，在所有这类单件概念之间都成立。
    不引进空概念的外延，也不量化到任一别种概念。 -/
theorem retainedDirections (a b : X) :
    ((∀ x, x = a ↔ x = b) → a = b) ∧
    (a = b → ∀ x, x ≠ a → (x = a ↔ x = b)) ∧
    (a = b → ∀ x, x ≠ b → (x = a ↔ x = b)) := by
  exact ⟨fun h => (h a).mp rfl, fun e x _ => by rw [e], fun e x _ => by rw [e]⟩

/- 《为算术奠基的新尝试》遗稿英译第 280–281 页。M l a b 表示 a、b 关于 l 对称。
   以下只沿原文各句的充分条件前进，不用任何定义的逆向。 -/
variable {L : Type} (M : L → X → X → Prop)

def onLine (p : X) (l : L) := M l p p

def symmetric (a b c d e f : X) := ∃ l, M l a d ∧ M l b e ∧ M l c f

def congruent (a b c p q r : X) :=
  ∃ d e f, symmetric M a b c d e f ∧ symmetric M d e f p q r

def collinear (u v w : X) :=
  ∃ k, onLine M u k ∧ onLine M v k ∧ onLine M w k

def parallel (l m : L) :=
  ∃ u v w, M l u v ∧ M m v w ∧ collinear M u v w

def intersection (p : X) (l m : L) :=
  onLine M p l ∧ onLine M p m ∧ l ≠ m

def similar (o a b p q r : X) :=
  ∃ (i j l m : L) (c d : X),
    intersection M a i l ∧ intersection M c i m ∧
    intersection M b j l ∧ intersection M d j m ∧
    parallel M l m ∧ intersection M o i j ∧
    o ≠ a ∧ o ≠ b ∧ o ≠ c ∧ congruent M o c d p q r

def represents (o a p q r b : X) := similar M o a b p q r

/-- F.6 不限相邻两点相异时，只要第一轴上有一点，可以把它关于第二轴
    反射，并且这两点同在一条直线上，两轴便通过检验。 -/
theorem fixedFirst (l m k : L) (v w : X) (fixed : onLine M v l) (image : M m v w)
    (start : onLine M v k) (finish : onLine M w k) : parallel M l m :=
  ⟨v,v,w,fixed,image,k,start,start,finish⟩

/-- 若任一轴上有点，任一点能对任一轴反射，任意两点同在某条直线上，
    在上述读法下每一对轴都通过 F.6。 -/
theorem anyAxes (hasPoint : ∀ l, ∃ v, onLine M v l)
    (reflect : ∀ m v, ∃ w, M m v w)
    (join : ∀ v w, ∃ k, onLine M v k ∧ onLine M w k) (l m : L) :
    parallel M l m := by
  obtain ⟨v,fixed⟩ := hasPoint l
  obtain ⟨w,image⟩ := reflect m v
  obtain ⟨k,h,g⟩ := join v w
  exact fixedFirst M l m k v w fixed image h g

/-- 若要求两次反射都移动点，在通常的垂直平分线性质下可得一条共同垂线。
    垂直平分线性质在这里是明列的几何前提。 -/
theorem commonNormal (perp : L → L → Prop)
    (bisect : ∀ l k u v, M l u v → u ≠ v →
      onLine M u k → onLine M v k → perp l k)
    (l m : L) (u v w : X) (s : M l u v) (t : M m v w)
    (uv : u ≠ v) (vw : v ≠ w) (col : collinear M u v w) :
    ∃ k, perp l k ∧ perp m k := by
  obtain ⟨k,a,b,c⟩ := col
  exact ⟨k,bisect l k u v s uv a b, bisect m k v w t vw b c⟩

/- 验算下述有限构形。点用整数坐标，直线只给出本次用到的六条。
   反射只检查给定的一对点，未假定每条轴都把整个整点格映回自身。 -/
abbrev Pt := Int × Int

inductive Axis where
  | horizontal | vertical | first | second | target | through
  deriving DecidableEq

open Axis

/-- 每个名字给出直线 a x + b y = c 的三个系数。 -/
def coeff : Axis → Int × Int × Int
  | horizontal => (0,1,0)
  | vertical => (1,0,0)
  | first => (2,1,2)
  | second => (3,1,3)
  | target => (1,1,5)
  | through => (-1,1,-1)

/-- 中点在轴上，点差与法向量平行。 -/
abbrev mirror (l : Axis) (x y : Pt) :=
  let (a,b,c) := coeff l
  a * (x.1 + y.1) + b * (x.2 + y.2) = 2 * c ∧
  a * (y.2 - x.2) = b * (y.1 - x.1)

abbrev O : Pt := (0,0)
abbrev A : Pt := (1,0)
abbrev C : Pt := (5,0)
abbrev D : Pt := (0,5)

theorem nonparallel :
    intersection mirror (-3,8) first target ∧ intersection mirror (-1,6) second target ∧
    parallel mirror first target ∧ parallel mirror second target := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold intersection onLine
    decide
  · unfold intersection onLine
    decide
  · apply fixedFirst mirror first target through A (5,4) <;> (try unfold onLine) <;> decide
  · apply fixedFirst mirror second target through A (5,4) <;> (try unfold onLine) <;> decide

/-- 两次用同一横轴反射，三点先到下方的像，再回到自身。 -/
theorem twice : congruent mirror O C D O C D := by
  refine ⟨O, C, (0,-5), ⟨horizontal,?_⟩, ⟨horizontal,?_⟩⟩ <;> decide

/-- 两个不同点都满足 F.9 中同一对有向线段的比。每个三角形的三个顶点
    不共线，重复的点只出现在 F.6 的辅助构造里。 -/
theorem twoRepresentatives :
    O ≠ A ∧ represents mirror O A O C D (0,2) ∧
    represents mirror O A O C D (0,3) ∧ (0,2) ≠ ((0,3) : Pt) := by
  refine ⟨by decide,?_,?_,by decide⟩
  · exact ⟨horizontal,vertical,first,target,C,D,by unfold intersection onLine; decide,
      by unfold intersection onLine; decide, by unfold intersection onLine; decide,
      by unfold intersection onLine; decide,nonparallel.2.2.1,
      by unfold intersection onLine; decide, by decide, by decide, by decide, twice⟩
  · exact ⟨horizontal,vertical,second,target,C,D,by unfold intersection onLine; decide,
      by unfold intersection onLine; decide, by unfold intersection onLine; decide,
      by unfold intersection onLine; decide,nonparallel.2.2.2,
      by unfold intersection onLine; decide, by decide, by decide, by decide, twice⟩

/- 〈论几何学基础〉1906 年第三篇第 426–429 页，试行一段词表替换。
   取含专名、一阶一元概念词、同一和条件句的片段。 -/
namespace Vocabulary
variable {Name Concept : Type}

inductive Sentence (Name Concept : Type) where
  | isA (p : Concept) (n : Name)
  | same (a b : Name)
  | impliesThat (s t : Sentence Name Concept)

open Sentence

/-- 右栏保留同一、断定某物落在某概念下的形式以及条件句的结合方式。 -/
def translate (f : Name → Name) (g : Concept → Concept) :
    Sentence Name Concept → Sentence Name Concept
  | isA p n => isA (g p) (f n)
  | same a b => same (f a) (f b)
  | impliesThat s t => impliesThat (translate f g s) (translate f g t)

inductive Proof (H : Sentence Name Concept → Prop) : Sentence Name Concept → Prop where
  | premise {s} : H s → Proof H s
  | self (a : Name) : Proof H (same a a)
  | change {a b p} : Proof H (same a b) → Proof H (isA p a) → Proof H (isA p b)
  | apply {s t} : Proof H (impliesThat s t) → Proof H s → Proof H t

/-- 逐步转写。此方向只需每次把同一词换成同一词，不必有反向词表。 -/
theorem transfer {H K : Sentence Name Concept → Prop} {s : Sentence Name Concept}
    (f : Name → Name) (g : Concept → Concept) (link : ∀ t, H t → K (translate f g t))
    (d : Proof H s) : Proof K (translate f g s) := by
  induction d with
  | premise h => exact .premise (link _ h)
  | self a => exact .self (f a)
  | change _ _ x y => exact .change x y
  | apply _ _ x y => exact .apply x y

def holds (n : Name → X) (p : Concept → X → Prop) : Sentence Name Concept → Prop
  | isA c a => p c (n a)
  | same a b => n a = n b
  | impliesThat s t => holds n p s → holds n p t

theorem sound {K : Sentence Name Concept → Prop} {t : Sentence Name Concept}
    (n : Name → X) (p : Concept → X → Prop) (valid : ∀ s, K s → holds n p s)
    (d : Proof K t) : holds n p t := by
  induction d with
  | premise h => exact valid _ h
  | self _ => exact Eq.refl _
  | @change a b c _ _ eq hp => exact Eq.mp (congrArg (p c) eq) hp
  | apply _ _ x y => exact x y

/-- 若右栏原有各前提的译句真，结论的译句假，左栏没有此片段的证明。 -/
theorem independent {H : Sentence Name Concept → Prop} {s : Sentence Name Concept}
    (f : Name → Name) (g : Concept → Concept) (n : Name → X) (p : Concept → X → Prop)
    (given : ∀ t, H t → holds n p (translate f g t))
    (fails : ¬ holds n p (translate f g s)) : ¬ Proof H s := by
  intro d
  have e : Proof (holds n p) (translate f g s) := transfer f g given d
  exact fails (sound n p (fun _ h => h) e)

/-- 另作检验。用对象作专名，任一一元性质作概念词，试让 R 解释同一。 -/
def readAs (R : X → X → Prop) : Sentence X (X → Prop) → Prop
  | isA c a => c a
  | same a b => R a b
  | impliesThat s t => readAs R s → readAs R t

/-- 若在这样丰富的词项下保住前提为真的每份证明，R 恰须是同一。
    由 R a b 到 a = b 用了只收 a 的概念。相反一向只需自同一。 -/
theorem identityForced (R : X → X → Prop)
    (safe : ∀ H s, (∀ t, H t → readAs R t) → Proof H s → readAs R s)
    (a b : X) : R a b ↔ a = b := by
  constructor
  · intro h
    have e : Proof (readAs R) (same a b) := .premise h
    have p : Proof (readAs R) (isA (fun x => a = x) a) := .premise (Eq.refl a)
    exact safe _ _ (fun _ i => i) (.change e p)
  · rintro rfl
    exact safe (fun _ => False) (same a a) (fun _ h => False.elim h) (.self a)

end Vocabulary
end Recheck.FregeStudy
