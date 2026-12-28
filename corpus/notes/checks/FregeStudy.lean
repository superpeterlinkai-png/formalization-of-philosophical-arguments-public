namespace Recheck.FregeStudy

/- 《算术基本规律》卷二，后记第 262 页右栏及第 263 页左栏。
   只比较一对概念 P、Q 和各自所取的外延 a、b，无须给全部概念派对象。 -/
variable {X : Type}

/-- 文字中的两个从句分别排除本方向出发的那个概念的外延。 -/
def wording (P Q : X → Prop) (a b : X) :=
  (∀ x, x ≠ a → P x → Q x) ∧ (∀ x, x ≠ b → Q x → P x)

/-- 印式 V′ 等号右方。限于概念，以落入条件等价表示两个真值相同。 -/
def printed (P Q : X → Prop) (a b : X) :=
  ∀ x, ¬(x ≠ b → x = a) → (P x ↔ Q x)

def displayed (P Q : X → Prop) (a b : X) :=
  ∀ x, x ≠ a → x ≠ b → (P x ↔ Q x)

/-- 两条短否定划各有自己的辖域。用经典否定化简这整个条件。 -/
theorem twoNegationStrokes (P Q : X → Prop) (a b : X) :
    printed P Q a b ↔ displayed P Q a b := by
  constructor
  · exact fun h x u v => h x (fun k => u (k v))
  · intro h x n
    have u : x ≠ a := fun e => n (fun _ => e)
    have v : x ≠ b := Classical.byContradiction fun e => n (fun y => False.elim (e y))
    exact h x u v

/-- 第 262 页右栏的两个从句，在 a 与 b 相异时还各留一个方向。 -/
theorem exceptionClauses (P Q : X → Prop) (a b : X) :
    wording P Q a b ↔
    printed P Q a b ∧ (b ≠ a → P b → Q b) ∧ (a ≠ b → Q a → P a) := by
  constructor
  · intro h
    have d : displayed P Q a b := fun x u v => ⟨h.1 x u,h.2 x v⟩
    exact ⟨(twoNegationStrokes _ _ _ _).mpr d,h.1 b,h.2 a⟩
  · rintro ⟨k,f,g⟩
    have d := (twoNegationStrokes _ _ _ _).mp k
    constructor
    · intro x u
      by_cases e : x = b
      · subst x; exact f u
      · exact (d x u e).mp
    · intro x v
      by_cases e : x = a
      · subst x; exact g v
      · exact (d x e v).mpr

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
  have d := (twoNegationStrokes _ _ _ _).mp ((exceptionClauses _ _ _ _).mp w).1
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

/- F.6–10。另读相邻辅助点两两相异的情形。以下全是条件证明。
   用已有的平面复坐标复核 F.10，不能把这种办法用于从头引进复数。
   z x y 为有向线段的坐标。反射线 l 的方向给出一个非零系数 factor l，
   两端都按 l 反射，使 z 变为 factor l 乘其共轭。 -/
structure Coordinates (M : L → X → X → Prop) (K : Type) where
  z : X → X → K
  zero : K
  sub : K → K → K
  mul : K → K → K
  bar : K → K
  factor : L → K
  vecSub : ∀ o a b, z a b = sub (z o b) (z o a)
  reverseVec : ∀ a b, z b a = sub zero (z a b)
  vecZero : ∀ a b, z a b = zero ↔ a = b
  subZero : ∀ a b, sub a b = zero ↔ a = b
  switch : ∀ a b c d, sub a b = sub c d → sub a c = sub b d
  comm : ∀ a b, mul a b = mul b a
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  cancel : ∀ a b c, a ≠ zero → mul a b = mul a c → b = c
  nzMul : ∀ a b, a ≠ zero → b ≠ zero → mul a b ≠ zero
  zeroMul : ∀ b, mul zero b = zero
  mulSub : ∀ a b c, mul a (sub b c) = sub (mul a b) (mul a c)
  subMul : ∀ a b c, mul (sub a b) c = sub (mul a c) (mul b c)
  barSub : ∀ a b, bar (sub a b) = sub (bar a) (bar b)
  barMul : ∀ a b, bar (mul a b) = mul (bar a) (bar b)
  barBar : ∀ a, bar (bar a) = a
  nzBar : ∀ a, a ≠ zero → bar a ≠ zero
  nzFactor : ∀ l, factor l ≠ zero
  crossing : ∀ p i l, intersection M p i l → factor i ≠ factor l
  flip : ∀ l a b, M l a b → M l b a
  reflect : ∀ l a b c d, M l a c → M l b d → z c d = mul (factor l) (bar (z a b))

def moved (l m : L) :=
  ∃ u v w, M l u v ∧ M m v w ∧ collinear M u v w ∧ u ≠ v ∧ v ≠ w

def representsWithMovement (o a p q r b : X) :=
  ∃ (i j l m : L) (c d : X),
    intersection M a i l ∧ intersection M c i m ∧
    intersection M b j l ∧ intersection M d j m ∧
    moved M l m ∧ intersection M o i j ∧
    o ≠ a ∧ o ≠ b ∧ o ≠ c ∧ congruent M o c d p q r

variable {K : Type} (T : Coordinates M K)

/-- F.6、F.8。两对辅助点均相异，便可各消去一条非零线段的共轭。
    得 l、m 的反射系数相同。再用 A 为 i、l 的交点得出两对截距的比例式。 -/
theorem parallelIntercepts {i j l m : L} {o a b c d : X}
    (al : intersection M a i l) (cm : intersection M c i m)
    (bl : intersection M b j l) (dm : intersection M d j m)
    (motion : moved M l m) (meet : intersection M o i j) :
    T.mul (T.z o a) (T.z o d) = T.mul (T.z o b) (T.z o c) := by
  have on (s : L) (x y : X) (xs : onLine M x s) (ys : onLine M y s) :
      T.z x y = T.mul (T.factor s) (T.bar (T.z x y)) := T.reflect s x y x y xs ys
  have normal (s k : L) (x y : X) (xy : M s x y) (ne : x ≠ y)
      (xk : onLine M x k) (yk : onLine M y k) :
      T.factor s = T.sub T.zero (T.factor k) := by
    apply T.cancel (T.bar (T.z x y)) _ _ (T.nzBar _ (fun e => ne ((T.vecZero _ _).mp e)))
    rw [T.comm _ (T.factor s),T.comm _ (T.sub _ _),T.subMul,T.zeroMul,
      ← on k x y xk yk, ← T.reflect s x y y x xy (T.flip _ _ _ xy),T.reverseVec x y]
  obtain ⟨u,v,w,uv,vw,⟨k,uk,vk,wk⟩,du,dv⟩ := motion
  have same := (normal l k u v uv du uk vk).trans (normal m k v w vw dv vk wk).symm
  have cut (s : L) (x y : X) (xi : intersection M x i s) (yj : intersection M y j s) :
      T.mul (T.sub (T.factor j) (T.factor s)) (T.bar (T.z o y)) =
      T.mul (T.sub (T.factor i) (T.factor s)) (T.bar (T.z o x)) := by
    have h := on s x y xi.2.1 yj.2.1
    rw [T.vecSub o x y,T.barSub,T.mulSub] at h
    rw [T.subMul,T.subMul,← on j o y meet.2.1 yj.1,← on i o x meet.1 xi.1]
    exact T.switch _ _ _ _ h
  have ab := cut l a b al bl
  have cd := cut m c d cm dm
  rw [← same] at cd
  have ne : T.sub (T.factor i) (T.factor l) ≠ T.zero :=
    fun e => T.crossing a i l al ((T.subZero _ _).mp e)
  have h : T.mul (T.bar (T.z o a)) (T.bar (T.z o d)) =
      T.mul (T.bar (T.z o b)) (T.bar (T.z o c)) := by
    apply T.cancel _ _ _ ne
    rw [← T.assoc,← ab,T.assoc,T.comm (T.bar (T.z o b)) (T.bar (T.z o d)),
      ← T.assoc,cd,T.assoc,T.comm (T.bar (T.z o c)) (T.bar (T.z o b))]
  have e := congrArg T.bar h
  simpa only [T.barMul,T.barBar] using e

/-- F.2–4。连续两次轴反射，两个共轭互相抵消，三角形上两条有向线段
    的坐标都乘上同一个非零因子。 -/
theorem sameFactorForTwoSides {o c d p q r : X} (h : congruent M o c d p q r) :
    ∃ t, t ≠ T.zero ∧ T.z p q = T.mul t (T.z o c) ∧ T.z p r = T.mul t (T.z o d) := by
  obtain ⟨x,y,w,⟨i,ox,cy,dw⟩,⟨j,xp,yq,wr⟩⟩ := h
  refine ⟨T.mul (T.factor j) (T.bar (T.factor i)),T.nzMul _ _ (T.nzFactor j)
    (T.nzBar _ (T.nzFactor i)),?_,?_⟩
  · rw [T.reflect j x y p q xp yq,T.reflect i o c x y ox cy,T.barMul,T.barBar,T.assoc]
  · rw [T.reflect j x w p r xp wr,T.reflect i o d x w ox dw,T.barMul,T.barBar,T.assoc]

/-- 在以上坐标条件下，以两次反射都移动辅助点的构图代表同一个比，
    OA、PQR 固定，则所得 B 唯一。只证唯一性，未断言每一比都有这种构图。 -/
theorem uniquenessWithMovedPoints (o a p q r : X) (T : Coordinates M K) :
    (∀ b, representsWithMovement M o a p q r b →
      T.z p q ≠ T.zero ∧ T.mul (T.z o a) (T.z p r) = T.mul (T.z o b) (T.z p q)) ∧
    (∀ b e, representsWithMovement M o a p q r b →
      representsWithMovement M o a p q r e → e = b) := by
  have equation (b : X) (w : representsWithMovement M o a p q r b) :
      T.z p q ≠ T.zero ∧ T.mul (T.z o a) (T.z p r) = T.mul (T.z o b) (T.z p q) := by
    obtain ⟨i,j,l,m,c,d,al,cm,bl,dm,move,meet,_,_,oc,h⟩ := w
    have cut := parallelIntercepts M T al cm bl dm move meet
    obtain ⟨t,nz,pq,pr⟩ := sameFactorForTwoSides M T h
    rw [pq,pr]
    refine ⟨T.nzMul _ _ nz (fun e => oc ((T.vecZero _ _).mp e)),?_⟩
    rw [← T.assoc,T.comm (T.z o a) t,T.assoc,cut,← T.assoc,T.comm t (T.z o b),T.assoc]
  refine ⟨equation,?_⟩
  intro b e h g
  have coord : T.z o e = T.z o b := by
    apply T.cancel _ _ _ (equation b h).1
    rw [T.comm,T.comm (T.z p q) (T.z o b),← (equation e g).2,(equation b h).2]
  apply (T.vecZero e b).mp
  rw [T.vecSub o e b]
  exact (T.subZero _ _).mpr coord.symm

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
