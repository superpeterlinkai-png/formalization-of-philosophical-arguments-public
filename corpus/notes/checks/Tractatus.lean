import PhilosophyLean.LanguageConstruction

/-!
# 《逻辑哲学论》读数、句式和推断的校核

分别见 notes/Tractatus.md 与 notes/Tractatus.tsv。每节另列现代重构所加的约定。
-/

namespace Recheck.Tractatus

open PhilosophyLean.Wittgenstein PhilosophyLean.Tractatus PhilosophyLean.TractatusReview

variable {A I O : Type}

/-- 2.0211–12。只取「有义则 q 真」一个方向。给定一次落空就能指出具体位置。 -/
theorem necessaryOnly (hasSense : (A → Bool) → Prop) (q : Formula A)
    (needs : ∀ v, hasSense v → Ground q v) (fails : ∃ v, ¬ Ground q v) :
    ∃ v, ¬ hasSense v := by
  obtain ⟨v,h⟩ := fails
  exact ⟨v,fun hv => h (needs v hv)⟩

/-- 2.0201，3.24。描述失实的这一处直接给出假例。若另有同真处，合取仍可真可假。 -/
theorem falseWithSense (q p : Formula A) (w : A → Bool) (h : ¬ Ground q w) :
    eval w (both q p) = false ∧ (Bipolar (both q p) ↔ ∃ u, Ground q u ∧ Ground p u) := by
  refine ⟨PhilosophyLean.TractatusForm.failedDescription q p w h, ?_, ?_⟩
  · exact fun ⟨⟨u,t⟩,_⟩ => ⟨u,(bothGround q p u).mp t⟩
  · rintro ⟨u,t⟩
    exact ⟨⟨u,(bothGround q p u).mpr t⟩,w,fun e => h ((bothGround q p w).mp e).1⟩

/-! 2.02331。求能把 a 唯一挑出的有限句的充要条件。保留原库的四种构式。
语法中没有无参数的恒真句。下文在需要处明确给一项 i。 -/
def used : Formula I → List I
  | .atom i => [i]
  | .neg p => used p
  | .disj p q | .nor p q => used p ++ used q

theorem determinedByUsed (p : Formula I) (v w : I → Bool)
    (h : ∀ i, i ∈ used p → v i = w i) : eval v p = eval w p := by
  induction p with
  | atom i => exact h i (by simp [used])
  | neg p ih => simp only [eval,ih h]
  | disj p q ih ik | nor p q ih ik =>
    have a := ih (fun i m => h i (List.mem_append_of_mem_left (used q) m))
    have b := ik (fun i m => h i (List.mem_append_of_mem_right (used p) m))
    simp only [eval,a,b]

def occursFirst : Formula I → I
  | .atom i => i
  | .neg p | .disj p _ | .nor p _ => occursFirst p

def matchAt (v : I → Bool) (i : I) : Formula I :=
  if v i then .atom i else .neg (.atom i)

/-- 用最先给出的指标和有限补表逐项核对，容许重复。 -/
def profile (v : I → Bool) (i : I) : List I → Formula I
  | [] => matchAt v i
  | j::js => both (matchAt v j) (profile v i js)

theorem bitCheck (v w : I → Bool) (i : I) :
    Ground (matchAt v i) w ↔ w i = v i := by
  cases h : v i <;> cases e : w i <;> simp [matchAt,Ground,eval,h,e]

theorem together (p q : Formula I) (v : I → Bool) :
    Ground (both p q) v ↔ Ground p v ∧ Ground q v := by
  cases e : eval v p <;> cases h : eval v q <;> simp [both,Ground,eval,h,e]

theorem profileCheck (v w : I → Bool) (i : I) (js : List I) :
    Ground (profile v i js) w ↔ w i = v i ∧ ∀ j, j ∈ js → w j = v j := by
  induction js with
  | nil => simp [profile,bitCheck]
  | cons j js ih =>
    rw [profile,together,bitCheck,ih]
    simp only [List.forall_mem_cons]
    exact ⟨fun ⟨b,a,h⟩ => ⟨a,b,h⟩,fun ⟨a,b,h⟩ => ⟨b,a,h⟩⟩

theorem byFiniteMarks (f : O → I → Bool) (a : O) :
    (∃ p : Formula I, Singles (fun o => Ground p (f o)) a) ↔
    ∃ (i : I) (js : List I), ∀ b, f b i = f a i →
      (∀ j, j ∈ js → f b j = f a j) → b = a := by
  constructor
  · rintro ⟨p,ha,u⟩
    exact ⟨occursFirst p,used p,fun b _ h => u b ((determinedByUsed p _ _ h).trans ha)⟩
  · rintro ⟨i,js,u⟩
    refine ⟨profile (f a) i js,(profileCheck _ _ _ _).mpr ⟨rfl,fun _ _ => rfl⟩,?_⟩
    intro b h
    exact (profileCheck _ _ _ _).mp h |>.elim (u b)

/-- 若另一物必可按某一项区分，且有有限的备选清单，逐个取见证。 -/
theorem shortlist (f : O → I → Bool) (a : O) (ls : List O)
    (sep : ∀ b, b ∈ ls → b = a ∨ ∃ i, f b i ≠ f a i) :
    ∃ js : List I, ∀ b, b ∈ ls → (∀ j, j ∈ js → f b j = f a j) → b = a := by
  induction ls with
  | nil => exact ⟨[],fun b m => by simp at m⟩
  | cons b bs ih =>
    obtain ⟨js,h⟩ := ih (fun x m => sep x (List.mem_cons_of_mem _ m))
    rcases sep b (List.mem_cons_self _ _) with e|⟨j,n⟩
    · refine ⟨js,?_⟩
      intro x m t
      rcases List.mem_cons.mp m with rfl|m
      · exact e
      · exact h x m t
    · refine ⟨j::js,?_⟩
      intro x m t
      rcases List.mem_cons.mp m with rfl|m
      · exact False.elim (n (t j (List.mem_cons_self _ _)))
      · exact h x m (fun k mk => t k (List.mem_cons_of_mem _ mk))

theorem finiteAlternatives (f : O → I → Bool) (a : O) (i : I) (ls : List O)
    (cover : ∀ b, b ∈ ls) (sep : ∀ b, b = a ∨ ∃ j, f b j ≠ f a j) :
    ∃ p : Formula I, Singles (fun o => Ground p (f o)) a := by
  obtain ⟨js,h⟩ := shortlist f a ls (fun b _ => sep b)
  exact (byFiniteMarks f a).mpr ⟨i,js,fun b _ => h b (cover b)⟩

/-! 3.333。1921 年第 210 页铅字与 1922 年第 56、57 页。这里用 inner 与
outer 区分两个 F 的职位。为比较早印本的两个末式，把第一个 E（Eg 中的 E）
读作存在，把另一个 E(gu) 暂解成对值的检验 e。没有把手写校字当作铅字。 -/

open PhilosophyLean.TractatusElucidation

variable {K B : Type}
def version (allowed : K → Prop) (app : K → A → B)
    (e : B → Prop) (inner : K) (u : A) :=
  ∃ g, allowed g ∧ e (app g u) ∧ app g u = app inner u

/-- 1921 年印本左项保留 fx，右项另用 u。给定右项的见证后，等价取决于两处外层判定。 -/
theorem print1921 (allowed : K → Prop) (app : K → A → B) (inner : K)
    (outer e : B → Prop) (fx u : A)
    (realised : ∃ g, allowed g ∧ app g u = app inner u) :
    (outer (app inner fx) ↔ version allowed app e inner u) ↔
      (outer (app inner fx) ↔ e (app inner u)) := by
  have h : version allowed app e inner u ↔ e (app inner u) := by
    constructor
    · rintro ⟨_,_,t,p⟩
      exact p ▸ t
    · intro t
      obtain ⟨g,a,p⟩ := realised
      exact ⟨g,a,p.symm ▸ t,p⟩
  exact ⟨fun a => a.trans h,fun a => a.trans h.symm⟩

/-- 代 u 为 fx，把谓词字母也对齐，仍要确认见证允许取到所需值。 -/
theorem print1922 (allowed : K → Prop) (app : K → A → B) (inner : K)
    (outer : B → Prop) (u : A) (ok : allowed inner) :
    outer (app inner u) ↔ version allowed app outer inner u :=
  (print1921 allowed app inner outer outer u u ⟨inner,ok,rfl⟩).mpr Iff.rfl

/-- 分开更动自变量、外层判定、可作见证的范围。任改一个都可使等价失效。 -/
theorem threeReadings :
    let app := fun g : Bool → Bool => g
    let all := fun (_ : Bool → Bool) => True
    let outer := fun b : Bool => b = true
    (outer (app id true) ∧ ¬ version all app outer id false) ∧
    (outer (app id true) ∧ ¬ version all app (fun b => b = false) id true) ∧
    (outer (app id true) ∧ ¬ version (fun g => g true = false) app outer id true) := by
  refine ⟨⟨rfl,?_⟩,⟨rfl,?_⟩,⟨rfl,?_⟩⟩
  · rintro ⟨_,_,h,p⟩
    exact Bool.false_ne_true (p.symm.trans h)
  · rintro ⟨_,_,h,p⟩
    exact Bool.false_ne_true (h.symm.trans p)
  · rintro ⟨_,h,t,_⟩
    exact Bool.false_ne_true (h.symm.trans t)

/-! 5.11–5.12。1921 年印本第 229 页与 1922 年第 104–105 页。
p 是 Schluss 所及的结论，q 是前提，先按原句中名字出现的次序定指。
比较两个方向，避免先把「第一个」改读成在推理中先用的前提。 -/

def included (p q : Formula A) := ∀ v, Ground p v → Ground q v

theorem fromOnePremise (p q : Formula A) : Consequence [q] p ↔ included q p :=
  single_iff_inclusion q p

theorem unequalDirections :
    let x : Formula Bool := .atom false
    let y : Formula Bool := .atom true
    let p := both x y
    let q := x
    (included p q ∧ ¬Consequence [q] p) ∧
    (Consequence [p] q ∧ ¬included q p) := by
  intro x y p q
  have good : included p q := fun w h => ((together x y w).mp h).1
  have bad : ¬ included q p := by
    intro h
    exact Bool.false_ne_true (((together x y Bool.not).mp (h Bool.not rfl)).2)
  exact ⟨⟨good,fun h => bad ((fromOnePremise _ _).mp h)⟩,
    (fromOnePremise _ _).mpr good,bad⟩

/-- 即便同时容下两种包含，也只能得到真值表全同的特例。 -/
theorem bothDirections (p q : Formula A) :
    included p q ∧ included q p ↔ ∀ w, eval w p = eval w q := by
  constructor
  · rintro ⟨a,b⟩
    exact reciprocal ((fromOnePremise _ _).mpr b) ((fromOnePremise _ _).mpr a)
  · intro h
    exact ⟨fun w hp => (h w).symm.trans hp,fun w hq => (h w).trans hq⟩

open PhilosophyLean.TractatusTable

/-! 逐行依照 1922 年德文第 104 页的 W、F 录入。先检字符再作比较。 -/
def german : List String :=
  ["WWWW","FWWW","WFWW","WWFW","WWWF","FFWW","FWFW","FWWF",
   "WFFW","WFWF","WWFF","FFFW","FFWF","FWFF","WFFF","FFFF"]

def encode (cs : List Bool) : String :=
  String.mk (cs.map (fun b => if b then 'W' else 'F'))

theorem printedColumns : catalogue.map (fun p => encode (col p)) = german := by rfl

def subset : List Bool → List Bool → Bool
  | [],[] => true
  | a::as,b::bs => (!a || b) && subset as bs
  | _,_ => false

theorem columnsRead (p q : Formula Bool) :
    subset (col p) (col q) = true ↔ included p q := by
  let check := fun i j => eval (row i j) p = true → eval (row i j) q = true
  have read (x y : Bool) : (!x || y) = true ↔ (x = true → y = true) := by
    cases x <;> cases y <;> decide
  have h : subset (col p) (col q) = true ↔
      check true true ∧ check false true ∧ check true false ∧ check false false := by
    simp only [col,ordered,List.map,subset,Bool.and_eq_true,read,and_true,check]
  rw [h]
  constructor
  · rintro ⟨a,b,c,d⟩ v
    have e : v = row (v false) (v true) := by funext i; cases i <;> rfl
    rw [e]
    cases v false <;> cases v true
    · exact d
    · exact b
    · exact c
    · exact a
  · intro e
    exact ⟨e _,e _,e _,e _⟩

def pairsWith (h : Bool → Bool → Bool) : Nat :=
  (printed.bind (fun p => printed.filter
    (fun q => h (subset p q) (subset q p)))).length

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2600000 in
theorem counts :
    pairsWith (fun a b => a && b) = 16 ∧
    pairsWith (fun a b => a && !b) = 65 ∧
    pairsWith (fun a b => !a && b) = 65 ∧
    pairsWith (fun a b => !a && !b) = 110 := by decide

/-! 5.15–5.156。把「没有共同真值根据」和「没有共同真值自项」各算一次。 -/

theorem noCommonGrounds (r s : Formula A)
    (h : ∀ v, Ground r v → ¬ Ground s v) (vs : List (A → Bool)) :
    countTrue (both r s) vs = 0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have bad : ¬ Ground (both r s) v := by
      intro k
      have a := (together _ _ _).mp k
      exact h v a.1 a.2
    unfold Ground at bad
    simp [countTrue,ih,bad]

/-- 两组自项分开赋值。xs、ys 各给一张表，允许空表和重复行。
每一个 x 都配同一张 ys，故条件不会改变第二张表中各行的相对权重。 -/
def hits (r : A → Bool) : List A → Nat
  | [] => 0
  | x::xs => (if r x then 1 else 0) + hits r xs

def grid : List A → List B → List (A × B)
  | [],_ => []
  | x::xs,ys => ys.map (fun y => (x,y)) ++ grid xs ys

theorem plusHits (f : A → Bool) (xs ys : List A) :
    hits f (xs ++ ys) = hits f xs + hits f ys := by
  induction xs with
  | nil => simp [hits]
  | cons x xs ih =>
    change (if f x then 1 else 0) + hits f (xs ++ ys) = _
    rw [ih,hits,Nat.add_assoc]

theorem productHits (r : A → Bool) (s : B → Bool) (xs : List A) (ys : List B) :
    hits (fun z => r z.1 && s z.2) (grid xs ys) = hits r xs * hits s ys := by
  have block (x : A) :
      hits (fun z : A × B => r z.1 && s z.2) (ys.map (fun y => (x,y))) =
      (if r x then 1 else 0) * hits s ys := by
    induction ys with
    | nil => simp [hits]
    | cons y ys ih =>
      simp only [List.map,hits,ih]
      by_cases h : r x = true <;> simp [h]
  induction xs with
  | nil => simp [grid,hits]
  | cons x xs ih => rw [grid,plusHits,block,ih,hits,Nat.add_mul]

theorem givenRows (r : A → Bool) (xs : List A) (ys : List B) :
    hits (fun z => r z.1) (grid xs ys) = hits r xs * ys.length := by
  have e : hits (fun _ => true) ys = ys.length := by
    induction ys with
    | nil => rfl
    | cons _ ys ih => simp [hits,ih,Nat.add_comm]
  simpa only [Bool.and_true,e] using productHits r (fun _ => true) xs ys

theorem halfExactly (r : A → Bool) (s : B → Bool) (xs : List A) (ys : List B)
    (h : 0 < hits (fun z => r z.1) (grid xs ys)) :
    2 * hits (fun z => r z.1 && s z.2) (grid xs ys) =
      hits (fun z => r z.1) (grid xs ys) ↔ 2 * hits s ys = ys.length := by
  rw [givenRows] at h
  have hr : 0 < hits r xs := by
    cases e : hits r xs with
    | zero => simp [e] at h
    | succ n => exact Nat.zero_lt_succ n
  rw [productHits,givenRows,Nat.mul_left_comm]
  exact ⟨Nat.mul_left_cancel hr,congrArg (hits r xs * ·)⟩

/-- 同一组三元赋值的八种组合，r 为第一项，s 为后两项的析取。
交换所给和所求，条件行由四变六，共同真行仍为三。 -/
theorem reversedCondition :
    let r : Formula Three := .atom .first
    let s : Formula Three := .disj (.atom .second) (.atom .third)
    countTrue (both s r) tripleRows = 3 ∧ countTrue s tripleRows = 6 ∧
      countTrue (both r s) tripleRows = 3 ∧ countTrue r tripleRows = 4 := by decide

/-- 5.154 的一个有限模型。每对可能情形恰好换色，合计即等分。
实际抽到哪些球另记在 draws，前提未给它任何频数约束。 -/
theorem pairedColours (white : A → Bool) (swap : A → A)
    (changes : ∀ x, white (swap x) = !white x) (xs : List A) :
    2 * hits white (xs ++ xs.map swap) = (xs ++ xs.map swap).length := by
  rw [plusHits,List.length_append,List.length_map]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map,hits,changes,List.length_cons]
    cases white x <;> simp <;> omega

theorem draws (n : Nat) :
    hits id (List.replicate n true) = n ∧ hits id (List.replicate n false) = 0 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    change hits id (true :: List.replicate n true) = _ ∧ hits id (false :: List.replicate n false) = _
    simp [hits,ih.1,ih.2,Nat.add_comm]

/-! 5.6–5.641。沿用原库的可分辨性模型，分别记载命名和懂得一门语言。
这里不从语词覆盖哪些坐标推得有哪些人懂得那组语词。 -/
def agree (name : I → A) (v w : A → Bool) :=
  ∀ p : Formula I, eval v (recode name p) = eval w (recode name p)

theorem refinement [DecidableEq A] (small : I → A) (large : K → A) :
    (∀ v w, agree large v w → agree small v w) ↔
      (∀ i, ∃ j, large j = small i) := by
  constructor
  · intro h i
    apply Classical.byContradiction
    intro hno
    let w := fun _ : A => false
    obtain ⟨u,ne,ind⟩ := (PhilosophyLean.TractatusOperations.hiddenCoordinate large (small i) w).mpr hno
    exact ne ((limitsOfVocabulary small _ _).mp (h u w ind) i)
  · intro h v w ind
    apply (limitsOfVocabulary small _ _).mpr
    intro i
    obtain ⟨j,e⟩ := h i
    rw [← e]
    exact (limitsOfVocabulary large _ _).mp ind j

/-- 把 only 所限的位置写出来。L 为所谈的语言，s 为自称「我」者。
这里按普通的两人、两种语言试译括号。全句所说的界限不取作这种二元关系。 -/
def soleSpeaker (knows : O → I → Prop) (s : O) (L : I) :=
  knows s L ∧ ∀ t, knows t L → t = s

def soleLanguage (knows : O → I → Prop) (s : O) (L : I) :=
  knows s L ∧ ∀ M, knows s M → M = L

theorem focus :
    let eachReadsFirst := fun (_ : Bool) (l : Bool) => l = false
    let oneReadsBoth := fun (s : Bool) (_ : Bool) => s = false
    (soleLanguage eachReadsFirst false false ∧ ¬soleSpeaker eachReadsFirst false false) ∧
    (soleSpeaker oneReadsBoth false false ∧ ¬soleLanguage oneReadsBoth false false) := by
  exact ⟨⟨⟨rfl,fun _ h => h⟩,fun h => (Ne.symm Bool.false_ne_true) (h.2 true rfl)⟩,
    ⟨⟨rfl,fun _ h => h⟩,fun h => (Ne.symm Bool.false_ne_true) (h.2 true rfl)⟩⟩

theorem bareParenthesis :
    let all := fun (_ _ : Bool) => True
    all false false ∧ ¬soleLanguage all false false ∧ ¬soleSpeaker all false false := by
  exact ⟨trivial,fun h => (Ne.symm Bool.false_ne_true) (h.2 true trivial),
    fun h => (Ne.symm Bool.false_ne_true) (h.2 true trivial)⟩

/-! 6.1203。第一幅带连线的图，按外侧的 W、F 读数。上方的外弧从左 W 到右 F。
最后一图左手是 q，右手是 p，内层先翻转 q。 -/
def first1921 (p q : Bool) : Bool :=
  match p,q with
  | true,false => true
  | _,_ => false

def first1922 (p q : Bool) : Bool :=
  match p,q with
  | true,false => false
  | _,_ => true

def lastDiagram (q p : Bool) := !((!q) && p)

theorem readLines (p q : Bool) :
    first1921 p q = (p && !q) ∧
    first1922 p q = (!p || q) ∧
    lastDiagram q p = !(first1921 p q) ∧
    lastDiagram q p = first1922 p q := by cases p <;> cases q <;> decide

theorem substitute (p : Bool) :
    first1921 p p = false ∧ first1922 p p = true ∧ lastDiagram p p = true :=
  by cases p <;> decide

/-- 任意代入不必各占独立坐标。两个末式在一切代入下同值。 -/
theorem diagramFormula (p q : Formula A) (w : A → Bool) :
    let x := eval w p
    let y := eval w q
    eval w (both p (.neg q)) = first1921 x y ∧
    eval w (.neg (both p (.neg q))) = first1922 x y ∧
    eval w (.neg (both (.neg q) p)) = lastDiagram y x := by
  simp only [both,eval]
  cases eval w p <;> cases eval w q <;> decide

end Recheck.Tractatus
