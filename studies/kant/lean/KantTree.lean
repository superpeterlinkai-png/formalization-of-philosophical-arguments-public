import KantActivity
/- 從一次更新到二十一項論證。Lean 4.8.0，無 Mathlib。
   本文的「根」是對給定操作之局部條件，不假設共同不動點。
   先把操作和哲學解釋分開，再以同一狀態空間解釋二十一項命題。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace KantTree
open KantActivity KantActivity.Rebuild
universe u
variable {I G : Type}

namespace Root
variable (f : I → G → G)
def Fixed (i : I) (x : G) := f i x = x
def Holds (xs : List I) (x : G) := ∀ i, i ∈ xs → Fixed f i x
def Once := ∀ i x, Fixed f i (f i x)
def Keep := ∀ i j x, Fixed f i x → Fixed f i (f j x)
def Law := Once f ∧ Keep f
def run : G → List I → G
  | x, [] => x
  | x, i :: t => run (f i x) t
def Works := ∀ x xs, Holds f xs (run f x xs)

theorem extension (h : Law f) :
    Activity.Extend (fun _ => True) (fun x i => Fixed f i x) :=
  Whole.generate f h.1 (fun i j => h.2 j i)

theorem carry (h : Keep f) (i : I) (x : G) (xs : List I)
    (hi : Fixed f i x) : Fixed f i (run f x xs) := by
  induction xs generalizing x with
  | nil => exact hi
  | cons j _ ih => exact ih (f j x) (h i j x hi)

theorem works (h : Law f) : Works f := by
  intro x xs
  induction xs generalizing x with
  | nil => intro i hi; simp at hi
  | cons j t ih =>
    intro i hi
    rcases List.mem_cons.mp hi with e | mem
    · subst i
      exact carry f h.2 j (f j x) t (h.1 j x)
    · exact ih (f j x) i mem

-- 充分且必要。只需測任意單步和二步，前提是連續執行指定操作。
theorem exactTest : Works f ↔ Law f := by
  constructor
  · intro h
    refine ⟨fun i x => h x [i] i (by simp), ?_⟩
    intro i j x hi
    have hx : Fixed f i (f j (f i x)) := h x [i,j] i (by simp)
    unfold Fixed at hi
    rwa [hi] at hx
  · exact works f

theorem localTest :
    (∀ x i, Holds f [i] (run f x [i])) ∧
    (∀ x i j, Holds f [i,j] (run f x [i,j])) ↔ Works f := by
  rw [exactTest]
  constructor
  · rintro ⟨one,two⟩
    refine ⟨fun i x => one x i i (by simp), ?_⟩
    intro i j x hi
    have hx : Fixed f i (f j (f i x)) := two x i j i (by simp)
    unfold Fixed at hi
    rwa [hi] at hx
  · exact fun h => ⟨fun x i => works f h x [i], fun x i j => works f h x [i,j]⟩

-- 排好次序時，只要求後加入者保留先前各項。不要求相反次序也成功。
def Ordered : List I → Prop
  | [] => True
  | i :: t => (∀ j, j ∈ t → ∀ x, Fixed f i x → Fixed f i (f j x)) ∧ Ordered t

theorem keepTail (i : I) (xs : List I)
    (h : ∀ j, j ∈ xs → ∀ x, Fixed f i x → Fixed f i (f j x))
    (x : G) (hi : Fixed f i x) : Fixed f i (run f x xs) := by
  induction xs generalizing x with
  | nil => exact hi
  | cons j rest ih =>
    exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) (f j x) (h j (by simp) x hi)

theorem orderedRun (h : Once f) (xs : List I) (o : Ordered f xs) (x : G) :
    Holds f xs (run f x xs) := by
  induction xs generalizing x with
  | nil => intro i hi; simp at hi
  | cons j t ih =>
    intro i hi
    rcases List.mem_cons.mp hi with e | m
    · subst i
      exact keepTail f j t o.1 (f j x) (h j x)
    · exact ih o.2 (f j x) i m

-- 求共同不動點容易得多。a 為共同解，但從 c 執行第一步再第二步會失去第一項。
inductive State where | a | b | c
def bad : Bool → State → State
  | false, .c => .b
  | true, .b => .c
  | _, x => x
theorem solutionNotProcedure :
    (∃ x, ∀ i, Fixed bad i x) ∧ Once bad ∧ ¬ Works bad := by
  refine ⟨⟨.a, ?_⟩, ?_, ?_⟩
  · intro i; cases i <;> rfl
  · intro i x; cases i <;> cases x <;> rfl
  · intro w
    have h : State.b = State.c := w .c [false,true] false (by simp)
    cases h

-- 具體實現。更新保留已經承認的可分辨差異（a、b 是已能區別的對象）。
def refineBy {X : Type} (d : I → X → X → Prop) (i : I)
    (g : X → X → Prop) : X → X → Prop := fun a b => g a b ∨ d i a b
theorem realLaw {X : Type} (d : I → X → X → Prop) : Law (refineBy d) := by
  constructor
  · intro i x
    funext a b
    apply propext
    exact ⟨fun q => q.elim id Or.inr, Or.inl⟩
  · intro i j x hx
    unfold Fixed at hx
    funext a b
    apply propext
    constructor
    · rintro (old | new)
      · exact old
      · have v : refineBy d i x a b := Or.inr new
        rw [hx] at v
        exact Or.inl v
    · exact Or.inl

-- 任何能還原兩分類的編碼至少保留這些差異。
theorem commonRefinement {X S H Z : Type} (d : X → S) (u : X → H)
    (r : X → Z) (p : Z → S) (q : Z → H)
    (rd : ∀ x, p (r x) = d x) (ru : ∀ x, q (r x) = u x) (x y : X)
    (h : r x = r y) : (d x,u x) = (d y,u y) :=
  Prod.ext ((rd x).symm.trans ((congrArg p h).trans (rd y)))
    ((ru x).symm.trans ((congrArg q h).trans (ru y)))
theorem twoLevels {X S H : Type} (d : X → S) (u : X → H)
    (x y : X) (h : d x ≠ d y) (k : u x = u y) :
    ∃ z w : S × H, z ≠ w ∧ z.2 = w.2 :=
  ⟨(d x,u x),(d y,u y),fun eq => h (congrArg Prod.fst eq),k⟩
end Root

/- 共同狀態 G 表示一位主體的完整考察狀態。索引只標識操作，不賦予任何結論。
   .rep x n 是 x 的一項表象，.incl 和 .decree 是兩次撤去外在依賴的檢驗，
   .start 與 .revise 是反思的兩項要求。 -/
variable {D : Sorts}
inductive Task (D : Sorts) where
  | rep : D.Content → Nat → Task D
  | incl | decree
  | start : D.Inquiry → Task D
  | revise : D.Inquiry → Task D
open Root Task

structure System (D : Sorts) (G : Type) where
  initial : G
  act : Task D → G → G
  first : D.Content → Nat
  rest : D.Content → List Nat

def reps (w : System D G) (x : D.Content) :=
  (w.first x :: w.rest x).map (Task.rep x)
def panel (w : System D G) (x : D.Content) (l : D.Inquiry) :=
  reps w x ++ [.start l, .revise l, .incl, .decree]

-- 有一個共同輸出，而非三個各自可能的狀態。
theorem shared (w : System D G) (h : Law w.act) (x : D.Content) (l : D.Inquiry) :
    ∃ z, Holds w.act (reps w x) z ∧
      Fixed w.act (.start l) z ∧ Fixed w.act (.revise l) z ∧
      Fixed w.act .incl z ∧ Fixed w.act .decree z := by
  have hz := works w.act h w.initial (panel w x l)
  exact ⟨_, fun i hi => hz i (List.mem_append_of_mem_left _ hi),
    hz _ (by apply List.mem_append_of_mem_right; simp),hz _ (by apply List.mem_append_of_mem_right; simp),hz _ (by apply List.mem_append_of_mem_right; simp),hz _ (by apply List.mem_append_of_mem_right; simp)⟩

variable (w : System D G) (m : Model D) (s : D.Subject) (k : D.Fn → D.Cat)

-- 三條局部要求，故可分別檢查切斷哪一條會令哪些目標落空。
def TRun := ∀ x, Holds w.act (reps w x) (run w.act w.initial (reps w x))
def PRun := Holds w.act [.incl,.decree] (run w.act w.initial [.incl,.decree])
def RRun := ∀ l, Holds w.act [.start l,.revise l]
  (run w.act w.initial [.start l,.revise l])

structure Theory : Prop where
  co : ∀ x, m.oneInt s x → ∀ z, Holds w.act (reps w x) z → m.apperception s x
  d1 : D1 m s
  d2 : D2 m s
  d3 : D3 m s
  d4 : D4 m s k

-- 為避免把「任一範疇」誤作確定範疇，額外給出三種時間關係的圖式條件。
structure TimeData (D : Sorts) where
  objective : D.Content → Prop
  governed : D.Content → Prop
  sameBearer : D.Content → Prop
  together : D.Content → Prop
  reciprocal : D.Content → Prop
  persistentFn : D.Fn
  causeFn : D.Fn
  communityFn : D.Fn

structure TimeLinks (d : TimeData D) : Prop where
  c1 : C1 m s
  t2 : T2 m s
  t3 : T3 m s
  objChange : ∀ x, m.change s x → d.objective x
  general : ∀ x, d.objective x → m.temporal s x → m.apperception s x → d.governed x
  reference : ∀ x, d.governed x → m.determinate s x → m.enduringReference s x
  persist : ∀ x, m.enduringReference s x → m.judgmentFn s x d.persistentFn
  identify : ∀ x, m.enduringReference s x → m.category s x (k d.persistentFn) → m.substance s x
  bearer : ∀ x, m.change s x → m.substance s x → d.sameBearer x
  order : ∀ x, d.governed x → d.sameBearer x → m.determinate s x → m.ruleSuccession s x
  cause : ∀ x, m.ruleSuccession s x → m.judgmentFn s x d.causeFn
  causal : ∀ x, m.ruleSuccession s x → m.category s x (k d.causeFn) → m.causal s x
  coexists : ∀ x, d.together x → m.expObj s x ∧ d.objective x
  interact : ∀ x, d.together x → d.governed x → m.judgmentFn s x d.communityFn
  community : ∀ x, d.together x → m.category s x (k d.communityFn) → d.reciprocal x

-- 靜態的「任何無條件法則必具何種形式」，不含無條件法則的存在斷言。
theorem conditionalForm {B : Type} (law matter other interest own : B → Prop)
    (uncond : ∀ g, law g → ¬ interest g)
    (mi : ∀ g, matter g → interest g) (oi : ∀ g, other g → interest g)
    (split : ∀ g, law g → (matter g ∨ other g) ∨ own g) :
    ∀ g, law g → own g := by
  intro g hg
  exact (split g hg).resolve_left (fun h => uncond g hg (h.elim (mi g) (oi g)))

structure Grounds (G : Type) where
  matter : G → Prop
  alien : G → Prop
  form : G → Prop

structure Practical (b : Grounds G) : Prop where
  vary : ∀ z, b.matter z → ¬ Fixed w.act .incl z
  authority : ∀ z, b.alien z → ¬ Fixed w.act .decree z
  split : ∀ z, (b.matter z ∨ b.alien z) ∨ b.form z
  read : ∀ z, m.freedom s → ¬ b.matter z → ¬ b.alien z → b.form z → m.autonomy s
  universal : P3 m s

structure Method (D : Sorts) (G : Type) where
  borrowed : D.Inquiry → G → Prop
  dictate : D.Inquiry → G → Prop
  selfRule : D.Inquiry → G → Prop
  useOnly : D.Inquiry → G → Prop

structure Reflective (a : Method D G) : Prop where
  early : ∀ l z, a.borrowed l z → ¬ Fixed w.act (.start l) z
  openLaw : ∀ l z, a.dictate l z → ¬ Fixed w.act (.revise l) z
  origin : ∀ l z, a.borrowed l z ∨ a.selfRule l z
  range : ∀ l z, a.dictate l z ∨ a.useOnly l z
  sys : J1 m s
  fit : ∀ l z, m.seekOrder s l → a.selfRule l z → a.useOnly l z → m.presuppose s l

-- AA 5:196。共同基底由同一個 b 追蹤，三個謂詞各有不同作用。
structure Substrate (D : Sorts) where
  B : Type
  base : D.Inquiry → B
  undetermined : B → Prop
  determinable : B → Prop
  practical : B → D.End → Prop

structure Passage (a : Substrate D) : Prop where
  m1 : M1 m s
  m2 : M2 m s
  limit : ∀ l, m.lawReflection s l → a.undetermined (a.base l)
  openTo : ∀ l, a.undetermined (a.base l) → m.presuppose s l → a.determinable (a.base l)
  same : ∀ l e, m.concernsRealization s l e → a.determinable (a.base l) → m.needFit s e → a.practical (a.base l) e
  link : ∀ l e, m.concernsRealization s l e → a.determinable (a.base l) → a.practical (a.base l) e → m.transition s l e

-- 仍能不借 U 單列的 11 項。將各自的依據置於一處，便於抽查。
structure Inputs : Prop where
  a1 : A1 m s
  t1 : T1 m s
  t2 : T2 m s
  t3 : T3 m s
  t4 : T4 m s
  t5 : T5 m s
  a3 : A3 m s
  r1 : R1 m s
  p0 : P0 m s
  p1 : P1 m s
  p2 : P2 m s
  l1 : L1 m s
  l2 : L2 m s
  l3 : L3 m s
  l4 : L4 m s
  l5 : L5 m s
  j3 : J3 m s
  j4 : J4 m s
  j5 : J5 m s
  j6 : J6 m s
  i1 : I1 m s
  i2 : I2 m s
  s1 : S1 m s
  s2 : S2 m s
  k1 : K1 m s
  k2 : K2 m s

structure Further : Prop where
  h1 : H1 m s
  h2 : H2 m s
  h3 : H3 m s
  g1 : G1 m s
  g2 : G2 m s
  g3 : G3 m s
  g4 : G4 m s
  g5 : G5 m s
  g6 : G6 m s
  g7 : G7 m s
  g8 : G8 m s

structure Context (d : TimeData D) (b : Grounds G) (a : Method D G) (z : Substrate D) : Prop where
  t : Theory w m s k
  tm : TimeLinks m s k d
  p : Practical w m s b
  r : Reflective w m s a
  cross : Passage m s z
  entry : Inputs m s
  more : Further m s

def Side := Q01 m s ∧ Q02 m s ∧ Q05 m s ∧ Q06 m s ∧ Q09 m s ∧ Q10 m s ∧
  Q14 m s ∧ Q15 m s ∧ Q17 m s ∧ Q18 m s ∧ Q20 m s

theorem side (i : Inputs m s) : Side m s :=
  ⟨proveQ01 m s i.a1 i.t1 i.t2 i.t3, proveQ02 m s i.t4 i.t5 i.t3,
   proveQ05 m s i.a3 i.r1, proveQ06 m s i.p0 i.p1 i.p2,
   proveQ09 m s i.l1 i.l2 i.l3, proveQ10 m s i.l4 i.l5,
   proveQ14 m s i.j3 i.j4, proveQ15 m s i.j5 i.j6,
   proveQ17 m s i.i1 i.i2, proveQ18 m s i.s1 i.s2, proveQ20 m s i.k1 i.k2⟩

variable {w m s k} {d : TimeData D} {b : Grounds G} {a : Method D G} {z : Substrate D}
theorem a2From (r : TRun w) (h : Theory w m s k) : A2 m s :=
  fun x hx => h.co x hx _ (r x)
theorem categoryFrom (r : TRun w) (t : Theory w m s k) : Q03 m s :=
  proveQ03 m s k t.d1 t.d2 (a2From r t) t.d3 t.d4

-- 此處取原初統覺和時間的關係，不借某個不指名的範疇作圖式。
theorem analogy (r : TRun w) (t : Theory w m s k) (h : TimeLinks m s k d)
    (x : D.Content) (e : m.expObj s x) (o : d.objective x) : d.governed x :=
  h.general x o (h.t3 x (h.t2 x e)) (a2From r t x (t.d2 x (t.d1 x e)))

theorem firstAnalogy (r : TRun w) (t : Theory w m s k) (h : TimeLinks m s k d) :
    Q19 m s := by
  intro x ch
  obtain ⟨e,ord⟩ := h.c1 x ch
  have ref := h.reference x (analogy r t h x e (h.objChange x ch)) ord
  exact h.identify x ref (t.d4 x _ (h.persist x ref))

theorem secondAnalogy (r : TRun w) (t : Theory w m s k) (h : TimeLinks m s k d)
    (first : Q19 m s) : Q04 m s := by
  intro x ch
  obtain ⟨e,ord⟩ := h.c1 x ch
  have pair := h.bearer x ch (first x ch)
  have seq := h.order x (analogy r t h x e (h.objChange x ch)) pair ord
  exact h.causal x seq (t.d4 x _ (h.cause x seq))

theorem thirdAnalogy (r : TRun w) (t : Theory w m s k) (h : TimeLinks m s k d)
    (x : D.Content) (tog : d.together x) : d.reciprocal x := by
  obtain ⟨e, o⟩ := h.coexists x tog
  exact h.community x tog (t.d4 x _ (h.interact x tog (analogy r t h x e o)))

theorem selfLawAt (p : Practical w m s b) (y : G)
    (i : Fixed w.act .incl y) (j : Fixed w.act .decree y) :
    ¬ b.matter y ∧ ¬ b.alien y ∧ b.form y := by
  have n : ¬ b.matter y := fun h => p.vary y h i
  have u : ¬ b.alien y := fun h => p.authority y h j
  exact ⟨n,u,(p.split y).resolve_left (fun h => h.elim n u)⟩

theorem lawFrom (r : PRun w) (p : Practical w m s b) (f : Q06 m s) : Q07 m s := by
  obtain ⟨u,v,g⟩ := selfLawAt p _ (r .incl (by simp)) (r .decree (by simp))
  have a' := p.read _ f u v g
  exact ⟨a',p.universal a'⟩

theorem humanity (q : Q07 m s) (h : Further m s) : Q08 m s :=
  fun y o => h.h3 y (h.h2 y (h.h1 y o) q.2)
theorem highest (q : Q07 m s) (h : Further m s) : Q11 m s :=
  fun e => h.g1 e q.2
theorem postulate (q : Q11 m s) (h : Further m s) (e : m.finiteEnds s) :
    m.godPostulate s := h.g7 (h.g6 (h.g3 (h.g2 (q e))).2)
theorem postulates (q : Q11 m s) (h : Further m s) : Q12 m s :=
  fun e => ⟨h.g5 (h.g4 (h.g3 (h.g2 (q e))).1), postulate q h e⟩
theorem religion (q : Q07 m s) (h : Further m s) : Q21 m s :=
  fun e => h.g8 (postulate (highest q h) h e) q.2

theorem ownUse (r : Reflective w m s a) (l : D.Inquiry) (y : G)
    (i : Fixed w.act (.start l) y) (j : Fixed w.act (.revise l) y) :
    a.selfRule l y ∧ a.useOnly l y :=
  ⟨(r.origin l y).resolve_left (fun h => r.early l y h i),
    (r.range l y).resolve_left (fun h => r.openLaw l y h j)⟩
theorem reflection (rr : RRun w) (r : Reflective w m s a) : Q13 m s := by
  intro l hl
  obtain ⟨o,u⟩ := ownUse r l _ (rr l (.start l) (by simp)) (rr l (.revise l) (by simp))
  exact r.fit l _ (r.sys l hl) o u

theorem transition (q7 : Q07 m s) (q13 : Q13 m s) (pass : Passage m s z) :
    Q16 m s := by
  intro l e hl he rel
  have openBase := pass.openTo l (pass.limit l hl) (q13 l hl)
  have fit := pass.m2 e (pass.m1 e he q7.2)
  exact pass.link l e rel openBase (pass.same l e rel openBase fit)

-- 三種解讀同時落在一個最終狀態 y 上，未借用三個彼此不相干的見證。
theorem onOneState (u : Law w.act) (ctx : Context w m s k d b a z)
    (x : D.Content) (l : D.Inquiry) (o : m.oneInt s x) (ref : m.lawReflection s l) :
    ∃ y, Holds w.act (reps w x) y ∧ b.form y ∧ a.selfRule l y ∧ a.useOnly l y ∧
      m.apperception s x ∧ m.autonomy s ∧ m.presuppose s l := by
  obtain ⟨y,xy,beginning,rev,inc,dec⟩ := shared w u x l
  obtain ⟨nm,na,form⟩ := selfLawAt ctx.p y inc dec
  obtain ⟨self,uses⟩ := ownUse ctx.r l y beginning rev
  have free := ctx.entry.p2 (ctx.entry.p1 ctx.entry.p0)
  exact ⟨y,xy,form,self,uses,ctx.t.co x o y xy,ctx.p.read y free nm na form,
    ctx.r.fit l y (ctx.r.sys l ref) self uses⟩

def All21 (m : Model D) (s : D.Subject) :=
  Side m s ∧ (Q03 m s ∧ Q19 m s ∧ Q04 m s) ∧
  (Q07 m s ∧ Q08 m s ∧ Q11 m s ∧ Q12 m s ∧ Q21 m s) ∧ Q13 m s ∧ Q16 m s

theorem fromRuns (tr : TRun w) (pr : PRun w) (rr : RRun w)
    (h : Context w m s k d b a z) : All21 m s := by
  have q19 := firstAnalogy tr h.t h.tm
  have q7 := lawFrom pr h.p (h.entry.p2 (h.entry.p1 h.entry.p0))
  have q11 := highest q7 h.more
  have q13 := reflection rr h.r
  exact ⟨side m s h.entry,
    ⟨categoryFrom tr h.t,q19,secondAnalogy tr h.t h.tm q19⟩,
    ⟨q7,humanity q7 h.more,q11,postulates q11 h.more,religion q7 h.more⟩,
    q13,transition q7 q13 h.cross⟩

theorem tree (u : Law w.act) (h : Context w m s k d b a z) : All21 m s :=
  fromRuns (fun x => works _ u w.initial (reps w x))
    (works _ u w.initial [.incl,.decree])
    (fun l => works _ u w.initial [.start l,.revise l]) h

-- 整體相容比推出每一項強。只證 21 項可取各自所需的有序保持。
theorem smallerTree (idem : Once w.act)
    (to' : ∀ x, Ordered w.act (reps w x))
    (po : Ordered w.act [.incl,.decree])
    (ro : ∀ l, Ordered w.act [.start l,.revise l])
    (h : Context w m s k d b a z) : All21 m s :=
  fromRuns (fun x => orderedRun _ idem _ (to' x) w.initial)
    (orderedRun _ idem _ po w.initial)
    (fun l => orderedRun _ idem _ (ro l) w.initial) h
end KantTree

namespace KantTree
open KantActivity KantActivity.Rebuild Root
variable {D : Sorts} {G : Type} {w : System D G} {m : Model D} {s : D.Subject}
    {k : D.Fn → D.Cat} {d : TimeData D} {b : Grounds G} {a : Method D G} {z : Substrate D}

/- 強化的會合結論。固定經驗材料與關涉終極目的實現條件的自然探究。
   判斷機能與其對應範疇共用見證；反思和實踐也須在同一個輸出上完成。
   SharedPass 比 Q16 多要求可展示的共同輸出。 -/
def SharedPass (w : System D G) (m : Model D) (s : D.Subject) (k : D.Fn → D.Cat)
    (b : Grounds G) (a : Method D G) (z : Substrate D) (x : D.Content)
    (l : D.Inquiry) (e : D.End) : Prop :=
  ∃ y, Holds w.act (panel w x l) y ∧ b.form y ∧ a.selfRule l y ∧ a.useOnly l y ∧
    m.apperception s x ∧ (∃ f, m.judgmentFn s x f ∧ m.category s x (k f)) ∧
    m.autonomy s ∧ m.universalTest s ∧ m.presuppose s l ∧
    z.undetermined (z.base l) ∧ z.determinable (z.base l) ∧ z.practical (z.base l) e ∧
    m.transition s l e

-- 只需這一列所需的有向保留；不必任意互換理論、反思和實踐的順序。
theorem growToPassage (h : Context w m s k d b a z) (x : D.Content)
    (l : D.Inquiry) (e : D.End) (ex : m.expObj s x) (re : m.lawReflection s l)
    (aim : m.finalAim s e) (rel : m.concernsRealization s l e) (y : G) (ok : Holds w.act (panel w x l) y) :
    SharedPass w m s k b a z x l e := by
  have rep : Holds w.act (reps w x) y :=
    fun i hi => ok i (List.mem_append_of_mem_left _ hi)
  have tail : Holds w.act [.start l,.revise l,.incl,.decree] y :=
    fun i hi => ok i (List.mem_append_of_mem_right _ hi)
  have ap := h.t.co x (h.t.d2 x (h.t.d1 x ex)) y rep
  obtain ⟨f,fn⟩ := h.t.d3 x ap
  obtain ⟨self,use⟩ := ownUse h.r l y (tail _ (by simp)) (tail _ (by simp))
  have fit := h.r.fit l y (h.r.sys l re) self use
  obtain ⟨nm,na,fo⟩ := selfLawAt h.p y (tail _ (by simp)) (tail _ (by simp))
  have au := h.p.read y (h.entry.p2 (h.entry.p1 h.entry.p0)) nm na fo
  have test := h.p.universal au
  have und := h.cross.limit l re
  have det := h.cross.openTo l und fit
  have practical := h.cross.same l e rel det (h.cross.m2 e (h.cross.m1 e aim test))
  exact ⟨y,ok,fo,self,use,ap,⟨f,fn,h.t.d4 x f fn⟩,au,test,fit,und,det,practical,
    h.cross.link l e rel det practical⟩

theorem orderedPassage (h : Context w m s k d b a z)
    (x : D.Content) (l : D.Inquiry) (e : D.End) (ex : m.expObj s x)
    (re : m.lawReflection s l) (aim : m.finalAim s e) (rel : m.concernsRealization s l e)
    (idem : Once w.act) (seq : Ordered w.act (panel w x l)) :
    SharedPass w m s k b a z x l e :=
  growToPassage h x l e ex re aim rel _ (orderedRun _ idem _ seq w.initial)

theorem oneTree (u : Law w.act) (h : Context w m s k d b a z) :
    All21 m s ∧
    (∀ x, d.together x → d.reciprocal x) ∧
    (∀ x l e, m.expObj s x → m.lawReflection s l → m.finalAim s e → m.concernsRealization s l e → SharedPass w m s k b a z x l e) :=
  ⟨tree u h, thirdAnalogy (fun x => works _ u w.initial (reps w x)) h.t h.tm,
    fun x l e ex re aim rel => growToPassage h x l e ex re aim rel _ (works _ u w.initial _)⟩
end KantTree
