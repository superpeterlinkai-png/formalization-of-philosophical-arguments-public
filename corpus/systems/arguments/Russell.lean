namespace Read.Russell

def theOne {D : Type} (f p : D → Prop) :=
  ∃ x, (∀ y, f y ↔ y = x) ∧ p x

/-- 保留所问内容中的量词和同一式。量词所在的式子和单独的同一式分开记录。 -/
inductive Topic (D : Type) where
  | wrote (x : D)
  | same (x y : D)
  | both (p q : Topic D)
  | implies (p q : Topic D)
  | someOne (p : D → Topic D)
  | every (p : D → Topic D)

def holdsTopic {D : Type} (wrote : D → Prop) : Topic D → Prop
  | .wrote x => wrote x
  | .same x y => x = y
  | .both p q => holdsTopic wrote p ∧ holdsTopic wrote q
  | .implies p q => holdsTopic wrote p → holdsTopic wrote q
  | .someOne p => ∃ x, holdsTopic wrote (p x)
  | .every p => ∀ x, holdsTopic wrote (p x)

def authorship {D : Type} (s : D) : Topic D :=
  .someOne fun x => .both (.wrote x)
    (.both (.every fun y => .implies (.wrote y) (.same y x)) (.same s x))

/-- 〈论指称〉第 485、488–489 页。展开描述，另算描述在所问内容以外的读法。 -/
theorem scott {D : Type} (wrote : D → Prop) (s : D) :
    (holdsTopic wrote (authorship s) ↔ theOne wrote (fun x => s = x)) ∧
    (holdsTopic wrote (authorship s) ↔ ∀ y, wrote y ↔ y = s) ∧
    authorship s ≠ .same s s ∧
    ∀ (asks : Topic D → Prop) (a : D), (∀ y, wrote y ↔ y = a) →
      (theOne wrote (fun x => asks (.same s x)) ↔ asks (.same s a)) := by
  have unpack : holdsTopic wrote (authorship s) ↔ theOne wrote (fun x => s = x) := by
    simp only [authorship, holdsTopic, theOne]
    constructor
    · rintro ⟨x, w, u, e⟩
      exact ⟨x, fun y => ⟨u y, fun eq => eq.symm ▸ w⟩, e⟩
    · rintro ⟨x, h, e⟩
      exact ⟨x, (h x).mpr rfl, fun y => (h y).mp, e⟩
  refine ⟨unpack, unpack.trans ?_, (by intro h; cases h), ?_⟩
  · constructor
    · rintro ⟨x, h, rfl⟩
      exact h
    · exact fun h => ⟨s, h, rfl⟩
  · intro asks a u
    constructor
    · rintro ⟨x, k, q⟩
      have e : x = a := (u x).mp ((k x).mpr rfl)
      exact e ▸ q
    · exact fun q => ⟨a, u, q⟩

/-- 《数学原理》卷一，第 55–56 页。个体记作零阶，变量按其阶逐个列入。 -/
def highest : List Nat → Nat
  | [] => 0
  | n :: ns => max n (highest ns)

def fnOrder (args apparent : List Nat) :=
  highest (args ++ apparent) + 1

theorem orders (first : Nat) (others apparent : List Nat) :
    let args := first :: others
    (∀ n ∈ args ++ apparent, n < fnOrder args apparent) ∧
    (fnOrder args apparent = highest args + 1 ↔
      ∀ n ∈ apparent, n ≤ highest args) ∧
    (fnOrder args apparent = highest args + 1 ↔
      ∃ n ∈ args, fnOrder args apparent = n + 1) ∧
    fnOrder args apparent = fnOrder (args ++ apparent) [] := by
  intro args
  have hasMax (x : Nat) (xs : List Nat) : highest (x :: xs) ∈ x :: xs := by
    induction xs generalizing x with
    | nil => simp [highest]
    | cons y ys ih =>
      rw [highest]
      by_cases bigger : highest (y :: ys) ≤ x
      · rw [Nat.max_eq_left bigger]
        exact List.Mem.head _
      · rw [Nat.max_eq_right (Nat.le_of_not_le bigger)]
        exact List.mem_cons_of_mem x (ih y)
  have cap (ns : List Nat) (k : Nat) :
      highest ns ≤ k ↔ ∀ n ∈ ns, n ≤ k := by
    induction ns with
    | nil => simp [highest]
    | cons n ns ih => simp [highest, Nat.max_le, ih]
  have split (n : Nat) (xs : List Nat) :
      n ∈ xs ++ apparent ↔ n ∈ xs ∨ n ∈ apparent := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp [ih, or_assoc]
  have allVars := (cap _ _).mp (Nat.le_refl (highest (args ++ apparent)))
  have argMax : highest args ≤ highest (args ++ apparent) :=
    (cap _ _).mpr fun n hn => allVars n ((split n args).mpr (Or.inl hn))
  refine ⟨fun n hn => Nat.lt_succ_of_le (allVars n hn), ?_, ?_, ?_⟩
  · unfold fnOrder
    constructor
    · intro eq n hn
      have same := Nat.succ.inj eq
      exact same ▸ allVars n ((split n args).mpr (Or.inr hn))
    · intro h
      have onArgs := (cap _ _).mp (Nat.le_refl (highest args))
      apply congrArg Nat.succ
      apply Nat.le_antisymm
      · apply (cap _ _).mpr
        intro n hn
        rcases (split n args).mp hn with a | b
        · exact onArgs n a
        · exact h n b
      · exact argMax
  · constructor
    · exact fun eq => ⟨_, hasMax first others, eq⟩
    · rintro ⟨n, member, eq⟩
      have bound := (cap _ _).mp (Nat.le_refl (highest args)) n member
      exact congrArg Nat.succ (Nat.le_antisymm ((Nat.succ.inj eq).symm ▸ bound) argMax)
  · simp [fnOrder]

/-- 《哲学问题》第十二章。判断有主体。相应的复合事实中只取其余三项。 -/
structure Judgment (D R : Type) where
  subject : D
  first : D
  relation : R
  second : D

def constituents {D R : Type} (j : Judgment D R) (x : D) :=
  x = j.subject ∨ x = j.first ∨ x = j.second

def sameIngredients {D R : Type} (j k : Judgment D R) :=
  j.relation = k.relation ∧ ∀ x, constituents j x ↔ constituents k x

def corresponds {D R : Type} (unites : R → D → D → Prop) (j : Judgment D R) :=
  ∃ (x : D) (r : R) (y : D), unites r x y ∧ x = j.first ∧ r = j.relation ∧ y = j.second

theorem directed {D R : Type} (unites : R → D → D → Prop)
    (othello desdemona cassio : D) (love : R)
    (different : desdemona ≠ cassio) (otherJudge : othello ≠ cassio) :
    let j : Judgment D R := ⟨othello, desdemona, love, cassio⟩
    let k : Judgment D R := ⟨othello, cassio, love, desdemona⟩
    let l : Judgment D R := ⟨cassio, desdemona, love, othello⟩
    j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ sameIngredients j k ∧ sameIngredients j l ∧
    (corresponds unites j ↔ unites love desdemona cassio) ∧
    (corresponds unites k ↔ unites love cassio desdemona) ∧
    (corresponds unites l ↔ unites love desdemona othello) := by
  have matchOrder (j : Judgment D R) :
      corresponds unites j ↔ unites j.relation j.first j.second := by
    constructor
    · rintro ⟨x, r, y, h, e, f, g⟩
      exact e ▸ f ▸ g ▸ h
    · exact fun h => ⟨_, _, _, h, rfl, rfl, rfl⟩
  intro j k l
  refine ⟨fun e => different (congrArg Judgment.first e),
    fun e => otherJudge (congrArg Judgment.subject e),
    fun e => otherJudge (congrArg Judgment.subject e),
    ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, matchOrder j, matchOrder k, matchOrder l⟩
  · intro x
    simp only [constituents, j, k, or_comm, or_left_comm, or_assoc]
  · intro x
    simp only [constituents, j, l, or_comm, or_left_comm, or_assoc]

/-- 第六章。概率的比较限于此前观察均相合这一背景。 -/
theorem fed {H T P : Type} [LT P] (paired : H → T → Prop)
    (seen : T → Prop) (next : T) (chicken : H)
    (record : ∀ h t, seen t → paired h t) (failure : ¬ paired chicken next)
    (chance : (H → Prop) → P) (add : P → P → P) (zero : P)
    (disjointSum : ∀ f g : H → Prop, (∀ h, f h → ¬ g h) →
      chance (fun h => f h ∨ g h) = add (chance f) (chance g))
    (rightZero : ∀ x, add x zero = x)
    (compare : ∀ x y z, add x y < add x z ↔ y < z) :
    let fresh := fun h => paired h next
    let general := fun h => ∀ t, paired h t
    let exception := fun h => paired h next ∧ ∃ t, ¬ paired h t
    (¬ ∀ h, (∀ t, seen t → paired h t) → fresh h) ∧
    (∀ h, general h → fresh h) ∧
    chance fresh = add (chance general) (chance exception) ∧
    (chance general < chance fresh ↔ zero < chance exception) ∧
    (chance exception = zero → chance general = chance fresh) := by
  intro fresh general exception
  have split : fresh = fun h => general h ∨ exception h := by
    apply funext
    intro h
    apply propext
    constructor
    · intro again
      by_cases ok : general h
      · exact Or.inl ok
      · exact Or.inr ⟨again, Classical.byContradiction fun no =>
          ok fun t => Classical.byContradiction fun miss => no ⟨t, miss⟩⟩
    · exact fun either => either.elim (fun all => all next) And.left
  have sum : chance fresh = add (chance general) (chance exception) := by
    rw [split]
    apply disjointSum
    rintro h holds ⟨_, t, bad⟩
    exact bad (holds t)
  refine ⟨fun all => failure (all chicken (record chicken)), fun _ all => all next, sum, ?_, ?_⟩
  · have test := compare (chance general) zero (chance exception)
    rw [rightZero, ← sum] at test
    exact test
  · intro none
    rw [sum, none, rightZero]

/-- 第三讲用各透视里相配的面貌构成一时之物。 -/
def seesAspect {A V P : Type} (view : A → V) (perceives : P → V → Prop)
    (viewer : P) (system : A → Prop) :=
  ∃ x, system x ∧ perceives viewer (view x)

theorem unobserved {A V P : Type} (view : A → V) (perceives : P → V → Prop)
    (correlates : A → A → Prop)
    (symm : ∀ x y, correlates x y → correlates y x)
    (compose : ∀ x y z, correlates x y → correlates y z → correlates x z)
    (a b c : A) (p q : P) (pa : perceives p (view a)) (qb : perceives q (view b))
    (ab : correlates a b) (ac : correlates a c) (empty : ∀ r, ¬ perceives r (view c)) :
    correlates a = correlates b ∧
    seesAspect view perceives p (correlates a) ∧ seesAspect view perceives q (correlates a) ∧
    correlates a c ∧ ¬ (∃ r, perceives r (view c)) ∧
    (fun x => correlates a x ∧ ∃ r, perceives r (view x)) ≠ correlates a := by
  have ba := symm a b ab
  have aa := compose a b a ab ba
  refine ⟨funext fun x => propext ⟨compose b a x ba, compose a b x ab⟩,
    ⟨a, aa, pa⟩, ⟨b, ab, qb⟩, ac, ?_, ?_⟩
  · rintro ⟨r, h⟩
    exact empty r h
  · intro eq
    have inView : correlates a c ∧ ∃ r, perceives r (view c) := Eq.mpr (congrFun eq c) ac
    obtain ⟨r, h⟩ := inView.2
    exact empty r h

/-- 固定规律，取出若干时刻的资料。同一份资料只能配上一个全程。 -/
def determines {H T X : Type} (config : H → T → X) (dates : T → Prop) :=
  ∀ h k, (∀ t, dates t → config h t = config k t) → ∀ t, config h t = config k t

/-- 〈论原因概念〉公式 (A) 后先取两个时刻，再由一组心态回推各时刻的物质状态。 -/
theorem twoTimes {H T X B M : Type} (config : H → T → X) (i j : T)
    (solve : X → X → T → X)
    (law : ∀ h t, config h t = solve (config h i) (config h j) t) :
    determines config (fun t => t = i ∨ t = j) ∧
    (∀ (brain : X → B) (mind : B → M),
      (∀ x y, brain x = brain y → x = y) →
      (∀ x y, mind x = mind y → x = y) →
      ∀ dates, determines config dates →
      ∀ h k, (∀ t, dates t → mind (brain (config h t)) = mind (brain (config k t))) →
      ∀ t, (config h t, mind (brain (config h t))) =
           (config k t, mind (brain (config k t)))) := by
  constructor
  · intro h k same t
    have hi := same i (Or.inl rfl)
    have hj := same j (Or.inr rfl)
    calc
      _ = solve (config h i) (config h j) t := law h t
      _ = solve (config k i) (config k j) t := by rw [hi, hj]
      _ = _ := (law k t).symm
  · intro brain mind toWorld toBrain dates fixed h k same t
    have data : ∀ s, dates s → config h s = config k s :=
      fun s seen => toWorld _ _ (toBrain _ _ (same s seen))
    rw [fixed h k data t]

/-- 第一讲所说的「这些就是全部」为逐项判断提供全称推广的根据。 -/
theorem inventory {D I : Type} (fact : D → Prop) (entry : I → D)
    (accurate : ∀ i, fact (entry i)) :
    (∀ x, fact x ↔ ∃ i, entry i = x) ↔
      ∀ p : D → Prop, (∀ i, p (entry i)) → ∀ x, fact x → p x := by
  constructor
  · intro all p each x hx
    obtain ⟨i, rfl⟩ := (all x).mp hx
    exact each i
  · intro general x
    constructor
    · exact general (fun y => ∃ i, entry i = y) (fun i => ⟨i, rfl⟩) x
    · rintro ⟨i, rfl⟩
      exact accurate i

/-- 第四讲的泥炭烟。若另用脑状态解释反应，先前经历须能在这项资料中留下差别。 -/
theorem history {H S Y B : Type} (response : H → S → Y)
    (first second : H) (smoke : S)
    (different : response first smoke ≠ response second smoke) :
    (¬ ∃ f : S → Y, ∀ h, response h smoke = f smoke) ∧
    ∀ (trace : H → B) (react : B → S → Y),
      (∀ h s, response h s = react (trace h) s) → trace first ≠ trace second := by
  constructor
  · rintro ⟨f, same⟩
    exact different ((same first).trans (same second).symm)
  · intro trace react law eq
    apply different
    rw [law first, law second, eq]

/-- 《人类的知识》第六部第八章。此处限于作者先列的理想推断。 -/
theorem analogy {E : Type} (feeling act mine canObserve : E → Prop)
    (causes : E → E → Prop) (b : E) (behaviour : act b)
    (antecedent : ∀ y, act y → ∃ x, causes x y)
    (only : ∀ x y, causes x y → act y → feeling x)
    (noSuchFeeling : ∀ x, feeling x → ¬ mine x)
    (access : ∀ x, feeling x → canObserve x → mine x) :
    ∃ x, feeling x ∧ causes x b ∧ ¬ mine x ∧ ¬ canObserve x := by
  obtain ⟨x, caused⟩ := antecedent b behaviour
  have thought := only x b caused behaviour
  have other := noSuchFeeling x thought
  exact ⟨x, thought, caused, other, fun seen => other (access x thought seen)⟩

/-- 《到自由之路》第四章末。willing 说愿意做，doing 说此刻在做。 -/
def qualified {D W : Type} (useful : W → Prop) (willing : D → W → Prop) (x : D) :=
  ∃ w, useful w ∧ willing x w

theorem floorPay {D W P : Type} [LT P] (useful : W → Prop) (willing doing : D → W → Prop)
    (base : P) (income : D → P)
    (floor : ∀ x, income x = base ∨ base < income x)
    (more : ∀ x, base < income x ↔ qualified useful willing x)
    (idle : D) (available : qualified useful willing idle) (off : ∀ w, ¬ doing idle w) :
    base < income idle ∧
    (∀ x, (∀ w, useful w → ¬ willing x w) → income x = base) ∧
    (¬ ∀ x, base < income x → ∃ w, doing x w) ∧
    (∀ x, ¬ qualified useful willing x → income x < income idle) := by
  have extra := (more idle).mpr available
  have minimum (x : D) (out : ¬ qualified useful willing x) : income x = base :=
    (floor x).elim (fun same => same) (fun h => False.elim (out ((more x).mp h)))
  refine ⟨extra, ?_, ?_, ?_⟩
  · intro x none
    apply minimum
    rintro ⟨w, recognised, yes⟩
    exact none w recognised yes
  · intro require
    obtain ⟨w, h⟩ := require idle extra
    exact off w h
  · intro x out
    exact (minimum x out).symm ▸ extra

/-- 讲演对信念自由竞争的三项要求。 -/
def freeOn {B : Type} (access civil financial : B → Prop) :=
  ∀ b, access b ∧ civil b ∧ financial b

/-- 固定求职者的能力。consider 只指其是否有机会受聘。 -/
theorem competition {B J : Type} (access civil financial : B → Prop)
    (consider : J → B → Prop)
    (noPenalty : ∀ b, financial b → ∀ c j, consider j c → consider j b) :
    (freeOn access civil financial →
      ∀ b c, (∃ j, consider j b) ↔ ∃ j, consider j c) ∧
    (∀ b c, (∀ j, ¬ consider j b) → (∃ j, consider j c) →
      ¬ freeOn access civil financial) ∧
    (∀ fit : J → Prop, (∀ j b, consider j b ↔ fit j) →
      ∀ b c j, consider j b ↔ consider j c) := by
  have transfer (free : freeOn access civil financial) (b c : B) :
      (∃ j, consider j b) → ∃ j, consider j c := by
    rintro ⟨j, h⟩
    exact ⟨j, noPenalty c (free c).2.2 b j h⟩
  refine ⟨fun free b c => ⟨transfer free b c, transfer free c b⟩, ?_, ?_⟩
  · intro b c excluded offer free
    obtain ⟨j, h⟩ := transfer free c b offer
    exact excluded j h
  · intro fit merit b c j
    exact (merit j b).trans (merit j c).symm

/-- 联署者的决议与风险段。E 取讨论中尚不能排除的事态。 -/
def rulesOut {E : Type} (admissible outcome : E → Prop) :=
  ∀ e, admissible e → ¬ outcome e

theorem threat {E : Type} (worldWar hydrogenWar used extinction : E → Prop)
    (resolution : ∀ e, worldWar e → used e)
    (nuclear : ∀ e, hydrogenWar e → used e)
    (risk : ∃ e, hydrogenWar e ∧ extinction e) :
    (¬ rulesOut hydrogenWar extinction) ∧
    (∃ e, used e ∧ extinction e) ∧
    (∀ admissible, rulesOut admissible used →
      rulesOut admissible worldWar ∧ rulesOut admissible hydrogenWar) ∧
    (∀ admissible, (∃ e, admissible e ∧ worldWar e) → ¬ rulesOut admissible used) := by
  obtain ⟨e, war, danger⟩ := risk
  refine ⟨fun safe => safe e war danger, ⟨e, nuclear e war, danger⟩, ?_, ?_⟩
  · intro _ ban
    exact ⟨fun x allowed w => ban x allowed (resolution x w),
      fun x allowed w => ban x allowed (nuclear x w)⟩
  · rintro _ ⟨x, allowed, w⟩ ban
    exact ban x allowed (resolution x w)

/-- 《物的分析》第 400 页。transfer 单列借助光学规律所需的联系。 -/
theorem microscope {O S V L : Type} (stim : O → S) (eye : O → V) (lens : O → L)
    (discern : V → V → Prop) (resolve : L → L → Prop)
    (sameCause : ∀ x y, stim x = stim y → eye x = eye y)
    (red green a b : O) (colour : eye red ≠ eye green)
    (unaided : ¬ discern (eye a) (eye b)) (magnified : resolve (lens a) (lens b))
    (transfer : stim a = stim b → ¬ resolve (lens a) (lens b)) :
    stim red ≠ stim green ∧ stim a ≠ stim b ∧
    ¬ (∀ x y, ¬ discern (eye x) (eye y) → stim x = stim y) := by
  have distinct : stim a ≠ stim b := fun eq => transfer eq magnified
  exact ⟨fun eq => colour (sameCause red green eq), distinct,
    fun recover => distinct (recover a b unaided)⟩

/-- 讲演开头所见之物的范围与随后「一切必有原因」的范围。 -/
def uncaused {D : Type} (cause : D → D → Prop) (x : D) := ¬ ∃ y, cause y x

theorem regress {D : Type} (cause : D → D → Prop) (seen : D → Prop)
    (god : D) (observed : ∀ x, seen x → ∃ y, cause y x) :
    ((∀ x, ∃ y, cause y x) → (∃ y, cause y god) ∧ ¬ ∃ x, uncaused cause x) ∧
    (uncaused cause god → ¬ seen god) ∧
    ((¬ ∀ x, ∃ y, cause y x) ↔ ∃ x, ¬ seen x ∧ uncaused cause x) := by
  have outside (x : D) (u : uncaused cause x) : ¬ seen x := fun h => u (observed x h)
  refine ⟨?_, outside god, ?_⟩
  · intro all
    refine ⟨all god, ?_⟩
    rintro ⟨x, h⟩
    exact h (all x)
  · constructor
    · intro notAll
      apply Classical.byContradiction
      intro none
      apply notAll
      intro x
      exact Classical.byContradiction fun u => none ⟨x, outside x u, u⟩
    · rintro ⟨x, _, u⟩ all
      exact u (all x)

/-- 丢掉次序的整体无法单独给出有方向的比较。 -/
theorem orderLoss {A B : Type} (pair : A → A → B) (r : A → A → Prop)
    (a b : A) (swap : pair a b = pair b a) (yes : r a b) (no : ¬ r b a) :
    ¬ ∃ p : B → Prop, ∀ x y, r x y ↔ p (pair x y) := by
  rintro ⟨p,k⟩
  apply no
  apply (k b a).mpr
  rw [← swap]
  exact (k a b).mp yes

/-- 注 20 所说的实际列举。生成的式子只有逐个给出的谓词与析取。 -/
inductive Enumeration (P : Type) where
  | last (p : P)
  | more (p : P) (rest : Enumeration P)

def satisfies {D P : Type} (holds : P → D → Prop) : Enumeration P → D → Prop
  | .last p, x => holds p x
  | .more p ps, x => holds p x ∨ satisfies holds ps x

theorem generals {D P : Type} (holds : P → D → Prop) (needed : P → Prop)
    (a : D) (rest : List D)
    (complete : ∀ x, x ∈ a :: rest ↔ ∀ p, needed p → holds p x)
    (distinctive : ∀ x ∈ a :: rest, ∃ p, ∀ y, holds p y ↔ y = x) :
    ∃ test : Enumeration P, ∀ y, satisfies holds test y ↔ ∀ p, needed p → holds p y := by
  have build (b : D) (xs : List D)
      (d : ∀ x ∈ b :: xs, ∃ p, ∀ y, holds p y ↔ y = x) :
      ∃ t : Enumeration P, ∀ y, satisfies holds t y ↔ y ∈ b :: xs := by
    induction xs generalizing b with
    | nil =>
      obtain ⟨p, hp⟩ := d b (by simp)
      exact ⟨.last p, fun y => by simp [satisfies, hp]⟩
    | cons c xs ih =>
      obtain ⟨p, hp⟩ := d b (by simp)
      obtain ⟨t, ht⟩ := ih c fun x hx => d x (List.mem_cons_of_mem b hx)
      exact ⟨.more p t, fun y => by simp only [satisfies, hp, ht, List.mem_cons]⟩
  obtain ⟨t, h⟩ := build a rest distinctive
  exact ⟨t, fun y => (h y).trans (complete y)⟩

def derived {F D : Type} (holds : F → D → Prop) (low : F → Prop) (ctx : F → Prop) (f : F) :=
  ∃ p, low p ∧ (∀ x, holds p x ↔ holds f x) ∧ ctx p

theorem coextension {F D : Type} (holds : F → D → Prop) (low ctx : F → Prop)
    (f g : F) (e : ∀ x, holds f x ↔ holds g x) :
    derived holds low ctx f ↔ derived holds low ctx g := by
  constructor
  · rintro ⟨p,l,k,c⟩
    exact ⟨p,l,fun x => (k x).trans (e x),c⟩
  · rintro ⟨p,l,k,c⟩
    exact ⟨p,l,fun x => (k x).trans (e x).symm,c⟩

/-- 第 78 页先讨论谓词性自变量。第 79 页另处理这样一个情形，
    原式在别阶的读法为 q，且有与该阶输入同外延的谓词性代表。 -/
theorem regain {F D : Type} (holds : F → D → Prop) (low ctx : F → Prop) :
    (∀ f, low f → ctx f → derived holds low ctx f) ∧
    (∀ f, low f →
      (∀ p, low p → (∀ x, holds p x ↔ holds f x) → (ctx p ↔ ctx f)) →
      (derived holds low ctx f ↔ ctx f)) ∧
    (∀ f (q : Prop), (∃ p, low p ∧ ∀ x, holds p x ↔ holds f x) →
      (∀ p, low p → (∀ x, holds p x ↔ holds f x) → (ctx p ↔ q)) →
      (derived holds low ctx f ↔ q)) := by
  have viaRep (f : F) (q : Prop) (rep : ∃ p, low p ∧ ∀ x, holds p x ↔ holds f x)
      (ext : ∀ p, low p → (∀ x, holds p x ↔ holds f x) → (ctx p ↔ q)) :
      derived holds low ctx f ↔ q := by
    constructor
    · rintro ⟨p, l, same, c⟩
      exact (ext p l same).mp c
    · intro truth
      obtain ⟨p, l, same⟩ := rep
      exact ⟨p, l, same, (ext p l same).mpr truth⟩
  exact ⟨fun f l c => ⟨f, l, fun _ => Iff.rfl, c⟩,
    fun f l => viaRep f (ctx f) ⟨f, l, fun _ => Iff.rfl⟩, viaRep⟩

def exactlyTwo {D : Type} (p : D → Prop) :=
  ∃ a b, a ≠ b ∧ ∀ x, p x ↔ x = a ∨ x = b

/-- 第 77 页取库克、皮里。第 78 页的衍生函数另须有合格的代表。 -/
theorem wording {F D : Type} (holds : F → D → Prop) (low strange : F → Prop)
    (claim named : F) (cook peary : D) (two : cook ≠ peary)
    (names : ∀ x, holds named x ↔ x = cook ∨ x = peary)
    (same : ∀ x, holds claim x ↔ holds named x) :
    exactlyTwo (holds claim) ∧ exactlyTwo (holds named) ∧
    (derived holds low strange claim ↔ derived holds low strange named) ∧
    (low claim → strange claim → ¬ strange named →
      derived holds low strange named ∧ ¬ strange named) := by
  have e := coextension holds low strange claim named same
  refine ⟨⟨cook, peary, two, fun x => (same x).trans (names x)⟩,
    ⟨cook, peary, two, names⟩, e, ?_⟩
  intro l coincidence plain
  exact ⟨e.mp ((regain holds low strange).1 claim l coincidence), plain⟩

/-- 《我的哲学发展》第 186 页。state x 列出「我遇到 x」所表达的状态中的成分。 -/
def partOf {C : Type} (part whole : C → Prop) := ∀ c, part c → whole c

def inCommon {D C : Type} (person : D → Prop) (state : D → C → Prop) :=
  fun c => ∀ x, person x → state x c

/-- 第 186 页从琼斯推到一个人。第 187 页以从未也永不会听说的人为例。 -/
theorem moor {D C : Type} (person met : D → Prop) (state : D → C → Prop)
    (jones : D) (human : person jones) (meeting : met jones) :
    (∃ x, person x ∧ met x) ∧
    partOf (inCommon person state) (state jones) ∧
    (∀ content, partOf content (inCommon person state) ↔
      ∀ x, person x → partOf content (state x)) ∧
    (∀ (knowsSome : (D → Prop) → Prop) (everHeard canCite : D → Prop),
      (∀ x, canCite x → everHeard x) →
      knowsSome (fun x => person x ∧ ¬ everHeard x) →
      ¬ ∀ p, knowsSome p → ∃ x, canCite x ∧ p x) := by
  refine ⟨⟨jones, human, meeting⟩, fun _ common => common jones human, ?_, ?_⟩
  · intro content
    constructor
    · exact fun inside x hx c hc => inside c hc x hx
    · exact fun every c hc x hx => every x hx c hc
  · intro knowsSome everHeard canCite mention known requirement
    obtain ⟨x, named, _, unheard⟩ := requirement _ known
    exact unheard (mention x named)

/-- 第 126 页。S 取不可分辨。 -/
theorem shades {A : Type} (S : A → A → Prop) (refl : ∀ a, S a a) (x y z : A)
    (xy : S x y) (yz : S y z) (xz : ¬ S x z) :
    (¬ ∀ a b c, S a b → S b c → S a c) ∧
    x ≠ z ∧ ¬ (y = x ∧ y = z) ∧
    (¬ ∀ a b, S a b → a = b) ∧
    (∀ a b, a = b → ∀ c, S a c ↔ S b c) := by
  have ends : x ≠ z := fun e => xz (e ▸ refl x)
  refine ⟨fun trans => xz (trans x y z xy yz), ends, ?_, ?_, ?_⟩
  · exact fun same => ends (same.1.symm.trans same.2)
  · exact fun eq => ends ((eq x y xy).trans (eq y z yz))
  · rintro a b rfl c
    exact Iff.rfl

/-- 第 207 页，先把一般原则用回它自身，另列它能否有相应经验根据。 -/
theorem empiricism {P : Type} (actual know experiential : P → Prop) (e : P)
    (scope : actual e → ∀ p, know p → experiential p) :
    actual e → (know e → experiential e) ∧ (¬ experiential e → ¬ know e) := by
  intro truth
  have applies := scope truth e
  exact ⟨applies, fun gap known => gap (applies known)⟩

/-- 第 382–383 页。保持对应关系不变，分别用经验和事实来限定它的另一端。 -/
def correspondsTo {P F : Type} (rel : P → F → Prop) (kind : F → Prop) (p : P) :=
  ∃ f, kind f ∧ rel p f

theorem stillTrue {P F : Type} (rel : P → F → Prop) (fact experienced : F → Prop)
    (actual : ∀ f, experienced f → fact f) :
    let verifiable := correspondsTo rel experienced
    let trueOf := correspondsTo rel fact
    (∀ p, verifiable p → trueOf p) ∧
    (∀ p, (trueOf p ∧ ¬ verifiable p) ↔
      ((∃ f, fact f ∧ rel p f) ∧ ∀ f, fact f → rel p f → ¬ experienced f)) := by
  intro verifiable trueOf
  constructor
  · rintro p ⟨f, experience, link⟩
    exact ⟨f, actual f experience, link⟩
  · intro p
    constructor
    · rintro ⟨truth, no⟩
      exact ⟨truth, fun f _ link exp => no ⟨f, exp, link⟩⟩
    · rintro ⟨truth, none⟩
      refine ⟨truth, ?_⟩
      rintro ⟨f, exp, link⟩
      exact none f (actual f exp) link exp

inductive Chain {E : Type} (step : E → E → Prop) : E → E → Prop where
  | link {a b} : step a b → Chain step a b
  | join {a b c} : Chain step a b → Chain step b c → Chain step a c

/-- 第 202 页。符合准持存所说情形的一件事，在邻近时刻有近处相似的事。 -/
def continuation {E T S : Type} (time : E → T) (place : E → S)
    (nearTime : T → T → Prop) (nearPlace : S → S → Prop)
    (similar : E → E → Prop) (a b : E) :=
  nearTime (time a) (time b) ∧ nearPlace (place a) (place b) ∧ similar a b

theorem drift {E T S : Type} (time : E → T) (place : E → S)
    (nearTime : T → T → Prop) (nearPlace : S → S → Prop)
    (similar : E → E → Prop) (record : E → Prop) (a : E) (first : record a)
    (usual : ∀ t, nearTime (time a) t →
        ∃ b, time b = t ∧ nearPlace (place a) (place b) ∧ similar a b)
    (recognise : ∀ x y, continuation time place nearTime nearPlace similar x y →
        record x → record y) :
    let step := continuation time place nearTime nearPlace similar
    (∀ t, nearTime (time a) t → ∃ b, time b = t ∧ step a b ∧ record b) ∧
    (∀ b, Chain step a b → record b) := by
  intro step
  constructor
  · intro t close
    obtain ⟨b, date, near, like⟩ := usual t close
    have link : step a b := ⟨date.symm ▸ close, near, like⟩
    exact ⟨b, date, link, recognise a b link first⟩
  · have extend (x y : E) (path : Chain step x y) : record x → record y := by
      induction path with
      | link h => exact recognise _ _ h
      | join _ _ left right => exact fun start => right (left start)
    exact fun b path => extend a b path first

/-- 第 203 页。自然数计要检查的层数。事件及时空位置本身未作编号。 -/
def refined {E : Type} (cause touches : E → E → Prop) (between : E → E → E → Prop) :
    Nat → E → E → Prop
  | 0, x, z => cause x z
  | n+1, x, z => cause x z ∧ (touches x z ∨
      ∃ y, between x y z ∧ refined cause touches between n x y ∧
        refined cause touches between n y z)

theorem gaps {E : Type} (cause touches : E → E → Prop) (between : E → E → E → Prop)
    (continuity : ∀ x z, cause x z → ¬ touches x z →
      ∃ y, between x y z ∧ cause x y ∧ cause y z) :
    ∀ n x z, cause x z → refined cause touches between n x z := by
  intro n
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih =>
    intro x z link
    refine ⟨link, ?_⟩
    by_cases close : touches x z
    · exact Or.inl close
    · obtain ⟨y, middle, first, second⟩ := continuity x z link close
      exact Or.inr ⟨y, middle, ih x y first, ih y z second⟩

/-- 用保留关系的双向配对来表示这里所说的一种时空结构对应。 -/
def samePattern {A B : Type} (r : A → A → Prop) (s : B → B → Prop) :=
  ∃ (f : A → B) (g : B → A), (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) ∧
    ∀ x y, r x y ↔ s (f x) (f y)

/-- 在第四公设所设想的共同来源下，沿广播的两段传递比较听者所感。 -/
theorem broadcast {A W I : Type} {S : I → Type}
    (source : A → A → Prop) (wave : W → W → Prop) (heard : ∀ i, S i → S i → Prop)
    (transmit : samePattern source wave) (receive : ∀ i, samePattern wave (heard i)) :
    (∀ i, samePattern source (heard i)) ∧ (∀ i j, samePattern (heard i) (heard j)) := by
  have compose {D E F : Type} {r : D → D → Prop} {s : E → E → Prop} {t : F → F → Prop}
      (p : samePattern r s) (q : samePattern s t) : samePattern r t := by
    obtain ⟨f, g, gf, fg, keep⟩ := p
    obtain ⟨h, k, kh, hk, next⟩ := q
    exact ⟨fun x => h (f x), fun y => g (k y), fun x => by simp only [kh, gf],
      fun y => by simp only [fg, hk], fun x y => (keep x y).trans (next _ _)⟩
  have fromCentre := fun i => compose transmit (receive i)
  refine ⟨fromCentre, ?_⟩
  intro i j
  obtain ⟨f, g, gf, fg, keep⟩ := fromCentre i
  have back : samePattern (heard i) source := by
    refine ⟨g, f, fg, gf, ?_⟩
    intro x y
    have e := (keep (g x) (g y)).symm
    rw [fg, fg] at e
    exact e
  exact compose back (fromCentre j)

def both {H : Type} (a b : H → Prop) := fun h => a h ∧ b h

def allThree {H : Type} (a b rule : H → Prop) := both a (both b rule)

/-- 第 204 页，先在同一证据下读作三项合取。 -/
theorem joint {H P : Type} [LE P] [Add P] (chance : (H → Prop) → P)
    (disjointSum : ∀ f g : H → Prop, (∀ h, f h → ¬ g h) →
      chance (fun h => f h ∨ g h) = chance f + chance g)
    (nonnegative : ∀ f g, chance f ≤ chance f + chance g)
    (a b rule : H → Prop) :
    chance (allThree a b rule) ≤ chance a ∧
    chance (allThree a b rule) ≤ chance b ∧
    chance (allThree a b rule) ≤ chance rule := by
  have limit (f g : H → Prop) (included : ∀ h, f h → g h) : chance f ≤ chance g := by
    let rest := fun h => g h ∧ ¬ f h
    have parts : g = fun h => f h ∨ rest h := by
      apply funext
      intro h
      apply propext
      constructor
      · intro hg
        exact (Classical.em (f h)).elim Or.inl (fun no => Or.inr ⟨hg, no⟩)
      · exact fun either => either.elim (included h) And.left
    have sum : chance g = chance f + chance rest :=
      (congrArg chance parts).trans (disjointSum f rest (fun _ hf r => r.2 hf))
    exact sum.symm ▸ nonnegative f rest
  exact ⟨limit _ _ (fun _ h => h.1), limit _ _ (fun _ h => h.2.1),
    limit _ _ (fun _ h => h.2.2)⟩

/-- 《权力论》第 35 页。只取想实现而且确已实现的效果。 -/
def achieved {G : Type} (intended done : G → Prop) :=
  fun g => intended g ∧ done g

def includes {G : Type} (a b : G → Prop) := ∀ g, b g → a g

theorem painters {G : Type} (intended a b : G → Prop)
    (picture wealth : G) (art : intended picture) (money : intended wealth)
    (paints : a picture) (notRich : ¬ a wealth) (rich : b wealth) (notPainted : ¬ b picture) :
    (¬ includes (achieved intended a) (achieved intended b)) ∧
    (¬ includes (achieved intended b) (achieved intended a)) := by
  exact ⟨fun cover => notRich (cover wealth ⟨money, rich⟩).2,
    fun cover => notPainted (cover picture ⟨art, paints⟩).2⟩

/-- 同一例只计所举的两项。满足愿望的项数相同，实现的愿望却不同。 -/
theorem scale {G : Type} (picture wealth : G) (a b : G → Prop)
    (paints : a picture) (notRich : ¬ a wealth) (rich : b wealth) (notPainted : ¬ b picture) :
    let wants := fun g => g = picture ∨ g = wealth
    (∀ g, achieved wants a g ↔ g = picture) ∧
    (∀ g, achieved wants b g ↔ g = wealth) ∧
    (achieved wants a ≠ achieved wants b) ∧
    (∃ f : {g // achieved wants a g} → {g // achieved wants b g},
      (∀ x y, f x = f y → x = y) ∧ ∀ y, ∃ x, f x = y) := by
  intro wants
  have first (g : G) : achieved wants a g ↔ g = picture := by
    constructor
    · rintro ⟨h | h, yes⟩
      · exact h
      · exact False.elim (notRich (h ▸ yes))
    · rintro rfl
      exact ⟨Or.inl rfl, paints⟩
  have second (g : G) : achieved wants b g ↔ g = wealth := by
    constructor
    · rintro ⟨h | h, yes⟩
      · exact False.elim (notPainted (h ▸ yes))
      · exact h
    · rintro rfl
      exact ⟨Or.inr rfl, rich⟩
  refine ⟨first, second, ?_, ?_⟩
  · intro same
    have h := (first picture).mpr rfl
    rw [same] at h
    exact notPainted h.2
  · refine ⟨fun _ => ⟨wealth, (second _).mpr rfl⟩, ?_, ?_⟩
    · intro x y _
      exact Subtype.eq (((first _).mp x.property).trans ((first _).mp y.property).symm)
    · intro y
      exact ⟨⟨picture, (first _).mpr rfl⟩, Subtype.eq ((second _).mp y.property).symm⟩

/-- 第 290 页将公共秩序的必要理由与不煽动违法的宣传连读。 -/
theorem interference {D : Type} (technical order limit propaganda incite : D → Prop)
    (reason : ∀ x, ¬ technical x → limit x → order x)
    (tolerance : ∀ x, propaganda x → ¬ incite x → ¬ limit x) :
    (∀ x, ¬ technical x → ¬ order x → ¬ limit x) ∧
    (∀ x, propaganda x → ¬ technical x → limit x → order x ∧ incite x) := by
  refine ⟨fun x no weak ban => weak (reason x no ban), ?_⟩
  intro x speech free ban
  exact ⟨reason x free ban, Classical.byContradiction fun none => tolerance x speech none ban⟩

/-- 第 204 页的另一种读法。其余两项作为新证据，以条件概率的乘法公式逐项比较。 -/
theorem givenTwo {H P : Type} [LT P] [Mul P] (zero : P)
    (chance : (H → Prop) → P) (given : (H → Prop) → (H → Prop) → P)
    (product : ∀ f g, zero < chance g → given f g * chance g = chance (both f g))
    (cancel : ∀ x y z : P, zero < z → (x < y ↔ x * z < y * z))
    (a b rule : H → Prop) (br : zero < chance (both b rule))
    (ar : zero < chance (both a rule)) (ab : zero < chance (both a b)) :
    (chance a < given a (both b rule) ∧ chance b < given b (both a rule) ∧
      chance rule < given rule (both a b)) ↔
    (chance a * chance (both b rule) < chance (allThree a b rule) ∧
     chance b * chance (both a rule) < chance (allThree a b rule) ∧
     chance rule * chance (both a b) < chance (allThree a b rule)) := by
  have compare (f g : H → Prop) (positive : zero < chance g)
      (same : both f g = allThree a b rule) :
      chance f < given f g ↔ chance f * chance g < chance (allThree a b rule) := by
    rw [cancel _ _ _ positive, product _ _ positive, same]
  refine and_congr (compare a _ br rfl) (and_congr (compare b _ ar ?_) (compare rule _ ab ?_))
  · exact funext fun h => propext
      ⟨fun v => ⟨v.2.1, v.1, v.2.2⟩, fun v => ⟨v.2.1, v.1, v.2.2⟩⟩
  · exact funext fun h => propext
      ⟨fun v => ⟨v.2.1, v.2.2, v.1⟩, fun v => ⟨v.2.2, v.1, v.2.1⟩⟩

/-- 以这次说话确实指到的人为评价对象。 -/
def ofReferent {D : Type} (refers p : D → Prop) := ∃ x, refers x ∧ p x

theorem failedUse {D : Type} (king wise refers : D → Prop)
    (apt : ∀ x, refers x → king x) (empty : ∀ x, ¬ king x) :
    (¬ ∃ x, refers x) ∧ ¬ ofReferent refers wise ∧
    ¬ ofReferent refers (fun x => ¬ wise x) ∧
    ¬ theOne king wise ∧ ¬ theOne king (fun x => ¬ wise x) := by
  have none : ¬ ∃ x, refers x := by
    rintro ⟨x, h⟩
    exact empty x (apt x h)
  have miss (p : D → Prop) : ¬ ofReferent refers p := by
    rintro ⟨x, h, _⟩
    exact none ⟨x, h⟩
  have absent (p : D → Prop) : ¬ theOne king p := by
    rintro ⟨x, h, _⟩
    exact empty x ((h x).mpr rfl)
  exact ⟨none, miss _, miss _, absent _, absent _⟩

/-- 罗素据整句的真假作否定。合读两文时，另列出成功指到唯一国王的条件。 -/
theorem recoveredUse {D : Type} (king wise refers : D → Prop) :
    (¬ theOne king wise ↔ (¬ ∃ a, ∀ y, king y ↔ y = a) ∨
      theOne king (fun x => ¬ wise x)) ∧
    ∀ a, (∀ y, king y ↔ y = a) → (∀ y, refers y ↔ y = a) →
      (theOne king wise ↔ ofReferent refers wise) ∧
      (¬ theOne king wise ↔ ofReferent refers (fun x => ¬ wise x)) := by
  have atKing (p : D → Prop) (a : D) (u : ∀ y, king y ↔ y = a) :
      theOne king p ↔ p a := by
    constructor
    · rintro ⟨x, h, px⟩
      exact ((u x).mp ((h x).mpr rfl)) ▸ px
    · exact fun pa => ⟨a, u, pa⟩
  constructor
  · constructor
    · intro h
      by_cases ex : ∃ a, ∀ y, king y ↔ y = a
      · obtain ⟨a, u⟩ := ex
        exact Or.inr ⟨a, u, fun w => h ⟨a, u, w⟩⟩
      · exact Or.inl ex
    · rintro (none | ⟨a, u, nw⟩) h
      · obtain ⟨a, u, _⟩ := h
        exact none ⟨a, u⟩
      · exact nw ((atKing wise a u).mp h)
  · intro a u r
    have target (p : D → Prop) : ofReferent refers p ↔ p a := by
      constructor
      · rintro ⟨x, h, px⟩
        exact ((r x).mp h) ▸ px
      · exact fun pa => ⟨a, (r a).mpr rfl, pa⟩
    exact ⟨(atKing wise a u).trans (target wise).symm,
      (not_congr (atKing wise a u)).trans (target (fun x => ¬ wise x)).symm⟩

/-- 第 255 页依上下文校读作 x S y、x′ S y′。印本的配法另见 Scope。 -/

theorem stimulus {D : Type} (S : D → D → Prop)
    (unique : ∀ a b c, S a b → S a c → b = c) (x x' y y' : D)
    (h : S x y) (g : S x' y') (d : y ≠ y') : x ≠ x' := by
  rintro rfl
  exact d (unique x _ _ h g)

/-- 第 255 页。三英尺处看得出的变化，半英里处可以看不出。 -/
theorem frown {E N F : Type} (near : E → N) (far : E → F) (plain frowning : E)
    (close : near plain ≠ near frowning) (distant : far plain = far frowning)
    (project : N → F) (law : ∀ x, project (near x) = far x) :
    (∃ n m, n ≠ m ∧ project n = project m) ∧
    (¬ ∃ restore : F → N, ∀ x, restore (far x) = near x) ∧
    (∀ x y, far x ≠ far y → near x ≠ near y) := by
  refine ⟨⟨near plain, near frowning, close, ?_⟩, ?_, ?_⟩
  · exact (law plain).trans (distant.trans (law frowning).symm)
  · rintro ⟨restore, h⟩
    exact close ((h plain).symm.trans ((congrArg restore distant).trans (h frowning)))
  · intro x y diff same
    exact diff ((law x).symm.trans ((congrArg project same).trans (law y)))

def past {E : Type} (earlier : E → E → Prop) (present : E → Prop) (a : E) :=
  ∀ x, present x → earlier a x

def together {T E : Type} (present : T → E → Prop) (a b : E) :=
  ∃ t, present t a ∧ present t b

/-- 第 227 页第 9 条与第 233 页 b–d。A、B 同感，B、C 同感，A、C 未同感。 -/
theorem pastAll {T E : Type} (earlier : E → E → Prop)
    (present remembered : T → E → Prop) (strict : ∀ x, ¬ earlier x x)
    (memory : ∀ t x, remembered t x → past earlier (present t) x)
    (s t : T) (a b c : E) (ab : earlier a b)
    (sa : present s a) (sb : present s b) (tb : present t b) (tc : present t c)
    (recall : remembered t a) (apart : ¬ together present a c) :
    ((∃ y, present s y ∧ earlier a y) ∧ ¬ past earlier (present s) a) ∧
    (past earlier (present t) a ∧ ¬ present t a) ∧
    (present s b ∧ present t b ∧ present s ≠ present t) ∧
    ¬ (∀ x y z, together present x y → together present y z → together present x z) := by
  have before := memory t a recall
  have absent : ¬ present t a := fun h => strict a (before a h)
  exact ⟨⟨⟨b, sb, ab⟩, fun p => strict a (p a sa)⟩, ⟨before, absent⟩,
    ⟨sb, tb, fun e => absent (e ▸ sa)⟩,
    fun tr => apart (tr a b c ⟨s, sa, sb⟩ ⟨t, tb, tc⟩)⟩

/-- 第 232 页。overlap 表同时，before 表完全在先。 -/
def instant {E : Type} (overlap : E → E → Prop) (i : E → Prop) :=
  ∀ x, i x ↔ ∀ y, i y → overlap x y

def anterior {E : Type} (before : E → E → Prop) (i j : E → Prop) :=
  ∃ x y, i x ∧ j y ∧ before x y

def earlyPart {E : Type} (overlap before : E → E → Prop) (e b : E) :=
  (∀ x, overlap x e → overlap x b) ∧ (∀ x, before x e → ¬ overlap x b)

def beginning {E : Type} (overlap before : E → E → Prop) (b x : E) :=
  ∀ e, earlyPart overlap before e b → overlap x e

def orderedInstants {E : Type} (overlap before : E → E → Prop) :=
  (∀ i, instant overlap i → ¬ anterior before i i) ∧
  (∀ i j, instant overlap i → instant overlap j → i ≠ j →
      anterior before i j ∨ anterior before j i) ∧
  (∀ i j k, instant overlap j → anterior before i j →
      anterior before j k → anterior before i k)

/-- 按第 232–233 页关于早期部分的假定，接通瞬间的两次比较，
    再证每件事的开始正是包含这件事的一个瞬间。 -/
theorem wholeReturn {E : Type} (overlap before : E → E → Prop)
    (refl : ∀ x, overlap x x)
    (symm : ∀ x y, overlap x y → overlap y x)
    (apart : ∀ x y, before x y → ¬ overlap x y)
    (tr : ∀ x y z, before x y → before y z → before x z)
    (cmp : ∀ x y, ¬ overlap x y → before x y ∨ before y x)
    (start : ∀ c b d, overlap c b → before c d →
      ∃ e, earlyPart overlap before e b ∧ before e d) :
    (∀ i j : E → Prop, (∀ x, i x ↔ j x) →
      ¬ ∃ r : (E → Prop) → (E → Prop) → Prop, (∀ k, ¬ r k k) ∧ r i j) ∧
    orderedInstants overlap before ∧
    (∀ b, instant overlap (beginning overlap before b) ∧ beginning overlap before b b) := by
  have touches (e b : E) (early : earlyPart overlap before e b) : overlap e b :=
    early.1 e (refl e)
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro i j same ⟨r, strict, precedes⟩
    have eq : i = j := funext fun x => propext (same x)
    exact strict j (eq ▸ precedes)
  · rintro i hi ⟨x, y, ix, iy, h⟩
    exact apart x y h ((hi x).mp ix y iy)
  · intro i j hi hj diff
    apply Classical.byContradiction
    intro none
    have bothWays (x y : E) (ix : i x) (jy : j y) :
        overlap x y ∧ overlap y x := by
      have neither : ¬ (before x y ∨ before y x) := by
        rintro (p | p)
        · exact none (Or.inl ⟨x, y, ix, jy, p⟩)
        · exact none (Or.inr ⟨y, x, jy, ix, p⟩)
      exact ⟨Classical.byContradiction fun h => neither (cmp x y h),
        Classical.byContradiction fun h => neither (cmp y x h).symm⟩
    exact diff (funext fun x => propext
      ⟨fun ix => (hj x).mpr fun y jy => (bothWays x y ix jy).1,
       fun jx => (hi x).mpr fun y iy => (bothWays y x iy jx).2⟩)
  · rintro i j k hj ⟨a, b, ia, jb, ab⟩ ⟨c, d, jc, kd, cd⟩
    obtain ⟨e, early, ed⟩ := start c b d ((hj c).mp jc b jb) cd
    have disjoint : ¬ overlap a e := fun h => apart a b ab (early.1 a h)
    rcases cmp a e disjoint with ae | ea
    · exact ⟨a, d, ia, kd, tr a e d ae ed⟩
    · exact False.elim (apart e b (tr e a b ea ab) (touches e b early))
  · intro b
    have self : earlyPart overlap before b b :=
      ⟨fun _ h => h, fun x => apart x b⟩
    have each (e : E) (early : earlyPart overlap before e b) :
        beginning overlap before b e := by
      intro f other
      apply Classical.byContradiction
      intro separate
      rcases cmp e f separate with ef | fe
      · exact other.2 e ef (touches e b early)
      · exact early.2 f fe (touches f b other)
    have noBefore (x y : E) (hx : beginning overlap before b x)
        (hy : beginning overlap before b y) : ¬ before x y := by
      intro xy
      obtain ⟨e, early, ey⟩ := start x b y (hx b self) xy
      exact apart e y ey (symm y e (hy e early))
    refine ⟨?_, fun e early => symm _ _ (touches e b early)⟩
    intro x
    constructor
    · intro hx y hy
      apply Classical.byContradiction
      exact fun h => (cmp x y h).elim (noBefore x y hx hy) (noBefore y x hy hx)
    · exact fun all e early => all e (each e early)

end Read.Russell

namespace Scope.Russell
open Read.Russell

/-- 先指定甲是唯一作者。把国王所问的「斯科特是不是甲」换成「斯科特是否独自写了这本书」。 -/
theorem altered_scott : ¬ (
    ∀ {D : Type} (wrote : D → Prop) (s : D), (holdsTopic wrote (authorship s) ↔ theOne wrote fun (x : D) => s = x) ∧ (holdsTopic wrote (authorship s) ↔ ∀ (y : D), wrote y ↔ y = s) ∧ authorship s ≠ Topic.same s s ∧ ∀ (asks : Topic D → Prop) (a : D), (∀ (y : D), wrote y ↔ y = a) → ((theOne wrote fun (x : D) => asks (Topic.same s x)) ↔ asks (authorship s))) := by
  intro h
  let s := "Scott"
  let wrote : String → Prop := fun x => x = s
  let asks : Topic String → Prop := fun q => q = authorship s
  have u : ∀ x, wrote x ↔ x = s := fun _ => Iff.rfl
  obtain ⟨x, _, e⟩ := ((h wrote s).2.2.2 asks s u).mpr rfl
  cases e

/-- 保留从脑状态到心态的推断，撤去反向对应，仍由给定时刻的心态回推物质历程。 -/
theorem altered_twoTimes : ¬ (
    ∀ {H T X B M : Type} (config : H → T → X) (i j : T) (solve : X → X → T → X), (∀ (h : H) (t : T), config h t = solve (config h i) (config h j) t) → (determines config fun (t : T) => t = i ∨ t = j) ∧ ∀ (brain : X → B) (mind : B → M), (∀ (x y : X), brain x = brain y → x = y) → (∀ (x y : B), x = y → mind x = mind y) → ∀ (dates : T → Prop), determines config dates → ∀ (h k : H), (∀ (t : T), dates t → mind (brain (config h t)) = mind (brain (config k t))) → ∀ (t : T), (config h t, mind (brain (config h t))) = (config k t, mind (brain (config k t)))) := by
  intro h
  let config : String → String → String := fun brain _ => brain
  let solve : String → String → String → String := fun x _ _ => x
  let mind : String → Unit := fun _ => ()
  have claim := h (B := String) (M := Unit) config "初时" "次时" solve (fun _ _ => rfl)
  have both := claim.2 id mind (fun _ _ e => e) (fun _ _ _ => rfl) _ claim.1
    "脑状态甲" "脑状态乙" (fun _ _ => rfl) "初时"
  exact (by decide : "脑状态甲" ≠ "脑状态乙") (congrArg Prod.fst both)

/-- 照《物的分析》第 255 页印本写作 xSx′、ySy′，仍由 y 和 y′ 相异推 x 和 x′ 相异。 -/
theorem altered_stimulus : ¬ (
    ∀ {D : Type} (S : D → D → Prop), (∀ a b c, S a b → S a c → b = c) → ∀ x x' y y', S x x' → S y y' → y ≠ y' → x ≠ x') := by
  intro h
  let appearance := "外观"
  let near := "近处皱眉"
  let S := fun (_ y : String) => y = appearance
  have unique : ∀ a b c, S a b → S a c → b = c :=
    fun _ _ _ p q => p.trans q.symm
  have different : near ≠ appearance := by decide
  exact h S unique appearance appearance near appearance rfl rfl different rfl

end Scope.Russell
