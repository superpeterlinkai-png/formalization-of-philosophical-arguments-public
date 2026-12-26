namespace Recheck.SongMingStudy

/- 《通书》〈公明〉前句的「公于人」与后句的「能公于人」暂分开记。
A 公于己，B 公于人，C 能公于人。b 是由实际做到推到能做到的附加前提。 -/
theorem twoWordings (A B C : Prop) (first : A → B) (b : B → C)
    (next : ¬ (¬ A ∧ C)) (stable : ¬ ¬ A → A) :
    (A ↔ B) ∧ (B ↔ C) ∧ (C ↔ A) := by
  have back (c : C) : A := stable (fun a => next ⟨a,c⟩)
  exact ⟨⟨first,fun hb => back (b hb)⟩,⟨b,fun hc => first (back hc)⟩,⟨back,fun ha => b (first ha)⟩⟩

/-- 若要求不论另两句如何取值都能由 C 回到 A，所需的恰好是 A 的稳定性。 -/
theorem doubleNegation (A : Prop) :
    (∀ B C : Prop, (A → B) → (B → C) → ¬ (¬ A ∧ C) → C → A) ↔ (¬ ¬ A → A) := by
  constructor
  · intro all h
    exact all True True (fun _ => trivial) id (fun pair => h pair.1) trivial
  · intro h B C first b next
    exact (twoWordings A B C first b next h).2.2.mp

/-- 若「公于人」与「能公于人」分记，却不使用由前到后的步骤。 -/
theorem withoutBridge : ∃ A B C : Prop, (A → B) ∧ ¬ (¬ A ∧ C) ∧ B ∧ ¬ A :=
  ⟨False,True,False,fun _ => trivial, fun h => h.2,trivial,id⟩

/- 《正蒙》〈太和〉。在一条给定的历程中，Q 有气，F 聚为物，V 散入太虚。
只有另外给出严格先后，反复才保证越过任一指定步数。 -/
variable {T : Type}

structure Change (R : T → T → Prop) (Q F V : T → Prop) : Prop where
  gather : ∀ t, Q t → ∃ u, R t u ∧ F u
  scatter : ∀ u, F u → ∃ v, R u v ∧ V v
  there : ∀ v, V v → Q v

inductive Rounds (R : T → T → Prop) (F V : T → Prop) (start : T) :
    Nat → T → Prop where
  | nil : Rounds R F V start 0 start
  | add {n t u v} : Rounds R F V start n t → R t u → F u → R u v → V v →
      Rounds R F V start (n+1) v

theorem arbitrarilyMany (R : T → T → Prop) (Q F V : T → Prop) (c : Change R Q F V)
    (start : T) (has : Q start) (n : Nat) :
    ∃ t, Rounds R F V start n t ∧ Q t := by
  induction n with
  | zero => exact ⟨start,.nil,has⟩
  | succ n ih =>
    obtain ⟨x,p,h⟩ := ih
    obtain ⟨u,r,f⟩ := c.gather x h
    obtain ⟨v,s,g⟩ := c.scatter u f
    exact ⟨v,.add p r f s g,c.there v g⟩

theorem laterStage (R : T → T → Prop) (F V : T → Prop) (start t : T) (n : Nat)
    (rank : T → Nat) (later : ∀ u v, R u v → rank u < rank v) (p : Rounds R F V start n t) :
    rank start + 2 * n ≤ rank t := by
  induction p with
  | nil => simp
  | add _ r _ s _ ih =>
    have hr := later _ _ r
    have hs := later _ _ s
    omega

theorem noLastFormless (R : T → T → Prop) (Q F V H : T → Prop)
    (c : Change R Q F V) (start : T) (q : Q start) (noShape : ∀ v, V v → ¬ H v)
    (rank : T → Nat) (later : ∀ u v, R u v → rank u < rank v) (n : Nat) :
    ∃ v, n < rank v ∧ Q v ∧ ¬ H v := by
  obtain ⟨t,p,h⟩ := arbitrarilyMany R Q F V c start q n
  have h1 := laterStage R F V start t n rank later p
  obtain ⟨u,r,f⟩ := c.gather t h
  obtain ⟨v,s,g⟩ := c.scatter u f
  have hr := later _ _ r
  have hs := later _ _ s
  exact ⟨v,by omega,c.there v g,noShape v g⟩

theorem repeatedIndex :
    ∃ R : Unit → Unit → Prop, ∃ Q F V : Unit → Prop,
      Change R Q F V ∧ Q () ∧ (∀ n, Rounds R F V () n ()) ∧
      ¬ ∃ rank : Unit → Nat, ∀ u v, R u v → rank u < rank v := by
  let U : Unit → Prop := fun _ => True
  let R : Unit → Unit → Prop := fun _ _ => True
  have c : Change R U U U :=
    ⟨fun _ _ => ⟨(),trivial,trivial⟩,fun _ _ => ⟨(),trivial,trivial⟩,fun _ h => h⟩
  refine ⟨R,U,U,U,c,trivial,?_,?_⟩
  · intro n
    obtain ⟨⟨⟩,p,_⟩ := arbitrarilyMany R U U U c () trivial n
    exact p
  · rintro ⟨rank,h⟩
    exact Nat.lt_irrefl _ (h () () trivial)

/- 《朱子语类》卷十八，淳记诉田事。D 是可用的邻契，S 是所查各处。
一处的两种候选记载用 Bool 示意。所见记录可以稀疏，也可以相互抵触。 -/
variable {D S : Type}

def fits (mark : D → S → Bool → Prop) (plan : S → Bool) :=
  ∀ d s b, mark d s b → plan s = b

def compatible (mark : D → S → Bool → Prop) :=
  ∀ d e s b c, mark d s b → mark e s c → b = c

def covered (mark : D → S → Bool → Prop) :=
  ∀ s, ∃ d b, mark d s b

theorem possiblePlan (m : D → S → Bool → Prop) :
    (∃ f, fits m f) ↔ compatible m := by
  constructor
  · rintro ⟨f,h⟩ d e s b c hb hc
    exact (h d s b hb).symm.trans (h e s c hc)
  · intro agree
    let choose (s : S) := @ite Bool (∃ d, m d s true) (Classical.propDecidable _) true false
    refine ⟨choose,?_⟩
    intro d s b h
    dsimp [choose]
    split
    · rename_i yes
      obtain ⟨e,he⟩ := yes
      exact agree e d s true b he h
    · rename_i no
      cases b
      · rfl
      · exact False.elim (no ⟨d,h⟩)

/-- 指定的一处能由契据唯一断定，恰须有契据涉及它。先须有一份相容方案。 -/
theorem settledHere (m : D → S → Bool → Prop) (f : S → Bool) (ok : fits m f) (s : S) :
    (∀ g, fits m g → g s = f s) ↔ (∃ d b, m d s b) := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro missing
    let g (x : S) := @ite Bool (x = s) (Classical.propDecidable _) (!f x) (f x)
    have hg : fits m g := by
      intro d x b p
      have ne : x ≠ s := by
        intro e
        exact missing ⟨d,b,e ▸ p⟩
      simpa [g,ne] using ok d x b p
    have eq := h g hg
    simp [g] at eq
  · rintro ⟨d,b,p⟩ g hg
    exact (hg d s b p).trans (ok d s b p).symm

theorem onePlan (m : D → S → Bool → Prop) :
    (∃ f, fits m f ∧ ∀ g, fits m g → g = f) ↔ compatible m ∧ covered m := by
  constructor
  · rintro ⟨f,h,only⟩
    refine ⟨(possiblePlan m).mp ⟨f,h⟩,?_⟩
    intro s
    exact (settledHere m f h s).mp fun g hg => congrFun (only g hg) s
  · rintro ⟨a,b⟩
    obtain ⟨f,h⟩ := (possiblePlan m).mpr a
    exact ⟨f,h,fun g hg => funext fun s => (settledHere m f h s).mpr (b s) g hg⟩

/-- 拿到新契时，只能在原来的方案中筛选。原已查明的部分不必再猜。 -/
theorem addRecord (m n : D → S → Bool → Prop) (g : S → Bool) :
    fits (fun d s b => m d s b ∨ n d s b) g ↔ fits m g ∧ fits n g := by
  constructor
  · intro h
    exact ⟨fun d s b p => h d s b (Or.inl p),fun d s b p => h d s b (Or.inr p)⟩
  · rintro ⟨hm,hn⟩ d s b h
    exact h.elim (hm d s b) (hn d s b)

/- 若据同一物的有限项逐一理会，而且已明者不失，就可取得共同的阶段。
这里刻意只选一张有限表，不把「天下之物」限为有限。 -/
theorem commonStage {X : Type} (know : Nat → X → Prop)
    (grows : ∀ i x, know i x → know (i+1) x)
    (seen : ∀ x, ∃ i, know i x) (items : List X) :
    ∃ n, ∀ i, n ≤ i → ∀ x, x ∈ items → know i x := by
  have later (x : X) (n i : Nat) (hn : know n x) (le : n ≤ i) : know i x := by
    induction le with
    | refl => exact hn
    | step _ ih => exact grows _ _ ih
  induction items with
  | nil => exact ⟨0,fun _ _ x hx => by cases hx⟩
  | cons x xs ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨j,hj⟩ := seen x
    refine ⟨n+j,?_⟩
    intro i hi y hy
    cases hy with
    | head => exact later _ _ _ hj (by omega)
    | tail _ h => exact hn i (by omega) y h

/- 《大学章句》传十章「所恶于上，毋以使下」等六句。
bad p a 指我不愿从 p 这面受到 a，ban q a 指我不可向 q 这面施行 a。
此处只考这六句要求列入的禁条。 -/
inductive Side where
  | above | below | ahead | behind | left | right

def across : Side → Side
  | .above => .below
  | .below => .above
  | .ahead => .behind
  | .behind => .ahead
  | .left => .right
  | .right => .left

theorem twice (p : Side) : across (across p) = p := by cases p <;> rfl

def measure {A : Type} (bad ban : Side → A → Prop) :=
  ∀ p a, bad p a → ban (across p) a

theorem requiredBans {A : Type} (bad : Side → A → Prop) (q : Side) (a : A) :
    (∀ ban, measure bad ban → ban q a) ↔ bad (across q) a := by
  constructor
  · intro h
    exact h (fun p b => bad (across p) b) (fun p b v => by simpa [twice] using v)
  · intro h ban rule
    simpa [twice] using rule (across q) a h

/-- 上有所恶而下未有所恶时，同一件事未必被要求向上、向下都禁。 -/
theorem particularDirection :
    ∃ bad ban : Side → Unit → Prop, measure bad ban ∧ bad .above () ∧
      ban .below () ∧ ¬ ban .above () := by
  refine ⟨fun p _ => p = .above,fun p _ => p = .below,?_,rfl,rfl,?_⟩
  · intro p _ e
    cases e
    rfl
  · intro h
    cases h


/- 《大学问》「意所在之事谓之物」。
每念有所指，与所有应考察的事都有一念指向，是不同方向。 -/
variable {I X : Type}

def inView (toObject : I → X → Prop) (wanted : I → Prop) (x : X) :=
  ∃ i, wanted i ∧ toObject i x

def doneOn (r : I → X → Prop) (w : I → Prop) (a : X → Prop) :=
  ∀ i x, w i → r i x → a x

/-- 对任意完成记录都可由逐念所行推到一组事全做了，等价于这组事都落在这些念所指之内。 -/
theorem coveredObjects (r : I → X → Prop) (w : I → Prop) (domain : X → Prop) :
    (∀ a, doneOn r w a → ∀ x, domain x → a x) ↔
    (∀ x, domain x → inView r w x) := by
  constructor
  · intro h
    exact h (inView r w) fun i x hi hx => ⟨i,hi,hx⟩
  · intro h a step x hx
    obtain ⟨i,hi,hr⟩ := h x hx
    exact step i x hi hr

theorem oneIntention :
    ∃ r : Unit → Bool → Prop, ∃ w : Unit → Prop, ∃ a : Bool → Prop,
      (∀ i, ∃ x, r i x) ∧ w () ∧ doneOn r w a ∧ ¬ (∀ x, a x) := by
  exact ⟨fun _ x => x = true,fun _ => True,fun x => x = true,
    fun _ => ⟨true,rfl⟩,trivial,fun _ _ _ h => h,fun all => Bool.false_ne_true (all false)⟩

/-- 依每一意向区分应当做或应当去的事。
   下面每一个判断的对象包括那次意向所指的具体事情。 -/
inductive Aim where
  | doing | removing
open Aim

def enacted (aim : I → Aim) (carry remove : I → X → Prop) (i : I) :=
  match aim i with
  | doing => carry i
  | removing => remove i

theorem everyMatter (r : I → X → Prop) (w honest : I → Prop)
    (aim : I → Aim) (carry remove : I → X → Prop)
    (fail : ∀ i x, w i → r i x → ¬ enacted aim carry remove i x → ¬ honest i)
    (secure : ∀ i, w i → honest i)
    (stable : ∀ i x, ¬ ¬ enacted aim carry remove i x → enacted aim carry remove i x) :
    ∀ i x, w i → r i x → enacted aim carry remove i x := by
  intro i x hi hx
  exact stable i x fun bad => fail i x hi hx bad (secure i hi)

/-- 每念至少在一事上做到了，仍容许一念涉及的另一事尚未做。 -/
theorem moreThanOneMatter :
    ∃ r a : Unit → Bool → Prop, (∀ i, ∃ x, r i x ∧ a i x) ∧
    ¬ (∀ i x, r i x → a i x) := by
  exact ⟨fun _ _ => True,fun _ x => x = true, fun _ => ⟨true,trivial,rfl⟩,
    fun h => Bool.false_ne_true (h () false trivial)⟩

end Recheck.SongMingStudy
