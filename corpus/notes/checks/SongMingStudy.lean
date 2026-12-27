namespace Recheck.SongMingStudy

/- 《通书》〈公明第二十一〉。同一人公于己为 A，公于人为 B，能公于人为 C。
   able 另用实际做到可见其能做。 -/
theorem fairnessInAction (A B C : Prop) (first : A → B)
    (none : ¬ (¬ A ∧ C)) (able : B → C) :
    (A → C) ∧ (B → ¬ ¬ A) :=
  ⟨fun a => able (first a), fun b na => none ⟨na, able b⟩⟩

/-- 「明不至则疑生。明，无疑也。」M 明至，D 在这件事上生疑。 -/
theorem doubtAndClarity (M D : Prop) (doubt : ¬ M → D) (clear : M → ¬ D) :
    D ↔ ¬ M :=
  ⟨fun d m => clear m d, doubt⟩

/-- 并读朱熹解〈公明〉和《论语集注》卷七。R 逆诈，E 亿不信。
    以二者为此处的疑，另有自然先觉 A，才照集注许其为贤 G。 -/
theorem naturalDiscernment (M D R E A G : Prop) (doubt : ¬ M → D)
    (clear : M → ¬ D) (expectDeceit : R → D) (expectDistrust : E → D)
    (worthy : ¬ R → ¬ E → A → G) :
    ((R ∨ E) → ¬ M) ∧ (M → A → G) := by
  have cloud : R ∨ E → ¬ M :=
    fun h => (doubtAndClarity M D doubt clear).mp (h.elim expectDeceit expectDistrust)
  exact ⟨cloud, fun m => worthy (fun r => cloud (.inl r) m) (fun e => cloud (.inr e) m)⟩

/- 《正蒙》〈太和〉。给定合乎所述之理的历程，以 R 记所取的聚散之步。
   Q 有气，F 聚为物，V 散为太虚。严格的先后另以递增的序号表示。 -/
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
  | nil => exact Nat.le_refl _
  | add _ r _ s _ ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    have first := Nat.le_trans (Nat.succ_le_succ ih) (later _ _ r)
    exact Nat.le_trans (Nat.succ_le_succ first) (later _ _ s)

/-- 走过所定轮数，再走一轮，可指明越过给定序号的一次复散。 -/
theorem laterWithQi (R : T → T → Prop) (Q F V H : T → Prop)
    (c : Change R Q F V) (start : T) (q : Q start) (noShape : ∀ v, V v → ¬ H v)
    (rank : T → Nat) (later : ∀ u v, R u v → rank u < rank v) (n : Nat) :
    ∃ v, n < rank v ∧ V v ∧ Q v ∧ ¬ H v := by
  obtain ⟨t,p,h⟩ := arbitrarilyMany R Q F V c start q n
  have length := laterStage R F V start t n rank later p
  have two : n ≤ 2 * n := by
    rw [Nat.two_mul]
    exact Nat.le_add_right _ _
  have atLeast : n ≤ rank t := Nat.le_trans two (Nat.le_trans (Nat.le_add_left _ _) length)
  obtain ⟨u,r,f⟩ := c.gather t h
  obtain ⟨v,s,g⟩ := c.scatter u f
  have beyond := Nat.lt_of_le_of_lt atLeast (Nat.lt_trans (later _ _ r) (later _ _ s))
  exact ⟨v,beyond,g,c.there v g,noShape v g⟩

/-- 「气聚则离明得施而有形」。L 离明得施，H 有形。 -/
theorem formAppearsAgain (R : T → T → Prop) (Q F V H L : T → Prop)
    (c : Change R Q F V) (start : T) (q : Q start)
    (dispersed : ∀ v, V v → ¬ L v ∧ ¬ H v) (gathered : ∀ u, F u → L u ∧ H u)
    (rank : T → Nat) (later : ∀ u v, R u v → rank u < rank v) (n : Nat) :
    ∃ v u, n < rank v ∧ V v ∧ Q v ∧ ¬ L v ∧ ¬ H v ∧
      R v u ∧ rank v < rank u ∧ F u ∧ L u ∧ H u := by
  obtain ⟨v,after,hv,qi,hidden⟩ :=
    laterWithQi R Q F V H c start q (fun t vt => (dispersed t vt).2) rank later n
  obtain ⟨u,step,hu⟩ := c.gather v qi
  exact ⟨v,u,after,hv,qi,(dispersed v hv).1,hidden,step,later v u step,hu,gathered u hu⟩

/- 《朱子语类》卷十八传五章，淳记「索四畔众契比验」。
   以下是比验的一种形式解释。D 邻契，S 所核各界，B 界址的记法。
   m d s b 说契 d 在 s 处记 b。只比对时期、所指已经核实的记载。 -/
variable {D S B : Type}

def fits (m : D → S → B → Prop) (f : S → B) :=
  ∀ d s b, m d s b → f s = b

def compatible (m : D → S → B → Prop) :=
  ∀ d e s b c, m d s b → m e s c → b = c

/-- 在要核对的各处各取到一项记载，查它们能否与众契相合。 -/
theorem agreedRecords (m : D → S → B → Prop) (deed : S → D) (entry : S → B)
    (found : ∀ s, m (deed s) s (entry s)) :
    fits m entry ↔ compatible m := by
  constructor
  · intro h d e s b c hb hc
    exact (h d s b hb).symm.trans (h e s c hc)
  · intro agree d s b h
    exact agree (deed s) d s (entry s) b (found s) h

/-- 有契涉及某一界，两份合于所查众契的图便须在这一界上相合。 -/
theorem fixedByDeed (m : D → S → B → Prop) (f g : S → B)
    (hf : fits m f) (hg : fits m g) (s : S) (recorded : ∃ d b, m d s b) :
    f s = g s := by
  obtain ⟨d,b,h⟩ := recorded
  exact (hf d s b h).trans (hg d s b h).symm

/-- 所取各界都有现成的记载可核对，且同界记载相合。 -/
theorem settlementOfBoundaries (m : D → S → B → Prop) (deed : S → D) (entry : S → B)
    (found : ∀ s, m (deed s) s (entry s)) (agree : compatible m) :
    fits m entry ∧ ∀ g, fits m g → ∀ s, g s = entry s := by
  have h := (agreedRecords m deed entry found).mpr agree
  exact ⟨h,fun g hg s => fixedByDeed m g entry hg h s ⟨deed s,entry s,found s⟩⟩

/-- 比验时若一项说法与一契同指一界而所记不同，便不能两者兼从。 -/
theorem conflictingClaim (m : D → S → B → Prop) (d : D) (s : S) (b c : B)
    (record : m d s b) (different : b ≠ c) :
    ¬ ∃ f, fits m f ∧ f s = c := by
  rintro ⟨f,h,claim⟩
  exact different ((h d s b record).symm.trans claim)

/-- 同卷夔孙记四旁与中央。一组相关事项有限，已明白的能保留。
    所知会合后能推及待明处，另由 infer 给出。 -/
theorem finiteComparison {X : Type} (know : Nat → X → Prop) (resolved : Nat → Prop)
    (items : List X) (grows : ∀ i x, know i x → know (i+1) x)
    (seen : ∀ x, x ∈ items → ∃ i, know i x)
    (infer : ∀ n, (∀ x, x ∈ items → know n x) → ∃ k, n ≤ k ∧ resolved k) :
    ∃ k, (∀ x, x ∈ items → know k x) ∧ resolved k := by
  have later (x : X) (n i : Nat) (hn : know n x) (le : n ≤ i) : know i x := by
    induction le with
    | refl => exact hn
    | step _ ih => exact grows _ _ ih
  have gathered (xs : List X) (each : ∀ x, x ∈ xs → ∃ i, know i x) :
      ∃ n, ∀ i, n ≤ i → ∀ x, x ∈ xs → know i x := by
    induction xs with
    | nil => exact ⟨0,fun _ _ x hx => by cases hx⟩
    | cons x xs ih =>
      obtain ⟨n,hn⟩ := ih (fun y h => each y (.tail _ h))
      obtain ⟨j,hj⟩ := each x (.head _)
      refine ⟨n+j,?_⟩
      intro i hi y hy
      cases hy with
      | head => exact later _ _ _ hj (Nat.le_trans (Nat.le_add_left _ _) hi)
      | tail _ h => exact hn i (Nat.le_trans (Nat.le_add_right _ _) hi) y h
  obtain ⟨n,ready⟩ := gathered items seen
  obtain ⟨k,hk,answer⟩ := infer n (ready n (Nat.le_refl n))
  exact ⟨k,ready k hk,answer⟩

/- 《大学章句》传十章「所恶于上，毋以使下」等六句。
   bad p a 指我不愿从 p 这面受到 a，ban q a 指我不可向 q 这面施行 a。 -/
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

/-- 以将要相待的一方 q 为准，从相对一方加于我的情形来推度。 -/
theorem oppositeDirection {A : Type} (bad ban : Side → A → Prop)
    (rule : measure bad ban) (q : Side) (a : A) (dislike : bad (across q) a) :
    ban q a := by
  have h := rule (across q) a dislike
  rw [twice] at h
  exact h

/-- 取朱注所举无礼、不忠两事。 -/
theorem mannersAndLoyalty {A : Type} (bad ban : Side → A → Prop) (rule : measure bad ban)
    (rude disloyal : A) (above : bad .above rude) (below : bad .below disloyal) :
    ban .below rude ∧ ban .above disloyal :=
  ⟨oppositeDirection bad ban rule .below rude above,
   oppositeDirection bad ban rule .above disloyal below⟩

/- 《王文成全书》卷二十六〈大学问〉。w 指所论各念，r i x 指念 i 在事 x。
   单就一事有无格而言，可从各念所指转到这些事的合称。 -/
variable {I X : Type}

def inView (r : I → X → Prop) (w : I → Prop) (x : X) :=
  ∃ i, w i ∧ r i x

def doneOn (r : I → X → Prop) (w : I → Prop) (a : X → Prop) :=
  ∀ i x, w i → r i x → a x

theorem scopeOfRectification (r : I → X → Prop) (w : I → Prop) (right : X → Prop) :
    doneOn r w right ↔ ∀ x, inView r w x → right x := by
  constructor
  · rintro byThought x ⟨i,hi,hr⟩
    exact byThought i x hi hr
  · intro byMatter i x hi hr
    exact byMatter x ⟨i,hi,hr⟩

/-- 卷一徐爱录，问温凊定省。F 有诚孝之心。
    W、S 冬时、夏时，C、H 念亲寒、念亲热，P、Q 求温之道、求凊之道。 -/
theorem seasonalCare (F W S C H P Q : Prop)
    (cold : F → W → C) (warm : F → W → C → P)
    (heat : F → S → H) (cool : F → S → H → Q) :
    F → (W → C ∧ P) ∧ (S → H ∧ Q) := by
  intro f
  exact ⟨fun w => ⟨cold f w,warm f w (cold f w)⟩,
    fun s => ⟨heat f s,cool f s (heat f s)⟩⟩

/- 回到〈大学问〉。按每念为善或去恶的所向，核对在该事上的实为或实去。 -/
inductive Aim where
  | doing | removing
open Aim

def enacted (aim : I → Aim) (carry remove : I → X → Prop) (i : I) :=
  match aim i with
  | doing => carry i
  | removing => remove i

/-- 取未实为、未实去两句中的「意犹为未诚」。反推另需 stable。 -/
theorem everyMatter (r : I → X → Prop) (w honest : I → Prop)
    (aim : I → Aim) (carry remove : I → X → Prop)
    (fail : ∀ i x, w i → r i x → ¬ enacted aim carry remove i x → ¬ honest i)
    (secure : ∀ i, w i → honest i)
    (stable : ∀ i x, ¬ ¬ enacted aim carry remove i x → enacted aim carry remove i x) :
    ∀ i x, w i → r i x → enacted aim carry remove i x := by
  intro i x hi hx
  exact stable i x fun bad => fail i x hi hx bad (secure i hi)

/-- 「实为之」「实去之」皆无不尽。w 在这里取尽良知所知善恶的相关各念。
    Z 知至，C 自慊，deceive 自欺，honest 意可谓诚。 -/
theorem fromActsToSincerity (r : I → X → Prop) (w : I → Prop) (right : X → Prop)
    (aim : I → Aim) (carry remove : I → X → Prop) (Z C : Prop) (deceive honest : I → Prop)
    (rectify : (∀ i x, w i → r i x → enacted aim carry remove i x) → doneOn r w right)
    (reach : (∀ x, inView r w x → right x) → Z)
    (content : (∀ x, inView r w x → right x) → Z → C)
    (sincere : Z → C → ∀ i, w i → ¬ deceive i ∧ honest i)
    (all : ∀ i x, w i → r i x → enacted aim carry remove i x) :
    (∀ x, inView r w x → right x) ∧ Z ∧ C ∧ ∀ i, w i → ¬ deceive i ∧ honest i := by
  have matters := (scopeOfRectification r w right).mp (rectify all)
  have known := reach matters
  have fulfilled := content matters known
  exact ⟨matters, known, fulfilled, sincere known fulfilled⟩

end Recheck.SongMingStudy
