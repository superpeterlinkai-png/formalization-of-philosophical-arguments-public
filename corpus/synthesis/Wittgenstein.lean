import PhilosophyLean.LanguageConstruction

namespace Synthesis.Wittgenstein
open PhilosophyLean.Wittgenstein PhilosophyLean.Tractatus PhilosophyLean.TractatusOperations

variable {S O : Type} (name : S → O)
abbrev Sentence (S : Type) := Formula (S × S)
abbrev Row (S : Type) := S × S → Bool

def project (p : Sentence S) : Sentence O :=
  plug (fun s => .atom (pairMap name s)) p

def row (w : Row O) : Row S := fun s => w (pairMap name s)
def coherent (v : Row S) :=
  ∀ s t, pairMap name s = pairMap name t → v s = v t

theorem elementary (s : S × S) (w : Row O) :
    eval w (project name (.atom s)) = row name w s := rfl

theorem comparison (s : S × S) : Bipolar (project name (.atom s)) := by
  constructor
  · exact ⟨fun _ => true,elementary name s _⟩
  · refine ⟨fun _ => false,?_⟩
    unfold Ground
    rw [elementary]
    exact Bool.false_ne_true

theorem realizable (v : Row S) :
    (∃ w, ∀ s, eval w (project name (.atom s)) = v s) ↔ coherent name v := by
  constructor
  · rintro ⟨w,h⟩ s t eq
    rw [← h s,← h t,elementary,elementary]
    exact congrArg w eq
  · intro agree
    letI := Classical.propDecidable
    let w : Row O := fun a => decide (∃ s, pairMap name s = a ∧ v s = true)
    refine ⟨w,fun s => ?_⟩
    rw [elementary]
    change decide (∃ t, pairMap name t = pairMap name s ∧ v t = true) = v s
    cases h : v s with
    | true => exact decide_eq_true ⟨s,rfl,h⟩
    | false =>
      apply decide_eq_false
      rintro ⟨t,e,k⟩
      exact Bool.false_ne_true (h.symm.trans ((agree _ _ e.symm).trans k))

theorem independentValues {s t : S × S} (h : pairMap name s ≠ pairMap name t)
    (a b : Bool) : ∃ v, coherent name v ∧ v s = a ∧ v t = b := by
  letI := Classical.propDecidable
  let w : Row O := fun o => if o = pairMap name s then a else b
  have ok := (realizable name (row name w)).mp ⟨w,fun i => elementary name i w⟩
  exact ⟨_,ok,if_pos rfl,if_neg (Ne.symm h)⟩

theorem truthFunction (p : Sentence S) (w : Row O) :
    eval w (project name p) = eval (row name w) p := by
  unfold project
  rw [plugTruth]
  rfl

theorem commonDenial [DecidableEq (S × S)] (first : S × S)
    (items : List (S × S)) (all : ∀ i, i ∈ items) (f : Row S → Bool) :
    ∃ t : NTree (S × S), ∀ w, eval w (project name (readN t)) = f (row name w) := by
  obtain ⟨t,h⟩ := everyFiniteTruthFunction first items all f
  exact ⟨t,fun w => (truthFunction name _ _).trans (h _)⟩

theorem includedGrounds (p q : Sentence S) :
    Consequence [project name p] (project name q) ↔
    ∀ v, coherent name v → Ground p v → Ground q v := by
  rw [single_iff_inclusion]
  constructor
  · intro h v ok hp
    obtain ⟨w,hw⟩ := (realizable name v).mpr ok
    have e : row name w = v := funext (fun s => (elementary name s w).symm.trans (hw s))
    subst v
    unfold Ground at *
    rw [← truthFunction name q w]
    exact h w ((truthFunction name p w).trans hp)
  · intro h w hp
    unfold Ground at *
    rw [truthFunction] at hp ⊢
    exact h _ ((realizable name _).mp ⟨w,fun s => elementary name s w⟩) hp

theorem atomicConsequence (s t : S × S) :
    Consequence [project name (.atom s)] (project name (.atom t)) ↔
    pairMap name s = pairMap name t := by
  rw [includedGrounds]
  constructor
  · intro infer
    apply Classical.byContradiction
    intro ne
    obtain ⟨v,h,yes,no⟩ := independentValues name ne true false
    exact Bool.false_ne_true (no.symm.trans (infer v h yes))
  · exact fun eq v h yes => (h _ _ eq).symm.trans yes

theorem combinedPremises (p q z : Sentence S) :
    Consequence [project name (both p q)] (project name z) ↔
    ∀ v, coherent name v → Ground p v → Ground q v → Ground z v := by
  rw [includedGrounds]
  exact ⟨fun h v ok hp hq => h v ok ((bothGround _ _ _).mpr ⟨hp,hq⟩),
    fun h v ok pair => (bothGround _ _ _).mp pair |>.elim (h v ok)⟩

theorem conjunctAlreadyAffirms (p q : Sentence S) :
    Consequence [project name (both p q)] (project name p) ∧
    Consequence [project name (both p q)] (project name q) :=
  ⟨(combinedPremises name _ _ _).mpr (fun _ _ h _ => h),
   (combinedPremises name _ _ _).mpr (fun _ _ _ h => h)⟩

theorem sameColumn (p q : Sentence S) :
    (Consequence [project name p] (project name q) ∧
      Consequence [project name q] (project name p)) ↔
    ∀ v, coherent name v → (Ground p v ↔ Ground q v) := by
  rw [includedGrounds,includedGrounds]
  exact ⟨fun h v ok => ⟨h.1 v ok,h.2 v ok⟩,
    fun h => ⟨fun v ok => (h v ok).mp,fun v ok => (h v ok).mpr⟩⟩

theorem denialEquivalent [DecidableEq (S × S)] (first : S × S)
    (items : List (S × S)) (all : ∀ i, i ∈ items) (p : Sentence S) :
    ∃ t : NTree (S × S), Consequence [project name p] (project name (readN t)) ∧
        Consequence [project name (readN t)] (project name p) := by
  obtain ⟨t,e⟩ := commonDenial name first items all (fun v => eval v p)
  refine ⟨t,(sameColumn name p _).mpr ?_⟩
  intro v ok
  obtain ⟨w,hw⟩ := (realizable name v).mpr ok
  have rowEq : row name w = v := funext hw
  subst v
  unfold Ground
  rw [←truthFunction name (readN t) w,e]

theorem followsFromAll (q : Sentence S) :
    Valid (project name q) ↔ ∀ p, Consequence [project name p] (project name q) := by
  refine ⟨fun val p => (single_iff_inclusion _ _).mpr (fun w _ => val w),?_⟩
  intro h w
  have ok := (realizable name _).mp ⟨w,fun s => elementary name s w⟩
  have taut : Ground (.disj q (.neg q)) (row name w) := by
    unfold Ground
    simp only [eval]
    cases eval (row name w) q <;> rfl
  exact (truthFunction name q w).trans
    ((includedGrounds name _ _).mp (h (.disj q (.neg q))) _ ok taut)

theorem excludedRows (p q : Sentence S) :
    Consequence [project name p] (project name q) ↔
    ∀ v, coherent name v → ¬ Ground q v → ¬ Ground p v := by
  rw [includedGrounds]
  exact ⟨fun h v hv hq hp => hq (h v hv hp),
    fun h v hv hp => Classical.byContradiction (fun hq => h v hv hq hp)⟩

theorem showsByTautology (p q : Sentence S) :
    Valid (project name (.disj (.neg p) q)) ↔
    ∀ v, coherent name v → ¬ Ground q v → ¬ Ground p v := by
  rw [← excludedRows,consequenceAsTautology]
  rfl

theorem inferenceInTheSign (p q : Sentence S) :
    Valid (project name (.disj (.neg (both (.nor (.nor p q) (.nor p q)) (.nor p p))) q)) := by
  apply (showsByTautology name _ _).mpr
  intro v _ nq hp
  have facts := (bothGround _ _ _).mp hp
  exact nq (((grounds_in_stroke_notation _ p q v).mp ⟨facts.1,facts.2,trivial⟩).2)

theorem drawADistinction (p : Sentence S) :
    Bipolar (project name p) ↔
    ∃ v u, coherent name v ∧ coherent name u ∧ Ground p v ∧ ¬ Ground p u := by
  have matchRow (w : Row O) : coherent name (row name w) :=
    (realizable name _).mp ⟨w,fun s => elementary name s w⟩
  constructor
  · rintro ⟨⟨w,hw⟩,⟨u,hu⟩⟩
    refine ⟨_,_,matchRow w,matchRow u,?_,?_⟩
    · exact (truthFunction name p w).symm.trans hw
    · exact fun h => hu ((truthFunction name p u).trans h)
  · rintro ⟨v,u,hv,hu,a,b⟩
    obtain ⟨w,pw⟩ := (realizable name v).mpr hv
    obtain ⟨z,pz⟩ := (realizable name u).mpr hu
    have ew : row name w = v := funext pw
    have ez : row name z = u := funext pz
    subst v
    subst u
    exact ⟨⟨w,(truthFunction name p w).trans a⟩,⟨z,fun h => b ((truthFunction name p z).symm.trans h)⟩⟩

theorem invariantCondition (H : Row S → Prop)
    (indifferent : ∀ v u, coherent name v → coherent name u → (H v ↔ H u)) :
    ¬ ∃ p, Bipolar (project name p) ∧ ∀ v, coherent name v → (Ground p v ↔ H v) := by
  rintro ⟨p,hp,states⟩
  obtain ⟨v,u,hv,hu,a,b⟩ := (drawADistinction name p).mp hp
  exact b ((states u hu).mpr ((indifferent v u hv hu).mp ((states v hv).mp a)))

theorem productCanHold {s t : S × S} (h : pairMap name s ≠ pairMap name t) :
    ∃ w, Ground (project name (both (.atom s) (.atom t))) w := by
  obtain ⟨v,ok,hs,ht⟩ := independentValues name h true true
  obtain ⟨w,hw⟩ := (realizable name v).mpr ok
  have e : row name w = v := funext hw
  refine ⟨w,?_⟩
  unfold Ground
  rw [truthFunction,e]
  exact (bothGround _ _ _).mpr ⟨hs,ht⟩

/-- Two columns at one place and time. 'other' groups all cases of F,F. -/
inductive AtPT where
  | R | B | other

def columns : AtPT → Bool × Bool
  | .R => (true,false)
  | .B => (false,true)
  | .other => (false,false)

theorem possiblePairs (a b : Bool) :
    (∃ c, columns c = (a,b)) ↔ ¬ (a = true ∧ b = true) := by
  constructor
  · rintro ⟨c,h⟩ ⟨rfl,rfl⟩
    cases c <;> contradiction
  · intro h
    cases a <;> cases b
    · exact ⟨.other,rfl⟩
    · exact ⟨.B,rfl⟩
    · exact ⟨.R,rfl⟩
    · exact (h ⟨rfl,rfl⟩).elim

theorem bothAbsent :
    (∃ c, columns c = (false,false)) ∧ ¬ ∃ c, columns c = (true,true) :=
  ⟨(possiblePairs _ _).mpr (fun h => Bool.false_ne_true h.1),
    fun h => (possiblePairs _ _).mp h ⟨rfl,rfl⟩⟩

theorem independentRowsTooMany {s t : S × S} (h : pairMap name s ≠ pairMap name t) :
    ¬ ∀ v, coherent name v → ∃ c, columns c = (v s,v t) := by
  intro all
  obtain ⟨w,g⟩ := productCanHold name h
  unfold Ground at g
  rw [truthFunction] at g
  have ok := (realizable name _).mp ⟨w,fun i => elementary name i w⟩
  exact (possiblePairs _ _).mp (all _ ok) ((bothGround _ _ _).mp g)

inductive Sign where | R | G | W | S
inductive Hue where | red | green | white | black

def lookup : Sign → Hue
  | .R => .red
  | .G => .green
  | .W => .white
  | .S => .black

def writeSign : Hue → Sign
  | .red => .R
  | .green => .G
  | .white => .W
  | .black => .S

def fits {I : Type} (text : I → Sign) (tile : I → Hue) :=
  ∀ i, lookup (text i) = tile i

def example48 : Fin 9 → Sign
  | 0 | 1 | 6 => .R
  | 2 => .S
  | 3 | 4 | 5 => .G
  | _ => .W

theorem repeatedSign {tile : Fin 9 → Hue} (h : fits example48 tile) :
    tile 0 = .red ∧ tile 1 = .red ∧ tile 6 = .red ∧ (0 : Fin 9) ≠ 1 :=
  ⟨(h 0).symm,(h 1).symm,(h 6).symm,by decide⟩

theorem oneSquare (x : Hue) :
    fits (fun _ : Unit => Sign.R) (fun _ => x) ↔ x = .red :=
  ⟨fun h => (h ()).symm,fun h _ => h.symm⟩

theorem errorAtSquare {I : Type} {text : I → Sign} {tile : I → Hue} (i : I)
    (r : text i = .R) (b : tile i = .black) : ¬ fits text tile := by
  intro h
  have e := h i
  rw [r,b] at e
  contradiction

theorem readWrite (c : Hue) (s : Sign) :
    lookup (writeSign c) = c ∧ writeSign (lookup s) = s := by
  cases c <;> cases s <;> exact ⟨rfl,rfl⟩

theorem tableInUse {I : Type} (tile : I → Hue) (text : I → Sign) :
    fits text tile ↔ text = fun i => writeSign (tile i) := by
  constructor
  · intro h
    funext i
    rw [← h i]
    exact (readWrite .red _).2.symm
  · intro h i
    rw [h]
    exact (readWrite _ .R).1

theorem reconstruct {I : Type} {text : I → Sign} {tile other : I → Hue}
    (h : fits text tile) (k : fits text other) : tile = other := by
  funext i
  exact (h i).symm.trans (k i)

theorem correctedSquare {I : Type} {t : I → Sign} {g : I → Hue} (i : I)
    (r : t i = .R) (b : g i = .black) :
    ¬ fits t g ∧ ∃ u, fits u g ∧ u i = .S ∧ ∀ v, fits v g → v = u := by
  refine ⟨errorAtSquare i r b,fun j => writeSign (g j),
    (tableInUse g _).mpr rfl,?_,fun v => (tableInUse g v).mp⟩
  exact congrArg writeSign b

def repeatOp {X : Type} (f : X → X) : Nat → X → X
  | 0, x => x
  | n+1, x => f (repeatOp f n x)

theorem repetition {X : Type} (f : X → X) (x : X) (n m : Nat) :
    repeatOp f m (repeatOp f n x) = repeatOp f (n+m) x := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg f ih

theorem groupsOfTwo {X : Type} (f : X → X) (x : X) (n : Nat) :
    repeatOp (repeatOp f 2) n x = repeatOp f (2*n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [repeatOp,ih,repetition,Nat.mul_succ]

abbrev teacher := repeatOp Nat.succ 2

theorem ordinarySeries (k : Nat) : repeatOp teacher k 0 = 2*k := by
  rw [groupsOfTwo]
  suffices ∀ i, repeatOp Nat.succ i 0 = i from this _
  intro i
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg Nat.succ ih

def pupil (x : Nat) := x + 2*(x/1000 + 1)

theorem practiceRange (k : Nat) (h : k ≤ 500) :
    repeatOp pupil k 0 = repeatOp teacher k 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [repeatOp,ih (by omega),ordinarySeries,ordinarySeries]
    unfold pupil
    rw [Nat.div_eq_of_lt (by omega : 2*k < 1000)]
    omega

set_option maxRecDepth 4096 in
theorem continuation :
    repeatOp teacher 501 0 = 1002 ∧ repeatOp pupil 501 0 = 1004 ∧
    repeatOp pupil 502 0 = 1008 ∧ repeatOp pupil 503 0 = 1012 := by
  have h : repeatOp pupil 500 0 = 1000 :=
    (practiceRange 500 (Nat.le_refl _)).trans (ordinarySeries 500)
  have h1 : repeatOp pupil 501 0 = 1004 := congrArg pupil h
  have h2 : repeatOp pupil 502 0 = 1008 := congrArg pupil h1
  exact ⟨ordinarySeries 501,h1,h2,congrArg pupil h2⟩

theorem recordLimit :
    ¬ ∀ f g : Nat → Nat, (∀ k, k ≤ 500 → repeatOp f k 0 = repeatOp g k 0) →
      repeatOp f 501 0 = repeatOp g 501 0 := by
  intro h
  have e := continuation.2.1.symm.trans ((h pupil teacher practiceRange).trans continuation.1)
  exact (by decide : (1004 : Nat) ≠ 1002) e


theorem guidedSteps (a : Nat → Nat) (n : Nat) (start : a 0 = 0)
    (step : ∀ k, k < n → a (k+1) = teacher (a k)) :
    ∀ k, k ≤ n → a k = 2*k := by
  intro k hk
  rw [← ordinarySeries]
  induction k with
  | zero => exact start
  | succ k ih =>
    rw [step k hk,ih (Nat.le_of_succ_le hk)]
    rfl

theorem placeOfCorrection :
    (∀ k, k < 500 → repeatOp pupil (k+1) 0 = teacher (repeatOp pupil k 0)) ∧
    teacher (repeatOp pupil 500 0) = 1002 ∧
    repeatOp pupil 501 0 ≠ teacher (repeatOp pupil 500 0) := by
  have first : ∀ k, k < 500 → repeatOp pupil (k+1) 0 = teacher (repeatOp pupil k 0) := by
    intro k hk
    rw [practiceRange (k+1) hk,practiceRange k (Nat.le_of_lt hk)]
    rfl
  have atEnd := guidedSteps (fun k => repeatOp pupil k 0) 500 rfl first 500 (Nat.le_refl _)
  have next : teacher (repeatOp pupil 500 0) = 1002 := congrArg teacher atEnd
  exact ⟨first,next,fun h => (by decide : (1004 : Nat) ≠ 1002)
    (continuation.2.1.symm.trans (h.trans next))⟩

def compatibleNext (y : Nat) :=
  ∃ f, (∀ k, k ≤ 500 → repeatOp f k 0 = repeatOp teacher k 0) ∧ repeatOp f 501 0 = y

theorem interpretations :
    compatibleNext 1002 ∧ compatibleNext 1004 ∧ (1002 : Nat) ≠ 1004 :=
  ⟨⟨teacher,fun _ _ => rfl,continuation.1⟩,
   ⟨pupil,practiceRange,continuation.2.1⟩,by decide⟩

-- PI §§243–246, 253, 256–257. Propositions of intelligibility concern
-- whether the linguistic move is possible, not whether it was made.
theorem cryAndWords {W : Type} (w : W) (natural expresses describes intelligible privateUse : W → Prop)
    (linked : natural w) (exclamation : expresses w) (report : ¬describes w)
    (access : natural w → intelligible w) (only : privateUse w → ¬intelligible w) :
    expresses w ∧ ¬describes w ∧ intelligible w ∧ ¬privateUse w :=
  ⟨exclamation,report,access linked,fun p => only p (access linked)⟩

theorem preparedUse {W : Type} (w : W) (invent understood naming grammar : W → Prop)
    (new : invent w) (fails : ¬understood w) (place : ∀ x, naming x → grammar x) :
    ¬(∀ x, invent x → understood x) ∧ (naming w → grammar w) :=
  ⟨fun h => fails (h w new),place w⟩

theorem othersCanKnow {P : Type} (a s : P) (knows doubt : P → P → Prop)
    (other : a ≠ s) (seen : knows a s) (sense : doubt a s) (self : ¬doubt s s) :
    ¬(∀ b, knows b s → b = s) ∧ ∃ b, doubt b s ∧ ¬doubt s s :=
  ⟨fun h => other (h a seen),a,sense,self⟩

theorem placeShared {P L : Type} (atPlace : P → L → Prop)
    (x y : P) (l : L) (apart : x ≠ y) (left : atPlace x l) (right : atPlace y l) :
    ¬∃ f : L → P, ∀ p q, atPlace p q → f q = p := by
  rintro ⟨f,h⟩
  exact apart ((h x l left).symm.trans (h y l right))

theorem diaryCheck {I : Type} (seems correct : I → Prop) :
    (∀ t, seems t → correct t) ↔ ¬ ∃ t, seems t ∧ ¬ correct t := by
  constructor
  · rintro h ⟨t,s,k⟩
    exact k (h t s)
  · exact fun h t s => Classical.byContradiction (fun k => h ⟨t,s,k⟩)

theorem copiesOfTable {J I X : Type} (one : J) (m u : I → X) (copy : J → I → X)
    (h : ∀ j i, copy j i = m i) :
    ((∃ j i, copy j i ≠ u i) ↔ ∃ i, m i ≠ u i) ∧ ¬ ∃ j i, copy j i ≠ m i := by
  constructor
  · constructor
    · rintro ⟨j,i,k⟩
      exact ⟨i,fun e => k ((h j i).trans e)⟩
    · rintro ⟨i,k⟩
      exact ⟨one,i,fun e => k ((h one i).symm.trans e)⟩
  · rintro ⟨j,i,k⟩
    exact k (h j i)

theorem checkAgainstChart {J I : Type} (one : J) (t : I → Sign) (g : I → Hue)
    (copy : J → I → Sign) (h : ∀ j i, copy j i = t i) :
    (∃ i, (∀ j, copy j i = t i) ∧ lookup (t i) ≠ g i) ↔
      ∃ j i, copy j i ≠ writeSign (g i) := by
  rw [(copiesOfTable one t (fun i => writeSign (g i)) copy h).1]
  have check := diaryCheck (fun i => ∀ j, copy j i = t i) (fun i => lookup (t i) = g i)
  constructor
  · intro bad
    apply Classical.byContradiction
    intro none
    have eq : t = fun i => writeSign (g i) :=
      funext fun i => Classical.byContradiction fun ne => none ⟨i,ne⟩
    exact check.mp (fun i _ => (tableInUse g t).mpr eq i) bad
  · rintro ⟨i,ne⟩
    apply Classical.byContradiction
    intro none
    have ok : fits t g := fun k => (check.mpr none) k (fun j => h j k)
    exact ne (congrFun ((tableInUse g t).mp ok) i)

theorem apparentUnderstanding {I : Type} (seems correct : I → Prop)
    (bad : ∃ t, seems t ∧ ¬correct t) : ¬∀ t, seems t → correct t :=
  fun h => (diaryCheck seems correct).mp h bad

theorem pressureUse {I : Type} (entry rises : I → Prop)
    (h : ∀ t, entry t → rises t) : ∀ J : I → Prop,
    (¬ ∃ t, entry t ∧ J t ∧ ¬ rises t) ∧ (¬ ∃ t, entry t ∧ ¬ J t ∧ ¬ rises t) := by
  have check := (diaryCheck entry rises).mp h
  intro J
  constructor
  · rintro ⟨t,e,_,r⟩
    exact check ⟨t,e,r⟩
  · rintro ⟨t,e,_,r⟩
    exact check ⟨t,e,r⟩

theorem boxCancellation {M I X : Type} (P : M → (I → Option X) → Prop) :
    (∀ m b c, P m b ↔ P m c) ↔ ∃ Q : M → Prop, ∀ m b, P m b ↔ Q m := by
  constructor
  · exact fun h => ⟨fun m => P m (fun _ => none),fun m b => h m b _⟩
  · rintro ⟨Q,h⟩ m b c
    exact (h m b).trans (h m c).symm

theorem unchangedReport {I A X : Type} (entry rises : I → Prop)
    (label : (A → Option X) → I → Prop) (h : ∀ t, entry t → rises t) :
    ∃ Q : I → Prop, (∀ t b, (entry t ∧ label b t ∧ ¬rises t) ↔ Q t) ∧ ¬∃ t, Q t := by
  have no : ∀ t b, ¬(entry t ∧ label b t ∧ ¬rises t) :=
    fun t b bad => (pressureUse entry rises h (label b)).1 ⟨t,bad⟩
  obtain ⟨Q,eq⟩ := (boxCancellation (fun t b => entry t ∧ label b t ∧ ¬rises t)).mp
    (fun t b c => iff_of_false (no t b) (no t c))
  exact ⟨Q,eq,fun ⟨t,q⟩ => no t (fun _ => none) ((eq t _).mpr q)⟩

theorem ordinarySubject {X : Type} (ordinary living game : X → Prop) (d : X)
    (scope : ∀ x, ordinary x → living x) (play : game d) (still : ¬living d) :
    game d ∧ ¬ordinary d ∧ ¬∀ x, game x → ordinary x :=
  ⟨play,fun h => still (scope d h),fun h => still (scope d (h d play))⟩

theorem expressingPerson {P L : Type} (atPlace : P → L → Prop) (x y : P) (l : L)
    (apart : x ≠ y) (left : atPlace x l) (right : atPlace y l) :
    (¬∃ f : L → P, ∀ p q, atPlace p q → f q = p) ∧ ∀ k : L, (x,k) ≠ (y,l) :=
  ⟨placeShared atPlace x y l apart left right,fun _ h => apart (congrArg Prod.fst h)⟩

theorem feigning {I : Type} (expression pain circumstance pretend : I → Prop)
    (t : I) (cry : expression t) (painless : ¬pain t)
    (absent : ¬circumstance t) (context : pretend t → circumstance t) :
    ¬(∀ u, expression u → pain u) ∧ ¬pretend t :=
  ⟨apparentUnderstanding expression pain ⟨t,cry,painless⟩,fun h => absent (context h)⟩

inductive Uptake where
  | right | wrong | none

theorem understandingInUse {I G : Type} (use : I → G) (takes : I → Uptake)
    (shows : ∀ i j, use i = use j → takes i = takes j) (u v : I)
    (diff : takes u ≠ takes v) : use u ≠ use v := fun eq => diff (shows u v eq)

theorem mistakenUse {I G : Type} (use : I → G) (takes : I → Uptake)
    (shows : ∀ i j, use i = use j → takes i = takes j) (u v : I)
    (seems : I → Prop) (looks : seems u) (bad : takes u = .wrong) (good : takes v = .right) :
    use u ≠ use v ∧ ¬∀ i, seems i → takes i = .right := by
  have wrong : takes u ≠ .right := by rw [bad]; intro h; cases h
  exact ⟨understandingInUse use takes shows u v (fun eq => wrong (eq.trans good)),
    apparentUnderstanding seems (fun i => takes i = .right) ⟨u,looks,wrong⟩⟩

theorem questionOfUse {P : Type} (a s : P) (doubt : P → P → Prop)
    (sense : doubt a s) (self : ¬doubt s s) {hasUse : Prop} (meaning : hasUse → doubt s s) :
    (∃ b, doubt b s) ∧ ¬hasUse :=
  ⟨⟨a,sense⟩,fun use => self (meaning use)⟩

theorem identityAfterRemoval {removed criterion mistakePossible : Prop}
    (need : removed → criterion) (opens : removed ∧ criterion → mistakePossible) :
    removed → criterion ∧ mistakePossible :=
  fun m => ⟨need m,opens ⟨m,need m⟩⟩

theorem expressionBegins {W : Type} (w : W) (natural expresses intelligible : W → Prop)
    (linked : natural w) (exclamation : expresses w) (access : natural w → intelligible w)
    (same identify starts : W → Prop) (again : same w) (no : ¬identify w)
    (start : same w → starts w) :
    starts w ∧ expresses w ∧ intelligible w ∧ ¬∀ v, expresses v → identify v :=
  ⟨start again,exclamation,access linked,fun h => no (h w exclamation)⟩

theorem answerInGestures {W F G : Type} (w : W) (f : W → F) (g : W → G)
    (r n m : W) (cry : f w = f n) (reaction : g r = g m) :
    ∀ J : F → G → Prop, J (f w) (g r) ↔ J (f n) (g m) :=
  fun _ => by rw [cry,reaction]

theorem privateShowing {showing prior : Prop} (before : showing → prior) :
    ¬(¬prior ∧ showing) := fun h => h.1 (before h.2)

theorem patches {L T : Type} (marks contact : L → Prop) (shape : (L → Prop) → T)
    (inferFrom : T → Prop) (known : ∀ x, marks x ↔ contact x) :
    shape marks = shape contact ∧ (inferFrom (shape marks) ↔ inferFrom (shape contact)) := by
  have eq : marks = contact := funext fun x => propext (known x)
  rw [eq]
  exact ⟨rfl,Iff.rfl⟩

theorem errorInTheSupposition {removed criterion : Prop} {T : Type}
    (taken correct : T → Prop) (need : removed → criterion)
    (opens : removed ∧ criterion → ∃ t, taken t ∧ ¬ correct t) :
    removed → criterion ∧ ¬∀ t, taken t → correct t := by
  intro h
  obtain ⟨c,e⟩ := identityAfterRemoval need opens h
  exact ⟨c,apparentUnderstanding taken correct e⟩

theorem showingAndNaming {W : Type} (w : W) (naming grammar : W → Prop)
    (place : ∀ x, naming x → grammar x)
    {showing prior : Prop} (before : showing → prior) :
    (naming w ∧ showing → grammar w ∧ prior) ∧ ¬(¬ grammar w ∧ naming w) ∧
    ¬(¬prior ∧ showing) := by
  have g := place w
  exact ⟨fun h => ⟨g h.1,before h.2⟩,privateShowing g,privateShowing before⟩

theorem redPatch {L T : Type} (spot : L → Hue) (letters : L → Sign)
    (shape : (L → Prop) → T) (inferFrom : T → Prop) (matchSheet : fits letters spot) :
    shape (fun i => letters i = .R) = shape (fun i => spot i = .red) ∧
    (inferFrom (shape (fun i => letters i = .R)) ↔ inferFrom (shape (fun i => spot i = .red))) := by
  apply patches
  intro i
  have reconstructed : spot = fun j => lookup (letters j) :=
    reconstruct matchSheet (fun _ => rfl)
  rw [reconstructed]
  change letters i = .R ↔ lookup (letters i) = .red
  cases letters i <;> simp [lookup]

theorem conditionOnImagining {P : Type} (imagine felt : P → Prop) :
    (∀ p, imagine p → felt p) ↔ ¬ ∃ p, imagine p ∧ ¬ felt p :=
  diaryCheck imagine felt

theorem lastMove {knowsGame readsMate : Prop}
    (need : readsMate → knowsGame) (unfamiliar : ¬ knowsGame) :
    ¬ readsMate := fun h => privateShowing need ⟨unfamiliar,h⟩

def series151 (n : Nat) := (n+1)*(n+2)-1

theorem nextDifference (n : Nat) :
    series151 (n+1) = series151 n + repeatOp teacher (n+2) 0 := by
  rw [ordinarySeries]
  unfold series151
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_two]
  have pos : 0 ≤ n*n := Nat.zero_le (n*n)
  omega

def byDifferences : Nat → Nat
  | 0 => 1
  | n+1 => byDifferences n + repeatOp teacher (n+2) 0

theorem throughTen :
    (∀ n, byDifferences n = series151 n) ∧
    byDifferences 4 = 29 ∧ byDifferences 9 = 109 := by
  have eq : ∀ n, byDifferences n = series151 n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [byDifferences,ih,nextDifference]
  exact ⟨eq,by rw [eq]; rfl,by rw [eq]; rfl⟩

theorem seemingToGoOn {I : Type} (feels carriedOut : I → Prop)
    (again : ∃ i, feels i) (never : ∀ i, feels i → ¬ carriedOut i) :
    ¬∀ i, feels i → carriedOut i := by
  obtain ⟨i,h⟩ := again
  exact apparentUnderstanding feels carriedOut ⟨i,h,never i h⟩

-- §§323–326. A test at a specified continuation.
theorem successfulRun (a : Nat → Nat) (n : Nat) (start : a 0 = 0)
    (step : ∀ k, k < n → a (k+1) = teacher (a k)) :
    a n = 2*n ∧ a n = repeatOp teacher n 0 :=
  let v := guidedSteps a n start step n (Nat.le_refl _)
  ⟨v,v.trans (ordinarySeries n).symm⟩

theorem extentOfSuccess :
    (∀ k, k ≤ 500 → repeatOp pupil k 0 = 2*k) ∧
    repeatOp pupil 501 0 ≠ 2*501 := by
  obtain ⟨h,_,_⟩ := placeOfCorrection
  refine ⟨fun k hk => (successfulRun (fun i => repeatOp pupil i 0) k rfl
    (fun i hi => h i (Nat.lt_of_lt_of_le hi hk))).1,?_⟩
  rw [continuation.2.1]
  decide

-- A particular report of burning, distinguished from its explanation.
theorem flameInference (past burns : Prop) :
    (past → burns) ↔ ¬(past ∧ ¬burns) :=
  ⟨fun h p => p.2 (h p.1), fun n p => Classical.byContradiction fun b => n ⟨p,b⟩⟩

theorem endOfReasons {A : Type} (reason : A → A → Prop) (chain : Nat → A) (n : Nat)
    (last : ¬ ∃ a, reason a (chain n)) :
    ¬ (∀ k, k ≤ n → reason (chain (k+1)) (chain k)) :=
  fun h => last ⟨_,h _ (Nat.le_refl n)⟩

-- §§328–330. A calculation and its attribution.
theorem sizes {A : Type} (a b c : A) (p : a = c) (q : b = c) : a = b :=
  p.trans q.symm

theorem thoughtInMeasuring {A : Type} (a b c : A) (p : a = c) (q : b = c)
    {Occ : Type} (o : Occ) (reads speaks : Occ → Prop)
    (observer : reads o) (silent : ¬ speaks o) :
    a = b ∧ ¬∀ j, reads j → speaks j :=
  ⟨sizes a b c p q,apparentUnderstanding reads speaks ⟨o,observer,silent⟩⟩

-- §§336–338. Keep forms, capabilities, and occasions separate.
theorem wordOrder {W I : Type} (before said : I → W)
    (same : ∀ i, before i = said i) :
    before = said ∧ ¬ ∃ i, before i ≠ said i :=
  ⟨funext same,fun ⟨i,h⟩ => h (same i)⟩

theorem planningAPhrase {P : Type} (plans able : P → Prop)
    (requires : ∀ x, plans x → able x) :
    ∀ x, ¬able x → ¬plans x :=
  fun x n h => privateShowing (requires x) ⟨n,h⟩

theorem willingToSay {P : Type} (wants can uttering : P → Prop)
    (mastery : ∀ x, wants x → can x) (x : P) (intend : wants x) (quiet : ¬ uttering x) :
    can x ∧ ¬∀ y, wants y → uttering y :=
  ⟨mastery x intend,apparentUnderstanding wants uttering ⟨x,intend,quiet⟩⟩

theorem silentSpeech {P : Type} (ordinary inner : P → Prop)
    (criterion : ∀ x, inner x → ordinary x) (x : P) (unable : ¬ ordinary x) :
    ¬inner x ∧ ¬∀ y, inner y :=
  let h := planningAPhrase inner ordinary criterion x unable
  ⟨h,fun all => h (all x)⟩

-- §§344–345. Statements inside a practice and the question of its survival.
def agreesAt (k : Nat) := repeatOp pupil (k+1) 0 = teacher (repeatOp pupil k 0)

theorem correctionWithinPlay :
    (∃ k, ¬agreesAt k) ∧ ¬ (∀ k, ¬agreesAt k) :=
  ⟨⟨500,placeOfCorrection.2.2⟩,fun h => h 0 (placeOfCorrection.1 0 (by decide))⟩

theorem someOrders {I : Type} (done : I → Prop) {purpose : Prop}
    (lost : (∀ i, ¬ done i) → ¬ purpose) :
    purpose → ∃ i, done i :=
  fun p => Classical.byContradiction fun no => lost (fun i h => no ⟨i,h⟩) p

theorem bothInUse {I : Type} (done : I → Prop) {purpose : Prop}
    (lost : (∀ i, ¬ done i) → ¬ purpose) (used : purpose)
    (missed : ∃ j, ¬ done j) :
    ∃ i j, done i ∧ ¬ done j ∧ i ≠ j := by
  obtain ⟨i,h⟩ := someOrders done lost used
  obtain ⟨j,k⟩ := missed
  exact ⟨i,j,h,k,fun eq => k (eq ▸ h)⟩

-- §§347–351, 357. Only what is at issue is negated.
theorem ownUseOnly {A : Type} (me other : A) (meaningKnown : A → Prop)
    (mine : meaningKnown me) (unknown : ¬ meaningKnown other) :
    me ≠ other ∧ ¬∀ p, meaningKnown p :=
  ⟨fun h => unknown (h ▸ mine), fun all => unknown (all _)⟩

theorem antipodes {Place : Type} (below : Place → Place → Prop) (us them : Place)
    (here : below them us) (there : below us them) :
    ¬ ∀ x y, below x y → ¬ below y x := fun h => h them us here there

-- §352. The truth of a disjunction does not select a disjunct.
theorem excludedMiddleColumn (p : Sentence S) :
    Valid (project name (.disj p (.neg p))) := by
  intro w
  unfold Ground
  rw [truthFunction]
  change (eval _ p || !(eval _ p)) = true
  cases eval (row name w) p <;> rfl

theorem fromNoChoiceOfSign (p : Sentence S) (possible : Bipolar (project name p)) :
    ¬Consequence [project name (.disj p (.neg p))] (project name p) ∧
    ¬Consequence [project name (.disj p (.neg p))] (project name (.neg p)) := by
  obtain ⟨v,u,ov,ou,yes,no⟩ := (drawADistinction name p).mp possible
  have all : ∀ w, coherent name w → Ground (.disj p (.neg p)) w := by
    intro w ok
    obtain ⟨z,h⟩ := (realizable name w).mpr ok
    have eq : row name z = w := funext fun j => (elementary name j z).symm.trans (h j)
    rw [← eq]
    exact (truthFunction name _ z).symm.trans (excludedMiddleColumn name p z)
  refine ⟨fun h => no ((includedGrounds name _ _).mp h u ou (all u ou)),?_⟩
  intro h
  have t := (includedGrounds name _ _).mp h v ov (all v ov)
  unfold Ground at *
  change (!eval v p) = true at t
  rw [yes] at t
  contradiction

-- §§354–356. The false row for rain is also used to compute the
-- weather example in 4.461, if there is a true row for rain.
theorem appearanceOfRain (appears rain : Sentence S)
    (possibleMistake : ∃ v, coherent name v ∧ Ground appears v ∧ ¬Ground rain v) :
    ¬Consequence [project name appears] (project name rain) ∧
    ((∃ w, coherent name w ∧ Ground rain w) →
      ¬Consequence [project name (.disj rain (.neg rain))] (project name rain) ∧
      ¬Consequence [project name (.disj rain (.neg rain))] (project name (.neg rain))) := by
  obtain ⟨v,h,e,r⟩ := possibleMistake
  refine ⟨fun follows => r ((includedGrounds name _ _).mp follows v h e),?_⟩
  rintro ⟨w,c,a⟩
  exact fromNoChoiceOfSign name rain ((drawADistinction name rain).mpr ⟨w,v,c,h,a,r⟩)

theorem firstPersonReport {I : Type} (sense conducts byObservation : I → Prop)
    (requires : ∀ x, sense x → conducts x) (i : I) (here : sense i)
    (notFromWatching : ¬ byObservation i) :
    conducts i ∧ ¬∀ x, sense x → byObservation x :=
  ⟨requires i here,fun h => notFromWatching (h i here)⟩

-- §368, what is accepted as a rendering of the room.
theorem paintingTheRoom {I Colour : Type} (described painted : I → Colour)
    (green darkRed : Colour) (chairs : I)
    (distinct : green ≠ darkRed) (word : described chairs = green)
    (paint : painted chairs = darkRed)
    (approved : (I → Colour) → Prop) (yes : approved painted) :
    ¬∀ image, approved image → ∀ x, described x = image x :=
  fun h => distinct (word.symm.trans ((h painted yes chairs).trans paint))

-- §§325, 477–482. Test a proposed logical reading, without presuming it.
theorem inductionColumn (p q : Sentence S) :
    Consequence [project name p] (project name q) ↔
    ¬∃ v, coherent name v ∧ Ground p v ∧ ¬Ground q v := by
  rw [includedGrounds]
  constructor
  · rintro h ⟨v,hv,a⟩
    exact (flameInference _ _).mp (h v hv) a
  · exact fun h v hv => (flameInference _ _).mpr (fun a => h ⟨v,hv,a⟩)

theorem differentSituations (s t : S × S) (ne : pairMap name s ≠ pairMap name t) :
    ∃ v, coherent name v ∧ Ground (.atom s) v ∧ ¬Ground (.atom t) v :=
  Classical.byContradiction fun no =>
    ne ((atomicConsequence name s t).mp ((inductionColumn name _ _).mpr no))

theorem groundsInUse (p q : Sentence S) (reason : Sentence S → Sentence S → Prop)
    (past : reason p q)
    (noEntailment : ¬Consequence [project name p] (project name q)) :
    ∃ v, coherent name v ∧ reason p q ∧ Ground p v ∧ ¬Ground q v := by
  obtain ⟨v,hv,y,n⟩ := Classical.byContradiction
    (fun h => noEntailment ((inductionColumn name p q).mpr h))
  exact ⟨v,hv,past,y,n⟩

theorem stoppingAtTheStandard {A : Type} (why : A → A → Prop) (a : Nat → A) (n : Nat)
    (upTo : ∀ k, k < n → why (a (k+1)) (a k))
    (endHere : ¬∃ x, why x (a n)) :
    ∀ j, (∀ k, k < j → why (a (k+1)) (a k)) ↔ j ≤ n := by
  intro j
  exact ⟨fun h => Nat.le_of_not_gt (fun b =>
    endOfReasons why a n endHere (fun k hk => h k (Nat.lt_of_le_of_lt hk b))),
    fun b k hk => upTo k (Nat.lt_of_lt_of_le hk b)⟩

def reachesEnd {A : Type} (why : A → A → Prop) (a : Nat → A) (n : Nat) :=
  (∀ k, k < n → why (a (k+1)) (a k)) ∧ ¬∃ x, why x (a n)

theorem endInExperience {A : Type} (why : A → A → Prop) (a : Nat → A)
    (stops : ∃ n, reachesEnd why a n) :
    ∃ n, ∀ j, reachesEnd why a j ↔ j = n := by
  obtain ⟨n,h⟩ := stops
  have bound := stoppingAtTheStandard why a n h.1 h.2
  refine ⟨n,fun j => ⟨fun k => ?_,fun e => e.symm ▸ h⟩⟩
  exact Nat.le_antisymm ((bound j).mp k.1) ((stoppingAtTheStandard why a j k.1 k.2 n).mp h.1)

-- PI §§478–481, 485. Count in a fixed ordering of this justification.
theorem reasonsActuallyGiven {A : Type} (why : A → A → Prop) (a : Nat → A)
    (givenReason : ∃ p, why p (a 0)) (stops : ∃ n, reachesEnd why a n) :
    ∃ n, 0 < n ∧ ∀ j, reachesEnd why a j ↔ j = n := by
  obtain ⟨n,h⟩ := endInExperience why a stops
  refine ⟨n,Nat.pos_of_ne_zero ?_,h⟩
  intro e
  exact ((h 0).mpr e.symm).2 givenReason

theorem tableAndExperience (why : Sentence S → Sentence S → Prop) (a : Nat → Sentence S)
    (past : why (a 1) (a 0))
    (noEntailment : ¬Consequence [project name (a 1)] (project name (a 0)))
    (stops : ∃ n, reachesEnd why a n) :
    ∃ n, (∀ j, reachesEnd why a j ↔ j = n) ∧
      ∃ k, k < n ∧ why (a (k+1)) (a k) ∧
        ∃ v, coherent name v ∧ Ground (a (k+1)) v ∧ ¬Ground (a k) v := by
  obtain ⟨v,h,r,p,q⟩ := groundsInUse name (a 1) (a 0) why past noEntailment
  obtain ⟨n,pos,unique⟩ := reasonsActuallyGiven why a ⟨a 1,r⟩ stops
  exact ⟨n,unique,0,pos,r,v,h,p,q⟩

-- On Certainty §§190, 192, 203–204. Ranges over evidence cited here.
theorem historicalEvidence {A : Type} (why : A → A → Prop) (a b : Nat → A)
    (support : ∃ p, why p (a 0)) (noneForOther : ¬∃ p, why p (b 0))
    (stops : ∃ n, reachesEnd why a n) :
    ∃ n, 0 < n ∧ (∀ j, reachesEnd why a j ↔ j = n) ∧
      ∀ j, 0 < j → ¬(∀ k, k < j → why (b (k+1)) (b k)) := by
  obtain ⟨n,pos,unique⟩ := reasonsActuallyGiven why a support stops
  exact ⟨n,pos,unique,fun _ positive step => noneForOther ⟨b 1,step 0 positive⟩⟩

-- §§213, 337, 633–637. The entries may be words or the written terms
-- of a series. The possibilities do not specify an act of interpretation.
theorem twoPossibleContinuations {W : Type}
    (possible : (Nat → W) → Prop) (u v : Nat → W)
    (one : possible u) (another : possible v) (different : u ≠ v) :
    ¬∃ b : Nat → W, ∀ s, possible s → ∀ k, b k = s k := by
  rintro ⟨b,h⟩
  exact different ((wordOrder b u (h _ one)).1.symm.trans (wordOrder b v (h _ another)).1)

theorem whatIsRemembered {W : Type} (fitsSituation : (Nat → Option W) → Prop)
    (u v : Nat → Option W) (one : fitsSituation u) (another : fitsSituation v) (different : u ≠ v)
    (remember : (Nat → Option W) → Prop) (recall : ∃ s, fitsSituation s ∧ remember s) :
    ∃ s k t, remember s ∧ fitsSituation s ∧ fitsSituation t ∧ s k ≠ t k := by
  obtain ⟨s,f,r⟩ := recall
  have h := twoPossibleContinuations fitsSituation u v one another different
  apply Classical.byContradiction
  intro no
  exact h ⟨s,fun t a k => Classical.byContradiction fun ne => no ⟨s,k,t,r,f,a,ne⟩⟩

theorem withoutChoosing {W : Type} (fitsSituation : (Nat → Option W) → Prop)
    (u v : Nat → Option W) (one : fitsSituation u) (another : fitsSituation v) (different : u ≠ v)
    (remember chose : (Nat → Option W) → Prop)
    (recalled : ∃ s, fitsSituation s ∧ remember s ∧ ¬chose s) :
    ¬∀ s, fitsSituation s → remember s →
      (∃ k t, fitsSituation t ∧ s k ≠ t k) → chose s := by
  obtain ⟨s,k,t,⟨r,n⟩,f,g,d⟩ := whatIsRemembered fitsSituation u v one another different
    (fun s => remember s ∧ ¬chose s) recalled
  exact fun all => n (all s f r ⟨k,t,g,d⟩)

def startsAsTaught (a : Nat → Nat) := ∀ k, k ≤ 500 → a k = repeatOp teacher k 0

theorem readingsOfTheBeginning :
    ¬∃ b : Nat → Nat, ∀ a, startsAsTaught a → ∀ k, b k = a k := by
  obtain ⟨⟨f,h,j⟩,⟨g,u,v⟩,ne⟩ := interpretations
  exact twoPossibleContinuations startsAsTaught (fun k => repeatOp f k 0)
    (fun k => repeatOp g k 0) h u
    (fun eq => ne (j.symm.trans ((congrFun eq 501).trans v)))

end Synthesis.Wittgenstein
