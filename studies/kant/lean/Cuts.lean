import KantTree
/- 三個可獨立撤去的保持條件。每個狀態有三對記號，對應 T、P、R。
   停用保持時第二個動作會清除第一個記號；每次動作本身仍冪等。
   所有問題前件均真。不令任何主幹或枝幹因前件為假而空真。 -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace KantTree.Cuts
open KantActivity KantActivity.Rebuild KantTree.Root
abbrev D : Sorts := ⟨Unit,Unit,Activity.Three,Activity.Three,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩
abbrev Mark := Bool × Bool
abbrev State3 := Mark × Mark × Mark
def a (g : Mark) : Mark := (true, g.2)
def b (on' : Bool) (g : Mark) : Mark := (g.1 && on', true)

def act (t p r : Bool) : Task D → State3 → State3
  | .rep _ 0, g => (a g.1, g.2)
  | .rep _ (_+1), g => (b t g.1, g.2)
  | .incl, g => (g.1, a g.2.1, g.2.2)
  | .decree, g => (g.1, b p g.2.1, g.2.2)
  | .start _, g => (g.1,g.2.1,a g.2.2)
  | .revise _, g => (g.1,g.2.1,b r g.2.2)
def w (t p r : Bool) : System D State3 where
  initial := ((false,false),(false,false),(false,false))
  act := act t p r
  first := fun _ => 0
  rest := fun _ => [1]
def own (t p r : Bool) : Grounds State3 where
  matter := fun g => ¬ Fixed (act t p r) .incl g
  alien := fun g => ¬ Fixed (act t p r) .decree g
  form := fun g => Fixed (act t p r) .incl g ∧ Fixed (act t p r) .decree g
def method (t p r : Bool) : Method D State3 where
  borrowed := fun l g => ¬ Fixed (act t p r) (.start l) g
  dictate := fun l g => ¬ Fixed (act t p r) (.revise l) g
  selfRule := fun l g => Fixed (act t p r) (.start l) g
  useOnly := fun l g => Fixed (act t p r) (.revise l) g
def d (t : Bool) : TimeData D where
  objective := fun _ => True
  governed := fun _ => t = true
  sameBearer := fun _ => t = true
  together := fun _ => True
  reciprocal := fun _ => t = true
  persistentFn := .a
  causeFn := .b
  communityFn := .c
def sub (p r : Bool) : Substrate D where
  B := Unit
  base := fun _ => ()
  undetermined := fun _ => True
  determinable := fun _ => r = true
  practical := fun _ _ => p = true ∧ r = true

theorem once (t p r : Bool) : Once (act t p r) := by
  intro i g
  cases i with
  | rep _ n => cases n <;> cases t <;> simp [Fixed, act, a, b]
  | incl => rfl
  | decree => cases p <;> simp [Fixed, act, b]
  | start => rfl
  | revise => cases r <;> simp [Fixed, act, b]

theorem whenAll : Law (act true true true) := by
  refine ⟨once _ _ _, ?_⟩
  intro i j g h
  rcases g with ⟨⟨x,y⟩,⟨u,v⟩,⟨z,e⟩⟩
  have step : ∀ (i : Task D) (g : State3), 
      (g.1.1 = true → (act true true true i g).1.1 = true) ∧
      (g.1.2 = true → (act true true true i g).1.2 = true) ∧
      (g.2.1.1 = true → (act true true true i g).2.1.1 = true) ∧
      (g.2.1.2 = true → (act true true true i g).2.1.2 = true) ∧
      (g.2.2.1 = true → (act true true true i g).2.2.1 = true) ∧
      (g.2.2.2 = true → (act true true true i g).2.2.2 = true) := by
    intro k q
    cases k with
    | rep _ n => cases n <;> simp [act, a, b]
    | _ => simp [act,a,b]
  obtain ⟨s1,s2,s3,s4,s5,s6⟩ := step j ((x,y),(u,v),(z,e))
  generalize act true true true j ((x,y),(u,v),(z,e)) = l at *
  rcases l with ⟨⟨x',y'⟩,⟨u',v'⟩,⟨z',e'⟩⟩
  cases i with
  | rep _ n => cases n <;> simp [Fixed,act,a,b] at h ⊢ <;> first | exact s1 h | exact s2 h | exact s3 h | exact s4 h | exact s5 h | exact s6 h
  | _ => simp [Fixed,act,a,b] at h ⊢ <;> first | exact s1 h | exact s2 h | exact s3 h | exact s4 h | exact s5 h | exact s6 h
theorem both (on' : Bool) (g : Mark) (h : a g = g) (k : b on' g = g) : on' = true := by
  have z : true = g.1 := congrArg Prod.fst h
  have e : (g.1 && on') = g.1 := congrArg Prod.fst k
  simpa [← z] using e
def decideThree (A B : Prop) [Decidable A] [Decidable B] : (¬ A ∨ ¬ B) ∨ A ∧ B := by
  by_cases h : A
  · by_cases k : B
    · exact .inr ⟨h,k⟩
    · exact .inl (.inr k)
  · exact .inl (.inl h)
def v (t p r : Bool) : Model D where
  adequateCause := fun _ => p = true
  appearance := fun _ _ => True
  apperception := fun _ _ => t = true
  apprehend := fun _ _ => True
  autonomy := fun _ => p = true
  blocksBarrier := fun _ _ => True
  category := fun _ _ _ => t = true
  causal := fun _ _ => t = true
  change := fun _ _ => True
  claimAssent := fun _ _ => True
  coexist := fun _ _ => True
  cognition := fun _ _ => True
  commonPowers := fun _ => True
  communicate := fun _ => True
  conditioned := fun _ _ => True
  continueSearch := fun _ _ => True
  determinable := fun _ => True
  determinate := fun _ _ => True
  distinctPlace := fun _ _ => True
  divineDuties := fun _ => p = true
  enduringReference := fun _ _ => t = true
  enterCivil := fun _ _ => True
  expObj := fun _ _ => True
  fact := fun _ => True
  feasible := fun _ => p = true
  fineArt := fun _ _ => True
  finiteEnds := fun _ => True
  formAlone := fun _ => True
  freedom := fun _ => True
  genius := fun _ _ => True
  givenObj := fun _ _ => True
  godPostulate := fun _ => p = true
  holiness := fun _ => p = true
  humanST := fun _ _ => True
  immortality := fun _ => p = true
  independent := fun _ => True
  judgmentFn := fun _ _ _ => t = true
  lawful := fun _ => True
  finalAim := fun _ _ => True
  naturalEnd := fun _ _ => True
  needFit := fun _ _ => p = true
  neededForSynthesis := fun _ _ => True
  needsRule := fun _ _ => True
  noMatter := fun _ => True
  noRecipe := fun _ _ => True
  noTransfer := fun _ _ => True
  objectCondition := fun _ _ => True
  objectiveEnd := fun _ _ => p = true
  oneInt := fun _ _ => True
  onlyOurForm := fun _ _ => True
  organized := fun _ _ => True
  outer := fun _ _ => True
  presuppose := fun _ _ => r = true
  progress := fun _ => p = true
  promote := fun _ => p = true
  proportion := fun _ => p = true
  purePower := fun _ => True
  pureTaste := fun _ _ => True
  rationalOther := fun _ _ => True
  realize := fun _ _ => p = true
  reciprocal := fun _ _ => True
  empiricalSeries := fun _ _ => True
  guidingThread := fun _ _ => r = true
  reflect := fun _ _ => True
  particularLaws := fun _ _ => True
  concernsRealization := fun _ _ _ => True
  correctSubsumption := fun _ _ => True
  resistWrong := fun _ _ => True
  respectEnd := fun _ _ => p = true
  rightful := fun _ _ => True
  ruleSuccession := fun _ _ => t = true
  sameGround := fun _ _ => True
  seekOrder := fun _ _ => True
  seekTotal := fun _ _ => True
  spatial := fun _ _ => True
  substance := fun _ _ => t = true
  temporal := fun _ _ => True
  thought := fun _ _ => True
  transition := fun _ _ _ => p = true ∧ r = true
  unavoidablePrivate := fun _ _ => True
  universalTest := fun _ => p = true
  unsettled := fun _ _ => True
  validApriori := fun _ _ => True
  wholeDepends := fun _ _ => True

theorem background (t p r : Bool) :
    Context (w t p r) (v t p r) () id (d t) (own t p r) (method t p r) (sub p r) where
  t := {
    co := by
      intro x _ g ok
      have f : act t p r (.rep x 0) g = g := ok (.rep x 0) (by simp [reps,w])
      have l : act t p r (.rep x 1) g = g := ok (.rep x 1) (by simp [reps,w])
      exact both t g.1 (congrArg Prod.fst f) (congrArg Prod.fst l)
    d1 := fun _ _ => trivial
    d2 := fun _ _ => trivial
    d3 := fun _ h => ⟨.a,h⟩
    d4 := fun _ _ h => h }
  tm := {
    c1 := fun _ _ => ⟨trivial,trivial⟩
    t2 := fun _ _ => trivial
    t3 := fun _ _ => trivial
    objChange := fun _ _ => trivial
    general := fun _ _ _ h => h
    reference := fun _ h _ => h
    persist := fun _ h => h
    identify := fun _ _ h => h
    bearer := fun _ _ h => h
    order := fun _ h _ _ => h
    cause := fun _ h => h
    causal := fun _ _ h => h
    coexists := fun _ _ => ⟨trivial,trivial⟩
    interact := fun _ _ h => h
    community := fun _ _ h => h }
  p := {
    vary := fun _ h => h
    authority := fun _ h => h
    split := fun g => decideThree (act t p r .incl g = g) (act t p r .decree g = g)
    read := fun g _ _ _ h =>
      both p g.2.1 (congrArg (fun x : State3 => x.2.1) h.1)
          (congrArg (fun x : State3 => x.2.1) h.2)
    universal := fun x => x }
  r := {
    early := fun _ _ x => x
    openLaw := fun _ _ x => x
    origin := fun l g => (Classical.em (Fixed (act t p r) (.start l) g)).symm
    range := fun l g => (Classical.em (Fixed (act t p r) (.revise l) g)).symm
    sys := fun _ _ => trivial
    fit := fun _ g _ i j => both r g.2.2 (congrArg (fun x : State3 => x.2.2) i)
         (congrArg (fun x : State3 => x.2.2) j) }
  cross := {
    m1 := fun _ _ h => h
    m2 := fun _ h => h
    limit := fun _ _ => trivial
    openTo := fun _ _ h => h
    same := fun _ _ _ r' p' => ⟨p',r'⟩
    link := fun _ _ _ _ h => h }
  entry := by
    constructor <;> simp [A1,T1,T2,T3,T4,T5,A3,R1,P0,P1,P2,L1,L2,L3,L4,L5,J3,J4,J5,J6,I1,I2,S1,S2,K1,K2,v]
  more := {
    h1 := fun _ _ => trivial
    h2 := fun _ _ h => h
    h3 := fun _ h => h
    g1 := fun _ h => h
    g2 := fun h => h
    g3 := fun h => ⟨h,h⟩
    g4 := fun h => h
    g5 := fun h => h
    g6 := fun h => h
    g7 := fun h => h
    g8 := fun h _ => h }
theorem consistent : All21 (v true true true) () :=
  tree (w := w true true true) whenAll (background true true true)

def Pattern (v : Model D) (t p r : Bool) : Prop :=
  (Q01 v () ↔ (True)) ∧
  (Q02 v () ↔ (True)) ∧
  (Q03 v () ↔ (t = true)) ∧
  (Q04 v () ↔ (t = true)) ∧
  (Q05 v () ↔ (True)) ∧
  (Q06 v () ↔ (True)) ∧
  (Q07 v () ↔ (p = true)) ∧
  (Q08 v () ↔ (p = true)) ∧
  (Q09 v () ↔ (True)) ∧
  (Q10 v () ↔ (True)) ∧
  (Q11 v () ↔ (p = true)) ∧
  (Q12 v () ↔ (p = true)) ∧
  (Q13 v () ↔ (r = true)) ∧
  (Q14 v () ↔ (True)) ∧
  (Q15 v () ↔ (True)) ∧
  (Q16 v () ↔ (p = true ∧ r = true)) ∧
  (Q17 v () ↔ (True)) ∧
  (Q18 v () ↔ (True)) ∧
  (Q19 v () ↔ (t = true)) ∧
  (Q20 v () ↔ (True)) ∧
  (Q21 v () ↔ (p = true))

theorem exactPattern (t p r : Bool) : Pattern (v t p r) t p r := by
  simp [Pattern, v, D, Q01, Q02, Q03, Q04, Q05, Q06, Q07, Q08, Q09, Q10, Q11, Q12, Q13, Q14, Q15, Q16, Q17, Q18, Q19, Q20, Q21, Model.lawReflection]
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨Activity.Three.a,h⟩⟩
def emptyInterpretation : Model D where
  adequateCause := fun _ => False
  appearance := fun _ _ => False
  apperception := fun _ _ => False
  apprehend := fun _ _ => False
  autonomy := fun _ => False
  blocksBarrier := fun _ _ => False
  category := fun _ _ _ => False
  causal := fun _ _ => False
  change := fun _ _ => True
  claimAssent := fun _ _ => False
  coexist := fun _ _ => False
  cognition := fun _ _ => True
  commonPowers := fun _ => False
  communicate := fun _ => True
  conditioned := fun _ _ => True
  continueSearch := fun _ _ => False
  determinable := fun _ => False
  determinate := fun _ _ => False
  distinctPlace := fun _ _ => False
  divineDuties := fun _ => False
  enduringReference := fun _ _ => False
  enterCivil := fun _ _ => False
  expObj := fun _ _ => True
  fact := fun _ => False
  feasible := fun _ => False
  fineArt := fun _ _ => True
  finiteEnds := fun _ => True
  formAlone := fun _ => False
  freedom := fun _ => False
  genius := fun _ _ => False
  givenObj := fun _ _ => False
  godPostulate := fun _ => False
  holiness := fun _ => False
  humanST := fun _ _ => True
  immortality := fun _ => False
  independent := fun _ => False
  judgmentFn := fun _ _ _ => False
  lawful := fun _ => False
  finalAim := fun _ _ => True
  naturalEnd := fun _ _ => False
  needFit := fun _ _ => False
  neededForSynthesis := fun _ _ => True
  needsRule := fun _ _ => False
  noMatter := fun _ => False
  noRecipe := fun _ _ => False
  noTransfer := fun _ _ => False
  objectCondition := fun _ _ => False
  objectiveEnd := fun _ _ => False
  oneInt := fun _ _ => False
  onlyOurForm := fun _ _ => False
  organized := fun _ _ => True
  outer := fun _ _ => True
  presuppose := fun _ _ => False
  progress := fun _ => False
  promote := fun _ => False
  proportion := fun _ => False
  purePower := fun _ => False
  pureTaste := fun _ _ => True
  rationalOther := fun _ _ => True
  realize := fun _ _ => False
  reciprocal := fun _ _ => False
  empiricalSeries := fun _ _ => True
  guidingThread := fun _ _ => False
  reflect := fun _ _ => True
  particularLaws := fun _ _ => True
  concernsRealization := fun _ _ _ => True
  correctSubsumption := fun _ _ => True
  resistWrong := fun _ _ => True
  respectEnd := fun _ _ => False
  rightful := fun _ _ => False
  ruleSuccession := fun _ _ => False
  sameGround := fun _ _ => False
  seekOrder := fun _ _ => False
  seekTotal := fun _ _ => False
  spatial := fun _ _ => False
  substance := fun _ _ => False
  temporal := fun _ _ => False
  thought := fun _ _ => False
  transition := fun _ _ _ => False
  unavoidablePrivate := fun _ _ => True
  universalTest := fun _ => False
  unsettled := fun _ _ => False
  validApriori := fun _ _ => False
  wholeDepends := fun _ _ => False

def None21 (m : Model D) :=
  ¬ Q01 m () ∧
  ¬ Q02 m () ∧
  ¬ Q03 m () ∧
  ¬ Q04 m () ∧
  ¬ Q05 m () ∧
  ¬ Q06 m () ∧
  ¬ Q07 m () ∧
  ¬ Q08 m () ∧
  ¬ Q09 m () ∧
  ¬ Q10 m () ∧
  ¬ Q11 m () ∧
  ¬ Q12 m () ∧
  ¬ Q13 m () ∧
  ¬ Q14 m () ∧
  ¬ Q15 m () ∧
  ¬ Q16 m () ∧
  ¬ Q17 m () ∧
  ¬ Q18 m () ∧
  ¬ Q19 m () ∧
  ¬ Q20 m () ∧
  ¬ Q21 m ()
theorem rootAlone : Law (act true true true) ∧ None21 emptyInterpretation := by
  refine ⟨whenAll,?_⟩
  simp [None21, emptyInterpretation, D, Q01, Q02, Q03, Q04, Q05, Q06, Q07, Q08, Q09, Q10, Q11, Q12, Q13, Q14, Q15, Q16, Q17, Q18, Q19, Q20, Q21, Model.lawReflection]

theorem threeRuns (t p r : Bool) :
    (TRun (w t p r) ↔ t = true) ∧ (PRun (w t p r) ↔ p = true) ∧
    (RRun (w t p r) ↔ r = true) := by
  constructor
  · constructor
    · intro h
      exact a2From h (background t p r).t () trivial
    · intro ht
      subst t
      intro x i hi
      simp [reps,w] at hi
      rcases hi with h|h <;> subst i <;> rfl
  · constructor
    · constructor
      · intro h
        exact (lawFrom h (background t p r).p trivial).1
      · intro hp
        subst p
        intro i hi
        simp at hi
        rcases hi with h|h <;> subst i <;> rfl
    · constructor
      · intro h
        exact reflection h (background t p r).r () ⟨trivial,trivial⟩
      · intro hr
        subst r
        intro l i hi
        simp at hi
        rcases hi with h|h <;> subst i <;> rfl

theorem sixBits (t p r : Bool) :
    Law (act t p r) ↔ t = true ∧ p = true ∧ r = true := by
  constructor
  · intro h
    have ans := tree (w := w t p r) h (background t p r)
    exact ⟨ans.2.1.2.1 () trivial,ans.2.2.1.1.1,ans.2.2.2.1 () ⟨trivial,trivial⟩⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact whenAll
end KantTree.Cuts
