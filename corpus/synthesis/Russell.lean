import PhilosophyLean.FregeRussellBooks

namespace Synthesis.Russell
open PhilosophyLean.Frege PhilosophyLean.Frege.Book PhilosophyLean.Russell.Book

variable {A D : Type}

/-- Individuals stay in A throughout. The induction quantifier ranges
over families of bundles, including candidates not yet realized. -/
def infinityAt (A : Type) :=
  ∀ n : Bundle A, InductiveNumber n → ∃ F, n F

def peanoAt (A : Type) :=
  ∃ H : Arithmetic (Bundle A), H.numbers = InductiveNumber ∧
    H.first = nilNumber A ∧ H.succ = increment

theorem bySimilarity (F G : A → Prop) :
    numberExtension F G ↔ numberExtension G = numberExtension F :=
  classTest F G

theorem byRemoving (n : Bundle A) (F G : A → Prop)
    (eq : numberExtension F = n) :
    increment n G ↔ (extensionCounting A).Next n (numberExtension G) := by
  subst n
  constructor
  · rintro ⟨a,ha,h⟩
    exact ⟨G,a,ha,(bySimilarity F _).mp h,rfl⟩
  · exact (incrementTest F G).mpr

theorem memberDeterminesNumber {n : Bundle A} (hn : InductiveNumber n) :
    ∀ F, n F → numberExtension F = n := by
  apply hn (fun k => ∀ F, k F → numberExtension F = k)
  · exact fun F h => (bySimilarity (fun x => x ≠ x) F).mp h
  · intro k ih G hg
    obtain ⟨a,ha,t⟩ := hg
    have eq := ih (without G a) t
    have step := (byRemoving k _ G eq).mp ⟨a,ha,t⟩
    funext H
    apply propext
    rw [bySimilarity,byRemoving k _ H eq]
    constructor
    · intro h
      rw [h]
      exact step
    · exact fun edge => (extensionCounting A).nextUnique edge step

theorem cannotBeItsSuccessor {n : Bundle A} (hn : InductiveNumber n)
    (inhabited : ∃ F, n F) : n ≠ increment n := by
  obtain ⟨F,f⟩ := inhabited
  intro eq
  have h : increment n F := eq ▸ f
  obtain ⟨x,hx,rest⟩ := h
  have back := (inductiveRigid hn).2 _ _ rest f (fun _ h => h.1)
  exact (back x hx).2 rfl

theorem cancellation (h : infinityAt A) : CancelLaw A := by
  intro n m hn hm e
  obtain ⟨G,hg⟩ := h (increment n) (inductiveStep hn)
  obtain ⟨a,ha,u⟩ := hg
  have both : increment m G := e ▸ (show increment n G from ⟨a,ha,u⟩)
  obtain ⟨b,hb,v⟩ := both
  have corr := cancelPoint ha hb (equinumerousOfEqualNumberExtensions rfl)
  exact (memberDeterminesNumber hn _ u).symm.trans
    ((equalNumberExtensions corr).trans (memberDeterminesNumber hm _ v))

theorem existenceNeeded (h : CancelLaw A) : infinityAt A := by
  intro n hn
  apply hn (fun k => InductiveNumber k ∧ (∃ F, k F)) _ _ |>.2
  · exact ⟨fun _ start _ => start,fun _ => False,(zeroClass _).mpr fun _ => id⟩
  · intro k ih
    have hk := inductiveStep ih.1
    refine ⟨hk, Classical.byContradiction ?_⟩
    intro absent
    have eq : increment k = increment (increment k) := by
      funext F
      apply propext
      exact ⟨fun m => (absent ⟨_,m⟩).elim,
        fun ⟨_,_,t⟩ => (absent ⟨_,t⟩).elim⟩
    exact cannotBeItsSuccessor ih.1 ih.2 (h k _ ih.1 hk eq)

theorem arithmeticExactly (A : Type) : peanoAt A ↔ infinityAt A := by
  constructor
  · rintro ⟨H,nums,_,s⟩
    apply existenceNeeded
    intro n m hn hm e
    exact H.cancel n m (nums.symm ▸ hn) (nums.symm ▸ hm) (by rw [s]; exact e)
  · intro h
    let P : Arithmetic (Bundle A) :=
      { numbers := InductiveNumber
        first := nilNumber A
        succ := increment
        start := fun _ z _ => z
        closed := fun _ => inductiveStep
        cancel := cancellation h
        firstMissed := fun n _ => incrementNeverZero n
        induction := by
          intro Q z s n hn
          exact (hn (fun k => InductiveNumber k ∧ Q k) ⟨fun _ a _ => a,z⟩
            (fun k pair => ⟨inductiveStep pair.1,s k pair.1 pair.2⟩)).2 }
    exact ⟨P,rfl,rfl,rfl⟩

abbrev SeqEdge (A : Type) (x y : Subtype (@InductiveNumber A)) :=
  increment x.val = y.val

theorem allPositions {B : Type} (H : Arithmetic B) (x : Subtype H.numbers) :
    ∃ i, H.term i = x.val ∧ ∀ j, H.term j = x.val → j = i := by
  obtain ⟨i,h⟩ := H.termOnto x.val x.property
  exact ⟨i,h,fun j g => H.termInj (g.trans h.symm)⟩

theorem positionMap {B : Type} (H : Arithmetic B) :
    Nonempty (Correlator (fun i j : Nat => i+1 = j) H.adjacency) := by
  have unique {i j : Nat} (h : H.term i = H.term j) : i = j := by
    obtain ⟨k,_,only⟩ := allPositions H ⟨H.term j,H.termNumber j⟩
    exact (only i h).trans (only j rfl).symm
  refine ⟨{ map := fun i => ⟨H.term i,H.termNumber i⟩
            inj := fun e => unique (congrArg Subtype.val e)
            onto := ?_
            respects := fun i j => ⟨fun e => congrArg H.term e,
              fun h => unique (i:=i+1) (j:=j) h⟩ }⟩
  intro x
  obtain ⟨i,h,_⟩ := allPositions H x
  exact ⟨i,subEquality h⟩

theorem anyProgression {B : Type} (H : Arithmetic B) (inf : infinityAt A) :
    Nonempty (Correlator (SeqEdge A) H.adjacency) := by
  obtain ⟨K,num,_,s⟩ := (arithmeticExactly A).mpr inf
  obtain ⟨c⟩ := positionMap K
  obtain ⟨d⟩ := positionMap H
  have same := c.reverse.compose d
  unfold Arithmetic.adjacency at same
  rw [num,s] at same
  exact ⟨same⟩

theorem sameCardinal (inf : infinityAt A) (H : Arithmetic (Bundle A)) :
    numberExtension (@InductiveNumber A) = numberExtension H.numbers := by
  obtain ⟨c⟩ := anyProgression H inf
  have h : Equinumerous (@InductiveNumber A) H.numbers := ⟨graph c.map c.inj c.onto⟩
  exact (bySimilarity _ _).mp h

theorem sequenceReflects (inf : infinityAt A) :
    Equinumerous (@InductiveNumber A) (without (@InductiveNumber A) (nilNumber A)) := by
  obtain ⟨K,num,first,_⟩ := (arithmeticExactly A).mpr inf
  have h := K.reflexiveClass
  rw [num,first] at h
  exact h

theorem sequenceNotInductive (inf : infinityAt A) :
    ¬ InductiveNumber (numberExtension (@InductiveNumber A)) := by
  intro ind
  obtain ⟨m⟩ := sequenceReflects inf
  have full := (bySimilarity (@InductiveNumber A) _).mpr rfl
  have back := (inductiveRigid ind).2 _ _ ⟨m.reverse⟩ full (fun _ h => h.1)
  exact (back (nilNumber A) (fun _ z _ => z)).2 rfl

theorem individualsNotInductive (h : peanoAt A) :
    ¬ InductiveNumber (numberExtension (fun _ : A => True)) := by
  intro ind
  have inf := (arithmeticExactly A).mp h
  obtain ⟨G,a,_,rest⟩ := inf _ (inductiveStep ind)
  have full := (bySimilarity (fun _ : A => True) _).mpr rfl
  have back := (inductiveRigid ind).2 _ _ rest full (fun _ _ => trivial)
  exact (back a trivial).2 rfl

def denotes (F : A → Prop) := ∃ c, ∀ x, F x ↔ x = c

def says (F P : A → Prop) := ∃ c, (∀ x, F x ↔ x = c) ∧ P c

theorem denotesIff (F : A → Prop) :
    denotes F ↔ (∃ x, F x) ∧ ∀ x y, F x → F y → x = y := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨⟨c,(h c).mpr rfl⟩,fun x y fx fy => ((h x).mp fx).trans ((h y).mp fy).symm⟩
  · rintro ⟨⟨c,h⟩,u⟩
    exact ⟨c,fun x => ⟨fun f => u x c f h,fun e => e.symm ▸ h⟩⟩

theorem descriptionIff (F P : A → Prop) :
    says F P ↔ denotes F ∧ ∀ x, F x → P x := by
  constructor
  · rintro ⟨c,h,p⟩
    exact ⟨⟨c,h⟩,fun x f => ((h x).mp f).symm ▸ p⟩
  · rintro ⟨⟨c,h⟩,p⟩
    exact ⟨c,h,p c ((h c).mpr rfl)⟩

theorem negatedPredicate (F P : A → Prop) :
    says F (fun x => ¬ P x) ↔ denotes F ∧ ¬ says F P := by
  rw [descriptionIff,descriptionIff]
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨⟨x,f⟩,_⟩ := (denotesIff F).mp d
    exact ⟨d,fun y => h x f (y.2 x f)⟩
  · rintro ⟨d,h⟩
    have u := ((denotesIff F).mp d).2
    exact ⟨d,fun x f p => h ⟨d,fun y g => u x y f g ▸ p⟩⟩

theorem implicationScopes (F P : A → Prop) (q : Prop) (missing : ¬ denotes F) :
    (says F P → q) ∧ ¬ says F (fun x => P x → q) :=
  ⟨fun h => (missing ((descriptionIff F P).mp h).1).elim,
    fun h => missing ((descriptionIff F _).mp h).1⟩

theorem unitClass (F : A → Prop) :
    denotes F ↔ increment (nilNumber A) F := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨c,(h c).mpr rfl,(zeroClass _).mpr (fun x f => f.2 ((h x).mp f.1))⟩
  · rintro ⟨c,f,h⟩
    exact ⟨c,fun x => ⟨fun g => Classical.byContradiction
      (fun ne => (zeroClass _).mp h x ⟨g,ne⟩),fun e => e.symm ▸ f⟩⟩

theorem exactlyOne (F : A → Prop) :
    denotes F ↔ numberExtension F = increment (nilNumber A) := by
  rw [unitClass]
  constructor
  · exact memberDeterminesNumber (inductiveStep (fun _ z _ => z)) F
  · intro h
    rw [← h]
    exact (bySimilarity F F).mpr rfl

theorem countDescription (F P : A → Prop) :
    says F P ↔ numberExtension F = increment (nilNumber A) ∧ ∀ x, F x → P x := by
  rw [descriptionIff,exactlyOne]


theorem authorIdentity (F : A → Prop) (a : A) :
    says F (fun x => x = a) ↔ F a ∧ ∀ x, F x → x = a := by
  rw [countDescription, ← exactlyOne]
  constructor
  · rintro ⟨⟨c,h⟩,u⟩
    exact ⟨(h a).mpr (u c ((h c).mpr rfl)).symm,u⟩
  · rintro ⟨f,u⟩
    exact ⟨⟨a,fun x => ⟨u x,fun h => h.symm ▸ f⟩⟩,u⟩

theorem merelyDescriptive {Desc : Type} (f : Desc) (sat : Desc → A → Prop)
    (acquainted : A → Prop) (knowsExistence : Desc → Prop)
    (knowsIdentity : Desc → A → Prop)
    (trueExistence : knowsExistence f → denotes (sat f))
    (known : knowsExistence f) (none : ¬∃ a, acquainted a ∧ knowsIdentity f a) :
    numberExtension (sat f) = increment (nilNumber A) ∧
    ∀ a, acquainted a → ¬ knowsIdentity f a :=
  ⟨(exactlyOne _).mp (trueExistence known),fun a h k => none ⟨a,h,k⟩⟩

theorem describedJudgement {F : A → Prop} {b : A}
    (h : says F (fun x => x = b)) (P : A → Prop) : says F P ↔ P b := by
  obtain ⟨f,u⟩ := (authorIdentity F b).mp h
  rw [descriptionIff]
  exact ⟨fun k => k.2 b f,fun p =>
    ⟨((descriptionIff F _).mp h).1,fun x g => (u x g).symm ▸ p⟩⟩

theorem sharedSubject {F G : A → Prop}
    (f : numberExtension F = increment (nilNumber A))
    (g : numberExtension G = increment (nilNumber A))
    (share : ∃ x, F x ∧ G x) :
    ∃ b, F b ∧ G b ∧ ∀ P, (says F P ↔ P b) ∧ (says G P ↔ P b) := by
  obtain ⟨b,h,k⟩ := share
  have u := ((denotesIff F).mp ((exactlyOne F).mpr f)).2
  have v := ((denotesIff G).mp ((exactlyOne G).mpr g)).2
  exact ⟨b,h,k,fun P =>
    ⟨describedJudgement ((authorIdentity F b).mpr ⟨h,fun x a => u x b a h⟩) P,
     describedJudgement ((authorIdentity G b).mpr ⟨k,fun x a => v x b a k⟩) P⟩⟩

section Judging
variable {P : Type} (understand : P → Prop) (part : P → A → Prop)
    (know : A → Prop)

def constituents := ∀ q x, understand q → part q x → know x

theorem knownConstituents (rule : constituents understand part know)
    {p : P} (up : understand p) {b : A} (unseen : ¬know b)
    {F : A → Prop} (h : says F (fun x => x = b)) (Q : A → Prop) :
    (∀ t, part p t → know t) ∧ ¬part p b ∧ (says F Q ↔ Q b) :=
  ⟨fun t => rule p t up,fun c => unseen (rule p b up c),describedJudgement h Q⟩

def derived (direct : P → Prop) (arises inferable : P → P → Prop) (p : P) :=
  ∃ i, direct i ∧ arises i p ∧ inferable i p

theorem readingTestimony (rule : constituents understand part know)
    {direct : P → Prop} {arises inferable : P → P → Prop} {i p : P}
    (seen : direct i) (actual : arises i p) (valid : inferable i p) (up : understand p) :
    derived direct arises inferable p ∧ ∀ t, part p t → know t :=
  ⟨⟨i,seen,actual,valid⟩,fun t => rule p t up⟩

theorem understoodReport (rule : constituents understand part know)
    {direct : P → Prop} {arises inferable : P → P → Prop} {i p q : P}
    (seen : direct i) (actual : arises i p) (valid : inferable i p)
    (up : understand p) (uq : understand q) {b : A} (unseen : ¬know b)
    {F : A → Prop} (h : says F (fun x => x = b)) (Q : A → Prop) :
    derived direct arises inferable p ∧ ¬part p b ∧ ¬part q b ∧
      (says F Q ↔ Q b) := by
  obtain ⟨read,access⟩ := readingTestimony understand part know rule seen actual valid up
  exact ⟨read,fun member => unseen (access b member),
    (knownConstituents understand part know rule uq unseen h Q).2⟩

variable {Mind Rel : Type} (belief : Mind → A → Rel → A → Prop)
    (holds : Rel → A → A → Prop) {s : Mind} {a b : A} {r : Rel}

def veridical (s : Mind) (a : A) (r : Rel) (b : A) :=
  belief s a r b ∧ holds r a b

def mistaken (s : Mind) (a : A) (r : Rel) (b : A) :=
  belief s a r b ∧ ¬holds r a b

theorem orderedBelief (act : belief s a r b) :
    (veridical belief holds s a r b ∨ mistaken belief holds s a r b) ∧
    ¬ (veridical belief holds s a r b ∧ mistaken belief holds s a r b) := by
  refine ⟨?_,fun h => h.2.2 h.1.2⟩
  exact (Classical.em (holds r a b)).imp (And.intro act) (And.intro act)

theorem describedRelation (act : belief s a r b) {F G : A → Prop}
    (ha : says F (fun x => x = a)) (hb : says G (fun y => y = b)) :
    veridical belief holds s a r b ↔ says F (fun x => says G (holds r x)) := by
  rw [describedJudgement ha,describedJudgement hb]
  exact ⟨And.right,And.intro act⟩

theorem mistakenRelation (act : belief s a r b) {F G : A → Prop}
    (ha : says F (fun x => x = a)) (hb : says G (fun y => y = b)) :
    (mistaken belief holds s a r b ↔ ¬says F (fun x => says G (holds r x))) ∧
    (mistaken belief holds s a r b ↔ says F (fun x => says G (fun y => ¬holds r x y))) := by
  obtain ⟨cases,exclusive⟩ := orderedBelief belief holds act
  constructor
  · rw [← describedRelation belief holds act ha hb]
    exact ⟨fun m t => exclusive ⟨t,m⟩,fun nt => cases.resolve_left nt⟩
  · rw [describedJudgement ha,describedJudgement hb]
    exact ⟨And.right,And.intro act⟩

end Judging

theorem atPredicateLevel {sat : D → A → Prop} (red : Reducible sat)
    {n : Bundle A} (G : A → Prop) :
    ClassPred sat (fun d => n (sat d)) G ↔ n G := by
  constructor
  · rintro ⟨d,eq,h⟩
    have e : sat d = G := funext fun x => propext (eq x)
    exact e ▸ (show n (sat d) from h)
  · intro h
    obtain ⟨d,eq⟩ := red G
    refine ⟨d,eq,?_⟩
    change n (sat d)
    rw [show sat d = G from funext fun x => propext (eq x)]
    exact h

theorem boundFunction {sat : D → A → Prop} (red : Reducible sat) (M : D → A → Prop) :
    ∃ u v, ∀ x, (sat u x ↔ ∀ d, M d x) ∧ (sat v x ↔ ∃ d, M d x) := by
  obtain ⟨u,hu⟩ := red (fun x => ∀ d, M d x)
  obtain ⟨v,hv⟩ := red (fun x => ∃ d, M d x)
  exact ⟨u,v,fun x => ⟨hu x,hv x⟩⟩

-- Introduction II, p.56. Finite lists record the orders of occurrences.
def greatestOrder : List Nat → Nat
  | [] => 0
  | i::rest => max i (greatestOrder rest)

theorem ordersInside (l : List Nat) (n : Nat) :
    greatestOrder l < n ↔ 0 < n ∧ ∀ i ∈ l, i < n := by
  induction l with
  | nil => simp [greatestOrder]
  | cons i rest ih =>
    simp only [greatestOrder, Nat.max_lt, ih, List.mem_cons]
    constructor
    · rintro ⟨small,pos,tail⟩
      exact ⟨pos,fun j h => h.elim (fun eq => eq.symm ▸ small) (tail j)⟩
    · rintro ⟨pos,all⟩
      exact ⟨all i (.inl rfl),pos,fun j h => all j (.inr h)⟩

theorem highestBound (k : Nat) (l v : List Nat)
    (top : ∀ i ∈ l, i ≤ k) (pos : 0 < k) (lower : ∀ i ∈ v, i < k) :
    greatestOrder (k::l) + 1 = k+1 ∧ greatestOrder v + 1 < greatestOrder (k::l) + 1 := by
  have a := (ordersInside l (k+1)).mpr ⟨by omega,fun i h => Nat.lt_succ_of_le (top i h)⟩
  have b := (ordersInside v k).mpr ⟨pos,lower⟩
  rw [greatestOrder,Nat.max_eq_left (Nat.le_of_lt_succ a)]
  exact ⟨rfl, Nat.succ_lt_succ b⟩

theorem predicateIdentity {sat : D → A → Prop} (red : Reducible sat) (x y : A) :
    (∀ d, sat d x → sat d y) ↔ x = y := by
  obtain ⟨u,h⟩ := red (fun z => x = z)
  exact ⟨fun f => (h y).mp (f u ((h x).mpr rfl)),fun e _ p => e ▸ p⟩

theorem predicateIdentification {sat : D → A → Prop} (red : Reducible sat)
    (F : A → Prop) (a : A) :
    says F (fun x => x = a) ↔ F a ∧ ∀ x, F x → ∀ d, sat d x → sat d a := by
  rw [authorIdentity]
  exact ⟨fun h => ⟨h.1,fun x fx => (predicateIdentity red x a).mpr (h.2 x fx)⟩,
         fun h => ⟨h.1,fun x fx => (predicateIdentity red x a).mp (h.2 x fx)⟩⟩

theorem oneIdentityPredicate {sat : D → A → Prop} (red : Reducible sat) (x : A) :
    ∃ u, (∀ y, sat u y ↔ x = y) ∧ ∀ F, says F (fun z => z = x) ↔
      F x ∧ ∀ y, F y → sat u y := by
  obtain ⟨u,_,p⟩ := boundFunction red (fun d y => sat d x → sat d y)
  have eq := fun y => (p y).1.trans (predicateIdentity red x y)
  refine ⟨u,eq,fun F => ?_⟩
  rw [authorIdentity]
  exact and_congr Iff.rfl (forall_congr' fun y => imp_congr_right fun _ =>
    eq_comm.trans (eq y).symm)

theorem intensionalCase (sat : D → A → Prop) (u v : D)
    (mortal : A → Prop) (B : D → Prop)
    (agree : ∀ x, sat u x ↔ sat v x) (believes : B u) (notThought : ¬B v) :
    ((∀ x, sat u x → mortal x) ↔ ∀ x, sat v x → mortal x) ∧
      ClassPred sat B (sat v) ∧ ¬B v :=
  ⟨⟨fun h x w => h x ((agree x).mpr w),fun h x w => h x ((agree x).mp w)⟩,
    ⟨u,agree,believes⟩,notThought⟩

theorem derivedExtension (sat : D → A → Prop) (B : D → Prop) :
    (∀ u v, (∀ x, sat u x ↔ sat v x) → (B u ↔ B v)) ↔
      ∀ v, ClassPred sat B (sat v) ↔ B v := by
  constructor
  · intro ext v
    exact ⟨fun ⟨d,r,h⟩ => (ext d v r).mp h,fun h => ⟨v,fun _ => Iff.rfl,h⟩⟩
  · intro eq u v same
    rw [←eq u,←eq v]
    exact classInvariant sat B same

def representsRel (Z : D → A → A → Prop) (H : A → A → Prop) (d : D) :=
  ∀ x y, Z d x y ↔ H x y

theorem relationExtension (Z : D → A → A → Prop)
    (red : ∀ H, ∃ d, representsRel Z H d) (H : A → A → Prop) (a b : A) :
    H a b ↔ ∃ d, representsRel Z H d ∧ Z d a b := by
  obtain ⟨d,r⟩ := red H
  exact ⟨fun h => ⟨d,r,(r a b).mpr h⟩,fun ⟨_,p,t⟩ => (p a b).mp t⟩

theorem relationOfDescribed {Mind Rel : Type} (belief : Mind → A → Rel → A → Prop)
    (holds : Rel → A → A → Prop) {s : Mind} {a b : A} {r : Rel}
    (Z : D → A → A → Prop) (red : ∀ H, ∃ d, representsRel Z H d)
    (act : belief s a r b) {F G : A → Prop}
    (ha : says F (fun x => x = a)) (hb : says G (fun y => y = b)) :
    veridical belief holds s a r b ↔
      ∃ d, representsRel Z (holds r) d ∧ says F (fun x => says G (Z d x)) := by
  rw [describedRelation belief holds act ha hb,describedJudgement ha,describedJudgement hb]
  apply (relationExtension Z red (holds r) a b).trans
  exact exists_congr fun d => and_congr Iff.rfl (by
    rw [describedJudgement ha,describedJudgement hb])

theorem manyPlaces (n : Nat) (F G : (Fin n → A) → Prop)
    (first : ∀ t, F t) (rule : ∀ t, F t → G t) : ∀ t, G t :=
  fun t => rule t (first t)

theorem twoPredicateLevels {E : Type} {sat : D → A → Prop} {next : E → D → Prop}
    (first : Reducible sat) (second : Reducible next) (n : Bundle A) :
    ∃ e, (∀ d, next e d ↔ n (sat d)) ∧
      ∀ G, n G ↔ ∃ d, sat d = G ∧ next e d := by
  obtain ⟨e,h⟩ := second (fun d => n (sat d))
  refine ⟨e,h,?_⟩
  intro G
  rw [← atPredicateLevel first (n := n) G]
  constructor
  · rintro ⟨d,s,t⟩
    exact ⟨d,funext fun x => propext (s x),(h d).mpr t⟩
  · rintro ⟨d,s,t⟩
    exact ⟨d,fun x => iff_of_eq (congrFun s x),(h d).mp t⟩

def classesAt (X : Type) : Nat → Type
  | 0 => X
  | n+1 => classesAt X n → Prop

section Levels
variable (L : Nat → Type) (eval : ∀ n, L (n+1) → L n → Prop)

def represents : (n : Nat) → L n → classesAt (L 0) n → Prop
  | 0 => fun x y => x = y
  | n+1 => fun d f => ∀ e g, represents n e g → (eval n d e ↔ f g)

theorem allFiniteLevels (red : ∀ n, Reducible (eval n)) (n : Nat) :
    (∀ f, ∃ d, represents L eval n d f) ∧
    (∀ d f g, represents L eval n d f → represents L eval n d g → f = g) := by
  induction n with
  | zero =>
    exact ⟨fun f => ⟨f,rfl⟩,fun _ _ _ hf hg => Eq.trans (Eq.symm hf) hg⟩
  | succ n prev =>
    constructor
    · intro f
      obtain ⟨d,hd⟩ := red n (fun e => ∃ g, represents L eval n e g ∧ f g)
      refine ⟨d,?_⟩
      rw [represents]
      intro e g rep
      apply (hd e).trans
      constructor
      · rintro ⟨h,r,t⟩
        rw [prev.2 e g h rep r]
        exact t
      · exact fun t => ⟨g,rep,t⟩
    · intro d f g a b
      rw [represents] at a b
      funext x
      obtain ⟨e,r⟩ := prev.1 x
      exact propext ((a e x r).symm.trans (b e x r))

theorem membershipAtLevel (red : ∀ n, Reducible (eval n)) (n : Nat)
    (d : L (n+1)) (f : classesAt (L 0) (n+1)) (rep : represents L eval (n+1) d f)
    (x : classesAt (L 0) n) :
    f x ↔ ∃ e, represents L eval n e x ∧ eval n d e := by
  rw [represents] at rep
  constructor
  · intro h
    obtain ⟨e,r⟩ := (allFiniteLevels L eval red n).1 x
    exact ⟨e,r,(rep e x r).mpr h⟩
  · rintro ⟨e,r,h⟩
    exact (rep e x r).mp h

end Levels

theorem unitAtPredicateLevel {sat : D → A → Prop} (red : Reducible sat)
    (F P : A → Prop) :
    says F P ↔ ClassPred sat (fun d => increment (nilNumber A) (sat d)) F ∧
      ∀ x, F x → P x := by
  rw [atPredicateLevel red (n := increment (nilNumber A)),← unitClass,descriptionIff]

theorem unitClassAtSecondLevel (L : Nat → Type) (eval : ∀ n, L (n+1) → L n → Prop)
    (red : ∀ n, Reducible (eval n)) :
    ∃ d, represents L eval 2 d (increment (nilNumber (L 0))) ∧
      ∀ F P : L 0 → Prop, says F P ↔ (∃ e, represents L eval 1 e F ∧ eval 1 d e) ∧
        ∀ x, F x → P x := by
  obtain ⟨d,rep⟩ := (allFiniteLevels L eval red 2).1 (increment (nilNumber (L 0)))
  refine ⟨d,rep,?_⟩
  intro F P
  rw [descriptionIff,unitClass]
  exact and_congr (membershipAtLevel L eval red 1 d _ rep F) Iff.rfl

theorem arithmeticInFunctions {sat : D → A → Prop} (red : Reducible sat) :
    peanoAt A ↔ ∀ n : Bundle A, InductiveNumber n → ∃ d, n (sat d) := by
  rw [arithmeticExactly]
  constructor
  · intro h n hn
    obtain ⟨F,f⟩ := h n hn
    obtain ⟨d,_,t⟩ := (atPredicateLevel red (n := n) F).mpr f
    exact ⟨d,t⟩
  · intro h n hn
    obtain ⟨d,t⟩ := h n hn
    exact ⟨sat d,t⟩

theorem variationOfDomain : peanoAt Nat ∧ ¬ peanoAt (Fin 9) := by
  exact ⟨(arithmeticExactly _).mpr (existenceNeeded differentWorlds.1),
    fun h => differentWorlds.2 (cancellation ((arithmeticExactly _).mp h))⟩

end Synthesis.Russell
