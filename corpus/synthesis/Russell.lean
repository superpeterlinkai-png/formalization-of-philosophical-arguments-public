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
  rw [descriptionIff]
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
  have truth : veridical belief holds s a r b ↔ holds r a b := ⟨And.right,And.intro act⟩
  apply truth.trans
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

-- Principia I, Introduction II pp. 50–56. Typed variable places in
-- matrices. Binders retain their own place under simultaneous substitution.
inductive Tier where
  | object
  | predicate (args : List Tier)

mutual
def rank : Tier → Nat
  | .object => 0
  | .predicate args => greatestOrder (domains args) + 1
def domains : List Tier → List Nat
  | [] => []
  | a::l => rank a :: domains l
end

theorem domainBound (args : List Tier) (t : Tier) (arg : t ∈ args) :
    rank t < rank (.predicate args) := by
  have member : rank t ∈ domains args := by
    induction args with
    | nil => cases arg
    | cons a l ih =>
      rw [domains, List.mem_cons]
      exact (List.mem_cons.mp arg).elim (fun h => .inl (congrArg rank h)) (fun h => .inr (ih h))
  rw [rank]
  exact ((ordersInside _ _).mp (Nat.lt_succ_self _)).2 _ member

theorem noSelfArgument (args : List Tier) : Tier.predicate args ∉ args :=
  fun h => Nat.lt_irrefl _ (domainBound args _ h)

def functionRank (free bound : List Tier) :=
  greatestOrder (domains bound ++ domains free) + 1

theorem quantifyingPredicate :
    let p := Tier.predicate [.object]
    functionRank [.object] [p] = 2 ∧ rank (.predicate [.object]) = 1 ∧
    rank (.predicate [.object]) < functionRank [.object] [p] := by
  have h := highestBound 1 [0] [0] (by simp) (by decide) (by simp)
  exact ⟨h.1,rfl,h.2⟩

inductive Slot : List Tier → Tier → Type where
  | here {t Γ} : Slot (t::Γ) t
  | past {t s Γ} : Slot Γ t → Slot (s::Γ) t

variable {V : Tier → Type} {Γ Δ : List Tier} {t s : Tier}

inductive Argument (V : Tier → Type) (Γ : List Tier) (t : Tier) where
  | var (i : Slot Γ t)
  | value (a : V t)

inductive TypedFormula (V : Tier → Type) : List Tier → Type where
  | atom {Γ} (l : List Tier) (f : Argument V Γ (.predicate l))
      (a : ∀ i : Fin l.length, Argument V Γ (l.get i)) : TypedFormula V Γ
  | neg {Γ} (m : TypedFormula V Γ) : TypedFormula V Γ
  | disj {Γ} (m n : TypedFormula V Γ) : TypedFormula V Γ
  | all {Γ} (s : Tier) (m : TypedFormula V (s::Γ)) : TypedFormula V Γ
  | some {Γ} (s : Tier) (m : TypedFormula V (s::Γ)) : TypedFormula V Γ

abbrev Change (V : Tier → Type) (Γ Δ : List Tier) :=
  ∀ {t}, Slot Γ t → Argument V Δ t
abbrev Env (V : Tier → Type) (Γ : List Tier) := ∀ t, Slot Γ t → V t

def skip (s : Tier) : Argument V Γ t → Argument V (s::Γ) t
  | .var i => .var (.past i)
  | .value a => .value a

def extendChange (σ : Change V Γ Δ) (s : Tier) : Change V (s::Γ) (s::Δ)
  | _, .here => .var .here
  | _, .past i => skip s (σ i)

def extendEnv (ρ : Env V Δ) (a : V s) : Env V (s::Δ)
  | _, .here => a
  | _, .past i => ρ _ i

def assign (ρ : Env V Γ) : Argument V Γ t → V t
  | .var i => ρ _ i
  | .value a => a

def replaceArg (σ : Change V Γ Δ) : Argument V Γ t → Argument V Δ t
  | .var i => σ i
  | .value a => .value a

def substTypedFormula : {Γ Δ : List Tier} → Change V Γ Δ → TypedFormula V Γ → TypedFormula V Δ
  | _, _, σ, .atom l f a => .atom l (replaceArg σ f) (fun i => replaceArg σ (a i))
  | _, _, σ, .neg m => .neg (substTypedFormula σ m)
  | _, _, σ, .disj m n => .disj (substTypedFormula σ m) (substTypedFormula σ n)
  | _, _, σ, .all k m => .all k (substTypedFormula (extendChange σ k) m)
  | _, _, σ, .some k m => .some k (substTypedFormula (extendChange σ k) m)

abbrev Appraisal (V : Tier → Type) :=
  ∀ l : List Tier, V (.predicate l) → (∀ i : Fin l.length, V (l.get i)) → Prop
variable (Z : Appraisal V)

def satisfied : {Γ : List Tier} → Env V Γ → TypedFormula V Γ → Prop
  | _, ρ, .atom l f a => Z l (assign ρ f) (fun i => assign ρ (a i))
  | _, ρ, .neg m => ¬satisfied ρ m
  | _, ρ, .disj m n => satisfied ρ m ∨ satisfied ρ n
  | _, ρ, .all k m => ∀ a : V k, satisfied (extendEnv ρ a) m
  | _, ρ, .some k m => ∃ a : V k, satisfied (extendEnv ρ a) m

def substituteEnv (σ : Change V Γ Δ) (ρ : Env V Δ) : Env V Γ :=
  fun _ i => assign ρ (σ i)

theorem argumentMeaning (σ : Change V Γ Δ) (ρ : Env V Δ) (x : Argument V Γ t) :
    assign ρ (replaceArg σ x) = assign (substituteEnv σ ρ) x := by cases x <;> rfl

theorem avoidCapture (σ : Change V Γ Δ) (ρ : Env V Δ) (a : V s) :
    substituteEnv (extendChange σ s) (extendEnv ρ a) =
      extendEnv (substituteEnv σ ρ) a := by
  funext t i
  cases i with
  | here => rfl
  | past j =>
    change assign (extendEnv ρ a) (skip s (σ j)) = assign ρ (σ j)
    cases σ j <;> rfl

theorem substitutionLaw (m : TypedFormula V Γ) (σ : Change V Γ Δ) (ρ : Env V Δ) :
    satisfied Z ρ (substTypedFormula σ m) ↔ satisfied Z (substituteEnv σ ρ) m := by
  induction m generalizing Δ with
  | atom l f a =>
    simp only [substTypedFormula,satisfied,argumentMeaning]
  | neg m ih => simp only [substTypedFormula,satisfied,ih]
  | disj m n p q => simp only [substTypedFormula,satisfied,p,q]
  | all k m ih => simp only [substTypedFormula,satisfied,ih,avoidCapture]
  | some k m ih => simp only [substTypedFormula,satisfied,ih,avoidCapture]

def predSlot := Tier.predicate [.object]

def unaryArgs (u : Tier → Type) (a : u .object) :
    ∀ i : Fin [Tier.object].length, u ([Tier.object].get i)
  | ⟨0,_⟩ => a
  | ⟨n+1,h⟩ => nomatch Nat.not_lt_zero n (Nat.lt_of_succ_lt_succ h)

def unaryVal (d : V predSlot) (a : V .object) := Z [.object] d (unaryArgs V a)

def instanceAt (d : Argument V Γ predSlot) (x : Argument V Γ .object) : TypedFormula V Γ :=
  .atom [.object] d (unaryArgs (Argument V Γ) x)

theorem unaryMeaning (d : Argument V Γ predSlot) (x : Argument V Γ .object) (ρ : Env V Γ) :
    satisfied Z ρ (instanceAt d x) ↔ unaryVal Z (assign ρ d) (assign ρ x) := by
  simp only [instanceAt, satisfied, unaryVal]
  have eq : (fun i : Fin [Tier.object].length => assign ρ (unaryArgs (Argument V Γ) x i)) =
      unaryArgs V (assign ρ x) := by
    funext i
    obtain ⟨i,h⟩ := i
    cases i with
    | zero => rfl
    | succ n => cases Nat.not_lt_zero n (Nat.lt_of_succ_lt_succ h)
  rw [eq]

def eqSentence (V : Tier → Type) : TypedFormula V [.object,.object] :=
  .all predSlot (.disj
    (.neg (instanceAt (.var .here) (.var (.past .here))))
    (instanceAt (.var .here) (.var (.past (.past .here)))))

theorem identitySentence (red : Reducible (unaryVal Z)) (ρ : Env V [.object,.object]) :
    satisfied Z ρ (eqSentence V) ↔ ρ _ .here = ρ _ (.past .here) := by
  rw [← predicateIdentity red]
  change (∀ a : V predSlot, ¬satisfied Z (extendEnv ρ a) (instanceAt (.var .here) (.var (.past .here))) ∨
    satisfied Z (extendEnv ρ a) (instanceAt (.var .here) (.var (.past (.past .here))))) ↔ _
  simp only [unaryMeaning, assign, extendEnv, Classical.or_iff_not_imp_left]
  simp

theorem substitutedIdentity (red : Reducible (unaryVal Z))
    (σ : Change V [.object,.object] Δ) (ρ : Env V Δ) :
    satisfied Z ρ (substTypedFormula σ (eqSentence V)) ↔
      assign ρ (σ .here) = assign ρ (σ (.past .here)) :=
  (substitutionLaw Z _ _ _).trans (identitySentence Z red _)


def twoNames (x y : V .object) : Change V [.object,.object] []
  | _,.here => .value x
  | _,.past .here => .value y

theorem nameAndDescription (red : Reducible (unaryVal Z))
    (ρ : Env V []) (F : V .object → Prop) (a : V .object) :
    says F (fun x => x = a) ↔
    F a ∧ ∀ x, F x → satisfied Z ρ (substTypedFormula (twoNames x a) (eqSentence V)) := by
  rw [authorIdentity]
  exact and_congr Iff.rfl (forall_congr' fun x => imp_congr_right fun _ =>
    (substitutedIdentity Z red (twoNames x a) ρ).symm)

theorem variationOfDomain : peanoAt Nat ∧ ¬ peanoAt (Fin 9) := by
  exact ⟨(arithmeticExactly _).mpr (existenceNeeded differentWorlds.1),
    fun h => differentWorlds.2 (cancellation ((arithmeticExactly _).mp h))⟩

variable {Ξ sctx : List Tier}

structure Abstraction (V : Tier → Type) (args fixed : List Tier) where
  body : TypedFormula V (args ++ fixed)

def together : {Γ : List Tier} → Change V Γ Δ → Change V Ξ Δ → Change V (Γ ++ Ξ) Δ
  | [], _, τ, _, i => τ i
  | _::_, σ, _, _, .here => σ .here
  | _::_, σ, τ, _, .past i => together (fun j => σ (.past j)) τ i

def joinValues : {Γ : List Tier} → Env V Γ → Env V Ξ → Env V (Γ ++ Ξ)
  | [], _, ν, _, i => ν _ i
  | _::_, μ, _, _, .here => μ _ .here
  | _::_, μ, ν, _, .past i => joinValues (fun _ j => μ _ (.past j)) ν _ i

theorem valuesInOrder (σ : Change V Γ Δ) (τ : Change V Ξ Δ) (ρ : Env V Δ) :
    substituteEnv (together σ τ) ρ =
      joinValues (substituteEnv σ ρ) (substituteEnv τ ρ) := by
  induction Γ with
  | nil => rfl
  | cons s g ih =>
    funext t i
    cases i with
    | here => rfl
    | past k => exact congrFun (congrFun (ih (fun j => σ (.past j))) t) k

def insertBody (f : Abstraction V Γ Ξ) (σ : Change V Γ Δ) (τ : Change V Ξ Δ) :=
  substTypedFormula (together σ τ) f.body

theorem applicationOfBody (f : Abstraction V Γ Ξ) (σ : Change V Γ Δ) (τ : Change V Ξ Δ)
    (ρ : Env V Δ) :
    satisfied Z ρ (insertBody f σ τ) ↔
    satisfied Z (joinValues (substituteEnv σ ρ) (substituteEnv τ ρ)) f.body := by
  rw [insertBody,substitutionLaw,valuesInOrder]

theorem bodyInScope (f : Abstraction V Γ Ξ) (σ : Change V Γ Δ) (τ : Change V Ξ Δ)
    (θ : Change V Δ sctx) (ρ : Env V sctx) :
    satisfied Z ρ (substTypedFormula θ (insertBody f σ τ)) ↔
      satisfied Z ρ (insertBody f (fun i => replaceArg θ (σ i))
        (fun i => replaceArg θ (τ i))) := by
  rw [substitutionLaw,applicationOfBody,applicationOfBody]
  have comp : ∀ {g} (u : Change V g Δ), substituteEnv u (substituteEnv θ ρ) = substituteEnv (fun i => replaceArg θ (u i)) ρ := by
    intro g u
    funext a i
    exact (argumentMeaning θ ρ (u i)).symm
  rw [comp σ,comp τ]

def oneArg (x : Argument V Δ .object) : Change V [.object] Δ
  | _,.here => x

def keepPositions : Change V Γ Γ := fun i => .var i

def atObject (f : Abstraction V [.object] Γ) (x : Argument V Γ .object) :=
  insertBody f (oneArg x) keepPositions

theorem bodyAtObject (f : Abstraction V [.object] Γ) (x : Argument V Γ .object) (ρ : Env V Γ) :
    satisfied Z ρ (atObject f x) ↔ satisfied Z (extendEnv ρ (assign ρ x)) f.body := by
  rw [atObject,applicationOfBody]
  have eq : joinValues (substituteEnv (oneArg x) ρ) (substituteEnv keepPositions ρ) =
      extendEnv ρ (assign ρ x) := by
    funext t i
    cases i <;> rfl
  rw [eq]

def allRequired (g : V (.predicate [predSlot])) : Abstraction V [.object] [] :=
  ⟨.all predSlot (.disj
    (.neg (.atom [predSlot] (.value g) (fun i => by
      obtain ⟨i,h⟩ := i
      cases i with
      | zero => exact .var .here
      | succ i => exact nomatch Nat.not_lt_zero i (Nat.lt_of_succ_lt_succ h))))
    (instanceAt (.var .here) (.var (.past .here))))⟩

def required (g : V (.predicate [predSlot])) (d : V predSlot) :=
  Z [predSlot] g (fun i => by
    obtain ⟨i,h⟩ := i
    cases i with
    | zero => exact d
    | succ i => exact nomatch Nat.not_lt_zero i (Nat.lt_of_succ_lt_succ h))

theorem qualitiesOfAGeneral (g : V (.predicate [predSlot])) (x : V .object) (ρ : Env V []) :
    satisfied Z ρ (atObject (allRequired g) (.value x)) ↔
      ∀ d, required Z g d → unaryVal Z d x := by
  rw [bodyAtObject]
  apply forall_congr'
  intro d
  rw [satisfied, satisfied, unaryMeaning]
  have e : satisfied Z (extendEnv (extendEnv ρ x) d)
      (.atom [predSlot] (.value g) (fun i => by
        obtain ⟨i,h⟩ := i
        cases i with
        | zero => exact .var .here
        | succ i => exact nomatch Nat.not_lt_zero i (Nat.lt_of_succ_lt_succ h))) ↔
      required Z g d := by
    rw [satisfied,required]
    apply iff_of_eq
    apply congrArg (Z [predSlot] g)
    funext i
    obtain ⟨i,h⟩ := i
    cases i with
    | zero => rfl
    | succ i => cases Nat.not_lt_zero i (Nat.lt_of_succ_lt_succ h)
  change (¬ _ ∨ unaryVal Z d x) ↔ _
  rw [Classical.or_iff_not_imp_left]
  exact imp_congr ((Classical.not_not).trans e) Iff.rfl

theorem onePredicateForAll (red : Reducible (unaryVal Z))
    (g : V (.predicate [predSlot])) (ρ : Env V []) :
    ∃ d, ∀ x, satisfied Z ρ (instanceAt (.value d) (.value x)) ↔
      satisfied Z ρ (atObject (allRequired g) (.value x)) := by
  obtain ⟨d,h⟩ := red (fun x => ∀ p, required Z g p → unaryVal Z p x)
  exact ⟨d,fun x => (unaryMeaning Z _ _ ρ).trans
    ((h x).trans (qualitiesOfAGeneral Z g x ρ).symm)⟩

def binaryValue (f : Abstraction V [.object,.object] []) (ρ : Env V []) (x y : V .object) :=
  satisfied Z (extendEnv (extendEnv ρ y) x) f.body

theorem pairInOrder (f : Abstraction V [.object,.object] []) (x y : V .object) (ρ : Env V []) :
    satisfied Z ρ (insertBody f (twoNames x y) keepPositions) ↔ binaryValue Z f ρ x y := by
  rw [applicationOfBody]
  have e : joinValues (substituteEnv (twoNames x y) ρ) (substituteEnv keepPositions ρ) =
      extendEnv (extendEnv ρ y) x := by
    funext t i
    cases i with
    | here => rfl
    | past i => cases i <;> rfl
  exact iff_of_eq (congrArg (fun μ => satisfied Z μ f.body) e)

theorem relationOfBody {D : Type} (eval : D → V .object → V .object → Prop)
    (red : ∀ H, ∃ d, representsRel eval H d)
    (f : Abstraction V [.object,.object] []) (x y : V .object) (ρ : Env V []) :
    satisfied Z ρ (insertBody f (twoNames x y) keepPositions) ↔
      ∃ d, representsRel eval (binaryValue Z f ρ) d ∧ eval d x y :=
  (pairInOrder Z f x y ρ).trans (relationExtension eval red _ x y)

theorem judgementWithReplacement (red : Reducible (unaryVal Z))
    (g : V (.predicate [predSlot])) (ρ : Env V []) (P : V predSlot → Prop)
    (unchanged : ∀ d e, (∀ x, unaryVal Z d x ↔ unaryVal Z e x) → (P d ↔ P e)) :
    ∃ d, (∀ x, unaryVal Z d x ↔ satisfied Z ρ (atObject (allRequired g) (.value x))) ∧
      (ClassPred (unaryVal Z) P (fun x => satisfied Z ρ (atObject (allRequired g) (.value x))) ↔ P d) := by
  obtain ⟨d,h⟩ := onePredicateForAll Z red g ρ
  have e : ∀ x, unaryVal Z d x ↔ satisfied Z ρ (atObject (allRequired g) (.value x)) :=
    fun x => (unaryMeaning Z (.value d) (.value x) ρ).symm.trans (h x)
  refine ⟨d,e,?_⟩
  rw [← (funext fun x => propext (e x))]
  exact (derivedExtension (unaryVal Z) P).mp unchanged d

-- Intro II, pp.55–56. Orders on a finite list of variable occurrences.
theorem ordersOfBoth (l v : List Nat) :
    greatestOrder (l ++ v) = max (greatestOrder l) (greatestOrder v) := by
  induction l with
  | nil => simp [greatestOrder]
  | cons k t ih => simp [greatestOrder,ih,Nat.max_assoc]

theorem predicativeTest (args hidden : List Tier) :
    functionRank args hidden = rank (.predicate args) ↔
      ∀ i ∈ domains hidden, i ≤ greatestOrder (domains args) := by
  rw [functionRank,rank,ordersOfBoth]
  have a := ordersInside (domains hidden) (greatestOrder (domains args)+1)
  simp only [Nat.succ_lt_succ_iff,Nat.lt_succ_iff,Nat.zero_le,true_and] at a
  rw [←a,Nat.add_right_cancel_iff]
  exact ⟨fun h => h ▸ Nat.le_max_left _ _,Nat.max_eq_right⟩

theorem bindingTheHighest (args hidden : List Tier) (p : Tier)
    (top : ∀ i ∈ domains hidden ++ domains args, i ≤ rank p)
    (higher : greatestOrder (domains args) < rank p) :
    functionRank (p::args) hidden = rank (.predicate (p::args)) ∧
    functionRank args (p::hidden) = functionRank (p::args) hidden ∧
    rank (.predicate args) < functionRank args (p::hidden) := by
  have bound := (ordersInside (domains args) (rank p)).mp higher
  have h := highestBound (rank p) _ _ top bound.1 bound.2
  have eq : functionRank args (p::hidden) = rank p + 1 := by
    rw [functionRank,domains,List.cons_append]
    exact h.1
  have pred := (predicativeTest (p::args) hidden).mpr (fun i hi => by
    rw [domains,greatestOrder]
    exact Nat.le_trans (top i (List.mem_append_of_mem_left _ hi)) (Nat.le_max_left _ _))
  refine ⟨pred,?_,?_⟩
  · rw [pred,eq,rank,domains,greatestOrder,Nat.max_eq_left (Nat.le_of_lt higher)]
  · rw [eq,rank]
    exact Nat.succ_lt_succ higher

def successiveTier : Nat → Tier
  | 0 => .object
  | n+1 => .predicate [successiveTier n]

theorem finiteOrders (n : Nat) :
    rank (successiveTier n) = n ∧ successiveTier n ≠ successiveTier (n+1) := by
  have ranks : ∀ i, rank (successiveTier i) = i := by
    intro i
    induction i with
    | zero => rfl
    | succ i h => rw [successiveTier,rank,domains,domains,greatestOrder,greatestOrder,Nat.max_zero,h]
  exact ⟨ranks n,fun h => noSelfArgument [successiveTier n]
    (List.mem_cons.mpr (.inl (show successiveTier (n+1) = successiveTier n from h.symm)))⟩

-- Intro III, pp.76–78. A sufficient grammatical class of extensional contexts.
inductive ByValues (sat : D → A → Prop) : (D → Prop) → Prop
  | point (a : A) : ByValues sat (fun d => sat d a)
  | independent (p : Prop) : ByValues sat (fun _ => p)
  | neg {P} : ByValues sat P → ByValues sat (fun d => ¬ P d)
  | imp {P Q} : ByValues sat P → ByValues sat Q → ByValues sat (fun d => P d → Q d)
  | all {X : Type} {P : X → D → Prop} :
      (∀ x, ByValues sat (P x)) → ByValues sat (fun d => ∀ x, P x d)

theorem preservedInContext {sat : D → A → Prop} {P : D → Prop} (built : ByValues sat P) :
    ∀ u v, (∀ x, sat u x ↔ sat v x) → (P u ↔ P v) := by
  intro u v same
  induction built with
  | point a => exact same a
  | independent => exact Iff.rfl
  | neg _ h => exact not_congr h
  | imp _ _ h k => exact imp_congr h k
  | all _ h => exact forall_congr' h

theorem mortalityContext (sat : D → A → Prop) (mortal : A → Prop) :
    ByValues sat (fun d => ∀ x, sat d x → mortal x) :=
  ByValues.all (P := fun x d => sat d x → mortal x)
    fun x => .imp (.point x) (.independent _)

theorem mortalityWithReplacement (sat : D → A → Prop) (mortal : A → Prop) (d : D) :
    ClassPred sat (fun u => ∀ x, sat u x → mortal x) (sat d) ↔ ∀ x, sat d x → mortal x :=
  (derivedExtension sat _).mp (preservedInContext (mortalityContext sat mortal)) d

theorem beliefNotByValues (sat : D → A → Prop) (u v : D) (B : D → Prop)
    (agree : ∀ x, sat u x ↔ sat v x) (believes : B u) (notThought : ¬B v) :
    ¬ByValues sat B :=
  fun h => notThought (((derivedExtension sat B).mp (preservedInContext h) v).mp ⟨u,agree,believes⟩)

theorem replacingARequiredPredicate (red : Reducible (unaryVal Z))
    (g : V (.predicate [predSlot])) (ρ : Env V []) (P : V predSlot → Prop)
    (built : ByValues (unaryVal Z) P) :
    ∃ d, (∀ x, unaryVal Z d x ↔ ∀ p, required Z g p → unaryVal Z p x) ∧
      (ClassPred (unaryVal Z) P (fun x => satisfied Z ρ (atObject (allRequired g) (.value x))) ↔ P d) := by
  obtain ⟨d,h,k⟩ := judgementWithReplacement Z red g ρ P (preservedInContext built)
  exact ⟨d,fun x => (h x).trans (qualitiesOfAGeneral Z g x ρ),k⟩

-- *21 and *31. Swap both places, including their types.
variable {B C : Type}

def otherWay (R : A → B → Prop) (y : B) (x : A) := R x y
def beforeSome (R : A → B → Prop) (x : A) := ∃ y, R x y
def afterSome (R : A → B → Prop) (y : B) := ∃ x, R x y
def swapPlaces : Change V [s,t] [t,s]
  | _,.here => .var (.past .here)
  | _,.past .here => .var .here

def transposeBody (f : Abstraction V [s,t] []) : Abstraction V [t,s] [] :=
  ⟨insertBody f swapPlaces (fun i => nomatch i)⟩
def onTwo (f : Abstraction V [s,t] []) (ρ : Env V []) (x : V s) (y : V t) :=
  satisfied Z (extendEnv (extendEnv ρ y) x) f.body

theorem transposing (f : Abstraction V [s,t] []) (ρ : Env V []) :
    onTwo Z (transposeBody f) ρ = otherWay (onTwo Z f ρ) := by
  funext y x
  apply propext
  unfold onTwo transposeBody otherWay
  dsimp only
  rw [applicationOfBody]
  apply iff_of_eq
  congr 1
  funext k i
  cases i with
  | here => rfl
  | past j =>
    cases j with
    | here => rfl
    | past q => cases q

theorem converseTwice (f : Abstraction V [s,t] []) (ρ : Env V []) :
    onTwo Z (transposeBody (transposeBody f)) ρ = onTwo Z f ρ := by
  rw [transposing,transposing]
  rfl

theorem converseOfRepresented (eval : D → V .object → V .object → Prop)
    (red : ∀ H, ∃ d, representsRel eval H d)
    (f : Abstraction V [.object,.object] []) (ρ : Env V []) (x y : V .object) :
    onTwo Z (transposeBody f) ρ y x ↔
      ∃ d, representsRel eval (binaryValue Z f ρ) d ∧ eval d x y := by
  rw [transposing]
  exact relationExtension eval red (binaryValue Z f ρ) x y

theorem twoDomains (R : A → B → Prop) :
    beforeSome (otherWay R) = afterSome R ∧ afterSome (otherWay R) = beforeSome R :=
  ⟨rfl,rfl⟩

theorem domainsAfterExchange (f : Abstraction V [s,t] []) (ρ : Env V []) :
    beforeSome (onTwo Z (transposeBody f) ρ) = afterSome (onTwo Z f ρ) ∧
    afterSome (onTwo Z (transposeBody f) ρ) = beforeSome (onTwo Z f ρ) := by
  rw [transposing]; exact twoDomains _

def inField (R : A → A → Prop) (x : A) := beforeSome R x ∨ afterSome R x

theorem fieldAfterExchange (f : Abstraction V [s,s] []) (ρ : Env V []) :
    inField (onTwo Z (transposeBody f) ρ) = inField (onTwo Z f ρ) := by
  obtain ⟨a,b⟩ := domainsAfterExchange Z f ρ
  funext x
  apply propext
  rw [inField,inField,a,b,or_comm]

-- *30, *32–34. The argument occurs in the second place.
def via (R : A → B → Prop) (S : B → C → Prop) (x : A) (z : C) :=
  ∃ y, R x y ∧ S y z
def returnsOnly (R : A → B → Prop) :=
  ∀ x z, via R (otherWay R) x z → x = z

theorem converseProduct (R : A → B → Prop) (S : B → C → Prop) :
    otherWay (via R S) = via (otherWay S) (otherWay R) :=
  funext fun _ => funext fun _ => propext (exists_congr fun _ => and_comm)

theorem referents (R : A → B → Prop) :
    returnsOnly R ↔ ∀ y, afterSome R y → denotes (fun x => R x y) := by
  constructor
  · intro k y h
    exact (denotesIff _).mpr ⟨h,fun x z f g => k x z ⟨y,f,g⟩⟩
  · rintro h x z ⟨y,f,g⟩
    exact ((denotesIff _).mp (h y ⟨x,f⟩)).2 x z f g

theorem descriptiveValue (R : A → B → Prop) (left : returnsOnly R)
    (y : B) (P : A → Prop) :
    says (fun x => R x y) P ↔ afterSome R y ∧ ∀ x, R x y → P x := by
  rw [descriptionIff]
  exact and_congr ⟨fun h => ((denotesIff _).mp h).1,(referents R).mp left y⟩ Iff.rfl

theorem rangeOfTheValue (R : A → B → Prop) (left : returnsOnly R) (x : A) :
    beforeSome R x ↔ ∃ y, says (fun z => R z y) (fun z => z = x) := by
  constructor
  · rintro ⟨y,h⟩
    exact ⟨y,(descriptiveValue _ left _ _).mpr ⟨⟨x,h⟩,fun z g => left z x ⟨y,g,h⟩⟩⟩
  · rintro ⟨y,k⟩
    obtain ⟨⟨z,h⟩,p⟩ := (descriptiveValue R left y _).mp k
    exact ⟨y,p z h ▸ h⟩

theorem oneToOneByClasses (R : A → B → Prop) :
    returnsOnly R ∧ returnsOnly (otherWay R) ↔
    (∀ y, afterSome R y → numberExtension (fun x => R x y) = increment (nilNumber A)) ∧
    (∀ x, beforeSome R x → numberExtension (R x) = increment (nilNumber B)) := by
  rw [referents,referents,(twoDomains R).2]
  exact and_congr (forall_congr' fun _ => imp_congr_right fun _ => exactlyOne _)
    (forall_congr' fun _ => imp_congr_right fun _ => exactlyOne _)

def pairsOnly (R : A → A → Prop) (F G : A → Prop) :=
  beforeSome R = F ∧ afterSome R = G ∧ returnsOnly R ∧ returnsOnly (otherWay R)

theorem pairingWithItsDomains (F G : A → Prop) :
    (∃ R, pairsOnly R F G) ↔ Equinumerous F G := by
  constructor
  · rintro ⟨R,a,b,k,l⟩
    subst F; subst G
    refine ⟨{ relates := fun i j => R i.val j.val
              hasRight := ?_
              hasLeft := ?_
              uniqueRight := fun {x y z} h g => subEquality (l _ _ ⟨x.val,h,g⟩)
              uniqueLeft := fun {x y z} h g => subEquality (k _ _ ⟨z.val,h,g⟩) }⟩
    · rintro ⟨x,y,h⟩
      exact ⟨⟨y,x,h⟩,h⟩
    · rintro ⟨y,x,h⟩
      exact ⟨⟨x,y,h⟩,h⟩
  · rintro ⟨m⟩
    let R := fun x y => ∃ f : F x, ∃ g : G y, m.relates ⟨x,f⟩ ⟨y,g⟩
    refine ⟨R,?_,?_,?_,?_⟩
    · funext x
      apply propext
      refine ⟨fun ⟨_,h,_,_⟩ => h,fun h => ?_⟩
      obtain ⟨y,r⟩ := m.hasRight ⟨x,h⟩
      exact ⟨y,h,y.property,r⟩
    · funext y
      apply propext
      refine ⟨fun ⟨_,_,h,_⟩ => h,fun h => ?_⟩
      obtain ⟨x,r⟩ := m.hasLeft ⟨y,h⟩
      exact ⟨x,x.property,h,r⟩
    · rintro x z ⟨y,⟨_,_,h⟩,_,_,g⟩
      exact congrArg Subtype.val (m.uniqueLeft h g)
    · rintro x z ⟨y,⟨_,_,h⟩,_,_,g⟩
      exact congrArg Subtype.val (m.uniqueRight h g)

theorem sameNumberByDomains (F G : A → Prop) :
    numberExtension F = numberExtension G ↔ ∃ R, pairsOnly R F G :=
  (bySimilarity G F).symm.trans (pairingWithItsDomains F G).symm

theorem returnsInTheSeries (H : Arithmetic A) :
    returnsOnly H.adjacency ∧ returnsOnly (otherWay H.adjacency) := by
  constructor
  · rintro x z ⟨_,h,k⟩
    exact subEquality (H.cancel _ _ x.property z.property (h.trans (Eq.symm k)))
  · rintro x z ⟨_,h,k⟩
    exact subEquality ((Eq.symm h).trans k)

theorem domainOfNext (H : Arithmetic A) (y : Subtype H.numbers) :
    beforeSome H.adjacency y ∧ (afterSome H.adjacency y ↔ y.val ≠ H.first) := by
  refine ⟨⟨⟨_,H.closed y y.property⟩,rfl⟩,?_,?_⟩
  · rintro ⟨x,h⟩ k
    exact H.firstMissed _ x.property (h.trans k)
  · intro ne
    obtain ⟨i,hi,_⟩ := allPositions H y
    cases i with
    | zero => exact False.elim (ne hi.symm)
    | succ i => exact ⟨⟨_,H.termNumber i⟩,hi⟩

theorem predecessorValue (H : Arithmetic A) (y : Subtype H.numbers)
    (P : Subtype H.numbers → Prop) :
    says (fun x => H.adjacency x y) P ↔
    y.val ≠ H.first ∧ ∀ x, H.adjacency x y → P x := by
  rw [descriptiveValue H.adjacency (returnsInTheSeries H).1,(domainOfNext H y).2]

theorem comparingTheSeries (H : Arithmetic A) :
    numberExtension (fun _ : Subtype H.numbers => True) =
    numberExtension (fun y : Subtype H.numbers => y.val ≠ H.first) := by
  apply (sameNumberByDomains _ _).mpr
  refine ⟨H.adjacency,?_,?_,returnsInTheSeries H⟩
  · exact funext fun y => propext (iff_true_intro (domainOfNext H y).1)
  · exact funext fun y => propext (domainOfNext H y).2

theorem inductiveNumbersExceptZero (h : infinityAt A) :
    numberExtension (fun _ : Subtype (@InductiveNumber A) => True) =
    numberExtension (fun y : Subtype (@InductiveNumber A) => y.val ≠ nilNumber A) := by
  obtain ⟨H,d,z,_⟩ := (arithmeticExactly A).mpr h
  have x := comparingTheSeries H
  rw [d,z] at x
  exact x

-- *34·2 applied to the return journey. The two middle terms must coincide.
theorem returnThroughProduct (R : A → B → Prop) (S : B → C → Prop)
    (first : returnsOnly R) (second : returnsOnly S) : returnsOnly (via R S) := by
  rintro x z ⟨w,⟨i,h,k⟩,back⟩
  rw [converseProduct] at back
  obtain ⟨j,p,q⟩ := back
  have ij := second i j ⟨w,k,p⟩
  subst j
  exact first x z ⟨i,h,q⟩

def imageOf (R : A → A → Prop) (P : A → Prop) (y : A) := ∃ x, P x ∧ R x y

theorem pairingTheImage (R S : A → A → Prop) (D P : A → Prop)
    (pair : pairsOnly R D P) (defined : ∀ y, P y → beforeSome S y)
    (one : returnsOnly S ∧ returnsOnly (otherWay S)) :
    pairsOnly (via R S) D (imageOf S P) := by
  obtain ⟨rfl,rfl,left,right⟩ := pair
  refine ⟨?_,?_,returnThroughProduct R S left one.1,?_⟩
  · funext x
    apply propext
    refine ⟨fun ⟨_,y,h,_⟩ => ⟨y,h⟩,?_⟩
    rintro ⟨y,h⟩
    obtain ⟨z,k⟩ := defined y ⟨x,h⟩
    exact ⟨z,y,h,k⟩
  · funext z
    apply propext
    exact ⟨fun ⟨x,y,h,k⟩ => ⟨y,⟨x,h⟩,k⟩,fun ⟨y,⟨x,h⟩,k⟩ => ⟨x,y,h,k⟩⟩
  · rw [converseProduct]
    exact returnThroughProduct _ _ one.2 right

def properPart (P D : A → Prop) :=
  (∀ x, P x → D x) ∧ ∃ x, D x ∧ ¬ P x

theorem reflectThePart (R : A → A → Prop) (D P : A → Prop)
    (defined : ∀ x, D x → beforeSome R x) (back : returnsOnly R)
    (small : properPart P D) : properPart (imageOf R P) (imageOf R D) := by
  obtain ⟨included,x,h,missed⟩ := small
  obtain ⟨y,k⟩ := defined x h
  refine ⟨fun _ ⟨t,p,r⟩ => ⟨t,included t p,r⟩,y,⟨x,h,k⟩,?_⟩
  rintro ⟨z,m,n⟩
  exact missed ((back z x ⟨y,n,k⟩) ▸ m)

-- *91. Identity on the field is identity on A here since every term has an image.
def relPower (R : A → A → Prop) : Nat → A → A → Prop
  | 0 => Eq
  | n+1 => via (relPower R n) R

def layer (R : A → A → Prop) : Nat → A → Prop
  | 0 => fun _ => True
  | n+1 => imageOf R (layer R n)

theorem powerPairs (R : A → A → Prop)
    (all : ∀ x, beforeSome R x) (one : returnsOnly R ∧ returnsOnly (otherWay R))
    (n : Nat) : pairsOnly (relPower R n) (fun _ => True) (layer R n) := by
  induction n with
  | zero =>
    exact ⟨funext fun x => propext (iff_true_intro ⟨x,rfl⟩),
      funext fun x => propext (iff_true_intro ⟨x,rfl⟩),
      fun _ _ ⟨_,h,k⟩ => h.trans (Eq.symm k),fun _ _ ⟨_,h,k⟩ => (Eq.symm h).trans k⟩
  | succ n ih =>
    exact pairingTheImage _ _ _ _ ih (fun x _ => all x) one

theorem numberOfEachPart (R : A → A → Prop)
    (all : ∀ x, beforeSome R x) (one : returnsOnly R ∧ returnsOnly (otherWay R))
    (n : Nat) : numberExtension (fun _ : A => True) = numberExtension (layer R n) :=
  (sameNumberByDomains _ _).mpr ⟨_,powerPairs R all one n⟩

theorem properAtEachStep (R : A → A → Prop)
    (all : ∀ x, beforeSome R x) (back : returnsOnly R)
    (missed : ∃ y, ¬afterSome R y)
    (n : Nat) : properPart (layer R (n+1)) (layer R n) := by
  induction n with
  | zero =>
    obtain ⟨y,h⟩ := missed
    exact ⟨fun _ _ => trivial,y,trivial,fun ⟨x,_,k⟩ => h ⟨x,k⟩⟩
  | succ n ih => exact reflectThePart R _ _ (fun x _ => all x) back ih

theorem noPartIsInductive (R : A → A → Prop)
    (all : ∀ x, beforeSome R x) (one : returnsOnly R ∧ returnsOnly (otherWay R))
    (missed : ∃ y, ¬afterSome R y) (n : Nat) :
    ¬ InductiveNumber (numberExtension (layer R n)) := by
  intro h
  obtain ⟨incl,y,old,excluded⟩ := properAtEachStep R all one.1 missed n
  have equal := (numberOfEachPart R all one (n+1)).symm.trans (numberOfEachPart R all one n)
  have same := (bySimilarity (layer R n) _).mpr equal
  have full := (bySimilarity (layer R n) _).mpr rfl
  exact excluded ((inductiveRigid h).2 _ _ same full incl y old)

theorem tailsOfTheSeries (H : Arithmetic A) (n : Nat) :
    layer H.adjacency n = (fun y => ∃ k, H.term (k+n) = y.val) := by
  induction n with
  | zero =>
    funext y
    exact propext (iff_true_intro ((allPositions H y).elim fun i h => ⟨i,h.1⟩)).symm
  | succ n ih =>
    rw [layer,ih]
    funext y
    apply propext
    constructor
    · rintro ⟨x,⟨k,h⟩,next⟩
      exact ⟨k,(congrArg H.succ h).trans next⟩
    · rintro ⟨k,h⟩
      exact ⟨⟨_,H.termNumber (k+n)⟩,⟨k,rfl⟩,h⟩

theorem numberOfEveryTail (H : Arithmetic A) (n : Nat) :
    numberExtension (fun _ : Subtype H.numbers => True) =
    numberExtension (fun y : Subtype H.numbers => ∃ k, H.term (k+n) = y.val) := by
  rw [← tailsOfTheSeries]
  exact numberOfEachPart _ (fun y => (domainOfNext H y).1) (returnsInTheSeries H) n

-- Introduction, pp.79–80. Doubling on the positions of a progression.
def doubling (H : Arithmetic A) (x y : Subtype H.numbers) :=
  ∃ i, H.term i = x.val ∧ H.term (2*i) = y.val

theorem doublingPairs (H : Arithmetic A) :
    (∀ x, beforeSome (doubling H) x) ∧
      returnsOnly (doubling H) ∧ returnsOnly (otherWay (doubling H)) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨i,h,_⟩ := allPositions H x
    exact ⟨⟨_,H.termNumber (2*i)⟩,i,h,rfl⟩
  · rintro x z ⟨_,⟨i,h,g⟩,j,k,m⟩
    have ij : i = j := by have t := H.termInj (g.trans m.symm); omega
    subst j
    exact subEquality (h.symm.trans k)
  · rintro x z ⟨_,⟨i,h,g⟩,j,k,m⟩
    have ij := H.termInj (h.trans k.symm)
    subst j
    exact subEquality (g.symm.trans m)

theorem successiveMultiples (H : Arithmetic A) (n : Nat) :
    layer (doubling H) n = (fun y => ∃ k, H.term (2^n*k) = y.val) := by
  induction n with
  | zero =>
    funext y
    apply propext
    simp only [Nat.pow_zero,Nat.one_mul]
    obtain ⟨i,h,_⟩ := allPositions H y
    exact iff_true_intro ⟨i,h⟩ |>.symm
  | succ n ih =>
    rw [layer,ih]
    funext y
    apply propext
    have next (k : Nat) : 2^(n+1)*k = 2*(2^n*k) := by
      rw [Nat.pow_succ,Nat.mul_comm (2^n) 2,Nat.mul_assoc]
    constructor
    · rintro ⟨x,⟨k,h⟩,i,m,t⟩
      have eq := H.termInj (h.trans m.symm)
      subst i
      exact ⟨k,by rw [next]; exact t⟩
    · rintro ⟨k,h⟩
      rw [next] at h
      exact ⟨⟨_,H.termNumber (2^n*k)⟩,⟨k,rfl⟩,2^n*k,rfl,h⟩

theorem numberOfMultiples (H : Arithmetic A) (n : Nat) :
    numberExtension (fun _ : Subtype H.numbers => True) =
    numberExtension (fun y : Subtype H.numbers => ∃ k, H.term (2^n*k) = y.val) := by
  rw [← successiveMultiples]
  obtain ⟨all,one⟩ := doublingPairs H
  exact numberOfEachPart _ all one n

def numeral (A : Type) : Nat → Bundle A
  | 0 => nilNumber A
  | n+1 => increment (numeral A n)

theorem inductiveMultiples (inf : infinityAt A) (n : Nat) :
    numberExtension (fun _ : Subtype (@InductiveNumber A) => True) =
    numberExtension (fun y : Subtype (@InductiveNumber A) => ∃ k, numeral A (2^n*k) = y.val) := by
  obtain ⟨H,num,z,s⟩ := (arithmeticExactly A).mpr inf
  have eq : H.term = numeral A := by
    funext i
    induction i with
    | zero => exact z
    | succ i h => rw [Arithmetic.term,numeral,h,s]
  have h := numberOfMultiples H n
  rw [eq,num] at h
  exact h

-- Introduction, p.78, gives the result; the orbit proof here uses *91.
def reached (R : A → A → Prop) (b y : A) := ∃ n, relPower R n b y

theorem firstMissedInOrbit (R : A → A → Prop) (b : A) (missed : ¬afterSome R b)
    (y : A) : imageOf R (reached R b) y ↔ reached R b y ∧ y ≠ b := by
  constructor
  · rintro ⟨x,⟨n,h⟩,k⟩
    exact ⟨⟨n+1,x,h,k⟩,fun e => missed ⟨x,e ▸ k⟩⟩
  · rintro ⟨⟨n,h⟩,ne⟩
    cases n with
    | zero => exact False.elim (ne (Eq.symm h))
    | succ n =>
      obtain ⟨x,h,k⟩ := h
      exact ⟨x,⟨n,h⟩,k⟩

def shiftOnOrbit (R : A → A → Prop) (b x y : A) :=
  (reached R b x ∧ R x y) ∨ (¬reached R b x ∧ x = y)

theorem omittingOnlyOne (R : A → A → Prop) (all : ∀ x, beforeSome R x)
    (one : returnsOnly R ∧ returnsOnly (otherWay R)) (b : A) (missed : ¬afterSome R b) :
    pairsOnly (shiftOnOrbit R b) (fun _ => True) (fun y => y ≠ b) := by
  have step := firstMissedInOrbit R b missed
  refine ⟨?_,?_,?_,?_⟩
  · funext x
    apply propext
    refine iff_true_intro ?_
    by_cases h : reached R b x
    · obtain ⟨y,k⟩ := all x
      exact ⟨y,.inl ⟨h,k⟩⟩
    · exact ⟨x,.inr ⟨h,rfl⟩⟩
  · funext y
    apply propext
    constructor
    · rintro ⟨x,⟨h,k⟩|⟨h,rfl⟩⟩
      · exact ((step _).mp ⟨x,h,k⟩).2
      · exact fun e => h ⟨0,e.symm⟩
    · intro ne
      by_cases h : reached R b y
      · obtain ⟨x,u,w⟩ := (step y).mpr ⟨h,ne⟩
        exact ⟨x,.inl ⟨u,w⟩⟩
      · exact ⟨y,.inr ⟨h,rfl⟩⟩
  · rintro x z ⟨y,a,k⟩
    change shiftOnOrbit R b z y at k
    rcases a with ⟨u,w⟩|⟨u,rfl⟩ <;> rcases k with ⟨v,t⟩|⟨v,rfl⟩
    · exact one.1 _ _ ⟨_,w,t⟩
    · exact False.elim (v ((step _).mp ⟨_,u,w⟩).1)
    · exact False.elim (u ((step _).mp ⟨_,v,t⟩).1)
    · rfl
  · rintro x z ⟨y,a,k⟩
    change shiftOnOrbit R b y x at a
    change shiftOnOrbit R b y z at k
    rcases a with ⟨u,w⟩|⟨u,rfl⟩ <;> rcases k with ⟨v,t⟩|⟨v,rfl⟩
    · exact one.2 _ _ ⟨_,w,t⟩
    · exact False.elim (v u)
    · exact False.elim (u v)
    · rfl

theorem reflexiveExactly (A : Type) :
    (∃ R : A → A → Prop, (∀ x, beforeSome R x) ∧
      (returnsOnly R ∧ returnsOnly (otherWay R)) ∧ ∃ b, ¬afterSome R b) ↔
    increment (numberExtension (fun _ : A => True)) = numberExtension (fun _ : A => True) := by
  let U := fun _ : A => True
  constructor
  · rintro ⟨R,all,one,b,missed⟩
    let F := fun y => y ≠ b
    have same : numberExtension U = numberExtension F :=
      (sameNumberByDomains U F).mpr ⟨_,omittingOnlyOne R all one b missed⟩
    have restore : plusPoint F b = U := by
      funext x
      exact propext (iff_true_intro (Classical.em (x = b)).symm)
    exact (congrArg increment same).trans ((incrementRealized F b (fun n => n rfl)).trans
      (congrArg numberExtension restore))
  · intro eq
    have h : increment (numberExtension U) U := Eq.mpr (congrFun eq U) ((bySimilarity U U).mpr rfl)
    obtain ⟨b,_,same⟩ := h
    obtain ⟨R,d,e,u⟩ := (sameNumberByDomains U (without U b)).mp
      ((bySimilarity U _).mp same).symm
    exact ⟨R,fun x => Eq.mpr (congrFun d x) trivial,u,b,
      fun k => (Eq.mp (congrFun e b) k).2 rfl⟩

theorem addingOneToEachPart (H : Arithmetic A) (n : Nat) :
    let K := numberExtension (fun y : Subtype H.numbers => ∃ k, H.term (2^n*k) = y.val)
    increment K = K := by
  dsimp only
  rw [← numberOfMultiples]
  obtain ⟨all,one⟩ := doublingPairs H
  apply (reflexiveExactly _).mp
  refine ⟨_,all,one,⟨_,H.termNumber 1⟩,?_⟩
  rintro ⟨_,i,_,m⟩
  have t : 2*i = 1 := H.termInj m
  omega

end Synthesis.Russell
