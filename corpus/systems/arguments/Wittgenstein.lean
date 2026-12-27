namespace Read.Wittgenstein

/- Some Remarks on Logical Form, pp. 167–168. A single b cannot
   be added to itself by conjunction. If b′ and b″ are named
   separately, a one-unit case has to discriminate between them. -/
theorem twice {E : Type} (one two first second : E → Prop)
    (apart : ∀ e, two e → ¬ one e) (double : ∃ e, two e) :
    (∀ e, (one e ∧ one e) ↔ one e) ∧
    ¬ (∀ e, two e ↔ one e ∧ one e) ∧
    ((∀ e, two e ↔ first e ∧ second e) → (∀ e, one e → first e ∨ second e) →
      ∀ e, one e → (first e ∧ ¬ second e) ∨ (second e ∧ ¬ first e)) := by
  obtain ⟨e,h⟩ := double
  refine ⟨fun _ => ⟨And.left,fun a => ⟨a,a⟩⟩,fun eq => apart e h ((eq e).mp h).1,?_⟩
  intro both either x single
  have no : ¬ (first x ∧ second x) := fun a => apart x ((both x).mpr a) single
  exact (either x single).elim (fun l => .inl ⟨l,fun r => no ⟨l,r⟩⟩)
    (fun r => .inr ⟨r,fun l => no ⟨l,r⟩⟩)

/- The letters T and F here are the printed entries in the 1929
   table, pp. 170–171. P and T are fixed throughout. -/
inductive Mark where | T | F
def Answers : Mark → Prop → Prop
  | .T, p => p
  | .F, p => ¬ p

theorem rows {Case Colour : Type} (atPT : Case → Colour) (r b : Colour)
    (diff : r ≠ b) (red : ∃ w, atPT w = r) (blue : ∃ w, atPT w = b)
    (neither : ∃ w, atPT w ≠ r ∧ atPT w ≠ b) (u v : Mark) :
    (∃ w, Answers u (atPT w = r) ∧ Answers v (atPT w = b)) ↔
    (u = .T ∧ v = .F) ∨ (u = .F ∧ v = .T) ∨ (u = .F ∧ v = .F) := by
  constructor
  · rintro ⟨w,x,y⟩
    cases u <;> cases v
    · exact False.elim (diff (Eq.trans (Eq.symm x) y))
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr (.inl ⟨rfl,rfl⟩)
    · exact .inr (.inr ⟨rfl,rfl⟩)
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · obtain ⟨w,x⟩ := red
      exact ⟨w,x,fun y => diff (x.symm.trans y)⟩
    · obtain ⟨w,y⟩ := blue
      exact ⟨w,fun x => diff (x.symm.trans y),y⟩
    · exact neither

/- Lecture on Ethics, pp. 5–8. Fix the destination and the aim of
   reaching it in the shortest time. Durations need only be comparable. -/
def Quickest {Road Time : Type} (leads : Road → Prop) (duration : Road → Time)
    (sooner : Time → Time → Prop) (r : Road) :=
  leads r ∧ ∀ q, leads q → duration r = duration q ∨ sooner (duration r) (duration q)

theorem routes {Road Time : Type} (leads : Road → Prop) (duration : Road → Time)
    (sooner : Time → Time → Prop)
    (compare : ∀ x y, x = y ∨ sooner x y ∨ sooner y x)
    (strict : ∀ x y, sooner x y → ¬ sooner y x) (r : Road) :
    Quickest leads duration sooner r ↔
    leads r ∧ ¬ ∃ q, leads q ∧ sooner (duration q) (duration r) := by
  constructor
  · rintro ⟨here,best⟩
    refine ⟨here,?_⟩
    rintro ⟨q,h,early⟩
    rcases best q h with same | first
    · rw [same] at early
      exact strict _ _ early early
    · exact strict _ _ first early
  · rintro ⟨here,none⟩
    refine ⟨here,?_⟩
    intro q h
    rcases compare (duration r) (duration q) with same | first | early
    · exact .inl same
    · exact .inr first
    · exact False.elim (none ⟨q,h,early⟩)

/- Brown Book I.2. Each step counts a fresh slab. The recitation
   paired with these steps starts at one. Counting out a batch is
   also used, without requiring vocalization, in Ms-124, 113[3]. -/
inductive CountOut {Stone : Type} (slab : Stone → Prop) : Nat → List Stone → Prop
  | done : CountOut slab 0 []
  | pick {n x xs} : slab x → x ∉ xs → CountOut slab n xs → CountOut slab (n+1) (x::xs)

def Numerals (start : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => start :: Numerals (start+1) n

def SayAndTake {Stone : Type} (start : Nat) : List Stone → List (Nat × Stone)
  | [] => []
  | x::xs => (start,x) :: SayAndTake (start+1) xs

def NoDoubleCount {Stone : Type} (pairs : List (Nat × Stone)) :=
  ∀ a b s, (a,s) ∈ pairs → (b,s) ∈ pairs → a = b

theorem slabs {Stone : Type} (slab : Stone → Prop) (n : Nat) (items : List Stone)
    (count : CountOut slab n items) :
    items.length = n ∧ (∀ s, s ∈ items → slab s) ∧
    (∀ k, (SayAndTake k items).map Prod.fst = Numerals k n ∧
      (SayAndTake k items).map Prod.snd = items ∧ NoDoubleCount (SayAndTake k items)) ∧
    (n = 5 → (SayAndTake 1 items).map Prod.fst = [1,2,3,4,5]) := by
  have steps : items.length = n ∧ (∀ s, s ∈ items → slab s) ∧
      ∀ k, (SayAndTake k items).map Prod.fst = Numerals k n ∧
           (SayAndTake k items).map Prod.snd = items ∧ NoDoubleCount (SayAndTake k items) := by
    induction count with
    | done => exact ⟨rfl,by simp,fun _ => ⟨rfl,rfl,by simp [NoDoubleCount,SayAndTake]⟩⟩
    | @pick i x xs good fresh _ ih =>
      refine ⟨congrArg Nat.succ ih.1,?_,?_⟩
      · intro s mem
        rcases List.mem_cons.mp mem with rfl|old
        · exact good
        · exact ih.2.1 s old
      · intro k
        obtain ⟨names,stones,once⟩ := ih.2.2 (k+1)
        refine ⟨congrArg (List.cons k) names,congrArg (List.cons x) stones,?_⟩
        have no (n : Nat) (h : (n,x) ∈ SayAndTake (k+1) xs) : False := by
          apply fresh
          rw [← stones]
          exact List.mem_map_of_mem Prod.snd h
        intro a b s ha hb
        rcases List.mem_cons.mp ha with e | later
        · cases e
          rcases List.mem_cons.mp hb with e | h
          · exact (congrArg Prod.fst e).symm
          · exact False.elim (no _ h)
        · rcases List.mem_cons.mp hb with e | h
          · cases e
            exact False.elim (no _ later)
          · exact once _ _ _ later h
  exact ⟨steps.1,steps.2.1,steps.2.2,fun e => (steps.2.2 1).1.trans
    (congrArg (Numerals 1) e)⟩

/- PI §48. The numbers in the diagram are 1–9. The marked
   occurrences and the kinds of mark are what the text counts. -/
inductive Tile where
  | R | S | G | W
  deriving DecidableEq
open Tile
def ColourRows := [[R,R,S],[G,G,G],[R,W,W]]
def Code := [R,R,S,G,G,G,R,W,W]

theorem squares :
    ColourRows.join = Code ∧ Code.length = 9 ∧
    Code.eraseDups = [Tile.R,Tile.S,Tile.G,Tile.W] ∧ Code.eraseDups.length = 4 ∧
    (∀ t : Tile, t ∈ Code) := by
  refine ⟨rfl,rfl,by decide,by decide,?_⟩
  intro t
  cases t <;> decide

/- PI §§66–67. Features stand for particular resemblances already
   noticed. A sequence of overlaps can be continued at either end.
   We do not require a feature common to every pair. -/
inductive Related {X F : Type} (shows : X → F → Prop) : X → X → Prop
  | direct {a b f} : shows a f → shows b f → Related shows a b
  | through {a b c} : Related shows a b → Related shows b c → Related shows a c

theorem family {X F : Type} (shows : X → F → Prop) (a b : X)
    (ties : Related shows a b) :
    Related shows b a ∧
    (∀ c f, shows b f → shows c f → Related shows a c) ∧
    (¬ (∃ f, shows a f ∧ shows b f) →
      ¬ ∃ f, ∀ x, Related shows a x → shows x f) := by
  have back : Related shows b a := by
    induction ties with
    | direct left right => exact .direct right left
    | through _ _ first second => exact .through second first
  refine ⟨back,fun _ _ left right => .through ties (.direct left right),?_⟩
  rintro apart ⟨f,common⟩
  exact apart ⟨f,common _ (.through ties back),common _ ties⟩


/- PI §185. Here step is the instruction used in the comparison.
   Nothing about how the pupil will continue is inferred beyond
   the three responses actually written in the paragraph. -/
def Run (step : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => step (Run step k)

theorem pupil (step : Nat → Nat) (early : ∀ n, n < 1000 → step n = n+2)
    (later : ∀ n, 1000 ≤ n → n < 2000 → step n = n+4) :
    (∀ k, 2*k ≤ 1000 → Run step k = 2*k) ∧
    Run step 500 = 1000 ∧ Run step 501 = 1004 ∧
    Run step 502 = 1008 ∧ Run step 503 = 1012 ∧ Run step 501 ≠ 1002 := by
  have before (k : Nat) (bound : 2*k ≤ 1000) : Run step k = 2*k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Run, ih (by omega), early _ (by omega)]
      omega
  have endFirst : Run step 500 = 1000 := before 500 (by decide)
  have nextOne : Run step 501 = 1004 :=
    (congrArg step endFirst).trans (later 1000 (by decide) (by decide))
  have nextTwo : Run step 502 = 1008 :=
    (congrArg step nextOne).trans (later 1004 (by decide) (by decide))
  have nextThree : Run step 503 = 1012 :=
    (congrArg step nextTwo).trans (later 1008 (by decide) (by decide))
  exact ⟨before,endFirst,nextOne,nextTwo,nextThree,by rw [nextOne]; decide⟩

/- PI §§258, 260 and 270. Restrict attention to announcements
   on the strength of E. The manometer supplies the correlation;
   the alleged misidentification concerns the sensation. -/
def Reliable {D : Type} (sign rise : D → Prop) := ∀ d, sign d → rise d

theorem diary {D : Type} (occasion entry rise announce : D → Prop)
    (experience : Reliable occasion rise) (marks : ∀ d, entry d ↔ occasion d)
    (useE : ∀ d, announce d ↔ entry d) (written : ∃ d, entry d) :
    Reliable announce rise ∧
    (∀ recognized : D → Prop, (∀ d, entry d → ¬ recognized d) →
      (∃ d, announce d ∧ rise d ∧ ¬ recognized d) ∧ ¬ Reliable announce recognized) := by
  have useful : Reliable announce rise :=
    fun d h => experience d ((marks d).mp ((useE d).mp h))
  obtain ⟨d,mark⟩ := written
  have says := (useE d).mpr mark
  exact ⟨useful,fun _ mistake =>
    ⟨⟨d,says,useful d says,mistake d mark⟩,fun k => mistake d mark (k d says)⟩⟩

/- PI §293. Use the empty boxes as a representative once the item
   in the box has no function in the use of the word. -/
theorem boxes {I B A Y : Type} (play : (I → Option B) → A → Y)
    (unchanged : ∀ u v a, play u a = play v a) :
    ∃ f : A → Y, (∀ u a, play u a = f a) ∧
      ∀ g : A → Y, (∀ u a, play u a = g a) → ∀ a, g a = f a := by
  let empty : I → Option B := fun _ => none
  exact ⟨play empty, fun u => unchanged u empty,fun _ h a => (h empty a).symm⟩

/- Ts-222, 117[2]–118[2]. The sellers charge in proportion to
   the area occupied. Only the resulting order of charges is used. -/
theorem wood {Stack Log : Type} (contains : Stack → Log → Prop)
    (wider dearer : Stack → Stack → Prop) (charge : ∀ x y, wider x y → dearer x y)
    (strict : ∀ x y, dearer x y → ¬ dearer y x)
    (before after : Stack) (rearrange : ∀ l, contains before l ↔ contains after l)
    (spread : wider after before) :
    dearer after before ∧ ¬ dearer before after ∧
    ¬ ∃ more : (Log → Prop) → (Log → Prop) → Prop,
      ∀ x y, dearer x y ↔ more (contains x) (contains y) := by
  have higher := charge after before spread
  have no := strict _ _ higher
  refine ⟨higher,no,?_⟩
  rintro ⟨more,rule⟩
  have same : contains before = contains after := funext fun l => propext (rearrange l)
  have diff := (rule after before).mp higher
  apply no
  apply (rule before after).mpr
  rwa [same] at *

/- Ms-124, 113[3]–114[1]. Counting out the product does not
   require an utterance of the arithmetical equation. -/
theorem floorTiles {Stone : Type} (slab : Stone → Prop) (items : List Stone)
    (trained : CountOut slab (15 * 18) items) :
    items.length = 270 ∧ (∀ s, s ∈ items → slab s) := by
  have counted := slabs slab (15 * 18) items trained
  exact ⟨counted.1,counted.2.1⟩

/- On Certainty §345. Hold fixed the answer actually given. These
   are the interpretations still in play when using it to learn
   the colour. No infallibility of perception is assumed. -/
theorem report {Case Colour : Type} (live : Case → Prop)
    (seen intended : Case → Colour) (german remembered : Colour)
    (understood : ∀ c, live c → intended c = german)
    (reportsSeen : ∀ c, live c → intended c = seen c)
    (memory : remembered = german) :
    (∀ c, live c → remembered = seen c) ∧
    (∀ c d, live c → live d → seen c = seen d) := by
  have reading (c : Case) (ok : live c) : remembered = seen c :=
    memory.trans ((understood c ok).symm.trans (reportsSeen c ok))
  exact ⟨reading,fun c d hc hd => (reading c hc).symm.trans (reading d hd)⟩

/- Review of Coffey. The specified spatial relations are necessary.
   Two arrangements witness the consequence only if one really is
   a library and the other lacks such a relation. -/
theorem shelf {Arrangement Book : Type} (has : Arrangement → Book → Prop)
    (library arranged : Arrangement → Prop)
    (required : ∀ a, library a → arranged a)
    (x y : Arrangement) (same : ∀ b, has x b ↔ has y b)
    (here : library x) (missing : ¬ arranged y) :
    ¬ library y ∧ ¬ ∃ f : (Book → Prop) → Prop, ∀ a, library a ↔ f (has a) := by
  have no : ¬ library y := fun h => missing (required y h)
  refine ⟨no,?_⟩
  rintro ⟨f,rule⟩
  have equal : has x = has y := funext fun b => propext (same b)
  exact no ((rule y).mpr (equal ▸ (rule x).mp here))

/- Notes on Logic. A discrimination is between two cases receiving
   different poles. Only the T/F projections are represented here. -/
def opposite : Mark → Mark
  | .T => .F
  | .F => .T

def distinction {W : Type} (p : W → Mark) (x y : W) := p x ≠ p y

theorem poles {W : Type} (p : W → Mark) (x y : W) :
    (distinction (fun w => opposite (p w)) x y ↔ distinction p x y) ∧
    p x ≠ opposite (p x) ∧ (fun w => opposite (opposite (p w))) = p := by
  have twiceBack (m : Mark) : opposite (opposite m) = m := by cases m <;> rfl
  refine ⟨⟨fun a h => a (congrArg opposite h),?_⟩,?_,funext fun w => twiceBack _⟩
  · intro h a
    have back := congrArg opposite a
    simp only [twiceBack] at back
    exact h back
  · cases p x <;> simp [opposite]

theorem discriminate {W : Type} (n : Nat) (p : Fin n → W → Mark) (x y : W) :
    (∃ table : (Fin n → Mark) → Mark,
      distinction (fun w => table (fun i => p i w)) x y) ↔
    ∃ i, distinction (p i) x y := by
  constructor
  · rintro ⟨table,diff⟩
    apply Classical.byContradiction
    intro none
    apply diff
    apply congrArg table
    exact funext fun i => Classical.byContradiction (fun h => none ⟨i,h⟩)
  · rintro ⟨i,h⟩
    exact ⟨fun row => row i,h⟩

/- Tractatus 5.532, 5.5321. twoPlaces expresses the convention
   governing the two different variables of the new notation. -/
def twoPlaces {A : Type} (r : A → A → Prop) := ∃ x y, x ≠ y ∧ r x y

theorem diagonal {A : Type} (r : A → A → Prop) :
    (∃ x y, r x y) ↔ twoPlaces r ∨ ∃ x, r x x := by
  constructor
  · rintro ⟨x,y,k⟩
    by_cases eq : x = y
    · exact .inr ⟨x,eq.symm ▸ k⟩
    · exact .inl ⟨x,y,eq,k⟩
  · rintro (⟨x,y,_,k⟩|⟨x,k⟩)
    · exact ⟨x,y,k⟩
    · exact ⟨x,x,k⟩

theorem onePlace {A : Type} (r : A → A → Prop) :
    ((∃ x y, r x y ∧ x = y) ↔ ∃ x, r x x) ∧
    (((∃ x y, r x y) ∧ ¬ twoPlaces r) ↔ ((∃ x, r x x) ∧ ¬ twoPlaces r)) := by
  constructor
  · constructor
    · rintro ⟨x,y,h,rfl⟩
      exact ⟨x,h⟩
    · rintro ⟨x,h⟩
      exact ⟨x,x,h,rfl⟩
  · constructor
    · rintro ⟨h,no⟩
      exact ⟨((diagonal r).mp h).resolve_left no,no⟩
    · rintro ⟨h,no⟩
      exact ⟨(diagonal r).mpr (.inr h),no⟩

theorem noneOrJust {A : Type} (p : A → Prop) (a : A) :
    (∀ x, p x → x = a) ↔
    (((∃ x, p x) → p a) ∧ ¬ twoPlaces (fun x y => p x ∧ p y)) := by
  constructor
  · intro k
    exact ⟨fun ⟨x,h⟩ => k x h ▸ h,
      fun ⟨x,y,ne,h,j⟩ => ne ((k x h).trans (k y j).symm)⟩
  · rintro ⟨ifAny,one⟩ x h
    exact Classical.byContradiction (fun ne => one ⟨x,a,ne,h,ifAny ⟨x,h⟩⟩)

theorem exactlyOne {A : Type} (p : A → Prop) :
    (∃ a, p a ∧ ∀ b, p b → b = a) ↔
    ((∃ x, p x) ∧ ¬ twoPlaces (fun x y => p x ∧ p y)) := by
  constructor
  · rintro ⟨a,t,k⟩
    exact ⟨⟨a,t⟩, ((noneOrJust p a).mp k).2⟩
  · rintro ⟨⟨a,t⟩,k⟩
    exact ⟨a,t,(noneOrJust p a).mpr ⟨fun _ => t,k⟩⟩

/- Tractatus 5.5302 read with Principia Mathematica I, *13.01
   and *13.101. pred indexes the predicative functions. Reduction
   to that range is an additional hypothesis, not a Lean rule. -/
def PMEqual {A P : Type} (pred : P → A → Prop) (a b : A) :=
  ∀ p, pred p a → pred p b

theorem shared {A P H : Type} (pred : P → A → Prop) (higher : H → A → Prop)
    (a b : A) :
    ((∀ p, pred p a ↔ pred p b) ↔ (PMEqual pred a b ∧ PMEqual pred b a)) ∧
    (¬ PMEqual pred a b → ¬ ∀ p, pred p a ↔ pred p b) ∧
    ((∀ q, ∃ p, ∀ x, higher q x ↔ pred p x) →
      PMEqual pred a b → ∀ q, higher q a → higher q b) := by
  have both : (∀ p, pred p a ↔ pred p b) ↔ (PMEqual pred a b ∧ PMEqual pred b a) :=
    ⟨fun h => ⟨fun p => (h p).mp,fun p => (h p).mpr⟩,
      fun h p => ⟨h.1 p,h.2 p⟩⟩
  refine ⟨both,fun ne all => ne (both.mp all).1,?_⟩
  intro reduce eq q holds
  obtain ⟨p,same⟩ := reduce q
  exact (same b).mpr (eq p ((same a).mp holds))

/- Ts-205, pp. 8–9, compared with the four consecutive lines
   of the published dictionary starting with alt. Omit articles
   when selecting the five words named in the preface. -/
def Printed := [["alt","älter","am ältesten","ältlich","Alter","altern"],
  ["Altar","Altäre"],["alterieren"],["Altertum","-tümer","altertümlich"]]
def Alphabetic := ["alt","Altar","Alter","Altertum","altertümlich"]
def Together := ["alt","Alter","Altertum","altertümlich","Altar"]
def Selection := (Printed.map (fun line => line.filter Alphabetic.contains)).filter
  (fun line => !line.isEmpty)

def Proposed := [["alt","Alter"],["Altar"],["Altertum","altertümlich"]]

theorem dictionary :
    Selection = Proposed ∧ Selection.join ≠ Alphabetic ∧ Selection.join ≠ Together ∧
    (∀ w, w ∈ Selection.join ↔ w ∈ Alphabetic) := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro w
  rw [show Selection.join = ["alt","Alter","Altar","Altertum","altertümlich"] by decide]
  simp only [Alphabetic,List.mem_cons]
  exact or_congr Iff.rfl or_left_comm

/- Ts-205, pp. 4–5. Correcting a particular paper and having
   every pupil correct all the others' papers. -/
def Contributors {P : Type} (checks : P → P → Prop) (paper pupil : P) :=
  pupil = paper ∨ checks pupil paper

def AllPeers {P : Type} (checks : P → P → Prop) :=
  ∀ p q, p ≠ q → checks q p

theorem school {P : Type} (checks : P → P → Prop) (a b : P)
    (peer : a ≠ b) (paired : checks b a) :
    ¬ (∀ q, Contributors checks a q → q = a) ∧
    (AllPeers checks ↔ ∀ p q, Contributors checks p q) ∧
    ((∀ c, checks c a → c = b) → (∃ c, c ≠ a ∧ c ≠ b) → ¬ AllPeers checks) := by
  refine ⟨fun alone => peer (alone b (.inr paired)).symm,⟨?_,?_⟩,?_⟩
  · intro every p q
    by_cases same : q = p
    · exact .inl same
    · exact .inr (every p q (Ne.symm same))
  · exact fun all p q diff => (all p q).resolve_left (Ne.symm diff)
  · rintro only ⟨c,d,e⟩ every
    exact e (only c (every a c (Ne.symm d)))

/- Remarks on Frazer. With no bound on waiting, if rain will
   fall sooner or later anyway, the same holds after any selected
   occasions, including those of a spell for rain. -/
def FollowedByRain {Time : Type} (later : Time → Time → Prop)
    (rain dates : Time → Prop) := ∀ t, dates t → ∃ u, later t u ∧ rain u

theorem rain {Time : Type} (later : Time → Time → Prop) (wet spell : Time → Prop) :
    ((∀ t, ∃ u, later t u ∧ wet u) ↔ ∀ dates, FollowedByRain later wet dates) ∧
    ((∀ t, ∃ u, later t u ∧ wet u) → FollowedByRain later wet spell) := by
  have anyDate (anyway : ∀ t, ∃ u, later t u ∧ wet u) :
      ∀ dates, FollowedByRain later wet dates := fun _ t _ => anyway t
  exact ⟨⟨anyDate,fun every t => every (fun s => s = t) t rfl⟩,
    fun anyway => anyDate anyway spell⟩

/- One way of drawing the comparison with a circle. As the foci
   approach, the error in twice the radius is bounded by their
   separation. No historical order is assigned to the figures. -/
def Oval {P L : Type} [Add L] (d : P → P → L) (f g : P) (r : L) (x : P) :=
  d x f + d x g = r + r

theorem intermediates {P L : Type} [_addition : Add L] [_order : LE L]
    (d : P → P → L) (sym : ∀ a b, d a b = d b a)
    (tri : ∀ a b c, d a b ≤ d a c + d c b)
    (assoc : ∀ a b c : L, (a + b) + c = a + (b + c))
    (mono : ∀ a b c : L, b ≤ c → a + b ≤ a + c)
    (cancel : ∀ a b : L, a + a = b + b → a = b) (f : P) (r : L) :
    (∀ g x, Oval d f g r x →
      d x f + d x f ≤ (r + r) + d f g ∧ r + r ≤ (d x f + d x f) + d f g) ∧
    (∀ x, Oval d f f r x ↔ d x f = r) := by
  constructor
  · intro g x oval
    unfold Oval at oval
    rw [← oval,assoc,assoc]
    have via := tri x f g
    rw [sym g f] at via
    exact ⟨mono _ _ _ via,mono _ _ _ (tri x g f)⟩
  · intro x
    exact ⟨cancel _ _,fun h => by unfold Oval; rw [h]⟩

/- Ms-117, 101[2]–102[1]. This compares expansions as strings of
   decimal digits. The case of two expansions of one real number is
   not treated as an inequality of numbers. -/
abbrev Digit := Fin 10
def Change (a b : Digit) := b.val = a.val + 1 ∨ b.val + 1 = a.val

theorem escape (rows : Nat → Nat → Digit) (out : Nat → Digit)
    (edit : ∀ i, Change (rows i i) (out i)) :
    ∀ i, out i ≠ rows i i ∧ out ≠ rows i := by
  intro i
  have diff : out i ≠ rows i i := by
    intro h
    have change := edit i
    rw [h] at change
    unfold Change at change
    omega
  exact ⟨diff,fun same => diff (congrFun same i)⟩

def Reached (needs : Nat → Nat) (rows : Nat → Nat → Digit) (out : Nat → Digit)
    (n i : Nat) := needs i ≤ n ∧ out i ≠ rows i i

theorem unfinished (rows : Nat → Nat → Digit) (out : Nat → Digit)
    (edit : ∀ i, Change (rows i i) (out i)) (needs : Nat → Nat)
    (ahead : ∀ i, i < needs i) :
    (∀ k, ∃ n, ∀ i, i ≤ k → Reached needs rows out n i) ∧
    (∀ n, ∃ i, i ≤ n ∧ ¬ Reached needs rows out n i) ∧ (∀ i, out ≠ rows i) := by
  have diff := escape rows out edit
  refine ⟨?_,fun n => ⟨n,Nat.le_refl _,fun yes => Nat.not_le.mpr (ahead n) yes.1⟩,
    fun i => (diff i).2⟩
  intro k
  induction k with
  | zero =>
    refine ⟨needs 0,?_⟩
    intro i h
    have : i = 0 := by omega
    subst i
    exact ⟨Nat.le_refl _,(diff 0).1⟩
  | succ k ih =>
    obtain ⟨m,early⟩ := ih
    refine ⟨max m (needs (k+1)),?_⟩
    intro i h
    refine ⟨?_,(diff i).1⟩
    by_cases last : i = k+1
    · subst i
      exact Nat.le_max_right _ _
    · exact Nat.le_trans (early i (by omega)).1 (Nat.le_max_left _ _)

/- Ms-122, 5r[2]–7v[2]. Rewriting a proof preserves its essential
   features. A common notation may leave handwriting or ink aside. -/
def CopyAgain {X : Type} (copy : X → X) : Nat → X → X
  | 0, x => x
  | n+1, x => copy (CopyAgain copy n x)

theorem visible {Page Form Notation : Type} (essential : Page → Form)
    (record : Page → Notation) (replay : Notation → Page)
    (adequate : ∀ p, essential (replay (record p)) = essential p)
    (ignoresStyle : ∀ p q, essential p = essential q → record p = record q) :
    (∀ p q, record p = record q ↔ essential p = essential q) ∧
    (∀ n p, essential (CopyAgain (fun q => replay (record q)) n p) = essential p) := by
  constructor
  · intro p q
    refine ⟨?_,ignoresStyle p q⟩
    intro same
    exact (adequate p).symm.trans ((congrArg (fun r => essential (replay r)) same).trans
      (adequate q))
  · intro n p
    induction n with
    | zero => rfl
    | succ n ih => exact (adequate _).trans ih

/- PI §§531–533. We model a verbal arrangement as a list of
   words. This deliberately leaves accent and phrasing (§534)
   outside the criterion involving words and their positions. -/
def AtWord {W : Type} (line : List W) (i : Nat) := line.get? i

def Replaceable {W : Type} (expresses : List W → Prop) (s : List W) :=
  ∃ other, expresses other ∧ other ≠ s

theorem phrase {W : Type} (s poem : List W) (sameThought samePoem : List W → Prop)
    (other : Replaceable sameThought s)
    (inPlace : ∀ t, samePoem t → ∀ i : Nat, AtWord t i = AtWord poem i) :
    (∃ t, sameThought t ∧ ∃ i : Nat, AtWord t i ≠ AtWord s i) ∧
    ¬ Replaceable samePoem poem := by
  obtain ⟨t,expresses,different⟩ := other
  refine ⟨⟨t,expresses,?_⟩,?_⟩
  · apply Classical.byContradiction
    intro no
    exact different (List.ext (fun i => Classical.byContradiction (fun h => no ⟨i,h⟩)))
  · rintro ⟨u,works,distinct⟩
    exact distinct (List.ext (inPlace u works))

/- Zettel §§53–57. The expression, as an expression of this
   expectation, indicates its object. A fact can be described in
   other respects as well; only the relevant description is used. -/
def Fits {E F D : Type} (expected : E → D) (trueOf : F → D → Prop) (e : E) (f : F) :=
  trueOf f (expected e)

theorem signal {E F D U : Type} (expected : E → D) (trueOf : F → D → Prop)
    (expresses : U → E → Prop) (indicates : U → D)
    (utterance : ∀ u e, expresses u e → indicates u = expected e) :
    (∀ u e f, expresses u e → (Fits expected trueOf e f ↔ trueOf f (indicates u))) ∧
    (∀ u v e e', expresses u e → expresses v e' →
      (expected e ≠ expected e' → indicates u ≠ indicates v) ∧
      (indicates u = indicates v → ∀ f, Fits expected trueOf e f ↔ Fits expected trueOf e' f)) := by
  constructor
  · intro u e f h
    rw [utterance u e h]
    exact Iff.rfl
  · intro u v e e' h k
    rw [utterance u e h,utterance v e' k]
    refine ⟨id,?_⟩
    intro same f
    unfold Fits
    rw [same]

/- Remarks on Colour I §§1–2. In one comparison we take objects
   in the picture, in the other colours on the palette. -/
theorem sky {Object Colour : Type} (brighter : Object → Object → Prop)
    (lighter : Colour → Colour → Prop) (colour : Object → Colour)
    (seen : ∀ x y, brighter x y → ¬ brighter y x)
    (order : ∀ x y, lighter x y → ¬ lighter y x)
    (heaven paper : Object) (picture : brighter heaven paper)
    (blue white : Colour) (different : blue ≠ white)
    (skyBlue : colour heaven = blue) (sheetWhite : colour paper = white)
    (brightest : ∀ c, c ≠ white → lighter white c) :
    (brighter heaven paper ∧ ¬ lighter (colour heaven) (colour paper)) ∧
    (lighter (colour paper) (colour heaven) ∧ ¬ brighter paper heaven) := by
  have palette : lighter (colour paper) (colour heaven) := by
    rw [sheetWhite,skyBlue]
    exact brightest blue different
  exact ⟨⟨picture,order _ _ palette⟩,⟨palette,seen _ _ picture⟩⟩

/- Remarks on Colour III §§136–138. The imagined photographic
   effect of §137 gives the unchanged drawing of §136. It leaves
   the question about the description "white glass" open. -/
def Drawing {Spot Colour : Type} (white black : Colour) (picture : Spot → Colour) :=
  ∀ x, picture x = white ∨ picture x = black

theorem glass {Colour : Type} (white black : Colour) (grey : Colour → Prop)
    (view : Colour → Colour) (background : view white = white) (ink : view black = black)
    (photo : ∀ c, c ≠ white → c ≠ black → grey (view c)) :
    (∀ {Spot : Type} (picture : Spot → Colour), Drawing white black picture →
      view ∘ picture = picture) ∧
    (∀ {Spot : Type} (picture : Spot → Colour) x,
      view (picture x) = white ∨ view (picture x) = black ∨ grey (view (picture x))) := by
  constructor
  · intro Spot picture bw
    apply funext
    intro x
    change view (picture x) = picture x
    rcases bw x with h|h
    · rwa [h]
    · rwa [h]
  · intro Spot picture x
    by_cases w : picture x = white
    · exact .inl ((congrArg view w).trans background)
    by_cases b : picture x = black
    · exact .inr (.inl ((congrArg view b).trans ink))
    exact .inr (.inr (photo _ w b))

/- Remarks on Colour I §§49–50. Notice the difference between
   describing a colour patch and the colour of a surface in its
   surroundings. The highlight is brighter on the white bucket. -/
theorem contextLevels {Spot Patch Colour : Type} (patch : Spot → Patch)
    (surface : Spot → Colour) (brighter : Patch → Patch → Prop)
    (strict : ∀ p, ¬ brighter p p) (white grey : Colour) (apart : white ≠ grey)
    (dim lit shine rest : Spot)
    (same : patch dim = patch lit) (poor : surface dim = white) (good : surface lit = grey)
    (glint : brighter (patch shine) (patch rest)) (bucket : surface shine = surface rest) :
    (∃ x y, patch x = patch y ∧ surface x ≠ surface y) ∧
    (∃ x y, surface x = surface y ∧ patch x ≠ patch y) := by
  refine ⟨⟨dim,lit,same,?_⟩,⟨shine,rest,bucket,?_⟩⟩
  · rw [poor,good]
    exact apart
  · intro eq
    rw [eq] at glint
    exact strict _ glint

/- On Certainty §676. These are the two sayings in the dream.
   The distinction between seriously claiming something and
   dreaming the words is the interpretive premise of this reading. -/
inductive DreamWords where | dreaming | raining
def TrueHere {S : Type} (dream wet : S → Prop) (s : S) : DreamWords → Prop
  | .dreaming => dream s
  | .raining => wet s

theorem sleeping {S : Type} (dream wet : S → Prop) (says claims right : S → DreamWords → Prop)
    (earnest : ∀ s w, right s w → claims s w)
    (inDream : ∀ s w, dream s → says s w → ¬ claims s w)
    (d r : S) (first : dream d ∧ says d .dreaming)
    (second : dream r ∧ says r .raining ∧ wet r) :
    (TrueHere dream wet d .dreaming ∧ ¬ right d .dreaming) ∧
    (TrueHere dream wet r .raining ∧ ¬ right r .raining) := by
  have neither (s : S) (w : DreamWords) (h : dream s) (k : says s w) : ¬ right s w :=
    fun ok => inDream s w h k (earnest s w ok)
  exact ⟨⟨first.1,neither _ _ first.1 first.2⟩,⟨second.2.2,neither _ _ second.1 second.2.1⟩⟩

/-- Four spatial coordinates. Zero in the last place marks the original space. -/
abbrev Point4 := Int × Int × Int × Int
def turn4 (p : Point4) : Point4 := (p.1,p.2.1,-p.2.2.2,p.2.2.1)
def gap (x y : Int) := (x-y)*(x-y)
def distance4 (p q : Point4) :=
  gap p.1 q.1 + gap p.2.1 q.2.1 + (gap p.2.2.1 q.2.2.1 + gap p.2.2.2 q.2.2.2)

/-- 《逻辑哲学论》6.36111，德文第 178 页。线段的两端用圆圈和交叉标明。紧接着，作者请人设想在四维空间翻转手套。 -/
theorem glove :
    (∀ p q : Point4, distance4 (turn4 p) (turn4 q) = distance4 p q) ∧ (∀ x y z : Int, turn4 (turn4 (x,y,z,0)) = (x,y,-z,0) ∧ (z ≠ 0 → (turn4 (x,y,z,0)).2.2.2 ≠ 0)) := by
  constructor
  · intro p q
    have flip (x y : Int) : gap (-x) (-y) = gap x y := by
      unfold gap
      rw [show -x - -y = -(x-y) by omega, Int.neg_mul_neg]
    simp only [distance4,turn4,flip]
    rw [Int.add_comm (gap p.2.2.2 q.2.2.2)]
  · intro x y z
    exact ⟨rfl,id⟩


end Read.Wittgenstein

namespace Scope.Wittgenstein
open Read.Wittgenstein

/-- 把每步加二的核对范围延到一千零二，跨过练习止于一千的界线。 -/
theorem altered_pupil : ¬ (
    ∀ (step : Nat → Nat), (∀ n, n < 1000 → step n = n+2) → (∀ n, 1000 ≤ n → n < 2000 → step n = n+4) → (∀ k, 2*k ≤ 1002 → Run step k = 2*k) ∧ Run step 500 = 1000 ∧ Run step 501 = 1004 ∧ Run step 502 = 1008 ∧ Run step 503 = 1012 ∧ Run step 501 ≠ 1002) := by
  intro h
  let step := fun n : Nat => if n < 1000 then n+2 else n+4
  have early : ∀ n, n < 1000 → step n = n+2 := fun n hn => if_pos hn
  have later : ∀ n, 1000 ≤ n → n < 2000 → step n = n+4 :=
    fun n hn _ => if_neg (Nat.not_lt.mpr hn)
  exact (pupil step early later).2.2.2.2.2 ((h step early later).1 501 (by decide))

/-- 把压力计所示的血压上升换成日记里照例写下 E。 -/
theorem altered_diary : ¬ (
    ∀ {D : Type} (occasion entry rise announce : D → Prop), Reliable occasion entry → (∀ d, entry d ↔ occasion d) → (∀ d, announce d ↔ entry d) → (∃ d, entry d) → Reliable announce rise ∧ (∀ recognized : D → Prop, (∀ d, entry d → ¬ recognized d) → (∃ d, announce d ∧ rise d ∧ ¬ recognized d) ∧ ¬ Reliable announce recognized)) := by
  intro h
  let mark : String → Prop := fun d => d = "E"
  have written : ∃ d, mark d := ⟨"E",rfl⟩
  have doubt := h mark mark (fun _ => False) mark (fun _ => id)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) written
  exact doubt.1 "E" rfl

end Scope.Wittgenstein
