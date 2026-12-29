import chapters.Daodejing

namespace Synthesis.Daodejing
open Roundtrip.Daodejing

/- “始” and “母” as uses, after Wang Bi's note on chapter 1. -/
theorem beginningAndMother {Role Source : Type} (begin mother : Role) (dark : Source)
    (fromOrigin : Role → Source → Prop) (atStart : Role → Prop)
    (a : fromOrigin begin dark) (b : fromOrigin mother dark)
    (first : atStart begin) (later : ¬ atStart mother) :
    (∃ o, fromOrigin begin o ∧ fromOrigin mother o) ∧ begin ≠ mother :=
  oneOriginDifferentOffices Role Source begin mother dark fromOrigin atStart a b first later

structure Course (X : Type) where
  born : X → Prop
  nourished : X → Prop
  shaped : X → Prop
  finished : X → Prop
  fromShape : ∀ x, finished x → shaped x
  fromCare : ∀ x, shaped x → nourished x
  fromBirth : ∀ x, nourished x → born x

theorem orderOfGrowth {X : Type} (c : Course X) :
    ∀ x, c.finished x → c.born x ∧ c.nourished x ∧ c.shaped x := by
  intro x done
  have f := c.fromShape x done
  have n := c.fromCare x f
  exact ⟨c.fromBirth x n,n,f⟩

theorem sourceOfGrowth {X Y : Type} (c : Course X)
    (birthFrom completionFrom : X → Y → Prop) (birthInDao completionInDao : X → Prop)
    (born : ∀ x, c.born x → ∃ y, birthFrom x y)
    (done : ∀ x, c.finished x → ∃ z, completionFrom x z)
    (first : ∀ x, (∃ y, birthFrom x y) → birthInDao x)
    (last : ∀ x, (∃ z, completionFrom x z) → completionInDao x) :
    ∀ x, c.finished x → birthInDao x ∧ completionInDao x := by
  intro x h
  have b := (orderOfGrowth c x h).1
  exact ⟨first x (born x b),last x (done x h)⟩

/- Wang Bi, chapters 10 and 51. Each predicate keeps its argument x,
   the same thing through generating, sustaining and growing. -/
structure Nurture (X : Type) where
  blocks : X → Prop
  constrains : X → Prop
  arises : X → Prop
  fares : X → Prop
  credit : X → Prop
  relies : X → Prop
  matures : X → Prop
  mastered : X → Prop

variable {X : Type} (a : Nurture X)

def unhindered (x : X) := ¬ (a.blocks x ∨ a.constrains x)

theorem selfDevelopment
    (birth : ∀ x, ¬ a.blocks x → a.arises x)
    (sustenance : ∀ x, ¬ a.constrains x → a.fares x) :
    ∀ x, unhindered a x → a.arises x ∧ a.fares x :=
  bornAndSustained X a.blocks a.constrains a.arises a.fares birth sustenance

theorem noClaim
    (birth : ∀ x, ¬ a.blocks x → a.arises x)
    (sustenance : ∀ x, ¬ a.constrains x → a.fares x)
    (own : ∀ x, a.arises x → ¬ a.credit x)
    (rely : ∀ x, a.fares x → ¬ a.relies x) :
    ∀ x, unhindered a x →
      (a.arises x ∧ ¬ a.credit x) ∧ (a.fares x ∧ ¬ a.relies x) := by
  intro x free
  obtain ⟨born, helped⟩ := selfDevelopment a birth sustenance x free
  exact ⟨⟨born,own x born⟩, ⟨helped,rely x helped⟩⟩

def threeClauses (x : X) :=
  (a.arises x ∧ ¬ a.credit x) ∧ (a.fares x ∧ ¬ a.relies x) ∧
  (a.matures x ∧ ¬ a.mastered x)

theorem growthWithoutMastery
    (birth : ∀ x, ¬ a.blocks x → a.arises x)
    (sustenance : ∀ x, ¬ a.constrains x → a.fares x)
    (own : ∀ x, a.arises x → ¬ a.credit x)
    (rely : ∀ x, a.fares x → ¬ a.relies x)
    (grow : ∀ x, a.matures x → ¬ a.mastered x) :
    ∀ x, unhindered a x → a.matures x → threeClauses a x := by
  intro x free mature
  obtain ⟨first, second⟩ := noClaim a birth sustenance own rely x free
  exact ⟨first,second,mature,grow x mature⟩

-- The first two hypotheses specify Wang Bi's construal in chapter 10
-- when it is used for the repeated wording in chapter 51.
theorem careThroughCompletion (c : Course X)
    (giving : ∀ x, c.born x → ¬ a.blocks x)
    (caring : ∀ x, c.nourished x → ¬ a.constrains x)
    (birth : ∀ x, ¬ a.blocks x → a.arises x)
    (sustenance : ∀ x, ¬ a.constrains x → a.fares x)
    (own : ∀ x, a.arises x → ¬ a.credit x)
    (rely : ∀ x, a.fares x → ¬ a.relies x)
    (grow : ∀ x, a.matures x → ¬ a.mastered x) :
    ∀ x, c.finished x ∧ a.matures x → c.shaped x ∧ threeClauses a x := by
  rintro x ⟨done,mature⟩
  obtain ⟨born,nursed,shape⟩ := orderOfGrowth c x done
  have free : unhindered a x := fun bad => bad.elim (giving x born) (caring x nursed)
  exact ⟨shape,growthWithoutMastery a birth sustenance own rely grow x free mature⟩

/- Chapter 16: what returns, and what the observer grasps. -/
structure Return (X Root : Type) where
  toRoot : X → Root → Prop
  quiet : X → Prop
  restored : X → Prop
  constant : X → Prop
  returns : ∀ x, ∃ y, toRoot x y
  still : ∀ x y, toRoot x y → quiet x
  mandate : ∀ x, quiet x → restored x
  regular : ∀ x, restored x → constant x

variable {Root : Type} (r : Return X Root)

theorem eachRoot : ∀ x, ∃ y, r.toRoot x y ∧ r.constant x := by
  intro x
  obtain ⟨y,h,_,_,c⟩ := returningToEachRoot X Root r.toRoot r.quiet r.restored r.constant
    r.returns r.still r.mandate r.regular x
  exact ⟨y,h,c⟩

theorem constancyOfReturn : ∀ x, r.constant x := by
  intro x
  obtain ⟨_,_,h⟩ := eachRoot r x
  exact h

theorem knowingAndIncluding {K : Prop} (allows : X → Prop)
    (includes : K → ∀ x, r.constant x → allows x) :
    K → ∀ x, allows x := by
  intro k x
  exact includes k x (constancyOfReturn r x)

theorem reachOfImpartiality {K F W H D L : Prop} (allows : X → Prop)
    (includes : K → ∀ x, r.constant x → allows x)
    (fair : (∀ x, allows x) → F) (whole : F → W) (heaven : W → H)
    (way : H → D) (lasts : D → L) :
    K → (¬ ∃ x, ¬ allows x) ∧ F ∧ L := by
  intro k
  have all := knowingAndIncluding r allows includes
  exact ⟨fun ⟨x,miss⟩ => miss (all k x), knowingConstancy K (∀ x, allows x) F W H D L all fair
    whole heaven way lasts k⟩

theorem constancyAndSafety {K F W H D L M useWu S : Prop} (allows : X → Prop)
    (includes : K → ∀ x, r.constant x → allows x)
    (fair : (∀ x, allows x) → F) (whole : F → W) (heaven : W → H)
    (way : H → D) (lasts : D → L) (clear : K → M) (safety : useWu → S) :
    K ∧ useWu → M ∧ F ∧ L ∧ S := by
  rintro ⟨knows,applies⟩
  obtain ⟨_,f,l⟩ := reachOfImpartiality r allows includes fair whole heaven way lasts knows
  exact ⟨clear knows,f,l,safety applies⟩

theorem whenTheWorkIsDone {complete abandon reside lose : Prop}
    (rely : complete ∧ abandon → reside) (loss : reside → lose) :
    complete → abandon → lose :=
  fun c a => loss (rely ⟨c,a⟩)

-- Each instance in chapter 39 has its own achievement.
theorem losingTheSource (one achieved abandon reside lost : X → Prop)
    (obtainBy : ∀ x, one x → achieved x)
    (rely : ∀ x, achieved x ∧ abandon x → reside x)
    (loss : ∀ x, reside x → lost x) :
    ∀ x, one x → achieved x ∧ (abandon x → lost x) :=
  fun x h => ⟨obtainBy x h,whenTheWorkIsDone (rely x) (loss x) (obtainBy x h)⟩

theorem clarityOfHeaven (one achieved abandon reside lost : X → Prop)
    (obtainBy : ∀ x, one x → achieved x)
    (rely : ∀ x, achieved x ∧ abandon x → reside x)
    (loss : ∀ x, reside x → lost x) (sky : X) (h : one sky)
    {keep retain risk : Prop} (guard : keep → retain) (fear : abandon sky → risk) :
    achieved sky ∧ (keep → retain) ∧ (abandon sky → lost sky ∧ risk) := by
  obtain ⟨clear,ifLeft⟩ := losingTheSource one achieved abandon reside lost obtainBy rely loss sky h
  exact ⟨clear,guard,fun a => ⟨ifLeft a,fear a⟩⟩

theorem guardingTheMother {M C K S : Prop}
    (know : M → C) (safe : C ∧ K → S) :
    M → C ∧ (K → S) := fun m => ⟨know m,fun k => safe ⟨know m,k⟩⟩

/- The answer to an incipient desire in 37 applies inside that branch. -/
theorem plainnessWhenDesireStirs {G : Type} (guard changes wants stills : G → Prop)
    (transform : ∀ g, guard g → changes g)
    (settle : ∀ g, changes g ∧ wants g → stills g) :
    ∀ g, guard g → changes g ∧ (wants g → stills g) :=
  fun g keeps => ⟨transform g keeps,fun w => settle g ⟨transform g keeps,w⟩⟩

theorem settledOfItself {G : Type} (guard changes wants stills calm quiet settled : G → Prop)
    (transform : ∀ g, guard g → changes g)
    (settle : ∀ g, changes g ∧ wants g → stills g)
    (plain : ∀ g, stills g → calm g)
    (peace : ∀ g, calm g → quiet g) (order : ∀ g, quiet g → settled g) :
    ∀ g, guard g → changes g ∧ (wants g → stills g ∧ calm g ∧ quiet g ∧ settled g) := by
  intro g keeps
  obtain ⟨t,ifStirs⟩ := plainnessWhenDesireStirs guard changes wants stills transform settle g keeps
  refine ⟨t,?_⟩
  intro w
  have p := ifStirs w
  have c := plain g p
  have q := peace g c
  exact ⟨p,c,q,order g q⟩

theorem withoutAffairs {free rule prosperous : Prop}
    (take : free → rule) (prosper : free → prosperous) :
    free → rule ∧ prosperous := fun h => ⟨take h,prosper h⟩

theorem responsesOfThePeople {wuWei changes : Prop} (transform : wuWei → changes)
    {quiet correct free rule prosperous noDesire people plain : Prop}
    (rectify : quiet → correct) (take : free → rule) (prosper : free → prosperous)
    (follow : noDesire → people) (simplicity : people → plain) :
    wuWei ∧ quiet ∧ free ∧ noDesire → rule ∧ changes ∧ correct ∧ prosperous ∧ people ∧ plain := by
  rintro ⟨h,q,f,d⟩

  obtain ⟨able,rich⟩ := withoutAffairs take prosper f
  exact ⟨able,transform h,rectify q,rich,follow d,simplicity (follow d)⟩

structure Sound where
  sounds : Fin 5 → Prop
  partialTone : Fin 5 → Prop
  unifies : Fin 5 → Prop
  great : Fin 5 → Prop
  split : ∀ s, sounds s → partialTone s
  limited : ∀ s, partialTone s → ¬ unifies s
  embraces : ∀ s, great s → unifies s

variable (t : Sound)

theorem particularSound :
    ∀ s, t.sounds s → ¬ t.unifies s ∧ ¬ t.great s := by
  intro s h
  have n := t.limited s (t.split s h)
  exact ⟨n,fun g => n (t.embraces s g)⟩

theorem heardInTheFive {arrives impartial : Prop}
    (silent : (∀ s, ¬ t.sounds s) → ¬ arrives)
    (heard : (∀ s, t.sounds s) ∧ impartial → arrives) :
    (arrives → ¬ ∀ s, ¬ t.sounds s) ∧
    ((∀ s, t.sounds s) ∧ impartial → arrives ∧ ∀ s, ¬ t.great s) :=
  ⟨fun a n => silent n a,fun h => ⟨heard h,fun s => (particularSound t s (h.1 s)).2⟩⟩

theorem customThroughSound {arrives impartial useGreat changes unmarked : Prop}
    (silent : (∀ s, ¬ t.sounds s) → ¬ arrives)
    (heard : (∀ s, t.sounds s) ∧ impartial → arrives)
    (use : useGreat → changes)
    (indistinct : arrives ∧ changes → unmarked) :
    (∀ s, t.sounds s) ∧ impartial ∧ useGreat →
      (∀ s, ¬ t.great s) ∧ arrives ∧ changes ∧ unmarked := by
  rintro ⟨each,attention,used⟩
  obtain ⟨here,none⟩ := (heardInTheFive t silent heard).2 ⟨each,attention⟩
  have changed := use used
  exact ⟨none,here,changed,indistinct ⟨here,changed⟩⟩


variable (shaped divided great : Fin 4 → Prop) {noMaster manifest : Prop}

theorem manifestInTheFour
    (split : ∀ i, shaped i → divided i)
    (limited : ∀ i, shaped i → ¬ great i)
    (showing : (∀ i, shaped i) ∧ noMaster → manifest) :
    (∀ i, shaped i) ∧ noMaster → manifest ∧ ∀ i, divided i ∧ ¬ great i :=
  fun h => ⟨showing h,fun i => ⟨split i (h.1 i),limited i (h.1 i)⟩⟩

theorem holdingTheImage {holds go stay : Prop}
    (split : ∀ i, shaped i → divided i)
    (limited : ∀ i, shaped i → ¬ great i)
    (showing : (∀ i, shaped i) ∧ noMaster → manifest)
    (draws : holds → go) (remains : manifest ∧ go → stay) :
    (∀ i, shaped i) ∧ noMaster ∧ holds → go ∧ stay := by
  rintro ⟨all,n,h⟩
  have m := manifestInTheFour shaped divided great split limited showing ⟨all,n⟩
  exact ⟨draws h,remains ⟨m.1,draws h⟩⟩

def withoutMastery (x : X) := ¬ a.credit x ∧ ¬ a.relies x ∧ ¬ a.mastered x

theorem mysteriousVirtue (c : Course X) (unowned deep : X → Prop)
    (giving : ∀ x, c.born x → ¬ a.blocks x)
    (caring : ∀ x, c.nourished x → ¬ a.constrains x)
    (birth : ∀ x, ¬ a.blocks x → a.arises x)
    (sustenance : ∀ x, ¬ a.constrains x → a.fares x)
    (own : ∀ x, a.arises x → ¬ a.credit x)
    (rely : ∀ x, a.fares x → ¬ a.relies x)
    (grow : ∀ x, a.matures x → ¬ a.mastered x)
    (sense : ∀ x, threeClauses a x → unowned x ∧ deep x) (x : X) :
    c.finished x ∧ a.matures x → c.shaped x ∧ withoutMastery a x ∧ unowned x ∧ deep x := by
  intro h
  obtain ⟨f,all⟩ :=
    careThroughCompletion a c giving caring birth sustenance own rely grow x h
  have clauses : withoutMastery a x := ⟨all.1.2,all.2.1.2,all.2.2.2⟩
  exact ⟨f,clauses,sense x all⟩

theorem keepingSourceAndEffects {M C K safe aim : Prop}
    (know : M → C) (keeps : C ∧ K → safe) (purpose : K → aim) :
    M → C ∧ (K → safe ∧ aim) := by
  intro h
  obtain ⟨c,s⟩ := guardingTheMother know keeps h
  exact ⟨c,fun k => ⟨s k,purpose k⟩⟩

-- 《老子指略》: the determinate form by which a name fixes its bearer.
structure Naming (Z M : Type) where
  names : M → Z → Prop
  shaped : Z → Prop
  limited : Z → Prop
  form : ∀ m z, names m z → shaped z
  part : ∀ z, shaped z → limited z

variable {Z M : Type} (n : Naming Z M)

theorem determinateName (z : Z) :
    (∃ m, n.names m z) → n.shaped z ∧ n.limited z := by
  rintro ⟨m,h⟩
  have f := n.form m z h
  exact ⟨f,n.part z f⟩

theorem designation (d : Z) (fromIt : X → Z → Prop) (calledDao : Z → Prop)
    (shapeless : ¬ n.shaped d) (source : ∀ x, fromIt x d)
    (call : (∀ x, fromIt x d) → calledDao d) :
    calledDao d ∧ ¬ ∃ m, n.names m d :=
  ⟨call source,fun someName => shapeless (determinateName n d someName).1⟩

-- §§1, 11, 40. No identity of emptiness in the hub and the source
-- of existing things is required in the proof.
inductive Artifact where
  | cart | vessel | room

theorem usefulnessOfTheThree (benefit useEmpty : Artifact → Prop)
    (rule : ∀ t, benefit t → useEmpty t)
    (cart : benefit .cart) (clay : benefit .vessel) (walls : benefit .room) :
    ∀ t, benefit t ∧ useEmpty t := by
  intro t
  have b : benefit t := by cases t
                           · exact cart
                           · exact clay
                           · exact walls
  exact ⟨b,rule t b⟩

theorem hubAndSpokes (benefit useEmpty : Artifact → Prop)
    (rule : ∀ t, benefit t → useEmpty t)
    (cart : benefit .cart) (clay : benefit .vessel) (walls : benefit .room)
    {receive gather : Prop} (accept : useEmpty .cart → receive)
    (together : receive → gather) :
    useEmpty .cart ∧ receive ∧ gather := by
  have h := (usefulnessOfTheThree benefit useEmpty rule cart clay walls .cart).2
  exact ⟨h,accept h,together (accept h)⟩

-- 《周易》复彖注, 《老子》三十八章注.
theorem heartOfHeaven {Y : Type} (root heart : Y → Prop) (silent : Y)
    (quietRoot : root silent) (asHeart : ∀ y, root y → heart y)
    {positive : Prop} (persists : X → Prop)
    (all : ∀ x, persists x)
    (excludes : positive → ¬ ∀ x, persists x) :
    heart silent ∧ ¬ positive :=
  ⟨asHeart silent quietRoot,fun pos => excludes pos all⟩

theorem allKinds {Y : Type} (root heart : Y → Prop) (silent : Y)
    (quietRoot : root silent) (asHeart : ∀ y, root y → heart y)
    {positive useWu : Prop} (persists carries : X → Prop)
    (all : ∀ x, persists x)
    (excludes : positive → ¬ ∀ x, persists x)
    (through : useWu → ∀ x, carries x) (inUse : useWu) :
    heart silent ∧ ¬ positive ∧ ¬ ∃ x, ¬ carries x := by
  obtain ⟨h,ex⟩ := heartOfHeaven root heart silent quietRoot asHeart persists all excludes
  exact ⟨h,ex,fun ⟨x,miss⟩ => miss (through inUse x)⟩

-- The expression 事復則無事 is applied in the sense of the comment on
-- chapter 48 only where action follows what is there.
theorem affairsReturning {returns suspends follows take rich : Prop}
    (rest : returns → suspends)
    (rule : suspends ∧ follows → take)
    (people : suspends ∧ follows → rich) :
    returns → suspends ∧ (follows → take ∧ rich) :=
  fun r => ⟨rest r,fun f => withoutAffairs rule people ⟨rest r,f⟩⟩

theorem governingWithSimplicity {G : Type}
    (guard changes wants stills calm quiet settled straight : G → Prop)
    (transform : ∀ g, guard g → changes g)
    (settle : ∀ g, changes g ∧ wants g → stills g)
    (plain : ∀ g, stills g → calm g)
    (peace : ∀ g, calm g → quiet g) (order : ∀ g, quiet g → settled g)
    (correct : ∀ g, stills g → straight g) :
    ∀ g, guard g → wants g → changes g ∧ settled g ∧ straight g := by
  intro g h w
  obtain ⟨t,k⟩ := settledOfItself guard changes wants stills calm quiet settled
    transform settle plain peace order g h
  obtain ⟨p,_,_,e⟩ := k w
  exact ⟨t,e,correct g p⟩

theorem absenceOfTheft {wuWei changes quiet correct free rule prosperous
    noDesire people plain reward theft : Prop}
    (transform : wuWei → changes) (rectify : quiet → correct) (take : free → rule)
    (prosper : free → prosperous) (follow : noDesire → people)
    (simplicity : people → plain) (without : people → reward → ¬ theft) :
    wuWei ∧ quiet ∧ free ∧ noDesire →
      changes ∧ correct ∧ prosperous ∧ plain ∧ (reward → ¬ theft) := by
  intro h
  obtain ⟨_,c,z,f,p,b⟩ :=
    responsesOfThePeople transform rectify take prosper follow simplicity h
  exact ⟨c,z,f,b,without p⟩

theorem softGrip {soft grip quiet gentle grows : Prop} (harms : X → Prop)
    (hold : soft → grip) (rest : quiet → gentle)
    (safe : gentle → ¬ ∃ x, harms x) (whole : (¬ ∃ x, harms x) → grows) :
    soft ∧ quiet → grip ∧ grows :=
  fun h => ⟨hold h.1,whole (safe (rest h.2))⟩

theorem infantAndNurture {soft grip quiet gentle : Prop} (c : X) (harms : X → Prop)
    (hold : soft → grip) (rest : quiet → gentle)
    (safe : gentle → ¬ ∃ x, harms x) (whole : (¬ ∃ x, harms x) → a.matures c)
    (birth : ∀ x, ¬ a.blocks x → a.arises x)
    (sustenance : ∀ x, ¬ a.constrains x → a.fares x)
    (own : ∀ x, a.arises x → ¬ a.credit x)
    (rely : ∀ x, a.fares x → ¬ a.relies x)
    (grow : ∀ x, a.matures x → ¬ a.mastered x) :
    unhindered a c ∧ soft ∧ quiet → grip ∧ threeClauses a c := by
  rintro ⟨u,s,q⟩
  obtain ⟨g,m⟩ := softGrip harms hold rest safe whole ⟨s,q⟩
  exact ⟨g,growthWithoutMastery a birth sustenance own rely grow c u m⟩

theorem harmonyOfCrying {soft grip quiet gentle grows cries calm clear harmony : Prop}
    (harms : X → Prop) (hold : soft → grip) (rest : quiet → gentle)
    (safe : gentle → ¬ ∃ x, harms x) (whole : (¬ ∃ x, harms x) → grows)
    (voice : cries ∧ calm → clear) (sign : cries ∧ clear → harmony) :
    soft ∧ quiet ∧ cries ∧ calm → grip ∧ grows ∧ harmony := by
  rintro ⟨s,q,c,a⟩
  obtain ⟨g,t⟩ := softGrip harms hold rest safe whole ⟨s,q⟩
  exact ⟨g,t,sign ⟨c,voice ⟨c,a⟩⟩⟩

theorem harmonyAndConstancy {Zed K F W H D L M : Prop} (allows : X → Prop)
    (includes : K → ∀ x, r.constant x → allows x)
    (fair : (∀ x, allows x) → F) (whole : F → W) (heaven : W → H)
    (way : H → D) (lasts : D → L) (clear : K → M) (known : Zed → K) :
    Zed → M ∧ (¬ ∃ x, ¬ allows x) ∧ F ∧ L := by
  intro z
  have k := known z
  exact ⟨clear k,reachOfImpartiality r allows includes fair whole heaven way lasts k⟩

theorem returnAndHoldSoft {M C K safe aim small clear soft strong : Prop}
    (know : M → C) (keeps : C ∧ K → safe) (purpose : K → aim)
    (see : small → clear) (guard : soft → strong) :
    M ∧ K ∧ small ∧ soft → C ∧ safe ∧ aim ∧ clear ∧ strong := by
  rintro ⟨m,k,x,s⟩
  obtain ⟨c,f⟩ := keepingSourceAndEffects know keeps purpose m
  exact ⟨c,(f k).1,(f k).2,see x,guard s⟩

theorem gentlePassage {endless intact benefit : Prop} (passes : X → Prop)
    (all : ∀ x, passes x) (reach : endless) (unbroken : intact)
    (infer : (¬ ∃ x, ¬ passes x) ∧ endless ∧ intact → benefit) :
    benefit :=
  infer ⟨fun ⟨x,n⟩ => n (all x),reach,unbroken⟩

theorem upholdingRule (one achieved abandon reside lost : X → Prop)
    (obtainBy : ∀ x, one x → achieved x)
    (rely : ∀ x, achieved x ∧ abandon x → reside x)
    (loss : ∀ x, reside x → lost x) (king : X) (h : one king)
    {status risk : Prop} (alone : status → abandon king)
    (fear : abandon king → risk) :
    achieved king ∧ (status → lost king ∧ risk) := by
  obtain ⟨upright,ifLeft⟩ :=
    losingTheSource one achieved abandon reside lost obtainBy rely loss king h
  exact ⟨upright,fun s => ⟨ifLeft (alone s), fear (alone s)⟩⟩

theorem waterAndLowGround {low shunned helps yields near : Prop}
    (place : low) (avoided : low → shunned) (benefit : helps) (peace : yields)
    (close : helps ∧ yields ∧ shunned → near)
    (replace : X → Prop) (unique : ∀ x, ¬ replace x) :
    near ∧ ¬ ∃ x, replace x :=
  ⟨close ⟨benefit,peace,avoided place⟩,fun ⟨x,h⟩ => unique x h⟩

theorem loweringTheGreat {quiet able low defer gather join : Prop}
    (capacity : quiet → able) (flow : low → gather) (follow : defer → join) :
    quiet → able ∧ (low ∧ defer → gather ∧ join) :=
  fun q => ⟨capacity q,fun h => ⟨flow h.1,follow h.2⟩⟩

theorem receivingTheSmall {quiet able low defer gather join yieldSmall admit : Prop}
    (capacity : quiet → able) (flow : low → gather) (follow : defer → join)
    (receive : yieldSmall → admit) :
    quiet ∧ low ∧ defer ∧ yieldSmall → able ∧ gather ∧ join ∧ admit := by
  rintro ⟨q,l,d,s⟩
  obtain ⟨ability,both⟩ := loweringTheGreat capacity flow follow q
  exact ⟨ability,(both ⟨l,d⟩).1,(both ⟨l,d⟩).2,receive s⟩

theorem lowerWordsAndPerson {wishAbove wishFirst words behind above first light safe glad : Prop}
    (speak : wishAbove → words) (stay : wishFirst → behind)
    (burden : words ∧ above → light) (harm : behind ∧ first → safe)
    (welcome : light ∧ safe → glad) :
    wishAbove ∧ wishFirst → words ∧ behind ∧ (above ∧ first → glad) :=
  fun h => ⟨speak h.1,stay h.2,fun p =>
    welcome ⟨burden ⟨speak h.1,p.1⟩,harm ⟨stay h.2,p.2⟩⟩⟩

theorem behindAndInFront {wishAbove wishFirst words behind above first light safe glad : Prop}
    (speak : wishAbove → words) (stay : wishFirst → behind)
    (burden : words ∧ above → light) (harm : behind ∧ first → safe)
    (welcome : light ∧ safe → glad) (ahead : behind → first) :
    wishAbove ∧ wishFirst → words ∧ behind ∧ first ∧ (above → glad) := by
  intro h
  obtain ⟨l,b,w⟩ := lowerWordsAndPerson speak stay burden harm welcome h
  exact ⟨l,b,ahead b,fun a => w ⟨a,ahead b⟩⟩

theorem usingOthers (employ lower served : X → Prop)
    (lost : ∀ x, employ x ∧ ¬ lower x → ¬ served x) :
    (∀ x, employ x → served x) → ¬ ∃ x, employ x ∧ ¬ lower x :=
  fun all ⟨x,h⟩ => lost x h (all x h.1)

theorem lawsAndArms {free rule prosperous laws tactics : Prop}
    (take : free → rule) (prosper : free → prosperous)
    (fallsShort : laws → ¬ rule) (arms : laws → tactics) :
    (laws → tactics ∧ ¬ free) ∧ (free → prosperous ∧ ¬ laws) := by
  have both := withoutAffairs take prosper
  exact ⟨fun j => ⟨arms j,fun f => fallsShort j (both f).1⟩,
    fun f => ⟨(both f).2,fun j => fallsShort j (both f).1⟩⟩

theorem penaltiesAndForce {free rule prosperous laws tactics display lost : Prop}
    (take : free → rule) (prosper : free → prosperous)
    (fallsShort : laws → ¬ rule) (arms : laws → tactics) (harm : display → lost) :
    display ∧ laws → lost ∧ tactics ∧ ¬ free :=
  fun h => ⟨harm h.1,(lawsAndArms take prosper fallsShort arms).1 h.2⟩

theorem forceAndDecay {force abrupt astray ends hated win : Prop}
    (surge : force → abrupt) (loss : abrupt → astray) (stop : astray → ends)
    (aversion : force → hated) (fail : hated → ¬ win) :
    force → astray ∧ ends ∧ ¬ win :=
  fun f => ⟨loss (surge f),stop (loss (surge f)),fail (aversion f)⟩

theorem compassionAndGuard {kind battle pity win guard firm courage : Prop}
    (sharePain : kind ∧ battle → pity) (prevail : battle ∧ pity → win)
    (stand : kind ∧ guard → firm)
    (both : (battle → win) ∧ (guard → firm) → courage) :
    kind → (battle → pity ∧ win) ∧ (guard → firm) ∧ courage := by
  intro k
  have atWar := fun t => prevail ⟨t,sharePain ⟨k,t⟩⟩
  have atGuard := fun g => stand ⟨k,g⟩
  exact ⟨fun t => ⟨sharePain ⟨k,t⟩,atWar t⟩,atGuard,both ⟨atWar,atGuard⟩⟩

inductive Boast where
  | pride | brag | arrogance

theorem aidWithoutBoasting {aid credit lasting : Prop} (stop act : Boast → Prop)
    (injunction : ∀ i, aid → stop i) (kept : ∀ i, stop i → ¬ act i)
    (work : ¬ act .brag → credit) (good : ¬ act .pride → lasting) :
    aid → (∀ i, ¬ act i) ∧ credit ∧ lasting := by
  intro done
  have none := fun i => kept i (injunction i done)
  exact ⟨none,work (none .brag),good (none .pride)⟩

theorem compassionInBattle {force abrupt astray ends hated win clash sorrow care : Prop}
    (surge : force → abrupt) (loss : abrupt → astray) (stop : astray → ends)
    (aversion : force → hated) (fail : hated → ¬ win)
    (pity : clash ∧ sorrow → care) (prevail : clash ∧ care → win) :
    clash ∧ sorrow → care ∧ win ∧ ¬ force := by
  intro h
  have w := prevail ⟨h.1,pity h⟩
  exact ⟨pity h,w,fun f => (forceAndDecay surge loss stop aversion fail f).2.2 w⟩

theorem mourningAfterBattle {force abrupt astray ends hated win clash sorrow care
    ritual praise delight attain : Prop}
    (surge : force → abrupt) (loss : abrupt → astray) (stop : astray → ends)
    (aversion : force → hated) (fail : hated → ¬ win)
    (pity : clash ∧ sorrow → care) (prevail : clash ∧ care → win)
    (mourn : win → ritual) (rejoice : win ∧ praise → delight)
    (limit : delight → ¬ attain) :
    clash ∧ sorrow → win ∧ ¬ force ∧ ritual ∧ (praise → ¬ attain) := by
  intro h
  obtain ⟨_,w,n⟩ := compassionInBattle surge loss stop aversion fail pity prevail h
  exact ⟨w,n,mourn w,fun p => limit (rejoice ⟨w,p⟩)⟩

theorem lossInStoring {cherish store withheld hoarded attacks trouble cost loss : Prop}
    (close : cherish → withheld) (heap : store → hoarded)
    (crowd : withheld ∧ hoarded → attacks) (harm : attacks → trouble)
    (result : trouble → cost ∧ loss) :
    cherish ∧ store → (withheld ∧ hoarded) ∧ trouble ∧ cost ∧ loss := by
  intro h
  have p := And.intro (close h.1) (heap h.2)
  have r := harm (crowd p)
  exact ⟨p,r,result r⟩

theorem knowingEnough {enough stop retain rich honour safe lasting : Prop}
    (preserve : enough → retain) (wealth : retain → rich)
    (noShame : enough → honour) (secure : stop → safe)
    (last : honour ∧ safe → lasting) :
    enough ∧ stop → rich ∧ honour ∧ safe ∧ lasting :=
  fun h => ⟨wealth (preserve h.1),noShame h.1,secure h.2,last ⟨noShame h.1,secure h.2⟩⟩

theorem horsesInTheFields {enough stop retain rich honour safe lasting ordered
    exterior inner farm disordered neglect war : Prop}
    (preserve : enough → retain) (wealth : retain → rich)
    (noShame : enough → honour) (secure : stop → safe)
    (last : honour ∧ safe → lasting)
    (order : ordered → enough ∧ stop ∧ ¬ exterior ∧ inner)
    (returning : ¬ exterior ∧ inner → farm)
    (lack : disordered → exterior ∧ neglect) (breeding : exterior ∧ neglect → war) :
    (ordered → rich ∧ lasting ∧ farm) ∧ (disordered → war) := by
  refine ⟨?_,fun h => breeding (lack h)⟩
  intro h
  obtain ⟨k,s,n,i⟩ := order h
  obtain ⟨r,_,_,l⟩ := knowingEnough preserve wealth noShame secure last ⟨k,s⟩
  exact ⟨r,l,returning ⟨n,i⟩⟩

theorem namesAndStopping {office names ought relying loss stop safe : Prop}
    (set : office → names) (limit : names → ought)
    (misuse : relying → loss) (done : stop → safe) :
    office → names ∧ ought ∧ (stop → safe) ∧ (¬ loss → ¬ relying) :=
  fun h => ⟨set h,limit (set h),done,fun keep wrong => keep (misuse wrong)⟩

theorem toolsAndTravelling {tools body free home life stay : Prop}
    (care : tools → body ∧ free) (settle : body ∧ free → home ∧ life ∧ stay) :
    tools → free ∧ home ∧ life ∧ stay :=
  fun h => ⟨(care h).2,settle (care h)⟩

theorem knotsAndNeighbours {tools body free home life stay knots goods visible remain : Prop}
    (care : tools → body ∧ free) (settle : body ∧ free → home ∧ life ∧ stay)
    (village : tools ∧ knots ∧ goods) (near : visible) (visits : remain) :
    knots ∧ home ∧ goods ∧ stay ∧ visible ∧ remain := by
  obtain ⟨_,h,_,s⟩ := toolsAndTravelling care settle village.1
  exact ⟨village.2.1,h,village.2.2,s,near,visits⟩

theorem goodsAndDesire {wuWei changes quiet correct free rule prosperous
    noDesire people plain reward theft theftForReward resolve cheap : Prop}
    (transform : wuWei → changes) (rectify : quiet → correct) (take : free → rule)
    (prosper : free → prosperous) (follow : noDesire → people)
    (simplicity : people → plain) (without : people → reward → ¬ theftForReward)
    (wish : resolve → noDesire ∧ cheap) (avoid : cheap → ¬ theft) :
    wuWei ∧ quiet ∧ free ∧ resolve → plain ∧ ¬ theft ∧ (reward → ¬ theftForReward) := by
  rintro ⟨w,q,f,r⟩
  obtain ⟨p,c⟩ := wish r
  obtain ⟨_,_,_,b,n⟩ := absenceOfTheft transform rectify take prosper follow simplicity without ⟨w,q,f,p⟩
  exact ⟨b,avoid c,n⟩

theorem villageAndSimplicity {tools body free home life stayHome knots goods
    wantless people plain near remain reward theft : Prop}
    (care : tools → body ∧ free) (settle : body ∧ free → home ∧ life ∧ stayHome)
    (follow : wantless → people) (simplicity : people → plain)
    (stay : people ∧ near → remain) (without : people → reward → ¬ theft) :
    (tools ∧ knots ∧ goods) ∧ wantless ∧ near → knots ∧ home ∧ plain ∧ remain ∧
      (reward → ¬ theft) := by
  rintro ⟨a,w,v⟩
  have p := follow w
  obtain ⟨j,h,_,_,_,n⟩ := knotsAndNeighbours care settle a v (stay ⟨p,v⟩)
  exact ⟨j,h,simplicity p,n,without p⟩

theorem sourceOfPrecedence {wishAbove wishFirst words behind above first light safe glad
    known keep lasting preserve : Prop}
    (speak : wishAbove → words) (stay : wishFirst → behind)
    (burden : words ∧ above → light) (harm : behind ∧ first → safe)
    (welcome : light ∧ safe → glad) (ahead : behind → first)
    (know : behind → known) (keeps : known ∧ keep → lasting) (purpose : keep → preserve) :
    wishAbove ∧ wishFirst → behind ∧ first ∧ known ∧
      (above → glad) ∧ (keep → lasting ∧ preserve) := by
  intro h
  obtain ⟨_,b,f,g⟩ := behindAndInFront speak stay burden harm welcome ahead h
  obtain ⟨c,p⟩ := keepingSourceAndEffects know keeps purpose b
  exact ⟨b,f,c,g,p⟩

theorem sourceOfAchievement {aid lasting : Prop} (stop act : Boast → Prop)
    (complete abandon reside lose : Prop)
    (injunction : ∀ i, aid → stop i) (kept : ∀ i, stop i → ¬ act i)
    (work : ¬ act .brag → complete) (good : ¬ act .pride → lasting)
    (rely : complete ∧ abandon → reside) (loss : reside → lose) :
    aid → complete ∧ (abandon → lose) := by
  intro h
  have c := (aidWithoutBoasting stop act injunction kept work good h).2.1
  exact ⟨c,whenTheWorkIsDone rely loss c⟩

theorem victoryAndAid {force abrupt astray ends hated win clash sorrow care
    ritual praise delight attain aid lasting : Prop}
    (surge : force → abrupt) (loss : abrupt → astray) (stop : astray → ends)
    (aversion : force → hated) (fail : hated → ¬ win)
    (pity : clash ∧ sorrow → care) (prevail : clash ∧ care → win)
    (mourn : win → ritual) (rejoice : win ∧ praise → delight)
    (limit : delight → ¬ attain)
    (orders act : Boast → Prop) (complete abandon reside lose : Prop)
    (injunction : ∀ i, aid → orders i) (kept : ∀ i, orders i → ¬ act i)
    (work : ¬ act .brag → complete) (good : ¬ act .pride → lasting)
    (rely : complete ∧ abandon → reside) (failSource : reside → lose)
    (both : clash ∧ sorrow) :
    win ∧ ¬ force ∧ ritual ∧ (aid → complete ∧ (abandon → lose)) := by
  obtain ⟨w,n,r,_⟩ :=
    mourningAfterBattle surge loss stop aversion fail pity prevail mourn rejoice limit both
  exact ⟨w,n,r,sourceOfAchievement orders act complete abandon reside lose
    injunction kept work good rely failSource⟩

theorem whenCompassionPrevails {kind battle pity win guard firm courage
    ritual aid lasting : Prop}
    (sharePain : kind ∧ battle → pity) (prevail : battle ∧ pity → win)
    (stand : kind ∧ guard → firm)
    (both : (battle → win) ∧ (guard → firm) → courage)
    (mourn : win → ritual) (orders act : Boast → Prop)
    (complete abandon reside lose : Prop)
    (injunction : ∀ i, aid → orders i) (kept : ∀ i, orders i → ¬ act i)
    (work : ¬ act .brag → complete) (good : ¬ act .pride → lasting)
    (rely : complete ∧ abandon → reside) (failSource : reside → lose)
    (h : kind ∧ battle) :
    pity ∧ win ∧ ritual ∧ (aid → complete ∧ (abandon → lose)) := by
  obtain ⟨p,w⟩ := (compassionAndGuard sharePain prevail stand both h.1).1 h.2
  exact ⟨p,w,mourn w,sourceOfAchievement orders act complete abandon reside lose
    injunction kept work good rely failSource⟩

theorem divisionAndRule {office names ought relying loss stop safe
    separate different use rank : Prop}
    (set : office → names) (limit : names → ought)
    (misuse : relying → loss) (done : stop → safe)
    (scatter : separate → different) (appoint : use ∧ different → office)
    (distinguish : names → rank) :
    separate ∧ use → office ∧ rank ∧ ought ∧ (stop → safe) ∧ (¬ loss → ¬ relying) := by
  rintro ⟨s,a⟩
  have c := appoint ⟨a,scatter s⟩
  obtain ⟨n,z,f,g⟩ := namesAndStopping set limit misuse done c
  exact ⟨c,distinguish n,z,f,g⟩

theorem teacherAndResource (good teach aid use reject : X → Prop)
    {change together : Prop} (guide : ∀ x, good x → teach x)
    (learn : ∀ x, ¬ good x → aid x) (each : ∀ x, teach x ∨ aid x → use x)
    (keep : ∀ x, use x → ¬ reject x) (alter : (∀ x, teach x ∨ aid x) → change)
    (one : change → together) :
    (∀ x, use x) ∧ ¬ (∃ x, reject x) ∧ together := by
  have both : ∀ x, teach x ∨ aid x :=
    fun x => (Classical.em (good x)).imp (guide x) (learn x)
  have all := fun x => each x (both x)
  exact ⟨all,fun ⟨x,r⟩ => keep x (all x) r,one (alter both)⟩

theorem serviceThroughDeference (good teach aid use reject lower served strong heavy : X → Prop)
    {change together : Prop} (guide : ∀ x, good x → teach x)
    (learn : ∀ x, ¬ good x → aid x) (each : ∀ x, teach x ∨ aid x → use x)
    (keep : ∀ x, use x → ¬ reject x) (alter : (∀ x, teach x ∨ aid x) → change)
    (one : change → together) (lost : ∀ x, use x ∧ ¬ lower x → ¬ served x)
    (fit : ∀ x, strong x → heavy x) :
    ∀ x, strong x ∧ served x → heavy x ∧ use x ∧ lower x := by
  rintro x ⟨h,s⟩
  have u := (teacherAndResource good teach aid use reject guide learn each keep alter one).1 x
  have oneUse := usingOthers (fun y => y = x ∧ use y) lower served
    (fun y k => lost y ⟨k.1.2,k.2⟩) (fun y k => k.1.symm ▸ s)
  exact ⟨fit x h,u,Classical.byContradiction fun n => oneUse ⟨x,⟨rfl,u⟩,n⟩⟩

theorem skillAndStrength {Y : Type} (acts can : X → Y → Prop)
    (able : ∀ x y, acts x y → can x y) :
    ¬ ∃ x y, acts x y ∧ ¬ can x y :=
  fun ⟨x,y,a,n⟩ => n (able x y a)

theorem whereTheRiversGo {low flow king call : Prop} (place : low)
    (streams : low → flow) (beneath : low → king) (unbidden : ¬ call) :
    flow ∧ king ∧ ¬ (flow → call) :=
  ⟨streams place,beneath place,fun h => unbidden (h (streams place))⟩

theorem theReachOfTheSmall {quiet able low defer gather join yieldSmall admit
    getsAll keepsSelf drawsAll : Prop}
    (capacity : quiet → able) (flow : low → gather) (follow : defer → join)
    (receive : yieldSmall → admit) (large : defer → getsAll)
    (small : yieldSmall → keepsSelf ∧ ¬ drawsAll) :
    quiet ∧ low ∧ defer ∧ yieldSmall → join ∧ admit ∧ getsAll ∧ keepsSelf ∧ ¬ drawsAll := by
  intro h
  obtain ⟨_,_,j,a⟩ := receivingTheSmall capacity flow follow receive h
  exact ⟨j,a,large h.2.2.1,small h.2.2.2⟩

inductive Below where
  | sea
  | greatState

theorem gatheringBelow (low gather : Below → Prop) (sea : low .sea → gather .sea)
    (great : low .greatState → gather .greatState) : ∀ t, low t → gather t := by
  intro t
  cases t with
  | sea => exact sea
  | greatState => exact great

theorem tributariesAndStates (low gather : Below → Prop)
    (sea : low .sea → gather .sea) (great : low .greatState → gather .greatState)
    {king call quiet able defer join yieldSmall admit : Prop} (place : low .sea)
    (beneath : low .sea → king) (unbidden : ¬ call)
    (capacity : quiet → able) (follow : defer → join) (receive : yieldSmall → admit) :
    gather .sea ∧ king ∧ ¬ (gather .sea → call) ∧
    (quiet ∧ low .greatState ∧ defer ∧ yieldSmall → able ∧ gather .greatState ∧ join ∧ admit) := by
  have flows := gatheringBelow low gather sea great
  obtain ⟨water,k,no⟩ := whereTheRiversGo place (flows .sea) beneath unbidden
  exact ⟨water,k,no,receivingTheSmall capacity (flows .greatState) follow receive⟩

theorem fromTheValleys {low flow king call wishAbove wishFirst words behind above first light safe glad : Prop}
    (place : low) (streams : low → flow) (beneath : low → king) (unbidden : ¬ call)
    (lesson : low ∧ king → (wishAbove → words) ∧ (wishFirst → behind))
    (burden : words ∧ above → light) (harm : behind ∧ first → safe)
    (welcome : light ∧ safe → glad) :
    wishAbove ∧ wishFirst → words ∧ behind ∧ (above ∧ first → glad) := by
  have k := (whereTheRiversGo place streams beneath unbidden).2.1
  exact lowerWordsAndPerson (lesson ⟨place,k⟩).1 (lesson ⟨place,k⟩).2 burden harm welcome

theorem theTaxAndThePeople {tax work life hunger difficult death : Prop}
    (food : tax → hunger) (rule : work → difficult) (risk : life → death) :
    (¬ hunger → ¬ tax) ∧ (¬ difficult → ¬ work) ∧ (¬ death → ¬ life) :=
  ⟨fun n t => n (food t),fun n w => n (rule w),fun n l => n (risk l)⟩

theorem tricksAndEvasions {incite prevent know stirred evade subtle increase many hard : Prop}
    (move : incite → stirred) (escape : stirred ∧ prevent ∧ know → evade)
    (plan : evade → subtle) (grow : subtle → increase) (rule : many → hard) :
    incite ∧ prevent ∧ know → evade ∧ increase ∧ (many → hard) := by
  rintro ⟨a,b,c⟩
  have e := escape ⟨move a,b,c⟩
  exact ⟨e,grow (plan e),rule⟩

theorem whatCunningStirs {incite prevent know stirred evade subtle increase many hard
    tax work life hunger death tricks evil : Prop}
    (move : incite → stirred) (escape : stirred ∧ prevent ∧ know → evade)
    (plan : evade → subtle) (grow : subtle → increase) (rule : many → hard)
    (food : tax → hunger) (burden : work → hard) (risk : life → death)
    (classify : increase → tricks) (follows : tricks → evil) (action : incite → work) :
    (incite ∧ prevent ∧ know → evil) ∧ (¬ hard → ¬ incite) :=
  ⟨fun h => follows (classify ((tricksAndEvasions move escape plan grow rule h).2.1)),
   fun n i => (theTaxAndThePeople food burden risk).2.1 n (action i)⟩

theorem closingTheSource {close free without guard rule rich : Prop}
    (still : close → free) (secure : close → without) (keep : without → guard)
    (take : free → rule) (prosper : free → rich) :
    close → guard ∧ rule ∧ rich :=
  fun b => ⟨keep (secure b),withoutAffairs take prosper (still b)⟩

theorem theConstantPattern {know virtue deep far returnTrue accord : Prop}
    (name : know → virtue) (reach : virtue → deep ∧ far ∧ returnTrue)
    (order : returnTrue → accord) :
    know → virtue ∧ deep ∧ far ∧ accord := by
  intro k
  have v := name k
  obtain ⟨d,f,r⟩ := reach v
  exact ⟨v,d,f,order r⟩

inductive FiveWorks where
  | walking | speech | reckoning | closing | binding

theorem followingTheirNatures (good refrain follow impose : FiveWorks → Prop)
    (sense : ∀ x, good x → refrain x ∧ follow x ∧ ¬ impose x) :
    ¬ ∃ x, good x ∧ impose x :=
  fun ⟨x,g,i⟩ => (sense x g).2.2 i

theorem careBeforeCompletion {act fail hold lose care : Prop}
    (force : act → fail) (guard : care → ¬ fail) (seize : hold → lose) :
    (care → ¬ fail ∧ ¬ act) ∧ (¬ lose → ¬ hold) :=
  ⟨fun s => ⟨guard s,fun a => guard s (force a)⟩,fun n e => n (seize e)⟩

theorem aidWithoutStarting {force failure hold lose careful aid rescue kept things allKept : Prop}
    (act : force → failure) (guard : careful → ¬ failure) (seize : hold → lose)
    (begin : aid ∧ ¬ force → rescue) (help : rescue → kept) (save : things → allKept) :
    (careful ∧ aid → kept) ∧ (careful ∧ aid ∧ things → kept ∧ allKept) := by
  have people : careful ∧ aid → kept := fun h =>
    help (begin ⟨h.2,((careBeforeCompletion act guard seize).1 h.1).2⟩)
  exact ⟨people,fun h => ⟨people ⟨h.1,h.2.1⟩,save h.2.2⟩⟩

theorem withoutBlocking (aid : X → Prop)
    (help : ∀ x, aid x → ¬ a.blocks x ∧ ¬ a.constrains x)
    (birth : ∀ x, ¬ a.blocks x → a.arises x)
    (sustenance : ∀ x, ¬ a.constrains x → a.fares x)
    (own : ∀ x, a.arises x → ¬ a.credit x)
    (rely : ∀ x, a.fares x → ¬ a.relies x) :
    ∀ x, aid x → (a.arises x ∧ ¬ a.credit x) ∧ (a.fares x ∧ ¬ a.relies x) := by
  intro x h
  obtain ⟨u,v⟩ := help x h
  exact noClaim a birth sustenance own rely x (fun s => s.elim u v)

theorem theirOwnAbilities (good teach aid use reject lower served strong heavy : X → Prop)
    {change together : Prop} (guide : ∀ x, good x → teach x)
    (learn : ∀ x, ¬ good x → aid x) (each : ∀ x, teach x ∨ aid x → use x)
    (keep : ∀ x, use x → ¬ reject x) (alter : (∀ x, teach x ∨ aid x) → change)
    (one : change → together) (lost : ∀ x, use x ∧ ¬ lower x → ¬ served x)
    (fit : ∀ x, strong x → heavy x) {Y : Type} (acts can : X → Y → Prop)
    (able : ∀ x y, acts x y → can x y) :
    ∀ x y, strong x ∧ served x ∧ acts x y → heavy x ∧ can x y ∧ lower x := by
  rintro x y ⟨h,s,t⟩
  obtain ⟨w,_,l⟩ := serviceThroughDeference good teach aid use reject lower served strong heavy
    guide learn each keep alter one lost fit x ⟨h,s⟩
  exact ⟨w,Classical.byContradiction fun n => skillAndStrength acts can able ⟨x,y,t,n⟩,l⟩

theorem withoutInspection {incite prevent know stirred evade subtle increase many hard
    hide inspectNone seekNone respond genuine : Prop}
    (move : incite → stirred) (escape : stirred ∧ prevent ∧ know → evade)
    (plan : evade → subtle) (grow : subtle → increase) (rule : many → hard)
    (specific : evade → hide) (leave : inspectNone → ¬ hide) (ask : seekNone → ¬ respond)
    (openUp : ¬ hide ∧ ¬ respond → genuine) :
    inspectNone → ¬ (incite ∧ prevent ∧ know) ∧ (seekNone → genuine) :=
  fun h => ⟨fun z => leave h (specific (tricksAndEvasions move escape plan grow rule z).1),
    fun b => openUp ⟨leave h,ask b⟩⟩

theorem eachDoingTheirPart {incite prevent know stirred evade subtle increase many hard
    hide inspectNone seekNone respond genuine : Prop}
    (move : incite → stirred) (escape : stirred ∧ prevent ∧ know → evade)
    (plan : evade → subtle) (grow : subtle → increase) (rule : many → hard)
    (specific : evade → hide) (leave : inspectNone → ¬ hide) (ask : seekNone → ¬ respond)
    (openUp : ¬ hide ∧ ¬ respond → genuine)
    (good teach aid use reject lower served strong heavy : X → Prop)
    {change together : Prop} (guide : ∀ x, good x → teach x)
    (learn : ∀ x, ¬ good x → aid x) (each : ∀ x, teach x ∨ aid x → use x)
    (keep : ∀ x, use x → ¬ reject x) (alter : (∀ x, teach x ∨ aid x) → change)
    (one : change → together) (lost : ∀ x, use x ∧ ¬ lower x → ¬ served x)
    (fit : ∀ x, strong x → heavy x) {Y : Type} (acts can : X → Y → Prop)
    (able : genuine → ∀ x y, acts x y → can x y) :
    inspectNone ∧ seekNone → ∀ x y, strong x ∧ served x ∧ acts x y → heavy x ∧ can x y ∧ lower x := by
  rintro ⟨a,b⟩
  have t := (withoutInspection move escape plan grow rule specific leave ask openUp a).2 b
  exact theirOwnAbilities good teach aid use reject lower served strong heavy guide learn each
    keep alter one lost fit acts can (able t)

theorem takingAfterOthers {incite prevent know stirred evade subtle increase many hard
    hide inspectNone seekNone respond genuine : Prop}
    (move : incite → stirred) (escape : stirred ∧ prevent ∧ know → evade)
    (plan : evade → subtle) (grow : subtle → increase) (rule : many → hard)
    (specific : evade → hide) (leave : inspectNone → ¬ hide) (ask : seekNone → ¬ respond)
    (openUp : ¬ hide ∧ ¬ respond → genuine)
    {hearts follows realm rich : Prop} (follow : hearts → follows)
    (take : follows → realm) (prosper : follows → rich) :
    hearts ∧ inspectNone ∧ seekNone → realm ∧ rich ∧ genuine ∧ ¬ (incite ∧ prevent ∧ know) := by
  rintro ⟨c,a,b⟩
  obtain ⟨r,f⟩ := withoutAffairs take prosper (follow c)
  obtain ⟨n,t⟩ := withoutInspection move escape plan grow rule specific leave ask openUp a
  exact ⟨r,f,t b,n⟩

theorem actsThatOriginateAbove {incite prevent know stirred evade subtle increase many hard
    tax work life hunger death tricks evil : Prop}
    (move : incite → stirred) (escape : stirred ∧ prevent ∧ know → evade)
    (plan : evade → subtle) (grow : subtle → increase) (rule : many → hard)
    (food : tax → hunger) (burden : work → hard) (risk : life → death)
    (classify : increase → tricks) (follows : tricks → evil) (action : incite → work)
    {busy take free rich : Prop} (realm : free → take) (prosper : free → rich) (selfMade : incite → busy) (cannot : busy → ¬ take) :
    incite ∧ prevent ∧ know → evil ∧ hard ∧ ¬ take ∧ ¬ free := by
  intro h
  obtain ⟨rise,n⟩ := whatCunningStirs move escape plan grow rule food burden risk classify follows action
  have lost := cannot (selfMade h.1)
  exact ⟨rise h,Classical.byContradiction fun b => n b h.1,lost,
    fun f => lost (withoutAffairs realm prosper f).1⟩

theorem theUnseenSource {know virtue deep far returnTrue accord unseen : Prop}
    (name : know → virtue) (reach : virtue → deep ∧ far ∧ returnTrue)
    (order : returnTrue → accord) (gloss : virtue → unseen) :
    know → unseen ∧ deep ∧ far ∧ accord := by
  intro k
  obtain ⟨v,d,f,s⟩ := theConstantPattern name reach order k
  exact ⟨gloss v,d,f,s⟩

theorem theBentBow (high low lower raise excess lack reduce supply : X → Prop)
    (a : ∀ x, high x → lower x) (b : ∀ x, low x → raise x)
    (c : ∀ x, excess x → reduce x) (d : ∀ x, lack x → supply x) :
    ∀ x y, (high x ∧ low y → lower x ∧ raise y) ∧
      (excess x ∧ lack y → reduce x ∧ supply y) :=
  fun x y => ⟨fun h => ⟨a x h.1,b y h.2⟩,fun h => ⟨c x h.1,d y h.2⟩⟩

theorem anExcessForAll {offer way inAccord impartial particular equalise : Prop}
    (onlyWay : offer → way) (share : offer → equalise) (accord : equalise → inAccord)
    (withoutSelf : inAccord → impartial) (limit : particular → ¬ equalise) :
    offer → way ∧ inAccord ∧ impartial ∧ ¬ particular := by
  intro p
  have q := share p
  exact ⟨onlyWay p, accord q,withoutSelf (accord q),fun c => limit c q⟩

theorem whatGrowsWhenGiven {offer way inAccord impartial particular equalise work give respected joined : Prop}
    (onlyWay : offer → way) (share : offer → equalise) (accord : equalise → inAccord)
    (withoutSelf : inAccord → impartial) (limit : particular → ¬ equalise)
    (forOthers : work → respected) (gift : give → joined) :
    offer → way ∧ impartial ∧ (give → joined) ∧ (work ∧ give → respected ∧ joined) := by
  intro p
  obtain ⟨d,_,n,_⟩ := anExcessForAll onlyWay share accord withoutSelf limit p
  exact ⟨d,n,gift,fun h => ⟨forOthers h.1,gift h.2⟩⟩

theorem theWorkThatRemains {complete abandon reside follow arising remains : Prop}
    (rely : complete ∧ abandon → reside) (byIt : follow → arising)
    (theirs : arising → complete ∧ ¬ reside) (stay : ¬ reside → remains) :
    follow → complete ∧ ¬ abandon ∧ remains := by
  intro h
  obtain ⟨c,n⟩ := theirs (byIt h)
  exact ⟨c,fun a => n (rely ⟨c,a⟩),stay n⟩

theorem aWayWithoutTracks (good refrain follow impose : FiveWorks → Prop)
    (sense : ∀ x, good x → refrain x ∧ follow x ∧ ¬ impose x)
    {arrive trace : Prop} (walk : follow .walking ∧ refrain .walking → arrive ∧ ¬ trace) :
    good .walking → arrive ∧ ¬ trace ∧ ¬ impose .walking := by
  intro h
  have a := sense .walking h
  have z := walk ⟨a.2.1,a.1⟩
  exact ⟨z.1,z.2,fun i => followingTheirNatures good refrain follow impose sense ⟨_,h,i⟩⟩

theorem aWordAndACount (good refrain follow impose : FiveWorks → Prop)
    (sense : ∀ x, good x → refrain x ∧ follow x ∧ ¬ impose x)
    {whole flaw number sticks : Prop} (plain : refrain .speech → whole)
    (faultless : follow .speech ∧ whole → ¬ flaw)
    (count : follow .reckoning → number) (noForm : number → ¬ sticks) :
    (good .speech → whole ∧ ¬ flaw) ∧ (good .reckoning → number ∧ ¬ sticks) := by
  constructor
  · intro h
    obtain ⟨u,v,_⟩ := sense .speech h
    exact ⟨plain u,faultless ⟨v,plain u⟩⟩
  · intro h
    have c := count (sense .reckoning h).2.1
    exact ⟨c,noForm c⟩

theorem closingAndBinding (good refrain follow impose : FiveWorks → Prop)
    (sense : ∀ x, good x → refrain x ∧ follow x ∧ ¬ impose x)
    (device undo : FiveWorks → Prop)
    (secure : ∀ x, x = .closing ∨ x = .binding → follow x ∧ refrain x → ¬ device x ∧ ¬ undo x) :
    ∀ x, x = .closing ∨ x = .binding → good x → ¬ device x ∧ ¬ undo x ∧ ¬ impose x := by
  intro x pair g
  obtain ⟨r,f,i⟩ := sense x g
  have h := secure x pair ⟨f,r⟩
  exact ⟨h.1,h.2,i⟩

theorem teachingWithoutExclusion {force failure hold lose careful help rescue things kept : Prop}
    (act : force → failure) (guard : careful → ¬ failure) (seize : hold → lose)
    (begin : help ∧ ¬ force → rescue)
    (good teach aid use reject : X → Prop)
    (save : rescue → ¬ ∃ x, reject x) (allThings : things → kept)
    {change together : Prop} (guide : ∀ x, good x → teach x)
    (learn : ∀ x, ¬ good x → aid x) (each : ∀ x, teach x ∨ aid x → use x)
    (keep : ∀ x, use x → ¬ reject x) (alter : (∀ x, teach x ∨ aid x) → change)
    (one : change → together) (s : careful) (a' : help) :
    ∀ x, ¬ good x → aid x ∧ use x ∧ ¬ reject x := by
  have none := (aidWithoutStarting act guard seize begin save allThings).1 ⟨s,a'⟩
  have used := (teacherAndResource good teach aid use reject guide learn each keep alter one).1
  exact fun x h => ⟨learn _ h,used x,fun r => none ⟨x,r⟩⟩

theorem resentmentAfterAccord {breach arrived harmonise hurt left : Prop}
    (cause : breach → arrived) (wound : arrived ∧ harmonise → hurt)
    (remains : hurt → left) :
    (breach ∧ harmonise → hurt ∧ left) ∧ (arrived ∧ harmonise → left) := by
  refine ⟨?_,fun h => remains (wound h)⟩
  intro h
  have a := wound ⟨cause h.1,h.2⟩
  exact ⟨a,remains a⟩

theorem attendingToTheTally {virtue tally prevents charges : Prop}
    (care : virtue → tally) (work : tally → prevents ∧ ¬ charges) :
    (virtue → prevents ∧ ¬ charges) ∧ (charges → ¬ virtue) :=
  ⟨fun v => work (care v),fun h v => (work (care v)).2 h⟩

theorem virtueAndTheTally {know virtue deep far returnTrue accord worthy unknown
    tally prevents charges : Prop}
    (name : know → virtue) (reach : virtue → deep ∧ far ∧ returnTrue)
    (order : returnTrue → accord) (gloss : virtue → worthy ∧ unknown)
    (care : worthy → tally) (work : tally → prevents ∧ ¬ charges) :
    know → accord ∧ prevents ∧ ¬ charges := by
  intro h
  obtain ⟨w,_,_,s⟩ := theUnseenSource name reach order gloss h
  exact ⟨s,(attendingToTheTally care work).1 w.1⟩

theorem theLowPlaceOfWater {low shunned helps yields near flow king call : Prop}
    (place : low) (avoided : low → shunned) (benefit : helps) (peace : yields)
    (close : helps ∧ yields ∧ shunned → near)
    (replace : X → Prop) (unique : ∀ x, ¬ replace x)
    (streams : low → flow) (beneath : low → king) (unbidden : ¬ call) :
    near ∧ flow ∧ king ∧ ¬ (flow → call) :=
  ⟨(waterAndLowGround place avoided benefit peace close replace unique).1,
   whereTheRiversGo place streams beneath unbidden⟩

theorem givingWhereThereIsLack (high low lower raise excess lack reduce supply : X → Prop)
    (a : ∀ x, high x → lower x) (b : ∀ x, low x → raise x)
    {equalise : Prop} (c : equalise → ∀ x, excess x → reduce x)
    (d : equalise → ∀ x, lack x → supply x) (act : equalise) :
    ∀ x y, excess x ∧ lack y → reduce x ∧ supply y :=
  fun x y => (theBentBow high low lower raise excess lack reduce supply a b (c act) (d act) x y).2

theorem theSurplusApplied (high low lower raise excess lack reduce supply : X → Prop)
    (a : ∀ x, high x → lower x) (b : ∀ x, low x → raise x)
    {offer way inAccord impartial particular equalise work give respected joined : Prop}
    (c : equalise → ∀ x, excess x → reduce x)
    (d : equalise → ∀ x, lack x → supply x)
    (onlyWay : offer → way) (share : offer → equalise) (accord : equalise → inAccord)
    (withoutSelf : inAccord → impartial) (limit : particular → ¬ equalise)
    (forOthers : work → respected) (gift : give → joined)
    (p : offer) :
    impartial ∧ ∀ x y, excess x ∧ lack y → reduce x ∧ supply y ∧ (give → joined) := by
  obtain ⟨_,n,t,_⟩ := whatGrowsWhenGiven onlyWay share accord withoutSelf limit forOthers gift p
  have h := givingWhereThereIsLack high low lower raise excess lack reduce supply a b c d (share p)
  exact ⟨n,fun x y e => ⟨(h x y e).1,(h x y e).2,t⟩⟩

theorem whatTheGiverDoesNotClaim (aid : X → Prop)
    (help : ∀ x, aid x → ¬ a.blocks x ∧ ¬ a.constrains x)
    (birth : ∀ x, ¬ a.blocks x → a.arises x)
    (sustenance : ∀ x, ¬ a.constrains x → a.fares x)
    (own : ∀ x, a.arises x → ¬ a.credit x)
    (rely : ∀ x, a.fares x → ¬ a.relies x)
    {complete abandon reside follow arising remains : Prop}
    (gives : complete ∧ abandon → reside) (byIt : follow → arising)
    (theirs : arising → complete ∧ ¬ reside) (stay : ¬ reside → remains)
    (x : X) (use : follow) (h : aid x) :
    a.fares x ∧ ¬ a.relies x ∧ complete ∧ ¬ abandon ∧ remains := by
  have f := (withoutBlocking a aid help birth sustenance own rely x h).2
  exact ⟨f.1,f.2,theWorkThatRemains gives byIt theirs stay use⟩

end Synthesis.Daodejing
