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

theorem whenTheWorkIsDone {complete abandon reside : Prop}
    (rely : complete ∧ abandon → reside) :
    complete → (¬ reside → ¬ abandon) ∧ (∀ {lose : Prop}, (reside → lose) → abandon → lose) :=
  fun c => ⟨fun n a => n (rely ⟨c,a⟩),fun loss a => loss (rely ⟨c,a⟩)⟩

-- Each instance in chapter 39 has its own achievement.
theorem losingTheSource (one achieved abandon reside lost : X → Prop)
    (obtainBy : ∀ x, one x → achieved x)
    (rely : ∀ x, achieved x ∧ abandon x → reside x)
    (loss : ∀ x, reside x → lost x) :
    ∀ x, one x → achieved x ∧ (abandon x → lost x) :=
  fun x h => ⟨obtainBy x h,(whenTheWorkIsDone (rely x) (obtainBy x h)).2 (loss x)⟩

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

structure Sound (S : Type) where
  sounds : S → Prop
  partialTone : S → Prop
  unifies : S → Prop
  great : S → Prop
  split : ∀ s, sounds s → partialTone s
  limited : ∀ s, partialTone s → ¬ unifies s
  embraces : ∀ s, great s → unifies s

theorem particularSound {S : Type} (t : Sound S) :
    ∀ s, t.sounds s → ¬ t.unifies s ∧ ¬ t.great s := by
  intro s h
  have n := t.limited s (t.split s h)
  exact ⟨n,fun g => n (t.embraces s g)⟩

variable (t : Sound (Fin 5))

theorem heardInTheFive {arrives impartial : Prop}
    (heard : (∀ s, t.sounds s) ∧ impartial → arrives) :
    (∀ s, t.sounds s) ∧ impartial → arrives ∧ ∀ s, ¬ t.great s :=
  fun h => ⟨heard h,fun s => (particularSound t s (h.1 s)).2⟩

theorem customThroughSound {arrives impartial useGreat changes unmarked : Prop}
    (heard : (∀ s, t.sounds s) ∧ impartial → arrives)
    (use : useGreat → changes)
    (indistinct : arrives ∧ changes → unmarked) :
    (∀ s, t.sounds s) ∧ impartial ∧ useGreat →
      (∀ s, ¬ t.great s) ∧ arrives ∧ changes ∧ unmarked := by
  rintro ⟨each,attention,used⟩
  obtain ⟨here,none⟩ := heardInTheFive t heard ⟨each,attention⟩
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
    (showing : (∀ i, shaped i) ∧ noMaster → manifest)
    (draws : holds → go) (remains : manifest ∧ go → stay) :
    (∀ i, shaped i) ∧ noMaster ∧ holds → go ∧ stay := by
  rintro ⟨all,n,h⟩
  have m := showing ⟨all,n⟩
  exact ⟨draws h,remains ⟨m,draws h⟩⟩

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

theorem designation (names : M → Z → Prop) (shaped : Z → Prop) (d : Z)
    (fromIt : X → Z → Prop) (calledDao : Z → Prop)
    (form : ∀ m z, names m z → shaped z)
    (shapeless : ¬ shaped d) (source : ∀ x, fromIt x d)
    (call : (∀ x, fromIt x d) → calledDao d) :
    calledDao d ∧ ¬ ∃ m, names m d := by
  refine ⟨call source,?_⟩
  rintro ⟨m,h⟩
  exact shapeless (form m d h)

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
    (cart : benefit .cart)
    {receive gather : Prop} (accept : useEmpty .cart → receive)
    (together : receive → gather) :
    useEmpty .cart ∧ receive ∧ gather := by
  have h := rule .cart cart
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
    (rule : follows → take)
    (people : follows → rich) :
    returns ∧ follows → suspends ∧ take ∧ rich :=
  fun h => ⟨rest h.1,withoutAffairs rule people h.2⟩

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

theorem absenceOfTheft {noDesire people plain reward theft : Prop}
    (follow : noDesire → people) (simplicity : people → plain)
    (without : people → reward → ¬ theft) :
    noDesire → plain ∧ (reward → ¬ theft) :=
  fun h => ⟨simplicity (follow h),without (follow h)⟩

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
    (avoided : low → shunned) (close : helps ∧ yields ∧ shunned → near) :
    low ∧ helps ∧ yields → near :=
  fun h => close ⟨h.2.1,h.2.2,avoided h.1⟩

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

theorem lowerWordsAndPerson {wishAbove wishFirst needWords needBehind complies words behind above first light safe glad : Prop}
    (speak : wishAbove → needWords) (stay : wishFirst → needBehind)
    (says : complies ∧ needWords → words) (takesPlace : complies ∧ needBehind → behind)
    (burden : words ∧ above → light) (harm : behind ∧ first → safe)
    (welcome : light ∧ safe → glad) :
    wishAbove ∧ wishFirst ∧ complies → words ∧ behind ∧ (above ∧ first → glad) :=
  fun ⟨u,v,a⟩ =>
    let l := says ⟨a,speak u⟩
    let b := takesPlace ⟨a,stay v⟩
    ⟨l,b,fun p => welcome ⟨burden ⟨l,p.1⟩,harm ⟨b,p.2⟩⟩⟩

theorem behindAndInFront {wishAbove wishFirst needWords needBehind complies words behind above first light safe glad : Prop}
    (speak : wishAbove → needWords) (stay : wishFirst → needBehind)
    (says : complies ∧ needWords → words) (takesPlace : complies ∧ needBehind → behind)
    (burden : words ∧ above → light) (harm : behind ∧ first → safe)
    (welcome : light ∧ safe → glad) (ahead : behind → first) :
    wishAbove ∧ wishFirst ∧ complies → words ∧ behind ∧ first ∧ (above → glad) := by
  intro h
  obtain ⟨l,b,w⟩ := lowerWordsAndPerson speak stay says takesPlace burden harm welcome h
  exact ⟨l,b,ahead b,fun a => w ⟨a,ahead b⟩⟩

theorem usingOthers (employ lower served : X → Prop)
    (lost : ∀ x, employ x ∧ ¬ lower x → ¬ served x) :
    ∀ x, employ x ∧ served x → lower x :=
  fun x h => Classical.byContradiction fun n => lost x ⟨h.1,n⟩ h.2

theorem lawsAndArms {free rule laws tactics : Prop}
    (take : free → rule) (fallsShort : laws → ¬ rule) (arms : laws → tactics) :
    laws → tactics ∧ ¬ free :=
  fun j => ⟨arms j,fun f => fallsShort j (take f)⟩

inductive Aim where
  | contract | weaken | remove | take
def Aim.condition (expand strengthen raise give : Prop) : Aim → Prop
  | .contract => expand
  | .weaken => strengthen
  | .remove => raise
  | .take => give
theorem theFourInSubtleInsight (wants : Aim → Prop)
    {expand strengthen raise give : Prop}
    (a : wants .contract → expand) (b : wants .weaken → strengthen)
    (c : wants .remove → raise) (d : wants .take → give) :
    ¬ ∃ i, wants i ∧ ¬ Aim.condition expand strengthen raise give i := by
  rintro ⟨i,h,n⟩
  cases i with
  | contract => exact n (a h)
  | weaken => exact n (b h)
  | remove => exact n (c h)
  | take => exact n (d h)

theorem theDemandToExpand {want expand enough again restrained : Prop}
    (beginning : want → expand) (people : expand ∧ enough ∧ again → restrained) :
    want ∧ enough ∧ again → restrained :=
  fun h => people ⟨beginning h.1,h.2⟩

theorem theInstrumentOfTheState {display employ lost : Prop}
    (sense : display → employ) (loss : employ → lost) : display → lost :=
  fun h => loss (sense h)

theorem penaltiesAndForce {free rule laws tactics display employ lost : Prop}
    (take : free → rule)
    (fallsShort : laws → ¬ rule) (arms : laws → tactics)
    (sense : display → employ) (loss : employ → lost) :
    display ∧ laws → lost ∧ tactics ∧ ¬ free :=
  fun h => ⟨theInstrumentOfTheState sense loss h.1,lawsAndArms take fallsShort arms h.2⟩

theorem forceAndDecay {force abrupt astray ends hated win : Prop}
    (surge : force → abrupt) (loss : abrupt → astray) (stop : astray → ends)
    (aversion : force → hated) (fail : hated → ¬ win) :
    force → astray ∧ ends ∧ ¬ win :=
  fun f => ⟨loss (surge f),stop (loss (surge f)),fail (aversion f)⟩

theorem compassionAndGuard {kind battle pity win guard firm courage : Prop}
    (sharePain : kind ∧ battle → pity) (prevail : battle ∧ pity → win)
    (stand : kind ∧ guard → firm)
    (both : kind ∧ (battle → win) ∧ (guard → firm) → courage) :
    kind → (battle → pity ∧ win) ∧ (guard → firm) ∧ courage := by
  intro k
  have atWar := fun t => prevail ⟨t,sharePain ⟨k,t⟩⟩
  have atGuard := fun g => stand ⟨k,g⟩
  exact ⟨fun t => ⟨sharePain ⟨k,t⟩,atWar t⟩,atGuard,both ⟨k,atWar,atGuard⟩⟩

inductive Boast where
  | pride | brag | arrogance

theorem aidWithoutBoasting {aid credit lasting : Prop} (stop act : Boast → Prop)
    (injunction : ∀ i, aid → stop i) (kept : ∀ i, stop i → ¬ act i)
    (work : ¬ act .brag → credit) (good : ¬ act .pride → lasting) :
    aid → (∀ i, ¬ act i) ∧ credit ∧ lasting := by
  intro done
  have none := fun i => kept i (injunction i done)
  exact ⟨none,work (none .brag),good (none .pride)⟩

theorem compassionInBattle {force hated win clash sorrow care : Prop}
    (aversion : force → hated) (fail : hated → ¬ win)
    (pity : clash ∧ sorrow → care) (prevail : clash ∧ care → win) :
    clash ∧ sorrow → care ∧ win ∧ ¬ force := by
  intro h
  have w := prevail ⟨h.1,pity h⟩
  exact ⟨pity h,w,fun f => fail (aversion f) w⟩

theorem mourningAfterBattle {force hated win clash sorrow care
    ritual praise delight attain : Prop}
    (aversion : force → hated) (fail : hated → ¬ win)
    (pity : clash ∧ sorrow → care) (prevail : clash ∧ care → win)
    (mourn : win → ritual) (rejoice : win ∧ praise → delight)
    (limit : delight → ¬ attain) :
    clash ∧ sorrow → win ∧ ¬ force ∧ ritual ∧ (praise → ¬ attain) := by
  intro h
  obtain ⟨_,w,n⟩ := compassionInBattle aversion fail pity prevail h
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
    exterior allSeek inner farm disordered neglect war : Prop}
    (preserve : enough → retain) (wealth : retain → rich)
    (noShame : enough → honour) (secure : stop → safe)
    (last : honour ∧ safe → lasting)
    (order : ordered → enough ∧ stop ∧ ¬ exterior ∧ inner)
    (returning : ¬ exterior ∧ inner → farm)
    (lack : disordered → allSeek ∧ neglect) (breeding : allSeek ∧ neglect → war) :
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

theorem goodsAndDesire {noDesire people plain reward theft theftForReward resolve cheap : Prop}
    (follow : noDesire → people) (simplicity : people → plain)
    (without : people → reward → ¬ theftForReward)
    (wish : resolve → noDesire ∧ cheap) (avoid : cheap → ¬ theft) :
    resolve → plain ∧ ¬ theft ∧ (reward → ¬ theftForReward) := by
  intro h
  obtain ⟨p,c⟩ := wish h
  obtain ⟨b,n⟩ := absenceOfTheft follow simplicity without p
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

theorem sourceOfPrecedence {wishAbove wishFirst needWords needBehind complies words behind above first light safe glad
    knows ravine returnOfThings virtue infant : Prop}
    (speak : wishAbove → needWords) (stay : wishFirst → needBehind)
    (says : complies ∧ needWords → words) (takesPlace : complies ∧ needBehind → behind)
    (burden : words ∧ above → light) (harm : behind ∧ first → safe)
    (welcome : light ∧ safe → glad) (ahead : behind → first)
    (stream : knows ∧ behind → ravine) (again : ravine → returnOfThings ∧ virtue ∧ infant) :
    wishAbove ∧ wishFirst ∧ complies → first ∧ (above → glad) ∧
      (knows → ravine ∧ returnOfThings ∧ virtue ∧ infant) := by
  intro h
  obtain ⟨_,b,f,g⟩ := behindAndInFront speak stay says takesPlace burden harm welcome ahead h
  refine ⟨f,g,?_⟩
  intro z
  have x := stream ⟨z,b⟩
  exact ⟨x,again x⟩

theorem sourceOfAchievement {aid : Prop} (stop act : Boast → Prop)
    (complete abandon reside lose : Prop)
    (injunction : ∀ i, aid → stop i) (kept : ∀ i, stop i → ¬ act i)
    (work : ¬ act .brag → complete)
    (rely : complete ∧ abandon → reside) (loss : reside → lose) :
    aid → complete ∧ (abandon → lose) := by
  intro h
  have c := work (kept .brag (injunction .brag h))
  exact ⟨c,(whenTheWorkIsDone rely c).2 loss⟩

theorem victoryAndAid {force hated win clash sorrow care
    ritual aid : Prop}
    (aversion : force → hated) (fail : hated → ¬ win)
    (pity : clash ∧ sorrow → care) (prevail : clash ∧ care → win)
    (mourn : win → ritual)
    (orders act : Boast → Prop) (complete abandon reside lose : Prop)
    (injunction : ∀ i, aid → orders i) (kept : ∀ i, orders i → ¬ act i)
    (work : ¬ act .brag → complete)
    (rely : complete ∧ abandon → reside) (failSource : reside → lose)
    (both : clash ∧ sorrow) :
    win ∧ ¬ force ∧ ritual ∧ (aid → complete ∧ (abandon → lose)) := by
  obtain ⟨_,w,n⟩ := compassionInBattle aversion fail pity prevail both
  exact ⟨w,n,mourn w,sourceOfAchievement orders act complete abandon reside lose
    injunction kept work rely failSource⟩

theorem whenCompassionPrevails {kind battle pity win
    ritual aid : Prop}
    (sharePain : kind ∧ battle → pity) (prevail : battle ∧ pity → win)
    (mourn : win → ritual) (orders act : Boast → Prop)
    (complete abandon reside lose : Prop)
    (injunction : ∀ i, aid → orders i) (kept : ∀ i, orders i → ¬ act i)
    (work : ¬ act .brag → complete)
    (rely : complete ∧ abandon → reside) (failSource : reside → lose)
    (h : kind ∧ battle) :
    pity ∧ win ∧ ritual ∧ (aid → complete ∧ (abandon → lose)) := by
  have p := sharePain h
  have w := prevail ⟨h.2,p⟩
  exact ⟨p,w,mourn w,sourceOfAchievement orders act complete abandon reside lose
    injunction kept work rely failSource⟩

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

theorem serviceThroughDeference (good teach aid use lower served strong heavy : X → Prop)
    (guide : ∀ x, good x → teach x)
    (learn : ∀ x, ¬ good x → aid x) (each : ∀ x, teach x ∨ aid x → use x)
    (lost : ∀ x, use x ∧ ¬ lower x → ¬ served x)
    (fit : ∀ x, strong x → heavy x) :
    ∀ x, strong x ∧ served x → heavy x ∧ use x ∧ lower x := by
  rintro x ⟨h,s⟩
  have u := each x ((Classical.em (good x)).imp (guide x) (learn x))
  exact ⟨fit x h,u,usingOthers use lower served lost x ⟨u,s⟩⟩

theorem skillAndStrength {Y : Type} (acts can : X → Y → Prop)
    (able : ∀ x y, acts x y → can x y) :
    ¬ ∃ x y, acts x y ∧ ¬ can x y :=
  fun ⟨x,y,a,n⟩ => n (able x y a)

theorem whereTheRiversGo {low flow king call : Prop} (place : low)
    (streams : low → flow) (beneath : low → king) (unbidden : ¬ call) :
    flow ∧ king ∧ ¬ (flow → call) :=
  ⟨streams place,beneath place,fun h => unbidden (h (streams place))⟩

theorem theReachOfTheSmall {defer join yieldSmall admit getsAll keepsSelf drawsAll : Prop}
    (follow : defer → join) (receive : yieldSmall → admit) (large : defer → getsAll)
    (small : yieldSmall → keepsSelf ∧ ¬ drawsAll) :
    defer ∧ yieldSmall → join ∧ admit ∧ getsAll ∧ keepsSelf ∧ ¬ drawsAll :=
  fun h => ⟨follow h.1,receive h.2,large h.1,small h.2⟩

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

theorem fromTheValleys {low king wishAbove wishFirst needWords needBehind complies words behind above first light safe glad : Prop}
    (place : low) (beneath : low → king)
    (lesson : low ∧ king → (wishAbove → needWords) ∧ (wishFirst → needBehind))
    (says : complies ∧ needWords → words) (takesPlace : complies ∧ needBehind → behind)
    (burden : words ∧ above → light) (harm : behind ∧ first → safe)
    (welcome : light ∧ safe → glad) :
    wishAbove ∧ wishFirst ∧ complies → words ∧ behind ∧ (above ∧ first → glad) := by
  have k := beneath place
  exact lowerWordsAndPerson (lesson ⟨place,k⟩).1 (lesson ⟨place,k⟩).2 says takesPlace burden harm welcome

theorem theTaxAndThePeople {tax work life hunger difficult death : Prop}
    (food : tax → hunger) (rule : work → difficult) (risk : life → death) :
    (¬ hunger → ¬ tax) ∧ (¬ difficult → ¬ work) ∧ (¬ death → ¬ life) :=
  ⟨fun n t => n (food t),fun n w => n (rule w),fun n l => n (risk l)⟩

theorem tricksAndEvasions {incite prevent know stirred evade subtle increase : Prop}
    (move : incite → stirred) (escape : stirred ∧ prevent ∧ know → evade)
    (plan : evade → subtle) (grow : subtle → increase) :
    incite ∧ prevent ∧ know → evade ∧ increase := by
  rintro ⟨a,b,c⟩
  have e := escape ⟨move a,b,c⟩
  exact ⟨e,grow (plan e)⟩

theorem whatCunningStirs {incite prevent know stirred evade subtle increase
    hard work tricks evil : Prop}
    (move : incite → stirred) (escape : stirred ∧ prevent ∧ know → evade)
    (plan : evade → subtle) (grow : subtle → increase)
    (burden : work → hard)
    (classify : increase → tricks) (follows : tricks → evil) (action : incite → work) :
    (incite ∧ prevent ∧ know → evil) ∧ (incite → hard) :=
  ⟨fun h => follows (classify ((tricksAndEvasions move escape plan grow h).2)),
   fun i => burden (action i)⟩

theorem closingTheSource {close free without guard rule rich : Prop}
    (still : close → free) (keep : without → guard)
    (take : free → rule) (prosper : free → rich) :
    close ∧ without → guard ∧ rule ∧ rich :=
  fun b => ⟨keep b.2,withoutAffairs take prosper (still b.1)⟩

theorem theConstantPattern {know virtue deep far returnTrue accord : Prop}
    (name : know → virtue) (reach : virtue → deep ∧ far ∧ returnTrue)
    (order : virtue ∧ deep ∧ far ∧ returnTrue → accord) :
    know → virtue ∧ deep ∧ far ∧ returnTrue ∧ accord := by
  intro k
  have v := name k
  obtain ⟨d,f,r⟩ := reach v
  exact ⟨v,d,f,r,order ⟨v,d,f,r⟩⟩

inductive FiveWorks where
  | walking | speech | reckoning | closing | binding

theorem followingTheirNatures (good refrain follow impose : FiveWorks → Prop)
    (sense : ∀ x, good x → refrain x ∧ follow x ∧ ¬ impose x) :
    (∀ i, good i → refrain i ∧ follow i) ∧ ¬ ∃ x, good x ∧ impose x :=
  ⟨fun i g => ⟨(sense i g).1,(sense i g).2.1⟩,fun ⟨x,g,i⟩ => (sense x g).2.2 i⟩

theorem careBeforeCompletion {act fail care : Prop}
    (force : act → fail) (guard : care → ¬ fail) :
    care → ¬ fail ∧ ¬ act :=
  fun s => ⟨guard s,fun a => guard s (force a)⟩

theorem aidWithoutStarting {force failure careful aid rescue kept things allKept : Prop}
    (act : force → failure) (guard : careful → ¬ failure)
    (begin : aid ∧ ¬ force → rescue) (help : rescue → kept) (save : things → allKept) :
    (careful ∧ aid → kept) ∧ (careful ∧ aid ∧ things → kept ∧ allKept) := by
  have people : careful ∧ aid → kept := fun h =>
    help (begin ⟨h.2,(careBeforeCompletion act guard h.1).2⟩)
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

theorem theirOwnAbilities (good teach aid use lower served strong heavy : X → Prop)
    (guide : ∀ x, good x → teach x)
    (learn : ∀ x, ¬ good x → aid x) (each : ∀ x, teach x ∨ aid x → use x)
    (lost : ∀ x, use x ∧ ¬ lower x → ¬ served x)
    (fit : ∀ x, strong x → heavy x) {Y : Type} (acts can : X → Y → Prop)
    (able : ∀ x y, acts x y → can x y) :
    ∀ x y, strong x ∧ served x ∧ acts x y → heavy x ∧ can x y ∧ lower x := by
  rintro x y ⟨h,s,t⟩
  obtain ⟨w,_,l⟩ := serviceThroughDeference good teach aid use lower served strong heavy
    guide learn each lost fit x ⟨h,s⟩
  exact ⟨w,able x y t,l⟩

theorem withoutInspection {incite prevent know stirred evade hide inspectNone seekNone respond genuine : Prop}
    (move : incite → stirred) (escape : stirred ∧ prevent ∧ know → evade)
    (specific : evade → hide) (leave : inspectNone → ¬ hide) (ask : seekNone → ¬ respond)
    (openUp : ¬ hide ∧ ¬ respond → genuine) :
    inspectNone → ¬ (incite ∧ prevent ∧ know) ∧ (seekNone → genuine) :=
  fun h => ⟨fun z => leave h (specific (escape ⟨move z.1,z.2⟩)),
    fun b => openUp ⟨leave h,ask b⟩⟩

theorem eachDoingTheirPart {hide inspectNone seekNone respond genuine : Prop}
    (leave : inspectNone → ¬ hide) (ask : seekNone → ¬ respond)
    (openUp : ¬ hide ∧ ¬ respond → genuine)
    (good teach aid use lower served strong heavy : X → Prop)
    (guide : ∀ x, good x → teach x)
    (learn : ∀ x, ¬ good x → aid x) (each : ∀ x, teach x ∨ aid x → use x)
    (lost : ∀ x, use x ∧ ¬ lower x → ¬ served x)
    (fit : ∀ x, strong x → heavy x) {Y : Type} (acts can : X → Y → Prop)
    (able : genuine → ∀ x y, acts x y → can x y) :
    inspectNone ∧ seekNone → ∀ x y, strong x ∧ served x ∧ acts x y → heavy x ∧ can x y ∧ lower x := by
  rintro ⟨a,b⟩
  have t := openUp ⟨leave a,ask b⟩
  exact theirOwnAbilities good teach aid use lower served strong heavy guide learn each
    lost fit acts can (able t)

theorem takingAfterOthers {incite prevent know stirred evade hide inspectNone seekNone respond genuine : Prop}
    (move : incite → stirred) (escape : stirred ∧ prevent ∧ know → evade)
    (specific : evade → hide) (leave : inspectNone → ¬ hide) (ask : seekNone → ¬ respond)
    (openUp : ¬ hide ∧ ¬ respond → genuine)
    {hearts follows realm rich : Prop} (follow : hearts → follows)
    (take : follows → realm) (prosper : follows → rich) :
    hearts ∧ inspectNone ∧ seekNone → realm ∧ rich ∧ genuine ∧ ¬ (incite ∧ prevent ∧ know) := by
  rintro ⟨c,a,b⟩
  obtain ⟨r,f⟩ := withoutAffairs take prosper (follow c)
  obtain ⟨n,t⟩ := withoutInspection move escape specific leave ask openUp a
  exact ⟨r,f,t b,n⟩

theorem actsThatOriginateAbove {incite prevent know stirred evade subtle increase
    hard work tricks evil : Prop}
    (move : incite → stirred) (escape : stirred ∧ prevent ∧ know → evade)
    (plan : evade → subtle) (grow : subtle → increase)
    (burden : work → hard)
    (classify : increase → tricks) (follows : tricks → evil) (action : incite → work)
    {busy take free : Prop} (realm : free → take) (selfMade : incite → busy) (cannot : busy → ¬ take) :
    incite ∧ prevent ∧ know → evil ∧ hard ∧ ¬ take ∧ ¬ free := by
  intro h
  obtain ⟨rise,n⟩ := whatCunningStirs move escape plan grow burden classify follows action
  have lost := cannot (selfMade h.1)
  exact ⟨rise h,n h.1,lost,
    fun f => lost (realm f)⟩

theorem theUnseenSource {Case : Type} (growth : X → Case) (rule : Case)
    (virtue unseen hidden : Case → Prop)
    (gloss : ∀ z, virtue z → unseen z ∧ hidden z)
    (c : Course X) (unowned : X → Prop)
    (giving : ∀ x, c.born x → ¬ a.blocks x)
    (caring : ∀ x, c.nourished x → ¬ a.constrains x)
    (birth : ∀ x, ¬ a.blocks x → a.arises x)
    (sustenance : ∀ x, ¬ a.constrains x → a.fares x)
    (own : ∀ x, a.arises x → ¬ a.credit x)
    (rely : ∀ x, a.fares x → ¬ a.relies x)
    (grow : ∀ x, a.matures x → ¬ a.mastered x)
    (sense : ∀ x, threeClauses a x → unowned x ∧ virtue (growth x))
    {know deep far returnTrue accord : Prop}
    (name : know → virtue rule) (reach : virtue rule → deep ∧ far ∧ returnTrue)
    (order : virtue rule ∧ deep ∧ far ∧ returnTrue → accord) :
    (∀ x, c.finished x ∧ a.matures x → unowned x ∧ unseen (growth x) ∧ hidden (growth x)) ∧
    (know → unseen rule ∧ hidden rule ∧ deep ∧ far ∧ returnTrue ∧ accord) := by
  constructor
  · intro x h
    obtain ⟨_,_,u,v⟩ := mysteriousVirtue a c unowned (fun y => virtue (growth y))
      giving caring birth sustenance own rely grow sense x h
    exact ⟨u,gloss _ v⟩
  · intro k
    obtain ⟨v,t⟩ := theConstantPattern name reach order k
    obtain ⟨u,m⟩ := gloss _ v
    exact ⟨u,m,t⟩

theorem theBentBow (X : Type) :
    (∀ high low lower raise : X → Prop, (∀ x, high x → lower x) → (∀ x, low x → raise x) →
      ∀ x y, high x ∧ low y → lower x ∧ raise y) ∧
    (∀ excess lack reduce supply : X → Prop, (∀ x, excess x → reduce x) → (∀ x, lack x → supply x) →
      ∀ x y, excess x ∧ lack y → reduce x ∧ supply y) :=
  ⟨fun _ _ _ _ a b x y h => ⟨a x h.1,b y h.2⟩,fun _ _ _ _ c d x y h => ⟨c x h.1,d y h.2⟩⟩

theorem anExcessForAll {offer inAccord impartial equalise : Prop}
    (share : offer → equalise) (accord : equalise → inAccord)
    (withoutSelf : inAccord → impartial) :
    offer → inAccord ∧ impartial ∧
      (∀ way particular : Prop, (offer → way) → (particular → ¬ equalise) → way ∧ ¬ particular) := by
  intro p
  have q := share p
  exact ⟨accord q,withoutSelf (accord q),fun _ _ onlyWay limit => ⟨onlyWay p,fun c => limit c q⟩⟩

theorem whatGrowsWhenGiven (work give respected joined : X → Prop)
    {doesNotStore wuSiZiYou onlyGood entrusts : Prop}
    (sense : doesNotStore → wuSiZiYou ∧ onlyGood ∧ entrusts)
    (forOthers : ∀ x, doesNotStore → work x → respected x)
    (gift : ∀ x, doesNotStore → give x → joined x) :
    doesNotStore → (wuSiZiYou ∧ onlyGood ∧ entrusts) ∧ (∀ x, work x → respected x) ∧ (∀ y, give y → joined y) := by
  intro i
  exact ⟨sense i,fun x => forOthers x i,fun y => gift y i⟩

theorem theWorkThatRemains {complete abandon reside follow arising remains : Prop}
    (rely : complete ∧ abandon → reside) (byIt : follow → arising)
    (theirs : arising → complete ∧ ¬ reside) (stay : ¬ reside → remains) :
    follow → complete ∧ ¬ reside ∧ ¬ abandon ∧ remains := by
  intro h
  obtain ⟨c,n⟩ := theirs (byIt h)
  exact ⟨c,n,(whenTheWorkIsDone rely c).1 n,stay n⟩

theorem aWayWithoutTracks (good refrain follow impose : FiveWorks → Prop)
    (sense : ∀ x, good x → refrain x ∧ follow x ∧ ¬ impose x)
    {arrive trace : Prop} (walk : follow .walking ∧ refrain .walking → arrive ∧ ¬ trace) :
    good .walking → arrive ∧ ¬ trace ∧ ¬ impose .walking := by
  intro h
  have a := sense .walking h
  have z := walk ⟨a.2.1,a.1⟩
  exact ⟨z.1,z.2,a.2.2⟩

theorem aWordAndACount (good refrain follow impose : FiveWorks → Prop)
    (sense : ∀ x, good x → refrain x ∧ follow x ∧ ¬ impose x)
    {whole flaw number sticks : Prop} (plain : good .speech → whole)
    (faultless : follow .speech ∧ whole → ¬ flaw)
    (count : follow .reckoning → number) (noForm : number → ¬ sticks) :
    (good .speech → whole ∧ ¬ flaw) ∧ (good .reckoning → number ∧ ¬ sticks) := by
  constructor
  · intro h
    exact ⟨plain h,faultless ⟨(sense .speech h).2.1,plain h⟩⟩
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

def impediment (trace flaw sticks : Prop) (device undo : FiveWorks → Prop) : FiveWorks → Prop
  | .walking => trace
  | .speech => flaw
  | .reckoning => sticks
  | .closing => device .closing ∨ undo .closing
  | .binding => device .binding ∨ undo .binding
theorem eachOfTheFive (good refrain follow impose : FiveWorks → Prop)
    (sense : ∀ x, good x → refrain x ∧ follow x ∧ ¬ impose x)
    {arrive trace : Prop} (walk : follow .walking ∧ refrain .walking → arrive ∧ ¬ trace)
    {whole flaw number sticks : Prop} (plain : good .speech → whole)
    (faultless : follow .speech ∧ whole → ¬ flaw)
    (count : follow .reckoning → number) (noForm : number → ¬ sticks)
    (device undo : FiveWorks → Prop)
    (secure : ∀ x, x = .closing ∨ x = .binding → follow x ∧ refrain x → ¬ device x ∧ ¬ undo x) :
    ¬ ∃ i, good i ∧ (impose i ∨ impediment trace flaw sticks device undo i) := by
  have words := aWordAndACount good refrain follow impose sense plain faultless count noForm
  have fast := closingAndBinding good refrain follow impose sense device undo secure
  rintro ⟨i,g,h|d⟩
  · exact (followingTheirNatures good refrain follow impose sense).2 ⟨i,g,h⟩
  cases i with
  | walking => exact (aWayWithoutTracks good refrain follow impose sense walk g).2.1 d
  | speech => exact (words.1 g).2 d
  | reckoning => exact (words.2 g).2 d
  | closing =>
    have h := fast .closing (.inl rfl) g
    exact Or.elim d h.1 h.2.1
  | binding =>
    have h := fast .binding (.inr rfl) g
    exact Or.elim d h.1 h.2.1

theorem completionInEachWork
    (good refrain follow impose clear complete done abandon reside arising remains : FiveWorks → Prop)
    (sense : ∀ i, good i → refrain i ∧ follow i ∧ ¬ impose i)
    (finish : ∀ i, clear i ∧ follow i → complete i)
    (rely : ∀ i, done i ∧ abandon i → reside i) (byIt : ∀ i, follow i → arising i)
    (theirs : ∀ i, arising i → done i ∧ ¬ reside i) (stay : ∀ i, ¬ reside i → remains i) :
    ∀ i, good i ∧ clear i → complete i ∧ done i ∧ ¬ reside i ∧ ¬ abandon i ∧ remains i := by
  intro i h
  have f := ((followingTheirNatures good refrain follow impose sense).1 i h.1).2
  exact ⟨finish i ⟨h.2,f⟩,theWorkThatRemains (rely i) (byIt i) (theirs i) (stay i) f⟩

theorem teachingWithoutExclusion {force failure careful help rescue : Prop}
    (act : force → failure) (guard : careful → ¬ failure)
    (begin : help ∧ ¬ force → rescue)
    (good aid use reject : X → Prop)
    (save : rescue → ¬ ∃ x, reject x)
    (learn : ∀ x, ¬ good x → aid x) (each : ∀ x, aid x → use x)
    (s : careful) (a' : help) :
    ∀ x, ¬ good x → aid x ∧ use x ∧ ¬ reject x := by
  have none := save (begin ⟨a',(careBeforeCompletion act guard s).2⟩)
  exact fun x h => ⟨learn _ h,each x (learn x h),fun r => none ⟨x,r⟩⟩

theorem resentmentAfterAccord {breach arrived harmonise hurt left : Prop}
    (cause : breach → arrived) (wound : arrived ∧ harmonise → hurt)
    (remains : hurt → left) :
    (breach → arrived ∧ (harmonise → hurt ∧ left)) ∧ (arrived ∧ harmonise → left) := by
  refine ⟨?_,fun h => remains (wound h)⟩
  intro b
  have a := cause b
  refine ⟨a,?_⟩
  intro h
  have u := wound ⟨a,h⟩
  exact ⟨u,remains u⟩

theorem attendingToTheTally {virtue tally charges : Prop}
    (care : virtue → tally ∧ ¬ charges) :
    (virtue → tally) ∧ (charges → ¬ virtue) :=
  ⟨fun v => (care v).1,fun h v => (care v).2 h⟩

theorem virtueAndTheTally {virtue tally charges reckon fault : Prop}
    (care : virtue → tally ∧ ¬ charges)
    (other : ¬ virtue → reckon) (gloss : reckon → fault) :
    charges → ¬ virtue ∧ reckon ∧ fault := by
  intro h
  have n := (attendingToTheTally care).2 h
  exact ⟨n,other n,gloss (other n)⟩

theorem theLowPlaceOfWater (below : Below → Prop) {low shunned helps yields near : Prop}
    (place : below .sea → low) (avoided : low → shunned) (benefit : helps) (peace : yields)
    (close : helps ∧ yields ∧ shunned → near) : below .sea → near :=
  fun h => waterAndLowGround avoided close ⟨place h,benefit,peace⟩

theorem whatWaterApproaches (below : Below → Prop) {low shunned helps yields : Prop}
    (place : below .sea → low) (avoided : low → shunned) (benefit : helps) (peace : yields)
    (water : X) (d : Z) (closeTo fromIt : X → Z → Prop)
    (close : helps ∧ yields ∧ shunned → closeTo water d)
    (names : M → Z → Prop) (shaped calledDao : Z → Prop)
    (form : ∀ m z, names m z → shaped z) (shapeless : ¬ shaped d)
    (source : ∀ x, fromIt x d) (call : (∀ x, fromIt x d) → calledDao d) :
    below .sea → ∃ z, closeTo water z ∧ fromIt water z ∧ calledDao z ∧ ¬∃ m, names m z := by
  intro h
  have near := theLowPlaceOfWater below place avoided benefit peace close h
  exact ⟨d,near,source water,designation names shaped d fromIt calledDao form shapeless source call⟩

theorem givingWhereThereIsLack (excess lack reduce supply : X → Prop)
    {acts : Prop} (c : acts → ∀ x, excess x → reduce x)
    (d : acts → ∀ x, lack x → supply x) (act : acts) :
    ∀ x y, excess x ∧ lack y → reduce x ∧ supply y :=
  (theBentBow X).2 excess lack reduce supply (c act) (d act)

theorem theSurplusApplied (excess lack reduce supply : X → Prop)
    {acts : Prop} (c : acts → ∀ x, excess x → reduce x)
    (d : acts → ∀ x, lack x → supply x) (act : acts)
    {E : Type} (work give : E → Prop) (e : E)
    (done : ∀ x y, reduce x ∧ supply y → work e ∧ give e) :
    ∀ x y, excess x ∧ lack y → work e ∧ give e := by
  have pair := givingWhereThereIsLack excess lack reduce supply c d act
  exact fun x y offset => done x y (pair x y offset)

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
    a.arises x ∧ ¬a.credit x ∧ a.fares x ∧ ¬ a.relies x ∧
    complete ∧ ¬reside ∧ ¬abandon ∧ remains := by
  obtain ⟨⟨z,i⟩,f,n⟩ := withoutBlocking a aid help birth sustenance own rely x h
  exact ⟨z,i,f,n,theWorkThatRemains gives byIt theirs stay use⟩

theorem helpThroughGiving (excess lack reduce supply : X → Prop)
    {acts : Prop} (c : acts → ∀ x, excess x → reduce x)
    (d : acts → ∀ x, lack x → supply x) (act : acts)
    {E : Type} (work give : E → Prop) (e : E)
    (done : ∀ x y, reduce x ∧ supply y → work e ∧ give e)
    {offer equalise inAccord impartial : Prop}
    (able : acts ∧ give e → offer) (share : offer → equalise) (accord : equalise → inAccord)
    (withoutSelf : inAccord → impartial)
    (x y : X) (extra : excess x) (missing : lack y) :
    work e ∧ give e ∧ inAccord ∧ impartial := by
  obtain ⟨w,g⟩ := theSurplusApplied excess lack reduce supply c d act work give e
    done x y ⟨extra,missing⟩
  obtain ⟨h,n,_⟩ := anExcessForAll share accord withoutSelf (able ⟨act,g⟩)
  exact ⟨w,g,h,n⟩

theorem theSageInGiving (excess lack reduce supply : X → Prop)
    {acts : Prop} (c : acts → ∀ x, excess x → reduce x)
    (d : acts → ∀ x, lack x → supply x) (act : acts)
    {E : Type} (work give respected joined : E → Prop) (e : E)
    (done : ∀ x y, reduce x ∧ supply y → work e ∧ give e)
    {offer equalise inAccord impartial : Prop}
    (able : acts ∧ give e → offer) (share : offer → equalise) (accord : equalise → inAccord)
    (withoutSelf : inAccord → impartial)
    {doesNotStore wuSiZiYou onlyGood entrusts : Prop}
    (sense : doesNotStore → wuSiZiYou ∧ onlyGood ∧ entrusts)
    (forOthers : ∀ i, doesNotStore → work i → respected i)
    (gift : ∀ i, doesNotStore → give i → joined i)
    {follow leaveSelf atRest unforced complete abandon reside arising remains : Prop}
    (inThisWork : entrusts ∧ work e → follow) (leave : impartial → leaveSelf)
    (peace : leaveSelf ∧ follow → unforced ∧ atRest)
    (rely : complete ∧ abandon → reside) (byIt : follow → arising)
    (theirs : arising → complete ∧ ¬ reside) (stay : ¬ reside → remains)
    (x y : X) (extra : excess x) (missing : lack y) (notStoring : doesNotStore) :
    unforced ∧ atRest ∧ complete ∧ ¬ reside ∧ ¬ abandon ∧ remains ∧
      respected e ∧ joined e := by
  obtain ⟨w,g,_,n⟩ := helpThroughGiving excess lack reduce supply c d act work give e
    done able share accord withoutSelf x y extra missing
  obtain ⟨⟨_,_,entrust⟩,esteem,gather⟩ :=
    whatGrowsWhenGiven work give respected joined sense forOthers gift notStoring
  have f := inThisWork ⟨entrust,w⟩
  obtain ⟨u,t⟩ := peace ⟨leave n,f⟩
  obtain ⟨p,nr,na,r⟩ := theWorkThatRemains rely byIt theirs stay f
  exact ⟨u,t,p,nr,na,r,esteem e w,gather e g⟩

theorem completionAndPlenty {complete follows one lacking lasts full gives freely empty endless : Prop}
    (finish : complete → follows ∧ ¬ one) (seems : follows ∧ ¬ one → lacking)
    (use : complete → lasts) (fill : full → gives ∧ freely) (looks : gives ∧ freely → empty)
    (flow : full → endless) :
    (complete → lacking ∧ lasts) ∧ (full → empty ∧ endless) :=
  ⟨fun c => ⟨seems (finish c),use c⟩,fun p => ⟨looks (fill p),flow p⟩⟩

theorem craftAndSpeech {craft natural novelty clumsy steady speech follows unmade halting sound : Prop}
    (make : craft → natural ∧ ¬ novelty) (looks : natural ∧ ¬ novelty → clumsy)
    (work : craft → steady) (say : speech → follows ∧ unmade)
    (seems : follows ∧ unmade → halting) (fit : speech → sound) :
    (craft → clumsy ∧ steady) ∧ (speech → halting ∧ sound) :=
  ⟨fun k => ⟨looks (make k),work k⟩,fun b => ⟨seems (say b),fit b⟩⟩

inductive Great where
  | completion | plenty | straight | craft | speech
theorem stillnessInTheFive (great : Great → Prop) {still : Prop} (whole : X → Prop)
    (need : ∀ i, great i → still) (preserves : still → ∀ x, whole x) :
    ∀ i, great i → ∀ x, whole x := fun i g => preserves (need i g)

theorem fiveAppearances (great appearance effect : Great → Prop)
    {still : Prop} (whole : X → Prop)
    (need : ∀ i, great i → still) (preserves : still → ∀ x, whole x)
    {follows one gives freely natural novelty speaks unmade straight varied : Prop}
    (finish : great .completion → follows ∧ ¬ one)
    (seems : follows ∧ ¬ one → appearance .completion)
    (use : great .completion → effect .completion)
    (fill : great .plenty → gives ∧ freely) (empty : gives ∧ freely → appearance .plenty)
    (flow : great .plenty → effect .plenty)
    (make : great .craft → natural ∧ ¬ novelty) (looks : natural ∧ ¬ novelty → appearance .craft)
    (work : great .craft → effect .craft)
    (say : great .speech → speaks ∧ unmade) (halts : speaks ∧ unmade → appearance .speech)
    (sound : great .speech → effect .speech)
    (fit : great .straight → straight ∧ varied) (bent : straight ∧ varied → appearance .straight)
    (moves : great .straight → effect .straight) :
    ∀ i, great i → appearance i ∧ effect i ∧ ∀ x, whole x := by
  intro i g
  have first := completionAndPlenty finish seems use fill empty flow
  have last := craftAndSpeech make looks work say halts sound
  have pair : appearance i ∧ effect i := by
    cases i with
    | completion => exact first.1 g
    | plenty => exact first.2 g
    | straight => exact ⟨bent (fit g),moves g⟩
    | craft => exact last.1 g
    | speech => exact last.2 g
  exact ⟨pair.1,pair.2,stillnessInTheFive great whole need preserves i g⟩

theorem guidingWithoutProvocation (great : Great → Prop) {still : Prop} (whole : X → Prop)
    (need : ∀ i, great i → still) (preserves : still → ∀ x, whole x)
    {guide follows varied bent : Prop} (cite : guide → great .straight)
    (fit : great .straight → follows ∧ varied) (seems : follows ∧ varied → bent) :
    guide → (follows ∧ varied) ∧ bent ∧ ∀ x, whole x := by
  intro g
  have d := cite g
  have f := fit d
  exact ⟨f,seems f,stillnessInTheFive great whole need preserves .straight d⟩

theorem lettingTheSourceRest {guide root intention : Prop}
    (includes : guide → root) (aim : root → intention) :
    guide → intention := fun g => aim (includes g)

theorem guidanceAndLoss (great : Great → Prop) {still : Prop} (whole impose : X → Prop)
    (need : ∀ i, great i → still) (preserves : still → ∀ x, whole x)
    {guide follows varied bent root intention : Prop} (cite : guide → great .straight)
    (fit : great .straight → follows ∧ varied) (seems : follows ∧ varied → bent)
    (includes : guide → root) (aim : root → intention) (loss : ∀ x, impose x → ¬ whole x)
    {complete abandon reside arising remains : Prop}
    (rely : complete ∧ abandon → reside)
    (byIt : complete ∧ (follows ∧ varied) → arising)
    (theirs : arising → complete ∧ ¬ reside) (stay : ¬ reside → remains) :
    guide → bent ∧ intention ∧ (¬ ∃ x, impose x) ∧
      (complete → ¬ reside ∧ ¬ abandon ∧ remains) := by
  intro h
  obtain ⟨f,b,w⟩ := guidingWithoutProvocation great whole need preserves cite fit seems h
  refine ⟨b,lettingTheSourceRest includes aim h,fun ⟨x,z⟩ => loss x z (w x),?_⟩
  intro c
  exact (theWorkThatRemains rely byIt theirs stay ⟨c,f⟩).2

theorem guidanceWithoutCutting {square light broad dim cornerless shows seeks root : Prop}
    (edges : square → cornerless) (shape : broad → square) (gloss : dim → light)
    (guide : light → shows ∧ ¬ seeks) (conclusion : square ∨ light → root) :
    (broad → cornerless ∧ root) ∧ (dim → shows ∧ ¬ seeks ∧ root) := by
  refine ⟨fun s => ⟨edges (shape s),conclusion (.inl (shape s))⟩,?_⟩
  intro m
  obtain ⟨h,n⟩ := guide (gloss m)
  exact ⟨h,n,conclusion (.inr (gloss m))⟩

theorem throughAllThings {shapeless silent : Prop} (passes : X → Prop)
    (openWay : shapeless ∧ silent → ∀ x, passes x) :
    shapeless → silent → ∀ x, passes x :=
  fun i s => openWay ⟨i,s⟩

theorem theUseOfWhatIsWeak {shapeless silent endless intact benefit : Prop} (passes : X → Prop)
    (openWay : shapeless ∧ silent → ∀ x, passes x) (i : shapeless) (s : silent)
    (reach : endless) (unbroken : intact)
    (infer : (¬ ∃ x, ¬ passes x) ∧ endless ∧ intact → benefit) :
    benefit :=
  gentlePassage passes (throughAllThings passes openWay i s) reach unbroken infer

theorem aSoundWithoutDivision {Z : Type} (tones : Sound Z) (s : Z)
    {shapeless endless intact benefit : Prop} (passes : X → Prop)
    (openWay : shapeless ∧ ¬tones.sounds s → ∀ x, passes x)
    (i : shapeless) (aSound : tones.great s) (reach : endless) (unbroken : intact)
    (infer : (¬ ∃ x, ¬ passes x) ∧ endless ∧ intact → benefit) :
    ¬tones.sounds s ∧ benefit := by
  have silent : ¬tones.sounds s := fun h => (particularSound tones s h).2 aSound
  exact ⟨silent,theUseOfWhatIsWeak passes openWay i silent reach unbroken infer⟩

theorem usingWater (replace : X → Prop) (unique : ∀ x, ¬ replace x) :
    ¬ ∃ x, replace x := fun ⟨x,h⟩ => unique x h

theorem thoseFarAndNear {offer inAccord impartial equalise : Prop}
    (share : offer → equalise) (accord : equalise → inAccord)
    (withoutSelf : inAccord → impartial)
    (look come : X → Prop) (see : impartial → ∀ x, look x)
    (arrive : impartial → ∀ x, come x) :
    offer → ∀ x, look x ∧ come x := by
  intro o
  have n := (anExcessForAll share accord withoutSelf o).2.1
  exact fun x => ⟨see n x,arrive n x⟩

theorem theJudgementOnAccord {breach arrived harmonise hurt left good : Prop}
    (cause : breach → arrived) (wound : arrived ∧ harmonise → hurt)
    (remains : hurt → left) (answer : left → ¬ good) :
    breach → arrived ∧ (harmonise → hurt ∧ left ∧ ¬ good) := by
  intro b
  obtain ⟨a,afterwards⟩ := (resentmentAfterAccord cause wound remains).1 b
  refine ⟨a,?_⟩
  intro h
  obtain ⟨u,r⟩ := afterwards h
  exact ⟨u,r,answer r⟩

theorem whatTheTallyGuardsAgainst {virtue tally charges arrived harmonise hurt left good : Prop}
    (care : virtue → tally ∧ ¬ charges)
    {C : Type} (source guard occurs : C → Prop)
    (work : tally → ∀ c, source c → guard c)
    (b : C) (origin : source b) (cause : occurs b → arrived)
    (wound : arrived ∧ harmonise → hurt) (remains : hurt → left)
    (answer : left → ¬ good)
    (careful impose failed : C → Prop)
    (act : impose b → failed b) (watch : careful b → ¬ failed b)
    (missed : occurs b ∧ arrived → failed b) :
    virtue → ∃ c, source c ∧ guard c ∧ (careful c → ¬ impose c) ∧
      (occurs c → ¬ careful c ∧ (harmonise → hurt ∧ left ∧ ¬ good)) := by
  intro h
  have scope := work ((attendingToTheTally care).1 h)
  have cautious := careBeforeCompletion act watch
  refine ⟨b,origin,scope b origin,fun s => (cautious s).2,?_⟩
  intro breach
  obtain ⟨a,afterwards⟩ := theJudgementOnAccord cause wound remains answer breach
  exact ⟨fun s => (cautious s).1 (missed ⟨breach,a⟩),afterwards⟩

theorem theGoodWhomHeavenAssists {Time : Type} (favour good assist : Time → X → Prop)
    (none : ∀ t x, ¬ favour t x) (always : ∀ t x, good t x → assist t x) :
    ∀ t x, good t x → assist t x ∧ ¬ favour t x :=
  fun t x g => ⟨always t x g,none t x⟩

end Synthesis.Daodejing
