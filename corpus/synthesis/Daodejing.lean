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

-- Each instance in chapter 39 has its own achievement.
theorem losingTheSource (one achieved abandon reside lost : X → Prop)
    (obtainBy : ∀ x, one x → achieved x)
    (rely : ∀ x, achieved x ∧ abandon x → reside x)
    (loss : ∀ x, reside x → lost x) :
    ∀ x, one x → achieved x ∧ (abandon x → lost x) :=
  fun x h => ⟨obtainBy x h,fun a => loss x (rely x ⟨obtainBy x h,a⟩)⟩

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

end Synthesis.Daodejing
