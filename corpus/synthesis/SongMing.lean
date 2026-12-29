import chapters.SongMing

namespace Synthesis.SongMing
open Roundtrip.SongMing

/- Zhou Dunyi, Tongshu 20. -/
variable {W V D M T G P N : Prop}

theorem inStillness (root : W → V ∧ D) (light : V → M) (reach : M → T) :
    W → M ∧ T :=
  fun w => stillness V M T light reach (root w).1

theorem inAction (root : W → V ∧ D) (fair : D → G) (extend : G → P) :
    W → G ∧ P :=
  fun w => action D G P fair extend (root w).2

theorem approaching (root : W → V ∧ D) (light : V → M) (reach : M → T)
    (fair : D → G) (extend : G → P)
    (near : (M ∧ T) ∧ (G ∧ P) → N) :
    W → (M ∧ T) ∧ (G ∧ P) ∧ N := by
  intro w
  have a := inStillness root light reach w
  have b := inAction root fair extend w
  exact ⟨a,b,near ⟨a,b⟩⟩

-- Read the 明 of Tongshu 21 with 20. Doubt here concerns this same matter.
theorem clarityWithoutDoubt {doubt : Prop}
    (root : W → V ∧ D) (light : V → M) (reach : M → T) (clear : M → ¬ doubt) :
    (W → T ∧ ¬ doubt) ∧ (doubt → ¬ M) := by
  constructor
  · intro w
    obtain ⟨m,t⟩ := inStillness root light reach w
    exact ⟨t,clear m⟩
  · exact fun q m => clear m q

theorem fairToOthers {self other able : Prop}
    (outward : self → other) (never : ¬ (¬ self ∧ able)) (actual : other → able) :
    (self ↔ other) ∧ (able → self) := by
  have needed : able → self :=
    fun a => Classical.byContradiction fun h => never ⟨h,a⟩
  exact ⟨⟨outward,fun o => needed (actual o)⟩,needed⟩

theorem twoAndFive {change elements interact life : Prop}
    (generate : change → elements) (produce : interact ∧ elements → life) :
    change ∧ interact → elements ∧ life :=
  fun h => ⟨generate h.1,produce ⟨h.2,generate h.1⟩⟩

theorem standardForHumanLife {move distinguish affairs still fix centre standard accord : Prop}
    (stir : move → distinguish ∧ affairs) (quietly : W → still)
    (root : W → V ∧ D) (light : V → M) (reach : M → T)
    (fair : D → G) (extend : G → P)
    (setStandard : fix ∧ centre → standard) (joinHeaven : standard → accord) :
    move ∧ W ∧ fix ∧ centre → distinguish ∧ affairs ∧ still ∧ (M ∧ T) ∧ (G ∧ P) ∧
      standard ∧ accord := by
  rintro ⟨m,w,f⟩
  obtain ⟨d,s⟩ := stir m
  have b := inStillness root light reach w
  have c := inAction root fair extend w
  exact ⟨d,s,quietly w,b,c,setStandard f,joinHeaven (setStandard f)⟩

theorem returnFromError {turn free honest : Prop}
    (back : turn → free) (sincere : free → honest) :
    turn → free ∧ honest := fun h => ⟨back h,sincere (back h)⟩

theorem personAndHousehold {turn free honest root model harmony : Prop}
    (back : turn → free) (sincere : free → honest)
    (trueRoot : honest → root) (kin : model ↔ harmony) :
    turn → (root ∧ model ↔ harmony) := fun h =>
  ⟨fun p => kin.mp p.2,fun k => ⟨trueRoot (returnFromError back sincere h).2,kin.mpr k⟩⟩

theorem kinAndTheirRoles {turn free honest root model harmony : Prop}
    (back : turn → free) (sincere : free → honest)
    (trueRoot : honest → root) (kin : model → harmony)
    (due : Fin 3 → Prop) (order : harmony → ∀ i, due i) :
    turn ∧ model → root ∧ ∀ i, due i :=
  fun h => ⟨trueRoot (returnFromError back sincere h.1).2,order (kin h.2)⟩

theorem makingMusic {rule peace minds music reach sky things gods beasts : Prop}
    (base : rule ∧ peace → minds) (declare : minds ∧ music → reach)
    (answer : reach → sky) (follow : sky → things) (result : things → gods ∧ beasts) :
    rule ∧ peace ∧ music → minds ∧ sky ∧ things ∧ gods ∧ beasts := by
  rintro ⟨r,p,m⟩
  have h := base ⟨r,p⟩
  have s := answer (declare ⟨h,m⟩)
  exact ⟨h,s,follow s,result (follow s)⟩

theorem musicInTheListener {music mild tuned heard simple calm quiet released : Prop}
    (sound : music → mild ∧ tuned) (move : mild ∧ tuned ∧ heard → simple ∧ calm)
    (desire : simple → quiet) (restless : calm → released) :
    music ∧ heard → mild ∧ quiet ∧ released := by
  rintro ⟨m,h⟩
  obtain ⟨a,b⟩ := sound m
  obtain ⟨d,p⟩ := move ⟨a,b,h⟩
  exact ⟨a,desire d,restless p⟩

theorem singerAndListener {music mild tuned heard simple calm quiet released
    words level admire change : Prop}
    (sound : music → mild ∧ tuned) (move : mild ∧ tuned ∧ heard → simple ∧ calm)
    (desire : simple → quiet) (restless : calm → released)
    (listen : mild ∧ heard → level) (sing : words → admire) (custom : level ∧ admire → change) :
    music ∧ heard ∧ words → quiet ∧ released ∧ change := by
  rintro ⟨m,h,w⟩
  obtain ⟨a,q,r⟩ := musicInTheListener sound move desire restless ⟨m,h⟩
  exact ⟨q,r,custom ⟨listen ⟨a,h⟩,sing w⟩⟩

theorem autumnAndRestraint {growth autumn excess strife restrain ruin : Prop}
    (season : growth ∧ ¬ autumn → excess) (harm : strife ∧ ¬ restrain → ruin) :
    (growth ∧ ¬ excess → autumn) ∧ (strife ∧ ¬ ruin → restrain) :=
  ⟨fun h => Classical.byContradiction fun n => h.2 (season ⟨h.1,n⟩),
   fun h => Classical.byContradiction fun n => h.2 (harm ⟨h.1,n⟩)⟩

theorem inChargeOfJustice {strife restrain ruin
    middle clear decide govern : Prop}
    (harm : strife ∧ ¬ restrain → ruin)
    (need : ¬ (middle ∧ clear ∧ decide) → ¬ govern) :
    strife ∧ ¬ ruin ∧ govern → restrain ∧ middle ∧ clear ∧ decide :=
  fun h => ⟨Classical.byContradiction fun n => h.2.1 (harm ⟨h.1,n⟩),
    Classical.byContradiction fun n => need n h.2.2⟩

theorem aTeacherAndTheCourt {ask instruct school people court peace : Prop}
    (root : W → V ∧ D) (light : V → M)
    (teach : M ∧ ask ∧ instruct → school) (more : school → people)
    (right : people → court ∧ peace) :
    W ∧ ask ∧ instruct → school ∧ people ∧ court ∧ peace := by
  rintro ⟨w,h,e⟩
  have s := teach ⟨light (root w).1,h,e⟩
  exact ⟨s,more s,right (more s)⟩

theorem propagationOfTeaching {fine love spread worthy learn shame teachable : Prop}
    (read : fine → love) (pass : love → spread) (study : spread ∧ worthy → learn)
    (ready : shame → teachable) :
    fine ∧ worthy ∧ shame → spread ∧ learn ∧ teachable :=
  fun h => ⟨pass (read h.1),study ⟨pass (read h.1),h.2.1⟩,ready h.2.2⟩

theorem atTheFirstStir {Act : Type} (move formed between incipient fine obscure : Act → Prop)
    (first : ∀ x, move x ∧ ¬ formed x ∧ between x → incipient x)
    (minute : ∀ x, incipient x → fine x) (hidden : ∀ x, fine x → obscure x) :
    ∀ x, move x ∧ ¬ formed x ∧ between x → incipient x ∧ obscure x :=
  fun x h => ⟨first x h, hidden x (minute x (first x h))⟩

theorem atThePointOfReturn {turn free honest right doubt : Prop}
    (back : turn → free) (sincere : free → honest)
    (upright : honest → right ∧ M) (clear : M → ¬ doubt) :
    turn → honest ∧ right ∧ ¬ doubt := by
  intro t
  have h := (returnFromError back sincere t).2
  exact ⟨h,(upright h).1,clear (upright h).2⟩

theorem lookingIntoTheCase {strife restrain ruin
    middle clear decide govern doubt : Prop}
    (harm : strife ∧ ¬ restrain → ruin)
    (need : ¬ (middle ∧ clear ∧ decide) → ¬ govern)
    (short : ¬ clear → doubt) (certain : clear → ¬ doubt) :
    (strife ∧ ¬ ruin ∧ govern → restrain ∧ middle ∧ decide ∧ ¬ doubt) ∧ (¬ doubt → clear) := by
  refine ⟨?_,fun n => Classical.byContradiction fun c => n (short c)⟩
  intro h
  obtain ⟨a,b,c,d⟩ := inChargeOfJustice harm need h
  exact ⟨a,b,d,certain c⟩

theorem studyWithOthers {fine love spread worthy learn shame teachable
    friends possesses precious honoured : Prop}
    (read : fine → love) (pass : love → spread) (study : spread ∧ worthy → learn)
    (ready : shame → teachable) (need : ¬ friends → ¬ possesses)
    (value : possesses → precious ∧ honoured) :
    fine ∧ worthy ∧ shame → learn ∧ teachable ∧ (possesses → friends ∧ precious ∧ honoured) := by
  intro h
  obtain ⟨_,l,c⟩ := propagationOfTeaching read pass study ready h
  exact ⟨l,c,fun a => ⟨Classical.byContradiction fun n => need n a,value a⟩⟩

theorem actingAfterDeliberation {Act : Type} (move formed between incipient fine obscure : Act → Prop)
    (first : ∀ x, move x ∧ ¬ formed x ∧ between x → incipient x)
    (minute : ∀ x, incipient x → fine x) (hidden : ∀ x, fine x → obscure x)
    (x : Act) {think grasp : Prop}
    (need : ¬ think → ¬ grasp) :
    move x ∧ ¬ formed x ∧ between x →
    incipient x ∧ obscure x ∧ (grasp → think) := by
  intro start
  obtain ⟨j,u⟩ := atTheFirstStir move formed between incipient fine obscure first minute hidden x start
  exact ⟨j,u,fun q => Classical.byContradiction fun a => need a q⟩

theorem doubtInAnOffice {strife restrain ruin middle decide govern doubt : Prop}
    (light : V → M) (reach : M → T) (clear : M → ¬ doubt)
    (harm : strife ∧ ¬ restrain → ruin)
    (need : ¬ (middle ∧ M ∧ decide) → ¬ govern) :
    (strife ∧ ¬ ruin ∧ govern → restrain ∧ T ∧ ¬ doubt) ∧ (doubt → ¬ V ∧ ¬ govern) := by
  constructor
  · intro h
    obtain ⟨r,_,m,_⟩ := inChargeOfJustice harm need h
    exact ⟨r,reach m,clear m⟩
  · intro q
    have n : ¬ M := fun m => clear m q
    exact ⟨fun v => n (light v),need (fun h => n h.2.1)⟩

theorem teachingByTheWrittenWord {fine love spread worthy learn shame teachable
    ask instruct school people court peace attain : Prop}
    (read : fine → love) (pass : love → spread) (study : spread ∧ worthy → learn)
    (ready : shame → teachable)
    (root : W → V ∧ D) (light : V → M)
    (teach : M ∧ ask ∧ instruct → school) (more : school → people)
    (right : people → court ∧ peace)
    (fromText : learn ∧ attain → instruct) :
    fine ∧ worthy ∧ shame ∧ W ∧ ask →
    learn ∧ teachable ∧ (attain → school ∧ people ∧ court ∧ peace) := by
  rintro ⟨f,v,s,w,h⟩
  obtain ⟨_,l,c⟩ := propagationOfTeaching read pass study ready ⟨f,v,s⟩
  exact ⟨l,c,fun j => aTeacherAndTheCourt root light teach more right
    ⟨w,h,fromText ⟨l,j⟩⟩⟩

theorem reachingTheMinute {allOpen minute think wise : Prop}
    (through : allOpen → minute) (need : ¬ think → ¬ minute) (light : ¬ wise → ¬ allOpen) :
    allOpen → minute ∧ think ∧ wise :=
  fun h => ⟨through h,Classical.byContradiction fun n => need n (through h),
    Classical.byContradiction fun n => light n h⟩

theorem seeingTheBeginning {Act : Type} (move formed between incipient fine obscure : Act → Prop)
    (first : ∀ x, move x ∧ ¬ formed x ∧ between x → incipient x)
    (minute : ∀ x, incipient x → fine x) (hidden : ∀ x, fine x → obscure x)
    (x : Act) {think grasp allOpen wise : Prop}
    (need : ¬ think → ¬ grasp) (through : allOpen → grasp) (light : ¬ wise → ¬ allOpen)
    (a : move x ∧ ¬ formed x ∧ between x ∧ allOpen) :
    incipient x ∧ obscure x ∧ grasp ∧ think ∧ wise := by
  obtain ⟨i,g⟩ := atTheFirstStir move formed between incipient fine obscure first
    minute hidden x ⟨a.1,a.2.1,a.2.2.1⟩
  exact ⟨i,g,reachingTheMinute through need light a.2.2.2⟩

theorem theWorkOfTheSage {Act : Type} (move formed between incipient : Act → Prop)
    (first : ∀ x, move x ∧ ¬ formed x ∧ between x → incipient x)
    (x : Act) {think grasp allOpen base sage honest doubt : Prop}
    (need : ¬ think → ¬ grasp)
    (through : allOpen → grasp)
    (mark : base ∧ allOpen → sage) (sincere : sage → honest)
    (bright : honest → M) (clear : M → ¬ doubt) :
    base ∧ allOpen ∧ move x ∧ ¬ formed x ∧ between x →
    honest ∧ ¬ doubt ∧ incipient x ∧ think := by
  rintro ⟨b,u,a,f,i⟩
  have h := sincere (mark ⟨b,u⟩)
  exact ⟨h,clear (bright h),first x ⟨a,f,i⟩,Classical.byContradiction fun n => need n (through u)⟩

theorem learningFromYan {surpass reach short sage honest worthy name : Prop}
    (more : surpass → sage) (sincere : sage → honest)
    (equal : reach → worthy) (less : short → name) :
    (surpass → sage ∧ honest) ∧ (reach ∨ short → worthy ∨ name) :=
  ⟨fun h => ⟨more h,sincere (more h)⟩,fun h => h.imp equal less⟩

theorem learningAndIllumination {surpass sage honest doubt : Prop}
    (more : surpass → sage) (sincere : sage → honest)
    (root : W → V ∧ D) (light : V → M) (openUp : M → T) (clear : M → ¬ doubt)
    (bright : honest → M) : surpass ∨ W → T ∧ ¬ doubt := by
  intro h
  rcases h with p|w
  · have m := bright (sincere (more p))
    exact ⟨openUp m,clear m⟩
  · exact (clarityWithoutDoubt root light openUp clear).1 w

theorem theBeginningOfTheFive {Act : Type}
    (move formed between incipient fine obscure stirred : Act → Prop)
    (first : ∀ x, move x ∧ ¬ formed x ∧ between x → incipient x)
    (minute : ∀ x, incipient x → fine x) (hidden : ∀ x, fine x → obscure x)
    (x : Act) {think grasp : Prop} (need : ¬ think → ¬ grasp)
    (identify : stirred x → move x ∧ ¬ formed x ∧ between x) :
    stirred x → incipient x ∧ obscure x ∧ (grasp → think) :=
  fun h => actingAfterDeliberation move formed between incipient fine obscure first minute hidden x
    need (identify h)

theorem dangerInActing {wrong extreme shame harm : Prop}
    (loss : wrong → shame) (further : wrong ∧ extreme → harm) :
    wrong → shame ∧ (extreme → harm) :=
  fun h => ⟨loss h,fun e => further ⟨h,e⟩⟩

theorem continualCorrection {continues checks follows revises shame teachable : Prop}
    (needs : continues → checks ∧ follows ∧ revises)
    (prior : revises → shame) (learn : shame → teachable) :
    continues → checks ∧ follows ∧ revises ∧ shame ∧ teachable := by
  intro c
  obtain ⟨p,t,g⟩ := needs c
  exact ⟨p,t,g,prior g,learn (prior g)⟩

theorem correctingTheMovement {turn revises gentleman free honest root : Prop}
    (change : turn → revises) (rank : revises → gentleman)
    (back : turn → free) (sincere : free → honest) (right : honest → root) :
    turn → gentleman ∧ free ∧ root := by
  intro h
  obtain ⟨f,s⟩ := returnFromError back sincere h
  exact ⟨rank (change h),f,right s⟩

theorem yanAtEase {sees forgets calm content : Prop}
    (less : sees → forgets) (peace : sees → calm) (enough : calm → content) :
    sees → forgets ∧ content :=
  fun g => ⟨less g,enough (peace g)⟩

theorem yanInPoverty {sees forgets calm content alike changed next : Prop}
    (less : sees → forgets) (peace : sees → calm) (enough : calm → content)
    (same : content → alike) (transform : alike → changed) (rank : changed → next) :
    sees → forgets ∧ alike ∧ changed ∧ next := by
  intro g
  obtain ⟨f,s⟩ := yanAtEase less peace enough g
  have u := same s
  have c := transform u
  exact ⟨f,u,c,rank c⟩

/- Zhang Zai, Zhengmeng, Taihe. The index marks succession only. -/
structure Taihe where
  qi : Nat → Prop
  things : Nat → Prop
  dispersed : Nat → Prop
  visible : Nat → Prop
  gather : ∀ i, qi i → ∃ j, i < j ∧ things j
  scatter : ∀ j, things j → ∃ k, j < k ∧ dispersed k
  remains : ∀ k, dispersed k → qi k
  hidden : ∀ k, dispersed k → ¬ visible k

variable (z : Taihe)

theorem fromGathering : ∀ i, z.qi i →
    ∃ j k, i < j ∧ z.things j ∧ j < k ∧ z.dispersed k := by
  intro i q
  obtain ⟨j,ij,f⟩ := z.gather i q
  obtain ⟨k,jk,d⟩ := z.scatter j f
  exact ⟨j,k,ij,f,jk,d⟩

theorem inTheFormless : ∀ i, z.qi i →
    ∃ k, i < k ∧ z.dispersed k ∧ z.qi k ∧ ¬ z.visible k := by
  intro i q
  obtain ⟨j,k,ij,_,jk,d⟩ := fromGathering z i q
  exact ⟨k,Nat.lt_trans ij jk,d,z.remains k d,z.hidden k d⟩

theorem alwaysFurther (i : Nat) (start : z.qi i) :
    ∀ n, ∃ k, i + n < k ∧ z.dispersed k ∧ z.qi k ∧ ¬ z.visible k := by
  intro n
  induction n with
  | zero => exact inTheFormless z i start
  | succ n ih =>
    obtain ⟨j,ij,_,q,_⟩ := ih
    obtain ⟨k,jk,d,q',h⟩ := inTheFormless z j q
    exact ⟨k,by omega,d,q',h⟩

theorem visibleAgain (showing : ∀ j, z.things j → z.visible j)
    (i : Nat) (start : z.qi i) :
    ∀ n, ∃ k j, i + n < k ∧ (z.dispersed k ∧ z.qi k ∧ ¬ z.visible k) ∧
      k < j ∧ z.things j ∧ z.visible j := by
  intro n
  obtain ⟨k,h,d,qi,hidden⟩ := alwaysFurther z i start n
  obtain ⟨j,hj,g⟩ := z.gather k qi
  exact ⟨k,j,h,⟨d,qi,hidden⟩,hj,g,showing j g⟩

theorem oneProcess (showing : ∀ j, z.things j → z.visible j)
    (i : Nat) (start : z.qi i) (phase : Nat → Prop)
    (scattered : ∀ t, z.dispersed t → phase t)
    (gathered : ∀ t, z.things t → phase t) :
    ∃ k j, k < j ∧ phase k ∧ ¬ z.visible k ∧ phase j ∧ z.visible j := by
  obtain ⟨k,j,_,⟨d,_,h⟩,lt,g,p⟩ := visibleAgain z showing i start 0
  exact ⟨k,j,lt,scattered k d,h,gathered j g,p⟩

theorem unseenButPresent (showing : ∀ j, z.things j → z.visible j)
    (i : Nat) (start : z.qi i) (li : Nat → Prop) (byLight : ∀ j, z.visible j → li j) :
    (¬ ∀ k, ¬ z.visible k → ¬ z.qi k) ∧
    ∀ n, ∃ k j, i + n < k ∧ (z.dispersed k ∧ z.qi k ∧ ¬ z.visible k) ∧
      k < j ∧ z.visible j ∧ li j := by
  constructor
  · intro gone
    obtain ⟨k,_,_,q,h⟩ := inTheFormless z i start
    exact gone k h q
  · intro n
    obtain ⟨k,j,h,d,lt,_,v⟩ := visibleAgain z showing i start n
    exact ⟨k,j,h,d,lt,v,byLight j v⟩

theorem preparedForAction {subtle ready effective secure nourish : Prop}
    (prepare : subtle → ready) (applyWell : ready → effective)
    (settle : effective → secure) (sustain : secure → nourish) :
    subtle → effective ∧ secure ∧ nourish := by
  intro h
  have e := applyWell (prepare h)
  exact ⟨e,settle e,sustain (settle e)⟩

theorem continuingTheirWork {subtle ready effective secure nourish mature shen hua deed will : Prop}
    (prepare : subtle → ready) (applyWell : ready → effective)
    (settle : effective → secure) (sustain : secure → nourish)
    (ripen : mature → shen ∧ hua) (tell : hua → deed) (inherit : shen → will) :
    subtle → nourish ∧ (mature → deed ∧ will) := by
  intro h
  refine ⟨(preparedForAction prepare applyWell settle sustain h).2.2,?_⟩
  intro m
  exact ⟨tell (ripen m).2, inherit (ripen m).1⟩

theorem bodyInBoth (body : Nat → Prop) (inForm : ∀ j, z.things j → body j)
    (spread : ∀ k, z.dispersed k → body k) (i : Nat) :
    z.qi i → ∃ j k, i < j ∧ j < k ∧ body j ∧ body k ∧ z.dispersed k := by
  intro q
  obtain ⟨j,k,h,g,f,d⟩ := fromGathering z i q
  exact ⟨j,k,h,f,inForm j g,spread k d,d⟩

theorem kinInDistress {Person : Type} (kin vulnerable alone : Person → Prop)
    (family : ∀ x, kin x) (condition : ∀ x, vulnerable x → alone x) :
    (∀ x, vulnerable x → kin x ∧ alone x) ∧
      ¬ ∃ x, vulnerable x ∧ ¬ (kin x ∧ alone x) := by
  have included : ∀ x, vulnerable x → kin x ∧ alone x :=
    fun x h => ⟨family x,condition x h⟩
  exact ⟨included,fun ⟨x,h,n⟩ => n (included x h)⟩

theorem temperamentAndForm (i : Nat) (start : z.qi i) (disposition hasForm : Nat → Prop)
    (formed : ∀ t, disposition t → hasForm t)
    (formless : ∀ t, z.dispersed t → ¬ hasForm t)
    (embodied : ∀ t, z.things t → hasForm t) :
    ∀ n, ∃ k j, i + n < k ∧ (z.dispersed k ∧ z.qi k ∧ ¬ z.visible k) ∧
      ¬ hasForm k ∧ ¬ disposition k ∧ k < j ∧ hasForm j := by
  intro n
  obtain ⟨k,b,d⟩ := alwaysFurther z i start n
  obtain ⟨j,r,g⟩ := z.gather k d.2.1
  have noForm := formless k d.1
  exact ⟨k,j,b,d,noForm,fun h => noForm (formed k h),r,embodied j g⟩

theorem returnToBalance {balanced restored present fulfilled heavenly : Prop}
    (back : balanced → restored) (kept : restored → present)
    (whole : balanced → fulfilled ∧ heavenly) :
    balanced → present ∧ fulfilled ∧ heavenly :=
  fun h => ⟨kept (back h),whole h⟩

theorem lifeAndDeath {balanced restored present fulfilled heavenly birth death : Prop}
    (back : balanced → restored) (kept : restored → present)
    (whole : balanced → fulfilled ∧ heavenly)
    (born : fulfilled → birth) (dying : birth → death) :
    balanced → present ∧ birth ∧ death := by
  intro h
  obtain ⟨p,f,_⟩ := returnToBalance back kept whole h
  exact ⟨p,born f,dying (born f)⟩

theorem natureAndPrinciples {balanced restored present fulfilled heavenly
    sincere understand nature mandate : Prop}
    (back : balanced → restored) (kept : restored → present)
    (whole : balanced → fulfilled ∧ heavenly)
    (light : sincere ∧ fulfilled → understand)
    (both : understand ∧ fulfilled → nature ∧ mandate) :
    balanced ∧ sincere → present ∧ understand ∧ nature ∧ mandate := by
  rintro ⟨h,c⟩
  obtain ⟨p,f,_⟩ := returnToBalance back kept whole h
  have u := light ⟨c,f⟩
  exact ⟨p,u,both ⟨u,f⟩⟩

theorem theReachOfHeart {Thing : Type} (embrace : Thing → Prop)
    {outside accord : Prop} (limit : (∃ x, ¬ embrace x) → outside)
    (heaven : outside → ¬ accord) :
    accord → ∀ x, embrace x :=
  fun a x => Classical.byContradiction fun n => heaven (limit ⟨x,n⟩) a

theorem kinAndTheReachOfHeart {Thing Person : Type} (asThing : Person → Thing)
    (embrace : Thing → Prop) {outside accord : Prop}
    (limit : (∃ x, ¬ embrace x) → outside) (heaven : outside → ¬ accord)
    (kin vulnerable alone : Person → Prop)
    (family : ∀ x, kin x) (condition : ∀ x, vulnerable x → alone x) :
    accord → ∀ x, vulnerable x → kin x ∧ alone x ∧ embrace (asThing x) := by
  intro a x h
  obtain ⟨k,c⟩ := (kinInDistress kin vulnerable alone family condition).1 x h
  exact ⟨k,c,theReachOfHeart embrace limit heaven a (asThing x)⟩

theorem gradualAndUnfathomed {both united hidden gradual shen hua : Prop}
    (unfathomed : both → hidden) (one : united ∧ hidden → shen) (phases : gradual → hua) :
    both ∧ united ∧ gradual → shen ∧ hua :=
  fun h => ⟨one ⟨h.2.1,unfathomed h.1⟩,phases h.2.2⟩

theorem speechAboutChange {both united hidden gradual shen hua slow fast express grasp : Prop}
    (unfathomed : both → hidden) (one : united ∧ hidden → shen) (phases : gradual → hua)
    (late : shen ∧ slow → ¬ express) (soon : hua ∧ fast → ¬ grasp) :
    both ∧ united ∧ gradual → (express → ¬ slow) ∧ (grasp → ¬ fast) := by
  intro h
  obtain ⟨s,c⟩ := gradualAndUnfathomed unfathomed one phases h
  exact ⟨fun e l => late ⟨s,l⟩ e,fun g f => soon ⟨c,f⟩ g⟩

theorem knowingAndUsing {subtle ready effective secure nourish notice know full : Prop}
    (prepare : subtle → ready) (applyWell : ready → effective)
    (settle : effective → secure) (sustain : secure → nourish)
    (clear : notice → know) (both : know ∧ effective → full) :
    notice ∧ subtle → full ∧ secure ∧ nourish := by
  rintro ⟨n,h⟩
  obtain ⟨e,s,d⟩ := preparedForAction prepare applyWell settle sustain h
  exact ⟨both ⟨clear n,e⟩,s,d⟩

theorem fulfillingTheNatureOfOthers {balanced fulfilled birth death
    sincere understand nature mandate others : Prop}
    (whole : balanced → fulfilled)
    (born : fulfilled → birth) (dying : birth → death)
    (light : sincere ∧ fulfilled → understand)
    (both : understand ∧ fulfilled → nature ∧ mandate)
    (extend : fulfilled → others) :
    balanced → fulfilled ∧ others ∧ birth ∧ death ∧ (sincere → understand ∧ nature ∧ mandate) := by
  intro h
  have f := whole h
  have b := born f
  exact ⟨f,extend f,b,dying b,fun c => ⟨light ⟨c,f⟩,both ⟨light ⟨c,f⟩,f⟩⟩⟩

theorem seeingAllAsOnesOwn {balanced fulfilled sage free : Prop}
    (whole : balanced → fulfilled)
    {Person Thing : Type} (p : Person → Thing) (own : Thing → Prop)
    (kin vulnerable alone : Person → Prop)
    (family : ∀ x, kin x) (condition : ∀ x, vulnerable x → alone x)
    (see : sage ∧ fulfilled ∧ free → ∀ y, own y) :
    balanced ∧ sage ∧ free → ∀ x, vulnerable x → kin x ∧ alone x ∧ own (p x) := by
  rintro ⟨b,s,f⟩ x v
  have h := whole b
  obtain ⟨k,a⟩ := (kinInDistress kin vulnerable alone family condition).1 x v
  exact ⟨k,a,see ⟨s,h,f⟩ (p x)⟩

theorem toMakeOnesOwn {Y : Type} (knows byRite owns : Y → Prop)
    (lack : ∀ x, knows x ∧ ¬ byRite x → ¬ owns x) :
    ∀ x, knows x ∧ owns x → byRite x :=
  fun x h => Classical.byContradiction fun n => lack x ⟨h.1,n⟩ h.2

theorem howTheWayComesForth {completed lasting right constant : Prop}
    (keep : completed → lasting) (out : lasting → right) (persist : completed → constant) :
    completed → lasting ∧ right ∧ constant :=
  fun h => ⟨keep h,out (keep h),persist h⟩

theorem continuityOfConduct {Y : Type} (knows byRite owns : Y → Prop)
    (lack : ∀ x, knows x ∧ ¬ byRite x → ¬ owns x) (x : Y)
    {completed lasting right constant fitting ready : Prop}
    (keep : completed → lasting) (out : lasting → right) (persist : completed → constant)
    (ease : completed → fitting ∧ ready) :
    knows x ∧ owns x → byRite x ∧ (completed → right ∧ constant ∧ fitting ∧ ready) := by
  intro h
  refine ⟨toMakeOnesOwn knows byRite owns lack x h,fun c => ?_⟩
  have a := howTheWayComesForth keep out persist c
  exact ⟨a.2.1,a.2.2,ease c⟩

theorem aSettledPractice {learn free rise understand steady : Prop}
    (release : learn → free) (up : free → rise) (light : rise → understand)
    (keep : learn → steady) : learn → free ∧ understand ∧ steady :=
  fun h => ⟨release h,light (up (release h)),keep h⟩

theorem theNarrowTemper {learn free rise understand steady resolve able : Prop}
    (release : learn → free) (up : free → rise) (light : rise → understand)
    (keep : learn → steady) (can : resolve → able) :
    resolve ∧ learn → able ∧ understand ∧ steady := by
  rintro ⟨r,l⟩
  obtain ⟨_,a,b⟩ := aSettledPractice release up light keep l
  exact ⟨can r,a,b⟩

theorem seekingTheChange {seek outside discover see : Prop}
    (loss : ¬ seek → outside ∧ ¬ discover ∧ ¬ see) : discover ∨ see → seek :=
  fun h => Classical.byContradiction fun n => h.elim (loss n).2.1 (loss n).2.2

theorem inquiryAfterFulfilment {balanced restored present fulfilled heavenly
    sincere understand seek outside discover see : Prop}
    (back : balanced → restored) (kept : restored → present)
    (whole : balanced → fulfilled ∧ heavenly)
    (light : sincere ∧ fulfilled → understand)
    (loss : ¬ seek → outside ∧ ¬ discover ∧ ¬ see)
    (actual : understand → discover) :
    balanced ∧ sincere → present ∧ understand ∧ seek := by
  intro h
  obtain ⟨p,f,_⟩ := returnToBalance back kept whole h.1
  have u := light ⟨h.2,f⟩
  exact ⟨p,u,seekingTheChange loss (.inl (actual u))⟩

theorem stillLearningAfterCompletion {Person : Type} (c : Person)
    (completed lasting right constant advance stop : Person → Prop)
    (keep : completed c → lasting c) (out : lasting c → right c)
    (persist : completed c → constant c)
    (done : completed c) (further : advance c) (goOn : advance c → ¬ stop c) :
    right c ∧ constant c ∧ ¬ ∀ x, completed x → stop x := by
  obtain ⟨_,o,n⟩ := howTheWayComesForth keep out persist done
  exact ⟨o,n,fun all => goOn further (all c done)⟩

theorem theSageAtEase {Y : Type} (knows byRite owns : Y → Prop)
    (lack : ∀ x, knows x ∧ ¬ byRite x → ¬ owns x) (x : Y)
    {completed lasting right constant fitting ready calm : Prop}
    (keep : completed → lasting) (out : lasting → right) (persist : completed → constant)
    (ease : completed → fitting ∧ ready) (steady : completed → calm)
    {balanced fulfilled sage free : Prop}
    (sageAtEase : completed → sage)
    (whole : balanced → fulfilled)
    {Person Thing : Type} (p : Person → Thing) (own : Thing → Prop)
    (kin vulnerable alone : Person → Prop)
    (family : ∀ y, kin y) (condition : ∀ y, vulnerable y → alone y)
    (see : sage ∧ fulfilled ∧ free → ∀ y, own y) :
    knows x ∧ owns x ∧ completed → byRite x ∧ right ∧ constant ∧ fitting ∧ ready ∧ calm ∧ sage ∧
      (balanced ∧ free → ∀ y, vulnerable y → kin y ∧ alone y ∧ own (p y)) := by
  rintro ⟨k,h,c⟩
  obtain ⟨b,g⟩ := continuityOfConduct knows byRite owns lack x keep out persist ease ⟨k,h⟩
  obtain ⟨r,t,m,n⟩ := g c
  have s := sageAtEase c
  exact ⟨b,r,t,m,n,steady c,s,fun u => seeingAllAsOnesOwn whole p own kin vulnerable alone
    family condition see ⟨u.1,s,u.2⟩⟩

inductive Three where
  | sky | earth | human

theorem theThreeInPairs (paired way : Three → Prop)
    (a : paired .sky) (b : paired .earth) (c : paired .human)
    (includes : ∀ x, paired x → way x) :
    ∀ x, paired x ∧ way x := by
  intro x
  have h : paired x := by cases x <;> assumption
  exact ⟨h,includes x h⟩

theorem respondingToTheTime (paired way root : Three → Prop)
    (a : paired .sky) (b : paired .earth) (c : paired .human)
    (includes : ∀ x, paired x → way x)
    {knows broken visible : Prop} (need : knows → ∀ x, root x)
    (lost : broken → ¬ visible) :
    (knows → ∀ x, way x ∧ root x) ∧ (visible → ¬ broken) :=
  ⟨fun h x => ⟨(theThreeInPairs paired way a b c includes x).2,need h x⟩,fun e d => lost d e⟩

theorem theSkyAndItsTwo (paired : Three → Prop)
    (a : paired .sky)
    {united hidden gradual shen hua : Prop}
    (unfathomed : paired .sky → hidden)
    (one : united ∧ hidden → shen) (phases : gradual → hua) :
    united ∧ gradual → shen ∧ hua :=
  fun h => gradualAndUnfathomed unfathomed one phases
    ⟨a,h⟩

theorem theFifthPlaceOfQian {completed lasting right constant sage position fitting : Prop}
    (keep : completed → lasting) (out : lasting → right) (persist : completed → constant)
    (level : completed → sage ∧ position) (centre : sage → fitting) :
    completed → right ∧ constant ∧ position ∧ fitting := by
  intro h
  obtain ⟨_,r,c⟩ := howTheWayComesForth keep out persist h
  obtain ⟨s,p⟩ := level h
  exact ⟨r,c,p,centre s⟩

theorem howLearningBecomesOnesOwn {Y : Type} (knows byRite owns learn understand : Y → Prop)
    (lack : ∀ x, knows x ∧ ¬ byRite x → ¬ owns x) (x : Y)
    {free rise steady resolve able : Prop}
    (release : learn x → free) (up : free → rise) (light : rise → understand x)
    (keep : learn x → steady) (can : resolve → able) (reached : understand x → knows x) :
    resolve ∧ learn x → able ∧ understand x ∧ steady ∧ (owns x → byRite x) := by
  intro h
  obtain ⟨a,m,s⟩ := theNarrowTemper release up light keep can h
  exact ⟨a,m,s,fun o => toMakeOnesOwn knows byRite owns lack x ⟨reached m,o⟩⟩

theorem recognisingAFault {Fault : Type} {faithful : Prop} (fault knows repeats : Fault → Prop)
    (notice : faithful → ∀ x, fault x → knows x)
    (cease : ∀ x, fault x ∧ knows x → ¬ repeats x) :
    faithful → ∀ x, fault x → knows x ∧ ¬ repeats x := by
  intro n x e
  have k := notice n x e
  exact ⟨k,cease x ⟨e,k⟩⟩

theorem thePointOfRecognition {Fault : Type} {faithful : Prop}
    (fault knows repeats trace sees : Fault → Prop)
    (notice : faithful → ∀ x, fault x → knows x)
    (cease : ∀ x, fault x ∧ knows x → ¬ repeats x)
    (minute : ∀ x, fault x ∧ trace x ∧ knows x → sees x) :
    faithful → ∀ x, fault x ∧ trace x → sees x ∧ ¬ repeats x := by
  intro n x e
  obtain ⟨k,r⟩ := recognisingAFault fault knows repeats notice cease n x e.1
  exact ⟨minute x ⟨e.1,e.2,k⟩,r⟩

theorem theThreeMonths {Time Fault : Type} (faithful : Time → Prop)
    (fault knows repeats trace sees : Time → Fault → Prop)
    (notice : ∀ t, faithful t → ∀ x, fault t x → knows t x)
    (cease : ∀ t x, fault t x ∧ knows t x → ¬ repeats t x)
    (minute : ∀ t x, fault t x ∧ trace t x ∧ knows t x → sees t x)
    (period : ∀ t, faithful t) :
    ∀ t x, fault t x ∧ trace t x → sees t x ∧ ¬ repeats t x :=
  fun t => thePointOfRecognition (fault t) (knows t) (repeats t) (trace t) (sees t)
    (notice t) (cease t) (minute t) (period t)

theorem thePowerOfYarrow {round reaches touches deep : Prop}
    (openUp : round → reaches) (move : reaches → touches)
    (need : ¬ deep → ¬ reaches) : round → touches ∧ deep := by
  intro c
  have t := openUp c
  exact ⟨move t,Classical.byContradiction fun n => need n t⟩

theorem whatIsShown {sign clear echo exchange : Prop}
    (reveal : sign → clear) (answer : clear → exchange) (respond : echo → exchange) :
    sign ∨ echo → exchange :=
  fun h => h.elim (fun s => answer (reveal s)) respond

theorem comingAndPast {openEarly discern settle coming past spirit : Prop}
    (foresee : openEarly → coming) (keep : discern ∧ settle → past)
    (quality : coming ∧ past → spirit) :
    openEarly ∧ discern ∧ settle → coming ∧ past ∧ spirit := by
  intro h
  have k := foresee h.1
  have b := keep h.2
  exact ⟨k,b,quality ⟨k,b⟩⟩

theorem aidInDivination {openEarly discern settle coming past spirit aid : Prop}
    (foresee : openEarly → coming) (keep : discern ∧ settle → past)
    (quality : coming ∧ past → spirit) (help : spirit → aid) :
    openEarly ∧ discern ∧ settle → aid := by
  intro h
  exact help (comingAndPast foresee keep quality h).2.2

theorem foreknowledgeInCounsel {honour coming numbers foresight : Prop}
    (seek : honour → coming) (foresee : numbers ∧ coming → foresight) :
    numbers ∧ honour → foresight :=
  fun h => foresee ⟨h.1,seek h.2⟩

theorem theThreeUses {round square lines reaches settles decides book trouble withdrawal : Prop}
    (openUp : round → reaches) (fix : square → settles) (resolve : lines → decides)
    (together : book ∧ reaches ∧ settles ∧ decides → trouble ∧ withdrawal) :
    book ∧ round ∧ square ∧ lines → trouble ∧ withdrawal :=
  fun h => together ⟨h.1,openUp h.2.1,fix h.2.2.1,resolve h.2.2.2⟩

theorem whereAnxietiesAreClear
    {round square lines reaches settles decides book trouble withdrawal : Prop}
    {openEarly settle coming past spirit aid : Prop}
    (openUp : round → reaches) (fix : square → settles) (resolve : lines → decides)
    (together : book ∧ reaches ∧ settles ∧ decides → trouble ∧ withdrawal)
    (foresee : openEarly → coming) (keep : trouble ∧ settle → past)
    (quality : coming ∧ past → spirit) (help : spirit → aid)
    (s : book ∧ round ∧ square ∧ lines) : withdrawal ∧ (openEarly ∧ settle → aid) := by
  obtain ⟨m,l⟩ := theThreeUses openUp fix resolve together s
  exact ⟨l,fun p => aidInDivination foresee keep quality help ⟨p.1,m,p.2⟩⟩

theorem atTheTimeOfConsultation {echo exchange ask honour coming numbers foresight : Prop}
    (seek : honour → coming) (foresee : numbers ∧ coming → foresight)
    (respond : echo → exchange) (response : ask → echo) :
    ask ∧ honour ∧ numbers → exchange ∧ foresight :=
  fun h => ⟨respond (response h.1),foreknowledgeInCounsel seek foresee ⟨h.2.2,h.2.1⟩⟩

theorem movementInTheRound {Time : Type} (before : Time → Time → Prop)
    (move rest : Time → Prop)
    (stillFirst : ∀ t, move t → ∃ u, before u t ∧ rest u)
    (moveFirst : ∀ u, rest u → ∃ v, before v u ∧ move v) :
    ∀ t, move t → ∃ u v, before v u ∧ before u t ∧ move v ∧ rest u := by
  intro t m
  obtain ⟨u,a,r⟩ := stillFirst t m
  obtain ⟨v,b,k⟩ := moveFirst u r
  exact ⟨u,v,b,a,k,r⟩

theorem noFirstMovement {Time : Type} (before : Time → Time → Prop)
    (move rest : Time → Prop)
    (stillFirst : ∀ t, move t → ∃ u, before u t ∧ rest u)
    (moveFirst : ∀ u, rest u → ∃ v, before v u ∧ move v)
    (earlier : ∀ v u t, before v u ∧ before u t → before v t) :
    ¬ ∃ t, move t ∧ ¬ ∃ v, before v t ∧ move v := by
  rintro ⟨t,m,n⟩
  obtain ⟨u,v,b,a,h,_⟩ := movementInTheRound before move rest stillFirst moveFirst t m
  exact n ⟨v,earlier v u t ⟨b,a⟩,h⟩

theorem principleInQi {Thing : Type} (qi li : Thing → Prop)
    (first : ¬ ∃ x, qi x ∧ ¬ li x) (second : ¬ ∃ x, li x ∧ ¬ qi x) :
    ∀ x, qi x ↔ li x :=
  fun x => ⟨fun q => Classical.byContradiction fun n => first ⟨x,q,n⟩,
    fun l => Classical.byContradiction fun n => second ⟨x,l,n⟩⟩

theorem formationAndEndowment {Thing : Type} {change elements interact life : Prop}
    (generate : change → elements) (produce : interact ∧ elements → life)
    (qi li : Thing → Prop) (formed : life → ∀ x, qi x)
    (first : ¬ ∃ x, qi x ∧ ¬ li x) :
    change ∧ interact → elements ∧ ∀ x, qi x ∧ li x := by
  intro h
  obtain ⟨e,l⟩ := twoAndFive generate produce h
  exact ⟨e,fun x => ⟨formed l x,Classical.byContradiction fun n => first ⟨x,formed l x,n⟩⟩⟩

theorem yangInTheRound {Time : Type} (before : Time → Time → Prop)
    (move rest yang : Time → Prop)
    (stillFirst : ∀ t, move t → ∃ u, before u t ∧ rest u)
    (moveFirst : ∀ u, rest u → ∃ v, before v u ∧ move v)
    (earlier : ∀ v u t, before v u ∧ before u t → before v t)
    (isYang : ∀ t, yang t ↔ move t) :
    ¬ ∃ t, yang t ∧ ¬ ∃ v, before v t ∧ yang v := by
  rintro ⟨t,y,n⟩
  apply noFirstMovement before move rest stillFirst moveFirst earlier
  exact ⟨t,(isYang t).mp y,fun ⟨v,b,m⟩ => n ⟨v,b,(isYang v).mpr m⟩⟩

theorem lifeInTheRound {Time Thing : Type} (before : Time → Time → Prop)
    (move rest yang : Time → Prop)
    (stillFirst : ∀ t, move t → ∃ u, before u t ∧ rest u)
    (moveFirst : ∀ u, rest u → ∃ v, before v u ∧ move v)
    (earlier : ∀ v u t, before v u ∧ before u t → before v t)
    (isYang : ∀ t, yang t ↔ move t) (t : Time)
    {change elements interact life : Prop}
    (generate : change → elements) (produce : interact ∧ elements → life)
    (qi li : Thing → Prop) (formed : life → ∀ x, qi x)
    (first : ¬ ∃ x, qi x ∧ ¬ li x) :
    yang t ∧ change ∧ interact → (∃ v, before v t ∧ yang v) ∧ elements ∧ ∀ x, qi x ∧ li x := by
  rintro ⟨y,h⟩
  have n := yangInTheRound before move rest yang stillFirst moveFirst earlier isYang
  exact ⟨Classical.byContradiction fun none => n ⟨t,y,none⟩,
         formationAndEndowment generate produce qi li formed first h⟩

theorem natureInItsConstitution {Thing : Type} {change elements interact life : Prop}
    (generate : change → elements) (produce : interact ∧ elements → life)
    (qi li nature : Thing → Prop) (formed : life → ∀ x, qi x)
    (first : ¬ ∃ x, qi x ∧ ¬ li x)
    (endowed : ∀ x, li x → nature x) :
    change ∧ interact → ∀ x, li x ∧ (qi x ∧ nature x) := by
  intro h x
  obtain ⟨q,l⟩ := (formationAndEndowment generate produce qi li formed first h).2 x
  exact ⟨l,q,endowed x l⟩

theorem everydayWay {Person Act Principle : Type}
    (follow : Person → Prop) (due : Person → Act → Principle → Prop)
    (has : Person → Principle → Prop)
    (way : ∀ x, follow x → ∀ s, ∃ r, due x s r)
    (heart : ∀ x s r, due x s r → has x r) :
    ∀ x, follow x → ∀ s, ∃ r, due x s r ∧ has x r := by
  intro x f s
  obtain ⟨r,h⟩ := way x f s
  exact ⟨r,h,heart x s r h⟩

theorem beforeExpression {still nature impartial centre timely root : Prop}
    (unexpressed : still → nature ∧ impartial) (middle : still ∧ impartial → centre)
    (needed : timely → centre) (ground : centre → root) :
    (still → nature ∧ root) ∧ (timely → root) :=
  ⟨fun h => ⟨(unexpressed h).1,ground (middle ⟨h,(unexpressed h).2⟩)⟩,
    fun t => ground (needed t)⟩

theorem measureInEachResponse {Occasion : Type} (j : Occasion)
    (measure : Occasion → Nat) (apt : Occasion → Prop)
    (given : measure j = 3 ∨ measure j = 4 ∨ measure j = 7 ∨ measure j = 8)
    (due : apt j → measure j = 5) :
    ¬ ∀ i, apt i := by
  intro every
  have := due (every j)
  omega

theorem harmonyAndTheWay {Person Act Principle Occasion : Type}
    (follow : Person → Prop) (due : Person → Act → Principle → Prop)
    (has : Person → Principle → Prop)
    (way : ∀ x, follow x → ∀ s, ∃ r, due x s r)
    (heart : ∀ x s r, due x s r → has x r)
    (felt apt : Person → Occasion → Prop) (harmony : Person → Prop)
    (even : ∀ x, (∃ i, felt x i) ∧ (∀ i, felt x i → apt x i) → harmony x)
    (common : ∀ x, harmony x → follow x) :
    ∀ x, (∃ i, felt x i) ∧ (∀ i, felt x i → apt x i) →
      harmony x ∧ ∀ s, ∃ r, due x s r ∧ has x r :=
  fun x h => ⟨even x h,everydayWay follow due has way heart x (common x (even x h))⟩

theorem guardingInBoth {Time : Type} (still stir alone guard extra : Time → Prop)
    (always : ∀ t, guard t) (particular : ∀ t, alone t → extra t) :
    ∀ t, (still t → guard t) ∧ (stir t ∧ alone t → guard t ∧ extra t) :=
  fun t => ⟨fun _ => always t,fun h => ⟨always t,particular t h.2⟩⟩

theorem reachingTheUtmost {centre harmony place growth settled thrive : Prop}
    (order : centre → place) (nurture : harmony → growth)
    (abide : place → settled) (live : growth → thrive) :
    centre ∧ harmony → place ∧ settled ∧ growth ∧ thrive := by
  intro h
  have p := order h.1
  have g := nurture h.2
  exact ⟨p,abide p,g,live g⟩

theorem positionAndGrowth {guarded watched centre harmony place growth settled thrive : Prop}
    (quiet : guarded → centre) (respond : watched → harmony)
    (order : centre → place) (nurture : harmony → growth)
    (abide : place → settled) (live : growth → thrive) :
    guarded ∧ watched → place ∧ settled ∧ growth ∧ thrive := by
  intro h
  exact reachingTheUtmost order nurture abide live ⟨quiet h.1,respond h.2⟩

theorem whereToFindTheCentre {still nature impartial centre root : Prop}
    (unexpressed : still → nature ∧ impartial) (middle : still ∧ impartial → centre)
    (ground : centre → root)
    {Occasion : Type} (j : Occasion) (measure : Occasion → Nat) (apt : Occasion → Prop)
    (given : measure j = 3 ∨ measure j = 4 ∨ measure j = 7 ∨ measure j = 8)
    (due : apt j → measure j = 5) (atRest : still) :
    impartial ∧ root ∧ ¬ ∀ i, apt i :=
  ⟨(unexpressed atRest).2,
   ground (middle ⟨atRest,(unexpressed atRest).2⟩),
   measureInEachResponse j measure apt given due⟩

theorem careThroughout {Time : Type} (still stir alone guard extra nurture inspect : Time → Prop)
    (always : ∀ t, guard t) (particular : ∀ t, alone t → extra t)
    (both : ∀ t, nurture t ∧ inspect t) (t u : Time) :
    still t ∧ stir u ∧ alone u →
    (guard t ∧ nurture t ∧ inspect t) ∧ (guard u ∧ nurture u ∧ inspect u ∧ extra u) := by
  rintro ⟨h,q⟩
  have check := guardingInBoth still stir alone guard extra always particular
  obtain ⟨g,m⟩ := (check u).2 q
  exact ⟨⟨(check t).1 h,both t⟩,g,(both u).1,(both u).2,m⟩

theorem whatTheOldReadingSpanned {Time : Type} (still expressed : Time → Prop)
    (sense : ∀ t, still t → ¬ expressed t)
    (quiet : ∃ t, still t) : ¬ ∀ t, expressed t := by
  obtain ⟨t,u⟩ := quiet
  exact fun all => sense t u (all t)

theorem noDimnessBeforeThought {Time : Type} (still expressed nurture think aware : Time → Prop)
    (v : Time) {nature impartial centre root : Prop}
    (unexpressed : still v → nature ∧ impartial) (middle : still v ∧ impartial → centre)
    (ground : centre → root)
    (sense : ∀ t, still t → ¬ expressed t)
    (care : ∀ t, still t ∧ nurture t → ¬ think t ∧ aware t)
    (u : still v) (s : nurture v) :
    (¬ ∀ t, expressed t) ∧ root ∧ ¬ think v ∧ aware v :=
  ⟨whatTheOldReadingSpanned still expressed sense ⟨v,u⟩,
    ground (middle ⟨u,(unexpressed u).2⟩),care v ⟨u,s⟩⟩

theorem careAlreadyThere {Time : Type} (still stir alone guard extra nurture inspect aware : Time → Prop)
    (always : ∀ t, guard t) (particular : ∀ t, alone t → extra t)
    (both : ∀ t, nurture t ∧ inspect t) (t u : Time)
    (wake : ∀ v, still v ∧ nurture v → aware v) :
    still t ∧ stir u ∧ alone u → guard t ∧ nurture t ∧ aware t ∧ guard u ∧ inspect u ∧ extra u := by
  intro h
  obtain ⟨x,y⟩ := careThroughout still stir alone guard extra nurture inspect always particular both t u h
  exact ⟨x.1,x.2.1,wake t ⟨h.1,x.2.1⟩,y.1,y.2.2⟩

theorem theContinuanceOfLife {Time : Type} (before : Time → Time → Prop)
    (move rest yang : Time → Prop) (t : Time)
    (stillFirst : ∀ s, move s → ∃ u, before u s ∧ rest u)
    (moveFirst : ∀ u, rest u → ∃ v, before v u ∧ move v)
    (earlier : ∀ v u s, before v u ∧ before u s → before v s)
    (isYang : ∀ s, yang s ↔ move s) {extreme returns living : Prop}
    (stop : ¬ living ∧ extreme → ¬ returns) :
    extreme ∧ returns ∧ yang t → living ∧ ∃ v, before v t ∧ yang v := by
  rintro ⟨e,r,y⟩
  have n := yangInTheRound before move rest yang stillFirst moveFirst earlier isYang
  exact ⟨Classical.byContradiction (fun l => stop ⟨l,e⟩ r),
    Classical.byContradiction fun a => n ⟨t,y,a⟩⟩

theorem lettersAndAgreement {Person : Type} (wrote assents : Person → Prop)
    (z : Person) (sent : ∀ x, wrote x) (reply : assents z)
    (only : ∀ x, assents x → x = z) :
    wrote z ∧ assents z ∧ ∀ x, x ≠ z → wrote x ∧ ¬ assents x :=
  ⟨sent z,reply,fun x d => ⟨sent x,fun h => d (only x h)⟩⟩

theorem readingFromTheOpeningWords {Time : Type} (still expressed ought : Time → Prop)
    (sense : ∀ t, still t → ¬ expressed t) (appears : ∃ t, still t)
    (care : ∀ t, still t → ought t) :
    (¬ ∀ t, expressed t) ∧ ∃ t, still t ∧ ought t ∧ ¬ expressed t := by
  have n := whatTheOldReadingSpanned still expressed sense appears
  obtain ⟨v,h⟩ := appears
  exact ⟨n,v,h,care v h,sense v h⟩

theorem theHeartInBoth {Time : Type} (still nurture think aware : Time → Prop)
    (v : Time) {nature impartial centre root : Prop}
    (unexpressed : still v → nature ∧ impartial) (middle : still v ∧ impartial → centre)
    (ground : centre → root)
    (care : ∀ t, still t ∧ nurture t → ¬ think t ∧ aware t)
    (h : still v) (s : nurture v)
    (heart moved : Time → Prop) (u : Time) (always : ∀ t, heart t)
    (meeting : moved u) (arise : moved u → think u) :
    heart v ∧ heart u ∧ aware v ∧ root ∧ v ≠ u := by
  have r := ground (middle ⟨h,(unexpressed h).2⟩)
  obtain ⟨n,a⟩ := care v ⟨h,s⟩
  exact ⟨always v,always u,a,r,fun eq => n (eq.symm ▸ arise meeting)⟩

theorem carePrecedingReflection {Time : Type} (still expressed ought visible : Time → Prop)
    (sense : ∀ t, still t → ¬ expressed t) (appears : ∃ t, still t)
    (care : ∀ t, still t → ought t) (seen : ∀ t, visible t → expressed t) :
    ∃ t, still t ∧ ought t ∧ ¬ visible t := by
  obtain ⟨t,u,n,e⟩ := (readingFromTheOpeningWords still expressed ought sense appears care).2
  exact ⟨t,u,n,fun v => e (seen t v)⟩

theorem whenAffairsCome {Time : Type}
    (still expressed ought visible respect evident precise : Time → Prop) (meets : Time → Time → Prop)
    (sense : ∀ t, still t → ¬ expressed t) (appears : ∃ t, still t)
    (care : ∀ t, still t → ought t) (seen : ∀ t, visible t → expressed t)
    (work : ∀ v, still v ∧ respect v → ∀ u, meets v u → evident u ∧ precise u) :
    ∃ v, still v ∧ ought v ∧ ¬ visible v ∧ (respect v → ∀ u, meets v u → evident u ∧ precise u) := by
  obtain ⟨v,h,n,k⟩ := carePrecedingReflection still expressed ought visible sense appears care seen
  exact ⟨v,h,n,k,fun j => work v ⟨h,j⟩⟩

theorem respectThroughSpeechAndSilence {Time : Type}
    (still expressed ought visible respect evident precise : Time → Prop) (meets : Time → Time → Prop)
    (sense : ∀ t, still t → ¬ expressed t) (appears : ∃ t, still t)
    (care : ∀ t, still t → ought t) (seen : ∀ t, visible t → expressed t)
    (work : ∀ v, still v ∧ respect v → ∀ u, meets v u → evident u ∧ precise u)
    (heart attends : Time → Prop)
    (master : ∀ t, heart t)
    (everywhere : (∀ t, heart t) → ∀ t, attends t)
    (preserves : ∀ t, still t ∧ attends t → respect t) :
    ∃ v, still v ∧ ¬ expressed v ∧ heart v ∧ ought v ∧ ¬ visible v ∧ respect v ∧
      ∀ u, meets v u → evident u ∧ precise u := by
  obtain ⟨v,h,n,k,f⟩ := whenAffairsCome still expressed ought visible respect evident precise
    meets sense appears care seen work
  have j := preserves v ⟨h,everywhere master v⟩
  exact ⟨v,h,sense v h,master v,n,k,j,f j⟩

theorem theHeartBeforeStirring {Time : Type} (still expressed ought visible heart nature : Time → Prop)
    (sense : ∀ t, still t → ¬ expressed t) (appears : ∃ t, still t)
    (care : ∀ t, still t → ought t) (seen : ∀ t, visible t → expressed t)
    (master : ∀ t, heart t) (one : ∀ t, still t → nature t) :
    ∃ t, ought t ∧ ¬visible t ∧ heart t ∧ nature t := by
  obtain ⟨t,u,n,k⟩ := carePrecedingReflection still expressed ought visible sense appears care seen
  exact ⟨t,n,k,master t,one t u⟩

structure Learning (S : Type) where
  longWork : Prop
  sees : S → Prop
  reaches : S → Prop
  clear : S → Prop
  investigated : S → Prop
  complete : S → Prop
  thorough : longWork → ∃ t, sees t
  things : ∀ t, sees t → reaches t
  mind : ∀ t, sees t → clear t
  objects : ∀ t, reaches t → investigated t
  knowledge : ∀ t, clear t → complete t

variable {S : Type} (u : Learning S)

theorem quotesForEarlierAction {heart first lack troubled hurried : Prop}
    (omit : heart ∧ first → lack) (harm : lack → troubled ∧ hurried) :
    heart ∧ first → troubled ∧ hurried :=
  fun h => harm (omit h)

theorem actualCareAtRest {Person Act Principle Occasion : Type}
    (follow : Person → Prop) (due : Person → Act → Principle → Prop)
    (has : Person → Principle → Prop)
    (way : ∀ x, follow x → ∀ s, ∃ r, due x s r)
    (heart : ∀ x s r, due x s r → has x r)
    (felt apt : Person → Occasion → Prop) (harmony kept : Person → Prop)
    (even : ∀ x, (∃ i, felt x i) ∧ (∀ i, felt x i → apt x i) → harmony x)
    (common : ∀ x, harmony x → follow x)
    (measure : ∀ x, kept x → ∀ i, felt x i → apt x i) :
    ∀ x, kept x ∧ (∃ i, felt x i) → harmony x ∧ ∀ s, ∃ r, due x s r ∧ has x r :=
  fun x h => harmonyAndTheWay follow due has way heart felt apt harmony even common x ⟨h.2,measure x h.1⟩

theorem theTwoReadingsOfRest {Time : Type}
    (still expressed nurture think aware kun fu : Time → Prop) (v : Time)
    {nature impartial centre root : Prop}
    (unexpressed : still v → nature ∧ impartial) (middle : still v ∧ impartial → centre)
    (ground : centre → root)
    (sense : ∀ t, still t → ¬ expressed t)
    (care : ∀ t, still t ∧ nurture t → ¬ think t ∧ aware t)
    (u : still v) (s : nurture v)
    (quiet : ¬ think v → kun v) (wake : aware v → fu v) :
    (¬ ∀ t, expressed t) ∧ root ∧ kun v ∧ fu v := by
  obtain ⟨n,r,t,a⟩ := noDimnessBeforeThought still expressed nurture think aware v
    unexpressed middle ground sense care u s
  exact ⟨n,r,quiet t,wake a⟩

-- 四庫本卷三十二〈答張欽夫〉「諸説例䝉印可」札，接《中庸章句》第一章「致」字訓。
theorem theHeartThroughStillnessAndResponse
    {hold discern quiet alert continuous humane centre harmony place growth settled thrive : Prop}
    (within : hold → quiet) (amid : discern → alert)
    (runs : quiet ∧ alert → continuous ∧ humane)
    (reach : continuous ∧ humane → centre ∧ harmony)
    (order : centre → place) (nurture : harmony → growth)
    (abide : place → settled) (live : growth → thrive) :
    hold ∧ discern → continuous ∧ humane ∧ place ∧ settled ∧ growth ∧ thrive := by
  intro h
  have c := runs ⟨within h.1,amid h.2⟩
  exact ⟨c.1,c.2,reachingTheUtmost order nurture abide live (reach c)⟩

/- Zhu Xi, supplement to Daxue zhangju V, and glosses on the classic. -/
theorem atInsight (work : u.longWork) :
    ∃ t, u.sees t ∧ u.investigated t ∧ u.complete t :=
  inquiryAndKnowledge u.longWork u.sees u.reaches u.clear u.investigated u.complete
    u.thorough u.things u.mind u.objects u.knowledge work

theorem noMissingPrinciple {R : Type} (examined : S → R → Prop)
    (gap : ∀ t, (∃ r, ¬ examined t r) → ¬ u.complete t) (work : u.longWork) :
    ∃ t, u.investigated t ∧ u.complete t ∧ ∀ r, ¬ ¬ examined t r := by
  obtain ⟨t,_,a,b⟩ := atInsight u work
  exact ⟨t,a,b,noGap (examined t) (u.complete t) (gap t) b⟩

theorem principlesOfDailyAction {Person Act Principle : Type}
    (follow : Person → Prop) (due : Person → Act → Principle → Prop)
    (has : Person → Principle → Prop)
    (way : ∀ x, follow x → ∀ s, ∃ r, due x s r)
    (heart : ∀ x s r, due x s r → has x r)
    (examined : S → Principle → Prop)
    (gap : ∀ t, (∃ r, ¬ examined t r) → ¬ u.complete t) (x : Person) :
    u.longWork ∧ follow x → ∃ t, u.investigated t ∧ u.complete t ∧
      ∀ s, ∃ r, due x s r ∧ has x r ∧ ¬ ¬ examined t r := by
  rintro ⟨w,f⟩
  obtain ⟨t,i,c,e⟩ := noMissingPrinciple u examined gap w
  refine ⟨t,i,c,?_⟩
  intro s
  obtain ⟨r,d,h⟩ := everydayWay follow due has way heart x f s
  exact ⟨r,d,h,e r⟩

theorem teachingWhatIsDue {Person Act Principle : Type}
    (follow : Person → Prop) (due : Person → Act → Principle → Prop)
    (has : Person → Principle → Prop)
    (way : ∀ x, follow x → ∀ s, ∃ r, due x s r)
    (heart : ∀ x s r, due x s r → has x r)
    (difference : Act → Prop) (adjust law : Act → Principle → Prop)
    (x : Person) (s : Act)
    (teach : ∀ r, due x s r ∧ difference s → adjust s r)
    (guide : ∀ r, adjust s r → law s r) :
    follow x ∧ difference s → ∃ r, due x s r ∧ has x r ∧ law s r := by
  rintro ⟨f,d⟩
  obtain ⟨r,a,h⟩ := everydayWay follow due has way heart x f s
  exact ⟨r,a,h,guide r (teach r ⟨a,d⟩)⟩

theorem canSetRight (can : S → S → Prop) (sincere upright : S → Prop)
    (intent : ∀ t, u.complete t → ∃ v, can t v ∧ sincere v)
    (mind : ∀ v, sincere v → ∃ w, can v w ∧ upright w) (work : u.longWork) :
    ∃ t v w, u.investigated t ∧ u.complete t ∧ can t v ∧ sincere v ∧ can v w ∧ upright w := by
  obtain ⟨t,_,a,b⟩ := atInsight u work
  obtain ⟨v,w,tv,e,vw,r⟩ := sincerityAndRectification can u.complete sincere upright intent mind t b
  exact ⟨t,v,w,a,b,tv,e,vw,r⟩

variable (knowsEnd fixed : S → Prop)
    (recognise : ∀ t, u.investigated t ∧ u.complete t → knowsEnd t)
    (direct : ∀ t, knowsEnd t → fixed t)

theorem knowingTheEnd (investigated complete stop resolved : S → Prop)
    (recognizeAt : ∀ t, investigated t ∧ complete t → stop t)
    (direction : ∀ t, stop t → resolved t) :
    ∀ t, investigated t ∧ complete t → stop t ∧ resolved t := by
  intro t both
  have k := recognizeAt t both
  exact ⟨k,direction t k⟩

theorem discernmentAndTheEnd {Act : Type}
    (move formed between incipient fine obscure stirred : Act → Prop)
    (first : ∀ x, move x ∧ ¬ formed x ∧ between x → incipient x)
    (minute : ∀ x, incipient x → fine x) (hidden : ∀ x, fine x → obscure x)
    (x : Act) {think grasp : Prop} (need : ¬ think → ¬ grasp)
    (identify : stirred x → move x ∧ ¬ formed x ∧ between x)
    (discerned : S → Act → Prop) (investigated complete stop resolved : S → Prop)
    (insight : ∀ t, incipient x ∧ discerned t x → investigated t ∧ complete t)
    (recognizeAt : ∀ t, investigated t ∧ complete t → stop t)
    (direction : ∀ t, stop t → resolved t) :
    stirred x → incipient x ∧ obscure x ∧ (grasp → think) ∧
      ∀ t, discerned t x → investigated t ∧ complete t ∧ stop t ∧ resolved t := by
  intro start
  obtain ⟨j,o,s⟩ := theBeginningOfTheFive move formed between incipient fine obscure stirred
    first minute hidden x need identify start
  refine ⟨j,o,s,?_⟩
  intro t d
  have both := insight t ⟨j,d⟩
  exact ⟨both.1,both.2,knowingTheEnd investigated complete stop resolved recognizeAt direction t both⟩

def CanReach (a : S → S → Prop) (p q : S → Prop) :=
  ∀ x, p x → ∃ y, a x y ∧ q y

variable (a : S → S → Prop) (quiet ease reflection : S → Prop)
    (pq : CanReach a fixed quiet) (qr : CanReach a quiet ease)
    (rs : CanReach a ease reflection)

theorem deliberation (work : u.longWork) :
    ∃ t v w y, knowsEnd t ∧ fixed t ∧ a t v ∧ quiet v ∧ a v w ∧ ease w ∧
      a w y ∧ reflection y := by
  obtain ⟨t,_,i,c⟩ := atInsight u work
  obtain ⟨k,f⟩ := knowingTheEnd u.investigated u.complete knowsEnd fixed recognise direct t ⟨i,c⟩
  obtain ⟨v,tv,q⟩ := pq t f
  obtain ⟨w,vw,r⟩ := qr v q
  obtain ⟨y,wy,s⟩ := rs w r
  exact ⟨t,v,w,y,k,f,tv,q,vw,r,wy,s⟩

def FourSteps (a : S → S → Prop) (q r f : S → Prop) (t z : S) :=
  ∃ v w y, a t v ∧ q v ∧ a v w ∧ r w ∧ a w y ∧ f y ∧ a y z

theorem attainTheEnd (reached : S → Prop) (last : CanReach a reflection reached)
    (work : u.longWork) :
    ∃ t z, knowsEnd t ∧ FourSteps a quiet ease reflection t z ∧ reached z := by
  obtain ⟨t,v,w,y,k,_,tv,q,vw,r,wy,s⟩ :=
    deliberation u knowsEnd fixed recognise direct a quiet ease reflection pq qr rs work
  obtain ⟨z,yz,g⟩ := last y s
  exact ⟨t,z,k,⟨v,w,y,tv,q,vw,r,wy,s,yz⟩,g⟩

theorem rootAndBranches {cultivate able home country world : Prop}
    (root : ¬ cultivate → ¬ able) (effective : home → able)
    (family : country → home) (realm : world → country) :
    (home → cultivate) ∧ (country → cultivate) ∧ (world → cultivate) := by
  have needed : home → cultivate :=
    fun h => Classical.byContradiction fun bad => root bad (effective h)
  exact ⟨needed,fun c => needed (family c),fun w => needed (family (realm w))⟩

theorem keepingTheMind (work : u.longWork) (achieved preserved : S → Prop)
    (finish : ∀ t, u.complete t → achieved t)
    (condition : ∀ t, ¬ preserved t → ¬ achieved t) :
    ∃ t, u.complete t ∧ knowsEnd t ∧ fixed t ∧ preserved t := by
  obtain ⟨t,_,i,c⟩ := atInsight u work
  obtain ⟨k,f⟩ := knowingTheEnd u.investigated u.complete knowsEnd fixed recognise direct t ⟨i,c⟩
  exact ⟨t,c,k,f,Classical.byContradiction fun n => condition t n (finish t c)⟩

theorem knownToOneself {Moment : Type} (knows real deceives alone watch : Moment → Prop)
    (selfDeception : ∀ x, knows x ∧ ¬ real x → deceives x)
    (care : ∀ x, alone x → watch x) :
    ∀ x, alone x ∧ knows x ∧ ¬ deceives x → watch x ∧ real x := by
  rintro x ⟨a',k,n⟩
  exact ⟨care x a',Classical.byContradiction fun f => n (selfDeception x ⟨k,f⟩)⟩

theorem partialityAtHome {cultivate able : Prop} (blind biased : Fin 5 → Prop)
    (neglect : ∀ i, blind i → biased i ∧ ¬ cultivate) (root : ¬ cultivate → ¬ able) :
    ∀ i, blind i → biased i ∧ ¬ able :=
  fun i h => ⟨(neglect i h).1,root (neglect i h).2⟩

theorem judgementInTheFamily {cultivate able home country : Prop}
    (root : ¬ cultivate → ¬ able) (effective : home → able)
    (family : country → home)
    (blind biased : Fin 5 → Prop) (neglect : ∀ i, blind i → biased i ∧ ¬ cultivate) :
    country → cultivate ∧ ∀ i, ¬ blind i := by
  intro c
  exact ⟨Classical.byContradiction fun n => root n (effective (family c)),
    fun i b => (partialityAtHome blind biased neglect root i b).2 (effective (family c))⟩

-- The four indices stand for the four encounters in the opening reply.
theorem fourResponses {openHeart : Prop} (seen moved one : Fin 4 → Prop)
    (respond : ∀ i, openHeart ∧ seen i → moved i)
    (shown : ∀ i, openHeart ∧ moved i → one i) :
    openHeart → ∀ i, seen i → moved i ∧ one i := by
  intro h i v
  have r := respond i ⟨h,v⟩
  exact ⟨r,shown i ⟨h,r⟩⟩

theorem restoredHumaneness {openHeart cleared : Prop} (seen moved one : Fin 4 → Prop)
    (respond : ∀ i, openHeart ∧ seen i → moved i)
    (shown : ∀ i, openHeart ∧ moved i → one i)
    (removed : cleared → openHeart) :
    cleared → ¬ ∃ i, seen i ∧ ¬ one i := by
  rintro h ⟨i,v,n⟩
  exact n (fourResponses seen moved one respond shown (removed h) i v).2

inductive Relation where
  | father
  | elderBrother

-- 明明德必在於親民. Read both occurrences of 而後 as necessary conditions.
theorem extendingCare (care unity clear : Relation → Prop)
    (onlyThroughCare : ∀ i, unity i → care i)
    (onlyInUnity : ∀ i, clear i → unity i) :
    ∀ i, clear i → unity i ∧ care i :=
  fun i h => ⟨onlyInUnity i h,onlyThroughCare i (onlyInUnity i h)⟩

/- Wang Shouren, Daxue wen. The relation does not assume uniqueness.
   Only matters toward which an intention is directed are in scope. -/
variable {I X : Type} (atWork : I → X → Prop)
def attended (x : X) := ∃ i, atWork i x

theorem fromIntention (task : X → Prop) :
    (∀ i x, atWork i x → task x) ↔ (∀ x, attended atWork x → task x) := by
  constructor
  · rintro h x ⟨i,here⟩
    exact h i x here
  · exact fun h i x here => h x ⟨i,here⟩

variable (good bad done removed : X → Prop)

def practice := ∀ i x, atWork i x → (good x → done x) ∧ (bad x → removed x)

theorem noMatterOmitted (work : practice atWork good bad done removed) :
    (∀ x, attended atWork x → good x → done x) ∧
    (∀ x, attended atWork x → bad x → removed x) :=
  ⟨(fromIntention atWork (fun x => good x → done x)).mp
    (fun i x here => (work i x here).1),
   (fromIntention atWork (fun x => bad x → removed x)).mp
    (fun i x here => (work i x here).2)⟩

-- The reading concerns a relation with actual occasions for the work.
def extendsTo (duties : Relation → X → Prop) (performed : X → Prop) (i : Relation) :=
  (∃ x, duties i x) ∧ ∀ x, duties i x → performed x

theorem practisingCare (work : ∀ x, attended atWork x → good x → done x)
    (duties : Relation → X → Prop) (unity clear : Relation → Prop)
    (onlyThroughCare : ∀ i, unity i → extendsTo duties done i)
    (onlyInUnity : ∀ i, clear i → unity i) :
    ∀ i, (extendsTo duties (fun x => attended atWork x ∧ good x) i →
      extendsTo duties done i) ∧
      (clear i → ∃ x, duties i x ∧ done x) := by
  intro i
  constructor
  · rintro ⟨someDuty,scope⟩
    have care : extendsTo duties done i :=
      ⟨someDuty,fun x h => work x (scope x h).1 (scope x h).2⟩
    exact care
  · intro manifest
    obtain ⟨⟨x,duty⟩,allDone⟩ :=
      (extendingCare (extendsTo duties done) unity clear onlyThroughCare onlyInUnity i manifest).2
    exact ⟨x,duty,allDone x duty⟩

theorem completeInPractice (right : X → Prop) {full content honest sincere : Prop}
    (fulfilled : (∀ x, attended atWork x → good x → done x) →
      (∀ x, attended atWork x → bad x → removed x) →
      (∀ x, attended atWork x → right x) ∧ full)
    (satisfied : (∀ x, attended atWork x → good x → done x) →
      (∀ x, attended atWork x → bad x → removed x) → full → content) (truthful : content → honest) (real : honest → sincere)
    (work : practice atWork good bad done removed) :
    (∀ x, attended atWork x → right x) ∧ full ∧ content ∧ honest ∧ sincere := by
  obtain ⟨g,b⟩ := noMatterOmitted atWork good bad done removed work
  obtain ⟨r,f⟩ := fulfilled g b
  have c := satisfied g b f
  have h := truthful c
  exact ⟨r,f,c,h,real h⟩

theorem unfinishedMatter {want avoid performed eliminated right love hate : Prop}
    (unperformed : want ∧ ¬ performed → ¬ right ∧ ¬ love)
    (unremoved : avoid ∧ ¬ eliminated → ¬ right ∧ ¬ hate) :
    right → (want → performed) ∧ (avoid → eliminated) :=
  fun r => ⟨fun w => Classical.byContradiction fun n => (unperformed ⟨w,n⟩).1 r,
    fun h => Classical.byContradiction fun n => (unremoved ⟨h,n⟩).1 r⟩

theorem fulfilThisIntention (right love hate want avoid : X → Prop)
    (occasion : ∀ i, ∃ x, atWork i x)
    (unperformed : ∀ x, want x ∧ ¬ done x → ¬ right x ∧ ¬ love x)
    (unremoved : ∀ x, avoid x ∧ ¬ removed x → ¬ right x ∧ ¬ hate x) :
    ∀ i, ∃ x, atWork i x ∧ attended atWork x ∧
      (right x → (want x → done x) ∧ (avoid x → removed x)) := by
  intro i
  obtain ⟨x,h⟩ := occasion i
  exact ⟨x,h,⟨i,h⟩,unfinishedMatter (unperformed x) (unremoved x)⟩

theorem towardsAllIntentions (right love hate want avoid : X → Prop)
    (all : ∀ x, attended atWork x → right x)
    (unperformed : ∀ x, want x ∧ ¬ done x → ¬ right x ∧ ¬ love x)
    (unremoved : ∀ x, avoid x ∧ ¬ removed x → ¬ right x ∧ ¬ hate x) :
    ∀ i x, atWork i x → (want x → done x) ∧ (avoid x → removed x) := by
  apply (fromIntention atWork (fun x => (want x → done x) ∧ (avoid x → removed x))).mpr
  exact fun x h => unfinishedMatter (unperformed x) (unremoved x) (all x h)

theorem knowledgeInConduct (duties : Relation → X → Prop)
    (unity clear knows : Relation → Prop)
    (onlyThroughCare : ∀ i, unity i → extendsTo duties done i)
    (onlyInUnity : ∀ i, clear i → unity i)
    (once : ∀ i, knows i → ∃ x, duties i x ∧ done x) :
    ∀ i, knows i ∨ clear i → ∃ x, duties i x ∧ done x := by
  intro i either
  rcases either with k | h
  · exact once i k
  · obtain ⟨⟨x,duty⟩,fulfilled⟩ :=
      (extendingCare (extendsTo duties done) unity clear onlyThroughCare onlyInUnity i h).2
    exact ⟨x,duty,fulfilled x duty⟩

theorem aversionWhenSmelt {T : Type} (smelt known disliked acted : T → Prop)
    (perceive : ∀ t, smelt t → known t) (already : ∀ t, smelt t → disliked t)
    (actNow : ∀ t, disliked t → acted t) :
    ∀ t, smelt t → known t ∧ disliked t ∧ acted t :=
  fun t h => ⟨perceive t h,already t h,actNow t (already t h)⟩

theorem blockedSense {T : Type} (smelt known disliked acted present : T → Prop)
    (perceive : ∀ t, smelt t → known t) (already : ∀ t, smelt t → disliked t)
    (actNow : ∀ t, disliked t → acted t)
    (blocked : ∃ t, present t ∧ ¬ smelt t ∧ ¬ known t) :
    (∀ t, smelt t → known t ∧ acted t) ∧ ¬ (∀ t, present t → known t) := by
  obtain ⟨t,p,_,n⟩ := blocked
  exact ⟨fun s h => by
    obtain ⟨k,_,a⟩ := aversionWhenSmelt smelt known disliked acted perceive already actNow s h
    exact ⟨k,a⟩,
    fun all => n (all t p)⟩

theorem intentionFromTheHeart (heart : I → Prop) (thing : X → Prop)
    (source : ∀ i, heart i)
    (means : ∀ x, thing x ↔ attended atWork x) :
    ((∀ i, ∃ x, atWork i x) → ∀ i, ∃ x, atWork i x ∧ thing x) ∧
    ∀ x, thing x → ∃ i, heart i ∧ atWork i x := by
  constructor
  · intro occasion i
    obtain ⟨x,h⟩ := occasion i
    exact ⟨x,h,(means x).mpr ⟨i,h⟩⟩
  · intro x w
    obtain ⟨i,h⟩ := (means x).mp w
    exact ⟨i,source i,h⟩

theorem careInThisIntention (heart : I → Prop) (thing : X → Prop)
    (source : ∀ i, heart i)
    (means : ∀ x, thing x ↔ attended atWork x)
    (work : ∀ x, attended atWork x → good x → done x) (duties : Relation → X → Prop)
    (someDuty : ∃ x, duties .father x)
    (scope : ∀ x, duties .father x → thing x ∧ good x) :
    extendsTo duties done .father ∧
    ∀ x, duties .father x → ∃ i, heart i ∧ atWork i x ∧ done x := by
  have trace := (intentionFromTheHeart atWork heart thing source means).2
  have each : ∀ x, duties .father x → ∃ i, heart i ∧ atWork i x ∧ done x := by
    intro x h
    obtain ⟨w,g⟩ := scope x h
    obtain ⟨i,f,r⟩ := trace x w
    exact ⟨i,f,r,work x ⟨i,r⟩ g⟩
  refine ⟨⟨someDuty,?_⟩,each⟩
  intro x h
  obtain ⟨_,_,_,d⟩ := each x h
  exact d

theorem nothingBeyondIntention (heart : I → Prop) (thing task : X → Prop)
    (source : ∀ i, heart i)
    (means : ∀ x, thing x ↔ attended atWork x) :
    (¬ ∃ x, thing x ∧ ¬ ∃ i, heart i ∧ atWork i x) ∧
    ((∀ x, thing x → task x) ↔ ∀ i x, atWork i x → task x) := by
  have back := (intentionFromTheHeart atWork heart thing source means).2
  refine ⟨fun ⟨x,w,n⟩ => n (back x w),?_⟩
  exact ⟨fun h => (fromIntention atWork task).mpr (fun x a => h x ((means x).mpr a)),
    fun f x w => (fromIntention atWork task).mp f x ((means x).mp w)⟩

theorem unobscuredInTheMatter (thing cleanse clear : X → Prop)
    (means : ∀ x, thing x ↔ attended atWork x)
    (work : ∀ x, thing x → (good x → done x) ∧ (bad x → removed x))
    (know : ∀ x, cleanse x → clear x) :
    ∀ i x, atWork i x ∧ cleanse x →
      ((good x → done x) ∧ (bad x → removed x)) ∧ clear x := by
  have all := (fromIntention atWork (fun x => (good x → done x) ∧ (bad x → removed x))).mpr
    (fun x h => work x ((means x).mpr h))
  exact fun i x r => ⟨all i x r.1,know x r.2⟩

inductive Duty where
  | filial | loyal

theorem heartAndPrinciple (intention principle : Duty → Prop)
    (present : ∀ r, intention r → principle r)
    (absent : ∀ r, ¬ intention r → ¬ principle r) :
    ∀ r, intention r ↔ principle r :=
  fun r => ⟨present r,fun l => Classical.byContradiction fun n => absent r n l⟩

inductive Season where
  | winter | summer

theorem winterAndSummer (intention principle : Duty → Prop)
    (present : ∀ r, intention r → principle r)
    {filial : Prop} (sincere : filial → intention .filial)
    (now consider seek : Season → Prop)
    (notice : ∀ s, filial ∧ now s → consider s)
    (care : ∀ s, filial ∧ consider s → seek s) :
    filial → principle .filial ∧ ∀ s, now s → consider s ∧ seek s := by
  intro f
  refine ⟨present .filial (sincere f),?_⟩
  intro s time
  have c := notice s ⟨f,time⟩
  exact ⟨c,care s ⟨f,c⟩⟩

theorem rootAndBranchesOfCare (intention principle : Duty → Prop)
    (present : ∀ r, intention r → principle r)
    {filial : Prop} (sincere : filial → intention .filial)
    (now consider seek branch : Season → Prop)
    (notice : ∀ s, filial ∧ now s → consider s)
    (care : ∀ s, filial ∧ consider s → seek s)
    (root : ∀ s, branch s → filial) :
    (∃ s, branch s) → principle .filial ∧ ∀ s, now s → seek s := by
  rintro ⟨s,b⟩
  obtain ⟨l,each⟩ := winterAndSummer intention principle present sincere
    now consider seek notice care (root s b)
  exact ⟨l,fun t h => (each t h).2⟩

theorem conscienceForThings (conscience being : Fin 2 → Prop)
    (without : ∀ i, ¬ conscience i → ¬ being i) :
    ∀ i, being i → conscience i :=
  fun i b => Classical.byContradiction fun n => without i n b

theorem seeingTheFlower {Time : Type} (before looking still bright : Time → Prop)
    (t u : Time) {knows : Prop}
    (quiet : before t → still t) (colour : looking u → bright u)
    (learn : still t ∧ bright u → knows) :
    before t ∧ looking u → still t ∧ bright u ∧ knows :=
  fun h => ⟨quiet h.1,colour h.2,learn ⟨quiet h.1,colour h.2⟩⟩

theorem unitedWithPlants (conscience being : Fin 2 → Prop)
    (without : ∀ i, ¬ conscience i → ¬ being i)
    {openHeart : Prop} (seen moved one : Fin 4 → Prop)
    (respond : ∀ i, openHeart ∧ seen i → moved i)
    (shown : ∀ i, openHeart ∧ moved i → one i) :
    being 0 ∧ openHeart → conscience 0 ∧
      ∀ i, (i = 2 ∨ i = 3) → seen i → moved i ∧ one i :=
  fun h => ⟨conscienceForThings conscience being without 0 h.1,
    fun i _ => fourResponses seen moved one respond shown h.2 i⟩

theorem plantsAndBirds {openHeart feed bear : Prop} (seen moved one love : Fin 4 → Prop)
    (respond : ∀ i, openHeart ∧ seen i → moved i)
    (shown : ∀ i, openHeart ∧ moved i → one i)
    (both : love 1 ∧ love 2) (permit : feed → bear) :
    openHeart ∧ seen 1 ∧ seen 2 ∧ feed → bear ∧
      ∀ i, (i = 1 ∨ i = 2) → love i ∧ moved i ∧ one i := by
  rintro ⟨h,b,p,f⟩
  have each := fourResponses seen moved one respond shown h
  refine ⟨permit f,?_⟩
  rintro i (rfl | rfl)
  · exact ⟨both.1,each _ b⟩
  · exact ⟨both.2,each _ p⟩

inductive Recipient where | kin | passerBy

theorem oneBowl {stakes both : Prop} (love prefer : Recipient → Prop)
    (care : love .kin ∧ love .passerBy)
    (choice : stakes ∧ ¬ both → prefer .kin ∧ ¬ prefer .passerBy) :
    stakes ∧ ¬ both → love .kin ∧ prefer .kin ∧ ∃ x, love x ∧ ¬ prefer x :=
  fun h => ⟨care.1,(choice h).1,.passerBy,care.2,(choice h).2⟩

theorem orderOfCare {rite wisdom trust : Prop} (prefer : Recipient → Prop)
    (follow know keep : (Recipient → Prop) → Prop)
    (li : follow prefer → rite) (zhi : know prefer → wisdom) (xin : keep prefer → trust) :
    follow prefer ∧ know prefer ∧ keep prefer → rite ∧ wisdom ∧ trust :=
  fun f => ⟨li f.1,zhi f.2.1,xin f.2.2⟩

theorem seasonalPractice (intention principle : Duty → Prop)
    (present : ∀ r, intention r → principle r)
    {filial : Prop} (sincere : filial → intention .filial)
    (now consider seek branch : Season → Prop)
    (notice : ∀ s, filial ∧ now s → consider s)
    (care : ∀ s, filial ∧ consider s → seek s)
    (root : ∀ s, branch s → filial)
    (heart : I → Prop) (thing : X → Prop)
    (source : ∀ i, heart i)
    (means : ∀ x, thing x ↔ attended atWork x)
    (work : ∀ x, attended atWork x → good x → done x) (duties : Relation → X → Prop)
    (s : Season) (x : Season → X) (here : ∀ t, seek t → duties .father (x t))
    (scope : ∀ y, duties .father y → thing y ∧ good y) :
    (∃ t, branch t) ∧ now s → principle .filial ∧ seek s ∧
       ∃ i, heart i ∧ atWork i (x s) ∧ done (x s) := by
  rintro ⟨b,n⟩
  obtain ⟨l,q⟩ := rootAndBranchesOfCare intention principle present sincere
    now consider seek branch notice care root b
  have picked := here s (q s n)
  have acts := careInThisIntention atWork good done heart thing
    source means work duties ⟨x s,picked⟩ scope
  exact ⟨l,q s n,acts.2 (x s) picked⟩

theorem thisActOfSeeing {Time : Type} (before looking still bright : Time → Prop)
    (t u : Time) {knows : Prop} (quiet : before t → still t)
    (colour : looking u → bright u) (learn : still t ∧ bright u → knows)
    (heart : I → Prop) (thing : X → Prop) (source : ∀ i, heart i)
    (means : ∀ x, thing x ↔ attended atWork x)
    (x : X) (i : I) (early : before t) (now : looking u) (sight : atWork i x) :
    bright u ∧ knows ∧ thing x ∧ heart i := by
  obtain ⟨_,m,k⟩ := seeingTheFlower before looking still bright t u quiet colour learn ⟨early,now⟩
  have w := (means x).mpr ⟨i,sight⟩
  exact ⟨m,k,w,source i⟩

theorem theRootOfCare (care unity clear : Relation → Prop)
    (onlyThroughCare : ∀ i, unity i → care i)
    (onlyInUnity : ∀ i, clear i → unity i)
    {Person : Type} (father : Person) (parent attends : Person → Prop)
    (unfoldCare : care .father → attends father ∧ ∀ x, parent x → attends x) :
    clear .father → attends father ∧ ¬ ∃ x, parent x ∧ ¬ attends x := by
  intro c
  obtain ⟨one,all⟩ := unfoldCare ((extendingCare care unity clear onlyThroughCare onlyInUnity .father c).2)
  exact ⟨one,fun ⟨x,a,n⟩ => n (all x a)⟩

theorem throughoutTheWork {Stage : Type} (b e : Stage) (work : Stage → Prop)
    (fromStart : ∀ s, work s) (endLater : e ≠ b) :
    work b ∧ work e ∧ ¬ ∀ s, work s → s = b :=
  ⟨fromStart b,fromStart e,fun only => endLater (only e (fromStart e))⟩

theorem oneMatterInAllFour (heart : I → Prop) (thing examine extend attest correct : X → Prop)
    (source : ∀ i, heart i) (occasion : ∀ i, ∃ x, atWork i x)
    (means : ∀ x, thing x ↔ attended atWork x)
    (one : ∀ x, thing x → examine x ∧ extend x ∧ attest x ∧ correct x) :
    ∀ i, ∃ x, heart i ∧ atWork i x ∧ examine x ∧ extend x ∧ attest x ∧ correct x := by
  intro i
  obtain ⟨x,r,w⟩ := (intentionFromTheHeart atWork heart thing source means).1 occasion i
  exact ⟨x,source i,r,one x w⟩

theorem knowledgeInThisVeryMatter (heart : I → Prop) (thing cleanse clear : X → Prop)
    (source : ∀ i, heart i)
    (means : ∀ x, thing x ↔ attended atWork x)
    (work : ∀ x, thing x → (good x → done x) ∧ (bad x → removed x))
    (know : ∀ x, cleanse x → clear x) :
    ∀ x, thing x ∧ cleanse x → ∃ i, heart i ∧ atWork i x ∧
      ((good x → done x) ∧ (bad x → removed x)) ∧ clear x := by
  intro x t
  obtain ⟨i,h,r⟩ := (intentionFromTheHeart atWork heart thing source means).2 x t.1
  exact ⟨i,h,r,unobscuredInTheMatter atWork good bad done removed thing cleanse clear means work know i x ⟨r,t.2⟩⟩

theorem theBeginningOfEating (desire start : I → Prop) {knows : Prop}
    (before : knows → ∃ i, desire i) (first : ∀ i, desire i → start i) :
    knows → ∃ i, desire i ∧ start i := by
  intro k
  obtain ⟨i,d⟩ := before k
  exact ⟨i,d,first i d⟩

theorem theMatterOfEating (desire start heart : I → Prop) (thing : X → Prop)
    {knows : Prop} (before : knows → ∃ i, desire i) (first : ∀ i, desire i → start i)
    (source : ∀ i, heart i) (occasion : ∀ i, ∃ x, atWork i x)
    (means : ∀ x, thing x ↔ attended atWork x) :
    knows → ∃ i x, desire i ∧ start i ∧ heart i ∧ atWork i x ∧ thing x := by
  intro k
  obtain ⟨i,d,b⟩ := theBeginningOfEating desire start before first k
  obtain ⟨x,r,w⟩ := (intentionFromTheHeart atWork heart thing source means).1 occasion i
  exact ⟨i,x,d,b,source i,r,w⟩

theorem tastingAndTravelling {taste path mouth walk : Prop}
    (food : taste → mouth) (road : path → walk) :
    (¬ mouth → ¬ taste) ∧ (¬ walk → ¬ path) :=
  ⟨fun n h => n (food h),fun n h => n (road h)⟩

theorem knowingTheRoad (desire start : I → Prop) {knows path walk : Prop}
    (before : knows → ∃ i, desire i) (first : ∀ i, desire i → start i)
    (road : path → walk)
    (k : knows) (notYet : ¬ walk) : (∃ i, desire i ∧ start i) ∧ ¬ path :=
  ⟨theBeginningOfEating desire start before first k,fun r => notYet (road r)⟩

theorem theKnowledgeInTheAct (knows acts : X → Prop) :
    (∀ {exactKnowledge : X → Prop}, (∀ x, knows x ∧ exactKnowledge x → acts x) →
      ∀ x, ¬ acts x → ¬ (knows x ∧ exactKnowledge x)) ∧
    (∀ {clearAct : X → Prop}, (∀ x, acts x ∧ clearAct x → knows x) →
      ∀ x, clearAct x → acts x → knows x) :=
  ⟨fun real x n h => n (real x h),fun clear x q a => clear x ⟨a,q⟩⟩

theorem knowingInFilialConduct (duties : Relation → X → Prop)
    (unity manifest canCall : Relation → Prop)
    (onlyThroughCare : ∀ i, unity i → extendsTo duties done i)
    (onlyInUnity : ∀ i, manifest i → unity i)
    (once : ∀ i, canCall i → ∃ x, duties i x ∧ done x)
    (knows clearAct : X → Prop)
    (clear : ∀ x, done x ∧ clearAct x → knows x) :
    canCall .father ∨ manifest .father →
      ∃ x, duties .father x ∧ done x ∧ (clearAct x → knows x) := by
  intro h
  obtain ⟨x,b,d⟩ := knowledgeInConduct done duties unity manifest canCall
    onlyThroughCare onlyInUnity once .father h
  have inThisAct := (theKnowledgeInTheAct knows done).2 clear x
  exact ⟨x,b,d,fun q => inThisAct q d⟩

theorem fromBeginningToEnd {Stage : Type} {J : Stage → Type} (work : Stage → Prop)
    (fromStart : ∀ s, work s)
    (whereAt : ∀ t, J t → X → Prop) (heart : ∀ t, J t → Prop)
    (thing : Stage → X → Prop) (examine extend attest correct : Stage → X → Prop)
    (source : ∀ t i, heart t i)
    (somewhere : ∀ t i, ∃ x, whereAt t i x)
    (matter : ∀ t x, thing t x ↔ attended (whereAt t) x)
    (one : ∀ t x, work t ∧ thing t x → examine t x ∧ extend t x ∧ attest t x ∧ correct t x) :
    ∀ t, ∀ i,
      ∃ x, heart t i ∧ whereAt t i x ∧ examine t x ∧ extend t x ∧ attest t x ∧ correct t x := by
  intro t i
  exact oneMatterInAllFour (whereAt t) (heart t) (thing t)
    (examine t) (extend t) (attest t) (correct t)
    (source t) (somewhere t) (matter t) (fun y m => one t y ⟨fromStart t,m⟩) i

theorem tastingBitterness (knows acts exactKnowledge clearAct : X → Prop)
    (real : ∀ x, knows x ∧ exactKnowledge x → acts x)
    (clear : ∀ x, acts x ∧ clearAct x → knows x) (b : X) {mouth : Prop} (eat : acts b → mouth) :
    (¬ mouth → ¬ (knows b ∧ exactKnowledge b)) ∧
    (acts b ∧ clearAct b → mouth ∧ knows b) := by
  obtain ⟨must,know⟩ := theKnowledgeInTheAct knows acts
  exact ⟨fun no => must real b (fun a => no (eat a)),fun h => ⟨eat h.1,know clear b h.2 h.1⟩⟩

theorem fromTheHeartToHeaven {full nature sincere knows heaven : Prop}
    (body : full → nature) (only : nature → sincere)
    (identify : full → knows) (source : knows → heaven) :
    full → sincere ∧ heaven :=
  fun h => ⟨only (body h),source (identify h)⟩

theorem knowingAndBeingOne {full nature sincere knows heaven one sage : Prop}
    (body : full → nature) (only : nature → sincere)
    (identify : full → knows) (source : knows → heaven)
    (unity : heaven → one) (work : sincere ∧ heaven → sage) :
    full → one ∧ sage := by
  intro h
  have a := fromTheHeartToHeaven body only identify source h
  exact ⟨unity a.2,work a⟩

theorem preservingAndServing {keep full good tend serve knows : Prop}
    (effort : keep → ¬ full ∧ good) (service : keep ∧ tend → serve)
    (understands : serve → knows) :
    keep ∧ tend → ¬ full ∧ good ∧ knows :=
  fun h => ⟨(effort h.1).1,(effort h.1).2,understands (service h)⟩

theorem whenPreservationIsUnforced {Time : Type} {speak long unforced : Prop}
    (present : Time → Prop) (requires : speak → long ∧ unforced)
    (always : unforced → ∀ t, present t) :
    speak → long ∧ ¬ ∃ t, ¬ present t :=
  fun h => ⟨(requires h).1,fun ⟨t,n⟩ => n (always (requires h).2 t)⟩

theorem waitingForTheMandate {keep tend serve knows wait steady establish : Prop}
    (service : keep ∧ tend → serve)
    (understands : serve → knows) (notYet : wait → ¬ knows) (form : steady ∧ wait → establish) :
    steady ∧ wait → establish ∧ ¬ (keep ∧ tend) :=
  fun h => ⟨form h,fun c => notYet h.2 (understands (service c))⟩

theorem establishingTheMandate {keep tend serve knows wait steady establish first effort : Prop}
    (service : keep ∧ tend → serve) (understands : serve → knows)
    (notYet : wait → ¬ knows) (form : steady ∧ wait → establish)
    (begin : establish → first) (learn : steady ∧ wait → effort) :
    steady ∧ wait → first ∧ effort ∧ ¬ (keep ∧ tend) := by
  intro h
  obtain ⟨m,n⟩ := waitingForTheMandate service understands notYet form h
  exact ⟨begin m,learn h,n⟩

theorem effortWhilePreserving {keep full good tend serve knows seek includesWait wait : Prop}
    (effort : keep → ¬ full ∧ good) (service : keep ∧ tend → serve)
    (understands : serve → knows) (work : serve ∧ keep ∧ tend → seek ∧ includesWait)
    (notYet : wait → ¬ knows) :
    keep ∧ tend → ¬ full ∧ good ∧ seek ∧ includesWait ∧ ¬ wait := by
  intro h
  obtain ⟨n,g,d⟩ := preservingAndServing effort service understands h
  obtain ⟨s,a⟩ := work ⟨service h,h⟩
  exact ⟨n,g,s,a,fun x => notYet x d⟩

theorem effortWhenComplete {full nature sincere knows heaven one sage includesCare includesWait keep : Prop}
    (body : full → nature) (only : nature → sincere) (identify : full → knows)
    (source : knows → heaven) (unity : heaven → one) (work : sincere ∧ heaven → sage)
    (within : sage → includesCare ∧ includesWait) (unready : keep → ¬ full) :
    full → one ∧ includesCare ∧ includesWait ∧ ¬ keep := by
  intro h
  obtain ⟨u,b⟩ := knowingAndBeingOne body only identify source unity work h
  obtain ⟨c,a⟩ := within b
  exact ⟨u,c,a,fun k => unready k h⟩

theorem filialPracticeInTheThree {full nature sincere knows heaven sage
    keep tend serve learner wait steady effort : Prop}
    (body : full → nature) (only : nature → sincere)
    (identify : full → knows) (source : knows → heaven)
    (work : sincere ∧ heaven → sage)
    (service : keep ∧ tend → serve) (learns : keep ∧ tend ∧ serve → learner)
    (strives : steady ∧ wait → effort)
    (know act real clear : X → Prop)
    (practices : ∀ y, know y ∧ real y → act y)
    (perceives : ∀ y, act y ∧ clear y → know y)
    (x : X) {wants watch hindered added : Prop}
    (filial : wants ∧ sage → act x) (review : wants ∧ learner → watch)
    (must : wants ∧ effort ∧ hindered → act x → added) :
    wants → (full → act x ∧ (clear x → know x)) ∧
      (keep ∧ tend → watch) ∧
      (steady ∧ wait → hindered → ¬ added → ¬ (know x ∧ real x)) := by
  intro wish
  obtain ⟨withoutAct,withClarity⟩ := theKnowledgeInTheAct know act
  refine ⟨?_,?_,?_⟩
  · intro h
    have a := filial ⟨wish,work (fromTheHeartToHeaven body only identify source h)⟩
    exact ⟨a,fun q => withClarity perceives x q a⟩
  · intro h
    exact review ⟨wish,learns ⟨h.1,h.2,service h⟩⟩
  · intro h obstacle lack
    exact withoutAct practices x (fun a => lack (must ⟨wish,strives h,obstacle⟩ a))

theorem oneConscienceInService {ruler brother parent filial : Prop}
    (elder : ruler → brother) (parents : brother → parent)
    (careForParents : parent → filial)
    (intention principle : Duty → Prop)
    (present : ∀ r, intention r → principle r) (sincere : filial → intention .filial)
    (now consider seek : Season → Prop)
    (notice : ∀ s, filial ∧ now s → consider s)
    (care : ∀ s, filial ∧ consider s → seek s) :
    ruler → brother ∧ parent ∧ principle .filial ∧
      ∀ s, now s → consider s ∧ seek s := by
  intro h
  have b := elder h
  have p := parents b
  exact ⟨b,p,winterAndSummer intention principle present sincere now consider seek
    notice care (careForParents p)⟩

theorem thePresentBeginning {Act : Type}
    (move formed between incipient fine obscure stirred known present : Act → Prop)
    (first : ∀ x, move x ∧ ¬ formed x ∧ between x → incipient x)
    (minute : ∀ x, incipient x → fine x) (hidden : ∀ x, fine x → obscure x)
    (x : Act) (identify : stirred x → move x ∧ ¬ formed x ∧ between x)
    (nowAt : known x → present x) :
    stirred x ∧ known x → incipient x ∧ obscure x ∧ present x := by
  intro h
  obtain ⟨j,o⟩ := atTheFirstStir move formed between incipient fine obscure first minute hidden x (identify h.1)
  exact ⟨j,o,nowAt h.2⟩

end Synthesis.SongMing
