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
    (fair : D → G) (extend : G → P) (near : (M ∧ T) ∧ (G ∧ P) → N)
    (setStandard : fix ∧ centre → standard) (joinHeaven : standard → accord) :
    move ∧ W ∧ fix ∧ centre → distinguish ∧ affairs ∧ still ∧ (M ∧ T) ∧ (G ∧ P) ∧
      standard ∧ accord := by
  rintro ⟨m,w,f⟩
  obtain ⟨d,s⟩ := stir m
  obtain ⟨b,c,_⟩ := approaching root light reach fair extend near w
  exact ⟨d,s,quietly w,b,c,setStandard f,joinHeaven (setStandard f)⟩

theorem returnFromError {turn free honest : Prop}
    (back : turn → free) (sincere : free → honest) :
    turn → free ∧ honest := fun h => ⟨back h,sincere (back h)⟩

theorem personAndHousehold {turn free honest root model harmony : Prop}
    (back : turn → free) (sincere : free → honest)
    (trueRoot : honest → root) (kin : model ↔ harmony) :
    turn → (root ∧ model ↔ harmony) := fun h =>
  ⟨fun p => kin.mp p.2,fun k => ⟨trueRoot (returnFromError back sincere h).2,kin.mpr k⟩⟩

/- Zhang Zai, Zhengmeng, Taihe. The index marks succession only. -/
theorem kinAndTheirRoles {turn free honest root model harmony : Prop}
    (back : turn → free) (sincere : free → honest)
    (trueRoot : honest → root) (kin : model ↔ harmony)
    (due : Fin 3 → Prop) (order : harmony → ∀ i, due i) :
    turn ∧ model → root ∧ ∀ i, due i :=
  fun h => ⟨((personAndHousehold back sincere trueRoot kin h.1).mpr (kin.mp h.2)).1,order (kin.mp h.2)⟩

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

theorem inChargeOfJustice {growth autumn excess strife restrain ruin
    middle clear decide govern : Prop}
    (season : growth ∧ ¬ autumn → excess) (harm : strife ∧ ¬ restrain → ruin)
    (need : ¬ (middle ∧ clear ∧ decide) → ¬ govern) :
    strife ∧ ¬ ruin ∧ govern → restrain ∧ middle ∧ clear ∧ decide :=
  fun h => ⟨(autumnAndRestraint season harm).2 ⟨h.1,h.2.1⟩,
    Classical.byContradiction fun n => need n h.2.2⟩

theorem aTeacherAndTheCourt {ask instruct school people court peace : Prop}
    (root : W → V ∧ D) (light : V → M) (reach : M → T)
    (teach : M ∧ ask ∧ instruct → school) (more : school → people)
    (right : people → court) (order : court → peace) :
    W ∧ ask ∧ instruct → school ∧ people ∧ court ∧ peace := by
  rintro ⟨w,h,e⟩
  have s := teach ⟨(inStillness root light reach w).1,h,e⟩
  have c := right (more s)
  exact ⟨s,more s,c,order c⟩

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

theorem lookingIntoTheCase {growth autumn excess strife restrain ruin
    middle clear decide govern doubt : Prop}
    (season : growth ∧ ¬ autumn → excess) (harm : strife ∧ ¬ restrain → ruin)
    (need : ¬ (middle ∧ clear ∧ decide) → ¬ govern)
    (short : ¬ clear → doubt) (certain : clear → ¬ doubt) :
    (strife ∧ ¬ ruin ∧ govern → restrain ∧ middle ∧ decide ∧ ¬ doubt) ∧ (¬ doubt → clear) := by
  refine ⟨?_,fun n => Classical.byContradiction fun c => n (short c)⟩
  intro h
  obtain ⟨a,b,c,d⟩ := inChargeOfJustice season harm need h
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
    (x : Act) {think grasp wrong extreme shame harm : Prop}
    (need : ¬ think → ¬ grasp) (loss : wrong → shame) (further : wrong ∧ extreme → harm) :
    move x ∧ ¬ formed x ∧ between x ∧ grasp →
    incipient x ∧ obscure x ∧ think ∧ (wrong ∧ extreme → shame ∧ harm) := by
  rintro ⟨d,n,i,q⟩
  obtain ⟨j,u⟩ := atTheFirstStir move formed between incipient fine obscure first minute hidden x ⟨d,n,i⟩
  exact ⟨j,u,Classical.byContradiction fun a => need a q,fun h => ⟨loss h.1,further h⟩⟩

theorem doubtInAnOffice {growth autumn excess strife restrain ruin middle decide govern doubt : Prop}
    (root : W → V ∧ D) (light : V → M) (reach : M → T) (clear : M → ¬ doubt)
    (season : growth ∧ ¬ autumn → excess) (harm : strife ∧ ¬ restrain → ruin)
    (need : ¬ (middle ∧ M ∧ decide) → ¬ govern) :
    (strife ∧ ¬ ruin ∧ govern → restrain ∧ T ∧ ¬ doubt) ∧ (doubt → ¬ V ∧ ¬ govern) := by
  constructor
  · intro h
    obtain ⟨r,_,m,_⟩ := inChargeOfJustice season harm need h
    exact ⟨r,reach m,clear m⟩
  · intro q
    have n := (clarityWithoutDoubt root light reach clear).2 q
    exact ⟨fun v => n (light v),need (fun h => n h.2.1)⟩

theorem teachingByTheWrittenWord {fine love spread worthy learn shame teachable
    ask instruct school people court peace attain : Prop}
    (read : fine → love) (pass : love → spread) (study : spread ∧ worthy → learn)
    (ready : shame → teachable)
    (root : W → V ∧ D) (light : V → M) (reach : M → T)
    (teach : M ∧ ask ∧ instruct → school) (more : school → people)
    (right : people → court) (order : court → peace)
    (fromText : learn ∧ attain → instruct) :
    fine ∧ worthy ∧ shame ∧ W ∧ ask →
    learn ∧ teachable ∧ (attain → school ∧ people ∧ court ∧ peace) := by
  rintro ⟨f,v,s,w,h⟩
  obtain ⟨_,l,c⟩ := propagationOfTeaching read pass study ready ⟨f,v,s⟩
  exact ⟨l,c,fun j => aTeacherAndTheCourt root light reach teach more right order
    ⟨w,h,fromText ⟨l,j⟩⟩⟩

theorem reachingTheMinute {allOpen minute think wise : Prop}
    (through : allOpen → minute) (need : ¬ think → ¬ minute) (light : ¬ wise → ¬ allOpen) :
    allOpen → minute ∧ think ∧ wise :=
  fun h => ⟨through h,Classical.byContradiction fun n => need n (through h),
    Classical.byContradiction fun n => light n h⟩

theorem seeingTheBeginning {Act : Type} (move formed between incipient fine obscure : Act → Prop)
    (first : ∀ x, move x ∧ ¬ formed x ∧ between x → incipient x)
    (minute : ∀ x, incipient x → fine x) (hidden : ∀ x, fine x → obscure x)
    (x : Act) {think grasp wrong extreme shame harm allOpen wise : Prop}
    (need : ¬ think → ¬ grasp) (loss : wrong → shame) (further : wrong ∧ extreme → harm)
    (through : allOpen → grasp) (light : ¬ wise → ¬ allOpen)
    (a : move x ∧ ¬ formed x ∧ between x ∧ allOpen) :
    incipient x ∧ obscure x ∧ think ∧ wise := by
  obtain ⟨q,_,w⟩ := reachingTheMinute through need light a.2.2.2
  obtain ⟨i,g,t,_⟩ := actingAfterDeliberation move formed between incipient fine obscure first
    minute hidden x need loss further ⟨a.1,a.2.1,a.2.2.1,q⟩
  exact ⟨i,g,t,w⟩

theorem theWorkOfTheSage {Act : Type} (move formed between incipient fine obscure : Act → Prop)
    (first : ∀ x, move x ∧ ¬ formed x ∧ between x → incipient x)
    (minute : ∀ x, incipient x → fine x) (hidden : ∀ x, fine x → obscure x)
    (x : Act) {think grasp wrong extreme shame harm allOpen wise base sage honest doubt : Prop}
    (need : ¬ think → ¬ grasp) (loss : wrong → shame) (further : wrong ∧ extreme → harm)
    (through : allOpen → grasp) (light : ¬ wise → ¬ allOpen)
    (mark : base ∧ allOpen → sage) (sincere : sage → honest)
    (bright : honest → M) (clear : M → ¬ doubt) :
    base ∧ allOpen ∧ move x ∧ ¬ formed x ∧ between x →
    honest ∧ ¬ doubt ∧ incipient x ∧ think := by
  rintro ⟨b,u,a,f,i⟩
  have h := sincere (mark ⟨b,u⟩)
  have z := seeingTheBeginning move formed between incipient fine obscure first minute hidden x
    need loss further through light ⟨a,f,i,u⟩
  exact ⟨h,clear (bright h),z.1,z.2.2.1⟩

theorem learningFromYan {surpass reach short sage honest worthy name : Prop}
    (more : surpass → sage) (sincere : sage → honest)
    (equal : reach → worthy) (less : short → name) :
    (surpass → sage ∧ honest) ∧ (reach ∨ short → worthy ∨ name) :=
  ⟨fun h => ⟨more h,sincere (more h)⟩,fun h => h.imp equal less⟩

theorem learningAndIllumination {surpass reach short sage honest worthy name doubt : Prop}
    (more : surpass → sage) (sincere : sage → honest)
    (equal : reach → worthy) (less : short → name)
    (root : W → V ∧ D) (light : V → M) (openUp : M → T) (clear : M → ¬ doubt)
    (bright : honest → M) : surpass ∨ W → T ∧ ¬ doubt := by
  intro h
  rcases h with p|w
  · have m := bright ((learningFromYan more sincere equal less).1 p).2
    exact ⟨openUp m,clear m⟩
  · exact (clarityWithoutDoubt root light openUp clear).1 w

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
  obtain ⟨j,h,g⟩ := z.gather i q
  obtain ⟨k,f,d⟩ := z.scatter j g
  exact ⟨j,k,h,f,inForm j g,spread k d,d⟩

theorem kinInDistress {Person : Type} (kin vulnerable alone : Person → Prop)
    (family : ∀ x, kin x) (condition : ∀ x, vulnerable x → alone x) :
    (∀ x, vulnerable x → kin x ∧ alone x) ∧
      ¬ ∃ x, vulnerable x ∧ ¬ (kin x ∧ alone x) := by
  have included : ∀ x, vulnerable x → kin x ∧ alone x :=
    fun x h => ⟨family x,condition x h⟩
  exact ⟨included,fun ⟨x,h,n⟩ => n (included x h)⟩

theorem temperamentAndForm (showing : ∀ j, z.things j → z.visible j)
    (i : Nat) (start : z.qi i) (disposition hasForm : Nat → Prop)
    (formed : ∀ t, disposition t → hasForm t)
    (formless : ∀ t, z.dispersed t → ¬ hasForm t)
    (embodied : ∀ t, z.things t → hasForm t) :
    ∀ n, ∃ k j, i + n < k ∧ (z.dispersed k ∧ z.qi k ∧ ¬ z.visible k) ∧
      ¬ hasForm k ∧ ¬ disposition k ∧ k < j ∧ hasForm j := by
  intro n
  obtain ⟨k,j,b,d,r,g,_⟩ := visibleAgain z showing i start n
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

theorem fulfillingTheNatureOfOthers {balanced restored present fulfilled heavenly birth death
    sincere understand nature mandate others : Prop}
    (back : balanced → restored) (kept : restored → present)
    (whole : balanced → fulfilled ∧ heavenly)
    (born : fulfilled → birth) (dying : birth → death)
    (light : sincere ∧ fulfilled → understand)
    (both : understand ∧ fulfilled → nature ∧ mandate)
    (extend : fulfilled → others) :
    balanced → fulfilled ∧ others ∧ birth ∧ death ∧ (sincere → understand ∧ nature ∧ mandate) := by
  intro h
  have f := (returnToBalance back kept whole h).2.1
  obtain ⟨_,b,d⟩ := lifeAndDeath back kept whole born dying h
  exact ⟨f,extend f,b,d,fun c => (natureAndPrinciples back kept whole light both ⟨h,c⟩).2⟩

theorem seeingAllAsOnesOwn {balanced restored present fulfilled heavenly sage free : Prop}
    (back : balanced → restored) (kept : restored → present)
    (whole : balanced → fulfilled ∧ heavenly)
    {Person Thing : Type} (p : Person → Thing) (own : Thing → Prop)
    (kin vulnerable alone : Person → Prop)
    (family : ∀ x, kin x) (condition : ∀ x, vulnerable x → alone x)
    (see : sage ∧ fulfilled ∧ free → ∀ y, own y) :
    balanced ∧ sage ∧ free → ∀ x, vulnerable x → kin x ∧ alone x ∧ own (p x) := by
  rintro ⟨b,s,f⟩ x v
  have h := (returnToBalance back kept whole b).2.1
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
    sincere understand nature mandate seek outside discover see : Prop}
    (back : balanced → restored) (kept : restored → present)
    (whole : balanced → fulfilled ∧ heavenly)
    (light : sincere ∧ fulfilled → understand)
    (both : understand ∧ fulfilled → nature ∧ mandate)
    (loss : ¬ seek → outside ∧ ¬ discover ∧ ¬ see)
    (actual : understand → discover) :
    balanced ∧ sincere → present ∧ understand ∧ seek := by
  intro h
  obtain ⟨p,u,_⟩ := natureAndPrinciples back kept whole light both h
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
    {balanced restored present fulfilled heavenly sage free : Prop}
    (sageAtEase : fitting ∧ ready ∧ calm → sage)
    (back : balanced → restored) (kept : restored → present)
    (whole : balanced → fulfilled ∧ heavenly)
    {Person Thing : Type} (p : Person → Thing) (own : Thing → Prop)
    (kin vulnerable alone : Person → Prop)
    (family : ∀ y, kin y) (condition : ∀ y, vulnerable y → alone y)
    (see : sage ∧ fulfilled ∧ free → ∀ y, own y) :
    knows x ∧ owns x ∧ completed → byRite x ∧ right ∧ sage ∧
      (balanced ∧ free → ∀ y, vulnerable y → kin y ∧ alone y ∧ own (p y)) := by
  rintro ⟨k,h,c⟩
  obtain ⟨b,g⟩ := continuityOfConduct knows byRite owns lack x keep out persist ease ⟨k,h⟩
  obtain ⟨r,_,m,n⟩ := g c
  have s := sageAtEase ⟨m,n,steady c⟩
  exact ⟨b,r,s,fun u => seeingAllAsOnesOwn back kept whole p own kin vulnerable alone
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

theorem theSkyAndItsTwo (paired way : Three → Prop)
    (a : paired .sky) (b : paired .earth) (c : paired .human)
    (includes : ∀ x, paired x → way x)
    {united hidden gradual shen hua : Prop}
    (unfathomed : paired .sky → hidden)
    (one : united ∧ hidden → shen) (phases : gradual → hua) :
    united ∧ gradual → shen ∧ hua :=
  fun h => gradualAndUnfathomed unfathomed one phases
    ⟨(theThreeInPairs paired way a b c includes .sky).1,h⟩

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
    (first : ¬ ∃ x, qi x ∧ ¬ li x) (second : ¬ ∃ x, li x ∧ ¬ qi x) :
    change ∧ interact → elements ∧ ∀ x, qi x ∧ li x := by
  intro h
  obtain ⟨e,l⟩ := twoAndFive generate produce h
  exact ⟨e,fun x => ⟨formed l x,(principleInQi qi li first second x).mp (formed l x)⟩⟩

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
    (first : ¬ ∃ x, qi x ∧ ¬ li x) (second : ¬ ∃ x, li x ∧ ¬ qi x) :
    yang t ∧ change ∧ interact → (∃ v, before v t ∧ yang v) ∧ elements ∧ ∀ x, qi x ∧ li x := by
  rintro ⟨y,h⟩
  have n := yangInTheRound before move rest yang stillFirst moveFirst earlier isYang
  exact ⟨Classical.byContradiction fun none => n ⟨t,y,none⟩,
         formationAndEndowment generate produce qi li formed first second h⟩

theorem natureInItsConstitution {Thing : Type} {change elements interact life : Prop}
    (generate : change → elements) (produce : interact ∧ elements → life)
    (qi li nature : Thing → Prop) (formed : life → ∀ x, qi x)
    (first : ¬ ∃ x, qi x ∧ ¬ li x) (second : ¬ ∃ x, li x ∧ ¬ qi x)
    (endowed : ∀ x, li x → nature x) :
    change ∧ interact → ∀ x, li x ∧ (qi x ∧ nature x) := by
  intro h x
  obtain ⟨q,l⟩ := (formationAndEndowment generate produce qi li formed first second h).2 x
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

/- Zhu Xi, supplement to Daxue zhangju V, and glosses on the classic. -/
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

theorem positionAndGrowth {guarded watched centre harmony place growth settled thrive : Prop}
    (quiet : guarded → centre) (respond : watched → harmony)
    (order : centre → place) (nurture : harmony → growth)
    (abide : place → settled) (live : growth → thrive) :
    guarded ∧ watched → place ∧ settled ∧ growth ∧ thrive := by
  intro h
  have p := order (quiet h.1)
  have g := nurture (respond h.2)
  exact ⟨p,abide p,g,live g⟩

theorem whereToFindTheCentre {still nature impartial centre timely root : Prop}
    (unexpressed : still → nature ∧ impartial) (middle : still ∧ impartial → centre)
    (needed : timely → centre) (ground : centre → root)
    {Occasion : Type} (j : Occasion) (measure : Occasion → Nat) (apt : Occasion → Prop)
    (given : measure j = 3 ∨ measure j = 4 ∨ measure j = 7 ∨ measure j = 8)
    (due : apt j → measure j = 5) (atRest : still) :
    impartial ∧ root ∧ ¬ ∀ i, apt i :=
  ⟨(unexpressed atRest).2,
   ((beforeExpression unexpressed middle needed ground).1 atRest).2,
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
    (v : Time) {nature impartial centre timely root : Prop}
    (unexpressed : still v → nature ∧ impartial) (middle : still v ∧ impartial → centre)
    (needed : timely → centre) (ground : centre → root)
    (sense : ∀ t, still t → ¬ expressed t)
    (care : ∀ t, still t ∧ nurture t → ¬ think t ∧ aware t)
    (u : still v) (s : nurture v) :
    (¬ ∀ t, expressed t) ∧ root ∧ ¬ think v ∧ aware v :=
  ⟨whatTheOldReadingSpanned still expressed sense ⟨v,u⟩,
    ((beforeExpression unexpressed middle needed ground).1 u).2,care v ⟨u,s⟩⟩

theorem careAlreadyThere {Time : Type} (still stir alone guard extra nurture inspect aware : Time → Prop)
    (always : ∀ t, guard t) (particular : ∀ t, alone t → extra t)
    (both : ∀ t, nurture t ∧ inspect t) (t u : Time)
    (wake : ∀ v, still v ∧ nurture v → aware v) :
    still t ∧ stir u ∧ alone u → nurture t ∧ aware t ∧ inspect u ∧ extra u := by
  intro h
  obtain ⟨x,y⟩ := careThroughout still stir alone guard extra nurture inspect always particular both t u h
  exact ⟨x.2.1,wake t ⟨h.1,x.2.1⟩,y.2.2⟩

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
    (¬ ∀ t, expressed t) ∧ ∃ t, ought t ∧ ¬ expressed t := by
  have n := whatTheOldReadingSpanned still expressed sense appears
  obtain ⟨v,h⟩ := appears
  exact ⟨n,v,care v h,sense v h⟩

theorem theHeartInBoth {Time : Type} (still expressed nurture think aware : Time → Prop)
    (v : Time) {nature impartial centre timely root : Prop}
    (unexpressed : still v → nature ∧ impartial) (middle : still v ∧ impartial → centre)
    (needed : timely → centre) (ground : centre → root)
    (sense : ∀ t, still t → ¬ expressed t)
    (care : ∀ t, still t ∧ nurture t → ¬ think t ∧ aware t)
    (h : still v) (s : nurture v)
    (heart moved : Time → Prop) (u : Time) (always : ∀ t, heart t)
    (meeting : moved u) (arise : moved u → think u) :
    heart v ∧ heart u ∧ aware v ∧ root ∧ v ≠ u := by
  obtain ⟨_,r,n,a⟩ := noDimnessBeforeThought still expressed nurture think aware v
    unexpressed middle needed ground sense care h s
  exact ⟨always v,always u,a,r,fun eq => n (eq.symm ▸ arise meeting)⟩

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

theorem knowingTheEnd (work : u.longWork) :
    ∃ t, u.investigated t ∧ u.complete t ∧ knowsEnd t ∧ fixed t := by
  obtain ⟨t,_,i,c⟩ := atInsight u work
  have k := recognise t ⟨i,c⟩
  exact ⟨t,i,c,k,direct t k⟩

def CanReach (a : S → S → Prop) (p q : S → Prop) :=
  ∀ x, p x → ∃ y, a x y ∧ q y

variable (a : S → S → Prop) (quiet ease reflection : S → Prop)
    (pq : CanReach a fixed quiet) (qr : CanReach a quiet ease)
    (rs : CanReach a ease reflection)

theorem deliberation (work : u.longWork) :
    ∃ t v w y, knowsEnd t ∧ fixed t ∧ a t v ∧ quiet v ∧ a v w ∧ ease w ∧
      a w y ∧ reflection y := by
  obtain ⟨t,_,_,k,f⟩ := knowingTheEnd u knowsEnd fixed recognise direct work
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
  obtain ⟨t,_,c,k,f⟩ := knowingTheEnd u knowsEnd fixed recognise direct work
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

theorem judgementInTheFamily {cultivate able home country world : Prop}
    (root : ¬ cultivate → ¬ able) (effective : home → able)
    (family : country → home) (realm : world → country)
    (blind biased : Fin 5 → Prop) (neglect : ∀ i, blind i → biased i ∧ ¬ cultivate) :
    country → cultivate ∧ ∀ i, ¬ blind i := by
  intro c
  exact ⟨(rootAndBranches root effective family realm).2.1 c,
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

/- Wang Shouren, Daxue wen. Several matters may occupy one intention.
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

theorem practisingCare (work : practice atWork good bad done removed)
    (duties : Relation → X → Prop) (unity clear : Relation → Prop)
    (onlyThroughCare : ∀ i, unity i → extendsTo duties done i)
    (onlyInUnity : ∀ i, clear i → unity i) :
    ∀ i, (extendsTo duties (fun x => attended atWork x ∧ good x) i →
      extendsTo duties done i) ∧
      (clear i → ∃ x, duties i x ∧ done x) := by
  intro i
  constructor
  · rintro ⟨someDuty,scope⟩
    have allDone := (noMatterOmitted atWork good bad done removed work).1
    have care : extendsTo duties done i :=
      ⟨someDuty,fun x h => allDone x (scope x h).1 (scope x h).2⟩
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
    (∀ t, smelt t → acted t) ∧ ¬ (∀ t, present t → known t) := by
  obtain ⟨t,p,_,n⟩ := blocked
  exact ⟨fun s h => (aversionWhenSmelt smelt known disliked acted perceive already actNow s h).2.2,
    fun all => n (all t p)⟩

theorem intentionFromTheHeart (heart : I → Prop) (thing : X → Prop)
    (source : ∀ i, heart i) (occasion : ∀ i, ∃ x, atWork i x)
    (means : ∀ x, thing x ↔ attended atWork x) :
    (∀ i, ∃ x, atWork i x ∧ thing x) ∧
    ∀ x, thing x → ∃ i, heart i ∧ atWork i x := by
  constructor
  · intro i
    obtain ⟨x,h⟩ := occasion i
    exact ⟨x,h,(means x).mpr ⟨i,h⟩⟩
  · intro x w
    obtain ⟨i,h⟩ := (means x).mp w
    exact ⟨i,source i,h⟩

theorem careInThisIntention (heart : I → Prop) (thing : X → Prop)
    (source : ∀ i, heart i) (occasion : ∀ i, ∃ x, atWork i x)
    (means : ∀ x, thing x ↔ attended atWork x)
    (work : practice atWork good bad done removed) (duties : Relation → X → Prop)
    (someDuty : ∃ x, duties .father x)
    (scope : ∀ x, duties .father x → thing x ∧ good x) :
    extendsTo duties done .father ∧
    ∀ x, duties .father x → ∃ i, heart i ∧ atWork i x ∧ done x := by
  have trace := (intentionFromTheHeart atWork heart thing source occasion means).2
  have act := (noMatterOmitted atWork good bad done removed work).1
  have each : ∀ x, duties .father x → ∃ i, heart i ∧ atWork i x ∧ done x := by
    intro x h
    obtain ⟨w,g⟩ := scope x h
    obtain ⟨i,f,r⟩ := trace x w
    exact ⟨i,f,r,act x ⟨i,r⟩ g⟩
  refine ⟨⟨someDuty,?_⟩,each⟩
  intro x h
  obtain ⟨_,_,_,d⟩ := each x h
  exact d

theorem nothingBeyondIntention (heart : I → Prop) (thing task : X → Prop)
    (source : ∀ i, heart i) (occasion : ∀ i, ∃ x, atWork i x)
    (means : ∀ x, thing x ↔ attended atWork x) :
    (¬ ∃ x, thing x ∧ ¬ ∃ i, heart i ∧ atWork i x) ∧
    ((∀ x, thing x → task x) ↔ ∀ i x, atWork i x → task x) := by
  have back := (intentionFromTheHeart atWork heart thing source occasion means).2
  refine ⟨fun ⟨x,w,n⟩ => n (back x w),?_⟩
  exact ⟨fun h => (fromIntention atWork task).mpr (fun x a => h x ((means x).mpr a)),
    fun f x w => (fromIntention atWork task).mp f x ((means x).mp w)⟩

theorem unobscuredInTheMatter (heart : I → Prop) (thing cleanse clear : X → Prop)
    (source : ∀ i, heart i) (occasion : ∀ i, ∃ x, atWork i x)
    (means : ∀ x, thing x ↔ attended atWork x)
    (work : ∀ x, thing x → (good x → done x) ∧ (bad x → removed x))
    (know : ∀ x, cleanse x → clear x) :
    ∀ i x, atWork i x ∧ cleanse x →
      ((good x → done x) ∧ (bad x → removed x)) ∧ clear x := by
  have all := (nothingBeyondIntention atWork heart thing
    (fun x => (good x → done x) ∧ (bad x → removed x)) source occasion means).2.mp work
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
    (absent : ∀ r, ¬ intention r → ¬ principle r)
    {filial : Prop} (sincere : filial → intention .filial)
    (now consider seek : Season → Prop)
    (notice : ∀ s, filial ∧ now s → consider s)
    (care : ∀ s, filial ∧ consider s → seek s) :
    filial → principle .filial ∧ ∀ s, now s → consider s ∧ seek s := by
  intro f
  refine ⟨(heartAndPrinciple intention principle present absent .filial).mp (sincere f),?_⟩
  intro s time
  have c := notice s ⟨f,time⟩
  exact ⟨c,care s ⟨f,c⟩⟩

theorem rootAndBranchesOfCare (intention principle : Duty → Prop)
    (present : ∀ r, intention r → principle r)
    (absent : ∀ r, ¬ intention r → ¬ principle r)
    {filial : Prop} (sincere : filial → intention .filial)
    (now consider seek branch : Season → Prop)
    (notice : ∀ s, filial ∧ now s → consider s)
    (care : ∀ s, filial ∧ consider s → seek s)
    (root : ∀ s, branch s → filial) :
    (∃ s, branch s) → principle .filial ∧ ∀ s, now s → seek s := by
  rintro ⟨s,b⟩
  obtain ⟨l,each⟩ := winterAndSummer intention principle present absent sincere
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

theorem orderOfCare {stakes both rite wisdom trust : Prop} (love prefer : Recipient → Prop)
    (care : love .kin ∧ love .passerBy)
    (choice : stakes ∧ ¬ both → prefer .kin ∧ ¬ prefer .passerBy)
    (follow know keep : (Recipient → Prop) → Prop)
    (li : follow prefer → rite) (zhi : know prefer → wisdom) (xin : keep prefer → trust) :
    stakes ∧ ¬ both → (∃ y, love y ∧ ¬ prefer y) ∧
      (follow prefer ∧ know prefer ∧ keep prefer → rite ∧ wisdom ∧ trust) :=
  fun h => ⟨(oneBowl love prefer care choice h).2.2,
    fun f => ⟨li f.1,zhi f.2.1,xin f.2.2⟩⟩

theorem seasonalPractice (intention principle : Duty → Prop)
    (present : ∀ r, intention r → principle r)
    (absent : ∀ r, ¬ intention r → ¬ principle r)
    {filial : Prop} (sincere : filial → intention .filial)
    (now consider seek branch : Season → Prop)
    (notice : ∀ s, filial ∧ now s → consider s)
    (care : ∀ s, filial ∧ consider s → seek s)
    (root : ∀ s, branch s → filial)
    (heart : I → Prop) (thing : X → Prop)
    (source : ∀ i, heart i) (occasion : ∀ i, ∃ x, atWork i x)
    (means : ∀ x, thing x ↔ attended atWork x)
    (work : practice atWork good bad done removed) (duties : Relation → X → Prop)
    (s : Season) (x : Season → X) (here : ∀ t, seek t → duties .father (x t))
    (scope : ∀ y, duties .father y → thing y ∧ good y) :
    (∃ t, branch t) ∧ now s → principle .filial ∧ seek s ∧
       ∃ i, heart i ∧ atWork i (x s) ∧ done (x s) := by
  rintro ⟨b,n⟩
  obtain ⟨l,q⟩ := rootAndBranchesOfCare intention principle present absent sincere
    now consider seek branch notice care root b
  have picked := here s (q s n)
  have acts := careInThisIntention atWork good bad done removed heart thing
    source occasion means work duties ⟨x s,picked⟩ scope
  exact ⟨l,q s n,acts.2 (x s) picked⟩

theorem thisActOfSeeing {Time : Type} (before looking still bright : Time → Prop)
    (t u : Time) {knows : Prop} (quiet : before t → still t)
    (colour : looking u → bright u) (learn : still t ∧ bright u → knows)
    (heart : I → Prop) (thing : X → Prop) (source : ∀ i, heart i)
    (occasion : ∀ i, ∃ x, atWork i x) (means : ∀ x, thing x ↔ attended atWork x)
    (x : X) (i : I) (early : before t) (now : looking u) (sight : atWork i x) :
    bright u ∧ knows ∧ thing x ∧ ∃ j, heart j ∧ atWork j x := by
  obtain ⟨_,m,k⟩ := seeingTheFlower before looking still bright t u quiet colour learn ⟨early,now⟩
  have w := (means x).mpr ⟨i,sight⟩
  exact ⟨m,k,w,(intentionFromTheHeart atWork heart thing source occasion means).2 x w⟩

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
  obtain ⟨x,r,w⟩ := (intentionFromTheHeart atWork heart thing source occasion means).1 i
  exact ⟨x,source i,r,one x w⟩

theorem knowledgeInThisVeryMatter (heart : I → Prop) (thing cleanse clear : X → Prop)
    (source : ∀ i, heart i) (occasion : ∀ i, ∃ x, atWork i x)
    (means : ∀ x, thing x ↔ attended atWork x)
    (work : ∀ x, thing x → (good x → done x) ∧ (bad x → removed x))
    (know : ∀ x, cleanse x → clear x) :
    ∀ x, thing x ∧ cleanse x → ∃ i, heart i ∧ atWork i x ∧
      ((good x → done x) ∧ (bad x → removed x)) ∧ clear x := by
  intro x t
  obtain ⟨i,h,r⟩ := (intentionFromTheHeart atWork heart thing source occasion means).2 x t.1
  exact ⟨i,h,r,unobscuredInTheMatter atWork good bad done removed heart thing cleanse clear
    source occasion means work know i x ⟨r,t.2⟩⟩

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
  obtain ⟨x,r,w⟩ := (intentionFromTheHeart atWork heart thing source occasion means).1 i
  exact ⟨i,x,d,b,source i,r,w⟩

theorem tastingAndTravelling {taste path mouth walk : Prop}
    (food : taste → mouth) (road : path → walk) :
    (¬ mouth → ¬ taste) ∧ (¬ walk → ¬ path) :=
  ⟨fun n h => n (food h),fun n h => n (road h)⟩

theorem knowingTheRoad (desire start : I → Prop) {knows taste path mouth walk : Prop}
    (before : knows → ∃ i, desire i) (first : ∀ i, desire i → start i)
    (food : taste → mouth) (road : path → walk)
    (k : knows) (notYet : ¬ walk) : (∃ i, desire i ∧ start i) ∧ ¬ path :=
  ⟨theBeginningOfEating desire start before first k,(tastingAndTravelling food road).2 notYet⟩

theorem theKnowledgeInTheAct (knows acts true earnest : X → Prop)
    (real : ∀ x, knows x ∧ true x → acts x) (clear : ∀ x, acts x ∧ earnest x → knows x) :
    ∀ x, true x ∧ earnest x → (knows x ↔ acts x) :=
  fun x h => ⟨fun k => real x ⟨k,h.1⟩,fun u => clear x ⟨u,h.2⟩⟩

theorem fromBeginningToEnd {Stage : Type} {J : Stage → Type} (b e : Stage) (work : Stage → Prop)
    (fromStart : ∀ s, work s) (endLater : e ≠ b)
    (whereAt : ∀ t, J t → X → Prop) (heart : ∀ t, J t → Prop)
    (thing : Stage → X → Prop) (examine extend attest correct : Stage → X → Prop)
    (source : ∀ t i, heart t i)
    (somewhere : ∀ t i, ∃ x, whereAt t i x)
    (matter : ∀ t x, thing t x ↔ attended (whereAt t) x)
    (one : ∀ t x, work t ∧ thing t x → examine t x ∧ extend t x ∧ attest t x ∧ correct t x) :
    ∀ t, t = b ∨ t = e → ∀ i,
      ∃ x, whereAt t i x ∧ examine t x ∧ extend t x ∧ attest t x ∧ correct t x := by
  obtain ⟨a,z,_⟩ := throughoutTheWork b e work fromStart endLater
  intro t pair i
  have w : work t := pair.elim (fun p => p.symm ▸ a) (fun p => p.symm ▸ z)
  obtain ⟨x,_,h⟩ := oneMatterInAllFour (whereAt t) (heart t) (thing t)
    (examine t) (extend t) (attest t) (correct t)
    (source t) (somewhere t) (matter t) (fun y m => one t y ⟨w,m⟩) i
  exact ⟨x,h⟩

end Synthesis.SongMing
