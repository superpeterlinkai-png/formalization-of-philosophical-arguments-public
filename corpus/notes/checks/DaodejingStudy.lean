namespace Recheck.DaodejingStudy

/- 第十一章。三个「當其無」各就所成之物而言。 -/
inductive Artifact where
  | cart | vessel | room

/-- 把三句「有……之用」合读。各物所需留空的部位依物而定。 -/
theorem spaceForEach {S : Type} (need free : Artifact → S → Prop)
    (usable : Artifact → Prop) (depends : ∀ a, usable a → ∀ s, need a s → free a s)
    (cart : usable .cart) (vessel : usable .vessel) (room : usable .room) :
    ∀ a s, need a s → free a s := by
  intro a
  cases a with
  | cart => exact depends _ cart
  | vessel => exact depends _ vessel
  | room => exact depends _ room

/-- 「以其無能受物之故，故能以實統眾也」。三十辐共此一毂。 -/
theorem commonHub {H : Type} (solid hollow receives : H → Prop)
    (joined : Fin 30 → H → Prop) (openTo : ∀ h, hollow h → receives h)
    (unites : ∀ h, solid h → receives h → ∀ i, joined i h)
    (hub : ∃ h, solid h ∧ hollow h) :
    ∃ h, solid h ∧ receives h ∧ ∀ i, joined i h := by
  obtain ⟨h,body,space⟩ := hub
  have capacity := openTo h space
  exact ⟨h,body,capacity,unites h body capacity⟩

/- 第一章注以始、母为「兩者」，以玄为所出。 -/
variable {X N : Type}

/-- 「在首則謂之始，在終則謂之母」。两称随所施而异，共同所出仍可指明。 -/
theorem originAndNames {Y : Type} (origin : X → Y → Prop) (called : X → N)
    (first last : X) (dark : Y) (beginning mother : N)
    (fromFirst : origin first dark) (fromLast : origin last dark)
    (atFirst : called first = beginning) (atLast : called last = mother)
    (different : beginning ≠ mother) :
    (∃ x, origin first x ∧ origin last x) ∧ called first ≠ called last := by
  exact ⟨⟨dark,fromFirst,fromLast⟩,fun e => different (atFirst.symm.trans (e.trans atLast))⟩

/-- 据「始物之妙」「終物之徼」读「觀」。两句各留其所说的观物条件。 -/
theorem observingStartAndEnd (empty desiring subtle limit start finish : X → Prop)
    (seeSubtle : ∀ x, empty x → subtle x) (seeLimit : ∀ x, desiring x → limit x)
    (first : ∀ x, subtle x → start x) (last : ∀ x, limit x → finish x) :
    (∀ x, empty x → start x) ∧ (∀ x, desiring x → finish x) :=
  ⟨fun x h => first x (seeSubtle x h),fun x h => last x (seeLimit x h)⟩

/-- 第二十五章注。「名以定形」与「字以稱可言」。
    从混成无形及「無物而不由」分别说明不可定名与字之曰道。 -/
theorem calledDao {Thing : Type} (shaped : X → Prop) (names styles : X → N → Prop)
    (via : Thing → X → Prop) (d : X) (tao : N)
    (name : ∀ x n, names x n → shaped x) (unfigured : ¬ shaped d)
    (designation : (∀ t, via t d) → styles d tao) (allVia : ∀ t, via t d) :
    (¬ ∃ n, names d n) ∧ styles d tao := by
  refine ⟨?_,designation allVia⟩
  rintro ⟨n,h⟩
  exact unfigured (name d n h)

/- 第五十一章，生、畜、形、成。 -/

/-- 「凡物之所以生，功之所以成，皆有所由」。「推而極之」才合说由道。 -/
theorem traceToDao {Y : Type} (birth achievement : X → Prop)
    (via ultimate : X → Y → Prop) (dao : Y)
    (begins : ∀ x, birth x → ∃ y, via x y) (ends : ∀ x, achievement x → ∃ y, via x y)
    (trace : ∀ x, (∃ y, via x y) → ultimate x dao) :
    ∀ x, birth x ∨ achievement x → (∃ y, via x y) ∧ ultimate x dao := by
  intro x h
  have source := h.elim (begins x) (ends x)
  exact ⟨source,trace x source⟩

/-- 同一物的三处「而後」。先后的传递性用来衔接三处。 -/
theorem orderOfGrowth {T : Type} (before : T → T → Prop)
    (born nourished formed complete : X → T)
    (trans : ∀ i j k, before i j → before j k → before i k)
    (steps : ∀ x, before (born x) (nourished x) ∧ before (nourished x) (formed x) ∧
      before (formed x) (complete x)) :
    ∀ x, before (born x) (formed x) ∧ before (nourished x) (complete x) ∧
      before (born x) (complete x) := by
  intro x
  obtain ⟨a,b,c⟩ := steps x
  have later := trans _ _ _ b c
  exact ⟨trans _ _ _ a b,later,trans _ _ _ a later⟩

/-- 「尊道而貴德」注据文求堂本原页七二。
    「由之乃得」给出所得的条件，「失之則害」给出失德的后果。 -/
theorem honoringDaoAndDe (gain viaDao loseDe harm honorDao valueDe : X → Prop)
    (way : ∀ x, gain x → viaDao x) (loss : ∀ x, loseDe x → harm x)
    (honor : ∀ x, (gain x → viaDao x) → honorDao x)
    (value : ∀ x, (loseDe x → harm x) → valueDe x) :
    ∀ x, honorDao x ∧ valueDe x :=
  fun x => ⟨honor x (way x),value x (loss x)⟩

/- 第四十九章。随句注释「德善」，长注解释「百姓皆注其耳目」。 -/
variable {P A : Type}

/-- 依「各因其用則善不失也」把「各」落在所遇之人。
    「德善」下注「無棄人也」，这里试以善待各人而无所失来解。 -/
theorem goodPreserved {Use : Type} (suited followed : P → Use → Prop)
    (treatedWell discarded : P → Prop)
    (each : ∀ p, ∃ u, suited p u ∧ followed p u)
    (preserve : ∀ p u, suited p u → followed p u → treatedWell p)
    (retain : (∀ p, treatedWell p) → ¬ ∃ p, discarded p) :
    (∀ p, treatedWell p) ∧ ¬ ∃ p, discarded p := by
  have all : ∀ p, treatedWell p := by
    intro p
    obtain ⟨u,h,f⟩ := each p
    exact preserve p u h f
  exact ⟨all,retain all⟩

/-- 「無所察焉，百姓何避，無所求焉，百姓何應」以下。
    察与避、求与应分列，合到「莫不用其情」。 -/
theorem actingFromOneself (inspect demand : Prop) (avoid comply express : P → Prop)
    (noAvoid : ¬ inspect → ∀ p, ¬ avoid p) (noReply : ¬ demand → ∀ p, ¬ comply p)
    (free : ∀ p, ¬ avoid p → ¬ comply p → express p)
    (unexamined : ¬ inspect) (unsought : ¬ demand) :
    ∀ p, express p :=
  fun p => free p (noAvoid unexamined p) (noReply unsought p)

/-- 「不敢異則莫肯用其情矣」。将「莫肯」读作无一人肯。 -/
theorem afraidToDiffer (afraid : Prop) (willing : P → Prop)
    (silence : afraid → ∀ p, ¬ willing p) (fear : afraid) :
    ¬ ∃ p, willing p := by
  rintro ⟨p,w⟩
  exact silence fear p w

/-- 「言者言其所知，行者行其所能」。承接「無避無應」一段。
    以各用其情而不舍所长解释末两句，分别保留言、行的对象。 -/
theorem speechAndAction {S : Type} (inspect demand : Prop) (avoid comply express : P → Prop)
    (say know : P → S → Prop) (doAct able : P → A → Prop)
    (noAvoid : ¬ inspect → ∀ p, ¬ avoid p) (noReply : ¬ demand → ∀ p, ¬ comply p)
    (free : ∀ p, ¬ avoid p → ¬ comply p → express p)
    (speak : ∀ p, express p → ∀ s, say p s → know p s)
    (act : ∀ p, express p → ∀ a, doAct p a → able p a)
    (unexamined : ¬ inspect) (unsought : ¬ demand) :
    (∀ p s, say p s → know p s) ∧ (∀ p a, doAct p a → able p a) := by
  have each := actingFromOneself inspect demand avoid comply express noAvoid noReply free
    unexamined unsought
  exact ⟨fun p => speak p (each p),fun p => act p (each p)⟩

/-- 第三章注。依「尚賢顯名，榮過其任，為而常校」读争竞的由来。 -/
theorem honorBeyondOffice (acclaimed excess rivalry : X → Prop)
    (glory : ∀ x, acclaimed x → excess x) (compare : ∀ x, excess x → rivalry x) :
    ∀ x, acclaimed x → excess x ∧ rivalry x :=
  fun x h => ⟨glory x h,compare x (glory x h)⟩

/- 第六十五章。按长注所述的一次治民经过，先动民，随后防民。 -/

/-- 「以智術動民。邪心既動，復以巧術防民之偽」。
    对注中这次施政，记下继动民而用的那一防法。 -/
theorem stirringAndGuarding {D : Type} (stir intention : X → Prop)
    (device : X → D) (guard : X → D → Prop)
    (moved : ∀ x, stir x → intention x) (resort : ∀ x, intention x → guard x (device x)) :
    ∀ x, stir x → intention x ∧ guard x (device x) :=
  fun x h => ⟨moved x h,resort x (moved x h)⟩

/-- 「民知其術」以后依文求堂本原页九四「隨防而避之」。
    将识破该次防法列作条件，再推至「奸偽益滋」。 -/
theorem evasionAndGuile {D : Type} (stir intention : X → Prop)
    (device : X → D) (guard known avoid : X → D → Prop) (subtle guile : X → Prop)
    (moved : ∀ x, stir x → intention x) (resort : ∀ x, intention x → guard x (device x))
    (evade : ∀ x d, guard x d → known x d → avoid x d)
    (scheme : ∀ x d, avoid x d → subtle x) (grow : ∀ x, subtle x → guile x) :
    ∀ x, stir x → known x (device x) → avoid x (device x) ∧ subtle x ∧ guile x := by
  intro x h k
  have g := (stirringAndGuarding stir intention device guard moved resort x h).2
  have a := evade x (device x) g k
  have s := scheme x (device x) a
  exact ⟨a,s,grow x s⟩

/- 第六十一章。「下」与「取」。两句注文让对方作附、纳的主语。 -/
variable {B S : Type}

/-- 「大國以下小國」下接「小國則附之」。
    「小國以下大國」下接「大國納之也」。逐句留下各自的条件。 -/
theorem joiningAndReceiving (down : B → S → Prop) (defer : S → B → Prop)
    (join : S → B → Prop) (takeIn : B → S → Prop)
    (takeSmall : B → S → Prop) (takeLarge : S → B → Prop)
    (first : ∀ b s, down b s → takeSmall b s) (last : ∀ b s, defer s b → takeLarge s b)
    (attach : ∀ b s, takeSmall b s → join s b) (accept : ∀ b s, takeLarge s b → takeIn b s) :
    ∀ b s, (down b s → join s b) ∧ (defer s b → takeIn b s) :=
  fun b s => ⟨fun d => attach b s (first b s d),fun d => accept b s (last b s d)⟩

/-- 「以其靜故能為下也」「靜而不求，物自歸之也」。
    前处取其能，后处兼有不求的条件。 -/
theorem quietAndLow (quiet seek canLower returnTo : X → Prop)
    (capacity : ∀ x, quiet x → canLower x)
    (gather : ∀ x, quiet x → ¬ seek x → returnTo x) :
    ∀ x, quiet x → ¬ seek x → canLower x ∧ returnTo x :=
  fun x h n => ⟨capacity x h,gather x h n⟩

/-- 据「兼畜人」「入事人」解释「各得其所欲」。
    由小国来附通向大国可以兼畜，由大国相纳通向小国可以入事，是这里所取的解释。 -/
theorem aimsOfBoth (down : B → S → Prop) (defer : S → B → Prop)
    (join : S → B → Prop) (takeIn support : B → S → Prop) (serve : S → B → Prop)
    (takeSmall : B → S → Prop) (takeLarge : S → B → Prop)
    (first : ∀ b s, down b s → takeSmall b s) (last : ∀ b s, defer s b → takeLarge s b)
    (attach : ∀ b s, takeSmall b s → join s b) (accept : ∀ b s, takeLarge s b → takeIn b s)
    (care : ∀ b s, join s b → support b s) (enter : ∀ b s, takeIn b s → serve s b) :
    ∀ b s, down b s → defer s b → support b s ∧ serve s b := by
  intro b s lowB lowS
  obtain ⟨j,t⟩ := joiningAndReceiving down defer join takeIn takeSmall takeLarge
    first last attach accept b s
  exact ⟨care b s (j lowB),enter b s (t lowS)⟩

/-- 「小國修下自全而已，不能令天下歸之，大國修下則天下歸之」。
    「不能令天下歸之」所说是小国能使之然的范围。 -/
theorem preservingAndGathering (lowSmall intact canDrawAll : S → Prop)
    (lowGreat allReturn : B → Prop)
    (preserve : ∀ s, lowSmall s → intact s)
    (extent : ∀ s, lowSmall s → ¬ canDrawAll s)
    (gather : ∀ b, lowGreat b → allReturn b) :
    ∀ b s, lowGreat b → lowSmall s → intact s ∧ ¬ canDrawAll s ∧ allReturn b :=
  fun b s h k => ⟨preserve s k,extent s k,gather b h⟩

/-- 以「百川流之」参看「天下流之」。把大国处下读作向所论各小国处下。
    说到接纳时，仍逐国保留小国处下的条件。 -/
theorem smallerStates (down : B → S → Prop) (defer : S → B → Prop)
    (join : S → B → Prop) (takeIn : B → S → Prop)
    (takeSmall : B → S → Prop) (takeLarge : S → B → Prop)
    (first : ∀ b s, down b s → takeSmall b s) (last : ∀ b s, defer s b → takeLarge s b)
    (attach : ∀ b s, takeSmall b s → join s b) (accept : ∀ b s, takeLarge s b → takeIn b s)
    (b : B) (low : ∀ s, down b s) :
    ∀ s, join s b ∧ (defer s b → takeIn b s) := by
  intro s
  obtain ⟨j,t⟩ := joiningAndReceiving down defer join takeIn takeSmall takeLarge
    first last attach accept b s
  exact ⟨j (low s),t⟩

/- 第七十九章。从「不明理其契」说到和解之后仍有余怨。 -/
variable {Case : Type}

/-- 「不明理其契，以致大怨已至。而德和之，其傷不復，故有餘怨也」。
    同一事件里，伤未复者和留怨者取作同一人。 -/
theorem injuryAfterSettlement (neglected large reconciled : Case → Prop)
    (injured healed resentment : Case → P → Prop)
    (arise : ∀ c, neglected c → large c)
    (wound : ∀ c, large c → reconciled c → ∃ p, injured c p ∧ ¬ healed c p)
    (remain : ∀ c p, injured c p → ¬ healed c p → resentment c p) :
    ∀ c, neglected c → reconciled c →
      large c ∧ ∃ p, injured c p ∧ ¬ healed c p ∧ resentment c p := by
  intro c n r
  have g := arise c n
  obtain ⟨p,w,u⟩ := wound c g r
  exact ⟨g,p,w,u,remain c p w u⟩

/-- 「有德司契」注。念思其契意在「防怨之所由生」。
    录文作「不念怨生而後責於人」，本式据「念」字说其所用心。
    文求堂本原页一〇七作「不令怨生」。 -/
theorem mindingTheTally (virtuous mindful attendOrigin intendBlame : P → Prop)
    (care : ∀ p, virtuous p → mindful p)
    (purpose : ∀ p, mindful p → attendOrigin p)
    (restraint : ∀ p, virtuous p → ¬ intendBlame p) :
    ∀ p, virtuous p → mindful p ∧ attendOrigin p ∧ ¬ intendBlame p :=
  fun p h => ⟨care p h,purpose p (care p h),restraint p h⟩

/-- 第六十三章注。小怨「不足以報」，大怨「天下之所欲誅」。
    若大怨上所顺的正是天下同有的诛责之意，依末句可称德。 -/
theorem sharedJudgment (small great insufficient wantPunishment : Case → Prop)
    (followWish followCommon virtue : Case → Prop)
    (minor : ∀ c, small c → insufficient c)
    (publicWish : ∀ c, great c → wantPunishment c)
    (accord : ∀ c, wantPunishment c → followWish c → followCommon c)
    (de : ∀ c, followCommon c → virtue c) :
    (∀ c, small c → insufficient c) ∧
    (∀ c, great c → wantPunishment c ∧ (followWish c → virtue c)) :=
  ⟨minor,fun c h => ⟨publicWish c h,fun f => de c (accord c (publicWish c h) f)⟩⟩

/- 第六十四章注「此四者，皆說慎終也」。
    取安时持、微时散两项。用自然数依次记录所遇时机。 -/
def watch (calm slight hold disperse : Nat → Prop) (n : Nat) :=
  (calm n → hold n) ∧ (slight n → disperse n)

def throughout (care : Nat → Prop) (n : Nat) := ∀ j, j ≤ n → care j

/-- 整段都尽到照料，恰是两项都在相应时机做到。 -/
theorem attention (calm slight hold disperse : Nat → Prop) (n : Nat) :
    throughout (watch calm slight hold disperse) n ↔
      (∀ j, j ≤ n → calm j → hold j) ∧ (∀ j, j ≤ n → slight j → disperse j) := by
  constructor
  · intro h
    exact ⟨fun j hj => (h j hj).1,fun j hj => (h j hj).2⟩
  · intro h j hj
    exact ⟨h.1 j hj,h.2 j hj⟩

/-- 把「幾成」时仍要照料的两项单独列出。 -/
theorem careAtTheEnd (calm slight hold disperse : Nat → Prop) (n : Nat) :
    throughout (watch calm slight hold disperse) (n+1) ↔
      throughout (watch calm slight hold disperse) n ∧
      (calm (n+1) → hold (n+1)) ∧ (slight (n+1) → disperse (n+1)) := by
  constructor
  · intro h
    exact ⟨fun j e => h j (Nat.le_trans e (Nat.le_succ _)),h _ (Nat.le_refl _)⟩
  · rintro ⟨earlier,last⟩ j h
    rcases Nat.eq_or_lt_of_le h with e|e
    · exact e.symm ▸ last
    · exact earlier j (Nat.le_of_lt_succ e)

/- 第七十一章。用各情形中的所知分别解释经文和注文的几种句读。
    can w v 表示在 w 看来，v 仍属可能。 -/
namespace ObjectsOfKnowing

variable {W : Type}

def knows (can : W → W → Prop) (p : W → Prop) (w : W) :=
  ∀ v, can w v → p v

def knowsGap (can : W → W → Prop) (p : W → Prop) :=
  knows can (fun v => ¬ knows can p v)

/-- 「知不知」试读为自知不知此事。若所考虑的情形包括实况，
    在实况下确实不知此事。 -/
theorem gap (can : W → W → Prop) (p : W → Prop) (w : W)
    (present : can w w) (aware : knowsGap can p w) :
    ¬ knows can p w :=
  aware w present

/-- 将两层「知」依次展开。每到一种仍属可能的情形，
    从那里看都还有使 p 不成立的情形。 -/
theorem knowingIgnorance (can : W → W → Prop) (p : W → Prop) (w : W) :
    knowsGap can p w ↔ ∀ v, can w v → ∃ u, can v u ∧ ¬ p u := by
  constructor
  · intro h v e
    apply Classical.byContradiction
    intro none
    exact h v e (fun u t => Classical.byContradiction (fun f => none ⟨u,t,f⟩))
  · intro h v e knowsP
    obtain ⟨u,t,f⟩ := h v e
    exact f (knowsP u t)

/-- 「不知知」试读为不知而自认知道。只在自知不知处，
    排除此举与排除自认知道同义。 -/
theorem firstReading (can : W → W → Prop) (p claims : W → Prop)
    (present : ∀ w, can w w) :
    (∀ w, knowsGap can p w → ¬ (¬ knows can p w ∧ claims w)) ↔
    (∀ w, knowsGap can p w → ¬ claims w) := by
  constructor
  · exact fun h w a c => h w a ⟨gap can p w (present w) a,c⟩
  · exact fun h w a m => h w a m.2

/-- 王注录文试将「知之不足任」作所知的内容 q。
    取后半经文「夫唯病病，是以不病」，再依此句读推到知 q。 -/
theorem knowledgeOfLimits (can : W → W → Prop) (q ill recognize : W → Prop)
    (risk : ∀ w, ¬ knows can q w → ill w)
    (relief : ∀ w, recognize w → ¬ ill w) :
    ∀ w, recognize w → ¬ ill w ∧ knows can q w :=
  fun w r => ⟨relief w r,Classical.byContradiction (fun h => relief w r (risk w h))⟩

/-- 文求堂本原页一〇〇断「不知知之。不足任。則病也」。
    若「不足任」承接不知而自认知道之举，再把经文「病病」一句用到此处。 -/
theorem untrustworthyClaim (can : W → W → Prop) (p claims unfit ill recognize : W → Prop)
    (present : ∀ w, can w w)
    (fault : ∀ w, ¬ knows can p w ∧ claims w → unfit w)
    (danger : ∀ w, unfit w → ill w)
    (relief : ∀ w, recognize w → ¬ ill w) :
    ∀ w, recognize w → knowsGap can p w → ¬ claims w := by
  intro w r a c
  exact relief w r (danger w (fault w ⟨gap can p w (present w) a,c⟩))

end ObjectsOfKnowing
end Recheck.DaodejingStudy
