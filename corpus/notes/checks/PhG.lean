import PhilosophyLean.HegelSpiritRight

namespace Recheck.PhG
open PhilosophyLean.Spirit Immanent Exposition

variable {X : Type}

-- @741 若只宣布目的还没有展开事情本身，而要呈现整体就得在它的生成中说出结果，那么既宣布目的又只报出结果，仍只是认识的开头。|序言第 3 段容许用目的和结果交代开头。这里把「只报出」具体落实为没有展示这个结果的生成。
theorem announcingPurposeAndResult {P R G : Type}
    (states : P → R → Prop) (presents : P → G → Prop) (becomes : G → R → Prop)
    (whole : P → R → Prop) (announces begins : P → Prop)
    (sense : ∀ p r, whole p r ↔ states p r ∧ ∃ g, becomes g r ∧ presents p g)
    (start : ∀ p r, announces p → states p r → begins p)
    {p : P} {r : R} (purpose : announces p) (outcome : states p r)
    (missing : ∀ g, becomes g r → ¬ presents p g) :
    begins p ∧ ¬whole p r := by
  have result := theResultTogetherWithItsBecoming P R G states presents becomes whole sense
  exact ⟨start p r purpose outcome,result.1 p r outcome missing⟩

-- @742 若花蕾、花和果实因过渡而成为有机统一的必要环节，而这三者的同等必要性构成这株植物的生命，那么在花排挤花蕾、果实排挤花的地方，也正有这种生命的统一。|序言第 2 段末由同等必要性说到整体的生命。末项前提限于原段列举的三种形态。
theorem theLifeOfTheWhole {F : Type}
    (displaces incompatible passesInto : F → F → Prop) (moment necessary : F → Prop)
    (bud blossom fruit : F) (life : F → F → F → Prop)
    (flower : displaces blossom bud) (harvest : displaces fruit blossom)
    (opens : passesInto bud blossom) (ripens : passesInto blossom fruit)
    (excludes : ∀ x y, displaces y x → incompatible x y)
    (fluid : ∀ x y, passesInto x y → moment x ∧ moment y)
    (within : ∀ x, moment x → necessary x)
    (living : necessary bud → necessary blossom → necessary fruit → life bud blossom fruit) :
    incompatible bud blossom ∧ incompatible blossom fruit ∧ life bud blossom fruit := by
  obtain ⟨a,b,c,d,e⟩ := budBlossomAndFruit F displaces incompatible passesInto moment necessary
    bud blossom fruit flower harvest opens ripens excludes fluid within
  exact ⟨a,b,living c d e⟩

-- @742 对一种体系的反驳，若确从它的原则本身指出缺陷，又从这一步看到原则怎样得到补充，那么这同一次反驳中能认出否定活动和积极进展。|把序言第 2 段末「反对一个哲学体系」接到第 24 段关于彻底反驳的论述来读。这里考察反驳自身的进展，没有预先把每一套体系定为必要环节。
theorem theAdvanceInAnObjection {P M : Type}
    (principleOnly deficient : P → Prop)
    (thoroughRefutation showsDefect fromWithin develops suppliesWhatLacks : M → P → Prop)
    (negative positive : M → P → Prop)
    (first : ∀ p, principleOnly p → deficient p)
    (refute : ∀ m p, thoroughRefutation m p → showsDefect m p ∧ fromWithin m p)
    (internal : ∀ m p, showsDefect m p → fromWithin m p → develops m p)
    (advance : ∀ m p, develops m p → deficient p → suppliesWhatLacks m p)
    (against : ∀ m p, showsDefect m p → negative m p)
    (further : ∀ m p, develops m p → suppliesWhatLacks m p → positive m p)
    {m : M} {p : P} (beginning : principleOnly p) (challenge : thoroughRefutation m p) :
    negative m p ∧ positive m p := by
  obtain ⟨shown,progress,added⟩ := refutationFromThePrincipleItself P M principleOnly deficient
    thoroughRefutation showsDefect fromWithin develops suppliesWhatLacks first refute internal
    advance m p beginning challenge
  exact ⟨against m p shown,further m p progress added⟩

-- @762 若作图的用处要在证明中回头才看得出，定理的概念又没有给出须这样作图的理由，那么作图虽能达到证明目的，所见的合目的性仍是外在的。|序言第 44 段特意说「事后」。末项前提按这一段把只在事后显出的合目的性叫作外在的合目的性。
theorem theFitnessSeenAfterwards {T C F : Type}
    (usedFor splits restoredAtEnd followsFromConcept aptInProof : C → T → Prop)
    (otherFigure : F → T → Prop) (assignsPiecesTo : C → F → Prop)
    (seenAfterwards externallyPurposive : C → T → Prop)
    (divides : ∀ c t, usedFor c t → splits c t ∧ restoredAtEnd c t)
    (transfers : ∀ c t, splits c t → ∃ f, otherFigure f t ∧ assignsPiecesTo c f)
    (prescribed : ∀ c t, usedFor c t → ¬followsFromConcept c t ∧ aptInProof c t)
    (late : ∀ c t, usedFor c t → aptInProof c t → seenAfterwards c t)
    (external : ∀ c t, ¬followsFromConcept c t → seenAfterwards c t → externallyPurposive c t)
    {c : C} {t : T} (used : usedFor c t) :
    (∃ f, otherFigure f t ∧ assignsPiecesTo c f) ∧ restoredAtEnd c t ∧
      aptInProof c t ∧ externallyPurposive c t := by
  obtain ⟨others,restored,outside,apt⟩ := theTriangleInTheConstruction T C F usedFor splits
    restoredAtEnd followsFromConcept aptInProof otherFigure assignsPiecesTo divides transfers
    prescribed c t used
  exact ⟨others,restored,apt,external c t outside (late c t used apt)⟩

-- @801 若把相反的规定重新分给各自独立的两个世界，其中一边又成为知觉的世界，另一边也依感性世界的样子被表象出来，知性便退回到先前的位置。|第 159 段先陈述这种表面读法的后果，才在同一磁体上指出它的两极。这里的感性表象只说设想内在世界的方式。
theorem theSecondWorldAsRepresented {W : Type}
    (separate : W → W → Prop)
    (perceived imaginedAsSensible shownToSense : W → Prop)
    (returnsToPerception : W → W → Prop)
    (first : ∀ a b, separate a b → perceived a)
    (second : ∀ a b, separate a b → imaginedAsSensible b ∧ ¬shownToSense b)
    (regression : ∀ a b, perceived a → imaginedAsSensible b → returnsToPerception a b)
    {a b : W} (split : separate a b) :
    perceived a ∧ imaginedAsSensible b ∧ ¬shownToSense b ∧ returnsToPerception a b := by
  obtain ⟨imagined,unseen⟩ := second a b split
  have original := first a b split
  exact ⟨original,imagined,unseen,regression a b original imagined⟩

open SelfConsciousness

-- @809 若生命在维持个体时消解其赖以自立的对立，又在分化中形成个体，而返回的统一把经历了消解的形态保存为已扬弃的环节，最初直接的统一还没有这种保存，那么两种统一的规定有别。|第 172 段称返回的统一为反思的统一。区别在于它把经历过的环节保存在自身中。这里的相异指两个阶段，黑格尔把经历这些阶段的生命写作同一个整体。
theorem reflectedUnity {P F U : Type}
    (maintains consumesOther dissolves takesShape : P → F → Prop)
    (divides : P → Prop) (p : P)
    (initial result : U) (asSublated : U → F → Prop)
    (existsForm : ∃ f, maintains p f)
    (use : ∀ f, maintains p f → consumesOther p f)
    (dissolve : ∀ f, consumesOther p f → dissolves p f)
    (divide : ∀ f, dissolves p f → divides p)
    (form : ∀ q, divides q → ∃ g, takesShape q g)
    (retained : ∀ f g, maintains p f → dissolves p f → takesShape p g →
      asSublated result f)
    (immediate : ∀ f, ¬ asSublated initial f) :
    (∃ f, maintains p f ∧ asSublated result f) ∧ initial ≠ result := by
  obtain ⟨f,g,maintained,dissolved,formed⟩ :=
    lifeArticulatesItself P F maintains consumesOther dissolves takesShape divides p
      existsForm use dissolve divide form
  have kept := retained f g maintained dissolved formed
  exact ⟨⟨f,maintained,kept⟩,fun eq => immediate f (eq.symm ▸ kept)⟩

-- @814 甲对乙有所要求，乙对甲也有所要求。承认的运动在两方实现时，两项要求都由双方实行，双方也各自看见对方在做自己所做的事。|第 182 段反复说「每一方」。把两方所提的要求分别记下，既可落在同一项上，也可各有所指。这里只涉及这场行动中的相互看见。
theorem eachSeesTheOther {A D : Type}
    (enacted : A → A → Prop) (asks sees : A → A → D → Prop) (does : A → D → Prop)
    (own : ∀ x y d, enacted x y → asks x y d → does x d)
    (attends : ∀ x y d, enacted x y → does x d → sees x y d)
    (fact : ∀ x y d, sees x y d → does y d)
    {a b : A} (ab : enacted a b) (ba : enacted b a)
    {d e : D} (first : asks a b d) (second : asks b a e) :
    (does a d ∧ does b d ∧ sees a b d ∧ sees b a d) ∧
    (does b e ∧ does a e ∧ sees b a e ∧ sees a b e) := by
  have shared := actionAskedOfTheOther A D enacted asks sees does own attends fact
  obtain ⟨ad,bd,sawD⟩ := shared a b d ab first
  obtain ⟨be,ae,sawE⟩ := shared b a e ba second
  exact ⟨⟨ad,bd,sawD,attends b a d ba bd⟩,
    ⟨be,ae,sawE,attends a b e ab ae⟩⟩

-- @814 若独立的一方须自己对自己做另一方想在它身上做到的事，双方都独立，且各自都在对方身上实现了一项活动，那么双方也都亲自对自己实行了对方针对自己的那项活动。|第 182 段从对方也独立来解释同一件事既是这一方的行动又是对方的行动。把在对方身上实现同单向提出要求分开，后一项不在这里预先算作实现。
theorem whatEachDoesOnItself {A D : Type}
    (independent : A → Prop) (accomplishes : A → A → D → Prop)
    (ownAct : ∀ x y d, independent y → accomplishes x y d → accomplishes y y d)
    {a b : A} (ia : independent a) (ib : independent b)
    (ab : ∃ d, accomplishes a b d) (ba : ∃ e, accomplishes b a e) :
    (∃ d, accomplishes a b d ∧ accomplishes b b d) ∧
    (∃ e, accomplishes b a e ∧ accomplishes a a e) := by
  obtain ⟨d,first⟩ := ab
  obtain ⟨e,second⟩ := ba
  exact ⟨⟨d,first,ownAct a b d ib first⟩,⟨e,second,ownAct b a e ia second⟩⟩

/-- 在保持其他安排的两个给定情形里，拿去服役者的劳动，主人仍不劳动。 -/
def throughWork (enjoys : Bool → Prop) := enjoys true ∧ ¬enjoys false

-- @817 只看服役者加工而主人不加工时的享用，两种解释都符合记录。若拿掉服役者的加工，只有一种会失去主人享用这一结果。|真假下标改变有无加工，保留主人的不加工。原句的一次并存还没有给出这种依赖。
theorem workAsMiddle :
    ∃ worker lord f g : Bool → Prop, (∀ w, worker w ↔ w = true) ∧
      (∀ w, ¬lord w) ∧ (worker true ∧ ¬lord true ∧ f true ∧ g true) ∧
      throughWork f ∧ ¬ throughWork g :=
  ⟨fun w => w = true,fun _ => False,fun w => w = true,fun _ => True,
   fun _ => Iff.rfl,fun _ => id,⟨rfl,id,rfl,True.intro⟩,
   ⟨rfl,Bool.noConfusion⟩,fun h => h.2 True.intro⟩

-- @817 若主人享用须有已经加工的物，加工只能出于二者之一，而主人不加工，那么每次享用都以服役者加工为条件。两场合只在第一场有劳动且第一场有享用，便满足依赖检验。|“只有这两人能加工”显式排除了现成存货和第三人等解释。这里给必要条件，尚未证明加工总能带来享用。
theorem workedObject (serves lord formed enjoy : Bool → Prop)
    (use : ∀ w, enjoy w → formed w)
    (maker : ∀ w, formed w → serves w ∨ lord w)
    (rest : ∀ w, ¬lord w) (noWork : ¬serves false) (actual : enjoy true) :
    (∀ w, enjoy w → serves w) ∧ serves true ∧ throughWork enjoy := by
  have must := fun w h => (maker w (use w h)).resolve_right (rest w)
  exact ⟨must,must true actual,actual,fun h => noWork (must false h)⟩

-- @838 若虔敬中意识的对象作为所感受到的东西进入意识，却还未被它用概念把握，因而对它仍是异己的，而这个对象自在地正是它自身，那么就有同一对象，对它仍异己，对我们却是它自己。|第 217 段从对象未经概念把握说到它的异己性，第 218 段从纯粹心情返回自身说到自我感受。用两个关系分别记对它和对我们所呈现的东西。
theorem feelingOnReturn {A O : Type}
    (felt grasped alienFor selfForUs : A → O → Prop) (a : A)
    (devotion : ∃ o, felt a o ∧ ¬grasped a o)
    (foreign : ∀ o, felt a o → ¬grasped a o → alienFor a o)
    (reflection : ∀ o, felt a o → selfForUs a o) :
    ∃ o, felt a o ∧ alienFor a o ∧ selfForUs a o := by
  obtain ⟨o,feeling,noConcept⟩ := devotion
  exact ⟨o,feeling,foreign o feeling noConcept,reflection o feeling⟩

-- @855 原先的命令要求说真话，修订后只依发言时的所知所信。若所信可以有误，且在有误的这一次仍依其所信说出，那么确有合乎新措辞的发言没有说出真话。|第 424 段说如此一来，说出真理便听凭知识与确信的偶然性。这里把说错的可能情形列为前提，只对实际说出的那句话立论。
theorem speakingAccordingToConviction {U C : Type}
    (says believes : U → C → Prop) (trueOf : C → Prop)
    (conforms speaksTruly : U → Prop)
    (possible : ∃ u c, says u c ∧ believes u c ∧ ¬trueOf c)
    (qualification : ∀ u c, says u c → believes u c → conforms u)
    (truth : ∀ u c, speaksTruly u → says u c → trueOf c) :
    (∃ u, conforms u ∧ ¬speaksTruly u) ∧ ¬(∀ u, conforms u → speaksTruly u) := by
  obtain ⟨u,c,uttered,convinced,falsehood⟩ := possible
  have fits := qualification u c uttered convinced
  have misses : ¬ speaksTruly u := fun h => falsehood (truth u c h uttered)
  exact ⟨⟨u,fits,misses⟩,fun all => misses (all u fits)⟩

-- @855 若为了排除所知所信的偶然性，又要求先取得关于真理的知识，而这项要求承认说者尚不能直接说出真理，那么这次修订便同起初假定的直接能力相冲突。|第 424 段末从「应当知道」转到「还不会直接说出」。后一层是黑格尔对这次修订的解释，限于健全理性原先自认已经具有的能力。
theorem knowledgeAddedToTheCommand {A : Type}
    (revised mustAcquire immediate : A → Prop)
    (requiresKnowledge : ∀ a, revised a → mustAcquire a)
    (acknowledgesLack : ∀ a, mustAcquire a → ¬immediate a) :
    ∀ a, revised a → mustAcquire a ∧ ¬immediate a := by
  intro a h
  have knowledge := requiresKnowledge a h
  exact ⟨knowledge,acknowledgesLack a knowledge⟩

-- @857 若行动起初未见另一项法的效力，履行一方却因两项法的内在联系而侵犯并唤起另一方，这一唤起又让行动者认识到自己已经侵犯对方，那么行动前没有认出的法也能在行动做成以后显露。|第 469 段说受侵犯的力量在事情做成后才出现，接着举儿子没有认出被他杀死的人是父亲。第 470 段另说安提戈涅早已知道对面的禁令。
theorem theHiddenPowerAfterTheDeed {D L : Type}
    (united : L → L → Prop) (executesAgainst : D → L → L → Prop)
    (fulfils injures rouses knownBefore knownAfter : D → L → Prop)
    (d : D) (l m : L) (bond : united l m)
    (act : executesAgainst d l m)
    (effect : ∀ x a b, executesAgainst x a b → fulfils x a ∧ injures x b)
    (rebound : ∀ x a b, united a b → fulfils x a → injures x b → rouses x b)
    (hidden : ¬knownBefore d m)
    (shows : ∀ x b, injures x b → rouses x b → knownAfter x b) :
    ¬knownBefore d m ∧ injures d m ∧ knownAfter d m := by
  obtain ⟨_,hurt,awake⟩ :=
    theOtherLawRousedByTheDeed D L united executesAgainst fulfils injures rouses d l m
      bond act effect rebound
  exact ⟨hidden,hurt,shows d m hurt awake⟩

-- @879 若有意识者须为自己的整个生活作准备，为整个生活作准备便须有持久的财物，而仅在需要时偶然分得供眼前使用的东西并未确保持久的财物，那么这种给予即使能满足眼前的需要，也没有达到为整个生活作准备的要求。|第 430 段先谈无主物遇有需要便归个别者立即使用，再说有意识者必须把自己的需要表象为普遍的。这一步引出持久安排及公有财物的分取。
theorem provisionForTheWholeOfLife {A : Type}
    (conscious presentUse durable adequate : A → Prop)
    (demand : ∀ a, conscious a → adequate a → durable a)
    (casual : ∀ a, presentUse a → ¬durable a)
    (instanceOf : ∃ a, conscious a ∧ presentUse a) :
    ∃ a, conscious a ∧ presentUse a ∧ ¬adequate a := by
  obtain ⟨a,awake,now⟩ := instanceOf
  exact ⟨a,awake,now,fun h => casual a now (demand a awake h)⟩

-- @933 设所寻的个别者曾经出现，已在时间中消逝，仍远在别处，而坟墓本身在眼下可以找到，那么坟墓同所寻的个别者有别。若这种现实不能让人长久占有，那么能见到坟墓也不等于可以保有它。|接读第 212 段与第 217 段。个别者的时间与空间规定沿用第 839 项。坟墓的可见与能否长久保有分开记。
theorem individualAndGrave {O T : Type}
    (sought : O → Prop) (appeared vanished remote presentHere presentNow : O → T → Prop)
    (before : T → T → Prop) (now : T) (actual lasting : O → Prop)
    (past : ∀ x, sought x → ∃ t, before t now ∧ appeared x t ∧ remote x t)
    (gone : ∀ x t, sought x → before t now → appeared x t → vanished x now)
    (persists : ∀ x t, sought x → before t now → remote x t → remote x now)
    (apart : ∀ x, presentHere x now → ¬remote x now)
    (current : ∀ x, presentNow x now → ¬vanished x now)
    {x grave : O} (looksFor : sought x) (found : presentHere grave now)
    (real : actual grave) (passing : ∀ g, actual g → ¬lasting g) :
    (∃ t, before t now ∧ appeared x t) ∧
    ¬presentNow x now ∧ grave ≠ x ∧ presentHere grave now ∧ ¬lasting grave := by
  obtain ⟨earlier,_,_,away,pastNow⟩ :=
    distanceOfTheSensibleIndividual O T sought appeared vanished remote presentHere presentNow before now
      past gone persists apart current x looksFor
  exact ⟨earlier,pastNow,fun eq => away (eq ▸ found),found,passing grave real⟩

/-- 固定一次工作所涉及的事项。若把恐惧读成触动整个存在，
单有这个全局条件仍没有保证每一处都经历服役和塑形。 -/
def transformed (shaken : Prop) (service forms : X → Prop) (x : X) : Prop :=
  shaken ∧ service x ∧ forms x

-- @820 在已经同时服役和塑形的范围，至少有一项真正做成时，每一项都达到三者结合的标准，恰好要求全局的震动。若只取局部成功，仍不能推出所有范围都已受这种训练。|把对全体存在的震动写作一个条件，服役和塑形随工作而变。三者相联的解释在这里仍按定义，另行证明的是实际发生和范围。
theorem discipline (shaken : Prop) (service forms : X → Prop)
    (made : ∃ x, service x ∧ forms x) :
    ((∀ x, service x → forms x → transformed shaken service forms x) ↔ shaken) ∧
    (∃ s f : Bool → Prop, transformed True s f true ∧ ¬transformed True s f false) := by
  obtain ⟨x,a,b⟩ := made
  exact ⟨⟨fun h => (h _ a b).1,fun h _ c d => ⟨h,c,d⟩⟩,
    fun _ => True,fun i => i = true,⟨True.intro,True.intro,rfl⟩,
    fun h => Bool.noConfusion h.2.2⟩

-- @819 若劳动者通过否定给物以持久的形式，能在这形式中认出自己，并且每次赋形也取消原先同他相对的形状，那么能就同一件物说出留下的是何种形式、从中认出谁的活动、取消的又是哪一个形状。|第 195 段通过物对劳动者的独立性说明形式的持存。第 196 段把认出自己的活动同取消对立的形状连起来。两处都以正在加工的这件物为准。
theorem formAndRemoval {A O F : Type} (a : A)
    (works negates stands : A → O → Prop) (gives : A → O → F → Prop)
    (lasts : O → F → Prop) (recognizes removes : A → O → F → Prop)
    (opposed : O → F → Prop) (labour : ∃ o, works a o)
    (relation : ∀ o, works a o → negates a o ∧ stands a o)
    (shapes : ∀ o, negates a o → stands a o → ∃ f, gives a o f)
    (endures : ∀ o f, stands a o → gives a o f → lasts o f)
    (own : ∀ o f, gives a o f → lasts o f → recognizes a o f)
    (removal : ∀ o f, gives a o f → ∃ g, opposed o g ∧ removes a o g) :
    ∃ o f g, works a o ∧ gives a o f ∧ lasts o f ∧ recognizes a o f ∧
      opposed o g ∧ removes a o g := by
  obtain ⟨o,f,worked,_,_,form,remains⟩ :=
    labourHoldsBackDisappearance A O F works negates stands gives lasts a
      labour relation shapes endures
  obtain ⟨g,against,cancelled⟩ := removal o f form
  exact ⟨o,f,g,worked,form,remains,own o f form remains,against,cancelled⟩

end Recheck.PhG
