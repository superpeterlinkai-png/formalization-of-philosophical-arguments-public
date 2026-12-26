/- 康德三种主体活动的形式化检验 · Lean 4.8.0 · 只需 Init
   第 1 部分沿用 A1–G8 与 Q01–Q21。m 是一个情境，s 为指定主体。
   Γ 中各前提均为参数。P0/A4 的情境范围由使用者明示。
   每个域可有许多个体。范畴与判断机能不再只是两个原子命题。
   下半部检验研究者另拟的保持条件。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace KantActivity
structure Sorts where
  Subject : Type
  Content : Type
  Fn : Type
  Cat : Type
  Conditioned : Type
  Action : Type
  Situation : Type
  Inquiry : Type
  Taste : Type
  Organism : Type
  End : Type
  Form : Type
  Principle : Type
  Work : Type

structure Model (D : Sorts) where
  adequateCause : D.Subject → Prop
  appearance : D.Subject → D.Content → Prop
  apperception : D.Subject → D.Content → Prop
  apprehend : D.Subject → D.Content → Prop
  autonomy : D.Subject → Prop
  blocksBarrier : D.Subject → D.Action → Prop
  category : D.Subject → D.Content → D.Cat → Prop
  causal : D.Subject → D.Content → Prop
  change : D.Subject → D.Content → Prop
  claimAssent : D.Subject → D.Taste → Prop
  coexist : D.Subject → D.Action → Prop
  cognition : D.Subject → D.Content → Prop
  commonPowers : D.Subject → Prop
  communicate : D.Subject → Prop
  conditioned : D.Subject → D.Conditioned → Prop
  continueSearch : D.Subject → D.Conditioned → Prop
  determinable : D.Subject → Prop
  determinate : D.Subject → D.Content → Prop
  distinctPlace : D.Subject → D.Content → Prop
  divineDuties : D.Subject → Prop
  enduringReference : D.Subject → D.Content → Prop
  enterCivil : D.Subject → D.Situation → Prop
  expObj : D.Subject → D.Content → Prop
  fact : D.Subject → Prop
  feasible : D.Subject → Prop
  fineArt : D.Subject → D.Work → Prop
  finiteEnds : D.Subject → Prop
  formAlone : D.Subject → Prop
  freedom : D.Subject → Prop
  genius : D.Subject → D.Work → Prop
  givenObj : D.Subject → D.Content → Prop
  godPostulate : D.Subject → Prop
  holiness : D.Subject → Prop
  humanST : D.Subject → D.Form → Prop
  immortality : D.Subject → Prop
  independent : D.Subject → Prop
  judgmentFn : D.Subject → D.Content → D.Fn → Prop
  lawful : D.Subject → Prop
  -- KU AA 5:195–196. A final end prescribed by freedom, to be realized in nature.
  finalAim : D.Subject → D.End → Prop
  naturalEnd : D.Subject → D.Organism → Prop
  needFit : D.Subject → D.End → Prop
  neededForSynthesis : D.Subject → D.Principle → Prop
  needsRule : D.Subject → D.Work → Prop
  noMatter : D.Subject → Prop
  noRecipe : D.Subject → D.Work → Prop
  noTransfer : D.Subject → D.Form → Prop
  objectCondition : D.Subject → D.Principle → Prop
  objectiveEnd : D.Subject → D.Subject → Prop
  oneInt : D.Subject → D.Content → Prop
  onlyOurForm : D.Subject → D.Form → Prop
  organized : D.Subject → D.Organism → Prop
  outer : D.Subject → D.Content → Prop
  presuppose : D.Subject → D.Inquiry → Prop
  progress : D.Subject → Prop
  promote : D.Subject → Prop
  proportion : D.Subject → Prop
  purePower : D.Subject → Prop
  pureTaste : D.Subject → D.Taste → Prop
  rationalOther : D.Subject → D.Subject → Prop
  realize : D.Subject → D.End → Prop
  reciprocal : D.Subject → D.Organism → Prop
  empiricalSeries : D.Subject → D.Conditioned → Prop
  guidingThread : D.Subject → D.Inquiry → Prop
  -- AA 5:179 distinguishes reflection in general from the inquiry at 5:180, 185.
  particularLaws : D.Subject → D.Inquiry → Prop
  -- The inquiry addresses the natural conditions for realizing this end (5:196.1–11).
  concernsRealization : D.Subject → D.Inquiry → D.End → Prop
  -- The application to this case can go wrong even if the common conditions hold (5:290–291).
  correctSubsumption : D.Subject → D.Taste → Prop
  reflect : D.Subject → D.Inquiry → Prop
  resistWrong : D.Subject → D.Action → Prop
  respectEnd : D.Subject → D.Subject → Prop
  rightful : D.Subject → D.Action → Prop
  ruleSuccession : D.Subject → D.Content → Prop
  sameGround : D.Subject → D.Subject → Prop
  seekOrder : D.Subject → D.Inquiry → Prop
  seekTotal : D.Subject → D.Conditioned → Prop
  spatial : D.Subject → D.Content → Prop
  substance : D.Subject → D.Content → Prop
  temporal : D.Subject → D.Content → Prop
  thought : D.Subject → D.Content → Prop
  transition : D.Subject → D.Inquiry → D.End → Prop
  unavoidablePrivate : D.Subject → D.Situation → Prop
  universalTest : D.Subject → Prop
  unsettled : D.Subject → D.Situation → Prop
  validApriori : D.Subject → D.Principle → Prop
  wholeDepends : D.Subject → D.Organism → Prop

variable {D : Sorts}

def Model.lawReflection (m : Model D) (s : D.Subject) (l : D.Inquiry) : Prop :=
  m.reflect s l ∧ m.particularLaws s l

-- “在指定情境中”与“在每个准许情境中”分开。
def Box {W : Type} (ok : W → Prop) (P : W → Prop) := ∀ w, ok w → P w
def Dia {W : Type} (ok : W → Prop) (P : W → Prop) := ∃ w, ok w ∧ P w
theorem localToBox {W : Type} {ok P Q : W → Prop}
    (h : ∀ w, P w → Q w) (p : Box ok P) : Box ok Q :=
  fun w hw => h w (p w hw)
namespace Rebuild
variable (m : Model D) (s : D.Subject) (k : D.Fn → D.Cat)

-- 认识事物需要对象能被给予，并能通过概念思维。  A50–51/B74–76
def A1 : Prop := ∀ (x : D.Content), m.cognition s x → m.givenObj s x ∧ m.thought s x

-- 杂多作为一个直观具有统一，须服从统觉的本源综合统一。  B136–137、B143
def A2 : Prop := ∀ (x : D.Content), m.oneInt s x → m.apperception s x

-- 理性面对有条件者，要求条件的完整系列。  A307/B364、AA 5:107
def A3 : Prop := ∀ (b : D.Conditioned), (m.conditioned s b ∧ m.empiricalSeries s b) → m.seekTotal s b

-- 直接接受纯粹理性能独立规定意志，略去认识根据。  AA 5:31 推论
def A4 : Prop := m.purePower s

-- AA 5:185.14–22。探究需要线索。放弃秩序的预设，就失去组织经验的线索。
def A5 : Prop :=
  (∀ l, m.lawReflection s l → m.guidingThread s l) ∧
  (∀ l, ¬ m.presuppose s l → ¬ m.guidingThread s l)

-- 对人而言，实在事物的给予须有可能的经验性直观。  B146–148
def T1 : Prop := ∀ (x : D.Content), m.givenObj s x → m.expObj s x

-- 经验对象就其被给予的方式而言是显象。  A42/B59、B146–148
def T2 : Prop := ∀ (x : D.Content), m.expObj s x → m.appearance s x

-- 内感官形式也间接制约外部显象。  A34/B50–51
def T3 : Prop := ∀ (x : D.Content), m.appearance s x → m.temporal s x

-- 外部显象须能表象为彼此外在。  A23/B38
def T4 : Prop := ∀ (x : D.Content), m.outer s x → m.appearance s x ∧ m.distinctPlace s x

-- 表象彼此外在须已依空间形式。  A23–25/B38–41
def T5 : Prop := ∀ (x : D.Content), m.distinctPlace s x → m.spatial s x

-- 经验对象的知觉要求把握综合。  B159–160
def D1 : Prop := ∀ (x : D.Content), m.expObj s x → m.apprehend s x

-- 把握综合须符合空间或时间作为形式直观的统一。  B160–161 及注
def D2 : Prop := ∀ (x : D.Content), m.apprehend s x → m.oneInt s x

-- 把杂多带入统觉的知性活动运用判断的逻辑机能。  B141–143
def D3 : Prop := ∀ (x : D.Content), m.apperception s x → (∃ f, m.judgmentFn s x f)

-- 判断机能就其规定直观杂多的综合而言对应范畴。  A79/B104–105、B143
def D4 : Prop := ∀ (x : D.Content) (f : D.Fn), m.judgmentFn s x f → m.category s x (k f)

-- 作为经验对象的变化要求确定对象两状态的先后。  B233–237
def C1 : Prop := ∀ (x : D.Content), m.change s x → m.expObj s x ∧ m.determinate s x

-- 对象先后在时间中确定，要求后态依先行条件按规则接续。  A189–195/B234–240
def C2 : Prop := ∀ (x : D.Content), m.determinate s x → m.temporal s x → m.ruleSuccession s x

-- 将按规则的接续解释为因果范畴的时间规定。  A144/B183、B234
def C3 : Prop := ∀ (x : D.Content), m.ruleSuccession s x → (∃ c, m.category s x c) → m.causal s x

-- 条件总体的要求指导继续回溯，不能把任一经验项当作绝对终点。  A508–509/B536–537
def R1 : Prop := ∀ (b : D.Conditioned), m.seekTotal s b → m.continueSearch s b

-- 人意识到自己受无条件的道德法则约束。  AA 5:29–31
def P0 : Prop := m.fact s

-- 法则意识显明纯粹的立法形式本身能规定意志。  AA 5:30–31、47
def P1 : Prop := m.fact s → m.purePower s

-- 仅凭立法形式规定意志须独立于感性因果性。P2 包含这一步解释。  AA 5:28–29
def P2 : Prop := m.purePower s → m.freedom s

-- 自由意志仍是有法则的因果性，其规定不来自他律。  AA 4:446
def F1 : Prop := m.freedom s → m.lawful s ∧ m.independent s

-- 有法则而非他律的意志只能自律。  AA 4:446–447
def F2 : Prop := m.lawful s → m.independent s → m.autonomy s

-- 自由意志不以经验质料为规定根据，仍须能受法则规定。  AA 5:29、34
def F3 : Prop := m.freedom s → m.noMatter s ∧ m.determinable s

-- 穷尽质料与形式两种根据后，只余立法形式。  AA 5:27、29
def F4 : Prop := m.noMatter s → m.determinable s → m.formAlone s

-- 纯粹立法形式规定意志，构成积极的自我立法。  AA 5:33
def F5 : Prop := m.formAlone s → m.autonomy s

-- 自我立法要求意志的准则能够同时作为普遍立法原则。  AA 4:440、447、5:30
def P3 : Prop := m.autonomy s → m.universalTest s

-- 每个理性存在者出于同一理性根据把自身表象为目的。  AA 4:428–429 及注
def H1 : Prop := ∀ (y : D.Subject), (y = s ∨ m.rationalOther s y) → m.sameGround s y

-- 从同一理性根据与普遍立法要求过渡到客观目的。  AA 4:429
def H2 : Prop := ∀ (y : D.Subject), m.sameGround s y → m.universalTest s → m.objectiveEnd s y

-- 客观目的约束对人的使用，不得仅当手段。  AA 4:429–430
def H3 : Prop := ∀ (y : D.Subject), m.objectiveEnd s y → m.respectEnd s y

-- 针对不法妨碍的适当反制是对自由障碍的阻碍。  AA 6:231
def L1 : Prop := ∀ (a : D.Action), m.resistWrong s a → m.blocksBarrier s a

-- 阻碍这一障碍与普遍法则下外在自由的共存相容。  AA 6:231
def L2 : Prop := ∀ (a : D.Action), m.blocksBarrier s a → m.coexist s a

-- 能与每个人的外在自由依法共存的行动合乎法权。  AA 6:230
def L3 : Prop := ∀ (a : D.Action), m.coexist s a → m.rightful s a

-- 不可避免地共处而未入公共法权状态，单方判断不能作公共裁决。  AA 6:312
def L4 : Prop := ∀ (v : D.Situation), m.unavoidablePrivate s v → m.unsettled s v

-- 这种法权不确定要求进入公共司法状态。  AA 6:312
def L5 : Prop := ∀ (v : D.Situation), m.unsettled s v → m.enterCivil s v

-- 道德法则用于必须为行动设目的的人，要求促进最高善。  AA 6:4–6 注、5:108
def G1 : Prop := m.finiteEnds s → m.universalTest s → m.promote s

-- 促进最高善的义务要求实践地预设最高善可能。  AA 5:114、119、125
def G2 : Prop := m.promote s → m.feasible s

-- 这一可能性包含意志与法则的完全一致及与德性相称的幸福。  AA 5:110、122、124
def G3 : Prop := m.feasible s → m.holiness s ∧ m.proportion s

-- 有限者须把完全相合设想为无尽的道德进展。  AA 5:122–123
def G4 : Prop := m.holiness s → m.progress s

-- 无尽进展要求预设同一理性人格持续存在。  AA 5:122
def G5 : Prop := m.progress s → m.immortality s

-- 实现德福相称须设想能协调自然和道德的充分原因。  AA 5:124–125
def G6 : Prop := m.proportion s → m.adequateCause s

-- 这一原因须能以知性与意志规定自然，故实践地悬设上帝。  AA 5:125–126
def G7 : Prop := m.adequateCause s → m.godPostulate s

-- 由特殊经验规律寻找较高规律，须把自然当作可系统整理。  AA 5:179–180、185
def J1 : Prop := ∀ (l : D.Inquiry), m.lawReflection s l → m.seekOrder s l

-- 这种寻找要求反思时预设特殊规律适于人的认识能力。  AA 5:181、185–186
def J2 : Prop := ∀ (l : D.Inquiry), m.seekOrder s l → m.presuppose s l

-- 一般认识的可传达性要求认识能力有共同的主观条件。  AA 5:238–239、290 注
def J3 : Prop := m.communicate s → m.commonPowers s

-- 在共同主观条件下，若属纯粹鉴赏判断且此例涵摄正确，便有资格要求普遍赞同。  AA 5:290–291
def J4 : Prop := ∀ (t : D.Taste), m.commonPowers s → m.pureTaste s t → m.correctSubsumption s t → m.claimAssent s t

-- 各部分的存在和形式有赖于它们同整体的关系，各部分又在形式与结合上彼此产生。  AA 5:373–376
def J5 : Prop := ∀ (o : D.Organism), m.organized s o → m.wholeDepends s o ∧ m.reciprocal s o

-- 具有这两种依赖的自然产物须按自然目的来反思。  AA 5:373–376
def J6 : Prop := ∀ (o : D.Organism), m.wholeDepends s o → m.reciprocal s o → m.naturalEnd s o

-- 自由法则要求人努力在感性世界实现终极目的。  AA 5:175–176、195–196、450
def M1 : Prop := ∀ (e : D.End), m.finalAim s e → m.universalTest s → m.realize s e

-- 因而必须能够把自然想成容许这一目的实现。  AA 5:176、195–196
def M2 : Prop := ∀ (e : D.End), m.realize s e → m.needFit s e

-- 就终极目的在自然中实现的条件而言，合目的性使思维方式的过渡成为可能。  AA 5:196–197
def M3 : Prop := ∀ (e : D.End) (l : D.Inquiry), m.concernsRealization s l e → m.needFit s e → m.presuppose s l → m.transition s l e

-- 人类的时空直观被解释为我们感性特有的形式。  A26–28/B42–44、A32–36/B49–53
def I1 : Prop := ∀ (z : D.Form), m.humanST s z → m.onlyOurForm s z

-- 不能把这一形式作为先天规定归给抽离人类感性条件的物。  A26–28/B42–44、A32–36/B49–53
def I2 : Prop := ∀ (z : D.Form), m.onlyOurForm s z → m.noTransfer s z

-- 经验统一的必要形式条件也制约可能经验的对象。  A158/B197
def S1 : Prop := ∀ (p : D.Principle), m.neededForSynthesis s p → m.objectCondition s p

-- 作为经验对象的一般形式条件，该原则对这一范围有先天客观效力。  A158/B197
def S2 : Prop := ∀ (p : D.Principle), m.objectCondition s p → m.validApriori s p

-- 时间本身不被知觉，时间关系的客观规定须依赖显象中持存者。  A182/B224–225
def B1 : Prop := ∀ (x : D.Content), m.determinate s x → m.temporal s x → m.enduringReference s x

-- 持存的实在基底在范畴下被思为实体。  A182–184/B224–227
def B2 : Prop := ∀ (x : D.Content), m.enduringReference s x → (∃ c, m.category s x c) → m.substance s x

-- 美的艺术既须规则，又无法用确定概念给出保证美的制作规程。  AA 5:307
def K1 : Prop := ∀ (h : D.Work), m.fineArt s h → m.needsRule s h ∧ m.noRecipe s h

-- 在这种艺术生产中，须由主体的自然禀赋给出规则。  AA 5:307–308
def K2 : Prop := ∀ (h : D.Work), m.fineArt s h → m.needsRule s h → m.noRecipe s h → m.genius s h

-- 在道德立法者的实践信念下，将本已成立的义务理解为神的命令。  AA 5:129、6:153
def G8 : Prop := m.godPostulate s → m.universalTest s → m.divineDuties s

-- 事物的理论认识受可能经验与时间形式限制  
def Q01 : Prop := ∀ (x : D.Content), m.cognition s x → m.thought s x ∧ m.expObj s x ∧ m.temporal s x

-- 外部显象有时间与空间形式  
def Q02 : Prop := ∀ (x : D.Content), m.outer s x → m.temporal s x ∧ m.spatial s x

-- 经验对象的综合受范畴规定（弱式）  
def Q03 : Prop := ∀ (x : D.Content), m.expObj s x → (∃ c, m.category s x c)

-- 经验中的客观变化服从因果律  
def Q04 : Prop := ∀ (x : D.Content), m.change s x → m.causal s x

-- 对显象之条件的持续追问  
def Q05 : Prop := ∀ (b : D.Conditioned), (m.conditioned s b ∧ m.empiricalSeries s b) → m.continueSearch s b

-- 实践上肯定自由  
def Q06 : Prop := m.freedom s

-- 自律与普遍立法检验  
def Q07 : Prop := m.autonomy s ∧ m.universalTest s

-- 对自己和他人都须同时作为目的来对待  
def Q08 : Prop := ∀ (y : D.Subject), (y = s ∨ m.rationalOther s y) → m.respectEnd s y

-- 对不法妨碍的适当反制合乎法权  
def Q09 : Prop := ∀ (a : D.Action), m.resistWrong s a → m.rightful s a

-- 不可避免的共处要求进入公共法权状态  
def Q10 : Prop := ∀ (v : D.Situation), m.unavoidablePrivate s v → m.enterCivil s v

-- 促进最高善的义务  
def Q11 : Prop := m.finiteEnds s → m.promote s

-- 不朽与上帝的两项实践悬设  
def Q12 : Prop := m.finiteEnds s → m.immortality s ∧ m.godPostulate s

-- 考察自然的特殊经验规律时，反思判断力预设其形式合目的性  
def Q13 : Prop := ∀ (l : D.Inquiry), m.lawReflection s l → m.presuppose s l

-- 纯鉴赏要求普遍赞同的资格  
def Q14 : Prop := ∀ (t : D.Taste), m.pureTaste s t → m.correctSubsumption s t → m.communicate s → m.claimAssent s t

-- 自然目的的反思性判断  
def Q15 : Prop := ∀ (o : D.Organism), m.organized s o → m.naturalEnd s o

-- 判断力使从自然概念的领域到自由概念的领域的过渡成为可能  
def Q16 : Prop := ∀ (l : D.Inquiry) (e : D.End), m.lawReflection s l → m.finalAim s e → m.concernsRealization s l e → m.transition s l e

-- 先验唯心论的限界读法  
def Q17 : Prop := ∀ (z : D.Form), m.humanST s z → m.noTransfer s z

-- 经验统一的必要形式条件具有先天客观效力  
def Q18 : Prop := ∀ (p : D.Principle), m.neededForSynthesis s p → m.validApriori s p

-- 变化中的实体持存（不含量守恒）  
def Q19 : Prop := ∀ (x : D.Content), m.change s x → m.substance s x

-- 美的艺术对天才的要求  
def Q20 : Prop := ∀ (h : D.Work), m.fineArt s h → m.genius s h

-- 在道德宗教中把义务理解为神的命令  
def Q21 : Prop := m.finiteEnds s → m.divineDuties s

theorem proveQ01
    (hA1 : A1 m s)
    (hT1 : T1 m s)
    (hT2 : T2 m s)
    (hT3 : T3 m s)
    : Q01 m s := by
  intro x pcognition
  obtain ⟨pgivenObj, pthought⟩ := hA1 x pcognition
  have pexpObj := hT1 x pgivenObj
  have pappearance := hT2 x pexpObj
  have ptemporal := hT3 x pappearance
  exact ⟨pthought, ⟨pexpObj, ptemporal⟩⟩

theorem proveQ02
    (hT4 : T4 m s)
    (hT5 : T5 m s)
    (hT3 : T3 m s)
    : Q02 m s := by
  intro x pouter
  obtain ⟨pappearance, pdistinctPlace⟩ := hT4 x pouter
  have pspatial := hT5 x pdistinctPlace
  have ptemporal := hT3 x pappearance
  exact ⟨ptemporal, pspatial⟩

theorem proveQ03
    (hD1 : D1 m s)
    (hD2 : D2 m s)
    (hA2 : A2 m s)
    (hD3 : D3 m s)
    (hD4 : D4 m s k)
    : Q03 m s := by
  intro x pexpObj
  have papprehend := hD1 x pexpObj
  have poneInt := hD2 x papprehend
  have papperception := hA2 x poneInt
  have pjudgmentFn := hD3 x papperception
  obtain ⟨f, hf⟩ := pjudgmentFn
  have pcategory : ∃ c, m.category s x c := ⟨k f, hD4 x f hf⟩
  exact pcategory

theorem proveQ04
    (hC1 : C1 m s)
    (hT2 : T2 m s)
    (hT3 : T3 m s)
    (hD1 : D1 m s)
    (hD2 : D2 m s)
    (hC2 : C2 m s)
    (hA2 : A2 m s)
    (hD3 : D3 m s)
    (hD4 : D4 m s k)
    (hC3 : C3 m s)
    : Q04 m s := by
  intro x pchange
  obtain ⟨pexpObj, pdeterminate⟩ := hC1 x pchange
  have pappearance := hT2 x pexpObj
  have ptemporal := hT3 x pappearance
  have papprehend := hD1 x pexpObj
  have poneInt := hD2 x papprehend
  have pruleSuccession := hC2 x pdeterminate ptemporal
  have papperception := hA2 x poneInt
  have pjudgmentFn := hD3 x papperception
  obtain ⟨f, hf⟩ := pjudgmentFn
  have pcategory : ∃ c, m.category s x c := ⟨k f, hD4 x f hf⟩
  have pcausal := hC3 x pruleSuccession pcategory
  exact pcausal

theorem proveQ05
    (hA3 : A3 m s)
    (hR1 : R1 m s)
    : Q05 m s := by
  intro b pconditioned
  have pseekTotal := hA3 b pconditioned
  have pcontinueSearch := hR1 b pseekTotal
  exact pcontinueSearch

theorem proveQ06
    (hP0 : P0 m s)
    (hP1 : P1 m s)
    (hP2 : P2 m s)
    : Q06 m s := by
  have pfact := hP0
  have ppurePower := hP1 pfact
  have pfreedom := hP2 ppurePower
  exact pfreedom

theorem proveQ06_2
    (hA4 : A4 m s)
    (hP2 : P2 m s)
    : Q06 m s := by
  have ppurePower := hA4
  have pfreedom := hP2 ppurePower
  exact pfreedom

theorem proveQ07
    (hP0 : P0 m s)
    (hP1 : P1 m s)
    (hP2 : P2 m s)
    (hF1 : F1 m s)
    (hF2 : F2 m s)
    (hP3 : P3 m s)
    : Q07 m s := by
  have pfact := hP0
  have ppurePower := hP1 pfact
  have pfreedom := hP2 ppurePower
  obtain ⟨plawful, pindependent⟩ := hF1 pfreedom
  have pautonomy := hF2 plawful pindependent
  have puniversalTest := hP3 pautonomy
  exact ⟨pautonomy, puniversalTest⟩

theorem proveQ07_2
    (hP0 : P0 m s)
    (hP1 : P1 m s)
    (hP2 : P2 m s)
    (hF3 : F3 m s)
    (hF4 : F4 m s)
    (hF5 : F5 m s)
    (hP3 : P3 m s)
    : Q07 m s := by
  have pfact := hP0
  have ppurePower := hP1 pfact
  have pfreedom := hP2 ppurePower
  obtain ⟨pnoMatter, pdeterminable⟩ := hF3 pfreedom
  have pformAlone := hF4 pnoMatter pdeterminable
  have pautonomy := hF5 pformAlone
  have puniversalTest := hP3 pautonomy
  exact ⟨pautonomy, puniversalTest⟩

theorem proveQ07_3
    (hA4 : A4 m s)
    (hP2 : P2 m s)
    (hF1 : F1 m s)
    (hF2 : F2 m s)
    (hP3 : P3 m s)
    : Q07 m s := by
  have ppurePower := hA4
  have pfreedom := hP2 ppurePower
  obtain ⟨plawful, pindependent⟩ := hF1 pfreedom
  have pautonomy := hF2 plawful pindependent
  have puniversalTest := hP3 pautonomy
  exact ⟨pautonomy, puniversalTest⟩

theorem proveQ07_4
    (hA4 : A4 m s)
    (hP2 : P2 m s)
    (hF3 : F3 m s)
    (hF4 : F4 m s)
    (hF5 : F5 m s)
    (hP3 : P3 m s)
    : Q07 m s := by
  have ppurePower := hA4
  have pfreedom := hP2 ppurePower
  obtain ⟨pnoMatter, pdeterminable⟩ := hF3 pfreedom
  have pformAlone := hF4 pnoMatter pdeterminable
  have pautonomy := hF5 pformAlone
  have puniversalTest := hP3 pautonomy
  exact ⟨pautonomy, puniversalTest⟩

theorem proveQ08
    (hP0 : P0 m s)
    (hP1 : P1 m s)
    (hP2 : P2 m s)
    (hF1 : F1 m s)
    (hF2 : F2 m s)
    (hP3 : P3 m s)
    (hH1 : H1 m s)
    (hH2 : H2 m s)
    (hH3 : H3 m s)
    : Q08 m s := by
  intro y prationalOther
  have pfact := hP0
  have ppurePower := hP1 pfact
  have pfreedom := hP2 ppurePower
  obtain ⟨plawful, pindependent⟩ := hF1 pfreedom
  have pautonomy := hF2 plawful pindependent
  have puniversalTest := hP3 pautonomy
  have psameGround := hH1 y prationalOther
  have pobjectiveEnd := hH2 y psameGround puniversalTest
  have prespectEnd := hH3 y pobjectiveEnd
  exact prespectEnd

theorem proveQ08_2
    (hP0 : P0 m s)
    (hP1 : P1 m s)
    (hP2 : P2 m s)
    (hF3 : F3 m s)
    (hF4 : F4 m s)
    (hF5 : F5 m s)
    (hP3 : P3 m s)
    (hH1 : H1 m s)
    (hH2 : H2 m s)
    (hH3 : H3 m s)
    : Q08 m s := by
  intro y prationalOther
  have pfact := hP0
  have ppurePower := hP1 pfact
  have pfreedom := hP2 ppurePower
  obtain ⟨pnoMatter, pdeterminable⟩ := hF3 pfreedom
  have pformAlone := hF4 pnoMatter pdeterminable
  have pautonomy := hF5 pformAlone
  have puniversalTest := hP3 pautonomy
  have psameGround := hH1 y prationalOther
  have pobjectiveEnd := hH2 y psameGround puniversalTest
  have prespectEnd := hH3 y pobjectiveEnd
  exact prespectEnd

theorem proveQ08_3
    (hA4 : A4 m s)
    (hP2 : P2 m s)
    (hF1 : F1 m s)
    (hF2 : F2 m s)
    (hP3 : P3 m s)
    (hH1 : H1 m s)
    (hH2 : H2 m s)
    (hH3 : H3 m s)
    : Q08 m s := by
  intro y prationalOther
  have ppurePower := hA4
  have pfreedom := hP2 ppurePower
  obtain ⟨plawful, pindependent⟩ := hF1 pfreedom
  have pautonomy := hF2 plawful pindependent
  have puniversalTest := hP3 pautonomy
  have psameGround := hH1 y prationalOther
  have pobjectiveEnd := hH2 y psameGround puniversalTest
  have prespectEnd := hH3 y pobjectiveEnd
  exact prespectEnd

theorem proveQ08_4
    (hA4 : A4 m s)
    (hP2 : P2 m s)
    (hF3 : F3 m s)
    (hF4 : F4 m s)
    (hF5 : F5 m s)
    (hP3 : P3 m s)
    (hH1 : H1 m s)
    (hH2 : H2 m s)
    (hH3 : H3 m s)
    : Q08 m s := by
  intro y prationalOther
  have ppurePower := hA4
  have pfreedom := hP2 ppurePower
  obtain ⟨pnoMatter, pdeterminable⟩ := hF3 pfreedom
  have pformAlone := hF4 pnoMatter pdeterminable
  have pautonomy := hF5 pformAlone
  have puniversalTest := hP3 pautonomy
  have psameGround := hH1 y prationalOther
  have pobjectiveEnd := hH2 y psameGround puniversalTest
  have prespectEnd := hH3 y pobjectiveEnd
  exact prespectEnd

theorem proveQ09
    (hL1 : L1 m s)
    (hL2 : L2 m s)
    (hL3 : L3 m s)
    : Q09 m s := by
  intro a presistWrong
  have pblocksBarrier := hL1 a presistWrong
  have pcoexist := hL2 a pblocksBarrier
  have prightful := hL3 a pcoexist
  exact prightful

theorem proveQ10
    (hL4 : L4 m s)
    (hL5 : L5 m s)
    : Q10 m s := by
  intro v punavoidablePrivate
  have punsettled := hL4 v punavoidablePrivate
  have penterCivil := hL5 v punsettled
  exact penterCivil

theorem proveQ11
    (hP0 : P0 m s)
    (hP1 : P1 m s)
    (hP2 : P2 m s)
    (hF1 : F1 m s)
    (hF2 : F2 m s)
    (hP3 : P3 m s)
    (hG1 : G1 m s)
    : Q11 m s := by
  intro pfiniteEnds
  have pfact := hP0
  have ppurePower := hP1 pfact
  have pfreedom := hP2 ppurePower
  obtain ⟨plawful, pindependent⟩ := hF1 pfreedom
  have pautonomy := hF2 plawful pindependent
  have puniversalTest := hP3 pautonomy
  have ppromote := hG1 pfiniteEnds puniversalTest
  exact ppromote

theorem proveQ11_2
    (hP0 : P0 m s)
    (hP1 : P1 m s)
    (hP2 : P2 m s)
    (hF3 : F3 m s)
    (hF4 : F4 m s)
    (hF5 : F5 m s)
    (hP3 : P3 m s)
    (hG1 : G1 m s)
    : Q11 m s := by
  intro pfiniteEnds
  have pfact := hP0
  have ppurePower := hP1 pfact
  have pfreedom := hP2 ppurePower
  obtain ⟨pnoMatter, pdeterminable⟩ := hF3 pfreedom
  have pformAlone := hF4 pnoMatter pdeterminable
  have pautonomy := hF5 pformAlone
  have puniversalTest := hP3 pautonomy
  have ppromote := hG1 pfiniteEnds puniversalTest
  exact ppromote

theorem proveQ11_3
    (hA4 : A4 m s)
    (hP2 : P2 m s)
    (hF1 : F1 m s)
    (hF2 : F2 m s)
    (hP3 : P3 m s)
    (hG1 : G1 m s)
    : Q11 m s := by
  intro pfiniteEnds
  have ppurePower := hA4
  have pfreedom := hP2 ppurePower
  obtain ⟨plawful, pindependent⟩ := hF1 pfreedom
  have pautonomy := hF2 plawful pindependent
  have puniversalTest := hP3 pautonomy
  have ppromote := hG1 pfiniteEnds puniversalTest
  exact ppromote

theorem proveQ11_4
    (hA4 : A4 m s)
    (hP2 : P2 m s)
    (hF3 : F3 m s)
    (hF4 : F4 m s)
    (hF5 : F5 m s)
    (hP3 : P3 m s)
    (hG1 : G1 m s)
    : Q11 m s := by
  intro pfiniteEnds
  have ppurePower := hA4
  have pfreedom := hP2 ppurePower
  obtain ⟨pnoMatter, pdeterminable⟩ := hF3 pfreedom
  have pformAlone := hF4 pnoMatter pdeterminable
  have pautonomy := hF5 pformAlone
  have puniversalTest := hP3 pautonomy
  have ppromote := hG1 pfiniteEnds puniversalTest
  exact ppromote

theorem proveQ12
    (hP0 : P0 m s)
    (hP1 : P1 m s)
    (hP2 : P2 m s)
    (hF1 : F1 m s)
    (hF2 : F2 m s)
    (hP3 : P3 m s)
    (hG1 : G1 m s)
    (hG2 : G2 m s)
    (hG3 : G3 m s)
    (hG4 : G4 m s)
    (hG5 : G5 m s)
    (hG6 : G6 m s)
    (hG7 : G7 m s)
    : Q12 m s := by
  intro pfiniteEnds
  have pfact := hP0
  have ppurePower := hP1 pfact
  have pfreedom := hP2 ppurePower
  obtain ⟨plawful, pindependent⟩ := hF1 pfreedom
  have pautonomy := hF2 plawful pindependent
  have puniversalTest := hP3 pautonomy
  have ppromote := hG1 pfiniteEnds puniversalTest
  have pfeasible := hG2 ppromote
  obtain ⟨pholiness, pproportion⟩ := hG3 pfeasible
  have pprogress := hG4 pholiness
  have pimmortality := hG5 pprogress
  have padequateCause := hG6 pproportion
  have pgodPostulate := hG7 padequateCause
  exact ⟨pimmortality, pgodPostulate⟩

theorem proveQ12_2
    (hP0 : P0 m s)
    (hP1 : P1 m s)
    (hP2 : P2 m s)
    (hF3 : F3 m s)
    (hF4 : F4 m s)
    (hF5 : F5 m s)
    (hP3 : P3 m s)
    (hG1 : G1 m s)
    (hG2 : G2 m s)
    (hG3 : G3 m s)
    (hG4 : G4 m s)
    (hG5 : G5 m s)
    (hG6 : G6 m s)
    (hG7 : G7 m s)
    : Q12 m s := by
  intro pfiniteEnds
  have pfact := hP0
  have ppurePower := hP1 pfact
  have pfreedom := hP2 ppurePower
  obtain ⟨pnoMatter, pdeterminable⟩ := hF3 pfreedom
  have pformAlone := hF4 pnoMatter pdeterminable
  have pautonomy := hF5 pformAlone
  have puniversalTest := hP3 pautonomy
  have ppromote := hG1 pfiniteEnds puniversalTest
  have pfeasible := hG2 ppromote
  obtain ⟨pholiness, pproportion⟩ := hG3 pfeasible
  have pprogress := hG4 pholiness
  have pimmortality := hG5 pprogress
  have padequateCause := hG6 pproportion
  have pgodPostulate := hG7 padequateCause
  exact ⟨pimmortality, pgodPostulate⟩

theorem proveQ12_3
    (hA4 : A4 m s)
    (hP2 : P2 m s)
    (hF1 : F1 m s)
    (hF2 : F2 m s)
    (hP3 : P3 m s)
    (hG1 : G1 m s)
    (hG2 : G2 m s)
    (hG3 : G3 m s)
    (hG4 : G4 m s)
    (hG5 : G5 m s)
    (hG6 : G6 m s)
    (hG7 : G7 m s)
    : Q12 m s := by
  intro pfiniteEnds
  have ppurePower := hA4
  have pfreedom := hP2 ppurePower
  obtain ⟨plawful, pindependent⟩ := hF1 pfreedom
  have pautonomy := hF2 plawful pindependent
  have puniversalTest := hP3 pautonomy
  have ppromote := hG1 pfiniteEnds puniversalTest
  have pfeasible := hG2 ppromote
  obtain ⟨pholiness, pproportion⟩ := hG3 pfeasible
  have pprogress := hG4 pholiness
  have pimmortality := hG5 pprogress
  have padequateCause := hG6 pproportion
  have pgodPostulate := hG7 padequateCause
  exact ⟨pimmortality, pgodPostulate⟩

theorem proveQ12_4
    (hA4 : A4 m s)
    (hP2 : P2 m s)
    (hF3 : F3 m s)
    (hF4 : F4 m s)
    (hF5 : F5 m s)
    (hP3 : P3 m s)
    (hG1 : G1 m s)
    (hG2 : G2 m s)
    (hG3 : G3 m s)
    (hG4 : G4 m s)
    (hG5 : G5 m s)
    (hG6 : G6 m s)
    (hG7 : G7 m s)
    : Q12 m s := by
  intro pfiniteEnds
  have ppurePower := hA4
  have pfreedom := hP2 ppurePower
  obtain ⟨pnoMatter, pdeterminable⟩ := hF3 pfreedom
  have pformAlone := hF4 pnoMatter pdeterminable
  have pautonomy := hF5 pformAlone
  have puniversalTest := hP3 pautonomy
  have ppromote := hG1 pfiniteEnds puniversalTest
  have pfeasible := hG2 ppromote
  obtain ⟨pholiness, pproportion⟩ := hG3 pfeasible
  have pprogress := hG4 pholiness
  have pimmortality := hG5 pprogress
  have padequateCause := hG6 pproportion
  have pgodPostulate := hG7 padequateCause
  exact ⟨pimmortality, pgodPostulate⟩

theorem proveQ13
    (hJ1 : J1 m s)
    (hJ2 : J2 m s)
    : Q13 m s := by
  intro l preflect
  have pseekOrder := hJ1 l preflect
  have ppresuppose := hJ2 l pseekOrder
  exact ppresuppose

theorem proveQ13_2
    (hA5 : A5 m s)
    : Q13 m s := by
  intro l preflect
  have guide := hA5.1 l preflect
  exact Classical.byContradiction fun no => hA5.2 l no guide

theorem proveQ14
    (hJ3 : J3 m s)
    (hJ4 : J4 m s)
    : Q14 m s := by
  intro t ppureTaste correct pcommunicate
  have pcommonPowers := hJ3 pcommunicate
  have pclaimAssent := hJ4 t pcommonPowers ppureTaste correct
  exact pclaimAssent

theorem proveQ15
    (hJ5 : J5 m s)
    (hJ6 : J6 m s)
    : Q15 m s := by
  intro o porganized
  obtain ⟨pwholeDepends, preciprocal⟩ := hJ5 o porganized
  have pnaturalEnd := hJ6 o pwholeDepends preciprocal
  exact pnaturalEnd

theorem proveQ16
    (hP0 : P0 m s)
    (hP1 : P1 m s)
    (hP2 : P2 m s)
    (hF1 : F1 m s)
    (hF2 : F2 m s)
    (hP3 : P3 m s)
    (hJ1 : J1 m s)
    (hJ2 : J2 m s)
    (hM1 : M1 m s)
    (hM2 : M2 m s)
    (hM3 : M3 m s)
    : Q16 m s := by
  intro l e preflect pfinalAim rel
  have pfact := hP0
  have ppurePower := hP1 pfact
  have pfreedom := hP2 ppurePower
  obtain ⟨plawful, pindependent⟩ := hF1 pfreedom
  have pautonomy := hF2 plawful pindependent
  have puniversalTest := hP3 pautonomy
  have pseekOrder := hJ1 l preflect
  have ppresuppose := hJ2 l pseekOrder
  have prealize := hM1 e pfinalAim puniversalTest
  have pneedFit := hM2 e prealize
  have ptransition := hM3 e l rel pneedFit ppresuppose
  exact ptransition

theorem proveQ16_2
    (hA5 : A5 m s)
    (hP0 : P0 m s)
    (hP1 : P1 m s)
    (hP2 : P2 m s)
    (hF1 : F1 m s)
    (hF2 : F2 m s)
    (hP3 : P3 m s)
    (hM1 : M1 m s)
    (hM2 : M2 m s)
    (hM3 : M3 m s)
    : Q16 m s := by
  intro l e preflect pfinalAim rel
  have ppresuppose := proveQ13_2 m s hA5 l preflect
  have pfact := hP0
  have ppurePower := hP1 pfact
  have pfreedom := hP2 ppurePower
  obtain ⟨plawful, pindependent⟩ := hF1 pfreedom
  have pautonomy := hF2 plawful pindependent
  have puniversalTest := hP3 pautonomy
  have prealize := hM1 e pfinalAim puniversalTest
  have pneedFit := hM2 e prealize
  have ptransition := hM3 e l rel pneedFit ppresuppose
  exact ptransition

theorem proveQ16_3
    (hP0 : P0 m s)
    (hP1 : P1 m s)
    (hP2 : P2 m s)
    (hF3 : F3 m s)
    (hF4 : F4 m s)
    (hF5 : F5 m s)
    (hP3 : P3 m s)
    (hJ1 : J1 m s)
    (hJ2 : J2 m s)
    (hM1 : M1 m s)
    (hM2 : M2 m s)
    (hM3 : M3 m s)
    : Q16 m s := by
  intro l e preflect pfinalAim rel
  have pfact := hP0
  have ppurePower := hP1 pfact
  have pfreedom := hP2 ppurePower
  obtain ⟨pnoMatter, pdeterminable⟩ := hF3 pfreedom
  have pformAlone := hF4 pnoMatter pdeterminable
  have pautonomy := hF5 pformAlone
  have puniversalTest := hP3 pautonomy
  have pseekOrder := hJ1 l preflect
  have ppresuppose := hJ2 l pseekOrder
  have prealize := hM1 e pfinalAim puniversalTest
  have pneedFit := hM2 e prealize
  have ptransition := hM3 e l rel pneedFit ppresuppose
  exact ptransition

theorem proveQ16_4
    (hA5 : A5 m s)
    (hP0 : P0 m s)
    (hP1 : P1 m s)
    (hP2 : P2 m s)
    (hF3 : F3 m s)
    (hF4 : F4 m s)
    (hF5 : F5 m s)
    (hP3 : P3 m s)
    (hM1 : M1 m s)
    (hM2 : M2 m s)
    (hM3 : M3 m s)
    : Q16 m s := by
  intro l e preflect pfinalAim rel
  have ppresuppose := proveQ13_2 m s hA5 l preflect
  have pfact := hP0
  have ppurePower := hP1 pfact
  have pfreedom := hP2 ppurePower
  obtain ⟨pnoMatter, pdeterminable⟩ := hF3 pfreedom
  have pformAlone := hF4 pnoMatter pdeterminable
  have pautonomy := hF5 pformAlone
  have puniversalTest := hP3 pautonomy
  have prealize := hM1 e pfinalAim puniversalTest
  have pneedFit := hM2 e prealize
  have ptransition := hM3 e l rel pneedFit ppresuppose
  exact ptransition

theorem proveQ16_5
    (hA4 : A4 m s)
    (hP2 : P2 m s)
    (hF1 : F1 m s)
    (hF2 : F2 m s)
    (hP3 : P3 m s)
    (hJ1 : J1 m s)
    (hJ2 : J2 m s)
    (hM1 : M1 m s)
    (hM2 : M2 m s)
    (hM3 : M3 m s)
    : Q16 m s := by
  intro l e preflect pfinalAim rel
  have ppurePower := hA4
  have pfreedom := hP2 ppurePower
  obtain ⟨plawful, pindependent⟩ := hF1 pfreedom
  have pautonomy := hF2 plawful pindependent
  have puniversalTest := hP3 pautonomy
  have pseekOrder := hJ1 l preflect
  have ppresuppose := hJ2 l pseekOrder
  have prealize := hM1 e pfinalAim puniversalTest
  have pneedFit := hM2 e prealize
  have ptransition := hM3 e l rel pneedFit ppresuppose
  exact ptransition

theorem proveQ16_6
    (hA4 : A4 m s)
    (hA5 : A5 m s)
    (hP2 : P2 m s)
    (hF1 : F1 m s)
    (hF2 : F2 m s)
    (hP3 : P3 m s)
    (hM1 : M1 m s)
    (hM2 : M2 m s)
    (hM3 : M3 m s)
    : Q16 m s := by
  intro l e preflect pfinalAim rel
  have ppurePower := hA4
  have ppresuppose := proveQ13_2 m s hA5 l preflect
  have pfreedom := hP2 ppurePower
  obtain ⟨plawful, pindependent⟩ := hF1 pfreedom
  have pautonomy := hF2 plawful pindependent
  have puniversalTest := hP3 pautonomy
  have prealize := hM1 e pfinalAim puniversalTest
  have pneedFit := hM2 e prealize
  have ptransition := hM3 e l rel pneedFit ppresuppose
  exact ptransition

theorem proveQ16_7
    (hA4 : A4 m s)
    (hP2 : P2 m s)
    (hF3 : F3 m s)
    (hF4 : F4 m s)
    (hF5 : F5 m s)
    (hP3 : P3 m s)
    (hJ1 : J1 m s)
    (hJ2 : J2 m s)
    (hM1 : M1 m s)
    (hM2 : M2 m s)
    (hM3 : M3 m s)
    : Q16 m s := by
  intro l e preflect pfinalAim rel
  have ppurePower := hA4
  have pfreedom := hP2 ppurePower
  obtain ⟨pnoMatter, pdeterminable⟩ := hF3 pfreedom
  have pformAlone := hF4 pnoMatter pdeterminable
  have pautonomy := hF5 pformAlone
  have puniversalTest := hP3 pautonomy
  have pseekOrder := hJ1 l preflect
  have ppresuppose := hJ2 l pseekOrder
  have prealize := hM1 e pfinalAim puniversalTest
  have pneedFit := hM2 e prealize
  have ptransition := hM3 e l rel pneedFit ppresuppose
  exact ptransition

theorem proveQ16_8
    (hA4 : A4 m s)
    (hA5 : A5 m s)
    (hP2 : P2 m s)
    (hF3 : F3 m s)
    (hF4 : F4 m s)
    (hF5 : F5 m s)
    (hP3 : P3 m s)
    (hM1 : M1 m s)
    (hM2 : M2 m s)
    (hM3 : M3 m s)
    : Q16 m s := by
  intro l e preflect pfinalAim rel
  have ppurePower := hA4
  have ppresuppose := proveQ13_2 m s hA5 l preflect
  have pfreedom := hP2 ppurePower
  obtain ⟨pnoMatter, pdeterminable⟩ := hF3 pfreedom
  have pformAlone := hF4 pnoMatter pdeterminable
  have pautonomy := hF5 pformAlone
  have puniversalTest := hP3 pautonomy
  have prealize := hM1 e pfinalAim puniversalTest
  have pneedFit := hM2 e prealize
  have ptransition := hM3 e l rel pneedFit ppresuppose
  exact ptransition

theorem proveQ17
    (hI1 : I1 m s)
    (hI2 : I2 m s)
    : Q17 m s := by
  intro z phumanST
  have ponlyOurForm := hI1 z phumanST
  have pnoTransfer := hI2 z ponlyOurForm
  exact pnoTransfer

theorem proveQ18
    (hS1 : S1 m s)
    (hS2 : S2 m s)
    : Q18 m s := by
  intro p pneededForSynthesis
  have pobjectCondition := hS1 p pneededForSynthesis
  have pvalidApriori := hS2 p pobjectCondition
  exact pvalidApriori

theorem proveQ19
    (hC1 : C1 m s)
    (hT2 : T2 m s)
    (hT3 : T3 m s)
    (hD1 : D1 m s)
    (hD2 : D2 m s)
    (hB1 : B1 m s)
    (hA2 : A2 m s)
    (hD3 : D3 m s)
    (hD4 : D4 m s k)
    (hB2 : B2 m s)
    : Q19 m s := by
  intro x pchange
  obtain ⟨pexpObj, pdeterminate⟩ := hC1 x pchange
  have pappearance := hT2 x pexpObj
  have ptemporal := hT3 x pappearance
  have papprehend := hD1 x pexpObj
  have poneInt := hD2 x papprehend
  have penduringReference := hB1 x pdeterminate ptemporal
  have papperception := hA2 x poneInt
  have pjudgmentFn := hD3 x papperception
  obtain ⟨f, hf⟩ := pjudgmentFn
  have pcategory : ∃ c, m.category s x c := ⟨k f, hD4 x f hf⟩
  have psubstance := hB2 x penduringReference pcategory
  exact psubstance

theorem proveQ20
    (hK1 : K1 m s)
    (hK2 : K2 m s)
    : Q20 m s := by
  intro h pfineArt
  obtain ⟨pneedsRule, pnoRecipe⟩ := hK1 h pfineArt
  have pgenius := hK2 h pfineArt pneedsRule pnoRecipe
  exact pgenius

theorem proveQ21
    (hP0 : P0 m s)
    (hP1 : P1 m s)
    (hP2 : P2 m s)
    (hF1 : F1 m s)
    (hF2 : F2 m s)
    (hP3 : P3 m s)
    (hG1 : G1 m s)
    (hG2 : G2 m s)
    (hG3 : G3 m s)
    (hG6 : G6 m s)
    (hG7 : G7 m s)
    (hG8 : G8 m s)
    : Q21 m s := by
  intro pfiniteEnds
  have pfact := hP0
  have ppurePower := hP1 pfact
  have pfreedom := hP2 ppurePower
  obtain ⟨plawful, pindependent⟩ := hF1 pfreedom
  have pautonomy := hF2 plawful pindependent
  have puniversalTest := hP3 pautonomy
  have ppromote := hG1 pfiniteEnds puniversalTest
  have pfeasible := hG2 ppromote
  obtain ⟨_pholiness, pproportion⟩ := hG3 pfeasible
  have padequateCause := hG6 pproportion
  have pgodPostulate := hG7 padequateCause
  have pdivineDuties := hG8 pgodPostulate puniversalTest
  exact pdivineDuties

theorem proveQ21_2
    (hP0 : P0 m s)
    (hP1 : P1 m s)
    (hP2 : P2 m s)
    (hF3 : F3 m s)
    (hF4 : F4 m s)
    (hF5 : F5 m s)
    (hP3 : P3 m s)
    (hG1 : G1 m s)
    (hG2 : G2 m s)
    (hG3 : G3 m s)
    (hG6 : G6 m s)
    (hG7 : G7 m s)
    (hG8 : G8 m s)
    : Q21 m s := by
  intro pfiniteEnds
  have pfact := hP0
  have ppurePower := hP1 pfact
  have pfreedom := hP2 ppurePower
  obtain ⟨pnoMatter, pdeterminable⟩ := hF3 pfreedom
  have pformAlone := hF4 pnoMatter pdeterminable
  have pautonomy := hF5 pformAlone
  have puniversalTest := hP3 pautonomy
  have ppromote := hG1 pfiniteEnds puniversalTest
  have pfeasible := hG2 ppromote
  obtain ⟨_pholiness, pproportion⟩ := hG3 pfeasible
  have padequateCause := hG6 pproportion
  have pgodPostulate := hG7 padequateCause
  have pdivineDuties := hG8 pgodPostulate puniversalTest
  exact pdivineDuties

theorem proveQ21_3
    (hA4 : A4 m s)
    (hP2 : P2 m s)
    (hF1 : F1 m s)
    (hF2 : F2 m s)
    (hP3 : P3 m s)
    (hG1 : G1 m s)
    (hG2 : G2 m s)
    (hG3 : G3 m s)
    (hG6 : G6 m s)
    (hG7 : G7 m s)
    (hG8 : G8 m s)
    : Q21 m s := by
  intro pfiniteEnds
  have ppurePower := hA4
  have pfreedom := hP2 ppurePower
  obtain ⟨plawful, pindependent⟩ := hF1 pfreedom
  have pautonomy := hF2 plawful pindependent
  have puniversalTest := hP3 pautonomy
  have ppromote := hG1 pfiniteEnds puniversalTest
  have pfeasible := hG2 ppromote
  obtain ⟨_pholiness, pproportion⟩ := hG3 pfeasible
  have padequateCause := hG6 pproportion
  have pgodPostulate := hG7 padequateCause
  have pdivineDuties := hG8 pgodPostulate puniversalTest
  exact pdivineDuties

theorem proveQ21_4
    (hA4 : A4 m s)
    (hP2 : P2 m s)
    (hF3 : F3 m s)
    (hF4 : F4 m s)
    (hF5 : F5 m s)
    (hP3 : P3 m s)
    (hG1 : G1 m s)
    (hG2 : G2 m s)
    (hG3 : G3 m s)
    (hG6 : G6 m s)
    (hG7 : G7 m s)
    (hG8 : G8 m s)
    : Q21 m s := by
  intro pfiniteEnds
  have ppurePower := hA4
  have pfreedom := hP2 ppurePower
  obtain ⟨pnoMatter, pdeterminable⟩ := hF3 pfreedom
  have pformAlone := hF4 pnoMatter pdeterminable
  have pautonomy := hF5 pformAlone
  have puniversalTest := hP3 pautonomy
  have ppromote := hG1 pfiniteEnds puniversalTest
  have pfeasible := hG2 ppromote
  obtain ⟨_pholiness, pproportion⟩ := hG3 pfeasible
  have padequateCause := hG6 pproportion
  have pgodPostulate := hG7 padequateCause
  have pdivineDuties := hG8 pgodPostulate puniversalTest
  exact pdivineDuties

-- 同一个 f 在同一个 x 上给出具体见证。所有情境共用一个对应 k。
theorem matching (hD1 : D1 m s) (hD2 : D2 m s) (hA2 : A2 m s)
    (hD3 : D3 m s) (hD4 : D4 m s k) (x : D.Content) (he : m.expObj s x) :
    ∃ f, m.judgmentFn s x f ∧ m.category s x (k f) := by
  obtain ⟨f, hj⟩ := hD3 x (hA2 x (hD2 x (hD1 x he)))
  exact ⟨f, hj, hD4 x f hj⟩
end Rebuild

namespace Scope
variable {W : Type} (ok : W → Prop) (u : W → Model D)
    (s : D.Subject) (k : D.Fn → D.Cat)
open Rebuild
theorem boxedQ01
    (hA1 : Box ok (fun w => A1 (u w) s))
    (hT1 : Box ok (fun w => T1 (u w) s))
    (hT2 : Box ok (fun w => T2 (u w) s))
    (hT3 : Box ok (fun w => T3 (u w) s))
    : Box ok (fun w => Q01 (u w) s) :=
  fun w hw => proveQ01 (u w) s
    (hA1 w hw) (hT1 w hw) (hT2 w hw) (hT3 w hw)

theorem boxedQ02
    (hT4 : Box ok (fun w => T4 (u w) s))
    (hT5 : Box ok (fun w => T5 (u w) s))
    (hT3 : Box ok (fun w => T3 (u w) s))
    : Box ok (fun w => Q02 (u w) s) :=
  fun w hw => proveQ02 (u w) s
    (hT4 w hw) (hT5 w hw) (hT3 w hw)

theorem boxedQ03
    (hD1 : Box ok (fun w => D1 (u w) s))
    (hD2 : Box ok (fun w => D2 (u w) s))
    (hA2 : Box ok (fun w => A2 (u w) s))
    (hD3 : Box ok (fun w => D3 (u w) s))
    (hD4 : Box ok (fun w => D4 (u w) s k))
    : Box ok (fun w => Q03 (u w) s) :=
  fun w hw => proveQ03 (u w) s k
    (hD1 w hw) (hD2 w hw) (hA2 w hw) (hD3 w hw) (hD4 w hw)

theorem boxedQ04
    (hC1 : Box ok (fun w => C1 (u w) s))
    (hT2 : Box ok (fun w => T2 (u w) s))
    (hT3 : Box ok (fun w => T3 (u w) s))
    (hD1 : Box ok (fun w => D1 (u w) s))
    (hD2 : Box ok (fun w => D2 (u w) s))
    (hC2 : Box ok (fun w => C2 (u w) s))
    (hA2 : Box ok (fun w => A2 (u w) s))
    (hD3 : Box ok (fun w => D3 (u w) s))
    (hD4 : Box ok (fun w => D4 (u w) s k))
    (hC3 : Box ok (fun w => C3 (u w) s))
    : Box ok (fun w => Q04 (u w) s) :=
  fun w hw => proveQ04 (u w) s k
    (hC1 w hw) (hT2 w hw) (hT3 w hw) (hD1 w hw) (hD2 w hw) (hC2 w hw) (hA2 w hw) (hD3 w hw) (hD4 w hw) (hC3 w hw)

theorem boxedQ05
    (hA3 : Box ok (fun w => A3 (u w) s))
    (hR1 : Box ok (fun w => R1 (u w) s))
    : Box ok (fun w => Q05 (u w) s) :=
  fun w hw => proveQ05 (u w) s
    (hA3 w hw) (hR1 w hw)

theorem boxedQ06
    (hP0 : Box ok (fun w => P0 (u w) s))
    (hP1 : Box ok (fun w => P1 (u w) s))
    (hP2 : Box ok (fun w => P2 (u w) s))
    : Box ok (fun w => Q06 (u w) s) :=
  fun w hw => proveQ06 (u w) s
    (hP0 w hw) (hP1 w hw) (hP2 w hw)

theorem boxedQ07
    (hP0 : Box ok (fun w => P0 (u w) s))
    (hP1 : Box ok (fun w => P1 (u w) s))
    (hP2 : Box ok (fun w => P2 (u w) s))
    (hF1 : Box ok (fun w => F1 (u w) s))
    (hF2 : Box ok (fun w => F2 (u w) s))
    (hP3 : Box ok (fun w => P3 (u w) s))
    : Box ok (fun w => Q07 (u w) s) :=
  fun w hw => proveQ07 (u w) s
    (hP0 w hw) (hP1 w hw) (hP2 w hw) (hF1 w hw) (hF2 w hw) (hP3 w hw)

theorem boxedQ08
    (hP0 : Box ok (fun w => P0 (u w) s))
    (hP1 : Box ok (fun w => P1 (u w) s))
    (hP2 : Box ok (fun w => P2 (u w) s))
    (hF1 : Box ok (fun w => F1 (u w) s))
    (hF2 : Box ok (fun w => F2 (u w) s))
    (hP3 : Box ok (fun w => P3 (u w) s))
    (hH1 : Box ok (fun w => H1 (u w) s))
    (hH2 : Box ok (fun w => H2 (u w) s))
    (hH3 : Box ok (fun w => H3 (u w) s))
    : Box ok (fun w => Q08 (u w) s) :=
  fun w hw => proveQ08 (u w) s
    (hP0 w hw) (hP1 w hw) (hP2 w hw) (hF1 w hw) (hF2 w hw) (hP3 w hw) (hH1 w hw) (hH2 w hw) (hH3 w hw)

theorem boxedQ09
    (hL1 : Box ok (fun w => L1 (u w) s))
    (hL2 : Box ok (fun w => L2 (u w) s))
    (hL3 : Box ok (fun w => L3 (u w) s))
    : Box ok (fun w => Q09 (u w) s) :=
  fun w hw => proveQ09 (u w) s
    (hL1 w hw) (hL2 w hw) (hL3 w hw)

theorem boxedQ10
    (hL4 : Box ok (fun w => L4 (u w) s))
    (hL5 : Box ok (fun w => L5 (u w) s))
    : Box ok (fun w => Q10 (u w) s) :=
  fun w hw => proveQ10 (u w) s
    (hL4 w hw) (hL5 w hw)

theorem boxedQ11
    (hP0 : Box ok (fun w => P0 (u w) s))
    (hP1 : Box ok (fun w => P1 (u w) s))
    (hP2 : Box ok (fun w => P2 (u w) s))
    (hF1 : Box ok (fun w => F1 (u w) s))
    (hF2 : Box ok (fun w => F2 (u w) s))
    (hP3 : Box ok (fun w => P3 (u w) s))
    (hG1 : Box ok (fun w => G1 (u w) s))
    : Box ok (fun w => Q11 (u w) s) :=
  fun w hw => proveQ11 (u w) s
    (hP0 w hw) (hP1 w hw) (hP2 w hw) (hF1 w hw) (hF2 w hw) (hP3 w hw) (hG1 w hw)

theorem boxedQ12
    (hP0 : Box ok (fun w => P0 (u w) s))
    (hP1 : Box ok (fun w => P1 (u w) s))
    (hP2 : Box ok (fun w => P2 (u w) s))
    (hF1 : Box ok (fun w => F1 (u w) s))
    (hF2 : Box ok (fun w => F2 (u w) s))
    (hP3 : Box ok (fun w => P3 (u w) s))
    (hG1 : Box ok (fun w => G1 (u w) s))
    (hG2 : Box ok (fun w => G2 (u w) s))
    (hG3 : Box ok (fun w => G3 (u w) s))
    (hG4 : Box ok (fun w => G4 (u w) s))
    (hG5 : Box ok (fun w => G5 (u w) s))
    (hG6 : Box ok (fun w => G6 (u w) s))
    (hG7 : Box ok (fun w => G7 (u w) s))
    : Box ok (fun w => Q12 (u w) s) :=
  fun w hw => proveQ12 (u w) s
    (hP0 w hw) (hP1 w hw) (hP2 w hw) (hF1 w hw) (hF2 w hw) (hP3 w hw) (hG1 w hw) (hG2 w hw) (hG3 w hw) (hG4 w hw) (hG5 w hw) (hG6 w hw) (hG7 w hw)

theorem boxedQ13
    (hJ1 : Box ok (fun w => J1 (u w) s))
    (hJ2 : Box ok (fun w => J2 (u w) s))
    : Box ok (fun w => Q13 (u w) s) :=
  fun w hw => proveQ13 (u w) s
    (hJ1 w hw) (hJ2 w hw)

theorem boxedQ14
    (hJ3 : Box ok (fun w => J3 (u w) s))
    (hJ4 : Box ok (fun w => J4 (u w) s))
    : Box ok (fun w => Q14 (u w) s) :=
  fun w hw => proveQ14 (u w) s
    (hJ3 w hw) (hJ4 w hw)

theorem boxedQ15
    (hJ5 : Box ok (fun w => J5 (u w) s))
    (hJ6 : Box ok (fun w => J6 (u w) s))
    : Box ok (fun w => Q15 (u w) s) :=
  fun w hw => proveQ15 (u w) s
    (hJ5 w hw) (hJ6 w hw)

theorem boxedQ16
    (hP0 : Box ok (fun w => P0 (u w) s))
    (hP1 : Box ok (fun w => P1 (u w) s))
    (hP2 : Box ok (fun w => P2 (u w) s))
    (hF1 : Box ok (fun w => F1 (u w) s))
    (hF2 : Box ok (fun w => F2 (u w) s))
    (hP3 : Box ok (fun w => P3 (u w) s))
    (hJ1 : Box ok (fun w => J1 (u w) s))
    (hJ2 : Box ok (fun w => J2 (u w) s))
    (hM1 : Box ok (fun w => M1 (u w) s))
    (hM2 : Box ok (fun w => M2 (u w) s))
    (hM3 : Box ok (fun w => M3 (u w) s))
    : Box ok (fun w => Q16 (u w) s) :=
  fun w hw => proveQ16 (u w) s
    (hP0 w hw) (hP1 w hw) (hP2 w hw) (hF1 w hw) (hF2 w hw) (hP3 w hw) (hJ1 w hw) (hJ2 w hw) (hM1 w hw) (hM2 w hw) (hM3 w hw)

theorem boxedQ17
    (hI1 : Box ok (fun w => I1 (u w) s))
    (hI2 : Box ok (fun w => I2 (u w) s))
    : Box ok (fun w => Q17 (u w) s) :=
  fun w hw => proveQ17 (u w) s
    (hI1 w hw) (hI2 w hw)

theorem boxedQ18
    (hS1 : Box ok (fun w => S1 (u w) s))
    (hS2 : Box ok (fun w => S2 (u w) s))
    : Box ok (fun w => Q18 (u w) s) :=
  fun w hw => proveQ18 (u w) s
    (hS1 w hw) (hS2 w hw)

theorem boxedQ19
    (hC1 : Box ok (fun w => C1 (u w) s))
    (hT2 : Box ok (fun w => T2 (u w) s))
    (hT3 : Box ok (fun w => T3 (u w) s))
    (hD1 : Box ok (fun w => D1 (u w) s))
    (hD2 : Box ok (fun w => D2 (u w) s))
    (hB1 : Box ok (fun w => B1 (u w) s))
    (hA2 : Box ok (fun w => A2 (u w) s))
    (hD3 : Box ok (fun w => D3 (u w) s))
    (hD4 : Box ok (fun w => D4 (u w) s k))
    (hB2 : Box ok (fun w => B2 (u w) s))
    : Box ok (fun w => Q19 (u w) s) :=
  fun w hw => proveQ19 (u w) s k
    (hC1 w hw) (hT2 w hw) (hT3 w hw) (hD1 w hw) (hD2 w hw) (hB1 w hw) (hA2 w hw) (hD3 w hw) (hD4 w hw) (hB2 w hw)

theorem boxedQ20
    (hK1 : Box ok (fun w => K1 (u w) s))
    (hK2 : Box ok (fun w => K2 (u w) s))
    : Box ok (fun w => Q20 (u w) s) :=
  fun w hw => proveQ20 (u w) s
    (hK1 w hw) (hK2 w hw)

theorem boxedQ21
    (hP0 : Box ok (fun w => P0 (u w) s))
    (hP1 : Box ok (fun w => P1 (u w) s))
    (hP2 : Box ok (fun w => P2 (u w) s))
    (hF1 : Box ok (fun w => F1 (u w) s))
    (hF2 : Box ok (fun w => F2 (u w) s))
    (hP3 : Box ok (fun w => P3 (u w) s))
    (hG1 : Box ok (fun w => G1 (u w) s))
    (hG2 : Box ok (fun w => G2 (u w) s))
    (hG3 : Box ok (fun w => G3 (u w) s))
    (hG6 : Box ok (fun w => G6 (u w) s))
    (hG7 : Box ok (fun w => G7 (u w) s))
    (hG8 : Box ok (fun w => G8 (u w) s))
    : Box ok (fun w => Q21 (u w) s) :=
  fun w hw => proveQ21 (u w) s
    (hP0 w hw) (hP1 w hw) (hP2 w hw) (hF1 w hw) (hF2 w hw) (hP3 w hw) (hG1 w hw) (hG2 w hw) (hG3 w hw) (hG6 w hw) (hG7 w hw) (hG8 w hw)

end Scope

/- 第二部分。以下从“能逐项接续”到“同一根据贯通各项”的提案属于本次重构。
   i 是不能任意舍弃的要求，g 是一个完整或尚待扩展的方案。
   在选定任务内，Live 只表示可接续的方案，并非一切心理上可能的尝试。
   一个方案覆盖 i，意味着它本身承担 i，不准分配给另一个可能情形。 -/
namespace Activity
variable {I G : Type} {live : G → Prop} {meets : G → I → Prop}
def Extend (live : G → Prop) (meets : G → I → Prop) : Prop :=
  ∀ g, live g → ∀ i, ∃ h, live h ∧ meets h i ∧ ∀ j, meets g j → meets h j

def Covers (meets : G → I → Prop) (g : G) (xs : List I) : Prop :=
  ∀ i, i ∈ xs → meets g i

-- 选择任意尚可接续的开端，原有的承诺也保留下来。
theorem finiteFrom (step : Extend live meets) (xs : List I) (g : G) (hg : live g) :
    ∃ h, live h ∧ Covers meets h xs ∧ ∀ j, meets g j → meets h j := by
  induction xs with
  | nil =>
    exact ⟨g, hg, fun i hi => by simp at hi, fun _ h => h⟩
  | cons i rest ih =>
    obtain ⟨u, hu, ur, ug⟩ := ih
    obtain ⟨v, hv, vi, vu⟩ := step u hu i
    refine ⟨v, hv, ?_, fun j h => vu j (ug j h)⟩
    intro j hj
    rcases List.mem_cons.mp hj with e | r
    · exact e.symm ▸ vi
    · exact vu j (ur j r)

theorem finiteJoint (seed : ∃ g, live g) (step : Extend live meets) (xs : List I) :
    ∃ g, live g ∧ Covers meets g xs := by
  obtain ⟨u, hu⟩ := seed
  obtain ⟨g, hg, hx, _⟩ := finiteFrom step xs u hu
  exact ⟨g, hg, hx⟩

-- 排除型推导。每种失败都有某个在 xs 内的测试揭穿它。
theorem screen (seed : ∃ g, live g) (step : Extend live meets) (xs : List I)
    {bad : G → Prop}
    (detect : ∀ g, live g → bad g → ∃ i, i ∈ xs ∧ ¬ meets g i) :
    ∃ g, live g ∧ Covers meets g xs ∧ ¬ bad g := by
  obtain ⟨g, hg, hx⟩ := finiteJoint seed step xs
  refine ⟨g, hg, hx, ?_⟩
  intro fail
  obtain ⟨i, hi, hno⟩ := detect g hg fail
  exact hno (hx i hi)

-- 若候选方案可穷举，可以不用指定检验表。针对每一失败者选一个反例。
theorem finiteCandidates (seed : ∃ g, live g) (step : Extend live meets)
    (gs : List G) (enum : ∀ g, live g → g ∈ gs) :
    ∃ g, live g ∧ ∀ i, meets g i := by
  let _ := Classical.propDecidable
  have aux : ∀ ys : List G, ∃ xs : List I,
      ∀ g, g ∈ ys → Covers meets g xs → ∀ i, meets g i := by
    intro ys
    induction ys with
    | nil => exact ⟨[], fun g hg => by simp at hg⟩
    | cons g rest ih =>
      obtain ⟨xs, hxs⟩ := ih
      by_cases h : ∀ i, meets g i
      · refine ⟨xs, ?_⟩
        intro k hk cov
        rcases List.mem_cons.mp hk with rfl | r
        · exact h
        · exact hxs k r cov
      · have e : ∃ i, ¬ meets g i := by
          apply Classical.byContradiction
          intro none
          exact h (fun i => Classical.byContradiction (fun hn => none ⟨i, hn⟩))
        obtain ⟨i, hi⟩ := e
        refine ⟨i :: xs, ?_⟩
        intro k hk cov
        rcases List.mem_cons.mp hk with rfl | r
        · exact False.elim (hi (cov i (by simp)))
        · exact hxs k r (fun j hj => cov j (List.mem_cons_of_mem _ hj))
  obtain ⟨xs, hxs⟩ := aux gs
  obtain ⟨g, hg, hx⟩ := finiteJoint seed step xs
  exact ⟨g, hg, hxs g (enum g hg) hx⟩

-- 反模型一。即使每两项共用一个方案，三项也未必共用一个。
inductive Three where | a | b | c
  deriving DecidableEq
theorem pairwiseNotJoint :
    (∀ i j : Three, ∃ g : Three, g ≠ i ∧ g ≠ j) ∧
    ¬ (∃ g : Three, ∀ i, g ≠ i) := by
  constructor
  · intro i j
    cases i <;> cases j <;>
      first | exact ⟨.a, by decide⟩ | exact ⟨.b, by decide⟩ | exact ⟨.c, by decide⟩
  · exact fun ⟨g, h⟩ => h g rfl

-- 反模型二。每次都可再扩展，不能取得涵盖全体自然数的一个自然数。
theorem openEnded :
    Extend (fun _ : Nat => True) (fun g i => i ≤ g) ∧
    ¬ (∃ g : Nat, ∀ i : Nat, i ≤ g) := by
  constructor
  · intro g _ i
    exact ⟨g+i, trivial, by omega, fun _ _ => by omega⟩
  · intro h
    obtain ⟨g, hg⟩ := h
    have := hg (g+1)
    omega

-- 在无限指标下，有限可合并不必满足对每个既有方案的接续。
-- none 只能覆盖偶数，some n 能覆盖 0 到 n。none 无法保留全部偶数并增加 1。
def ev (g : Option Nat) (i : Nat) : Prop :=
  match g with
  | none => i % 2 = 0
  | some n => i ≤ n

theorem finiteNotExtend :
    (∀ xs : List Nat, ∃ g, Covers ev g xs) ∧ ¬ Extend (fun _ => True) ev := by
  constructor
  · intro xs
    obtain ⟨g, _, h⟩ := finiteJoint ⟨0, trivial⟩ openEnded.1 xs
    exact ⟨some g, h⟩
  · intro h
    obtain ⟨g, _, one, keeps⟩ := h none trivial 1
    cases g with
    | none => exact (by simp [ev] : ¬ ev none 1) one
    | some n =>
      have hx := keeps (2*n+2) (by simp [ev])
      simp [ev] at hx
      omega

-- 理论。每个 r 都是给定杂多中的表象。P1 是逐项可能，P2 是从同一
-- 自我意识的统一到综合的必要条件。link 解释一次共同见证何以是 U。
theorem fromIThink (first : I) (rest : List I)
    (p1 : ∀ r, ∃ g, live g ∧ meets g r)
    (step : Extend live meets) {united synth : Prop}
    (link : (∃ g, live g ∧ Covers meets g (first :: rest)) → united)
    (p2 : united → synth) : synth := by
  obtain ⟨g, hg, hfirst⟩ := p1 first
  obtain ⟨h, hh, hr, keep⟩ := finiteFrom step rest g hg
  apply p2
  apply link
  refine ⟨h, hh, ?_⟩
  intro j hj
  rcases List.mem_cons.mp hj with eq | mem
  · exact eq.symm ▸ keep first hfirst
  · exact hr j mem

theorem p1p2NotP3 :
    (∀ r : Bool, ∃ g : Bool, g = r) ∧
    ((∃ g : Bool, ∀ r : Bool, g = r) → False) ∧
    ¬ (True → False) := by
  refine ⟨fun r => ⟨r, rfl⟩, ?_, fun h => h trivial⟩
  rintro ⟨g, h⟩
  exact Bool.false_ne_true ((h false).symm.trans (h true))

-- 实践。排除质料规定根据，剩余者由穷尽前提识别。
-- 结论只说存在这样的根据，不把它冒充道德法则的现实约束力。
theorem pureForm (seed : ∃ g, live g) (step : Extend live meets) (tests : List I)
    (matter form : G → Prop)
    (vary : ∀ g, live g → matter g → ∃ i, i ∈ tests ∧ ¬ meets g i)
    (split : ∀ g, live g → matter g ∨ form g) :
    ∃ g, live g ∧ Covers meets g tests ∧ ¬ matter g ∧ form g := by
  obtain ⟨g, hg, cov, nm⟩ := screen seed step tests vary
  exact ⟨g, hg, cov, nm, (split g hg).resolve_left nm⟩

theorem thirdSource :
    Extend (fun _ : Unit => True) (fun _ _ : Unit => True) ∧
    (∃ g : Unit, (fun _ => True) g ∧ ¬ (fun _ => False) g) ∧
    ¬ (∃ g : Unit, (fun _ => False) g) :=
  ⟨fun g _ _ => ⟨g, trivial, trivial, fun _ x => x⟩, ⟨(), trivial, id⟩, fun ⟨_, h⟩ => h⟩

-- 同一规则对所有主体给出完全相同结果，仍可能由外在权威规定。
theorem uniformNotSelf :
    (∃ rule : Bool → Bool, (∀ i j, rule i = rule j) ∧ rule true = false) ∧
    ¬ (false = true) :=
  ⟨⟨fun _ => false, fun _ _ => rfl, rfl⟩, Bool.false_ne_true⟩

-- 反思。起步时不能借尚待发现的规律，遇到特殊性也不能给自然强加规律。
-- 用不同的维度区分原则的来源和约束对象，最后另问原则的内容。
theorem reflective (seed : ∃ g, live g) (step : Extend live meets)
    (start check : I) (borrow dictate own search : G → Prop)
    (notYet : ∀ g, live g → borrow g → ¬ meets g start)
    (answerable : ∀ g, live g → dictate g → ¬ meets g check)
    (source : ∀ g, live g → borrow g ∨ own g)
    (target : ∀ g, live g → dictate g ∨ search g) :
    ∃ g, live g ∧ own g ∧ search g ∧ ¬ borrow g ∧ ¬ dictate g := by
  obtain ⟨g, hg, both⟩ := finiteJoint seed step [start, check]
  have nb : ¬ borrow g := fun b => notYet g hg b (both start (by simp))
  have nd : ¬ dictate g := fun b => answerable g hg b (both check (by simp))
  exact ⟨g, hg, (source g hg).resolve_left nb, (target g hg).resolve_left nd, nb, nd⟩

-- 只满足“起步/校验”中的一项会导致方法偷换。
theorem splitMethods :
    (∀ i : Bool, ∃ g : Bool, g = i) ∧
    ¬ Extend (fun _ : Bool => True) (fun g i => g = i) := by
  refine ⟨fun i => ⟨i, rfl⟩, ?_⟩
  intro h
  obtain ⟨g, _, a, b⟩ := h false trivial true
  exact Bool.false_ne_true ((b false rfl).symm.trans a)

-- 一个自定的比较程序（恒等分类）可保留所有个别差别，却不提供真包摄。
def ProperGrouping {X : Type} (p : X → X → Prop) :=
  ∃ x y, x ≠ y ∧ p x y
theorem localMethodOnly :
    Extend (fun _ : Unit => True) (fun _ i : Unit => i = i) ∧
    (∀ x : Bool, x = x) ∧ ¬ ProperGrouping (@Eq Bool) :=
  ⟨fun _ _ _ => ⟨(), trivial, rfl, fun _ h => h⟩, fun _ => rfl,
   fun ⟨_, _, ne, eq⟩ => ne eq⟩

-- 三域均可逐项接续，两个目的却从未在同一情境中满足。
theorem noAutomaticTransition :
    Extend (fun _ : Unit => True) (fun _ _ : Unit => True) ∧
    (∃ w : Bool, w = false) ∧ (∃ w : Bool, w = true) ∧
    ¬ (∃ w : Bool, w = false ∧ w = true) :=
  ⟨fun _ _ _ => ⟨(), trivial, trivial, fun _ h => h⟩, ⟨false, rfl⟩, ⟨true, rfl⟩,
   fun ⟨_, l, r⟩ => Bool.false_ne_true (l.symm.trans r)⟩
end Activity

/- 第三部分。把活动分析接回原编号。以独立假设明示解释上的负担。
   这些假设代替旧前提中的部分内容；并未从逻辑算子中产生康德哲学。 -/
namespace Join
open Activity Rebuild
variable {I G : Type} {live : G → Prop} {meets : G → I → Prop}
variable (m : Model D) (s : D.Subject) (k : D.Fn → D.Cat)

-- 每个对象 x 有自己的表象与可达综合。首项表示非空，允许同一表象多次出现。
theorem newA2 (fst : D.Content → I) (tail : D.Content → List I)
    (possible : D.Content → G → Prop) (think : D.Content → G → I → Prop)
    (mine : D.Content → I → Prop) (unified synth : D.Content → Prop)
    (p1 : ∀ x r, mine x r → ∃ g, possible x g ∧ think x g r)
    (mineAll : ∀ x, m.oneInt s x → ∀ r, r ∈ (fst x :: tail x) → mine x r)
    (step : ∀ x, m.oneInt s x → Extend (possible x) (think x))
    (same : ∀ x, (∃ g, possible x g ∧ Covers (think x) g (fst x :: tail x)) → unified x)
    (p2 : ∀ x, unified x → synth x)
    (readA : ∀ x, m.oneInt s x → synth x → m.apperception s x) : A2 m s := by
  intro x hx
  obtain ⟨g, hg, hr⟩ := p1 x (fst x) (mineAll x hx _ (by simp))
  obtain ⟨h, hh, cov, keep⟩ := finiteFrom (step x hx) (tail x) g hg
  apply readA x hx
  apply p2
  apply same
  refine ⟨h, hh, ?_⟩
  intro j hj
  rcases List.mem_cons.mp hj with eq | mem
  · exact eq.symm ▸ keep (fst x) hr
  · exact cov j mem

-- 自律的两项正面条件。法则的来源落在意志自身，法则的形式可普遍化。
-- “只剩形式”不保证由主体自己立法。这里把外来权威作为独立候选。
theorem newQ07 (tests : List I) (material alien form : G → Prop)
    (fact : P0 m s) (p1 : P1 m s) (p2 : P2 m s)
    (seed : m.freedom s → ∃ g, live g)
    (step : Extend live meets)
    (vary : ∀ g, live g → material g → ∃ i, i ∈ tests ∧ ¬ meets g i)
    (auth : ∀ g, live g → alien g → ∃ i, i ∈ tests ∧ ¬ meets g i)
    (split : ∀ g, live g → (material g ∨ alien g) ∨ form g)
    (own : ∀ g, live g → form g → ¬ material g → ¬ alien g → m.autonomy s)
    (test : P3 m s) : Q07 m s := by
  have bad : ∀ g, live g → (material g ∨ alien g) → ∃ i, i ∈ tests ∧ ¬ meets g i :=
    fun g hg e => e.elim (vary g hg) (auth g hg)
  obtain ⟨g, hg, _, hn, hf⟩ := pureForm (seed (p2 (p1 fact))) step tests
    (fun g => material g ∨ alien g) form bad split
  have a := own g hg hf (fun u => hn (.inl u)) (fun u => hn (.inr u))
  exact ⟨a, test a⟩

-- 不借结果，也不预先规定结果。系统性经由 J1 和“必要手段”的解释进入。
theorem newQ13 (start check : I) (possible : D.Inquiry → G → Prop)
    (useAt : D.Inquiry → G → I → Prop)
    (borrow dictate own search : G → Prop)
    (seed : ∀ l, m.lawReflection s l → ∃ g, possible l g)
    (step : ∀ l, m.lawReflection s l → Extend (possible l) (useAt l))
    (notYet : ∀ l g, possible l g → borrow g → ¬ useAt l g start)
    (answerable : ∀ l g, possible l g → dictate g → ¬ useAt l g check)
    (source : ∀ l g, possible l g → borrow g ∨ own g)
    (target : ∀ l g, possible l g → dictate g ∨ search g)
    (seek : J1 m s)
    (fit : ∀ l g, m.seekOrder s l → possible l g → own g → search g → m.presuppose s l) :
    Q13 m s := by
  intro l hr
  obtain ⟨g, hg, ho, hs, _, _⟩ := reflective (seed l hr) (step l hr) start check
    borrow dictate own search (notYet l) (answerable l) (source l) (target l)
  exact fit l g (seek l hr) hg ho hs

-- Q03、Q07、Q13 各有其功能。Q16 可以绕过 Q03，却不能只凭另两项消去 M3。
theorem passVia (q7 : Q07 m s) (q13 : Q13 m s)
    (m1 : M1 m s) (m2 : M2 m s) (m3 : M3 m s) : Q16 m s :=
  fun l e r a rel => m3 e l rel (m2 e (m1 e a q7.2)) (q13 l r)

-- 同一初始资料容许两个互不相容的具体答案。策略先于答案，不保证有预定答案。
theorem priorNotRecipe {W O A : Type} (seen : W → O) (law : W → A)
    (w v : W) (h : seen w = seen v) (d : law w ≠ law v) :
    ¬ ∃ predict : O → A, ∀ u, predict (seen u) = law u := by
  rintro ⟨predict, works⟩
  exact d ((works w).symm.trans ((congrArg predict h).trans (works v)))

-- 义务与可能性。仅从“能促进”得不出“能实现最高善”。
def Can {W : Type} (p : W → Prop) := ∃ w, p w
theorem promoteGap :
    (∃ w : Nat, w < w+1) ∧ ¬ ∃ w : Nat, ∀ i, i ≤ w :=
  ⟨⟨0, by decide⟩, openEnded.2⟩

-- 存在一个共同实践设想与各设想分别有见证，强度不同。
theorem postulates {W : Type} (goal imm god : W → Prop)
    (possible : Can goal) (i : ∀ w, goal w → imm w) (g : ∀ w, goal w → god w) :
    ∃ w, goal w ∧ imm w ∧ god w := by
  obtain ⟨w, h⟩ := possible
  exact ⟨w, h, i w h, g w h⟩

-- 不允许把一个情境的 P0 直接必然化。
theorem factNotBox :
    (true = true) ∧ ¬ Box (fun _ : Bool => True) (fun w => w = true) :=
  ⟨rfl, fun h => Bool.false_ne_true (h false trivial)⟩

-- 在每一个主体据同一根据自认为目的之外，还需要评价者变换的合法性。
theorem noPrivilege {S : Type} (endFor : S → S → Prop) (self : ∀ x, endFor x x)
    (perm : ∀ x y, endFor y y → endFor x y) : ∀ x y, endFor x y :=
  fun x y => perm x y (self y)

-- 仅有同一个经验前项及确定先后，不保证同一个后项。
theorem orderGap : (∀ w : Bool, 0 < (if w then 1 else 2 : Nat)) ∧
    ¬ ∃ n : Nat, ∀ w : Bool, n = (if w then 1 else 2) := by
  constructor
  · intro w; cases w <;> decide
  · rintro ⟨n, hn⟩
    have a : n = 1 := hn true
    have b : n = 2 := hn false
    omega

-- 方案的性质在同一主体手中传递，不推出独一的方案。
theorem manyPlans :
    Extend (fun _ : Bool => True) (fun _ _ : Bool => True) ∧
    ¬ (∃ g : Bool, ∀ h : Bool, h = g) :=
  ⟨fun g _ _ => ⟨g, trivial, trivial, fun _ h => h⟩,
   fun ⟨_, h⟩ => Bool.false_ne_true ((h false).trans (h true).symm)⟩
end Join

/- 用两项已经成立的活动合成一步。若有这一合并原则，逐项可能才真正参与每一步。
   它比单纯接续更强。这里另给出从 P1 和 P2 到 Q03 的完整条件证明。 -/
namespace Merge
open Activity Rebuild
variable {I G : Type} {live : G → Prop} {meets : G → I → Prop}
def Fuse (live : G → Prop) (meets : G → I → Prop) :=
  ∀ g h, live g → live h → ∃ k, live k ∧ ∀ j, meets g j ∨ meets h j → meets k j

theorem stepFromFuse (point : ∀ i, ∃ g, live g ∧ meets g i)
    (fuse : Fuse live meets) : Extend live meets := by
  intro g hg i
  obtain ⟨h, hh, hi⟩ := point i
  obtain ⟨k, hk, keep⟩ := fuse g h hg hh
  exact ⟨k, hk, keep i (.inr hi), fun j x => keep j (.inl x)⟩

-- 只合并本次任务所需的表象，P1 不必保证一切可能内容都属于我。
theorem finiteMine (mine : I → Prop) (p1 : ∀ i, mine i → ∃ g, live g ∧ meets g i)
    (fuse : Fuse live meets) (base : ∃ g, live g) (xs : List I)
    (belongs : ∀ i, i ∈ xs → mine i) : ∃ g, live g ∧ Covers meets g xs := by
  induction xs with
  | nil =>
    obtain ⟨g, hg⟩ := base
    exact ⟨g, hg, fun i hi => by simp at hi⟩
  | cons i tail ih =>
    obtain ⟨u, hu, hi⟩ := p1 i (belongs i (by simp))
    obtain ⟨v, hv, ht⟩ := ih (fun j hj => belongs j (List.mem_cons_of_mem i hj))
    obtain ⟨z, hz, keep⟩ := fuse u v hu hv
    refine ⟨z, hz, ?_⟩
    intro j hj
    apply keep
    rcases List.mem_cons.mp hj with e | mem
    · exact .inl (e.symm ▸ hi)
    · exact .inr (ht j mem)

theorem fullDeduction (m : Model D) (s : D.Subject) (k : D.Fn → D.Cat)
    (fst : D.Content → I) (rest : D.Content → List I)
    (poss : D.Content → G → Prop) (t : D.Content → G → I → Prop)
    (mine : D.Content → I → Prop) (u syn : D.Content → Prop)
    (p1 : ∀ x r, mine x r → ∃ g, poss x g ∧ t x g r)
    (p2 : ∀ x, u x → syn x)
    (belongs : ∀ x, m.oneInt s x → ∀ r, r ∈ fst x :: rest x → mine x r)
    (fuse : ∀ x, m.oneInt s x → Fuse (poss x) (t x))
    (readU : ∀ x, (∃ g, poss x g ∧ Covers (t x) g (fst x :: rest x)) → u x)
    (readA : ∀ x, m.oneInt s x → syn x → m.apperception s x)
    (p4 : D3 m s) (p5 : D4 m s k) (p6 : D1 m s) (p7 : D2 m s) :
    ∀ x, m.expObj s x → ∃ f, m.judgmentFn s x f ∧ m.category s x (k f) := by
  have a2 : A2 m s := by
    intro x hx
    obtain ⟨g, hg, _⟩ := p1 x (fst x) (belongs x hx _ (by simp))
    have joint := finiteMine (mine x) (p1 x) (fuse x hx) ⟨g,hg⟩ _ (belongs x hx)
    exact readA x hx (p2 x (readU x joint))
  exact matching m s k p6 p7 a2 p4 p5

-- 合并比接续强。每一方案都有一个上界时可接续，但也可能只允许有限添加。
-- 下式中每个 g 可以是任一有界集，或在偶数/奇数其中一侧无界的集合。
def liveSide (g : Nat → Prop) :=
  ∃ parity limit : Nat, ∀ n, g n → n ≤ limit ∨ n % 2 = parity

theorem extendNotFuse :
    Extend liveSide (fun g i => g i) ∧ ¬ Fuse liveSide (fun g i => g i) := by
  constructor
  · intro g hg i
    obtain ⟨p, b, hp⟩ := hg
    refine ⟨fun j => g j ∨ j = i, ⟨p, b+i, ?_⟩, Or.inr rfl, fun _ h => Or.inl h⟩
    intro n hn
    rcases hn with h | h
    · have := hp n h
      omega
    · omega
  · intro h
    obtain ⟨g, ⟨p,b,hp⟩, hboth⟩ := h (fun n => n % 2 = 0) (fun n => n % 2 = 1)
      ⟨0, 0, fun _ hn => .inr hn⟩ ⟨1, 0, fun _ hn => .inr hn⟩
    have a := hp (2*b+2) (hboth _ (.inl (by omega)))
    have c := hp (2*b+3) (hboth _ (.inr (by omega)))
    omega
end Merge

/- 第四部分。完全相同的活动关系能与截然不同的立法来源相容。
   两个方案都能完成所有任务。两套解释仅在外来指令/自定来源上不同。
   检验范围是此语言中的“有可行的自定方案”，没有偷换成康德自律的充分定义。 -/
namespace Contrast
open Activity
def SameGround (own : Bool → Prop) :=
  ∃ g : Bool, own g ∧ ∀ i : Bool, i = i ∧ g = g

theorem extensionUnderdeterminesSource :
    Extend (fun _ : Bool => True) (fun g i : Bool => i = i ∧ g = g) ∧
    SameGround (fun _ => True) ∧ ¬ SameGround (fun _ => False) :=
  ⟨fun g _ _ => ⟨g, trivial, ⟨rfl, rfl⟩, fun _ h => h⟩,
   ⟨true, trivial, fun _ => ⟨rfl, rfl⟩⟩, fun ⟨_, h, _⟩ => h⟩

-- 保留问题与答案之间的区别。从“采取这一探究”到“预设必要手段”的规则。
-- 只在同一反思态度内封闭，不引出实际自然。
theorem presupposeMeans {W : Type} (allowed seek fit : W → Prop)
    (undertake : Box allowed seek) (needed : ∀ w, seek w → fit w) :
    Box allowed fit :=
  localToBox (fun w => needed w) undertake

-- 另一种更强的普遍化思路：所有合格条件变换可由若干步基本变换到达。
-- 不需穷举世界，须证明同一根据在每一步仍适用。
inductive Reach {I : Type} (link : I → I → Prop) (i : I) : I → Prop where
  | start : Reach link i i
  | next {j k : I} : Reach link i j → link j k → Reach link i k

theorem invariant {I G : Type} {link : I → I → Prop} (meets : G → I → Prop)
    (i : I) (g : G) (init : meets g i) (step : ∀ j k, link j k → meets g j → meets g k)
    (all : ∀ j, Reach link i j) : ∀ j, meets g j := by
  intro j
  have r := all j
  induction r with
  | start => exact init
  | next _ edge ih => exact step _ _ edge ih

-- 凭其中一个可接续的阶段，转入固定根据的普遍性。不可在这一步更换 g。
theorem stableWitness {I G : Type} {link : I → I → Prop}
    {live : G → Prop} {meets : G → I → Prop}
    (i : I) (seed : ∃ g, live g) (ext : Extend live meets)
    (stable : ∀ g, live g → meets g i → ∀ j k, link j k → meets g j → meets g k)
    (all : ∀ j, Reach link i j) : ∃ g, live g ∧ ∀ j, meets g j := by
  obtain ⟨g, hg⟩ := seed
  obtain ⟨h, hh, hi, _⟩ := ext g hg i
  exact ⟨h, hh, invariant meets i h hi (stable h hh hi) all⟩

-- 反向检验。只按主体身份置换，不能保证跨不同处境普遍。
theorem roleOnly :
    (∀ a b c : Bool, (a = a ∧ c = true) → (b = b ∧ c = true)) ∧
    ¬ (∀ a c : Bool, a = a ∧ c = true) :=
  ⟨fun _ _ _ h => ⟨rfl, h.2⟩, fun h => Bool.false_ne_true (h true false).2⟩
end Contrast

/- 第五部分。用同一个整体活动导出局部接续。保留坐标意味着其余任务的既有效
   要求不能任意放弃。反过来若只看分支，三者甚至可以两两相容而不能共同实现。 -/
namespace Whole
open Activity
variable {I G J H : Type} {v : G → Prop} {c : G → I → Prop}
    {l : H → Prop} {r : H → J → Prop}

-- 每个局部可行方案都能由某整体方案投影而来；检验该坐标不改变要求的真值。
theorem project (pi : G → H) (embed : J → I)
    (onto : ∀ h, l h → ∃ g, v g ∧ pi g = h)
    (sound : ∀ g, v g → l (pi g))
    (exactAt : ∀ g j, c g (embed j) ↔ r (pi g) j)
    (u : Extend v c) : Extend l r := by
  intro h hh j
  obtain ⟨g,hg,eq⟩ := onto h hh
  subst h
  obtain ⟨k,hk,hit,keep⟩ := u g hg (embed j)
  exact ⟨pi k, sound k hk, (exactAt k j).mp hit,
    fun i old => (exactAt k i).mp (keep (embed i) ((exactAt g i).mpr old))⟩

-- 同一整体方案覆盖三张有限要求表，三域所见必须是这一方案的投影。
theorem jointThree {B P R : Type}
    (t : B → I) (p : P → I) (a : R → I)
    (seed : ∃ g, v g) (u : Extend v c)
    (xs : List B) (ys : List P) (zs : List R) :
    ∃ g, v g ∧ Covers (fun k i => c k (t i)) g xs ∧
      Covers (fun k i => c k (p i)) g ys ∧ Covers (fun k i => c k (a i)) g zs := by
  obtain ⟨g,hg,tx⟩ := finiteJoint seed u (xs.map t)
  obtain ⟨h,hh,py,hg'⟩ := finiteFrom u (ys.map p) g hg
  obtain ⟨k,hk,az,kh⟩ := finiteFrom u (zs.map a) h hh
  refine ⟨k,hk,?_,?_,?_⟩
  · exact fun i hi => kh _ (hg' _ (tx _ (List.mem_map.mpr ⟨i,hi,rfl⟩)))
  · exact fun i hi => kh _ (py _ (List.mem_map.mpr ⟨i,hi,rfl⟩))
  · exact fun i hi => az _ (List.mem_map.mpr ⟨i,hi,rfl⟩)

-- 每种运用只有一项测试。选定任何两域都能同取一个 g。
-- 每个 g 却恰好漏掉以自己的编号命名的那一域。
theorem localNotGlobal :
    (∀ i : Three, Extend (fun _ : Three => True) (fun g (_ : Unit) => g ≠ i)) ∧
    (∀ i j : Three, ∃ g : Three, g ≠ i ∧ g ≠ j) ∧
    ¬ Extend (fun _ : Three => True) (fun g i => g ≠ i) := by
  refine ⟨?_, pairwiseNotJoint.1, ?_⟩
  · intro i _ _ _
    obtain ⟨g, hi, _⟩ := pairwiseNotJoint.1 i i
    exact ⟨g, trivial, hi, fun _ _ => hi⟩
  · intro u
    obtain ⟨g,_,cov⟩ := finiteJoint ⟨Three.a,trivial⟩ u [.a,.b,.c]
    apply pairwiseNotJoint.2
    exact ⟨g, fun i => cov i (by cases i <;> simp)⟩

-- 当总要求可穷举，接续与存在一个共同方案等价。此时不可拿 U 无代价地证明统一。
theorem finiteIff (xs : List I) (all : ∀ i, i ∈ xs) :
    ((∃ g, v g) ∧ Extend v c) ↔ (∃ g, v g ∧ ∀ i, c g i) := by
  constructor
  · rintro ⟨seed,step⟩
    obtain ⟨g,hg,h⟩ := finiteJoint seed step xs
    exact ⟨g,hg,fun i => h i (all i)⟩
  · rintro ⟨g,hg,h⟩
    exact ⟨⟨g,hg⟩,fun _ _ i => ⟨g,hg,h i,fun j _ => h j⟩⟩

-- 一条更强但有构造内容的途径。T、R、P 是把同一状态按三类要求重新规定的操作。
-- 只要求后来的操作保留前面已经固定的部分。结论指三个操作有共同不动点。
def Idem (T : G → G) := ∀ x, T (T x) = T x
def Keeps (R T : G → G) := ∀ x, T x = x → T (R x) = R x
def Commutes (T R : G → G) := ∀ x, T (R x) = R (T x)

theorem compose (T R P : G → G) (it : Idem T) (ir : Idem R) (ip : Idem P)
    (rt : Keeps R T) (pt : Keeps P T) (pr : Keeps P R) (x : G) :
    let z := P (R (T x)); T z = z ∧ R z = z ∧ P z = z :=
  ⟨pt _ (rt _ (it x)), pr _ (ir (T x)), ip (R (T x))⟩

theorem commuteKeeps (T R : G → G) (c : Commutes T R) : Keeps R T := by
  intro x h
  exact (c x).trans (congrArg R h)

-- 三个操作各自幂等，两两都有共同不动点，却没有三者的共同不动点。
open Three
def fixT : Three → Three | .a => .b | i => i
def fixR : Three → Three | .b => .c | i => i
def fixP : Three → Three | .c => .a | i => i

theorem idemNotEnough :
    Idem fixT ∧ Idem fixR ∧ Idem fixP ∧
    (∃ x, fixT x = x ∧ fixR x = x) ∧ (∃ x, fixT x = x ∧ fixP x = x) ∧
    (∃ x, fixR x = x ∧ fixP x = x) ∧
    ¬ ∃ x, fixT x = x ∧ fixR x = x ∧ fixP x = x := by
  refine ⟨?_,?_,?_,⟨Three.c,rfl,rfl⟩,⟨Three.b,rfl,rfl⟩,⟨Three.a,rfl,rfl⟩,?_⟩
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · rintro ⟨i, hi⟩
    rcases hi with ⟨ht,hr,hp⟩
    cases i <;> first | cases ht; done | cases hr; done | cases hp; done

-- 只令最终的实践操作保留前两项。它们在前一阶段可以一起成立。
-- 每一个条件都只约束某个操作在另一个操作不动点上的行为。
theorem triangular (T R P : G → G) (it : Idem T) (ir : Idem R) (ip : Idem P)
    (rt : Keeps R T) (both : ∀ y, T y = y → R y = y → T (P y) = P y ∧ R (P y) = P y)
    (x : G) : let z := P (R (T x)); T z = z ∧ R z = z ∧ P z = z := by
  have old := both _ (rt _ (it x)) (ir (T x))
  exact ⟨old.1, old.2, ip _⟩

-- 用同一族操作产生接续，不把已经圆满的状态作前提。
theorem generate (op : I → G → G) (idem : ∀ i, Idem (op i))
    (keeps : ∀ i j, Keeps (op i) (op j)) :
    Extend (fun _ => True) (fun x i => op i x = x) := by
  intro x _ i
  exact ⟨op i x, trivial, idem i x, fun j h => keeps i j x h⟩

-- 顺序保持足够，无须任意调换操作。A 使 a 变 b，B 又使 b 变 c。
theorem oneWay :
    Keeps fixR fixT ∧ ¬ Keeps fixT fixR ∧ ¬ Commutes fixT fixR := by
  constructor
  · intro i h
    cases i
    · cases h
    · rfl
    · rfl
  · constructor
    · intro h
      have w := h a rfl
      cases w
    · intro h
      have w := h a
      cases w
end Whole
end KantActivity
