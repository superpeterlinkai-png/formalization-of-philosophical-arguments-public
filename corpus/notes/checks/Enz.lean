import PhilosophyLean.HegelLogicSystem
import PhilosophyLean.HegelSyllogism

namespace Recheck.Enz
open PhilosophyLean.HegelEncyclopedia Introduction LogicEntry

-- @939 若每一门特殊科学的内容都是同一理念在本领域的一个规定，认识该规定也要在它自身中认识越出这一领域的过渡，那么有关该内容的认识同时指向本门的对象和它向更高领域的过渡。|第 18 节附释所说「流动的环节」是两步的联系。higher 指原文的更高领域。
theorem aScienceAndTheTransitionInItsOwnContent {I F : Type}
    (content flowing : I → F → Prop) (higher transition : F → F → Prop)
    (inContent : I → F → F → Prop)
    (moment : ∀ i f, content i f → flowing i f)
    (out : ∀ i f, flowing i f → ∃ g, higher f g ∧ inContent i f g)
    (into : ∀ i f g, inContent i f g → transition f g)
    (i : I) (f : F) (h : content i f) :
    ∃ g, content i f ∧ higher f g ∧ transition f g ∧ inContent i f g := by
  obtain ⟨g,r,t⟩ := out i f (moment i f h)
  exact ⟨g,h,r,into i f g t,t⟩

-- @972 若对每个有条件者都继续用同一种解释，那么所举的条件本身又须由另一项来说明。在相接的两次说明中，两项条件都还是有条件者。|按第 62 节说明所述雅可比的立场。「继续解释」另列为前提。相邻两项各有别，未要求前后所有项互异。
theorem explainingTheCondition {X : Type}
    (explained conditioned unconditioned : X → Prop) (conditionOf : X → X → Prop)
    (other : ∀ x, explained x → ∃ y, conditionOf y x ∧ y ≠ x)
    (itself : ∀ x y, conditionOf y x → conditioned y)
    (independent : ∀ y, unconditioned y → ¬conditioned y)
    (further : ∀ y, conditioned y → explained y)
    (x : X) (h : explained x) :
    ∃ y z, conditionOf y x ∧ y ≠ x ∧ conditioned y ∧
      conditionOf z y ∧ z ≠ y ∧ conditioned z ∧ ¬unconditioned z := by
  have each := DirectKnowledge.conditionedConditions X explained conditioned unconditioned
    conditionOf other itself independent
  obtain ⟨y,dep,ne,cond⟩ := (each x h).1
  obtain ⟨next,none⟩ := each y (further y cond)
  obtain ⟨z,dep',ne',cond'⟩ := next
  exact ⟨y,z,dep,ne,cond,dep',ne',cond',fun u => none ⟨z,dep',u⟩⟩

-- @980 在第 76 节所述的两种立场中，神的表象同存在不可分，外在感性事物的存在却可同其本质分开。在此前提下，同一项不能同时按这两种规定来取。|这里对读黑格尔概括的第 2、3 点。关于神的条件取自他对直接知识和笛卡尔哲学的转述。
theorem inseparabilityAndContingentExistence {X : Type}
    (divine externalThing contingent separable necessary : X → Prop)
    (god : ∀ x, divine x → necessary x)
    (external : ∀ x, externalThing x → contingent x)
    (mayBeSeparated : ∀ x, contingent x → separable x)
    (inseparable : ∀ x, necessary x → ¬separable x) :
    ∀ x, divine x → ¬externalThing x := by
  have distinction := LogicEntry.theContingentExistenceOfExternalThings X
    externalThing contingent separable necessary external mayBeSeparated inseparable
  exact fun x h e => (distinction x e).2.2 (god x h)

-- @985 若知性逻辑是从思辨逻辑中略去辩证和积极理性的方面所得，那么在每一个逻辑内容上，略去的都有原来属于它的规定，保留下来的也仍是它的一面。|第 79 节规定三面同属各个逻辑实项。第 82 节说明第三点写出省略的内容。
theorem retainingOnlyTheUnderstanding {C D : Type}
    (logical : C → Prop) (contains retained : C → D → Prop)
    (understanding dialectic speculative : D)
    (sides : ∀ c, logical c →
      contains c understanding ∧ contains c dialectic ∧ contains c speculative)
    (keeps : ∀ c, logical c → retained c understanding)
    (omits : ∀ c, logical c → ¬retained c dialectic ∧ ¬retained c speculative) :
    ∀ c, logical c → (∃ d, contains c d ∧ retained c d) ∧
      (contains c dialectic ∧ ¬retained c dialectic) ∧
      (contains c speculative ∧ ¬retained c speculative) := by
  intro c h
  obtain ⟨u,d,s⟩ := sides c h
  obtain ⟨nd,ns⟩ := omits c h
  exact ⟨⟨understanding,u,keeps c h⟩,⟨d,nd⟩,s,ns⟩

-- @987 若否定彼此对立规定的结果包含它们，而不同规定在同一个统一中使它成为具体的，这一结果的统一就是具体的。|把第 82 节说明第一点所说结果中的保留，用在第二点所说的具体思想上。对立规定有别是明确条件。
theorem concreteUnityOfDistinctDeterminations {R D : Type}
    (negates contains : R → D → Prop) (opposed : D → D → Prop)
    (concrete : R → Prop)
    (keeps : ∀ r d, negates r d → contains r d)
    (distinct : ∀ d e, opposed d e → d ≠ e)
    (unity : ∀ r, (∃ d e, contains r d ∧ contains r e ∧ d ≠ e) → concrete r)
    (r : R) (a b : D) (oa : opposed a b) (ha : negates r a) (hb : negates r b) :
    contains r a ∧ contains r b ∧ concrete r := by
  have one := keeps r a ha
  have two := keeps r b hb
  exact ⟨one,two,unity r ⟨a,b,one,two,distinct a b oa⟩⟩

-- @989 当有的展开达到总体时，直接性被扬弃。若质和量的统一在自己的否定中恢复，以这样的恢复和直接性的扬弃为自我中介的条件，则这一统一既表现了有的深入，也有了本质的规定。|合读第 84 节的预告和第 110、111 节的过渡。恢复、达到总体两项分别列明。
theorem theDeepeningOfBeingAtTheEndOfMeasure {S : Type}
    (advance unfolds deepens totality sublated restored mediated essence : S → Prop)
    (twoSides : ∀ s, advance s → unfolds s ∧ deepens s)
    (whole : ∀ s, unfolds s → totality s → sublated s)
    (middle : ∀ s, restored s → sublated s → mediated s)
    (passes : ∀ s, mediated s → essence s)
    (s : S) (a : advance s) (all : totality s) (back : restored s) :
    deepens s ∧ sublated s ∧ mediated s ∧ essence s := by
  obtain ⟨out,into⟩ := twoSides s a
  have lost := whole s out all
  have self := middle s back lost
  exact ⟨into,lost,self,passes s self⟩

-- @990 若首项本身是单纯的自身关系，第三项从差别返回这种关系，两者便都适合充当绝对者的定义。还能指出第三项从哪一差别返回。|第 85 节的「返回」在这里另以差别为其出发点。第 87 节说明另有「第二个定义」的说法。
theorem theDifferenceFromWhichTheThirdReturns {D : Type}
    (simple definesAbsolute : D → Prop) (returnsFrom : D → D → Prop)
    (inDifference : D → Prop)
    (returns : ∀ d m, returnsFrom d m → simple d ∧ inDifference m)
    (definition : ∀ d, simple d → definesAbsolute d)
    (first third : D) (start : simple first) (back : ∃ m, returnsFrom third m) :
    definesAbsolute first ∧ definesAbsolute third ∧
      ∃ m, inDifference m ∧ returnsFrom third m := by
  obtain ⟨m,h⟩ := back
  obtain ⟨s,d⟩ := returns third m h
  exact ⟨definition first start,definition third s,m,d,h⟩

-- @991 对「我等于我」和「理智直观」分别施用第 86 节的条件。若它们各按含有中介或纯粹直接来取，而且各要作为第一开端，那么两者都得按直接的有来取。|结论说纯粹直接的读法。把这两种形式当作第一开端是文中讨论的提议。
theorem twoExpressionsTakenImmediately {F : Type}
    (mediated beginning immediate pureBeing : F → Prop) (presupposes : F → F → Prop)
    (prior : ∀ f, mediated f → ∃ a, presupposes f a)
    (first : ∀ f, beginning f → ∀ a, ¬presupposes f a)
    (pure : ∀ f, immediate f → pureBeing f)
    (identity intellectualIntuition : F)
    (self : mediated identity ∨ immediate identity)
    (intuition : mediated intellectualIntuition ∨ immediate intellectualIntuition)
    (a : beginning identity) (b : beginning intellectualIntuition) :
    (immediate identity ∧ pureBeing identity) ∧
    (immediate intellectualIntuition ∧ pureBeing intellectualIntuition) := by
  obtain ⟨excluded,being⟩ := BeingEntry.whyMediatedFormsPresupposeABeginning
    F mediated beginning immediate pureBeing presupposes prior first pure
  have each (x : F) (h : mediated x ∨ immediate x) (k : beginning x) :
      immediate x ∧ pureBeing x :=
    ⟨h.elim (fun m => False.elim (excluded x m k)) id,being x h k⟩
  exact ⟨each _ self a,each _ intuition b⟩

-- @995 若同一结果分别从有和无中分析出来，而某项规定在它的明示内容之内，那么该规定为两端共有，不能充任一端独具的区别。|第 88 节说明第一点把「包含」同「已设定」区分开。结论只论这一项明示的规定。
theorem anExplicatedDeterminationBelongsToBoth {C D : Type}
    (contains explicit : C → D → Prop) (step : C → C → Prop)
    (analytic : ∀ c r d, step c r → explicit r d → contains c d)
    (being nothing result : C) (a : step being result) (b : step nothing result)
    (d : D) (h : explicit result d) :
    (contains being d ∧ contains nothing d) ∧
      ¬((contains being d ∧ ¬contains nothing d) ∨ (contains nothing d ∧ ¬contains being d)) := by
  have common := (DeterminateBeing.puttingWhatTheConceptContains C D contains explicit step
    analytic).1 being nothing result a b d h
  refine ⟨common,?_⟩
  rintro (⟨_,no⟩ | ⟨_,no⟩)
  · exact no common.2
  · exact no common.1

-- @1058 正重量不变且初始体积为正时，严格扩张使新体积也为正，并使新比重严格较小。|正分母时用交叉积比较新旧两个比值。这个推断没有假设加热必然使体积增大。
theorem lowerAfterExpansion {w v z : Nat} (hw : 0 < w) (hv : 0 < v) (h : v < z) :
    0 < z ∧ w * v < w * z ∧ ¬ EqualDensity w v w z := by
  exact ⟨Nat.lt_trans hv h,Nat.mul_lt_mul_of_pos_left h hw,expansionAltersDensity hw h⟩

-- @1076 若子女的服从以成为自由的人所需的教养为内容，这内容既是其义务也是其权利。父母一方与此相应的教养义务随之有了具体对象。|第 486 节附释以子女的服从和受教养的权利为例。父母须提供教养，是把这里的权利放回家庭关系时补出的条件。
theorem theRightToAnEducation {P C : Type}
    (right duty freedomIn : P → C → Prop) (parentOf : P → P → Prop)
    (mustEducate : P → P → Prop)
    (asExisting : ∀ p c, right p c ↔ freedomIn p c)
    (asWilled : ∀ p c, duty p c ↔ freedomIn p c)
    (education : C) (child : P) (obedience : duty child education)
    (correlate : ∀ p c, parentOf p c → right c education → mustEducate p c) :
    right child education ∧ ∀ p, parentOf p child → mustEducate p child := by
  have childRight := ((oneContentAsRightAndDuty P C right duty freedomIn
    asExisting asWilled child).1 education).mpr obedience
  exact ⟨childRight,fun p rel => correlate p child rel childRight⟩

-- @1086 若有个人所需的一项物品在社会上可得，个人却没有取得它的能力，而满足这项需要必须取得此物，那么这个人没有得到所需之物，需要也未获满足。|第 533 节所列的偶然因素包括需要的变化、地理环境和与其他民族的联系。这里单取它最后一项，个人从普遍财富中为自己取得财物的能力有条件。
theorem theAbilityToAcquireFromCommonWealth {P G : Type}
    (available : G → Prop) (needs canAcquire obtains : P → G → Prop)
    (satisfaction : P → Prop)
    (throughAcquisition : ∀ p g, needs p g → satisfaction p → obtains p g)
    (ability : ∀ p g, obtains p g → canAcquire p g)
    (gap : ∃ p g, available g ∧ needs p g ∧ ¬canAcquire p g) :
    ∃ p g, available g ∧ needs p g ∧ ¬obtains p g ∧ ¬satisfaction p := by
  obtain ⟨p,g,wealth,need,lacks⟩ := gap
  have missing : ¬obtains p g := fun h => lacks (ability p g h)
  exact ⟨p,g,wealth,need,missing,fun h => missing (throughAcquisition p g need h)⟩

-- @1104 若理智的现实活动是生命，而神就是这种活动，且这种活动自身就是永恒的生命，那么神具有生命，且这生命永恒。|此处读第 577 节之后另页所引亚里士多德希腊文末段。1830 年本第 600 页与 GW 20 第 572 页题 XI. 7，通行本卷次为《形而上学》Λ 7，即 XII. 7。
theorem lifeInTheActivityOfIntellect {X : Type}
    (activityOfIntellect life eternalLife : X → Prop)
    (actuality : ∀ x, activityOfIntellect x → life x)
    (eternal : ∀ x, activityOfIntellect x → life x → eternalLife x)
    (god activity : X) (thisActivity : activityOfIntellect activity)
    (identity : god = activity) :
    life god ∧ eternalLife god := by
  have lives := actuality activity thisActivity
  exact identity.symm ▸ (show life activity ∧ eternalLife activity from
    ⟨lives,eternal activity thisActivity lives⟩)

-- @1132 同以一年若干等份计，能精确写出半、四分之三和五分之四时，份数必为二十的倍数，反之也成立。原例的四个年数在二十分格上依次为五十、五十五、五十六、六十。|分格是为逐项复核原例所选的度量。把金额从年数中分开，未作罚金与刑期的换算。
theorem originalFractions (n : Nat) :
    ((∃ a b c : Nat, 2*a = n ∧ 4*b = 3*n ∧ 5*c = 4*n) ↔ 20 ∣ n) ∧
    (2*50 = (2*2+1)*20 ∧ 4*55 = (4*2+3)*20 ∧ 5*56 = (5*2+4)*20 ∧ 60 = 3*20) := by
  constructor
  · constructor
    · rintro ⟨a,b,c,ha,hb,hc⟩
      omega
    · rintro ⟨k,rfl⟩
      exact ⟨10*k,15*k,16*k,by omega⟩
  · decide

-- @1132 第 529 节所列二年半、二年又四分之三、二年又五分之四都可在其上与三年之间再细分。任给一个低于三年的年数，还能在它和三年之间按递增次序接连取出两个年数。|以有理数为可细分的年数。这里引入分母不同的两个分数，以交叉积严格比较。立法结束细分，仍须决定究竟取哪个数。
theorem theThreeTermsAndFurtherDistinctions :
    (0 < (2:Nat) ∧ 5 < 3*2) ∧ (0 < (4:Nat) ∧ 11 < 3*4) ∧
    (0 < (5:Nat) ∧ 14 < 3*5) ∧
    (∀ a b : Nat, 0 < b → a < 3*b →
      ∃ c d e f : Nat, 0 < d ∧ 0 < f ∧ a*d < c*b ∧ c*f < e*d ∧ e < 3*f) := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro a b hb lt
  obtain ⟨c,d,p,first,s⟩ := ThroughTheSystem.furtherSubdivisionOfTheTerm a b hb lt
  obtain ⟨e,f,q,second,t⟩ := ThroughTheSystem.furtherSubdivisionOfTheTerm c d p s
  exact ⟨c,d,e,f,p,q,first,second,t⟩

-- @1148 若「绝对者」和神作为定义中的主词都还只是未规定的基底，同一谓词加到这两个主词上，说出的思想规定相同。|依第 85 节把绝对者取作思想形式中的神。限定在这种形而上学定义，不把这一结论推广到主词已有规定的全部判断。
theorem theSubstrateOfAMetaphysicalDefinition {S P D : Type}
    (subject : S → D → Prop) (predicate : P → D → Prop)
    (statement : S → P → D → Prop) (indeterminate : S → Prop)
    (parts : ∀ s p d, statement s p d ↔ subject s d ∨ predicate p d)
    (none : ∀ s, indeterminate s → ∀ d, ¬subject s d)
    (absolute god : S) (a : indeterminate absolute) (b : indeterminate god) :
    ∀ p d, statement absolute p d ↔ statement god p d := by
  have same := BeingEntry.thePredicateExpressesTheMetaphysicalDefinition
    S P D subject predicate statement indeterminate parts none
  exact fun p d => (same absolute a p d).trans (same god b p d).symm

open PhilosophyLean.HegelSyllogism

def inferences : Grounding → Nat
  | .immediate => 0
  | .inference l r => 1 + inferences l + inferences r

-- @1155 在这种双前提的有限根据树中，未再推证的直接前提出现次数总比推论次数多一。|相同前提若在两支出现要数两次。若允许共享子证的图，应另行计算。
theorem immediatePremisesAndInferences (t : Grounding) :
    outstanding t = inferences t + 1 := by
  induction t with
  | immediate => rfl
  | inference _ _ ih jh =>
    simp only [outstanding,inferences,ih,jh]
    omega

end Recheck.Enz

namespace Recheck.Enz.Orbit

-- X, B are full axes. L is the full latus rectum. T is the period.
-- The squared area relation used in I.XV is an input here.
def areaRelation (x b l t y d m u : Nat) : Prop :=
  (x*b)*(x*b)*(m*(u*u)) = (y*d)*(y*d)*(l*(t*t))

-- @1055 两椭圆的长轴、短轴、通径、周期分别以自然数 x、b、l、t 和 y、d、m、u 表示。若 l、m 为正且 b²=xl、d²=ym，则面积比例式 (xb)²mu²=(yd)²lt² 等价于 x³u²=y³t²。|通径与面积速度的关系来自命题十四及等时扫过面积的比较。这里只算最后一步。
theorem periodLaw {x b l t y d m u : Nat} (hl : 0 < l) (hm : 0 < m)
    (hb : b*b = x*l) (hd : d*d = y*m) :
    areaRelation x b l t y d m u ↔ x*x*x*(u*u) = y*y*y*(t*t) := by
  have factor (a c h k v : Nat) (e : c*c = a*h) :
      (a*c)*(a*c)*(k*(v*v)) = a*a*a*(v*v)*(h*k) := by
    calc
      _ = (a*a)*(c*c)*(k*(v*v)) := by ac_rfl
      _ = _ := by rw [e]; ac_rfl
  unfold areaRelation
  rw [factor x b l m u hb, factor y d m l t hd, Nat.mul_comm m l]
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hl hm), fun h => congrArg (· * (l*m)) h⟩

-- Positive rational distance u/v, written without truncated subtraction or division.
def solution (q a b : Nat) : Prop :=
  ∃ u v : Nat, 0 < u ∧ 0 < v ∧ a*u + q*v = b*u

theorem scale {q a b : Nat} (hq : 0 < q) : solution q a b ↔ a < b := by
  constructor
  · rintro ⟨u,v,_,hv,h⟩
    have e : a*u < b*u := by
      rw [← h]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos hq hv)
    exact Nat.lt_of_mul_lt_mul_right e
  · intro h
    refine ⟨q,b-a,hq,Nat.sub_pos_of_lt h,?_⟩
    rw [Nat.mul_comm q, ← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt h)]

-- @1055 设自然数 p、l 均为正，令通径为 l，临界值为 c。方程 lu+lpv=cu 有正整数解当且仅当 l<c，方程 cu+lpv=lu 有正整数解当且仅当 c<l。两式都无正整数解当且仅当 l=c。|牛顿判定圆锥曲线种类还用焦点的位置以及极限图形。缺少有限解本身没有构造抛物线。
theorem conics {p l c : Nat} (hp : 0 < p) (hl : 0 < l) :
    (solution (l*p) l c ↔ l < c) ∧ (solution (l*p) c l ↔ c < l) ∧
    (¬solution (l*p) l c ∧ ¬solution (l*p) c l ↔ l = c) := by
  have q := Nat.mul_pos hl hp
  refine ⟨scale q,scale q,?_⟩
  rw [scale q, scale q]
  omega

-- @1055 设自然数 p、w 为正，通径 l 满足 lw²=2pv²。则 l 小于 4p 当且仅当 v² 小于 2w²，l 大于 4p 当且仅当 v² 大于 2w²。|已假定推论二的速度比，取非零距离和非零参照速度。没有把平方律直接用于瞬时半径。
theorem speed {p l w v : Nat} (hp : 0 < p) (hw : 0 < w)
    (h : l*(w*w) = 2*p*(v*v)) :
    (l < 4*p ↔ v*v < 2*(w*w)) ∧ (4*p < l ↔ 2*(w*w) < v*v) := by
  have e : 4*p*(w*w) = 2*p*(2*(w*w)) := by
    change (2*2)*p*(w*w) = _
    ac_rfl
  have h₂ : 0 < 2*p := by omega
  constructor
  · rw [← Nat.mul_lt_mul_right (Nat.mul_pos hw hw), h,e,Nat.mul_lt_mul_left h₂]
  · rw [← Nat.mul_lt_mul_right (Nat.mul_pos hw hw), h,e,Nat.mul_lt_mul_left h₂]

-- @1055 在圆周速度给出通径二倍于距离的情形，取正确的四倍，解的距离正等于原距离。若只取二倍就没有正的有限解。|检验 1687 年初版第 60 页推论一第一行比例中的漏项。该页紧接着的顶点比例已用四倍。
theorem vertex {p : Nat} (hp : 0 < p) :
    solution (2*p*p) (2*p) (4*p) ∧ ¬ solution (2*p*p) (2*p) (2*p) ∧
    (∀ u v : Nat, 2*p*u + 2*p*p*v = 4*p*u → u = p*v) := by
  have h₂ : 0 < 2*p := by omega
  refine ⟨⟨p,1,hp,by decide,?_⟩,?_,?_⟩
  · rw [Nat.mul_one, ← Nat.add_mul]
    exact congrArg (· * p) (by omega)
  · rw [scale (Nat.mul_pos h₂ hp)]
    omega
  · intro u v h
    have hi : 4*p = 2*p + 2*p := by omega
    rw [hi,Nat.add_mul, Nat.mul_assoc (2*p) p v] at h
    exact (Nat.mul_left_cancel h₂ (Nat.add_left_cancel h)).symm

-- @1055 任给自然数 v，有 v²×2²=2×2×v²。另对方程 au+qw=bu，取 (q,a,b) 为 (2,1,8)、(8,4,8)、(18,8,9) 时各有正整数解 (u,w)，取 (16,8,8) 时无正整数解。|这三例只检验严格不等式。速度平方为圆周速度平方两倍时的等号由上式核对。
theorem threeSpeeds :
    (∀ v : Nat, (v*v)*(2*2) = 2*2*(v*v)) ∧
    solution (1*2) 1 8 ∧ solution (4*2) 4 8 ∧ solution (9*2) 8 9 ∧
    ¬solution (8*2) 8 8 := by
  exact ⟨fun _ => Nat.mul_comm _ _, (scale (by decide)).mpr (by decide),
    (scale (by decide)).mpr (by decide), (scale (by decide)).mpr (by decide),
    fun h => Nat.lt_irrefl 8 ((scale (by decide)).mp h)⟩

end Recheck.Enz.Orbit
