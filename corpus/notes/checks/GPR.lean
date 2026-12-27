import PhilosophyLean.HegelSpiritRight

namespace Recheck.GPR
open PhilosophyLean.Spirit PhilosophyLean.RightDevelopment
open Execution Choice Personality Property Contract Wrong Morality Intention Conscience EthicalLife

-- @1163 若同一人有两个不同内容可自设，则可从同一空位分别设定它们再撤回。两条路的每一步都合法，终点相同，是否曾设第一项的答案不同。|两条都恰经两步。反例不再需要随手删去某次经历。
theorem twoDecisions {A X : Type} {can : A → X → Prop} (a : A) (x y : X)
    (hx : can a x) (hy : can a y) (different : x ≠ y) :
    let empty : Will A X := ⟨a,none⟩
    let w : Will A X := ⟨a,some x⟩
    let u : Will A X := ⟨a,some y⟩
    Volition can empty w ∧ Volition can w empty ∧
    Volition can empty u ∧ Volition can u empty ∧
    Retains (· = w) ⟨[empty,w],empty⟩ ∧ ¬Retains (· = w) ⟨[empty,u],empty⟩ := by
  intro empty w u
  refine ⟨.posit _ _ hx,.withdraw w,.posit _ _ hy,.withdraw u,
    Or.inr ⟨w,List.Mem.tail _ (.head _),rfl⟩,?_⟩
  have ne : empty ≠ w := fun h => nomatch (congrArg Will.content h : none = some x)
  have nu : u ≠ w := fun h => different (Option.some.inj (congrArg Will.content h.symm))
  rintro (h | ⟨v,h,rfl⟩)
  · exact ne h
  · simp [ne.symm,nu.symm] at h

-- @1202 即使各约定都到期且任一时点至多有一份约定仍有效，一份接一份也可以使全部工作时刻都受约束。|增加同一时间不得重叠的条件，仍不足以替代对全过程的审查。
theorem serialGrants :
    ∃ grant : Nat → Nat → Prop,
      (∀ i, ∃ n, ∀ t, n ≤ t → ¬ grant i t) ∧
      (∀ t, ∃ i, grant i t ∧ ∀ j, grant j t → j = i) := by
  refine ⟨Eq,fun i => ⟨i+1,fun t h => ?_⟩, fun t => ⟨t,rfl,fun _ h => h⟩⟩
  omega

def follows {X : Type} (r : X → X → Prop) (start : X) : List X → X → Prop
  | [], last => r start last
  | u :: us, last => r start u ∧ follows r u us last

-- @1240 两位行动者可从同一点各经两步达到同一未先满足的目的。即使严格检查两段记录内每一步，仅凭终点仍判不出是不是第一人做的。|另一个行动者有自己的可行路径。没有把空白记录直接当作替代行动。
theorem twoCompletePaths :
    ∃ (r : Bool → Nat → Nat → Prop) (goal : Nat → Prop) (a b : History Nat),
      ¬ goal 0 ∧ a.result = b.result ∧ goal a.result ∧
      follows (r false) 0 a.earlier a.result ∧ follows (r true) 0 b.earlier b.result ∧
      ¬follows (r false) 0 b.earlier b.result := by
  refine ⟨fun i x y =>
    (x = 0 ∧ y = if i then 2 else 1) ∨ (x = (if i then 2 else 1) ∧ y = 3),
    (· = 3), ⟨[1],3⟩, ⟨[2],3⟩,?_⟩
  simp [follows]

-- @1267 在两人之间可有一次依契约的转让，各证据来源都按同一规则作判断。每一来源支持某人恰好因为转让后持有栏记着此人。各来源都支持 false，唯一有证据支持的也是 false，产权栏却记 true，故据此判的权利人同产权记载不合。|双方已完成权属转让而尚未交付时，旧持有人与新权利人不同。错误按本书对约定效力的解释判定。
theorem oneAnswerWrong :
    ∃ (h : Holding Bool) (d : Pact Bool) (k : Holding Bool) (cite : Bool → Bool → Prop),
      Transfer h d k ∧ (∀ i b, cite i b ↔ k.hands = some b) ∧
      (∀ i, cite i false) ∧ (∀ j, Defensible cite j ↔ j = false) ∧
      k.title = some true ∧ ¬Resolves k (Defensible cite) := by
  let h : Holding Bool := ⟨some false,some false⟩
  let d : Pact Bool := ⟨false,true,fun _ => True,True,True⟩
  let cite : Bool → Bool → Prop := fun _ b => h.hands = some b
  have valid : Valid h d := ⟨rfl,⟨trivial,trivial,trivial⟩,trivial⟩
  refine ⟨h,d,stipulate h d,cite,.contract valid,fun _ _ => Iff.rfl,
    fun _ => rfl,?_,rfl,?_⟩
  · intro j
    constructor
    · rintro ⟨_,e⟩
      exact (Option.some.inj e).symm
    · rintro rfl
      exact ⟨false,rfl⟩
  · intro judge
    have bad := (judge false).mp ⟨false,rfl⟩
    exact Bool.false_ne_true (Option.some.inj bad).symm

-- @1267 如果每一个被引用的理由所支持者都确实符合独立判准，那么能找到理由的回答才有这一保证。反过来这种保证恰要求每一项支持都可靠。|结论没有凭人数或名望赋予理由可靠性，也未要求没有记载的答案一定错。
theorem defensibleAndSound {I : Type} (cite : I → Bool → Prop) (correct : Bool → Prop) :
    (∀ b, Defensible cite b → correct b) ↔ (∀ i b, cite i b → correct b) := by
  constructor
  · exact fun h i b c => h b ⟨i,c⟩
  · rintro h b ⟨i,c⟩
    exact h i b c

open PublicFaith

-- @1382 只保留两项相符的情形，世俗与信仰各可读出同一内容，原先给定的共同项却读不出它。|以三元组的子类型明确删去交叉组合。两个领域若相互制约，须重新查验可行组合。
theorem correlated :
    let X := {w : Unit × Bool × Bool // w.2.1 = w.2.2}
    let content := fun w : X => w.val.2.1 = true
    Expresses (fun w : X => civilView w.val) content ∧
    Expresses (fun w : X => faithView w.val) content ∧
    ¬Expresses (fun w : X => w.val.1) content := by
  intro X content
  refine ⟨⟨fun p => p.2 = true,fun _ => Iff.rfl⟩,⟨fun p => p.2 = true,?_⟩,?_⟩
  · intro w
    exact iff_of_eq (congrArg (fun b => b = true) w.property.symm)
  · exact lost_distinction (a := ⟨((),true,true),rfl⟩)
      (b := ⟨((),false,false),rfl⟩) rfl rfl Bool.false_ne_true

-- @1385 若另许从两者皆无先到有自觉却无权利，则即使保留先有自觉的要求，也有一条路到达两者俱有。|只添这一步。检验原必要条件的依赖，未主张历史上发生过这一步。
theorem otherWay :
    Develops (fun s t => Recognition true s t ∨ (s = (false,false) ∧ t = (false,true)))
      (false,false) (true,true) :=
  .advance (.advance .start (.inr ⟨rfl,rfl⟩)) (.inl (.grant true (.inr rfl)))

-- @1385 不要求事先自觉时，从既无授权又无自觉可走到已获授权而尚无自觉，再走到两者俱全。从已获授权而尚无自觉出发，也有逐步合规、无限延续且始终保持该状态的历程。|等待没有期限。可达和必经的区分同时在同一规则中验证。
theorem delayed :
    Recognition false (false,false) (true,false) ∧
    Recognition false (true,false) (true,true) ∧
    ∃ h : Nat → Bool × Bool, h 0 = (true,false) ∧
      ∀ t, Recognition false (h t) (h (t+1)) ∧ (h t).1 = true ∧ (h t).2 = false :=
  ⟨.grant false (.inl rfl),.acquire,fun _ => (true,false),rfl,fun _ => ⟨.wait _,rfl,rfl⟩⟩

-- @1411 若每桩未达协议却得到裁决的争执都诉诸战争，且争执全未达成协议，那么只要有一桩得到裁决，就有一桩既得到裁决又诉诸战争。|以争执为单位对齐条件。没有从未达协议单独推出得到裁决，也未从战争反推一定能裁决。
theorem warIfDecided {D : Type} (agree decide war : D → Prop)
    (only : ∀ d, ¬ agree d → decide d → war d)
    (impasse : ∀ d, ¬ agree d) (settled : ∃ d, decide d) :
    ∃ d, decide d ∧ war d := by
  obtain ⟨d,h⟩ := settled
  exact ⟨d,h,only d (impasse d) h⟩

-- @1411 可以安排两桩争执都未达协议。任何一桩若未达协议却得到裁决，必经战争。其中有一桩得到裁决且经过战争，另有一桩既未裁决也未经过战争。|每桩只记当前给定的结果，尚未交代将来会如何。保留一桩确经战争决定的争执，使「只有」条件有实例。
theorem openDispute :
    ∃ agree decide war : Bool → Prop,
      (∀ d, ¬agree d → decide d → war d) ∧
      (∀ d, ¬agree d) ∧
      (∃ d, decide d ∧ war d) ∧
      (∃ d, ¬decide d ∧ ¬war d) :=
  ⟨fun _ => False,fun d => d = true,fun d => d = true,
    fun _ _ h => h,fun _ => id,⟨true,rfl,rfl⟩,⟨false,Bool.false_ne_true,Bool.false_ne_true⟩⟩

-- @1429 即使两院共同通过能挡住一项误准，也能同时挡掉一项正确议案。|只算误准会漏记误拒。模型中第二院一律否决，便于检验，原著另有中介理由。
theorem lostBill :
    ∃ first second sound : Bool → Prop,
     (∃ x, first x ∧ ¬sound x ∧ ¬second x) ∧
     (∃ y, first y ∧ sound y ∧ ¬second y) :=
  ⟨fun _ => True,fun _ => False,fun x => x = true,
    ⟨false,trivial,Bool.false_ne_true,id⟩,⟨true,trivial,rfl,id⟩⟩

open Deputation

-- @1433 在同一个案中能从报告确定确有需要，报告中的具体归责却错误。另一个案中，同样的报告恰好说对了。|把指称固定为报告的第二项，并同实际责任相较，避免使用可任取的存在谓词来代替归错责任。
theorem misplacedBlame :
    let view := fun x : Bool × Bool => (x.1,true)
    let need := fun x : Bool × Bool => x.1 = true
    let responsible := fun x : Bool × Bool => x.2 = true
    ∃ x y, Established view need x ∧ view x = view y ∧
      (view x).2 = true ∧ ¬responsible x ∧ responsible y := by
  intro view need responsible
  refine ⟨(true,false),(true,true),?_,rfl,rfl,Bool.false_ne_true,rfl⟩
  exact fun y e => (congrArg Prod.fst e).symm

-- @1439 三种呈现都能分别读出同一项内容，恰在国家或宗教相同所连成的链上能传递该内容，且科学呈现相同的情形也能传递。|多加一种呈现，须再查一组不变条件。为比较媒介能力而建的模型没有重演三种形态的历史发展。
theorem threeWays {X Y Z S : Type} (state : X → Y) (faith : X → Z)
    (science : X → S) (truth : X → Prop) :
    (Expresses state truth ∧ Expresses faith truth ∧ Expresses science truth) ↔
      (∀ a b, Connected state faith a b → truth a → truth b) ∧
      (∀ a b, science a = science b → truth a → truth b) := by
  rw [← and_assoc, common_truth, ← expresses_iff]

-- @1439 前两项分别充分不能保证第三项充分，即使第三项并非常值且每种呈现都略去一种区别。|取独立的两个真假坐标。这里故意给科学呈现不足的资料，只检验条件的独立性。
theorem independentView :
    let content := fun x : Bool × Bool => x.1 = true
    Expresses Prod.fst content ∧
    Expresses (fun x : Bool × Bool => !x.1) content ∧
    ¬Expresses Prod.snd content := by
  intro content
  refine ⟨⟨fun b => b = true,fun _ => Iff.rfl⟩,⟨fun b => b = false,?_⟩,?_⟩
  · rintro ⟨(_|_),(_|_)⟩ <;> decide
  · exact lost_distinction (a := (true,true)) (b := (false,true)) rfl rfl Bool.false_ne_true

/- §140, remark c, first printing pp. 140–141. "Spur von Objectivität":
a ground still has to be produced. Distinguish the range of available
grounds from the one followed. No rating of persons occurs here. -/
namespace Grounds

variable {G A : Type}

def usable (known : G → Prop) (supports : G → A → Prop) (a : A) :=
  ∃ g, known g ∧ supports g a

def followsOne (known chosen : G → Prop) (supports : G → A → Prop) (a : A) :=
  (∃ g, chosen g) ∧ ∀ g, chosen g → known g ∧ supports g a

/-- Each recorded choice needs a ground. Restricting the choice to a
single known ground leaves precisely the original range of answers. -/
theorem selection (known : G → Prop) (supports : G → A → Prop) (a : A) :
    usable known supports a ↔ ∃ g, followsOne known (fun h => h = g) supports a := by
  constructor
  · rintro ⟨g,k,s⟩
    exact ⟨g,⟨g,rfl⟩,by rintro _ rfl; exact ⟨k,s⟩⟩
  · rintro ⟨g,_,h⟩
    exact ⟨g,h g rfl⟩

/-- The agent knows every ground and each ground favours just one answer.
Nevertheless, which answer is adopted can depend on the selected ground. -/
theorem incompatible (a b : A) (diff : a ≠ b) :
    ∃ (known left right : A → Prop) (supports : A → A → Prop),
      (∀ g, known g) ∧ (∀ g x y, supports g x → supports g y → x = y) ∧
      followsOne known left supports a ∧ followsOne known right supports b ∧
      ¬ followsOne known left supports b ∧ ¬ followsOne known right supports a := by
  refine ⟨fun _ => True, fun g => g = a, fun g => g = b, (· = ·),
    fun _ => trivial, fun _ _ _ e f => e.symm.trans f,
    ⟨⟨a,rfl⟩,fun _ h => ⟨trivial,h⟩⟩, ⟨⟨b,rfl⟩,fun _ h => ⟨trivial,h⟩⟩,
    fun h => diff (h.2 a rfl).2, fun h => diff (h.2 b rfl).2.symm⟩

/-- When a ground is mandatory, a completely ungrounded answer is still excluded. -/
theorem excludes {known chosen : G → Prop} {supports : G → A → Prop} {a : A}
    (gap : ∀ g, known g → ¬ supports g a) : ¬ followsOne known chosen supports a := by
  rintro ⟨⟨g,c⟩,h⟩
  exact gap g (h g c).1 (h g c).2

end Grounds

/- §§334, 338. 一个过程允许怎样继续，依靠给定的事实和条件来定。
   国际法的要求另由应当保留的行为条件表示。 -/
namespace Interstate

variable {S : Type}

def openPeace (canFollow : S → S → Prop) (peace : S → Prop) (s : S) :=
  ∃ t, canFollow s t ∧ peace t

/-- 将第 342 页列举的各项限制放在一次行为上。 -/
structure Act (S : Type) where
  atWar : S → Prop
  recognized : S → Prop
  envoysRespected : S → Prop
  attacksInstitutions : S → Prop
  attacksPeacefulFamilyLife : S → Prop
  attacksPrivateLife : S → Prop
  attacksPrivatePersons : S → Prop

def restraint (d : Act S) (s : S) :=
  d.envoysRespected s ∧ ¬ d.attacksInstitutions s ∧
    ¬ d.attacksPeacefulFamilyLife s ∧ ¬ d.attacksPrivateLife s ∧ ¬ d.attacksPrivatePersons s

def order (d : Act S) (canFollow : S → S → Prop) (peace : S → Prop) (s : S) :=
  d.atWar s → d.recognized s → openPeace canFollow peace s ∧ restraint d s

-- @1411 若给定情形 s 处于战争中、双方仍相互承认且行为满足所列国际法要求，则有一个可能的后续情形达成和平，s 中使节受尊重，攻击也不针对内部制度、和平的家庭生活、私人生活或私人。|§338 初印本第 341–342 页。order 是检验是否遵守的条件。没有从战争状态直接推出现实行为遵守这些要求。
theorem retained (d : Act S) (r : S → S → Prop) (peace : S → Prop) (s : S)
    (war : d.atWar s) (recog : d.recognized s) (law : order d r peace s) :
    (∃ t, r s t ∧ peace t) ∧ d.envoysRespected s ∧ ¬ d.attacksInstitutions s ∧
      ¬ d.attacksPeacefulFamilyLife s ∧ ¬ d.attacksPrivateLife s ∧ ¬ d.attacksPrivatePersons s :=
  law war recog

/-- 每种通往和平的后续安排都要求使节受尊重。 -/
def throughEnvoys (d : Act S) (r : S → S → Prop) (peace : S → Prop) (s : S) :=
  ∀ t, r s t → peace t → d.envoysRespected s

-- @1411 若从 s 可能达成和平的每一种后续安排都要求当前尊重使节，且从 s 确有一种后续安排能达成和平，则当前尊重使节。|用一种明列的途径条件来读 §338 的 somit。此条件由重构加入，书中没有逐项穷举谈和途径。
theorem envoys (d : Act S) (r : S → S → Prop) (peace : S → Prop) (s : S)
    (route : throughEnvoys d r peace s) (h : openPeace r peace s) :
    d.envoysRespected s := by
  obtain ⟨t,reach,endPeace⟩ := h
  exact route t reach endPeace

/-- 在两个可达情形中取一个作和平的见证。 -/
def outcome (s : Bool) := s = true
def next (_ _ : Bool) := True

def conduct (respect : Bool) : Act Bool where
  atWar s := s = false
  recognized _ := True
  envoysRespected _ := respect = true
  attacksInstitutions _ := False
  attacksPeacefulFamilyLife _ := False
  attacksPrivateLife _ := False
  attacksPrivatePersons _ := False

-- @1411 在两个情形的安排中，起点 false 处于战争中，仍相互承认，尊重使节的行为符合所列要求。按 next 有一种后续情形达成和平，另有一种后续情形没有达成和平。|用两个可能后续给出「和平的可能」的读法。起点仍可接回自身，不规定何时结束战争。
theorem remainsOpen :
    (conduct true).atWar false ∧ (conduct true).recognized false ∧
    order (conduct true) next outcome false ∧ openPeace next outcome false ∧
    ∃ t, next false t ∧ ¬outcome t :=
  ⟨rfl, trivial,
   fun _ _ => ⟨⟨true,trivial,rfl⟩, rfl, id,id,id,id⟩,
   ⟨true,trivial,rfl⟩,false,trivial,Bool.false_ne_true⟩

-- @1411 在起点 false，若行为改为不尊重使节，交战和相互承认仍成立，按 next 仍有达成和平的可能，但所列要求未获遵守，所有谈和途径都依赖当前尊重使节的条件也不成立。|这是对同一语义模型的改动。两种安排对后续情形给出相同的可能性，区别在使节的待遇。
theorem changedConduct :
    (conduct false).atWar false ∧ (conduct false).recognized false ∧
    openPeace next outcome false ∧ ¬(conduct false).envoysRespected false ∧
    ¬order (conduct false) next outcome false ∧
    ¬throughEnvoys (conduct false) next outcome false := by
  have no : ¬(conduct false).envoysRespected false := Bool.false_ne_true
  have can : openPeace next outcome false := ⟨true,trivial,rfl⟩
  exact ⟨rfl,trivial,can,no,fun h => no (h rfl trivial).2.1,
    fun h => no (envoys _ _ _ _ h can)⟩

/-- §334 将量词分别放在给定的一桩争执和它的可能结局上。 -/
def viaWar (admissible settled agree war : S → Prop) :=
  ∀ s, admissible s → ¬agree s → settled s → war s

-- @1411 若每一种允许的结局中，未达协议而了结争执都须经战争，且允许的结局一概未达协议，那么存在允许的已决结局，当且仅当存在允许的、既已决又经战争的结局。|只谈同一桩争执，遍历其可能结局。反向取同一见证。这里没有说一定实际出现其中哪一种。
theorem possibility (admissible settled agree war : S → Prop)
    (h : viaWar admissible settled agree war)
    (no : ∀ s, admissible s → ¬agree s) :
    (∃ s, admissible s ∧ settled s) ↔ ∃ s, admissible s ∧ settled s ∧ war s :=
  ⟨fun ⟨s,a,d⟩ => ⟨s,a,d,h s a (no s a) d⟩,fun ⟨s,a,d,_⟩ => ⟨s,a,d⟩⟩

-- @1411 所有允许的结局都要求未达协议而已决须经战争，这等价于不存在既允许、又未达协议且已决、却未经战争的结局。这里假定对每个结局都能判定是否经战争。|在给定结局集上分别检查必要条件和对例外的排除。反推时只用关于战争这一谓词的逐项排中。
theorem noException (admissible settled agree war : S → Prop)
    (casesWar : ∀ s, war s ∨ ¬ war s) :
    viaWar admissible settled agree war ↔
      ¬∃ s, admissible s ∧ ¬ agree s ∧ settled s ∧ ¬ war s := by
  constructor
  · exact fun h ⟨s,a,n,d,w⟩ => w (h s a n d)
  · intro bad s a n d
    exact (casesWar s).resolve_right fun nw => bad ⟨s,a,n,d,nw⟩

end Interstate

end Recheck.GPR
