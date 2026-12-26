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

-- @1267 人人援引同一份持有记载且只支持一个答案，仍可一致判错权利人。|双方已完成权属转让而尚未交付时，旧持有人与新权利人不同。错误按本书对约定效力的解释判定。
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

-- @1411 若未达协议而得到裁决就只能经由战争，则在所有争执未获协议时，只要有一桩争执得到裁决，就有一桩诉诸战争。|以争执为单位对齐条件。没有从未达协议单独推出得到裁决，也未从战争反推一定能裁决。
theorem warIfDecided {D : Type} (agree decide war : D → Prop)
    (only : ∀ d, ¬ agree d → decide d → war d)
    (impasse : ∀ d, ¬ agree d) (settled : ∃ d, decide d) :
    ∃ d, decide d ∧ war d := by
  obtain ⟨d,h⟩ := settled
  exact ⟨d,h,only d (impasse d) h⟩

-- @1411 两桩争执同样都没有协议，一桩经战争裁决，一桩始终悬置。每次在没有协议时得到的裁决都经过战争，仍不能推出每桩都走向战争。|使「只有」条件有实例，避免让其前件处处落空。未提出任何战争的正当性条件。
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

end Recheck.GPR
