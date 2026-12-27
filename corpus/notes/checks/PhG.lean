import PhilosophyLean.HegelSpiritRight

namespace Recheck.PhG
open PhilosophyLean.Spirit Immanent Exposition

variable {X : Type}

/-- 所有历史按同一个发展关系逐次连接，起点固定。 -/
inductive Route (n : X → X → Prop) (start : X) : History X → Prop where
  | beginHere : Route n start ⟨[],start⟩
  | append {past : List X} {last z : X} : Route n start ⟨past,last⟩ → n last z →
      Route n start ⟨past ++ [last],z⟩

-- @741 只许沿同一发展关系由同一开端出发，若有两条合法历程末项相同，所保留的内容仍可有别。这里以经过或跳过一个中间项为例。|四个阶段沿用作图的名称，边另设为能直达或经中间项。没有把任意列表当作合格的生成记录。
theorem differentRoutes :
    ∃ (n : Phase → Phase → Prop) (u v : History Phase),
      Route n .problem u ∧ Route n .problem v ∧ u.result = v.result ∧
      Retains (fun z => z = .foot) u ∧ ¬Retains (fun z => z = .foot) v := by
  let n := fun a b : Phase => (a = .problem ∧ b = .foot) ∨
    ((a = .problem ∨ a = .foot) ∧ b = .result)
  refine ⟨n,⟨[.problem,.foot],.result⟩,⟨[.problem],.result⟩,
    Route.append (n := n) (start := .problem) (z := .result) (last := .foot) (past := [.problem])
      (Route.append (n := n) (start := .problem) (z := .foot) (last := .problem) (past := []) .beginHere (Or.inl ⟨rfl,rfl⟩))
      (Or.inr ⟨Or.inr rfl,rfl⟩),
    Route.append (n := n) (start := .problem) (z := .result) (last := .problem) (past := []) .beginHere (Or.inr ⟨Or.inl rfl,rfl⟩),
    rfl,Or.inr ⟨.foot, .tail _ (.head []),rfl⟩,?_⟩
  rintro (eq | ⟨x,h,rfl⟩)
  · exact Phase.noConfusion eq
  · cases h with
    | tail _ bad => cases bad

-- @742 若终点确实能达到，且凡避开指定环节的路都到不了终点，就能到这个环节，也能从它继续到终点。|增加可达前提以排除根本未成的历程。若指定环节恰为终点，后半允许零步。
theorem throughStage {n : X → X → Prop} {a b c : X}
    (arrived : Develops n a c) (no : ¬Develops (Avoid n b) a c) :
    Develops n a b ∧ Develops n b c := by
  induction arrived with
  | start => exact False.elim (no .start)
  | @advance i j soFar last ih =>
    by_cases eq : j = b
    · subst j
      exact ⟨.advance soFar last,.start⟩
    obtain ⟨there,on⟩ := ih (fun p => no (.advance p ⟨last,eq⟩))
    exact ⟨there,.advance on last⟩

-- @742 在四个阶段上可给出一种关系，起点 problem 直接通到 foot，却无法到达 result。任取阶段 b，删去所有进入 b 的步子后，仍无法从 problem 到达 result。|反例的起点有一步可走，走完却仍到不了指定终点。这里不靠整个关系为空。
theorem unreachable :
    ∃ n : Phase → Phase → Prop, n .problem .foot ∧ ¬Develops n .problem .result ∧
      ∀ b, ¬Develops (Avoid n b) .problem .result := by
  let n := fun x y : Phase => x = .problem ∧ y = .foot
  refine ⟨n,⟨rfl,rfl⟩,?_,?_⟩
  · intro h
    cases h with
    | advance _ last => exact Phase.noConfusion last.2
  · intro b h
    cases h with
    | advance _ last => exact Phase.noConfusion last.1.2

-- @762 在这份作图模型中，可以单独绕开垂足，也可以单独绕开拼方，却不能把两者都绕开。|只对 Pass 所列边量化。任意第三种几何证法若加入，末句便需重验。
theorem jointOmission :
    Develops (Avoid (Pass 15 20 25) .foot) .problem .result ∧
    Develops (Avoid (Pass 15 20 25) .square) .problem .result ∧
    ¬ Develops (Avoid (Avoid (Pass 15 20 25) .foot) .square) .problem .result := by
  refine ⟨dispensable_choice.1,dispensable_choice.2,?_⟩
  intro path
  have stays : ClosedUnder (Avoid (Avoid (Pass 15 20 25) .foot) .square)
      (fun x => x = .problem) := by
    rintro _ y rfl edge
    cases y with
    | problem => rfl
    | foot => exact False.elim (edge.1.2 rfl)
    | square => exact False.elim (edge.2 rfl)
    | result => exact False.elim edge.1.1
  exact Phase.noConfusion (execution_and_purpose.mp path (fun x => x = .problem) rfl stays)

open InvertedWorld

-- @801 即使要求反转后必换世界标记，每处都有相反项，仍能有两种不相同的标记法。再固定一处的标记就只剩一种。|这回世界参数真正限制了计算。它只显示一个标签怎样传到另一端，两个实体世界的存在仍没有从中推出。
theorem oppositeSides :
    (∃ p q : Bool → Bool, (∀ i, p (opposite i) = !(p i)) ∧
      (∀ i, q (opposite i) = !(q i)) ∧ ∀ i, p i ≠ q i) ∧
    (∀ p q : Bool → Bool, (∀ i, p (opposite i) = !(p i)) →
      (∀ i, q (opposite i) = !(q i)) → p false = q false → p = q) := by
  refine ⟨⟨id,opposite,fun _ => rfl,fun _ => rfl,
    fun i e => same_becomes_unequal i e.symm⟩,?_⟩
  intro p q hp hq agree
  funext i
  cases i with
  | false => exact agree
  | true => exact (hp false).trans ((congrArg Bool.not agree).trans (hq false).symm)

open SelfConsciousness

-- @809 在四个布尔对上可给出成形和消解两种关系，每项在两种关系中都有来路与去向，两种关系都无自环，且任一成形边的反向都不属于消解。|成形只变第一位，消解只变第二位。四项中没有空项或自环，显示第 809 项的量词没有把两种变化的对象配在一起。
theorem cyclesWithoutReversal :
    ∃ f g : Bool × Bool → Bool × Bool → Prop,
      LifeCycle f g ∧ (∀ x, (∃ y, f x y) ∧ (∃ y, g x y)) ∧
      (∀ x, ¬f x x ∧ ¬g x x) ∧ (∀ x y, f x y → ¬g y x) := by
  let f := fun x y : Bool × Bool => y = (!x.1,x.2)
  let g := fun x y : Bool × Bool => y = (x.1,!x.2)
  have ff : ∀ x, ∃ y, f x y := fun _ => ⟨_,rfl⟩
  have gg : ∀ x, ∃ y, g x y := fun _ => ⟨_,rfl⟩
  have bf : ∀ x, ∃ y, f y x := by
    rintro ⟨a,b⟩
    exact ⟨(!a,b),by cases a <;> rfl⟩
  have bg : ∀ x, ∃ y, g y x := by
    rintro ⟨a,b⟩
    exact ⟨(a,!b),by cases b <;> rfl⟩
  refine ⟨f,g,⟨fun x => ⟨fun _ => bg x,fun _ => ff x⟩,
    fun x => ⟨fun _ => bf x,fun _ => gg x⟩⟩,fun x => ⟨ff x,gg x⟩,
    fun x => ⟨fun h => same_becomes_unequal x.1 (congrArg Prod.fst h.symm),
    fun h => same_becomes_unequal x.2 (congrArg Prod.snd h.symm)⟩,?_⟩
  rintro x _ rfl reverse
  exact same_becomes_unequal x.1 (congrArg Prod.fst reverse.symm)

/-- 本次是否互相承认，以及承认者是否看见对方同样对待自己。 -/
def awarePair {A : Type} (r perceives : A → A → Prop) (a b : A) : Prop :=
  MutualRecognition r a b ∧ perceives a b ∧ perceives b a

-- @814 双方确实各承认对方，而且双方对自己看见的回应没有误判，仍能只有一方看见对方的回应。|perceives 仅指见到承认的回报。可靠不等于全能看见。由双向到双方都知道双向还需一项条件。
theorem mutualUnseen :
    ∃ r p : Bool → Bool → Prop, MutualRecognition r true false ∧
      (∀ a b, p a b → r b a) ∧ p true false ∧ ¬p false true ∧ ¬ awarePair r p true false :=
  ⟨Ne,fun a b => a = true ∧ b = false,⟨Bool.noConfusion,Bool.noConfusion⟩,
    by rintro _ _ ⟨rfl,rfl⟩; exact Bool.noConfusion,⟨rfl,rfl⟩,fun h => Bool.noConfusion h.1,
    fun h => Bool.noConfusion h.2.2.1⟩

-- @814 只要求对每一对已经双向承认的人都能相互看出回应，恰好等于在每一对中双向承认足以推出一方看见回应。|后一条件仍对所有有序对量化，换位就得到另一方。若只取主人作第一人，换位这一步便不能用。
theorem noticeEach {A : Type} (r p : A → A → Prop) :
    (∀ a b, MutualRecognition r a b → awarePair r p a b) ↔
    (∀ a b, MutualRecognition r a b → p a b) :=
  ⟨fun h a b m => (h a b m).2.1, fun h a b m => ⟨m,h a b m,h b a ⟨m.2,m.1⟩⟩⟩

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

-- @838 可在两种情形中安排两个当事人与一个形象。只有标为 true 的当事人处于对立中，且唯一的形象确实出现。每种情形中它都只属于一人，在情形 true 中属于当事人 true，在情形 false 中不属于 true 而属于 false。|以归属试读认同，补上排中律没有提供的两份见证。每个安排里恰有一人同这形象相属，对立条件固定且确有不对立者。
theorem opposedAndIdentified :
    ∃ (opposed : Bool → Prop) (shape : Unit → Prop)
      (belongs : Bool → Unit → Bool → Prop),
      opposed true ∧ ¬opposed false ∧ shape () ∧
      (∀ w, ∃ a, belongs w () a ∧ ∀ b, belongs w () b → b = a) ∧
      belongs true () true ∧ ¬belongs false () true ∧ belongs false () false :=
  ⟨fun x => x = true,fun _ => True,fun w _ a => a = w,rfl,Bool.noConfusion,True.intro,
    fun w => ⟨w,rfl,fun _ h => h⟩,rfl,Bool.noConfusion,rfl⟩

-- @855 可以有一件自己确信却不真的事，仍有人只说自己相信的，确实说了一件事，而且所说全真。|他没有说出所信的另一件事。去掉“相信的全说”后，原反例前提没有保证说出错误。
theorem withholdingAnError :
    ∃ trueOf convinced says : Bool → Prop,
      (∀ x, says x → convinced x) ∧ (∃ x, convinced x ∧ ¬trueOf x ∧ ¬says x) ∧
      (∃ y, says y) ∧ ∀ z, says z → trueOf z :=
  ⟨fun x => x = true,fun _ => True,fun x => x = true,fun _ _ => True.intro,
    ⟨false,True.intro,Bool.noConfusion,Bool.noConfusion⟩,⟨true,rfl⟩,fun _ h => h⟩

-- @855 只说自己相信的话时，说出的全是真的，当且仅当一切误信之事都没有说出。|所述事情的真假按通常经典逻辑。无需假定每件确信之事都说了，关注的是误信与开口有无相交。
theorem errorsKeptBack (trueOf convinced says : X → Prop)
    (sincere : ∀ x, says x → convinced x) :
    (∀ x, says x → trueOf x) ↔ (∀ x, convinced x → ¬trueOf x → ¬says x) :=
  ⟨fun h x _ wrong said => wrong (h x said),
    fun h x said => Classical.byContradiction (fun wrong => h x (sincere x said) wrong said)⟩

-- @857 若人法对这次行动作肯定判断而神法否定，就没有与这两法逐项都等值的判准。另可在两个布尔项上安排两法，使它们对 true 分别肯定和否定，对 false 则都肯定。|后半直接构造局部冲突与别处相合，撤销第 857 项把一切合人的法者都排除于神的法之外的要求。没有论证冲突怎样发生。
theorem conflictInOneAct (human divine : X → Prop) (act : X)
    (judge : human act) (object : ¬divine act) :
    (¬ ∃ law, Embodies (fun i : Bool => if i then human else divine) law) ∧
    (∃ h d : Bool → Prop, h true ∧ ¬d true ∧ h false ∧ d false) := by
  refine ⟨?_,fun _ => True, fun i => i = false, True.intro,Bool.noConfusion,
    True.intro,rfl⟩
  rintro ⟨law,same⟩
  exact object ((same false act).mpr ((same true act).mp judge))

-- @879 任给两人的自然数需求量，都有一项分配使两人所得相等且各自所得不少于所需。两人所需不同时，按各自所需原数分配就不构成等分。|取两人需要的总和作每一份，没有预算约束。它让“正好给所需”在第 879 项里所起的作用显出。
theorem enoughForEach (need : Bool → Nat) :
    (∃ allocation : Bool → Nat, Passage.EqualShares allocation ∧
      (∀ a, need a ≤ allocation a)) ∧
    (need true ≠ need false → ¬ Passage.EqualShares need) := by
  refine ⟨⟨fun _ => need false + need true,fun _ _ => rfl,?_⟩,
    fun ne eq => ne (eq true false)⟩
  intro a
  cases a with
  | false => exact Nat.le_add_right _ _
  | true => exact Nat.le_add_left _ _

-- @933 可设唯一一个形象确实出现，每种情形给它指定一个所属者。在情形 true 中它属于 true，在情形 false 中不属于 true，因而没有仅凭该形象就能判断它是否属于 true 的读法。|第 838 项补证所用的见证在这里改作对第 933 项合取的非空检验，归属并未由形象自身给出。
theorem shapeAndOwner :
    ∃ (shape : Unit → Prop) (owner : Bool → Unit → Bool),
      shape () ∧ owner true () = true ∧ owner false () ≠ true ∧
      ¬Expresses (fun _ : Bool => ()) (fun w => owner w () = true) := by
  refine ⟨fun _ => True,fun w _ => w,True.intro,rfl,Bool.noConfusion,?_⟩
  exact lost_distinction (a := true) (b := false) rfl rfl Bool.noConfusion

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

/-- 记录接受工作、完成与后来再认的三个时点。 -/
structure Making (Agent Piece : Type) where
  ready : Piece → Prop
  shapes : Agent → Piece → Prop
  survives : Piece → Prop
  recognizes : Agent → Piece → Prop

-- @819 若一人把每件交给他的物都塑形，且至少留下一件，则存在塑形后仍在的物。另有一例，即使规定只能认出留存的成品，实际也未认出自己留下的作品。|后半构造固定一人一物仍未认出的例子。存留是重认的条件，“在所成形的东西中看到自己”还须独立说明。
theorem enduringAndRecognized {A : Type} (m : Making A X) (a : A)
    (works : ∀ x, m.ready x → m.shapes a x)
    (kept : ∃ x, m.ready x ∧ m.survives x) :
    LastingForm m.survives (m.shapes a) ∧
    (∃ d : Making Unit Unit, d.ready () ∧ d.shapes () () ∧ d.survives () ∧
      (∀ i x, d.recognizes i x → d.shapes i x ∧ d.survives x) ∧
      ¬ d.recognizes () ()) := by
  obtain ⟨x,there,remains⟩ := kept
  exact ⟨⟨x,remains,works x there⟩,
    ⟨fun _ => True,fun _ _ => True,fun _ => True,fun _ _ => False⟩,
    True.intro,True.intro,True.intro,fun _ _ _ => ⟨True.intro,True.intro⟩,id⟩

end Recheck.PhG
