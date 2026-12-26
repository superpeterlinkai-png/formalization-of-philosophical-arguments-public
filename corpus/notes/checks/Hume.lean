namespace Recheck.HumeStudy

/-- T 2.3.9.25，P 1.18。把消息还容许的每个情形代入同一个问题，
    如果回答都一样，称该问题就这条消息而言已有定论。 -/
def settled {X Y : Type} (allows : X → Prop) (answer : X → Y) : Prop :=
  ∀ i j, allows i → allows j → answer i = answer j

/-- 两个不同的儿子都可能是死者，父亲想到其中任一位遭难都悲痛。
    得知姓名后，改变的是“谁死了”有没有定论。该证明不推断实际的恐惧。 -/
theorem loss {S : Type} (son other : S) (different : son ≠ other)
    (grief : S → Bool) (both : ∀ s, s = son ∨ s = other → grief s = true) :
    let news := fun s => s = son ∨ s = other
    let named := fun s => s = son
    (¬ settled news id) ∧ settled named id ∧
      settled news grief ∧ settled named grief ∧
      (∀ b, (∃ s, news s ∧ grief s = b) ↔ (∃ s, named s ∧ grief s = b)) := by
  dsimp only
  refine ⟨fun h => different (h son other (Or.inl rfl) (Or.inr rfl)),
    fun _ _ a b => a.trans b.symm, fun x y a b => (both x a).trans (both y b).symm,
    fun _ _ a b => congrArg grief (a.trans b.symm), ?_⟩
  intro b
  constructor
  · rintro ⟨s,hs,hb⟩
    exact ⟨son, rfl, (both son (Or.inl rfl)).trans ((both s hs).symm.trans hb)⟩
  · rintro ⟨s,hs,hb⟩
    exact ⟨s,Or.inl hs,hb⟩

/-- T 2.3.9.27，P 1.19。每个病情细节在两种结局下都可能出现。
    看见其中一项后，关于结局的一切可能回答保持原状，细节本身得到确定。 -/
theorem bedside (seen : Bool) :
    let away := fun _ : Bool × Bool => True
    let near := fun x : Bool × Bool => x.2 = seen
    (∀ p : Bool → Prop, (∃ x, away x ∧ p x.1) ↔ (∃ x, near x ∧ p x.1)) ∧
    ¬ settled away Prod.snd ∧ settled near Prod.snd := by
  dsimp only
  refine ⟨?_, fun h => Bool.false_ne_true (h (true,false) (true,true) trivial trivial),
    fun _ _ a b => a.trans b.symm⟩
  intro p
  constructor
  · rintro ⟨x,_,hp⟩
    exact ⟨(x.1,seen),rfl,hp⟩
  · rintro ⟨x,_,hp⟩
    exact ⟨x,trivial,hp⟩

/-- 生还且见此征象、生还且未见、死亡且见、死亡且未见，四格权重依次为
    a、b、c、d。另加数值读法，用交叉相乘比较见征象前后的生还比重。
    解释成比重时另须两处分母非零。 -/
def unchanged (a b c d : Nat) : Prop :=
  a * (a+b+c+d) = (a+b) * (a+c)

/-- 保持生还比重恰须两对交叉乘积相等。 -/
theorem condition (a b c d : Nat) :
    unchanged a b c d ↔ a*d = b*c := by
  unfold unchanged
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm b a]
  omega

/-- 两张表原先都是八份中四份生还，四格都非零。
    看见指定征象后，一张仍占一半，另一张只占四分之一。 -/
theorem samePossibilities :
    2+2 = (1+3 : Nat) ∧ 2+2+2+2 = (1+3+3+1 : Nat) ∧
      unchanged 2 2 2 2 ∧ ¬ unchanged 1 3 3 1 := by
  exact ⟨rfl,rfl,(condition ..).mpr rfl,fun h => (by decide : (1:Nat)*1 ≠ 3*3) ((condition ..).mp h)⟩

/-- T 1.1.1.10 与 EHU 2.8。排好深浅后，令 idea j 记第 j 色对应的观念。
    若每一对相邻位置的观念都相同，首尾也相同。只论给定的有限一列。 -/
theorem linkedShades {I : Type} (idea : Nat → I) (n : Nat)
    (links : ∀ j, j < n → idea j = idea (j+1)) :
    idea 0 = idea n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (ih (fun j hj => links j (Nat.lt_succ_of_lt hj))).trans
      (links n (Nat.lt_succ_self n))

/-- 反过来，在一列首尾有别的观念中，至少有一对相邻者有别。 -/
theorem oneDifference {I : Type} (idea : Nat → I) (n : Nat) (h : idea 0 ≠ idea n) :
    ∃ j, j < n ∧ idea j ≠ idea (j+1) := by
  exact Classical.byContradiction fun none =>
    h (linkedShades idea n fun j hj =>
      Classical.byContradiction fun ne => none ⟨j, hj, ne⟩)

/-- 只凭首尾有别，不能断定每一对相邻者都有别。
    这张三项表故意合并前两格，检验前一条的量词。 -/
theorem twoAtStart :
    ∃ idea : Nat → Bool, idea 0 ≠ idea 2 ∧ idea 0 = idea 1 ∧
      ¬ (∀ j, j < 2 → idea j ≠ idea (j+1)) := by
  refine ⟨fun i => decide (1 < i), by decide, rfl, fun all => ?_⟩
  exact all 0 (by decide) rfl

/-- 深浅只按自然数排号。before 是空位前一个编号，seen 是给出的呈现。
    观者有足够辨别力且仅缺一格，用相邻的两项之间只空一号来表示。 -/
theorem singleGap (before : Nat) (seen : Nat → Prop)
    (left : seen before) (right : seen (before+2)) (gap : ¬ seen (before+1)) :
    ∃ x, before < x ∧ x < before+2 ∧ ¬ seen x ∧
      ∀ y, before ≤ y → y ≤ before+2 → ¬ seen y → y = x := by
  refine ⟨before+1, by omega, by omega, gap, fun y lo hi miss => ?_⟩
  have l : y ≠ before := fun e => miss (e.symm ▸ left)
  have r : y ≠ before+2 := fun e => miss (e.symm ▸ right)
  omega

/-- T 1.1.1.10。所见的次序和发现的间隔完全确定，也可另行改变
    能否想象出其间颜色的赋值。这里只检验辨认空位给出了什么。 -/
theorem locatedGap (before : Nat) :
    ∃ (seen canA canB : Nat → Prop),
      seen before ∧ seen (before+2) ∧ ¬ seen (before+1) ∧
      (∀ y, y ≠ before+1 → (canA y ↔ seen y) ∧ (canB y ↔ seen y)) ∧
      canA (before+1) ∧ ¬ canB (before+1) := by
  refine ⟨fun i => i ≠ before+1, fun _ => True, fun i => i ≠ before+1,
    by omega, by omega, fun no => no rfl, ?_, trivial, fun no => no rfl⟩
  exact fun _ h => ⟨⟨fun _ => h, fun _ => trivial⟩, Iff.rfl⟩

/-- X 是颜色，C 是可以实行的想象活动。formed c x 表示该活动中有了
    x 的简单观念。另给实际发生的活动 actual。若实际活动没有补色，
    仍可以在别的可行活动中补色。 -/
theorem possibleImage :
    ∃ (seen : Bool → Prop) (formed : Bool → Bool → Prop) (actual a : Bool),
      ¬ seen a ∧ (∃ c, formed c a) ∧
      (∀ x, formed actual x → seen x) ∧
      ¬ (∀ x, (∃ c, formed c x) → seen x) := by
  refine ⟨fun x => x = false, fun c x => c = x, false, true,
    fun e => Bool.false_ne_true e.symm, ⟨true,rfl⟩,
    fun _ e => e.symm, fun all => ?_⟩
  exact Bool.false_ne_true (all true ⟨true,rfl⟩).symm

/-- T 1.1.1.7–11。I 是知觉事件，copy x y 是 y 直接摹写 x。
    origin 只记有限次摹写所得，不要求每次都直接来自印象。 -/
inductive Origin {I : Type} (copy : I → I → Prop) (p : I) : I → Prop
  | first {x : I} (fromImpression : copy p x) : Origin copy p x
  | further {x y : I} (earlier : Origin copy p x) (step : copy x y) : Origin copy p y

/-- 把休谟所谓相应落实成所表的同一性质，以 content 逐次记录。
    任意有限次摹写均保留该性质，且源事件严格更早。 -/
theorem correspondingOrigin {I X : Type} (copy : I → I → Prop) (content : I → X)
    (time : I → Nat)
    (faithful : ∀ x y, copy x y → content x = content y)
    (priority : ∀ x y, copy x y → time x < time y)
    {p y : I} (chain : Origin copy p y) :
    content p = content y ∧ time p < time y := by
  induction chain with
  | first e => exact ⟨faithful _ _ e, priority _ _ e⟩
  | further _ e ih =>
    exact ⟨ih.1.trans (faithful _ _ e), Nat.lt_trans ih.2 (priority _ _ e)⟩

/-- 只许从前一个项摹写。0 作印象，1 作初次观念，2 作观念的观念。
    第 2 项可追溯到印象，却不是对该印象的直接摹写。 -/
theorem anotherImage :
    ∃ copy : Nat → Nat → Prop,
      copy 0 1 ∧ copy 1 2 ∧ Origin copy 0 2 ∧ ¬ copy 0 2 := by
  exact ⟨fun i j => j = i+1, rfl, rfl, .further (.first (x := 1) rfl) rfl, by decide⟩

/-- 若此前没有任何相应印象，连间接来源也不能由这类摹写给出。
    所表性质相同是这里对“相应”的解释。 -/
theorem noCorrespondingImpression {I X : Type} (copy : I → I → Prop) (content : I → X)
    (time : I → Nat) (impression : I → Prop) (y : I)
    (faithful : ∀ x z, copy x z → content x = content z)
    (priority : ∀ x z, copy x z → time x < time z)
    (missing : ∀ p, impression p → time p < time y → content p ≠ content y) :
    ¬ (∃ p, impression p ∧ Origin copy p y) := by
  rintro ⟨p, hp, chain⟩
  obtain ⟨same, prior⟩ := correspondingOrigin copy content time faithful priority chain
  exact missing p hp prior same

end Recheck.HumeStudy
