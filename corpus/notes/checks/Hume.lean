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

end Recheck.HumeStudy
