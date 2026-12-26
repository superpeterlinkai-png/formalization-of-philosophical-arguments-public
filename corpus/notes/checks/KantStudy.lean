namespace Recheck.KantStudy

/- 《宗教》AA VI 72.15–22、74.13–31 及注。R 为看待当事人的不同身份，
P 为经验中的人，H 为所受的苦。due r h 说以 r 的身份这苦应算作刑罚，
takes r h 说以 r 的身份自愿为善而受此苦。这里只检验同一人这一条件。 -/
def personal {R P H : Type} (person : R → P) (due takes : R → H → Prop) :=
  ∀ r h, due r h → ∃ s, person s = person r ∧ takes s h

/-- 若旧人所应受的苦都由本人承担，而承担者作为新人不该受罚，
    只看经验中的人和所受的苦就能充分判定是否应罚，恰好等于根本没有旧债。 -/
theorem penaltyByAspect {R P H : Type} (person : R → P)
    (due takes : R → H → Prop) (own : personal person due takes)
    (asNew : ∀ s h, takes s h → ¬ due s h) :
    (∃ verdict : P → H → Prop, ∀ r h, verdict (person r) h ↔ due r h) ↔
    ¬ ∃ r h, due r h := by
  constructor
  · rintro ⟨verdict,exactly⟩ ⟨r,h,d⟩
    obtain ⟨s,same,t⟩ := own r h d
    have v := (exactly r h).mpr d
    rw [← same] at v
    exact asNew s h t ((exactly s h).mp v)
  · intro none
    exact ⟨fun _ _ => False,fun r h => ⟨False.elim,fun d => none ⟨r,h,d⟩⟩⟩

/-- 让每一位有过责者各自承担自己的苦。若把“同一人”误写成
    “同一身份”，这张表上就没有一项应受的苦能由本人按新身份承担。 -/
theorem sameBearer {P H : Type} (oldDebt : P → H → Prop)
    (someDebt : ∃ p h, oldDebt p h) :
    ∃ due takes : (P × Bool) → H → Prop,
      personal Prod.fst due takes ∧
      (∀ s h, takes s h → ¬ due s h) ∧
      (∀ p h, due (p,false) h ↔ oldDebt p h) ∧
      (∀ p h, takes (p,true) h ↔ oldDebt p h) ∧
      ¬ personal id due takes := by
  refine ⟨fun r h => r.2 = false ∧ oldDebt r.1 h,
    fun r h => r.2 = true ∧ oldDebt r.1 h,
    fun r h d => ⟨(r.1,true),rfl,rfl,d.2⟩,
    fun _ _ t d => Bool.noConfusion (d.1.symm.trans t.1),
    fun _ _ => ⟨And.right,fun d => ⟨rfl,d⟩⟩,
    fun _ _ => ⟨And.right,fun d => ⟨rfl,d⟩⟩,?_⟩
  obtain ⟨p,h,d⟩ := someDebt
  intro own
  obtain ⟨s,same,t⟩ := own (p,false) h ⟨rfl,d⟩
  change s = (p,false) at same
  subst s
  exact Bool.noConfusion t.1

/- 《实践理性批判》AA V 110.31–35、125.5–13。把应得份额与实得份额
置于同一自定的自然数刻度。只核对配给，未给心术赋值。 -/
def shares (a b c : Nat) (i : Fin 3) := if i = 0 then a else if i = 1 then b else c
def total (f : Fin 3 → Nat) := f 0 + f 1 + f 2

/-- 两表总额及排序相同，且第一份相同，仍不能用任何统一的有理倍数换算。 -/
theorem sameTotalAndOrder :
    ∃ due gift : Fin 3 → Nat, (∀ i, 0 < due i ∧ 0 < gift i) ∧
      total due = total gift ∧ due 0 = gift 0 ∧
      (∀ i j, due i < due j ↔ gift i < gift j) ∧
      ¬ ∃ p q : Nat, 0 < q ∧ ∀ i, q * gift i = p * due i := by
  refine ⟨shares 1 3 6,shares 1 4 5,by decide,rfl,rfl,by decide,?_⟩
  rintro ⟨p,q,pos,scale⟩
  have e : q * 1 = p * 1 := scale 0
  have f : q * 4 = p * 3 := scale 1
  omega

/- 《实用人类学》AA VII 129.8–17。仅取没有响钟的场合，分列
    都没误听、只有甲误听、只有乙误听、两人都误听的等可能样本数。
    有限样本空间非空时，独立性的乘积公式可交叉相乘。 -/
structure SilentTrials where
  neither : Nat
  leftOnly : Nat
  rightOnly : Nat
  both : Nat
  nonempty : 0 < neither + leftOnly + rightOnly + both

def independent (s : SilentTrials) :=
  s.both * (s.neither + s.leftOnly + s.rightOnly + s.both) =
    (s.leftOnly + s.both) * (s.rightOnly + s.both)

/-- 互斥时还要独立，就须有一方从不误听。 -/
theorem disjointErrors (s : SilentTrials) (noJoint : s.both = 0) :
    independent s ↔ s.leftOnly = 0 ∨ s.rightOnly = 0 := by
  simp only [independent,noJoint,Nat.zero_mul,Nat.add_zero,eq_comm (a := 0),Nat.mul_eq_zero]

/-- 保持两人的误听率都为四分之一。可取独立而不互斥的一表，
    也可取互斥而不独立的一表。 -/
theorem sameErrorRates :
    ∃ a b : SilentTrials,
      a.neither + a.leftOnly + a.rightOnly + a.both = 16 ∧
      b.neither + b.leftOnly + b.rightOnly + b.both = 16 ∧
      a.leftOnly + a.both = 4 ∧ a.rightOnly + a.both = 4 ∧
      b.leftOnly + b.both = 4 ∧ b.rightOnly + b.both = 4 ∧
      independent a ∧ 0 < a.both ∧ ¬ independent b ∧ b.both = 0 := by
  exact ⟨⟨9,3,3,1,by decide⟩,⟨8,4,4,0,by decide⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide,by unfold independent; decide,rfl⟩

/- 《实践理性批判》AA V 83.7–16。
possible 表示可以发生，atWill 表示听命即可做到，direct 表示直接受命。
feeling 是倾向之爱，temper 是乐意践履义务的心意，tryFor 是为此努力。 -/
theorem threeObjects {X : Type} (possible atWill direct : X → Prop)
    (feeling temper tryFor : X) (requirement : ∀ x, direct x → atWill x)
    (allowed : possible feeling) (cannot : ¬ atWill feeling)
    (limit : ¬ direct temper) (pursue : direct tryFor) :
    (∃ x, possible x ∧ ¬ direct x) ∧ atWill tryFor ∧
    tryFor ≠ feeling ∧ tryFor ≠ temper := by
  have h := requirement tryFor pursue
  exact ⟨⟨feeling,allowed,fun d => cannot (requirement _ d)⟩,h,
    fun e => cannot (e ▸ h),fun e => limit (e ▸ pursue)⟩

/-- 原条的简化前提适用于倾向之爱。仅据它不能判定
另一项「乐意践履的心意」是否也不得径命。 -/
theorem stillOpen :
    ∃ possible atWill direct : Nat → Prop,
      (∀ x, direct x → atWill x) ∧ possible 0 ∧ ¬ atWill 0 ∧
      direct 2 ∧ direct 1 ∧ (0 : Nat) ≠ 1 ∧ (1 : Nat) ≠ 2 :=
  ⟨fun _ => True,fun x => x ≠ 0,fun x => x ≠ 0,fun _ h => h,trivial,
    fun h => h rfl,by decide,by decide,by decide,by decide⟩

/- AA V 83.17–22。只取文中谈到的两种践履。
needed 指尚需另下命令，opposed 指该命令用来驱动行动的办法同所求心意相抵。 -/
theorem noExtraOrder {S : Type} (glad justRespect needed opposed : S → Prop)
    (first : ∀ s, glad s → ¬ needed s)
    (second : ∀ s, justRespect s → opposed s) :
    ¬ ∃ s, (glad s ∨ justRespect s) ∧ needed s ∧ ¬ opposed s := by
  rintro ⟨s,g | r,n,ok⟩
  · exact first s g n
  · exact ok (second s r)

end Recheck.KantStudy
