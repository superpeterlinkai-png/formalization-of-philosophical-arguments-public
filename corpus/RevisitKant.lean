import PhilosophyLean

/-!
# 康德三部批判的段落复查

原文位置及旧证明见 KANT.md。这里有两种任务。一是核实旧定义和前提已经
给了多少内容。二是跟进原段的下一步，例如经验怎样扩充概念，学习前人
怎样与亲自评判并行。后一类模型所加的条件在各段明列。
-/
set_option autoImplicit false
namespace PhilosophyLean.RevisitKant

open KantCritiques

section Concept

/- KrV 导论 IV，AA III 34–35。把经验中所见与分析所得放在同一组标志上。
给定的经验记录非空，且每条都满足分析所得的标志。重这一项由同一经验
补充。既不限制概念中其他标志的个数，也不要求自然界中真有无重的物体。 -/
theorem empiricalAddition {M : Type} (marks : M → Prop) (weight : M)
    (experience : (M → Prop) → Prop) (seen : ∃ v, experience v)
    (describes : ∀ v, experience v → Kant.Realizes v marks)
    (observed : ∀ v, experience v → v weight) (outside : ¬ marks weight) :
    (∃ v, experience v ∧ Kant.Realizes v marks ∧ v weight) ∧
    (∀ v, experience v → Kant.Realizes v (fun m => marks m ∨ m = weight)) ∧
    ¬ (∀ v, Kant.Realizes v marks → v weight) := by
  obtain ⟨v,h⟩ := seen
  refine ⟨⟨v,h,describes v h,observed v h⟩,?_,
    fun all => outside ((Kant.forced_iff_contained marks weight).mp all)⟩
  rintro u hu m (old | rfl)
  · exact describes u hu m old
  · exact observed u hu

/- KrV A626–627。考察已见安排的成形与材料本身的起源。旧 architectLimit
给出了一项未被创造的材料。这里先固定成形与材料可用性的记录，让起源的说明
保持开放。后一项可以独立改变，属于本例的补设。 -/
structure Workshop (X : Type) where
  formed : X → Prop
  usable : X → Prop
  made : X → Prop
  design : ∃ x, formed x
  fits : ∀ x, formed x → usable x

theorem sameOrder {X : Type} (formed usable : X → Prop) (material : X)
    (used : formed material) (fits : ∀ x, formed x → usable x) :
    ∃ u v : Workshop X, u.formed = formed ∧ u.usable = usable ∧
      u.formed = v.formed ∧ u.usable = v.usable ∧ v.usable material ∧
      (∀ x, u.made x) ∧ ¬ v.made material ∧
      ¬ KrV.Settled (fun a b : Workshop X => a.formed = b.formed ∧ a.usable = b.usable)
        (fun w => ∀ x, w.made x) := by
  have design : ∃ x, formed x := ⟨material,used⟩
  let u : Workshop X := ⟨formed,usable,fun _ => True,design,fits⟩
  let v : Workshop X := ⟨formed,usable,fun x => x ≠ material,design,fits⟩
  have absent : ¬ v.made material := fun h => h rfl
  have no := (KrV.architectLimit formed v.made material absent design).2
  exact ⟨u,v,rfl,rfl,rfl,rfl,fits _ used,fun _ => True.intro,absent,
    KrV.separates (u := u) (v := v) ⟨rfl,rfl⟩ (fun _ => True.intro) no⟩

end Concept

section PracticalPrinciples

open KpV

/-- KpV §§2–3。旧 Material 允许将效力表本身填入 desires。
反向证明不需任何关于欲求、对象或愉悦的资料。 -/
theorem materialRange {A I : Type} (valid : A → I → Prop) :
    Material valid ↔ ∃ a i, ¬ valid a i := by
  constructor
  · rintro ⟨_,needs,a,i,absent⟩
    exact ⟨a,i,fun h => absent (needs a i h)⟩
  · exact fun h => ⟨valid,fun _ _ v => v,h⟩

/- AA V 21–22、26。即使人人对所求对象和手段意见一致，仍要问这一原则
凭什么被采纳。固定某一原则及给它的各种论据 g，uses g p 指该论据要用前提 p。
假如一切可用论据都要预先诉诸对象带来的快感，而此种关联只能由经验获知，
则不能从这些论据中选出一项完全先天的论证。第一项假设只针对把快感当成
决定根据的原则。它不排除同一行动另有根据。 -/
theorem agreementAndGround {Agent Goal Means Argument Premise : Type}
    (a : Agent) (aim : Agent → Goal) (means : Agent → Means)
    (same : ∀ b, aim a = aim b ∧ means a = means b)
    (supports : Argument → Prop) (uses : Argument → Premise → Prop)
    (pleasure prior : Premise → Prop) (offered : ∃ g, supports g)
    (depends : ∀ g, supports g → ∃ p, uses g p ∧ pleasure p)
    (empirical : ∀ p, pleasure p → ¬ prior p) :
    (∃ goal route, ∀ b, aim b = goal ∧ means b = route) ∧
    (∃ g p, supports g ∧ uses g p ∧ ¬ prior p) ∧
    ¬ ∃ g, supports g ∧ ∀ p, uses g p → prior p := by
  obtain ⟨g,h⟩ := offered
  obtain ⟨p,u,e⟩ := depends g h
  refine ⟨⟨aim a,means a,fun b => ⟨(same b).1.symm,(same b).2.symm⟩⟩,
    ⟨g,p,h,u,empirical p e⟩,?_⟩
  rintro ⟨k,s,all⟩
  obtain ⟨q,v,c⟩ := depends k s
  exact empirical q c (all q v)

/- AA V 124–126。原段要求说明幸福怎样按道德意向配给。旧 Account
另假定一对配得不同而手头资料相同的个案。先取出这个假定和精确配称，
不要预先构造含 alternatives 的 Account。这样可核查二选一前提在许可域
内的分量。即使撤掉整个分支表，仍可检验给定资料能否决定配给。 -/
theorem alternativesOnFittingCases {X S D W : Type} (p : Project W) (o : Order W)
    (data : X → S) (due : X → D) (grant : W → X → D)
    (pair : ∃ x y, data x = data y ∧ due x ≠ due y)
    (fits : ∀ w, p.admissible w → Dialectic.Fitting due (grant w)) :
    Need p (fun w => ¬ Connection.FromData data (grant w)) ∧
    (Need p (fun w => Connection.FromData data (grant w) ∨ o.throughAuthor w) ↔
      Need p o.throughAuthor) := by
  obtain ⟨x,y,same,distinct⟩ := pair
  have limit : Need p (fun w => ¬ Connection.FromData data (grant w)) :=
    fun w h rule => Connection.noNaturalGuarantee data due (grant w) rule same distinct (fits w h)
  exact ⟨limit,fun cases w h => (cases w h).resolve_left (limit w h),
    fun required w h => Or.inr (required w h)⟩

end PracticalPrinciples

section Judgment

open KU

/-- KU §§37–38，AA V 289–291。旧 Pure 下，称作 correct 的条件恰好
给出本人的协调。把它推广到其他人还需要 Common 或适当的较弱前提。 -/
theorem applicationUnderPurity {A X C : Type} {t : Taste A X C} {a : A} {x : X}
    (pure : Pure t a x) :
    (t.actual a x false → Accounted t a x) ↔ OughtAssent t a x :=
  ⟨freePlay pure,fun h _ => Or.inr (Or.inr (Or.inr h))⟩

/- KU §§32–33，AA V 282–284。前人的做法可引人练习。别人的异议也可
引人重审。这里固定同一位判断者和作品，learned 是从范例中学到的做法，
own 记录经过不同练习后的亲自判断。把不一致当作重审的契机是试例的选择。
只要练习确能改变判断，连范例的做法和听众的全部评价都不足以代替练习结果。 -/
theorem studyAndReconsider {Exercise Method Voice : Type}
    (learned : Method) (own : Method → Exercise → KantPracticalJudgment.Taste.Verdict)
    (heard : Voice → KantPracticalJudgment.Taste.Verdict)
    (before later : Exercise) (critic : Voice)
    (dissent : heard critic ≠ own learned before)
    (revised : own learned before ≠ own learned later) :
    (∃ v, heard v ≠ own learned before) ∧
    ¬ ∃ decideForMe : Method → (Voice → KantPracticalJudgment.Taste.Verdict) →
        KantPracticalJudgment.Taste.Verdict,
      ∀ exercise, decideForMe learned heard = own learned exercise := by
  refine ⟨⟨critic,dissent⟩,?_⟩
  rintro ⟨decideForMe,all⟩
  exact revised ((all before).symm.trans (all later))

/- KU §§46–48，AA V 307、309–311。制作需要按规则学习的步骤。
若没有任何可教的步骤足以规定美，仍要解释天赋怎样给美的艺术以规则。
这里只用一项作品及其可教步骤。givesRule 记艺术家所禀赋的创作能力的作用，
不设每一步都必须在天赋与可教之间选一个来源。 -/
theorem trainedWork {Work Step : Type} (fine : Work → Prop)
    (requires : Work → Step → Prop) (taught sufficient : Step → Prop)
    (givesRule : Work → Prop) (w : Work) (art : fine w)
    (school : ∀ x, fine x → ∃ s, requires x s ∧ taught s)
    (noRecipe : ∀ s, taught s → ¬ sufficient s)
    (gift : ∀ x, fine x → givesRule x) :
    givesRule w ∧ (∃ s, requires w s ∧ taught s ∧ ¬ sufficient s) ∧
    ¬ (∀ x, givesRule x → ∀ s, requires x s → ¬ taught s) := by
  obtain ⟨s,needed,canTeach⟩ := school w art
  have g := gift w art
  exact ⟨g,⟨s,needed,canTeach,noRecipe s canTeach⟩,fun ban => ban w g s needed canTeach⟩

/- KU §§83–84，AA V 431、434–436。康德把同一个人就其自然条件和
就其道德立法来考察。区分人和目的，记录此人就某一方面的目的依赖。
人作为自然存在者可以有附条件的目的，同时在道德考察下有不再以另一
目的为条件的地位。后一地位是传入的主张，其正当性仍须从立法说明。 -/
theorem samePerson {Person End : Type} (natural : Person → Prop)
    (requires : End → End → Prop) (inNature inMorals : Person → End) (a : Person)
    (embodied : natural a)
    (conditioned : ∀ b, natural b → ∃ y, y ≠ inNature b ∧ requires (inNature b) y)
    (final : FinalEnd requires (inMorals a)) :
    natural a ∧ ¬ FinalEnd requires (inNature a) ∧ inNature a ≠ inMorals a ∧
      ¬ (∀ b, natural b → ¬ FinalEnd requires (inMorals b)) := by
  have depends := conditioned a embodied
  refine ⟨embodied,fun h => h depends,?_,fun all => all a embodied final⟩
  intro eq
  rw [eq] at depends
  exact final depends

/- AA V 434.7–8、435.15–35。康德把终极目的同无条件立法联系起来。
这里限定在我们能辨认的目的及其主体。finalEndUnconditioned 排除有条件的规定，
本式接着从给定的目的追到立法条件。要肯定主体有无条件立法的能力，
还须接受从双重否定到肯定立法的步骤。 -/
theorem legislatorOfAnEnd {Person End : Type}
    (requires : End → End → Prop) (subject : End → Person)
    (known : End → Prop) (legislates moral : Person → Prop)
    (condition : ∀ e, known e → ¬ legislates (subject e) → ∃ y, y ≠ e ∧ requires e y)
    (identify : ∀ e, known e → legislates (subject e) → moral (subject e))
    (e : End) (recognized : known e) (final : FinalEnd requires e) :
    ¬ ¬ legislates (subject e) ∧
      ((¬ ¬ legislates (subject e) → legislates (subject e)) → moral (subject e)) := by
  have h : ¬ ¬ legislates (subject e) := fun absent => final (condition e recognized absent)
  exact ⟨h,fun stable => identify e recognized (stable h)⟩

end Judgment
section PracticalTable
open KpV.Section8Notes

/- KpV §8 附注二，AA V 39–41。康德自己主张表已穷尽质料根据。
四个格位都有代表，在逻辑上仍容许任一格有未列名的成员。some 保留六个
名称和原位置，none 指形式上另留的位置。这里没有提出第七种历史学说。 -/
theorem populatedCells (s : Standpoint) (l : Location) :
    ∃ classify : Option NamedMaterialGround → Standpoint × Location,
      (∀ g, classify (some g) = (standpoint g,location g)) ∧
      (∀ a b, ∃ g, classify (some g) = (a,b)) ∧
      (∃ x, classify x = (s,l) ∧ ¬ ∃ g, x = some g) := by
  let classify : Option NamedMaterialGround → Standpoint × Location
    | none => (s,l)
    | some g => (standpoint g,location g)
  refine ⟨classify,fun _ => rfl,?_,none,rfl,?_⟩
  · intro a b
    obtain ⟨g,h,k⟩ := eachCellRepresented a b
    exact ⟨g,Prod.ext h k⟩
  · rintro ⟨_,h⟩
    cases h
end PracticalTable
end PhilosophyLean.RevisitKant
