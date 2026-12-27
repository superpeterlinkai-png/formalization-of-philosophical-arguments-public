import PhilosophyLean.KantCritiques

/- 先读对应页的逐条解释。每个条目标注了这份补证检验的读法和边界。 -/
namespace Recheck.KrV
open PhilosophyLean.KantCritiques.KrV
open PhilosophyLean.KantCritiques.KrV.APath1781
open PhilosophyLean.KantCritiques.KrV.CriticalUse

/-- 对每个观察叶，至少能举一个使它与目标命题有别的情形。 -/
def avoids {W : Type} {w : W} {L : (W → Prop) → Prop} (target : W → Prop) :
    {p : W → Prop} → Ground w L p → Prop
  | p, .observation _ _ => ∃ v, ¬(p v ↔ target v)
  | _, .principle _ => True
  | _, .infer l r => avoids target l ∧ avoids target r

-- @14 预见倒塌可依赖经验，同时每个观察叶都与本次倒塌这个命题有真值上的分别。|失去支撑和经验规则各有一个可与结论区分的情形。检验追到每一片观察叶，未要求整组前提不蕴涵结论。
theorem predictionWithoutSeeing :
    ∃ t : Ground (true,true) (fun _ => False) (fun b => b.2 = true),
      ¬ t.Direct ∧ ¬ t.Independent ∧ avoids (fun b => b.2 = true) t := by
  let lost : Ground (true,true) (fun _ => False) (fun b => b.1 = true) :=
    .observation rfl ⟨(false,false),Bool.noConfusion⟩
  let falls : Ground (true,true) (fun _ => False) (fun b => b.1 = true → b.2 = true) :=
    .observation (fun _ => rfl) ⟨(true,false),fun h => Bool.noConfusion (h rfl)⟩
  exact ⟨.infer lost falls, fun h => h, fun h => h.1,
    ⟨(true,false), fun h => Bool.noConfusion (h.mp rfl)⟩,
    ⟨(false,false), fun h => Bool.noConfusion (h.mp (fun h => False.elim (Bool.noConfusion h)))⟩⟩

-- @14 仅要求根节点是推论且证明依赖经验，仍能在叶端直接观察到同一个结论。|沿用前一条的情形域和空许可域。把已见倒塌从叶端引入，先推回失去支撑再推出倒塌。反向条件句是专设的反例前提。
theorem rootOnly :
    ∃ t : Ground (true,true) (fun _ => False) (fun b => b.2 = true),
      ¬ t.Direct ∧ ¬ t.Independent ∧ ¬ avoids (fun b => b.2 = true) t := by
  let seen : Ground (true,true) (fun _ => False) (fun b => b.2 = true) :=
    .observation rfl ⟨(false,false),Bool.noConfusion⟩
  let back : Ground (true,true) (fun _ => False) (fun b => b.2 = true → b.1 = true) :=
    .observation (fun _ => rfl) ⟨(false,true),fun h => Bool.noConfusion (h rfl)⟩
  let again : Ground (true,true) (fun _ => False) (fun b => b.1 = true → b.2 = true) :=
    .observation (fun _ => rfl) ⟨(true,false),fun h => Bool.noConfusion (h rfl)⟩
  refine ⟨.infer (.infer seen back) again, fun h => h, fun h => h.1.1, ?_⟩
  intro h
  obtain ⟨_, contra⟩ := h.1.1
  exact contra Iff.rfl

-- @33 从尚未指定终点的一般思维项开始，若每项已是直观或能沿中介到达等级更低的项，就有一条长度不超过起点等级的路径通向直观。|把自然数等级的下降和不会停在非直观上两项明列。这里给出一条可行路径，未断言任意绕道也终止。
theorem reachesIntuition {X : Type} (immediate : X → Prop) (link : X → X → Prop)
    (rank : X → Nat)
    (step : ∀ x, immediate x ∨ ∃ y, link x y ∧ rank y < rank x) (x : X) :
    ∃ n y, n ≤ rank x ∧ Steps link x n y ∧ immediate y := by
  suffices h : ∀ k z, rank z ≤ k → ∃ n y, n ≤ rank z ∧ Steps link z n y ∧ immediate y from
    h (rank x) x (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro z bound
    rcases step z with good | ⟨_, _, less⟩
    · exact ⟨0, z, Nat.zero_le _, .beginAt, good⟩
    · exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le less bound))
  | succ k ih =>
    intro z bound
    rcases step z with good | ⟨a, za, less⟩
    · exact ⟨0, z, Nat.zero_le _, .beginAt, good⟩
    obtain ⟨n, y, le, path, good⟩ := ih a (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le less bound))
    refine ⟨n+1, y, Nat.lt_of_le_of_lt le less, ?_, good⟩
    clear good le
    induction path with
    | beginAt => exact .more .beginAt za
    | more _ next prev => exact .more prev next

-- @33 在自然数上可设置中介关系和直观条件，使每一点都有下一步，且确有点满足直观条件，但从 1 出发走任意有限步都到不了满足直观条件的点。|用自然数后继作反例。若容许的路径另有终止理由，必须另行说明。
theorem endlesslyMediated :
    ∃ (link : Nat → Nat → Prop) (immediate : Nat → Prop),
      (∀ x, ∃ y, link x y) ∧ (∃ y, immediate y) ∧
      ¬ ∃ n y, Steps link 1 n y ∧ immediate y := by
  refine ⟨fun x y => y = x+1, fun y => y = 0, fun x => ⟨x+1,rfl⟩, ⟨0,rfl⟩, ?_⟩
  rintro ⟨n, y, path, h⟩
  change y = 0 at h
  cases path with
  | beginAt => exact Nat.noConfusion h
  | more _ next => exact Nat.noConfusion (next.symm.trans h)

-- @160 按学院版的给三求四，若第一项为正且能整除中间两项之积，交叉乘积式给出唯一自然数第四项。|整除使第四项留在自然数内。若用比值读法，还要检查分母。纸本给二求三的连比例是其中一例。
theorem fourthTerm (a b c : Nat) (pos : 0 < a) (whole : a ∣ b*c) :
    ∃ d, a*d = b*c ∧ ∀ e, a*e = b*c → e = d := by
  obtain ⟨d,h⟩ := whole
  exact ⟨d, h.symm, fun _ k => Nat.mul_left_cancel pos (k.trans h)⟩

inductive Material where | wax | clay
inductive Change where | melts | hardens

-- @297 给出日照和材料名称，尚可有两套各自单值的反应规则。一套使蜡熔、泥硬，另一套给蜡不同的结果，故仅凭蜡受照判不定蜡会熔。|方向从已知受照与材料到将来的变化。反应规律尚未作为已知项，第二套仅是逻辑替代，未主张符合实测。
theorem sunlight :
    ∃ law : Bool → Material → Change,
      law true .wax = .melts ∧ law true .clay = .hardens ∧
      law false .wax ≠ .melts ∧
      ¬ FormCriterion (fun _ : Bool => (true, Material.wax)) (fun w => law w .wax = .melts) := by
  let law : Bool → Material → Change
    | true, .wax => .melts
    | _, _ => .hardens
  refine ⟨law, rfl, rfl, Change.noConfusion, ?_⟩
  intro test
  exact Change.noConfusion ((formCriterionIff _ _).mp test true false rfl rfl)

-- @306 若意识到客观不足就确有不足，那么加强后的信恰好要求主观充分并自知客观不足。反过来，凡简式信都达到加强式，当且仅当主观充分时客观不足就能被意识到。|自知的可靠性与能否觉察分开假定，避免把信者的自我判断悄悄当成客观状况。
theorem awareBelief (s o a : Prop) (sound : a → ¬o) :
    (acknowledged s o a ↔ s ∧ a) ∧
    ((Faith s o → acknowledged s o a) ↔ (s → ¬o → a)) := by
  exact ⟨⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,sound h.2⟩,h.2⟩⟩,
    ⟨fun h x y => (h ⟨x,y⟩).2, fun h g => ⟨g,h g.1 g.2⟩⟩⟩

-- @306 若只按主体是否自认根据不足来分类，即使主观充分且自认不足，也还容许根据其实充分。|这个例子只比较两种读取“看作”的方式。若要求自我判断可靠，上一项便说明怎样回到加强式。
theorem mistakenAssessment :
    ∃ s o a : Prop, (s ∧ a) ∧ Knowledge s o ∧ ¬ acknowledged s o a :=
  ⟨True,True,True,⟨True.intro,True.intro⟩,⟨True.intro,True.intro⟩,fun h => h.1.2 True.intro⟩

-- @123 给定总步数 n，若每一份保存的计数都和从 (0,0) 起按规则走到相应步数所得的计数相同，则任取不超过 n 的 i，用第 i 步的存档，缺档时从头重算这 i 步，再走 n−i 步，结果都等于从头计数 n 步所得。|把读取旧值和从零重算写成同一操作的两支，证明两支一致所需的条件是每个实际保存的值都正确。未解释人怎样记住已走的步数。
theorem replayCounter (n : Nat) (saved : Nat → Option (Nat × Nat))
    (faithful : ∀ i v, saved i = some v → v = countFrom (0,0) i) :
    ∀ i, i ≤ n →
      countFrom ((saved i).getD (countFrom (0,0) i)) (n-i) = countFrom (0,0) n := by
  intro i le
  have replay := (Principles1781.rebuildPrefix n).1 i le
  cases e : saved i with
  | none => exact replay
  | some v =>
    change countFrom v _ = _
    rw [faithful i v e]
    exact replay

-- @33 若每走一步中介自然数等级都严格下降，且没有后继的项都是直观，则对任意从 x 到 y 的 n 步中介链，n 加终点 y 的等级不超过起点 x 的等级，且若 y 已无后继，y 就是直观。|检验任一给定路径。与前一个存在结论相比，等级下降在这里适用于所有边。
theorem allMediations {X : Type} (immediate : X → Prop) (link : X → X → Prop)
    (rank : X → Nat) (decrease : ∀ x y, link x y → rank y < rank x)
    (endAt : ∀ y, (∀ z, ¬link y z) → immediate y) {x y : X} {n : Nat}
    (chain : Steps link x n y) :
    n + rank y ≤ rank x ∧ ((∀ z, ¬link y z) → immediate y) := by
  refine ⟨?_, endAt y⟩
  induction chain with
  | beginAt => rw [Nat.zero_add]; exact Nat.le_refl _
  | @more n a b _ edge ih =>
    rw [Nat.succ_add, ← Nat.add_succ]
    exact Nat.le_trans (Nat.add_le_add_left (decrease a b edge) n) ih

-- @145 逐一加单位的计数法若起初和末尾的零头都不满十，它给出某个末态，恰当总量等于初量加步数。|把十个一归作一十。这里还用到了零头范围可保证同量的表示唯一。
theorem regroup (p q : Nat × Nat) (s : p.2 < 10) (t : q.2 < 10) (n : Nat) :
    countFrom p n = q ↔ amount q = amount p + n := by
  obtain ⟨u,v⟩ := groupingPreserves p s n
  constructor
  · intro e
    exact (congrArg amount e.symm).trans u
  · intro e
    unfold amount at e u
    exact Prod.ext (by omega) (by omega)

-- @145 同一计数法既给出七加五得十二，也给出弗雷格所举十三万五千六百六十四加三万七千八百六十三得十七万三千五百二十七。|前一式见 B15–16，后一式见《算术基础》第 6 页。运算可统一，证明根据属于哪一类仍须分别讨论。
theorem twoSizes :
    countFrom (0,7) 5 = (1,2) ∧ countFrom (13566,4) 37863 = (17352,7) :=
  ⟨(regroup _ _ (by decide) (by decide) _).mpr (by decide),
   (regroup _ _ (by decide) (by decide) _).mpr (by decide)⟩

-- Reading exercise.

open Principles1781 Analogies1781 FirstConflict

/-- 0125. An intermediate witness can repeat the only positive mark. -/
theorem repeatedMark :
    ∃ r : Bool → Bool → Prop, r false true ∧
      (∀ d, r false d → ∃ c, r false c ∧ r c d) ∧
      (∀ n, Descent r false true n) ∧
      ¬ ∃ c, r false c ∧ r c true ∧ c ≠ true := by
  let r := fun (_ y : Bool) => y = true
  have step : ∀ d, r false d → ∃ c, r false c ∧ r c d :=
    fun d hd => ⟨d,hd,hd⟩
  exact ⟨r,rfl,step,fun n => degreeSteps step n true rfl,
    fun ⟨_,pos,_,diff⟩ => diff pos⟩

/-- AA IV 117. Finite chains of genuinely different marks. Order is
    explicit here. Each new mark is below every preceding mark. -/
theorem distinctDegrees {D : Type} (r : D → D → Prop) (z : D)
    (trans : ∀ a b c, r a b → r b c → r a c)
    (asym : ∀ a b, r a b → ¬ r b a)
    (lessen : ∀ d, r z d → ∃ c, r z c ∧ r c d)
    (n : Nat) (d : D) (pos : r z d) :
    ∃ f : Nat → D, f 0 = d ∧ (∀ i, i ≤ n → r z (f i)) ∧
      ∀ i j, i < j → j ≤ n → r (f j) (f i) ∧ f i ≠ f j := by
  induction n generalizing d with
  | zero =>
    exact ⟨fun _ => d,rfl,fun _ _ => pos,fun i j h k => by omega⟩
  | succ n ih =>
    obtain ⟨c,hc,cd⟩ := lessen d pos
    obtain ⟨f,first,alive,down⟩ := ih c hc
    let g : Nat → D := fun i => match i with
      | 0 => d
      | k+1 => f k
    refine ⟨g,rfl,?_,?_⟩
    · intro i hi
      cases i with
      | zero => exact pos
      | succ k => exact alive k (Nat.le_of_succ_le_succ hi)
    · intro i j ij bound
      cases j with
      | zero => omega
      | succ k =>
        cases i with
        | succ m => exact down m k (by omega) (by omega)
        | zero =>
          have h : r (f k) d := by
            cases k with
            | zero => rwa [first]
            | succ m =>
              have smaller := (down 0 (m+1) (by omega) (by omega)).1
              rw [first] at smaller
              exact trans _ _ _ smaller cd
          change r (f k) d ∧ d ≠ f k
          exact ⟨h,fun e => by rw [← e] at h; exact asym _ _ h h⟩

/-- For this proof of the antithesis it suffices that *one* earlier
    condition agrees with the putative beginning. -/
theorem oneEarlierMatch {T K : Type} (prior : T → T → Prop) (world : T → Prop)
    (c : T → K)
    (matchOne : ∀ t, Begins prior world t → ∃ u, prior u t ∧ c t = c u)
    (law : ∀ t, Begins prior world t → HasGround c world t) :
    ¬ ∃ t, Begins prior world t := by
  rintro ⟨t,ht⟩
  obtain ⟨u,earlier,same⟩ := matchOne t ht
  exact ht.2.2 u earlier ((sufficientAt c world t).mp (law t ht) u same)

/-- When time is linearly ordered and a beginning b is given, agreement
    with every earlier instant at b already covers the empty prefix. -/
theorem emptyPrefix {T K : Type} (prior : T → T → Prop) (world : T → Prop)
    (c : T → K) (total : ∀ x y, x = y ∨ prior x y ∨ prior y x)
    (tr : ∀ x y z, prior x y → prior y z → prior x z)
    (b : T) (beg : Begins prior world b) :
    (∀ u, prior u b → c b = c u) ↔
    ∀ u t, prior u t → (∀ v, prior v t → ¬ world v) → c t = c u := by
  constructor
  · intro h u t ut free
    rcases total t b with eq | tb | bt
    · subst t; exact h u ut
    · exact (h t tb).symm.trans (h u (tr u t b ut tb))
    · exact False.elim (free b bt beg.1)
  · exact fun h u ub => h u b ub beg.2.2

end Recheck.KrV
