namespace Recheck.VellemanStudy

/- 〈认识上的自由〉第 50 页注 5–6、第 52–59 页。
   输入 none 表示医生沉默，输出 none 表示护士没有送病人去任何一处。
   s 是这次说出的地点，E 另列有把握说了就去的地点。 -/
variable {D : Type}

def Fits (s : D) (E : D → Prop) (f : Option D → Option D) :=
  f none = none ∧ f (some s) = some s ∧ ∀ d, E d → f (some d) = some d

/-- 对未列出的地点一概不动，是和手头证据相容的一种反应。 -/
def cautious [DecidableEq D] (s : D) (E : D → Prop) [DecidablePred E] :
    Option D → Option D
  | none => none
  | some d => if d = s ∨ E d then some d else none

theorem cautiousFits [DecidableEq D] (s : D) (E : D → Prop) [DecidablePred E] :
    Fits s E (cautious s E) := by
  exact ⟨rfl, by simp [cautious], fun d h => by simp [cautious, h]⟩

/-- 在实际成行和沉默便不成行之外，确定有证据担保的预告范围。 -/
theorem supported [DecidableEq D] (s : D) (E : D → Prop) [DecidablePred E] (d : D) :
    (∀ f, Fits s E f → f (some d) = some d) ↔ d = s ∨ E d := by
  constructor
  · intro h
    have q := h _ (cautiousFits s E)
    by_cases b : d = s ∨ E d
    · exact b
    · simp [cautious, b] at q
  · intro h f hf
    rcases h with rfl | h
    · exact hf.2.1
    · exact hf.2.2 _ h

/-- 不知道护士对化验室的反应时，两种反应同样符合实际记录与沉默测试。 -/
theorem untried [DecidableEq D] (s lab : D) (ne : lab ≠ s) :
    ∃ f g, Fits s (fun _ => False) f ∧ Fits s (fun _ => False) g ∧
      f (some lab) = some lab ∧ g (some lab) = none := by
  refine ⟨id, cautious s (fun _ => False), ⟨rfl, rfl, fun _ _ => rfl⟩,
    cautiousFits _ _, rfl, ?_⟩
  simp [cautious, ne]

/- 传记事先写去 d。readBack d 是医生读过这条以后实际说的话。
   只记最后去向的传记，要在每一种符合既有证据的反应下都兑现。 -/
def Assured (s : D) (E : D → Prop) (readBack : D → Option D) (d : D) :=
  ∀ f, Fits s E f → f (readBack d) = some d

/-- 不先假定医生会照读，也不先假定护士只能把病人送去发言中提到的地方。 -/
theorem entry [DecidableEq D] (s : D) (E : D → Prop) [DecidablePred E]
    (readBack : D → Option D) (d : D) :
    Assured s E readBack d ↔ readBack d = some d ∧ (d = s ∨ E d) := by
  have same : Fits s E id := ⟨rfl, rfl, fun _ _ => rfl⟩
  constructor
  · intro h
    have said : readBack d = some d := h id same
    exact ⟨said, (supported s E d).mp (fun f hf => by simpa only [said] using h f hf)⟩
  · rintro ⟨said, ok⟩ f hf
    rw [said]
    exact (supported s E d).mpr ok f hf

/-- 第 57 页注 11 和第 59 页。读到手术室后的言行相同，
    换一条记载，照本宣读和一心去手术室就有不同的结果。 -/
theorem twoReaders [DecidableEq D] (s lab : D) (ne : lab ≠ s)
    (E : D → Prop) [DecidablePred E] (ok : E lab) :
    let echo := fun d : D => some d
    let want := fun _ : D => some s
    echo s = want s ∧ Assured s E echo s ∧ Assured s E want s ∧
    Assured s E echo lab ∧ (∀ d, Assured s E want d ↔ d = s) ∧
    ¬ Assured s E want lab := by
  intro echo want
  have unique : ∀ d, Assured s E want d ↔ d = s := by
    intro d
    rw [entry]
    exact ⟨fun h => (Option.some.inj h.1).symm, fun h => ⟨congrArg some h.symm, Or.inl h⟩⟩
  exact ⟨rfl, (entry _ _ _ _).mpr ⟨rfl, Or.inl rfl⟩, (unique s).mpr rfl,
    (entry _ _ _ _).mpr ⟨rfl, Or.inr ok⟩, unique, fun h => ne ((unique lab).mp h)⟩

/-- 第 58–59 页注 13。只设两个可去处，每次见到预告就改选另一处。
    护士实际照办一切合理预告，仍无一条关于去处的预告能写准。 -/
theorem contrarian (f : Option Bool → Option Bool)
    (obey : ∀ d, f (some d) = some d) :
    ¬ ∃ d : Bool, f (some (!d)) = some d := by
  rintro ⟨d, h⟩
  rw [obey] at h
  cases d <;> contradiction

/-- 第 59–60 页。过去相信的内容始终是「不会去化验室」。
    听者改听另一预告会改变该内容的真假，模型没有改写先前的信念。 -/
theorem earlierBelief (s lab : D) (ne : lab ≠ s) (E : D → Prop) (ok : E lab)
    (f : Option D → Option D) (hf : Fits s E f) :
    let earlier := fun outcome : Option D => outcome ≠ some lab
    earlier (f (some s)) ∧ ¬ earlier (f (some lab)) := by
  intro earlier
  rw [hf.2.1, hf.2.2 _ ok]
  exact ⟨fun h => ne (Option.some.inj h).symm, fun h => h rfl⟩

/- 〈决定怎样决定〉附录第 234 页。等对方先做是严格的时间限制。
   不预设各自只做一次，a t、b t 表示这一刻有该方相应的行动。 -/
def Waits (a b : Nat → Prop) :=
  ∀ t, a t → ∃ u, u < t ∧ b u

theorem cannotStart (a b : Nat → Prop) (ab : Waits a b) (ba : Waits b a) :
    ∀ t, ¬ a t ∧ ¬ b t := by
  intro t
  induction t using Nat.strongInductionOn
  case _ t ih =>
    constructor
    · intro ha
      obtain ⟨u, lt, hb⟩ := ab t ha
      exact (ih u lt).2 hb
    · intro hb
      obtain ⟨u, lt, ha⟩ := ba t hb
      exact (ih u lt).1 ha

/-- 一方先做、另一方跟上，仍可满足「甲做当且仅当乙也做」。
    只有后一方真正等到了对方先做。 -/
theorem oneGoesFirst :
    ∃ a b : Nat → Prop, ((∃ t, a t) ↔ ∃ t, b t) ∧ (∃ t, a t) ∧
      Waits b a ∧ ¬ Waits a b := by
  refine ⟨fun t => t = 0, fun t => t = 1, ⟨fun _ => ⟨1, rfl⟩, fun _ => ⟨0, rfl⟩⟩,
    ⟨0, rfl⟩, ?_, ?_⟩
  · intro t h
    exact ⟨0, by change t = 1 at h; omega, rfl⟩
  · intro h
    obtain ⟨u, lt, _⟩ := h 0 rfl
    exact Nat.not_lt_zero u lt

/-- 若没有起点，严格在先本身不足以排除两方一直在做。
    这项边界检验不把无始的历史当作书中的事例。 -/
theorem withoutFirst :
    ∃ a b : Int → Prop, (∃ t, a t) ∧ (∀ t, a t → ∃ u, u < t ∧ b u) ∧
      (∀ t, b t → ∃ u, u < t ∧ a u) := by
  refine ⟨fun _ => True, fun _ => True, ⟨0, trivial⟩, ?_, ?_⟩
  all_goals exact fun t _ => ⟨t - 1, by omega, trivial⟩

end Recheck.VellemanStudy
