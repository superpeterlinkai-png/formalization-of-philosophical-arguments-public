/-!
# Robert B. Brandom, From Empiricism to Expressivism (Harvard, 2014)
https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf
PDF 页比书页多 12。导言 pp. 1–4、29 把模态表达和抽象名词的用法相提并论。
全书对 Sellars 的重建、Brandom 对它的批评，以及下面检验解释的模型须分别辨认。
-/
namespace PhilosophyLean.Brandom

/-- 第一章，pp. 30–32、96–98。将一次话语实践中某种表达的两种作用分别记录。
断言某物的性质与把使用概念时的规则明说出来可以分开检验。 -/
structure Use (Token : Type) where
  describes : Token → Prop
  makesExplicit : Token → Prop

def exclusive {T : Type} (practice : Use T) :=
  ∀ t, practice.makesExplicit t → ¬practice.describes t

/-- 第一章 pp. 31、96–97。只把“科学是尺度”中涉及描述的部分写成
全称条件。这里的 scientific 表示处在其裁决权限内。它和算作某种
描述的表达究竟是否可被神经生理学词项取代，是两个不同判断。 -/
def scientificScope {T : Type} (p : Use T) (scientific : T → Prop) :=
  ∀ t, p.describes t → scientific t

theorem limited_authority {T : Type} (p : Use T) (explicitTerm : T)
    (h : p.makesExplicit explicitTerm) (sep : exclusive p) :
    ∃ scientific, scientificScope p scientific ∧ ¬scientific explicitTerm := by
  exact ⟨p.describes, fun _ x => x, sep explicitTerm h⟩

/-- 在同一组使用角色上，比较两个对普通描述的裁决。
普通描述的地位还要靠模态推论角色和种类词的分析来决定。 -/
theorem independent_axes :
    ∃ p : Use Bool, exclusive p ∧ p.makesExplicit true ∧ p.describes false ∧
      (∃ s, scientificScope p s ∧ ¬s true) ∧
      (∃ s, ¬ scientificScope p s ∧ ¬s true) := by
  let p : Use Bool := ⟨fun t => t = false, fun t => t = true⟩
  have sep : exclusive p := by
    intro t h
    change t = true at h
    subst t
    exact Bool.noConfusion
  exact ⟨p, sep, rfl, rfl, limited_authority p true rfl sep,
    fun _ => False, fun s => s false rfl, id⟩

/-- 第二章，pp. 99–107。这里专取“从刺激作出报告”的非推论入口。
RDRD 只取能判别这里的颜色这一维，概念把握用在理由实践中的地位表示。 -/
structure Reporter (Stimulus : Type) where
  soundsRed : Stimulus → Prop
  inReasons : Prop
  endorses : Stimulus → Prop

variable {Stimulus : Type}

def reliable (r : Reporter Stimulus) (red : Stimulus → Prop) :=
  ∀ x, r.soundsRed x ↔ red x

def report (r : Reporter Stimulus) (red : Stimulus → Prop) (x : Stimulus) :=
  reliable r red ∧ r.inReasons ∧ r.soundsRed x ∧ r.endorses x

/-- 第二章第 99–103 页，参看第 107 页。模型中报告红，刺激就是红，发话者参与理由实践且认可此
次所说的内容。首项靠对所有刺激都恰好辨准的强定义。书中第 107 页只说一般可靠，现实报告可以失误。 -/
theorem ascription_requires_reasons (r : Reporter Stimulus) (red : Stimulus → Prop)
    (x : Stimulus) (h : report r red x) : red x ∧ r.inReasons ∧ r.endorses x :=
  ⟨(h.1 x).mp h.2.2.1, h.2.1, h.2.2.2⟩

/-- 第二章第 99–103 页，参看第 107 页。在红物前，即使已限于可靠辨别者，也没有只凭逐项声音
反应就能判准谁作了红色报告的办法。观察者与鹦鹉反应表完全一样，参与理由实践和认可内容两项同时改变。 -/
theorem no_acoustic_test (red : Stimulus → Prop) (x : Stimulus) (hx : red x) :
    ¬∃ test : (Stimulus → Prop) → Prop,
      ∀ r : Reporter Stimulus, reliable r red → (test r.soundsRed ↔ report r red x) := by
  rintro ⟨test, correct⟩
  let person : Reporter Stimulus := ⟨red, True, fun _ => True⟩
  let parrot : Reporter Stimulus := ⟨red, False, fun _ => False⟩
  have classified : test red := (correct person (fun _ => Iff.rfl)).mpr
    ⟨fun _ => Iff.rfl, trivial, hx, trivial⟩
  exact ((correct parrot (fun _ => Iff.rfl)).mp classified).2.1

/-- 领带店的 John 仍能发出相同反应，在特定灯光下暂缓承诺。 -/
theorem withheld_endorsement (r : Reporter Stimulus) (red : Stimulus → Prop)
    {x : Stimulus} (reliableR : reliable r red) (hx : red x) (hold : ¬r.endorses x) :
    r.soundsRed x ∧ ¬report r red x :=
  ⟨(reliableR x).mpr hx, fun h => hold h.2.2.2⟩

/-- 第三章 pp. 140–144 与第四章 pp. 160–163。用允许哪些背景变动来刻画
一个实质推论的反事实稳定范围。背景变化的选取留在参数中。 -/
def stable {W : Type} (scope antecedent consequent : W → Prop) :=
  ∀ w, scope w → antecedent w → consequent w

theorem restrict_scope {W : Type} {small large p q : W → Prop}
    (sub : ∀ w, small w → large w) (h : stable large p q) : stable small p q :=
  fun w hw => h w (sub w hw)

theorem scope_matters :
    ∃ small large p q : Bool → Prop, (∀ w, small w → large w) ∧
      (∃ w, small w ∧ p w) ∧ stable small p q ∧ ¬stable large p q := by
  refine ⟨fun w => w = true, fun _ => True, fun _ => True, fun w => w = true,
    fun _ _ => trivial, ⟨true, rfl, trivial⟩, fun _ hw _ => hw, ?_⟩
  intro h
  cases h false trivial trivial

/-- 第四章 pp. 171–173。承诺与资格在实质推论中向不同方向追溯。
两条闭包条件为重建作的理想化，尤其第二条要求没有击败理由。 -/
structure Score (Content : Type) where
  committed : Content → Prop
  entitled : Content → Prop

def licenses {P : Type} (s : Score P) (p q : P) :=
  (s.committed p → s.committed q) ∧ (s.entitled p → s.entitled q)

theorem successive_licenses {P : Type} {s : Score P} {p q r : P}
    (pq : licenses s p q) (qr : licenses s q r) : licenses s p r :=
  ⟨fun h => qr.1 (pq.1 h), fun h => qr.2 (pq.2 h)⟩

theorem commitment_without_entitlement :
    ∃ s : Score Bool, licenses s true false ∧ s.committed true ∧
    s.committed false ∧ ¬s.entitled false :=
  ⟨⟨fun _ => True, fun _ => False⟩, ⟨id, id⟩, trivial, trivial, id⟩

/-- 第五章 pp. 174–176、198、215。明说某种推论习惯是一项语用功能。
即使两个社群都赞同同一模式，允许考察的情形仍会决定这个模式何时有效。
下式用一个有双重作用的表达检验“功能上排他”这一额外条件。 -/
theorem modal_coexistence {W : Type} {p q region : W → Prop}
    (holds : stable region p q) :
    ∃ practice : Use Unit, practice.makesExplicit () ∧ practice.describes () ∧
      ¬exclusive practice := by
  let practice : Use Unit := ⟨fun _ => stable region p q, fun _ => True⟩
  exact ⟨practice, trivial, holds, fun h => h () trivial holds⟩

/-- 第六章 pp. 219–223、230–234。个体在不同条件下是否延续可作为模态谓词。
把同一性解释成严格相等，就须接受这种谓词的可替换性。 -/
theorem divergent_persistence {Obj W : Type} (survives : Obj → W → Prop)
    {a b : Obj} {w : W} (ha : survives a w) (hb : ¬survives b w) : a ≠ b := by
  intro h
  cases h
  exact hb ha

/-- 第六章 pp. 232–233。每个索引内满足同一者可替换，在实际点以外
取值不同的两个模型里，一个模态谓词仍可异值。这里可及域包含全部两个点。 -/
def throughout (history : Bool → Bool → Prop) (x : Bool) := ∀ w, history w x

theorem substitution_not_locality :
    (∀ (h : Bool → Bool → Prop) (x y : Bool), x = y → throughout h x → throughout h y) ∧
    (∃ h k : Bool → Bool → Prop, (∀ x, h true x ↔ k true x) ∧
      throughout h true ∧ ¬throughout k true) := by
  constructor
  · intro _ _ _ eq h
    cases eq
    exact h
  · refine ⟨fun _ _ => True, fun w _ => w = true,
      fun _ => ⟨fun _ => rfl, fun _ => trivial⟩, fun _ => trivial, ?_⟩
    intro h
    cases h false

/-- 第七章 p. 244、265。点引号按表达在实践里所扮演的角色分类，
同一角色可以由不同语言里的词形体现。 -/
def sameRole {T R : Type} (role : T → R) (sample term : T) := role term = role sample

theorem interchangeable_samples {T R : Type} {role : T → R} {x y : T}
    (h : sameRole role x y) (z : T) : sameRole role x z ↔ sameRole role y z :=
  ⟨fun hx => hx.trans h.symm, fun hy => hy.trans h⟩

/-- 结尾 pp. 271–272。语义条件只限制何种词项能指称。要借此排除
某类存在者，还须保证每个存在者都能由这类词项指称。
为使反例具有内容，域中另有一个被普通名称指称的对象。 -/
def semanticRestriction {Name Obj : Type} (refers : Name → Obj → Prop)
    (nominal : Name → Prop) := ∀ n, nominal n → ∀ o, ¬refers n o

theorem semantic_gap :
    ∃ refers : Bool → Bool → Prop, semanticRestriction refers (fun n => n = true) ∧
      refers false false ∧ ∃ o, ∀ n, ¬refers n o := by
  refine ⟨fun n o => n = false ∧ o = false, ?_, ⟨rfl, rfl⟩, true, ?_⟩
  · rintro _ rfl _ ⟨e,_⟩
    cases e
  · rintro _ ⟨_,e⟩
    cases e

theorem extra_reference_premises {Name Obj : Type} {refers : Name → Obj → Prop}
    {nominal : Name → Prop} {abstractObject : Obj → Prop}
    (restriction : semanticRestriction refers nominal)
    (coverage : ∀ o, ∃ n, refers n o)
    (onlyNominal : ∀ n o, refers n o → abstractObject o → nominal n) :
    ∀ o, ¬abstractObject o := by
  intro o abstractO
  obtain ⟨n, names⟩ := coverage o
  exact restriction n (onlyNominal n o names abstractO) o names

end PhilosophyLean.Brandom


namespace PhilosophyLean.Brandom.Practice

/- 导言 pp. 2–8；第一章 pp. 41–45、48–50。p 是话语中一次承担的内容。
把问责限于承诺这一分量，资格不由问责产生。下面的箭头是实践中认可的
推论步骤，并非恰好有相同真值。在这个片段内只取单前提、无击败的情况。
-/
variable {C : Type}

inductive Chain (step : C → C → Prop) : C → C → Prop where
  | one {p q} : step p q → Chain step p q
  | more {p q r} : Chain step p q → step q r → Chain step p r

/-- 导言 pp. 2–4。谁承担哪项内容，谁便可被要求为它给出理由。
沿第 4 章既有的双重许可模型，推出间接结论也可受追问。 -/
theorem derivativeChallenge (s : Score C) (liable : C → Prop)
    (answer : ∀ x, s.committed x → liable x) {step : C → C → Prop}
    (respects : ∀ x y, step x y → licenses s x y) {p q : C}
    (start : s.committed p) (path : Chain step p q) : liable q := by
  have closed : licenses s p q := by
    clear start
    induction path with
    | one h => exact respects _ _ h
    | more _ h ih => exact successive_licenses ih (respects _ _ h)
  exact answer q (closed.1 start)

/-- 导言 pp. 6–7。把保留内容解释为仍可走完原有的构成性推论路径。
足以保留这些步骤的片段，须容纳每个步骤的终点。 -/
def closedUnder (part : C → Prop) (essential : C → C → Prop) :=
  ∀ x y, part x → essential x y → part y

theorem reportFragment {part : C → Prop} {essential : C → C → Prop}
    {x y : C} (entry : part x) (exitPoint : ¬ part y)
    (path : Chain essential x y) : ¬ closedUnder part essential := by
  intro cl
  apply exitPoint
  clear exitPoint
  induction path with
  | one h => exact cl _ _ entry h
  | more _ step ih => exact cl _ _ ih step

/-- 两个报告彼此相联，第三项在报告之外。仅有跨项联系不够。
导言所用强条件是有通向非报告的内容构成性联系。 -/
theorem internalLinks :
    ∃ part : Option Bool → Prop, ∃ edge : Option Bool → Option Bool → Prop,
      part (some true) ∧ ¬part none ∧ closedUnder part edge ∧
      ∀ x, part x → ∃ y, y ≠ x ∧ edge x y := by
  refine ⟨fun x => x ≠ none, fun x y => y ≠ none ∧ y ≠ x,
    by decide, fun h => h rfl, fun _ _ _ h => h.1, ?_⟩
  intro x hx
  cases x with
  | none => exact False.elim (hx rfl)
  | some b => cases b
              · exact ⟨some true, by decide, by decide, by decide⟩
              · exact ⟨some false, by decide, by decide, by decide⟩

/-- 第一章 pp. 41–42。两个有相同应用条件的词可有不同后果。
两个内容都可受追问。无法用入口和责任的资料统一读出后果。 -/
theorem upstreamGap :
    ¬ ∃ decode : (Bool → Bool → Prop) → (Bool → Prop) → Bool → Bool → Prop,
      ∀ (input : Bool → Bool → Prop) (due : Bool → Prop) (step : Bool → Bool → Prop),
        (∀ a, ∃ x, input x a) → (∀ a, due a) →
        (∀ a b, step a b → a ≠ b) → (∃ a b, step a b) →
        ∀ a b, decode input due a b ↔ step a b := by
  rintro ⟨d, ok⟩
  have gen := ok (· = ·) (fun _ => True)
  have f := gen (fun a b => a = true ∧ b = false) (fun a => ⟨a, rfl⟩)
    (fun _ => trivial) (by rintro _ _ ⟨rfl,rfl⟩; decide) ⟨true,false,rfl,rfl⟩
  have g := gen (fun a b => a = false ∧ b = true) (fun a => ⟨a, rfl⟩)
    (fun _ => trivial) (by rintro _ _ ⟨rfl,rfl⟩; decide) ⟨false,true,rfl,rfl⟩
  have bad := (g true false).mp ((f true false).mpr ⟨rfl,rfl⟩)
  cases bad.1

/-- 第一章图 1.1。补设元语言能逐一命名每个原子步骤。
用有次序的语对编码规则，成串使用由 Chain 给出。 -/
def says (text : C × C → Prop) (x y : C) := text (x, y)

theorem translate {s t : C → C → Prop} (h : ∀ x y, s x y → t x y)
    {x y : C} (path : Chain s x y) : Chain t x y := by
  induction path with
  | one step => exact .one (h _ _ step)
  | more _ step ih => exact .more ih (h _ _ step)

/-- 把每条认可的实质推论写为一对名字。检验一部规则表的充分性只需
检验基本步是否可表述、被表述的步骤是否确有许可。 -/
theorem explicate (step : C → C → Prop) (text : C × C → Prop)
    (sound : ∀ x y, text (x,y) → step x y)
    (covers : ∀ x y, step x y → text (x,y)) (x y : C) :
    Chain (says text) x y ↔ Chain step x y :=
  ⟨translate sound, translate covers⟩

/-- 在补设的语对语言内构造一部规则表。该构造没有保证表是有限的，
也没有把规则表从刺激记录中读出。 -/
theorem ruleBook (step : C → C → Prop) :
    ∃ text : C × C → Prop, ∀ x y, Chain (says text) x y ↔ Chain step x y :=
  ⟨fun pair => step pair.1 pair.2, explicate step _ (fun _ _ h => h) (fun _ _ h => h)⟩

/-- 把图 1.1 的明说结果接回导言的追问。 -/
theorem statedChallenge (s : Score C) (due : C → Prop)
    (answer : ∀ x, s.committed x → due x) (step : C → C → Prop)
    (h : ∀ x y, step x y → licenses s x y) :
    ∃ text : C × C → Prop, (∀ x y, Chain (says text) x y ↔ Chain step x y) ∧
      ∀ x y, s.committed x → Chain (says text) x y → due y := by
  obtain ⟨text, exactRules⟩ := ruleBook step
  exact ⟨text, exactRules, fun x y start path =>
    derivativeChallenge s due answer h start ((exactRules x y).mp path)⟩

end PhilosophyLean.Brandom.Practice

namespace PhilosophyLean.Brandom.Practice

/- 导言 pp. 11–14。把三个描述的可共同满足性放在同一对象上检验。
每个候选对象遗漏恰一项。两两可满足，且不存在满足三项的对象。
这是逻辑形式的模型。苹果的品种知识、饮料的可口性没有被作成定理。 -/
inductive Mark where
  | green | ripe | cultivar
  deriving DecidableEq

abbrev fits (omitted mark : Mark) : Prop := mark ≠ omitted

theorem paired_but_not_joint :
    (∀ x y, ∃ a, fits a x ∧ fits a y) ∧ ¬ ∃ a, ∀ x, fits a x := by
  constructor
  · intro x y
    cases x <;> cases y <;>
      first | exact ⟨.green, by decide⟩ | exact ⟨.ripe, by decide⟩ | exact ⟨.cultivar, by decide⟩
  · exact fun ⟨a,h⟩ => h a rfl

/-- 两个论域的所有二项相容判断一致，一个增添了全满足者。
任取仅接收二项表的判定器，不可能对两域都正确。 -/
theorem joint_not_recoverable :
    ¬ ∃ decode : (Mark → Mark → Prop) → Prop,
      ∀ (realizes : Option Mark → Mark → Prop),
        (decode (fun x y => ∃ a, realizes a x ∧ realizes a y) ↔
          ∃ a, ∀ x, realizes a x) := by
  rintro ⟨d,works⟩
  let model (extra : Prop) (a : Option Mark) (x : Mark) :=
    match a with
    | some m => fits m x
    | none => extra
  have table (extra : Prop) :
      (fun x y => ∃ a, model extra a x ∧ model extra a y) = (fun _ _ => True) := by
    funext x y
    obtain ⟨a,h⟩ := paired_but_not_joint.1 x y
    exact propext ⟨fun _ => trivial, fun _ => ⟨some a,h⟩⟩
  have yes := (works (model True)).mpr ⟨none,fun _ => trivial⟩
  rw [table True, ← table False] at yes
  obtain ⟨a,ha⟩ := (works (model False)).mp yes
  cases a with
  | none => exact ha .green
  | some m => exact ha m rfl

/-- p. 41。误贴指实际反应不适当。在反应确实体现倾向的那部分，
若直接以倾向裁决适当，误贴无处出现。改用独立规范后同一反应可误贴。 -/
def mislabels {S : Type} (react proper : S → Prop) := ∃ s, react s ∧ ¬ proper s

theorem disposition_test {S : Type} (react prone : S → Prop)
    (manifests : ∀ s, react s → prone s) (observed : ∃ s, react s) :
    ¬mislabels react prone ∧ ∃ proper, mislabels react proper := by
  obtain ⟨s,hs⟩ := observed
  exact ⟨fun ⟨x,r,n⟩ => n (manifests x r), fun x => x ≠ s, s,hs,fun n => n rfl⟩

/-- pp. 42–43。固定在实际条件下认可的推论，变更非实际条件下的许可。
即使实际链非空，也无法直接读出在全部测试条件下都稳健的步骤。 -/
theorem robustness_extra :
    ∃ good : Bool → Bool → Bool → Prop,
      Chain (good true) true false ∧
      ¬Chain (fun x y => ∀ c, good c x y) true false := by
  let good := fun c x y : Bool => c = true ∧ x ≠ y
  refine ⟨good, .one ⟨rfl,by decide⟩, ?_⟩
  intro path
  have bad := translate (t := fun _ _ => False)
    (fun _ _ h => Bool.false_ne_true (h false).1) path
  cases bad with
  | one h => exact h
  | more _ h => exact h

/- pp. 50–54，图 1.2–1.3。以一个可重复调用的、不完备的实践判别能力为起点。
some true 表主体认可推论，some false 表拒绝，none 表尚无判断。
解释者补入有限的待表述语对清单、读写及顺序操作。只生成肯定的条件句承诺。
没有写进表内的语对并不自动成为主体拒斥的推论。 -/
variable {C : Type}

def writeConditionals (judge : C → C → Option Bool) : List (C × C) → List (C × C)
  | [] => []
  | (x,y) :: more =>
    if judge x y = some true then (x,y) :: writeConditionals judge more
    else writeConditionals judge more

theorem conditional_entry (judge : C → C → Option Bool) (work : List (C × C)) (x y : C) :
    (x,y) ∈ writeConditionals judge work ↔ (x,y) ∈ work ∧ judge x y = some true := by
  induction work with
  | nil => simp [writeConditionals]
  | cons pair rest ih =>
    rcases pair with ⟨a,b⟩
    rw [writeConditionals]
    by_cases h : judge a b = some true
    · rw [if_pos h, List.mem_cons, ih, List.mem_cons]
      constructor
      · rintro (e|⟨m,t⟩)
        · cases e
          exact ⟨Or.inl rfl,h⟩
        · exact ⟨Or.inr m,t⟩
      · rintro ⟨e|m,t⟩
        · exact Or.inl e
        · exact Or.inr ⟨m,t⟩
    · rw [if_neg h,ih,List.mem_cons]
      refine ⟨fun ⟨m,t⟩ => ⟨Or.inr m,t⟩, ?_⟩
      rintro ⟨e|m,t⟩
      · cases e
        exact (h t).elim
      · exact ⟨m,t⟩

/-- 先实际编出表，再用图 1.1 的 explicate 往返传递任意长的推论链。
完整性只涉及待表述清单中的实践认可，不预设判别者全知或无误。 -/
theorem elaborated_paths (judge : C → C → Option Bool) (work : List (C × C)) (x y : C) :
    Chain (says (fun p => p ∈ writeConditionals judge work)) x y ↔
    Chain (fun a b => (a,b) ∈ work ∧ judge a b = some true) x y :=
  explicate _ _ (fun a b => (conditional_entry judge work a b).mp)
    (fun a b => (conditional_entry judge work a b).mpr) x y

/-- 误判会随明说保留下来。原本的认可与推论是否正确需分开。
缺失第二项判断不会被编译过程填满。 -/
theorem fallible_articulation :
    let j : Bool → Bool → Option Bool := fun a _ => if a then some true else none
    let w := [(true,false),(false,true)]
    let good : Bool → Bool → Prop := fun a b => a = false ∧ b = true
    ((true,false) ∈ writeConditionals j w ∧ ¬good true false) ∧
    (good false true ∧ (false,true) ∉ writeConditionals j w) := by
  decide

end PhilosophyLean.Brandom.Practice

namespace PhilosophyLean.Brandom.Practice
open Classical

variable {C : Type}

/-- 书页 42，鸟类学家例。把掌握的程度暂按能运用的推论路径比较。
专家与初学者可以同意旧的每个步骤，差别在于一项能越出旧范围的新后果。
仅添一步还不够，因为已有多步路径可能已达该处。 -/
theorem widerMastery {novice expert : C → C → Prop} {a b : C}
    (sub : ∀ x y, novice x y → expert x y)
    (field : C → Prop) (closed : closedUnder field novice)
    (starts : field a) (outside : ¬field b) (newStep : expert a b) :
    (∀ x y, Chain novice x y → Chain expert x y) ∧
    ∃ x y, Chain expert x y ∧ ¬ Chain novice x y :=
  ⟨fun _ _ p => translate sub p,
    a,b,.one newStep, fun p => reportFragment starts outside p closed⟩

/- 书页 43–45、50–55。重建者把某一步在规定变化下的稳健性
读作每种测试情形中都获认可。范围和判断来源须先给定。
下列程序的结果只报告“通过各项测试”，不把未判定当成已否定。 -/
def tested {S : Type} (judge : S → C → C → Option Bool)
    (sample : List S) (p q : C) : Bool :=
  sample.all (fun s => judge s p q == some true)

theorem tested_correct {S : Type} (judge : S → C → C → Option Bool)
    (sample : List S) (p q : C) :
    tested judge sample p q = true ↔ ∀ s, s ∈ sample → judge s p q = some true := by
  simp [tested, List.all_eq_true]

/-- 将前文条件句编写程序应用于多次测试的合取。对任意待写清单，
写入一个条件句恰好需要每个指定场合都认可相应推论。 -/
theorem write_tests {S : Type} (judge : S → C → C → Option Bool)
    (sample : List S) (work : List (C × C)) (p q : C) :
    (p,q) ∈ writeConditionals (fun a b => some (tested judge sample a b)) work ↔
      (p,q) ∈ work ∧ ∀ s, s ∈ sample → judge s p q = some true := by
  rw [conditional_entry]
  simp only [Option.some.injEq, tested_correct]

/-- 在允许任意判断分布的模型里，要由清单上所有回答一概判定
全域稳健性，清单必须覆盖测试域。缺失情形处改成拒绝即可分离。 -/
theorem robust_readout {S : Type} (sample : List S) :
    (∃ read : List (Option Bool) → Prop, ∀ j : S → Option Bool,
      read (sample.map j) ↔ ∀ s, j s = some true) ↔ ∀ s, s ∈ sample := by
  constructor
  · rintro ⟨read,ok⟩ s
    apply Classical.byContradiction
    intro missing
    let yes := fun _ : S => some true
    let no := fun t : S => if t = s then some false else some true
    have agree (xs : List S) (absent : s ∉ xs) : xs.map yes = xs.map no := by
      induction xs with
      | nil => rfl
      | cons t xs ih =>
        have ne : t ≠ s := fun e => absent (List.mem_cons.mpr (Or.inl e.symm))
        have rest : s ∉ xs := fun mem => absent (List.mem_cons.mpr (Or.inr mem))
        have sameHead : yes t = no t := (if_neg ne).symm
        rw [List.map_cons,List.map_cons,sameHead,ih rest]
    have same := agree sample missing
    have pos := (ok yes).mpr (fun _ => rfl)
    rw [same] at pos
    have wrong := (ok no).mp pos s
    simp [no] at wrong
  · intro covers
    refine ⟨fun xs => ∀ v, v ∈ xs → v = some true, ?_⟩
    intro j
    constructor
    · intro h s
      exact h _ (List.mem_map.mpr ⟨s,covers s,rfl⟩)
    · intro h v hv
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp hv
      exact h s

end PhilosophyLean.Brandom.Practice

namespace PhilosophyLean.Brandom.Practice

variable {X C : Type}

/- 导言第 16–17 页。若理论状态能从行为记录中读出，记录相同的候选者
一定不能在该状态上有别。反向在谓词层构造定义，并不保证原语言可表达。 -/
theorem definedByConduct {D : Type} (record : X → D) (theory : X → Prop) :
    (∃ p : D → Prop, ∀ x, theory x ↔ p (record x)) ↔
    ∀ x y, record x = record y → (theory x ↔ theory y) := by
  constructor
  · rintro ⟨p,h⟩ x y e
    rw [h x,h y,e]
  · intro h
    exact ⟨fun d => ∃ x, record x = d ∧ theory x, fun x =>
      ⟨fun t => ⟨x,rfl,t⟩, fun ⟨y,eq,t⟩ => (h _ _ eq).mp t⟩⟩

/-- 导言第 16–17 页。把状态第一位记为行为反应，两种记录都有来源。第二位取真却
无法仅用记录定义。从状态到记录的映射是预设。例子没有量过某一理论对行为的预测表现。 -/
theorem predicts_not_defines :
    let recd := fun s : Bool × Bool => s.1
    let latent := fun s : Bool × Bool => s.2 = true
    (∀ b, ∃ s, recd s = b) ∧
    ¬∃ p : Bool → Prop, ∀ s, latent s ↔ p (recd s) := by
  intro recd latent
  refine ⟨fun b => ⟨(b,false),rfl⟩,?_⟩
  intro h
  exact Bool.false_ne_true (((definedByConduct recd latent).mp h (true,true) (true,false) rfl).mp rfl)

/-- pp. 21–23。仅检验保留内容所不可缺的推论联系。所要保留的体验报告
是 seed，report 为全部候选体验报告。闭合性不等于知识资格。 -/
theorem autonomous_layer (seed report : C → Prop) (link : C → C → Prop) :
    (∃ layer : C → Prop, (∀ x, seed x → layer x) ∧
        (∀ x, layer x → report x) ∧ closedUnder layer link) ↔
    (∀ x, seed x → report x) ∧ (∀ x y, seed x → Chain link x y → report y) := by
  constructor
  · rintro ⟨p,inside,sub,cl⟩
    refine ⟨fun x hx => sub x (inside x hx), ?_⟩
    intro x y hx chain
    by_cases hy : p y
    · exact sub _ hy
    · exact (reportFragment (inside x hx) hy chain cl).elim
  · rintro ⟨start,paths⟩
    refine ⟨fun y => seed y ∨ ∃ x, seed x ∧ Chain link x y, fun _ h => Or.inl h, ?_, ?_⟩
    · rintro y (s | ⟨x,h,e⟩)
      · exact start y s
      · exact paths x y h e
    · rintro y z (s | ⟨x,h,e⟩) k
      · exact Or.inr ⟨y,s,.one k⟩
      · exact Or.inr ⟨x,h,.more e k⟩

/-- 仍允许报告之间相互构成。每项都有别项参与，未排除整体自足。 -/
theorem dependence_among_reports :
    ∃ report : Option Bool → Prop, ∃ link : Option Bool → Option Bool → Prop,
      report (some true) ∧ ¬report none ∧
      (∀ x, report x → ∃ y, y ≠ x ∧ link x y) ∧
      (∀ x y, report x → Chain link x y → report y) := by
  obtain ⟨p,l,h,k,c,t⟩ := internalLinks
  exact ⟨p,l,h,k,t,((autonomous_layer p p l).mp
    ⟨p,fun _ v => v,fun _ v => v,c⟩).2⟩

/-- p. 27 预告第六章。若同一个可能变化能区分这两个被指称物的持续条件，
替换就会失败。这里要求检验性质对两词都适用。 -/
theorem distinct_by_persistence (keep : C → X → Prop) (x y : X)
    (test : ∃ c, keep c x ∧ ¬ keep c y) : x ≠ y := by
  rintro rfl
  obtain ⟨_,h,n⟩ := test
  exact n h

/-- 以两个分类函数的核为各自的同一判准。对某一对输入，两个判准的
答案不同，却仍可能在另一个输入上同指。这里只检验由全局差异到逐项差异的一步。 -/
theorem sortal_scope :
    let a := fun z : Bool × Bool => z.1
    let b := fun z : Bool × Bool => z.2
    (∃ x y, a x = a y ∧ b x ≠ b y) ∧
    (∃ x y, b x = b y ∧ a x ≠ a y) ∧
    (∃ x, a x = b x ∧ ¬∃ p : Bool → Prop, p (a x) ∧ ¬p (b x)) := by
  intro a b
  refine ⟨⟨(false,false),(false,true),rfl,Bool.false_ne_true⟩,
    ⟨(false,false),(true,false),rfl,Bool.false_ne_true⟩,
    (false,false),rfl,?_⟩
  rintro ⟨_,h,n⟩
  exact n h

end PhilosophyLean.Brandom.Practice

namespace PhilosophyLean.Brandom.Categories

open Practice

variable {X T W O C : Type}

/-! 第一章书页 30–40。以使用场合为判定单位。一个词在两处的用途
可以不同。把用途直接当作概念所属的种类，须另查同一概念各次使用有无差别。 -/

theorem oneConceptTwoUses :
    ∃ (p : Use Bool) (concept : Bool → Unit),
      exclusive p ∧ p.makesExplicit true ∧ p.describes false ∧
      ¬∃ kind : Unit → Prop, ∀ t, p.describes t ↔ kind (concept t) := by
  obtain ⟨p,sep,m,d,_⟩ := independent_axes
  refine ⟨p,fun _ => (),sep,m,d,?_⟩
  intro classify
  exact sep true m (((definedByConduct _ _).mp classify false true rfl).mp d)

/-- pp. 37–38。只取固定方向上用自然数计量、质量为正、给定合力的
简化片段。用方程排除两次相同输入有相异加速度。方程的物理地位、
它对“力”和“质量”概念的构成作用，都不是算术的后果。 -/
theorem accelerationRule (force mass accel : W → Nat)
    (law : ∀ w, force w = mass w * accel w) {s t : W}
    (positive : 0 < mass s) (f : force s = force t) (m : mass s = mass t) :
    accel s = accel t := by
  apply Nat.mul_left_cancel positive
  rw [← law s,f,law t,m]

/-- 把此处的补设拿掉，零质量方程不再选出唯一结果。 -/
theorem degenerateEquation :
    ∃ a b : Nat, a ≠ b ∧ 0 * a = 0 * b := ⟨0,1,by decide,rfl⟩

/-- pp. 38–40，回接 pp. 51–55。若各项推论在同类情形下有相同判断，
则每类取一个代表就足够。所用分类、代表、判断不变性及清单均须另给。
算法并没有要求先会使用一个模态词。 -/
theorem representativeTests (kind : W → X) (judge : W → C → C → Option Bool)
    (sample : List W) (work : List (C × C))
    (rep : ∀ w, ∃ v, v ∈ sample ∧ kind w = kind v)
    (uniform : ∀ w v, kind w = kind v → ∀ p q, judge w p q = judge v p q) (p q : C) :
    (p,q) ∈ writeConditionals (fun a b => some (tested judge sample a b)) work ↔
      (p,q) ∈ work ∧ ∀ w, judge w p q = some true := by
  rw [write_tests]
  constructor
  · rintro ⟨incl,h⟩
    refine ⟨incl,fun w => ?_⟩
    obtain ⟨v,hv,e⟩ := rep w
    rw [uniform w v e p q]
    exact h v hv
  · exact fun ⟨incl,h⟩ => ⟨incl,fun w _ => h w⟩

/-! pp. 56–62。科学图景中的描述、说明不穷尽科学工作者的活动。
作者在 p. 58 暂取狭义描述。p. 94 特别允许范畴词另有派生的描述作用。 -/

theorem scienceNeedsMore (p : Use T) (prescribes sci : T → Prop)
    (narrow : ∀ t, sci t → p.describes t)
    (demands : ∀ t, prescribes t → ¬p.describes t)
    (adp : (T → Prop) → Prop)
    (norm : ∀ v, adp v → ∃ t, v t ∧ prescribes t) :
    (¬adp sci) ∧ ∀ v, adp v → ∃ t, v t ∧ ¬sci t := by
  have outside (v) (a : adp v) : ∃ t, v t ∧ ¬sci t := by
    obtain ⟨t,h,n⟩ := norm v a
    exact ⟨t,h,fun s => demands t n (narrow t s)⟩
  exact ⟨fun a => let ⟨_,yes,no⟩ := outside sci a; no yes, outside⟩

/-- pp. 59–62。只取有指称的日常词项。科学词的量化域可含复杂描述。
这个版本仅要求逐项有同指词，不要求有可计算的统一翻译。 -/
def imageCoverage {M S : Type} (ordinary : M → O) (science : S → O) :=
  ∀ m, ∃ s, ordinary m = science s

/-- 观察渠道出现前后，理论词仍指同一对象。再放入一个日常对象，
使科学词所指保持不变，借此检验反工具主义能否保证指称覆盖。
前段的反工具主义只取“无直接观察亦能指称”这一点。 -/
theorem changingAccess :
    ∃ (refer : Bool → Unit → Bool) (observable : Bool → Bool → Prop),
      (∀ t, refer t () = true) ∧
      ¬observable false (refer false ()) ∧ observable true (refer true ()) ∧
      (∀ t, observable t false) ∧
      ∀ t, ¬imageCoverage (fun b : Bool => b) (refer t) := by
  refine ⟨fun _ _ => true, fun t o => t = true ∨ o = false,
    fun _ => rfl, by decide, Or.inl rfl, fun _ => Or.inr rfl, ?_⟩
  intro _ h
  obtain ⟨_,e⟩ := h false
  exact Bool.false_ne_true e

/-- pp. 63–64。若仅由所指就能算出句框真假，同指替换在该句框中保真。
反向在全部谓词可用的理想化下成立。 -/
theorem transparentFrame (ref : T → O) (frame : T → Prop) :
    (∀ a b, ref a = ref b → (frame a ↔ frame b)) ↔
      ∃ property : O → Prop, ∀ t, frame t ↔ property (ref t) :=
  (definedByConduct ref frame).symm

/-- (1)–(4) 的最小反例。一个候选信念状态只按第一名称归属作者。
以所有候选状态均满足来模拟嵌套语境中无人提出反例，未将怀疑等同于假。 -/
theorem nameSensitiveFrame :
    ∃ (ref : Bool → Unit) (believes : Unit → Bool → Prop),
      ref true = ref false ∧
      (∀ i, believes i true → believes i true) ∧
      ¬(∀ i, believes i true → believes i false) ∧
      ¬∃ p : Unit → Prop, ∀ t, (∀ i, believes i true → believes i t) ↔ p (ref t) := by
  let b := fun (_ : Unit) (t : Bool) => t = true
  have fails : ¬∀ i, b i true → b i false := fun h => Bool.false_ne_true (h () rfl)
  refine ⟨fun _ => (),b,rfl,fun _ h => h,fails,?_⟩
  intro h
  exact fails (((transparentFrame _ _).mpr h true false rfl).mp (fun _ h => h))

/-! pp. 65–70。固定一组容许的跨情形事实安排，记录实际点的非模态资料。
能否用这些资料决定某项适用性，和该项会不会带来反事实承诺分开表示。 -/
def localAt (data : W → X) (app : W → Prop) :=
  ∀ s t, data s = data t → (app s ↔ app t)

/-- 应用有某个必要条件，且该条件本身不能由本地资料决定，
尚不足以推出应用也不能由本地资料决定。令 p 由第一项决定，
q 在第一项为假时还看第二项。两个谓词都有正反实例。 -/
theorem consequenceGap :
    ∃ (p q : Bool × Bool → Prop),
      (∀ w, p w → q w) ∧ (∃ w, p w) ∧ (∃ w, ¬q w) ∧
      localAt Prod.fst p ∧ ¬localAt Prod.fst q := by
  refine ⟨fun w => w.1 = true,fun w => w.1 = true ∨ w.2 = true,
    fun _ h => Or.inl h,⟨(true,false),rfl⟩,⟨(false,false),by decide⟩,
    fun _ _ e => ⟨fun h => e.symm.trans h,fun h => e.trans h⟩,?_⟩
  intro h
  have bad := (h (false,true) (false,false) rfl).mp (Or.inr rfl)
  exact bad.elim Bool.false_ne_true Bool.false_ne_true

/-- 补足的变化必须从一个确实适用该词的情形出发，保留局部资料，
又破坏其必要的反事实后果。哪些成对安排是容许的须另证。 -/
theorem lossOfLocality (data : W → X) (p q : W → Prop)
    (necessary : ∀ s, p s → q s)
    (variant : ∃ s t, p s ∧ data s = data t ∧ ¬q t) :
    ¬∃ d : X → Prop, ∀ s, p s ↔ d (data s) := by
  rintro h
  obtain ⟨s,t,a,e,n⟩ := variant
  exact n (necessary t (((definedByConduct _ _).mp h s t e).mp a))

/-- pp. 68–70。对象的反项将恰好具有原对象缺少的一切性质。
原对象缺少的性质中有两项相斥，已经足够排除这种反项。 -/
def converseOf (has : O → T → Prop) (a b : O) :=
  ∀ k, has b k ↔ ¬has a k

theorem excludedPair (has : O → T → Prop) (a : O) {r s : T}
    (nr : ¬has a r) (ns : ¬has a s)
    (incompatible : ∀ x, has x r → ¬has x s) :
    ¬∃ b, converseOf has a b := by
  rintro ⟨b,h⟩
  exact incompatible b ((h r).mpr nr) ((h s).mpr ns)

/-- 原文的质量例需要至少两个不取的互斥值。仅有两个可能的互斥值，
每一项仍可有恰好占另一值的反项。 -/
theorem twoAlternatives :
    (∀ x : Bool, x = true → ¬x = false) ∧
      ∀ a : Bool, ∃ b, converseOf (fun x k => x = k) a b := by
  refine ⟨by rintro _ rfl; decide, fun a => ⟨!a,?_⟩⟩
  intro k
  cases a <;> cases k <;> decide

/-- 只在每一个性质组合都有对象实现这一强读法下，直接取补集。
单有成对相容不能保证全体同时可实现，见导言 paired_but_not_joint。 -/
theorem freeCombinations (has : O → T → Prop)
    (allPatterns : ∀ p : T → Prop, ∃ x, ∀ k, has x k ↔ p k) (a : O) :
    ∃ b, converseOf has a b :=
  allPatterns (fun k => ¬has a k)

end PhilosophyLean.Brandom.Categories

namespace PhilosophyLean.Brandom.Categories

open Practice

variable {W O X K T : Type}

/-! pp. 71–73、97–98。解释者以在满足前件的候选中取最常规者，重建
非单调推论。“更常规”由外部给定。以入选域非空单独保证例子不真空。 -/
def selected (rank : W → Nat) (a : W → Prop) (w : W) :=
  a w ∧ ∀ v, a v → rank w ≤ rank v

def ordinarily (rank : W → Nat) (a b : W → Prop) :=
  ∀ w, selected rank a w → b w

/-- 若要对任意后件都能添入前提，恰须加强后入选的每个情形也曾在原来入选。
反向检验时直接取原来的入选域作后件。 -/
theorem strengtheningCriterion (rank : W → Nat) (a e : W → Prop) :
    (∀ q, ordinarily rank a q → ordinarily rank (fun w => a w ∧ e w) q) ↔
      ∀ w, selected rank (fun z => a z ∧ e z) w → selected rank a w :=
  ⟨fun h => h (selected rank a) (fun _ m => m),fun sub _ h w m => h w (sub w m)⟩

/-- (10)–(11)。固定前件，第二个场合有额外的干预。新增前提将原先
次优的情形选出，结论反转。并非两项无条件的事实断言。 -/
theorem defeater :
    ∃ (rank : Bool → Nat) (a e q : Bool → Prop),
      (∃ w, selected rank a w) ∧ (∃ w, selected rank (fun z => a z ∧ e z) w) ∧
      ordinarily rank a q ∧ ordinarily rank (fun z => a z ∧ e z) (fun w => ¬q w) ∧
      ¬ordinarily rank (fun z => a z ∧ e z) q := by
  let rank := fun w : Bool => if w then 1 else 0
  let a := fun _ : Bool => True
  let e := fun w : Bool => w = true
  have pick : selected rank (fun w => a w ∧ e w) true := by
    refine ⟨⟨trivial,rfl⟩,?_⟩
    rintro _ ⟨_,rfl⟩
    exact Nat.le_refl _
  refine ⟨rank,a,e,fun w => w = false, ⟨false,trivial,fun _ _ => Nat.zero_le _⟩,
    ⟨true,pick⟩,?_,fun _ h f => (Ne.symm Bool.false_ne_true) (h.1.2.symm.trans f),
    fun h => (Ne.symm Bool.false_ne_true) (h _ pick)⟩
  intro w h
  cases w with
  | false => rfl
  | true => exact False.elim (Nat.not_succ_le_zero _ (h.2 false trivial))

/-! pp. 74–80。同一对象的持续与一个名称在各世界选到谁分开。 -/

/-- (17)–(19)。无须借模态前提就能排除这三个断言合取。
要分别排除两个旅客中的任一个与某人的同一，尚须别的论证。 -/
theorem twoPassengers (out back person : O) (count : out ≠ back) :
    ¬(out = person ∧ back = person) :=
  fun h => count (h.1.trans h.2.symm)

/-- (20)–(23)。指定职务在每个情形选一人。实际指称相同，
另一情形却换人。依描述读出的当选性质因而不包含同一人的必然当选。 -/
theorem officeDeDicto :
    ∃ (person office : Bool → Bool) (won : Bool → Bool → Prop),
      person true = office true ∧ (∀ w, person w = person true) ∧
      (∀ w, won w (office w)) ∧ (∃ w, ¬won w (person w)) ∧
      (∀ w, won w (office true) ↔ won w (person true)) := by
  exact ⟨fun _ => true,id,fun w x => x = w,rfl,fun _ => rfl,fun _ => rfl,
    ⟨false,(Ne.symm Bool.false_ne_true)⟩,fun _ => Iff.rfl⟩

/-- 设两种识别方法面对同一个后续候选，都可由同一个对象延续关系说明。
若它们恰在当前个案上对同一候选判定不同，当前指称便不同。
要求两个判准都能还原到同一个关系正是补设。 -/
theorem localCriterion (a b : X → O) (continues : W → O → Prop)
    (sameA sameB : X → W → Prop)
    (fa : ∀ x w, sameA x w ↔ continues w (a x))
    (fb : ∀ x w, sameB x w ↔ continues w (b x))
    {x : X} (witness : ∃ w, sameA x w ∧ ¬sameB x w) : a x ≠ b x := by
  obtain ⟨w,yes,no⟩ := witness
  exact distinct_by_persistence continues _ _
    ⟨w,(fa x w).mp yes,fun h => no ((fb x w).mpr h)⟩

/-- p. 77。把所有谓词都做成受另一坐标影响的句框。其中一类只看所指
与另一坐标，一类还看用哪个词。两类都非局部，只有前者保留同指替换。
此处展示划分的逻辑空间，未给出选出有关对象性质的哲学标准。 -/
theorem mixedTransparency :
    ∃ (ref : Bool × Bool → Bool)
      (frame : Bool → (Bool × Bool) → Bool × Bool → Prop),
      (∀ k t, ¬localAt Prod.fst (frame k t)) ∧
      (∀ w a b, ref a = ref b → (frame true a w ↔ frame true b w)) ∧
      (∃ w a b, ref a = ref b ∧ frame false a w ∧ ¬frame false b w) ∧
      ∃ w a b, frame true a w ∧ ¬frame true b w := by
  let frame := fun (k : Bool) (t w : Bool × Bool) => (if k then t.1 else t.2) = w.2
  refine ⟨Prod.fst,frame,?_,fun _ _ _ e =>
    ⟨fun h => e.symm.trans h,fun h => e.trans h⟩,
    ⟨(false,true),(true,true),(true,false),rfl,rfl,Bool.false_ne_true⟩,
    (false,true),(true,true),(false,true),rfl,Bool.false_ne_true⟩
  intro k t h
  let c := if k then t.1 else t.2
  have bad : c = !c := (h (false,c) (false,!c) rfl).mp rfl
  cases e : c <;> rw [e] at bad <;> cases bad

/-- pp. 77–80。驳倒逐项覆盖只需一个有指称的日常词，其每个科学候选
都在某个可代换的判准上分离。性质和见证可随候选而变。 -/
theorem brokenCoverage {M S : Type} (ordinary : M → O) (science : S → O)
    (feature : K → O → Prop) (m : M)
    (separates : ∀ s, ∃ k, feature k (ordinary m) ∧ ¬feature k (science s)) :
    ¬imageCoverage ordinary science := by
  intro cover
  obtain ⟨s,e⟩ := cover m
  exact distinct_by_persistence feature _ _ (separates s) e

/-- p. 78。对组成部分的排列取两种次序。若科学描述只取保持排列变换
不变的总和，则不能恢复在此变换下改变的功能判定。添加结构后须另查。 -/
theorem rearrangement (parts : X → T) (reorder : X → X) (works : X → Prop)
    (invariant : ∀ x, parts (reorder x) = parts x)
    (loss : ∃ x, works x ∧ ¬works (reorder x)) :
    ¬∃ q : T → Prop, ∀ x, works x ↔ q (parts x) := by
  rintro h
  obtain ⟨x,yes,no⟩ := loss
  exact no (((definedByConduct _ _).mp h _ _ (invariant x).symm).mp yes)

/-! pp. 80–87。拉姆齐化后将整组变量的一个赋值当作一个候选实现。
以满足的要求为比较项。以下证明只谈这组要求能否唯一选定实现。 -/
def best (req : X → K → Prop) (x : X) :=
  ∀ y k, req y k → req x k

/-- 对任一最优者，保留全部要求又不固定该实现的变换产生另一最优者。
没有唯一最优者不同于不存在达到最优的实现。 -/
theorem tiedRealizers (req : X → K → Prop) (shift : X → X)
    (preserve : ∀ x k, req x k → req (shift x) k)
    (move : ∀ x, shift x ≠ x) {x : X} (b : best req x) :
    ∃ y, y ≠ x ∧ best req y :=
  ⟨shift x,move x,fun z k h => preserve x k (b z k h)⟩

/-- p. 84。把两个位置填入两个不同对象，唯一要求是两个位置不等。
全局交换对象保持要求，另加一条锚定第一位置的要求才解除此对称。
这一条是否可用指定科学词汇独立陈述，模型没有预断。 -/
theorem ramsifiedPair :
    let req := fun (f : Bool → Bool) (_ : Unit) => f true ≠ f false
    let fixed := fun (f : Bool → Bool) (k : Bool) =>
      if k then f true ≠ f false else f true = true
    (best req id ∧ ∃ f, f ≠ id ∧ best req f) ∧
      best fixed id ∧ (∀ f, best fixed f → ∀ x, f x = x) := by
  intro req fixed
  have b : best req id := fun _ _ _ => (Ne.symm Bool.false_ne_true)
  have d : best fixed id := by
    intro _ k _
    cases k <;> decide
  refine ⟨⟨b,tiedRealizers req (fun f x => !f x) ?_ ?_ b⟩,d,?_⟩
  · intro f k h e
    have v := congrArg Bool.not e
    simp only [Bool.not_not] at v
    exact h v
  · intro f h
    have e := congrFun h true
    change (!f true) = f true at e
    cases v : f true <;> rw [v] at e <;> cases e
  · intro f h x
    have a : f true = true := h id false rfl
    have n : f true ≠ f false := h id true (Ne.symm Bool.false_ne_true)
    cases x with
    | true => exact a
    | false =>
      cases e : f false with
      | false => rfl
      | true => exact (n (a.trans e.symm)).elim

/-- pp. 82–83。第一坐标记似乎走进房间看桌子，第二坐标记实际处于
相应观察关系。在“似乎如此”相同的两个场合，想象与察看允许后件分歧。
仅保留这份现象记录，就没有既纳入真实察看又保证该后件的选择方法。 -/
theorem tomato :
    ∃ (appearance : Bool × Bool → Bool) (visit result : Bool × Bool → Prop),
      (∀ x, visit x → result x) ∧ (∃ x, visit x) ∧
      ¬∃ choose : Bool → Prop, (∀ x, visit x → choose (appearance x)) ∧
        ∀ x, choose (appearance x) → result x := by
  refine ⟨Prod.fst,fun x => x.1 = true ∧ x.2 = true,fun x => x.2 = true,
    fun _ h => h.2,⟨(true,true),rfl,rfl⟩,?_⟩
  rintro ⟨_,incl,safe⟩
  exact Bool.false_ne_true (safe (true,false) (incl (true,true) ⟨rfl,rfl⟩))

/-- pp. 84–87。对任意指定集合的基本情形，逐一检验是否能用其记录
来选出前件。必须纳入与必须排除的实例在同一记录上碰撞，恰好阻止
任何只用这种记录的筛选。不会先验排除更丰富的基础资料。 -/
theorem antecedentCriterion (record : W → X) (mustInclude acceptable : W → Prop) :
    (∃ select : X → Prop, (∀ w, mustInclude w → select (record w)) ∧
      (∀ w, select (record w) → acceptable w)) ↔
      ∀ u v, mustInclude u → record u = record v → acceptable v := by
  constructor
  · rintro ⟨p,h,k⟩ u v incl eq
    exact k v (eq ▸ h u incl : p (record v))
  · intro h
    exact ⟨fun d => ∃ u, mustInclude u ∧ record u = d, fun u m => ⟨u,m,rfl⟩,
      fun v ⟨u,m,e⟩ => h u v m e⟩

/-- pp. 88–96。以可在语言实践中给出说明的步骤串联各层。
每步给出的是用法资料的构造。以单一资料域表示各层，是解释者的编码。
允许重组一层后再重组，仍可由最初资料算出结果。 -/
def determines (use : T → W → X) (a b : T) :=
  ∃ f : X → X, ∀ w, use b w = f (use a w)

theorem groundedUse (use : T → W → X) (step : T → T → Prop)
    (build : ∀ a b, step a b → determines use a b) {a b : T}
    (path : Chain step a b) : determines use a b := by
  induction path with
  | one e => exact build _ _ e
  | more _ e ih =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨g,hg⟩ := build _ _ e
    exact ⟨fun x => g (f x),fun w => (hg w).trans (congrArg g (hf w))⟩

/-- 以本章区分回读第七章的指称问题。上层使用从底层确定，且两层都
实际变化，仍能让一个日常所指不在科学候选中。尚未说明现实中的用法
究竟如何生成，亦未从这里推出何物存在。 -/
theorem useWithoutCoverage :
    ∃ (use : Bool → Bool → Bool) (ordinary : Bool → Bool) (science : Unit → Bool),
      determines use false true ∧ use false true ≠ use false false ∧
      use true true ≠ use true false ∧ ¬imageCoverage ordinary science := by
  obtain ⟨r,_,_,_,_,_,fail⟩ := changingAccess
  exact ⟨fun t w => if t then !w else w,id,r true,⟨Bool.not,fun _ => rfl⟩,
    (Ne.symm Bool.false_ne_true),Bool.false_ne_true,fail true⟩

end PhilosophyLean.Brandom.Categories

namespace PhilosophyLean.Brandom.Observation

open Practice

variable {C S : Type}

/-! 第二章 pp. 99–105。观察所得的判断可以没有推论发生史，同时有
可作前提和结论的内容。把发生方式加在动作上，不把它加在内容上。 -/
inductive Move (C : Type) where
  | entry (p : C)
  | step (p q : C)

def onlyEntries (a : Move C) : Prop :=
  match a with
  | .entry _ => True
  | .step _ _ => False

/-- 取出前提作用这一项必要条件，解释者把“可用”记为可能的动作
也在这个实践的动作库中。这里没有要求每次报告后当真作了推论。 -/
def hasConsequences (permitted : Move C → Prop) :=
  ∀ p, permitted (.entry p) → ∃ q, permitted (.step p q)

theorem noBareReporting (permitted : Move C → Prop)
    (role : hasConsequences permitted) (someReport : ∃ p, permitted (.entry p)) :
    ¬∀ a, permitted a → onlyEntries a := by
  obtain ⟨p,present⟩ := someReport
  obtain ⟨q,h⟩ := role p present
  exact fun all => all (.step p q) h

/-- pp. 104–105。同一批内容都既有非推论入口，又可充当前提或结论。
借导言 autonomous_layer 验证内容集自足，同一模型的动作却不限于报告。 -/
theorem reportableLanguage :
    ∃ (permitted : Move Bool → Prop) (step : Bool → Bool → Prop),
      (∀ p, permitted (.entry p)) ∧
      (∀ p q, permitted (.step p q) ↔ step p q) ∧
      (∀ p, ∃ q, q ≠ p ∧ step p q ∧ step q p) ∧
      (∃ layer, (∀ p, layer p) ∧ (∀ p, layer p → permitted (.entry p)) ∧
        closedUnder layer step) ∧
      ¬∀ a, permitted a → onlyEntries a := by
  let moves : Move Bool → Prop
    | .entry _ => True
    | .step p q => p ≠ q
  let edge := fun p q : Bool => p ≠ q
  have reverse (p : Bool) : ∃ q, q ≠ p ∧ edge p q ∧ edge q p := by
    cases p
    · exact ⟨true,by decide⟩
    · exact ⟨false,by decide⟩
  have ok : hasConsequences moves := by
    intro p _
    obtain ⟨q,_,pq,_⟩ := reverse p
    exact ⟨q,pq⟩
  obtain ⟨layer,all,sub,cl⟩ := (autonomous_layer (fun _ => True)
    (fun p => moves (.entry p)) edge).mpr ⟨fun _ _ => trivial,fun _ _ _ _ => trivial⟩
  exact ⟨moves,edge,fun _ => trivial,fun _ _ => Iff.rfl,reverse,
    ⟨layer,fun p => all p trivial,sub,cl⟩,noBareReporting moves ok ⟨true,trivial⟩⟩

/-! pp. 105–110。把诱发的反应和由这次发言承担的内容分开。掩去一个
承诺不等于承诺其否定。用法的部分分析不声称排除其他可能的学习路线。 -/
structure Performance (C : Type) where
  inclination : C → Prop
  undertakes : C → Prop

def holdsBack (a : Performance C) (scope : C → Prop) : Performance C :=
  ⟨a.inclination,fun c => a.undertakes c ∧ ¬scope c⟩

/-- 同一作用域再用一次，承诺没有进一步变化。 -/
theorem looksTwice (a : Performance C) (scope : C → Prop) :
    (holdsBack a scope).inclination = a.inclination ∧
    ∀ c, (holdsBack (holdsBack a scope) scope).undertakes c ↔
      (holdsBack a scope).undertakes c :=
  ⟨rfl,fun _ => ⟨fun h => h.1,fun h => ⟨h,h.2⟩⟩⟩

/-- pp. 107–108。把在日光下的可靠性与在店内的出错分开。
借此回看第一批模型 reliable 的全域双条件，那一强条件不适用于本例。 -/
theorem shop :
    ∃ (daylight green answer : Bool × Bool → Prop),
      (∀ x, daylight x → (answer x ↔ green x)) ∧
      (∃ x, daylight x ∧ answer x) ∧ (∃ x, daylight x ∧ ¬answer x) ∧
      (∃ x y, ¬daylight x ∧ daylight y ∧ x.2 = y.2 ∧
         answer x ∧ ¬green x ∧ ¬answer y) ∧
      ¬reliable ⟨answer,True,answer⟩ green := by
  let d := fun s : Bool × Bool => s.1 = true
  let g := fun s : Bool × Bool => s.2 = true
  let a := fun s : Bool × Bool => g s ∨ s.1 = false
  refine ⟨d,g,a,?_,⟨(true,true),rfl,Or.inl rfl⟩,⟨(true,false),rfl,by decide⟩,
    ⟨(false,false),(true,false),Bool.false_ne_true,rfl,rfl,Or.inr rfl,
      Bool.false_ne_true,by decide⟩,?_⟩
  · intro s h
    exact ⟨fun w => w.elim id (fun e => (Bool.false_ne_true (e.symm.trans h)).elim),
      Or.inl⟩
  · exact fun h => Bool.false_ne_true ((h (false,false)).mp (Or.inr rfl))

/-- 不能因这一承诺出错，只因没有作它。由此也就失去了由这一承诺
出发的推论路径。这里排除空前提推演，只追踪取自本次发言的前提。 -/
theorem noFoundation (a : Performance C) (actual : C → Prop) (infer : C → C → Prop) :
    let b := holdsBack a (fun _ => True)
    (¬∃ p, b.undertakes p ∧ ¬actual p) ∧
      ¬∃ p q, b.undertakes p ∧ Chain infer p q := by
  intro b
  exact ⟨fun ⟨_,h,_⟩ => h.2 trivial,fun ⟨_,_,h,_⟩ => h.2 trivial⟩

/-- pp. 109–110。false 表“有苹果”，true 表“是红的”。
用哪个否定可同当前承诺冲突，逐项检查三种句式。 -/
theorem appleScopes :
    let full : Performance Bool := ⟨fun _ => True,fun _ => True⟩
    let quality := holdsBack full (fun c => c = true)
    let whole := holdsBack full (fun _ => True)
    (full.inclination = quality.inclination ∧ quality.inclination = whole.inclination) ∧
    (full.undertakes false ∧ quality.undertakes false ∧ ¬whole.undertakes false) ∧
    (full.undertakes true ∧ ¬quality.undertakes true ∧ ¬whole.undertakes true) := by
  intro full quality whole
  exact ⟨⟨rfl,rfl⟩,⟨trivial,⟨trivial,Bool.false_ne_true⟩,fun h => h.2 trivial⟩,
    trivial,fun h => h.2 rfl,fun h => h.2 trivial⟩

/-- p. 110。对象在每个候选状况都有确定色调，两种色调的析取在所有
候选状况成立，仍没有单一色调在所有状况成立。以共同保留项模拟可
负责的报告精度；实际对象有确定色调不意味着观察者可一一分辨。 -/
theorem genericLook :
    ∃ shade : Bool → Bool → Prop,
      (∀ w, ∃ s, shade w s ∧ ∀ t, shade w t → t = s) ∧
      (∀ w, shade w true ∨ shade w false) ∧ ¬∃ s, ∀ w, shade w s := by
  refine ⟨fun w s => s = w,fun w => ⟨w,rfl,fun _ h => h⟩,?_,?_⟩
  · intro w
    cases w <;> decide
  · rintro ⟨s,h⟩
    exact Bool.false_ne_true ((h false).symm.trans (h true))

/-- pp. 106–109。一次可行的学习次序不决定所有学习次序。
两种假想训练都在末尾具备两项能力。第二种只检验逻辑蕴涵，
并没有给出现实中独立习得“看似”的解释。 -/
theorem learningOrderGap :
    ∃ (learn : Bool → Bool → Nat), (∀ plan c, learn plan c ≤ 1) ∧
      learn true false < learn true true ∧ ¬∀ plan, learn plan false ≤ learn plan true := by
  let learn : Bool → Bool → Nat := fun plan c : Bool => if plan == c then 1 else 0
  refine ⟨learn,?_,by decide,fun h => Nat.not_succ_le_zero _ (h false)⟩
  intro a b
  simp only [learn]
  cases a <;> cases b <;> decide

/-! pp. 111–113。把掌握的推论联系与共同体是否据此赋予权威分开。
社群识别阈值的读法由布兰顿提出。年龄及熟练程度并非逻辑充分条件。 -/
theorem oneWordInsufficient (mastered : C → Prop) (needs : C → C → Prop)
    (links : ∀ p, mastered p → ∃ q, q ≠ p ∧ needs p q)
    (practice : closedUnder mastered needs) :
    ¬∃ p, mastered p ∧ ∀ q, mastered q → q = p := by
  rintro ⟨p,h,alone⟩
  obtain ⟨q,ne,edge⟩ := links p h
  exact ne (alone q (practice _ _ h edge))

/-- 同一责任分配可以承认较不熟练者而不承认较熟练者。
这种分配就无法由单一熟练度下界恢复。这里只检验签约类比的形式。 -/
theorem recognitionNotSkill :
    ∃ (skill : Bool → Nat) (trusted : Bool → Prop),
      skill false < skill true ∧ trusted false ∧ ¬trusted true ∧
      ¬∃ k, ∀ x, trusted x ↔ k ≤ skill x := by
  let s := fun x : Bool => if x then 2 else 1
  refine ⟨s,fun x => x = false, by decide,rfl,Ne.symm Bool.false_ne_true,?_⟩
  rintro ⟨k,h⟩
  have le : s false ≤ s true := by decide
  exact Bool.false_ne_true (((h true).mpr (Nat.le_trans ((h false).mp rfl) le)).symm)

/-! pp. 114–119。理论项既有的推论地位不随增加观察入口而消失。
把单个概念的两项能力放在更大的语言实践中检验。 -/
structure Ability (C : Type) where
  direct : C → Prop
  reasons : C → Prop

def observes (a : Ability C) (c : C) := a.direct c ∧ a.reasons c

/-- 这里只规定在某处已有进入理由活动的观察。没有把每一项都规定为可观察。 -/
def anchored (a : Ability C) := ∃ c, observes a c

theorem localIndependence :
    ∃ a : Bool → Bool → Ability Bool,
      (∀ i j, anchored (a i j)) ∧
      (∀ i j, (a i j).direct true ↔ i = true) ∧
      (∀ i j, (a i j).reasons true ↔ j = true) ∧
      observes (a true true) true ∧
      ¬observes (a true false) true ∧ ¬observes (a false true) true := by
  let a := fun i j : Bool => Ability.mk
    (fun c : Bool => if c then i = true else True)
    (fun c : Bool => if c then j = true else True)
  exact ⟨a,fun _ _ => ⟨false,trivial,trivial⟩,fun _ _ => Iff.rfl,
    fun _ _ => Iff.rfl,⟨rfl,rfl⟩,fun h => Bool.false_ne_true h.2,
    fun h => Bool.false_ne_true h.1⟩

/-- pp. 115–116。云室例只模拟一个受限场合。相同的命中记录可伴随
不同的后果。举证时的回退关系另列，未把这一关系写成一切时候有效的
传递链。下游差别取词项的一步后果而非任意长的证明。 -/
theorem trailAndParticle :
    ∃ (hit : Bool → Bool → Prop) (marksSmall : Bool → Prop)
      (canDefend : Bool → Bool → Prop),
      (∀ s, hit s true ↔ hit s false) ∧ hit true true ∧ ¬hit false true ∧
      canDefend false true ∧ marksSmall true ∧ ¬marksSmall false ∧
      ¬∃ d : (Bool → Prop) → Prop, ∀ c, marksSmall c ↔ d (fun s => hit s c) := by
  refine ⟨fun s _ => s = true,fun c => c = true,
    fun c d => c = false ∧ d = true,fun _ => Iff.rfl,rfl,Bool.false_ne_true,
    ⟨rfl,rfl⟩,rfl,Bool.false_ne_true,?_⟩
  rintro ⟨d,h⟩
  exact Bool.false_ne_true ((h false).mpr ((h true).mp rfl))

/-- pp. 117–118。若交谈要求能对别人的发话作概念性回应，且那类
回应有直接入口，便不能整个实践都只靠推论。第二个条件并非逻辑真理。 -/
theorem conversationalAnchor (a : Ability C) (uptake : C → Prop)
    (conversation : ∃ c, uptake c) (conceptual : ∀ c, uptake c → a.reasons c)
    (immediate : ∀ c, uptake c → a.direct c) :
    anchored a ∧ ¬∀ c, a.reasons c → ¬a.direct c := by
  obtain ⟨c,h⟩ := conversation
  exact ⟨⟨c,immediate c h,conceptual c h⟩,
    fun bad => bad c (conceptual c h) (immediate c h)⟩

/-- 让两组各含两个互相有推论联系的概念，取一组为理论项。
全局有非推论入口仍不保证每个分区都能沿推论连回观察。
这里对称地记录相联关系，排除任意有限长度的跨组路径。 -/
theorem insulatedRegion :
    ∃ (a : Ability (Bool × Bool)) (edge : Bool × Bool → Bool × Bool → Prop),
      anchored a ∧ (∀ x, a.reasons x) ∧
      (∀ x, ∃ y, y ≠ x ∧ edge x y ∧ edge y x) ∧
      (∃ x, ¬a.direct x) ∧
      ∀ x y, ¬a.direct x → a.direct y → ¬Chain edge x y := by
  let a : Ability (Bool × Bool) := ⟨fun x => x.1 = true,fun _ => True⟩
  let edge := fun x y : Bool × Bool => x.1 = y.1 ∧ x.2 ≠ y.2
  refine ⟨a,edge,⟨(true,true),rfl,trivial⟩,fun _ => trivial,?_,
    ⟨(false,true),Bool.false_ne_true⟩,?_⟩
  · rintro ⟨c,b⟩
    have ne : (!b) ≠ b := by cases b <;> decide
    exact ⟨(c,!b),fun h => ne (congrArg Prod.snd h),
      ⟨rfl,Ne.symm ne⟩,rfl,ne⟩
  · intro x y n obs path
    have closed : closedUnder (fun z => z.1 = x.1) edge :=
      fun _ _ h e => e.1.symm.trans h
    exact reportFragment (x := x) (y := y) (part := fun z => z.1 = x.1) rfl
      (fun h => n (h.symm.trans obs)) path closed

end PhilosophyLean.Brandom.Observation

namespace PhilosophyLean.Brandom.Empiricism

open Practice Categories Observation

variable {W X C : Type}

/-- 第三章 pp. 124–126。将一项“看似”的用法追到一项确曾可作的
客观报告。两次动作不必发生在同一场合。依赖规则取自本书对约翰的解释。
若这一规则只对有些人有效，结论也只能涉及这些人的实践。 -/
inductive Idiom (C : Type) where
  | seems (c : C)
  | actual (c : C)

def shopMoves (answer : W → C → Prop) (withhold : W → Prop) : Idiom C → Prop
  | .seems c => ∃ w, answer w c ∧ withhold w
  | .actual c => ∃ w, answer w c ∧ ¬withhold w

theorem appearanceDependence (answer : W → C → Prop) (withhold : W → Prop)
    (training : ∀ w c, answer w c → ∃ v, answer v c ∧ ¬withhold v)
    (exampleUse : ∃ c, shopMoves answer withhold (.seems c)) :
    (∃ c, shopMoves answer withhold (.seems c) ∧ shopMoves answer withhold (.actual c)) ∧
    ¬∀ m, shopMoves answer withhold m → ∃ c, m = .seems c := by
  obtain ⟨c,h⟩ := exampleUse
  have a : shopMoves answer withhold (.actual c) := by
    obtain ⟨w,yes,_⟩ := h
    exact training w c yes
  refine ⟨⟨c,h,a⟩,?_⟩
  intro only
  obtain ⟨_,e⟩ := only (.actual c) a
  cases e

/-- pp. 126、131。给每项第二性质概念配上“看似”用法，还不保证跨向
第一性质。沿用导言的内部依赖模型，检查这里欠缺的跨界条件。 -/
theorem secondaryLimit :
    ∃ (quality look : Option Bool → Prop) (needs : Option Bool → Option Bool → Prop),
      quality (some true) ∧ ¬quality none ∧
      (∀ x, quality x ↔ look x) ∧
      (∀ x, quality x → ∃ y, y ≠ x ∧ needs x y) ∧
      ∀ x y, quality x → Chain needs x y → quality y := by
  obtain ⟨p,e,a,b,c,d⟩ := dependence_among_reports
  exact ⟨p,p,e,a,b,fun _ => Iff.rfl,c,d⟩

/-- pp. 127–130。输入可包括任意长的实际记录。只要两个安排在
这些记录上一致、在未实行的观察上不同，就连经任意中间编码也无法
恢复该反事实。这比只排除某种外延连接词强，但有赖于成对见证。 -/
theorem missingObservation {Y : Type} (record : W → X) (wouldSee : W → Prop)
    (gap : ∃ u v, record u = record v ∧ wouldSee u ∧ ¬wouldSee v) :
    ¬∃ (encode : X → Y) (read : Y → Prop), ∀ w, wouldSee w ↔ read (encode (record w)) := by
  rintro ⟨f,p,h⟩
  obtain ⟨u,v,e,y,n⟩ := gap
  have yes := (h u).mp y
  rw [e] at yes
  exact n ((h v).mpr yes)

/-- pp. 127–128。苹果只见正面的两条历史。未看的背面是一个额外索引，
不能据此反过来判定现实中任何两种此类历史都允许。 -/
theorem unseenSide :
    ∃ (record : Bool → Nat → Bool) (wouldSee : Bool → Prop),
      (∀ n, record true n = record false n) ∧
      ¬∃ (f : (Nat → Bool) → Bool) (p : Bool → Prop),
        ∀ w, wouldSee w ↔ p (f (record w)) := by
  let log := fun (_ : Bool) (n : Nat) => n == 0
  let back := fun w : Bool => w = true
  exact ⟨log,back,fun _ => rfl,missingObservation log back
    ⟨true,false,rfl,rfl,Bool.false_ne_true⟩⟩

/-- pp. 128–131。右边的后件已经可用观察记录说出，不代表条件句所需
的适用场合也由观察资料决定。用不同的“此前”与“此后”记录，避免
以所求结果倒选前件。 -/
theorem antecedentStillNeeded :
    ∃ (before after : Bool × Bool → Bool) (ready result : Bool × Bool → Prop),
      (∃ q : Bool → Prop, ∀ w, result w ↔ q (after w)) ∧
      (∀ w, ready w → result w) ∧
      ¬∃ sel : Bool → Prop, (∀ w, ready w → sel (before w)) ∧
        ∀ w, sel (before w) → result w := by
  let a := fun w : Bool × Bool => w.1 = true ∧ w.2 = true
  let b := fun w : Bool × Bool => w.2 = true
  refine ⟨Prod.fst,Prod.snd,a,b,⟨fun v => v = true,fun _ => Iff.rfl⟩,fun _ h => h.2,?_⟩
  intro h
  exact Bool.false_ne_true ((antecedentCriterion Prod.fst a b).mp h
    (true,true) (true,false) ⟨rfl,rfl⟩ rfl)

/-- pp. 132–136。因描述须认可某推论，明说模态判断也须认可该推论，
不能推出描述活动必须已经说出模态判断。另设确有明说的情形。 -/
theorem sharedAct :
    ∃ describe modal endorse : Bool → Prop,
      (∀ w, describe w → endorse w) ∧ (∀ w, modal w → endorse w) ∧
      (∃ w, modal w) ∧ (∃ w, describe w ∧ ¬modal w) :=
  ⟨fun _ => True,fun w => w = true,fun _ => True,fun _ _ => trivial,
    fun _ _ => trivial,⟨true,rfl⟩,false,trivial,Bool.false_ne_true⟩

/-- pp. 138–140。将“说了 p”与“p”分别放在前件。模型限于诚实断言、
晴朗排除降雨的情形。假设无人作这项断言时天气照旧可以晴朗。
原文认为嵌入检验通常适用，未断定它无例外。 -/
theorem embedding :
    ∃ (clear raining asserts believes : Bool × Bool → Prop),
      (∀ w, clear w → ¬raining w) ∧ (∀ w, asserts w → believes w) ∧
      (∃ w, asserts w ∧ clear w) ∧ (∃ w, raining w) ∧
      ¬∀ w, clear w → believes w := by
  refine ⟨fun w => w.1 = true,fun w => w.1 = false,
    fun w => w.1 = true ∧ w.2 = true,fun w => w.2 = true,
    fun _ a b => Bool.false_ne_true (b.symm.trans a),fun _ h => h.2,
    ⟨(true,true),⟨rfl,rfl⟩,rfl⟩,⟨(false,true),rfl⟩,?_⟩
  exact fun h => Bool.false_ne_true (h (true,false) rfl)

/-! pp. 141–143。把同一推论在不同增补前提下的判断记录作实作资料。
区分能否判断至少一些变化、能否知道指定全域，以及是否已经说出规律。 -/
def distinguishes (j : W → Option Bool) :=
  (∃ u, j u = some true) ∧ ∃ v, j v = some false

/-- 判断者能区分保持和击败，对第三项
可以仍然没有看法。取全体肯定项才算通过的先前测试，不能把空白看作反驳。 -/
theorem partialJudgment :
    ∃ j : Option Bool → Option Bool,
      distinguishes j ∧ j none = none ∧
      tested (fun s (_ _ : Unit) => j s) [some true,none] () () = false ∧
      ¬∃ s, s ∈ [some true,none] ∧ j s = some false := by
  refine ⟨id,⟨⟨some true,rfl⟩,some false,rfl⟩,rfl,rfl,?_⟩
  rintro ⟨s,m,e⟩
  change s = some false at e
  subst s
  simp at m

/-- 解释者用有限的语对表分记两种规范地位。每次调用判断仅记录相应
地位，不由承诺自动生成资格。由前章算法推出明说和还原都保留原有地位。 -/
def recordScore (j : C → C → Prop) [DecidableRel j] (work : List (C × C)) :=
  writeConditionals (fun p q => some (decide (j p q))) work

theorem twoRegisters (promise warrant : C → C → Prop)
    [DecidableRel promise] [DecidableRel warrant] (work : List (C × C))
    {p q : C} (m : (p,q) ∈ work) :
    ((p,q) ∈ recordScore promise work ↔ promise p q) ∧
    ((p,q) ∈ recordScore warrant work ↔ warrant p q) := by
  simp only [recordScore,conditional_entry,Option.some.injEq,decide_eq_true_eq,m,true_and]

/-- p. 143。每个描述都有某项跨情形保持的规则，不能推出有任何一项
确定规则必须在各种合格实践中保持。两项候选的判定轮换。 -/
theorem noFixedLaw :
    ∃ (holds : Bool → Bool → Bool → Prop),
      (∀ practice, ∃ law, ∀ w, holds practice law w) ∧
      (∀ practice, ∃ law w, ¬holds practice law w) ∧
      ¬∃ law, ∀ practice w, holds practice law w := by
  refine ⟨fun p l w => p = l ∨ w = true,fun p => ⟨p,fun _ => Or.inl rfl⟩,?_,?_⟩
  · intro p
    cases p
    · exact ⟨true,false,by decide⟩
    · exact ⟨false,false,by decide⟩
  · rintro ⟨l,h⟩
    have e : (!l) = l := (h (!l) false).resolve_right Bool.false_ne_true
    cases l <;> cases e

end PhilosophyLean.Brandom.Empiricism

namespace PhilosophyLean.Brandom.Empiricism

open Practice

/-- 读 p. 142 的“没有特定的一套区分”时，兼查其量词。
在给定的两项上能辨认保持和击败，不保证仅据两项就会判断另一项。
两种完整判断都合格，给同样的已查答案，第三个场合却分离。 -/
theorem someDiscrimination :
    ¬∃ read : List (Option Bool) → Prop, ∀ j : Option Bool → Option Bool,
      distinguishes j → (read ([some true,some false].map j) ↔ j none = some true) := by
  rintro ⟨read,h⟩
  let j := fun (v : Bool) (x : Option Bool) => some (x.getD v)
  have d (v : Bool) : distinguishes (j v) :=
    ⟨⟨some true,rfl⟩,some false,rfl⟩
  have yes := (h (j true) (d true)).mpr rfl
  have bad := (h (j false) (d false)).mp yes
  exact Bool.false_ne_true (Option.some.inj bad)

end PhilosophyLean.Brandom.Empiricism

namespace PhilosophyLean.Brandom.Updating

open Practice

variable {W P I B : Type}

/-- pp. 145–148。将可及关系作为真值条件的输入。固定各点全部
基础事实，改变可及关系。允许的两种关系都自反，仍可分开模态判断。 -/
theorem accessibilityMatters :
    ∃ (base : Bool → Prop) (r s : Bool → Bool → Prop),
      (∀ w, r w w ∧ s w w) ∧ stable (r true) (fun _ => True) base ∧
      ¬stable (s true) (fun _ => True) base := by
  refine ⟨fun w => w = true,fun a b => b = a,fun _ _ => True,
    fun _ => ⟨rfl,trivial⟩,fun _ h _ => h,?_⟩
  exact fun h => Bool.false_ne_true (h false trivial trivial)

/-- 图 4.2、4.3。先查量词。若只指定能实现“看似”用法的一种实践，
即使这种实践的确以另一能力为条件，也可能有第二种实现。 -/
theorem sufficientRoute :
    ∃ (looks isClaim trained canCommit : Bool → Prop),
      (∀ x, trained x → looks x) ∧ (∀ x, trained x → canCommit x) ∧
      (∀ x, canCommit x → isClaim x) ∧ (∃ x, trained x) ∧
      ¬∀ x, looks x → isClaim x := by
  let known := fun x : Bool => x = true
  exact ⟨fun _ => True,known,known,known,fun _ _ => trivial,fun _ h => h,
    fun _ h => h,⟨true,rfl⟩,fun h => Bool.false_ne_true (h false trivial)⟩

/-- 若各种实现都具备所需能力，语用依赖就能传到词汇使用。
可以由不同实践实现，不必预设唯一的学习史。 -/
theorem allRoutes (useA useB : W → Prop) (route : P → W → Prop)
    (required : W → Prop) (cover : ∀ w, useA w → ∃ p, route p w)
    (need : ∀ p w, route p w → required w) (enough : ∀ w, required w → useB w) :
    ∀ w, useA w → useB w := by
  intro w h
  obtain ⟨p,r⟩ := cover w h
  exact enough w (need p w r)

/-- pp. 161–162。用同一范围解释可能反例与条件必然性，才有此处
莱尔式的排斥。反方向只在后件可判定时构造性地给出。 -/
theorem conditionalRange (scope p q : W → Prop) [DecidablePred q] :
    stable scope p q ↔ ¬∃ w, scope w ∧ p w ∧ ¬q w := by
  constructor
  · exact fun h ⟨w,a,b,c⟩ => c (h w a b)
  · intro n w a b
    by_cases c : q w
    · exact c
    · exact (n ⟨w,a,b,c⟩).elim

/-- pp. 162–163。口袋中的硬币。原来任挑一枚都成立，加入新币后
有一个失败例。原先的范围包含不同候选，不能只从扩大后的失败说毫无稳健性。 -/
theorem coinRange :
    ∃ pocket copper : Option Bool → Prop,
      pocket (some true) ∧ pocket (some false) ∧ ¬pocket none ∧
      stable pocket (fun _ => True) copper ∧ ¬stable (fun _ => True) (fun _ => True) copper := by
  let old := fun x : Option Bool => x ≠ none
  exact ⟨old,old,by decide,by decide,fun h => h rfl,
    fun _ a _ => a,fun h => h none trivial trivial rfl⟩

/-! pp. 163–166。将“收到新信念后哪些原推论应复核”按行给出。
注 18 的有限化使逐列反查可执行。保留候选与实际失效的区别。 -/
def review [DecidableEq I] (candidates : B → List I) (changes : List B) (i : I) :=
  changes.filter (fun b => decide (i ∈ candidates b))

def retain [DecidableEq I] (candidates : B → List I) (changes : List B) (i : I) :=
  changes.filter (fun b => decide (i ∉ candidates b))

theorem reviewCorrect [DecidableEq I] (candidates : B → List I) (changes : List B)
    (i : I) (b : B) :
    (b ∈ review candidates changes i ↔ b ∈ changes ∧ i ∈ candidates b) ∧
    (b ∈ retain candidates changes i ↔ b ∈ changes ∧ i ∉ candidates b) := by
  simp [review,retain,List.mem_filter]

/-- 候选表只要没有漏掉实际失效，就足以保证补集里全部安全。
若把补集当作实际稳健性的完整范围，还须排除误报。 -/
theorem safeRetention [DecidableEq I] (candidates : B → List I) (changes : List B)
    (fails : B → I → Prop) :
    (∀ b, b ∈ changes → ∀ i, fails b i → i ∈ candidates b) ↔
      (∀ i b, b ∈ retain candidates changes i → ¬fails b i) := by
  constructor
  · intro sound i b m fail
    obtain ⟨inList,n⟩ := (reviewCorrect _ _ i b).2.mp m
    exact n (sound b inList i fail)
  · intro safe b h i fail
    by_cases m : i ∈ candidates b
    · exact m
    · exact (safe i b ((reviewCorrect _ _ i b).2.mpr ⟨h,m⟩) fail).elim

theorem overcautious :
    ∃ (candidates : Bool → List Bool) (fails : Bool → Bool → Prop),
      (∀ i b, b ∈ retain candidates [true,false] i → ¬fails b i) ∧
      (∃ b i, fails b i) ∧ (∃ b i, b ∈ retain candidates [true,false] i) ∧
      (∃ b i, b ∈ review candidates [true,false] i ∧ ¬fails b i) := by
  let table := fun b : Bool => if b then [true,false] else []
  let fails := fun b i : Bool => b = true ∧ i = true
  refine ⟨table,fails,(safeRetention _ _ _).mp ?_,⟨true,true,rfl,rfl⟩,
    ⟨false,true,by decide⟩,⟨true,false,by decide,by decide⟩⟩
  rintro _ _ _ ⟨rfl,rfl⟩
  simp [table]

/-- pp. 165–166。三步修订的模型。新增条件可能击败理由，再加一个
条件又可恢复。撤去后者便使原来恢复的许可再次失效。
另有一项推论从不受这一组变动影响，因此不能把某些推论的
非单调性直接量化到每个信念与每次修订的组合。 -/
theorem localDefeat :
    ∃ (good : Bool → List Bool → Prop),
      good true [] ∧ ¬good true [true] ∧ good true [false,true] ∧
      ∀ changes, good false changes := by
  let good := fun (i : Bool) (xs : List Bool) => i = false ∨ true ∉ xs ∨ false ∈ xs
  exact ⟨good,by decide,by decide,by decide,fun _ => Or.inl rfl⟩

/-- 图 4.5。以语对作推论，反查得到的补集作为许可情形表。
把重组出的判断交给第一章的条件句算法。只解释列入清单的情形。
这里不能把“在实作中未被列为潜在击败项”换成客观必然性。 -/
theorem writeRetention {C : Type} [DecidableEq C] [DecidableEq B]
    (candidates : B → List (C × C)) (changes : List B)
    (work : List (C × C)) (b : B) (p q : C) :
    (p,q) ∈ writeConditionals
      (fun x y => some (decide (b ∈ retain candidates changes (x,y)))) work ↔
       (p,q) ∈ work ∧ b ∈ changes ∧ (p,q) ∉ candidates b := by
  rw [conditional_entry]
  simp only [Option.some.injEq,decide_eq_true_eq,(reviewCorrect candidates changes (p,q) b).2]

/-- p. 166。把不相容理解为没有一个允许情形能同时实现两者。
若测试性质不受限制，反向可直接选择“是 p 而非 q”。
若语言里无此类分离测试，不能直接套用。 -/
def incompatible (p q : W → Prop) := ¬∃ w, p w ∧ q w

theorem incompatibilityInclusion (p q : W → Prop) [DecidablePred q] :
    (∀ w, p w → q w) ↔ ∀ t, incompatible q t → incompatible p t := by
  constructor
  · exact fun h _ n ⟨w,a,b⟩ => n ⟨w,h _ a,b⟩
  · intro h w a
    by_cases b : q w
    · exact b
    · exact (h (fun v => p v ∧ ¬q v) (fun ⟨_,qv,_,n⟩ => n qv) ⟨w,a,a,b⟩).elim

/-- pp. 169–172。区分对说话人的记分和其发话倾向。承诺的后果与现有资格不同，
且共同体记下的承诺可以多于当事人会实际说出的内容。 -/
theorem scoreAndConduct :
    ∃ (s : Score Bool) (prepared : Bool → Prop),
      prepared true ∧ ¬prepared false ∧ s.committed true ∧
      (s.committed true → s.committed false) ∧ ¬s.entitled false ∧
      s.entitled true ∧ ¬licenses s true false := by
  let s : Score Bool := ⟨fun _ => True,fun x => x = true⟩
  exact ⟨s,fun x => x = true,rfl,Bool.false_ne_true,trivial,id,
    Bool.false_ne_true,rfl,fun h => Bool.false_ne_true (h.2 rfl)⟩

/-- 图 4.7 与 p. 172。以二值实作答复编成归属句，直接以内容、
说话者和地位为索引。解码方向只恢复归属者的实际态度。 -/
inductive Status where
  | commitment
  | entitlement

def verbalize (answer : P → I → Status → Bool) (who : P) (what : I)
    (kind : Status) : Option (P × I × Status) :=
  if answer who what kind then some (who,what,kind) else none

theorem scoreSentence (answer : P → I → Status → Bool)
    (w x : P) (p q : I) (k l : Status) :
    verbalize answer w p k = some (x,q,l) ↔
      w = x ∧ p = q ∧ k = l ∧ answer x q l = true := by
  unfold verbalize
  split
  · rename_i yes
    constructor
    · intro h
      cases h
      exact ⟨rfl,rfl,rfl,yes⟩
    · rintro ⟨rfl,rfl,rfl,_⟩
      rfl
  · rename_i no
    constructor
    · intro h
      cases h
    · rintro ⟨rfl,rfl,rfl,h⟩
      exact (no h).elim

end PhilosophyLean.Brandom.Updating

namespace PhilosophyLean.Brandom.Updating

open Practice

variable {U C H : Type}

/-- p. 150 注 4。给出每次概念运用在各种补充假设下的判定。
若要求整份判定都由概念单独给出，这恰好要求同一概念的各次运用逐项相同。
这个强条件只是检验两种读法的差别，不把一切背景差异算入塞拉斯的“内容”。 -/
theorem contentCriterion (term : U → C) (pattern : U → H → Prop) :
    (∃ law : C → H → Prop, ∀ u h, pattern u h ↔ law (term u) h) ↔
    ∀ u v, term u = term v → ∀ h, pattern u h ↔ pattern v h := by
  constructor
  · rintro ⟨law,m⟩ u v e h
    rw [m u,m v,e]
  · intro h
    exact ⟨fun c a => ∃ v, term v = c ∧ pattern v a,fun u a =>
      ⟨fun p => ⟨u,rfl,p⟩, fun ⟨v,e,p⟩ => (h v u e a).mp p⟩⟩

/-- 每次经验运用都认可一项、排除一项。两项共同的反事实约束以外，
第三项由场合决定。例子保留了内容层面存在共同约束的可能。 -/
theorem empiricalUse :
    ∃ (term : Bool → Unit) (pat : Bool → Option Bool → Prop),
      (∀ u, pat u (some true) ∧ ¬pat u (some false)) ∧
      ¬∃ law : Unit → Option Bool → Prop, ∀ u a, pat u a ↔ law (term u) a := by
  let f := fun (u : Bool) (a : Option Bool) => a.getD u = true
  refine ⟨fun _ => (),f,fun _ => ⟨rfl,Bool.false_ne_true⟩,?_⟩
  exact fun h => Bool.false_ne_true (((contentCriterion _ _).mp h true false rfl none).mp rfl)

/-- pp. 163–165。若用“其他条件不变”把不合后件的情形统统
排除，得到的式子对任何推论都成立，连有实际反例的推论也能通过。 -/
theorem circularProviso (a b : U → Prop) [DecidablePred b] :
    stable (fun u => ¬(a u ∧ ¬b u)) a b ∧
    ((∃ u, a u ∧ ¬b u) → ¬stable (fun _ => True) a b) :=
  ⟨fun u h p => by by_cases q : b u; exact q; exact (h ⟨p,q⟩).elim,fun ⟨u,p,n⟩ h => n (h u trivial p)⟩

/-- p. 166 注 18。把行表转为列补表再转回。新表中的断言不超出原清单，
在册者恰好还原。两次互换都不需要给非在册的信念指定判断。 -/
theorem transposeTwice [DecidableEq U] [DecidableEq H]
    (t : U → List H) (us : List U) (hs : List H) (u : U) (h : H) (seen : u ∈ us) :
    h ∈ retain (retain t us) hs u ↔ h ∈ hs ∧ h ∈ t u := by
  rw [(reviewCorrect _ _ _ _).2,(reviewCorrect _ _ _ _).2]
  simp [seen]

/-- 单个新前提都允许保留的推论，可能在两项一起变动时被击败。
单项表的完整性不保证它可以替代对增补后再增补的重新评估。 -/
theorem jointUpdate :
    ∃ a b : List Bool → Prop, a [] ∧ b [] ∧ (∀ x, a [x] ∧ b [x]) ∧
      a [true,false] ∧ ¬b [true,false] := by
  refine ⟨fun _ => True,fun l => ¬(true ∈ l ∧ false ∈ l),trivial,by decide,?_,
    trivial,by decide⟩
  intro x
  cases x <;> decide

/-- 第 166 页。词汇中有哪些测试项会影响由不相容集反推后承的结论。
只准许两项都排斥的非空测试，仍可漏掉一个使 p 真而 q 假的情形。 -/
theorem restrictedTests :
    ∃ (p q test : Option Bool → Prop),
      (∃ w, p w ∧ q w) ∧ (∃ w, test w) ∧ incompatible q test ∧
      (incompatible q test → incompatible p test) ∧ ¬∀ w, p w → q w := by
  refine ⟨fun w => w ≠ none,fun w => w = some true,fun w => w = none,
    ⟨some true,by decide,rfl⟩,⟨none,rfl⟩,?_,fun _ ⟨_,n,e⟩ => n e,?_⟩
  · rintro ⟨_,rfl,e⟩
    cases e
  · exact fun h => Bool.false_ne_true (Option.some.inj (h (some false) (by decide)))

/-- pp. 169–172。把每一步只要求传递承诺的路径接回前面追责模型。
从起点有资格、终点无资格，找到路径中的一步，在该步资格没有传下去。 -/
theorem breakInWarrant (s : Score C) (step : C → C → Prop)
    (carry : ∀ a b, step a b → s.committed a → s.committed b)
    [DecidablePred s.entitled] {p q : C}
    (path : Chain step p q) (start : s.committed p) (ok : s.entitled p)
    (lost : ¬s.entitled q) :
    s.committed q ∧ ∃ a b, step a b ∧ s.committed a ∧ s.entitled a ∧ ¬s.entitled b := by
  have forward : ∀ {x y}, Chain step x y → s.committed x → s.committed y := by
    intro x y route c
    induction route with
    | one e => exact carry _ _ e c
    | more _ e ih => exact carry _ _ e ih
  refine ⟨forward path start,?_⟩
  induction path with
  | one e => exact ⟨_,_,e,start,ok,lost⟩
  | @more b c t e ih =>
    by_cases mid : s.entitled b
    · exact ⟨b,c,e,forward t start,mid,lost⟩
    · exact ih mid

/-- p. 172。两个地位共用一个词形时，能够把实作回答从词形
无损读回，恰须两项总是一致。故地位若可分，两种句子须有区分手段。 -/
theorem eraseStatus (j : U → C → Status → Prop) :
    (∃ r : U → C → Prop, ∀ u c k, j u c k ↔ r u c) ↔
      ∀ u c, j u c .commitment ↔ j u c .entitlement := by
  constructor
  · rintro ⟨r,h⟩ u c
    exact (h u c _).trans (h u c _).symm
  · intro h
    refine ⟨fun u c => j u c .entitlement,fun u c k => ?_⟩
    cases k
    · exact h _ _
    · exact Iff.rfl

end PhilosophyLean.Brandom.Updating

namespace PhilosophyLean.Brandom.Modal

open Practice Updating Categories

variable {W P A T F C : Type}

/-- 第五章第 174–177 页。把一个概念运用的后果放回同一组辅助判断。
对每个辅助判断都能替换，等于在任意给定范围中保持所有稳健后果。
反向证明需要能单查任何一组辅助判断。 -/
theorem sameConsequences (out : C → A → P → Prop) (a b : C) :
    (∀ h p, out a h p ↔ out b h p) ↔
      ∀ scope : A → Prop, ∀ p, (∀ h, scope h → out a h p) ↔
        (∀ h, scope h → out b h p) := by
  constructor
  · intro h _ _
    exact ⟨fun f x y => (h _ _).mp (f x y),fun f x y => (h _ _).mpr (f x y)⟩
  · intro e h p
    have k := e (fun x => x = h) p
    exact ⟨fun x => k.mp (fun _ eq => eq.symm ▸ x) h rfl,
      fun x => k.mpr (fun _ eq => eq.symm ▸ x) h rfl⟩

/-- pp. 180–182。两个分类都非空，也都有后果。
应用条件相同而后果不同，以及后果相同而应用条件不同，出现在同一模型。 -/
theorem twoComponents :
    ∃ (whenUse thenDo : Bool × Bool → Bool → Prop),
      (∀ x, (∃ u, whenUse x u) ∧ (∃ v, thenDo x v)) ∧
      (∃ x y a, whenUse x = whenUse y ∧ thenDo x a ∧ ¬thenDo y a) ∧
      (∃ x y a, thenDo x = thenDo y ∧ whenUse x a ∧ ¬whenUse y a) :=
  ⟨fun x y => x.1 = y,fun x y => x.2 = y,fun x => ⟨⟨x.1,rfl⟩,x.2,rfl⟩,
    ⟨(true,true),(true,false),true,rfl,rfl,Bool.false_ne_true⟩,
    (true,true),(false,true),true,rfl,rfl,Bool.false_ne_true⟩

/-- pp. 184–186。把“必须经验确立”读成“不能仅凭先天根据确立”。
由非空的物理实例找出否定第三项全称命题的见证。 -/
theorem triad (physical conceptual prior : P → Prop)
    (instanceLaw : ∃ p, physical p) (kind : ∀ p, physical p → conceptual p)
    (empirical : ∀ p, physical p → ¬prior p) :
    (∃ p, conceptual p ∧ ¬prior p) ∧ ¬∀ p, conceptual p → prior p := by
  obtain ⟨p,h⟩ := instanceLaw
  exact ⟨⟨p,kind p h,empirical p h⟩,fun k => empirical p h (k p (kind p h))⟩

/-- 第 190–191 页。每人都能给原有判定表增添一项，
不能由此推出同一套经验规范唯一决定了模态规范。两套记录都包含
认可和不认可。这里把能力简化成能给出延伸原表的函数。 -/
theorem elaborationVsRules :
    ∃ (ordinary : Bool → Bool → Bool) (modal : Bool → Option Bool → Bool),
      (∀ p, ∃ f : Option Bool → Bool, (∀ x, f (some x) = ordinary p x) ∧
        (∃ x, f x = true) ∧ (∃ x, f x = false) ∧ modal p = f) ∧
      ¬∃ f : (Bool → Bool) → Option Bool → Bool, ∀ p, modal p = f (ordinary p) := by
  refine ⟨fun _ => id,fun u a => a.getD u,fun u =>
    ⟨fun a => a.getD u,fun _ => rfl,⟨some true,rfl⟩,⟨some false,rfl⟩,rfl⟩,?_⟩
  rintro ⟨f,h⟩
  exact Bool.false_ne_true (congrFun ((h false).trans (h true).symm) none)

/-- p. 193 注 24。两个情形的前件和后件都同进同退。
条件式在整个范围成立，实际有前件仍推不出后件在整个范围成立。 -/
theorem modalFallacy :
    ∃ p q : Bool → Prop, p true ∧ q true ∧ stable (fun _ => True) p q ∧
      ¬∀ w, q w :=
  ⟨fun w => w = true,fun w => w ≠ false,rfl,by decide,
    fun _ _ e => by rw [e]; decide,fun h => h false rfl⟩

/-- pp. 193–194。每条推论可以分别找到至少两个保持的变化，
却可能没有任何一条推论在所有变化下保持。 -/
theorem localExplanations :
    ∃ good : Mark → Mark → Prop,
      (∀ i, ∃ x y, x ≠ y ∧ good i x ∧ good i y) ∧ ¬∃ i, ∀ x, good i x := by
  refine ⟨fits,?_,paired_but_not_joint.2⟩
  intro i
  cases i
  · exact ⟨.ripe,.cultivar,by decide⟩
  · exact ⟨.cultivar,.green,by decide⟩
  · exact ⟨.green,.ripe,by decide⟩

/-! pp. 195–198。区分“实际历程中早于概念使用”和“另一历程从无概念使用”。
模型取一个候选规律，区分它的真值与对该规律作断言的事件。时间恒定只是
给相关论证的一个简化条件。以下不重建物理学上的诺特定理。 -/
def constantInTime (law : W → T → Prop) :=
  ∀ w t u, law w t ↔ law w u

def neverUsers (users : W → T → Prop) (w : W) := ∀ t, ¬users w t

theorem prehistoryGap :
    ∃ law users : Bool → Bool → Prop,
      constantInTime law ∧ law true false ∧ ¬users true false ∧ users true true ∧
      neverUsers users false ∧ (∀ t, ¬law false t) :=
  ⟨fun w _ => w = true,fun w t => w = true ∧ t = true,fun _ _ _ => Iff.rfl,
    rfl,fun h => Bool.false_ne_true h.2,⟨rfl,rfl⟩,
    fun _ h => Bool.false_ne_true h.1,fun _ => Bool.false_ne_true⟩

/-- 给定各历程中的恒定性，跨历程比较只需一个共同参照时刻。
这条额外的跨历程条件不能从同一路径上的时间对称取得。 -/
theorem oneAnchor (law users : W → T → Prop) (fixed : constantInTime law)
    (t : T) : (∀ w, neverUsers users w → ∀ u, law w u) ↔
      ∀ w, neverUsers users w → law w t :=
  ⟨fun h w n => h w n t,fun h w n u => (fixed w t u).mp (h w n)⟩

/-- 第 197 页注 30。对每个时间点都有真谓词的冗余律。拒绝以
“发生了一个真的断言”代入这一步，因其另有发话事件条件。 -/
theorem timeAndTruth (truth : T → (T → Prop) → Prop)
    (redundant : ∀ t p, truth t p ↔ p t) (photons : T → Prop) (before now : T)
    (says : T → (T → Prop) → Prop) (light : photons before)
    (silent : ∀ p, ¬says before p) :
    (truth now (fun _ => photons before) ↔ truth before photons) ∧
      truth before photons ∧ ¬∃ p, says before p ∧ truth before p :=
  ⟨(redundant _ _).trans (redundant _ _).symm,
    (redundant _ _).mpr light,fun ⟨_,s,_⟩ => silent _ s⟩

/-! 第 200 页注 33。先在标签上给出对称的不相容表。
如要等同两列相同的标签，必须证明两端的代表都可换。 -/
def sameProfile (conflict : P → P → Prop) (x y : P) :=
  ∀ z, conflict x z ↔ conflict y z

theorem exchangeLabels (conflict : P → P → Prop)
    (symm : ∀ a b, conflict a b → conflict b a)
    {x y a b : P} (h : sameProfile conflict x y) (k : sameProfile conflict a b) :
    conflict x a ↔ conflict y b :=
  ⟨fun e => symm _ _ ((k _).mp (symm _ _ ((h _).mp e))),
    fun e => symm _ _ ((k _).mpr (symm _ _ ((h _).mpr e)))⟩

/-- 比较两个对称且无自环的表。两表均能从不相容轮廓区分三个标签，
任意两不同项的判定也相同，排斥的边却不同。这里给还原者的信息是
任意项是否相异，未另给“相异而且相容”的判定。 -/
def separated (conflict : P → P → Prop) :=
  ∀ x y, sameProfile conflict x y → x = y

theorem differenceOnly :
    ∃ r s : Option Bool → Option Bool → Prop,
      (∀ x, ¬r x x ∧ ¬s x x) ∧ (∀ x y, (r x y ↔ r y x) ∧ (s x y ↔ s y x)) ∧
      separated r ∧ separated s ∧ ∃ x y, r x y ∧ ¬s x y := by
  let edge (x y : Option Bool) := x = some true ∧ y = some false ∨
    x = some false ∧ y = some true
  refine ⟨(· ≠ ·),edge,?_,?_,?_,?_,none,some true,by decide,by decide⟩
  · intro x
    cases x with
    | none => simp [edge]
    | some b => cases b <;> simp [edge]
  · intro x y
    refine ⟨ne_comm,?_⟩
    simp only [edge, and_comm,or_comm]
  · intro x y h
    by_cases e : x = y
    · exact e
    · exact ((h y).mp e rfl).elim
  · intro x y h
    have a := h (some true)
    have b := h (some false)
    cases x with
    | none => cases y with
      | none => rfl
      | some c => cases c <;> simp [edge] at a b
    | some c =>
      cases y with
      | none => cases c <;> simp [edge] at a b
      | some d => cases c <;> cases d <;> first | rfl | simp [edge] at a b

/-- pp. 201–202。补足第一章的检验。三个对象各自只遗漏一项，
各对都共现，任一对象的反项却须只取一项，不在对象域。 -/
theorem noPairConflict :
    (∀ p q : Mark, ∃ a, fits a p ∧ fits a q) ∧
      (∀ a : Mark, ¬∃ b, converseOf fits a b) := by
  refine ⟨paired_but_not_joint.1,?_⟩
  rintro a ⟨b,h⟩
  obtain ⟨x,i,j⟩ := paired_but_not_joint.1 a b
  exact (h x).mp (Ne.symm j) (Ne.symm i)

end PhilosophyLean.Brandom.Modal

namespace PhilosophyLean.Brandom.Modal

open Practice Categories Updating

variable {W V F P C A : Type}

/-- 第 201–203 页。若每个对象至少漏掉两个相斥项，则没有对象反项。
若每一性质在性质表内有补，则得到所说的不对称。两条要求都须核。
例如，以所有谓词为性质时，补性质可由逐点否定构造。 -/
theorem asymmetry (has : A → P → Prop)
    (closed : ∀ p, ∃ q, ∀ x, has x q ↔ ¬has x p)
    (omits : ∀ x, ∃ p q, ¬has x p ∧ ¬has x q ∧ ∀ z, has z p → ¬has z q) :
    (∀ p, ∃ q, converseOf (fun k x => has x k) p q) ∧
    (∀ x, ¬∃ y, converseOf has x y) := by
  refine ⟨closed,?_⟩
  intro x
  obtain ⟨_,_,p,q,r⟩ := omits x
  exact excludedPair has x p q r

/-- 独立检验对象与性质的不对称能否保证给定的性质族。
若把任意谓词都算作性质，取总真谓词为例。即使对补运算封闭，
它也没有可实现的排斥项。因此须另指明哪些性质算作族中的规定项。 -/
theorem noLiveRival :
    ∃ p : Mark → Prop, (∃ x, p x) ∧
      (∀ q : Mark → Prop, (∃ x, q x) → ¬incompatible p q) ∧
      ∀ x, ¬∃ y, converseOf (fun a (k : Mark → Prop) => k a) x y := by
  refine ⟨fun _ => True,⟨.green,trivial⟩,
    fun _ ⟨x,h⟩ n => n ⟨x,trivial,h⟩,?_⟩
  rintro a ⟨b,h⟩
  exact (h (fun _ => True)).mp trivial trivial

/-- 第 208 页。对任何有限词汇都有未收入的真内容，每个真内容
又有某部词汇可以表达。用自然数标识真内容，以严格上界标识词汇。 -/
theorem noFinalLexicon :
    ∃ saysFact : Nat → Nat → Prop,
      (∀ v, ∃ f, ¬saysFact v f) ∧ (∀ f, ∃ v, saysFact v f) ∧
      ¬∃ f, ∀ v, ¬saysFact v f := by
  refine ⟨fun v f => f < v,fun v => ⟨v,Nat.lt_irrefl _⟩,
    fun f => ⟨f+1,Nat.lt_succ_self _⟩,?_⟩
  exact fun ⟨f,h⟩ => h (f+1) (Nat.lt_succ_self _)

/-- 第 209 页。保持景色不变，比较有观察者和没有观察者的两个情形。
用“若有人在场则有愉快反应”界定美。掌握此项规定须掌握反应概念，
但满足此项规定不要求在本情形有任何反应。另给一个不满足规定的景色。 -/
theorem sunset :
    ∃ (human : Bool → Prop) (pleasure beauty : Bool → Bool → Prop)
      (graspsRule graspsResponse : Bool → Prop),
      (∀ w x, beauty w x ↔ ∀ v, human v → pleasure v x) ∧
      (∀ a, graspsRule a → graspsResponse a) ∧
      (∃ a, graspsRule a) ∧ (∃ w, human w ∧ pleasure w true) ∧
      beauty false true ∧ ¬beauty false false ∧ ¬human false ∧
      ¬∃ x, pleasure false x :=
  ⟨fun w => w = true,fun w x => w = true ∧ x = true,fun _ x => x = true,
    fun a => a = true,fun a => a = true,fun _ _ =>
    ⟨fun h _ v => ⟨v,h⟩, fun h => (h true rfl).2⟩,fun _ h => h,
    ⟨true,rfl⟩,⟨true,rfl,rfl,rfl⟩,rfl,Bool.false_ne_true,Bool.false_ne_true,
    fun ⟨_,h,_⟩ => Bool.false_ne_true h⟩

/-! pp. 210–214。接下来规定两种内容关系必须怎样对应。
以正后承和排斥分别表示两个方向的要求。把是否服从规范和有无该项规范
分开。对准关系只描述符合规范的内容，不凭它推导规范已设立。 -/
structure Profile (P : Type) where
  follows : P → P → Prop
  rulesOut : P → P → Prop

def matchesAt (claims : Profile C) (facts : Profile F) (about : C → F)
    (c : C) (f : F) :=
  (∀ d, claims.follows c d ↔ facts.follows f (about d)) ∧
    (∀ d, claims.rulesOut c d ↔ facts.rulesOut f (about d))

/-- 同一批后承和排斥关系同时符合两项事实，它们对能说出的各项有同样的后承和排斥关系。
当有关事实全有表达、且排斥表分离事实时，至多有一个解。 -/
theorem uniqueFact (claims : Profile C) (facts : Profile F) (about : C → F)
    (cover : ∀ f, ∃ c, about c = f) (sep : separated facts.rulesOut)
    {c : C} {f g : F} (h : matchesAt claims facts about c f)
    (k : matchesAt claims facts about c g) : f = g := by
  apply sep
  intro x
  obtain ⟨d,rfl⟩ := cover x
  exact (h.2 d).symm.trans (k.2 d)

/-- 在所查范围中，事实变则发话内容变。只记录变化的这一面，
未规定变化后的内容与事实对准。 -/
def tracksDifference (fact : W → F) (claim : W → C) :=
  ∀ u v, fact u ≠ fact v → claim u ≠ claim v

theorem trackingFromFit (claims : Profile C) (facts : Profile F) (about : C → F)
    (cover : ∀ f, ∃ c, about c = f) (sep : separated facts.rulesOut)
    (fact : W → F) (claim : W → C)
    (fit : ∀ w, matchesAt claims facts about (claim w) (fact w)) :
    tracksDifference fact claim := by
  intro u v e same
  have b := fit v
  rw [← same] at b
  exact e (uniqueFact claims facts about cover sep (fit u) b)

/-- 可完全同步追踪，且每个事实上都有内容恰当的说法，仍可能
当事人用了错误说法。另一例只在实际点对准，在变化后未跟上。 -/
theorem trackingIsNotFit :
    ∃ (p : Profile Bool) (fact inverted fixed : Bool → Bool),
      (∀ w, matchesAt p p id (fact w) (fact w)) ∧
      tracksDifference fact inverted ∧
      (∀ w, ¬matchesAt p p id (inverted w) (fact w)) ∧
      matchesAt p p id (fixed true) (fact true) ∧ ¬tracksDifference fact fixed := by
  let p : Profile Bool := ⟨(· = ·),(· ≠ ·)⟩
  have ok (w : Bool) : matchesAt p p id w w := ⟨fun _ => Iff.rfl,fun _ => Iff.rfl⟩
  refine ⟨p,id,(!·),fun _ => true,ok,?_,?_,ok true,?_⟩
  · intro u v d
    cases u <;> cases v <;> first | decide | exact (d rfl).elim
  · intro w fit
    have bad : w = !w := (fit.1 (!w)).mp rfl
    cases w <;> cases bad
  · exact fun h => h false true Bool.false_ne_true rfl

/-- 在容许情形上比较两个性质的后承和冲突。第 213–214 页的过渡，
若再加上情形覆盖和每个候选情形都判准两项，就可把判断端的
范围关系送到事实端并反向送回。 -/
theorem rangeTransfer {S : Type} (realize : S → W)
    (onto : ∀ w, ∃ s, realize s = w) (p q : W → Prop) (u v : S → Prop)
    (first : ∀ s, u s ↔ p (realize s)) (second : ∀ s, v s ↔ q (realize s)) :
    ((∀ s, u s → v s) ↔ ∀ w, p w → q w) ∧
    (incompatible u v ↔ incompatible p q) := by
  constructor
  · constructor
    · intro h w
      obtain ⟨s,rfl⟩ := onto w
      exact fun a => (second s).mp (h s ((first s).mpr a))
    · exact fun h s a => (second s).mpr (h _ ((first s).mp a))
  · constructor
    · rintro h ⟨w,a,b⟩
      obtain ⟨s,rfl⟩ := onto w
      exact h ⟨s,(first s).mpr a,(second s).mpr b⟩
    · exact fun h ⟨s,a,b⟩ => h ⟨_,(first s).mp a,(second s).mp b⟩

/-- 实际点的完整资料加上另一种变化中完全正确的跟踪，仍可能
漏掉表外的模态反例。两套模型中把“有某性质”及“伴随后果”
分别记录。两套观察都覆盖正、负两种值。 -/
theorem missedPossibility :
    ∃ p q r : Option Bool → Prop, (∀ w, p w → q w) ∧
      (∀ b, p (some b) ↔ b = true) ∧
      (∀ b, (q (some b) ↔ b = true) ∧ (r (some b) ↔ b = true)) ∧
      ¬∀ w, p w → r w :=
  ⟨fun w => w ≠ some false,fun w => w ≠ some false,fun w => w = some true,
    fun _ => id,by intro b; cases b <;> decide,by intro b; cases b <;> decide,
    fun h => Option.noConfusion (h none (by decide))⟩

end PhilosophyLean.Brandom.Modal

namespace PhilosophyLean.Brandom.Modal

variable {P : Type}

/-- 第 200 页。“仅仅相异”还有比通常的不等更窄的含义，
即不排斥且排斥表不同。如果外加标签已按性质去重的条件，
对不同标签来说仅仅相异便是未排斥。 -/
def indifferent (r : P → P → Prop) (x y : P) :=
  ¬r x y ∧ ¬sameProfile r x y

theorem knownIdentity (r : P → P → Prop) (sep : separated r)
    [DecidableRel r] (x y : P) (d : x ≠ y) : r x y ↔ ¬indifferent r x y := by
  constructor
  · exact fun h i => i.1 h
  · intro n
    by_cases yes : r x y
    · exact yes
    · exact (n ⟨yes,fun eq => d (sep _ _ eq)⟩).elim

/-- 同一张“仅仅相异”表在标签上可以来自两个不相容表。
一个表不排斥两个标签，因为二者同轮廓。另一个表直接排斥二者。
另设一个与两者仅仅相异的标签，排除空例。 -/
def link (dense : Bool) (x y : Bool × Bool) :=
  x ≠ (false,false) ∧ y ≠ (false,false) ∧ x ≠ y ∧ (dense = true ∨ x.1 ≠ y.1)

theorem indifferentTable (d : Bool) (x y : Bool × Bool) :
    indifferent (link d) x y ↔
      (x = (false,false) ∧ y ≠ (false,false)) ∨
      (y = (false,false) ∧ x ≠ (false,false)) := by
  have nonzero (u : Bool × Bool) (h : u ≠ (false,false)) : ∃ v, link d u v := by
    rcases u with ⟨a,b⟩
    cases a
    · exact ⟨(true,false),h,by decide,by simp,Or.inr Bool.false_ne_true⟩
    · exact ⟨(false,true),h,by decide,by simp,Or.inr (Ne.symm Bool.false_ne_true)⟩
  constructor
  · rintro ⟨n,k⟩
    by_cases a : x = (false,false)
    · exact Or.inl ⟨a,fun b => k (by rw [a,b]; exact fun _ => Iff.rfl)⟩
    by_cases b : y = (false,false)
    · exact Or.inr ⟨b,a⟩
    have ne : x ≠ y := fun e => k (by rw [e]; exact fun _ => Iff.rfl)
    have sparse : d ≠ true := fun e => n ⟨a,b,ne,Or.inl e⟩
    have same : x.1 = y.1 := by
      by_cases e : x.1 = y.1
      · exact e
      · exact (n ⟨a,b,ne,Or.inr e⟩).elim
    exfalso
    apply k
    intro z
    constructor
    · rintro ⟨_,h,_,m⟩
      have r : y.1 ≠ z.1 := same ▸ m.resolve_left sparse
      exact ⟨b,h,fun e => r (congrArg Prod.fst e),Or.inr r⟩
    · rintro ⟨_,h,_,m⟩
      have r : x.1 ≠ z.1 := same.symm ▸ m.resolve_left sparse
      exact ⟨a,h,fun e => r (congrArg Prod.fst e),Or.inr r⟩
  · rintro (⟨e,h⟩ | ⟨e,h⟩)
    · obtain ⟨v,m⟩ := nonzero y h
      exact ⟨fun r => r.1 e,fun j => ((j v).mpr m).1 e⟩
    · obtain ⟨v,m⟩ := nonzero x h
      exact ⟨fun r => r.2.1 e,fun j => ((j v).mp m).1 e⟩

theorem hiddenAlias :
    (∀ x y, indifferent (link false) x y ↔ indifferent (link true) x y) ∧
    (∃ x y, indifferent (link false) x y) ∧
    (∃ x y, ¬link false x y ∧ link true x y) := by
  refine ⟨fun x y => (indifferentTable _ x y).trans (indifferentTable _ x y).symm,
    ⟨(false,false),(true,false),(indifferentTable _ _ _).mpr (Or.inl ⟨rfl,by decide⟩)⟩,
    (true,false),(true,true),?_⟩
  simp [link]

end PhilosophyLean.Brandom.Modal

namespace PhilosophyLean.Brandom.Sortals

open Practice Categories

variable {X K Y O C D W : Type}

/-- 第六章 pp. 216–220。判准以分类函数的核表示。“至少 n 个”
用 n 个相互可区别的见证表达，不假设整个论域有限。 -/
def atLeast (n : Nat) (applies : X → Prop) (key : X → K) :=
  ∃ witness : Fin n → X,
    (∀ i, applies (witness i)) ∧ ∀ i j, key (witness i) = key (witness j) → i = j

theorem preserveCount (n : Nat) (young adultKind : X → Prop) (a : X → K) (b : X → Y)
    (includeAll : ∀ x, young x → adultKind x)
    (reflects : ∀ x y, young x → young y → b x = b y → a x = a y) :
    atLeast n young a → atLeast n adultKind b := by
  rintro ⟨w,inList,d⟩
  exact ⟨w,fun i => includeAll _ (inList i),
    fun i j e => d i j (reflects _ _ (inList i) (inList j) e)⟩

/-- 一人去、回两次。乘客记录按行程分开，人按共同的旅客号识别。
两个键都用普通等号，无须先相对化等号本身。 -/
theorem twoTrips :
    ∃ (passenger : Fin 2 → Fin 2) (person : Fin 2 → Unit),
      atLeast 2 (fun _ => True) passenger ∧ ¬atLeast 2 (fun _ => True) person :=
  ⟨id,fun _ => (),⟨id,fun _ => trivial,fun _ _ h => h⟩,
    fun ⟨_,_,d⟩ => (show (0 : Fin 2) ≠ 1 by decide) (d 0 1 rfl)⟩

/-- p. 217 注 1。若甲乙、乙丙各差一个单位即视作分辨不出，
这不是从某个单一的色调标识函数得到的同一判准。 -/
theorem indistinguishableSteps :
    ¬∃ shade : Nat → K, ∀ x y, shade x = shade y ↔ x ≤ y + 1 ∧ y ≤ x + 1 := by
  rintro ⟨s,h⟩
  have e := ((h 0 1).mpr (by decide)).trans ((h 1 2).mpr (by decide))
  exact (show ¬(2 ≤ 0+1) by decide) ((h 0 2).mp e).2

/-- pp. 221–223。名称固定同一对象后，命名时的阶段描述可以失效。
年龄跨过阈值本身并不使两个固定指称在后期分离。 -/
theorem laterCat (kitten cat : W → O) (now later : W) (young : W → O → Prop)
    (fixedA : ∀ w, kitten w = kitten now) (fixedB : ∀ w, cat w = cat now)
    (same : kitten now = cat now) (atFirst : young now (kitten now))
    (past : ¬young later (cat later)) :
    young now (cat now) ∧ ¬young later (kitten later) ∧
      ∀ w, ∀ p : O → Prop, p (kitten w) ↔ p (cat w) := by
  have eq (w : W) := (fixedA w).trans (same.trans (fixedB w).symm)
  exact ⟨same ▸ atFirst,fun h => past (eq later ▸ h),fun w p => by rw [eq w]⟩

/-- 新模型只在实际历程中同地且同时存亡，未预设同一。
把黏土改制为球的反事实分开两者。 -/
theorem statueAndClay :
    ∃ (place : Bool → Bool → Option Nat) (survive : Bool → Bool → Prop),
      (∀ t, place t true = place t false) ∧ place true true = some 0 ∧
      place false false = none ∧ survive true true ∧ survive true false ∧
      survive false true ∧ ¬survive false false ∧ (true : Bool) ≠ false :=
  ⟨fun t _ => if t then some 0 else none,fun w item => w = true ∨ item = true,
    fun _ => rfl,rfl,rfl,Or.inl rfl,Or.inl rfl,Or.inr rfl,by decide,by decide⟩

/-- pp. 224–225。按同一键归并呈现。检验 LL1 对给定性质是否总成立。 -/
def respects (key : X → K) (p : X → Prop) :=
  ∀ x y, key x = key y → p x → p y

def cut (n : Nat) (x : Nat × Bool) := n ≤ x.1

def finer (n : Nat) (x : Nat × Bool) :=
  n < x.1 ∨ (n = x.1 ∧ x.2 = true)

/-- 每次加入条件都缩小适用范围。先在当前边界拆开一对同键的呈现，
再删去这一整对，余者又可代换。任取 n 均有下一步。 -/
theorem alternating (n : Nat) :
    respects Prod.fst (cut n) ∧ ¬respects Prod.fst (finer n) ∧
    (∀ x, finer n x ↔ cut n x ∧ (n ≠ x.1 ∨ x.2 = true)) ∧
    (∀ x, cut (n+1) x ↔ finer n x ∧ n ≠ x.1) ∧
    (∃ x, cut n x ∧ ¬finer n x) ∧ (∃ x, finer n x ∧ ¬cut (n+1) x) := by
  refine ⟨fun _ _ eq h => by unfold cut at *; rw [← eq]; exact h,?_,?_,?_,
    ⟨(n,false),Nat.le_refl _,?_⟩,⟨(n,true),Or.inr ⟨rfl,rfl⟩,Nat.not_succ_le_self _⟩⟩
  · intro h
    have no := h (n,true) (n,false) rfl (Or.inr ⟨rfl,rfl⟩)
    exact no.elim (Nat.lt_irrefl _) (fun e => Bool.false_ne_true e.2)
  · intro x
    constructor
    · rintro (lt | ⟨eq,t⟩)
      · exact ⟨Nat.le_of_lt lt,Or.inl (Nat.ne_of_lt lt)⟩
      · exact ⟨Nat.le_of_eq eq,Or.inr t⟩
    · rintro ⟨le,d⟩
      by_cases e : n = x.1
      · exact Or.inr ⟨e,d.resolve_left (fun h => h e)⟩
      · exact Or.inl (Nat.lt_of_le_of_ne le e)
  · intro x
    exact ⟨fun h => ⟨Or.inl h,Nat.ne_of_lt h⟩,
      fun ⟨h,d⟩ => h.elim id (fun p => (d p.1).elim)⟩
  · exact fun h => h.elim (Nat.lt_irrefl _) (fun e => Bool.false_ne_true e.2)

/-! 第 228 页正文与注 14、15。有一项通常描述足以推出给定的倾向性质，
与每个具有该倾向的对象都可由这样的描述覆盖，是两种量词。 -/
def agrees (p : C → X → Prop) (a b : X) :=
  ∀ c, p c a ↔ p c b

def supported (o : C → X → Prop) (s : X → Prop) :=
  ∃ c, (∃ x, o c x) ∧ ∀ x, o c x → s x

/-- 每一普通描述都带有非平凡倾向后果，每个倾向也确有
非空的普通描述足以推出。两个候选的全部普通描述相同，
但其中一个在另一路径上也表现出这个倾向。 -/
theorem footnoteFourteen :
    ∃ (o s : Bool → Bool × Bool → Prop),
      (∀ c, (∃ x, o c x) ∧ (∃ x, ¬s c x) ∧ (∀ x, o c x → s c x)) ∧
      (∀ d, supported o (s d)) ∧
      ∃ a b, agrees o a b ∧ ¬agrees s a b := by
  let o := fun (c : Bool) (x : Bool × Bool) => x.1 = c
  let s := fun (d : Bool) (x : Bool × Bool) => x.1 = d ∨ (d = true ∧ x.2 = true)
  have k (d : Bool) : supported o (s d) :=
    ⟨d,⟨(d,false),rfl⟩,fun _ e => Or.inl e⟩
  refine ⟨o,s,fun c => ⟨⟨(c,false),rfl⟩,⟨(!c,false),?_⟩,fun _ e => Or.inl e⟩,
    k,(false,true),(false,false),fun _ => Iff.rfl,?_⟩
  · cases c <;> simp [s]
  · intro h
    exact ((h true).mp (Or.inr ⟨rfl,rfl⟩)).elim Bool.false_ne_true
      (fun h => Bool.false_ne_true h.2)

/-- 一种较强但可检验的补充条件。每次有 s，都有某个同一对象
具有的普通描述足以使之有 s。无需一个反向定义对所有对象都适用。 -/
theorem pointwiseCover (o : C → X → Prop) (s : D → X → Prop)
    (cover : ∀ d x, s d x → ∃ c, o c x ∧ ∀ y, o c y → s d y)
    {a b : X} (h : agrees o a b) : agrees s a b := by
  intro d
  constructor
  · intro m
    obtain ⟨c,u,k⟩ := cover d a m
    exact k b ((h c).mp u)
  · intro m
    obtain ⟨c,u,k⟩ := cover d b m
    exact k a ((h c).mpr u)

/-- 允许以全部普通描述的真值轮廓作输入时，能否推出所有倾向性质同判，
恰好等于各倾向性质可由这些轮廓决定。未保证所构造的函数可在对象语言中表达。 -/
theorem exactTransfer (o : C → X → Prop) (s : D → X → Prop) :
    (∀ a b, agrees o a b → agrees s a b) ↔
      ∀ d, ∃ decode : (C → Prop) → Prop, ∀ x, s d x ↔ decode (fun c => o c x) := by
  constructor
  · intro h d
    apply (definedByConduct _ _).mpr
    intro x y e
    exact h x y (fun c => by rw [show o c x = o c y from congrFun e c]) d
  · intro k a b h d
    obtain ⟨r,e⟩ := k d
    rw [e a,e b,show (fun c => o c a) = (fun c => o c b) from
      funext (fun c => propext (h c))]

/-- 注 15 的 X、Y 策略。X 保持同指代换，补助假设可参与两类谓词。
Y 在一对同指的词上有别。不能把 Y 的差别当作对象的不同。 -/
theorem partitionCheck (name : X → O) (frame : K → X → Prop) (keep : K → Prop)
    (safe : ∀ k, keep k → respects name (frame k)) {a b : X}
    (eq : name a = name b) :
    ∀ k, frame k a → ¬frame k b → ¬keep k :=
  fun k yes no wanted => no (safe k wanted a b eq yes)

/-- 把不同种类词的判准理解成跨情形的识别表。
存在某处全局差别，即使每个位置有各自的延续候选，
仍不保证对每个当前候选都能找到一项分歧。 -/
theorem globalNotEach :
    ∃ a b : Bool → Bool → Prop,
      (∀ x, ∃ w, a x w) ∧ (∀ x, ∃ w, b x w) ∧
      (∃ x w, a x w ∧ ¬b x w) ∧ (∃ y, ∀ w, a y w ↔ b y w) :=
  ⟨fun x w => w = x,fun _ w => w = true,fun x => ⟨x,rfl⟩,
    fun _ => ⟨true,rfl⟩,⟨false,false,rfl,Bool.false_ne_true⟩,true,fun _ => Iff.rfl⟩

end PhilosophyLean.Brandom.Sortals

namespace PhilosophyLean.Brandom.Sortals

open Practice Categories

variable {X C D M S O : Type}

/-- pp. 230–231。以两个坐标分别表示部件清单和保持功能的结构。
固定清单而破坏结构，以及更换部件而保留结构，两种改变方向相反。 -/
theorem partsAndStructure :
    ∃ (sumKey objectKey : Bool × Bool → Bool),
      (∀ x, ∃ y, sumKey y = sumKey x ∧ objectKey y ≠ objectKey x) ∧
      (∀ x, ∃ z, objectKey z = objectKey x ∧ sumKey z ≠ sumKey x) ∧
      (¬∃ f : Bool → Bool, ∀ x, objectKey x = f (sumKey x)) ∧ ¬∃ g : Bool → Bool, ∀ x, sumKey x = g (objectKey x) := by
  refine ⟨Prod.fst,Prod.snd,?_,?_,?_,?_⟩
  · rintro ⟨a,b⟩
    exact ⟨(a,!b),rfl,by cases b <;> simp⟩
  · rintro ⟨a,b⟩
    exact ⟨(!a,b),rfl,by cases a <;> simp⟩
  · rintro ⟨_,h⟩
    exact Bool.false_ne_true ((h (true,false)).trans (h (true,true)).symm)
  · rintro ⟨_,h⟩
    exact Bool.false_ne_true ((h (false,true)).trans (h (true,true)).symm)

/-- pp. 232–233。反向也须检验。把使用哪一个同指词形纳入条件，
只查当前事实也可能不容许同指替换。它首先是一个关于句框的例子，
不能没有论证就归入经验性质。 -/
theorem localOpaque :
    ∃ (reference : Bool × Bool → Bool)
      (sentence : Bool × Bool → Bool × Bool → Prop),
      (∀ x, localAt Prod.fst (sentence x)) ∧
      (∃ w x y, reference x = reference y ∧ sentence x w ∧ ¬sentence y w) :=
  ⟨Prod.fst,fun x w => x.2 = w.1,fun x u v h => by change x.2 = u.1 ↔ x.2 = v.1; rw [h],
    (true,false),(true,true),(true,false),rfl,rfl,Bool.false_ne_true⟩

/-- pp. 228、234–235。日常词与科学词可取不同名字。
若同指只保证普通描述同判，逐实例覆盖把这项保证传给倾向性质。
只须有一个日常项能逐一同所有科学候选分开，就会破坏全面同指覆盖。
没有从“几乎所有都是强跨类”直接推出这个逐项见证。 -/
theorem clash (ordinary : M → X) (science : S → X) (ref : X → O)
    (o : C → X → Prop) (s : D → X → Prop)
    (transparent : ∀ a b, ref a = ref b → agrees o a b)
    (cover : ∀ d x, s d x → ∃ c, o c x ∧ ∀ y, o c y → s d y)
    (m : M) (diverge : ∀ t, ∃ d, s d (ordinary m) ∧ ¬s d (science t)) :
    ¬imageCoverage (fun u => ref (ordinary u)) (fun t => ref (science t)) := by
  intro complete
  obtain ⟨t,eq⟩ := complete m
  obtain ⟨d,h,n⟩ := diverge t
  exact n ((pointwiseCover o s cover (transparent _ _ eq) d).mp h)

end PhilosophyLean.Brandom.Sortals

namespace PhilosophyLean.Brandom.Nominalism

open Categories Modal Practice

variable {T R X I W : Type}

/-! 第七章 §§1–2。T 是用作样本和被分类的表达式类型，R 是选定方面的
功能记录。元理论给出这样的记录，不等于断定点引号在对象语言中命名它。
第 250 页注 19 若区分词型和符号设计型，T 取后者。 -/

/-- 普通引号保留原来的词形。点引号换用译语的样本。
这里先给两个语言各自的谓词分类，检验无英语而有德语的情形。 -/
theorem absentEnglish :
    ∃ (present : Bool → Bool → Prop) (role : Bool → Unit)
      (predicate : Bool → Bool → Prop),
      present true true ∧ present true false ∧ ¬present false true ∧
      present false false ∧ (∀ w t, predicate w t → present w t) ∧
      ¬predicate false true ∧ predicate false false ∧
      (∀ w s, (∃ t, present w t ∧ sameRole role s t) ∧
        ∀ t, present w t → sameRole role s t → predicate w t) := by
  let live := fun w t : Bool => w = true ∨ t = false
  exact ⟨live,fun _ => (),live,Or.inl rfl,Or.inr rfl,by decide,Or.inr rfl,
    fun _ _ h => h,by decide,Or.inr rfl,
    fun _ _ => ⟨⟨false,Or.inr rfl,rfl⟩,fun _ h _ => h⟩⟩

/-- pp. 242–243。先不选取角色标识。只按指定的规范测试逐项比对。 -/
def similar (test : I → T → Prop) (keep : I → Prop) (x y : T) :=
  ∀ i, keep i → (test i x ↔ test i y)

/-- 所有判语在换样词后都保持，恰须两样词通过同一批测试。
右侧只量化分类所得诸项，未引入等价类名称。
普遍量化仅作同域分类的外延检验，不能据此把所有复数句读成全称句。 -/
theorem quotationTest (test : I → T → Prop) (keep : I → Prop) (x y : T) :
    similar test keep x y ↔
      ∀ p : T → Prop, (∀ t, similar test keep x t → p t) ↔
        (∀ t, similar test keep y t → p t) := by
  constructor
  · intro e p
    exact ⟨fun h t k => h t (fun i a => (e i a).trans (k i a)),
      fun h t k => h t (fun i a => (e i a).symm.trans (k i a))⟩
  · intro h
    exact (h (similar test keep x)).mp (fun _ d => d) y (fun _ _ => Iff.rfl)

/-- 广义的同职与作为形容词的同职未必重合。加入一项规范测试可能
缩小分类范围，原有两项表达在较粗测试下仍然不可区分。 -/
theorem choiceOfTests :
    ∃ (test : Bool → Bool × Bool → Prop) (coarse fine : Bool → Prop)
      (adjective : Bool × Bool → Prop) (a b : Bool × Bool),
      (∀ i, coarse i → fine i) ∧ similar test coarse a b ∧
      ¬similar test fine a b ∧ adjective a ∧ ¬adjective b ∧
      (∀ t, similar test fine a t → adjective t) ∧
      ¬(∀ t, similar test coarse a t → adjective t) := by
  let test := fun i : Bool => fun t : Bool × Bool =>
    (if i then t.2 else t.1) = true
  have coarse : similar test (fun i => i = false) (true,true) (true,false) := by
    rintro _ rfl
    exact Iff.rfl
  refine ⟨test,fun i => i = false,fun _ => True,fun t => t.2 = true,
    (true,true),(true,false),fun _ _ => trivial,coarse,?_,rfl,Bool.false_ne_true,
    fun _ h => (h true trivial).mp rfl,fun h => Bool.false_ne_true (h _ coarse)⟩
  exact fun h => Bool.false_ne_true ((h true trivial).mp rfl)

/-- p. 244 与 p. 269。在计入的可能语言中，先要有一个同职表达，
再检验每个同职表达的规范资格。实际使用者和可能语言的域分列。 -/
def distributed (domain : T → Prop) (role : T → R) (sample : T) (p : T → Prop) :=
  (∃ t, domain t ∧ sameRole role sample t) ∧
  ∀ t, domain t → sameRole role sample t → p t

theorem changeIllustration (domain : T → Prop) (role : T → R) {a b : T}
    (eq : sameRole role a b) (p : T → Prop) :
    distributed domain role a p ↔ distributed domain role b p := by
  let e := interchangeable_samples eq
  constructor
  · rintro ⟨⟨t,l,r⟩,all⟩
    exact ⟨⟨t,l,(e t).mp r⟩,fun u d h => all u d ((e u).mpr h)⟩
  · rintro ⟨⟨t,l,r⟩,all⟩
    exact ⟨⟨t,l,(e t).mpr r⟩,fun u d h => all u d ((e u).mp h)⟩

/-- 令可进入的虚拟表达式来自某个可及历程中确有的用法。
这一种重建比单纯给定可能表达式的域更强。 -/
def virtualAt (access : W → W → Prop) (actual : W → T → Prop) (w : W) (t : T) :=
  ∃ v, access w v ∧ actual v t

/-- 没有人使用过语言的历程中，实际域的非空读法失败。若规范测试
足以固定所断言的语法类别，则虚拟读法成功恰须可以通向至少一段
有相应样本的历史。光有某种语言可用仍不够。 -/
theorem virtualLanguages (users : W → I → Prop) (actual : W → T → Prop)
    (used : ∀ w t, actual w t → ∃ i, users w i) (access : W → W → Prop)
    (role : T → R) (s : T) (category : T → Prop) (base : category s)
    (respects : Sortals.respects role category) :
    (∀ w, neverUsers users w → ¬distributed (actual w) role s category) ∧
    ((∀ w, neverUsers users w → distributed (virtualAt access actual w) role s category) ↔
      ∀ w, neverUsers users w →
        ∃ v, access w v ∧ (∃ i, users v i) ∧ ∃ t, actual v t ∧ role t = role s) := by
  constructor
  · rintro w none ⟨⟨t,l,_⟩,_⟩
    obtain ⟨i,h⟩ := used w t l
    exact none i h
  · constructor
    · intro h w n
      obtain ⟨t,⟨v,a,l⟩,e⟩ := (h w n).1
      exact ⟨v,a,used v t l,t,l,e⟩
    · intro h w n
      obtain ⟨v,a,_,t,d,e⟩ := h w n
      exact ⟨⟨t,⟨v,a,d⟩,e⟩,fun u _ k => respects s u k.symm base⟩

/-- 在无实际表达的历程，可能域的非空分类可真。即便如此，
将同职者也放入这个历程的狭义本体仍需一条另行规定的存在条件。
两个候选域都承认一个普通殊相，只有第二个还收表达式类型。 -/
theorem virtualScope :
    ∃ (actual : Bool → Bool → Prop) (narrow wide : Option Bool → Prop)
      (role : Bool → Bool) (s : Bool),
      (∀ t, ¬actual false t) ∧
      distributed (virtualAt (fun _ _ => True) actual false) role s (fun t => t = true) ∧
      narrow none ∧ wide none ∧ (∀ t, narrow t → wide t) ∧
      ¬(∃ t, narrow (some t) ∧ sameRole role s t) ∧
      (∃ t, wide (some t) ∧ sameRole role s t) :=
  ⟨fun w _ => w = true,fun t => t = none,fun _ => True,id,true,
    fun _ => Bool.false_ne_true,⟨⟨true,⟨true,trivial,rfl⟩,rfl⟩,fun _ _ h => h⟩,
    rfl,trivial,fun _ _ => trivial,
    fun ⟨_,h,_⟩ => Option.noConfusion h,⟨true,trivial,rfl⟩⟩

end PhilosophyLean.Brandom.Nominalism

namespace PhilosophyLean.Brandom.Nominalism

open Categories

variable {T R X : Type}

/-! §§3–4。分配式单称词（DST）保留复数用法。对自然种类的一般断言、
棋子的规则和点引号分类分别检验，不设一个量词统摄三者。 -/

/-- 第 248 页注 16、249 页注 17。借用第一章模型，把最常规的个体选作
自然种类泛称的检验点。任取 n，域内第一项合格，其余 n 项都可例外。
这只是测试“多数”“全部”两种量词，不给出狮子或蜉蝣的完整语义。 -/
theorem genericExceptions (n : Nat) :
    ∃ k f : Nat → Prop, ordinarily id k f ∧ selected id k 0 ∧ f 0 ∧
      (∀ i, i < n → k (i+1) ∧ ¬f (i+1)) ∧ (∀ i, k i → i ≤ n) ∧
      ∀ i, k i → f i → i = 0 := by
  refine ⟨fun i => i ≤ n,fun i => i = 0,?_,⟨Nat.zero_le _,fun _ _ => Nat.zero_le _⟩,
    rfl,fun i h => ⟨h,Nat.succ_ne_zero i⟩,fun _ h => h,fun _ _ h => h⟩
  exact fun i h => Nat.eq_zero_of_le_zero (h.2 0 (Nat.zero_le _))

/-- 不能易位的规则约束可允许的走法。即使对每个实物都记录其材料，
并恰好看遍它的实际走法，所有观察仍可与两套给出不同许可的规则相容。
这里检验从记录到规范的一步，不是把第二套规则也说成国际象棋规则。 -/
theorem pawnRecord :
    ∃ (wood : Bool → Prop) (played a b : Bool → Bool → Prop),
      (∀ pawn, wood pawn) ∧ (∀ pawn, played pawn false) ∧
      (∀ p m, played p m → a p m ∧ b p m) ∧
      (∀ p, ¬a p true) ∧ (∀ p, b p true) ∧
      ¬∃ test : (Bool → Prop) → (Bool → Bool → Prop) → Prop,
        (test wood played ↔ ∀ p, ¬a p true) ∧ (test wood played ↔ ∀ p, ¬b p true) := by
  refine ⟨fun _ => True,fun _ m => m = false,fun _ m => m = false,
    fun _ _ => True,fun _ => trivial,fun _ => rfl,fun _ _ h => ⟨h,trivial⟩,
    fun _ => (Ne.symm Bool.false_ne_true),fun _ => trivial,?_⟩
  rintro ⟨_,h,k⟩
  exact k.mp (h.mpr (fun _ => (Ne.symm Bool.false_ne_true))) false trivial

/-- 对逐项适用的判语，何时能用指一个个体取代分配式指称？
只允许在原域中选这个个体。判语可区分个体时，必须且只须
合格的表达式恰有一个。这个检验不涉及额外引入的部分之和。 -/
theorem distributedOrOne (domain : T → Prop) (role : T → R) (s : T) (d : T) :
    (∀ p : T → Prop, distributed domain role s p ↔ p d) ↔
      domain d ∧ sameRole role s d ∧
        ∀ t, domain t → sameRole role s t → t = d := by
  constructor
  · intro h
    obtain ⟨⟨t,l,e⟩,unique⟩ := (h (fun u => u = d)).mpr rfl
    have eq := unique t l e
    exact ⟨eq ▸ l,eq ▸ e,unique⟩
  · rintro ⟨l,e,unique⟩ p
    exact ⟨fun h => h.2 d l e,fun pd =>
      ⟨⟨d,l,e⟩,fun t dl de => (unique t dl de).symm ▸ pd⟩⟩

/-- pp. 250–254。把语法分类限制在四个有关的范畴。Sum.inl t 是原样本，
Sum.inr t 是以它构成的 the •t•。右支本身又能作为下一层点引号的样本。
两个层次的标记是重建的句法约定，不把角色记录当作被指称的对象。 -/
inductive Category where
  | adjective | common | sentence | dst
  deriving DecidableEq

def levelRole (role : T → R) : Sum T T → Sum R R
  | .inl t => .inl (role t)
  | .inr t => .inr (role t)

def grammar (c : T → Category) : Sum T T → Category
  | .inl t => c t
  | .inr _ => .dst

def asCategory (role : T → R) (c : T → Category) (s : Sum T T) (k : Category) :=
  distributed (fun _ => True) (levelRole role) s (fun t => grammar c t = k)

/-- 只要同职关系细到足以保持语法类别，两层分类的全部结果如下。
检验包括普通名词、陈述句两例。第一层没有从等价关系单独推出语法同类。 -/
theorem nestedQuotation (role : T → R) (c : T → Category)
    (fine : ∀ t u, role t = role u → c t = c u) (s : T) (k : Category) :
    (asCategory role c (.inl s) k ↔ c s = k) ∧
    (asCategory role c (.inr s) k ↔ k = .dst) := by
  constructor
  · constructor
    · exact fun h => h.2 (.inl s) trivial rfl
    · intro e
      refine ⟨⟨.inl s,trivial,rfl⟩,?_⟩
      rintro (t | t) _ eq
      · exact (fine t s (Sum.inl.inj eq)).trans e
      · exact Sum.noConfusion eq
  · constructor
    · exact fun h => (h.2 (.inr s) trivial rfl).symm
    · rintro rfl
      refine ⟨⟨.inr s,trivial,rfl⟩,?_⟩
      rintro (t | t) _ eq
      · exact Sum.noConfusion eq
      · exact rfl

/-- 第 254 页的正斜体两句。外层谈已经构成的 DST，
两处肯定和两处否定在同一个模型中同时成立。 -/
theorem twoTriangularities (role : T → R) (c : T → Category)
    (fine : ∀ t u, role t = role u → c t = c u) (s : T) (adj : c s = .adjective) :
    asCategory role c (.inl s) .adjective ∧ ¬asCategory role c (.inl s) .dst ∧
      asCategory role c (.inr s) .dst ∧ ¬asCategory role c (.inr s) .adjective := by
  have p := nestedQuotation role c fine s .adjective
  have q := nestedQuotation role c fine s .dst
  have ne : Category.adjective ≠ .dst := by decide
  exact ⟨p.1.mpr adj,fun h => ne (adj.symm.trans (q.1.mp h)),
    q.2.mpr rfl,fun h => ne (p.2.mp h)⟩

end PhilosophyLean.Brandom.Nominalism

namespace PhilosophyLean.Brandom.Nominalism

open Practice

variable {X N : Type}

/-! §5。布兰顿按塞拉斯的讲法对照贝格曼和《逻辑哲学论》。
要求凭有限次、逐项有根据的解释来奠基，是以下模型另加的成功标准。
可能另有非奠基式的说明。 -/

def grounded (given : X → Prop) (requires : X → X → Prop) : Nat → X → Prop
  | 0, x => given x
  | n+1, x => given x ∨ ∀ y, requires x y → grounded given requires n y

/-- 在一批尚未取得根据的任务中，每次至少留下一项同类任务，
任何有限深度的展开都不足以完成。这里不要求剩余任务是全新的。 -/
theorem deferredGround (given pending : X → Prop) (requires : X → X → Prop)
    (openTask : ∀ x, pending x → ¬given x)
    (next : ∀ x, pending x → ∃ y, requires x y ∧ pending y) :
    ∀ n x, pending x → ¬grounded given requires n x := by
  intro n
  induction n with
  | zero => exact openTask
  | succ n ih =>
    intro x p h
    obtain ⟨y,edge,q⟩ := next x p
    exact ih y q ((Or.resolve_left h (openTask x p)) y edge)

/-- 将例示本身重新命名，再要求说明它与原来两项如何相接，形成逐层新任务。
若须先掌握图示关系才能理解它的说明，便回到同一任务。
两者都不能从空白奠基，只有后一图有环。 -/
theorem regressAndCircle :
    let fresh := fun x y : Nat => y = x+1
    let loop := fun x y : Unit => y = x
    (∀ n, ¬grounded (fun _ => False) fresh n 0) ∧
    (∀ x, ¬Chain fresh x x) ∧
    (∀ n, ¬grounded (fun _ => False) loop n ()) ∧ Chain loop () () := by
  intro fresh loop
  have advances {a b : Nat} (h : Chain fresh a b) : a < b := by
    induction h with
    | one h => exact Nat.le_of_eq h.symm
    | more _ e ih => exact Nat.lt_trans ih (Nat.le_of_eq e.symm)
  exact ⟨fun n => deferredGround _ (fun _ => True) fresh (fun _ _ h => h)
      (fun x _ => ⟨x+1,rfl,trivial⟩) n 0 trivial,
    fun x h => Nat.lt_irrefl x (advances h),
    fun n => deferredGround _ (fun _ => True) loop (fun _ _ h => h)
      (fun x _ => ⟨x,rfl,trivial⟩) n () trivial,.one rfl⟩

/-- pp. 257–258。一个内容加 n 层“为真”。把引文单向的推论许可
放在承诺记录上。即使语义真值处处相同，仍需另外的承诺规则
才能从原句的断言回到真谓词的断言。 -/
theorem truthElimination :
    (∀ accept : Nat → Prop, (∀ n, accept (n+1) → accept n) →
      ∀ n m, m ≤ n → accept n → accept m) ∧
    (∃ (accept holds : Nat → Prop),
      (∀ n, holds (n+1) ↔ holds n) ∧ (∀ n, accept n → holds n) ∧
      (∀ n, accept (n+1) → accept n) ∧ accept 1 ∧ accept 0 ∧ ¬accept 2) := by
  constructor
  · intro accept step n m le
    induction le with
    | refl => exact id
    | step _ ih => exact fun h => ih (step _ h)
  · exact ⟨fun n => n ≤ 1,fun _ => True,fun _ => Iff.rfl,fun _ _ => trivial,
      fun _ h => Nat.le_trans (Nat.le_succ _) h,by decide,by decide,by decide⟩

/-! pp. 259–262。Jumblese 的两个例子。断言的内容和写出的名字序列
分开编码。字体名称、口语和约束变量不在本片段内。 -/
inductive Claim (N : Type) where
  | austrian (name : N)
  | subtler (first second : N)

inductive Style where
  | script | large | small

def writeNames : Claim N → List (N × Style)
  | .austrian a => [(a,.script)]
  | .subtler a b => [(a,.large),(b,.small)]

def readNames : List (N × Style) → Option (Claim N)
  | [(a,.script)] => some (.austrian a)
  | [(a,.large),(b,.small)] => some (.subtler a b)
  | [(a,.small),(b,.large)] => some (.subtler b a)
  | _ => none

def stated (austrian : N → Prop) (subtler : N → N → Prop) : Claim N → Prop
  | .austrian a => austrian a
  | .subtler a b => subtler a b

def trueLayout (austrian : N → Prop) (subtler : N → N → Prop) (l : List (N × Style)) :=
  ∃ c, readNames l = some c ∧ stated austrian subtler c

/-- 正向编码在片段内无损。按次序留下名字、抹去样式就不能恢复真值。
反例用两种合式排法，给“较为精细”一个有方向的解释，未断言史实。 -/
theorem layoutMatters :
    (∀ (c : Claim N), readNames (writeNames c) = some c) ∧
    (∀ (a : N → Prop) (r : N → N → Prop) (c : Claim N),
      trueLayout a r (writeNames c) ↔ stated a r c) ∧
    (∃ (a : Bool → Prop) (r : Bool → Bool → Prop) (u v : List (Bool × Style)),
      u.map Prod.fst = v.map Prod.fst ∧ readNames v = some (.subtler false true) ∧
      trueLayout a r u ∧ ¬trueLayout a r v ∧
      ¬∃ interpret : List Bool → Prop,
        ∀ l, (∃ c, readNames l = some c) →
          (interpret (l.map Prod.fst) ↔ trueLayout a r l)) := by
  have roundtrip (c : Claim N) : readNames (writeNames c) = some c := by cases c <;> rfl
  refine ⟨roundtrip,?_,?_⟩
  · intro a r c
    constructor
    · rintro ⟨d,e,p⟩
      have same := Option.some.inj ((roundtrip c).symm.trans e)
      exact same.symm ▸ p
    · exact fun p => ⟨c,roundtrip c,p⟩
  · let a := fun _ : Bool => False
    let r := fun i j : Bool => i = true ∧ j = false
    let u : List (Bool × Style) := [(true,.large),(false,.small)]
    let v : List (Bool × Style) := [(true,.small),(false,.large)]
    have yes : trueLayout a r u := ⟨.subtler true false,rfl,⟨rfl,rfl⟩⟩
    have no : ¬trueLayout a r v := by
      rintro ⟨c,e,p⟩
      have k : Claim.subtler false true = c := Option.some.inj e
      subst c
      exact Bool.false_ne_true p.1
    refine ⟨a,r,u,v,rfl,rfl,yes,no,?_⟩
    rintro ⟨_,h⟩
    exact no ((h v ⟨_,rfl⟩).mp ((h u ⟨_,rfl⟩).mpr yes))

end PhilosophyLean.Brandom.Nominalism

namespace PhilosophyLean.Brandom.Nominalism

open Practice

variable {X T R : Type}

/-! §§1、6。第 238–239 页允许先学会以“例示三角性”这串字作初阶分类。
第 263–264 页否认能在不会初阶分类时先掌握分析意义上的例示和性质谈论。
区分发话的字面形式、在某时已经掌握的能力和可经重组获得的能力。 -/
def earliest (master : Nat → X → Prop) (x : X) (n : Nat) :=
  master n x ∧ ∀ m, master m x → n ≤ m

/-- 把 PP 必要性按照在每一时点都成立的实践依赖来读。
沿任意依赖链可恢复最迟何时必须已经掌握所需能力，不能推出严格早于。 -/
theorem firstMastery (master : Nat → X → Prop) (required : X → X → Prop)
    (dependencies : ∀ t, closedUnder (master t) required) {a b : X}
    (path : Chain required a b) {m n : Nat}
    (aFirst : earliest master a m) (bFirst : earliest master b n) : n ≤ m := by
  apply bFirst.2
  have prior {x y : X} (h : Chain required x y) : master m x → master m y := by
    induction h with
    | one e => exact fun x => dependencies m _ _ x e
    | more _ e ih => exact fun x => dependencies m _ _ (ih x) e
  exact prior path aFirst.1

/-- 长式在第 0 时已经用来作初阶报告。第 1 时才掌握短式与分析用法。
将分析用法也放在第 0 时，仍可遵守同一依赖。例子只检验相容性。 -/
theorem surfaceOrder :
    ∃ (longForm shortForm : Nat → Prop) (master : Bool → Nat → Bool → Prop)
      (requires : Bool → Bool → Prop),
      longForm 0 ∧ ¬shortForm 0 ∧ shortForm 1 ∧
      requires true false ∧ (∀ route t, closedUnder (master route t) requires) ∧
      (∀ route t, longForm t → master route t false) ∧
      earliest (master true) false 0 ∧ earliest (master true) true 1 ∧
      earliest (master false) false 0 ∧ earliest (master false) true 0 := by
  let master := fun (route : Bool) (t : Nat) (high : Bool) =>
    high = false ∨ route = false ∨ 1 ≤ t
  refine ⟨fun _ => True,fun t => 1 ≤ t,master,fun a b => a = true ∧ b = false,
    trivial,by decide,by decide,⟨rfl,rfl⟩,fun _ _ _ _ _ l => Or.inl l.2,
    fun _ _ _ => Or.inl rfl,⟨Or.inl rfl,fun _ _ => Nat.zero_le _⟩,
    ⟨Or.inr (Or.inr (Nat.le_refl _)),?_⟩,⟨Or.inl rfl,fun _ _ => Nat.zero_le _⟩,
    ⟨Or.inr (Or.inl rfl),fun _ _ => Nat.zero_le _⟩⟩
  rintro m (h | h | h)
  · cases h
  · cases h
  · exact h

/-- p. 264。输入有穷名册、可比较的功能记录及语法判据。
输出“所有与所示样本同职的表达式均合格”的检查结果。能提供这些输入
是解释者加的实现条件，不是从会作一次三角形报告中推得的。 -/
def elaborate [DecidableEq R] (entries : List T) (role : T → R)
    (s : T) (check : T → Bool) : Bool :=
  entries.all (fun t => decide (role t = role s → check t = true))

/-- 对固定样本，算法若要对任一判据都与全域上的分配式检查等效，
恰须名册无遗漏地收齐这一职能的所有实现。无需收齐全词表。
必要性用“在这份名册里”作反向测试，该测试未必是语法范畴。 -/
theorem rosterCriterion [DecidableEq R] [DecidableEq T]
    (entries : List T) (role : T → R) (s : T) :
    (∀ check : T → Bool, elaborate entries role s check = true ↔
      distributed (fun _ => True) role s (fun t => check t = true)) ↔
      ∀ t, sameRole role s t → t ∈ entries := by
  have eq (check : T → Bool) : elaborate entries role s check = true ↔
      ∀ t, t ∈ entries → sameRole role s t → check t = true := by
    simp only [elaborate,List.all_eq_true,sameRole,decide_eq_true_eq]
  constructor
  · intro h t e
    let member := fun u => decide (u ∈ entries)
    have yes : elaborate entries role s member = true :=
      (eq member).mpr (fun _ present _ => decide_eq_true present)
    exact of_decide_eq_true (((h member).mp yes).2 t trivial e)
  · intro all check
    exact (eq check).trans
      ⟨fun h => ⟨⟨s,trivial,rfl⟩,fun t _ e => h t (all t e) e⟩,
       fun h t _ e => h.2 t trivial e⟩

/-- 若比较的角色已经决定了要检查的语法类别，一件样本就够。
这说明上一结果中的“任一判据”不能不加限制地移用到第 264 页。 -/
theorem sampleAlone [DecidableEq R] (role : T → R) (s : T) (check : T → Bool)
    (fine : Sortals.respects role (fun t => check t = true)) :
    elaborate [s] role s check = true ↔
      distributed (fun _ => True) role s (fun t => check t = true) := by
  have eq : elaborate [s] role s check = true ↔ check s = true := by
    simp [elaborate]
  exact eq.trans ⟨fun h => ⟨⟨s,trivial,rfl⟩,fun t _ e => fine _ _ e.symm h⟩,
    fun h => h.2 s trivial rfl⟩

end PhilosophyLean.Brandom.Nominalism

namespace PhilosophyLean.Brandom.Nominalism

variable {N X T R : Type}

/-! 第 265–268 页。合用同一套点引号分类方法和同一份基层报告。
给名物化词项安排两种语义。右支 R 在宽容读法中充当抽象对象的候选域，
由同一角色决定同指（注 45 的一种试拟），没有把这当作塞拉斯的主张。
左支普通单称词可以指称失败。 -/
def isNominal : Sum N T → Prop
  | .inl _ => False
  | .inr _ => True

def refers (ordinary : N → Option X) (role : T → R) (allow : Bool) :
    Sum N T → Sum X R → Prop
  | .inl n, .inl x => ordinary n = some x
  | .inr s, .inr r => allow = true ∧ role s = r
  | _, _ => False

/-- 两种读法对每个普通名称连同空名都判断相同。在宽容读法中，
两名物化词共指的充要条件恰是两样词同职。 -/
theorem commonReferent (ordinary : N → Option X) (role : T → R) :
    (∀ n o, refers ordinary role false (.inl n) o ↔ refers ordinary role true (.inl n) o) ∧
    (∀ s t, (∃ o, refers ordinary role true (.inr s) o ∧
        refers ordinary role true (.inr t) o) ↔ sameRole role s t) := by
  constructor
  · rintro _ (_ | _) <;> exact Iff.rfl
  · intro s t
    constructor
    · rintro ⟨(_ | _),h,k⟩
      · exact False.elim h
      · exact k.2.trans h.2.symm
    · exact fun e => ⟨.inr (role s),⟨rfl,rfl⟩,⟨rfl,e⟩⟩

/-- 第 242 页和第 268 页注 45。取规范测试结果本身作抽象候选的同一判准。
在这一个可选择的语义扩张中，名物化词同指，恰好等于不用提及抽象对象
也能给出的条件，即两样词的分类范围接受一切相同的逐项判语。
这表明分类可以为扩张提供根据，分类规则本身并不要求作此扩张。 -/
def signature {I : Type} (test : I → T → Prop) (keep : I → Prop) (t : T) (i : I) :=
  keep i ∧ test i t

theorem abstractorFromTests {I : Type} (ordinary : N → Option X)
    (test : I → T → Prop) (keep : I → Prop) (a b : T) :
    (∃ o, refers ordinary (signature test keep) true (.inr a) o ∧
          refers ordinary (signature test keep) true (.inr b) o) ↔
    ∀ p : T → Prop, (∀ t, similar test keep a t → p t) ↔
        (∀ t, similar test keep b t → p t) := by
  refine ((commonReferent ordinary (signature test keep)).2 a b).trans
    (Iff.trans ?_ (quotationTest test keep a b))
  constructor
  · intro e i k
    have h : (keep i ∧ test i b) = (keep i ∧ test i a) := congrFun e i
    exact ⟨fun u => (show keep i ∧ test i b from h.symm ▸ And.intro k u).2,
      fun u => (show keep i ∧ test i a from h ▸ And.intro k u).2⟩
  · intro h
    exact funext (fun i => propext
      ⟨fun p => ⟨p.1,(h i p.1).mpr p.2⟩,fun p => ⟨p.1,(h i p.1).mp p.2⟩⟩)

/-- 片段中的三类原子句依次为“x 是三角的”“三角性是一项性质”
和“x 例示三角性”。每个 s 都可放到样词位置。 -/
inductive Atom (X T : Type) where
  | plain (x : X) (s : T)
  | property (s : T)
  | exemplifies (x : X) (s : T)

/-- 第一种解释按分配式规则和基层述谓读取。第二种解释通过所指查找
相应角色的一个实现。两个查询偶然同值不足以建立下面的全称等价。 -/
def content (ordinary : N → Option X) (role : T → R)
    (adj : T → Prop) (applies : T → X → Prop) : Bool → Atom X T → Prop
  | _, .plain x s => applies s x
  | false, .property s => distributed (fun _ => True) role s adj
  | false, .exemplifies x s => applies s x
  | true, .property s =>
      ∃ r, refers ordinary role true (.inr s) (.inr r) ∧ ∃ t, role t = r ∧ adj t
  | true, .exemplifies x s =>
      ∃ r, refers ordinary role true (.inr s) (.inr r) ∧ ∃ t, role t = r ∧ applies t x

/-- 两种解释对片段中每个句子都同判，恰须语法资格及在各个对象上的
适用性都容许同职替换。若同职关系太粗，两种解释确会分歧。 -/
theorem agreementCriterion (ordinary : N → Option X) (role : T → R)
    (adj : T → Prop) (applies : T → X → Prop) :
    (∀ q, content ordinary role adj applies false q ↔
          content ordinary role adj applies true q) ↔
      Sortals.respects role adj ∧ ∀ x, Sortals.respects role (fun t => applies t x) := by
  constructor
  · intro h
    constructor
    · intro a b e p
      have d := (h (.property b)).mpr ⟨role b,⟨rfl,rfl⟩,a,e,p⟩
      exact d.2 b trivial rfl
    · intro x a b e p
      exact (h (.exemplifies x b)).mpr ⟨role b,⟨rfl,rfl⟩,a,e,p⟩
  · rintro ⟨gram,use⟩ (⟨x,s⟩ | ⟨s⟩ | ⟨x,s⟩)
    · exact Iff.rfl
    · constructor
      · intro d
        exact ⟨role s,⟨rfl,rfl⟩,s,rfl,d.2 s trivial rfl⟩
      · rintro ⟨r,ref,t,e,p⟩
        have a := gram t s (e.trans ref.2.symm) p
        exact ⟨⟨s,trivial,rfl⟩,fun u _ eq => gram _ _ eq.symm a⟩
    · constructor
      · exact fun p => ⟨role s,⟨rfl,rfl⟩,s,rfl,p⟩
      · rintro ⟨_,ref,t,e,p⟩
        exact use x t s (e.trans ref.2.symm) p

/-- 第一步的反模型族。即便把上述片段的整张真值表附加给同一份
语用分类，仍不能据此判定名物化词是否完全不指称。
这里仅限制判据能看到的材料，没有假定所有语义主张都由真值表决定。 -/
theorem pragmaticGap (ordinary : N → Option X) (role : T → R) (s : T)
    (adj : T → Prop) (applies : T → X → Prop)
    (gram : Sortals.respects role adj)
    (use : ∀ x, Sortals.respects role (fun t => applies t x)) :
    semanticRestriction (refers ordinary role false) isNominal ∧
    ¬semanticRestriction (refers ordinary role true) isNominal ∧
    ¬∃ test : (Atom X T → Prop) → Prop, ∀ b,
      test (content ordinary role adj applies b) ↔
        semanticRestriction (refers ordinary role b) isNominal := by
  have noRef : semanticRestriction (refers ordinary role false) isNominal := by
    rintro (n | t) m o h
    · exact m
    · cases o with
      | inl _ => exact h
      | inr _ => exact Bool.false_ne_true h.1
  have someRef : ¬semanticRestriction (refers ordinary role true) isNominal :=
    fun h => h (.inr s) trivial (.inr (role s)) ⟨rfl,rfl⟩
  refine ⟨noRef,someRef,?_⟩
  rintro ⟨test,h⟩
  have eq : content ordinary role adj applies false = content ordinary role adj applies true :=
    funext (fun q => propext ((agreementCriterion ordinary role adj applies).mpr ⟨gram,use⟩ q))
  have opinion := (h false).mpr noRef
  rw [eq] at opinion
  exact someRef ((h true).mp opinion)

/-- 检查上面的条件确有非平凡的共同实现。两个语言各有一个形容词
和一种非形容词。取不同对象时同一谓词可真可假，普通名称有成功也有
失败。两张表完全同判，且两种语义都有真和假的性质句及例示句。 -/
theorem twoLanguages :
    let ordinary := fun n : Bool => if n then some true else none
    let role := fun t : Bool × Bool => t.1
    let adj := fun t : Bool × Bool => t.1 = true
    let applies := fun (t : Bool × Bool) (x : Bool) => t.1 = x
    let table := content ordinary role adj applies
    (∀ q, table false q ↔ table true q) ∧
    (∀ b, table b (.property (true,false)) ∧ ¬table b (.property (false,true)) ∧
      table b (.exemplifies true (true,true)) ∧ ¬table b (.exemplifies false (true,true)) ∧
      refers ordinary role b (.inl true) (.inl true) ∧
      ∀ o, ¬refers ordinary role b (.inl false) o) ∧
    semanticRestriction (refers ordinary role false) isNominal ∧
    (∃ o, refers ordinary role true (.inr (true,false)) o ∧
          refers ordinary role true (.inr (true,true)) o) := by
  intro ordinary role adj applies table
  have gram : Sortals.respects role adj := fun _ _ e h => e.symm.trans h
  have use (x) : Sortals.respects role (fun t => applies t x) := fun _ _ e h => e.symm.trans h
  have eq := (agreementCriterion ordinary role adj applies).mpr ⟨gram,use⟩
  refine ⟨eq,?_,(pragmaticGap ordinary role (true,false) adj applies gram use).1,
    ((commonReferent ordinary role).2 _ _).mpr rfl⟩
  intro b
  have convert (q) : table false q ↔ table b q := by
    cases b with
    | false => exact Iff.rfl
    | true => exact eq q
  refine ⟨(convert _).mp ⟨⟨(true,false),trivial,rfl⟩,fun _ _ e => e⟩,
    fun h => Bool.false_ne_true (((convert _).mpr h).2 (false,true) trivial rfl),
    (convert _).mp rfl,fun h => Ne.symm Bool.false_ne_true ((convert _).mpr h),rfl,?_⟩
  rintro (_ | _) h
  · exact Option.noConfusion h
  · exact h

end PhilosophyLean.Brandom.Nominalism

namespace PhilosophyLean.Brandom.Nominalism

variable {N W O C : Type}

/-! pp. 246、257、267、269–272。W 是可容许的命名情境，N 是候选单称词。
先问一个词是否真正按指称评判，再问它在某次使用中有没有所指。
real 只圈定狭义世界中的候选者，不把 Lean 的变量域直接当作狭义世界。 -/
def nameable (genuine : N → Prop) (ref : W → N → O → Prop) (x : O) :=
  ∃ w n, genuine n ∧ ref w n x

def reism (real : O → Prop) (genuine : N → Prop) (ref : W → N → O → Prop) :=
  ∀ x, real x → nameable genuine ref x

def outsideRange (genuine : N → Prop) (ref : W → N → O → Prop) (kind : O → Prop) :=
  ∀ w n x, genuine n → ref w n x → ¬kind x

/-- 若任一真正名称都无法达到的一类候选者都可以一概排除，
就已经接受了可命名性的要求。反方向取任意这类候选者。
为从非不可命名回到正面见证，显式要求可判定，正向反证只测试单元素类。 -/
theorem exclusionCriterion (real : O → Prop) (genuine : N → Prop) (ref : W → N → O → Prop)
    [DecidablePred (nameable genuine ref)] :
    (∀ kind, outsideRange genuine ref kind → ∀ x, real x → ¬kind x) ↔
    reism real genuine ref := by
  constructor
  · intro rule x isReal
    by_cases h : nameable genuine ref x
    · exact h
    · apply False.elim
      apply rule (fun z => z = x) _ x isReal rfl
      rintro w n _ g r rfl
      exact h ⟨w,n,g,r⟩
  · rintro cover kind off x h k
    obtain ⟨w,n,g,r⟩ := cover x h
    exact off w n x g r k

/-- 原有 extra_reference_premises 的模态化与限域化。将“有名称”
改成在某个容许情境中可用真正单称词指称。语法分类本身并未穷尽
一类对象能够有哪些名称，故单列 only，且只对目标类别要求覆盖。 -/
theorem limitedBridge (real kind : O → Prop) (cross genuine : N → Prop)
    (ref : W → N → O → Prop) (grammar : ∀ n, cross n → ¬genuine n)
    (only : ∀ w n x, ref w n x → kind x → cross n)
    (cover : ∀ x, real x → kind x → nameable genuine ref x) :
    ∀ x, real x → ¬kind x := by
  intro x h k
  obtain ⟨w,n,g,r⟩ := cover x h k
  exact grammar n (only w n x r k) g

/-- 第 271 页。some true 是由动词形成的名物化词，some false 是给
一场游泳另立的普通事件名，none 是另一殊相的名字。第一个参数控制
普通事件名能否成功，第二个参数为命名情境。两种方案都拒绝动名词作真名，
都没有当下的事件指称，只有可用别名的方案满足对这两个殊相的覆盖。 -/
theorem gerundFork :
    ∃ (ref : Bool → Bool → Option Bool → Bool → Prop) (genuine : Option Bool → Prop),
      ¬genuine (some true) ∧ genuine (some false) ∧
      (∀ mode w, semanticRestriction (ref mode w) (fun n => n = some true)) ∧
      (∀ mode, ref mode false none false ∧ ∀ n, ¬ref mode false n true) ∧
      (∀ mode, reism (fun _ => True) genuine (ref mode) ↔ mode = true) := by
  let ref := fun mode w n x =>
    (n = none ∧ x = false) ∨
      (mode = true ∧ w = true ∧ n = some false ∧ x = true)
  refine ⟨ref,fun n => n ≠ some true,fun h => h rfl,by decide,?_,?_,?_⟩
  · rintro mode w _ rfl x (⟨h,_⟩ | ⟨_,_,h,_⟩) <;> cases h
  · intro mode
    refine ⟨Or.inl ⟨rfl,rfl⟩,?_⟩
    rintro _ (⟨_,h⟩ | ⟨_,h,_⟩) <;> cases h
  · intro mode
    constructor
    · intro h
      obtain ⟨_,_,_,r⟩ := h true trivial
      exact r.elim (fun a => (Ne.symm Bool.false_ne_true a.2).elim) (fun a => a.1)
    · rintro rfl x _
      cases x with
      | false => exact ⟨false,none,by decide,Or.inl ⟨rfl,rfl⟩⟩
      | true => exact ⟨true,some false,by decide,Or.inr ⟨rfl,rfl,rfl,rfl⟩⟩

/-- 第 272 页。限定一元科学描述片段。profile 保留所有纳入的描述结果。
两个候选域对任意由结果决定的存在判断都同判，恰好是每个新增候选都能
在旧域找到同一描述的代表。数目、带等号的多元断言不属此片段。 -/
theorem descriptionCriterion (profile : O → C) (small large : O → Prop)
    (incl : ∀ x, small x → large x) :
    (∀ p : C → Prop, (∃ x, small x ∧ p (profile x)) ↔
      (∃ x, large x ∧ p (profile x))) ↔
      ∀ x, large x → ∃ y, small y ∧ profile y = profile x := by
  constructor
  · intro h x l
    exact (h (fun z => z = profile x)).mpr ⟨x,l,rfl⟩
  · intro rep p
    constructor
    · exact fun ⟨x,s,t⟩ => ⟨x,incl _ s,t⟩
    · rintro ⟨x,l,t⟩
      obtain ⟨y,s,e⟩ := rep _ l
      exact ⟨y,s,e.symm ▸ t⟩

/-- “科学是尺度”加上每个候选都可被某一项科学描述正确分类，
仍允许相同的语义限制及相同的科学存在判断配合不同的本体承诺。
none、some true 有可用的普通名字，some false 与后者同类却无名。
这里把可命名途径固定在模型给出的全部情境中，未假设人类实际词库封闭。 -/
theorem scienceAndNames :
    ∃ (practice : Use (Option Bool)) (sci : Option Bool → Prop)
      (profile : Option Bool → Bool) (small : Option Bool → Prop)
      (genuine : Option Bool → Prop) (ref : Bool → Option Bool → Option Bool → Prop),
      scientificScope practice sci ∧ exclusive practice ∧ practice.makesExplicit none ∧
      (∀ x, practice.describes (some (profile x)) ∧ sci (some (profile x))) ∧
      (∃ x y, small x ∧ small y ∧ profile x ≠ profile y) ∧
      (∀ w, semanticRestriction (ref w) (fun n => n = none)) ∧
      (∀ p : Bool → Prop, (∃ x, small x ∧ p (profile x)) ↔
        (∃ x, True ∧ p (profile x))) ∧
      reism small genuine ref ∧ ¬reism (fun _ => True) genuine ref := by
  let desc := fun t : Option Bool => t ≠ none
  let profile : Option Bool → Bool := Option.isSome
  let small := fun x : Option Bool => x ≠ some false
  let ref := fun (w : Bool) (n x : Option Bool) =>
    w = true ∧ ((n = some false ∧ x = none) ∨ (n = some true ∧ x = some true))
  refine ⟨⟨desc,fun t => t = none⟩,desc,profile,small,desc,ref,
    fun _ h => h,fun _ e h => h e,rfl,
    fun _ => ⟨fun h => Option.noConfusion h,fun h => Option.noConfusion h⟩,
    ⟨none,some true,by decide,by decide,by decide⟩,?_,?_,?_,?_⟩
  · rintro w _ rfl x ⟨_,⟨e,_⟩ | ⟨e,_⟩⟩ <;> cases e
  · apply (descriptionCriterion profile small (fun _ => True) (fun _ _ => trivial)).mpr
    rintro (_ | b) _
    · exact ⟨none,by decide,rfl⟩
    · exact ⟨some true,by decide,rfl⟩
  · rintro (_ | b) h
    · exact ⟨true,some false,by decide,rfl,Or.inl ⟨rfl,rfl⟩⟩
    · cases b with
      | false => exact (h rfl).elim
      | true => exact ⟨true,some true,by decide,rfl,Or.inr ⟨rfl,rfl⟩⟩
  · intro cover
    obtain ⟨_,_,_,_,(⟨_,e⟩ | ⟨_,e⟩)⟩ := cover (some false) trivial <;> cases e

end PhilosophyLean.Brandom.Nominalism

namespace PhilosophyLean.Brandom.Nominalism.Histories
variable {W T R : Type}

/- 第七章，244、264、268–271。以例词显示表达式在实践中的作用，见 Passages.SellarsReading。以下另设可及历史来规定虚拟词型的范围，
增添可及历史可能带来新反例。假定语法类别不变会遮住这一步。 -/
theorem extend (A B : W → W → Prop) (actual : W → T → Prop) (w : W)
    (role : T → R) (s : T) (cat : T → Prop)
    (inc : ∀ v, A w v → B w v)
    (base : distributed (virtualAt A actual w) role s cat) :
    distributed (virtualAt B actual w) role s cat ↔
    ∀ v, B w v → ∀ t, actual v t → role t = role s → cat t := by
  constructor
  · exact fun h v a t b e => h.2 t ⟨v,a,b⟩ e
  · obtain ⟨t,⟨v,a,b⟩,e⟩ := base.1
    exact fun h => ⟨⟨t,⟨v,inc v a,b⟩,e⟩,fun u ⟨z,c,d⟩ r => h z c u d r⟩

/-- 在保留原见证的任意扩张中分类不变，等价于每个可能出现的同职
实例都有该类别。量词只及能出现的表达式，不及任意设想的词型。 -/
theorem stable (A : W → W → Prop) (actual : W → T → Prop) (w : W)
    (role : T → R) (s : T) (cat : T → Prop)
    (base : distributed (virtualAt A actual w) role s cat) :
    (∀ B : W → W → Prop, (∀ v, A w v → B w v) →
        distributed (virtualAt B actual w) role s cat) ↔
    ∀ t, (∃ v, actual v t) → role t = role s → cat t := by
  constructor
  · exact fun h t ⟨v,a⟩ e => (h (fun _ _ => True) (fun _ _ => trivial)).2 t ⟨v,trivial,a⟩ e
  · exact fun h B inc => (extend A B actual w role s cat inc base).mpr
      (fun v _ t a e => h t ⟨v,a⟩ e)

/-- 两种词分处两段有语言的历史。只测粗略的作用会误收第二种词。
给作用记录补上可观测差异可以恢复分类，差异本身仍须由语言分析给出。 -/
theorem widening :
    ∃ (actual : Option Bool → Bool → Prop) (A B : Option Bool → Option Bool → Prop),
      (∀ t, ¬actual none t) ∧ (∀ v, A none v → B none v) ∧
      distributed (virtualAt A actual none) (fun _ => ()) true (fun t => t = true) ∧
      ¬distributed (virtualAt B actual none) (fun _ => ()) true (fun t => t = true) ∧
      distributed (virtualAt B actual none) id true (fun t => t = true) := by
  refine ⟨fun v t => v = some t,fun _ v => v = some true,fun _ _ => True,
    fun _ h => Option.noConfusion h,fun _ _ => trivial,?_,?_,?_⟩
  · exact ⟨⟨true,⟨some true,rfl,rfl⟩,rfl⟩,fun _ ⟨_,e,d⟩ _ => Option.some.inj (d.symm.trans e)⟩
  · exact fun h => Bool.false_ne_true (h.2 false ⟨some false,trivial,rfl⟩ rfl)
  · exact ⟨⟨true,⟨some true,trivial,rfl⟩,rfl⟩,fun _ _ e => e⟩

/-- 对任何狭义域，冲突来自把某个虚拟见证搬回本地且要求本地实例化。
单凭跨历史可用性并没有这条存在承诺。 -/
theorem localDemand (A : W → W → Prop) (actual : W → T → Prop) (w : W)
    (empty : ∀ t, ¬actual w t) (role : T → R) (s : T) (cat localType : T → Prop)
    (base : distributed (virtualAt A actual w) role s cat)
    (realised : ∀ t, localType t → actual w t) :
    ¬ (∀ t, virtualAt A actual w t → role t = role s → localType t) := by
  obtain ⟨t,a,e⟩ := base.1
  exact fun h => empty t (realised t (h t a e))

end PhilosophyLean.Brandom.Nominalism.Histories

namespace PhilosophyLean.Brandom.Nominalism

open Modal

variable {W T R I O N : Type}

/-- pp. 150, 244, 264. A syntactic diagnostic need not be part of the
definition of role. If category membership consists in passing every
required diagnostic, a predictable pattern of tests is sufficient. -/
theorem categoryFromUses (role : T → R) (fits : T → I → Prop) (required : I → Prop)
    (law : ∃ table : R → I → Prop, ∀ t i, fits t i ↔ table (role t) i) :
    Sortals.respects role (fun t => ∀ i, required i → fits t i) := by
  have h := (Updating.contentCriterion role fits).mp law
  exact fun x y e ok i k => (h x y e i).mp (ok i k)

/-- pp. 244, 269. State the exact local requirements without first
assuming that all terms of like role must have the same grammatical status.
The witness need not be a token in the silent history. -/
theorem localVirtual (access : W → W → Prop) (actual : W → T → Prop)
    (w : W) (role : T → R) (s : T) (cat : T → Prop) :
    distributed (virtualAt access actual w) role s cat ↔
    (∃ v t, access w v ∧ actual v t ∧ role t = role s) ∧
    (∀ v t, access w v → actual v t → role t = role s → cat t) := by
  constructor
  · rintro ⟨⟨t,⟨v,a,b⟩,e⟩,k⟩
    exact ⟨⟨v,t,a,b,e⟩,fun i x j y z => k x ⟨i,j,y⟩ z⟩
  · rintro ⟨⟨v,t,a,b,e⟩,k⟩
    refine ⟨⟨t,⟨v,a,b⟩,e⟩,?_⟩
    rintro x ⟨i,j,y⟩ z
    exact k i x j y z

/-- Given one successful reading, expanding the accessible histories
preserves the verdict precisely if the new histories add no failure
among terms of that role. -/
theorem extensionTest (a b : W → W → Prop) (actual : W → T → Prop) (w : W)
    (role : T → R) (s : T) (cat : T → Prop)
    (inc : ∀ v, a w v → b w v)
    (old : distributed (virtualAt a actual w) role s cat) :
    distributed (virtualAt b actual w) role s cat ↔
      ∀ v t, b w v → ¬a w v → actual v t → role t = role s → cat t := by
  obtain ⟨⟨v,t,ok,useV,e⟩,past⟩ := (localVirtual a actual w role s cat).mp old
  rw [localVirtual]
  constructor
  · exact fun k i x f _ => k.2 i x f
  · refine fun k => ⟨⟨v,t,inc _ ok,useV,e⟩,?_⟩
    intro i x f
    by_cases h : a w i
    · exact past i x h
    · exact k i x f h

/-- A silent history (none), one good language, and a second reachable
language matching a coarse role but failing the grammatical diagnostic.
A law can still hold at every time of every history. -/
theorem twoExtensions :
    ∃ (users : Option Bool → Unit → Prop) (actual : Option Bool → Bool → Prop)
      (a b : Option Bool → Option Bool → Prop) (law : Option Bool → Unit → Prop),
      neverUsers users none ∧ (∀ v t, actual v t → users v ()) ∧
      constantInTime law ∧ (∀ w i, law w i) ∧
      (∀ v, a none v → b none v) ∧
      distributed (virtualAt a actual none) (fun _ => ()) true (fun t => t = true) ∧
      ¬distributed (virtualAt b actual none) (fun _ => ()) true (fun t => t = true) ∧
      distributed (virtualAt b actual none) id true (fun t => t = true) := by
  let actual := fun (v : Option Bool) (t : Bool) => v = some t
  let a := fun (_ v : Option Bool) => v = some true
  let b := fun (_ _ : Option Bool) => True
  refine ⟨fun w _ => w ≠ none,actual,a,b,fun _ _ => True,fun _ h => h rfl,
    ?_,fun _ _ _ => Iff.rfl,fun _ _ => trivial,fun _ _ => trivial,?_,?_,?_⟩
  · rintro _ _ rfl h
    cases h
  · refine ⟨⟨true,⟨some true,rfl,rfl⟩,rfl⟩,?_⟩
    rintro t ⟨v,e,f⟩ _
    exact Option.some.inj (Eq.trans (Eq.symm f) e)
  · exact fun h => Bool.false_ne_true (h.2 false ⟨some false,trivial,rfl⟩ rfl)
  · exact ⟨⟨true,⟨some true,trivial,rfl⟩,rfl⟩,fun _ _ h => h⟩

/-- Combine the chapter 5 silent-history test and chapter 7 virtual
classification. No assumption correlating a law and a language is needed
for the two requirements to be tested separately. -/
theorem silentTests (users : W → I → Prop) (law : W → I → Prop)
    (fixed : constantInTime law) (i : I) (actual : W → T → Prop)
    (used : ∀ w t, actual w t → ∃ j, users w j) (a : W → W → Prop)
    (role : T → R) (s : T) (cat : T → Prop) (base : cat s)
    (fine : Sortals.respects role cat) :
    (∀ w, neverUsers users w →
       (∀ j, law w j) ∧ distributed (virtualAt a actual w) role s cat) ↔
    (∀ w, neverUsers users w → law w i) ∧
    (∀ w, neverUsers users w →
      ∃ v, a w v ∧ (∃ j, users v j) ∧ ∃ t, actual v t ∧ role t = role s) := by
  rw [← oneAnchor law users fixed i,
      ← (virtualLanguages users actual used a role s cat base fine).2]
  exact ⟨fun h => ⟨fun w k => (h w k).1,fun w k => (h w k).2⟩,
    fun h w k => ⟨h.1 w k,h.2 w k⟩⟩

/-- Transferring nonempty classifications into narrow existence, for
every role, needs only a representative of each accessible role. Test the
necessity with a predicate true of every expression. -/
theorem narrowTransfer (possible narrow : T → Prop) (role : T → R) :
    (∀ s p, distributed possible role s p → ∃ t, narrow t ∧ sameRole role s t) ↔
    ∀ u, possible u → ∃ t, narrow t ∧ role t = role u := by
  constructor
  · exact fun h u hu => h u (fun _ => True) ⟨⟨u,hu,rfl⟩,fun _ _ _ => trivial⟩
  · rintro h _ _ ⟨⟨u,hu,e⟩,_⟩
    obtain ⟨t,ht,k⟩ := h u hu
    exact ⟨t,ht,k.trans e⟩

/-- pp. 267–271. If genuine names cannot be transcategorial gerunds
and every real event is nameable, each event has a possible non-gerund
name. Failure of all such alternatives forces a local exception. -/
theorem eventDilemma (real : O → Prop) (genuine gerund : N → Prop)
    (ref : W → N → O → Prop) (cover : reism real genuine ref)
    {x : O} (event : real x) :
    (∃ w n, genuine n ∧ ref w n x ∧ ¬gerund n) ∨
    (∃ w n, genuine n ∧ ref w n x ∧ gerund n) := by
  obtain ⟨w,n,g,r⟩ := cover x event
  by_cases k : gerund n
  · exact .inr ⟨w,n,g,r,k⟩
  · exact .inl ⟨w,n,g,r,k⟩

end PhilosophyLean.Brandom.Nominalism
