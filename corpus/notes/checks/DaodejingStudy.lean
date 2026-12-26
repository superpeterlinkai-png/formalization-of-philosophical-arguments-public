namespace Recheck.DaodejingStudy

/- 第十一章的毂、器、室。选定一项用途 k 后，可以要求这项用途所需的
空处逐一开放。要求因用途而异，实例特意另给两个位置。 -/
variable {K S : Type}

def roomFor (need : K → S → Prop) (free : S → Prop) (k : K) :=
    ∀ s, need k s → free s

/-- 在所有填法中，只要甲所需各处空着就一定留足乙所需的空处，
当且仅当乙所需的每一处也是甲所需的。 -/
theorem twoUses (need : K → S → Prop) (a b : K) :
    (∀ free, roomFor need free a → roomFor need free b) ↔
    (∀ s, need b s → need a s) := by
  constructor
  · intro h
    exact h (need a) (fun _ t => t)
  · intro h _ opens s t
    exact opens s (h s t)

theorem otherOpening :
    ∃ (need : Unit → Bool → Prop) (free : Bool → Prop),
        (∃ s, free s) ∧ (∃ s, need () s) ∧ ¬ roomFor need free () := by
  exact ⟨fun _ s => s = true,fun s => s = false,⟨false,rfl⟩,⟨true,rfl⟩,
    fun h => Bool.noConfusion (h true rfl)⟩

/- 第一章注的「始與母」「所施不可同也」与二十五章的名、字。
「初」与「养」 仅指两处不同的施用。追溯所出与在某处如何称谓各有一项。 -/
inductive Office where
  | outset | nurture
open Office
variable {X N : Type}

/-- 同一所出，异其所施。若两称有别，就不能只按所出者决定称谓。 -/
theorem differentApplications (fromWhat : Office → X) (called : Office → N)
    (oneSource : fromWhat outset = fromWhat nurture)
    (twoNames : called outset ≠ called nurture) :
    ¬ ∃ which : X → N, ∀ j, called j = which (fromWhat j) := by
  rintro ⟨which,h⟩
  exact twoNames ((h outset).trans ((congrArg which oneSource).trans (h nurture).symm))

/-- 以用处和所出合看，能留下两称。
称谓在这个构造中只用了两种施用的区别。 -/
theorem nameAtWork (fromWhat : Office → X) (called : Office → N) :
    ∃ f : X → Office → N, ∀ j, called j = f (fromWhat j) j :=
  ⟨fun _ j => called j,fun _ => rfl⟩

/-- 名若能定形，须有形可定。「字之曰道」只据有可称之处。
在混成者无形而仍可字的前提下，两种用法不能逐项通用。 -/
theorem titleAndForm (shaped : X → Prop) (names styles : X → N → Prop)
    (d : X) (tao : N) (name : ∀ x n, names x n → shaped x)
    (unfigured : ¬ shaped d) (spoken : styles d tao) :
    (¬ ∃ n, names d n) ∧ (∃ n, styles d n) ∧
    ¬ (∀ x, (∃ n, styles x n) → ∃ n, names x n) := by
  have hn : ¬ ∃ n, names d n := by
    rintro ⟨n,h⟩
    exact unfigured (name d n h)
  exact ⟨hn,⟨tao,spoken⟩,fun all => hn (all d ⟨tao,spoken⟩)⟩

/- 第五十一章。「生、畜、形、成」按同一物的先后来写。
「推而极之」另以同一物、循其所由而追溯的关系来记。 -/
inductive Work where
  | begin | nourish | shape | finish
open Work

inductive ByWay (via : X → Work → Work → Prop) (x : X) (a : Work) : Work → Prop where
  | stay : ByWay via x a a
  | extend {b c} : ByWay via x a b → via x b c → ByWay via x a c

theorem traceBack (via : X → Work → Work → Prop) (x : X)
    (endForm : via x finish shape) (formed : via x shape nourish)
    (raised : via x nourish begin) :
    ByWay via x finish begin :=
  .extend (.extend (.extend .stay endForm) formed) raised

def orderOf (t : X → Work → Nat) :=
  ∀ x, t x begin < t x nourish ∧ t x nourish < t x shape ∧ t x shape < t x finish

theorem precedenceAlone :
    ∃ (t : Unit → Work → Nat) (via : Unit → Work → Work → Prop),
      orderOf t ∧ ¬ ByWay via () finish begin := by
  let times : Unit → Work → Nat := fun _ a =>
    match a with
    | begin => 0 | nourish => 1 | shape => 2 | finish => 3
  refine ⟨times,fun _ _ _ => False,fun _ => by simp [times],?_⟩
  intro h
  cases h with
  | extend _ impossible => exact impossible

/-- 同一物的次序对齐，并不强求所有物都出生后才有某物长成。 -/
theorem separateRhythms :
    ∃ t : Bool → Work → Nat, orderOf t ∧ t false finish < t true begin := by
  let t : Bool → Work → Nat := fun x a =>
    (if x then 4 else 0) + match a with
    | begin => 0 | nourish => 1 | shape => 2 | finish => 3
  refine ⟨t,?_,by simp [t]⟩
  intro x
  cases x <;> simp [t]

/- 三、二十七、四十九章王注。按各人所能分给相应的事。
「能」与「任」在此分列，嘉显声名是第三项。 -/
variable {P A : Type}

def givenWork (doable : P → A → Prop) (assignment : P → A) :=
  ∀ p, doable p (assignment p)

/-- 若能按人分别取事，「每人各有所能」恰是可逐人任其所能的条件。
反向用到选择。未规定一件事只能交一人，亦未规定每种役事须有人做。 -/
theorem employEach (doable : P → A → Prop) :
    (∃ assignment, givenWork doable assignment) ↔ (∀ p, ∃ a, doable p a) := by
  constructor
  · rintro ⟨g,h⟩ p
    exact ⟨g p,h p⟩
  · intro h
    exact ⟨fun p => Classical.choose (h p),fun p => Classical.choose_spec (h p)⟩

def allows (doable : P → A → Prop) (permitted : A → Prop) :=
  ∃ g, givenWork doable g ∧ ∀ p, permitted (g p)

/-- 若再限可任之事，逐人须在所能与所许相交的范围内有事可任。 -/
theorem restrictingWork (doable : P → A → Prop) (permitted : A → Prop) :
    allows doable permitted ↔ (∀ p, ∃ a, doable p a ∧ permitted a) := by
  constructor
  · rintro ⟨g,h,t⟩ p
    exact ⟨g p,h p,t p⟩
  · intro h
    obtain ⟨g,t⟩ := (employEach (fun p a => doable p a ∧ permitted a)).mpr h
    exact ⟨g,fun p => (t p).1,fun p => (t p).2⟩

/-- 使所有人只能做同一种事，恰好要求那件事人人都能做。 -/
theorem singleWork (doable : P → A → Prop) (a : A) :
    allows doable (fun b => b = a) ↔ ∀ p, doable p a := by
  rw [restrictingWork]
  simp

/-- 二人各有所长，可分任，若强求同一则不能尽用。 -/
theorem ownAbility :
    ∃ doable : Bool → Bool → Prop, (∃ g, givenWork doable g) ∧
      ¬ ∃ a, allows doable (fun b => b = a) := by
  let d : Bool → Bool → Prop := fun p a => a = p
  refine ⟨d,⟨fun p => p,fun _ => rfl⟩,?_⟩
  rintro ⟨a,h⟩
  have f := (singleWork d a).mp h false
  have t := (singleWork d a).mp h true
  exact Bool.false_ne_true (f.symm.trans t)

/-- 所任与荣誉各有记号。可以任用所能，给任者谓词取真，给显名谓词留空。 -/
theorem withoutFame :
    ∃ (able hired : Bool → Bool → Prop) (honored : Bool → Prop),
      (∀ p a, hired p a → able p a) ∧ (∀ p, ∃ a, hired p a) ∧ (∀ p, ¬ honored p) :=
  ⟨Eq,Eq,fun _ => False,fun _ _ h => h,fun p => ⟨p,rfl⟩,fun _ h => h⟩

/- 六十五章，防法与应对。只就每次已知的一术找相应的避法。
这里只记已知其术之后的关系。 -/
variable {D R : Type}
def evadable (recognized : D → Prop) (escapes : D → R → Prop) :=
  ∀ d, recognized d → ∃ r, escapes d r

theorem eachDevice :
    ∃ (known : Bool → Prop) (escapes : Bool → Bool → Prop),
        (∀ d, known d) ∧ evadable known escapes ∧
        ¬ ∃ r, ∀ d, known d → escapes d r := by
  refine ⟨fun _ => True,Eq,fun _ => trivial,fun d _ => ⟨d,rfl⟩,?_⟩
  rintro ⟨r,h⟩
  exact Bool.false_ne_true ((h false trivial).trans (h true trivial).symm)

inductive Answers (escapes : D → R → Prop) : List D → List R → Prop where
  | nil : Answers escapes [] []
  | cons {d r ds rs} : escapes d r → Answers escapes ds rs → Answers escapes (d::ds) (r::rs)

/-- 在任意一张已知防法清单内，依每次给定的防法逐项取相应的避法。 -/
theorem oneByOne (known : D → Prop) (escapes : D → R → Prop) (step : evadable known escapes)
    (ds : List D) (hs : ∀ d, d ∈ ds → known d) :
    ∃ rs : List R, Answers escapes ds rs := by
  induction ds with
  | nil => exact ⟨[],.nil⟩
  | cons d rest ih =>
    obtain ⟨r,h⟩ := step d (hs d (.head _))
    obtain ⟨others,ok⟩ := ih fun a e => hs a (.tail _ e)
    exact ⟨r::others,.cons h ok⟩

/- 第六十一章。大国 b、小国 s。「下」是有方向的行事，
「取」一处释为小国附之，另一处释为大国纳之。 -/
variable {Country : Type}

def accepts (join takeIn : Country → Country → Prop) (b s : Country) :=
  join s b ∧ takeIn b s

/-- 在所有只受两条条件约束的归附、接纳记录中，两个结果必兼得，
恰好要求双方在相应方向都处下。选择最少的归附和接纳记录可以反推。 -/
theorem bothDirections (low : Country → Country → Prop) (b s : Country) :
    (∀ join takeIn : Country → Country → Prop,
      (low b s → join s b) →
      (low s b → takeIn b s) → accepts join takeIn b s) ↔
      low b s ∧ low s b := by
  constructor
  · intro h
    exact h (fun y x => low x y) (fun x y => low y x)
      (fun p => p) (fun p => p)
  · intro h _ _ left right
    exact ⟨left h.1,right h.2⟩

/-- 已在双方均下的读法里，若把下理解为名次严格较小，会使前提无从同真。 -/
theorem noLowerRank (b s : Country) (rank : Country → Nat) :
    ¬ (rank b < rank s ∧ rank s < rank b) :=
  fun h => Nat.lt_asymm h.1 h.2

/-- 即使两项结果都已出现，也不能只从结果倒推当时所行。 -/
theorem recordedResults :
    ∃ low join takeIn : Bool → Bool → Prop,
      (low true false → join false true) ∧
      (low false true → takeIn true false) ∧
      accepts join takeIn true false ∧ ¬ low true false ∧ ¬ low false true :=
  ⟨fun _ _ => False,fun _ _ => True,fun _ _ => True,fun _ => trivial,fun _ => trivial,
    ⟨trivial,trivial⟩,id,id⟩

/-- 王注说小国修下自全。即使每个小国各有一处获纳，仍可能分属不同大国。 -/
theorem differentHosts :
    ∃ a : Bool → Bool → Prop, (∀ s, ∃ b, a b s) ∧ ¬ ∃ b, ∀ s, a b s := by
  refine ⟨Eq,fun s => ⟨s,rfl⟩,?_⟩
  rintro ⟨b,h⟩
  exact Bool.false_ne_true ((h false).symm.trans (h true))

/-- 分开大国和小国的论域。某大国向所有这些小国处下，
每个小国也都向它处下，则这一国与各小国都得到所列两项结果。 -/
theorem manyNeighbors {B Small : Type} (down : B → Small → Prop) (defer : Small → B → Prop)
    (join : Small → B → Prop) (takeIn : B → Small → Prop)
    (flows : ∀ b s, down b s → join s b) (openDoor : ∀ b s, defer s b → takeIn b s)
    (b : B) (h : ∀ s, down b s) (g : ∀ s, defer s b) :
    ∀ s, join s b ∧ takeIn b s :=
  fun s => ⟨flows b s (h s),openDoor b s (g s)⟩

/- 六十三、七十九章。一处说如何报怨，一处说大怨既成、和之而仍有余怨。
按一次事情记人和时机。对怨之大小所作的处置，和事后伤处能否恢复，需分项记录。 -/
variable {Case Person : Type}

/-- 即使某一处置合乎所列的德，同时仍可有人怀有余怨。以这一个事件为见证。 -/
theorem remainingHurt (large settled proper : Case → Prop) (hurt repair : Case → Person → Prop)
    (left : Case → Person → Prop)
    (harm : ∀ c, large c → settled c → ∃ p, hurt c p ∧ ¬ repair c p)
    (still : ∀ c p, hurt c p → ¬ repair c p → left c p)
    (occasion : ∃ c, large c ∧ settled c ∧ proper c) :
    (∃ c p, proper c ∧ settled c ∧ left c p) ∧
    ¬ (∀ c, proper c → settled c → ∀ p, ¬ left c p) := by
  obtain ⟨c,h,s,g⟩ := occasion
  obtain ⟨p,w,r⟩ := harm c h s
  have l := still c p w r
  exact ⟨⟨c,p,g,s,l⟩,fun no => no c g s p l⟩

/-- 「左契，防怨之所由生也」。逐件记下会激起这类怨的缘由。
按此读法，持契的作用要在每一缘由遇到时都能防得住。 -/
theorem keepTally {Origin : Type} (care : Case → Prop) (source checked : Case → Origin → Prop)
    (large : Case → Prop)
    (arose : ∀ c, large c → ∃ o, source c o ∧ ¬ checked c o)
    (forethought : ∀ c, care c → ∀ o, source c o → checked c o) :
    ∀ c, care c → ¬ large c := by
  intro c h e
  obtain ⟨o,f,g⟩ := arose c e
  exact g (forethought c h o f)

/- 六十三章注文。小怨「不足以報」取作不报，大怨处分依「天下之所欲誅」。
逐案给出合众同欲的处分。未列入大小的，规则不作要求。 -/
variable {Measure : Type}
def answer (small great : Case → Prop) (common : Case → Measure → Prop)
    (reply : Case → Option Measure) (c : Case) :=
  (small c → reply c = none) ∧
  (great c → ∃ m, reply c = some m ∧ common c m)

/-- 逐事可取这样的答复，当且仅当两类不重合且每件大怨有相应的处分可取。
选择只用于把各件大怨上的处分收进一份答复。 -/
theorem sizeAndResponse (small great : Case → Prop) (common : Case → Measure → Prop) :
    (∃ reply, ∀ c, answer small great common reply c) ↔
    (∀ c, ¬ (small c ∧ great c)) ∧ (∀ c, great c → ∃ m, common c m) := by
  let _ : DecidablePred great := fun _ => Classical.propDecidable _
  constructor
  · rintro ⟨r,h⟩
    constructor
    · rintro c ⟨s,g⟩
      obtain ⟨m,u,_⟩ := (h c).2 g
      exact Option.noConfusion (((h c).1 s).symm.trans u)
    · intro c g
      obtain ⟨m,_,t⟩ := (h c).2 g
      exact ⟨m,t⟩
  · rintro ⟨h,t⟩
    refine ⟨fun c => if g : great c then some (Classical.choose (t c g)) else none,?_⟩
    intro c
    constructor
    · intro s
      exact dif_neg (fun g => h c ⟨s,g⟩)
    · intro g
      exact ⟨_,dif_pos g,Classical.choose_spec (t c g)⟩

/- 六十四章注「不可以無之故而不持，不可以微之故而弗散也」。
以一场事情的时段为下标，安时须持，微时须散。
以下是对这种贯穿始终的照料作条件化的检验。 -/
def watch (calm slight hold disperse : Nat → Prop) (n : Nat) :=
  (calm n → hold n) ∧ (slight n → disperse n)

def throughout (care : Nat → Prop) (n : Nat) := ∀ j, j ≤ n → care j

/-- 整段都尽到照料，恰是各项都在其相应时机做到。 -/
theorem attention (calm slight hold disperse : Nat → Prop) (n : Nat) :
    throughout (watch calm slight hold disperse) n ↔
      (∀ j, j ≤ n → calm j → hold j) ∧ (∀ j, j ≤ n → slight j → disperse j) := by
  constructor
  · intro h
    exact ⟨fun j hj => (h j hj).1,fun j hj => (h j hj).2⟩
  · intro h j hj
    exact ⟨h.1 j hj,h.2 j hj⟩

/-- 始时做到了，且一直做到将成之前，末段仍可能有微而未散。 -/
theorem nearTheEnd (n : Nat) :
    ∃ calm slight hold disperse : Nat → Prop,
      throughout (watch calm slight hold disperse) n ∧
      calm 0 ∧ slight (n+1) ∧ ¬ disperse (n+1) ∧
      ¬ throughout (watch calm slight hold disperse) (n+1) := by
  let d := fun j => j ≤ n
  have miss : ¬ d (n+1) := Nat.not_succ_le_self _
  exact ⟨fun _ => True,fun _ => True,fun _ => True,d,
    fun _ e => ⟨id,fun _ => e⟩,trivial,trivial,miss,
    fun h => miss ((h _ (Nat.le_refl _)).2 trivial)⟩

/- 七十一章。按所知的宾语分别展开「知不知」和「不知知之不足任」。
对于某一判断，设 can 记就当前所见仍容许的情形。以下用逐一成立解释知。
此为解释工具。经、注各自的短语见正文。 -/
namespace ObjectsOfKnowing

variable {W : Type}

def knows (can : W → W → Prop) (p : W → Prop) (w : W) :=
  ∀ v, can w v → p v

def knowsGap (can : W → W → Prop) (p : W → Prop) :=
  knows can (fun v => ¬ knows can p v)

/-- 经句的一个读法。若当前情形本身也在所容许的情形中，
自知不知的项目在此处确未得知。 -/
theorem gap (can : W → W → Prop) (p : W → Prop) (w : W)
    (present : can w w) (aware : knowsGap can p w) :
    ¬ knows can p w :=
  aware w present

/-- 自知不知一事，容许该事本身成真，亦容许不成真。
同一个例子中，两处对自己知情程度的判断都准确。 -/
theorem twoCircumstances :
    ∃ (can : Bool → Bool → Prop) (p : Bool → Prop),
      (∀ w, can w w) ∧ (∀ w, knowsGap can p w) ∧
      p true ∧ ¬ p false ∧ ¬ knows can (fun v => ¬ p v) false := by
  refine ⟨fun _ _ => True,fun w => w = true,fun _ => trivial,
    fun _ _ _ h => Bool.false_ne_true (h false trivial),rfl,Bool.false_ne_true,?_⟩
  exact fun h => h true trivial rfl

/-- 给定把自己算作知道的条件。要从识得所缺推出无此病，
还须这些地方的自许与识得所缺不相重合。 -/
theorem firstReading (can : W → W → Prop) (p claims : W → Prop)
    (present : ∀ w, can w w) :
    (∀ w, knowsGap can p w → ¬ (¬ knows can p w ∧ claims w)) ↔
    (∀ w, knowsGap can p w → ¬ claims w) := by
  constructor
  · exact fun h w a c => h w a ⟨gap can p w (present w) a,c⟩
  · exact fun h w a m => h w a m.2

/-- 记 q 为「知不足任」。王注中「不知知之不足任則病也」
给出一向条件。若无病，就不能说不知 q。 -/
theorem wangNote (can : W → W → Prop) (q ill : W → Prop)
    (risk : ∀ w, ¬ knows can q w → ill w)
    (w : W) (free : ¬ ill w) :
    knows can q w :=
  Classical.byContradiction (fun h => free (risk w h))

/-- 固定一事 p，固定自知不知 p。再问能否知 q，要看容许的各情形
对 q 如何。实际的 q 在这里也固定为真。 -/
theorem twoObjects :
    ∃ (can : Bool → Bool → Prop) (p q₁ q₂ : Bool → Prop),
      (∀ w, can w w) ∧ knowsGap can p true ∧ q₁ true ∧ q₂ true ∧
      knows can q₁ true ∧ ¬ knows can q₂ true :=
  ⟨fun _ _ => True, fun _ => False, fun _ => True, fun v => v = true,
    fun _ => trivial, fun v _ h => h v trivial, trivial, rfl,
    fun _ _ => trivial, fun h => Bool.false_ne_true (h false trivial)⟩

end ObjectsOfKnowing
end Recheck.DaodejingStudy
