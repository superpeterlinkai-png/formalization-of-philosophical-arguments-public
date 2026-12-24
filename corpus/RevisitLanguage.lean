import PhilosophyLean

/-!
# 方向、描述、图示与知识领域

各节的输入来自相关段落或注明的解释条件。沿用基础库四个文件的类型。
原文和新增例子的区别见 LANGUAGE.md。
-/
set_option autoImplicit false
namespace PhilosophyLean.RevisitLanguage

section Directions
open Frege.Book.Context

/-- 弗雷格《算术基础》§§65–67。若 q 还能作为 b 的方向给出，原判准就可以用到
含 q 的等式。关键是两种解释能用同一条已知的直线 b 指出 q。 -/
theorem knownDirection {Line Obj : Type} {parallel : Line → Line → Prop}
    {d e : Line → Obj} (left : presents parallel d) (right : presents parallel e)
    (a b : Line) (q : Obj) (givenD : d b = q) (givenE : e b = q) :
    (d a = q ↔ parallel a b) ∧ (e a = q ↔ parallel a b) := by
  exact ⟨givenD ▸ (left a b).symm, givenE ▸ (right a b).symm⟩

/-- §66 的追加检验。两个解释连哪些对象是方向都同意，仍可能给同一个名字
配上不同的直线。两条线各代表一种方向。换位只用来检验缺少哪一项资料。 -/
theorem directionWithoutIdentification :
    let d : Bool → Bool := id
    let e : Bool → Bool := Bool.not
    let name : Unit → Bool := fun _ => false
    presents Eq d ∧ presents Eq e ∧
    (∀ q, (∃ b, d b = q) ↔ ∃ b, e b = q) ∧
    (∀ p, internal p → (truth d name p ↔ truth e name p)) ∧
    truth d name (.eq (.inl false) (.inr ())) ∧
    ¬ truth e name (.eq (.inl false) (.inr ())) := by
  intro d e name
  have l : presents Eq d := fun _ _ => Iff.rfl
  have r : presents Eq e := by intro x y; cases x <;> cases y <;> decide
  exact ⟨l, r, fun q => ⟨fun _ => ⟨!q, Bool.not_not q⟩, fun _ => ⟨q,rfl⟩⟩,
    internalAgreement l r name, rfl, fun h => Bool.noConfusion h⟩

end Directions

section Correspondence
open Frege Frege.Book.Correspondence

/-- §§71–73。给定的关系即使在两个概念之内构成一一对应，在外面仍可有分叉。
§72 的存在量词容许改取另一个关系。这里同时展示两种关系。 -/
theorem restrictOneRelation :
    let F := fun x : Bool => x = false
    let R := fun _ _ : Bool => True
    covers F F R ∧
    (∃ m : Matching (Subtype F) (Subtype F), ∀ x y, m.relates x y ↔ R x.val y.val) ∧
    ¬ uniqueBoth R ∧ (∃ S, covers F F S ∧ uniqueBoth S) := by
  intro F R
  have same (x y : Subtype F) : x = y := Subtype.eq (x.property.trans y.property.symm)
  let m : Matching (Subtype F) (Subtype F) :=
    ⟨fun _ _ => True, fun x => ⟨x,trivial⟩, fun x => ⟨x,trivial⟩,
      fun _ _ => same _ _, fun _ _ => same _ _⟩
  exact ⟨⟨fun x hx => ⟨x,hx,trivial⟩,fun y hy => ⟨y,hy,trivial⟩⟩,
    ⟨m,fun _ _ => Iff.rfl⟩,fun h => Bool.false_ne_true (h.1 false false true trivial trivial),
    (unrestricted F F).mp ⟨m⟩⟩

end Correspondence

section Progressions
open Russell.Book

/-- 罗素《数学哲学导论》I，页 6–8。100 在两个进列中都是数，也都可以取后继。
再问日常计数时，即使都取第一项的后继为“一”，它们给这个位置的值仍不同。 -/
theorem commonNumber :
    let shifted := progression 100 1 (by decide)
    let evens := progression 0 2 (by decide)
    shifted.numbers 100 ∧ evens.numbers 100 ∧
    shifted.succ 100 ≠ evens.succ 100 ∧
    shifted.succ shifted.first ≠ evens.succ evens.first :=
  ⟨⟨0,rfl⟩,⟨50,rfl⟩,by decide,by decide⟩

end Progressions

section Descriptions
open Russell Russell.Book
variable {Person : Type}

/-- XVI，页 176。任取两项都不够。依次省去存在、至多一人、凡作者皆为苏格兰人。
这里的 Bool 只提供构造反例所需的两个人。 -/
theorem eachClauseMatters :
    (∃ F G : Bool → Prop, (∀ x y, F x → F y → x = y) ∧ (∀ x, F x → G x) ∧
      ¬ descriptionHolds F G) ∧
    (∃ F G : Bool → Prop, (∃ x, F x) ∧ (∀ x, F x → G x) ∧ ¬ descriptionHolds F G) ∧
    (∃ F G : Bool → Prop, (∃ x, F x) ∧ (∀ x y, F x → F y → x = y) ∧
      ¬ descriptionHolds F G) := by
  refine ⟨⟨fun _ => False, fun _ => True, fun _ _ h => False.elim h,
    fun _ _ => trivial, emptyDescription (fun _ h => h) _⟩,
    ⟨fun _ => True, fun _ => True, ⟨true,trivial⟩, fun _ _ => trivial, ?_⟩,
    ⟨fun x => x = true, fun _ => False, ⟨true,rfl⟩,
      fun _ _ a b => a.trans b.symm, fun ⟨_,_,h⟩ => h⟩⟩
  intro h
  exact Bool.false_ne_true (((threeClausesIffDescription _ _).mpr h).2.1 false true trivial trivial)

/-- XVI，页 177 的侦探积累线索。每个尚未排除的案情里都有唯一作案者。
若有两种案情的作案者不同，已知线索可以排除第三人，同时仍不足以指出是谁。
“知道”在此限于所有尚可考虑的案情都成立。 -/
theorem informativeClue {Story : Type} (culprit : Story → Person)
    (clue : Person → Prop) (known : ∀ w, clue (culprit w))
    (u v : Story) (different : culprit u ≠ culprit v) (other : Person) (no : ¬ clue other) :
    (∀ w, descriptionHolds (fun x => x = culprit w) clue) ∧
    (∀ w, other ≠ culprit w) ∧ ¬ ∃ person, ∀ w, person = culprit w := by
  refine ⟨fun w => ⟨culprit w,fun _ => Iff.rfl,known w⟩,
    fun w eq => no (eq.symm ▸ known w), ?_⟩
  rintro ⟨_,all⟩
  exact different ((all u).symm.trans (all v))

/-- XVI，页 178。若希望对所有谓词都能交换否定的辖域，取一个无实例的
谓词就能读出所需条件。这样也涵盖有多个满足者的描述。 -/
theorem scopeForEveryPredicate (F : Person → Prop) :
    (∀ P : Person → Prop, (¬ descriptionHolds F P) ↔ descriptionHolds F (fun x => ¬ P x)) ↔
      ∃ a, ∀ x, F x ↔ x = a := by
  refine ⟨fun h => ?_,fun unique => scopeAtUnique unique⟩
  obtain ⟨a,ha,_⟩ := (h (fun _ => False)).mp (fun ⟨_,_,f⟩ => f)
  exact ⟨a,ha⟩

end Descriptions

section Signs
open Wittgenstein TractatusAnalysis.Projection TractatusProjection
variable {S Groove Work Score A : Type}

/-- 《逻辑哲学论》4.013–4.0141。沿用指定的读盘、记谱规则。先从刻纹得到作品，
再按规则写出谱。两处旧定义的存在量词现在由这条具体路径满足。 -/
theorem notationFromRule (groove : S → Groove) (music : S → Work)
    (play : Groove → Option Work) (write : Work → Score)
    (rule : ∀ s, play (groove s) = some (music s)) :
    readable groove (write ∘ music) ∧ recoverable groove (write ∘ music) := by
  have h : readable groove (write ∘ music) := by
    refine ⟨fun d => (play d).map write, fun s => ?_⟩
    change Option.map write (play (groove s)) = some (write (music s))
    rw [rule s]
    rfl
  exact ⟨h,h⟩

/-- 扩展例。设刻纹另外保留了原稿记号。由刻纹可以取回原稿，
按作品重写的指定规则却仍可能改掉记号。 -/
theorem recoverableByAnotherRule (w : Work) {Mark : Type} (a b : Mark) (ne : a ≠ b) :
    let groove : Work × Mark → Work × Mark := id
    let play : Work × Mark → Work := Prod.fst
    let write := fun work : Work => (work,a)
    recoverable groove id ∧ write (play (groove (w,b))) ≠ (w,b) ∧
      play (write (play (groove (w,b)))) = w :=
  ⟨⟨some,fun _ => rfl⟩,fun eq => ne (congrArg Prod.snd eq), rfl⟩

/-- 5.11、5.13–5.1311。把两个前提改写后，逐一保留使它们同真的赋值。
因而从同一批前提能推出什么也逐一保留。 -/
theorem consequenceAfterRewriting (p q r : Formula A) :
    Consequence [.disj p q,.neg p] r ↔
    Consequence [.nor (.nor p q) (.nor p q),.nor p p] r := by
  have same (v : A → Bool) :
      CommonGround [.disj p q,.neg p] v ↔
      CommonGround [.nor (.nor p q) (.nor p q),.nor p p] v := by
    simp only [CommonGround, Ground]
    rw [nor_encodes_disjunction, nor_encodes_negation]
  exact ⟨fun h v g => h v ((same v).mpr g),fun h v g => h v ((same v).mp g)⟩

end Signs

section Questions

/-- 6.5–6.51 从怀疑追问到可说的答复。允许同一问题有多种可说的答复。
各步的可能性读法由前提给出，未要求已经选中一个真答复。 -/
theorem doubtNeedsExpression {Question Answer : Type}
    (doubt ask : Question → Prop) (answers : Question → Answer → Prop) (say : Answer → Prop)
    (canAsk : ∀ q, doubt q → ask q) (canAnswer : ∀ q, ask q → ∃ a, answers q a)
    (canSay : ∀ q a, answers q a → say a)
    (q : Question) (noExpression : ∀ a, answers q a → ¬ say a) : ¬ doubt q := by
  intro h
  obtain ⟨a,ha⟩ := canAnswer q (canAsk q h)
  exact noExpression a ha (canSay q a ha)

end Questions

section Similarity
open Aufbau

/-- 卡尔纳普《世界的逻辑构造》§§78、109–110。对不同的关系项，新定义与
先前的双向比较相合。若 Er 不对称，同一项的 Ae 要由 §110 的对角条款保证。 -/
theorem memoryAndIdentity {E : Type} (Er : Rel E)
    (asym : ∀ x y, Er x y → ¬ Er y x) (x y : Experience Er) :
    (x ≠ y → (Ae (restrictEr Er) x y ↔ Er x.val y.val ∨ Er y.val x.val)) ∧
      Ae (restrictEr Er) x x ∧ ¬ Er x.val x.val := by
  refine ⟨fun ne => ⟨fun h => ?_,fun h => h.elim Or.inl (fun e => .inr (.inl e))⟩,
    (partialSimilarity _).2 _, fun h => asym _ _ h h⟩
  exact h.elim Or.inl (fun u => .inr (u.resolve_right ne))

/-- §112 的比值只在分母非零时有意义。Quality.present 恰能排除零分母。
原来的 exactHalfSeparates 是自然数不等式，在 n = 0 处也成立。 -/
theorem occupiedQuality {E : Type} {m : Threshold} {c : Census E} {r : Rel E}
    (k : Quality m c r) : 0 < tally k.members c.rows := by
  obtain ⟨x,h⟩ := k.present
  have go (l : List E) (mem : x ∈ l) : 0 < tally k.members l := by
    induction l with
    | nil => cases mem
    | cons y ys ih =>
      rw [tally]
      split
      · omega
      · next absent =>
        rcases List.mem_cons.mp mem with rfl | hy
        · exact False.elim (absent h)
        · simpa using ih hy
  exact go _ (c.covers x)

end Similarity

namespace Apples
open Aufbau.Boundary
/- §181，页 257。把三条经验报告作为可争议的内容。在无重叠的计数约定下，
算术句对这些报告的应用是三个加两个共五个。只编码这种应用带来的抵触。 -/
inductive Claim where
  | mine | yours | total | sum
open Claim

def holds (x y z : Nat) : Claim → Prop
  | mine => x = 3
  | yours => y = 2
  | total => z = 4
  | sum => x = 3 → y = 2 → z = 5

def empirical (c : Claim) := c = mine ∨ c = yours ∨ c = total

def conflict (P : Claim → Prop) (c : Claim) :=
  ¬ ∃ x y z, (∀ p, P p → holds x y z p) ∧ holds x y z c

/-- 三条报告缺任一条，冲突就消失。证明给出每次的相容计数。 -/
theorem jointConflict (P : Claim → Prop) (onlyReports : ∀ p, P p → empirical p) :
    conflict P sum ↔ P mine ∧ P yours ∧ P total := by
  constructor
  · intro h
    have must (p : Claim) (x y z : Nat) (fit : holds x y z sum)
        (others : ∀ q, empirical q → q ≠ p → holds x y z q) : P p := by
      apply Classical.byContradiction
      intro absent
      exact h ⟨x,y,z,fun q e => others q (onlyReports q e) (fun eq => absent (eq ▸ e)),fit⟩
    refine ⟨must mine 2 2 4 (fun a => by cases a) ?_,
      must yours 3 1 4 (fun _ a => by cases a) ?_,
      must total 3 2 5 (fun _ _ => rfl) ?_⟩ <;>
      rintro _ (rfl|rfl|rfl) ne <;> first | rfl | exact False.elim (ne rfl)
  · rintro ⟨a,b,c⟩ ⟨x,y,z,h,arith⟩
    have four : z = 4 := h _ c
    have five : z = 5 := arith (h _ a) (h _ b)
    exact (by decide : (4 : Nat) ≠ 5) (four.symm.trans five)

/-- 共同承认三条报告都可以经验检验，已足以把算术句纳入争论。 -/
theorem admitByConflict : InField empirical conflict sum ∧ ¬ empirical sum := by
  refine ⟨contact ((jointConflict empirical (fun _ h => h)).mpr
    ⟨.inl rfl,.inr (.inl rfl),.inr (.inr rfl)⟩), ?_⟩
  rintro (a|b|c) <;> contradiction

end Apples
end PhilosophyLean.RevisitLanguage
