import PhilosophyLean.Assessment

/-!
# MacFarlane, Assessment Sensitivity
参看 ../Assess.md。下列检验沿用原库的两个语境、断言规范、撤回条件与分支评估。
-/

namespace Recheck.Assess

open PhilosophyLean.Assessment
open PhilosophyLean.Assessment.TruthNorms
open PhilosophyLean.Assessment.Retraction

variable {A C L T W : Type}

namespace Raisins

/- §1.2.1，书页 13。把「以为」解释为在自己未排除的每种情况中都成立。
为去掉对他人口味的附加假定，先只要求每人尚容许对方不喜欢的一种情况。 -/

def believes (live : A → W → Prop) (a : A) (p : W → Prop) :=
  ∀ w, live a w → p w

def share (live : A → W → Prop) (a b : A) (p : W → Prop) :=
  believes live a p ∧ believes live b p

theorem noSharedReport (live : A → W → Prop) (a b : A) (likes : W → A → Prop)
    (openA : ∃ w, live a w ∧ ¬likes w b)
    (openB : ∃ w, live b w ∧ ¬likes w a) :
    ¬share live a b (fun w => likes w a) ∧
    ¬share live a b (fun w => likes w b) ∧
    ¬share live a b (fun w => likes w a ∧ likes w b) := by
  obtain ⟨u, au, nbu⟩ := openA
  obtain ⟨v, bv, nav⟩ := openB
  exact ⟨fun h => nav (h.2 v bv), fun h => nbu (h.1 u au),
    fun h => nbu (h.1 u au).2⟩

/-- 对方喜欢和不喜欢两种情形都可保留。共同的实际情形取双方都喜欢。 -/
def live (a : Bool) (v : Bool → Prop) := v a

theorem openBothWays (a b : Bool) (ne : a ≠ b) :
    believes live a (fun v => v a) ∧
    ¬believes live a (fun v => v b) ∧
    ¬believes live a (fun v => ¬v b) ∧
    ∃ v, live a v ∧ live b v ∧ v a ∧ v b :=
  ⟨fun _ h => h, fun h => ne (h (fun x => a = x) rfl),
   fun h => h (fun _ => True) trivial trivial,
   fun _ => True, trivial, trivial, trivial, trivial⟩

theorem bothObservers (p : (Bool → Prop) → Prop) :
    eachBelieves p ↔ share live true false p :=
  ⟨fun h => ⟨h true,h false⟩, fun h who => by cases who; exact h.2; exact h.1⟩

end Raisins

namespace Here

/- §3.2.3，(19)，书页 62，及 §3.4，(32)，书页 69。
用在场关系限制发言语境。求值索引的时刻和世界仍可另取。 -/

structure Context (present : A → L → W → T → Prop) where
  speaker : A
  place : L
  world : W
  time : T
  atUse : present speaker place world time

variable {present : A → L → W → T → Prop}

def hereNow (u : Context present) (w : W) (_t : T) :=
  present u.speaker u.place w u.time

def actuallyNow (u : Context present) (_w : W) (_t : T) :=
  hereNow u u.world u.time

theorem useAndIndex (u : Context present) :
    (∀ t, hereNow u u.world t) ∧
    (∀ w t, actuallyNow u w t) ∧
    ((∀ w t, hereNow u w t) ↔ ∀ w, present u.speaker u.place w u.time) :=
  ⟨fun _ => u.atUse, fun _ _ => u.atUse,
    fun h w => h w u.time, fun h w _ => h w⟩

/-- 说话人只在第一个世界的时刻零在场。移索引时间不能推翻当下的在场，移世界可以。 -/
def onSite (_ : Unit) (_ : Unit) (world : Bool) (time : Nat) := world = true ∧ time = 0

def utterance : Context onSite := ⟨(),(),true,0,rfl,rfl⟩

theorem worldShift :
    (∀ t, hereNow utterance true t) ∧ ¬onSite () () true 1 ∧
    ¬hereNow utterance false 0 ∧ actuallyNow utterance false 0 :=
  ⟨fun _ => utterance.atUse, fun h => Nat.noConfusion h.2,
   fun h => Bool.noConfusion h.1, utterance.atUse⟩

end Here

namespace Occurrences

/- §4.9，书页 96。固定内涵。两次自评之间的差别，同一句离开原评估时的差别，
分别取决于选择函数在哪一对位置上改值。 -/

def value (pick : C → C → W) (p : Intension W) : Claim C :=
  trueAsUsedAndAssessed pick p

theorem acrossContexts (pick : C → C → W) :
    (∀ p q : Intension W, sameIntension p q →
      ∀ u v, value pick p u u ↔ value pick q v v) ↔
    ∀ u v, pick u u = pick v v := by
  constructor
  · intro h u v
    exact (h (· = pick v v) (· = pick v v) (fun _ => Iff.rfl) u v).mpr rfl
  · intro h p q e u v
    change p (pick u u) ↔ q (pick v v)
    rw [h u v]
    exact e _

theorem fixedUse (pick : C → C → W) :
    (∀ p : Intension W, fixedExtension (value pick p)) ↔
    ∀ u a, pick u u = pick u a := by
  constructor
  · intro h u a
    exact (h (· = pick u a) u a).mpr rfl
  · intro h p u a
    change p (pick u u) ↔ p (pick u a)
    rw [h u a]

/-- 令选取只读使用处，两个自评点分开，固定使用后各处一致。
改用是否同点来选取，全部自评一致，同一次使用仍可改值。 -/
theorem twoTests :
    let useOnly : Bool → Bool → Bool := fun u _ => u
    let coincident : Bool → Bool → Bool := fun u a => u == a
    let p : Intension Bool := (· = true)
    (value useOnly p true true ∧ ¬value useOnly p false false ∧
      ∀ q, fixedExtension (value useOnly q)) ∧
    ((∀ u, value coincident p u u) ∧ ¬value coincident p true false ∧
      varies (value coincident p)) := by
  intro useOnly coincident p
  have no : ¬value coincident p true false := Bool.false_ne_true
  exact ⟨⟨rfl, Bool.false_ne_true, fun _ _ _ => Iff.rfl⟩,
    (fun u => by cases u <;> rfl),no,⟨true,true,false,rfl,no⟩⟩

end Occurrences
namespace Norms

/- §§5.2–5.5，书页 101–111。每一动作可分别确定内容与使用处。拒斥规则只给许可，
撤回规则给原发言者的义务。下式的评估点在撤回读法下限于该发言者的处境。 -/

variable {I : Type}

def rejectionRule (p : I → Claim C) (use : I → C) (may : I → C → Prop) :=
  ∀ i a, ¬p i (use i) a → may i a

def retractionRule (p : I → Claim C) (use : I → C) (live : I → Prop)
    (owe : I → C → Prop) :=
  ∀ i a, Required (p i) (live i) (use i) a → owe i a

theorem projectionPreserves (p : I → Claim C) (fixed : ∀ i, fixedExtension (p i))
    (use : I → C) (live : I → Prop) (permit may owe : I → C → Prop) :
    let q := fun i => reflexiveProjection (p i)
    (∀ i, satisfiesTruthRule (p i) (permit i) ↔ satisfiesTruthRule (q i) (permit i)) ∧
    (rejectionRule p use may ↔ rejectionRule q use may) ∧
    (retractionRule p use live owe ↔ retractionRule q use live owe) := by
  intro q
  have e : ∀ i u a, q i u a ↔ p i u a := fixed
  exact ⟨fun _ => Iff.rfl,
    ⟨fun h i a n => h i a (fun t => n ((e i _ _).mpr t)),
     fun h i a n => h i a (fun t => n ((e i _ _).mp t))⟩,
    ⟨fun h i a r => h i a ⟨r.1,fun t => r.2 ((e i _ _).mpr t)⟩,
     fun h i a r => h i a ⟨r.1,fun t => r.2 ((e i _ _).mp t)⟩⟩⟩

/-- 比较的是触发条件。规则给的是充分条件，实际撤回义务还可有其他起因。 -/
theorem allTriggers (p : Claim C) :
    (∀ u a, Required p True u a ↔ Required (reflexiveProjection p) True u a) ↔
    fixedExtension p := by
  constructor
  · intro h u a
    constructor
    · intro yes
      exact Classical.byContradiction (fun n => ((h u a).mp ⟨trivial,n⟩).2 yes)
    · intro yes
      exact Classical.byContradiction (fun n => ((h u a).mpr ⟨trivial,n⟩).2 yes)
  · intro e u a
    exact ⟨fun h => ⟨h.1,fun t => h.2 ((e u a).mp t)⟩,
      fun h => ⟨h.1,fun t => h.2 ((e u a).mpr t)⟩⟩

/-- 口味变化是一次真实的触发。拒斥规则可以处处服从而撤回规则恰在此处失守。 -/
theorem rejectionIsInsufficient (likes : C → Prop) (early late : C)
    (yes : likes early) (no : ¬likes late) :
    let p := fun _ : Unit => assessed likes
    let use := fun _ : Unit => early
    let standing := fun _ : Unit => True
    let may := fun i a => ¬p i (use i) a
    let owe := fun _ : Unit => fun _ : C => False
    satisfiesTruthRule (p ()) likes ∧ likes early ∧
    rejectionRule p use may ∧ may () late ∧
    ¬retractionRule p use standing owe ∧
    (∀ obligation, retractionRule p use standing obligation → obligation () late) := by
  intro p use standing may owe
  have trigger : Required (p ()) (standing ()) (use ()) late := ⟨trivial,no⟩
  exact ⟨fun _ h => h,yes,fun _ _ h => h,no,fun h => h () late trigger,
    fun _ h => h () late trigger⟩

/-- 只记由特定一次断言产生的后续义务与资格。past 登记此前已发生的援引。
同一内容的另一次使用有自己的记录。 -/
structure Record (I C : Type) where
  what : I → Claim C
  use : I → C
  live : I → Prop
  answer : I → Prop
  reliance : I → Prop
  past : I → Prop

def withdraw (r : Record I C) (target : I) : Record I C :=
  { r with
    live := fun i => r.live i ∧ i ≠ target
    answer := fun i => r.answer i ∧ i ≠ target
    reliance := fun i => r.reliance i ∧ i ≠ target }

theorem specificAct (r : Record I C) (i j : I) (different : j ≠ i)
    (same : r.what i = r.what j) (before : r.past i) (still : r.live j)
    (answer : r.answer j) (rely : r.reliance j) :
    let s := withdraw r i
    s.past i ∧ EffectsUndone (s.answer i) (s.reliance i) ∧
    s.what i = s.what j ∧ s.live j ∧ s.answer j ∧ s.reliance j ∧
    ∀ a, ¬Required (s.what i) (s.live i) (s.use i) a := by
  intro s
  exact ⟨before,⟨fun h => h.2 rfl, fun h => h.2 rfl⟩,same,
    ⟨still,different⟩,⟨answer,different⟩,⟨rely,different⟩, fun _ h => h.1.2 rfl⟩

/-- §5.6，例 (6)。把按手上证据有资格相信读成在所有开放结果中成立，检验
「我有资格相信可以断言」比「这次断言满足真规则」多出的要求。 -/
theorem lottery (ticket result : W) (openResult : W → Prop)
    (stillPossible : openResult ticket) (lost : result ≠ ticket) :
    let p : Claim W := fun u _ => u ≠ ticket
    satisfiesTruthRule p (reflexivePermission p) ∧ reflexivePermission p result ∧
    ∀ permit, satisfiesTruthRule p permit → ¬(∀ w, openResult w → permit w) := by
  intro p
  exact ⟨reflexivePermissionSatisfies p,lost,
    fun _ h know => h ticket (know ticket stillPossible) rfl⟩

end Norms

namespace Cupcake

/- §6.3，书页 124。每一部分至多由一位吃掉，允许有余。为这几种欲望
用同一主体是否有一项可行分配检验具体内容能否兼持。 -/

structure Allocation (A : Type) where
  frosting : Option A
  cake : Option A

abbrev Desire (A : Type) := A → Allocation A → Prop

def whole (i : A) (d : Allocation A) :=
  d.frosting = some i ∧ d.cake = some i

def toppingOnly (i : A) (d : Allocation A) :=
  d.frosting = some i ∧ d.cake ≠ some i

def baseOnly (i : A) (d : Allocation A) :=
  d.frosting ≠ some i ∧ d.cake = some i

def together (p q : Desire A) (i j : A) := ∃ d, p i d ∧ q j d
def sameCenter (p q : Desire A) := ∃ i, together p q i i

theorem bothWhole (i j : A) :
    together whole whole i j ↔ i = j := by
  constructor
  · rintro ⟨_,h,k⟩
    exact Option.some.inj (h.1.symm.trans k.1)
  · rintro rfl
    exact ⟨⟨some i,some i⟩,⟨rfl,rfl⟩,rfl,rfl⟩

theorem separateParts (i j : A) :
    together toppingOnly baseOnly i j ↔ i ≠ j := by
  constructor
  · rintro ⟨_,h,k⟩ rfl
    exact k.1 h.1
  · intro ne
    exact ⟨⟨some i,some j⟩,⟨rfl,fun e => ne (Option.some.inj e.symm)⟩,
      fun e => ne (Option.some.inj e),rfl⟩

theorem twoPairs (alvin melvin meg peg : A)
    (first : alvin ≠ melvin) (second : meg ≠ peg) :
    (sameCenter (A := A) whole whole ∧ ¬together whole whole alvin melvin) ∧
    (¬sameCenter (A := A) toppingOnly baseOnly ∧ together toppingOnly baseOnly meg peg) :=
  ⟨⟨⟨alvin,(bothWhole _ _).mpr rfl⟩,fun h => first ((bothWhole _ _).mp h)⟩,
   ⟨fun ⟨i,h⟩ => (separateParts i i).mp h rfl,(separateParts _ _).mpr second⟩⟩

/-- 把姓名写进内容后，换中心不会再换掉愿望所针对的人。 -/
def named (i : A) (p : Desire A) : Desire A := fun _ => p i

theorem namingChangesTest (p q : Desire A) (i j : A) :
    sameCenter (named i p) (named j q) ↔ together p q i j :=
  ⟨fun ⟨_,h⟩ => h,fun h => ⟨i,h⟩⟩

end Cupcake
namespace Beliefs

/- §6.2 注 4。考虑一个只作局部检查的有限信念表。文字是原子和肯否号。
已有矛盾使「合入后整体能成立」处处失败，即使新增项与任何旧项都没有直接冲突。 -/

abbrev Literal (A : Type) := A × Bool

def holds (v : A → Bool) (l : Literal A) := v l.1 = l.2

def coherent (s : Literal A → Prop) := ∃ v, ∀ l, s l → holds v l

theorem oldConflict (p q : A) (ne : p ≠ q) :
    let old : Literal A → Prop := fun l => l.1 = p
    (∀ r : Literal A, ¬coherent (fun l => old l ∨ l = r)) ∧
    (∀ l, old l → ∃ v, holds v l ∧ holds v (q,true)) := by
  intro old
  constructor
  · rintro r ⟨v,h⟩
    have yes : v p = true := h (p,true) (Or.inl rfl)
    have no : v p = false := h (p,false) (Or.inl rfl)
    exact Bool.false_ne_true (no.symm.trans yes)
  · letI : DecidableEq A := Classical.typeDecidableEq A
    rintro ⟨x,b⟩ h
    change x = p at h
    subst x
    exact ⟨fun a => if a = p then b else true, by simp [holds], by simp [holds,Ne.symm ne]⟩

/- §6.4，书页 125。一项内容在世界、时刻、主体三处取得真值。
这些例子用共同中心可满足检验信念内容，省略其他背景信念。 -/

abbrev Scene (A : Type) := Nat → A → Prop
abbrev Content (A : Type) := Scene A → Nat → A → Prop

def eating : Content A := fun w t a => w t a
def notEating : Content A := fun w t a => ¬w t a
def nobodyBefore : Content A := fun w t _ => ∀ b, ¬w (t-1) b

def together (p q : Content A) :=
  ∃ w t a, p w t a ∧ q w t a

def bothAccurate (p q : Content A) (t u : Nat) (a b : A) :=
  ∃ w, p w t a ∧ q w u b

theorem oppositeCenters (andy david : A) (ne : andy ≠ david) (t : Nat) :
    ¬together (A := A) eating notEating ∧
    bothAccurate eating notEating t t andy david ∧
    ∃ w, eating w t andy ∧ ¬eating w t david :=
  ⟨fun ⟨_,_,_,h,n⟩ => n h,
    ⟨fun _ i => andy = i,rfl,ne⟩, fun _ i => andy = i,rfl,ne⟩

/-- 共同中心选下午三点。原来两个判断的时刻则相隔正好一小时。 -/
theorem differentHours (andy david : A) :
    together (A := A) eating nobodyBefore ∧
    ¬bothAccurate eating nobodyBefore 14 15 andy david :=
  ⟨⟨fun t _ => t = 15,15,david,rfl,fun _ => by change (14 : Nat) ≠ 15; decide⟩,
    fun ⟨_,yes,no⟩ => no andy yes⟩

/-- 第 126 页若只查不可能同真，任一个不可能的内容都与每项冲突，
包括与它自己。这个测试不能兼有作者要求的不自反性。 -/
def noJointTruth (p q : W → Prop) := ∀ w, p w → ¬q w

theorem impossibleTest (q : W → Prop) (impossible : ∀ w, ¬q w) :
    (∀ p, noJointTruth p q) ∧ noJointTruth q q ∧
    ¬(∀ p : W → Prop, ¬noJointTruth p p) :=
  ⟨fun _ w _ => impossible w,fun w _ => impossible w,
    fun h => h q (fun w _ => impossible w)⟩

/-- §7.2.7，书页 157–158。琼相信对狗可口，且这次相信的内容也为真。
以自己处为真的内容恰好构成信念表的特殊模型，说明这里不用误信来分开两读。 -/
theorem dogFood (likes : A → Prop) (joan dog : A)
    (no : ¬likes joan) (yes : likes dog) :
    ∃ believes : A → (A → Prop) → Prop,
      (∀ i p, believes i p → p i) ∧
      believes joan (personal likes dog) ∧ ¬believes joan (assessed likes joan) :=
  ⟨fun i p => p i,fun _ _ h => h,yes,no⟩

end Beliefs

namespace Branches

/- §9.8.1，书页 226–227。旧范围有正反延续，新范围非空且全真。 -/

def split (s p : W → Prop) := might s p ∧ might s (fun w => ¬p w)

theorem laterSettlement (base later p : W → Prop)
    (sub : ∀ w, later w → base w)
    (remains : ∃ w, later w)
    (oldNo : might base (fun w => ¬p w))
    (now : ∀ w, later w → p w) :
    split base p ∧ narrows base later ∧
    (∀ w, horizons base later w → p w) ∧ ¬(∀ w, base w → p w) ∧
    might (horizons base later) p ∧ ¬might (horizons base later) (fun w => ¬p w) := by
  obtain ⟨x,lx⟩ := remains
  have n : narrows base later := by
    obtain ⟨y,by',ny⟩ := oldNo
    exact ⟨sub,y,by',fun ly => ny (now y ly)⟩
  obtain ⟨h,k⟩ := future_settled n now oldNo
  exact ⟨⟨⟨x,sub x lx,now x lx⟩,oldNo⟩,n,h,k,
    ⟨x,Or.inl ⟨n,lx⟩,now x lx⟩,fun ⟨w,hw,np⟩ => np (h w hw)⟩

/-- 没有一条后续历史时，原定理的前提可以全部满足，旧处却从来没有正例。 -/
theorem emptyLater :
    let s : Unit → Prop := fun _ => True
    let l : Unit → Prop := fun _ => False
    let p : Unit → Prop := fun _ => False
    narrows s l ∧ (∀ w, l w → p w) ∧ might s (fun w => ¬p w) ∧
    (∀ w, horizons s l w → p w) ∧ ¬(∀ w, s w → p w) ∧
    ¬split s p ∧ ¬might (horizons s l) p := by
  intro s l p
  have n : narrows s l := ⟨fun _ _ => trivial,(),trivial,id⟩
  have old : might s (fun w => ¬p w) := ⟨(),trivial,id⟩
  obtain ⟨h,k⟩ := future_settled (p := p) n (fun _ z => z) old
  refine ⟨n,fun _ z => z,old,h,k,?_,?_⟩
  · rintro ⟨⟨_,_,hp⟩,_⟩
    exact hp
  · rintro ⟨_,_,hp⟩
    exact hp

end Branches

end Recheck.Assess
