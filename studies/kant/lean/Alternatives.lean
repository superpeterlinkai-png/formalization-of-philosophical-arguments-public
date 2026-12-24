import Cuts
/- 比較不同論證所需的前提，不把某一路徑的不可刪性誤作唯一性。 -/
set_option autoImplicit false
namespace KantTree.Alternatives
open KantActivity KantActivity.Rebuild Root
variable {D : Sorts} {G : Type} {w : System D G} {m : Model D} {s : D.Subject}
    {k : D.Fn → D.Cat} {d : TimeData D} {b : Grounds G} {a : Method D G} {z : Substrate D}

-- 另考察三種較短的證明。即使無法構造共同狀態，若干結論仍可另證。
theorem throughFreedom (i : Inputs m s) (h1 : F1 m s) (h2 : F2 m s)
    (u : P3 m s) : Q07 m s := by
  obtain ⟨law,ind⟩ := h1 (i.p2 (i.p1 i.p0))
  have aut := h2 law ind
  exact ⟨aut,u aut⟩

theorem twoShortcuts (ctx : Context w m s k d b a z)
    (f1 : F1 m s) (f2 : F2 m s) (j2 : J2 m s) :
    Q07 m s ∧ Q08 m s ∧ Q11 m s ∧ Q12 m s ∧ Q21 m s ∧ Q13 m s ∧ Q16 m s := by
  have q := throughFreedom ctx.entry f1 f2 ctx.p.universal
  have r : Q13 m s := fun l hl => j2 l (ctx.r.sys l hl)
  exact ⟨q,humanity q ctx.more,highest q ctx.more,postulates (highest q ctx.more) ctx.more,
    religion q ctx.more, r,transition q r ctx.cross⟩

-- 這裏不能偷偷用 TRun。直接取回原 A2 後，以 B 版的時間路徑續推。
theorem fallbackTheory (t : Theory w m s k) (h : TimeLinks m s k d)
    (a2 : A2 m s) : Q03 m s ∧ Q19 m s ∧ Q04 m s := by
  have base : ∀ x, m.change s x → d.governed x := by
    intro x ch
    have e := (h.c1 x ch).1
    exact h.general x (h.objChange x ch) (h.t3 x (h.t2 x e)) (a2 x (t.d2 x (t.d1 x e)))
  have q19 : Q19 m s := by
    intro x ch
    have ref := h.reference x (base x ch) (h.c1 x ch).2
    exact h.identify x ref (t.d4 x _ (h.persist x ref))
  refine ⟨proveQ03 m s k t.d1 t.d2 a2 t.d3 t.d4,q19,?_⟩
  intro x ch
  have seq := h.order x (base x ch) (h.bearer x ch (q19 x ch)) (h.c1 x ch).2
  exact h.causal x seq (t.d4 x _ (h.cause x seq))

theorem allShortcuts (ctx : Context w m s k d b a z)
    (f1 : F1 m s) (f2 : F2 m s) (j2 : J2 m s) (a2 : A2 m s) : All21 m s := by
  obtain ⟨q7,q8,q11,q12,q21,q13,q16⟩ := twoShortcuts ctx f1 f2 j2
  exact ⟨side m s ctx.entry,fallbackTheory ctx.t ctx.tm a2,
    ⟨q7,q8,q11,q12,q21⟩,q13,q16⟩

-- 三個分支各自可完成，尚未得到在同一最終狀態能兼顧三類檢驗的結論。
open Cuts
def separated : System Cuts.D Bool where
  initial := false
  act := fun i g => match i with
    | .rep _ _ => false
    | .incl | .decree => true
    | .start _ | .revise _ => g
  first := fun _ => 0
  rest := fun _ => [1]
theorem separateOK :
    TRun separated ∧ PRun separated ∧ RRun separated ∧
    ¬ ∃ y, Holds separated.act (panel separated () ()) y := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x i hi
    simp [reps,separated] at hi
    rcases hi with h|h <;> subst i <;> rfl
  · intro i hi
    simp at hi
    rcases hi with h|h <;> subst i <;> rfl
  · intro l i hi
    simp at hi
    rcases hi with h|h <;> subst i <;> rfl
  · rintro ⟨g,h⟩
    have e : false = g := h (.rep () 0) (by simp [panel,reps,separated])
    have j : true = g := h .incl (by simp [panel,reps,separated])
    exact Bool.false_ne_true (e.trans j.symm)


def sepB : Grounds Bool where
  matter := fun y => y = false
  alien := fun y => y = false
  form := fun y => y = true
def sepR : Method Cuts.D Bool where
  borrowed := fun _ _ => False
  dictate := fun _ _ => False
  selfRule := fun _ _ => True
  useOnly := fun _ _ => True

theorem sepContext :
    Context separated (v true true true) () id (Cuts.d true) sepB sepR (sub true true) where
  t := {
    co := fun _ _ _ _ => rfl
    d1 := (background true true true).t.d1
    d2 := (background true true true).t.d2
    d3 := (background true true true).t.d3
    d4 := (background true true true).t.d4 }
  tm := (background true true true).tm
  p := {
    vary := fun _ h e => Bool.false_ne_true (h.symm.trans e.symm)
    authority := fun _ h e => Bool.false_ne_true (h.symm.trans e.symm)
    split := by intro y; cases y; exact .inl (.inl rfl); exact .inr rfl
    read := fun _ _ _ _ _ => rfl
    universal := (background true true true).p.universal }
  r := {
    early := fun _ _ f => False.elim f
    openLaw := fun _ _ f => False.elim f
    origin := fun _ _ => .inr trivial
    range := fun _ _ => .inr trivial
    sys := (background true true true).r.sys
    fit := fun _ _ _ _ _ => rfl }
  cross := (background true true true).cross
  entry := (background true true true).entry
  more := (background true true true).more

theorem allDoNotRecoverJoint :
    Context separated (v true true true) () id (Cuts.d true) sepB sepR (sub true true) ∧
    All21 (v true true true) () ∧ TRun separated ∧ PRun separated ∧ RRun separated ∧
    ¬ ∃ y, Holds separated.act (panel separated () ()) y :=
  ⟨sepContext, fromRuns separateOK.1 separateOK.2.1 separateOK.2.2.1 sepContext, separateOK⟩

-- 法權支線：反制不損及任何受保護的行動，另以外在自由準則判其效力。
theorem legalScope (stops : D.Action → D.Action → Prop) (wrong safe : D.Action → Prop)
    (scope : ∀ a x, m.resistWrong s a → stops a x → wrong x)
    (excl : ∀ x, wrong x → ¬ safe x)
    (fit : ∀ a, m.resistWrong s a → (∀ x, safe x → ¬ stops a x) → m.coexist s a)
    (criterion : L3 m s) : Q09 m s := by
  intro act' h
  exact criterion act' (fit act' h (fun x hx st => excl x (scope act' x h st) hx))

-- 存在與形式不可交換。空外延保全一切「如有無條件法則則…」的推論。
theorem conditionalNotActual :
    (∀ i : Bool, i ≠ i → i = true) ∧ ¬ (∃ i : Bool, i ≠ i) :=
  ⟨fun _ h => False.elim (h rfl), fun ⟨_,h⟩ => h rfl⟩

-- 保留差異與歸在同屬可以並立，不給出兩端之間的第三種。
theorem noIntermediate :
    (∃ x y : Bool × Unit, x ≠ y ∧ x.2 = y.2) ∧
    ¬ (∃ z : Bool, z ≠ false ∧ z ≠ true) := by
  constructor
  · exact Root.twoLevels (fun x : Bool => x) (fun _ => ()) false true Bool.false_ne_true rfl
  · rintro ⟨z,h,k⟩
    cases z
    · exact h rfl
    · exact k rfl

-- 一張可不斷增長的目錄沒有保證每條特殊規律都可歸到相同的更高規律。
theorem catalogueOnly :
    Activity.Extend (fun _ : Nat => True) (fun g i => i ≤ g) ∧
    (∀ i : Nat, ∃ h, h = i) ∧ ¬ ∃ h : Nat, ∀ i : Nat, h = i := by
  refine ⟨Activity.openEnded.1,fun i => ⟨i,rfl⟩,?_⟩
  rintro ⟨h,u⟩
  exact Nat.zero_ne_one ((u 0).symm.trans (u 1))
end KantTree.Alternatives

namespace KantTree.Alternatives
open KantActivity KantActivity.Rebuild Root Cuts
-- 有原 21 項、第三類比的條件式及這次的四項個案前提，依然不能省去跨域保持。
theorem genuineSeparation :
    All21 (v true true true) () ∧ ((d true).together () → (d true).reciprocal ()) ∧
    (v true true true).expObj () () ∧ (v true true true).lawReflection () () ∧
    (v true true true).finalAim () () ∧ (v true true true).concernsRealization () () () ∧
    ¬ SharedPass separated (v true true true) () id sepB sepR (sub true true) () () () :=
  ⟨allDoNotRecoverJoint.2.1,fun _ => rfl,trivial,⟨trivial,trivial⟩,trivial,trivial,
    fun ⟨g,c,_⟩ => separateOK.2.2.2 ⟨g,c⟩⟩
theorem sharedWitness :
    SharedPass (w true true true) (v true true true) () id (own true true true)
      (method true true true) (sub true true) () () () :=
  (oneTree (w := w true true true) whenAll (background true true true)).2.2
     () () () trivial ⟨trivial,trivial⟩ trivial trivial
end KantTree.Alternatives
