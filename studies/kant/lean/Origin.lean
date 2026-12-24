import Alternatives
/- 從接續原則 U₊ 直接出發。G 已限於本項活動的可行狀態。
   先解釋「滿足要求」C，不把它定義成某個預先給定操作的不動點。
   用選擇原理抽出一族操作，給定更新的檢驗則不需這一步。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace KantTree.Origin
open KantActivity KantActivity.Rebuild KantTree.Root
variable {G I : Type}
def Uplus (C : G → I → Prop) := Activity.Extend (fun _ => True) C
def Realizes (C : G → I → Prop) (u : I → G → G) :=
  ∀ i g, Fixed u i g ↔ C g i

theorem realization (C : G → I → Prop) :
    Uplus C ↔ ∃ u, Law u ∧ Realizes C u := by
  constructor
  · intro step
    have h : ∀ i g, ∃ y, C y i ∧ (∀ j, C g j → C y j) ∧ (C g i → y = g) := by
      intro i g
      by_cases c : C g i
      · exact ⟨g,c,fun _ v => v,fun _ => rfl⟩
      · obtain ⟨y,_,hy,k⟩ := step g trivial i
        exact ⟨y,hy,k,fun v => False.elim (c v)⟩
    let u := fun i g => Classical.choose (h i g)
    have good : ∀ i g, C (u i g) i ∧ (∀ j, C g j → C (u i g) j) ∧ (C g i → u i g = g) :=
      fun i g => Classical.choose_spec (h i g)
    have rep : Realizes C u := by
      intro i g
      constructor
      · intro e
        unfold Fixed at e
        exact e ▸ (good i g).1
      · exact (good i g).2.2
    exact ⟨u,⟨fun i g => (rep i _).mpr (good i g).1,
      fun i j g e => (rep i _).mpr ((good j g).2.1 i ((rep i g).mp e))⟩,rep⟩
  · rintro ⟨u,⟨o,k⟩,rep⟩ g _ i
    exact ⟨u i g,trivial,(rep i _).mp (o i g),
      fun j hj => (rep j _).mp (k j i g ((rep j _).mpr hj))⟩

-- 只問 U₊ 時可以另找操作，不肯定眼下給定的程序會成功。
theorem differentProcedure :
    Uplus (fun g i => Fixed bad i g) ∧ Once bad ∧ ¬ Works bad := by
  obtain ⟨⟨a,all⟩,rest⟩ := solutionNotProcedure
  exact ⟨fun _ _ i => ⟨a,trivial,all i,fun j _ => all j⟩,rest⟩

variable {D : Sorts} {m : Model D} {s : D.Subject} {k : D.Fn → D.Cat}
    {d : TimeData D} {b : Grounds G} {a : Method D G} {z : Substrate D}

-- 整組額外前提完全用 C 來說，無需先有 u，更沒有把 Law 當作其中一條。
structure Reading (C : G → Task D → Prop) (first : D.Content → Nat)
    (rest : D.Content → List Nat) (m : Model D) (s : D.Subject) (k : D.Fn → D.Cat)
    (d : TimeData D) (b : Grounds G) (a : Method D G) (z : Substrate D) where
  unified : D.Content → Prop
  synth : D.Content → Prop
  sameI : ∀ x, m.oneInt s x → ∀ y, (∀ n, n ∈ first x :: rest x → C y (.rep x n)) → unified x
  origP2 : ∀ x, unified x → synth x
  interpret : ∀ x, m.oneInt s x → synth x → m.apperception s x
  d1 : D1 m s
  d2 : D2 m s
  d3 : D3 m s
  d4 : D4 m s k
  vary : ∀ y, b.matter y → ¬ C y .incl
  authority : ∀ y, b.alien y → ¬ C y .decree
  split : ∀ y, (b.matter y ∨ b.alien y) ∨ b.form y
  read : ∀ y, m.freedom s → ¬ b.matter y → ¬ b.alien y → b.form y → m.autonomy s
  universal : P3 m s
  early : ∀ l y, a.borrowed l y → ¬ C y (.start l)
  openLaw : ∀ l y, a.dictate l y → ¬ C y (.revise l)
  origin : ∀ l y, a.borrowed l y ∨ a.selfRule l y
  range : ∀ l y, a.dictate l y ∨ a.useOnly l y
  sys : J1 m s
  fit : ∀ l y, m.seekOrder s l → a.selfRule l y → a.useOnly l y → m.presuppose s l
  tm : TimeLinks m s k d
  cross : Passage m s z
  entry : Inputs m s
  more : Further m s

variable {C : G → Task D → Prop} {first : D.Content → Nat} {rest : D.Content → List Nat}

theorem contextFrom (g : G) (h : Reading C first rest m s k d b a z)
    (u : Task D → G → G) (rep : Realizes C u) :
    Context ⟨g,u,first,rest⟩ m s k d b a z := by
  refine ⟨⟨?_,h.d1,h.d2,h.d3,h.d4⟩,h.tm,⟨?_,?_,h.split,h.read,h.universal⟩,
    ⟨?_,?_,h.origin,h.range,h.sys,h.fit⟩,h.cross,h.entry,h.more⟩
  · intro x o y hy
    apply h.interpret x o
    apply h.origP2 x
    apply h.sameI x o y
    intro n hn
    exact (rep _ _).mp (hy (.rep x n) (List.mem_map_of_mem _ hn))
  · exact fun y bad' hi => h.vary y bad' ((rep _ _).mp hi)
  · exact fun y bad' hi => h.authority y bad' ((rep _ _).mp hi)
  · exact fun l y bad' hi => h.early l y bad' ((rep _ _).mp hi)
  · exact fun l y bad' hi => h.openLaw l y bad' ((rep _ _).mp hi)

theorem fromOriginal (g : G) (step : Uplus C) (h : Reading C first rest m s k d b a z) :
    All21 m s ∧ (∀ x, d.together x → d.reciprocal x) ∧
    ∃ u, Law u ∧ Realizes C u ∧
      ∀ x l e, m.expObj s x → m.lawReflection s l → m.finalAim s e → m.concernsRealization s l e →
        SharedPass ⟨g,u,first,rest⟩ m s k b a z x l e := by
  obtain ⟨u,law,rep⟩ := (realization C).mp step
  obtain ⟨q,third,joint⟩ := oneTree (w := ⟨g,u,first,rest⟩) law (contextFrom g h u rep)
  exact ⟨q,third,u,law,rep,joint⟩
end KantTree.Origin

namespace KantTree.Origin
open KantActivity KantActivity.Rebuild KantTree.Root
variable {G I : Type} {D : Sorts} {m : Model D} {s : D.Subject} {k : D.Fn → D.Cat}
    {d : TimeData D} {b : Grounds G} {a : Method D G} {z : Substrate D}
    {C : G → Task D → Prop} {first : D.Content → Nat} {rest : D.Content → List Nat}

theorem point (g : G) (step : Uplus C) (i : Task D) : ∃ y, C y i := by
  obtain ⟨y,_,p,_⟩ := step g trivial i
  exact ⟨y,p⟩

-- 給定一項任務 L，只保存 L 中仍有效的條件，不預設全體任務的相容。
def Local (c : G → I → Prop) (L : List I) :=
  ∀ g i, i ∈ L → ∃ y, c y i ∧ ∀ j, j ∈ L → c g j → c y j

theorem localCover {c : G → I → Prop} {L : List I} (p : Local c L)
    (xs : List I) (sub : ∀ i, i ∈ xs → i ∈ L) (g : G) :
    ∃ y, Activity.Covers c y xs ∧ ∀ j, j ∈ L → c g j → c y j := by
  induction xs generalizing g with
  | nil => exact ⟨g,fun _ hi => by simp at hi,fun _ _ hj => hj⟩
  | cons i tail ih =>
    have hi := sub i (by simp)
    obtain ⟨h,m,k⟩ := p g i hi
    obtain ⟨y,cov,keep⟩ := ih (fun j hj => sub j (List.mem_cons_of_mem i hj)) h
    refine ⟨y,?_,fun j hj v => keep j hj (k j hj v)⟩
    intro j hj
    rcases List.mem_cons.mp hj with e|v
    · exact e.symm ▸ keep i hi m
    · exact cov j v

theorem localPassage {w : System D G} (h : Context w m s k d b a z)
    (x : D.Content) (l : D.Inquiry) (e : D.End) (ex : m.expObj s x) (re : m.lawReflection s l)
    (aim : m.finalAim s e) (rel : m.concernsRealization s l e)
    (p : Local (fun g i => Fixed w.act i g) (panel w x l)) :
    SharedPass w m s k b a z x l e := by
  obtain ⟨y,hy,_⟩ := localCover p _ (fun _ hi => hi) w.initial
  exact growToPassage h x l e ex re aim rel y hy

-- 有限清單內原則的邏輯負擔。若沒有指定程序，局部接續與同時滿足等價。
theorem localIff (c : G → I → Prop) (L : List I) (g : G) :
    Local c L ↔ ∃ y, Activity.Covers c y L := by
  constructor
  · intro p
    obtain ⟨y,hy,_⟩ := localCover p L (fun _ hi => hi) g
    exact ⟨y,hy⟩
  · rintro ⟨y,hy⟩ _ i hi
    exact ⟨y,hy i hi,fun j hj _ => hy j hj⟩
end KantTree.Origin
