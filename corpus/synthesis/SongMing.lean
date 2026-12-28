import chapters.SongMing

namespace Synthesis.SongMing
open Roundtrip.SongMing

/- Zhou Dunyi, Tongshu 20. -/
variable {W V D M T G P N : Prop}

theorem inStillness (root : W → V ∧ D) (light : V → M) (reach : M → T) :
    W → M ∧ T :=
  fun w => stillness V M T light reach (root w).1

theorem inAction (root : W → V ∧ D) (fair : D → G) (extend : G → P) :
    W → G ∧ P :=
  fun w => action D G P fair extend (root w).2

theorem approaching (root : W → V ∧ D) (light : V → M) (reach : M → T)
    (fair : D → G) (extend : G → P)
    (near : (M ∧ T) ∧ (G ∧ P) → N) :
    W → (M ∧ T) ∧ (G ∧ P) ∧ N := by
  intro w
  have a := inStillness root light reach w
  have b := inAction root fair extend w
  exact ⟨a,b,near ⟨a,b⟩⟩

/- Zhang Zai, Zhengmeng, Taihe. The index marks succession only. -/
structure Taihe where
  qi : Nat → Prop
  things : Nat → Prop
  dispersed : Nat → Prop
  visible : Nat → Prop
  gather : ∀ i, qi i → ∃ j, i < j ∧ things j
  scatter : ∀ j, things j → ∃ k, j < k ∧ dispersed k
  remains : ∀ k, dispersed k → qi k
  hidden : ∀ k, dispersed k → ¬ visible k

variable (z : Taihe)

theorem fromGathering : ∀ i, z.qi i →
    ∃ j k, i < j ∧ z.things j ∧ j < k ∧ z.dispersed k := by
  intro i q
  obtain ⟨j,ij,f⟩ := z.gather i q
  obtain ⟨k,jk,d⟩ := z.scatter j f
  exact ⟨j,k,ij,f,jk,d⟩

theorem inTheFormless : ∀ i, z.qi i →
    ∃ k, i < k ∧ z.dispersed k ∧ z.qi k ∧ ¬ z.visible k := by
  intro i q
  obtain ⟨j,k,ij,_,jk,d⟩ := fromGathering z i q
  exact ⟨k,Nat.lt_trans ij jk,d,z.remains k d,z.hidden k d⟩

theorem alwaysFurther (i : Nat) (start : z.qi i) :
    ∀ n, ∃ k, i + n < k ∧ z.dispersed k ∧ z.qi k ∧ ¬ z.visible k := by
  intro n
  induction n with
  | zero => exact inTheFormless z i start
  | succ n ih =>
    obtain ⟨j,ij,_,q,_⟩ := ih
    obtain ⟨k,jk,d,q',h⟩ := inTheFormless z j q
    exact ⟨k,by omega,d,q',h⟩

/- Zhu Xi, supplement to Daxue zhangju V, and glosses on the classic. -/
structure Learning (S : Type) where
  longWork : Prop
  sees : S → Prop
  reaches : S → Prop
  clear : S → Prop
  investigated : S → Prop
  complete : S → Prop
  thorough : longWork → ∃ t, sees t
  things : ∀ t, sees t → reaches t
  mind : ∀ t, sees t → clear t
  objects : ∀ t, reaches t → investigated t
  knowledge : ∀ t, clear t → complete t

variable {S : Type} (u : Learning S)

theorem atInsight (work : u.longWork) :
    ∃ t, u.sees t ∧ u.investigated t ∧ u.complete t :=
  inquiryAndKnowledge u.longWork u.sees u.reaches u.clear u.investigated u.complete
    u.thorough u.things u.mind u.objects u.knowledge work

theorem noMissingPrinciple {R : Type} (examined : S → R → Prop)
    (gap : ∀ t, (∃ r, ¬ examined t r) → ¬ u.complete t) (work : u.longWork) :
    ∃ t, u.investigated t ∧ u.complete t ∧ ∀ r, ¬ ¬ examined t r := by
  obtain ⟨t,_,a,b⟩ := atInsight u work
  exact ⟨t,a,b,noGap (examined t) (u.complete t) (gap t) b⟩

theorem canSetRight (can : S → S → Prop) (sincere upright : S → Prop)
    (intent : ∀ t, u.complete t → ∃ v, can t v ∧ sincere v)
    (mind : ∀ v, sincere v → ∃ w, can v w ∧ upright w) (work : u.longWork) :
    ∃ t v w, u.investigated t ∧ u.complete t ∧ can t v ∧ sincere v ∧ can v w ∧ upright w := by
  obtain ⟨t,_,a,b⟩ := atInsight u work
  obtain ⟨v,w,tv,e,vw,r⟩ := sincerityAndRectification can u.complete sincere upright intent mind t b
  exact ⟨t,v,w,a,b,tv,e,vw,r⟩

/- Wang Shouren, Daxue wen. Several matters may occupy one intention.
   Only matters toward which an intention is directed are in scope. -/
variable {I X : Type} (atWork : I → X → Prop)
def attended (x : X) := ∃ i, atWork i x

theorem fromIntention (task : X → Prop) :
    (∀ i x, atWork i x → task x) ↔ (∀ x, attended atWork x → task x) := by
  constructor
  · rintro h x ⟨i,here⟩
    exact h i x here
  · exact fun h i x here => h x ⟨i,here⟩

variable (good bad done removed : X → Prop)

def practice := ∀ i x, atWork i x → (good x → done x) ∧ (bad x → removed x)

theorem noMatterOmitted (work : practice atWork good bad done removed) :
    (∀ x, attended atWork x → good x → done x) ∧
    (∀ x, attended atWork x → bad x → removed x) :=
  ⟨(fromIntention atWork (fun x => good x → done x)).mp
    (fun i x here => (work i x here).1),
   (fromIntention atWork (fun x => bad x → removed x)).mp
    (fun i x here => (work i x here).2)⟩

theorem completeInPractice (right : X → Prop) {full content honest sincere : Prop}
    (fulfilled : (∀ x, attended atWork x → good x → done x) →
      (∀ x, attended atWork x → bad x → removed x) →
      (∀ x, attended atWork x → right x) ∧ full)
    (satisfied : full → content) (truthful : content → honest) (real : honest → sincere)
    (work : practice atWork good bad done removed) :
    (∀ x, attended atWork x → right x) ∧ full ∧ content ∧ honest ∧ sincere := by
  obtain ⟨g,b⟩ := noMatterOmitted atWork good bad done removed work
  obtain ⟨r,f⟩ := fulfilled g b
  have c := satisfied f
  have h := truthful c
  exact ⟨r,f,c,h,real h⟩

end Synthesis.SongMing
