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

-- Read the 明 of Tongshu 21 with 20. Doubt here concerns this same matter.
theorem clarityWithoutDoubt {doubt : Prop}
    (root : W → V ∧ D) (light : V → M) (reach : M → T) (clear : M → ¬ doubt) :
    (W → T ∧ ¬ doubt) ∧ (doubt → ¬ M) := by
  constructor
  · intro w
    obtain ⟨m,t⟩ := inStillness root light reach w
    exact ⟨t,clear m⟩
  · exact fun q m => clear m q

theorem fairToOthers {self other able : Prop}
    (outward : self → other) (never : ¬ (¬ self ∧ able)) (actual : other → able) :
    (self ↔ other) ∧ (able → self) := by
  have needed : able → self :=
    fun a => Classical.byContradiction fun h => never ⟨h,a⟩
  exact ⟨⟨outward,fun o => needed (actual o)⟩,needed⟩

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

theorem visibleAgain (showing : ∀ j, z.things j → z.visible j)
    (i : Nat) (start : z.qi i) :
    ∀ n, ∃ k j, i + n < k ∧ (z.dispersed k ∧ z.qi k ∧ ¬ z.visible k) ∧
      k < j ∧ z.things j ∧ z.visible j := by
  intro n
  obtain ⟨k,h,d,qi,hidden⟩ := alwaysFurther z i start n
  obtain ⟨j,hj,g⟩ := z.gather k qi
  exact ⟨k,j,h,⟨d,qi,hidden⟩,hj,g,showing j g⟩

theorem oneProcess (showing : ∀ j, z.things j → z.visible j)
    (i : Nat) (start : z.qi i) (phase : Nat → Prop)
    (scattered : ∀ t, z.dispersed t → phase t)
    (gathered : ∀ t, z.things t → phase t) :
    ∃ k j, k < j ∧ phase k ∧ ¬ z.visible k ∧ phase j ∧ z.visible j := by
  obtain ⟨k,j,_,⟨d,_,h⟩,lt,g,p⟩ := visibleAgain z showing i start 0
  exact ⟨k,j,lt,scattered k d,h,gathered j g,p⟩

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

variable (knowsEnd fixed : S → Prop)
    (recognise : ∀ t, u.investigated t ∧ u.complete t → knowsEnd t)
    (direct : ∀ t, knowsEnd t → fixed t)

theorem knowingTheEnd (work : u.longWork) :
    ∃ t, u.investigated t ∧ u.complete t ∧ knowsEnd t ∧ fixed t := by
  obtain ⟨t,_,i,c⟩ := atInsight u work
  have k := recognise t ⟨i,c⟩
  exact ⟨t,i,c,k,direct t k⟩

def CanReach (a : S → S → Prop) (p q : S → Prop) :=
  ∀ x, p x → ∃ y, a x y ∧ q y

variable (a : S → S → Prop) (quiet ease reflection : S → Prop)
    (pq : CanReach a fixed quiet) (qr : CanReach a quiet ease)
    (rs : CanReach a ease reflection)

theorem deliberation (work : u.longWork) :
    ∃ t v w y, knowsEnd t ∧ fixed t ∧ a t v ∧ quiet v ∧ a v w ∧ ease w ∧
      a w y ∧ reflection y := by
  obtain ⟨t,_,_,k,f⟩ := knowingTheEnd u knowsEnd fixed recognise direct work
  obtain ⟨v,tv,q⟩ := pq t f
  obtain ⟨w,vw,r⟩ := qr v q
  obtain ⟨y,wy,s⟩ := rs w r
  exact ⟨t,v,w,y,k,f,tv,q,vw,r,wy,s⟩

def FourSteps (a : S → S → Prop) (q r f : S → Prop) (t z : S) :=
  ∃ v w y, a t v ∧ q v ∧ a v w ∧ r w ∧ a w y ∧ f y ∧ a y z

theorem attainTheEnd (reached : S → Prop) (last : CanReach a reflection reached)
    (work : u.longWork) :
    ∃ t z, knowsEnd t ∧ FourSteps a quiet ease reflection t z ∧ reached z := by
  obtain ⟨t,v,w,y,k,_,tv,q,vw,r,wy,s⟩ :=
    deliberation u knowsEnd fixed recognise direct a quiet ease reflection pq qr rs work
  obtain ⟨z,yz,g⟩ := last y s
  exact ⟨t,z,k,⟨v,w,y,tv,q,vw,r,wy,s,yz⟩,g⟩

theorem rootAndBranches {cultivate able home country world : Prop}
    (root : ¬ cultivate → ¬ able) (effective : home → able)
    (family : country → home) (realm : world → country) :
    (home → cultivate) ∧ (country → cultivate) ∧ (world → cultivate) := by
  have needed : home → cultivate :=
    fun h => Classical.byContradiction fun bad => root bad (effective h)
  exact ⟨needed,fun c => needed (family c),fun w => needed (family (realm w))⟩

-- The four indices stand for the four encounters in the opening reply.
theorem fourResponses {openHeart : Prop} (seen moved one : Fin 4 → Prop)
    (respond : ∀ i, openHeart ∧ seen i → moved i)
    (shown : ∀ i, openHeart ∧ moved i → one i) :
    openHeart → ∀ i, seen i → moved i ∧ one i := by
  intro h i v
  have r := respond i ⟨h,v⟩
  exact ⟨r,shown i ⟨h,r⟩⟩

theorem restoredHumaneness {openHeart cleared : Prop} (seen moved one : Fin 4 → Prop)
    (respond : ∀ i, openHeart ∧ seen i → moved i)
    (shown : ∀ i, openHeart ∧ moved i → one i)
    (removed : cleared → openHeart) :
    cleared → ¬ ∃ i, seen i ∧ ¬ one i := by
  rintro h ⟨i,v,n⟩
  exact n (fourResponses seen moved one respond shown (removed h) i v).2

inductive Relation where
  | father
  | elderBrother

-- 明明德必在於親民. Read both occurrences of 而後 as necessary conditions.
theorem extendingCare (care unity clear : Relation → Prop)
    (onlyThroughCare : ∀ i, unity i → care i)
    (onlyInUnity : ∀ i, clear i → unity i) :
    ∀ i, clear i → unity i ∧ care i :=
  fun i h => ⟨onlyInUnity i h,onlyThroughCare i (onlyInUnity i h)⟩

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

-- The reading concerns a relation with actual occasions for the work.
def extendsTo (duties : Relation → X → Prop) (performed : X → Prop) (i : Relation) :=
  (∃ x, duties i x) ∧ ∀ x, duties i x → performed x

theorem practisingCare (work : practice atWork good bad done removed)
    (duties : Relation → X → Prop) (unity clear : Relation → Prop)
    (onlyThroughCare : ∀ i, unity i → extendsTo duties done i)
    (onlyInUnity : ∀ i, clear i → unity i)
    -- Additional reading of completed practice in 親民乃所以眀其眀徳也.
    (exercise : ∀ i, extendsTo duties done i → unity i ∧ clear i) :
    ∀ i, (extendsTo duties (fun x => attended atWork x ∧ good x) i →
      extendsTo duties done i ∧ unity i ∧ clear i) ∧
      (clear i → ∃ x, duties i x ∧ done x) := by
  intro i
  constructor
  · rintro ⟨someDuty,scope⟩
    have allDone := (noMatterOmitted atWork good bad done removed work).1
    have care : extendsTo duties done i :=
      ⟨someDuty,fun x h => allDone x (scope x h).1 (scope x h).2⟩
    exact ⟨care,exercise i care⟩
  · intro manifest
    obtain ⟨⟨x,duty⟩,allDone⟩ :=
      (extendingCare (extendsTo duties done) unity clear onlyThroughCare onlyInUnity i manifest).2
    exact ⟨x,duty,allDone x duty⟩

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
