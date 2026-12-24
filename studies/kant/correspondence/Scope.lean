import Critiques
import Cuts

/- Separate checks of what each reading asks us to establish.
   The finite assignments test implications. Their truth values carry
   no anthropological or empirical claims. -/
set_option autoImplicit false
namespace KantScope
open KantActivity KantActivity.Rebuild KantTree
variable {D : Sorts} {m : Model D} {s : D.Subject}

-- GMS 4:429.10–12 includes the reader's own humanity.
theorem humanityIncludesSelf (q : Q08 m s) :
    m.respectEnd s s ∧ ∀ y, m.rationalOther s y → m.respectEnd s y :=
  ⟨q s (.inl rfl),fun y hy => q y (.inr hy)⟩

-- KU 5:185.14–22. The search needs a guiding thread. Without the
-- presupposition the search would lack that guide. The two premises
-- explain the work of J2 without requiring actual success in classifying.
theorem guidingThread (j1 : J1 m s) (guide : D.Inquiry → Prop)
    (requiresGuide : ∀ l, m.seekOrder s l → guide l)
    (withoutOrder : ∀ l, ¬ m.presuppose s l → ¬ guide l) : Q13 m s := by
  intro l h
  exact Classical.byContradiction fun no => withoutOrder l no (requiresGuide l (j1 l h))

abbrev Cases : Sorts := { Cuts.D with Inquiry := Bool, End := Bool, Taste := Bool }

-- A different reflection can leave the question of empirical laws untouched.
-- Each of the two indices in the transition test denotes a reading of the
-- final end together with the corresponding inquiry into its realization.
def casesModel : Model Cases :=
  { Cuts.v true true true with
    claimAssent := fun _ t => t = true
    pureTaste := fun _ _ => True
    correctSubsumption := fun _ t => t = true
    particularLaws := fun _ _ => True
    guidingThread := fun _ _ => True
    reflect := fun _ _ => True
    seekOrder := fun _ _ => True
    presuppose := fun _ _ => True
    finalAim := fun _ _ => True
    realize := fun _ _ => True
    needFit := fun _ _ => True
    concernsRealization := fun _ l e => l = e
    transition := fun _ l e => l = e }

def twoReflections : Model Cases :=
  { casesModel with
    guidingThread := fun _ l => l = true
    particularLaws := fun _ l => l = true
    seekOrder := fun _ l => l = true
    presuppose := fun _ l => l = true }

-- KU 5:179.19–26 and 5:180.5–16 distinguish the general account of
-- reflection from the special problem posed by the laws of nature.
theorem reflectionRange :
    let v := twoReflections
    J1 v () ∧ J2 v () ∧ A5 v () ∧ Q13 v () ∧ v.lawReflection () true ∧
    v.reflect () false ∧ ¬ v.presuppose () false :=
  ⟨fun _ h => h.2,fun _ h => h,⟨fun _ h => h.2,fun _ h => h⟩,fun _ h => h.2,⟨trivial,rfl⟩,trivial,Bool.noConfusion⟩

-- KU 5:239.24–33 and 5:290–291. The general entitlement is compatible
-- with failure to apply the shared conditions correctly in a particular case.
theorem applicationCanFail :
    let v := casesModel
    J3 v () ∧ J4 v () ∧ Q14 v () ∧ v.communicate () ∧ v.claimAssent () true ∧
    v.pureTaste () false ∧ ¬ v.correctSubsumption () false ∧ ¬ v.claimAssent () false :=
  ⟨fun _ => trivial,fun _ _ _ h => h,fun _ _ h _ => h,trivial,rfl,trivial,
    Bool.noConfusion,Bool.noConfusion⟩

def ground : Substrate Cases :=
  ⟨Bool,id,fun _ => True,fun _ => True,fun b e => b = e⟩

-- KU 5:195–196. There are two realized pairs. Each inquiry retains its
-- own reference. The hypotheses cannot authorize crossing the pairs.
theorem transitionRange :
    let v := casesModel
    Q07 v () ∧ Q13 v () ∧ Passage v () ground ∧ Q16 v () ∧
    v.transition () true true ∧ v.transition () false false ∧
    (∀ l, v.lawReflection () l) ∧ (∀ e, v.finalAim () e) ∧
    ¬ v.transition () true false ∧ ¬ v.transition () false true := by
  have q7 : Q07 casesModel () := ⟨rfl,rfl⟩
  have q13 : Q13 casesModel () := fun _ _ => trivial
  have passage : Passage casesModel () ground :=
    ⟨fun _ _ _ => trivial,fun _ _ => trivial,fun _ _ => trivial,fun _ _ _ => trivial,
     fun _ _ rel _ _ => rel,fun _ _ _ _ h => h⟩
  exact ⟨q7,q13,passage,Critiques.transition q7 q13 passage,rfl,rfl,
    fun _ => ⟨trivial,trivial⟩,fun _ => trivial,Bool.noConfusion,Bool.noConfusion⟩

end KantScope
