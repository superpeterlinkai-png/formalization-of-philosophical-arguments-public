import PhilosophyLean.Assessment

namespace Synthesis.MacFarlane
open PhilosophyLean.Assessment
variable {C W : Type} {p : Claim C} {u a : C}

def Shift (p : Claim C) (u a : C) := p u u ∧ ¬ p u a

theorem circumstance (r : C → C → W → Prop) (φ : W → Prop)
    (same : ∀ w, r u a w ↔ r u u w) : post r φ u u ↔ post r φ u a :=
  ⟨fun h w hw => h w ((same w).mp hw), fun h w hw => h w ((same w).mpr hw)⟩

theorem changedRange (r : C → C → W → Prop) (φ : W → Prop)
    (loss : Shift (post r φ) u a) : ¬ ∀ w, r u a w ↔ r u u w :=
  fun same => loss.2 ((circumstance r φ same).mp loss.1)

theorem sensitivity (h : Shift p u a) : varies p ∧ ¬ fixedExtension p :=
  ⟨⟨u,u,a,h⟩,fun fixed => h.2 ((fixed u a).mp h.1)⟩

theorem standingAssertion (h : Shift p u a) {s : Prop} (live : s) :
    p u u ∧ varies p ∧ triggersRetraction p u a s :=
  ⟨h.1,(sensitivity h).1,live,h.2⟩

theorem atUse (t : C → Prop) (r : Nat → Claim C) (q : TasteForm) :
    ∀ c, interpret (personal t) r q c c ↔ interpret (assessed t) r q c c :=
  diagonal_fragment t r q

theorem tasteChange (t : C → Prop) (yes : t u) (no : ¬ t a) :
    Shift (assessed t) u a ∧ ¬ Shift (personal t) u a := by
  have start := (atUse t (fun _ => personal t) .tasty u).mp yes
  exact ⟨⟨start,no⟩,fun h => h.2 yes⟩

theorem earlierVerdict (t : C → Prop) (yes : t u) (no : ¬ t a)
    {s : Prop} (live : s) :
    triggersRetraction (assessed t) u a s ∧ ¬ triggersRetraction (personal t) u a s := by
  obtain ⟨shift,stable⟩ := tasteChange t yes no
  exact ⟨(standingAssertion shift live).2.2,fun h => stable ⟨yes,h.2⟩⟩

theorem perspectives (t : C → Prop) (yes : t u) (no : ¬ t a) :
    assessed t u u ∧ ¬ assessed t a a ∧
    ¬ ∃ c, assessed t u c ∧ ¬ assessed t a c := by
  have h := (tasteChange t yes no).1
  exact ⟨h.1,h.2,fun ⟨_,pos,neg⟩ => neg pos⟩

def Attribution (φ : W → Prop) (w : W) (b : Prop)
    (out : W → Prop) (rel : C → W → Prop) : Claim C :=
  fun _ c => knows φ w b out (rel c)

theorem knowledgeChange {φ : W → Prop} {w : W} {b : Prop} {out : W → Prop}
    {rel : C → W → Prop} (k : knows φ w b out (rel u))
    (fresh : ∃ v, rel a v ∧ ¬φ v ∧ ¬out v) :
    φ w ∧ Shift (Attribution φ w b out rel) u a := by
  obtain ⟨fact,fail⟩ := new_alternative k fresh
  exact ⟨fact,k,fail⟩

theorem withdrawAttribution {φ : W → Prop} {w : W} {b : Prop} {out : W → Prop}
    {rel : C → W → Prop} (k : knows φ w b out (rel u))
    (fresh : ∃ v, rel a v ∧ ¬φ v ∧ ¬out v) {s : Prop} (live : s) :
    φ w ∧ triggersRetraction (Attribution φ w b out rel) u a s := by
  obtain ⟨fact,loss⟩ := knowledgeChange k fresh
  exact ⟨fact,(standingAssertion loss live).2.2⟩

theorem histories {base later φ : W → Prop} (n : narrows base later)
    (nonempty : ∃ w, later w) (settled : ∀ w, later w → φ w)
    (alternative : ∃ w, base w ∧ ¬φ w) :
    (∀ w, horizons base later w → φ w) ∧
    ¬ (∀ w, base w → φ w) ∧ ¬ (∀ w, base w → ¬ φ w) := by
  obtain ⟨now,prev⟩ := future_settled n settled alternative
  obtain ⟨w,hw⟩ := nonempty
  exact ⟨now,prev,fun bad => bad w (n.1 w hw) (settled w hw)⟩

theorem informationalLoss (info : C → W → Prop) (φ : W → Prop)
    (openAtUse : might (info u) φ)
    (learn : ∀ w, info a w ↔ info u w ∧ ¬φ w) :
    Shift (fun _ c => might (info c) φ) u a := by
  refine ⟨openAtUse,?_⟩
  rintro ⟨w,h,hφ⟩
  exact (eliminate_possibility openAtUse).2 ⟨w,(learn w).mp h,hφ⟩

theorem withdrawMight (info : C → W → Prop) (φ : W → Prop)
    (openAtUse : might (info u) φ) (learn : ∀ w, info a w ↔ info u w ∧ ¬φ w)
    {s : Prop} (live : s) :
    triggersRetraction (fun _ c => might (info c) φ) u a s :=
  (standingAssertion (informationalLoss info φ openAtUse learn) live).2.2

end Synthesis.MacFarlane
