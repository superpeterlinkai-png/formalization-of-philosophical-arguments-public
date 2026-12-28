import chapters.Daodejing

namespace Synthesis.Daodejing
open Roundtrip.Daodejing

/- “始” and “母” as uses, after Wang Bi's note on chapter 1. -/
theorem beginningAndMother {Role Source : Type} (begin mother : Role) (dark : Source)
    (fromOrigin : Role → Source → Prop) (atStart : Role → Prop)
    (a : fromOrigin begin dark) (b : fromOrigin mother dark)
    (first : atStart begin) (later : ¬ atStart mother) :
    (∃ o, fromOrigin begin o ∧ fromOrigin mother o) ∧ begin ≠ mother :=
  oneOriginDifferentOffices Role Source begin mother dark fromOrigin atStart a b first later

/- Wang Bi, chapters 10 and 51. Each predicate keeps its argument x,
   the same thing through generating, sustaining and growing. -/
structure Nurture (X : Type) where
  blocks : X → Prop
  constrains : X → Prop
  arises : X → Prop
  fares : X → Prop
  credit : X → Prop
  relies : X → Prop
  matures : X → Prop
  mastered : X → Prop

variable {X : Type} (a : Nurture X)

def unhindered (x : X) := ¬ (a.blocks x ∨ a.constrains x)

theorem selfDevelopment
    (birth : ∀ x, ¬ a.blocks x → a.arises x)
    (sustenance : ∀ x, ¬ a.constrains x → a.fares x) :
    ∀ x, unhindered a x → a.arises x ∧ a.fares x :=
  bornAndSustained X a.blocks a.constrains a.arises a.fares birth sustenance

theorem noClaim
    (birth : ∀ x, ¬ a.blocks x → a.arises x)
    (sustenance : ∀ x, ¬ a.constrains x → a.fares x)
    (own : ∀ x, a.arises x → ¬ a.credit x)
    (rely : ∀ x, a.fares x → ¬ a.relies x) :
    ∀ x, unhindered a x →
      (a.arises x ∧ ¬ a.credit x) ∧ (a.fares x ∧ ¬ a.relies x) := by
  intro x free
  obtain ⟨born, helped⟩ := selfDevelopment a birth sustenance x free
  exact ⟨⟨born,own x born⟩, ⟨helped,rely x helped⟩⟩

def threeClauses (x : X) :=
  (a.arises x ∧ ¬ a.credit x) ∧ (a.fares x ∧ ¬ a.relies x) ∧
  (a.matures x ∧ ¬ a.mastered x)

theorem growthWithoutMastery
    (birth : ∀ x, ¬ a.blocks x → a.arises x)
    (sustenance : ∀ x, ¬ a.constrains x → a.fares x)
    (own : ∀ x, a.arises x → ¬ a.credit x)
    (rely : ∀ x, a.fares x → ¬ a.relies x)
    (grow : ∀ x, a.matures x → ¬ a.mastered x) :
    ∀ x, unhindered a x → a.matures x → threeClauses a x := by
  intro x free mature
  obtain ⟨first, second⟩ := noClaim a birth sustenance own rely x free
  exact ⟨first,second,mature,grow x mature⟩

/- Chapter 16: what returns, and what the observer grasps. -/
structure Return (X Root : Type) where
  toRoot : X → Root → Prop
  quiet : X → Prop
  restored : X → Prop
  constant : X → Prop
  returns : ∀ x, ∃ y, toRoot x y
  still : ∀ x y, toRoot x y → quiet x
  mandate : ∀ x, quiet x → restored x
  regular : ∀ x, restored x → constant x

variable {Root : Type} (r : Return X Root)

theorem eachRoot : ∀ x, ∃ y, r.toRoot x y ∧ r.constant x := by
  intro x
  obtain ⟨y,h,_,_,c⟩ := returningToEachRoot X Root r.toRoot r.quiet r.restored r.constant
    r.returns r.still r.mandate r.regular x
  exact ⟨y,h,c⟩

theorem constancyOfReturn : ∀ x, r.constant x := by
  intro x
  obtain ⟨_,_,h⟩ := eachRoot r x
  exact h

theorem knowingAndIncluding {K : Prop} (allows : X → Prop)
    (includes : K → ∀ x, r.constant x → allows x) :
    K → ∀ x, allows x := by
  intro k x
  exact includes k x (constancyOfReturn r x)

theorem reachOfImpartiality {K F W H D L : Prop} (allows : X → Prop)
    (includes : K → ∀ x, r.constant x → allows x)
    (fair : (∀ x, allows x) → F) (whole : F → W) (heaven : W → H)
    (way : H → D) (lasts : D → L) :
    K → (¬ ∃ x, ¬ allows x) ∧ F ∧ L := by
  intro k
  have all := knowingAndIncluding r allows includes
  exact ⟨fun ⟨x,miss⟩ => miss (all k x), knowingConstancy K (∀ x, allows x) F W H D L all fair
    whole heaven way lasts k⟩

/- The answer to an incipient desire in 37 applies inside that branch. -/
theorem plainnessWhenDesireStirs {G : Type} (guard changes wants stills : G → Prop)
    (transform : ∀ g, guard g → changes g)
    (settle : ∀ g, changes g ∧ wants g → stills g) :
    ∀ g, guard g → changes g ∧ (wants g → stills g) :=
  fun g keeps => ⟨transform g keeps,fun w => settle g ⟨transform g keeps,w⟩⟩

theorem settledOfItself {G : Type} (guard changes wants stills calm quiet settled : G → Prop)
    (transform : ∀ g, guard g → changes g)
    (settle : ∀ g, changes g ∧ wants g → stills g)
    (plain : ∀ g, stills g → calm g)
    (peace : ∀ g, calm g → quiet g) (order : ∀ g, quiet g → settled g) :
    ∀ g, guard g → changes g ∧ (wants g → stills g ∧ calm g ∧ quiet g ∧ settled g) := by
  intro g keeps
  obtain ⟨t,ifStirs⟩ := plainnessWhenDesireStirs guard changes wants stills transform settle g keeps
  refine ⟨t,?_⟩
  intro w
  have p := ifStirs w
  have c := plain g p
  have q := peace g c
  exact ⟨p,c,q,order g q⟩

end Synthesis.Daodejing
