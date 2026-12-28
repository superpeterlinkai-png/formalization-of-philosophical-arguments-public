import chapters.Aristotle

namespace Synthesis.Aristotle
open Roundtrip.Aristotle
set_option autoImplicit false

variable {E L V X : Type}

-- F includes indirect "for the sake of" relations among the ends considered.
structure Ends (E : Type) where
  forSake : E → E → Prop
  chosen : E → Prop
  happiness : E
  own : chosen happiness
  finality : Terminal forSake happiness
  ordered : ∀ x, Reaches forSake x happiness

def Complete (e : Ends E) (x : E) :=
  e.chosen x ∧ Terminal e.forSake x

theorem finalEnd (e : Ends E) :
    ∀ x, Complete e x ↔ x = e.happiness :=
  ultimateEnd e.forSake e.chosen e.happiness e.own e.finality e.ordered

theorem chosenAlsoForHappiness (e : Ends E) (x : E)
    (intrinsic : e.chosen x) (other : x ≠ e.happiness) :
    e.forSake x e.happiness ∧ ¬ Terminal e.forSake x :=
  ⟨(e.ordered x).resolve_left other,fun stop => other ((finalEnd e x).mp ⟨intrinsic,stop⟩)⟩

inductive LifeKind where
  | nutrition
  | perception
  | reason

theorem humanFunction (work : LifeKind) (shared : LifeKind → Prop)
    (proper : ¬ shared work) (plants : shared .nutrition) (animals : shared .perception) :
    work = .reason := by
  cases work with
  | nutrition => exact False.elim (proper plants)
  | perception => exact False.elim (proper animals)
  | reason => rfl

-- "attains" concerns the complete good. The text treats a whole life as a condition.
structure FunctionAccount (e : Ends E) (L V : Type) where
  work : LifeKind
  shared : LifeKind → Prop
  proper : ¬ shared work
  plants : shared .nutrition
  animals : shared .perception
  attains : L → E → Prop
  well : L → LifeKind → Prop
  whole : L → Prop
  acts : L → LifeKind → V → Prop
  best : V → Prop
  achievement : ∀ l x, Complete e x → attains l x → well l work
  excellence : ∀ l, well l work → ∃ v, acts l work v ∧ best v
  life : ∀ l, attains l e.happiness → whole l

theorem excellentActivity (e : Ends E) (a : FunctionAccount e L V)
    (l : L) (happy : a.attains l e.happiness) :
    a.whole l ∧ ∃ v, a.acts l .reason v ∧ a.best v := by
  have w := humanFunction a.work a.shared a.proper a.plants a.animals
  have good := a.achievement l e.happiness ((finalEnd e _).mpr rfl) happy
  have acts := a.excellence l good
  rw [w] at acts
  exact ⟨a.life l happy,acts⟩

theorem possessionAlone (e : Ends E) (a : FunctionAccount e L V)
    (l : L) (has : L → V → Prop)
    (possesses : ∃ v, has l v)
    (inactive : ¬ ∃ v, a.acts l .reason v) :
    (∃ v, has l v) ∧ ¬ a.attains l e.happiness := by
  refine ⟨possesses,?_⟩
  intro happy
  obtain ⟨v,act,_⟩ := (excellentActivity e a l happy).2
  exact inactive ⟨v,act⟩

-- X indexes actions together with their agents and occasions.
structure Choice (X : Type) where
  well : X → Prop
  knows : X → Prop
  forItself : X → Prop
  stable : X → Prop
  chooses : X → Prop
  voluntary : X → Prop
  deliberated : X → Prop
  upToUs : X → Prop
  character : ∀ x, well x → knows x ∧ chooses x ∧ forItself x ∧ stable x
  voluntaryChoice : ∀ x, chooses x → voluntary x
  desired : ∀ x, chooses x → deliberated x ∧ upToUs x

theorem doingJustly (c : Choice X) (x : X) (justly : c.well x) :
    c.knows x ∧ c.chooses x ∧ c.forItself x ∧ c.stable x ∧
    c.voluntary x ∧ c.deliberated x ∧ c.upToUs x := by
  obtain ⟨knows,chosen,own,stable⟩ := c.character x justly
  exact ⟨knows,chosen,own,stable,c.voluntaryChoice x chosen,c.desired x chosen⟩

theorem practicalSuccess (c : Choice X)
    (rightDesire trueThought sameObject : X → Prop)
    (goodChoice : ∀ x, c.well x → c.chooses x →
      rightDesire x ∧ trueThought x ∧ sameObject x)
    (x : X) (justly : c.well x) :
    c.upToUs x ∧ c.deliberated x ∧ rightDesire x ∧ trueThought x ∧ sameObject x := by
  obtain ⟨_,chosen,_,_,_,thought,power⟩ := doingJustly c x justly
  exact ⟨power,thought,goodChoice x justly chosen⟩

theorem endsAndMeans (c : Choice X)
    (rightDesire trueThought sameObject : X → Prop)
    (goodChoice : ∀ x, c.well x → c.chooses x →
      rightDesire x ∧ trueThought x ∧ sameObject x)
    (virtue prudence rightEnd rightMeans : X → Prop)
    (strict : ∀ x, c.well x → virtue x)
    (joined : ∀ x, virtue x → prudence x)
    (aim : ∀ x, c.well x → virtue x → rightEnd x)
    (means : ∀ x, c.well x → prudence x → rightMeans x)
    (x : X) (justly : c.well x) :
    virtue x ∧ prudence x ∧ rightEnd x ∧ rightMeans x ∧
      rightDesire x ∧ trueThought x ∧ sameObject x := by
  have v := strict x justly
  have p := joined x v
  exact ⟨v,p,aim x justly v,means x justly p,
    (practicalSuccess c rightDesire trueThought sameObject goodChoice x justly).2.2⟩

-- Book X. Only the reading of complete happiness invoking the highest excellence.
theorem contemplation (e : Ends E) (a : FunctionAccount e L V)
    (intellectual : V → Prop) (contemplates : L → Prop)
    (highest : ∀ v, a.best v → intellectual v)
    (activity : ∀ l v, intellectual v → a.acts l .reason v → contemplates l)
    (l : L) (happy : a.attains l e.happiness) :
    a.whole l ∧ contemplates l := by
  obtain ⟨whole,v,acts,excellent⟩ := excellentActivity e a l happy
  exact ⟨whole,activity l v (highest v excellent) acts⟩

theorem conditionsOfContemplation (e : Ends E) (a : FunctionAccount e L V)
    (intellectual : V → Prop) (contemplates : L → Prop)
    (highest : ∀ v, a.best v → intellectual v)
    (activity : ∀ l v, intellectual v → a.acts l .reason v → contemplates l)
    (health provision : L → Prop)
    (human : ∀ l, contemplates l → health l ∧ provision l)
    (l : L) (happy : a.attains l e.happiness) :
    a.whole l ∧ contemplates l ∧ health l ∧ provision l := by
  obtain ⟨whole,study⟩ := contemplation e a intellectual contemplates highest activity l happy
  exact ⟨whole,study,human l study⟩

end Synthesis.Aristotle
