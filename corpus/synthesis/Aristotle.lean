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

-- VIII.2–3. L indexes the lives of the persons in the argument.
structure Fellowship (L : Type) where
  friends : L → L → Prop
  excellent : L → L → Prop
  wishesGood : L → L → Prop
  onAccountOfOther : L → L → Prop
  awareOfReturn : L → L → Prop
  personal : ∀ x y, excellent x y → friends x y ∧
    onAccountOfOther x y ∧ onAccountOfOther y x
  reciprocity : ∀ x y, friends x y → wishesGood x y ∧ wishesGood y x ∧
    awareOfReturn x y ∧ awareOfReturn y x

theorem reciprocalCare (f : Fellowship L) (x y : L) (h : f.excellent x y) :
    (f.wishesGood x y ∧ f.onAccountOfOther x y ∧ f.awareOfReturn x y) ∧
    (f.wishesGood y x ∧ f.onAccountOfOther y x ∧ f.awareOfReturn y x) := by
  obtain ⟨friends,xy,yx⟩ := f.personal x y h
  obtain ⟨a,b,c,d⟩ := f.reciprocity x y friends
  exact ⟨⟨a,xy,c⟩,b,yx,d⟩

-- IX.9, 1170a. Restrict the argument about awareness to the perceptual
-- and thinking activity presently exercised, not the entirety of a life.
structure Awareness (e : Ends E) (a : FunctionAccount e L V) where
  thinksOrPerceives : L → V → Prop
  aware : L → V → Prop
  awareOfLiving : L → Prop
  fineLife : L → Prop
  enjoysLiving : L → Prop
  prizesLiving : L → Prop
  exercise : ∀ x v, a.acts x .reason v → a.best v → thinksOrPerceives x v
  reflexive : ∀ x v, thinksOrPerceives x v → aware x v
  living : ∀ x v, thinksOrPerceives x v → aware x v → awareOfLiving x
  pleasure : ∀ x, fineLife x → awareOfLiving x → enjoysLiving x
  desirable : ∀ x, fineLife x → enjoysLiving x → prizesLiving x

variable {e : Ends E} {a : FunctionAccount e L V}

theorem awareOfActivity (b : Awareness e a) (x : L) (h : a.attains x e.happiness) :
    ∃ v, a.acts x .reason v ∧ b.aware x v ∧ b.awareOfLiving x := by
  obtain ⟨_,v,act,best⟩ := excellentActivity e a x h
  have occurs := b.exercise x v act best
  have own := b.reflexive x v occurs
  exact ⟨v,act,own,b.living x v occurs own⟩

theorem ownLife (b : Awareness e a) (x : L) (h : a.attains x e.happiness)
    (good : b.fineLife x) : b.enjoysLiving x ∧ b.prizesLiving x := by
  obtain ⟨_,_,_,live⟩ := awareOfActivity b x h
  have pleasant := b.pleasure x good live
  exact ⟨pleasant,b.desirable x good pleasant⟩

-- IX.9. A desirable good is specified by its kind. No friend is selected
-- or assumed to exist until the argument from lack is applied.
structure Needs (f : Fellowship L) (b : Awareness e a) (G : Type) where
  goodFriends : G
  wanted : L → G → Prop
  has : L → G → Prop
  lacks : L → G → Prop
  friendAsSelf : ∀ x, b.fineLife x → b.prizesLiving x → wanted x goodFriends
  deficiency : ∀ x g, wanted x g → ¬ has x g → lacks x g
  sufficient : ∀ x g, a.attains x e.happiness → ¬ lacks x g
  friendsPresent : ∀ x, has x goodFriends ↔ ∃ y, y ≠ x ∧ f.excellent x y

variable {f : Fellowship L} {b : Awareness e a} {G : Type}

theorem needsFriends (n : Needs f b G) (x : L)
    (h : a.attains x e.happiness) (good : b.fineLife x) :
    n.wanted x n.goodFriends ∧ ∃ y, y ≠ x ∧ f.excellent x y := by
  have wish := n.friendAsSelf x good (ownLife b x h good).2
  refine ⟨wish,(n.friendsPresent x).mp ?_⟩
  exact Classical.byContradiction fun missing =>
    n.sufficient x _ h (n.deficiency x _ wish missing)

-- IX.12 states an aim. Actual sharing is treated separately in IX.9.
theorem seekSharedLife (n : Needs f b G)
    (wantsAwareness seeksCompany : L → L → Prop)
    (asSelf : ∀ x y, f.excellent x y → b.prizesLiving x → wantsAwareness x y)
    (joint : ∀ x y, wantsAwareness x y → seeksCompany x y)
    (x : L) (h : a.attains x e.happiness) (good : b.fineLife x) :
    ∃ y, y ≠ x ∧ f.excellent x y ∧ f.onAccountOfOther x y ∧ f.onAccountOfOther y x ∧
      wantsAwareness x y ∧ seeksCompany x y := by
  obtain ⟨_,y,diff,friend⟩ := needsFriends n x h good
  obtain ⟨⟨_,xy,_⟩,_,yx,_⟩ := reciprocalCare f x y friend
  have wish := asSelf x y friend (ownLife b x h good).2
  exact ⟨y,diff,friend,xy,yx,wish,joint x y wish⟩

theorem sharingThought (f : Fellowship L)
    (livesWith sharesSpeech sharesThought : L → L → Prop)
    (human : ∀ x y, livesWith x y → sharesSpeech x y ∧ sharesThought x y)
    (x y : L) (h : f.excellent x y) (together : livesWith x y) :
    f.awareOfReturn x y ∧ f.awareOfReturn y x ∧ sharesSpeech x y ∧ sharesThought x y := by
  obtain ⟨⟨_,_,xy⟩,_,_,yx⟩ := reciprocalCare f x y h
  exact ⟨xy,yx,human x y together⟩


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
