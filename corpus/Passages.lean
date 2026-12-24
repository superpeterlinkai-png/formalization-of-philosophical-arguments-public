import PhilosophyLean

/-!
Arguments in their order of presentation. Each namespace uses the terms of
one passage. Explicit interpretive hypotheses are readings
for which the proof itself supplies no textual warrant.
-/

namespace Passages

namespace Kant
/- KpV §6, AA 5:30.21–35. Both answers concern the speaker. The threat
changes what love of life favours. The second answer concerns his own
capacity, even when he will make no prediction. -/
variable {Person Occasion Act : Type}
structure Testimony (Person Occasion Act : Type) where
  consciousOfDuty : Person → Occasion → Act → Prop
  judgesCan : Person → Occasion → Act → Prop
  predicts : Person → Occasion → Act → Prop
  favoursSurvival : Occasion → Act → Prop
  -- The interpretive step in Kant's concluding sentence.
  practicalJudgment : ∀ i t a, consciousOfDuty i t a → judgesCan i t a

theorem threatenedWitness (w : Testimony Person Occasion Act)
    (i : Person) (first second : Occasion) (abstain refuse : Act)
    (earlier : w.favoursSurvival first abstain)
    (threat : ¬ w.favoursSurvival second refuse)
    (aware : w.consciousOfDuty i second refuse)
    (hesitates : ¬ w.predicts i second refuse) :
    w.judgesCan i second refuse ∧ ¬ w.predicts i second refuse ∧
    ¬ (∀ t a, w.judgesCan i t a → w.favoursSurvival t a) ∧
    (first, abstain) ≠ (second, refuse) := by
  have can := w.practicalJudgment i second refuse aware
  refine ⟨can, hesitates, fun rule => threat (rule _ _ can), ?_⟩
  intro eq
  cases eq
  exact threat earlier

/- KU §§56–57. Streiten requires some ground for demanding that others
agree. Disputieren requires a proof from a determinate concept. The latter
requirement is what the thesis excludes in this reconstruction. -/
theorem dispute {Ground : Type} (common determinable : Ground → Prop)
    (argue : ∃ g, common g) (proof : Prop)
    (wouldDecide : ∀ g, common g → determinable g → proof)
    (taste : ¬ proof) : ∃ g, common g ∧ ¬ determinable g := by
  obtain ⟨g, h⟩ := argue
  exact ⟨g, h, fun d => taste (wouldDecide g h d)⟩
end Kant

namespace Projection
/- TLP 4.013–4.0141. The given rule projects music into notation.
An admissible notation must let the musician read the work back.
A groove supplies the work to which the same rule can be applied.
The projected inscriptions are kept distinct from individual manuscripts. -/
variable {Score Work Groove : Type}
structure Practice (Score Work Groove : Type) where
  read : Score → Work
  play : Groove → Work
  write : Work → Score
  record : Score → Groove
  readBack : ∀ w, read (write w) = w
  translation : ∀ s, play (record s) = read s

def transcribe (p : Practice Score Work Groove) (g : Groove) := p.write (p.play g)

theorem fromGroove (p : Practice Score Work Groove) (g : Groove) :
    p.read (transcribe p g) = p.play g := p.readBack _

theorem returnToNotation (p : Practice Score Work Groove) (s : Score) :
    transcribe p (p.record s) = p.write (p.read s) ∧
    p.read (transcribe p (p.record s)) = p.read s := by
  exact ⟨congrArg p.write (p.translation s), (fromGroove _ _).trans (p.translation s)⟩

-- Exact recovery is a further editorial demand. Specify its domain.
theorem exactOnProjected (p : Practice Score Work Groove) (s : Score) :
    transcribe p (p.record s) = s ↔ ∃ w, p.write w = s := by
  constructor
  · exact fun h => ⟨p.read s, (returnToNotation p s).1.symm.trans h⟩
  · rintro ⟨w,rfl⟩
    exact (returnToNotation p _).1.trans (congrArg p.write (p.readBack w))
end Projection

namespace Carnap
/- Aufbau §181, pp. 256–258. Start from what interlocutors jointly
recognise. A conflict among claims can make the arithmetical sentence a
participant in the dispute. Either sign of dependence counts. -/
open PhilosophyLean.Aufbau.Boundary
variable {Claim : Type}
def bearing (confirms conflicts : (Claim → Prop) → Claim → Prop)
    (P : Claim → Prop) (x : Claim) := confirms P x ∨ conflicts P x

theorem appleAdmission (common : Claim → Prop)
    (confirms conflicts : (Claim → Prop) → Claim → Prop)
    (mine yours total sum : Claim)
    (m : common mine) (y : common yours) (t : common total)
    (clash : conflicts (fun c => c = mine ∨ c = yours ∨ c = total) sum) :
    InField common (bearing confirms conflicts) sum := by
  apply InField.join (P := fun c => c = mine ∨ c = yours ∨ c = total) (Or.inr clash)
  intro c h
  rcases h with rfl | rfl | rfl
  · exact .base m
  · exact .base y
  · exact .base t

-- The closure operation does not test whether an admitted claim is true.
theorem extendByConflict {common : Claim → Prop}
    {pos neg : (Claim → Prop) → Claim → Prop} {P : Claim → Prop}
    {claim : Claim} (previous : ∀ q, P q → InField common (bearing pos neg) q)
    (connection : neg P claim) : InField common (bearing pos neg) claim :=
  .join (.inr connection) previous
end Carnap

namespace SellarsReading
/- Brandom, ch. 7, pp. 243–244. A token illustrates a type in its home
language. Choosing the norms relevant to this use of dot quotation fixes
which other types count. The transition labels here express prescriptions. -/
variable {Token Expression Transition : Type}
def fallsUnder (kind : Token → Expression)
    (norm : Expression → Transition → Prop) (relevant : Transition → Prop)
    (exampleToken : Token) (e : Expression) :=
  ∀ t, relevant t → (norm e t ↔ norm (kind exampleToken) t)

theorem exchangeIllustration (kind : Token → Expression)
    (norm : Expression → Transition → Prop) (relevant : Transition → Prop)
    (a b : Token) (sameOffice : fallsUnder kind norm relevant a (kind b)) :
    ∀ e, fallsUnder kind norm relevant a e ↔ fallsUnder kind norm relevant b e := by
  intro e
  exact ⟨fun f t h => (f t h).trans (sameOffice t h).symm,
         fun f t h => (f t h).trans (sameOffice t h)⟩
end SellarsReading

namespace VirtualSelves
/- Velleman, pp. 11, 15, 19–21. One mind animates two bodies. A
self-conception is indexed to the creature whose life is intelligible to
the player under that conception. Appearance alone implies no trait. -/
variable {Mind Body Trait : Type}
structure SelfView (Mind Body Trait : Type) where
  mind : Mind
  body : Body
  avows : Trait → Prop

def expresses (s : SelfView Mind Body Trait) (m : Mind) (b : Body) (t : Trait) :=
  s.mind = m ∧ s.body = b ∧ s.avows t

theorem indexAvowal (avatar embodied : SelfView Mind Body Trait)
    (oneMind : avatar.mind = embodied.mind)
    (bodies : avatar.body ≠ embodied.body) (shy : Trait) (said : avatar.avows shy) :
    expresses avatar embodied.mind avatar.body shy ∧
    ¬ expresses embodied embodied.mind avatar.body shy ∧ avatar ≠ embodied := by
  exact ⟨⟨oneMind,rfl,said⟩, fun h => bodies h.2.1.symm,
    fun eq => bodies (congrArg SelfView.body eq)⟩
end VirtualSelves

namespace Taste
/- MacFarlane, pp. 13–14 and 21–23. The fish sticks still taste the same.
It is the earlier utterance the speaker withdraws. Carry the food's flavour
at the time of use through both assessments of that very utterance. -/
variable {Time Food Flavour : Type}

def accepts (flavour : Food → Time → Flavour) (palate : Time → Flavour → Prop)
    (food : Food) (uttered assessed : Time) := palate assessed (flavour food uttered)

theorem withdrawEarlier (flavour : Food → Time → Flavour) (palate : Time → Flavour → Prop)
    (food : Food) (early late : Time)
    (unchanged : flavour food early = flavour food late)
    (thenLiked : palate early (flavour food early))
    (nowDisliked : ¬ palate late (flavour food late)) :
    accepts flavour palate food early early ∧
    ¬ accepts flavour palate food early late ∧
    ¬ ∃ verdict : Prop, ∀ atTime, accepts flavour palate food early atTime ↔ verdict := by
  have later : ¬ accepts flavour palate food early late := by
    unfold accepts
    rw [unchanged]
    exact nowDisliked
  refine ⟨thenLiked, later, ?_⟩
  rintro ⟨_, h⟩
  exact later ((h late).mpr ((h early).mp thenLiked))

end Taste

namespace Evidence
/- Weatherson, §9.7. Bird's case starts with an inference from A to B.
Later the subject remembers B, forgets A and learns C. Keep the historical
basis of B distinct from the grounds currently available for B and C.
The restriction on available reasons below is an interpretive assumption. -/
variable {Claim : Type}

theorem rememberedConclusion (knows inferred basic : Claim → Prop)
    (a b c : Claim) (history : inferred b)
    (forgot : ¬ knows a) (retained : knows b) (learned : knows c)
    (groundKnown : ∀ p, basic p → knows p)
    (groundsForFirstConjunct : ∃ p, basic p ∧ (p = a ∨ p = b)) :
    (knows b ∧ knows c) ∧ basic b ∧ ¬ (∀ p, basic p → ¬ inferred p) := by
  obtain ⟨p, hp, casesForB⟩ := groundsForFirstConjunct
  have base : basic b := by
    rcases casesForB with rfl | rfl
    · exact (forgot (groundKnown p hp)).elim
    · exact hp
  exact ⟨⟨retained, learned⟩, base, fun h => h b base history⟩

-- The choice of grounds matters. State what the argument licenses when
-- there may also be independent grounds, without listing them in advance.
theorem openGrounds (knows basic supportsB : Claim → Prop)
    (a : Claim) (forgot : ¬ knows a) (groundKnown : ∀ p, basic p → knows p)
    (grounds : ∃ p, basic p ∧ supportsB p) :
    ∃ p, p ≠ a ∧ basic p ∧ supportsB p := by
  obtain ⟨p, hp, rel⟩ := grounds
  exact ⟨p, fun eq => forgot (eq ▸ groundKnown p hp), hp, rel⟩

end Evidence
end Passages
