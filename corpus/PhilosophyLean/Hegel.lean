/-!
# Hegel, Phänomenologie des Geistes, I. Die sinnliche Gewißheit

第一章第 95–97 段，GW 9, 64–65。
https://www.hegel-system.de/de/werke/03/03-01.htm
https://hegel.idealismedition.com/de

第 95 段以「现在是夜」回答「现在是什么」，把这句话写下，正午重读。
下面分别列出书写和保存的前提、正午的判断，以及现在作为非夜、又作为非日保留的两层意思。
到第 97 段，黑格尔用这里得到的普遍者来说明说出的同所意指的差别。
-/

namespace PhilosophyLean.Hegel

/-- I, ¶95, GW 9, 64. The question put to sense-certainty concerns what the now is. The answer
given as an example identifies the now with night. Its capacity to survive being written down
and kept is the premise of the trial Hegel proposes. -/
theorem keepingTheWrittenTruth :
    ∀ (S : Type) (truthOfCertainty written kept holdsWhenWritten holdsWhenKept : S → Prop), (∀ (s
      : S), (truthOfCertainty s) → (written s) → (holdsWhenWritten s)) → (∀ (s : S),
      (truthOfCertainty s) → (holdsWhenWritten s) → (kept s) → (holdsWhenKept s)) → (∀ (s : S),
      (truthOfCertainty s) → (written s) → (kept s) → (holdsWhenWritten s) ∧ (holdsWhenKept s)) := by
  intro S truthOfCertainty written kept holdsWhenWritten holdsWhenKept inscription preservation s truth putDown saved
  have first := inscription s truth putDown
  exact ⟨first,preservation s truth first saved⟩

/-- I, ¶95, GW 9, 64. Hegel describes the answer at midday as stale. The crucial premise reads
this as its failure to give what the now is, the very question to which it was the answer.
This interpretation of the rereading is explicitly assumed. -/
theorem theAnswerHasGoneStaleAtMidday :
    ∀ (S : Type) (truthOfCertainty written kept holdsWhenWritten holdsWhenKept : S → Prop)
      (nightAnswer : S), (∀ (s : S), (truthOfCertainty s) → (written s) → (holdsWhenWritten s)) →
      (∀ (s : S), (truthOfCertainty s) → (holdsWhenWritten s) → (kept s) → (holdsWhenKept s)) →
      (written nightAnswer) → (kept nightAnswer) → ¬holdsWhenKept nightAnswer → ¬truthOfCertainty
      nightAnswer := by
  intro S truthOfCertainty written kept holdsWhenWritten holdsWhenKept nightAnswer inscription preservation putDown saved stale truth
  have intact := keepingTheWrittenTruth S truthOfCertainty written kept holdsWhenWritten holdsWhenKept inscription preservation nightAnswer truth putDown saved
  exact stale intact.2

/-- I, ¶96, GW 9, 65. The step concerning day is made while it is day. Hegel attributes to the
now the same persistence against what it now is as against night. Taking each determination to
be compatible with the now yet unable to constitute its being expresses the two sides of that
account. -/
theorem theNowPersistsAgainstNightAndDay :
    ∀ (N D : Type) (canBe persistsAsNot constitutesBeing determinedByNegation : N → D → Prop) (n :
      N) (night day : D), (canBe n night) → (persistsAsNot n night) → (canBe n day) →
      (persistsAsNot n day) → (∀ (x : N) (d : D), (constitutesBeing x d) → ¬persistsAsNot x d) →
      (∀ (x : N) (d : D), (canBe x d) → (persistsAsNot x d) → (determinedByNegation x d)) →
      ¬constitutesBeing n night ∧ ¬constitutesBeing n day ∧ (determinedByNegation n night) ∧
      (determinedByNegation n day) := by
  intro N D canBe persistsAsNot constitutesBeing determinedByNegation n night day asNight notNight asDay notDay essential negative
  exact ⟨fun h => essential n night h notNight,fun h => essential n day h notDay,
    negative n night asNight notNight,negative n day asDay notDay⟩

/-- I, ¶96, GW 9, 65. Hegel brings together two clauses. What persists through negation is
neither this nor that and is equally indifferent to being this or that. The last premise
applies this account to the determinations of the now in the passage. -/
theorem theNowAsAMediatedUniversal :
    ∀ (N D : Type) (canBe persistsAsNot constitutesBeing determinedByNegation : N → D → Prop)
      (simple mediated universal : N → Prop) (n : N) (night day : D), (canBe n night) →
      (persistsAsNot n night) → (canBe n day) → (persistsAsNot n day) → (∀ (x : N) (d : D),
      (constitutesBeing x d) → ¬persistsAsNot x d) → (∀ (x : N) (d : D), (canBe x d) →
      (persistsAsNot x d) → (determinedByNegation x d)) → (simple n) → (∀ (x : N),
      (determinedByNegation x night) → (determinedByNegation x day) → (mediated x)) → (∀ (x : N),
      (simple x) → (mediated x) → ¬constitutesBeing x night → ¬constitutesBeing x day → (canBe x
      night) → (canBe x day) → (universal x)) → (mediated n) ∧ (universal n) := by
  intro N D canBe persistsAsNot constitutesBeing determinedByNegation simple mediated universal n night day asNight notNight asDay notDay essential negative stays mediation sense
  obtain ⟨nightIsNotBeing,dayIsNotBeing,withoutNight,withoutDay⟩ := theNowPersistsAgainstNightAndDay N D canBe persistsAsNot constitutesBeing determinedByNegation n night day asNight notNight asDay notDay essential negative
  have throughOther := mediation n withoutNight withoutDay
  exact ⟨throughOther,sense n stays throughOther nightIsNotBeing dayIsNotBeing asNight asDay⟩

/-- I, ¶97, GW 9, 65. Hegel takes language here to express the universal exhibited in the
inquiry into sense-certainty. The premise about what is said belongs to his account of these
expressions. The distinction concerns the content said and the singular as meant. -/
theorem sayingThisAndMeaningTheSingular :
    ∀ (U C : Type) (says means : U → C → Prop) (universal singularAsMeant : C → Prop), (∀ (u : U)
      (c : C), (says u c) → (universal c)) → (∀ (u : U) (c : C), (means u c) → (singularAsMeant c)
      → ¬universal c) → (∀ (u : U) (c : C), (means u c) → (singularAsMeant c) → (∃ (d : C), (says
      u d)) → ¬says u c ∧ (∃ (d : C), (says u d) ∧ (universal d) ∧ d ≠ c)) := by
  intro U C says means universal singularAsMeant speech intention u c intended singular spoken
  obtain ⟨d,word⟩ := spoken
  have general := speech u d word
  have particular := intention u c intended singular
  refine ⟨fun h => particular (speech u c h),d,word,general,?_⟩
  intro same
  exact particular (same ▸ general)

end PhilosophyLean.Hegel
