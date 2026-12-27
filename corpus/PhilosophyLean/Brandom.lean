/-!
# Robert B. Brandom, From Empiricism to Expressivism
Harvard University Press, 2014. Author’s first pages. Add twelve to the printed page number.
https://sites.pitt.edu/~rbrandom/Texts/From_Empiricism_to_Expressivism.pdf
Brandom reconstructs Sellars, develops some of his views and argues against others.
In the arguments below the hypotheses include any further conditions used in the derivations.
-/

namespace PhilosophyLean.Brandom

/-- Ch. 1, pp. 30–31, 56–59, 62. Sellars qualifies the maxim in EPM §41. On page 62 Brandom
interprets final ontological authority in terms of reference, allowing complex scientific
designations. The proof restricts both vocabularies to singular designations. -/
theorem referenceInTheScientificImage :
    ∀ (M S O : Type) (manifest : M → O → Prop) (scientific : S → O → Prop), (∀ (m : M) (x y : O),
      (manifest m x) → (manifest m y) → x = y) → (∀ (s : S) (x y : O), (scientific s x) →
      (scientific s y) → x = y) → ((∀ (m : M) (x : O), (manifest m x) → (∃ (s : S), (scientific s
      x))) ↔ (∀ (m : M), (∃ (x : O), (manifest m x)) → (∃ (s : S), ∀ (x : O), (manifest m x) ↔
      (scientific s x)))) := by
  intro M S O manifest scientific uniqueM uniqueS
  constructor
  · rintro cover m ⟨x,mx⟩
    obtain ⟨s,sx⟩ := cover m x mx
    refine ⟨s,fun y => ⟨?_,?_⟩⟩
    · intro my
      exact (uniqueM m x y mx my) ▸ sx
    · intro sy
      exact (uniqueS s x y sx sy) ▸ mx
  · intro same m x mx
    obtain ⟨s,e⟩ := same m ⟨x,mx⟩
    exact ⟨s,(e x).mp mx⟩

/-- Ch. 1, pp. 59–62. Brandom endorses realism about theoretical entities. He considers the
converse of instrumentalism on page 61 precisely to show why it would be a disastrous addition
to that realism. -/
theorem realityOfObservables :
    ∀ (T O : Type) (refers : T → O → Prop) (reporting purelyTheoretical : T → Prop), (∀ (t : T),
      (purelyTheoretical t) → ¬reporting t) → ((∀ (t : T) (x : O), (refers t x) →
      (purelyTheoretical t)) → (∀ (x : O), ¬(∃ (t : T), (reporting t) ∧ (refers t x)))) ∧ ((∃ (t :
      T) (x : O), (purelyTheoretical t) ∧ (refers t x)) → ¬(∀ (t : T) (x : O), (refers t x) →
      (reporting t))) := by
  intro T O refers reporting theoretical only
  constructor
  · rintro restrict x ⟨t,report,ref⟩
    exact only t (restrict t x ref) report
  · rintro ⟨t,x,indirect,ref⟩ restrict
    exact only t indirect (restrict t x ref)

/-- Ch. 2, pp. 100–103, 107, 116. The inferential roles are those on page 102. Taking up a
commitment makes the observer answerable for it. Being able to cite a reason is compatible
with the immediate elicitation of the report. -/
theorem answerableForTheRedClaim :
    ∀ (A C : Type) (reports endorses answerable : A → C → Prop) (supports offersReason : A → C → C
      → Prop) (red scarlet colored : C) (observer : A), (∀ (a : A) (p : C), (reports a p) →
      (endorses a p)) → (∀ (a : A) (p : C), (endorses a p) → (answerable a p)) → (∀ (a : A) (p q :
      C), (endorses a p) → (supports a p q) → (offersReason a p q)) → (reports observer red) →
      (supports observer scarlet red) → (supports observer red colored) → (endorses observer red)
      ∧ (offersReason observer red colored) ∧ ((answerable observer red) ∧ (∃ (r : C), (supports
      observer r red))) := by
  intro A C reports endorses answerable supports offers red scarlet colored observer report force use r incoming outgoing
  have e := report observer red r
  exact ⟨e,use observer red colored e outgoing,force observer red e,scarlet,incoming⟩

/-- Ch. 2, pp. 100–103. The reporting capacity here requires the speaker’s own mastery of a
specified consequence of “red”. Bystanders can still rely on what the parrot does. -/
theorem parrotAndRedObserver :
    ∀ (A S C : Type) (uttersRed : A → S → Prop) (takesToFollow : A → C → C → Prop) (canReport : A
      → C → Prop) (red colored : C) (parrot observer : A), (∀ (s : S), (uttersRed parrot s) ↔
      (uttersRed observer s)) → (∀ (a : A), (canReport a red) → (takesToFollow a red colored)) →
      (canReport observer red) → ¬takesToFollow parrot red colored → (takesToFollow observer red
      colored) ∧ ¬canReport parrot red ∧ (∃ (a b : A), (∀ (s : S), (uttersRed a s) ↔ (uttersRed b
      s)) ∧ (canReport a red) ∧ ¬canReport b red) := by
  intro A S C utters follows reports red colored parrot observer same requires obs bird
  have lacks : ¬reports parrot red := fun h => bird (requires parrot h)
  exact ⟨requires observer obs,lacks,observer,parrot,fun s => (same s).symm,obs,lacks⟩

/-- Ch. 2, pp. 102–103, 107–108. Brandom explicitly distinguishes evincing from reporting the
disposition. Only commitments of this very utterance are being counted. -/
theorem evincingWithoutReporting :
    ∀ (U C : Type) (endorses reports evincesDispositionTo : U → C → Prop) (looksGreen : U → Prop)
      (disposedTo : C → C) (green : C), (∀ (u : U) (p : C), (reports u p) → (endorses u p)) → (∀
      (u : U), (looksGreen u) → (evincesDispositionTo u green) ∧ ¬endorses u green ∧ ¬(endorses u
      ((disposedTo green)))) → (∀ (u : U), (looksGreen u) → (evincesDispositionTo u green) ∧
      ¬reports u green ∧ ¬(reports u ((disposedTo green)))) := by
  intro U C endorses reports evinces looks disposedTo green force expression u l
  obtain ⟨ev,g,d⟩ := expression u l
  exact ⟨ev,fun r => g (force u green r),fun r => d (force u (disposedTo green) r)⟩

/-- Ch. 3, pp. 141–142. Brandom’s exception list supplies obstructions. It is left open
whether some other added circumstance could also undermine the inference. -/
theorem chestnutsAndImmatureTrees :
    ∀ (H : Type) (immature blighted bearsStillFollows : H → Prop), (∀ (h : H), (immature h) →
      ¬bearsStillFollows h) → (∀ (h : H), (blighted h) → ¬bearsStillFollows h) → (∀ (h : H),
      (bearsStillFollows h) → ¬immature h ∧ ¬blighted h) ∧ (∀ (keep : H → Prop), (∀ (h : H), (keep
      h) → (bearsStillFollows h)) → ¬(∃ (h : H), (keep h) ∧ ((immature h) ∨ (blighted h)))) := by
  intro H immature blighted bears young sick
  have safe : ∀ h, bears h → ¬immature h ∧ ¬blighted h :=
    fun h b => ⟨fun y => young h y b,fun s => sick h s b⟩
  refine ⟨safe,?_⟩
  rintro keep good ⟨h,k,blocked⟩
  have pair := safe h (good h k)
  exact blocked.elim pair.1 pair.2

/-- Ch. 4, pp. 162–163. The material of the coin is fixed through the change of location. This
is the counterfactual that the accidental pocket generalization does not support. -/
theorem addingTheSilverCoin :
    ∀ (C : Type) (before after copper silver : C → Prop) (coin : C), (∀ (c : C), (before c) →
      (copper c)) → (∀ (c : C), (after c) ↔ (before c) ∨ c = coin) → (silver coin) → (∀ (c : C),
      (silver c) → ¬copper c) → ¬before coin ∧ (∃ (c : C), (after c) ∧ ¬copper c) ∧ ¬(∀ (c : C),
      (after c) → (copper c)) := by
  intro C before after copper silver coin all add s excludes
  have n := excludes coin s
  have h := (add coin).mpr (.inr rfl)
  exact ⟨fun b => n (all coin b),⟨coin,h,n⟩,fun every => n (every coin h)⟩

/-- Ch. 4, pp. 169–171. This spells out the reach of a rule of consequential commitment within
one assessment. The speaker need not have uttered each consequence. -/
theorem consequencesOfAnAssertion :
    ∀ (C : Type) (asserts committed : C → Prop) (consequence : C → C → Prop) (p : C), (asserts p)
      → (∀ (x : C), (asserts x) → (committed x)) → (∀ (x y : C), (consequence x y) → (committed x)
      → (committed y)) → (∀ (q : C), (consequence p q) → (committed q) ∧ (∀ (r : C), (consequence
      q r) → (committed r))) := by
  intro C asserts committed consequence p a force carries q pq
  have b := carries p q pq (force p a)
  exact ⟨b,fun r qr => carries q r qr b⟩

/-- Ch. 4, pp. 171–172. The reply is represented by one premise or a package of premises.
Brandom distinguishes responsibility for answering from possession of a justification. -/
theorem demandForAReason :
    ∀ (A C S : Type) (asserts committed entitled : A → C → Prop) (mayAsk : S → A → C → Prop)
      (answers : S → A → C → C → Prop) (warrants : C → C → Prop), (∀ (a : A) (p : C), (asserts a
      p) → (committed a p) ∧ (∃ (s : S), (mayAsk s a p))) → (∀ (s : S) (a : A) (p q : C), (answers
      s a p q) → (entitled a q) ∧ (warrants q p)) → (∀ (a : A) (p : C), (asserts a p) → (∃ (s :
      S), (mayAsk s a p) ∧ (committed a p) ∧ ((∃ (q : C), (answers s a p q)) → (∃ (q : C),
      (entitled a q) ∧ (warrants q p))) ∧ ((∀ (q : C), (warrants q p) → ¬entitled a q) → ¬(∃ (q :
      C), (answers s a p q))))) := by
  intro A C S asserts committed entitled ask answers warrants responsibility giving a p h
  obtain ⟨c,s,m⟩ := responsibility a p h
  have needed : (∃ q, answers s a p q) → ∃ q, entitled a q ∧ warrants q p := by
    rintro ⟨q,r⟩
    exact ⟨q,giving s a p q r⟩
  refine ⟨s,m,c,needed,?_⟩
  intro none response
  obtain ⟨q,e,w⟩ := needed response
  exact none q w e

/-- Ch. 5, pp. 198, 205–206, 210–215. The modal fact in (1) on page 198 supplies a premise
distinct from the pragmatic account of endorsement. The last clause makes explicit how
material consequence constrains incompatibilities. -/
theorem modalUtteranceAndObjectiveConsequence :
    ∀ (U C H : Type) (asserts : U → C → Prop) (endorses : U → C → C → Prop) (holds : C → H → Prop)
      (law heatForCopper heatForAluminum : C) (u : U), (asserts u law) → (∀ (v : U), (asserts v
      law) → (endorses v heatForCopper heatForAluminum)) → (∀ (h : H), (holds heatForCopper h) →
      (holds heatForAluminum h)) → (endorses u heatForCopper heatForAluminum) ∧ ¬(∃ (h : H),
      (holds heatForCopper h) ∧ ¬holds heatForAluminum h) ∧ (∀ (p : C), ¬(∃ (h : H), (holds p h) ∧
      (holds heatForAluminum h)) → ¬(∃ (h : H), (holds p h) ∧ (holds heatForCopper h))) := by
  intro U C H asserts endorses holds law copper aluminum u spoken use chemical
  refine ⟨use u spoken,?_,?_⟩
  · rintro ⟨h,c,n⟩
    exact n (chemical h c)
  · rintro p excludes ⟨h,a,c⟩
    exact excludes ⟨h,a,chemical h c⟩

/-- Ch. 6, pp. 221–224, 228–229. The argument is designed to display the condition on P1 or P4
discussed in Brandom’s reply to the restriction of Leibniz’s Law. -/
theorem substitutionForPersistenceClaims :
    ∀ (N O H : Type) (ref : N → O) (wouldRemain : N → H → Prop) (admitted : H → Prop) (a b : N),
      (∀ (h : H) (x y : N), (admitted h) → (ref x) = (ref y) → (wouldRemain x h) → (wouldRemain y
      h)) → (∃ (h : H), (admitted h) ∧ (wouldRemain a h) ∧ ¬wouldRemain b h) → (ref a) ≠ (ref b) := by
  intro N O H ref remains admitted a b substitution witness same
  obtain ⟨h,d,l,n⟩ := witness
  exact n (substitution h a b d same l)

/-- Ch. 6, pp. 226, 232–233. Chapter 6 glosses fragile with a subjunctive. The range of test
circumstances is fixed, consistently with the qualifications about dispositions on pages
71–73. -/
theorem fragilityAndCoreference :
    ∀ (N O W : Type) (ref : N → O) (lightlyStruck breaks : O → W → Prop) (a b : N), (ref a) = (ref
      b) → ((∀ (w : W), (lightlyStruck ((ref a)) w) → (breaks ((ref a)) w)) ↔ (∀ (w : W),
      (lightlyStruck ((ref b)) w) → (breaks ((ref b)) w))) ∧ ((∃ (w : W), (lightlyStruck ((ref a))
      w) ∧ ¬(breaks ((ref a)) w)) → ¬(∀ (w : W), (lightlyStruck ((ref b)) w) → (breaks ((ref b))
      w))) := by
  intro N O W ref hit breaks a b e
  rw [e]
  exact ⟨Iff.rfl,fun ⟨w,h,n⟩ every => n (every w h)⟩

/-- Ch. 7, pp. 242–244. The argument compares expressions by the role relation itself. Forming
a singular term by abstraction would be a further operation, explicitly distinguished on page
242. -/
theorem roleEquivalenceAndClassification :
    ∀ (E : Type) (sameRole : E → E → Prop), (∀ (e : E), (sameRole e e)) → (∀ (e f : E), (sameRole
      e f) → (sameRole f e)) → (∀ (e f g : E), (sameRole e f) → (sameRole f g) → (sameRole e g)) →
      (∀ (e f : E), (sameRole e f) ↔ (∀ (g : E), (sameRole g e) ↔ (sameRole g f))) := by
  intro E role refl sym trans e f
  exact ⟨fun h g => ⟨fun a => trans g e f a h,fun b => trans g f e b (sym e f h)⟩,fun h => (h e).mp (refl e)⟩

/-- Ch. 7, pp. 267–270, 272. The semantic premise rules out one route of reference. The
quantified demand for names is still present on both sides. This formulates the remaining
commitment identified on page 272. -/
theorem semanticRestrictionAndReality :
    ∀ (N O S : Type) (crossCategory genuine : N → Prop) (ref : S → N → O → Prop) (real : O →
      Prop), (∀ (n : N), (crossCategory n) → ¬genuine n) → ((∀ (x : O), (real x) → (∃ (s : S) (n :
      N), (genuine n) ∧ (ref s n x))) ↔ (∀ (x : O), (real x) → (∃ (s : S) (n : N), ¬crossCategory
      n ∧ (genuine n) ∧ (ref s n x)))) := by
  intro N O S cross genuine ref real exclude
  constructor
  · intro cover x h
    obtain ⟨s,n,g,r⟩ := cover x h
    exact ⟨s,n,fun c => exclude n c g,g,r⟩
  · intro cover x h
    obtain ⟨s,n,_,g,r⟩ := cover x h
    exact ⟨s,n,g,r⟩

/-- Ch. 7, pp. 269–272. Brandom asks on page 271 how his reconstruction of Sellars would
handle the extended events of the later ontology. The scope of the exclusion and the demand
for genuine names are both conditional here. -/
theorem genuineNamesForProcesses :
    ∀ (N O S : Type) (fromVerb crossCategory genuine : N → Prop) (ref : S → N → O → Prop) (real
      process : O → Prop), (∀ (n : N), (fromVerb n) → (crossCategory n)) → (∀ (n : N),
      (crossCategory n) → ¬genuine n) → (∀ (x : O), (real x) → (∃ (s : S) (n : N), (genuine n) ∧
      (ref s n x))) → (∃ (x : O), (real x) ∧ (process x)) → (∃ (x : O) (s : S) (n : N), (real x) ∧
      (process x) ∧ (genuine n) ∧ ¬fromVerb n ∧ (ref s n x)) ∧ (∀ (x : O), (real x) → (process x)
      → (∃ (s : S) (n : N), (genuine n) ∧ ¬crossCategory n ∧ (ref s n x))) := by
  intro N O S fromVerb cross genuine ref real process formed excluded nameable existsProcess
  have other : ∀ x, real x → process x → ∃ s n, genuine n ∧ ¬cross n ∧ ref s n x := by
    intro x r _
    obtain ⟨s,n,c,g,t⟩ := (semanticRestrictionAndReality N O S cross genuine ref real excluded).mp nameable x r
    exact ⟨s,n,g,c,t⟩
  obtain ⟨x,r,p⟩ := existsProcess
  obtain ⟨s,n,g,c,t⟩ := other x r p
  exact ⟨⟨x,s,n,r,p,g,fun v => c (formed n v),t⟩,other⟩

end PhilosophyLean.Brandom

namespace PhilosophyLean.Brandom.Practice

/-- Introduction, pp. 2–4, cf. Ch. 4, pp. 171–172. Brandom follows Sellars in treating
judgment as an exercise of the subject’s authority for which the subject is responsible.
Chapter 4 spells out this liability in terms of the circumstances in which a request for
reasons is in order. -/
theorem liabilityInAssertion :
    ∀ (A C S : Type) (asserts undertakes : A → C → Prop) (proper : S → A → C → Prop), (∀ (a : A)
      (p : C), (asserts a p) → (undertakes a p)) → (∀ (a : A) (p : C), (undertakes a p) → (∃ (s :
      S), (proper s a p))) → (∀ (a : A) (p : C), (asserts a p) → (undertakes a p) ∧ (∃ (s : S),
      (proper s a p)) ∧ ¬(∀ (s : S), ¬proper s a p)) := by
  intro A C S asserts undertakes proper force liability a p h
  have c := force a p h
  obtain ⟨s,ok⟩ := liability a p c
  exact ⟨c,⟨s,ok⟩,fun never => never s ok⟩

/-- Introduction, pp. 6–7. The units on page 6 are belief tokens. Whether a token functions as
a report on this occasion is different from whether beliefs of that type can occur as reports. -/
theorem reportDependsOnConclusion :
    ∀ (B : Type) (report contentful inferred : B → Prop) (depends : B → B → Prop) (r : B), (report
      r) → (contentful r) → (∀ (b : B), (report b) → (contentful b) → (∃ (c : B), (inferred c) ∧
      ¬report c ∧ (depends b c))) → (∃ (c : B), (inferred c) ∧ (depends r c) ∧ ¬report c) ∧ ¬(∀ (b
      c : B), (report b) → (depends b c) → (report c)) := by
  intro B report contentful inferred depends r hr hc need
  obtain ⟨c,inf,out,link⟩ := need r hr hc
  exact ⟨⟨c,inf,link,out⟩,fun closed => out (closed r c hr link)⟩

/-- Introduction, pp. 6, 22–23. The parenthesis on page 23 allows relations among experiences
themselves. Complete independence from inference already fails the content condition. -/
theorem roleOfEvidence :
    ∀ (B : Type) (experience content : B → Prop) (evidence inferential : B → B → Prop), (∀ (x y :
      B), (evidence x y) → (content x)) → (∀ (x : B), (experience x) → (content x) → (∃ (z : B), z
      ≠ x ∧ (inferential x z))) → (∀ (x : B), (experience x) → (∀ (z : B), z ≠ x → ¬inferential x
      z) → ¬content x ∧ (∀ (y : B), ¬evidence x y)) := by
  intro B experience content evidence inferential reason needs x hx alone
  have lacks : ¬content x := by
    intro h
    obtain ⟨z,d,r⟩ := needs x hx h
    exact alone z d r
  exact ⟨lacks,fun y h => lacks (reason x y h)⟩

/-- Ch. 1, pp. 40–42. The circumstances of application identify what is being described. Its
further correct descriptions help determine what it is described as. -/
theorem whatAnObjectIsDescribedAs :
    ∀ (O C : Type) (applies : C → O → Prop) (follows : C → C → Prop) (description : C → Prop) (p :
      C) (x : O), (description p) → (applies p x) → (∀ (c : C), (description c) → (∃ (d : C), d ≠
      c ∧ (description d) ∧ (follows c d))) → (∀ (c d : C), (follows c d) → (applies c x) →
      (applies d x)) → (∃ (q : C), q ≠ p ∧ (description q) ∧ (follows p q) ∧ (applies q x)) := by
  intro O C applies follows description p x d h next good
  obtain ⟨q,diff,desc,link⟩ := next p d
  exact ⟨q,diff,desc,link,good p q link h⟩

/-- Ch. 1, pp. 48–50. Figure 1.1 links VP-sufficiency and PV-sufficiency. The first premise
explicates command of the relevant part of the metavocabulary in terms of the ability to state
the practice. -/
theorem mediatedByPractices :
    ∀ (V P A : Type) (specifies : V → P → Prop) (equips : P → V → Prop) (canState : A → P → Prop)
      (uses : A → V → Prop) (meta base : V), (∀ (a : A) (p : P), (uses a meta) → (specifies meta
      p) → (canState a p)) → (∃ (p : P), (specifies meta p) ∧ (equips p base)) → (∃ (p : P),
      (equips p base) ∧ (∀ (a : A), (uses a meta) → (canState a p))) := by
  intro V P A specifies equips canState uses meta base command bridge
  obtain ⟨p,s,e⟩ := bridge
  exact ⟨p,e,fun a h => command a p h s⟩

/-- Ch. 1, pp. 49–50. Page 50 makes the truth of the specifying sentences a condition. Their
truth about P matters because the claim concerns what someone who does as specified can say in
V. -/
theorem usingWordsAsSpecified :
    ∀ (A P V : Type) (specifies trueOf : V → P → Prop) (enough : P → V → Prop) (follows : A → V →
      Prop) (exercises : A → P → Prop) (uses : A → V → Prop) (meta base : V), (∃ (p : P),
      (specifies meta p) ∧ (trueOf meta p) ∧ (enough p base)) → (∀ (p : P) (a : A), (specifies
      meta p) → (trueOf meta p) → (follows a meta) → (exercises a p)) → (∀ (p : P) (a : A),
      (enough p base) → (exercises a p) → (uses a base)) → (∀ (a : A), (follows a meta) → (uses a
      base)) := by
  intro A P V specifies trueOf enough follows exercises uses meta base joint realise deploy a act
  obtain ⟨p,s,t,e⟩ := joint
  exact deploy p a e (realise p a s t act)

def canFollow {S A : Type} (next : S → A) (perform : S → A → S) (can : S → A → Prop) : Nat → S → Prop
  | 0, _ => True
  | n + 1, s => can s (next s) ∧ canFollow next perform can n (perform s (next s))

/-- Ch. 1, pp. 50–51. Page 50 invokes long division as algorithmic elaboration. Between Saying
and Doing, Lecture 1, p. 26 adds recording the results and a conditional schedule. Only the
execution of a supplied schedule is at issue. -/
theorem recombiningAbilities :
    ∀ (S A : Type) (multiply subtract record : A) (next : S → A) (perform : S → A → S) (can : S →
      A → Prop), (∀ (s : S), (next s) = multiply ∨ (next s) = subtract ∨ (next s) = record) → (∀
      (s : S), (can s multiply) ∧ (can s subtract) ∧ (can s record)) → (∀ (n : Nat) (s : S),
      (canFollow next perform can n s)) := by
  intro S A mul sub record next perform can branch skills n
  induction n with
  | zero => exact fun _ => trivial
  | succ n ih =>
    intro s
    refine ⟨?_,ih _⟩
    rcases branch s with eq | eq | eq
    · exact eq.symm ▸ (skills s).1
    · exact eq.symm ▸ (skills s).2.1
    · exact eq.symm ▸ (skills s).2.2

/-- Ch. 1, pp. 52–54. The small region inside the ordinary practice in Figure 1.3 denotes a
necessary component. In the modal case the component is reasoning under counterfactual
suppositions. -/
theorem essentialPartInFigureThree :
    ∀ (A P V : Type) (autonomous : A → Prop) (contains : A → P → Prop) (deploys : P → V → Prop)
      (necessary elaborates : P → P → Prop) (specifies : V → P → Prop) (ordinary modal : V) (r :
      P), (∀ (a : A), (autonomous a) → (∃ (p : P), (contains a p) ∧ (deploys p ordinary))) → (∀ (p
      : P), (deploys p ordinary) → (necessary r p)) → (∀ (a : A) (p : P), (contains a p) →
      (necessary r p) → (contains a r)) → (∃ (q : P), (elaborates r q) ∧ (deploys q modal)) →
      (specifies modal r) → (∀ (a : A), (autonomous a) → (∃ (p q : P), (contains a p) ∧ (deploys p
      ordinary) ∧ (necessary r p) ∧ (contains a r) ∧ (elaborates r q) ∧ (deploys q modal) ∧
      (specifies modal r))) := by
  intro A P V autonomous contains deploys necessary elaborates specifies ordinary modal r background need includePart expand explicit a free
  obtain ⟨p,c,s⟩ := background a free
  obtain ⟨q,e,d⟩ := expand
  have h := need p s
  exact ⟨p,q,c,s,h,includePart a p c h,e,d,explicit⟩

/-- Introduction, pp. 11–12. Sellars starts with green, ripe and McIntosh. The argument uses
the proposed pattern of compatibility without treating the varietal description as a botanical
finding. -/
theorem appleTriad :
    ∀ (A : Type) (green ripe mc : A → Prop), (∃ (x : A), (green x) ∧ (ripe x)) → (∃ (x : A),
      (green x) ∧ (mc x)) → (∃ (x : A), (ripe x) ∧ (mc x)) → ¬(∃ (x : A), (green x) ∧ (ripe x) ∧
      (mc x)) → (∃ (a b c : A), (green a) ∧ (ripe a) ∧ ¬mc a ∧ (green b) ∧ (mc b) ∧ ¬ripe b ∧
      (ripe c) ∧ (mc c) ∧ ¬green c ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c) := by
  intro A green ripe mc gr gm rm none
  obtain ⟨a,ga,ra⟩ := gr
  obtain ⟨b,gb,mb⟩ := gm
  obtain ⟨c,rc,mcg⟩ := rm
  have ma := fun h => none ⟨a,ga,ra,h⟩
  have rb := fun h => none ⟨b,gb,h,mb⟩
  have gc := fun h => none ⟨c,h,rc,mcg⟩
  exact ⟨a,b,c,ga,ra,ma,gb,mb,rb,rc,mcg,gc,fun e => ma (e.symm ▸ mb),fun e => gc (e ▸ gb),fun e => gc (e ▸ ga)⟩

/-- Introduction, pp. 11–12. Brandom answers Sellars’s challenge with a boilermaker, a Seven
and Seven and a Shandy. The judgment about mixing all three is Brandom’s own. -/
theorem drinksInPairs :
    ∀ (D : Type) (mix : D → D → D) (likes : D → Prop) (beer whiskey sevenUp boilermaker
      sevenAndSeven shandy : D), (mix beer whiskey) = boilermaker → (mix whiskey sevenUp) =
      sevenAndSeven → (mix beer sevenUp) = shandy → (likes boilermaker) → (likes sevenAndSeven) →
      (likes shandy) → ¬(likes ((mix boilermaker sevenUp))) → (∃ (a b c : D), (likes ((mix a b)))
      ∧ (likes ((mix b c))) ∧ (likes ((mix a c))) ∧ ¬(likes ((mix ((mix a b)) c)))) := by
  intro D mix likes beer whiskey sevenUp boilermaker sevenAndSeven shandy bw ws bs first second third all
  refine ⟨beer,whiskey,sevenUp,?_⟩
  rw [bw,ws,bs]
  exact ⟨first,second,third,all⟩

/-- Ch. 1, p. 41. Brandom’s second account makes the application proper however the user is
disposed to respond. His third introduces the proprieties needed to make sense of
mislabelling. -/
theorem errorInLabelling :
    ∀ (S : Type) (applied disposed proper : S → Prop), (∀ (x : S), (applied x) → (disposed x)) →
      (¬(∃ (x : S), (applied x) ∧ ¬disposed x)) ∧ ((∃ (x : S), (applied x) ∧ ¬proper x) → (∃ (x :
      S), (disposed x) ∧ ¬proper x) ∧ ¬(∀ (x : S), (disposed x) → (proper x))) := by
  intro S applied disposed proper exercise
  constructor
  · rintro ⟨x,h,n⟩
    exact n (exercise x h)
  · rintro ⟨x,h,n⟩
    exact ⟨⟨x,exercise x h,n⟩,fun all => n (all x (exercise x h))⟩

/-- Ch. 1, pp. 42–45, cf. Ch. 4, p. 166. Sellars takes the space of implications to include
subjunctively robust transitions. Brandom flags this further step on page 42. The inference
preserves the given joint possibility within its specified range. -/
theorem robustnessInExplanation :
    ∀ (C W : Type) (descriptive : C → Prop) (explains : C → C → Prop) (holds : W → C → Prop)
      (relevant : C → C → W → Prop), (∀ (p : C), (descriptive p) → (∃ (q : C), (descriptive q) ∧
      (explains p q))) → (∀ (p q : C), (explains p q) → (∀ (w : W), (relevant p q w) → (holds w p)
      → (holds w q))) → (∀ (p : C), (descriptive p) → (∃ (q : C), (descriptive q) ∧ (explains p q)
      ∧ (∀ (r : C), (∃ (w : W), (relevant p q w) ∧ (holds w p) ∧ (holds w r)) → (∃ (w : W),
      (relevant p q w) ∧ (holds w q) ∧ (holds w r))))) := by
  intro C W descriptive explains holds relevant use robust p d
  obtain ⟨q,e,h⟩ := use p d
  refine ⟨q,e,h,?_⟩
  rintro r ⟨w,a,b,c⟩
  exact ⟨w,a,robust p q h w a b,c⟩

/-- Ch. 1, pp. 51–52. The two operations presuppose ordinary parsing of a newly formed
conditional. They let the user recruit a practical assessment of an inference, which may
itself be fallible. -/
theorem acknowledgingAConditional :
    ∀ (C S : Type) (takes : C → C → Prop) (conditional : C → C → S) (antecedent consequent : S →
      C), (∀ (p q : C), (antecedent ((conditional p q))) = p) → (∀ (p q : C), (consequent
      ((conditional p q))) = q) → (∃ (acknowledge : S → Prop), (∀ (s : S), (acknowledge s) ↔
      (takes ((antecedent s)) ((consequent s)))) ∧ (∀ (p q : C), (takes p q) → (acknowledge
      ((conditional p q)))) ∧ (∀ (p q : C), (acknowledge ((conditional p q))) → (takes p q))) := by
  intro C S takes conditional left right readLeft readRight
  let useSentence := fun s => takes (left s) (right s)
  have e : ∀ p q, useSentence (conditional p q) ↔ takes p q := by
    intro p q
    dsimp only [useSentence]
    rw [readLeft,readRight]
  exact ⟨useSentence,fun _ => Iff.rfl,fun p q => (e p q).mpr,fun p q => (e p q).mp⟩

/-- Ch. 1, pp. 51–53. This is the explicative side of the example. Each inference has an
expression, and reading back an acknowledged conditional recovers a practical endorsement. -/
theorem whatTheConditionalExplicates :
    ∀ (C S : Type) (takes : C → C → Prop) (conditional : C → C → S) (acknowledge : S → Prop)
      (antecedent consequent : S → C), (∀ (p q : C), (antecedent ((conditional p q))) = p) → (∀ (p
      q : C), (consequent ((conditional p q))) = q) → (∀ (p q : C), (takes p q) → (acknowledge
      ((conditional p q)))) → (∀ (p q : C), (acknowledge ((conditional p q))) → (takes p q)) → (∀
      (p q : C), (takes p q) ↔ (∃ (s : S), (acknowledge s) ∧ s = (conditional ((antecedent s))
      ((consequent s))) ∧ (antecedent s) = p ∧ (consequent s) = q)) := by
  intro C S takes conditional endorse left right readLeft readRight express recover p q
  constructor
  · intro h
    refine ⟨conditional p q,express p q h,?_,readLeft p q,readRight p q⟩
    rw [readLeft,readRight]
  · rintro ⟨s,h,shape,l,r⟩
    rw [l,r] at shape
    exact recover p q (shape ▸ h)

/-- Ch. 1, pp. 51–52. One can use descriptive vocabulary without being infallible or
omniscient. Explicating the endorsements does not correct them. -/
theorem errorsInEndorsement :
    ∀ (C : Type) (takes correct : C → C → Prop) (conditional : C → C → C) (acknowledge : C →
      Prop), (∀ (p q : C), (acknowledge ((conditional p q))) ↔ (takes p q)) → ((∃ (p q : C),
      (acknowledge ((conditional p q))) ∧ ¬correct p q) ↔ (∃ (p q : C), (takes p q) ∧ ¬correct p
      q)) ∧ ((∃ (p q : C), (correct p q) ∧ ¬(acknowledge ((conditional p q)))) ↔ (∃ (p q : C),
      (correct p q) ∧ ¬takes p q)) := by
  intro C takes correct conditional acknowledge rule
  constructor
  · constructor
    · rintro ⟨p,q,h,n⟩
      exact ⟨p,q,(rule p q).mp h,n⟩
    · rintro ⟨p,q,h,n⟩
      exact ⟨p,q,(rule p q).mpr h,n⟩
  · constructor
    · rintro ⟨p,q,h,n⟩
      exact ⟨p,q,h,fun t => n ((rule p q).mpr t)⟩
    · rintro ⟨p,q,h,n⟩
      exact ⟨p,q,h,fun t => n ((rule p q).mp t)⟩

/-- Ch. 1, p. 42, cf. Ch. 2, p. 113. Page 42 compares practical familiarity with these terms.
The premise represents the difference by one inferential move. No claim is made that Brandom
fails to grasp the concepts themselves. -/
theorem ornithologicalUnderstanding :
    ∀ (A C I : Type) (involves : C → I → Prop) (canUse : A → I → Prop) (grasps : A → C → Prop)
      (ornithologist brandom : A) (icterid passerine : C), (∃ (p : C) (i : I), (p = icterid ∨ p =
      passerine) ∧ (involves p i) ∧ (canUse ornithologist i) ∧ ¬canUse brandom i) → (∀ (p : C) (i
      : I), (involves p i) → (∃ (q : C), q ≠ p ∧ (involves q i))) → (∀ (a : A) (p : C) (i : I),
      (involves p i) → (canUse a i) → (grasps a p)) → (∃ (p q : C) (i : I), (p = icterid ∨ p =
      passerine) ∧ q ≠ p ∧ (grasps ornithologist p) ∧ (grasps ornithologist q) ∧ (involves p i) ∧
      (involves q i) ∧ (canUse ornithologist i) ∧ ¬canUse brandom i) := by
  intro A C I involves canUse grasps expert brandom icterid passerine extra other understanding
  obtain ⟨p,i,which,h,works,lacks⟩ := extra
  obtain ⟨q,dist,g⟩ := other p i h
  exact ⟨p,q,i,which,dist,understanding expert p i h works,understanding expert q i g works,h,g,works,lacks⟩

/-- Ch. 1, pp. 43–45. Brandom distinguishes two senses of “determine” on page 45. The stronger
reading needs uniqueness among all meanings meeting the specified constraints. -/
theorem constrainingAndSettling :
    ∀ (M R : Type) (withinLogic assignable : M → Prop) (required : R → Prop) (respects : M → R →
      Prop), (∃ (m : M), (assignable m)) → (∀ (m : M), (assignable m) → (withinLogic m) ∧ (∀ (r :
      R), (required r) → (respects m r))) → (∀ (m : M), (∃ (r : R), (required r) ∧ ¬respects m r)
      → ¬assignable m) ∧ ((∃ (m : M), (assignable m) ∧ (∀ (n : M), (withinLogic n) → (∀ (r : R),
      (required r) → (respects n r)) → n = m)) ↔ (∀ (x y : M), (withinLogic x) → (withinLogic y) →
      (∀ (r : R), (required r) → (respects x r)) → (∀ (r : R), (required r) → (respects y r)) → x
      = y)) := by
  intro M R framework assignable required respects existing constraint
  constructor
  · rintro m ⟨r,needed,breaks⟩ a
    exact breaks ((constraint m a).2 r needed)
  · constructor
    · rintro ⟨m,_,settles⟩ x y f g a b
      exact (settles x f a).trans (settles y g b).symm
    · intro unique
      obtain ⟨m,h⟩ := existing
      obtain ⟨f,a⟩ := constraint m h
      exact ⟨m,h,fun n g b => unique n m g f b a⟩

/-- Ch. 1, p. 45, cf. Ch. 3, p. 143. The condition is a discovery of a law in the stipulated
domain of explanatory inferences. Learning what follows from the use of “copper” need not
settle every other question about that concept. -/
theorem learningWhatFollows :
    ∀ (C I : Type) (involves : C → I → Prop) (learned lawful before after : I → Prop) (articulates
      : I → C → Prop) (copper : C), (∃ (i : I), (involves copper i) ∧ (learned i) ∧ ¬before i) →
      (∀ (i : I), (learned i) → (lawful i) ∧ (after i)) → (∀ (c : C) (i : I), (involves c i) →
      (lawful i) → (articulates i c)) → (∃ (i : I), (articulates i copper) ∧ (after i) ∧ ¬before
      i) ∧ ¬(∀ (i : I), (articulates i copper) → ((after i) → (before i))) := by
  intro C I involves learned lawful before after articulates copper discovery gain rule
  obtain ⟨i,uses,l,n⟩ := discovery
  obtain ⟨law,now⟩ := gain i l
  have content := rule copper i uses law
  exact ⟨⟨i,content,now,n⟩,fun old => n (old i content now)⟩

/-- Ch. 1, pp. 45, 54–55. Page 55 allows that a speaker has yet to acquire the modal words.
The conclusion concerns only the abilities to which their circumstances and consequences of
application appeal. -/
theorem whatIsAlreadyImplicit :
    ∀ (A V P : Type) (uses : A → V → Prop) (empirical : V → Prop) (essential required : V → P →
      Prop) (has : A → P → Prop) (modal : V), (∀ (a : A) (v : V) (p : P), (uses a v) → (essential
      v p) → (has a p)) → (∀ (v : V) (p : P), (empirical v) → (required modal p) → (essential v
      p)) → (∀ (a : A), (∃ (v : V), (empirical v) ∧ (uses a v)) → (∀ (p : P), (required modal p) →
      (has a p))) := by
  intro A V P uses empirical essential required has modal possession implicitUse a someUse p need
  obtain ⟨v,e,u⟩ := someUse
  exact possession a v p u (implicitUse v p e need)

/-- Introduction, pp. 16–17, cf. Ch. 1, pp. 59–60. Brandom compares mental vocabulary with
theoretical vocabulary. The restrictions on warrant are indexed to the stage at which Jones’s
community has no direct way of reporting these thoughts. -/
theorem inferenceOnlyAccess :
    ∀ (M B C : Type) (postulated : M → Prop) (explains : M → B → Prop) (about : C → M → Prop)
      (entitled inferred direct : C → Prop) (thought : M), (postulated thought) → (∀ (m : M),
      (postulated m) → (∃ (b : B), (explains m b))) → (∃ (c : C), (about c thought) ∧ (entitled
      c)) → (∀ (c : C), (about c thought) → (entitled c) → (inferred c)) → (∀ (c : C), (inferred
      c) → ¬direct c) → (∃ (b : B) (c : C), (explains thought b) ∧ (about c thought) ∧ (entitled
      c) ∧ (inferred c) ∧ ¬direct c) := by
  intro M B C postulated explains about entitled inferred direct thought pos purpose instanceOf only excludes
  obtain ⟨b,h⟩ := purpose thought pos
  obtain ⟨c,a,w⟩ := instanceOf
  have i := only c a w
  exact ⟨b,c,h,a,w,i,excludes c i⟩

/-- Introduction, pp. 16–17, cf. Ch. 1, p. 60. Brandom reads Dummett’s manifestability
requirement as demanding definability in a restricted behavioural vocabulary. This consequence
uses the definition in both directions. The explanatory aim alone supplies no such clause. -/
theorem manifestabilityRequirement :
    ∀ (M A B : Type) (postulated : M → Prop) (grasps : A → M → Prop) (canDo : A → B → Prop), (∀ (m
      : M), (postulated m) → (∃ (b : B), ∀ (a : A), (grasps a m) ↔ (canDo a b))) → (∀ (a c : A),
      (∀ (b : B), (canDo a b) ↔ (canDo c b)) → (∀ (m : M), (postulated m) → ((grasps a m) ↔
      (grasps c m)))) := by
  intro M A B postulated grasps canDo define a c same m pos
  obtain ⟨b,iff⟩ := define m pos
  exact (iff a).trans ((same b).trans (iff c).symm)

/-- Introduction, pp. 6–7, 22–23. An empiricist basis would have to be intelligible
independently of what it is meant to explain. Brandom traces the difficulty to the dependence
of content on use. -/
theorem givenCannotProvideBasis :
    ∀ (B : Type) (report content basis inferred : B → Prop) (depends : B → B → Prop), (∃ (r : B),
      (basis r) ∧ (content r)) → (∀ (r : B), (basis r) → (report r)) → (∀ (r : B), (report r) →
      (content r) → (∃ (c : B), (inferred c) ∧ ¬report c ∧ (depends r c))) → (∃ (r c : B), (basis
      r) ∧ (depends r c) ∧ (inferred c) ∧ ¬basis c) := by
  intro B report content basis inferred depends someReport only need
  obtain ⟨r,b,c⟩ := someReport
  obtain ⟨⟨x,inf,h,out⟩,_⟩ := reportDependsOnConclusion B report content inferred depends r (only r b) c need
  exact ⟨r,x,b,h,inf,fun inside => out (only x inside)⟩

/-- Introduction, pp. 6–7. Rorty pairs regress-stopping premises with regress-stopping
justifications of inference. In Brandom’s account Sellars points to the inferential role of
reports and Quine to the dependence of meanings on matters of fact. -/
theorem analyticClaimsAndFact :
    ∀ (B : Type) (report contentful inferred analytic factual : B → Prop) (depends : B → B → Prop)
      (r a : B), (report r) → (contentful r) → (analytic a) → (∀ (b : B), (report b) → (contentful
      b) → (∃ (c : B), (inferred c) ∧ ¬report c ∧ (depends b c))) → (∀ (b : B), (analytic b) → (∃
      (c : B), (factual c) ∧ ¬analytic c ∧ (depends b c))) → ¬(∀ (x y : B), (report x) → (depends
      x y) → (report y)) ∧ ¬(∀ (x y : B), (analytic x) → (depends x y) → (analytic y)) := by
  intro B report contentful inferred analytic factual depends r a hr c ha role meaning
  have left := (reportDependsOnConclusion B report contentful inferred depends r hr c role).2
  obtain ⟨x,_,out,uses⟩ := meaning a ha
  exact ⟨left,fun closed => out (closed a x ha uses)⟩

/-- Introduction, p. 27, cf. Ch. 6, pp. 221–223. Brandom uses the different conditions under
which an item would remain the same K. The witness is a particular change on which those
conditions differ. -/
theorem survivingTheChange :
    ∀ (O C : Type) (survives : O → C → Prop) (a b : O), (∃ (c : C), (survives a c) ∧ ¬survives b
      c) → a ≠ b ∧ ¬(∀ (c : C), (survives a c) ↔ (survives b c)) := by
  intro O C survives a b h
  obtain ⟨c,yes,no⟩ := h
  exact ⟨fun e => no (e ▸ yes),fun same => no ((same c).mp yes)⟩

/-- Introduction, p. 27, cf. Ch. 6, pp. 226–228, 234–235. The Introduction anticipates the
objection to restricting indiscernibility to nonmodal properties. One needs a description the
first object actually satisfies and a particular modal consequence of it. -/
theorem referentsOfTheTwoImages :
    ∀ (O D C : Type) (applies : O → D → Prop) (entails : D → C → Prop) (survives : O → C → Prop)
      (x y : O), (∀ (o : O) (d : D) (c : C), (applies o d) → (entails d c) → (survives o c)) → (∃
      (d : D) (c : C), (applies x d) ∧ (entails d c) ∧ ¬survives y c) → x ≠ y ∧ (∃ (d : D),
      (applies x d) ∧ ¬applies y d) := by
  intro O D C applies entails survives x y sound witness
  obtain ⟨d,c,h,r,n⟩ := witness
  have different := (survivingTheChange O C survives x y ⟨c,sound x d c h r,n⟩).1
  exact ⟨different,d,h,fun k => n (sound y d c k r)⟩

end PhilosophyLean.Brandom.Practice

namespace PhilosophyLean.Brandom.Categories

/-- Ch. 1, pp. 35, 57, 94, cf. Ch. 5, pp. 174–175, 205–206, 215. Sellars’s distinction of uses
does not itself establish such an overlap. Brandom defends it for alethic modal claims on
pages 205–206, distinguishing what the speaker does from what the speaker says. -/
theorem derivativeModalDescription :
    ∀ (U C F : Type) (assertsLaw endorses : U → C → C → Prop) (propertyOf : C → F)
      (saysConsequence : U → F → F → Prop), (∃ (u : U) (p q : C), (assertsLaw u p q)) → (∀ (u : U)
      (p q : C), (assertsLaw u p q) → (endorses u p q)) → (∀ (u : U) (p q : C), (assertsLaw u p q)
      → (saysConsequence u ((propertyOf p)) ((propertyOf q)))) → (∃ (u : U) (p q : C), (assertsLaw
      u p q) ∧ (endorses u p q) ∧ (saysConsequence u ((propertyOf p)) ((propertyOf q)))) ∧ ¬(∀ (u
      : U) (p q : C), (endorses u p q) → ¬(saysConsequence u ((propertyOf p)) ((propertyOf q)))) := by
  intro U C F law endorses propertyOf says assertion pragmatics semantics
  obtain ⟨u,p,q,h⟩ := assertion
  have action := pragmatics u p q h
  have claim := semantics u p q h
  exact ⟨⟨u,p,q,h,action,claim⟩,fun separate => separate u p q action claim⟩

/-- Ch. 1, pp. 37–38. For Brandom’s Kant, giving up the rule expressed by F = m*a affects the
content of the concepts introduced together. The earlier geometrical understanding of
acceleration is held fixed. -/
theorem givingUpTheNewtonianLaw :
    ∀ (V : Type) (force mass law : V → Prop) (v : V), (∀ (w : V), (force w) → (mass w) → (law w))
      → ¬law v → ¬((force v) ∧ (mass v)) ∧ ((force v) → ¬mass v) ∧ ((mass v) → ¬force v) := by
  intro V force mass law v content abandon
  have conflict := fun f m => abandon (content v f m)
  exact ⟨fun both => conflict both.1 both.2,conflict,fun m f => conflict f m⟩

/-- Ch. 1, pp. 37–38. Page 38 uses the law to explain a particular acceleration. The
cancellation condition states the piece of mathematical reasoning used in this application. -/
theorem explainingAnAcceleration :
    ∀ (F M A : Type) (product : M → A → F) (m : M) (f : F) (a : A), (∀ (x y : A), (product m x) =
      (product m y) → x = y) → f = (product m a) → (∃ (x : A), f = (product m x)) ∧ (∀ (y : A), f
      = (product m y) → y = a) := by
  intro F M A product m f a cancel law
  exact ⟨⟨a,law⟩,fun y h => cancel y a (h.symm.trans law)⟩

/-- Ch. 1, pp. 38–39, 54–55. What is implicit in judging is common to deployments of different
descriptive concepts. A witness for the optionality of a particular judgment must still be
provided. -/
theorem noParticularJudgment :
    ∀ (A J : Type) (judges : A → J → Prop) (prepared : A → Prop) (j : J), (∀ (a : A), (∃ (p : J),
      (judges a p)) → (prepared a)) → (∃ (a : A) (k : J), (judges a k) ∧ ¬judges a j) → (∃ (a :
      A), (prepared a) ∧ ¬judges a j) ∧ ¬(∀ (a : A), (prepared a) → (judges a j)) := by
  intro A J judges prepared j grasp someone
  obtain ⟨a,k,h,n⟩ := someone
  have p := grasp a ⟨k,h⟩
  exact ⟨⟨a,p,n⟩,fun necessary => n (necessary a p)⟩

/-- Ch. 1, pp. 57–58, 91, cf. Ch. 4, p. 171. This applies the account of assertion on page
171. The footnote on page 91 requires what normative vocabulary makes explicit even when that
vocabulary is absent. The restricted image must be distinguished from the practices of
scientists. -/
theorem practicalNormsOfScience :
    ∀ (P A C S : Type) (autonomous : P → Prop) (descriptive : C → Prop) (asserts undertakes : P →
      A → C → Prop) (proper explicitInScientificImage : P → S → A → C → Prop), (∀ (d : P),
      (autonomous d) → (∃ (a : A) (p : C), (descriptive p) ∧ (asserts d a p))) → (∀ (d : P) (a :
      A) (p : C), (asserts d a p) → (undertakes d a p)) → (∀ (d : P) (a : A) (p : C), (undertakes
      d a p) → (∃ (s : S), (proper d s a p))) → (∀ (d : P) (s : S) (a : A) (p : C), (proper d s a
      p) → ¬explicitInScientificImage d s a p) → (∀ (d : P), (autonomous d) → (∃ (a : A) (p : C)
      (s : S), (descriptive p) ∧ (asserts d a p) ∧ (undertakes d a p) ∧ (proper d s a p) ∧
      ¬explicitInScientificImage d s a p)) ∧ ¬(∃ (d : P), (autonomous d) ∧ (∀ (s : S) (a : A) (p :
      C), (proper d s a p) → (explicitInScientificImage d s a p))) := by
  intro P A C S autonomous descriptive asserts undertakes proper explicitImage required force liability scope
  have witness : ∀ d, autonomous d → ∃ a p s, descriptive p ∧ asserts d a p ∧
      undertakes d a p ∧ proper d s a p ∧ ¬explicitImage d s a p := by
    intro d free
    obtain ⟨a,p,desc,h⟩ := required d free
    obtain ⟨c,⟨s,k⟩,_⟩ := Practice.liabilityInAssertion A C S (asserts d) (undertakes d) (proper d) (force d) (liability d) a p h
    exact ⟨a,p,s,desc,h,c,k,scope d s a p k⟩
  refine ⟨witness,?_⟩
  rintro ⟨d,free,all⟩
  obtain ⟨a,p,s,_,_,_,k,out⟩ := witness d free
  exact out (all s a p k)

/-- Ch. 1, pp. 59–61. Brandom takes the continuity of reference as a premise. Each t is a term
as used at a stage of the account. This use of the example does not independently assess the
astronomical history. -/
theorem observingPluto :
    ∀ (T O : Type) (refers : T → O → Prop) (inferredFromOrbitOf : T → O → O → Prop) (reportingUse
      : T → Prop) (early later : T) (pluto neptune : O), (refers early pluto) →
      (inferredFromOrbitOf early pluto neptune) → ¬reportingUse early → (reportingUse later) →
      (refers later pluto) → (∃ (x : O), (refers early x) ∧ (inferredFromOrbitOf early x neptune)
      ∧ ¬reportingUse early ∧ (reportingUse later) ∧ (refers later x)) ∧ early ≠ later ∧ ¬(∀ (t :
      T) (x : O), (refers t x) → (reportingUse t)) ∧ ¬(∀ (t : T) (x : O), (refers t x) →
      ¬reportingUse t) := by
  intro T O refers orbit reporting early later pluto neptune ref inf unseen seen again
  have restriction := realityOfObservables T O refers reporting (fun t => ¬reporting t) (fun _ h => h)
  exact ⟨⟨pluto,ref,inf,unseen,seen,again⟩,fun e => unseen (e.symm ▸ seen),
    restriction.2 ⟨early,pluto,unseen,ref⟩,fun only => restriction.1 only pluto ⟨later,seen,again⟩⟩

/-- Ch. 1, pp. 63–64. The height frame in (5) is construed as a property of the man. Applying
that construal to a different frame requires justification. -/
theorem dylanBelowSixFeet :
    ∀ (N O : Type) (denotes : N → O) (belowSixFeet : O → Prop) (dylan zimmerman : N), (denotes
      dylan) = (denotes zimmerman) → (((belowSixFeet ((denotes dylan))) ↔ (belowSixFeet ((denotes
      zimmerman)))) ∧ (∀ (p : O → Prop), (p ((denotes dylan))) → (p ((denotes zimmerman))))) := by
  intro N O denotes below dylan zimmerman e
  rw [e]
  exact ⟨Iff.rfl,fun _ h => h⟩

/-- Ch. 1, pp. 63–64. The last two places of doubts record the names in the belief
generalization about who wrote Blowing in the Wind. The possible doubt is a condition of the
argument, not a biographical assertion. -/
theorem doubtsAboutTheSongwriter :
    ∀ (N O A T : Type) (denotes : N → O) (doubts : A → T → N → N → Prop) (dylan zimmerman : N),
      (denotes dylan) = (denotes zimmerman) → (∀ (a : A) (t : T), ¬doubts a t dylan dylan) → ((∃
      (a : A) (t : T), (doubts a t dylan zimmerman)) → ¬(∃ (p : O → Prop), ∀ (n : N), (p ((denotes
      n))) ↔ (∀ (a : A) (t : T), ¬doubts a t dylan n))) := by
  intro N O A T denotes doubts dylan zimmerman e original witness analysis
  obtain ⟨a,t,d⟩ := witness
  obtain ⟨p,h⟩ := analysis
  have hd := (h dylan).mpr original
  rw [e] at hd
  exact (h zimmerman).mp hd a t d

/-- Ch. 1, pp. 66–68. Brandom states (7′) as a necessary condition of the description in (7).
The number is the number of points of intersection should the line be drawn. -/
theorem boundaryOfTheShadow :
    ∀ (O L : Type) (circular : O → Prop) (cuts : L → O → Prop) (intersections : L → O → Nat)
      (shadow : O), (∀ (x : O) (l : L), (circular x) → (cuts l x) → (intersections l x) = 1 ∨
      (intersections l x) = 2) → ((circular shadow) → ¬(∃ (l : L), (cuts l shadow) ∧
      (intersections l shadow) = 3)) ∧ ((∃ (l : L), (cuts l shadow) ∧ (intersections l shadow) ≠ 1
      ∧ (intersections l shadow) ≠ 2) → ¬circular shadow) := by
  intro O L circular cuts hits shadow condition
  have reject : (∃ l, cuts l shadow ∧ hits l shadow ≠ 1 ∧ hits l shadow ≠ 2) → ¬circular shadow := by
    rintro ⟨l,h,n,m⟩ c
    exact (condition shadow l c h).elim n m
  refine ⟨?_,reject⟩
  rintro c ⟨l,h,t⟩
  refine reject ?_ c
  exact ⟨l,h,fun e => (by decide : (3 : Nat) ≠ 1) (t.symm.trans e),fun e => (by decide : (3 : Nat) ≠ 2) (t.symm.trans e)⟩

/-- Ch. 1, pp. 66–68. Brandom offers light, noise and jostling as examples in (8′). The
existential condition leaves open which stimulus would work. -/
theorem wakingTheLion :
    ∀ (O S : Type) (lightSleep : O → Prop) (moderate : S → Prop) (wouldWake : S → O → Prop) (lion
      : O) (brightLight : S), (∀ (x : O), (lightSleep x) → (∃ (s : S), (moderate s) ∧ (wouldWake s
      x))) → ((∀ (s : S), (moderate s) → ¬wouldWake s lion) → ¬lightSleep lion) ∧ ((lightSleep
      lion) → ¬wouldWake brightLight lion → (∃ (s : S), s ≠ brightLight ∧ (moderate s) ∧
      (wouldWake s lion))) := by
  intro O S light moderate wake lion bright condition
  constructor
  · intro none h
    obtain ⟨s,m,w⟩ := condition lion h
    exact none s m w
  · intro h fails
    obtain ⟨s,m,w⟩ := condition lion h
    exact ⟨s,fun e => fails (e ▸ w),m,w⟩

/-- Ch. 1, pp. 68–70. The Aristotelian argument uses incompatibility, not mere difference. The
prohibition already follows from requiring every missing property. -/
theorem incompatibleOmissions :
    ∀ (O P : Type) (has : O → P → Prop) (a : O) (p q : P), ¬has a p → ¬has a q → (∀ (x : O), (has
      x p) → ¬has x q) → ¬(∃ (b : O), ∀ (r : P), (has b r) ↔ ¬has a r) := by
  intro O P has a p q hp hq incompatible
  rintro ⟨b,h⟩
  exact incompatible b ((h p).mpr hp) ((h q).mpr hq)

/-- Ch. 1, p. 69. The conflicting demands on the proposed object are five and ten kilograms.
No assumption that every mass is integral is used. -/
theorem fiveAndTenKilograms :
    ∀ (O : Type) (weighs : O → Nat → Prop) (a : O), (∀ (x : O) (n m : Nat), (weighs x n) → (weighs
      x m) → n = m) → (weighs a 1) → ¬(∃ (b : O), ∀ (n : Nat), (weighs b n) ↔ ¬weighs a n) := by
  intro O mass a single one
  apply incompatibleOmissions O Nat mass a 5 10
  · exact fun five => (by decide : (1 : Nat) ≠ 5) (single a 1 5 one five)
  · exact fun ten => (by decide : (1 : Nat) ≠ 10) (single a 1 10 one ten)
  · exact fun x five ten => (by decide : (5 : Nat) ≠ 10) (single x 5 10 five ten)

/-- Ch. 1, p. 69. The second argument on page 69 uses identity with b and identity with c.
Transitivity and symmetry make the conflict explicit. -/
theorem identicalWithBoth :
    ∀ (O : Type) (a b c : O), a ≠ b → a ≠ c → b ≠ c → ¬(∃ (d : O), ∀ (x : O), d = x ↔ a ≠ x) := by
  intro O a b c ab ac bc
  apply incompatibleOmissions O O (fun x y => x = y) a b c ab ac
  exact fun _ hb hc => bc (hb.symm.trans hc)

/-- Ch. 1, pp. 71, 73–74, cf. Ch. 2, pp. 101–103. Page 73 explicitly allows mistakes in
reports such as (12). The second chapter explains the inferential abilities needed for a
differential response to count as a report. -/
theorem seeingThatTheCupIsFragile :
    ∀ (A C : Type) (canReport reliable understands : A → C → Prop) (observable dispositional : C →
      Prop) (fragile : C), (dispositional fragile) → (∃ (a : A), (canReport a fragile) ∧ (reliable
      a fragile) ∧ (understands a fragile)) → (∀ (a : A) (p : C), (canReport a p) → (reliable a p)
      → (understands a p) → (observable p)) → (observable fragile) ∧ (∃ (p : C), (dispositional p)
      ∧ (observable p)) ∧ ¬(∀ (p : C), (observable p) → ¬dispositional p) := by
  intro A C direct reliable understands observable dispositional fragile d possible rule
  obtain ⟨a,r,t,c⟩ := possible
  have o := rule a fragile r t c
  exact ⟨o,⟨fragile,d,o⟩,fun all => all fragile o d⟩

/-- Ch. 1, pp. 71–73. Brandom treats (10) and (11) as compatible. Consistency is required here
only of the inferences licensed under one and the same antecedent. -/
theorem takingAnAntidote :
    ∀ (W : Type) (ingests antidote harmed : W → Prop) (would : (W → Prop) → (W → Prop) → Prop),
      (would ingests harmed) → (would ((fun (w : W) => (ingests w) ∧ (antidote w))) ((fun (w : W)
      => ¬harmed w))) → ((would ((fun (w : W) => (ingests w) ∧ (antidote w))) harmed) → ¬(would
      ((fun (w : W) => (ingests w) ∧ (antidote w))) ((fun (w : W) => ¬harmed w)))) → ¬(∀ (p q r :
      W → Prop), (would p q) → (would ((fun (w : W) => (p w) ∧ (r w))) q)) := by
  intro W ingests antidote harmed would danger safe consistent monotone
  exact consistent (monotone ingests harmed antidote danger) safe

/-- Ch. 1, pp. 74–76. The last conclusion uses only the different passenger counts of (19).
Brandom invokes the no-flight supposition to argue against each proposed identity. -/
theorem bobWithoutAFlight :
    ∀ (O C : Type) (remains : O → C → Prop) (bob outward homeward : O) (neverFlew : C), (remains
      bob neverFlew) → ¬remains outward neverFlew → ¬remains homeward neverFlew → outward ≠
      homeward → bob ≠ outward ∧ bob ≠ homeward ∧ ¬(∃ (x : O), outward = x ∧ homeward = x) := by
  intro O C remains bob outward homeward never b o h diff
  refine ⟨(Practice.survivingTheChange O C remains bob outward ⟨never,b,o⟩).1,(Practice.survivingTheChange O C remains bob homeward ⟨never,b,h⟩).1,?_⟩
  rintro ⟨x,xo,xh⟩
  exact diff (xo.trans xh.symm)

/-- Ch. 1, p. 76. In (20)–(22) Brandom varies the person answering to a description. He counts
officeholders as persons, treating President of the United States as a phase sortal. The
numbering for Cleveland in (23) is not used. -/
theorem obamaAndThePresident :
    ∀ (W P : Type) (president : W → P) (won : W → P → Prop) (actual : W) (obama : P), (president
      actual) = obama → (∀ (w : W), (won w ((president w)))) → (∃ (w : W), ¬won w obama) → (won
      actual obama) ∧ (∃ (w : W), (president w) ≠ obama ∧ ¬(won w ((president actual)))) := by
  intro W P president won actual obama who election possible
  obtain ⟨w,no⟩ := possible
  refine ⟨who ▸ election actual,w,?_,?_⟩
  · exact fun h => no (h ▸ election w)
  · rw [who]
    exact no

/-- Ch. 1, pp. 74–75, 85. Brandom calls kitten a phase-sortal of cat. The cross-age inference
uses transitivity for the continuing cat. -/
theorem kittenAsTheSameCat :
    ∀ (A : Type) (kitten : A → Prop) (sameKitten sameCat : A → A → Prop), (∀ (x y : A), (kitten x)
      → (kitten y) → ((sameKitten x y) ↔ (sameCat x y))) → (∀ (x y z : A), (sameCat x y) →
      (sameCat y z) → (sameCat x z)) → (∀ (x y z : A), (kitten x) → (kitten y) → (sameKitten x y)
      → (sameCat y z) → (sameCat x z)) := by
  intro A kitten sameKitten sameCat phase trans x y z kx ky xy yz
  exact trans x y z ((phase x y kx ky).mp xy) yz

/-- Ch. 1, pp. 76–77. Brandom leaves open a way to resist his argument. The proposed partition
has to remove every relevant separating predicate from the scope of substitution. -/
theorem whichModalPredicatesPermitSubstitution :
    ∀ (N O P : Type) (ref : N → O) (applies : P → N → Prop) (transparent : P → Prop) (a b : N), (∀
      (p : P) (s t : N), (transparent p) → (ref s) = (ref t) → (applies p s) → (applies p t)) → (∀
      (p : P), (applies p a) → ¬applies p b → ((transparent p) → (ref a) ≠ (ref b)) ∧ ((ref a) =
      (ref b) → ¬transparent p)) := by
  intro N O P ref applies transparent a b subst p pa pb
  have clash := fun t e => pb (subst p a b t e pa)
  exact ⟨clash,fun e t => clash t e⟩

/-- Ch. 1, pp. 62, 77–80. The premise must reach every candidate. The rearrangement argument
supplies a particular case for the mereological sum, not a proof about every physical
specification. -/
theorem violinAndScientificCandidates :
    ∀ (M S O C : Type) (manifest : M → O → Prop) (science : S → O → Prop) (remains : O → C → Prop)
      (violin : M) (v : O), (manifest violin v) → (∀ (s : S) (x : O), (science s x) → ¬(∀ (c : C),
      (remains x c) ↔ (remains v c))) → (∀ (s : S) (x : O), (science s x) → x ≠ v) ∧ ¬(∀ (x : O),
      (∃ (m : M), (manifest m x)) → (∃ (s : S), (science s x))) := by
  intro M S O C manifest science remains violin v names gap
  have diff : ∀ s x, science s x → x ≠ v := by
    intro s x h equal
    apply gap s x h
    intro c
    rw [equal]
  refine ⟨diff,?_⟩
  intro cover
  obtain ⟨s,identifies⟩ := cover v ⟨violin,names⟩
  exact diff s v identifies rfl

/-- Ch. 1, pp. 77–78. The existential premise applies Brandom’s point about the artifacts on
his list to the violin. Only the sum as such is indifferent to the order of its parts. -/
theorem movingTheViolinParts :
    ∀ (O C : Type) (remains : O → C → Prop) (rearranges : C → Prop) (violin sum : O), (∀ (c : C),
      (rearranges c) → (remains sum c)) → (∃ (c : C), (rearranges c) ∧ ¬remains violin c) → sum ≠
      violin ∧ (∃ (c : C), (remains sum c) ∧ ¬remains violin c) := by
  intro O C remains rearranges violin sum preserved breaks
  obtain ⟨c,r,v⟩ := breaks
  have gap : ∃ d, remains sum d ∧ ¬remains violin d := ⟨c,preserved c r,v⟩
  exact ⟨(Practice.survivingTheChange O C remains sum violin gap).1,gap⟩

/-- Ch. 1, pp. 80–81, 84. Page 84 mentions numerical and gerrymandered realizers. This
reconstruction isolates a sufficient condition for multiple exact realizations of a purely
formal structure. -/
theorem multipleExactRealizers :
    ∀ (V O R : Type) (holds : (V → O) → R → Prop) (a : V → O) (move : O → O), (∀ (r : R), (holds a
      r)) → (∀ (b : V → O) (r : R), (holds b r) → (holds ((fun (v : V) => (move ((b v))))) r)) →
      (∃ (v : V), (move ((a v))) ≠ (a v)) → (∃ (b : V → O), (∀ (r : R), (holds b r)) ∧ (∃ (v : V),
      (b v) ≠ (a v))) ∧ ¬(∃ (x : V → O), ∀ (y : V → O), (∀ (r : R), (holds y r)) ↔ y = x) := by
  intro V O R holds a move original preserve diff
  let b := fun v => move (a v)
  have hb : ∀ r, holds b r := fun r => preserve a r (original r)
  obtain ⟨v,d⟩ := diff
  refine ⟨⟨b,hb,v,d⟩,?_⟩
  rintro ⟨x,h⟩
  exact d (congrFun (((h b).mp hb).trans ((h a).mp original).symm) v)

/-- Ch. 1, pp. 84–87. Brandom argues for the indispensability premise by appealing to criteria
of individuation. His discussion of rigidity and the square peg draws on Putnam and Wilson. -/
theorem antecedentsStillUseSortals :
    ∀ (T C V : Type) (needed : C → Prop) (covers : T → C → Prop) (antecedent : T → C → V → Prop)
      (ordinary : V → Prop), (∃ (c : C), (needed c) ∧ (∀ (t : T), (covers t c) → (∃ (v : V),
      (ordinary v) ∧ (antecedent t c v)))) → ¬(∃ (t : T), (∀ (c : C), (needed c) → (covers t c)) ∧
      (∀ (c : C) (v : V), (antecedent t c v) → ¬ordinary v)) := by
  intro T C V needed covers ante ordinary required
  obtain ⟨c,n,requires⟩ := required
  rintro ⟨t,all,gone⟩
  obtain ⟨v,o,a⟩ := requires t (all c n)
  exact gone c v a o

/-- Ch. 1, pp. 82–83. The quantifiers range over circumstances relevant to (25), including the
imagined case on page 83. Holding the tomato and ordinary viewing conditions fixed is part of
the first premise. -/
theorem seeingTheTomato :
    ∀ (C : Type) (goAndLook seemsToLook imagines orangeBulge : C → Prop), (∀ (c : C), (goAndLook
      c) → (orangeBulge c)) → (∃ (c : C), (imagines c) ∧ (seemsToLook c) ∧ ¬orangeBulge c) → (∃ (c
      : C), (seemsToLook c) ∧ ¬goAndLook c) ∧ ¬(∀ (c : C), (seemsToLook c) → (orangeBulge c)) := by
  intro C look seems imagines bulge would witness
  obtain ⟨c,_,s,n⟩ := witness
  exact ⟨⟨c,s,fun l => n (would c l)⟩,fun general => n (general c s)⟩

/-- Ch. 1, pp. 82–83. Sellars describes selection by a physical relation to an object of a
given quality. Here that relation is filled in from Brandom’s example (25). The second clause
specifies what would witness failure for a given selection. -/
theorem selectingBySenseContents :
    ∀ (C F : Type) (pattern : C → F) (past looksAtTomato orangeBulge : C → Prop) (selected : F →
      Prop), (∀ (f : F), (selected f) ↔ (∃ (a : C), (past a) ∧ (looksAtTomato a) ∧ (pattern a) =
      f)) → (∀ (a : C), (looksAtTomato a) → (orangeBulge a)) → (∀ (f : F), (selected f) → (∃ (a :
      C), (past a) ∧ (pattern a) = f ∧ (orangeBulge a))) ∧ ((∃ (c : C), (selected ((pattern c))) ∧
      ¬orangeBulge c) ↔ (∃ (a c : C), (past a) ∧ (looksAtTomato a) ∧ (orangeBulge a) ∧ (pattern a)
      = (pattern c) ∧ ¬looksAtTomato c ∧ ¬orangeBulge c)) := by
  intro C F pattern past looks bulge selected selection normal
  constructor
  · intro f hf
    obtain ⟨a,prior,look,e⟩ := (selection f).mp hf
    exact ⟨a,prior,e,normal a look⟩
  · constructor
    · rintro ⟨c,chosen,miss⟩
      obtain ⟨a,prior,look,e⟩ := (selection _).mp chosen
      exact ⟨a,c,prior,look,normal a look,e,fun l => miss (normal c l),miss⟩
    · rintro ⟨a,c,prior,look,_,e,_,miss⟩
      exact ⟨c,(selection _).mpr ⟨a,prior,look,e⟩,miss⟩

/-- Ch. 1, pp. 49–50, 89–91, 93–96. The induction unpacks each specification of use by means
of the two relations of Figure 1.1. It presupposes only the exhibited finite family of
specifications. -/
theorem explicatingFurtherUses :
    ∀ (V P : Type) (descriptive admissible : V → Prop) (elaborated explicates : V → V → Prop)
      (specifies : V → P → Prop) (enough : P → V → Prop) (base : V) (levels : Nat → V) (n : Nat),
      (descriptive base) → (elaborated ((levels 0)) base) → (explicates ((levels 0)) base) → (∀ (v
      b : V), (descriptive b) → (elaborated v b) → (explicates v b) → (admissible v)) → (∀ (u v :
      V) (p : P), (admissible u) → (specifies u p) → (enough p v) → (admissible v)) → (∀ (k :
      Nat), k < n → (∃ (p : P), (specifies ((levels k)) p) ∧ (enough p ((levels (k + 1)))))) → (∀
      (k : Nat), k ≤ n → (admissible ((levels k)))) := by
  intro V P descriptive admissible elaborated explicates specifies enough base levels n d l x initial closure step k
  induction k with
  | zero =>
    intro _
    exact initial _ _ d l x
  | succ k ih =>
    intro bound
    obtain ⟨p,h,g⟩ := step k bound
    exact closure _ _ p (ih (Nat.le_of_succ_le bound)) h g

/-- Ch. 1, pp. 91–93. Brandom reports Rorty’s proposal about authority accorded to certain
sincere first-person avowals. Overriding here concerns what the community lets count as
contrary evidence. -/
theorem defeasibilityOfPainAvowals :
    ∀ (A E : Type) (sincerePain privileged : A → Prop) (cerebralEvidence formerlyOverrides
      nowOverrides : A → E → Prop), (∀ (a : A) (e : E), (sincerePain a) → (privileged a) →
      ¬formerlyOverrides a e) → (∃ (a : A) (e : E), (sincerePain a) ∧ (privileged a) ∧
      (cerebralEvidence a e) ∧ (nowOverrides a e)) → (∃ (a : A) (e : E), (sincerePain a) ∧
      (privileged a) ∧ (cerebralEvidence a e) ∧ ¬formerlyOverrides a e ∧ (nowOverrides a e)) ∧ ¬(∀
      (a : A) (e : E), (sincerePain a) → (privileged a) → ¬nowOverrides a e) := by
  intro A E sincere protectedFinding cerebral before after immunity change
  obtain ⟨a,e,s,p,scan,o⟩ := change
  exact ⟨⟨a,e,s,p,scan,immunity a e s p,o⟩,fun all => all a e s p o⟩

end PhilosophyLean.Brandom.Categories

namespace PhilosophyLean.Brandom.Observation

/-- Ch. 2, pp. 103–105, cf. Ch. 3, pp. 124–125. The event is not inferred. Its content stands
in inferential relations even if the occasion ends without further reasoning. -/
theorem directlyElicitedJudgments :
    ∀ (A C : Type) (content : A → C) (observation derived : A → Prop) (follows : C → C → Prop), (∃
      (a : A), (observation a)) → (∀ (a : A), (observation a) → ¬derived a) → (∀ (a : A),
      (observation a) → (∃ (p q : C), (follows p ((content a))) ∧ (follows ((content a)) q))) → (∃
      (a : A) (p q : C), (observation a) ∧ ¬derived a ∧ (follows p ((content a))) ∧ (follows
      ((content a)) q)) ∧ ¬(∀ (p q : C), ¬follows p q) := by
  intro A C content observation derived follows h direct role
  obtain ⟨a,report⟩ := h
  obtain ⟨p,q,incoming,outgoing⟩ := role a report
  exact ⟨⟨a,p,q,report,direct a report,incoming,outgoing⟩,fun none => none p _ incoming⟩

/-- Ch. 2, pp. 104–105, 114. Brandom separates inference ladenness from theory ladenness. The
first premise ensures that the language has a concept in use. -/
theorem conceptsWithBothUses :
    ∀ (C U : Type) (applies direct inferred : C → U → Prop), (∃ (c : C), ∃ (u : U), (applies c u))
      → (∀ (c : C), ∃ (u : U), (applies c u) ∧ (direct c u) ∧ ¬inferred c u) → (∀ (c : C) (u : U),
      (applies c u) → (direct c u) → (∃ (v : U), (applies c v) ∧ (inferred c v))) → ¬(∃ (c : C), ∀
      (u : U), (applies c u) → (inferred c u)) ∧ (∃ (c : C) (u v : U), (applies c u) ∧ (direct c
      u) ∧ (applies c v) ∧ (inferred c v) ∧ u ≠ v) := by
  intro C U applies direct inferred used every role
  constructor
  · rintro ⟨c,only⟩
    obtain ⟨u,a,_,n⟩ := every c
    exact n (only u a)
  · obtain ⟨c,_⟩ := used
    obtain ⟨u,a,d,n⟩ := every c
    obtain ⟨v,b,i⟩ := role c u a d
    exact ⟨c,u,v,a,d,b,i,fun e => n (e.symm ▸ i)⟩

/-- Ch. 2, pp. 106–109. Brandom explains the collapse of iterated looks by the work already
done on the first application. The comparison keeps scope fixed. -/
theorem noFurtherEndorsementToWithhold :
    ∀ (U C : Type) (committed : U → C → Prop) (looks : U → (C → Prop) → U) (u : U) (scope : C →
      Prop), (∀ (v : U) (s : C → Prop) (p : C), (committed ((looks v s)) p) ↔ (committed v p) ∧ ¬s
      p) → (∀ (p : C), (committed ((looks ((looks u scope)) scope)) p) ↔ (committed ((looks u
      scope)) p)) ∧ (∀ (p : C), (scope p) → ¬(committed ((looks u scope)) p)) ∧ (∀ (p : C), ¬scope
      p → ((committed ((looks u scope)) p) ↔ (committed u p))) := by
  intro U C committed looks u scope rule
  have cancel : ∀ p, scope p → ¬committed (looks u scope) p :=
    fun p s h => ((rule u scope p).mp h).2 s
  refine ⟨?_,cancel,?_⟩
  · intro p
    have outer := rule (looks u scope) scope p
    exact ⟨fun h => (outer.mp h).1,fun h => outer.mpr ⟨h,((rule u scope p).mp h).2⟩⟩
  · intro p n
    exact ⟨fun h => ((rule u scope p).mp h).1,fun h => (rule u scope p).mpr ⟨h,n⟩⟩

/-- Ch. 2, pp. 107–108. The daylight judgment is accepted for this tie. Brandom describes the
disposition as usually reliable and allows correction by independent evidence. -/
theorem blueTieInElectricLight :
    ∀ (T L : Type) (callsGreen blue green : T → L → Prop) (tie : T) (lamp daylight : L),
      (callsGreen tie lamp) → (blue tie daylight) → ((blue tie daylight) → (blue tie lamp)) → (∀
      (t : T) (l : L), (blue t l) → ¬green t l) → (blue tie lamp) ∧ ¬green tie lamp ∧ ¬(∀ (t : T)
      (l : L), (callsGreen t l) → (green t l)) := by
  intro T L calls blue green tie lamp day initial checked unchanged excludes
  have b := unchanged checked
  have n := excludes tie lamp b
  exact ⟨b,n,fun all => n (all tie lamp initial)⟩

/-- Ch. 2, pp. 108–110. This is the source of immunity to error that Brandom takes to make an
appearance avowal unsuitable as an epistemic foundation. Partial scope requires a separate
account. -/
theorem noEvidenceFromAnEmptyCommitment :
    ∀ (C : Type) (claim withheld falsehood : C → Prop) (supports : C → C → Prop), (∀ (p : C),
      (claim p) → (withheld p)) → ¬(∃ (p : C), (claim p) ∧ ¬withheld p ∧ (falsehood p)) ∧ ¬(∃ (p q
      : C), (claim p) ∧ ¬withheld p ∧ (supports p q)) := by
  intro C claim withheld falsehood supports all
  constructor
  · rintro ⟨p,c,n,_⟩
    exact n (all p c)
  · rintro ⟨p,_,c,n,_⟩
    exact n (all p c)

/-- Ch. 2, pp. 109–110. The same withholding rule applies with the scope restricted to redness
in (ii) and extended to existence in (iii). Conflict here records the effect of denying one of
the two relevant commitments. -/
theorem denyingTheAppleAndDenyingRed :
    ∀ (U C : Type) (committed conflicts : U → C → Prop) (looks : U → (C → Prop) → U) (deny : C →
      C) (apple red : C) (plain : U), apple ≠ red → (committed plain apple) → (committed plain
      red) → (∀ (u : U) (s : C → Prop) (p : C), (committed ((looks u s)) p) ↔ (committed u p) ∧ ¬s
      p) → (∀ (u : U) (p : C), (conflicts u ((deny p))) ↔ (committed u p)) → (∃ (second third :
      U), second = (looks plain ((fun (p : C) => p = red))) ∧ third = (looks plain ((fun (p : C)
      => p = red ∨ p = apple))) ∧ ((conflicts plain ((deny apple))) ∧ (conflicts second ((deny
      apple))) ∧ ¬(conflicts third ((deny apple)))) ∧ ((conflicts plain ((deny red))) ∧
      ¬(conflicts second ((deny red))) ∧ ¬(conflicts third ((deny red))))) := by
  intro U C committed conflicts looks deny apple red plain distinct a r rule test
  let quality := fun p => p = red
  let both := fun p => p = red ∨ p = apple
  have suspend : ∀ (s : C → Prop) p, s p → ¬conflicts (looks plain s) (deny p) := by
    intro s p h c
    exact ((rule plain s p).mp ((test _ p).mp c)).2 h
  have survives : committed (looks plain quality) apple := (rule plain quality apple).mpr ⟨a,distinct⟩
  exact ⟨looks plain quality,looks plain both,rfl,rfl,
    ⟨(test _ _).mpr a,(test _ _).mpr survives,suspend both apple (Or.inr rfl)⟩,
    (test _ _).mpr r,suspend quality red rfl,suspend both red (Or.inl rfl)⟩

/-- Ch. 2, p. 110. The sense-datum proposal licenses the move from a red look to an inner red
particular. Brandom presses for an explanation of the resulting disparity in determinacy. -/
theorem redWithoutAShade :
    ∀ (O S : Type) (redParticular : O → Prop) (hasShade : O → S → Prop) (looksShade : S → Prop)
      (looksRed : Prop), looksRed → (∀ (s : S), ¬looksShade s) → (∀ (x : O), (redParticular x) →
      (∃ (s : S), (hasShade x s))) → (looksRed → (∃ (x : O), (redParticular x))) → (∃ (x : O) (s :
      S), (redParticular x) ∧ (hasShade x s) ∧ ¬looksShade s) := by
  intro O S red shade looks looksRed generic none definite datum
  obtain ⟨x,r⟩ := datum generic
  obtain ⟨s,h⟩ := definite x r
  exact ⟨x,s,r,h,none s⟩

/-- Ch. 2, pp. 105–109, cf. Ch. 3, p. 126. The dependence is conditional on Sellars’s account
of the practice. Brandom notes on page 106 that the parable is not a proof about every
possible route of acquisition. -/
theorem withholdingAnAvailableClaim :
    ∀ (A C : Type) (usesLooks canJudge canWithhold : A → C → Prop), (∀ (a : A) (p : C), (usesLooks
      a p) → (canWithhold a p)) → (∀ (a : A) (p : C), (canWithhold a p) → (canJudge a p)) → (∀ (a
      : A) (p : C), (usesLooks a p) → (canJudge a p) ∧ (canWithhold a p)) ∧ (∀ (a : A), (∃ (p :
      C), (usesLooks a p)) → (∃ (p : C), (usesLooks a p) ∧ (canJudge a p))) := by
  intro A C uses canJudge canWithhold account needs
  have corresponding : ∀ a p, uses a p → canJudge a p := fun a p u => needs a p (account a p u)
  refine ⟨fun a p u => ⟨corresponding a p u,account a p u⟩,?_⟩
  rintro a ⟨p,u⟩
  exact ⟨p,u,corresponding a p u⟩

/-- Ch. 2, pp. 111–113. The proof extracts the minimal consequence of Brandom’s holism. It
says nothing about whether all the required concepts are acquired at once. -/
theorem otherConceptsNeeded :
    ∀ (C : Type) (grasp : C → Prop) (needs : C → C → Prop), (∀ (p : C), (grasp p) → (∃ (q : C),
      (needs p q) ∧ p ≠ q)) → (∀ (p q : C), (grasp p) → (needs p q) → (grasp q)) → ¬(∃ (p : C), ∀
      (q : C), (grasp q) ↔ q = p) := by
  intro C grasp needs further mastery
  rintro ⟨p,only⟩
  have g := (only p).mpr rfl
  obtain ⟨q,n,d⟩ := further p g
  exact d ((only q).mp (mastery p q g n)).symm

/-- Ch. 2, pp. 112–113. Recognition concerns capacity to undertake this obligation. The
supposition that the two sign the same repayment schedule makes the effect of the banking
example explicit. It supplies no general rule of law. -/
theorem signingForThirtyYears :
    ∀ (A P : Type) (understandsBetter : A → A → Prop) (signs recognized : A → Prop) (scheduled : P
      → Prop) (liable : A → P → Prop) (seventeen twentyTwo : A), (∃ (p : P), (scheduled p)) → (∀
      (a : A) (p : P), (scheduled p) → ((liable a p) ↔ (signs a) ∧ (recognized a))) → (signs
      seventeen) → (signs twentyTwo) → (understandsBetter seventeen twentyTwo) → ¬recognized
      seventeen → (recognized twentyTwo) → (∀ (p : P), (scheduled p) → (liable twentyTwo p) ∧
      ¬liable seventeen p) ∧ (∃ (a b : A) (p : P), (signs a) ∧ (signs b) ∧ (understandsBetter a b)
      ∧ (scheduled p) ∧ (liable b p) ∧ ¬liable a p) := by
  intro A P better signs recognized scheduled liable young older due rule y o understands notYet yes
  have terms : ∀ p, scheduled p → liable older p ∧ ¬liable young p := by
    intro p h
    exact ⟨(rule older p h).mpr ⟨o,yes⟩,fun l => notYet ((rule young p h).mp l).2⟩
  obtain ⟨p,h⟩ := due
  exact ⟨terms,young,older,p,y,o,understands,h,terms p h⟩

/-- Ch. 2, pp. 112, 115–118. Page 117 restricts independence to the two components involved in
particular concepts. The preservation assumptions concern the earlier skills of the two
learners. -/
theorem learningGreenAndSeeingMesons :
    ∀ (L C T : Type) (responds grasps : T → L → C → Prop) (novice physicist : L) (green meson : C)
      (early trained : T), (responds early novice green) → ¬grasps early novice green → (grasps
      early physicist meson) → ¬responds early physicist meson → ((responds early novice green) →
      (responds trained novice green)) → ((grasps early physicist meson) → (grasps trained
      physicist meson)) → (grasps trained novice green) → (responds trained physicist meson) → (∃
      (l : L) (c : C), (responds early l c) ∧ ¬grasps early l c ∧ (responds trained l c) ∧ (grasps
      trained l c)) ∧ (∃ (l : L) (c : C), (grasps early l c) ∧ ¬responds early l c ∧ (grasps
      trained l c) ∧ (responds trained l c)) := by
  intro L C T responds grasps novice physicist green meson early trained says lacks knows unable keepR keepG learnt trainedEye
  exact ⟨⟨novice,green,says,lacks,keepR says,learnt⟩,
    physicist,meson,knows,unable,keepG knows,trainedEye⟩

/-- Ch. 2, pp. 114–116. The size predicate records an inferential consequence of applying the
concept. Citing the trail as a reason does not reconstruct the causal history of the original
utterance. -/
theorem muMesonAndHookedTrail :
    ∀ (C A : Type) (content : A → C) (derived : A → Prop) (justifies : C → C → Prop)
      (entailsMuchSmallerThanFinger : C → Prop) (meson trail : C) (report : A), (content report) =
      meson → ¬derived report → (justifies trail meson) → (entailsMuchSmallerThanFinger meson) →
      ¬entailsMuchSmallerThanFinger trail → (content report) ≠ trail ∧ (∃ (p : C), (justifies p
      ((content report))) ∧ ¬derived report) ∧ ¬(∀ (a : A), (∃ (p : C), (justifies p ((content
      a)))) → (derived a)) := by
  intro C A content derived justifies size meson trail report what direct reason small no
  have r : justifies trail (content report) := what.symm ▸ reason
  have d : content report ≠ trail := fun h => no ((what.symm.trans h) ▸ small)
  exact ⟨d,⟨trail,r,direct⟩,fun all => direct (all report ⟨trail,r⟩)⟩

/-- Ch. 2, pp. 115, 117–118. Brandom argues against a self-sufficient game with only
theoretical concepts. On page 118 he leaves open whether an isolated region such as pure
mathematics could be inferentially insulated. -/
theorem hearingAnInterlocutor :
    ∀ (L C : Type) (converses : L → Prop) (hearsAsSaid direct grasps : L → C → Prop), (∀ (l : L),
      (converses l) → (∃ (p : C), (hearsAsSaid l p))) → (∀ (l : L) (p : C), (hearsAsSaid l p) →
      (direct l p) ∧ (grasps l p)) → (∀ (l : L), (converses l) → (∃ (p : C), (direct l p) ∧
      (grasps l p)) ∧ ¬(∀ (p : C), (grasps l p) → ¬direct l p)) := by
  intro L C converses hears direct grasps uptake role l talk
  obtain ⟨p,h⟩ := uptake l talk
  obtain ⟨d,g⟩ := role l p h
  exact ⟨⟨p,d,g⟩,fun all => all p g d⟩

/-- Ch. 2, pp. 118–119. The exact sorting is a supposition Brandom makes about his possible
training. He raises doubts about extending it to concepts such as courage and cruelty. -/
theorem sortingThePotsherds :
    ∀ (S N : Type) (pile renamed : S → N → Prop) (toltec aztec : S → Prop) (engages grasp : N →
      Prop) (ping pong toltecName aztecName : N), (∀ (s : S), ((pile s ping) ↔ (toltec s)) ∧
      ((pile s pong) ↔ (aztec s))) → (∀ (s : S), ((renamed s toltecName) ↔ (pile s ping)) ∧
      ((renamed s aztecName) ↔ (pile s pong))) → (∀ (n : N), (grasp n) → (engages n)) → ¬engages
      toltecName → ¬engages aztecName → (∀ (s : S), ((renamed s toltecName) ↔ (toltec s)) ∧
      ((renamed s aztecName) ↔ (aztec s))) ∧ ¬grasp toltecName ∧ ¬grasp aztecName := by
  intro S N pile renamed toltec aztec engages grasp ping pong t a correct relabel need nt na
  refine ⟨fun s => ?_,fun g => nt (need t g),fun g => na (need a g)⟩
  exact ⟨(relabel s).1.trans (correct s).1,(relabel s).2.trans (correct s).2⟩

end PhilosophyLean.Brandom.Observation

namespace PhilosophyLean.Brandom.Empiricism

/-- Ch. 3, pp. 123–126. The color-blind speaker in Brandom’s example can reason with green but
lacks this visual discrimination. The parrot has the discrimination without the inferential
ability. -/
theorem greenForColorBlindSpeakers :
    ∀ (A : Type) (discriminates reasonsWithGreen observesGreen : A → Prop) (parrot colorBlind :
      A), (∀ (a : A), (observesGreen a) → (discriminates a) ∧ (reasonsWithGreen a)) →
      (discriminates parrot) → ¬reasonsWithGreen parrot → (reasonsWithGreen colorBlind) →
      ¬discriminates colorBlind → ¬observesGreen parrot ∧ ¬observesGreen colorBlind ∧ ¬(∀ (a : A),
      (discriminates a) → (observesGreen a)) ∧ ¬(∀ (a : A), (reasonsWithGreen a) → (observesGreen
      a)) := by
  intro A discr reasons reports parrot speaker both p nr r nd
  have np : ¬reports parrot := fun h => nr (both parrot h).2
  have ns : ¬reports speaker := fun h => nd (both speaker h).1
  exact ⟨np,ns,fun sufficient => np (sufficient _ p),fun sufficient => ns (sufficient _ r)⟩

/-- Ch. 3, pp. 123, 126, 131. The existence of such a connection is the missing premise
Brandom identifies. He does not attribute this extended argument to Sellars. -/
theorem dependenceOnPrimaryQualities :
    ∀ (V C : Type) (masters : V → C → Prop) (primary secondary : C → Prop) (requires : C → C →
      Prop), (∀ (p : C), (primary p) → ¬secondary p) → (∀ (v : V) (p q : C), (masters v p) →
      (requires p q) → (masters v q)) → (∀ (v : V), (∃ (p : C), (masters v p) ∧ (secondary p)) →
      (∃ (r q : C), (masters v r) ∧ (requires r q) ∧ (primary q))) → ¬(∃ (v : V), (∃ (p : C),
      (masters v p)) ∧ (∀ (p : C), (masters v p) → (secondary p))) := by
  intro V C masters primary secondary requires apart closure bridge
  rintro ⟨v,⟨p,m⟩,only⟩
  obtain ⟨r,q,mr,need,first⟩ := bridge v ⟨p,m,only p m⟩
  exact apart q first (only q (closure v r q mr need))

/-- Ch. 3, pp. 127–128. This is a logical illustration of Brandom’s point about the expressive
limits of extensional conditionals on actual experiences. -/
theorem turningAndCuttingNotPerformed :
    ∀ (T : Type) (turn cut redBack whiteInside : T → Prop), (∀ (t : T), ¬turn t ∧ ¬cut t) → (∀ (t
      : T), (turn t) → (redBack t)) ∧ (∀ (t : T), (turn t) → ¬redBack t) ∧ (∀ (t : T), (cut t) →
      (whiteInside t)) ∧ (∀ (t : T), (cut t) → ¬whiteInside t) := by
  intro T turn cut red white absent
  exact ⟨fun t h => ((absent t).1 h).elim,fun t h => ((absent t).1 h).elim,fun t h => ((absent t).2 h).elim,fun t h => ((absent t).2 h).elim⟩

/-- Ch. 3, pp. 127–129. The consistency assumption concerns a feasible intervention. Chapter 3
emphasizes this modal demand before taking up Sellars’s point about specifying the antecedent. -/
theorem appleBackAndCounterfactuals :
    ∀ (T : Type) (turn cut redBack whiteInside : T → Prop) (would : (T → Prop) → (T → Prop) →
      Prop), (∀ (t : T), ¬turn t ∧ ¬cut t) → (would turn redBack) → (would cut whiteInside) →
      ((would turn redBack) → ¬(would turn ((fun (t : T) => ¬redBack t)))) → ((would cut
      whiteInside) → ¬(would cut ((fun (t : T) => ¬whiteInside t)))) → ¬(∀ (r : T → Prop), (would
      turn r) ↔ (∀ (t : T), (turn t) → (r t))) ∧ ¬(∀ (r : T → Prop), (would cut r) ↔ (∀ (t : T),
      (cut t) → (r t))) := by
  intro T turn cut red white would absent yes whiteFlesh onTurning onCutting
  obtain ⟨_,no,_,dark⟩ := turningAndCuttingNotPerformed T turn cut red white absent
  constructor
  · exact fun translate => onTurning yes ((translate (fun t => ¬red t)).mpr no)
  · exact fun translate => onCutting whiteFlesh ((translate (fun t => ¬white t)).mpr dark)

/-- Ch. 3, pp. 128–131. The meter example targets an instrumentalist reconstruction. The claim
about all adequate specifications is Brandom’s substantive premise. -/
theorem specifyingTheMeter :
    ∀ (V C : Type) (theoretical : V → Prop) (usesBefore usesAfter : C → V → Prop) (meterTest : C →
      Prop), (∃ (c : C), (meterTest c) ∧ (∀ (v : V), (usesAfter c v) → ¬theoretical v)) → (∀ (c :
      C), (meterTest c) → (∃ (v : V), (usesBefore c v) ∧ (theoretical v))) → (∃ (c : C),
      (meterTest c) ∧ (∀ (v : V), (usesAfter c v) → ¬theoretical v) ∧ (∃ (v : V), (usesBefore c v)
      ∧ (theoretical v))) ∧ ¬(∃ (c : C), (meterTest c) ∧ (∀ (v : V), (usesBefore c v) ∨ (usesAfter
      c v) → ¬theoretical v)) := by
  intro V C theoretical before after meter witness need
  obtain ⟨c,m,obs⟩ := witness
  refine ⟨⟨c,m,obs,need c m⟩,?_⟩
  rintro ⟨d,h,gone⟩
  obtain ⟨v,b,t⟩ := need d h
  exact gone v (.inl b) t

/-- Ch. 3, pp. 134–136, 140–142. Page 136 distinguishes doing something from making a
statement. The commitment rule and the possibility of lacking the words come from Brandom’s
reconstruction on page 141. -/
theorem endorsingCopperInferences :
    ∀ (A C : Type) (practices : A → C → C → Prop) (committed says canFormulate : A → C → Prop)
      (pureCopper conducts law : C), (∀ (a : A), (practices a pureCopper conducts) ↔ (committed a
      law)) → (∀ (a : A) (p : C), (says a p) → (committed a p) ∧ (canFormulate a p)) → (∃ (a : A),
      (practices a pureCopper conducts) ∧ ¬canFormulate a law) → (∀ (a : A), (says a law) →
      (practices a pureCopper conducts)) ∧ (∃ (a : A), (practices a pureCopper conducts) ∧
      (committed a law) ∧ ¬says a law) := by
  intro A C practices committed says canFormulate pureCopper conducts law joint asserts witness
  obtain ⟨a,h,absent⟩ := witness
  exact ⟨fun b s => (joint b).mpr (asserts b law s).1,
    a,h,(joint a).mp h,fun s => absent (asserts a law s).2⟩

/-- Ch. 3, pp. 138–140. The weather connection is taken for the ordinary cases of the example.
Sellars’s point about what is conveyed is interpreted through the embedding test by Brandom. -/
theorem clearSkyInAnAntecedent :
    ∀ (W : Type) (clear raining assertsClear believesClear : W → Prop), (∀ (w : W), (clear w) →
      ¬raining w) → (∀ (w : W), (assertsClear w) → (believesClear w)) → (∃ (w : W), (clear w) ∧
      ¬believesClear w) → (∃ (w : W), (clear w) ∧ ¬raining w ∧ ¬assertsClear w) ∧ ¬(∀ (w : W),
      (clear w) → (believesClear w)) := by
  intro W clear rain asserts believes weather sincerity witness
  obtain ⟨w,c,n⟩ := witness
  exact ⟨⟨w,c,weather w c,fun a => n (sincerity w a)⟩,fun all => n (all w c)⟩

/-- Ch. 3, pp. 141–142. The predicate records continued support for the inference under an
extra hypothesis, not whether a date or a beetle causes a chase. -/
theorem tuesdayAndTheDistantBeetle :
    ∀ (C : Type) (follows : (C → Prop) → C → Prop) (base : C → Prop) (chase tuesday beetleMoves
      heartStops : C), (follows base chase) → (follows ((fun (p : C) => (base p) ∨ p = tuesday))
      chase) → (follows ((fun (p : C) => (base p) ∨ p = beetleMoves)) chase) → ¬(follows ((fun (p
      : C) => (base p) ∨ p = heartStops)) chase) → (∃ (p : C), (follows ((fun (q : C) => (base q)
      ∨ q = p)) chase)) ∧ (∃ (p : C), ¬(follows ((fun (q : C) => (base q) ∨ q = p)) chase)) ∧ ¬(∀
      (s t : C → Prop) (q : C), (follows s q) → (∀ (p : C), (s p) → (t p)) → (follows t q)) ∧ (∀
      (p : C), p = tuesday ∨ p = beetleMoves → (follows ((fun (q : C) => (base q) ∨ q = p))
      chase)) := by
  intro C follows base chase tuesday beetle heart ordinary day move stopped
  refine ⟨⟨tuesday,day⟩,⟨heart,stopped⟩,?_,?_⟩
  · intro monotone
    exact stopped (monotone base _ chase ordinary (fun _ h => .inl h))
  · intro p which
    rcases which with rfl|rfl
    · exact day
    · exact move

/-- Ch. 3, pp. 141–142. The two correspondences are taken separately from page 142. They let
one follow through the same combination of statuses. -/
theorem statusOfALawAndOfAnInference :
    ∀ (I L : Type) (law : I → L) (committed entitled : I → Prop) (committedToLaw entitledToLaw : L
      → Prop), (∀ (i : I), (committed i) ↔ (committedToLaw ((law i)))) → (∀ (i : I), (entitled i)
      ↔ (entitledToLaw ((law i)))) → ((∃ (i : I), (committed i) ∧ ¬entitled i) ↔ (∃ (i : I),
      (committedToLaw ((law i))) ∧ ¬(entitledToLaw ((law i))))) := by
  intro I L law c e lc le comm ent
  constructor
  · rintro ⟨i,h,n⟩
    exact ⟨i,(comm i).mp h,fun t => n ((ent i).mpr t)⟩
  · rintro ⟨i,h,n⟩
    exact ⟨i,(comm i).mpr h,fun t => n ((ent i).mp t)⟩

/-- Ch. 3, pp. 133–136, 141–144. This is Brandom’s reply to the alleged Humean predicament.
The argument gives no particular empirical law in advance. -/
theorem noDescriptionWithoutLawlikeInferences :
    ∀ (A C I : Type) (describes : A → C → Prop) (usesLaw : A → C → I → Prop) (canExplicate : A → I
      → Prop), (∀ (a : A) (c : C), (describes a c) → (∃ (i : I), (usesLaw a c i))) → (∀ (a : A) (c
      : C) (i : I), (usesLaw a c i) → (canExplicate a i)) → ¬(∃ (a : A), (∃ (c : C), (describes a
      c)) ∧ (∀ (i : I), ¬canExplicate a i)) := by
  intro A C I describes uses canExplicate needs ready
  rintro ⟨a,⟨c,d⟩,none⟩
  obtain ⟨i,h⟩ := needs a c d
  exact none i (ready a c i h)

/-- Ch. 3, pp. 141–143. Retaining or retracting an inference records the learner’s practical
assessment. On page 141 Brandom allows this assessment to be mistaken and incomplete. -/
theorem somePracticalAssessment :
    ∀ (A C I H : Type) (grasps : A → C → Prop) (uses : I → C → Prop) (takesAsGood : A → I → Prop)
      (retains retracts : A → I → H → Prop), (∀ (a : A) (c : C), (grasps a c) → (∃ (i : I), (uses
      i c) ∧ (takesAsGood a i))) → (∀ (a : A) (i : I), (takesAsGood a i) → (∃ (h : H), (retains a
      i h) ∨ (retracts a i h))) → (∀ (a : A) (c : C), (∀ (i : I) (h : H), (uses i c) → ¬retains a
      i h ∧ ¬retracts a i h) → ¬grasps a c) := by
  intro A C I H grasps uses good retains retracts role assess a c none g
  obtain ⟨i,u,h⟩ := role a c g
  obtain ⟨k,decided⟩ := assess a i h
  exact decided.elim (none i k u).1 (none i k u).2

end PhilosophyLean.Brandom.Empiricism

namespace PhilosophyLean.Brandom.Updating

/-- Ch. 4, pp. 145–149. Brandom identifies the possible worlds and their accessibility
relation among the modal primitives. The reverse implication in this reconstruction uses the
class of accessible worlds itself as an admissible proposition. -/
theorem necessityOverAccessibleWorlds :
    ∀ (W : Type) (accessible : W → W → Prop) (necessary : W → (W → Prop) → Prop), (∀ (u : W) (p :
      W → Prop), (necessary u p) ↔ (∀ (v : W), (accessible u v) → (p v))) → (∀ (u v : W),
      (accessible u v) ↔ (∀ (p : W → Prop), (necessary u p) → (p v))) := by
  intro W accessible necessary semantics u v
  constructor
  · intro a p n
    exact (semantics u p).mp n v a
  · intro all
    have own : necessary u (accessible u) := (semantics u _).mpr (fun _ h => h)
    exact all _ own

/-- Ch. 4, pp. 155–157. In Figure 4.2 the PP-necessity arrow runs from the required practice
to the dependent practice. The first premise comes from the account of what looks users do. -/
theorem presuppositionOfLooksTalk :
    ∀ (A C : Type) (usesLooks usesIs withholds undertakes : A → C → Prop), (∀ (a : A) (p : C),
      (usesLooks a p) → (withholds a p)) → (∀ (a : A) (p : C), (withholds a p) → (undertakes a p))
      → (∀ (a : A) (p : C), (undertakes a p) → (usesIs a p)) → (∀ (a : A) (p : C), (usesLooks a p)
      → (usesIs a p)) ∧ ¬(∃ (a : A) (p : C), (usesLooks a p) ∧ ¬usesIs a p) := by
  intro A C looks isUse withholds undertakes analysis need enough
  have h := fun a p u => enough a p (need a p (analysis a p u))
  exact ⟨h,fun ⟨a,p,u,n⟩ => n (h a p u)⟩

/-- Ch. 2, p. 104, cf. Ch. 4, pp. 155–158. Figure 4.3 applies the same form of practical
dependence to another case. The first premise concerns the potential use of the content, not
derivation of the report. -/
theorem presuppositionOfReportTalk :
    ∀ (A C : Type) (observes canReasonWith : A → C → Prop) (usesAsReason : A → C → C → Prop), (∀
      (a : A) (p : C), (observes a p) → (∃ (q : C), (usesAsReason a p q))) → (∀ (a : A) (p q : C),
      (usesAsReason a p q) → (canReasonWith a p) ∧ (canReasonWith a q)) → (∀ (a : A) (p : C),
      (observes a p) → (canReasonWith a p) ∧ (∃ (q : C), (usesAsReason a p q) ∧ (canReasonWith a
      q))) := by
  intro A C observes reason uses premise infer a p o
  obtain ⟨q,r⟩ := premise a p o
  exact ⟨(infer a p q r).1,q,r,(infer a p q r).2⟩

/-- Ch. 4, pp. 161–162, 166. Ryle’s example connects the colloquial denial of a hypothetical
with a modal claim. The two formulations use the same range of possibilities. -/
theorem underALadder :
    ∀ (W : Type) (possible underLadder grief : W → Prop), (∀ (w : W), (grief w) ∨ ¬grief w) → ((∀
      (w : W), (possible w) → (underLadder w) → (grief w)) ↔ ¬(∃ (w : W), (possible w) ∧
      (underLadder w) ∧ ¬grief w)) ∧ ((∃ (w : W), (possible w) ∧ (underLadder w) ∧ ¬grief w) → ¬(∀
      (w : W), (possible w) → (underLadder w) → (grief w))) := by
  intro W possible under grief cases
  have refute : (∃ w, possible w ∧ under w ∧ ¬grief w) → ¬(∀ w, possible w → under w → grief w) := by
    rintro ⟨w,p,u,n⟩ all
    exact n (all w p u)
  refine ⟨⟨fun all h => refute h all,?_⟩,refute⟩
  intro none w p u
  exact (cases w).resolve_right (fun n => none ⟨w,p,u,n⟩)

/-- Ch. 4, pp. 162–163. Brandom uses a random draw to show that an accidental generalization
can support a counterfactual within a specific range. No probability distribution is needed
for the universal claim. -/
theorem drawingFromThePocket :
    ∀ (C D : Type) (inPocket copper : C → Prop) (allowed : D → Prop) (picked : D → C), (∀ (c : C),
      (inPocket c) → (copper c)) → (∀ (d : D), (allowed d) → (inPocket ((picked d)))) → ((∃ (d :
      D), (allowed d)) → (∃ (c : C), (inPocket c) ∧ (copper c))) ∧ (∀ (d : D), (allowed d) →
      (copper ((picked d)))) := by
  intro C D pocket copper allowed picked all draw
  constructor
  · rintro ⟨d,a⟩
    exact ⟨picked d,draw d a,all _ (draw d a)⟩
  · exact fun d a => all _ (draw d a)

def checkEntry {I : Type} [DecidableEq I] (i : I) : (xs : List I) → Decidable (i ∈ xs)
  | [] => .isFalse fun h => nomatch h
  | x :: xs =>
    if e : i = x then .isTrue (e ▸ List.Mem.head _)
    else
      match checkEntry i xs with
      | .isTrue h => .isTrue (.tail _ h)
      | .isFalse h => .isFalse fun m => by
        cases m with
        | head => exact e rfl
        | tail _ t => exact h t
def review {I B : Type} [DecidableEq I] (candidates : B → List I) (changes : List B) (i : I) :=
  letI : (xs : List I) → Decidable (i ∈ xs) := checkEntry i
  changes.filter (fun b => decide (i ∈ candidates b))
def retain {I B : Type} [DecidableEq I] (candidates : B → List I) (changes : List B) (i : I) :=
  letI : (xs : List I) → Decidable (i ∈ xs) := checkEntry i
  changes.filter (fun b => decide (i ∉ candidates b))

/-- Ch. 4, pp. 165–166. This implements the finite procedure in note 18. Being outside the
review list is assessed relative to the supplied list of changes. -/
theorem changesByInference :
    ∀ (I B : Type) (eqI : (DecidableEq I)) (candidates : B → (List I)) (changes : (List B)) (i :
      I) (b : B), (b ∈ (review candidates changes i) ↔ b ∈ changes ∧ i ∈ (candidates b)) ∧ (b ∈
      (retain candidates changes i) ↔ b ∈ changes ∧ ¬(i ∈ (candidates b))) ∧ (b ∈ changes ↔ b ∈
      (review candidates changes i) ∨ b ∈ (retain candidates changes i)) ∧ ¬(b ∈ (review
      candidates changes i) ∧ b ∈ (retain candidates changes i)) := by
  intro I B eqI candidates changes i b
  letI : (xs : List I) → Decidable (i ∈ xs) := checkEntry i
  have filtering (P : B → Prop) [dec : DecidablePred P] (xs : List B) :
      b ∈ xs.filter (fun y => decide (P y)) ↔ b ∈ xs ∧ P b := by
    induction xs with
    | nil => exact ⟨fun h => (nomatch h),fun h => (nomatch h.1)⟩
    | cons x ys ih =>
      by_cases hx : P x
      · rw [List.filter_cons_of_pos ys (decide_eq_true hx)]
        constructor
        · intro occ
          cases occ with
          | head => exact ⟨.head _,hx⟩
          | tail _ h => exact ⟨.tail _ (ih.mp h).1,(ih.mp h).2⟩
        · rintro ⟨occ,p⟩
          cases occ with
          | head => exact .head _
          | tail _ h => exact .tail _ (ih.mpr ⟨h,p⟩)
      · have h : ¬decide (P x) = true := fun y => hx (of_decide_eq_true y)
        rw [List.filter_cons_of_neg ys h]
        refine ⟨fun a => ⟨.tail _ (ih.mp a).1,(ih.mp a).2⟩,?_⟩
        rintro ⟨occ,p⟩
        cases occ with
        | head => exact (hx p).elim
        | tail _ m => exact ih.mpr ⟨m,p⟩
  have r : b ∈ review candidates changes i ↔ b ∈ changes ∧ i ∈ candidates b := by
    exact filtering (fun y => i ∈ candidates y) changes
  have t : b ∈ retain candidates changes i ↔ b ∈ changes ∧ ¬i ∈ candidates b := by
    exact filtering (fun y => i ∉ candidates y) changes
  refine ⟨r,t,?_,fun ⟨a,d⟩ => (t.mp d).2 (r.mp a).2⟩
  constructor
  · intro m
    by_cases h : i ∈ candidates b
    · exact .inl (r.mpr ⟨m,h⟩)
    · exact .inr (t.mpr ⟨m,h⟩)
  · exact fun h => h.elim (fun p => (r.mp p).1) (fun p => (t.mp p).1)

/-- Ch. 4, pp. 165–166. Brandom’s procedure supplies a practical range of robustness. The
criterion compares this range with a separate assessment of actual defeat. -/
theorem retentionAlongJustifiedInferences :
    ∀ (I B : Type) (eqI : (DecidableEq I)) (candidates : B → (List I)) (changes : (List B))
      (reliedOn : I → Prop) (defeats : B → I → Prop), (∀ (b : B) (i : I), b ∈ changes → (reliedOn
      i) → (defeats b i) → i ∈ (candidates b)) ↔ (∀ (i : I) (b : B), (reliedOn i) → b ∈ (retain
      candidates changes i) → ¬defeats b i) := by
  intro I B eqI candidates changes used defeats
  constructor
  · intro catches i b u kept loss
    obtain ⟨listed,n⟩ := (changesByInference I B eqI candidates changes i b).2.1.mp kept
    exact n (catches b i listed u loss)
  · intro safe b i listed u loss
    letI : (xs : List I) → Decidable (i ∈ xs) := checkEntry i
    by_cases h : i ∈ candidates b
    · exact h
    · have k := (changesByInference I B eqI candidates changes i b).2.1.mpr ⟨listed,h⟩
      exact (safe i b u k loss).elim

/-- Ch. 4, pp. 165–166. Complementation in note 18 reverses inclusion within the listed
domain. The result concerns the practitioner’s discriminations rather than the actual quality
of the inference. -/
theorem smallerRangeWithMoreReviews :
    ∀ (I B : Type) (eqI : (DecidableEq I)) (first more : B → (List I)) (changes : (List B)) (i :
      I), (∀ (b : B), b ∈ changes → i ∈ (first b) → i ∈ (more b)) → (∃ (b : B), b ∈ changes ∧ i ∈
      (more b) ∧ ¬(i ∈ (first b))) → (∀ (b : B), b ∈ (retain more changes i) → b ∈ (retain first
      changes i)) ∧ (∃ (b : B), b ∈ (retain first changes i) ∧ ¬(b ∈ (retain more changes i))) := by
  intro I B eqI first more changes i incl extra
  constructor
  · intro b m
    obtain ⟨c,n⟩ := (changesByInference I B eqI more changes i b).2.1.mp m
    exact (changesByInference I B eqI first changes i b).2.1.mpr ⟨c,fun h => n (incl b c h)⟩
  · obtain ⟨b,c,y,n⟩ := extra
    exact ⟨b,(changesByInference I B eqI first changes i b).2.1.mpr ⟨c,n⟩,fun k => ((changesByInference I B eqI more changes i b).2.1.mp k).2 y⟩

/-- Ch. 4, pp. 163–165. These judgments are Brandom’s successive suppositions about reliance
on the match inference. They do not purport to establish a physical shielding law. -/
theorem matchInMagneticField :
    ∀ (H : Type) (licensed : (List H) → Prop) (field cage lowOxygen : H), (licensed ([])) →
      ¬(licensed ([field])) → (licensed ([field , cage])) → ¬(licensed ([field , cage ,
      lowOxygen])) → ¬(∀ (hs : (List H)) (h : H), (licensed hs) → (licensed (hs ++ [h]))) ∧ ¬(∀
      (hs : (List H)) (h : H), ¬licensed hs → ¬(licensed (hs ++ [h]))) ∧ (∃ (hs : (List H)),
      (licensed hs) ∧ ¬(licensed (hs ++ [lowOxygen]))) := by
  intro H licensed field cage low initial defeated restored oxygen
  exact ⟨fun mono => defeated (mono [] field initial),fun permanent => permanent [field] cage defeated restored,⟨[field,cage],restored,oxygen⟩⟩

/-- Ch. 4, pp. 160–166. Brandom moves from updating to the modal expression of a practical
discrimination. This is the exclusion form only for the range the practitioner treats as
robust. -/
theorem expressingTheRetainedRange :
    ∀ (I B : Type) (eqI : (DecidableEq I)) (candidates : B → (List I)) (changes : (List B)) (i :
      I) (scope : B → Prop), (∀ (b : B), (scope b) → b ∈ changes) → ((∀ (b : B), (scope b) → b ∈
      (retain candidates changes i)) ↔ ¬(∃ (b : B), (scope b) ∧ b ∈ (review candidates changes
      i))) := by
  intro I B eqI candidates changes i scope listed
  constructor
  · rintro all ⟨b,s,r⟩
    exact (changesByInference I B eqI candidates changes i b).2.2.2 ⟨r,all b s⟩
  · intro n b s
    exact ((changesByInference I B eqI candidates changes i b).2.2.1.mp (listed b s)).resolve_left (fun r => n ⟨b,s,r⟩)

/-- Ch. 4, p. 166. Brandom uses inclusion of material incompatibilities to express
consequence. The proof stays with that relation as primitive. -/
theorem codaIsADog :
    ∀ (C : Type) (excludes : C → C → Prop) (dog mammal : C), (∀ (q : C), (excludes mammal q) →
      (excludes dog q)) → (∀ (q : C), ¬excludes dog q → ¬excludes mammal q) ∧ (∀ (r : C), (∀ (q :
      C), (excludes r q) → (excludes mammal q)) → (∀ (q : C), (excludes r q) → (excludes dog q))) := by
  intro C excludes dog mammal inclusion
  exact ⟨fun q d m => d (inclusion q m),fun r next q h => inclusion q (next q h)⟩

/-- Ch. 4, pp. 169–170. Brandom distinguishes the speaker’s readiness from what the assertion
requires. The mismatch is possible, not asserted of all speakers. -/
theorem redSwatchAndColoredSwatch :
    ∀ (C : Type) (asserts committed prepared : C → Prop) (red colored notGreen : C), (∀ (p : C),
      (asserts p) → (committed p)) → ((committed red) → (committed colored) ∧ (committed
      notGreen)) → (asserts red) → (committed colored) ∧ (committed notGreen) ∧ (¬prepared colored
      → (∃ (p : C), (committed p) ∧ ¬prepared p)) := by
  intro C asserts committed prepared red colored notGreen force consequences statement
  obtain ⟨c,n⟩ := consequences (force red statement)
  exact ⟨c,n,fun absent => ⟨colored,c,absent⟩⟩

/-- Ch. 4, pp. 168–169, 172. This constructs just the permissions generated by Brandom’s two
circumstances of application. It does not assert that every licensed sentence has been
uttered, or exclude other ways to acquire permission. -/
theorem sayingWhatOneAttributes :
    ∀ (A C S : Type) (asCommitted asEntitled : A → C → Prop) (commitmentSentence
      entitlementSentence : A → C → S), (∃ (licensed : S → Prop), (∀ (a : A) (p : C), (asCommitted
      a p) → (licensed ((commitmentSentence a p)))) ∧ (∀ (a : A) (p : C), (asEntitled a p) →
      (licensed ((entitlementSentence a p)))) ∧ (∀ (s : S), (licensed s) → (∃ (a : A) (p : C),
      ((asCommitted a p) ∧ s = (commitmentSentence a p)) ∨ ((asEntitled a p) ∧ s =
      (entitlementSentence a p)))) ∧ (∀ (other : S → Prop), (∀ (a : A) (p : C), (asCommitted a p)
      → (other ((commitmentSentence a p)))) → (∀ (a : A) (p : C), (asEntitled a p) → (other
      ((entitlementSentence a p)))) → (∀ (s : S), (licensed s) → (other s)))) := by
  intro A C S asC asE cs es
  let licensed := fun s => ∃ a p, (asC a p ∧ s = cs a p) ∨ (asE a p ∧ s = es a p)
  refine ⟨licensed,fun a p h => ⟨a,p,.inl ⟨h,rfl⟩⟩,fun a p h => ⟨a,p,.inr ⟨h,rfl⟩⟩,fun _ h => h,?_⟩
  intro other fromC fromE s h
  obtain ⟨a,p,which⟩ := h
  rcases which with ⟨c,rfl⟩|⟨e,rfl⟩
  · exact fromC a p c
  · exact fromE a p e

/-- Ch. 4, pp. 150–153. This gives a route from the claim about content to a claim about use.
In note 4 Brandom places Kant’s emphasis on empirical judging, Sellars’s on the content of
determinate concepts. -/
theorem lawInContentAndInUse :
    ∀ (C L J : Type) (uses : J → C → Prop) (constitutive : C → L → Prop) (incurs : J → L → Prop),
      (∀ (j : J) (c : C) (l : L), (uses j c) → (constitutive c l) → (incurs j l)) → (∀ (c : C), (∃
      (l : L), (constitutive c l)) → (∃ (l : L), ∀ (j : J), (uses j c) → (incurs j l))) := by
  intro C L J uses constitutive incurs application c existsLaw
  obtain ⟨l,h⟩ := existsLaw
  exact ⟨l,fun j u => application j c l u h⟩

/-- Ch. 4, pp. 149–150. Brandom’s contrast uses the lighting and asteroid hypotheses. The
living animal and the mat are understood to be on Earth. -/
theorem catOnTheMat :
    ∀ (W : Type) (lightChange lifeExtinct livingCatOnMat lifePresent : W → Prop), (∃ (w : W),
      (lightChange w) ∧ (livingCatOnMat w)) → (∀ (w : W), (livingCatOnMat w) → (lifePresent w)) →
      (∀ (w : W), (lifeExtinct w) → ¬lifePresent w) → (∃ (w : W), (lightChange w) ∧ (lifePresent
      w)) ∧ ¬(∃ (w : W), (lifeExtinct w) ∧ (livingCatOnMat w)) := by
  intro W light extinct cat life possible animal extinction
  obtain ⟨w,l,c⟩ := possible
  exact ⟨⟨w,l,animal w c⟩,fun ⟨v,e,k⟩ => extinction v e (animal v k)⟩

/-- Ch. 4, pp. 163–165. Page 164 calls this reading trivial. In ordinary uses Brandom sees the
clause as acknowledging that there are potential defeaters the speaker has left unspecified. -/
theorem unlessItDoesNotLight :
    ∀ (C : Type) (strike lights proviso : C → Prop), (∀ (c : C), (lights c) ∨ ¬lights c) → (∀ (c :
      C), (proviso c) ↔ ¬((strike c) ∧ ¬lights c)) → (∀ (c : C), (strike c) → ((proviso c) ↔
      (lights c))) ∧ (∀ (c : C), (proviso c) ∧ (strike c) → (lights c)) := by
  intro C strike lights proviso definite meaning
  have same : ∀ c, strike c → (proviso c ↔ lights c) := by
    intro c struck
    constructor
    · intro h
      exact (definite c).resolve_right (fun n => (meaning c).mp h ⟨struck,n⟩)
    · exact fun l => (meaning c).mpr (fun h => h.2 l)
  exact ⟨same,fun c h => (same c h.2).mp h.1⟩

/-- Ch. 4, pp. 165–166. The second application checks the finite procedure of note 18. Only
membership, not order or repeated entries, is recovered. -/
theorem recoveringTheReviewLists :
    ∀ (I B : Type) (eqI : (DecidableEq I)) (eqB : (DecidableEq B)) (candidates : B → (List I))
      (changes : (List B)) (inferences : (List I)) (b : B) (i : I), b ∈ changes → i ∈ inferences →
      ((i ∈ (retain ((retain candidates changes)) inferences b) ↔ i ∈ (candidates b)) ∧ (i ∈
      (review ((retain candidates changes)) inferences b) ↔ ¬(i ∈ (candidates b)))) := by
  intro I B eqI eqB candidates changes inferences b i mb mi
  obtain ⟨_,first,_⟩ := changesByInference I B eqI candidates changes i b
  obtain ⟨r,t,_⟩ := changesByInference B I eqB (retain candidates changes) inferences b i
  constructor
  · constructor
    · intro h
      letI : (xs : List I) → Decidable (i ∈ xs) := checkEntry i
      by_cases known : i ∈ candidates b
      · exact known
      · exact ((t.mp h).2 (first.mpr ⟨mb,known⟩)).elim
    · exact fun h => t.mpr ⟨mi,fun m => (first.mp m).2 h⟩
  · exact ⟨fun h => (first.mp (r.mp h).2).2,fun n => r.mpr ⟨mi,first.mpr ⟨mb,n⟩⟩⟩

/-- Ch. 4, pp. 164–166. A dropped premise was functioning as a counter-defeater. The
conclusion concerns continued reliance on this particular inference. -/
theorem droppingTheCagePremise :
    ∀ (H : Type) (canRely : (H → Prop) → Prop) (field cage : H), field ≠ cage → (canRely ((fun (h
      : H) => h = field ∨ h = cage))) → ¬(canRely ((fun (h : H) => h = field))) → (∃ (s t : H →
      Prop), (canRely s) ∧ ¬canRely t ∧ (∀ (h : H), (t h) ↔ (s h) ∧ h ≠ cage) ∧ (t field)) := by
  intro H canRely field cage diff withCage alone
  refine ⟨fun h => h = field ∨ h = cage,fun h => h = field,withCage,alone,?_,rfl⟩
  intro h
  constructor
  · intro e
    exact ⟨Or.inl e,fun f => diff (e.symm.trans f)⟩
  · exact fun a => a.1.resolve_right a.2

/-- Ch. 4, pp. 162, 166. Chapter 4 supplies the pocket example and the criterion. Brandom
explicitly applies the criterion to silver in Between Saying and Doing, Lecture 5, p. 125. -/
theorem silverCompatibleWithPocket :
    ∀ (C : Type) (excludes : C → C → Prop) (actual : C → Prop) (inPocket copper silver : C),
      ((actual inPocket) → (actual copper)) → (excludes copper silver) → ¬excludes inPocket silver
      → ((actual inPocket) → (actual copper)) ∧ ¬(∀ (q : C), (excludes copper q) → (excludes
      inPocket q)) := by
  intro C excludes actual pocket copper silver fact clash possible
  exact ⟨fact,fun inclusion => possible (inclusion silver clash)⟩

/-- Ch. 4, pp. 171–172. The two directions in Brandom’s closing paragraph of section 5 concern
distinct statuses and may use different relations. -/
theorem warrantUpstreamCommitmentDownstream :
    ∀ (C : Type) (committed entitled : C → Prop) (transmitsWarrant transmitsCommitment : C → C →
      Prop) (claim : C), (committed claim) → (∀ (p q : C), (transmitsWarrant p q) → (entitled p) →
      (entitled q)) → (∀ (p q : C), (transmitsCommitment p q) → (committed p) → (committed q)) →
      (∃ (r : C), (transmitsWarrant r claim) ∧ (entitled r)) → (entitled claim) ∧ (∀ (s : C),
      (transmitsCommitment claim s) → (committed s)) := by
  intro C committed entitled warrants binds claim c justify carry witness
  obtain ⟨r,w,e⟩ := witness
  exact ⟨justify r claim w e,fun s step => carry claim s step c⟩

/-- Ch. 4, pp. 169–173. The example combines the swatch commitments of pages 169–170 with the
consequences of normative ascriptions on page 172. The requirement falls on the attributor.
Actual compliance is a separate matter. -/
theorem practicalConsequencesOfAttribution :
    ∀ (A C S : Type) (commitmentSentence entitlementSentence : A → C → S) (asserted : A → S →
      Prop) (mustAttributeCommitment mustAttributeEntitlement : A → A → C → Prop) (red colored
      notGreen : C), (∀ (b a : A) (p : C), (asserted b ((commitmentSentence a p))) →
      (mustAttributeCommitment b a p)) → (∀ (b a : A) (p : C), (asserted b ((entitlementSentence a
      p))) → (mustAttributeEntitlement b a p)) → (∀ (b a : A), (mustAttributeCommitment b a red) →
      (mustAttributeCommitment b a colored) ∧ (mustAttributeCommitment b a notGreen)) → (∀ (b a :
      A), (asserted b ((commitmentSentence a red))) → (mustAttributeCommitment b a red) ∧
      (mustAttributeCommitment b a colored) ∧ (mustAttributeCommitment b a notGreen) ∧ ((asserted
      b ((entitlementSentence a red))) → (mustAttributeEntitlement b a red))) := by
  intro A C S cs es asserted owesC owesE red colored notGreen commitment entitlement score b a h
  have c := commitment b a red h
  obtain ⟨d,n⟩ := score b a c
  exact ⟨c,d,n,entitlement b a red⟩

end PhilosophyLean.Brandom.Updating

namespace PhilosophyLean.Brandom.Modal

/-- Ch. 5, pp. 175–178. The sentences about the Greeks and Persians at Plataea come from
Frege. The range formulation draws on Brandom’s discussion of generality. Its converse takes a
range containing just one group of auxiliary judgments. -/
theorem plataeaInActiveAndPassive :
    ∀ (C A : Type) (derives : C → A → C → Prop) (greeksDefeatedPersians persiansDefeatedByGreeks :
      C), (∀ (a : A) (q : C), (derives greeksDefeatedPersians a q) ↔ (derives
      persiansDefeatedByGreeks a q)) ↔ (∀ (scope : A → Prop) (q : C), (∀ (a : A), (scope a) →
      (derives greeksDefeatedPersians a q)) ↔ (∀ (a : A), (scope a) → (derives
      persiansDefeatedByGreeks a q))) := by
  intro C A derives active passive
  constructor
  · intro same scope q
    exact ⟨fun h a s => (same a q).mp (h a s),fun h a s => (same a q).mpr (h a s)⟩
  · intro ranges a q
    have pair := ranges (fun x => x = a) q
    exact ⟨fun h => pair.mp (fun _ e => e.symm ▸ h) a rfl,
      fun h => pair.mpr (fun _ e => e.symm ▸ h) a rfl⟩

/-- Ch. 5, pp. 179–182. The example concerns a noninferential practice. Brandom appeals to
what the young monkeys do on hearing a call to explain why a classification of threats becomes
intelligible. -/
theorem responsesToVervetAlarms :
    ∀ (T C A : Type) (elicits : T → C → Prop) (response : C → A) (snake eagle leopard : T) (jump
      cover climb : A), (∃ (c : C), (elicits snake c)) → (∃ (c : C), (elicits eagle c)) → (∃ (c :
      C), (elicits leopard c)) → (∀ (c : C), (elicits snake c) → (response c) = jump) → (∀ (c :
      C), (elicits eagle c) → (response c) = cover) → (∀ (c : C), (elicits leopard c) → (response
      c) = climb) → jump ≠ cover → jump ≠ climb → cover ≠ climb → (∃ (s e l : C), (elicits snake
      s) ∧ (elicits eagle e) ∧ (elicits leopard l) ∧ (response s) = jump ∧ (response e) = cover ∧
      (response l) = climb ∧ s ≠ e ∧ s ≠ l ∧ e ≠ l) := by
  intro T C A elicits response snake eagle leopard jump cover climb s e l fromS fromE fromL jc jl cl
  obtain ⟨x,sx⟩ := s
  obtain ⟨y,ey⟩ := e
  obtain ⟨z,lz⟩ := l
  have a := fromS x sx
  have b := fromE y ey
  have c := fromL z lz
  exact ⟨x,y,z,sx,ey,lz,a,b,c,
    fun eq => jc (a.symm.trans ((congrArg response eq).trans b)),
    fun eq => jl (a.symm.trans ((congrArg response eq).trans c)),
    fun eq => cl (b.symm.trans ((congrArg response eq).trans c))⟩

/-- Ch. 5, pp. 184–186. The argument makes the empirical requirement exclusive of a wholly a
priori justification. Sellars keeps the first two theses on Brandom’s reading. -/
theorem physicalModalitiesAndAPrioriKnowledge :
    ∀ (C : Type) (physicalNecessity physicalPossibility conceptual needsExperience aPriori : C →
      Prop), (∃ (p : C), (physicalNecessity p) ∨ (physicalPossibility p)) → (∀ (p : C),
      (physicalNecessity p) ∨ (physicalPossibility p) → (conceptual p)) → (∀ (p : C),
      (physicalNecessity p) ∨ (physicalPossibility p) → (needsExperience p)) → (∀ (p : C),
      (needsExperience p) → ¬aPriori p) → (∃ (p : C), (conceptual p) ∧ (needsExperience p) ∧
      ¬aPriori p) ∧ ¬(∀ (p : C), (conceptual p) → (aPriori p)) := by
  intro C necessary possible concept empirical prior witness kind basis need
  obtain ⟨p,h⟩ := witness
  have c := kind p h
  have e := basis p h
  exact ⟨⟨p,c,e,need p e⟩,fun third => need p e (third p c)⟩

/-- Ch. 5, pp. 189–192. This derives a constraint on how conditionals can make the endorsement
explicit. The modal extension will also have to convey the range of robustness. -/
theorem conditionalForAnEndorsedInference :
    ∀ (C S : Type) (sentence : C → C → S) (endorses : C → C → Prop) (committed : S → Prop), (∀ (p
      q : C), (endorses p q) → (committed ((sentence p q)))) → (∀ (p q : C), (committed ((sentence
      p q))) → (endorses p q)) → (∀ (p q r s : C), (sentence p q) = (sentence r s) → ((endorses p
      q) ↔ (endorses r s))) := by
  intro C S sentence endorses committed introduce use p q r s e
  constructor
  · exact fun h => use r s (e ▸ introduce p q h)
  · exact fun h => use p q (e.symm ▸ introduce r s h)

/-- Ch. 5, p. 193. This diagnoses the modal fallacy in note 24 by setting q equal to p. In the
reverse direction, necessity of the premise supplies what the original move lacked. -/
theorem suppressingTheAntecedent :
    ∀ (W : Type) (accessible : W → Prop) (actual : W), (∀ (p q : W → Prop), (p actual) → (∀ (w :
      W), (accessible w) → (p w) → (q w)) → (∀ (w : W), (accessible w) → (q w))) ↔ (∀ (p : W →
      Prop), (p actual) → (∀ (w : W), (accessible w) → (p w))) := by
  intro W accessible actual
  constructor
  · exact fun rule p h => rule p p h (fun _ _ t => t)
  · exact fun all p q hp implication w a => implication w a (all p hp w a)

/-- Ch. 5, pp. 192–194. The examples are Brandom’s own tentative assessments. On page 194 a
singular explanation needs some range of robustness but need not cite an unrestricted covering
law. -/
theorem releasingTheBook :
    ∀ (H : Type) (stillFollows : H → Prop) (tuesday cooler tableMoved caught : H), (stillFollows
      tuesday) → (stillFollows cooler) → ¬stillFollows tableMoved → ¬stillFollows caught → (∃
      (range : H → Prop), (range tuesday) ∧ (range cooler) ∧ (∀ (h : H), (range h) → (stillFollows
      h)) ∧ ¬range tableMoved ∧ ¬range caught) ∧ ¬(∀ (h : H), (stillFollows h)) := by
  intro H still day cooler table caught d t blocks takes
  let range : H → Prop := fun h => h = day ∨ h = cooler
  have good : ∀ h, range h → still h := by
    intro h test
    rcases test with rfl|rfl
    · exact d
    · exact t
  exact ⟨⟨range,Or.inl rfl,Or.inr rfl,good,fun h => blocks (good _ h),fun h => takes (good _ h)⟩,fun all => takes (all caught)⟩

/-- Ch. 5, pp. 195–197. Brandom appeals to physical reasons for holding the laws fixed in the
counterfactual absence of concept users. Invariance within a history supplies the temporal
step only. -/
theorem unchangedBeforeConceptUsers :
    ∀ (H T : Type) (law users : H → T → Prop) (ours : H) (early now : T), (law ours now) → ¬users
      ours early → (∀ (h : H) (s t : T), (law h s) → (law h t)) → (law ours early) ∧ ¬users ours
      early ∧ ((∀ (h : H), (∀ (t : T), ¬users h t) → (law h early)) ↔ (∀ (h : H), (∀ (t : T),
      ¬users h t) → (∀ (s : T), (law h s)))) := by
  intro H T law users ours early now present absent invariant
  refine ⟨invariant ours now early present,absent,?_,?_⟩
  · exact fun atTime h n s => invariant h early s (atTime h n)
  · exact fun all h n => all h n early

/-- Ch. 5, pp. 195–198. This reads MR1–MR3 together. The case of the crucible on page 198 is
Brandom’s own example of a modal fact he regards as independent of concept users. Chapter 5
returns to the requirements on descriptive claims on pages 208–212. -/
theorem factsIndependentOfConceptUsers :
    ∀ (C H T : Type) (modal trueHere fact : C → Prop) (users : H → T → Prop) (holds : C → H → T →
      Prop) (law : C) (ours : H) (early now : T), (∀ (c : C), (fact c) ↔ (trueHere c)) → (∀ (c :
      C), (trueHere c) ↔ (holds c ours now)) → (modal law) → (holds law ours now) → ¬users ours
      early → (∀ (h : H) (s t : T), (holds law h s) → (holds law h t)) → (∀ (h : H), (∀ (t : T),
      ¬users h t) → (holds law h early)) → (∃ (c : C), (modal c) ∧ (trueHere c)) ∧ (∀ (c : C),
      (modal c) → (trueHere c) → (fact c)) ∧ (∃ (c : C), (modal c) ∧ (fact c) ∧ (holds c ours
      early) ∧ (∀ (h : H), (∀ (t : T), ¬users h t) → (∀ (t : T), (holds c h t)))) := by
  intro C H T modal trueHere fact users holds law ours early now definition evaluation m t absent invariant cross
  have trueLaw := (evaluation law).mpr t
  obtain ⟨past,_,across⟩ := unchangedBeforeConceptUsers H T (holds law) users ours early now t absent invariant
  exact ⟨⟨law,m,trueLaw⟩,fun c _ h => (definition c).mpr h,
    law,m,(definition law).mpr trueLaw,past,across.mp cross⟩

/-- Ch. 5, pp. 196–197. Note 30 distinguishes true claimables from acts of claiming.
Evaluating at the specified earlier time implements the dated tense operator used there. -/
theorem photonsAndTense :
    ∀ (T A : Type) (photons : T → Prop) (claiming : T → A → Prop) (trueAt : T → Prop → Prop)
      (early now : T), (∀ (t : T) (p : Prop), (trueAt t p) ↔ p) → (photons early) → (∀ (a : A),
      ¬claiming early a) → ((trueAt now ((photons early))) ↔ (trueAt early ((photons early)))) ∧
      (trueAt early ((photons early))) ∧ ¬(∃ (a : A), (claiming early a)) := by
  intro T A photons claiming trueAt early now redundant physics noClaims
  exact ⟨(redundant now _).trans (redundant early _).symm,(redundant early _).mpr physics,fun ⟨a,h⟩ => noClaims a h⟩

def sameExclusions {L : Type} (excludes : L → L → Prop) (x y : L) : Prop :=
  ∀ z, excludes x z ↔ excludes y z

/-- Ch. 5, pp. 199–200. Brandom uses a third property to distinguish mere difference from
material incompatibility in his reconstruction of Hegel. -/
theorem squareAndGreenDiffer :
    ∀ (P : Type) (excludes : P → P → Prop) (square circular green : P), (excludes square circular)
      → ¬excludes green circular → ¬excludes square green → square ≠ green ∧ ¬excludes square
      green ∧ (∃ (p : P), (excludes square p) ∧ ¬excludes green p) := by
  intro P excludes square circle green no yes together
  exact ⟨fun e => yes (e ▸ no),together,circle,no,yes⟩

/-- Ch. 5, pp. 199–202. The example shows why a verdict of distinctness alone leaves the issue
open. It does not purport to prove a general theorem about definability. -/
theorem differenceDoesNotPickTheExcludedPair :
    ∀ (P : Type) (excludes : P → P → Prop) (square circular green : P), (∀ (p : P), ¬excludes p p)
      → (excludes square circular) → ¬excludes green circular → ¬excludes square green → (square ≠
      circular ∧ square ≠ green) ∧ ¬(∀ (p q : P), p ≠ q → (excludes p q)) ∧ ¬(∀ (p q : P), p ≠ q →
      ¬excludes p q) := by
  intro P excludes square circle green irreflexive no yes together
  have sc : square ≠ circle := fun e => irreflexive circle (e ▸ no)
  have sg := (squareAndGreenDiffer P excludes square circle green no yes together).1
  exact ⟨⟨sc,sg⟩,fun all => together (all _ _ sg),fun none => none _ _ sc no⟩

/-- Ch. 5, p. 201. Predicate negation is available in the formal language. The uniqueness
proved is only agreement in application, not identity in every sense of property. -/
theorem overFiveGramsAndItsConverse :
    ∀ (O : Type) (overFiveGrams : O → Prop), (∃ (q : O → Prop), ∀ (x : O), (q x) ↔ ¬overFiveGrams
      x) ∧ (∀ (q r : O → Prop), (∀ (x : O), (q x) ↔ ¬overFiveGrams x) → (∀ (x : O), (r x) ↔
      ¬overFiveGrams x) → (∀ (x : O), (q x) ↔ (r x))) := by
  intro O over
  refine ⟨⟨fun x => ¬over x,fun _ => Iff.rfl⟩,?_⟩
  exact fun _ _ h g x => (h x).trans (g x).symm

/-- Ch. 1, p. 69, cf. Ch. 5, pp. 201–202. This instantiates the argument of chapter 1. Only
identity predicates from the putative complete complement are needed. -/
theorem leftLegConcertoAndFrege :
    ∀ (O : Type) (leg concerto frege : O), leg ≠ concerto → leg ≠ frege → concerto ≠ frege → ¬(∃
      (other : O), ∀ (p : O → Prop), (p other) ↔ ¬p leg) := by
  intro O leg concerto frege lc lf cf
  rintro ⟨other,h⟩
  exact Categories.identicalWithBoth O leg concerto frege lc lf cf ⟨other,fun x => h (fun y => y = x)⟩

/-- Ch. 5, pp. 201–204. Brandom relates the structure of determinables to material consequence
and incompatibility. The comparison is made for a single monochromatic patch in fixed
circumstances. -/
theorem determinateGreenAndColor :
    ∀ (O : Type) (green red colored : O → Prop), (∀ (x : O), (green x) → (colored x)) → (∀ (x :
      O), (green x) → ¬red x) → (∃ (x : O), (green x)) → (∃ (x : O), (colored x) ∧ ¬red x) ∧ ¬(∃
      (x : O), (green x) ∧ (red x)) ∧ ¬(∀ (x : O), (colored x) → (red x)) := by
  intro O green red colored kind rival witness
  obtain ⟨x,g⟩ := witness
  exact ⟨⟨x,kind x g,rival x g⟩,fun ⟨y,h,r⟩ => rival y h r,fun all => rival x g (all x (kind x g))⟩

/-- Ch. 5, p. 208. The examples are Brandom’s judgments on page 208. He questions the
intelligibility of quantifying over all possible vocabularies to find a single fact
expressible in none of them. -/
theorem factsBeyondAGivenVocabulary :
    ∀ (V F : Type) (states : V → F → Prop) (physics : V) (marketFall politicalBlunder : F), (∀ (v
      : V), ∃ (f : F), ¬states v f) → ¬states physics marketFall → ¬states physics
      politicalBlunder → ¬(∃ (v : V), ∀ (f : F), (states v f)) ∧ (∀ (u : V), (states u marketFall)
      ∨ (states u politicalBlunder) → ¬(∀ (f : F), (states u f) → (states physics f))) := by
  intro V F states physics market politics beyond fall blunder
  constructor
  · rintro ⟨v,all⟩
    obtain ⟨f,n⟩ := beyond v
    exact n (all f)
  · intro u exampleCase translate
    exact exampleCase.elim (fun h => fall (translate market h)) (fun h => blunder (translate politics h))

/-- Ch. 5, pp. 208–210. The would-be response is a dispositional condition. This example
distinguishes dependence in understanding from dependence on an actual human response. -/
theorem beautyBeforeHumanObservers :
    ∀ (S A T : Type) (atTime : S → T) (beautiful wouldPlease : S → Prop) (human feelsHumanPleasure
      : A → T → Prop) (graspsBeauty graspsPleasure : A → Prop) (sunset : S), (∀ (s : S),
      (beautiful s) ↔ (wouldPlease s)) → (∀ (a : A), (graspsBeauty a) → (graspsPleasure a)) → (∀
      (a : A) (t : T), (feelsHumanPleasure a t) → (human a t)) → (wouldPlease sunset) → (∀ (a :
      A), ¬(human a ((atTime sunset)))) → ¬(∃ (a : A), (graspsBeauty a) ∧ ¬graspsPleasure a) ∧ (∃
      (s : S), (beautiful s) ∧ ¬(∃ (a : A), (feelsHumanPleasure a ((atTime s))))) := by
  intro S A T atTime beautiful wouldPlease human feels knows understands sunset meaning dependence embodied response absent
  refine ⟨fun ⟨a,g,n⟩ => n (dependence a g),sunset,(meaning sunset).mpr response,?_⟩
  rintro ⟨a,p⟩
  exact absent a (embodied a _ p)

def linesUp {C F : Type} (expresses : C → F) (commits precludes : C → C → Prop)
    (requires excludes : F → F → Prop) (p : C) : Prop :=
  ∀ q, (commits p q ↔ requires (expresses p) (expresses q)) ∧
       (precludes p q ↔ excludes (expresses p) (expresses q))

/-- Ch. 5, pp. 210–212. The correspondence is a normative standard for descriptive claims.
This implication asks what follows if it is met, using a specified association of contents
with possible facts. -/
theorem agreementAboutConsequencesAndExclusions :
    ∀ (C F : Type) (expresses : C → F) (commits precludes : C → C → Prop) (requires excludes : F →
      F → Prop) (p q : C), (linesUp expresses commits precludes requires excludes p) → (linesUp
      expresses commits precludes requires excludes q) → (expresses p) = (expresses q) → (∀ (r :
      C), ((commits p r) ↔ (commits q r)) ∧ ((precludes p r) ↔ (precludes q r))) := by
  intro C F expresses commits precludes requires excludes p q hp hq same r
  obtain ⟨pr,pe⟩ := hp r
  rw [same] at pr pe
  exact ⟨pr.trans (hq r).1.symm,pe.trans (hq r).2.symm⟩

/-- Ch. 5, pp. 210–212. The changed claim differs in a specified respect. Reliable
correspondence across the two circumstances is required as a premise. -/
theorem followingAChangeInTheFact :
    ∀ (C F : Type) (expresses : C → F) (commits precludes : C → C → Prop) (requires excludes : F →
      F → Prop) (p q r : C), (linesUp expresses commits precludes requires excludes p) → (linesUp
      expresses commits precludes requires excludes q) → (requires ((expresses p)) ((expresses
      r))) → ¬(requires ((expresses q)) ((expresses r))) → (commits p r) ∧ ¬commits q r ∧ p ≠ q := by
  intro C F expresses commits precludes requires excludes p q r hp hq present gone
  have yes := (hp r).1.mpr present
  have no : ¬commits q r := fun c => gone ((hq r).1.mp c)
  exact ⟨yes,no,fun e => no (e ▸ yes)⟩

/-- Ch. 5, pp. 210–212. The tracking condition concerns corresponding variation in the
contents. Merely changing which sentence is uttered would leave this failure in place. -/
theorem failureToTrackAnExclusion :
    ∀ (C F : Type) (expresses : C → F) (commits precludes : C → C → Prop) (requires excludes : F →
      F → Prop) (p q r : C), (linesUp expresses commits precludes requires excludes p) → (excludes
      ((expresses p)) ((expresses r))) → ¬(excludes ((expresses q)) ((expresses r))) → ((precludes
      p r) → (precludes q r)) → ¬linesUp expresses commits precludes requires excludes q := by
  intro C F expresses commits precludes requires excludes p q r hp before after retains hq
  exact after ((hq r).2.mp (retains ((hp r).2.mpr before)))

/-- Ch. 5, pp. 198, 203–204, 210–214. The claim in (2) is counterfactual. Material consequence
is read over the relevant possible cases of this sample. The rule for keeping commitments
carries the objective consequence across to an assessment of a speaker. -/
theorem copperDenserThanWater :
    ∀ (C W : Type) (expresses : C → W → Prop) (commits precludes : C → C → Prop) (requires
      excludes : (W → Prop) → (W → Prop) → Prop) (undertakes : C → Prop) (pureCopper
      denserThanWater : C), (linesUp expresses commits precludes requires excludes pureCopper) →
      (∀ (f g : W → Prop), (requires f g) ↔ (∀ (w : W), (f w) → (g w))) → (∀ (w : W), (expresses
      pureCopper w) → (expresses denserThanWater w)) → (∀ (p q : C), (undertakes p) → (commits p
      q) → (undertakes q)) → (commits pureCopper denserThanWater) ∧ ((undertakes pureCopper) →
      (undertakes denserThanWater)) := by
  intro C W expresses commits precludes requires excludes undertakes copper denser aligned necessity law carry
  have role := (aligned denser).1.mpr ((necessity _ _).mpr law)
  exact ⟨role,fun h => carry copper denser h role⟩

/-- Ch. 5, pp. 198, 203–204, 210–214. The objective incompatibility in (3) and the norm on
page 211 play distinct roles. The normative result concerns entitlement, not what speakers
actually go on to say. -/
theorem copperAndInsulation :
    ∀ (C W : Type) (expresses : C → W → Prop) (commits precludes : C → C → Prop) (requires
      excludes : (W → Prop) → (W → Prop) → Prop) (undertakes entitled : C → Prop) (pureCopper
      insulator : C), (linesUp expresses commits precludes requires excludes pureCopper) → (∀ (f g
      : W → Prop), (excludes f g) ↔ ¬(∃ (w : W), (f w) ∧ (g w))) → (∀ (w : W), (expresses
      pureCopper w) → ¬expresses insulator w) → (∀ (p q : C), (undertakes p) → (precludes p q) →
      ¬entitled q) → (precludes pureCopper insulator) ∧ ((undertakes pureCopper) → ¬entitled
      insulator) := by
  intro C W expresses commits precludes requires excludes undertakes entitled copper insulator aligned impossible law bar
  have n : ¬∃ w, expresses copper w ∧ expresses insulator w := by
    rintro ⟨w,c,i⟩
    exact law w c i
  have role := (aligned insulator).2.mpr ((impossible _ _).mpr n)
  exact ⟨role,fun h => bar copper insulator h role⟩

/-- Ch. 5, pp. 200–202. In note 33, being in different classes leaves open whether two labels
exclude one another. Actual exclusion suffices to place them in different classes. -/
theorem exclusiveDifferenceSeparatesClasses :
    ∀ (L : Type) (excludes : L → L → Prop) (a b : L), (∀ (x : L), ¬excludes x x) → (excludes a b)
      → ¬sameExclusions excludes a b ∧ (∀ (c : L), (sameExclusions excludes c b) → ¬sameExclusions
      excludes a c) := by
  intro L excludes a b self clash
  have ne : ¬sameExclusions excludes a b := fun h => self b ((h b).mp clash)
  exact ⟨ne,fun c cb ac => ne (fun t => (ac t).trans (cb t))⟩

/-- Ch. 5, p. 200. The first step of note 33 works on labels alone. Taking the classes to
individuate properties is Brandom’s further proposal. -/
theorem equivalenceByExcludedLabels :
    ∀ (L : Type) (excludes : L → L → Prop), (∀ (x : L), (sameExclusions excludes x x)) ∧ (∀ (x y :
      L), (sameExclusions excludes x y) → (sameExclusions excludes y x)) ∧ (∀ (x y z : L),
      (sameExclusions excludes x y) → (sameExclusions excludes y z) → (sameExclusions excludes x
      z)) := by
  intro L excludes
  exact ⟨fun _ _ => Iff.rfl,fun _ _ h z => (h z).symm,fun _ _ _ xy yz t => (xy t).trans (yz t)⟩

/-- Ch. 5, p. 200. The symmetry premise is needed to pass from equal outgoing lists to
invariance in the second position as well. -/
theorem substitutionOfPropertyLabels :
    ∀ (L : Type) (excludes : L → L → Prop) (a b c d : L), (∀ (x y : L), (excludes x y) → (excludes
      y x)) → (sameExclusions excludes a b) → (sameExclusions excludes c d) → ((excludes a c) ↔
      (excludes b d)) := by
  intro L excludes a b c d sym ab cd
  constructor
  · exact fun h => sym d b ((cd b).mp (sym b c ((ab c).mp h)))
  · exact fun h => sym c a ((cd a).mpr (sym a d ((ab d).mpr h)))

end PhilosophyLean.Brandom.Modal

namespace PhilosophyLean.Brandom.Sortals

/-- Ch. 6, pp. 218–220. Set n to ten million for (1)–(3). The proof uses both inclusion in the
range of application and preservation of distinctness. -/
theorem countingKittensAsCats :
    ∀ (O : Type) (kitten cat : O → Prop) (sameKitten sameCat : O → O → Prop) (n : Nat), (∀ (x :
      O), (kitten x) → (cat x)) → (∀ (x y : O), (kitten x) → (kitten y) → (sameCat x y) →
      (sameKitten x y)) → (∃ (pick : (Fin n) → O), (∀ (i : (Fin n)), (kitten ((pick i)))) ∧ (∀ (i
      j : (Fin n)), (sameKitten ((pick i)) ((pick j))) → i = j)) → (∃ (pick : (Fin n) → O), (∀ (i
      : (Fin n)), (cat ((pick i)))) ∧ (∀ (i j : (Fin n)), (sameCat ((pick i)) ((pick j))) → i =
      j)) := by
  intro O kitten cat sameKitten sameCat n included counts witness
  obtain ⟨pick,k,d⟩ := witness
  exact ⟨pick,fun i => included _ (k i),fun i j h => d i j (counts _ _ (k i) (k j) h)⟩

/-- Ch. 6, pp. 218–221. The names in chapter 6 designate the passengers on the two legs. This
is the obstruction to repeating the kitten count, prior to any diagnosis in terms of relative
identity. -/
theorem procyonAndLotor :
    ∀ (J P : Type) (traveler : J → P) (procyon lotor : J) (bob : P), procyon ≠ lotor → (traveler
      procyon) = bob → (traveler lotor) = bob → ¬(∀ (x y : J), (traveler x) = (traveler y) → x =
      y) ∧ ¬(∃ (passenger : P → J), ∀ (j : J), (passenger ((traveler j))) = j) := by
  intro J P traveler outward back bob separate out home
  have shared := out.trans home.symm
  constructor
  · exact fun injective => separate (injective _ _ shared)
  · rintro ⟨passenger,left⟩
    exact separate (((left outward).symm.trans (congrArg passenger shared)).trans (left back))

/-- Ch. 6, pp. 216–217. Note 1 contrasts this proposed equivalence with measured dimensions of
color. No numerical discrimination threshold is assumed. -/
theorem indistinguishableShades :
    ∀ (P S : Type) (indistinct : P → P → Prop) (a b c : P), (indistinct a b) → (indistinct b c) →
      ¬indistinct a c → ¬(∃ (shade : P → S), ∀ (x y : P), (indistinct x y) ↔ (shade x) = (shade
      y)) := by
  intro P S indistinct a b c ab bc ac
  rintro ⟨shade,h⟩
  exact ac ((h a c).mpr (((h a b).mp ab).trans ((h b c).mp bc)))

/-- Ch. 6, pp. 221–223. The name Paws is fixed by a phase-sortal. The initial identity of
reference and the cat’s survival are assumptions of the example. -/
theorem pawsAndArchie :
    ∀ (N O T : Type) (ref : N → O) (kitten alive : O → T → Prop) (paws archie : N) (young later :
      T), (ref paws) = (ref archie) → (kitten ((ref paws)) young) → ¬(kitten ((ref archie)) later)
      → (alive ((ref archie)) later) → (kitten ((ref archie)) young) ∧ ¬(kitten ((ref paws))
      later) ∧ (alive ((ref paws)) later) ∧ young ≠ later := by
  intro N O T ref kitten alive paws archie young later e k n a
  rw [e] at k ⊢
  exact ⟨k,n,a,fun t => n (t ▸ k)⟩

/-- Ch. 6, pp. 222–224, 228. Position records occupancy throughout actual history, including
the common absence after destruction. Survival under reshaping is assumed substitutable for
identicals. -/
theorem lumplAndGoliath :
    ∀ (O T L : Type) (position : O → T → L → Prop) (survivesBall : O → Prop) (lumpl goliath : O),
      (∀ (t : T) (l : L), (position lumpl t l) ↔ (position goliath t l)) → (survivesBall lumpl) →
      ¬survivesBall goliath → lumpl ≠ goliath ∧ ¬(∀ (a b : O), (∀ (t : T) (l : L), (position a t
      l) ↔ (position b t l)) → a = b) := by
  intro O T L position survives lumpl goliath together clay statue
  have diff : lumpl ≠ goliath := fun e => statue (e ▸ clay)
  exact ⟨diff,fun all => diff (all _ _ together)⟩

/-- Ch. 6, pp. 224–225. The reconstruction keeps LL1 in the direction printed on page 224. It
traces what happens to a witness of failure in one of the oscillations envisaged on page 225. -/
theorem conjoiningFurtherProperties :
    ∀ (A : Type) (sameK : A → A → Prop) (p q r : A → Prop), (∀ (a b : A), (p a) → ¬p b → ¬sameK a
      b) → (∃ (a b : A), (sameK a b) ∧ (p a) ∧ (q a) ∧ ¬((p b) ∧ (q b))) → (∀ (a b : A), (p a) ∧
      (q a) ∧ (r a) → ¬((p b) ∧ (q b) ∧ (r b)) → ¬sameK a b) → ¬(∀ (a b : A), (p a) ∧ (q a) → ¬((p
      b) ∧ (q b)) → ¬sameK a b) ∧ (∃ (a b : A), (sameK a b) ∧ (p a) ∧ (q a) ∧ ¬q b ∧ ¬r a) := by
  intro A sameK p q r first witness last
  obtain ⟨a,b,s,pa,qa,n⟩ := witness
  have absent : ¬q b := fun qb => first a b pa (fun pb => n ⟨pb,qb⟩) s
  have missing : ¬r a := fun ra => last a b ⟨pa,qa,ra⟩ (fun h => absent h.2.1) s
  exact ⟨fun middle => middle a b ⟨pa,qa⟩ n s,a,b,s,pa,qa,absent,missing⟩

/-- Ch. 6, pp. 226–228. The note supplies a sufficient predicate for each disposition. Its
applicability to a particular object has to be supplied to use it in the forward inference. -/
theorem sufficientPredicateForADisposition :
    ∀ (O P D : Type) (ordinary : O → P → Prop) (disposed : O → D → Prop) (x y : O) (d : D), (∀ (e
      : D), ∃ (p : P), ∀ (z : O), (ordinary z p) → (disposed z e)) → (∀ (p : P), (ordinary x p) ↔
      (ordinary y p)) → ¬disposed y d → (∃ (p : P), ∀ (z : O), (ordinary z p) → (disposed z d)) ∧
      (∀ (p : P), (∀ (z : O), (ordinary z p) → (disposed z d)) → ¬ordinary x p ∧ ¬ordinary y p) := by
  intro O P D ordinary disposed x y d each same lacks
  refine ⟨each d,?_⟩
  intro p h
  have n := fun a => lacks (h y a)
  exact ⟨fun a => n ((same p).mp a),n⟩

/-- Ch. 6, pp. 227–228. The sufficient-description witness here is selected after the object.
This additional pointwise condition reconstructs a step needed for unrestricted transfer. -/
theorem sufficientDescriptionAtEachInstance :
    ∀ (O P D : Type) (ordinary : O → P → Prop) (disposed : O → D → Prop) (x y : O), (∀ (z : O) (d
      : D), (disposed z d) → (∃ (p : P), (ordinary z p) ∧ (∀ (u : O), (ordinary u p) → (disposed u
      d)))) → (∀ (p : P), (ordinary x p) ↔ (ordinary y p)) → (∀ (d : D), (disposed x d) ↔
      (disposed y d)) := by
  intro O P D ordinary disposed x y source same d
  constructor
  · intro h
    obtain ⟨p,xp,rule⟩ := source x d h
    exact rule y ((same p).mp xp)
  · intro h
    obtain ⟨p,yp,rule⟩ := source y d h
    exact rule x ((same p).mpr yp)

/-- Ch. 6, pp. 226–228. Brandom’s stated heating condition here is 1085 degrees Celsius. The
comparison is limited to consequences actually supplied by the shared description. -/
theorem heatingAndScratchingCopper :
    ∀ (O : Type) (copper scratchedByDiamond : O → Prop) (meltsAtCelsius : O → Nat → Prop) (coin
      other : O), (∀ (z : O), (copper z) → (meltsAtCelsius z 1085) ∧ (scratchedByDiamond z)) →
      (copper coin) → ((copper coin) ↔ (copper other)) → ((meltsAtCelsius coin 1085) ∧
      (meltsAtCelsius other 1085)) ∧ ((scratchedByDiamond coin) ∧ (scratchedByDiamond other)) := by
  intro O copper scratch melts coin other rule given same
  obtain ⟨m,s⟩ := rule coin given
  obtain ⟨n,t⟩ := rule other (same.mp given)
  exact ⟨⟨m,n⟩,s,t⟩

/-- Ch. 6, pp. 221, 228–229. Note 8 qualifies the example with a ten-minute delay. Note 15
asks which modal differences must count for identity. -/
theorem missingTheFlight :
    ∀ (N O H : Type) (ref : N → O) (remains : N → H → Prop) (allowed : H → Prop) (bob procyon : N)
      (miss delay : H), (∀ (h : H) (x y : N), (allowed h) → (ref x) = (ref y) → (remains x h) →
      (remains y h)) → (remains bob miss) → ¬remains procyon miss → (remains procyon delay) → miss
      ≠ delay ∧ ((allowed miss) → (ref bob) ≠ (ref procyon)) ∧ ((ref bob) = (ref procyon) →
      ¬allowed miss) := by
  intro N O H ref remains allowed bob procyon miss delay subst yes no late
  have distinct := fun a => substitutionForPersistenceClaims N O H ref remains allowed bob procyon subst ⟨miss,a,yes,no⟩
  exact ⟨fun e => no (e.symm ▸ late),distinct,fun same a => distinct a same⟩

/-- Ch. 6, pp. 218, 228–229. Brandom distinguishes adopting another surname from dispensing
with a surname entirely. The proof uses the latter supposition. -/
theorem bobAndTheSurnameCriterion :
    ∀ (N O H : Type) (ref : N → O) (remains : N → H → Prop) (allowed : H → Prop) (hasSurname : H →
      Prop) (person surperson : N) (losesSurname : H), (∀ (h : H) (x y : N), (allowed h) → (ref x)
      = (ref y) → (remains x h) → (remains y h)) → (∀ (h : H), (remains surperson h) → (hasSurname
      h)) → (allowed losesSurname) → (remains person losesSurname) → ¬hasSurname losesSurname →
      ¬remains surperson losesSurname ∧ (ref person) ≠ (ref surperson) := by
  intro N O H ref remains allowed hasSurname bob surname loses subst need permitted yes lost
  have no : ¬remains surname loses := fun h => lost (need loses h)
  exact ⟨no,substitutionForPersistenceClaims N O H ref remains allowed bob surname subst ⟨loses,permitted,yes,no⟩⟩

/-- Ch. 6, pp. 230–231. Brandom limits his replacement claim to suitable substitutions in the
kinds of things at issue, and hesitates over identifying a molecule across exchange of an
electron. -/
theorem dispersalAndReplacementOfParts :
    ∀ (O H : Type) (remains : O → H → Prop) (whole sum : O) (disperse replace : H), (remains sum
      disperse) → ¬remains whole disperse → (remains whole replace) → ¬remains sum replace → whole
      ≠ sum ∧ ¬(∀ (h : H), (remains sum h) → (remains whole h)) ∧ ¬(∀ (h : H), (remains whole h) →
      (remains sum h)) := by
  intro O H remains whole sum disperse replace yes no still changed
  exact ⟨fun e => changed (e ▸ still),fun all => no (all disperse yes),fun all => changed (all replace still)⟩

/-- Ch. 1, pp. 71–73, cf. Ch. 6, pp. 226, 232–233. This isolates the extra witness needed for
failure of EXT2. The argument does not construct two physically admissible worlds with
identical complete local facts. -/
theorem fragilityBeyondThePresentWorld :
    ∀ (M W : Type) (sameLocalFacts : M → M → Prop) (hit breaks : M → W → Prop) (a b : M),
      (sameLocalFacts a b) → (∀ (w : W), (hit a w) → (breaks a w)) → (∃ (w : W), (hit b w) ∧
      ¬breaks b w) → ¬(∀ (m n : M), (sameLocalFacts m n) → ((∀ (w : W), (hit m w) → (breaks m w))
      ↔ (∀ (w : W), (hit n w) → (breaks n w)))) := by
  intro M W same hit breaks a b localFacts holds witness entirelyLocal
  obtain ⟨w,h,n⟩ := witness
  exact n (((entirelyLocal a b localFacts).mp holds) w h)

def dividesOnSurvival {N H : Type} (remains : N → H → Prop) (a b : N) (h : H) :=
  (remains a h ∧ ¬remains b h) ∨ (remains b h ∧ ¬remains a h)

/-- Ch. 1, pp. 62, 77–80, cf. Ch. 6, pp. 228–229, 234–235. The names here are restricted to
referring terms. One continuing to apply when the other would cease to apply is a difference
in survival. The proviso in note 15 on page 228 matters to the conclusion on pages 234–235. -/
theorem collisionOfTheTwoKantianThemes :
    ∀ (N O H : Type) (manifest scientific : N → Prop) (ref : N → O) (remains : N → H → Prop)
      (admitted : H → Prop) (m : N), (manifest m) → (∀ (h : H) (u v : N), (admitted h) → (ref u) =
      (ref v) → (remains u h) → (remains v h)) → (∀ (s : N), (scientific s) → (∃ (h : H),
      (dividesOnSurvival remains m s h))) → ((∀ (v : N), (manifest v) → (∃ (s : N), (scientific s)
      ∧ (ref v) = (ref s))) → (∃ (s : N), (scientific s) ∧ (ref m) = (ref s) ∧ (∃ (h : H),
      (dividesOnSurvival remains m s h) ∧ ¬admitted h) ∧ (∀ (h : H), (dividesOnSurvival remains m
      s h) → ¬admitted h))) ∧ ((∀ (s : N), (scientific s) → (∃ (h : H), (dividesOnSurvival remains
      m s h) ∧ (admitted h))) → ¬(∀ (v : N), (manifest v) → (∃ (s : N), (scientific s) ∧ (ref v) =
      (ref s)))) := by
  intro N O H manifest sci ref remains admitted m stated subst cross
  have outside : ∀ s, ref m = ref s → ∀ h, dividesOnSurvival remains m s h → ¬admitted h := by
    intro s same h gap allowed
    rcases gap with ⟨a,b⟩ | ⟨b,a⟩
    · exact substitutionForPersistenceClaims N O H ref remains admitted m s subst ⟨h,allowed,a,b⟩ same
    · exact substitutionForPersistenceClaims N O H ref remains admitted s m subst ⟨h,allowed,b,a⟩ same.symm
  constructor
  · intro coverage
    obtain ⟨s,science,same⟩ := coverage m stated
    obtain ⟨h,gap⟩ := cross s science
    exact ⟨s,science,same,⟨h,gap,outside s same h gap⟩,outside s same⟩
  · intro admittedGap coverage
    obtain ⟨s,science,same⟩ := coverage m stated
    obtain ⟨h,gap,allowed⟩ := admittedGap s science
    exact outside s same h gap allowed

end PhilosophyLean.Brandom.Sortals

namespace PhilosophyLean.Brandom.Nominalism

/-- Ch. 7, pp. 239, 242, 244. The role classification is stipulated across the languages. The
English example belongs to the language of the assessment. On page 244 Brandom separately
considers the absence of language altogether. -/
theorem triangularWithoutEnglish :
    ∀ (E : Type) (inUse adjective : E → Prop) (sameRole : E → E → Prop) (triangular dreieckig :
      E), ¬inUse triangular → (inUse dreieckig) → (sameRole dreieckig triangular) → (∀ (e : E),
      (inUse e) → (sameRole e triangular) → (adjective e)) → (∃ (e : E), (inUse e) ∧ (sameRole e
      triangular) ∧ (adjective e)) ∧ ¬(∃ (e : E), (inUse e) ∧ e = triangular ∧ (adjective e)) := by
  intro E present adjective role triangular dreieckig absent here same rule
  exact ⟨⟨dreieckig,here,same,rule dreieckig here same⟩,fun ⟨_,h,eq,_⟩ => absent (eq ▸ h)⟩

/-- Ch. 7, pp. 242–243, 250. The role relation is reflexive. Brandom generally speaks of
expression-types and notes Sellars’s finer distinction between word types and sign-design
types in note 19. -/
theorem exampleAndExpressionType :
    ∀ (T E : Type) (typeOf : T → E) (sameRole : E → E → Prop) (fallsUnder : E → T → Prop), (∀ (e :
      E) (t : T), (fallsUnder e t) ↔ (sameRole e ((typeOf t)))) → (∀ (e : E), (sameRole e e)) → (∀
      (t u : T), (typeOf t) = (typeOf u) → (fallsUnder ((typeOf t)) u) ∧ (∀ (e : E), (fallsUnder e
      t) ↔ (fallsUnder e u))) := by
  intro T E typeOf role falls formation refl t u e
  constructor
  · apply (formation _ _).mpr
    rw [e]
    exact refl _
  · intro v
    have same : role v (typeOf t) ↔ role v (typeOf u) := by rw [e]
    exact ((formation v t).trans same).trans (formation v u).symm

/-- Ch. 7, p. 243. This is an application of Brandom’s suggestion that the respects of
functional similarity be treated as a parameter. No pair of actual synonyms is claimed to
differ in this way. -/
theorem respectsOfFunctionalSimilarity :
    ∀ (E N : Type) (entry inference exitRule : E → N → Prop) (e f : E), (∀ (n : N), (inference e
      n) ↔ (inference f n)) → ((∃ (n : N), ¬((entry e n) ↔ (entry f n))) ∨ (∃ (n : N), ¬((exitRule
      e n) ↔ (exitRule f n)))) → ¬((∀ (n : N), (inference e n) ↔ (inference f n)) → (∀ (n : N),
      ((entry e n) ↔ (entry f n)) ∧ ((inference e n) ↔ (inference f n)) ∧ ((exitRule e n) ↔
      (exitRule f n)))) := by
  intro E N entry infer exitRule e f same diff broad
  have all := broad same
  rcases diff with ⟨n,bad⟩ | ⟨n,bad⟩
  · exact bad (all n).1
  · exact bad (all n).2.2

/-- Ch. 7, pp. 242–244. The paraphrase uses dot quotation. Ordinary quotation referring to an
English expression behaves differently under translation, as Brandom explains on page 239. -/
theorem translatingTheIllustration :
    ∀ (E : Type) (role : E → E → Prop) (adjective : E → Prop) (triangular dreieckig : E), (∀ (e :
      E), (role e e)) → (∀ (e f : E), (role e f) → (role f e)) → (∀ (e f g : E), (role e f) →
      (role f g) → (role e g)) → (role triangular dreieckig) → ((∀ (e : E), (role e triangular) →
      (adjective e)) ↔ (∀ (e : E), (role e dreieckig) → (adjective e))) := by
  intro E role adjective en de refl sym trans same
  have eqv := (roleEquivalenceAndClassification E role refl sym trans en de).mp same
  exact ⟨fun h e k => h e ((eqv e).mpr k),fun h e k => h e ((eqv e).mp k)⟩

/-- Ch. 7, pp. 243–244, 269. Brandom explicitly allows virtual expression-types. The
possibility of a language containing an example is a premise in this reading, not an
existential consequence of universal predication. -/
theorem virtualTypesWithoutSpeakers :
    ∀ (L E : Type) (possible actual hasUsers : L → Prop) (belongs : E → L → Prop) (asTriangular
      adjective : E → Prop), (∀ (l : L), (actual l) → (hasUsers l)) → (∀ (l : L), ¬hasUsers l) →
      (∃ (l : L) (e : E), (possible l) ∧ (belongs e l) ∧ (asTriangular e)) → (∀ (l : L) (e : E),
      (possible l) → (belongs e l) → (asTriangular e) → (adjective e)) → (∃ (e : E), (asTriangular
      e) ∧ (adjective e) ∧ (∃ (l : L), (possible l) ∧ (belongs e l)) ∧ ¬(∃ (l : L), (actual l) ∧
      (belongs e l))) := by
  intro L E possible actual users inLang role adj need silent witness rule
  obtain ⟨l,e,p,s,r⟩ := witness
  exact ⟨e,r,rule l e p s r,⟨l,p,s⟩,fun ⟨k,h,_⟩ => silent k (need k h)⟩

/-- Ch. 5, pp. 196–197, cf. Ch. 7, p. 269. These are Brandom’s two ways of presenting a
nondiscursive world on page 269. The temporal argument of Chapter 5 uses the early period of
our own history. -/
theorem beforeSpeechAndNeverSpeaking :
    ∀ (W T : Type) (discursive : W → T → Prop) (ours silent : W) (early now : T), ¬discursive ours
      early → (discursive ours now) → (∀ (t : T), ¬discursive silent t) → ¬discursive silent early
      ∧ ours ≠ silent ∧ ¬(∀ (w : W), ¬discursive w early → (∀ (t : T), ¬discursive w t)) := by
  intro W T discursive ours silent early now before current never
  exact ⟨never early,fun e => never now (e ▸ current),fun all => all ours before now current⟩

/-- Ch. 7, pp. 247–249. Brandom accepts this possibility without identifying a generic with a
majority claim. He cites Michael Thompson and mentions the mayfly in notes 16 and 17. -/
theorem tawnyLionsAndExceptions :
    ∀ (A : Type) (lion tawny : A → Prop) (generic : (A → Prop) → (A → Prop) → Prop) (theLionTawny
      : Prop), (theLionTawny ↔ (generic lion tawny)) → theLionTawny → (∃ (x : A), (lion x) ∧
      ¬tawny x) → (generic lion tawny) ∧ ¬(∀ (x : A), (lion x) → (tawny x)) := by
  intro A lion tawny generic theLion paraphrase holds exception
  obtain ⟨x,h,n⟩ := exception
  exact ⟨paraphrase.mp holds,fun all => n (all x h)⟩

/-- Ch. 7, pp. 247–249. Brandom contrasts prescriptive features of the role with contingent
features of its realizers. The case of a wooden chess piece is taken from page 249. -/
theorem castlingAndWoodenPawns :
    ∀ (P : Type) (pawn mayCastle wooden : P → Prop) (determinedByRole supportsDST : (P → Prop) →
      Prop), (∀ (f : P → Prop), (supportsDST f) ↔ (determinedByRole f)) → (∀ (f : P → Prop) (p :
      P), (determinedByRole f) → (pawn p) → (f p)) → (determinedByRole ((fun (p : P) => ¬mayCastle
      p))) → ¬determinedByRole wooden → (∃ (p : P), (pawn p) ∧ (wooden p)) → (supportsDST ((fun (p
      : P) => ¬mayCastle p))) ∧ ¬supportsDST wooden ∧ (∃ (p : P), (pawn p) ∧ (wooden p) ∧
      ¬mayCastle p) := by
  intro P pawn castle wooden role supports rule applies ban material piece
  obtain ⟨p,h,w⟩ := piece
  exact ⟨(rule _).mpr ban,fun given => material ((rule wooden).mp given),
    p,h,w,applies _ p ban h⟩

/-- Ch. 7, pp. 247, 249–250. The comparison with mereological nominalism concerns the
referents of a distributive singular term. It does not reduce every generic predication to
unrestricted quantification. -/
theorem distributiveReferenceToPawns :
    ∀ (O : Type) (pawn distributiveRef : O → Prop) (a b sum : O), (∀ (x : O), (distributiveRef x)
      ↔ (pawn x)) → (pawn a) → (pawn b) → a ≠ b → ¬pawn sum → ¬distributiveRef sum ∧ ¬(∃ (p : O),
      ∀ (x : O), (distributiveRef x) ↔ x = p) := by
  intro O pawn refers a b total scope p q ne other
  constructor
  · exact fun h => other ((scope total).mp h)
  · rintro ⟨x,unique⟩
    exact ne (((unique a).mp ((scope a).mpr p)).trans ((unique b).mp ((scope b).mpr q)).symm)

/-- Ch. 7, pp. 251–254. Both expressions can serve as illustrations. Forming the distributive
singular term is distinct from putting either example in dot quotes. -/
theorem lionAndTheLion :
    ∀ (E : Type) (commonNoun distributiveTerm : E → Prop) (formDST : E → E) (role : E → E → Prop)
      (lion : E), (commonNoun lion) → (∀ (x : E), (commonNoun x) → (distributiveTerm ((formDST
      x)))) → (∀ (x y : E), (role x y) → (((commonNoun x) ↔ (commonNoun y)) ∧ ((distributiveTerm
      x) ↔ (distributiveTerm y)))) → (∀ (x : E), (role x lion) → (commonNoun x)) ∧ (∀ (x : E),
      (role x ((formDST lion))) → (distributiveTerm x)) := by
  intro E noun dst form role lion n make same
  exact ⟨fun x h => (same x lion h).1.mpr n,fun x h => (same x _ h).2.mpr (make lion n)⟩

/-- Ch. 7, pp. 242, 250, 253–254. Brandom explains Sellars’s second example as a meta-
metalinguistic distributive singular term. He is cautious about the further analogy to the
distinction between functions and objects. -/
theorem triangularityAtTwoLevels :
    ∀ (E : Type) (predicative dst : E → Prop) (dot formThe : E → E) (role : E → E → Prop)
      (triangular : E), (predicative triangular) → (∀ (x : E), (dst ((formThe ((dot x)))))) → (∀
      (x : E), (predicative x) → ¬dst x) → (∀ (x y : E), (role x y) → (((predicative x) ↔
      (predicative y)) ∧ ((dst x) ↔ (dst y)))) → (∀ (x : E), (role x triangular) → (predicative x)
      ∧ ¬dst x) ∧ (∀ (x : E), (role x ((formThe ((dot triangular))))) → (dst x) ∧ ¬predicative x)
      ∧ ¬(role triangular ((formThe ((dot triangular))))) := by
  intro E pred dst dot formThe role triangular p form disjoint same
  constructor
  · intro x h
    have q := (same _ _ h).1.mpr p
    exact ⟨q,disjoint x q⟩
  constructor
  · intro x h
    have d := (same _ _ h).2.mpr (form triangular)
    exact ⟨d,fun q => disjoint x q d⟩
  · exact fun h => disjoint _ p ((same _ _ h).2.mpr (form triangular))

def nameNexus {T : Type} (name : T) (ts : List T) : Nat → List T
  | 0 => ts
  | n + 1 => name :: nameNexus name ts n

/-- Ch. 7, pp. 255–256. The iteration models the regress described on page 255. The same
expression is added at each step because the proposed nexus is always exemplification. -/
theorem namingExemplificationAgain :
    ∀ (T : Type) (ludwig gustav subtler exemplification : T) (needsTie : (List T) → Prop),
      (needsTie ([ludwig , gustav , subtler])) → (∀ (ts : (List T)), (needsTie ts) → (needsTie
      ([exemplification] ++ ts))) → (∀ (n : Nat), (needsTie ((nameNexus exemplification ([ludwig ,
      gustav , subtler]) n)))) := by
  intro T ludwig gustav subtler exemplification needs first step n
  induction n with
  | zero => exact first
  | succ n ih => exact step _ ih

/-- Ch. 7, pp. 255–257. Brandom describes the difficulty for Sellars’s Tractarian interlocutor
as circularity. The claim concerns a particular explanatory order. -/
theorem picturingPresupposed :
    ∀ (A S : Type) (understands : A → S → Prop) (graspsPicturing : A → Prop) (explicit : S)
      (teaches : S → A → Prop), (∀ (a : A), (understands a explicit) → (graspsPicturing a)) → (∀
      (s : S) (a : A), (teaches s a) → (understands a s)) → ¬(∃ (a : A), ¬graspsPicturing a ∧
      (teaches explicit a)) := by
  intro A S understands grasps explicit teaches prior demand
  rintro ⟨a,n,h⟩
  exact n (prior a (demand explicit a h))

/-- Ch. 7, pp. 257–259. The move from the attribution of truth to the sentence itself is
Sellars’s example in Naming and Saying. The local composition assumption here is confined to
these inferential steps. -/
theorem fromAFactToGreen :
    ∀ (C : Type) (statesFact statesTrue : C → C) (mayInfer : C → C → Prop) (greenA : C), (∀ (p q r
      : C), (mayInfer p q) → (mayInfer q r) → (mayInfer p r)) → (∀ (p : C), (mayInfer ((statesFact
      p)) ((statesTrue p)))) → (∀ (p : C), (mayInfer ((statesTrue p)) p)) → (mayInfer ((statesFact
      greenA)) greenA) ∧ (∀ (q : C), (mayInfer greenA q) → (mayInfer ((statesFact greenA)) q)) := by
  intro C fact truth infer green compose toTrue drop
  have step := compose _ _ _ (toTrue green) (drop green)
  exact ⟨step,fun q h => compose _ _ q step h⟩

/-- Ch. 7, pp. 259–262. The variable for an inscription gives its asserted content. The second
occurrence of the first font in the formula supplies a name of a style in the metalanguage. -/
theorem scriptAndItsName :
    ∀ (N O F : Type) (ref : N → O) (fontName : F → N) (says : N → F → Prop) (austrian : O → Prop)
      (marksPredicate : F → Prop) (gustav : N) (scriptMTBold berlinSansFB : F), (∀ (n : N), (says
      n scriptMTBold) ↔ (austrian ((ref n)))) → (∀ (f : F), (says ((fontName f)) berlinSansFB) ↔
      (marksPredicate f)) → (((says gustav scriptMTBold) ∧ (says ((fontName scriptMTBold))
      berlinSansFB)) ↔ ((austrian ((ref gustav))) ∧ (marksPredicate scriptMTBold))) := by
  intro N O F ref name says austrian marks gustav script berlin primary meta
  exact and_congr (primary gustav) (meta script)

/-- Ch. 7, pp. 238–239, 263–264. Brandom accepts Bergmann’s equivalence in what is said while
disputing his claim of pragmatic priority. The existential premise takes learners at stages at
which these capacities can be exercised. -/
theorem dependenceOfPropertyTalk :
    ∀ (A : Type) (classifies understandsNominalization usesExemplification : A → Prop), (∀ (a :
      A), (usesExemplification a) → (understandsNominalization a)) → (∀ (a : A),
      (understandsNominalization a) → (classifies a)) → (∃ (a : A), (classifies a) ∧
      ¬understandsNominalization a) → (∀ (a : A), (usesExemplification a) → (classifies a)) ∧ ¬(∀
      (a : A), (classifies a) → (usesExemplification a)) := by
  intro A base nominal exemplifies needs uses earlier
  obtain ⟨a,ok,notYet⟩ := earlier
  exact ⟨fun b h => uses b (needs b h),fun reverse => notYet (needs a (reverse a ok))⟩

/-- Ch. 7, pp. 238–239, 264. Here responding means correctly applying the expression to
triangular things. The account of what the longer expression does as a whole leaves open the
learner’s grasp of the nominalization. -/
theorem bergmannianClassification :
    ∀ (A E : Type) (responds classifies : A → E → Prop) (equivalent : E → E → Prop) (a : A) (long
      short : E), (responds a long) → ¬responds a short → (equivalent long short) → (∀ (e : E),
      (responds a e) → (equivalent e short) → (classifies a e)) → (∃ (e : E), e ≠ short ∧
      (classifies a e) ∧ (equivalent e short)) := by
  intro A E responds classifies same a long short knows later eqv rule
  exact ⟨long,fun e => later (e ▸ knows),rule long knows eqv,eqv⟩

/-- Ch. 7, pp. 238, 242–244, 250, 263–265. These operations stand for capacities to
illustrate, use a distributive term and employ the paraphrase in a classifying context. Their
availability is assumed, not derived from a truth equivalence. -/
theorem elaboratingAPredicateUse :
    ∀ (A B C D : Type) (illustrate : A → B) (distribute : B → C) (paraphrase : C → D)
      (predicateUse : A → Prop) (sortalUse : B → Prop) (dstUse : C → Prop) (propertyTalk : D →
      Prop), (∀ (a : A), (predicateUse a) → (sortalUse ((illustrate a)))) → (∀ (b : B), (sortalUse
      b) → (dstUse ((distribute b)))) → (∀ (c : C), (dstUse c) → (propertyTalk ((paraphrase c))))
      → (∃ (elaborate : A → D), ∀ (a : A), (predicateUse a) → (elaborate a) = (paraphrase
      ((distribute ((illustrate a))))) ∧ (propertyTalk ((elaborate a)))) := by
  intro A B C D illustrate distribute paraphrase pred noun dst prop first second third
  exact ⟨fun a => paraphrase (distribute (illustrate a)),fun a h => ⟨rfl,third _ (second _ (first _ h))⟩⟩

/-- Ch. 7, pp. 252, 262, 270. The expression variable is the illustration “Snow is white”.
Being a declarative sentence is the relevant category. No premise about the colour of snow
enters the classification. -/
theorem snowIsWhiteAsExample :
    ∀ (E : Type) (role : E → E → Prop) (sentence proposition dstSentence : E → Prop) (snow : E),
      ((proposition snow) ↔ (dstSentence snow)) → ((dstSentence snow) ↔ (∀ (e : E), (role e snow)
      → (sentence e))) → (role snow snow) → (∀ (e : E), (role e snow) → (sentence snow) →
      (sentence e)) → ((proposition snow) ↔ (sentence snow)) := by
  intro E role sentence proposition dst snow first second refl same
  have eqv := first.trans second
  exact ⟨fun p => eqv.mp p snow refl,fun s => eqv.mpr (fun e h => same e h s)⟩

/-- Ch. 7, pp. 242, 265–268. This makes explicit the additional interpretation suggested by
note 45. Dot quotation alone supplies neither an abstraction principle nor this clause on
reference. -/
theorem referenceByAnAbstractor :
    ∀ (E N O : Type) (role : E → E → Prop) (nominal : E → N) (ref : N → O → Prop) (abstract : E →
      O), (∀ (e f : E), (abstract e) = (abstract f) ↔ (role e f)) → (∀ (e : E) (x : O), (ref
      ((nominal e)) x) ↔ x = (abstract e)) → (∀ (e f : E), (role e f) ↔ (∃ (x : O), (ref ((nominal
      e)) x) ∧ (ref ((nominal f)) x))) := by
  intro E N O role nominal ref abstract criterion naming e f
  constructor
  · intro h
    exact ⟨abstract e,(naming e _).mpr rfl,(naming f _).mpr ((criterion e f).mpr h)⟩
  · rintro ⟨x,a,b⟩
    exact (criterion e f).mp (((naming e x).mp a).symm.trans ((naming f x).mp b))

/-- Ch. 7, pp. 242, 268. Brandom explicitly offers equivalence classes as an optional
construal on page 242. The construction realizes the identity requirement, leaving the
semantic decision to introduce such referents open. -/
theorem roleClassAbstraction :
    ∀ (E : Type) (role : E → E → Prop), (∀ (e : E), (role e e)) → (∀ (e f : E), (role e f) → (role
      f e)) → (∀ (e f g : E), (role e f) → (role f g) → (role e g)) → (∃ (classOf : E → E → Prop),
      (∀ (e g : E), (classOf e g) ↔ (role g e)) ∧ (∀ (e f : E), (classOf e) = (classOf f) ↔ (role
      e f))) := by
  intro E role refl sym trans
  refine ⟨fun e g => role g e,fun _ _ => Iff.rfl,?_⟩
  intro e f
  have same := roleEquivalenceAndClassification E role refl sym trans e f
  constructor
  · intro h
    exact same.mpr (fun g => Iff.of_eq (congrFun h g))
  · intro h
    exact funext (fun g => propext (same.mp h g))

/-- Ch. 7, pp. 242, 264–265, 268. This is a condition for preserving Bergmann’s equivalence
under the optional class interpretation. It is a semantic assumption about the chosen role
relation. -/
theorem applyingAPredicateViaItsClass :
    ∀ (E O : Type) (role : E → E → Prop) (applies : E → O → Prop), (∀ (e : E), (role e e)) → ((∀
      (e f : E) (x : O), (role f e) → (applies f x) → (applies e x)) ↔ (∀ (e : E) (x : O),
      (applies e x) ↔ (∃ (f : E), (role f e) ∧ (applies f x)))) := by
  intro E O role applies refl
  constructor
  · intro transfer e x
    exact ⟨fun a => ⟨e,refl e,a⟩,fun ⟨f,r,a⟩ => transfer e f x r a⟩
  · exact fun same e f x r a => (same e x).mpr ⟨f,r,a⟩

/-- Ch. 7, pp. 242, 265–268. This gives one limited realization of Brandom’s permissive
reading. The referent assigned to the nominalization of e is the class ref(e). No claim is
made that properties must be classes of expressions. -/
theorem classifyingWithAnAdditionalReferent :
    ∀ (E : Type) (role : E → E → Prop) (adjective : E → Prop) (triangular : E), (∀ (e : E), (role
      e e)) → (∀ (e f : E), (role e f) → (role f e)) → (∀ (e f g : E), (role e f) → (role f g) →
      (role e g)) → (∀ (e : E), (role e triangular) → (adjective e)) → (∃ (ref : E → E → Prop), (∀
      (e f : E), (ref e) = (ref f) ↔ (role e f)) ∧ (ref triangular triangular) ∧ (∀ (e : E), (ref
      triangular e) → (adjective e))) := by
  intro E role adjective triangular refl sym trans category
  obtain ⟨f,members,identity⟩ := roleClassAbstraction E role refl sym trans
  exact ⟨f,identity,(members _ _).mpr (refl triangular),fun e h => category e ((members _ _).mp h)⟩

/-- Ch. 7, pp. 239, 242–244, 265, 268. The German and English illustrations come from pages
239–244. Only the classification is needed in Sellars’s solution to the translation objection. -/
theorem germanExampleAndAbstraction :
    ∀ (E N O : Type) (role : E → E → Prop) (nominal : E → N) (ref : N → O → Prop) (abstract : E →
      O) (adjective : E → Prop) (triangular dreieckig : E), (∀ (e f : E), (abstract e) = (abstract
      f) ↔ (role e f)) → (∀ (e : E) (x : O), (ref ((nominal e)) x) ↔ x = (abstract e)) → (role
      triangular dreieckig) → (∀ (e : E), (role e triangular) → (adjective e)) → (∀ (e : E), (role
      e dreieckig) → (adjective e)) ∧ (∃ (x : O), (ref ((nominal triangular)) x) ∧ (ref ((nominal
      dreieckig)) x)) := by
  intro E N O role nominal ref abs adjective en de same naming eqv cat
  refine ⟨?_,(referenceByAnAbstractor E N O role nominal ref abs same naming en de).mp eqv⟩
  intro e h
  exact cat e ((same e en).mp (((same e de).mpr h).trans ((same en de).mpr eqv).symm))

/-- Ch. 7, pp. 267–270, 272. The result uses the ontological premise about nameability in
addition to the semantic distinction. Reference ranges over proposed ways of picking out the
same object in possible situations. -/
theorem apparentNamesAndRealSubjects :
    ∀ (N O S : Type) (ostensible genuine : N → Prop) (ref : S → N → O → Prop) (real : O → Prop),
      (∀ (n : N), (ostensible n) → ¬genuine n) → (∀ (x : O), (real x) → (∃ (s : S) (n : N),
      (genuine n) ∧ (ref s n x))) → ¬(∃ (x : O), (real x) ∧ (∀ (s : S) (n : N), (ref s n x) →
      (ostensible n))) := by
  intro N O S apparent genuine ref real exclude nameable
  rintro ⟨x,r,only⟩
  obtain ⟨s,n,g,h⟩ := nameable x r
  exact exclude n (only s n h) g

/-- Ch. 7, pp. 269–272. The last requirement is a substantive further restriction on possible
reference. It is not part of the thesis that certain nominalizations are merely ostensible
names. -/
theorem whenExcludingNamesExcludesObjects :
    ∀ (N O S : Type) (crossCategory genuine : N → Prop) (ref : S → N → O → Prop) (real subject : O
      → Prop), (∀ (n : N), (crossCategory n) → ¬genuine n) → (∀ (x : O), (real x) → (subject x) →
      (∃ (s : S) (n : N), (genuine n) ∧ (ref s n x))) → (∀ (x : O) (s : S) (n : N), (subject x) →
      (genuine n) → (ref s n x) → (crossCategory n)) → ¬(∃ (x : O), (subject x) ∧ (real x)) := by
  intro N O S cross genuine ref real subject exclude names only
  rintro ⟨x,h,r⟩
  have usable := (semanticRestrictionAndReality N O S cross genuine ref (fun o => real o ∧ subject o) exclude).mp
    (fun o both => names o both.1 both.2)
  obtain ⟨s,n,out,g,t⟩ := usable x ⟨r,h⟩
  exact out (only x s n h g t)

/-- Ch. 7, pp. 245–247, 271. The second argument of each relation is the proposed one-in-many,
here construed distributively. Brandom offers the swimming as a difficulty for his own
reconstruction, not as a settled example in Sellars. -/
theorem swimmingAsAParticular :
    ∀ (O K : Type) (fallsUnder exemplifies : O → K → Prop) (sortal : K → Prop) (swim dog : O)
      (swimming dogKind : K), (fallsUnder swim swimming) → (fallsUnder dog dogKind) → (sortal
      swimming) → (sortal dogKind) → (∀ (x : O) (k : K), (sortal k) → (fallsUnder x k) →
      ¬exemplifies x k) → ¬exemplifies swim swimming ∧ ¬exemplifies dog dogKind ∧ (∃ (k : K),
      (sortal k) ∧ (fallsUnder swim k) ∧ ¬exemplifies swim k) := by
  intro O K falls exemplifies sortal swim dog swimming dogs a b s d apart
  have h := apart swim swimming s a
  exact ⟨h,apart dog dogs d b,swimming,s,a,h⟩

/-- Ch. 1, pp. 30–32, cf. Ch. 7, pp. 269–272. The test ranges over candidate domains to
isolate what a uniform inference would require. On page 272 Brandom stresses the scope for
alternative interpretations of the descriptive language itself. -/
theorem interpretingScientificDescriptions :
    ∀ (D N O S : Type) (describes : D → O → Prop) (scientific : D → Prop) (genuine : N → Prop)
      (ref : S → N → O → Prop), ((∀ (real : O → Prop), (∀ (x : O), (real x) → (∃ (d : D),
      (scientific d) ∧ (describes d x))) → (∀ (x : O), (real x) → (∃ (s : S) (n : N), (genuine n)
      ∧ (ref s n x)))) ↔ (∀ (d : D) (x : O), (scientific d) → (describes d x) → (∃ (s : S) (n :
      N), (genuine n) ∧ (ref s n x)))) := by
  intro D N O S describes science genuine ref
  constructor
  · intro all d x sc desc
    apply all (fun y => y = x) _ x rfl
    rintro y rfl
    exact ⟨d,sc,desc⟩
  · intro names real covered x h
    obtain ⟨d,s,r⟩ := covered x h
    exact names d x s r

/-- Ch. 1, pp. 30–32, cf. Ch. 7, pp. 269–272. Chapter 7 closes by considering interpretations
of scientific language. The proof takes even the semantic restriction for granted and spells
out the remaining demand on each interpretation. The names and descriptions may vary with it. -/
theorem scienceUnderDifferentInterpretations :
    ∀ (I D N O S : Type) (scientific : D → Prop) (describes : I → D → O → Prop) (genuine : I → N →
      Prop) (crossCategory : N → Prop) (ref : I → S → N → O → Prop) (real : O → Prop), (∀ (i : I)
      (x : O), (real x) → (∃ (d : D), (scientific d) ∧ (describes i d x))) → (∀ (i : I) (n : N),
      (crossCategory n) → ¬genuine i n) → ((∀ (i : I) (x : O), (real x) → (∃ (s : S) (n : N),
      (genuine i n) ∧ (ref i s n x))) ↔ (∀ (i : I) (d : D) (x : O), (scientific d) → (describes i
      d x) → (real x) → (∃ (s : S) (n : N), ¬crossCategory n ∧ (genuine i n) ∧ (ref i s n x)))) := by
  intro I D N O S science describes genuine cross ref real covers exclude
  constructor
  · intro naming i _ x _ _ r
    exact (semanticRestrictionAndReality N O S cross (genuine i) (ref i) real (exclude i)).mp (naming i) x r
  · intro other i
    apply (semanticRestrictionAndReality N O S cross (genuine i) (ref i) real (exclude i)).mpr
    intro x r
    obtain ⟨d,sc,dx⟩ := covers i x r
    exact other i d x sc dx r

end PhilosophyLean.Brandom.Nominalism

namespace PhilosophyLean.Brandom.Nominalism.Histories

/-- Ch. 7, pp. 239, 242–244, 262. The actual use of the German expression supplies the
witness, independently of the universal classification. An expression appearing in dot quotes
need not belong to the language under discussion. -/
theorem usingTheGermanIllustration :
    ∀ (E : Type) (role : E → E → Prop) (used adjective : E → Prop) (triangular dreieckig : E), (∀
      (e : E), (role e e)) → (∀ (e f : E), (role e f) → (role f e)) → (∀ (e f g : E), (role e f) →
      (role f g) → (role e g)) → (role triangular dreieckig) → ¬used triangular → (used dreieckig)
      → (∀ (e : E), (role e dreieckig) → (adjective e)) → (∀ (e : E), (role e triangular) →
      (adjective e)) ∧ (∃ (e : E), (used e) ∧ (role e triangular) ∧ e ≠ triangular ∧ (adjective
      e)) := by
  intro E role used adj en de refl sym trans same absent here german
  have english := (translatingTheIllustration E role adj en de refl sym trans same).mpr german
  exact ⟨english,de,here,sym _ _ same,fun eq => absent (eq ▸ here),german de (refl de)⟩

/-- Ch. 7, pp. 244, 249–250, 269. The passage from possible-language membership to narrow
existence is displayed as a conditional. On page 269 Brandom leaves open what would justify
that passage. -/
theorem narrowStandingOfVirtualTypes :
    ∀ (E L : Type) (possible : L → Prop) (belongs : E → L → Prop) (asTriangular predicate narrow :
      E → Prop), (∃ (l : L) (e : E), (possible l) ∧ (belongs e l) ∧ (asTriangular e)) → (∀ (l : L)
      (e : E), (possible l) → (belongs e l) → (asTriangular e) → (predicate e)) → ((∀ (e : E), (∃
      (l : L), (possible l) ∧ (belongs e l)) → (asTriangular e) → (narrow e)) → (∃ (e : E),
      (narrow e) ∧ (asTriangular e) ∧ (predicate e))) ∧ (¬(∃ (e : E), (narrow e) ∧ (asTriangular
      e)) → (∃ (l : L) (e : E), (possible l) ∧ (belongs e l) ∧ (asTriangular e) ∧ (predicate e) ∧
      ¬narrow e)) := by
  intro E L possible belongs role pred narrow exampleOf classify
  obtain ⟨l,e,p,b,r⟩ := exampleOf
  have c := classify l e p b r
  exact ⟨fun takeIn => ⟨e,takeIn e ⟨l,p,b⟩ r,r,c⟩,fun no => ⟨l,e,p,b,r,c,fun h => no ⟨e,h,r⟩⟩⟩

/-- Ch. 7, pp. 244, 269. Brandom attributes the first commitment to Sellars. The proof appeals
separately to a possible example and an admission principle to make the further ontological
step on page 269 explicit. -/
theorem predicationWithoutSpeech :
    ∀ (W L E : Type) (silent propertyClaim predicateClaim : W → Prop) (possible : W → L → Prop)
      (belongs : E → L → Prop) (asTriangular predicate : E → Prop) (narrow : W → E → Prop), (∀ (w
      : W), (silent w) → (propertyClaim w)) → (∀ (w : W), (propertyClaim w) → (predicateClaim w))
      → (∀ (w : W), (predicateClaim w) → (∀ (l : L) (e : E), (possible w l) → (belongs e l) →
      (asTriangular e) → (predicate e))) → (∀ (w : W), (silent w) → (predicateClaim w) ∧ ((∃ (l :
      L) (e : E), (possible w l) ∧ (belongs e l) ∧ (asTriangular e)) → (∀ (e : E), (∃ (l : L),
      (possible w l) ∧ (belongs e l)) → (asTriangular e) → (narrow w e)) → (∃ (e : E), (narrow w
      e) ∧ (asTriangular e) ∧ (predicate e)))) := by
  intro W L E silent propertyClaim predicateClaim possible belongs role predicate narrow persists paraphrase scope w none
  have h := paraphrase w (persists w none)
  refine ⟨h,?_⟩
  intro exampleOf includeTypes
  exact (narrowStandingOfVirtualTypes E L (possible w) belongs role predicate (narrow w) exampleOf (scope w h)).1 includeTypes

/-- Ch. 7, pp. 244–245, 269. Counting those types in the narrow world is a further assumption.
Brandom raises the difficulty on page 269 and leaves the understanding of the narrow sense
unsettled. -/
theorem anUninstantiatedType :
    ∀ (E T : Type) (virtual narrow asTriangular : E → Prop) (token : T → E → Prop), (∃ (e : E),
      (virtual e) ∧ (asTriangular e)) → (∀ (e : E), (virtual e) → (asTriangular e) → (narrow e)) →
      (∀ (t : T) (e : E), ¬token t e) → (∃ (e : E), (asTriangular e) ∧ (narrow e) ∧ ¬(∃ (t : T),
      (token t e))) ∧ ¬(∀ (e : E), (narrow e) → (∃ (t : T), (token t e))) := by
  intro E T virtual narrow role token witness bridge absent
  obtain ⟨e,v,r⟩ := witness
  have n := bridge e v r
  have no : ¬∃ t, token t e := fun ⟨t,h⟩ => absent t e h
  exact ⟨⟨e,r,n,no⟩,fun all => no (all e n)⟩

end PhilosophyLean.Brandom.Nominalism.Histories

namespace PhilosophyLean.Brandom.Nominalism

/-- Ch. 7, pp. 246, 251–253, 270. The clauses are restricted to the relevant class of common
nouns. Page 270 returns to the difficulty of preventing the application criteria from doing
the work attributed to universals. -/
theorem doubleUseOfLion :
    ∀ (E : Type) (individuates applies permitsDST permitsKindName : E → Prop) (associatedPredicate
      : E → E) (lion : E), (individuates lion) → (applies lion) → (∀ (e : E), (individuates e) →
      (permitsDST e)) → (∀ (e : E), (applies e) → (applies ((associatedPredicate e)))) → (∀ (e :
      E), (applies ((associatedPredicate e))) → (permitsKindName e)) → (permitsDST lion) ∧
      (permitsKindName lion) ∧ (applies ((associatedPredicate lion))) := by
  intro E individ applies dst kind pred lion idn app makeDST classify makeKind
  have p := classify lion app
  exact ⟨makeDST lion idn,makeKind lion p,p⟩

/-- Ch. 7, pp. 243–245, 250. A token serves as an illustration on page 243. Page 244 admits
types from merely possible languages. The two existential claims range over different kinds of
items. -/
theorem typesAndTheirTokens :
    ∀ (T E L : Type) (typeOf : T → E) (languageOf : T → L) (belongs : E → L → Prop) (actual
      possible : L → Prop) (uttered : T → Prop), (∀ (t : T), (uttered t) → (actual ((languageOf
      t))) ∧ (belongs ((typeOf t)) ((languageOf t)))) → (∀ (l : L), (actual l) → (possible l)) →
      (∀ (t : T), (uttered t) → (∃ (l : L), (possible l) ∧ (belongs ((typeOf t)) l))) ∧ (∀ (e :
      E), (∀ (l : L), (belongs e l) → ¬actual l) → ¬(∃ (t : T), (uttered t) ∧ (typeOf t) = e)) := by
  intro T E L typeOf languageOf inLang actual possible spoken occur includeActual
  constructor
  · intro t u
    have h := occur t u
    exact ⟨languageOf t,includeActual _ h.1,h.2⟩
  · rintro e only ⟨t,u,rfl⟩
    have h := occur t u
    exact only _ h.2 h.1

/-- Ch. 7, pp. 242–244, 269. This applies the translation principle to virtual expression-
types without assuming that any witness occurs in the actual world. -/
theorem aVirtualRoleInTranslation :
    ∀ (E L : Type) (possible : L → Prop) (belongs : E → L → Prop) (role : E → E → Prop) (a b : E),
      (∀ (e : E), (role e e)) → (∀ (e f : E), (role e f) → (role f e)) → (∀ (e f g : E), (role e
      f) → (role f g) → (role e g)) → (role a b) → (∀ (e : E), (∃ (l : L), (possible l) ∧ (belongs
      e l) ∧ (role e a)) ↔ (∃ (l : L), (possible l) ∧ (belongs e l) ∧ (role e b))) := by
  intro E L possible belongs role a b refl sym trans same e
  have eqv := (roleEquivalenceAndClassification E role refl sym trans a b).mp same e
  exact ⟨fun ⟨l,p,h,r⟩ => ⟨l,p,h,eqv.mp r⟩,fun ⟨l,p,h,r⟩ => ⟨l,p,h,eqv.mpr r⟩⟩

/-- Ch. 7, pp. 267–268. Brandom allows failure of reference for genuine singular terms. The
premise about another possible successful use specifies the case further. -/
theorem failedAndExcludedReference :
    ∀ (N O S : Type) (genuine : N → Prop) (ref : S → N → O → Prop) (name : N) (here : S), (genuine
      name) → (∀ (x : O), ¬ref here name x) → (∃ (s : S) (x : O), (ref s name x)) → (∃ (s : S) (x
      : O), s ≠ here ∧ (ref s name x)) ∧ ¬(∀ (n : N), (genuine n) → (∃ (x : O), (ref here n x))) := by
  intro N O S genuine ref name here g fails possible
  obtain ⟨s,x,h⟩ := possible
  exact ⟨⟨s,x,fun e => fails x (e ▸ h),h⟩,fun all => (all name g).elim (fun y r => fails y r)⟩

/-- Ch. 7, pp. 265–268. Brandom distinguishes exclusionary and permissive approaches on page
268. He asks proponents of either approach to argue for it. -/
theorem functionalClassificationAndExclusion :
    ∀ (N O : Type) (nominalized classifies exhaustedByClassification : N → Prop) (ref : N → O →
      Prop), (∀ (n : N), (nominalized n) → (classifies n)) → (∀ (n : N) (x : O), (classifies n) →
      (ref n x) → ¬exhaustedByClassification n) → ((∀ (n : N), (nominalized n) →
      (exhaustedByClassification n)) → (∀ (n : N) (x : O), (nominalized n) → ¬ref n x)) ∧ ((∃ (n :
      N) (x : O), (nominalized n) ∧ (ref n x)) → (∃ (n : N), (classifies n) ∧
      ¬exhaustedByClassification n)) := by
  intro N O nominal classify exhausted ref insight extra
  constructor
  · exact fun all n x h r => extra n x (insight n h) r (all n h)
  · rintro ⟨n,x,h,r⟩
    exact ⟨n,insight n h,extra n x (insight n h) r⟩

/-- Ch. 7, pp. 245–247, 249–251, 269. The conditional follows the reply Brandom tentatively
attributes to Sellars. It starts from the admission of this one-in-many, the very point
Brandom says calls for clarification. -/
theorem classifiedNotExemplified :
    ∀ (K E : Type) (narrow universal : K → Prop) (classifies exemplified : K → E → Prop) (k : K),
      (narrow k) → (∀ (u : K), (universal u) → ¬narrow u) → (∀ (u : K) (e : E), (exemplified u e)
      → (universal u)) → (∃ (e : E), (classifies k e)) → ¬universal k ∧ (∃ (e : E), (classifies k
      e) ∧ ¬exemplified k e) := by
  intro K E narrow universal classifies exemplified k includeK exclude only instanceOf
  have no : ¬universal k := fun u => exclude k u includeK
  obtain ⟨e,h⟩ := instanceOf
  exact ⟨no,e,h,fun ex => no (only k e ex)⟩

/-- Ch. 7, pp. 267–271. These are consequences for the scope of Brandom’s reconstruction. He
leaves open how Sellars would understand gerunds and whether the formulation of the
restriction is too wide. -/
theorem aGerundNamingAnEvent :
    ∀ (N O S : Type) (gerund crossCategory genuine : N → Prop) (ref : S → N → O → Prop) (swim :
      O), (∀ (n : N), (gerund n) → (crossCategory n)) → ((∃ (s : S) (n : N), (gerund n) ∧ (genuine
      n) ∧ (ref s n swim)) → ¬(∀ (n : N), (crossCategory n) → ¬genuine n)) ∧ ((∀ (n : N),
      (crossCategory n) → ¬genuine n) → (∃ (s : S) (n : N), (genuine n) ∧ (ref s n swim)) → (∃ (s
      : S) (n : N), (genuine n) ∧ ¬gerund n ∧ (ref s n swim))) := by
  intro N O S gerund cross genuine ref swim fromVerb
  constructor
  · rintro ⟨_,n,h,g,_⟩ exclude
    exact exclude n (fromVerb n h) g
  · rintro exclude ⟨s,n,g,h⟩
    exact ⟨s,n,g,fun v => exclude n (fromVerb n v) g,h⟩

end PhilosophyLean.Brandom.Nominalism
