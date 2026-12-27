namespace Read.Descartes

/-- Discours III. As long as reasons for turning remain too slight,
    the second maxim keeps the traveller on the chosen heading. -/
theorem lostTraveller {D : Type} (heading : Nat → D) (grounds : Nat → Prop)
    (firm : ∀ k, ¬ grounds k → heading (k + 1) = heading k)
    (n : Nat) (slight : ∀ k, k < n → ¬ grounds k) :
    heading n = heading 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (firm n (slight n (Nat.lt_succ_self n))).trans
      (ih fun k hk => slight k (Nat.lt_succ_of_lt hk))

/-- Discours VI. Predictions are deterministic in this test. A new
    observation need only be decisive between the two explanations
    if at least one of the two predictions is borne out. -/
theorem differingExperiment {E R : Type} (a b : E → R)
    (previous : E → Prop) (same : ∀ e, previous e → a e = b e)
    (next : E) (diff : a next ≠ b next) :
    ¬ previous next ∧
    ∀ r, (a next = r ∨ b next = r) →
      ((a next = r ∧ b next ≠ r) ∨ (a next ≠ r ∧ b next = r)) := by
  refine ⟨fun h => diff (same _ h), ?_⟩
  intro r h
  rcases h with first | second
  · exact Or.inl ⟨first, fun other => diff (first.trans other.symm)⟩
  · exact Or.inr ⟨fun other => diff (other.trans second.symm), second⟩

/-- Discours V. Only machines whose response is fixed by the indicated
    trigger are tested. A question may permit more than one answer. -/
theorem wordsAndOccasions {C S A : Type} (signal : C → S) (apt : C → A → Prop)
    (u v : C) (same : signal u = signal v)
    (possible : ∀ c, ∃ a, apt c a)
    (conflict : ∀ a, apt u a → ¬ apt v a) :
    (∃ a b, apt u a ∧ apt v b ∧ a ≠ b) ∧
      ¬ ∃ reply : S → A, ∀ c, apt c (reply (signal c)) := by
  obtain ⟨a, ha⟩ := possible u
  obtain ⟨b, hb⟩ := possible v
  refine ⟨⟨a,b,ha,hb,fun eq => conflict a ha (eq.symm ▸ hb)⟩, ?_⟩
  rintro ⟨f, good⟩
  exact conflict _ (good u) (same.symm ▸ good v : apt v (f (signal u)))

/-- Passions I, art. 44. A direct wish to widen the pupil is one
    volition among others. Do not infer inability from its failure. -/
theorem pupil {V : Type} (widens : V → Prop) (direct distant : V)
    (fails : ¬ widens direct) (works : widens distant) :
    (∃ v, widens v) ∧ direct ≠ distant ∧ ¬ ((∃ v, widens v) → widens direct) :=
  ⟨⟨distant, works⟩, fun e => fails (e.symm ▸ works), fun f => fails (f ⟨distant,works⟩)⟩

/-- Elisabeth, 16 August 1645. The letter infers loss of the capacity
    for reasonable satisfaction from loss of the power of reasoning. -/
theorem illness {T : Type} (ill canReason canEnjoy : T → Prop)
    (needs : ∀ t, canEnjoy t → canReason t)
    (loss : ∃ t, ill t ∧ ¬ canReason t) :
    ∃ t, ill t ∧ ¬ canReason t ∧ ¬ canEnjoy t := by
  obtain ⟨t, sick, lost⟩ := loss
  exact ⟨t, sick, lost, fun h => lost (needs t h)⟩

/-- Descartes, 1 September 1645. Neither restriction can be dropped
    just by treating it as implicit in the other. The outcome is ability
    to attain contentment, not contentment on the occasion. -/
theorem revisedRange :
    ∃ (free informed able : Nat → Prop),
      (∀ x, free x → informed x → able x) ∧
      (∃ x, free x ∧ informed x) ∧
      (∃ x, free x ∧ ¬ able x) ∧ (∃ x, informed x ∧ ¬ able x) := by
  refine ⟨fun x => x ≠ 1, fun x => x ≠ 2, fun x => x ≠ 1 ∧ x ≠ 2,
    fun _ f i => ⟨f,i⟩, ⟨0, by decide, by decide⟩, ⟨2, by decide, ?_⟩, 1, by decide, ?_⟩
  · exact fun h => h.2 rfl
  · exact fun h => h.1 rfl

/-- Compendium, opening. Restricting the range to sad airs that can
    be composed retains the very same air as the bearer of pleasure. -/
theorem sadAir {A : Type} (canCompose sad pleases : A → Prop) :
    (∃ x, canCompose x ∧ sad x ∧ pleases x) ↔
      ∃ x : {a // canCompose a ∧ sad a}, pleases x.val := by
  constructor
  · rintro ⟨x, c, s, p⟩
    exact ⟨⟨x, c, s⟩, p⟩
  · rintro ⟨⟨x, c, s⟩, p⟩
    exact ⟨x, c, s, p⟩

/-- Compendium, time. At three, the first pair is regarded as one
    member. At four, the third is regrouped with the fourth. -/
def pairs {T : Type} (a b c d : T) : List (List T) := [[a,b],[c,d]]

theorem grouping {T : Type} (a b c d : T) :
    ([[a,b],[c]] : List (List T)).join ++ [d] = (pairs a b c d).join ∧
    ([[a,b],[c]] : List (List T)) ++ [[d]] ≠ pairs a b c d := by
  refine ⟨rfl, fun h => ?_⟩
  exact (by decide : (3 : Nat) ≠ 2) (congrArg List.length h)

/-- Sixth Replies, triangle. Truth at every time under one decree
    and quantification over decrees have distinct scopes here.
    No worlds containing inconsistent geometries are postulated. -/
theorem fixedOrder :
    ∃ (decreed holds : Bool → Nat → Prop),
      (∀ d t, decreed d t ↔ holds d t) ∧
      (∀ t, holds true t) ∧ ¬ (∀ d t, holds d t) := by
  exact ⟨fun d _ => d = true, fun d _ => d = true, fun _ _ => Iff.rfl,
    fun _ => rfl, fun h => Bool.false_ne_true (h false 0)⟩

/-- Fifth Meditation. Even a biconditional at each possible location
    does not supply any mountain. It does allow nonempty instances too. -/
theorem valley :
    ∀ actual : Bool, ∃ m v : Nat → Prop, (∀ i, m i ↔ v i) ∧
       ((∃ i, m i ∧ v i) ↔ actual = true) := by
  intro a
  exact ⟨fun _ => a = true, fun _ => a = true, fun _ => Iff.rfl,
    fun ⟨_,h,_⟩ => h, fun h => ⟨0,h,h⟩⟩

/-- Caterus, First Objections. 'Existing lion' has both marks by
    composition. The inference to an exemplification requires more. -/
theorem lion :
    ∃ lion present : Bool → Prop, (∃ z, lion z) ∧ (∃ z, present z) ∧
      (∀ z, (lion z ∧ present z) → present z) ∧ ¬ (∃ z, lion z ∧ present z) := by
  refine ⟨fun z => z = true, fun z => z = false, ⟨_,rfl⟩, ⟨_,rfl⟩,
    fun _ h => h.2, ?_⟩
  exact fun ⟨_,h₁,h₂⟩ => Bool.false_ne_true (h₂.symm.trans h₁)

/-- Fourth Replies. Match the moving contact boundaries to what
    would have occurred without the change, at each instant separately. -/
theorem surfaces {I S R : Type} (sense : I → S → R) (before after : I → S)
    (same : ∀ i, before i = after i) :
    (fun i => sense i (before i)) = (fun i => sense i (after i)) ∧
    (∀ i j, before i ≠ before j → after i ≠ after j) := by
  refine ⟨funext (fun i => congrArg (sense i) (same i)), ?_⟩
  exact fun i j h e => h ((same i).trans (e.trans (same j).symm))

/-- Principles II.50. Size 2 to 1. Speeds are expressed in units
    in which the incident speed is divisible by three. -/
theorem fifthRule (k v : Nat) :
    2 * (3*k) = 2 * v + 1 * v ↔ v = 2*k := by omega

/-- II.51. The unsigned total does not select the sixth rule, even
    when C starts at rest and the outgoing directions are fixed. -/
theorem sixthRule :
    3 + 1 = (4 : Nat) ∧ (-(3 : Int) + 1 ≠ 4) ∧
    (∃ b c : Nat, 0 < c ∧ c < b ∧ b + c = 2 * 4 ∧ b ≠ 2 * 3 ∧ c ≠ 2 * 1) := by
  exact ⟨rfl, by decide, 5, 3, by decide, by decide, rfl, by decide, by decide⟩

/-- Météores VIII. Finest printed grid, HF = 8000 through 9800 by
    hundreds. Angles in arcminutes. Read a comma as degrees/minutes. -/
def onp : List Nat :=
  [40*60+44,40*60+58,41*60+10,41*60+20,41*60+26,41*60+30,
   41*60+30,41*60+28,41*60+22,41*60+12,40*60+57,40*60+36,40*60+4,
   39*60+26,38*60+38,37*60+32,36*60+6,34*60+12,31*60+31]
def sqr : List Nat :=
  [65*60+46,64*60+37,63*60+10,62*60+54,61*60+43,60*60+32,58*60+26,
   57*60+20,56*60+18,55*60+20,54*60+25,53*60+36,52*60+58,52*60+25,
   52*60,51*60+54,52*60+6,52*60+46,54*60+12]

theorem bows :
    (41*60+30 ∈ onp) ∧ (∀ a ∈ onp, a ≤ 41*60+30) ∧
    (51*60+54 ∈ sqr) ∧ (∀ a ∈ sqr, 51*60+54 ≤ a) ∧
    (∀ a ∈ onp, ∀ b ∈ sqr, a+17+590 ≤ b-17) := by
  have hi : ∀ a ∈ onp, a ≤ 41*60+30 := by simp [onp]
  have lo : ∀ b ∈ sqr, 51*60+54 ≤ b := by simp [sqr]
  refine ⟨by decide,hi,by decide,lo,?_⟩
  intro a ha b hb
  have := hi a ha
  have := lo b hb
  omega

/-- Passions II.75. For what seems merely rare, wonder is the passion
    specified by Descartes. He also allows deliberate attention. -/
theorem attention {T : Type} (kept passion attention merelyRare wonder : T → Prop)
    (retention : ∀ t, kept t → passion t ∨ attention t)
    (rarity : ∀ t, merelyRare t → passion t → wonder t)
    (t : T) (newMemory : kept t) (rare : merelyRare t) :
    wonder t ∨ attention t := by
  exact (retention t newMemory).imp (rarity t rare) id

/-- To Elisabeth, September 1646. Acquiring a reputation for fidelity
    presupposes an occasion of costly performance. The law of nations
    releases the prince where performance would ruin him altogether. -/
theorem allies {T : Type} (earns loss ruin obliged : T → Prop)
    (cost : ∀ t, earns t → loss t)
    (faith : ∀ t, ¬ ruin t → obliged t)
    (release : ∀ t, ruin t → ¬ obliged t) :
    (∀ t, earns t → ¬ ruin t → loss t ∧ obliged t) ∧
    (∀ t, ruin t → ¬ obliged t) :=
  ⟨fun t reputation safe => ⟨cost t reputation, faith t safe⟩, release⟩

/-- November 1646. Keep exactly one favourable testimony and heard
    outcome fixed as the number of silent failures grows without bound. -/
theorem spring (n : Nat) :
    ∃ tried better speaks : Nat → Prop,
      (∀ i, tried i ↔ i ≤ n) ∧ (∀ i, speaks i ↔ i = 0) ∧
      (∀ i, speaks i → tried i ∧ better i) ∧
      (∀ j, j < n → tried (j+1) ∧ ¬ better (j+1) ∧ ¬ speaks (j+1)) := by
  refine ⟨fun i => i ≤ n, fun i => i = 0, fun i => i = 0, fun _ => Iff.rfl,
    fun _ => Iff.rfl, ?_, ?_⟩
  · exact fun _ e => ⟨e.symm ▸ Nat.zero_le _,e⟩
  · exact fun _ h => ⟨h,Nat.succ_ne_zero _,Nat.succ_ne_zero _⟩

end Read.Descartes

namespace Scope.Descartes
open Read.Descartes

/-- 删去两种场合给出的信号相同这项前提。 -/
theorem altered_wordsAndOccasions : ¬ (
    ∀ {C S A : Type} (s : C → S) (ok : C → A → Prop) (u v : C), (∀ c, ∃ a, ok c a) → (∀ a, ok u a → ¬ ok v a) → (∃ a b, ok u a ∧ ok v b ∧ a ≠ b) ∧ ¬ ∃ f : S → A, ∀ c, ok c (f (s c))) := by
  intro h
  have ex := h (id : Bool → Bool) Eq false true (fun a => ⟨a,rfl⟩)
    (by rintro _ rfl; decide)
  exact ex.2 ⟨id,fun _ => rfl⟩

/-- 把书信里的两项条件删去一项，单凭能自由使用理性就断定具备能力。 -/
theorem altered_revisedRange : ¬ (
    ∃ F K A : Nat → Prop, (∀ x, F x → A x) ∧ (∃ x, F x ∧ K x) ∧ (∃ x, F x ∧ ¬ A x) ∧ (∃ x, K x ∧ ¬ A x)) := by
  rintro ⟨_,_,_,law,_,⟨x,f,bad⟩,_⟩
  exact bad (law x f)

end Scope.Descartes
