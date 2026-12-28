import systems.arguments.Brandom
import PhilosophyLean.Brandom

namespace Synthesis.Brandom
open Read.Brandom
variable {P C : Type}

-- A single scorekeeper's attributions. Entitlement is recorded separately.
structure Record (P C : Type) where
  score : Score P C
  asserts : P → C → Prop
  entails : C → C → Prop
  clash : C → C → Prop
  need : P → C → C → Prop
  initial : P → C → Prop
  challenged : P → C → Prop
  uptake : P → P → C → Prop
  warrants : P → C → C → Prop

variable (r : Record P C) (a : P)

def Accepts (c b : P) (p : C) :=
  r.uptake c b p ∧ Route r.score r.clash (r.need b p) a b c p

def Ground (b : P) (p : C) (n m : Nat) :=
  Credit r.initial r.challenged (Accepts r a) r.warrants b p n m

theorem undertaking
    (ack : ∀ b p, r.asserts b p → r.score.commit a b p)
    (carry : ∀ b p q, r.entails p q → r.score.commit a b p → r.score.commit a b q)
    (b : P) (p q : C) (say : r.asserts b p) (pq : r.entails p q) :
    r.score.commit a b p ∧ r.score.commit a b q ∧
      ∀ u, r.entails q u → r.score.commit a b u :=
  ⟨ack b p say,PhilosophyLean.Brandom.consequencesOfAnAssertion C (r.asserts b)
    (r.score.commit a b) r.entails p say (ack b) (carry b) q pq⟩

theorem barred
    (ack : ∀ b p, r.asserts b p → r.score.commit a b p)
    (carry : ∀ b p q, r.entails p q → r.score.commit a b p → r.score.commit a b q)
    (b c : P) (p q u v : C) (say : r.asserts c u) (uv : r.entails u v)
    (needed : r.need b p q) (conflict : r.clash v q) :
    ¬ Accepts r a c b p := by
  have cv := (undertaking r a ack carry c u v say uv).2.1
  exact fun take => take.2.2.2 q needed v cv conflict

theorem defaultTitle {b : P} {p : C} (start : r.initial b p)
    (openTitle : ¬ r.challenged b p) : Ground r a b p 0 0 :=
  Credit.standing start openTitle

theorem inheritance {b c : P} {p : C} {n m : Nat}
    (source : Ground r a b p n m) (take : Accepts r a c b p) :
    Ground r a c p (n+1) m :=
  Credit.communication source take

theorem justification {b : P} {p q : C} {n m : Nat}
    (source : Ground r a b p n m) (ok : r.warrants b p q) :
    Ground r a b q n (m+1) := Credit.justification source ok

theorem testimonialReason {b c : P} {p q : C}
    (start : r.initial b p) (openTitle : ¬r.challenged b p)
    (take : Accepts r a c b p) (ok : r.warrants c p q) :
    Ground r a c q 1 1 :=
  justification r a (inheritance r a (defaultTitle r a start openTitle) take) ok

-- The score records the titles warranted by the admitted moves.
structure Credits (r : Record P C) (a : P) : Prop where
  base : ∀ b p, r.initial b p → ¬ r.challenged b p → r.score.entitled a b p
  testimony : ∀ b c p, r.score.entitled a b p → Accepts r a c b p → r.score.entitled a c p
  infer : ∀ b p q, r.score.entitled a b p → r.warrants b p q → r.score.entitled a b q

theorem justified (rules : Credits r a) {b : P} {p : C} {n m : Nat}
    (path : Ground r a b p n m) : r.score.entitled a b p := by
  unfold Ground at path
  induction path with
  | standing h nc => exact rules.base _ _ h nc
  | communication _ take ih => exact rules.testimony _ _ _ ih take
  | justification _ reason ih => exact rules.infer _ _ _ ih reason

theorem entitledToConclusion (rules : Credits r a) {b c : P} {p q : C}
    (start : r.initial b p) (openTitle : ¬r.challenged b p)
    (take : Accepts r a c b p) (ok : r.warrants c p q) :
    r.score.entitled a c q :=
  justified r a rules (testimonialReason r a start openTitle take ok)

theorem knowledge (rules : Credits r a) {b c : P} {p q : C}
    (start : r.initial b p) (openTitle : ¬r.challenged b p)
    (take : Accepts r a c b p) (ok : r.warrants c p q)
    (commit : r.score.commit a c q) :
    TakesToKnow r.score a c q ↔ r.score.endorse a q :=
  ⟨fun h => h.2.2,fun own =>
    ⟨commit,entitledToConclusion r a rules start openTitle take ok,own⟩⟩

theorem perspective (rules : Credits r a) {b c d : P} {p q : C}
    (start : r.initial b p) (openTitle : ¬r.challenged b p)
    (take : Accepts r a c b p) (ok : r.warrants c p q)
    (commit : r.score.commit a c q)
    (other : r.score.commit d c q ∧ r.score.entitled d c q) :
    (TakesToKnow r.score a c q ↔ TakesToKnow r.score d c q) ↔
    (r.score.endorse a q ↔ r.score.endorse d q) := by
  rw [knowledge r a rules start openTitle take ok commit]
  have second : TakesToKnow r.score d c q ↔ r.score.endorse d q :=
    ⟨fun h => h.2.2,fun h => ⟨other.1,other.2,h⟩⟩
  rw [second]

theorem attribution {T : Type} (said : T → Prop) (own theirs : T → T → Prop)
    (x y : T) (report : said x) (identityHere : own x y)
    (blocked : ∀ t, said t → ¬theirs t y) :
    About said own y ∧ ¬ About said theirs y :=
  ⟨(counsel said own theirs x y report identityHere).1,
    (counsel said own theirs x y report identityHere).2.2.mpr blocked⟩

end Synthesis.Brandom
