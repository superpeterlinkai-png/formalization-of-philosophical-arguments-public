/-!
# 黑格尔，《哲学全书》1830，§§183–185（GW 20, 193–195）

第 183 节写第一格 E–B–A。个别者经由某项特殊的质同普遍规定联结。
第 184 节说，经验的具体主词有许多质，各可充任中项。同一个中项本身
又有多个规定，因而能通向不同的普遍项。附释由此说明，相反的规定
也可以各有形式推论支持。选定某一方面较为本质，又须给出根据。

第 185 节指出，两端的联系经过中介，两端同中项的联系却仍是直接的。
每次把两个前提各作推论，又有四个前提待证。Grounding 按有限推论树
逐处计数。第 189 节中各格互相预设的关系另见 HegelLogicSystem。

德文正文及附释见 GW 20 https://hegel.idealismedition.com/text?work=gw-20
-/

namespace PhilosophyLean.HegelSyllogism

variable {Entity : Type} {x : Entity} {M N U V : Entity → Prop}

/-- § 183. The singular falls under a universal through a particular quality. -/
theorem firstFigure (minor : M x) (major : ∀ a, M a → U a) : U x :=
  major x minor

/-- §184. Two different particular qualities of the same individual can serve as middle terms. -/
theorem twoMiddles (mx : M x) (nx : N x)
    (mu : ∀ a, M a → U a) (nv : ∀ a, N a → V a) : U x ∧ V x :=
  ⟨firstFigure mx mu, firstFigure nx nv⟩

/-- §184. A single middle term can connect the individual with different universals. -/
theorem oneMiddleTwoUniversals (mx : M x)
    (mu : ∀ a, M a → U a) (mv : ∀ a, M a → V a) : U x ∧ V x :=
  ⟨firstFigure mx mu, firstFigure mx mv⟩

/-- §184, GW 20, 194. Support means the availability of a formal inference from the selected
aspect. The relation between the determinations is supplied separately. Hegel is discussing what
this procedure lets one prove and its inadequacy for truth. -/
theorem opposedConclusionsThroughDifferentAspects :
    ∀ (X D : Type) (x : X) (M N : X → Prop) (supported : X → D → Prop) (opposed : D → D → Prop) (u
      v : D), (M x) → (N x) → (opposed u v) → (∀ (a : X), (M a) → (supported a u)) → (∀ (a : X),
      (N a) → (supported a v)) → (∃ (d e : D), (supported x d) ∧ (supported x e) ∧ (opposed d e)) := by
  intro X D x M N supported opposed u v m n clash first second
  have both := twoMiddles m n first second
  exact ⟨u,v,both.1,both.2,clash⟩

/-- § 185. A finite outline of grounds, with a major and a minor at each inference. -/
inductive Grounding where
  | immediate
  | inference (major minor : Grounding)

/-- §185. Each occurrence counts, even if two premises have the same content. -/
def outstanding : Grounding → Nat
  | .immediate => 1
  | .inference major minor => outstanding major + outstanding minor

/-- Provide a syllogism for every immediate premise at the current stage. -/
def justifyAll : Grounding → Grounding
  | .immediate => .inference .immediate .immediate
  | .inference major minor => .inference (justifyAll major) (justifyAll minor)

def furtherGrounds : Nat → Grounding → Grounding
  | 0, tree => tree
  | n+1, tree => justifyAll (furtherGrounds n tree)

/-- §185, GW 20, 194–195. The count concerns occurrences. The premise may recur in different
branches. This is the specific demand for further proof in §185, prior to the mutual mediation
of the figures in §189. -/
theorem theDoublingDemandForFurtherProofs :
    ∀ (t : Grounding) (n : Nat), (outstanding ((furtherGrounds n t))) = 2 ^ n * (outstanding t) ∧
      0 < (outstanding ((furtherGrounds n t))) := by
  intro t n
  have doubles : ∀ z : Grounding, outstanding (justifyAll z) = 2 * outstanding z := by
    intro z
    induction z with
    | immediate => rfl
    | inference l r ih jh =>
      change outstanding (justifyAll l) + outstanding (justifyAll r) = 2 * (outstanding l + outstanding r)
      rw [ih,jh,Nat.mul_add]
  have positive : ∀ z : Grounding, 0 < outstanding z := by
    intro z
    induction z with
    | immediate => exact Nat.zero_lt_one
    | inference l r ih _ => exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)
  refine ⟨?_,positive _⟩
  induction n with
  | zero => exact (Nat.one_mul _).symm
  | succ n ih =>
    calc
      _ = 2 * outstanding (furtherGrounds n t) := doubles _
      _ = 2 * (2 ^ n * outstanding t) := congrArg (2 * ·) ih
      _ = (2 * 2 ^ n) * outstanding t := (Nat.mul_assoc ..).symm
      _ = 2 ^ (n + 1) * outstanding t := congrArg (· * outstanding t) ((Nat.mul_comm ..).trans (Nat.pow_succ ..).symm)

end PhilosophyLean.HegelSyllogism
