/-!
# John MacFarlane, Assessment Sensitivity (Oxford 2014)

鱼条例见书页 13–14，另见 Passages.Taste。以下固定一个语言解释，以 u 表使用语境，a 表评估语境。前四章建立的
语义区别贯穿第 5–7 章的规范和分歧问题。后半书依次替换影响判断的参数。
第 3 章 now/noy 的时间索引另见 Contemporary.lean。书页加 14 得 PDF 页。
原书 https://www.johnmacfarlane.net/reltruth.pdf
-/
namespace PhilosophyLean.Assessment

variable {C W : Type}
abbrev Claim (C : Type) := C → C → Prop

/-- 第 1 章，pp. 21–23。对象与它当时的味道固定。 -/
def personal (likes : C → Prop) : Claim C := fun u _ => likes u
def assessed (likes : C → Prop) : Claim C := fun _ a => likes a

/-- §1.4，第 21–23 页。食物和原有风味固定，各语境均满足第一手味觉知识的条件。
这里把依 TP 可以肯定的场合同原处自评为真的场合等同。原处为真、现时不喜欢时，
又要求这一肯定从现在评不真，用来解释尚未撤回的旧断言何以应当撤回。 -/
def tracksAssertion (p : Claim C) (likes : C → Prop) :=
  ∀ u, p u u ↔ likes u
def tracksRetraction (p : Claim C) (likes : C → Prop) :=
  ∀ u a, p u u → ¬likes a → ¬p u a
def fixedExtension (p : Claim C) := ∀ u a, p u u ↔ p u a

/-- §1.4, pp. 21–23, desiderata 2–3. Hold the flavor at the time of use fixed. The first
condition links the initial verdict to present liking. The second takes a subsequent loss of
liking for that flavor to make the earlier positive verdict untrue on reassessment. These are
the two links needed for the incompatibility on p. 22. -/
theorem extension_obstruction (likes : C → Prop) {y n : C}
    (yes : likes y) (no : ¬ likes n) (p : Claim C)
    (tp : tracksAssertion p likes) (ret : tracksRetraction p likes) :
    ¬ fixedExtension p := by
  intro fixed
  have ok := (tp y).mpr yes
  exact ret y n ok no ((fixed y n).mp ok)

/-- §1.4, pp. 21–23, desiderata 2–5. The comparison holds the food and its original flavor
fixed. A constant value represents one way of fixing the extension absolutely. The final
conjunct concerns conflicting verdicts viewed from one perspective, a feature developed
further in ch. 6. -/
theorem taste_comparison (likes : C → Prop) {y n : C}
    (yes : likes y) (no : ¬likes n) :
    (∀ constant : Prop, ¬ tracksAssertion (fun _ _ => constant) likes) ∧
    (tracksAssertion (personal likes) likes ∧ ¬ tracksRetraction (personal likes) likes) ∧
    (tracksAssertion (assessed likes) likes ∧ tracksRetraction (assessed likes) likes ∧
      (∀ u, assessed likes u u → likes u) ∧
      (∀ u v a, ¬ (assessed likes u a ∧ ¬assessed likes v a))) := by
  have tp : tracksAssertion (personal likes) likes := fun _ => Iff.rfl
  refine ⟨fun _ h => no ((h n).mp ((h y).mpr yes)), ⟨tp, ?_⟩,
    fun _ => Iff.rfl, fun _ _ _ h => h, fun _ h => h, fun _ _ _ h => h.2 h.1⟩
  intro ret
  exact extension_obstruction likes yes no _ tp ret (fun _ _ => Iff.rfl)

/-- §1.4，第 21 页。为考察「可口」嵌入复合句后的解释，取由原子句、否定和合取构成的片段。 -/
inductive TasteForm where
  | tasty
  | other : Nat → TasteForm
  | neg : TasteForm → TasteForm
  | conj : TasteForm → TasteForm → TasteForm

def interpret (p : Claim C) (rest : Nat → Claim C) : TasteForm → Claim C
  | .tasty => p
  | .other i => rest i
  | .neg q => fun u a => ¬interpret p rest q u a
  | .conj q r => fun u a => interpret p rest q u a ∧ interpret p rest r u a

/-- §1.4, pp. 21–23, desideratum 1. Generality requires an account of embedded occurrences as
well as free-standing ones. This consequence for a fragment follows by induction from
agreement on the atoms when use and assessment coincide. -/
theorem diagonal_fragment (likes : C → Prop) (rest : Nat → Claim C)
    (q : TasteForm) (u : C) :
    interpret (personal likes) rest q u u ↔ interpret (assessed likes) rest q u u := by
  induction q with
  | tasty => exact Iff.rfl
  | other => exact Iff.rfl
  | neg _ ih => exact not_congr ih
  | conj _ _ ih jh => exact and_congr ih jh

/-- §2.4，第 37–39 页。在任一对使用与评估语境中，命题与对它的一元真归属同值。 -/
def locallyTransparent (truth : Claim C → Claim C) : Prop :=
  ∀ p u a, truth p u a ↔ p u a

def varies (p : Claim C) : Prop := ∃ u a b, p u a ∧ ¬p u b

/-- §2.4, pp. 38–39, (9)–(11). MacFarlane lets (9) and (10) vary together. Returning the
original truth conditions supplies a witness at the level of the model. Section 4.8 explains
how a monadic truth predicate can have that effect. -/
theorem transparency_permits_variation (likes : C → Prop) {y n : C}
    (yes : likes y) (no : ¬likes n) :
    ∃ truth : Claim C → Claim C, locallyTransparent truth ∧
      varies (truth (assessed likes)) :=
  ⟨id, fun _ _ _ => Iff.rfl, y, y, n, yes, no⟩

/-- §3.4, pp. 68–70。这里固定解释，只取一个前提。书中谈逻辑有效性时还要遍历解释。 -/
def absolute (p q : Claim C) := ∀ u a, p u a → q u a
def diagonal (p q : Claim C) := ∀ u, p u u → q u u

/-- §3.4, p. 69. In the definition of absolute consequence, take the assessment context to be
the context of use. The proof treats one premise at a time and fixes the interpretation. -/
theorem absolute_to_diagonal {p q : Claim C} (h : absolute p q) :
    diagonal p q := fun u => h u u

/-- §3.4, p. 70, (33)–(35). The antecedent of (33) uses the speaker's taste and the consequent
the assessor's. These two contexts witness failure of absolute preservation within the given
interpretation. -/
theorem tasty_to_me (likes : C → Prop) {y n : C}
    (yes : likes y) (no : ¬likes n) :
    diagonal (personal likes) (assessed likes) ∧
    ¬absolute (personal likes) (assessed likes) :=
  ⟨fun _ h => h, fun h => no (h y n yes)⟩

/-- §4.7, p. 90。兼容的求值情形决定真值。单独增加一个形参不足以产生依赖。 -/
def post (compatible : C → C → W → Prop) (content : W → Prop) : Claim C :=
  fun u a => ∀ w, compatible u a w → content w

/-- §4.7, p. 90, (18)–(21). In (21) both the world and aesthetic standard are taken from the
context of use. Reassessing the same use leaves the compatible circumstances in (18)
unchanged. -/
theorem unused_assessor (range : C → W → Prop) (p : W → Prop) :
    ¬varies (post (fun u _ => range u) p) := by
  rintro ⟨_, _, _, h, k⟩
  exact k h

/-- §5.4, p. 108。只记撤回规则给出的触发条件，规范的根据是原书前提。 -/
def triggersRetraction (p : Claim C) (u a : C) (standing : Prop) :=
  standing ∧ ¬p u a

/-- §5.4, pp. 108–109. This version of Joey's case uses the elementary definition of a
trigger. It supplies the comparison needed for the display, report and verdict in §1.3. The
condition concerns an obligation to withdraw the standing assertion. -/
theorem assertion_and_retraction (likes : C → Prop) {early late : C}
    (yes : likes early) (no : ¬likes late) :
    personal likes early early ∧ assessed likes early early ∧
    triggersRetraction (assessed likes) early late True ∧
    ¬triggersRetraction (personal likes) early late True := by
  have joint := (tasty_to_me likes yes no).1 early yes
  exact ⟨yes, joint, ⟨trivial, no⟩, fun h => h.2 yes⟩

/-- §§6.4–6, pp. 126, 129–130, 132–133. From Yum's perspective her belief is accurate and
Yuk's is inaccurate. The pattern reverses from his perspective. This proves failure of
simultaneous accuracy at one point, leaving open the full account of preclusion discussed on
p. 126. -/
theorem divergent_accuracy (likes : C → Prop) {y n : C}
    (yes : likes y) (no : ¬likes n) :
    (∀ a, ¬(assessed likes y a ∧ ¬assessed likes n a)) ∧
    (assessed likes y y ∧ ¬assessed likes n n) :=
  ⟨fun _ h => h.2 h.1, yes, no⟩

def indexedSentence {T G X : Type} (world : C → W) (time : C → T) (taste : C → G)
    (sentence : W → T → G → (Nat → X) → Prop) : Claim C :=
  fun useAt assessAt => ∀ assign, sentence (world useAt) (time useAt) (taste assessAt) assign

/-- §§7.2.1–3, pp. 149–152, Postsemantics. At an index the extension of the name is fixed and
membership gives the value of the atomic formula. The postsemantic clause quantifies over
assignments. A constant assignment to the named object witnesses that the range of assignments
is inhabited. -/
theorem licorice_at_the_selected_index :
    ∀ (C W T G X : Type) (world : C → W) (time : C → T) (taste : C → G) (tasty : W → T → G → X →
      Prop) (licorice : X) (u a : C), ((indexedSentence world time taste (fun (w : W) (t : T) (g :
      G) (_assign : Nat → X) => (tasty w t g licorice)) u a) ↔ (tasty ((world u)) ((time u))
      ((taste a)) licorice)) := by
  intro C W T G X world time taste tasty licorice u a
  exact ⟨fun h => h (fun _ => licorice),fun h _ => h⟩

/-- §§8.3、8.5，pp. 188–195。可能情形可含时间。固定主体及使用语境，
将相信、命题真值和能排除哪些可能情形作为参数。 -/
def knows (p : W → Prop) (actual : W) (belief : Prop)
    (rulesOut relevant : W → Prop) :=
  p actual ∧ belief ∧ ∀ w, relevant w → ¬p w → rulesOut w

/-- §8.3, pp. 188–189, cf. §12.2, p. 314. Keep the proposition's truth conditions, belief and
exclusion powers fixed. The inference uses inclusion in the direction illustrated by John's
birthplace on p. 314. -/
theorem stricter_standard {p : W → Prop} {w : W} {b : Prop}
    {ruled low high : W → Prop} (sub : ∀ x, low x → high x)
    (h : knows p w b ruled high) : p w ∧ knows p w b ruled low :=
  ⟨h.1, h.1, h.2.1, fun x hx => h.2.2 x (sub x hx)⟩

/-- §8.3, pp. 188–189, cf. §8.4.1, p. 191. The counterexample must have been irrelevant under
the original standard. No inclusion relation between the two ranges as wholes is needed. -/
theorem new_alternative {p : W → Prop} {w : W} {b : Prop}
    {ruled low high : W → Prop} (h : knows p w b ruled low)
    (fresh : ∃ x, high x ∧ ¬p x ∧ ¬ruled x) :
    p w ∧ ¬knows p w b ruled high := by
  obtain ⟨x, hx, np, nr⟩ := fresh
  exact ⟨h.1, fun k => nr (k.2.2 x hx np)⟩

/-- §9.8.1，p. 226。在评估时已收窄的历史集合中重评原断言。
若评估语境没有严格收窄原集合，原书保留使用语境的历史集合。 -/
def narrows (base later : W → Prop) :=
  (∀ w, later w → base w) ∧ ∃ w, base w ∧ ¬later w

def horizons (base later : W → Prop) (w : W) :=
  (narrows base later ∧ later w) ∨ (¬narrows base later ∧ base w)

/-- §9.8.1, pp. 226–227, fig. 9.2. The first clause on p. 226 applies. To describe the
original forecast as unsettled one also needs a supporting history. Nonemptiness of the later
set supplies one. -/
theorem future_settled {base later p : W → Prop} (n : narrows base later)
    (settles : ∀ w, later w → p w) (other : ∃ w, base w ∧ ¬p w) :
    (∀ w, horizons base later w → p w) ∧ ¬ (∀ w, base w → p w) := by
  obtain ⟨w, hw, hp⟩ := other
  constructor
  · intro v casesV
    exact casesV.elim (fun h => settles v h.2) (fun h => (h.1 n).elim)
  · exact fun h => hp (h w hw)

/-- §10.5.2、§10.5.5，pp. 264、267–270。固定不含内嵌模态的命题。 -/
def might (information p : W → Prop) := ∃ w, information w ∧ p w
def update (information condition : W → Prop) := fun w => information w ∧ condition w

/-- §§10.4.3, 10.5.2, pp. 258–260, 264, (27)–(28). The information concerns the keys' location
at the relevant time. As a factual condition this location stays fixed within each world while
the range of worlds changes. -/
theorem eliminate_possibility {i p : W → Prop} (h : might i p) :
    might i p ∧ ¬might (update i (fun w => ¬p w)) p := by
  refine ⟨h, ?_⟩
  rintro ⟨_, h', hp⟩
  exact h'.2 hp

namespace Applications
structure Deliberation (A : Type) where
  choice : A → Prop
  ranks : A → A → Prop
  needs : A → A → Prop
variable {A : Type}
/-- §11.4, pp. 289–291. With the agent, world, time and information fixed, rank choices.
A requirement concerns what the agent cannot then do without also doing something else. -/
def topChoice (d : Deliberation A) (x : A) :=
  d.choice x ∧ ∀ y, d.choice y → d.ranks y x → d.ranks x y
def duty (d : Deliberation A) (a : A) :=
  ∀ x, topChoice d x → d.needs x a
def outranksOthers (d : Deliberation A) (x : A) :=
  d.choice x ∧ ∀ y, d.choice y → d.ranks x y ∧ (d.ranks y x → y = x)
end Applications
open Applications

/-- §§11.4, 11.7, pp. 289–291, 304, Optimal, Deliberative Ought. The ranking can be partial.
The special hypothesis comes from the case on p. 304 in which saving all ten becomes available
and outranks the other options. Required acts need not themselves be available choices. -/
theorem requirements_of_the_best_available_action :
    ∀ (A : Type) (d : (Deliberation A)) (x : A), (outranksOthers d x) → (topChoice d x) ∧ (∀ (z :
      A), (topChoice d z) → z = x) ∧ (∀ (y : A), (duty d y) ↔ (Deliberation.needs d x y)) := by
  intro A d x first
  have best : topChoice d x := ⟨first.1,fun y hy _ => (first.2 y hy).1⟩
  have unique : ∀ z, topChoice d z → z = x := by
    intro z hz
    have pair := first.2 z hz.1
    exact pair.2 (hz.2 x first.1 pair.1)
  refine ⟨best,unique,fun y => ⟨fun h => h x best,?_⟩⟩
  intro need z hz
  exact (unique z hz).symm ▸ need

/-- §11.5.1, pp. 291–293, (8)–(9) and the gloss on (9). On p. 292 the negations in (9) stand
outside the two oughts. On p. 293 MacFarlane speaks of an obligation to block neither. The
inference from that obligation uses the availability of an optimal choice and incompatibility
of what the choices require. -/
theorem blocking_neither_and_the_two_negations :
    ∀ (A : Type) (d : (Deliberation A)) (blockA blockB neither : A), (∃ (x : A), (topChoice d x))
      → (∀ (x : A), (Deliberation.needs d x neither) → ¬(Deliberation.needs d x blockA) ∧
      ¬(Deliberation.needs d x blockB)) → (duty d neither) → ¬duty d blockA ∧ ¬duty d blockB := by
  intro A d a b neither best incompatible bothOpen
  obtain ⟨x,hx⟩ := best
  have h := incompatible x (bothOpen x hx)
  exact ⟨fun ha => h.1 (ha x hx),fun hb => h.2 (hb x hx)⟩

/-- §§8.3, 12.2, pp. 188–189, 312–314, CURRENT_STANDARD. The points include the times in the
two records. The low and high standards are nested as in the proposal on p. 314. When testing
Stan’s record at High, we keep the proposition, belief and powers of exclusion at the recorded
time fixed. -/
theorem john_and_stan_under_the_current_standard :
    ∀ (W : Type) (snow ten johnExcludes stanExcludes low high : W → Prop) (johnTime stanTime : W)
      (johnBelieves stanBelieves : Prop), (∀ (v : W), (low v) → (high v)) → (knows snow johnTime
      johnBelieves johnExcludes high) → (knows ten stanTime stanBelieves stanExcludes low) →
      (knows snow johnTime johnBelieves johnExcludes low) ∧ (knows ten stanTime stanBelieves
      stanExcludes low) ∧ ((knows ten stanTime stanBelieves stanExcludes high) ↔ (∀ (v : W), (high
      v) → ¬low v → ¬ten v → (stanExcludes v))) := by
  intro W snow ten john stan low high jt st jb sb levels j k
  refine ⟨(stricter_standard levels j).2,k,fun h v hv _ no => h.2.2 v hv no,?_⟩
  intro extra
  refine ⟨k.1,k.2.1,?_⟩
  intro v hv no
  by_cases old : low v
  · exact k.2.2 v old no
  · exact extra v hv old no

def roundSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + roundSum xs
def runningTotal (start : Nat) : List Nat → Nat
  | [] => start
  | x :: xs => runningTotal (start + x) xs

/-- §12.2, pp. 313–314, Score per round, Running total. Apply the result after any round to
the list of scores so far. The game asks whether someone has reached a hundred points. The
calculation concerns that use of the scores. -/
theorem running_total_and_score_per_round :
    ∀ (rounds : (List Nat)) (start : Nat), (runningTotal start rounds) = start + (roundSum rounds)
      ∧ (100 ≤ (runningTotal start rounds) ↔ 100 ≤ start + (roundSum rounds)) := by
  intro rounds start
  have same : runningTotal start rounds = start + roundSum rounds := by
    induction rounds generalizing start with
    | nil => rfl
    | cons x xs ih =>
      exact (ih (start + x)).trans (Nat.add_assoc start x (roundSum xs))
  exact ⟨same,fun h => same ▸ h,fun h => same.symm ▸ h⟩

end PhilosophyLean.Assessment


namespace PhilosophyLean.Assessment

variable {C : Type}

/-- §1.1，pp. 2–4。TP 只管有第一手味觉知识的场合。为与 tracksAssertion
比较，另设一次使用当下的真值与肯定、否定的资格相配。 -/
def firstHandTP (known likes : C → Prop) (p : Claim C) :=
  ∀ u, known u → ((p u u ↔ likes u) ∧ (¬p u u ↔ ¬likes u))

/-- §1.1, pp. 2–4, TP, (1)–(3). Even siblings brought up alike may differ about the same food.
MacFarlane concludes that objective tastiness would make TP very unreliable. The proof treats
TP as matching warranted judgments to truth at use and derives failure of an exact match from
one pair. -/
theorem matched_tasters {K : Type} (kind : C → K) (known likes : C → Prop)
    {u v : C} (same : kind u = kind v) (ku : known u) (kv : known v)
    (yes : likes u) (no : ¬likes v) :
    ¬∃ standard : K → Prop, firstHandTP known likes (fun x _ => standard (kind x)) := by
  rintro ⟨standard, tp⟩
  have h : standard (kind u) := (tp u ku).1.mpr yes
  rw [same] at h
  exact ((tp v kv).2.mpr no) h

/-- §§1.2–1.2.1，pp. 7–13。以全体成员都喜欢表示群体版本，依 p. 12
末段的肯定全称读例 (8)。个人版允许双方相反判断同时为真。群体版会让
甲的肯定被乙的反应推翻，即使甲自己仍喜欢且有第一手知识。 -/
def collectively (group likes : C → Prop) : Claim C :=
  fun _ _ => ∀ x, group x → likes x

/-- §§1.2–1.2.1, pp. 9, 12, (8)–(9). B can dispute what A said in (8). Reading A as claiming
that everyone likes licorice lets B refute the claim simply by saying that he does not like
it. The affirmative reading follows (8) and the end of p. 12 despite the intervening “does
not.” -/
theorem individual_or_group (known likes group : C → Prop) {u v : C}
    (ku : known u) (gv : group v) (yes : likes u) (no : ¬likes v) :
    firstHandTP known likes (personal likes) ∧
    (∀ a, personal likes u a ∧ ¬personal likes v a) ∧
    (∀ a, ¬collectively group likes u a) ∧
    ¬firstHandTP known likes (collectively group likes) := by
  have bad : ∀ a, ¬collectively group likes u a := fun _ h => no (h v gv)
  exact ⟨fun _ _ => ⟨Iff.rfl, Iff.rfl⟩, fun _ => ⟨yes, no⟩, bad,
    fun tp => bad u ((tp u ku).1.mpr yes)⟩

/-- §1.2.1，p. 13，例 (14)–(15c)。两人均喜欢葡萄干。用 Bool 指两人，
附证 Recheck.Assess.Raisins.bothObservers 用此定义举例。每人都认定自己喜欢，对方喜不喜欢均开放。 -/
def eachBelieves (p : (Bool → Prop) → Prop) :=
  ∀ who : Bool, ∀ view : Bool → Prop, view who → p view

/-- §1.2.1, p. 13, (14)–(15c). MacFarlane takes (15) to sound true. Sam and Sal both like
raisins but neither thinks the other does. The proof uses the acceptance implicit in their
agreement and just one inference from the conjunctive reading. -/
theorem agreement_on_raisins :
    ∀ (P : Type) (sam sal : P → Prop) (tasty toSam toSal toBoth : P), (sam tasty) → (sal tasty) →
      ¬sam toSal → ¬sal toSam → ((sam toBoth) → (sam toSal)) → ¬(tasty = toSal ∨ tasty = toSam ∨
      tasty = toBoth) := by
  intro P sam sal tasty toSam toSal toBoth s t notSal notSam part h
  rcases h with e | e | e
  · exact notSal (e ▸ s)
  · exact notSam (e ▸ t)
  · exact notSal (part (e ▸ s))

/-- §§1.1, 1.2.2, pp. 6–7, 14. On the first day Sam confidently chooses among four apples even
though he anticipates a change in his taste. Settled prediction here requires the same choice
throughout the possibilities he considers. A change of favorite is one way the anticipated
difference might matter. -/
theorem sam_at_the_apple_course :
    ∀ (A T : Type) (best : T → A) (openToSam : T → Prop) (now : T), (∃ (later : T), (openToSam
      later) ∧ (best later) ≠ (best now)) → ¬(∃ (apple : A), apple = (best now) ∧ (∀ (later : T),
      (openToSam later) → apple = (best later))) := by
  intro A T best possible now later answer
  obtain ⟨t, live, change⟩ := later
  obtain ⟨a, today, settled⟩ := answer
  exact change ((settled t live).symm.trans today)

/-- §§1.3–1.3.2，第 15–19 页，例 17–23。固定一种食物。直接表示喜恶是一个独立动作，
没有传入待断言的真值条件。另列陈述、提问、命令、祈愿的内容载体。
非陈述句只保留基础内容，未给出问句答案集或指令的履行条件。 -/
inductive TasteAct (C : Type) where
  | display : Bool → TasteAct C
  | state : Claim C → TasteAct C
  | ask : Claim C → TasteAct C
  | command : Claim C → TasteAct C
  | wish : Claim C → TasteAct C

def asserted : TasteAct C → Option (Claim C)
  | .state p => some p
  | _ => none

/-- 取诚实的表态和准确的断言。表态看发言人的喜恶，断言看内容从给定处评是否为真。
问句、命令和祈愿不属于这两类。 -/
def passes (likes : C → Prop) (u a : C) : TasteAct C → Prop
  | .display true => likes u
  | .display false => ¬likes u
  | .state p => p u a
  | _ => False

/-- §§1.3.1、1.4，pp. 16–17、23。只追踪仍有效的断言的撤回。
说话人原来喜欢某一风味，现在不再喜欢。若肯定可口用评估处的口味，
说当时喜欢用原来的口味，只有肯定可口那句话触发这项撤回。 -/
def retractAct (act : TasteAct C) (u a : C) :=
  ∃ p, asserted act = some p ∧ triggersRetraction p u a True

/-- §§1.3–1.3.2, 1.4, pp. 15–19, 23, (17)–(23). A satisfied smack of the lips expresses
pleasure. An assertion about the speaker's pleasure can stay accurate after her tastes change.
The model applies the rule for standing assertions to that report and to an assertion that the
food was tasty. -/
theorem display_report_verdict (likes : C → Prop) {u a : C}
    (yes : likes u) (no : ¬likes a) :
    passes likes u u (.display true) ∧ passes likes u u (.state (personal likes)) ∧
    passes likes u u (.state (assessed likes)) ∧
    asserted (TasteAct.display (C := C) true) = none ∧
    ¬retractAct (.display true) u a ∧ ¬retractAct (.state (personal likes)) u a ∧
    retractAct (.state (assessed likes)) u a := by
  obtain ⟨hp, hq, ret, stay⟩ := assertion_and_retraction likes yes no
  refine ⟨yes, hp, hq, rfl, ?_, ?_, assessed likes, rfl, ret⟩
  · rintro ⟨_, h, _⟩
    cases h
  · rintro ⟨p, h, r⟩
    cases Option.some.inj h
    exact stay r

/-- §1.3.2, pp. 19–20, (24)–(26). MacFarlane takes “that” in “Sally believes that too” in (26)
to refer to the proposition denoted by the that-clause in the first premise. The proof takes
the anaphoric target to be single-valued and identifies the two contents it selects. -/
theorem anaphora_witness {P : Type} (sam sally : P → Prop)
    (target : Option P) (one : ∃ p, target = some p ∧ sam p)
    (two : ∃ q, target = some q ∧ sally q) :
    ∃ p, sam p ∧ sally p := by
  obtain ⟨p, hp, hs⟩ := one
  obtain ⟨q, hq, hl⟩ := two
  cases Option.some.inj (hp.symm.trans hq)
  exact ⟨p, hs, hl⟩

/-- §1.3.2, p. 20, (27)–(30). The occurrences are those of a predication of tastiness. In (27)
the whole conditional can be asserted while the antecedent is only predicated. The
disjunction, modal and quantified examples give further occurrences of this sort. -/
theorem predication_in_embedded_occurrences :
    ∀ (O : Type) (predicates asserted : O → Prop) (embedded : O → Prop), (∀ (o : O), (embedded o)
      → (predicates o) ∧ ¬asserted o) → (∀ (o : O), (asserted o) → (predicates o)) → (∃ (o : O),
      (embedded o)) → (∀ (o : O), (asserted o) → (predicates o)) ∧ ¬(∀ (o : O), (predicates o) →
      (asserted o)) := by
  intro O pred said inside scope uses occurrence
  obtain ⟨o, h⟩ := occurrence
  have atO := scope o h
  exact ⟨uses, fun all => atO.2 (all o atO.1)⟩

/-- §1.3.2, pp. 20–21, (27), (31). Geach’s solution appeals to common content. The inference
from the conditional and the standalone assertion to “he will eat it” uses their shared truth
conditions. Ordinary detachment is a premise here. -/
theorem content_in_geachs_inference :
    ∀ (P I : Type) (holds : P → I → Prop) (conditional : P → P → P) (inside alone eats : P), (∀ (i
      : I), (holds ((conditional inside eats)) i) → (holds inside i) → (holds eats i)) → (∀ (i :
      I), (holds alone i) ↔ (holds inside i)) → (∀ (i : I), (holds ((conditional inside eats)) i)
      → (holds alone i) → (holds eats i)) := by
  intro P I holds cond inside alone eats mp same i h yes
  exact mp i h ((same i).mp yes)

/-- §1.3.2, pp. 20–21, (31). This isolates the direction in which a change of meaning could
spoil the inference. MacFarlane presents (31) as valid. Its labels put assertoric force on the
second occurrence despite “the first” in the following sentence. -/
theorem equivocation_at_the_antecedent :
    ∀ (P I : Type) (holds : P → I → Prop) (conditional : P → P → P) (inside alone eats : P) (i :
      I), (∀ (j : I), (holds ((conditional inside eats)) j) → (holds inside j) → (holds eats j)) →
      (holds ((conditional inside eats)) i) → (holds alone i) → ¬holds eats i → (holds alone i) ∧
      ¬holds inside i ∧ alone ≠ inside := by
  intro P I holds cond inside alone eats i mp h yes no
  have denied : ¬holds inside i := fun p => no (mp i h p)
  refine ⟨yes, denied, ?_⟩
  exact fun same => denied (same ▸ yes)


/-- §2.1，p. 30，式 (1) 与注 2–3。按注 3 的框架读法，“相对”
量化到某一可及点，“绝对”量化到全部可及点。仅检验 Hales 所用的
前提，没有把全局相对主义自身放进量化域。 -/
def halesStep (R : C → C → Prop) :=
  ∀ (p : C → Prop) x, (∃ y, R x y ∧ ∀ z, R y z → p z) → ∀ z, R x z → p z

/-- §2.1, p. 30, (1), nn. 2–3. Note 3 reads relative and absolute truth in terms of some and
all accessible frameworks. Note 3 mentions transitivity. For (1) on an arbitrary frame,
quantifying over all extensions yields the Euclidean condition. Necessity follows by taking
the frameworks accessible from y as the extension. -/
theorem hales_frame_criterion (R : C → C → Prop) :
    halesStep R ↔ ∀ x y z, R x y → R x z → R y z := by
  constructor
  · intro h x y z xy xz
    exact h (R y) x ⟨y, xy, fun _ h' => h'⟩ z xz
  · rintro h p x ⟨y, xy, all⟩ z xz
    exact all z (h x y z xy xz)

/-- §2.1, p. 30, (1), nn. 2–3. Bennigson’s asymmetry, as reported by MacFarlane, defeats (1)
provided the relativist’s own framework is accessible to it. The proof makes that additional
reflexive link explicit. -/
theorem accessibility_from_the_relativists_framework :
    ∀ (F : Type) (R : F → F → Prop) (relativist absolutist : F), (R relativist relativist) → (R
      relativist absolutist) → ¬R absolutist relativist → ¬halesStep R := by
  intro F R r a rr ra nr h
  exact nr ((hales_frame_criterion R).mp h r a r ra rr)

/-- §8.6，第 196–197 页例 15、17，§10.4.3，第 258–260 页。
将原处自评的结果写进报告里，后来重评这份报告时仍取原先的标准。 -/
def fixedReport (p : Claim C) : Claim C := fun u _ => p u u

/-- §2.1.2, p. 32, (2)–(3). Burnyeat appeals to a limit on the complexity of propositions one
can understand. MacFarlane puts question and possible answers at the same level of complexity.
The proof uses only the direction from intelligible question to intelligible reply. -/
theorem burnyeat_on_the_next_reply :
    ∀ (asked intelligibleQuestion intelligibleReply mustReply : Nat → Prop), (∀ (k : Nat),
      (mustReply (k + 1)) → (asked k) ∧ (intelligibleQuestion k)) → (∀ (k : Nat),
      (intelligibleQuestion k) → (intelligibleReply (k + 1))) → (∀ (k : Nat), ¬(intelligibleReply
      (k + 1)) → ¬intelligibleQuestion k ∧ ¬(mustReply (k + 1))) := by
  intro asked question answer owes requires sameLevel k tooComplex
  have stop : ¬question k := fun q => tooComplex (sameLevel k q)
  exact ⟨stop, fun due => stop (requires k due).2⟩

/-- §2.5, p. 40, cf. §2.1.3, p. 34. The premise is the requirement quoted from Meiland and
Krausz on p. 40. In answering Putnam on p. 34, MacFarlane also considers the further claim
that it can be false for X that p is true for X. -/
theorem error_for_the_believer :
    ∀ (A P W : Type) (possible : W → Prop) (believes trueFor : A → P → W → Prop), (∃ (a : A) (p :
      P) (w : W), (possible w) ∧ (believes a p w) ∧ ¬trueFor a p w) → ¬(∀ (a : A) (p : P) (w : W),
      (possible w) → ((trueFor a p w) ↔ (believes a p w))) := by
  intro A P W possible believes rel h rule
  obtain ⟨a,p,w,ok,belief,wrong⟩ := h
  exact wrong ((rule a p w ok).mpr belief)

/-- §2.4, pp. 37–38, (4)–(8). The move from (5) and (6) to “Snow is white” uses (8).
Quantification over the contents Billy asserted lets the same reasoning apply to each of them. -/
theorem billy_endorsement {truth : Claim C → Claim C} (t : locallyTransparent truth)
    (said : Claim C → Prop) (u a : C) :
    (∀ p, said p → truth p u a) ↔ (∀ p, said p → p u a) :=
  ⟨fun h p hp => (t p u a).mp (h p hp), fun h p hp => (t p u a).mpr (h p hp)⟩

/-- §2.4, p. 39, (11). Fox quantifies over x in “True for x” while leaving the right side of
(11) fixed. Here that side takes its value at the context of use. Every assessment must then
deliver that same value. -/
theorem fox_uniformity {p : Claim C} (h : ∀ u a, p u a ↔ p u u) : ¬varies p := by
  rintro ⟨u, a, b, ha, hb⟩
  exact hb ((h u b).mpr ((h u a).mp ha))

end PhilosophyLean.Assessment

namespace PhilosophyLean.Assessment

/- 第 3 章，pp. 44–46，(1)–(7′)。用整数上的二元谓词、否定和全称量词
作片段。把谓词的两个变元位置都留下，量词能遮蔽同名变量。
一个变量在语法树上出现与它在根部自由出现须分开。 -/
inductive ScopeTree where
  | rel (relation : Int → Int → Prop) (left right : Nat)
  | neg (body : ScopeTree)
  | all (x : Nat) (body : ScopeTree)

def exposed (z : Nat) : ScopeTree → Prop
  | .rel _ x y => z = x ∨ z = y
  | .neg φ => exposed z φ
  | .all x φ => z ≠ x ∧ exposed z φ

abbrev Assignment := Nat → Int

def assignAt (a : Assignment) (x : Nat) (v : Int) : Assignment :=
  fun z => if z = x then v else a z

def holdsOn : ScopeTree → Assignment → Prop
  | .rel r x y, a => r (a x) (a y)
  | .neg φ, a => ¬ holdsOn φ a
  | .all x φ, a => ∀ v, holdsOn φ (assignAt a x v)

/-- §3.1.1, p. 45, (2)–(5). Tarski's clause (4) lets only the value of x vary. Here all
variables range over integers, as in (2). Updating x with every integer includes its old
value. -/
theorem assignment_clause (x : Nat) (φ : ScopeTree) (a : Assignment) :
    holdsOn (.all x φ) a ↔
    ∀ b : Assignment, (∀ z, z ≠ x → b z = a z) → holdsOn φ b := by
  constructor
  · intro h b same
    have e : assignAt a x (b x) = b := by
      funext z
      by_cases hz : z = x
      · subst z
        simp [assignAt]
      · simp [assignAt, hz, same z hz]
    rw [← e]
    exact h (b x)
  · intro h v
    exact h _ (fun z hz => if_neg hz)

/-- §3.1.1, pp. 45–46, (4)–(7), n. 2. An induction through the clauses for negation and
quantification justifies the assignment independence of a sentence mentioned in note 2. Under
a quantifier the two assignments receive the same new value for the bound variable. -/
theorem only_free_positions (φ : ScopeTree) (a b : Assignment)
    (same : ∀ z, exposed z φ → a z = b z) :
    holdsOn φ a ↔ holdsOn φ b := by
  induction φ generalizing a b with
  | rel r x y =>
    change r (a x) (a y) ↔ r (b x) (b y)
    rw [same x (Or.inl rfl), same y (Or.inr rfl)]
  | neg φ ih => exact not_congr (ih a b same)
  | all x φ ih =>
    apply forall_congr'
    intro v
    apply ih
    intro z free
    by_cases e : z = x
    · simp [assignAt,e]
    · simp [assignAt,e,same z ⟨e,free⟩]

/-- §3.1.1, p. 46, (7), n. 2. A sentence has no free variables. The given assignment supplies
a witness for the existential version, and agreement on the empty set of free positions
transfers the value to any other assignment. -/
theorem sentence_assignments (φ : ScopeTree) (closed : ∀ z, ¬exposed z φ)
    (a : Assignment) :
    ((∀ b, holdsOn φ b) ↔ holdsOn φ a) ∧
    ((∃ b, holdsOn φ b) ↔ holdsOn φ a) := by
  have eq (b c : Assignment) := only_free_positions φ b c (fun z f => (closed z f).elim)
  exact ⟨⟨fun h => h a, fun h b => (eq a b).mp h⟩,
    ⟨fun ⟨b,h⟩ => (eq b a).mp h, fun h => ⟨a,h⟩⟩⟩

/-- §§3.1.1–2, pp. 47–48, (8). Clause (8) speaks of the context in which the utterance occurs.
The proof derives a weaker condition for assigning a uniform value in the case of multiple
contexts considered on p. 48. -/
theorem occurrence_value {C : Type} (occurs truthAt : C → Prop)
    (actual : ∃ c, occurs c) :
    (∃ value : Prop, ∀ c, occurs c → (value ↔ truthAt c)) ↔
    ∀ c d, occurs c → occurs d → (truthAt c ↔ truthAt d) := by
  constructor
  · rintro ⟨v,h⟩ c d hc hd
    exact (h c hc).symm.trans (h d hd)
  · obtain ⟨u,hu⟩ := actual
    exact fun h => ⟨truthAt u, fun d hd => h u d hu hd⟩

/-- §3.1.2, pp. 47–49, on (8). The metaphysical assumptions on p. 48 challenge the definite
description in (8). Agreement of the verdicts is a separate condition, obtained here by
applying the preceding result. -/
theorem one_event_in_several_worlds :
    ∀ (C W : Type) (world : C → W) (occurs sentenceTrue : C → Prop) (c d : C), (occurs c) →
      (occurs d) → (world c) ≠ (world d) → ¬(∃ (u : C), ∀ (v : C), (occurs v) → v = u) ∧ ((∃ (p :
      Prop), ∀ (v : C), (occurs v) → (p ↔ (sentenceTrue v))) ↔ (∀ (u v : C), (occurs u) → (occurs
      v) → ((sentenceTrue u) ↔ (sentenceTrue v)))) := by
  intro C W world occurs truth c d hc hd diff
  refine ⟨?_, occurrence_value occurs truth ⟨c,hc⟩⟩
  rintro ⟨u,h⟩
  exact diff (congrArg world ((h c hc).trans (h d hd).symm))

/-- §3.1.3, pp. 50–52. Socrates sits at two and stands at three. MacFarlane uses the
deliberately implausible policy of consulting his posture at reassessment to distinguish two
ways of evaluating the same temporal proposition. -/
theorem sitting_criterion {T : Type} (sits : T → Prop) :
    (∀ u, personal sits u u ↔ assessed sits u u) ∧
    ¬varies (personal sits) ∧
    (varies (assessed sits) ↔ ∃ t s, sits t ∧ ¬sits s) := by
  refine ⟨fun _ => Iff.rfl, fox_uniformity (fun _ _ => Iff.rfl), ?_⟩
  exact ⟨fun ⟨_,t,s,h,n⟩ => ⟨t,s,h,n⟩, fun ⟨t,s,h,n⟩ => ⟨t,t,s,h,n⟩⟩

/-- §3.2.2, pp. 55–57, (15)–(17). Clause (15) leaves the entire evaluation fixed. Clause (16)
shifts even the context supplying the reference of “yesterday.” In (17) only the time
coordinate of the index moves. The two examples need no choice of a starting date. -/
theorem monday_and_march_sixteenth :
    ∀ (T : Type) (noLater : T → T → Prop) (monday available : T → Prop) (yesterday : T → T) (m
      march15 march16 : T), (monday m) → (∃ (d : T), (noLater d m) ∧ ¬monday d) → (yesterday
      march16) = march15 → (∃ (d : T), (noLater d march16) ∧ (available d) ∧ (yesterday d) ≠
      march15) → (∀ (d : T), (noLater d m) → (monday m)) ∧ ¬(∀ (d : T), (noLater d m) → (monday
      d)) ∧ (∀ (d : T), (noLater d march16) → (yesterday march16) = march15) ∧ ¬(∀ (d : T),
      (noLater d march16) → (available d) → (yesterday d) = march15) := by
  intro T le mon available yesterday m fifteen sixteen today notAll onDate earlier
  obtain ⟨d, before, different⟩ := notAll
  obtain ⟨e, beforeMarch, usable, another⟩ := earlier
  exact ⟨fun _ _ => today, fun h => different (h d before), fun _ _ => onDate, fun h => another (h e beforeMarch usable)⟩

/-- §3.2.2, pp. 56–57, (16)–(17). The second objection to (16) does not turn on the behavior
of an indexical. Even all the eligible contexts together miss the times before this speaker
was born. Clause (17) quantifies over times instead. -/
theorem times_before_the_speaker_was_born :
    ∀ (C T : Type) (time : C → T) (noLater : T → T → Prop) (sameSpeakerAndWorld : C → Prop) (alive
      : T → Prop) (u : C), (∀ (c : C), (sameSpeakerAndWorld c) → (alive ((time c)))) → (∃ (t : T),
      (noLater t ((time u))) ∧ ¬alive t) → (∃ (t : T), (noLater t ((time u))) ∧ ¬(∃ (c : C),
      (sameSpeakerAndWorld c) ∧ (time c) = t)) := by
  intro C T time le same alive u existsAt before
  obtain ⟨t, early, absent⟩ := before
  refine ⟨t,early,?_⟩
  rintro ⟨c, matchesSpeaker, eq⟩
  exact absent (eq ▸ existsAt c matchesSpeaker)

/-- §3.2.2, pp. 58–59, fig. 3.2, (18). In (18) use supplies the time while worlds and
assignments are quantified over. The closed-sentence lemma removes the assignment quantifier
separately at each world. No agreement across worlds is assumed. -/
theorem overlapping_worlds {W : Type} (overlap : W → Prop)
    (body : W → ScopeTree) (closed : ∀ w z, ¬exposed z (body w)) (a : Assignment) :
    (∀ w, overlap w → ∀ b, holdsOn (body w) b) ↔
      ∀ w, overlap w → holdsOn (body w) a :=
  ⟨fun h w hw => h w hw a, fun h w hw =>
    (sentence_assignments (body w) (closed w) a).1.mpr (h w hw)⟩

end PhilosophyLean.Assessment

namespace PhilosophyLean.Assessment

/-- §3.2.3, p. 63, (21)–(22). For a fixed world, “now” shifts the index to the time of use.
MacFarlane's invented “noy” shifts it to the time of assessment. The difference enters the
recursive semantic clauses themselves. -/
theorem now_noy_hunger {T : Type} (hungry : T → Prop) (t₁ t₂ : T)
    (before : hungry t₁) (after : ¬ hungry t₂) :
    (∀ a, personal hungry t₁ a) ∧
      assessed hungry t₁ t₁ ∧ ¬assessed hungry t₁ t₂ ∧ varies (assessed hungry) :=
  ⟨fun _ => before, before, after,
    (sitting_criterion hungry).2.2.mpr ⟨t₁,t₂,before,after⟩⟩

/-- §3.2.3, pp. 63–64, (23), n. 27. In (23) the assessment context supplies only the range of
worlds. The usage context still supplies the time. Range inclusion is a condition here, as in
a comparison along one continuing history. -/
theorem overlapping_worlds_at_the_assessment :
    ∀ (C W : Type) (overlap : C → W → Prop) (content : C → W → Prop) (u a b : C), (∀ (w : W),
      (overlap b w) → (overlap a w)) → (post (fun (_v c : C) => (overlap c)) ((content u)) u a) →
      (post (fun (_v c : C) => (overlap c)) ((content u)) u b) := by
  intro C W overlap content u a b inclusion h w hw
  exact h w (inclusion w hw)

/-- §3.2.3, p. 63, (23), n. 27. In (23) the assessment determines which worlds overlap. The
time comes from the use. The proof works for any selection of worlds while the formula within
each world depends only on the use and that world. -/
theorem assessed_sentence {C W : Type} (r : C → C → W → Prop)
    (body : C → W → ScopeTree) (closed : ∀ u w z, ¬exposed z (body u w))
    (u a : C) (f : Assignment) :
    (∀ w, r u a w → ∀ g, holdsOn (body u w) g) ↔
      post r (fun w => holdsOn (body u w) f) u a :=
  overlapping_worlds (r u a) (body u) (closed u) f

/-- §3.2.3, pp. 63–64, (23), n. 27, cf. §9.8.1, p. 226. A change in the range of worlds alone
can affect the verdict. At the first assessment one world supports the sentence and another
does not. The proof records the failure of universal truth there. -/
theorem overlap_and_a_new_verdict :
    ∀ (C W : Type) (overlap : C → W → Prop) (content : C → W → Prop) (u a b : C), (∀ (w : W),
      (overlap b w) → (overlap a w)) → (∃ (w : W), (overlap b w)) → (∀ (w : W), (overlap b w) →
      (content u w)) → (∃ (w : W), (overlap a w) ∧ ¬content u w) → (∃ (w : W), (overlap a w) ∧
      (content u w)) ∧ ¬(post (fun (_v c : C) => (overlap c)) ((content u)) u a) ∧ (post (fun (_v
      c : C) => (overlap c)) ((content u)) u b) := by
  intro C W overlap content u a b sub existsLater settles alternative
  obtain ⟨w, hw⟩ := existsLater
  obtain ⟨v, hv, no⟩ := alternative
  exact ⟨⟨w, sub w hw, settles w hw⟩, fun h => no (h v hv), settles⟩

/-- §3.2.3, p. 64, n. 29. The date is in the sentence. Its interpretation selects the world of
use and refers to that date independently of when it is used. The dependence comes from the
stated clause, as required by note 29. -/
theorem the_market_on_october_twenty_second :
    ∀ (C W : Type) (world : C → W) (plungedOnThatDate : W → Prop) (claim : (Claim C)) (u v : C),
      (∀ (c a : C), (claim c a) ↔ (plungedOnThatDate ((world c)))) → (plungedOnThatDate ((world
      u))) → ¬(plungedOnThatDate ((world v))) → (∀ (a b : C), (claim u a) ∧ ¬claim v b) ∧ (∀ (c d
      a b : C), (world c) = (world d) → ((claim c a) ↔ (claim d b))) := by
  intro C W world plunged claim u v clause yes no
  constructor
  · exact fun a b => ⟨(clause u a).mpr yes, fun h => no ((clause v b).mp h)⟩
  · intro c d a b same
    exact (clause c a).trans ((iff_of_eq (congrArg plunged same)).trans (clause d b).symm)

end PhilosophyLean.Assessment

namespace PhilosophyLean.Assessment.Consequence
variable {C M S P A : Type}

/- §3.3，第 65–66 页。三个时间坐标 u、a、i 分别为使用、评估和索引。
在无嵌入的简单时态模型中以 i = u 取句真。 -/
def stillSeated (sits : A → C → Prop) (u _a i : C) : Prop :=
  ∀ x, sits x u → sits x i

/-- §3.3, pp. 65–66, (27)–(28). The shift in (28) changes the time of evaluation of the second
occurrence of “sitting.” “Now” keeps the first occurrence tied to the time of use. Assessment
time plays no role here. -/
theorem seated_under_shift (sits : A → C → Prop) (next : C → C) :
    (∀ u a, stillSeated sits u a u) ∧
    ((∀ u a, stillSeated sits u a (next u)) ↔
      ∀ x u, sits x u → sits x (next u)) := by
  refine ⟨fun _ _ _ h => h, ?_⟩
  exact ⟨fun h x u => h u u x, fun h u _ x => h x u⟩

/-- §3.3, p. 66, (27)–(28). In (28) “now” still picks the time of use. Only the unmodified
occurrence of “sitting” moves with the time coordinate of the index. The witness need only be
absent from the later extension. -/
theorem sitting_next_year :
    ∀ (A T : Type) (sits : A → T → Prop) (nextYear : T → T) (today : T), (∃ (x : A), (sits x
      today) ∧ ¬(sits x ((nextYear today)))) → (∀ (u a : T), (stillSeated sits u a u)) ∧ (∀ (a :
      T), ¬(stillSeated sits today a ((nextYear today)))) := by
  intro A T sits nextYear today later
  obtain ⟨x,now,absent⟩ := later
  exact ⟨(seated_under_shift sits nextYear).1, fun a h => absent (h x now)⟩

/-- 同一幅画、同一世界。先作普遍量化，再取三个不同来源的标准。
使用者与评估者可分别有不同标准。 -/
def everyStandard (beautiful : S → Prop) : S → Prop := fun _ => ∀ s, beautiful s

/-- §3.3, pp. 66–68, (29). Holding the painting and world fixed isolates the standard
coordinate. The operator “By any aesthetic standard” in (29) ranges over standards afresh. How
the postsemantics initializes that coordinate matters for the unembedded sentence. -/
theorem aesthetic_parameter (beautiful : S → Prop) (god : S) (standard : C → S) :
    (¬ varies (fun _ _ : C => beautiful god)) ∧
    (¬ varies (personal (fun c => beautiful (standard c)))) ∧
    (varies (assessed (fun c => beautiful (standard c))) ↔
      ∃ a b, beautiful (standard a) ∧ ¬ beautiful (standard b)) ∧
    (∀ u a, (everyStandard beautiful god ↔ everyStandard beautiful (standard u)) ∧
      (everyStandard beautiful (standard u) ↔ everyStandard beautiful (standard a))) := by
  have h := sitting_criterion (fun c => beautiful (standard c))
  exact ⟨fun ⟨_,_,_,p,n⟩ => n p, h.2.1, h.2.2, fun _ _ => ⟨Iff.rfl,Iff.rfl⟩⟩

/- §3.4。显写注 30 的结构量词。不同结构允许不同可用语境和索引域。
S 为句子的类型，前提集 Γ 可无限。求值点上的定义可再用于开公式，
上下文真值在这里仅用于闭句，每个语境对选定一个初始索引。 -/
structure Frame (S : Type) where
  Ctx : Type
  Idx : Type
  start : Ctx → Ctx → Idx
  eval : S → Ctx → Ctx → Idx → Prop

def consequence (f : M → Frame S) (Γ : S → Prop) (p : S)
    (test : (m : M) → (f m).Ctx → (f m).Ctx → (f m).Idx → Prop) :=
  ∀ m u a i, test m u a i →
    (∀ q, Γ q → (f m).eval q u a i) → (f m).eval p u a i

def allPairs (f : M → Frame S) (Γ : S → Prop) (p : S) :=
  consequence f Γ p (fun m u a i => i = (f m).start u a)

def sameContext (f : M → Frame S) (Γ : S → Prop) (p : S) :=
  consequence f Γ p (fun m u a i => u = a ∧ i = (f m).start u a)

/-- §3.4, pp. 68–70, nn. 30–31. Note 30 makes the role of structures explicit. The proof takes
each pair of contexts to supply one initial index. Note 31 restricts the contextual notions to
sentences. -/
theorem implication_chain (f : M → Frame S) (Γ : S → Prop) (p : S) :
    (consequence f Γ p (fun _ _ _ _ => True) → allPairs f Γ p) ∧
    (allPairs f Γ p → sameContext f Γ p) :=
  ⟨fun h m u a i _ => h m u a i trivial, fun h m u a i e => h m u a i e.2⟩

/-- §3.4, pp. 68–70. The same argument applies separately to Kaplan's points of evaluation, to
all pairs of contexts and to the diagonal. In the last two applications the expressions are
sentences. -/
theorem empty_and_singleton (f : M → Frame S) (p q : S)
    (t : (m : M) → (f m).Ctx → (f m).Ctx → (f m).Idx → Prop) :
    (consequence f (fun _ => False) p t ↔ ∀ m u a i, t m u a i → (f m).eval p u a i) ∧
    ((consequence f (· = p) q t ∧ consequence f (· = q) p t) ↔
      ∀ m u a i, t m u a i → ((f m).eval p u a i ↔ (f m).eval q u a i)) := by
  constructor
  · exact ⟨fun h m u a i j => h m u a i j (fun _ h' => h'.elim), fun h m u a i j _ => h m u a i j⟩
  constructor
  · rintro ⟨h,k⟩ m u a i j
    exact ⟨fun hp => h m u a i j (by rintro _ rfl; exact hp),
      fun hq => k m u a i j (by rintro _ rfl; exact hq)⟩
  · intro e
    exact ⟨fun m u a i j h => (e m u a i j).mp (h p rfl),
      fun m u a i j h => (e m u a i j).mpr (h q rfl)⟩

inductive Phrase where
  | atom | actualNow

open Phrase

/-- The atom reads the index. Actually Now resets both coordinates to the context of use. -/
def kaplanFrame {U W T : Type} (world : U → W) (time : U → T) (p : W → T → Prop) : Frame Phrase where
  Ctx := U
  Idx := W × T
  start := fun u _ => (world u, time u)
  eval
    | atom, _, _, i => p i.1 i.2
    | actualNow, u, _, _ => p (world u) (time u)

/-- §3.4, p. 69, (30)–(31), cf. p. 62, (19). Actually restores the world of use and Now the
time of use. The structure fixes the context and index domains while allowing the
interpretation of P to vary. The premise supplies a point separating the two consequence
relations. -/
theorem actually_now_in_kaplans_logic :
    ∀ (C W T : Type) (world : C → W) (time : C → T), (∃ (u : C) (w : W) (t : T) (p : W → T →
      Prop), (p w t) ∧ ¬(p ((world u)) ((time u)))) → (allPairs ((kaplanFrame world time)) (fun (q
      : Phrase) => q = Phrase.atom) Phrase.actualNow) ∧ ¬(consequence ((kaplanFrame world time))
      (fun (q : Phrase) => q = Phrase.atom) Phrase.actualNow (fun (_p : W → T → Prop) (_u _a : C)
      (_i : W × T) => True)) := by
  intro U W T world time h
  obtain ⟨u,w,t,p,trueThere,falseHere⟩ := h
  constructor
  · intro q c a i start premise
    cases start
    exact premise atom rfl
  · intro all
    exact falseHere (all p u u (w,t) trivial (by rintro _ rfl; exact trueThere))

inductive TastePhrase where
  | tasty | toMe
open TastePhrase
def tasteFrame (U : Type) (likes : U → Prop) : Frame TastePhrase where
  Ctx := U
  Idx := U
  start := fun _ a => a
  eval
    | tasty, _, _, i => likes i
    | toMe, u, _, _ => likes u

/-- §3.4, p. 70, (33)–(35), cf. §7.2.5, pp. 153–154. For a fixed flavor, the unmodified
predicate takes the assessor’s taste, while “to me” invokes the speaker’s. At a diagonal point
these coincide. The proof covers all taste distributions on the given contexts. -/
theorem tasty_and_tasty_to_me :
    ∀ (C : Type), (∃ (likes : C → Prop) (u a : C), (likes u) ∧ ¬likes a) → (sameContext
      ((tasteFrame C)) (fun (q : TastePhrase) => q = TastePhrase.toMe) TastePhrase.tasty) ∧
      (sameContext ((tasteFrame C)) (fun (q : TastePhrase) => q = TastePhrase.tasty)
      TastePhrase.toMe) ∧ ¬(allPairs ((tasteFrame C)) (fun (q : TastePhrase) => q =
      TastePhrase.toMe) TastePhrase.tasty) := by
  intro U h
  obtain ⟨likes,u,a,yes,no⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rintro l c _ i ⟨rfl, hi⟩ premise
    cases hi
    exact premise toMe rfl
  · rintro l c _ i ⟨rfl, hi⟩ premise
    cases hi
    exact premise tasty rfl
  · intro all
    exact no (all likes u a a rfl (by rintro _ rfl; exact yes))

end PhilosophyLean.Assessment.Consequence

namespace PhilosophyLean.Assessment.Content
variable {C P A : Type}

/-- §3.4, p. 69, (32), cf. §3.2.3, p. 62, (19). Fix the place and time of use. “I,” “here” and
“now” fix the speaker, place and time across indices. A world where this speaker is absent
then separates logical truth from logical necessity in (32). -/
theorem present_here (present : A → C → Prop) :
    (∀ u : { z : A × C // present z.1 z.2 }, present u.val.1 u.val.2) ∧
    ((∀ u : { z : A × C // present z.1 z.2 }, ∀ i, present u.val.1 i) ↔
      ∀ x t, present x t → ∀ i, present x i) :=
  ⟨fun u => u.property, fun h x t p => h ⟨(x,t),p⟩,
    fun h u => h _ _ u.property⟩

/- §4.2。固定说话事件。单一内容的模型先把发言在不同评估点的真值
分解为选取内容和评价所取内容两步。这里将诚实直述的协调关系作为原文条件，
不由发言真值直接断定哪一个内容被断言。 -/
def coordinates (v : C → Prop) (said : C → P) (judge : P → C → Prop) :=
  ∀ a, v a ↔ judge (said a) a

/-- §4.2, pp. 72–73, (1). Yum and Yuk assess (1) differently. Holding propositional truth
absolute leads to the proposal MacFarlane calls content relativism. The proof assigns one
proposition to the utterance at each assessment. -/
theorem first_report (v : C → Prop) (said : C → P) (judge : P → C → Prop)
    (ok : coordinates v said judge) (y n : C) (yes : v y) (no : ¬v n)
    (invariant : ∀ p a b, judge p a ↔ judge p b) :
    said y ≠ said n := by
  intro e
  have z := (invariant (said y) y n).mp ((ok y).mp yes)
  rw [e] at z
  exact no ((ok n).mpr z)

/-- §4.2, pp. 72–74, (1)–(2). Yum purports to say what she asserted in (1). If one relies on
variation of content alone, the difference in the attribution for (1) makes (2) true from
Yum’s perspective and false from Yuk’s. The same pressure on content now recurs for (2). -/
theorem yums_report_of_her_assertion :
    ∀ (C P : Type) (verdict : C → Prop) (original report : C → P) (judge : P → C → Prop) (yum yuk
      : C), (verdict yum) → ¬verdict yuk → (coordinates verdict original judge) → (coordinates
      (fun (a : C) => (original a) = (original yum)) report judge) → (∀ (p : P) (a b : C), (judge
      p a) ↔ (judge p b)) → (original yum) ≠ (original yuk) ∧ (report yum) ≠ (report yuk) := by
  intro C P v original report judge y n yes no one two stable
  have diff := first_report v original judge one y n yes no stable
  exact ⟨diff,first_report _ report judge two y n rfl (Ne.symm diff) stable⟩

/-- §4.2, pp. 73–74, (2). English “my,” when used by Yum, still refers to Yum as assessed by
Yuk. The proof tests the proposal to account for the second variation by shifting that
reference while holding the rest of the report fixed. -/
theorem my_tastes_in_the_report :
    ∀ (C P A : Type) (verdict : C → Prop) (original : C → P) (refers : C → A) (reportAbout : A →
      P) (judge : P → C → Prop) (yum yuk : C), (verdict yum) → ¬verdict yuk → (coordinates verdict
      original judge) → (coordinates (fun (a : C) => (original a) = (original yum)) (fun (a : C)
      => (reportAbout ((refers a)))) judge) → (refers yum) = (refers yuk) → ¬(∀ (p : P) (a b : C),
      (judge p a) ↔ (judge p b)) := by
  intro C P A v original refers reportAbout judge y n yes no one two same stable
  have diff := yums_report_of_her_assertion C P v original (fun a => reportAbout (refers a)) judge y n yes no one two stable
  exact diff.2 (congrArg reportAbout same)

/-- §4.2, p. 74, (3). The sergeant speaks once to a hundred recruits with different mothers.
Represent the asserted contents by the range of the map from recruits to directed contents.
The argument only needs two recruits with different directed contents. -/
theorem plural_address (point : A → P) (x y : A) (d : point x ≠ point y) :
    let allSaid := fun (_ : A) p => ∃ t, point t = p
    let directed := fun (a : A) p => point a = p
    (∀ a b p, allSaid a p ↔ allSaid b p) ∧
    (∀ a p, directed a p → allSaid a p) ∧
    (∃ p, directed x p ∧ ¬directed y p) :=
  ⟨fun _ _ _ => Iff.rfl, fun a _ h => ⟨a,h⟩, point x, rfl, Ne.symm d⟩

/-- §4.2, pp. 74–75, (4)–(6). Andrew’s account in (4) contains the details selected in (5) and
(6). MacFarlane calls the reports non-equivalent. The possibility premise makes explicit one
way their embedded descriptions can differ in truth. -/
theorem andrews_white_shirt_and_his_flight :
    ∀ (W : Type) (whiteShirt dressedAtEleven wentToAirport caughtFlight furtherDetails : W →
      Prop), (∃ (w : W), (whiteShirt w) ∧ ¬caughtFlight w) → (∀ (w : W), (whiteShirt w) ∧
      (dressedAtEleven w) ∧ (wentToAirport w) ∧ (caughtFlight w) ∧ (furtherDetails w) →
      (whiteShirt w) ∧ ((dressedAtEleven w) ∧ (wentToAirport w) ∧ (caughtFlight w))) ∧ ¬(∀ (w :
      W), (whiteShirt w) ↔ (dressedAtEleven w) ∧ (wentToAirport w) ∧ (caughtFlight w)) := by
  intro W shirt dressed went flew details exampleCase
  obtain ⟨w, yes, missed⟩ := exampleCase
  refine ⟨?_,fun h => missed (((h w).mp yes).2.2)⟩
  rintro v ⟨s,d,a,f,_⟩
  exact ⟨s,d,a,f⟩

/-- §4.2, p. 75, (4), (7)–(8). Andrew’s objection (8) identifies what the reporter supplied in
(7). The tighter attribution on p. 75 leaves the speaker’s original words intact. Only the
description of the shoes is represented here. -/
theorem the_brand_and_the_reporters_description :
    ∀ (D : Type) (stated loose : D → Prop) (brand fancy : D), (stated brand) → (loose fancy) →
      ¬stated fancy → ¬(∀ (d : D), (loose d) → (stated d)) ∧ (∃ (precise : D → Prop), (precise
      brand) ∧ ¬precise fancy ∧ (∀ (d : D), (precise d) → (stated d))) := by
  intro D stated loose brand fancy gave added denied
  refine ⟨fun h => denied (h fancy added), fun d => d = brand, rfl, ?_, ?_⟩
  · exact fun eq => denied (eq.symm ▸ gave)
  · exact fun d eq => eq.symm ▸ gave

/-- §4.3 (9)–(14)。外延值类型不限。给出一个相容情形后，
选得统一外延恰在各相容情形间外延一致时成立。 -/
def common {W X : Type} (r : W → Prop) (ext : W → X) (x : X) :=
  ∀ w, r w → ext w = x

/-- §4.3, pp. 76–78, (9)–(14). Clause (12) requires x to be the extension in every compatible
circumstance. One compatible circumstance supplies a candidate and guarantees uniqueness. The
argument covers extensions of any type. -/
theorem common_iff {W X : Type} (r : W → Prop) (ext : W → X) (has : ∃ w, r w) :
    (∃ x, common r ext x ∧ ∀ y, common r ext y → y = x) ↔
    ∀ w v, r w → r v → ext w = ext v := by
  obtain ⟨t,ht⟩ := has
  constructor
  · rintro ⟨x,h,_⟩ w v a b
    exact (h w a).trans (h v b).symm
  · intro h
    exact ⟨ext t, fun w hw => h w t hw ht, fun y hy => (hy t ht).symm⟩

/-- §4.3, p. 76. The same property, being human, is evaluated at two world–time pairs. The
existential sentence illustrates the move from a predicate’s extension to a truth value. -/
theorem humans_in_the_jurassic :
    ∀ (I A : Type) (human : I → A → Prop) (jurassic today : I), (∀ (x : A), ¬human jurassic x) →
      (∃ (x : A), (human today x)) → (human jurassic) ≠ (human today) ∧ ¬(∃ (x : A), (human
      jurassic x)) ∧ (∃ (x : A), (human today x)) := by
  intro I A human thenI now noneThen someNow
  obtain ⟨a, ha⟩ := someNow
  refine ⟨?_, fun ⟨x,h⟩ => noneThen x h, a, ha⟩
  intro same
  exact noneThen a (same.symm ▸ ha)

/-- §4.3, pp. 77–78, (9)–(14). The passage from (10) and (12) to (14) uses the content
selected at the original context throughout. For sentences the extension in question is a
truth value, as in (9), (11) and (13). -/
theorem extension_through_expressed_content :
    ∀ (C E P I X : Type) (compatible : C → I → Prop) (content : E → C → P) (extension : P → I → X)
      (ofUse : E → C → I → X), (∀ (e : E) (u : C) (i : I), (compatible u i) → (ofUse e u i) =
      (extension ((content e u)) i)) → (∀ (e : E) (u : C) (x : X), (common ((compatible u))
      ((ofUse e u)) x) ↔ (common ((compatible u)) ((extension ((content e u)))) x)) := by
  intro C E P I X compatible content extension ofUse atPoint e u x
  constructor
  · exact fun h i hi => (atPoint e u i hi).symm.trans (h i hi)
  · exact fun h i hi => (atPoint e u i hi).trans (h i hi)

end PhilosophyLean.Assessment.Content

namespace PhilosophyLean.Assessment.ContextRoles

/-! MacFarlane, *Assessment Sensitivity*, ch. 4, pp. 79–92.

The examples below distinguish the content selected by a context,
the circumstance selected for evaluating that content, and the resulting extension.
They therefore do not define indexicality by truth-value variation or relativism by
the mere presence of an extra coordinate. -/

/-- The time in the antecedent comes from the context of use. -/
def rainConditional {W T : Type} (rain : W → T → Prop) (now : T) (w : W) (t : T) :=
  rain w now → rain w t

/-- §4.4, p. 79, (15). “Now” fixes the antecedent’s time to the time of use. At a different
time of evaluation the consequent can come apart from it. The proof represents the conditional
by pointwise implication for the purpose of this example. -/
theorem rain_now_and_rain_at_a_time :
    ∀ (C W T : Type) (world : C → W) (time : C → T) (rains : W → T → Prop) (u v : C), (∃ (w : W),
      (rains w ((time u))) ∧ ¬(rains w ((time v)))) → (∀ (c : C), (rainConditional rains ((time
      c)) ((world c)) ((time c)))) ∧ (rainConditional rains ((time u))) ≠ (rainConditional rains
      ((time v))) := by
  intro C W T world time rain u v change
  obtain ⟨w, yes, no⟩ := change
  refine ⟨fun _ h => h, ?_⟩
  intro same
  have q : rainConditional rain (time u) w (time v) := by
    rw [same]
    exact fun h => h
  exact no (q yes)

/-- §4.4, p. 80, (16). The sentence specifies 20 January 2009. At a context in a world where
Barack Obama lost the election the same proposition would be false. The example concerns the
world supplied by the use. -/
theorem the_world_of_obamas_inauguration :
    ∀ (C W P : Type) (world : C → W) (content : C → P) (truth : P → W → Prop) (inaugurated : W →
      Prop) (actual lost : C), (∀ (u v : C), (content u) = (content v)) → (∀ (c : C) (w : W),
      (truth ((content c)) w) ↔ (inaugurated w)) → (inaugurated ((world actual))) → ¬(inaugurated
      ((world lost))) → (world actual) ≠ (world lost) ∧ (content actual) = (content lost) ∧ (truth
      ((content actual)) ((world actual))) ∧ ¬(truth ((content lost)) ((world lost))) := by
  intro C W P world content truth tookOffice actual lost stable clause yes no
  exact ⟨fun e => no (e ▸ yes), stable actual lost, (clause actual _).mpr yes, fun h => no ((clause lost _).mp h)⟩

/-- §4.5.1, pp. 82–84, K1–K4. Kaplan treats “will” as an operator on contents taking us to
some later time. The proof gives the K3 step for this operator. MacFarlane emphasizes that
operator arguments give at most sufficient grounds for admitting a time coordinate. -/
theorem will_joe_bake_a_cake :
    ∀ (T : Type) (later : T → T → Prop) (bakes : T → Prop) (t : T), (∃ (s : T), (later t s)) →
      ¬((∃ (s : T), (later t s) ∧ (bakes s)) ↔ (bakes t)) → ¬(∀ (r s : T), (bakes r) ↔ (bakes s)) := by
  intro T later bakes t future changes fixed
  apply changes
  constructor
  · rintro ⟨s,_,there⟩
    exact (fixed s t).mp there
  · intro here
    obtain ⟨s,l⟩ := future
    exact ⟨s,l,(fixed t s).mp here⟩

/-- §4.5.2, pp. 86–87. Sam’s belief is that it is 0°C at the base of the Eiffel Tower at noon
local time on 22 February 2005. Even with the time and place built in, assessing the belief
requires the world where he has it. The contrasting temperatures make this role explicit. -/
theorem sam_at_the_eiffel_tower :
    ∀ (C W : Type) (world : C → W) (freezing : W → Prop) (belief : C → W → Prop) (u v : C), (∀ (c
      : C) (w : W), (belief c w) ↔ (freezing w)) → (freezing ((world u))) → ¬(freezing ((world
      v))) → (∀ (w : W), (belief u w) ↔ (belief v w)) ∧ (belief u ((world u))) ∧ ¬(belief v
      ((world v))) := by
  intro C W world freezing belief u v atPoint yes no
  exact ⟨fun w => (atPoint u w).trans (atPoint v w).symm, (atPoint u _).mpr yes, fun h => no ((atPoint v _).mp h)⟩

def inThisWorld {U W : Type} (world : U → W) (p : W → Prop) (u : U) (_i : W) := p (world u)

/-- §4.5.2, pp. 86–87, cf. p. 92. Perry’s distinction turns on what determines accuracy and
what determines the truth of the content at an arbitrary circumstance. On the alternative
considered on p. 86, “in this world” singles out the world where the belief occurs, even at a
different circumstance of evaluation. -/
theorem fixing_the_world_in_the_content :
    ∀ (C W : Type) (world : C → W) (freezing : W → Prop) (belief : C → W → Prop) (u v : C), (∀ (c
      : C) (w : W), (belief c w) ↔ (freezing w)) → (freezing ((world u))) → ¬(freezing ((world
      v))) → (∀ (w : W), (belief u w) ↔ (belief v w)) ∧ ¬(belief v ((world v))) ∧ ¬(∀ (w : W),
      (belief u w)) ∧ (∀ (w : W), (inThisWorld world freezing u w)) ∧ ¬(∀ (w : W), (inThisWorld
      world freezing u w) ↔ (inThisWorld world freezing v w)) := by
  intro C W world freezing belief u v clause yes no
  obtain ⟨same, _, atV⟩ := sam_at_the_eiffel_tower C W world freezing belief u v clause yes no
  exact ⟨same, atV, fun all => atV ((same _).mp (all _)), fun _ => yes, fun h => no ((h (world v)).mp yes)⟩

def artAtUse {C W S : Type} (world : C → W) (standard : C → S) (beautiful : W → S → Prop) : Claim C :=
  fun u _ => beautiful (world u) (standard u)

/-- §4.6, pp. 88–89. The content of “The Mona Lisa is beautiful” is held fixed as a function
of world and aesthetic standard. Nonindexical contextualism lets the context of use select the
circumstance. The differing standards explain the differing verdicts. -/
theorem the_mona_lisa_by_the_users_standard :
    ∀ (C W S : Type) (world : C → W) (standard : C → S) (beautiful : W → S → Prop) (u v : C),
      (world u) = (world v) → (beautiful ((world u)) ((standard u))) → ¬(beautiful ((world u))
      ((standard v))) → ¬(varies ((artAtUse world standard beautiful))) ∧ (∀ (a : C), (artAtUse
      world standard beautiful u a) ∧ ¬artAtUse world standard beautiful v a) := by
  intro C W S world standard beautiful u v same yes no
  constructor
  · exact fun ⟨_,_,_,h,n⟩ => n h
  · intro a
    refine ⟨yes, ?_⟩
    show ¬beautiful (world v) (standard v)
    rw [← same]
    exact no

def artAtAssessment {C W S : Type} (world : C → W) (standard : C → S) (beautiful : W → S → Prop) : Claim C :=
  fun u a => beautiful (world u) (standard a)

/-- §4.7, pp. 90–91, (18)–(21). Both (20) and (21) keep the world of Ted’s use. Their
difference lies in the standard selected. Opposite reactions are a condition illustrating the
application to Ted’s assertion, without attributing a particular reaction to MacFarlane. -/
theorem ted_and_the_assessor_of_his_assertion :
    ∀ (C W S : Type) (world : C → W) (standard : C → S) (beautiful : W → S → Prop) (ted today :
      C), (beautiful ((world ted)) ((standard ted))) → ¬(beautiful ((world ted)) ((standard
      today))) → (∀ (u : C), (artAtUse world standard beautiful u u) ↔ (artAtAssessment world
      standard beautiful u u)) ∧ (artAtUse world standard beautiful ted today) ∧ ¬artAtAssessment
      world standard beautiful ted today ∧ (varies ((artAtAssessment world standard beautiful))) := by
  intro C W S world standard beautiful ted today yes no
  exact ⟨fun _ => Iff.rfl, yes, no, ted, ted, today, yes, no⟩

/-- §4.7, pp. 91–92, (22). Equation (22) gives the sentence its truth through its content. In
the account on p. 92 the proposition itself depends for its truth on the assessor’s taste. No
change of the proposition attributed to Yum is needed. -/
theorem one_proposition_about_licorice :
    ∀ (C P : Type) (expresses : C → C → P) (truth : P → (Claim C)) (licorice : P) (likes : C →
      Prop) (u yum yuk : C), (∀ (v a : C), (expresses v a) = licorice) → (∀ (v a : C), (truth
      licorice v a) ↔ (likes a)) → (likes yum) → ¬likes yuk → (expresses u yum) = (expresses u
      yuk) ∧ (truth ((expresses u yum)) u yum) ∧ ¬(truth ((expresses u yuk)) u yuk) ∧ (varies
      ((truth licorice))) := by
  intro C P expresses truth p likes u y n constant clause yes no
  have atY := (clause u y).mpr yes
  have atN : ¬truth p u n := fun h => no ((clause u n).mp h)
  refine ⟨(constant u y).trans (constant u n).symm, ?_, ?_, u, y, n, atY, atN⟩
  · rw [constant]
    exact atY
  · rw [constant]
    exact atN

/-- §4.7, p. 92, cf. §4.5.2, p. 87. MacFarlane returns to Perry’s distinction. On the
relativist view “That’s tasty” can be appropriately assessed in light of different tastes. The
proof isolates the consequence for correctness when two such assessments diverge. -/
theorem no_particular_taste_of_the_assertion :
    ∀ (C S : Type) (taste : C → S) (pleases : S → Prop) (accurate : (Claim C)) (u a b : C), (∀ (v
      c : C), (accurate v c) ↔ (pleases ((taste c)))) → (pleases ((taste a))) → ¬(pleases ((taste
      b))) → ¬(∃ (s : S), ∀ (c : C), (accurate u c) ↔ (pleases s)) := by
  intro C S taste pleases accurate u a b clause yes no fixed
  obtain ⟨s, atS⟩ := fixed
  exact no ((clause u b).mp ((atS b).mpr ((atS a).mp ((clause u a).mpr yes))))

end PhilosophyLean.Assessment.ContextRoles

namespace PhilosophyLean.Assessment.TruthNorms

variable {C W : Type}

/-! MacFarlane, *Assessment Sensitivity*, §§4.8–5.3, pp. 93–108.

This reconstruction keeps three claims apart: the object-language monadic truth
predicate is transparent at each circumstance; a context may select a circumstance
without changing the proposition/intension; and a rule governing assertions only
on the use/assessment diagonal cannot expose off-diagonal assessment sensitivity.
The norm governing assertions is a premise of this reconstruction.
-/

/-- §4.8.  The naive object-language predicate “true” has, at each circumstance,
exactly the extension of the proposition to which it is applied.  This deliberately
does not offer a treatment of semantic paradoxes. -/
def monadicTrue (p : Claim C) : Claim C := p

/-- §4.8, p. 93, nn. 27–28. The extension of the monadic predicate is given at a circumstance
of evaluation. The move to contexts uses the whole range of compatible circumstances. Note 28
assumes rigid designation and note 27 puts the semantic paradoxes aside. -/
theorem equivalence_at_compatible_circumstances :
    ∀ (C W P : Type) (compatible : C → C → W → Prop) (truth : P → W → Prop) (inExtension : W → P →
      Prop) (denotes : W → P) (p : P), (∀ (w : W) (q : P), (inExtension w q) ↔ (truth q w)) → (∀
      (w : W), (denotes w) = p) → (∀ (u a : C), (post compatible (fun (w : W) => (inExtension w
      ((denotes w))) ↔ (truth p w)) u a) ∧ ((post compatible (fun (w : W) => (inExtension w
      ((denotes w)))) u a) ↔ (post compatible ((truth p)) u a))) := by
  intro C W P compatible truth ext denotes p clause rigid
  have same : ∀ w, ext w (denotes w) ↔ truth p w := by
    intro w
    rw [rigid]
    exact clause w p
  intro u a
  exact ⟨fun w _ => same w, fun h w hw => (same w).mp (h w hw), fun h w hw => (same w).mpr (h w hw)⟩

/-- §4.8, p. 93, cf. §2.4, p. 38, (9)–(10). If the licorice claim is assessment-sensitive,
“The proposition that licorice is tasty is true” is too. The two sentences are compared at the
same assessments, without freezing either side of the Equivalence Schema. -/
theorem truth_ascription_follows_the_proposition :
    ∀ (C W P : Type) (compatible : C → C → W → Prop) (truth : P → W → Prop) (inExtension : W → P →
      Prop) (denotes : W → P) (p : P), (∀ (w : W) (q : P), (inExtension w q) ↔ (truth q w)) → (∀
      (w : W), (denotes w) = p) → (varies ((post compatible ((truth p))))) → (varies ((post
      compatible (fun (w : W) => (inExtension w ((denotes w))))))) := by
  intro C W P compatible truth ext denotes p clause rigid change
  have same := equivalence_at_compatible_circumstances C W P compatible truth ext denotes p clause rigid
  obtain ⟨u,a,b,yes,no⟩ := change
  exact ⟨u, a, b, (same u a).2.mpr yes, fun h => no ((same u b).2.mp h)⟩

/-- §4.9.  An occurrence's intension is a function from circumstances to values;
the context can separately select the circumstance at which it is evaluated. -/
abbrev Intension (W : Type) := W → Prop

def sameIntension (p q : Intension W) := ∀ w, p w ↔ q w

def trueAsUsed (select : C → W) (p : Intension W) (c : C) := p (select c)

/-- §4.9, pp. 95–96, N2† and N4†. For N4† MacFarlane fixes the tensed proposition and
evaluates it at the respective circumstances supplied by the contexts of use. The world is
held fixed in the temporal example. -/
theorem socrates_sitting_in_two_uses :
    ∀ (C T : Type) (time : C → T) (sitting : (Intension T)) (psi theta : C), (sitting ((time
      psi))) → ¬(sitting ((time theta))) → (∃ (p q : (Intension T)), (sameIntension p q) ∧
      (trueAsUsed time p psi) ∧ ¬trueAsUsed time q theta) ∧ (time psi) ≠ (time theta) := by
  intro C T time sits psi theta yes no
  exact ⟨⟨sits, sits, fun _ => Iff.rfl, yes, no⟩, fun eq => no (eq ▸ yes)⟩

/-- N4‡ (p. 96) compares (Ψ, Ψ) with (Θ, Θ). Both context arguments change.
Each pair may select a different circumstance of evaluation. -/
def trueAsUsedAndAssessed (select : C → C → W)
    (p : Intension W) (u a : C) := p (select u a)

/-- §4.9, p. 96, N4‡. N4‡ compares a use and assessment at Ψ with a use and assessment at Θ.
Both coordinates change. As in the discussion of N4†, the same intension is evaluated at
different arguments. Each pair here picks one circumstance. -/
theorem the_two_self_assessments_in_N4 :
    ∀ (C I : Type) (select : C → C → I) (p : (Intension I)) (psi theta : C), (p ((select psi
      psi))) → ¬(p ((select theta theta))) → (∃ (q r : (Intension I)), (sameIntension q r) ∧
      (trueAsUsedAndAssessed select q psi psi) ∧ ¬trueAsUsedAndAssessed select r theta theta) ∧
      (select psi psi) ≠ (select theta theta) := by
  intro C I select p psi theta yes no
  have h := socrates_sitting_in_two_uses C I (fun c => select c c) p psi theta yes no
  exact h

/-- §5.1, pp. 98–100, (1). Checkmate is represented by check with no legal escape. The two aim
predicates concern the conventional aim of White’s play and the Martian’s understanding of it.
They need not describe any particular player’s intentions. -/
theorem dummetts_martian_and_checkmate :
    ∀ (B : Type) (legallyReached check escape martianWin conventionalAim martianAim : B → Prop),
      (∀ (b : B), (martianWin b) ↔ (legallyReached b) ∧ (check b) ∧ ¬escape b) → (∀ (b : B),
      (legallyReached b) ∧ (check b) ∧ ¬escape b → (conventionalAim b)) → (∀ (b : B), (martianWin
      b) → ¬martianAim b) → (∃ (b : B), (legallyReached b) ∧ (check b) ∧ ¬escape b) → (∃ (b : B),
      (martianWin b) ∧ (conventionalAim b) ∧ ¬martianAim b) ∧ conventionalAim ≠ martianAim := by
  intro B legal check escape win aim thinks definition customary avoids hasWin
  obtain ⟨b, h⟩ := hasWin
  have w := (definition b).mpr h
  have goal := customary b h
  have error := avoids b w
  exact ⟨⟨b,w,goal,error⟩, fun same => error (same ▸ goal)⟩

/-- §§5.2–3. The Reflexive Truth Rule states a necessary condition:
permission entails truth at the context where use and assessment coincide. -/
def satisfiesTruthRule (p : Claim C) (permitted : C → Prop) :=
  ∀ c, permitted c → p c c

/-- The largest range of assertions satisfying this necessary condition, abstracting from other norms. -/
def reflexivePermission (p : Claim C) : C → Prop := fun c => p c c

/-- §§5.2–3, pp. 101–103, Reflexive Truth Rule. The rule on p. 103 gives a necessary
condition. The definition here permits every assertion meeting that condition, the largest
range consistent with this rule alone. Politeness, evidence, prudence and relevance are
discussed on p. 102. -/
theorem reflexivePermissionSatisfies (p : Claim C) :
    satisfiesTruthRule p (reflexivePermission p) :=
  fun _ h => h

/-- §5.3.  The existential and universal versions of the quantified rule pull
in opposite directions for an assessment-sensitive taste claim. -/
def someAssessment (p : Claim C) (u : C) := ∃ a, p u a
def everyAssessment (p : Claim C) (u : C) := ∀ a, p u a

/-- §5.3, pp. 103–104. MacFarlane considers quantifying over some, all or most assessment
contexts. The universal version bars assertion whenever the very use in question has divergent
verdicts. The existential version has a satisfied necessary condition in this case. -/
theorem truth_at_some_and_at_every_assessment :
    ∀ (C : Type) (p : (Claim C)) (permit : C → Prop) (u a b : C), (p u a) → ¬p u b → (∀ (c : C),
      (permit c) → (everyAssessment p c)) → (someAssessment p u) ∧ ¬everyAssessment p u ∧ ¬permit
      u := by
  intro C p permit u a b yes no rule
  have fails : ¬everyAssessment p u := fun h => no (h b)
  exact ⟨⟨a,yes⟩,fails,fun h => fails (rule u h)⟩

/-- MacFarlane's construction of T*: erase the assessment coordinate by always
reusing the use context in its place. -/
def reflexiveProjection (p : Claim C) : Claim C := fun u _ => p u u

/-- §5.3, pp. 104–105, T and T*. MacFarlane defines T* using the result T gives at the context
of use assessed from itself. With a single context occupying both positions, the substitution
leaves the result unchanged. -/
theorem projectionAgreesOnDiagonal (p : Claim C) (c : C) :
    reflexiveProjection p c c ↔ p c c := Iff.rfl

/-- §5.3, pp. 104–105, T and T*. T* takes its value from the original self-assessment under T.
This accounts for the assessment invariance of the projected theory even where T allows
variation. -/
theorem projectionIgnoresAssessment (p : Claim C) (u a b : C) :
    reflexiveProjection p u a ↔ reflexiveProjection p u b := Iff.rfl

/-- §5.3, pp. 104–106, T and T*. The rule on p. 103 supplies a necessary condition on
permission. Agreement on all diagonal entries preserves that constraint even when the original
has assessment-sensitive uses. The proof compares admissible policies without specifying
further rules. -/
theorem same_constraints_on_assertion_in_the_projection :
    ∀ (C : Type) (p : (Claim C)) (permit : C → Prop), ((satisfiesTruthRule p permit) ↔
      (satisfiesTruthRule ((reflexiveProjection p)) permit)) ∧ ¬(varies ((reflexiveProjection p))) := by
  intro C p permit
  constructor
  · exact ⟨fun ok u permitted => (projectionAgreesOnDiagonal p u).mpr (ok u permitted), fun ok u permitted => (projectionAgreesOnDiagonal p u).mp (ok u permitted)⟩
  · rintro ⟨u,a,b,yes,no⟩
    exact no ((projectionIgnoresAssessment p u a b).mp yes)

/-- §5.3, pp. 106–107, Tables 5.1–2, (5). Tables 5.1 and 5.2 hold the flavor of licorice
fixed. In (5) the monadic truth predicate applies to the proposition that Jake asserted. The
truth ascription is itself a new use, made at the third context. -/
theorem what_jake_said_is_true :
    ∀ (C : Type) (likes : C → Prop) (first second third : C), (likes first) → (likes second) →
      ¬likes third → (∀ (u : C), (assessed likes u first) ∧ (assessed likes u second) ∧ ¬assessed
      likes u third) ∧ (∀ (a : C), (personal likes first a) ∧ (personal likes second a) ∧
      ¬personal likes third a) ∧ ¬assessed likes first third ∧ (personal likes first third) ∧
      ¬(monadicTrue ((assessed likes)) third third) ∧ ¬(monadicTrue ((personal likes)) third
      third) := by
  intro C likes first second third yes again no
  exact ⟨fun _ => ⟨yes, again, no⟩, fun _ => ⟨yes, again, no⟩, no, yes, no, no⟩

end PhilosophyLean.Assessment.TruthNorms

namespace PhilosophyLean.Assessment.Retraction

variable {C A : Type}

/-! MacFarlane, *Assessment Sensitivity* (2014), §§5.4–5.8,
book pp. 108–117 (PDF 122–131).

The following reconstruction keeps apart truth at assertion, later assessment,
permission to reject, obligation to retract, and the historical target of a
retraction.  The normative rules are represented as rules, not derived from the
semantic clauses alone.
-/

/-- §5.4.  The rule targets a still-standing assertion and a failure at the
later assessment context. -/
def Required (p : Claim C) (standing : Prop) (use assess : C) : Prop :=
  standing ∧ ¬ p use assess

/-- Retraction removes the two forward-looking normative effects mentioned in
the text: the duty to answer challenges and the audience's entitlement to rely on the assertion. -/
def EffectsUndone (answerable reliance : Prop) : Prop :=
  ¬ answerable ∧ ¬ reliance

/-- §5.4, pp. 108–109, nn. 15–16. Retracting an assertion disavows the commitment undertaken
in that act. The argument concerns the responsibilities and permissions deriving from it. On
p. 108 MacFarlane allows moral accountability for reliance before the audience learned of the
retraction. -/
theorem retracting_disavows_commitment (standing answerable reliance : Prop)
    (withdrawn : ¬ standing) (answer : answerable → standing) (rely : reliance → standing) :
    EffectsUndone answerable reliance :=
  ⟨fun h => withdrawn (answer h), fun h => withdrawn (rely h)⟩

/-- §5.4, pp. 108–109. MacFarlane contrasts commission in asserting an untruth with omission
in failing to retract. The two rules apply to the same act at different stages. The conclusion
records an outstanding requirement and leaves open whether it will be met. -/
theorem making_and_failing_to_withdraw :
    ∀ (C : Type) (p : (Claim C)) (made withdrawn : Prop) (u a : C), made → (p u u) → ¬p u a →
      ¬withdrawn → ¬(made ∧ ¬p u u) ∧ (Required p (made ∧ ¬withdrawn) u a) ∧ ¬withdrawn := by
  intro C p made withdrawn u a act yes no still
  exact ⟨fun h => h.2 yes, ⟨⟨act,still⟩,no⟩,still⟩

/-- §5.4, pp. 109–110, n. 17. Joey liked fish sticks at ten. At twenty, the relevant standard
under R is his current taste. Under C the assessment of the old assertion still uses his
earlier taste. Note 17 distinguishes this last judgment from Joey's present view of the
proposition. -/
theorem diagonal_agreement_off_diagonal_retraction
    (likes : C → Prop) {early late : C}
    (yes : likes early) (no : ¬ likes late) :
    personal likes early early ∧ assessed likes early early ∧
      Required (assessed likes) True early late ∧
      ¬ Required (personal likes) True early late := by
  exact ⟨yes, yes, ⟨trivial, no⟩, fun h => h.2 yes⟩

/-- §5.4, p. 110. The original evidence strongly supports Uncle Jack’s coming to lunch. Aunt
Sally’s call makes his coming unlikely. MacFarlane describes an actual withdrawal and judges
the original assertion reasonable. The loss of good grounds is here specific to this case. -/
theorem lunch_evidence_and_reasonable_assertion :
    ∀ (C : Type) (goodGrounds reasonable atFault : C → Prop) (withdraw : C → C → Prop) (early late
      : C), (∀ (u : C), (goodGrounds u) → (reasonable u)) → (∀ (u : C), (reasonable u) → ¬atFault
      u) → (goodGrounds early) → ¬goodGrounds late → (withdraw early late) → (∃ (u : C), u ≠ late
      ∧ (withdraw u late) ∧ ¬atFault u) := by
  intro C grounds reasonable fault withdraw early late adequate blameless thenYes nowNo tookBack
  exact ⟨early, fun eq => nowNo (eq ▸ thenYes), tookBack, blameless early (adequate early thenYes)⟩

/-- §5.4, p. 108. A hearer may have acted on the word of the speaker before learning of a
retraction. The qualification concerns the time of learning. Whether the speaker bears moral
responsibility remains open. -/
theorem reliance_before_notice :
    ∀ (T : Type) (before : T → T → Prop) (relied entitled standing : T → Prop) (heard now : T), (∃
      (t : T), (before t heard) ∧ (relied t)) → (∀ (t : T), (entitled t) → (standing t)) →
      ¬standing now → ¬entitled now ∧ (∃ (t : T), (before t heard) ∧ (relied t)) := by
  intro T before relied entitled standing heard now earlier restsOn ended
  exact ⟨fun h => ended (restsOn now h), earlier⟩

/-- §5.4, pp. 108–109. MacFarlane allows a speaker who still takes the content to be true to
withdraw the assertion, for instance to end the obligation to defend it. Continuing belief and
withdrawal are the circumstance under discussion. The content’s truth is left open. -/
theorem withdrawal_while_still_believing :
    ∀ (I : Type) (believes withdrew committed owesReply : I → Prop), (∀ (i : I), (withdrew i) →
      ¬committed i) → (∀ (i : I), (owesReply i) → (committed i)) → (∃ (i : I), (believes i) ∧
      (withdrew i)) → (∃ (i : I), (believes i) ∧ ¬committed i ∧ ¬owesReply i) := by
  intro I believes withdrew committed owesReply release defense h
  obtain ⟨i, belief, act⟩ := h
  have gone := release i act
  exact ⟨i, belief, gone, fun reply => gone (defense i reply)⟩

/-- §5.4, pp. 108–110, n. 17. Retraction is directed at a particular past act. That act fixes
the use context. The occasion for considering withdrawal contributes the assessment context,
giving the latter a role beyond self-assessment. -/
theorem a_retraction_targets_an_earlier_act :
    ∀ (I C : Type) (claim : I → (Claim C)) (atUse : I → C) (standing : I → Prop) (i : I) (a : C),
      (standing i) → (claim i ((atUse i)) ((atUse i))) → ¬(claim i ((atUse i)) a) → (Required
      ((claim i)) ((standing i)) ((atUse i)) a) ∧ ¬(Required
      ((PhilosophyLean.Assessment.TruthNorms.reflexiveProjection ((claim i)))) ((standing i))
      ((atUse i)) a) ∧ (atUse i) ≠ a := by
  intro I C claim atUse standing i a live yes no
  exact ⟨⟨live,no⟩,fun h => h.2 yes,fun same => no (congrArg (claim i (atUse i)) same ▸ yes)⟩

/-- §5.5, pp. 110–111. Take the proposed rule of rejection even for a speaker dealing with a
previous assertion of her own. Permission can satisfy this rule without imposing the
obligation in §5.4. MacFarlane does not adopt the additional rule. -/
theorem permission_does_not_require_withdrawal :
    ∀ (C : Type) (p : (Claim C)) (u a : C) (live : Prop), live → ¬p u a → (∃ (may owe : C → Prop),
      (∀ (c : C), ¬p u c → (may c)) ∧ (∀ (c : C), (owe c) → (may c)) ∧ (may a) ∧ ¬(∀ (c : C),
      (Required p live u c) → (owe c))) := by
  intro C p u a live still no
  refine ⟨fun c => ¬ p u c, fun _ => False, fun _ h => h, fun _ h => h.elim, no, ?_⟩
  exact fun rule => rule a ⟨still, no⟩

/-- §5.5, pp. 110–111. The object of rejection is Samantha’s earlier act of assertion. The
proposal on p. 111 treats retraction as rejection of one’s own act. The domain here consists
of prior assertions. -/
theorem same_act_in_rejection_and_retraction :
    ∀ (I A : Type) (speaker : I → A) (reject : A → I → Prop) (retract : A → I → Prop), (∀ (x : A)
      (i : I), (retract x i) ↔ (reject x i) ∧ (speaker i) = x) → (∀ (i : I) (x : A), (reject x i)
      → ((retract x i) ↔ (speaker i) = x)) := by
  intro I A speaker reject retract proposal i x act
  exact ⟨fun tookBack => ((proposal x i).mp tookBack).2,
    fun own => (proposal x i).mpr ⟨act, own⟩⟩

/-- §5.6, p. 112, (6). Principle (6) concerns what one should believe on merely statistical
grounds. In this test, security throughout the open outcomes models the assurance one would
satisfy the Truth Rule. The example takes truth itself as the largest possible permission. -/
theorem lottery_and_belief_about_permission :
    ∀ (W : Type) (openOnEvidence loses : W → Prop) (actual : W), (loses actual) → (∃ (w : W),
      (openOnEvidence w) ∧ ¬loses w) → (∃ (permit : W → Prop), (∀ (w : W), (permit w) → (loses w))
      ∧ (permit actual) ∧ ¬(∀ (w : W), (openOnEvidence w) → (permit w))) := by
  intro W possible loses actual loss chance
  obtain ⟨w, openW, win⟩ := chance
  exact ⟨loses, fun _ h => h, loss, fun all => win (all w openW)⟩

/-- §5.6, pp. 112–113, (7). In (7) the second conjunct concedes ignorance of the first.
MacFarlane uses a proposed norm for belief to explain the challenge to the assertion. This
argument does not presuppose that all actual beliefs conform to that norm. -/
theorem second_conjunct_and_entitlement :
    ∀ (believes entitled knows : Prop), (believes → entitled → knows) → ¬knows → ¬(believes ∧
      entitled) ∧ (believes → ¬entitled) := by
  intro believes entitled knows norm ignorant
  exact ⟨fun h => ignorant (norm h.1 h.2), fun b e => ignorant (norm b e)⟩

/-- §5.6, p. 113. MacFarlane invokes factivity while varying the assessment of a fixed use.
This inference needs a positive attribution of knowledge at one assessment. Variation of the
complement alone would also allow knowledge to fail throughout. -/
theorem factivity_across_assessments :
    ∀ (C : Type) (knows p : (Claim C)) (u a b : C), (∀ (c : C), (knows u c) → (p u c)) → (knows u
      a) → ¬p u b → (p u a) ∧ ¬knows u b ∧ ¬(∀ (c : C), (knows u c) ↔ (knows u a)) := by
  intro C knows p u a b factive atA failB
  have notB : ¬knows u b := fun k => failB (factive b k)
  exact ⟨factive a atA, notB, fun invariant => notB ((invariant b).mpr atA)⟩

/-- §5.6, pp. 113–114. Page 114 states the Reflexive Knowledge Rule as a necessary condition
on permission. MacFarlane allows readers to use it in place of the Reflexive Truth Rule. He
proceeds with the latter and the Retraction Rule. -/
theorem reflexive_knowledge_requires_reflexive_truth :
    ∀ (C : Type) (permit : C → Prop) (knows p : (Claim C)), (∀ (c : C), (permit c) → (knows c c))
      → (∀ (u a : C), (knows u a) → (p u a)) → (∀ (c : C), (permit c) → (p c c)) := by
  intro C permit knows p rule factive c ok
  exact factive c c (rule c ok)

/-- §5.7, p. 115. Jim declines to assert again that tomatoes are vegetables. To withdraw the
old assertion he would have to perform a further act. This test of transitions leaves the
demand for coherence out of the update. -/
theorem jim_refuses_a_fresh_assertion :
    ∀ (I : Type) (live : I → Prop) (i : I) (willing : Prop), (live i) → ¬willing → (∃ (takesBack :
      I → Prop), ¬willing ∧ ((live i) ∧ ¬takesBack i)) ∧ (∃ (takesBack : I → Prop), ¬willing ∧
      ¬((live i) ∧ ¬takesBack i)) := by
  intro I live i willing initial declines
  exact ⟨⟨fun _ => False, declines, initial, fun h => h⟩,
    ⟨fun j => j = i, declines, fun h => h.2 rfl⟩⟩

/-- §5.7, pp. 115–116. Alberto must go back for every earlier flag after he starts planting
new ones. Bernardo has only one flag to repaint. Here each earlier flag remains in place until
picked up. The forward implication uses classical reasoning. -/
theorem flags_after_the_change :
    ∀ (I : Type) (viola picked : I → Prop), (∀ (i : I), ¬((viola i) ∧ ¬picked i)) ↔ (∀ (i : I),
      (viola i) → (picked i)) := by
  intro I viola picked
  constructor
  · intro noneLeft i old
    exact Classical.byContradiction (fun h => noneLeft i ⟨old, h⟩)
  · intro collected i h
    exact h.2 (collected i h.1)

/-- §5.7, p. 116. In MacFarlane’s formulation a belief at a context should be true as used and
assessed there. Replacing the truth at every later assessment with truth at the use leaves the
norm’s verdict unchanged. -/
theorem belief_rule_on_the_projection :
    ∀ (C : Type) (p : (Claim C)) (mayBelieve : C → Prop), (∀ (c : C), (mayBelieve c) → (p c c)) ↔
      (∀ (c : C), (mayBelieve c) → (TruthNorms.reflexiveProjection p c c)) := by
  intro C p mayBelieve
  exact Iff.rfl

/-- §5.8, p. 117, with §5.4. The conclusion of Chapter 5 concerns all normative predictions if
every content is invariant. The proof specializes this to the retraction rule. Both forms give
sufficient conditions for duties. -/
theorem retraction_for_invariant_contents :
    ∀ (I C : Type) (p : I → (Claim C)) (use : I → C) (live : I → Prop) (owe : I → C → Prop), (∀ (i
      : I) (u a : C), (p i u a) ↔ (p i u u)) → ((∀ (i : I) (a : C), (Required ((p i)) ((live i))
      ((use i)) a) → (owe i a)) ↔ (∀ (i : I) (a : C), (live i) ∧ ¬(p i ((use i)) ((use i))) → (owe
      i a))) := by
  intro I C p use live owe inv
  constructor
  · intro reassess i a h
    exact reassess i a ⟨h.1, fun atA => h.2 ((inv i (use i) a).mp atA)⟩
  · intro original i a h
    exact original i a ⟨h.1, fun self => h.2 ((inv i (use i) a).mpr self)⟩

/-! Chapter 6, §§6.1–6.3, book pp. 118–124 (PDF 132–138). -/

/-- §6.1, pp. 119–120. MacFarlane invokes Greek and Indian attitudes to the treatment of the
dead before each learned of the other. The inference takes his narrative as given. The
converse possibility involving misunderstanding is a separate passage. -/
theorem disagreement_before_contact :
    ∀ (A : Type) (differs disputes aware : A → A → Prop) (greeks indians : A), (∀ (x y : A),
      (disputes x y) → (aware x y)) → (differs greeks indians) → ¬aware greeks indians → (∃ (x y :
      A), (differs x y) ∧ ¬disputes x y) := by
  intro A differs disputes aware greeks indians contact different unknown
  exact ⟨greeks, indians, different, fun h => unknown (contact _ _ h)⟩

/-- §6.1, p. 120, (3)–(4). MacFarlane moves from (3) to (4) because a context already
specifies an agent. The relation still takes an attitude or act in context. It need not always
involve a proposition. -/
theorem context_supplies_the_agent :
    ∀ (A H C : Type) (agent : C → A) (d : A → A → H → C → Prop) (x : A) (h : H) (c : C), (∃ (y :
      A), y = (agent c) ∧ (d x y h c)) ↔ (d x ((agent c)) h c) := by
  intro A H C agent d x h c
  constructor
  · rintro ⟨y, rfl, diff⟩
    exact diff
  · exact fun diff => ⟨agent c, rfl, diff⟩

/-- §6.2, p. 121 n. 4. Note 4 observes that a requirement of overall coherence after adoption
may count every new attitude as an object of disagreement. The proof traces the failure to a
pre-existing pair. Other forms of incoherence are left open. -/
theorem incoherence_already_present :
    ∀ (H : Type) (holds : H → Prop) (conflict : H → H → Prop) (coherent : (H → Prop) → Prop), (∀
      (s : H → Prop) (a b : H), (coherent s) → (s a) → (s b) → ¬conflict a b) → (∃ (a b : H),
      (holds a) ∧ (holds b) ∧ (conflict a b)) → (∀ (h : H), ¬(coherent (fun (t : H) => (holds t) ∨
      t = h))) := by
  intro H holds conflict coherent excludes old h after
  obtain ⟨a, b, ha, hb, clash⟩ := old
  exact excludes _ a b after (Or.inl ha) (Or.inl hb) clash

/-- §6.2, p. 121 n. 5. Note 5 takes one lawyer to plead innocence, the other guilt. Both may
privately believe the client guilty. Here innocence is the negation of guilt and compatibility
is tested on just those contents. -/
theorem counsel_and_their_beliefs :
    ∀ (W : Type) (guilty : W → Prop), (∃ (w : W), (guilty w)) → ¬(∃ (w : W), ¬guilty w ∧ (guilty
      w)) ∧ (∃ (w : W), (guilty w) ∧ (guilty w)) := by
  intro W guilty possible
  obtain ⟨w, hw⟩ := possible
  constructor
  · rintro ⟨_, innocent, guiltyHere⟩
    exact innocent guiltyHere
  · exact ⟨w, hw, hw⟩

/-- §6.2, p. 122. Ned and Ted take rain to be pretty likely. MacFarlane fixes their credences
at 0.7 and 0.8. The reconstruction uses tenths and requires a single value for that
proposition at a time. -/
theorem adopting_a_precise_credence :
    ∀ (A : Type) (tenths : A → Nat) (likely : Nat → Prop) (ned ted : A), (tenths ned) = 7 →
      (tenths ted) = 8 → (likely 7) → (likely 8) → (likely ((tenths ned))) ∧ (likely ((tenths
      ted))) ∧ ¬(∃ (n : Nat), n = (tenths ned) ∧ n = (tenths ted)) := by
  intro A tenths likely ned ted seven eight l7 l8
  rw [seven, eight]
  refine ⟨l7, l8, ?_⟩
  rintro ⟨_, h, k⟩
  exact (by decide : (7 : Nat) ≠ 8) (h.symm.trans k)

/-- §6.2, p. 122. The prohibition on combining liking and hatred is MacFarlane’s description
of practical incoherence here. It is restricted to coherent positions on Bob. Beliefs range
over all the propositions under consideration about him. -/
theorem attitudes_toward_bob :
    ∀ (A P : Type) (likes hates : A → Prop) (believes : A → P → Prop) (jane sarah : A), (likes
      jane) → (hates sarah) → (∀ (p : P), (believes jane p) ↔ (believes sarah p)) → (∀ (x : A),
      ¬((likes x) ∧ (hates x))) → ¬(∃ (p : P), (believes jane p) ∧ ¬believes sarah p) ∧ (∃ (x y :
      A), (likes x) ∧ (hates y) ∧ x ≠ y) := by
  intro A P likes hates believes jane sarah like hate shared coherent
  constructor
  · rintro ⟨p, j, s⟩
    exact s ((shared p).mp j)
  · exact ⟨jane, sarah, like, hate, fun eq => coherent sarah ⟨eq ▸ like, hate⟩⟩

/-- The first recipient gets the frosting and the second the cake. -/
def Whole (x f c : A) : Prop := f = x ∧ c = x

/-- §6.3, p. 124. Alvin and Melvin each desire to eat the cupcake. The equality on the right
records the exclusivity of a portion. Taking the same eater twice tests repeating the same
centered desire. -/
theorem whole_cupcake :
    ∀ (A : Type) (x y : A), (∃ (f c : A), (Whole x f c) ∧ (Whole y f c)) ↔ x = y := by
  intro A x y
  constructor
  · rintro ⟨_, _, hx, hy⟩
    exact hx.1.symm.trans hy.1
  · rintro rfl
    exact ⟨x, x, ⟨rfl, rfl⟩, rfl, rfl⟩

def FrostingOnly (x f c : A) : Prop := f = x ∧ c ≠ x
def CakeOnly (x f c : A) : Prop := c = x ∧ f ≠ x

/-- §6.3, p. 124. Meg’s desire excludes the cake and Peg’s excludes the frosting. Keeping both
exclusions is what blocks simultaneous satisfaction at a single center. -/
theorem frosting_only_and_cake_only :
    ∀ (A : Type) (x y : A), (∃ (f c : A), (FrostingOnly x f c) ∧ (CakeOnly y f c)) ↔ x ≠ y := by
  intro A x y
  constructor
  · rintro ⟨_, _, hx, hy⟩ eq
    exact hy.2 (hx.1.trans eq)
  · intro diff
    exact ⟨x, y, ⟨rfl, Ne.symm diff⟩, rfl, diff⟩

def Together (p q : A → A → A → Prop) (x y : A) :=
  ∃ f c, p x f c ∧ q y f c

/-- §6.3, pp. 124–125. The inference uses the centered reading of desires to act. The
alternative on p. 124 incorporates the names into the contents themselves. On that reading
moving the center need not change the eater. -/
theorem shifting_the_eaters :
    ∀ (A : Type) (x y : A), x ≠ y → (Together Whole Whole x x) ∧ ¬Together Whole Whole x y ∧
      ¬Together FrostingOnly CakeOnly x x ∧ (Together FrostingOnly CakeOnly x y) := by
  intro A x y diff
  exact ⟨(whole_cupcake A x x).mpr rfl,
    fun fit => diff ((whole_cupcake A x y).mp fit),
    fun fit => (frosting_only_and_cake_only A x x).mp fit rfl,
    (frosting_only_and_cake_only A x y).mpr diff⟩

/-! Chapter 6, §§6.4–6.6, book pp. 125–131 (PDF 139–145). -/

/-- §6.4, p. 125. The two centered contents concern the agent at the point of evaluation. At
the same time Andy can be eating a sandwich and David can be doing something else. -/
theorem sandwiches_at_two_centers :
    ∀ (A : Type) (eats : A → Prop) (andy david : A), (eats andy) → ¬eats david → (∃ (x y : A), x ≠
      y ∧ (eats x) ∧ ¬eats y) ∧ ¬(∃ (z : A), (eats z) ∧ ¬eats z) := by
  intro A eats andy david yes no
  constructor
  · exact ⟨andy, david, fun eq => no (eq ▸ yes), yes, no⟩
  · rintro ⟨_, h, k⟩
    exact k h

/-- §6.4, p. 125. At three, the content that nobody was eating an hour ago concerns two.
Moving the first content to three permits joint truth. Returning it to Andy’s actual belief at
two makes joint accuracy impossible. -/
theorem earlier_hour_in_the_second_belief :
    ∀ (A : Type) (andy : A), (∃ (eats : A → Nat → Prop), (eats andy 3) ∧ (∀ (x : A), ¬eats x 2)) ∧
      ¬(∃ (eats : A → Nat → Prop), (eats andy 2) ∧ (∀ (x : A), ¬eats x 2)) := by
  intro A andy
  constructor
  · exact ⟨fun i t => i = andy ∧ t = 3, ⟨rfl, rfl⟩, fun _ h => (by decide : (2 : Nat) ≠ 3) h.2⟩
  · rintro ⟨_, yes, noneAtTwo⟩
    exact noneAtTwo andy yes

/-- §6.4, p. 126. On the proposed modal analysis any first attitude would preclude an
impossible second one. MacFarlane takes this as a reason to leave preclusion primitive. -/
theorem impossible_accuracy_in_every_circumstance :
    ∀ (W : Type) (b : W → Prop), ¬(∃ (w : W), (b w)) → (∀ (a : W → Prop), ¬(∃ (w : W), (a w) ∧ (b
      w))) := by
  intro W b impossible a joint
  obtain ⟨w, _, hb⟩ := joint
  exact impossible ⟨w, hb⟩

/-- §6.4, p. 126 n. 11. This is a consequence we draw from the properties suggested in note
11. Its force depends on what counts as a combination in the domain. The note does not say
that every combination is itself an eligible item for each rule. -/
theorem common_enlargement_of_precluding_attitudes :
    ∀ (A : Type) (precludes extendsByAdding : A → A → Prop), (∀ (x y : A), (precludes x y) →
      (precludes y x)) → (∀ (x : A), ¬precludes x x) → (∀ (x y z : A), (precludes x y) →
      (extendsByAdding z x) → (precludes z y)) → (∀ (x y : A), (precludes x y) → ¬(∃ (z : A),
      (extendsByAdding z x) ∧ (extendsByAdding z y))) := by
  intro A precludes enlarges symm irrefl mono x y apart h
  obtain ⟨z, left, right⟩ := h
  have zy := mono x y z apart left
  exact irrefl z (mono y z z (symm z y zy) right)

/-- §6.4, pp. 126–127. The belief that David had yesterday can be accurate even though its
content, evaluated with the current assessor as center, is false. The change can involve
person or time or both. -/
theorem davids_belief_yesterday :
    ∀ (A T : Type) (eats : A → T → Prop) (david assessor : A) (thenTime now : T), (eats david
      thenTime) → ¬eats assessor now → ¬(∀ (x y : A) (t s : T), (eats x t) ↔ (eats y s)) ∧ ¬(david
      = assessor ∧ thenTime = now) := by
  intro A T eats david assessor t now yes no
  constructor
  · exact fun fixed => no ((fixed david assessor t now).mp yes)
  · rintro ⟨rfl, rfl⟩
    exact no yes

/-- §6.4, p. 128. Jane’s belief concerns this world and June’s concerns the imagined world.
The proof checks the counts. MacFarlane is cautious about intuitions of disagreement between
the two. -/
theorem mars_in_two_circumstances :
    ∀ (W : Type) (moons : W → Nat) (here there : W), (moons here) = 2 → (moons there) = 1 → (∃ (w
      v : W), w ≠ v ∧ (moons w) = 2 ∧ (moons v) = 1) ∧ ¬(∃ (w : W), (moons w) = 2 ∧ (moons w) = 1) := by
  intro W moons here there two one
  have diff : (2 : Nat) ≠ 1 := by decide
  constructor
  · refine ⟨here, there, ?_, two, one⟩
    intro eq
    exact diff (two.symm.trans ((congrArg moons eq).trans one))
  · rintro ⟨w, a, b⟩
    exact diff (a.symm.trans b)

/-- §6.5, pp. 129–130. Objectivism gives the proposition that licorice is tasty a world
intension. Nonindexical contextualism and relativism both add taste. Each uses the world of
the utterance. Their different accounts of accuracy select the speaker’s and the assessor’s
taste respectively. -/
theorem three_accounts_of_licorice :
    ∀ (C W G : Type) (world : C → W) (taste : C → G) (plain : W → Prop) (tasty : W → G → Prop)
      (yum yuk : C), (world yum) = (world yuk) → (tasty ((world yum)) ((taste yum))) → ¬(tasty
      ((world yuk)) ((taste yuk))) → ¬((plain ((world yum))) ∧ ¬(plain ((world yuk)))) ∧ (∀ (a :
      C), ¬((tasty ((world yum)) ((taste a))) ∧ ¬(tasty ((world yuk)) ((taste a))))) ∧ (tasty
      ((world yuk)) ((taste yum))) ∧ ¬(tasty ((world yum)) ((taste yuk))) ∧ (taste yum) ≠ (taste
      yuk) := by
  intro C W G world taste plain tasty yum yuk same yes no
  have atYuk : tasty (world yuk) (taste yum) := same ▸ yes
  have atYum : ¬ tasty (world yum) (taste yuk) := same.symm ▸ no
  exact ⟨fun h => h.2 (same ▸ h.1),fun _ h => h.2 (same ▸ h.1),atYuk,atYum,fun e => no (e ▸ atYuk)⟩

/-- §6.6, pp. 130–131, (6)–(7). MacFarlane considers avowals of liking and hating licorice.
Even the contextualist can invoke practical noncotenability. A reply beginning with “No” and
the anaphoric expressions in (7) motivate the next step. -/
theorem avowals_about_licorice :
    ∀ (A : Type) (likes hates : A → Prop) (yum yuk : A), (likes yum) → (hates yuk) → (∀ (x : A),
      ¬((likes x) ∧ (hates x))) → (∃ (x y : A), (likes x) ∧ (hates y)) ∧ ¬(∃ (x : A), (likes x) ∧
      (hates x)) := by
  intro A likes hates yum yuk yes hate incompatible
  constructor
  · exact ⟨yum, yuk, yes, hate⟩
  · rintro ⟨x, h⟩
    exact incompatible x h

end PhilosophyLean.Assessment.Retraction

namespace PhilosophyLean.Assessment.Applications
variable {C W X F : Type}

/-- §6.6, p. 132. Nonindexical contextualism can assign incompatible contents to Yum's and
Yuk's beliefs. Their accuracy still turns on their respective tastes. The proof records this
last feature with one value for each use.
§§6.6–7, pp. 132–134. Under the relativist account a common assessment supplies one taste for
both parties. Evaluating each party reflexively instead permits both to comply with the rule
governing their original assertions. -/
theorem disagreement_quantifiers (likes : C → Prop) {y n : C}
    (yes : likes y) (no : ¬ likes n) :
    (∀ a, personal likes y a ∧ ¬personal likes n a) ∧
    (∀ a, ¬(assessed likes y a ∧ ¬assessed likes n a)) ∧
    (assessed likes y y ∧ ¬assessed likes n n) :=
  ⟨fun _ => ⟨yes,no⟩, divergent_accuracy likes yes no⟩

/-- §6.6, pp. 132–133. Yuk finds Yum's assertion inaccurate and tries to change her mind. The
argument does not assume that she will come to share his response to the flavor.
§§5.4, 6.6, pp. 108, 133. Yum considers her own standing assertion in light of her present
taste. If Yuk succeeds and the original flavor no longer pleases her, the retraction condition
is met. -/
theorem change_not_challenge (likes : C → Prop) {y n : C}
    (yes : likes y) (no : ¬likes n) :
    ¬assessed likes y n ∧ ¬Retraction.Required (assessed likes) True y y ∧
    (∀ now, Retraction.Required (assessed likes) True y now ↔ ¬ likes now) :=
  ⟨no, fun h => h.2 yes, fun _ => ⟨fun h => h.2, fun h => ⟨trivial,h⟩⟩⟩

def flavorVerdict (flavor : C → F) (favors : C → F → Prop) : Claim C :=
  fun u a => favors a (flavor u)

/-- §7.1.2, p. 145. One need only retain a liking for the original flavor to stand by the noon
assertion. Other aspects of the assessor's taste can change over the three hours. -/
theorem pasta (flavor : C → F) (favors : C → F → Prop) (u a : C)
    (old : favors a (flavor u)) (newer : ¬favors a (flavor a)) :
    ¬Retraction.Required (flavorVerdict flavor favors) True u a ∧
    ¬flavorVerdict flavor favors a a ∧ flavor u ≠ flavor a :=
  ⟨fun h => h.2 old, newer, fun e => newer (e ▸ old)⟩

/-- §7.2.8, p. 158, (13), (a)–(b). The inference from John’s judgment to his liking
presupposes the absence of an unexpected cognitive error. The speaker’s own commitment instead
follows from factivity and the evaluation of the bare predicate. This is the initial argument
MacFarlane attributes to Lasersohn before considering the epistemic force of “recognizes.” -/
theorem two_commitments_of_recognition :
    ∀ (C : Type) (likes : C → Prop) (john speaker : C) (recognizes takesTrue : Prop), (recognizes
      → takesTrue) → (takesTrue → (likes john)) → (recognizes → (assessed likes speaker speaker))
      → recognizes → (personal likes john speaker) ∧ (personal likes speaker speaker) := by
  intro C likes john speaker recognizes takes accept preference factive h
  exact ⟨preference (accept h),factive h⟩

/-- §7.2.9, pp. 160–162, (14)–(18). Each receives two cookies in MacFarlane’s example. This
derivation uses only the existence of a cookie for each person and the restriction on colors.
The adult’s counterexample is a child, every one of whose cookies is green. -/
theorem green_and_red_cookies :
    ∀ (P K : Type) (child adult : P → Prop) (green red : K → Prop) (gets likes : P → K → Prop), (∃
      (c : P), (child c)) → (∀ (x : P), (child x) ∨ (adult x)) → (∀ (x : P), ∃ (k : K), (gets x
      k)) → (∀ (x : P) (k : K), (gets x k) → ((child x) → (green k)) ∧ ((adult x) → (red k))) → (∀
      (x : P) (k : K), (child x) → (green k) → (likes x k)) → (∀ (x : P) (k : K), (adult x) →
      ((red k) → (likes x k)) ∧ ((green k) → ¬likes x k)) → (∀ (x : P), ∃ (k : K), (gets x k) ∧
      (likes x k)) ∧ (∀ (a : P), (adult a) → ¬(∀ (x : P), ∃ (k : K), (gets x k) ∧ (likes a k))) := by
  intro P K child adult green red gets likes hasChild groups received colors young grown
  constructor
  · intro x
    obtain ⟨k,h⟩ := received x
    refine ⟨k,h,?_⟩
    rcases groups x with c|a
    · exact young x k c ((colors x k h).1 c)
    · exact (grown x k a).1 ((colors x k h).2 a)
  · intro a older all
    obtain ⟨c,kid⟩ := hasChild
    obtain ⟨k,h,yes⟩ := all c
    exact (grown a k older).2 ((colors c k h).1 kid) yes

/-- §7.2.10, pp. 163–165, (19)–(22), (25)–(28). The one-year shift selects the earlier flavor
and leaves today's taste fixed. Judging (21) untrue on this basis agrees with finding the old
assertion of (27) inaccurate, the point illustrated by (28). -/
theorem constant_flavor (flavor : C → F) (favors : C → F → Prop) (u a : C)
    (same : flavor u = flavor a) (thenOk : favors u (flavor u))
    (nowNo : ¬favors a (flavor a)) :
    flavorVerdict flavor favors u u ∧ ¬flavorVerdict flavor favors u a ∧
    Retraction.Required (flavorVerdict flavor favors) True u a := by
  have neg : ¬flavorVerdict flavor favors u a := fun h => nowNo (same ▸ (show favors a (flavor u) from h))
  exact ⟨thenOk,neg,trivial,neg⟩

/-- §7.3.1, pp. 168–169, (33)–(35), n. 27. Footnote 27 distinguishes Blackburn’s approval
clause from MacFarlane’s suggested alternative. The two implications have separate hypotheses.
Refusal of (35) is represented as absence of the corresponding disapproval. -/
theorem blackburn_on_gambling :
    ∀ (S : Type) (againstGambling againstHelping approved disapproved : S → Prop) (own : S),
      (againstGambling own) → ¬againstHelping own → ((∀ (s : S), ((againstGambling s) →
      (againstHelping s)) → (approved s)) → (∀ (s : S), ((againstGambling s) → (againstHelping s))
      → (approved s) ∧ s ≠ own)) ∧ ((∀ (s : S), (againstGambling s) ∧ ¬againstHelping s →
      (disapproved s)) → (disapproved own)) := by
  intro S against help approve reject own first refuses
  refine ⟨fun endorsement s link => ⟨endorsement s link, ?_⟩, fun exclusion => exclusion own ⟨first, refuses⟩⟩
  intro same
  cases same
  exact refuses (link first)

/-- §7.3.3, pp. 173–174. The same considerations settle two questions in first-person
deliberation. The first premise is the relativist normative link. The possibility of Alex’s
response is MacFarlane’s psychological judgment, not a consequence of that link. -/
theorem alex_has_reason_to_believe :
    ∀ (A : Type) (likes oughtBelieve believes : A → Prop) (alex : A), (∀ (a : A), (oughtBelieve a)
      ↔ (likes a)) → (likes alex) → ¬believes alex → (oughtBelieve alex) ∧ ¬(∀ (a : A), (believes
      a) ↔ (likes a)) ∧ ¬(∀ (a : A), (oughtBelieve a) → (believes a)) := by
  intro A likes ought believes alex norm yes no
  have reason := (norm alex).mpr yes
  exact ⟨reason,fun identity => no ((identity alex).mpr yes),fun compliant => no (compliant alex reason)⟩

/-- Ch. 8, pp. 176–178, Closure, cf. pp. 188–189. Closure on p. 177 is about what one could
come to know. The assumption about an available route represents the deductive force of an
obvious implication. The alternatives and the evidence for ruling them out remain fixed
throughout the inference. -/
theorem knowledge_without_further_investigation :
    ∀ (W D : Type) (p q : W → Prop) (actual : W) (believesP : Prop) (ruled relevant : W → Prop)
      (available believesQ : D → Prop), (∀ (w : W), (p w) → (q w)) → ((knows p actual believesP
      ruled relevant) → (∃ (d : D), (available d) ∧ (believesQ d))) → ((knows p actual believesP
      ruled relevant) → (∃ (d : D), (available d) ∧ (knows q actual ((believesQ d)) ruled
      relevant))) ∧ (¬(∃ (d : D), (available d) ∧ (knows q actual ((believesQ d)) ruled relevant))
      → ¬knows p actual believesP ruled relevant) := by
  intro W D p q actual belief ruled relevant available believesQ implication deduction
  have transfer (hp : knows p actual belief ruled relevant) : ∃ d, available d ∧ knows q actual (believesQ d) ruled relevant := by
    obtain ⟨d,route,b⟩ := deduction hp
    exact ⟨d,route,implication actual hp.1,b,fun w live no => hp.2.2 w live (fun pw => no (implication w pw))⟩
  exact ⟨transfer,fun impossible hp => impossible (transfer hp)⟩

/-- Ch. 8, pp. 176–178, (1)–(2), cf. §8.3, pp. 188–189. Having the money entails that the
relevant theft did not occur. Taking (1) in context A and (2) in B gives the appearance of a
violation of Closure. Under B the possibility of theft bears on both attributions. -/
theorem standards_shift (p q : W → Prop) (w : W) (r s t : W → Prop)
    (pKnow : knows p w True r s) (pq : ∀ x, p x → q x)
    (fresh : ∃ x, t x ∧ ¬q x ∧ ¬r x) :
    knows q w True r s ∧ ¬knows p w True r t ∧ ¬knows q w True r t := by
  have transfer (u : W → Prop) (hp : knows p w True r u) : knows q w True r u :=
    ⟨pq w hp.1,trivial,fun x hx nq => hp.2.2 x hx (fun yes => nq (pq x yes))⟩
  have hq := transfer s pKnow
  have nq := (new_alternative hq fresh).2
  exact ⟨hq,fun hp => nq (transfer t hp),nq⟩

/-- §8.4.1, pp. 190–192, (10)–(12), n. 12. Sam's evidence is the evidence he had yesterday.
Evaluating a fresh claim today and assessing the accuracy of his original assertion select
different uses. Under nonindexical contextualism those uses determine different standards. -/
theorem sam (p : W → Prop) (w : W) (r : W → Prop) (std : C → W → Prop) (u a : C)
    (k : knows p w True r (std u)) (fresh : ∃ x, std a x ∧ ¬p x ∧ ¬r x) :
    let verdict : Claim C := fun _ j => knows p w True r (std j)
    ¬ TruthNorms.reflexiveProjection verdict a a ∧
    Retraction.Required verdict True u a ∧
    ¬Retraction.Required (TruthNorms.reflexiveProjection verdict) True u a := by
  have neg := (new_alternative k fresh).2
  exact ⟨neg,⟨trivial,neg⟩,fun h => h.2 k⟩

/-- One speaker ascribes knowledge to Sam and the other explicitly denies it. -/
def oppositeAnswers {P : Type} (grants denies : P → Prop) (x y : P) :=
  (grants x ∧ denies y) ∨ (denies x ∧ grants y)

/-- §8.4.2, pp. 192–194, A1–C2. A2, B2 and C2 concern endorsement of standards. A1, B1 and C1
concern whether Sam’s true belief meets those standards. The relation derived here compares
explicit affirmative and negative answers about Sam’s knowledge in this exchange. Endorsement
of conflicting standards remains a separate respect in which Alex and Candace disagree. -/
theorem alex_beth_and_candace :
    ∀ (P S : Type) (standard : P → S) (clash : S → S → Prop) (grants denies : P → Prop) (alex beth
      candace : P), (standard beth) = (standard candace) → (clash ((standard alex)) ((standard
      beth))) → (denies alex) → (grants beth) → (denies candace) → (∀ (x : P), (denies x) →
      ¬grants x) → (clash ((standard alex)) ((standard candace))) ∧ (oppositeAnswers grants denies
      alex beth) ∧ ¬oppositeAnswers grants denies alex candace ∧ ¬(∃ (d : S → S → Prop), ∀ (x y :
      P), (d ((standard x)) ((standard y))) ↔ (oppositeAnswers grants denies x y)) := by
  intro P S standard clash grants denies alex beth candace same conflict a b c consistent
  have ab : oppositeAnswers grants denies alex beth := Or.inr ⟨a,b⟩
  have ac : ¬oppositeAnswers grants denies alex candace := by
    rintro (⟨yes,_⟩|⟨_,yes⟩)
    · exact consistent alex a yes
    · exact consistent candace c yes
  refine ⟨same ▸ conflict,ab,ac,?_⟩
  rintro ⟨d,model⟩
  have h := (model alex beth).mpr ab
  rw [same] at h
  exact ac ((model alex candace).mp h)

def knowledgeAt (p : (W → Prop) → W → Prop) (spot : C → W) (bel : C → C → Prop)
    (ruled : C → W → Prop) (std : C → W → Prop) : Claim C :=
  fun u a => knows (p (std a)) (spot u) (bel u a) (ruled u) (std a)

/-- §§8.3, 8.5, pp. 188–189, 194–195. Factivity follows by retaining the actual point and the
set of relevant alternatives fixed by this pair. A complement containing another knowledge
attribution uses those same alternatives. -/
theorem factivity_all_pairs (p : (W → Prop) → W → Prop) (spot : C → W) (bel : C → C → Prop)
    (ruled : C → W → Prop) (std : C → W → Prop) :
    absolute (knowledgeAt p spot bel ruled std) (fun u a => p (std a) (spot u)) :=
  fun _ _ h => h.1

/-- §8.5, pp. 195–196. Here p stands for John's knowing the proposition at issue. Factivity
applied to John's knowledge that he knows and Hannah's knowledge that he does not know yields
the opposed consequences. Their respective compliance with the reflexive norm is assessed
separately. -/
theorem no_neutral_observer (p j h : C → Prop)
    (jf : ∀ a, j a → p a) (hf : ∀ a, h a → ¬p a) :
    ¬∃ a, j a ∧ h a := by
  rintro ⟨a,hj,hh⟩
  exact hf a hh (jf a hj)

/-- §8.6, pp. 196–200, (15)–(20). John says “We both know.” Monadic truth in (16) tracks this
joint attribution. The technical report (17) fixes Low. For (18) the proof changes worlds
while retaining High and assumes the same relevant counterpossibility remains unexcluded
there. In (19)–(20) Hannah speaks about John alone. -/
theorem bob_hannah_and_the_moon_landing :
    ∀ (W : Type) (landing johnBelieves bobBelieves : W → Prop) (johnRules bobRules : W → W → Prop)
      (actual supposition staged : W) (low high lower : W → Prop), (knows landing actual
      ((johnBelieves actual)) ((johnRules actual)) low) → (knows landing actual ((bobBelieves
      actual)) ((bobRules actual)) low) → (high staged) → ¬landing staged → ¬johnRules actual
      staged → ¬johnRules supposition staged → (knows landing actual ((johnBelieves actual))
      ((johnRules actual)) lower) → (let john : W → (W → Prop) → Prop := fun (w : W) (s : W →
      Prop) => (knows landing w ((johnBelieves w)) ((johnRules w)) s); let both : W → (W → Prop) →
      Prop := fun (w : W) (s : W → Prop) => (john w s) ∧ (knows landing w ((bobBelieves w))
      ((bobRules w)) s); let denial : (Claim (W → Prop)) := fun (_u s : W → Prop) => (¬john actual
      s); ¬(TruthNorms.monadicTrue ((assessed ((both actual)))) low high) ∧ (fixedReport
      ((assessed ((both actual)))) low high) ∧ ¬both supposition high ∧ ¬(Retraction.Required
      denial True high high) ∧ (Retraction.Required denial True high lower)) := by
  intro W landing jb bb je be w supposition staged low high lower j b live fake no still again
  have miss := (new_alternative j (high:=high) ⟨staged,live,fake,no⟩).2
  have missedThere : ¬knows landing supposition (jb supposition) (je supposition) high :=
    fun h => still (h.2.2 staged live fake)
  exact ⟨fun h => miss h.1,⟨j,b⟩,fun h => missedThere h.1,
    fun h => h.2 miss,⟨trivial,fun denied => denied again⟩⟩

def access (trace : W → Nat → X) (t : Nat) (w v : W) :=
  ∀ d, d ≤ t → trace w d = trace v d

/-- §§9.1.1–4, pp. 202–204. A record at each time stands for the domain and all atomic
extensions then. The formalization restricts the book's linearly ordered times to a sequence
indexed by natural numbers. -/
theorem history_equivalence (trace : W → Nat → X) (s t : Nat) (h : s ≤ t) :
    Equivalence (access trace t) ∧
    ∀ w v, access trace t w v → access trace s w v :=
  ⟨⟨fun _ _ _ => rfl,fun a _ hd => (a _ hd).symm,
    fun a b _ hd => (a _ hd).trans (b _ hd)⟩,
    fun _ _ a d hd => a d (Nat.le_trans hd h)⟩

def allAt (s p : W → Prop) := ∀ v, s v → p v

/-- §9.5, pp. 215–217, (12)–(19). For the Peircean “Tomorrow,” the outer negation in (15) is
true and the inner negation in (16) leaves the whole sentence false. Evaluating the
disjunction within each history preserves excluded middle. -/
theorem peirce_scope (s p : W → Prop) (yes : ∃ w, s w ∧ p w) (no : ∃ w, s w ∧ ¬p w) :
    ¬allAt s p ∧ ¬allAt s (fun w => ¬p w) ∧ allAt s (fun w => p w ∨ ¬p w) := by
  obtain ⟨a,sa,pa⟩ := yes
  obtain ⟨b,sb,np⟩ := no
  exact ⟨fun h => np (h b sb),fun h => h a sa pa,fun v _ => Classical.em (p v)⟩

/-- §9.6, pp. 220–221, (25)–(26). When wind and sunshine are independent future contingents,
(25) can fail on a sunny, windless day while (26) is exhaustive. The same pair of input values
cannot distinguish them. -/
theorem truth_table_limit (i t : X) (d : i ≠ t) (combine : X → X → X)
    (wind sun noSun : X) (a : wind = i) (b : sun = i) (c : noSun = i) :
    ¬(combine wind noSun = i ∧ combine sun noSun = t) := by
  rw [a,b,c]
  exact fun h => d (h.1.symm.trans h.2)

inductive Branch where
  | rain | sun₁ | sun₂
  deriving DecidableEq

def monday (_ : Branch) := True
def sunnyCase (w : Branch) := w ≠ .rain
def rainyCase (w : Branch) := w = .rain

/-- §§9.4.2, 9.7.1, 9.8.1–2, pp. 210, 223, 226–228, fig. 9.1. Figure 9.1 depicts one rainy
continuation and two sunny ones, the latter identified together on p. 223. The proof applies
the rule on p. 226 to these same branches. -/
theorem jake_branches :
    allAt (horizons monday sunnyCase) sunnyCase ∧
    allAt (horizons monday rainyCase) (fun w => ¬sunnyCase w) ∧
    ¬allAt monday sunnyCase ∧
    ¬∃ w, (sunnyCase w ↔ allAt sunnyCase sunnyCase) ∧
      (sunnyCase w ↔ allAt rainyCase sunnyCase) := by
  have s : narrows monday sunnyCase :=
    ⟨fun _ _ => trivial,.rain,trivial,fun h => h rfl⟩
  have r : narrows monday rainyCase :=
    ⟨fun _ _ => trivial,.sun₁,trivial,by intro h; cases h⟩
  have pos := future_settled s (fun _ h => h) ⟨.rain,trivial,fun h => h rfl⟩
  refine ⟨pos.1,?_,pos.2,?_⟩
  · intro w hw hs
    exact hw.elim (fun z => hs z.2) (fun z => z.1 r)
  · rintro ⟨_,yes,no⟩
    exact no.mp (yes.mpr (fun _ h => h)) .rain rfl rfl

/-- §9.8.1, pp. 226–227. With histories on separated branches, the assessment set does not
strictly narrow the set of use. The second clause therefore retains the original histories.
This consequence clarifies the role of “otherwise.” -/
theorem disjoint_not_intersection (s t : W → Prop) (ss : ∃ w, s w) (tt : ∃ w, t w)
    (disj : ∀ w, s w → ¬t w) :
    allAt (update s t) (fun _ => False) ∧ ¬allAt (horizons s t) (fun _ => False) := by
  obtain ⟨a,sa⟩ := ss
  obtain ⟨b,tb⟩ := tt
  exact ⟨fun w h => disj w h.1 h.2,fun h =>
      h a (.inr ⟨fun n => disj b (n.1 b tb) tb,sa⟩)⟩

def settledAt (s p : W → Prop) : W → Prop := fun _ => allAt s p

/-- §9.8.3, pp. 229–230, (40)–(43). Each history at the node shares the same alternatives
there. A consequence preserving truth over all those histories cannot simply be applied within
a single branch of the proposed proof by cases. -/
theorem cases_rule_limit (s p : W → Prop) (yes : ∃ w, s w ∧ p w)
    (no : ∃ w, s w ∧ ¬p w) :
    (∀ q, allAt s q ↔ allAt s (settledAt s q)) ∧
    allAt s (fun w => p w ∨ ¬p w) ∧
    ¬allAt s (fun w => settledAt s p w ∨ settledAt s (fun v => ¬p v) w) := by
  obtain ⟨hp,hn,hem⟩ := peirce_scope s p yes no
  obtain ⟨w,hw,_⟩ := yes
  exact ⟨fun _ => ⟨fun h _ _ => h,fun h => h w hw⟩,hem,fun h => (h w hw).elim hp hn⟩

/-- §9.10, pp. 233–236, Monadic Truth and Credence, Negative Belief and Credence. Page 235
gives two principles governing credence. Recognizing failure of truth at the present context
is an attitude supplied separately from that failure. Transparency connects monadic untruth
with the negation. The last variable stands for the obligation to have very low credence in
heads. -/
theorem outright_belief_and_credence_in_heads :
    ∀ (W : Type) (s heads : W → Prop) (believes takesUntrue : (W → Prop) → Prop) (takesUntrueHere
      : (W → Prop) → (W → Prop) → Prop), (∃ (w : W), (s w) ∧ (heads w)) → (∃ (w : W), (s w) ∧
      ¬heads w) → (∀ (p : W → Prop), (believes p) → (allAt s p)) → ((takesUntrue heads) ↔
      (believes (fun (w : W) => ¬heads w))) → (takesUntrueHere s heads) → ¬allAt s heads ∧ ¬(allAt
      s (fun (w : W) => ¬heads w)) ∧ ¬believes heads ∧ ¬(believes (fun (w : W) => ¬heads w)) ∧
      ¬takesUntrue heads ∧ (∀ (oughtLow : Prop), ((takesUntrue heads) → oughtLow) ∧
      (((takesUntrueHere s heads) → oughtLow) ↔ oughtLow)) := by
  intro W s heads believes takesUntrue relative yes no norm transparent sees
  obtain ⟨a,sa,head⟩ := yes
  obtain ⟨b,sb,tail⟩ := no
  have h : ¬allAt s heads := fun all => tail (all b sb)
  have n : ¬allAt s (fun w => ¬heads w) := fun all => all a sa head
  have stop : ¬believes (fun w => ¬heads w) := fun e => n (norm _ e)
  have monadic : ¬takesUntrue heads := fun e => stop (transparent.mp e)
  exact ⟨h,n,fun e => h (norm _ e),stop,monadic,
    fun _ => ⟨fun e => (monadic e).elim,fun k => k sees,fun l _ => l⟩⟩

/-- §10.2.1, pp. 243–245, Eavesdropping, n. 5. For any such group, a world open to it must be
open to each listener. Apply this to the person overhearing the conversation. The argument
does not need the converse, or a full theory of group knowledge. -/
theorem joe_and_the_eavesdropper :
    ∀ (A W : Type) (hears : A → Prop) (openTo : A → W → Prop) (sally china visa : W → Prop)
      (listener : A), (might sally china) → (hears listener) → (∀ (w : W), (openTo listener w) →
      ¬visa w) → (∀ (w : W), (china w) → (visa w)) → (might sally china) ∧ ¬(∀ (a : A), (hears a)
      → (might ((openTo a)) china)) ∧ (∀ (group : W → Prop), (∀ (a : A), (hears a) → (∀ (w : W),
      (group w) → (openTo a w))) → ¬might group china) := by
  intro A W hears info sally china visa listener openS heard noVisa needVisa
  have rulesOut : ¬might (info listener) china :=
    fun ⟨w,hw,hc⟩ => noVisa w hw (needVisa w hc)
  exact ⟨openS,fun h => rulesOut (h listener heard),
    fun _ sub ⟨w,hw,hc⟩ => rulesOut ⟨w,sub listener heard w hw,hc⟩⟩

/-- §10.4.3, pp. 258–260, (27)–(28), nn. 14–16. In (28) the report about her former
information can explain why she made the original claim. If it was itself all she asserted,
she can stand by it. These are interpretations of her words, not a decision about what Alex
intended. -/
theorem alex_and_the_keys :
    ∀ (W : Type) (before inDrawer : W → Prop), (might before inDrawer) → (let possible : (Claim (W
      → Prop)) := (assessed (fun (i : W → Prop) => (might i inDrawer))); let after : W → Prop :=
      (update before (fun (w : W) => ¬inDrawer w)); (possible before before) ∧
      (Retraction.Required possible True before after) ∧ (fixedReport possible before after) ∧
      ¬(Retraction.Required ((fixedReport possible)) True before after)) := by
  intro W before keys h
  exact ⟨h,⟨trivial,(eliminate_possibility h).2⟩,h,fun r => r.2 h⟩

/-- §§10.4.4, 10.5.1–2, pp. 260–264, (29). The speaker forgets whether X was proved or
refuted. Assessing yesterday's assertion and pursuing the present inquiry can make different
bodies of information relevant. The result describes what each supports. -/
theorem forgotten (before now p : W → Prop) (old : allAt before p)
    (doubt : might now (fun w => ¬p w)) :
    allAt before p ∧ ¬allAt now p ∧ ∃ w, now w ∧ ¬before w := by
  obtain ⟨w,hw,np⟩ := doubt
  exact ⟨old,fun h => np (h w hw),w,hw,fun b => np (old w b)⟩

abbrev Sentence (W : Type) := (W → Prop) → W → Prop
def accept (φ : Sentence W) (i : W → Prop) := allAt i (φ i)
def fact (p : W → Prop) : Sentence W := fun _ => p
def possibleAt (φ : Sentence W) : Sentence W := fun i _ => might i (φ i)
def fak (info : W → W → Prop) (φ : Sentence W) : Sentence W :=
  fun _ w => might (info w) (φ (info w))

/-- §§10.5.2–3, pp. 264–265, (30)–(31). The information state stays fixed throughout. The
second equivalence uses classical reasoning to extract a counterexample to a universal claim. -/
theorem modal_duals (i p : W → Prop) :
    (¬might i p ↔ allAt i (fun w => ¬p w)) ∧
    (¬allAt i p ↔ might i (fun w => ¬p w)) := by
  constructor
  · exact ⟨fun n w h hp => n ⟨w,h,hp⟩,fun h ⟨w,hw,hp⟩ => h w hw hp⟩
  · constructor
    · intro n
      apply Classical.byContradiction
      intro no
      exact n (fun w h => Classical.byContradiction (fun np => no ⟨w,h,np⟩))
    · exact fun ⟨w,hw,np⟩ h => np (h w hw)

/-- §10.5.4, pp. 265–266, FAK, (34)–(35), n. 20. Once the designated individual's information
is selected at the evaluation world, both quantifiers range over it. The same witness can be
used twice, even for an information-sensitive φ. With no worlds left both sides fail. -/
theorem fak_absorbs_might (info : W → W → Prop) (φ : Sentence W) (i : W → Prop) (w : W) :
    fak info (possibleAt φ) i w ↔ fak info φ i w := by
  constructor
  · rintro ⟨_,_,hp⟩
    exact hp
  · rintro ⟨v,hv,hp⟩
    exact ⟨v,hv,v,hv,hp⟩

/-- §10.5.4, pp. 265–266, FAK, (34)–(35), n. 20. The last two terms use acceptance to
implement “every possible world” in the prose on p. 265. The displayed clause and n. 20 use
“some”. The equivalence on p. 266 supports the displayed clause. -/
theorem rain_and_the_quantifier_in_fak :
    ∀ (W : Type) (info : W → W → Prop) (rain i : W → Prop) (w : W), (might ((info w)) rain) →
      (might ((info w)) (fun (v : W) => ¬rain v)) → (fak info ((fact rain)) i w) ∧ (fak info
      ((possibleAt ((fact rain)))) i w) ∧ ¬(accept ((fact rain)) ((info w))) ∧ (accept
      ((possibleAt ((fact rain)))) ((info w))) := by
  intro W info rain i w wet dry
  obtain ⟨v,hv,no⟩ := dry
  exact ⟨wet,(fak_absorbs_might info (fact rain) i w).mpr wet,
    fun h => no (h v hv),fun _ _ => wet⟩

def within (i j : W → Prop) := ∀ w, i w → j w
def largestAllowed (i : W → Prop) (φ : Sentence W) (j : W → Prop) :=
  within j i ∧ accept φ j ∧ ∀ k, within j k → within k i → accept φ k → within k j
def indicative (φ ψ : Sentence W) : Sentence W :=
  fun i _ => ∀ j, largestAllowed i φ j → accept ψ j

/-- §10.5.5, pp. 269–270, figs. 10.1–2, n. 25. Take maximality within the original
information, as in the figures and note 25. Every admissible subset is contained in this
intersection, which itself accepts the antecedent. The general rule allows multiple maximal
subsets. -/
theorem factual_update (i p : W → Prop) (ψ : Sentence W) (w : W) :
    indicative (fact p) ψ i w ↔ accept ψ (update i p) := by
  constructor
  · intro h
    exact h _ ⟨fun _ x => x.1,fun _ x => x.2,fun _ _ si ap _ x => ⟨si _ x,ap _ x⟩⟩
  · intro h j hj
    have sub : within j (update i p) := fun v x => ⟨hj.1 v x,hj.2.1 v x⟩
    have rev : within (update i p) j :=
      hj.2.2 _ sub (fun _ x => x.1) (fun _ x => x.2)
    have e : j = update i p := funext (fun v => propext ⟨sub v,rev v⟩)
    exact e.symm ▸ h

def impossibleAt (p : W → Prop) : Sentence W := fun i _ => ¬might i p

/-- §10.5.5, pp. 267–270, (36)–(38), figs. 10.1–2. The supposition that Joe is in China leaves
Shanghai and Beijing in the illustration. The consequent uses that narrowed range. The proof
needs only the stated facts about the two locations. -/
theorem boston_china (i china boston : W → Prop) (c : might i china)
    (b : might i boston) (apart : ∀ w, china w → ¬boston w) :
    might i china ∧ might i boston ∧ ¬accept (impossibleAt boston) i ∧
    accept (indicative (fact china) (impossibleAt boston)) i := by
  obtain ⟨v,hv,_⟩ := c
  refine ⟨⟨v,hv,by assumption⟩,b,fun h => h v hv b,?_⟩
  intro w _
  refine (factual_update i china (impossibleAt boston) w).mpr ?_
  rintro _ _ ⟨x,hx,hb⟩
  exact apart x hx.2 hb

/-- §§10.3.3, 10.5.5, pp. 253, 269–271, (43)–(45). If a nonempty state accepted (45), some
world in it would put Joe outside Boston though he was in Boston throughout. MacFarlane
invokes the presupposition carried by the indicative to explain the infelicity of (43) and
(44). -/
theorem yalcin (p i : W → Prop) :
    accept (fun j w => p w ∧ might j (fun v => ¬p v)) i ↔ ∀ w, ¬i w := by
  constructor
  · intro h w hw
    obtain ⟨v,hv,nv⟩ := (h w hw).2
    exact nv (h v hv).1
  · exact fun h w hw => (h w hw).elim

/-- §§10.3.3, 10.5.5, pp. 252, 271, (19), n. 26. Any rainy world in the initial state would
survive the supposition of rain. In that world the streets would have to be dry by the second
premise and not dry by the first. This is preservation of acceptance in (19). -/
theorem dry_streets (i rain dry : W → Prop)
    (h : accept (indicative (fact rain) (fact (fun w => ¬dry w))) i)
    (d : allAt i dry) : allAt i (fun w => ¬rain w) := by
  intro w hw rw
  exact (factual_update i rain _ w).mp (h w hw) w ⟨hw,rw⟩ (d w hw)

/-- §§10.3.3, 10.5.5, pp. 252–253, 271, (20). The dry world supplies the rainless possibility
mentioned on p. 271. To establish failure of acceptance of the conclusion, we also keep a
rainy world open. Restriction to rain eliminates every dry world without eliminating dry
streets from the original information. -/
theorem rain_and_possibly_dry_streets :
    ∀ (W : Type) (i rain dry : W → Prop), (might i rain) → (might i dry) → (∀ (w : W), (i w) →
      (rain w) → ¬dry w) → (accept ((indicative ((fact rain)) ((impossibleAt dry)))) i) ∧ (accept
      ((possibleAt ((fact dry)))) i) ∧ (might i (fun (w : W) => ¬rain w)) ∧ ¬(allAt i (fun (w : W)
      => ¬rain w)) := by
  intro W i rain dry wet streets separate
  obtain ⟨v,hv,hvDry⟩ := streets
  obtain ⟨r,hr,hrRain⟩ := wet
  refine ⟨?_,fun _ _ => ⟨v,hv,hvDry⟩,⟨v,hv,fun h => separate v hv h hvDry⟩,fun h => h r hr hrRain⟩
  intro w _
  apply (factual_update i rain (impossibleAt dry) w).mpr
  rintro _ _ ⟨x,hx,hd⟩
  exact separate x hx.1 hx.2 hd

/-- §10.5.7, pp. 276–277, (59)–(62). In (61)–(62) the complement of “realizes” includes an
embedded possibility under FAK. The preceding absorption result evaluates it. MacFarlane
proposes this content for (59)–(60) as well, taking the conversation to make the qualification
recoverable. -/
theorem blofelds_information_about_bond :
    ∀ (W : Type) (blofeld : W → W → Prop) (leiter london zurich : W → Prop) (w : W), (might
      ((blofeld w)) zurich) → (allAt leiter london) → (∀ (v : W), (london v) → ¬zurich v) → (∀ (i
      : W → Prop), (fak blofeld ((possibleAt ((fact zurich)))) i w)) ∧ ¬(possibleAt ((fact
      zurich)) leiter w) ∧ (∃ (v : W), (blofeld w v) ∧ ¬leiter v) := by
  intro W blofeld leiter london zurich w there here separate
  have out : ∀ v, leiter v → ¬zurich v := fun v h => separate v (here v h)
  refine ⟨fun i => (fak_absorbs_might blofeld (fact zurich) i w).mpr there,?_,?_⟩
  · rintro ⟨v,inView,swiss⟩
    exact out v inView swiss
  · obtain ⟨v,live,swiss⟩ := there
    exact ⟨v,live,fun l => out v l swiss⟩

/-- §10.6, pp. 277–279, (63), nn. 32–33. The content of the that-clause supplies the
existential witness. The inference in (63) uses this role for the complement. The
psychological account of believing a possibility is a further issue on pp. 278–279. -/
theorem something_true (believes : Sentence W → Prop) (rain : W → Prop)
    (i : W → Prop) (w : W) (wet : might i rain) (b : believes (possibleAt (fact rain))) :
    ∃ φ, believes φ ∧ φ i w := ⟨_,b,wet⟩

/-- §§11.1.2–3, pp. 282–284, Objective Ought. MacFarlane takes the risk to the child to
warrant throwing all three away. The proof compares this judgment with the proposed response
to uncertainty on p. 283. The bound quantifies “highly probable” using a common denominator,
monotonicity and the union bound, without assuming independence. -/
theorem the_three_rubber_duckies :
    ∀ (W A : Type) (mass : (W → Prop) → Nat) (u : Nat) (first second third : W → Prop) (objective
      : A → W → Prop) (deliberative : A → Prop) (keepAll throwAll : A), 0 < u → (mass (fun (_w :
      W) => True)) = 100 * u → (mass first) = u → (mass second) = u → (mass third) = u → (∀ (p q :
      W → Prop), (∀ (w : W), (p w) → (q w)) → (mass p) ≤ (mass q)) → (∀ (p q : W → Prop), (mass
      (fun (w : W) => (p w) ∨ (q w))) ≤ (mass p) + (mass q)) → (∀ (w : W), (first w) ∨ (second w)
      ∨ (third w) ∨ (objective keepAll w)) → (∀ (w : W), (objective throwAll w) → (first w) ∧
      (second w) ∧ (third w)) → (deliberative throwAll) → 97 * u ≤ (mass ((objective keepAll))) ∧
      (mass ((objective throwAll))) < (mass ((objective keepAll))) ∧ ¬(∀ (a : A), (deliberative a)
      → (∀ (b : A), (mass ((objective b))) ≤ (mass ((objective a))))) := by
  intro W A mass u a b c objective deliberate keep discard positive total first second third mono union cover toxic throw
  let leak := fun w => a w ∨ b w ∨ c w
  have risk : mass leak ≤ 3 * u := by
    have upper := Nat.le_trans (union a (fun w => b w ∨ c w)) (Nat.add_le_add_left (union b c) (mass a))
    rw [first,second,third,← Nat.add_assoc] at upper
    rw [Nat.succ_mul,Nat.succ_mul,Nat.one_mul]
    exact upper
  have whole : 100 * u ≤ 3 * u + mass (objective keep) := by
    rw [← total]
    have h : ∀ w, True → leak w ∨ objective keep w := by
      intro w _
      rcases cover w with ha | hb | hc | hk
      · exact .inl (Or.inl ha)
      · exact .inl (Or.inr (.inl hb))
      · exact .inl (Or.inr (.inr hc))
      · exact .inr hk
    exact Nat.le_trans (mono _ _ h) (Nat.le_trans (union leak _) (Nat.add_le_add_right risk _))
  have lower : 97 * u ≤ mass (objective keep) := by
    have e : 100 * u = 3 * u + 97 * u := Nat.add_mul 3 97 u
    rw [e] at whole
    exact Nat.le_of_add_le_add_left whole
  have upper : mass (objective discard) ≤ u :=
    Nat.le_trans (mono _ a (fun w h => (toxic w h).1)) (Nat.le_of_eq first)
  have gap : u < 97 * u := by
    have step := Nat.mul_lt_mul_of_pos_right (show 1 < 97 by decide) positive
    rw [Nat.one_mul] at step
    exact step
  have less := Nat.lt_of_le_of_lt upper (Nat.lt_of_lt_of_le gap lower)
  exact ⟨lower,less,fun h => (Nat.not_le_of_lt less) (h discard throw keep)⟩

/-- §§11.1.1, 11.1.3, 11.2–3, pp. 281–286. The adviser knows the horse will be drugged. The
advice and the subsequent disclosure are distinct. Reassessment at the bettor’s later context
uses the newly acquired information. The two prescriptions are taken to be incompatible at any
one assessment. -/
theorem advice_about_blue_blazer :
    ∀ (C : Type) (backBlue avoidBlue : C → Prop) (bettor adviser informed : C), (∀ (c : C),
      (avoidBlue c) → ¬backBlue c) → (backBlue bettor) → (avoidBlue adviser) → (avoidBlue
      informed) → (∀ (a : C), (personal backBlue bettor a) ∧ (personal avoidBlue adviser a)) ∧ (∀
      (a : C), ¬((assessed backBlue bettor a) ∧ (assessed avoidBlue adviser a))) ∧ (assessed
      backBlue bettor bettor) ∧ (assessed avoidBlue adviser adviser) ∧ (assessed avoidBlue adviser
      informed) ∧ (Retraction.Required ((assessed backBlue)) True bettor informed) := by
  intro C bet avoid early adviser later opposed yes warning learned
  exact ⟨fun _ => ⟨yes,warning⟩,fun c h => opposed c h.2 h.1,
    yes,warning,learned,trivial,opposed later learned⟩

variable {A : Type}

/-- §11.4, pp. 289–291, n. 10. Every optimal choice requires x, so each also requires y. The
agent need not be able to choose y directly. Note 10 identifies this principle as a point of
disagreement with Kolodny. -/
theorem inherited_duty (d : Deliberation A)
    (tr : ∀ x y z, d.needs x y → d.needs y z → d.needs x z)
    (x y : A) (h : duty d x) (r : d.needs x y) : duty d y :=
  fun z hz => tr z x y (h z hz) r

/-- §11.4, pp. 290–291, Deliberative Ought. Saving the first child provides an optimal action
that does not require saving the second, and conversely. The other optimal choice mentioned on
p. 291, saving one of them, also requires saving someone. -/
theorem rescue (d : Deliberation A) (x y one : A)
    (bestX : topChoice d x) (bestY : topChoice d y)
    (xy : ¬d.needs x y) (yx : ¬d.needs y x)
    (common : ∀ z, topChoice d z → d.needs z one) :
    duty d one ∧ ¬duty d x ∧ ¬duty d y :=
  ⟨common,fun h => yx (h y bestY),fun h => xy (h x bestX)⟩

/-- §11.4, pp. 290–291, Deliberative Ought, n. 10. Saving either child requires saving one of
them. In this situation saving one requires entering the water and saving a twin, whether or
not the rescuer knows of the relationship. The proof uses transitivity of the situational
requirement. -/
theorem saving_a_twin :
    ∀ (A : Type) (d : (Deliberation A)) (a b one enter twin : A), (∀ (x : A), (topChoice d x) ↔ x
      = a ∨ x = b ∨ x = one) → (∀ (x y z : A), (Deliberation.needs d x y) → (Deliberation.needs d
      y z) → (Deliberation.needs d x z)) → (Deliberation.needs d a one) → (Deliberation.needs d b
      one) → (Deliberation.needs d one one) → ¬(Deliberation.needs d a b) → ¬(Deliberation.needs d
      b a) → (Deliberation.needs d one enter) → (Deliberation.needs d one twin) → ¬duty d a ∧
      ¬duty d b ∧ (duty d one) ∧ (duty d enter) ∧ (duty d twin) := by
  intro A d a b one enter twin best tr a1 b1 self ab ba water twins
  have common : ∀ z, topChoice d z → d.needs z one := by
    intro z hz
    rcases (best z).mp hz with h | h | h
    · exact h.symm ▸ a1
    · exact h.symm ▸ b1
    · cases h
      exact self
  obtain ⟨save,na,nb⟩ := rescue d a b one ((best a).mpr (.inl rfl))
    ((best b).mpr (.inr (.inl rfl))) ab ba common
  exact ⟨na,nb,save,inherited_duty d tr one enter save water,inherited_duty d tr one twin save twins⟩

/-- §§10.5.5, 11.5.1, pp. 269–270, 292–293, (5)–(7), (10)–(11). The positions of the miners
depend on the world. The two oughts are evaluated using the new information states. To go from
acceptance of a conditional to acceptance of its consequent after restriction, use each world
remaining in the restriction. -/
theorem what_the_miner_premises_require :
    ∀ (W : Type) (s inA inB : W → Prop) (oughtA oughtB : (Sentence W)), ((accept ((indicative
      ((fact inA)) oughtA)) s) ∧ (accept ((indicative ((fact inB)) oughtB)) s) ∧ (accept ((fact
      (fun (w : W) => (inA w) ∨ (inB w)))) s)) ↔ ((∀ (w : W), (s w) → (inA w) ∨ (inB w)) ∧ (accept
      oughtA ((update s inA))) ∧ (accept oughtB ((update s inB)))) := by
  intro W s a b oa ob
  constructor
  · rintro ⟨ca,cb,loc⟩
    exact ⟨loc,fun w hw => (factual_update s a oa w).mp (ca w hw.1) w hw,
      fun w hw => (factual_update s b ob w).mp (cb w hw.1) w hw⟩
  · rintro ⟨loc,ha,hb⟩
    exact ⟨fun w _ => (factual_update s a oa w).mpr ha,
      fun w _ => (factual_update s b ob w).mpr hb,loc⟩

/-- At a fixed time and for a fixed agent, choice and requirement depend on the world.
Only the ranking also takes an information state. See pp. 289–291, 304. -/
structure Situation (W A : Type) where
  available : W → A → Prop
  order : W → (W → Prop) → A → A → Prop
  requires : W → A → A → Prop
def choicesAt (d : Situation W A) (i : W → Prop) (w : W) : Deliberation A :=
  ⟨d.available w,d.order w i,d.requires w⟩
def obligation (d : Situation W A) (x : A) : Sentence W :=
  fun i w => duty (choicesAt d i w) x

/-- §§11.4–5, pp. 289–294, (5)–(11). Choice and requirements can depend on the world. The
ranking also depends on information. The three prescriptions are the substantive judgments
used on p. 293. A nonempty state is needed for failure of acceptance of (8). -/
theorem miners_with_the_original_information :
    ∀ (W A : Type) (s inA inB : W → Prop) (situation : (Situation W A)) (blockA blockB neither :
      A), (∃ (w : W), (s w)) → (∀ (w : W), (s w) → (inA w) ∨ (inB w)) → (accept ((obligation
      situation blockA)) ((update s inA))) → (accept ((obligation situation blockB)) ((update s
      inB))) → (accept ((obligation situation neither)) s) → (∀ (w : W), (s w) → (∃ (x : A),
      (topChoice ((choicesAt situation s w)) x))) → (∀ (w : W), (s w) → (∀ (x : A),
      (Situation.requires situation w x neither) → ¬(Situation.requires situation w x blockA) ∧
      ¬(Situation.requires situation w x blockB))) → (accept ((indicative ((fact inA))
      ((obligation situation blockA)))) s) ∧ (accept ((indicative ((fact inB)) ((obligation
      situation blockB)))) s) ∧ (accept ((fact (fun (w : W) => (inA w) ∨ (inB w)))) s) ∧ (accept
      (fun (i : W → Prop) (w : W) => ¬obligation situation blockA i w ∧ ¬obligation situation
      blockB i w) s) ∧ ¬(accept (fun (i : W → Prop) (w : W) => (obligation situation blockA i w) ∨
      (obligation situation blockB i w)) s) := by
  intro W A s a b d x y n nonempty loc ha hb hn best separate
  obtain ⟨ca,cb,whereAt⟩ := (what_the_miner_premises_require W s a b
    (obligation d x) (obligation d y)).mpr ⟨loc,ha,hb⟩
  have neg : ∀ w, s w → ¬obligation d x s w ∧ ¬obligation d y s w :=
    fun w h => blocking_neither_and_the_two_negations A (choicesAt d s w)
      x y n (best w h) (separate w h) (hn w h)
  obtain ⟨v,hv⟩ := nonempty
  exact ⟨ca,cb,whereAt,neg,fun disj => (disj v hv).elim (neg v hv).1 (neg v hv).2⟩

/-- §§10.5.5, 11.5.2, pp. 269–270, 294–296, (12)–(13), (17). After supposing rain, the
remaining worlds all have rain. The normative premise links this information to an obligation
to believe. It also applies directly to any original state already accepting rain. -/
theorem ought_conditional (p : W → Prop) (oughtBelieve : Sentence W)
    (bridge : ∀ j, allAt j p → accept oughtBelieve j) (i : W → Prop) :
    (∀ w, indicative (fact p) oughtBelieve i w) ∧
    (accept (fact p) i → accept oughtBelieve i) :=
  ⟨fun w => (factual_update i p oughtBelieve w).mpr
      (bridge _ (fun _ h => h.2)), bridge i⟩

/-- §§3.4, 11.5.2, pp. 68–70, 294–296, (12), (13), (17), nn. 14–16. MacFarlane takes an
ignorant context in which one lacks the obligation to believe it is raining. That judgment and
the sufficiency of full information are premises. World is taken from use and information from
assessment. The same context witnesses all three failures. -/
theorem rain_at_an_ignorant_context :
    ∀ (C W : Type) (world : C → W) (info : C → W → Prop) (rain : W → Prop) (shouldBelieve :
      (Sentence W)) (c : C), (info c ((world c))) → (rain ((world c))) → (might ((info c)) (fun (w
      : W) => ¬rain w)) → (∀ (i : W → Prop), (allAt i rain) → (accept shouldBelieve i)) → ((might
      ((info c)) (fun (w : W) => ¬rain w)) → ¬(shouldBelieve ((info c)) ((world c)))) → (let r :
      (Claim C) := (personal (fun (u : C) => (rain ((world u))))); let o : (Claim C) := fun (u a :
      C) => (shouldBelieve ((info a)) ((world u))); (∀ (i : W → Prop) (w : W), (indicative ((fact
      rain)) shouldBelieve i w)) ∧ ¬(accept ((fact rain)) ((info c))) ∧ ¬(∀ (i : W → Prop) (w :
      W), (rain w) → (shouldBelieve i w)) ∧ ¬absolute r o ∧ ¬diagonal r o) := by
  intro C W world info rain shouldBelieve c actual wet openDry sufficient ignorant
  obtain ⟨v,hv,hvDry⟩ := openDry
  have no := ignorant ⟨v,hv,hvDry⟩
  have fail : ¬(∀ i w, rain w → shouldBelieve i w) :=
    fun h => no (h (info c) (world c) wet)
  have notAccepted : ¬accept (fact rain) (info c) :=
    fun h => no ((ought_conditional rain shouldBelieve sufficient (info c)).2 h (world c) actual)
  exact ⟨fun i => (ought_conditional rain shouldBelieve sufficient i).1,
    notAccepted,fail,fun h => no (h c c wet),fun h => no (h c wet)⟩

/-- §§10.5.5, 11.7, pp. 271, 299–302, (25)–(30), J1–J5. The pattern is the one in (20) on p.
252. A positive result calls for more tests, so no converse is assumed. This examines the
inference Jane uses in J2, without attributing to her any knowledge of what the printout
actually says. -/
theorem janes_negative_test_result :
    ∀ (W : Type) (i negative cancer : W → Prop), (might i negative) → (might i cancer) → (∀ (w :
      W), (i w) → (negative w) → ¬cancer w) → (accept ((indicative ((fact negative))
      ((impossibleAt cancer)))) i) ∧ (accept ((possibleAt ((fact cancer)))) i) ∧ ¬(accept ((fact
      (fun (w : W) => ¬negative w))) i) ∧ (∃ (w : W), (i w) ∧ (indicative ((fact negative))
      ((impossibleAt cancer)) i w) ∧ (possibleAt ((fact cancer)) i w) ∧ (negative w)) := by
  intro W i neg sick hn hs exclude
  obtain ⟨cond,pos,_,bad⟩ := rain_and_possibly_dry_streets W i neg sick hn hs exclude
  obtain ⟨w,hw,result⟩ := hn
  exact ⟨cond,pos,bad,w,hw,cond w hw,pos w hw,result⟩

inductive ShaftAction where
  | blockA | blockB | neither
  deriving DecidableEq
/-- These comparisons witness the three prescriptions on p. 293 only.
Actions and requirements are restricted to the three mutually exclusive decisions. -/
def firstInShaftCase (s a b j : W → Prop) (x : ShaftAction) :=
  (j = update s a ∧ x = .blockA) ∨ (j = update s b ∧ x = .blockB) ∨ (j = s ∧ x = .neither)
def shaftSituation (s a b : W → Prop) : Situation W ShaftAction :=
  ⟨fun _ _ => True,fun _ j x y => x = y ∨ (firstInShaftCase s a b j x ∧ ¬firstInShaftCase s a b j y),
    fun _ => Eq⟩

/-- §§11.5.1, 11.7, pp. 291–294, 302–303, E1–E4. The witness restricts attention to the three
incompatible blocking decisions. Only the comparisons needed to put the option specified on p.
293 above its rivals in each of the three information states are included. This shows
consistency of the judgments without deriving their ranking from the death tolls. -/
theorem the_two_possibilities_in_E :
    ∀ (W : Type) (s inA inB : W → Prop), (might s inA) → (might s inB) → (∀ (w : W), (s w) → (inA
      w) ∨ (inB w)) → (∀ (w : W), (s w) → (inA w) → ¬inB w) → (∃ (d : (Situation W ShaftAction)),
      (accept ((indicative ((fact inA)) ((obligation d ShaftAction.blockA)))) s) ∧ (accept
      ((indicative ((fact inB)) ((obligation d ShaftAction.blockB)))) s) ∧ (might s inA) ∧ (might
      s inB) ∧ (accept ((obligation d ShaftAction.neither)) s) ∧ ¬(might s ((obligation d
      ShaftAction.blockA s))) ∧ ¬(might s ((obligation d ShaftAction.blockB s)))) := by
  intro W s a b openA openB cover separate
  let d := shaftSituation s a b
  let fav := firstInShaftCase s a b
  obtain ⟨u,su,au⟩ := openA
  obtain ⟨v,sv,bv⟩ := openB
  have sa : s ≠ update s a := fun e =>
    separate v sv ((show update s a v from congrFun e v ▸ sv).2) bv
  have sb : s ≠ update s b := fun e =>
    separate u su au (show update s b u from congrFun e u ▸ su).2
  have ab : update s a ≠ update s b := by
    intro e
    have h : update s a u := ⟨su,au⟩
    exact separate u su au (show update s b u from congrFun e u ▸ h).2
  have strongest (j : W → Prop) (z : ShaftAction) (f : fav j z)
      (only : ∀ y, fav j y → y = z) (w : W) : outranksOthers (choicesAt d j w) z := by
    refine ⟨trivial,?_⟩
    intro y _
    by_cases same : y = z
    · exact ⟨.inl same.symm,fun _ => same⟩
    · exact ⟨.inr ⟨f,fun k => same (only y k)⟩,fun r => r.elim id (fun h => (h.2 f).elim)⟩
  have bestA := strongest (update s a) .blockA (Or.inl ⟨rfl,rfl⟩) (by
    rintro y (⟨_,h⟩ | ⟨e,_⟩ | ⟨e,_⟩)
    · exact h
    · exact (ab e).elim
    · exact (sa e.symm).elim)
  have bestB := strongest (update s b) .blockB (Or.inr (.inl ⟨rfl,rfl⟩)) (by
    rintro y (⟨e,_⟩ | ⟨_,h⟩ | ⟨e,_⟩)
    · exact (ab e.symm).elim
    · exact h
    · exact (sb e.symm).elim)
  have bestN := strongest s .neither (Or.inr (.inr ⟨rfl,rfl⟩)) (by
    rintro y (⟨e,_⟩ | ⟨e,_⟩ | ⟨_,h⟩)
    · exact (sa e).elim
    · exact (sb e).elim
    · exact h)
  have obligatory (j : W → Prop) (z : ShaftAction)
      (h : ∀ w, outranksOthers (choicesAt d j w) z) : accept (obligation d z) j :=
    fun w _ => (requirements_of_the_best_available_action _ _ _ (h w)).2.2 z |>.mpr rfl
  have n := obligatory s .neither bestN
  obtain ⟨ca,cb,_,neg,_⟩ := miners_with_the_original_information W ShaftAction s a b d
    .blockA .blockB .neither ⟨u,su⟩ cover (obligatory _ _ bestA) (obligatory _ _ bestB) n
    (fun w _ => ⟨_,(requirements_of_the_best_available_action _ _ _ (bestN w)).1⟩)
    (by
      intro w _ z hz
      change z = ShaftAction.neither at hz
      cases hz
      constructor <;> intro h <;> cases h)
  exact ⟨d,ca,cb,⟨u,su,au⟩,⟨v,sv,bv⟩,n,
    fun ⟨w,hw,o⟩ => (neg w hw).1 o,fun ⟨w,hw,o⟩ => (neg w hw).2 o⟩

/-- §11.7, p. 303, F1–F4. A possible location in shaft A witnesses possession of a jackhammer
within the restriction to A. Possession stays true at that world in the original state.
Repeating the argument for B and the blowtorch yields F4. -/
theorem F_valid (i p q : W → Prop) (hp : might i p)
    (h : accept (indicative (fact p) (fact q)) i) : might i q := by
  obtain ⟨w,hw,pw⟩ := hp
  exact ⟨w,hw,(factual_update i p (fact q) w).mp (h w hw) w ⟨hw,pw⟩⟩

/-- §§11.4, 11.7, pp. 289–291, 303–304. The world and information parameter stay fixed as the
time changes. The later ranking is evaluated in light of present information. The argument
concerns a possible future in which one has found the miners in A. It does not predict success
in finding them. -/
theorem an_hour_before_the_flood :
    ∀ (W A : Type) (now later : (Situation W A)) (i : W → Prop) (w : W) (saveAll neither blockA :
      A), ¬(Situation.available now w saveAll) → (topChoice ((choicesAt now i w)) neither) →
      ¬(Situation.requires now w neither blockA) → (outranksOthers ((choicesAt later i w))
      saveAll) → (Situation.requires later w saveAll saveAll) → (Situation.requires later w
      saveAll blockA) → ¬obligation now blockA i w ∧ ¬(Situation.available now w saveAll) ∧
      (Situation.available later w saveAll) ∧ (obligation later saveAll i w) ∧ (obligation later
      blockA i w) := by
  intro W A now later i w saveAll neither a cannot best no first self requiresA
  have h := (requirements_of_the_best_available_action A (choicesAt later i w) saveAll first).2.2
  exact ⟨fun obligationNow => no (obligationNow neither best),cannot,first.1,
    (h saveAll).mpr self,(h a).mpr requiresA⟩

/-- §12.1, pp. 306–310, Reflection-Assertion I, Reflection-Belief II(a)–(b), III. The
anticipated states stand for what the speaker foresees concerning information after delivery.
They need not determine everything else. The calculation distinguishes the truth conditions
relevant to II(a) and II(b). Good grounds, expectations and the rationality of belief enter
separately in the argument on p. 309. -/
theorem the_prediction_of_later_retraction :
    ∀ (W : Type) (initial boy girl : W → Prop) (anticipated : (W → Prop) → Prop), (might initial
      boy) → (might initial girl) → (∃ (i : W → Prop), (anticipated i)) → (∀ (i : W → Prop),
      (anticipated i) → ¬might i boy ∨ ¬might i girl) → (let both : (Claim (W → Prop)) :=
      (assessed (fun (i : W → Prop) => (might i boy) ∧ (might i girl))); (both initial initial) ∧
      ¬(Retraction.Required both True initial initial) ∧ (∀ (i : W → Prop), (anticipated i) →
      (Retraction.Required both True initial i)) ∧ ¬fixedExtension both) := by
  intro W initial boy girl anticipated b g someLater settles
  have withdraw (i : W → Prop) (hi : anticipated i) :
      Retraction.Required (assessed (fun j => might j boy ∧ might j girl)) True initial i :=
    ⟨trivial,fun h => (settles i hi).elim (fun n => n h.1) (fun n => n h.2)⟩
  obtain ⟨later,hl⟩ := someLater
  exact ⟨⟨b,g⟩,fun h => h.2 ⟨b,g⟩,withdraw,
    fun h => (withdraw later hl).2 ((h initial later).mp ⟨b,g⟩)⟩

def gaps (p r : W → Prop) := fun x => ¬p x ∧ ¬r x

/-- §§8.3, 12.2, pp. 188–189, 311–314. For reassessment, the power to exclude each relevant
counterexample matters at the time recorded. Recovering the universal exclusion condition from
the absence of such gaps uses classical reasoning. -/
theorem gaps_suffice (p : W → Prop) (w : W) (b : Prop) (r s : W → Prop) :
    knows p w b r s ↔ p w ∧ b ∧ ¬might s (gaps p r) := by
  constructor
  · exact fun h => ⟨h.1,h.2.1,fun ⟨x,sx,np,nr⟩ => nr (h.2.2 x sx np)⟩
  · rintro ⟨hp,hb,no⟩
    exact ⟨hp,hb,fun x sx np => Classical.byContradiction
      (fun nr => no ⟨x,sx,np,nr⟩)⟩

/-- §12.2, pp. 313–314, BILL and SARA. Bill’s sequence ends in zero. Sara scores twelve on the
last round. Each player can continue from the resulting total. The shared list variable is
bound universally and can be instantiated separately for the two players. -/
theorem bills_and_saras_scores :
    let bill : (List Nat) := [0 , 4 , 17 , 2 , 0]; let sara : (List Nat) := [15 , 13 , 3 , 10 ,
      12]; (roundSum bill) = 23 ∧ (roundSum sara) = 53 ∧ (runningTotal 0 bill) < 100 ∧
      (runningTotal 0 sara) < 100 ∧ (∀ (more : (List Nat)), (runningTotal 0 (bill ++ more)) = 23 +
      (roundSum more) ∧ (runningTotal 0 (sara ++ more)) = 53 + (roundSum more)) := by
  intro bill sara
  refine ⟨rfl,rfl,by decide,by decide,?_⟩
  intro more
  exact ⟨(running_total_and_score_per_round more 23).1,(running_total_and_score_per_round more 53).1⟩

/-- §§8.3, 12.2, pp. 188–189, 314. MacFarlane discusses inclusion of the alternatives to be
ruled out. With the proposition fixed, one can restrict the comparison to counterexamples.
Necessity follows by supposing the subject excludes exactly those counterexamples listed by
the first standard. -/
theorem transfer_exact (p : W → Prop) (w : W) (hp : p w) (s t : W → Prop) :
    (∀ r, knows p w True r s → knows p w True r t) ↔ ∀ v, t v → ¬p v → s v := by
  constructor
  · intro h
    let excludes := fun v => s v ∧ ¬p v
    have enough : knows p w True excludes s := ⟨hp,trivial,fun _ hs no => ⟨hs,no⟩⟩
    exact fun v hv no => ((h excludes enough).2.2 v hv no).1
  · intro h _ k
    exact ⟨hp,trivial,fun v hv nv => k.2.2 v (h v hv nv) nv⟩

/-- §12.2, p. 314, Low, Medium, High. In the hierarchy on p. 314, High requires ruling out at
least the alternatives required by Medium. Transfer the positive judgment down the hierarchy
and apply the same implication contrapositively to the negative judgment. -/
theorem johns_driveway_and_texas :
    ∀ (W : Type) (car texas medium high carEvidence texasEvidence : W → Prop) (carTime
      birthReportTime : W) (believesCar believesTexas : Prop), (∀ (v : W), (medium v) → (high v))
      → ¬knows car carTime believesCar carEvidence medium → (knows texas birthReportTime
      believesTexas texasEvidence high) → ¬knows car carTime believesCar carEvidence high ∧ (knows
      texas birthReportTime believesTexas texasEvidence medium) := by
  intro W car texas medium high carEvidence texasEvidence carTime birthTime bc bt levels no yes
  exact ⟨fun h => no (stricter_standard levels h).2,(stricter_standard levels yes).2⟩

/-- §§12.3.1–2, pp. 317–319, The upward path, The downward path. Both stories are conjectural.
The first fixes Sue’s epistemic position on Monday. John’s voluntary withdrawal is part of the
narrative. In the second, take a particular answer about the required thickness of a support,
with the builder’s belief and grounds held fixed. A rule demanding withdrawal now arises if
the new standard governs past attributions too. -/
theorem johns_denial_and_the_new_building_projects :
    ∀ (W C : Type) (getsHome sueRules support builderRules : W → Prop) (suePoint tiger
      builderPoint : W) (sueBelief builderBelief : Prop) (alternatives : C → W → Prop) (monday
      tuesday wednesday ordinary project : C), (alternatives monday tiger) → ¬getsHome tiger →
      ¬sueRules tiger → (knows getsHome suePoint sueBelief sueRules ((alternatives tuesday))) →
      (knows getsHome suePoint sueBelief sueRules ((alternatives wednesday))) → (knows support
      builderPoint builderBelief builderRules ((alternatives ordinary))) → ¬(knows support
      builderPoint builderBelief builderRules ((alternatives project))) → (let sueKnows : C → Prop
      := fun (c : C) => (knows getsHome suePoint sueBelief sueRules ((alternatives c))); let
      denial : C → Prop := fun (c : C) => (¬sueKnows c); let builderKnows : C → Prop := fun (c :
      C) => (knows support builderPoint builderBelief builderRules ((alternatives c))); let
      invariantClaim : (Claim C) := fun (_u _a : C) => (builderKnows ordinary); ¬alternatives
      tuesday tiger ∧ ¬alternatives wednesday tiger ∧ (personal denial monday tuesday) ∧ (personal
      sueKnows tuesday tuesday) ∧ ¬(Retraction.Required ((personal denial)) True monday wednesday)
      ∧ (Retraction.Required ((assessed denial)) True monday wednesday) ∧ ¬(∀ (v : W),
      (alternatives project v) → (alternatives ordinary v)) ∧ ¬(Retraction.Required invariantClaim
      True ordinary project) ∧ (Retraction.Required ((assessed builderKnows)) True ordinary
      project) ∧ (∀ (u v a : C), (assessed builderKnows u a) ↔ (assessed builderKnows v a))) := by
  intro W C home ruled support evidence actual tiger site belief builder alts m t w o p live lost openCase now later old insufficient
  have before := (new_alternative now (high:=alts m) ⟨tiger,live,lost,openCase⟩).2
  exact ⟨fun h => openCase (now.2.2 tiger h lost),fun h => openCase (later.2.2 tiger h lost),
    before,now,fun h => h.2 before,⟨trivial,fun h => h later⟩,
    fun contained => insufficient (stricter_standard contained old).2,
    fun h => h.2 old,⟨trivial,insufficient⟩,fun _ _ _ => Iff.rfl⟩

end PhilosophyLean.Assessment.Applications

namespace PhilosophyLean.Assessment.TasteCases

variable {C W T F G X : Type}

/-! §§6.5–7. Joint accuracy, acknowledgment of accuracy and the two norms. -/

/-- §6.6, pp. 131–132, de Sa. De Sa’s proposal explains a conflict with Yuk’s background
beliefs on the standard contextualist reading. MacFarlane observes that the dispute still
sounds natural when the two know that their tastes in food tend to differ. -/
theorem accepting_yums_personal_report :
    ∀ (W : Type) (before after yumLikes yukLikes : W → Prop), (∀ (w : W), (before w) → ((yumLikes
      w) ↔ (yukLikes w))) → (∀ (w : W), (after w) → (yumLikes w) ∧ ¬yukLikes w) → (∃ (w : W),
      (after w)) → (∀ (w : W), (after w) → ¬before w) ∧ ¬(∀ (w : W), (after w) → ((yumLikes w) ↔
      (yukLikes w))) := by
  intro W before after yumLikes yukLikes shared replies consistent
  have differ : ∀ w, after w → ¬ (yumLikes w ↔ yukLikes w) := fun w h agrees => (replies w h).2 (agrees.mp (replies w h).1)
  obtain ⟨w,hw⟩ := consistent
  exact ⟨fun x hx live => differ x hx (shared x live),fun still => differ w hw (still w hw)⟩

/-- §6.6, p. 132 and n. 16, §4.8, p. 93. The original belief and a new ascription of truth to
what Yum believes are different uses. The use-based rule looks to Yum’s taste for the former
and to Yuk’s for his own ascription. Both rules keep the original world fixed. -/
theorem acknowledging_accuracy_without_accepting_the_content :
    ∀ (C : Type) (likes : C → Prop) (yum yuk : C), (likes yum) → ¬likes yuk → (personal likes yum
      yuk) ∧ ¬(TruthNorms.monadicTrue ((personal likes)) yuk yuk) ∧ ¬assessed likes yum yuk ∧ (∀
      (x : C), (TruthNorms.monadicTrue ((personal likes)) x x) → ¬¬likes x) := by
  intro C likes yum yuk yes no
  exact ⟨yes,no,no,fun _ endorsement denial => denial endorsement⟩

def tasteDenial (likes : C → Prop) : Claim C := fun u a => ¬ assessed likes u a

/-- §6.7, pp. 133–136, Table 6.1. This is the third reading distinguished on pp. 134–135. A
speaker’s present assessment bears on retraction, the original self-assessment on making the
assertion. The two checks concern compliance with these norms. Epistemic warrant is a separate
sense of faultlessness. -/
theorem faultless_under_the_two_rules :
    ∀ (C : Type) (likes : C → Prop) (yum yuk nowYum nowYuk : C), (likes yum) → ¬likes yuk → (likes
      nowYum) → ¬likes nowYuk → (∀ (a : C), ¬((assessed likes yum a) ∧ ¬assessed likes yuk a)) ∧
      (assessed likes yum yum) ∧ ¬assessed likes yuk yuk ∧ ¬(Retraction.Required ((assessed
      likes)) True yum nowYum) ∧ ¬(Retraction.Required ((tasteDenial likes)) True yuk nowYuk) := by
  intro C likes yum yuk nowYum nowYuk yes no stillYes stillNo
  obtain ⟨conflict,asserted,denied⟩ := divergent_accuracy likes yes no
  exact ⟨conflict,asserted,denied,fun h => h.2 stillYes,fun h => h.2 stillNo⟩

/-- §§6.5–7, pp. 129–130, 132–135, Table 6.1. A common assessment can be replaced by the two
original assessments under the invariance assumptions. Conversely, both judgments can be
evaluated from the first context. The distinction matters when a change of perspective affects
accuracy. -/
theorem invarianceTest (p q : Claim C) (u v : C)
    (hp : fixedExtension p) (hq : fixedExtension q) :
    (∃ a, p u a ∧ q v a) ↔ p u u ∧ q v v := by
  constructor
  · rintro ⟨a,x,y⟩
    exact ⟨(hp u a).mpr x,(hq v a).mpr y⟩
  · exact fun h => ⟨u,h.1,(hq v u).mp h.2⟩

/-! §§7.1–7.2. Tastes, explicit relativizations, attitudes and binding. -/

def verdict (flavor : C → F) (taste : C → G) (likes : G → F → Prop) :
    Claim C := fun u a => likes (taste a) (flavor u)

/-- §7.1, pp. 142–143, n. 1. Ali drinks the wine with dessert and Ben with steak. With the
standard held fixed, a difference in verdict requires a difference in what is evaluated.
MacFarlane leaves open whether to count pairings as the objects of evaluation or to allow the
accompanying food to affect the wine's flavor. -/
theorem pairing (likes : G → F → Prop) {g : G} {dessert steak : F}
    (d : likes g dessert) (s : ¬likes g steak) :
    dessert ≠ steak := fun h => s (h ▸ d)

/-- §7.1.2, pp. 144–145, (1). The plate has stood in the sun since noon. Unchanged tastes
preserve the verdict about the original flavor. The failure of the new assertion about the
present dish uses the extra premise about its flavor now. -/
theorem pasta (f : C → F) (g : C → G) (L : G → F → Prop)
    {u a : C} (old : L (g u) (f u)) (same : g u = g a)
    (stale : ¬L (g a) (f a)) :
    verdict f g L u a ∧ ¬verdict f g L a a ∧
    ¬Retraction.Required (verdict f g L) True u a := by
  have ok : L (g a) (f u) := same ▸ old
  exact ⟨ok, stale, fun h => h.2 ok⟩

/-- §7.1.2, pp. 145–146, (1)–(2). The later evaluator of Yuk’s assertion is Yuk himself. His
new taste need only agree with Yum’s about the original flavor. It need not be identical to
her taste, and a new taste of the food at the later time is immaterial. -/
theorem yuk_changes_his_taste :
    ∀ (C F G : Type) (f : C → F) (g : C → G) (likes : G → F → Prop) (yum yuk later : C), (f yum) =
      (f yuk) → (likes ((g yum)) ((f yum))) → ¬(likes ((g yuk)) ((f yuk))) → (likes ((g later))
      ((f yuk))) → (∀ (a : C), ¬((verdict f g likes yum a) ∧ ¬verdict f g likes yuk a)) ∧
      ¬(PhilosophyLean.Assessment.Retraction.Required (fun (u a : C) => ¬verdict f g likes u a)
      True yuk yuk) ∧ (PhilosophyLean.Assessment.Retraction.Required (fun (u a : C) => ¬verdict f
      g likes u a) True yuk later) ∧ (g yuk) ≠ (g later) := by
  intro C F G f g likes yum yuk later same yes no changed
  have k : likes (g yum) (f yuk) := same ▸ yes
  have conflict := (divergent_accuracy (fun a => likes (g a) (f yuk)) k no).1
  refine ⟨?_,fun h => h.2 no,⟨trivial,fun h => h changed⟩,fun e => no (e.symm ▸ changed)⟩
  intro a pair
  have old : likes (g a) (f yum) := pair.1
  exact conflict a ⟨show likes (g a) (f yuk) from same ▸ old,pair.2⟩

/-- §§7.2.1–7.2.4. Assignments are universal in the postsemantic clause.
If a fixed assignment represents all assignments the clause commutes
with negation. No evaluation of open formulas is silently identified with
truth at a pair of contexts. -/
def close (world : C → W) (time : C → T) (taste : C → G)
    (p : W → T → G → X → Prop) : Claim C :=
  fun u a => ∀ x, p (world u) (time u) (taste a) x

/-- §§7.2.1–4, pp. 149–152, Postsemantics. The clauses for a sentence use the world and time
of use with the taste of the assessor. A fixed assignment witnesses nonemptiness. Independence
of assignment then permits negation to pass through the quantifier in this case. -/
theorem closedNegation (w : C → W) (t : C → T) (g : C → G)
    (p : W → T → G → X → Prop) (x₀ : X)
    (closed : ∀ i j r x, p i j r x ↔ p i j r x₀) (u a : C) :
    close w t g (fun i j r x => ¬p i j r x) u a ↔ ¬close w t g p u a := by
  exact ⟨fun h k => h x₀ (k x₀),
    fun h x b => h (fun y => (closed _ _ _ y).mpr ((closed _ _ _ x).mp b))⟩

/-- §§7.2.1–4, pp. 150–152. The clauses for connective and sentence truth give this result
directly. Each direction distributes universal quantification over assignments across
conjunction. No choice of a distinguished assignment is required. -/
theorem conjunction_at_one_index :
    ∀ (C W T G X : Type) (w : C → W) (t : C → T) (g : C → G) (p q : W → T → G → X → Prop) (u a :
      C), (close w t g (fun (i : W) (j : T) (r : G) (x : X) => (p i j r x) ∧ (q i j r x)) u a) ↔
      (close w t g p u a) ∧ (close w t g q u a) := by
  intro C W T G X w t g p q u a
  exact ⟨fun h => ⟨fun x => (h x).1,fun x => (h x).2⟩,fun h x => ⟨h.1 x,h.2 x⟩⟩

def forRider {A : Type} (standard : W → T → A → G) (predicate : W → T → G → Prop)
    (rider : A) (w : W) (t : T) (_g : G) := predicate w t (standard w t rider)

/-- §§7.2.5–6, pp. 153–156, (9)–(11). MacFarlane takes John’s utterance in (9) to convey the
proposition explicitly expressed by (11). Each modifier selects Bill’s standard at the index.
Which proposition the conversation conveys is an interpretive premise. -/
theorem fun_for_bill :
    ∀ (W T A G : Type) (standard : W → T → A → G) (funRide tooScary : W → T → G → Prop) (bill : A)
      (w : W) (t : T) (g h : G), ((forRider standard funRide bill w t g) ∧ (forRider standard
      tooScary bill w t g) ↔ (funRide w t ((standard w t bill))) ∧ (tooScary w t ((standard w t
      bill)))) ∧ ((forRider standard funRide bill w t g) ∧ (forRider standard tooScary bill w t g)
      ↔ (forRider standard funRide bill w t h) ∧ (forRider standard tooScary bill w t h)) := by
  intro W T A G standard funRide tooScary bill w t g h
  exact ⟨Iff.rfl,Iff.rfl⟩

/-- §§7.2.6–7, pp. 155–158, (10), (12). Lasersohn contemplates a third argument of the belief
relation to mark the perspective. MacFarlane locates the reference to the dog inside the
complement. No assumption about the actual taste of the food to either individual is needed. -/
theorem joans_beliefs_about_dog_food :
    ∀ (A P : Type) (believes : A → P → Prop) (joan : A) (tasty tastyForDog : P), (believes joan
      tastyForDog) → ¬believes joan tasty → tastyForDog ≠ tasty ∧ ¬(∃ (p : P), ((believes joan p)
      ↔ (believes joan tastyForDog)) ∧ ((believes joan p) ↔ (believes joan tasty))) := by
  intro A P believes joan tasty dog yes no
  refine ⟨fun e => no (e ▸ yes),?_⟩
  rintro ⟨p,exocentric,autocentric⟩
  exact no (autocentric.mp (exocentric.mpr yes))

/-- §7.2.8, pp. 158–160, (13), (a)–(b). The last paragraph of §7.2.8 on p. 160 makes (a)
entail (b) under a tracking assumption. Here only that direction is used. His tentative
account of the sensitivity needed for knowledge is not a definition of knowledge by inclusion
of tastes. -/
theorem recognition_on_the_tracking_assumption :
    ∀ (F : Type) (johnLikes speakerLikes relevant canAscribe : F → Prop) (licorice : F), (relevant
      licorice) → (∀ (f : F), (canAscribe f) → (johnLikes f)) → (∀ (f : F), (relevant f) →
      (johnLikes f) → (speakerLikes f)) → ((canAscribe licorice) → (johnLikes licorice) ∧
      (speakerLikes licorice)) ∧ (¬speakerLikes licorice → ¬canAscribe licorice) := by
  intro F john speaker relevant ascribe licorice here first follows
  have second : ascribe licorice → speaker licorice := fun h => follows licorice here (first licorice h)
  exact ⟨fun h => ⟨first licorice h,second h⟩,fun n h => n (second h)⟩

/-- §7.2.8, pp. 158–159 and n. 18. John can identify the group as those relevantly like him in
taste without listing its members. The step from false grounds to failure of recognition is
MacFarlane’s epistemic premise for this case. Truth of the group verdict is separately
supplied. -/
theorem the_group_john_takes_to_be_his_alone :
    ∀ (A : Type) (member : A → Prop) (john speaker : A) (believesGroup groupVerdict
      recognizesGroup : Prop), (member john) → (member speaker) → speaker ≠ john → believesGroup →
      groupVerdict → (recognizesGroup → (∀ (x : A), (member x) → x = john)) → ¬(∃ (y : A), ∀ (x :
      A), (member x) → x = y) ∧ believesGroup ∧ groupVerdict ∧ ¬recognizesGroup ∧ ¬((believesGroup
      ∧ groupVerdict) → recognizesGroup) := by
  intro A member john speaker believes correct recognizes hj hs distinct belief truth grounds
  have wrong : ¬∃ y, ∀ x, member x → x = y := by
    rintro ⟨_,h⟩
    exact distinct ((h speaker hs).trans (h john hj).symm)
  have lacks : ¬recognizes := fun h => wrong ⟨john,grounds h⟩
  exact ⟨wrong,belief,truth,lacks,fun h => lacks (h ⟨belief,truth⟩)⟩

def bindValue (a : Nat → X) (variableName : Nat) (value : X) : Nat → X :=
  fun z => if z = variableName then value else a z

/-- §7.2.9, pp. 160–162, (17)–(18). Quantification shifts the assignment. In (18) the modifier
“to x” then supplies the taste of the value of x. The derivation concerns the explicitly
modified formula, which MacFarlane thinks (14) can be used to convey. -/
theorem binding_the_recipient_in_tasty_to_x :
    ∀ (X G : Type) (person cookie : X → Prop) (gets : X → X → Prop) (taste : X → G) (tasty : G → X
      → Prop) (a : Nat → X) (x y : Nat), x ≠ y → ((∀ (p : X), (person p) → (∃ (k : X), (cookie k)
      ∧ (tasty ((taste ((bindValue ((bindValue a x p)) y k x)))) ((bindValue ((bindValue a x p)) y
      k y))) ∧ (gets ((bindValue ((bindValue a x p)) y k x)) ((bindValue ((bindValue a x p)) y k
      y))))) ↔ (∀ (p : X), (person p) → (∃ (k : X), (cookie k) ∧ (tasty ((taste p)) k) ∧ (gets p
      k)))) := by
  intro X G person cookie gets taste tasty a x y diff
  have hx (p k : X) : bindValue (bindValue a x p) y k x = p := by
    unfold bindValue
    rw [if_neg diff, if_pos rfl]
  have hy (p k : X) : bindValue (bindValue a x p) y k y = k := if_pos rfl
  constructor
  · intro all p hp
    obtain ⟨k,hk,h⟩ := all p hp
    rw [hx p k,hy p k] at h
    exact ⟨k,hk,h⟩
  · intro all p hp
    obtain ⟨k,hk,h⟩ := all p hp
    refine ⟨k,hk,?_⟩
    rw [hx p k,hy p k]
    exact h

/-- §7.2.11, pp. 165–166, (30)–(31), n. 24. The antecedent shifts the world in both
counterfactuals. Only the explicit modifier in (30) looks up the speaker’s taste in that
world. In (31) the taste coordinate stays fixed at the actual assessment standard. The
selection of the world and the sameness of flavor are presupposed. -/
theorem two_buck_chuck_without_training :
    ∀ (W F G : Type) (wine : W → F) (taste : W → G) (likes : G → F → Prop) (actual
      closestUntrained : W), (wine closestUntrained) = (wine actual) → ¬(likes ((taste actual))
      ((wine actual))) → (likes ((taste closestUntrained)) ((wine closestUntrained))) → (verdict
      wine taste likes closestUntrained closestUntrained) ∧ ¬verdict wine taste likes
      closestUntrained actual ∧ (taste closestUntrained) ≠ (taste actual) := by
  intro W F G wine taste likes actual untrained same no yes
  have n : ¬likes (taste actual) (wine untrained) := fun h => no (same ▸ h)
  exact ⟨yes,n,fun e => n (e ▸ yes)⟩

/-- §§7.2.10–11, pp. 164, 166, (23)–(24), (32). Read the subjects as sentient beings. The no-
liker premise uses the assumption on p. 164. For the counterfactual in (32) the proof takes
the relevant world as given and supplies a particular flavor that would meet our present
standard there. -/
theorem uninhabited (live likes : C → X → Prop)
    (needsLife : ∀ i x, likes i x → live i x) (f : C → F) (g : C → G)
    (L : G → F → Prop) {there here : C}
    (none : ¬∃ x, live there x) (unchanged : f there = f here)
    (nowYes : L (g here) (f here)) :
    (¬∃ x, likes there x) ∧ verdict f g L there here :=
  ⟨fun ⟨x,h⟩ => none ⟨x,needsLife there x h⟩,
    show L (g here) (f there) from unchanged.symm ▸ nowYes⟩

def packUnless {H : Type} (arrived : W → Prop) (pack : H → Prop) (w : W) (h : H) :=
  pack h ↔ ¬arrived w

/-- §7.3.2, pp. 170–171, n. 29. Gibbard represents complete states by pairs of a factual
possibility and a hyperplan. The rule on p. 171 links the coordinates by “just in case.”
Compatibility requires a common completion, constructed from the two witnesses in the reverse
direction. -/
theorem packing_unless_the_train_has_come :
    ∀ (W H : Type) (arrived : W → Prop) (pack : H → Prop), (∀ (w : W) (h : H), (packUnless arrived
      pack w h) → (¬arrived w → (pack h)) ∧ ((arrived w) → ¬pack h)) ∧ ¬(∃ (w : W) (h : H),
      (packUnless arrived pack w h) ∧ ¬arrived w ∧ ¬pack h) ∧ ((∃ (w : W) (h : H), (packUnless
      arrived pack w h) ∧ (pack h)) ↔ (∃ (w : W), ¬arrived w) ∧ (∃ (h : H), (pack h))) := by
  intro W H arrived pack
  refine ⟨fun w h link => ⟨link.mpr,fun here plan => link.mp plan here⟩,?_,?_⟩
  · rintro ⟨w,h,link,notYet,notPacking⟩
    exact notPacking (link.mpr notYet)
  · constructor
    · rintro ⟨w,h,link,packing⟩
      exact ⟨⟨w,link.mp packing⟩,h,packing⟩
    · rintro ⟨⟨w,notYet⟩,⟨h,packing⟩⟩
      exact ⟨w,h,⟨fun _ => notYet,fun _ => packing⟩,packing⟩

/-- §7.3.1, p. 168. The judgment about wine has a factual and a gustatory component. Holding
taste fixed, a disagreement about the price of a bottle can matter only if the bottle is among
the ones whose taste appeals to them. -/
theorem a_bottle_both_cheap_and_tasty :
    ∀ (B : Type) (tasty cheapFirst cheapSecond : B → Prop), (∀ (b : B), ¬((cheapFirst b) ∧ (tasty
      b))) → ((∃ (b : B), (cheapSecond b) ∧ (tasty b)) ↔ (∃ (b : B), (tasty b) ∧ ¬cheapFirst b ∧
      (cheapSecond b))) := by
  intro B tasty cheapFirst cheapSecond none
  constructor
  · rintro ⟨b,cheap,yes⟩
    exact ⟨b,yes,fun c => none b ⟨c,yes⟩,cheap⟩
  · rintro ⟨b,yes,_,cheap⟩
    exact ⟨b,cheap,yes⟩

/-- §7.3.4, p. 175 and n. 35. MacFarlane uses the two beliefs at different times to
distinguish noncotenability from the conflict relevant to retraction. Here personal selects
the original time as it selected the original standard in the taste case. The final conjunct
applies the Retraction Rule to the corresponding assertion. -/
theorem socrates_sitting_and_standing :
    ∀ (T : Type) (sits stands : T → Prop) (first second : T), (∀ (t : T), (sits t) → ¬stands t) →
      (sits first) → (stands second) → first ≠ second ∧ ¬(∃ (t : T), (sits t) ∧ (stands t)) ∧ (∀
      (a : T), (personal sits first a) ∧ (personal stands second a)) ∧ ¬(Retraction.Required
      ((personal sits)) True first second) := by
  intro T sits stands first second incompatible sitting standing
  exact ⟨fun e => incompatible second (e ▸ sitting) standing,fun ⟨t,s,h⟩ => incompatible t s h,fun _ => ⟨sitting,standing⟩,fun h => h.2 sitting⟩

/-- Ch. 8, pp. 176–178, Closure, cf. §8.3, pp. 188–189. Any relevant counterexample to q is
also a counterexample to p. The argument uses the belief condition for q as given. The
original Closure principle concerns being in a position to know without further empirical
investigation. -/
theorem closure {p q : W → Prop} {w : W} {b : Prop}
    {ruled relevant : W → Prop}
    (h : knows p w b ruled relevant) (imp : ∀ x, p x → q x) :
    knows q w True ruled relevant :=
  ⟨imp _ h.1,trivial,fun x r nq => h.2.2 x r (fun px => nq (imp x px))⟩

/-- A, B and C all include the actual possibility. Only the move from memory to
    inspection changes the ability to rule out possibilities. -/
inductive Pocket where | genuine | spent | oneLeft | noMoney | stolen | counterfeit
open Pocket
def money (w : Pocket) := w = genuine
def remembered (w : Pocket) := w = spent ∨ w = oneLeft ∨ w = noMoney
def inspected (w : Pocket) := remembered w ∨ w = stolen
def breakfastRange (w : Pocket) := w = genuine ∨ remembered w
def theftRange (w : Pocket) := breakfastRange w ∨ w = stolen
def billRange (w : Pocket) := theftRange w ∨ w = counterfeit

/-- Ch. 8, pp. 176–178, (1)–(2), cf. p. 188. The three original alternatives are spending it
all, spending all but one dollar and having no money in the morning. Theft then counterfeiting
enter the relevant range. The actual case is included throughout. The example grants the
beliefs and distinguishes checking the pocket from raising a new possibility. -/
theorem memory_theft_and_counterfeits :
    (knows money genuine True remembered breakfastRange) ∧ ¬(knows (fun (w : Pocket) => w ≠
      stolen) genuine True remembered theftRange) ∧ (knows money genuine True inspected
      theftRange) ∧ ¬knows money genuine True inspected billRange := by
  have a : knows money genuine True remembered breakfastRange :=
    ⟨rfl,trivial,fun _ live no => live.resolve_left no⟩
  have b : knows money genuine True inspected theftRange := by
    refine ⟨rfl,trivial,?_⟩
    rintro w (early|lost) no
    · exact .inl (early.resolve_left no)
    · exact .inr lost
  have c := new_alternative (high := billRange) b
    ⟨counterfeit,.inr rfl,(by intro e; cases e),(by rintro ((e|e|e)|e) <;> cases e)⟩
  refine ⟨a,?_,b,c.2⟩
  intro h
  rcases h.2.2 stolen (.inr rfl) (fun n => n rfl) with e|e|e <;> cases e

end PhilosophyLean.Assessment.TasteCases



namespace PhilosophyLean.Assessment.KnowledgeClaims

open TasteCases TruthNorms
open TasteCases.Pocket

variable {W C D : Type}

/-! §§8.1–8.3. The report concerns a fixed subject. An alternative in W
can be a world/time pair. A standard is a predicate on alternatives. -/

/-- §8.1, p. 179. MacFarlane grants the dogmatist a possible reason to withhold an
affirmation. The extra condition on affirmation models that concession for this occasion. A
sincere denial still needs a separate account because the denial must meet its own truth
condition. -/
theorem misleading_an_audience_about_counterfeits :
    ∀ (W : Type) (p : W → Prop) (actual fake : W) (r s : W → Prop) (belief mayAffirm mayDeny :
      Prop), (knows p actual belief r s) → ¬p fake → ¬r fake → (mayAffirm → (r fake)) → (mayDeny →
      ¬knows p actual belief r s) → ¬s fake ∧ ¬mayAffirm ∧ ¬mayDeny := by
  intro W p actual fake exclude relevant belief affirm deny knowledge wrong openCase restraint truthful
  exact ⟨fun live => openCase (knowledge.2.2 fake live wrong),fun h => openCase (restraint h),fun h => truthful h knowledge⟩

/-- pp. 181–182 n. 5. Positive and negative verdicts under the proposed
two-setting rule. Both can fail even in a completely bivalent model
at each setting. -/
def positive (k : C → Prop) (lo hi : C) := k lo ∧ k hi
def negative (k : C → Prop) (lo hi : C) := ¬k lo ∧ ¬k hi

/-- §8.1, pp. 181–182, n. 5. The proposal concerns a single conversation whose participants
cannot agree on its epistemic standard. MacFarlane asks why the speakers continue making their
claims. Private judgments and responses to a recording months later pose a further problem. -/
theorem split_standards_in_one_conversation :
    ∀ (C : Type) (k : C → Prop) (first second : C) (mayAffirm mayDeny : Prop), (k first) → ¬k
      second → (mayAffirm → (positive k first second)) → (mayDeny → (negative k first second)) →
      ¬positive k first second ∧ ¬negative k first second ∧ ¬mayAffirm ∧ ¬mayDeny := by
  intro C k first second affirm deny yes no pos neg
  have a : ¬positive k first second := fun h => no h.2
  have b : ¬negative k first second := fun h => h.1 yes
  exact ⟨a,b,fun h => a (pos h),fun h => b (neg h)⟩

/-- p. 183. Treat standard selection as the only difference for an
ordinary complement, holding fixed the evidence of the person described.
The first input records the subject's situation, then use and assessment. -/
def subjectRule (k : C → Prop) (subject : C) : Claim C := fun _ _ => k subject
def useRule (k : C → Prop) (_subject : C) : Claim C := personal k
def assessorRule (k : C → Prop) (_subject : C) : Claim C := assessed k

/-- §§8.2–3, pp. 183, 188–189. The present-tense first-person case on p. 183 makes the
subject’s situation coincide with the context of use. Self-assessment adds the coincidence on
p. 188. The proof needs only agreement on the relevant alternatives for a fixed complement. -/
theorem first_person_present_attributions :
    ∀ (W C : Type) (p : W → Prop) (actual : W) (belief : Prop) (ruled : W → Prop) (rangeAt : C → W
      → Prop) (subject useAt assessment : C), (∀ (v : W), (rangeAt subject v) ↔ (rangeAt useAt v))
      → (∀ (v : W), (rangeAt useAt v) ↔ (rangeAt assessment v)) → ((knows p actual belief ruled
      ((rangeAt subject))) ↔ (knows p actual belief ruled ((rangeAt useAt)))) ∧ ((knows p actual
      belief ruled ((rangeAt useAt))) ↔ (knows p actual belief ruled ((rangeAt assessment)))) := by
  intro W C p w b ruled ranges subject u a su ua
  have transfer (x y : C) (eq : ∀ v, ranges x v ↔ ranges y v) :
      knows p w b ruled (ranges x) ↔ knows p w b ruled (ranges y) :=
    ⟨fun h => (stricter_standard (fun v => (eq v).mpr) h).2,fun h => (stricter_standard (fun v => (eq v).mp) h).2⟩
  exact ⟨transfer subject u su,transfer u a ua⟩

/-- §8.2, p. 183. This uses the alternatives from the opening example, including the actual
possibility. Fred has already ruled out pickpocketing. Counterfeiting is the one remaining
false alternative his evidence does not exclude. -/
theorem what_fred_can_rule_out :
    ∀ (s : Pocket → Prop), ((knows money genuine True inspected s) ↔ ¬s counterfeit) := by
  intro s
  constructor
  · intro k fake
    rcases k.2.2 counterfeit fake (by intro e; cases e) with (e|e|e)|e <;> cases e
  · intro no
    refine ⟨rfl,trivial,?_⟩
    intro x relevant wrong
    cases x with
    | counterfeit => exact (no relevant).elim
    | genuine => exact (wrong rfl).elim
    | spent => exact .inl (.inl rfl)
    | oneLeft => exact .inl (.inr (.inl rfl))
    | noMoney => exact .inl (.inr (.inr rfl))
    | stolen => exact .inr rfl

/-- §8.2, pp. 183–184. Page 183 concerns the two dollars. Page 184 asks about having enough
for an important payment to the IRS. DeRose observes that considering Fred’s predicament can
make the same possibility relevant to the attributors. The proof makes this last condition
explicit. -/
theorem discussing_freds_tax_payment :
    ∀ (W : Type) (ordinary concerned : Pocket → Prop) (enough ruled tax discussion : W → Prop)
      (actual fake : W) (belief : Prop), ¬ordinary counterfeit → (concerned counterfeit) → ¬enough
      fake → ¬ruled fake → (tax fake) → (discussion fake) → (knows money genuine True inspected
      ordinary) ∧ ¬knows money genuine True inspected concerned ∧ ¬knows enough actual belief
      ruled tax ∧ ¬knows enough actual belief ruled discussion := by
  intro W ordinary concerned enough ruled tax discussion actual fake belief low high short no payment raises
  have fails (r : W → Prop) (relevant : r fake) : ¬knows enough actual belief ruled r :=
    fun k => no (k.2.2 fake relevant short)
  exact ⟨(what_fred_can_rule_out ordinary).mpr low,fun h => (what_fred_can_rule_out concerned).mp h high,
    fails tax payment,fails discussion raises⟩

/-- §8.2, pp. 184–186, (3), (8). Stanley suggests taking the coffee-shop question (3) as if it
concerned the subject in the attributor’s situation, as in (8). Schaffer applies this strategy
to the payment case. Transferring Fred’s grounds to our practical circumstances would reverse
the verdict used to support subject-sensitive invariantism. -/
theorem in_the_attributors_situation :
    ∀ (W : Type) (enough ruled speaker payer : W → Prop) (actual fake : W) (belief : Prop),
      (enough actual) → belief → (∀ (v : W), (speaker v) → ¬enough v → (ruled v)) → (payer fake) →
      ¬enough fake → ¬ruled fake → ¬speaker fake ∧ (knows enough actual belief ruled speaker) ∧
      ¬knows enough actual belief ruled payer := by
  intro W enough ruled speaker payer actual fake belief trueAt convinced meets relevant short no
  exact ⟨fun h => no (meets fake h short),⟨trueAt,convinced,meets⟩,fun h => no (h.2.2 fake relevant short)⟩

/-- §8.2, pp. 184–185, (4)–(5). MacFarlane holds the belief and its grounds fixed while
shifting the time in (4) and the subject's circumstances in (5). The reported awkwardness of
these sentences supplies the linguistic evidence. -/
theorem embedding (k : C → Prop) {lo hi : C} (y : k lo) (n : ¬k hi) :
    (∀ u a, subjectRule k lo u a ∧ ¬subjectRule k hi u a) ∧
    (∀ u a, useRule k lo u a ↔ useRule k hi u a) ∧
    (∀ u a, assessorRule k lo u a ↔ assessorRule k hi u a) :=
  ⟨fun _ _ => ⟨y,n⟩,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

/-- §8.3, p. 188, n. 10. An alternative is a world and time together. The witness rules out
points at times other than two and keeps the two o’clock point of each world. The belief about
the time is given. -/
theorem one_and_two_in_the_same_world :
    ∀ (W T : Type) (actual : W) (one two : T) (s : W × T → Prop), one ≠ two → (s ((actual , one)))
      → (∀ (r : W × T → Prop), (knows (fun (x : W × T) => (Prod.snd x) = two) ((actual , two))
      True r s) → (r ((actual , one)))) ∧ (∃ (r : W × T → Prop), (knows (fun (x : W × T) =>
      (Prod.snd x) = two) ((actual , two)) True r s) ∧ (∀ (w : W), ¬(∀ (t : T), (r ((w , t)))))) := by
  intro W T actual one two s different relevant
  refine ⟨fun r k => k.2.2 (actual,one) relevant different,?_⟩
  exact ⟨fun x => x.2 ≠ two,⟨rfl,trivial,fun _ _ h => h⟩,fun _ all => all two rfl⟩

/-- pp. 188–189. The same standard is used to evaluate the complement
at the actual point and at each candidate alternative. The ability to
exclude a point depends on the subject's actual situation, not on s. -/
def atIndex (p : (W → Prop) → W → Prop) (bel : W → (W → Prop) → Prop)
    (exclude : W → W → Prop) (actual : W) (s : W → Prop) :=
  knows (p s) actual (bel actual s) (exclude actual) s

def report (p : (W → Prop) → W → Prop) (bel : W → (W → Prop) → Prop)
    (exclude : W → W → Prop) (whereAt : C → W) (rangeAt : C → W → Prop) : Claim C :=
  fun u a => atIndex p bel exclude (whereAt u) (rangeAt a)

/-- §8.3, pp. 188–189, Relativist postsemantics. A point combines a world and a time. The same
set of relevant alternatives enters the belief condition, the evaluation of the complement at
the actual point and its evaluation at the alternatives. -/
theorem closedReport (p : (W → Prop) → W → Prop) (bel : W → (W → Prop) → Prop)
    (exclude : W → W → Prop) (point : C → W) (rangeAt : C → W → Prop)
    (d : D) (u a : C) :
    close point (fun _ => ()) rangeAt
        (fun x _ s (_ : D) => atIndex p bel exclude x s) u a ↔
    report p bel exclude point rangeAt u a :=
  ⟨fun h => h d, fun h _ => h⟩

/-- §8.3, pp. 188–189, cf. Ch. 8, pp. 176–178, Closure. An alternative where q fails at s is
one where p fails at s. The complement may evaluate differently at other standards, as when it
contains another knowledge attribution. -/
theorem indexedClosure (p q : (W → Prop) → W → Prop)
    (bel : W → (W → Prop) → Prop) (ex : W → W → Prop) (x : W) (s : W → Prop)
    (h : atIndex p bel ex x s) (step : ∀ y, p s y → q s y) :
    atIndex q (fun _ _ => True) ex x s :=
  closure h step

/-- §8.3, pp. 188–189, Semantics for “knows”. The clause for knowledge depends on the facts,
belief and ability to exclude alternatives at the world and time in question. Only exclusion
of counterexamples within the selected range matters to this comparison. -/
theorem fixedStandard (p : (W → Prop) → W → Prop)
    (bel : W → (W → Prop) → Prop) (ex : W → W → Prop) (x y : W) (s : W → Prop)
    (fact : p s x ↔ p s y) (belief : bel x s ↔ bel y s)
    (ev : ∀ z, s z → ¬p s z → (ex x z ↔ ex y z)) :
    atIndex p bel ex x s ↔ atIndex p bel ex y s := by
  exact ⟨fun h => ⟨fact.mp h.1,belief.mp h.2.1,
       fun z r n => (ev z r n).mp (h.2.2 z r n)⟩,
    fun h => ⟨fact.mpr h.1,belief.mpr h.2.1,
       fun z r n => (ev z r n).mpr (h.2.2 z r n)⟩⟩

/-- Ch. 8, pp. 177–178, context B, cf. §8.3, p. 189. In context B the speaker answers a
challenge by looking in the pocket. The range stays fixed while the grounds change. For the
negative result the proof uses the implication from having the two dollars to the money’s not
having been stolen. -/
theorem looking_in_ones_pocket :
    ¬knows money genuine True remembered theftRange ∧ (knows money genuine True inspected
      theftRange) ∧ (theftRange stolen) ∧ ¬remembered stolen ∧ (inspected stolen) := by
  refine ⟨?_,memory_theft_and_counterfeits.2.2.1,.inr rfl,?_,.inr rfl⟩
  · intro h
    apply memory_theft_and_counterfeits.2.1
    apply closure h
    rintro _ rfl e
    cases e
  · rintro (e|e|e) <;> cases e

/-- §8.3, pp. 188–189, Semantics for “knows”. The actual point, truth conditions, belief and
powers of exclusion stay fixed. For necessity, failure of the universal exclusion condition
gives a counterexample by classical reasoning. -/
theorem exactLoss {p : W → Prop} {actual : W} {b : Prop}
    {ruled old later : W → Prop} (k : knows p actual b ruled old) :
    ¬knows p actual b ruled later ↔
      ∃ z, later z ∧ ¬old z ∧ ¬p z ∧ ¬ruled z := by
  constructor
  · intro lost
    apply Classical.byContradiction
    intro none
    apply lost
    refine ⟨k.1,k.2.1,?_⟩
    intro z r n
    exact Classical.byContradiction (fun missing =>
      none ⟨z,r,fun o => missing (k.2.2 z o n),n,missing⟩)
  · rintro ⟨z,r,_,n,e⟩
    exact (new_alternative (high := later) k ⟨z,r,n,e⟩).2

/-- Ch. 8, pp. 177–178, contexts A and B, §8.3, pp. 188–189. This comparison holds the post-
inspection evidence fixed. Moving from A to B adds an alternative, but the speaker already has
the means to rule it out. -/
theorem ruling_out_the_newly_relevant_possibility :
    (theftRange stolen) ∧ ¬breakfastRange stolen ∧ (knows money genuine True inspected
      breakfastRange) ∧ (knows money genuine True inspected theftRange) := by
  have k := memory_theft_and_counterfeits.2.2.1
  refine ⟨.inr rfl,?_,(stricter_standard (low := breakfastRange) (fun _ h => .inl h) k).2,k⟩
  rintro (e|e|e|e) <;> cases e

/-- §§8.3, 8.5, pp. 188–189, 194–196. The complement of each higher-order attribution
evaluates John’s knowledge at the same standard that the outer clause uses. John’s two belief
predicates are separate. Only factivity is used in the inference. -/
theorem factivity_of_nested_knowledge :
    ∀ (W : Type) (p : (W → Prop) → W → Prop) (johnBelieves johnBelievesHeKnows hannahBelieves : W
      → (W → Prop) → Prop) (johnExcludes hannahExcludes : W → W → Prop) (actual : W) (s : W →
      Prop), ((atIndex (fun (t : W → Prop) (v : W) => (atIndex p johnBelieves johnExcludes v t))
      johnBelievesHeKnows johnExcludes actual s) → (p s actual)) ∧ ¬((atIndex (fun (t : W → Prop)
      (v : W) => (atIndex p johnBelieves johnExcludes v t)) johnBelievesHeKnows johnExcludes
      actual s) ∧ (atIndex (fun (t : W → Prop) (v : W) => ¬atIndex p johnBelieves johnExcludes v
      t) hannahBelieves hannahExcludes actual s)) := by
  intro W p johnBelieves johnBelievesHeKnows hannahBelieves johnExcludes hannahExcludes actual s
  exact ⟨fun h => h.1.1,fun h => h.2.1 h.1.1⟩

/-- §8.4.1, pp. 190–192, (10)–(12), n. 12. In (10)–(12) the content concerns Sam’s position
yesterday. The two rules select relevant alternatives differently for that original act. A
fresh monadic truth ascription uses today’s circumstances on both accounts. -/
theorem sams_assertion_and_its_present_content :
    ∀ (C : Type) (k : C → Prop) (yesterday today : C), (k yesterday) → ¬k today → ¬(monadicTrue
      ((personal k)) today today) ∧ ¬(monadicTrue ((assessed k)) today today) ∧ (∀ (a : C),
      (personal k yesterday a) ∧ ¬personal k today a) ∧ ¬(∃ (a : C), (assessed k yesterday a) ∧
      ¬assessed k today a) ∧ ¬(Retraction.Required ((personal k)) True yesterday today) ∧
      (Retraction.Required ((assessed k)) True yesterday today) := by
  intro C k yesterday today yes no
  have opposite := (divergent_accuracy k yes no).1
  have rules := Retraction.diagonal_agreement_off_diagonal_retraction k yes no
  exact ⟨no,no,fun _ => ⟨yes,no⟩,fun ⟨a,h⟩ => opposite a h,rules.2.2.2,rules.2.2.1⟩

/-- §§8.3, 8.4.1, pp. 189–190, cf. §5.3, p. 104. A single knowledge relation can have an
extension varying with relevant alternatives. The nonindexical contextualist takes the
alternatives from use, as in the projection T* of ch. 5. -/
theorem useProjection (p : (W → Prop) → W → Prop) (bel : W → (W → Prop) → Prop)
    (ex : W → W → Prop) (point : C → W) (rangeAt : C → W → Prop) :
    (∀ u a, reflexiveProjection (report p bel ex point rangeAt) u a ↔
      atIndex p bel ex (point u) (rangeAt u)) ∧
    fixedExtension (reflexiveProjection (report p bel ex point rangeAt)) :=
  ⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

/-- §8.1, pp. 179–181 and n. 4. The contract and banknote exchanges are presented as
unnatural, in contrast to the clarification of “tall.” Inability to clarify is a conditional
premise in this reconstruction. MacFarlane considers semantic blindness and the explanatory
burden it would bring. -/
theorem explaining_ones_own_knowledge_claim :
    ∀ (U : Type) (depends aware canClarify : U → Prop) (claim : U), (∀ (u : U), (aware u) →
      (depends u) → (canClarify u)) → ¬canClarify claim → ((depends claim) → ¬aware claim) ∧
      ((aware claim) → ¬depends claim) ∧ ¬((depends claim) ∧ (aware claim)) := by
  intro U depends aware canClarify claim expected fails
  have clash : depends claim → aware claim → False := fun d a => fails (expected claim a d)
  exact ⟨clash,fun a d => clash d a,fun h => clash h.1 h.2⟩

/-- §8.1, p. 181. The restricted predicate records the comparison class fixed in each original
use. MacFarlane contrasts the natural response to these height judgments with the challenge to
the earlier claim to know one has two dollars. -/
theorem chiara_and_the_two_comparison_classes :
    ∀ (C K : Type) (comparison : C → K) (tall : K → Prop) (joe sarah : C), (tall ((comparison
      joe))) → ¬(tall ((comparison sarah))) → (comparison joe) ≠ (comparison sarah) ∧ (∀ (a : C),
      (personal (fun (c : C) => (tall ((comparison c)))) joe a) ∧ ¬(personal (fun (c : C) => (tall
      ((comparison c)))) sarah a)) ∧ ¬(Retraction.Required ((personal (fun (c : C) => (tall
      ((comparison c)))))) True joe sarah) := by
  intro C K comparison tall joe sarah yes no
  exact ⟨fun e => no (e ▸ yes),fun _ => ⟨yes,no⟩,fun h => h.2 yes⟩

/-- §§8.3, 8.5, pp. 188–189, 194–196. Here the complement and belief can depend on the
standard. Even a point previously included can become a counterexample. The point of
attribution and the subject's exclusion powers remain fixed. -/
theorem indexedLoss (p : (W → Prop) → W → Prop) (bel : W → (W → Prop) → Prop)
    (ex : W → W → Prop) (x : W) (s t : W → Prop)
    (k : atIndex p bel ex x s) :
    ¬atIndex p bel ex x t ↔
      ¬p t x ∨ ¬bel x t ∨
      ∃ z, t z ∧ ¬p t z ∧ ¬ex x z ∧ (¬s z ∨ p s z) := by
  constructor
  · intro loss
    by_cases truth : p t x
    · by_cases b : bel x t
      · right
        right
        apply Classical.byContradiction
        intro none
        apply loss
        refine ⟨truth,b,?_⟩
        intro z r n
        apply Classical.byContradiction
        intro u
        apply none
        refine ⟨z,r,n,u,?_⟩
        by_cases old : s z
        · exact .inr (Classical.byContradiction (fun f => u (k.2.2 z old f)))
        · exact .inl old
      · exact .inr (.inl b)
    · exact .inl truth
  · rintro (f|b|⟨z,r,n,u,_⟩) h
    · exact f h.1
    · exact b h.2.1
    · exact u (h.2.2 z r n)

end PhilosophyLean.Assessment.KnowledgeClaims
