namespace Recheck.WittgensteinStudy

/- 《哲学研究》§§48、64。先把方格按一条读序排好。
每个长方形横占相邻两格，边界从第一格算起。-/
variable {Name Colour : Type}

def unpack (tile : Name → Colour × Colour) : List Name → List Colour
  | [] => []
  | b :: rest => (tile b).1 :: (tile b).2 :: unpack tile rest

theorem squareCount (tile : Name → Colour × Colour) (s : List Name) :
    (unpack tile s).length = 2 * s.length := by
  induction s with
  | nil => rfl
  | cons b s ih => simp only [unpack, List.length_cons, ih]; omega

/-- 按两格一组读回名字。各长方形都能凭颜色对认出，恰好足以从任一展开恢复原字串。 -/
theorem recoverNames (tile : Name → Colour × Colour) :
    (∀ s t, unpack tile s = unpack tile t → s = t) ↔
    (∀ b c, tile b = tile c → b = c) := by
  constructor
  · intro h b c eq
    have same := h [b] [c] (by simp only [unpack, eq])
    exact (List.cons.inj same).1
  · intro h s
    induction s with
    | nil => intro t eq; cases t <;> simp_all [unpack]
    | cons b s ih =>
      intro t eq
      cases t with
      | nil => contradiction
      | cons c t =>
        have same := List.cons.inj eq
        have more := List.cons.inj same.2
        rw [h b c (Prod.ext same.1 more.1), ih t more.2]

/-- 反过来从任意方格串出发。连所有两格串都能写出，才写得出每个偶数长串。 -/
theorem coverEven (tile : Name → Colour × Colour) :
    (∀ t : List Colour, (∃ s, unpack tile s = t) ↔ ∃ k, t.length = 2 * k) ↔
    (∀ x y, ∃ b, tile b = (x, y)) := by
  constructor
  · intro h x y
    obtain ⟨s, hs⟩ := (h [x, y]).2 ⟨1, rfl⟩
    cases s with
    | nil => contradiction
    | cons b s =>
      have same := List.cons.inj hs
      exact ⟨b, Prod.ext same.1 (List.cons.inj same.2).1⟩
  · intro h t
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s.length, squareCount tile s⟩
    · rintro ⟨k, hk⟩
      induction k generalizing t with
      | zero =>
        cases t with
        | nil => exact ⟨[], rfl⟩
        | cons => simp at hk
      | succ k ih =>
        match t with
        | [] => exact ⟨[], rfl⟩
        | [x] => simp only [List.length_cons, List.length_nil] at hk; omega
        | x :: y :: rest =>
          obtain ⟨b, hb⟩ := h x y
          obtain ⟨s, hs⟩ := ih rest (by simp only [List.length_cons] at hk; omega)
          exact ⟨b :: s, by simp only [unpack, hb, hs]⟩

inductive Swatch where
  | R | G | W | S

open Swatch

/-- §64 只列举 U 和 V，方向在此另定。 -/
inductive PairName where
  | U | V

def sample : PairName → Swatch × Swatch
  | .U => (R, G)
  | .V => (G, W)

theorem twoNames :
    unpack sample [.U, .V] = [R, G, G, W] ∧
    (∀ s t, unpack sample s = unpack sample t → s = t) ∧
    ¬ ∃ s, unpack sample s = [G, R] := by
  refine ⟨rfl, (recoverNames sample).2 ?_, ?_⟩
  · intro b c h
    cases b <;> cases c <;> simp_all [sample]
  · rintro ⟨s, eq⟩
    cases s with
    | nil => contradiction
    | cons b s => cases b <;> simp [unpack, sample] at eq

/-- §48 的九格字串。即使每对颜色都能命名，整串仍不能恰好分成完整的两格组。 -/
theorem nineSquares (tile : Name → Swatch × Swatch) :
    ¬ ∃ s, unpack tile s = [R, R, S, G, G, G, R, W, W] := by
  rintro ⟨s, eq⟩
  have h := squareCount tile s
  rw [eq] at h
  change 9 = 2 * s.length at h
  omega

/- §86，Wittgenstein Project 电子本第 72、73 个 PDF 页面。
第一图逐行平读。第二图左栏第四行到右栏第一行，另三行到右栏第二、三、四行。 -/
inductive Row where
  | one | two | three | four
  deriving DecidableEq

open Row

def arrow : Row → Row
  | one => two
  | two => three
  | three => four
  | four => one

def back : Row → Row
  | one => four
  | two => one
  | three => two
  | four => three

variable {Result : Type}

/-- 固定右栏，若每条命令按两图得到的结果都相同，四行的结果必定全同。 -/
theorem sameColumn (r : Row → Result) :
    (∀ i, r (arrow i) = r i) ↔ ∀ i j, r i = r j := by
  constructor
  · intro h i j
    have firstRow (k : Row) : r k = r one := by
      cases k with
      | one => rfl
      | two => exact h one
      | three => exact (h two).trans (h one)
      | four => exact (h four).symm
    exact (firstRow i).trans (firstRow j).symm
  · exact fun h i => h (arrow i) i

/-- 若可重排右栏，换图后保住每条命令的结果，逐行恰须如此重排。 -/
theorem changeColumn (old fresh : Row → Result) :
    (∀ i, fresh (arrow i) = old i) ↔ ∀ i, fresh i = old (back i) := by
  constructor
  · intro h i
    have loop : arrow (back i) = i := by cases i <;> rfl
    exact (congrArg fresh loop).symm.trans (h (back i))
  · intro h i
    have loop : back (arrow i) = i := by cases i <;> rfl
    exact (h (arrow i)).trans (congrArg old loop)

/-- 每个受试的左栏记号只试一次。另约定至多容许一个误取。 -/
def withinOne (tested : Row → Prop) (reply rule : Row → Result) : Prop :=
  ∃ e, ∀ i, tested i → i ≠ e → reply i = rule i

/-- 对两种读法都能按至多一次失误解释的答卷存在，当且仅当
受试记号中两种读法给出不同答案的至多有两个。-/
theorem ambiguousTest (tested : Row → Prop) (a b : Row → Result) :
    (∃ reply, withinOne tested reply a ∧ withinOne tested reply b) ↔
    ∃ i j, ∀ k, tested k → a k ≠ b k → k = i ∨ k = j := by
  constructor
  · rintro ⟨reply, ⟨i, ha⟩, ⟨j, hb⟩⟩
    refine ⟨i, j, ?_⟩
    intro k t diff
    by_cases hi : k = i
    · exact .inl hi
    by_cases hj : k = j
    · exact .inr hj
    exact False.elim (diff ((ha k t hi).symm.trans (hb k t hj)))
  · rintro ⟨i, j, h⟩
    refine ⟨fun k => if k = i then b k else a k, ⟨i, ?_⟩, ⟨j, ?_⟩⟩
    · intro k _ ne
      exact if_neg ne
    · intro k t ne
      by_cases eq : k = i
      · exact if_pos eq
      simp only [if_neg eq]
      exact Classical.byContradiction (fun d => eq ((h k t d).resolve_right ne))

/-- 两图与同一套四张互异的石料图。试首两行可有歧义，添试第三行即可排除这一歧义。 -/
theorem threeCommands (r : Row → Result) (distinct : ∀ i j, r i = r j → i = j) :
    (∃ reply, withinOne (fun k => k = one ∨ k = two) reply r ∧
      withinOne (fun k => k = one ∨ k = two) reply (fun k => r (arrow k))) ∧
    ¬ (∃ reply, withinOne (fun k => k ≠ four) reply r ∧
      withinOne (fun k => k ≠ four) reply (fun k => r (arrow k))) := by
  constructor
  · exact (ambiguousTest _ _ _).2 ⟨one, two, fun _ h _ => h⟩
  · intro h
    obtain ⟨i, j, hits⟩ := (ambiguousTest _ _ _).1 h
    have diff (k : Row) : r k ≠ r (arrow k) := by
      intro eq
      have bad := distinct k (arrow k) eq
      cases k <;> contradiction
    have x := hits one (by decide) (diff one)
    have y := hits two (by decide) (diff two)
    have z := hits three (by decide) (diff three)
    cases i <;> cases j <;> simp at x y z

end Recheck.WittgensteinStudy
