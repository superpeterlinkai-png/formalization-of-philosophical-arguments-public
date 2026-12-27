import PhilosophyLean.FregeRussellBooks

/- 尼科德，Proceedings of the Cambridge Philosophical Society 19，32–41 页。
   与罗素《数学哲学导论》148–152 页对读。先保留式的形状，然后单独解释真假。
   Ded 有且仅有图式 III 的任一代入例和规则 II。式的形成由 Form 负责。 -/
namespace Recheck.Nicod

open PhilosophyLean.Russell.Book.Conclusion
inductive Form where
  | letter (i : Nat)
  | stroke (p q : Form)

infixr:71 " ⋏ " => Form.stroke
def N (p : Form) := p ⋏ p
def I (p q : Form) := p ⋏ N q
def O (p q : Form) := N p ⋏ N q
def C (p q : Form) := N (p ⋏ q)
def A (p q r : Form) := p ⋏ (q ⋏ r)
def B (p q s : Form) := I (s ⋏ q) (p ⋏ s)
def law (p q r s t : Form) := A p q r ⋏ (I t t ⋏ B p q s)

inductive Ded : Form → Prop where
  | prop (p q r s t : Form) : Ded (law p q r s t)
  | rule {p r q : Form} : Ded (p ⋏ (r ⋏ q)) → Ded p → Ded q

def subst (f : Nat → Form) : Form → Form
  | .letter n => f n
  | .stroke p q => subst f p ⋏ subst f q

def eval (v : Nat → Bool) : Form → Bool
  | .letter n => v n
  | .stroke p q => bar (eval v p) (eval v q)

variable {x y z : Form}

-- @2676 对可推的式中各个字母作统一代入，所得仍可推。|尼科德第 35 页已按图式理解 III，非只断言一串固定的字。对读罗素第 151 页注 36。
theorem substitute (f : Nat → Form) (h : Ded x) : Ded (subst f x) := by
  induction h with
  | prop p q r s t => exact Ded.prop (subst f p) (subst f q) (subst f r) (subst f s) (subst f t)
  | rule _ _ ih j => exact Ded.rule ih j

-- @2677 凡按这两条构造推得的式，在每一个二值赋值下为真。|只在这个方向用原库的两条真值检查。下文的演绎不借此返回可推性。
theorem sound (v : Nat → Bool) (h : Ded x) : eval v x = true := by
  induction h with
  | prop p q r s t => exact nicod (eval v p) (eval v q) (eval v r) (eval v s) (eval v t)
  | @rule p r q _ _ ih j => exact nicod_step (eval v p) (eval v q) (eval v r) ih j

-- @2677 可以把前件和通常的蕴涵式分两次提交，取得后件。|规则 II 的 r 取成 q。一般的规则 II 只取嵌套右边的最后一项。
theorem mp (h : Ded (I x y)) (p : Ded x) : Ded y := Ded.rule h p

-- @2676 若可推出 p｜(q｜r)，则对任一式 s，都可推出「(s｜q) 蕴涵 (p｜s)」。|第 35 页。此时还不能用一般三段论。r 从后式消失。
theorem twist (s : Form) (h : Ded (x ⋏ (y ⋏ z))) : Ded (I (s ⋏ y) (x ⋏ s)) :=
  Ded.rule (Ded.prop x y z s s) h

-- @2676 对任意 s、u、t，把 t 对自身的蕴涵式写作 I(t,t)，则从 u ⋏ (I(t,t) ⋏ s) 到 (s ⋏ I(t,t)) ⋏ u 的整个蕴涵式可证。|第 36 页 a 至 c。每处小写字母都可代任意式。a 由 III 的前三个位置同放 t 取得。
theorem movePi (s u t : Form) :
    Ded (I (u ⋏ (I t t ⋏ s)) ((s ⋏ I t t) ⋏ u)) := by
  have a := Ded.prop t t t s t
  have b : Ded (I (s ⋏ I t t) (I t t ⋏ s)) := twist s a
  exact twist u b

-- @2676 对任意 p、q、r、s、t，令 A 为 p ⋏ (q ⋏ r)，B 为「(s ⋏ q) 蕴涵 (p ⋏ s)」，则笔画式 (B ⋏ I(t,t)) ⋏ A 可证，其中 I(t,t) 是 t 蕴涵自身。|第 36 页 d。这里只改变嵌套位置，未抽出任何一个合取项。
theorem swing (p q r s t : Form) : Ded ((B p q s ⋏ I t t) ⋏ A p q r) :=
  mp (movePi (B p q s) (A p q r) t) (Ded.prop p q r s t)

-- @2676 从 III 和规则 II 推出任一式蕴涵自身。|第 36–37 页 e 至 f。显式构造 T 和 P，填掉作者寻找证明时暂留的变量，未预借恒等、换位或真值检查。
theorem identity (t : Form) : Ded (I t t) := by
  let π := I t t
  let Q₁ := B t t t
  let T := π ⋏ (π ⋏ Q₁)
  let p := Q₁ ⋏ π
  let P := p ⋏ π
  let Q := B p t t
  have a : Ded T := Ded.prop t t t t t
  have c : Ded (I T P) := movePi Q₁ π t
  have d : Ded ((Q ⋏ π) ⋏ P) := swing p t (N t) t t
  have e : Ded (I ((Q ⋏ π) ⋏ P) (T ⋏ (Q ⋏ π))) := twist (Q ⋏ π) c
  exact Ded.rule (mp e d) a

-- @2676 任给 s 和 p，整个蕴涵式「若 s ⋏ p，则 p ⋏ s」可证。|第 37 页 Permutation。先取得蕴涵本身。
theorem perm (s p : Form) : Ded (I (s ⋏ p) (p ⋏ s)) := twist s (identity p)

-- @2677 若笔画式 x ⋏ y 可证，则 y ⋏ x 也可证。|区分证明换序公式和以它处理眼前的一式。
theorem turn (h : Ded (x ⋏ y)) : Ded (y ⋏ x) := mp (perm x y) h

-- @2676 两个相同项的析取蕴涵该项。|第 37 页 Tautology，对应《原理》第一条形式命题。对否定式作恒等，再倒换。
theorem contraction (p : Form) : Ded (I (O p p) p) := turn (identity (N p))

-- @2676 s 蕴涵 p 与 s 的否定所作的笔画式。|第 37 页 Addition。给 p 代入否定式可得通常的析取添加。
theorem add (s p : Form) : Ded (I s (p ⋏ N s)) := by
  have a := turn (perm (N s) p)
  have b : Ded (I (s ⋏ N s) (N (p ⋏ N s) ⋏ s)) := twist s a
  exact turn (mp b (identity s))

-- @2676 由 p 的否定可推出任意 s 与 p 构成的笔画式。|第 37 页底部的引理，须用两次倒换和一次恒等。
theorem negative (p s : Form) : Ded (I (N p) (s ⋏ p)) := by
  have a := turn (perm p s)
  have b : Ded (I (N p ⋏ p) (N (s ⋏ p) ⋏ N p)) := twist (N p) a
  exact turn (mp b (turn (identity p)))

-- @2676 已经推得 p｜(q｜r)，就能推出 p 蕴涵 r。|第 38 页在 III 上做的化简，这里让中间项任取。没有把去左合取当成现成的规则。
theorem last {p q r : Form} (d : Ded (p ⋏ (q ⋏ r))) : Ded (I p r) := by
  have h : Ded (I (p ⋏ (q ⋏ r)) (N r ⋏ p)) := twist p (negative r q)
  exact turn (mp h d)

-- @2676 任给 p、q、r、s，从 p ⋏ (q ⋏ r) 到「(s ⋏ q) 蕴涵 (p ⋏ s)」的整个蕴涵式可证。|第 38 页 S′。此处不再要求事先有 P 的证明。
theorem twisted (p q r s : Form) : Ded (I (A p q r) (B p q s)) :=
  last (Ded.prop p q r s r)

-- @2676 任给 q、s、u，令 A 为 (q ⋏ s) ⋏ u，B 为 (s ⋏ q) ⋏ u，则笔画式 N(A) ⋏ B 可证。|第 38 页 a、b。以两次 S′ 和换位来理顺 S′ 中倒着的项。
theorem straight (q s u : Form) : Ded (N ((q ⋏ s) ⋏ u) ⋏ ((s ⋏ q) ⋏ u)) := by
  have a := turn (mp (twisted (q ⋏ s) (s ⋏ q) (s ⋏ q) u) (perm q s))
  have b := mp (twisted ((s ⋏ q) ⋏ u) (u ⋏ (s ⋏ q)) (u ⋏ (s ⋏ q))
      (N ((q ⋏ s) ⋏ u))) (perm (s ⋏ q) u)
  exact turn (mp b a)

-- @2676 任给 p、q、r、s，从 p ⋏ (q ⋏ r) 到「(q ⋏ s) 蕴涵 (p ⋏ s)」的整个蕴涵式可证。|去掉原来 s、q 的倒序。r 任取，后式只用 q。
theorem syll (p q r s : Form) :
    Ded (I (A p q r) (I (q ⋏ s) (p ⋏ s))) := by
  let S := I (q ⋏ s) (p ⋏ s)
  have b := straight q s (N (p ⋏ s))
  have c := mp (twisted (A p q r) (B p q s) (B p q s) (N S)) (twisted p q r s)
  exact mp c b

-- @2675 任给 p、q、r，整个式子「若 p 蕴涵 q，则若 q 蕴涵 r 就有 p 蕴涵 r」可证。|把第三项换成 q，末项换成 r 与自身的笔画式。这里还保留蕴涵和析取在本语言中各自的展开。
theorem chain (p q r : Form) :
    Ded (I (I p q) (I (I q r) (I p r))) := syll p q q (N r)

-- @2660 若从 x 到 y 和从 y 到 z 的蕴涵式都可证，则从 x 到 z 的蕴涵式也可证。|不是直接借用 Lean 函数复合。
theorem compose (h : Ded (I x y)) (j : Ded (I y z)) : Ded (I x z) :=
  mp (mp (chain x y z) h) j

-- @2676 任给 q 和 p，整个蕴涵式「若 q，则 (q ⋏ p) ⋏ p」可证。|第 38–39 页引理 L。把 L 从「q 蕴涵 L」中取出需要第二段和收缩。
theorem lemmaL (q p : Form) : Ded (I q ((q ⋏ p) ⋏ p)) := by
  let Y := N p ⋏ p
  let Z := (q ⋏ p) ⋏ p
  let L := I q Z
  have one := syll p q q p
  have two : Ded (I q (I (q ⋏ p) (N p))) := compose (add q p) one
  have three := syll (q ⋏ p) (N p) (N p) p
  have four : Ded (I q Y) := mp (add Y q) (turn (identity p))
  have a : Ded (I q L) := compose (compose two three) (mp (chain q Y Z) four)
  have b : Ded (I (N L) q) := turn (compose (negative q (N Z)) (perm (N Z) q))
  exact mp (contraction L) (compose b a)

-- @2673 p 蕴涵 q 与 r 的笔画式，由此可换得 q 蕴涵 p 与 r 的笔画式。|第 39 页正式给出的 Association，两边共用 r。第 36 页提纲右边印作 s，不能独立另取。
theorem association (p q r : Form) :
    Ded (I (I p (q ⋏ r)) (I q (p ⋏ r))) :=
  compose (syll p (q ⋏ r) (q ⋏ r) r)
    (mp (chain q ((q ⋏ r) ⋏ r) (p ⋏ r)) (lemmaL q r))

-- @2676 对任意 p、q，蕴涵式「若 q，则 p 或 q」可证。|第 37 页。添加式中用 p 的否定替换那个任取的式。
theorem second (p q : Form) : Ded (I q (O p q)) := add q (N p)

-- @2676 任给 p、q，蕴涵式「若 p 或 q，则 q 或 p」可证。|代入两个否定式。颠倒式在语法上还得单独给出。
theorem third (p q : Form) : Ded (I (O p q) (O q p)) := perm (N p) (N q)

-- @2673 对任意 p、q、r，整个蕴涵式「若 p 或（q 或 r），则 q 或（p 或 r）」可证。|第 39 页。三处都用相应的否定式，末项仍然同一。
theorem fourth (p q r : Form) : Ded (I (O p (O q r)) (O q (O p r))) :=
  association (N p) (N q) (N r)

-- @2674 任取 p、q、r，整个蕴涵式「若 q 蕴涵 r，则 (p 或 q) 蕴涵 (p 或 r)」可证。|第 39 页 Summation。第一项代入否定，后两项在中间式中各重复。
theorem fifth (p q r : Form) : Ded (I (I q r) (I (O p q) (O p r))) :=
  mp (association (O p q) (I q r) (N (O p r)))
    (syll (N p) q q (N r))

-- @2673 提纲里的末字若另取变量 s，那个式不由这套规则推出。|第 36 页顶行。四个位置分别取真、真、假、真时，前件真而后件假。
theorem outline : ¬ Ded (I (I (.letter 0) (.letter 1 ⋏ .letter 2))
    (I (.letter 1) (.letter 0 ⋏ .letter 3))) := by
  intro h
  have bad := sound (fun i => !(i == 2)) h
  cases bad

-- @2676 罗素和尼科德对蕴涵的两种定义能互推。|第 39 页。左边直接由两种笔画嵌套，右边先否定再作析取，含有另一个双重否定。
theorem definingI (p q : Form) :
    Ded (I (I p q) (O (N p) q)) ∧ Ded (I (O (N p) q) (I p q)) :=
  ⟨mp (syll (N (N p)) p p (N q)) (contraction p),
   mp (syll p (N (N p)) (N (N p)) (N q)) (add p (N p))⟩

-- @2659 蕴涵已知时，在笔画式任一侧把后件换回前件，原式蕴涵所得式。|第 39 页下至第 40 页。两侧要分别用到三段式及排列，未预设语法对称。
theorem against (h : Ded (I x y)) (r : Form) :
    Ded (I (y ⋏ r) (x ⋏ r)) ∧ Ded (I (r ⋏ y) (r ⋏ x)) := by
  have a := mp (syll x y y r) h
  exact ⟨a,compose (compose (perm r y) a) (perm x r)⟩

-- @2659 原始笔画同「否定前项或否定后项」在系统内双向可推。|第 39–40 页。先各处理一侧，再用三段式。没有让两个公式成为同一个字串。
theorem definingBar (p q : Form) :
    Ded (I (p ⋏ q) (O (N p) (N q))) ∧ Ded (I (O (N p) (N q)) (p ⋏ q)) :=
  ⟨compose (against (contraction p) q).1 (against (contraction q) (N (N p))).2,
    compose (against (add p (N p)) (N (N q))).1 (against (add q (N q)) p).2⟩

-- @2659 若已有从一式到另一式的蕴涵，也能推出后二者否定间的逆向蕴涵。|在同一笔画的两侧依次使用上条换项规则。
theorem opposite (h : Ded (I x y)) : Ded (I (N y) (N x)) :=
  compose (against h y).1 (against h x).2

-- @2659 用原始笔画定义的合取与「非（非 p 或非 q）」双向可推。|第 40 页。把笔画的两条蕴涵分别逆否。
theorem definingC (p q : Form) :
    Ded (I (C p q) (N (O (N p) (N q)))) ∧ Ded (I (N (O (N p) (N q))) (C p q)) :=
  ⟨opposite (definingBar p q).2,opposite (definingBar p q).1⟩

/- 第 151 页注 36。把从一条确切的式出发，与默认任意公式的代入例，同列对照。 -/
def printed := law (.letter 0) (.letter 1) (.letter 2) (.letter 3) (.letter 4)

inductive Literal : Form → Prop where
  | original : Literal printed
  | step {p r q : Form} : Literal (p ⋏ (r ⋏ q)) → Literal p → Literal q

inductive Explicit : Form → Prop where
  | original : Explicit printed
  | inst (f : Nat → Form) {p : Form} : Explicit p → Explicit (subst f p)
  | step {p r q : Form} : Explicit (p ⋏ (r ⋏ q)) → Explicit p → Explicit q

-- @2676 若从恰好一串固定的字出发，只准用规则 II，那就只能得到它本身。|这是删掉代入后的对照。它不会把只印出一个式的作者解释成有意禁用代入。
theorem justOne : Literal x ↔ x = printed := by
  refine ⟨?_,fun e => e.symm ▸ Literal.original⟩
  intro h
  induction h with
  | original => rfl
  | step _ _ ih j => rw [j] at ih; cases ih

-- @2676 逐次明写统一代入，从固定印式可推的恰为原图式演绎可推的。|代入一个式时，同一字母在各处代同一式。反方向依赖 substitute。
theorem explicitIff : Explicit x ↔ Ded x := by
  constructor
  · intro h
    induction h with
    | original => exact Ded.prop _ _ _ _ _
    | inst f _ ih => exact substitute f ih
    | step _ _ ih j => exact Ded.rule ih j
  · intro h
    induction h with
    | prop p q r s t =>
      let f : Nat → Form
        | 0 => p
        | 1 => q
        | 2 => r
        | 3 => s
        | _ => t
      exact Explicit.inst f Explicit.original
    | rule _ _ ih j => exact Explicit.step ih j

-- @2676 第零个字母对自身的蕴涵式，按明许代入的 Explicit 读法可得，按 Literal 的字面读法不可得。|图式允许任意代入时可推。从只准用规则 II 的固定印式推不出来。
theorem separates : Explicit (I (.letter 0) (.letter 0)) ∧ ¬ Literal (I (.letter 0) (.letter 0)) :=
  ⟨explicitIff.mpr (identity _), fun h => by cases justOne.mp h⟩

end Recheck.Nicod
