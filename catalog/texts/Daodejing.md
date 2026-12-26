# 道德經 · Daodejing

[中国哲学导读](../CHINESE.md) · [总索引](../INDEX.md) · [版本](../SOURCES.md) · [形式记号与检查](../../corpus/chapters/README.md) · [Lean 源码](../../corpus/chapters/Daodejing.lean)

王弼本八十一章，每章选一处。经文与王弼的解释分别标明。章号和条目末三位相应。

## 目录

| 章篇 | 条目 |
| --- | --- |
| 第 1–10 章 | [DDJ-001](#ddj-001) · [DDJ-002](#ddj-002) · [DDJ-003](#ddj-003) · [DDJ-004](#ddj-004) · [DDJ-005](#ddj-005) · [DDJ-006](#ddj-006) · [DDJ-007](#ddj-007) · [DDJ-008](#ddj-008) · [DDJ-009](#ddj-009) · [DDJ-010](#ddj-010) |
| 第 11–20 章 | [DDJ-011](#ddj-011) · [DDJ-012](#ddj-012) · [DDJ-013](#ddj-013) · [DDJ-014](#ddj-014) · [DDJ-015](#ddj-015) · [DDJ-016](#ddj-016) · [DDJ-017](#ddj-017) · [DDJ-018](#ddj-018) · [DDJ-019](#ddj-019) · [DDJ-020](#ddj-020) |
| 第 21–30 章 | [DDJ-021](#ddj-021) · [DDJ-022](#ddj-022) · [DDJ-023](#ddj-023) · [DDJ-024](#ddj-024) · [DDJ-025](#ddj-025) · [DDJ-026](#ddj-026) · [DDJ-027](#ddj-027) · [DDJ-028](#ddj-028) · [DDJ-029](#ddj-029) · [DDJ-030](#ddj-030) |
| 第 31–37 章 | [DDJ-031](#ddj-031) · [DDJ-032](#ddj-032) · [DDJ-033](#ddj-033) · [DDJ-034](#ddj-034) · [DDJ-035](#ddj-035) · [DDJ-036](#ddj-036) · [DDJ-037](#ddj-037) |
| 第 38–47 章 | [DDJ-038](#ddj-038) · [DDJ-039](#ddj-039) · [DDJ-040](#ddj-040) · [DDJ-041](#ddj-041) · [DDJ-042](#ddj-042) · [DDJ-043](#ddj-043) · [DDJ-044](#ddj-044) · [DDJ-045](#ddj-045) · [DDJ-046](#ddj-046) · [DDJ-047](#ddj-047) |
| 第 48–57 章 | [DDJ-048](#ddj-048) · [DDJ-049](#ddj-049) · [DDJ-050](#ddj-050) · [DDJ-051](#ddj-051) · [DDJ-052](#ddj-052) · [DDJ-053](#ddj-053) · [DDJ-054](#ddj-054) · [DDJ-055](#ddj-055) · [DDJ-056](#ddj-056) · [DDJ-057](#ddj-057) |
| 第 58–67 章 | [DDJ-058](#ddj-058) · [DDJ-059](#ddj-059) · [DDJ-060](#ddj-060) · [DDJ-061](#ddj-061) · [DDJ-062](#ddj-062) · [DDJ-063](#ddj-063) · [DDJ-064](#ddj-064) · [DDJ-065](#ddj-065) · [DDJ-066](#ddj-066) · [DDJ-067](#ddj-067) |
| 第 68–77 章 | [DDJ-068](#ddj-068) · [DDJ-069](#ddj-069) · [DDJ-070](#ddj-070) · [DDJ-071](#ddj-071) · [DDJ-072](#ddj-072) · [DDJ-073](#ddj-073) · [DDJ-074](#ddj-074) · [DDJ-075](#ddj-075) · [DDJ-076](#ddj-076) · [DDJ-077](#ddj-077) |
| 第 78–81 章 | [DDJ-078](#ddj-078) · [DDJ-079](#ddj-079) · [DDJ-080](#ddj-080) · [DDJ-081](#ddj-081) |

表中编号可跳至相应条目。下文各节可展开查看完整证明。

## DDJ-001

**可道之道与常道**

《道德經》 · [王弼本 · 第一章](<https://zh.wikisource.org/w/index.php?oldid=14096719#一章>)

> 道可道，非常道

王弼注以「指事造形」说明可道的限度。

**形式逻辑**　条件推论

X 所论之道 · S 可用言说规定 · C 是常道

~~~text
∀ (X : 𝒰) (S C : X ⟶ Prop), (∀ x, S(x) ⟶ ¬ C(x)) ⟶ ∀ x, C(x) ⟶ ¬ S(x)
~~~

**回译**　若可用言说规定的道均不属常道，则凡属常道者均不能由言说如此规定。

**范围与前提**　把首尾两处名词性的「道」放在同一对象域内，取可被言说规定为条件。结论只约束这种规定活动。

用于　[DDJ-025 · 「字之曰道」能否定其形](#ddj-025)

[Lean 4 · constantEscapesFixing](../../corpus/chapters/Daodejing.lean#L6-L9)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem constantEscapesFixing (X : Type) (S C : X → Prop)
    (limit : ∀ x, (S x) → ¬ (C x)) :
    ∀ x, (C x) → ¬ (S x) := by
  exact fun x hc hs => limit x hs hc
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-002

**长短在同一次比较中成立**

《道德經》 · [王弼本 · 第二章](<https://zh.wikisource.org/w/index.php?oldid=14096719#二章>)

> 長短相較

「相較」使一物之长获得参照，另一物相对于它的短也随这次比较一并显出。

**形式逻辑**　关系重构

X 比较项 · L(x,y) 甲较乙长 · S(y,x) 乙较甲短

~~~text
∀ (X : 𝒰) (L S : X ⟶ X ⟶ Prop), (∀ x y, L(x,y) ↔ S(y,x)) ⟶ ∀ x, (∃ y, S(y,x)) ↔
∃ y, L(x,y)
~~~

**回译**　若甲长于乙当且仅当乙短于甲，则对每一甲，有东西比它短当且仅当它比某物长。

**范围与前提**　把同一尺度下交换两项的说法写成互逆关系，借此解释王注说的「不可得偏舉」。

[Lean 4 · comparativePair](../../corpus/chapters/Daodejing.lean#L12-L20)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem comparativePair (X : Type) (L S : X → X → Prop)
    (paired : ∀ x y, (L x y) ↔ (S y x)) :
    ∀ x, (∃ y, (S y x)) ↔ ∃ y, (L x y) := by
  intro x
  constructor
  · rintro ⟨y, h⟩
    exact ⟨y, (paired x y).mpr h⟩
  · rintro ⟨y, h⟩
    exact ⟨y, (paired x y).mp h⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-003

**尚贤、贵货各自牵动的行为**

《道德經》 · [王弼本 · 第三章](<https://zh.wikisource.org/w/index.php?oldid=14096719#三章>)

> 不尚賢，使民不爭；不貴難得之貨，使民不為盜

王注将「尚」关联于名誉逾越职任，把「貴」关联于价值超过实用。

**形式逻辑**　条件推论

P 治下之民 · H 显扬贤名 · V 抬高难得之货的身价 · C 因名而争 · T 因货行盗

~~~text
∀ (P : 𝒰) (H V : Prop) (C T : P ⟶ Prop), (¬ H ⟶ ∀ p, ¬ C(p)) ⟶ (¬ V ⟶ ∀ p, ¬
T(p)) ⟶ ¬ H ⟶ ¬ V ⟶ ¬ ∃ p, C(p) ∨ T(p)
~~~

**回译**　若不显扬贤名能使民不因名而争，不贵货能使民不因货而盗，则两项措施同时落实时，民中无人有其中任一行为。

**范围与前提**　依此把两句「使」读作治理在相应范围内奏效时的结果，限定两类行为的诱因。

用于　[DDJ-027 · 善救人与第三章的治理措施](#ddj-027)

[Lean 4 · removeTwoOccasions](../../corpus/chapters/Daodejing.lean#L23-L28)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem removeTwoOccasions (P : Type) (H V : Prop) (C T : P → Prop)
    (rank : ¬ H → ∀ p, ¬ (C p))
    (goods : ¬ V → ∀ p, ¬ (T p)) :
    ¬ H → ¬ V → ¬ ∃ p, (C p) ∨ (T p) := by
  rintro nh nv ⟨p, h⟩
  exact h.elim (rank nh p) (goods nv p)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-004

**「谁之子」与所从出的不确定性**

《道德經》 · [王弼本 · 第四章](<https://zh.wikisource.org/w/index.php?oldid=14096719#四章>)

> 吾不知誰之子，象帝之先。

「誰」所问的是所从出者的身份。即使每种可能情形中来源都唯一，若可指认的对象随情形而变，「吾」仍无法说出一个在各情形中都成立的答案。「象」保留推测语气。

**形式逻辑**　认识模态模型

w 从 𝔹 中取的两种容许情形 · p、q 两个候选来源 · K(w,p) 此情形中道由 p 所出

~~~text
∃ K : 𝔹 ⟶ 𝔹 ⟶ Prop, (∀ w, ∃ p, K(w,p) ∧ ∀ q, K(w,q) ⟶ q = p) ∧ ¬ (∃ p, ∀ w,
K(w,p))
~~~

**回译**　存在一种安排，每个可能情形中各有唯一来源，却没有一个候选者在所有可能情形中都是来源。

**范围与前提**　用两个情形和两名候选者检验「各有其源」与「知其所出」的量词次序。模型暂让每种情形都有唯一来源，经文并未断言这个前提。

[Lean 4 · unknownParent](../../corpus/chapters/Daodejing.lean#L31-L35)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem unknownParent :
    ∃ K : Bool → Bool → Prop, (∀ w, ∃ p, (K w p) ∧ ∀ q, (K w q) → q = p) ∧ ¬ (∃ p, ∀ w, (K w p)) := by
  refine ⟨fun w p => w = p, fun w => ⟨w, rfl, fun _ h => h.symm⟩, ?_⟩
  rintro ⟨p, h⟩
  exact Bool.false_ne_true ((h false).trans (h true).symm)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-005

**橐籥的每次鼓动**

《道德經》 · [王弼本 · 第五章](<https://zh.wikisource.org/w/index.php?oldid=14096719#五章>)

> 虛而不屈，動而愈出。

橐籥中空，仍可一次次鼓动出气。把每动一次所出的气累积起来，便能说明王注所说「動而不可竭盡」的一种含义。

**形式逻辑**　譬喻模型

n 鼓动次数 · F(n) 累计出气量的计数 · < 严格增加

~~~text
∀ (F : ℕ ⟶ ℕ), (∀ n, F(n) < F(n + 1)) ⟶ (∀ n, ∃ m, n < m ∧ F(n) < F(m)) ∧ ¬ ∃ n,
∀ m, F(m) ≤ F(n)
~~~

**回译**　若每多鼓动一次，累计出气量就增加，则任给一个次数，都有更晚的次数使累计量更大，故无一次达到全程最大值。

**范围与前提**　假定每次鼓动皆能继续出气，并以自然数计量累积效果。这是把「愈出」理想化，结论也以能够持续鼓动为条件。

[Lean 4 · bellowsBeyondEachStroke](../../corpus/chapters/Daodejing.lean#L38-L43)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem bellowsBeyondEachStroke (F : Nat → Nat)
    (stroke : ∀ n, (F n) < (F (n + 1))) :
    (∀ n, ∃ m, n < m ∧ (F n) < (F m)) ∧ ¬ ∃ n, ∀ m, (F m) ≤ (F n) := by
  refine ⟨fun n => ⟨n+1, Nat.lt_succ_self n, stroke n⟩, ?_⟩
  rintro ⟨n, bound⟩
  exact (Nat.not_le_of_lt (stroke n)) (bound (n+1))
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-006

**「玄牝之门」的指称**

《道德經》 · [王弼本 · 第六章](<https://zh.wikisource.org/w/index.php?oldid=14096719#六章>)

> 谷神不死，是謂玄牝。玄牝之門，是謂天地根。

依王注以「門」指出所由。首句将谷神称作玄牝，次句以玄牝之门为主词。

**形式逻辑**　指称重构

X 所指 · v 谷神 · m 玄牝 · G 取其门 · R 是天地根 · D 会死

~~~text
∀ (X : 𝒰) (v m : X) (G : X ⟶ X) (R D : X ⟶ Prop), (¬ D(v)) ⟶ (v = m) ⟶ (R(G(m)))
⟶ ¬ D(m) ∧ R(G(v))
~~~

**回译**　若谷神不死，谷神与玄牝同指，且玄牝之门是天地根，则玄牝不死，谷神之门是天地根。

**范围与前提**　将首句处理为同一所指是解释选择，第二次称谓只在取「門」后适用。

[Lean 4 · gateOfTheMysterious](../../corpus/chapters/Daodejing.lean#L46-L52)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem gateOfTheMysterious (X : Type) (v m : X) (G : X → X) (R D : X → Prop)
    (lives : ¬ (D v))
    (same : v = m)
    (root : (R ((G m)))) :
    ¬ (D m) ∧ (R ((G v))) := by
  subst m
  exact ⟨lives, root⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-007

**后身、外身与成其私**

《道德經》 · [王弼本 · 第七章](<https://zh.wikisource.org/w/index.php?oldid=14096719#七章>)

> 聖人後其身而身先；外其身而身存。非以其無私邪，故能成其私。

前文由天地不自生说到长久，转到圣人后身、外身，得以居先和自存。王注以身先、身存合释「能成其私」，提供最后一步的理由。

**形式逻辑**　解释性推论

U 无私 · H 后身 · E 外身 · F 身先 · L 身存 · B 能成其私

~~~text
∀ (U H E F L B : Prop), (U ⟶ H ∧ E) ⟶ (H ⟶ F) ⟶ (E ⟶ L) ⟶ (F ∧ L ⟶ B) ⟶ U ⟶ B
~~~

**回译**　若无私表现为后身和外身，后身而身先，外身而身存，身先且身存足以成其私，则无私者能成其私。

**范围与前提**　固定主词为本章圣人。将无私落实为后身与外身是重构的第一步。

[Lean 4 · selfAsBeneficiary](../../corpus/chapters/Daodejing.lean#L55-L63)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem selfAsBeneficiary (U H E F L B : Prop)
    (acts : U → H ∧ E)
    (last : H → F)
    (outside : E → L)
    (benefit : F ∧ L → B) :
    U → B := by
  intro h
  obtain ⟨hh, he⟩ := acts h
  exact benefit ⟨last hh, outside he⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-008

**水近道的根据与不争的作用**

《道德經》 · [王弼本 · 第八章](<https://zh.wikisource.org/w/index.php?oldid=14096719#八章>)

> 水善利萬物而不爭，處眾人之所惡

承接本章「故幾於道」和末句「夫唯不爭，故無尤」。王注以「幾」保留近道的程度。

**形式逻辑**　理由分解

X 万物 · B 水有利于该物 · C 水与之争 · L 水处众人所恶 · N 水近道 · F 水受尤

~~~text
∀ (X : 𝒰) (B C : X ⟶ Prop) (L N F : Prop), (∀ x, B(x) ∧ ¬ C(x)) ⟶ (L) ⟶ ((∀ x,
B(x)) ⟶ (¬ ∃ x, C(x)) ⟶ L ⟶ N) ⟶ ((¬ ∃ x, C(x)) ⟶ ¬ F) ⟶ N ∧ ¬ F
~~~

**回译**　若水利万物且不与任何一物相争，居众人所恶之处，三项合起来足以近道，且不争足以无尤，则水既近道又无尤。

**范围与前提**　以水为同一主词，把末句原则用回前例。

[Lean 4 · waterWithoutRivalry](../../corpus/chapters/Daodejing.lean#L66-L73)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem waterWithoutRivalry (X : Type) (B C : X → Prop) (L N F : Prop)
    (water : ∀ x, (B x) ∧ ¬ (C x))
    (low : L)
    (near : (∀ x, (B x)) → (¬ ∃ x, (C x)) → L → N)
    (blame : (¬ ∃ x, (C x)) → ¬ F) :
    N ∧ ¬ F := by
  have quiet : ¬ ∃ x, C x := fun ⟨x, h⟩ => (water x).2 h
  exact ⟨near (fun x => (water x).1) quiet low, blame quiet⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-009

**满堂金玉与能守之人**

《道德經》 · [王弼本 · 第九章](<https://zh.wikisource.org/w/index.php?oldid=14096719#九章>)

> 金玉滿堂，莫之能守

「莫」作用于守护者，「能」关乎是否存在可以守住的情形。王注以「不可長保」释前文。

**形式逻辑**　量词与能力

P 可能的守护者 · W 本例允许的情形 · K(p,w) 此人在该情形中长保这些金玉

~~~text
∀ (P W : 𝒰) (K : P ⟶ W ⟶ Prop), (∀ p, ¬ ∃ w, K(p,w)) ↔ ¬ (∃ w p, K(p,w))
~~~

**回译**　没有谁能在某种允许的情形中长保这些金玉，当且仅当不存在一种允许的情形让其中某人长保这些金玉。

**范围与前提**　将「能守」写作至少有一种情形可以长保，是对能力的简化。各人共用同一个情形域，并固定金玉满堂为背景。

[Lean 4 · noneCanKeepAFullHall](../../corpus/chapters/Daodejing.lean#L76-L82)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem noneCanKeepAFullHall (P W : Type) (K : P → W → Prop) :
    (∀ p, ¬ ∃ w, (K p w)) ↔ ¬ (∃ w p, (K p w)) := by
  constructor
  · rintro none ⟨w, p, h⟩
    exact none p ⟨w, h⟩
  · rintro none p ⟨w, h⟩
    exact none ⟨w, p, h⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-010

**玄德中的生、为、长**

《道德經》 · [王弼本 · 第十章](<https://zh.wikisource.org/w/index.php?oldid=14096719#十章>)

> 生而不有，為而不恃，長而不宰，是謂玄德。

取末段三句作同一养育关系的描述，不把开头数个「能……乎」当成肯定前提。

**形式逻辑**　关系反例

X 所育之物 · B 生 · O 据有 · A 为 · R 恃功 · N 长养 · M 主宰，六谓词的行动者固定

~~~text
∀ (X : 𝒰) (B O A R N M : X ⟶ Prop), (∃ x, (B(x) ∧ ¬ O(x)) ∧ (A(x) ∧ ¬ R(x)) ∧
(N(x) ∧ ¬ M(x))) ⟶ ¬ (∀ x, B(x) ⟶ O(x)) ∧ ¬ (∀ x, N(x) ⟶ M(x))
~~~

**回译**　若至少有一物被生养而不被据有，施为者不恃功，也不主宰所养之物，则「凡有所生必据有」与「凡有所养必主宰」分别被反驳。

**范围与前提**　为了检验能否从长养推出主宰，另设至少有一物受此养育。

[Lean 4 · nurtureWithoutRule](../../corpus/chapters/Daodejing.lean#L85-L89)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem nurtureWithoutRule (X : Type) (B O A R N M : X → Prop)
    (virtue : ∃ x, ((B x) ∧ ¬ (O x)) ∧ ((A x) ∧ ¬ (R x)) ∧ ((N x) ∧ ¬ (M x))) :
    ¬ (∀ x, (B x) → (O x)) ∧ ¬ (∀ x, (N x) → (M x)) := by
  obtain ⟨x, ⟨b, no⟩, _, n, nm⟩ := virtue
  exact ⟨fun h => no (h x b), fun h => nm (h x n)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-011

**把器腹填实之后**

《道德經》 · [王弼本 · 第十一章](<https://zh.wikisource.org/w/index.php?oldid=14096719#十一章>)

> 埏埴以為器，當其無，有器之用。

车毂、陶器、居室的「无」各有位置。王注用「受物」解释空处的作用。以盛物为例，陶壁保留而器腹填实，器用便失去一个条件。

**形式逻辑**　器用反例

X 器物所处状态 · M 陶壁仍在 · E 有可容物的空处 · U 可用以盛物

~~~text
∀ (X : 𝒰) (M E U : X ⟶ Prop), (∀ x, U(x) ⟶ E(x)) ⟶ (∃ x, M(x) ∧ ¬ E(x)) ⟶ (∃ x,
M(x) ∧ ¬ U(x)) ∧ ¬ (∀ x, M(x) ⟶ U(x))
~~~

**回译**　如果能盛物须有空处，且有陶壁仍在而空处已失的状态，就存在有壁而不能盛物的状态，故陶壁本身不足以保证可盛物。

**范围与前提**　将可容物的空处视为盛物的必要条件。填实器腹是据例补设的试验，陶器的其他用途未列入 U。

[Lean 4 · blockedOpening](../../corpus/chapters/Daodejing.lean#L92-L98)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem blockedOpening (X : Type) (M E U : X → Prop)
    (need : ∀ x, (U x) → (E x))
    (filled : ∃ x, (M x) ∧ ¬ (E x)) :
    (∃ x, (M x) ∧ ¬ (U x)) ∧ ¬ (∀ x, (M x) → (U x)) := by
  obtain ⟨x, m, ne⟩ := filled
  have nu : ¬ U x := fun u => ne (need x u)
  exact ⟨⟨x, m, nu⟩, fun h => nu (h x m)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-012

**「为目」与感官失用**

《道德經》 · [王弼本 · 第十二章](<https://zh.wikisource.org/w/index.php?oldid=14096719#十二章>)

> 是以聖人為腹不為目，故去彼取此。

章首逐一写色、音、味使耳目口失用。王注以「以物役己」释为目，以「以物養己」释为腹，借此交代取舍的标准。

**形式逻辑**　选择理由

X 可供采取的做法 · E 为目 · B 为腹 · H 使人受物役使而受损 · A 圣人取之

~~~text
∀ (X : 𝒰) (E B H A : X ⟶ Prop), (∀ x, E(x) ⟶ H(x)) ⟶ (∀ x, A(x) ⟶ ¬ H(x)) ⟶ (∃
x, A(x) ∧ (E(x) ∨ B(x))) ⟶ (∃ x, A(x) ∧ B(x)) ∧ ¬ (∃ x, A(x) ∧ E(x))
~~~

**回译**　若为目会损己，所取之法均不损己，且圣人所取之中有为目或为腹的做法，则他必有所取以为腹，所取者也无一为目。

**范围与前提**　重构增列两项决策条件，圣人不取有害之法，而且这次择一必有所得。结论限于这项取舍。

[Lean 4 · bellyAndEyes](../../corpus/chapters/Daodejing.lean#L101-L108)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem bellyAndEyes (X : Type) (E B H A : X → Prop)
    (harm : ∀ x, (E x) → (H x))
    (standard : ∀ x, (A x) → ¬ (H x))
    (choice : ∃ x, (A x) ∧ ((E x) ∨ (B x))) :
    (∃ x, (A x) ∧ (B x)) ∧ ¬ (∃ x, (A x) ∧ (E x)) := by
  have avoid : ∀ x, A x → ¬ E x := fun x a e => standard x a (harm x e)
  obtain ⟨x, a, h⟩ := choice
  exact ⟨⟨x, a, h.resolve_left (avoid x a)⟩, fun ⟨y, b, e⟩ => avoid y b e⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-013

**得宠与失宠时的惊惧**

《道德經》 · [王弼本 · 第十三章](<https://zh.wikisource.org/w/index.php?oldid=14096719#十三章>)

> 寵為下，得之若驚，失之若驚，是謂寵辱若驚。

取经文自己的解释，得、失两次所承的是「寵」。两种变化同样牵动惊惧，所以若惊这一反应也会出现于失宠之时。

**形式逻辑**　分情形推论

E 宠遇变动的时刻 · G 得宠 · L 失宠 · S 若惊

~~~text
∀ (E : 𝒰) (G L S : E ⟶ Prop), (∀ e, G(e) ⟶ S(e)) ⟶ (∀ e, L(e) ⟶ S(e)) ⟶ (∃ e,
L(e) ∧ ¬ G(e)) ⟶ (∀ e, G(e) ∨ L(e) ⟶ S(e)) ∧ ¬ (∀ e, S(e) ⟶ G(e))
~~~

**回译**　若得宠、失宠都使人若惊，且有一次失而未得，那么两类变动都能带来若惊，而若惊并不足以断定当时得宠。

**范围与前提**　S 保留「若」的情态。增设一次实际的失宠且当下没有得宠，用以检验能否凭反应辨别变动方向。

[Lean 4 · favourAcrossChanges](../../corpus/chapters/Daodejing.lean#L111-L117)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem favourAcrossChanges (E : Type) (G L S : E → Prop)
    (gain : ∀ e, (G e) → (S e))
    (loss : ∀ e, (L e) → (S e))
    (event : ∃ e, (L e) ∧ ¬ (G e)) :
    (∀ e, (G e) ∨ (L e) → (S e)) ∧ ¬ (∀ e, (S e) → (G e)) := by
  obtain ⟨e, l, ng⟩ := event
  exact ⟨fun i h => h.elim (gain i) (loss i), fun h => ng (h e (loss e l))⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-014

**视、听、搏之「之」**

《道德經》 · [王弼本 · 第十四章](<https://zh.wikisource.org/w/index.php?oldid=14096719#十四章>)

> 視之不見名曰夷，聽之不聞名曰希，搏之不得名曰微。

三种活动都用「之」，其各自未能把握者分别被命名。依下文「混而為一」回读，把同一个所向贯穿三次接近。

**形式逻辑**　指称模型

X 所接近者 · v、h、t 分别为视、听、搏之所向 · S 见 · A 闻 · G 搏得

~~~text
∀ (X : 𝒰) (v h t : X) (S A G : X ⟶ Prop), (v = h) ⟶ (h = t) ⟶ (¬ S(v)) ⟶ (¬
A(h)) ⟶ (¬ G(t)) ⟶ ∃ x, ¬ S(x) ∧ ¬ A(x) ∧ ¬ G(x)
~~~

**回译**　若视、听、搏三者所向相同，且各自未见、未闻、未得，就有同一所向兼具这三个否定。

**范围与前提**　v=h、h=t 是同指读法的前提。三个否定本身没有给出这一同一性，所得存在量词只复述预设的指称。

[Lean 4 · oneObjectThreeApproaches](../../corpus/chapters/Daodejing.lean#L120-L129)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem oneObjectThreeApproaches (X : Type) (v h t : X) (S A G : X → Prop)
    (first : v = h)
    (second : h = t)
    (sight : ¬ (S v))
    (sound : ¬ (A h))
    (grasp : ¬ (G t)) :
    ∃ x, ¬ (S x) ∧ ¬ (A x) ∧ ¬ (G x) := by
  subst h
  subst t
  exact ⟨v, sight, sound, grasp⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-015

**「徐清」容许的时间间隔**

《道德經》 · [王弼本 · 第十五章](<https://zh.wikisource.org/w/index.php?oldid=14096719#十五章>)

> 孰能濁以靜之徐清？

「孰能」使方法的难度留在句中。王注释「徐」为详慎。这里另取渐进的时间读法，把静置后尚浊与后来转清放进同一过程。

**形式逻辑**　时间模型

n 静置后的时刻 · C(n) 此时已清 · k 拟议的清澈时刻，初时记作 0

~~~text
∀ (k : ℕ), (0 < k) ⟶ ∃ C : ℕ ⟶ Prop, (∀ n, n < k ⟶ ¬ C(n)) ∧ (∀ n, k ≤ n ⟶ C(n))
∧ ¬ C(0) ∧ ∃ n, C(n)
~~~

**回译**　任给正时刻 k，都可安排一个过程，在 k 之前均未清，从 k 起一直清，且有后来已清而初时未清的情形。

**范围与前提**　为展示渐变可容许的延迟，选取一条在 k 时达到「清」的时间线。仅检验可能的时序，不断言静置必清，亦未刻画浊度的连续变化。

[Lean 4 · gradualClearing](../../corpus/chapters/Daodejing.lean#L132-L137)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem gradualClearing (k : Nat)
    (later : 0 < k) :
    ∃ C : Nat → Prop, (∀ n, n < k → ¬ (C n)) ∧ (∀ n, k ≤ n → (C n)) ∧ ¬ (C (0)) ∧ ∃ n, (C n) := by
  refine ⟨fun n => k ≤ n, ?_, ?_, Nat.not_le_of_lt later, k, Nat.le_refl k⟩
  · exact fun _ h => Nat.not_le_of_lt h
  · exact fun _ h => h
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-016

**从知常经容、公、全至久**

《道德經》 · [王弼本 · 第十六章](<https://zh.wikisource.org/w/index.php?oldid=14096719#十六章>)

> 知常容，容乃公，公乃全，全乃天，天乃道，道乃久，

王注循包通万物、无所偏私、无所不周解释前三步。通达万物之后，才说同天、体道。保留各步，可回查知常通向久所经过的理由。

**形式逻辑**　连续推论

K 知常 · R 容 · F 公 · W 全 · H 同乎天 · D 合道 · L 久，主词固定

~~~text
∀ (K R F W H D L : Prop), (K ⟶ R) ⟶ (R ⟶ F) ⟶ (F ⟶ W) ⟶ (W ⟶ H) ⟶ (H ⟶ D) ⟶ (D ⟶
L) ⟶ K ⟶ F ∧ L
~~~

**回译**　若知常足以容，容能公，公能全，全则同天，同天则合道，合道则久，则知常可经公而达久。

**范围与前提**　按王注把「天」「道」读作同天、体道。每个「乃」按本段足以引出下一步来处理。前段万物之复与此处人知常仍有主词之别。

[Lean 4 · knowingConstancy](../../corpus/chapters/Daodejing.lean#L140-L150)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem knowingConstancy (K R F W H D L : Prop)
    (includeAll : K → R)
    (impartial : R → F)
    (whole : F → W)
    (heaven : W → H)
    (way : H → D)
    (lasts : D → L) :
    K → F ∧ L := by
  intro h
  have fair := impartial (includeAll h)
  exact ⟨fair, lasts (way (heaven (whole fair)))⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-017

**百姓所说的「我自然」**

《道德經》 · [王弼本 · 第十七章](<https://zh.wikisource.org/w/index.php?oldid=14096719#十七章>)

> 功成事遂，百姓皆謂：我自然。

章首说百姓知道在上者存在，末句把「我自然」放在「謂」的辖域内。王注把功成后百姓不知其所以然与在上者行不言之教连在一起。

**形式逻辑**　报告语义模型

𝔹 两名百姓 · S(p) 此人自述事情自然而成 · K(p) 此人知道在上者存在 · A 在上者曾有所助

~~~text
∃ (S K : 𝔹 ⟶ Prop) (A : Prop), (∀ p, K(p) ∧ S(p)) ∧ A ∧ ¬ ((∀ p, S(p)) ⟶ ¬ A)
~~~

**回译**　可以有两位都知道在上者存在并都说事情自然而成的百姓，同时在上者确曾助成。所以在这个模型中，从全体如此报告推到全无助成的条件式为假。

**范围与前提**　在功成事遂的背景下试取两人各自言说的读法。A 用来检测百姓的报告是否排除助成，模型只给出一种相容安排。

[Lean 4 · reportsOfThePeople](../../corpus/chapters/Daodejing.lean#L153-L156)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem reportsOfThePeople :
    ∃ (S K : Bool → Prop) (A : Prop), (∀ p, (K p) ∧ (S p)) ∧ A ∧ ¬ ((∀ p, (S p)) → ¬ A) := by
  refine ⟨fun _ => True, fun _ => True, True, fun _ => ⟨trivial, trivial⟩, trivial, ?_⟩
  exact fun h => h (fun _ => trivial) trivial
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-018

**六亲不和时孝慈之名显出**

《道德經》 · [王弼本 · 第十八章](<https://zh.wikisource.org/w/index.php?oldid=14096719#十八章>)

> 六親不和，有孝慈

王注谈六亲自和时孝慈「不知其所在」，读作和睦中习见的行为到失和时才特别显出。以不同时境中的同一种行为，分辨此处「有」的指向。

**形式逻辑**　注疏释义模型

𝔹 两种家庭情形 · D 六亲不和 · C 有孝慈之行 · M 孝慈之名显出

~~~text
∃ D C M : 𝔹 ⟶ Prop, (∀ i, C(i)) ∧ (∀ i, M(i) ↔ D(i)) ∧ (∃ i, D(i) ∧ M(i)) ∧ ∃ j,
¬ D(j) ∧ C(j) ∧ ¬ M(j)
~~~

**回译**　可使孝慈之行在两种情形下都存在，其名显出恰与失和相应，且确有失和而显名、和睦而有行却不显名的情形。

**范围与前提**　在两个情形中均保留孝慈之行，并让孝慈之名恰在失和时凸显，借此检验王注所提示的读法。等值条件强于经文单句。

[Lean 4 · whenFilialCareStandsOut](../../corpus/chapters/Daodejing.lean#L159-L162)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem whenFilialCareStandsOut :
    ∃ D C M : Bool → Prop, (∀ i, (C i)) ∧ (∀ i, (M i) ↔ (D i)) ∧ (∃ i, (D i) ∧ (M i)) ∧ ∃ j, ¬ (D j) ∧ (C j) ∧ ¬ (M j) := by
  exact ⟨fun i => i = true, fun _ => True, fun i => i = true, fun _ => trivial,
    fun _ => Iff.rfl, ⟨true, rfl, rfl⟩, false, Bool.false_ne_true, trivial, Bool.false_ne_true⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-019

**三条「绝弃」的归属**

《道德經》 · [王弼本 · 第十九章](<https://zh.wikisource.org/w/index.php?oldid=14096719#十九章>)

> 此三者以為文不足，故令有所屬﹕見素抱樸，少私寡欲。

王注明说单言「絕」不能见其指。「令有所屬」把三条合读，并指明何种生活取向能贯穿这些表述。

**形式逻辑**　解释充分性检验

𝔹 两种读法 · T 接受三条绝弃 · P 以素朴寡欲为归属 · F 明其旨

~~~text
∃ T P F : 𝔹 ⟶ Prop, (∀ i, T(i)) ∧ (∀ i, F(i) ↔ T(i) ∧ P(i)) ∧ (∃ i, F(i)) ∧ ¬ (∀
i, T(i) ⟶ F(i))
~~~

**回译**　存在两种都接受三条的读法。以接受且有归属为明旨的充要条件，可使一种明旨，另一种虽接受三条却未明旨。

**范围与前提**　用两种都接受三条的拟议读法作试验。在这个模型中，明旨以接受三条且有此归属为准，这是重构采取的判准。

[Lean 4 · whereTheThreeBelong](../../corpus/chapters/Daodejing.lean#L165-L169)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem whereTheThreeBelong :
    ∃ T P F : Bool → Prop, (∀ i, (T i)) ∧ (∀ i, (F i) ↔ (T i) ∧ (P i)) ∧ (∃ i, (F i)) ∧ ¬ (∀ i, (T i) → (F i)) := by
  refine ⟨fun _ => True, fun i => i = true, fun i => True ∧ i = true, fun _ => trivial,
    fun _ => Iff.rfl, ⟨true, trivial, rfl⟩, ?_⟩
  exact fun h => Bool.false_ne_true (h false trivial).2
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-020

**「众人皆」所及的范围**

《道德經》 · [王弼本 · 第二十章](<https://zh.wikisource.org/w/index.php?oldid=14096719#二十章>)

> 眾人皆有餘，而我獨若遺。

「眾人」在本段与反复出现的「我獨」相对。王注由众人志欲盈溢谈到我无欲。「若遺」仍是情状描写，单独记作 L。

**形式逻辑**　人称与量词

𝔹 两个角色 · s 说话者 · P 属于这里说的众人 · A 有余 · L 若有所失

~~~text
∃ (s : 𝔹) (P A L : 𝔹 ⟶ Prop), (∃ x, P(x)) ∧ (∀ x, P(x) ⟶ A(x)) ∧ ¬ P(s) ∧ L(s) ∧
¬ A(s) ∧ ¬ (∀ x, A(x))
~~~

**回译**　可以使众人非空且皆有余，说话者在众人之外，若有所失且未有余，此时「人人都已有余」不成立。

**范围与前提**　模型把众人缩为一名代表，另设说话者确实未有余。此假设用来检验扩大「皆」的论域会怎样，未从「若遺」直接推出。

[Lean 4 · voiceApartFromTheCrowd](../../corpus/chapters/Daodejing.lean#L172-L176)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem voiceApartFromTheCrowd :
    ∃ (s : Bool) (P A L : Bool → Prop), (∃ x, (P x)) ∧ (∀ x, (P x) → (A x)) ∧ ¬ (P s) ∧ (L s) ∧ ¬ (A s) ∧ ¬ (∀ x, (A x)) := by
  refine ⟨false, fun x => x = true, fun x => x = true, fun x => x = false, ⟨true, rfl⟩,
    fun _ h => h, Bool.false_ne_true, rfl, Bool.false_ne_true, ?_⟩
  exact fun h => Bool.false_ne_true (h false)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-021

**两次「其中有」的量词**

《道德經》 · [王弼本 · 第二十一章](<https://zh.wikisource.org/w/index.php?oldid=14096719#二十一章>)

> 惚兮恍兮，其中有象；恍兮惚兮，其中有物。

两句倒换「惚」「恍」而都说「其中」。将其共同的语境固定为道之为物，分别读取「有象」与「有物」，可看出同一语境仍留有指称问题。

**形式逻辑**　量词模型

𝔹 两个候选所指 · I 在其中为象 · T 在其中为物

~~~text
∃ I T : 𝔹 ⟶ Prop, (∃ x, I(x)) ∧ (∃ y, T(y)) ∧ ¬ (∃ z, I(z) ∧ T(z))
~~~

**回译**　可使其中有象且有物，而没有一个候选者同时满足两项描述。

**范围与前提**　暂把象与物放进共同论域，以便检验两个存在量词是否要求同一个见证。模型展示分指的逻辑余地，未判定经文中二者必定相离。

[Lean 4 · imageAndThingWithin](../../corpus/chapters/Daodejing.lean#L179-L183)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem imageAndThingWithin :
    ∃ I T : Bool → Prop, (∃ x, (I x)) ∧ (∃ y, (T y)) ∧ ¬ (∃ z, (I z) ∧ (T z)) := by
  refine ⟨fun x => x = true, fun y => y = false, ⟨true, rfl⟩, ⟨false, rfl⟩, ?_⟩
  rintro ⟨z, h, g⟩
  exact Bool.false_ne_true (g.symm.trans h)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-022

**不自见与不自伐**

《道德經》 · [王弼本 · 第二十二章](<https://zh.wikisource.org/w/index.php?oldid=14096719#二十二章>)

> 不自見故明，不自是故彰，不自伐故有功，不自矜故長。

把四组中的第一、第三组放在同一人身上看。「不自見」所引向的是明，「不自伐」所引向的是有功。两个结果各有其根据。

**形式逻辑**　并列推论

P 人 · S 自见，显己 · M 明 · B 自伐，夸功 · G 有功

~~~text
∀ (P : 𝒰) (S M B G : P ⟶ Prop), (∀ p, ¬ S(p) ⟶ M(p)) ⟶ (∀ p, ¬ B(p) ⟶ G(p)) ⟶ ∀
p, ¬ S(p) ∧ ¬ B(p) ⟶ M(p) ∧ G(p)
~~~

**回译**　若不自见者明，不自伐者有功，则对任一兼具这两种做法者，可同时推出明与有功。

**范围与前提**　把两组「故」读作对这里所论之人均适用的条件句。若只具备其中一项，本条证明只能取得相应的一项结果。

用于　[DDJ-024 · 自见、自伐两组论断的合读](#ddj-024)

[Lean 4 · noDisplayNoBoasting](../../corpus/chapters/Daodejing.lean#L186-L190)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem noDisplayNoBoasting (P : Type) (S M B G : P → Prop)
    (light : ∀ p, ¬ (S p) → (M p))
    (merit : ∀ p, ¬ (B p) → (G p)) :
    ∀ p, ¬ (S p) ∧ ¬ (B p) → (M p) ∧ (G p) := by
  exact fun p h => ⟨light p h.1, merit p h.2⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-023

**从风雨之不久推及人事**

《道德經》 · [王弼本 · 第二十三章](<https://zh.wikisource.org/w/index.php?oldid=14096719#二十三章>)

> 天地尚不能久，而況於人乎？

前举飘风、骤雨，继而问其所自。王注以「暴疾」限定这类忽然而起的作用。末句从天地推到人，推论取决于两者在此事上的能力次序。

**形式逻辑**　举重明轻

X 同类的暴疾之举 · V 属暴疾 · N 天地能使之持久 · H 人能使之持久

~~~text
∀ (X : 𝒰) (V N H : X ⟶ Prop), (∀ x, V(x) ⟶ ¬ N(x)) ⟶ (∀ x, V(x) ⟶ H(x) ⟶ N(x)) ⟶
¬ ∃ x, V(x) ∧ H(x)
~~~

**回译**　若天地不能使任何暴疾之举持久，且在此类事上人所能久者天地亦能久，则不存在人能使之持久的暴疾之举。

**范围与前提**　由两个气象例子概括为这类作用天地皆不能久，是读入的类推。又补明若人能持久，天地也能这一比较前提。

用于　[DDJ-030 · 以兵取强的持久性](#ddj-030)

[Lean 4 · stormAndHumanLimit](../../corpus/chapters/Daodejing.lean#L193-L198)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem stormAndHumanLimit (X : Type) (V N H : X → Prop)
    (storm : ∀ x, (V x) → ¬ (N x))
    (order : ∀ x, (V x) → (H x) → (N x)) :
    ¬ ∃ x, (V x) ∧ (H x) := by
  rintro ⟨x, v, h⟩
  exact storm x v (order x v h)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-024

**自见、自伐两组论断的合读**

《道德經》 · [王弼本 · 第二十四章](<https://zh.wikisource.org/w/index.php?oldid=14096719#二十四章>)

> 自見者不明，自是者不彰，自伐者無功，自矜者不長。

二十二章从不自见、不自伐说到明与有功。本章写自见者不明、自伐者无功。若一人明且有功，则自见、自伐分别与这两个结果相冲突。另一方向直接调用二十二章的合取推论。

**形式逻辑**　跨章互证

P 人 · S 自见 · M 明 · B 自伐 · G 有功

~~~text
∀ (P : 𝒰) (S M B G : P ⟶ Prop), (∀ p, ¬ S(p) ⟶ M(p)) ⟶ (∀ p, ¬ B(p) ⟶ G(p)) ⟶ (∀
p, S(p) ⟶ ¬ M(p)) ⟶ (∀ p, B(p) ⟶ ¬ G(p)) ⟶ ∀ p, (¬ S(p) ∧ ¬ B(p)) ↔ (M(p) ∧
G(p))
~~~

**回译**　若不自见则明，不自伐则有功，同时自见则不明，自伐则无功，那么同一人不自见且不自伐，当且仅当他明且有功。

**范围与前提**　合读要求同一评价语境下两章的「明」「功」各取同义，且两章条件句都适用于此人。王注另提先有功、后自伐的时间变化，跨时情况须另计。

调用　[DDJ-022 · 不自见与不自伐](#ddj-022)

[Lean 4 · displayAndMeritAcrossChapters](../../corpus/chapters/Daodejing.lean#L201-L209)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem displayAndMeritAcrossChapters (P : Type) (S M B G : P → Prop)
    (light : ∀ p, ¬ (S p) → (M p))
    (merit : ∀ p, ¬ (B p) → (G p))
    (displayed : ∀ p, (S p) → ¬ (M p))
    (boast : ∀ p, (B p) → ¬ (G p)) :
    ∀ p, (¬ (S p) ∧ ¬ (B p)) ↔ ((M p) ∧ (G p)) := by
  intro p
  refine ⟨noDisplayNoBoasting P S M B G light merit p, ?_⟩
  exact fun h => ⟨fun s => displayed p s h.1, fun b => boast p b h.2⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-025

**「字之曰道」能否定其形**

《道德經》 · [王弼本 · 第二十五章](<https://zh.wikisource.org/w/index.php?oldid=14096719#二十五章>)

> 吾不知其名，字之曰道，強為之名曰大。

王注用「定形」说名，用「稱可言」说字。章中已经有「道」这一称呼。借第一章「可道」的限定读法，可逐项核查这次称呼能承载多少规定。

**形式逻辑**　跨章解释

X 所论之道 · S 可用言说规定 · C 是常道 · Z 被字为「道」 · d 本章混成之物

~~~text
∀ (X : 𝒰) (S C Z : X ⟶ Prop) (d : X), (∀ x, S(x) ⟶ ¬ C(x)) ⟶ (C(d)) ⟶ (Z(d)) ⟶
(∃ x, Z(x) ∧ ¬ S(x)) ∧ ¬ (∀ x, Z(x) ⟶ S(x))
~~~

**回译**　若可用言说规定者非常道，d 是常道且被字为「道」，则有被如此称呼而不可如此规定的对象，因此有此称呼不足以保证可规定。

**范围与前提**　本章的混成之物 d 即第一章所说的常道，是跨章解释前提。只在此对应和第一章的读法下检验「有称即可定形」。

调用　[DDJ-001 · 可道之道与常道](#ddj-001)

[Lean 4 · callingItDao](../../corpus/chapters/Daodejing.lean#L212-L218)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem callingItDao (X : Type) (S C Z : X → Prop) (d : X)
    (limit : ∀ x, (S x) → ¬ (C x))
    (constantWay : (C d))
    (style : (Z d)) :
    (∃ x, (Z x) ∧ ¬ (S x)) ∧ ¬ (∀ x, (Z x) → (S x)) := by
  have nf := constantEscapesFixing X S C limit d constantWay
  exact ⟨⟨d, style, nf⟩, fun h => nf (h d style)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-026

**万乘之主的根本与君位**

《道德經》 · [王弼本 · 第二十六章](<https://zh.wikisource.org/w/index.php?oldid=14096719#二十六章>)

> 輕則失本，躁則失君。

前面以行旅不离辎重示根本之重，此处主词转到万乘之主。依王注「失本」落实为丧身，「失君」落实为失去君位。

**形式逻辑**　必要条件

L 主轻其身 · A 躁动 · B 丧其身 · R 失其君位

~~~text
∀ (L A B R : Prop), (L ⟶ B) ⟶ (A ⟶ R) ⟶ ¬ (B ∨ R) ⟶ ¬ L ∧ ¬ A
~~~

**回译**　若轻会丧身，躁会失位，则主能避免丧身和失位时，必既不轻身也不躁动。

**范围与前提**　只沿「则」给出的方向取条件。以身与位均保全为考察目标，不为保全另添充分条件。

[Lean 4 · rulerAndFoundation](../../corpus/chapters/Daodejing.lean#L221-L225)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem rulerAndFoundation (L A B R : Prop)
    (frivolous : L → B)
    (restless : A → R) :
    ¬ (B ∨ R) → ¬ L ∧ ¬ A := by
  exact fun safe => ⟨fun l => safe (.inl (frivolous l)), fun a => safe (.inr (restless a))⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-027

**善救人与第三章的治理措施**

《道德經》 · [王弼本 · 第二十七章](<https://zh.wikisource.org/w/index.php?oldid=14096719#二十七章>)

> 是以聖人常善救人，故無棄人

本章说圣人善救。王注在此重述第三章的三项治理措施，继以民心无欲无惑解释无弃人。证明直接复用第三章的前两项，另加不见可欲与心不乱的关系。

**形式逻辑**　注疏跨章推论

P 治下之民 · H 尚贤 · V 贵货 · D 显示可欲 · C 争名 · T 因货为盗 · L 心乱 · A 被弃

~~~text
∀ (P : 𝒰) (H V D : Prop) (C T L A : P ⟶ Prop), (¬ H ⟶ ∀ p, ¬ C(p)) ⟶ (¬ V ⟶ ∀ p,
¬ T(p)) ⟶ (¬ D ⟶ ∀ p, ¬ L(p)) ⟶ ((¬ ∃ p, C(p) ∨ T(p)) ⟶ (∀ p, ¬ L(p)) ⟶ ¬ ∃ p,
A(p)) ⟶ ¬ H ⟶ ¬ V ⟶ ¬ D ⟶ ¬ ∃ p, A(p)
~~~

**回译**　若不尚贤则民不争，不贵货则民不盗，不展示可欲则民心不乱，并且无人争盗且皆心不乱足以使无人被弃，那么三项措施同时实行足以使无人被弃。

**范围与前提**　把无争、无盗、心不乱合为无人被弃的充分条件，是把注中「無欲無惑」具体化的解释假设。三项行为各限于所说的诱因。

调用　[DDJ-003 · 尚贤、贵货各自牵动的行为](#ddj-003)

[Lean 4 · noOneCastAside](../../corpus/chapters/Daodejing.lean#L228-L235)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem noOneCastAside (P : Type) (H V D : Prop) (C T L A : P → Prop)
    (rank : ¬ H → ∀ p, ¬ (C p))
    (goods : ¬ V → ∀ p, ¬ (T p))
    (desire : ¬ D → ∀ p, ¬ (L p))
    (care : (¬ ∃ p, (C p) ∨ (T p)) → (∀ p, ¬ (L p)) → ¬ ∃ p, (A p)) :
    ¬ H → ¬ V → ¬ D → ¬ ∃ p, (A p) := by
  intro nh nv nd
  exact care (removeTwoOccasions P H V C T rank goods nh nv) (desire nd)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-028

**为天下谿与为天下谷**

《道德經》 · [王弼本 · 第二十八章](<https://zh.wikisource.org/w/index.php?oldid=14096719#二十八章>)

> 知其雄，守其雌，為天下谿。為天下谿，常德不離，復歸於嬰兒。

首段把知雄、守雌放在一起，经天下谿说到婴儿。第三段则由「知其榮，守其辱」经天下谷而归朴。两条路径保留了常德的不同谓语。

**形式逻辑**　并列路径

M 知雄 · F 守雌 · S 为天下谿 · D 常德不离 · I 复归婴儿 · H 知荣 · L 守辱 · V 为天下谷 · B 常德足 · U 复归朴

~~~text
∀ (M F S D I H L V B U : Prop), (M ∧ F ⟶ S) ⟶ (S ⟶ D ∧ I) ⟶ (H ∧ L ⟶ V) ⟶ (V ⟶ B
∧ U) ⟶ (M ∧ F ⟶ D ∧ I) ∧ (H ∧ L ⟶ B ∧ U)
~~~

**回译**　若知雄守雌可为天下谿，为谿则常德不离而归婴儿，知荣守辱可为天下谷，为谷则常德足而归朴，则两组起点分别足以引出其相应的两项结果。

**范围与前提**　取「常德不離」与「復歸於嬰兒」为同一条件下的两项结果，第三段同样处理。并列两条路径，未假定两个终点同义。

[Lean 4 · streamAndValley](../../corpus/chapters/Daodejing.lean#L238-L244)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem streamAndValley (M F S D I H L V B U : Prop)
    (stream : M ∧ F → S)
    (infant : S → D ∧ I)
    (valley : H ∧ L → V)
    (uncarved : V → B ∧ U) :
    (M ∧ F → D ∧ I) ∧ (H ∧ L → B ∧ U) := by
  exact ⟨fun h => infant (stream h), fun h => uncarved (valley h)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-029

**为之与执之各失其所求**

《道德經》 · [王弼本 · 第二十九章](<https://zh.wikisource.org/w/index.php?oldid=14096719#二十九章>)

> 為者敗之，執者失之。

「為」「執」之后的「之」都承接「天下」。王注分从物有常性与物有往来说明何以强造会败、固执会失。两个失败谓语保留下来，可见各自阻碍的目标。

**形式逻辑**　分类推论

X 对待天下的做法 · F 强造 · G 固执不放 · B 败坏之 · L 失去之 · A 达成所求而保有之

~~~text
∀ (X : 𝒰) (F G B L A : X ⟶ Prop), (∀ x, F(x) ⟶ B(x)) ⟶ (∀ x, G(x) ⟶ L(x)) ⟶ (∀
x, A(x) ⟶ ¬ B(x) ∧ ¬ L(x)) ⟶ ¬ ∃ x, A(x) ∧ (F(x) ∨ G(x))
~~~

**回译**　若强造则败，固执则失，且达成并保有须同时免于两者，就没有一种能达成并保有而又采取强造或固执的做法。

**范围与前提**　把所求具体定为既无败坏也无丧失。证明只排除强造或固执可实现此一目标，尚未给出实现它的做法。

[Lean 4 · forcingAndHolding](../../corpus/chapters/Daodejing.lean#L247-L254)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem forcingAndHolding (X : Type) (F G B L A : X → Prop)
    (force : ∀ x, (F x) → (B x))
    (grasp : ∀ x, (G x) → (L x))
    (aim : ∀ x, (A x) → ¬ (B x) ∧ ¬ (L x)) :
    ¬ ∃ x, (A x) ∧ ((F x) ∨ (G x)) := by
  rintro ⟨x, a, h⟩
  obtain ⟨nb, nl⟩ := aim x a
  exact h.elim (fun f => nb (force x f)) (fun g => nl (grasp x g))
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-030

**以兵取强的持久性**

《道德經》 · [王弼本 · 第三十章](<https://zh.wikisource.org/w/index.php?oldid=14096719#三十章>)

> 物壯則老，是謂不道，不道早已。

王注把「壯」指向武力暴兴，明引二十三章的飘风骤雨。将暴兴归到暴疾一类，便可调用彼章由天地推及人事的论证。

**形式逻辑**　注疏类推

X 举动 · V 暴疾 · N 天地能使之持久 · H 人能使之持久 · B 以兵力骤然称强

~~~text
∀ (X : 𝒰) (V N H B : X ⟶ Prop), (∀ x, V(x) ⟶ ¬ N(x)) ⟶ (∀ x, V(x) ⟶ H(x) ⟶ N(x))
⟶ (∀ x, B(x) ⟶ V(x)) ⟶ ∀ x, B(x) ⟶ ¬ H(x)
~~~

**回译**　若天地不能使暴疾之举持久，人凡能使此类事持久则天地也能，且以兵暴兴属此类，则凡以兵暴兴，人皆不能使之持久。

**范围与前提**　需要接受二十三章的类推和以兵暴兴属于暴疾的归类。只取「早已」中不能持久的一面。由壮转老和失道等判断仍有各自的理由。

调用　[DDJ-023 · 从风雨之不久推及人事](#ddj-023)

[Lean 4 · forceAsStorm](../../corpus/chapters/Daodejing.lean#L257-L263)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem forceAsStorm (X : Type) (V N H B : X → Prop)
    (storm : ∀ x, (V x) → ¬ (N x))
    (order : ∀ x, (V x) → (H x) → (N x))
    (arms : ∀ x, (B x) → (V x)) :
    ∀ x, (B x) → ¬ (H x) := by
  intro x b h
  exact stormAndHumanLimit X V N H storm order ⟨x, arms x b, h⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-031

**以战胜为美与得志于天下**

《道德經》 · [王弼本 · 第三十一章](<https://zh.wikisource.org/w/index.php?oldid=14096719#三十一章>)

> 而美之者，是樂殺人。夫樂殺人者，則不可以得志於天下矣。

「美之」给出了态度，「樂殺人」说明章中如何理解这种态度。以此为中项，才把对胜利的评价接到得志于天下的可能性。

**形式逻辑**　条件推论

P 论及战胜的人 · G 以战胜为美 · J 乐杀人 · A 可以得志于天下

~~~text
∀ (P : 𝒰) (G J A : P ⟶ Prop), (∀ p, G(p) ⟶ J(p)) ⟶ (∀ p, J(p) ⟶ ¬ A(p)) ⟶ (∀ p,
A(p) ⟶ ¬ G(p)) ∧ ¬ (∃ p, G(p) ∧ A(p))
~~~

**回译**　若美其胜者乐杀人，乐杀人者不可以得志于天下，则凡可以得志于天下者皆不以此胜为美，也无人同时美其胜且可以得志于天下。

**范围与前提**　「可以」保存在 A 中。只由以战胜为美启动推论，单有战胜这一事实并未满足 G。

[Lean 4 · gloryAfterVictory](../../corpus/chapters/Daodejing.lean#L266-L271)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem gloryAfterVictory (P : Type) (G J A : P → Prop)
    (praise : ∀ p, (G p) → (J p))
    (limit : ∀ p, (J p) → ¬ (A p)) :
    (∀ p, (A p) → ¬ (G p)) ∧ ¬ (∃ p, (G p) ∧ (A p)) := by
  have conflict : ∀ p, G p → ¬ A p := fun p g => limit p (praise p g)
  exact ⟨fun p a g => conflict p g a, fun ⟨p, g, a⟩ => conflict p g a⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-032

**名分既立之后的知止**

《道德經》 · [王弼本 · 第三十二章](<https://zh.wikisource.org/w/index.php?oldid=14096719#三十二章>)

> 始制有名，名亦既有，夫亦將知止，知止所以不殆。

王注先说明立官长须有名分，再写越过限度将争细末。依此把「將知止」读作此时当知止，保留人可能未照做的余地。

**形式逻辑**　应然条件检验

𝔹 两种立制情形 · N 已有名分 · O 应当知止 · K 实际知止 · D 陷于危险

~~~text
∃ N O K D : 𝔹 ⟶ Prop, (∀ i, N(i) ⟶ O(i)) ∧ (∀ i, K(i) ⟶ ¬ D(i)) ∧ (∃ i, N(i) ∧
K(i)) ∧ ∃ j, N(j) ∧ O(j) ∧ ¬ K(j) ∧ D(j)
~~~

**回译**　可以使立名后都应知止，实际知止都免于危险，同时既有立名后知止的情形，也有立名后当止而未止且陷入危险的情形。

**范围与前提**　把「知止所以不殆」读作知止足以避此危险。检验应然读法时增设有名而未止的情形。若另取「将」为必然实现的预言，模型须改。

[Lean 4 · knowingWhereToStop](../../corpus/chapters/Daodejing.lean#L274-L278)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem knowingWhereToStop :
    ∃ N O K D : Bool → Prop, (∀ i, (N i) → (O i)) ∧ (∀ i, (K i) → ¬ (D i)) ∧ (∃ i, (N i) ∧ (K i)) ∧ ∃ j, (N j) ∧ (O j) ∧ ¬ (K j) ∧ (D j) := by
  refine ⟨fun _ => True, fun _ => True, fun i => i = true, fun i => i = false,
    fun _ _ => trivial, ?_, ⟨true, trivial, rfl⟩, false, trivial, trivial, Bool.false_ne_true, rfl⟩
  exact fun _ h g => Bool.false_ne_true (g.symm.trans h)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-033

**知人和自知的对象**

《道德經》 · [王弼本 · 第三十三章](<https://zh.wikisource.org/w/index.php?oldid=14096719#三十三章>)

> 知人者智，自知者明。

把「自」落实为知者与所知者相同。王注特别点出智用于人和明用于己，故这里把知人的宾语限定为他人。

**形式逻辑**　关系模型

𝔹 两人 · K(x,y) 甲知乙 · W 智 · M 明

~~~text
∃ (K : 𝔹 ⟶ 𝔹 ⟶ Prop) (W M : 𝔹 ⟶ Prop), (∀ x y, x ≠ y ⟶ K(x,y) ⟶ W(x)) ∧ (∀ x,
K(x,x) ⟶ M(x)) ∧ ∃ x y, x ≠ y ∧ K(x,y) ∧ W(x) ∧ ¬ K(x,x) ∧ ¬ M(x)
~~~

**回译**　可以使凡知他人者智，凡自知者明，同时有一人知他人而智，却不自知且不明。因此两句合起来仍容许智而未明。

**范围与前提**　取有一位他人为其所知就足以称智，作范围最小的关系模型。「智」「明」保留为两个评价。模型没有给两者排序。

[Lean 4 · knowingOthersAndOneself](../../corpus/chapters/Daodejing.lean#L281-L286)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem knowingOthersAndOneself :
    ∃ (K : Bool → Bool → Prop) (W M : Bool → Prop), (∀ x y, x ≠ y → (K x y) → (W x)) ∧ (∀ x, (K x x) → (M x)) ∧ ∃ x y, x ≠ y ∧ (K x y) ∧ (W x) ∧ ¬ (K x x) ∧ ¬ (M x) := by
  refine ⟨fun _ y => y = true, fun _ => True, fun x => x = true,
    fun _ _ _ _ => trivial, fun _ h => h, false, true, Bool.false_ne_true, rfl, trivial, ?_, ?_⟩
  · exact Bool.false_ne_true
  · exact Bool.false_ne_true
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-034

**小与大的两种命名根据**

《道德經》 · [王弼本 · 第三十四章](<https://zh.wikisource.org/w/index.php?oldid=14096719#三十四章>)

> 衣養萬物而不為主，常無欲，可名於小；萬物歸焉而不為主，可名為大。

两句都说「不為主」。衣养而常无欲时可名于小，万物归之时可名为大。「可名」保留在两个结论内部，所共用的是同一不为主的条件。

**形式逻辑**　命名根据

X 万物 · N 道衣养该物 · R 该物归道 · M 道对该物为主 · D 道有欲 · S 可名小 · G 可名大

~~~text
∀ (X : 𝒰) (N R M : X ⟶ Prop) (D S G : Prop), (∀ x, N(x) ∧ R(x) ∧ ¬ M(x)) ⟶ (¬ D)
⟶ ((∀ x, N(x)) ⟶ (∀ x, ¬ M(x)) ⟶ ¬ D ⟶ S) ⟶ ((∀ x, R(x)) ⟶ (∀ x, ¬ M(x)) ⟶ G) ⟶
S ∧ G
~~~

**回译**　若道衣养万物，万物皆归之，且道无欲并对所有物都不为主，而衣养、不为主与无欲足以名小，归之与不为主足以名大，则两个名称均可用。

**范围与前提**　将「常無欲」整体记成无欲，两个命名根据分别按充分条件重建。只论称谓各有其据，不为大小设置单一的量度。

[Lean 4 · twoWarrantsForNaming](../../corpus/chapters/Daodejing.lean#L289-L297)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem twoWarrantsForNaming (X : Type) (N R M : X → Prop) (D S G : Prop)
    (things : ∀ x, (N x) ∧ (R x) ∧ ¬ (M x))
    (free : ¬ D)
    (small : (∀ x, (N x)) → (∀ x, ¬ (M x)) → ¬ D → S)
    (great : (∀ x, (R x)) → (∀ x, ¬ (M x)) → G) :
    S ∧ G := by
  have noMaster : ∀ x, ¬ M x := fun x => (things x).2.2
  exact ⟨small (fun x => (things x).1) noMaster free,
    great (fun x => (things x).2.1) noMaster⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-035

**视听不足与用之不尽**

《道德經》 · [王弼本 · 第三十五章](<https://zh.wikisource.org/w/index.php?oldid=14096719#三十五章>)

> 視之不足見，聽之不足聞，用之不足既。

前文先写音乐与饵能令过客停步。王注把「不足見」「不足聞」联系到声色难以悦人。经文随即给出同一对象在使用中的另一判断。

**形式逻辑**　文本反例

X 所论对象 · d 道 · S 足以见 · H 足以闻 · U 用而不尽

~~~text
∀ (X : 𝒰) (d : X) (S H U : X ⟶ Prop), (¬ S(d)) ⟶ (¬ H(d)) ⟶ (U(d)) ⟶ ¬ (∀ x,
U(x) ⟶ S(x) ∨ H(x))
~~~

**回译**　若道不足见、不足闻，用之又不尽，则「凡用之不尽者都足以见或足以闻」被道这一例推翻。

**范围与前提**　把「足见或足闻」作为试拟的必要条件，借章末对道的描述来检验。U 依王注释为用不可穷极。

[Lean 4 · unexhaustedInUse](../../corpus/chapters/Daodejing.lean#L300-L305)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem unexhaustedInUse (X : Type) (d : X) (S H U : X → Prop)
    (sight : ¬ (S d))
    (hearing : ¬ (H d))
    (use : (U d)) :
    ¬ (∀ x, (U x) → (S x) ∨ (H x)) := by
  exact fun h => (h d use).elim sight hearing
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-036

**「必固张之」的时间方向**

《道德經》 · [王弼本 · 第三十六章](<https://zh.wikisource.org/w/index.php?oldid=14096719#三十六章>)

> 將欲歙之，必固張之

王注举放任扩张至足而复求张，众人遂使之收敛的例子。这里仅取行动次序，将先张作为按此法施行歙的前置要求。

**形式逻辑**　时间与必要条件

n、m 行动次序 · W(n) 第 n 步按此法施行收敛之举 · E(m) 第 m 步先予扩张

~~~text
∀ (W E : ℕ ⟶ Prop), (∀ n, W(n) ⟶ ∃ m, m < n ∧ E(m)) ⟶ ¬ W(0) ∧ ∀ n, (∀ m, m < n
⟶ ¬ E(m)) ⟶ ¬ W(n)
~~~

**回译**　若每一次歙之前都须有较早的张，则首步不能直接施行歙。此后任一步若之前都没有张，也不能在该步按此法施行歙。

**范围与前提**　「固」读为先行。以第 0 步为起点。W 记录施行收敛的那一步，筹谋可以早于张，收敛能否成功也尚未给定。

[Lean 4 · expansionMustPrecede](../../corpus/chapters/Daodejing.lean#L308-L317)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem expansionMustPrecede (W E : Nat → Prop)
    (prior : ∀ n, (W n) → ∃ m, m < n ∧ (E m)) :
    ¬ (W (0)) ∧ ∀ n, (∀ m, m < n → ¬ (E m)) → ¬ (W n) := by
  constructor
  · intro h
    obtain ⟨m, hm, _⟩ := prior 0 h
    exact Nat.not_lt_zero m hm
  · intro n none h
    obtain ⟨m, hm, e⟩ := prior n h
    exact none m hm e
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-037

**自化之后欲作的分支**

《道德經》 · [王弼本 · 第三十七章](<https://zh.wikisource.org/w/index.php?oldid=14096719#三十七章>)

> 侯王若能守之，萬物將自化。化而欲作，吾將鎮之以無名之樸。

「侯王」到「吾」的主词变化保留在 K 与 R 中。第二句要等自化而又欲作才说以朴镇之。下文再从无欲、静推到天下自定。

**形式逻辑**　分支推论

K 侯王守道 · T 万物自化 · D 化而欲作 · R 吾以朴镇之 · Q 无欲 · S 静 · A 天下自定

~~~text
∀ (K T D R Q S A : Prop), (K ⟶ T) ⟶ (T ∧ D ⟶ R) ⟶ (R ⟶ Q) ⟶ (Q ⟶ S) ⟶ (S ⟶ A) ⟶
K ⟶ T ∧ (D ⟶ R ∧ A)
~~~

**回译**　若守道引出自化，自化而欲作则吾以朴镇之，镇之则无欲，无欲则静，静则自定，那么侯王守道可推出万物自化，并且此后若欲作，就会有镇之与天下自定。

**范围与前提**　把「將」作为所叙进程中会落实的承诺或预期。无欲引静依「不欲以靜」拆出。只在欲作的分支证明后续结果，未设自化必生欲。

[Lean 4 · desireAfterTransformation](../../corpus/chapters/Daodejing.lean#L320-L332)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem desireAfterTransformation (K T D R Q S A : Prop)
    (transform : K → T)
    (answer : T ∧ D → R)
    (plain : R → Q)
    (still : Q → S)
    (settle : S → A) :
    K → T ∧ (D → R ∧ A) := by
  intro k
  have t := transform k
  refine ⟨t, ?_⟩
  intro d
  have r := answer ⟨t, d⟩
  exact ⟨r, settle (still (plain r))⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-038

**「不德」的动词位置**

《道德經》 · [王弼本 · 第三十八章](<https://zh.wikisource.org/w/index.php?oldid=14096719#三十八章>)

> 上德不德，是以有德；下德不失德，是以無德。

王注用「不德其德」说明上德之人无执。先把德当作一种据以自持的对象，才有 T 这个动词性的用法。末尾的「有德」则是对其人的判断。

**形式逻辑**　释义检验

P 人 · H 居上德 · T 以自身之德为可执持者 · V 有德

~~~text
∀ (P : 𝒰) (H T V : P ⟶ Prop), (∃ p, H(p)) ⟶ (∀ p, H(p) ⟶ ¬ T(p)) ⟶ (∀ p, H(p) ⟶
¬ T(p) ⟶ V(p)) ⟶ (∃ p, V(p) ∧ ¬ T(p)) ∧ ¬ (∀ p, T(p) ↔ V(p))
~~~

**回译**　若存在上德之人，上德者不执其德，且上德者如此不执便有德，就有人有德而不执其德。因此「执其德」与「有德」不能对每个人都等值。

**范围与前提**　以一位居上德者为例，检验把两处德译为同一个谓词的后果。只取上德一支，未将凡不自执者一概判为有德。

[Lean 4 · virtueNotClaimed](../../corpus/chapters/Daodejing.lean#L335-L343)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem virtueNotClaimed (P : Type) (H T V : P → Prop)
    (witness : ∃ p, (H p))
    (openHand : ∀ p, (H p) → ¬ (T p))
    (has : ∀ p, (H p) → ¬ (T p) → (V p)) :
    (∃ p, (V p) ∧ ¬ (T p)) ∧ ¬ (∀ p, (T p) ↔ (V p)) := by
  obtain ⟨p, h⟩ := witness
  have nt := openHand p h
  have v := has p h nt
  exact ⟨⟨p, v, nt⟩, fun eqv => nt ((eqv p).mpr v)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-039

**「将恐裂」中的可能性**

《道德經》 · [王弼本 · 第三十九章](<https://zh.wikisource.org/w/index.php?oldid=14096719#三十九章>)

> 天無以清將恐裂

开头写「天得一以清」，后文换作「無以清」。依王注分出使天得清的根据与已经取得的清。经文的「恐」为后果保留了可能语气。

**形式逻辑**　模态模型

𝔹 两种后续情形 · C 天仍有取得清明的根据 · R 天裂 · ∃ 一种可能 · ∀ 所有列入的可能

~~~text
∃ C R : 𝔹 ⟶ Prop, (∀ w, ¬ C(w)) ∧ (∃ w, R(w)) ∧ (∃ w, ¬ R(w)) ∧ ¬ (∀ w, ¬ C(w) ⟶
R(w))
~~~

**回译**　可在每一种后续情形中都失去得清的根据，其中一种破裂、另一种不裂。这时「凡失其根据必裂」不成立。

**范围与前提**　把「恐」取作风险，将失去根据后可能破裂写为有一个后续情形会裂。用两种后续情形考察这种读法的力度，未给风险赋概率。

[Lean 4 · riskOfRupture](../../corpus/chapters/Daodejing.lean#L346-L350)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem riskOfRupture :
    ∃ C R : Bool → Prop, (∀ w, ¬ (C w)) ∧ (∃ w, (R w)) ∧ (∃ w, ¬ (R w)) ∧ ¬ (∀ w, ¬ (C w) → (R w)) := by
  refine ⟨fun _ => False, fun w => w = true, fun _ h => h, ⟨true, rfl⟩,
    ⟨false, Bool.false_ne_true⟩, ?_⟩
  exact fun h => Bool.false_ne_true (h false (fun a => a))
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-040

**有在万物与无之间的位置**

《道德經》 · [王弼本 · 第四十章](<https://zh.wikisource.org/w/index.php?oldid=14096719#四十章>)

> 天下萬物生於有，有生於無。

从物出发，第一句以「有」为所自，第二句以「有」为主词。王注又以「本」解释无的位置。证明保留这个中介，检验若省去中间的有会改变哪一步。

**形式逻辑**　两步关系与反模型

X 关系项 · T 万物中的一物 · b 有 · n 无 · G(x,y) 甲直接生于乙 · R 反例中的直接关系，2、1、0 代表物、有、无

~~~text
∀ (X : 𝒰) (T : X ⟶ Prop) (b n : X) (G : X ⟶ X ⟶ Prop), (∀ x, T(x) ⟶ G(x,b)) ⟶
(G(b,n)) ⟶ (∀ x, T(x) ⟶ ∃ y, G(x,y) ∧ G(y,n)) ∧ (∃ R : ℕ ⟶ ℕ ⟶ Prop, R(2,1) ∧
R(1,0) ∧ ¬ R(2,0))
~~~

**回译**　若万物各直接生于有，有直接生于无，则每一物经某个中介上溯至无。另有一个模型使物直接生于有、有直接生于无，物却不直接生于无。

**范围与前提**　令「生於」表示直接关系，且以关系项标记有、无，未把无说成万物之一。反例只取一个物，限定直接关系恰有两段。若读为可追溯的根源，须改用允许多步的关系。

[Lean 4 · generationThroughBeing](../../corpus/chapters/Daodejing.lean#L353-L359)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem generationThroughBeing (X : Type) (T : X → Prop) (b n : X) (G : X → X → Prop)
    (things : ∀ x, (T x) → (G x b))
    (origin : (G b n)) :
    (∀ x, (T x) → ∃ y, (G x y) ∧ (G y n)) ∧ (∃ R : Nat → Nat → Prop, (R (2) (1)) ∧ (R (1) (0)) ∧ ¬ (R (2) (0))) := by
  refine ⟨fun x h => ⟨b, things x h, origin⟩, ?_⟩
  refine ⟨fun x y => (x = 2 ∧ y = 1) ∨ (x = 1 ∧ y = 0), Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, ?_⟩
  rintro (⟨_, h⟩ | ⟨h, _⟩) <;> cases h
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-041

**下士之笑与为道的条件**

《道德經》 · [王弼本 · 第四十一章](<https://zh.wikisource.org/w/index.php?oldid=14096719#四十一章>)

> 不笑不足以為道。

把听者固定为下士。若下士闻之不笑，所闻便不足以为道。

**形式逻辑**　反模型

𝔹 代两种所闻 · D 足以为道 · L 下士闻后发笑

~~~text
∃ D L : 𝔹 ⟶ Prop, (∀ x, ¬ L(x) ⟶ ¬ D(x)) ∧ (∃ x, D(x)) ∧ ∃ x, L(x) ∧ ¬ D(x)
~~~

**回译**　存在一种情形，凡未引起下士发笑的所闻都不足以为道。在这个模型中确有足以为道的所闻，也有引人发笑却不足以为道的所闻。

**范围与前提**　两种所闻都引起笑声，只有一种足以为道，这就保留了经文的条件而排除了倒推。

[Lean 4 · laughterIsNoCriterion](../../corpus/chapters/Daodejing.lean#L362-L365)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem laughterIsNoCriterion :
    ∃ D L : Bool → Prop, (∀ x, ¬ L x → ¬ D x) ∧ (∃ x, D x) ∧ ∃ x, L x ∧ ¬ D x := by
  refine ⟨fun x => x = true, fun _ => True, ?_, ⟨true, rfl⟩, false, trivial, Bool.false_ne_true⟩
  exact fun _ h _ => h trivial
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-042

**万物共有的生成环节**

《道德經》 · [王弼本 · 第四十二章](<https://zh.wikisource.org/w/index.php?oldid=14096719#四十二章>)

> 道生一，一生二，二生三，三生萬物。

三个中间项依次既为所生又为能生。「万物」到末句才出现，所以把共同的中间项置于每一物的量词之外。

**形式逻辑**　关系重构

X 容纳道、一、二、三及万物 · G 直接生出 · W 属万物 · d 道 · a b c 一、二、三

~~~text
∀ (X : 𝒰) (G : X ⟶ X ⟶ Prop) (W : X ⟶ Prop) (d a b c : X), G(d,a) ⟶ G(a,b) ⟶
G(b,c) ⟶ (∀ x, W(x) ⟶ G(c,x)) ⟶ ∃ i j k, ∀ x, W(x) ⟶ G(d,i) ∧ G(i,j) ∧ G(j,k) ∧
G(k,x)
~~~

**回译**　若道生一、一生二、二生三且三生每一物，就能为所有物选定同一组三个中间项，逐级从道通到该物。

**范围与前提**　「生」在各句中暂作同一关系，未设传递律。

[Lean 4 · sharedGenerativeStages](../../corpus/chapters/Daodejing.lean#L368-L372)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem sharedGenerativeStages :
    ∀ (X : Type) (G : X → X → Prop) (W : X → Prop) (d a b c : X), G d a → G a b → G b c
    → (∀ x, W x → G c x) → ∃ i j k, ∀ x, W x → G d i ∧ G i j ∧ G j k ∧ G k x := by
  intro X G W d a b c first second third many
  exact ⟨a, b, c, fun x hx => ⟨first, second, third, many x hx⟩⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-043

**入无间给出的依据**

《道德經》 · [王弼本 · 第四十三章](<https://zh.wikisource.org/w/index.php?oldid=14096719#四十三章>)

> 無有入無間，吾是以知無為之有益。

「入无间」先给出一例，足以排除凡能入必有隙。王弼以虚无柔弱无所不通解释「以此推之」。

**形式逻辑**　例证与类推

X 所入之处 · I 无有能入 · G 有间隙 · B 无为有益

~~~text
∀ (X : 𝒰) (I G : X ⟶ Prop) (B : Prop), (∃ x, I(x) ∧ ¬ G(x)) ⟶ ((∃ x, I(x) ∧ ¬
G(x)) ⟶ B) ⟶ ¬ (∀ x, I(x) ⟶ G(x)) ∧ B
~~~

**回译**　若「无有」能进入某处，那里又没有空隙，且这类事例足以说明无为有益，那么有隙并非能入的必要条件，无为有益的判断也成立。

**范围与前提**　把这种通达算作无为之益的根据，是本条明列的类推前提。

[Lean 4 · entryWithoutGap](../../corpus/chapters/Daodejing.lean#L375-L381)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem entryWithoutGap :
    ∀ (X : Type) (I G : X → Prop) (B : Prop), (∃ x, I x ∧ ¬ G x) → ((∃ x, I x ∧ ¬ G x)
    → B) → ¬ (∀ x, I x → G x) ∧ B := by
  intro X I G B exampleOfEntry analogy
  refine ⟨?_, analogy exampleOfEntry⟩
  obtain ⟨x, hi, hn⟩ := exampleOfEntry
  exact fun h => hn (h x hi)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-044

**从多藏到厚亡**

《道德經》 · [王弼本 · 第四十四章](<https://zh.wikisource.org/w/index.php?oldid=14096719#四十四章>)

> 多藏必厚亡

王弼用「不与物散」及「攻之者众」说明积藏如何招损。

**形式逻辑**　注文补足

X 人 · H 多藏 · S 所藏不散 · A 遭众人攻取 · L 损失深重

~~~text
∀ (X : 𝒰) (H S A L : X ⟶ Prop), (∀ x, H(x) ⟶ S(x)) ⟶ (∀ x, H(x) ∧ S(x) ⟶ A(x)) ⟶
(∀ x, A(x) ⟶ L(x)) ⟶ ∀ x, H(x) ⟶ L(x)
~~~

**回译**　若多藏者不散其财，多藏而不散者遭众人攻取，遭此攻取者厚亡，则每位多藏者都厚亡。

**范围与前提**　把不散与多藏一并保留到攻取这一步，免得仅凭一时未分散财物便作判断。众攻足以招致厚亡依注文作强读。

[Lean 4 · costOfHoarding](../../corpus/chapters/Daodejing.lean#L384-L388)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem costOfHoarding :
    ∀ (X : Type) (H S A L : X → Prop), (∀ x, H x → S x) → (∀ x, H x ∧ S x → A x) → (∀
    x, A x → L x) → ∀ x, H x → L x := by
  intro X H S A L retain attack loss x hx
  exact loss x (attack x ⟨hx, retain x hx⟩)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-045

**若缺而用不弊**

《道德經》 · [王弼本 · 第四十五章](<https://zh.wikisource.org/w/index.php?oldid=14096719#四十五章>)

> 大成若缺，其用不弊。

「若」落在外观上。

**形式逻辑**　例证反驳

X 所论之物 · A 若有缺 · B 其用衰弊 · a 这里举出的大成之物

~~~text
∀ (X : 𝒰) (A B : X ⟶ Prop) (a : X), A(a) ⟶ ¬ B(a) ⟶ ¬ (∀ x, A(x) ⟶ B(x))
~~~

**回译**　对任一对象，若它看似有缺而功用不衰，就能排除一切看似有缺的东西都功用衰败这一通则。

**范围与前提**　「大成」在此提供一个例型，论证取一个实例作见证。是否真的有缺未入前提。下文别处可复用这种见证法。

用于　[DDJ-055 · 赤子的握力](#ddj-055) · [DDJ-072 · 自爱与自贵的界线](#ddj-072) · [DDJ-080 · 舟舆之有与乘用之无](#ddj-080)

[Lean 4 · apparentLackDoesNotDisable](../../corpus/chapters/Daodejing.lean#L391-L394)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem apparentLackDoesNotDisable :
    ∀ (X : Type) (A B : X → Prop) (a : X), A a → ¬ B a → ¬ (∀ x, A x → B x) := by
  intro X A B a ha hb rule
  exact hb (rule a ha)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-046

**两种马事所能反推的条件**

《道德經》 · [王弼本 · 第四十六章](<https://zh.wikisource.org/w/index.php?oldid=14096719#四十六章>)

> 天下有道，卻走馬以糞。天下無道，戎馬生於郊。

两句的主词都是天下。有道与无道各有一个结果，由某一结果的缺席可以回到另一支。

**形式逻辑**　条件推断

X 时局 · D 天下有道 · F 走马退归治田 · W 郊外繁育戎马

~~~text
∀ (X : 𝒰) (D F W : X ⟶ Prop), (∀ x, D(x) ⟶ F(x)) ⟶ (∀ x, ¬ D(x) ⟶ W(x)) ⟶ ∀ x,
(¬ F(x) ⟶ W(x)) ∧ (¬ W(x) ⟶ F(x))
~~~

**回译**　若有道即退马治田、无道即郊生戎马，则每一时局中，未退马治田可推出郊生戎马，未郊生戎马可推出退马治田。

**范围与前提**　假定有道与无道穷尽同一时局。原句没有排除两类马并存，故未设 F 与 W 互斥。

[Lean 4 · horsesAtHomeAndFront](../../corpus/chapters/Daodejing.lean#L397-L404)　Classical.choice, Quot.sound, propext

<details>
<summary>查看完整证明</summary>

~~~lean
theorem horsesAtHomeAndFront :
    ∀ (X : Type) (D F W : X → Prop), (∀ x, D x → F x) → (∀ x, ¬ D x → W x) → ∀ x, (¬ F
    x → W x) ∧ (¬ W x → F x) := by
  intro X D F W farm war x
  constructor
  · exact fun nf => war x (fun hd => nf (farm x hd))
  · intro nw
    exact farm x (Classical.byContradiction fun nd => nw (war x nd))
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-047

**出行之远与所得之少**

《道德經》 · [王弼本 · 第四十七章](<https://zh.wikisource.org/w/index.php?oldid=14096719#四十七章>)

> 其出彌遠，其知彌少。

王弼把愈远愈迷限于未得其宗而求之于众者。就这一过程读「弥」字，须比较两处。

**形式逻辑**　比较关系

X 同一求者在外求过程中的位置 · F 比另一处更远 · K 比另一处所知更少

~~~text
∀ (X : 𝒰) (F K : X ⟶ X ⟶ Prop), (∀ a b, F(a,b) ⟶ K(a,b)) ⟶ (∀ a b, K(a,b) ⟶ ¬
K(b,a)) ⟶ ∀ a b, F(a,b) ⟶ K(a,b) ∧ a ≠ b ∧ ¬ K(b,a)
~~~

**回译**　若每次走得更远都所知更少，且较少关系不对称，则只要一处比另一处远，两处就有别，远处所知较少，近处不会反而所知更少。

**范围与前提**　另取所知较少的不对称性，便能从距离差异排除反向的知识比较。

[Lean 4 · fartherAndLess](../../corpus/chapters/Daodejing.lean#L407-L415)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem fartherAndLess :
    ∀ (X : Type) (F K : X → X → Prop), (∀ a b, F a b → K a b) → (∀ a b, K a b → ¬ K b
    a) → ∀ a b, F a b → K a b ∧ a ≠ b ∧ ¬ K b a := by
  intro X F K farther asym a b hf
  have hk := farther a b hf
  refine ⟨hk, ?_, asym a b hk⟩
  intro h
  subst b
  exact asym a a hk hk
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-048

**反复减损何时能到无为**

《道德經》 · [王弼本 · 第四十八章](<https://zh.wikisource.org/w/index.php?oldid=14096719#四十八章>)

> 損之又損，以至於無為。無為而無不為。

「日损」给了方向。「以至于」还涉及终点。

**形式逻辑**　有限递降模型

ℕ 标记步骤 · r 每步所余造作的自然数等级 · W 达到无为 · D 此步应成之事皆得成

~~~text
∀ (r : ℕ ⟶ ℕ) (W D : ℕ ⟶ Prop), (∀ n, ¬ W(n) ⟶ r(n + 1) < r(n)) ⟶ (∀ n, W(n) ⟶
D(n)) ⟶ ∃ n, W(n) ∧ D(n)
~~~

**回译**　任给等级序列，若每逢尚未达到无为，下一步所余造作的等级就更低，且无为时事皆得成，则至少有一步同时无为而事皆得成。

**范围与前提**　重构假定只要尚未无为，余下的造作就能按自然数等级严格下降。自然数上的递降必停，这个有穷条件由解释者加入。末句按无为时无事不成读。

[Lean 4 · diminishToRest](../../corpus/chapters/Daodejing.lean#L418-L432)　Classical.choice, Quot.sound, propext

<details>
<summary>查看完整证明</summary>

~~~lean
theorem diminishToRest :
    ∀ (r : Nat → Nat) (W D : Nat → Prop), (∀ n, ¬ W n → (r (n + 1)) < r n) → (∀ n, W n
    → D n) → ∃ n, W n ∧ D n := by
  intro r W D less done
  apply Classical.byContradiction
  intro never
  have fall (n : Nat) : r (n+1) < r n := less n (fun w => never ⟨n, w, done n w⟩)
  have bound (n : Nat) : r n + n ≤ r 0 := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      have h := fall n
      omega
  have h := bound (r 0 + 1)
  omega
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-049

**两句「吾善之」的对象**

《道德經》 · [王弼本 · 第四十九章](<https://zh.wikisource.org/w/index.php?oldid=14096719#四十九章>)

> 善者，吾善之；不善者，吾亦善之

首个「善」述及对方，第二个「善」述及我如何待他。「亦」让两支归于同一行动。

**形式逻辑**　分情况证明

X 百姓 · G 对方善 · K 我善待对方

~~~text
∀ (X : 𝒰) (G K : X ⟶ Prop), (∀ x, G(x) ⟶ K(x)) ⟶ (∀ x, ¬ G(x) ⟶ K(x)) ⟶ ∀ x,
K(x)
~~~

**回译**　若我善待一切善者，也善待一切不善者，则每一位百姓都得我善待。

**范围与前提**　按「不善」覆盖 G 的否定来分情况。受者此后是否变善，另须根据。

用于　[DDJ-062 · 宝道与保全的不同根据](#ddj-062)

[Lean 4 · kindAcrossBothCases](../../corpus/chapters/Daodejing.lean#L435-L438)　Classical.choice, Quot.sound, propext

<details>
<summary>查看完整证明</summary>

~~~lean
theorem kindAcrossBothCases :
    ∀ (X : Type) (G K : X → Prop), (∀ x, G x → K x) → (∀ x, ¬ G x → K x) → ∀ x, K x := by
  intro X G K good other x
  exact (Classical.em (G x)).elim (good x) (other x)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-050

**无死地与无所容刃**

《道德經》 · [王弼本 · 第五十章](<https://zh.wikisource.org/w/index.php?oldid=14096719#五十章>)

> 兵無所容其刃。夫何故？以其無死地。

「何故」向前解释「无所」。

**形式逻辑**　必要条件

X 可乘之处 · D 对此人构成死地 · B 刀刃能在此处加害

~~~text
∀ (X : 𝒰) (D B : X ⟶ Prop), (∀ x, B(x) ⟶ D(x)) ⟶ ¬ (∃ x, D(x)) ⟶ ¬ (∃ x, B(x))
~~~

**回译**　若每个能容刃加害之处都是此人的死地，而此人没有任何死地，则没有一处能容刃加害。

**范围与前提**　以善摄生者为固定对象，把容刃的处所必是其死地补为关系前提。取兵刃一例就能辨明处所量词的范围。

用于　[DDJ-074 · 以死相惧的前提](#ddj-074)

[Lean 4 · noFootholdForHarm](../../corpus/chapters/Daodejing.lean#L441-L445)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem noFootholdForHarm :
    ∀ (X : Type) (D B : X → Prop), (∀ x, B x → D x) → ¬ (∃ x, D x) → ¬ (∃ x, B x) := by
  intro X D B foothold none
  rintro ⟨x, hx⟩
  exact none ⟨x, foothold x hx⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-051

**同一物的生、畜、形、成**

《道德經》 · [王弼本 · 第五十一章](<https://zh.wikisource.org/w/index.php?oldid=14096719#五十一章>)

> 道生之，德畜之，物形之，勢成之。

四个「之」指向同一物。王弼用三处「而后」解释这一排列。对每一物，畜与形就成了生和成之间可以指认的两环。

**形式逻辑**　注文次序

X 各物 · b n f c 分别给出该物生、畜、形、成所在的次序位置

~~~text
∀ (X : 𝒰) (b n f c : X ⟶ ℕ), (∀ x, b(x) < n(x)) ⟶ (∀ x, n(x) < f(x)) ⟶ (∀ x,
f(x) < c(x)) ⟶ ∀ x, (∃ i j, b(x) < i ∧ i < j ∧ j < c(x)) ∧ b(x) + 3 ≤ c(x)
~~~

**回译**　若每一物都是生而后畜、畜而后形、形而后成，则对每一物，生与成之间至少有两个依次排列的位置，首末相差至少三。

**范围与前提**　严格先后和自然数位置是对注文的具体化。这里只比较同一物的环节，未给不同物安排共同年代。

[Lean 4 · stagesOfFormation](../../corpus/chapters/Daodejing.lean#L448-L455)　Classical.choice, Quot.sound, propext

<details>
<summary>查看完整证明</summary>

~~~lean
theorem stagesOfFormation :
    ∀ (X : Type) (b n f c : X → Nat), (∀ x, b x < n x) → (∀ x, n x < f x) → (∀ x, f x <
    c x) → ∀ x, (∃ i j, b x < i ∧ i < j ∧ j < c x) ∧ (b x) + 3 ≤ c x := by
  intro X b n f c born fed formed x
  have a := born x
  have d := fed x
  have e := formed x
  exact ⟨⟨n x, f x, a, d, e⟩, by omega⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-052

**从得母到复守其母**

《道德經》 · [王弼本 · 第五十二章](<https://zh.wikisource.org/w/index.php?oldid=14096719#五十二章>)

> 既得其母，以知其子，既知其子，復守其母，沒身不殆。

王弼释母为本，子为末。知末之后又出现「复守」，说明得本、知末这段经历到此还要接上守本。

**形式逻辑**　条件辨析

G 已得其母 · K 知其子 · R 知子后仍守其母 · S 终身不殆

~~~text
(∀ G K R S : Prop, (G ⟶ K) ⟶ (K ∧ R ⟶ S) ⟶ G ∧ R ⟶ S) ∧ (∃ G K R S : Prop, (G ⟶
K) ∧ (K ∧ R ⟶ S) ∧ G ∧ K ∧ ¬ R ∧ ¬ S)
~~~

**回译**　若得母足以知子、知子且复守足以不殆，得母且复守即可不殆。两条规则也容许得母而知子、未复守且不能免殆的情形。

**范围与前提**　按「知子且复守」作不殆的充分条件。另给一个得母且知子却不复守的赋值，检验省去该条件的后果。

[Lean 4 · returnToTheRoot](../../corpus/chapters/Daodejing.lean#L458-L463)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem returnToTheRoot :
    (∀ G K R S : Prop, (G → K) → (K ∧ R → S) → G ∧ R → S) ∧ (∃ G K R S : Prop, (G → K)
    ∧ (K ∧ R → S) ∧ G ∧ K ∧ ¬ R ∧ ¬ S) := by
  constructor
  · exact fun _ _ _ _ grasp guard h => guard ⟨grasp h.1, h.2⟩
  · exact ⟨True, True, False, False, id, fun h => h.2, trivial, trivial, id, id⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-053

**朝廷修洁与田仓的处境**

《道德經》 · [王弼本 · 第五十三章](<https://zh.wikisource.org/w/index.php?oldid=14096719#五十三章>)

> 朝甚除，田甚蕪，倉甚虛

「朝」依王弼读为宫室。把三个「甚」所加强的景象放在同一时局中，便可检验只凭宫室推断田仓的做法。

**形式逻辑**　同一时局的见证

X 时局 · C 宫室洁好 · W 田甚荒芜 · E 仓甚空虚 · a 所描写的时局

~~~text
∀ (X : 𝒰) (C W E : X ⟶ Prop) (a : X), C(a) ⟶ W(a) ⟶ E(a) ⟶ ¬ (∀ x, C(x) ⟶ ¬
W(x)) ∧ ¬ (∀ x, C(x) ⟶ ¬ E(x))
~~~

**回译**　若同一时局宫室洁好、田荒而仓虚，则无论以宫室洁好担保田不荒，还是担保仓不虚，都有反例。

**范围与前提**　取经文描写为一例。王弼还把田芜仓虚归因于修饰宫室。本条推论只需它们同时出现。

[Lean 4 · courtAndGranary](../../corpus/chapters/Daodejing.lean#L466-L470)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem courtAndGranary :
    ∀ (X : Type) (C W E : X → Prop) (a : X), C a → W a → E a → ¬ (∀ x, C x → ¬ W x) ∧ ¬
    (∀ x, C x → ¬ E x) := by
  intro X C W E a hc hw he
  exact ⟨fun h => h a hc hw, fun h => h a hc he⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-054

**修之于身与修之于家**

《道德經》 · [王弼本 · 第五十四章](<https://zh.wikisource.org/w/index.php?oldid=14096719#五十四章>)

> 修之於身，其德乃真；修之於家，其德乃餘

从身到家，「修之」再说一遍，德的描述也从真转为余。王弼说修之不废而所施转大，给出了延展工夫的线索。

**形式逻辑**　量域检验

𝔹 中 false 表身、true 表家 · P 在此层面修 · V 此层面相应之德已见，身取真，家取余

~~~text
∃ P V : 𝔹 ⟶ Prop, (∀ s, P(s) ⟶ V(s)) ∧ P(false) ∧ V(false) ∧ ¬ P(true) ∧ ¬
V(true)
~~~

**回译**　存在一种赋值，两层都符合在该层修便见该层德效的规则，修身且德真，而尚未修于家、德尚未有余。

**范围与前提**　只截取身、家两项来检验条件。若只保留各层修德的条件句，工夫已经扩至家庭尚无保证。

[Lean 4 · cultivationAtItsOwnScale](../../corpus/chapters/Daodejing.lean#L473-L477)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem cultivationAtItsOwnScale :
    ∃ P V : Bool → Prop, (∀ s, P s → V s) ∧ P false ∧ V false ∧ ¬ P true ∧ ¬ V true := by
  refine ⟨fun x => x = false, fun x => x = false, fun _ h => h, rfl, rfl, ?_, ?_⟩
  · exact fun h => Bool.false_ne_true h.symm
  · exact fun h => Bool.false_ne_true h.symm
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-055

**赤子的握力**

《道德經》 · [王弼本 · 第五十五章](<https://zh.wikisource.org/w/index.php?oldid=14096719#五十五章>)

> 骨弱筋柔而握固。

赤子之例用「而」将柔弱与握固写在同一身体上。沿第四十五章的见证法，只须取这一例，便能排除凡柔弱必不能握固的判断。

**形式逻辑**　例证反驳

X 所论的人 · S 骨弱筋柔 · F 握固 · a 章中所举赤子

~~~text
∀ (X : 𝒰) (S F : X ⟶ Prop) (a : X), S(a) ⟶ F(a) ⟶ ¬ (∀ x, S(x) ⟶ ¬ F(x))
~~~

**回译**　若这个赤子骨弱筋柔却握得牢，则一切骨弱筋柔者都握不牢的全称命题为假。

**范围与前提**　王弼还以柔弱本身解释握固。由这一例只推出两者相容，未把它推广为普遍因果律。

调用　[DDJ-045 · 若缺而用不弊](#ddj-045)

[Lean 4 · infantGrip](../../corpus/chapters/Daodejing.lean#L480-L483)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem infantGrip :
    ∀ (X : Type) (S F : X → Prop) (a : X), S a → F a → ¬ (∀ x, S x → ¬ F x) := by
  intro X S F a hs hf
  exact apparentLackDoesNotDisable X S (fun x => ¬ F x) a hs (fun hn => hn hf)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-056

**知者与言者的范围**

《道德經》 · [王弼本 · 第五十六章](<https://zh.wikisource.org/w/index.php?oldid=14096719#五十六章>)

> 知者不言，言者不知。

两个「者」互换位置，两句都排除同一人兼具知与言。王弼以因自然和造事端分别释知与言。

**形式逻辑**　等价与反模型

X 同一语境中的人 · K 知 · S 言 · 反模型用 𝔹 代两人

~~~text
(∀ (X : 𝒰) (K S : X ⟶ Prop), (∀ x, K(x) ⟶ ¬ S(x)) ↔ (∀ x, S(x) ⟶ ¬ K(x))) ∧ (∃ K
S : 𝔹 ⟶ Prop, (∀ x, K(x) ⟶ ¬ S(x)) ∧ (∀ x, S(x) ⟶ ¬ K(x)) ∧ (∃ x, K(x)) ∧ ∃ x, ¬
K(x) ∧ ¬ S(x))
~~~

**回译**　任意同域的知与言，知者不言等价于言者不知。存在两人满足两句，其中有人知，另有人二者皆无。

**范围与前提**　固定知、言的语境和对象。两句均未要求人人必居一类。模型保留一位知者，同时容许另一位既不知也不言。

用于　[DDJ-081 · 信言、善者与知者的三组复句](#ddj-081)

[Lean 4 · knowingAndSpeaking](../../corpus/chapters/Daodejing.lean#L486-L495)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem knowingAndSpeaking :
    (∀ (X : Type) (K S : X → Prop), (∀ x, K x → ¬ S x) ↔ (∀ x, S x → ¬ K x)) ∧ (∃ K S :
    Bool → Prop, (∀ x, K x → ¬ S x) ∧ (∀ x, S x → ¬ K x) ∧ (∃ x, K x) ∧ ∃ x, ¬ K x ∧ ¬
    S x) := by
  constructor
  · intro X K S
    exact ⟨fun h x hs hk => h x hk hs, fun h x hk hs => h x hs hk⟩
  · refine ⟨fun x => x = true, fun _ => False, ?_, ?_, ⟨true, rfl⟩, false, Bool.false_ne_true, id⟩
    · exact fun _ _ => id
    · exact fun _ h => h.elim
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-057

**忌讳与贫困的变化方向**

《道德經》 · [王弼本 · 第五十七章](<https://zh.wikisource.org/w/index.php?oldid=14096719#五十七章>)

> 天下多忌諱，而民彌貧

「弥」写民贫加深。王弼指出多设忌讳原想使人以贫为耻，实际出现的贫困变化可用来检验欲求的效果。

**形式逻辑**　比较检验

X 可比时局 · p 忌讳的繁多程度 · q 百姓的贫困程度 · a b 相比较的两局

~~~text
∀ (X : 𝒰) (p q : X ⟶ ℕ) (a b : X), p(a) < p(b) ⟶ q(a) < q(b) ⟶ ¬ (∀ i j, p(i) <
p(j) ⟶ q(j) < q(i))
~~~

**回译**　若 b 的忌讳比 a 多而民贫也比 a 深，就不能成立一条通则，说可比的任何两局中，忌讳更多的一局民贫总较轻。

**范围与前提**　只比较经文描述的这一对情形，暂用自然数给出次序。把多设忌讳总能减轻贫困写成待检验的政策主张。

[Lean 4 · prohibitionsAndPoverty](../../corpus/chapters/Daodejing.lean#L498-L502)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem prohibitionsAndPoverty :
    ∀ (X : Type) (p q : X → Nat) (a b : X), p a < p b → q a < q b → ¬ (∀ i j, p i < p j
    → q j < q i) := by
  intro X p q a b hp hq rule
  exact Nat.lt_asymm hq (rule a b hp)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-058

**相倚相伏与必然转化**

《道德經》 · [王弼本 · 第五十八章](<https://zh.wikisource.org/w/index.php?oldid=14096719#五十八章>)

> 禍兮福之所倚，福兮禍之所伏。

「倚」「伏」使处在一境中的人还要顾及另一种走向。把潜伏的关联和现实的演变分别写出，才能看出二者间尚缺何种联系。

**形式逻辑**　关系反模型

𝔹 代祸、福两种处境 · R 一种处境中含有另一种走向 · N 实际下一步

~~~text
∃ (R : 𝔹 ⟶ 𝔹 ⟶ Prop) (N : 𝔹 ⟶ 𝔹), R(false,true) ∧ R(true,false) ∧ (∀ x, N(x) =
x) ∧ ∃ x y, R(x,y) ∧ N(x) ≠ y
~~~

**回译**　能让两境都潜含另一种走向，同时令每一境下一步仍维持原状，因而至少有一处潜在走向没有在下一步实现。

**范围与前提**　R 只记潜在走向，未规定它必定实现。取两境各自持续的演变检验强读法。此模型只处理所引两句。

[Lean 4 · concealedTurn](../../corpus/chapters/Daodejing.lean#L505-L509)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem concealedTurn :
    ∃ (R : Bool → Bool → Prop) (N : Bool → Bool), R false true ∧ R true false ∧ (∀ x, N
    x = x) ∧ ∃ x y, R x y ∧ N x ≠ y := by
  exact ⟨fun x y => x ≠ y, id, Bool.false_ne_true,
    fun h => Bool.false_ne_true h.symm, fun _ => rfl, false, true, Bool.false_ne_true, Bool.false_ne_true⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-059

**可以有国与有国之母**

《道德經》 · [王弼本 · 第五十九章](<https://zh.wikisource.org/w/index.php?oldid=14096719#五十九章>)

> 莫知其極，可以有國；有國之母，可以長久

依经文从嗇走到「可以有国」。末段加了一个「母」字。王弼以国之所以安释母，并把重积德与图根相连。因此长久的根据可在前段重积德处另取。

**形式逻辑**　推论条件

S 嗇 · E 早服 · D 重积德 · K 无不克 · U 莫知其极 · C 可以有国 · M 具安国之本 · L 可以长久

~~~text
∀ S E D K U C M L : Prop, (S ⟶ E) ⟶ (E ⟶ D) ⟶ (D ⟶ K) ⟶ (K ⟶ U) ⟶ (U ⟶ C) ⟶ (D ⟶
M) ⟶ (M ⟶ L) ⟶ S ⟶ C ∧ L
~~~

**回译**　给定嗇至早服、积德、无不克、莫知其极、可有国的顺推规则，若积德给出安国之本，而有本便可以长久，则嗇可同时导出可以有国和可以长久。

**范围与前提**　各「谓之」在此只顺读。由重积德到具安国之本采用注文的解释。C、L 都保留「可以」的语气。

[Lean 4 · rootOfLastingRule](../../corpus/chapters/Daodejing.lean#L512-L517)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem rootOfLastingRule :
    ∀ S E D K U C M L : Prop, (S → E) → (E → D) → (D → K) → (K → U) → (U → C) → (D → M)
    → (M → L) → S → C ∧ L := by
  intro S E D K U C M L early store master boundless rule root last thrift
  have accumulated := store (early thrift)
  exact ⟨rule (boundless (master accumulated)), last (root accumulated)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-060

**鬼神与圣人各不伤人**

《道德經》 · [王弼本 · 第六十章](<https://zh.wikisource.org/w/index.php?oldid=14096719#六十章>)

> 非其鬼不神，其神不傷人；非其神不傷人，聖人亦不傷人。

「非其鬼不神」修正最初「不神」的说法。王弼分说神不伤人和圣人亦不伤人，再合说「两不相伤」。后一句的「亦」把另一个行动者纳入。

**形式逻辑**　主词与否定

X 人 · G 鬼神伤及此人 · S 圣人伤及此人 · V 鬼神具有神力

~~~text
∀ (X : 𝒰) (G S : X ⟶ Prop) (V : Prop), V ⟶ (∀ x, ¬ G(x)) ⟶ (∀ x, ¬ S(x)) ⟶ V ∧ ¬
(∃ x, G(x) ∨ S(x))
~~~

**回译**　若鬼神仍有神力且无一人受其伤害，圣人也不伤任何人，则鬼神有神力，同时无人受到鬼神或圣人的伤害。

**范围与前提**　就以道莅天下的处境说，依王弼以人为两种作用的共同对象。将仍有神力视为前提，保留效力与伤害的区别。

[Lean 4 · spiritsAndSage](../../corpus/chapters/Daodejing.lean#L520-L526)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem spiritsAndSage :
    ∀ (X : Type) (G S : X → Prop) (V : Prop), V → (∀ x, ¬ G x) → (∀ x, ¬ S x) → V ∧ ¬
    (∃ x, G x ∨ S x) := by
  intro X G S V spirit ghost sage
  refine ⟨spirit, ?_⟩
  rintro ⟨x, h⟩
  exact h.elim (ghost x) (sage x)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-061

**处下时两个「取」的方向**

《道德經》 · [王弼本 · 第六十一章](<https://zh.wikisource.org/w/index.php?oldid=14096719#六十一章>)

> 大國以下小國，則取小國；小國以下大國，則取大國。

王弼释第一个「取」为小国附之，第二个为大国纳之。处下的主词换了，所成的关系也随之换了。

**形式逻辑**　关系重构

X 国 · L 对另一国处下 · A 归附另一国 · R 接纳另一国 · b 大国 · s 小国

~~~text
∀ (X : 𝒰) (L A R : X ⟶ X ⟶ Prop) (b s : X), (L(b,s) ⟶ A(s,b)) ⟶ (L(s,b) ⟶
R(b,s)) ⟶ s ≠ b ⟶ L(b,s) ∧ L(s,b) ⟶ ∃ x, x ≠ b ∧ A(x,b) ∧ R(b,x)
~~~

**回译**　若大国处下即小国归附，小国处下即大国接纳，而两国有别且各向对方处下，则大国确有另一国归附于它，并受它接纳。

**范围与前提**　固定这一大一小两国，各依其本句规则。另要求两国有别。这里只给双方都处下时的一个充分条件，未从中导出大国的义务。

[Lean 4 · twoRolesOfTaking](../../corpus/chapters/Daodejing.lean#L529-L533)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem twoRolesOfTaking :
    ∀ (X : Type) (L A R : X → X → Prop) (b s : X), (L b s → A s b) → (L s b → R b s) →
    s ≠ b → L b s ∧ L s b → ∃ x, x ≠ b ∧ A x b ∧ R b x := by
  intro X L A R b s joins accepts different both
  exact ⟨s, different, joins both.1, accepts both.2⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-062

**宝道与保全的不同根据**

《道德經》 · [王弼本 · 第六十二章](<https://zh.wikisource.org/w/index.php?oldid=14096719#六十二章>)

> 善人之寶，不善人之所保。

章中紧接着说「人之不善，何棄之有？」不善者这一路由保全说到不弃，善者一路则从宝道说起。第四十九章用过的分情况论证在这里仍可用。

**形式逻辑**　分情况证明

X 人 · G 善 · T 以道为宝 · P 由道保全 · A 可以弃置此人

~~~text
∀ (X : 𝒰) (G T P A : X ⟶ Prop), (∀ x, G(x) ⟶ T(x)) ⟶ (∀ x, ¬ G(x) ⟶ P(x)) ⟶ (∀
x, T(x) ⟶ ¬ A(x)) ⟶ (∀ x, P(x) ⟶ ¬ A(x)) ⟶ ∀ x, ¬ A(x)
~~~

**回译**　若善者以道为宝、不善者由道保全，并且以道为宝或由道保全任一项都足以排除弃置的许可，则无人可弃。

**范围与前提**　保全者不当弃依反问与王弼「免放」重构，另补以道为宝者也不当弃，才可把结论扩到所有人。A 表示许可。

调用　[DDJ-049 · 两句「吾善之」的对象](#ddj-049)

[Lean 4 · shelterForBoth](../../corpus/chapters/Daodejing.lean#L536-L541)　Classical.choice, Quot.sound, propext

<details>
<summary>查看完整证明</summary>

~~~lean
theorem shelterForBoth :
    ∀ (X : Type) (G T P A : X → Prop), (∀ x, G x → T x) → (∀ x, ¬ G x → P x) → (∀ x, T
    x → ¬ A x) → (∀ x, P x → ¬ A x) → ∀ x, ¬ A x := by
  intro X G T P A treasure shelter keepT keepP
  exact kindAcrossBothCases X G (fun x => ¬ A x)
    (fun x h => keepT x (treasure x h)) (fun x h => keepP x (shelter x h))
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-063

**筹划一件难事的早期时机**

《道德經》 · [王弼本 · 第六十三章](<https://zh.wikisource.org/w/index.php?oldid=14096719#六十三章>)

> 圖難於其易，為大於其細

「图难于其易」给出行动指示。随后「天下難事必作於易」才说明总有这样的开端。「其」要求筹划所指的仍是同一件事。

**形式逻辑**　阶段与规范

X 事务 · T 阶段 · D 事难 · O 是该事的开端 · E 该事在此阶段尚易 · P 应在此阶段图谋该事

~~~text
∀ (X T : 𝒰) (D : X ⟶ Prop) (O E P : X ⟶ T ⟶ Prop), (∀ x, D(x) ⟶ ∃ t, O(x,t) ∧
E(x,t)) ⟶ (∀ x t, D(x) ⟶ O(x,t) ⟶ E(x,t) ⟶ P(x,t)) ⟶ ∀ x, D(x) ⟶ ∃ t, O(x,t) ∧
E(x,t) ∧ P(x,t)
~~~

**回译**　若每件难事都有尚易的起始阶段，且难事在这种开端就应筹划，则每件难事都能指认一个既是开端、当时尚易、又应当着手筹划的阶段。

**范围与前提**　分别列出有易始的描述与及早筹划的规范。限定在难事一支，未把「应图」当作已经筹划或必定办成。

[Lean 4 · workAtTheBeginning](../../corpus/chapters/Daodejing.lean#L544-L549)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem workAtTheBeginning :
    ∀ (X T : Type) (D : X → Prop) (O E P : X → T → Prop), (∀ x, D x → ∃ t, O x t ∧ E x
    t) → (∀ x t, D x → O x t → E x t → P x t) → ∀ x, D x → ∃ t, O x t ∧ E x t ∧ P x t := by
  intro X T D O E P outset plan x hard
  obtain ⟨t, ho, he⟩ := outset x hard
  exact ⟨t, ho, he, plan x t hard ho he⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-064

**从为者败之到无为故无败**

《道德經》 · [王弼本 · 第六十四章](<https://zh.wikisource.org/w/index.php?oldid=14096719#六十四章>)

> 為者敗之，執者失之。是以聖人無為故無敗，無執故無失。

「为者败之」给出强为的后果。即使这句为真，未强为的事还可能因临近完成时疏忽而败。章内另说「慎終如始，則無敗事」，王弼亦强调慎终。

**形式逻辑**　反模型与补足

W 对该事强为 · F 该事失败 · C 对该事慎终如始

~~~text
(∃ W F : Prop, (W ⟶ F) ∧ ¬ W ∧ F) ∧ (∀ W C F : Prop, (¬ W ⟶ C) ⟶ (C ⟶ ¬ F) ⟶ ¬ W
⟶ ¬ F)
~~~

**回译**　存在强为便败这一条件成立、实际未强为而仍失败的赋值。若另有无为即慎终如始及慎终如始便不败两条规则，就能推出无为则不败。

**范围与前提**　取「为、败」一支。若把这里圣人的无为理解为包含始终谨慎，便补上了所需的联系。这个连接由解释者承担。

[Lean 4 · nonInterferenceAndFailure](../../corpus/chapters/Daodejing.lean#L552-L557)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem nonInterferenceAndFailure :
    (∃ W F : Prop, (W → F) ∧ ¬ W ∧ F) ∧ (∀ W C F : Prop, (¬ W → C) → (C → ¬ F) → ¬ W →
    ¬ F) := by
  constructor
  · exact ⟨False, True, fun _ => trivial, id, trivial⟩
  · exact fun _ _ _ cautious safe hw => safe (cautious hw)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-065

**智术与随之而生的规避**

《道德經》 · [王弼本 · 第六十五章](<https://zh.wikisource.org/w/index.php?oldid=14096719#六十五章>)

> 以智治國，國之賊

王弼叙述以术防伪、民知其术、随而避之的过程。防法和规避方法须成对，不能要求每一种新的防法都被同一种回应避开。

**形式逻辑**　注文机制

X 防民之术 · Y 回应 · K 民已知其术 · R 针对此术的回应 · E 能避开该术 · U 此术无从规避

~~~text
∀ (X Y : 𝒰) (K : X ⟶ Prop) (R E : X ⟶ Y ⟶ Prop) (U : X ⟶ Prop), (∀ x, K(x) ⟶ ∃
y, R(x,y) ∧ E(x,y)) ⟶ (∀ x, U(x) ⟶ ∀ y, R(x,y) ⟶ ¬ E(x,y)) ⟶ ¬ (∃ x, K(x) ∧
U(x))
~~~

**回译**　若每种已被识破的防法都有能避开的针对性回应，且无从规避的防法排除一切此类回应，则没有一种防法既已被识破又无从规避。

**范围与前提**　在民已识破且能应对的条件下，将无从规避解释为所有针对性回应均不能避开。这里只检验防法的局限，国之受害仍须评价。

[Lean 4 · evasionOfSchemes](../../corpus/chapters/Daodejing.lean#L560-L566)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem evasionOfSchemes :
    ∀ (X Y : Type) (K : X → Prop) (R E : X → Y → Prop) (U : X → Prop), (∀ x, K x → ∃ y,
    R x y ∧ E x y) → (∀ x, U x → ∀ y, R x y → ¬ E x y) → ¬ (∃ x, K x ∧ U x) := by
  intro X Y K R E U evade block
  rintro ⟨x, hx, hu⟩
  obtain ⟨y, hy, he⟩ := evade x hx
  exact block x hu y hy he
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-066

**言下与身后各有所属**

《道德經》 · [王弼本 · 第六十六章](<https://zh.wikisource.org/w/index.php?oldid=14096719#六十六章>)

> 欲上民，必以言下之。欲先民，必以身後之。

经文先以江海处下为喻。转至人事，言辞与自身行止分别承接两种意向。两项意向可以落在同一位治者身上。

**形式逻辑**　规范范围

X 有志于治者 · U 欲上民 · F 欲先民 · L 应以言下民 · B 应以身后民

~~~text
(∀ (X : 𝒰) (U F L B : X ⟶ Prop), (∀ x, U(x) ⟶ L(x)) ⟶ (∀ x, F(x) ⟶ B(x)) ⟶ ∀ x,
U(x) ∧ F(x) ⟶ L(x) ∧ B(x)) ∧ (∃ U F L B : Prop, (U ⟶ L) ∧ (F ⟶ B) ∧ U ∧ ¬ F ∧ L
∧ ¬ B)
~~~

**回译**　若欲居民上者应在言辞上谦下，欲居民前者应把自身放在民后，则兼有两种意向者兼有两项要求。也有满足两条规则的赋值，只有上民的意向和言下的要求。

**范围与前提**　把「必」读作相应的要求。反模型检验只有上民之欲时，单凭两句还不能把后身也列为同一要求。

[Lean 4 · speechAndConduct](../../corpus/chapters/Daodejing.lean#L569-L574)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem speechAndConduct :
    (∀ (X : Type) (U F L B : X → Prop), (∀ x, U x → L x) → (∀ x, F x → B x) → ∀ x, U x
    ∧ F x → L x ∧ B x) ∧ (∃ U F L B : Prop, (U → L) ∧ (F → B) ∧ U ∧ ¬ F ∧ L ∧ ¬ B) := by
  constructor
  · exact fun _ _ _ _ _ low back x h => ⟨low x h.1, back x h.2⟩
  · exact ⟨True, False, True, False, id, id, trivial, id, trivial, id⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-067

**能勇与取勇**

《道德經》 · [王弼本 · 第六十七章](<https://zh.wikisource.org/w/index.php?oldid=14096719#六十七章>)

> 慈故能勇

「能勇」写慈所开启的能力。下文「舍慈且勇」中，王弼释「且」为取。把取勇而行与能勇分开，就能核对保全性命这一条件的作用。

**形式逻辑**　条件辨析

C 持慈 · V 能勇 · A 取勇而行 · D 取死

~~~text
∀ C V A D : Prop, (C ⟶ V) ⟶ (¬ C ∧ A ⟶ D) ⟶ A ∧ ¬ D ⟶ C ∧ V
~~~

**回译**　若慈足以使人能勇，且不持慈而取勇即取死，那么已取勇而未取死者必持慈，也能勇。

**范围与前提**　把舍慈读为未持慈，把后文并列的三组舍取分读为各足以致死。若须三组齐备才致死，本条缺少另外两组条件。

[Lean 4 · compassionAndCourage](../../corpus/chapters/Daodejing.lean#L577-L581)　Classical.choice, Quot.sound, propext

<details>
<summary>查看完整证明</summary>

~~~lean
theorem compassionAndCourage :
    ∀ C V A D : Prop, (C → V) → (¬ C ∧ A → D) → A ∧ ¬ D → C ∧ V := by
  intro C V A D courage peril h
  have hc : C := Classical.byContradiction (fun nc => h.2 (peril ⟨nc, h.1⟩))
  exact ⟨hc, courage hc⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-068

**为谁处下，得谁之力**

《道德經》 · [王弼本 · 第六十八章](<https://zh.wikisource.org/w/index.php?oldid=14096719#六十八章>)

> 善用人者為之下

「之」指向受任用者。王弼以用人而不为之下便不得其力来解释。固定同一任用关系，才可从已经得力回推有无处下。

**形式逻辑**　注文的必要条件

X 人 · U 任用 · L 居于所用者之下 · P 得所用者之力

~~~text
∀ (X : 𝒰) (U L P : X ⟶ X ⟶ Prop), (∀ a b, U(a,b) ⟶ ¬ L(a,b) ⟶ ¬ P(a,b)) ⟶ ∀ a b,
U(a,b) ∧ P(a,b) ⟶ L(a,b)
~~~

**回译**　若任用某人却不处其下便得不到他的力量，则任用某人而已得其力者必已处在这名受任者之下。

**范围与前提**　暂将注文中的「用人」按逐对关系读。由否定的必要条件回到肯定判断使用经典逻辑。未由处下直接担保得力。

[Lean 4 · usingOthersStrength](../../corpus/chapters/Daodejing.lean#L584-L588)　Classical.choice, Quot.sound, propext

<details>
<summary>查看完整证明</summary>

~~~lean
theorem usingOthersStrength :
    ∀ (X : Type) (U L P : X → X → Prop), (∀ a b, U a b → ¬ L a b → ¬ P a b) → ∀ a b, U
    a b ∧ P a b → L a b := by
  intro X U L P refuse a b h
  exact Classical.byContradiction (fun hn => refuse a b h.1 hn h.2)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-069

**「几丧」的时态**

《道德經》 · [王弼本 · 第六十九章](<https://zh.wikisource.org/w/index.php?oldid=14096719#六十九章>)

> 輕敵幾喪吾寶。

王弼将「宝」指回第六十七章三宝。「几」保留了接近失去的程度。将眼下还持有、而下一步有失去的危险写在同一模型里。

**形式逻辑**　反模型

𝔹 代两个局面 · L 轻敌 · R 下一步可能转入 · F 已丧宝 · false 当前局面

~~~text
∃ (L : 𝔹 ⟶ Prop) (R : 𝔹 ⟶ 𝔹 ⟶ Prop) (F : 𝔹 ⟶ Prop), (∀ x, L(x) ⟶ ∃ y, R(x,y) ∧
F(y)) ∧ L(false) ∧ ¬ F(false)
~~~

**回译**　存在两个局面的模型，凡轻敌之局都可能转入丧宝之局，当前局面已经轻敌却尚未丧宝。

**范围与前提**　以一步可达的丧失示意「几」，只检验接近丧失与已丧失的差别。未量化风险高低。

[Lean 4 · nearlyLosingTheTreasures](../../corpus/chapters/Daodejing.lean#L591-L597)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem nearlyLosingTheTreasures :
    ∃ (L : Bool → Prop) (R : Bool → Bool → Prop) (F : Bool → Prop), (∀ x, L x → ∃ y, R
    x y ∧ F y) ∧ L false ∧ ¬ F false := by
  refine ⟨fun x => x = false, fun x y => x ≠ y, fun y => y = true, ?_, rfl, Bool.false_ne_true⟩
  intro x hx
  subst x
  exact ⟨true, Bool.false_ne_true, rfl⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-070

**易知易行之言与受阻的人**

《道德經》 · [王弼本 · 第七十章](<https://zh.wikisource.org/w/index.php?oldid=14096719#七十章>)

> 吾言甚易知，甚易行。天下莫能知，莫能行。

王弼分别用躁欲、荣利解释不能知和不能行。「天下莫能」所量及的听者可以全数保留。再把这些听者放到去蔽的情境中，考察能力是否仍受阻。

**形式逻辑**　语境模型

X 听者 · 𝔹 代表当下与去蔽两种情境，false 为当下 · O 为躁欲荣利所蔽 · K 能知其言 · A 能行其言

~~~text
∀ X : 𝒰, ∃ O K A : 𝔹 ⟶ X ⟶ Prop, (∀ x, O(false,x) ∧ ¬ K(false,x) ∧ ¬ A(false,x))
∧ (∀ x, ¬ O(true,x) ∧ K(true,x) ∧ A(true,x))
~~~

**回译**　对任何一群听者，都能构造两种情境，当下人人受蔽，既无人能知也无人能行，去蔽后同一群人都能知也能行。

**范围与前提**　以去蔽时能知能行表示言本易知易行，是对「易」的条件化解释。两种遮蔽在模型中合记。去蔽是设想的情境。

[Lean 4 · easeAndObstruction](../../corpus/chapters/Daodejing.lean#L600-L606)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem easeAndObstruction :
    ∀ X : Type, ∃ O K A : Bool → X → Prop, (∀ x, O false x ∧ ¬ K false x ∧ ¬ A false x)
    ∧ (∀ x, ¬ O true x ∧ K true x ∧ A true x) := by
  intro X
  refine ⟨fun t _ => t = false, fun t _ => t = true, fun t _ => t = true, ?_, ?_⟩
  · exact fun _ => ⟨rfl, Bool.false_ne_true, Bool.false_ne_true⟩
  · exact fun _ => ⟨fun h => Bool.false_ne_true h.symm, rfl, rfl⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-071

**不知与自以为知**

《道德經》 · [王弼本 · 第七十一章](<https://zh.wikisource.org/w/index.php?oldid=14096719#七十一章>)

> 知不知上，不知知病。

将第二个「知」读作自以为知，病在无知而自许有知。第一句的「知」则以自己的不知为对象。后文的「病病」提示还须把自觉与病本身分清。

**形式逻辑**　认知层次

X 所论之事 · K 对该事有知 · C 自认有知 · R 自知在该事上不知 · B 在该事上犯「不知知」之病

~~~text
∀ (X : 𝒰) (K C R B : X ⟶ Prop), (∀ x, B(x) ↔ ¬ K(x) ∧ C(x)) ⟶ (∀ x, R(x) ⟶ ¬
K(x) ∧ ¬ C(x)) ⟶ ∀ x, R(x) ⟶ ¬ K(x) ∧ ¬ B(x)
~~~

**回译**　若这一病恰在无知而自认知，自知不知又意味着确实无知且不自认知，则就每件自知不知之事，当事人既无知又未犯此病。

**范围与前提**　专取自以为知这一病，把 B 规定为不知却自认知。另补自知不知者确有所不知，且不会同时自认知。这里没有把王弼所说知不足任的读法并入。

[Lean 4 · recognitionOfIgnorance](../../corpus/chapters/Daodejing.lean#L609-L614)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem recognitionOfIgnorance :
    ∀ (X : Type) (K C R B : X → Prop), (∀ x, B x ↔ ¬ K x ∧ C x) → (∀ x, R x → ¬ K x ∧ ¬
    C x) → ∀ x, R x → ¬ K x ∧ ¬ B x := by
  intro X K C R B illness honest x hr
  obtain ⟨hk, hc⟩ := honest x hr
  exact ⟨hk, fun hb => hc ((illness x).mp hb).2⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-072

**自爱与自贵的界线**

《道德經》 · [王弼本 · 第七十二章](<https://zh.wikisource.org/w/index.php?oldid=14096719#七十二章>)

> 聖人自知不自見，自愛不自貴

王弼释「不自见」为不把己知显耀于人。四个动作同属圣人，既能分别考察自知与自见、自爱与自贵，又能用同一见证反驳两种必然联系。

**形式逻辑**　例证反驳

X 人 · K 自知 · D 显示己知 · L 自爱 · V 自贵 · s 所说的圣人

~~~text
∀ (X : 𝒰) (K D L V : X ⟶ Prop) (s : X), K(s) ∧ ¬ D(s) ⟶ L(s) ∧ ¬ V(s) ⟶ ¬ (∀ x,
K(x) ⟶ D(x)) ∧ ¬ (∀ x, L(x) ⟶ V(x))
~~~

**回译**　若圣人自知而不自见、自爱而不自贵，则「凡自知必自见」和「凡自爱必自贵」两条通则都被这一例推翻。

**范围与前提**　按章中理想人物的特征作条件推理，复用第四十五章的例证法。

调用　[DDJ-045 · 若缺而用不弊](#ddj-045)

[Lean 4 · careWithoutSelfExaltation](../../corpus/chapters/Daodejing.lean#L617-L622)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem careWithoutSelfExaltation :
    ∀ (X : Type) (K D L V : X → Prop) (s : X), K s ∧ ¬ D s → L s ∧ ¬ V s → ¬ (∀ x, K x
    → D x) ∧ ¬ (∀ x, L x → V x) := by
  intro X K D L V s h j
  exact ⟨apparentLackDoesNotDisable X K D s h.1 h.2,
         apparentLackDoesNotDisable X L V s j.1 j.2⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-073

**勇所施的两种方向**

《道德經》 · [王弼本 · 第七十三章](<https://zh.wikisource.org/w/index.php?oldid=14096719#七十三章>)

> 勇於敢則殺，勇於不敢則活。

王弼说两者俱勇而所施有异。若只记「勇」，就失去了分别说杀和活的条件。对同一次行动检验两种结果，能看出「敢」在区分中的作用。

**形式逻辑**　区分条件

X 行动场合 · C 出于勇 · A 敢于冒进 · D 遭杀 · L 得活

~~~text
∀ (X : 𝒰) (C A D L : X ⟶ Prop), (∀ x, C(x) ∧ A(x) ⟶ D(x)) ⟶ (∀ x, C(x) ∧ ¬ A(x)
⟶ L(x)) ⟶ (∀ x, D(x) ⟶ ¬ L(x)) ⟶ ∀ x, C(x) ⟶ (A(x) ↔ D(x)) ∧ (¬ A(x) ↔ L(x))
~~~

**回译**　若勇于敢则遭杀、勇于不敢则活，且杀活不能同在，则在每个勇的场合，敢与遭杀互为条件，不敢与得活互为条件。

**范围与前提**　把「不敢」按同一场合的否定处理。另设这一场合遭杀与得活互斥。回推活者不敢与杀者敢限于已有勇的场合。

[Lean 4 · twoDirectionsOfCourage](../../corpus/chapters/Daodejing.lean#L625-L633)　Classical.choice, Quot.sound, propext

<details>
<summary>查看完整证明</summary>

~~~lean
theorem twoDirectionsOfCourage :
    ∀ (X : Type) (C A D L : X → Prop), (∀ x, C x ∧ A x → D x) → (∀ x, C x ∧ ¬ A x → L
    x) → (∀ x, D x → ¬ L x) → ∀ x, C x → (A x ↔ D x) ∧ (¬ A x ↔ L x) := by
  intro X C A D L dare refrain separate x hc
  constructor
  · exact ⟨fun ha => dare x ⟨hc, ha⟩, fun hd =>
      Classical.byContradiction fun ha => separate x hd (refrain x ⟨hc, ha⟩)⟩
  · exact ⟨fun ha => refrain x ⟨hc, ha⟩,
      fun hl ha => separate x (dare x ⟨hc, ha⟩) hl⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-074

**以死相惧的前提**

《道德經》 · [王弼本 · 第七十四章](<https://zh.wikisource.org/w/index.php?oldid=14096719#七十四章>)

> 民不畏死，奈何以死懼之？

「以死惧之」的「之」仍指不畏死的百姓。把反问中的理由写作必要条件，便可沿第五十章的证明检查威吓在同一群体中的限度。

**形式逻辑**　反问的重构

X 此处所说的百姓 · F 畏死 · D 能以死使其恐惧

~~~text
∀ (X : 𝒰) (F D : X ⟶ Prop), (∀ x, D(x) ⟶ F(x)) ⟶ ¬ (∃ x, F(x)) ⟶ ¬ (∃ x, D(x))
~~~

**回译**　若能以死吓住某人先要此人畏死，而群体中无人畏死，则群体中没有人能被这种手段吓住。

**范围与前提**　「民不畏死」按该群体无人畏死读。将畏死看作此种威吓奏效的先决条件。如果只说有些人不怕死，结论也只能限于那些人。

调用　[DDJ-050 · 无死地与无所容刃](#ddj-050)

[Lean 4 · deathAsDeterrent](../../corpus/chapters/Daodejing.lean#L636-L639)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem deathAsDeterrent :
    ∀ (X : Type) (F D : X → Prop), (∀ x, D x → F x) → ¬ (∃ x, F x) → ¬ (∃ x, D x) := by
  intro X F D necessary none
  exact noFootholdForHarm X F D necessary none
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-075

**上食税多与民饥**

《道德經》 · [王弼本 · 第七十五章](<https://zh.wikisource.org/w/index.php?oldid=14096719#七十五章>)

> 民之饑，以其上食稅之多，是以饑。

经文将民饥追溯到在上者食税过多。为检验这项解释所支持的治理推论，将食税过多列为一项足以致饥的因素，再比较它消失后是否必然免饥。

**形式逻辑**　因果条件检验

𝔹 代两个可比时局 · T 在上者食税多 · H 民饥 · O 另一项致饥条件

~~~text
∃ T H O : 𝔹 ⟶ Prop, (∀ x, H(x) ↔ T(x) ∨ O(x)) ∧ (∃ x, T(x) ∧ ¬ O(x) ∧ H(x)) ∧ ∃
y, ¬ T(y) ∧ O(y) ∧ H(y)
~~~

**回译**　可令民饥恰在食税过多或另一因素至少有一项出现时发生。其中一局只具食税过多这一项而民饥，另一局无此项却具另一因素，民仍饥。

**范围与前提**　另一项致饥因素专为反模型引入，未归于经文。模型只检验充分条件的逻辑后果，没有估计减税的实际效果。

[Lean 4 · removingOneCause](../../corpus/chapters/Daodejing.lean#L642-L647)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem removingOneCause :
    ∃ T H O : Bool → Prop, (∀ x, H x ↔ T x ∨ O x) ∧ (∃ x, T x ∧ ¬ O x ∧ H x) ∧ ∃ y, ¬ T
    y ∧ O y ∧ H y := by
  refine ⟨fun x => x = false, fun x => x = false ∨ x = true, fun x => x = true,
    fun _ => Iff.rfl, ⟨false, rfl, Bool.false_ne_true, Or.inl rfl⟩, true, ?_, rfl, Or.inr rfl⟩
  exact fun h => Bool.false_ne_true h.symm
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-076

**同一人的生时与死时**

《道德經》 · [王弼本 · 第七十六章](<https://zh.wikisource.org/w/index.php?oldid=14096719#七十六章>)

> 人之生也柔弱，其死也堅強。

「其」延续同一人的指称，生、死改变了判断所依的时间。加上时点后，同一身体可先柔后硬。若抹去时点，便可能错把它写成不能并存的两种恒常属性。

**形式逻辑**　时点与分类

X 人 · T 时点 · S 身体柔弱 · H 身体僵硬 · p 此人 · a b 生时与死时

~~~text
∀ (X T : 𝒰) (S H : X ⟶ T ⟶ Prop) (p : X) (a b : T), S(p,a) ⟶ H(p,b) ⟶ (∀ t,
S(p,t) ⟶ ¬ H(p,t)) ⟶ a ≠ b ∧ ¬ (∀ t u, S(p,t) ↔ S(p,u))
~~~

**回译**　若此人于生时柔弱、于死时僵硬，且同一时点不能兼有二者，则所取两时有别，此人的柔弱状况也不可能在各时点都相同。

**范围与前提**　假定同一身体同一时点在所说意义下柔与僵硬互斥。这里只考察人的一例，后文对兵与木的类推另须根据。

[Lean 4 · oneBodyAcrossLifeAndDeath](../../corpus/chapters/Daodejing.lean#L650-L658)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem oneBodyAcrossLifeAndDeath :
    ∀ (X T : Type) (S H : X → T → Prop) (p : X) (a b : T), S p a → H p b → (∀ t, S p t
    → ¬ H p t) → a ≠ b ∧ ¬ (∀ t u, S p t ↔ S p u) := by
  intro X T S H p a b soft hard separate
  constructor
  · intro eq
    subst b
    exact separate a soft hard
  · exact fun same => separate b ((same a b).mp soft) hard
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-077

**损有余与补不足怎样改变差距**

《道德經》 · [王弼本 · 第七十七章](<https://zh.wikisource.org/w/index.php?oldid=14096719#七十七章>)

> 天之道，損有餘而補不足。

「张弓」先说高低两端调节的方向，再说有余和不足。以同一水平衡量两端，并从多的一端移一部分给少的一端，可以算出差距如何改变。

**形式逻辑**　数量模型

h l 两方的量 · m 参照水平 · d 从有余方移给不足方的量，均以自然数表示

~~~text
∀ h l m d : ℕ, 0 < d ⟶ l + d ≤ m ⟶ m + d ≤ h ⟶ (h - d - (l + d)) + 2 * d = h - l
∧ h - d - (l + d) < h - l
~~~

**回译**　若移出的量为正，少的一端受补后不高于参照水平，多的一端移出后不低于它，则新差距加上两倍转移量等于旧差距，且新差距严格缩小。

**范围与前提**　等量转移、正转移量、双方都不越过参照水平由解释者加入。原句只给出损补方向。自然数减法在零截断。

[Lean 4 · reduceExcessFillLack](../../corpus/chapters/Daodejing.lean#L661-L665)　Classical.choice, Quot.sound, propext

<details>
<summary>查看完整证明</summary>

~~~lean
theorem reduceExcessFillLack :
    ∀ h l m d : Nat, 0 < d → l + d ≤ m → m + d ≤ h → (h - d - (l + d)) + 2 * d = h - l
    ∧ h - d - (l + d) < h - l := by
  intro h l m d positive lower upper
  omega
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-078

**水在柔弱与攻坚中的位置**

《道德經》 · [王弼本 · 第七十八章](<https://zh.wikisource.org/w/index.php?oldid=14096719#七十八章>)

> 天下莫柔弱於水，而攻堅強者，莫之能勝

「莫柔弱于水」与「莫之能胜」各给出一个比较上界。若还取一件确比水刚硬的东西，就能检验柔弱程度是否足以排定攻坚能力。

**形式逻辑**　比较关系

X 比较对象 · S 比另一物柔弱 · B 比另一物更能攻坚 · w 水

~~~text
∀ (X : 𝒰) (S B : X ⟶ X ⟶ Prop) (w : X), (∀ x, ¬ S(x,w)) ⟶ (∀ x, ¬ B(x,w)) ⟶ (∃
y, S(w,y)) ⟶ (∃ y, S(w,y) ∧ ¬ S(y,w) ∧ ¬ B(y,w)) ∧ ¬ (∀ a b, S(a,b) ⟶ B(b,a))
~~~

**回译**　若没有东西比水更柔弱，也没有东西比水更能攻坚，且至少有一物不及水柔弱，那么至少有一样东西严格不及水柔弱，攻坚也未胜过水，故较柔者攻坚必逊的通则不成立。

**范围与前提**　把第二个「莫」限于攻坚之效，另取水确比它柔弱的比较对象。容许并列，无法由无人胜水推出水严格胜过所有对象。

[Lean 4 · waterAndBreakingHardness](../../corpus/chapters/Daodejing.lean#L668-L673)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem waterAndBreakingHardness :
    ∀ (X : Type) (S B : X → X → Prop) (w : X), (∀ x, ¬ S x w) → (∀ x, ¬ B x w) → (∃ y,
    S w y) → (∃ y, S w y ∧ ¬ S y w ∧ ¬ B y w) ∧ ¬ (∀ a b, S a b → B b a) := by
  intro X S B w soft strong witness
  obtain ⟨y, hy⟩ := witness
  exact ⟨⟨y, hy, soft y, strong y⟩, fun h => strong y (h w y hy)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-079

**和解之后的余怨**

《道德經》 · [王弼本 · 第七十九章](<https://zh.wikisource.org/w/index.php?oldid=14096719#七十九章>)

> 和大怨，必有餘怨，安可以為善？

王弼把余怨联系于已经造成而难以复原的伤害。从余怨的存留走向「安可以为善」的评价，还要说明什么足以妨碍称善。

**形式逻辑**　反问的评价前提

X 事件 · Y 当事者 · H 已和解大怨 · R 当事者在该事上仍有余怨 · G 这次处理可称善

~~~text
∀ (X Y : 𝒰) (H : X ⟶ Prop) (R : X ⟶ Y ⟶ Prop) (G : X ⟶ Prop), (∀ x, H(x) ⟶ ∃ y,
R(x,y)) ⟶ (∀ x, G(x) ⟶ ∀ y, ¬ R(x,y)) ⟶ ∀ x, H(x) ⟶ ¬ G(x)
~~~

**回译**　若每一已和解的大怨仍有当事者心怀余怨，而堪称善的处理不能让任何人有余怨，则这类和解均不能依此标准称善。

**范围与前提**　以一次处理若堪称善便不应留下任何余怨为评价标准。这是反问所暗含的一种强读。若只要求减怨，结论便还缺依据。

[Lean 4 · whatSurvivesSettlement](../../corpus/chapters/Daodejing.lean#L676-L681)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem whatSurvivesSettlement :
    ∀ (X Y : Type) (H : X → Prop) (R : X → Y → Prop) (G : X → Prop), (∀ x, H x → ∃ y, R
    x y) → (∀ x, G x → ∀ y, ¬ R x y) → ∀ x, H x → ¬ G x := by
  intro X Y H R G residue good x hx hg
  obtain ⟨y, hy⟩ := residue x hx
  exact good x hg y hy
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-080

**舟舆之有与乘用之无**

《道德經》 · [王弼本 · 第八十章](<https://zh.wikisource.org/w/index.php?oldid=14096719#八十章>)

> 雖有舟輿，無所乘之

「使」字展开一幅所期的生活图景。「虽有」保留舟舆，「无所乘之」又取消出行所需的使用。取其中一件用具，便能检验备有与使用的关系。

**形式逻辑**　设想中的见证

X 小国中的交通用具 · H 备有 · U 实际乘用

~~~text
∀ (X : 𝒰) (H U : X ⟶ Prop), (∃ x, H(x)) ⟶ ¬ (∃ x, H(x) ∧ U(x)) ⟶ ¬ (∀ x, H(x) ⟶
U(x))
~~~

**回译**　若备有至少一件舟舆，却没有一件备有的舟舆被乘用，就不能说凡备有的舟舆都实际被乘用。

**范围与前提**　在这幅设想内部按有舟舆且无一件备有的舟舆被乘用来读。第四十五章的例证法在此用于设想，不主张已有该国的史实。

调用　[DDJ-045 · 若缺而用不弊](#ddj-045)

[Lean 4 · boatsWithoutTravel](../../corpus/chapters/Daodejing.lean#L684-L688)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem boatsWithoutTravel :
    ∀ (X : Type) (H U : X → Prop), (∃ x, H x) → ¬ (∃ x, H x ∧ U x) → ¬ (∀ x, H x → U x) := by
  intro X H U stock none
  obtain ⟨x, hx⟩ := stock
  exact apparentLackDoesNotDisable X H U x hx (fun used => none ⟨x, hx, used⟩)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-081

**信言、善者与知者的三组复句**

《道德經》 · [王弼本 · 第八十一章](<https://zh.wikisource.org/w/index.php?oldid=14096719#八十一章>)

> 信言不美，美言不信。善者不辯，辯者不善。

「知者不博，博者不知」承接前面两组句式。第一组所论为言，后两组所论为人。第五十六章对知与言的排斥关系给出的证明可以分别用到这些句子上。

**形式逻辑**　平行句的推论

X 言辞 · Y 人 · T 信实 · B 华美 · G 善 · D 辩 · K 知 · E 博

~~~text
∀ (X Y : 𝒰) (T B : X ⟶ Prop) (G D K E : Y ⟶ Prop), (∀ x, T(x) ⟶ ¬ B(x)) ⟶ (∀ y,
G(y) ⟶ ¬ D(y)) ⟶ (∀ y, K(y) ⟶ ¬ E(y)) ⟶ (∀ x, B(x) ⟶ ¬ T(x)) ∧ (∀ y, D(y) ⟶ ¬
G(y)) ∧ (∀ y, E(y) ⟶ ¬ K(y))
~~~

**回译**　若凡信言皆不美、善者皆不辩、知者皆不博，则凡美言皆不信、辩者皆不善、博者皆不知。

**范围与前提**　「美」取辞采华美之义。每组内固定两个谓词的词义和量域。只要每组第一句成立，第二句便可由同一对象不能兼具两项性质推出。

调用　[DDJ-056 · 知者与言者的范围](#ddj-056)

[Lean 4 · threeExclusions](../../corpus/chapters/Daodejing.lean#L691-L698)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem threeExclusions :
    ∀ (X Y : Type) (T B : X → Prop) (G D K E : Y → Prop), (∀ x, T x → ¬ B x) → (∀ y, G
    y → ¬ D y) → (∀ y, K y → ¬ E y) → (∀ x, B x → ¬ T x) ∧ (∀ y, D y → ¬ G y) ∧ (∀ y, E
    y → ¬ K y) := by
  intro X Y T B G D K E plain good knowing
  exact ⟨(knowingAndSpeaking.1 X T B).mp plain,
         (knowingAndSpeaking.1 Y G D).mp good,
         (knowingAndSpeaking.1 Y K E).mp knowing⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)
