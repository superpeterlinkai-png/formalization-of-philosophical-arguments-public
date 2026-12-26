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

《道德經》 · [王弼本 · 第一章](<https://zh.wikisource.org/w/index.php?oldid=14096719#一章>) · [文求堂本章题 · 原页 1 · PDF 6](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=6>)

> 道可道，非常道

王弼把「可道」「可名」并在一起，说这样便「指事造形」。在注里，能指定何事、定出何形，是这一种道说的限度。下文说无名为始、有名为母，王弼分别就万物未形和有形以后如何成长来讲。式中先取开头一句。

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

《道德經》 · [王弼本 · 第二章](<https://zh.wikisource.org/w/index.php?oldid=14096719#二章>) · [文求堂本章题 · 原页 2 · PDF 7](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=7>)

> 長短相較

经文在有无、难易之后列「長短相較」。王弼合看这六项，说它们「不可得偏舉」。这里取其中一次比较，甲显为长时，相形见短的是同这次比较有关的乙。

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

《道德經》 · [王弼本 · 第三章](<https://zh.wikisource.org/w/index.php?oldid=14096719#三章>) · [文求堂本章题 · 原页 4 · PDF 9](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=9>)

> 不尚賢，使民不爭；不貴難得之貨，使民不為盜

王弼先释「賢」为能，说「唯能是任」。有能力便据此任用。另加上逾越职任的荣誉，才引人互相较量。难得之货的贵价超过所用，又引人竞逐。两句所说的争与盗，在注里各有具体诱因。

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

《道德經》 · [王弼本 · 第四章](<https://zh.wikisource.org/w/index.php?oldid=14096719#四章>) · [文求堂本章题 · 原页 5 · PDF 10](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=10>)

> 吾不知誰之子，象帝之先。

章中连用「似萬物之宗」「似或存」，末了又说「象帝之先」。王弼把帝释为天帝，先就地能载、天能覆讲各自所及的限度。这里单取「吾不知誰之子」，把不知所出者是谁，同每一设想中有无确定来源分别写出。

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

《道德經》 · [王弼本 · 第五章](<https://zh.wikisource.org/w/index.php?oldid=14096719#五章>) · [文求堂本章题 · 原页 6 · PDF 11](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=11>)

> 虛而不屈，動而愈出。

「天地之間，其猶橐籥乎」承接「天地不仁」。注先说地无意为兽生草，而兽有草可食。再说橐与籥中空，鼓动时能不断出气。用它比天地时，王弼看重任自然时物各适其用。数出气量是就「動而愈出」另作的一种读法。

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

《道德經》 · [王弼本 · 第六章](<https://zh.wikisource.org/w/index.php?oldid=14096719#六章>) · [文求堂本章题 · 原页 7 · PDF 12](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=12>)

> 谷神不死，是謂玄牝。玄牝之門，是謂天地根。

王弼说谷靠它而成，却见不到它的形。经文先将谷神称作玄牝，次句从玄牝转到玄牝之门。王弼把门释为玄牝「所由」。按这两步读，第二次「是謂」所称说的还经过一个门字。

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

《道德經》 · [王弼本 · 第七章](<https://zh.wikisource.org/w/index.php?oldid=14096719#七章>) · [文求堂本章题 · 原页 8 · PDF 13](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=13>)

> 聖人後其身而身先；外其身而身存。非以其無私邪，故能成其私。

天地不自生，王弼以不与物争、物归之解释。再看圣人，他把「無私」说成「無為於身」，以身先、身存合释能成其私。前一个私字说起初有没有为自身着想，后一个私字说身已得到哪些成全。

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

《道德經》 · [王弼本 · 第八章](<https://zh.wikisource.org/w/index.php?oldid=14096719#八章>) · [文求堂本章题 · 原页 9 · PDF 14](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=14>)

> 水善利萬物而不爭，處眾人之所惡

王弼把众人所恶说成卑下。水能处下，注到「幾於道」却又说「道無水有」。经文用「幾」，注在水有所利、不争、处下之外，仍给水和道留下这层分别。末句再从不争说到无尤。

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

《道德經》 · [王弼本 · 第九章](<https://zh.wikisource.org/w/index.php?oldid=14096719#九章>) · [文求堂本章题 · 原页 9 · PDF 14](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=14>)

> 金玉滿堂，莫之能守

「莫」指无人能守住。前面说把器物磨得太锐就难以长保，后面说富贵而骄会自遗其咎。王弼在前后两处说到「不可長保」。把中间这句的守也读成长保，才有了这里的时间要求。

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

《道德經》 · [王弼本 · 第十章](<https://zh.wikisource.org/w/index.php?oldid=14096719#十章>) · [文求堂本章题 · 原页 10 · PDF 15](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=15>)

> 生而不有，為而不恃，長而不宰，是謂玄德。

开头从抱一、致柔问到治民，六个「能」字都用在问句里。末段才是生、畜和玄德。王弼说「不塞其原」「不禁其性」，物就能自生、自济、自长足。依此读长而不宰，养育者的作为限在让所养者能长成。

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

《道德經》 · [王弼本 · 第十一章](<https://zh.wikisource.org/w/index.php?oldid=14096719#十一章>) · [文求堂本章题 · 原页 13 · PDF 18](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=18>)

> 埏埴以為器，當其無，有器之用。

王弼在车毂下说「以其無能受物之故」，到章末合说木、埴、壁。把车毂的「受物」用到陶器上，若以盛物为用，即使陶壁保留，把器腹填实也会使它失去这种用途。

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

《道德經》 · [王弼本 · 第十二章](<https://zh.wikisource.org/w/index.php?oldid=14096719#十二章>) · [文求堂本章题 · 原页 13 · PDF 18](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=18>)

> 是以聖人為腹不為目，故去彼取此。

经文从五色令人目盲写到畋猎和难得之货。末了的腹与目，王弼分别说成「以物養己」与「以物役己」。这就让结语的取舍同时适用于眼以外的几种活动。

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

《道德經》 · [王弼本 · 第十三章](<https://zh.wikisource.org/w/index.php?oldid=14096719#十三章>) · [文求堂本章题 · 原页 14 · PDF 19](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=19>)

> 寵為下，得之若驚，失之若驚，是謂寵辱若驚。

经文问「何謂寵辱若驚？」接着以得宠和失宠回答。得之、失之的宾语相同，若惊也能在两次出现。下文另有大患与身的一问，章末由身转到托付天下。这里略去后问，只就若惊能否指认先前发生了哪一种变化作检验。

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

《道德經》 · [王弼本 · 第十四章](<https://zh.wikisource.org/w/index.php?oldid=14096719#十四章>) · [文求堂本章题 · 原页 15 · PDF 20](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=20>)

> 視之不見名曰夷，聽之不聞名曰希，搏之不得名曰微。

王弼把夷、希、微说成依我的耳、目、身体所不能知来取的名。经文连用三次「之」，后面合称「此三者」，说「混而為一」。从合说处回读，下面取三种活动所向相同这一读法。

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

《道德經》 · [王弼本 · 第十五章](<https://zh.wikisource.org/w/index.php?oldid=14096719#十五章>) · [文求堂本章题 · 原页 17 · PDF 22](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=22>)

> 孰能濁以靜之徐清？

前文说「深不可識」，只能借冬日涉川、冰将释、混若浊等形容可见的样子。到这里，浊又成为可能澄清的起点。王弼释「孰能」为难，释「徐」为详慎。这里另拿时间迟早来检验一种读法，分开起初的浊和后来的清。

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

《道德經》 · [王弼本 · 第十六章](<https://zh.wikisource.org/w/index.php?oldid=14096719#十六章>) · [文求堂本章题 · 原页 18 · PDF 23](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=23>)

> 知常容，容乃公，公乃全，全乃天，天乃道，道乃久，

章首先写万物并作，继写各归其根。王弼以「性命之常」释复命之常，继以「唯此復」说明何以能包通万物。经文从知常到久，王弼逐句说到无所不容、荡然公平、无所不周普、同乎天、体道与不穷极。末句「沒身不殆」另承「久」。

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

《道德經》 · [王弼本 · 第十七章](<https://zh.wikisource.org/w/index.php?oldid=14096719#十七章>) · [文求堂本章题 · 原页 21 · PDF 26](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=26>)

> 功成事遂，百姓皆謂：我自然。

章首「下知有之」，与次一等的亲而誉之相接。末句「我自然」却是功成事遂时百姓自己说的话。王弼在首尾都说居无为之事、行不言之教，末尾又说百姓「不知其所以然」。知道在上者存在，仍可以不知道事情何由成就。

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

《道德經》 · [王弼本 · 第十八章](<https://zh.wikisource.org/w/index.php?oldid=14096719#十八章>) · [文求堂本章题 · 原页 22 · PDF 27](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=27>)

> 六親不和，有孝慈

王弼列出父子、兄弟、夫妇，称为六亲。六亲自和时，孝慈「不知其所在」。在「甚美之名生於大惡」的解释里，失和使孝慈的名称显出来。这样就可以分别考察一项行为何时已有、何时被人特别指认。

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

《道德經》 · [王弼本 · 第十九章](<https://zh.wikisource.org/w/index.php?oldid=14096719#十九章>) · [文求堂本章题 · 原页 23 · PDF 28](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=28>)

> 此三者以為文不足，故令有所屬﹕見素抱樸，少私寡欲。

王弼称圣智为才之善，仁义为人之善，巧利为用之善。直说「絕」，读者还看不出所指。读到「令有所屬」，他才把三句一起系在素朴寡欲上。经文在「絕」字之外还说民利、复孝慈、盗贼无有，各句的效果也各有着落。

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

《道德經》 · [王弼本 · 第二十章](<https://zh.wikisource.org/w/index.php?oldid=14096719#二十章>) · [文求堂本章题 · 原页 24 · PDF 29](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=29>)

> 眾人皆有餘，而我獨若遺。

「眾人熙熙」以后反复出现「我獨」。王弼在说「有餘」处讲众人的志欲盈溢，又以无欲说「我」。由「而我獨」回看前一句，众人的范围便限在说话者以外。「若遺」说的是仿佛有所丢失的样子。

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

《道德經》 · [王弼本 · 第二十一章](<https://zh.wikisource.org/w/index.php?oldid=14096719#二十一章>) · [文求堂本章题 · 原页 27 · PDF 32](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=32>)

> 惚兮恍兮，其中有象；恍兮惚兮，其中有物。

两句倒换「惚」「恍」，都说「其中」。王弼在第二句之后合释两句，以无形始物、不系成物来说明万物何以已经开始和完成，人却不知其所以然。下面单看两次「有」的句法，检验同一语境里是否必须指向同一对象。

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

《道德經》 · [王弼本 · 第二十二章](<https://zh.wikisource.org/w/index.php?oldid=14096719#二十二章>) · [文求堂本章题 · 原页 29 · PDF 34](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=34>)

> 不自見故明，不自是故彰，不自伐故有功，不自矜故長。

先有「曲則全」，再由圣人抱一写到四句不自。这里取第一、第三组，「不自見」所引向的是明，「不自伐」所引向的是有功。两项同时成立时，仍可认出每一项各自的理由。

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

《道德經》 · [王弼本 · 第二十三章](<https://zh.wikisource.org/w/index.php?oldid=14096719#二十三章>) · [文求堂本章题 · 原页 30 · PDF 35](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=35>)

> 天地尚不能久，而況於人乎？

前举飘风、骤雨，继而问其所自。王注以「暴疾」限定这类忽然而起的作用。「而況於人乎」由天地推到人，推论取决于两者在此事上的能力次序。后文还要接着讲从事于道者怎样同于道。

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

《道德經》 · [王弼本 · 第二十四章](<https://zh.wikisource.org/w/index.php?oldid=14096719#二十四章>) · [文求堂本章题 · 原页 32 · PDF 37](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=37>)

> 自見者不明，自是者不彰，自伐者無功，自矜者不長。

第二十二章从不自见、不自伐说到明和有功。本章先举企者不立、跨者不行，再说自见者不明、自伐者无功。以一人同时明且有功为起点，就能逐项排除自见与自伐。要反向推回去，还须用到前章。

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

《道德經》 · [王弼本 · 第二十五章](<https://zh.wikisource.org/w/index.php?oldid=14096719#二十五章>) · [文求堂本章题 · 原页 32 · PDF 37](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=37>)

> 吾不知其名，字之曰道，強為之名曰大。

王弼说「名以定形，字以稱可言」。混成者无形，故不能定出其名。取万物无不由之这一层，仍可字之曰道。「道」这个称呼已经出现，第一章说的「指事造形」能够成立与否还须另看。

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

《道德經》 · [王弼本 · 第二十六章](<https://zh.wikisource.org/w/index.php?oldid=14096719#二十六章>) · [文求堂本章题 · 原页 36 · PDF 41](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=41>)

> 輕則失本，躁則失君。

章首以重为轻根、静为躁君。随后写圣人终日行而不离辎重。王弼以「不行者使行」说明这件事。章末才问万乘之主怎能「以身輕天下」。王弼释「失本」为丧身，释「失君」为失君位。同一个人既有身又居君位，两句给出的损失各有所指。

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

《道德經》 · [王弼本 · 第二十七章](<https://zh.wikisource.org/w/index.php?oldid=14096719#二十七章>) · [文求堂本章题 · 原页 37 · PDF 42](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=42>)

> 是以聖人常善救人，故無棄人

「無棄人」前面有五个「善」，善行、善言、善数、善闭、善结。王弼把五者合在「因物之性」下，继而说圣人不立形名以检物，先说「故曰無棄人也」，又重述第三章的三项措施，借「無欲無惑」再说到无弃人。式中列出不争、不盗、心不乱，把三项足以无弃人另写为解释前提。末尾「資」字注的异文见版本表。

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

《道德經》 · [王弼本 · 第二十八章](<https://zh.wikisource.org/w/index.php?oldid=14096719#二十八章>) · [文求堂本章题 · 原页 39 · PDF 44](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=44>)

> 知其雄，守其雌，為天下谿。為天下谿，常德不離，復歸於嬰兒。

章中三次「知其」、三次「守其」。中间一段由知白守黑经天下式、常德不忒而复归无极。式子只编排前后两段，首段经天下谿、常德不离而归婴儿，末段经天下谷、常德乃足而归朴。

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

《道德經》 · [王弼本 · 第二十九章](<https://zh.wikisource.org/w/index.php?oldid=14096719#二十九章>) · [文求堂本章题 · 原页 40 · PDF 45](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=45>)

> 為者敗之，執者失之。

「將欲取天下而為之」先提出所要取的是天下。王弼分别从物有常性和物有往来说明强造会败、固执会失。后面接连写或行或随、或强或羸，说明物自有其行止。下面同时检验能不能达成与能不能保有。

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

《道德經》 · [王弼本 · 第三十章](<https://zh.wikisource.org/w/index.php?oldid=14096719#三十章>) · [文求堂本章题 · 原页 41 · PDF 46](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=46>)

> 物壯則老，是謂不道，不道早已。

本章写用兵以后荆棘生、大军过后有凶年，再把「果」和借胜取强分开。王弼把末段的「壯」联系到武力暴兴，明引第二十三章的飘风、骤雨。将暴兴归到暴疾一类，便可调用彼章由天地推及人事的论证。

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

《道德經》 · [王弼本 · 第三十一章](<https://zh.wikisource.org/w/index.php?oldid=14096719#三十一章>) · [文求堂本章题 · 原页 43 · PDF 48](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=48>)

> 而美之者，是樂殺人。夫樂殺人者，則不可以得志於天下矣。

上句已有「勝而不美」。随后的「美之」说的是把战胜看作美事，经文把这种态度解释为乐于杀人。末段又从将军所居左右说到以丧礼处战胜。摘句只取从美其胜经乐杀人到不得志于天下的推论。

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

《道德經》 · [王弼本 · 第三十二章](<https://zh.wikisource.org/w/index.php?oldid=14096719#三十二章>) · [文求堂本章题 · 原页 43 · PDF 48](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=48>)

> 始制有名，名亦既有，夫亦將知止，知止所以不殆。

注中「始制」指朴散而始为官长。此时须立名分以定尊卑，越过这一步，却会为锥刀之末相争。王弼说一任名称去号令事物就「失治之母」。依此把「將知止」读成此时当知止，保留人可能未照做的余地。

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

《道德經》 · [王弼本 · 第三十三章](<https://zh.wikisource.org/w/index.php?oldid=14096719#三十三章>) · [文求堂本章题 · 原页 45 · PDF 50](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=50>)

> 知人者智，自知者明。

章首以知人、自知起句，后面紧跟胜人、自胜。王弼也连用智、力两例，明说用之于人「未若」用之于己。这里先把「自」落实为知者与所知者相同，把知人的宾语限于他人，考察两句各给出哪一种评价。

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

《道德經》 · [王弼本 · 第三十四章](<https://zh.wikisource.org/w/index.php?oldid=14096719#三十四章>) · [文求堂本章题 · 原页 46 · PDF 51](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=51>)

> 衣養萬物而不為主，常無欲，可名於小；萬物歸焉而不為主，可名為大。

衣养万物而不为主、常无欲，故可名于小。万物归焉而不为主，故可名为大。王弼说万物各得其所，仿佛道于物无所施，又写万物都归之以生。两个名称都以不为主为条件。至于「常無欲」的所指，注写「天下常無欲之時」，这里把它系于道。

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

《道德經》 · [王弼本 · 第三十五章](<https://zh.wikisource.org/w/index.php?oldid=14096719#三十五章>) · [文求堂本章题 · 原页 47 · PDF 52](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=52>)

> 視之不足見，聽之不足聞，用之不足既。

音乐和食物能留住过客。王弼在注里写「應時感悅人心」，由此讲到道之出言淡然无味，声色不足以悦人。经文随即从视听转到「用之不足既」，三次「之」所承接的仍是同一对象。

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

《道德經》 · [王弼本 · 第三十六章](<https://zh.wikisource.org/w/index.php?oldid=14096719#三十六章>) · [文求堂本章题 · 原页 48 · PDF 53](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=53>)

> 將欲歙之，必固張之

王弼把四句都用来解释除强梁、去暴乱。让求张者张到足够了还求张，众人便要使之收敛。句中先有「欲」，这里把筹划中的收敛落实为实际发生的一次歙，再问依此法行事，较早须有哪一步。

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

《道德經》 · [王弼本 · 第三十七章](<https://zh.wikisource.org/w/index.php?oldid=14096719#三十七章>) · [文求堂本章题 · 原页 49 · PDF 54](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=54>)

> 侯王若能守之，萬物將自化。化而欲作，吾將鎮之以無名之樸。

「侯王若能守之」之后才说万物自化。「吾將鎮之」又多一个条件，须在自化后欲有所作。王弼释「鎮之」特意补「不為主也」。经文接着由无欲、静说到天下自定。式中 K 和 R 保留「侯王」与「吾」所说的两项行动。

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

《道德經》 · [王弼本 · 第三十八章](<https://zh.wikisource.org/w/index.php?oldid=14096719#三十八章>) · [文求堂本章题 · 原页 51 · PDF 56](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=56>)

> 上德不德，是以有德；下德不失德，是以無德。

王弼先以「得」说德，接着写上德之人「不德其德」，以无执说明何以能有德。下文还有「雖有德而無德名」。把自己的德当作执守的东西、有德、享有德名，三件事在注文里并不重合。式中只取前两件。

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

《道德經》 · [王弼本 · 第三十九章](<https://zh.wikisource.org/w/index.php?oldid=14096719#三十九章>) · [文求堂本章题 · 原页 55 · PDF 60](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=60>)

> 天無以清將恐裂

经文开头说天得一以清。王弼说「用一以致清耳，非用清以清也」。一旦已经得清，只守着这个成效，把所以得清的根据舍掉，就到了「將恐裂」的处境。这里保留「恐」所带的可能语气。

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

《道德經》 · [王弼本 · 第四十章](<https://zh.wikisource.org/w/index.php?oldid=14096719#四十章>) · [文求堂本章题 · 原页 57 · PDF 62](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=62>)

> 天下萬物生於有，有生於無。

章首先说反、弱，再说万物的生。王弼从万物以有为生追到「有之所始」，称无为本，因此说「將欲全有，必反於無」。式中保留从物追到有、又从有追到无的两步，检验省去中介会改变哪一步。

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

《道德經》 · [王弼本 · 第四十一章](<https://zh.wikisource.org/w/index.php?oldid=14096719#四十一章>) · [文求堂本章题 · 原页 57 · PDF 62](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=62>)

> 不笑不足以為道。

章首先把闻道后的作为分别给上士、中士、下士。听来勤而行之的是上士，大笑的是下士。摘句紧接大笑而发，故把听者定在下士。再往下「明道若昧，進道若退」诸句，正好说明所得的外观怎样会惹人发笑。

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

《道德經》 · [王弼本 · 第四十二章](<https://zh.wikisource.org/w/index.php?oldid=14096719#四十二章>) · [文求堂本章题 · 原页 61 · PDF 66](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=66>)

> 道生一，一生二，二生三，三生萬物。

「三生萬物」以前，一、二、三依次既为所生，又在下一句居能生的位置。王弼从「已謂之一」说到有言、有一，又说万形而冲气一。这里先读经文的一列「生」，把三个共有的中间项放在每一物的量词之外。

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

《道德經》 · [王弼本 · 第四十三章](<https://zh.wikisource.org/w/index.php?oldid=14096719#四十三章>) · [文求堂本章题 · 原页 62 · PDF 67](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=67>)

> 無有入無間，吾是以知無為之有益。

首句说至柔驰骋于至坚，王弼举气和水。下句说无有入无间，给出没有空隙仍能进入的一例。王弼用「虛無柔弱，無所不通」解释何以能由这里推知无为有益。推及无为这一步，式中另给了依据。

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

《道德經》 · [王弼本 · 第四十四章](<https://zh.wikisource.org/w/index.php?oldid=14096719#四十四章>) · [文求堂本章题 · 原页 63 · PDF 68](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=68>)

> 多藏必厚亡

章首三问把身、名、货和得亡放在一起权衡。说到「多藏」，王弼补上积而不散的情形。求取的人多，攻击的人也多，财货反成了身受其害的由来。经文随即说知足、知止。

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

《道德經》 · [王弼本 · 第四十五章](<https://zh.wikisource.org/w/index.php?oldid=14096719#四十五章>) · [文求堂本章题 · 原页 64 · PDF 69](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=69>)

> 大成若缺，其用不弊。

王弼把「大成」解成「隨物而成，不為一象」。随所遇之物而成，不能指着某一种固定的样子说这便是它全部的成效。看起来若有缺，用起来却并未因此败坏。下句「大盈若沖」再用一次「若」。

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

《道德經》 · [王弼本 · 第四十六章](<https://zh.wikisource.org/w/index.php?oldid=14096719#四十六章>) · [文求堂本章题 · 原页 65 · PDF 70](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=70>)

> 天下有道，卻走馬以糞。天下無道，戎馬生於郊。

王弼先说知足知止、无求于外，因而能把马退下来治田。若贪欲无厌、各求于外，郊外就有戎马生长。两句之后经文又归到不知足与欲得。式中固定同一时局，检验两项马事中若有一项不见，另一项能否成立。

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

《道德經》 · [王弼本 · 第四十七章](<https://zh.wikisource.org/w/index.php?oldid=14096719#四十七章>) · [文求堂本章题 · 原页 65 · PDF 70](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=70>)

> 其出彌遠，其知彌少。

王弼先用「事有宗，而物有主」说明途殊何以同归。到了「彌遠」「彌少」，他说的是未能知此而外求于众者。同一次追求中比较相隔的两处，才有远近和多少相应的方向。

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

《道德經》 · [王弼本 · 第四十八章](<https://zh.wikisource.org/w/index.php?oldid=14096719#四十八章>) · [文求堂本章题 · 原页 66 · PDF 71](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=71>)

> 損之又損，以至於無為。無為而無不為。

王弼以「益其所習」释为学，以「反虛無」释为道。「損之又損」给出反复进行的方向，「以至於無為」又点出所得。把这两个短语连起来时，须说清每次减损的是什么，按什么办法认出已到了无为。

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

《道德經》 · [王弼本 · 第四十九章](<https://zh.wikisource.org/w/index.php?oldid=14096719#四十九章>) · [文求堂本章题 · 原页 68 · PDF 73](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=73>)

> 善者，吾善之；不善者，吾亦善之

圣人「以百姓心為心」之后连用「善之」「信之」。首个善字说对方，第二个善字说我怎样待他。王弼注「各因其用則善不失也」。这里先检验「亦」把两种人都包括进来的作用，末尾「德善」的解释仍须参照注文。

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

《道德經》 · [王弼本 · 第五十章](<https://zh.wikisource.org/w/index.php?oldid=14096719#五十章>) · [文求堂本章题 · 原页 70 · PDF 75](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=75>)

> 兵無所容其刃。夫何故？以其無死地。

章中两问「夫何故」。前一问追到「生生之厚」，后一问承接兕无所投角、虎无所措爪、兵无所容刃。王弼又举深穴和高巢本可避网，而贪甘饵终于受害。式中只按后一问，取兵刃一例考察「無死地」能说明什么。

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

《道德經》 · [王弼本 · 第五十一章](<https://zh.wikisource.org/w/index.php?oldid=14096719#五十一章>) · [文求堂本章题 · 原页 71 · PDF 76](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=76>)

> 道生之，德畜之，物形之，勢成之。

四个「之」都指向所论的同一物。经文先说由谁生、由谁畜、由什么形、由什么成。王弼先补出「物生而後畜，畜而後形，形而後成」，才逐一追问每一步所由。形式化的严格次序从这三处「而後」取得。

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

《道德經》 · [王弼本 · 第五十二章](<https://zh.wikisource.org/w/index.php?oldid=14096719#五十二章>) · [文求堂本章题 · 原页 73 · PDF 78](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=78>)

> 既得其母，以知其子，既知其子，復守其母，沒身不殆。

王弼说「母，本也，子，末也」。由得本知末之后，仍须「復守其母」，故注中另写「不舍本以逐末也」。网页在本章首句下另标一段据楼宇烈补入的文字。这里的本末之释取自所引经句下的注文。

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

《道德經》 · [王弼本 · 第五十三章](<https://zh.wikisource.org/w/index.php?oldid=14096719#五十三章>) · [文求堂本章题 · 原页 74 · PDF 79](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=79>)

> 朝甚除，田甚蕪，倉甚虛

王弼分释「朝」为宫室、「除」为洁好。三个「甚」连写一时所见，往下又写服饰、剑、饮食和财货。注以「設一而眾害生」说宫室与田仓的关系。下面只用同一时局中三事并见，检验从宫室所能推知的范围。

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

《道德經》 · [王弼本 · 第五十四章](<https://zh.wikisource.org/w/index.php?oldid=14096719#五十四章>) · [文求堂本章题 · 原页 75 · PDF 80](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=80>)

> 修之於身，其德乃真；修之於家，其德乃餘

修身而德真，修家而德余。「修之」随后又施于乡、国、天下。王弼说「修之不廢，所施轉大」。接下来的观察也分列身、家、乡、国、天下。这里先在头两层上看，由修身伸展到家，第二个「修之」还担什么作用。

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

《道德經》 · [王弼本 · 第五十五章](<https://zh.wikisource.org/w/index.php?oldid=14096719#五十五章>) · [文求堂本章题 · 原页 77 · PDF 82](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=82>)

> 骨弱筋柔而握固。

经文以赤子比含德之厚者。「骨弱筋柔而握固」一句把柔与握固写在同一身体上。王弼更说「以柔弱之故，故握能周固」。只用前一句的并见，已足以排除柔弱者不能握固的通则。注文把柔弱列为握固的根据，还多说了一层。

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

《道德經》 · [王弼本 · 第五十六章](<https://zh.wikisource.org/w/index.php?oldid=14096719#五十六章>) · [文求堂本章题 · 原页 79 · PDF 84](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=84>)

> 知者不言，言者不知。

王弼在「知者不言」下注「因自然也」，在「言者不知」下注「造事端也」。接着是塞兑、闭门、挫锐、解纷。这里先在相同语境里固定知与言的用法，考察两个「者」互换位置时，同一人兼具二者的可能性。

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

《道德經》 · [王弼本 · 第五十七章](<https://zh.wikisource.org/w/index.php?oldid=14096719#五十七章>) · [文求堂本章题 · 原页 80 · PDF 85](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=85>)

> 天下多忌諱，而民彌貧

「多忌諱」列在「吾何以知其然哉？以此」之后。王弼把忌讳原想使人以贫为耻，与实际「而民彌貧」接在一起，称为「舍本以治末」。对照末段「我無事而民自富」，便能看出用民贫的变化检验施政的理由。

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

《道德經》 · [王弼本 · 第五十八章](<https://zh.wikisource.org/w/index.php?oldid=14096719#五十八章>) · [文求堂本章题 · 原页 82 · PDF 87](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=87>)

> 禍兮福之所倚，福兮禍之所伏。

上文并列政闷闷与民淳淳、政察察与民缺缺。说过祸福相倚伏，经文还问「孰知其極？」说「正復為奇，善復為妖」。此处单读倚、伏两字，把潜在的走向和下一步实际到了哪里分开记录。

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

《道德經》 · [王弼本 · 第五十九章](<https://zh.wikisource.org/w/index.php?oldid=14096719#五十九章>) · [文求堂本章题 · 原页 84 · PDF 89](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=89>)

> 莫知其極，可以有國；有國之母，可以長久

王弼先拿农夫治田说啬，写的是去其所以荒病。由早服、重积德、无不克说到「可以有國」，末段再添一个「母」字。母指国之所以安，注又从重积德讲到先图其根，这才把长久接回前文。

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

《道德經》 · [王弼本 · 第六十章](<https://zh.wikisource.org/w/index.php?oldid=14096719#六十章>) · [文求堂本章题 · 原页 86 · PDF 91](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=91>)

> 非其鬼不神，其神不傷人；非其神不傷人，聖人亦不傷人。

「其鬼不神」之后，经文又说「非其鬼不神」。王弼写人各守其自然，神无所加，因此「不知神之為神」。到「聖人亦不傷人」，注用同一说法写「不知聖人之為聖」。下面依注把人分列为神与圣人都不伤害的对象。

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

《道德經》 · [王弼本 · 第六十一章](<https://zh.wikisource.org/w/index.php?oldid=14096719#六十一章>) · [文求堂本章题 · 原页 87 · PDF 92](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=92>)

> 大國以下小國，則取小國；小國以下大國，則取大國。

开头以江海居大处下、百川归之起兴，这是王弼解释「大國者下流」的办法。他释第一个取为「小國則附之」，第二个取为「大國納之也」。一大一小互相处下时，归附的是小国，接纳的便是大国。末句「大者宜為下」还须读两国各欲何事。

**形式逻辑**　关系重构

X 国 · L 对另一国处下 · A 归附另一国 · R 接纳另一国 · b 大国 · s 小国

~~~text
∀ (X : 𝒰) (L A R : X ⟶ X ⟶ Prop) (b s : X), (L(b,s) ⟶ A(s,b)) ⟶ (L(s,b) ⟶
R(b,s)) ⟶ s ≠ b ⟶ L(b,s) ∧ L(s,b) ⟶ ∃ x, x ≠ b ∧ A(x,b) ∧ R(b,x)
~~~

**回译**　若大国向小国处下便有小国归附大国，小国向大国处下便有大国接纳小国，且两国有别、各向对方处下，则有一国异于大国，它归附大国，大国也接纳它。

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

《道德經》 · [王弼本 · 第六十二章](<https://zh.wikisource.org/w/index.php?oldid=14096719#六十二章>) · [文求堂本章题 · 原页 89 · PDF 94](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=94>)

> 善人之寶，不善人之所保。

章首先称道为万物之奥，王弼以可以得到庇荫为释。到善人则说「寶以為用也」，到不善人则说「保以全也」。中间还有美言、尊行的句子，后文才有「人之不善，何棄之有？」把用与保全分别落实到两种人身上，可以沿用第四十九章的分情况证明。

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

《道德經》 · [王弼本 · 第六十三章](<https://zh.wikisource.org/w/index.php?oldid=14096719#六十三章>) · [文求堂本章题 · 原页 91 · PDF 96](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=96>)

> 圖難於其易，為大於其細

「圖難於其易」是行动的指示，紧接着才以「天下難事必作於易」说明最初的情形。后文又说多易必多难，圣人犹难之。此刻还容易着手，圣人仍以难待之。此处以「其」连起同一件事的两个阶段。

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

《道德經》 · [王弼本 · 第六十四章](<https://zh.wikisource.org/w/index.php?oldid=14096719#六十四章>) · [文求堂本章题 · 原页 92 · PDF 97](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=97>)

> 為者敗之，執者失之。是以聖人無為故無敗，無執故無失。

上文说为于未有、治于未乱，接着举合抱之木、九层之台和千里之行。王弼在「為者敗之」下说本应慎终除微，却以施为治、形名执。后文又有「民之從事，常於幾成而敗之」和「慎終如始」。取慎终这层意思，才能给「無為故無敗」补出不同于前一句的理由。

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

《道德經》 · [王弼本 · 第六十五章](<https://zh.wikisource.org/w/index.php?oldid=14096719#六十五章>) · [文求堂本章题 · 原页 94 · PDF 99](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=99>)

> 以智治國，國之賊

经文开头说「非以明民，將以愚之」。王弼把「明」说成巧诈蔽朴，又写「愚」为无知守真。到「以智治國」，他把民之多智同施政的做法连起来。先用智术动民，再用巧术防伪，民一旦识破便随之规避。式中保留哪一种应对能躲过哪一种防法。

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

《道德經》 · [王弼本 · 第六十六章](<https://zh.wikisource.org/w/index.php?oldid=14096719#六十六章>) · [文求堂本章题 · 原页 95 · PDF 100](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=100>)

> 欲上民，必以言下之。欲先民，必以身後之。

起句用江海善处百谷之下说明能为百谷王。转到民时，上民与先民分别配上言辞谦下与自身居后。下面先按所欲分清两项要求。经文再说圣人已经处上、处前，百姓的感受由此进入下文。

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

《道德經》 · [王弼本 · 第六十七章](<https://zh.wikisource.org/w/index.php?oldid=14096719#六十七章>) · [文求堂本章题 · 原页 95 · PDF 100](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=100>)

> 慈故能勇

慈、俭、不敢为天下先合称三宝。经文先说「慈故能勇」，再写舍慈而取勇，末段回到慈之用于战、守。王弼在「勝」处说相慜而不避难，把相互顾惜同当危能勇接起来。式中区分能勇与已经取勇。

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

《道德經》 · [王弼本 · 第六十八章](<https://zh.wikisource.org/w/index.php?oldid=14096719#六十八章>) · [文求堂本章题 · 原页 97 · PDF 102](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=102>)

> 善用人者為之下

章首先写善为士、善战、善胜敌者的行事，到「善用人者為之下」才写所用的人。王弼说「用人而不為之下，則力不為用也」。前面所用的是谁，后面说的就是谁的力，因而式中保留用人与受任者这一对。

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

《道德經》 · [王弼本 · 第六十九章](<https://zh.wikisource.org/w/index.php?oldid=14096719#六十九章>) · [文求堂本章题 · 原页 98 · PDF 103](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=103>)

> 輕敵幾喪吾寶。

开头引「不敢為主而為客」，下文又有「扔無敵」。王弼说哀慈谦退原无意取强，终至无敌反成大祸，释「寶」为三宝。经文作「輕敵幾喪吾寶」，注作「幾亡吾寶」。这里只取「幾」所含的切近，把眼下尚未失去与随即可能失去放在同一模型里。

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

《道德經》 · [王弼本 · 第七十章](<https://zh.wikisource.org/w/index.php?oldid=14096719#七十章>) · [文求堂本章题 · 原页 99 · PDF 104](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=104>)

> 吾言甚易知，甚易行。天下莫能知，莫能行。

王弼把「甚易知」接回「不出戶」，把「甚易行」接回无为而成。说到莫能知与莫能行，却分别写「惑於躁欲」和「迷於榮利」。所以试把同一批听者放到去掉这些阻碍的情境中，察看对他们所说的「莫能」适用到哪里。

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

《道德經》 · [王弼本 · 第七十一章](<https://zh.wikisource.org/w/index.php?oldid=14096719#七十一章>) · [文求堂本章题 · 原页 100 · PDF 105](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=105>)

> 知不知上，不知知病。

这里把「知不知」读成自知有所不知，把「不知知」读成不知却自以为知。王弼注文写「不知知之不足任則病也」，着眼于能否倚仗知。两种读法给「不知」配的宾语不同。后文说「病病」，还要区别觉察这种病与患有这种病。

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

《道德經》 · [王弼本 · 第七十二章](<https://zh.wikisource.org/w/index.php?oldid=14096719#七十二章>) · [文求堂本章题 · 原页 100 · PDF 105](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=105>)

> 聖人自知不自見，自愛不自貴

王弼注「威力不可任也」，到不自见又说不显示自己所知以光耀行威。自知与自见因而有各自的用法。经文还把自爱与不自贵并列，四项都说在同一位圣人身上。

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

《道德經》 · [王弼本 · 第七十三章](<https://zh.wikisource.org/w/index.php?oldid=14096719#七十三章>) · [文求堂本章题 · 原页 101 · PDF 106](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=106>)

> 勇於敢則殺，勇於不敢則活。

王弼说两者「俱勇而所施者異」。单记勇，还看不出杀、活何由有别。经文接着说「或利或害」，转问「天之所惡，孰知其故？」这里先就勇所施的两处和紧随的结果，检验同一场合能否倒推。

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

《道德經》 · [王弼本 · 第七十四章](<https://zh.wikisource.org/w/index.php?oldid=14096719#七十四章>) · [文求堂本章题 · 原页 103 · PDF 108](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=108>)

> 民不畏死，奈何以死懼之？

开头「以死懼之」的「之」仍指不畏死者。下文另作「若使民常畏死」的设想，最后用代大匠斲者少有不伤手来讲代司杀者行杀。此条只取开头反问，检验用死相惧要先在被威吓者那里有什么条件。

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

《道德經》 · [王弼本 · 第七十五章](<https://zh.wikisource.org/w/index.php?oldid=14096719#七十五章>) · [文求堂本章题 · 原页 104 · PDF 109](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=109>)

> 民之饑，以其上食稅之多，是以饑。

民饥、民难治、民轻死三句，都以「其上」起一层解释，王弼也合说「皆由上不由其下也」。这里只取食税多与民饥的一项，先把过重的征取当作足以致饥的因素，检验从这一原因的消除能推出多少。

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

《道德經》 · [王弼本 · 第七十六章](<https://zh.wikisource.org/w/index.php?oldid=14096719#七十六章>) · [文求堂本章题 · 原页 104 · PDF 109](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=109>)

> 人之生也柔弱，其死也堅強。

从人的生死转到草木生时柔脆、死时枯槁，随后才概括为死之徒与生之徒。这里先保留「其」所指的同一人，分别标出生时、死时，再看柔弱和坚强怎样都能说到这一身上。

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

《道德經》 · [王弼本 · 第七十七章](<https://zh.wikisource.org/w/index.php?oldid=14096719#七十七章>) · [文求堂本章题 · 原页 105 · PDF 110](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=110>)

> 天之道，損有餘而補不足。

张弓时「高者抑之，下者舉之」，说的是调节的方向。下一句由高下转到有余、不足，再说人之道损不足以奉有余。形式化给受补与受损的两端设同一参照，并把移出的量如数给另一端。这样才算得出差距减了多少。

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

《道德經》 · [王弼本 · 第七十八章](<https://zh.wikisource.org/w/index.php?oldid=14096719#七十八章>) · [文求堂本章题 · 原页 106 · PDF 111](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=111>)

> 天下莫柔弱於水，而攻堅強者，莫之能勝

先说天下莫柔弱于水，再就攻坚强说莫之能胜。王弼把「其無以易之」读作用水之柔弱，无物可以代替。经文随后由水说到知之而行之的困难。式中只在前两次比较里考察柔弱程度与攻坚能力的关系。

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

《道德經》 · [王弼本 · 第七十九章](<https://zh.wikisource.org/w/index.php?oldid=14096719#七十九章>) · [文求堂本章题 · 原页 106 · PDF 111](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=111>)

> 和大怨，必有餘怨，安可以為善？

王弼在「有餘怨」处写「其傷不復」。经文随即让圣人执左契而不责于人。王弼把左契说成防怨所由生，继而以有德者「念思其契」说明为何要在怨生之前用心。式中只取怨已成后的和解及其评价。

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

《道德經》 · [王弼本 · 第八十章](<https://zh.wikisource.org/w/index.php?oldid=14096719#八十章>) · [文求堂本章题 · 原页 107 · PDF 112](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=112>)

> 雖有舟輿，無所乘之

王弼说，国小民寡尚可使之反古，因而「舉小國而言」。经文的「使」字引出所期的生活，后面还有重死、不远徙和安其居。舟舆在这样的生活中仍可具备，只是用不着乘坐。下面取一件用具检验备有与使用的关系。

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

《道德經》 · [王弼本 · 第八十一章](<https://zh.wikisource.org/w/index.php?oldid=14096719#八十一章>) · [文求堂本章题 · 原页 108 · PDF 113](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=113>)

> 信言不美，美言不信。善者不辯，辯者不善。

「知者不博，博者不知」接着前两组说下去。所据网页的注文依次写「實在質也」「本在樸也」「極在一也」。第一组所论为言，后两组所论为人。第五十六章关于同一对象上两项性质互斥的推演形式可以逐组使用。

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
