# 道德經 · Daodejing

[中国哲学导读](../CHINESE.md) · [总索引](../INDEX.md) · [版本](../SOURCES.md) · [形式记号与检查](../../corpus/chapters/README.md) · [Lean 源码](../../corpus/chapters/Daodejing.lean)

王弼本八十一章，共 101 条。DDJ-001 至 081 依章编号，另有 20 条随所属章排入，分别注明经文与王弼的解释。

## 目录

| 章篇 | 条目 |
| --- | --- |
| 第 1–10 章 | [DDJ-001](#ddj-001) · [DDJ-082](#ddj-082) · [DDJ-083](#ddj-083) · [DDJ-002](#ddj-002) · [DDJ-084](#ddj-084) · [DDJ-003](#ddj-003) · [DDJ-004](#ddj-004) · [DDJ-005](#ddj-005) · [DDJ-085](#ddj-085) · [DDJ-086](#ddj-086) · [DDJ-006](#ddj-006) · [DDJ-007](#ddj-007) · [DDJ-008](#ddj-008) · [DDJ-087](#ddj-087) · [DDJ-009](#ddj-009) · [DDJ-010](#ddj-010) · [DDJ-088](#ddj-088) · [DDJ-089](#ddj-089) |
| 第 11–20 章 | [DDJ-011](#ddj-011) · [DDJ-090](#ddj-090) · [DDJ-091](#ddj-091) · [DDJ-012](#ddj-012) · [DDJ-013](#ddj-013) · [DDJ-014](#ddj-014) · [DDJ-015](#ddj-015) · [DDJ-016](#ddj-016) · [DDJ-092](#ddj-092) · [DDJ-093](#ddj-093) · [DDJ-094](#ddj-094) · [DDJ-017](#ddj-017) · [DDJ-018](#ddj-018) · [DDJ-019](#ddj-019) · [DDJ-020](#ddj-020) |
| 第 21–30 章 | [DDJ-021](#ddj-021) · [DDJ-022](#ddj-022) · [DDJ-023](#ddj-023) · [DDJ-024](#ddj-024) · [DDJ-025](#ddj-025) · [DDJ-026](#ddj-026) · [DDJ-027](#ddj-027) · [DDJ-095](#ddj-095) · [DDJ-096](#ddj-096) · [DDJ-028](#ddj-028) · [DDJ-029](#ddj-029) · [DDJ-030](#ddj-030) |
| 第 31–37 章 | [DDJ-031](#ddj-031) · [DDJ-032](#ddj-032) · [DDJ-033](#ddj-033) · [DDJ-034](#ddj-034) · [DDJ-035](#ddj-035) · [DDJ-036](#ddj-036) · [DDJ-037](#ddj-037) |
| 第 38–47 章 | [DDJ-038](#ddj-038) · [DDJ-097](#ddj-097) · [DDJ-098](#ddj-098) · [DDJ-039](#ddj-039) · [DDJ-040](#ddj-040) · [DDJ-041](#ddj-041) · [DDJ-042](#ddj-042) · [DDJ-043](#ddj-043) · [DDJ-044](#ddj-044) · [DDJ-045](#ddj-045) · [DDJ-046](#ddj-046) · [DDJ-047](#ddj-047) |
| 第 48–57 章 | [DDJ-048](#ddj-048) · [DDJ-049](#ddj-049) · [DDJ-050](#ddj-050) · [DDJ-051](#ddj-051) · [DDJ-099](#ddj-099) · [DDJ-052](#ddj-052) · [DDJ-053](#ddj-053) · [DDJ-054](#ddj-054) · [DDJ-055](#ddj-055) · [DDJ-056](#ddj-056) · [DDJ-057](#ddj-057) |
| 第 58–67 章 | [DDJ-058](#ddj-058) · [DDJ-059](#ddj-059) · [DDJ-060](#ddj-060) · [DDJ-061](#ddj-061) · [DDJ-062](#ddj-062) · [DDJ-063](#ddj-063) · [DDJ-100](#ddj-100) · [DDJ-064](#ddj-064) · [DDJ-101](#ddj-101) · [DDJ-065](#ddj-065) · [DDJ-066](#ddj-066) · [DDJ-067](#ddj-067) |
| 第 68–77 章 | [DDJ-068](#ddj-068) · [DDJ-069](#ddj-069) · [DDJ-070](#ddj-070) · [DDJ-071](#ddj-071) · [DDJ-072](#ddj-072) · [DDJ-073](#ddj-073) · [DDJ-074](#ddj-074) · [DDJ-075](#ddj-075) · [DDJ-076](#ddj-076) · [DDJ-077](#ddj-077) |
| 第 78–81 章 | [DDJ-078](#ddj-078) · [DDJ-079](#ddj-079) · [DDJ-080](#ddj-080) · [DDJ-081](#ddj-081) |

表中编号可跳至相应条目。下文各节可展开查看完整证明。

## DDJ-001

**可道之道与常道**

《道德經》 · [王弼本 · 第一章](<https://zh.wikisource.org/w/index.php?oldid=14096719#一章>) · [文求堂本章题 · 原页 1 · PDF 6](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=6>)

> 道可道，非常道

王弼合释「可道」「可名」，说的是「指事造形」。举得出是哪一事，定得下是哪一形，所说的道也就在此有所限定。下文分别从万物未形和成形后得长育两处说明始、母之名各施于何处。

**形式逻辑**　条件推论

X 所论之道 · S 可用言说规定 · C 是常道

~~~text
∀ (X : 𝒰) (S C : X ⟶ Prop), (∀ x, S(x) ⟶ ¬ C(x)) ⟶ ∀ x, C(x) ⟶ ¬ S(x)
~~~

**回译**　若可用言说规定的道均不属常道，则凡属常道者均不能由言说如此规定。

**范围与前提**　这里只取「道可道」一句。把两个名词用法的道放在同一范围，把中间的动词读作据事与形加以规定。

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

## DDJ-082

**始与母各在何处得名**

《道德經》 · [王弼本 · 第一章 · 王弼注](<https://zh.wikisource.org/w/index.php?oldid=14096719#一章>) · [文求堂本章题 · 原页 1 · PDF 6](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=6>)

> 兩者，始與母也。同出者，同出於玄也。異名，所施不可同也。

王弼回指前面的「始」和「母」。万物还没有形名时说其始，有形名而受长养时说其母。下文「在首」「在終」各点出一个命名的场合。

**形式逻辑**　名义辨析

R 所命名的作用 · S 所自出者 · s 始 · m 母 · o 玄 · C(r,z) 作用 r 出于 z · F 在发端处施用

~~~text
∀ (R S : 𝒰) (s m : R) (o : S) (C : R ⟶ S ⟶ Prop) (F : R ⟶ Prop), C(s,o) ⟶ C(m,o)
⟶ F(s) ⟶ ¬ F(m) ⟶ (∃ z, C(s,z) ∧ C(m,z)) ∧ s ≠ m
~~~

**回译**　若始和母都出于玄，始用在发端处而母不用在发端处，则二者有共同的所出，所指的两种作用却有别。

**范围与前提**　s、m 指两个名目下的作用。把「所施不可同」具体读成在发端处的适用性有别。这项差别不要求承认两种彼此分离的本原。

[Lean 4 · oneOriginDifferentOffices](../../corpus/chapters/Daodejing.lean#L762-L766)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem oneOriginDifferentOffices :
    ∀ (R S : Type) (s m : R) (o : S) (C : R → S → Prop) (F : R → Prop),
    C s o → C m o → F s → ¬ F m → (∃ z, C s z ∧ C m z) ∧ s ≠ m := by
  intro R S s m o C F start mother first later
  exact ⟨⟨o, start, mother⟩, fun eq => later (eq ▸ first)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-083

**同出与同名之间**

《道德經》 · [王弼本 · 第一章 · 经文](<https://zh.wikisource.org/w/index.php?oldid=14096719#一章>) · [文求堂本章题 · 原页 1 · PDF 6](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=6>)

> 此兩者，同出而異名，同謂之玄。

「同谓之玄」紧随「异名」。王弼特意说「不可言同名曰玄」。若把同出直接译成两个名称相等，始与母各自的用处便无从表示。

**形式逻辑**　反模型

𝔹 两项的模型 · C(x,z) x 出于 z · N(x) x 的名称

~~~text
∃ (C : 𝔹 ⟶ 𝔹 ⟶ Prop) (N : 𝔹 ⟶ 𝔹), (∃ z, ∀ x, C(x,z)) ∧ (∀ x a b, C(x,a) ⟶ C(x,b)
⟶ a = b) ∧ (∃ x y, (∃ z, C(x,z) ∧ C(y,z)) ∧ N(x) ≠ N(y))
~~~

**回译**　存在一个两项的解释。两项都出于同一源，每一项的来源又各自唯一，仍有同源的两项名称不同。

**范围与前提**　作用、来源与名称各用两个值编码。给两项指定同一来源，再给它们不同的名称。这只检验同出能否保证同名。

[Lean 4 · commonOriginLeavesNamingOpen](../../corpus/chapters/Daodejing.lean#L769-L775)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem commonOriginLeavesNamingOpen :
    ∃ (C : Bool → Bool → Prop) (N : Bool → Bool),
    (∃ z, ∀ x, C x z) ∧ (∀ x a b, C x a → C x b → a = b) ∧
    (∃ x y, (∃ z, C x z ∧ C y z) ∧ N x ≠ N y) := by
  refine ⟨fun _ z => z = false, id, ⟨false, fun _ => rfl⟩,
    fun _ _ _ a b => a.trans b.symm, ?_⟩
  exact ⟨false, true, ⟨false,rfl,rfl⟩, Bool.false_ne_true⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-002

**长短在同一次比较中成立**

《道德經》 · [王弼本 · 第二章](<https://zh.wikisource.org/w/index.php?oldid=14096719#二章>) · [文求堂本章题 · 原页 2 · PDF 7](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=7>)

> 長短相較

「長短相較」列在有无相生、难易相成之后，后面又有高下相倾、音声相和、前后相随。王弼以「不可得偏舉」合说六句。就长短说，指出一物较长，已经牵涉了那一件与它相比而较短的东西。

**形式逻辑**　关系重构

X 比较项 · L(x,y) 甲较乙长 · S(y,x) 乙较甲短

~~~text
∀ (X : 𝒰) (L S : X ⟶ X ⟶ Prop), (∀ x y, L(x,y) ↔ S(y,x)) ⟶ ∀ x, (∃ y, S(y,x)) ↔
∃ y, L(x,y)
~~~

**回译**　若甲长于乙当且仅当乙短于甲，则对每一甲，有东西比它短当且仅当它比某物长。

**范围与前提**　把同一次比较的两种说法写成互逆关系。相生、相和等字各有用意，这里只写「相較」。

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

## DDJ-084

**功自彼成而不居**

《道德經》 · [王弼本 · 第二章 · 王弼注](<https://zh.wikisource.org/w/index.php?oldid=14096719#二章>) · [文求堂本章题 · 原页 2 · PDF 7](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=7>)

> 因物而用，功自彼成，故不居也。

经文先说「功成而弗居」，再说「夫唯弗居，是以不去」。注中的「彼」把读者带回万物自身，说明功成之后何以无须由圣人居功。

**形式逻辑**　理由重构

E 成功的事情 · A 因物而用 · S 功由物自己成就 · C 圣人据功为己有 · L 功得以留存

~~~text
∀ (E : 𝒰) (A S C L : E ⟶ Prop), (∀ e, A(e) ⟶ S(e)) ⟶ (∀ e, S(e) ⟶ ¬ C(e)) ⟶ (∀
e, ¬ C(e) ⟶ L(e)) ⟶ ∀ e, A(e) ⟶ S(e) ∧ ¬ C(e) ∧ L(e)
~~~

**回译**　若因物而用便能让物自成功业，物自成其功则圣人不居功，不居功则功得以留存，那么凡因物而用，功便由物自成，圣人不居而功不去。

**范围与前提**　「不去」取功不去，依经文列为第三项前提。王弼另说据功则功不能久，单用这一句不能从没有居功推出功久。

[Lean 4 · lastingWork](../../corpus/chapters/Daodejing.lean#L778-L785)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem lastingWork :
    ∀ (E : Type) (A S C L : E → Prop), (∀ e, A e → S e) →
    (∀ e, S e → ¬ C e) → (∀ e, ¬ C e → L e) →
    ∀ e, A e → S e ∧ ¬ C e ∧ L e := by
  intro E A S C L adapt own lasts e h
  have s := adapt e h
  have n := own e s
  exact ⟨s, n, lasts e n⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-003

**尚贤、贵货各自牵动的行为**

《道德經》 · [王弼本 · 第三章](<https://zh.wikisource.org/w/index.php?oldid=14096719#三章>) · [文求堂本章题 · 原页 4 · PDF 9](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=9>)

> 不尚賢，使民不爭；不貴難得之貨，使民不為盜

贤，王弼训能，尚训嘉之名。「唯能是任」仍用人之所能。显名使「榮過其任」，人就竞相较量。贵货过于其用，注又写到穿窬探箧。二十七章注为说明无弃人，把此处两句连同「不見可欲，使民心不亂」重新引出。

**形式逻辑**　条件推论

P 治下之民 · H 显扬贤名 · V 抬高难得之货的身价 · C 因名而争 · T 因货行盗

~~~text
∀ (P : 𝒰) (H V : Prop) (C T : P ⟶ Prop), (¬ H ⟶ ∀ p, ¬ C(p)) ⟶ (¬ V ⟶ ∀ p, ¬
T(p)) ⟶ ¬ H ⟶ ¬ V ⟶ ¬ ∃ p, C(p) ∨ T(p)
~~~

**回译**　若不显扬贤名能使民不因名而争，不贵货能使民不因货而盗，则两项措施同时落实时，民中无人有其中任一行为。

**范围与前提**　依此把两句「使」读作治理在相应范围内奏效时的结果，限定两类行为的诱因。

用于　[DDJ-027 · 善救人、无弃人与第三章的三项做法](#ddj-027)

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

**万物之宗与「象帝之先」**

《道德經》 · [王弼本 · 第四章](<https://zh.wikisource.org/w/index.php?oldid=14096719#四章>) · [文求堂本章题 · 原页 5 · PDF 10](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=10>)

> 吾不知誰之子，象帝之先。

经文连用「似萬物之宗」「似或存」，到「吾不知誰之子，象帝之先」还留着一个象字。王弼先说地德不出于载、天德不出于覆，继而说「天地莫能及之」，最后才说「不亦似帝之先乎」。注释帝为天帝。

**形式逻辑**　注文的比较

X 作用所及的范围 · G 地载所及 · H 天覆所及 · D 道之用所及 · P 道似在天帝之先 · K 已知其所出

~~~text
∀ (X : 𝒰) (G H D : X ⟶ Prop) (P K : Prop), (∃ x, D(x) ∧ ¬ G(x)) ⟶ (∃ x, D(x) ∧ ¬
H(x)) ⟶ (¬ (∀ x, D(x) ⟶ G(x)) ⟶ ¬ (∀ x, D(x) ⟶ H(x)) ⟶ P) ⟶ (¬ K) ⟶ P ∧ ¬ K
~~~

**回译**　若道之用各有地所不能载、天所不能覆之处，并依注文从天地所不能尽及说它似在天帝之先，就可在未能指明它由谁而出的同时，作此比拟。

**范围与前提**　将「天地莫能及之」分作各有所不及，允许所举的两处不同。由所及的差别说「似帝之先」沿用王弼的比拟，P 保留「似」字。

[Lean 4 · uncertainOriginAndPriorHeaven](../../corpus/chapters/Daodejing.lean#L31-L39)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem uncertainOriginAndPriorHeaven (X : Type) (G H D : X → Prop) (P K : Prop)
    (earth : ∃ x, (D x) ∧ ¬ (G x))
    (heaven : ∃ x, (D x) ∧ ¬ (H x))
    (likeness : ¬ (∀ x, (D x) → (G x)) → ¬ (∀ x, (D x) → (H x)) → P)
    (unknown : ¬ K) :
    P ∧ ¬ K := by
  obtain ⟨x, dx, gx⟩ := earth
  obtain ⟨y, dy, hy⟩ := heaven
  exact ⟨likeness (fun h => gx (h x dx)) (fun h => hy (h y dy)), unknown⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-005

**橐籥如何应吹者之求**

《道德經》 · [王弼本 · 第五章](<https://zh.wikisource.org/w/index.php?oldid=14096719#五章>) · [文求堂本章题 · 原页 6 · PDF 11](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=11>)

> 虛而不屈，動而愈出。

「天地之間，其猶橐籥乎？」下接「虛而不屈，動而愈出」。王弼先写其中空洞，动而不可竭尽。到了「多言數窮，不如守中」，他再取吹籥为例，「若橐籥有意於為聲也，則不足以共吹者之求也。」吹者各有所求，才见得守中和「棄己任物」的关系。

**形式逻辑**　譬喻中的条件

T 吹奏的各次场合 · S 所求之声 · W(t,s) 这次要发此声 · G(t,s) 籥可供此声 · I 籥自有意于为声

~~~text
∀ (T S : 𝒰) (W G : T ⟶ S ⟶ Prop) (I : Prop), (I ⟶ ∃ t s, W(t,s) ∧ ¬ G(t,s)) ⟶ (∀
t s, W(t,s) ⟶ G(t,s)) ⟶ ¬ I
~~~

**回译**　若籥自己有意要作某种声音，便至少有一次不能供应吹者所求，因而能在各次场合都应所求的籥，须无这种先定之意。

**范围与前提**　按王弼的设想把「不足」写成有一项所求不能供应。结论是应求所需的条件，限于注中以吹者为例的这一步。

[Lean 4 · respondingToThePlayer](../../corpus/chapters/Daodejing.lean#L42-L47)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem respondingToThePlayer (T S : Type) (W G : T → S → Prop) (I : Prop)
    (shortfall : I → ∃ t s, (W t s) ∧ ¬ (G t s)) :
    (∀ t s, (W t s) → (G t s)) → ¬ I := by
  intro answers h
  obtain ⟨t, s, w, g⟩ := shortfall h
  exact g (answers t s w)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-085

**造立施化与万物具存**

《道德經》 · [王弼本 · 第五章 · 王弼注](<https://zh.wikisource.org/w/index.php?oldid=14096719#五章>) · [文求堂本章题 · 原页 6 · PDF 11](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=11>)

> 仁者必造立施化，有恩有為；造立施化，則物失其真，有恩有為，則物不具存

王弼以两条理由解释「天地不仁」。造立施化使物失真，特意施恩又有偏向，万物难以具存。后面才用刍与兽解释万物怎样各适其用。

**形式逻辑**　条件推论

R 天地按施恩之义行仁 · T 造立施化 · I 有恩有为 · P 物皆保其真 · A 万物具存

~~~text
∀ (R T I P A : Prop), (R ⟶ T ∧ I) ⟶ (T ⟶ ¬ P) ⟶ (I ⟶ ¬ A) ⟶ (R ⟶ ¬ P ∧ ¬ A) ∧ (P
∨ A ⟶ ¬ R)
~~~

**回译**　若这种行仁兼有造立施化与有恩有为，前一项使物不能全都保真，后一项使万物不能具存，则行仁会带来这两项后果。物皆保真或万物具存，只须其中一项成立便可排除这种行仁。

**范围与前提**　「物失其真」只取不能全都保真的弱读法。推到天地不仁仍须肯定物皆保真或万物具存之一。「仁」取王弼解释本句时的特定义。

[Lean 4 · provisionAndContrivance](../../corpus/chapters/Daodejing.lean#L788-L793)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem provisionAndContrivance :
    ∀ (R T I P A : Prop), (R → T ∧ I) → (T → ¬ P) → (I → ¬ A) →
    (R → ¬ P ∧ ¬ A) ∧ (P ∨ A → ¬ R) := by
  intro R T I P A define alter select
  have loss : R → ¬ P ∧ ¬ A := fun r => ⟨alter (define r).1, select (define r).2⟩
  exact ⟨loss, fun h r => h.elim (loss r).1 (loss r).2⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-086

**兽食刍与为兽生刍**

《道德經》 · [王弼本 · 第五章 · 王弼注](<https://zh.wikisource.org/w/index.php?oldid=14096719#五章>) · [文求堂本章题 · 原页 6 · PDF 11](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=11>)

> 地不為獸生芻，而獸食芻

草长出来，兽取来吃。王弼保留了眼前这层用处，又把「为兽」单独放在「生刍」以前，指出地生刍时未专为兽打算。

**形式逻辑**　例证检验

X 取用者 · Y 被取用之物 · U(x,y) x 取用 y · D(x,y) 地专为 x 而生 y · b 兽 · g 刍

~~~text
∀ (X Y : 𝒰) (U D : X ⟶ Y ⟶ Prop) (b : X) (g : Y), U(b,g) ⟶ ¬ D(b,g) ⟶ (∃ y,
U(b,y) ∧ ¬ D(b,y)) ∧ ¬ (∀ x y, U(x,y) ⟶ D(x,y))
~~~

**回译**　若兽吃刍而地并未为兽生刍，就有一种兽所取用之物并非地专为它而生，也就不能从实际取用一概推出相应的预定目的。

**范围与前提**　这里据注中的例子检验由用途反推目的的规则。生刍之地、吃刍之兽和被吃的刍在两句中各守其位。

[Lean 4 · fodderAndPurpose](../../corpus/chapters/Daodejing.lean#L796-L800)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem fodderAndPurpose :
    ∀ (X Y : Type) (U D : X → Y → Prop) (b : X) (g : Y),
    U b g → ¬ D b g → (∃ y, U b y ∧ ¬ D b y) ∧ ¬ (∀ x y, U x y → D x y) := by
  intro X Y U D b g eat withoutAim
  exact ⟨⟨g, eat, withoutAim⟩, fun all => withoutAim (all b g eat)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-006

**「玄牝之門」的指称**

《道德經》 · [王弼本 · 第六章](<https://zh.wikisource.org/w/index.php?oldid=14096719#六章>) · [文求堂本章题 · 原页 7 · PDF 12](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=12>)

> 谷神不死，是謂玄牝。玄牝之門，是謂天地根。

「是謂玄牝」紧接谷神不死。下一句说到天地根，中间已有「玄牝之門」。王弼以「玄牝之所由」释门，顺着玄牝推到它的所由。两处「是謂」因而各有其所指。

**形式逻辑**　指称重构

X 所指 · v 谷神 · m 玄牝 · G 取其门 · R 是天地根 · D 会死

~~~text
∀ (X : 𝒰) (v m : X) (G : X ⟶ X) (R D : X ⟶ Prop), (¬ D(v)) ⟶ (v = m) ⟶ (R(G(m)))
⟶ ¬ D(m) ∧ R(G(v))
~~~

**回译**　若谷神不死，谷神与玄牝同指，且玄牝之门是天地根，则玄牝不死，谷神之门是天地根。

**范围与前提**　将首句处理为同一所指是解释选择，第二次称谓只在取「門」后适用。

[Lean 4 · gateOfTheMysterious](../../corpus/chapters/Daodejing.lean#L50-L56)　无公理依赖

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

王弼释天地不自生，说自生则与物争，不自生则物归。下文把后身、外身分说为身先、身存两个结果。到「非以其無私邪，故能成其私」，注先释无私为无为于身，又用这两项结果释成其私。

**形式逻辑**　解释性推论

U 无私 · H 后身 · E 外身 · F 身先 · L 身存 · B 能成其私

~~~text
∀ (U H E F L B : Prop), (U ⟶ H ∧ E) ⟶ (H ⟶ F) ⟶ (E ⟶ L) ⟶ (F ∧ L ⟶ B) ⟶ U ⟶ B
~~~

**回译**　若无私表现为后身和外身，后身而身先，外身而身存，身先且身存足以成其私，则无私者能成其私。

**范围与前提**　固定主词为本章圣人。将无私落实为后身与外身是重构的第一步。

[Lean 4 · selfAsBeneficiary](../../corpus/chapters/Daodejing.lean#L59-L67)　无公理依赖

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

水利万物而不争，又能居于人所厌恶的卑处，故「幾於道」。王弼用「道無水有」解释何以只说几。经文从水转到居、心、与、言、正、事、动之善，末了说「夫唯不爭，故無尤」。

**形式逻辑**　理由分解

X 万物 · B 水有利于该物 · C 水与之争 · L 水处众人所恶 · N 水近道 · F 水受尤

~~~text
∀ (X : 𝒰) (B C : X ⟶ Prop) (L N F : Prop), (∀ x, B(x) ∧ ¬ C(x)) ⟶ (L) ⟶ ((∀ x,
B(x)) ⟶ (¬ ∃ x, C(x)) ⟶ L ⟶ N) ⟶ ((¬ ∃ x, C(x)) ⟶ ¬ F) ⟶ N ∧ ¬ F
~~~

**回译**　若水利万物且不与任何一物相争，居众人所恶之处，三项合起来足以近道，且不争足以无尤，则水既近道又无尤。

**范围与前提**　以水为主语，把末句关于不争的判断用回前例。末句注文又将不争推及人应于治道。

用于　[DDJ-087 · 「几于道」所留的距离](#ddj-087)

[Lean 4 · waterWithoutRivalry](../../corpus/chapters/Daodejing.lean#L70-L77)　无公理依赖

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

## DDJ-087

**「几于道」所留的距离**

《道德經》 · [王弼本 · 第八章 · 王弼注](<https://zh.wikisource.org/w/index.php?oldid=14096719#八章>) · [文求堂本章题 · 原页 9 · PDF 14](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=14>)

> 道無水有，故曰，幾也。

第八章用水利物、不争、处卑来写「几」。王弼把道与水分属无、有当作只说「几」的缘故。善利万物的水仍是可指认的水。

**形式逻辑**　跨句推论

X 所利之物 · Y 水与道所属的论域 · B 水利之 · C 水与之争 · L 水处众人所恶 · N 水近道 · F 水有尤 · w 水 · d 道 · H 属于有

~~~text
∀ (X Y : 𝒰) (B C : X ⟶ Prop) (L N F : Prop) (w d : Y) (H : Y ⟶ Prop), (∀ x, B(x)
∧ ¬ C(x)) ⟶ L ⟶ ((∀ x, B(x)) ⟶ (¬ ∃ x, C(x)) ⟶ L ⟶ N) ⟶ ((¬ ∃ x, C(x)) ⟶ ¬ F) ⟶
H(w) ⟶ ¬ H(d) ⟶ N ∧ ¬ F ∧ w ≠ d
~~~

**回译**　若水利每一物而不与之争，又处众人所恶，三者足以使水近道，不争又足以免尤，且水属于有而道不属于有，则水近道、无尤，水与道有别。

**范围与前提**　沿用本章前条的近道和无尤两项推论。另用同一谓词 H 检验能否把水和道互换。道无只按不属有来读。

调用　[DDJ-008 · 水近道的根据与不争的作用](#ddj-008)

[Lean 4 · waterAndWay](../../corpus/chapters/Daodejing.lean#L803-L809)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem waterAndWay :
    ∀ (X Y : Type) (B C : X → Prop) (L N F : Prop) (w d : Y) (H : Y → Prop),
    (∀ x, B x ∧ ¬ C x) → L → ((∀ x, B x) → (¬ ∃ x, C x) → L → N) →
    ((¬ ∃ x, C x) → ¬ F) → H w → ¬ H d → N ∧ ¬ F ∧ w ≠ d := by
  intro X Y B C L N F w d H water low near blame wet void
  obtain ⟨close, free⟩ := waterWithoutRivalry X B C L N F water low near blame
  exact ⟨close, free, fun eq => void (eq ▸ wet)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-009

**金玉滿堂与「莫之能守」**

《道德經》 · [王弼本 · 第九章](<https://zh.wikisource.org/w/index.php?oldid=14096719#九章>) · [文求堂本章题 · 原页 9 · PDF 14](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=14>)

> 金玉滿堂，莫之能守

前一句说刃口磨得锐利，王弼以「勢必摧衂」说明「不可長保」。到金玉满堂，注却只说「不若其已」，回接章首。下句「富貴而驕」另说自遗其咎。这里只取金玉一例，依上文把守读成长保。

**形式逻辑**　「莫」所及的能力判断

P 可能的守护者 · W 这里所及的情形 · K 某人能在该情形长保这些金玉

~~~text
∀ (P W : 𝒰) (K : P ⟶ W ⟶ Prop), (∀ p, ¬ ∃ w, K(p,w)) ↔ ¬ (∃ w p, K(p,w))
~~~

**回译**　没有谁能在所论情形中长保这些金玉，等价于找不到一个情形和一位能在其中长保这些金玉的人。

**范围与前提**　W 只及满堂金玉的场合。「长」是参前句注文所取，守若读成眼前保有，所说的能力也就不同。

[Lean 4 · noneCanKeepAFullHall](../../corpus/chapters/Daodejing.lean#L80-L86)　无公理依赖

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

**物的自生、自济与长足**

《道德經》 · [王弼本 · 第十章](<https://zh.wikisource.org/w/index.php?oldid=14096719#十章>) · [文求堂本章题 · 原页 10 · PDF 15](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=15>)

> 生而不有，為而不恃，長而不宰，是謂玄德。

六问之后，王弼在「生之」下注「不塞其原也」，在「畜之」下注「不禁其性也」。不塞则物自生，不禁则物自济。再说物自长足，便有「不吾宰成」。把三句「而不」放到所养之物一边读，才见不有、不恃、不宰各有来由。

**形式逻辑**　注文的理由

X 所育之物 · O 不塞其原 · F 不禁其性 · B 物自生 · J 物自济 · G 物自长足 · P 生者据有 · R 为者恃功 · M 长者主宰

~~~text
∀ (X : 𝒰) (O F B J G P R M : X ⟶ Prop), (∀ x, O(x) ⟶ B(x)) ⟶ (∀ x, F(x) ⟶ J(x))
⟶ (∀ x, B(x) ⟶ ¬ P(x)) ⟶ (∀ x, J(x) ⟶ ¬ R(x)) ⟶ (∀ x, G(x) ⟶ ¬ M(x)) ⟶ ∀ x, O(x)
∧ F(x) ∧ G(x) ⟶ (B(x) ∧ ¬ P(x)) ∧ (J(x) ∧ ¬ R(x)) ∧ (G(x) ∧ ¬ M(x))
~~~

**回译**　依注文，若养者不塞其原、不禁其性，物又自长足，则物自生而生者不据有，自济而为者不恃功，自长足而养者不主宰其成。

**范围与前提**　固定经文所称玄德的生养者。由物自生、自济到不有、不恃，采用王弼「何功之有」「何為之恃」两句的解释。自长足另作条件。

[Lean 4 · nurtureWithoutAppropriation](../../corpus/chapters/Daodejing.lean#L89-L99)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem nurtureWithoutAppropriation (X : Type) (O F B J G P R M : X → Prop)
    (birth : ∀ x, (O x) → (B x))
    (nursing : ∀ x, (F x) → (J x))
    (possession : ∀ x, (B x) → ¬ (P x))
    (reliance : ∀ x, (J x) → ¬ (R x))
    (rule : ∀ x, (G x) → ¬ (M x)) :
    ∀ x, (O x) ∧ (F x) ∧ (G x) → ((B x) ∧ ¬ (P x)) ∧ ((J x) ∧ ¬ (R x)) ∧ ((G x) ∧ ¬ (M x)) := by
  rintro x ⟨o, f, g⟩
  have b := birth x o
  have j := nursing x f
  exact ⟨⟨b, possession x b⟩, ⟨j, reliance x j⟩, g, rule x g⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-088

**不塞其原与不禁其性**

《道德經》 · [王弼本 · 第十章 · 王弼注](<https://zh.wikisource.org/w/index.php?oldid=14096719#十章>) · [文求堂本章题 · 原页 10 · PDF 15](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=15>)

> 不塞其原，則物自生，何功之有。不禁其性，則物自濟，何為之恃。

经文的「生之」「畜之」各有一个宾语。王弼接着把同一物写成自己生、自己济的主语，保留了生养者在本源与物性上各自须守的条件。

**形式逻辑**　条件推论

X 所生养之物 · B 塞其原 · I 禁其性 · S 物自生 · T 物自济

~~~text
∀ (X : 𝒰) (B I S T : X ⟶ Prop), (∀ x, ¬ B(x) ⟶ S(x)) ⟶ (∀ x, ¬ I(x) ⟶ T(x)) ⟶ ∀
x, ¬ (B(x) ∨ I(x)) ⟶ S(x) ∧ T(x)
~~~

**回译**　若不堵住物的源头则物自生，不禁制物的本性则物自济，那么对每一件物，只要这两种妨碍都没有，它便自生且自济。

**范围与前提**　同一变量贯穿两句。保留王弼所给的两个充分条件，未从自生倒推出源头一定没有受到过妨碍。

用于　[DDJ-089 · 自生自济与居功凭恃](#ddj-089)

[Lean 4 · bornAndSustained](../../corpus/chapters/Daodejing.lean#L812-L816)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem bornAndSustained :
    ∀ (X : Type) (B I S T : X → Prop), (∀ x, ¬ B x → S x) → (∀ x, ¬ I x → T x) →
    ∀ x, ¬ (B x ∨ I x) → S x ∧ T x := by
  intro X B I S T born helped x openWay
  exact ⟨born x (fun b => openWay (.inl b)), helped x (fun i => openWay (.inr i))⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-089

**自生自济与居功凭恃**

《道德經》 · [王弼本 · 第十章 · 王弼注](<https://zh.wikisource.org/w/index.php?oldid=14096719#十章>) · [文求堂本章题 · 原页 10 · PDF 15](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=15>)

> 物自長足，不吾宰成，有德無主，非玄而何。

「何功之有」「何为之恃」紧承自生、自济。两次反问都落在养物者可以把哪一件事算作自己的功劳上。下句再说物自长足。

**形式逻辑**　理由重构

X 所生养之物 · B 塞其原 · I 禁其性 · S 物自生 · T 物自济 · C 有可据为己有的生物之功 · R 有可凭恃的养物之为

~~~text
∀ (X : 𝒰) (B I S T C R : X ⟶ Prop), (∀ x, ¬ B(x) ⟶ S(x)) ⟶ (∀ x, ¬ I(x) ⟶ T(x))
⟶ (∀ x, S(x) ⟶ ¬ C(x)) ⟶ (∀ x, T(x) ⟶ ¬ R(x)) ⟶ ∀ x, ¬ (B(x) ∨ I(x)) ⟶ S(x) ∧
T(x) ∧ ¬ C(x) ∧ ¬ R(x)
~~~

**回译**　若不塞其原便能自生，不禁其性便能自济，物自生便没有可独占的生物之功，物自济便没有可凭恃的养物之为，则凡免于两种妨碍的物都自生自济，养物者对它也没有这两种凭据。

**范围与前提**　把两次反问分别解作否定可据之功和可恃之为。结论所及是凭据。生养者是否真的居功，另须考察其所为。

调用　[DDJ-088 · 不塞其原与不禁其性](#ddj-088)

用于　[DDJ-099 · 玄德之「有德而不知其主」](#ddj-099)

[Lean 4 · noMeritToClaim](../../corpus/chapters/Daodejing.lean#L819-L825)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem noMeritToClaim :
    ∀ (X : Type) (B I S T C R : X → Prop), (∀ x, ¬ B x → S x) →
    (∀ x, ¬ I x → T x) → (∀ x, S x → ¬ C x) → (∀ x, T x → ¬ R x) →
    ∀ x, ¬ (B x ∨ I x) → S x ∧ T x ∧ ¬ C x ∧ ¬ R x := by
  intro X B I S T C R born helped claim rely x h
  obtain ⟨s,t⟩ := bornAndSustained X B I S T born helped x h
  exact ⟨s, t, claim x s, rely x t⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-011

**成器与器之所用**

《道德經》 · [王弼本 · 第十一章](<https://zh.wikisource.org/w/index.php?oldid=14096719#十一章>) · [文求堂本章题 · 原页 13 · PDF 18](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=18>)

> 埏埴以為器，當其無，有器之用。

车、器、室三处都先写物件的形成，接着说「當其無」。王弼在车毂处说「以其無能受物之故」，章末以「皆賴無以為用」合释三例。这里取陶器，依总注把陶土成器所给的便利追到器之所用，再追到可容受的空处。

**形式逻辑**　「當其無」及王弼总注

X 器物 · C 埏埴成器 · U 用以受物 · V 有容物的空处 · L 所成之器有利

~~~text
∀ (X : 𝒰) (C U V L : X ⟶ Prop), (∀ x, C(x) ⟶ L(x) ⟶ U(x)) ⟶ (∀ x, U(x) ⟶ V(x)) ⟶
∀ x, C(x) ⟶ L(x) ⟶ U(x) ∧ V(x)
~~~

**回译**　若陶器所给的便利有赖于能受物，能受物又有赖于器中空处，那么陶土成器而有这一便利时，既能受物，也有容物的空处。

**范围与前提**　由利追到用，依王弼章末的总注。把受物也用于陶器，沿用了王弼释毂的措辞。

[Lean 4 · vesselReceives](../../corpus/chapters/Daodejing.lean#L102-L107)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem vesselReceives (X : Type) (C U V L : X → Prop)
    (benefit : ∀ x, C x → L x → U x) (room : ∀ x, U x → V x) :
    ∀ x, C x → L x → U x ∧ V x := by
  intro x clay useful
  have receives := benefit x clay useful
  exact ⟨receives,room x receives⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-090

**三十辐共一毂**

《道德經》 · [王弼本 · 第十一章 · 王弼注](<https://zh.wikisource.org/w/index.php?oldid=14096719#十一章>) · [文求堂本章题 · 原页 13 · PDF 18](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=18>)

> 轂所以能統三十輻者，無也，以其無能受物之故，故能以實統眾也。

经文先点出三十辐共用一毂，再说「当其无」。注从毂中空处能受物说到一毂能统众辐。所归的是这一个毂，统辐的仍是它。

**形式逻辑**　关系重构

S 该轮的三十辐 · H 候选车毂 · R(s,h) 辐 s 归于毂 h · V 毂有空处 · A 毂能受物 · T(h,s) 毂 h 能统辐 s

~~~text
∀ (S H : 𝒰) (R : S ⟶ H ⟶ Prop) (V A : H ⟶ Prop) (T : H ⟶ S ⟶ Prop), (∃ h, V(h) ∧
∀ s, R(s,h)) ⟶ (∀ h, V(h) ⟶ A(h)) ⟶ (∀ h s, A(h) ⟶ R(s,h) ⟶ T(h,s)) ⟶ ∃ h, V(h)
∧ A(h) ∧ ∀ s, R(s,h) ∧ T(h,s)
~~~

**回译**　若众辐同归于一个有空处的毂，毂有空处便能受物，能受物的毂能统摄归于它的每一辐，则有同一个毂既空且能受物，每一辐都归于它并受它统摄。

**范围与前提**　把三十辐作为给定范围。定理适用于任意数目的辐，未用到三十这个数值。用「能统」区别于已经装到同一毂上的事实。

[Lean 4 · sharedHub](../../corpus/chapters/Daodejing.lean#L828-L835)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem sharedHub :
    ∀ (S H : Type) (R : S → H → Prop) (V A : H → Prop) (T : H → S → Prop),
    (∃ h, V h ∧ ∀ s, R s h) → (∀ h, V h → A h) →
    (∀ h s, A h → R s h → T h s) → ∃ h, V h ∧ A h ∧ ∀ s, R s h ∧ T h s := by
  intro S H R V A T common receive gather
  obtain ⟨h,v,r⟩ := common
  have a := receive h v
  exact ⟨h,v,a,fun s => ⟨r s, gather h s a (r s)⟩⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-091

**逐辐各有所归与共用一毂**

《道德經》 · [王弼本 · 第十一章 · 经文](<https://zh.wikisource.org/w/index.php?oldid=14096719#十一章>) · [文求堂本章题 · 原页 13 · PDF 18](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=18>)

> 三十輻共一轂，當其無，有車之用。

「共」使三十辐能成为一轮。倘若先看每一辐，再为它找一个毂，轮与轮的界限就从这句话里消失了。

**形式逻辑**　反模型

𝔹 辐与毂各取两项 · R(s,h) 辐 s 归于毂 h · V 毂有空处 · A 毂能受物 · T(h,s) 毂 h 能统辐 s

~~~text
∃ (R : 𝔹 ⟶ 𝔹 ⟶ Prop) (V A : 𝔹 ⟶ Prop) (T : 𝔹 ⟶ 𝔹 ⟶ Prop), (∀ s, ∃ h, V(h) ∧
R(s,h)) ∧ (∀ h, V(h) ⟶ A(h)) ∧ (∀ h s, A(h) ⟶ R(s,h) ⟶ T(h,s)) ∧ ¬ (∃ h, V(h) ∧
A(h) ∧ ∀ s, R(s,h) ∧ T(h,s))
~~~

**回译**　可以使每一辐都归于一个有空处的毂，有空处的毂能受物，能受物的毂能统归于它的每一辐，却没有同一个有空处、能受物的毂可让两辐都归于它并受它统摄。

**范围与前提**　前条第一项前提改作逐辐各取一毂，保留另两项条件。两辐来自不同轮便足以说明问题，无须假定真有一轮只装两辐。

[Lean 4 · separateHubs](../../corpus/chapters/Daodejing.lean#L838-L845)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem separateHubs :
    ∃ (R : Bool → Bool → Prop) (V A : Bool → Prop) (T : Bool → Bool → Prop),
    (∀ s, ∃ h, V h ∧ R s h) ∧ (∀ h, V h → A h) ∧ (∀ h s, A h → R s h → T h s) ∧
    ¬ (∃ h, V h ∧ A h ∧ ∀ s, R s h ∧ T h s) := by
  refine ⟨fun s h => s = h, fun _ => True, fun _ => True, fun h s => h = s,
    fun s => ⟨s, trivial, rfl⟩, fun _ => id, fun _ _ _ hs => hs.symm, ?_⟩
  rintro ⟨h,_,_,both⟩
  exact Bool.false_ne_true ((both false).1.trans (both true).1.symm)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-012

**「為目」与感官失用**

《道德經》 · [王弼本 · 第十二章](<https://zh.wikisource.org/w/index.php?oldid=14096719#十二章>) · [文求堂本章题 · 原页 13 · PDF 18](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=18>)

> 是以聖人為腹不為目，故去彼取此。

王弼训爽为差失，五味使口失其用，才有「口爽」一语。耳目口心本能各顺其性，如今反受其伤。经文末了说为腹不为目，注把两种用物的情形列出来，「為腹者以物養己，為目者以物役己」。

**形式逻辑**　选择理由

X 可供采取的做法 · E 为目 · B 为腹 · H 使人受物役使而受损 · A 圣人取之

~~~text
∀ (X : 𝒰) (E B H A : X ⟶ Prop), (∀ x, E(x) ⟶ H(x)) ⟶ (∀ x, A(x) ⟶ ¬ H(x)) ⟶ (∃
x, A(x) ∧ (E(x) ∨ B(x))) ⟶ (∃ x, A(x) ∧ B(x)) ∧ ¬ (∃ x, A(x) ∧ E(x))
~~~

**回译**　若为目会损己，所取之法均不损己，且圣人所取之中有为目或为腹的做法，则他必有所取以为腹，所取者也无一为目。

**范围与前提**　将圣人所取限于不伤己的做法，又给出这一次在为腹、为目之间有所取。这里说为目时受物役使，平日眼之能视仍属顺性之用。

[Lean 4 · bellyAndEyes](../../corpus/chapters/Daodejing.lean#L110-L117)　无公理依赖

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

**得宠与失宠之若惊**

《道德經》 · [王弼本 · 第十三章](<https://zh.wikisource.org/w/index.php?oldid=14096719#十三章>) · [文求堂本章题 · 原页 14 · PDF 19](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=19>)

> 寵為下，得之若驚，失之若驚，是謂寵辱若驚。

「何謂寵辱若驚？」经文答「寵為下，得之若驚，失之若驚」。得与失都能牵动受宠者，王弼说「寵必有辱，榮必有患」。末了说到能受天下之托，注又回到不以宠辱荣患损易其身。

**形式逻辑**　分情形推论

E 宠遇变动的场合 · G 得宠 · L 失宠 · S 若惊

~~~text
∀ (E : 𝒰) (G L S : E ⟶ Prop), (∀ e, G(e) ⟶ S(e)) ⟶ (∀ e, L(e) ⟶ S(e)) ⟶ ∀ e,
G(e) ∨ L(e) ⟶ S(e)
~~~

**回译**　若得宠时若惊，失宠时亦若惊，则凡所说的得宠、失宠之际都有若惊之状。

**范围与前提**　只按答语合并两种情形。S 保留「若」字。得和失各自成句，不要求同一时刻兼具。

[Lean 4 · startledAtGainAndLoss](../../corpus/chapters/Daodejing.lean#L120-L124)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem startledAtGainAndLoss (E : Type) (G L S : E → Prop)
    (gain : ∀ e, (G e) → (S e))
    (loss : ∀ e, (L e) → (S e)) :
    ∀ e, (G e) ∨ (L e) → (S e) := by
  exact fun e h => h.elim (gain e) (loss e)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-014

**视、听、搏之「之」**

《道德經》 · [王弼本 · 第十四章](<https://zh.wikisource.org/w/index.php?oldid=14096719#十四章>) · [文求堂本章题 · 原页 15 · PDF 20](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=20>)

> 視之不見名曰夷，聽之不聞名曰希，搏之不得名曰微。

王弼说夷、希、微是「更以我耳目體不知為名」。视、听、搏三种接近各自无所得，得名也有三个。下面「不可致詰，故混而為一」，这里先把三次所向按同一个「之」来读。

**形式逻辑**　指称模型

X 所接近者 · v、h、t 分别为视、听、搏之所向 · S 见 · A 闻 · G 搏得

~~~text
∀ (X : 𝒰) (v h t : X) (S A G : X ⟶ Prop), (v = h) ⟶ (h = t) ⟶ (¬ S(v)) ⟶ (¬
A(h)) ⟶ (¬ G(t)) ⟶ ∃ x, ¬ S(x) ∧ ¬ A(x) ∧ ¬ G(x)
~~~

**回译**　若视、听、搏三者所向相同，且各自未见、未闻、未得，就有同一所向兼具这三个否定。

**范围与前提**　v=h、h=t 是同指读法的前提。三个否定本身没有给出这一同一性，所得存在量词只复述预设的指称。

[Lean 4 · oneObjectThreeApproaches](../../corpus/chapters/Daodejing.lean#L127-L136)　无公理依赖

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

**浊以静之与安以动之**

《道德經》 · [王弼本 · 第十五章](<https://zh.wikisource.org/w/index.php?oldid=14096719#十五章>) · [文求堂本章题 · 原页 17 · PDF 22](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=22>)

> 孰能濁以靜之徐清？

「混兮其若濁」在勉强形容善为士者的一串「若」字之末。接着「孰能濁以靜之徐清？」再问「孰能安以久動之徐生？」王弼释孰能为言其难，释徐为详慎，又分说浊以静物则得清、安以动物则得生。静与动在两句中各有其时。

**形式逻辑**　注文的条件

X 所治之物及其当时情形 · T 浊 · A 安 · Q 静之 · M 久动之 · C 详慎 · L 清 · B 生

~~~text
∀ (X : 𝒰) (T A Q M C L B : X ⟶ Prop), (∀ x, T(x) ⟶ C(x) ⟶ Q(x) ⟶ L(x)) ⟶ (∀ x,
A(x) ⟶ C(x) ⟶ M(x) ⟶ B(x)) ⟶ ∀ x, C(x) ⟶ (T(x) ⟶ Q(x)) ⟶ (A(x) ⟶ M(x)) ⟶ (T(x) ⟶
L(x)) ∧ (A(x) ⟶ B(x))
~~~

**回译**　若对浊者详慎地静之可得清，对安者详慎地久动之可得生，则能详慎而遇浊施静、遇安久动，便各得其相应的结果。

**范围与前提**　取王弼「徐者，詳慎也」作施静、施动的情状。孰能二字还在感叹能做到这些事之难，式中只说做到时的结果。

[Lean 4 · carefulStillnessAndMotion](../../corpus/chapters/Daodejing.lean#L139-L144)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem carefulStillnessAndMotion (X : Type) (T A Q M C L B : X → Prop)
    (settle : ∀ x, (T x) → (C x) → (Q x) → (L x))
    (rouse : ∀ x, (A x) → (C x) → (M x) → (B x)) :
    ∀ x, (C x) → ((T x) → (Q x)) → ((A x) → (M x)) → ((T x) → (L x)) ∧ ((A x) → (B x)) := by
  intro x c q m
  exact ⟨fun t => settle x t c (q t), fun a => rouse x a c (m a)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-016

**从知常经容、公、全至久**

《道德經》 · [王弼本 · 第十六章](<https://zh.wikisource.org/w/index.php?oldid=14096719#十六章>) · [文求堂本章题 · 原页 18 · PDF 23](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=23>)

> 知常容，容乃公，公乃全，全乃天，天乃道，道乃久，

「萬物並作，吾以觀復」先写观者和万物。万物各归其根，静则复命，所复是性命之常。到知常容，王弼用「無所不包通」说明容，接着说「蕩然公平」，然后才由公及全、天、道、久。

**形式逻辑**　连续推论

K 知常 · R 容 · F 公 · W 全 · H 同乎天 · D 合道 · L 久，主词固定

~~~text
∀ (K R F W H D L : Prop), (K ⟶ R) ⟶ (R ⟶ F) ⟶ (F ⟶ W) ⟶ (W ⟶ H) ⟶ (H ⟶ D) ⟶ (D ⟶
L) ⟶ K ⟶ F ∧ L
~~~

**回译**　若知常足以容，容能公，公能全，全则同天，同天则合道，合道则久，则知常可经公而达久。

**范围与前提**　按王注把「天」「道」读作同天、体道。每个「乃」按本段足以引出下一步来处理。前段万物之复与此处人知常仍有主词之别。

用于　[DDJ-093 · 观复之人怎样进入知常以下的推论](#ddj-093)

[Lean 4 · knowingConstancy](../../corpus/chapters/Daodejing.lean#L147-L157)　无公理依赖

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

## DDJ-092

**各自归根而复命**

《道德經》 · [王弼本 · 第十六章 · 王弼注](<https://zh.wikisource.org/w/index.php?oldid=14096719#十六章>) · [文求堂本章题 · 原页 18 · PDF 23](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=23>)

> 歸根則靜，故曰靜。靜則復命，故曰復命也。復命則得性命之常，故曰常也。

「万物并作」写眼前的繁多。到「各复归其根」，王弼接连以三个「则」说明同一物归根时有何所得，直到「性命之常」。

**形式逻辑**　连续推论

X 万物 · Y 根 · R(x,y) 物 x 归于自己的根 y · S 静 · M 复命 · C 得性命之常

~~~text
∀ (X Y : 𝒰) (R : X ⟶ Y ⟶ Prop) (S M C : X ⟶ Prop), (∀ x, ∃ y, R(x,y)) ⟶ (∀ x y,
R(x,y) ⟶ S(x)) ⟶ (∀ x, S(x) ⟶ M(x)) ⟶ (∀ x, M(x) ⟶ C(x)) ⟶ ∀ x, ∃ y, R(x,y) ∧
S(x) ∧ M(x) ∧ C(x)
~~~

**回译**　若每一物都归于自己的根，归根则静，静则复命，复命则得性命之常，那么逐物都能指出它所归的根，并说这件物静、复命而得常。

**范围与前提**　「各」使根的选择随物而定。公式容许不同的物有共同的根，也容许各有其根。知常的观察者还未进入这几项推论。

用于　[DDJ-093 · 观复之人怎样进入知常以下的推论](#ddj-093)

[Lean 4 · returningToEachRoot](../../corpus/chapters/Daodejing.lean#L848-L856)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem returningToEachRoot :
    ∀ (X Y : Type) (R : X → Y → Prop) (S M C : X → Prop),
    (∀ x, ∃ y, R x y) → (∀ x y, R x y → S x) → (∀ x, S x → M x) →
    (∀ x, M x → C x) → ∀ x, ∃ y, R x y ∧ S x ∧ M x ∧ C x := by
  intro X Y R S M C back still restore regular x
  obtain ⟨y,r⟩ := back x
  have s := still x y r
  have m := restore x s
  exact ⟨y,r,s,m,regular x m⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-093

**观复之人怎样进入知常以下的推论**

《道德經》 · [王弼本 · 第十六章 · 经文](<https://zh.wikisource.org/w/index.php?oldid=14096719#十六章>) · [文求堂本章题 · 原页 18 · PDF 23](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=23>)

> 萬物並作，吾以觀復。

先取得每一物复命而得常的判断。等「知常」出现，能知者才接到「吾以观复」的吾。由知常到公与久，仍用本章后半的推论。

**形式逻辑**　跨句推论

X 万物 · Y 根 · R(x,y) 物 x 归于自己的根 y · S 静 · M 复命 · C 得性命之常 · O 吾观复 · K 知常 · I 容 · F 公 · W 全 · H 同乎天 · D 合道 · L 久

~~~text
∀ (X Y : 𝒰) (R : X ⟶ Y ⟶ Prop) (S M C : X ⟶ Prop) (O K I F W H D L : Prop), (∀
x, ∃ y, R(x,y)) ⟶ (∀ x y, R(x,y) ⟶ S(x)) ⟶ (∀ x, S(x) ⟶ M(x)) ⟶ (∀ x, M(x) ⟶
C(x)) ⟶ (O ⟶ (∀ x, C(x)) ⟶ K) ⟶ (K ⟶ I) ⟶ (I ⟶ F) ⟶ (F ⟶ W) ⟶ (W ⟶ H) ⟶ (H ⟶ D)
⟶ (D ⟶ L) ⟶ O ⟶ K ∧ F ∧ L
~~~

**回译**　若各物归根，归根则静、静则复命、复命则得常，且观复者能从万物皆得常而知常，知常则容、容则公、公则全、全则同天、同天则合道、合道则久，那么我观复便能知常、能公而久。

**范围与前提**　把「吾」固定为同一观察者。由所观判明其常的条件是本次连读补出的解释。王弼说以虚静观反复，如何从观复识得其常仍有待这一步。

调用　[DDJ-016 · 从知常经容、公、全至久](#ddj-016) · [DDJ-092 · 各自归根而复命](#ddj-092)

[Lean 4 · seeingReturn](../../corpus/chapters/Daodejing.lean#L859-L871)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem seeingReturn :
    ∀ (X Y : Type) (R : X → Y → Prop) (S M C : X → Prop) (O K I F W H D L : Prop),
    (∀ x, ∃ y, R x y) → (∀ x y, R x y → S x) → (∀ x, S x → M x) →
    (∀ x, M x → C x) → (O → (∀ x, C x) → K) → (K → I) → (I → F) →
    (F → W) → (W → H) → (H → D) → (D → L) → O → K ∧ F ∧ L := by
  intro X Y R S M C O K I F W H D L back still restore regular understand includeAll
    impartial whole heaven way lasts see
  have law : ∀ x, C x := by
    intro x
    obtain ⟨_, _, _, _, c⟩ := returningToEachRoot X Y R S M C back still restore regular x
    exact c
  have k := understand see law
  exact ⟨k, knowingConstancy K I F W H D L includeAll impartial whole heaven way lasts k⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-094

**物之常与人之知常**

《道德經》 · [王弼本 · 第十六章 · 经文](<https://zh.wikisource.org/w/index.php?oldid=14096719#十六章>) · [文求堂本章题 · 原页 18 · PDF 23](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=23>)

> 歸根曰靜，是謂復命。復命曰常，

前条把「吾以观复」接到「知常」。若只用归根、静、复命、常这几句，写完万物的情形后，对观者所知还没有作出规定。

**形式逻辑**　反模型

𝔹 两物与两根 · R(x,y) 物 x 归于根 y · S 静 · M 复命 · C 得常 · O 吾观复 · K 吾知常

~~~text
∃ (R : 𝔹 ⟶ 𝔹 ⟶ Prop) (S M C : 𝔹 ⟶ Prop) (O K : Prop), (∀ x, ∃ y, R(x,y)) ∧ (∀ x
y, R(x,y) ⟶ S(x)) ∧ (∀ x, S(x) ⟶ M(x)) ∧ (∀ x, M(x) ⟶ C(x)) ∧ (∀ x, C(x)) ∧ O ∧
¬ K
~~~

**回译**　有一个两物的解释，其中各物都归根，归根则静、静则复命、复命则得常，每一物确实都得常。我也观复，却还不知常。

**范围与前提**　此处观复只指观察往复，不把已经理解常包含在词义里。若把「观」本身读成洞见，前条补出的认识条件就进入了定义。

[Lean 4 · returnWithoutUnderstanding](../../corpus/chapters/Daodejing.lean#L874-L880)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem returnWithoutUnderstanding :
    ∃ (R : Bool → Bool → Prop) (S M C : Bool → Prop) (O K : Prop),
    (∀ x, ∃ y, R x y) ∧ (∀ x y, R x y → S x) ∧ (∀ x, S x → M x) ∧
    (∀ x, M x → C x) ∧ (∀ x, C x) ∧ O ∧ ¬ K := by
  exact ⟨fun x y => x = y, fun _ => True, fun _ => True, fun _ => True, True, False,
    fun x => ⟨x,rfl⟩, fun _ _ _ => trivial, fun _ => id, fun _ => id, fun _ => trivial,
    trivial, id⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-017

**功成事遂时百姓的所知与所言**

《道德經》 · [王弼本 · 第十七章](<https://zh.wikisource.org/w/index.php?oldid=14096719#十七章>) · [文求堂本章题 · 原页 21 · PDF 26](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=26>)

> 功成事遂，百姓皆謂：我自然。

「太上，下知有之」，下民知道有这位居上者。末句「我自然」是百姓在功成事遂时说的话。王弼在这两处都提到居无为之事、行不言之教，至末句又说「百姓不知其所以然也」。前一知字指向居上者，后一知字指向事情何以做成。

**形式逻辑**　经注合读

P 百姓 · B 在上者为太上 · F 功成事遂 · K 知有居上者 · S 自言我自然 · R 知事成之所由

~~~text
∀ (P : 𝒰) (B F : Prop) (K S R : P ⟶ Prop), (B ⟶ ∀ p, K(p)) ⟶ (B ⟶ F ⟶ ∀ p, S(p))
⟶ (B ⟶ F ⟶ ∀ p, ¬ R(p)) ⟶ B ⟶ F ⟶ ∀ p, K(p) ∧ S(p) ∧ ¬ R(p)
~~~

**回译**　把开头与末段连读，太上在位而功成事遂时，百姓各自知道有这位居上者，说自己如此，却不知事情何以如此做成。

**范围与前提**　以王弼首尾相同的解释为据，把末段所写百姓落实在太上之治。S 记录百姓自己的话，R 取自注文。

[Lean 4 · knowingOfTheRuler](../../corpus/chapters/Daodejing.lean#L160-L165)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem knowingOfTheRuler (P : Type) (B F : Prop) (K S R : P → Prop)
    (opening : B → ∀ p, (K p))
    (report : B → F → ∀ p, (S p))
    (comment : B → F → ∀ p, ¬ (R p)) :
    B → F → ∀ p, (K p) ∧ (S p) ∧ ¬ (R p) := by
  exact fun b f p => ⟨opening b p, report b f p, comment b f p⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-018

**六亲与国家中显出的孝慈、忠臣之名**

《道德經》 · [王弼本 · 第十八章](<https://zh.wikisource.org/w/index.php?oldid=14096719#十八章>) · [文求堂本章题 · 原页 22 · PDF 27](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=27>)

> 六親不和，有孝慈

「六親不和，有孝慈」与「國家昏亂，有忠臣」相承。王弼先说「甚美之名生於大惡」，接着补写六亲自和、国家自治时孝慈忠臣「不知其所在」。父子兄弟夫妇本来相和，未必能特指其中谁显得孝、谁显得慈。下一章「民復孝慈」则说人能重新做到的事。

**形式逻辑**　经注合读

D 六亲不和 · C 六亲自和 · U 国家昏乱 · T 国家自治 · F 能特指孝慈 · L 能特指忠臣

~~~text
∀ (D C U T F L : Prop), (D ⟶ F) ⟶ (U ⟶ L) ⟶ (C ⟶ T ⟶ ¬ F ∧ ¬ L) ⟶ (D ∧ U ⟶ F ∧
L) ∧ (C ∧ T ⟶ ¬ F ∧ ¬ L)
~~~

**回译**　按经文，六亲不和、国家昏乱时，孝慈与忠臣之名分别显出。依王弼所补的情形，六亲自和且国家自治时，两者都无从特别指出。

**范围与前提**　依王注以名的显隐解释「有」与「不知其所在」。家庭、国家各有所指，合读时才并列两项条件。名的显隐本身还不说明实际孝慈、尽忠之行的有无。

[Lean 4 · filialCareAndLoyalty](../../corpus/chapters/Daodejing.lean#L168-L173)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem filialCareAndLoyalty (D C U T F L : Prop)
    (family : D → F)
    (state : U → L)
    (unmarked : C → T → ¬ F ∧ ¬ L) :
    (D ∧ U → F ∧ L) ∧ (C ∧ T → ¬ F ∧ ¬ L) := by
  exact ⟨fun h => ⟨family h.1, state h.2⟩, fun h => unmarked h.1 h.2⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-019

**三句绝弃之言的所属**

《道德經》 · [王弼本 · 第十九章](<https://zh.wikisource.org/w/index.php?oldid=14096719#十九章>) · [文求堂本章题 · 原页 23 · PDF 28](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=28>)

> 此三者以為文不足，故令有所屬﹕見素抱樸，少私寡欲。

三句分别说到绝圣弃智、绝仁弃义、绝巧弃利。王弼说圣智为才之善，仁义为人之善，巧利为用之善，因此「直云絕，文甚不足」。他接着说「不令之有所屬，無以見其指」，又明言「屬之於素樸寡欲」。末句交代了读前三句所需的根据。

**形式逻辑**　注文的必要条件

X 解释这三句的读法 · P 读出三句的所指 · A 交代三句的所属 · S 系之于素朴寡欲

~~~text
∀ (X : 𝒰) (P A S : X ⟶ Prop), (∀ x, ¬ A(x) ⟶ ¬ P(x)) ⟶ (∀ x, A(x) ⟶ S(x)) ⟶ ∀ x,
P(x) ⟶ A(x) ∧ S(x)
~~~

**回译**　若未交代三句的所属就看不出其所指，而注文所说的所属是素朴寡欲，则要依此读出三句的所指，须交代其所属并把它们同素朴寡欲连起来。

**范围与前提**　A 指给出王注所承认的所属。用经典反证将「無以見其指」换作必要条件，未把所列条件当作读懂三句的全部要求。

[Lean 4 · readingTheThreeTogether](../../corpus/chapters/Daodejing.lean#L176-L182)　Classical.choice, Quot.sound, propext

<details>
<summary>查看完整证明</summary>

~~~lean
theorem readingTheThreeTogether (X : Type) (P A S : X → Prop)
    (missing : ∀ x, ¬ (A x) → ¬ (P x))
    (tie : ∀ x, (A x) → (S x)) :
    ∀ x, (P x) → (A x) ∧ (S x) := by
  intro x p
  have a := Classical.byContradiction (fun n => missing x n p)
  exact ⟨a, tie x a⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-020

**「眾人皆有餘」与「我獨若遺」**

《道德經》 · [王弼本 · 第二十章](<https://zh.wikisource.org/w/index.php?oldid=14096719#二十章>) · [文求堂本章题 · 原页 24 · PDF 29](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=29>)

> 眾人皆有餘，而我獨若遺。

「眾人皆有餘」，王弼说众人「無不有懷有志，盈溢胸心」。「我獨若遺」下注说廓然无为无欲，看起来像有所遗失。下文「眾人皆有以」又讲人人欲有所施用。两处都先指明「眾人」，再说「我獨」如何。

**形式逻辑**　人称与量词

P 篇中所说的人 · s 自称我者 · C 属于这里的众人 · H 有怀有志 · A 有余 · V 无为无欲 · L 若有所失

~~~text
∀ (P : 𝒰) (s : P) (C H A V L : P ⟶ Prop), (∀ p, C(p) ⟶ H(p)) ⟶ (∀ p, H(p) ⟶
A(p)) ⟶ (V(s)) ⟶ (V(s) ⟶ L(s)) ⟶ (∀ p, C(p) ⟶ A(p)) ∧ L(s)
~~~

**回译**　若这里的众人皆有怀有志，充溢于心便是所说的有余，而我无为无欲、由此看来若有所失，则可并说众人皆有余、我独若遗。

**范围与前提**　「皆」随「眾人」限定范围，「我獨」另标说话者。「若遺」只记表现在外的样子，未由此断言有所丧失。

[Lean 4 · whatTheCrowdHolds](../../corpus/chapters/Daodejing.lean#L185-L191)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem whatTheCrowdHolds (P : Type) (s : P) (C H A V L : P → Prop)
    (crowd : ∀ p, (C p) → (H p))
    (full : ∀ p, (H p) → (A p))
    (speaker : (V s))
    (seems : (V s) → (L s)) :
    (∀ p, (C p) → (A p)) ∧ (L s) := by
  exact ⟨fun p h => full p (crowd p h), seems speaker⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-021

**恍惚之中有象有物与「以此知之」**

《道德經》 · [王弼本 · 第二十一章](<https://zh.wikisource.org/w/index.php?oldid=14096719#二十一章>) · [文求堂本章题 · 原页 27 · PDF 32](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=32>)

> 惚兮恍兮，其中有象；恍兮惚兮，其中有物。

王弼合释两个「其中有」，写「萬物以始以成，而不知其所以然」。到「其中有精」，又说「然而萬物由之，其可得見，以定其真」。最后「吾何以知眾甫之狀哉？以此。」注以众甫为物之始。万物由之而成与观者由所见推知物始，知的主语已经变了。

**形式逻辑**　经注合读

X 所成的万物 · F 由之而成 · V 所成可见 · K 该物自知其所以然 · A 观者知万物之始

~~~text
∀ (X : 𝒰) (F V K : X ⟶ Prop) (A : Prop), (∃ x, F(x)) ⟶ (∀ x, F(x) ⟶ V(x) ∧ ¬
K(x)) ⟶ ((∃ x, F(x) ∧ V(x)) ⟶ A) ⟶ A ∧ ∃ x, F(x) ∧ ¬ K(x)
~~~

**回译**　若已有物由此而成，所成可见而物自身不知其所以然，且据王注以可见的所成验其所由，则观者得以知物始，同时有所成之物不自知其所由。

**范围与前提**　把「其可得見」读为所成万物可见。以有可见之物为知物始的证据，是对「以此」的压缩解释。文求堂本原页二七先写其中有物，后写其中有象，此处随录文，依合注疏通。

[Lean 4 · whatTheCompletedReveal](../../corpus/chapters/Daodejing.lean#L194-L201)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem whatTheCompletedReveal (X : Type) (F V K : X → Prop) (A : Prop)
    (finished : ∃ x, (F x))
    (objects : ∀ x, (F x) → (V x) ∧ ¬ (K x))
    (evidence : (∃ x, (F x) ∧ (V x)) → A) :
    A ∧ ∃ x, (F x) ∧ ¬ (K x) := by
  obtain ⟨x, h⟩ := finished
  obtain ⟨v, k⟩ := objects x h
  exact ⟨evidence ⟨x, h, v⟩, x, h, k⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-022

**不自见与不自伐**

《道德經》 · [王弼本 · 第二十二章](<https://zh.wikisource.org/w/index.php?oldid=14096719#二十二章>) · [文求堂本章题 · 原页 29 · PDF 34](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=34>)

> 不自見故明，不自是故彰，不自伐故有功，不自矜故長。

王弼在「曲則全」下注「不自見其明則全也」，在「窪則盈」下注「不自伐則其功有也」。经文到抱一之后才明说不自见、不自伐等四项。这里从明和有功各取一项，与二十四章自伐的后果相接。

**形式逻辑**　并列推论

P 人 · S 自见，显己 · M 明 · B 自伐，夸功 · G 有功

~~~text
∀ (P : 𝒰) (S M B G : P ⟶ Prop), (∀ p, ¬ S(p) ⟶ M(p)) ⟶ (∀ p, ¬ B(p) ⟶ G(p)) ⟶ ∀
p, ¬ S(p) ∧ ¬ B(p) ⟶ M(p) ∧ G(p)
~~~

**回译**　若不自见者明，不自伐者有功，则对任一兼具这两种做法者，可同时推出明与有功。

**范围与前提**　把两组「故」读作对这里所论之人均适用的条件句。若只具备其中一项，本条证明只能取得相应的一项结果。

[Lean 4 · noDisplayNoBoasting](../../corpus/chapters/Daodejing.lean#L204-L208)　无公理依赖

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

「飄風不終朝，驟雨不終日」之后，经文追问「孰為此者？天地。」天地尚不能使这种骤起的势头持久，才接着说何况人。三十章注说武力暴兴时，王弼又明引这两个例子。

**形式逻辑**　举重明轻

X 同类的暴疾之举 · V 属暴疾 · N 天地能使之持久 · H 人能使之持久

~~~text
∀ (X : 𝒰) (V N H : X ⟶ Prop), (∀ x, V(x) ⟶ ¬ N(x)) ⟶ (∀ x, V(x) ⟶ H(x) ⟶ N(x)) ⟶
¬ ∃ x, V(x) ∧ H(x)
~~~

**回译**　若天地不能使任何暴疾之举持久，且在此类事上人所能久者天地亦能久，则不存在人能使之持久的暴疾之举。

**范围与前提**　由两个气象例子概括为这类作用天地皆不能久，是读入的类推。又补明若人能持久，天地也能这一比较前提。

用于　[DDJ-030 · 以兵取强的持久性](#ddj-030)

[Lean 4 · stormAndHumanLimit](../../corpus/chapters/Daodejing.lean#L211-L216)　无公理依赖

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

**有功以后自伐**

《道德經》 · [王弼本 · 第二十四章](<https://zh.wikisource.org/w/index.php?oldid=14096719#二十四章>) · [文求堂本章题 · 原页 32 · PDF 37](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=37>)

> 自見者不明，自是者不彰，自伐者無功，自矜者不長。

二十二章说「不自伐故有功」。这一章说「自伐者無功」。王弼特意在自伐之前补出「本雖有功」，又用盛馔之余说明本可美者如今反成赘累。原有其功和自伐后的评价，须分两处记。

**形式逻辑**　注文的先后

P 受评者 · T 评价其功的时机 · G(p,t) 此时此人有功 · B(p,t) 此时此人自伐 · p 所举之人 · a 原有功时 · b 自伐时

~~~text
∀ (P T : 𝒰) (G B : P ⟶ T ⟶ Prop) (p : P) (a b : T), (G(p,a)) ⟶ (B(p,b)) ⟶ (∀ x
t, B(x,t) ⟶ ¬ G(x,t)) ⟶ G(p,a) ∧ ¬ G(p,b) ∧ a ≠ b
~~~

**回译**　若所举之人原有其功，后来又自伐，且自伐时便不能称有功，则原有功、自伐时无功这两项评价可以分记，其所对应的时机必有别。

**范围与前提**　「本」字提供先后。式中只从同人在两处所得评价不同推出时机有别。经注没有交代后来如何重新评价他。

[Lean 4 · creditBeforeBoasting](../../corpus/chapters/Daodejing.lean#L219-L224)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem creditBeforeBoasting (P T : Type) (G B : P → T → Prop) (p : P) (a b : T)
    (credit : (G p a))
    (boast : (B p b))
    (after : ∀ x t, (B x t) → ¬ (G x t)) :
    (G p a) ∧ ¬ (G p b) ∧ a ≠ b := by
  exact ⟨credit, after p b boast, fun e => after p b boast (e ▸ credit)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-025

**定形之名与「字之曰道」**

《道德經》 · [王弼本 · 第二十五章](<https://zh.wikisource.org/w/index.php?oldid=14096719#二十五章>) · [文求堂本章题 · 原页 32 · PDF 37](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=37>)

> 吾不知其名，字之曰道，強為之名曰大。

先有「有物混成」，继以周行而不殆、可以为天下母，才说「吾不知其名」。王弼分说「名以定形，字以稱可言」，混成无形，万物又无不由之而成，取由字之义便可字之曰道。「強為之名曰大」下，王弼又说明若定在大上，便有所系、有所分。

**形式逻辑**　命名根据

X 所称之物 · N 称谓 · d 混成者 · a 道字 · F 有形可定 · M(x,n) 以 n 定 x 之形而名之 · Z(x,n) 以 n 为 x 之字

~~~text
∀ (X N : 𝒰) (d : X) (a : N) (F : X ⟶ Prop) (M Z : X ⟶ N ⟶ Prop), (∀ x n, M(x,n)
⟶ F(x)) ⟶ (¬ F(d)) ⟶ (Z(d,a)) ⟶ (∃ n, Z(d,n)) ∧ ¬ (∃ n, M(d,n))
~~~

**回译**　若依形定名须有形可定，混成者无形，又已字之曰道，则它有所字而无从依形定名。

**范围与前提**　取王弼在本章对名与字的解释。M 限于定形之名，末句「強為」的大字另有语气。

[Lean 4 · formAndStyle](../../corpus/chapters/Daodejing.lean#L227-L234)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem formAndStyle (X N : Type) (d : X) (a : N) (F : X → Prop) (M Z : X → N → Prop)
    (name : ∀ x n, (M x n) → (F x))
    (formless : ¬ (F d))
    (style : (Z d a)) :
    (∃ n, (Z d n)) ∧ ¬ (∃ n, (M d n)) := by
  refine ⟨⟨a, style⟩, ?_⟩
  rintro ⟨n, m⟩
  exact formless (name d n m)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-026

**万乘之主的根本与君位**

《道德經》 · [王弼本 · 第二十六章](<https://zh.wikisource.org/w/index.php?oldid=14096719#二十六章>) · [文求堂本章题 · 原页 36 · PDF 41](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=41>)

> 輕則失本，躁則失君。

静为躁君，圣人终日行不离辎重。经文从行者有所依重说到万乘之主轻身。王弼释失本为丧身，失君为失去君位，两层后果分别接轻和躁。陆德明《老子道經音義》在「輕則失本」下注「河上作臣」，此处依王注所释本字。

**形式逻辑**　必要条件

L 主轻其身 · A 躁动 · B 丧其身 · R 失其君位

~~~text
∀ (L A B R : Prop), (L ⟶ B) ⟶ (A ⟶ R) ⟶ ¬ (B ∨ R) ⟶ ¬ L ∧ ¬ A
~~~

**回译**　若轻会丧身，躁会失位，则主能避免丧身和失位时，必既不轻身也不躁动。

**范围与前提**　「則」字按单向条件处理。要保全身与位，两种足以招致丧失的举动都须免去。

[Lean 4 · rulerAndFoundation](../../corpus/chapters/Daodejing.lean#L237-L241)　无公理依赖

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

**善救人、无弃人与第三章的三项做法**

《道德經》 · [王弼本 · 第二十七章](<https://zh.wikisource.org/w/index.php?oldid=14096719#二十七章>) · [文求堂本章题 · 原页 37 · PDF 42](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=42>)

> 是以聖人常善救人，故無棄人

王弼以「因物之性」合说前面五种善。到善救人，先讲不立形名以检物，不预先拣出不肖者而弃之。注再重述第三章不尚贤、不贵难得之货、不见可欲三句，接着说「常使民心無欲無惑，則無棄人矣」。这里分列三项做法所及的行为和最后指明的心志。

**形式逻辑**　注文引经

P 百姓 · H 尚贤 · V 贵货 · D 显示可欲 · C 争名 · T 因货而盗 · L 心乱 · W 有欲 · M 有惑 · A 遭弃

~~~text
∀ (P : 𝒰) (H V D : Prop) (C T L W M A : P ⟶ Prop), (¬ H ⟶ ∀ p, ¬ C(p)) ⟶ (¬ V ⟶
∀ p, ¬ T(p)) ⟶ (¬ D ⟶ ∀ p, ¬ L(p)) ⟶ ((∀ p, ¬ W(p) ∧ ¬ M(p)) ⟶ ¬ (∃ p, A(p))) ⟶
¬ H ⟶ ¬ V ⟶ ¬ D ⟶ (∀ p, ¬ W(p) ∧ ¬ M(p)) ⟶ ¬ (∃ p, C(p) ∨ T(p)) ∧ (∀ p, ¬ L(p))
∧ ¬ (∃ p, A(p))
~~~

**回译**　依第三章前两句，不尚贤、不贵货可得无人因名而争或因货而盗。不见可欲则民心不乱。若再如注所说常使民心无欲无惑，便有无弃人一项。

**范围与前提**　无欲无惑是注里另说的条件。章末资字下注，录文作「以善棄不善也」，文求堂本原页三八多「不」字。此式取前段善救人注。

调用　[DDJ-003 · 尚贤、贵货各自牵动的行为](#ddj-003)

[Lean 4 · heartsAndConduct](../../corpus/chapters/Daodejing.lean#L244-L251)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem heartsAndConduct (P : Type) (H V D : Prop) (C T L W M A : P → Prop)
    (fame : ¬ H → ∀ p, ¬ (C p))
    (goods : ¬ V → ∀ p, ¬ (T p))
    (display : ¬ D → ∀ p, ¬ (L p))
    (rescue : (∀ p, ¬ (W p) ∧ ¬ (M p)) → ¬ (∃ p, (A p))) :
    ¬ H → ¬ V → ¬ D → (∀ p, ¬ (W p) ∧ ¬ (M p)) → ¬ (∃ p, (C p) ∨ (T p)) ∧ (∀ p, ¬ (L p)) ∧ ¬ (∃ p, (A p)) := by
  intro h v d heart
  exact ⟨removeTwoOccasions P H V C T fame goods h v, display d, rescue heart⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-095

**善闭与关楗**

《道德經》 · [王弼本 · 第二十七章 · 经文](<https://zh.wikisource.org/w/index.php?oldid=14096719#二十七章>) · [文求堂本章题 · 原页 37 · PDF 42](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=42>)

> 善閉無關楗而不可開，善結無繩約而不可解。

「无关楗」说所用的装置，「不可开」说闭合后的情形。王弼将善闭与善结合在一起解释，指出顺物之性也能达到这样的效果。

**形式逻辑**　例证检验

X 闭合的情形 · S 善闭 · B 设有关楗 · O 可以开启

~~~text
∀ (X : 𝒰) (S B O : X ⟶ Prop), (∃ x, S(x)) ⟶ (∀ x, S(x) ⟶ ¬ B(x)) ⟶ (∀ x, S(x) ⟶
¬ O(x)) ⟶ ¬ (∀ x, ¬ O(x) ⟶ B(x)) ∧ ¬ (∀ x, ¬ B(x) ⟶ O(x))
~~~

**回译**　若有善闭之例，凡善闭都不用关楗而又不可开，那么不能说不可开的必设关楗，也不能说无关楗的都可以开。

**范围与前提**　只取闭合一例。把是否可能开启作为整项谓词。即使眼下无人开门，也未必满足不可开。例证的存在单列为条件。

[Lean 4 · closureWithoutBar](../../corpus/chapters/Daodejing.lean#L883-L889)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem closureWithoutBar :
    ∀ (X : Type) (S B O : X → Prop), (∃ x, S x) → (∀ x, S x → ¬ B x) →
    (∀ x, S x → ¬ O x) → ¬ (∀ x, ¬ O x → B x) ∧ ¬ (∀ x, ¬ B x → O x) := by
  intro X S B O existsGood unbarred secure
  obtain ⟨x,h⟩ := existsGood
  exact ⟨fun all => unbarred x h (all x (secure x h)),
    fun all => secure x h (all x (unbarred x h))⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-096

**善人为师，不善人为资**

《道德經》 · [王弼本 · 第二十七章 · 经文](<https://zh.wikisource.org/w/index.php?oldid=14096719#二十七章>) · [文求堂本章题 · 原页 37 · PDF 42](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=42>)

> 不善人者，善人之資。

先说善人是不善人的师，再说不善人是善人的资。「资」依王弼「取也」，下句「不贵其师，不爱其资」便分别落在这两个人身上。

**形式逻辑**　关系重构

P 人 · G 善 · U 不善 · T(p,q) p 是 q 的师 · R(q,p) q 是 p 的资

~~~text
∀ (P : 𝒰) (G U : P ⟶ Prop) (T R : P ⟶ P ⟶ Prop), (∀ p, G(p) ⟶ ¬ U(p)) ⟶ (∀ p q,
G(p) ⟶ U(q) ⟶ T(p,q)) ⟶ (∀ p q, G(p) ⟶ U(q) ⟶ R(q,p)) ⟶ (∃ p, G(p)) ⟶ (∃ q,
U(q)) ⟶ ∃ p q, G(p) ∧ U(q) ∧ p ≠ q ∧ T(p,q) ∧ R(q,p)
~~~

**回译**　若善与不善在这里不相兼，任一善人都是每一不善人的师，任一不善人也都是每一善人的资，又确有善人和不善人，就有相异的两人，善人是该不善人的师，该不善人是这位善人的资。

**范围与前提**　在同一场合及同一评价下读善与不善，明列互斥及各有实例的条件。师、资各写成一种关系，交换人名时还须更换关系词。

[Lean 4 · teacherAndResource](../../corpus/chapters/Daodejing.lean#L892-L899)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem teacherAndResource :
    ∀ (P : Type) (G U : P → Prop) (T R : P → P → Prop),
    (∀ p, G p → ¬ U p) → (∀ p q, G p → U q → T p q) → (∀ p q, G p → U q → R q p) →
    (∃ p, G p) → (∃ q, U q) → ∃ p q, G p ∧ U q ∧ p ≠ q ∧ T p q ∧ R q p := by
  intro P G U T R distinct teach take one other
  obtain ⟨p,g⟩ := one
  obtain ⟨q,u⟩ := other
  exact ⟨p,q,g,u,fun eq => distinct q (eq ▸ g) u,teach p q g u,take p q g u⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-028

**谿、式、谷与三次复归**

《道德經》 · [王弼本 · 第二十八章](<https://zh.wikisource.org/w/index.php?oldid=14096719#二十八章>) · [文求堂本章题 · 原页 39 · PDF 44](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=44>)

> 知其雄，守其雌，為天下谿。為天下谿，常德不離，復歸於嬰兒。

「知其雄，守其雌」以下两段接写「知其白，守其黑，為天下式」「知其榮，守其辱，為天下谷」。三段的常德分别是不离、不忒、乃足，复归处也分别是婴儿、无极、朴。王弼合说三者之后，又从朴散为器说到百行与殊类。

**形式逻辑**　并列推论

X 章中三种知守之行 · a 知雄守雌 · b 知白守黑 · c 知荣守辱 · R 谿 · S 式 · V 谷 · D 不离 · T 不忒 · F 乃足 · I 归婴儿 · U 归无极 · P 归朴

~~~text
∀ (X : 𝒰) (a b c : X) (R S V D T F I U P : X ⟶ Prop), (R(a) ∧ S(b) ∧ V(c)) ⟶ (∀
x, R(x) ⟶ D(x) ∧ I(x)) ⟶ (∀ x, S(x) ⟶ T(x) ∧ U(x)) ⟶ (∀ x, V(x) ⟶ F(x) ∧ P(x)) ⟶
(D(a) ∧ I(a)) ∧ (T(b) ∧ U(b)) ∧ (F(c) ∧ P(c))
~~~

**回译**　若三种知守之行分别使人为天下谿、式、谷，并各有经文所说的两项结果，则知雄守雌有常德不离、复归婴儿，知白守黑有常德不忒、复归无极，知荣守辱有常德乃足、复归朴。

**范围与前提**　把每种知守合记一项，令常德如何与复归何处并列。三种做法可以施于同一个人。

[Lean 4 · threeReturns](../../corpus/chapters/Daodejing.lean#L254-L260)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem threeReturns (X : Type) (a b c : X) (R S V D T F I U P : X → Prop)
    (three : (R a) ∧ (S b) ∧ (V c))
    (brook : ∀ x, (R x) → (D x) ∧ (I x))
    (pattern : ∀ x, (S x) → (T x) ∧ (U x))
    (valley : ∀ x, (V x) → (F x) ∧ (P x)) :
    ((D a) ∧ (I a)) ∧ ((T b) ∧ (U b)) ∧ ((F c) ∧ (P c)) := by
  exact ⟨brook a three.1, pattern b three.2.1, valley c three.2.2⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-029

**为之与执之各失其所求**

《道德經》 · [王弼本 · 第二十九章](<https://zh.wikisource.org/w/index.php?oldid=14096719#二十九章>) · [文求堂本章题 · 原页 40 · PDF 45](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=45>)

> 為者敗之，執者失之。

经文前有「天下神器，不可為也」。王弼说神无形无方，器为合成，天下「無形以合」。物有常性，自造为之便败。物有往来，固执不放便失。以下再列物或行或随、或强或羸，使往来的意思更为具体。

**形式逻辑**　分类推论

X 对待天下的做法 · F 强造 · G 固执不放 · B 败坏之 · L 失去之 · A 达成所求而保有之

~~~text
∀ (X : 𝒰) (F G B L A : X ⟶ Prop), (∀ x, F(x) ⟶ B(x)) ⟶ (∀ x, G(x) ⟶ L(x)) ⟶ (∀
x, A(x) ⟶ ¬ B(x) ∧ ¬ L(x)) ⟶ ¬ ∃ x, A(x) ∧ (F(x) ∨ G(x))
~~~

**回译**　若强造则败，固执则失，且达成并保有须同时免于两者，就没有一种能达成并保有而又采取强造或固执的做法。

**范围与前提**　把所求具体定为既无败坏也无丧失。证明只排除强造或固执可实现此一目标，尚未给出实现它的做法。

[Lean 4 · forcingAndHolding](../../corpus/chapters/Daodejing.lean#L263-L270)　无公理依赖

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

「其事好還」，注取还反无为。善用师者求果，果字训济，所求仅在济难。若遂恃其果而以兵取强，便是章末注文所说「壯，武力暴興」。王弼在此明引「飄風不終朝，驟雨不終日」，用二十三章的例子说明这样的势头不能久。

**形式逻辑**　注疏类推

X 举动 · V 暴疾 · N 天地能使之持久 · H 人能使之持久 · B 以兵力骤然称强

~~~text
∀ (X : 𝒰) (V N H B : X ⟶ Prop), (∀ x, V(x) ⟶ ¬ N(x)) ⟶ (∀ x, V(x) ⟶ H(x) ⟶ N(x))
⟶ (∀ x, B(x) ⟶ V(x)) ⟶ ∀ x, B(x) ⟶ ¬ H(x)
~~~

**回译**　若天地不能使暴疾之举持久，人凡能使此类事持久则天地也能，且以兵暴兴属此类，则凡以兵暴兴，人皆不能使之持久。

**范围与前提**　需要接受二十三章的类推和以兵暴兴属于暴疾的归类。只取「早已」中不能持久的一面。由壮转老和失道等判断仍有各自的理由。

调用　[DDJ-023 · 从风雨之不久推及人事](#ddj-023)

[Lean 4 · forceAsStorm](../../corpus/chapters/Daodejing.lean#L273-L279)　无公理依赖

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

本章在所据录文中无随句注文。「勝而不美」之后把美其胜者说成乐杀人，才有不得志于天下的断语。后半章逐项分吉凶左右，偏将军居左，上将军居右，最后以哀悲泣之、战胜以丧礼处之说明胜后怎样行礼。

**形式逻辑**　条件推论

P 论及战胜的人 · G 以战胜为美 · J 乐杀人 · A 可以得志于天下

~~~text
∀ (P : 𝒰) (G J A : P ⟶ Prop), (∀ p, G(p) ⟶ J(p)) ⟶ (∀ p, J(p) ⟶ ¬ A(p)) ⟶ (∀ p,
A(p) ⟶ ¬ G(p)) ∧ ¬ (∃ p, G(p) ∧ A(p))
~~~

**回译**　若美其胜者乐杀人，乐杀人者不可以得志于天下，则凡可以得志于天下者皆不以此胜为美，也无人同时美其胜且可以得志于天下。

**范围与前提**　「可以」保存在 A 中。只由以战胜为美启动推论，单有战胜这一事实并未满足 G。

[Lean 4 · gloryAfterVictory](../../corpus/chapters/Daodejing.lean#L282-L287)　无公理依赖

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

**立官长以后的知止**

《道德經》 · [王弼本 · 第三十二章](<https://zh.wikisource.org/w/index.php?oldid=14096719#三十二章>) · [文求堂本章题 · 原页 43 · PDF 48](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=48>)

> 始制有名，名亦既有，夫亦將知止，知止所以不殆。

王弼释「始制」为朴散开始设立官长之时。官长既立，须有名分以定尊卑。注又说「過此以往，將爭錐刀之末」，若事事任名号物，便失治之母。此处先说明名分何时已有其用，再说名分既有所定时该知止。

**形式逻辑**　名分与条件

X 立制的情形 · B 开始立官长 · N 已立名分 · O 应知止 · K 实际知止 · D 有殆

~~~text
∀ (X : 𝒰) (B N O K D : X ⟶ Prop), (∀ x, B(x) ⟶ N(x)) ⟶ (∀ x, N(x) ⟶ O(x)) ⟶ (∀
x, K(x) ⟶ ¬ D(x)) ⟶ ∀ x, B(x) ⟶ N(x) ∧ O(x) ∧ (K(x) ⟶ ¬ D(x))
~~~

**回译**　若立官长时已立名分，既有名分便应知止，实际知止便能免殆，则立官长时已有名分，也已有知止的要求。一旦行之便能免殆。

**范围与前提**　把「始制有名」读为官长名分已立的情形。O 记当行之事，K 另记实行。由知止到不殆只给充分条件。

[Lean 4 · officeAndStopping](../../corpus/chapters/Daodejing.lean#L290-L297)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem officeAndStopping (X : Type) (B N O K D : X → Prop)
    (offices : ∀ x, (B x) → (N x))
    (limit : ∀ x, (N x) → (O x))
    (safety : ∀ x, (K x) → ¬ (D x)) :
    ∀ x, (B x) → (N x) ∧ (O x) ∧ ((K x) → ¬ (D x)) := by
  intro x b
  have n := offices x b
  exact ⟨n, limit x n, safety x⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-033

**知人、自知与量力而行**

《道德經》 · [王弼本 · 第三十三章](<https://zh.wikisource.org/w/index.php?oldid=14096719#三十三章>) · [文求堂本章题 · 原页 45 · PDF 50](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=50>)

> 知人者智，自知者明。

王弼说知人者「智而已矣」，自知则超乎智。接着说胜人、自胜，又从用智、用力于人回到用之于己。下文「不失其所者久」，王弼特别补出「以明自察，量力而行」。开头说的明，到这里能解释不失其所的缘故。

**形式逻辑**　注文的理由

P 人 · K(p,q) p 知 q · W 智 · M 明 · A 量力而行 · S 不失其所 · L 久

~~~text
∀ (P : 𝒰) (K : P ⟶ P ⟶ Prop) (W M A S L : P ⟶ Prop), (∀ p q, p ≠ q ⟶ K(p,q) ⟶
W(p)) ⟶ (∀ p, K(p,p) ⟶ M(p)) ⟶ (∀ p, M(p) ⟶ A(p) ⟶ S(p)) ⟶ (∀ p, S(p) ⟶ L(p)) ⟶
∀ p, ((∃ q, p ≠ q ∧ K(p,q)) ⟶ W(p)) ∧ (K(p,p) ⟶ A(p) ⟶ M(p) ∧ S(p) ∧ L(p))
~~~

**回译**　依前两句，知他人可称智，自知可称明。若又以自察之明量力而行能不失其所，不失其所能久，则自知且量力而行者有明、不失其所并能久。

**范围与前提**　用知者与所知者相同来写「自」。知人一项取知一位他人为例。自察之明须同量力而行合用，才能沿此处的解释走到久。

[Lean 4 · knowingAndMeasuringOneself](../../corpus/chapters/Daodejing.lean#L300-L313)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem knowingAndMeasuringOneself (P : Type) (K : P → P → Prop) (W M A S L : P → Prop)
    (others : ∀ p q, p ≠ q → (K p q) → (W p))
    (self : ∀ p, (K p p) → (M p))
    (measure : ∀ p, (M p) → (A p) → (S p))
    (endure : ∀ p, (S p) → (L p)) :
    ∀ p, ((∃ q, p ≠ q ∧ (K p q)) → (W p)) ∧ ((K p p) → (A p) → (M p) ∧ (S p) ∧ (L p)) := by
  intro p
  constructor
  · rintro ⟨q, ne, h⟩
    exact others p q ne h
  · intro k a
    have m := self p k
    have s := measure p m a
    exact ⟨m, s, endure p s⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-034

**道之可名于小与可名为大**

《道德經》 · [王弼本 · 第三十四章](<https://zh.wikisource.org/w/index.php?oldid=14096719#三十四章>) · [文求堂本章题 · 原页 46 · PDF 51](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=51>)

> 衣養萬物而不為主，常無欲，可名於小；萬物歸焉而不為主，可名為大。

两次「不為主」各有上下文。写衣养时，王弼说「天下常無欲之時，萬物各得其所，若道無施於物」，因而名小。再看万物都归之以生，还不为主，却又可名大。两处各把万物怎样生养放在称谓之前。

**形式逻辑**　注文的命名根据

X 万物 · N 道衣养该物 · R 该物归道 · M 道为该物之主 · P 该物各得其所 · Q 天下常无欲 · S 可名小 · G 可名大

~~~text
∀ (X : 𝒰) (N R M P : X ⟶ Prop) (Q S G : Prop), (∀ x, N(x) ∧ R(x) ∧ ¬ M(x)) ⟶ (Q
⟶ ∀ x, P(x)) ⟶ ((∀ x, N(x) ∧ ¬ M(x) ∧ P(x)) ⟶ S) ⟶ ((∀ x, R(x) ∧ ¬ M(x)) ⟶ G) ⟶
Q ⟶ S ∧ G
~~~

**回译**　若道衣养万物，万物皆归之，道亦不为主，则在天下常无欲而万物各得其所时，依注既可从衣养而若无所施称小，又可从万物归之以生称大。

**范围与前提**　「常無欲」依王注系于天下。以衣养而不主、各得其所合写「若道無施於物」。两个名各取一重根据。

[Lean 4 · greatAndSmallWithoutMastery](../../corpus/chapters/Daodejing.lean#L316-L324)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem greatAndSmallWithoutMastery (X : Type) (N R M P : X → Prop) (Q S G : Prop)
    (care : ∀ x, (N x) ∧ (R x) ∧ ¬ (M x))
    (accord : Q → ∀ x, (P x))
    (small : (∀ x, (N x) ∧ ¬ (M x) ∧ (P x)) → S)
    (great : (∀ x, (R x) ∧ ¬ (M x)) → G) :
    Q → S ∧ G := by
  intro q
  exact ⟨small (fun x => ⟨(care x).1, (care x).2.2, accord q x⟩),
         great (fun x => ⟨(care x).2.1, (care x).2.2⟩)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-035

**过客停步与道之用不尽**

《道德經》 · [王弼本 · 第三十五章](<https://zh.wikisource.org/w/index.php?oldid=14096719#三十五章>) · [文求堂本章题 · 原页 47 · PDF 52](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=52>)

> 視之不足見，聽之不足聞，用之不足既。

过客为乐与饵而止，王弼注重它们「應時感悅人心」。道之出口则淡乎无味，视不足悦目，听不足娱耳。末句用之不足既，注作「用之不可窮極也」。三处「不足」中，前两处说耳目无即时之悦，后一处说用总不能尽。

**形式逻辑**　经注合读

X 所说之物 · d 道 · T 出言淡乎无味 · V 足以悦目 · H 足以娱耳 · U 用之不尽

~~~text
∀ (X : 𝒰) (d : X) (T V H U : X ⟶ Prop), (T(d)) ⟶ (T(d) ⟶ ¬ V(d) ∧ ¬ H(d)) ⟶
(U(d)) ⟶ ∃ x, T(x) ∧ ¬ V(x) ∧ ¬ H(x) ∧ U(x)
~~~

**回译**　若道之出言淡然，在王注所说的意思下不足以悦目娱耳，而用又不可穷尽，便有同一例兼具味淡、视听不足以悦人、用之不尽三层。

**范围与前提**　从淡讲到不足悦目娱耳只限本章说的道。「用之不足既」是经文另给的一句，未由味淡直接推出。

[Lean 4 · tasteAndLastingUse](../../corpus/chapters/Daodejing.lean#L327-L332)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem tasteAndLastingUse (X : Type) (d : X) (T V H U : X → Prop)
    (plain : (T d))
    (senses : (T d) → ¬ (V d) ∧ ¬ (H d))
    (lasting : (U d)) :
    ∃ x, (T x) ∧ ¬ (V x) ∧ ¬ (H x) ∧ (U x) := by
  exact ⟨d, plain, (senses plain).1, (senses plain).2, lasting⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-036

**足其张，复求而众歙之**

《道德經》 · [王弼本 · 第三十六章](<https://zh.wikisource.org/w/index.php?oldid=14096719#三十六章>) · [文求堂本章题 · 原页 48 · PDF 53](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=53>)

> 將欲歙之，必固張之

经文先说「將欲歙之，必固張之」。王弼把四组话系在去暴乱上，又把第一组往后说了几步，「足其張，令之足，而又求其張，則眾所歙也」。所求已经满足，仍要求张，才轮到众人出而歙之。

**形式逻辑**　注文的过程

E 依此法处置强梁的事例 · W 将欲歙之 · G 先足其张 · F 求张者已足 · R 已足后又求张 · C 众人敛之

~~~text
∀ (E : 𝒰) (W G F R C : E ⟶ Prop), (∀ e, W(e) ⟶ G(e)) ⟶ (∀ e, G(e) ⟶ F(e)) ⟶ (∀
e, F(e) ⟶ R(e) ⟶ C(e)) ⟶ ∀ e, W(e) ⟶ G(e) ∧ F(e) ∧ (R(e) ⟶ C(e))
~~~

**回译**　依经注所说的做法，将欲歙之则先足其张，使求张者已足。此后若他又求张，就有众人起来敛之。

**范围与前提**　「必固張之」限于确实按这套做法行事的场合。欲歙者、求张者、众人三者的行动按各自的动词分别记。又求是接到众歙前的附加条件。

[Lean 4 · enoughAndStillSeeking](../../corpus/chapters/Daodejing.lean#L335-L343)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem enoughAndStillSeeking (E : Type) (W G F R C : E → Prop)
    (first : ∀ e, (W e) → (G e))
    (enough : ∀ e, (G e) → (F e))
    (people : ∀ e, (F e) → (R e) → (C e)) :
    ∀ e, (W e) → (G e) ∧ (F e) ∧ ((R e) → (C e)) := by
  intro e w
  have g := first e w
  have f := enough e g
  exact ⟨g, f, people e f⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-037

**自化之后欲作的分支**

《道德經》 · [王弼本 · 第三十七章](<https://zh.wikisource.org/w/index.php?oldid=14096719#三十七章>) · [文求堂本章题 · 原页 49 · PDF 54](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=54>)

> 侯王若能守之，萬物將自化。化而欲作，吾將鎮之以無名之樸。

「侯王若能守之」先接「萬物將自化」，随后才说「化而欲作」。因此欲作时镇之以无名之朴，是自化以后才出现的一种处置。王弼释镇之为不为主，释无欲为无欲竞。末句由不欲以静说到天下自定。

**形式逻辑**　分支推论

K 侯王守道 · T 万物自化 · D 化而欲作 · R 吾以朴镇之 · Q 无欲 · S 静 · A 天下自定

~~~text
∀ (K T D R Q S A : Prop), (K ⟶ T) ⟶ (T ∧ D ⟶ R) ⟶ (R ⟶ Q) ⟶ (Q ⟶ S) ⟶ (S ⟶ A) ⟶
K ⟶ T ∧ (D ⟶ R ∧ A)
~~~

**回译**　若守道引出自化，自化而欲作则吾以朴镇之，镇之则无欲，无欲则静，静则自定，那么侯王守道可推出万物自化，并且此后若欲作，就会有镇之与天下自定。

**范围与前提**　把「將」作为所叙进程中会落实的承诺或预期。无欲引静依「不欲以靜」拆出。只在欲作的分支证明后续结果，未设自化必生欲。

[Lean 4 · desireAfterTransformation](../../corpus/chapters/Daodejing.lean#L346-L358)　无公理依赖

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

**上德之人有德而无德名**

《道德經》 · [王弼本 · 第三十八章](<https://zh.wikisource.org/w/index.php?oldid=14096719#三十八章>) · [文求堂本章题 · 原页 51 · PDF 56](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=56>)

> 上德不德，是以有德；下德不失德，是以無德。

王弼训德为得。说「上德不德」，他先写「不德其德，無執無用」，再说「不求而得，不為而成，故雖有德而無德名也」。下德则求而得、为而成，立善治物，遂有德名。此处顺着上德一支，分开不德其德、有德、有德名。

**形式逻辑**　注文的理由

P 人 · H 居上德 · T 执己之德 · V 有德 · F 不求而得、不为而成 · N 有德名

~~~text
∀ (P : 𝒰) (H T V F N : P ⟶ Prop), (∀ p, H(p) ⟶ ¬ T(p)) ⟶ (∀ p, H(p) ⟶ ¬ T(p) ⟶
V(p) ∧ F(p)) ⟶ (∀ p, H(p) ⟶ F(p) ⟶ ¬ N(p)) ⟶ ∀ p, H(p) ⟶ ¬ T(p) ∧ V(p) ∧ ¬ N(p)
~~~

**回译**　若上德者不执己德，由此能有德而不求自得、不为自成，且如此便无德名，则上德者不执其德，有德而无德名。

**范围与前提**　T 取注文「無執」一义。只对上德者写出这层关系。下德的德名来自立善以治物，另有来路。

[Lean 4 · upperVirtueWithoutAName](../../corpus/chapters/Daodejing.lean#L361-L369)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem upperVirtueWithoutAName (P : Type) (H T V F N : P → Prop)
    (free : ∀ p, (H p) → ¬ (T p))
    (virtue : ∀ p, (H p) → ¬ (T p) → (V p) ∧ (F p))
    (unnamed : ∀ p, (H p) → (F p) → ¬ (N p)) :
    ∀ p, (H p) → ¬ (T p) ∧ (V p) ∧ ¬ (N p) := by
  intro p h
  have t := free p h
  obtain ⟨v, f⟩ := virtue p h t
  exact ⟨t, v, unnamed p h f⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-097

**上仁的「为之」与「无以为」**

《道德經》 · [王弼本 · 第三十八章 · 经文](<https://zh.wikisource.org/w/index.php?oldid=14096719#三十八章>) · [文求堂本章题 · 原页 51 · PDF 56](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=56>)

> 上仁為之而無以為，上義為之而有以為。

王弼以「無所偏為」释无以为。上仁虽博施，却无所偏私。到上义「忿枉祐直，助彼攻此」，所助所攻各有特定对象。这样读，上仁所做的事及其所向须分开说。

**形式逻辑**　名义辨析

X 行事方式 · D 上德 · R 上仁 · Y 上义 · A 为之 · P 有所偏为

~~~text
∀ (X : 𝒰) (D R Y A P : X ⟶ Prop), (∀ x, D(x) ⟶ ¬ A(x) ∧ ¬ P(x)) ⟶ (∀ x, R(x) ⟶
A(x) ∧ ¬ P(x)) ⟶ (∀ x, Y(x) ⟶ A(x) ∧ P(x)) ⟶ ∀ x, R(x) ⟶ ¬ D(x) ∧ ¬ Y(x) ∧ A(x)
∧ ¬ P(x)
~~~

**回译**　若上德无为且无所偏为，上仁有所为而无所偏为，上义有所为且有所偏为，则每种上仁的行事方式都区别于上德、上义，它有所为而无所偏为。

**范围与前提**　按同一行事方式取值。用是否有所为区分上仁与上德，用是否有所偏为区分上仁与上义。这里的偏为指有特定取舍，不径指徇私。

[Lean 4 · actionWithoutPartiality](../../corpus/chapters/Daodejing.lean#L902-L908)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem actionWithoutPartiality :
    ∀ (X : Type) (D R Y A P : X → Prop),
    (∀ x, D x → ¬ A x ∧ ¬ P x) → (∀ x, R x → A x ∧ ¬ P x) →
    (∀ x, Y x → A x ∧ P x) → ∀ x, R x → ¬ D x ∧ ¬ Y x ∧ A x ∧ ¬ P x := by
  intro X D R Y A P virtue care right x r
  obtain ⟨a,np⟩ := care x r
  exact ⟨fun d => (virtue x d).1 a, fun y => np (right x y).2, a, np⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-098

**校责往来而莫之应**

《道德經》 · [王弼本 · 第三十八章 · 王弼注](<https://zh.wikisource.org/w/index.php?oldid=14096719#三十八章>) · [文求堂本章题 · 原页 51 · PDF 56](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=56>)

> 校責往來，則不對之閒，忿怒生焉。

「莫之应」以后，经文马上写攘臂。王弼把答礼落空时的忿怒写了出来。起初施礼者盼着别人回答，这时却要自己动手强求了。

**形式逻辑**　理由重构

P 人 · L(p,q) p 对 q 施礼而责其回礼 · E(q,p) q 回应 p · A(p,q) p 对 q 生怒 · F(p,q) p 强求 q 就范

~~~text
∀ (P : 𝒰) (L E A F : P ⟶ P ⟶ Prop), (∀ p q, L(p,q) ⟶ ¬ E(q,p) ⟶ A(p,q)) ⟶ (∀ p
q, L(p,q) ⟶ A(p,q) ⟶ F(p,q)) ⟶ ∀ p q, L(p,q) ⟶ (¬ E(q,p) ⟶ A(p,q) ∧ F(p,q)) ∧ (¬
F(p,q) ⟶ ¬ ¬ E(q,p))
~~~

**回译**　若责人回礼而得不到回应便生怒，责人回礼而生怒便强求，那么在责人回礼的情形下，未获回应便会生怒而强求。若没有强求，便不能再说对方全无回应。

**范围与前提**　将一次施礼收窄到一个指定的答礼者。把忿怒接到强求是对经、注衔接的解释，限于这里的校责往来。末项保留双重否定。

[Lean 4 · ceremonyAndResponse](../../corpus/chapters/Daodejing.lean#L911-L920)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem ceremonyAndResponse :
    ∀ (P : Type) (L E A F : P → P → Prop),
    (∀ p q, L p q → ¬ E q p → A p q) → (∀ p q, L p q → A p q → F p q) →
    ∀ p q, L p q → (¬ E q p → A p q ∧ F p q) ∧ (¬ F p q → ¬ ¬ E q p) := by
  intro P L E A F angry compel p q demand
  have path : ¬ E q p → A p q ∧ F p q := by
    intro silent
    have a := angry p q demand silent
    exact ⟨a, compel p q demand a⟩
  exact ⟨path, fun nf silent => nf (path silent).2⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-039

**守一与用清**

《道德經》 · [王弼本 · 第三十九章](<https://zh.wikisource.org/w/index.php?oldid=14096719#三十九章>) · [文求堂本章题 · 原页 55 · PDF 60](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=60>)

> 天無以清將恐裂

「天得一以清」在前，随后才说「天無以清將恐裂」。王弼先总说物「既成而舍以居成，居成則失其母」，到天清一项又说「守一則清不失，用清則恐裂也」。所已成的清与所以得清的一，在事情做成之后还有分别。

**形式逻辑**　注文的理由

O 守一 · S 舍一而专用已得之清 · C 清不失 · L 失其所由清 · R 有天裂之忧

~~~text
∀ (O S C L R : Prop), (O ⟶ C) ⟶ (S ⟶ L) ⟶ (L ⟶ R) ⟶ (O ⟶ C) ∧ (S ⟶ L ∧ R)
~~~

**回译**　守一则清不失。若舍一而专用已得之清便失其母，失其所由清就有裂之忧，则用清一支同时说到所失的根本与由此而起的忧患。

**范围与前提**　「用清」随王弼的「舍以居成」来读。R 保留「恐」字，记录忧患，未推断天后来是否果真裂开。

[Lean 4 · retainingTheGroundOfClarity](../../corpus/chapters/Daodejing.lean#L372-L377)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem retainingTheGroundOfClarity (O S C L R : Prop)
    (keep : O → C)
    (dwell : S → L)
    (fear : L → R) :
    (O → C) ∧ (S → L ∧ R) := by
  exact ⟨keep, fun s => ⟨dwell s, fear (dwell s)⟩⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-040

**万物由有上溯于无**

《道德經》 · [王弼本 · 第四十章](<https://zh.wikisource.org/w/index.php?oldid=14096719#四十章>) · [文求堂本章题 · 原页 57 · PDF 62](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=62>)

> 天下萬物生於有，有生於無。

「反者道之動」下，王弼从高以下为基、贵以贱为本说到有以无为用。章末万物生于有，有生于无。注说「有之所始，以無為本」，接着才有「將欲全有，必反於無也」。沿着所生之序追本，有字在两处承接。

**形式逻辑**　两步关系

X 所论各项 · T 属于万物 · b 有 · n 无 · G(x,y) x 生于 y

~~~text
∀ (X : 𝒰) (T : X ⟶ Prop) (b n : X) (G : X ⟶ X ⟶ Prop), (∀ x, T(x) ⟶ G(x,b)) ⟶
(G(b,n)) ⟶ ∃ y, G(y,n) ∧ ∀ x, T(x) ⟶ G(x,y)
~~~

**回译**　若万物各生于有，有生于无，则可以给万物指出同一项，它生于无，万物又各生于它。这个承接者就是有。

**范围与前提**　用 X 同时标记万物与所由生的项，T 只取其中的万物。保留经文两次「生於」，不另设一步便越过「有」的关系。

[Lean 4 · returnThroughBeing](../../corpus/chapters/Daodejing.lean#L380-L384)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem returnThroughBeing (X : Type) (T : X → Prop) (b n : X) (G : X → X → Prop)
    (things : ∀ x, (T x) → (G x b))
    (begin : (G b n)) :
    ∃ y, (G y n) ∧ ∀ x, (T x) → (G x y) := by
  exact ⟨b, begin, things⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-041

**上士、中士、下士闻道**

《道德經》 · [王弼本 · 第四十一章](<https://zh.wikisource.org/w/index.php?oldid=14096719#四十一章>) · [文求堂本章题 · 原页 57 · PDF 62](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=62>)

> 不笑不足以為道。

上士闻道勤而行之，中士闻道若存若亡，下士闻道大笑。末一句「不笑不足以為道」特把下士的反应重说一遍。再读「明道若昧」「進道若退」「夷道若纇」，王弼说平者「不執平以割物」，因此其平从外面反难看见。

**形式逻辑**　经文的条件

X 三者所闻的言说 · D 足以称为道 · U 上士勤行 · M 中士若存若亡 · L 下士大笑

~~~text
∀ (X : 𝒰) (D U M L : X ⟶ Prop), (∀ x, D(x) ⟶ U(x)) ⟶ (∀ x, D(x) ⟶ M(x)) ⟶ (∀ x,
¬ L(x) ⟶ ¬ D(x)) ⟶ ∀ x, D(x) ⟶ U(x) ∧ M(x) ∧ L(x)
~~~

**回译**　若上士闻道则勤行，中士闻道则若存若亡，下士听后若不笑便不足以为道，则同一足以称道的言说传到三者那里，依次有勤行、若存若亡、大笑三种反应。

**范围与前提**　固定三者都听到这一言说的场合，以所闻足称道为条件。从下士不笑则不足称道推出足称道时下士笑，用经典反证。三类反应是经文的通说。

[Lean 4 · laughterWhenHearingDao](../../corpus/chapters/Daodejing.lean#L387-L393)　Classical.choice, Quot.sound, propext

<details>
<summary>查看完整证明</summary>

~~~lean
theorem laughterWhenHearingDao (X : Type) (D U M L : X → Prop)
    (upper : ∀ x, (D x) → (U x))
    (middle : ∀ x, (D x) → (M x))
    (lower : ∀ x, ¬ (L x) → ¬ (D x)) :
    ∀ x, (D x) → (U x) ∧ (M x) ∧ (L x) := by
  intro x h
  exact ⟨upper x h, middle x h, Classical.byContradiction (fun n => lower x n h)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-042

**万物共有的生成环节**

《道德經》 · [王弼本 · 第四十二章](<https://zh.wikisource.org/w/index.php?oldid=14096719#四十二章>) · [文求堂本章题 · 原页 61 · PDF 66](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=66>)

> 道生一，一生二，二生三，三生萬物。

四句中，一、二、三都先处于所生的位置，继而成为下句所从生的那一项。王弼在一、二之间加上说「一」这件事，「有言有一，非二如何？」到万物负阴抱阳，注又说「雖有萬形，沖氣一焉」。此式先沿经文四次生字读下去。

**形式逻辑**　关系重构

X 容纳道、一、二、三及万物 · G 直接生出 · W 属万物 · d 道 · a b c 一、二、三

~~~text
∀ (X : 𝒰) (G : X ⟶ X ⟶ Prop) (W : X ⟶ Prop) (d a b c : X), G(d,a) ⟶ G(a,b) ⟶
G(b,c) ⟶ (∀ x, W(x) ⟶ G(c,x)) ⟶ ∃ i j k, ∀ x, W(x) ⟶ G(d,i) ∧ G(i,j) ∧ G(j,k) ∧
G(k,x)
~~~

**回译**　若道生一、一生二、二生三且三生每一物，就能为所有物选定同一组三个中间项，逐级从道通到该物。

**范围与前提**　「生」在各句中暂作同一关系，未设传递律。

[Lean 4 · sharedGenerativeStages](../../corpus/chapters/Daodejing.lean#L396-L400)　无公理依赖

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

「天下之至柔，馳騁天下之至堅」下，王弼举气、水。下一句说无有入无间，「吾是以知」再将所得推到无为有益。王弼说「虛無柔弱，無所不通」，给出这一推论所取的相似处。

**形式逻辑**　例证与类推

X 所入之处 · I 无有能入 · G 有间隙 · B 无为有益

~~~text
∀ (X : 𝒰) (I G : X ⟶ Prop) (B : Prop), (∃ x, I(x) ∧ ¬ G(x)) ⟶ ((∃ x, I(x) ∧ ¬
G(x)) ⟶ B) ⟶ ¬ (∀ x, I(x) ⟶ G(x)) ∧ B
~~~

**回译**　若「無有」可以进入某一无隙之处，且这样通达足以说明无为有益，则有隙并非能入的必要条件，亦可由此说到无为之益。

**范围与前提**　把这种通达算作无为之益的根据，是本条明列的类推前提。

[Lean 4 · entryWithoutGap](../../corpus/chapters/Daodejing.lean#L403-L409)　无公理依赖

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

章初三问名与身、身与货、得与亡，王弼把第三问落实在「得多利而亡其身」。多藏所以厚亡，注里有更细的一段经过。多藏而不与物散，求之者多，攻之者众，反招来厚亡，下文才说知足知止。

**形式逻辑**　注文补足

X 人 · H 多藏 · S 所藏不散 · A 遭众人攻取 · L 损失深重

~~~text
∀ (X : 𝒰) (H S A L : X ⟶ Prop), (∀ x, H(x) ⟶ S(x)) ⟶ (∀ x, H(x) ∧ S(x) ⟶ A(x)) ⟶
(∀ x, A(x) ⟶ L(x)) ⟶ ∀ x, H(x) ⟶ L(x)
~~~

**回译**　若多藏者不散其财，多藏而不散者遭众人攻取，遭此攻取者厚亡，则每位多藏者都厚亡。

**范围与前提**　把不散与多藏一并保留到攻取这一步，免得仅凭一时未分散财物便作判断。众攻足以招致厚亡依注文作强读。

[Lean 4 · costOfHoarding](../../corpus/chapters/Daodejing.lean#L412-L416)　无公理依赖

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

**随物而成，若缺而用不弊**

《道德經》 · [王弼本 · 第四十五章](<https://zh.wikisource.org/w/index.php?oldid=14096719#四十五章>) · [文求堂本章题 · 原页 64 · PDF 69](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=69>)

> 大成若缺，其用不弊。

「大成若缺」，注曰「隨物而成，不為一象，故若缺也」。大成不只呈现一种固定形象，看上去似有不足。经文下一句写「其用不弊」，再往下有大盈若冲、大直若屈、大巧若拙、大辩若讷。王弼也逐项从随物、因物说到它的用。

**形式逻辑**　注文的解释

X 所论的成就 · D 大成 · F 随物而成 · S 只成一种定象 · A 看来若缺 · B 用有弊

~~~text
∀ (X : 𝒰) (D F S A B : X ⟶ Prop), (∀ x, D(x) ⟶ F(x) ∧ ¬ S(x)) ⟶ (∀ x, F(x) ⟶ ¬
S(x) ⟶ A(x)) ⟶ (∀ x, D(x) ⟶ ¬ B(x)) ⟶ ∀ x, D(x) ⟶ A(x) ∧ ¬ B(x)
~~~

**回译**　若大成随物而成、不止于一象，因此看来若有欠缺，而大成的用又不弊，则大成兼有若缺的外观与不弊的用处。

**范围与前提**　「若缺」取注文对外观的说明，「用不弊」另据经文给出。两者同以大成为条件。

[Lean 4 · accomplishedAccordingToThings](../../corpus/chapters/Daodejing.lean#L419-L426)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem accomplishedAccordingToThings (X : Type) (D F S A B : X → Prop)
    (response : ∀ x, (D x) → (F x) ∧ ¬ (S x))
    (looks : ∀ x, (F x) → ¬ (S x) → (A x))
    (use : ∀ x, (D x) → ¬ (B x)) :
    ∀ x, (D x) → (A x) ∧ ¬ (B x) := by
  intro x d
  obtain ⟨f, s⟩ := response x d
  exact ⟨looks x f s, use x d⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-046

**走马治田与戎马生郊**

《道德經》 · [王弼本 · 第四十六章](<https://zh.wikisource.org/w/index.php?oldid=14096719#四十六章>) · [文求堂本章题 · 原页 65 · PDF 70](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=70>)

> 天下有道，卻走馬以糞。天下無道，戎馬生於郊。

天下有道一段，注以知足知止、无求于外解释何以退还走马用于治田。无道一段，注以贪欲无厌、不修其内、各求于外解释何以戎马生郊。经文随后才说祸莫大于不知足、咎莫大于欲得。注把这两个因由先写进了两处马事。

**形式逻辑**　注文的理由

X 天下的时局 · D 有道 · S 知足知止 · E 求于外 · F 退走马治田 · G 贪欲无厌 · W 戎马生于郊

~~~text
∀ (X : 𝒰) (D S E F G W : X ⟶ Prop), (∀ x, D(x) ⟶ S(x) ∧ ¬ E(x)) ⟶ (∀ x, S(x) ⟶ ¬
E(x) ⟶ F(x)) ⟶ (∀ x, ¬ D(x) ⟶ G(x) ∧ E(x)) ⟶ (∀ x, G(x) ⟶ E(x) ⟶ W(x)) ⟶ ∀ x,
(D(x) ⟶ F(x)) ∧ (¬ D(x) ⟶ W(x))
~~~

**回译**　若有道则知足知止而无求于外，因而退马治田，无道则贪欲无厌而求于外，因而戎马生郊，由此可分别得到经文所写有道、无道时的马事。

**范围与前提**　在同一时局中依两段注文给出各自的解释条件。F、W 记两件不同的事，各自从上文推来。

[Lean 4 · horsesAndOutwardSeeking](../../corpus/chapters/Daodejing.lean#L429-L437)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem horsesAndOutwardSeeking (X : Type) (D S E F G W : X → Prop)
    (content : ∀ x, (D x) → (S x) ∧ ¬ (E x))
    (field : ∀ x, (S x) → ¬ (E x) → (F x))
    (greed : ∀ x, ¬ (D x) → (G x) ∧ (E x))
    (border : ∀ x, (G x) → (E x) → (W x)) :
    ∀ x, ((D x) → (F x)) ∧ (¬ (D x) → (W x)) := by
  intro x
  exact ⟨fun d => field x (content x d).1 (content x d).2,
         fun n => border x (greed x n).1 (greed x n).2⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-047

**未识所宗而出求于众**

《道德經》 · [王弼本 · 第四十七章](<https://zh.wikisource.org/w/index.php?oldid=14096719#四十七章>) · [文求堂本章题 · 原页 65 · PDF 70](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=70>)

> 其出彌遠，其知彌少。

王弼先以「事有宗，而物有主」释不出户而知天下，又引十四章执古御今、处今知古。说到「其出彌遠，其知彌少」，他特设「若其不知，出愈遠愈迷也」。所比较的是尚未识得所宗，仍要向众多之处求知的那一路外求。

**形式逻辑**　条件与比较

P 外求者 · X 同次追求所到各处 · K 已知所宗 · S 向众处求 · F(a,b) 到 a 比到 b 远 · L(p,a,b) p 到 a 时比到 b 时所知少

~~~text
∀ (P X : 𝒰) (K S : P ⟶ Prop) (F : X ⟶ X ⟶ Prop) (L : P ⟶ X ⟶ X ⟶ Prop), (∀ p, ¬
K(p) ⟶ S(p) ⟶ ∀ a b, F(a,b) ⟶ L(p,a,b)) ⟶ (∀ p a b, L(p,a,b) ⟶ ¬ L(p,b,a)) ⟶ ∀
p, ¬ K(p) ⟶ S(p) ⟶ ∀ a b, F(a,b) ⟶ L(p,a,b) ∧ ¬ L(p,b,a)
~~~

**回译**　若未识所宗而外求于众者出愈远则知愈少，又把较少理解为严格比较，则在这种追求中，所至较远处所得较少，反向的较少关系便不能成立。

**范围与前提**　远近和知之多少都限同一人在同一次追求中的比较。对已识所宗者，王弼另说「不須出戶」。

[Lean 4 · goingFarWithoutTheRoot](../../corpus/chapters/Daodejing.lean#L440-L446)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem goingFarWithoutTheRoot (P X : Type) (K S : P → Prop) (F : X → X → Prop) (L : P → X → X → Prop)
    (wandering : ∀ p, ¬ (K p) → (S p) → ∀ a b, (F a b) → (L p a b))
    (strict : ∀ p a b, (L p a b) → ¬ (L p b a)) :
    ∀ p, ¬ (K p) → (S p) → ∀ a b, (F a b) → (L p a b) ∧ ¬ (L p b a) := by
  intro p k s a b f
  have h := wandering p k s a b f
  exact ⟨h, strict p a b h⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-048

**「損之又損」的所至**

《道德經》 · [王弼本 · 第四十八章](<https://zh.wikisource.org/w/index.php?oldid=14096719#四十八章>) · [文求堂本章题 · 原页 66 · PDF 71](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=71>)

> 損之又損，以至於無為。無為而無不為。

为学日益，王弼说进其所能、益其所习。为道日损，注曰「務欲反虛無也」。经文以「以至於」说出反复减损的所至，随即以「無為」二字承上，说「無不為」。到章末，王弼以「動常因也」解无事，以「自己造也」解有事。

**形式逻辑**　所至与无为之效

X 为道者的历程 · T 其间的阶段 · R 损之又损 · W 至于无为 · A 所论诸事 · D 其事得成

~~~text
∀ (X T A : 𝒰) (R : X ⟶ Prop) (W : X ⟶ T ⟶ Prop) (D : X ⟶ T ⟶ A ⟶ Prop), (∀ x,
R(x) ⟶ ∃ t, W(x,t)) ⟶ (∀ x t, W(x,t) ⟶ ∀ a, D(x,t,a)) ⟶ ∀ x, R(x) ⟶ ∃ t, W(x,t)
∧ ∀ a, D(x,t,a)
~~~

**回译**　若为道者损之又损能至于无为，而在无为之时当成之事无不得成，那么在这样减损的历程中，有到达无为的阶段，所说的诸事也在这一阶段无不得成。

**范围与前提**　把「以至於」按达到来读，作为第一项前提。T 只标明两句所说的是同一处无为。「无不为」依王弼「有為則有所失」解作事无所失。这里的 A 指所论各事。

[Lean 4 · lesseningToNonaction](../../corpus/chapters/Daodejing.lean#L449-L455)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem lesseningToNonaction (X T A : Type) (R : X → Prop) (W : X → T → Prop)
    (D : X → T → A → Prop) (reach : ∀ x, R x → ∃ t, W x t)
    (effect : ∀ x t, W x t → ∀ a, D x t a) :
    ∀ x, R x → ∃ t, W x t ∧ ∀ a, D x t a := by
  intro x h
  obtain ⟨t,there⟩ := reach x h
  exact ⟨t,there,effect x t there⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-049

**两句「吾善之」的对象**

《道德經》 · [王弼本 · 第四十九章](<https://zh.wikisource.org/w/index.php?oldid=14096719#四十九章>) · [文求堂本章题 · 原页 68 · PDF 73](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=73>)

> 善者，吾善之；不善者，吾亦善之

善者与不善者是所遇之人，两个「吾善之」是吾的举动。「不善者，吾亦善之」后注「各因其用則善不失也」，「德善」后注「無棄人也」。到信者与不信者，再重说同一种句法。长注把各因其用写到「言者言其所知，行者行其所能」。

**形式逻辑**　分情况证明

X 百姓 · G 对方善 · K 我善待对方

~~~text
∀ (X : 𝒰) (G K : X ⟶ Prop), (∀ x, G(x) ⟶ K(x)) ⟶ (∀ x, ¬ G(x) ⟶ K(x)) ⟶ ∀ x,
K(x)
~~~

**回译**　若我善待一切善者，也善待一切不善者，则每一位百姓都得我善待。

**范围与前提**　按「不善」覆盖 G 的否定来分情况。受者此后是否变善，另须根据。

[Lean 4 · kindAcrossBothCases](../../corpus/chapters/Daodejing.lean#L458-L461)　Classical.choice, Quot.sound, propext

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

本章两问「夫何故」，先答生生之厚，再答无死地。王弼举蚖蟺、鹰鹯，藏身处原本深到网罟不能及、高到矰缴不能到，后来却为甘饵所引，自入无生之地。由此读善摄生者，注把无死地系于不以欲累身。经文在第二问之前先写爪角、兵刃无处可施。

**形式逻辑**　必要条件

X 可乘之处 · D 对此人构成死地 · B 刀刃能在此处加害

~~~text
∀ (X : 𝒰) (D B : X ⟶ Prop), (∀ x, B(x) ⟶ D(x)) ⟶ ¬ (∃ x, D(x)) ⟶ ¬ (∃ x, B(x))
~~~

**回译**　若每个能容刃加害之处都是此人的死地，而此人没有任何死地，则没有一处能容刃加害。

**范围与前提**　以善摄生者为固定对象，把容刃的处所必是其死地补为关系前提。取兵刃一例就能辨明处所量词的范围。

用于　[DDJ-074 · 以死相惧的前提](#ddj-074)

[Lean 4 · noFootholdForHarm](../../corpus/chapters/Daodejing.lean#L464-L468)　无公理依赖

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

**同一物的生、畜、形、成与所由**

《道德經》 · [王弼本 · 第五十一章](<https://zh.wikisource.org/w/index.php?oldid=14096719#五十一章>) · [文求堂本章题 · 原页 71 · PDF 76](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=76>)

> 道生之，德畜之，物形之，勢成之。

先有「物生而後畜，畜而後形，形而後成」，接着却以「何由而生」「何得而畜」「何由而形」「何使而成」分问，分别答以道、德、物、势。王弼最后又说「有所由焉，則莫不由乎道也」。按每一物看，四步各有先后，所因各有称，推到尽处还可说到道。

**形式逻辑**　注文的次序与理由

X 各物 · T 先后位置 · Y 所因各项 · L 先于 · b n f c 生畜形成各自的位置 · A 生所由 · B 畜所得 · F 形所由 · C 使之成 · R 推极所由 · d e m s 道德物势

~~~text
∀ (X T Y : 𝒰) (L : T ⟶ T ⟶ Prop) (b n f c : X ⟶ T) (A B F C R : X ⟶ Y ⟶ Prop) (d
e m s : Y), (∀ x, L(b(x),n(x)) ∧ L(n(x),f(x)) ∧ L(f(x),c(x))) ⟶ (∀ x, A(x,d) ∧
B(x,e) ∧ F(x,m) ∧ C(x,s)) ⟶ (∀ x, (∃ y, C(x,y)) ⟶ R(x,d)) ⟶ ∀ x, (∃ i j,
L(b(x),i) ∧ L(i,j) ∧ L(j,c(x))) ∧ A(x,d) ∧ B(x,e) ∧ F(x,m) ∧ C(x,s) ∧ R(x,d)
~~~

**回译**　若每一物依次生、畜、形、成，四问各以道、德、物、势为答，又按王注把使之成的所由推极至道，则同一物从生到成之间可指出畜与形两步，各步各有所因，就其成追本又至于道。

**范围与前提**　只用三次相邻先后，不预定相隔多久。由某物之成有所因，推极至道，另取注文关于「功之所以成」的总说为前提。四项分别记号，不要求彼此相异。

[Lean 4 · causesAndOrderOfGrowth](../../corpus/chapters/Daodejing.lean#L471-L478)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem causesAndOrderOfGrowth (X T Y : Type) (L : T → T → Prop) (b n f c : X → T) (A B F C R : X → Y → Prop) (d e m s : Y)
    (order : ∀ x, (L (b x) (n x)) ∧ (L (n x) (f x)) ∧ (L (f x) (c x)))
    (answers : ∀ x, (A x d) ∧ (B x e) ∧ (F x m) ∧ (C x s))
    (ultimate : ∀ x, (∃ y, (C x y)) → (R x d)) :
    ∀ x, (∃ i j, (L (b x) i) ∧ (L i j) ∧ (L j (c x))) ∧ (A x d) ∧ (B x e) ∧ (F x m) ∧ (C x s) ∧ (R x d) := by
  intro x
  obtain ⟨a, b', f', c'⟩ := answers x
  exact ⟨⟨n x, f x, order x⟩, a, b', f', c', ultimate x ⟨s, c'⟩⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-099

**玄德之「有德而不知其主」**

《道德經》 · [王弼本 · 第五十一章 · 王弼注](<https://zh.wikisource.org/w/index.php?oldid=14096719#五十一章>) · [文求堂本章题 · 原页 71 · PDF 76](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=76>)

> 有德而不知其主也，出乎幽冥，是以謂之玄德也。

第十章由物自生、自济说到「物自长足」。第五十一章先依生、畜、形、成分说其所由，到「长而不宰」再用不知其主来解释玄德。知道物有所由，仍可不知是谁在主宰它的长成。

**形式逻辑**　跨章合读

X 所生养之物 · B 塞其原 · I 禁其性 · S 物自生 · T 物自济 · C 有可据为己有的生物之功 · R 有可凭恃的养物之为 · N 物自长足而无宰制 · V 其间有德 · K 知其主

~~~text
∀ (X : 𝒰) (B I S T C R N V K : X ⟶ Prop), (∀ x, ¬ B(x) ⟶ S(x)) ⟶ (∀ x, ¬ I(x) ⟶
T(x)) ⟶ (∀ x, S(x) ⟶ ¬ C(x)) ⟶ (∀ x, T(x) ⟶ ¬ R(x)) ⟶ (∀ x, S(x) ⟶ T(x) ⟶ N(x) ⟶
¬ C(x) ⟶ ¬ R(x) ⟶ V(x) ∧ ¬ K(x)) ⟶ ∀ x, ¬ (B(x) ∨ I(x)) ⟶ N(x) ⟶ V(x) ∧ ¬ K(x)
~~~

**回译**　若不塞其原便能自生，不禁其性便能自济，自生无可据之功，自济无可恃之为，具备这四项又能自长而不受宰制便有德而不知其主，则凡不受两种妨碍且自长而不受宰制的物，都可说其间有德而不知其主。

**范围与前提**　第五项前提合读两章注文，把前四项所得与「长而不宰」一起用作释玄德的条件。K 只表示知其主，否定 K 仍容许有所由。

调用　[DDJ-089 · 自生自济与居功凭恃](#ddj-089)

[Lean 4 · hiddenNurture](../../corpus/chapters/Daodejing.lean#L923-L930)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem hiddenNurture :
    ∀ (X : Type) (B I S T C R N V K : X → Prop), (∀ x, ¬ B x → S x) →
    (∀ x, ¬ I x → T x) → (∀ x, S x → ¬ C x) → (∀ x, T x → ¬ R x) →
    (∀ x, S x → T x → N x → ¬ C x → ¬ R x → V x ∧ ¬ K x) →
    ∀ x, ¬ (B x ∨ I x) → N x → V x ∧ ¬ K x := by
  intro X B I S T C R N V K born helped claim rely hidden x openWay grows
  obtain ⟨s,t,nc,nr⟩ := noMeritToClaim X B I S T C R born helped claim rely x openWay
  exact hidden x s t grows nc nr
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-052

**知子后复守其母**

《道德經》 · [王弼本 · 第五十二章](<https://zh.wikisource.org/w/index.php?oldid=14096719#五十二章>) · [文求堂本章题 · 原页 73 · PDF 78](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=78>)

> 既得其母，以知其子，既知其子，復守其母，沒身不殆。

经文先从得母说到知子，再把「既知其子」重说一次才接「復守其母」。王弼称母为本，子为末，释作「得本以知末，不舍本以逐末也」。下文的开兑济事，在王注中便是未闭其原而去办成已经发生的事。

**形式逻辑**　条件推论

G 已得母 · K 知子 · R 知子以后仍守其母 · S 没身不殆

~~~text
∀ (G K R S : Prop), (G ⟶ K) ⟶ (K ⟶ R ⟶ S) ⟶ G ⟶ K ∧ (R ⟶ S)
~~~

**回译**　若得母便能知子，已经知子又复守其母便能终身不殆，则得母可以推出知子，到了这一步还要以复守为条件才沿此推得不殆。

**范围与前提**　复守跟在知子以后，单列 R，保留经文第二个「既」所引出的新一步。

[Lean 4 · knowingAndKeepingTheMother](../../corpus/chapters/Daodejing.lean#L481-L485)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem knowingAndKeepingTheMother (G K R S : Prop)
    (know : G → K)
    (safe : K → R → S) :
    G → K ∧ (R → S) := by
  exact fun g => ⟨know g, safe (know g)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-053

**宫室修洁与田荒仓虚**

《道德經》 · [王弼本 · 第五十三章](<https://zh.wikisource.org/w/index.php?oldid=14096719#五十三章>) · [文求堂本章题 · 原页 74 · PDF 79](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=79>)

> 朝甚除，田甚蕪，倉甚虛

经文三次写「甚」。王弼训朝为宫室，除为洁好。重说这三件事时，他加了一个则字，「朝甚除，則田甚蕪，倉甚虛，設一而眾害生也。」下文才写服文采、带利剑、饱食、财货有余，王弼从这些东西的取得是否合道来释盗字。

**形式逻辑**　注文的解释

C 宫室甚为洁好 · W 田野甚为荒芜 · E 仓廪甚为空虚，三项都指本章所写的一时之事

~~~text
∀ (C W E : Prop), (C) ⟶ (C ⟶ W ∧ E) ⟶ C ∧ W ∧ E
~~~

**回译**　以宫室甚为洁好为所见，依王弼「設一而眾害生」的解释，此时田野甚荒、仓廪甚虚，便有经文并举的三种情形。

**范围与前提**　三项并列见于经文。由一事说到两害取自注文，限于它所解释的这个时局。

[Lean 4 · palaceFieldsAndStores](../../corpus/chapters/Daodejing.lean#L488-L492)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem palaceFieldsAndStores (C W E : Prop)
    (palace : C)
    (cost : C → W ∧ E) :
    C ∧ W ∧ E := by
  exact ⟨palace, cost palace⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-054

**修身及家与「修之不廢」**

《道德經》 · [王弼本 · 第五十四章](<https://zh.wikisource.org/w/index.php?oldid=14096719#五十四章>) · [文求堂本章题 · 原页 75 · PDF 80](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=80>)

> 修之於身，其德乃真；修之於家，其德乃餘

修之于身则德真，修之于家则德有余。王弼在两句下注「以身及人也」，又说「修之不廢，所施轉大」。以下乡、国、天下，每换一处，经文重说一次「修之」。这里取工夫从身及家的第一步。

**形式逻辑**　注文的解释

S 修之于身 · P 修之不废 · H 修之于家 · T 德真 · A 德有余

~~~text
∀ (S P H T A : Prop), (S ⟶ T) ⟶ (S ⟶ P ⟶ H) ⟶ (H ⟶ A) ⟶ S ⟶ T ∧ (P ⟶ H ∧ A)
~~~

**回译**　若修身则德真，工夫持续不废会从身推及家，修家则德有余，那么修身得德真以后，工夫继续不废，便可说到修家和德有余。

**范围与前提**　「修之不廢」取工夫向人推行而不废，由身及家是将注文的「所施轉大」落实在开头两处。下文以身观身、以家观家另在讲认识。

[Lean 4 · cultivationReachesTheHousehold](../../corpus/chapters/Daodejing.lean#L495-L501)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem cultivationReachesTheHousehold (S P H T A : Prop)
    (self : S → T)
    (extend : S → P → H)
    (family : H → A) :
    S → T ∧ (P → H ∧ A) := by
  intro s
  exact ⟨self s, fun p => ⟨extend s p, family (extend s p)⟩⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-055

**赤子骨弱筋柔而握固**

《道德經》 · [王弼本 · 第五十五章](<https://zh.wikisource.org/w/index.php?oldid=14096719#五十五章>) · [文求堂本章题 · 原页 77 · PDF 82](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=82>)

> 骨弱筋柔而握固。

「含德之厚，比於赤子」。经文在同一身体上并说骨弱、筋柔、握固。王弼注「以柔弱之故，故握能周固」，直接把前两项放在握固的原因上。接着说「全作」，注训作为长。到了终日号而不嗄，王弼另有无争欲之心的解释。

**形式逻辑**　注文的理由

B 所举赤子骨弱 · T 筋柔 · S 由此所说的柔弱 · G 握能周固

~~~text
∀ (B T S G : Prop), (B ⟶ T ⟶ S) ⟶ (S ⟶ G) ⟶ B ∧ T ⟶ S ∧ G
~~~

**回译**　若以骨弱、筋柔说明此处的柔弱，依王弼又以柔弱解释握能周固，则这一赤子的骨弱筋柔可以接到柔弱而握固。

**范围与前提**　所论限经文举出的赤子。由柔弱到握固取自注里的「故」字。G 只记握得周固。

[Lean 4 · suppleAndFirmGrip](../../corpus/chapters/Daodejing.lean#L504-L510)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem suppleAndFirmGrip (B T S G : Prop)
    (soft : B → T → S)
    (holds : S → G) :
    B ∧ T → S ∧ G := by
  rintro ⟨b, t⟩
  have s := soft b t
  exact ⟨s, holds s⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-056

**知者不言与言者不知**

《道德經》 · [王弼本 · 第五十六章](<https://zh.wikisource.org/w/index.php?oldid=14096719#五十六章>) · [文求堂本章题 · 原页 79 · PDF 84](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=84>)

> 知者不言，言者不知。

「知者不言」，王弼注「因自然也」。「言者不知」，注「造事端也」。两句互换知者、言者的位置。接下去的塞兑、闭门、挫锐之后，录文及文求堂本原页七九均作「解其分」，注作「除爭原也」。第四章相近处作「解其紛」。

**形式逻辑**　两句互推

X 所论之人 · K 知 · S 言

~~~text
∀ (X : 𝒰) (K S : X ⟶ Prop), (∀ x, K(x) ⟶ ¬ S(x)) ↔ (∀ x, S(x) ⟶ ¬ K(x))
~~~

**回译**　在同一语境中，把知与言各按同一含义使用，若凡知者不言就可推出凡言者不知，反向也成立。

**范围与前提**　固定知与言的用法，两句均排除同一人兼有两项。经文下接玄同与不争，王弼给两句各补的理由并不相同。

用于　[DDJ-081 · 信言、善者与知者的三组复句](#ddj-081)

[Lean 4 · knowledgeAndSpeech](../../corpus/chapters/Daodejing.lean#L513-L515)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem knowledgeAndSpeech (X : Type) (K S : X → Prop) :
    (∀ x, (K x) → ¬ (S x)) ↔ (∀ x, (S x) → ¬ (K x)) := by
  exact ⟨fun h x s k => h x k s, fun h x k s => h x s k⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-057

**多忌讳而民弥贫**

《道德經》 · [王弼本 · 第五十七章](<https://zh.wikisource.org/w/index.php?oldid=14096719#五十七章>) · [文求堂本章题 · 原页 80 · PDF 85](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=85>)

> 天下多忌諱，而民彌貧

「天下多忌諱，而民彌貧」在「吾何以知其然哉？以此」之后。录文注作「多忌諱欲以恥貧」，可读作欲使人以贫为耻。文求堂本原页八一作「多忌諱欲以弭貧」，把多设忌讳的用意说成消弭贫困。下式按弭字读，以本欲弭贫接到民反弥贫。

**形式逻辑**　经注异文中的目的与结果

X 本章所说的施政场合 · T 多设忌讳 · A 本欲弭贫 · W 民较前更贫 · L 贫困减轻 · x 所举时局

~~~text
∀ (X : 𝒰) (T A W L : X ⟶ Prop) (x : X), (T(x)) ⟶ (T(x) ⟶ A(x)) ⟶ (W(x)) ⟶ (∀ y,
W(y) ⟶ ¬ L(y)) ⟶ A(x) ∧ W(x) ∧ ¬ L(x)
~~~

**回译**　若这一次多设忌讳本欲弭贫，经文却说民比先前更贫，又按同一前后比较把弥贫与减贫分开，则此处有弭贫之意、民弥贫之实，未得减贫之效。

**范围与前提**　目的项 A 取文求堂本的「弭」。若取录文「恥」，所欲已不同。经文的「彌貧」两本一致，比较只限这一项所说的情形。

[Lean 4 · aimsAndPoverty](../../corpus/chapters/Daodejing.lean#L518-L524)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem aimsAndPoverty (X : Type) (T A W L : X → Prop) (x : X)
    (listed : (T x))
    (aim : (T x) → (A x))
    (result : (W x))
    (opposed : ∀ y, (W y) → ¬ (L y)) :
    (A x) ∧ (W x) ∧ ¬ (L x) := by
  exact ⟨aim listed, result, opposed x result⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-058

**福之所倚与祸之所伏**

《道德經》 · [王弼本 · 第五十八章](<https://zh.wikisource.org/w/index.php?oldid=14096719#五十八章>) · [文求堂本章题 · 原页 82 · PDF 87](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=87>)

> 禍兮福之所倚，福兮禍之所伏。

「禍兮福之所倚，福兮禍之所伏」分写倚与伏。先从祸说到有所倚的福，福字接着在下句句首重出，换作祸所潜伏之处。王弼没有在这两句下逐字作解。到后文「正復為奇」时，他才用上章以正治国而以奇用兵说明其中的一种复变。

**形式逻辑**　关系重构

X 所论情形 · H 是祸 · F 是福 · I(x,y) x 倚于 y · V(x,y) x 伏于 y

~~~text
∀ (X : 𝒰) (H F : X ⟶ Prop) (I V : X ⟶ X ⟶ Prop), (∀ h, H(h) ⟶ ∃ f, F(f) ∧
I(f,h)) ⟶ (∀ f, F(f) ⟶ ∃ k, H(k) ∧ V(k,f)) ⟶ ∀ h, H(h) ⟶ ∃ f k, F(f) ∧ I(f,h) ∧
H(k) ∧ V(k,f)
~~~

**回译**　若每一祸各有福倚于其上，每一福又各有祸伏于其中，则从一件祸事可以说到倚于它的福，再说到潜伏于这同一福中的祸。

**范围与前提**　按通说读两句，逐次取出相关的一项。第二处所说的祸是否就是第一处的祸，式中留而未定。倚与伏各依原句，未换成下一时刻必已发生。

[Lean 4 · fortuneAndMisfortune](../../corpus/chapters/Daodejing.lean#L527-L534)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem fortuneAndMisfortune (X : Type) (H F : X → Prop) (I V : X → X → Prop)
    (rests : ∀ h, (H h) → ∃ f, (F f) ∧ (I f h))
    (hidden : ∀ f, (F f) → ∃ k, (H k) ∧ (V k f)) :
    ∀ h, (H h) → ∃ f k, (F f) ∧ (I f h) ∧ (H k) ∧ (V k f) := by
  intro h p
  obtain ⟨f, q, i⟩ := rests h p
  obtain ⟨k, r, v⟩ := hidden f q
  exact ⟨f, k, q, i, r, v⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-059

**重积德、可以有国与有国之母**

《道德經》 · [王弼本 · 第五十九章](<https://zh.wikisource.org/w/index.php?oldid=14096719#五十九章>) · [文求堂本章题 · 原页 84 · PDF 89](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=89>)

> 莫知其極，可以有國；有國之母，可以長久

录文「早服謂之重積德」，王弼注又说「唯重積德，不欲銳速，然後乃能使早服其常」。再下去，重积德则无不克，无不克则莫知其极，可以有国。至「有國之母」，注以国之所以安释母，才接长久。文求堂本原页八四、八五依《释文》改作「早復」，陆德明列「早復」而注「音服」。

**形式逻辑**　经注合读

D 重积德 · N 不求锐速 · E 能早服其常 · K 无不克 · U 莫知其极 · C 可以有国 · M 具安国之本 · L 可以长久

~~~text
∀ (D N E K U C M L : Prop), (D ⟶ N ⟶ E) ⟶ (D ⟶ K) ⟶ (K ⟶ U) ⟶ (U ⟶ C) ⟶ (M ⟶ L)
⟶ D ⟶ K ∧ U ∧ C ∧ (N ⟶ E) ∧ (M ⟶ L)
~~~

**回译**　重积德可经无不克、莫知其极推到可以有国。再从重积德说到能早服其常，要用到不求锐速这一条件。能否长久则看是否具备安国之本。

**范围与前提**　以「然後乃能」作所说工夫齐备时能达的结果。C 与 L 都保留「可以」。M 取「圖其根，然後營末」所说国之所以安，单独列为条件。

[Lean 4 · earlyReturnAndLastingRule](../../corpus/chapters/Daodejing.lean#L537-L547)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem earlyReturnAndLastingRule (D N E K U C M L : Prop)
    (early : D → N → E)
    (prevail : D → K)
    (extent : K → U)
    (country : U → C)
    (root : M → L) :
    D → K ∧ U ∧ C ∧ (N → E) ∧ (M → L) := by
  intro d
  have k := prevail d
  have u := extent k
  exact ⟨k, u, country u, early d, root⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-060

**神与圣人不伤人，人不知神圣之为神圣**

《道德經》 · [王弼本 · 第六十章](<https://zh.wikisource.org/w/index.php?oldid=14096719#六十章>) · [文求堂本章题 · 原页 86 · PDF 91](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=91>)

> 非其鬼不神，其神不傷人；非其神不傷人，聖人亦不傷人。

先说「其鬼不神」，又说「非其鬼不神，其神不傷人」。王弼说物守自然，神无所加，人便不知神之为神。圣人不伤人，注也说人不知圣人之为圣。末句「夫兩不相傷」，注将「神不傷人，聖人亦不傷人」交换次序再说了一遍。

**形式逻辑**　注文的解释

X 百姓 · D 道洽于天下 · G 神伤此人 · S 圣人伤此人 · K 人知神之为神 · R 人知圣人之为圣

~~~text
∀ (X : 𝒰) (D : Prop) (G S : X ⟶ Prop) (K R : Prop), (D ⟶ ∀ x, ¬ G(x)) ⟶ (D ⟶ ∀
x, ¬ S(x)) ⟶ ((∀ x, ¬ G(x)) ⟶ ¬ K) ⟶ ((∀ x, ¬ S(x)) ⟶ ¬ R) ⟶ D ⟶ (∀ x, ¬ G(x) ∧
¬ S(x)) ∧ ¬ K ∧ ¬ R
~~~

**回译**　依王注，道洽则神与圣人各不伤人。若神不伤人则人不知神之为神，圣人不伤人则人不知圣人之为圣，就可由道洽合得两种不伤和两种不知。

**范围与前提**　G、S 以相同的百姓为受者。K、R 记人所能觉察的神圣之作用，取王弼释「其鬼不神」的读法。

[Lean 4 · spiritAndSageLeavePeopleUnhurt](../../corpus/chapters/Daodejing.lean#L550-L557)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem spiritAndSageLeavePeopleUnhurt (X : Type) (D : Prop) (G S : X → Prop) (K R : Prop)
    (spirit : D → ∀ x, ¬ (G x))
    (sage : D → ∀ x, ¬ (S x))
    (unseenSpirit : (∀ x, ¬ (G x)) → ¬ K)
    (unseenSage : (∀ x, ¬ (S x)) → ¬ R) :
    D → (∀ x, ¬ (G x) ∧ ¬ (S x)) ∧ ¬ K ∧ ¬ R := by
  intro d
  exact ⟨fun x => ⟨spirit d x, sage d x⟩, unseenSpirit (spirit d), unseenSage (sage d)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-061

**处下时两个「取」的方向**

《道德經》 · [王弼本 · 第六十一章](<https://zh.wikisource.org/w/index.php?oldid=14096719#六十一章>) · [文求堂本章题 · 原页 87 · PDF 92](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=92>)

> 大國以下小國，則取小國；小國以下大國，則取大國。

王弼在「大國者下流」下先举江海居大处下而百川流之。到两次「取」，第一次注「小國則附之」，第二次注「大國納之也」。经文两次把处下的国家放在前面，王弼两次都让对方作下一动作的主语。下文再说大国欲兼畜人，小国欲入事人。

**形式逻辑**　关系重构

X 国家 · b 大国 · s 小国 · L(x,y) x 向 y 处下 · A(x,y) x 归附 y · R(x,y) x 接纳 y

~~~text
∀ (X : 𝒰) (b s : X) (L A R : X ⟶ X ⟶ Prop), (L(b,s) ⟶ A(s,b)) ⟶ (L(s,b) ⟶
R(b,s)) ⟶ L(b,s) ∧ L(s,b) ⟶ A(s,b) ∧ R(b,s)
~~~

**回译**　若大国向小国处下就有小国归附它，小国向大国处下就有大国接纳它，则这两国彼此处下时，正是这个小国归附这个大国，这个大国接纳这个小国。

**范围与前提**　固定所举的一大一小两国，保留各关系的方向。末句「大者宜為下」还要看王弼所说修下自全与使天下归之的分别。

[Lean 4 · attachmentAndWelcome](../../corpus/chapters/Daodejing.lean#L560-L564)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem attachmentAndWelcome (X : Type) (b s : X) (L A R : X → X → Prop)
    (attach : (L b s) → (A s b))
    (welcome : (L s b) → (R b s)) :
    (L b s) ∧ (L s b) → (A s b) ∧ (R b s) := by
  exact fun h => ⟨attach h.1, welcome h.2⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-062

**善人所宝与不善人所保**

《道德經》 · [王弼本 · 第六十二章](<https://zh.wikisource.org/w/index.php?oldid=14096719#六十二章>) · [文求堂本章题 · 原页 89 · PDF 94](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=94>)

> 善人之寶，不善人之所保。

章首称道为万物之奥，注以庇荫为释。善人「寶以為用也」，不善人「保以全也」。到「人之不善，何棄之有？」王弼又说「不善當保道以免放」。前面宝、保二字各有用处，后一处「當」字交代不善者所宜为。

**形式逻辑**　经注合读

P 人 · G 善 · T 宝道 · U 以道为用 · O 当保道 · H 实际保道 · F 得以自全 · E 免于放逐

~~~text
∀ (P : 𝒰) (G T U O H F E : P ⟶ Prop), (∀ p, G(p) ⟶ T(p)) ⟶ (∀ p, T(p) ⟶ U(p)) ⟶
(∀ p, ¬ G(p) ⟶ O(p)) ⟶ (∀ p, H(p) ⟶ F(p)) ⟶ (∀ p, ¬ G(p) ⟶ H(p) ⟶ E(p)) ⟶ ∀ p,
(G(p) ⟶ U(p)) ∧ (¬ G(p) ⟶ O(p) ∧ (H(p) ⟶ F(p) ∧ E(p)))
~~~

**回译**　若善人宝道以为用，不善人当保道，又按注文以保道为自全、免放的根据，则善人得其用，不善人则有保道之当为，实际保道时可自全而免放。

**范围与前提**　「當保道以免放」按应行之事与行之可得之效分写。免放是王弼为不善人指出的结果，限于依这段注所作的解释。

[Lean 4 · treasuringAndHoldingToDao](../../corpus/chapters/Daodejing.lean#L567-L576)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem treasuringAndHoldingToDao (P : Type) (G T U O H F E : P → Prop)
    (treasure : ∀ p, (G p) → (T p))
    (use : ∀ p, (T p) → (U p))
    (oughtHold : ∀ p, ¬ (G p) → (O p))
    (whole : ∀ p, (H p) → (F p))
    (avoid : ∀ p, ¬ (G p) → (H p) → (E p)) :
    ∀ p, ((G p) → (U p)) ∧ (¬ (G p) → (O p) ∧ ((H p) → (F p) ∧ (E p))) := by
  intro p
  exact ⟨fun g => use p (treasure p g),
         fun n => ⟨oughtHold p n, fun h => ⟨whole p h, avoid p n h⟩⟩⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-063

**筹划一件难事的早期时机**

《道德經》 · [王弼本 · 第六十三章](<https://zh.wikisource.org/w/index.php?oldid=14096719#六十三章>) · [文求堂本章题 · 原页 91 · PDF 96](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=96>)

> 圖難於其易，為大於其細

「圖難於其易」先说何时宜着手，接着「天下難事必作於易」说难事发端时的情形。到「多易必多難」，易字已经用来讲待事轻易。王弼说圣人「猶尚難於細易」，眼前还容易筹划，待之仍须慎重。

**形式逻辑**　阶段与规范

X 事务 · T 阶段 · D 事难 · O 是该事的开端 · E 该事在此阶段尚易 · P 应在此阶段图谋该事

~~~text
∀ (X T : 𝒰) (D : X ⟶ Prop) (O E P : X ⟶ T ⟶ Prop), (∀ x, D(x) ⟶ ∃ t, O(x,t) ∧
E(x,t)) ⟶ (∀ x t, D(x) ⟶ O(x,t) ⟶ E(x,t) ⟶ P(x,t)) ⟶ ∀ x, D(x) ⟶ ∃ t, O(x,t) ∧
E(x,t) ∧ P(x,t)
~~~

**回译**　若每件难事都有尚易的起始阶段，且难事在这种开端就应筹划，则每件难事都能指认一个既是开端、当时尚易、又应当着手筹划的阶段。

**范围与前提**　分别列出难事始于易的描述与及早筹划的行动要求。只取图难这一支，应当筹划并不保证已经着手或必定办成。

用于　[DDJ-100 · 细易之际仍以为难](#ddj-100)

[Lean 4 · workAtTheBeginning](../../corpus/chapters/Daodejing.lean#L579-L584)　无公理依赖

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

## DDJ-100

**细易之际仍以为难**

《道德經》 · [王弼本 · 第六十三章 · 王弼注](<https://zh.wikisource.org/w/index.php?oldid=14096719#六十三章>) · [文求堂本章题 · 原页 91 · PDF 96](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=96>)

> 以聖人之才猶尚難於細易，況非聖人之才而欲忽於此乎

同一件事就其开端说还容易，就圣人怎样待它说却「犹难之」。注以圣人尚且如此告诫常人。及早筹划的理由也说明为何此时仍不能轻忽。

**形式逻辑**　阶段与规范

X 事务 · T 阶段 · D 事难 · O 是开端 · E 此时尚易 · P 宜在此时筹划 · H 此时宜慎重对待

~~~text
∀ (X T : 𝒰) (D : X ⟶ Prop) (O E P H : X ⟶ T ⟶ Prop), (∀ x, D(x) ⟶ ∃ t, O(x,t) ∧
E(x,t)) ⟶ (∀ x t, D(x) ⟶ O(x,t) ⟶ E(x,t) ⟶ P(x,t)) ⟶ (∀ x t, D(x) ⟶ E(x,t) ⟶
P(x,t) ⟶ H(x,t)) ⟶ ∀ x, D(x) ⟶ ∃ t, O(x,t) ∧ E(x,t) ∧ P(x,t) ∧ H(x,t)
~~~

**回译**　若难事都有尚易的开端，难事在这样的开端宜筹划，而难事尚易且宜筹划时就宜慎重，则每一难事都有一个尚易、宜筹划又宜慎重的起始阶段。

**范围与前提**　第三项前提将王弼「况非圣人」的告诫读为行动要求。尚易与宜慎所指不同，可以在同一阶段成立。

调用　[DDJ-063 · 筹划一件难事的早期时机](#ddj-063)

用于　[DDJ-101 · 谋始之慎怎样延续到几成](#ddj-101)

[Lean 4 · heedAtOutset](../../corpus/chapters/Daodejing.lean#L933-L940)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem heedAtOutset :
    ∀ (X T : Type) (D : X → Prop) (O E P H : X → T → Prop),
    (∀ x, D x → ∃ t, O x t ∧ E x t) → (∀ x t, D x → O x t → E x t → P x t) →
    (∀ x t, D x → E x t → P x t → H x t) →
    ∀ x, D x → ∃ t, O x t ∧ E x t ∧ P x t ∧ H x t := by
  intro X T D O E P H outset plan heed x hard
  obtain ⟨t,o,e,p⟩ := workAtTheBeginning X T D O E P outset plan x hard
  exact ⟨t,o,e,p,heed x t hard e p⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-064

**为何在事将成时还须慎微**

《道德經》 · [王弼本 · 第六十四章](<https://zh.wikisource.org/w/index.php?oldid=14096719#六十四章>) · [文求堂本章题 · 原页 92 · PDF 97](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=97>)

> 為者敗之，執者失之。是以聖人無為故無敗，無執故無失。

开头列安、未兆、脆、微，王弼随即说「此四者，皆說慎終也」，又说「微而不散則生大焉」。到了「為者敗之」，注说本当慎终除微，若以施为治之，反生事原。经文后段「民之從事，常於幾成而敗之」指明已有一件大事将成，此时祸患仍可初起。

**形式逻辑**　经注合读

T 从事之初至将成的各时刻 · S 出现细微之患 · D 及时散去 · C 慎终如始 · F 因微患失察而败事

~~~text
∀ (T : 𝒰) (S D : T ⟶ Prop) (C F : Prop), (C ⟶ ∀ t, S(t) ⟶ D(t)) ⟶ (F ⟶ ∃ t, S(t)
∧ ¬ D(t)) ⟶ C ⟶ (∀ t, S(t) ⟶ D(t)) ∧ ¬ F
~~~

**回译**　若慎终如始要求各时遇微都能散之，而此类败事总有一时曾遇微未散，则慎终如始者能一直做到遇微而散，免于这类失察所致的败事。

**范围与前提**　按王注的慎终除微解释无为而无败，另据下文「慎終如始，則無敗事」给出照料的跨度。F 限于所举的这一类败事。执与失另有一支。

[Lean 4 · careAtTheEnd](../../corpus/chapters/Daodejing.lean#L587-L595)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem careAtTheEnd (T : Type) (S D : T → Prop) (C F : Prop)
    (watch : C → ∀ t, (S t) → (D t))
    (neglect : F → ∃ t, (S t) ∧ ¬ (D t)) :
    C → (∀ t, (S t) → (D t)) ∧ ¬ F := by
  intro c
  refine ⟨watch c, ?_⟩
  intro f
  obtain ⟨t, s, n⟩ := neglect f
  exact n (watch c t s)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-101

**谋始之慎怎样延续到几成**

《道德經》 · [王弼本 · 第六十四章 · 经文](<https://zh.wikisource.org/w/index.php?oldid=14096719#六十四章>) · [文求堂本章题 · 原页 92 · PDF 97](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=97>)

> 慎終如始，則無敗事。

第六十三章把慎重放在细易之时。第六十四章说人常在将成的时候败事，王弼注「不慎终也」。同一件事上，奉行先前的劝告还只做到了慎始。

**形式逻辑**　跨章合读

X 事务 · T 阶段 · D 事难 · O 是开端 · E 此时尚易 · P 此时宜筹划 · H 此时宜慎重 · A 实际慎重对待 · C 慎终如始 · F 事败

~~~text
∀ (X T : 𝒰) (D : X ⟶ Prop) (O E P H A : X ⟶ T ⟶ Prop) (C F : X ⟶ Prop), (∀ x,
D(x) ⟶ ∃ t, O(x,t) ∧ E(x,t)) ⟶ (∀ x t, D(x) ⟶ O(x,t) ⟶ E(x,t) ⟶ P(x,t)) ⟶ (∀ x
t, D(x) ⟶ E(x,t) ⟶ P(x,t) ⟶ H(x,t)) ⟶ (∀ x t, O(x,t) ⟶ H(x,t) ⟶ A(x,t)) ⟶ (∀ x
t, O(x,t) ⟶ A(x,t) ⟶ C(x)) ⟶ (∀ x, C(x) ⟶ ¬ F(x)) ⟶ ∀ x, D(x) ⟶ C(x) ∧ ¬ F(x)
~~~

**回译**　若难事始于易，此时宜筹划，凡难事尚易而宜筹划时都宜慎重，又设开端宜慎就实际慎重，起初慎重便保持到最后，慎终如始则不败，那么每件难事都慎终如始而不败。

**范围与前提**　第四、五项前提另设履行与坚持两项条件。经文「几成而败」正说明后一项会落空。此处的无败据本章正面条件推出。

调用　[DDJ-100 · 细易之际仍以为难](#ddj-100)

[Lean 4 · cautionUntilCompletion](../../corpus/chapters/Daodejing.lean#L943-L952)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem cautionUntilCompletion :
    ∀ (X T : Type) (D : X → Prop) (O E P H A : X → T → Prop) (C F : X → Prop),
    (∀ x, D x → ∃ t, O x t ∧ E x t) → (∀ x t, D x → O x t → E x t → P x t) →
    (∀ x t, D x → E x t → P x t → H x t) →
    (∀ x t, O x t → H x t → A x t) → (∀ x t, O x t → A x t → C x) → (∀ x, C x → ¬ F x) →
    ∀ x, D x → C x ∧ ¬ F x := by
  intro X T D O E P H A C F outset plan heed follow keep safe x hard
  obtain ⟨t,o,_,_,h⟩ := heedAtOutset X T D O E P H outset plan heed x hard
  have c := keep x t o (follow x t o h)
  exact ⟨c, safe x c⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-065

**民知其术与奸伪益滋**

《道德經》 · [王弼本 · 第六十五章](<https://zh.wikisource.org/w/index.php?oldid=14096719#六十五章>) · [文求堂本章题 · 原页 94 · PDF 99](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=99>)

> 以智治國，國之賊

王弼在「以智治國」下写动民与防民的先后。先以智术动民，邪心动后又以巧术防民之伪。到了「民知其術」，民随所防而避，思虑愈密，奸伪益滋。录文作「防隨而避之」，文求堂本原页九四作「隨防而避之」。这里依后者读随防二字。

**形式逻辑**　注文的过程

X 防民之术 · Y 民的应对 · K 民知此术 · E(y,x) 应对 y 能避开防法 x · M(y,x) 为避此术而思虑密巧 · F(x) 此术下奸伪益滋

~~~text
∀ (X Y : 𝒰) (K : X ⟶ Prop) (E M : Y ⟶ X ⟶ Prop) (F : X ⟶ Prop), (∀ x, K(x) ⟶ ∃
y, E(y,x) ∧ M(y,x)) ⟶ (∀ x y, E(y,x) ⟶ M(y,x) ⟶ F(x)) ⟶ ∀ x, K(x) ⟶ ∃ y, E(y,x)
∧ M(y,x) ∧ F(x)
~~~

**回译**　若民识破一术后能有相应的避法并为此密用心思，而这样规避又使奸伪滋生，则对每种已知之术，都可说出针对它的规避、所费的机巧与由此加深的奸伪。

**范围与前提**　限于注文所写先动民而后防民的情形。把奸伪益滋系于用心规避的结果，是依这段注文所作的解释。

[Lean 4 · fromDevicesToEvasion](../../corpus/chapters/Daodejing.lean#L598-L604)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem fromDevicesToEvasion (X Y : Type) (K : X → Prop) (E M : Y → X → Prop) (F : X → Prop)
    (evade : ∀ x, (K x) → ∃ y, (E y x) ∧ (M y x))
    (more : ∀ x y, (E y x) → (M y x) → (F x)) :
    ∀ x, (K x) → ∃ y, (E y x) ∧ (M y x) ∧ (F x) := by
  intro x k
  obtain ⟨y, e, m⟩ := evade x k
  exact ⟨y, e, m, more x y e m⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-066

**言下、身后与民之所感**

《道德經》 · [王弼本 · 第六十六章](<https://zh.wikisource.org/w/index.php?oldid=14096719#六十六章>) · [文求堂本章题 · 原页 95 · PDF 100](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=100>)

> 欲上民，必以言下之。欲先民，必以身後之。

先说江海善下，能为百谷王。到欲上民，经文说「必以言下之」。说欲先民，则「必以身後之」。下文已经写到圣人处上而民不重、处前而民不害。欲居的位置、所取的做法、民受其影响的情形，前后各有对应。

**形式逻辑**　并列推论

U 欲上民 · F 欲先民 · L 以言下民 · B 以身后民 · A 已处上 · P 已处前 · H 民觉负重 · D 民受害

~~~text
∀ (U F L B A P H D : Prop), (U ⟶ L) ⟶ (F ⟶ B) ⟶ (L ⟶ A ⟶ ¬ H) ⟶ (B ⟶ P ⟶ ¬ D) ⟶
(U ⟶ L ∧ (A ⟶ ¬ H)) ∧ (F ⟶ B ∧ (P ⟶ ¬ D))
~~~

**回译**　若欲上民须以言下之，依此处上民不以为重，欲先民须以身后之，依此处前民不受害，则两种志向各有相应的做法，也各在已经处上、处前时见出民的感受。

**范围与前提**　按「是以聖人」上下句次序，将言下与民不重、身后与民不害逐项相配。把「欲」和已经处于其位分开记。

[Lean 4 · wordsAndPlace](../../corpus/chapters/Daodejing.lean#L607-L613)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem wordsAndPlace (U F L B A P H D : Prop)
    (speak : U → L)
    (place : F → B)
    (unburdened : L → A → ¬ H)
    (unharmed : B → P → ¬ D) :
    (U → L ∧ (A → ¬ H)) ∧ (F → B ∧ (P → ¬ D)) := by
  exact ⟨fun u => ⟨speak u, unburdened (speak u)⟩, fun f => ⟨place f, unharmed (place f)⟩⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-067

**慈、相慜与临难不避**

《道德經》 · [王弼本 · 第六十七章](<https://zh.wikisource.org/w/index.php?oldid=14096719#六十七章>) · [文求堂本章题 · 原页 95 · PDF 100](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=100>)

> 慈故能勇

慈、俭、不敢为天下先为三宝。「慈故能勇」下注先说以陈则胜、以守则固。经文到「夫慈以戰則勝」，注才补出「相慜而不避於難，故勝也」。中间「舍慈且勇」一句，且训取，舍去使人能勇的慈而取勇，已不是开头的做法。

**形式逻辑**　注文的理由

C 慈 · M 相慜 · S 临难不避 · W 用于战可胜 · H 用于守可固 · V 能勇

~~~text
∀ (C M S W H V : Prop), (C ⟶ M) ⟶ (M ⟶ S) ⟶ (M ⟶ S ⟶ W) ⟶ (C ⟶ H) ⟶ (W ⟶ H ⟶ V)
⟶ C ⟶ M ∧ S ∧ W ∧ H ∧ V
~~~

**回译**　若慈使人相互怜惜，由此临难不避，因而战可胜，慈又使守可固，再以战胜、守固说明能勇，则从慈可以逐步说到相慜、不避难、战胜、守固与能勇。

**范围与前提**　把相慜而不避难解作前者能引出后者，战、守只取注中用以说明能勇的两种场合。中间三组「舍」与「且」另有死句相结。

[Lean 4 · courageFromCare](../../corpus/chapters/Daodejing.lean#L616-L627)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem courageFromCare (C M S W H V : Prop)
    (care : C → M)
    (stand : M → S)
    (fight : M → S → W)
    (defend : C → H)
    (brave : W → H → V) :
    C → M ∧ S ∧ W ∧ H ∧ V := by
  intro c
  have m := care c
  have s := stand m
  have w := fight m s
  exact ⟨m, s, w, defend c, brave w (defend c)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-068

**为谁处下，得谁之力**

《道德經》 · [王弼本 · 第六十八章](<https://zh.wikisource.org/w/index.php?oldid=14096719#六十八章>) · [文求堂本章题 · 原页 97 · PDF 102](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=102>)

> 善用人者為之下

善为士者不武，善战者不怒，善胜敌者不与，接下来「善用人者為之下」。王弼说「用人而不為之下，則力不為用也」。处在谁的下位，要看这一次任用的是谁、所欲用的是谁的力量。

**形式逻辑**　注文的必要条件

X 人 · U 任用 · L 居于所用者之下 · P 得所用者之力

~~~text
∀ (X : 𝒰) (U L P : X ⟶ X ⟶ Prop), (∀ a b, U(a,b) ⟶ ¬ L(a,b) ⟶ ¬ P(a,b)) ⟶ ∀ a b,
U(a,b) ∧ P(a,b) ⟶ L(a,b)
~~~

**回译**　若任用某人却不处其下便得不到他的力量，则任用某人而已得其力者必已处在这名受任者之下。

**范围与前提**　暂将注文中的「用人」按逐对关系读。由否定的必要条件回到肯定判断使用经典逻辑。未由处下直接担保得力。

[Lean 4 · usingOthersStrength](../../corpus/chapters/Daodejing.lean#L630-L634)　Classical.choice, Quot.sound, propext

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

**几丧三宝与哀者之胜**

《道德經》 · [王弼本 · 第六十九章](<https://zh.wikisource.org/w/index.php?oldid=14096719#六十九章>) · [文求堂本章题 · 原页 98 · PDF 103](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=103>)

> 輕敵幾喪吾寶。

录文经作「禍莫大於輕敵，輕敵幾喪吾寶」。王注却说「不得已而卒至於無敵，斯乃吾之所以為大禍也」，又说「寶，三寶也」。文求堂本原页九八两处均作「無敵」，旁记明说据注文改。此式首项守录文。其后「故抗兵相加，哀者勝矣」，注以相惜而不趋利避害说明胜。

**形式逻辑**　经注异文与用兵

X 用兵的情形 · L 轻敌 · R 几丧三宝 · B 两军相当 · A 哀 · C 相惜 · S 趋利避害 · W 胜

~~~text
∀ (X : 𝒰) (L R B A C S W : X ⟶ Prop), (∀ x, L(x) ⟶ R(x)) ⟶ (∀ x, A(x) ⟶ C(x) ∧ ¬
S(x)) ⟶ (∀ x, B(x) ⟶ C(x) ⟶ ¬ S(x) ⟶ W(x)) ⟶ ∀ x, (L(x) ⟶ R(x)) ∧ (B(x) ∧ A(x) ⟶
C(x) ∧ ¬ S(x) ∧ W(x))
~~~

**回译**　依录文，轻敌就临近丧失三宝。又依末句及其注，若哀使人相惜、不趋利避害，交兵时如此便胜，则交兵而哀者具备这两种举动，因而得胜。

**范围与前提**　「幾喪」合记为临近丧失。L 只指录文所说轻敌，未并入注中卒至无敌的说法。相惜而胜是注中另有解释的一步。

[Lean 4 · facingTheLossOfTheTreasures](../../corpus/chapters/Daodejing.lean#L637-L646)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem facingTheLossOfTheTreasures (X : Type) (L R B A C S W : X → Prop)
    (peril : ∀ x, (L x) → (R x))
    (care : ∀ x, (A x) → (C x) ∧ ¬ (S x))
    (meet : ∀ x, (B x) → (C x) → ¬ (S x) → (W x)) :
    ∀ x, ((L x) → (R x)) ∧ ((B x) ∧ (A x) → (C x) ∧ ¬ (S x) ∧ (W x)) := by
  intro x
  refine ⟨peril x, ?_⟩
  rintro ⟨b, a⟩
  obtain ⟨c, n⟩ := care x a
  exact ⟨c, n, meet x b c n⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-070

**易知、易行与知行各自的阻碍**

《道德經》 · [王弼本 · 第七十章](<https://zh.wikisource.org/w/index.php?oldid=14096719#七十章>) · [文求堂本章题 · 原页 99 · PDF 104](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=104>)

> 吾言甚易知，甚易行。天下莫能知，莫能行。

「甚易知」下，王弼说不出户窥牖而可知，「甚易行」下说无为而成，两处都接四十七章。到「莫能知，莫能行」，他分别用「惑於躁欲」「迷於榮利」解释。章末被褐怀玉又从同尘而无殊解释圣人何以难知。

**形式逻辑**　注文的理由

P 天下听者 · I 不出户可知 · F 无为可成 · E 言易知 · A 言易行 · D 惑于躁欲 · R 迷于荣利 · K 能知其言 · W 能行其言

~~~text
∀ (P : 𝒰) (I F E A : Prop) (D R K W : P ⟶ Prop), (I ⟶ E) ⟶ (F ⟶ A) ⟶ (∀ p, D(p)
⟶ ¬ K(p)) ⟶ (∀ p, R(p) ⟶ ¬ W(p)) ⟶ I ⟶ F ⟶ E ∧ A ∧ ((∀ p, D(p)) ⟶ ∀ p, ¬ K(p)) ∧
((∀ p, R(p)) ⟶ ∀ p, ¬ W(p))
~~~

**回译**　若不出户可知与无为可成分别说明易知、易行，则具备这两项时，可以说其言易知易行。又若躁欲妨知、荣利妨行，则众人都惑于躁欲时莫能知，都迷于荣利时莫能行。

**范围与前提**　易知易行说言，能知能行说听者。按天下莫能的语气，分列各项阻碍遍及听者时才有的全称结果。

[Lean 4 · knowingAndDoingUnderObstacles](../../corpus/chapters/Daodejing.lean#L649-L656)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem knowingAndDoingUnderObstacles (P : Type) (I F E A : Prop) (D R K W : P → Prop)
    (easyKnow : I → E)
    (easyAct : F → A)
    (desire : ∀ p, (D p) → ¬ (K p))
    (profit : ∀ p, (R p) → ¬ (W p)) :
    I → F → E ∧ A ∧ ((∀ p, (D p)) → ∀ p, ¬ (K p)) ∧ ((∀ p, (R p)) → ∀ p, ¬ (W p)) := by
  intro i f
  exact ⟨easyKnow i, easyAct f, fun d p => desire p (d p), fun r p => profit p (r p)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-071

**「不知知病」与「病病」**

《道德經》 · [王弼本 · 第七十一章](<https://zh.wikisource.org/w/index.php?oldid=14096719#七十一章>) · [文求堂本章题 · 原页 100 · PDF 105](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=105>)

> 知不知上，不知知病。

「知不知上，不知知病」可把后句试读作不知而自认知道为病。录文注连写「不知知之不足任則病也」，可以「知之不足任」为宾语。文求堂本原页一〇〇却断「不知知之。不足任。則病也。」经文两之字也是据注文补。下式取第一种试读，接后半「聖人不病，以其病病，是以不病」。

**形式逻辑**　经文后句的推论

P 所论之人，固定一件事 · K 对此事有知 · C 自认有知 · B 患所说的病 · R 把此病当作病 · S 圣人

~~~text
∀ (P : 𝒰) (K C B R S : P ⟶ Prop), (∀ p, ¬ K(p) ∧ C(p) ⟶ B(p)) ⟶ (∀ p, S(p) ⟶
R(p)) ⟶ (∀ p, R(p) ⟶ ¬ B(p)) ⟶ ∀ p, S(p) ⟶ R(p) ∧ ¬ B(p) ∧ (¬ K(p) ⟶ ¬ C(p))
~~~

**回译**　若不知而自认知道便患此病，圣人把这种病当作病，病病者便不病，则圣人能病其病而不患此病，在确实不知的事上也不会自认有知。

**范围与前提**　把「病病」与患病分开，依经文取前者足以免于后者。最后一项只随不知而自认知道即为病的读法而来。另两种注文句读见读本。

[Lean 4 · seeingIllnessAsIllness](../../corpus/chapters/Daodejing.lean#L659-L667)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem seeingIllnessAsIllness (P : Type) (K C B R S : P → Prop)
    (illness : ∀ p, ¬ (K p) ∧ (C p) → (B p))
    (sees : ∀ p, (S p) → (R p))
    (well : ∀ p, (R p) → ¬ (B p)) :
    ∀ p, (S p) → (R p) ∧ ¬ (B p) ∧ (¬ (K p) → ¬ (C p)) := by
  intro p s
  have r := sees p s
  have b := well p r
  exact ⟨r, b, fun k c => b (illness p ⟨k, c⟩)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-072

**自知、自爱与不显威**

《道德經》 · [王弼本 · 第七十二章](<https://zh.wikisource.org/w/index.php?oldid=14096719#七十二章>) · [文求堂本章题 · 原页 100 · PDF 105](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=105>)

> 聖人自知不自見，自愛不自貴

王弼从「民不畏威」讲到威不能制民、民不能堪威、上下大溃，收作「威力不可任也」。末句将自知与不自见并说，将自爱与不自贵并说。王弼在不自见下注「不自見其所知，以光耀行威也」。

**形式逻辑**　经注合读

P 所论之人 · s 本章圣人 · K 自知 · D 自见其所知 · W 炫耀所知以行威 · L 自爱 · V 自贵

~~~text
∀ (P : 𝒰) (s : P) (K D W L V : P ⟶ Prop), (K(s) ∧ ¬ D(s)) ⟶ (L(s) ∧ ¬ V(s)) ⟶ (∀
p, W(p) ⟶ D(p)) ⟶ K(s) ∧ ¬ W(s) ∧ L(s) ∧ ¬ V(s)
~~~

**回译**　若圣人自知而不自见，自爱而不自贵，炫耀所知以行威又要先把所知表现出来，则此人能够自知，且不炫耀所知以行威，亦自爱而不自贵。

**范围与前提**　D 是经文的自见，按注读成显出自己所知。W 只记以这种显耀来行威。

[Lean 4 · knowingWithoutDisplaying](../../corpus/chapters/Daodejing.lean#L670-L675)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem knowingWithoutDisplaying (P : Type) (s : P) (K D W L V : P → Prop)
    (know : (K s) ∧ ¬ (D s))
    (love : (L s) ∧ ¬ (V s))
    (showing : ∀ p, (W p) → (D p)) :
    (K s) ∧ ¬ (W s) ∧ (L s) ∧ ¬ (V s) := by
  exact ⟨know.1, fun w => know.2 (showing s w), love⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-073

**勇之所施与杀、活**

《道德經》 · [王弼本 · 第七十三章](<https://zh.wikisource.org/w/index.php?oldid=14096719#七十三章>) · [文求堂本章题 · 原页 101 · PDF 106](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=106>)

> 勇於敢則殺，勇於不敢則活。

两句都称勇，王弼说「俱勇而所施者異」。前句杀，注曰「必不得其死也」，后句活，注曰「必齊命也」。所以接着的「此兩者，或利或害」也要分辨勇用在何处。再往下才问「天之所惡，孰知其故？」

**形式逻辑**　注文的解释

X 施勇的场合 · D 勇于敢 · R 勇于不敢 · C 具勇 · K 杀 · L 活 · F 不得其死 · E 齐命

~~~text
∀ (X : 𝒰) (D R C K L F E : X ⟶ Prop), (∀ x, D(x) ∨ R(x) ⟶ C(x)) ⟶ (∀ x, D(x) ⟶
K(x)) ⟶ (∀ x, R(x) ⟶ L(x)) ⟶ (∀ x, K(x) ⟶ F(x)) ⟶ (∀ x, L(x) ⟶ E(x)) ⟶ ∀ x,
(D(x) ⟶ C(x) ∧ F(x)) ∧ (R(x) ⟶ C(x) ∧ E(x))
~~~

**回译**　依「俱勇」与王注对杀、活的解释，勇于敢者有勇而不得其死，勇于不敢者也有勇而能齐命。

**范围与前提**　将勇于敢、勇于不敢分列为两种施勇。每一式从所施说到结果，保留王弼用来解释杀、活的措辞。

[Lean 4 · courageAndItsApplication](../../corpus/chapters/Daodejing.lean#L678-L687)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem courageAndItsApplication (X : Type) (D R C K L F E : X → Prop)
    (both : ∀ x, (D x) ∨ (R x) → (C x))
    (dare : ∀ x, (D x) → (K x))
    (hold : ∀ x, (R x) → (L x))
    (death : ∀ x, (K x) → (F x))
    (life : ∀ x, (L x) → (E x)) :
    ∀ x, ((D x) → (C x) ∧ (F x)) ∧ ((R x) → (C x) ∧ (E x)) := by
  intro x
  exact ⟨fun d => ⟨both x (.inl d), death x (dare x d)⟩,
         fun r => ⟨both x (.inr r), life x (hold x r)⟩⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-074

**以死相惧的前提**

《道德經》 · [王弼本 · 第七十四章](<https://zh.wikisource.org/w/index.php?oldid=14096719#七十四章>) · [文求堂本章题 · 原页 103 · PDF 108](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=108>)

> 民不畏死，奈何以死懼之？

「民不畏死，奈何以死懼之？」句中的「之」承接不畏死的民。随后的「若使民常畏死」另起设想，末了才用代大匠斲者很少不伤手来讲代司杀者行杀。此处按章首的反问展开用死相惧的前提。

**形式逻辑**　反问的重构

X 此处所说的百姓 · F 畏死 · D 能以死使其恐惧

~~~text
∀ (X : 𝒰) (F D : X ⟶ Prop), (∀ x, D(x) ⟶ F(x)) ⟶ ¬ (∃ x, F(x)) ⟶ ¬ (∃ x, D(x))
~~~

**回译**　若能以死吓住某人先要此人畏死，而群体中无人畏死，则群体中没有人能被这种手段吓住。

**范围与前提**　「民不畏死」按该群体无人畏死读。将畏死看作此种威吓奏效的先决条件。如果只说有些人不怕死，结论也只能限于那些人。

调用　[DDJ-050 · 无死地与无所容刃](#ddj-050)

[Lean 4 · deathAsDeterrent](../../corpus/chapters/Daodejing.lean#L690-L693)　无公理依赖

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

**食税、有为、厚求生怎样及于百姓**

《道德經》 · [王弼本 · 第七十五章](<https://zh.wikisource.org/w/index.php?oldid=14096719#七十五章>) · [文求堂本章题 · 原页 104 · PDF 109](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=109>)

> 民之饑，以其上食稅之多，是以饑。

经文由民饥说到民难治、民轻死，三句都把缘由写在「其上」一边。王弼总括为「皆由上不由其下也」。尤其「民之輕死，以其上求生之厚，是以輕死」，求生之厚的与轻死的分属上下。第五十章注文所举为甘饵而犯险，求生、入死地却在同一身上。

**形式逻辑**　并列推论

U 在上者 · P 百姓群体 · R(u,p) u 居于 p 之上 · T 食税多 · A 多所施为 · S 厚求自身之生 · H 民饥 · D 民难治 · L 民轻死

~~~text
∀ (U P : 𝒰) (R : U ⟶ P ⟶ Prop) (T A S : U ⟶ Prop) (H D L : P ⟶ Prop), (∀ u p,
R(u,p) ⟶ T(u) ⟶ H(p)) ⟶ (∀ u p, R(u,p) ⟶ A(u) ⟶ D(p)) ⟶ (∀ u p, R(u,p) ⟶ S(u) ⟶
L(p)) ⟶ ∀ u p, R(u,p) ⟶ T(u) ∧ A(u) ∧ S(u) ⟶ H(p) ∧ D(p) ∧ L(p)
~~~

**回译**　若食税多使治下百姓饥，有为使民难治，厚求自身之生又使民轻死，则对同一在上者及其百姓，三项做法齐备时，饥、难治、轻死都落在治下百姓身上。

**范围与前提**　每项原因的主语是在上者，每项结果的主语是其治下百姓。三项并用以显明这种对应，各句单独也有其条件。

[Lean 4 · rulersAndPeople](../../corpus/chapters/Daodejing.lean#L696-L702)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem rulersAndPeople (U P : Type) (R : U → P → Prop) (T A S : U → Prop) (H D L : P → Prop)
    (food : ∀ u p, (R u p) → (T u) → (H p))
    (rule : ∀ u p, (R u p) → (A u) → (D p))
    (death : ∀ u p, (R u p) → (S u) → (L p)) :
    ∀ u p, (R u p) → (T u) ∧ (A u) ∧ (S u) → (H p) ∧ (D p) ∧ (L p) := by
  rintro u p r ⟨t, a, s⟩
  exact ⟨food u p r t, rule u p r a, death u p r s⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-076

**同一人的生时与死时**

《道德經》 · [王弼本 · 第七十六章](<https://zh.wikisource.org/w/index.php?oldid=14096719#七十六章>) · [文求堂本章题 · 原页 104 · PDF 109](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=109>)

> 人之生也柔弱，其死也堅強。

「人之生也柔弱，其死也堅強」，先就「其」所指的同一人分生时、死时。草木一段又说柔脆、枯槁，才概括为生之徒、死之徒。到章末的上下，王弼改以树木的本和枝条分处来讲。这里截取人的一例。

**形式逻辑**　时点与分类

X 人 · T 时点 · S 身体柔弱 · H 身体僵硬 · p 此人 · a b 生时与死时

~~~text
∀ (X T : 𝒰) (S H : X ⟶ T ⟶ Prop) (p : X) (a b : T), S(p,a) ⟶ H(p,b) ⟶ (∀ t,
S(p,t) ⟶ ¬ H(p,t)) ⟶ a ≠ b ∧ ¬ (∀ t u, S(p,t) ↔ S(p,u))
~~~

**回译**　若此人于生时柔弱、于死时僵硬，且同一时点不能兼有二者，则所取两时有别，此人的柔弱状况也不可能在各时点都相同。

**范围与前提**　假定同一身体同一时点在所说意义下柔与僵硬互斥。这里只考察人的一例，后文对兵与木的类推另须根据。

[Lean 4 · oneBodyAcrossLifeAndDeath](../../corpus/chapters/Daodejing.lean#L705-L713)　无公理依赖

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

**「損有餘而補不足」的所损与所补**

《道德經》 · [王弼本 · 第七十七章](<https://zh.wikisource.org/w/index.php?oldid=14096719#七十七章>) · [文求堂本章题 · 原页 105 · PDF 110](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=110>)

> 天之道，損有餘而補不足。

张弓时「高者抑之，下者舉之」，由高下再说有余、不足。天之道所损的是有余者，到了「損不足以奉有餘」，不足者反在损的位置。下文从所奉者转到「孰能有餘以奉天下」，王弼由人各有其身说到无私与均。

**形式逻辑**　张弓、损补与所奉

X 损补所及 · E 有余 · N 不足 · L 天道损之 · B 天道补之 · F 人道损前者以奉后者

~~~text
∀ (X : 𝒰) (E N L B : X ⟶ Prop) (F : X ⟶ X ⟶ Prop), (∀ x, E(x) ⟶ L(x)) ⟶ (∀ x,
N(x) ⟶ B(x)) ⟶ (∀ x y, F(x,y) ⟶ N(x) ∧ E(y)) ⟶ ∀ x y, F(x,y) ⟶ B(x) ∧ L(y)
~~~

**回译**　若天之道损有余、补不足，且这里人之道所损的是不足者，所奉的是有余者，则就一次这样的损奉而言，所损者正是天之道所补，所奉者正是天之道所损。

**范围与前提**　末一项前提取经文紧接着说的「損不足以奉有餘」。F 只指这里所说的损奉。末句再转到奉天下，受者的范围已经换了。

[Lean 4 · objectsOfGiving](../../corpus/chapters/Daodejing.lean#L716-L722)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem objectsOfGiving (X : Type) (E N L B : X → Prop) (F : X → X → Prop)
    (less : ∀ x, E x → L x) (supply : ∀ x, N x → B x)
    (human : ∀ x y, F x y → N x ∧ E y) :
    ∀ x y, F x y → B x ∧ L y := by
  intro x y give
  have h := human x y give
  exact ⟨supply x h.1,less y h.2⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-078

**水的柔弱与攻坚之效**

《道德經》 · [王弼本 · 第七十八章](<https://zh.wikisource.org/w/index.php?oldid=14096719#七十八章>) · [文求堂本章题 · 原页 106 · PDF 111](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=111>)

> 天下莫柔弱於水，而攻堅強者，莫之能勝

经文先以水为天下至柔弱者，再说用于攻坚强时「莫之能勝」，续以「其無以易之」。王弼指明其字说水，「用水之柔弱，無物可以易之也」。两个比较中，同一水先以柔弱见称，再以柔弱见用。

**形式逻辑**　比较关系

X 所比的事物 · w 水 · S(x,y) x 比 y 柔弱 · B(x,y) x 在攻坚上胜于 y · R(x,y) x 可取代 y 的此种用处

~~~text
∀ (X : 𝒰) (w : X) (S B R : X ⟶ X ⟶ Prop), (∀ x, ¬ S(x,w)) ⟶ (∀ x, ¬ B(x,w)) ⟶ (∀
x, x ≠ w ⟶ ¬ R(x,w)) ⟶ ∀ x, x ≠ w ⟶ ¬ S(x,w) ∧ ¬ B(x,w) ∧ ¬ R(x,w)
~~~

**回译**　若无物比水柔弱，无物在攻坚上胜过水，又依注无别物可代替水的这一用处，则对任一别物，三项比较都可回到同一水上。

**范围与前提**　「莫之能勝」只取无物胜水，容许并列。「其無以易之」另据经注给出，比较所取的用途只限攻坚。

[Lean 4 · waterInBothComparisons](../../corpus/chapters/Daodejing.lean#L725-L730)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem waterInBothComparisons (X : Type) (w : X) (S B R : X → X → Prop)
    (soft : ∀ x, ¬ (S x w))
    (effect : ∀ x, ¬ (B x w))
    (use : ∀ x, x ≠ w → ¬ (R x w)) :
    ∀ x, x ≠ w → ¬ (S x w) ∧ ¬ (B x w) ∧ ¬ (R x w) := by
  exact fun x n => ⟨soft x, effect x, use x n⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-079

**和大怨以后，伤未复而有余怨**

《道德經》 · [王弼本 · 第七十九章](<https://zh.wikisource.org/w/index.php?oldid=14096719#七十九章>) · [文求堂本章题 · 原页 106 · PDF 111](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=111>)

> 和大怨，必有餘怨，安可以為善？

「和大怨，必有餘怨」之间，王弼补出「而德和之，其傷不復，故有餘怨也」。大怨已经调和，所受的伤却还在。到「安可以為善？」以下，执左契转向「防怨之所由生」，有德司契，着眼处又早于和解之时。

**形式逻辑**　注文的理由

X 事 · P 所涉之人 · A 大怨已至 · H 以德和解 · I(x,p) p 因此事受伤 · F(x,p) 所受之伤已复 · R(x,p) p 在此事中仍怀余怨

~~~text
∀ (X P : 𝒰) (A H : X ⟶ Prop) (I F R : X ⟶ P ⟶ Prop), (∀ x, A(x) ⟶ H(x) ⟶ ∃ p,
I(x,p) ∧ ¬ F(x,p)) ⟶ (∀ x p, I(x,p) ⟶ ¬ F(x,p) ⟶ R(x,p)) ⟶ ∀ x, A(x) ∧ H(x) ⟶ ∃
p, I(x,p) ∧ ¬ F(x,p) ∧ R(x,p)
~~~

**回译**　若大怨已至，虽以德和解，仍有人所受之伤未复，且受伤未复者因而怀怨，则每件这样和解的大怨中，都有仍带伤而怀余怨的人。

**范围与前提**　依「其傷不復」将伤与余怨记到同一人。余怨如何影响这次处置的评价，经文又以反问接到持契防怨。

[Lean 4 · hurtAfterSettlement](../../corpus/chapters/Daodejing.lean#L733-L739)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem hurtAfterSettlement (X P : Type) (A H : X → Prop) (I F R : X → P → Prop)
    (hurt : ∀ x, (A x) → (H x) → ∃ p, (I x p) ∧ ¬ (F x p))
    (remaining : ∀ x p, (I x p) → ¬ (F x p) → (R x p)) :
    ∀ x, (A x) ∧ (H x) → ∃ p, (I x p) ∧ ¬ (F x p) ∧ (R x p) := by
  rintro x ⟨a, h⟩
  obtain ⟨p, i, f⟩ := hurt x a h
  exact ⟨p, i, f, remaining x p i f⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-080

**有舟舆而无所乘**

《道德經》 · [王弼本 · 第八十章](<https://zh.wikisource.org/w/index.php?oldid=14096719#八十章>) · [文求堂本章题 · 原页 107 · PDF 112](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=112>)

> 雖有舟輿，無所乘之

章首先说有什伯之器而不用，接着说重死而不远徙。「雖有舟輿，無所乘之」与「雖有甲兵，無所陳之」相连。末了邻国相望、鸡犬相闻，民至老死不相往来，王弼收在「無所欲求」。前面舟舆已经具备，仍没有乘用的需要。

**形式逻辑**　经注合读

X 此国已有或可有的舟舆 · H 已有此物 · N 有乘用此物的需要 · U 乘用此物

~~~text
∀ (X : 𝒰) (H N U : X ⟶ Prop), (∃ x, H(x)) ⟶ (∀ x, H(x) ⟶ ¬ N(x)) ⟶ (∀ x, U(x) ⟶
N(x)) ⟶ (∃ x, H(x) ∧ ¬ N(x) ∧ ¬ U(x)) ∧ ¬ (∃ x, H(x) ∧ U(x))
~~~

**回译**　若此国已有舟舆而没有乘用这些舟舆的需要，又按此处有需要才乘用来读，便有备着而用不着、也未乘用的舟舆，且现有的舟舆都没有被乘用。

**范围与前提**　「無所乘之」先读成无所需用。由无需要说到无实际乘用，另取民安其居、按需而用的解释条件。

[Lean 4 · needForBoatsAndCarriages](../../corpus/chapters/Daodejing.lean#L742-L749)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem needForBoatsAndCarriages (X : Type) (H N U : X → Prop)
    (available : ∃ x, (H x))
    (need : ∀ x, (H x) → ¬ (N x))
    (ride : ∀ x, (U x) → (N x)) :
    (∃ x, (H x) ∧ ¬ (N x) ∧ ¬ (U x)) ∧ ¬ (∃ x, (H x) ∧ (U x)) := by
  have unused : ∀ x, H x → ¬ U x := fun x h u => need x h (ride x u)
  obtain ⟨x, h⟩ := available
  exact ⟨⟨x, h, need x h, unused x h⟩, fun ⟨y, k, u⟩ => unused y k u⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## DDJ-081

**信言、善者与知者的三组复句**

《道德經》 · [王弼本 · 第八十一章](<https://zh.wikisource.org/w/index.php?oldid=14096719#八十一章>) · [文求堂本章题 · 原页 108 · PDF 113](<https://upload.wikimedia.org/wikipedia/commons/f/f6/NLC416-15jh009726-106882_%E8%80%81%E5%AD%90%E7%8E%8B%E5%BC%BC%E6%B3%A8.pdf#page=113>)

> 信言不美，美言不信。善者不辯，辯者不善。

「信言不美」下注「實在質也」，「美言不信」下注「本在樸也」。第二组善者与辩者在录文及文求堂本原页一〇八均无随句注。下文再说「知者不博，博者不知」，「極在一也」注在「知者不博」之下。第一组所论为言，后两组所论为人。第五十六章两句互推的形式可逐组使用。

**形式逻辑**　平行句的推论

X 言辞 · Y 人 · T 信实 · B 华美 · G 善 · D 辩 · K 知 · E 博

~~~text
∀ (X Y : 𝒰) (T B : X ⟶ Prop) (G D K E : Y ⟶ Prop), (∀ x, T(x) ⟶ ¬ B(x)) ⟶ (∀ y,
G(y) ⟶ ¬ D(y)) ⟶ (∀ y, K(y) ⟶ ¬ E(y)) ⟶ (∀ x, B(x) ⟶ ¬ T(x)) ∧ (∀ y, D(y) ⟶ ¬
G(y)) ∧ (∀ y, E(y) ⟶ ¬ K(y))
~~~

**回译**　若凡信言皆不美、善者皆不辩、知者皆不博，则凡美言皆不信、辩者皆不善、博者皆不知。

**范围与前提**　「美」取辞采华美之义。每组内固定两个谓词的词义和量域。只要每组第一句成立，第二句便可由同一对象不能兼具两项性质推出。

调用　[DDJ-056 · 知者不言与言者不知](#ddj-056)

[Lean 4 · threeExclusions](../../corpus/chapters/Daodejing.lean#L752-L759)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem threeExclusions :
    ∀ (X Y : Type) (T B : X → Prop) (G D K E : Y → Prop), (∀ x, T x → ¬ B x) → (∀ y, G
    y → ¬ D y) → (∀ y, K y → ¬ E y) → (∀ x, B x → ¬ T x) ∧ (∀ y, D y → ¬ G y) ∧ (∀ y, E
    y → ¬ K y) := by
  intro X Y T B G D K E plain good knowing
  exact ⟨(knowledgeAndSpeech X T B).mp plain,
         (knowledgeAndSpeech Y G D).mp good,
         (knowledgeAndSpeech Y K E).mp knowing⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)
