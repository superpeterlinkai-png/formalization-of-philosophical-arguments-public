# 宋明理學 · Song and Ming thought

[中国哲学导读](../CHINESE.md) · [总索引](../INDEX.md) · [版本](../SOURCES.md) · [形式记号与检查](../../corpus/chapters/README.md) · [Lean 源码](../../corpus/chapters/SongMing.lean)

周敦颐、张载、朱熹、王守仁的八组文本。每条中的量词和符号依本条解释，跨条引用见证明下的链接。

## 目录

| 章篇 | 条目 |
| --- | --- |
| 周敦颐 · 太极图说 | [SMR-001](#smr-001) · [SMR-002](#smr-002) |
| 周敦颐 · 通书 | [SMR-003](#smr-003) · [SMR-004](#smr-004) · [SMR-005](#smr-005) · [SMR-006](#smr-006) · [SMR-007](#smr-007) · [SMR-008](#smr-008) |
| 张载 · 正蒙 | [SMR-009](#smr-009) · [SMR-010](#smr-010) · [SMR-011](#smr-011) · [SMR-012](#smr-012) · [SMR-013](#smr-013) |
| 张载 · 西铭 | [SMR-014](#smr-014) · [SMR-015](#smr-015) |
| 朱熹 · 论语集注 | [SMR-016](#smr-016) · [SMR-017](#smr-017) · [SMR-018](#smr-018) · [SMR-019](#smr-019) |
| 朱熹 · 大学章句 | [SMR-020](#smr-020) · [SMR-021](#smr-021) · [SMR-022](#smr-022) · [SMR-023](#smr-023) · [SMR-024](#smr-024) · [SMR-025](#smr-025) |
| 王守仁 · 传习录 | [SMR-026](#smr-026) · [SMR-027](#smr-027) · [SMR-028](#smr-028) · [SMR-029](#smr-029) · [SMR-030](#smr-030) · [SMR-031](#smr-031) |
| 王守仁 · 大学问 | [SMR-032](#smr-032) · [SMR-033](#smr-033) · [SMR-034](#smr-034) · [SMR-035](#smr-035) · [SMR-036](#smr-036) |

表中编号可跳至相应条目。下文各节可展开查看完整证明。

## SMR-001

**从动极到复动**

周敦頤 · 《周元公集》卷一 · [《周元公集》卷一 · 太極圖說 · 動極](<https://zh.wikisource.org/w/index.php?oldid=1614594>)

> 動極而靜，靜而生陰，靜極復動

项目所据《周元公集》卷一先说「自無極而為太極」，再从太极之动讲到阳与阴。「動極而靜」给出静的开始，「靜而生陰」落在静这一段中，要到「靜極」才说「復動」。下式把一段的开头和达到极处合写，末项还追到下一次动极。

**形式逻辑**　阶段关系

T 阶段 · R 到下一极点 · M 动极 · S 静极 · Y 该静段生阴

~~~text
∀ (T : 𝒰) (R : T → T → Prop) (M S Y : T → Prop), (∀ t, M(t) ⟶ ∃ u, R(t,u) ∧ S(u)
∧ Y(u)) ⟶ (∀ u, S(u) ⟶ ∃ v, R(u,v) ∧ M(v)) ⟶ ∀ t, M(t) ⟶ ∃ u v, R(t,u) ∧ S(u) ∧
Y(u) ∧ R(u,v) ∧ M(v)
~~~

**回译**　若每一动极之后可达一个生阴的静极，每一静极之后可达动极，那么从任一动极出发，能找到这样的静极和随后一个动极。

**范围与前提**　把初静至静极合记为一段，并假定能行至其极。末段重现动相，未要求回到同一时刻。

[Lean 4 · returnToMotion](../../corpus/chapters/SongMing.lean#L6-L13)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem returnToMotion {T : Type} (R : T → T → Prop) (M S Y : T → Prop)
    (turn : ∀ t, M t → ∃ u, R t u ∧ S u ∧ Y u)
    (resume : ∀ u, S u → ∃ v, R u v ∧ M v) :
    ∀ t, M t → ∃ u v, R t u ∧ S u ∧ Y u ∧ R u v ∧ M v := by
  intro t ht
  obtain ⟨u, hu, hs, hy⟩ := turn t ht
  obtain ⟨v, hv, hm⟩ := resume u hs
  exact ⟨u, v, hu, hs, hy, hv, hm⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-002

**动静互根与同时俱有**

周敦頤 · 《周元公集》卷一 · [《周元公集》卷一 · 太極圖說 · 互根](<https://zh.wikisource.org/w/index.php?oldid=1614594>)

> 一動一靜，互為其根

前句在「極」处写出动静的转换，接着说「一動一靜，互為其根」。《通书》〈动静〉又说水阴根阳、火阳根阴。这里先取前句中两相依次相承的关系，查它是否一定要把两相安在同一位置上。

**形式逻辑**　反模型

i 布尔值标记的两相 · M 动 · S 静 · !i 另一相

~~~text
∃ M S : 𝔹 → Prop, M(false) ∧ (∀ i, M(i) ⟶ S(!i)) ∧ (∀ i, S(i) ⟶ M(!i)) ∧ ¬ (∃ i,
M(i) ∧ S(i))
~~~

**回译**　可在两个位置上解释动和静。第一处有动，任一处有动则另一处有静，任一处有静则另一处有动，两处都不兼有动静。

**范围与前提**　只检验相互交替是否迫使两相同时出现。“根”的本体论含义尚待另释。

[Lean 4 · alternation](../../corpus/chapters/SongMing.lean#L16-L24)　propext

<details>
<summary>查看完整证明</summary>

~~~lean
theorem alternation : ∃ M S : Bool → Prop, M false ∧ (∀ i, M i → S (!i)) ∧
    (∀ i, S i → M (!i)) ∧ ¬ (∃ i, M i ∧ S i) := by
  refine ⟨fun i => i = false, fun i => i = true, rfl, ?_, ?_, ?_⟩
  · intro i h
    cases i <;> simp_all
  · intro i h
    cases i <;> simp_all
  · rintro ⟨i, h, k⟩
    exact Bool.false_ne_true (Eq.trans (Eq.symm h) k)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-003

**静时由虚而明通**

周敦頤 · 《周元公集》卷一 · [《周元公集》卷一 · 通書 · 聖學第二十](<https://zh.wikisource.org/w/index.php?oldid=1614594>)

> 靜虛則明，明則通

《通书》〈圣学〉起问「聖可學乎」，继而问为学之要。答到无欲，在静时便说虚。由虚说到明，由明再说通，明是静虚与通之间的一步。

**形式逻辑**　条件推论

V 静虚 · M 明 · T 通

~~~text
∀ V M T : Prop, (V ⟶ M) ⟶ (M ⟶ T) ⟶ V ⟶ M ∧ T
~~~

**回译**　静虚能致明，明能致通。在这两项条件下，静虚兼得明、通。

**范围与前提**　符号属于同一修习者。“静虚”本身没有推出无欲的逆向含义。

用于　[SMR-005 · 无欲在动静中的两种表现](#smr-005)

[Lean 4 · stillness](../../corpus/chapters/SongMing.lean#L27-L29)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem stillness (V M T : Prop) (light : V → M) (reach : M → T) (v : V) : M ∧ T := by
  have m := light v
  exact ⟨m, reach m⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-004

**动时由直而公溥**

周敦頤 · 《周元公集》卷一 · [《周元公集》卷一 · 通書 · 聖學第二十](<https://zh.wikisource.org/w/index.php?oldid=1614594>)

> 動直則公，公則溥

「動直」同「靜虛」一起承接无欲。周敦颐先从动直说到公，再从公说到溥。把行事时的直理解为无私曲，才有了从公说到能广及的根据。

**形式逻辑**　条件推论

D 动直 · G 公 · P 溥

~~~text
∀ D G P : Prop, (D ⟶ G) ⟶ (G ⟶ P) ⟶ D ⟶ G ∧ P
~~~

**回译**　由动直得公，由公得溥。因此动直时公、溥兼具。

**范围与前提**　此处的“公”用在行动上。下文《公明》还会区分公于己与公于人。

用于　[SMR-005 · 无欲在动静中的两种表现](#smr-005)

[Lean 4 · action](../../corpus/chapters/SongMing.lean#L32-L34)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem action (D G P : Prop) (fair : D → G) (extend : G → P) (d : D) : G ∧ P := by
  have g := fair d
  exact ⟨g, extend g⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-005

**无欲在动静中的两种表现**

周敦頤 · 《周元公集》卷一 · [《周元公集》卷一 · 通書 · 聖學第二十](<https://zh.wikisource.org/w/index.php?oldid=1614594>)

> 無欲則靜虛、動直

「一為要」接着以无欲释一。下一句从无欲同时引出静时之虚和动时之直。写到明通公溥，四个字又把下文两条推论所得聚到同一位学习者身上。

**形式逻辑**　合并推论

W 无欲 · V 静虚 · D 动直 · M 明 · T 通 · G 公 · P 溥

~~~text
∀ W V D M T G P : Prop, (W ⟶ V ∧ D) ⟶ (V ⟶ M) ⟶ (M ⟶ T) ⟶ (D ⟶ G) ⟶ (G ⟶ P) ⟶ W
⟶ (M ∧ T) ∧ (G ∧ P)
~~~

**回译**　若无欲便静虚而动直，静虚则明、明则通，动直则公、公则溥，那么无欲者兼有明与通、公与溥。

**范围与前提**　以静时、动时各有的表现合写为两种能力。公式保留这两组理由，没有让明推出公。

调用　[SMR-003 · 静时由虚而明通](#smr-003) · [SMR-004 · 动时由直而公溥](#smr-004)

[Lean 4 · fourAttainments](../../corpus/chapters/SongMing.lean#L37-L41)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem fourAttainments (W V D M T G P : Prop) (root : W → V ∧ D)
    (vm : V → M) (mt : M → T) (dg : D → G) (gp : G → P) (w : W) :
    (M ∧ T) ∧ (G ∧ P) := by
  obtain ⟨v, d⟩ := root w
  exact ⟨stillness V M T vm mt v, action D G P dg gp d⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-006

**“庶矣乎”的分寸**

周敦頤 · 《周元公集》卷一 · [《周元公集》卷一 · 通書 · 聖學第二十](<https://zh.wikisource.org/w/index.php?oldid=1614594>)

> 明通公溥，庶矣乎！

〈圣学〉说圣可学，这是答第一问。「明通公溥，庶矣乎！」却在说依此要领去学可望达到的地步。下式取「庶」为接近，检验按这层语气能否径称已成圣。

**形式逻辑**　反模型

F 兼具四项 · N 近圣 · S 已成圣

~~~text
∃ F N S : Prop, F ∧ (F ⟶ N) ∧ N ∧ ¬ S
~~~

**回译**　存在四项俱备且由此足以近圣、却还未成圣的赋值。

**范围与前提**　把“庶”暂读为庶几近圣。反模型检验这个读法允许什么，不是对某位学者的断语。

[Lean 4 · approach](../../corpus/chapters/SongMing.lean#L44-L45)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem approach : ∃ F N S : Prop, F ∧ (F → N) ∧ N ∧ ¬ S := by
  exact ⟨True, True, False, trivial, fun f => f, trivial, id⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-007

**公于人与公于己的两个方向**

周敦頤 · 《周元公集》卷一 · [《周元公集》卷一 · 通書 · 公明第二十一](<https://zh.wikisource.org/w/index.php?oldid=1614594>)

> 公於己者公於人，未有不公於己而能公於人也

〈公明〉开头先从公于己说到公于人，继而排除「不公於己而能公於人」。末一句有个「能」字。把两处都读作稳定能力，才可往来检验公于己和公于人这两个条件。

**形式逻辑**　否定范围

A 能公于己 · B 能公于人 · Decidable 对 A 有肯定或否定的判定

~~~text
∀ A B : Prop, Decidable(A) ⟶ (A ⟶ B) ⟶ ¬ (¬ A ∧ B) ⟶ (A ↔ B)
~~~

**回译**　若能否公于己可判定，能公于己者都能公于人，且无不能公于己却能公于人的情形，则能公于己与能公于人互为条件。

**范围与前提**　将“公于人”与“能公于人”同读为稳定能力。逆向先得到非非 A，判定条件由重构者补入。

[Lean 4 · fairBothWays](../../corpus/chapters/SongMing.lean#L48-L53)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem fairBothWays (A B : Prop) (d : Decidable A) (f : A → B) (ban : ¬ (¬ A ∧ B)) :
    A ↔ B := by
  refine ⟨f, fun b => ?_⟩
  cases d with
  | isTrue h => exact h
  | isFalse h => exact (ban ⟨h, b⟩).elim
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-008

**颜回居陋巷而不改其乐**

周敦頤 · 《周元公集》卷一 · [《周元公集》卷一 · 通書 · 顏子第二十三](<https://zh.wikisource.org/w/index.php?oldid=1614594>)

> 見其大則心泰，心泰則無不足

〈颜子〉从陋巷不改其乐问到颜子何以不求富贵，先说见其大而忘其小，再经心泰、无不足，推到面对不同处境而处之一。本页在「富貴」后作「貧賊」，依四库本《周元公集》卷一电子录文读作贫贱。

**形式逻辑**　释经推论

G 见其大 · H 心泰 · E 无不足 · Q 境遇 · A 安处 · r、p 两种境遇

~~~text
∀ (Q : 𝒰) (G H E : Prop) (A : Q → Prop) (r p : Q), (G ⟶ H) ⟶ (H ⟶ E) ⟶ (E ⟶ ∀ q,
A(q)) ⟶ G ⟶ A(r) ∧ A(p)
~~~

**回译**　若见大使心泰，心泰使无不足，而无不足能安处所论各境，则见大者在指定的两种境遇下均能安处。

**范围与前提**　用 Q 限定要考察的境遇。r、p 用来分别表示富贵与贫贱，公式本身容许二者相同。把处之一读成各境均可安处，尚未表示下文的「能化而齊」。

[Lean 4 · yanHui](../../corpus/chapters/SongMing.lean#L56-L60)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem yanHui {Q : Type} (G H E : Prop) (A : Q → Prop) (r p : Q)
    (ease : G → H) (full : H → E) (settled : E → ∀ q, A q) (g : G) :
    A r ∧ A p := by
  have allCases := settled (full (ease g))
  exact ⟨allCases r, allCases p⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-009

**聚散的必然性放在哪里**

張載 · 《正蒙》 · [《正蒙》太和篇第一 · 聚散段](<https://zh.wikisource.org/w/index.php?oldid=2589369>)

> 氣不能不聚而為萬物，萬物不能不散而為太虛

张载先说天地之气聚散百端，都是「順而不妄」。说到气聚而为万物、万物散而为太虚，各用一次「不能不」，再以「不得已而然」总说出入。为保存这两个不能不，式中让每一合乎所述之理的历程都能找出相承的两段。

**形式逻辑**　模态重构

W 历程 · T 阶段 · L 合乎此理 · R 在该历程中早于 · Q 气 · F 成物 · V 散为太虚

~~~text
∀ (W T : 𝒰) (L : W → Prop) (R : W → T → T → Prop) (Q F V : W → T → Prop), (∀ w,
L(w) ⟶ ∀ t, Q(w,t) ⟶ ∃ u, R(w,t,u) ∧ F(w,u)) ⟶ (∀ w, L(w) ⟶ ∀ u, F(w,u) ⟶ ∃ v,
R(w,u,v) ∧ V(w,v)) ⟶ ∀ w, L(w) ⟶ ∀ t, Q(w,t) ⟶ ∃ u v, R(w,t,u) ∧ F(w,u) ∧
R(w,u,v) ∧ V(w,v)
~~~

**回译**　若每一合规律历程中有气就会在以后成物，成物又会在以后散为太虚，则每一这样的历程在有气之后都有依次成物、复散的阶段。

**范围与前提**　用所有许可历程解释必然。历程的许可条件由解释者指定，R 的时间意义取自读法。两次“以后”没有给出统一时限。

用于　[SMR-010 · 复散之后仍有气](#smr-010)

[Lean 4 · gatherDisperse](../../corpus/chapters/SongMing.lean#L63-L70)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem gatherDisperse {W T : Type} (L : W → Prop) (R : W → T → T → Prop) (Q F V : W → T → Prop)
    (gather : ∀ w, L w → ∀ t, Q w t → ∃ u, R w t u ∧ F w u)
    (scatter : ∀ w, L w → ∀ u, F w u → ∃ v, R w u v ∧ V w v) :
    ∀ w, L w → ∀ t, Q w t → ∃ u v, R w t u ∧ F w u ∧ R w u v ∧ V w v := by
  intro w legal t q
  obtain ⟨u, first, f⟩ := gather w legal t q
  obtain ⟨v, second, hv⟩ := scatter w legal u f
  exact ⟨u, v, first, f, second, hv⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-010

**复散之后仍有气**

張載 · 《正蒙》 · [《正蒙》太和篇第一 · 太虚与气](<https://zh.wikisource.org/w/index.php?oldid=2589369>)

> 太虛不能無氣

「太虛不能無氣」在两个「不能不」之前。把这一句用回物散为太虚的一刻，便知道气仍在。再接上同段的「散入無形」，可在历程中同时指出气和无形。这里的无形就复散说。

**形式逻辑**　推论与反例

W 历程 · T 阶段 · L 合乎此理 · R 在该历程中早于 · Q 有气 · F 成物 · V 散为太虚 · H 有形

~~~text
∀ (W T : 𝒰) (L : W → Prop) (R : W → T → T → Prop) (Q F V H : W → T → Prop), (∀
w, L(w) ⟶ ∀ t, Q(w,t) ⟶ ∃ u, R(w,t,u) ∧ F(w,u)) ⟶ (∀ w, L(w) ⟶ ∀ u, F(w,u) ⟶ ∃
v, R(w,u,v) ∧ V(w,v)) ⟶ (∀ w, L(w) ⟶ ∀ v, V(w,v) ⟶ Q(w,v)) ⟶ (∀ w v, V(w,v) ⟶ ¬
H(w,v)) ⟶ ∀ w, L(w) ⟶ ∀ t, Q(w,t) ⟶ ∃ v, Q(w,v) ∧ ¬ H(w,v)
~~~

**回译**　若每一许可历程中有气便会成物、成物便会复散为太虚，散为太虚时仍有气，又在一切历程中散为太虚时都无形，则任一许可历程只要曾有气，就必有一个气在而无形的阶段。

**范围与前提**　两条聚散关系中各有先后。末项只须找出某个阶段，式中没有保留它与起点的时间关系。由「散入無形」另加的前提适用于全部历程，推论只用其中获准的历程。

调用　[SMR-009 · 聚散的必然性放在哪里](#smr-009)

[Lean 4 · invisibleQi](../../corpus/chapters/SongMing.lean#L73-L81)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem invisibleQi {W T : Type} (L : W → Prop) (R : W → T → T → Prop) (Q F V H : W → T → Prop)
    (gather : ∀ w, L w → ∀ t, Q w t → ∃ u, R w t u ∧ F w u)
    (scatter : ∀ w, L w → ∀ u, F w u → ∃ v, R w u v ∧ V w v)
    (plenum : ∀ w, L w → ∀ v, V w v → Q w v)
    (formless : ∀ w v, V w v → ¬ H w v) :
    ∀ w, L w → ∀ t, Q w t → ∃ v, Q w v ∧ ¬ H w v := by
  intro w legal t q
  obtain ⟨_, v, _, _, _, hv⟩ := gatherDisperse L R Q F V gather scatter w legal t q
  exact ⟨v, plenum w legal v hv, formless w v hv⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-011

**以冰释于水检验无形与无气**

張載 · 《正蒙》 · [《正蒙》太和篇第一 · 离明段](<https://zh.wikisource.org/w/index.php?oldid=2589369>)

> 方其散也，安得遽謂之無？

「離明」能否施展，系于气聚与不聚。问到气散时能否径称为无，后文另有「猶冰凝釋於水」可以参看。冰释入水，冰的形状消失。这一例容许追踪同一载体，而用来辨认它的那一种形态已经变了。

**形式逻辑**　反模型

false 凝 · true 释 · H 冰形尚在 · Q 载体尚在

~~~text
∃ H Q : 𝔹 → Prop, H(false) ∧ ¬ H(true) ∧ (∀ i, Q(i)) ∧ ¬ (∀ i, ¬ H(i) ⟶ ¬ Q(i))
~~~

**回译**　有一组赋值使凝时有形，释时此形消失，而两时载体都在，因而从此形不在推不出载体不在。

**范围与前提**　模型只使用冰形在融化时消失这一点。水仍可见，不能用肉眼见水来论证太虚可见。

[Lean 4 · iceAndWater](../../corpus/chapters/SongMing.lean#L84-L88)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem iceAndWater : ∃ H Q : Bool → Prop, H false ∧ ¬ H true ∧ (∀ i, Q i) ∧
    ¬ (∀ i, ¬ H i → ¬ Q i) := by
  have thaw : ¬ (true = false) := fun eq => Bool.false_ne_true eq.symm
  exact ⟨fun i => i = false, fun _ => True, rfl, thaw,
    fun _ => trivial, fun h => h true thaw trivial⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-012

**张载读“有生于无”时的理由**

張載 · 《正蒙》 · [《正蒙》太和篇第一 · 虚能生气段](<https://zh.wikisource.org/w/index.php?oldid=2589369>)

> 若謂虛能生氣，則虛無窮，氣有限，體用殊絕

张载刚说过「知虛空即氣」，接着便试讲「若謂虛能生氣」的后果。他把虚无穷、气有限、体用殊绝相连说，又把这番话系到他所理解的老氏之论上。下面把并举的后果重排成一段推理。

**形式逻辑**　归谬重构

B 张载所批的虚生气说 · V 虚无穷 · Q 气有限 · D 体用殊绝

~~~text
∀ B V Q D : Prop, (B ⟶ V ∧ Q) ⟶ (V ⟶ Q ⟶ D) ⟶ ¬ D ⟶ ¬ B
~~~

**回译**　若该生法带来虚无穷和气有限，两者合起来会使体用隔绝，又不容许这种隔绝，则该生法不能成立。

**范围与前提**　有限与无穷必致隔绝由解释者从并列语句中抽出。禁绝体用分裂据“通一无二”。这组限制归于张载对老氏的理解。

[Lean 4 · severance](../../corpus/chapters/SongMing.lean#L91-L94)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem severance (B V Q D : Prop) (limits : B → V ∧ Q) (split : V → Q → D) (one : ¬ D) : ¬ B := by
  intro b
  obtain ⟨v, q⟩ := limits b
  exact one (split v q)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-013

**生成次序本身能否给出有限性**

張載 · 《正蒙》 · [《正蒙》太和篇第一 · 虚能生气段 · 与第四十章对读](<https://zh.wikisource.org/w/index.php?oldid=2589369>)

> 入老氏「有生於無」自然之論

「有生於無」在这里是张载所引。他把气的有限与这种生法连起来。回看王弼本《道德经》第四十章，经句先后写「天下萬物生於有」和「有生於無」。拿两句的关系单独来试，可以两个生的关系都保留，仍不给有和无任何一个判为有限。

**形式逻辑**　反模型

0 无 · 1 有 · 2 万物的代表 · B(x,y) x 生于 y · F 被判为有限

~~~text
∃ (B : ℕ → ℕ → Prop) (F : ℕ → Prop), B(2,1) ∧ B(1,0) ∧ ¬ F(0) ∧ ¬ F(1)
~~~

**回译**　可以同时令万物的代表生于有、有生于无，并令无与有都不被判为有限。

**范围与前提**　自然数只作三个标签。F 是“有限”这个判断的谓词，模型没有用元素个数衡量气。将“有”代入气是张载式读法的另一个步骤。

[Lean 4 · originWithoutBound](../../corpus/chapters/SongMing.lean#L97-L99)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem originWithoutBound : ∃ (B : Nat → Nat → Prop) (F : Nat → Prop),
    B 2 1 ∧ B 1 0 ∧ ¬ F 0 ∧ ¬ F 1 := by
  exact ⟨fun x y => x = y + 1, fun _ => False, rfl, rfl, id, id⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-014

**同胞之中谁处于无告**

張載 · 《西銘》 · [《西銘》 · 同胞与无告者](<https://zh.wikisource.org/w/index.php?oldid=2051481>)

> 民，吾同胞；物，吾與也。

《西铭》开头称乾为父、坤为母。说完自己的体和性，才有「民，吾同胞」和「物，吾與也」。后文举出疲癃、残疾、茕独、鳏寡，仍以兄弟称呼，在这层亲属之称上再点出颠连无告。

**形式逻辑**　范围与实例

X 人 · K 同胞 · D 位于所举困境 · U 颠连无告

~~~text
∀ (X : 𝒰) (K D U : X → Prop), (∀ x, K(x)) ⟶ (∀ x, D(x) ⟶ U(x)) ⟶ ∀ x, D(x) ⟶
K(x) ∧ U(x)
~~~

**回译**　若凡人皆同胞，且所举诸类皆无告，则这些类别的每一位都是无告的同胞。

**范围与前提**　论域已经限于人。“物吾与”涉及另一层关系。D 到 U 据后文另列，不能单从 K 读出。

用于　[SMR-015 · 保助无告者何以见子职](#smr-015)

[Lean 4 · kinInDistress](../../corpus/chapters/SongMing.lean#L102-L104)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem kinInDistress {X : Type} (K D U : X → Prop) (kin : ∀ x, K x)
    (distress : ∀ x, D x → U x) : ∀ x, D x → K x ∧ U x := by
  exact fun x d => ⟨kin x, distress x d⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-015

**保助无告者何以见子职**

張載 · 《西銘》 · [《西銘》 · 无告者与保之](<https://zh.wikisource.org/w/index.php?oldid=2051481>)

> 於時保之，子之翼也

「於時保之，子之翼也」紧接无告者。把「之」所指保留下来，才能把我照料这一位无告的同胞，同我如何尽子职说在一起。再往下讲知化、穷神，仍以承父母之事、继其志来说明。

**形式逻辑**　规范解释

X 人 · K 同胞 · D 位于所举困境 · U 颠连无告 · H 我确有保助 · Y 此次保助体现子职

~~~text
∀ (X : 𝒰) (K D U H Y : X → Prop), (∀ x, K(x)) ⟶ (∀ x, D(x) ⟶ U(x)) ⟶ (∀ x, K(x)
⟶ U(x) ⟶ H(x) ⟶ Y(x)) ⟶ ∀ x, D(x) ⟶ H(x) ⟶ Y(x)
~~~

**回译**　若众人皆同胞、所列者皆无告，保助无告的同胞体现子职，那么我实际保助所列的某位就有这种意义。

**范围与前提**　Y 是对已做之事的评价。此条没有把同胞关系写成已经发生的救助，也没有从事实单独推出义务。

调用　[SMR-014 · 同胞之中谁处于无告](#smr-014)

[Lean 4 · careAsFilial](../../corpus/chapters/SongMing.lean#L107-L112)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem careAsFilial {X : Type} (K D U H Y : X → Prop)
    (kin : ∀ x, K x) (distress : ∀ x, D x → U x)
    (duty : ∀ x, K x → U x → H x → Y x) : ∀ x, D x → H x → Y x := by
  intro x d h
  obtain ⟨k, u⟩ := kinInDistress K D U kin distress x d
  exact duty x k u h
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-016

**时习如何使所学成熟**

朱熹 · 《論語集注》 · [《四書章句集註》維基文庫點校本，論語集注卷一 · 學而 1.1 · 朱注](<https://zh.wikisource.org/w/index.php?oldid=14099994>)

> 既學而又時時習之，則所學者熟，而中心喜說

朱熹先以效释学，又用鸟屡次飞来讲习。读到「學而時習之」，他把「所學者熟」安在「中心喜說」以前，随后还说「其進自不能已矣」。下式先让所学、所习、达到熟的都是同一件事。

**形式逻辑**　释经推论

X 所学之事 · L 已学 · R 时习 · F 熟 · J 因该事而喜悦

~~~text
∀ (X : 𝒰) (L R F J : X → Prop), (∀ x, L(x) ⟶ R(x) ⟶ F(x)) ⟶ (∀ x, F(x) ⟶ J(x)) ⟶
(∃ x, L(x) ∧ R(x)) ⟶ ∃ x, F(x) ∧ J(x)
~~~

**回译**　若对同一事既学又习便熟，熟则心喜，那么有这样一件事就有一件所学已熟且使人喜悦的事。

**范围与前提**　将朱注的相承语气读为由熟致悦。若将两者读为时习的并列效果，就应另设一条时习致悦的前提。

[Lean 4 · practiceToJoy](../../corpus/chapters/SongMing.lean#L115-L120)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem practiceToJoy {X : Type} (L R F J : X → Prop)
    (practice : ∀ x, L x → R x → F x) (joy : ∀ x, F x → J x)
    (someWork : ∃ x, L x ∧ R x) : ∃ x, F x ∧ J x := by
  obtain ⟨x, l, r⟩ := someWork
  have f := practice x l r
  exact ⟨x, f, joy x f⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-017

**从“在我”到“说”**

朱熹 · 《論語集注》 · [《四書章句集註》維基文庫點校本，論語集注卷一 · 學而 1.1 · 引程子](<https://zh.wikisource.org/w/index.php?oldid=14099994>)

> 時習之，則所學者在我，故說。

朱熹接着引程子。先说时时思绎，浃洽于中则悦。又以「學者，將以行之也」领起，接「時習之，則所學者在我，故說」。这里按第二条引语的次序，把在我放在时习与悦之间。

**形式逻辑**　释文比较

R 已学而时习 · I 所学在我 · F 熟 · J 说

~~~text
∃ R I F J : Prop, (R ⟶ I) ∧ (I ⟶ J) ∧ R ∧ J ∧ ¬ F
~~~

**回译**　可以这样取值。时习推出所学在我，在我推出喜悦。确有时习、确有喜悦，而所学为熟这一项取假。

**范围与前提**　此为删去朱注“时习则熟”后的逻辑试验。程子未在这句中否认熟，二说在义理上是否相合还要解释“在我”。

[Lean 4 · appropriation](../../corpus/chapters/SongMing.lean#L123-L124)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem appropriation : ∃ R I F J : Prop, (R → I) ∧ (I → J) ∧ R ∧ J ∧ ¬ F := by
  exact ⟨True, True, False, True, id, id, trivial, trivial, id⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-018

**从“罔”“殆”回看求心与习事**

朱熹 · 《論語集注》 · [《四書章句集註》維基文庫點校本，論語集注卷一 · 為政 2.15 · 朱注](<https://zh.wikisource.org/w/index.php?oldid=14099994>)

> 不求諸心，故昏而無得。不習其事，故危而不安。

朱熹将「不思」释成「不求諸心」，故昏而无得。再将「不學」释成「不習其事」，故危而不安。下式比〈为政〉的对读另多一项起点，学或思已有一项发生，才好从两种弊病都避免来逐项推回。

**形式逻辑**　条件推论

L 学 · S 思 · W 昏而无得 · D 危而不安

~~~text
∀ L S W D : Prop, (L ⟶ ¬ S ⟶ W) ⟶ (S ⟶ ¬ L ⟶ D) ⟶ L ∨ S ⟶ ¬ W ⟶ ¬ D ⟶ ¬ ¬ L ∧ ¬
¬ S
~~~

**回译**　若学而不思致罔，思而不学致殆，已学或已思至少有一项成立，且两弊俱无，则能逐一排除不学和不思。

**范围与前提**　“至少做了一项”由重构者补入。构造性证明只给出两项各自的双重否定，未预设任何工夫都能判定。

[Lean 4 · noNeglect](../../corpus/chapters/SongMing.lean#L127-L131)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem noNeglect (L S W D : Prop) (loss : L → ¬ S → W) (risk : S → ¬ L → D)
    (start : L ∨ S) (clear : ¬ W) (safe : ¬ D) : ¬ ¬ L ∧ ¬ ¬ S := by
  cases start with
  | inl l => exact ⟨fun nl => nl l, fun ns => clear (loss l ns)⟩
  | inr s => exact ⟨fun nl => safe (risk s nl), fun ns => ns s⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-019

**不尽知而能如实自认**

朱熹 · 《論語集注》 · [《四書章句集註》維基文庫點校本，論語集注卷一 · 為政 2.17 · 朱注](<https://zh.wikisource.org/w/index.php?oldid=14099994>)

> 雖或不能盡知，而無自欺之蔽

朱熹说由好勇，以「蓋」字推想他或会把原先不知的强说为知。能如实认取所知与不知，虽未尽知，仍免自欺。注文末了更从已经认出的不知说到还可以往下求。这里取两件事，止于无自欺而未尽知。

**形式逻辑**　相容模型

K 知道该事 · A 自认知道 · false、true 两件事

~~~text
∃ K A : 𝔹 → Prop, K(false) ∧ ¬ K(true) ∧ (∀ x, A(x) ↔ K(x)) ∧ ¬ (∀ x, K(x))
~~~

**回译**　有一事知道，一事不知道，两事的自认都与所知相合，且并非尽知。

**范围与前提**　这里把“无自欺”限于知与不知的自认。对事态本身所下判断如何为真，另须认识论条件。

[Lean 4 · acknowledgedLimit](../../corpus/chapters/SongMing.lean#L134-L138)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem acknowledgedLimit : ∃ K A : Bool → Prop, K false ∧ ¬ K true ∧
    (∀ x, A x ↔ K x) ∧ ¬ (∀ x, K x) := by
  have n : ¬ (true = false) := fun e => Bool.false_ne_true e.symm
  exact ⟨fun i => i = false, fun i => i = false, rfl, n,
    fun _ => Iff.rfl, fun all => n (all true)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-020

**各有所知与穷尽诸理**

朱熹 · 《大學章句》 · [《四書章句集註》維基文庫點校本，大學章句 · 傳第五章 · 朱熹補傳](<https://zh.wikisource.org/w/index.php?oldid=14099991>)

> 人心之靈莫不有知，而天下之物莫不有理

「此謂知之至也」以前，朱熹判有阙文，因而取程子之意补写。补文先就人心说有知，再就天下之物说有理。到「因其已知之理而益窮之」，已有所知才成为进学的起点。这里检验前两句能否保证任取一人一物，这人都至少知道这物的一条理。

**形式逻辑**　量词反模型

p 学习者 · x 事物 · r 理 · K 知 · H 有该理

~~~text
∃ K H : 𝔹 → 𝔹 → Prop, (∀ p, ∃ r, K(p,r)) ∧ (∀ x, ∃ r, H(x,r)) ∧ ∃ p x, ∀ r,
H(x,r) ⟶ ¬ K(p,r)
~~~

**回译**　可使每人都知某理、每物都有某理，却有一人面对一物，对此物的每一条理都还不知道。

**范围与前提**　把“有知”加强为至少已知一理，借两人两理构造反模型。模型中理的分配只为检验量词。

[Lean 4 · eachAndAll](../../corpus/chapters/SongMing.lean#L141-L145)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem eachAndAll : ∃ K H : Bool → Bool → Prop,
    (∀ p, ∃ r, K p r) ∧ (∀ x, ∃ r, H x r) ∧ ∃ p x, ∀ r, H x r → ¬ K p r := by
  refine ⟨Eq, Eq, fun p => ⟨p, rfl⟩, fun x => ⟨x, rfl⟩, false, true, ?_⟩
  intro r hr hk
  exact Bool.false_ne_true (hk.trans hr.symm)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-021

**由一处未穷定位知的缺口**

朱熹 · 《大學章句》 · [《四書章句集註》維基文庫點校本，大學章句 · 傳第五章 · 朱熹補傳](<https://zh.wikisource.org/w/index.php?oldid=14099991>)

> 惟於理有未窮，故其知有不盡也。

补传在心有知、物有理之后用「惟」和「故」说出知有不尽的缘由。把尚未穷及的理逐一取来，只要有一项便知尚未尽。由此从知尽反查每一项，可以先排除未穷的情形。

**形式逻辑**　必要条件

R 理 · E 已穷 · K 知尽

~~~text
∀ (R : 𝒰) (E : R → Prop) (K : Prop), ((∃ r, ¬ E(r)) ⟶ ¬ K) ⟶ K ⟶ ∀ r, ¬ ¬ E(r)
~~~

**回译**　若尚有一理未穷就不能知尽，则知尽时对任一理都不能说它未穷。

**范围与前提**　结论是逐项排除未穷。将它用于正面断定物格，还需可判定性或相应的肯定根据。

用于　[SMR-023 · 在逐项进展中仍能有知不尽](#smr-023)

[Lean 4 · noGap](../../corpus/chapters/SongMing.lean#L148-L150)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem noGap {R : Type} (E : R → Prop) (K : Prop)
    (gap : (∃ r, ¬ E r) → ¬ K) (k : K) : ∀ r, ¬ ¬ E r := by
  exact fun r missed => gap ⟨r, missed⟩ k
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-022

**每次都有进展与一旦贯通**

朱熹 · 《大學章句》 · [《四書章句集註》維基文庫點校本，大學章句 · 傳第五章 · 朱熹補傳](<https://zh.wikisource.org/w/index.php?oldid=14099991>)

> 至於用力之久，而一旦豁然貫通焉。

补文讲「益窮之」，接着才说到「用力之久」而「一旦豁然貫通」。把穷理暂记成每过一步便多穷一理，逐理都能说出何时穷及，仍可能换一理就得另找一个时刻。

**形式逻辑**　无穷进程反模型

n 工夫步次 · r 理的编号 · E(n,r) 到该步已穷此理

~~~text
∃ E : ℕ → ℕ → Prop, (∀ n r, E(n,r) ⟶ E(n + 1,r)) ∧ (∀ r, ∃ n, E(n,r)) ∧ (∀ n, ∃
r, ¬ E(n,r))
~~~

**回译**　存在一种进程，已穷的理都能保留，每一理迟早可穷，每一步却都有未穷之理。

**范围与前提**　自然数编号和逐项积累是解释者构造的模型。朱熹没有把贯通规定为列举完无限多条。结果说明仅用该积累模型会漏掉贯通。

用于　[SMR-023 · 在逐项进展中仍能有知不尽](#smr-023)

[Lean 4 · progressWithoutBreakthrough](../../corpus/chapters/SongMing.lean#L153-L156)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem progressWithoutBreakthrough : ∃ E : Nat → Nat → Prop, (∀ n r, E n r → E (n + 1) r) ∧
    (∀ r, ∃ n, E n r) ∧ (∀ n, ∃ r, ¬ E n r) := by
  exact ⟨fun n r => r ≤ n, fun _ _ h => Nat.le.step h,
    fun r => ⟨r, Nat.le_refl r⟩, fun n => ⟨n + 1, Nat.not_succ_le_self n⟩⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-023

**在逐项进展中仍能有知不尽**

朱熹 · 《大學章句》 · [《四書章句集註》維基文庫點校本，大學章句 · 傳第五章 · 朱熹補傳](<https://zh.wikisource.org/w/index.php?oldid=14099991>)

> 衆物之表裏精粗，無不到

朱熹在「一旦豁然貫通」后，既说众物表里精粗无不到，又说吾心全体大用无不明。下式只把穷及每一项当成知尽的必要条件。在逐步增添的例子里，每一步都留着具体的未穷之理，便没有一步能判为知尽。

**形式逻辑**　反模型的推论

n 工夫步次 · r 理的编号 · E(n,r) 到该步已穷此理 · K(n) 第 n 步知尽

~~~text
∃ E : ℕ → ℕ → Prop, (∀ n r, E(n,r) ⟶ E(n + 1,r)) ∧ (∀ r, ∃ n, E(n,r)) ∧ ∀ K : ℕ
→ Prop, (∀ n, (∃ r, ¬ E(n,r)) ⟶ ¬ K(n)) ⟶ ∀ n, ¬ K(n)
~~~

**回译**　存在一种已穷之理得以保留、每一理终能穷及的进程，使任何满足未穷则知不尽的 K 都在每一步不成立。

**范围与前提**　此例表明，从每一理终可穷，推不到有某一步知尽。若贯通能使诸理相通，须给出另一个条件。

调用　[SMR-021 · 由一处未穷定位知的缺口](#smr-021) · [SMR-022 · 每次都有进展与一旦贯通](#smr-022)

[Lean 4 · progressStillPartial](../../corpus/chapters/SongMing.lean#L159-L166)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem progressStillPartial : ∃ E : Nat → Nat → Prop, (∀ n r, E n r → E (n + 1) r) ∧
    (∀ r, ∃ n, E n r) ∧
    ∀ K : Nat → Prop, (∀ n, (∃ r, ¬ E n r) → ¬ K n) → ∀ n, ¬ K n := by
  obtain ⟨E, keep, cover, left⟩ := progressWithoutBreakthrough
  refine ⟨E, keep, cover, ?_⟩
  intro K gap n k
  obtain ⟨r, miss⟩ := left n
  exact noGap (E n) (K n) (gap n) k r miss
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-024

**“可得而实”的模态**

朱熹 · 《大學章句》 · [《四書章句集註》維基文庫點校本，大學章句 · 經一章 · 知至意誠句注](<https://zh.wikisource.org/w/index.php?oldid=14099991>)

> 知既盡，則意可得而實矣

在经文「知至而后意誠」之下，朱熹先释知至为「吾心之所知無不盡」，再写意「可得而實」。到意实而心可得而正，也沿用这个可字。这里试读作接下来有办法做到。

**形式逻辑**　可能性反模型

K 知尽 · A 可由此实践到达 · E 意实 · false 当下 · true 另一状态

~~~text
∃ (K E : 𝔹 → Prop) (A : 𝔹 → 𝔹 → Prop), (∀ s, K(s) ⟶ ∃ t, A(s,t) ∧ E(t)) ∧
K(false) ∧ ¬ E(false)
~~~

**回译**　存在知已尽的当下。每个知尽状态都有可达的意实状态，然而当下意尚未实。

**范围与前提**　把“可”读作存在一种可成就的实践延续。反模型仅检验此读法，未断言真实的知至者会作恶。

[Lean 4 · sincerityPossible](../../corpus/chapters/SongMing.lean#L169-L172)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem sincerityPossible : ∃ (K E : Bool → Prop) (A : Bool → Bool → Prop),
    (∀ s, K s → ∃ t, A s t ∧ E t) ∧ K false ∧ ¬ E false := by
  exact ⟨fun s => s = false, fun t => t = true, fun _ t => t = true,
    fun _ _ => ⟨true, rfl, rfl⟩, rfl, Bool.false_ne_true⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-025

**诚意之下如何检出自欺**

朱熹 · 《大學章句》 · [《四書章句集註》維基文庫點校本，大學章句 · 傳第六章 · 誠意注](<https://zh.wikisource.org/w/index.php?oldid=14099991>)

> 知為善以去惡，而心之所發有未實也。

诚意传文说毋自欺，引恶恶臭、好好色，紧接着就说慎独。朱熹把自欺说成明知为善去恶，心之所发却仍有未实之处。独也就落在别人不知而自己独知的地方。下式的知与未实都归在同一修习者身上。

**形式逻辑**　定义应用

I 意念 · K 知当为善去恶 · E 此念实 · D 自欺

~~~text
∀ (I : 𝒰) (K D : Prop) (E : I → Prop), (D ↔ K ∧ ∃ i, ¬ E(i)) ⟶ K ⟶ ¬ D ⟶ ¬ (∃ i,
¬ E(i))
~~~

**回译**　若把自欺界定为知当为而有一念未实，则知当为且无自欺时，不可能指出任何一念未实。

**范围与前提**　双条件是对朱注释义的定义化处理。证明只用从知而未实到自欺这一向，未把他人的观察当作证据。

[Lean 4 · hiddenIntention](../../corpus/chapters/SongMing.lean#L175-L177)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem hiddenIntention {I : Type} (K D : Prop) (E : I → Prop)
    (meaning : D ↔ K ∧ ∃ i, ¬ E i) (k : K) (honest : ¬ D) : ¬ (∃ i, ¬ E i) := by
  exact fun witness => honest (meaning.mpr ⟨k, witness⟩)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-026

**徐爱举例时的“知”**

王守仁 · 《傳習錄》上 · [《王文成全書》四庫本卷一，徐愛錄 · 徐愛舉孝弟之例](<https://zh.wikisource.org/w/index.php?oldid=818304>)

> 知得父當孝兄當弟者却不能孝不能弟

徐爱先同宗贤、惟贤辩论未决，举到先生面前的是知父当孝、兄当弟却做不到的情形。说由此可见知行分成两件，也是徐爱的判断。下式取孝一端，再把「不能孝」收紧成到此时还没有实际行过孝。

**形式逻辑**　异议的形式

P 人 · R 知道当孝的规范 · A 截至评断时曾行孝

~~~text
∀ (P : 𝒰) (R A : P → Prop), (∃ p, R(p) ∧ ¬ A(p)) ⟶ ¬ (∀ p, R(p) ⟶ A(p))
~~~

**回译**　只要有一位知当孝而从未行孝者，就不能说凡如此知者都已行孝。

**范围与前提**　取孝一事。为同答语中的“已曾”对读，例子收窄为截至评断时从未行孝者。徐爱说的“不能孝”未必排除曾经行过孝，故另加这项时间条件。

用于　[SMR-028 · 移用徐爱之例要增加哪一步](#smr-028)

[Lean 4 · xuAiObjection](../../corpus/chapters/SongMing.lean#L180-L183)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem xuAiObjection {P : Type} (R A : P → Prop) (caseInPoint : ∃ p, R p ∧ ¬ A p) :
    ¬ (∀ p, R p → A p) := by
  obtain ⟨p, r, absent⟩ := caseInPoint
  exact fun general => absent (general p r)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-027

**同一个例子在王阳明答语中的位置**

王守仁 · 《傳習錄》上 · [《王文成全書》四庫本卷一，徐愛錄 · 答徐愛 · 稱人知孝](<https://zh.wikisource.org/w/index.php?oldid=818304>)

> 必是其人已曾行孝行弟方可稱他知孝知弟

王守仁说到「稱某人知孝」时，特意用「已曾」和「方可」。这里暂依这两字的先后，把已经行过孝作为如今能这样称呼他的条件。拿这个条件来核对徐爱所举的一例，就能分辨双方所说的知各取到哪一步。

**形式逻辑**　判准与实例

P 人 · R 知道当孝的规范 · A 截至评断时曾行孝 · K 按答语可称知孝

~~~text
∀ (P : 𝒰) (R A K : P → Prop), (∃ p, R(p) ∧ ¬ A(p)) ⟶ (∀ p, K(p) ⟶ A(p)) ⟶ ∃ p,
R(p) ∧ ¬ K(p)
~~~

**回译**　若有人知当孝却未曾行孝，又只在已行孝时才能称知孝，则有人知当孝却不可称知孝。

**范围与前提**　这是称谓的必要条件。做过一件合乎孝的事是否便足以称为知孝，尚要看行动的根据。

[Lean 4 · claimToKnowledge](../../corpus/chapters/SongMing.lean#L186-L189)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem claimToKnowledge {P : Type} (R A K : P → Prop) (witness : ∃ p, R p ∧ ¬ A p)
    (criterion : ∀ p, K p → A p) : ∃ p, R p ∧ ¬ K p := by
  obtain ⟨p, r, absent⟩ := witness
  exact ⟨p, r, fun k => absent (criterion p k)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-028

**移用徐爱之例要增加哪一步**

王守仁 · 《傳習錄》上 · [《王文成全書》四庫本卷一，徐愛錄 · 答徐愛 · 孝弟之言](<https://zh.wikisource.org/w/index.php?oldid=818304>)

> 不成只是曉得說些孝弟的話便可稱為知孝弟

「只是曉得說些孝弟的話」正接在「已曾行孝行弟」后，点明单凭他会说什么还判不了知孝。这里回到徐爱所说的知得父当孝，检查把这样的知一律当成已经可称知孝，会怎样用到所举的那个人。

**形式逻辑**　省略条件检验

R 知当孝 · A 曾行孝 · K 可称知孝

~~~text
∀ (P : 𝒰) (R A K : P → Prop), (∃ p, R(p) ∧ ¬ A(p)) ⟶ (∀ p, K(p) ⟶ A(p)) ⟶ ¬ (∀
p, R(p) ⟶ K(p))
~~~

**回译**　若有人知父当孝而从未行孝，且凡可称知孝者必已曾行孝，则不能说凡知父当孝者都可称知孝。

**范围与前提**　证明排除普遍换用 R 与 K 的这一个方向。以此厘清两人的措辞，仍需由下文闻臭与知痛的举例解释真实之知。

调用　[SMR-026 · 徐爱举例时的“知”](#smr-026)

[Lean 4 · failedSubstitution](../../corpus/chapters/SongMing.lean#L192-L195)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem failedSubstitution {P : Type} (R A K : P → Prop) (h : ∃ p, R p ∧ ¬ A p)
    (test : ∀ p, K p → A p) : ¬ (∀ p, R p → K p) := by
  intro shift
  exact xuAiObjection R A h (fun p r => test p (shift p r))
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-029

**闻与恶的时间位置**

王守仁 · 《傳習錄》上 · [《王文成全書》四庫本卷一，徐愛錄 · 答徐愛 · 惡臭](<https://zh.wikisource.org/w/index.php?oldid=818304>)

> 只聞那惡臭時已自惡了

答话中先引《大学》好好色、恶恶臭。说到后一个例子，闻属于知，恶属于行。王守仁用「已自惡了」说明闻时的情形，接着排除闻过以后再另立一心去恶的理解。

**形式逻辑**　同一时刻

T 时刻 · H 闻恶臭 · D 厌恶 · R 严格在后

~~~text
∀ (T : 𝒰) (H D : T → Prop) (R : T → T → Prop), (∀ t, H(t) ⟶ D(t)) ⟶ ¬ (∃ t u,
H(t) ∧ ¬ D(t) ∧ R(t,u) ∧ D(u))
~~~

**回译**　若每次闻恶臭时已厌恶，就不存在某次闻时并不厌恶而后来才厌恶的记录。

**范围与前提**　只排除该延迟模式。H、D 表示同一主体对同一臭味的反应，两个谓词的意义仍各有侧重。

[Lean 4 · smellAtOnce](../../corpus/chapters/SongMing.lean#L198-L202)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem smellAtOnce {T : Type} (H D : T → Prop) (R : T → T → Prop)
    (together : ∀ t, H t → D t) :
    ¬ (∃ t u, H t ∧ ¬ D t ∧ R t u ∧ D u) := by
  rintro ⟨t, _, h, no, _⟩
  exact no (together t h)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-030

**鼻塞时所见与所闻**

王守仁 · 《傳習錄》上 · [《王文成全書》四庫本卷一，徐愛錄 · 答徐愛 · 鼻塞](<https://zh.wikisource.org/w/index.php?oldid=818304>)

> 如鼻塞人雖見惡臭在前鼻中不曽聞得

鼻塞时可见臭物在前，却没有闻到那股气味。王守仁这时说「不甚惡」，又说不曾知臭。若把见物便当作闻臭，就少了判断此处的知所需的一步。

**形式逻辑**　例证的适用条件

V 看见臭物 · H 闻臭 · D 甚恶 · false 鼻塞 · true 另一次闻到

~~~text
∃ V H D : 𝔹 → Prop, (∀ t, H(t) ⟶ D(t)) ∧ V(false) ∧ ¬ H(false) ∧ ¬ D(false) ∧
H(true) ∧ ¬ (∀ t, V(t) ⟶ D(t))
~~~

**回译**　有一种模型，凡闻者甚恶，鼻塞时虽见却未闻也未甚恶，另一次确实闻到，因此看见并不保证甚恶。

**范围与前提**　为贴合“不甚恶”，D 取显著厌恶。另一次闻时设为甚恶，比上条的“恶”更强。另一次经验由重构者加入，使闻臭条件在模型中有实际例子。

[Lean 4 · blockedNose](../../corpus/chapters/SongMing.lean#L205-L209)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem blockedNose : ∃ V H D : Bool → Prop, (∀ t, H t → D t) ∧ V false ∧
    ¬ H false ∧ ¬ D false ∧ H true ∧ ¬ (∀ t, V t → D t) := by
  exact ⟨fun _ => True, fun t => t = true, fun t => t = true, fun _ => id,
    trivial, Bool.false_ne_true, Bool.false_ne_true, rfl,
    fun h => Bool.false_ne_true (h false trivial)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-031

**“自痛”的主词不能转移**

王守仁 · 《傳習錄》上 · [《王文成全書》四庫本卷一，徐愛錄 · 答徐愛 · 知痛](<https://zh.wikisource.org/w/index.php?oldid=818304>)

> 知痛必已自痛了方知痛

知痛、知寒、知饥连用三次「自」。这里特取知痛，从自己痛过才知痛的条件，回查见到别人受痛或听人说痛能交代多少。式中让知道这件事的和痛过的各有位置。

**形式逻辑**　主体反模型

P 本人有过痛感 · R 知悉另一人的疼痛 · 两个布尔值指两人

~~~text
∃ (P : 𝔹 → Prop) (R : 𝔹 → 𝔹 → Prop), (∀ x y, R(x,y) ⟶ P(y)) ∧ ∃ x y, x ≠ y ∧
R(x,y) ∧ ¬ P(x)
~~~

**回译**　可以有人知悉他人受痛、受痛者也确实痛过，而该知悉者未亲历痛。即便每条知悉都有实痛作根据，也推不出知悉者自己痛过。

**范围与前提**　R 保留转述或观察所能给的知识。该模型用来说明王阳明限定亲历的作用，未把 R 直接定义成他的知痛。

[Lean 4 · painSubject](../../corpus/chapters/SongMing.lean#L212-L216)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem painSubject : ∃ (P : Bool → Prop) (R : Bool → Bool → Prop),
    (∀ x y, R x y → P y) ∧ ∃ x y, x ≠ y ∧ R x y ∧ ¬ P x := by
  refine ⟨fun p => p = true, fun x y => x = false ∧ y = true, ?_,
    false, true, Bool.false_ne_true, ⟨rfl, rfl⟩, Bool.false_ne_true⟩
  exact fun _ _ h => h.2
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-032

**从孺子、鸟兽、草木到瓦石**

王守仁 · 《大學問》 · [《王文成全書》四庫本卷二十六，錢德洪錄 · 首問 · 孺子至瓦石](<https://zh.wikisource.org/w/index.php?oldid=818329>)

> 見瓦石之毁壞而必有顧惜之心焉

孺子入井处是怵惕恻隐，听见鸟兽哀鸣是心有不忍，见草木摧折是悯恤，见瓦石毁坏是顾惜。前三例之后各有一个「猶」字，依次说到同类、知觉和生意。每接一例，前面保留的一项条件便经受一次检验。

**形式逻辑**　逐项反例

X 对象 · C 有相应关切 · H 同类 · S 有知觉 · L 有生意 · b 鸟兽 · t 草木 · s 瓦石

~~~text
∀ (X : 𝒰) (C H S L : X → Prop) (b t s : X), C(b) ∧ ¬ H(b) ⟶ C(t) ∧ ¬ S(t) ⟶ C(s)
∧ ¬ L(s) ⟶ ¬ (∀ x, C(x) ⟶ H(x)) ∧ ¬ (∀ x, C(x) ⟶ S(x)) ∧ ¬ (∀ x, C(x) ⟶ L(x))
~~~

**回译**　若对非同类的鸟兽、无知觉的草木、无生意的瓦石各有相应关切，则同类、知觉、生意没有一项是受到关切的必要条件。

**范围与前提**　固定未受私欲遮蔽且遇到相应情境的心。将三个不同反应统摄为 C 是解释步骤。孺子提供起点，三个后例才各自承担排除作用。

[Lean 4 · wideningConcern](../../corpus/chapters/SongMing.lean#L219-L223)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem wideningConcern {X : Type} (C H S L : X → Prop) (b t s : X)
    (bird : C b ∧ ¬ H b) (tree : C t ∧ ¬ S t) (stone : C s ∧ ¬ L s) :
    ¬ (∀ x, C x → H x) ∧ ¬ (∀ x, C x → S x) ∧ ¬ (∀ x, C x → L x) := by
  exact ⟨fun h => bird.2 (h b bird.1), fun h => tree.2 (h t tree.1),
    fun h => stone.2 (h s stone.1)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-033

**由四例说到万物时的根据**

王守仁 · 《大學問》 · [《王文成全書》四庫本卷二十六，錢德洪錄 · 首問 · 一體之仁](<https://zh.wikisource.org/w/index.php?oldid=818329>)

> 是其一體之仁也

「是其一體之仁也」总收四例，下文马上推及小人之心，以根于天命之性说明其所从来。这里暂把下文的根据留出，单查列举四件事能否保证处处都有关切。

**形式逻辑**　量词反模型

0 至 3 分指四例 · C 表示对某对象有相应关切

~~~text
∃ C : ℕ → Prop, C(0) ∧ C(1) ∧ C(2) ∧ C(3) ∧ ¬ (∀ x, C(x))
~~~

**回译**　存在对前四个对象均有关切，仍有对象不在关切范围内的赋值。

**范围与前提**　第五项仅用于检验列举的力量。这没有构成对“一体之仁”的反证，因为该反模型尚未加入仁心之本然这一根据。

[Lean 4 · fourCases](../../corpus/chapters/SongMing.lean#L226-L228)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem fourCases : ∃ C : Nat → Prop, C 0 ∧ C 1 ∧ C 2 ∧ C 3 ∧ ¬ (∀ x, C x) := by
  exact ⟨fun x => x < 4, by decide, by decide, by decide, by decide,
    fun all => Nat.lt_irrefl 4 (all 4)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-034

**本有之仁与显现的时机**

王守仁 · 《大學問》 · [《王文成全書》四庫本卷二十六，錢德洪錄 · 首問 · 小人之心](<https://zh.wikisource.org/w/index.php?oldid=818329>)

> 未動於欲而未蔽於私之時也

说到小人，王守仁把「時」字写在未动于欲、未蔽于私以后。及至利害相攻、忿怒相激，他又说可能骨肉相残。这使人人本有此仁与某次遇事能见此仁，分属两层判断。

**形式逻辑**　条件实例

P 人 · T 遇物时机 · B 本有一体之仁 · U 未蔽 · C 仁心显现 · p 此人

~~~text
∀ (P T : 𝒰) (B : P → Prop) (U C : P → T → Prop) (p : P), (∀ q, B(q)) ⟶ (∀ q t,
B(q) ⟶ U(q,t) ⟶ C(q,t)) ⟶ (∃ t, U(p,t)) ⟶ ∃ t, C(p,t)
~~~

**回译**　若人人本有此仁，且在相应遇物条件下本有而未蔽即显现，那么此人若有一次未蔽的时机，就有一次仁心显现的时机。

**范围与前提**　T 只含足以感发的遭遇。由本有到显现须有未蔽的条件，未引入凡受蔽就永久失去仁的假定。

[Lean 4 · manifestCare](../../corpus/chapters/SongMing.lean#L231-L235)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem manifestCare {P T : Type} (B : P → Prop) (U C : P → T → Prop) (p : P)
    (ground : ∀ q, B q) (manifest : ∀ q t, B q → U q t → C q t)
    (moment : ∃ t, U p t) : ∃ t, C p t := by
  obtain ⟨t, openHeart⟩ := moment
  exact ⟨t, manifest p t (ground p) openHeart⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-035

**意所向的事与格物的对象**

王守仁 · 《大學問》 · [《王文成全書》四庫本卷二十六，錢德洪錄 · 格致誠正問 · 意與事](<https://zh.wikisource.org/w/index.php?oldid=818329>)

> 凡意之所發必有其事意所在之事謂之物

说良知不能悬空无实，接着用事释物、用正释格。意所指向的那件事，同时也是为善去恶所须落到的那件事。下式取为善一句，在同一件事上从没有实做推回物未格、意未诚。

**形式逻辑**　对象追踪

I 意念 · X 事 · R 指向 · G 良知知善且诚欲好之 · E 意已诚 · W 该物已格 · A 在此事上实为此善

~~~text
∀ (I X : 𝒰) (R : I → X → Prop) (G E : I → Prop) (W : X → Prop) (A : I → X →
Prop), (∀ i, ∃ x, R(i,x)) ⟶ (∀ i x, G(i) ⟶ R(i,x) ⟶ ¬ A(i,x) ⟶ ¬ W(x) ∧ ¬ E(i))
⟶ ∀ i, G(i) ⟶ E(i) ⟶ ∃ x, R(i,x) ∧ ¬ ¬ A(i,x)
~~~

**回译**　若每一念各有所指之事，又凡知善欲好而在所指之事上未曾实做，便物未格且意未诚，则每一知善欲好且已诚的意念，都能找到一件所指的事，不能说在这件事上没有实做。

**范围与前提**　结论只用到意未诚这一重后果，保留实做的双重否定。下一条回到同一具体事件，说明得到肯定判断还需什么条件。

[Lean 4 · intentionalObject](../../corpus/chapters/SongMing.lean#L238-L244)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem intentionalObject {I X : Type} (R : I → X → Prop) (G E : I → Prop)
    (W : X → Prop) (A : I → X → Prop) (object : ∀ i, ∃ x, R i x)
    (shortfall : ∀ i x, G i → R i x → ¬ A i x → ¬ W x ∧ ¬ E i) :
    ∀ i, G i → E i → ∃ x, R i x ∧ ¬ ¬ A i x := by
  intro i g e
  obtain ⟨x, focus⟩ := object i
  exact ⟨x, focus, fun n => (shortfall i x g focus n).2 e⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-036

**一事未实如何牵动格物与诚意**

王守仁 · 《大學問》 · [《王文成全書》四庫本卷二十六，錢德洪錄 · 格致誠正問 · 實為與實去](<https://zh.wikisource.org/w/index.php?oldid=818329>)

> 是物有未格而好之之意猶為未誠也

「實有以為之」与「實有以去之」相接，所好的是良知所知的善，所恶的是良知所知的恶。只说愿意好善，若在该事上没有实做，仍有物未格、意未诚两项后果。去恶时也须查当事人是否在该事上实行了去除。

**形式逻辑**　必要条件与回推

G 良知知善且诚欲好之 · A 在此事实为 · W 该物已格 · E 此意已诚

~~~text
∀ G A W E : Prop, Decidable(A) ⟶ (G ⟶ ¬ A ⟶ ¬ W ∧ ¬ E) ⟶ G ⟶ W ∨ E ⟶ A
~~~

**回译**　若知善欲好而未做会同时留下物未格、意未诚，且确有此善愿，那么物已格或意已诚，其中任一都排除未做。在行动可判定时就推出实做。

**范围与前提**　假定本次行为能判断为做了或未做。去恶须把 A 换成实际去除此恶，不能沿用实行恶事的含义。

[Lean 4 · oneUnfinishedAct](../../corpus/chapters/SongMing.lean#L247-L253)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem oneUnfinishedAct (G A W E : Prop) (d : Decidable A)
    (shortfall : G → ¬ A → ¬ W ∧ ¬ E) (g : G) (done : W ∨ E) : A := by
  cases d with
  | isTrue a => exact a
  | isFalse n =>
    obtain ⟨nw, ne⟩ := shortfall g n
    exact (done.elim nw ne).elim
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)
