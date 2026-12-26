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

周敦颐在“动”与“静”后各加一个“极”。把一次变化分成相继达到极处的阶段，才能把“复”所指的再一次动写出来。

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

紧接“静极复动”的“互为其根”可沿相继发生来读。两相各自以另一相为所由，仍可以在一相发生时辨认它是哪一相。

**形式逻辑**　反模型

i 布尔值标记的两相 · M 动 · S 静 · !i 另一相

~~~text
∃ M S : 𝔹 → Prop, M(false) ∧ (∀ i, M(i) ⟶ S(!i)) ∧ (∀ i, S(i) ⟶ M(!i)) ∧ ¬ (∃ i,
M(i) ∧ S(i))
~~~

**回译**　存在一组动静谓词，动相确实出现，动转为静，静转为动，且没有一相同时是动和静。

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

“静虚”指静时之虚。周敦颐把明列在通以前，使通的根据可以追到明。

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

“动直”怎样通向“溥”，中间有一个“公”字。行事无私曲，才可以说明何以能广及。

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

“一者，无欲也”以下，静与动各写一程，末尾并举明、通、公、溥。两程同归于一位学习者。

**形式逻辑**　合并推论

W 无欲 · V 静虚 · D 动直 · M 明 · T 通 · G 公 · P 溥

~~~text
∀ W V D M T G P : Prop, (W ⟶ V ∧ D) ⟶ (V ⟶ M) ⟶ (M ⟶ T) ⟶ (D ⟶ G) ⟶ (G ⟶ P) ⟶ W
⟶ (M ∧ T) ∧ (G ∧ P)
~~~

**回译**　若无欲使人静虚而动直，且两条进路各自成立，那么无欲者兼具明通和公溥。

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

篇首问圣可学，篇末用“庶”回应修习所至。即使把四项功效全数给予学习者，近圣与已成圣仍有距离。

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

首句从己及人，次句排除自己不公却能公于人的情形。将后一句的否定原样写出，可以看见推回肯定句时用到的判断条件。

**形式逻辑**　否定范围

A 能公于己 · B 能公于人 · Decidable 对 A 有肯定或否定的判定

~~~text
∀ A B : Prop, Decidable(A) ⟶ (A ⟶ B) ⟶ ¬ (¬ A ∧ B) ⟶ (A ↔ B)
~~~

**回译**　有判定 A 的方法时，若 A 足以得 B，且不可能既非 A 又 B，则 A 与 B 等价。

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

《论语》记颜回身处陋巷而不改其乐。周敦颐补写颜回所见之大，经过心泰、无不足，才说到身处贵贱都能安顿。

**形式逻辑**　释经推论

G 见其大 · H 心泰 · E 无不足 · Q 境遇 · A 安处 · r、p 两种境遇

~~~text
∀ (Q : 𝒰) (G H E : Prop) (A : Q → Prop) (r p : Q), (G ⟶ H) ⟶ (H ⟶ E) ⟶ (E ⟶ ∀ q,
A(q)) ⟶ G ⟶ A(r) ∧ A(p)
~~~

**回译**　若见大使心泰，心泰使无不足，而无不足能安处所论各境，则见大者在指定的两种境遇下均能安处。

**范围与前提**　Q 限于文中富贵与贫贱一类处境。将“处之一”落实为两境均可安处，未断言感受完全相同。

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

张载连续用“不能不”说气聚、物散。每一种合乎这套变化之理的历程都要能给出聚而复散的阶段，各历程的阶段可以不同。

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

“散为太虚”还留下散后有无气的问题。张载在同一段先限定了太虚的含义，这一步才使散去的阶段成为有气的例子。

**形式逻辑**　推论与反例

W、T、L、R、Q、F、V 同 SMR-009 · H 有形

~~~text
∀ (W T : 𝒰) (L : W → Prop) (R : W → T → T → Prop) (Q F V H : W → T → Prop), (∀
w, L(w) ⟶ ∀ t, Q(w,t) ⟶ ∃ u, R(w,t,u) ∧ F(w,u)) ⟶ (∀ w, L(w) ⟶ ∀ u, F(w,u) ⟶ ∃
v, R(w,u,v) ∧ V(w,v)) ⟶ (∀ w, L(w) ⟶ ∀ v, V(w,v) ⟶ Q(w,v)) ⟶ (∀ w v, V(w,v) ⟶ ¬
H(w,v)) ⟶ ∀ w, L(w) ⟶ ∀ t, Q(w,t) ⟶ ∃ v, Q(w,v) ∧ ¬ H(w,v)
~~~

**回译**　沿用每一许可历程的聚散条件。若太虚必有气，且复散时无形，则任一许可历程只要有气，便有一阶段有气而无形。

**范围与前提**　无形另据同篇“散入无形”。结论只肯定有气，未说原来那个有形之物继续存在。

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

张载借冰的凝释说明聚散。这里保持同一载体，改变能否以某一个形态辨认它。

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

张载把从虚生气读成无穷的虚生出有限的气，由此说体用殊绝。若坚持体用不可隔绝，这种生法即被排除。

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

保留万物、有、无三个位置和两层生的次序，单独改变“有”是否有限。这一改动检验张载所需的限量条件来自哪里。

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

从天地父母说到民为同胞，张载接着列举疲癃、残疾、茕独、鳏寡。由这份列举还取得了谁需要照护的具体根据。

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

“保之”承接无告的兄弟。“子之翼”使保助之事获得尽子职的意义。证明要把行动对象和实际受助者对准。

**形式逻辑**　规范解释

K、D、U 同 SMR-014 · H 我确有保助 · Y 此次保助体现子职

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

朱熹在“习”与“说”之间写入“所学者熟”。“之”始终指所学的那件事，喜悦则发生在学习者心中。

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

《集注》另引程子，以所学在我说明喜悦。两条解释都可以到达“说”，但“熟”这一步是否必经，须由各自的前提交代。

**形式逻辑**　释文比较

R 已学而时习 · I 所学在我 · F 熟 · J 说

~~~text
∃ R I F J : Prop, (R ⟶ I) ∧ (I ⟶ J) ∧ R ∧ J ∧ ¬ F
~~~

**回译**　可使时习足以使所学在我、在我足以使人喜悦，又确有时习和喜悦，同时未设为熟。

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

朱熹以求诸心释思，以习其事释学。将两句的“故”放回各自所缺的一项，可以从已避开的过失反查相应工夫。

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

朱熹从子路好勇谈到可能强不知以为知。以两件事为例，可以逐事检验自认与所知相合，而只知其中一件。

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

补传先肯定人心有知、物物有理，随后才说“因其已知之理而益穷之”。这里检验前两项能给每个学习者多少知识。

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

“有未穷”允许指出一处未穷的理。只要这一处会使知有不尽，知尽就排除了任何这种缺口。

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

“益穷之”说工夫可以继续，“豁然贯通”说出现全局的变化。以每一步再穷一理的进程，检验逐项进展能否独自担负后一层意思。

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

把上一条进程放到朱熹所说未穷与知不尽的关系里。每一步都能给出具体的缺口，所以任一给定步次都不足以标成知至。

**形式逻辑**　反模型的推论

E 同 SMR-022 · K(n) 第 n 步知尽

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

在“知至而后意诚”下注，朱熹把“可得而实”写进解释。用目前的状态和它准许的一种实践延续区分可行与已行。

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

朱熹解释自欺，既说已知为善去恶，又要求看心之所发是否有一处未实。两者须见于同一修习者。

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

徐爱举出知道对父当孝而做不到的人。先按他的说法保留这个实例，它足以反驳从知道规范直接推出践行的全称判断。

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

王阳明在“称他知孝”之前加上“已曾行孝”的条件。沿用徐爱给出的那个人和那件事，考察这项称许还能否给他。

**形式逻辑**　判准与实例

P、R、A 同 SMR-026 · K 按答语可称知孝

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

将“知得父当孝”无条件换成答语中的“可称知孝”，恰好会把王阳明的条件与徐爱的实例接成矛盾。

**形式逻辑**　省略条件检验

R 知当孝 · A 曾行孝 · K 可称知孝

~~~text
∀ (P : 𝒰) (R A K : P → Prop), (∃ p, R(p) ∧ ¬ A(p)) ⟶ (∀ p, K(p) ⟶ A(p)) ⟶ ¬ (∀
p, R(p) ⟶ K(p))
~~~

**回译**　给定徐爱的实例及王阳明的称知条件，就不可能再对所有人承认由知当孝即可称知孝。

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

王阳明把“已自恶了”接在闻时。若在闻时尚不厌恶，等到另一步起念才厌恶，描述便与此例不合。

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

有臭之物在眼前，鼻中却没闻到。这个例子允许另外设置一次真正闻到并厌恶的经验，检验的是见物能否代替闻臭。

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

“自”把痛的承担者与知痛者连在一起。知道别人受痛可以有见闻根据，但不能把代词换成另一个人。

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

从恻隐到不忍、悯恤、顾惜，所感之物逐次越出同类、知觉、生意的范围。每往下一例，就能检验刚才还可能被当作必要条件的性质。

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

王阳明用四例显出同一仁心。仅把它们保留为四次关切，原来说明关切来源的“根于天命之性”就从论证里消失了。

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

“虽小人之心”与“未蔽于私之时”给出两个不同范围。保留人的量词，也要另留遇物的时机，才能读出同一人所呈现的差异。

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

王阳明先说意有所向，再把未能即事而为的后果同时落在物与意。取“好善”这一支，就能在所向之事上检验意诚的条件。

**形式逻辑**　对象追踪

I 意念 · X 事 · R 指向 · G 良知知善且诚欲好之 · E 意已诚 · W 该物已格 · A 在此事上实为此善

~~~text
∀ (I X : 𝒰) (R : I → X → Prop) (G E : I → Prop) (W : X → Prop) (A : I → X →
Prop), (∀ i, ∃ x, R(i,x)) ⟶ (∀ i x, G(i) ⟶ R(i,x) ⟶ ¬ A(i,x) ⟶ ¬ W(x) ∧ ¬ E(i))
⟶ ∀ i, G(i) ⟶ E(i) ⟶ ∃ x, R(i,x) ∧ ¬ ¬ A(i,x)
~~~

**回译**　每一念都有所指。若知善欲好而在所指之事上未做，会使物未格、意未诚，那么对于已诚的这类意念，就有一件所指的事，不能说在这件事上没有实做。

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

说到好善，王阳明把没有就事去做的后果同时落在物与意。这里检验若坚持意已诚，行动这个条件能否省掉。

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
