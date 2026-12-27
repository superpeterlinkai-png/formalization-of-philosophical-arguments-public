# 宋明理學 · Song and Ming thought

[中国哲学导读](../CHINESE.md) · [总索引](../INDEX.md) · [版本](../SOURCES.md) · [形式记号与检查](../../corpus/chapters/README.md) · [Lean 源码](../../corpus/chapters/SongMing.lean)

周敦颐、张载、朱熹、王守仁的八组文本，共 56 条。每条中的量词和符号依本条解释，跨条引用见证明下的链接。

## 目录

| 章篇 | 条目 |
| --- | --- |
| 周敦颐 · 太极图说 | [SMR-001](#smr-001) · [SMR-002](#smr-002) |
| 周敦颐 · 通书 | [SMR-037](#smr-037) · [SMR-038](#smr-038) · [SMR-003](#smr-003) · [SMR-004](#smr-004) · [SMR-005](#smr-005) · [SMR-006](#smr-006) · [SMR-007](#smr-007) · [SMR-039](#smr-039) · [SMR-008](#smr-008) · [SMR-040](#smr-040) · [SMR-041](#smr-041) |
| 张载 · 正蒙 | [SMR-009](#smr-009) · [SMR-010](#smr-010) · [SMR-042](#smr-042) · [SMR-043](#smr-043) · [SMR-011](#smr-011) · [SMR-012](#smr-012) · [SMR-013](#smr-013) · [SMR-044](#smr-044) · [SMR-045](#smr-045) · [SMR-046](#smr-046) |
| 张载 · 西铭 | [SMR-014](#smr-014) · [SMR-015](#smr-015) |
| 朱熹 · 论语集注 | [SMR-016](#smr-016) · [SMR-017](#smr-017) · [SMR-018](#smr-018) · [SMR-019](#smr-019) |
| 朱熹 · 大学章句 | [SMR-024](#smr-024) · [SMR-047](#smr-047) · [SMR-020](#smr-020) · [SMR-021](#smr-021) · [SMR-022](#smr-022) · [SMR-023](#smr-023) · [SMR-025](#smr-025) · [SMR-048](#smr-048) · [SMR-049](#smr-049) · [SMR-050](#smr-050) · [SMR-051](#smr-051) |
| 王守仁 · 传习录 | [SMR-026](#smr-026) · [SMR-027](#smr-027) · [SMR-028](#smr-028) · [SMR-029](#smr-029) · [SMR-030](#smr-030) · [SMR-031](#smr-031) |
| 王守仁 · 大学问 | [SMR-032](#smr-032) · [SMR-033](#smr-033) · [SMR-034](#smr-034) · [SMR-052](#smr-052) · [SMR-053](#smr-053) · [SMR-054](#smr-054) · [SMR-035](#smr-035) · [SMR-036](#smr-036) · [SMR-055](#smr-055) · [SMR-056](#smr-056) |

表中编号可跳至相应条目。下文各节可展开查看完整证明。

## SMR-001

**动极而静与静极复动**

周敦頤 · 《周元公集》卷一 · [《周元公集》卷一 · 太極圖說 · 動極](<https://zh.wikisource.org/w/index.php?oldid=1614594>)

> 動極而靜，靜而生陰，靜極復動

《太极图说》先说「太極動而生陽」。动到极处转静，静而生阴，静到极处又动。前面的「動極」说动已至极，末尾的「復動」只说动又起了。

**形式逻辑**　阶段关系

ℕ 阶段序号 · M 动极 · S 转入静段 · Y 这段静生阴 · E 静极 · D 动又起

~~~text
∀ (M S Y E D : ℕ → Prop), (∀ t, M(t) ⟶ ∃ s, t < s ∧ S(s)) ⟶ (∀ s, S(s) ⟶ Y(s)) ⟶
(∀ s, S(s) ⟶ ∃ u, s ≤ u ∧ E(u)) ⟶ (∀ u, E(u) ⟶ ∃ v, u < v ∧ D(v)) ⟶ ∀ t, M(t) ⟶
∃ s u v, t < s ∧ S(s) ∧ Y(s) ∧ s ≤ u ∧ E(u) ∧ u < v ∧ D(v)
~~~

**回译**　若动到极处便转静，静而生阴，静又能行至其极，静极之后复动，那么从任一动极出发，就能按先后指出生阴的那段静、静极和再一次动。

**范围与前提**　阶段序号只标次序。生阴记在静段上，初静与静极可以合记，也可以分记。把所论的静段都看作会行至其极，是接通两句时所取的条件。

[Lean 4 · movementResumes](../../corpus/chapters/SongMing.lean#L6-L15)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem movementResumes (M S Y E D : Nat → Prop)
    (turn : ∀ t, M t → ∃ s, t < s ∧ S s) (yin : ∀ s, S s → Y s)
    (reach : ∀ s, S s → ∃ u, s ≤ u ∧ E u)
    (resume : ∀ u, E u → ∃ v, u < v ∧ D v) :
    ∀ t, M t → ∃ s u v, t < s ∧ S s ∧ Y s ∧ s ≤ u ∧ E u ∧ u < v ∧ D v := by
  intro t m
  obtain ⟨s, ts, hs⟩ := turn t m
  obtain ⟨u, su, hu⟩ := reach s hs
  obtain ⟨v, uv, hv⟩ := resume u hu
  exact ⟨s, u, v, ts, hs, yin s hs, su, hu, uv, hv⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-002

**动静互为其根**

周敦頤 · 《周元公集》卷一 · [《周元公集》卷一 · 太極圖說 · 互根](<https://zh.wikisource.org/w/index.php?oldid=1614594>)

> 一動一靜，互為其根

「一動一靜」承上句静极复动而来。「互為其根」把动之于静、静之于动两个方向都说了。《通书》〈动静〉又说「水陰根陽，火陽根陰」，水属阴而根于阳，火属阳而根于阴。

**形式逻辑**　相互关系

X 所论诸项 · m 动 · s 静 · R(x,y) x 以 y 为根

~~~text
∀ (X : 𝒰) (m s : X) (R : X → X → Prop), m ≠ s ⟶ R(m,s) ⟶ R(s,m) ⟶ ∀ x, x = m ∨ x
= s ⟶ ∃ y, (y = m ∨ y = s) ∧ x ≠ y ∧ R(x,y) ∧ R(y,x)
~~~

**回译**　若分动静为两端，动以静为根，静以动为根，则无论指其中哪一端，都有相异的另一端，两端彼此为根。

**范围与前提**　以 R 记所根的关系，只展开「互」字所含的两个方向。动静往来见《图说》，水火之所本见《通书》。

[Lean 4 · reciprocalRoots](../../corpus/chapters/SongMing.lean#L18-L24)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem reciprocalRoots {X : Type} (m s : X) (R : X → X → Prop)
    (distinct : m ≠ s) (moving : R m s) (still : R s m) :
    ∀ x, x = m ∨ x = s → ∃ y, (y = m ∨ y = s) ∧ x ≠ y ∧ R x y ∧ R y x := by
  intro x side
  rcases side with rfl | rfl
  · exact ⟨s, Or.inr rfl, distinct, moving, still⟩
  · exact ⟨m, Or.inl rfl, Ne.symm distinct, still, moving⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-037

**从通微回看思的功夫**

周敦頤 · 《周元公集》卷一 · [《周元公集》卷一 · 通書 · 思第九 · 通微](<https://zh.wikisource.org/w/index.php?oldid=1614594>)

> 不思，則不能通微

周敦颐先称“无思”为本，转到学者的功夫时，却把不思列为不能通微的原因。下文从通微追到思，说明学者即便以无不通为期，也得在细微处用心。

**形式逻辑**　必要条件

S 学者用思 · M 能通微 · U 能无不通

~~~text
∀ S M U : Prop, (¬ S ⟶ ¬ M) ⟶ (U ⟶ M) ⟶ U ⟶ M ∧ ¬ ¬ S
~~~

**回译**　若不思便不能通微，能无不通又须能通微，则能无不通的学者能通微，也可排除他从未用思。

**范围与前提**　“生于通微”按成就所须的功夫读。S 论学习历程，不能据以要求圣人在每次感通时都先筹算。

用于　[SMR-038 · 睿与通微各在何处成为条件](#smr-038)

[Lean 4 · thoughtAtTheSubtle](../../corpus/chapters/SongMing.lean#L293-L296)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem thoughtAtTheSubtle (S M U : Prop) (loss : ¬ S → ¬ M)
    (root : U → M) (u : U) : M ∧ ¬ ¬ S := by
  have m := root u
  exact ⟨m, fun ns => loss ns m⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-038

**睿与通微各在何处成为条件**

周敦頤 · 《周元公集》卷一 · [《周元公集》卷一 · 通書 · 思第九 · 睿](<https://zh.wikisource.org/w/index.php?oldid=1614594>)

> 不睿，則不能無不通

“不睿”后面跟的是不能无不通。将这句话与“不思”句合读，通微在学习历程中的作用和睿所关涉的通达范围就都保留下来。

**形式逻辑**　条件合读

S 曾用思 · M 能通微 · U 能无不通 · R 睿

~~~text
∀ S M U R : Prop, (¬ S ⟶ ¬ M) ⟶ (U ⟶ M) ⟶ (¬ R ⟶ ¬ U) ⟶ U ⟶ ¬ ¬ S ∧ ¬ ¬ R
~~~

**回译**　若不思便不能通微，无不通须通微，不睿便不能无不通，那么已能无不通便可以排除不曾用思，也可以排除不睿。

**范围与前提**　沿用上条对“生于”的读法。用思与睿各取双重否定，所得不包括从一次思虑即可成圣。

调用　[SMR-037 · 从通微回看思的功夫](#smr-037)

[Lean 4 · discernmentAndThought](../../corpus/chapters/SongMing.lean#L299-L301)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem discernmentAndThought (S M U R : Prop) (loss : ¬ S → ¬ M)
    (root : U → M) (limit : ¬ R → ¬ U) (u : U) : ¬ ¬ S ∧ ¬ ¬ R := by
  exact ⟨(thoughtAtTheSubtle S M U loss root u).2, fun nr => limit nr u⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-003

**静虚、明与通**

周敦頤 · 《周元公集》卷一 · [《周元公集》卷一 · 通書 · 聖學第二十](<https://zh.wikisource.org/w/index.php?oldid=1614594>)

> 靜虛則明，明則通

《通书》〈圣学〉先问「聖可學乎」，再问学圣的要领。以一为要，以无欲释一。无欲，静时便虚，由虚到明，再由明到通。

**形式逻辑**　条件推论

V 静虚 · M 明 · T 通

~~~text
∀ V M T : Prop, (V ⟶ M) ⟶ (M ⟶ T) ⟶ V ⟶ M ∧ T
~~~

**回译**　若静虚则明，明则通，学者静时能虚，便能明而通。

**范围与前提**　静虚合指静时能虚。明和通都属于这位学者。

用于　[SMR-005 · 由无欲到明通公溥](#smr-005)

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

**动直、公与溥**

周敦頤 · 《周元公集》卷一 · [《周元公集》卷一 · 通書 · 聖學第二十](<https://zh.wikisource.org/w/index.php?oldid=1614594>)

> 動直則公，公則溥

动直和静虚同承上文的无欲。动时能直，便能公。由公再说溥，所及便广。《朱子语类》卷九十四端蒙记以私欲碍人、使人行事有曲折来反说直字。

**形式逻辑**　条件推论

D 动直 · G 公 · P 溥

~~~text
∀ D G P : Prop, (D ⟶ G) ⟶ (G ⟶ P) ⟶ D ⟶ G ∧ P
~~~

**回译**　若动直则公，公则溥，学者动时能直，便能公而溥。

**范围与前提**　动直、公、溥说的是同一位学者行事时的表现。下章〈公明〉还分说公于己与公于人。

用于　[SMR-005 · 由无欲到明通公溥](#smr-005)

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

**由无欲到明通公溥**

周敦頤 · 《周元公集》卷一 · [《周元公集》卷一 · 通書 · 聖學第二十](<https://zh.wikisource.org/w/index.php?oldid=1614594>)

> 無欲則靜虛、動直

「一為要」之后马上以无欲释一。无欲时，静则虚，动则直。章中从这里分说虚而明通、直而公溥，结尾用「明通公溥」四字合说所得。

**形式逻辑**　合并推论

W 无欲 · V 静虚 · D 动直 · M 明 · T 通 · G 公 · P 溥

~~~text
∀ W V D M T G P : Prop, (W ⟶ V ∧ D) ⟶ (V ⟶ M) ⟶ (M ⟶ T) ⟶ (D ⟶ G) ⟶ (G ⟶ P) ⟶ W
⟶ (M ∧ T) ∧ (G ∧ P)
~~~

**回译**　若无欲则静虚、动直，且静虚能致明，明则通，动直能致公，公则溥，那么无欲者能兼有明与通、公与溥。

**范围与前提**　把静时与动时的表现合说在同一位学者身上。推论分别取用前两条的条件。

调用　[SMR-003 · 静虚、明与通](#smr-003) · [SMR-004 · 动直、公与溥](#smr-004)

用于　[SMR-006 · 学圣之要与「庶矣乎」](#smr-006) · [SMR-039 · 动静所得的明与公](#smr-039)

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

**学圣之要与「庶矣乎」**

周敦頤 · 《周元公集》卷一 · [《周元公集》卷一 · 通書 · 聖學第二十](<https://zh.wikisource.org/w/index.php?oldid=1614594>)

> 明通公溥，庶矣乎！

〈圣学〉开头答「可」，许人可以学圣。篇末从无欲说到明通公溥，收在「庶矣乎」。这里将「庶」读作庶几近之，连着篇首所问的学圣来读。

**形式逻辑**　释义推论

W 无欲 · V 静虚 · D 动直 · M 明 · T 通 · G 公 · P 溥 · N 庶几近圣

~~~text
∀ W V D M T G P N : Prop, (W ⟶ V ∧ D) ⟶ (V ⟶ M) ⟶ (M ⟶ T) ⟶ (D ⟶ G) ⟶ (G ⟶ P) ⟶
((M ∧ T) ∧ (G ∧ P) ⟶ N) ⟶ W ⟶ N
~~~

**回译**　依上条，无欲者静虚而能明通，动直而能公溥。若具此四者可称近圣，那么以无欲为要，便有望近圣。

**范围与前提**　从兼具四项说到近圣，取决于篇末「庶」字的读法。

调用　[SMR-005 · 由无欲到明通公溥](#smr-005)

[Lean 4 · nearingSagehood](../../corpus/chapters/SongMing.lean#L44-L48)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem nearingSagehood (W V D M T G P N : Prop) (root : W → V ∧ D)
    (vm : V → M) (mt : M → T) (dg : D → G) (gp : G → P)
    (near : (M ∧ T) ∧ (G ∧ P) → N) : W → N := by
  intro w
  exact near (fourAttainments W V D M T G P root vm mt dg gp w)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-007

**公于己与能公于人**

周敦頤 · 《周元公集》卷一 · [《周元公集》卷一 · 通書 · 公明第二十一](<https://zh.wikisource.org/w/index.php?oldid=1614594>)

> 公於己者公於人，未有不公於己而能公於人也

〈公明〉前一句从公于己说到公于人。后一句多一个「能」字，排除的是自己有私而还能公于人的情形。下文说「明不至則疑生」，接着又指出把能疑当作明相去太远。公、明各有要辨的一层。

**形式逻辑**　否定范围

X 人 · A 公于己 · B 公于人 · C 能公于人

~~~text
∀ (X : 𝒰) (A B C : X → Prop), (∀ x, A(x) ⟶ B(x)) ⟶ ¬ (∃ x, ¬ A(x) ∧ C(x)) ⟶ ∀ x,
(A(x) ⟶ B(x)) ∧ (C(x) ⟶ ¬ ¬ A(x))
~~~

**回译**　依前后两句，凡公于己的，也公于人。既然未有不公于己而能公于人者，那么对任何一位能公于人的，都可排除他不公于己。

**范围与前提**　前句的公于人与后句的能公于人分记。后一句由「未有」排除反例，回推到公于己的双重否定为止。

[Lean 4 · fairnessAndAbility](../../corpus/chapters/SongMing.lean#L51-L55)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem fairnessAndAbility {X : Type} (A B C : X → Prop)
    (outward : ∀ x, A x → B x) (none : ¬ (∃ x, ¬ A x ∧ C x)) :
    ∀ x, (A x → B x) ∧ (C x → ¬ ¬ A x) := by
  intro x
  exact ⟨outward x, fun c na => none ⟨x, na, c⟩⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-039

**动静所得的明与公**

周敦頤 · 《周元公集》卷一 · [《周元公集》卷一 · 通書 · 聖學第二十、公明第二十一 · 明與疑](<https://zh.wikisource.org/w/index.php?oldid=1614594>)

> 明不至則疑生。明，無疑也。

〈圣学〉的静虚、动直各有一段推演。紧接的〈公明〉给出两个可辨认的表现。公可以见于待人，明可以从疑惑是否还在看出。

**形式逻辑**　跨章合读

W 无欲 · V 静虚 · D 动直 · M 明 · T 通 · G 公 · P 溥 · B 公于人 · Q 疑

~~~text
∀ W V D M T G P B Q : Prop, (W ⟶ V ∧ D) ⟶ (V ⟶ M) ⟶ (M ⟶ T) ⟶ (D ⟶ G) ⟶ (G ⟶ P)
⟶ (G ⟶ B) ⟶ (M ⟶ ¬ Q) ⟶ W ⟶ (T ∧ ¬ Q) ∧ (P ∧ B)
~~~

**回译**　设无欲使人静虚、动直，静虚而明而通，动直而公而溥。若此公及于他人，此明排除疑惑，无欲者便通而无疑，溥而公于人。

**范围与前提**　把〈圣学〉之公落实为可及人的公，且把两章的明读作同一成就，是合读所用的两项解释。无疑只取作明的后果。

调用　[SMR-005 · 由无欲到明通公溥](#smr-005)

[Lean 4 · clarityInConduct](../../corpus/chapters/SongMing.lean#L304-L308)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem clarityInConduct (W V D M T G P B Q : Prop) (root : W → V ∧ D)
    (vm : V → M) (mt : M → T) (dg : D → G) (gp : G → P)
    (others : G → B) (clear : M → ¬ Q) (w : W) : (T ∧ ¬ Q) ∧ (P ∧ B) := by
  obtain ⟨⟨m,t⟩,g,p⟩ := fourAttainments W V D M T G P root vm mt dg gp w
  exact ⟨⟨t, clear m⟩, p, others g⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-008

**颜子见大而忘小**

周敦頤 · 《周元公集》卷一 · [《周元公集》卷一 · 通書 · 顏子第二十三](<https://zh.wikisource.org/w/index.php?oldid=1614594>)

> 見其大則心泰，心泰則無不足

〈颜子〉引陋巷不改其乐，问颜子不爱不求富贵而乐乎贫是何用心。答以所求另有至贵至爱，见大忘小，于是心泰，继而无不足。再说富贵贫贱处之一，由此说到能化而齐。

**形式逻辑**　释经推论

G 见其大 · H 心泰 · E 无不足 · O 富贵贫贱处之一 · C 能化而齐

~~~text
∀ G H E O C : Prop, (G ⟶ H) ⟶ (H ⟶ E) ⟶ (E ⟶ O) ⟶ (O ⟶ C) ⟶ G ⟶ H ∧ E ∧ O ∧ C
~~~

**回译**　若由见大而心泰，由心泰而无不足，由无不足而处之一，再由处之一而能化齐，那么见其大者，心泰而无不足，在富贵贫贱中处之如一，也就能化而齐。

**范围与前提**　所据卷一录文在「富貴」后作「貧賊」，从四库本录文读作贫贱。O 指在两种境遇中处之如一。附朱解本引一说以齐为齐于圣，《朱子语类》卷九十四去伪记以齐为一。C 保留章中用语。

[Lean 4 · yanHuiAtEase](../../corpus/chapters/SongMing.lean#L58-L65)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem yanHuiAtEase (G H E O C : Prop)
    (ease : G → H) (full : H → E) (alike : E → O) (change : O → C) :
    G → H ∧ E ∧ O ∧ C := by
  intro g
  have h := ease g
  have e := full h
  have o := alike e
  exact ⟨h, e, o, change o⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-040

**文章从动人到流传**

周敦頤 · 《周元公集》卷一 · [《周元公集》卷一 · 通書 · 文辭第二十八 · 美与传](<https://zh.wikisource.org/w/index.php?oldid=1614594>)

> 篤其實，而藝者書之，美則愛，愛則傳焉。

以车喻文时，周敦颐说到轮辕精饰却无人使用的车，接着又提到空车。读到篇中论美，所举的文章已经写下了笃实的德业。爱是从文辞之美到传布的中间一步。

**形式逻辑**　条件推论

X 文章 · D 载有笃实的德业 · B 辞美 · L 为人所爱 · T 流传

~~~text
∀ (X : 𝒰) (D B L T : X → Prop), (∀ x, D(x) ⟶ B(x) ⟶ L(x)) ⟶ (∀ x, L(x) ⟶ T(x)) ⟶
∀ x, D(x) ⟶ B(x) ⟶ L(x) ∧ T(x)
~~~

**回译**　若载有笃实德业的美文为人所爱，受爱又使文章流传，则每篇这样的美文既受喜爱又得流传。

**范围与前提**　D 在首项中限定所谈的文章。“爱”与“传”都按文章记，传者与最初读者可以有别。

[Lean 4 · writingTravels](../../corpus/chapters/SongMing.lean#L311-L316)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem writingTravels {X : Type} (D B L T : X → Prop)
    (delight : ∀ x, D x → B x → L x) (carry : ∀ x, L x → T x) :
    ∀ x, D x → B x → L x ∧ T x := by
  intro x d b
  have l := delight x d b
  exact ⟨l, carry x l⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-041

**文辞传开之后的两位读者**

周敦頤 · 《周元公集》卷一 · [《周元公集》卷一 · 通書 · 文辭第二十八 · 贤者与不贤者](<https://zh.wikisource.org/w/index.php?oldid=1614594>)

> 雖父兄臨之，師保勉之，不學也

“贤者得以学而至之”写文章传开后可有的收获。接着写不贤者，即使父兄师保在旁，也可能不肯学。流传所打开的机会要分到具体读者身上。

**形式逻辑**　反模型

固定一篇载道之文 · B 辞美 · L 受爱 · T 流传 · R 接触该文 · A 从中学习 · false、true 分指两位读者

~~~text
∃ (B L T : Prop) (R A : 𝔹 → Prop), B ∧ (B ⟶ L) ∧ (L ⟶ T) ∧ T ∧ (∀ i, R(i)) ∧
A(false) ∧ ¬ A(true) ∧ ¬ (∀ i, R(i) ⟶ A(i))
~~~

**回译**　可以有一篇辞美且由美而爱、由爱而传的文章。两位读者都接触了它，一位学，另一位不学，于是并非凡读者都学。

**范围与前提**　两人读同一篇文字、贤者确已学，是为检验全称推断选定的情形。原句的“得以”仍留有选择余地。

[Lean 4 · readersMayDiffer](../../corpus/chapters/SongMing.lean#L319-L323)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem readersMayDiffer : ∃ (B L T : Prop) (R A : Bool → Prop),
    B ∧ (B → L) ∧ (L → T) ∧ T ∧ (∀ i, R i) ∧ A false ∧ ¬ A true ∧ ¬ (∀ i, R i → A i) := by
  have n : ¬ (true = false) := fun h => Bool.false_ne_true h.symm
  exact ⟨True, True, True, fun _ => True, fun i => i = false, trivial, id, id, trivial,
    fun _ => trivial, rfl, n, fun h => n (h true trivial)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-009

**气聚为万物，万物散为太虚**

張載 · 《正蒙》 · [《正蒙》太和篇第一 · 聚散段](<https://zh.wikisource.org/w/index.php?oldid=2589369>)

> 氣不能不聚而為萬物，萬物不能不散而為太虛

〈太和〉说天地之气聚散攻取虽有百端，其理「順而不妄」。说到气聚为万物、万物散为太虚，各用一次「不能不」，又以「不得已而然」总说出入。

**形式逻辑**　历程中的必然

W 历程 · ℕ 阶段序号 · L 合乎此理 · Q 有气 · F 聚为物 · V 散为太虚

~~~text
∀ (W : 𝒰) (L : W → Prop) (Q F V : W → ℕ → Prop), (∀ w, L(w) ⟶ ∀ t, Q(w,t) ⟶ ∃ u,
t < u ∧ F(w,u)) ⟶ (∀ w, L(w) ⟶ ∀ u, F(w,u) ⟶ ∃ v, u < v ∧ V(w,v)) ⟶ ∀ w, L(w) ⟶
∀ t, Q(w,t) ⟶ ∃ u v, t < u ∧ F(w,u) ∧ u < v ∧ V(w,v)
~~~

**回译**　若在所有合乎此理的历程中，有气之后必有聚而成物之时，成物之后必有复散之时，则在任一这样的历程中，从有气处都能依次找到成物、复散的阶段。

**范围与前提**　「不能不」按一切合乎此理的历程都如此来读。阶段用自然数按先后标记，聚散之间相隔多久未作规定。

用于　[SMR-010 · 复散为太虚，气仍在而无形](#smr-010)

[Lean 4 · courseOfQi](../../corpus/chapters/SongMing.lean#L68-L75)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem courseOfQi {W : Type} (L : W → Prop) (Q F V : W → Nat → Prop)
    (gather : ∀ w, L w → ∀ t, Q w t → ∃ u, t < u ∧ F w u)
    (scatter : ∀ w, L w → ∀ u, F w u → ∃ v, u < v ∧ V w v) :
    ∀ w, L w → ∀ t, Q w t → ∃ u v, t < u ∧ F w u ∧ u < v ∧ V w v := by
  intro w law t q
  obtain ⟨u, tu, hu⟩ := gather w law t q
  obtain ⟨v, uv, hv⟩ := scatter w law u hu
  exact ⟨u, v, tu, hu, uv, hv⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-010

**复散为太虚，气仍在而无形**

張載 · 《正蒙》 · [《正蒙》太和篇第一 · 太虚与气](<https://zh.wikisource.org/w/index.php?oldid=2589369>)

> 太虛不能無氣

「太虛不能無氣」在两个「不能不」之前。物散为太虚，仍是有气之时。再接上本段的「散入無形」，便能在气聚为物以后的复散之处，同说有气与无形。

**形式逻辑**　历程推论

W 历程 · ℕ 阶段序号 · L 合乎此理 · Q 有气 · F 聚为物 · V 散为太虚 · H 有形

~~~text
∀ (W : 𝒰) (L : W → Prop) (Q F V H : W → ℕ → Prop), (∀ w, L(w) ⟶ ∀ t, Q(w,t) ⟶ ∃
u, t < u ∧ F(w,u)) ⟶ (∀ w, L(w) ⟶ ∀ u, F(w,u) ⟶ ∃ v, u < v ∧ V(w,v)) ⟶ (∀ w,
L(w) ⟶ ∀ v, V(w,v) ⟶ Q(w,v)) ⟶ (∀ w, L(w) ⟶ ∀ v, V(w,v) ⟶ ¬ H(w,v)) ⟶ ∀ w, L(w)
⟶ ∀ t, Q(w,t) ⟶ ∃ u v, t < u ∧ F(w,u) ∧ u < v ∧ V(w,v) ∧ Q(w,v) ∧ ¬ H(w,v)
~~~

**回译**　在合乎此理的历程中，若有气而后聚为物、成物而后复散为太虚，且复散时气仍在而无形，那么从有气处便能指出后来的成物、复散两段，并在后一段指出有气而无形。

**范围与前提**　两项补充都只用于原来所取的历程。结论保留复散在成物之后这一层先后。张载说聚散皆吾体，所见的形则随聚散而变。

调用　[SMR-009 · 气聚为万物，万物散为太虚](#smr-009)

用于　[SMR-043 · 气聚复散的历程与离明所及](#smr-043)

[Lean 4 · qiAfterDispersal](../../corpus/chapters/SongMing.lean#L78-L87)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem qiAfterDispersal {W : Type} (L : W → Prop) (Q F V H : W → Nat → Prop)
    (gather : ∀ w, L w → ∀ t, Q w t → ∃ u, t < u ∧ F w u)
    (scatter : ∀ w, L w → ∀ u, F w u → ∃ v, u < v ∧ V w v)
    (present : ∀ w, L w → ∀ v, V w v → Q w v)
    (formless : ∀ w, L w → ∀ v, V w v → ¬ H w v) :
    ∀ w, L w → ∀ t, Q w t →
      ∃ u v, t < u ∧ F w u ∧ u < v ∧ V w v ∧ Q w v ∧ ¬ H w v := by
  intro w law t q
  obtain ⟨u, v, tu, hu, uv, hv⟩ := courseOfQi L Q F V gather scatter w law t q
  exact ⟨u, v, tu, hu, uv, hv, present w law v hv, formless w law v hv⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-042

**无形时离明何以不得施**

張載 · 《正蒙》 · [《正蒙》太和篇第一 · 離明段 · 氣聚與不聚](<https://zh.wikisource.org/w/index.php?oldid=2589369>)

> 氣聚則離明得施而有形，氣不聚則離明不得施而無形。

“离明”在这里与辨察形象有关。气聚时有形可见。若这时无形，便排除了气聚，接着可用张载对不聚所作的说明解释离明何以不得施。

**形式逻辑**　否定条件

固定一个时段 · G 气聚 · L 离明得施 · H 有形

~~~text
∀ G L H : Prop, (G ⟶ L ∧ H) ⟶ (¬ G ⟶ ¬ L ∧ ¬ H) ⟶ ¬ H ⟶ ¬ G ∧ ¬ L
~~~

**回译**　若气聚时离明得施而有形，不聚时离明不得施而无形，那么无形时气并未聚，离明也无从施展。

**范围与前提**　否定的范围落在聚这一状态。这里尚未对气的存亡下判断。

用于　[SMR-043 · 气聚复散的历程与离明所及](#smr-043)

[Lean 4 · noFormNoSight](../../corpus/chapters/SongMing.lean#L326-L329)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem noFormNoSight (G L H : Prop) (seen : G → L ∧ H)
    (unseen : ¬ G → ¬ L ∧ ¬ H) (hidden : ¬ H) : ¬ G ∧ ¬ L := by
  have dispersed : ¬ G := fun g => hidden (seen g).2
  exact ⟨dispersed, (unseen dispersed).1⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-043

**气聚复散的历程与离明所及**

張載 · 《正蒙》 · [《正蒙》太和篇第一 · 聚散、離明兩段 · 幽明之故](<https://zh.wikisource.org/w/index.php?oldid=2589369>)

> 故聖人仰觀俯察，但云「知幽明之故」，不云「知有無之故」。

同一历程中，气聚为物，复散为太虚。前段已说太虚无形，后段说明离明能够施展的条件。将两段接起来，便可以指出哪一刻气仍在，离明却已无形可照。

**形式逻辑**　篇内合读

W 历程 · L 合乎此理 · t、u、v 阶段 · Q 有气 · F 成物 · V 散为太虚 · H 有形 · G 气聚 · S 离明得施

~~~text
∀ (W : 𝒰) (L : W → Prop) (Q F V H G S : W → ℕ → Prop), (∀ w, L(w) ⟶ ∀ t, Q(w,t)
⟶ ∃ u, t < u ∧ F(w,u)) ⟶ (∀ w, L(w) ⟶ ∀ u, F(w,u) ⟶ ∃ v, u < v ∧ V(w,v)) ⟶ (∀ w,
L(w) ⟶ ∀ v, V(w,v) ⟶ Q(w,v)) ⟶ (∀ w, L(w) ⟶ ∀ v, V(w,v) ⟶ ¬ H(w,v)) ⟶ (∀ w v,
G(w,v) ⟶ S(w,v) ∧ H(w,v)) ⟶ (∀ w v, ¬ G(w,v) ⟶ ¬ S(w,v) ∧ ¬ H(w,v)) ⟶ ∀ w, L(w)
⟶ ∀ t, Q(w,t) ⟶ ∃ u v, t < u ∧ F(w,u) ∧ u < v ∧ V(w,v) ∧ Q(w,v) ∧ ¬ G(w,v) ∧ ¬
S(w,v)
~~~

**回译**　设合规律的历程中有气必继以成物，成物必继以散为太虚，太虚有气却无形，气聚与否又依前条支配离明与形。则从任何这类历程中有气的一刻出发，都可找到其后成物、再散为太虚的两个阶段。后一个阶段气仍在而未聚，离明不得施。

**范围与前提**　把两段的“形”按同一标准读。先由太虚无形排除聚，便可接到离明句，无须另设“散为太虚便不聚”的前提。

调用　[SMR-010 · 复散为太虚，气仍在而无形](#smr-010) · [SMR-042 · 无形时离明何以不得施](#smr-042)

[Lean 4 · qiBeyondVisibility](../../corpus/chapters/SongMing.lean#L332-L342)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem qiBeyondVisibility {W : Type} (L : W → Prop) (Q F V H G S : W → Nat → Prop)
    (gather : ∀ w, L w → ∀ t, Q w t → ∃ u, t < u ∧ F w u)
    (scatter : ∀ w, L w → ∀ u, F w u → ∃ v, u < v ∧ V w v)
    (present : ∀ w, L w → ∀ v, V w v → Q w v)
    (formless : ∀ w, L w → ∀ v, V w v → ¬ H w v)
    (seen : ∀ w v, G w v → S w v ∧ H w v)
    (unseen : ∀ w v, ¬ G w v → ¬ S w v ∧ ¬ H w v) :
    ∀ w, L w → ∀ t, Q w t → ∃ u v, t < u ∧ F w u ∧ u < v ∧ V w v ∧ Q w v ∧ ¬ G w v ∧ ¬ S w v := by
  intro w l t q
  obtain ⟨u,v,tu,f,uv,hv,remains,nh⟩ := qiAfterDispersal L Q F V H gather scatter present formless w l t q
  exact ⟨u, v, tu, f, uv, hv, remains, noFormNoSight (G w v) (S w v) (H w v) (seen w v) (unseen w v) nh⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-011

**离明所见与气散无形**

張載 · 《正蒙》 · [《正蒙》太和篇第一 · 离明段](<https://zh.wikisource.org/w/index.php?oldid=2589369>)

> 方其散也，安得遽謂之無？

〈太和〉说气不聚，离明不得施而无形。张载因而问，正在散时，怎能遽谓之无。下文把气聚散于太虚比作冰凝释于水，接着说「知太虛即氣」。冰形虽可消释，水仍在，正可比气散而形不见。

**形式逻辑**　释义推论

T 所察的情形 · V 气散入太虚 · G 气聚 · L 离明得施 · H 有形 · Q 气在

~~~text
∀ (T : 𝒰) (V G L H Q : T → Prop), (∀ t, V(t) ⟶ ¬ G(t)) ⟶ (∀ t, ¬ G(t) ⟶ ¬ L(t) ∧
¬ H(t)) ⟶ (∀ t, V(t) ⟶ Q(t)) ⟶ ∀ t, V(t) ⟶ (¬ L(t) ∧ ¬ H(t)) ∧ Q(t)
~~~

**回译**　若气散入太虚时不聚，不聚则离明不得施而无形，又知道太虚不能无气，那么在气散时，离明无所施，形不可见，气仍在。

**范围与前提**　气仍在的根据取自「太虛不能無氣」。冰水譬喻说的是所依仍存，冰释后的水依然可见。

[Lean 4 · hiddenInDispersal](../../corpus/chapters/SongMing.lean#L90-L94)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem hiddenInDispersal {T : Type} (V G L H Q : T → Prop)
    (dispersed : ∀ t, V t → ¬ G t) (unseen : ∀ t, ¬ G t → ¬ L t ∧ ¬ H t)
    (present : ∀ t, V t → Q t) : ∀ t, V t → (¬ L t ∧ ¬ H t) ∧ Q t := by
  intro t v
  exact ⟨unseen t (dispersed t v), present t v⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-012

**张载论虚生气说的后果**

張載 · 《正蒙》 · [《正蒙》太和篇第一 · 虚能生气段](<https://zh.wikisource.org/w/index.php?oldid=2589369>)

> 若謂虛能生氣，則虛無窮，氣有限，體用殊絕

〈太和〉先说「知虛空即氣」，认为有无、隐显、神化、性命通一无二。随后用「若謂」领起虚能生气说，连举虚无穷、气有限、体用殊绝三项。依前面所说的通一，体用隔绝正是他不能接受的后果。

**形式逻辑**　归谬重构

B 所批的虚生气说 · V 虚无穷 · Q 气有限 · D 体用殊绝

~~~text
∀ B V Q D : Prop, (B ⟶ V ∧ Q ∧ D) ⟶ ¬ D ⟶ ¬ B
~~~

**回译**　若照张载的理解，虚生气说会带来虚无穷、气有限、体用隔绝，而体用相隔又与通一无二相悖，就应拒绝这种虚生气说。

**范围与前提**　三项后果依文并列，归谬实际用的是体用殊绝一项。不容体用隔绝，取自上文通一无二的意思。

[Lean 4 · rejectSeparateSource](../../corpus/chapters/SongMing.lean#L97-L100)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem rejectSeparateSource (B V Q D : Prop)
    (consequences : B → V ∧ Q ∧ D) (unity : ¬ D) : ¬ B := by
  intro b
  exact unity (consequences b).2.2
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-013

**张载所引「有生於無」与《老子》第四十章**

張載 · 《正蒙》 · [《正蒙》太和篇第一 · 虚能生气段 · 与第四十章对读](<https://zh.wikisource.org/w/index.php?oldid=2589369>)

> 入老氏「有生於無」自然之論

张载把虚能生气说归入老氏「有生於無」之论。回看王弼本《老子》第四十章，这四字紧接「天下萬物生於有」。王弼注说万物以有为生，有之所始以无为本。有字在前一句是万物之所从生，到后一句又从有追溯到无。

**形式逻辑**　引文对读

X 文中所说各项 · W 属于万物 · B(x,y) x 生于 y · a 有 · n 无

~~~text
∀ (X : 𝒰) (W : X → Prop) (B : X → X → Prop) (a n : X), (∀ x, W(x) ⟶ B(x,a)) ⟶
B(a,n) ⟶ ∀ x, W(x) ⟶ ∃ y, y = a ∧ B(x,y) ∧ B(y,n)
~~~

**回译**　若天下万物都生于有，而有生于无，那么就万物中的每一物，都能指出两句共用的有，此物生于有，有又生于无。

**范围与前提**　这里只将《老子》两处「生於」相接，保留其中的有。以气、虚来讲有、无，又说气有限，出自张载对这句话的理解。

[Lean 4 · twoUsesOfBeing](../../corpus/chapters/SongMing.lean#L103-L107)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem twoUsesOfBeing {X : Type} (W : X → Prop) (B : X → X → Prop) (a n : X)
    (things : ∀ x, W x → B x a) (source : B a n) :
    ∀ x, W x → ∃ y, y = a ∧ B x y ∧ B y n := by
  intro x hx
  exact ⟨a, rfl, things x hx, source⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-044

**由清说到神的中间一步**

張載 · 《正蒙》 · [《正蒙》太和篇第一 · 清濁段 · 太虛與神](<https://zh.wikisource.org/w/index.php?oldid=2589369>)

> 太虛為清，清則無礙，無礙故神

张载说太虚为清，继而写“无碍”。同段写浊则碍、碍则形。有碍与无碍使清浊各自通往不同的结果。

**形式逻辑**　条件推论

V 为太虚 · C 清 · B 有碍 · S 神 · D 浊 · H 有形

~~~text
∀ V C B S D H : Prop, (V ⟶ C) ⟶ (C ⟶ ¬ B) ⟶ (¬ B ⟶ S) ⟶ (D ⟶ B) ⟶ (B ⟶ H) ⟶ (V ⟶
S ∧ ¬ D) ∧ (D ⟶ H ∧ ¬ C)
~~~

**回译**　若太虚为清，清便无碍，无碍故神，又若浊便有碍而有碍则有形，那么太虚为神且不浊，浊则有形且不清。

**范围与前提**　“无碍”取有碍的否定，清浊只就同一方面、同一时刻相检。由无碍不能倒推无形，太虚无形另有原句。

[Lean 4 · clarityAndObstruction](../../corpus/chapters/SongMing.lean#L345-L352)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem clarityAndObstruction (V C B S D H : Prop) (clear : V → C) (openWay : C → ¬ B)
    (subtle : ¬ B → S) (cloudy : D → B) (form : B → H) :
    (V → S ∧ ¬ D) ∧ (D → H ∧ ¬ C) := by
  constructor
  · intro v
    have unobstructed := openWay (clear v)
    exact ⟨subtle unobstructed, fun d => unobstructed (cloudy d)⟩
  · exact fun d => ⟨form (cloudy d), fun c => openWay c (cloudy d)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-045

**从两端的作用回看一的可见**

張載 · 《正蒙》 · [《正蒙》太和篇第一 · 兩體段 · 一與兩](<https://zh.wikisource.org/w/index.php?oldid=2589369>)

> 兩不立則一不可見，一不可見則兩之用息。

张载随即以虚实、动静、聚散、清浊指明“两体”。用聚散作例，若两端的作用仍行，就可依次排除一不可见、聚散两端不立。

**形式逻辑**　必要条件

T 两端成立 · V 一可见 · U 两端之用在运行

~~~text
∀ T V U : Prop, (¬ T ⟶ ¬ V) ⟶ (¬ V ⟶ ¬ U) ⟶ U ⟶ ¬ ¬ V ∧ ¬ ¬ T
~~~

**回译**　若两端不立则一不可见，一不可见则两端之用止息，那么两端之用仍在时，可以排除一不可见，也可排除两端不立。

**范围与前提**　用“用不再运行”表达息。“一可见”保留一得以显现的意思，和离明照见有形物分开解释。

[Lean 4 · unityShownInUse](../../corpus/chapters/SongMing.lean#L355-L358)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem unityShownInUse (T V U : Prop) (pair : ¬ T → ¬ V)
    (use : ¬ V → ¬ U) (active : U) : ¬ ¬ V ∧ ¬ ¬ T := by
  have shown : ¬ ¬ V := fun nv => use nv active
  exact ⟨shown, fun nt => shown (pair nt)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-046

**一的显现与一的存在**

張載 · 《正蒙》 · [《正蒙》太和篇第一 · 兩體段、感通段 · 不有兩則無一](<https://zh.wikisource.org/w/index.php?oldid=2589369>)

> 感而後有通，不有兩則無一。

前段两次谈“一”的可见，下一段的“不有两则无一”直接谈一之有无。若省去后一句，前段那两条关系容许一尚在而无从显现。

**形式逻辑**　反模型

T 两端成立 · V 一可见 · U 两端之用在运行 · O 一存在

~~~text
∃ T V U O : Prop, (¬ T ⟶ ¬ V) ∧ (¬ V ⟶ ¬ U) ∧ (V ⟶ O) ∧ ¬ T ∧ O ∧ ¬ (¬ T ⟶ ¬ O)
~~~

**回译**　可以同时保留两端不立则一不可见、一不可见则两端之用息，并让一的显现以其存在为条件，而两端不立时一仍存在。“两端不立则无一”在此不成立。

**范围与前提**　只检验前段两项前提，另加可见蕴含存在。张载在下一段明说的“不有两则无一”恰能排除这个模型。

[Lean 4 · hiddenUnity](../../corpus/chapters/SongMing.lean#L361-L363)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem hiddenUnity : ∃ T V U O : Prop, (¬ T → ¬ V) ∧ (¬ V → ¬ U) ∧
    (V → O) ∧ ¬ T ∧ O ∧ ¬ (¬ T → ¬ O) := by
  exact ⟨False, False, False, True, id, id, False.elim, id, trivial, fun h => h id trivial⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-014

**民吾同胞与颠连无告者**

張載 · 《西銘》 · [《西銘》 · 同胞与无告者](<https://zh.wikisource.org/w/index.php?oldid=2051481>)

> 民，吾同胞；物，吾與也。

《西铭》开头称乾父坤母，从我的体与性说到「民，吾同胞」。下文说疲癃、残疾、茕独、鳏寡皆是我兄弟中颠连无告的。兄弟一称承接同胞，无告则点出了所举诸人的处境。

**形式逻辑**　范围与实例

X 人 · K 同胞 · D 位于所举困境 · U 颠连无告

~~~text
∀ (X : 𝒰) (K D U : X → Prop), (∀ x, K(x)) ⟶ (∀ x, D(x) ⟶ U(x)) ⟶ ∀ x, D(x) ⟶
K(x) ∧ U(x)
~~~

**回译**　若凡人皆同胞，所列诸人又都颠连无告，则这些人中的每一位都是无告的同胞。

**范围与前提**　论域限人。「物，吾與也」另有所指。无告这一层据下文另列。

用于　[SMR-015 · 保之与为子之道](#smr-015)

[Lean 4 · kinInDistress](../../corpus/chapters/SongMing.lean#L110-L112)　无公理依赖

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

**保之与为子之道**

張載 · 《西銘》 · [《西銘》 · 无告者与保之](<https://zh.wikisource.org/w/index.php?oldid=2051481>)

> 於時保之，子之翼也

「於時保之，子之翼也」紧接兄弟中颠连无告者。本条就近将「之」读作这些兄弟，把保助他们的举动放在自己为天地之子的职分里理解。随后知化、穷神也依述事、继志来说。

**形式逻辑**　规范解释

X 人 · K 同胞 · D 位于所举困境 · U 颠连无告 · H 我确有保助 · Y 此次保助体现子职

~~~text
∀ (X : 𝒰) (K D U H Y : X → Prop), (∀ x, K(x)) ⟶ (∀ x, D(x) ⟶ U(x)) ⟶ (∀ x, K(x)
⟶ U(x) ⟶ H(x) ⟶ Y(x)) ⟶ ∀ x, D(x) ⟶ H(x) ⟶ Y(x)
~~~

**回译**　若凡人皆同胞，所列诸人皆无告，而保助无告的同胞体现子职，那么我若保助其中任何一位，所做的这件事就体现了子职。

**范围与前提**　以照应无告者解释「保之」，是此条的读法。H 表示实际所行，Y 是对这件事的判断。

调用　[SMR-014 · 民吾同胞与颠连无告者](#smr-014)

[Lean 4 · careAsFilial](../../corpus/chapters/SongMing.lean#L115-L120)　无公理依赖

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

**时习而熟，熟而悦**

朱熹 · 《論語集注》 · [《四書章句集註》維基文庫點校本，論語集注卷一 · 學而 1.1 · 朱注](<https://zh.wikisource.org/w/index.php?oldid=14099994>)

> 既學而又時時習之，則所學者熟，而中心喜說

朱熹以效释学，以鸟屡飞释习。读到「學而時習之」，他把所学者熟写在心中喜悦以前，随后又说「其進自不能已矣」。章末论成德时，仍由学之正、习之熟说到悦之深。

**形式逻辑**　释经推论

X 所学之事 · L 既学 · R 时时习之 · F 所学熟 · J 由此心中喜悦

~~~text
∀ (X : 𝒰) (L R F J : X → Prop), (∀ x, L(x) ⟶ R(x) ⟶ F(x)) ⟶ (∀ x, F(x) ⟶ J(x)) ⟶
∀ x, L(x) ⟶ R(x) ⟶ F(x) ∧ J(x)
~~~

**回译**　若既学而时时习之便熟，熟则心喜，那么凡所学而时时练习的事，学者都能渐渐熟习，心中也因之喜悦。

**范围与前提**　就同一位学者、同一件所学的事说。承接「而中心喜說」，取熟而致悦的读法。

[Lean 4 · repeatedPractice](../../corpus/chapters/SongMing.lean#L123-L128)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem repeatedPractice {X : Type} (L R F J : X → Prop)
    (practice : ∀ x, L x → R x → F x) (joy : ∀ x, F x → J x) :
    ∀ x, L x → R x → F x ∧ J x := by
  intro x l r
  have f := practice x l r
  exact ⟨f, joy x f⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-017

**程子说所学在我**

朱熹 · 《論語集注》 · [《四書章句集註》維基文庫點校本，論語集注卷一 · 學而 1.1 · 引程子](<https://zh.wikisource.org/w/index.php?oldid=14099994>)

> 時習之，則所學者在我，故說。

《集注》在朱熹说时习而熟之后又录程子语，先说时时思绎，浃洽于中则悦。下一条以「學者，將以行之也」起头，说时习则所学在我，故悦。

**形式逻辑**　引语释义

R 既学而时习 · I 所学在我 · J 心中喜悦

~~~text
∀ R I J : Prop, (R ⟶ I) ⟶ (I ⟶ J) ⟶ R ⟶ I ∧ J
~~~

**回译**　若时习则所学在我，所学在我故悦，那么学了又时时练习，所学就归自己掌握，心里也因之喜悦。

**范围与前提**　这里只展开《集注》所引程子第二段话。上一条的熟与这一条的在我，可以参看曾子三省章「傳，謂受之於師。習，謂熟之於己」。

[Lean 4 · learnedAsOnesOwn](../../corpus/chapters/SongMing.lean#L131-L133)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem learnedAsOnesOwn (R I J : Prop) (own : R → I) (joy : I → J) : R → I ∧ J := by
  intro r
  exact ⟨own r, joy (own r)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-018

**学思章所说的罔与殆**

朱熹 · 《論語集注》 · [《四書章句集註》維基文庫點校本，論語集注卷一 · 為政 2.15 · 朱注](<https://zh.wikisource.org/w/index.php?oldid=14099994>)

> 不求諸心，故昏而無得。不習其事，故危而不安。

经文说学而不思则罔，思而不学则殆。朱熹解释各自的缘故，前者未就所学求诸心，后者虽经思量却未就事习熟。不求诸心便昏而无得，不习其事便危而不安。

**形式逻辑**　经注合读

L 学 · S 思 · H 求诸心 · P 习其事 · W 昏而无得 · D 危而不安

~~~text
∀ L S H P W D : Prop, (L ⟶ ¬ S ⟶ ¬ H) ⟶ (S ⟶ ¬ L ⟶ ¬ P) ⟶ (¬ H ⟶ W) ⟶ (¬ P ⟶ D)
⟶ (L ∧ ¬ S ⟶ W) ∧ (S ∧ ¬ L ⟶ D)
~~~

**回译**　依注，学而不思便未求诸心，思而不学便未习其事。若前一种缺失使人昏而无得，后一种使人危而不安，就分别得到经文所说的罔与殆。

**范围与前提**　学、思、求诸心、习其事均就本章同一所学而言。《朱子语类》卷二十四淳记还将讲究义理、读书、问人做事都列入学。

[Lean 4 · studyAndReflection](../../corpus/chapters/SongMing.lean#L136-L140)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem studyAndReflection (L S H P W D : Prop)
    (unexamined : L → ¬ S → ¬ H) (unpractised : S → ¬ L → ¬ P)
    (lost : ¬ H → W) (uneasy : ¬ P → D) :
    (L ∧ ¬ S → W) ∧ (S ∧ ¬ L → D) := by
  exact ⟨fun h => lost (unexamined h.1 h.2), fun h => uneasy (unpractised h.1 h.2)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-019

**知之为知之，不知为不知**

朱熹 · 《論語集注》 · [《四書章句集註》維基文庫點校本，論語集注卷一 · 為政 2.17 · 朱注](<https://zh.wikisource.org/w/index.php?oldid=14099994>)

> 雖或不能盡知，而無自欺之蔽

朱熹据子路好勇，以「蓋」字推想他或有把不知强说成知的时候。按夫子的教法，知的事认作知，不知的事也认作不知。虽未尽知，仍免自欺。注末接着说到「由此而求之」。

**形式逻辑**　释经推论

X 所论之事 · K 知道 · A 自认知 · N 自认不知

~~~text
∀ (X : 𝒰) (K A N : X → Prop), (∀ x, A(x) ↔ K(x)) ⟶ (∀ x, N(x) ↔ ¬ K(x)) ⟶ (∃ x,
¬ K(x)) ⟶ (∃ x, N(x) ∧ ¬ A(x)) ∧ ¬ (∃ x, (A(x) ∧ ¬ K(x)) ∨ (N(x) ∧ K(x)))
~~~

**回译**　若所知与所不知都能据实认取，且确有未曾知道的事，那么至少有一件事，自己认作不知，也就没有认作知。凡所认取，既无以不知为知，也无以知为不知。

**范围与前提**　两种自认分开记，以便写出主动认取不知。「無自欺之蔽」在这里限于这两种错认。如何接着去求，见注文末句。

[Lean 4 · acknowledgeIgnorance](../../corpus/chapters/SongMing.lean#L143-L151)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem acknowledgeIgnorance {X : Type} (K A N : X → Prop)
    (yes : ∀ x, A x ↔ K x) (no : ∀ x, N x ↔ ¬ K x) (gap : ∃ x, ¬ K x) :
    (∃ x, N x ∧ ¬ A x) ∧ ¬ (∃ x, (A x ∧ ¬ K x) ∨ (N x ∧ K x)) := by
  obtain ⟨x, unknown⟩ := gap
  refine ⟨⟨x, (no x).mpr unknown, fun a => unknown ((yes x).mp a)⟩, ?_⟩
  rintro ⟨y, claim⟩
  rcases claim with h | h
  · exact h.2 ((yes y).mp h.1)
  · exact (no y).mp h.1 h.2
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-024

**从知尽到意可实、心可正**

朱熹 · 《大學章句》 · [《四書章句集註》維基文庫點校本，大學章句 · 經一章 · 知至意誠句注](<https://zh.wikisource.org/w/index.php?oldid=14099991>)

> 知既盡，則意可得而實矣

经文「知至而后意誠」下，朱熹说知既尽则意可得而实。下一句意既实则心可得而正，连用两个可字。《朱子语类》卷十五宇记，有的学者自然能如此，有的当循序做，朱熹概括为知至了，意诚便易。

**形式逻辑**　可能条件

S 修习情形 · A(s,t) 从 s 可以做到 t · K 知尽 · E 意实 · P 心正

~~~text
∀ (S : 𝒰) (A : S → S → Prop) (K E P : S → Prop), (∀ s, K(s) ⟶ ∃ t, A(s,t) ∧
E(t)) ⟶ (∀ t, E(t) ⟶ ∃ u, A(t,u) ∧ P(u)) ⟶ ∀ s, K(s) ⟶ ∃ t u, A(s,t) ∧ E(t) ∧
A(t,u) ∧ P(u)
~~~

**回译**　若知尽便有使意实的可能，意实便有使心正的可能，则从知尽之处可以说到意实，又可由意实说到心正。

**范围与前提**　两个「可得而」各依能够做到来读。三处所记的情形可以相同。此式只顺次列出条件，未规定要等多久。

用于　[SMR-047 · 知尽时的意可实与意已实](#smr-047)

[Lean 4 · sincerityAndRectification](../../corpus/chapters/SongMing.lean#L183-L190)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem sincerityAndRectification {S : Type} (A : S → S → Prop) (K E P : S → Prop)
    (sincere : ∀ s, K s → ∃ t, A s t ∧ E t)
    (upright : ∀ t, E t → ∃ u, A t u ∧ P u) :
    ∀ s, K s → ∃ t u, A s t ∧ E t ∧ A t u ∧ P u := by
  intro s k
  obtain ⟨t, st, e⟩ := sincere s k
  obtain ⟨u, tu, p⟩ := upright t e
  exact ⟨t, u, st, e, tu, p⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-047

**知尽时的意可实与意已实**

朱熹 · 《大學章句》 · [《四書章句集註》維基文庫點校本，大學章句 · 經一章「意既實」句注、傳第六章末注](<https://zh.wikisource.org/w/index.php?oldid=14099991>)

> 然或己明而不謹乎此，則其所明又非己有，而無以為進德之基。

经文下两次说“可得而”。朱熹在诚意章末又写已经明白却不在此处谨慎的情形。把每一步能做到什么与起步时已做到什么分开，就能辨明慎独的工夫落在哪里。

**形式逻辑**　可能条件的反模型

修习情形用自然数编号 · R 可由此达到 · K 知尽 · E 意实 · P 心正 · 0 当前

~~~text
∃ (R : ℕ → ℕ → Prop) (K E P : ℕ → Prop), (∀ s, K(s) ⟶ ∃ t, R(s,t) ∧ E(t)) ∧ (∀
t, E(t) ⟶ ∃ u, R(t,u) ∧ P(u)) ∧ K(0) ∧ ¬ E(0) ∧ ¬ P(0) ∧ ∃ t u, R(0,t) ∧ E(t) ∧
R(t,u) ∧ P(u)
~~~

**回译**　可以使知尽者能使意实、意实者能使心正，同时在当前知尽而意尚未实、心尚未正，且确有一条由当前到意实再到心正的进路。

**范围与前提**　只检验经注两项“可得而”的推论强度。模型选三个不同情形来说明可能性。章末的“己明”提供重读的线索，不径直等同于知尽。

调用　[SMR-024 · 从知尽到意可实、心可正](#smr-024)

[Lean 4 · possibleStepsApart](../../corpus/chapters/SongMing.lean#L366-L380)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem possibleStepsApart : ∃ (R : Nat → Nat → Prop) (K E P : Nat → Prop),
    (∀ s, K s → ∃ t, R s t ∧ E t) ∧ (∀ t, E t → ∃ u, R t u ∧ P u) ∧
    K 0 ∧ ¬ E 0 ∧ ¬ P 0 ∧ ∃ t u, R 0 t ∧ E t ∧ R t u ∧ P u := by
  let R := fun (s t : Nat) => t = s + 1
  let K := fun s : Nat => s = 0
  let E := fun s : Nat => s = 1
  let P := fun s : Nat => s = 2
  have first : ∀ s, K s → ∃ t, R s t ∧ E t := by
    intro s h
    exact ⟨1, congrArg Nat.succ (Eq.symm h), rfl⟩
  have nextStep : ∀ t, E t → ∃ u, R t u ∧ P u := by
    intro t h
    exact ⟨2, congrArg Nat.succ (Eq.symm h), rfl⟩
  exact ⟨R, K, E, P, first, nextStep, rfl, Nat.zero_ne_add_one 0, Nat.zero_ne_add_one 1,
    sincerityAndRectification R K E P first nextStep 0 rfl⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-020

**补传从人心有知、物各有理说起**

朱熹 · 《大學章句》 · [《四書章句集註》維基文庫點校本，大學章句 · 傳第五章 · 朱熹補傳](<https://zh.wikisource.org/w/index.php?oldid=14099991>)

> 人心之靈莫不有知，而天下之物莫不有理

朱熹在「此謂知之至也」以前断有阙文，明言取程子之意补传。补文以人心皆有知、天下之物皆有理为起点，接着说理有未穷、知有不尽。于是论大学始教，须使学者就事物「因其已知之理而益窮之」。

**形式逻辑**　教学条件

P 学者 · X 事物 · K 心有知 · H 物有理 · O 应使学者就此物依已知之理而益穷之

~~~text
∀ (P X : 𝒰) (K : P → Prop) (H : X → Prop) (O : P → X → Prop), (∀ p, K(p)) ⟶ (∀
x, H(x)) ⟶ (∀ p x, K(p) ⟶ H(x) ⟶ O(p,x)) ⟶ ∀ p x, O(p,x)
~~~

**回译**　若学者之心皆有知，事物皆有理，且依补传的教学要求，心有知便当就有理的事物从已知处再穷究，则每位学者面对各项事物，都当这样用功。

**范围与前提**　将「大學始教，必使學者」的要求单列。这里说可从已有之知用功，尚未断定每位学者对每件事已有多少了解。

[Lean 4 · firstInstruction](../../corpus/chapters/SongMing.lean#L154-L157)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem firstInstruction {P X : Type} (K : P → Prop) (H : X → Prop) (O : P → X → Prop)
    (minds : ∀ p, K p) (things : ∀ x, H x)
    (teach : ∀ p x, K p → H x → O p x) : ∀ p x, O p x := by
  exact fun p x => teach p x (minds p) (things x)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-021

**理有未穷，知有不尽**

朱熹 · 《大學章句》 · [《四書章句集註》維基文庫點校本，大學章句 · 傳第五章 · 朱熹補傳](<https://zh.wikisource.org/w/index.php?oldid=14099991>)

> 惟於理有未窮，故其知有不盡也。

补传先说人心有知、物有理，继而说理有未穷，知便有不尽。《朱子语类》卷十五记元昭问格物，朱熹举一物凡十瓣，已知五瓣，尚有五瓣未知。就在这一物上，知还有未尽处。

**形式逻辑**　必要条件

R 理 · E 已穷 · K 知尽

~~~text
∀ (R : 𝒰) (E : R → Prop) (K : Prop), ((∃ r, ¬ E(r)) ⟶ ¬ K) ⟶ K ⟶ ∀ r, ¬ ¬ E(r)
~~~

**回译**　若尚有一理未穷，知便有未尽之处，那么从知已尽回看，每一理都可以排除尚未穷及的情形。

**范围与前提**　逆推到逐项的双重否定为止。所说的穷及是理会得通，所指还包括由已明之处推知的道理。

[Lean 4 · noGap](../../corpus/chapters/SongMing.lean#L160-L162)　无公理依赖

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

**用力之久，一旦豁然贯通**

朱熹 · 《大學章句》 · [《四書章句集註》維基文庫點校本，大學章句 · 傳第五章 · 朱熹補傳](<https://zh.wikisource.org/w/index.php?oldid=14099991>)

> 至於用力之久，而一旦豁然貫通焉。

朱熹先写因已知之理而益穷之，再说用力之久，一旦贯通。接下来就物说表里精粗无不到，就心说全体大用无不明。《朱子语类》卷十八僩记，纵有先前未曾一一知得的事，到了贯通处，临事也能辨明。

**形式逻辑**　补传的功夫次第

T 功夫进程中的时机 · L 即物穷理用力已久 · B 豁然贯通 · A 众物表里精粗无不到 · M 吾心全体大用无不明

~~~text
∀ (T : 𝒰) (L : Prop) (B A M : T → Prop), (L ⟶ ∃ t, B(t)) ⟶ (∀ t, B(t) ⟶ A(t)) ⟶
(∀ t, B(t) ⟶ M(t)) ⟶ L ⟶ ∃ t, B(t) ∧ A(t) ∧ M(t)
~~~

**回译**　若即物穷理用力日久便会豁然贯通，而贯通之时对物无不到，对心无不明，则久用其力，终有一日能贯通，物的表里精粗、心的全体大用同时明白。

**范围与前提**　用力已久会有贯通之时，依补传列作前提。时机未按日数或已经穷究的件数规定。

用于　[SMR-023 · 贯通之时的物格与知至](#smr-023)

[Lean 4 · insightAfterInquiry](../../corpus/chapters/SongMing.lean#L165-L171)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem insightAfterInquiry {T : Type} (L : Prop) (B A M : T → Prop)
    (longWork : L → ∃ t, B t)
    (reach : ∀ t, B t → A t) (clarity : ∀ t, B t → M t) :
    L → ∃ t, B t ∧ A t ∧ M t := by
  intro l
  obtain ⟨t, b⟩ := longWork l
  exact ⟨t, b, reach t b, clarity t b⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-023

**贯通之时的物格与知至**

朱熹 · 《大學章句》 · [《四書章句集註》維基文庫點校本，大學章句 · 傳第五章 · 朱熹補傳](<https://zh.wikisource.org/w/index.php?oldid=14099991>)

> 衆物之表裏精粗，無不到

「衆物之表裏精粗，無不到」后面紧连「吾心之全體大用，無不明矣」。朱熹以物格、知至两句收束补传。回看经文下的注，物格说物理之极处无不到，知至说吾心之所知无不尽。

**形式逻辑**　补传的结语

T 时机 · L 即物穷理用力已久 · B 豁然贯通 · A 众物表里精粗无不到 · M 吾心全体大用无不明 · G 物格 · Z 知至

~~~text
∀ (T : 𝒰) (L : Prop) (B A M G Z : T → Prop), (L ⟶ ∃ t, B(t)) ⟶ (∀ t, B(t) ⟶
A(t)) ⟶ (∀ t, B(t) ⟶ M(t)) ⟶ (∀ t, A(t) ⟶ G(t)) ⟶ (∀ t, M(t) ⟶ Z(t)) ⟶ L ⟶ ∃ t,
B(t) ∧ G(t) ∧ Z(t)
~~~

**回译**　承接上条，若所到遍及众物表里精粗即称物格，心的全体大用无不明即称知至，则用力已久，到了豁然贯通之时，便能兼说物格、知至。

**范围与前提**　就同一贯通时机，从物与心两面分别读两句结语。《朱子语类》卷十八夔孙记举四旁与中央为喻，四旁已经穷得，中央之所在也能由此见得。

调用　[SMR-022 · 用力之久，一旦豁然贯通](#smr-022)

[Lean 4 · inquiryAndKnowledge](../../corpus/chapters/SongMing.lean#L174-L180)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem inquiryAndKnowledge {T : Type} (L : Prop) (B A M G Z : T → Prop)
    (longWork : L → ∃ t, B t) (reach : ∀ t, B t → A t) (clarity : ∀ t, B t → M t)
    (objects : ∀ t, A t → G t) (knowing : ∀ t, M t → Z t) :
    L → ∃ t, B t ∧ G t ∧ Z t := by
  intro l
  obtain ⟨t, b, a, m⟩ := insightAfterInquiry L B A M longWork reach clarity l
  exact ⟨t, b, objects t a, knowing t m⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-025

**毋自欺与心之所发**

朱熹 · 《大學章句》 · [《四書章句集註》維基文庫點校本，大學章句 · 傳第六章 · 誠意注](<https://zh.wikisource.org/w/index.php?oldid=14099991>)

> 知為善以去惡，而心之所發有未實也。

传第六章用毋自欺说诚意。朱熹以知当为善去恶而心之所发尚有未实来解释自欺。好善须如好好色，恶恶须如恶恶臭。实与不实有旁人不及知、自己独知处，故须慎独。

**形式逻辑**　释义应用

I 所发的意念 · K 知当为善去恶 · E 此念实 · D 自欺

~~~text
∀ (I : 𝒰) (K D : Prop) (E : I → Prop), (K ∧ (∃ i, ¬ E(i)) ⟶ D) ⟶ K ⟶ ¬ D ⟶ ¬ (∃
i, ¬ E(i))
~~~

**回译**　若知当为善去恶而有一念未实就有自欺，那么在已知当为善去恶、又确能不自欺时，便可排除尚有一念未实。

**范围与前提**　「毋」是禁止之辞，实际做到不自欺另列为条件。这里的知指知道该为善去恶。推论只用到从知而未实到自欺这一向。

用于　[SMR-048 · 独知之处的实与不实](#smr-048)

[Lean 4 · noUnrealIntention](../../corpus/chapters/SongMing.lean#L193-L195)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem noUnrealIntention {I : Type} (K D : Prop) (E : I → Prop)
    (deception : K ∧ (∃ i, ¬ E i) → D) : K → ¬ D → ¬ (∃ i, ¬ E i) := by
  exact fun k honest witness => honest (deception ⟨k, witness⟩)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-048

**独知之处的实与不实**

朱熹 · 《大學章句》 · [《四書章句集註》維基文庫點校本，大學章句 · 傳第六章 · 慎獨注](<https://zh.wikisource.org/w/index.php?oldid=14099991>)

> 然其實與不實，蓋有他人所不及知而己獨知之者

朱熹把“独”限定在本人明白而旁人所不及知的地方。“有”保留了这种情形，不必把每一念都说成旁人无从知晓。将毋自欺落实到这里，才能检验外间是否知情对判断有何影响。

**形式逻辑**　范围限定

I 意念 · K 知当为善去恶 · D 自欺 · E 此念实 · S 本人知其实否 · O 旁人知其实否

~~~text
∀ (I : 𝒰) (K D : Prop) (E S O : I → Prop), (K ∧ (∃ i, ¬ E(i)) ⟶ D) ⟶ K ⟶ ¬ D ⟶
(∃ i, S(i) ∧ ¬ O(i)) ⟶ ∃ i, S(i) ∧ ¬ O(i) ∧ ¬ ¬ E(i)
~~~

**回译**　若知当为善去恶却有一念未实即属自欺，本人已有此知且不自欺，又确有自己独知的意念，则可找到这样一念，旁人虽不知其实否，仍可排除这一念未实。

**范围与前提**　独知由当事人知、旁人不知合成。排除未实沿用朱注对自欺的说明，不从知情者的多寡推出。

调用　[SMR-025 · 毋自欺与心之所发](#smr-025)

[Lean 4 · aloneWithAnIntention](../../corpus/chapters/SongMing.lean#L383-L387)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem aloneWithAnIntention {I : Type} (K D : Prop) (E S O : I → Prop)
    (deception : K ∧ (∃ i, ¬ E i) → D) (k : K) (honest : ¬ D)
    (privateCase : ∃ i, S i ∧ ¬ O i) : ∃ i, S i ∧ ¬ O i ∧ ¬ ¬ E i := by
  obtain ⟨i, known, unseen⟩ := privateCase
  exact ⟨i, known, unseen, fun n => noUnrealIntention K D E deception k honest ⟨i,n⟩⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-049

**掩恶之举透露的所知**

朱熹 · 《大學章句》 · [《四書章句集註》維基文庫點校本，大學章句 · 傳第六章 · 小人閒居句注](<https://zh.wikisource.org/w/index.php?oldid=14099991>)

> 此言小人陰為不善，而陽欲揜之，則是非不知善之當為與惡之當去也

小人见君子而掩其恶，朱熹正从此举读出他知道何者该做、何者该去。转回他原来所做的那件事，还能看出这个判断何以同自欺并存。

**形式逻辑**　释义应用

I 意念 · B 由此念暗中为恶 · C 欲掩此念所发的恶行 · E 此念落实了当为之善与当去之恶 · K 知当为善去恶 · D 自欺

~~~text
∀ (I : 𝒰) (B C E : I → Prop) (K D : Prop), (∀ i, B(i) ⟶ C(i) ⟶ K) ⟶ (∀ i, B(i) ⟶
¬ E(i)) ⟶ (K ∧ (∃ i, ¬ E(i)) ⟶ D) ⟶ (∃ i, B(i) ∧ C(i)) ⟶ K ∧ D
~~~

**回译**　若暗中为恶又欲掩之可见已知当为善去恶，暗中为恶表明这一念未实，知而有未实便属自欺，则只要有一念见于这种恶行和掩饰，便可同时认定此人知当为善去恶而自欺。

**范围与前提**　将“非不知”按朱注的肯定语气读取。原段“不能实用其力”接回首段“所发有未实”，这是两段合读的根据。

[Lean 4 · concealmentDisclosesKnowledge](../../corpus/chapters/SongMing.lean#L390-L395)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem concealmentDisclosesKnowledge {I : Type} (B C E : I → Prop) (K D : Prop)
    (shows : ∀ i, B i → C i → K) (failure : ∀ i, B i → ¬ E i)
    (deception : K ∧ (∃ i, ¬ E i) → D) (caseInPoint : ∃ i, B i ∧ C i) : K ∧ D := by
  obtain ⟨i, b, c⟩ := caseInPoint
  have known := shows i b c
  exact ⟨known, deception ⟨known, i, failure i b⟩⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-050

**朱注在有情与失正之间补入的察**

朱熹 · 《大學章句》 · [《四書章句集註》維基文庫點校本，大學章句 · 傳第七章 · 忿懥等四者注](<https://zh.wikisource.org/w/index.php?oldid=14099991>)

> 然一有之而不能察，則欲動情勝，而其用之所行，或不能不失其正矣。

忿懥、恐惧、好乐、忧患都是心之用。朱熹在四者出现以后加上“不能察”的条件，并用“或”说明情胜以后可能有的失正。若在判断风险时略去能否察的条件，就会把每次有情都算作有失正之虞。

**形式逻辑**　情境反例

两次用心 · F 有四者之一 · C 能察 · D 欲动情胜 · M 此次有失正之虞

~~~text
∃ F C D M : 𝔹 → Prop, (∀ i, F(i) ⟶ ¬ C(i) ⟶ D(i)) ∧ (∀ i, D(i) ⟶ M(i)) ∧
F(false) ∧ C(false) ∧ ¬ M(false) ∧ F(true) ∧ ¬ C(true) ∧ M(true) ∧ ¬ (∀ i, F(i)
⟶ M(i))
~~~

**回译**　有一种解释满足有情而不能察则情胜，情胜则有失正之虞。两次皆有情，一次能察且无此虞，另一次未察且有此虞，故单凭有情推不出必有此虞。

**范围与前提**　把“或”记作风险谓词，未指认实际失正。能察的一次取无此虞是反例的设置，不能推出每次能察都可免失。

[Lean 4 · emotionAndAttention](../../corpus/chapters/SongMing.lean#L398-L404)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem emotionAndAttention : ∃ F C D M : Bool → Prop,
    (∀ i, F i → ¬ C i → D i) ∧ (∀ i, D i → M i) ∧
    F false ∧ C false ∧ ¬ M false ∧ F true ∧ ¬ C true ∧ M true ∧ ¬ (∀ i, F i → M i) := by
  let C := fun i : Bool => i = false
  have nc : ¬ C true := fun h => Bool.false_ne_true h.symm
  exact ⟨fun _ => True, C, fun i => ¬ C i, fun i => ¬ C i, fun _ _ h => h,
    fun _ h => h, trivial, rfl, fun h => h rfl, trivial, nc, nc, fun h => h false trivial rfl⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-051

**偏于所亲怎样影响齐家**

朱熹 · 《大學章句》 · [《四書章句集註》維基文庫點校本，大學章句 · 傳第八章 · 親愛等五者注與章末](<https://zh.wikisource.org/w/index.php?oldid=14099991>)

> 常人之情惟其所向而不加審焉，則必陷於一偏而身不脩矣。

朱熹说五种情感各有当然之则，接着用溺爱者不能察见孩子的过失说明偏。把注中“身不脩”接到传末，才读出家之所以不齐。

**形式逻辑**　释注与传文合读

X 情感所向的人 · F 一味随情之所向 · J 加以审察 · B 在此人上有偏 · S 身修 · H 能齐家

~~~text
∀ (X : 𝒰) (F J B : X → Prop) (S H : Prop), (∀ x, F(x) ⟶ ¬ J(x) ⟶ B(x) ∧ ¬ S) ⟶
(¬ S ⟶ ¬ H) ⟶ (∃ x, F(x) ∧ ¬ J(x)) ⟶ (∃ x, F(x) ∧ B(x)) ∧ ¬ H
~~~

**回译**　若一味随情所向而不审就会在此人上有偏、身未修，身未修便不能齐家，则只要有一处随情而不审，就能指出所偏何人，也可断定尚不能齐家。

**范围与前提**　首项来自朱注，次项取传文“不可以齐其家”。H 表能力，原文的“鲜矣”没有被换成无一例外的判断。

[Lean 4 · partialityAtHome](../../corpus/chapters/SongMing.lean#L407-L412)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem partialityAtHome {X : Type} (F J B : X → Prop) (S H : Prop)
    (bias : ∀ x, F x → ¬ J x → B x ∧ ¬ S) (home : ¬ S → ¬ H)
    (unexamined : ∃ x, F x ∧ ¬ J x) : (∃ x, F x ∧ B x) ∧ ¬ H := by
  obtain ⟨x, f, nj⟩ := unexamined
  obtain ⟨b, ns⟩ := bias x f nj
  exact ⟨⟨x, f, b⟩, home ns⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-026

**徐爱所说知当孝弟而不能行**

王守仁 · 《傳習錄》上 · [《王文成全書》四庫本卷一，徐愛錄 · 徐愛舉孝弟之例](<https://zh.wikisource.org/w/index.php?oldid=818304>)

> 知得父當孝兄當弟者却不能孝不能弟

徐爱与宗贤、惟贤辩论未决，王守仁让他举例。他说知道对父当孝、对兄当弟却不能孝、不能弟的人尽有，据此说知行分明是两件。这里先按徐爱自己所用的知与能行来读。

**形式逻辑**　异议所据

P 人 · R 知父当孝 · S 知兄当弟 · F 能行孝 · B 能行弟

~~~text
∀ (P : 𝒰) (R S F B : P → Prop), (∃ p, R(p) ∧ S(p) ∧ ¬ F(p) ∧ ¬ B(p)) ⟶ ¬ (∀ p,
R(p) ⟶ F(p)) ∧ ¬ (∀ p, S(p) ⟶ B(p))
~~~

**回译**　若确有知父当孝、知兄当弟而不能行孝行弟的人，便不能说凡知父当孝者都能行孝，也不能说凡知兄当弟者都能行弟。

**范围与前提**　两项都用徐爱所举的同一情形。此处的「不能」说能否做到，以前有没有行过，须另看答语中的「已曾」。

[Lean 4 · xuAiOnFilialConduct](../../corpus/chapters/SongMing.lean#L198-L202)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem xuAiOnFilialConduct {P : Type} (R S F B : P → Prop)
    (exampleGiven : ∃ p, R p ∧ S p ∧ ¬ F p ∧ ¬ B p) :
    ¬ (∀ p, R p → F p) ∧ ¬ (∀ p, S p → B p) := by
  obtain ⟨p, r, s, nf, nb⟩ := exampleGiven
  exact ⟨fun f => nf (f p r), fun b => nb (b p s)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-027

**已曾行孝弟，方可称知孝弟**

王守仁 · 《傳習錄》上 · [《王文成全書》四庫本卷一，徐愛錄 · 答徐愛 · 稱人知孝](<https://zh.wikisource.org/w/index.php?oldid=818304>)

> 必是其人已曾行孝行弟方可稱他知孝知弟

王守仁答话中的「必是」和「方可」，把「其人已曾行孝行弟」列为条件。称某人知孝，要有此人已曾行孝的实事。称某人知弟，同样要有此人已曾行弟的实事。

**形式逻辑**　称知的条件

P 人 · K 可称知孝 · L 可称知弟 · F 已曾行孝 · B 已曾行弟

~~~text
∀ (P : 𝒰) (K L F B : P → Prop), (∀ p, K(p) ⟶ F(p)) ⟶ (∀ p, L(p) ⟶ B(p)) ⟶ ∀ p,
(¬ F(p) ⟶ ¬ K(p)) ∧ (¬ B(p) ⟶ ¬ L(p))
~~~

**回译**　若可称知孝须本人已行过孝，可称知弟须本人已行过弟，那么本人未曾行孝便不可称知孝，未曾行弟便不可称知弟。

**范围与前提**　「已曾」限于作此评断之时及此前。这里以行过为称知的必要条件。是否称得上行孝，还要看前面王守仁与郑朝朔所论奉养。

用于　[SMR-028 · 晓得说孝弟的话与称知孝弟](#smr-028)

[Lean 4 · priorPracticeRequired](../../corpus/chapters/SongMing.lean#L205-L209)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem priorPracticeRequired {P : Type} (K L F B : P → Prop)
    (filial : ∀ p, K p → F p) (brotherly : ∀ p, L p → B p) :
    ∀ p, (¬ F p → ¬ K p) ∧ (¬ B p → ¬ L p) := by
  intro p
  exact ⟨fun nf k => nf (filial p k), fun nb l => nb (brotherly p l)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-028

**晓得说孝弟的话与称知孝弟**

王守仁 · 《傳習錄》上 · [《王文成全書》四庫本卷一，徐愛錄 · 答徐愛 · 孝弟之言](<https://zh.wikisource.org/w/index.php?oldid=818304>)

> 不成只是曉得說些孝弟的話便可稱為知孝弟

王守仁说过已曾行孝弟，接着反问，难道只是晓得说些孝弟的话便可称知孝弟。只会说，所说的事却从未行过，便缺了上句的条件。

**形式逻辑**　答语的反问

P 人 · S 晓得说孝弟的话 · F 已曾行孝 · B 已曾行弟 · K 可称知孝 · L 可称知弟

~~~text
∀ (P : 𝒰) (S F B K L : P → Prop), (∀ p, K(p) ⟶ F(p)) ⟶ (∀ p, L(p) ⟶ B(p)) ⟶ ∀ p,
S(p) ∧ ¬ F(p) ∧ ¬ B(p) ⟶ ¬ K(p) ∧ ¬ L(p)
~~~

**回译**　依称知孝、知弟各须已经行过的条件，凡只会说孝弟的话，既未行过孝也未行过弟的，便既不可称知孝，也不可称知弟。

**范围与前提**　这里把「只是」读作只有言说、没有相应的践行。徐爱先前举的例子说知道对父兄当如何，此处王守仁说的是能谈孝弟。

调用　[SMR-027 · 已曾行孝弟，方可称知孝弟](#smr-027)

[Lean 4 · talkWithoutPractice](../../corpus/chapters/SongMing.lean#L212-L217)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem talkWithoutPractice {P : Type} (S F B K L : P → Prop)
    (filial : ∀ p, K p → F p) (brotherly : ∀ p, L p → B p) :
    ∀ p, S p ∧ ¬ F p ∧ ¬ B p → ¬ K p ∧ ¬ L p := by
  intro p onlyTalk
  have needed := priorPracticeRequired K L F B filial brotherly p
  exact ⟨needed.1 onlyTalk.2.1, needed.2 onlyTalk.2.2⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-029

**闻恶臭时已自恶了**

王守仁 · 《傳習錄》上 · [《王文成全書》四庫本卷一，徐愛錄 · 答徐愛 · 惡臭](<https://zh.wikisource.org/w/index.php?oldid=818304>)

> 只聞那惡臭時已自惡了

在称知孝弟之前，王守仁引《大学》如好好色、如恶恶臭，说见、闻属知，好、恶属行。「只聞那惡臭時已自惡了」下一句，正排除闻过之后再另立一个心去恶的读法。

**形式逻辑**　同一时刻

ℕ 所记时刻的序号 · H 闻到这股恶臭 · D 厌恶这股气味

~~~text
∀ (H D : ℕ → Prop), (∀ t, H(t) ⟶ D(t)) ⟶ ¬ (∃ t u, t < u ∧ H(t) ∧ ¬ D(t) ∧ D(u))
~~~

**回译**　若闻到这股恶臭时已经厌恶，就不会有先闻时尚未厌恶、后来才厌恶的情形。

**范围与前提**　两种反应固定在同一人、同一气味上。先后用序号标出，论证只须用闻时已恶这一点。

[Lean 4 · aversionOnSmelling](../../corpus/chapters/SongMing.lean#L220-L223)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem aversionOnSmelling (H D : Nat → Prop) (atOnce : ∀ t, H t → D t) :
    ¬ (∃ t u, t < u ∧ H t ∧ ¬ D t ∧ D u) := by
  rintro ⟨t, _, _, h, notYet, _⟩
  exact notYet (atOnce t h)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-030

**鼻塞而见臭物在前**

王守仁 · 《傳習錄》上 · [《王文成全書》四庫本卷一，徐愛錄 · 答徐愛 · 鼻塞](<https://zh.wikisource.org/w/index.php?oldid=818304>)

> 如鼻塞人雖見惡臭在前鼻中不曽聞得

王守仁把鼻塞之人所见和鼻中所闻分开。他虽看见臭物在前，鼻中未曾闻得，便也「不甚惡」，王守仁接着说「亦只是不曾知臭」。

**形式逻辑**　例中所见与所闻

N 鼻塞 · V 见臭物在前 · H 闻得该臭 · D 甚恶 · K 知臭

~~~text
∀ N V H D K : Prop, (N ⟶ ¬ H) ⟶ (V ⟶ ¬ H ⟶ ¬ D) ⟶ (¬ H ⟶ ¬ K) ⟶ N ⟶ V ⟶ V ∧ ¬ H
∧ ¬ D ∧ ¬ K
~~~

**回译**　依此例，鼻塞使人闻不到臭味。若见物而未闻便不甚厌恶，未闻便未尝知臭，则鼻塞者虽看得见这件东西，却未闻其臭，既不甚厌恶，也说不上知臭。

**范围与前提**　各项只说这一次见物、鼻塞的情形。这里 D 是甚恶，否认甚恶仍容有轻微的厌恶。

[Lean 4 · noseObstructed](../../corpus/chapters/SongMing.lean#L226-L231)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem noseObstructed (N V H D K : Prop)
    (blocked : N → ¬ H) (faint : V → ¬ H → ¬ D) (unknown : ¬ H → ¬ K) :
    N → V → V ∧ ¬ H ∧ ¬ D ∧ ¬ K := by
  intro n v
  have h := blocked n
  exact ⟨v, h, faint v h, unknown h⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-031

**自痛、自寒、自饥**

王守仁 · 《傳習錄》上 · [《王文成全書》四庫本卷一，徐愛錄 · 答徐愛 · 知痛](<https://zh.wikisource.org/w/index.php?oldid=818304>)

> 知痛必已自痛了方知痛

说到知痛，王守仁用「自痛」指出痛在本人身上。下文紧跟「知寒必已自寒了知饑必已自饑了」。连用三个自字，三处都说本人已经亲历。

**形式逻辑**　亲历的条件

P 人 · X 所感 · a 痛 · c 寒 · h 饥 · K(p,x) 此人知此感受 · E(p,x) 此人已经亲历此感受

~~~text
∀ (P X : 𝒰) (a c h : X) (K E : P → X → Prop), (∀ p, K(p,a) ⟶ E(p,a)) ⟶ (∀ p,
K(p,c) ⟶ E(p,c)) ⟶ (∀ p, K(p,h) ⟶ E(p,h)) ⟶ ∀ p x, x = a ∨ x = c ∨ x = h ⟶
K(p,x) ⟶ E(p,x)
~~~

**回译**　若知痛须自己痛过，知寒须自己寒过，知饥须自己饥过，那么对所举三种感受中的任一种，说某人知它，便须此人自己经历过它。

**范围与前提**　合说的范围限于这三个相邻的例子。知者与亲历者用同一主词，所知与所历也是同一种感受。

[Lean 4 · personallyFelt](../../corpus/chapters/SongMing.lean#L234-L242)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem personallyFelt {P X : Type} (a c h : X) (K E : P → X → Prop)
    (pain : ∀ p, K p a → E p a) (cold : ∀ p, K p c → E p c)
    (hunger : ∀ p, K p h → E p h) :
    ∀ p x, x = a ∨ x = c ∨ x = h → K p x → E p x := by
  intro p x kind
  rcases kind with rfl | rfl | rfl
  · exact pain p
  · exact cold p
  · exact hunger p
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-032

**从孺子、鸟兽、草木到瓦石**

王守仁 · 《大學問》 · [《王文成全書》四庫本卷二十六，錢德洪錄 · 首問 · 孺子至瓦石](<https://zh.wikisource.org/w/index.php?oldid=818329>)

> 見瓦石之毁壞而必有顧惜之心焉

〈大学问〉讲一体之仁，举孺子入井而怵惕恻隐、鸟兽哀鸣觳觫而不忍、草木摧折而悯恤、瓦石毁坏而顾惜。前三例后各有一个「猶」字，依次说到同类、知觉、生意。每换一例，所见与心中所发也随之换了说法。

**形式逻辑**　四种所感

X 所遇的情形 · a 孺子入井 · b 鸟兽哀鸣觳觫 · c 草木摧折 · d 瓦石毁坏 · V 见到此情形 · C 相应的恻隐、不忍、悯恤或顾惜

~~~text
∀ (X : 𝒰) (a b c d : X) (V C : X → Prop), (V(a) ⟶ C(a)) ⟶ (V(b) ⟶ C(b)) ⟶ (V(c)
⟶ C(c)) ⟶ (V(d) ⟶ C(d)) ⟶ ∀ x, x = a ∨ x = b ∨ x = c ∨ x = d ⟶ V(x) ⟶ C(x)
~~~

**回译**　若见孺子入井有恻隐，见鸟兽哀鸣觳觫有不忍，见草木摧折有悯恤，见瓦石毁坏有顾惜，则就所举的四种情形，遇到其中任何一种，心都有相应的感发。

**范围与前提**　依下文，取此心未动于欲、未蔽于私之时。四处 C 所指随所遇而异。合说的范围只及这四例。

[Lean 4 · responsesToFourEncounters](../../corpus/chapters/SongMing.lean#L245-L253)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem responsesToFourEncounters {X : Type} (a b c d : X) (V C : X → Prop)
    (child : V a → C a) (animal : V b → C b) (plant : V c → C c) (stone : V d → C d) :
    ∀ x, x = a ∨ x = b ∨ x = c ∨ x = d → V x → C x := by
  intro x kind
  rcases kind with rfl | rfl | rfl | rfl
  · exact child
  · exact animal
  · exact plant
  · exact stone
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-033

**一体之仁与明德**

王守仁 · 《大學問》 · [《王文成全書》四庫本卷二十六，錢德洪錄 · 首問 · 一體之仁](<https://zh.wikisource.org/w/index.php?oldid=818329>)

> 是其一體之仁也

列举四例之前，王守仁已将大人以天地万物为一体说成心之仁本来如此，小人之心也无不然。每例都在所感之后说仁与所遇之物为一体。到「是其一體之仁也」才总收四例，申明小人也有此仁，根于天命之性而自然灵昭不昧，故称明德。

**形式逻辑**　释义推论

P 人 · S 小人 · B 本有一体之仁 · R 此仁根于天命之性 · M 自然灵昭不昧 · D 此即明德

~~~text
∀ (P : 𝒰) (S B R M D : P → Prop), (∀ p, S(p) ⟶ B(p)) ⟶ (∀ p, B(p) ⟶ R(p) ∧ M(p))
⟶ (∀ p, R(p) ⟶ M(p) ⟶ D(p)) ⟶ ∀ p, S(p) ⟶ B(p) ∧ R(p) ∧ M(p) ∧ D(p)
~~~

**回译**　小人之心也有一体之仁。若此仁根于天命之性，自然灵昭不昧，正所以称为明德，那么小人心中本有的这份仁，也因同根于天命之性、同样灵昭不昧而称明德。

**范围与前提**　小人也有此仁，是答话开头就说明的根据。这里从本有处说。小人遇事何时还有此仁发见，下一句专作解释。

[Lean 4 · sharedHumaneness](../../corpus/chapters/SongMing.lean#L256-L263)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem sharedHumaneness {P : Type} (S B R M D : P → Prop)
    (evenHere : ∀ p, S p → B p) (rooted : ∀ p, B p → R p ∧ M p)
    (called : ∀ p, R p → M p → D p) :
    ∀ p, S p → B p ∧ R p ∧ M p ∧ D p := by
  intro p s
  have b := evenHere p s
  obtain ⟨r, m⟩ := rooted p b
  exact ⟨b, r, m, called p r m⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-034

**小人之心仍能显出此仁之时**

王守仁 · 《大學問》 · [《王文成全書》四庫本卷二十六，錢德洪錄 · 首問 · 小人之心](<https://zh.wikisource.org/w/index.php?oldid=818329>)

> 未動於欲而未蔽於私之時也

小人之心已有分隔隘陋处，王守仁说其中一体之仁犹能不昧，是未动于欲而未蔽于私的时候。再写利害相攻、忿怒相激，甚至骨肉相残。下文从去蔽说为大人之学，依的仍是此仁本有。

**形式逻辑**　发见的条件

P 人 · T 遇物之时 · S 小人 · B 本有一体之仁 · U 未动于欲 · V 未蔽于私 · C 在此时显出一体之仁

~~~text
∀ (P T : 𝒰) (S B : P → Prop) (U V C : P → T → Prop), (∀ p, S(p) ⟶ B(p)) ⟶ (∀ p
t, B(p) ⟶ U(p,t) ⟶ V(p,t) ⟶ C(p,t)) ⟶ ∀ p t, S(p) ⟶ U(p,t) ⟶ V(p,t) ⟶ B(p) ∧
C(p,t)
~~~

**回译**　若小人也本有一体之仁，此仁在未动于欲、未蔽于私时就能显现，那么小人遇物而未动于欲、未蔽于私时，既本有此仁，也能在此时显出这份仁心。

**范围与前提**　时机限于足以感发的遭遇。由未蔽说到发见，合读下文「茍無私欲之蔽則雖小人之心而其一體之仁猶大人也」。

[Lean 4 · careWithoutObstruction](../../corpus/chapters/SongMing.lean#L266-L271)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem careWithoutObstruction {P T : Type} (S B : P → Prop) (U V C : P → T → Prop)
    (ground : ∀ p, S p → B p) (display : ∀ p t, B p → U p t → V p t → C p t) :
    ∀ p t, S p → U p t → V p t → B p ∧ C p t := by
  intro p t s u v
  have b := ground p s
  exact ⟨b, display p t b u v⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-052

**从孝之明德回读亲及天下人之父**

王守仁 · 《大學問》 · [《王文成全書》四庫本卷二十六，錢德洪錄 · 親民問 · 親父與孝](<https://zh.wikisource.org/w/index.php?oldid=818329>)

> 實與之為一體而後孝之明徳始明矣

王守仁从亲自己的父亲写到亲及天下人的父亲。两次“而后”之间插入与之实为一体，把仁所及的具体对象保留到孝之明德显明的一刻。

**形式逻辑**　必要条件

X 人 · f 自己的父亲 · F 天下为父者 · C 实有以亲之 · U 吾仁实与诸父为一体 · H 孝之明德已明

~~~text
∀ (X : 𝒰) (f : X) (F C : X → Prop) (U H : Prop), F(f) ⟶ (U ⟶ ∀ x, F(x) ⟶ C(x)) ⟶
(H ⟶ U) ⟶ H ⟶ U ∧ C(f) ∧ ∀ x, F(x) ⟶ C(x)
~~~

**回译**　若吾父在天下为父者之中，吾仁与诸父实为一体须亲及每一位父亲，孝之明德显明又须实为一体，那么此德显明之时，吾仁实与诸父为一体，所亲既包括吾父，也及于一切为父者。

**范围与前提**　“天下”按所及范围读。两次“而后”取成就的必要条件，未为各次亲爱规定先后时刻，也没有要求亲疏程度相等。

[Lean 4 · filialConcernExtends](../../corpus/chapters/SongMing.lean#L415-L420)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem filialConcernExtends {X : Type} (f : X) (F C : X → Prop) (U H : Prop)
    (father : F f) (reach : U → ∀ x, F x → C x) (filial : H → U) (h : H) :
    U ∧ C f ∧ ∀ x, F x → C x := by
  have u := filial h
  have allFathers := reach u
  exact ⟨u, allFathers f father, allFathers⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-053

**心安以后所虑的每一件事**

王守仁 · 《大學問》 · [《王文成全書》四庫本卷二十六，錢德洪錄 · 知止問 · 由安至慮](<https://zh.wikisource.org/w/index.php?oldid=818329>)

> 能安則凡一念之發一事之感其為至善乎其非至善乎吾心之良知自有以詳審精察之而能慮矣

王守仁用“日用之间从容闲暇”解释安。至于虑，句子转向每一次意念发起和每一件外事来感。安所给出的从容，要到这一件事上才显出审察的作用。

**形式逻辑**　条件与量词

X 日用中所遇 · J 心不妄动而能静 · A 能安 · N 念发 · S 事感 · L 能详察是否至善 · C 能虑及此项

~~~text
∀ (X : 𝒰) (J A : Prop) (N S L C : X → Prop), (J ⟶ A) ⟶ (∀ x, A ⟶ N(x) ∨ S(x) ⟶
L(x)) ⟶ (∀ x, L(x) ⟶ C(x)) ⟶ J ⟶ A ∧ ∀ x, N(x) ∨ S(x) ⟶ L(x) ∧ C(x)
~~~

**回译**　若静则能安，安时凡念发或事感都能详察是否至善，能详察便能虑及这一项，则能静者能安，且每遇念发或事感皆能详察、能虑。

**范围与前提**　“凡”只管念发或事感之时。末句“至善于是乎可得”另有择与处的说明，此式保留到能虑为止。

[Lean 4 · attentionInDailyLife](../../corpus/chapters/SongMing.lean#L423-L431)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem attentionInDailyLife {X : Type} (J A : Prop) (N S L C : X → Prop)
    (settle : J → A) (notice : ∀ x, A → N x ∨ S x → L x)
    (consider : ∀ x, L x → C x) (still : J) :
    A ∧ ∀ x, N x ∨ S x → L x ∧ C x := by
  have peace := settle still
  refine ⟨peace, ?_⟩
  intro x event
  have observed := notice x peace event
  exact ⟨observed, consider x observed⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-054

**树干与树梢同属一木**

王守仁 · 《大學問》 · [《王文成全書》四庫本卷二十六，錢德洪錄 · 本末問 · 榦與梢](<https://zh.wikisource.org/w/index.php?oldid=818329>)

> 夫木之榦謂之本木之梢謂之末惟其一物也是以謂之本末

答者容许把明德说作本、亲民说作末。他取一棵树的干和梢作比。说干为本，在说它是哪一棵树的干。待说到梢，所指的树仍须是同一棵。

**形式逻辑**　关系的约束

X 方面 · Y 所属之事 · f 各方面所属的事 · B(x,z) 为该事之本 · M(y,z) 为该事之末 · a 明德 · b 亲民

~~~text
∀ (X Y : 𝒰) (f : X → Y) (B M : X → Y → Prop) (a b : X), (∀ x z, B(x,z) ⟶ f(x) =
z) ⟶ (∀ y z, M(y,z) ⟶ f(y) = z) ⟶ ((∃ z, B(a,z) ∧ M(b,z)) ⟶ f(a) = f(b)) ∧ (f(a)
≠ f(b) ⟶ ¬ (∃ z, B(a,z) ∧ M(b,z)))
~~~

**回译**　若本与末各有所属，明德与亲民一为本一为末，同属某事，便可认定它们各自所属的事相同。倘若分属两事，就找不到同一件事让它们如此构成本末。

**范围与前提**　把当前用法中各方面的归属固定为函数，是依树喻加入的解释。相等的是所属的事，未要求干和梢相同。能否配为本末保留为条件，照应答语“亦未为不可”。

[Lean 4 · oneTree](../../corpus/chapters/SongMing.lean#L434-L441)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem oneTree {X Y : Type} (f : X → Y) (B M : X → Y → Prop) (a b : X)
    (root : ∀ x z, B x z → f x = z) (tip : ∀ y z, M y z → f y = z) :
    ((∃ z, B a z ∧ M b z) → f a = f b) ∧
    (f a ≠ f b → ¬ (∃ z, B a z ∧ M b z)) := by
  have same : (∃ z, B a z ∧ M b z) → f a = f b := by
    rintro ⟨z, base, endPoint⟩
    exact (root a z base).trans (tip b z endPoint).symm
  exact ⟨same, fun apart pair => apart (same pair)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-035

**意所在之事谓之物**

王守仁 · 《大學問》 · [《王文成全書》四庫本卷二十六，錢德洪錄 · 格致誠正問 · 意與事](<https://zh.wikisource.org/w/index.php?oldid=818329>)

> 凡意之所發必有其事意所在之事謂之物

〈大学问〉从致良知必有实事讲到致知在格物。先说「物者事也」，再说意发必有其事，又把意所在的事称物。卷一徐爱所记以事亲作例，意在事亲，事亲便是一物。

**形式逻辑**　意与事的关系

I 所发的意念 · X 事 · R(i,x) 意在此事 · W(i,x) 此事就这一念称物

~~~text
∀ (I X : 𝒰) (R W : I → X → Prop), (∀ i, ∃ x, R(i,x)) ⟶ (∀ i x, R(i,x) ⟶ W(i,x))
⟶ ∀ i, ∃ x, R(i,x) ∧ W(i,x)
~~~

**回译**　若每一念所发都有其事，意所在的事就称为物，那么每一念都能指出它所向的事，这件事正是就此念所说的物。

**范围与前提**　一事在此念上称物，保留意与事的关系。这里的物是格物所就的事，格字的含义和工夫见下文。

用于　[SMR-055 · 意已诚时可以指明的那件事](#smr-055)

[Lean 4 · matterOfIntention](../../corpus/chapters/SongMing.lean#L274-L279)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem matterOfIntention {I X : Type} (R W : I → X → Prop)
    (directed : ∀ i, ∃ x, R i x) (called : ∀ i x, R i x → W i x) :
    ∀ i, ∃ x, R i x ∧ W i x := by
  intro i
  obtain ⟨x, r⟩ := directed i
  exact ⟨x, r, called i x r⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-036

**就其事为善去恶与物格意诚**

王守仁 · 《大學問》 · [《王文成全書》四庫本卷二十六，錢德洪錄 · 格致誠正問 · 實為與實去](<https://zh.wikisource.org/w/index.php?oldid=818329>)

> 是物有未格而好之之意猶為未誠也

王守仁以正释格。正其不正是去恶，归于正是为善。良知已知其善，虽有好善的真切愿望，若未在意所在的事上切实去做，便是物有未格、好善之意仍未诚。良知已知其恶，也须在事上切实去除此恶。

**形式逻辑**　并读两句

I 意念 · X 事 · R 意在此事 · G 知其善而诚欲好之 · B 知其恶而诚欲恶之 · A 在此事上实为其善 · D 在此事上实去其恶 · W 此物已格 · E 此意已诚

~~~text
∀ (I X : 𝒰) (R : I → X → Prop) (G B : I → Prop) (A D : I → X → Prop) (W : X →
Prop) (E : I → Prop), (∀ i x, R(i,x) ⟶ G(i) ⟶ ¬ A(i,x) ⟶ ¬ W(x) ∧ ¬ E(i)) ⟶ (∀ i
x, R(i,x) ⟶ B(i) ⟶ ¬ D(i,x) ⟶ ¬ W(x) ∧ ¬ E(i)) ⟶ ∀ i x, R(i,x) ⟶ (G(i) ∧ ¬
A(i,x)) ∨ (B(i) ∧ ¬ D(i,x)) ⟶ ¬ W(x) ∧ ¬ E(i)
~~~

**回译**　依这两句，就一念所及的每一事，若知其善、诚欲好之，却未在此实为，或知其恶、诚欲恶之，却未在此实去，则此物尚未格，此意也尚未诚。

**范围与前提**　为与去分记，所说的未格与未诚都回到这件事和这一念上。后文再从实为、实去无不尽说到物无不格、良知得致。

用于　[SMR-055 · 意已诚时可以指明的那件事](#smr-055)

[Lean 4 · goodUndoneOrEvilUnremoved](../../corpus/chapters/SongMing.lean#L282-L290)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem goodUndoneOrEvilUnremoved {I X : Type} (R : I → X → Prop) (G B : I → Prop)
    (A D : I → X → Prop) (W : X → Prop) (E : I → Prop)
    (undone : ∀ i x, R i x → G i → ¬ A i x → ¬ W x ∧ ¬ E i)
    (unremoved : ∀ i x, R i x → B i → ¬ D i x → ¬ W x ∧ ¬ E i) :
    ∀ i x, R i x → (G i ∧ ¬ A i x) ∨ (B i ∧ ¬ D i x) → ¬ W x ∧ ¬ E i := by
  intro i x r failure
  rcases failure with h | h
  · exact undone i x r h.1 h.2
  · exact unremoved i x r h.1 h.2
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-055

**意已诚时可以指明的那件事**

王守仁 · 《大學問》 · [《王文成全書》四庫本卷二十六，錢德洪錄 · 格致誠正問 · 物與實為實去](<https://zh.wikisource.org/w/index.php?oldid=818329>)

> 茍不即其意之所在之物而實有以去之則是物有未格而惡之之意猶為未誠也

以“意所在之事”释物，给每一念留下了可指认的事。用后面的实为、实去两句检查这同一件事，便能辨认哪种缺失会与意已诚相冲突。

**形式逻辑**　篇内合读

I 意念 · X 事 · R 意在此事 · O 此事就此念称物 · G 知善而诚欲好 · B 知恶而诚欲恶 · A 在此实为 · D 在此实去 · W 物已格 · E 意已诚

~~~text
∀ (I X : 𝒰) (R O : I → X → Prop) (G B : I → Prop) (A D : I → X → Prop) (W : X →
Prop) (E : I → Prop), (∀ i, ∃ x, R(i,x)) ⟶ (∀ i x, R(i,x) ⟶ O(i,x)) ⟶ (∀ i x,
R(i,x) ⟶ G(i) ⟶ ¬ A(i,x) ⟶ ¬ W(x) ∧ ¬ E(i)) ⟶ (∀ i x, R(i,x) ⟶ B(i) ⟶ ¬ D(i,x) ⟶
¬ W(x) ∧ ¬ E(i)) ⟶ ∀ i, E(i) ⟶ ∃ x, R(i,x) ∧ O(i,x) ∧ (G(i) ⟶ ¬ ¬ A(i,x)) ∧
(B(i) ⟶ ¬ ¬ D(i,x))
~~~

**回译**　若意发必有事，意所向者称物，且在该事上欲好善而未实为或欲恶恶而未实去都会使物未格、意未诚，则每一已诚的意都有相应的物。就此物说，好善时可排除未实为，恶恶时可排除未实去。

**范围与前提**　这里的好恶指良知已辨善恶而诚欲好恶。两种排除共用同一件事，结论没有另给一件做得好的事来抵销此事的缺失。

调用　[SMR-035 · 意所在之事谓之物](#smr-035) · [SMR-036 · 就其事为善去恶与物格意诚](#smr-036)

[Lean 4 · sincereInThisMatter](../../corpus/chapters/SongMing.lean#L444-L454)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem sincereInThisMatter {I X : Type} (R O : I → X → Prop) (G B : I → Prop)
    (A D : I → X → Prop) (W : X → Prop) (E : I → Prop)
    (directed : ∀ i, ∃ x, R i x) (called : ∀ i x, R i x → O i x)
    (undone : ∀ i x, R i x → G i → ¬ A i x → ¬ W x ∧ ¬ E i)
    (unremoved : ∀ i x, R i x → B i → ¬ D i x → ¬ W x ∧ ¬ E i) :
    ∀ i, E i → ∃ x, R i x ∧ O i x ∧ (G i → ¬ ¬ A i x) ∧ (B i → ¬ ¬ D i x) := by
  intro i e
  obtain ⟨x, r, o⟩ := matterOfIntention R O directed called i
  have fails := goodUndoneOrEvilUnremoved R G B A D W E undone unremoved i x r
  exact ⟨x, r, o, fun g na => (fails (.inl ⟨g, na⟩)).2 e,
    fun b nd => (fails (.inr ⟨b, nd⟩)).2 e⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## SMR-056

**从实为实去无不尽到意诚**

王守仁 · 《大學問》 · [《王文成全書》四庫本卷二十六，錢德洪錄 · 格致誠正問 · 無有乎不盡](<https://zh.wikisource.org/w/index.php?oldid=818329>)

> 然後物無不格而吾良知之所知者無有虧缺障蔽而得以極其至矣

说过一事未实，王守仁才转到“无有乎不尽”。这时物无不格和良知得致一同出现。下文写到快然无憾、自慊，才说意之所发无自欺而可称诚。

**形式逻辑**　工夫次序

X 良知所及的事 · G 当为之善 · B 当去之恶 · A 实为 · D 实去 · W 此物格 · Z 良知得致 · Q 自慊 · H 无自欺 · E 可称意诚

~~~text
∀ (X : 𝒰) (G B A D W : X → Prop) (Z Q H E : Prop), ((∀ x, G(x) ⟶ A(x)) ⟶ (∀ x,
B(x) ⟶ D(x)) ⟶ (∀ x, W(x)) ∧ Z) ⟶ (Z ⟶ Q) ⟶ (Q ⟶ H) ⟶ (H ⟶ E) ⟶ (∀ x, G(x) ⟶
A(x)) ⟶ (∀ x, B(x) ⟶ D(x)) ⟶ (∀ x, W(x)) ∧ Z ∧ Q ∧ H ∧ E
~~~

**回译**　若善皆实为、恶皆实去便能使物无不格且良知得致，良知得致则自慊，自慊便无自欺，无自欺便可称意诚，那么善恶两方面的工夫都尽到时，物格、知至、自慊、无自欺和意诚可一并得到。

**范围与前提**　论域只取良知所及当为或当去的事。三次“然后”都限在此处工夫无不尽的语境，依次读出修习者所能达到的成就。这一正面读法另据下文，不能由一事未实的反面后果倒推。

[Lean 4 · fulfilledInEveryMatter](../../corpus/chapters/SongMing.lean#L457-L465)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem fulfilledInEveryMatter {X : Type} (G B A D W : X → Prop) (Z Q H E : Prop)
    (fulfilled : (∀ x, G x → A x) → (∀ x, B x → D x) → (∀ x, W x) ∧ Z)
    (content : Z → Q) (honest : Q → H) (sincere : H → E)
    (good : ∀ x, G x → A x) (bad : ∀ x, B x → D x) :
    (∀ x, W x) ∧ Z ∧ Q ∧ H ∧ E := by
  obtain ⟨allDone, z⟩ := fulfilled good bad
  have q := content z
  have h := honest q
  exact ⟨allDone, z, q, h, sincere h⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)
