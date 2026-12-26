# 論語 · Analects

[中国哲学导读](../CHINESE.md) · [总索引](../INDEX.md) · [版本](../SOURCES.md) · [形式记号与检查](../../corpus/chapters/README.md) · [Lean 源码](../../corpus/chapters/Analects.lean)

从〈学而〉到〈尧曰〉，每篇两条。〈子路〉正名章分两条，合计三十九章。章次依链接所指的电子本。

## 目录

| 章篇 | 条目 |
| --- | --- |
| 學而第一 | [LYU-001 · “习之”所指的内容](#lyu-001) · [LYU-002 · 有子所说的“鲜”与“未之有”](#lyu-002) |
| 爲政第二 | [LYU-003 · 免于罔殆时学与思的关系](#lyu-003) · [LYU-004 · 认知与自认相合](#lyu-004) |
| 八佾第三 | [LYU-005 · 礼乐之用与仁](#lyu-005) · [LYU-006 · “吾不与祭”中的第一人称](#lyu-006) |
| 里仁第四 | [LYU-007 · 所欲之物及其取得方式](#lyu-007) · [LYU-008 · 所见不同，工夫都回到自己](#lyu-008) |
| 公冶長第五 | [LYU-009 · 孔子知道子路能做什么](#lyu-009) · [LYU-010 · 子贡的“欲”与孔子的“及”](#lyu-010) |
| 雍也第六 | [LYU-011 · 颜回身后，“未闻”及于谁](#lyu-011) · [LYU-012 · 推己及人时保留所欲的内容](#lyu-012) |
| 述而第七 | [LYU-013 · 举一隅之后的再次启示](#lyu-013) · [LYU-014 · 同行者的善与不善怎样成为师资](#lyu-014) |
| 泰伯第八 | [LYU-015 · 勇与直所须的礼](#lyu-015) · [LYU-016 · 曾子所说的任重与道远](#lyu-016) |
| 子罕第九 | [LYU-017 · 一篑未成与一篑已进](#lyu-017) · [LYU-018 · 岁寒前后可分辨的差别](#lyu-018) |
| 鄉黨第十 | [LYU-019 · “似不能言”的判断范围](#lyu-019) · [LYU-020 · 拜受与尝药](#lyu-020) |
| 先進第十一 | [LYU-021 · 季路两次发问所含的先后条件](#lyu-021) · [LYU-022 · “闻斯行诸”与答话所及的弟子](#lyu-022) |
| 顏淵第十二 | [LYU-023 · 颜渊问仁与四勿的逐项落实](#lyu-023) · [LYU-024 · 仲弓问仁中的禁令与遵行](#lyu-024) |
| 子路第十三 | [LYU-025 · 由名不正推到民无所措手足](#lyu-025) · [LYU-026 · 这条推演能为正名提供什么理由](#lyu-026) |
| 憲問第十四 | [LYU-027 · 报怨之“直”与“德”的两种读法](#lyu-027) · [LYU-028 · 晨门眼中的孔子](#lyu-028) |
| 衞靈公第十五 | [LYU-029 · 荐举与评言所用的理由](#lyu-029) · [LYU-030 · 子贡问“终身行之”与恕的反复实行](#lyu-030) |
| 季氏第十六 | [LYU-031 · 三友之益是否须兼备三项](#lyu-031) · [LYU-032 · 伯鱼过庭所闻的两次教诲](#lyu-032) |
| 陽貨第十七 | [LYU-033 · 相近与相远仍容许怎样的起点](#lyu-033) · [LYU-034 · 六言六蔽中“好学”的共同位置](#lyu-034) |
| 微子第十八 | [LYU-035 · 殷之三仁及其不同的遭际](#lyu-035) · [LYU-036 · 子路所说的仕与道之行](#lyu-036) |
| 子張第十九 | [LYU-037 · 子夏论日有所得与月有所守](#lyu-037) · [LYU-038 · 受信于民与进谏受信](#lyu-038) |
| 堯曰第二十 | [LYU-039 · 屏四恶中“不教而杀”这一项](#lyu-039) · [LYU-040 · 知礼、学礼与立身](#lyu-040) |

表中编号可跳至相应条目。下文各节可展开查看完整证明。

## LYU-001

**“习之”所指的内容**

《論語》 · [维基文库《論語》〈學而第一〉一之一（1.1，修订号 12807585）](<https://zh.wikisource.org/w/index.php?oldid=12807585#一之一>)

> 學而時習之，不亦說乎？

《学而》开头三问，依次说学而时习之的悦、朋友自远方来的乐、人不知而不愠的君子。第一问里，若把「之」读作回指所学，便须把这一回所学的和所习的对在一起。只知道两件事各有对象，还不知道所习的正是所学的。

**形式逻辑**　指代检验

X 所学内容 · L 此番所学 · P 所时习 · Y 可悦 · 𝔹 中的 l、p、y 作对应检验

~~~text
∀ (X : 𝒰) (L P : X ⟶ Prop) (Y : Prop), (∀ x, L(x) ⟶ P(x) ⟶ Y) ⟶ (((∃ x, L(x) ∧
P(x)) ⟶ Y) ∧ ∃ l p : 𝔹 ⟶ Prop, ∃ y : Prop, (∃ x, l(x)) ∧ (∃ x, p(x)) ∧ (∀ x,
l(x) ⟶ p(x) ⟶ y) ∧ ¬ y)
~~~

**回译**　若同一内容兼有学与习便可悦，那么有一项内容既学又习便可悦。若只说学有其对象、习有其对象，则可让二者各指一项，满足规则却推不出可悦。

**范围与前提**　将反问读为肯定其可悦。两项内容的模型只检验共指，悦的实际发生不在证明内。

[Lean 4 · theObjectOfPractice](../../corpus/chapters/Analects.lean#L6-L14)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem theObjectOfPractice (X : Type) (L P : X → Prop) (Y : Prop)
    (learning : ∀ x, L x → P x → Y) :
    ((∃ x, L x ∧ P x) → Y) ∧ ∃ l p : Bool → Prop, ∃ y : Prop, (∃ x, l x) ∧ (∃ x, p x) ∧ (∀ x, l x → p x → y) ∧ ¬ y := by
  constructor
  · rintro ⟨x,h,k⟩
    exact learning x h k
  refine ⟨fun x => x = false, fun x => x = true, False,
    ⟨false, rfl⟩, ⟨true, rfl⟩, ?_, id⟩
  exact fun _ h k => Bool.false_ne_true (h.symm.trans k)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-002

**有子所说的“鲜”与“未之有”**

《論語》 · [维基文库《論語》〈學而第一〉一之二（1.2，修订号 12807585）](<https://zh.wikisource.org/w/index.php?oldid=12807585#一之二>)

> 其爲人也孝弟，而好犯上者，鮮矣；不好犯上，而好作亂者，未之有也。

有子先说孝弟而好犯上者「鮮」，再说不好犯上而好作乱者「未之有」。后一句使孝弟而好作乱者也落在前一句说的少数之内。接下来才从「君子務本」说到孝弟，末句还带着「與」字。这里检验头两句的衔接。

**形式逻辑**　量词范围

P 所观察的人 · F 孝弟 · U 好犯上 · R 好作乱

~~~text
∀ (P : 𝒰) (F U R : P ⟶ Prop), (¬ ∃ p, ¬ U(p) ∧ R(p)) ⟶ (∀ p, F(p) ∧ R(p) ⟶ F(p)
∧ U(p))
~~~

**回译**　若所见无人既不好犯上又好作乱，则孝弟而好作乱者就全在孝弟而好犯上者之中。

**范围与前提**　“未之有”局限于观察域。“鲜”只用来解释集合的意义，未给它规定比例。由双重否定到肯定用经典逻辑。

[Lean 4 · rareSubclass](../../corpus/chapters/Analects.lean#L17-L21)　Classical.choice, Quot.sound, propext

<details>
<summary>查看完整证明</summary>

~~~lean
theorem rareSubclass (P : Type) (F U R : P → Prop)
    (unseen : ¬ ∃ p, ¬ U p ∧ R p) :
    ∀ p, F p ∧ R p → F p ∧ U p := by
  intro p h
  exact ⟨h.1, Classical.byContradiction fun n => unseen ⟨p, n, h.2⟩⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-003

**免于罔殆时学与思的关系**

《論語》 · [维基文库《論語》〈爲政第二〉二之十五（2.15，修订号 12969979）](<https://zh.wikisource.org/w/index.php?oldid=12969979#二之十五>)

> 學而不思則罔，思而不學則殆。

孔子把「學而不思」接到罔，把「思而不學」接到殆。两种后果各有自己的条件。这里试从后果回推，限定在既不罔又不殆的场合，看能否只取学或只取思。

**形式逻辑**　条件推论

L 学 · S 思 · W 罔 · D 殆

~~~text
∀ (L S W D : Prop), (L ∧ ¬ S ⟶ W) ⟶ (S ∧ ¬ L ⟶ D) ⟶ (¬ W ∧ ¬ D) ⟶ (L ↔ S)
~~~

**回译**　若学而不思则罔，思而不学则殆，且既不罔也不殆，则学当且仅当思。

**范围与前提**　四项指同一次求知。用经典反证，允许学与思都未发生，未断定兼有两者便一定免于罔殆。

[Lean 4 · studyAndReflection](../../corpus/chapters/Analects.lean#L24-L30)　Classical.choice, Quot.sound, propext

<details>
<summary>查看完整证明</summary>

~~~lean
theorem studyAndReflection (L S W D : Prop)
    (drift : L ∧ ¬ S → W)
    (risk : S ∧ ¬ L → D)
    (safe : ¬ W ∧ ¬ D) :
    L ↔ S := by
  exact ⟨fun h => Classical.byContradiction fun n => safe.1 (drift ⟨h,n⟩),
         fun h => Classical.byContradiction fun n => safe.2 (risk ⟨h,n⟩)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-004

**认知与自认相合**

《論語》 · [维基文库《論語》〈爲政第二〉二之十七（2.17，修订号 12969979）](<https://zh.wikisource.org/w/index.php?oldid=12969979#二之十七>)

> 知之爲知之，不知爲不知，是知也。

孔子喊由的名字，教他对所知和不知各当怎样。把两处「爲」读作本人怎样认取同一件事上的所知，再加上两种自认互斥，可以反过来从自认查所知。末句「是知也」所称许的，是前两句合在一起的做法。

**形式逻辑**　双向条件

X 所问之事 · K 知 · A 自认知道 · N 自认不知

~~~text
∀ (X : 𝒰) (K A N : X ⟶ Prop), (∀ x, K(x) ⟶ A(x)) ⟶ (∀ x, ¬ K(x) ⟶ N(x)) ⟶ (∀ x,
A(x) ⟶ ¬ N(x)) ⟶ (∀ x, (A(x) ↔ K(x)) ∧ (N(x) ↔ ¬ K(x)))
~~~

**回译**　若凡知道的事都自认知道，不知道的事都自认不知，且两种自认不能并存，则对每件事，自认知道当且仅当知道，自认不知当且仅当不知。

**范围与前提**　把两种自认相斥另列为解释前提。以经典逻辑消去双重否定。末句“是知也”是对这种态度的评价。

[Lean 4 · acknowledgingKnowledge](../../corpus/chapters/Analects.lean#L33-L40)　Classical.choice, Quot.sound, propext

<details>
<summary>查看完整证明</summary>

~~~lean
theorem acknowledgingKnowledge (X : Type) (K A N : X → Prop)
    (yes : ∀ x, K x → A x)
    (no : ∀ x, ¬ K x → N x)
    (exclusive : ∀ x, A x → ¬ N x) :
    ∀ x, (A x ↔ K x) ∧ (N x ↔ ¬ K x) := by
  intro x
  exact ⟨⟨fun a => Classical.byContradiction fun n => exclusive x a (no x n), yes x⟩,
         ⟨fun n k => exclusive x (yes x k) n, no x⟩⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-005

**礼乐之用与仁**

《論語》 · [维基文库《論語》〈八佾第三〉三之三（3.3，修订号 2200702）](<https://zh.wikisource.org/w/index.php?oldid=2200702#三之三>)

> 人而不仁，如禮何？人而不仁，如樂何？

孔子连问「人而不仁，如禮何？人而不仁，如樂何？」两次换掉的是礼、乐，保留的是不仁这项条件。若把反问读为不仁便无从善用，礼乐中有一种能得其用，就可由此回推。

**形式逻辑**　必要条件

R 有仁 · L 能得礼之用 · M 能得乐之用

~~~text
∀ (R L M : Prop), (¬ R ⟶ ¬ L) ⟶ (¬ R ⟶ ¬ M) ⟶ (L ∨ M) ⟶ (R)
~~~

**回译**　若不仁便不能善用礼，也不能善用乐，且至少一种确能善用，则有仁。

**范围与前提**　反问的断言力度取自本次解释。“得其用”有别于外在动作或声响。结论以经典反证取得。

[Lean 4 · useOfRitesAndMusic](../../corpus/chapters/Analects.lean#L43-L48)　Classical.choice, Quot.sound, propext

<details>
<summary>查看完整证明</summary>

~~~lean
theorem useOfRitesAndMusic (R L M : Prop)
    (rites : ¬ R → ¬ L)
    (music : ¬ R → ¬ M)
    (works : L ∨ M) :
    R := by
  exact Classical.byContradiction fun n => works.elim (rites n) (music n)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-006

**“吾不与祭”中的第一人称**

《論語》 · [维基文库《論語》〈八佾第三〉三之十二（3.12，修订号 2200702）](<https://zh.wikisource.org/w/index.php?oldid=2200702#三之十二>)

> 吾不與祭，如不祭。

章首记「祭如在，祭神如神在」。到「子曰」以下，孔子用「吾」来讲自己没有参加的祭礼。纵使祭礼照常举行，他仍可就自己这边说如同没祭。把两处「如」和末句的「如」连起来看，先要辨明各是谁在场。

**形式逻辑**　反模型

C 举行祭礼 · P 孔子亲自参与 · A 这次算作孔子本人的祭

~~~text
(∃ C P A : Prop, C ∧ ¬ P ∧ (¬ P ⟶ ¬ A) ∧ ¬ A)
~~~

**回译**　可以这样给三项判断赋值。祭礼举行，孔子没有参加，且按缺席便不算他亲祭这条规则，确实不算他亲祭。

**范围与前提**　设想代祭只为检验推论范围，章中没有记载发生过这次代祭。

[Lean 4 · absentFromSacrifice](../../corpus/chapters/Analects.lean#L51-L53)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem absentFromSacrifice :
    ∃ C P A : Prop, C ∧ ¬ P ∧ (¬ P → ¬ A) ∧ ¬ A := by
  exact ⟨True, False, False, trivial, id, fun _ => id, id⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-007

**所欲之物及其取得方式**

《論語》 · [维基文库《論語》〈里仁第四〉四之五（4.5，修订号 12969981）](<https://zh.wikisource.org/w/index.php?oldid=12969981#四之五>)

> 富與貴，是人之所欲也，不以其道得之，不處也。

孔子说人欲富贵，随即在「處」上附条件。富贵已经得到，仍要看是否「以其道得之」。下文从去仁便无以成名，说到君子在造次颠沛中也不违仁。这里取富贵一句，把欲、得和处依次分开。

**形式逻辑**　实践推论

X 富贵的具体机会 · W 所欲 · D 取得合道 · S 安处其间

~~~text
∀ (X : 𝒰) (W D S : X ⟶ Prop), (∀ x, ¬ D(x) ⟶ ¬ S(x)) ⟶ (∃ x, W(x) ∧ ¬ D(x)) ⟶ (¬
∀ x, W(x) ⟶ S(x))
~~~

**回译**　若凡取得不合道者均不处，又有一项所欲的富贵取得不合道，便不能说凡所欲的富贵都安处其中。

**范围与前提**　将“不处”读成遵行此准则者的取舍。另给一个确有所欲而取得不合道的机会，经济或政治实例并非原章所列。

[Lean 4 · wealthAndItsAcquisition](../../corpus/chapters/Analects.lean#L56-L61)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem wealthAndItsAcquisition (X : Type) (W D S : X → Prop)
    (decline : ∀ x, ¬ D x → ¬ S x)
    (caseOfDesire : ∃ x, W x ∧ ¬ D x) :
    ¬ ∀ x, W x → S x := by
  obtain ⟨x,w,n⟩ := caseOfDesire
  exact fun all => decline x n (all x w)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-008

**所见不同，工夫都回到自己**

《論語》 · [维基文库《論語》〈里仁第四〉四之十七（4.17，修订号 12969981）](<https://zh.wikisource.org/w/index.php?oldid=12969981#四之十七>)

> 見賢思齊焉，見不賢而內自省也。

「見賢思齊焉」的「齊」还有所向，见到不贤时却转回到「內自省」。两种工夫都由所见的人引起。下式固定见者，把所见的人逐一代入，另取这一次确实两种人都见到的情形。

**形式逻辑**　分情形推论

P 所见之人 · V 贤 · E 思与之齐 · I 因之内省

~~~text
∀ (P : 𝒰) (V E I : P ⟶ Prop), (∀ p, V(p) ⟶ E(p)) ⟶ (∀ p, ¬ V(p) ⟶ I(p)) ⟶ ((∃ p,
V(p)) ∧ ∃ q, ¬ V(q)) ⟶ (∃ p q, p ≠ q ∧ E(p) ∧ I(q))
~~~

**回译**　若见贤便思齐、见不贤便内省，且所见兼有二者，就有两个相异的人，一人使我思齐，另一人使我内省。

**范围与前提**　按遵行劝勉的情形建模。所见兼有两类另设为条件，未要求同一人引发两种工夫。

用于　[LYU-014 · 同行者的善与不善怎样成为师资](#lyu-014)

[Lean 4 · twoOccasions](../../corpus/chapters/Analects.lean#L64-L70)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem twoOccasions (P : Type) (V E I : P → Prop)
    (imitate : ∀ p, V p → E p)
    (examine : ∀ p, ¬ V p → I p)
    (both : (∃ p, V p) ∧ ∃ q, ¬ V q) :
    ∃ p q, p ≠ q ∧ E p ∧ I q := by
  obtain ⟨⟨p,h⟩,q,n⟩ := both
  exact ⟨p,q,fun eq => n (eq ▸ h),imitate p h,examine q n⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-009

**孔子知道子路能做什么**

《論語》 · [维基文库《論語》〈公冶長第五〉五之八（5.8，修订号 973596）](<https://zh.wikisource.org/w/index.php?oldid=973596#五之八>)

> 由也，千乘之國，可使治其賦也；不知其仁也。

孟武伯追问子路是否仁，孔子先答不知，再说千乘之国可使由治赋，接着又说「不知其仁也」。问到求、赤，能任的事改为做宰、与宾客言，答到仁时仍是同一句。下式只取由的一答，试着保留可任之事而让仁的判断悬着。

**形式逻辑**　认识范围检验

A 可任治赋 · K 已知其仁 · R 确实有仁

~~~text
∀ (R : Prop), (∃ A K : Prop, A ∧ ¬ K ∧ (K ⟶ R))
~~~

**回译**　对子路是否有仁的任一真值，都可同时保留可任治赋、未确知其仁，以及若确知则确有仁。

**范围与前提**　只加知识蕴涵其对象为真这一最低条件。模型检验这次答语所给的信息，不判定子路有仁与否。

[Lean 4 · capacityAndKnowledge](../../corpus/chapters/Analects.lean#L73-L75)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem capacityAndKnowledge (R : Prop) :
    ∃ A K : Prop, A ∧ ¬ K ∧ (K → R) := by
  exact ⟨True, False, trivial, id, False.elim⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-010

**子贡的“欲”与孔子的“及”**

《論語》 · [维基文库《論語》〈公冶長第五〉五之十二（5.12，修订号 973596）](<https://zh.wikisource.org/w/index.php?oldid=973596#五之十二>)

> 我不欲人之加諸我也，吾亦欲無加諸人。

子贡两次说「欲」。他说不愿受之于人，又说自己也愿无加于人。孔子答「賜也，非爾所及也！」这里先单读子贡的自述，将实际怎样对待别人留作可另查的一项。

**形式逻辑**　实践反模型

𝔹 两种待人方式 · U 不愿受 · W 愿不加人 · A 实已加人

~~~text
(∃ U W A : 𝔹 ⟶ Prop, (∀ x, U(x) ⟶ W(x)) ∧ ∃ x, U(x) ∧ A(x))
~~~

**回译**　存在一种安排，对所有不愿受的待遇都愿不加人，但至少有一项不愿受的待遇已加于人。

**范围与前提**　让一种不愿受的待遇实际施于人，检验意愿能推出什么。经文没有断言子贡犯过这一具体过失。

[Lean 4 · wishAndPerformance](../../corpus/chapters/Analects.lean#L78-L80)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem wishAndPerformance :
    ∃ U W A : Bool → Prop, (∀ x, U x → W x) ∧ ∃ x, U x ∧ A x := by
  exact ⟨fun x => x = true, fun x => x = true, fun x => x = true, fun _ h => h, true, rfl, rfl⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-011

**颜回身后，“未闻”及于谁**

《論語》 · [维基文库《論語》〈雍也第六〉六之二（6.2，修订号 11118098）](<https://zh.wikisource.org/w/index.php?oldid=11118098#六之二>)

> 有顏回者，好學；不遷怒，不貳過，不幸短命死矣！今也則亡，未聞好學者也。

哀公问弟子中谁好学。孔子举出颜回，接着说不迁怒、不贰过，再说到他早死。末句的「今也則亡」和「未聞好學者也」并列。要只凭后一句推到眼下一个也没有，得加上好学者都在孔子所闻之内的条件。

**形式逻辑**　量词与时间

P 弟子 · h 颜回 · L 好学 · N 今仍在 · H 孔子今闻其好学

~~~text
∀ (P : 𝒰) (h : P) (L N H : P ⟶ Prop), (L(h) ∧ ¬ N(h)) ⟶ (¬ ∃ x, N(x) ∧ H(x)) ⟶
((∃ x, L(x) ∧ ¬ N(x)) ∧ ((∀ x, N(x) ⟶ L(x) ⟶ H(x)) ⟶ ¬ ∃ x, N(x) ∧ L(x)))
~~~

**回译**　若颜回好学而今已亡，且孔子未听说尚在的弟子中有人好学，则确有已故的好学弟子。若再假定孔子必然听说每一位尚在的好学弟子，就能推出当下没有这样的弟子。

**范围与前提**　“今仍在”指当时在世。孔子能尽闻好学者的消息，是这一步重构另加的条件。

[Lean 4 · afterYanHui](../../corpus/chapters/Analects.lean#L83-L89)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem afterYanHui (P : Type) (h : P) (L N H : P → Prop)
    (hui : L h ∧ ¬ N h)
    (silence : ¬ ∃ x, N x ∧ H x) :
    (∃ x, L x ∧ ¬ N x) ∧ ((∀ x, N x → L x → H x) → ¬ ∃ x, N x ∧ L x) := by
  refine ⟨⟨h,hui⟩,?_⟩
  rintro reliable ⟨x,n,l⟩
  exact silence ⟨x,n,reliable x n l⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-012

**推己及人时保留所欲的内容**

《論語》 · [维基文库《論語》〈雍也第六〉六之二八（6.28，另分章作 6.30，修订号 11118098）](<https://zh.wikisource.org/w/index.php?oldid=11118098#六之二八>)

> 夫仁者，己欲立而立人，己欲達而達人。

子贡拿能博施济众来问仁，孔子先提到圣，说这事尧舜也犹有难处，随即说到更近的「己欲立」「己欲達」。两处都可以从自己所欲取譬，所欲为立，便说立人，所欲为达，便说达人。末句把这叫作仁之方。

**形式逻辑**　分项合取

R 行仁者 · 𝔹 中 false 为立，true 为达 · W 己欲 · H 助人

~~~text
∀ (R : Prop) (W H : 𝔹 ⟶ Prop), (((R ∧ W(false) ⟶ H(false)) ∧ (R ∧ W(true) ⟶
H(true))) ↔ (∀ a, R ⟶ W(a) ⟶ H(a)))
~~~

**回译**　仁者欲立就助人立、欲达就助人达，这两条合起来等价于对立和达中的每一项，仁者若欲之便助人于该项。

**范围与前提**　把“立人”“达人”读为帮助他人立、达。此处没有把所助者量化为天下每个人，亦未承诺帮助必然成功。

[Lean 4 · correspondingAims](../../corpus/chapters/Analects.lean#L92-L99)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem correspondingAims (R : Prop) (W H : Bool → Prop) :
    ((R ∧ W false → H false) ∧ (R ∧ W true → H true)) ↔ (∀ a, R → W a → H a) := by
  constructor
  · rintro ⟨stand,go⟩ a r w
    cases a
    · exact stand ⟨r,w⟩
    · exact go ⟨r,w⟩
  · exact fun h => ⟨fun p => h false p.1 p.2, fun p => h true p.1 p.2⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-013

**举一隅之后的再次启示**

《論語》 · [维基文库《論語》〈述而第七〉七之八（7.8，修订号 12969980）](<https://zh.wikisource.org/w/index.php?oldid=12969980#七之八>)

> 擧一隅，不以三隅反，則不復也。

前两句从学者的愤与悱说到教者的启与发。下面教者已经举了一隅，再看学者能不能「以三隅反」。经文只对没有这样回应的情形交代了教者的下一步。

**形式逻辑**　必要条件与逆向检验

E 举一隅 · T 能以三隅反 · R 教者再告 · t、r 分别为模型中的 T、R

~~~text
∀ (E T R : Prop), (E) ⟶ (E ⟶ ¬ T ⟶ ¬ R) ⟶ ((R ⟶ T) ∧ ∃ t r : Prop, (¬ t ⟶ ¬ r) ∧
t ∧ ¬ r)
~~~

**回译**　教者确已举一隅。若此时不能以三隅反便不再告，则再告意味着能以三隅反。另可构造一种情形，学者能以三隅反，教者未再告，仍合这条规则。

**范围与前提**　把“复”解作再次告知，固定在举隅之后的这次教学。用经典逻辑，另造反推成功却未再告的情形检验逆命题。

[Lean 4 · returningWithThree](../../corpus/chapters/Analects.lean#L102-L107)　Classical.choice, Quot.sound, propext

<details>
<summary>查看完整证明</summary>

~~~lean
theorem returningWithThree (E T R : Prop)
    (givenCorner : E)
    (limit : E → ¬ T → ¬ R) :
    (R → T) ∧ ∃ t r : Prop, (¬ t → ¬ r) ∧ t ∧ ¬ r := by
  exact ⟨fun h => Classical.byContradiction fun n => limit givenCorner n h,
         True,False,fun _ => id,trivial,id⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-014

**同行者的善与不善怎样成为师资**

《論語》 · [维基文库《論語》〈述而第七〉七之二一（7.21，另分章作 7.22，修订号 12969980）](<https://zh.wikisource.org/w/index.php?oldid=12969980#七之二一>)

> 三人行，必有我師焉。擇其善者而從之，其不善者而改之。

「三人行」接着说到「擇」。能从的是同行者的善，遇见不善，改在自己身上。下式以言行为单位，同一位同行者就可以在不同的事上给我这两种教益。

**形式逻辑**　跨章重构

P 同行中所观察的言行 · G 善 · F 从之 · C 反求而自改 · T 可为我师的材料

~~~text
∀ (P : 𝒰) (G F C T : P ⟶ Prop), (∀ x, G(x) ⟶ F(x)) ⟶ (∀ x, ¬ G(x) ⟶ C(x)) ⟶ (∀
x, F(x) ∨ C(x) ⟶ T(x)) ⟶ ((∃ x, G(x)) ∧ ∃ y, ¬ G(y)) ⟶ (∃ x y, x ≠ y ∧ T(x) ∧
T(y) ∧ F(x) ∧ C(y))
~~~

**回译**　若从善、见不善而改，所从所改皆能为师，且两种言行都有，便有两项相异的师资，一项可从，一项可改。

**范围与前提**　额外设定确有善与不善各一例，且从善或改过均可算得师。故证明限于两类兼见的同行经历。把自省落实为自改，依据是此章的“改之”。

调用　[LYU-008 · 所见不同，工夫都回到自己](#lyu-008)

[Lean 4 · learningFromCompanions](../../corpus/chapters/Analects.lean#L110-L117)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem learningFromCompanions (P : Type) (G F C T : P → Prop)
    (follow : ∀ x, G x → F x)
    (amend : ∀ x, ¬ G x → C x)
    (teacher : ∀ x, F x ∨ C x → T x)
    (both : (∃ x, G x) ∧ ∃ y, ¬ G y) :
    ∃ x y, x ≠ y ∧ T x ∧ T y ∧ F x ∧ C y := by
  obtain ⟨x,y,n,f,c⟩ := twoOccasions P G F C follow amend both
  exact ⟨x,y,n,teacher x (.inl f),teacher y (.inr c),f,c⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-015

**勇与直所须的礼**

《論語》 · [维基文库《論語》〈泰伯第八〉八之二（8.2，修订号 11118097）](<https://zh.wikisource.org/w/index.php?oldid=11118097#八之二>)

> 勇而無禮則亂，直而無禮則絞。

本章一连说了四次「而無禮」，前面两次说恭、慎，后面两次说勇、直。无礼时，各有劳、葸、乱、绞之失。这里取末两次，从有勇而不乱，或有直而不绞，回查礼的位置。

**形式逻辑**　共同条件

B 勇 · S 直 · L 有礼 · D 乱 · J 绞

~~~text
∀ (B S L D J : Prop), (B ∧ ¬ L ⟶ D) ⟶ (S ∧ ¬ L ⟶ J) ⟶ ((B ∧ ¬ D) ∨ (S ∧ ¬ J) ⟶
L)
~~~

**回译**　若勇而无礼则乱，直而无礼则绞，那么无论是勇而不乱，还是直而不绞，都可推出有礼。

**范围与前提**　把“则”按当下表现的严格条件处理。给出勇与无乱或直与无绞中的一组即可，结论不涉及单有礼能否防止一切偏失。

[Lean 4 · ritualConstraint](../../corpus/chapters/Analects.lean#L120-L127)　Classical.choice, Quot.sound, propext

<details>
<summary>查看完整证明</summary>

~~~lean
theorem ritualConstraint (B S L D J : Prop)
    (courage : B ∧ ¬ L → D)
    (candor : S ∧ ¬ L → J) :
    (B ∧ ¬ D) ∨ (S ∧ ¬ J) → L := by
  intro h
  apply Classical.byContradiction
  intro n
  exact h.elim (fun b => b.2 (courage ⟨b.1,n⟩)) (fun s => s.2 (candor ⟨s.1,n⟩))
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-016

**曾子所说的任重与道远**

《論語》 · [维基文库《論語》〈泰伯第八〉八之七（8.7，修订号 11118097）](<https://zh.wikisource.org/w/index.php?oldid=11118097#八之七>)

> 任重而道遠。仁以爲己任，不亦重乎；死而後已，不亦遠乎。

曾子先说「士不可以不弘毅」，举出任重、道远作理由。后两问回头把重与远逐一落实。重在以仁为己任，远在到死才停止。式子按理由所依的次序，从两问算回开头。

**形式逻辑**　理由重构

R 担仁 · E 至死方休 · H 任重 · F 道远 · M 须弘毅

~~~text
∀ (R E H F M : Prop), (R ⟶ H) ⟶ (E ⟶ F) ⟶ (H ∧ F ⟶ M) ⟶ (R ∧ E ⟶ H ∧ F ∧ M)
~~~

**回译**　若担仁使任重、至死方休使道远，并接受任重道远要求弘毅，则担仁且至死方休者任重、道远且须弘毅。

**范围与前提**　把两句反问读成肯定。由任重且道远推出须弘毅是本次补出的实践要求，M 表示要求而非士已具此德。

[Lean 4 · theScholarsBurden](../../corpus/chapters/Analects.lean#L130-L138)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem theScholarsBurden (R E H F M : Prop)
    (burden : R → H)
    (span : E → F)
    (demand : H ∧ F → M) :
    R ∧ E → H ∧ F ∧ M := by
  intro p
  have h := burden p.1
  have f := span p.2
  exact ⟨h,f,demand ⟨h,f⟩⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-017

**一篑未成与一篑已进**

《論語》 · [维基文库《論語》〈子罕第九〉九之十九（9.19，修订号 2018157）](<https://zh.wikisource.org/w/index.php?oldid=2018157#九之十九>)

> 譬如爲山，未成一簣，止，吾止也！譬如平地，雖覆一簣，進，吾往也！

孔子说为山，还差一篑，停下便说「吾止也」；说到平地，才倒下一篑，进便说「吾往也」。两处都有一篑，所指一是还欠的，一是刚倒下的。下式只问这一步有没有添土。

**形式逻辑**　数值模型

n 已积篑数 · d 下一步增加量 · P 是否前进

~~~text
∀ (P : ℕ ⟶ ℕ ⟶ Prop), (∀ n d, P(n,d) ↔ n < n + d) ⟶ ((∀ n, ¬ P(n,0)) ∧ P(0,1) ∧
¬ ∃ f : ℕ ⟶ Prop, ∀ n d, P(n,d) ↔ f(n))
~~~

**回译**　若前进恰指增加后的数量大于原量，则任一积量上不再加都没有前进，平地上初加一篑便前进，而且只看原量不足以判定这一步是否前进。

**范围与前提**　按「平地」在平地上起土的读法，取一篑为单位。式中任一已有积量都可停下，差最后一篑只是其中一例。两个「吾」标出的进止归属留在譬喻中。

[Lean 4 · basketAndProgress](../../corpus/chapters/Analects.lean#L141-L148)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem basketAndProgress (P : Nat → Nat → Prop)
    (step : ∀ n d, P n d ↔ n < n + d) :
    (∀ n, ¬ P n 0) ∧ P 0 1 ∧ ¬ ∃ f : Nat → Prop, ∀ n d, P n d ↔ f n := by
  have stop (n : Nat) : ¬ P n 0 := fun h => Nat.lt_irrefl n ((step n 0).mp h)
  have first := (step 0 1).mpr (Nat.zero_lt_succ 0)
  refine ⟨stop,first,?_⟩
  rintro ⟨f,h⟩
  exact stop 0 ((h 0 0).mpr ((h 0 1).mp first))
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-018

**岁寒前后可分辨的差别**

《論語》 · [维基文库《論語》〈子罕第九〉九之二八（9.28，修订号 2018157）](<https://zh.wikisource.org/w/index.php?oldid=2018157#九之二八>)

> 歲寒，然後知松柏之後凋也。

「然後知」把发现的时机系在岁寒上，「後凋」还要看相对于什么来说较迟。取松柏与别的树相较，原先同样青的树，到天寒时才显出凋落有先后。下式用两种可能的观察记录说明不同的时节能看出什么。

**形式逻辑**　两种情形

𝔹 两种可能情形 · O 寒前观察 · C 寒时观察 · L 松柏后凋 · f 由观察判别

~~~text
(∃ O C L : 𝔹 ⟶ 𝔹, (¬ ∃ f : 𝔹 ⟶ 𝔹, ∀ i, f(O(i)) = L(i)) ∧ (∃ f : 𝔹 ⟶ 𝔹, ∀ i,
f(C(i)) = L(i)))
~~~

**回译**　可安排寒前、寒时观察及后凋事实，使任何只看寒前观察的函数都无法处处判对，寒时观察却有相应的判别函数。

**范围与前提**　仅造两种可能情形。把寒时观察限定为松柏相对他木是否仍青，视其为后凋与否的充分标记。

[Lean 4 · winterDistinguishes](../../corpus/chapters/Analects.lean#L151-L155)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem winterDistinguishes :
    ∃ O C L : Bool → Bool, (¬ ∃ f : Bool → Bool, ∀ i, f (O i) = L i) ∧ (∃ f : Bool → Bool, ∀ i, f (C i) = L i) := by
  refine ⟨fun _ => true, id, id, ?_, id, fun _ => rfl⟩
  rintro ⟨f,h⟩
  exact Bool.false_ne_true ((h false).symm.trans (h true))
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-019

**“似不能言”的判断范围**

《論語》 · [维基文库《論語》〈鄉黨第十〉十之一（10.1，修订号 11118092）](<https://zh.wikisource.org/w/index.php?oldid=11118092#十之一>)

> 孔子於鄉黨，恂恂如也，似不能言者。其在宗廟朝廷，便便言，唯謹爾。

《乡党》先记孔子在乡里「似不能言者」。紧接着记他在宗庙朝廷「便便言」，还加上「唯謹爾」。式中用后一场合所记的言谈，检验从前一场合的「似」能推多远。

**形式逻辑**　叙事反例

X 场合 · h 乡党 · c 宗庙朝廷 · S 似不能言 · E 善于言说

~~~text
∀ (X : 𝒰) (h c : X) (S E : X ⟶ Prop), (S(h)) ⟶ (E(c)) ⟶ (¬ (∀ x, S(x) ⟶ ∀ y, ¬
E(y)))
~~~

**回译**　若在乡党似不能言，在宗庙朝廷能言，就能否定“只要某处似不能言便在一切场合都不能善言”。

**范围与前提**　以两种场合中的表现为已知条件。所排除的是由一次外观推出处处不能言，未规定乡党中的实际能力。

[Lean 4 · speechInContext](../../corpus/chapters/Analects.lean#L158-L162)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem speechInContext (X : Type) (h c : X) (S E : X → Prop)
    (village : S h)
    (court : E c) :
    ¬ (∀ x, S x → ∀ y, ¬ E y) := by
  exact fun rule => rule h village c court
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-020

**拜受与尝药**

《論語》 · [维基文库《論語》〈鄉黨第十〉十之十一（10.11，修订号 11118092）](<https://zh.wikisource.org/w/index.php?oldid=11118092#十之十一>)

> 康子饋藥，拜而受之，曰：「丘未達，不敢嘗。」

康子送药，先记孔子拜而受之，随即引他本人的话「丘未達，不敢嘗」。受下的正是他说还不敢尝的那份药。馈赠、拜受和尝药有所先后，所论的敢不敢尝限于作答之时。

**形式逻辑**　叙事反例

X 馈赠 · m 康子所馈之药 · A 拜受 · U 不敢尝 · T 敢尝

~~~text
∀ (X : 𝒰) (m : X) (A U T : X ⟶ Prop), (A(m)) ⟶ (U(m)) ⟶ (∀ x, U(x) ⟶ ¬ T(x)) ⟶
(¬ ∀ x, A(x) ⟶ T(x))
~~~

**回译**　若孔子拜受此药却不敢尝，且不敢尝与敢尝相斥，则并非凡拜受的馈赠都敢尝。

**范围与前提**　仅处理是否敢尝。“未达”是孔子给出的缘由，未推测药性，也未推测日后服用情况。

[Lean 4 · acceptingTheMedicine](../../corpus/chapters/Analects.lean#L165-L170)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem acceptingTheMedicine (X : Type) (m : X) (A U T : X → Prop)
    (received : A m)
    (reluctant : U m)
    (conflict : ∀ x, U x → ¬ T x) :
    ¬ ∀ x, A x → T x := by
  exact fun all => conflict m reluctant (all m received)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-021

**季路两次发问所含的先后条件**

《論語》 · [维基文库《論語》〈先進第十一〉十一之十一（11.11，另分章作 11.12，修订号 11118105）](<https://zh.wikisource.org/w/index.php?oldid=11118105#十一之十一>)

> 季路問事鬼神。子曰：「未能事人，焉能事鬼？」曰：「敢問死？」曰：「未知生，焉知死？」

季路先问事鬼神，继而问死。答第一问时孔子从事人说到事鬼，用的是「能」。第二问从生说到死，用的是「知」。这里把两个反问分别读成对行事能力和所知各有一项在先的要求。

**形式逻辑**　反问的条件读法

H 能事人 · G 能事鬼 · L 知生 · D 知死

~~~text
∀ (H G L D : Prop), (¬ H ⟶ ¬ G) ⟶ (¬ L ⟶ ¬ D) ⟶ ((G ⟶ H) ∧ (D ⟶ L))
~~~

**回译**　若尚不能事人即不能事鬼，未知生即不知死，则能事鬼者必能事人，知死者必知生。

**范围与前提**　将“焉能”“焉知”读成必要条件。若只读作暂缓回答，便没有这两条前提。用经典反证，未推出事人即能事鬼。

用于　[LYU-032 · 伯鱼过庭所闻的两次教诲](#lyu-032) · [LYU-040 · 知礼、学礼与立身](#lyu-040)

[Lean 4 · priorConditions](../../corpus/chapters/Analects.lean#L173-L178)　Classical.choice, Quot.sound, propext

<details>
<summary>查看完整证明</summary>

~~~lean
theorem priorConditions (H G L D : Prop)
    (service : ¬ H → ¬ G)
    (knowledge : ¬ L → ¬ D) :
    (G → H) ∧ (D → L) := by
  exact ⟨fun g => Classical.byContradiction fun n => service n g,
         fun d => Classical.byContradiction fun n => knowledge n d⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-022

**“闻斯行诸”与答话所及的弟子**

《論語》 · [维基文库《論語》〈先進第十一〉十一之二一（11.21，另分章作 11.22，修订号 11118105）](<https://zh.wikisource.org/w/index.php?oldid=11118105#十一之二一>)

> 求也退，故進之；由也兼人，故退之。

两次「聞斯行諸」连字面也相同。公西华先把子路、冉有所得的答话分别复述给孔子，继而说「赤也惑」。孔子这时先说求退，所以进之，再说由兼人，所以退之。给由的原话提到父兄在，效果由孔子末句的「退之」点明。

**形式逻辑**　个案推论

P 弟子 · q 冉求 · y 仲由 · R 退缩 · B 兼人 · A 得到促其即行的答复

~~~text
∀ (P : 𝒰) (q y : P) (R B A : P ⟶ Prop), (R(q)) ⟶ (B(y)) ⟶ (R(q) ⟶ A(q)) ⟶ (B(y)
⟶ ¬ A(y)) ⟶ (A(q) ∧ ¬ A(y) ∧ ¬ ∃ answer : Prop, (A(q) ↔ answer) ∧ (A(y) ↔
answer))
~~~

**回译**　若冉求退缩、仲由兼人，孔子因退缩而鼓励冉求即行，因兼人而未鼓励仲由即行，则孔子促求而未促由，两次答复在这一点上无法用同一个判断表示。

**范围与前提**　前提只用于这两次问答。把劝退记作未促其即行，未将它扩大为永久禁行。所检验的是只按问句给同一答复的办法。

[Lean 4 · disciplesAndAdvice](../../corpus/chapters/Analects.lean#L181-L191)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem disciplesAndAdvice (P : Type) (q y : P) (R B A : P → Prop)
    (qiu : R q)
    (you : B y)
    (urge : R q → A q)
    (restrain : B y → ¬ A y) :
    A q ∧ ¬ A y ∧ ¬ ∃ answer : Prop, (A q ↔ answer) ∧ (A y ↔ answer) := by
  have go := urge qiu
  have stay := restrain you
  refine ⟨go,stay,?_⟩
  rintro ⟨a,hq,hy⟩
  exact stay (hy.mpr (hq.mp go))
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-023

**颜渊问仁与四勿的逐项落实**

《論語》 · [维基文库《論語》〈顏淵第十二〉十二之一（12.1，修订号 12969984）](<https://zh.wikisource.org/w/index.php?oldid=12969984#十二之一>)

> 顏淵問「仁」。子曰：「克己復禮爲仁。一日克己復禮，天下歸仁焉，爲仁由己，而由人乎哉？」顏淵曰：「請問其目。」子曰：「非禮勿視，非禮勿聽，非禮勿言，非禮勿動。」

颜渊问仁，先得「克己復禮爲仁」的回答。待他说「請問其目」，才有非礼勿视、听、言、动四句。下式先逐项读「勿」，再考察在怎样的条件下，能从四项的实际遵行说回章首的仁。

**形式逻辑**　工夫条件

Fin 4 以 0 至 3 分别表示视听言动 · X 各项所涉对象或举动 · N 非礼 · F 应禁 · D 实行 · K 克己复礼 · R 为仁

~~~text
∀ (X : 𝒰) (N F D : Fin 4 ⟶ X ⟶ Prop) (K R : Prop), (∀ m x, N(m,x) ⟶ F(m,x)) ⟶ (∀
m x, F(m,x) ⟶ ¬ D(m,x)) ⟶ ((∀ m x, D(m,x) ⟶ ¬ N(m,x)) ⟶ K) ⟶ (K ⟶ R) ⟶ ((∀ m x,
D(m,x) ⟶ ¬ N(m,x)) ∧ R)
~~~

**回译**　若视听言动中非礼的事一律禁做，凡禁做的都不做，又约定这四项所做的都没有非礼便算克己复礼，而克己复礼即可为仁，则四项所做的都没有非礼，且可称为仁。

**范围与前提**　“克己复礼为仁”取充分条件。由四项全遵到克己复礼是本读法补入的充分性假设。若只把四勿看作例示，就须撤去该假设。

[Lean 4 · fourInjunctions](../../corpus/chapters/Analects.lean#L194-L202)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem fourInjunctions (X : Type) (N F D : Fin 4 → X → Prop) (K R : Prop)
    (ban : ∀ m x, N m x → F m x)
    (observe : ∀ m x, F m x → ¬ D m x)
    (suffice : (∀ m x, D m x → ¬ N m x) → K)
    (humanity : K → R) :
    (∀ m x, D m x → ¬ N m x) ∧ R := by
  have conform : ∀ m x, D m x → ¬ N m x :=
    fun m x d n => observe m x (ban m x n) d
  exact ⟨conform,humanity (suffice conform)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-024

**仲弓问仁中的禁令与遵行**

《論語》 · [维基文库《論語》〈顏淵第十二〉十二之二（12.2，修订号 12969984）](<https://zh.wikisource.org/w/index.php?oldid=12969984#十二之二>)

> 己所不欲，勿施於人。

仲弓所得答语先说出门如见大宾、使民如承大祭，接着说「己所不欲，勿施於人」，再说在邦、在家无怨。这里取中间一句。揣度所不愿承受的待遇，从己身说起。及至施与，行事的仍是这个己，承受的已换作他人。

**形式逻辑**　规范与行为

P 人 · X 待遇 · a 行动者 · U 己不欲受 · F 不应施予 · D 实施

~~~text
∀ (P X : 𝒰) (a : P) (U : P ⟶ X ⟶ Prop) (F D : P ⟶ P ⟶ X ⟶ Prop), (∀ b x, b ≠ a ⟶
U(a,x) ⟶ F(a,b,x)) ⟶ (∀ b x, F(a,b,x) ⟶ ¬ D(a,b,x)) ⟶ (¬ ∃ b x, b ≠ a ∧ U(a,x) ∧
D(a,b,x))
~~~

**回译**　若凡自己不愿受的待遇都不应加给他人，且自己遵行禁令，则不存在自己把不愿承受的待遇施于别人的情形。

**范围与前提**　用独立谓词写禁令，另立遵行前提。只论向他人施予。U 表示明确不愿承受，未把无偏好归入 U。

用于　[LYU-030 · 子贡问“终身行之”与恕的反复实行](#lyu-030)

[Lean 4 · refrainFromImposition](../../corpus/chapters/Analects.lean#L205-L210)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem refrainFromImposition (P X : Type) (a : P) (U : P → X → Prop) (F D : P → P → X → Prop)
    (precept : ∀ b x, b ≠ a → U a x → F a b x)
    (observe : ∀ b x, F a b x → ¬ D a b x) :
    ¬ ∃ b x, b ≠ a ∧ U a x ∧ D a b x := by
  rintro ⟨b,x,other,unwanted,did⟩
  exact observe b x (precept b x other unwanted) did
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-025

**由名不正推到民无所措手足**

《論語》 · [维基文库《論語》〈子路第十三〉十三之三（13.3，修订号 11118102）](<https://zh.wikisource.org/w/index.php?oldid=11118102#十三之三>)

> 名不正，則言不順；言不順，則事不成；事不成，則禮樂不興；禮樂不興，則刑罰不中；刑罰不中，則民無所措手足。

子路问到卫君待孔子为政，该先做什么。孔子说正名，子路嫌迂，孔子才把名、言、事、礼乐、刑罚连到民无所措手足。每说完一项，下一句又拿这项作开头。这里保留五步各自的条件和各自的结果。

**形式逻辑**　逐步推演

N 名正 · W 言顺 · A 事成 · L 礼乐兴 · P 刑罚中 · D 民无所措手足

~~~text
∀ (N W A L P D : Prop), (¬ N ⟶ ¬ W) ⟶ (¬ W ⟶ ¬ A) ⟶ (¬ A ⟶ ¬ L) ⟶ (¬ L ⟶ ¬ P) ⟶
(¬ P ⟶ D) ⟶ (¬ N ⟶ ¬ W ∧ ¬ A ∧ ¬ L ∧ ¬ P ∧ D)
~~~

**回译**　若名不正致言不顺、言不顺致事不成、事不成致礼乐不兴、礼乐不兴致刑罚不中、刑罚不中致民失措，则名不正时这五项后果一并出现。

**范围与前提**　以同一政治情境为域，把“则”按严格条件读取。D 直接记末句的困境。五步在章内均由孔子提出，成立与否须逐步另论。

用于　[LYU-026 · 这条推演能为正名提供什么理由](#lyu-026)

[Lean 4 · namesToConduct](../../corpus/chapters/Analects.lean#L213-L225)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem namesToConduct (N W A L P D : Prop)
    (speech : ¬ N → ¬ W)
    (affairs : ¬ W → ¬ A)
    (rites : ¬ A → ¬ L)
    (penalties : ¬ L → ¬ P)
    (people : ¬ P → D) :
    ¬ N → ¬ W ∧ ¬ A ∧ ¬ L ∧ ¬ P ∧ D := by
  intro n
  have w := speech n
  have a := affairs w
  have l := rites a
  have p := penalties l
  exact ⟨w,a,l,p,people p⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-026

**这条推演能为正名提供什么理由**

《論語》 · [维基文库《論語》〈子路第十三〉十三之三（13.3，修订号 11118102）](<https://zh.wikisource.org/w/index.php?oldid=11118102#十三之三>)

> 刑罰不中，則民無所措手足。

说到民无所措手足以后，孔子回到君子所名「必可言」、所言「必可行」。前面的五句若都读成严格条件，可以从民没有失措回推出名正。要看名正本身能保证到哪里，下式再检验名正而民失措能否仍符合那五句。

**形式逻辑**　前提复用与反模型

N 名正 · W 言顺 · A 事成 · L 礼乐兴 · P 刑罚中 · D 民无所措手足 · 小写字母为反例中同义的量

~~~text
∀ (N W A L P D : Prop), (¬ N ⟶ ¬ W) ⟶ (¬ W ⟶ ¬ A) ⟶ (¬ A ⟶ ¬ L) ⟶ (¬ L ⟶ ¬ P) ⟶
(¬ P ⟶ D) ⟶ ((¬ D ⟶ N) ∧ ∃ n w a l p d : Prop, (¬ n ⟶ ¬ w) ∧ (¬ w ⟶ ¬ a) ∧ (¬ a
⟶ ¬ l) ∧ (¬ l ⟶ ¬ p) ∧ (¬ p ⟶ d) ∧ n ∧ d)
~~~

**回译**　在五步前提下，民未失措要求名正。同时另有满足五步条件的情形，名正而民仍失措。

**范围与前提**　依前一条的五个严格条件作经典反证。反例让名正而言不顺，不把“言顺”与“可言”、“事成”与“可行”直接等同。

调用　[LYU-025 · 由名不正推到民无所措手足](#lyu-025)

[Lean 4 · limitsOfRectification](../../corpus/chapters/Analects.lean#L228-L242)　Classical.choice, Quot.sound, propext

<details>
<summary>查看完整证明</summary>

~~~lean
theorem limitsOfRectification (N W A L P D : Prop)
    (speech : ¬ N → ¬ W)
    (affairs : ¬ W → ¬ A)
    (rites : ¬ A → ¬ L)
    (penalties : ¬ L → ¬ P)
    (people : ¬ P → D) :
    (¬ D → N) ∧ ∃ n w a l p d : Prop, (¬ n → ¬ w) ∧ (¬ w → ¬ a) ∧ (¬ a → ¬ l) ∧ (¬ l → ¬ p) ∧ (¬ p → d) ∧ n ∧ d := by
  constructor
  · intro noLoss
    apply Classical.byContradiction
    intro badName
    have result := namesToConduct N W A L P D speech affairs rites penalties people badName
    exact noLoss result.2.2.2.2
  · exact ⟨True,False,False,False,False,True,fun _ => id,id,id,id,
           fun _ => trivial,trivial,trivial⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-027

**报怨之“直”与“德”的两种读法**

《論語》 · [维基文库《論語》〈憲問第十四〉十四之三六（14.36，修订号 12969978）](<https://zh.wikisource.org/w/index.php?oldid=12969978#十四之三六>)

> 何以報德？以德報怨，以德報德。

问者说「以德報怨」，孔子反问「何以報德？」所据网页在答语中仍排「以德報怨」，旁标一作「直」。据该页注一，吴昊亨借楚简中「直」字可记德一词的用例主张读德。此处据网页转述，未核所引论文。另核阮元校刻本《论语注疏》卷十四及朱熹《论语集注》卷七的电子录文，答语皆作「以直報怨，以德報德」。两处分别代入，先看哪一项变了。

**形式逻辑**　异文检验

X 回应准则 · d 德 · z 直 · false 遭怨 · true 受德 · f 取德读 · g 取直读

~~~text
∀ (X : 𝒰) (d z : X) (f : 𝔹 ⟶ X) (g : 𝔹 ⟶ X), (d ≠ z) ⟶ (f(false) = d ∧ f(true) =
d) ⟶ (g(false) = z ∧ g(true) = d) ⟶ (f(false) = f(true) ∧ g(false) ≠ g(true) ∧
f(false) ≠ g(false) ∧ f(true) = g(true))
~~~

**回译**　若德与直是不同准则，德读给两种处境都配德，直读给遭怨配直、受德配德，那么两种读法给受德配同一准则，只在报怨一项有别。德读对两种处境所配相同，直读所配有别。

**范围与前提**　以每种处境对应一个回应准则建模。准则有别单列为前提，不表示具体行为绝无重叠。此检验不裁定哪一种校读为是。

[Lean 4 · variantResponses](../../corpus/chapters/Analects.lean#L245-L252)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem variantResponses (X : Type) (d z : X) (f : Bool → X) (g : Bool → X)
    (distinct : d ≠ z)
    (main : f false = d ∧ f true = d)
    (other : g false = z ∧ g true = d) :
    f false = f true ∧ g false ≠ g true ∧ f false ≠ g false ∧ f true = g true := by
  refine ⟨main.1.trans main.2.symm, ?_, ?_, main.2.trans other.2.symm⟩
  · exact fun eq => distinct (other.2.symm.trans (eq.symm.trans other.1))
  · exact fun eq => distinct (main.1.symm.trans (eq.trans other.1))
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-028

**晨门眼中的孔子**

《論語》 · [维基文库《論語》〈憲問第十四〉十四之四一（14.41，修订号 12969978）](<https://zh.wikisource.org/w/index.php?oldid=12969978#十四之四一>)

> 是知其不可而爲之者與？

子路在石门过夜。晨门问从哪里来，子路报「自孔氏」，接着才有「是知其不可而爲之者與？」式中暂依晨门这句问话来理解孔子，把知其不可与仍然去做落在同一人身上。

**形式逻辑**　条件反例

P 人 · k 孔子 · K 知所求不可成 · A 仍为之

~~~text
∀ (P : 𝒰) (k : P) (K A : P ⟶ Prop), (K(k) ∧ A(k)) ⟶ (¬ ∀ p, K(p) ⟶ ¬ A(p))
~~~

**回译**　若孔子正如晨门所描述，知道目标不能实现而仍去做，则不能说凡知其不可者皆不为。

**范围与前提**　这项判断属于晨门。将“不可”读作所求不能实现，未将反问直接认定为孔子的自述。

用于　[LYU-036 · 子路所说的仕与道之行](#lyu-036)

[Lean 4 · gatekeepersDescription](../../corpus/chapters/Analects.lean#L255-L258)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem gatekeepersDescription (P : Type) (k : P) (K A : P → Prop)
    (portrait : K k ∧ A k) :
    ¬ ∀ p, K p → ¬ A p := by
  exact fun rule => rule k portrait.1 portrait.2
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-029

**荐举与评言所用的理由**

《論語》 · [维基文库《論語》〈衞靈公第十五〉十五之二二（15.22，修订号 12969985）](<https://zh.wikisource.org/w/index.php?oldid=12969985#十五之二二>)

> 君子不以言擧人，不以人廢言。

「不以言擧人」中，举的是人，用作根据的是言。到「不以人廢言」，人和言在句中所居的位置换了。把两处「以」读成单凭，就可以分别查一回荐举或废言依据何在。

**形式逻辑**　理由范围

𝔹 两种情形 · E 荐举其人 · B 废弃其言 · S 荐举仅凭言 · P 废言仅凭人

~~~text
(∃ E B S P : 𝔹 ⟶ Prop, (∀ x, E(x) ⟶ ¬ S(x)) ∧ (∀ x, B(x) ⟶ ¬ P(x)) ∧ E(false) ∧
B(true))
~~~

**回译**　可有两种情形都符合有荐举就非仅凭言、有废言就非仅凭人。一种确有荐举，另一种确有废言。

**范围与前提**　把“以”解作单凭。模型只检查两条限制的后果，不主张只要另有理由，行动就必然正当。

[Lean 4 · reasonsForJudgment](../../corpus/chapters/Analects.lean#L261-L265)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem reasonsForJudgment :
    ∃ E B S P : Bool → Prop, (∀ x, E x → ¬ S x) ∧ (∀ x, B x → ¬ P x) ∧ E false ∧ B true := by
  exact ⟨fun x => x = false,fun x => x = true,fun x => x = true,fun x => x = false,
         fun _ a b => Bool.false_ne_true (a.symm.trans b),
         fun _ a b => Bool.false_ne_true (b.symm.trans a),rfl,rfl⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-030

**子贡问“终身行之”与恕的反复实行**

《論語》 · [维基文库《論語》〈衞靈公第十五〉十五之二三（15.23，另分章作 15.24，修订号 12969985）](<https://zh.wikisource.org/w/index.php?oldid=12969985#十五之二三>)

> 其恕乎！己所不欲，勿施於人。

子贡问「有一言而可以終身行之者乎？」孔子答「其恕乎！」接着说出答仲弓时也说过的「己所不欲，勿施於人」。这里沿「終身」把每次行事分开，依各次所不欲查各次所施。

**形式逻辑**　跨章复用

P 人 · X 待遇 · T 一生中涉及他人的各次行动 · a 行动者 · U 不愿受 · F 应禁 · D 实施

~~~text
∀ (P X T : 𝒰) (a : P) (U : T ⟶ P ⟶ X ⟶ Prop) (F D : T ⟶ P ⟶ P ⟶ X ⟶ Prop), (∀ t
b x, b ≠ a ⟶ U(t,a,x) ⟶ F(t,a,b,x)) ⟶ (∀ t b x, F(t,a,b,x) ⟶ ¬ D(t,a,b,x)) ⟶ (¬
∃ t b x, b ≠ a ∧ U(t,a,x) ∧ D(t,a,b,x))
~~~

**回译**　若各次都禁止自己把该次不愿受的待遇施于他人，且每次都遵守，就不存在某次将自己当时不愿受的待遇施于他人的事。

**范围与前提**　T 仅作各次行动的指标。每次遵行都须另给，证明未预断子贡一生做得到。

调用　[LYU-024 · 仲弓问仁中的禁令与遵行](#lyu-024)

[Lean 4 · throughoutLife](../../corpus/chapters/Analects.lean#L268-L273)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem throughoutLife (P X T : Type) (a : P) (U : T → P → X → Prop) (F D : T → P → P → X → Prop)
    (precept : ∀ t b x, b ≠ a → U t a x → F t a b x)
    (observe : ∀ t b x, F t a b x → ¬ D t a b x) :
    ¬ ∃ t b x, b ≠ a ∧ U t a x ∧ D t a b x := by
  rintro ⟨t,violation⟩
  exact refrainFromImposition P X a (U t) (F t) (D t) (precept t) (observe t) violation
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-031

**三友之益是否须兼备三项**

《論語》 · [维基文库《論語》〈季氏第十六〉十六之四（16.4，修订号 11118099）](<https://zh.wikisource.org/w/index.php?oldid=11118099#十六之四>)

> 友直，友諒，友多聞，益矣；友便辟，友善柔，友便佞，損矣。

这里三次说「友」，依次接直、谅、多闻，三次说完才总说「益矣」。下式试把三次「友」各读作一种可有益的交往，检验只举出直这一项时这读法容许什么。

**形式逻辑**　读法检验

𝔹 两段交往 · D 友直 · T 友谅 · K 友多闻 · B 受益

~~~text
(∃ D T K B : 𝔹 ⟶ Prop, (∀ x, D(x) ∨ T(x) ∨ K(x) ⟶ B(x)) ∧ ∃ x, D(x) ∧ ¬ T(x) ∧ ¬
K(x) ∧ B(x))
~~~

**回译**　可以满足凡有直、谅、多闻之一的交往都受益，并同时有一段交往只具直而仍受益。

**范围与前提**　只取益友半句。模型限定为具备一项就受益，另设一位只具直的朋友，以显示兼备三项作为必要条件会排除什么。

[Lean 4 · severalKindsOfFriends](../../corpus/chapters/Analects.lean#L276-L281)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem severalKindsOfFriends :
    ∃ D T K B : Bool → Prop, (∀ x, D x ∨ T x ∨ K x → B x) ∧ ∃ x, D x ∧ ¬ T x ∧ ¬ K x ∧ B x := by
  refine ⟨fun x => x = false,fun x => x = true,fun x => x = true,fun _ => True,
    fun _ _ => trivial,false,rfl,?_,?_,trivial⟩
  · exact Bool.false_ne_true
  · exact Bool.false_ne_true
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-032

**伯鱼过庭所闻的两次教诲**

《論語》 · [维基文库《論語》〈季氏第十六〉十六之十三（16.13，修订号 11118099）](<https://zh.wikisource.org/w/index.php?oldid=11118099#十六之十三>)

> 『不學《詩》，無以言。』鯉退而學《詩》。他日，又獨立，鯉趨而過庭。曰：『學禮乎？』對曰：『未也。』『不學禮，無以立！』

陈亢问伯鱼有无特别听闻。伯鱼转述父亲两次见他过庭时问过的话，一回问诗，另一回问礼。两次「未也」之后分别说无以言、无以立，伯鱼两次都退而学之。他自己数作「聞斯二者」。到陈亢说「問一得三」，才另有一条君子远其子的理解。

**形式逻辑**　必要条件

P 学诗 · L 学礼 · S 有以言 · T 有以立

~~~text
∀ (P L S T : Prop), (¬ P ⟶ ¬ S) ⟶ (¬ L ⟶ ¬ T) ⟶ ((S ⟶ P) ∧ (T ⟶ L) ∧ (S ∧ T ⟶ P
∧ L))
~~~

**回译**　若不学诗便无以言、不学礼便无以立，则有以言须学诗，有以立须学礼，兼能言、立须诗礼俱学。

**范围与前提**　“言”与“立”取这里所教的言说与立身之能。复用〈先进〉的必要条件证明，只取其推理形式。按必要条件作经典反证，不以退而学习等同于已有所成。

调用　[LYU-021 · 季路两次发问所含的先后条件](#lyu-021)

[Lean 4 · courtInstruction](../../corpus/chapters/Analects.lean#L284-L289)　Classical.choice, Quot.sound, propext

<details>
<summary>查看完整证明</summary>

~~~lean
theorem courtInstruction (P L S T : Prop)
    (poetry : ¬ P → ¬ S)
    (rites : ¬ L → ¬ T) :
    (S → P) ∧ (T → L) ∧ (S ∧ T → P ∧ L) := by
  have both := priorConditions P S L T poetry rites
  exact ⟨both.1,both.2,fun h => ⟨both.1 h.1,both.2 h.2⟩⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-033

**相近与相远仍容许怎样的起点**

《論語》 · [维基文库《論語》〈陽貨第十七〉十七之二（17.2，修订号 1075085）](<https://zh.wikisource.org/w/index.php?oldid=1075085#十七之二>)

> 性相近也，習相遠也。

孔子两句都用「相」。近就性说，远就习说。这里在同一对人身上各作一次比较，特意取性相近而仍有些距离的情形，给两句合起来的一种读法。

**形式逻辑**　关系模型

𝔹 两人 · n 性的示意位置 · h 习的示意位置 · false、true 只用于区分人

~~~text
(∃ n h : 𝔹 ⟶ ℕ, n(false) < n(true) ∧ n(true) ≤ n(false) + 1 ∧ h(false) + 3 ≤
h(true))
~~~

**回译**　可给甲乙两人安排性、习的示意数值。在性上乙比甲高，至多高一格。在习上乙比甲至少高三格。

**范围与前提**　取自然数作示意，按从小到大排列。以性差至多一格、习差至少三格代指近远。尺度与阈值均为试验所设。

[Lean 4 · nearnessWithoutIdentity](../../corpus/chapters/Analects.lean#L292-L295)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem nearnessWithoutIdentity :
    ∃ n h : Bool → Nat, n false < n true ∧ n true ≤ n false + 1 ∧ h false + 3 ≤ h true := by
  refine ⟨fun x => if x then 1 else 0,fun x => if x then 3 else 0,?_⟩
  decide
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-034

**六言六蔽中“好学”的共同位置**

《論語》 · [维基文库《論語》〈陽貨第十七〉十七之八（17.8，修订号 1075085）](<https://zh.wikisource.org/w/index.php?oldid=1075085#十七之八>)

> 好仁不好學，其蔽也愚；好知不好學，其蔽也蕩；好信不好學，其蔽也賊；好直不好學，其蔽也絞；好勇不好學，其蔽也亂；好剛不好學，其蔽也狂。

孔子叫由坐下听他讲六言六蔽。每句先说所好，次说「不好學」，末了指出那一项的蔽。以勇、直为例，这里说好勇不好学蔽于乱，好直不好学蔽于绞。〈泰伯〉也提到乱、绞，那里说的条件是无礼。

**形式逻辑**　六项合取

Fin 6 依次列仁、知、信、直、勇、刚 · V 好该项 · H 好学 · B 相应之蔽依次为愚、荡、贼、绞、乱、狂

~~~text
∀ (V B : Fin 6 ⟶ Prop) (H : Prop), (((∀ i, V(i) ∧ ¬ H ⟶ B(i)) ↔ (¬ H ⟶ ∀ i, V(i)
⟶ B(i))) ∧ ((∀ i, V(i) ∧ ¬ H ⟶ B(i)) ⟶ (∃ i, V(i) ∧ ¬ B(i)) ⟶ H))
~~~

**回译**　六个条件合说，恰等于不好学时所好的每一项都有各自的偏蔽。在这六个条件下，若有一项所好不见相应之蔽，则好学。

**范围与前提**　按严格条件读“其蔽也”，若作风险提示便不能如此反推。证明对最后一步用经典反证。

[Lean 4 · sixObscurations](../../corpus/chapters/Analects.lean#L298-L303)　Classical.choice, Quot.sound, propext

<details>
<summary>查看完整证明</summary>

~~~lean
theorem sixObscurations (V B : Fin 6 → Prop) (H : Prop) :
    ((∀ i, V i ∧ ¬ H → B i) ↔ (¬ H → ∀ i, V i → B i)) ∧ ((∀ i, V i ∧ ¬ H → B i) → (∃ i, V i ∧ ¬ B i) → H) := by
  constructor
  · exact ⟨fun h n i v => h i ⟨v,n⟩,fun h i p => h p.2 i p.1⟩
  · rintro rule ⟨i,v,safe⟩
    exact Classical.byContradiction fun n => safe (rule i ⟨v,n⟩)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-035

**殷之三仁及其不同的遭际**

《論語》 · [维基文库《論語》〈微子第十八〉十八之一（18.1，修订号 1311661）](<https://zh.wikisource.org/w/index.php?oldid=1311661#十八之一>)

> 微子去之，箕子爲之奴，比干諫而死。孔子曰：「殷有三仁焉。」

先记微子离去、箕子为奴、比干谏而死，随后引孔子的话「殷有三仁焉」。每一人的事仍按前句分别记，后一句却可以把行迹各有不同的三人一道数进来。

**形式逻辑**　叙事与评价

P 人 · w 微子 · j 箕子 · b 比干 · R 仁 · f 所述遭际，0 去、1 为奴、2 谏死

~~~text
∀ (P : 𝒰) (w j b : P) (R : P ⟶ Prop) (f : P ⟶ ℕ), (R(w) ∧ R(j) ∧ R(b)) ⟶ (f(w) =
0 ∧ f(j) = 1 ∧ f(b) = 2) ⟶ ((∃ x, R(x) ∧ f(x) = 0) ∧ (∃ x, R(x) ∧ f(x) = 1) ∧ (∃
x, R(x) ∧ f(x) = 2) ∧ ¬ ∃ k, ∀ x, R(x) ⟶ f(x) = k)
~~~

**回译**　若三人皆仁，而三人的主事件分别为离去、为奴、谏死，则仁者中有这三类事例，且不存在一种所有仁者共同的主事件编码。

**范围与前提**　把三条叙述的主事件分别编码。这只表示所记主事件不同，不断言事迹没有别的相似处。

[Lean 4 · threeOfYin](../../corpus/chapters/Analects.lean#L306-L313)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem threeOfYin (P : Type) (w j b : P) (R : P → Prop) (f : P → Nat)
    (ren : R w ∧ R j ∧ R b)
    (stories : f w = 0 ∧ f j = 1 ∧ f b = 2) :
    (∃ x, R x ∧ f x = 0) ∧ (∃ x, R x ∧ f x = 1) ∧ (∃ x, R x ∧ f x = 2) ∧ ¬ ∃ k, ∀ x, R x → f x = k := by
  refine ⟨⟨w,ren.1,stories.1⟩,⟨j,ren.2.1,stories.2.1⟩,⟨b,ren.2.2,stories.2.2⟩,?_⟩
  rintro ⟨k,same⟩
  have eq := (same w ren.1).trans (same j ren.2.1).symm
  exact Nat.zero_ne_one (stories.1.symm.trans (eq.trans stories.2.1))
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-036

**子路所说的仕与道之行**

《論語》 · [维基文库《論語》〈微子第十八〉十八之七（18.7，修订号 1311661）](<https://zh.wikisource.org/w/index.php?oldid=1311661#十八之七>)

> 君子之仕也，行其義也。道之不行，已知之矣。

荷蓧丈人留子路过夜，杀鸡为黍，还让两个儿子出来相见。孔子听后说「隱者也」，使子路回去再见他。子路到时丈人已走。接下来经文标作「子路曰」，从不可废长幼之节说到君臣之义。末句把出仕所要行的义，与已知其不能行于世的道一同讲出。

**形式逻辑**　跨章实例

P 人 · p 所论君子 · K 已知“道”不会通行 · S 出仕 · Y 借出仕行义

~~~text
∀ (P : 𝒰) (p : P) (K S Y : P ⟶ Prop), (K(p)) ⟶ (S(p)) ⟶ (S(p) ⟶ Y(p)) ⟶ (Y(p) ∧
¬ ∀ x, K(x) ⟶ ¬ S(x))
~~~

**回译**　若一位君子明知“道”不会通行而仍出仕，且其出仕为了行义，则他出仕有行义的目的，可见知道“道”行不通的人也有出仕的。

**范围与前提**　假定确有这样一位已知而出仕的君子。复用的是〈宪问〉反例的逻辑形式，未把晨门与子路所指的事情或人认作相同。

调用　[LYU-028 · 晨门眼中的孔子](#lyu-028)

[Lean 4 · serviceForJustice](../../corpus/chapters/Analects.lean#L316-L321)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem serviceForJustice (P : Type) (p : P) (K S Y : P → Prop)
    (known : K p)
    (serves : S p)
    (aim : S p → Y p) :
    Y p ∧ ¬ ∀ x, K x → ¬ S x := by
  exact ⟨aim serves,gatekeepersDescription P p K S ⟨known,serves⟩⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-037

**子夏论日有所得与月有所守**

《論語》 · [维基文库《論語》〈子張第十九〉十九之五（19.5，修订号 1075051）](<https://zh.wikisource.org/w/index.php?oldid=1075051#十九之五>)

> 日知其所亡，月無忘其所能，可謂好學也已矣。

子夏把「亡」放在每日所知的对象上，把「忘」放在按月回看的所能上。按亡同无来读，日日要有原先所无的新知，月月要保有已经会的事。后一句逐项查，到底有没有哪一件所能已经忘掉。

**形式逻辑**　时间量词

D 日 · M 月 · X 本领或知识 · G 该日新知 · C 该月已有之能 · R 该月仍记得 · L 可称好学

~~~text
∀ (D M X : 𝒰) (G : D ⟶ X ⟶ Prop) (C R : M ⟶ X ⟶ Prop) (L : Prop), ((∀ d, ∃ x,
G(d,x)) ⟶ (∀ m x, C(m,x) ⟶ R(m,x)) ⟶ L) ⟶ (∀ d, ∃ x, G(d,x)) ⟶ (¬ ∃ m x, C(m,x)
∧ ¬ R(m,x)) ⟶ (L)
~~~

**回译**　若逐日有新知且逐月保有所能足以称为好学，那么逐日均有新知、又确实没有任何一月遗忘了某项所能，就可称为好学。

**范围与前提**　日、月限于所考察时段。原句取充分条件。将忘记读作未记得，由无反例到全部记得采用经典逻辑。

[Lean 4 · dailyAndMonthly](../../corpus/chapters/Analects.lean#L324-L331)　Classical.choice, Quot.sound, propext

<details>
<summary>查看完整证明</summary>

~~~lean
theorem dailyAndMonthly (D M X : Type) (G : D → X → Prop) (C R : M → X → Prop) (L : Prop)
    (criterion : (∀ d, ∃ x, G d x) → (∀ m x, C m x → R m x) → L)
    (daily : ∀ d, ∃ x, G d x)
    (noLoss : ¬ ∃ m x, C m x ∧ ¬ R m x) :
    L := by
  apply criterion daily
  intro m x can
  exact Classical.byContradiction fun n => noLoss ⟨m,x,can,n⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-038

**受信于民与进谏受信**

《論語》 · [维基文库《論語》〈子張第十九〉十九之十（19.10，修订号 1075051）](<https://zh.wikisource.org/w/index.php?oldid=1075051#十九之十>)

> 君子信而後勞其民，未信則以爲厲己也。信而後諫，未信則以爲謗己也。

两次「信而後」接着的事不同，一是劳民，一是进谏。未信时会以为他在苦自己的，是被役使的民。会以为他在诽谤自己的，是听谏的人。子夏用两处「己」，各从承受者这一边说。

**形式逻辑**　关系反模型

P 取信于民 · S 取信于所谏者 · H 民以为厉己 · B 所谏者以为谤己

~~~text
(∃ P S H B : Prop, (¬ P ⟶ H) ∧ (¬ S ⟶ B) ∧ P ∧ ¬ S ∧ B ∧ ¬ H)
~~~

**回译**　存在符合两条未信后果的情形，民已信而所谏者未信，所谏者以为谤己，民却未以为厉己。

**范围与前提**　固定为两种行动都已发生的情形。模型设定一边已信、另一边未信，仅检验是否必须合为同一判断。

[Lean 4 · trustHasAnAddressee](../../corpus/chapters/Analects.lean#L334-L336)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem trustHasAnAddressee :
    ∃ P S H B : Prop, (¬ P → H) ∧ (¬ S → B) ∧ P ∧ ¬ S ∧ B ∧ ¬ H := by
  exact ⟨True,False,False,True,fun n => n trivial,fun _ => trivial,trivial,id,trivial,id⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-039

**屏四恶中“不教而杀”这一项**

《論語》 · [维基文库《論語》〈堯曰第二十〉二十之二（20.2，修订号 2175814）](<https://zh.wikisource.org/w/index.php?oldid=2175814#二十之二>)

> 不教而殺謂之虐

子张先问从政，听了尊五美、屏四恶，才依次追问各指哪些事。孔子列四恶，第一件说「不教而殺謂之虐」。把这一件归回「屛四惡」来看，若要免于这里说的虐，遇到行杀的事就须回查先前教过没有。

**形式逻辑**　局部必要条件

X 施政事例 · T 事先已教 · K 杀 · C 虐 · F 屏四恶

~~~text
∀ (X : 𝒰) (T K C : X ⟶ Prop) (F : Prop), (∀ x, ¬ T(x) ∧ K(x) ⟶ C(x)) ⟶ (F ⟶ ∀ x,
¬ C(x)) ⟶ (F ⟶ ∀ x, K(x) ⟶ T(x))
~~~

**回译**　若不教而杀即属虐，且屏四恶要求事事无虐，那么做到屏四恶，就必须在每一次施以死刑前先有教导。

**范围与前提**　「教」取对该事已先有教导，先后由谓词所指带入。用经典反证从屏四恶取得这一项必要条件。合看其余三恶与五美，先有教导只满足此处取出的一项要求。

[Lean 4 · instructionAndPunishment](../../corpus/chapters/Analects.lean#L339-L344)　Classical.choice, Quot.sound, propext

<details>
<summary>查看完整证明</summary>

~~~lean
theorem instructionAndPunishment (X : Type) (T K C : X → Prop) (F : Prop)
    (cruelty : ∀ x, ¬ T x ∧ K x → C x)
    (exclude : F → ∀ x, ¬ C x) :
    F → ∀ x, K x → T x := by
  intro f x k
  exact Classical.byContradiction fun n => exclude f x (cruelty x ⟨n,k⟩)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-040

**知礼、学礼与立身**

《論語》 · [维基文库《論語》〈堯曰第二十〉二十之三（20.3，修订号 2175814）](<https://zh.wikisource.org/w/index.php?oldid=2175814#二十之三>)

> 不知命，無以爲君子也；不知禮，無以立也；不知言，無以知人也。

末章三句「無以」各有所接，命关乎为君子，礼关乎立，言关乎知人。伯鱼在〈季氏〉转述的庭训也说到立，那里说学礼，此章说知礼。把两处立合起来读，两种要求便可同时记下。

**形式逻辑**　跨章条件合读

M 知命 · J 有以为君子 · R 知礼 · T 有以立 · W 知言 · K 有以知人 · L 学礼

~~~text
∀ (M J R T W K L : Prop), (¬ M ⟶ ¬ J) ⟶ (¬ R ⟶ ¬ T) ⟶ (¬ W ⟶ ¬ K) ⟶ (¬ L ⟶ ¬ T)
⟶ ((J ⟶ M) ∧ (T ⟶ L ∧ R) ∧ (K ⟶ W))
~~~

**回译**　若不知命无以为君子、不知礼无以立、不知言无以知人，且不学礼无以立，则有以为君子须知命，有以立须兼学礼与知礼，有以知人须知言。

**范围与前提**　第四个前提取自〈季氏〉十六之十三。两处“立”同义出于合读。未设学礼自动带来知礼。证明复用相同形式的必要条件推论。

调用　[LYU-021 · 季路两次发问所含的先后条件](#lyu-021)

[Lean 4 · learningAndKnowingRites](../../corpus/chapters/Analects.lean#L347-L355)　Classical.choice, Quot.sound, propext

<details>
<summary>查看完整证明</summary>

~~~lean
theorem learningAndKnowingRites (M J R T W K L : Prop)
    (destiny : ¬ M → ¬ J)
    (rites : ¬ R → ¬ T)
    (words : ¬ W → ¬ K)
    (study : ¬ L → ¬ T) :
    (J → M) ∧ (T → L ∧ R) ∧ (K → W) := by
  have first := priorConditions M J R T destiny rites
  have second := priorConditions W K L T words study
  exact ⟨first.1,fun t => ⟨second.2 t,first.2 t⟩,second.1⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)
