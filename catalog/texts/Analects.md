# 論語 · Analects

[中国哲学导读](../CHINESE.md) · [总索引](../INDEX.md) · [版本](../SOURCES.md) · [形式记号与检查](../../corpus/chapters/README.md) · [Lean 源码](../../corpus/chapters/Analects.lean)

从〈学而〉到〈尧曰〉，每篇两条。〈子路〉正名章分两条，合计三十九章。章次依链接所指的电子本。

## 目录

| 章篇 | 条目 |
| --- | --- |
| 學而第一 | [LYU-001 · 所学的事与「時習之」](#lyu-001) · [LYU-002 · 有子说孝弟而好犯上者鲜](#lyu-002) |
| 爲政第二 | [LYU-003 · 学而不思与思而不学](#lyu-003) · [LYU-004 · 孔子教由认取所知与不知](#lyu-004) |
| 八佾第三 | [LYU-005 · 「人而不仁」的两问](#lyu-005) · [LYU-006 · 「吾不與祭」与亲自参祭](#lyu-006) |
| 里仁第四 | [LYU-007 · 所欲的富贵与取得之道](#lyu-007) · [LYU-008 · 见贤思齐与见不贤自省](#lyu-008) |
| 公冶長第五 | [LYU-009 · 孟武伯问仁与三位弟子所能任的事](#lyu-009) · [LYU-010 · 子贡的「我不欲」与「吾亦欲」](#lyu-010) |
| 雍也第六 | [LYU-011 · 颜回的好学与「今也則亡」](#lyu-011) · [LYU-012 · 子贡问仁与己欲立、己欲达](#lyu-012) |
| 述而第七 | [LYU-013 · 举一隅以后再告的时机](#lyu-013) · [LYU-014 · 三人行中的择善与改过](#lyu-014) |
| 泰伯第八 | [LYU-015 · 勇而无礼、直而无礼](#lyu-015) · [LYU-016 · 曾子说士的任重与道远](#lyu-016) |
| 子罕第九 | [LYU-017 · 为山还欠一篑，平地才覆一篑](#lyu-017) · [LYU-018 · 岁寒才知松柏后凋](#lyu-018) |
| 鄉黨第十 | [LYU-019 · 乡党中的「似」与在朝的「謹」](#lyu-019) · [LYU-020 · 拜受康子所馈之药](#lyu-020) |
| 先進第十一 | [LYU-021 · 季路问事鬼神与问死](#lyu-021) · [LYU-022 · 「聞斯行諸」与进求、退由](#lyu-022) |
| 顏淵第十二 | [LYU-023 · 颜渊问仁与四勿](#lyu-023) · [LYU-024 · 仲弓问仁与「勿施於人」](#lyu-024) |
| 子路第十三 | [LYU-025 · 由名不正到民无所措手足](#lyu-025) · [LYU-026 · 正名章中民有所措手足的条件](#lyu-026) |
| 憲問第十四 | [LYU-027 · 报怨用「德」与用「直」的两种读法](#lyu-027) · [LYU-028 · 晨门以「知其不可而爲之」辨人](#lyu-028) |
| 衞靈公第十五 | [LYU-029 · 举人与废言各自所凭](#lyu-029) · [LYU-030 · 子贡问终身可行的一言](#lyu-030) |
| 季氏第十六 | [LYU-031 · 益友三种与损友三种](#lyu-031) · [LYU-032 · 伯鱼过庭所闻的诗与礼](#lyu-032) |
| 陽貨第十七 | [LYU-033 · 就性相近，就习相远](#lyu-033) · [LYU-034 · 孔子给仲由讲六言六蔽](#lyu-034) |
| 微子第十八 | [LYU-035 · 微子、箕子、比干与「殷有三仁」](#lyu-035) · [LYU-036 · 子路论长幼之节与君子之仕](#lyu-036) |
| 子張第十九 | [LYU-037 · 子夏论日知与月无忘](#lyu-037) · [LYU-038 · 子夏说信而后劳民、信而后谏](#lyu-038) |
| 堯曰第二十 | [LYU-039 · 子张问从政与「不教而殺」](#lyu-039) · [LYU-040 · 知命、知礼与知言](#lyu-040) |

表中编号可跳至相应条目。下文各节可展开查看完整证明。

## LYU-001

**所学的事与「時習之」**

《論語》 · [维基文库《論語》〈學而第一〉一之一（1.1，修订号 12807585）](<https://zh.wikisource.org/w/index.php?oldid=12807585#一之一>)

> 學而時習之，不亦說乎？

「學而時習之」的「之」接回所学。孔子在后面加一句「不亦說乎」，把学过一件事又时时习它的这一番经历说成可悦。

**形式逻辑**　指代与量词

X 所学所习的内容 · L 学过 · P 时习 · Y 这一番学与习可悦

~~~text
∀ (X : 𝒰) (L P : X ⟶ Prop) (Y : Prop), (∀ x, L(x) ⟶ P(x) ⟶ Y) ↔ ((∃ x, L(x) ∧
P(x)) ⟶ Y)
~~~

**回译**　逐项说，学过这一项又时习这一项，便可悦。合起来说，只要有所学而又时习所学，便可悦。两种说法相当。

**范围与前提**　把反问读作肯定其可悦。两处用同一个 x 指所学和所习。「時習」合为一项，尚未分析何时习、怎样习熟。

[Lean 4 · whatWasLearnedAndPractised](../../corpus/chapters/Analects.lean#L6-L12)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem whatWasLearnedAndPractised (X : Type) (L P : X → Prop) (Y : Prop) :
    (∀ x, L x → P x → Y) ↔ ((∃ x, L x ∧ P x) → Y) := by
  constructor
  · rintro rule ⟨x, l, p⟩
    exact rule x l p
  · intro fromOne x l p
    exact fromOne ⟨x, l, p⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-002

**有子说孝弟而好犯上者鲜**

《論語》 · [维基文库《論語》〈學而第一〉一之二（1.2，修订号 12807585）](<https://zh.wikisource.org/w/index.php?oldid=12807585#一之二>)

> 其爲人也孝弟，而好犯上者，鮮矣；不好犯上，而好作亂者，未之有也。

有子先说孝弟而好犯上的少，接着说不好犯上而好作乱的「未之有也」。依第二句，若孝弟之中有好作乱的，也在第一句所说的少数里。再往后，有子才说到「君子務本」与孝弟为仁之本。

**形式逻辑**　范围与多寡

P 所论之人 · F 孝弟 · U 好犯上 · R 好作乱 · few 符合某条件的人少

~~~text
∀ (P : 𝒰) (F U R : P ⟶ Prop) (few : (P ⟶ Prop) ⟶ Prop), (∀ A B : P ⟶ Prop, (∀ p,
A(p) ⟶ B(p)) ⟶ few(B) ⟶ few(A)) ⟶ few(λ p ↦ F(p) ∧ U(p)) ⟶ (¬ ∃ p, ¬ U(p) ∧
R(p)) ⟶ ((∀ p, F(p) ∧ R(p) ⟶ F(p) ∧ U(p)) ∧ few(λ p ↦ F(p) ∧ R(p)))
~~~

**回译**　在同一范围内，若少数人中的任何一部分也算少，孝弟而好犯上者少，又没有不好犯上而好作乱者，则孝弟而好作乱者都在孝弟而好犯上者之内，因而也少。

**范围与前提**　「鮮」只说人数少，允许一个也没有。「未之有」限于有子所论的人。把较少的一群再缩小仍算少，这一多寡的读法明列为前提。由「未之有」反推好作乱者必好犯上，用经典逻辑。

[Lean 4 · fewWhoFavourDisorder](../../corpus/chapters/Analects.lean#L15-L24)　Classical.choice, Quot.sound, propext

<details>
<summary>查看完整证明</summary>

~~~lean
theorem fewWhoFavourDisorder (P : Type) (F U R : P → Prop)
    (few : (P → Prop) → Prop)
    (smaller : ∀ A B : P → Prop, (∀ p, A p → B p) → few B → few A)
    (first : few (fun p => F p ∧ U p))
    (second : ¬ ∃ p, ¬ U p ∧ R p) :
    (∀ p, F p ∧ R p → F p ∧ U p) ∧ few (fun p => F p ∧ R p) := by
  have included : ∀ p, F p ∧ R p → F p ∧ U p := by
    rintro p ⟨f, r⟩
    exact ⟨f, Classical.byContradiction fun n => second ⟨p, n, r⟩⟩
  exact ⟨included, smaller _ _ included first⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-003

**学而不思与思而不学**

《論語》 · [维基文库《論語》〈爲政第二〉二之十五（2.15，修订号 12969979）](<https://zh.wikisource.org/w/index.php?oldid=12969979#二之十五>)

> 學而不思則罔，思而不學則殆。

两句把学与思的位置调换，末字也由「罔」换成「殆」。若已在学，要免于第一种偏失，须把思加进来。若已在思，要免于第二种偏失，须回到学。

**形式逻辑**　两句的条件

L 学 · S 思 · W 罔 · D 殆

~~~text
∀ (L S W D : Prop), ((L ∧ ¬ S ⟶ W) ∧ (S ∧ ¬ L ⟶ D)) ↔ ((L ⟶ ¬ W ⟶ S) ∧ (S ⟶ ¬ D
⟶ L))
~~~

**回译**　学而不思则罔，思而不学则殆。合起来也可以说，在学而不罔时必有思，在思而不殆时必有学。两种说法可以互推。

**范围与前提**　两次「則」都按严格条件读。四项限于同一番求知。逐句倒推用经典逻辑，各自只用本句所说的那项后果。

[Lean 4 · twoWarningsAboutLearning](../../corpus/chapters/Analects.lean#L27-L36)　Classical.choice, Quot.sound, propext

<details>
<summary>查看完整证明</summary>

~~~lean
theorem twoWarningsAboutLearning (L S W D : Prop) :
    ((L ∧ ¬ S → W) ∧ (S ∧ ¬ L → D)) ↔
    ((L → ¬ W → S) ∧ (S → ¬ D → L)) := by
  constructor
  · rintro ⟨w, d⟩
    exact ⟨fun l nw => Classical.byContradiction fun ns => nw (w ⟨l, ns⟩),
           fun s nd => Classical.byContradiction fun nl => nd (d ⟨s, nl⟩)⟩
  · rintro ⟨s, l⟩
    exact ⟨fun p => Classical.byContradiction fun nw => p.2 (s p.1 nw),
           fun p => Classical.byContradiction fun nd => p.2 (l p.1 nd)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-004

**孔子教由认取所知与不知**

《論語》 · [维基文库《論語》〈爲政第二〉二之十七（2.17，修订号 12969979）](<https://zh.wikisource.org/w/index.php?oldid=12969979#二之十七>)

> 知之爲知之，不知爲不知，是知也。

孔子叫由的名字，说「知之爲知之，不知爲不知」。两次说「爲」，都可读作自己怎样认定对这件事知道与否。末句「是知也」所称许的，是把知道的认作知道，把不知道的认作不知道这一整套做法。

**形式逻辑**　自认与所知

X 所论的事 · K 知 · A 自认知道 · N 自认不知

~~~text
∀ (X : 𝒰) (K A N : X ⟶ Prop), (∀ x, K(x) ⟶ A(x)) ⟶ (∀ x, ¬ K(x) ⟶ N(x)) ⟶ (∀ x,
A(x) ⟶ ¬ N(x)) ⟶ (∀ x, (A(x) ↔ K(x)) ∧ (N(x) ↔ ¬ K(x)))
~~~

**回译**　若凡知道的都自认知道，不知道的都自认不知，同一件事上的两种自认又不能并存，则对每件事，自认知道恰在确知之时，自认不知恰在确实不知之时。

**范围与前提**　假定受教者已按前两句如实认取，并另取两种自认互斥。用经典逻辑反推自认与所知相合。末句的评价在公式之外。

[Lean 4 · acknowledgingKnowledge](../../corpus/chapters/Analects.lean#L39-L46)　Classical.choice, Quot.sound, propext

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

**「人而不仁」的两问**

《論語》 · [维基文库《論語》〈八佾第三〉三之三（3.3，修订号 2200702）](<https://zh.wikisource.org/w/index.php?oldid=2200702#三之三>)

> 人而不仁，如禮何？人而不仁，如樂何？

开篇写季氏庭舞八佾，三家用《雍》撤祭。孔子引歌词中的诸侯、天子，追问「奚取於三家之堂？」接下来两问都从「人而不仁」说起，关涉行礼作乐的人能否把礼乐用得合宜。

**形式逻辑**　反问与合说

R 有仁 · L 能善用礼 · M 能善用乐

~~~text
∀ (R L M : Prop), ((¬ R ⟶ ¬ L) ∧ (¬ R ⟶ ¬ M)) ↔ (¬ R ⟶ ¬ (L ∨ M))
~~~

**回译**　不仁便无从善用礼，不仁便无从善用乐。两句合起来，等于说不仁时礼与乐两者都无从善用。

**范围与前提**　把「如禮何」「如樂何」读作无从善用的反问。善用包括人物和场合是否合宜。歌舞已经奏作一事，可由本篇开头两章看出。

[Lean 4 · ritesAndMusicWithoutRen](../../corpus/chapters/Analects.lean#L49-L55)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem ritesAndMusicWithoutRen (R L M : Prop) :
    ((¬ R → ¬ L) ∧ (¬ R → ¬ M)) ↔ (¬ R → ¬ (L ∨ M)) := by
  constructor
  · rintro ⟨rites, music⟩ n act
    exact act.elim (rites n) (music n)
  · intro both
    exact ⟨fun n l => both n (.inl l), fun n m => both n (.inr m)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-006

**「吾不與祭」与亲自参祭**

《論語》 · [维基文库《論語》〈八佾第三〉三之十二（3.12，修订号 2200702）](<https://zh.wikisource.org/w/index.php?oldid=2200702#三之十二>)

> 吾不與祭，如不祭。

「祭如在，祭神如神在」写所祭者如在眼前。到「子曰」以下，孔子讲的是自己有没有参与。末一句仍用「如」，这一次说自己未曾亲与，在自己便如同没有祭。

**形式逻辑**　第一人称与必要条件

P 人 · E 所论的祭礼 · k 孔子 · held 祭礼举行 · join 某人亲与此祭 · count 此祭在某人自己算作祭过

~~~text
∀ (P E : 𝒰) (k : P) (held : E ⟶ Prop) (join count : P ⟶ E ⟶ Prop), (∀ e, held(e)
⟶ ¬ join(k,e) ⟶ ¬ count(k,e)) ⟶ (∀ e, held(e) ⟶ count(k,e) ⟶ join(k,e))
~~~

**回译**　若在已举行的祭礼中，孔子没有亲与，在他便如同没有祭，那么在这些祭礼中，凡在他自己算作祭过的，他都亲自参与了。

**范围与前提**　取「如不祭」为从孔子自身说这回不算祭过，另以亲与记他的行动。按严格条件用经典反证。经文没有叙述某一次代祭。

[Lean 4 · sacrificeForMe](../../corpus/chapters/Analects.lean#L58-L63)　Classical.choice, Quot.sound, propext

<details>
<summary>查看完整证明</summary>

~~~lean
theorem sacrificeForMe (P E : Type) (k : P)
    (held : E → Prop) (join count : P → E → Prop)
    (saying : ∀ e, held e → ¬ join k e → ¬ count k e) :
    ∀ e, held e → count k e → join k e := by
  intro e h c
  exact Classical.byContradiction fun n => saying e h n c
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-007

**所欲的富贵与取得之道**

《論語》 · [维基文库《論語》〈里仁第四〉四之五（4.5，修订号 12969981）](<https://zh.wikisource.org/w/index.php?oldid=12969981#四之五>)

> 富與貴，是人之所欲也，不以其道得之，不處也。

富贵为人所欲，孔子随即在「處」上加了一项限制。富贵既得，还要看怎样得来。下文在贫贱处说「不去也」，又转问「君子去仁，惡乎成名？」这里取富贵一句来读所欲与肯安处的关系。

**形式逻辑**　取舍的必要条件

X 已取得的种种境遇 · F 富贵 · W 所欲 · D 取得合道 · S 安处其中

~~~text
∀ (X : 𝒰) (F W D S : X ⟶ Prop), (∀ x, F(x) ⟶ W(x)) ⟶ (∀ x, F(x) ⟶ ¬ D(x) ⟶ ¬
S(x)) ⟶ (∀ x, F(x) ⟶ W(x) ∧ (S(x) ⟶ D(x)))
~~~

**回译**　若富贵是所欲，得富贵而不合道便不肯安处，那么每一项富贵虽为所欲，肯安处其中仍须取得合道。

**范围与前提**　固定按孔子所说行事的取舍者。以富贵确已取得为范围，故「不以其道得之」指取得不合道。由不合道则不处反推安处所需的条件，用经典逻辑。

[Lean 4 · choosingToStay](../../corpus/chapters/Analects.lean#L66-L71)　Classical.choice, Quot.sound, propext

<details>
<summary>查看完整证明</summary>

~~~lean
theorem choosingToStay (X : Type) (F W D S : X → Prop)
    (desired : ∀ x, F x → W x)
    (refuse : ∀ x, F x → ¬ D x → ¬ S x) :
    ∀ x, F x → W x ∧ (S x → D x) := by
  intro x f
  exact ⟨desired x f, fun s => Classical.byContradiction fun n => refuse x f n s⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-008

**见贤思齐与见不贤自省**

《論語》 · [维基文库《論語》〈里仁第四〉四之十七（4.17，修订号 12969981）](<https://zh.wikisource.org/w/index.php?oldid=12969981#四之十七>)

> 見賢思齊焉，見不賢而內自省也。

同是「見」，见贤时有一位可与之齐的人，见不贤时，省察却转回自己身上。「思齊」说有心向贤者看齐，「內自省」说回过头来检点自己。

**形式逻辑**　所见与回应

P 人 · S 我见到此人 · V 此人贤 · B 此人不贤 · E 我思与之齐 · I 我因见此人而自省

~~~text
∀ (P : 𝒰) (S V B E I : P ⟶ Prop), ((∀ p, S(p) ∧ V(p) ⟶ E(p)) ∧ (∀ p, S(p) ∧ B(p)
⟶ I(p))) ↔ (∀ p, S(p) ⟶ (V(p) ⟶ E(p)) ∧ (B(p) ⟶ I(p)))
~~~

**回译**　见到贤者便思齐，见到不贤者便自省。分说的两句合起来，等价于对每位所见的人，若贤便思与之齐，若不贤便因而自省。

**范围与前提**　把两句读作应当怎样回应。贤及不贤各记一项，尚无从判断其贤的人不据此列为不贤。两类人各有多少，留随所见而定。

[Lean 4 · responsesToThoseSeen](../../corpus/chapters/Analects.lean#L74-L81)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem responsesToThoseSeen (P : Type) (S V B E I : P → Prop) :
    ((∀ p, S p ∧ V p → E p) ∧ (∀ p, S p ∧ B p → I p)) ↔
    (∀ p, S p → (V p → E p) ∧ (B p → I p)) := by
  constructor
  · rintro ⟨emulate, examine⟩ p s
    exact ⟨fun v => emulate p ⟨s, v⟩, fun b => examine p ⟨s, b⟩⟩
  · intro h
    exact ⟨fun p s => (h p s.1).1 s.2, fun p s => (h p s.1).2 s.2⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-009

**孟武伯问仁与三位弟子所能任的事**

《論語》 · [维基文库《論語》〈公冶長第五〉五之八（5.8，修订号 973596）](<https://zh.wikisource.org/w/index.php?oldid=973596#五之八>)

> 由也，千乘之國，可使治其賦也；不知其仁也。

孟武伯问子路仁乎，孔子初答「不知也」。再问，才说千乘之国可使由治赋，末了又答「不知其仁也」。继问求、赤，所说任事之才各有不同，说到仁仍以这五字作结。

**形式逻辑**　问答中的指代

P 人 · Fin 3 依次记答由、求、赤的三段话 · student 各答所论弟子 · suitable 能任该答所举之事，依次为治赋、作宰、在朝与宾客言 · openRen 孔子暂不定其仁

~~~text
∀ (P : 𝒰) (student : Fin 3 ⟶ P) (suitable : P ⟶ Fin 3 ⟶ Prop) (openRen : P ⟶
Prop), (suitable(student(0),0) ∧ openRen(student(0))) ⟶ (suitable(student(1),1)
∧ openRen(student(1))) ⟶ (suitable(student(2),2) ∧ openRen(student(2))) ⟶ (∀ i,
suitable(student(i),i) ∧ openRen(student(i)))
~~~

**回译**　若孔子许由治赋、许求作宰、许赤在朝与宾客言，三次说到仁都答不知，则逐一回看这三答，孔子各许当事人以相应的任事之能，说到他是否仁则暂不作断语。

**范围与前提**　摘句取答由的一段，三答都据同章。序号把每一位弟子与所举的职事相配。openRen 记这次答话中孔子的态度，弟子是否仁另当别论。

[Lean 4 · namesAndTasks](../../corpus/chapters/Analects.lean#L84-L95)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem namesAndTasks (P : Type) (student : Fin 3 → P)
    (suitable : P → Fin 3 → Prop) (openRen : P → Prop)
    (you : suitable (student 0) 0 ∧ openRen (student 0))
    (qiu : suitable (student 1) 1 ∧ openRen (student 1))
    (chi : suitable (student 2) 2 ∧ openRen (student 2)) :
    ∀ i, suitable (student i) i ∧ openRen (student i) := by
  intro i
  match i with
  | ⟨0, _⟩ => exact you
  | ⟨1, _⟩ => exact qiu
  | ⟨2, _⟩ => exact chi
  | ⟨n+3, h⟩ => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 n) h)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-010

**子贡的「我不欲」与「吾亦欲」**

《論語》 · [维基文库《論語》〈公冶長第五〉五之十二（5.12，修订号 973596）](<https://zh.wikisource.org/w/index.php?oldid=973596#五之十二>)

> 我不欲人之加諸我也，吾亦欲無加諸人。

子贡先说自己不愿人加诸我，接着说「吾亦欲無加諸人」。他先居承受的一边，继而想到由自己待人时所愿如何。听过这番话，孔子才答「賜也，非爾所及也！」

**形式逻辑**　施受与意愿

P 人 · a 子贡 · U(b,a) 表示 a 不愿 b 加诸己 · W(a,b) 表示 a 愿自己无加于 b

~~~text
∀ (P : 𝒰) (a : P) (U W : P ⟶ P ⟶ Prop), ((∀ b, b ≠ a ⟶ U(b,a)) ∧ (∀ c, c ≠ a ⟶
W(a,c))) ↔ (∀ b, b ≠ a ⟶ U(b,a) ∧ W(a,b))
~~~

**回译**　子贡不愿任何他人加诸己，自己又愿对任何他人都无所加。把这两句话连起来，等于逐个说到别人时，子贡既不愿受此人所加，也愿自己无加于此人。

**范围与前提**　将「人」通读为所论范围内的他人。两个谓词都记子贡自述的意愿。孔子所说能否企及是对这番自述的评价，章中未接着举子贡实际如何待人的例子。

[Lean 4 · zigongsWishes](../../corpus/chapters/Analects.lean#L98-L105)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem zigongsWishes (P : Type) (a : P) (U W : P → P → Prop) :
    ((∀ b, b ≠ a → U b a) ∧ (∀ c, c ≠ a → W a c)) ↔
    (∀ b, b ≠ a → U b a ∧ W a b) := by
  constructor
  · rintro ⟨receive, give⟩ b other
    exact ⟨receive b other, give b other⟩
  · intro both
    exact ⟨fun b h => (both b h).1, fun c h => (both c h).2⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-011

**颜回的好学与「今也則亡」**

《論語》 · [维基文库《論語》〈雍也第六〉六之二（6.2，修订号 11118098）](<https://zh.wikisource.org/w/index.php?oldid=11118098#六之二>)

> 有顏回者，好學；不遷怒，不貳過，不幸短命死矣！今也則亡，未聞好學者也。

哀公问弟子中谁好学，孔子举出颜回，又举不迁怒、不贰过。颜回早死，说到「今也則亡」，答话已从往日的颜回转到如今的弟子。〈先进〉十一之六季康子也问过同一句，孔子对他说到「今也則亡」即止。答哀公还多了「未聞好學者也」。

**形式逻辑**　举名与时间

P 弟子 · h 颜回 · L 如颜回这般好学 · A 迁怒 · B 贰过 · N 答哀公时仍在世 · H 孔子听说此人这般好学

~~~text
∀ (P : 𝒰) (h : P) (L A B N H : P ⟶ Prop), (L(h) ∧ ¬ A(h) ∧ ¬ B(h) ∧ ¬ N(h)) ⟶ (¬
∃ p, N(p) ∧ L(p)) ⟶ (¬ ∃ p, N(p) ∧ H(p)) ⟶ ((∃ p, L(p) ∧ ¬ A(p) ∧ ¬ B(p) ∧ ¬
N(p)) ∧ (∀ p, N(p) ⟶ p ≠ h ∧ ¬ L(p) ∧ ¬ H(p)))
~~~

**回译**　若按孔子所说，颜回好学，不迁怒，不贰过，已去世，如今既没有这样好学的弟子，也不曾听说有，那么回看以往，确有一位好学而不迁怒、不贰过的弟子已经去世。就如今在世的弟子逐个说，都是颜回以外的人，都未能这般好学，孔子也未听说他这般好学。

**范围与前提**　「今也則亡」读作如今已没有这样好学的弟子。「未聞」另记孔子的闻见。两句各作一个前提。所举两件事说的是颜回生前的表现。

[Lean 4 · huiAndTheLiving](../../corpus/chapters/Analects.lean#L108-L117)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem huiAndTheLiving (P : Type) (h : P) (L A B N H : P → Prop)
    (hui : L h ∧ ¬ A h ∧ ¬ B h ∧ ¬ N h)
    (now : ¬ ∃ p, N p ∧ L p)
    (report : ¬ ∃ p, N p ∧ H p) :
    (∃ p, L p ∧ ¬ A p ∧ ¬ B p ∧ ¬ N p) ∧
    (∀ p, N p → p ≠ h ∧ ¬ L p ∧ ¬ H p) := by
  refine ⟨⟨h, hui⟩, ?_⟩
  intro p n
  exact ⟨fun eq => hui.2.2.2 (eq ▸ n), fun l => now ⟨p, n, l⟩,
         fun heard => report ⟨p, n, heard⟩⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-012

**子贡问仁与己欲立、己欲达**

《論語》 · [维基文库《論語》〈雍也第六〉六之二八（6.28，另分章作 6.30，修订号 11118098）](<https://zh.wikisource.org/w/index.php?oldid=11118098#六之二八>)

> 夫仁者，己欲立而立人，己欲達而達人。

子贡举博施济众问「可謂仁乎？」孔子说这件事尧舜也还感到难，随即说到「己欲立」「己欲達」。立与达各说两次，先说自己的愿望，后说替人做的事。答语收在「能近取譬，可謂仁之方也已」。

**形式逻辑**　逐项取譬

X 所欲达到的事 · li 立 · da 达 · R 行事者是仁者 · W 自己愿成此事 · H 帮助别人达成此事

~~~text
∀ (X : 𝒰) (li da : X) (R : Prop) (W H : X ⟶ Prop), ((R ∧ W(li) ⟶ H(li)) ∧ (R ∧
W(da) ⟶ H(da))) ↔ (∀ x, x = li ∨ x = da ⟶ R ⟶ W(x) ⟶ H(x))
~~~

**回译**　仁者欲立便助人立，欲达便助人达。合起来，等于在立与达这两项中，凡仁者自己愿成就的，他也帮别人去成就。

**范围与前提**　将「立人」「達人」读作帮助他人立、达。所助的事用同一项承接所欲的事。这个读法只说所施的帮助，成效另论。

[Lean 4 · helpingOthersInTheSameAim](../../corpus/chapters/Analects.lean#L120-L130)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem helpingOthersInTheSameAim (X : Type) (li da : X)
    (R : Prop) (W H : X → Prop) :
    ((R ∧ W li → H li) ∧ (R ∧ W da → H da)) ↔
    (∀ x, x = li ∨ x = da → R → W x → H x) := by
  constructor
  · rintro ⟨stand, reach⟩ x (rfl | rfl) r w
    · exact stand ⟨r, w⟩
    · exact reach ⟨r, w⟩
  · intro both
    exact ⟨fun h => both li (.inl rfl) h.1 h.2,
           fun h => both da (.inr rfl) h.1 h.2⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-013

**举一隅以后再告的时机**

《論語》 · [维基文库《論語》〈述而第七〉七之八（7.8，修订号 12969980）](<https://zh.wikisource.org/w/index.php?oldid=12969980#七之八>)

> 擧一隅，不以三隅反，則不復也。

「不憤不啟」「不悱不發」说到教者何时启发。说到「擧一隅」，教者已经开口，轮到学生以其余三隅回应。没有这样的回应，孔子说「則不復也」。

**形式逻辑**　教学中的必要条件

E 一次次施教 · G 已举一隅 · T 学者以三隅回应 · R 教者就此再告这名学者

~~~text
∀ (E : 𝒰) (G T R : E ⟶ Prop), (∀ e, G(e) ⟶ ¬ T(e) ⟶ ¬ R(e)) ↔ (∀ e, G(e) ⟶ R(e)
⟶ T(e))
~~~

**回译**　每次已经举了一隅，若学者未以三隅回应，教者便不再告。这等价于每次举了一隅以后，教者若再告这名学者，学者便已经用三隅回应过。

**范围与前提**　把「復」读作对当面受教者再告。同一次施教中的举、反、复共用一个 e。由不反则不复倒推，依经典逻辑。教者后来对旁人谈起此事另计。

[Lean 4 · furtherInstruction](../../corpus/chapters/Analects.lean#L133-L139)　Classical.choice, Quot.sound, propext

<details>
<summary>查看完整证明</summary>

~~~lean
theorem furtherInstruction (E : Type) (G T R : E → Prop) :
    (∀ e, G e → ¬ T e → ¬ R e) ↔ (∀ e, G e → R e → T e) := by
  constructor
  · intro limit e g r
    exact Classical.byContradiction fun n => limit e g n r
  · intro needed e g n r
    exact n (needed e g r)
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-014

**三人行中的择善与改过**

《論語》 · [维基文库《論語》〈述而第七〉七之二一（7.21，另分章作 7.22，修订号 12969980）](<https://zh.wikisource.org/w/index.php?oldid=12969980#七之二一>)

> 三人行，必有我師焉。擇其善者而從之，其不善者而改之。

孔子说「必有我師焉」，接着说「擇」。同行者有善可以跟着做，见到不善也可以回身改自己。把所择的落在言行上，能从、能改，任何一项都可以使我从同行者那里得教益。

**形式逻辑**　从所见到得师

Fin 2 我以外的两位同行者 · X 言行 · S 见此人有此言行 · G 善 · B 不善 · F 我从之 · C 我因之自改 · T 此人可为我师

~~~text
∀ (X : 𝒰) (S : Fin 2 ⟶ X ⟶ Prop) (G B F C : X ⟶ Prop) (T : Fin 2 ⟶ Prop), (∃ i
x, S(i,x) ∧ (G(x) ∨ B(x))) ⟶ (∀ i x, S(i,x) ⟶ G(x) ⟶ F(x)) ⟶ (∀ i x, S(i,x) ⟶
B(x) ⟶ C(x)) ⟶ (∀ i x, S(i,x) ⟶ F(x) ∨ C(x) ⟶ T(i)) ⟶ (∃ i x, S(i,x) ∧ (F(x) ∨
C(x)) ∧ T(i))
~~~

**回译**　若同行中至少见到一项善或不善的言行，见善我便从之，见不善我便自改，又从之或因之自改都算得师，那么两位同行者中至少有一人，我从他的一项言行得以取法或改过，他便可做我的老师。

**范围与前提**　「三人」读作我与另两位同行者。要从「擇」说明「必有」，这里假定每回同行都有可如此判断的言行，并把因见不善而自改也算得师。善与不善不必在同一回都遇到。

[Lean 4 · aTeacherOnTheWay](../../corpus/chapters/Analects.lean#L142-L153)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem aTeacherOnTheWay (X : Type) (S : Fin 2 → X → Prop)
    (G B F C : X → Prop) (T : Fin 2 → Prop)
    (seen : ∃ i x, S i x ∧ (G x ∨ B x))
    (follow : ∀ i x, S i x → G x → F x)
    (amend : ∀ i x, S i x → B x → C x)
    (lesson : ∀ i x, S i x → F x ∨ C x → T i) :
    ∃ i x, S i x ∧ (F x ∨ C x) ∧ T i := by
  obtain ⟨i, x, s, g | b⟩ := seen
  · have h : F x ∨ C x := .inl (follow i x s g)
    exact ⟨i, x, s, h, lesson i x s h⟩
  · have h : F x ∨ C x := .inr (amend i x s b)
    exact ⟨i, x, s, h, lesson i x s h⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-015

**勇而无礼、直而无礼**

《論語》 · [维基文库《論語》〈泰伯第八〉八之二（8.2，修订号 11118097）](<https://zh.wikisource.org/w/index.php?oldid=11118097#八之二>)

> 勇而無禮則亂，直而無禮則絞。

孔子在恭、慎、勇、直后面各接一次「而無禮」。末两项说勇会流于乱，直会流于绞。若取为严格条件，在相应的偏失确实没有出现时，就能反过来查礼在其中的作用。

**形式逻辑**　各有所失

B 勇 · S 直 · L 有礼 · D 乱 · J 绞

~~~text
∀ (B S L D J : Prop), (B ∧ ¬ L ⟶ D) ⟶ (S ∧ ¬ L ⟶ J) ⟶ ((B ∧ ¬ D) ∨ (S ∧ ¬ J) ⟶
L)
~~~

**回译**　若勇而无礼则乱，直而无礼则绞，那么有勇而不乱，或直而不绞，任一情形都足以推出有礼。

**范围与前提**　两条都指同一回所论的表现。由结果反推用经典逻辑。〈阳货〉十七之八也说乱、绞，那里所论的是好勇、好直却不好学。

[Lean 4 · ritualConstraint](../../corpus/chapters/Analects.lean#L156-L163)　Classical.choice, Quot.sound, propext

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

**曾子说士的任重与道远**

《論語》 · [维基文库《論語》〈泰伯第八〉八之七（8.7，修订号 11118097）](<https://zh.wikisource.org/w/index.php?oldid=11118097#八之七>)

> 任重而道遠。仁以爲己任，不亦重乎；死而後已，不亦遠乎。

「士不可以不弘毅」是曾子在本章开头的劝告。他先合说「任重而道遠」，再用两问解释何以重、何以远。以仁为己任，说的是担起什么。到死才停止，说的是这件事要担到什么时候。

**形式逻辑**　实践要求的理由

R 以仁为己任 · E 至死方休 · H 任重 · F 道远 · M 士须弘毅

~~~text
∀ (R E H F M : Prop), (R ⟶ H) ⟶ (E ⟶ F) ⟶ (H ∧ F ⟶ M) ⟶ (R ∧ E ⟶ H ∧ F ∧ M)
~~~

**回译**　若以仁为己任便是任重，至死方休便是道远，而任重道远要求士弘毅，那么士以仁为己任而至死方休，就有任重、道远两层理由要求他弘毅。

**范围与前提**　把两句反问读成肯定。把开头两句连读，取任重道远为须弘毅的理由。M 是对士的要求，尚须士自己去实行。

[Lean 4 · theScholarsBurden](../../corpus/chapters/Analects.lean#L166-L174)　无公理依赖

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

**为山还欠一篑，平地才覆一篑**

《論語》 · [维基文库《論語》〈子罕第九〉九之十九（9.19，修订号 2018157）](<https://zh.wikisource.org/w/index.php?oldid=2018157#九之十九>)

> 譬如爲山，未成一簣，止，吾止也！譬如平地，雖覆一簣，進，吾往也！

为山的一篑是还欠的，平地的一篑是刚倒下去的。孔子在两处都说「吾」，把进止归到实际动手的人。下两章记孔子赞颜回听了话不懈怠，叹「吾見其進也，未見其止也」，这里的「吾」又是看着颜回进的人。

**形式逻辑**　譬喻中的进止

E 所说的场合 · m 为山 · g 平地 · n 已积篑数 · add 我这一步加的篑数 · goal 所需总数 · progress 我这一步有进

~~~text
∀ (E : 𝒰) (m g : E) (n add : E ⟶ ℕ) (goal : ℕ) (progress : E ⟶ Prop), (∀ e,
progress(e) ↔ n(e) < n(e) + add(e)) ⟶ (n(m) + 1 = goal) ⟶ (add(m) = 0) ⟶ (n(g) =
0) ⟶ (add(g) = 1) ⟶ ((n(m) + add(m) < goal ∧ ¬ progress(m)) ∧ (n(g) + add(g) = 1
∧ progress(g)))
~~~

**回译**　若进指这一步添土后多于原有的量，为山还差一篑而我停手，平地从零起而我倒下一篑，那么为山仍未成，我这一步没有进，平地已添到一篑，我这一步有进。

**范围与前提**　按在平地上开始起土的读法，以篑计数，「吾」固定为两例中动手的人。只取譬喻里已积与续添的关系，人的学业如何进取仍须就其所学说明。

[Lean 4 · twoBaskets](../../corpus/chapters/Analects.lean#L177-L183)　propext

<details>
<summary>查看完整证明</summary>

~~~lean
theorem twoBaskets (E : Type) (m g : E) (n add : E → Nat) (goal : Nat)
    (progress : E → Prop) (step : ∀ e, progress e ↔ n e < n e + add e)
    (oneShort : n m + 1 = goal) (stop : add m = 0)
    (level : n g = 0) (tip : add g = 1) :
    (n m + add m < goal ∧ ¬ progress m) ∧ (n g + add g = 1 ∧ progress g) := by
  rw [step m, step g, stop, level, tip, ← oneShort]
  exact ⟨⟨Nat.lt_succ_self _, Nat.lt_irrefl _⟩, rfl, Nat.lt_succ_self 0⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-018

**岁寒才知松柏后凋**

《論語》 · [维基文库《論語》〈子罕第九〉九之二八（9.28，修订号 2018157）](<https://zh.wikisource.org/w/index.php?oldid=2018157#九之二八>)

> 歲寒，然後知松柏之後凋也。

「然後知」说何时看得出来，「後凋」说松柏相对于他木凋落得晚。把两处「後」合读，最容易看出先后的一段时间，是别的树已经凋了，松柏还没有凋。

**形式逻辑**　比较与时机

ℕ 依先后排列的时点 · s 所比他木开始凋落之时 · p 松柏开始凋落之时 · cold 属于岁寒时节

~~~text
∀ (s p : ℕ) (cold : ℕ ⟶ Prop), cold(s) ⟶ (s < p ↔ ∃ t, cold(t) ∧ s ≤ t ∧ t < p)
~~~

**回译**　若用来相比的树在岁寒时开始凋落，那么说松柏比它后凋，等于说在岁寒中有一段时候，这株树已开始凋落，松柏还没有开始凋落。

**范围与前提**　用同一年中两者开始凋落的时点标记先后，假定他木开始凋落时已属岁寒。式中只说明可从怎样的时刻辨认先后。实际见到并形成判断还有赖于观察者。

[Lean 4 · lateWithering](../../corpus/chapters/Analects.lean#L186-L192)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem lateWithering (s p : Nat) (cold : Nat → Prop) (season : cold s) :
    s < p ↔ ∃ t, cold t ∧ s ≤ t ∧ t < p := by
  constructor
  · intro later
    exact ⟨s, season, Nat.le_refl s, later⟩
  · rintro ⟨t, _, fallen, green⟩
    exact Nat.lt_of_le_of_lt fallen green
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-019

**乡党中的「似」与在朝的「謹」**

《論語》 · [维基文库《論語》〈鄉黨第十〉十之一（10.1，修订号 11118092）](<https://zh.wikisource.org/w/index.php?oldid=11118092#十之一>)

> 孔子於鄉黨，恂恂如也，似不能言者。其在宗廟朝廷，便便言，唯謹爾。

篇首记孔子在乡里恂恂，像不会说话。在宗庙朝廷却是「便便言」，又特意补了「唯謹爾」。十之四入公门过位时还写到「其言似不足者」。在朝能言，也有说话特别收敛的时刻。

**形式逻辑**　同一人的言貌

P 人 · X 场合 · k 孔子 · h 乡党 · c 宗庙朝廷 · S 似不能言 · E 能言 · M 谨慎

~~~text
∀ (P X : 𝒰) (k : P) (h c : X) (S E M : P ⟶ X ⟶ Prop), S(k,h) ⟶ (E(k,c) ∧ M(k,c))
⟶ (∃ p, S(p,h) ∧ E(p,c) ∧ M(p,c))
~~~

**回译**　若孔子在乡党似不能言，在宗庙朝廷能言而谨慎，那么这些表现可以集于同一人，乡党中似不能言的这位，到了宗庙朝廷能言而谨慎。

**范围与前提**　「似」依记事者所见的样子读。第二句的「其」指回篇首的孔子。后两项同属宗庙朝廷这个场合。

[Lean 4 · mannerOfSpeaking](../../corpus/chapters/Analects.lean#L195-L199)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem mannerOfSpeaking (P X : Type) (k : P) (h c : X) (S E M : P → X → Prop)
    (village : S k h)
    (court : E k c ∧ M k c) :
    ∃ p, S p h ∧ E p c ∧ M p c := by
  exact ⟨k, village, court⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-020

**拜受康子所馈之药**

《論語》 · [维基文库《論語》〈鄉黨第十〉十之十一（10.11，修订号 11118092）](<https://zh.wikisource.org/w/index.php?oldid=11118092#十之十一>)

> 康子饋藥，拜而受之，曰：「丘未達，不敢嘗。」

康子馈药，记事者先写孔子拜而受之，再引孔子说「丘未達，不敢嘗。」孔子先受下了这份药，随即说自己还不了解这份药，不敢尝。

**形式逻辑**　记事与自述

X 所馈之物 · m 康子所馈之药 · A 孔子拜受 · U 孔子自言未达 · T 孔子自认敢尝

~~~text
∀ (X : 𝒰) (m : X) (A U T : X ⟶ Prop), A(m) ⟶ U(m) ⟶ (U(m) ⟶ ¬ T(m)) ⟶ (A(m) ∧
U(m) ∧ ¬ T(m))
~~~

**回译**　若孔子拜受了这份药，自言对它还不了解，又因这一回的未达而不敢尝，那么在同一份药上，既有孔子的拜受，也有他自言还不了解而不敢尝。

**范围与前提**　将「未達」读作孔子说「不敢嘗」的缘由，这一解释只用于此次馈药。经文止在此刻，没有记药后来服用与否。

[Lean 4 · receivingKangzisMedicine](../../corpus/chapters/Analects.lean#L202-L207)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem receivingKangzisMedicine (X : Type) (m : X) (A U T : X → Prop)
    (accepted : A m)
    (unfamiliar : U m)
    (explanation : U m → ¬ T m) :
    A m ∧ U m ∧ ¬ T m := by
  exact ⟨accepted, unfamiliar, explanation unfamiliar⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-021

**季路问事鬼神与问死**

《論語》 · [维基文库《論語》〈先進第十一〉十一之十一（11.11，另分章作 11.12，修订号 11118105）](<https://zh.wikisource.org/w/index.php?oldid=11118105#十一之十一>)

> 季路問事鬼神。子曰：「未能事人，焉能事鬼？」曰：「敢問死？」曰：「未知生，焉知死？」

季路先问事鬼神，孔子把话带回事人。再问死，孔子把话带回知生。前一答用「能」，后一答用「知」。两个「未」都在提醒季路，眼下还有事当先做，还有道理当先明白。

**形式逻辑**　反问的条件读法

H 能事人 · G 能事鬼 · L 知生 · D 知死

~~~text
∀ (H G L D : Prop), (¬ H ⟶ ¬ G) ⟶ (¬ L ⟶ ¬ D) ⟶ ((G ⟶ H) ∧ (D ⟶ L))
~~~

**回译**　若尚不能事人便不能事鬼，未知生便不知死，则能事鬼须能事人，知死须知生。

**范围与前提**　按必要条件读「焉能」「焉知」，用经典反证。若将两句只读成孔子要季路先用心于眼下的事，便少了这两条严格条件。

用于　[LYU-032 · 伯鱼过庭所闻的诗与礼](#lyu-032) · [LYU-040 · 知命、知礼与知言](#lyu-040)

[Lean 4 · priorConditions](../../corpus/chapters/Analects.lean#L210-L215)　Classical.choice, Quot.sound, propext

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

**「聞斯行諸」与进求、退由**

《論語》 · [维基文库《論語》〈先進第十一〉十一之二一（11.21，另分章作 11.22，修订号 11118105）](<https://zh.wikisource.org/w/index.php?oldid=11118105#十一之二一>)

> 求也退，故進之；由也兼人，故退之。

公西华复述子路所得答语，只取「有父兄在」，省去「如之何其聞斯行之？」再把这句和冉有所得的「聞斯行之」并提，说「赤也惑，敢問」。孔子先讲为何进求，再讲为何退由。孔子提起父兄，正有劝由缓一步的用意。

**形式逻辑**　答话的对象与用意

P 弟子 · q 冉求 · y 仲由 · R 退缩 · B 兼人 · A 受劝即行 · C 受劝暂缓

~~~text
∀ (P : 𝒰) (q y : P) (R B A C : P ⟶ Prop), R(q) ⟶ B(y) ⟶ (R(q) ⟶ A(q)) ⟶ (B(y) ⟶
C(y)) ⟶ (C(y) ⟶ ¬ A(y)) ⟶ (A(q) ∧ C(y) ∧ ¬ A(y))
~~~

**回译**　若求退缩，由兼人，孔子因求之退而催他即行，因由之兼人而劝他暂缓，又把劝由暂缓与催由即行看作不能同时成立，则求受劝即行，由受劝暂缓，孔子这次没有催由即行。

**范围与前提**　进、退分别记孔子对这两名弟子的劝告。「兼人」照末句理解为由勇于先行。仅就此次答由，劝缓与催行相斥。弟子实际何时行事，章中未记。

[Lean 4 · urgeAndCheck](../../corpus/chapters/Analects.lean#L218-L223)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem urgeAndCheck (P : Type) (q y : P) (R B A C : P → Prop)
    (qiu : R q) (you : B y)
    (advance : R q → A q) (hold : B y → C y)
    (different : C y → ¬ A y) :
    A q ∧ C y ∧ ¬ A y := by
  exact ⟨advance qiu, hold you, different (hold you)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-023

**颜渊问仁与四勿**

《論語》 · [维基文库《論語》〈顏淵第十二〉十二之一（12.1，修订号 12969984）](<https://zh.wikisource.org/w/index.php?oldid=12969984#十二之一>)

> 顏淵問「仁」。子曰：「克己復禮爲仁。一日克己復禮，天下歸仁焉，爲仁由己，而由人乎哉？」顏淵曰：「請問其目。」子曰：「非禮勿視，非禮勿聽，非禮勿言，非禮勿動。」

颜渊听到「克己復禮爲仁」，再问「其目」，孔子才列举视、听、言、动四勿。颜渊答「請事斯語矣！」这一句把四项接下来作为自己要做的工夫。由守住四勿说回克己复礼，还得交代四项怎样才算把工夫做足了。

**形式逻辑**　禁令、遵行与克己

Fin 4 依次为视、听、言、动 · X 所涉对象或举动 · N 非礼 · F 禁止 · D 实际做了 · K 克己复礼 · R 为仁

~~~text
∀ (X : 𝒰) (N F D : Fin 4 ⟶ X ⟶ Prop) (K R : Prop), (∀ m x, N(m,x) ⟶ F(m,x)) ⟶ (∀
m x, F(m,x) ⟶ ¬ D(m,x)) ⟶ ((∀ m x, D(m,x) ⟶ ¬ N(m,x)) ∧ (((∀ m x, D(m,x) ⟶ ¬
N(m,x)) ⟶ K) ⟶ (K ⟶ R) ⟶ R))
~~~

**回译**　若视听言动中非礼者一概禁做，凡禁做者都不做，则四项中实际所做的都没有非礼。在此之上，若这便足以算克己复礼，又取克己复礼足以为仁，就可推到为仁。

**范围与前提**　把「勿」读作禁令，遵行须另给。第一层只查已做的事。第二层才把四项无违当作克己复礼的充分条件。这一步若还要考察心中私欲是否已去，须另给相应根据。

[Lean 4 · scopeOfFour](../../corpus/chapters/Analects.lean#L226-L233)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem scopeOfFour (X : Type) (N F D : Fin 4 → X → Prop) (K R : Prop)
    (ban : ∀ m x, N m x → F m x)
    (observe : ∀ m x, F m x → ¬ D m x) :
    (∀ m x, D m x → ¬ N m x) ∧
    (((∀ m x, D m x → ¬ N m x) → K) → (K → R) → R) := by
  have h : ∀ m x, D m x → ¬ N m x :=
    fun m x d n => observe m x (ban m x n) d
  exact ⟨h, fun sufficient humanity => humanity (sufficient h)⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-024

**仲弓问仁与「勿施於人」**

《論語》 · [维基文库《論語》〈顏淵第十二〉十二之二（12.2，修订号 12969984）](<https://zh.wikisource.org/w/index.php?oldid=12969984#十二之二>)

> 己所不欲，勿施於人。

答仲弓，先说出门如见大宾、使民如承大祭，接着说「己所不欲，勿施於人」，末了说「在邦無怨，在家無怨」。中间一句从自己不愿受的事说起。及至施于人，承受者换成他人，该约束自己行动的仍是这个己。

**形式逻辑**　规范与行动

P 人 · X 待遇 · a 行动者 · U 自己不愿受 · F 不应加给他人 · D 已实际施予

~~~text
∀ (P X : 𝒰) (a : P) (U : P ⟶ X ⟶ Prop) (F D : P ⟶ P ⟶ X ⟶ Prop), (∀ b x, b ≠ a ⟶
U(a,x) ⟶ F(a,b,x)) ⟶ (∀ b x, F(a,b,x) ⟶ ¬ D(a,b,x)) ⟶ (¬ ∃ b x, b ≠ a ∧ U(a,x) ∧
D(a,b,x))
~~~

**回译**　若凡自己不愿受的待遇都不应加给他人，且自己遵行这项禁令，那么就没有一位他人、一项待遇，使自己把不愿承受的这项待遇加在此人身上。

**范围与前提**　只取答语中间一句。U 记明确不愿承受，F 记对施者的要求，另有遵行的前提。答话末尾说到的无怨，还涉及邦、家中的实际关系。

用于　[LYU-030 · 子贡问终身可行的一言](#lyu-030)

[Lean 4 · refrainFromImposition](../../corpus/chapters/Analects.lean#L236-L241)　无公理依赖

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

**由名不正到民无所措手足**

《論語》 · [维基文库《論語》〈子路第十三〉十三之三（13.3，修订号 11118102）](<https://zh.wikisource.org/w/index.php?oldid=11118102#十三之三>)

> 名不正，則言不順；言不順，則事不成；事不成，則禮樂不興；禮樂不興，則刑罰不中；刑罰不中，則民無所措手足。

子路问「衞君待子而爲政，子將奚先？」听到孔子说正名，他嫌迂，又问「奚其正？」孔子先责由在所不知处不能阙疑，继而把名、言、事、礼乐、刑罚连到百姓的举动。前一句所说的结果，接下去又作了后一句的开头。

**形式逻辑**　逐句推演

N 名正 · W 言顺 · A 事成 · L 礼乐兴 · P 刑罚中 · D 民无所措手足

~~~text
∀ (N W A L P D : Prop), (¬ N ⟶ ¬ W) ⟶ (¬ W ⟶ ¬ A) ⟶ (¬ A ⟶ ¬ L) ⟶ (¬ L ⟶ ¬ P) ⟶
(¬ P ⟶ D) ⟶ (¬ N ⟶ ¬ W ∧ ¬ A ∧ ¬ L ∧ ¬ P ∧ D)
~~~

**回译**　若名不正则言不顺，言不顺则事不成，事不成则礼乐不兴，礼乐不兴则刑罚不中，刑罚不中则民无所措手足，那么名不正时，言不顺、事不成、礼乐不兴、刑罚不中、民无所措手足五项相继成立。

**范围与前提**　以同一政治情境为范围，将五个「則」逐一读作严格条件。每一步所说的联系都作为前提保留。名何以关系到言、事，又何以牵涉礼乐刑罚，尚须分别解释。

用于　[LYU-026 · 正名章中民有所措手足的条件](#lyu-026)

[Lean 4 · namesToConduct](../../corpus/chapters/Analects.lean#L244-L256)　无公理依赖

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

**正名章中民有所措手足的条件**

《論語》 · [维基文库《論語》〈子路第十三〉十三之三（13.3，修订号 11118102）](<https://zh.wikisource.org/w/index.php?oldid=11118102#十三之三>)

> 刑罰不中，則民無所措手足。

孔子从「名不正」一路说到「民無所措手足」。若要避免这个后果，依次回看五个「則」，第一步推知刑罚须中，再往上才能见出名正的必要。孔子在原章说完这五句，接着讲的是「名之必可言也，言之必可行也」。

**形式逻辑**　由末句回推

N 名正 · W 言顺 · A 事成 · L 礼乐兴 · P 刑罚中 · D 民无所措手足

~~~text
∀ (N W A L P D : Prop), (¬ N ⟶ ¬ W) ⟶ (¬ W ⟶ ¬ A) ⟶ (¬ A ⟶ ¬ L) ⟶ (¬ L ⟶ ¬ P) ⟶
(¬ P ⟶ D) ⟶ (¬ D ⟶ P ∧ L ∧ A ∧ W ∧ N)
~~~

**回译**　若名不正则言不顺，言不顺则事不成，事不成则礼乐不兴，礼乐不兴则刑罚不中，刑罚不中则民失措，那么民未失措就须刑罚中、礼乐兴、事成、言顺而名正。

**范围与前提**　取同章前一条的五步为严格条件。民未失措指排除所引末句的困境。用经典反证逐项回推。章末「可言」「可行」说到能做到什么，未直接断言事已成。

调用　[LYU-025 · 由名不正到民无所措手足](#lyu-025)

[Lean 4 · conditionsForThePeople](../../corpus/chapters/Analects.lean#L259-L273)　Classical.choice, Quot.sound, propext

<details>
<summary>查看完整证明</summary>

~~~lean
theorem conditionsForThePeople (N W A L P D : Prop)
    (speech : ¬ N → ¬ W)
    (affairs : ¬ W → ¬ A)
    (rites : ¬ A → ¬ L)
    (penalties : ¬ L → ¬ P)
    (people : ¬ P → D) :
    ¬ D → P ∧ L ∧ A ∧ W ∧ N := by
  intro stable
  have p : P := Classical.byContradiction fun n => stable (people n)
  have l : L := Classical.byContradiction fun n => penalties n p
  have a : A := Classical.byContradiction fun n => rites n l
  have w : W := Classical.byContradiction fun n => affairs n a
  have z : N := Classical.byContradiction fun n =>
    stable (namesToConduct N W A L P D speech affairs rites penalties people n).2.2.2.2
  exact ⟨p, l, a, w, z⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-027

**报怨用「德」与用「直」的两种读法**

《論語》 · [维基文库《論語》〈憲問第十四〉十四之三六（14.36，修订号 12969978）](<https://zh.wikisource.org/w/index.php?oldid=12969978#十四之三六>)

> 何以報德？以德報怨，以德報德。

问者以德报怨，孔子先问「何以報德？」所据网页在答语也排「以德報怨」，旁列一作「直」。据页下注一，吴昊亨以楚简有「直」字记德一词的例子为据，主张此处读德。这里只核到页注。另核阮元校刻本《论语注疏》卷十四、朱熹《论语集注》卷七的电子录文，两处答语都作「以直報怨，以德報德」。

**形式逻辑**　异文对读

C 所遇之事 · r 遭怨 · b 受德 · X 回报准则 · d 德 · z 直 · f 读德时所取准则 · g 读直时所取准则

~~~text
∀ (C X : 𝒰) (r b : C) (d z : X) (f g : C ⟶ X), (d ≠ z) ⟶ (f(r) = d ∧ f(b) = d) ⟶
(g(r) = z ∧ g(b) = d) ⟶ (f(r) = f(b) ∧ g(r) ≠ g(b) ∧ f(r) ≠ g(r) ∧ f(b) = g(b))
~~~

**回译**　若德与直指不同准则，读作德便对怨与德都以德报，读作直便以直报怨、以德报德，那么读作德时，报怨与报德遵循同一准则，读作直时，两者各有准则。两种读法彼此相比，报怨的准则不同，报德的准则相同。

**范围与前提**　取两处用「德」为同一准则，又另设「直」与「德」所指有别。实际许可的处置仍可相交。字应当怎样校读，须另据经文与注文判断。

[Lean 4 · respondingToResentment](../../corpus/chapters/Analects.lean#L276-L283)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem respondingToResentment (C X : Type) (r b : C) (d z : X) (f g : C → X)
    (distinct : d ≠ z)
    (main : f r = d ∧ f b = d)
    (other : g r = z ∧ g b = d) :
    f r = f b ∧ g r ≠ g b ∧ f r ≠ g r ∧ f b = g b := by
  refine ⟨main.1.trans main.2.symm, ?_, ?_, main.2.trans other.2.symm⟩
  · exact fun eq => distinct (other.2.symm.trans (eq.symm.trans other.1))
  · exact fun eq => distinct (main.1.symm.trans (eq.trans other.1))
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-028

**晨门以「知其不可而爲之」辨人**

《論語》 · [维基文库《論語》〈憲問第十四〉十四之四一（14.41，修订号 12969978）](<https://zh.wikisource.org/w/index.php?oldid=12969978#十四之四一>)

> 是知其不可而爲之者與？

子路宿于石门。晨门问「奚自？」子路答「自孔氏」，晨门接着以「知其不可而爲之」辨认这位孔氏。问句末有「與」，书中没有接着记子路如何作答。这里把晨门所问的两件事同系于子路刚才说的那个人。

**形式逻辑**　问话中的指称

P 所谈的人 · k 子路所说的孔氏 · C 子路这一声「孔氏」所指 · K 晨门所说的知其不可 · A 晨门所说的仍去做

~~~text
∀ (P : 𝒰) (k : P) (C K A : P ⟶ Prop), C(k) ⟶ (∀ p, C(p) ⟶ p = k) ⟶ ((∃ p, C(p) ∧
K(p) ∧ A(p)) ↔ K(k) ∧ A(k))
~~~

**回译**　若子路所说的「孔氏」指 k，且这一次只指 k，那么在他所指的人中，有人既知其不可又仍然去做，恰好等价于这位 k 既知其不可又仍然去做。

**范围与前提**　把「孔氏」读作此处指一位具体的人。两边都只写晨门拿来询问的内容，等价关系不替子路作答。朱熹《集注》卷七所引胡氏还怀疑晨门是否了解孔子自己怎样看天下可为之时。

[Lean 4 · descriptionAtTheGate](../../corpus/chapters/Analects.lean#L286-L294)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem descriptionAtTheGate (P : Type) (k : P) (C K A : P → Prop)
    (named : C k)
    (reference : ∀ p, C p → p = k) :
    (∃ p, C p ∧ K p ∧ A p) ↔ K k ∧ A k := by
  constructor
  · rintro ⟨p, c, know, act⟩
    exact reference p c ▸ And.intro know act
  · intro portrait
    exact ⟨k, named, portrait⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-029

**举人与废言各自所凭**

《論語》 · [维基文库《論語》〈衞靈公第十五〉十五之二二（15.22，修订号 12969985）](<https://zh.wikisource.org/w/index.php?oldid=12969985#十五之二二>)

> 君子不以言擧人，不以人廢言。

「不以言擧人」，荐举的是人，谈到凭据时说的是他的话。「不以人廢言」，废弃的是话，这回谈到凭据时说的是说话的人。同一句话和说这句话的人，在两项判断中调换了位置。

**形式逻辑**　判断的理由

P 人 · W 言 · said 此人说过这句话 · raise 举其人 · discard 废其言 · speechOnly 荐举只凭这句话 · personOnly 废言只凭是此人说的

~~~text
∀ (P W : 𝒰) (said : P ⟶ W ⟶ Prop) (raise : P ⟶ Prop) (discard : W ⟶ Prop)
(speechOnly personOnly : P ⟶ W ⟶ Prop), (∀ p w, said(p,w) ⟶ ¬ (raise(p) ∧
speechOnly(p,w))) ⟶ (∀ p w, said(p,w) ⟶ ¬ (discard(w) ∧ personOnly(p,w))) ⟶ (∀ p
w, said(p,w) ⟶ (raise(p) ⟶ ¬ speechOnly(p,w)) ∧ (discard(w) ⟶ ¬
personOnly(p,w)))
~~~

**回译**　若君子遵守不单凭一句话举人、不单凭说话的人废言这两项限制，那么对每个人和他说的每一句话，若荐举此人，所凭的便不只这一句。若废弃此言，所凭的便不只是出自此人之口。

**范围与前提**　把两处「以」读作单凭。固定一次判断，按所说的话与说话者分别核对理由。至于实际有哪些理由足以举人、废言，原句未在此列举。

[Lean 4 · groundsForEach](../../corpus/chapters/Analects.lean#L297-L303)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem groundsForEach (P W : Type) (said : P → W → Prop)
    (raise : P → Prop) (discard : W → Prop) (speechOnly personOnly : P → W → Prop)
    (people : ∀ p w, said p w → ¬ (raise p ∧ speechOnly p w))
    (words : ∀ p w, said p w → ¬ (discard w ∧ personOnly p w)) :
    ∀ p w, said p w → (raise p → ¬ speechOnly p w) ∧ (discard w → ¬ personOnly p w) := by
  intro p w s
  exact ⟨fun h a => people p w s ⟨h, a⟩, fun h a => words p w s ⟨h, a⟩⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-030

**子贡问终身可行的一言**

《論語》 · [维基文库《論語》〈衞靈公第十五〉十五之二三（15.23，另分章作 15.24，修订号 12969985）](<https://zh.wikisource.org/w/index.php?oldid=12969985#十五之二三>)

> 其恕乎！己所不欲，勿施於人。

子贡问「有一言而可以終身行之者乎？」孔子答「其恕乎！」下面一句「己所不欲，勿施於人」也见于答仲弓。以此说明终身行恕，每回待人都得省察当时自己是否愿意承受这样的对待。

**形式逻辑**　逐次遵行

P 人 · X 待遇 · T 一生中涉及他人的各次行动 · a 行动者 · U 当时不愿受 · F 当时不应施予 · D 当时实际施予

~~~text
∀ (P X T : 𝒰) (a : P) (U : T ⟶ P ⟶ X ⟶ Prop) (F D : T ⟶ P ⟶ P ⟶ X ⟶ Prop), (∀ t
b x, b ≠ a ⟶ U(t,a,x) ⟶ F(t,a,b,x)) ⟶ (∀ t b x, F(t,a,b,x) ⟶ ¬ D(t,a,b,x)) ⟶ (¬
∃ t b x, b ≠ a ∧ U(t,a,x) ∧ D(t,a,b,x))
~~~

**回译**　若每次都禁止自己把当时不愿受的待遇加给他人，又每次都遵行，那么一生中便没有哪一次自己把当时不愿承受的待遇施于他人。

**范围与前提**　证明在每次行动上分别使用答仲弓一条。所不欲与所施须对准同一回行动。每次遵行是另给的前提，孔子答的是可供终身实行的一言。

调用　[LYU-024 · 仲弓问仁与「勿施於人」](#lyu-024)

[Lean 4 · throughoutLife](../../corpus/chapters/Analects.lean#L306-L311)　无公理依赖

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

**益友三种与损友三种**

《論語》 · [维基文库《論語》〈季氏第十六〉十六之四（16.4，修订号 11118099）](<https://zh.wikisource.org/w/index.php?oldid=11118099#十六之四>)

> 友直，友諒，友多聞，益矣；友便辟，友善柔，友便佞，損矣。

孔子先说「益者三友，損者三友」。下文每说一种交游，就用一次「友」字。友直、友谅、友多闻之后总说益，友便辟、友善柔、友便佞之后总说损。依这个句法，把益和损各自分到前面三项去读。

**形式逻辑**　逐项分读

X 所论的交游 · D 友直 · T 友谅 · K 友多闻 · P 友便辟 · S 友善柔 · N 友便佞 · B 有益 · H 有损

~~~text
∀ (X : 𝒰) (D T K P S N B H : X ⟶ Prop), ((∀ x, D(x) ∨ T(x) ∨ K(x) ⟶ B(x)) ∧ (∀
x, P(x) ∨ S(x) ∨ N(x) ⟶ H(x))) ↔ (((∀ x, D(x) ⟶ B(x)) ∧ (∀ x, T(x) ⟶ B(x)) ∧ (∀
x, K(x) ⟶ B(x))) ∧ ((∀ x, P(x) ⟶ H(x)) ∧ (∀ x, S(x) ⟶ H(x)) ∧ (∀ x, N(x) ⟶
H(x))))
~~~

**回译**　与直、谅、多闻中任何一类人结交有益，与便辟、善柔、便佞中任何一类人结交有损。合说这两句，等于分说友直有益、友谅有益、友多闻有益，友便辟有损、友善柔有损、友便佞有损。

**范围与前提**　把三次「友」各作一种交往，分别足以说有相应的益或损。若同一段交游兼有几种情形，公式保留各项所说的影响，未作得失相抵后的总评。

[Lean 4 · friendships](../../corpus/chapters/Analects.lean#L314-L326)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem friendships (X : Type) (D T K P S N B H : X → Prop) :
    ((∀ x, D x ∨ T x ∨ K x → B x) ∧ (∀ x, P x ∨ S x ∨ N x → H x)) ↔
    ((∀ x, D x → B x) ∧ (∀ x, T x → B x) ∧ (∀ x, K x → B x)) ∧
    ((∀ x, P x → H x) ∧ (∀ x, S x → H x) ∧ (∀ x, N x → H x)) := by
  constructor
  · rintro ⟨b, h⟩
    exact ⟨⟨fun x d => b x (.inl d), fun x t => b x (.inr (.inl t)),
            fun x k => b x (.inr (.inr k))⟩,
           ⟨fun x p => h x (.inl p), fun x s => h x (.inr (.inl s)),
            fun x n => h x (.inr (.inr n))⟩⟩
  · rintro ⟨⟨d, t, k⟩, ⟨p, s, n⟩⟩
    exact ⟨fun x h => h.elim (d x) (fun l => l.elim (t x) (k x)),
           fun x h => h.elim (p x) (fun l => l.elim (s x) (n x))⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-032

**伯鱼过庭所闻的诗与礼**

《論語》 · [维基文库《論語》〈季氏第十六〉十六之十三（16.13，修订号 11118099）](<https://zh.wikisource.org/w/index.php?oldid=11118099#十六之十三>)

> 『不學《詩》，無以言。』鯉退而學《詩》。他日，又獨立，鯉趨而過庭。曰：『學禮乎？』對曰：『未也。』『不學禮，無以立！』

陈亢问伯鱼有无异闻，伯鱼答「未也」。再叙两次过庭，父亲问过学《诗》没有、学礼没有，他又各答「未也」。两回受教后都退而学之。伯鱼自己数「聞斯二者」，陈亢却说「問一得三」，另从这段叙述听出「君子之遠其子」。

**形式逻辑**　两项必要条件

P 学《诗》 · L 学礼 · S 有以言 · T 有以立

~~~text
∀ (P L S T : Prop), (¬ P ⟶ ¬ S) ⟶ (¬ L ⟶ ¬ T) ⟶ ((S ⟶ P) ∧ (T ⟶ L) ∧ (S ∧ T ⟶ P
∧ L))
~~~

**回译**　若不学《诗》便无以言，不学礼便无以立，则有以言须学《诗》，有以立须学礼，两者都有所凭便须兼学诗礼。

**范围与前提**　只取伯鱼转述的两句庭训。「言」与「立」指这里所教的言说与立身之能。沿用季路问事鬼神、问死一条的必要条件推法，依经典反证。退而学习之后的成效另论。

调用　[LYU-021 · 季路问事鬼神与问死](#lyu-021)

[Lean 4 · courtInstruction](../../corpus/chapters/Analects.lean#L329-L334)　Classical.choice, Quot.sound, propext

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

**就性相近，就习相远**

《論語》 · [维基文库《論語》〈陽貨第十七〉十七之二（17.2，修订号 1075085）](<https://zh.wikisource.org/w/index.php?oldid=1075085#十七之二>)

> 性相近也，習相遠也。

两处「相」都指人与人相较。选同一对人，先看就性而言怎样相近，再看就习而言怎样相远。相远至少已经说到习有差别，至于两人的性，原话仍用「近」字。

**形式逻辑**　两种关系

P 人 · a、b 所比的两人 · N 性的表现 · H 习的表现 · n 各人的性 · h 各人的习 · near 就性说的近 · far 就习说的远

~~~text
∀ (P N H : 𝒰) (n : P ⟶ N) (h : P ⟶ H) (near : N ⟶ N ⟶ Prop) (far : H ⟶ H ⟶ Prop)
(a b : P), near(n(a),n(b)) ⟶ far(h(a),h(b)) ⟶ (∀ x, ¬ far(x,x)) ⟶
(near(n(a),n(b)) ∧ h(a) ≠ h(b))
~~~

**回译**　若两人就性相近，就习相远，同一项习又不至于与自身相远，那么这两人就性相近，而各自的习确有不同。

**范围与前提**　把「相」读作两人间的比较。性与习各按自己的关系来比。这里只用相远意味着有别这一点，未设共同的量尺，也未排出两人在性与习上的高下。

[Lean 4 · natureAndPractice](../../corpus/chapters/Analects.lean#L337-L345)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem natureAndPractice (P N H : Type) (n : P → N) (h : P → H)
    (near : N → N → Prop) (far : H → H → Prop) (a b : P)
    (byNature : near (n a) (n b)) (byPractice : far (h a) (h b))
    (apart : ∀ x, ¬ far x x) :
    near (n a) (n b) ∧ h a ≠ h b := by
  refine ⟨byNature, ?_⟩
  intro e
  rw [e] at byPractice
  exact apart _ byPractice
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-034

**孔子给仲由讲六言六蔽**

《論語》 · [维基文库《論語》〈陽貨第十七〉十七之八（17.8，修订号 1075085）](<https://zh.wikisource.org/w/index.php?oldid=1075085#十七之八>)

> 好仁不好學，其蔽也愚；好知不好學，其蔽也蕩；好信不好學，其蔽也賊；好直不好學，其蔽也絞；好勇不好學，其蔽也亂；好剛不好學，其蔽也狂。

孔子先问由听过六言六蔽没有。由答「未也」，孔子叫他坐下，逐项说到所好、不好学以及相应的蔽。好直的蔽是绞，好勇的蔽是乱。〈泰伯〉八之二也说到绞与乱，那里说的是直、勇而无礼。

**形式逻辑**　六项合读

Fin 6 依次记仁、知、信、直、勇、刚 · V 好此项 · H 好学 · B 六项相应之蔽，依次为愚、荡、贼、绞、乱、狂

~~~text
∀ (V B : Fin 6 ⟶ Prop) (H : Prop), (((∀ i, V(i) ∧ ¬ H ⟶ B(i)) ↔ (¬ H ⟶ ∀ i, V(i)
⟶ B(i))) ∧ ((∀ i, V(i) ∧ ¬ H ⟶ B(i)) ⟶ (∃ i, V(i) ∧ ¬ B(i)) ⟶ H))
~~~

**回译**　好仁、知、信、直、勇、刚而不好学，分别有六种偏蔽。总起来说，若不好学，六项中每有所好，便有相应的偏蔽。分说与总说可以互推。在这些条件下，只要有一项确有所好又确无相应的偏蔽，便可推出好学。

**范围与前提**　各项所好都与相应的偏蔽配对。「其蔽也」取严格后果，最后一步用经典反证。若只读作易有此失，便不能由一项无失回推好学。

[Lean 4 · sixObscurations](../../corpus/chapters/Analects.lean#L348-L353)　Classical.choice, Quot.sound, propext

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

**微子、箕子、比干与「殷有三仁」**

《論語》 · [维基文库《論語》〈微子第十八〉十八之一（18.1，修订号 1311661）](<https://zh.wikisource.org/w/index.php?oldid=1311661#十八之一>)

> 微子去之，箕子爲之奴，比干諫而死。孔子曰：「殷有三仁焉。」

「孔子曰」以前，先记微子去，箕子为奴，比干进谏而死。说到比干，短短一句中连死前所为也记了下来。孔子说「殷有三仁焉」，正可把这三句各记其事的人一并数入。

**形式逻辑**　记事与总评

P 人 · w 微子 · j 箕子 · b 比干 · R 孔子许其仁 · L 去 · S 为奴 · D 谏而死

~~~text
∀ (P : 𝒰) (w j b : P) (R L S D : P ⟶ Prop), (w ≠ j ∧ w ≠ b ∧ j ≠ b) ⟶ (L(w) ∧
S(j) ∧ D(b)) ⟶ (R(w) ∧ R(j) ∧ R(b)) ⟶ (∃ x y z, (x ≠ y ∧ x ≠ z ∧ y ≠ z) ∧ (R(x)
∧ L(x)) ∧ (R(y) ∧ S(y)) ∧ (R(z) ∧ D(z)))
~~~

**回译**　若三人各是不同的人，微子离去、箕子为奴、比干谏死，孔子又都许其仁，则有三位彼此不同的仁者，其中一人离去，一人为奴，一人谏而死。

**范围与前提**　把孔子总评中的三人指回前文所记的三人。各项按经文所记的行迹或遭际分别表述，仍容一人有不止一件事。结论只计在此举出的三人。

[Lean 4 · threeRenOfYin](../../corpus/chapters/Analects.lean#L356-L362)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem threeRenOfYin (P : Type) (w j b : P) (R L S D : P → Prop)
    (distinct : w ≠ j ∧ w ≠ b ∧ j ≠ b)
    (account : L w ∧ S j ∧ D b)
    (judgment : R w ∧ R j ∧ R b) :
    ∃ x y z, (x ≠ y ∧ x ≠ z ∧ y ≠ z) ∧ (R x ∧ L x) ∧ (R y ∧ S y) ∧ (R z ∧ D z) := by
  exact ⟨w, j, b, distinct, ⟨judgment.1, account.1⟩,
         ⟨judgment.2.1, account.2.1⟩, ⟨judgment.2.2, account.2.2⟩⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-036

**子路论长幼之节与君子之仕**

《論語》 · [维基文库《論語》〈微子第十八〉十八之七（18.7，修订号 1311661）](<https://zh.wikisource.org/w/index.php?oldid=1311661#十八之七>)

> 君子之仕也，行其義也。道之不行，已知之矣。

荷蓧丈人留子路宿，杀鸡为黍，又让两个儿子出来相见。次日子路奉孔子之命回访，到时丈人已走。下文标「子路曰」。子路先说「不仕無義」，继而由长幼之节不可废推到君臣之义不可废。说到「行其義」，行义的是出仕的君子。说到「道之不行」，不能通行于世的是道。

**形式逻辑**　由待客说到出仕

L 长幼之节不可废 · D 君臣之义不可废 · I 尽君臣之义 · S 君子出仕 · Y 出仕为行义 · K 已知「道之不行」

~~~text
∀ (L D I S Y K : Prop), L ⟶ (L ⟶ D) ⟶ (¬ S ⟶ ¬ I) ⟶ (S ⟶ Y) ⟶ K ⟶ (D ∧ K ∧ (I ⟶
S ∧ Y))
~~~

**回译**　若长幼之节不可废，并依子路之意由此推及君臣之义，又取不仕便不能尽君臣之义、君子出仕为的是行义，且已知此时道不能通行于世，那么虽已知「道之不行」，君臣之义仍不可废。君子若尽这层义，便须出仕，出仕又以行义为旨。

**范围与前提**　将「不仕無義」限于子路在此所说的君臣之义，由不仕则无义反推尽此义须仕，用经典逻辑。由长幼之节类推君臣之义，依子路的反问。末句的「已知」与君子出仕的宗旨分别列出。

[Lean 4 · dutiesAndService](../../corpus/chapters/Analects.lean#L365-L372)　Classical.choice, Quot.sound, propext

<details>
<summary>查看完整证明</summary>

~~~lean
theorem dutiesAndService (L D I S Y K : Prop)
    (elders : L) (analogy : L → D) (withdrawal : ¬ S → ¬ I)
    (aim : S → Y) (known : K) :
    D ∧ K ∧ (I → S ∧ Y) := by
  refine ⟨analogy elders, known, ?_⟩
  intro i
  have s : S := Classical.byContradiction fun n => withdrawal n i
  exact ⟨s, aim s⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-037

**子夏论日知与月无忘**

《論語》 · [维基文库《論語》〈子張第十九〉十九之五（19.5，修订号 1075051）](<https://zh.wikisource.org/w/index.php?oldid=1075051#十九之五>)

> 日知其所亡，月無忘其所能，可謂好學也已矣。

「日知其所亡」的亡读作无。「月無忘其所能」的忘才指遗忘。日日有原先所无的新知，每天所知可以各不相同。按月回看，还得把已经会的逐件算进来。子夏把这两层合说，许为好学。

**形式逻辑**　时间与量词

D 日 · M 月 · X 所学的事 · G 这天新知 · C 这个月回看时原已掌握 · R 回看时仍记得 · L 可称好学

~~~text
∀ (D M X : 𝒰) (G : D ⟶ X ⟶ Prop) (C R : M ⟶ X ⟶ Prop) (L : Prop), ((∀ d, ∃ x,
G(d,x)) ⟶ (∀ m x, C(m,x) ⟶ R(m,x)) ⟶ L) ⟶ (∀ d, ∃ x, G(d,x)) ⟶ (¬ ∃ m x, C(m,x)
∧ ¬ R(m,x)) ⟶ (L)
~~~

**回译**　若逐日有新知、逐月记住所能就可称好学，而每天确有新知，又没有哪一个月曾把原已掌握的某件事忘了，那么就可以称为好学。

**范围与前提**　日、月限于所论时段。所能按原已掌握的范围取，遗忘的也在回看之列。「忘」取作未记得。由没有遗漏推出逐项记得，依经典逻辑。

[Lean 4 · dailyAndMonthly](../../corpus/chapters/Analects.lean#L375-L382)　Classical.choice, Quot.sound, propext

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

**子夏说信而后劳民、信而后谏**

《論語》 · [维基文库《論語》〈子張第十九〉十九之十（19.10，修订号 1075051）](<https://zh.wikisource.org/w/index.php?oldid=1075051#十九之十>)

> 君子信而後勞其民，未信則以爲厲己也。信而後諫，未信則以爲謗己也。

「信而後」一回接劳其民，一回接谏。「未信則以爲」之后虽都有一个「己」，以为主事者在苦自己的是百姓，以为进谏的人在毁谤自己的则是听谏者。两次都要看行事以前是否已经取信于对方。

**形式逻辑**　信任的对象与行动的先后

Fin 2 依次为劳民、进谏 · P 承受者 · recipient 各次的百姓、听谏者 · trust 行事前已取信于这次的承受者 · O 做到信而后行 · A 已经行事 · J 对方分别以为厉己、谤己

~~~text
∀ (P : 𝒰) (recipient : Fin 2 ⟶ P) (trust : P ⟶ Fin 2 ⟶ Prop) (O A : Fin 2 ⟶
Prop) (J : P ⟶ Fin 2 ⟶ Prop), (∀ i, O(i) ⟶ trust(recipient(i),i)) ⟶ (∀ i, A(i) ⟶
¬ trust(recipient(i),i) ⟶ J(recipient(i),i)) ⟶ (∀ i, A(i) ⟶ ¬
trust(recipient(i),i) ⟶ ¬ O(i) ∧ J(recipient(i),i))
~~~

**回译**　若做到信而后行须先取信于相应的承受者，已有行动却未先取信又会使对方有相应的看法，那么未信便劳民，既未遵守先后之序，百姓又以为是在苦自己。未信便进谏，也未遵守先后之序，听谏者又以为是在谤自己。

**范围与前提**　把「信」读作行事者已为对方所信。把「未信則」按已行其事且事先未取信的严格条件读。两个「以爲」只记对方怎样看这件事。

[Lean 4 · priorTrust](../../corpus/chapters/Analects.lean#L385-L391)　无公理依赖

<details>
<summary>查看完整证明</summary>

~~~lean
theorem priorTrust (P : Type) (recipient : Fin 2 → P) (trust : P → Fin 2 → Prop)
    (O A : Fin 2 → Prop) (J : P → Fin 2 → Prop)
    (order : ∀ i, O i → trust (recipient i) i)
    (reaction : ∀ i, A i → ¬ trust (recipient i) i → J (recipient i) i) :
    ∀ i, A i → ¬ trust (recipient i) i → ¬ O i ∧ J (recipient i) i := by
  intro i a n
  exact ⟨fun o => n (order i o), reaction i a n⟩
~~~

</details>

[篇章目录](#目录) · [中国哲学导读](../CHINESE.md)

## LYU-039

**子张问从政与「不教而殺」**

《論語》 · [维基文库《論語》〈堯曰第二十〉二十之二（20.2，修订号 2175814）](<https://zh.wikisource.org/w/index.php?oldid=2175814#二十之二>)

> 不教而殺謂之虐

子张问从政，孔子答尊五美、屏四恶。待子张追问何谓四恶，第一件就是「不教而殺謂之虐」。下两件也讲行动的先后，先前未戒，后来却要求成效，发令迟缓，限期却催得紧。

**形式逻辑**　屏四恶中的一项要求

X 施政事例 · T 事先已教 · K 杀 · C 虐 · F 屏四恶

~~~text
∀ (X : 𝒰) (T K C : X ⟶ Prop) (F : Prop), (∀ x, ¬ T(x) ∧ K(x) ⟶ C(x)) ⟶ (F ⟶ ∀ x,
¬ C(x)) ⟶ (F ⟶ ∀ x, K(x) ⟶ T(x))
~~~

**回译**　若不教而杀归为虐，屏四恶又要求在每件事上排除虐，则凡已做到屏四恶，遇有行杀就须先有教导。

**范围与前提**　「教」取作先前已就该事有所教导。依经典反证取得行杀须先教这一项必要条件。子张所问从政，还须回到五美、四恶全段来读。

[Lean 4 · instructionAndPunishment](../../corpus/chapters/Analects.lean#L394-L399)　Classical.choice, Quot.sound, propext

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

**知命、知礼与知言**

《論語》 · [维基文库《論語》〈堯曰第二十〉二十之三（20.3，修订号 2175814）](<https://zh.wikisource.org/w/index.php?oldid=2175814#二十之三>)

> 不知命，無以爲君子也；不知禮，無以立也；不知言，無以知人也。

篇末三句「無以」各有所接，命关乎为君子，礼关乎立身，言关乎知人。〈季氏〉十六之十三伯鱼所述的庭训也说立，一处说学礼，另一处说知礼。两处合读，立身所须做的事就多说出了一项。

**形式逻辑**　跨章合读

M 知命 · J 有以为君子 · R 知礼 · T 有以立 · W 知言 · K 有以知人 · L 学礼

~~~text
∀ (M J R T W K L : Prop), (¬ M ⟶ ¬ J) ⟶ (¬ R ⟶ ¬ T) ⟶ (¬ W ⟶ ¬ K) ⟶ (¬ L ⟶ ¬ T)
⟶ ((J ⟶ M) ∧ (T ⟶ L ∧ R) ∧ (K ⟶ W))
~~~

**回译**　若不知命便无以为君子，不知礼便无以立，不知言便无以知人，又依伯鱼所述不学礼便无以立，则有以为君子须知命，有以立须学礼而且知礼，有以知人须知言。

**范围与前提**　第四个前提出自伯鱼复述的父教。将两处「立」同读作有以立身。学礼与知礼分别作为必要条件。证明沿用季路问事鬼神、问死一条的推法。

调用　[LYU-021 · 季路问事鬼神与问死](#lyu-021)

[Lean 4 · learningAndKnowingRites](../../corpus/chapters/Analects.lean#L402-L410)　Classical.choice, Quot.sound, propext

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
