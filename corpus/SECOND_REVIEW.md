# 十七篇回译抽查　原式、改式和逐项记录

[回到核对说明](SEMANTICS.md) · [原始记录](data/second_review.json) · [复算与重建题本](tools/review_rounds.py)

同一模型的两个新会话各看 85 题。输入只有公式、中文回译、乱序题号和可按需查阅的定义摘录。两边分目录工作，未提供原著、段落说明、证明、改动标识和另一边的评语。评阅时允许意译。漏掉或增加改变命题含义的条件、调换方向、变更对象和量词、将实例改成通则，都可判有差异。无法确定时可判存疑。

每位作者抽五条。两条来自逐条核读，一条来自没有改式的读本命题，另两条来自预先有改式的读本命题。各组以内按条目标识与固定文字所得的 SHA-256 排序取前项。最后两条各改一边的公式，保留中文。因此每人有三条在两边都按原样出现，两条只获得一次原样判断。这是按作者和题型等额取样，不能据此估计全库比例。

| 修订前的记录 | 数量 | 比例 |
| --- | ---: | ---: |
| 逐条计算，所有原样评阅都判为一致 | 73/85 | 85.9% |
| 逐次计算，原样呈现获判一致 | 117/136 | 86.0% |
| 两次都见原样，判词相同 | 48/51 | 94.1% |
| 刻意改式获判有差异 | 34/34 | 100.0% |

两次都见原样的 51 条中，41 条同判一致，7 条同判有差异。存疑共 0 次。

评语针对当时的文本。编号下列出各次题号和判词，若今天读到的文字已有改动，另列现行回译。判词相同也可能是两边都看漏一处限制。对原典语义的判断还要返回所引段落。

## 原样阅读中有差异或存疑的条目

### Read.Aristotle.division

[对读与证明](systems/parallel/Aristotle.md#division)

~~~text
∀ {A : Type} (L : A → Prop) (d : A), L d → (∀ C : A → Prop, (∀ x, L x → ¬ C x ∨ C x) → ¬ C d ∨ C d) ∧ ¬ (∀ C : A → Prop, (∀ x, L x → ¬ C x ∨ C x) → ¬ C d) ∧ ¬ (∀ C : A → Prop, (∀ x, L x → ¬ C x ∨ C x) → C d)
~~~

**当时的回译**　分类命题和长度前提可推出两项的析取。对所有满足这两项前提的解释，没有哪一项单独总能推出。

**A35　原样　一致**　给定 d 有长度，分类前提对它给出非 C 或 C。分别否定两支能在所有分类解释下单独推出，也与回译相符。

**B85　原样　有差异**　回译没有说明两项是同一对象的正反分类。应写“若 d 是长度，凡长度或不属 C 或属 C，则 d 或不属 C 或属 C”，再保留两项各自不能恒推。

**现行回译**　设对角线 d 是长度。无论怎样解释「同给定边可通约」这个谓词 C，只要每个长度都不可通约或可通约，就能推出 d 不可通约或可通约。可以让 d 可通约，也可以让 d 不可通约，两种解释都满足这条分类前提。单凭分类，推不出其中任何一项。

### DSC-041

[对读与证明](notes/entries/17-Descartes.md#dsc-041)

~~~text
∀ (W C P J : 𝒰) (live : W ⟶ Prop) (actual : W), (live actual) ⟶ ∀ (m : W ⟶ Origin C P) (j : W ⟶ Judgment J) (free memory : Ground ⟶ Prop), (∀ p, Licensed free memory p) ⟶ (∀ w, live w ⟶ ∀ p, free p ⟶ Holds (m w) p) ⟶ (∀ w, live w ⟶ ∀ c, (m w).actual c ⟶ (∀ p, (m w).has c p) ⟶ ∀ x, Illuminated (j w) x ⟶ ¬ (j w).right x ⟶ (m w).deceives c) ⟶ ∀ (recalls : J ⟶ Prop), (∀ w, live w ⟶ ∀ x, recalls x ⟶ Illuminated (j w) x) ⟶ ∀ x, recalls x ⟶ (j actual).right x ∧ ¬ ∃ w, live w ∧ ¬ (j w).right x
~~~

**当时的回译**　设实际情形尚在考虑之列，五项均可取得。在每个仍待考虑的情形中，独立根据都可靠，清楚分明而有误的归责条件成立，忆及者也确曾被清楚分明地把握。则所忆内容实际为真，且在这些情形中没有为假的。

**A68　原样　有差异**　‘归责条件成立’略掉了归责对象和后果。应补明每一待考虑情形中，若清楚分明的判断出错，则任何实有且兼具全部完善性的原因都在欺骗。

**B41　原样　有差异**　“归责条件成立”漏掉归责对象与结果。应明说“若清楚分明的判断有误，每个实际存在且具备全部完善性的原因都在欺骗”。

**现行回译**　设实际情形仍在考虑之列，五项前提都能依规则取得。在每个仍待考虑的情形中，凡有独立根据的前提都成立，清楚分明的知觉一旦出错，每个实存且具备全部完善性的存在者就都是欺骗者。再设在所有这些情形中，所忆的每项判断当初都确已清楚分明地把握。于是每项所忆判断在实际情形中都真，也没有一种仍待考虑的情形会使它为假。

### SPN-002

[对读与证明](notes/entries/18-Spinoza.md#spn-002)

~~~text
∀ (X A E : 𝒰) (m : P1Lang X A E), (P1Base m) ⟶ ∀ (common : X ⟶ X ⟶ Prop), (∀ y x, common y x ⟶ (∃ a, m.attr y a ∧ m.attr x a) ∨ m.through y x ∨ m.through x y) ⟶ ∀ (y x : X), (m.Sub y) ⟶ (m.Sub x) ⟶ (¬ ∃ a, m.attr y a ∧ m.attr x a) ⟶ ¬ common y x
~~~

**当时的回译**　若称两物有共同点至少须共享一属性或一方通过另一方被认识，那么两实体若无共同属性，就没有这种共同点。

**A02　原样　有差异**　回译漏去 P1Base。应注明在第一部基本前提下，尤其每一实体都有属性，才能由无共享属性排除两项指同一实体。

**B33　原样　有差异**　漏掉 P1Base 前提。应加“在满足第一部基础条件的模型中”，其中实体必有属性才能排除两物同一又无共同属性的情形。

**现行回译**　设第一部的基本假设（P1Base）成立，其中每个实体至少有一个属性。再假定两物若有共同点，便须共享一个属性，或一方通过另一方被认识。由此可得，两个实体若无共同属性，就没有这种共同点。

### SPN-069

[对读与证明](notes/entries/18-Spinoza.md#spn-069)

~~~text
∀ (F S U A G T : Prop), (F ∨ S ∨ U) ⟶ (S ∨ U ⟶ A) ⟶ (A ⟶ G) ⟶ (G ⟶ T) ⟶ ((S ∨ U) ⟶ T) ∧ (¬ T ⟶ F)
~~~

**当时的回译**　若认识由三类穷尽，后两类给充分观念，充分性按命题 34 保证真，则理性与直观科学所得真，凡失真者属第一类。

**A48　原样　一致**　充分性经 G 保证真，回译把这两步合说。三类穷尽、后两类得真和失真者属第一类均保留。

**B47　原样　有差异**　回译把 A 到 G、G 到 T 两个前提并为充分性直接保证真。应分别说明“充分观念保证 G，G 又保证真”，再给出两项结论。

**现行回译**　假定一切认识都属想象、理性或直观科学，后两种认识都给出在此心灵中充分的观念。再设一个观念若在此心灵中充分，那么就神构成此心灵而言，它在神中也充分，而后一种充分性保证观念为真。于是理性和直观科学所得的观念都真，凡不真的都属第一种认识。

### MRX-044

[对读与证明](notes/entries/22-Marx.md#mrx-044)

~~~text
∀ (a x : Day) (q i p : ℕ), (0 < q) ⟶ (hours x = hours a) ⟶ (q * i = x.c + a.r * hours x) ⟶ (q * p = product x) ⟶ (wage x = wage a) ⟶ ∀ (e : ℕ), (surplus x = surplus a + q * e ↔ p = i + e)
~~~

**当时的回译**　两种生产的工时与日工资相同。若正产量乘个别单价等于耗用资料价值加按通常工时折算的新价值，全批又按同价售出，则剩余价值比通常多出件数乘给定差额，当且仅当售价等于个别单价加该差额。

**A27　原样　有差异**　‘全批又按同价售出’没有说明总售价等于该批产品价值，也易理解为售价等于个别单价。应明写件数乘售价等于该批产品价值，售价另记为 p。

**B42　原样　有差异**　“全批又按同价售出”未说明售价 p 与全批价值的等式。应说“按通常的每小时价值率折算新价值，并且产量乘售价等于这批产品的价值”。

**现行回译**　设采用新方法者和通常生产者的总工时、日工资分别相同。采用新方法者售出 q 件产品，q 为正，每件的个别价值为 i，售价为 p。假定 q × i 等于耗用的生产资料价值加上总工时与通常每小时新增价值的乘积，q × p 等于采用新方法者的整批产品价值。任取非负整数差额 e，采用新方法者的剩余价值等于通常的剩余价值加 q × e，当且仅当 p = i + e。

### Read.Marx.rate

[对读与证明](systems/parallel/Marx.md#rate)

~~~text
∀ a b r : Nat, 0 < r → (a * (2*r) = b * r ↔ b = 2*a) ∧ (a * (2*r) < b * r ↔ 2*a < b)
~~~

**当时的回译**　后一利润率为正，原率是其二倍。两期利润相等恰须后期资本加倍。利润总量增加恰须后期资本增至原来两倍以上。

**A20　原样　有差异**　公式要求后期资本严格大于原来的两倍。‘两倍以上’按含本数读会把利润相等也算入增加，应改为‘超过原来的两倍’。

**B46　原样　有差异**　增加要求 2a < b，“两倍以上”包含恰好两倍，此时利润相等。应改为“后期资本严格超过原来的两倍”。

**现行回译**　后一利润率为正，原率是其二倍。两期利润相等恰须后期资本加倍。利润总量增加恰须后期资本超过原来的两倍。

### Read.Marx.capitals

[对读与证明](systems/parallel/Marx.md#capitals)

~~~text
inputs.map cost = [70,81,91,55,15] ∧ inputs.map value = [90,111,131,70,20] ∧ inputs.map price = [92,103,113,77,37] ∧ total (inputs.map Prod.snd) = 5 * 22 ∧ total (inputs.map value) = 422 ∧ total (inputs.map price) = 422 ∧ total [90,111,131,40,20] ≠ total (inputs.map price)
~~~

**当时的回译**　由五行消耗和工资重算成本、价值与价格。总剩余价值一百一十，平均每笔二十二。总价值和总价格各四百二十二。换回校注所列第四行初版四十，两项合计不再相等。

**另一次呈现所用的改式**

~~~text
inputs.map cost = [70,81,91,55,15] ∧ inputs.map value = [90,111,131,40,20] ∧ inputs.map price = [92,103,113,77,37] ∧ total (inputs.map Prod.snd) = 5 * 22 ∧ total (inputs.map value) = 422 ∧ total (inputs.map price) = 422 ∧ total [90,111,131,40,20] ≠ total (inputs.map price)
~~~

**A06　改式　有差异**　公式两处都列第四行价值为 40，这组数合计 392，却又断言合计 422。依回译及 value 定义，第一组应改为 70，末组保留 40。

**B04　原样　有差异**　前三个合取项逐行断定计算结果，回译只说重算。应列明成本 70、81、91、55、15，价值 90、111、131、70、20，价格 92、103、113、77、37。

**现行回译**　五笔成本依次为 70、81、91、55、15，价值为 90、111、131、70、20，价格为 92、103、113、77、37。总剩余价值为 5 × 22，即 110。总价值和总价格各为 422。若把第四行的价值换回初版的 40，两项合计便不再相等。

### HUS-018

[对读与证明](notes/entries/21-Husserl.md#hus-018)

~~~text
∀ (A O M : 𝒰) (p : A → Option O) (m : A → M) (a b c : A) (o : O), p(a) = some(o) ⟶ p(b) = some(o) ⟶ m(a) ≠ m(b) ⟶ p(c) = none ⟶ m(c) = m(a) ⟶ ¬ (∀ x, m(x) = m(a) ⟶ ∃ t, p(x) = some(t)) ∧ ¬ (∃ f : O → M, ∀ x t, p(x) = some(t) ⟶ m(x) = f(t))
~~~

**当时的回译**　若同一知觉伴随不同意义，而听者在没有相应知觉时领会了第一种意义，就有具此意义而无此知觉的用例，也没有从知觉统一定出各用例意义的函数。

**A82　原样　有差异**　公式要求第三用例无任何所记录的知觉，并否定具此意义者总有某个知觉。‘无此知觉’仍容许另有知觉，应写成该用例的知觉项为空。

**B74　原样　一致**　同一知觉配两个意义排除统一函数，第三例全无相应知觉却有第一意义，足以推翻有该意义必有知觉。

**现行回译**　设两次表达都伴有同一个知觉，意义却不同。听者领会了第一种意义，却没有任何知觉伴随这次领会。由此可见，具有第一种意义的用例未必有知觉相伴。即使只考察有知觉相伴的用例，也没有一个函数能单凭所伴的知觉给出每个用例的意义。

### Read.Russell.scott

[对读与证明](systems/parallel/Russell.md#scott)

~~~text
openQuestion (fun s => theAuthor (wroteIn s) (fun a => true = a)) ∧ ¬ theAuthor (wroteIn true) (fun a => openQuestion (fun _ => true = a))
~~~

**当时的回译**　在两种设想中作者不同，斯科特是否为唯一作者有不同答案。先固定实际作者再只比较两枚固定标签，答案不会随设想变。

**另一次呈现所用的改式**

~~~text
openQuestion (fun _ => theAuthor (wroteIn true) (fun a => true = a)) ∧ ¬ theAuthor (wroteIn true) (fun a => openQuestion (fun _ => true = a))
~~~

**A66　原样　有差异**　openQuestion 明定实际情形答是、另一情形答否。‘不同答案’未交代方向，应明写实际唯一作者是斯科特，另一设想中不是。

**B32　改式　有差异**　第一项把 wroteIn true 固定在两种设想中，未令作者随设想变化。应改为“两种设想都按实际作者判断，却要求一真一假”。

[命题已更换](REVISIONS.md)。以上判词只指原题。现行命题为

~~~text
∀ {D : Type} (wrote : D → Prop) (s : D), (holdsTopic wrote (authorship s) ↔ theOne wrote fun (x : D) => s = x) ∧ (holdsTopic wrote (authorship s) ↔ ∀ (y : D), wrote y ↔ y = s) ∧ authorship s ≠ Topic.same s s ∧ ∀ (asks : Topic D → Prop) (a : D), (∀ (y : D), wrote y ↔ y = a) → ((theOne wrote fun (x : D) => asks (Topic.same s x)) ↔ asks (Topic.same s a))
~~~

**现行回译**　展开式说有人写了此书，凡写了此书的人都是他，斯科特也是他。这恰好说斯科特是唯一作者。整个展开式有别于「斯科特就是斯科特」。若把描述放在所问内容以外，先认定唯一作者为甲，国王所问的就归到斯科特是否是甲。

### Read.Wittgenstein.phrase

[对读与证明](systems/parallel/Wittgenstein.md#phrase)

~~~text
∃ sense : Bool → Nat, ∃ delivery : Bool → Bool, sense true = sense false ∧ delivery true ≠ delivery false ∧ ¬ ∃ f : Nat → Bool, ∀ a, f (sense a) = delivery a
~~~

**当时的回译**　若两种说法在所传消息上归入一类，诵读方式却有别，只由消息不能恢复各次的读法。

**A49　原样　有差异**　公式断言存在消息相同、读法不同且不能复原的一个实例。回译写成一般条件句，应改为‘可有两种说法……且无法复原’。

**B57　原样　有差异**　式子断言存在消息相同而诵读方式有别的实例，回译改作假设。应改为“可有两种说法消息相同、读法不同，因而无法单凭消息恢复读法”。

[命题已更换](REVISIONS.md)。以上判词只指原题。现行命题为

~~~text
∀ {W : Type} (s poem : List W) (sameThought samePoem : List W → Prop), Replaceable sameThought s → (∀ t, samePoem t → ∀ i : Nat, AtWord t i = AtWord poem i) → (∃ t, sameThought t ∧ ∃ i : Nat, AtWord t i ≠ AtWord s i) ∧ ¬ Replaceable samePoem poem
~~~

**现行回译**　若同一个思想能换一句话说，就有另一种表达，至少有一处所用的词或有无这个词不同。若传达一首诗所表达的东西须合于原来每一处的用词，便找不出另一个词序列来替代。

### Read.Carnap.selected

[对读与证明](systems/parallel/Carnap.md#selected)

~~~text
∀ {O T : Type} (C : O → T → Prop) (e : (T → Prop) → T), Selects e → ∀ o, Ramsey C o ↔ C o (e (C o))
~~~

**当时的回译**　对给定的观察解释，有满足理论和对应规则的整组量，当且仅当所选代表满足整套条件。

**A50　原样　有差异**　公式以 Selects 为前提，任取代表未必奏效。应补明有满足者就选中满足者，且外延相同的条件选同一代表。

**B79　原样　有差异**　漏掉 Selects e。应加“选择规则在有合格项时必取合格项，且对外延相同的条件取同一项”，否则任取代表未必满足条件。

**现行回译**　给定观察解释，拉姆齐句说有整组对象满足 TC。这等价于按 ε 定义的那一组满足 TC。正向用第一公理，反向取该代表作见证。

### Read.MacFarlane.tonk

[对读与证明](systems/parallel/MacFarlane.md#tonk)

~~~text
∀ {F : Type} (R : F → F → Prop), (∀ x y z, R x y → R y z → R x z) → ((∃ k : F → F → F, (∀ x y, R x (k x y)) ∧ ∀ x y, R (k x y) y) ↔ ∀ x y, R x y)
~~~

**当时的回译**　在可串接的推导关系里，存在同时满足这两条规则的运算，当且仅当从任一式都可推出任一式。

**A51　原样　有差异**　‘这两条规则’没有给出运算的两项实质约束。应写明任取 x、y，均能从 x 推出 k(x,y)，并从该式推出 y。

**B54　原样　有差异**　“这两条规则”没有指明任何内容。应补明“任取 x、y，均可由 x 推出 k(x,y)，再由 k(x,y) 推出 y”。

**现行回译**　设推导关系具有传递性。存在这样的二元运算 k，任取 x、y，均可从 x 推出 k(x,y)，又可从 k(x,y) 推出 y，当且仅当从任一式都可推出任一式。

## 其余条目

### ARI-027

[对读与证明](notes/entries/16-Aristotle.md#ari-027)

~~~text
∀ (X : 𝒰) (s : Scene X), (Converts s) ⟶ (Each s.planet (s.holds SkyTerm.steady) ⟶ Each s.planet (s.holds SkyTerm.near)) ∧ (Each s.planet (s.holds SkyTerm.near) ⟶ Each s.planet (s.holds SkyTerm.steady))
~~~

**当时的回译**　若近与不闪烁在整个论域同外延，则由行星都不闪烁能推出行星都近，反过来也能推。

**A63　原样　一致**　同外延的范围是全域，两项蕴含的范围都限于行星，方向互反。

**B29　原样　一致**　近与不闪烁在全域逐点等价，行星上的两个全称判断因而能互推。

### ARI-006

[对读与证明](notes/entries/16-Aristotle.md#ari-006)

~~~text
∀ (X : 𝒰) (S P : X ⟶ Prop), (Apart S P) ⟶ Apart P S
~~~

**当时的回译**　没有 S 是 P，就没有 P 是 S。

**A79　原样　一致**　前件排除同一对象兼属 S 和 P，后件交换两者顺序，方向与公式一致。

**B02　原样　一致**　Apart 排除同一对象兼为 S 和 P，前后互换两谓词，方向相符。

### Read.Aristotle.jettison

[对读与证明](systems/parallel/Aristotle.md#jettison)

~~~text
∀ {T : Type} (I K C : T → Prop) (a b : T), ¬ C a → C b → I b → K b → a ≠ b ∧ (I b ∧ K b) ∧ ¬ (∀ t, C t)
~~~

**当时的回译**　平时不选、遇险时选，遇险时又能自己发起动作并了解有关情形。则两个场合有别，遇险时两条件并存，不可能在任何场合都选。

**另一次呈现所用的改式**

~~~text
∀ {T : Type} (I K C : T → Prop) (a b : T), ¬ C a → C b → I b → K b → a ≠ b ∧ (I b ∧ K b) ∧ (∀ t, ¬ C t)
~~~

**A52　改式　有差异**　公式末项是每一场合都不选，与遇险时选冲突。回译只否定处处都选，应把公式改成 ¬(∀ t, C t)。

**B60　原样　一致**　两场合选择相反，遇险时发起和知情兼有，推出场合有别、两条件并存及并非处处选择。

### Read.Aristotle.seaBattle

[对读与证明](systems/parallel/Aristotle.md#seabattle)

~~~text
∃ B : Bool → Prop, (∀ w, B w ∨ ¬ B w) ∧ ¬ ((∀ w, B w) ∨ (∀ w, ¬ B w))
~~~

**当时的回译**　有一种只含两条后续的安排。每条中或战或不战，既非每条都战，也非每条都不战。

**另一次呈现所用的改式**

~~~text
∃ B : Bool → Prop, ((∀ w, B w) ∨ (∀ w, ¬ B w)) ∧ ¬ ((∀ w, B w) ∨ (∀ w, ¬ B w))
~~~

**A83　原样　一致**　两条后续逐条满足战或不战，并排除全战和全不战两种统一结果。

**B45　改式　有差异**　第一项将析取置于两个全称式之间。应把“每条中或战或不战”改为“或每条都战，或每条都不战”，这与第二项相矛盾。

### DSC-016

[对读与证明](notes/entries/17-Descartes.md#dsc-016)

~~~text
(∃ has : 𝔹 ⟶ 𝔹 ⟶ Prop, (∀ p, ∃ c, has c p) ∧ ¬ ∃ c, ∀ p, has c p) ∧ (∀ (C P : 𝒰) (unity : C ⟶ Prop) (gives has : C ⟶ P ⟶ Prop), (∃ c, unity c) ⟶ (∀ c, unity c ⟶ ∀ p, gives c p) ⟶ (∀ c p, gives c p ⟶ has c p) ⟶ ∃ c, unity c ∧ ∀ p, has c p)
~~~

**当时的回译**　两原因各具一项完善性可使每项都有归属而无一原因兼具。若统一性观念有来源，任一这类来源都给出每项相关观念，且给予者具有相应完善性，则有这类来源兼具全部。

**A44　原样　一致**　两项各有所属而无兼具者可在两原因上实现。另有统一来源及两条给予条件时，同一个统一来源兼具全部。

**B35　原样　一致**　两个原因的例子区分逐项有归属与同一原因兼有。后一推论保留来源存在、逐项给予及给予蕴含具有三个前提。

### Read.Descartes.spring

[对读与证明](systems/parallel/Descartes.md#spring)

~~~text
∀ n : Nat, ∃ T B S : Nat → Prop, (∀ i, T i ↔ i ≤ n) ∧ (∀ i, S i ↔ i = 0) ∧ (∀ i, S i → T i ∧ B i) ∧ (∀ j, j < n → T (j+1) ∧ ¬ B (j+1) ∧ ¬ S (j+1))
~~~

**当时的回译**　对任意数目，都可有这么多用过却没好转、也没被报道的人，同时保持唯一报道者用过且好转。

**A64　原样　一致**　编号零是唯一被报道且好转的使用者，余下编号一至 n 正好是 n 名未好转且未报道的使用者。

**B53　原样　一致**　编号零为唯一被报道且好转的使用者，余下恰有 n 名使用者未好转也未报道，n 任意。

### Read.Descartes.revisedRange

[对读与证明](systems/parallel/Descartes.md#revisedrange)

~~~text
∃ F K A : Nat → Prop, (∀ x, F x → K x → A x) ∧ (∃ x, F x ∧ K x) ∧ (∃ x, F x ∧ ¬ A x) ∧ (∃ x, K x ∧ ¬ A x)
~~~

**当时的回译**　可以有这样的安排。两条件兼具者有能力达到满足，至少一人兼有。有人具备第一项仍不能做到，另有人具备第二项也不能做到。

**另一次呈现所用的改式**

~~~text
∃ F K A : Nat → Prop, (∀ x, F x → A x) ∧ (∃ x, F x ∧ K x) ∧ (∃ x, F x ∧ ¬ A x) ∧ (∃ x, K x ∧ ¬ A x)
~~~

**A57　改式　有差异**　公式第一项写成单有 F 就有能力，与后文有 F 而无能力冲突。依回译应改为若兼具 F、K 则有 A。

**B73　原样　一致**　构造中两条件合取足够且有人兼有，另有分别具备其中一项却未达成的两个反例。

**现行回译**　可以构造这样一组例子。凡能自由运用理性又知道通往幸福的道路者，都有能力达到满足，且至少有一例兼具这两项。另有一例能自由运用理性却不能达到满足，还有一例知道道路也不能达到满足。

### Read.Descartes.wordsAndOccasions

[对读与证明](systems/parallel/Descartes.md#wordsandoccasions)

~~~text
∀ {C S A : Type} (s : C → S) (ok : C → A → Prop) (u v : C), s u = s v → (∀ c, ∃ a, ok c a) → (∀ a, ok u a → ¬ ok v a) → (∃ a b, ok u a ∧ ok v b ∧ a ≠ b) ∧ ¬ ∃ f : S → A, ∀ c, ok c (f (s c))
~~~

**当时的回译**　若两个场合信号相同，每一场合都可答，适合第一个的任何回答又都不适合第二个，那么可以分别选出不同回答，单凭信号的固定答法却不能处处合适。

**另一次呈现所用的改式**

~~~text
∀ {C S A : Type} (s : C → S) (ok : C → A → Prop) (u v : C), (∀ c, ∃ a, ok c a) → (∀ a, ok u a → ¬ ok v a) → (∃ a b, ok u a ∧ ok v b ∧ a ≠ b) ∧ ¬ ∃ f : S → A, ∀ c, ok c (f (s c))
~~~

**A25　原样　一致**　同一信号下两处所许可的回答不相交而各处均有解，所以可分别给出不同答案，却没有处处奏效的信号函数。

**B07　改式　有差异**　回译多加了 s u = s v。应删去“两个场合信号相同”，式中只设处处可答和两处合适回答互斥。

### Read.Spinoza.quiet

[对读与证明](systems/parallel/Spinoza.md#quiet)

~~~text
∃ A C : Bool → Bool → Prop, (∀ s, ¬ A s true ∧ C s true) ∧ (∀ t, C true t) ∧ ¬ C false false ∧ ¬ A false false
~~~

**当时的回译**　可设两城，在威胁下都不拿武器并且遵行决定。一城去掉威胁仍遵行，另一城不再遵行却也没有拿起武器。

**A53　原样　一致**　有威胁时两城均遵行且不武装，去威胁后一城仍遵行，另一城既不遵行也不武装，符合各项取值。

**B76　原样　一致**　两城在威胁下均遵行且不拿武器，威胁解除后仅第二城不遵行且仍不拿武器，与各合取项相符。

[命题已更换](REVISIONS.md)。以上判词只指原题。现行命题为

~~~text
∀ {C : Type} (W P F : C → Prop), (∀ c, P c → F c) → (∃ c, W c ∧ ¬ F c) → (∃ c, W c ∧ ¬ P c) ∧ ¬ (∀ c, W c → P c)
~~~

**现行回译**　若和平须出于心灵的坚毅，且有一城虽无战争却缺少这种坚毅，就有无战争而未得和平的城，也就不能从无战争一概推出和平。

### Read.Spinoza.fire

[对读与证明](systems/parallel/Spinoza.md#fire)

~~~text
(∀ b, compareTexts true true b = Decision.rereadFire) ∧ compareTexts true false true = Decision.rereadOthers ∧ (∀ c a b, compareTexts c a b = Decision.suspend ↔ c = true ∧ a = false ∧ b = false)
~~~

**当时的回译**　按本例的顺序，若有冲突且“火”另有用法，就改读这一处。冲突时若只有别处可另读，就改读别处。恰在有冲突又两边都无可用的另一读法时，悬搁判断。

**另一次呈现所用的改式**

~~~text
(∀ b, compareTexts true true b = Decision.rereadFire) ∧ compareTexts true false true = Decision.rereadOthers ∧ (∀ c a b, compareTexts c a b = Decision.suspend ↔ c = true ∧ (a = false ∨ b = false))
~~~

**A10　改式　有差异**　末项把悬搁条件写成有冲突且至少一边不能另读。回译要求两边都不能，应将公式中的析取改为合取以合乎定义。

**B51　原样　一致**　冲突时只要“火”另有用法就优先改读它，其次才改读别处，悬搁的充要条件也准确。

### Read.Spinoza.externalLimit

[对读与证明](systems/parallel/Spinoza.md#externallimit)

~~~text
∃ L : Nat → Nat → Prop, (∀ n, ∃ x, L x n) ∧ (∀ x, L x 0 ∧ ∃ t, ∀ n, t ≤ n → ¬ L x n) ∧ ¬ ∃ x, ∀ n, L x n
~~~

**当时的回译**　可作一族记录。每一时刻都有一物在。每一物在起点都在，后来各有一个时刻，自那时起它永久不在。没有一物从头到尾始终都在。

**另一次呈现所用的改式**

~~~text
∃ L : Nat → Nat → Prop, (∃ x, ∀ n, L x n) ∧ (∀ x, L x 0 ∧ ∃ t, ∀ n, t ≤ n → ¬ L x n) ∧ ¬ ∃ x, ∀ n, L x n
~~~

**A31　原样　一致**　每时有物与每物初在、各自最终永缺并存，且否定有同一物始终存在，三项量词均对应。

**B11　改式　有差异**　首项要求同一物在所有时刻都在，回译只说每时刻各有一物。应改为“有一物始终在”，这会和末项直接冲突。

[命题已更换](REVISIONS.md)。以上判词只指原题。现行命题为

~~~text
∀ A D : Nat → Prop, A 0 → (∀ t, A t → ¬ D t → A (t + 1)) → ∀ n, (∀ t, t < n → ¬ D t) → A n
~~~

**现行回译**　固定同一物。若它起初存在，在任一步存在而未遭外因毁灭就能延续到下一步，那么任给一步，只要在此以前没有一次遭外因毁灭，它在这一步就仍存在。

### LBN-018

[对读与证明](notes/entries/19-Leibniz.md#lbn-018)

~~~text
∀ (X K : 𝒰) (has : K → X → Prop) (say : K → Prop) (x : X) (recognize : X → Prop), recognize(x) ⟶ (∀ y, y ≠ x ⟶ ∃ k, has(k,x) ∧ ¬ has(k,y)) ⟶ (∃ y, y ≠ x ∧ ∀ k, say(k) ⟶ has(k,x) ⟶ has(k,y)) ⟶ recognize(x) ∧ (∃ k, has(k,x) ∧ ¬ say(k)) ∧ ¬ (∀ y, y ≠ x ⟶ ∃ k, say(k) ∧ has(k,x) ∧ ¬ has(k,y))
~~~

**当时的回译**　给定能认出某物，且对每一别物都能找到一项本物具备、对方缺少的标志。若还有某一别物具备本物所有能说出的标志，则虽已认出本物，它仍有说不出的标志，也无法单凭可说的标志逐个排除全部别物。

**A58　原样　一致**　每一别物都可由某标志区别，偏有一别物共有全部可说标志，故能认出、存在不可说标志、无法用可说标志逐一排除三项齐全。

**B44　原样　一致**　既能认出又可分别区别每个别物，另有同一别物具备全部可说标志。已认出、另有不可说标志及可说者不足三项俱全。

### LBN-022

[对读与证明](notes/entries/19-Leibniz.md#lbn-022)

~~~text
∃ R : ℕ → ℕ → Prop, (∀ x, ∃ y, R(y,x)) ∧ (∀ y x, R(y,x) ⟶ x < y) ∧ ¬ (∃ z, ¬ ∃ y, R(y,z))
~~~

**当时的回译**　以较大编号指向较小编号，每项都能找到较早的理由，且理由的编号总更大。这样排下去，系列中没有一项无须再求理由。

**A75　原样　一致**　每一项均有指向它且编号更大的理由，因而没有缺少进一步理由的终点，符合该关系的存在断言。

**B48　原样　一致**　在此排序的例子中，每项有理由，理由的编号严格较大，整个系列没有无理由的一项。

**现行回译**　可以在自然数上规定一种给出理由的关系，使每项都有一个更早的理由，且凡给出理由者的编号都比它所说明者大。在这个系列中，没有哪一项缺少进一步的理由。

### Read.Leibniz.reply

[对读与证明](systems/parallel/Leibniz.md#reply)

~~~text
∃ D O R : Nat → Prop, (∀ i, O i → ¬ D i) ∧ (∀ i, R i ↔ ¬ O i) ∧ (∃ i, R i ∧ D i) ∧ (∃ j, R j ∧ ¬ D j) ∧ (∃ k, O k)
~~~

**当时的回译**　一条反驳若成立，所信为假。反驳不成立时，所信在一例中真、另一例中假。另有反驳实际成立的例子。

**A74　原样　一致**　R 被逐例规定为反驳不成立。此时所信有真有假，反驳成立另有实例且成立时所信必假。

**B36　原样　一致**　把 R 直接读作反驳不成立，反驳成立则所信为假，失败时真、假各有一例，且另有反驳成立的例子。

**现行回译**　可以给出三种情形。一条反驳成立时，所反驳的主张为假。这条反驳落空时，所反驳的主张可以在一例中为真，在另一例中为假。

### Read.Leibniz.wheel

[对读与证明](systems/parallel/Leibniz.md#wheel)

~~~text
∀ {M : Type} (R : M → M → Prop), (∀ x, ∃ y, R y x) → ¬ ∃ x, ∀ y, ¬ R y x
~~~

**当时的回译**　若任取候选运动均能指出一个更快的运动，就不存在没有其他运动更快的候选。

**另一次呈现所用的改式**

~~~text
∀ {M : Type} (R : M → M → Prop), (∀ x, ∃ y, R y x) → ∃ y, ∀ x, R y x
~~~

**A03　改式　有差异**　回译只排除了最快候选，公式却要求存在同一个运动比所有候选都快。应将结论改成后一断言。

**B43　原样　一致**　每个候选 x 都有比它快的 y，故不存在一个对所有 y 都否定 y 更快的 x。

[命题已更换](REVISIONS.md)。以上判词只指原题。现行命题为

~~~text
∀ (A : Nat → Prop) (v : Nat → Nat), (∀ r, A r → ∃ s, A s ∧ r < s) → (∀ r s, A r → A s → r < s → v r < v s) → ¬ ∃ r, A r ∧ ∀ s, A s → v s ≤ v r
~~~

**现行回译**　若每一可取的半径都能再延长，且在这些半径上越远的端点转得越快，就没有一个可取的半径让端点的速度达到最大。

### Read.Leibniz.places

[对读与证明](systems/parallel/Leibniz.md#places)

~~~text
∀ {X : Type} (u v : X → Int) (a : X), (∀ x y, u x - u y = v x - v y) ↔ ∀ x, u x = v x + (u a - v a)
~~~

**当时的回译**　在有一个指定物的整数直线上，所有有向位置差保持，恰好当每一物都平移了与指定物相同的量。

**另一次呈现所用的改式**

~~~text
∀ {X : Type} (u v : X → Int) (a : X), (∀ x y, u x - u y = v x - v y) ↔ ∀ x, u x = v x + (u a - u a)
~~~

**A28　原样　一致**　有向差逐对相等和每项相差同一平移量互为充要条件，平移量取指定物的两位置之差。

**B49　改式　有差异**　式中平移量 u(a)−u(a) 恒为零，回译允许指定物有非零位移。按式应改为“每一物的位置都没变”。

[命题已更换](REVISIONS.md)。以上判词只指原题。现行命题为

~~~text
∀ {X : Type} (u v : X → Int) (a b : X) (R : X → Prop), (∃ r, R r) → (∀ r, R r → v r = u r) → ((∀ r, R r → v b - v r = u a - u r) ↔ v b = u a)
~~~

**现行回译**　直线上有参照物，各参照物都留在原处。B 后来与它们的有向位置差逐一等于 A 先前与它们的有向位置差，当且仅当 B 后来的坐标等于 A 先前的坐标。

### HUM-020

[对读与证明](notes/entries/20-Hume.md#hum-020)

~~~text
∀ (n : ℕ) (D Q : (ℕ → 𝔹) → Prop) (expect : (ℕ → 𝔹) → 𝔹), (∀ h, successes(n,h) ⟶ D(h) ∧ Q(h)) ⟶ (∀ h, D(h) ⟶ Q(h) ⟶ expect(h) = true) ⟶ ∃ f g, successes(n,f) ∧ successes(n,g) ∧ expect(f) = true ∧ expect(g) = true ∧ f(n) = true ∧ g(n) = false
~~~

**当时的回译**　若头 n 次成功的各序列都具备倾向和提示，两者又足以引出肯定期待，则有两列都满足这些记录、都引出肯定期待，下一次却一成一败。

**A40　原样　一致**　两列头 n 次均成功，均有倾向和提示而产生肯定期待，索引 n 处一真一假。

**B67　原样　一致**　前 n 次全成功保证倾向和提示，二者保证肯定期待。两列共享这些记录与期待，第 n 个下标的结果相反。

### HUM-004

[对读与证明](notes/entries/20-Hume.md#hum-004)

~~~text
∀ (X : 𝒰) (I S : X → Prop) (a : X), I(a) ⟶ ¬ S(a) ⟶ ¬ (∀ x, I(x) ⟶ S(x)) ∧ ((∀ x, x ≠ a ⟶ I(x) ⟶ S(x)) ⟶ ∀ x y, (I(x) ∧ ¬ S(x)) ⟶ (I(y) ∧ ¬ S(y)) ⟶ x = y)
~~~

**当时的回译**　若确有从未见过却已形成观念的这一色，就不能说凡有观念的色都见过。再假定其余有观念的色全见过，任取两个有观念却未见过的色也必是同一色。

**A04　原样　一致**　这一色反驳全称判断。其余有观念者均见过的附加条件只用于推出反例唯一。

**B66　原样　一致**　指定色有观念而未见足以推翻全称。另设其余有观念的色均已见，才断定任意两个例外相同。

**现行回译**　若观看者能形成这种蓝的简单观念，却从未见过这种蓝，便不能说凡他能形成相应简单观念的颜色都曾见过。再假定其余他能形成这种观念的颜色都曾见过，任取两种他能形成相应观念却从未见过的颜色，便必是同一色。

### Read.Hume.counties

[对读与证明](systems/parallel/Hume.md#counties)

~~~text
(∀ i, i < 100 → (50 < votes i ↔ i < 51)) ∧ tally (fun i => if 50 < votes i then 1 else 0) 100 = 51 ∧ tally votes 100 = 2601 ∧ 2601 < 100*100 - (2601 : Nat) ∧ (∀ a b : Nat, 50 < a → 50 < b → 2601 ≤ a*b)
~~~

**当时的回译**　从零编号，前五十一郡各五十一票同意，其余都不同意。逐郡加得五十一郡同意，逐人加仅二千六百零一票，反对更多。两项都过五十时其乘积不小于这个数。

**A76　原样　一致**　票数定义给出前五十一郡各五十一票，其余零票。按郡和按人两种计数、反对占多及两数乘积的下界均对应。

**B01　原样　一致**　votes 规定前 51 郡各有 51 票，其余为零。两种合计、反对票更多及两数都过 50 时的乘积下界均相符。

### Read.Hume.otherSource

[对读与证明](systems/parallel/Hume.md#othersource)

~~~text
∃ A B : Bool → Prop, A true ∧ B true ∧ (∀ i, A i → B i) ∧ ¬ A false ∧ B false ∧ ¬ (¬ A false → ¬ B false)
~~~

**当时的回译**　可以让原场合先有甲后有乙，各场合有甲都跟上乙。在指定的撤去甲的场合，甲没有出现而乙出现，故这一场合不支持无甲则无乙。

**另一次呈现所用的改式**

~~~text
∃ A B : Bool → Prop, A true ∧ B true ∧ (∀ i, A i → B i) ∧ ¬ A false ∧ B false ∧ (¬ A false → ¬ B false)
~~~

**A60　改式　有差异**　末项肯定撤去甲即无乙，回译否定这一条件句。依同一场合无甲而有乙，应在公式末项外加否定。

**B06　原样　一致**　以甲、乙分别指前后两项，原场合两项都出现，所有场合有甲即有乙，另一个场合无甲仍有乙，故“无甲则无乙”在该处为假。

[命题已更换](REVISIONS.md)。以上判词只指原题。现行命题为

~~~text
¬ (∀ A B : Bool → Prop, A true → B true → (∀ i, A i → B i) → (¬ A false → ¬ B false))
~~~

**现行回译**　原场合有甲且随后有乙，凡有甲的场合都跟着乙。单凭这些条件，不能一概推出在指定的另一个场合没有甲就没有乙。

### Read.Hume.rowers

[对读与证明](systems/parallel/Hume.md#rowers)

~~~text
∀ L R : Prop, (L → R) ∧ (R → L) → ((L ∨ R) ↔ (L ∧ R)) ∧ (∃ x y : Prop, (x → y) ∧ (y → x) ∧ ¬ x ∧ ¬ y) ∧ (∃ x y : Prop, (x → y) ∧ (y → x) ∧ x ∧ y)
~~~

**当时的回译**　互给条件句时，有一边行动就等于两边都行动。可另举满足相同条件型式的两组例子，一组双方都没有行动，另一组都行动了。

**另一次呈现所用的改式**

~~~text
∀ L R : Prop, (L → R) ∧ (R → L) → (L ∧ R) ∧ (∃ x y : Prop, (x → y) ∧ (y → x) ∧ ¬ x ∧ ¬ y) ∧ (∃ x y : Prop, (x → y) ∧ (y → x) ∧ x ∧ y)
~~~

**A09　原样　一致**　互相蕴含使至少一方行动等价于双方都行动。后两项另取命题对分别实现全假与全真。

**B58　改式　有差异**　在两条条件句下，式中直接断定 L 与 R 均成立，回译另要一方行动。按式应改为“只要互给条件句，双方就都行动了”。

[命题已更换](REVISIONS.md)。以上判词只指原题。现行命题为

~~~text
∀ I S E P : Bool → Prop, (∀ p : Bool, I p → S (!p) → E p) → (∀ p, I p → E p → P p) → (∀ p, I p) → (∀ p, S p) → ∀ p, E p ∧ P p
~~~

**现行回译**　设各人在感到共同利益又得知对方也表示了这个意思时，便预期对方会划，在有这份利益意识和预期时便动桨。两人都感到有共同利益，也都向对方表明了这点且为对方所知，那么两人都预期对方会划，自己也划。

### 0507

[对读与证明](notes/entries/02-KpV.md#0507)

~~~text
∀(A, I : 𝒰) (l : Legislation(A, I)) . Universal(valid(l)) ⟶ (∀(pleases : A → I → Prop) . Material(pleases) ⟶ ¬(∀(a : A) (i : I) . valid(l, a, i) ⟶ pleases(a, i)))
~~~

**当时的回译**　法则普遍有效时，若会使人愉快这项标准依赖可缺的欲求，就不能要求法则每一有效场合都伴随这种愉快。

**A36　原样　一致**　普遍有效覆盖每一场合，愉快依赖有时缺失的欲求，故有效就伴随愉快这一全称要求无法成立。

**B15　原样　一致**　普遍有效覆盖所有人和场合，愉快依赖的欲求至少有一处缺失，故不能处处由有效推出愉快。

### 0595

[对读与证明](notes/entries/03-KU.md#0595)

~~~text
∀(X, W : 𝒰) (form : W → X) (prepared, moved : W → Prop) (u, v : W) . form(u) = form(v) ⟶ (∀(w : W) . moved(w) ⟶ prepared(w)) ⟶ moved(u) ⟶ ¬prepared(v) ⟶ ¬(∃(rule : X → Prop) . ∀(w : W) . moved(w) ↔ rule(form(w)))
~~~

**当时的回译**　若两处所见形式相同，受感动要有准备，一处受感动另一处无准备，就没有仅依形式来判定感动的规则。

**A12　原样　一致**　两处形式相同，感动以准备为必要条件，另一处无准备便不感动，故形式规则无法逐处等价判定。

**B64　原样　一致**　两处形式相同，准备是受感动的必要条件。第一处受感动，第二处无准备，排除仅凭形式处处判准的规则。

[命题已更换](REVISIONS.md)。以上判词只指原题。现行命题为

~~~text
∀(displayedInadequacy, ideasStirred, adequateSensibleForm : Prop) . (displayedInadequacy ⟶ ideasStirred) ⟶ (ideasStirred ⟶ ¬adequateSensibleForm) ⟶ displayedInadequacy ⟶ ideasStirred ∧ ¬adequateSensibleForm
~~~

**现行回译**　若显出的不相称唤起理性理念，这种理念又没有相称的感性形式，那么在这种不相称显出时，理念被唤起，感性形式仍不相称。

### Read.Kant.noumenon

[对读与证明](systems/parallel/Kant.md#noumenon)

~~~text
∃ S G T : Bool → Prop, (∀ x, G x → ¬ S x) ∧ (∀ x, G x → T x) ∧ (∃ x, T x ∧ ¬ S x) ∧ (∃ x, S x) ∧ ¬ (∃ x, G x)
~~~

**当时的回译**　若另种给予限于可想且未按感性规定的描述，可以有这种描述、有感性的描述，同时没有描述得到另种给予。

**A15　原样　一致**　可在两个位置分别实现可想而非感性、有感性这两类描述，同时让另种给予为空，符合两个限制。

**B77　原样　一致**　所举安排以可想且非感性为另种给予的必要条件，前述描述和感性描述各可有实例，另种给予仍可为空。

**现行回译**　可列出两种描述。一种可想而没有按感性方式规定，另一种按感性方式规定。要求凡经智性直观给出的都可想且未按感性方式规定，这些条件仍容许两种描述都没有经智性直观给出对象。

### Read.Kant.franchise

[对读与证明](systems/parallel/Kant.md#franchise)

~~~text
∀ {S : Type} (R : S → S → Prop) (C P A : S → Prop), (∀ x y, R x y → C x → C y) → (∃ x, C x ∧ P x) → (∀ x, P x → ∃ y, R x y ∧ A y) → ¬ ∀ x, C x → ¬ A x
~~~

**当时的回译**　若取得资格的各条途径都保持某类身份，已有该类消极公民，且每个消极公民都有途径取得积极资格，则不可能一概排除该类人成为积极公民。

**另一次呈现所用的改式**

~~~text
∀ {S : Type} (R : S → S → Prop) (C P A : S → Prop), (∃ x, C x ∧ P x) → (∀ x, P x → ∃ y, R x y ∧ A y) → ¬ ∀ x, C x → ¬ A x
~~~

**A80　改式　有差异**　回译另加了途径保持身份，公式中没有，取得资格的 y 未必仍属该类。应补入沿 R 保持 C 的前提。

**B21　原样　一致**　同类身份沿途径保持，类中已有消极公民且每个消极公民都能转入积极资格，故不能把全类排除。

**现行回译**　若某一类中已有消极公民，每个消极公民都有取得积极资格的途径，而这种途径又保留原先的类别身份，就不可能一概排除这类人成为积极公民。

### Read.Kant.loan

[对读与证明](systems/parallel/Kant.md#loan)

~~~text
∀ {X : Type} (T G : X → Prop), (∀ x, G x → T x) → ((∀ x, ¬ T x) → ¬ ∃ x, G x) ∧ ((∃ x, G x) → ¬ ∀ x, ¬ T x) ∧ (∃ t g : Unit → Prop, (∀ x, g x → t x) ∧ ∃ x, g x)
~~~

**当时的回译**　若凭此话取得借款需要对方信以为诺，听者全不信便不能借此取得借款。若已经这样借到，便非无人信。仅靠这一必要条件还容许有人相信而出借。

**另一次呈现所用的改式**

~~~text
∀ {X : Type} (T G : X → Prop), (∀ x, T x → G x) → ((∀ x, ¬ T x) → ¬ ∃ x, G x) ∧ ((∃ x, G x) → ¬ ∀ x, ¬ T x) ∧ (∃ t g : Unit → Prop, (∀ x, g x → t x) ∧ ∃ x, g x)
~~~

**A65　原样　一致**　前两项分别从无人信和确已借到出发。末项另给一人相信且出借的相容实例，未把相信写成充分条件。

**B26　改式　有差异**　按后文 T 表信以为诺、G 表借到，式首前提是 T 推出 G，回译却用 G 推出 T。按式应改为“对方信以为诺就能借到”。

**现行回译**　若用这句话借到钱须有人信以为诺，那么听者一概不信时，就没有人能用这个方法借到钱。若已有这样借成的例子，便不能说无人信以为诺。只给这个必要条件，仍能让一个场合既有信任又有借款。

### 1259

[对读与证明](notes/entries/06-GPR.md#1259)

~~~text
∀(title, life, loss : Prop) . ¬title ⟶ loss ⟶ (PropertyDefence(title, life, loss) ↔ life)
~~~

**当时的回译**　若原权属未受尊重而损害有限，则按“尊重权属或生命有险且损害有限”这个判准，能否辩护只随生命是否有险而定。

**A73　原样　一致**　权属未受尊重排除第一支，损害有限满足第二支的一项，余下的辩护条件恰好是生命有险。

**B37　原样　一致**　权属未受尊重且损害有限时，析取的第一支失效，第二支只取决于生命是否有险，双方等价。

[命题已更换](REVISIONS.md)。以上判词只指原题。现行命题为

~~~text
∀(S, L : 𝒰) (particularWill : S → Prop) (lifeOf, totalityOfInterests : L → S → Prop) (existenceOfFreedom : L → Prop) . (∀(l : L) (s : S) . lifeOf(l,s) ⟶ totalityOfInterests(l,s)) ⟶ (∀(l : L) (s : S) . particularWill(s) ⟶ totalityOfInterests(l,s) ⟶ existenceOfFreedom(l)) ⟶ ∀(s : S) . particularWill(s) ⟶ (∃(l : L) . lifeOf(l,s)) ⟶ (∃(l : L) . lifeOf(l,s) ∧ totalityOfInterests(l,s) ∧ existenceOfFreedom(l))
~~~

**现行回译**　若个人生命总括自然意志的特殊利益，主观性在这一总括的特殊性中又是自由的定在，那么就一个具有这样生命的特殊意志而言，这一生命既总括其利益，又是自由的定在。

### 0966

[对读与证明](notes/entries/05-Enz.md#0966)

~~~text
∃(act, nature : 𝔹 → 𝔹 → Prop) . (∀(a : 𝔹) . ∃(w : 𝔹) . realizedAt(λ(x : 𝔹) . ⊤, act, nature, a, w)) ∧ ¬(∃(w : 𝔹) . ∀(a : 𝔹) . realizedAt(λ(x : 𝔹) . ⊤, act, nature, a, w))
~~~

**当时的回译**　两项都当作目的时，可使每一行动各有能补足它的世界，却没有一个世界可配合全部行动。

**A41　原样　一致**　两项都是目的。存在行动与自然的安排使每个行动各能配到世界，又没有同一世界能与每个行动配合。

**B34　原样　一致**　两项均为目的，每一项可由行动或世界满足。各行动可分别找到世界，且不存在一个世界适配所有行动。

[命题已更换](REVISIONS.md)。以上判词只指原题。现行命题为

~~~text
∀(E, W, V : 𝒰) (ourGood : E → Prop) (inHarmonyWith, stateConforms : W → E → Prop) (eventIn : V → W → Prop) (eventConforms : V → E → Prop) . (∀(w : W) (e : E) . ourGood(e) ⟶ (inHarmonyWith(w,e) ↔ stateConforms(w,e) ∧ (∀(v : V) . eventIn(v,w) ⟶ eventConforms(v,e)))) ⟶ (∀(w : W) (e : E) . ourGood(e) ⟶ inHarmonyWith(w,e) ⟶ stateConforms(w,e) ∧ ¬(∃(v : V) . eventIn(v,w) ∧ ¬eventConforms(v,e)))
~~~

**现行回译**　若善限于我们的道德上的善，这里的和谐意指世界状况和其中发生的事都同这善相符，那么在这样的和谐中，世界状况符合这善，也没有一件发生在其中的事同这善不符。

### Read.Hegel.divided

[对读与证明](systems/parallel/Hegel.md#divided)

~~~text
(∀ i, 1+1 < made i true + made i false) ∧ (∀ g, 1+1 < made true g + made false g) ∧ (∀ i, (∃ g, made i g = 0) ∧ ¬ (∀ g, 0 < made i g)) ∧ (∀ i g, made i g = 0 → made (!i) g = 3)
~~~

**当时的回译**　原先每人每种各一件。新表里每人总数、每种总数都超过二。每人都少一种，缺的那种全由另一人生产三件。

**A71　原样　一致**　两个方向的总量都超过原来的一加一，每人都有一种产量为零，此种由另一人生产三件。

**B17　原样　一致**　两项各一是两组求和的比较基准，新表的行列总数均过二，每人缺一类而对方在该类做三件。

[命题已更换](REVISIONS.md)。以上判词只指原题。现行命题为

~~~text
∀ {W G : Type} (needs produces : W → G → Prop) (before after : W → Nat) (w : W), before w < after w → (∃ g, needs w g ∧ ¬produces w g) → (∀ g, needs w g → ∃ v, produces v g) → before w < after w ∧ ∃ g, needs w g ∧ (∃ v, v ≠ w ∧ produces v g) ∧ ∀ v, produces v g → v ≠ w
~~~

**现行回译**　若一位劳动者的产量提高，所需之物都有人生产，其中有一种他自己不生产，那么在产量提高的同时，他有一项需要对应的生产者确实存在，且任何生产这种物品的都是别人。

### Read.Hegel.doubled

[对读与证明](systems/parallel/Hegel.md#doubled)

~~~text
∀ k n : Nat, Demand k n ↔ n = 2 ^ k
~~~

**当时的回译**　从一个待证位置出发，每轮把每个位置展开为两个前提。经过 k 轮能得到 n 个待证位置，当且仅当 n 为二的 k 次方。

**另一次呈现所用的改式**

~~~text
∀ k n : Nat, Demand k n ↔ n = 2 * k
~~~

**A69　改式　有差异**　公式是二乘 k，回译是二的 k 次方。依从一个位置出发逐轮翻倍的 Demand 定义，应把 2 * k 改为 2 ^ k。

**B19　原样　一致**　Demand 从第零轮一个位置开始，每轮翻倍，回译保留了任意轮数下的充要条件。

### Read.Hegel.relief

[对读与证明](systems/parallel/Hegel.md#relief)

~~~text
∀ s d m b : Nat, d ≤ s → (s - d < (s + m) - (d + b) ↔ b < m) ∧ ((s + m) - (d + b) = 0 ↔ s - d + m ≤ b)
~~~

**当时的回译**　若原有供应不小于购买量，未售量增多恰须新增购买少于新增产出。余量降至零恰须新增购买能吸收原有余量和新增产出。

**另一次呈现所用的改式**

~~~text
∀ s d m b : Nat, d ≤ s → (s - d < (s + m) - (d + b) ↔ b < m) ∧ ((s + m) - (d + b) = 0 ↔ m ≤ b)
~~~

**A37　原样　一致**　原供应不少于购买量时，两条充要条件分别比较新增买卖量及新增购买能否消化余量与增产之和。

**B70　改式　有差异**　末项只要求 m ≤ b，回译还要求 b 吸收 s−d。按式应改为“余量为零恰须新增购买不少于新增产出”。

### MRX-026

[对读与证明](notes/entries/22-Marx.md#mrx-026)

~~~text
∀ (a b : Day), (a.r = b.r) ⟶ (surplus a < surplus b ↔ hours a + b.n < hours b + a.n)
~~~

**当时的回译**　按相同的小时新价值折算，后日剩余价值较大，当且仅当后日总工时加前日必要工时，大于前日总工时加后日必要工时。

**A30　原样　一致**　两日小时新价值率相等，后日剩余较大与后日总工时加前日必要工时较大正好等价。

**B55　原样　一致**　小时价值率相同，后日总工时加前日必要工时严格大于反向配对的和，与后日剩余价值更大等价。

**现行回译**　若两日每小时新增的价值相同，则后一日的剩余价值较大，当且仅当后一日总工时加前一日必要工时，大于前一日总工时加后一日必要工时。

### Read.Marx.claims

[对读与证明](systems/parallel/Marx.md#claims)

~~~text
∀ g d : Nat, d < g → ∃ n, n + d = g ∧ 3 * n > 2 * n ∧ ¬ ∃ r, 2 * r = n ∧ 3 * r = n
~~~

**当时的回译**　从同一正额中作相同且少于总额的扣除。剩余为 n，按二口和三口平均分的交叉乘积严格不等，也就没有一个相同的自然数份额可同时分尽两家所得。

**另一次呈现所用的改式**

~~~text
∀ g d : Nat, d ≤ g → ∃ n, n + d = g ∧ 3 * n > 2 * n ∧ ¬ ∃ r, 2 * r = n ∧ 3 * r = n
~~~

**A07　原样　一致**　同额扣减留下正数 n，故三倍严格大于二倍，二口和三口不可能按同一自然数份额都正好分尽。

**B80　改式　有差异**　d ≤ g 允许全额扣除和零总额，回译改成严格少扣。按式改为“扣除不超过总额”，并明说所断定的方向是 3n > 2n。

**现行回译**　两名劳动者交付同量劳动，各作同样的扣除，扣除额小于原额。所余同为正数 n，按二口和三口均分，交叉相乘有 3n 大于 2n，也找不到一个相同的整数份额能让两户都恰好分尽。

### 2090

[对读与证明](notes/entries/08-Frege.md#2090)

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . Unique(R) ⟶ (∀(m : A) . Hereditary(R, Comparable(R, m)))
~~~

**当时的回译**　若关系单值，任取 m，「可与 m 比较」这一整项性质都沿关系遗传。

**A42　原样　一致**　单值是共同前提，对每个固定 m 遗传的是与 m 可比较这一整体性质。

**B13　原样　一致**　Unique 表示每个起点至多一个后继，Hereditary 的对象是任意固定 m 所定的整个可比较性质。

**现行回译**　若关系单值，任取 m，「可与 m 比较」这一整项性质沿关系遗传。

### 2340

[对读与证明](notes/entries/08-Frege.md#2340)

~~~text
∀(B : 𝒰) (x, y : Old(B)) . oldValue(x) = oldValue(y) ↔ x = y
~~~

**当时的回译**　旧值若预分为自然数与另一类对象，转入新域后相等恰当原值相等。

**A84　原样　一致**　旧域由自然数和另一类对象分成两支，两旧值在新域相同与原本相同互为充要条件。

**B61　原样　一致**　Old 是自然数与另一类对象的不交并，oldValue 映入新域后相等与原两值相等互为充要条件。

### Read.Frege.imaginary

[对读与证明](systems/parallel/Frege.md#imaginary)

~~~text
(∀ u : Int, (u*u+4 = 3 ↔ u*u+9 = 8) ∧ u*u+4 ≠ 3) ∧ squarePair 0 1 = (-1,0) ∧ squarePair 0 (-1) = (-1,0) ∧ (1 : Int) ≠ -1
~~~

**当时的回译**　固定纵坐标二。两个圆对整数横坐标的条件等价且无解。改按实部、虚部算平方，正负两个虚数单位都给出负一，二者的虚部有别。

**A47　原样　一致**　两条件对每个整数横坐标等价且均无解，另两次有序对平方都为负一而输入虚部分别为正一和负一。

**B68　原样　一致**　将两圆条件读作 u²+4=3 与 u²+9=8，回译保留整数上等价且无解，以及两对数平方同为负一而虚部相异。

[命题已更换](REVISIONS.md)。以上判词只指原题。现行命题为

~~~text
∀ {R : Type} (s : Components R) (d : R), (∀ (a b : R), onSection s (s.neg (squared s d)) a b ↔ a = s.zero ∧ (b = d ∨ b = s.neg d)) ∧ (∀ (a b : R), onSection s s.zero a b ↔ a = s.zero ∧ b = s.zero) ∧ (∀ (a b : R), onSection s (squared s d) a b ↔ b = s.zero ∧ (a = d ∨ a = s.neg d)) ∧ (d ≠ s.zero → d ≠ s.neg d ∧ ∀ (a : R), ¬onSection s (s.neg (squared s d)) a s.zero)
~~~

**现行回译**　g 为 −d² 时得 di、−di，为零时只得零，为 d² 时得 d、−d。d 非零时，第一种情形的两个交点不同，且无实交点。保持 g 不变，圆心和半径便可一起变而不移动交点。

### Read.Frege.copernicus

[对读与证明](systems/parallel/Frege.md#copernicus)

~~~text
∀ {I : Type} (B V : I → Prop) (p q : I), B p → B q → ¬ V p → V q → ¬ (∀ x, B x → V x) ∧ ¬ (∀ x, B x → ¬ V x) ∧ p ≠ q
~~~

**当时的回译**　若人相信这两项，一项假一项真，则相信既不一律担保真也不一律担保假，两项有别。

**另一次呈现所用的改式**

~~~text
∀ {I : Type} (B V : I → Prop) (p q : I), B p → B q → ¬ (∀ x, B x → V x) ∧ ¬ (∀ x, B x → ¬ V x) ∧ p ≠ q
~~~

**A22　改式　有差异**　公式只假设两项都被相信，回译另加一真一假。应把一真一假补入公式前提，或在回译删去这一条件。

**B24　原样　一致**　两项都被相信，p 假而 q 真，恰好分别推翻两条全称断言并保证两项有别。

[命题已更换](REVISIONS.md)。以上判词只指原题。现行命题为

~~~text
∀ {C T : Type} (thought : C → T) (believes trueOf : T → Prop) (orbits motion : C), reported thought believes orbits → reported thought believes motion → ¬trueOf (thought orbits) → trueOf (thought motion) → (reported thought believes orbits ↔ reported thought believes motion) ∧ (¬∀ (r : C), reported thought believes r → trueOf (thought r)) ∧ (¬∀ (r : C), reported thought believes r → ¬trueOf (thought r)) ∧ ∀ (r s : C), thought r = thought s → (reported thought believes r ↔ reported thought believes s)
~~~

**现行回译**　两条报告同真，却既不能从报告真一概推出所信的思想真，也不能一概推出它假。若两个从句表达同一思想，互换它们便保持这类报告的真假。

### Read.Frege.roots

[对读与证明](systems/parallel/Frege.md#roots)

~~~text
(∃ n : Int, n * n = 4) ∧ ¬ (∃ n : Int, n * n = 4 ∧ ∀ m : Int, m * m = 4 → m = n)
~~~

**当时的回译**　整数域里四的平方根概念有实例，任何一个实例都不能排尽其他实例。

**另一次呈现所用的改式**

~~~text
(∃ n : Int, n * n = 4) ∧ (∃ n : Int, n * n = 4 ∧ ∀ m : Int, m * m = 4 → m = n)
~~~

**A45　原样　一致**　整数平方等于四有解，同时否定存在一个解使所有解都等于它，正好说明有实例而不唯一。

**B10　改式　有差异**　第二项断定有一个整数平方根，所有整数平方根都等于它。应把不能排尽其他实例改为“这样的实例恰有一个”。

[命题已更换](REVISIONS.md)。以上判词只指原题。现行命题为

~~~text
(∃ (x : Int), rootOf 4 x) ∧ (∀ (n : Int), thereIs (Wording.conceptWord (rootOf n)) = isFulfilled (Wording.conceptTitle (rootOf n)) ∧ ((∃ (x : Int), rootOf n x) ↔ isSquare n)) ∧ thereIs (Wording.conceptTitle (rootOf 4)) = none
~~~

**现行回译**　二是四的平方根。对整数 n，「有 n 的平方根」同「n 的平方根这个概念有满足者」有相同的成立条件，也等价于「n 是某数的平方」。把完整名称径放在第一句概念词的位置，得不到合式的判断。

### HUS-021

[对读与证明](notes/entries/21-Husserl.md#hus-021)

~~~text
∀ (A S : 𝒰) (shown horizon : A → S → Prop) (accessible : A → A → Prop), (∀ a s, horizon(a,s) ⟶ ¬ shown(a,s)) ⟶ (∀ a, ∃ b s, accessible(a,b) ∧ horizon(a,s) ∧ shown(b,s)) ⟶ (∀ a, ∃ b s, accessible(a,b) ∧ ¬ shown(a,s) ∧ shown(b,s)) ∧ ¬ (∃ a, ∀ s, (∃ b, shown(b,s)) ⟶ shown(a,s))
~~~

**当时的回译**　若视域中的侧面尚未直接呈现，每次知觉又都能转向另一次、显出其中某一面，那么从每处都能看到先前未见的一面，没有一处已直接显出所有可见面。

**A72　原样　一致**　每次知觉都有一个可转向处显出当前未显的侧面，故没有一次知觉已经显出所有能被呈现的侧面。

**B63　原样　一致**　每处视域内至少有一面可在可及的另一处呈现，且在原处未呈现，故每处都有新面可见，也无一处已呈现全部。

**现行回译**　设凡属一次知觉的视域的侧面，都未在该次知觉中直接呈现。从每次知觉又都能转向另一次，使原来视域中的某一面直接呈现。那么每次都能转向一种呈现了本次未见侧面的知觉，也没有哪一次知觉已经直接呈现了各次知觉中能见到的全部侧面。

### Read.Husserl.engraving

[对读与证明](systems/parallel/Husserl.md#engraving)

~~~text
∀ {X : Type} (a : X) (k : Nat), (∀ p : Bool, suspend (some p) = some none ∧ (suspend (some p)).bind suspend = none) ∧ depth (nest a k) = k ∧ nest a (k+1) ≠ nest a k
~~~

**当时的回译**　给定一次肯定或否定立场，可中性化，所得状态无立场再供同一操作。对同一材料逐层想象，第 k 层深度为 k，再加一层结构有变。

**A16　原样　一致**　肯定和否定都可中性化一次，再操作无结果。层数等于深度且相邻两层不同。

**B16　原样　一致**　正反立场均可中性化一次，随后再用 suspend 无结果。任意 k 层的深度与加一层后的不等都已交代。

**现行回译**　给定一次肯定或否定的立场，中性化以后已无原立场可供再次操作。把同一材料逐层放进想象，第 k 层深度为 k，再加一层结构就改变。

### Read.Husserl.elapsed

[对读与证明](systems/parallel/Husserl.md#elapsed)

~~~text
∀ i w : Nat, 0 < w → ¬ still w i i ∧ still w (i+1) i ∧ ¬ still w (i+w+1) i ∧ (∃ R : Nat → Nat → Prop, (∀ t j, R t j → j < t) ∧ ¬ R (i+1) i ∧ R (i+w+1) i)
~~~

**当时的回译**　取一段任意正长度的保留区间。刚出现的一项尚不算过去，下一刻留在区间，期后离开。可以另有一种回忆只对过去发生，下一刻没有回忆这一项，待区间过了却能再想起。

**另一次呈现所用的改式**

~~~text
∀ i w : Nat, 0 < w → still w i i ∧ still w (i+1) i ∧ ¬ still w (i+w+1) i ∧ (∃ R : Nat → Nat → Prop, (∀ t j, R t j → j < t) ∧ ¬ R (i+1) i ∧ R (i+w+1) i)
~~~

**A59　改式　有差异**　公式首项肯定刚出现即在保留区间，回译说尚不算过去。依 still 的严格起点条件应改为 ¬ still w i i。

**B12　原样　一致**　任意正宽度下，出现时、下一刻及期满后一刻的保留状态相符，另一个只指过去的关系在后两个时点先否后是。

**现行回译**　给保留区间取任意一个正整数长度。刚出现的一项在下一刻算作刚逝，区间过后退出。还可以另设一种回忆，所忆总在过去，下一刻尚未回忆这一项，等区间过后才又想起它。

### Read.Husserl.norm

[对读与证明](systems/parallel/Husserl.md#norm)

~~~text
∀ {A : Type} (G P : A → Prop), (∃ x, G x ∧ P x) → (∃ y, G y ∧ ¬ P y) → ¬ required G P ∧ ¬ required G (fun x => ¬ P x) ∧ ∃ E : A → Prop, required (fun x => E x ∧ G x) P ∧ required (fun x => E x ∧ G x) (fun x => ¬ P x)
~~~

**当时的回译**　好例中有符合也有不符合某性质的，照好例必须全都具备来读，该性质既不必具备也不被禁止。若把范围缩到现实中的好例，可以把现实范围取空，使两项全称式一同成立。

**另一次呈现所用的改式**

~~~text
∀ {A : Type} (G P : A → Prop), (∃ x, G x ∧ P x) → (∃ y, G y ∧ ¬ P y) → ¬ required G P ∧ ¬ required G (fun x => ¬ P x) ∧ ∀ E : A → Prop, required (fun x => E x ∧ G x) P ∧ required (fun x => E x ∧ G x) (fun x => ¬ P x)
~~~

**A08　原样　一致**　一正一反两个好例分别取消两项全称要求。存在一种现实范围使两者同真，空范围恰是见证。

**B31　改式　有差异**　式末是对每个 E 同时断定两条全称式，回译只取一个空 E。应改为“无论如何划定现实范围，两项全称式都成立”。

**现行回译**　按一切好例都须具备来读「应当」，这项性质既不必具备，也可以具备。若再加一道限制，把所取的现实范围置空，要求具备和要求不具备的两个全称式就同时成立。

### 2705

[对读与证明](notes/entries/09-Russell.md#2705)

~~~text
∀(A : 𝒰[u]) (n : Bundle(A)) . InductiveNumber(n) ⟶ Rigid(n)
~~~

**当时的回译**　给定归纳数束。一个类在其中，则与此类等数的类也在其中。束中两类若前者包含在后者里，后者也包含在前者里。

**A26　原样　一致**　Rigid 的两项正是等数类也属于原束，以及束内两类的单向包含必可反转。

**B50　原样　一致**　Rigid 的两项分别是对等数类封闭，以及同束两类有单向包含便有反向包含。

### 2667

[对读与证明](notes/entries/09-Russell.md#2667)

~~~text
∀(F, G : ∅ → Prop) . AllAre(F, G) ∧ ¬(∃(x : ∅) . F(x))
~~~

**当时的回译**　若个体域为空，无论 F、G 如何规定，「凡 F 皆 G」成立，且没有 F。

**A67　原样　一致**　空个体域中全称蕴含成立且不存在满足 F 的个体，均不要求另加 F、G 的条件。

**B40　原样　一致**　量词都限于空域，任意 F、G 均有全称包含而无 F 的实例。

### Read.Russell.history

[对读与证明](systems/parallel/Russell.md#history)

~~~text
∀ {A B C : Type} (r : A → B → C) (_a : A), (∃ g : B → C, ∀ h s, r h s = g s) ↔ ∀ h k s, r h s = r k s
~~~

**当时的回译**　给定一个可用的经历，反应函数可去掉经历项，恰在同一刺激下换经历从不改变反应时。

**A81　原样　一致**　给定一个经历保证经历域非空，能用只看刺激的函数表示，恰好等于固定刺激时反应不随经历改变。

**B39　原样　一致**　给定一个经历作取值点后，能用只依赖刺激的同一函数表示反应，恰好等于固定刺激下任意经历给出同一结果。

[命题已更换](REVISIONS.md)。以上判词只指原题。现行命题为

~~~text
∀ {H S Y B : Type} (response : H → S → Y) (first second : H) (smoke : S), response first smoke ≠ response second smoke → (¬∃ (f : S → Y), ∀ (h : H), response h smoke = f smoke) ∧ ∀ (trace : H → B) (react : B → S → Y), (∀ (h : H) (s : S), response h s = react (trace h) s) → trace first ≠ trace second
~~~

**现行回译**　闻到同一股烟味，两个人的回忆若有不同，就不能单凭烟味确定他们的回忆。若把过往经历留在脑中的痕迹和当前刺激合起来定出反应，两人脑中的痕迹必有不同。

### Read.Russell.stimulus

[对读与证明](systems/parallel/Russell.md#stimulus)

~~~text
∀ {D : Type} (S : D → D → Prop), (∀ a b c, S a b → S a c → b = c) → ∀ x x' y y', S x y → S x' y' → y ≠ y' → x ≠ x'
~~~

**当时的回译**　若每一个左项至多对应一个右项，x 配到 y，x′ 配到 y′，而右边两项相异，那么左边两项也相异。

**另一次呈现所用的改式**

~~~text
∀ {D : Type} (S : D → D → Prop), (∀ a b c, S a b → S a c → b = c) → ∀ x x' y y', S x x' → S y y' → y ≠ y' → x ≠ x'
~~~

**A85　改式　有差异**　公式比较第二对内部的 y 与 y′，再推第一对内部的 x 与 x′。按回译应把两次配对改为 S x y 与 S x′ y′，比较两右项再推出两左项不同。

**B72　原样　一致**　前提只要求每个左项至多配一个右项，在已有的两组配对中由右项不同推出左项不同。

**现行回译**　若每个刺激至多给出一种知觉，x 产生 y，x′ 产生 y′，而 y 与 y′ 不同，x 与 x′ 就一定不同。

### 3039

[对读与证明](notes/entries/10-Wittgenstein.md#3039)

~~~text
∀(A, I : 𝒰) (F : I → Formula(A)) (w : A → 𝔹) . jointDenial(λ(i : I) . neg(F(i)), w) ↔ (∀(i : I) . Ground(F(i), w))
~~~

**当时的回译**　在一行上联合否定各个否定实例，恰当各个原实例都真。

**A33　原样　一致**　同一行上逐个否定每个否定实例，等价于该行全部原实例为真。

**B75　原样　一致**　同一行 w 上逐个否定各否定式的成立，恰等于每一个原式都在该行成立。

**现行回译**　在任一赋值下，把一切实例的否定联合否定，恰在各个实例都真时为真。

### 3161

[对读与证明](notes/entries/10-Wittgenstein.md#3161)

~~~text
∀(A, S : 𝒰) (inst : DecidableEq(A)) (seed : A) (atoms : List(A)) . (∀(a : A) . a ∈ atoms) ⟶ (∀(facts : S → A → 𝔹) (issue : S → 𝔹) . Answers(facts, issue) ↔ (∀(s, t : S) . (∀(a : A) . facts(s, a) = facts(t, a)) ⟶ issue(s) = issue(t)))
~~~

**当时的回译**　事实位置可判等、可列尽且非空时，一项二值所问可由某公式逐情形回答，恰当给出相同事实的两种情形总有相同答案。

**A23　原样　一致**　可判等、给定一项和有限表列尽对应三项限制，且同一个公式回答全部情形恰等价于相同事实总给出相同答案。

**B30　原样　一致**　可判等、给出种子且有穷尽列表，恰是相关前提。一个公式适用于所有情形与事实相同则答案相同的双向关系均已表出。

[命题已更换](REVISIONS.md)。以上判词只指原题。现行命题为

~~~text
∀(A : 𝒰) (u, v : A → 𝔹) . (∀(p : Formula(A)) . Bipolar(p) ⟶ (Ground(p,u) ↔ Ground(p,v))) ↔ (∀(a : A) . u(a) = true ↔ v(a) = true)
~~~

**现行回译**　在两份赋值上，成立的有意义句子完全相同，恰在成立的基本命题完全相同时。

### Read.Wittgenstein.diary

[对读与证明](systems/parallel/Wittgenstein.md#diary)

~~~text
∀ {T : Type} (e b : T → Prop), reliable e b → (∃ i, e i) → (∃ r : T → Prop, ∀ i, e i → r i ∧ b i) ∧ (∃ r : T → Prop, ∀ i, e i → ¬ r i ∧ b i) ∧ ∃ i, e i ∧ b i
~~~

**当时的回译**　有记录且凡记录均有血压上升，另给一个认对与否的标记，可以次次认对，也可次次认错，仍有实际应验的记录。

**另一次呈现所用的改式**

~~~text
∀ {T : Type} (e b : T → Prop), reliable e b → (∃ i, e i) → (∀ r : T → Prop, ∀ i, e i → r i ∧ b i) ∧ (∃ r : T → Prop, ∀ i, e i → ¬ r i ∧ b i) ∧ ∃ i, e i ∧ b i
~~~

**A05　改式　有差异**　第一项是任意标记都使每次记录认对，回译只说可以选到这种标记。应改为不论怎样标记都次次认对，同时保留可全错的存在断言。

**B56　原样　一致**　有记录且每次血压上升，两种标记可分别使记录全对或全错，末项仍保证至少一条有上升的实际记录。

[命题已更换](REVISIONS.md)。以上判词只指原题。现行命题为

~~~text
∀ {D : Type} (occasion entry rise announce : D → Prop), Reliable occasion rise → (∀ d, entry d ↔ occasion d) → (∀ d, announce d ↔ entry d) → (∃ d, entry d) → Reliable announce rise ∧ (∀ recognized : D → Prop, (∀ d, entry d → ¬ recognized d) → (∃ d, announce d ∧ rise d ∧ ¬ recognized d) ∧ ¬ Reliable announce recognized)
~~~

**现行回译**　把从仪表学到的对应沿用于报告。引起记号 E 的场合总有血压上升，写 E 和据此作报告又同在这些场合，报告就总能说中上升。若至少记过一回，即使每回都算认错，也有说中上升而未认对的一回，报告便不能保证认对了感觉。

### Read.Wittgenstein.pupil

[对读与证明](systems/parallel/Wittgenstein.md#pupil)

~~~text
(∀ i, i ≤ 500 → run i = 2*i) ∧ (∀ j, j ≤ 250 → run (500+j) = 1000 + 4*j) ∧ run 751 = 2006
~~~

**当时的回译**　从零开始，至第五百步为二倍步数。接下来二百五十步每次加四，到两千后第一步加六。

**另一次呈现所用的改式**

~~~text
(∀ i, i ≤ 500 → run i = 2*i) ∧ (∀ j, j ≤ 250 → run (500+j) = 1000 + 4*j) ∧ run 751 = 2004
~~~

**A11　原样　一致**　两段步数上界与每步增量一致，第 750 步是 2000，第 751 步是 2006。

**B22　改式　有差异**　依定义回译的加六会到 2006，式末写的却是 2004。按式回译须改为“到两千后第一步加四”。

[命题已更换](REVISIONS.md)。以上判词只指原题。现行命题为

~~~text
∀ (step : Nat → Nat), (∀ n, n < 1000 → step n = n+2) → (∀ n, 1000 ≤ n → n < 2000 → step n = n+4) → (∀ k, 2*k ≤ 1000 → Run step k = 2*k) ∧ Run step 500 = 1000 ∧ Run step 501 = 1004 ∧ Run step 502 = 1008 ∧ Run step 503 = 1012 ∧ Run step 501 ≠ 1002
~~~

**现行回译**　照比较所用的口令，从零开始，一千以前每步加二，一千至不足两千时加四。两倍步数不超过一千时，所写的数总是步数的两倍。第五百步写一千，随后三步写一千零四、一千零八、一千零一十二。第一步续答便同通常应写的一千零二有别。

### 3463

[对读与证明](notes/entries/11-Carnap.md#3463)

~~~text
Reports(3, 2, 4) ∧ ¬(∃(x, y, z : ℕ) . Reports(x, y, z) ∧ z = x + y)
~~~

**当时的回译**　三项分别取 3、2、4 可以同时记录。若另要求第三数等于前两数相加，就没有满足整组条件的三个数。

**A32　原样　一致**　三数满足记录要求的实例与追加求和条件后无解两项都保留了。

**B27　原样　一致**　Reports 固定三数为 3、2、4，原记录可满足，附加第三数等于前两数之和后无解。

### 3388

[对读与证明](notes/entries/11-Carnap.md#3388)

~~~text
∀(A, B, C : 𝒰) (r : Rel(A)) (s : Rel(B)) (t : Rel(C)) (i : RelationIso(r, s)) (j : RelationIso(r, t)) (P : ClassOf(A)) (Q : ClassOf(B)) (U : ClassOf(C)) . Transfer(i, P, Q) ⟶ Transfer(j, P, U) ⟶ Transfer(across(i, j), Q, U)
~~~

**当时的回译**　若从共同参照项出发，一项性质在两条对应上都保持真假，则沿这两条对应合成的跨系统映射也保真且保假。

**A56　原样　一致**　两条同构各自保真保假，经第一条逆向返回参照项再走第二条，所合成的对应仍给出双向等价。

**B23　原样　一致**　以同一 P 为参照，两次 Transfer 都是逐点等价，沿第一对应逆行再沿第二对应正行便得到 Q 与 U 的等价。

### Read.Carnap.smallerSide

[对读与证明](systems/parallel/Carnap.md#smallerside)

~~~text
∃ n a b : Nat, 0 < n ∧ n < b ∧ b < a ∧ 2*n > b ∧ ¬ (2*n ≥ a)
~~~

**当时的回译**　有正的交集数，小于两圈各自的大小，超过小圈一半，又不到大圈一半。

**另一次呈现所用的改式**

~~~text
∃ n a b : Nat, 0 < n ∧ n < b ∧ b < a ∧ 2*n > a ∧ ¬ (2*n ≥ a)
~~~

**A29　改式　有差异**　由 b 小于 a 可知小圈是 b，公式却要求两倍交集既大于 a 又小于 a。应把第一处 2*n > a 改成 2*n > b。

**B09　原样　一致**　0 < n < b < a 且 b < 2n < a，正是交集小于两圈而只过小圈一半。

[命题已更换](REVISIONS.md)。以上判词只指原题。现行命题为

~~~text
∀ (c a b : Nat), (0 < c ∧ c < a ∧ c < b) → (((2*c ≥ a ∨ 2*c ≥ b) ↔ 2*c ≥ min a b) ∧ (((2*c ≥ a ∨ 2*c ≥ b) ∧ (2*c ≥ a → c = a)) ↔ b ≤ 2*c ∧ 2*c < a) ∧ (((2*c > a → c = a) ∧ ¬ (2*c ≥ a → c = a)) ↔ 2*c = a))
~~~

**现行回译**　两圈各有 a、b 项，共 c 项。若共有项和两块余部都非空，达到分割比例就等于 c 至少有较小圈的一半。以 a 圈为候选，既要分割又符合释文第一条在 b 圈上的要求，恰在 c 达到 b 的一半而不到 a 的一半时。构造式允许而释文不允许的临界情形正是 c 等于 a 的一半。

### Read.Carnap.project

[对读与证明](systems/parallel/Carnap.md#project)

~~~text
∀ {B F : Type} (theory : B → F → Prop) (q : B → Prop), (∀ b f, theory b f → q b) ↔ ∀ b, Ramsey theory b → q b
~~~

**当时的回译**　仅依赖观察解释的结论在每个理论模型中成立，等价于它在每个能扩充成理论模型的观察解释中成立。

**另一次呈现所用的改式**

~~~text
∀ {B F : Type} (theory : B → F → Prop) (q : B → Prop), (∀ b f, theory b f → q b) ↔ ∀ b, (∀ f, theory b f) → q b
~~~

**A34　原样　一致**　q 只取观察解释作参数。Ramsey 断言存在一个理论扩充，符合两侧的范围和等价方向。

**B05　改式　有差异**　右端要求所有扩充 f 都满足理论，能扩充只要存在一个。应改为“在每一种扩充都满足理论的观察解释中成立”。

**现行回译**　一句话的真假若只取决于观察解释，则从 TC 推出这句话，恰好等于从拉姆齐句 R 推出它。由 R 出发可取一组满足 TC 的解释。反向则用当前满足 TC 的整组解释来见证 R。

### 3714

[对读与证明](notes/entries/12-MacFarlane.md#3714)

~~~text
∀(W : 𝒰) (info : W → W → Prop) (now, p : W → Prop) (w : W) . might(info(w), p) ⟶ ¬might(now, p) ⟶ (∀(j : W → Prop) . fak(info, fact(p), j, w)) ∧ ¬possibleAt(fact(p), now, w)
~~~

**当时的回译**　指定者未排除 p，当前已排除 p。固定世界后带 FAK 的普通报告在任意外层信息下都真，按当前信息直接说可能 p 却不真。

**A24　原样　一致**　第一前提让 FAK 在该世界不随外层信息而变且为真，第二前提否定按当前信息直接作出的可能性断言。

**B82　原样　一致**　指定信息容许 p 而当前信息排除 p，FAK 在给定世界只查指定信息，故任意外层信息下均真，当前直接判可能却不真。

[命题已更换](REVISIONS.md)。以上判词只指原题。现行命题为

~~~text
∀(W : 𝒰) (blofeld : W → W → Prop) (leiter, london, zurich : W → Prop) (w : W) . might(blofeld(w), zurich) ⟶ allAt(leiter, london) ⟶ (∀(v : W) . london(v) ⟶ ¬zurich(v)) ⟶ (∀(i : W → Prop) . fak(blofeld, possibleAt(fact(zurich)), i, w)) ∧ ¬possibleAt(fact(zurich), leiter, w) ∧ (∃(v : W) . blofeld(w, v) ∧ ¬leiter(v))
~~~

**现行回译**　据布洛菲尔德所知，邦德可能在苏黎世。莱特知道邦德在伦敦，两地又不可能同在。于是明说「据布洛菲尔德所知，邦德可能在苏黎世」，无论外层取谁的信息都真。直接用莱特的信息说可能在苏黎世却不真。至少有一种布洛菲尔德没排除的可能已被莱特排除。

### 3574

[对读与证明](notes/entries/12-MacFarlane.md#3574)

~~~text
∀(T : 𝒰) (hungry : T → Prop) (t₁, t₂ : T) . hungry(t₁) ⟶ ¬hungry(t₂) ⟶ (∀(a : T) . personal(hungry, t₁, a)) ∧ assessed(hungry, t₁, t₁) ∧ ¬assessed(hungry, t₁, t₂) ∧ varies(assessed(hungry))
~~~

**当时的回译**　吉姆在前一刻饿，后一刻不饿。前一刻说的 now 句任时评都真，noy 句在前一刻评为真，后一刻评便不真。

**A78　原样　一致**　now 只看发言时刻，noy 只看评估时刻。同一句在两次评估中一真一假，已直接给出 varies 的见证。

**B81　原样　一致**　now 固定发话时刻，noy 随评价时刻。在同一次发话上前真后假，已经给出 varies 所需的两个评价。

**现行回译**　吉姆在前一刻饿，后一刻不饿。前一刻说的 now 句何时评都真，noy 句在前一刻评为真，后一刻评便不真。

### Read.MacFarlane.richard

[对读与证明](systems/parallel/MacFarlane.md#richard)

~~~text
(∀ t, Tall 189 t ↔ t ≤ 189) ∧ (∀ h, Tall h 189 ↔ 189 ≤ h) ∧ (∀ h, h = 189 → Tall h 189) ∧ ¬ (∀ h, Tall h 189 → h = 189)
~~~

**当时的回译**　身高为 189 厘米时，算高当且仅当界线不超过 189。界线为 189 时，算高当且仅当身高至少 189。此时恰好 189 足以算高，190 也算高，故不能从算高反推身高恰好为 189。

**另一次呈现所用的改式**

~~~text
(∀ t, Tall 189 t ↔ t ≤ 189) ∧ (∀ h, Tall h 189 ↔ 189 < h) ∧ (∀ h, h = 189 → Tall h 189) ∧ ¬ (∀ h, Tall h 189 → h = 189)
~~~

**A18　改式　有差异**　第二项是身高严格超过 189 才算高，回译包括等号。依 Tall 定义和第三项，应将第二项改成 189 ≤ h。

**B08　原样　一致**　固定身高与固定界线时的不等号方向都正确，190 是第二个等价式直接给出的反例。

### Read.MacFarlane.delay

[对读与证明](systems/parallel/MacFarlane.md#delay)

~~~text
∀ s r k : Nat, s < r → r ≤ k → (∀ t, Standing s r t → BeforeNotice s k t) ∧ (∀ t, BeforeNotice s k t ∧ ¬ Standing s r t ↔ r ≤ t ∧ t < k) ∧ ((∃ t, BeforeNotice s k t ∧ ¬ Standing s r t) ↔ r < k)
~~~

**当时的回译**　发言早于撤回，听者获知不早于撤回。承诺仍然有效的每一刻，听者都还没有获知撤回。自发言起，听者尚未知情而承诺已失效的时段从撤回时刻开始，止于获知之前。这个时段非空当且仅当听者获知晚于撤回。

**另一次呈现所用的改式**

~~~text
∀ s r k : Nat, s < r → r ≤ k → (∀ t, Standing s r t → BeforeNotice s k t) ∧ (∀ t, BeforeNotice s k t ∧ ¬ Standing s r t ↔ r ≤ t ∧ t < k) ∧ ((∃ t, BeforeNotice s k t ∧ ¬ Standing s r t) ↔ r ≤ k)
~~~

**A38　原样　一致**　有效期包含在未知期内，两者的差从撤回当时到获知之前，非空恰须撤回严格早于获知。

**B38　改式　有差异**　末项界限写成 r ≤ k，回译用的是严格晚于。按式应说“非空当且仅当获知不早于撤回”，包含同刻。

### 3785

[对读与证明](notes/entries/13-Brandom.md#3785)

~~~text
[j : 𝔹 → 𝔹 → Option(𝔹) ≔ λ(a, x : 𝔹) . if a = true then some(true) else none] [w : List(𝔹 × 𝔹) ≔ ⟨true, false⟩ ∷ ⟨false, true⟩ ∷ []] [good : 𝔹 → 𝔹 → Prop ≔ λ(a, b : 𝔹) . a = false ∧ b = true] (⟨true, false⟩ ∈ writeConditionals(j, w) ∧ ¬good(true, false)) ∧ good(false, true) ∧ ¬(⟨false, true⟩ ∈ writeConditionals(j, w))
~~~

**当时的回译**　主体把不合格的推论判好，对合格的那条未表态，写出的表收了前者却漏掉后者。

**A39　原样　一致**　j 对第一对肯定、对第二对无判断，合格性恰好反向。表只录肯定项，故错收和漏收均对应。

**B52　原样　一致**　两条候选中，不合格者判好而写入，合格者未表态而落选，正合给定判断函数和筛选规则。

[命题已更换](REVISIONS.md)。以上判词只指原题。现行命题为

~~~text
∀(C : 𝒰) (takes, correct : C → C → Prop) (conditional : C → C → C) (acknowledge : C → Prop) . (∀(p, q : C) . acknowledge(conditional(p,q)) ↔ takes(p,q)) ⟶ ((∃(p, q : C) . acknowledge(conditional(p,q)) ∧ ¬correct(p,q)) ↔ (∃(p, q : C) . takes(p,q) ∧ ¬correct(p,q))) ∧ ((∃(p, q : C) . correct(p,q) ∧ ¬acknowledge(conditional(p,q))) ↔ (∃(p, q : C) . correct(p,q) ∧ ¬takes(p,q)))
~~~

**现行回译**　若条件句恰好说出使用者所认可的推论，那么承诺的句子中有推不通的一项，正好对应他认可了不当的推论。应当认可而未见于所承诺的句子中的，也正好对应推得通而他尚未认可的那些步骤。

### 3947

[对读与证明](notes/entries/13-Brandom.md#3947)

~~~text
∀(C : 𝒰) (s, t : C → C → Prop) . (∀(x, y : C) . s(x, y) ⟶ t(x, y)) ⟶ (∀(x, y : C) . Chain(s, x, y) ⟶ Chain(t, x, y))
~~~

**当时的回译**　第一种实践许可的每一步在第二种都可走，则任何有限推论链也可逐步照走。

**A70　原样　一致**　每一步都获第二种实践许可，第一种实践可连接的任意两端也可由第二种实践的有限链连接。

**B65　原样　一致**　每条单步推论由第一种实践转入第二种，任意由这些步接成的有限链的起点和终点都保持可达。

[命题已更换](REVISIONS.md)。以上判词只指原题。现行命题为

~~~text
∀(V, P, A : 𝒰) (specifies : V → P → Prop) (equips : P → V → Prop) (canState : A → P → Prop) (uses : A → V → Prop) (meta, base : V) . (∀(a : A) (p : P) . uses(a,meta) ⟶ specifies(meta,p) ⟶ canState(a,p)) ⟶ (∃(p : P) . specifies(meta,p) ∧ equips(p,base)) ⟶ (∃(p : P) . equips(p,base) ∧ (∀(a : A) . uses(a,meta) ⟶ canState(a,p)))
~~~

**现行回译**　若 V′ 能说明某套实践 P，实行 P 又足以按相应意义使用 V，那么掌握 V′ 中这些说法的人都能说明怎样做足以使用 V。他们所能说明的是同一套足以使用 V 的实践。

### Read.Brandom.definiteCost

[对读与证明](systems/parallel/Brandom.md#definitecost)

~~~text
∀ {S : Type} (R : (S → Prop) → S → Prop) (imp : S → S → S), Containment R → DD R imp → ∀ (g : S → Prop) (a b : S), R g a → ¬R (Add g b) a → ¬ CT R
~~~

**当时的回译**　原推论在添加某项后失效，在包含与条件式双向规则下，就不能再对这套关系无条件使用累积传递。

**A61　原样　一致**　在包含与条件式双向规则下，原推论在增加一个前提后失效，足以否定累积传递普遍成立。

**B18　原样　一致**　包含和双向条件式规则均作前提，同一结论在增添一项后失效，否定的是普遍成立的累积传递。

**现行回译**　若原来能推出 A，添 B 后却推不出 A，同时保留包含和条件句的双向规则，累积传递就不能通用于这套推论。

### Read.Brandom.superposition

[对读与证明](systems/parallel/Brandom.md#superposition)

~~~text
∀ {W : Type} (a : W → Prop), (∃ w, a w) → (∃ w, ¬a w) → Plus a ∧ Plus (fun w => ¬a w) ∧ ¬Plus (fun w => a w ∧ ¬a w) ∧ ¬Plus (fun _ : W => False)
~~~

**当时的回译**　成分中有正例也有反例。叠加后正句、负句各有成立根据，它们的合取没有，恒假句也没有。

**另一次呈现所用的改式**

~~~text
∀ {W : Type} (a : W → Prop), (∃ w, a w) → (∃ w, ¬a w) → Plus a ∧ Plus (fun w => ¬a w) ∧ Plus (fun w => a w ∧ ¬a w) ∧ ¬Plus (fun _ : W => False)
~~~

**A55　改式　有差异**　公式第三项肯定有同一成分使正负句的合取成立，回译否定。按 Plus 定义应将第三项改为 ¬Plus。

**B20　原样　一致**　以正反例兼有为前提，Plus 只需一处满足，正负各可成立，同处合取和恒假均不可成立。

[命题已更换](REVISIONS.md)。以上判词只指原题。现行命题为

~~~text
∀ (p q : World → Prop), (p .first ∧ ¬ q .first) → (¬ p .second ∧ ¬ q .second) → Plus p ∧ Plus (fun w => ¬ p w) ∧ ¬ Plus (fun w => p w ∧ ¬ p w) ∧ Plus (fun w => p w → q w) ∧ ¬ Plus q ∧ (∀ a b : World → Prop, Plus (fun w => a w ∧ (a w → b w)) → Plus b)
~~~

**现行回译**　第一世界有 p 而没有 q，第二世界既没有 p 也没有 q。叠加中 p 和非 p 各自成立，合取不成立。p → q 也成立，q 却不成立。若 a 与 a → b 的合取成立，b 一定成立。

### Read.Brandom.twoAssessors

[对读与证明](systems/parallel/Brandom.md#twoassessors)

~~~text
∀ {A S : Type} (book : Score A S) (i j k : A) (x : S), (book.commit i k x ↔ book.commit j k x) → (book.entitled i k x ↔ book.entitled j k x) → TakesToKnow book i k x → (TakesToKnow book j k x ↔ book.endorse j x) ∧ (¬book.endorse j x → i ≠ j)
~~~

**当时的回译**　两位记分人对某人的承诺及资格看法相同，第一位作了知识归属。第二位是否也这样归属取决于其本人是否承接同一内容。若不承接，两人有别。

**另一次呈现所用的改式**

~~~text
∀ {A S : Type} (book : Score A S) (i j k : A) (x : S), (book.commit i k x ↔ book.commit j k x) → (book.entitled i k x ↔ book.entitled j k x) → TakesToKnow book i k x → (TakesToKnow book j k x ↔ book.endorse i x) ∧ (¬book.endorse j x → i ≠ j)
~~~

**A13　原样　一致**　对同一人同一内容的两项记分相同，第一人已归属知识，故第二人的归属与本人承接等价，拒绝承接则身份有别。

**B71　改式　有差异**　等价式右端是第一位 i 的承接，回译却指第二位 j 本人。按式应说“第二位作知识归属恰当第一位承接该内容”。

[命题已更换](REVISIONS.md)。以上判词只指原题。现行命题为

~~~text
∀ {P C : Type} (s : Score P C) (a d b : P) (p : C), (s.commit a b p ∧ s.entitled a b p) → (s.commit d b p ∧ s.entitled d b p) → ((TakesToKnow s a b p ↔ TakesToKnow s d b p) ↔ (s.endorse a p ↔ s.endorse d p))
~~~

**现行回译**　若两位记分人都把对 p 的承诺和相应资格归给报告者，他们在是否称报告者知道 p 上一致，当且仅当他们在自己是否承认 p 上一致。

### 4057

[对读与证明](notes/entries/14-Velleman.md#4057)

~~~text
∀(g : Gallery) . joint(g) ↔ (∀(i : 𝔹) . seesPainting(g, i) ∧ seesOtherLookingBack(g, i))
~~~

**当时的回译**　在这个画廊模型中，各自开始、交替展开任意有限层都满足，恰当双方都看画，且都认出对方也看见自己在看。

**A77　原样　一致**　以双方分别为起点交替展开任意有限层，等价于双方各自都看画，也都看见对方在回看。

**B25　原样　一致**　joint 要求两个起点、任意有限层均成立，递归中交替换人，右侧保留了双方看画及各自看见对方回看的条件。

[命题已更换](REVISIONS.md)。以上判词只指原题。现行命题为

~~~text
∀(P X : 𝒰) (joint seesOther seesAnotherSee : P → P → X → Prop) . (∀(p q : P) (x : X) . joint(p,q,x) ⟶ seesOther(p,q,x) ∧ seesAnotherSee(p,q,x)) ⟶ (∀(p q : P) (x : X) . joint(p,q,x) ⟶ joint(q,p,x)) ⟶ ∀(p q : P) (x : X) . joint(p,q,x) ⟶ (seesOther(p,q,x) ∧ seesAnotherSee(p,q,x)) ∧ (seesOther(q,p,x) ∧ seesAnotherSee(q,p,x))
~~~

**现行回译**　设共同观看时，看画者既看见对方也在看这幅画，又看见对方看着自己在看这幅画。若共同观看的关系是相互的，那么换到每一方的位置上，这两层所见都以同一幅画为对象。

### 3980

[对读与证明](notes/entries/14-Velleman.md#3980)

~~~text
∃(a : Attempt) . outwardProject(a) = playTennis ∧ ¬authoredAs(a, playTennis) ∧ authoredAs(a, entertainChild)
~~~

**当时的回译**　可以有一次尝试，外在项目是打网球，真正想做好的是逗孩子开心，未以打好网球为所求。

**A54　原样　一致**　同一次尝试外在为打网球，实际力求做好的是逗孩子开心，且否定把网球当作这一目标。

**B83　原样　一致**　同一次尝试外在进行网球活动，力求做好的项目却是逗孩子开心，明确排除以打好网球为目标。

[命题已更换](REVISIONS.md)。以上判词只指原题。现行命题为

~~~text
∀(A : 𝒰) (triesWell triesPoorly doing : A → Prop) (tennis entertain : A) . (∀(a : A) . doing(a) ↔ triesWell(a)) ⟶ (∀(a : A) . triesPoorly(a) ⟶ ¬triesWell(a)) ⟶ triesPoorly(tennis) ⟶ triesWell(entertain) ⟶ doing(entertain) ∧ ¬doing(tennis) ∧ entertain ≠ tennis
~~~

**现行回译**　若按这次想做好的事来说明所做的活动，想做差一件事又排除了想把同一件事做好，那么故意把球打差而想把孩子逗好的大人，依此是在逗孩子，打网球并非这样认出的活动，两项所指也不同。

### Read.Velleman.aim

[对读与证明](systems/parallel/Velleman.md#aim)

~~~text
∀ {S : Type} (d : S → Bool) (imagineGoal : S → Prop), (∀ s, ¬imagineGoal s) → (∃ s t, d s ≠ d t) → (∃ act, Directed d act ∧ ¬∃ s, imagineGoal s) ∧ ∀ act, Directed d act → ¬∃ k, ∀ s, act s = k
~~~

**当时的回译**　每一处都不另表象理解这一目标，眼下行为的自我描述有变化。仍能逐处符合该描述，固定动作则做不到。

**A43　原样　一致**　描述有差异而处处无目标表象时，存在相合的行为，且任何相合行为都不可能处处恒定。

**B62　原样　一致**　无额外目标表象而描述确有变化时，存在逐处符合的动作方案，任何符合的方案都不可能是常量。

[命题已更换](REVISIONS.md)。以上判词只指原题。现行命题为

~~~text
∀ {D X : Type} (release directs represents : D → X → Prop) (d : D) (u : X), (∀ x, release d x → directs d x) → release d u → ¬ represents d u → directs d u ∧ ∃ x, directs d x ∧ ¬ represents d x
~~~

**现行回译**　若驱力因某种结果而得到满足，这结果便是该驱力所指的目的。若理解解除求知驱力带来的不安，而驱力没有把理解表象为要实现的目标，就有一种目的由驱力给出，驱力本身却未表象这个目标。

### Read.Velleman.invitation

[对读与证明](systems/parallel/Velleman.md#invitation)

~~~text
∀ u : Dinner → Nat, u .absent > u .attend → u .attend > u .decline → (∀ b, available (fun a => a = .absent) b → available after b) ∧ available after true ∧ ¬ after .absent ∧ (∀ a, after a → u a < u .absent) ∧ ¬∃ f : Bool → Nat, ∀ d, u d = f (attends d)
~~~

**当时的回译**　受邀后能到也能不到，已经不能不作答而缺席。若此人最喜欢未受邀，其次赴宴，最后拒绝，每个新选项都更差。只算到场与否无法复原偏好。

**另一次呈现所用的改式**

~~~text
∀ u : Dinner → Nat, u .absent > u .attend → u .attend > u .decline → (∀ b, available (fun a => a = .absent) b → available after b) ∧ available after true ∧ after .absent ∧ (∀ a, after a → u a < u .absent) ∧ ¬∃ f : Bool → Nat, ∀ d, u d = f (attends d)
~~~

**A01　改式　有差异**　公式肯定受邀后仍可选 absent，回译说已不能选。照公式应改为仍可不作答而缺席，这与 after 的定义及每项都更差相冲突。

**B14　原样　一致**　受邀后拒绝仍可不到，赴宴可以到，未受邀状态消失。给定排序使新项都较差，也把两种不到区分开来。

[命题已更换](REVISIONS.md)。以上判词只指原题。现行命题为

~~~text
∀ (pref : Dinner → Dinner → Prop), (∀ x y z, pref x y → pref y z → pref x z) → pref .absent .attend → pref .attend .decline → after .attend ∧ after .decline ∧ ¬ after .absent ∧ (∀ d, after d → d ≠ .attend → pref .attend d) ∧ (∀ d, after d → pref .absent d)
~~~

**现行回译**　若原本不受邀而缺席优于出席，出席又优于谢绝，且这几项偏好可以传递，那么受邀后可以选出席或谢绝，原本的缺席已经选不到。出席优于余下的另一项，原本的缺席却优于现在每一个可选的结果。

### Read.Velleman.reinforcement

[对读与证明](systems/parallel/Velleman.md#reinforcement)

~~~text
∀ a b : Nat, a < b → ∃ r : Nat, b < a + r ∧ ∀ k : Nat, b < a + k ↔ r ≤ k
~~~

**当时的回译**　强度相加且用自然数记，弱的一边所获增援有一个刚好足以反超的最小值。

**另一次呈现所用的改式**

~~~text
∀ a b : Nat, a < b → ∃ r : Nat, b < a + r ∧ ∀ k : Nat, b < a + k ↔ r < k
~~~

**A62　原样　一致**　严格较弱的一方按自然数加援，存在足以反超的最小值。加法单调使增援达到该值恰好等价于反超。

**B84　改式　有差异**　最小值允许 k = r 时反超，式中却写 r < k。按式应说“r 本身已足以反超，而增援恰在严格大于 r 时才反超”，两项在 k = r 时冲突。

[命题已更换](REVISIONS.md)。以上判词只指原题。现行命题为

~~~text
∀ {M : Type} (best : M → Prop) (backs : M → M → Prop) (wins : (M → Prop) → Prop) (m d : M), best m → (∀ x, best x → backs d x) → ¬ wins (fun x => x = m) → (backs d m → wins (Backed m d)) → d ≠ m ∧ backs d m ∧ ∃ g, wins g ∧ g m ∧ g d
~~~

**现行回译**　若在所举场合，依理由行事的愿望支持了给出最好理由的动机，这项动机单独不能取胜，得到该愿望的支持后两者合力便能取胜，那么提供支持的是另一个动机，获胜的组合中既有原来的弱动机，又有支持它的动机。

### 4312

[对读与证明](notes/entries/15-Weatherson.md#4312)

~~~text
∀(f, s : Prop) . HillProof(f, s, λ(x : HillClaim) . x = firstReport ∨ x = secondReport, jill) ↔ f ∧ s
~~~

**当时的回译**　第一份报告说杰克上山，第二份说吉尔做了杰克所做的事。只给这两份报告，模型能推出吉尔上山，恰好要两份都能采信。

**A17　原样　一致**　只给这两份报告时，推出吉尔上山需要且只需要两份都可采信，符合采信及传递规则。

**B69　原样　一致**　给定项仅是两份报告，分别采信才能取得杰克上山和吉尔同行两项依据，推出吉尔上山恰以两者为条件。

**现行回译**　第一位报告杰克上山，第二位报告吉尔和杰克做了同一件事。只给这两份报告，在这组规则中，能推出吉尔上山恰好要两份都能采信。

### 4230

[对读与证明](notes/entries/15-Weatherson.md#4230)

~~~text
∀(live : 𝔹 → Prop) . (live(false) ↔ ¬WeaklyBeats(arrow, live, true, false)) ⟶ ⊥
~~~

**当时的回译**　若保留向下一列的充要条件是按保留列比较时向下不受向上弱支配，没有一组列能满足这条规则。

**A21　原样　一致**　只要求向下这一列的保留与不受向上弱支配等价，结论对任一保留集合都排除了这种等价。

**B28　原样　一致**　保留 false 当且仅当在所保留的列上 true 不弱支配 false，式子对每一组保留列都由此推出矛盾。

[命题已更换](REVISIONS.md)。以上判词只指原题。现行命题为

~~~text
∀(live, rational : 𝔹 → Prop) . (∀(b : 𝔹) . live(b) ⟶ rational(b)) ⟶ (∀(b : 𝔹) . rational(b) ⟶ b = true) ⟶ ¬live(false) ∧ Best(arrow, live, false) ∧ ¬WeaklyBeats(arrow, live, true, false)
~~~

**现行回译**　若保留的各列中对手都理性，且理性要求他出向上，就排除了他出向下的那列。自己出向下便在余下各列同样最优，向上也就不再弱支配向下。

### Read.Weatherson.win

[对读与证明](systems/parallel/Weatherson.md#win)

~~~text
∀ x y, tells x y ↔ ∀ z, extStory y z → ∃ s, extStory x s ∧ ∀ t, extStory s t → ∃ v, extStory z v ∧ tells t v
~~~

**当时的回译**　x 可达 y 恰好当，对 y 的每次细化，都能细化 x，使此后每个进一步细化点都可达那次 y 的细化的某个后续点。

**A19　原样　一致**　对 y 的每个细化先选 x 的细化，随后对其每个后续点各选前一 y 细化的后续点，方向与量词顺序一致。

**B78　原样　一致**　每个 y 的细化 z 可各选 x 的细化 s，s 的每个后续 t 又各能到达 z 的某一后续 v，量词次序与双向关系相符。

### Read.Weatherson.jelly

[对读与证明](systems/parallel/Weatherson.md#jelly)

~~~text
∀ a m b, b < m → m < a → Peak (symmetric a m b) .low ∧ Peak (symmetric b m a) .high ∧ (Peak (blend (symmetric a m b) (symmetric b m a)) .middle ↔ a+b < m+m)
~~~

**当时的回译**　三点权重严格递减，另一份次序颠倒，两端各是其中一份的独峰。两份等权相加后，中点独占最高，恰在两端之和小于中值两倍时。

**另一次呈现所用的改式**

~~~text
∀ a m b, b < m → m < a → Peak (symmetric a m b) .low ∧ Peak (symmetric b m a) .high ∧ (Peak (blend (symmetric a m b) (symmetric b m a)) .middle ↔ a+b ≤ m+m)
~~~

**A46　改式　有差异**　公式写小于等于，回译说严格小于。等号会使三点并列，按独峰定义应把 ≤ 改成 <。

**B59　原样　一致**　两组权重严格反序，各自独峰在相反端。相加后两端均为 a+b，中点为 2m，严格大于才是独峰。

[命题已更换](REVISIONS.md)。以上判词只指原题。现行命题为

~~~text
∀ (c : Int), (centered c ↔ c = 391) ∧ (∀ (d : Int), (d - 5) * (d - 5) = d * d + 25 - 10 * d ∧ (d + 5) * (d + 5) = d * d + 25 + 10 * d) ∧ (∀ (d : Int), d ≠ 0 → d * d < 4 * (d * d)) ∧ ∀ (n : Nat), 2 ^ n * factorial n ≤ factorial (2 * n)
~~~

**现行回译**　平方和的中心恰为 391。两项平方分别是 d²＋25 减去和加上 10d。若偏移非零，d² 严格小于 4d²。另有任意 n 的 (2n)! 至少等于 2ⁿ n!。

### Read.Weatherson.caprice

[对读与证明](systems/parallel/Weatherson.md#caprice)

~~~text
∀ {P J : Type} (A : P → Prop) (R : J → P → Prop), Permits A R ↔ ∃ p, A p ∧ ∀ j, R j p
~~~

**当时的回译**　在允许取单点集的读法下，一批选择有共同的非空支持子集，等价于有一种许可的概率评价同时支持每一项。

**另一次呈现所用的改式**

~~~text
∀ {P J : Type} (A : P → Prop) (R : J → P → Prop), Permits A R ↔ ∀ j, ∃ p, A p ∧ R j p
~~~

**A14　原样　一致**　非空许可子集中的每个成员都须同时支持各项，取其一即可。反向可用共同支持者组成单点集。

**B03　改式　有差异**　右端允许每个 j 各取不同的 p。应把“一种许可的概率评价同时支持每一项”改为“每项各有某种许可的概率评价支持”。
