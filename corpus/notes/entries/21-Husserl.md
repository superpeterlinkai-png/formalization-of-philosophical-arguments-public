# 胡塞尔　逐条核读

[著述与体系](../../systems/Husserl.md) · [总目](../README.md) · [数据](../readings/21-Husserl.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 依次注意到的 A 至 F

[《论数的概念》（1887），第 27 页](<https://freidok.uni-freiburg.de/files/5870/J0WOc0RQw7a-b8b4/Husserl_Ueber_den_Begriff_der_Zahl.pdf#page=29>)

> Alle diese Unterschiede hebt die logische Bedeutung auf

由 A 数到 F，再从 F 回到 A，注意所经过的次序、某个项目凸显的程度都可以变。胡塞尔说的是这些心理差别在逻辑意义上消失。这里把两次经历各记作一个逐位列举的函数。

### HUS-001

推论　[`orderAndCollection`](../../chapters/Husserl.lean#L7) · [分章原文与回译](../../../catalog/texts/Husserl.md#hus-001)

若同一种重排连续做两次便使每个位置复原，且重排一次时至少有一处换了项目，那么一项在原列举中出现，当且仅当它也在重排后的列举中出现。两次列举从位置到项目的对应却不同。

~~~text
∀ (I A : 𝒰) (v : I → A) (r : I → I) (j : I), (∀ i, r(r(i)) = i) ⟶ v(j) ≠ v(r(j)) ⟶ (∀ a, (∃ i, v(i) = a) ↔ ∃ i, v(r(i)) = a) ∧ v ≠ (λ i ↦ v(r(i)))
~~~

**范围**　倒数符合这两个条件。逐项问是否出现只保留成员，无法从这份记录读出重复了几回。

## 每一步另取一项

[《算术哲学》（1891）第六章，第 110 页](<https://freidok.uni-freiburg.de/files/6159/n_8AJ6nXQxUIp6c0/Husserl_Philosophie_der_Arithmetik_1891.pdf#page=126>)

> Schritt für Schritt ein neues

逐一配对时，要顾及对面的项有没有用过，配到最后又有没有剩下。以第一批每项所配的第二批项目记下配对结果，就能从第二批逐个回查。

### HUS-002

概念与条件　[`freshAndExhaustive`](../../chapters/Husserl.lean#L21) · [分章原文与回译](../../../catalog/texts/Husserl.md#hus-002)

给第一批的每一项配定第二批的一项。不同的项总配到不同项且第二批无遗漏，当且仅当从第二批任取一项，都能在第一批中找到唯一与它相配的项。

~~~text
∀ (A B : 𝒰) (f : A → B), ((∀ i j, f(i) = f(j) ⟶ i = j) ∧ (∀ b, ∃ i, f(i) = b)) ↔ ∀ b, ∃ i, f(i) = b ∧ ∀ j, f(j) = b ⟶ j = i
~~~

**范围**　函数记录配完的情形，没规定取项的先后。用什么特征判作相等，须在配对前另行说明。

## 四个苹果和第四个苹果

[《算术哲学》第一编附录，第 196 页](<https://freidok.uni-freiburg.de/files/6159/n_8AJ6nXQxUIp6c0/Husserl_Philosophie_der_Arithmetik_1891.pdf#page=212>)

> die Anzahl dieser Aepfel sei vier

说这些苹果有四个，换个起头数也一样。若要取出第四个，就得顾及数到它之前已经经过了哪些苹果。

### HUS-003

例证　[`countAndLast`](../../chapters/Husserl.lean#L45) · [分章原文与回译](../../../catalog/texts/Husserl.md#hus-003)

给四个苹果各编一对标记，调换首尾后，两份名单都列全四种标记，长度都是四，末项由双真换成了双假。

~~~text
(∀ a : Apple, a ∈ fourApples ∧ a ∈ fourReordered) ∧ fourApples.length = 4 ∧ fourReordered.length = 4 ∧ fourApples.getLast? = some((true,true)) ∧ fourReordered.getLast? = some((false,false)) ∧ fourApples.getLast? ≠ fourReordered.getLast?
~~~

**范围**　这是一次具体的换序。两位真假值只供辨认苹果，第四个由名单中的位置选出。

## 规范中的「应当」与「不应当」

[《逻辑研究》第一卷《纯粹逻辑学导论》第二版，§14，第 41–42 页](<https://freidok.uni-freiburg.de/files/6096/_BrxMZpVxEzxmst1/Husserl_Logische_Untersuchungen_1_1913.pdf#page=63>)

> Daß sich Sollen und Nichtsollen ausschließen

把应有某特征读作凡符合「好」的尺度者都具备它，把不应有读作凡符合尺度者都缺少它，便可检查这两句全称判断在什么条件下互相排斥。

### HUS-004

校读　[`opposedNorms`](../../chapters/Husserl.lean#L57) · [分章原文与回译](../../../catalog/texts/Husserl.md#hus-004)

任取一种特征，「凡符合『好』的尺度者都具备它」和「凡符合『好』的尺度者都缺少它」这两条规范总是互相排斥，当且仅当论域内至少有一项符合「好」的尺度。

~~~text
∀ (A : 𝒰) (G : A → Prop), (∀ p : A → Prop, ¬ ((∀ x, G(x) ⟶ p(x)) ∧ (∀ x, G(x) ⟶ ¬ p(x)))) ↔ ∃ x, G(x)
~~~

**范围**　若没有合格者，全称条件句会双双空真。这项存在条件来自这里的译法，合格者的范围还取决于怎样选取论域。

## 物种的构造与真

[《纯粹逻辑学导论》§36，第 117–119 页](<https://freidok.uni-freiburg.de/files/6096/_BrxMZpVxEzxmst1/Husserl_Logische_Untersuchungen_1_1913.pdf#page=139>)

> Was wahr ist, ist absolut

胡塞尔审查把真理系于认识者所属物种的说法。他在论证中保持所判的命题相同，又追问不同物种承认或拒斥它的事实对它的真有什么关系。

### HUS-005

概念与条件　[`speciesAndTruth`](../../chapters/Husserl.lean#L69) · [分章原文与回译](../../../catalog/texts/Husserl.md#hus-005)

带物种参数的真关系能统一写成只依命题而定的谓词，当且仅当任取两个物种，每个命题对这两个物种的真值都相同。

~~~text
∀ (S P : 𝒰) (T : S → P → Prop), (∃ V : P → Prop, ∀ s p, T(s,p) ↔ V(p)) ↔ ∀ s t p, T(s,p) ↔ T(t,p)
~~~

**范围**　反向证明取「至少在某物种处为真」。这只表达参数可消去，物种能否认识该命题还没有写进关系。

## 名称的意义和所指

[《逻辑研究》第二卷第一分册第二版，第一研究 §12，第 47–48 页](<https://freidok.uni-freiburg.de/files/6097/fcAUHjjP4Zf5tRle/Husserl_Logische_Untersuchungen_21_1913.pdf#page=58>)

> Verschiedenes bedeuten, aber dasselbe nennen

「耶拿的胜者」和「滑铁卢的败者」都指拿破仑，所说的却各有内容。「一匹马」在不同谈话中保持其意义，可以各指一匹不同的马。因而要把具体使用场合作为记录单位。

### HUS-006

推论　[`meaningAndReference`](../../chapters/Husserl.lean#L80) · [分章原文与回译](../../../catalog/texts/Husserl.md#hus-006)

给出一对同指异义的用例和一对同义异指的用例，就既不能从所指唯一算出每次使用的意义，也不能由意义唯一算出每次的所指。

~~~text
∀ (E M O : 𝒰) (m : E → M) (r : E → O) (a b c d : E), r(a) = r(b) ⟶ m(a) ≠ m(b) ⟶ m(c) = m(d) ⟶ r(c) ≠ r(d) ⟶ ¬ (∃ f : O → M, ∀ x, m(x) = f(r(x))) ∧ ¬ (∃ g : M → O, ∀ x, r(x) = g(m(x)))
~~~

**范围**　两个反例分别排除一个方向。所选用例已有所指，空名称须另作处理。

## 补足关系与部分的相对独立性

[《逻辑研究》第三研究 §14，第三、四定理，第 262–263 页](<https://freidok.uni-freiburg.de/files/6097/fcAUHjjP4Zf5tRle/Husserl_Logische_Untersuchungen_21_1913.pdf#page=273>)

> selbständiger Teil eines selbständigen Teils

考察一个部分相对于一定整体能否独立时，整体的范围会影响结论。这里用依赖关系记下某项所需的补足。若部分包含在整体中，而且整体内凡其所需都已经在部分内，就称它相对于这个整体独立。

### HUS-007

推论　[`independentPart`](../../chapters/Husserl.lean#L96) · [分章原文与回译](../../../catalog/texts/Husserl.md#hus-007)

在同一种补足关系下，若小部分相对于中间部分独立，后者又相对于大整体独立，小部分就相对于大整体独立。

~~~text
∀ (A : 𝒰) (D : A → A → Prop) (p g w : A → Prop), independent(D,p,g) ⟶ independent(D,g,w) ⟶ independent(D,p,w)
~~~

**范围**　在大整体中找到的补足先由第二个条件收进中间部分，再由第一个条件收进小部分。两层沿用同一依赖关系。

### HUS-008

例证　[`smallerWhole`](../../chapters/Husserl.lean#L105) · [分章原文与回译](../../../catalog/texts/Husserl.md#hus-008)

若小部分包含在中间部分内，中间部分又包含在大整体内，那么小部分相对于中间部分不独立，便相对于大整体也不独立。另可在自然数中取出三个逐层严格扩大的范围，使小部分相对于中间部分独立，却相对于大整体不独立。

~~~text
(∀ (A : 𝒰) (D : A → A → Prop) (p g w : A → Prop), (∀ x, p(x) ⟶ g(x)) ⟶ (∀ x, g(x) ⟶ w(x)) ⟶ ¬ independent(D,p,g) ⟶ ¬ independent(D,p,w)) ∧ (∃ (D : ℕ → ℕ → Prop) (p g w : ℕ → Prop), independent(D,p,g) ∧ (∀ x, g(x) ⟶ w(x)) ∧ (∃ x, g(x) ∧ ¬ p(x)) ∧ (∃ y, w(y) ∧ ¬ g(y)) ∧ ¬ independent(D,p,w))
~~~

**范围**　让 0 需要 2 来补足。中间部分只有 0 和 1，添入 2 后，单取 0 的不足才在这个范围里显出。此例落实第四定理括注所限的逆向。

## 表象朱庇特

[《逻辑研究》第五研究 §11，第 373 页](<https://freidok.uni-freiburg.de/files/6097/fcAUHjjP4Zf5tRle/Husserl_Logische_Untersuchungen_21_1913.pdf#page=384>)

> Stelle ich den Gott Jupiter vor

在朱庇特的例子中，胡塞尔细查表象体验中实有的成分。把指向朱庇特的活动记录下来，可以再单独考察有没有现实对象与它相应。

### HUS-009

推论　[`emptyIntention`](../../chapters/Husserl.lean#L127) · [分章原文与回译](../../../catalog/texts/Husserl.md#hus-009)

若表象朱庇特是一次意向活动，却没有任何现实所指，那么并非每一次意向活动都有现实所指，也没有一个定义在所有活动上的函数能为每一次意向活动配上现实所指。

~~~text
∀ (A O : 𝒰) (I : A → Prop) (R : A → O → Prop) (a : A), I(a) ⟶ (∀ x, ¬ R(a,x)) ⟶ ¬ (∀ e, I(e) ⟶ ∃ x, R(e,x)) ∧ ¬ (∃ f : A → O, ∀ e, I(e) ⟶ R(e,f(e)))
~~~

**范围**　模型中作见证的是活动本身，所指关系专表现实指称。由此还看不到活动怎样具有它的意向内容。

## 原初给予的直观及其界限

[《观念》第一卷（1913），§24，第 43–44 页](<https://freidok.uni-freiburg.de/files/5973/wGPLuf1CC2osF-1T/Husserl_Ideen_zu_einer_reinen_Phaenomenologie_1.pdf#page=57>)

> Prinzip aller Prinzipien

「一切原则之原则」把原初给予的直观当作认识的一种正当根据。接受直观所给，还须照它给出的样子来接受，守住所给的界限。检验只选取声称在表达这一所给的描述。

### HUS-010

概念与条件　[`limitsOfGivenness`](../../chapters/Husserl.lean#L138) · [分章原文与回译](../../../catalog/texts/Husserl.md#hus-010)

凡包含全部原初所给内容的范围，也都包含所声称的全部内容，当且仅当所声称的每一项内容本身都已原初地给出。

~~~text
∀ (C : 𝒰) (G Q : C → Prop), (∀ R : C → Prop, (∀ x, G(x) ⟶ R(x)) ⟶ ∀ x, Q(x) ⟶ R(x)) ↔ ∀ x, Q(x) ⟶ G(x)
~~~

**范围**　反推时可以直接取所给内容本身作范围。这个包含条件检验描述的限度，直观何以能提供认识根据仍须看原论证。

## 自然态度的总设定停止起作用

[《观念》第一卷 §32，第 56–57 页，参 §24](<https://freidok.uni-freiburg.de/files/5973/wGPLuf1CC2osF-1T/Husserl_Ideen_zu_einer_reinen_Phaenomenologie_1.pdf#page=70>)

> für unmodifizierte Urteile

胡塞尔注意到，若一概悬搁，一切判断便都失去原样使用的机会。他所限定的悬搁涉及自然态度的总设定及其所含。对世界实在的判断停止使用，原有判断仍可作为经过变更的判断来考察。

### HUS-011

概念与条件　[`limitedSuspension`](../../chapters/Husserl.lean#L151) · [分章原文与回译](../../../catalog/texts/Husserl.md#hus-011)

肯定和否定若同在悬搁范围内，两项都停止原样使用。尚有可照常使用的判断，当且仅当可用判断没有全落入悬搁范围。

~~~text
∀ (C : 𝒰) (u w : C → Prop) (p n : C), w(p) ⟶ w(n) ⟶ ¬ active(u,w,p) ∧ ¬ active(u,w,n) ∧ ((∃ q, active(u,w,q)) ↔ ¬ (∀ q, u(q) ⟶ w(q)))
~~~

**范围**　两项各自落在范围内是给定条件。操作只撤去原有用法，同时保留它们作判断内容的资格。

### HUS-022

推论　[`restrictedClaim`](../../chapters/Husserl.lean#L285) · [分章原文与回译](../../../catalog/texts/Husserl.md#hus-022)

若一个肯定判断与它的否定都在悬搁范围内，另有一项可用的描述在悬搁范围之外，且凡仍起作用的判断都限于所给，那么这一肯定及其否定都停用，这项描述仍起作用，而且落在每个包含所给内容的范围里。

~~~text
∀ (C : 𝒰) (G U W : C → Prop) (p n q : C), W(p) ⟶ W(n) ⟶ U(q) ⟶ ¬ W(q) ⟶ (∀ x, active(U,W,x) ⟶ G(x)) ⟶ ¬ active(U,W,p) ∧ ¬ active(U,W,n) ∧ active(U,W,q) ∧ (∀ R : C → Prop, (∀ x, G(x) ⟶ R(x)) ⟶ R(q))
~~~

**范围**　这是把 §24 用于 §32 所留判断的一次试验。须单独交代这项描述为何还可用、为何受所给范围约束。

## 花园里的苹果树

[《观念》第一卷 §§88–89，第 183–184 页](<https://freidok.uni-freiburg.de/files/5973/wGPLuf1CC2osF-1T/Husserl_Ideen_zu_einer_reinen_Phaenomenologie_1.pdf#page=198>)

> kann nicht abbrennen

悬搁花园中这棵开花的苹果树是否实存，仍能细述它显得怎样美、怎样动人。转到树的燃烧和化学分解，胡塞尔借此标出自然物与这次知觉的意义各自承受得起的述词。

### HUS-012

推论　[`treeAndSense`](../../chapters/Husserl.lean#L165) · [分章原文与回译](../../../catalog/texts/Husserl.md#hus-012)

若树在某种可能情形中会燃烧，而知觉意义在所有情形中都不会燃烧，树和该意义就有别，二者的燃烧条件也不能处处一致。

~~~text
∀ (A W : 𝒰) (B : W → A → Prop) (t s : A), (∃ w, B(w,t)) ⟶ (∀ w, ¬ B(w,s)) ⟶ t ≠ s ∧ ¬ (∀ w, B(w,t) ↔ B(w,s))
~~~

**范围**　一个可能情形已经足以区分。证明把「能烧」和「不能烧」各当作前提，树在此地实存与否仍然悬置。

## 旋律中的一个音也持续

[《内时间意识现象学讲稿》（1928 年刊本），§7 末至 §8 初，第 385 页](<https://freidok.uni-freiburg.de/files/5974/2bmlJKvwRR9TH1Rz/Husserl_Vorlesungen_zur_Phaenomenologie_des_inneren_Zeitbewusstseins.pdf#page=24>)

> Jeder Ton

听旋律时，若说眼下只听到一个音，前面的靠记忆，后面的靠期待，这个说法又会落到单独一个音里面。持续着的音不断有新的现在，刚才的阶段已转入过去。

### HUS-013

推论　[`currentPhase`](../../chapters/Husserl.lean#L173) · [分章原文与回译](../../../catalog/texts/Husserl.md#hus-013)

假定每个阶段都在它自己的时刻作为当下而给出，已经过去的就不再是当下。若到了乙时甲已过去，那么甲在甲时、乙在乙时各是当下，甲在乙时则已过去、不再是当下，甲乙相异。若再限定同一时刻至多有一个阶段是当下，就没有哪个时刻能让所有阶段同时成为当下。

~~~text
∀ (T : 𝒰) (now past : T → T → Prop) (a b : T), (∀ t, now(t,t)) ⟶ past(b,a) ⟶ (∀ t x, past(t,x) ⟶ ¬ now(t,x)) ⟶ now(a,a) ∧ now(b,b) ∧ past(b,a) ∧ ¬ now(b,a) ∧ a ≠ b ∧ ((∀ t x y, now(t,x) ⟶ now(t,y) ⟶ x = y) ⟶ ¬ (∃ t, ∀ x, now(t,x)))
~~~

**范围**　后一句才用到点状现在的假设。「已不当下」仍容许滞留。§8 接着追踪音如何随给予方式的变动保持为同一个音。

## 滞留所需的先行知觉

[《内时间意识现象学讲稿》§13，第 393–394 页](<https://freidok.uni-freiburg.de/files/5974/2bmlJKvwRR9TH1Rz/Husserl_Vorlesungen_zur_Phaenomenologie_des_inneren_Zeitbewusstseins.pdf#page=32>)

> Evidenz der Retention

胡塞尔回应了对一件从未发生的事也能有记忆的异议。就超越对象而言，先前可能有过对它的知觉，即便当时没有特地注意。发生过这样的知觉和外部事件发生过，要分开记录。

### HUS-014

反例　[`retentionAndEvent`](../../chapters/Husserl.lean#L189) · [分章原文与回译](../../../catalog/texts/Husserl.md#hus-014)

若每次滞留都须先有对该主题的知觉，记录的起点就没有滞留。可以有一段满足这一条件的经历，零时有知觉，下一时刻有滞留，外部事件却始终没有发生，因而并非每次滞留之前都发生过相应的外部事件。

~~~text
(∀ R P : ℕ → Prop, prior(R,P) ⟶ ¬ R(0)) ∧ (∃ R P E : ℕ → Prop, prior(R,P) ∧ R(1) ∧ (∀ t, ¬ E(t)) ∧ ¬ prior(R,E))
~~~

**范围**　起点是所设历史的开端。取两个位置便足以检查所需前件，滞留的连续变样及内在对象的情形还在此例之外。

## 理论同真所需的相容

[《形式逻辑和先验逻辑》（1929），§§14–15，第 48–49 页](<https://freidok.uni-freiburg.de/files/6005/6eR9R6csuD39sjOF/Husserl_Formale_und_transzendentale_Logik.pdf#page=59>)

> Wesensbedingung möglicher Wahrheit

对一套判断能否一致的考察，在它可能为真的条件中占有一席。这里先抓住最直接的矛盾，即理论把一项判断连同其否定都收了进来。

### HUS-015

推论　[`truthAndConsistency`](../../chapters/Husserl.lean#L204) · [分章原文与回译](../../../catalog/texts/Husserl.md#hus-015)

若无论在哪一种情形，判断的否定一旦成立就排除相应判断，而有同一种情形使理论中的判断全部成立，那么理论就不会同时收有一项判断及其否定。

~~~text
∀ (J W : 𝒰) (H : W → J → Prop) (n : J → J) (G : J → Prop), (∀ w j, H(w,n(j)) ⟶ ¬ H(w,j)) ⟶ (∃ w, ∀ j, G(j) ⟶ H(w,j)) ⟶ ¬ (∃ j, G(j) ∧ G(n(j)))
~~~

**范围**　全体共用同一情形是关键。要涵盖推导后才出现的矛盾，还得给出推导怎样保真。

## 三角形的内角和等于红色

[《形式逻辑和先验逻辑》§90，第 195–196 页](<https://freidok.uni-freiburg.de/files/6005/6eR9R6csuD39sjOF/Husserl_Formale_und_transzendentale_Logik.pdf#page=206>)

> gleich der Farbe rot

这个句子具备陈述的语法形式。考察其材料时，角度的和与红色却没有在同一经验领域中彼此印证或抵触的条件。

### HUS-016

校读　[`restrictedBivalence`](../../chapters/Husserl.lean#L215) · [分章原文与回译](../../../catalog/texts/Husserl.md#hus-016)

设证实与判为相抵触都要求主、谓项有共同的经验领域。若在「三角形的内角和等于红色」这一判断中，主、谓项不属任何共同的经验领域，那么它既不能得到证实，也不能被判为相抵触。因此，并非每个合乎语法的判断都能得到二者之一的判定。

~~~text
∀ (J X : 𝒰) (S P : J → X → Prop) (pos neg : J → Prop) (red : J), (∀ j, pos(j) ⟶ ∃ x, S(j,x) ∧ P(j,x)) ⟶ (∀ j, neg(j) ⟶ ∃ x, S(j,x) ∧ P(j,x)) ⟶ (∀ x, S(red,x) ⟶ ¬ P(red,x)) ⟶ ¬ pos(red) ∧ ¬ neg(red) ∧ ¬ (∀ j, pos(j) ∨ neg(j))
~~~

**范围**　「判为相抵触」是单独的谓词。把它径写成「证实」的逻辑否定，便会删掉两种判定共有的那项要求。

## 本质直观和研究的严格性

[《哲学作为严格的科学》，《逻各斯》第一卷（1910–1911），第 340–341 页](<https://archive.org/details/logoszeitschrift1910/page/n348/mode/1up>)

> ohne den Apparat der Schlüsse und Beweise

数学物理学大量使用间接方法，容易使人低估直接把握的价值。胡塞尔把现象学的本质把握列为可以取得严格认识的研究方式，特地提到它能省去推论和证明的装置。

### HUS-017

推论　[`rigorAndMethod`](../../chapters/Husserl.lean#L229) · [分章原文与回译](../../../catalog/texts/Husserl.md#hus-017)

若有一次未经推论证明、由直接直观取得的严格认识，就并非一切严格认识都用到了推论证明。而对严格认识的每一项必要条件，都能找到由直接直观取得、满足该条件且未使用推论证明的实例。

~~~text
∀ (A : 𝒰) (D P K : A → Prop), (∃ x, D(x) ∧ K(x) ∧ ¬ P(x)) ⟶ ¬ (∀ x, K(x) ⟶ P(x)) ∧ (∀ C : A → Prop, (∀ x, K(x) ⟶ C(x)) ⟶ ∃ x, D(x) ∧ C(x) ∧ ¬ P(x))
~~~

**范围**　须先有符合三项规定的实例。这里考察这次实际上用了什么方法，保留日后还能给出证明的可能。

## 园中的乌鸫飞起来了

[《逻辑研究》第二卷第二分册第二版（1921），第六研究 §4，第 14–16 页](<https://freidok.uni-freiburg.de/files/6158/qKt37Hjm98ZK_G98/Husserl_Logische_Untersuchungen_22_1921.pdf#page=27>)

> eine Amsel fliegt auf

望向花园时，可以说乌鸫飞起来了，也可以说眼前这只鸟是黑的。听者又能在没有看见这番景象时听懂第一句话。这两处变化使表达意义的活动得以另外考察。

### HUS-018

推论　[`blackbird`](../../chapters/Husserl.lean#L238) · [分章原文与回译](../../../catalog/texts/Husserl.md#hus-018)

设两次表达都伴有同一个知觉，意义却不同。听者领会了第一种意义，却没有任何知觉伴随这次领会。由此可见，具有第一种意义的用例未必有知觉相伴。即使只考察有知觉相伴的用例，也没有一个函数能单凭所伴的知觉给出每个用例的意义。

~~~text
∀ (A O M : 𝒰) (p : A → Option O) (m : A → M) (a b c : A) (o : O), p(a) = some(o) ⟶ p(b) = some(o) ⟶ m(a) ≠ m(b) ⟶ p(c) = none ⟶ m(c) = m(a) ⟶ ¬ (∀ x, m(x) = m(a) ⟶ ∃ t, p(x) = some(t)) ∧ ¬ (∃ f : O → M, ∀ x t, p(x) = some(t) ⟶ m(x) = f(t))
~~~

**范围**　听者这一例的伴随知觉一栏为空（none），用来检验知觉是否必需。说者的两种表达检验知觉是否足以决定意义。听懂与亲见所给的充实程度在这里还没有分级。

## 闭眼后再看那张桌子

[《观念》第一卷 §41，第 73–74 页](<https://freidok.uni-freiburg.de/files/5973/wGPLuf1CC2osF-1T/Husserl_Ideen_zu_einer_reinen_Phaenomenologie_1.pdf#page=88>)

> Wahrnehmung mit der Erinnerung

绕着桌子走，闭眼，再睁开。新知觉与记忆综合起来，桌子被意识为原来那一张。即便让桌子的颜色保持不变，它也显现于不断过渡的色调中。

### HUS-019

概念与条件　[`tableRevisited`](../../chapters/Husserl.lean#L253) · [分章原文与回译](../../../catalog/texts/Husserl.md#hus-019)

给出两个不同的活动，并给出它们把所见认作同一物的综合关系，就有同指一物的不同活动，不能凭这种综合关系把两次活动等同。

~~~text
∀ (A : 𝒰) (same : A → A → Prop) (a b : A), same(a,b) ⟶ a ≠ b ⟶ (∃ x y, same(x,y) ∧ x ≠ y) ∧ ¬ (∀ x y, same(x,y) ⟶ x = y)
~~~

**范围**　同一性在此取「被意识为同一」的意义。证明以综合已经发生为起点，尚未分析记忆怎样参与。

### HUS-020

推论　[`shiftingProfiles`](../../chapters/Husserl.lean#L259) · [分章原文与回译](../../../catalog/texts/Husserl.md#hus-020)

若两次活动意指同一对象，显现样态却不同，就有意指同一对象的两次相异活动，也没有一个函数能单凭所意指的对象给出每一次活动的显现样态。

~~~text
∀ (A O P : 𝒰) (obj : A → O) (view : A → P) (a b : A), obj(a) = obj(b) ⟶ view(a) ≠ view(b) ⟶ (∃ x y, obj(x) = obj(y) ∧ x ≠ y) ∧ ¬ ∃ f : O → P, ∀ x, view(x) = f(obj(x))
~~~

**范围**　两次取样显示变异就够了。§41 描写的连续过渡还要求考察其间诸相如何相接。

## 随知觉开展而显露的侧面

[《观念》第一卷 §44，第 80 页，合读 §24](<https://freidok.uni-freiburg.de/files/5973/wGPLuf1CC2osF-1T/Husserl_Ideen_zu_einer_reinen_Phaenomenologie_1.pdf#page=94>)

> Horizont uneigentlicher »Mitgegebenheit«

当前真正呈现的部分周围，还有以不确定方式一道给出的视域。知觉继续时，原来只是附带意指的一面显现出来，原来清楚的又能转暗。下面只取其中能继续转向新侧面这一点。

### HUS-021

推论　[`sidesAlternate`](../../chapters/Husserl.lean#L270) · [分章原文与回译](../../../catalog/texts/Husserl.md#hus-021)

设凡属一次知觉的视域的侧面，都未在该次知觉中直接呈现。从每次知觉又都能转向另一次，使原来视域中的某一面直接呈现。那么每次都能转向一种呈现了本次未见侧面的知觉，也没有哪一次知觉已经直接呈现了各次知觉中能见到的全部侧面。

~~~text
∀ (A S : 𝒰) (shown horizon : A → S → Prop) (accessible : A → A → Prop), (∀ a s, horizon(a,s) ⟶ ¬ shown(a,s)) ⟶ (∀ a, ∃ b s, accessible(a,b) ∧ horizon(a,s) ∧ shown(b,s)) ⟶ (∀ a, ∃ b s, accessible(a,b) ∧ ¬ shown(a,s) ∧ shown(b,s)) ∧ ¬ (∃ a, ∀ s, (∃ b, shown(b,s)) ⟶ shown(a,s))
~~~

**范围**　每次只要求有一面能显出。旧侧面可以再现，某段实际知觉历程也可以中止。

### HUS-023

推论　[`presentAndPossible`](../../chapters/Husserl.lean#L296) · [分章原文与回译](../../../catalog/texts/Husserl.md#hus-023)

设视域中的侧面在本次知觉中都未直接呈现，而且从每一次知觉都能转向另一次，让原来视域中的某一面直接呈现。那么没有哪一次知觉能使凡包含它直接所见的范围，也都包含各次知觉中能够直接见到的全部侧面。

~~~text
∀ (A S : 𝒰) (shown horizon : A → S → Prop) (accessible : A → A → Prop), (∀ a s, horizon(a,s) ⟶ ¬ shown(a,s)) ⟶ (∀ a, ∃ b s, accessible(a,b) ∧ horizon(a,s) ∧ shown(b,s)) ⟶ ¬ (∃ a, ∀ R : S → Prop, (∀ s, shown(a,s) ⟶ R(s)) ⟶ ∀ s, (∃ b, shown(b,s)) ⟶ R(s))
~~~

**范围**　把 §24 的限度用在「现在直接看见」的报告上，取眼下显出的侧面本身作检验范围即可。共同意指的物仍可超出这次所见。
