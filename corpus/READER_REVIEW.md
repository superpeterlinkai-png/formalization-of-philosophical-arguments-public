# 读本 548 组公式与回译的逐条评阅

[核对说明](SEMANTICS.md) · [原始评阅和定义摘录](data/reader_review.json) · [重建题本](tools/reader_review.py) · [十七篇读本](systems/README.md)

三次独立开启的同模型会话分别读 196、196、191 题。每次只能看到乱序题号、公式、中文回译，以及按文件查阅的定义摘录。摘录略去注释和证明。原段、解读、范围说明和其他会话的判断都未随题提供。允许保留题意的意译，检查对象、条件、量词、方向、数值以及实例的范围。

548 条读本重构各出现一次。另有 35 条各自替换一处公式，保留同一句回译，给另一会话判断。这些改式的反例和证明可在各篇对读页查到。辨别出这批改动只说明该组检验的结果。同一模型可能在撰写和评阅时沿用相同的理解。

| 评阅时的材料 | 一致 | 有差异 | 存疑 | 题数 |
| --- | ---: | ---: | ---: | ---: |
| 原式和当时的回译 | 538 | 9 | 1 | 548 |
| 改式和同一句回译 | 0 | 35 | 0 | 35 |

原样呈现中，538/548 获判一致（98.2%）。每对原式与回译只给一个会话评阅，故这一列不能用来计算评阅者之间的一致率。

## 评语和修订

下列记录保留当时的字句与判词，修订后没有把原来的评分改成通过。例如书架一项在回译中保留双向条件，再把两本都在架上的摆法放回证明的说明。各条的证明、原文位置与解释范围可从条目链接进入。

### Read.Carnap.fireCover

[对读与证明](systems/parallel/Carnap.md#firecover)

~~~text
∀ N p : Nat, 2 < N → ∃ L : Nat, N - 1 > 1 ∧ N*p < 1*L ∧ 1*L < N*(p+1)
~~~

**评阅时的回译**　等权的 N 种情况仅一场火灾，任给整数保费 p，可取一个损失额使平均损失落在 p 和 p 加一之间，无灾始终更可能。

**M043　有差异**　中文漏掉 N 大于二。N 为二时无灾与火灾等可能，不能说无灾始终更可能。保费范围也应限定非负整数。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀ (w v : Nat) (a b c d : Int), (w:Int)*a + (v:Int)*b > (w:Int)*c + (v:Int)*d ↔ (w:Int)*(a-c) > (v:Int)*(d-b)
~~~

**现行回译**　火灾、未失火的概率权重为 w、v，投保时两项效用为 a、b，不投保时为 c、d。投保的期望效用较高，当且仅当火灾时投保所增的效用乘 w，大于未失火时投保所减的效用乘 v。

### Read.MacFarlane.sorites

[对读与证明](systems/parallel/MacFarlane.md#sorites)

~~~text
∀ g : Nat → Prop, (∀ t, g t → 1 < t) → (∀ t, g t → ∃ n, Boundary t n) ∧ ((∃ n, ∀ t, g t → Boundary t n) ↔ ∃ n, ∀ t, g t → t = n)
~~~

**评阅时的回译**　每个保留的精确门槛都有跨界点。一个数能在所有保留的计划中同时作跨界点，恰在这些计划选定同一个门槛时。

**M189　有差异**　公式先限定所有保留门槛都大于一。中文未限门槛，若保留零，按自然数减法零没有跨界点，首句便失败。

**现行回译**　把门槛取作自然数，且保留的门槛都大于一。每个保留的门槛都有跨界点。存在一个数同时是所有保留门槛的跨界点，当且仅当存在一个数与每个保留门槛都相等。

### Read.MacFarlane.unchangedWorld

[对读与证明](systems/parallel/MacFarlane.md#unchangedworld)

~~~text
∀ {W : Type} (I B : State W) (w : W), I w → B w → (∃ v, I v ∧ ¬ B v) → let P : Sentence W := fun _ _ => True; let Q : Sentence W := fun _ => B; I w ∧ Earlier P Q I w ∧ ¬ Later P Q I
~~~

**评阅时的回译**　在给定世界后件真、信息里另有一处为假时，早期裸后件的判定通过，后期的接受条件未通过。

**P049　有差异**　公式取恒真前件，且给定世界属于信息状态。中文省略了恒真前件，若前件筛掉后件假的世界，后期也可能通过。

**现行回译**　取恒真前件。给定世界属于信息状态，事实后件在这个世界为真，在同一信息状态中的另一个世界为假。把事实后件直接代入，早期定义在给定世界判真，后期定义在这份信息状态下不予接受。

### Read.Russell.threat

[对读与证明](systems/parallel/Russell.md#threat)

~~~text
∃ W U E : Nat → Prop, (∀ i, W i → U i) ∧ (∃ i, W i ∧ U i ∧ E i) ∧ ¬ (∀ i, W i → E i) ∧ ∃ i, ¬ W i ∧ ¬ E i
~~~

**评阅时的回译**　可同时设定世界大战均使用核武器、有一场景发生最坏后果、有战争场景未发生最坏后果、也有无战争且未发生最坏后果的场景。

**P062　有差异**　公式要求最坏后果发生在有世界大战且动用核武器的场景。中文只说有一场景发生，未要求它兼具战争与核武使用。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀ {E : Type} (worldWar hydrogenWar used extinction : E → Prop), (∀ (e : E), worldWar e → used e) → (∀ (e : E), hydrogenWar e → used e) → (∃ (e : E), hydrogenWar e ∧ extinction e) → ¬rulesOut hydrogenWar extinction ∧ (∃ (e : E), used e ∧ extinction e) ∧ (∀ (admissible : E → Prop), rulesOut admissible used → rulesOut admissible worldWar ∧ rulesOut admissible hydrogenWar) ∧ ∀ (admissible : E → Prop), (∃ (e : E), admissible e ∧ worldWar e) → ¬rulesOut admissible used
~~~

**现行回译**　动用氢弹的战争可能使人类灭绝，因而不能担保动用核武器没有这种后果。要确实排除使用核武器，既须排除动用氢弹的战争，又须依决议的判断排除世界大战。只要还容许世界大战，就不能保证不用核武器。

### Read.Spinoza.exclusion

[对读与证明](systems/parallel/Spinoza.md#exclusion)

~~~text
∃ E : Bool → Prop, ∃ A R : Bool → Nat → Prop, (∀ i j, R i j ↔ E i ∧ A i j) ∧ (∀ i j, ¬ R i j) ∧ E true ∧ ¬ E false ∧ ¬ (∀ i, E i → ∃ j, R i j)
~~~

**评阅时的回译**　令共同执政须能力相当并获得准入。若准入普遍被阻，能力相当与不相当两种说明中都可观察不到共同执政。

**P158　有差异**　公式规定共同执政等价于能力相当且准入，并断言两例都未共同执政。能力不相当那例的准入并未限定，中文却把普遍不准入作为条件。

**现行回译**　设某地出现男女共治恰须既有相当的能力又有参与机会。可举两例，处处都未共治，一例能力相当，一例能力不相当。由能力相当未必能推出总有一处共治。

### Read.Spinoza.fifty

[对读与证明](systems/parallel/Spinoza.md#fifty)

~~~text
∀ n : Nat, (∀ k : Nat, n / 50 ≤ k → 100 ≤ k) ↔ 5000 ≤ n
~~~

**评阅时的回译**　若只知道合格数不低于整组数，要由这一下限保证有百人，总数须且只须达到五千。

**P090　有差异**　公式的下限为总数除以五十向下取整。中文未限定每五十人一整组，整组数本身不足以确定五千这一门槛。

**现行回译**　总数 n 每满五十人算一组，余数舍去。任取一个不低于整组数的自然数作为合格人数，它必达一百，当且仅当 n 至少为五千。

### Read.Velleman.reported

[对读与证明](systems/parallel/Velleman.md#reported)

~~~text
(∀ d, record d .source .primary ∧ record d .teller .evidential ∧ ¬record d .teller .primary) ∧ record False .teller .dependent ∧ ¬record True .teller .dependent ∧ ¬∃ f : Prop → Prop, ∀ d, record d .teller .dependent ↔ f (record d .source .primary)
~~~

**评阅时的回译**　保留第三方对内容的责任和转述者对证据的责任。转述者并不承担原始责任。只看第三方是否承认句中内容，决定不了转述者后来有没有从属承诺。

**P150　有差异**　中文保留从属承诺无法由第三方责任决定，却漏了两种情形的方向。式中无异议时有从属承诺，有异议时没有。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀ {P : Type} (principal animator : P) (committed : P → Prop) (introduces : P → P → Prop) (dissent dependent : P → Prop), principal ≠ animator → committed principal → introduces animator principal → (∀ p a, p ≠ a → committed p → introduces a p → ¬ dissent a → dependent a) → committed principal ∧ (¬ dissent animator → dependent animator) ∧ (¬ dependent animator → dissent animator)
~~~

**现行回译**　第三方为消息担保，转述者把这份承诺带进谈话。依照法勒所说的协作原则，若转述者没有立即表示异议，就负有从属承诺。反过来，若他没有这项从属承诺，便须已立即表示异议。

### Read.Weatherson.cutoff

[对读与证明](systems/parallel/Weatherson.md#cutoff)

~~~text
∀ k x y : Int, 0 < k → 8*k ≤ y → y ≤ 17*k → (x < offered k x y ↔ 9*x < 8*k + 8*y) ∧ (x = offered k x y ↔ 9*x = 8*k + 8*y) ∧ (offered k x y < x ↔ 8*k + 8*y < 9*x)
~~~

**评阅时的回译**　上界 y 在二至四又四分之一时，安全所得 x 与配合的预期所得上界相比，严格低、相等、严格高三种关系分别等价于 9x 与 8k 加 8y 的对应关系。

**P036　有差异**　原式要求 k 为正且 8k≤y≤17k。中文未说明把 y 除以 4k 才得二至四又四分之一，直接用 y 改变了适用范围。

**现行回译**　取正整数 k，每单位 4k 格。旧上界 y 在第 8k 至第 17k 格，含两端，按原单位即二至四又四分之一。任给整数格点 x，安全所得 x 低于、等于或高于配合的预期所得上界，分别等价于 9x 低于、等于或高于 8k 加 8y。

### Read.Weatherson.moveTowardTwo

[对读与证明](systems/parallel/Weatherson.md#movetowardtwo)

~~~text
∀ k x y : Int, 0 < k → 8*k < y → y ≤ 17*k → x = offered k x y → 8*k < x ∧ x < y ∧ 9*(x-8*k) = 8*(y-8*k)
~~~

**评阅时的回译**　给定范围内，若有格点 x 恰好无差别，它在二与旧上界之间，超过二的部分为旧差的九分之八。

**M028　存疑**　公式的基准为 8k，差额比例确为九分之八。要把 8k 读作二须约定每单位为 4k 格，摘录未交代该尺度。

**现行回译**　k 为正整数，每单位分成 4k 格，二对应第 8k 格。旧上界 y 高于 8k 且至多为 17k 格。若格点 x 恰好无差别，x 严格落在 8k 与 y 之间，x 离 8k 的格数为 y 离 8k 的格数的九分之八。

### Read.Wittgenstein.shelf

[对读与证明](systems/parallel/Wittgenstein.md#shelf)

~~~text
∃ l r : Bool → Nat, (∀ b, l b < 2 ↔ r b < 2) ∧ l true < l false ∧ r false < r true
~~~

**评阅时的回译**　两本书在两次摆放中都位于第零或第一格，可次序相反。

**M102　有差异**　公式只要求同一本书在两次摆放中是否低于二相同，允许两次都在第二、三格且次序颠倒。中文要求两次都低于二，应把 ↔ 改为 ∧。

[命题已更换](REVISIONS.md)，上述评语仅对原题。现行命题为

~~~text
∀ {Arrangement Book : Type} (has : Arrangement → Book → Prop) (library arranged : Arrangement → Prop), (∀ a, library a → arranged a) → ∀ (x y : Arrangement), (∀ b, has x b ↔ has y b) → library x → ¬ arranged y → (¬ library y ∧ ¬ ∃ f : (Book → Prop) → Prop, ∀ a, library a ↔ f (has a))
~~~

**现行回译**　设书保持某种空间关系是构成图书馆的必要条件。两处有完全相同的书，若第一处构成图书馆而第二处缺了这种关系，第二处便不构成图书馆。单凭有哪些书，也就无法判定这件事。
