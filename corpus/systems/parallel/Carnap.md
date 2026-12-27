# 卡尔纳普　逐项对读与反例

[回到本章](../Carnap.md) · [总目](../README.md) · [定义与证明](../arguments/Carnap.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 三维空间与一阶决定关系

### dimensions

[〈空间的三维性与因果性〉1924，印本第 129 页](<https://www.phil.cmu.edu/projects/carnap/editorial/scan_galleries/1924-1%20Dredimensionalitat%20des%20Raumes%20und%20Kausalitat.pdf#page=25>) · [正文第 43 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L43) · [Lean 第 174 行](../arguments/Carnap.lean#L174)

> mindestens gleich 4

至少为四

原刊与转写本页图同为 p ≥ 3。p 是通过 E 的各自由类在 E 处的最大维数。给定齐次一阶的决定关系，据此重算总维数下界。

~~~lean
∀ D p : Nat, 3 ≤ p → D = p + 1 → 4 ≤ D ∧ (D = 4 ↔ p = 3)
~~~

**回译**　最大值 p 至少为三，决定度为一，因而总维数至少为四。恰为四还要求 p 恰为三。

**范围**　以 p 至少为三和总维数比 p 大一为前提。从感觉到物理项的配属，以及保留邻近关系的区域是否足够大，仍须分别论证。

### moreSpace

[同文第 129 页末至第 130 页](<https://www.phil.cmu.edu/projects/carnap/editorial/scan_galleries/1924-1%20Dredimensionalitat%20des%20Raumes%20und%20Kausalitat.pdf#page=25>) · [正文第 43 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L43) · [Lean 第 177 行](../arguments/Carnap.lean#L177)

> nicht weniger als drei Dimensionen

不少于三维

原文末段先说空间至少三维，又以空间不超过三维推出决定度至多为一。本例只检验前一个推断容许的取值。

~~~lean
∃ s p : Nat, 3 ≤ p ∧ s + 1 = p + 1 ∧ 3 < s
~~~

**回译**　固定一个时间维，存在大于三的空间维数 s 和至少为三的最大自由类维数 p，满足 s＋1＝p＋1。

**范围**　取四个空间维、一个时间维，令 p 等于四。这里只给数字，尚未给出满足物理和感觉配属条件的实例。

## 恰好一半的交叠

### smallerSide

[《世界的逻辑构造》德文转写本 §112 页 153，虚拟构造](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=44>) · [正文第 89 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L89) · [Lean 第 5 行](../arguments/Carnap.lean#L5)

> mindestens die Hälfte des einen

至少占其中一圈的一半

虚拟构造据交集占任一圈的比例决定是否分割。按定义检验其中一个圈能否作质类，要以这个候选类本身为分母。

~~~lean
∃ n a b : Nat, 0 < n ∧ n < b ∧ b < a ∧ 2*n > b ∧ ¬ (2*n ≥ a)
~~~

**回译**　有正的交集数，小于两圈各自的大小，超过小圈一半，又不到大圈一半。

**范围**　八项和五项的两圈共三项。这里只比较两种算法用的分母，三既超过五的一半又不到八的一半，恰等于一半时怎样办不影响此例。

**编者另设的条件检验**　在刻意避开恰好一半的试验中，把交集超过小圈一半改成超过大圈一半，仍保留它不到大圈一半的条件。

~~~lean
∃ n a b : Nat, 0 < n ∧ n < b ∧ b < a ∧ 2*n > a ∧ ¬ (2*n ≥ a)
~~~

[反例与反证](../arguments/Carnap.lean#L393)　原例交集三项，小圈五项，大圈八项。若要求同时超过大圈一半又不到其一半，无论换哪组数都无法做到。

### outsideTest

[《构造》§81 页 115，参 §112](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=6>) · [正文第 91 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L91) · [Lean 第 16 行](../arguments/Carnap.lean#L16)

> zu dem x aber nicht gehört

那个圈又不含类外的 x

§81 想用逐项排除保证选到尽可能大的类。先把这条要求写成取交，再看一个交集本身也能满足它。

~~~lean
∀ {A : Type} (C : (A → Prop) → Prop) (K : A → Prop), (∀ u, ¬ K u → ∃ d, C d ∧ (∀ z, K z → d z) ∧ ¬ d u) ↔ ∀ u, K u ↔ Envelope C K u
~~~

**回译**　逐个排除类外项，恰好要求 K 等于所有包住 K 的圈的交。

**范围**　用经典逻辑。若没有圈包住 K，空族的交是全域。给定类外项才能由此条件取得一个包围圈。第一条所用的比例还要另查。

## 记录句、观察和检验的终点

### pendulum

[〈论记录句〉摆的例子，P4，转写本第 10–11 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1932-7.pdf#page=11>) · [正文第 183 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L183) · [Lean 第 56 行](../arguments/Carnap.lean#L56)

> 20 Tb = 63

二十个周期共六十三秒

卡尔纳普把约数相差的百分之一秒同装置的观测精度相比，又让 P4 的钟表读数接受进一步检验。

~~~lean
∀ b e : Nat, 20*b = 6300 → b = 315 ∧ ((b ≤ 314 + e ∧ 314 ≤ b + e) ↔ 1 ≤ e)
~~~

**回译**　以百分之一秒计时，记录给出 315。若容差含端点，相对于 314 的比较通过恰在容差至少为 1 时。

**范围**　转写本正文写重力加速度 980，式中写 981，按摆长 245.3 厘米均可近取 3.14 秒。证明从这个约数和另设的含端点容差起算。

### conflict

[〈真与经受检验〉1936，第 21 页，第二步](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1936-5.pdf#page=4>) · [正文第 189 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L189) · [Lean 第 182 行](../arguments/Carnap.lean#L182)

> mindestens einer

至少一条

由观察提出一句话以后，查它能否同已经接受的句子共同成立。证明计算的是这第二步的后果。

~~~lean
∀ {S W : Type} (V : S → W → Prop) (before after : S → Prop) (n : S), (¬ ∃ w, V n w ∧ ∀ s, before s → V s w) → (∃ w, ∀ s, after s → V s w) → ¬ after n ∨ ∃ s, before s ∧ ¬ after s
~~~

**回译**　新句连同旧句全体没有共同成立情形，留下的句子却有，就必少了新句或至少一条旧句。

**范围**　要求复查后的句子有共同成立的情形，容许增添新句。保留哪一次观察，要靠查看观察和记录的条件决定。

## 铁棒热膨胀的两份推导

### closure

[《语义学笔记》，1972 年刊本，V（5）至（8）](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1972-1.pdf#page=5>) · [正文第 203 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L203) · [Lean 第 202 行](../arguments/Carnap.lean#L202)

> direct derivability

直接可导关系

从初始句和前提出发，对直接可导关系封闭。这里把每次使用两条输入的规则写成有限推导树。

~~~lean
∀ {S : Type} (A B : S → Prop) (R : S → S → S → Prop) (q : S), Derivable A B R q ↔ ∀ K : S → Prop, (∀ x, A x → K x) → (∀ x, B x → K x) → (∀ x y z, R x y z → K x → K y → K z) → K q
~~~

**回译**　能从初始句和前提出发按规则得到 q，恰好等于每个含初始句和前提、对一步规则封闭的类都收 q。前提为空就只从初始句出发。

**范围**　反向取所有有推导树的句子作封闭类。所取的是句子组成的类，求交时用到每一个符合条件的类。

### switchLaw

[《逻辑和数学的基础》1939，§§19、23，D1 与 D2](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1939-1.pdf#page=61>) · [正文第 203 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L203) · [Lean 第 217 行](../arguments/Carnap.lean#L217)

> the axioms of the calculus

演算的公理

D1 把物理定律同单称测量报告一起列为前提。D2 把定律列为公理，同样的观察报告便足以在这套演算中推出预测。

~~~lean
∀ {S : Type} (A L E : S → Prop) (R : S → S → S → Prop) (p : S), Derivable A (fun s => E s ∨ L s) R p ↔ Derivable (fun s => A s ∨ L s) E R p
~~~

**回译**　固定数学初始句、物理定律、测量记录和规则，物理定律作前提或作初始句，能推出同样的句子。

**范围**　两次可用的句子合起来相同，规则也相同。D2 的公理中已包括需要用经验检验的物理定律。

### rod

[同书第 201–202 页 D2（1）至（14）](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1939-1.pdf#page=62>) · [正文第 205 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L205) · [Lean 第 230 行](../arguments/Carnap.lean#L230)

> 0.6 cm

零点六厘米

转写本 D2 第 12 行回引自身，照式中所用的初长改取第 5 行。代入两次温度和膨胀系数复算预言的伸长。

~~~lean
∀ (S F : Prop) (a b l r k : Int), expansion S a b l r k → (S → F → k = 12) → S → F → a = 300 → b = 350 → l = 10000 → r-l = 6
~~~

**回译**　在这次测量上代入线性热胀律和铁的系数，初长一万毫米、温标从三百到三百五十，增长六毫米。

**范围**　只实例化两时点。固态和铁是材料前提，系数以百万分之一为单位。检验预测还须另量末长。

### withoutFive

[同书 D2（5）（9）（11）（12）](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1939-1.pdf#page=61>) · [正文第 205 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L205) · [Lean 第 239 行](../arguments/Carnap.lean#L239)

> lg (c, 0) = 1,000

初长为一千厘米

第 9 行留下原长变量，第 11 行只给铁的系数。去掉第 5 行，另给相同材料、相同温差而初长不同的铁棒。

~~~lean
∃ l r : Int, 0 < l ∧ expansion True 300 350 l r 12 ∧ r-l ≠ 6
~~~

**回译**　初长可改为二万毫米，末长二万零十二毫米，同温差、同系数，满足该律而增量不同。

**范围**　这根铁棒只检验漏去初长的推导。自引见所链转写本，未据此推定初版的印字。

## 昨天烧掉的火柴

### burnt

[〈可检验性与意义〉上，§7 页 440](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1936-10a.pdf#page=22>) · [正文第 209 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L209) · [Lean 第 64 行](../arguments/Carnap.lean#L64)

> a certain match

一根火柴

昨天烧掉的火柴从未入水。按定义 D 它竟是可溶的。改成仅在实际试验时要求符合，留出两种赋值。

~~~lean
∀ {I : Type} (wet sol : I → Prop), (∀ i, ¬ wet i) → (∀ i, wet i → sol i) ∧ Trial wet sol True ∧ Trial wet sol False
~~~

**回译**　从来没有入水，每次入水都溶解的条件句就成立。把可溶判真或判假都符合此物的带条件双向式。

**范围**　§8 定义 10(c) 要求试验条件在逻辑上和物理上可能。§9 由同种木材的试验作判断，还要借经验规律。

### linked

[〈可检验性与意义〉上，页 444–445，电流强度](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1936-10a.pdf#page=26>) · [正文第 211 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L211) · [Lean 第 70 行](../arguments/Carnap.lean#L70)

> several bilateral reduction sentences

几条双向还原句

以不同方法测电流强度，磁针偏转与单位时间的析银量须彼此配合。同一判定对多条还原句都适用，就能约束已有观察词所说的结果。

~~~lean
∀ {I : Type} (on yes : I → Prop), (∃ d : Prop, Trial on yes d) ↔ ∀ i j, on i → on j → (yes i ↔ yes j)
~~~

**回译**　给每种满足条件的试验找同一个二值判定，恰好需要这些试验的结果两两等值。

**范围**　把原来的定量函数简化为同一对象在同一状态下是否达到同一档。没有一次符合试验条件时，结果两两相符也会空真。

## 状态描述、内涵与意义公设

### jack

[〈意义公设〉第 65 页例 (2)，第 67 页 P₁，第 69 页定义 (6)](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1952-5.pdf#page=1>) · [正文第 225 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L225) · [Lean 第 82 行](../arguments/Carnap.lean#L82)

> If Jack is a bachelor

如果杰克是单身汉

杰克这一句能否同排中式一起算分析真，取决于是否把 B 与 M 的不相容写进语言的规定。

~~~lean
∀ {A : Type} (x : A), (∀ B M : A → Prop, (∀ y, B y → ¬ M y) → B x → ¬ M x) ∧ ¬ (∀ B M : A → Prop, B x → ¬ M x)
~~~

**回译**　遵守排斥公设的每个解释都排除杰克既 B 又 M，放开对解释的限制就做不到。

**范围**　P₁ 只排除同时单身且已婚。第 68 页以“乌鸦”是否蕴涵“黑”说明如何选定一条意义公设。

## 编词典时的例证和反应倾向

### horse

[〈自然语言中的意义与同义〉1955，第 38 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1955-3.pdf#page=6>) · [正文第 229 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L229) · [Lean 第 244 行](../arguments/Carnap.lean#L244)

> horse or unicorn

马或独角兽

两份词典把 Pferd 分别译作“马”和“马或独角兽”。把两种译法对实有对象的预期写出，确定何时单靠这些对象分不开译法。

~~~lean
∀ {D : Type} (A H U : D → Prop), (∀ x, A x → (H x ↔ H x ∨ U x)) ↔ ∀ x, A x → U x → H x
~~~

**回译**　实有范围内两种译法同用，当且仅当实有事例中凡独角兽也都算马。

**范围**　卡尔纳普给的充分条件是现实中没有独角兽。本式容许实际考查的独角兽也都算马。词典是否合乎卡尔的用法还需另查。

### drawings

[同文第 38 页，给卡尔看图](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1955-3.pdf#page=6>) · [正文第 231 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L231) · [Lean 第 250 行](../arguments/Carnap.lean#L250)

> a picture

一幅图

语言学家给卡尔看图，请他把 Pferd 用到图中设想的动物上。两种译法在实物上无从辨别时，图中动物仍可使预期分开。

~~~lean
∃ A H U : Bool → Prop, (∃ x, A x ∧ H x) ∧ (∀ x, A x → ¬ U x) ∧ (∀ x, A x → (H x ↔ H x ∨ U x)) ∧ ∃ y, ¬ A y ∧ (H y ∨ U y) ∧ ¬ H y
~~~

**回译**　有真马而没有真实独角兽时，两读可在全部实物上一致，在一个非现实样例上分开。

**范围**　把设想的独角兽放在马的范围外。实际应答将支持哪一种译法，取决于卡尔怎样回答。

### vague

[同文第 42 页，关于模糊性的补充](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1955-3.pdf#page=10>) · [正文第 233 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L233) · [Lean 第 258 行](../arguments/Carnap.lean#L258)

> zone of vagueness

未定地带

原文为同一说者在一定时间分别规定可引起肯定和否定的两种性质，二者之外还可能有未定地带。

~~~lean
∀ {X : Type} (Y N : X → Prop), (∀ x, Y x → ¬ N x) → ((∀ x, N x ↔ ¬ Y x) ↔ ¬ ∃ x, ¬ Y x ∧ ¬ N x)
~~~

**回译**　两种反应互斥时，否定区等于肯定区的补集，当且仅当不存在两种反应都没有的样例。

**范围**　取经典逻辑，假定肯定和否定倾向互斥。原式限于表示可观察性质的物谓词。一次没有应答仍不足以证明缺少相应倾向。

### responses

[〈论信念句〉页 129–130，(iii) 与 (iv)](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1955-1.pdf#page=3>) · [正文第 237 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L237) · [Lean 第 89 行](../arguments/Carnap.lean#L89)

> one of his responses is non-indicative

他有一次应答未能表明所信

梅茨指出，即便 D 与 D′ 同义，也可能得到相反应答。据卡尔纳普转述，丘奇建议放弃把肯定应答当作信念的决定性证据。

~~~lean
∀ u v good₁ good₂ : Prop, (u ↔ v) → (good₁ → u) → (good₂ → ¬ v) → ¬ (good₁ ∧ good₂)
~~~

**回译**　若两项所信同进退，第一次应答若可靠便信前者，第二次若可靠便不信后者，两次不能都可靠。

**范围**　两项所信同进退是前提。这里的可靠指足以断定相信或不信。原文还容许应答给相信某句的假设以不同程度的支持。

### allSamples

[《构造》第二版序，署 1961 年 3 月，XXI–XXII 页](<https://assets.meiner.de/Medien-Dateien/9783787314645.pdf#page=18>) · [正文第 243 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L243) · [Lean 第 36 行](../arguments/Carnap.lean#L36)

> mit Notwendigkeit

外延相等须有必然性

再版序要求替换所据的外延相等由逻辑规则或自然规律保证。把这两种根据容许的情形先规定下来。

~~~lean
∀ {S X : Type} (allowed : S → Prop) (P Q : S → X → Prop), (∀ s, allowed s → ∀ x, P s x ↔ Q s x) ↔ ∀ sample : S → X → Prop, (∀ s x, sample s x → allowed s) → ((∃ s x, sample s x ∧ P s x) ↔ ∃ s x, sample s x ∧ Q s x)
~~~

**回译**　每种许可情形中逐物同外延，等价于每份只取许可情形的样本对有没有符合项给出相同结果。

**范围**　反向证明能单取一物在一种情形下作样本，连实际从未遇见的情形也包括在内。关于正常视觉的规律得另凭经验查明。

## 观察语言和理论词的相互规定

### addsEvidence

[〈理论概念的方法论性质〉D1(c)–(e)，页 51](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1956-4.pdf#page=14>) · [正文第 257 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L257) · [Lean 第 95 行](../arguments/Carnap.lean#L95)

> is not logically implied

原先还不蕴涵

把理论公设、对应规则及辅助假设合为背景，看加上关于 M 的假设后是否多出一个可推出的观察句。

~~~lean
∀ {M : Type} (b s q : M → Prop), ((∃ m, b m ∧ s m) ∧ (∀ m, b m → s m → q m) ∧ ¬ (∀ m, b m → q m)) ↔ ((∀ m, b m → s m → q m) ∧ ∃ i j, (b i ∧ s i ∧ q i) ∧ (b j ∧ ¬ s j ∧ ¬ q j))
~~~

**回译**　在背景加新假设推出观察句的条件下，合起来相容且背景不独自推出，等价于背景容许新假设和观察都真的情形，也容许两者都假的情形。

**范围**　用经典逻辑把相容读作有模型。两模型只须同满足背景。D1(a)(b) 限定两个假设各能用什么词，D2 又限制辅助假设中各词进入的次序。

### project

[〈观察语言和理论语言〉页 245，(2)](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1959-2.pdf#page=10>) · [正文第 265 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L265) · [Lean 第 117 行](../arguments/Carnap.lean#L117)

> Jeder Satz ohne T-Terme

每个不含理论术语的句子

用适当类型的变项统一替换理论词并加存在量词。比较原理论和拉姆齐句所蕴涵的不含理论词的句子。

~~~lean
∀ {B F : Type} (theory : B → F → Prop) (q : B → Prop), (∀ b f, theory b f → q b) ↔ ∀ b, Ramsey theory b → q b
~~~

**回译**　仅依赖观察解释的结论在每个理论模型中成立，等价于它在每个能扩充成理论模型的观察解释中成立。

**范围**　理论解释的类型须收尽允许的扩充。量化这些解释仍可用到数、类等数学对象，见卡尔纳普 1963 年答亨佩尔第 963 页。

**编者另设的条件检验**　把观察解释可以扩充成某个理论模型，读成它的每个扩充都得是理论模型。

~~~lean
∀ {B F : Type} (theory : B → F → Prop) (q : B → Prop), (∀ b f, theory b f → q b) ↔ ∀ b, (∀ f, theory b f) → q b
~~~

[反例与反证](../arguments/Carnap.lean#L399)　固定观察解释，两个扩充恰有一个满足理论。用恒假作观察结论，全称化后的右边空真，左边却有反例。

### rebuild

[〈观察语言和理论语言〉页 246，(3a)](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1959-2.pdf#page=11>) · [正文第 267 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L267) · [Lean 第 121 行](../arguments/Carnap.lean#L121)

> Die Konjunktion

两句合取

综合公设 R 说存在某种合适扩充。分析公设 A_T 要求一旦有合适扩充，当前理论词的解释就满足 TC。

~~~lean
∀ {B F : Type} (S : B → F → Prop) (b : B) (f : F), (Ramsey S b ∧ Bridge S b f) ↔ S b f
~~~

**回译**　在同一份观察解释和理论解释下，R 与 A_T 合取恰与 TC 同真同假。

**范围**　考察每个给定的理论解释。符合 TC 的解释可以有多个，下一篇用 ε 说明代表怎样选取。

### conservative

[〈观察语言和理论语言〉页 246，(3b)](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1959-2.pdf#page=11>) · [正文第 267 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L267) · [Lean 第 125 行](../arguments/Carnap.lean#L125)

> der aus AT folgt

单由分析公设 AT 推出

单独取条件句 A_T 来查它能否推出新的纯观察句。证明对每种观察解释都找出一种能使 A_T 为真的理论解释。

~~~lean
∀ {B F : Type} [Nonempty F] (S : B → F → Prop) (q : B → Prop), (∀ b f, Bridge S b f → q b) ↔ ∀ b, q b
~~~

**回译**　在理论解释类型非空时，每个满足桥接条件的解释都使纯观察句真，当且仅当所有观察解释都使它真。

**范围**　即使没有满足理论的扩充，候选解释仍须非空。这里单用 A_T。第 246 页 D3 定义整个语言中的分析真，还计入观察词的 A_B。

### crossed

[同文式（15）至（16）](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1961-5.pdf#page=6>) · [正文第 269 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L269) · [Lean 第 305 行](../arguments/Carnap.lean#L305)

> an n-tuple

一个 n 元组

定义（15）先选使整套公设成立的 n 元组，定义（16）再从这同一组取出各分量。用二元关系说明分头选取会丢掉什么。

~~~lean
∃ C : Bool → Bool → Prop, (∃ y, C true y) ∧ (∃ x, C x false) ∧ ¬ C true false
~~~

**回译**　第一项取真能配成合格一对，第二项取假也能配成合格一对。但两项拼在一起不合格。

**范围**　假定有合格解。真假只作两个对象的名称，另设的配合条件是两坐标相同。

### selected

[〈希尔伯特 ε 算子在科学理论中的用法〉，式（15）（18）（19）](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1961-5.pdf#page=7>) · [正文第 271 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L271) · [Lean 第 272 行](../arguments/Carnap.lean#L272)

> representative

代表

用第一条 ε 公理和代表的定义推出 A_T。再取综合公设 R，原理论的各条公设便都能恢复。

~~~lean
∀ {O T : Type} (C : O → T → Prop) (e : (T → Prop) → T), Selects e → ∀ o, Ramsey C o ↔ C o (e (C o))
~~~

**回译**　设选择规则在有合格项时必选合格项，且对外延相同的条件选同一项。对任一观察解释，有满足理论和对应规则的整组量，当且仅当按这条规则选出的代表满足整套条件。

**范围**　Selects 列出两项公理，这一证明只要有合格项就必取到合格项。若无解，选出某个对象也不能使理论成立。

### admissible

[同文第 156 页，式（1）（2）](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1961-5.pdf#page=1>) · [正文第 271 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L271) · [Lean 第 281 行](../arguments/Carnap.lean#L281)

> coextensive formulas

同外延的公式

在两个对象上分别指定优先取哪一个。两种选择都满足 ε 的两项公理。

~~~lean
∀ b : Bool, Selects (prefer b)
~~~

**回译**　给定优先对象，它满足条件就选它，否则选另一个。非空时必取到成员，同外延时总取同一个。

**范围**　两者都不合格时仍返回另一个。非空要求在这时不适用，同外延仍要选同一个。优先次序是本章演示所用的规定。

### room

[同文第 163 页，多个候选](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1961-5.pdf#page=8>) · [正文第 271 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L271) · [Lean 第 294 行](../arguments/Carnap.lean#L294)

> which of the elements

究竟哪一个

卡尔纳普用 1、2、3 中的选取说明，ε 的解释只规定到有合格项就要取得其一，同一集合的代表固定。

~~~lean
∃ f g : (Bool → Prop) → Bool, Selects f ∧ Selects g ∧ f (fun _ => True) ≠ g (fun _ => True) ∧ ∀ b, f (fun x => x = b) = g (fun x => x = b)
~~~

**回译**　两函数各在同一外延上选同一代表。它们在各单项集上一致，对两个全合格的情形却选得不同。

**范围**　这里用两个对象。分歧发生在不同的许可解释之间。给定一种解释，同一集合每次取到的代表都相同。

## 样本比例、确证度与归纳方法

### pull

[《归纳方法的连续统》§8 十取二的例子，§9 式 (9–8)](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1952-1.pdf#page=33>) · [正文第 281 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L281) · [Lean 第 141 行](../arguments/Carnap.lean#L141)

> a weighted mean

加权平均

十项中有两项具备 M，M 占最细分类的一半。§9 采用 C11 后固定格数 K，样本改变时同一方法的 λ 保持不变。

~~~lean
∀ k : Nat, let r := binaryForecast 10 2 k; 0 < r.2 ∧ (5*r.1 > r.2 ↔ 0 < k) ∧ 2*r.1 < r.2
~~~

**回译**　样本十取二，两个基本格中占一个的性质，预测值分母为正。值严格大于五分之一恰在权重大于零时，始终小于二分之一。

**范围**　分子分母交叉相乘，只查有限的自然数权重。书中还容许非负实数权重，另论无穷权重的端点。

### analogy

[〈归纳逻辑中的多样性、类比与周期性〉§4](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1963-2.pdf#page=4>) · [正文第 287 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L287) · [Lean 第 154 行](../arguments/Carnap.lean#L154)

> different degrees of similarity

相似的程度不同

相对 Q₁，Q₂、Q₄、Q₈ 缺的特征逐项增加。按旧方法，见过其中任一类的一项，下次是 Q₁ 的预测值都相同。

~~~lean
∀ k : Nat, misses true true false < misses true false false ∧ misses true false false < misses false false false ∧ ∀ x y z, 0 < misses x y z → nextQ 1 (if misses x y z = 0 then 1 else 0) k = (k,8*(1+k))
~~~

**回译**　相对三个特征全有的目标，依次看只具前两项、只具第一项和一项都不具备的样本，所缺特征的数目严格增加。对每个自然数参数 k，若唯一的样本至少缺一项，原式给目标的预测一律记作分子 k、分母 8(1＋k)。

**范围**　这里只取一项样本，按所缺的特征数比较相似程度。卡尔纳普在 §§1–3 对样例多样性所作的辩护，另用相同的事前材料比较不同选样。

### firmness

[〈概率札记〉1963，B 节两组三分表，I 1 与 II 1](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1963-1.pdf#page=5>) · [正文第 291 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L291) · [Lean 第 166 行](../arguments/Carnap.lean#L166)

> increase in firmness

支持程度的增加

按 §B 对旧书公式的回看，原来分类看支持是否提高，比较和计量却看已有证据下的支持程度。

~~~lean
∃ x y : Nat, x ≤ 20 ∧ y ≤ 7 ∧ y ≤ x ∧ x-y ≤ 13 ∧ Gained x 20 y 7 ∧ ¬ AboveHalf y 7 ∧ AboveHalf (7-y) 7 ∧ ¬ Gained (20-x) 20 (7-y) 7
~~~

**回译**　二十个等权情形中保留七个。一假设所占比例提高却不过半，其否定过半却没有提高。两种计数可在同一次筛选实现。

**范围**　八和三是本章另配的数，一半是演示用的界值。原文暂以概率差量增加的幅度，此例只检验升降方向。

## 语义信息的内容与度量

### stronger

[卡尔纳普、巴尔希勒尔《语义信息理论纲要》1952，§4](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1953-3.pdf#page=12>) · [正文第 297 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L297) · [Lean 第 312 行](../arguments/Carnap.lean#L312)

> content-elements

内容元

一份完整状态描述的否定构成一个内容元。查甲乙间的蕴涵怎样决定内容元集合的包含方向。

~~~lean
∀ {W : Type} (p q : W → Prop), (∀ w, p w → q w) ↔ ∀ w, excludes q w → excludes p w
~~~

**回译**　甲蕴涵乙，当且仅当乙所排除的状态甲也都排除。

**范围**　采用经典语义。给定状态空间和两句的真值条件，只需逐个状态对照是否排除。

### added

[同报告第 11 页 D4-1](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1953-3.pdf#page=13>) · [正文第 297 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L297) · [Lean 第 316 行](../arguments/Carnap.lean#L316)

> relative content of j with respect to i

j 相对于 i 的内容

用 D4-1 对内容元取差，找出已经接受 i 时再得知 j 所增加的内容。

~~~lean
∀ {W : Type} (i j : W → Prop) (w : W), (excludes (fun x => i x ∧ j x) w ∧ ¬ excludes i w) ↔ i w ∧ ¬ j w
~~~

**回译**　合起来才排除、原先没有排除的，恰是满足 i 却不满足 j 的那些状态。

**范围**　这组状态也恰是实质条件句“若 i 则 j”排除的状态。引入数值尺度 cont 后相应的计量见 T6-6。

### differentClaims

[同报告 §5，T5-1](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1953-3.pdf#page=14>) · [正文第 297 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L297) · [Lean 第 377 行](../arguments/Carnap.lean#L377)

> amount

量

T5-1 从内容相同推出度量相同。交换两个等权状态，检验相同的数能否反过来识别原有的内容。

~~~lean
∃ p q : Bool → Prop, (∀ w, p w ↔ q (!w)) ∧ (∃ w, excludes p w ∧ ¬ excludes q w) ∧ ∃ w, excludes q w ∧ ¬ excludes p w
~~~

**回译**　对调两种状态后两句相合，各有被自己排除而他句不排除的状态。

**范围**　证明给出对换和两侧各缺的一项。由此读成等量还用到两项等权，度量只计排去的权重。

### tableFive

[1952 年 MIT 第 247 号报告 §9 第 30–31 页，表五及所附补充勘误第 4 条（PDF 第 53 页）](<https://courses.cs.tau.ac.il/0368-4341/shared/Papers/CARNAP-HILLEL.pdf#page=34>) · [正文第 299 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L299) · [Lean 第 325 行](../arguments/Carnap.lean#L325)

> m/64

累计排除 m 个等权状态

用表前公式核对累计量和增加量。所附补充勘误要求对调第二、三栏的数值。

~~~lean
∀ m : Nat, 2 ≤ m ∧ m ≤ 64 → m - (m-1) = 1 ∧ m ≠ 1 ∧ 64 - m < 64 - (m-1)
~~~

**回译**　从第二步到第六十四步，以六十四为共同分母，新增分子一，累计分子 m 已不同于一，还剩的状态越来越少。

**范围**　每次排除一个此前未排除的状态。第一步两栏相同。表中列出开头、结尾各六步，证明也覆盖略去的各步。

### lastUnit

[1952 年第 247 号报告，表五与紧接的讨论](<https://courses.cs.tau.ac.il/0368-4341/shared/Papers/CARNAP-HILLEL.pdf#page=35>) · [正文第 301 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L301) · [Lean 第 328 行](../arguments/Carnap.lean#L328)

> 6 units

六个单位

信息量 inf 取剩余份额倒数的以二为底的对数。从第 62 步再排一个还剩一种可能，再排最后一个就发生矛盾。

~~~lean
(64 : Nat) = 2^6 * (64-63) ∧ (64 : Nat) = 2^5 * (64-62) ∧ ¬ ∃ n : Nat, 64 = 2^n * (64 - 64)
~~~

**回译**　剩一项时比为二的六次方，剩两项时为二的五次方，剩零项时再没有自然数指数能以这个乘法等式表达该比。

**范围**　最后一栏把尺度延伸到无穷。这里只证任一自然数次幂乘零都得不到六十四，未处理极限。

## 行动的效用与预测的精度

### conditionalAct

[〈归纳逻辑的目的〉1962，式（1）注与式（15）注](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1962-1.pdf#page=9>) · [正文第 307 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L307) · [Lean 第 372 行](../arguments/Carnap.lean#L372)

> assumption of Am

以实行该行动为假定

原文规定，若假定采取该行动会改变对状态的估计，就把行动也列入条件。本章配数说明行动排序可随之改变。

~~~lean
utilitySum 10 10 4 0 < utilitySum 10 10 5 0 ∧ utilitySum 9 1 4 0 > utilitySum 1 9 5 0
~~~

**回译**　先一律按二十次十次有利，成功收益五优于四。再按各自十次中甲九次有利、乙一次有利，收益四的甲反而领先。

**范围**　每次比较的两个分母相同，第一次是二十，第二次是十。两组的频率有别只能直接用于这项条件估计。

### weather

[〈概率与内容度量〉1966，表一，第 253 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1966-2.pdf#page=6>) · [正文第 311 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L311) · [Lean 第 335 行](../arguments/Carnap.lean#L335)

> Values for Four Hypotheses

四个假设的值

表一用四个预测说明，内容量由初始概率决定，当前概率还受气象材料影响。第二、四项可同时比较精度和当前概率。

~~~lean
72-69 < 89-84 ∧ (5 : Nat) < 12 ∧ 71-70 = 87-86 ∧ (1 : Nat) < 4 ∧ (4 : Nat) < 5
~~~

**回译**　第二个区间比第四个窄而当前概率更高。第一、第三同宽，第一概率较高，却略低于第四。

**范围**　区间宽度越小内容量越大。按表上所给的整数百分比验算，后面另以积分复核次序。

### rounding

[同文，表一下对正态曲线的说明](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1966-2.pdf#page=6>) · [正文第 315 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L315) · [Lean 第 340 行](../arguments/Carnap.lean#L340)

> standard deviation 10

标准差十

按均值七十、标准差十的正态曲线给四项积分各留百万分之一宽的范围，看比较结果是否随取整而变。

~~~lean
∀ u a b c d : Nat, 0 < u → 39827*u ≤ a ∧ a ≤ 39828*u → 119087*u ≤ b ∧ b ≤ 119088*u → 10233*u ≤ c ∧ c ≤ 10234*u → 52040*u ≤ d ∧ d ≤ 52041*u → c < a ∧ a < d ∧ d < b ∧ 5*b > 3*d
~~~

**回译**　在共同单位下把四项质量分别夹在指定的两个整数倍之间，则第三小于第一、第一小于第四、第四小于第二，第二的每度平均也超过第四。

**范围**　上下界由 tools/carnap_tables.py 校验。证明只使用给定范围，按共同正比例单位比较整数倍。曲线在两端没有截断。

### pairOfChoices

[同文，表二之后](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1966-2.pdf#page=8>) · [正文第 317 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L317) · [Lean 第 356 行](../arguments/Carnap.lean#L356)

> two optimum intervals

两个最优区间

表二后举 69–72 与 68–71 为例。对任一奇数长度，都可以把多出的一度放在七十度左边或右边。

~~~lean
∀ k : Nat, (70+(k:Int)+1)-(70-k) = (70+k)-(70-k-1) ∧ (70-k-1 : Int) < 70-k ∧ (70+k : Int) < 70+k+1
~~~

**回译**　右边多一度与左边多一度，宽度相同，两端却都错开了，彼此都未包住对方。

**范围**　同宽给出同样的初始概率。要推出当前概率相等，另用曲线关于七十度对称。这里只算端点，未限制量程。

### nested

[同文，表二及下文的择一约定，第 255 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1966-2.pdf#page=8>) · [正文第 317 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L317) · [Lean 第 349 行](../arguments/Carnap.lean#L349)

> arbitrary convention

任取的一条约定

卡尔纳普把比较限在尽量居中的区间，奇数长度时约定右边多一度。于是较窄的预测蕴涵较宽的预测。

~~~lean
∀ a b : Nat, a ≤ b → (window b).1 ≤ (window a).1 ∧ (window a).2 ≤ (window b).2 ∧ (window a).2 - (window a).1 = (a : Int)
~~~

**回译**　按书中围绕七十度的择一规则，较窄区间落在较宽区间之内，端点差等于给定宽度。

**范围**　只检验端点算术。靠近中心最优还要用到对称单峰的分布，规定量程以外的端点在计算中仍允许出现。

### fireCover

[〈概率与内容度量〉§5，房屋与火险](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1966-2.pdf#page=11>) · [正文第 321 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L321) · [Lean 第 360 行](../arguments/Carnap.lean#L360)

> fire insurance

火灾保险

卡尔纳普用房屋失火说明行动选择要计入损益。本章另设两份保费相差一个单位的全额保险，固定风险和损失。

~~~lean
∀ N p : Nat, 2 < N → ∃ L : Nat, N - 1 > 1 ∧ N*p < 1*L ∧ 1*L < N*(p+1)
~~~

**回译**　N 大于二，N 个等权情形中只有一个着火，无火比着火更可能。任给非负整数保费 p，都可取一个非负整数损失额，使平均损失严格落在 p 与 p 加一之间。

**范围**　取损失额 Np 加一，只按金钱期望计，假设保险全赔。当事人对大笔损失的评价还可另用效用表示。
