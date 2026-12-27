# 卡尔纳普　逐项对读与反例

[回到本章](../Carnap.md) · [总目](../README.md) · [定义与证明](../arguments/Carnap.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 三维空间与一阶决定关系

### dimensions

[〈空间的三维性与因果性〉1924，印本第 129 页](<https://www.phil.cmu.edu/projects/carnap/editorial/scan_galleries/1924-1%20Dredimensionalitat%20des%20Raumes%20und%20Kausalitat.pdf#page=25>) · [正文第 31 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L31) · [Lean 第 174 行](../arguments/Carnap.lean#L174)

> mindestens gleich 4

至少为四

原刊扫描页用不等号。从给定点所属自由类的最大维数与决定度重算下界。

~~~lean
∀ D p : Nat, 3 ≤ p → D = p + 1 → 4 ≤ D ∧ (D = 4 ↔ p = 3)
~~~

**回译**　最大值 p 至少为三，决定度为一，因而总维数至少为四。恰为四还要求 p 恰为三。

**范围**　把决定度公式直接写成加法，限于文中选择的齐次一阶情形。未从视野本身推导 p 的下界。

### moreSpace

[同文第 129 页末至第 130 页](<https://www.phil.cmu.edu/projects/carnap/editorial/scan_galleries/1924-1%20Dredimensionalitat%20des%20Raumes%20und%20Kausalitat.pdf#page=25>) · [正文第 31 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L31) · [Lean 第 177 行](../arguments/Carnap.lean#L177)

> nicht weniger als drei Dimensionen

不少于三维

保留一个时间维和文中的一阶决定度，另给空间维数大于三的取值，标清前段推导所得的下界。

~~~lean
∃ s p : Nat, 3 ≤ p ∧ s + 1 = p + 1 ∧ 3 < s
~~~

**回译**　固定一个时间维，存在大于三的空间维数 s 和至少为三的最大自由类维数 p，满足 s＋1＝p＋1。

**范围**　证明取 s＝p＝4。这里只查从数值条件到选定维数的那一步，尚未构造这样的物理世界。

## 恰好一半的交叠

### smallerSide

[《世界的逻辑构造》德文转写本 §112 页 153，虚拟构造](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=44>) · [正文第 67 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L67) · [Lean 第 5 行](../arguments/Carnap.lean#L5)

> mindestens die Hälfte des einen

至少占其中一圈的一半

操作说明对两个圈作初次分割，性质类判准另以待验类为分母。

~~~lean
∃ n a b : Nat, 0 < n ∧ n < b ∧ b < a ∧ 2*n > b ∧ ¬ (2*n ≥ a)
~~~

**回译**　有正的交集数，小于两圈各自的大小，超过小圈一半，又不到大圈一半。

**范围**　3、8、5。给出可实现的基数组合，未要求先造出全部体验、记忆方向与相似圈。

**编者另设的条件检验**　在刻意避开恰好一半的试验中，把交集超过小圈一半改成超过大圈一半，仍保留它不到大圈一半的条件。

~~~lean
∃ n a b : Nat, 0 < n ∧ n < b ∧ b < a ∧ 2*n > a ∧ ¬ (2*n ≥ a)
~~~

[反例与反证](../arguments/Carnap.lean#L393)　原例交集三项，小圈五项，大圈八项。若要求同时超过大圈一半又不到其一半，无论换哪组数都无法做到。

### outsideTest

[《构造》§81 页 115，参 §112](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1928-1%20pp.%20110-290.pdf#page=6>) · [正文第 69 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L69) · [Lean 第 16 行](../arguments/Carnap.lean#L16)

> zu dem x aber nicht gehört

那个圈又不含类外的 x

第二条件要为每个类外者找排除它的圈。

~~~lean
∀ {A : Type} (C : (A → Prop) → Prop) (K : A → Prop), (∀ u, ¬ K u → ∃ d, C d ∧ (∀ z, K z → d z) ∧ ¬ d u) ↔ ∀ u, K u ↔ Envelope C K u
~~~

**回译**　逐个排除类外项，恰好要求 K 等于所有包住 K 的圈的交。

**范围**　用经典逻辑。没有这种圈时按全域取交，故此条件单独不供给包围圈。这里不涉及第一条件。

## 记录句、观察和检验的终点

### pendulum

[〈论记录句〉摆的例子，P4，转写本第 10–11 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1932-7.pdf#page=11>) · [正文第 119 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L119) · [Lean 第 56 行](../arguments/Carnap.lean#L56)

> 20 Tb = 63

二十个周期共六十三秒

卡尔纳普说相差一百分之一秒相对于这套装置的精度很小。

~~~lean
∀ b e : Nat, 20*b = 6300 → b = 315 ∧ ((b ≤ 314 + e ∧ 314 ≤ b + e) ↔ 1 ≤ e)
~~~

**回译**　以百分之一秒计时，记录给出 315。若容差含端点，相对于 314 的比较通过恰在容差至少为 1 时。

**范围**　采用作者给的约数和项目另定的闭区间。没从摆长和重力加速度推出周期，也没论证仪器合格。

### conflict

[〈真与经受检验〉1936，第 21 页，第二步](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1936-5.pdf#page=4>) · [正文第 123 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L123) · [Lean 第 182 行](../arguments/Carnap.lean#L182)

> mindestens einer

至少一条

比较新记录同已经接受的句子。出现不相容时，保留哪些句子要另有决定。

~~~lean
∀ {S W : Type} (V : S → W → Prop) (before after : S → Prop) (n : S), (¬ ∃ w, V n w ∧ ∀ s, before s → V s w) → (∃ w, ∀ s, after s → V s w) → ¬ after n ∨ ∃ s, before s ∧ ¬ after s
~~~

**回译**　新句连同旧句全体没有共同成立情形，留下的句子却有，就必少了新句或至少一条旧句。

**范围**　没有指定撤哪一句，甚至没要求最后只留原有句子。发现冲突、接受观测和证明为真各有条件。

## 铁棒热膨胀的两份推导

### closure

[《语义学笔记》，1972 年刊本，V（5）至（8）](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1972-1.pdf#page=5>) · [正文第 137 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L137) · [Lean 第 202 行](../arguments/Carnap.lean#L202)

> direct derivability

直接可导关系

用封闭类的交刻画可证与可推得。这一则把二前提一步规则和有限推导树明确化。

~~~lean
∀ {S : Type} (A B : S → Prop) (R : S → S → S → Prop) (q : S), Derivable A B R q ↔ ∀ K : S → Prop, (∀ x, A x → K x) → (∀ x, B x → K x) → (∀ x y z, R x y z → K x → K y → K z) → K q
~~~

**回译**　可从原句和前提出发按规则得到 q，当且仅当每个含原句、含前提、对一步规则封闭的类都收 q。前提为空就只从原句出发。

**范围**　第二方向以可导句本身为类。取的是任意封闭类，不能把它们径称为关于世界的各种容许解释。

### switchLaw

[《逻辑和数学的基础》1939，§§19、23，D1 与 D2](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1939-1.pdf#page=61>) · [正文第 137 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L137) · [Lean 第 217 行](../arguments/Carnap.lean#L217)

> the axioms of the calculus

演算的公理

同一组物理定律从推导的前提栏移入演算，检查在给定演算中可引什么变化。

~~~lean
∀ {S : Type} (A L E : S → Prop) (R : S → S → S → Prop) (p : S), Derivable A (fun s => E s ∨ L s) R p ↔ Derivable (fun s => A s ∨ L s) E R p
~~~

**回译**　固定数学原句、物理定律、测量记录和规则，物理定律作前提或作原句，能推到同样的句子。

**范围**　只在新旧两种安排都给出这些定律时成立。改栏不会令定律的物理解释自动为真。

### rod

[同书第 201–202 页 D2（1）至（14）](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1939-1.pdf#page=62>) · [正文第 139 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L139) · [Lean 第 230 行](../arguments/Carnap.lean#L230)

> 0.6 cm

零点六厘米

由铁棒的初长、温度变化和膨胀系数复算伸长。转写本第 12 行回引自身，照式中所用的初长改取第 5 行。

~~~lean
∀ (S F : Prop) (a b l r k : Int), expansion S a b l r k → (S → F → k = 12) → S → F → a = 300 → b = 350 → l = 10000 → r-l = 6
~~~

**回译**　在这次测量上代入线性热胀律和铁的系数，初长一万毫米、温标从三百到三百五十，增长六毫米。

**范围**　固态和铁是材料前提。系数按百万分之一计。只实例化两时点，不含转录所列所有变量的通式，也不保证测量会符合。

### withoutFive

[同书 D2（5）（9）（11）（12）](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1939-1.pdf#page=61>) · [正文第 139 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L139) · [Lean 第 239 行](../arguments/Carnap.lean#L239)

> lg (c, 0) = 1,000

初长为一千厘米

删去报告初长的第 5 行，保留原有的材质、温差和膨胀系数，分别给两根初长不同的铁棒计算伸长量。

~~~lean
∃ l r : Int, 0 < l ∧ expansion True 300 350 l r 12 ∧ r-l ≠ 6
~~~

**回译**　初长可改为二万毫米，末长二万零十二毫米，同温差、同系数，满足该律而增量不同。

**范围**　反例只针对漏掉初长。改正的是所链转写本中列出的依赖，未断定原版有相同印误。

## 昨天烧掉的火柴

### burnt

[〈可检验性与意义〉上，§7 页 440](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1936-10a.pdf#page=22>) · [正文第 143 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L143) · [Lean 第 64 行](../arguments/Carnap.lean#L64)

> a certain match

一根火柴。

作者反驳定义 D，举一根从未入水就已烧掉的火柴。

~~~lean
∀ {I : Type} (wet sol : I → Prop), (∀ i, ¬ wet i) → (∀ i, wet i → sol i) ∧ Trial wet sol True ∧ Trial wet sol False
~~~

**回译**　从来没有入水，每次入水都溶解的条件句就成立。把可溶判真或判假都符合此物的带条件双向式。

**范围**　没有相应试验的只是这根火柴。§8 定义 10(c) 另要求，试验条件不能因逻辑规则或物理定律而全无实现的可能。

### linked

[〈可检验性与意义〉上，页 444–445，电流强度](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1936-10a.pdf#page=26>) · [正文第 145 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L145) · [Lean 第 70 行](../arguments/Carnap.lean#L70)

> several bilateral reduction sentences

几条双向还原句

比较各条单独引入与合起来约束实验结果的差别。

~~~lean
∀ {I : Type} (on yes : I → Prop), (∃ d : Prop, Trial on yes d) ↔ ∀ i j, on i → on j → (yes i ↔ yes j)
~~~

**回译**　给每种满足条件的试验找同一个二值判定，恰好需要这些试验的结果两两等值。

**范围**　化为同一对象、同一状态和同一阈值的一组测法。现象与强度之间的定量函数没有进入。

## 状态描述、内涵与意义公设

### jack

[〈意义公设〉第 65 页例 (2)，第 67 页 P₁，第 69 页定义 (6)](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1952-5.pdf#page=1>) · [正文第 153 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L153) · [Lean 第 82 行](../arguments/Carnap.lean#L82)

> If Jack is a bachelor

如果杰克是单身汉

在特定语言里说明怎样得到一类较宽的分析真理。

~~~lean
∀ {A : Type} (x : A), (∀ B M : A → Prop, (∀ y, B y → ¬ M y) → B x → ¬ M x) ∧ ¬ (∀ B M : A → Prop, B x → ¬ M x)
~~~

**回译**　遵守排斥公设的每个解释都排除杰克既 B 又 M，放开对解释的限制就做不到。

**范围**　只测排斥规则，不反推所有未婚者都是单身汉。英语使用者怎样用词仍须另查。

## 编词典时的例证和反应倾向

### horse

[〈自然语言中的意义与同义〉1955，第 38 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1955-3.pdf#page=6>) · [正文第 157 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L157) · [Lean 第 244 行](../arguments/Carnap.lean#L244)

> horse or unicorn

马或独角兽

给两本德英词典列出仅靠实有事例做检验的盲点。

~~~lean
∀ {D : Type} (A H U : D → Prop), (∀ x, A x → (H x ↔ H x ∨ U x)) ↔ ∀ x, A x → U x → H x
~~~

**回译**　实有范围内两种译法同用，当且仅当实有事例中凡独角兽也都算马。

**范围**　原文所设现实无独角兽是充分条件。即使满足这里更宽的条件，也未判定哪个译法合说者的用法。

### drawings

[同文第 38 页，给卡尔看图](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1955-3.pdf#page=6>) · [正文第 159 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L159) · [Lean 第 250 行](../arguments/Carnap.lean#L250)

> a picture

一幅图

以现实对照和假想情形来检查两份词义假说。

~~~lean
∃ A H U : Bool → Prop, (∃ x, A x ∧ H x) ∧ (∀ x, A x → ¬ U x) ∧ (∀ x, A x → (H x ↔ H x ∨ U x)) ∧ ∃ y, ¬ A y ∧ (H y ∨ U y) ∧ ¬ H y
~~~

**回译**　有真马而没有真实独角兽时，两读可在全部实物上一致，在一个非现实样例上分开。

**范围**　取假想的独角兽不属马，才能构成区分。给卡尔看过图后他的实际反应须另问，不能从表内代答。

### vague

[同文第 42 页，关于模糊性的补充](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1955-3.pdf#page=10>) · [正文第 161 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L161) · [Lean 第 258 行](../arguments/Carnap.lean#L258)

> zone of vagueness

未定地带

说者对设想的例子可能既无肯定倾向又无否定倾向。把两者分别登记，便能在否定区以外保留这块未定地带。

~~~lean
∀ {X : Type} (Y N : X → Prop), (∀ x, Y x → ¬ N x) → ((∀ x, N x ↔ ¬ Y x) ↔ ¬ ∃ x, ¬ Y x ∧ ¬ N x)
~~~

**回译**　两种反应互斥时，否定区等于肯定区的补集，当且仅当不存在两种反应都没有的样例。

**范围**　在经典解释下，固定说者与时点，互斥作为条件。暂时没答或听错话未必是用法未定。

### responses

[〈论信念句〉页 129–130，(iii) 与 (iv)](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1955-1.pdf#page=3>) · [正文第 163 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L163) · [Lean 第 89 行](../arguments/Carnap.lean#L89)

> one of his responses is non-indicative

他有一次应答未能表明所信

卡尔纳普考虑两句同义而一赞同一反对的情形。

~~~lean
∀ u v good₁ good₂ : Prop, (u ↔ v) → (good₁ → u) → (good₂ → ¬ v) → ¬ (good₁ ∧ good₂)
~~~

**回译**　若两项所信同进退，第一次应答若可靠便信前者，第二次若可靠便不信后者，两次不能都可靠。

**范围**　同进退另作前提。将第二应答解释为足以排除相信，未从同义的句法证明其可替换。

### allSamples

[《构造》第二版序，署 1961 年 3 月，XXI–XXII 页](<https://assets.meiner.de/Medien-Dateien/9783787314645.pdf#page=18>) · [正文第 169 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L169) · [Lean 第 36 行](../arguments/Carnap.lean#L36)

> mit Notwendigkeit

外延相等须有必然性

回顾 §§43–45，交代逻辑规则或自然规律如何限制比较。

~~~lean
∀ {S X : Type} (allowed : S → Prop) (P Q : S → X → Prop), (∀ s, allowed s → ∀ x, P s x ↔ Q s x) ↔ ∀ sample : S → X → Prop, (∀ s x, sample s x → allowed s) → ((∃ s x, sample s x ∧ P s x) ↔ ∃ s x, sample s x ∧ Q s x)
~~~

**回译**　每种许可情形中逐物同外延，等价于每份只取许可情形的样本对有没有符合项给出相同结果。

**范围**　反向能取任意单项样本。没有设定人能实际作出每项观察，也没有从有限资料证明某条自然规律。

## 观察语言和理论词的相互规定

### addsEvidence

[〈理论概念的方法论性质〉D1(c)–(e)，页 51](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1956-4.pdf#page=14>) · [正文第 181 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L181) · [Lean 第 95 行](../arguments/Carnap.lean#L95)

> is not logically implied

原先还不蕴涵

一个只含待考术语的描述性假设须对观察上的推论有贡献。

~~~lean
∀ {M : Type} (b s q : M → Prop), ((∃ m, b m ∧ s m) ∧ (∀ m, b m → s m → q m) ∧ ¬ (∀ m, b m → q m)) ↔ ((∀ m, b m → s m → q m) ∧ ∃ i j, (b i ∧ s i ∧ q i) ∧ (b j ∧ ¬ s j ∧ ¬ q j))
~~~

**回译**　在背景加新假设推出观察句的条件下，合起来相容且背景不独自推出，等价于背景容许新假设和观察都真的情形，也容许两者都假的情形。

**范围**　相容按有模型读，用经典逻辑。两模型只须同满足背景。D1(a)(b) 的词项限制和 D2 的先后次序另行检查。

### project

[〈观察语言和理论语言〉页 245，(2)](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1959-2.pdf#page=10>) · [正文第 187 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L187) · [Lean 第 117 行](../arguments/Carnap.lean#L117)

> Jeder Satz ohne T-Terme

每个不含理论术语的句子

由 TC 消去理论词，考察其观察后果。

~~~lean
∀ {B F : Type} (theory : B → F → Prop) (q : B → Prop), (∀ b f, theory b f → q b) ↔ ∀ b, Ramsey theory b → q b
~~~

**回译**　仅依赖观察解释的结论在每个理论模型中成立，等价于它在每个能扩充成理论模型的观察解释中成立。

**范围**　量化整套理论解释，假定可用的扩充都在指定类型内。没有给出一阶语言消去关系量词的算法。

**编者另设的条件检验**　把观察解释可以扩充成某个理论模型，读成它的每个扩充都得是理论模型。

~~~lean
∀ {B F : Type} (theory : B → F → Prop) (q : B → Prop), (∀ b f, theory b f → q b) ↔ ∀ b, (∀ f, theory b f) → q b
~~~

[反例与反证](../arguments/Carnap.lean#L399)　固定观察解释，两个扩充恰有一个满足理论。用恒假作观察结论，全称化后的右边空真，左边却有反例。

### rebuild

[〈观察语言和理论语言〉页 246，(3a)](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1959-2.pdf#page=11>) · [正文第 189 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L189) · [Lean 第 121 行](../arguments/Carnap.lean#L121)

> Die Konjunktion

两句合取

保留理论术语，拆开综合公设和分析公设。

~~~lean
∀ {B F : Type} (S : B → F → Prop) (b : B) (f : F), (Ramsey S b ∧ Bridge S b f) ↔ S b f
~~~

**回译**　存在某种合适扩充，且一旦有这种扩充当前解释就满足理论。这两项合起来等价于当前解释满足理论。

**范围**　存在一种扩充没有说它唯一。选用这种分析、综合的区分属作者的提案。

### conservative

[〈观察语言和理论语言〉页 246，(3b)](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1959-2.pdf#page=11>) · [正文第 189 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L189) · [Lean 第 125 行](../arguments/Carnap.lean#L125)

> der aus AT folgt

单由分析公设 AT 推出

将拉姆齐句 R 作为条件，给出若 R 则 TC 这条分析公设。对每种观察解释检验这条公设容许怎样的理论扩充。

~~~lean
∀ {B F : Type} [Nonempty F] (S : B → F → Prop) (q : B → Prop), (∀ b f, Bridge S b f → q b) ↔ ∀ b, q b
~~~

**回译**　在理论解释类型非空时，每个满足桥接条件的解释都使纯观察句真，当且仅当所有观察解释都使它真。

**范围**　在不能扩充成理论模型时仍须能任取一个解释。只考 AT，不把另定的观察语言意义公设混进去。

### crossed

[同文式（15）至（16）](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1961-5.pdf#page=6>) · [正文第 191 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L191) · [Lean 第 305 行](../arguments/Carnap.lean#L305)

> an n-tuple

一个 n 元组

各理论词在公设中互有关联。先选整组代表，再取各分量，才能保留合格解之间的配合。此例检验分头选择会丢掉的关联。

~~~lean
∃ C : Bool → Bool → Prop, (∃ y, C true y) ∧ (∃ x, C x false) ∧ ¬ C true false
~~~

**回译**　第一项取真能配成合格一对，第二项取假也能配成合格一对。但两项拼在一起不合格。

**范围**　模型只要求坐标相同，真假当作对象。把共同量词误拆为分头选择会遗失关联。

### selected

[〈希尔伯特 ε 算子在科学理论中的用法〉，式（15）（18）（19）](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1961-5.pdf#page=7>) · [正文第 193 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L193) · [Lean 第 272 行](../arguments/Carnap.lean#L272)

> representative

代表

取整组理论量的一个代表。合适者一旦存在，选中的也须合适。

~~~lean
∀ {O T : Type} (C : O → T → Prop) (e : (T → Prop) → T), Selects e → ∀ o, Ramsey C o ↔ C o (e (C o))
~~~

**回译**　设选择规则在有合格项时必选合格项，且对外延相同的条件选同一项。对任一观察解释，有满足理论和对应规则的整组量，当且仅当按这条规则选出的代表满足整套条件。

**范围**　Selects 把两项要求都列为前提。这一步证明只调用有合格项就选合格项的要求。若无解，选出某个对象也不令理论成立。

### admissible

[同文第 156 页，式（1）（2）](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1961-5.pdf#page=1>) · [正文第 193 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L193) · [Lean 第 281 行](../arguments/Carnap.lean#L281)

> coextensive formulas

同外延的公式

在两个对象上实作两种都满足公理的选择办法。

~~~lean
∀ b : Bool, Selects (prefer b)
~~~

**回译**　给定优先对象，它满足条件就选它，否则选另一个。非空时必取到成员，同外延时总取同一个。

**范围**　两者都不合格时仍返回另一个，此分支不受非空要求约束。未将特殊的优先次序算作原文规则。

### room

[同文，第 8 个 PDF 页，多个候选](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1961-5.pdf#page=8>) · [正文第 193 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L193) · [Lean 第 294 行](../arguments/Carnap.lean#L294)

> which of the elements

究竟哪一个

用两个选择函数检验同一解释内选取一致与跨解释唯一的差别。

~~~lean
∃ f g : (Bool → Prop) → Bool, Selects f ∧ Selects g ∧ f (fun _ => True) ≠ g (fun _ => True) ∧ ∀ b, f (fun x => x = b) = g (fun x => x = b)
~~~

**回译**　两函数各在同一外延上选同一代表。它们在各单项集上一致，对两个全合格的情形却选得不同。

**范围**　用两个对象代替作者的三个数。分歧发生于两种许可的解释间，绝非同一解释中每次求值随意变动。

## 样本比例、确证度与归纳方法

### pull

[《归纳方法的连续统》§8 十取二的例子，§9 式 (9–8)](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1952-1.pdf#page=33>) · [正文第 203 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L203) · [Lean 第 141 行](../arguments/Carnap.lean#L141)

> a weighted mean

加权平均

将样本中所占比例和该属性的逻辑宽度比例一起计入。

~~~lean
∀ k : Nat, let r := binaryForecast 10 2 k; 0 < r.2 ∧ (5*r.1 > r.2 ↔ 0 < k) ∧ 2*r.1 < r.2
~~~

**回译**　样本十取二，两个基本格中占一个的性质，预测值分母为正。值严格大于五分之一恰在权重大于零时，始终小于二分之一。

**范围**　整权重有限，按分子分母交叉相乘。无穷权重的极端方法须另述。

### analogy

[〈归纳逻辑中的多样性、类比与周期性〉§4](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1963-2.pdf#page=4>) · [正文第 205 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L205) · [Lean 第 154 行](../arguments/Carnap.lean#L154)

> different degrees of similarity

相似的程度不同

作者用三个基元谓词下 Q₂、Q₄、Q₈ 距 Q₁ 的差别说明原方法的不足。

~~~lean
∀ k : Nat, misses true true false < misses true false false ∧ misses true false false < misses false false false ∧ ∀ x y z, 0 < misses x y z → nextQ 1 (if misses x y z = 0 then 1 else 0) k = (k,8*(1+k))
~~~

**回译**　相对三个特征全有的目标，依次看只具前两项、只具第一项和一项都不具备的样本，所缺特征的数目严格增加。对每个自然数参数 k，若唯一的样本至少缺一项，原式给目标的预测一律记作分子 k、分母 8(1＋k)。

**范围**　把特征等权计数，只举旧式会抹去差别的个案。没有预设三个特征在物理上都同样重要，也未实现新的多族方法。

### firmness

[〈概率札记〉1963，B 节两组三分表，I 1 与 II 1](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1963-1.pdf#page=5>) · [正文第 207 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L207) · [Lean 第 166 行](../arguments/Carnap.lean#L166)

> increase in firmness

支持程度的增加

回看过去混用的分类、比较、计量三个层次。

~~~lean
∃ x y : Nat, x ≤ 20 ∧ y ≤ 7 ∧ y ≤ x ∧ x-y ≤ 13 ∧ Gained x 20 y 7 ∧ ¬ AboveHalf y 7 ∧ AboveHalf (7-y) 7 ∧ ¬ Gained (20-x) 20 (7-y) 7
~~~

**回译**　二十个等权情形中保留七个。一假设所占比例提高却不过半，其否定过半却没有提高。两种计数可在同一次筛选实现。

**范围**　自行选取八与三作例，固定门槛为一半。增加还可以另选度量函数，此处只比较方向。

## 语义信息的内容与度量

### stronger

[卡尔纳普、巴尔希勒尔《语义信息理论纲要》1952，§4](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1953-3.pdf#page=12>) · [正文第 213 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L213) · [Lean 第 312 行](../arguments/Carnap.lean#L312)

> content-elements

内容元

以被排除的完整状态描写标记内容，查蕴涵和包含的方向。

~~~lean
∀ {W : Type} (p q : W → Prop), (∀ w, p w → q w) ↔ ∀ w, excludes q w → excludes p w
~~~

**回译**　甲蕴涵乙，当且仅当乙所排除的状态甲也都排除。

**范围**　把每个完整状态同否定这个状态的内容元配对。采用经典语义。状态空间和句子真值由外部给定。

### added

[同报告第 11 页 D4-1](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1953-3.pdf#page=13>) · [正文第 213 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L213) · [Lean 第 316 行](../arguments/Carnap.lean#L316)

> relative content of j with respect to i

j 相对于 i 的内容。

已知 i 再得知 j 时，新增内容对应于仍符合 i 却被 j 排除的那些完整情形。

~~~lean
∀ {W : Type} (i j : W → Prop) (w : W), (excludes (fun x => i x ∧ j x) w ∧ ¬ excludes i w) ↔ i w ∧ ¬ j w
~~~

**回译**　合起来才排除、原先没有排除的，恰是满足 i 却不满足 j 的那些状态。

**范围**　说的是内容元，不是信息量相减时选哪一种数值尺度。

### differentClaims

[同报告 §5，T5-1](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1953-3.pdf#page=14>) · [正文第 213 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L213) · [Lean 第 377 行](../arguments/Carnap.lean#L377)

> amount

量

检查从内容相同到量相同的逆向。本例取两个等权状态。

~~~lean
∃ p q : Bool → Prop, (∀ w, p w ↔ q (!w)) ∧ (∃ w, excludes p w ∧ ¬ excludes q w) ∧ ∃ w, excludes q w ∧ ¬ excludes p w
~~~

**回译**　对调两种状态后两句相合，各有被自己排除而他句不排除的状态。

**范围**　一一对应只在等权时给出同量。句子本身可相互冲突，不能单按一个数判定同义。

### tableFive

[1952 年 MIT 第 247 号报告 §9 第 30–31 页，表五及所附补充勘误第 4 条（PDF 第 53 页）](<https://courses.cs.tau.ac.il/0368-4341/shared/Papers/CARNAP-HILLEL.pdf#page=34>) · [正文第 215 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L215) · [Lean 第 325 行](../arguments/Carnap.lean#L325)

> m/64

累计排除 m 个等权状态

补充勘误要求对调表五第二、三栏的数值。用表前公式核对累计量和新增量。

~~~lean
∀ m : Nat, 2 ≤ m ∧ m ≤ 64 → m - (m-1) = 1 ∧ m ≠ 1 ∧ 64 - m < 64 - (m-1)
~~~

**回译**　从第二步到第六十四步，以六十四为共同分母，新增分子一，累计分子 m 已不同于一，还剩的状态越来越少。

**范围**　要求每次排除一个此前未排除的状态。第一步两栏相同，单查首行看不出换栏。

### lastUnit

[1952 年第 247 号报告，表五与紧接的讨论](<https://courses.cs.tau.ac.il/0368-4341/shared/Papers/CARNAP-HILLEL.pdf#page=35>) · [正文第 217 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L217) · [Lean 第 328 行](../arguments/Carnap.lean#L328)

> 6 units

六个单位

把以二为底的对数等式中能整除的几行改写成整数幂。

~~~lean
(64 : Nat) = 2^6 * (64-63) ∧ (64 : Nat) = 2^5 * (64-62) ∧ ¬ ∃ n : Nat, 64 = 2^n * (64 - 64)
~~~

**回译**　剩一项时比为二的六次方，剩两项时为二的五次方，剩零项时再没有自然数指数能以这个乘法等式表达该比。

**范围**　最后一栏的无穷由尺度的延拓规定。这里只证有限幂乘零不可能回到六十四，不是极限证明。

## 行动的效用与预测的精度

### conditionalAct

[〈归纳逻辑的目的〉1962，式（1）注与式（15）注](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1962-1.pdf#page=9>) · [正文第 223 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L223) · [Lean 第 372 行](../arguments/Carnap.lean#L372)

> assumption of Am

以实行该行动为假定

本章配数示范把行动也放进给定条件后，行动排序可以改变。

~~~lean
utilitySum 10 10 4 0 < utilitySum 10 10 5 0 ∧ utilitySum 9 1 4 0 > utilitySum 1 9 5 0
~~~

**回译**　先一律按二十次十次有利，成功收益五优于四。再按各自十次中甲九次有利、乙一次有利，收益四的甲反而领先。

**范围**　每次相比较的两式分母相同。只讲条件化改变预测，没从两组频率推断行动改变了状态的原因。

### weather

[〈概率与内容度量〉1966，表一，第 253 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1966-2.pdf#page=6>) · [正文第 227 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L227) · [Lean 第 335 行](../arguments/Carnap.lean#L335)

> Values for Four Hypotheses

四个假设的值

核表中区间宽度及作者给出的当前概率近似数。

~~~lean
72-69 < 89-84 ∧ (5 : Nat) < 12 ∧ 71-70 = 87-86 ∧ (1 : Nat) < 4 ∧ (4 : Nat) < 5
~~~

**回译**　第二个区间比第四个窄而当前概率更高。第一、第三同宽，第一概率较高，却略低于第四。

**范围**　将原表百分数看作整数。精度由区间宽度给，未把百分数当作精确积分。

### rounding

[同文，表一下对正态曲线的说明](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1966-2.pdf#page=6>) · [正文第 229 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L229) · [Lean 第 340 行](../arguments/Carnap.lean#L340)

> standard deviation 10

标准差十

给四项积分分别留出百万分之一宽的范围，再检验结论对这个误差是否敏感。

~~~lean
∀ u a b c d : Nat, 0 < u → 39827*u ≤ a ∧ a ≤ 39828*u → 119087*u ≤ b ∧ b ≤ 119088*u → 10233*u ≤ c ∧ c ≤ 10234*u → 52040*u ≤ d ∧ d ≤ 52041*u → c < a ∧ a < d ∧ d < b ∧ 5*b > 3*d
~~~

**回译**　在共同单位下把四项质量分别夹在指定的两个整数倍之间，则第三小于第一、第一小于第四、第四小于第二，第二的每度平均也超过第四。

**范围**　有理上下界由 tools/carnap_tables.py 校验，未在 Lean 中引进积分理论。数值条件用自然数，可取任意正比例单位作有理近似。

### pairOfChoices

[同文，表二之后](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1966-2.pdf#page=8>) · [正文第 231 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L231) · [Lean 第 356 行](../arguments/Carnap.lean#L356)

> two optimum intervals

两个最优区间

在作约定之前，奇数长度有两种等宽且最靠近七十度的放法。

~~~lean
∀ k : Nat, (70+(k:Int)+1)-(70-k) = (70+k)-(70-k-1) ∧ (70-k-1 : Int) < 70-k ∧ (70+k : Int) < 70+k+1
~~~

**回译**　右边多一度与左边多一度，宽度相同，两端却都错开了，彼此都未包住对方。

**范围**　同宽并不自动等概率。对称性须从所选分布另给。此处允许任意 k 作端点运算，没有截去量程外部分。

### nested

[同文，表二及下文的择一约定，第 255 页](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1966-2.pdf#page=8>) · [正文第 231 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L231) · [Lean 第 349 行](../arguments/Carnap.lean#L349)

> arbitrary convention

任取的一条约定

将长度为奇数时居中区间向右多给一度的规则补进整数端点。

~~~lean
∀ a b : Nat, a ≤ b → (window b).1 ≤ (window a).1 ∧ (window a).2 ≤ (window b).2 ∧ (window a).2 - (window a).1 = (a : Int)
~~~

**回译**　按书中围绕七十度的择一规则，较窄区间落在较宽区间之内，端点差等于给定宽度。

**范围**　只检验端点算术。靠近中心最优还需对称单峰等分布条件，端点不越出预定量程也须另查。

### fireCover

[〈概率与内容度量〉§5，房屋与火险](<https://www.phil.cmu.edu/projects/carnap/editorial/latex_pdf/1966-2.pdf#page=11>) · [正文第 233 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Carnap.md?plain=1#L233) · [Lean 第 360 行](../arguments/Carnap.lean#L360)

> fire insurance

火灾保险

用费率相差一个单位的两份全额保险，试算同一罕见风险下怎样选。

~~~lean
∀ N p : Nat, 2 < N → ∃ L : Nat, N - 1 > 1 ∧ N*p < 1*L ∧ 1*L < N*(p+1)
~~~

**回译**　N 大于二，N 个等权情形中只有一个着火，无火比着火更可能。任给非负整数保费 p，都可取一个非负整数损失额，使平均损失严格落在 p 与 p 加一之间。

**范围**　损失额取 Np 加一。假设只按金钱期望计且保险全赔，未代入真实人的效用，更未推出遇到火险总要购买。
