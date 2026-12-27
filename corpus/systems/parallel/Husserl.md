# 胡塞尔　逐项对读与反例

[回到本章](../Husserl.md) · [总目](../README.md) · [定义与证明](../arguments/Husserl.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 数目、序数与计数时用的记号

### carry

[《算术哲学》1891，第十三章，309 页](<https://freidok.uni-freiburg.de/files/6159/n_8AJ6nXQxUIp6c0/Husserl_Philosophie_der_Arithmetik_1891.pdf#page=325>) · [正文第 31 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L31) · [Lean 第 18 行](../arguments/Husserl.lean#L18)

> strengen Parallelismus

严格的平行关系。

胡塞尔考察，计算时只管按规则改写记号，所得的数何以仍合乎算术。说明算法的根据时要弄清的数的关系，实际运算时可以省去逐次重想。

~~~lean
∀ l : List Nat, digits l → digits (addOne l) ∧ numeral (addOne l) = numeral l + 1
~~~

**回译**　把任意有限串合法的十进制数字从低位写起。给它加一，逢九置零进位，结果仍是合法数字串，所表示的数恰好增加一。

**范围**　这里选定了十进制、低位在前、空串表示零。证明从自然数的加法出发，核对这一种算法。

## 计算装置的因果规律与逻辑根据

### norm

[《逻辑研究》第一卷，第二版，§14，42 页](<https://freidok.uni-freiburg.de/files/6096/_BrxMZpVxEzxmst1/Husserl_Logische_Untersuchungen_1_1913.pdf#page=64>) · [正文第 43 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L43) · [Lean 第 39 行](../arguments/Husserl.lean#L39)

> die Leugnung einer Forderung nicht den Wert eines Verbotes hat

否定一项要求并不具有禁止的效力。

称战士应当勇敢，就把勇敢看作好战士必备的条件。胡塞尔又把「不必」同「不应当」分开。演算另取好例中有的具备、有的不具备的一项性质。

~~~lean
∀ {A : Type} (G P : A → Prop), (∃ x, G x ∧ P x) → (∃ y, G y ∧ ¬ P y) → ¬ required G P ∧ ¬ required G (fun x => ¬ P x) ∧ ∃ E : A → Prop, required (fun x => E x ∧ G x) P ∧ required (fun x => E x ∧ G x) (fun x => ¬ P x)
~~~

**回译**　按一切好例都须具备来读「应当」，这项性质既不必具备，也可以具备。若再加一道限制，把所取的现实范围置空，要求具备和要求不具备的两个全称式就同时成立。

**范围**　前两个见证取自评价所容许的个案。末项只检验把应当译成现实范围上的全称条件句时，空范围会有什么后果。

**编者另设的条件检验**　把存在一种缩小范围的办法改成不管怎样限定现实范围，两条相反的规范全都成立。

~~~lean
∀ {A : Type} (G P : A → Prop), (∃ x, G x ∧ P x) → (∃ y, G y ∧ ¬ P y) → ¬ required G P ∧ ¬ required G (fun x => ¬ P x) ∧ ∀ E : A → Prop, required (fun x => E x ∧ G x) P ∧ required (fun x => E x ∧ G x) (fun x => ¬ P x)
~~~

[反例与反证](../arguments/Husserl.lean#L508)　若现实范围取为全体，两个好例恰好一有一无。此时第一个全称要求就不成立。

### species

[《逻辑研究》第一卷第二版，§36，第 117–119 页](<https://freidok.uni-freiburg.de/files/6096/_BrxMZpVxEzxmst1/Husserl_Logische_Untersuchungen_1_1913.pdf#page=139>) · [正文第 49 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L49) · [Lean 第 160 行](../arguments/Husserl.lean#L160)

> derselbe Urteilsinhalt

同一个判断内容。

物种的构造可以限制它能认识哪些真理。胡塞尔批评的是依照物种构造规定同一个判断内容对一方该算真、对另一方该算假。

~~~lean
∀ {S C : Type} (J : S → C → Prop) (u v : S) (p : C), J u p → ¬J v p → ¬(∃ T : C → Prop, ∀ s q, J s q ↔ T q) ∧ ¬(J v p ∧ ¬J v p) ∧ u ≠ v
~~~

**回译**　同一内容甲承认而乙没有承认，逐项保留两者的答案就得区别甲乙。乙的记录本身没有同时写下承认和不承认。

**范围**　演算记的是有没有承认。没有承认还可能是没有判断。胡塞尔进一步区分作出判断的事实和所判内容的真。

## 表达的意义、种属和部分

### letterI

[第一研究 §26，1913 年第二版，第 82–83 页](<https://freidok.uni-freiburg.de/files/6097/fcAUHjjP4Zf5tRle/Husserl_Logische_Untersuchungen_21_1913.pdf#page=93>) · [正文第 59 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L59) · [Lean 第 170 行](../arguments/Husserl.lean#L170)

> Das Wort ich

「我」这个词。

我在不知谁写的纸上读到「我」，仍知道写者用它来自称。凭这层提示认出写者本人，才补足这一次用词所要传达的意义。

~~~lean
∀ {E W X : Type} (sign : E → W) (who : E → X) (i j : E), sign i = sign j → who i ≠ who j → ¬(∃ r : W → X, ∀ e, r (sign e) = who e) ∧ (∃ f : W → E → X, ∀ e, f (sign e) e = who e)
~~~

**回译**　两个场合的字样相同，写者有别，单从字样便无法逐次给出写者。加进写明作者的场合记录，就能逐次指明。

**范围**　第二个函数直接读取写者。原文还区分听者怎样从词的指示作用过渡到被指示的具体意义。

## 从意向的对象到表达的意义

### cover

[第六研究 §§38–39，1921 年版第 121–124 页](<https://freidok.uni-freiburg.de/files/6158/qKt37Hjm98ZK_G98/Husserl_Logische_Untersuchungen_22_1921.pdf#page=135>) · [正文第 85 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L85) · [Lean 第 202 行](../arguments/Husserl.lean#L202)

> die volle Übereinstimmung

完全的符合。

§38 限定，充分显现要就意向原先怎样意指对象来说。§39 把所意指者和所给予者的完全符合列为真理的一种意义。

~~~lean
∀ {I D : Type} (p : I → Option D) (x : I → D), confirms p x → ∀ i y, p i = none → y ≠ x i → ∀ [DecidableEq I], confirms p (amend x i y) ∧ x ≠ amend x i y ∧ (∀ a b : I → D, confirms (fun j => some (a j)) b → ∀ j, a j = b j)
~~~

**回译**　一张完整记录满足原先各项要求。若有一处原未作要求，改填另一值，所得记录仍满足所有要求。若每处都已指定，则满足要求的记录与原指定逐项相等。

**范围**　把规定分栏，便于查看原先的意指及于哪些地方。所说的恰与亲见的相合，和再把这层符合本身当作对象来把握，原文还要分开。

## 本质直观和「一切原则之原则」

### genus

[《观念》第一卷 §13，1913 年，第 26–27 页](<https://freidok.uni-freiburg.de/files/5973/wGPLuf1CC2osF-1T/Husserl_Ideen_zu_einer_reinen_Phaenomenologie_1.pdf#page=40>) · [正文第 101 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L101) · [Lean 第 229 行](../arguments/Husserl.lean#L229)

> Dreieck

三角形。

红里包含颜色这一规定，三角形里包含形状这一规定。从它们转而谈「对象一般」，胡塞尔说这里进行的是形式化。

~~~lean
hue .red ∧ form .triangle ∧ ¬(∃ p : Kind → Prop, p .red ∧ p .triangle ∧ ((∀ x, p x → hue x) ∨ (∀ x, p x → form x))) ∧ (∃ q : Kind → Prop, ∀ x, q x)
~~~

**回译**　红属于颜色，三角形属于形状。只容颜色或只容形状的条件不能兼收两者。在统一的变量范围里却能写出对每一项都成立的条件。

**范围**　这里一共列了红、蓝、三角形和圆。最后取的是恒真条件。它只用到四者已放进同一个变量范围的约定。

## 悬搁世界的总设定与描述所见

### pole

[《观念》第一卷 §§130–132，第 269–273 页](<https://freidok.uni-freiburg.de/files/5973/wGPLuf1CC2osF-1T/Husserl_Ideen_zu_einer_reinen_Phaenomenologie_1.pdf#page=285>) · [正文第 119 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L119) · [Lean 第 272 行](../arguments/Husserl.lean#L272)

> das pure X

纯粹的 X。

在被意指的对象上，胡塞尔区分那同一个可以有种种规定的某物、它具有什么规定、它怎样被给予。

~~~lean
∀ i : Nat, (side i true 0).1 = (side i false 1).1 ∧ (side i true 0).2.1 ≠ (side i false 1).2.1 ∧ (side i true 0).2.1 = (side i true 1).2.1 ∧ (side i true 0).2.2 ≠ (side i true 1).2.2 ∧ (side i true 0).1 ≠ (side (i+1) true 0).1
~~~

**回译**　保留对象记号可以改变规定，保留对象和规定又可以改变给予方式。两项规定内容和给予方式相同的记录也可以标给两个对象。

**范围**　记号只标出经验中被认作同一的那一个。纯 X 是从带着规定的意义中抽出来考察的。

## 识破蜡像和观看版画

### doll

[第五研究 §27，第二版第 442–444 页](<https://freidok.uni-freiburg.de/files/6097/fcAUHjjP4Zf5tRle/Husserl_Logische_Untersuchungen_21_1913.pdf#page=454>) · [正文第 129 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L129) · [Lean 第 188 行](../arguments/Husserl.lean#L188)

> Wir sehen eine Dame

我们看见一位女士。

在楼梯上认出人偶以后，女士仍照原样显现。这时她的显现已经同人偶的知觉冲突，带着被取消的性质。

~~~lean
stairs.lady = exposed.lady ∧ stairs.posited ≠ exposed.posited ∧ exposed.model = true ∧ exposed.depicts = false ∧ ¬(∃ f : Bool → Bool, ∀ x, (x = stairs ∨ x = exposed) → f x.lady = x.posited)
~~~

**回译**　前后都显现一位女士，确信眼前有真人这一项却改变了。后一刻已经认出人偶，也没有把它当成某人的画像。只记女士是否显现，就读不出前后不同的确信。

**范围**　保留下来的只是一项关于显现的记录。胡塞尔正从两次把握的差异辨明，后来遭抵消的整个表象在最初看见真人时尚未出现。

### engraving

[《观念》第一卷 §§111–112，第 226–227 页](<https://freidok.uni-freiburg.de/files/5973/wGPLuf1CC2osF-1T/Husserl_Ideen_zu_einer_reinen_Phaenomenologie_1.pdf#page=240>) · [正文第 133 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L133) · [Lean 第 254 行](../arguments/Husserl.lean#L254)

> Ritter, Tod und Teufel

《骑士、死神与魔鬼》。

看版画时，纸上的灰色小形象仿佛在那里。纯以审美态度观看，所画的骑士也以这种方式显现。下一节转而考察想象怎样一层层重作。

~~~lean
∀ {X : Type} (a : X) (k : Nat), (∀ p : Bool, suspend (some p) = some none ∧ (suspend (some p)).bind suspend = none) ∧ depth (nest a k) = k ∧ nest a (k+1) ≠ nest a k
~~~

**回译**　给定一次肯定或否定的立场，中性化以后已无原立场可供再次操作。把同一材料逐层放进想象，第 k 层深度为 k，再加一层结构就改变。

**范围**　内层空值记立场已经中性化，外层空值记操作已不再适用。原文还允许一开始就以中性态度观看。

## 一个音的持续和听的持续

### elapsed

[《巴黎讲演》，1929 年 2 月 23 日，论意向类型和旋律](<https://www.tha.de/~harsch/germanica/Chronologie/20Jh/Husserl/hus_par1.html>) · [正文第 143 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L143) · [Lean 第 54 行](../arguments/Husserl.lean#L54)

> nicht mehr höre, aber noch im Bewußtseinsfeld habe

我已不再听到，却还留在意识场中。

旋律还在继续，刚才那一段已听不见，仍带着它在这支旋律中的位置留在意识里。日后重新想起这段旋律，胡塞尔在时间讲座 §14 另行讨论。

~~~lean
∀ i w : Nat, 0 < w → ¬ still w i i ∧ still w (i+1) i ∧ ¬ still w (i+w+1) i ∧ (∃ R : Nat → Nat → Prop, (∀ t j, R t j → j < t) ∧ ¬ R (i+1) i ∧ R (i+w+1) i)
~~~

**回译**　给保留区间取任意一个正整数长度。刚出现的一项在下一刻算作刚逝，区间过后退出。还可以另设一种回忆，所忆总在过去，下一刻尚未回忆这一项，等区间过后才又想起它。

**范围**　区间的宽度和回忆发生的时刻由例子指定。讲演着眼于同一段旋律在给予方式变动中仍能被辨认。

**编者另设的条件检验**　把刚在当下出现也当成已过去而仍被留住。

~~~lean
∀ i w : Nat, 0 < w → still w i i ∧ still w (i+1) i ∧ ¬ still w (i+w+1) i ∧ (∃ R : Nat → Nat → Prop, (∀ t j, R t j → j < t) ∧ ¬ R (i+1) i ∧ R (i+w+1) i)
~~~

[反例与反证](../arguments/Husserl.lean#L502)　先取出现时刻为零，宽度为一。无论保留多长，严格先于当下的要求已经在零这个端点失败。

### stream

[《内时间意识现象学讲座》§39，1928 年刊本，第 434–436 页](<https://freidok.uni-freiburg.de/files/5974/2bmlJKvwRR9TH1Rz/Husserl_Vorlesungen_zur_Phaenomenologie_des_inneren_Zeitbewusstseins.pdf#page=74>) · [正文第 147 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L147) · [Lean 第 285 行](../arguments/Husserl.lean#L285)

> Längsintentionalität

纵向意向性。

后一个音相刚逝，连同它退过去的还有刚才那种「后一个在响、前一个已逝」的意识。沿音的持续和沿意识自身的流动，可以分别追踪。

~~~lean
∀ {A : Type} (z : A) (i j : Nat), recede (recede (z,0) i) j = recede (z,0) (i+j) ∧ (recede (z,0) (i+1)).1 = (recede (z,0) i).1 ∧ recede (z,0) (i+1) ≠ recede (z,0) i
~~~

**回译**　后退 i 步再后退 j 步，与合计步数相合。再过一步，音相的标记仍旧，连同已退过的步数一并看，记录已有变化。

**范围**　步数只表示某一音相已退后多久。上一个意识相位怎样带着它自己的滞留被保持，在这两栏里没有记录。

## 红球背面的绿色和橱窗前的疑惑

### correction

[《经验与判断》§21a，布拉格 1939，94–98 页](<https://freidok.uni-freiburg.de/files/6004/59ZpAmmbsKAW4E-e/Husserl_Erfahrung_und_Urteil.pdf#page=118>) · [正文第 159 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L159) · [Lean 第 109 行](../arguments/Husserl.lean#L109)

> eine gleichmäßig rote Kugel

一个通体均匀红色的球。

球上露出绿色和凹陷，原来预期那一处也是红的把握被划掉。刚才看过的正面还红着，我也一直确信正在看同一只球。

~~~lean
∀ {I A : Type} [DecidableEq I] (s : I → A) (i k : I) (a : A), a ≠ s i → k ≠ i → (∀ j, amend s i a j ≠ s j ↔ j = i) ∧ amend s i a k = s k ∧ amend (amend s i a) i (s i) = s
~~~

**回译**　把一处预期换成不同的值，改动恰在这一处，别处保持。若有原值，再写回去就能复原这张表。

**范围**　演算固定同一对象并让各处可以分别改写。经验中，那份通红的预期还作为已遭取消的预期留在刚才整段知觉里。

### doubt

[《经验与判断》§21b–c，1939 年，第 99–108 页](<https://freidok.uni-freiburg.de/files/6004/59ZpAmmbsKAW4E-e/Husserl_Erfahrung_und_Urteil.pdf#page=123>) · [正文第 163 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L163) · [Lean 第 301 行](../arguments/Husserl.lean#L301)

> Schwebezustand des Zweifels

疑惑悬而未决的状态。

只预期背面总有某种颜色时，还没有特定的颜色彼此相争。窗里的人究竟是店员还是衣模，两种把握却可以各有凭据，悬而未决。

~~~lean
∀ {D : Type} (p : D → Prop) (a b : D), p a → p b → a ≠ b → ∃ f g : Field D, f.possible = p ∧ g.possible = p ∧ (¬∃ i, f.urged i) ∧ ¬contends f ∧ contends g
~~~

**回译**　给定一个至少有两项的候选范围。可以让其中没有一项得到特别支持，也可以让两项各获支持。两份记录所容许的候选相同，争持的情形有别。

**范围**　这里限于对同一处互不相容的规定，才将两项都获支持记为争持。公式只查它们相异。开放的可能由事后列举，经验当时还没有这样一份备选清单。

## 在变式中把握本质

### beyond

[《经验与判断》§87，1939 年，第 410–413 页](<https://freidok.uni-freiburg.de/files/6004/59ZpAmmbsKAW4E-e/Husserl_Erfahrung_und_Urteil.pdf#page=435>) · [正文第 191 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L191) · [Lean 第 404 行](../arguments/Husserl.lean#L404)

> eine Invariante

一项不变者。

自由变式从一个例子出发。即使停在已形成的几项，它们也带着可随意继续的意思。不同变式在重合中显出一个不变者。

~~~lean
∀ n : Nat, ∃ f g : Nat → Bool, (∀ j, j < n → f j = true ∧ g j = true) ∧ (∀ j, f j = true) ∧ g n = false
~~~

**回译**　只记一项特征有无。无论给定多长的有限开头，都有两列在这段开头处处肯定。一列始终肯定，另一列紧接着就否定。

**范围**　两种续写都按任意数列来取。某一改变是否还容许把所得当作同一类的可能个例，才与变式的范围有关。

## 判断的形式、推论的相容和真理

### definite

[《形式逻辑与先验逻辑》§31，1929 年，第 83–85 页](<https://freidok.uni-freiburg.de/files/6005/6eR9R6csuD39sjOF/Husserl_Formale_und_transzendentale_Logik.pdf#page=96>) · [正文第 205 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L205) · [Lean 第 391 行](../arguments/Husserl.lean#L391)

> von dem Imaginären freie Sätze

不含虚概念的命题。

第 84 页把句式限定在本系统的概念形式内。第 85 页追叙最初的用意，借虚概念作中间演算，结论若已不含这些概念，在什么条件下仍是原公理的推论？

~~~lean
∀ {L M : Type} (old : L → Prop) (expanded : M → Prop) (embed : L → M) (neg : L → L), (∀ p, old p ∨ old (neg p)) → (∀ p, old p → expanded (embed p)) → (∀ p, expanded (embed p) → ¬ expanded (embed (neg p))) → ∀ p, expanded (embed p) → old p
~~~

**回译**　设原系统能推出各旧命题或其否定，扩充保留原有的推论，且不会把一对相反的旧命题都推出。若扩充推出旧命题 p，原系统必能推出 p，否则原系统能推出其否定，扩充就会同时推出两项。

**范围**　这是回到原语言的一组充分条件。将原判断的反面可推出写成一个分支，并把扩充对相反命题的相容性明列为假设。胡塞尔本人说两个系统若都是确定的，借虚概念演算就不会引出矛盾。

## 先验自我和习性的取得

### horizon

[《笛卡尔式沉思》第一沉思 §§6、9，法译本 PDF 23、29–30](<https://www.renaudiephilosophy.com/wp-content/uploads/2017/12/Me%CC%81ditations-carte%CC%81siennes.pdf#page=30>) · [正文第 223 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L223) · [Lean 第 378 行](../arguments/Husserl.lean#L378)

> un horizon ouvert

一个开放的视域。

活生生的当下自身在场，往事、能力和习性随着一个可继续展开的视域一同被意指。胡塞尔据此区分「我在」的必然确实与自我经验给得是否充分。

~~~lean
∃ c p : Bool → Prop, (∀ i, c i) ∧ (∃ i, p i) ∧ (∃ j, ¬p j) ∧ ¬(∀ q : Bool → Prop, (∃ i, c i ∧ q i) → ∀ i, q i)
~~~

**回译**　两种叙述能保留共同的核心，却在一件往事上有所出入。与核心相容的内容中，有些只属于一份叙述。

**范围**　共同核心在此由设定给出。胡塞尔对必然确实另有要求，反思时所给予者的不存在必须绝对不可设想。

### stance

[《巴黎讲演》，1929 年 2 月 25 日，论自我的习性](<https://www.tha.de/~harsch/germanica/Chronologie/20Jh/Husserl/hus_par2.html>) · [正文第 227 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L227) · [Lean 第 72 行](../arguments/Husserl.lean#L72)

> so vergeht dieser flüchtige Akt

这短暂的一次活动就过去了。

作判断的活动过去了，作出这次判断的我仍持有这个看法。价值判断和意志上的决定也能给自我留下持久的规定。

~~~lean
∀ b p : Bool, ∀ n : Nat, holding b (some p :: List.replicate n none) = p ∧ holding b (some p :: (List.replicate n none ++ [some (!p)])) ≠ p
~~~

**回译**　作出一次判断，此后任意多步都没有就同一件事作新决定，所持仍是这次判断。若再接受相反的判断，所持便改变。

**范围**　只记录同一件事上已接受的判断，空位表示这一步没有新的决定。习性怎样形成、怎样在变化中统合为一个人的性格，须由更长一段经历来说明。

## 另一个身体怎样显现

### other

[《笛卡尔式沉思》第五沉思 §§50–52，佩弗、列维纳斯法译本，PDF 102–107](<https://www.renaudiephilosophy.com/wp-content/uploads/2017/12/Me%CC%81ditations-carte%CC%81siennes.pdf#page=102>) · [正文第 241 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L241) · [Lean 第 94 行](../arguments/Husserl.lean#L94)

> la sphère « originale » d’autrui

他人自己的原初领域。

看到物体的正面，它的背面也一同被意指。转过去，背面可以亲见。他人的体验也随身体的显现而被我经验到，却始终由他自己亲历。

~~~lean
∀ {S X : Type} (M : S → S → Prop) (D C : S → X → Prop) (s : S) (b a : X), C s b → C s a → canPresent M D s b → (∀ t, M s t → ¬ D t a) → b ≠ a ∧ ¬ (∀ x, C s x → canPresent M D s x) ∧ ¬ (∀ x, C s x → ¬ canPresent M D s x)
~~~

**回译**　在同一出发点，两项都一同被意指。我能移到一个位置亲见其中一项，对另一项却没有这样的去处。因而两项有别，共同被意指的范围既有能由我亲见的，也有不能的。

**范围**　移动和亲见的主体始终是我。两种可能性是前提。§52 所说连续的举止可以印证我对他人的把握，印证与亲见在这里须分开。

## 触觉的双重定位与身体的定向中心

### touching

[《观念》第二卷，Hua IV，§§36–37，第 146–148 页](<https://link.springer.com/book/9789024702183>) · [正文第 253 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L253) · [Lean 第 332 行](../arguments/Husserl.lean#L332)

> Bei der Berührung von Hand mit Hand

一只手触到另一只手时。

手指摸玻璃，触感可以定位在手指上。两手相触，两边都能定位。每一份感觉又能从所摸之物和自己身体的感受两面来把握。

~~~lean
(∀ p, sites .left .glass p ↔ p = .left) ∧ (∀ p, sites .left .right p ↔ p = .left ∨ p = .right) ∧ (∀ p, sites .left .right p ↔ sites .right .left p)
~~~

**回译**　只把两手列作有感觉的部位。左手触玻璃，部位只有左手。两手相触，两处都在内。互换触与被触的位置，仍是这两处。

**范围**　记录的是触感所在的部位。每一处感觉怎样既让人摸到物的表面，又能在自己身上找到，还要分别描述。

### orientation

[《观念》第二卷，Hua IV，§41a，第 158–159 页，参 §52 第 205 页](<https://link.springer.com/book/9789024702183>) · [正文第 257 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L257) · [Lean 第 341 行](../arguments/Husserl.lean#L341)

> Der Leib als Orientierungszentrum

身体作为定向的中心。

我绕着桌子走，桌子相对于我的方向变了。我无论走到哪儿，身体总是我据以辨认这里和那里的定向中心。

~~~lean
∀ c d x k : Int, fromHere c c = 0 ∧ fromHere (c+k) (x+k) = fromHere c x ∧ (fromHere c x = fromHere d x ↔ c = d) ∧ (fromHere (c+k) x = fromHere c x ↔ k = 0)
~~~

**回译**　自身相对位置为零。中心与对象同移，相对位置不变。在同一条轴上，同一固定点的两个读数相等恰好在两个中心重合时。单移中心而不改读数，位移只能是零。

**范围**　计算先取定同一空间轴和朝向。两个主体怎样各自以自己的身体为中心，又经验到共同的空间，是 §52 的进一步分析。

### colour

[《观念》第二卷，Hua IV，§18，第 62–67 页](<https://link.springer.com/book/9789024702183>) · [正文第 261 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L261) · [Lean 第 318 行](../arguments/Husserl.lean#L318)

> mit der kranken Hand

用有病的那只手。

服山道年后看什么都变色。若要把变化归到感官上，还要找相应的经验根据。烧伤的手可由视觉察觉，我还能比较这只手和健手的触感。

~~~lean
∀ t : Bool, appears (!t) false = appears t true ∧ appears (!t) false ≠ appears t false ∧ ¬(∀ x y a b, appears x a = appears y b → x = y)
~~~

**回译**　在一次读数里，物的状态变动和感官条件变动能有同样的结果。让另一种查验条件保持不变，就能分辨两种物态。

**范围**　两种变动都用翻转一个值来代表，另一次查验已假定有稳定条件。实际经验中要从不同感官和不同时候的相互印证来认定何者正常。

## 行动的动机与「我能」

### response

[《观念》第二卷，Hua IV，§51，第 192–193 页](<https://link.springer.com/book/9789024702183>) · [正文第 269 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L269) · [Lean 第 355 行](../arguments/Husserl.lean#L355)

> Zustimmung

赞同。

我让对方知道我的要求，对方也转过来使我明白他的意思。他可以同意、拒绝或另提建议。他的建议又会成为我行动的动机。

~~~lean
answered (some .refuses) = true ∧ answered (some .counters) = true ∧ ¬(∀ a, answered a = true → a = some .accepts) ∧ ¬(∀ a, a ≠ some .accepts → answered a = false)
~~~

**回译**　回绝和另提一案都有回答。于是，即使没有赞同，对方也可以已经给了答复。

**范围**　记录只区分答复的种类。对方有意让我领会他的意思以及我怎样就此作答，须在交往中看出来。

### piano

[《观念》第二卷，Hua IV，§58 末至 §59，第 253–254 页](<https://link.springer.com/book/9789024702183>) · [正文第 271 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L271) · [Lean 第 368 行](../arguments/Husserl.lean#L368)

> Ich kann Klavier spielen

我会弹钢琴。

胡塞尔说我想能把这首曲子弹得流畅，练习指向的正是往后可以反复运用的能力。长期不练，原有的能力也会衰退。

~~~lean
performs true false true = performs false true true ∧ performs true true false = false ∧ performs true true true = true ∧ ¬(∀ u v a b c d, performs u a b = performs v c d → u = v)
~~~

**回译**　另取一刻的演奏，假定有技巧、有意愿、条件允许三项齐备才奏响。会弹却不想弹、想弹却不会、两者都有而条件不许，三种情形都没有演奏。单凭这一次的表现，无法辨明技巧。

**范围**　意愿和机会是这里另加的条件。公式截取一个时刻，学习本领、保持熟练和重新练习则都有各自的过程。

## 科学的危机和自然的数学化

### tolerance

[《欧洲科学的危机》§9a，Hua VI，第 22–26 页](<https://philotextes.info/spip/IMG/pdf/husserl_krisis.pdf#page=48>) · [正文第 283 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L283) · [Lean 第 414 行](../arguments/Husserl.lean#L414)

> nie zu erreichende Pole

永远达不到的极点。

手艺进步，工匠能把器物做得更平。沿可继续改进的方向，才出现实践所达不到的极限形状。几何学又能直接研究这些形状。

~~~lean
(∀ k : Nat, 0 < k → ∃ i : Nat, ∀ j : Nat, i ≤ j → k < j+1) ∧ ¬(∃ i : Nat, ∀ k : Nat, 0 < k → k < i+1)
~~~

**回译**　取第 j 步误差为 1/(j＋1)。对任一正整数 k，误差终会小于 1/k，此后保持。可在任何一次指定的步骤上，都还找得到那次误差未达到的界。

**范围**　证明用正分母的反向比较。误差律是为了分别考察两种量词次序而选定的。

### qualities

[《危机》§§9c–d，Hua VI，第 32–37 页](<https://philotextes.info/spip/IMG/pdf/husserl_krisis.pdf#page=59>) · [正文第 285 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L285) · [Lean 第 427 行](../arguments/Husserl.lean#L427)

> nicht a priori einzusehen

并非先天即可洞见。

琴弦的音高随振动的弦长而变。胡塞尔拿这类关系说明，借时空量间接规定感性内容，还要知道哪一种感性变化怎样依存于可测的变化。

~~~lean
(∀ b n, track b (n+1) = advance (track b n)) ∧ (∀ n, (track true n).1 = (track false n).1 ∧ (track true n).2 ≠ (track false n).2) ∧ ¬(∃ f : (Nat → Bool) → Bool, ∀ u, f (fun n => (track u n).1) = (track u 0).2)
~~~

**回译**　两份记录遵守同一条后继规则。每一刻形态相同、质项有别。只给出形态的全部记录，也没有一个函数能在两案中都找回最初的质项。

**范围**　这里令形态不动、质项逐次翻转，单看后继已有规则时两类记录之间还缺什么联系。原文从 §9c 的困难转到 §9d 的具体依存。

## 几何定理怎样流传下来

### recover

[《危机》附文三《几何学的起源》，Hua VI，第 375–377 页](<https://philotextes.info/spip/IMG/pdf/husserl_krisis.pdf#page=401>) · [正文第 299 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L299) · [Lean 第 132 行](../arguments/Husserl.lean#L132)

> das Vermögen der Reaktivierung der Uranfänge

重新激活最初开端的能力。

前提能重获原初明见，由此前提明见地推出的结果也能。胡塞尔随即指出，几何命题和操作方法可以代代相传，最初从生活实践中产生理想形体的能力却会失传。

~~~lean
∀ {X : Type} (B I : X → Prop) (R : X → X → X → Prop), (∀ x, B x → I x) → (∀ x y z, I x → I y → R x y z → I z) → (∀ x, Build B R x → I x) ∧ (∃ (W S : Nat → Prop) (r : Nat → Nat → Nat → Prop), (∀ i, S i → W i) ∧ S 0 ∧ W 1 ∧ ¬ S 1 ∧ Build W r 2 ∧ ¬ Build S r 2)
~~~

**回译**　起点都能重获明见，每次依规则从两个已明见的前提到结论都能重获明见，则沿任一有限推导都能如此。另取两个书面前提 0 和 1，按同一规则合起来得 2。若能亲自重获的起点只有 0，就能循书面前提推出 2，却无法仅由手里的原初明见重作这条推导。

**范围**　0、1、2 是三个命题的代号。前半明列每一步所需的条件，后半只问给定的起点和规则能通达哪些结论。其他取得明见的途径不在例中。

### finitude

[《危机》附文三《几何学的起源》，Hua VI，第 375–376 页](<https://philotextes.info/spip/IMG/pdf/husserl_krisis.pdf#page=400>) · [正文第 307 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L307) · [Lean 第 452 行](../arguments/Husserl.lean#L452)

> Ketten von Jahrhunderten

绵延几个世纪的推演链。

前提的原初明见可以重获，由此明见地推出的结论也可以。把这条法则用于几百年的推演，若还要求在一次活动中重作全程，个人和共同体的能力都被理想化了。

~~~lean
(∀ n, ∃ b, retrace b n) ∧ ¬(∃ b, ∀ n, retrace b n) ∧ (∀ a b, ∃ n, ¬retrace (a+b) n)
~~~

**回译**　每一条给定的有限链都有足够大的有限容量可供重作。先固定一份容量，总有一条更长的链。任取两份有限容量相加，仍有超出的长度。

**范围**　每步占一单位，两份容量可以相加，都是为检验量词次序而作的约定。历代的人怎样教学、留存记录和分次重获明见另有条件。

## 生活世界的先天结构和世界地平线

### intervals

[《危机》§36，Hua VI，第 142–143 页，参 §34b 第 128–129 页](<https://philotextes.info/spip/IMG/pdf/husserl_krisis.pdf#page=167>) · [正文第 317 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L317) · [Lean 第 466 行](../arguments/Husserl.lean#L466)

> Vorwissenschaftlich ist die Welt schon raumzeitliche Welt

在科学研究以前，世界就已经是时空世界。

研究者读量尺，要认得刻线和重合。胡塞尔在 §36 回头考察几何学所预设的时空结构，以及精确性如何经由理想化取得意义。

~~~lean
∀ k : Nat, (∀ i j, graduation k i = graduation k j ↔ i = j) ∧ (∀ i j, graduation k i < graduation k j ↔ i < j) ∧ (graduation k 1 - graduation k 0 = graduation k 2 - graduation k 1 ↔ k = 0)
~~~

**回译**　保留零点，把序号为正的刻线都向右移 k 个单位。重合和严格先后关系仍旧，头两段间距相等当且仅当 k 为零。

**范围**　这里已借用精确的长度单位。只记刻线的先后和重合，还未规定相邻两线相距多远。

### shifting

[《危机》§§37–38，Hua VI，第 145–148 页](<https://philotextes.info/spip/IMG/pdf/husserl_krisis.pdf#page=171>) · [正文第 323 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Husserl.md?plain=1#L323) · [Lean 第 484 行](../arguments/Husserl.lean#L484)

> jeweils Einzeldinge gegeben sind

每次都有个别事物被给予。

刻线、仪器和同事的记录都在世界中显现。世界总作为地平线先行给出，另一方面，总得有个别的东西正在被意识到，世界意识才能实际进行。

~~~lean
∀ w : Nat, (∀ t, ∃ i, ∀ n, t ≤ n → n ≤ t+w → attended w n i) ∧ (∀ i, attended w i i ∧ ∀ n, i < n → ¬attended w n i) ∧ ¬ (∃ i, ∀ n, attended w n i)
~~~

**回译**　第 n 次注意第 n 到第 n＋w 项。从 t 到 t＋w 的连续各次，都有一项贯穿其间。每项在与自己同号的那次受到注意，随后退出。没有一项始终受注意。

**范围**　这里只列各次单独留心的对象，能看到相邻几次的重叠和每个对象的退出。世界这一地平线是表中每一项作为世界中一物而被意识到的条件。
