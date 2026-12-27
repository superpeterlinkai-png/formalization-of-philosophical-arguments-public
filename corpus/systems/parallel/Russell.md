# 罗素　逐项对读与反例

[回到本章](../Russell.md) · [总目](../README.md) · [定义与证明](../arguments/Russell.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 「甲大于乙」中关系的方向

### orderLoss

[《数学的原则》1903，§215](<https://people.umass.edu/klement/pom/pom.html#sec215>) · [正文第 27 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L27) · [Lean 第 162 行](../arguments/Russell.lean#L162)

> symmetrical with regard to a and b

调换 a、b，整体没有改变

§215 检查把不对称关系归给两项组成的整体这一分析。

~~~lean
∀ {X Y : Type} (u : X → X → Y) (R : X → X → Prop) (s t : X), u s t = u t s → R s t → ¬ R t s → ¬ ∃ Q : Y → Prop, ∀ x y, R x y ↔ Q (u x y)
~~~

**回译**　只要有一对调换后所成整体相同、关系真假却不同，就不存在一个整体的性质在所有对象对上都给出这个关系。

**范围**　若用有序对，调换两项已经会改变整体。罗素进一步追问，这时怎样说明用以区分两个位置的关系。

## 〈论指称〉中的三道难题

### scott

[〈论指称〉1905，乔治四世段，转录本第 8 页](<https://www2.lawrence.edu/fast/ryckmant/On%20Denoting.pdf#page=8>) · [正文第 51 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L51) · [Lean 第 10 行](../arguments/Russell.lean#L10)

> one and only one man wrote Waverley

恰有一人写了《威弗利》

乔治四世想知道斯科特是不是《威弗利》的作者。描述在所问内容中展开，是次要出现。先认定实际的唯一作者再说国王想知道什么，是主要出现。

~~~lean
openQuestion (fun s => theAuthor (wroteIn s) (fun a => true = a)) ∧ ¬ theAuthor (wroteIn true) (fun a => openQuestion (fun _ => true = a))
~~~

**回译**　把「《威弗利》的唯一作者」放在所问内容中，实际情形下斯科特是唯一作者，另一设想下他不是。若先固定实际的唯一作者，再问斯科特和这位作者是不是同一人，就得不到这一真一假的两个答案。

**范围**　true 分别标记实际情形和斯科特。openQuestion 只记前一情形答是、后一情形答否。原文中见其人而不知其名的认知差别，还要另作说明。

**编者另设的条件检验**　把各个备选情形的唯一作者都固定成实际作者。

~~~lean
openQuestion (fun _ => theAuthor (wroteIn true) (fun a => true = a)) ∧ ¬ theAuthor (wroteIn true) (fun a => openQuestion (fun _ => true = a))
~~~

[反例与反证](../arguments/Russell.lean#L381)　两种情形的判语随即相同，尚有疑问所需的两种不同答案就不可能并存。

### failedUse

[斯特劳森〈论指称〉，Mind 1950，第 330 页。对读罗素《我的哲学发展》第 243 页](<https://semantics.uchicago.edu/kennedy/classes/f09/semprag1/strawson50.pdf#page=12>) · [正文第 59 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L59) · [Lean 第 319 行](../arguments/Russell.lean#L319)

> simply didn't arise

根本还谈不上

斯特劳森说，在没有国王的场合，明智与否的问题无从谈起。下式分别检查肯定句和描述主要出现的否定句。

~~~lean
∀ {A : Type} (K W : A → Prop), (∀ x, ¬ K x) → ¬ theAuthor K W ∧ ¬ theAuthor K (fun a => ¬ W a)
~~~

**回译**　无王时，恰有一王且他明智不成立，恰有一王且他不明智也不成立。

**范围**　两句都要求有唯一的国王。罗素据前一句不成立判它为假，斯特劳森所谈的是这次使用能否成功指到对象。

### recoveredUse

[罗素《我的哲学发展》第十八章，第 243 页](<https://archive.org/download/in.ernet.dli.2015.125760/2015.125760.My-Philosophical-Development.pdf#page=248>) · [正文第 59 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L59) · [Lean 第 327 行](../arguments/Russell.lean#L327)

> wise

明智的

给定日期、范围和唯一所指，再比较整句的外否定和对这位国王的否定判断。

~~~lean
∀ {A : Type} (K W : A → Prop) (a : A), (∀ x, K x ↔ x = a) → (¬ theAuthor K W ↔ theAuthor K (fun x => ¬ W x))
~~~

**回译**　给定恰好一位符合描述者，整句的外否与这唯一的人不明智等价。

**范围**　在同一个人被成功指到的前提下，两者真值条件相同。斯特劳森还讨论说话场合与听者能否辨认所指。

## 恶性循环、命题函数的阶与计数

### orders

[怀特海、罗素《数学原理》卷一初版，导论第二章 39–40、56 页](<https://www.gutenberg.org/files/78050/78050-h/78050-h.htm>) · [正文第 65 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L65) · [Lean 第 24 行](../arguments/Russell.lean#L24)

> of the lowest order compatible

与所取自变量相容的最低阶

两位作者从恶性循环谈到表观变项的范围与谓词性。下式抽出一条足以防止循环的条件。

~~~lean
∀ {X : Type} (U : X → X → Prop) (r : X → Nat), (∀ p q, U p q → r q < r p) → ∀ x, ¬ Needs U x x
~~~

**回译**　每次定义依赖若严格降阶，经一步或更多有限步就不可能又依赖自身。

**范围**　式中用自然数标记层次。实际表达式可取哪些自变量、量化涉及哪些阶，须依原书另定。

### generals

[怀特海、罗素《数学原理》卷一，1910，导论第二章第六节，第 59 页及注 20](<https://www.gutenberg.org/files/78050/78050-h/78050-h.htm#Page_59>) · [正文第 71 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L71) · [Lean 第 172 行](../arguments/Russell.lean#L172)

> given by actual enumeration

能逐个写出这些谓词

两位作者用拿破仑与将领作例，指出实际列举各谓词后作析取，可以不再量化遍取谓词。

~~~lean
∀ {A Q : Type} (V : Q → A → Prop), (∃ q, ∀ a, ¬ V q a) → (∀ a, ∃ q, ∀ x, V q x ↔ x = a) → (∀ p q, ∃ r, ∀ x, V r x ↔ V p x ∨ V q x) → ∀ xs : List A, ∃ f, ∀ a, V f a ↔ a ∈ xs
~~~

**回译**　能表示空项、每个单项且能作二项析取，便能对任何有限列出的名单造出一个恰好圈中名单上那些人的谓词。

**范围**　例中以出生时刻为个别化特征。下式把可逐一指认每位成员写作条件，并为空名单添上恒假谓词。

### coextension

[《数学原理》卷一，导论第三章，第 78 页](<https://www.gutenberg.org/files/78050/78050-h/78050-h.htm#Page_78>) · [正文第 75 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L75) · [Lean 第 190 行](../arguments/Russell.lean#L190)

> the derived function is always extensional

所构成的函数总是外延的

新条件要求有一个同外延的谓词性代表满足原条件。即使有些函数找不到代表，新条件本身仍只依外延而定。

~~~lean
∀ {F A : Type} (v : F → A → Prop) (L C : F → Prop) (p q : F), (∀ a, v p a ↔ v q a) → (derived v L C p ↔ derived v L C q)
~~~

**回译**　两个表达式在所有对象上相合，寻找满足条件的低阶同外延代表就给出同一答案，原条件本身可以检查写法。

**范围**　只把表达式、适用对象和代表资格分型。限制到同一自变量类型，未恢复原书的整套阶次。

### wording

[《数学原理》卷一，导论第三章，第 78 页](<https://www.gutenberg.org/files/78050/78050-h/78050-h.htm#Page_78>) · [正文第 75 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L75) · [Lean 第 215 行](../arguments/Russell.lean#L215)

> true when the original function is false

衍生问法可真而直接问为假

原书指出非外延条件可能在原函数处为假，在同外延的代表处为真。下式取两个写法标签来演示。

~~~lean
∃ v : Bool → Unit → Prop, ∃ C : Bool → Prop, (∀ a, v true a ↔ v false a) ∧ derived v (fun _ => True) C false ∧ ¬ C false
~~~

**回译**　有两种写法，对唯一对象是否适用，两者判断相同。两种写法都可充当代表。第二种有同外延的代表能通过检查，自己却通不过。

**范围**　布尔值标记写法。证明取两式都适用于唯一对象，且只让第一种写法通过。式中只要求两式同外延，即使两式都不适用，仍可作出同样的区分。

### regain

[《数学原理》卷一，导论第三章，第 78–79 页](<https://www.gutenberg.org/files/78050/78050-h/78050-h.htm#Page_78>) · [正文第 77 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L77) · [Lean 第 199 行](../arguments/Russell.lean#L199)

> provided this function is extensional

在原函数具有外延性的条件下

原书用可化归公理恢复原有外延条件的真值。反向是这里的补证，用来说明一律恢复时的要求。

~~~lean
∀ {F A : Type} (v : F → A → Prop) (L : F → Prop), (∀ f, ∃ p, L p ∧ ∀ x, v p x ↔ v f x) ↔ (∀ C : F → Prop, (∀ p q, (∀ x, v p x ↔ v q x) → (C p ↔ C q)) → ∀ f, derived v L C f ↔ C f)
~~~

**回译**　每式有低阶同外延代表，恰好当每一个只看外延的条件改经代表判定都能恢复原值。反向把条件取成恒真即够。

**范围**　本模型的 C 在全体 F 上有意义。不能把结论拿到原条件只在低阶有意义、直接应用会越型之处。

## 时间经验、过去与瞬间的次序

### pastAll

[〈论时间的经验〉第 227 页第 9 条，另见第 223 页及第 233 页 b–d](<https://archive.org/download/jstor-27900529/27900529.pdf#page=17>) · [正文第 203 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L203) · [Lean 第 349 行](../arguments/Russell.lean#L349)

> earlier than the whole of the present

早于现在的整个范围

一段现在之内能听出先后。罗素因此把过去规定在整个现在之前，并区分已经过去和被记起。

~~~lean
let now := fun x : Nat => x = 2 ∨ x = 3; let past := fun x => ∀ y, now y → x < y; let recalled := fun x : Nat => x = 0; (∀ x, recalled x → past x) ∧ (∃ x, past x ∧ ¬recalled x) ∧ ∃ x y, now x ∧ now y ∧ x < y ∧ ¬past x
~~~

**回译**　把二、三划入现在，只有零被记起。记起的都过去，一也过去却没被记起。二早于三，仍在现在。

**范围**　用四个有先后的样本检验蕴含方向。编号沿用自然数，未从数值序列解释意识怎样识别过去。

### wholeReturn

[〈论时间的经验〉第 229–230 页，整个状态重现](<https://archive.org/download/jstor-27900529/27900529.pdf#page=20>) · [正文第 207 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L207) · [Lean 第 360 行](../arguments/Russell.lean#L360)

> the whole momentary state

一瞬间的整个状态

设不同时刻的成员可以逐一重现，检查用成员类表示先后所需的条件。

~~~lean
∀ (T E : Type) (atTime : T → E → Prop) (earlier : T → T → Prop), (∃ R : (E → Prop) → (E → Prop) → Prop, (∀ I, ¬R I I) ∧ ∀ s t, earlier s t → R (atTime s) (atTime t)) ↔ ∀ s t, earlier s t → ∃ x, ¬(atTime s x ↔ atTime t x)
~~~

**回译**　可以只据两次的成员类给出一条无自环而保留每次在先的关系，当且仅当凡有先后的两次至少有一个成员不同。

**范围**　反向可取两组不相同作关系。这已保留每一对先后，反过来还不能凭组的差异判定哪次在先。

## 《哲学问题》中的外物、亲知与归纳

### fed

[《哲学问题》第六章，喂鸡的例子](<https://www.gutenberg.org/cache/epub/5827/pg5827.txt>) · [正文第 331 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L331) · [Lean 第 46 行](../arguments/Russell.lean#L46)

> fed the chicken every day

每天喂鸡

鸡已形成对下次喂食的期待。罗素接着分别讨论预期下一例和相信普遍规律所依据的归纳原则。

~~~lean
∀ k : Nat, ∃ P Q : Nat → Prop, (∀ i, i < k → P i ∧ Q i) ∧ (∀ i, P i) ∧ ¬ Q k
~~~

**回译**　任给一段有限时间，有两份历程在此期间天天都喂。一份一直喂，另一份到下一日不喂。

**范围**　演算只用已见的有限记录。两种延续的概率如何随观察改变，还得另给原则。

## 《哲学问题》中的真与假

### directed

[《哲学问题》1912，第十二章，奥瑟罗](<https://www.gutenberg.org/cache/epub/5827/pg5827.txt>) · [正文第 341 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L341) · [Lean 第 35 行](../arguments/Russell.lean#L35)

> in a different order

按不同次序

奥瑟罗作判断时，爱是判断的对象之一。若信念为真，爱又应在事实中按判断的方向把两个人联起来。

~~~lean
∀ {A : Type} (R : A → A → Prop) (x y : A), R x y → ¬ R y x → ¬ ∃ V : (A → Prop) → Prop, ∀ i j, V (fun z => z = i ∨ z = j) ↔ R i j
~~~

**回译**　只要有一对人正向关系成立、倒过来不成立，便不能只凭这两人的无序集合在所有场合判关系是否成立。

**范围**　演算另设一个只在单向成立的关系，检查把两个人收进同一张名单时丢失的次序。

## 各处的所见与公共空间

### unobserved

[《我们关于外间世界的知识》第三讲，1914，所据 1922 年重印](<https://www.gutenberg.org/cache/epub/37090/pg37090.txt>) · [正文第 349 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L349) · [Lean 第 56 行](../arguments/Russell.lean#L56)

> unperceived perspectives

未被感知的透视

罗素从各位置所见的面貌构成一物，进一步用到无人占据的位置。

~~~lean
∀ {X : Type} (O : X → Prop) (v : X → Bool), (∀ w, fits O v w → ∀ i, v i = w i) ↔ ∀ i, O i
~~~

**回译**　允许所有二值分配时，只凭已观察各处的值就能唯一确定整份分配，恰在处处都已观察时。

**范围**　各处可独立取值，因而未见处可以翻转。把相似、连续或物理规律作为约束后，可允许的分配会改变。

### twoTimes

[〈论原因概念〉，收入《神秘主义与逻辑》第九篇，引力方程段](<https://www.gutenberg.org/cache/epub/25447/pg25447.txt>) · [正文第 351 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L351) · [Lean 第 75 行](../arguments/Russell.lean#L75)

> earlier or later instant

较早或较晚的时刻

从两个时刻的位置向两面推算。下式取等时距、二阶差分恒定的离散示例。

~~~lean
∀ a u v w : Int, (law a u v w ↔ w = 2*v-u+a) ∧ (law a u v w ↔ u = 2*v-w+a) ∧ ∃ p q, law a p v q ∧ q ≠ w
~~~

**回译**　在所取规律中，知道相邻两次位置，可以向前或向后算出第三次。只给中间一次，即便固定加速度项，仍能找到不同于指定末项的解。

**范围**　这个例子用相邻两段位移的差作已知量，左右两端均可由另一端和中点解出。罗素原例谈引力方程。

**编者另设的条件检验**　先前的位置没有给定，仍要求一个中间位置和一项加速度唯一钉住所指定的末位置。

~~~lean
∀ a u v w : Int, (law a u v w ↔ w = 2*v-u+a) ∧ (law a u v w ↔ u = 2*v-w+a) ∧ ∀ p q, law a p v q → q = w
~~~

[反例与反证](../arguments/Russell.lean#L387)　加速度取零，中间在零，开头在负一、末尾在一就服从规律。末位置无须等于零。

## 逻辑原子主义中的事实与分析

### inventory

[《逻辑原子主义哲学》1918 年讲演，第一讲，选本第 9 页](<https://web.stanford.edu/~paulsko/papers/Russell_LA_Select.pdf#page=4>) · [正文第 355 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L355) · [Lean 第 82 行](../arguments/Russell.lean#L82)

> all the particular facts there are

所有的个别事实

罗素要求把清单已列尽这件事也交代出来。

~~~lean
∀ {X : Type} (L : X → Prop), (∀ P : X → Prop, (∀ i, L i → P i) → ∀ i, P i) ↔ ∀ i, L i
~~~

**回译**　清单里逐项成立的每个条件都能推广到全域，当且仅当清单已列尽。

**范围**　反向检验只需让「已列入」本身充当一个条件。罗素把完备记述所需的补充称作一般事实，这还涉及他的事实观。

## 听到「纽约」便想起一张画

### history

[《心的分析》1921，第四讲开头，记忆性现象](<https://www.gutenberg.org/cache/epub/2529/pg2529.txt>) · [正文第 367 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L367) · [Lean 第 87 行](../arguments/Russell.lean#L87)

> past occurrences in the history

经历中过去发生的事

罗素借「纽约」一词在不同听者心中引起的意象，说明经历怎样进入反应规律。

~~~lean
∀ {A B C : Type} (r : A → B → C) (_a : A), (∃ g : B → C, ∀ h s, r h s = g s) ↔ ∀ h k s, r h s = r k s
~~~

**回译**　给定一个可用的经历，反应函数可去掉经历项，恰在同一刺激下换经历从不改变反应时。

**范围**　这里从确定的反应函数中消去一个变项。若将经历留下的脑状态计入当前刺激的资料，比较的条件也就改变。

## 《物的分析》中的知觉与物理推断

### frown

[《物的分析》第二十四章，1927 年第 255 页，近看与远看](<https://archive.org/download/in.ernet.dli.2015.221533/2015.221533.The-Analysis.pdf#page=264>) · [正文第 389 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L389) · [Lean 第 342 行](../arguments/Russell.lean#L342)

> his appearance is not changed if he frowns

若他皱眉，远看起来仍旧一样

两种近处看得出差别的表情，从远处可能显得一样。这里追踪两种表情同远处外观的对应方向。

~~~lean
∃ S : Bool → Bool → Prop, (∀ a b c, S a b → S a c → b = c) ∧ S true false ∧ S false false ∧ (true : Bool) ≠ false
~~~

**回译**　有一种对应，每个左项至多有一个右项，但两个不同的左项都配到同一右项。

**范围**　两个近景都配到同一远景。原例中影响分辨的观看距离，在这里由两组标签代替。

### stimulus

[《物的分析》第二十四章，1927 年第 255 页，依上下文校读](<https://archive.org/download/in.ernet.dli.2015.221533/2015.221533.The-Analysis.pdf#page=264>) · [正文第 389 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L389) · [Lean 第 336 行](../arguments/Russell.lean#L336)

> differing percepts have differing stimuli

不同的知觉有不同的刺激

印本写 xSx′、ySy′。依知觉之异回推刺激之异的上下文，改试 xSy、x′Sy′。

~~~lean
∀ {D : Type} (S : D → D → Prop), (∀ a b c, S a b → S a c → b = c) → ∀ x x' y y', S x y → S x' y' → y ≠ y' → x ≠ x'
~~~

**回译**　若每一个左项至多对应一个右项，x 配到 y，x′ 配到 y′，而右边两项相异，那么左边两项也相异。

**范围**　为使两种写法都能成式，暂让两端同属一个类型。校读的配对由本章提出，照印本配对的反例另见证明文件中 Scope 部分。

**编者另设的条件检验**　照 1927 年印本第 255 页连接字母，保留下文两对不等式。

~~~lean
∀ {D : Type} (S : D → D → Prop), (∀ a b c, S a b → S a c → b = c) → ∀ x x' y y', S x x' → S y y' → y ≠ y' → x ≠ x'
~~~

[反例与反证](../arguments/Russell.lean#L394)　S 把两种状态都送到假。取 x、x′ 同为假，y 为真，y′ 为假。印出的两条关系成立，y 与 y′ 相异，x 和 x′ 却相同。

### microscope

[《物的分析》1927，第三十八章，400 页](<https://www.gutenberg.org/cache/epub/77427/pg77427-images.html>) · [正文第 391 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L391) · [Lean 第 136 行](../arguments/Russell.lean#L136)

> dissimilar under the microscope

在显微镜下显得有别

罗素凭一般规律从显微镜下的差别推想肉眼所受刺激也有差异。下式另求细记录能保留全部粗分类的条件。

~~~lean
∀ {D E F : Type} (p : D → E) (q : D → F), (∀ a b, q a = q b → p a = p b) ↔ ∀ C : E → Prop, ∃ K : F → Prop, ∀ a, C (p a) ↔ K (q a)
~~~

**回译**　精细记录相同总能保证粗看相同，恰好每个对粗看分类的条件都能在精细记录中找出等效条件。

**范围**　从一对物体可看出新的差异，扩展到同一批对象上的一切分类，才要逐对查此条件。

## 《意义与真理的探究》中的词、知觉与根据

### shades

[《意义与真理的探究》1940，所链选页据 Spokesman 版第 126 页](<https://www.normalesup.org/~sage/Reflexions/Sciences/BRinquiryMeanTruth.pdf#page=4>) · [正文第 413 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L413) · [Lean 第 231 行](../arguments/Russell.lean#L231)

> identity is transitive

同一性具有传递性

罗素把三块颜色排列成相邻两两不能分辨、首尾可分辨的情形。本章查能否给各块贴上固定的色号。

~~~lean
∀ {A C : Type} (S : A → A → Prop) (x y z : A), S x y → S y z → ¬ S x z → ¬ ∃ f : A → C, ∀ a b, S a b ↔ f a = f b
~~~

**回译**　若第一块颜色和第二块不能分辨、第二块和第三块不能分辨，第一块和第三块却能分辨，就没有任何一套色号能做到两块颜色号码相同当且仅当它们不能分辨。

**范围**　罗素另给出辨认同一色调的必要条件。与任一第三色块比较，可分和不可分的判断都须一致。

### empiricism

[《意义与真理的探究》，所链选页第 207 页](<https://www.normalesup.org/~sage/Reflexions/Sciences/BRinquiryMeanTruth.pdf#page=7>) · [正文第 419 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L419) · [Lean 第 237 行](../arguments/Russell.lean#L237)

> itself cannot be known

这条原则自身不能成为知识

罗素说经验主义作为知识论即使为真，也不能被知道。下式将原则自身缺乏相应经验根据列作一个前提。

~~~lean
∀ {P : Type} (T K E : P → Prop) (e : P), (T e → ∀ p, K p → E p) → ¬ E e → (K e → T e) → ¬ K e
~~~

**回译**　若原则真则所知皆具相应经验根据，原则本身欠缺它，又若知道这个原则就要求它真，那么不能知道它。

**范围**　节选第 207 页没有展开为何这一原则自身不能得到所要求的根据。要证明第二个前提，须说明知识依赖经验的具体方式。

### stillTrue

[《意义与真理的探究》，所链选页第 207 页](<https://www.normalesup.org/~sage/Reflexions/Sciences/BRinquiryMeanTruth.pdf#page=7>) · [正文第 419 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L419) · [Lean 第 242 行](../arguments/Russell.lean#L242)

> may be true

它仍可能是真的

同一段还保留经验主义可能为真的判断。演算检验它与原则自身不可知如何相容。

~~~lean
∃ T K E : Bool → Prop, T true ∧ K false ∧ ¬ E true ∧ (∀ p, K p → T p) ∧ (T true ↔ ∀ p, K p → E p)
~~~

**回译**　两句话都真，第二句已知也有根据。第一句没有这样的根据，且它真当且仅当凡所知都有根据。

**范围**　两个命题标签分指原则和另一句已知的话。把原则判真后，每一条已知的话都有经验根据。

### moor

[《我的哲学发展》第十五章，第 186 页](<https://archive.org/download/in.ernet.dli.2015.125760/2015.125760.My-Philosophical-Development.pdf#page=191>) · [正文第 423 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L423) · [Lean 第 223 行](../arguments/Russell.lean#L223)

> on the moor

在荒野上

罗素在荒野相遇的例子中区分使一项判断为真的遭遇和作判断时能说清的内容。

~~~lean
∀ {A : Type} (a b : A), a ≠ b → ∃ met : Bool → A → Prop, (∀ w, ∃ x, met w x ∧ ∀ y, met w y → y = x) ∧ ¬ ∃ x, ∀ w, met w x
~~~

**回译**　只要有两个不同候选人，就能给出两种情况，各自都恰好遇见一人，却没有哪一人两种情况都遇见。

**范围**　每种经历都限定只遇见一人。各个具体判断所表达的认知状态有哪些共同成分，仍须依第 186–187 页的分析说明。

## 类比与科学推断的五项公设

### analogy

[《人类的知识》1948，第六部第八章，英文节录 PDF 第 3 页，页中标出原书第 428 页起处](<https://www.homeworksmontana.com/wp-content/uploads/edd/2021/11/russellargumentfromanalogyforotherminds.pdf#page=3>) · [正文第 427 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L427) · [Lean 第 97 行](../arguments/Russell.lean#L97)

> plurality of causes

多种原因

罗素先讨论能否由言行确定地推回他心，随后把结论限于多数情形的或然推断。

~~~lean
∀ {D : Type} (O B : D → Prop), (∀ A : D → Prop, (∀ i, O i → (A i ↔ B i)) → ∀ i, B i → A i) ↔ ∀ i, B i → O i
~~~

**回译**　即使已查范围内原因候选与迹象同现同缺，要对任意这种候选都能从迹象必然推回，必须且只须凡有迹象都已查过。

**范围**　演算在已查处给了双向条件，在其余地方容许任意补全。原文公设以能查处每例 B 都有前因 A 为据，支持对多数 B 的推断。

### drift

[《我的哲学发展》第十六章，第 202 页](<https://archive.org/download/in.ernet.dli.2015.125760/2015.125760.My-Philosophical-Development.pdf#page=207>) · [正文第 433 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L433) · [Lean 第 250 行](../arguments/Russell.lean#L250)

> quasi-permanence

准持存

准持存公设说，在邻近时地往往会有极相似的事件。下式取一列测值来观察逐步积累的变化。

~~~lean
∀ n : Nat, 1 < n → ∃ v : Nat → Nat, (∀ t, v t ≤ v (t+1) ∧ v (t+1) ≤ v t + 1) ∧ v 0 + 1 < v n
~~~

**回译**　不论给出哪一个大于一的时刻，都有每步非降且最多增一的序列，到那里已超出初值的一单位范围。

**范围**　为便于计算，固定地点，取每一步都相差一单位的例子。原文借局部相似说明常识如何把各次事件归给同一人或物。

### gaps

[《我的哲学发展》第十六章，第 203 页](<https://archive.org/download/in.ernet.dli.2015.125760/2015.125760.My-Philosophical-Development.pdf#page=208>) · [正文第 435 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L435) · [Lean 第 256 行](../arguments/Russell.lean#L256)

> not contiguous

彼此不邻接

时空连续性公设在因果相联的事件不邻接时要求中介。自然数时刻上的例子让每次细分取出的前段也保留联系。

~~~lean
∀ R : Nat → Nat → Prop, (∀ s t, R s t → ∃ u, s < u ∧ u < t ∧ R s u) → ∀ s t, ¬ R s t
~~~

**回译**　若每段联系都须能取严格居中的时刻且首段还是联系，就连一段联系也留不下。右端时刻不能无限下降。

**范围**　原文的要求到相邻处便可停止。下式用右端的严格下降标明这一界限。罗素自己关心时空次序对因果联系的依赖是否会使公设成为重言式。

### broadcast

[《我的哲学发展》第十六章，第 203 页](<https://archive.org/download/in.ernet.dli.2015.125760/2015.125760.My-Philosophical-Development.pdf#page=208>) · [正文第 437 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L437) · [Lean 第 266 行](../arguments/Russell.lean#L266)

> structural postulate

结构公设

广播的电磁波和听者的感觉可以在结构上对应。下式单取结构相同来检验能认出什么。

~~~lean
∃ s : Bool → Bool, ∃ form : Bool → Nat, (∀ i j, form (s i) = form (s j)) ∧ ¬ ∃ o, ∀ i, s i = o
~~~

**回译**　两个听者的直接来源可在所取的结构记号上完全一样，却是两个来源。

**范围**　两个来源取同一记号。原文推至共同起点还用到各事件围绕中心分布、相隔不远和各条因果线索。

### joint

[《我的哲学发展》第十六章，第 204 页](<https://archive.org/download/in.ernet.dli.2015.125760/2015.125760.My-Philosophical-Development.pdf#page=209>) · [正文第 441 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L441) · [Lean 第 274 行](../arguments/Russell.lean#L274)

> probability of all three

三项的概率

罗素说两件事实和联系它们的原则能彼此支持。若把三者的概率读作同一证据下的合取概率，就会遇到下列上界。

~~~lean
∀ a b c : Nat, a ≤ a + b ∧ a + b ≤ a + b + c
~~~

**回译**　三项都成立的次数不多于第一项成立的次数，后者不多于总数。b 包括第一项成立却未三项齐全的所有情况。

**范围**　取共同正分母即可比较频率。若新证据改变了分母，要改用下一则的计算。

### givenTwo

[《我的哲学发展》第十六章，第 204 页](<https://archive.org/download/in.ernet.dli.2015.125760/2015.125760.My-Philosophical-Development.pdf#page=209>) · [正文第 443 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L443) · [Lean 第 310 行](../arguments/Russell.lean#L310)

> mutual coherence

相互协调

这里试按取得另外两项作证据前后，第一项可信程度的变化来解释相互支持。

~~~lean
∀ a b c d : Nat, (a+b)*(a+c) < a*(a+b+c+d) ↔ b*c < a*d
~~~

**回译**　按第一项与新证据同有、仅前者、仅后者、同无依次计数。得到证据后第一项的频率严格升高，交叉相乘恰等于异侧两格之积小于对角两格之积。

**范围**　总数和证据例数须为正。这个条件只保证第一项的可信度提高。要轮流提高三项的可信度，还得逐项检验。

## 1927 年讲演中的第一因与福音书中的基督

### regress

[《我为什么不是基督徒》1927，第一因论证](<https://dhspriory.org/kenny/PhilTexts/Russell/Why%20I%20am%20not%20a%20Christian.htm>) · [正文第 459 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L459) · [Lean 第 150 行](../arguments/Russell.lean#L150)

> If everything must have a cause

如果一切必有原因

罗素用「谁造了上帝」追问因果前提的适用范围。他还认为世界可以没有开端。下式单查回溯必至第一项这一步。

~~~lean
∃ R : Nat → Nat → Prop, (∀ x y z, R x y → R y z → R x z) ∧ (∀ x, ¬ R x x) ∧ (∀ x, ∃ y, R y x) ∧ ¬ ∃ x, ∀ y, ¬ R y x
~~~

**回译**　有传递且无自环的先行关系，每一项都另有先行者，找不到一个完全没有先行者的起点。

**范围**　演算以反向自然数序给出例子。它考察所设关系的次序条件，实际世界的因果历程另须考察。

## 制度对欲望与冲动的培养

### floorPay

[《到自由之路》1918，第四章末，劳动和报酬](<https://www.gutenberg.org/cache/epub/690/pg690.txt>) · [正文第 467 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L467) · [Lean 第 108 行](../arguments/Russell.lean#L108)

> whether they work or not

不论是否工作

一笔所得足以维持必需生活，愿意做共同体认可的有用工作者再多得一些。

~~~lean
∀ n k : Nat, 0 < k → ∃ pay : Bool → Nat, (∀ b, n ≤ pay b) ∧ pay true = pay false + k ∧ pay false < pay true
~~~

**回译**　给定基数与正的增给额，可以安排两种领取额，二者都达下限，具增给资格的那份多给这笔金额。

**范围**　暂取两档，增给额设为正。罗素还讨论了半日工、特别令人厌恶的工种和非因自身过错闲着的人。增给多少受总产出限制。

### competition

[《自由思想与官方宣传》1922，康韦纪念讲演，开头的自由标准](<https://www.gutenberg.org/cache/epub/44932/pg44932.txt>) · [正文第 471 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L471) · [Lean 第 120 行](../arguments/Russell.lean#L120)

> free competition among beliefs

不同信念之间的自由竞争

罗素用信念能否自由竞争界定思想自由。各方要有机会陈述理由，并在法律和经济上受到平等对待。

~~~lean
∀ {X : Type} (A L E : X → Prop), (∀ x, L x) → (freeOn A L E ↔ (∀ x, A x) ∧ (∀ x, E x))
~~~

**回译**　若各意见所受法律待遇均合要求，在三项并取的判准下，还要每一方都能陈述理由并免于经济上的区别待遇。

**范围**　三项要求来自讲演，推论消去已满足的法律条件。可得证据是否受宣传歪曲、求职是否受信念影响，要看具体情形。

## 《权力论》中的预期效果与集体决定

### painters

[《权力论》1938，第三章，所链印本第 35 页](<https://archive.org/download/poweranewsociala022256mbp/poweranewsociala022256mbp.pdf#page=35>) · [正文第 479 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L479) · [Lean 第 280 行](../arguments/Russell.lean#L280)

> paint good pictures

画出好画

罗素说两位画家各实现一个不同的愿望，无法据此精确比较权力。下式只比愿望实现的范围。

~~~lean
∀ {G : Type} (a b : G → Prop), (¬ atLeast a b ∧ ¬ atLeast b a) ↔ (∃ g, b g ∧ ¬ a g) ∧ (∃ g, a g ∧ ¬ b g)
~~~

**回译**　在共同愿望清单上，双方都不能涵盖另一方的成就，恰当双方各有一项对方未实现的愿望。

**范围**　用包含关系比较实现的愿望。第 35 页另一个例子印作 no more，正文按页图保留。

### scale

[《权力论》第三章，第 35 页](<https://archive.org/download/poweranewsociala022256mbp/poweranewsociala022256mbp.pdf#page=35>) · [正文第 479 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L479) · [Lean 第 293 行](../arguments/Russell.lean#L293)

> become rich

致富

把两位画家的成就按画作与财产分别赋权，检验排序怎样随权重而变。

~~~lean
∀ p q : Nat, p < q → ∃ V : Bool → Bool → Nat, V true false < V true true ∧ V false true < V false false ∧ (∀ w, V w true + V w false = p + q)
~~~

**回译**　给定一低一高两档，总权重相同的两种分法可使两项目的各在一种分法中占先。

**范围**　权重由这里的例子指定，原书没有规定二者的换算率。

### interference

[《权力论》第十八章，印本第 290 页（PDF 第 292 页）](<https://archive.org/download/poweranewsociala022256mbp/poweranewsociala022256mbp.pdf#page=292>) · [正文第 481 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L481) · [Lean 第 303 行](../arguments/Russell.lean#L303)

> technical reason

技术上的理由

罗素询问哪些事情需要共同决定，什么理由才足以容许干预。

~~~lean
∀ {D : Type} (T O L : D → Prop), (∀ x, ¬ T x → L x → O x) → ∀ x, ¬ T x → ¬ O x → ¬ L x
~~~

**回译**　若无技术需要时每次可正当限制自由都须有重要公共秩序理由，那么两项理由俱缺时没有这种许可。

**范围**　L 表示干涉自由有正当理由，O 表示有足够重要的公共秩序理由。原文给出缺少技术需要时的一项必要条件。

## 1955 年的联署宣言

### threat

[《罗素—爱因斯坦宣言》1955 年 7 月 9 日，风险段与末尾决议](<https://pugwash.org/1955/07/09/statement-manifesto/>) · [正文第 497 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L497) · [Lean 第 127 行](../arguments/Russell.lean#L127)

> these results are possible

这些后果有可能发生

十一位联署者认为未来世界大战必动用核武器。正文说最坏后果可能发生，无法保证它不会发生。

~~~lean
∃ W U E : Nat → Prop, (∀ i, W i → U i) ∧ (∃ i, W i ∧ U i ∧ E i) ∧ ¬ (∀ i, W i → E i) ∧ ∃ i, ¬ W i ∧ ¬ E i
~~~

**回译**　可以这样安排场景。凡发生世界大战就动用核武器。其中有一场世界大战动用了核武器且出现最坏后果，另有世界大战没有出现最坏后果。还有场景既没有世界大战，也没有出现最坏后果。

**范围**　这些场景显示两句判断如何并立。最坏后果在现实中有多大风险，宣言诉诸科学家和军事专家的判断。
