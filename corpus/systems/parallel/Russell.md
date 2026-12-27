# 罗素　逐项对读与反例

[回到本章](../Russell.md) · [总目](../README.md) · [定义与证明](../arguments/Russell.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 「甲大于乙」中关系的方向

### orderLoss

[《数学的原则》1903，§215](<https://people.umass.edu/klement/pom/pom.html#sec215>) · [正文第 23 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L23) · [Lean 第 162 行](../arguments/Russell.lean#L162)

> symmetrical with regard to a and b

调换 a、b，整体没有改变

把配对所得缩减到无序的整体，检查换序后整体保持而关系真值改变的情况。

~~~lean
∀ {X Y : Type} (u : X → X → Y) (R : X → X → Prop) (s t : X), u s t = u t s → R s t → ¬ R t s → ¬ ∃ Q : Y → Prop, ∀ x y, R x y ↔ Q (u x y)
~~~

**回译**　只要有一对调换后所成整体相同、关系真假却不同，就不存在一个整体的性质在所有对象对上都给出这个关系。

**范围**　若位置本就编码在整体里，第一项条件失败。这也说明罗素为何追问分出位置时已动用了什么。

## 《威弗利》的作者与限定摹状词

### scott

[〈论指称〉1905，乔治四世段，转录本第 8 页](<https://www2.lawrence.edu/fast/ryckmant/On%20Denoting.pdf#page=8>) · [正文第 41 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L41) · [Lean 第 10 行](../arguments/Russell.lean#L10)

> one and only one man wrote Waverley

恰有一人写了《威弗利》

两种辖域。先在所问的内容中展开描述，或先固定实际作者再提问。

~~~lean
openQuestion (fun s => theAuthor (wroteIn s) (fun a => true = a)) ∧ ¬ theAuthor (wroteIn true) (fun a => openQuestion (fun _ => true = a))
~~~

**回译**　把「《威弗利》的唯一作者」放在所问内容中，实际情形下斯科特是唯一作者，另一设想下他不是。若先固定实际的唯一作者，再问斯科特和这位作者是不是同一人，就得不到这一真一假的两个答案。

**范围**　模型把真用作实际情形的标签，也用作斯科特的姓名标签。openQuestion 指实际情形中肯定、另一设想中否定。它只为区分辖域而设，未解释「想知道」的各种用法，尤其未处理见过某人却叫不出名字的情形。

**编者另设的条件检验**　把各个备选情形的唯一作者都固定成实际作者。

~~~lean
openQuestion (fun _ => theAuthor (wroteIn true) (fun a => true = a)) ∧ ¬ theAuthor (wroteIn true) (fun a => openQuestion (fun _ => true = a))
~~~

[反例与反证](../arguments/Russell.lean#L381)　两种情形的判语随即相同，尚有疑问所需的两种不同答案就不可能并存。

### failedUse

[斯特劳森〈论指称〉，Mind 1950，第 330 页。对读罗素《我的哲学发展》第 243 页](<https://semantics.uchicago.edu/kennedy/classes/f09/semprag1/strawson50.pdf#page=12>) · [正文第 47 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L47) · [Lean 第 319 行](../arguments/Russell.lean#L319)

> simply didn't arise

根本还谈不上

这里记的是对罗素的异议。比较无王时整句的外否与先有指称再否定智慧。

~~~lean
∀ {A : Type} (K W : A → Prop), (∀ x, ¬ K x) → ¬ theAuthor K W ∧ ¬ theAuthor K (fun a => ¬ W a)
~~~

**回译**　无王时，恰有一王且他明智不成立，恰有一王且他不明智也不成立。

**范围**　以后一种正面条件试作成功使用时的判假根据。两个都不成立本身不强迫采纳任何一方的假值制度。

### recoveredUse

[罗素《我的哲学发展》第十八章，第 243 页](<https://archive.org/download/in.ernet.dli.2015.125760/2015.125760.My-Philosophical-Development.pdf#page=248>) · [正文第 47 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L47) · [Lean 第 327 行](../arguments/Russell.lean#L327)

> wise

明智的

本章把视野限制到有唯一国王的语境，让两套条件再比一次。

~~~lean
∀ {A : Type} (K W : A → Prop) (a : A), (∀ x, K x ↔ x = a) → (¬ theAuthor K W ↔ theAuthor K (fun x => ¬ W x))
~~~

**回译**　给定恰好一位符合描述者，整句的外否与这唯一的人不明智等价。

**范围**　王的范围、日期已固定，且取相同人选作成功指称。未把斯特劳森关于实际使用的全部条件缩减为逻辑唯一性。

## 恶性循环、命题函数的阶与计数

### orders

[怀特海、罗素《数学原理》卷一初版，导论第二章 39–40、56 页](<https://www.gutenberg.org/files/78050/78050-h/78050-h.htm>) · [正文第 53 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L53) · [Lean 第 24 行](../arguments/Russell.lean#L24)

> of the lowest order compatible

与所取自变量相容的最低阶

两位作者讨论恶性循环及谓词性的要求。项目摘出严格降阶的依赖链。

~~~lean
∀ {X : Type} (U : X → X → Prop) (r : X → Nat), (∀ p q, U p q → r q < r p) → ∀ x, ¬ Needs U x x
~~~

**回译**　每次定义依赖若严格降阶，经一步或更多有限步就不可能又依赖自身。

**范围**　只检查下降这一项充分条件。类型、表观变项的范围、阶与可化归公理尚须各自解释。

### generals

[怀特海、罗素《数学原理》卷一，1910，导论第二章第六节，第 59 页及注 20](<https://www.gutenberg.org/files/78050/78050-h/78050-h.htm#Page_59>) · [正文第 59 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L59) · [Lean 第 172 行](../arguments/Russell.lean#L172)

> given by actual enumeration

能逐个写出这些谓词

作者用拿破仑示范怎样在一个特例里找到同外延的谓词。注中说明析取内无须再量化遍历谓词。

~~~lean
∀ {A Q : Type} (V : Q → A → Prop), (∃ q, ∀ a, ¬ V q a) → (∀ a, ∃ q, ∀ x, V q x ↔ x = a) → (∀ p q, ∃ r, ∀ x, V r x ↔ V p x ∨ V q x) → ∀ xs : List A, ∃ f, ∀ a, V f a ↔ a ∈ xs
~~~

**回译**　能表示空项、每个单项且能作二项析取，便能对任何有限列出的名单造出一个恰好圈中名单上那些人的谓词。

**范围**　把个别化推广到任意人，为空名单补充恒假谓词。出生时刻能否真把人一一分开，未在证明中假定为史实。

### coextension

[《数学原理》卷一，导论第三章，第 78 页](<https://www.gutenberg.org/files/78050/78050-h/78050-h.htm#Page_78>) · [正文第 63 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L63) · [Lean 第 190 行](../arguments/Russell.lean#L190)

> the derived function is always extensional

所构成的函数总是外延的

作者把应用条件改作寻找一个同外延且满足原条件的谓词性代表。此步不靠普遍可化归。

~~~lean
∀ {F A : Type} (v : F → A → Prop) (L C : F → Prop) (p q : F), (∀ a, v p a ↔ v q a) → (derived v L C p ↔ derived v L C q)
~~~

**回译**　两个表达式在所有对象上相合，寻找满足条件的低阶同外延代表就给出同一答案，原条件本身可以检查写法。

**范围**　只把表达式、适用对象和代表资格分型。限制到同一自变量类型，未恢复原书的整套阶次。

### wording

[《数学原理》卷一，导论第三章，第 78 页](<https://www.gutenberg.org/files/78050/78050-h/78050-h.htm#Page_78>) · [正文第 63 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L63) · [Lean 第 215 行](../arguments/Russell.lean#L215)

> true when the original function is false

衍生问法可真而直接问为假

作者保留非外延语境的差别。测试用两个外延相同、写法不同的标签。

~~~lean
∃ v : Bool → Unit → Prop, ∃ C : Bool → Prop, (∀ a, v true a ↔ v false a) ∧ derived v (fun _ => True) C false ∧ ¬ C false
~~~

**回译**　有两种写法，对唯一对象是否适用，两者判断相同。两种写法都可充当代表。第二种有同外延的代表能通过检查，自己却通不过。

**范围**　布尔值标记写法。证明取两式都适用于唯一对象，且只让第一种写法通过。式中只要求两式同外延，即使两式都不适用，仍可作出同样的区分。

### regain

[《数学原理》卷一，导论第三章，第 78–79 页](<https://www.gutenberg.org/files/78050/78050-h/78050-h.htm#Page_78>) · [正文第 65 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L65) · [Lean 第 199 行](../arguments/Russell.lean#L199)

> provided this function is extensional

在原函数具有外延性的条件下

正向重建作者所用的公理。逆向由本章追加，查要求对所有外延条件恢复原意的代价。

~~~lean
∀ {F A : Type} (v : F → A → Prop) (L : F → Prop), (∀ f, ∃ p, L p ∧ ∀ x, v p x ↔ v f x) ↔ (∀ C : F → Prop, (∀ p q, (∀ x, v p x ↔ v q x) → (C p ↔ C q)) → ∀ f, derived v L C f ↔ C f)
~~~

**回译**　每式有低阶同外延代表，恰好当每一个只看外延的条件改经代表判定都能恢复原值。反向把条件取成恒真即够。

**范围**　本模型的 C 在全体 F 上有意义。不能把结论拿到原条件只在低阶有意义、直接应用会越型之处。

## 三个声音的历时与瞬间的次序

### pastAll

[〈论时间的经验〉第 227 页第 9 条，另见第 223 页及第 233 页 b–d](<https://archive.org/download/jstor-27900529/27900529.pdf#page=17>) · [正文第 163 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L163) · [Lean 第 349 行](../arguments/Russell.lean#L349)

> earlier than the whole of the present

早于现在的整个范围

若现在之内有先后，早于其中一部分的仍可在现在。另须问哪些过去的事实际被记起。

~~~lean
let now := fun x : Nat => x = 2 ∨ x = 3; let past := fun x => ∀ y, now y → x < y; let recalled := fun x : Nat => x = 0; (∀ x, recalled x → past x) ∧ (∃ x, past x ∧ ¬recalled x) ∧ ∃ x y, now x ∧ now y ∧ x < y ∧ ¬past x
~~~

**回译**　把二、三划入现在，只有零被记起。记起的都过去，一也过去却没被记起。二早于三，仍在现在。

**范围**　用四个有先后的样本检验蕴含方向。编号沿用自然数，未从数值序列解释意识怎样识别过去。

### wholeReturn

[〈论时间的经验〉第 229–230 页，整个状态重现](<https://archive.org/download/jstor-27900529/27900529.pdf#page=20>) · [正文第 167 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L167) · [Lean 第 360 行](../arguments/Russell.lean#L360)

> the whole momentary state

一瞬间的整个状态

设不同时刻的成员可以逐一重现，检查用成员类表示先后所需的条件。

~~~lean
∀ (T E : Type) (atTime : T → E → Prop) (earlier : T → T → Prop), (∃ R : (E → Prop) → (E → Prop) → Prop, (∀ I, ¬R I I) ∧ ∀ s t, earlier s t → R (atTime s) (atTime t)) ↔ ∀ s t, earlier s t → ∃ x, ¬(atTime s x ↔ atTime t x)
~~~

**回译**　可以只据两次的成员类给出一条无自环而保留每次在先的关系，当且仅当凡有先后的两次至少有一个成员不同。

**范围**　只要求保留箭头与无自环，尚未要求保序且反映次序。次数 T 是用来检查表述是否丢信息的外部参数。

## 当奥瑟罗相信一件没发生的事

### directed

[《哲学问题》1912，第十二章，奥瑟罗](<https://www.gutenberg.org/cache/epub/5827/pg5827.txt>) · [正文第 259 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L259) · [Lean 第 35 行](../arguments/Russell.lean#L35)

> in a different order

按不同次序

信念判断中关系的两个位置不能由所涉人员的无序名单代替。

~~~lean
∀ {A : Type} (R : A → A → Prop) (x y : A), R x y → ¬ R y x → ¬ ∃ V : (A → Prop) → Prop, ∀ i j, V (fun z => z = i ∨ z = j) ↔ R i j
~~~

**回译**　只要有一对人正向关系成立、倒过来不成立，便不能只凭这两人的无序集合在所有场合判关系是否成立。

**范围**　为隔离方向问题，项目另设单向成立的关系，未断言剧中哪一人实际爱哪一人。也未给全套判断理论担保。

### fed

[《哲学问题》第六章，喂鸡的例子](<https://www.gutenberg.org/cache/epub/5827/pg5827.txt>) · [正文第 261 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L261) · [Lean 第 46 行](../arguments/Russell.lean#L46)

> fed the chicken every day

每天喂鸡

区分已经观察的规则性、期待和归纳原则。

~~~lean
∀ k : Nat, ∃ P Q : Nat → Prop, (∀ i, i < k → P i ∧ Q i) ∧ (∀ i, P i) ∧ ¬ Q k
~~~

**回译**　任给一段有限时间，有两份历程在此期间天天都喂。一份一直喂，另一份到下一日不喂。

**范围**　这只否定从该有限记录演绎出下一次。没有比较两种延续的概率，没说作者一概反对归纳。

## 各处的所见与公共空间

### unobserved

[《我们关于外间世界的知识》第三讲，1914，所据 1922 年重印](<https://www.gutenberg.org/cache/epub/37090/pg37090.txt>) · [正文第 267 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L267) · [Lean 第 56 行](../arguments/Russell.lean#L56)

> unperceived perspectives

未被感知的透视

考察用实际看见的各面补成一物时，未见处受什么约束。

~~~lean
∀ {X : Type} (O : X → Prop) (v : X → Bool), (∀ w, fits O v w → ∀ i, v i = w i) ↔ ∀ i, O i
~~~

**回译**　允许所有二值分配时，只凭已观察各处的值就能唯一确定整份分配，恰在处处都已观察时。

**范围**　故意拿掉相似性、连续性和因果条件。未见处能翻转是这套宽松模型的结果，未证明作者拟定的约束无效。

### twoTimes

[〈论原因概念〉，收入《神秘主义与逻辑》第九篇，引力方程段](<https://www.gutenberg.org/cache/epub/25447/pg25447.txt>) · [正文第 269 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L269) · [Lean 第 75 行](../arguments/Russell.lean#L75)

> earlier or later instant

较早或较晚的时刻

从两个时刻的位置向两面推算。下式取等时距、二阶差分恒定的离散示例。

~~~lean
∀ a u v w : Int, (law a u v w ↔ w = 2*v-u+a) ∧ (law a u v w ↔ u = 2*v-w+a) ∧ ∃ p q, law a p v q ∧ q ≠ w
~~~

**回译**　在所取规律中，知道相邻两次位置，可以向前或向后算出第三次。只给中间一次，即便固定加速度项，仍能找到不同于指定末项的解。

**范围**　只演示给定公式中的信息量。没有为所有微分方程断言解的存在、唯一或时间可逆。

**编者另设的条件检验**　先前的位置没有给定，仍要求一个中间位置和一项加速度唯一钉住所指定的末位置。

~~~lean
∀ a u v w : Int, (law a u v w ↔ w = 2*v-u+a) ∧ (law a u v w ↔ u = 2*v-w+a) ∧ ∀ p q, law a p v q → q = w
~~~

[反例与反证](../arguments/Russell.lean#L387)　加速度取零，中间在零，开头在负一、末尾在一就服从规律。末位置无须等于零。

## 一份把个别事实全记下来的清单

### inventory

[《逻辑原子主义哲学》1918 年讲演，第一讲，选本第 9 页](<https://web.stanford.edu/~paulsko/papers/Russell_LA_Select.pdf#page=4>) · [正文第 273 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L273) · [Lean 第 82 行](../arguments/Russell.lean#L82)

> all the particular facts there are

所有的个别事实

罗素要求把清单已列尽这件事也交代出来。

~~~lean
∀ {X : Type} (L : X → Prop), (∀ P : X → Prop, (∀ i, L i → P i) → ∀ i, P i) ↔ ∀ i, L i
~~~

**回译**　可以把每个在清单中逐项成立的条件都推广到全域，恰当清单没有遗漏。

**范围**　把是否已列入也作为可查条件。这里只给出全称概括的要求，未证明一般事实是独立存在的一类实体。

## 听到「纽约」便想起一张画

### history

[《心的分析》1921，第四讲开头，记忆性现象](<https://www.gutenberg.org/cache/epub/2529/pg2529.txt>) · [正文第 285 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L285) · [Lean 第 87 行](../arguments/Russell.lean#L87)

> past occurrences in the history

经历中过去发生的事

研究只写当前刺激的规律在哪些情形会有遗漏。

~~~lean
∀ {A B C : Type} (r : A → B → C) (_a : A), (∃ g : B → C, ∀ h s, r h s = g s) ↔ ∀ h k s, r h s = r k s
~~~

**回译**　给定一个可用的经历，反应函数可去掉经历项，恰在同一刺激下换经历从不改变反应时。

**范围**　只检验已有描述中的确定函数。若给当前脑状态加资料，或改问条件概率，需重做检验。没有断言过去越过物理中介直接作用。

## 物理学从知觉回到知觉的推论

### frown

[《物的分析》第二十四章，1927 年第 255 页，近看与远看](<https://archive.org/download/in.ernet.dli.2015.221533/2015.221533.The-Analysis.pdf#page=264>) · [正文第 307 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L307) · [Lean 第 342 行](../arguments/Russell.lean#L342)

> his appearance is not changed if he frowns

若他皱眉，远看起来仍旧一样

两种近处看得出差别的表情，从远处可能显得一样。这里追踪两种表情同远处外观的对应方向。

~~~lean
∃ S : Bool → Bool → Prop, (∀ a b c, S a b → S a c → b = c) ∧ S true false ∧ S false false ∧ (true : Bool) ≠ false
~~~

**回译**　有一种对应，每个左项至多有一个右项，但两个不同的左项都配到同一右项。

**范围**　右项的两个标签中只用到一个，未另设满射。距离和分辨率是原例的物理条件，未定量建模。

### stimulus

[《物的分析》第二十四章，1927 年第 255 页，依上下文校读](<https://archive.org/download/in.ernet.dli.2015.221533/2015.221533.The-Analysis.pdf#page=264>) · [正文第 307 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L307) · [Lean 第 336 行](../arguments/Russell.lean#L336)

> differing percepts have differing stimuli

不同的知觉有不同的刺激

印本前提写 xSx′、ySy′，随后却分别比较 y 与 y′、x 与 x′。本条按须由知觉之异回推刺激之异的语句配对，另证照印本原样连不成立。

~~~lean
∀ {D : Type} (S : D → D → Prop), (∀ a b c, S a b → S a c → b = c) → ∀ x x' y y', S x y → S x' y' → y ≠ y' → x ≠ x'
~~~

**回译**　若每一个左项至多对应一个右项，x 配到 y，x′ 配到 y′，而右边两项相异，那么左边两项也相异。

**范围**　为使两种写法都可成式，暂将两端放入同一类型。互换字母是本次校读，原书没采用这套变量配对。

**编者另设的条件检验**　照 1927 年印本第 255 页连接字母，保留下文两对不等式。

~~~lean
∀ {D : Type} (S : D → D → Prop), (∀ a b c, S a b → S a c → b = c) → ∀ x x' y y', S x x' → S y y' → y ≠ y' → x ≠ x'
~~~

[反例与反证](../arguments/Russell.lean#L394)　S 把两种状态都送到假。取 x、x′ 同为假，y 为真，y′ 为假。印出的两条关系成立，y 与 y′ 相异，x 和 x′ 却相同。

### microscope

[《物的分析》1927，第三十八章，400 页](<https://www.gutenberg.org/cache/epub/77427/pg77427-images.html>) · [正文第 309 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L309) · [Lean 第 136 行](../arguments/Russell.lean#L136)

> dissimilar under the microscope

在显微镜下显得有别

从效果的差别推到刺激的差别。项目另问精细记录在何种条件下足以承载粗看的分别。

~~~lean
∀ {D E F : Type} (p : D → E) (q : D → F), (∀ a b, q a = q b → p a = p b) ↔ ∀ C : E → Prop, ∃ K : F → Prop, ∀ a, C (p a) ↔ K (q a)
~~~

**回译**　精细记录相同总能保证粗看相同，恰好每个对粗看分类的条件都能在精细记录中找出等效条件。

**范围**　书中举有时能多看出差别的例子。覆盖全部粗看差别是项目拿来检验的前提，没有保证每台仪器都满足，也未从结构反推感觉质。

## 看见一块颜色，到说出一句真话

### shades

[《意义与真理的探究》1940，所链选页据 Spokesman 版第 126 页](<https://www.normalesup.org/~sage/Reflexions/Sciences/BRinquiryMeanTruth.pdf#page=4>) · [正文第 329 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L329) · [Lean 第 231 行](../arguments/Russell.lean#L231)

> identity is transitive

同一性具有传递性

罗素把三块颜色排列成相邻两两不能分辨、首尾可分辨的情形。本章查能否给各块贴上固定的色号。

~~~lean
∀ {A C : Type} (S : A → A → Prop) (x y z : A), S x y → S y z → ¬ S x z → ¬ ∃ f : A → C, ∀ a b, S a b ↔ f a = f b
~~~

**回译**　若第一块颜色和第二块不能分辨、第二块和第三块不能分辨，第一块和第三块却能分辨，就没有任何一套色号能做到两块颜色号码相同当且仅当它们不能分辨。

**范围**　要用实验核实这三次判断能否同时成立，还须规定观察者和观察条件。由非传递性到排除任意等号编码是推广。

### empiricism

[《意义与真理的探究》，所链选页第 207 页](<https://www.normalesup.org/~sage/Reflexions/Sciences/BRinquiryMeanTruth.pdf#page=7>) · [正文第 333 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L333) · [Lean 第 237 行](../arguments/Russell.lean#L237)

> itself cannot be known

这条原则自身不能成为知识

罗素针对一类知识论的自我应用。本章把他所需的经验根据缺口明列为前提。

~~~lean
∀ {P : Type} (T K E : P → Prop) (e : P), (T e → ∀ p, K p → E p) → ¬ E e → (K e → T e) → ¬ K e
~~~

**回译**　若原则真则所知皆具相应经验根据，原则本身欠缺它，又若知道这个原则就要求它真，那么不能知道它。

**范围**　关键争点在第二个前提，尤其什么叫依赖经验。不能仅由一般命题这一语法特征推出缺乏经验根据。

### stillTrue

[《意义与真理的探究》，所链选页第 207 页](<https://www.normalesup.org/~sage/Reflexions/Sciences/BRinquiryMeanTruth.pdf#page=7>) · [正文第 333 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L333) · [Lean 第 242 行](../arguments/Russell.lean#L242)

> may be true

它仍可能是真的

给上一则结论找一个真原则、非空知识的解释。

~~~lean
∃ T K E : Bool → Prop, T true ∧ K false ∧ ¬ E true ∧ (∀ p, K p → T p) ∧ (T true ↔ ∀ p, K p → E p)
~~~

**回译**　两句话都真，第二句已知也有根据。第一句没有这样的根据，且它真当且仅当凡所知都有根据。

**范围**　用两个命题标签检查相容性，只约束真值和知识分布。没有给自指语言提供一般真理定义。

### moor

[《我的哲学发展》第十五章，第 186 页](<https://archive.org/download/in.ernet.dli.2015.125760/2015.125760.My-Philosophical-Development.pdf#page=191>) · [正文第 335 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L335) · [Lean 第 223 行](../arguments/Russell.lean#L223)

> on the moor

在荒野上

以遇见一个男人为例。罗素说明知道遇见人同辨明是谁之间的距离。

~~~lean
∀ {A : Type} (a b : A), a ≠ b → ∃ met : Bool → A → Prop, (∀ w, ∃ x, met w x ∧ ∀ y, met w y → y = x) ∧ ¬ ∃ x, ∀ w, met w x
~~~

**回译**　只要有两个不同候选人，就能给出两种情况，各自都恰好遇见一人，却没有哪一人两种情况都遇见。

**范围**　把候选都限为男人并把每种情况加强为唯一，仍无共同人选。备选解释只重建信息差，没有给出知道的心理分析。

## 从听见演说到推知原因

### analogy

[《人类的知识》1948，第六部第八章，英文节录 PDF 第 3 页，页中标出原书第 428 页起处](<https://www.homeworksmontana.com/wp-content/uploads/edd/2021/11/russellargumentfromanalogyforotherminds.pdf#page=3>) · [正文第 339 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L339) · [Lean 第 97 行](../arguments/Russell.lean#L97)

> plurality of causes

多种原因

从行为推回他心。先看严格推理，再看作者提出的概率公设。

~~~lean
∀ {D : Type} (O B : D → Prop), (∀ A : D → Prop, (∀ i, O i → (A i ↔ B i)) → ∀ i, B i → A i) ↔ ∀ i, B i → O i
~~~

**回译**　即使已查范围内原因候选与迹象同现同缺，要对任意这种候选都能从迹象必然推回，必须且只须凡有迹象都已查过。

**范围**　已查范围内给了强于单向的条件，同时允许域外任意补全。只查必然性，未把作者的或然公设译成全称定律。

### drift

[《我的哲学发展》第十六章，第 202 页](<https://archive.org/download/in.ernet.dli.2015.125760/2015.125760.My-Philosophical-Development.pdf#page=207>) · [正文第 343 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L343) · [Lean 第 250 行](../arguments/Russell.lean#L250)

> quasi-permanence

准持存

罗素由邻近时地的相似事件说到事物的延续。下例追踪许多次局部微小变化累积起来的差值。

~~~lean
∀ n : Nat, 1 < n → ∃ v : Nat → Nat, (∀ t, v t ≤ v (t+1) ∧ v (t+1) ≤ v t + 1) ∧ v 0 + 1 < v n
~~~

**回译**　不论给出哪一个大于一的时刻，都有每步非降且最多增一的序列，到那里已超出初值的一单位范围。

**范围**　把地点固定，往往相近加强为步步相近。不能把远端相似或实物持久等同于这个局部条件。

### gaps

[《我的哲学发展》第十六章，第 203 页](<https://archive.org/download/in.ernet.dli.2015.125760/2015.125760.My-Philosophical-Development.pdf#page=208>) · [正文第 345 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L345) · [Lean 第 256 行](../arguments/Russell.lean#L256)

> not contiguous

彼此不邻接

公设要求非邻接的因果联系有中介。此处故意撤掉非邻接的限制，在自然数时刻上检验。

~~~lean
∀ R : Nat → Nat → Prop, (∀ s t, R s t → ∃ u, s < u ∧ u < t ∧ R s u) → ∀ s t, ¬ R s t
~~~

**回译**　若每段联系都须能取严格居中的时刻且首段还是联系，就连一段联系也留不下。右端时刻不能无限下降。

**范围**　反例针对强化读法。自然数的离散性由本章加入，罗素另有如何由因果排列时空的保留。

### broadcast

[《我的哲学发展》第十六章，第 203 页](<https://archive.org/download/in.ernet.dli.2015.125760/2015.125760.My-Philosophical-Development.pdf#page=208>) · [正文第 347 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L347) · [Lean 第 266 行](../arguments/Russell.lean#L266)

> structural postulate

结构公设

对照两个听众所得的结构，另查能否据此认定他们有共同的直接来源。

~~~lean
∃ s : Bool → Bool, ∃ form : Bool → Nat, (∀ i j, form (s i) = form (s j)) ∧ ¬ ∃ o, ∀ i, s i = o
~~~

**回译**　两个听者的直接来源可在所取的结构记号上完全一样，却是两个来源。

**范围**　舍去了中心分布、因果线路和背景概率。仅检验重复结构能否单独给出同一来源，也未排除更早的共同成因。

### joint

[《我的哲学发展》第十六章，第 204 页](<https://archive.org/download/in.ernet.dli.2015.125760/2015.125760.My-Philosophical-Development.pdf#page=209>) · [正文第 349 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L349) · [Lean 第 274 行](../arguments/Russell.lean#L274)

> probability of all three

三项的概率

罗素说起两个事实与一个原则相互支持。这一则查按同一背景、同一分母读成合取时的限制。

~~~lean
∀ a b c : Nat, a ≤ a + b ∧ a + b ≤ a + b + c
~~~

**回译**　三项都成立的次数不多于第一项成立的次数，后者不多于总数。b 包括第一项成立却未三项齐全的所有情况。

**范围**　比较共同正分母下的频数。前后证据不同，或比较的是得到支持前后的可信程度，就不能照此解读。

### givenTwo

[《我的哲学发展》第十六章，第 204 页](<https://archive.org/download/in.ernet.dli.2015.125760/2015.125760.My-Philosophical-Development.pdf#page=209>) · [正文第 351 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L351) · [Lean 第 310 行](../arguments/Russell.lean#L310)

> mutual coherence

相互协调

本章提出一种条件概率读法，把另两项合在一起当作新证据。

~~~lean
∀ a b c d : Nat, (a+b)*(a+c) < a*(a+b+c+d) ↔ b*c < a*d
~~~

**回译**　按第一项与新证据同有、仅前者、仅后者、同无依次计数。得到证据后第一项的频率严格升高，交叉相乘恰等于异侧两格之积小于对角两格之积。

**范围**　要说频率需总数和证据例数均为正。原文未列这张表。要轮流提高三项的可信度还得逐项过条件。

## 善的意义和好生活的条件

### regress

[《我为什么不是基督徒》1927，第一因论证](<https://dhspriory.org/kenny/PhilTexts/Russell/Why%20I%20am%20not%20a%20Christian.htm>) · [正文第 361 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L361) · [Lean 第 150 行](../arguments/Russell.lean#L150)

> If everything must have a cause

如果一切必有原因

罗素追问将全称前提用于上帝本身会怎样。项目另查一路回溯是否必然终止。

~~~lean
∃ R : Nat → Nat → Prop, (∀ x y z, R x y → R y z → R x z) ∧ (∀ x, ¬ R x x) ∧ (∀ x, ∃ y, R y x) ∧ ¬ ∃ x, ∀ y, ¬ R y x
~~~

**回译**　有传递且无自环的先行关系，每一项都另有先行者，找不到一个完全没有先行者的起点。

**范围**　用反向自然数序测试无条件回溯。只处理演讲所举推法，不裁决凡开始存在者有因等其他论证或现实因果链的长度。

## 制度对欲望与冲动的培养

### floorPay

[《到自由之路》1918，第四章末，劳动和报酬](<https://www.gutenberg.org/cache/epub/690/pg690.txt>) · [正文第 367 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L367) · [Lean 第 108 行](../arguments/Russell.lean#L108)

> whether they work or not

不论是否工作

罗素所提方案同时有基本所得和愿意从事共同体认可工作者的增给。

~~~lean
∀ n k : Nat, 0 < k → ∃ pay : Bool → Nat, (∀ b, n ≤ pay b) ∧ pay true = pay false + k ∧ pay false < pay true
~~~

**回译**　给定基数与正的增给额，可以安排两种领取额，二者都达下限，具增给资格的那份多给这笔金额。

**范围**　增给资格只作支付分类，愿意工作却因非本人过错暂时无工可做者也算在内。未定义有用劳动、必需品门槛，也未说明总产出能负担选定数额。

### competition

[《自由思想与官方宣传》1922，康韦纪念讲演，开头的自由标准](<https://www.gutenberg.org/cache/epub/44932/pg44932.txt>) · [正文第 371 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L371) · [Lean 第 120 行](../arguments/Russell.lean#L120)

> free competition among beliefs

不同信念之间的自由竞争

把法律、发言机会与谋生条件分开检查。

~~~lean
∀ {X : Type} (A L E : X → Prop), (∀ x, L x) → (freeOn A L E ↔ (∀ x, A x) ∧ (∀ x, E x))
~~~

**回译**　若各意见所受法律待遇均合要求，在三项并取的判准下，还要每一方都能陈述理由并免于经济上的区别待遇。

**范围**　三项并取写在定义里，推论只消去已满足的一项。如何衡量宣传造成的证据歪曲、实际社会离此多远，仍需事实。

## 画家的成就与权力的限度

### painters

[《权力论》1938，第三章，所链印本第 35 页](<https://archive.org/download/poweranewsociala022256mbp/poweranewsociala022256mbp.pdf#page=35>) · [正文第 379 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L379) · [Lean 第 280 行](../arguments/Russell.lean#L280)

> paint good pictures

画出好画

两位画家各实现一个不同的愿望。本章考察一种只看愿望实现范围的比较。

~~~lean
∀ {G : Type} (a b : G → Prop), (¬ atLeast a b ∧ ¬ atLeast b a) ↔ (∃ g, b g ∧ ¬ a g) ∧ (∃ g, a g ∧ ¬ b g)
~~~

**回译**　在共同愿望清单上，双方都不能涵盖另一方的成就，恰当双方各有一项对方未实现的愿望。

**范围**　采用包含作弱比较，依赖经典逻辑从非全称取出见证。扫描页同段有 no more，见正文保留读法。

### scale

[《权力论》第三章，第 35 页](<https://archive.org/download/poweranewsociala022256mbp/poweranewsociala022256mbp.pdf#page=35>) · [正文第 379 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L379) · [Lean 第 293 行](../arguments/Russell.lean#L293)

> become rich

致富

另作赋权检验缺了哪条标准。把作品和财产这两项目的分别看得更重。

~~~lean
∀ p q : Nat, p < q → ∃ V : Bool → Bool → Nat, V true false < V true true ∧ V false true < V false false ∧ (∀ w, V w true + V w false = p + q)
~~~

**回译**　给定一低一高两档，总权重相同的两种分法可使两项目的各在一种分法中占先。

**范围**　本章自设分数揭示排序对权重的依赖。书里没有给画作和钱规定换算率。

### interference

[《权力论》第十八章，印本第 290 页（PDF 第 292 页）](<https://archive.org/download/poweranewsociala022256mbp/poweranewsociala022256mbp.pdf#page=292>) · [正文第 381 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L381) · [Lean 第 303 行](../arguments/Russell.lean#L303)

> technical reason

技术上的理由

罗素询问哪些事情需要共同决定，什么理由才足以容许干预。

~~~lean
∀ {D : Type} (T O L : D → Prop), (∀ x, ¬ T x → L x → O x) → ∀ x, ¬ T x → ¬ O x → ¬ L x
~~~

**回译**　若无技术需要时每次可正当限制自由都须有重要公共秩序理由，那么两项理由俱缺时没有这种许可。

**范围**　L 是可正当采取限制，O 是够强的公共秩序理由。没有断言事实中不会受到限制，也无任一理由足以允许干预的逆命题。

## 怕影子的孩子与怕战争的人

### threat

[《罗素—爱因斯坦宣言》1955 年 7 月 9 日，风险段与末尾决议](<https://pugwash.org/1955/07/09/statement-manifesto/>) · [正文第 391 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L391) · [Lean 第 127 行](../arguments/Russell.lean#L127)

> these results are possible

这些后果有可能发生

联署声明。把对战争中会使用武器的判断和对最坏后果的风险判断分开。

~~~lean
∃ W U E : Nat → Prop, (∀ i, W i → U i) ∧ (∃ i, W i ∧ U i ∧ E i) ∧ ¬ (∀ i, W i → E i) ∧ ∃ i, ¬ W i ∧ ¬ E i
~~~

**回译**　可以这样安排场景。凡发生世界大战就动用核武器。其中有一场世界大战动用了核武器且出现最坏后果，另有世界大战没有出现最坏后果。还有场景既没有世界大战，也没有出现最坏后果。

**范围**　反例检验由可能到必然的越步，未给真实风险赋值。无最坏后果的情形只是逻辑安排，宣言并不保证这种情形必定可行。
