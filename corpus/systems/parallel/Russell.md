# 罗素　逐项对读与反例

[回到本章](../Russell.md) · [总目](../README.md) · [定义与证明](../arguments/Russell.lean)

原文一栏只摘便于找到段落的几个字。中文释意随上下文而定。公式明列本次读法所加的条件。回译须连同这些条件阅读。下列改写是编辑为检验范围特意设计的，不能归给原作者。

## 「甲大于乙」中关系的方向

### orderLoss

[《数学的原则》1903，§215](<https://people.umass.edu/klement/pom/pom.html#sec215>) · [正文第 27 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L27) · [Lean 第 407 行](../arguments/Russell.lean#L407)

> symmetrical with regard to a and b

调换 a、b，整体没有改变

§215 设甲乙所成的整体有「大小的差异」这一性质。比较甲大于乙与乙大于甲，整体所含的项相同。

~~~lean
∀ {X Y : Type} (u : X → X → Y) (R : X → X → Prop) (s t : X), u s t = u t s → R s t → ¬ R t s → ¬ ∃ Q : Y → Prop, ∀ x y, R x y ↔ Q (u x y)
~~~

**回译**　若两项换位后仍组成原来的整体，且甲大于乙、乙不大于甲，就找不到一种整体的性质，在每一对项上都恰好表示前者大于后者。

**范围**　这里用一对方向已定的项检验分析。要把甲乙和乙甲分列为两个整体，按罗素的说法，须回到部分及其关系。

## 〈论指称〉中的三道难题

### scott

[〈论指称〉1905，Mind 第 485、488–489 页。转录本第 8 页](<https://www2.lawrence.edu/fast/ryckmant/On%20Denoting.pdf#page=8>) · [正文第 51 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L51) · [Lean 第 28 行](../arguments/Russell.lean#L28)

> one and only one man wrote Waverley and Scott was that man

恰有一人写了《威弗利》，斯科特就是那个人

罗素把「斯科特是《威弗利》的作者」展开。描述次要出现时，存在与唯一都在国王所问的内容里。主要出现时，先提出唯一作者，再说国王所问的事。

~~~lean
∀ {D : Type} (wrote : D → Prop) (s : D), (holdsTopic wrote (authorship s) ↔ theOne wrote fun (x : D) => s = x) ∧ (holdsTopic wrote (authorship s) ↔ ∀ (y : D), wrote y ↔ y = s) ∧ authorship s ≠ Topic.same s s ∧ ∀ (asks : Topic D → Prop) (a : D), (∀ (y : D), wrote y ↔ y = a) → ((theOne wrote fun (x : D) => asks (Topic.same s x)) ↔ asks (Topic.same s a))
~~~

**回译**　展开式说有人写了此书，凡写了此书的人都是他，斯科特也是他。这恰好说斯科特是唯一作者。整个展开式有别于「斯科特就是斯科特」。若把描述放在所问内容以外，先认定唯一作者为甲，国王所问的就归到斯科特是否是甲。

**范围**　Topic 将所问内容中的量词和同一式分别记下。末一步按第 489 页所准许的主要出现作替换，未处理国王能否认出眼前的人。

**编者另设的条件检验**　先指定甲是唯一作者。把国王所问的「斯科特是不是甲」换成「斯科特是否独自写了这本书」。

~~~lean
∀ {D : Type} (wrote : D → Prop) (s : D), (holdsTopic wrote (authorship s) ↔ theOne wrote fun (x : D) => s = x) ∧ (holdsTopic wrote (authorship s) ↔ ∀ (y : D), wrote y ↔ y = s) ∧ authorship s ≠ Topic.same s s ∧ ∀ (asks : Topic D → Prop) (a : D), (∀ (y : D), wrote y ↔ y = a) → ((theOne wrote fun (x : D) => asks (Topic.same s x)) ↔ asks (authorship s))
~~~

[反例与反证](../arguments/Russell.lean#L950)　依原刊第 485、489 页，设斯科特确为唯一作者，国王想知道斯科特是否独自写了此书。此时替换会把他要查明的事说成斯科特是否就是斯科特。

### failedUse

[斯特劳森〈论指称〉，Mind 1950，第 330 页。对读罗素《我的哲学发展》第 243 页](<https://semantics.uchicago.edu/kennedy/classes/f09/semprag1/strawson50.pdf#page=12>) · [正文第 59 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L59) · [Lean 第 764 行](../arguments/Russell.lean#L764)

> simply didn't arise, because there was no such person as the king of France

根本还谈不上，因为没有法国国王这样的人

斯特劳森说，听者指出「法国没有国王」，是在说明何以还谈不上判定所说的话是真是假。这里把实际指到某位法国国王列为就他评说明智与否的条件。

~~~lean
∀ {D : Type} (king wise refers : D → Prop), (∀ (x : D), refers x → king x) → (∀ (x : D), ¬king x) → (¬∃ (x : D), refers x) ∧ ¬ofReferent refers wise ∧ (¬ofReferent refers fun (x : D) => ¬wise x) ∧ ¬theOne king wise ∧ ¬theOne king fun (x : D) => ¬wise x
~~~

**回译**　当时无王，就没有成功指到的国王，谈不上指到他并肯定或否定他的明智。按罗素的分析，恰有一王且他明智不成立，恰有一王且他不明智也不成立。

**范围**　ofReferent 要求这次使用确实指到某人，才能就他评说。另两式把「恰有一王」放在整句所断言的内容中。

### recoveredUse

[罗素《我的哲学发展》第十八章，第 243 页](<https://archive.org/download/in.ernet.dli.2015.125760/2015.125760.My-Philosophical-Development.pdf#page=248>) · [正文第 59 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L59) · [Lean 第 781 行](../arguments/Russell.lean#L781)

> every significant sentence is either true or false

每个有意义的句子或真或假

罗素愿把有意义而不真的句子判作假。用〈论指称〉的分析展开整句的否定，再与斯特劳森所说的这一次使用相比较。

~~~lean
∀ {D : Type} (king wise refers : D → Prop), (¬theOne king wise ↔ (¬∃ (a : D), ∀ (y : D), king y ↔ y = a) ∨ theOne king fun (x : D) => ¬wise x) ∧ ∀ (a : D), (∀ (y : D), king y ↔ y = a) → (∀ (y : D), refers y ↔ y = a) → (theOne king wise ↔ ofReferent refers wise) ∧ (¬theOne king wise ↔ ofReferent refers fun (x : D) => ¬wise x)
~~~

**回译**　「恰有一王且他明智」不真，当且仅当没有恰好一王，或恰有一王而他不明智。若当时恰有一王，这次又恰好指到他，原句和对整句的否定就分别等价于说这位国王明智、不明智。

**范围**　后半式限定当时唯一符合描述者恰是这次说话所指的人。两篇合读，比较的是这些条件下的真假。

## 恶性循环、命题函数的阶与计数

### orders

[怀特海、罗素《数学原理》卷一初版，导论第二章第 39–40、55–56 页](<https://www.gutenberg.org/files/78050/78050-h/78050-h.htm#Page_56>) · [正文第 65 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L65) · [Lean 第 61 行](../arguments/Russell.lean#L61)

> of the lowest order compatible with its having that argument

在能取这个自变量的条件下，阶数最低

第 56 页把函数的阶定在自变量和表观变项的最高阶之上一级。谓词性取决于函数单就自变量所能取的最低阶。

~~~lean
∀ (first : Nat) (others apparent : List Nat), let args := first :: others; (∀ (n : Nat), n ∈ args ++ apparent → n < fnOrder args apparent) ∧ (fnOrder args apparent = highest args + 1 ↔ ∀ (n : Nat), n ∈ apparent → n ≤ highest args) ∧ (fnOrder args apparent = highest args + 1 ↔ ∃ (n : Nat), n ∈ args ∧ fnOrder args apparent = n + 1) ∧ fnOrder args apparent = fnOrder (args ++ apparent) []
~~~

**回译**　各变项的阶都低于函数的阶。函数取得单凭自变量就要求的最低阶，当且仅当没有表观变项高过最高阶的自变量。这也等价于有一个自变量的阶恰比函数低一级。把所有表观变项改列为自变量，函数本身的阶不变。

**范围**　至少有一个自变量。个体记作零阶，列表中每一项记一个变项的阶。同阶自变量可以有多个。

### generals

[怀特海、罗素《数学原理》卷一，1910，导论第二章第六节，第 59 页及注 20](<https://www.gutenberg.org/files/78050/78050-h/78050-h.htm#Page_59>) · [正文第 71 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L71) · [Lean 第 425 行](../arguments/Russell.lean#L425)

> their disjunction is a predicate, because no predicate occurs as apparent variable in the disjunction

这些谓词的析取是一个谓词，因为其中没有谓词作表观变项

说拿破仑有伟大将领所需的一切品性，量词遍及谓词。两位作者把每位将领各自独有的谓词实际列出，依次相或。

~~~lean
∀ {D P : Type} (holds : P → D → Prop) (needed : P → Prop) (a : D) (rest : List D), (∀ (x : D), x ∈ a :: rest ↔ ∀ (p : P), needed p → holds p x) → (∀ (x : D), x ∈ a :: rest → ∃ (p : P), ∀ (y : D), holds p y ↔ y = x) → ∃ (test : Enumeration P), ∀ (y : D), satisfies holds test y ↔ ∀ (p : P), needed p → holds p y
~~~

**回译**　假定名单上至少有一人，恰好列尽兼有各项所需品性的人，每位列名者又有一个只有他才满足的谓词。可以写出一个有限析取式，对每个人都与「具有全部所需品性」等价。

**范围**　式中 Enumeration 只容许写一个谓词，或在写好的式子上再以「或」接一个谓词。证明用到的个别特征只取自名单上的人。

### coextension

[《数学原理》卷一，导论第三章，第 78 页](<https://www.gutenberg.org/files/78050/78050-h/78050-h.htm#Page_78>) · [正文第 75 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L75) · [Lean 第 447 行](../arguments/Russell.lean#L447)

> the derived function is always extensional

所构成的函数总是外延的

衍生函数说，有一个谓词性函数同给定函数逐点等价，而且满足原条件。

~~~lean
∀ {F A : Type} (v : F → A → Prop) (L C : F → Prop) (p q : F), (∀ a, v p a ↔ v q a) → (derived v L C p ↔ derived v L C q)
~~~

**回译**　两个输入对同一批对象成立，凡能代表其中一个并满足原条件的谓词性函数，也都能代表另一个。于是衍生函数对二者同真同假。

**范围**　证明来回沿用同一代表。尚未用可化归公理来担保代表的存在。

### wording

[《数学原理》卷一，导论第三章，第 77–78 页](<https://www.gutenberg.org/files/78050/78050-h/78050-h.htm#Page_77>) · [正文第 75 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L75) · [Lean 第 482 行](../arguments/Russell.lean#L482)

> it is a strange coincidence that two white men should claim to have reached the North Pole

竟有两名白人都自称到过北极，是个奇怪的巧合

两位作者把「是自称到过北极的白人」换成「是库克博士或皮里海军中校」。他们区分恰有两人符合与此事堪称奇怪的巧合。

~~~lean
∀ {F D : Type} (holds : F → D → Prop) (low strange : F → Prop) (claim named : F) (cook peary : D), cook ≠ peary → (∀ (x : D), holds named x ↔ x = cook ∨ x = peary) → (∀ (x : D), holds claim x ↔ holds named x) → exactlyTwo (holds claim) ∧ exactlyTwo (holds named) ∧ (derived holds low strange claim ↔ derived holds low strange named) ∧ (low claim → strange claim → ¬strange named → derived holds low strange named ∧ ¬strange named)
~~~

**回译**　若库克和皮里是两个人，且自称到过北极的白人恰是这两人，两种说法便都恰有两人满足。衍生的巧合判断对两式相同。若第一式可作代表，且直接说巧合时前真后假，第二式的衍生判断就真，直接判断却假。

**范围**　两式同外延是例中的设定。把第 77 页的例子用于第 78 页的构造时，须另明说前一式有谓词性，且巧合判断取所列方向。

### regain

[《数学原理》卷一，导论第三章，第 78–79 页](<https://www.gutenberg.org/files/78050/78050-h/78050-h.htm#Page_78>) · [正文第 77 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L77) · [Lean 第 458 行](../arguments/Russell.lean#L458)

> provided this function is extensional

在原函数具有外延性的条件下

第 78 页让谓词性函数自己作代表。第 79 页把自变量同型而阶数不同的函数也列进来，另用可化归公理取得代表。

~~~lean
∀ {F D : Type} (holds : F → D → Prop) (low ctx : F → Prop), (∀ (f : F), low f → ctx f → derived holds low ctx f) ∧ (∀ (f : F), low f → (∀ (p : F), low p → (∀ (x : D), holds p x ↔ holds f x) → (ctx p ↔ ctx f)) → (derived holds low ctx f ↔ ctx f)) ∧ ∀ (f : F) (q : Prop), (∃ (p : F), low p ∧ ∀ (x : D), holds p x ↔ holds f x) → (∀ (p : F), low p → (∀ (x : D), holds p x ↔ holds f x) → (ctx p ↔ q)) → (derived holds low ctx f ↔ q)
~~~

**回译**　对于谓词性输入，原条件真就能推出衍生条件真。原条件若只依外延而定，二者等价。换阶后若有合格代表，且每个代表满足原条件都与换阶读出的命题 q 等价，衍生条件就与 q 等价。

**范围**　跨阶时另记 q，保留书中同一写法随阶而有不同解释的限制。可化归公理在这一步提供所需的代表。

## 时间经验、过去与瞬间的次序

### pastAll

[〈论时间的经验〉第 227 页第 9 条，另见第 223 页及第 233 页 b–d](<https://archive.org/download/jstor-27900529/27900529.pdf#page=17>) · [正文第 203 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L203) · [Lean 第 842 行](../arguments/Russell.lean#L842)

> An event is said to be past when it is earlier than the whole of the present

一件事若早于整个现在，就称它为过去的事

罗素说，过去的事早于整个现在。到第 233 页，他取连续三件事 A、B、C，前两件可同感，后两件也可同感，A、C 未曾同感。C 在感觉中时，A 已转入记忆。

~~~lean
∀ {T E : Type} (earlier : E → E → Prop) (present remembered : T → E → Prop), (∀ (x : E), ¬earlier x x) → (∀ (t : T) (x : E), remembered t x → past earlier (present t) x) → ∀ (s t : T) (a b c : E), earlier a b → present s a → present s b → present t b → present t c → remembered t a → ¬together present a c → ((∃ (y : E), present s y ∧ earlier a y) ∧ ¬past earlier (present s) a) ∧ (past earlier (present t) a ∧ ¬present t a) ∧ (present s b ∧ present t b ∧ present s ≠ present t) ∧ ¬∀ (x y z : E), together present x y → together present y z → together present x z
~~~

**回译**　头一段中 A 虽早于 B，仍未过去。按记起的已经过去这一条，第二段中 A 已在整段之前。两段共享 B 而不重合。「同属一个现在」也不传递。

**范围**　从事件不早于自身和记忆所及者已过去两条推算。第 223 页另论知其已过去的途径，不能从范围的规定直接读出。

### wholeReturn

[〈论时间的经验〉第 229–230 页及第 232–233 页](<https://archive.org/download/jstor-27900529/27900529.pdf#page=20>) · [正文第 207 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L207) · [Lean 第 880 行](../arguments/Russell.lean#L880)

> complete recurrence of the whole momentary state of the universe

宇宙在一瞬间的整个状态悉数重现

若整组事件原样重现，按成员来认，两次就是同一组。罗素把瞬间定义为恰好收尽同全组每件事都重叠的事件的一组。前组的一件事完全早于后组的一件事，便说前组在先。

~~~lean
∀ {E : Type} (overlap before : E → E → Prop), (∀ (x : E), overlap x x) → (∀ (x y : E), overlap x y → overlap y x) → (∀ (x y : E), before x y → ¬overlap x y) → (∀ (x y z : E), before x y → before y z → before x z) → (∀ (x y : E), ¬overlap x y → before x y ∨ before y x) → (∀ (c b d : E), overlap c b → before c d → ∃ (e : E), earlyPart overlap before e b ∧ before e d) → (∀ (i j : E → Prop), (∀ (x : E), i x ↔ j x) → ¬∃ (r : (E → Prop) → (E → Prop) → Prop), (∀ (k : E → Prop), ¬r k k) ∧ r i j) ∧ orderedInstants overlap before ∧ ∀ (b : E), instant overlap (beginning overlap before b) ∧ beginning overlap before b b
~~~

**回译**　逐件相同的两组，无法由不许一组早于自身的关系区分先后。用事件的完全在先来比较瞬间，便没有瞬间早于自身，不同瞬间能比较，先后能够传递。每件事都在某一瞬间，取这件事的开始即可。

**范围**　用第 232 页末的两条规定认定早期部分。与一件事的所有早期部分都重叠的事件，组成它的开始。第 233 页为开始而加的假定，这里在证明传递时也用了一次。

## 《哲学问题》中的外物、亲知与归纳

### fed

[《哲学问题》第六章，喂鸡及两次表述归纳原则之间的一段](<https://www.gutenberg.org/cache/epub/5827/pg5827.txt>) · [正文第 335 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L335) · [Lean 第 159 行](../arguments/Russell.lean#L159)

> if the general law is true, the particular case must also be true

普遍律若真，那个别情形也必定如此

那个天天喂鸡的人最后扭断了鸡的脖子。罗素区分下一例仍然相伴和普遍相伴，认为前者发生而后者不成立是可能的。

~~~lean
∀ {H T P : Type} [LT P] (paired : H → T → Prop) (seen : T → Prop) (next : T) (chicken : H), (∀ (h : H) (t : T), seen t → paired h t) → ¬paired chicken next → ∀ (chance : (H → Prop) → P) (add : P → P → P) (zero : P), (∀ (f g : H → Prop), (∀ (h : H), f h → ¬g h) → (chance fun (h : H) => f h ∨ g h) = add (chance f) (chance g)) → (∀ (x : P), add x zero = x) → (∀ (x y z : P), add x y < add x z ↔ y < z) → let fresh := fun (h : H) => paired h next; let general := fun (h : H) => ∀ (t : T), paired h t; let exception := fun (h : H) => paired h next ∧ ∃ (t : T), ¬paired h t; (¬∀ (h : H), (∀ (t : T), seen t → paired h t) → fresh h) ∧ (∀ (h : H), general h → fresh h) ∧ chance fresh = add (chance general) (chance exception) ∧ (chance general < chance fresh ↔ zero < chance exception) ∧ (chance exception = zero → chance general = chance fresh)
~~~

**回译**　此前各例都相伴，仍不能保证下一例。普遍律若真则下一例也真。下一例相伴的概率，等于普遍相伴的概率加上下一例相伴而别处有例外的概率。后一项为正恰是普遍律的概率严格较小的条件。若它是零，两种概率就相等。

**范围**　只在符合已有观察记录的历程中比较。互斥事件的概率可以相加，两边加同一数不改变大小次序。例数增加如何提高概率，罗素另以归纳原则表述。

## 《哲学问题》中的真与假

### directed

[《哲学问题》1912，第十二章，奥瑟罗](<https://www.gutenberg.org/cache/epub/5827/pg5827.txt>) · [正文第 345 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L345) · [Lean 第 132 行](../arguments/Russell.lean#L132)

> the relation of judging places the constituents in a different order in the two cases

在这两次判断中，判断关系把各成分排成了不同的次序

奥瑟罗判断苔丝狄蒙娜爱凯西奥。原文又让他调换爱者和被爱者，并让凯西奥判断苔丝狄蒙娜爱奥瑟罗。三次判断中的人和关系都相同。

~~~lean
∀ {D R : Type} (unites : R → D → D → Prop) (othello desdemona cassio : D) (love : R), desdemona ≠ cassio → othello ≠ cassio → let j := Judgment.mk othello desdemona love cassio; let k := Judgment.mk othello cassio love desdemona; let l := Judgment.mk cassio desdemona love othello; j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ sameIngredients j k ∧ sameIngredients j l ∧ (corresponds unites j ↔ unites love desdemona cassio) ∧ (corresponds unites k ↔ unites love cassio desdemona) ∧ (corresponds unites l ↔ unites love desdemona othello)
~~~

**回译**　三次判断所涉的人和关系相同，换位后却是三个不同的判断。它们若真，爱就须依次把苔丝狄蒙娜与凯西奥、凯西奥与苔丝狄蒙娜、苔丝狄蒙娜与奥瑟罗联结起来，每次都是前者爱后者。

**范围**　Judgment 记判断者、两项及作为对象的关系。区分三次判断只用到凯西奥同另外二人分别有别。判断是否符合事实要看爱有没有按原次序联起另外两项。

## 各处的所见与公共空间

### unobserved

[《我们关于外间世界的知识》第三讲，1914，所据 1922 年重印](<https://www.gutenberg.org/cache/epub/37090/pg37090.txt>) · [正文第 353 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L353) · [Lean 第 204 行](../arguments/Russell.lean#L204)

> there may be any number of unperceived perspectives

未被感知的透视可以有任意多个

罗素把各透视中彼此相配的面貌合成一个系统。两人看见同一件东西，各自看到系统中的一面就够了。还可以设想某些透视无人占据。

~~~lean
∀ {A V P : Type} (view : A → V) (perceives : P → V → Prop) (correlates : A → A → Prop), (∀ (x y : A), correlates x y → correlates y x) → (∀ (x y z : A), correlates x y → correlates y z → correlates x z) → ∀ (a b c : A) (p q : P), perceives p (view a) → perceives q (view b) → correlates a b → correlates a c → (∀ (r : P), ¬perceives r (view c)) → correlates a = correlates b ∧ seesAspect view perceives p (correlates a) ∧ seesAspect view perceives q (correlates a) ∧ correlates a c ∧ (¬∃ (r : P), perceives r (view c)) ∧ (fun (x : A) => correlates a x ∧ ∃ (r : P), perceives r (view x)) ≠ correlates a
~~~

**回译**　若相配关系可倒转且能接续，两位观察者各见相配的一面，从哪一面出发都得到同一系统。若另有相配的一面，而无人从那个位置看，这一面仍属于系统，只收实际见到的面貌就会漏掉它。

**范围**　相配须在这些面貌之间保持一致，证明把这一要求写成对称和传递。罗素另须说明凭邻近透视的相似性怎样找到这种配法。

### twoTimes

[〈论原因概念〉，《神秘主义与逻辑》第九篇，引力段、附论第 2 项及公式 (A) 后的两例](<https://www.gutenberg.org/cache/epub/25447/pg25447.txt>) · [正文第 355 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L355) · [Lean 第 230 行](../arguments/Russell.lean#L230)

> the configuration at any instant is a function of that instant and the configurations at two given instants

任一时刻的位形是该时刻及两个给定时刻的位形的函数

给定两个时刻的位形，罗素说任一时刻的位形都可以求出。公式 (A) 后他又假定心态与脑状态一一相应，一个脑状态又定出整个物质世界的状态。

~~~lean
∀ {H T X B M : Type} (config : H → T → X) (i j : T) (solve : X → X → T → X), (∀ (h : H) (t : T), config h t = solve (config h i) (config h j) t) → (determines config fun (t : T) => t = i ∨ t = j) ∧ ∀ (brain : X → B) (mind : B → M), (∀ (x y : X), brain x = brain y → x = y) → (∀ (x y : B), mind x = mind y → x = y) → ∀ (dates : T → Prop), determines config dates → ∀ (h k : H), (∀ (t : T), dates t → mind (brain (config h t)) = mind (brain (config k t))) → ∀ (t : T), (config h t, mind (brain (config h t))) = (config k t, mind (brain (config k t)))
~~~

**回译**　依同一规律，两时刻的位形相同，任一时刻的位形就相同。再取足以决定物质世界历程的一组时刻。若某人在两段历程中的心态在这些时刻分别相同，便可逐次认回相同的脑状态，再认回相同的物质状态。两段历程在任一时刻的物质状态与此人的心态便都相同。

**范围**　dates 记给出资料的那些时刻。第二步只须这批资料能决定全程。这里追到一个人的心态。要包括其余各人的心态，还须由物质状态分别定出它们。

**编者另设的条件检验**　保留从脑状态到心态的推断，撤去反向对应，仍由给定时刻的心态回推物质历程。

~~~lean
∀ {H T X B M : Type} (config : H → T → X) (i j : T) (solve : X → X → T → X), (∀ (h : H) (t : T), config h t = solve (config h i) (config h j) t) → (determines config fun (t : T) => t = i ∨ t = j) ∧ ∀ (brain : X → B) (mind : B → M), (∀ (x y : X), brain x = brain y → x = y) → (∀ (x y : B), x = y → mind x = mind y) → ∀ (dates : T → Prop), determines config dates → ∀ (h k : H), (∀ (t : T), dates t → mind (brain (config h t)) = mind (brain (config k t))) → ∀ (t : T), (config h t, mind (brain (config h t))) = (config k t, mind (brain (config k t)))
~~~

[反例与反证](../arguments/Russell.lean#L961)　罗素也考虑了多种脑状态对应一种心态的假设。让两种状态各自延续，两时刻的心态相同，物质状态仍不同。

## 逻辑原子主义中的事实与分析

### inventory

[《逻辑原子主义哲学》第一讲，选本第 8–9 页。参《意义与真理的探究》第 113–115 页](<https://web.stanford.edu/~paulsko/papers/Russell_LA_Select.pdf#page=4>) · [正文第 359 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L359) · [Lean 第 255 行](../arguments/Russell.lean#L255)

> These that I have chronicled are all the particular facts there are

我记下来的这些就是所有的个别事实

第一讲设想一份逐件无误的记述。罗素说还要添上「所记的就是所有的个别事实」这一条。

~~~lean
∀ {D I : Type} (fact : D → Prop) (entry : I → D), (∀ (i : I), fact (entry i)) → ((∀ (x : D), fact x ↔ ∃ (i : I), entry i = x) ↔ ∀ (p : D → Prop), (∀ (i : I), p (entry i)) → ∀ (x : D), fact x → p x)
~~~

**回译**　设每条记述都属实。清单恰好列尽个别事实，当且仅当凡在每一条所记的事实中都成立的性质，也在全部个别事实中成立。

**范围**　反向只取「有一条记述恰好记下了它」这一性质。罗素在讲演中把总括的一条算作一般事实，1940 年还区分了描述和声明描述已完备。

## 《心的分析》中的感觉、意象与信念

### history

[《心的分析》1921，第四讲开头，记忆性现象](<https://www.gutenberg.org/cache/epub/2529/pg2529.txt>) · [正文第 371 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L371) · [Lean 第 270 行](../arguments/Russell.lean#L270)

> the peat smoke (present stimulus) and of the former occasion (past experience)

泥炭烟（眼前的刺激）与从前那一次（过去的经历）

两人都闻到泥炭烟，先前有过某次经历的那人才想起当时的场景。就已有观察说，把眼下的烟味单独列为近因，说不清这个差别。

~~~lean
∀ {H S Y B : Type} (response : H → S → Y) (first second : H) (smoke : S), response first smoke ≠ response second smoke → (¬∃ (f : S → Y), ∀ (h : H), response h smoke = f smoke) ∧ ∀ (trace : H → B) (react : B → S → Y), (∀ (h : H) (s : S), response h s = react (trace h) s) → trace first ≠ trace second
~~~

**回译**　闻到同一股烟味，两个人的回忆若有不同，就不能单凭烟味确定他们的回忆。若把过往经历留在脑中的痕迹和当前刺激合起来定出反应，两人脑中的痕迹必有不同。

**范围**　这只给出生理说明需要的差别。罗素说，这种差别在当时还没有观察到。

## 《物的分析》中的知觉与物理推断

### frown

[《物的分析》第二十四章，1927 年第 255 页，近看与远看](<https://archive.org/download/in.ernet.dli.2015.221533/2015.221533.The-Analysis.pdf#page=264>) · [正文第 393 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L393) · [Lean 第 822 行](../arguments/Russell.lean#L822)

> his appearance is not changed if he frowns

若他皱眉，远看起来仍旧一样

同一个人皱眉，近在三英尺看得出变化，远在半英里看不出。罗素用它说明从近处到远处的对应可以是多对一的。

~~~lean
∀ {E N F : Type} (near : E → N) (far : E → F) (plain frowning : E), near plain ≠ near frowning → far plain = far frowning → ∀ (project : N → F), (∀ (x : E), project (near x) = far x) → (∃ (n : N), ∃ (m : N), n ≠ m ∧ project n = project m) ∧ (¬∃ (restore : F → N), ∀ (x : E), restore (far x) = near x) ∧ ∀ (x y : E), far x ≠ far y → near x ≠ near y
~~~

**回译**　若每种近景给出一定的远景，皱眉与未皱眉这两种近景就对应同一远景。凭远景不能逐一认回近景。远景若已有差别，相应的近景必有差别。

**范围**　把观察距离固定在例中的两处。近景怎样给出远景作为前提，能否辨出变化取自原例。

### stimulus

[《物的分析》第二十四章，1927 年第 255 页，依上下文校读](<https://archive.org/download/in.ernet.dli.2015.221533/2015.221533.The-Analysis.pdf#page=264>) · [正文第 393 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L393) · [Lean 第 815 行](../arguments/Russell.lean#L815)

> differing percepts have differing stimuli

不同的知觉有不同的刺激

罗素从知觉的差别倒推刺激的差别。印本写 xSx′、ySy′，按前后文把 x、x′ 作为两次刺激，y、y′ 作为相应的知觉，试读作 xSy、x′Sy′。

~~~lean
∀ {D : Type} (S : D → D → Prop), (∀ a b c, S a b → S a c → b = c) → ∀ x x' y y', S x y → S x' y' → y ≠ y' → x ≠ x'
~~~

**回译**　若每个刺激至多给出一种知觉，x 产生 y，x′ 产生 y′，而 y 与 y′ 不同，x 与 x′ 就一定不同。

**范围**　这里是据文意提出的校读。为使原印字母的配法也写得出来，两端暂用同一类型。照印本配对的检验见证明文件末。

**编者另设的条件检验**　照《物的分析》第 255 页印本写作 xSx′、ySy′，仍由 y 和 y′ 相异推 x 和 x′ 相异。

~~~lean
∀ {D : Type} (S : D → D → Prop), (∀ a b c, S a b → S a c → b = c) → ∀ x x' y y', S x x' → S y y' → y ≠ y' → x ≠ x'
~~~

[反例与反证](../arguments/Russell.lean#L973)　只看这套字母配法，令每一项都对应同一外观。取 x、x′、y′ 同为这一外观，y 为近处皱眉。印本所列前提都成立，x 和 x′ 却相同。

### microscope

[《物的分析》1927，第三十八章，400 页](<https://www.gutenberg.org/cache/epub/77427/pg77427-images.html#Page_400>) · [正文第 395 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L395) · [Lean 第 370 行](../arguments/Russell.lean#L370)

> two objects look similar to the naked eye but dissimilar under the microscope

两物在肉眼看来相似，在显微镜下却显得有别

看出红、绿不同，按同因同果就知两种刺激有别。另有两物肉眼难分而在显微镜下可分。罗素说要借助一般规律，才能把后一差别追到肉眼所受的刺激。

~~~lean
∀ {O S V L : Type} (stim : O → S) (eye : O → V) (lens : O → L) (discern : V → V → Prop) (resolve : L → L → Prop), (∀ (x y : O), stim x = stim y → eye x = eye y) → ∀ (red green a b : O), eye red ≠ eye green → ¬discern (eye a) (eye b) → resolve (lens a) (lens b) → (stim a = stim b → ¬resolve (lens a) (lens b)) → stim red ≠ stim green ∧ stim a ≠ stim b ∧ ¬∀ (x y : O), ¬discern (eye x) (eye y) → stim x = stim y
~~~

**回译**　红、绿的知觉相异，刺激必异。若两物给肉眼的刺激完全相同便不会有镜下可辨的差别，由镜下可辨就知这两个刺激也不同。于是肉眼分辨不出仍可能有刺激上的差别。

**范围**　transfer 明列本例从镜下观察转到肉眼刺激所需的联系。原文没有写出具体光学定律。肉眼难分容许有微小的知觉差别。

## 《意义与真理的探究》中的词、知觉与根据

### shades

[《意义与真理的探究》1940，所链选页据 Spokesman 版第 126 页](<https://www.normalesup.org/~sage/Reflexions/Sciences/BRinquiryMeanTruth.pdf#page=4>) · [正文第 417 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L417) · [Lean 第 523 行](../arguments/Russell.lean#L523)

> identity is transitive, but S is not

同一性具有传递性，S 却没有

给三块可见的颜色，前两块分不出差别，后两块也分不出，第一块和第三块却分得出。罗素据此考察不可分辨关系和同一。

~~~lean
∀ {A : Type} (S : A → A → Prop), (∀ (a : A), S a a) → ∀ (x y z : A), S x y → S y z → ¬S x z → (¬∀ (a b c : A), S a b → S b c → S a c) ∧ x ≠ z ∧ ¬(y = x ∧ y = z) ∧ (¬∀ (a b : A), S a b → a = b) ∧ ∀ (a b : A), a = b → ∀ (c : A), S a c ↔ S b c
~~~

**回译**　不可分辨在这里不传递。两端的色调有别，中间那一色不能同时与两端同一。因而不可分辨不能推出同一。若两色确实同一，拿任何第三色来比，同前者不可分辨就同后者不可分辨，反过来也一样。

**范围**　S 的自反性写明每个色调与自身不可分辨。最后一句按原文只作同一的必要条件。

### empiricism

[《意义与真理的探究》，所链选页第 207 页](<https://www.normalesup.org/~sage/Reflexions/Sciences/BRinquiryMeanTruth.pdf#page=7>) · [正文第 423 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L423) · [Lean 第 537 行](../arguments/Russell.lean#L537)

> While, therefore, empiricism may be true, it cannot, if true, be known to be so

因此，经验主义可能是真的，但若它为真，我们便无法知道它为真

罗素说经验主义一经表述为知识论，就会包含一条说明知识依赖经验的一般命题。如果为真，这条命题本身也受它所陈述的条件约束。

~~~lean
∀ {P : Type} (actual know experiential : P → Prop) (e : P), (actual e → ∀ (p : P), know p → experiential p) → actual e → (know e → experiential e) ∧ (¬experiential e → ¬know e)
~~~

**回译**　在原则为真的条件下，若知道这条原则，它也得有原则所要求的经验根据。由此，若它自己没有这样的根据，就不能知道它。

**范围**　罗素断言原则若真就不能被知道。第 207 页节选没有展开原则自身何以缺少那种根据，式中把这一步另列为条件。

### stillTrue

[《意义与真理的探究》，所链选页据第 382–383 页，PDF 第 9 页](<https://www.normalesup.org/~sage/Reflexions/Sciences/BRinquiryMeanTruth.pdf#page=9>) · [正文第 425 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L425) · [Lean 第 548 行](../arguments/Russell.lean#L548)

> Since an experience is a fact

因为经验本身就是事实

罗素用同一种对应关系说明可验证和真。前者要求有与命题相应的经验，后者要求有与之相应的事实。每次经验本身也是一项事实。

~~~lean
∀ {P F : Type} (rel : P → F → Prop) (fact experienced : F → Prop), (∀ (f : F), experienced f → fact f) → let verifiable := correspondsTo rel experienced; let trueOf := correspondsTo rel fact; (∀ (p : P), verifiable p → trueOf p) ∧ ∀ (p : P), trueOf p ∧ ¬verifiable p ↔ (∃ (f : F), fact f ∧ rel p f) ∧ ∀ (f : F), fact f → rel p f → ¬experienced f
~~~

**回译**　命题可验证就真。一个命题真而不可验证，当且仅当确有与它相应的事实，而与它相应的事实中没有一项是经验。

**范围**　罗素在这里保留后一种可能，又说若肯定有这样一类命题，就放弃了纯粹经验主义。式子列出这种情形的条件。

### moor

[《我的哲学发展》第十五章，第 186–187 页](<https://archive.org/download/in.ernet.dli.2015.125760/2015.125760.My-Philosophical-Development.pdf#page=191>) · [正文第 427 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L427) · [Lean 第 503 行](../arguments/Russell.lean#L503)

> the knowledge that I met a man is an actual part of the knowledge that I met Jones

知道我遇到一个人，实际是知道我遇到琼斯的一部分

相遇的事实使「我遇到一个人」为真。「我遇到甲」「我遇到乙」等所表达的认知状态中的共有成分，则说明这句话表达什么。罗素随即讨论知道有某种人和举得出其中一位的关系。

~~~lean
∀ {D C : Type} (person met : D → Prop) (state : D → C → Prop) (jones : D), person jones → met jones → (∃ (x : D), person x ∧ met x) ∧ partOf (inCommon person state) (state jones) ∧ (∀ (content : C → Prop), partOf content (inCommon person state) ↔ ∀ (x : D), person x → partOf content (state x)) ∧ ∀ (knowsSome : (D → Prop) → Prop) (everHeard canCite : D → Prop), (∀ (x : D), canCite x → everHeard x) → (knowsSome fun (x : D) => person x ∧ ¬everHeard x) → ¬∀ (p : D → Prop), knowsSome p → ∃ (x : D), canCite x ∧ p x
~~~

**回译**　琼斯是人，遇到他就遇到了人。各次具体判断所共有的内容包含在知道遇到琼斯这件事里。若知道有些人自己从未也永不会听说，而自己举得出的都是听说过的，就不能把举得出某一位当作知道有这类人的必要条件。

**范围**　把认知状态的部分写成成分的包含。末项把「知道有这种人」单列为前提，跟随第 187 页保留举例须能指明某人的要求。

## 类比与科学推断的五项公设

### analogy

[《人类的知识》1948，第六部第八章，英文节录 PDF 第 3 页，原书第 428 页起处之后](<https://www.homeworksmontana.com/wp-content/uploads/edd/2021/11/russellargumentfromanalogyforotherminds.pdf#page=3>) · [正文第 433 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L433) · [Lean 第 284 行](../arguments/Russell.lean#L284)

> only A can cause B

只有 A 能引起 B

罗素先在理想条件下推论。眼前有旁人的一项举动，我自己此刻没有相应的思想或感受。若只有这种内心活动能引起这类举动，我就得承认有我未曾直接观察到的内心活动。

~~~lean
∀ {E : Type} (feeling act mine canObserve : E → Prop) (causes : E → E → Prop) (b : E), act b → (∀ (y : E), act y → ∃ (x : E), causes x y) → (∀ (x y : E), causes x y → act y → feeling x) → (∀ (x : E), feeling x → ¬mine x) → (∀ (x : E), feeling x → canObserve x → mine x) → ∃ (x : E), feeling x ∧ causes x b ∧ ¬mine x ∧ ¬canObserve x
~~~

**回译**　若这类举动都有前因，且只有某类思想或感受才能作它们的前因，眼前这项举动的前因就属这一类。此时我自己没有这类感受或思想。若我只能直接观察自己的内心活动，这个前因就超出我的直接观察。

**范围**　「只有这一类原因」要适用于眼前这件事。罗素随即说明自我观察给不出这种保证，最后的类比公设只对多数情形作或然推断。

### drift

[《我的哲学发展》第十六章，第 202 页](<https://archive.org/download/in.ernet.dli.2015.125760/2015.125760.My-Philosophical-Development.pdf#page=207>) · [正文第 437 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L437) · [Lean 第 578 行](../arguments/Russell.lean#L578)

> at any neighbouring time, there is at some neighbouring place an event very similar to A

在任一邻近时刻，都有一件与 A 极相似的事发生在近处

罗素说，就一件事来看，常常在任一邻近时刻，都能在近处找到一件极相似的事。常识把它归入同一个人或物的经历。

~~~lean
∀ {E T S : Type} (time : E → T) (place : E → S) (nearTime : T → T → Prop) (nearPlace : S → S → Prop) (similar : E → E → Prop) (record : E → Prop) (a : E), record a → (∀ (t : T), nearTime (time a) t → ∃ (b : E), time b = t ∧ nearPlace (place a) (place b) ∧ similar a b) → (∀ (x y : E), continuation time place nearTime nearPlace similar x y → record x → record y) → let step := continuation time place nearTime nearPlace similar; (∀ (t : T), nearTime (time a) t → ∃ (b : E), time b = t ∧ step a b ∧ record b) ∧ ∀ (b : E), Chain step a b → record b
~~~

**回译**　取公设所说的常见情形。按常识的认法，在每个邻近时刻都能找到属于这段经历的相似事件。这些事件若按邻近和相似逐件接成一串，依次认下去，末一件也属于这段经历。

**范围**　公设说这种情况常见。式中只取实际有这种近接关系的事件，归入同一经历是常识所用的判法。

### gaps

[《我的哲学发展》第十六章，第 203 页](<https://archive.org/download/in.ernet.dli.2015.125760/2015.125760.My-Philosophical-Development.pdf#page=208>) · [正文第 439 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L439) · [Lean 第 608 行](../arguments/Russell.lean#L608)

> when there is a causal connection between two events that are not contiguous, there must be intermediate links in the causal chain

两件事若有因果联系而不邻接，因果链中必有中间环节

甲听见乙说话，发声和听见若不邻接，罗素认为其间必有过程。每次查到一段不邻接的因果联系，都可在中间找一件事，把联系分成两段。

~~~lean
∀ {E : Type} (cause touches : E → E → Prop) (between : E → E → E → Prop), (∀ (x z : E), cause x z → ¬touches x z → ∃ (y : E), between x y z ∧ cause x y ∧ cause y z) → ∀ (n : Nat) (x z : E), cause x z → refined cause touches between n x z
~~~

**回译**　按这一条件，任给有限的层数，都能对一条因果联系逐层细分。遇到邻接的一段就停，其余各段都能找到中介，前后两段再分别处理。

**范围**　自然数只计应用这项条件的层数。式子容许经过任何有限层后还有不邻接的段，也没有给时空位置编号。

### broadcast

[《我的哲学发展》第十六章，第 203–204 页](<https://archive.org/download/in.ernet.dli.2015.125760/2015.125760.My-Philosophical-Development.pdf#page=208>) · [正文第 441 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L441) · [Lean 第 629 行](../arguments/Russell.lean#L629)

> it is usually the case that all belong to causal lines having their origin in an event of the same structure at the centre

通常它们全都属于发自中心处一个同结构事件的因果线

第四公设说，在相隔不远的地方，一批结构相似的复杂事件围绕一个中心发生，通常可沿因果线回溯到中心处一个同结构的事件。广播例说明电磁波和感觉可以有时空结构上的对应。

~~~lean
∀ {A W I : Type} {S : I → Type} (source : A → A → Prop) (wave : W → W → Prop) (heard : (i : I) → S i → S i → Prop), samePattern source wave → (∀ (i : I), samePattern wave (heard i)) → (∀ (i : I), samePattern source (heard i)) ∧ ∀ (i j : I), samePattern (heard i) (heard j)
~~~

**回译**　取公设所说的共同来源。若从中心事件到电磁波、从波到各听者的感觉都能把所考察的时空关系一一配上，中心事件就与各人的感觉有这种对应，任意两个听者的感觉也有。

**范围**　这里只取一种二项关系得以一一配对的情形。证明沿已有配对推算。由周围事件回推共同来源，罗素说通常如此。

### joint

[《我的哲学发展》第十六章，第 204 页](<https://archive.org/download/in.ernet.dli.2015.125760/2015.125760.My-Philosophical-Development.pdf#page=209>) · [正文第 445 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L445) · [Lean 第 656 行](../arguments/Russell.lean#L656)

> the probability of all three may be greater than the probability of any one

三者的概率可以比其中任何一项的概率大

罗素说，两件事实和联系二者的因果原则可以相互支持。他还说三者的概率可能大过任何单独一项。这里考察把三者读作同一证据下的合取会得到什么。

~~~lean
∀ {H P : Type} [LE P] [Add P] (chance : (H → Prop) → P), (∀ (f g : H → Prop), (∀ (h : H), f h → ¬g h) → (chance fun (h : H) => f h ∨ g h) = chance f + chance g) → (∀ (f g : H → Prop), chance f ≤ chance f + chance g) → ∀ (a b rule : H → Prop), chance (allThree a b rule) ≤ chance a ∧ chance (allThree a b rule) ≤ chance b ∧ chance (allThree a b rule) ≤ chance rule
~~~

**回译**　三者合取的概率既不超过第一项事实的概率，也不超过第二项的概率，还不超过那条原则的概率。每一项都能分成三者齐备和该项成立却未齐备两部分，后者的概率非负。

**范围**　这项计算把证据固定，读的是合取概率。原文紧接着谈相互支持所增加的概率。

### givenTwo

[《我的哲学发展》第十六章，第 204 页](<https://archive.org/download/in.ernet.dli.2015.125760/2015.125760.My-Philosophical-Development.pdf#page=209>) · [正文第 447 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L447) · [Lean 第 740 行](../arguments/Russell.lean#L740)

> the increase of probability derived from their mutual coherence

由它们相互协调而增加的概率

顺着罗素所谓相互支持，试让两件事实与因果原则中的每一项轮流作所求，另两项合起来作新证据。

~~~lean
∀ {H P : Type} [LT P] [Mul P] (zero : P) (chance : (H → Prop) → P) (given : (H → Prop) → (H → Prop) → P), (∀ (f g : H → Prop), zero < chance g → given f g * chance g = chance (both f g)) → (∀ (x y z : P), zero < z → (x < y ↔ x * z < y * z)) → ∀ (a b rule : H → Prop), zero < chance (both b rule) → zero < chance (both a rule) → zero < chance (both a b) → (chance a < given a (both b rule) ∧ chance b < given b (both a rule) ∧ chance rule < given rule (both a b) ↔ chance a * chance (both b rule) < chance (allThree a b rule) ∧ chance b * chance (both a rule) < chance (allThree a b rule) ∧ chance rule * chance (both a b) < chance (allThree a b rule))
~~~

**回译**　以另外两项合取为证据，三份证据的概率都须为正。每一项在得到证据后概率都提高，当且仅当三项合取的概率分别大于每一项原有的概率与相应证据的概率之积。

**范围**　这是用条件概率的乘法公式解释相互支持，三处不等式各有实质要求。罗素没有给这三项指定数值。

## 1927 年讲演中的第一因与福音书中的基督

### regress

[《我为什么不是基督徒》1927，第一因论证](<https://dhspriory.org/kenny/PhilTexts/Russell/Why%20I%20am%20not%20a%20Christian.htm>) · [正文第 463 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L463) · [Lean 第 385 行](../arguments/Russell.lean#L385)

> If everything must have a cause, then God must have a cause

如果一切必有原因，上帝也必有原因

讲演复述第一因论证时先说「我们在世上见到的一切」都有原因。罗素随后把「一切必有原因」用到上帝本身，再讨论允许无因者。

~~~lean
∀ {D : Type} (cause : D → D → Prop) (seen : D → Prop) (god : D), (∀ (x : D), seen x → ∃ (y : D), cause y x) → ((∀ (x : D), ∃ (y : D), cause y x) → (∃ (y : D), cause y god) ∧ ¬∃ (x : D), uncaused cause x) ∧ (uncaused cause god → ¬seen god) ∧ ((¬∀ (x : D), ∃ (y : D), cause y x) ↔ ∃ (x : D), ¬seen x ∧ uncaused cause x)
~~~

**回译**　若一切都有原因，上帝也有原因，便没有无因的第一项。若只保留「所见之物都有原因」，上帝倘无因便在所见范围之外。此时否定「一切都有原因」，恰与承认所见范围外有无因者等价。

**范围**　这里查的是因果前提适用的范围。罗素说若容许无因，世界本身同样可以列作候选。世界有没有开端是随后另说的一层。

## 制度对欲望与冲动的培养

### floorPay

[《到自由之路》1918，第四章末，劳动和报酬](<https://www.gutenberg.org/cache/epub/690/pg690.txt>) · [正文第 471 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L471) · [Lean 第 300 行](../arguments/Russell.lean#L300)

> a certain small income, sufficient for necessaries, should be secured to all, whether they work or not

不论是否工作，人人都应有一笔足以维持必需生活的小额收入

罗素主张人人都有维持必需生活的一份，愿做共同体认可的有用工作者可以多得。有人非因自己的过错眼下无工可做，仍愿从事这样的工作。

~~~lean
∀ {D W P : Type} [LT P] (useful : W → Prop) (willing doing : D → W → Prop) (base : P) (income : D → P), (∀ (x : D), income x = base ∨ base < income x) → (∀ (x : D), base < income x ↔ qualified useful willing x) → ∀ (idle : D), qualified useful willing idle → (∀ (w : W), ¬doing idle w) → base < income idle ∧ (∀ (x : D), (∀ (w : W), useful w → ¬willing x w) → income x = base) ∧ (¬∀ (x : D), base < income x → ∃ (w : W), doing x w) ∧ ∀ (x : D), ¬qualified useful willing x → income x < income idle
~~~

**回译**　仍愿意做有用工作而眼下无工可做的人，照这个办法仍有增给。不愿做任何获认可工作的人只得维生的一份，低于前一人。若只向实际在工作的人发增给，便漏掉了前一种人。

**范围**　只比较所得等于维生的一份还是另有增给。将愿做获认可的工作作为有增给的条件，增给多少随总产出而定。原文另说半日工和特别令人厌恶的工种还可有不同待遇。

### competition

[《自由思想与官方宣传》1922，康韦纪念讲演，自由竞争段及后文按胜任程度任用的建议](<https://www.gutenberg.org/cache/epub/44932/pg44932.txt>) · [正文第 475 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L475) · [Lean 第 328 行](../arguments/Russell.lean#L328)

> no legal or pecuniary advantages or disadvantages attach to beliefs

信念不应带来法律或经济上的优待或不利待遇

罗素说，各方能陈述理由，又不因信念受到法律或金钱上的优待和不利待遇，信念才有自由竞争。讲演后段专谈任用应依据能否胜任工作。

~~~lean
∀ {B J : Type} (access civil financial : B → Prop) (consider : J → B → Prop), (∀ (b : B), financial b → ∀ (c : B) (j : J), consider j c → consider j b) → (freeOn access civil financial → ∀ (b c : B), (∃ (j : J), consider j b) ↔ ∃ (j : J), consider j c) ∧ (∀ (b c : B), (∀ (j : J), ¬consider j b) → (∃ (j : J), consider j c) → ¬freeOn access civil financial) ∧ ∀ (fit : J → Prop), (∀ (j : J) (b : B), consider j b ↔ fit j) → ∀ (b c : B) (j : J), consider j b ↔ consider j c
~~~

**回译**　固定求职者的工作能力。若有自由竞争，换一种信念不能使原有的求职机会全数消失。若持一种信念有岗位可求，持另一种却处处被拒，这项要求便落空。若各处只按胜任与否考虑人选，换信念就不会改变任何一处的机会。

**范围**　consider 只说有机会受聘。把因信念失去这种机会列为经济上的不利待遇。陈述理由的机会和法律待遇仍须另看。

## 《权力论》中的预期效果与集体决定

### painters

[《权力论》1938，第三章，所链印本第 35 页](<https://archive.org/download/poweranewsociala022256mbp/poweranewsociala022256mbp.pdf#page=35>) · [正文第 483 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L483) · [Lean 第 686 行](../arguments/Russell.lean#L686)

> two artists of whom each wishes to paint good pictures and become rich

两位画家都想画出好画，又都想致富

两位画家都想画出好画并致富。罗素说一个画出了好画，另一个富了。这里按各成其一来读，前者没有致富，后者未画出好画。

~~~lean
∀ {G : Type} (intended a b : G → Prop) (picture wealth : G), intended picture → intended wealth → a picture → ¬a wealth → b wealth → ¬b picture → ¬includes (achieved intended a) (achieved intended b) ∧ ¬includes (achieved intended b) (achieved intended a)
~~~

**回译**　只取本来就想实现的效果。前一位实现的愿望没有包含后一位的全部，因为少了致富。后一位也没有包含前一位的全部，因为少了画出好画。

**范围**　这里查前一句「做到对方所做到的全部」能否用于画家例。两边都不满足这项前提，印本的 no more 另在正文交代。

### scale

[《权力论》第三章，第 35 页](<https://archive.org/download/poweranewsociala022256mbp/poweranewsociala022256mbp.pdf#page=35>) · [正文第 483 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L483) · [Lean 第 695 行](../arguments/Russell.lean#L695)

> one succeeds in painting good pictures

其中一位成功地画出了好画

同一段末句说，可以粗略地比较达到许多预期效果的人和只达到少数的人。回看两位画家，能列出的共同愿望有画好画、致富两项。

~~~lean
∀ {G : Type} (picture wealth : G) (a b : G → Prop), a picture → ¬a wealth → b wealth → ¬b picture → let wants := fun (g : G) => g = picture ∨ g = wealth; (∀ (g : G), achieved wants a g ↔ g = picture) ∧ (∀ (g : G), achieved wants b g ↔ g = wealth) ∧ achieved wants a ≠ achieved wants b ∧ ∃ (f : { g : G // achieved wants a g } → { g : G // achieved wants b g }), (∀ (x y : { g : G // achieved wants a g }), f x = f y → x = y) ∧ ∀ (y : { g : G // achieved wants b g }), ∃ (x : { g : G // achieved wants a g }), f x = y
~~~

**回译**　只计这两个愿望，前者实现的恰是画好画，后者实现的恰是致富。各人实现的愿望不同，却能一项对一项地配尽。

**范围**　原文说没有精确办法判定谁的权力更大。这里的一一对应只说明两人各实现一项。

### interference

[《权力论》第十八章，印本第 290 页（PDF 第 292 页）](<https://archive.org/download/poweranewsociala022256mbp/poweranewsociala022256mbp.pdf#page=292>) · [正文第 485 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L485) · [Lean 第 730 行](../arguments/Russell.lean#L730)

> there should be some strong reason connected with public order if freedom is to be interfered with

若要干预自由，须有与公共秩序有关的重大理由

罗素说，技术上无须作共同决定的地方，干预自由得有与公共秩序有关的重大理由。说到民主政体，他还要求容许一切不煽动违法的宣传。

~~~lean
∀ {D : Type} (technical order limit propaganda incite : D → Prop), (∀ (x : D), ¬technical x → limit x → order x) → (∀ (x : D), propaganda x → ¬incite x → ¬limit x) → (∀ (x : D), ¬technical x → ¬order x → ¬limit x) ∧ ∀ (x : D), propaganda x → ¬technical x → limit x → order x ∧ incite x
~~~

**回译**　技术需要和重大秩序理由俱缺时，干预便无根据。对一项技术上不必集体决定的宣传活动，若要正当干预，得既有重大秩序理由，又确有煽动违法的情形。

**范围**　这是把第 290 页同段两条要求合读所得的必要条件。罗素另说法律容许的自由应尽量宽，以不损及技术效率和秩序为度。

## 1955 年的联署宣言

### threat

[《罗素—爱因斯坦宣言》1955 年 7 月 9 日，风险段与末尾决议](<https://pugwash.org/1955/07/09/statement-manifesto/>) · [正文第 501 行](https://github.com/superpeterlinkai-png/formalization-of-philosophical-arguments-public/blob/main/corpus/systems/Russell.md?plain=1#L501) · [Lean 第 352 行](../arguments/Russell.lean#L352)

> these results are possible, and no one can be sure that they will not be realized

这些后果可能发生，没有人能断定它们不会发生

正文说，氢弹战争带来的最坏后果可能发生，没有人能保证它不会发生。决议说，将来的世界大战一定会使用核武器。

~~~lean
∀ {E : Type} (worldWar hydrogenWar used extinction : E → Prop), (∀ (e : E), worldWar e → used e) → (∀ (e : E), hydrogenWar e → used e) → (∃ (e : E), hydrogenWar e ∧ extinction e) → ¬rulesOut hydrogenWar extinction ∧ (∃ (e : E), used e ∧ extinction e) ∧ (∀ (admissible : E → Prop), rulesOut admissible used → rulesOut admissible worldWar ∧ rulesOut admissible hydrogenWar) ∧ ∀ (admissible : E → Prop), (∃ (e : E), admissible e ∧ worldWar e) → ¬rulesOut admissible used
~~~

**回译**　动用氢弹的战争可能使人类灭绝，因而不能担保动用核武器没有这种后果。要确实排除使用核武器，既须排除动用氢弹的战争，又须依决议的判断排除世界大战。只要还容许世界大战，就不能保证不用核武器。

**范围**　E 只列尚未排除的可能情形。氢弹是核武器的一种。正文把灭绝的风险联系到氢弹战争，决议说到世界大战会用核武器。两处所说的战争范围各依原文。
