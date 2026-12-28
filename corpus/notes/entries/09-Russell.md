# 罗素　逐条核读

[著述与体系](../../systems/Russell.md) · [总目](../README.md) · [数据](../readings/09-Russell.jsonl)

每组先列原典位置和本段的论证。编号下是按公式所作的中文回译，末段交代取值、所加的假设或被省略的步骤。编号沿用主库行号或分章号，按段落关系排列。同组条目可合读。原文短语用来定位，释义中的符号和条件可从 Lean 声明回查。

## 进列中的加法递推

[第一章，1920 年第二版第 5–6 页。皮亚诺 1898 年 P011，1908 年第二部第 32 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=18>)

> Similarly we can define the product

罗素先列出数、零、后继和五条原始命题。他以归纳说明从零逐次取后继能包含每个数。第 6 页给定 m，把 m＋0 定为 m，把 m＋(n＋1) 定为 m＋n 的后继，随后说积也可以照样定义。这里以自然数标出进列中的位置，再把下标的运算送回进列，补证存在与唯一。

### 2359

概念与条件　[`plusRec`](../../PhilosophyLean/FregeRussellBooks.lean#L1826)

任取进列中两个数 m、n，m 加首项等于 m。m 加上 n 的后继，等于先求 m 与 n 的和再进一项。

~~~text
∀(A : 𝒰[u]) (H : Arithmetic(A)) (m, n : Subtype(numbers(H))) . plus(H, m, origin(H)) = m ∧ plus(H, m, advance(H, n)) = advance(H, plus(H, m, n))
~~~

**范围**　首项在该进列担当零。加法只在数的子类型上定义，用给定运算验式子。

### 2360

推论　[`timesRec`](../../PhilosophyLean/FregeRussellBooks.lean#L1834)

m 乘首项得首项，m 乘 n 的后继得先算 m 乘 n 再加 m。

~~~text
∀(A : 𝒰[u]) (H : Arithmetic(A)) (m, n : Subtype(numbers(H))) . times(H, m, origin(H)) = origin(H) ∧ times(H, m, advance(H, n)) = plus(H, times(H, m, n), m)
~~~

**范围**　先有加法，因而末项 m 加在哪边说得清楚。罗素只示意照样定义。

### 2361

推论　[`uniqueOperations`](../../PhilosophyLean/FregeRussellBooks.lean#L1855)

给同一进列任意两个二元运算。若第一个满足两条加法式，第二个满足借用第一个的两条乘法式，则分别就是上面构造的加、乘。

~~~text
∀(A : 𝒰[u]) (H : Arithmetic(A)) (a, b : Subtype(numbers(H)) → Subtype(numbers(H)) → Subtype(numbers(H))) . (∀(m : Subtype(numbers(H))) . a(m, origin(H)) = m) ⟶ (∀(m, n : Subtype(numbers(H))) . a(m, advance(H, n)) = advance(H, a(m, n))) ⟶ (∀(m : Subtype(numbers(H))) . b(m, origin(H)) = origin(H)) ⟶ (∀(m, n : Subtype(numbers(H))) . b(m, advance(H, n)) = a(b(m, n), m)) ⟶ a = plus(H) ∧ b = times(H)
~~~

**范围**　先证加法唯一再换掉乘法递推所用的加法。两者都按右边数的索引归纳。

## 一至 n 的下标与加法

[第一章第 6 页，对读弗雷格《算术基础》§6](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=18>)

> the successor of 0

单取进列中的正整数，给一标零，给二标一，依次下去。若第二个下标为零，实际加的是一，结果的下标应当比第一个下标大一。把这一条件同右项的递推合起来，可以检验《算术基础》§6 讨论的加法规定。

### 2362

推论　[`positiveTransport`](../../PhilosophyLean/FregeRussellBooks.lean#L2164)

任给带加法的进列和下标运算 f，用 s 表示标准映射。对一切自然数 a、b，都有 s(f(a,b)+1)=s(a+1)+s(b+1)，当且仅当总有 f(a,b+1)=f(a,b)+1 和 f(a,0)=a+1。

~~~text
∀(A : 𝒰[u]) (H : Arithmetic(A)) (f : ℕ → ℕ → ℕ) . (∀(a, b : ℕ) . map(standard(H), f(a, b) + 1) = plus(H, map(standard(H), a + 1), map(standard(H), b + 1))) ↔ rightStep(f) ∧ (∀(a : ℕ) . f(a, 0) = a + 1)
~~~

**范围**　这里的 0 对应数一。只有沿右边递推还可以有别的首项约定，见弗雷格条目中取不同起值的例子。

### 2363

推论　[`positiveUnique`](../../PhilosophyLean/FregeRussellBooks.lean#L2194)

任给一套进列算术，存在一个二元下标运算 f。任给运算 g，它与 f 相同，当且仅当对所有下标 a、b，标准列中编号 g(a,b) 加一所指的项，等于编号 a 加一、b 加一所指两项在这套算术中的和。

~~~text
∀(A : 𝒰[u]) (H : Arithmetic(A)) . ∃(f : ℕ → ℕ → ℕ) . ∀(g : ℕ → ℕ → ℕ) . (∀(a, b : ℕ) . map(standard(H), g(a, b) + 1) = plus(H, map(standard(H), a + 1), map(standard(H), b + 1))) ↔ g = f
~~~

**范围**　下标从零起，映到正的一段时把输入和输出下标都加一。唯一性是在进列算术给定后说的。

## 用进列解释数、零与后继

[第一章第 7–10 页，参见皮亚诺 1898 年第二卷 §2 第 2 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=20>)

> every progression verifies Peano's five axioms

罗素把一列互异的项全体叫作数，第一项叫作零，紧跟在每项后面的那项叫作它的后继。他又说，凡满足五条的系列都是进列。把五条用作进列的定义之后，他在第 8–10 页接着讨论算术的应用和这类系列的存在。

### 2364

推论　[`sequenceTerms`](../../PhilosophyLean/FregeRussellBooks.lean#L1900)

任给一条以自然数编号且无重复的序列，按这办法得到的算术系统从头走 n 步恰得原来的第 n 项。

~~~text
∀(A : 𝒰[u]) (x : ℕ → A) . ∀(inj : Prf(∀(i, j : ℕ) . x(i) = x(j) ⟶ i = j)) . ∀(n : ℕ) . term(ofSequence(x, inj), n) = x(n)
~~~

**范围**　定理逐项说的是构造恢复原列。五条的证明在所调用的 ofSequence 中。像外怎样取后继不影响这次恢复。

### 2365

推论　[`existsIffSequence`](../../PhilosophyLean/FregeRussellBooks.lean#L1911)

背景域 D 上能给出一个满足五条的系统，恰当能把自然数无重复地排入 D。

~~~text
∀(D : 𝒰[u]) . Nonempty(Arithmetic(D)) ↔ (∃(x : ℕ → D) . ∀(i, j : ℕ) . x(i) = x(j) ⟶ i = j)
~~~

**范围**　数域可只占 D 的一部分。一列也未给时，双向条件仍未担保存在，更未指定日常计数的对象。

**相关校读证明**　[Russell.Peano.inductionScope](../companion/Russell.md#s1) · [Russell.Peano.omitZero](../companion/Russell.md#s2) · [Russell.Peano.missingThree](../companion/Russell.md#s3) · [Russell.Peano.addedCopy](../companion/Russell.md#s4) · [Russell.Peano.repeats](../companion/Russell.md#s5) · [Russell.Peano.clock](../companion/Russell.md#s6) · [Russell.Peano.skipOne](../companion/Russell.md#s7) · [Russell.Peano.half](../companion/Russell.md#s8) · [Russell.Peano.omittedClass](../companion/Russell.md#s9) · [Russell.Peano.mustBeEmpty](../companion/Russell.md#s10) · [Russell.Peano.shortList](../companion/Russell.md#s11) · [Russell.Peano.stepTwo](../companion/Russell.md#s12) · [Russell.Peano.dropOne](../companion/Russell.md#s13) · [Russell.Peano.many](../companion/Russell.md#s14)

## 与给定类相似的全体类

[第二章第 18–19 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=30>)

> the class of all those collections that are similar to it

罗素先规定给定类的数。凡能同它一一配尽的类合在一起，组成这个数。若两个这样得到的数有共同成员，任一边所收的各类都可经这个共同成员同另一边所收的各类配尽。

### 2366

推论　[`overlapIsEquality`](../../PhilosophyLean/FregeRussellBooks.lean#L602)

若两个束各自是某个类的数，又有共同成员类，那两个束相等。

~~~text
∀(A : 𝒰[u]) (m, n : Bundle(A)) . IsNumber(m) ⟶ IsNumber(n) ⟶ (∃(F : A → Prop) . m(F) ∧ n(F)) ⟶ m = n
~~~

**范围**　同一背景域中比较外延。只知两束相交、没有前两个数的条件，不能这样认同。

## 列举与按性质规定一个类

[第二章第 12–14 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=25>)

> beings who only live for a finite time

第 12–13 页先谈伦敦居民。用什么性质把一个人算作伦敦居民，同逐名开列居民是两种给出类的办法。罗素说，寿命有限的人不能把自然数写尽，终须用「等等」。下条只取已经写成的有限名单，找出它漏掉的数。

### 2367

推论　[`finiteListMisses`](../../PhilosophyLean/FregeRussellBooks.lean#L1929)

任给写完的自然数表，总有一个自然数大于表内每一项。

~~~text
∀(l : List(ℕ)) . ∃(n : ℕ) . ∀(m : ℕ) . m ∈ l ⟶ m < n
~~~

**范围**　约定成品是有限列表。连空表也可。没有从寿命的长短独立推出可完成的操作次数。

## 夫妻的配对与计数

[第二章第 15–17 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=28>)

> correlates husbands with wives

罗素设想各地都实行一夫一妻制。每位丈夫有且只有一位妻子，每位妻子也有且只有一位丈夫，因而不用先查人数就能知道丈夫与妻子一样多。数十件物品时，十件物品同用过的一至十也这样一一配对。罗素据此说明计数已经用到了相似关系。

### 2368

概念与条件　[`similarByDomains`](../../PhilosophyLean/FregeRussellBooks.lean#L1943)

两类等数，当且仅当存在一个关系，在两个方向都单值，且域恰为第一类，逆域恰为第二类。

~~~text
∀(A : 𝒰[u]) (F, G : A → Prop) . Equinumerous(F, G) ↔ (∃(R : A → A → Prop) . OneMany(R) ∧ OneMany(λ(y, x : A) . R(x, y)) ∧ (∀(x : A) . F(x) ↔ (∃(y : A) . R(x, y))) ∧ (∀(y : A) . G(y) ↔ (∃(x : A) . R(x, y))))
~~~

**范围**　单值只说至多一个。两个域的等式既使双方每项都出现，又排除类外的项。

### 2369

推论　[`countedCollection`](../../PhilosophyLean/FregeRussellBooks.lean#L2130)

用互异标签表示一至 n。被数的类 F 与用到的标签类能一一配尽，当且仅当 F 的数等于从零取 n 次后继所得的数。

~~~text
∀(A : 𝒰[u]) (n : ℕ) (tag : Fin(n) → A) (F : A → Prop) . (∀(i,j : Fin(n)) . tag(i) = tag(j) ⟶ i = j) ⟶ (Equinumerous(F,usedLabels(tag)) ↔ numberExtension(F) = numeral(A,n))
~~~

**范围**　第 17 页以数到十为例。这里只假定当次用到的标签互异。取 n 为零时，标签类和与它等数的类都为空。

## 一个类的数和数的一般定义

[第二章第 18–19 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=31>)

> A number is anything which is the number of some class

给定一个类，能与它一一配尽的各类总包括它自己。罗素继而说，凡是某个类的数就是数。把前一段「内部各类互似、外面没有一类同里面任一类相似」的说法写成条件时，这个至少有一个成员的要求也须写明。

### 2370

概念与条件　[`numberByBundle`](../../PhilosophyLean/FregeRussellBooks.lean#L1980)

一个类束是数，当且仅当它有成员，其中任两类等数，且凡与任一成员等数的类都入束。

~~~text
∀(A : 𝒰[u]) (b : Bundle(A)) . IsNumber(b) ↔ (∃(F : A → Prop) . b(F)) ∧ (∀(F, G : A → Prop) . b(F) ⟶ b(G) ⟶ Equinumerous(F, G)) ∧ (∀(F, G : A → Prop) . b(F) ⟶ Equinumerous(G, F) ⟶ b(G))
~~~

**范围**　最后两项让空束也能通过。第一项排除空束，仍容许唯一成员是空类的零。

## 零的后裔与逐次可达

[第三章第 21–23 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=34>)

> the posterity of 0

第 22 页将自然数规定为零对于直接前项关系的后裔。罗素说，平常讲的「从一项到下一项逐次到达」还含混，拿它同已经精确定义的后裔相比较，不能说已有精确的证明。这里先将逐次到达解释为自然数次迭代，再证明它同后裔条件等价。

### 2371

概念与条件　[`posterityReach`](../../PhilosophyLean/FregeRussellBooks.lean#L617)

给任意起点 z 和后继函数 s，x 在 z 的后裔中，恰当 x 就是 z 或从 z 按 s 的关系严格跟随而至。

~~~text
∀(A : 𝒰[u]) (z : A) (s : A → A) (x : A) . Posterity(z, s, x) ↔ Reach(λ(a, b : A) . s(a) = b, z, x)
~~~

**范围**　用弗雷格式严格跟随再补起点。这里不要求有序、无环、单射。

### 2374

推论　[`posteritySteps`](../../PhilosophyLean/FregeRussellBooks.lean#L2015)

x 有 z 的每个能传给 s 后继的性质，恰当某个自然数 i 使从 z 迭代 s 共 i 步得 x。

~~~text
∀(A : 𝒰[u]) (z : A) (s : A → A) (x : A) . Posterity(z, s, x) ↔ (∃(i : ℕ) . walk(z, s, i) = x)
~~~

**范围**　步数在 Lean 中先行给定，零步也计。若拿来当原书最初对有限数的定义便会绕圈。

## 增添一项和从所得的类中取回一项

[第三章第 23–24 页，参第十三章第 132 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=35>)

> any term not belonging to the class

第 23–24 页以原类外尚有一项可添来说明后继。第 132 页将后继写成一族类，每个类都含有这样一个成员，取走它以后所余的类属于原数。后一规定在没有任何合式的类时也给出一个类族。

### 2372

推论　[`incrementRealized`](../../PhilosophyLean/FregeRussellBooks.lean#L650)

若 a 不属于 F，则对 F 的数作这项递增，所得正是 F 添 a 后的数。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) (a : A) . ¬F(a) ⟶ increment(numberExtension(F)) = numberExtension(plusPoint(F, a))
~~~

**范围**　验证删项构造符合原文的加项例。类外无物可添的情形要另查。

## 小于一千与不小于一千

[第三章第 21 页，另见校订本附表此页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=33>)

> all that are less than 1000

1920 年本第 21 页把小于一千列在遗传性质的例子中。校订本据手稿补回 not，读作不小于一千。这里检验印本的界限。补证另查补字后的例子，并将「凡有这性质的数都把它传给后继」推广到后面的全段。

### 2373

校读　[`hereditaryChecks`](../../PhilosophyLean/FregeRussellBooks.lean#L2002)

小于一千不对后继封闭。处处为假的性质却对后继封闭，且不包含任何整条尾段。

~~~text
¬(∀(n : ℕ) . n < 1000 ⟶ n + 1 < 1000) ∧ (∀(x : ℕ) . ⊥ ⟶ ⊥) ∧ ¬(∃(k : ℕ) . ∀(n : ℕ) . k ≤ n ⟶ ⊥)
~~~

**范围**　前一项用九百九十九。后一项指出从遗传推出包含一条尾段还需要实例。反方向见补证中的零与一百。

**相关校读证明**　[Russell.Heredity.emended](../companion/Russell.md#s15) · [Russell.Heredity.loose](../companion/Russell.md#s16) · [Russell.Heredity.tails](../companion/Russell.md#s17)

## 十个个体和十的后继

[第三章第 24 页。兼读第十三章第 132–133 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=36>)

> the number 11 would be the null-class

罗素在第三章设世界上恰有十个个体。找不到有十一项的类，也找不到有十二项的类，十一和十二作为类族都为空。这样，十与十一虽然有别，后继却相同。第十三章用九个个体重述这种情形。

### 2375

例证　[`tenIndividuals`](../../PhilosophyLean/FregeRussellBooks.lean#L2029)

在十元域中，第十次递增所得不同于第十一次。第十一次与第十二次所得相同，且第十一次所得已不是任何类的数。

~~~text
numeral(Fin(10), 10) ≠ numeral(Fin(10), 11) ∧ numeral(Fin(10), 11) = numeral(Fin(10), 12) ∧ ¬IsNumber(numeral(Fin(10), 11))
~~~

**范围**　都从零开始。等式把表示十一、十二的两个空束认同。若限于第二章定义的数，还须说明后继在这个域里是否总能给出数。

## 起点在关系域内的条件

[第三章第 25–26 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=37>)

> provided x is a term

罗素把遗传性推广到关系 R。若 x 的每一种 R 遗传性质都属于 y，并且 x 确实出现在 R 的某一端，就说 x 是 y 的 R 祖先。只取前一条件时，任何 x 都会是它自己的祖先，连从未在 R 中出现的项也包括在内。

### 2376

概念与条件　[`ancestorReach`](../../PhilosophyLean/FregeRussellBooks.lean#L2042)

x 是 y 的 R 祖先，恰当 x 在 R 的关系域内，且 x＝y 或 y 严格跟随 x。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y : A) . ancestorOf(R, x, y) ↔ inField(R, x) ∧ Reach(R, x, y)
~~~

**范围**　只对 x 明列关系域要求。二者相等时一并满足，严格跟随时 y 自有入边。

## 负八分之一与正八分之一之间的省略号

[第三章第 26 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=38>)

> the number of intermediaries should be finite

第 26 页从负一开始，负分数逐项折半，正分数按加倍的次序排在后面。负分数没有末项，正分数没有首项。下条用分母的幂次记录位置，检验「为负」这一性质怎样沿紧邻关系传下去。

### 2377

例证　[`eighthsSeparated`](../../PhilosophyLean/FregeRussellBooks.lean#L2144)

负八分之一与正八分之一都在一步关系的域中，前者并非后者的祖先。

~~~text
inField(dyadicStep, ⟨false, 3⟩) ∧ inField(dyadicStep, ⟨true, 3⟩) ∧ ¬ancestorOf(dyadicStep, ⟨false, 3⟩, ⟨true, 3⟩)
~~~

**范围**　负号是沿一步关系保持的条件。电子本首项漏号的后果另见合并两个一的补证。

**相关校读证明**　[Russell.Dyadic.reversePrint](../companion/Russell.md#s18) · [Russell.Dyadic.sameAnswer](../companion/Russell.md#s19) · [Russell.Dyadic.changedConverse](../companion/Russell.md#s20)

## 冲力沿货车各节的传递

[第三章第 27–28 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=40>)

> every truck would begin to move

罗素在第 28 页描写机车开动时，冲力如何一节一节向后传。列车即使长到按归纳数逐节编号，只要机车一直拉，每一节也终会动起来。此时更后面仍有未动的车厢。下面把相邻两节启动之间的时差按整拍计。

### 2378

例证　[`trucksInMotion`](../../PhilosophyLean/FregeRussellBooks.lean#L2059)

各节车厢的启动时刻按自然数计，后一节总比前一节启动得晚。任取一节，总有一刻它和它以前的车厢都已启动。在任一时刻又都还有未启动的车厢。

~~~text
∀(start : ℕ → ℕ) . (∀(i : ℕ) . start(i) < start(i + 1)) ⟶ (∀(i : ℕ) . ∃(t : ℕ) . ∀(j : ℕ) . j ≤ i ⟶ start(j) ≤ t) ∧ (∀(t : ℕ) . ∃(j : ℕ) . t < start(j))
~~~

**范围**　假定机车持续牵引，每节都有启动时刻。相邻两节至少隔一拍，间隔可以不等。这项离散时间条件用于证明启动时刻没有共同的上界。

## 自然数的小于关系

[第四章第 29–30、34–35 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=47>)

> every hereditary property possessed by the successor

归纳数 m 小于 n，依第 35 页的定义，指 m 的后继所具有的每个遗传性质 n 都有。罗素在前几页已经列出成序关系的条件。这里检验从后继得到的小于关系满足非自返性、传递性和任两异项可比这三条。

### 2379

概念与条件　[`magnitudePlace`](../../PhilosophyLean/FregeRussellBooks.lean#L2513)

对任一满足五条的系统，按遗传性质规定的 x 小于 y，恰当 x 的项号严格小于 y 的项号。

~~~text
∀(A : 𝒰[u]) (H : Arithmetic(A)) (x, y : Subtype(numbers(H))) . magnitude(H, x, y) ↔ place(H, x) < place(H, y)
~~~

**范围**　项号来自进列到自然数的逆映射。以 x 的后继起算排除 x 自己。

### 2380

推论　[`naturalSerial`](../../PhilosophyLean/FregeRussellBooks.lean#L2540)

这一定义的大小关系使进列上所有数成严格全序。

~~~text
∀(A : 𝒰[u]) (H : Arithmetic(A)) . Serial(magnitude(H))
~~~

**范围**　与普通自然数的比较靠上一等价。不以一次紧接的后继关系充当传递关系。

## 同一列数按先奇后偶重排

[第四章第 29–30 页及第 34 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=42>)

> first all the odd numbers

自然数最容易依大小想到，若保持每组内部照旧，却把奇数组整体放到偶数组之前，仍然得到同一批项的一种排列。第九章的另一个例子从一开始，此处有零。

### 2381

推论　[`oddSerial`](../../PhilosophyLean/FregeRussellBooks.lean#L2556)

任一进列，按零起项号的奇偶使奇项先、偶项后，也得严格全序。

~~~text
∀(A : 𝒰[u]) (H : Arithmetic(A)) . Serial(oddsFirst(H))
~~~

**范围**　原来的项未必是普通自然数，故奇偶取决于它在进列里的位置。

### 2382

推论　[`sameFieldReverse`](../../PhilosophyLean/FregeRussellBooks.lean#L2567)

每个数都在这两种关系的实际域内。有两项在两序中先后相反，因此两个关系不同。

~~~text
∀(A : 𝒰[u]) (H : Arithmetic(A)) . (∀(x : Subtype(numbers(H))) . inField(magnitude(H), x) ∧ inField(oddsFirst(H), x)) ∧ (∃(x, y : Subtype(numbers(H))) . magnitude(H, x, y) ∧ oddsFirst(H, y, x)) ∧ magnitude(H) ≠ oddsFirst(H)
~~~

**范围**　零与它的后继就能区分两序。说系列的域相同还未说哪个关系在排序。

### 2383

推论　[`gapAtZero`](../../PhilosophyLean/FregeRussellBooks.lean#L2586)

奇数全在前时，零前有项。对任一零前项，其后与零前还能插一项。

~~~text
∀(A : 𝒰[u]) (H : Arithmetic(A)) . (∃(x : Subtype(numbers(H))) . oddsFirst(H, x, origin(H))) ∧ (∀(x : Subtype(numbers(H))) . oddsFirst(H, x, origin(H)) ⟶ (∃(y : Subtype(numbers(H))) . oddsFirst(H, x, y) ∧ oddsFirst(H, y, origin(H))))
~~~

**范围**　零无紧前项，整条序仍含有相邻项。这里没说形成了没有界项的分割。

## 把关系接两次

[第四章第 32–34 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=45>)

> whose square is an aliorelative

R 的平方以一个中介接上两次 R。罗素用它辨明一条边的逆向也成立、存在自环、存在两步回路这几件事怎样联系。

### 2384

概念与条件　[`asymmetricSquare`](../../PhilosophyLean/FregeRussellBooks.lean#L721)

R 的每一条边都没有反向边，当且仅当 R 的平方绝不从某点回到本身。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . (∀(x, y : A) . R(x, y) ⟶ ¬R(y, x)) ↔ (∀(x : A) . ¬square(R, x, x))
~~~

**范围**　中介可以就是原点。因此左边也排除自环。「不对称」在此取全称条件。

### 2385

概念与条件　[`squareTest`](../../PhilosophyLean/FregeRussellBooks.lean#L2602)

R 非自返且传递，恰当凡能由两步接到的端点都已有一步边，且首尾有别。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . (∀(x : A) . ¬R(x, x)) ∧ (∀(x, y, z : A) . R(x, y) ⟶ R(y, z) ⟶ R(x, z)) ↔ (∀(x, z : A) . square(R, x, z) ⟶ R(x, z) ∧ x ≠ z)
~~~

**范围**　要求原关系包含平方。并未要求每条边都能拆成两步。

### 2386

例证　[`independent`](../../PhilosophyLean/FregeRussellBooks.lean#L2615)

两条互不相通的自然数支系给出非自返、传递且每个点都入域的关系，却不成严格全序。自然数上的不大于关系传递且异项可比，不成严格全序。不等关系非自返且异项可比，也不成严格全序。

~~~text
((∀(x : 𝔹 × ℕ) . ¬branches(x, x)) ∧ (∀(x, y, z : 𝔹 × ℕ) . branches(x, y) ⟶ branches(y, z) ⟶ branches(x, z)) ∧ (∀(x : 𝔹 × ℕ) . inField(branches, x)) ∧ ¬Serial(branches)) ∧ ((∀(x, y, z : ℕ) . x ≤ y ⟶ y ≤ z ⟶ x ≤ z) ∧ (∀(x, y : ℕ) . x ≠ y ⟶ x ≤ y ∨ y ≤ x) ∧ ¬Serial(λ(x, y : ℕ) . x ≤ y)) ∧ (∀(x : ℕ) . ¬(x ≠ x)) ∧ (∀(x, y : ℕ) . x ≠ y ⟶ x ≠ y ∨ y ≠ x) ∧ ¬Serial(λ(x, y : ℕ) . x ≠ y)
~~~

**范围**　依次缺连通、非自返、传递。第一个例子中每点本来就有边，故缺比较不能归咎于把域外点算入。

## 圆桌上十二人的左邻

[第四章第 35–37 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=49>)

> twelve steps bring us back

第 36–37 页说，在十二人围坐的圆桌上，左邻总是另一人，连走十二步却会回到原座。这样得到的严格祖先关系把每个人也同他自己关联起来。下列两项推演取罗素接着讨论的范围，分别检查一个起点的后裔，以及这个起点连同两个方向上可达的项。

### 2387

推论　[`ancestralOrder`](../../PhilosophyLean/FregeRussellBooks.lean#L2640)

若从每项出发至多有一条 R 边，在 a 及从它可达的项上，严格跟随成全序恰当其中没有一点能经正步数回到自身。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (a : A) . (∀(x, y, z : A) . R(x, y) ⟶ R(x, z) ⟶ y = z) ⟶ (Serial(onPosterity(R, a)) ↔ (∀(x : A) . Reach(R, a, x) ⟶ ¬Follows(R, x, x)))
~~~

**范围**　只在指定部分排环。不要求每项都有下一项，也不限制多少项能合到一点。

### 2388

推论　[`bothSides`](../../PhilosophyLean/FregeRussellBooks.lean#L3396)

若 R 两向都单值，改取 a 及从它往两向各自可达的项，按原方向的严格跟随成全序也等价于这一范围内没有正步回路。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (a : A) . Pairing(R) ⟶ (Serial(through(R, a)) ↔ (∀(x : A) . around(R, a, x) ⟶ ¬Follows(R, x, x)))
~~~

**范围**　两侧是向前或向后，未任意交替。这里容许 a 孤立时的单点序。第三章的祖先定义另要求起点在实际域中。

## 分数次序中没有紧邻项

[第四章第 37–38 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=49>)

> a pair of consecutive fractions

两个相异分数之间总还有分数。这样一来，便无法从一项逐次移往它的紧邻来取得分数的次序。罗素以此说明直接以传递关系规定次序的用处。

### 2389

推论　[`denseFailure`](../../PhilosophyLean/FregeRussellBooks.lean#L2665)

若每条 R 边的两端间都有中间项，沿 R 的紧接关系就没有任何严格跟随。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . (∀(x, y : A) . R(x, y) ⟶ (∃(z : A) . R(x, z) ∧ R(z, y))) ⟶ (∀(x, y : A) . ¬Follows(consecutive(R), x, y))
~~~

**范围**　不必预设 R 已经成序。只有紧接生成的路断了，原来的 R 边并未被否定。

## 在线上分成五处

[第四章第 39 页第 1–4、6、7 条及第 40 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=51>)

> from left to right

记 B(a,x,b) 为 x 在 a、b 之间。两点相异时，取 a 左、a、开段、b、b 右五区。以下 SixLaws 先抽出原书七条的 1–4、6、7。第 5 条单列，作用随后再查。

### 2390

推论　[`clash`](../../PhilosophyLean/FregeRussellBooks.lean#L2685)

在六条下，x 在 a 和 y 之间与 y 在 a 和 x 之间不能并存。

~~~text
∀(A : 𝒰[u]) (B : A → A → A → Prop) (a, x, y : A) . SixLaws(B) ⟶ B(a, x, y) ⟶ B(a, y, x) ⟶ ⊥
~~~

**范围**　嵌套两段再交换端点就会让中项同一端相等。

### 2391

推论　[`uniqueRegion`](../../PhilosophyLean/FregeRussellBooks.lean#L2698)

若居间关系满足六律，a、b 相异，点 x 同时在第 i 区和第 j 区，则 i＝j。

~~~text
∀(A : 𝒰[u]) (B : A → A → A → Prop) (a, b, x : A) . SixLaws(B) ⟶ a ≠ b ⟶ (∀(i, j : ℕ) . Zone(B, a, b, x, i) ⟶ Zone(B, a, b, x, j) ⟶ i = j)
~~~

**范围**　是至多一区。线外点可以不入任何区。作为直线点的子类型才要求入某一区。

### 2392

推论　[`middleCompare`](../../PhilosophyLean/FregeRussellBooks.lean#L2744)

假定居间关系满足六律。若相异的 x、y 都在 a、b 之间，则 y 在 x 和 b 之间或 x 在 y 和 b 之间。

~~~text
∀(A : 𝒰[u]) (B : A → A → A → Prop) (a, b, x, y : A) . SixLaws(B) ⟶ B(a, x, b) ⟶ B(a, y, b) ⟶ x ≠ y ⟶ B(x, y, b) ∨ B(y, x, b)
~~~

**范围**　两种位置都以 b 为端。第 6 条原文给的两种方向所用端点不同，需要再推一步。

**相关校读证明**　[Russell.Line.tighten](../companion/Russell.md#s21)

### 2393

推论　[`localCompare`](../../PhilosophyLean/FregeRussellBooks.lean#L2754)

设居间关系满足六律。若相异的 x、y 在同一区内，按该区的比较法，或 x 在 y 左边，或 y 在 x 左边。

~~~text
∀(A : 𝒰[u]) (B : A → A → A → Prop) (a, b, x, y : A) . SixLaws(B) ⟶ (∀(i : ℕ) . Zone(B, a, b, x, i) ⟶ Zone(B, a, b, y, i) ⟶ x ≠ y ⟶ localLeft(B, a, b, i, x, y) ∨ localLeft(B, a, b, i, y, x))
~~~

**范围**　在 a、b 所在的单点区没有这样的异点。外侧两区比较所据端点不同。

### 2394

推论　[`localTrans`](../../PhilosophyLean/FregeRussellBooks.lean#L2771)

假定居间关系满足六律。给定两个基准点 a、b，任取区号 i，若 x 在第 i 区，按第 i 区的比较法 x 先于 y 且 y 先于 z，则依此法 x 先于 z。

~~~text
∀(A : 𝒰[u]) (B : A → A → A → Prop) (a, b, x, y, z : A) . SixLaws(B) ⟶ (∀(i : ℕ) . Zone(B, a, b, x, i) ⟶ localLeft(B, a, b, i, x, y) ⟶ localLeft(B, a, b, i, y, z) ⟶ localLeft(B, a, b, i, x, z))
~~~

**范围**　定理在 x 上列了区域条件。y 和 z 只受相应的比较条件限制。

## 线上各区的先后

[第四章第 39 页末至第 40 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=52>)

> purely formal properties

罗素先指定 a 在 b 左边，逐种规定何时说 x 在 y 左边。这里将跨区情形合写成区号的大小，再对处于两基准点之间的区域检验，新序中在 a 之后且在 b 之前的点恰是原来介于 a、b 的点。

### 2395

推论　[`lineSerial`](../../PhilosophyLean/FregeRussellBooks.lean#L2794)

有六条且 a≠b，按此划出的直线点在「左于」下成严格全序。

~~~text
∀(A : 𝒰[u]) (B : A → A → A → Prop) (a, b : A) . SixLaws(B) ⟶ a ≠ b ⟶ Serial(leftOf(B, a, b))
~~~

**范围**　这是原书七条充分性中的一个加强。没用一般的空间直觉，也无须每区都有点。圆周补证用此结论定向。

**相关校读证明**　[Russell.Circle.Laws.rot](../companion/Russell.md#s31) · [Russell.Circle.Laws.back](../companion/Russell.md#s32) · [Russell.Circle.Laws.half](../companion/Russell.md#s33) · [Russell.Circle.Laws.near](../companion/Russell.md#s34) · [Russell.Circle.Laws.omit](../companion/Russell.md#s35) · [Russell.Circle.three](../companion/Russell.md#s36) · [Russell.Circle.openAt](../companion/Russell.md#s37) · [Russell.Circle.rotate](../companion/Russell.md#s38) · [Russell.Circle.earliest](../companion/Russell.md#s39) · [Russell.Circle.fromFront](../companion/Russell.md#s40) · [Russell.Circle.exactOn](../companion/Russell.md#s41) · [Russell.Circle.covers](../companion/Russell.md#s42) · [Russell.Circle.faithful](../companion/Russell.md#s43) · [Russell.Circle.ordered](../companion/Russell.md#s44) · [Russell.Circle.recover](../companion/Russell.md#s45) · [Russell.Circle.coincident](../companion/Russell.md#s46) · [Russell.Circle.together](../companion/Russell.md#s47) · [Russell.Circle.onward](../companion/Russell.md#s48) · [Russell.Circle.cannot](../companion/Russell.md#s49) · [Russell.Circle.oneWay](../companion/Russell.md#s50) · [Russell.Circle.eitherWay](../companion/Russell.md#s51) · [Russell.Circle.produces](../companion/Russell.md#s52) · [Russell.Circle.letterOrder](../companion/Russell.md#s53) · [Russell.Circle.reversed](../companion/Russell.md#s54) · [Russell.Circle.journey](../companion/Russell.md#s55)

### 2396

推论　[`anchorCondition`](../../PhilosophyLean/FregeRussellBooks.lean#L2881)

在六条下，该左于关系成严格全序恰当 a、b 相异。

~~~text
∀(A : 𝒰[u]) (B : A → A → A → Prop) (a, b : A) . SixLaws(B) ⟶ (Serial(leftOf(B, a, b)) ↔ a ≠ b)
~~~

**范围**　若起始两点重合仍保留两个区号，「a 在 b 前」便成了自己在自己前。必要性依所选编码。

### 2397

推论　[`fullLine`](../../PhilosophyLean/FregeRussellBooks.lean#L2838)

六条且 a≠b 时，每个线上点都出现在「左于」的某一端。

~~~text
∀(A : 𝒰[u]) (B : A → A → A → Prop) (a, b : A) . SixLaws(B) ⟶ a ≠ b ⟶ (∀(x : Subtype(line(B, a, b))) . inField(leftOf(B, a, b), x))
~~~

**范围**　定义线时只要求在五区之一。这一步再证明没有孤立的线上点。

### 2398

推论　[`recoveredMiddle`](../../PhilosophyLean/FregeRussellBooks.lean#L2848)

若居间关系 B 满足六条律，且 a 与 b 不同，则对这条线上任一点，按新序它在 a 后且在 b 前，当且仅当按原关系 B 它介于 a、b 之间。

~~~text
∀(A : 𝒰[u]) (B : A → A → A → Prop) (a, b : A) . SixLaws(B) ⟶ a ≠ b ⟶ (∀(x : Subtype(line(B, a, b))) . leftOf(B, a, b, anchorA(B, a, b), x) ∧ leftOf(B, a, b, x, anchorB(B, a, b)) ↔ B(a, val(x), b))
~~~

**范围**　只收回这两个起始点之间的开段。任意三点的加强需第 5 条，见补证。

**相关校读证明**　[Russell.Line.relativeTo](../companion/Russell.md#s27) · [Russell.Line.orderedTriple](../companion/Russell.md#s28) · [Russell.Line.recoverAll](../companion/Russell.md#s29)

## 介于关系的第五条与两端的更换

[第四章第 39 页第 5 条，兼看皮亚诺 1894 年第 60–61 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=51>)

> b is between x and y

七条中的第五条把相邻而重叠的两次介于判断连起来。单看区号也能排出先后，换用两个外点为端点时，原三项关系中的判断却还要靠这条条件来传递。

### 2399

推论　[`outerSpan`](../../PhilosophyLean/FregeRussellBooks.lean#L2875)

在全七条下，若 a 在 b 与 x 之间，b 在 a 与 y 之间，则 a、b 都在 x 和 y 之间。

~~~text
∀(A : 𝒰[u]) (B : A → A → A → Prop) (a, b, x, y : A) . BetweenLaws(B) ⟶ B(b, a, x) ⟶ B(a, b, y) ⟶ B(x, a, y) ∧ B(x, b, y)
~~~

**范围**　两个结论分别传递一次，须照顾原式的方向。

**相关校读证明**　[Russell.Line.splice](../companion/Russell.md#s22)

### 2400

概念与条件　[`outerSpanCriterion`](../../PhilosophyLean/FregeRussellBooks.lean#L2898)

假定居间关系满足所列六律。它满足完整的七律，当且仅当对任意 a、b、x、y，只要 a 在 b 与 x 之间，b 在 a 与 y 之间，就有 a 和 b 都在 x 与 y 之间。

~~~text
∀(A : 𝒰) (B : A → A → A → Prop) . SixLaws(B) ⟶ (BetweenLaws(B) ↔ (∀(a, b, x, y : A) . B(b, a, x) ⟶ B(a, b, y) ⟶ B(x, a, y) ∧ B(x, b, y)))
~~~

**范围**　反推第 5 条只需用后一项。换成任意三个按序点的要求见 fifthExactly。

**相关校读证明**　[Russell.Line.fifthExactly](../companion/Russell.md#s30)

### 2401

反例　[`changingAnchors`](../../PhilosophyLean/FregeRussellBooks.lean#L2928)

有四点关系，以两内点定线时四点都入线且排成全序。改按两外点定线，第一内点却不入线，七条也未齐备。

~~~text
(∀(x : Site) . line(Sparse, first, second, x)) ∧ Serial(leftOf(Sparse, first, second)) ∧ ¬line(Sparse, west, east, first) ∧ ¬BetweenLaws(Sparse)
~~~

**范围**　只给相邻两组三点和各自的反读。六条另有验证。说明成序本身还不能保证任意换点后定出同一条线。

**相关校读证明**　[Russell.Line.swapAnchors](../companion/Russell.md#s23) · [Russell.Line.shorter](../companion/Russell.md#s24) · [Russell.Line.slide](../companion/Russell.md#s25) · [Russell.Line.anyPair](../companion/Russell.md#s26)

## 从配偶关系取出丈夫对妻子的关系

[第五章第 42–43 页。校订本在 converse 后补 domain](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=55>)

> two mutually exclusive classes

罗素先将配偶关系的正域限于男性，或将逆域限于女性，由此得到丈夫对妻子的关系。一般地，若两类互斥而每对相关项各占一类，就可按第一项所属的类拆开这个对称关系。所得的每一支都不能连续走两步。

### 2402

推论　[`partition`](../../PhilosophyLean/FregeRussellBooks.lean#L3426)

若 R 对称，L、D 互斥且每条边都横跨两类，按起点在 L 或 D 拆开后，两支的并就是原关系，两支互逆，各自都无法连走两步。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (L, D : A → Prop) . (∀(x, y : A) . R(x, y) ⟶ R(y, x)) ⟶ (∀(x : A) . L(x) ⟶ ¬D(x)) ⟶ (∀(x, y : A) . R(x, y) ⟶ L(x) ∧ D(y) ∨ D(x) ∧ L(y)) ⟶ (∀(x, y : A) . R(x, y) ↔ side(R, L, x, y) ∨ side(R, D, x, y)) ∧ (∀(x, y : A) . side(R, L, x, y) ↔ side(R, D, y, x)) ∧ (∀(x, z : A) . ¬square(side(R, L), x, z)) ∧ (∀(x, z : A) . ¬square(side(R, D), x, z))
~~~

**范围**　没有要求每个背景对象都在这两类里。书中例子采用的婚姻约定只在所设情形中适用。

### 2403

推论　[`threeTerms`](../../PhilosophyLean/FregeRussellBooks.lean#L3445)

若有严格全序和三个互异的项，总有两点可沿序连走两步。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . Serial(R) ⟶ (∀(x, y, z : A) . x ≠ y ⟶ x ≠ z ⟶ y ≠ z ⟶ (∃(a, b : A) . square(R, a, b)))
~~~

**范围**　无须预先指出谁在中间。故上一种单支不可能排出三个点的全序。

## 大于、小于和不等

[第五章第 43–44 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=56>)

> there is nothing in this relation

把大于与小于的关系合并，只留下哪些项不等。罗素还谈到形状不同的关系，在第 44 页以形状没有排成单一序列为理由，否认形状不同这个关系能分解为一非对称关系同其逆的并。下面先用一个另给的严格全序定出方向，再考察只保留不等关系时的情形。

### 2404

推论　[`orient`](../../PhilosophyLean/FregeRussellBooks.lean#L3461)

若 S 对称且无自环，另给同一域一个严格全序，就存在一非对称关系 T，使 T 及其逆的并恰为 S。

~~~text
∀(A : 𝒰[u]) (S, R : A → A → Prop) . (∀(a, b : A) . S(a, b) ⟶ S(b, a)) ⟶ (∀(a : A) . ¬S(a, a)) ⟶ Serial(R) ⟶ (∃(T : A → A → Prop) . (∀(x, y : A) . T(x, y) ⟶ ¬T(y, x)) ∧ (∀(x, y : A) . S(x, y) ↔ forget(T, x, y)))
~~~

**范围**　这里加上一个外给的序改变了原段的条件。以所给的序取一半边。未要求 T 自己传递，也未声称形状比较本来就提供这个额外的序。

### 2405

例证　[`lostDirection`](../../PhilosophyLean/FregeRussellBooks.lean#L3473)

同一进列，按大小和按奇项整体在前两序忘去方向后相同，原序不同。

~~~text
∀(A : 𝒰[u]) (H : Arithmetic(A)) . forget(magnitude(H)) = forget(oddsFirst(H)) ∧ magnitude(H) ≠ oddsFirst(H)
~~~

**范围**　比较的是关系本身能否恢复。换序后项仍是原来那些项。

### 2406

反例　[`noPreferredSense`](../../PhilosophyLean/FregeRussellBooks.lean#L3835)

二元域上没有一种非对称定向既合并为不等，又能在每个保持并反映不等的自映射下保持自身。

~~~text
¬(∃(T : 𝔹 → 𝔹 → Prop) . (∀(x, y : 𝔹) . T(x, y) ⟶ ¬T(y, x)) ∧ (∀(x, y : 𝔹) . x ≠ y ↔ forget(T, x, y)) ∧ (∀(f : 𝔹 → 𝔹) . (∀(x, y : 𝔹) . x ≠ y ↔ f(x) ≠ f(y)) ⟶ (∀(x, y : 𝔹) . T(x, y) ⟶ T(f(x), f(y)))))
~~~

**范围**　交换两项便要反向。附加这种不偏向任一名字的要求，才有这里的不可能。

## 类的相似与数的谓词

[第五章第 44 页后半至第 45 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=56>)

> incompatible predicates

第 44 页以类的相似为例。若把一个类的数当作它的谓词，相似的类有相同的数，不相似的类有不同的数。罗素此前用过「不相容的谓词」。这里先按标签的同异检验能表示哪些关系。按没有共同实例来解释不相容时，另见校记中的推演。

### 2407

推论　[`commonPredicate`](../../PhilosophyLean/FregeRussellBooks.lean#L3848)

若 R 对称且传递，x 在其关系域内，则对任意 y，xRy 恰当从 x 和从 y 出发所得到的两个谓词外延相同。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . (∀(x, y : A) . R(x, y) ⟶ R(y, x)) ⟶ (∀(x, y, z : A) . R(x, y) ⟶ R(y, z) ⟶ R(x, z)) ⟶ (∀(x : A) . inField(R, x) ⟶ (∀(y : A) . R(x, y) ↔ R(x) = R(y)))
~~~

**范围**　要让 x 和自己发生关系，用到了它在域内。两个孤立点的空行一样，彼此却未必相关。

### 2408

反例　[`singleDifference`](../../PhilosophyLean/FregeRussellBooks.lean#L3865)

无论标签类型是什么，自然数上总有一对称非自返关系，不能把两项有此关系恰好写作它们的标签不同。

~~~text
∀(B : 𝒰[v]) . ∃(R : ℕ → ℕ → Prop) . (∀(x, y : ℕ) . R(x, y) ⟶ R(y, x)) ∧ (∀(x : ℕ) . ¬R(x, x)) ∧ (∀(label : ℕ → B) . ¬(∀(x, y : ℕ) . R(x, y) ↔ label(x) ≠ label(y)))
~~~

**范围**　仅零与一互相关，二与双方都不相关。若解释成没有共同实例，结论会随实例域而变，见补证 allSymmetric 和 fiveObjects。

**相关校读证明**　[Russell.Predicates.allSymmetric](../companion/Russell.md#s56) · [Russell.Predicates.coverFinite](../companion/Russell.md#s58) · [Russell.Predicates.fiveObjects](../companion/Russell.md#s59)

### 2409

推论　[`labelLimit`](../../PhilosophyLean/FregeRussellBooks.lean#L3487)

若 R 的每条边都不可倒走且至少有一条边，则任意给各项赋标签，既不能用同标签也不能用异标签恰好表示 R。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (R : A → A → Prop) . (∀(a, b : A) . R(a, b) ⟶ ¬R(b, a)) ⟶ (∃(a, b : A) . R(a, b)) ⟶ (∀(label : A → B) . ¬(∀(a, b : A) . R(a, b) ↔ label(a) = label(b)) ∧ ¬(∀(a, b : A) . R(a, b) ↔ label(a) ≠ label(b)))
~~~

**范围**　这两种判断都可倒说。同样的障碍适用于无共同实例。只据此不能排除所有复杂的谓词语言。

**相关校读证明**　[Russell.Predicates.noDirection](../companion/Russell.md#s57)

## 用关系的第二项确定函数值

[第五章第 45–47 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=58>)

> the father of John Stuart Mill

这里的 one-many 写 R(x,y)，从给定 y 最多定出一个 x。罗素把 y 称作变元，x 称作函数的值。至多有一个与已经有一个须分别检查。

### 2410

推论　[`descriptiveFunction`](../../PhilosophyLean/FregeRussellBooks.lean#L736)

若给定第二项至多有一个第一项，且已有 R(x,y)，则说「与 y 有 R 关系的那一项有 P」恰等于说 P(x)。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (R : A → B → Prop) . OneMany(R) ⟶ (∀(x : A) (y : B) . R(x, y) ⟶ (∀(P : A → Prop) . descriptionHolds(λ(a : A) . R(a, y), P) ↔ P(x)))
~~~

**范围**　前提 R(x,y) 已供给存在。只从至多一个不能推出密尔确有父亲。

### 2413

概念与条件　[`argumentsAndValues`](../../PhilosophyLean/FregeRussellBooks.lean#L3534)

若 R 的第一项由第二项至多定出一个，描述有值恰在 y 属逆域时。x 在正域恰当某个 y 的那项等于 x。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (R : A → B → Prop) . OneMany(R) ⟶ (∀(y : B) . descriptionHolds(λ(a : A) . R(a, y), λ(x : A) . ⊤) ↔ dom(rev(R), y)) ∧ (∀(x : A) . dom(R, x) ↔ (∃(y : B) . descriptionHolds(λ(a : A) . R(a, y), λ(a : A) . a = x)))
~~~

**范围**　描述有值写作那项满足恒真条件，等于 x 则把条件改成同一。方向与今天函数图的习惯写法要核对。

## 一个数所对应的全部前项

[第五章第 45 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=57>)

> the proper ancestry of

小于 n 的数可以有许多个。这些数合成的一整个类却由 n 唯一确定。罗素在第 45 页把原来的判断写成一项属于这样一个类。他指出，这种写法引进了类，技术上没有简化，哲学分析还须顾及他对类作为逻辑虚构的理解。

### 2411

推论　[`classReplacement`](../../PhilosophyLean/FregeRussellBooks.lean#L3500)

任意 R 都能给每个 y 唯一配出一类。xRy 恰当从 x 经成员关系走到某一类、再经这项配类关系抵达 y。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (R : A → B → Prop) . OneMany(groupOf(R)) ∧ (∀(y : B) . dom(rev(groupOf(R)), y)) ∧ (∀(x : A) (y : B) . R(x, y) ↔ product(λ(a : A) (F : A → Prop) . F(a), groupOf(R), x, y))
~~~

**范围**　即使某个 y 没有原像也能配出空类。类按外延同一，替换并未因此成为对类的哲学解释。

### 2412

推论　[`lowerCuts`](../../PhilosophyLean/FregeRussellBooks.lean#L3511)

任一进列的小于关系不让第二项至多定出一个第一项，改为整类前项与该数的关系，却是两向单值。

~~~text
∀(A : 𝒰[u]) (H : Arithmetic(A)) . ¬OneMany(magnitude(H)) ∧ Pairing(groupOf(magnitude(H)))
~~~

**范围**　严格序中两个不同数有不同前项类。两向都单值这点不能外推到上一条的任意关系。

## 关系的相继应用与返回原项

[第五章第 47–48 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=59>)

> the relative product

原书让 x 经 R 到 y，再让 y 经 S 到 z。若每一变元至多有一个值，则按所给方向走出再沿逆向回来，凡能出发的点必定回到自己。

### 2414

概念与条件　[`disjointFibres`](../../PhilosophyLean/FregeRussellBooks.lean#L3553)

R 的第二项至多定出一个第一项，恰当任意两个不同第一项各自所对的第二项集合都不相交。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (R : A → B → Prop) . OneMany(R) ↔ (∀(x, z : A) . x ≠ z ⟶ ¬(∃(y : B) . R(x, y) ∧ R(z, y)))
~~~

**范围**　只要求不同第一项之间不共用第二项，两集合都空也可以。

### 2415

概念与条件　[`roundTrip`](../../PhilosophyLean/FregeRussellBooks.lean#L3566)

上述单值性恰当 R 后接其逆所得的关系等于正域上的同一关系。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (R : A → B → Prop) . OneMany(R) ↔ product(R, rev(R)) = restrictedId(dom(R))
~~~

**范围**　原文说蕴涵同一。反向的包含用正域中已有可走的一步。不能换成全背景上的同一。

### 2416

概念与条件　[`twoTrips`](../../PhilosophyLean/FregeRussellBooks.lean#L3582)

R 两向单值，恰当沿两种方向分别走一次来回，各自得到相应域上的同一关系。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (R : A → B → Prop) . Pairing(R) ↔ product(R, rev(R)) = restrictedId(dom(R)) ∧ product(rev(R), R) = restrictedId(dom(rev(R)))
~~~

**范围**　正域和逆域可以不相交，或仅有一部分相交。

## 把兄弟和亲子的次序换过来

[第五章第 47–48 页。对照《数学原理》卷一第 269 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=60>)

> the relative product of parent and brother is uncle

印本称先亲子后兄弟得到叔舅，反序得到亲子。按前页给的积，若一个人是另一人亲长的兄弟，应先走兄弟，再走亲子。两位作者在卷一把兄弟后接父亲读作父亲的兄弟。

### 2417

反例　[`kinship`](../../PhilosophyLean/FregeRussellBooks.lean#L3590)

存在亲子、兄弟两关系，先亲子后兄弟能从零到三，反序不行。反序能从一到三，一却不是三的亲长。两积确实不同。

~~~text
∃(parent, brother : ℕ → ℕ → Prop) . product(parent, brother, 0, 3) ∧ ¬product(brother, parent, 0, 3) ∧ product(brother, parent, 1, 3) ∧ ¬parent(1, 3) ∧ product(parent, brother) ≠ product(brother, parent)
~~~

**范围**　零与一为兄弟，零的两个孩子二、三也是兄弟。定理只断言存在这样的一对关系。家谱的含义来自见证，不含一套亲属公理。

**相关校读证明**　[Russell.Predicates.family](../companion/Russell.md#s60) · [Russell.Predicates.onlyChild](../companion/Russell.md#s61)

## 逐项写出对应的两排数

[第五章第 48–49 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=61>)

> the first ten integers

把新数对齐写在旧数下面，每条边从上指到下。竖列配得一一对应并不要求两排一个共同项也没有。

### 2418

推论　[`table`](../../PhilosophyLean/FregeRussellBooks.lean#L3607)

若 f 在 D 上不同项取值不同，D 内各项到其值的表就两向单值。正域恰为 D，逆域是出现的值，二者等数。

~~~text
∀(A : 𝒰[u]) (D : A → Prop) (f : A → A) . (∀(x, z : A) . D(x) ⟶ D(z) ⟶ f(x) = f(z) ⟶ x = z) ⟶ Pairing(row(D, f)) ∧ dom(row(D, f)) = D ∧ dom(rev(row(D, f))) = entries(D, f) ∧ Equinumerous(D, entries(D, f))
~~~

**范围**　域外的项怎样取值无关。等数允许重叠。

### 2419

例证　[`tenOverlaps`](../../PhilosophyLean/FregeRussellBooks.lean#L3623)

一到十逐项加一、加倍、平方，所得依次是二至十一、二至二十的偶数、一至一百的十个正平方数。留在原排的依次是二至十，二、四、六、八、十，以及一、四、九。

~~~text
map(succ, ten) = 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ 7 ∷ 8 ∷ 9 ∷ 10 ∷ 11 ∷ [] ∧ map(λ(n : ℕ) . 2 · n, ten) = 2 ∷ 4 ∷ 6 ∷ 8 ∷ 10 ∷ 12 ∷ 14 ∷ 16 ∷ 18 ∷ 20 ∷ [] ∧ map(λ(n : ℕ) . n · n, ten) = 1 ∷ 4 ∷ 9 ∷ 16 ∷ 25 ∷ 36 ∷ 49 ∷ 64 ∷ 81 ∷ 100 ∷ [] ∧ overlap(succ) = 2 ∷ 3 ∷ 4 ∷ 5 ∷ 6 ∷ 7 ∷ 8 ∷ 9 ∷ 10 ∷ [] ∧ overlap(λ(n : ℕ) . 2 · n) = 2 ∷ 4 ∷ 6 ∷ 8 ∷ 10 ∷ [] ∧ overlap(λ(n : ℕ) . n · n) = 1 ∷ 4 ∷ 9 ∷ []
~~~

**范围**　证明连同各排的顺序和逐项名单。三次重叠分别有九、五、三项。

## 下排中出现的项与上排的重合

[第五章第 49–50 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=62>)

> all inductive numbers occur in the top row

第 49 页明确排除零。第 50 页三张表的上排也都从一开始，文字却说上排包括一切归纳数，第三章的归纳数包括零。以下依表从一算起，再把零补入上排，查看下排的相应变化。

### 2420

校读　[`firstEntry`](../../PhilosophyLean/FregeRussellBooks.lean#L3682)

从一起的后继表正域没有零。换成全体自然数，正域有零，加一的像没有零，加倍和平方的像都有零。

~~~text
¬dom(row(λ(n : ℕ) . 1 ≤ n, succ), 0) ∧ dom(row(λ(x : ℕ) . ⊤, succ), 0) ∧ ¬entries(λ(x : ℕ) . ⊤, succ, 0) ∧ entries(λ(x : ℕ) . ⊤, λ(n : ℕ) . 2 · n, 0) ∧ entries(λ(x : ℕ) . ⊤, λ(n : ℕ) . n · n, 0)
~~~

**范围**　检查五项成员资格。表中的首项和统一定义的首项未尽相同。

### 2421

推论　[`threeRows`](../../PhilosophyLean/FregeRussellBooks.lean#L3657)

上排若取从零或从一起的全段，加一、加倍、平方每一种表都两向单值，值域同上排等数，且是真部分。

~~~text
∀(k : ℕ) . k ≤ 1 ⟶ properRow(k, succ) ∧ properRow(k, λ(n : ℕ) . 2 · n) ∧ properRow(k, λ(n : ℕ) . n · n)
~~~

**范围**　下界 k 是自然数且 k≤1。补进零改变哪些项在表里，没改这项共同结论。

## 置换的积

[第五章第 50–51 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=63>)

> the combination of two permutations

当正域和逆域相同时，一一对应就给出这个类的一种置换。第 51 页说，两个置换的积仍是置换，由此提到群。以下照原书规定的复合方向，再验结合律、单位和逆。

### 2422

推论　[`composePerm`](../../PhilosophyLean/FregeRussellBooks.lean#L3725)

D 上两个置换按先后相接仍为 D 上的置换。

~~~text
∀(A : 𝒰[u]) (D : A → Prop) (R, S : A → A → Prop) . PermOn(D, R) ⟶ PermOn(D, S) ⟶ PermOn(D, product(R, S))
~~~

**范围**　两者的正、逆域都要恰为 D。这一条只说封闭。

### 2423

推论　[`associate`](../../PhilosophyLean/FregeRussellBooks.lean#L3733)

三项关系类型可接时，先接前两个或先接后两个所得关系相等。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : 𝒰[w]) (E : 𝒰[u]) (R : A → B → Prop) (S : B → C → Prop) (T : C → E → Prop) . product(product(R, S), T) = product(R, product(S, T))
~~~

**范围**　两边见证是同一对中介。比置换的结合律广，不含换序。

### 2424

推论　[`unitInverse`](../../PhilosophyLean/FregeRussellBooks.lean#L3739)

给 D 上置换 R，D 上同一也为置换且在 R 两边都作单位。R 的逆为置换，同 R 两个方向相乘都得该单位。

~~~text
∀(A : 𝒰[u]) (D : A → Prop) (R : A → A → Prop) . PermOn(D, R) ⟶ PermOn(D, restrictedId(D)) ∧ product(restrictedId(D), R) = R ∧ product(R, restrictedId(D)) = R ∧ PermOn(D, rev(R)) ∧ product(R, rev(R)) = restrictedId(D) ∧ product(rev(R), R) = restrictedId(D)
~~~

**范围**　同一只在 D 内，空域也适用。合用前两条得书中所说的群运算条件。

## 三字母的六种次序

[第五章第 50 页下表及第 51 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=62>)

> the six possible arrangements

a、b、c 各出现一次，写出所有可能。拿任意两排上下对齐，就能给出一套把一排字母改排为另一排的对应。

### 2425

概念与条件　[`sixExactly`](../../PhilosophyLean/FregeRussellBooks.lean#L3779)

三个字母组成的三元组在所列六排中，当且仅当三个位置上的字母两两不同。

~~~text
∀(x, y, z : Letter) . ⟨x, ⟨y, z⟩⟩ ∈ six ↔ x ≠ y ∧ x ≠ z ∧ y ≠ z
~~~

**范围**　字母类型只有三个元素。成员判据独自不判定清单是否写重。

### 2426

推论　[`rearrange`](../../PhilosophyLean/FregeRussellBooks.lean#L3806)

任取清单中两排，恰有一个全字母置换把第一排逐位置送到第二排。

~~~text
∀(p, q : Letter × (Letter × Letter)) . p ∈ six ⟶ q ∈ six ⟶ (∃(R : Letter → Letter → Prop) . PermOn(λ(x : Letter) . ⊤, R) ∧ (∀(i : Letter) . R(atPosition(p, i), atPosition(q, i))) ∧ (∀(S : Letter → Letter → Prop) . PermOn(λ(x : Letter) . ⊤, S) ⟶ (∀(i : Letter) . S(atPosition(p, i), atPosition(q, i))) ⟶ S = R))
~~~

**范围**　唯一性用到每个字母在一排中都出现。若有未使用的字母，已知的配对就没有规定它们的像。

## 地图上方与地面北方

[第六章第 52–53 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=64>)

> When one place is north of another

要把类的相似推广到关系，先看一张地图。两地的名称各对得上，还要看一个地方在另一地方以北时，相应的图上位置怎样排。东、西的比较也要用同一套位置对应。

### 2427

例证　[`mapAxes`](../../PhilosophyLean/FregeRussellBooks.lean#L4768)

在自然数方格上，横纵坐标各自放大任意正整数倍并向正向平移任意自然数格。两点画在同处恰当原来同处，上下、左右的严格比较各自等价。

~~~text
∀(a, b, m, n : ℕ) (x, y : ℕ × ℕ) . (draw(a, b, m, n, x) = draw(a, b, m, n, y) ↔ x = y) ∧ (π₂(y) < π₂(x) ↔ π₂(draw(a, b, m, n, y)) < π₂(draw(a, b, m, n, x))) ∧ (π₁(x) < π₁(y) ↔ π₁(draw(a, b, m, n, x)) < π₁(draw(a, b, m, n, y)))
~~~

**范围**　图域取实际画出的点。两轴比例可以不同，未保距离或角度。

## 正域、逆域与关系的域

[第六章第 53 页，domain 例](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=65>)

> every class is the domain of some relation

罗素先约定这次怎样用 field 一词。说「某类是某关系的正域」，一句话两头出现的对象就有类别之别。下文只对两端同类型、可合并指说其项的关系定义相似。

### 2428

例证　[`domainExample`](../../PhilosophyLean/FregeRussellBooks.lean#L4652)

任给项类 F 和同一项类型上的关系 R，F 出现在「是其正域」的左边，R 出现在这种关系的右边。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) (R : A → A → Prop) . dom(isDomain, F) ∧ dom(rev(isDomain), R)
~~~

**范围**　第一处取限于 F 的恒等关系，第二处取 R 的正域。Lean 能另造和类型，命题未证明罗素的类型禁令。

## 由图一把两处对应写成关系的积

[第六章第 53–54 页，图一及其后](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=66>)

> eliminate some redundancies

罗素先规定 S 的正域、逆域分别是 P、Q 的关系域。图一把 xPy 写作 xSz、zQw、ySw 三步。随后给出的定义保留 S 的逆域条件，不再另列正域条件。从任一对 xSz 出发，利用 z 必在 Q 的某一端，可以把 x 也放回 P 的关系域。

### 2429

概念与条件　[`pairTest`](../../PhilosophyLean/FregeRussellBooks.lean#L4669)

对已经由 S 接好的 x 与 z、y 与 w，逐对有 Pxy 当且仅当 Qzw，恰等于 S 正向保 P、逆向保 Q。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (P : A → A → Prop) (Q : B → B → Prop) (S : A → B → Prop) . Aligned(P, Q, S) ↔ (∀(x, y : A) (z, w : B) . S(x, z) ⟶ S(y, w) ⟶ (P(x, y) ↔ Q(z, w)))
~~~

**范围**　没有接到的项尚不受约束。S 也还可以多值。

### 2430

推论　[`figureOne`](../../PhilosophyLean/FregeRussellBooks.lean#L4698)

S 一一、逆域恰是 Q 的关系域、P 等于上述三步之积，当且仅当 S 在两关系域间作一一对应并双向保关系。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (P : A → A → Prop) (Q : B → B → Prop) (S : A → B → Prop) . OrdinalLink(P, Q, S) ↔ Matches(inField(P), inField(Q), S) ∧ Aligned(P, Q, S)
~~~

**范围**　二者都允许空域。积按本文先左后右读。

### 2431

推论　[`recoveredDomain`](../../PhilosophyLean/FregeRussellBooks.lean#L4684)

满足简式定义时，x 能走出一步 S 恰当 x 出现在 P 某一对的任一端。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (P : A → A → Prop) (Q : B → B → Prop) (S : A → B → Prop) . OrdinalLink(P, Q, S) ⟶ (∀(x : A) . dom(S, x) ↔ inField(P, x))
~~~

**范围**　能走 S 到 z，就靠 z 参与 Q 以及另一端也有原像造出一条 P。用到了逆域的完整性。

### 2432

反例　[`uncoveredLoop`](../../PhilosophyLean/FregeRussellBooks.lean#L5294)

单项域上，可使 S 一一、正域正确、三步的积也对，P 与 Q 却不相似。

~~~text
∃(P, Q, S : 𝟙 → 𝟙 → Prop) . Pairing(S) ∧ (∀(x : 𝟙) . dom(S, x) ↔ inField(P, x)) ∧ P = product(S, product(Q, rev(S))) ∧ ¬Like(P, Q)
~~~

**范围**　取 P 和 S 都空，Q 只有自环。删去逆域条件便会漏检这条自环。

## 把关系域做成一个类型

[第六章第 54 页，correlator 定义](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=66>)

> the field of

有些形式化直接在两个类型之间取双射。要用这种写法读此处的相似，须先弄清哪些项算在内。只有作过左项或右项的对象，才在 field 里。

### 2433

推论　[`fieldBridge`](../../PhilosophyLean/FregeRussellBooks.lean#L4725)

P、Q 相似，恰当把它们各自限制在实际关系域后，存在双向逐对保真的双射。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (P : A → A → Prop) (Q : B → B → Prop) . Like(P, Q) ↔ Nonempty(Correlator(onField(P), onField(Q)))
~~~

**范围**　从关系取对应函数的证明用了选择。两种项类型可以不同。

### 2434

反例　[`isolatedMatter`](../../PhilosophyLean/FregeRussellBooks.lean#L4878)

一项背景上的空关系与两项背景上的空关系相似，但不存在全背景的同构。

~~~text
Like(λ(x, x′ : 𝟙) . ⊥, λ(x, x′ : 𝔹) . ⊥) ∧ ¬Nonempty(Correlator(λ(x, x′ : 𝟙) . ⊥, λ(x, x′ : 𝔹) . ⊥))
~~~

**范围**　两边实际关系域都空，背景中没有入边也没有出边的对象在此无从辨认。

## 相似关系下判断的传译

[第六章第 54–55 页，实际项与可传译的陈述](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=67>)

> capable of translation

把某个具体项说出名字的判断移到另一边，名字要跟着对应走。以下先查例举的关系性质，再给出一种有精确句法的译法。这里各项取自整套给定的域，需要时先作前条的限制。

### 2435

推论　[`structuralTests`](../../PhilosophyLean/FregeRussellBooks.lean#L4792)

给定全域同构，成为严格全序、每个右项至多有一个左项、两方向均至多一个，这三项分别在两边等价。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (P : A → A → Prop) (Q : B → B → Prop) (m : Correlator(P, Q)) . (Serial(P) ↔ Serial(Q)) ∧ (OneMany(P) ↔ OneMany(Q)) ∧ (Pairing(P) ↔ Pairing(Q))
~~~

**范围**　最后一项对关系本身只说唯一性，未要求每个项都参加。

### 2436

推论　[`translation`](../../PhilosophyLean/FregeRussellBooks.lean#L4819)

给定全域同构，每个式子在任一旧赋值下的真假，与将赋值逐项送到新域后的真假相同。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (P : A → A → Prop) (Q : B → B → Prop) (m : Correlator(P, Q)) (p : SentencePart) (e : ℕ → A) . readAs(P, e, p) ↔ readAs(Q, map(m) ∘ e, p)
~~~

**范围**　式子只含一个二元关系、同一、否定、合取和全称量词。空域没有这种无限赋值。补证 allFormulas 在给定满射时反查必要条件。

**相关校读证明**　[Russell.Maps.allFormulas](../companion/Russell.md#s62)

## 由结构相同的关系组成的关系数

[第六章第 55–56 页，relation-number 定义](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=68>)

> the class of all those relations

类的数把相似的类收在一起。现在收的是同一结构的关系。为了能用等号比较两组关系，形式化在同一类型之内收集，然后同先前以整个类型为域的写法核对。

### 2437

推论　[`fieldNumber`](../../PhilosophyLean/FregeRussellBooks.lean#L4843)

按实际关系域取的两个相似类相等，恰当两关系相似。

~~~text
∀(A : 𝒰[u]) (P, R : A → A → Prop) . structureOf(P) = structureOf(R) ↔ Like(P, R)
~~~

**范围**　相似可跨类型，这里两个类的等号只在同一类型内说。

### 2438

推论　[`fullComparison`](../../PhilosophyLean/FregeRussellBooks.lean#L4864)

若每个背景项都分别参与这两种关系，用实际关系域比得相同与按全底域比得相同等价。

~~~text
∀(A : 𝒰[u]) (P, R : A → A → Prop) . (∀(x : A) . inField(P, x)) ⟶ (∀(x : A) . inField(R, x)) ⟶ (structureOf(P) = structureOf(R) ↔ relationNumber(P) = relationNumber(R))
~~~

**范围**　有孤立项时须另查。结论比较两道相等判断，并未说两个定义收集到的各个关系都一样。

## 两个各有十五项的系列

[第六章第 56–57 页，有限系列](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=68>)

> fifteen terms

关系相似，参加的项就一样多。罗素以各有十五项的两个系列说明，若项数有限且每边都已成序，还可以按位置把各项配起来，得到相似。这里将这个办法写成对项数的归纳。

### 2439

推论　[`cardinalConsequence`](../../PhilosophyLean/FregeRussellBooks.lean#L4870)

同型的两关系若相似，实际关系域的基数外延相等。

~~~text
∀(A : 𝒰[u]) (P, R : A → A → Prop) . Like(P, R) ⟶ numberExtension(inField(P)) = numberExtension(inField(R))
~~~

**范围**　没有用到有限或全序。由项数不能读出任意一条边。

### 2440

推论　[`equalFinite`](../../PhilosophyLean/FregeRussellBooks.lean#L4985)

两指定类各有 n 项，类上各自成严格全序，便有恰好覆盖这两类并双向保序的对应。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (P : A → A → Prop) (Q : B → B → Prop) (F : A → Prop) (G : B → Prop) (n : ℕ) . numeral(A, n, F) ⟶ numeral(B, n, G) ⟶ Serial(onClass(P, F)) ⟶ Serial(onClass(Q, G)) ⟶ (∃(S : A → B → Prop) . Matches(F, G, S) ∧ Aligned(P, Q, S))
~~~

**范围**　指定类可以跨类型，允许 n 为零或一。单项类仍是指定类，即使没有严格序对。

### 2441

推论　[`finiteSerial`](../../PhilosophyLean/FregeRussellBooks.lean#L5000)

若 P 的关系域有 n 项，P、R 各在实际关系域上成严格全序，则两关系数相同恰当两域基数相同。

~~~text
∀(A : 𝒰[u]) (P, R : A → A → Prop) (n : ℕ) . numeral(A, n, inField(P)) ⟶ Serial(onField(P)) ⟶ Serial(onField(R)) ⟶ (structureOf(P) = structureOf(R) ↔ numberExtension(inField(P)) = numberExtension(inField(R)))
~~~

**范围**　此处的域从边读出。严格序不能只让一个项参关系，单项系列若要保留该项须像上一条另给载体。

**相关校读证明**　[Russell.Maps.noSingleton](../companion/Russell.md#s66)

### 2442

例证　[`infinitelyMany`](../../PhilosophyLean/FregeRussellBooks.lean#L5069)

把自然数 n 起的通常递增序接上从 n−1 倒排到零的 n 项尾段。两种排法的关系数相同恰当尾段长度相同。

~~~text
∀(n, k : ℕ) . structureOf(tailOrder(n)) = structureOf(tailOrder(k)) ↔ n = k
~~~

**范围**　每次都用全体自然数。逐次拿走最末项，能拿几次就再没有最末项，区分了这些序。

## 把一个系列接到另一个前面

[第六章第 57–58 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=69>)

> one of them must be placed before the other

先使两个系列不相交，才说左边全在右边之前。罗素把跨块关系明写出来。若连背景中的孤立项一同拉进来，接好后它们会第一次出现在关系域中，须另算。

### 2443

推论　[`orderedSum`](../../PhilosophyLean/FregeRussellBooks.lean#L5087)

两边原来各成严格全序。用不同标签区分左右，保留块内次序、补进全部左到右的边，所得仍为严格全序。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (P : A → A → Prop) (Q : B → B → Prop) . Serial(P) ⟶ Serial(Q) ⟶ Serial(join(⊤, P, Q))
~~~

**范围**　按罗素原文要先取两边实际的项。作为一般命题，也允许指定空块。

### 2444

反例　[`bareUnion`](../../PhilosophyLean/FregeRussellBooks.lean#L5101)

只并列两个关系，若两边分别能拿出一项，所得必不成严格全序。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (P : A → A → Prop) (Q : B → B → Prop) (a : A) (b : B) . ¬Serial(join(⊥, P, Q))
~~~

**范围**　两项之间没有任一方向的边。即使原关系各有完全可比性也无济于事。

### 2445

推论　[`sumOfNumbers`](../../PhilosophyLean/FregeRussellBooks.lean#L5130)

左右各自在原有类型中换成全域关系数相同的代表，接成的和也有相同的全域关系数。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (P : A → A → Prop) (Q : B → B → Prop) (U : A → A → Prop) (V : B → B → Prop) . relationNumber(P) = relationNumber(U) ⟶ relationNumber(Q) = relationNumber(V) ⟶ relationNumber(join(⊤, P, Q)) = relationNumber(join(⊤, U, V))
~~~

**范围**　补证 fieldSum 先截到关系域，再跨类型换代表。joiningIsolated 检查省去截取的后果。

**相关校读证明**　[Russell.Maps.fieldSum](../companion/Russell.md#s65) · [Russell.Maps.joiningIsolated](../companion/Russell.md#s67)

### 2446

反例　[`orderMatters`](../../PhilosophyLean/FregeRussellBooks.lean#L5137)

自然数通常顺序后接它的逆序，同先逆序后正序相比，关系数不同。

~~~text
relationNumber(join(⊤, usual, rev(usual))) ≠ relationNumber(join(⊤, rev(usual), usual))
~~~

**范围**　前者有最先项，后者处处有更早项。印本第 58 页有一句论取序，所用电子转写脱一行，见校记。

### 2447

推论　[`sumAssociative`](../../PhilosophyLean/FregeRussellBooks.lean#L5315)

任意三关系依次相接，先接左两块或先接右两块，所得关系有全域同构。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : 𝒰[w]) (P : A → A → Prop) (Q : B → B → Prop) (R : C → C → Prop) . Nonempty(Correlator(join(⊤, join(⊤, P, Q), R), join(⊤, P, join(⊤, Q, R))))
~~~

**范围**　只改变标签的括号，不交换三组次序，也不必假定原关系成序。

## 介于关系的传译

[第六章第 58–59 页，参第 58 页脚注](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=71>)

> a correlator of

罗素将关系的相似推广到几何系统。第 59 页的 xB(y,z) 以 x 为中间点，以下依第四章次序写成 U(y,x,z)。使介于关系双向对应的同一套配点，也把一条直线送到相应直线。若连定向用的两点都按原次序送过去，各点的左右次序也随之确定。

### 2448

推论　[`lineImage`](../../PhilosophyLean/FregeRussellBooks.lean#L5183)

给定保持和反映介于关系的双射，x 在 a、b 所定的线上，恰当其像在两像所定的线上。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (U : A → A → A → Prop) (V : B → B → B → Prop) (f : BetweenMap(U, V)) (a, b, x : A) . line(U, a, b, x) ↔ line(V, point(f, a), point(f, b), point(f, x))
~~~

**范围**　就 line 的定义逐区检查，含两端。定理没要求 a、b 相异，因而也没有断言重合二点决定唯一几何直线。

### 2449

推论　[`lineTransfer`](../../PhilosophyLean/FregeRussellBooks.lean#L5214)

设 f 是全域双射，保持并反映居间关系。若原域满足第四章所取的六条，a、b 相异，则在 f(a)、f(b) 定出的线上，「左于」成严格全序。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (U : A → A → A → Prop) (V : B → B → B → Prop) (f : BetweenMap(U, V)) . SixLaws(U) ⟶ (∀(a, b : A) . a ≠ b ⟶ Serial(leftOf(V, point(f, a), point(f, b))))
~~~

**范围**　第 59 页没有重写 one-one，此处明取双射。限于开系列的构造，注 13 提到的椭圆空间另论。

## 父亲与子女在一对中的位置

[第六章第 60 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=72>)

> the class of all ordered couples

以父亲关系为例，罗素把父亲放在第一位，孩子放在第二位。列出这种有次序的对，就给出了这个关系的外延。下文再从这些对里抽出结构。

### 2450

概念与条件　[`sameExtension`](../../PhilosophyLean/FregeRussellBooks.lean#L5221)

同一类型上两关系的有序对类相等，恰当每对代入所得的真假一致。

~~~text
∀(A : 𝒰[u]) (P, R : A → A → Prop) . couples(P) = couples(R) ↔ (∀(x, y : A) . P(x, y) ↔ R(x, y))
~~~

**范围**　连项都固定了。外延相等本身无从判定概念的来历或内涵相同。

## 图二上加一支箭头

[第六章第 60–61 页，图二](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=72>)

> connecting them by arrows

a 到 e 五个点，原来有 ab、ac、ad、bc、ce、dc、de 七对。添 ae 后一个点也不用补进来。抹去字母再比较两图，可以单凭出边数认出这次改动。

### 2451

例证　[`arrowsOneWay`](../../PhilosophyLean/FregeRussellBooks.lean#L5262)

按同名配点，两关系域配得尽，七边图的边都送到八边图里，反过来有一条送不回去。

~~~text
Matches(inField(seven), inField(eight), Eq) ∧ Preserves(seven, eight, Eq) ∧ ¬Preserves(eight, seven, Eq)
~~~

**范围**　只检查了这一套配法。正域和逆域也分别没有改变。

### 2452

推论　[`figureTwo`](../../PhilosophyLean/FregeRussellBooks.lean#L5274)

两图的相似类不同，也找不到别的配法使两图相似。

~~~text
structureOf(seven) ≠ structureOf(eight) ∧ ¬Like(seven, eight)
~~~

**范围**　添边后有一点指向所有异点，原图没有。这个判断同给点起什么名字无关。

### 2453

推论　[`commonMap`](../../PhilosophyLean/FregeRussellBooks.lean#L5328)

两个关系相似，恰当能在第二个关系的项类型上找到一个关系，使原来两个关系都与它相似。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (P : A → A → Prop) (Q : B → B → Prop) . Like(P, Q) ↔ (∃(R : B → B → Prop) . Like(P, R) ∧ Like(Q, R))
~~~

**范围**　相似时第二个关系自己就能充当共同地图。没有要求都要画成平面图。

## 现象与客观对应项的结构

[第六章第 61–62 页，回读第 53–55 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=73>)

> having a communicable significance

罗素讨论承认现象有客观对应项的学说。他认为，照所说的假设，两边世界的结构相同，因而凡已知对现象成立、能用抽象词项表达的命题，都可以推到客观对应项上。他举维数和欧几里得几何为例。第 62 页还限定，这段论述只涉及承认这类对应项的学说。下条取结构相同这一步为前提，依本章前面的定义给出传译。

### 2454

推论　[`translationOnFields`](../../PhilosophyLean/FregeRussellBooks.lean#L5378)

若 P 和 Q 相似，两者的实际关系域之间就有一个双射。借它逐项移送变量的赋值，所取语言中的每个式子在前后两域内真假相同。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (P : A → A → Prop) (Q : B → B → Prop) . Like(P,Q) ⟶ (∃(f : Subtype(inField(P)) → Subtype(inField(Q))) . (∀(x,y : Subtype(inField(P))) . f(x) = f(y) ⟶ x = y) ∧ (∀(y : Subtype(inField(Q))) . ∃(x : Subtype(inField(P))) . f(x) = y) ∧ (∀(p : SentencePart) (e : ℕ → Subtype(inField(P))) . readAs(onField(P),e,p) ↔ readAs(onField(Q),f ∘ e,p)))
~~~

**范围**　同一个双射用于所有公式。量词只遍及出现在关系某一端的项。这里以关系相似为前提，所取语言只用同一、一个二元关系、否定、合取和全称量词。

**相关校读证明**　[Russell.Maps.freeRelation](../companion/Russell.md#s63) · [Russell.Maps.freeField](../companion/Russell.md#s64) · [Russell.Maps.withRecord](../companion/Russell.md#s68) · [Russell.Maps.twoAlphabets](../companion/Russell.md#s69) · [Russell.Maps.wholeField](../companion/Russell.md#s70) · [Russell.Maps.descends](../companion/Russell.md#s71) · [Russell.Maps.coarseTranslation](../companion/Russell.md#s72) · [Russell.Maps.withoutEquality](../companion/Russell.md#s73) · [Russell.Maps.collapsed](../companion/Russell.md#s74)

## 关系的相似与全域同构

[第六章第 54–56 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=66>)

> if one is serial

把两个关系都限制到各自实际出现的项以后，便能用定义在整个类型上的双射逐项核对。下两条以这种全域同构为前提，分别考察成序条件和按相似关系收成的类。

### 2455

推论　[`transfer`](../../PhilosophyLean/FregeRussellBooks.lean#L769)

若已经有从 R 到 S 的全域同构，且 R 成严格全序，则 S 也成严格全序。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (R : A → A → Prop) (S : B → B → Prop) (c : Correlator(R, S)) . Serial(R) ⟶ Serial(S)
~~~

**范围**　逆向可把同构反过来再用一次。每个目标项有原像这一条保证目标端全被检验。

### 2456

概念与条件　[`relationNumberIff`](../../PhilosophyLean/FregeRussellBooks.lean#L791)

同一类型上按全域同构收关系，两关系数相等恰当两关系有全域同构。

~~~text
∀(A : 𝒰[u]) (R, Q : A → A → Prop) . relationNumber(R) = relationNumber(Q) ↔ Nonempty(Correlator(R, Q))
~~~

**范围**　只有结构同一条件，没有给出唯一对应。若要用罗素的实际关系域，先回看 fieldBridge 和 fullComparison。

## 正整数和负整数作为关系

[第七章第 63–64 页，先说明正负号添了什么](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=76>)

> the relation of n + 1 to n

第 64 页把＋m 写成 n＋m 对 n 的关系，把负 m 写成逆关系。罗素明确允许 n 为有限或无穷基数，m 为归纳基数。这里以类的数为项，用连续 m 次的后继关系来检验两个方向上的唯一性。

### 2457

概念与条件　[`signedUnit`](../../PhilosophyLean/FregeRussellBooks.lean#L5919)

加一把 y 带到 x，恰当删去一项可从代表 x 的类得到代表 y 的类。

~~~text
∀(A : 𝒰[u]) (x, y : Bundle(A)) . forward(1, x, y) ↔ Next(extensionCounting(A), y, x)
~~~

**范围**　关系式中结果 x 写在左边，Next 的方向按原数在先。零步也须落在确有代表的数上。

### 2458

推论　[`signedPairing`](../../PhilosophyLean/FregeRussellBooks.lean#L5907)

每个自然步数的正向关系沿两个方向都至多有一值。

~~~text
∀(A : 𝒰[u]) (m : ℕ) . Pairing(forward[A:=A](m))
~~~

**范围**　对类的数无有限性要求。唯一性容许没有下一项，也容许走完后还是原数。补证 fixedAll 给出后一情况与同真部等势的联系。

**相关校读证明**　[Ratios.fixedOnce](../companion/Ratios.md#s1) · [Ratios.fixedAll](../companion/Ratios.md#s2)

### 2459

推论　[`finiteReading`](../../PhilosophyLean/FregeRussellBooks.lean#L5933)

同一底域可供无限多个互异项时，从数词 n 到数词 x 能走 m 步恰当 x 等于 n 加 m。

~~~text
∀(A : 𝒰[u]) (m, n, x : ℕ) . Supply(λ(x′ : A) . ⊥) ⟶ (forward(m, numeral(A, x), numeral(A, n)) ↔ x = n + m)
~~~

**范围**　给了足以反复实现有限数而不混同它们的条件。计算所用的三个自然数只是下标。

## 比 m/n 作为两个归纳数间的关系

[第七章第 64–65 页，参第 64 页脚注](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=76>)

> between two inductive numbers

若 xn 等于 ym，便说 x 对 y 有 m/n 这个关系。脚注把测量问题指到怀特海与罗素《数学原理》卷三 \*303。那里数的是把两个给定关系各重复几次。补证 measured 说明什么情况下两种写法真能合到一起。

### 2460

推论　[`converseRatio`](../../PhilosophyLean/FregeRussellBooks.lean#L5963)

把比 m/n 的关系反向，恰得 n/m。

~~~text
∀(m, n : ℕ) . rev(ratio(m, n)) = ratio(n, m)
~~~

**范围**　交换乘法两边和两个位置就够，未要求分母非零。

### 2461

推论　[`copyOfInteger`](../../PhilosophyLean/FregeRussellBooks.lean#L5970)

对任意自然数 m、p，m/1 与 p/1 所给的关系相等，当且仅当 m＝p。

~~~text
∀(m, p : ℕ) . ratio(m, 1) = ratio(p, 1) ↔ m = p
~~~

**范围**　把第二项固定在一即可读回第一项。注 15 说明日常可以省写，外延的可区分性没有使关系和类的类同型。

## 零比与无穷比

[第七章第 65 页，zero 与 infinity](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=77>)

> whatever inductive number

第 65 页把 0/n 称作比的零，把 m/0 称作比的无穷。照第 64 页的等式 xn＝ym，n 为正时前一关系恰要求 x＝0，m 为正时后一关系恰要求 y＝0。若分子分母都填零，等式对一切 x、y 成立。以下把这处例外单列。

### 2462

推论　[`oneDirection`](../../PhilosophyLean/FregeRussellBooks.lean#L5993)

n 正时，0/n 对给定右项至多有一左项，反向失败。m 正时，m/0 恰好反过来。

~~~text
∀(m, n : ℕ) . 0 < m ⟶ 0 < n ⟶ (OneMany(ratio(0, n)) ∧ ¬OneMany(rev(ratio(0, n)))) ∧ OneMany(rev(ratio(m, 0))) ∧ ¬OneMany(ratio(m, 0))
~~~

**范围**　这里的无穷是比的端点。只用零和一两个不同的自然数就能看到失败。

### 2463

反例　[`bothZero`](../../PhilosophyLean/FregeRussellBooks.lean#L6002)

把两个位置都填零，任何两个自然数都成立，两个方向均失去唯一性。

~~~text
(∀(x, y : ℕ) . ratio(0, 0, x, y)) ∧ ¬OneMany(ratio(0, 0)) ∧ ¬OneMany(rev(ratio(0, 0)))
~~~

**范围**　直接代入第 64 页等式所得。卷三 \*303·14 因先约分给的是空关系，见补证 empty。两处说的项也不同。

**相关校读证明**　[Ratios.empty](../companion/Ratios.md#s7)

### 2464

推论　[`zeroExcluded`](../../PhilosophyLean/FregeRussellBooks.lean#L6008)

分子、分母和比所联系的两项都取自然数。比关系在两个方向都至多一值，当且仅当分子和分母都为正。

~~~text
∀(m, n : ℕ) . Pairing(ratio(m, n)) ↔ 0 < m ∧ 0 < n
~~~

**范围**　零也列入候选参数。两个方向单值并不保证每个自然数都有像。

## 交叉积与比的次序

[第七章第 65–66 页，次序与端点](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=77>)

> less than p/q

同一个比可以有许多写法。用交叉积判定先后，先查改换分子分母是否保留判定。此时零比和无穷比仍在所排的序中。

### 2465

推论　[`sameRatio`](../../PhilosophyLean/FregeRussellBooks.lean#L6044)

两对数各自至少一项为正，两比作为关系相同恰当交叉积相同。

~~~text
∀(a, b, c, d : ℕ) . Valid(a, b) ⟶ Valid(c, d) ⟶ (ratio(a, b) = ratio(c, d) ↔ a · d = c · b)
~~~

**范围**　条件容许一个分母为零。两对恰有一对双零时交叉积仍相等，关系却不同。对读卷三 \*303·39 及补证 measuredSame。

**相关校读证明**　[Ratios.common](../companion/Ratios.md#s3) · [Ratios.factor](../companion/Ratios.md#s4) · [Ratios.reducible](../companion/Ratios.md#s5) · [Ratios.only](../companion/Ratios.md#s6) · [Ratios.bySteps](../companion/Ratios.md#s8) · [Ratios.repeatMove](../companion/Ratios.md#s9) · [Ratios.measured](../companion/Ratios.md#s10) · [Ratios.scale](../companion/Ratios.md#s11) · [Ratios.transfer](../companion/Ratios.md#s12) · [Ratios.measuredSame](../companion/Ratios.md#s13) · [Ratios.completeTest](../companion/Ratios.md#s14) · [Ratios.Crossings.along](../companion/Ratios.md#s17) · [Ratios.Crossings.injQ](../companion/Ratios.md#s18) · [Ratios.Crossings.shared](../companion/Ratios.md#s19) · [Ratios.Crossings.gaps](../companion/Ratios.md#s20) · [Ratios.Crossings.primeGaps](../companion/Ratios.md#s21) · [Ratios.Crossings.printed](../companion/Ratios.md#s22)

### 2466

推论　[`serialFractions`](../../PhilosophyLean/FregeRussellBooks.lean#L6131)

依交叉积定义的严格先后在有效比的关系对象上反自反、传递，异项总可比较。

~~~text
Serial(precedes)
~~~

**范围**　凡谈一个对象可任取它的一种有效写法。只给分子分母对排序就会把同值异写错当异项。

### 2467

推论　[`extremes`](../../PhilosophyLean/FregeRussellBooks.lean#L6150)

每个有效比或等于零比或在它之后，也或等于无穷比或在它之前。

~~~text
∀(x : RatioObject) . (x = bottom ∨ precedes(bottom, x)) ∧ (x = top ∨ precedes(x, top))
~~~

**范围**　底、顶各用一个代表写出。若都删去，另有半值与倍值作见证，见 noEndpoints。

## 两比之间的中间项

[第七章第 66 页，compact 及页下注](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=78>)

> no two terms are consecutive

把两分子相加、两分母也相加。新比夹在原来的两比之间。从能再插入一项，到真有一列无穷互异的内项，罗素在页下请读者留意无穷公理。

### 2468

推论　[`compact`](../../PhilosophyLean/FregeRussellBooks.lean#L6163)

任意严格有先后的两比之间另有一比。

~~~text
∀(x, y : RatioObject) . precedes(x, y) ⟶ (∃(z : RatioObject) . precedes(x, z) ∧ precedes(z, y))
~~~

**范围**　此处 compact 指稠密，未说紧致。这个取中项的办法也允许端点。

### 2469

推论　[`insideInfinite`](../../PhilosophyLean/FregeRussellBooks.lean#L6180)

任一这样的开区间都容得下整个自然数列的一一像。

~~~text
∀(x, y : RatioObject) . precedes(x, y) ⟶ (∃(g : ℕ → RatioObject) . (∀(i : ℕ) . precedes(x, g(i)) ∧ precedes(g(i), y)) ∧ (∀(i, j : ℕ) . g(i) = g(j) ⟶ i = j))
~~~

**范围**　结论只报互异与在区间内。Lean 已有自然数类型并使用选取中项的手续，未重做分型基础上无穷公理的论证。

## 正负比与加法关系

[第七章第 66 页，回读第 64–65 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=78>)

> where m/n is any ratio

第 66 页先把两个比的和写成 (mq＋pn)/nq，再把正的 p/q 定为这个和对原比 m/n 的关系。以下先取有限正比。再按原文「任一比」的措辞，把第 65 页的无穷比也代入通分式，注明产生双零的条件。

### 2470

推论　[`positiveShift`](../../PhilosophyLean/FregeRussellBooks.lean#L6603)

在正的有限比上，加固定的正有限比处处有值，两向均有唯一性。

~~~text
∀(r : Pos) . Pairing(increase(r)) ∧ (∀(x : Point) . ∃(y : Point) . increase(r, y, x))
~~~

**范围**　反过来减，未必仍有一个正比。处处有值只对正向说。

### 2471

推论　[`sumAtInfinity`](../../PhilosophyLean/FregeRussellBooks.lean#L6621)

分子分母不同时为零的两个比，用第 66 页的通分式相加，所得数对无效恰好在两个分母都为零时。此时照交叉积规定的关系在任意两个自然数之间都成立。

~~~text
∀(a,b,c,d : ℕ) . Valid(a,b) ⟶ Valid(c,d) ⟶ ((¬Valid(a · d + c · b,b · d) ↔ b = 0 ∧ d = 0) ∧ (b = 0 ⟶ d = 0 ⟶ (∀(x,y : ℕ) . ratio(a · d + c · b,b · d,x,y))))
~~~

**范围**　第 65 页已引入无穷比。此条只核通分式的适用范围。两分母同为零时，通分式给出 0/0，原式 xn＝ym 两边恒为零。

**相关校读证明**　[Ratios.sumValid](../companion/Ratios.md#s15) · [Ratios.addingTop](../companion/Ratios.md#s16)

## 平方为二与公度的假定

[第七章第 67 页，两种反证](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=79>)

> in its lowest terms

若有公度，平方之间的关系会成为整数等式。先从前项为偶数转到后项，既可以驳斥最简比的假设，也可以把任一解缩小。《几何原本》所指的一证，海贝格版在卷十附录 27。戴德金另有适用于任一正非平方整数的换元，见补证 shorter。

### 2472

推论　[`bothEven`](../../PhilosophyLean/FregeRussellBooks.lean#L6221)

若 a² 为 b² 的二倍，二数都可减半且半数仍满足同一等式。

~~~text
∀(a, b : ℕ) . a · a = 2 · (b · b) ⟶ (∃(p, q : ℕ) . a = 2 · p ∧ b = 2 · q ∧ p · p = 2 · (q · q))
~~~

**范围**　这一步还包括两数同为零的解。实际作分母用时才须正。

### 2473

推论　[`noRoot`](../../PhilosophyLean/FregeRussellBooks.lean#L6227)

任给自然数 a、b，若 b 为正，则 a² 不等于 2b²。

~~~text
∀(a, b : ℕ) . 0 < b ⟶ a · a ≠ 2 · (b · b)
~~~

**范围**　由前条对分母作强归纳。几何上的可公度如何给出整数比，要另有前提。

**相关校读证明**　[Dedekind.Roots.bracketNat](../companion/Dedekind.md#s1) · [Dedekind.Roots.shorter](../companion/Dedekind.md#s2) · [Dedekind.Roots.rationalIntegral](../companion/Dedekind.md#s3) · [Dedekind.Roots.squareCriterion](../companion/Dedekind.md#s4)

## 平方为二的两侧近似

[第七章第 67–68 页，按预定的误差逼近](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=80>)

> after a certain one

罗素提到用通常的开平方算法求出越来越多的小数位。下列补证改从一比一开始，每一步把 (m,n) 换成 (m＋2n,m＋n)。走一步越过平方为二的界限，再走一步回到下侧，这样得到两列近似值。

### 2474

推论　[`bracket`](../../PhilosophyLean/FregeRussellBooks.lean#L6738)

第 i 个上项的分子平方比二倍分母平方大一，上下两项的交叉积相差一。下一下项上升，下一上项下降。

~~~text
∀(i : ℕ) . [p : Pos ≔ approximant(i)] [q : Pos ≔ opposite(p)] m(q) · m(q) = 2 · (n(q) · n(q)) + 1 ∧ m(p) · n(q) + 1 = m(q) · n(p) ∧ lt(atRatio(p), atRatio(approximant(i + 1))) ∧ lt(atRatio(opposite(approximant(i + 1))), atRatio(q))
~~~

**范围**　下项平方相差负一的分子见 unitError。这些一都是清除相应分母后的差额。

### 2475

推论　[`eventualAccuracy`](../../PhilosophyLean/FregeRussellBooks.lean#L6757)

给任一正比作容差，总有一步，自那以后两边的平方误差和上下比之间的距离都小于它。

~~~text
∀(ε : Pos) . ∃(N : ℕ) . ∀(i : ℕ) . N ≤ i ⟶ ([p : Pos ≔ approximant(i)] [q : Pos ≔ opposite(p)] n(ε) < m(ε) · (n(p) · n(p)) ∧ n(ε) < m(ε) · (n(q) · n(q)) ∧ n(ε) < m(ε) · (n(p) · n(q)))
~~~

**范围**　原式用三个分母乘积比较。须合用误差分子为一的等式才有此读法，精度越高可以另选起步处。

### 2476

推论　[`squareCut`](../../PhilosophyLean/FregeRussellBooks.lean#L6339)

平方小于二的正比成无最大项的下段，其余正比中任取一个都能再找到较小的。

~~~text
Segment(lt, lower) ∧ (∀(x : Point) . ¬lower(x) ⟶ (∃(y : Point) . ¬lower(y) ∧ lt(y, x)))
~~~

**范围**　后一句指仍在其余正比之中。要从任意给定点再走近一步，单有一列严格上升的下项还不够。

**相关校读证明**　[Dedekind.Roots.cube](../companion/Dedekind.md#s5) · [Dedekind.Roots.preserve](../companion/Dedekind.md#s6) · [Dedekind.Roots.direction](../companion/Dedekind.md#s7) · [Dedekind.Roots.stays](../companion/Dedekind.md#s8) · [Dedekind.Roots.down](../companion/Dedekind.md#s9) · [Dedekind.Roots.check](../companion/Dedekind.md#s10) · [Dedekind.Roots.segment](../companion/Dedekind.md#s11)

## 分界两旁的四种情形

[第七章第 69 页，四种情况及脚注](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=81>)

> four possibilities

罗素按下类有无末项、上类有无首项，列出四种情形。下类到 n 为止、上类从 n＋1 开始时，两边都有端项。按一切分正比，把一归入哪一边，哪一边就有端项。按平方与二的大小切分正比时，两边都没有端项。

### 2477

例证　[`consecutiveSplit`](../../PhilosophyLean/FregeRussellBooks.lean#L6406)

自然数中，至 n 为止的类最后是 n，超过 n 的类最先是 n+1，两者之间无项。

~~~text
∀(n : ℕ) . lastOf(λ(x, y : ℕ) . x < y, λ(x : ℕ) . x ≤ n, n) ∧ lastOf(λ(x, y : ℕ) . y < x, λ(x : ℕ) . n < x, n + 1) ∧ ¬(∃(x : ℕ) . n < x ∧ x < n + 1)
~~~

**范围**　上半类的第一项用反向序的最后一项来表述。原文说整数，这一实例从零起。

### 2478

例证　[`splitAtOne`](../../PhilosophyLean/FregeRussellBooks.lean#L6429)

按一来分正比。把一收在下侧，它是下侧最大和上侧下极限。收到上侧，它是上侧最小和下侧上极限。

~~~text
(lastOf(lt, λ(x : Point) . ¬lt(unity, x), unity) ∧ upperLimit(rev(lt), λ(x : Point) . lt(unity, x), unity)) ∧ lastOf(rev(lt), λ(x : Point) . ¬lt(x, unity), unity) ∧ upperLimit(lt, λ(x : Point) . lt(x, unity), unity)
~~~

**范围**　把极限和实际属于该类的端项分开。戴德金第 12、15 页承认同一有理数可有这两种切分。

**相关校读证明**　[Dedekind.Sections.openSide](../companion/Dedekind.md#s16) · [Dedekind.Sections.identify](../companion/Dedekind.md#s17)

## 上极限与界点

[第七章第 69–71 页，upper boundary](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=82>)

> the first term after all of them

依第 70 页的定义，所取类没有最大项，属于关系域的每个类成员都在 x 以前，关系域里每个在 x 以前的项又都在某个类成员以前，才称 x 为这类的上极限。下条取每个项都参加的严格全序，将上极限与有最大项的情况合写成界点条件。

### 2479

推论　[`borderTest`](../../PhilosophyLean/FregeRussellBooks.lean#L6362)

严格全序中每项都在关系场内时，z 的所有前项恰是早于某个类成员的项，等价于 z 是最大项或上极限。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (F : A → Prop) . Serial(R) ⟶ (∀(x : A) . inField(R, x)) ⟶ (∀(z : A) . Boundary(R, F, z) ↔ lastOf(R, F, z) ∨ upperLimit(R, F, z))
~~~

**范围**　类不必本身是下段。孤立的单项不能直接拿来套保证每一项在场的版本。

### 2480

推论　[`squareGap`](../../PhilosophyLean/FregeRussellBooks.lean#L6395)

就平方小于二的正比所成的类而言，在正比中找不到这样的界点，其所有前项恰是早于该类某一成员的那些项。对余下的正比取反向序，也找不到这样的界点。

~~~text
¬(∃(z : Point) . Boundary(lt, lower, z)) ∧ ¬(∃(z : Point) . Boundary(rev(lt), λ(x : Point) . ¬lower(x), z))
~~~

**范围**　两边都有寻常意义的界。所缺的是能恰好分开两类的那个比，见补证 gap。

**相关校读证明**　[Dedekind.Roots.gap](../companion/Dedekind.md#s12) · [Dedekind.Roots.boundary](../companion/Dedekind.md#s13)

## 有理比及其所对应的段

[第七章第 71–72 页，segment 的定义](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=84>)

> lower section has no maximum

把每个比配给由它所定的下段，可以先核对两边的先后。要证明原序和段序的基数不同，得考察所有可能的配对。只查眼前这一次配法有没有漏项还不够。

### 2481

推论　[`rationalCharacter`](../../PhilosophyLean/FregeRussellBooks.lean#L6488)

一个正比 r 是开下段的界点，当且仅当这段恰收全部小于 r 的正比。

~~~text
∀(X : Cut(lt)) (r : Point) . Boundary(lt, val(X), r) ↔ X = rationalCut(r)
~~~

**范围**　一段不能有两个不同的界点。把界点本身也收进去，就不再是这里以无最大项规定的段。

**相关校读证明**　[Dedekind.Sections.twoLocations](../companion/Dedekind.md#s25)

### 2482

推论　[`preservesOrder`](../../PhilosophyLean/FregeRussellBooks.lean#L6494)

由 x 给的下段真包含于由 y 给的下段，恰当正比 x 小于 y。

~~~text
∀(x, y : Point) . part(rationalCut(x), rationalCut(y)) ↔ lt(x, y)
~~~

**范围**　补证 Missing 删除一个无理项，专查第 72 页段比项多的说法。那一项的下段不在自然对应的像里，仍能另作双射。

**相关校读证明**　[Dedekind.Sections.baseOrder](../companion/Dedekind.md#s18) · [Dedekind.Sections.member](../companion/Dedekind.md#s19) · [Dedekind.Missing.room](../companion/Dedekind.md#s34) · [Dedekind.Missing.line](../companion/Dedekind.md#s35) · [Dedekind.Missing.missing](../companion/Dedekind.md#s36) · [Dedekind.Missing.naturalMap](../companion/Dedekind.md#s37) · [Dedekind.Missing.traceInj](../companion/Dedekind.md#s38) · [Dedekind.Missing.equallyMany](../companion/Dedekind.md#s39) · [Dedekind.Missing.sameProper](../companion/Dedekind.md#s40)

## 把一族段中的项都收起来

[第七章第 73 页及脚注](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=85>)

> their logical sum

把平方小于二的正有理数各自作成有理实数，合并所得的下段便给出界点。需区分这个点在段序中的位置与原来各个有理点的位置。

### 2483

推论　[`unionBorder`](../../PhilosophyLean/FregeRussellBooks.lean#L6467)

给定严格全序，其开下段组成的任一族，在真包含序中的界点是各段的并。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . Serial(R) ⟶ (∀(M : Cut(R) → Prop) . Boundary(part, M, cutUnion(M)))
~~~

**范围**　空段总是允许的。原序无最大项时也容许全段。空族取空并，无界族按同一规则取并。戴德金定理 IV 的另一条证明在补证 fourth 与 uniqueSeparator。

**相关校读证明**　[Dedekind.Sections.interpolate](../companion/Dedekind.md#s20) · [Dedekind.Sections.completion](../companion/Dedekind.md#s21) · [Dedekind.Sections.onBase](../companion/Dedekind.md#s22) · [Dedekind.Sections.fourth](../companion/Dedekind.md#s23) · [Dedekind.Sections.uniqueSeparator](../companion/Dedekind.md#s24)

### 2484

推论　[`rootAsLimit`](../../PhilosophyLean/FregeRussellBooks.lean#L6523)

平方小于二的正比所给的有理实数以上述根段作上极限，任何正比都给不出这整个根段。

~~~text
upperLimit(part, rationalBelow, rootCut) ∧ ¬(∃(x : Point) . rootCut = rationalCut(x))
~~~

**范围**　先由每个合条件的比作出一段，才在段的序里谈极限。后一分句还没有说明根段的平方。

## 逐对作和、作积

[第七章第 73–74 页，算术定义](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=85>)

> in all possible ways

段中的一点可以有许多种分数写法。为证收集所有结果仍得到段，先指定原来两段中各一点，再查小于其和的每个正比也能由两段中的点配出。

### 2485

推论　[`splitsSum`](../../PhilosophyLean/FregeRussellBooks.lean#L6670)

严格小于 p 与 q 之和的每个正比，能写成两项之和，第一项严格小于 p，第二项严格小于 q 或就是 q。

~~~text
Splits(plus)
~~~

**范围**　证明实际同时缩小两项。补证 splitBoth 明写强结论，支持与戴德金第 19 页的非严格比较。

**相关校读证明**　[Dedekind.Sections.splitBoth](../companion/Dedekind.md#s26)

### 2486

推论　[`cutOperations`](../../PhilosophyLean/FregeRussellBooks.lean#L6699)

正比开下段逐对相加，所得全体又是开下段。逐对相乘也一样。

~~~text
∀(X, Y : Cut(lt)) . Segment(lt, values(plus, X, Y)) ∧ Segment(lt, values(times, X, Y))
~~~

**范围**　闭合这里只保证向下封闭、没有最后一项。保有界性在后面的 Magnitude 定义中另验。

**相关校读证明**　[Dedekind.Sections.sumComparison](../companion/Dedekind.md#s27) · [Dedekind.Sections.closedEndpoint](../companion/Dedekind.md#s28)

### 2487

推论　[`rootSquared`](../../PhilosophyLean/FregeRussellBooks.lean#L6863)

根段与自身逐对相乘，所得恰为小于二的全体正比。

~~~text
values(times, rootCut, rootCut) = val(rationalCut(atRatio(twoPos)))
~~~

**范围**　反向包含要对二以下每个数都找到更大的下项平方。补证 reconstructed 推广到自然数 D，并以此推出戴德金提到的两根相乘的算式。

**相关校读证明**　[Dedekind.Roots.grid](../companion/Dedekind.md#s14) · [Dedekind.Roots.reconstructed](../companion/Dedekind.md#s15) · [Dedekind.Product.test](../companion/Dedekind.md#s29) · [Dedekind.Product.injective](../companion/Dedekind.md#s30) · [Dedekind.Product.recovers](../companion/Dedekind.md#s31) · [Dedekind.Product.combine](../companion/Dedekind.md#s32) · [Dedekind.Product.exampleOnPageTwenty](../companion/Dedekind.md#s33)

### 2488

推论　[`emptySegmentSums`](../../PhilosophyLean/FregeRussellBooks.lean#L6710)

本模型允许取空段。若左段为空，任一逐对运算所得的段都为空。因此把空段放在左边同 X 逐对求和，结果等于 X 恰好在 X 也为空时。

~~~text
∀(X : Cut(lt)) . (∀(op : Pos → Pos → Pos) . values(op,emptyCut,X) = val(emptyCut)) ∧ (values(plus,emptyCut,X) = val(X) ↔ val(X) = val(emptyCut))
~~~

**范围**　第 74 页限定构成段的比不含零与无穷。这里另查允许空段时求和的结果。《数学原理》卷三把实数零表示为只含零比的类，相关换算见补证 Marked。

**相关校读证明**　[Ratios.Marked.present](../companion/Ratios.md#s23) · [Ratios.Marked.faithful](../companion/Ratios.md#s24) · [Ratios.Marked.signs](../companion/Ratios.md#s25) · [Ratios.Marked.addition](../companion/Ratios.md#s26) · [Ratios.Marked.multiplication](../companion/Ratios.md#s27)

## 复数的有序对与实数的简写

[第七章第 74–76 页，复数的判同与加乘](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=87>)

> an ordered couple of real numbers

第 75 页说，开方和解方程的需要引向复数，定义才把所需的对象构造出来。罗素以两个实数的有序对定义复数，然后规定相等、相加和相乘。乘积的第二坐标依印本写作 xy′＋x′y。

### 2489

概念与条件　[`coordinateTest`](../../PhilosophyLean/FregeRussellBooks.lean#L6795)

两个有序对相等，恰当第一坐标相等且第二坐标相等。

~~~text
∀(A : 𝒰[u]) (x, y, z, t : A) . ⟨x, y⟩ = ⟨z, t⟩ ↔ x = z ∧ y = t
~~~

**范围**　按第一、第二的位置分别判等。这一步没有用到标量的运算。

### 2490

推论　[`imaginarySquare`](../../PhilosophyLean/FregeRussellBooks.lean#L6802)

按给定的标量规则，(0,1) 自乘得 (0−1,0)。

~~~text
∀(A : 𝒰[u]) (D : ScalarRules(A)) . pairProduct(D, imagCopy(D, unit(D)), imagCopy(D, unit(D))) = realCopy(D, sub(D, zero(D), unit(D)))
~~~

**范围**　主要用零乘、零加零及单位平方。规则本身甚至未要求零与单位不同，不能单从此式读出负数和虚数的全部性质。

### 2491

推论　[`realEmbedding`](../../PhilosophyLean/FregeRussellBooks.lean#L6807)

把实轴的数 x 写作 (x,0) 能保留与反映等号，还保留加法和乘法。

~~~text
∀(A : 𝒰[u]) (D : ScalarRules(A)) (x, z : A) . (realCopy(D, x) = realCopy(D, z) ↔ x = z) ∧ pairSum(D, realCopy(D, x), realCopy(D, z)) = realCopy(D, add(D, x, z)) ∧ pairProduct(D, realCopy(D, x), realCopy(D, z)) = realCopy(D, mul(D, x, z))
~~~

**范围**　这使得实践中的省写有根据。只管两个这样的点，尚未说每个有序对都能这样写。

## 坐标值可以重现

[第七章第 76 页及脚注，对读《数学的原则》§360 第 379 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=88>)

> not necessarily one-one

1903 年 §360 说到用下标定位。该段一句印成定义一个实数，紧接着却将这些关系定为复数。这里依第七章明文把它读成定义高阶复数。若同一个值填了两次，位置还在。

### 2492

概念与条件　[`indexedTuple`](../../PhilosophyLean/FregeRussellBooks.lean#L6818)

位置从第一到第 n 个全用上，且每一位置至多配一个值，恰当整个关系是某个 n 元组的坐标关系。

~~~text
∀(A : 𝒰[u]) (n : ℕ) (S : A → Fin(n) → Prop) . OneMany(S) ∧ (∀(i : Fin(n)) . dom(rev(S), i)) ↔ (∃(v : Fin(n) → A) . S = coordinates(v))
~~~

**范围**　Fin 的下标比书中小一。给定值放左边，位置在右。未规定 n 阶乘法。

### 2493

例证　[`equalCoordinates`](../../PhilosophyLean/FregeRussellBooks.lean#L6830)

两个位置一律都填 x，仍然每位置有唯一的值，逆向唯一性却不成立。

~~~text
∀(A : 𝒰[u]) (x : A) . [S : A → Fin(2) → Prop ≔ coordinates(λ(x′ : Fin(2)) . x)] (OneMany(S) ∧ (∀(i : Fin(2)) . dom(rev(S), i))) ∧ ¬Pairing(S)
~~~

**范围**　前提只要有一个可填的值。由坐标的集合本身读不回重复次数和次序。

## 比关系、段的并与虚数单位

[第七章第 64、73、75–76 页，分数、段、复数](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=76>)

> one-one relation

比 m/n 以归纳数为关系项，段收的是比，复数的两个位置填的是实数。下列推演分别检验比的双向唯一性、段族并集的最小上界条件，以及虚数单位在整数坐标上的一次乘法。

### 2494

推论　[`ratioOneOne`](../../PhilosophyLean/FregeRussellBooks.lean#L810)

分子分母都正，比的关系及其反向各有至多一值。

~~~text
∀(m, n : ℕ) . 0 < m ⟶ 0 < n ⟶ OneMany(ratio(m, n)) ∧ OneMany(λ(y, x : ℕ) . ratio(m, n, x, y))
~~~

**范围**　充分性用正因子的消去法。必要性见 zeroExcluded。

### 2495

推论　[`segmentSup`](../../PhilosophyLean/FregeRussellBooks.lean#L833)

任意一族开下段的并仍是开下段，逐一包含各成员，且被一切共同上界包含。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (M : (A → Prop) → Prop) . (∀(F : A → Prop) . M(F) ⟶ Segment(R, F)) ⟶ Segment(R, logicalSum(M)) ∧ (∀(F : A → Prop) . M(F) ⟶ Included(F, logicalSum(M))) ∧ (∀(G : A → Prop) . (∀(F : A → Prop) . M(F) ⟶ Included(F, G)) ⟶ Included(logicalSum(M), G))
~~~

**范围**　用非严格包含表述最小上界，单是这三件事不要求底关系已是序。转成严格先后中的界点另见 unionBorder。

### 2496

例证　[`imaginaryUnit`](../../PhilosophyLean/FregeRussellBooks.lean#L849)

用整数坐标实际算一遍，(0,1) 自乘得 (−1,0)。

~~~text
pairTimes(⟨0, 1⟩, ⟨0, 1⟩) = ⟨−1, 0⟩
~~~

**范围**　只用这两个坐标及其算术。未把整数对说成整个复数域，也未证明代数基本定理。

## 归纳数全体的基数

[第八章第 77–78 页，对读第十三章](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=89>)

> The practical form of this hypothesis

罗素开始考察归纳数全体的基数。第 77–78 页先假定每个归纳数都不同于自己的后继。第十三章再论有多少个体，以及数个体、数个体的类、数这些类的类时，所能满足的项数要求如何改变。

### 2497

例证　[`levels`](../../PhilosophyLean/FregeRussellBooks.lean#L12367)

从任意有限数 b 起，每上一层便取幂集的项数。任给有限需要都能在某层满足，找不到一个满足所有需要的层。

~~~text
∀(b : ℕ) . (∀(n : ℕ) . ∃(i : ℕ) . n ≤ capacity(b, i)) ∧ ¬(∃(i : ℕ) . ∀(n : ℕ) . n ≤ capacity(b, i))
~~~

**范围**　给一个上界要求，才选择层次。这里元语言已有自然数，模型各层仍是有限的。

**相关校读证明**　[Selections.powers](../companion/Selections.md#s59) · [Selections.capacityExact](../companion/Selections.md#s60) · [Selections.atCapacity](../companion/Selections.md#s62) · [Selections.reach](../companion/Selections.md#s64) · [Selections.emptyStart](../companion/Selections.md#s65) · [Selections.exactLimit](../companion/Selections.md#s67) · [Selections.noSingleLevel](../companion/Selections.md#s68) · [Selections.liftTest](../companion/Selections.md#s83) · [Selections.hierarchy](../companion/Selections.md#s84) · [Selections.betweenMany](../companion/Selections.md#s85) · [Selections.denseInfinity](../companion/Selections.md#s86) · [Selections.neighbors](../companion/Selections.md#s87)

## 相同后继与归纳数的相等

[第八章第 78 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=90>)

> have the same successor

罗素说，若 n 等于自己的后继，n−1 和 n 就有同一后继。零没有前项，须直接用「零不是任何数的后继」。这里再按第三章给出的后继条件检验，若一个类族根本不收任何类，其后继仍然为空。因此还须有足够的类实现各个归纳数。

### 2498

推论　[`peanoNoFixed`](../../PhilosophyLean/FregeRussellBooks.lean#L7869)

凡满足本书五条的算术系统，其数域中没有数等于自己的后继。

~~~text
∀(A : 𝒰[u]) (H : Arithmetic(A)) (x : A) . numbers(H, x) ⟶ succ(H, x) ≠ x
~~~

**范围**　把每项写成从零走过若干步的结果。补证 nowhereFixed 列明起点无前驱的条件，cancellationAlone 检验只有单射条件时的情形。

**相关校读证明**　[Selections.cancellationAlone](../companion/Selections.md#s1) · [Selections.nowhereFixed](../companion/Selections.md#s2)

### 2499

推论　[`practicalWitness`](../../PhilosophyLean/FregeRussellBooks.lean#L7873)

若任一归纳数束都不等于自己的后继，则对每个归纳数束都有一个归它的类。

~~~text
∀(A : 𝒰[u]) . Practical(A) ⟶ (∀(n : Bundle(A)) . InductiveNumber(n) ⟶ (∃(F : A → Prop) . n(F)))
~~~

**范围**　逐个存在。不能把没有成员类的束和收空类的零混同。另证 witness 把排中律列出。

**相关校读证明**　[Selections.witness](../companion/Selections.md#s3)

### 2500

推论　[`practicalCancel`](../../PhilosophyLean/FregeRussellBooks.lean#L7881)

假定每个归纳数束都与自己的后继不同。若两个归纳数束有相同的后继，这两束便相同。

~~~text
∀(A : 𝒰[u]) . Practical(A) ⟶ (∀(n, m : Bundle(A)) . InductiveNumber(n) ⟶ InductiveNumber(m) ⟶ increment(n) = increment(m) ⟶ n = m)
~~~

**范围**　只在归纳数间消去，须用代表类。给定一个抽象单射和给定按删点规定的后继，论证的来路不同。

## 从零到 n 的数和全体归纳数

[第八章第 78–79 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=90>)

> both included

从零到 n，连两端在内，已经有 n＋1 项。第 78–79 页再用有无末项比较归纳数全列和只含有限多项的系列。后一种要有末项，须先有至少一项。

### 2501

推论　[`initialCount`](../../PhilosophyLean/FregeRussellBooks.lean#L7920)

从指定进列的零到第 n 步，两端都计，所得类的数是从零数束递增 n＋1 次所得的数。

~~~text
∀(A : 𝒰[u]) (H : Arithmetic(A)) (n : ℕ) . numberExtension(λ(x : A) . ∃(i : ℕ) . i ≤ n ∧ term(H, i) = x) = numeral(A, n + 1)
~~~

**范围**　下标 n 和进列中的项分属不同类型，不能把末项名称直接拿来当项数。

### 2502

校读　[`finiteLast`](../../PhilosophyLean/FregeRussellBooks.lean#L7944)

一个有 n＋1 项的类，若限制其上的关系给出严格全序，就有一项使其余各项都在它以前。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) (R : A → A → Prop) (n : ℕ) . numeral(A, n + 1, F) ⟶ Serial(onClass(R, F)) ⟶ (∃(a : A) . F(a) ∧ (∀(x : A) . without(F, a, x) ⟶ R(x, a)))
~~~

**范围**　明订非空。零项时找不到所要求的末项。

### 2503

推论　[`alephDistinct`](../../PhilosophyLean/FregeRussellBooks.lean#L8056)

若底域中归纳数束不等于自身的后继，归纳数束所成的类，其数并非归纳数。

~~~text
∀(A : 𝒰[u]) . Practical(A) ⟶ ¬InductiveNumber(numberExtension(InductiveNumber[A:=A]))
~~~

**范围**　新数以原来那些束为对象计数，高了一层。没有说它本身又属于被计的那一列。

## 加一和去掉一点

[第八章第 79–80 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=91>)

> one extra term

罗素说把全类同某一真部分配尽，可以读作加一也不改其数。他以此说明 reflexive。这里说的是类大小的一项性质，和关系对角上处处成立的自反性分属两种用法。

### 2504

推论　[`reflectionTest`](../../PhilosophyLean/FregeRussellBooks.lean#L8017)

任一类能同自己的某真部分一一配尽，恰当它的数束经后继仍为自身。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) . Reflects(F) ↔ increment(numberExtension(F)) = numberExtension(F)
~~~

**范围**　后继以从成员类中抽掉一点来规定。没有先要求能在域外添对象。

### 2505

辅助引理　[`twoInjections`](../../PhilosophyLean/FregeRussellBooks.lean#L7979)

若从甲到乙、从乙到甲各有一个单射，就有一个从甲到乙的双射。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (f : A → B) (g : B → A) . Inj(f) ⟶ Inj(g) ⟶ Same(A, B)
~~~

**范围**　两单射原可互不为逆。证明把落在特定后裔内的点和余下的点分开做，不直接把两个映射拼合。

### 2506

推论　[`externalPoint`](../../PhilosophyLean/FregeRussellBooks.lean#L8060)

给定类外一点，原类能与自己的某真部配尽，恰当它能同添入该点后的类配尽。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) (a : A) . ¬F(a) ⟶ (Reflects(F) ↔ Equinumerous(F, plusPoint(F, a)))
~~~

**范围**　若原类已占满底域，就给不出这里的外点。类束判据没有这项限制。

### 2507

推论　[`removeOne`](../../PhilosophyLean/FregeRussellBooks.lean#L8065)

若原类能同某真部配尽，那么对类中任一点，它都能同删去此点后的类配尽。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) . Reflects(F) ⟶ (∀(a : A) . F(a) ⟶ Equinumerous(F, without(F, a)))
~~~

**范围**　量词进了一步，任一点皆可删。仍没有给无限减法规定唯一答案。

## 罗伊斯的英格兰地图

[第八章第 80–81 页，对读罗伊斯《世界与个人》第一辑补论第 503–507 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=92>)

> a map of England

罗素转述罗伊斯的例子。在英格兰境内画一张精确的英格兰地图，图本身也在所画的国土上，因而图中应有这张图的像，依此继续。下列推演给定一个单射及其遗漏的一点，逐层指出下一次像中所缺的项。另用后继与加倍检验两种具体的迭代。

### 2508

推论　[`nestedMaps`](../../PhilosophyLean/FregeRussellBooks.lean#L8081)

单射 f 漏掉 a，则对每个 n，第 n＋1 次像包含于第 n 次像，且前者漏掉 f 迭代 n 次所得的 a。

~~~text
∀(A : 𝒰[u]) (f : A → A) . Inj(f) ⟶ (∀(a : A) . (∀(x : A) . f(x) ≠ a) ⟶ (∀(n : ℕ) . Included(λ(y : A) . ∃(x : A) . iter(f, n + 1, x) = y, λ(y : A) . ∃(x : A) . iter(f, n, x) = y) ∧ ¬(∃(x : A) . iter(f, n + 1, x) = iter(f, n, a))))
~~~

**范围**　每一层都是真部分。交集的情形见补证 successorMisses 和 doubleKeeps，两种迭代给出不同答案。

**相关校读证明**　[Selections.rises](../companion/Selections.md#s44) · [Selections.successorMisses](../companion/Selections.md#s45) · [Selections.doubleKeeps](../companion/Selections.md#s46)

### 2509

例证　[`evenExample`](../../PhilosophyLean/FregeRussellBooks.lean#L8104)

自然数和偶数能一一配尽，且一不在加倍的像中。

~~~text
Same(ℕ, {y : ℕ | ∃(x : ℕ) . 2 · x = y}) ∧ ¬(∃(x : ℕ) . 2 · x = 1)
~~~

**范围**　这里包括零。康托尔 1878 年第 243 页从正整数开始。

### 2510

例证　[`mapExamples`](../../PhilosophyLean/FregeRussellBooks.lean#L8090)

从 x 反复取后继 n 次得 x＋n，反复加倍 n 次得 2 的 n 次方乘 x。

~~~text
∀(n, x : ℕ) . iter(succ, n, x) = x + n ∧ iter(λ(y : ℕ) . 2 · y, n, x) = 2 ^ n · x
~~~

**范围**　这两个公式只算像。罗伊斯另外限定投影才谈极限点。

## 从邻接关系读出五条

[第八章第 82–83 页，参第 82 页脚注和《数学原理》卷二 \*122、\*123](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=94>)

> the domain is identical with the posterity

注引 \*123 算 ℵ₀，进列本身的定义在 \*122。一一关系有唯一一个在域里而不在逆域里的项，域恰是以它为首的后裔。后裔含起点。只说有起点还可能在别处留下一圈。

### 2511

推论　[`closedDomain`](../../PhilosophyLean/FregeRussellBooks.lean#L8119)

在这样一条进列中，若 x 走到 y，则 y 又属于可迈步的域。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (a : A) . Progress(R, a) ⟶ (∀(x, y : A) . R(x, y) ⟶ dom(R, y))
~~~

**范围**　先由 x 在域内取得它在后裔内，再靠后裔封闭性返回到域。没有另加无末项作前提。

### 2512

推论　[`recoverRelation`](../../PhilosophyLean/FregeRussellBooks.lean#L8159)

按进列的域、首项和紧后项建立算术系统，再取它生成的紧邻关系，恰好恢复原关系。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (a : A) . ∀(p : Prf(Progress(R, a))) . generatedBy(fromProgress(p)) = R
~~~

**范围**　所用后继函数在域外也要有值。恢复关系时对来源作域限制，这些额外值就不起作用。

### 2513

推论　[`progressionsSimilar`](../../PhilosophyLean/FregeRussellBooks.lean#L892)

任意两个这类算术系统，其数域间有保持并反映紧邻关系的一一配对。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (H : Arithmetic(A)) (K : Arithmetic(B)) . Nonempty(Correlator(adjacency(H), adjacency(K)))
~~~

**范围**　首对首，各按所走的步数相配。没有认同两边作数的对象。

### 2514

推论　[`orderedProgress`](../../PhilosophyLean/FregeRussellBooks.lean#L8186)

自然数的通常严格次序与任一进列由大小得到的次序有保序且反映次序的配对。

~~~text
∀(A : 𝒰[u]) (H : Arithmetic(A)) . Nonempty(Correlator(usual, magnitude(H)))
~~~

**范围**　大小用真后裔来读。把紧邻关系本身当成传递关系会漏掉隔项。

## 进列的项与基数 ℵ₀

[第八章第 83–84 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=95>)

> The domains of progressions

给一个类安排好进列，就知道这个类的项数是 ℵ₀。下面将这个说法同进列的正域、两个类的等数条件联系起来。第十二章再接着讨论，如何由非归纳的条件选出互异的一列。

### 2515

推论　[`arrangeIff`](../../PhilosophyLean/FregeRussellBooks.lean#L8194)

一类能同自然数配尽，当且仅当有某关系和起点构成进列且域就是这类。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) . AlephZero(F) ↔ (∃(R : A → A → Prop) (a : A) . Progress(R, a) ∧ dom(R) = F)
~~~

**范围**　说可另行安排。该类原有的次序并不自动像自然数。

### 2516

推论　[`alephClass`](../../PhilosophyLean/FregeRussellBooks.lean#L8213)

若 F 有 ℵ₀ 项，G 属于 F 的数束恰好当 G 也有 ℵ₀ 项。

~~~text
∀(A : 𝒰[u]) (F, G : A → Prop) . AlephZero(F) ⟶ (numberExtension(F, G) ↔ AlephZero(G))
~~~

**范围**　要拿某一类的数束代表这个基数，先给该类确有这么多项。

### 2517

例证　[`reflexiveClass`](../../PhilosophyLean/FregeRussellBooks.lean#L896)

任一算术系统的数域都能同去掉首项后的数域配尽。

~~~text
∀(A : 𝒰[u]) (H : Arithmetic(A)) . Equinumerous(numbers(H), without(numbers(H), first(H)))
~~~

**范围**　后继负责配对，归纳保证除了首项不会漏掉旁支。

## 在留下的项中重取紧邻

[第八章第 84 页，对读《数学原理》卷二第 254、257 页 \*122·45](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=96>)

> if it has no last term

罗素先列出隔一项、隔许多项取一项的例子，继而说所留部分只要没有末项就仍成进列。《数学原理》明列非空条件。这里先保留原来的先后，再删掉中间还隔着另一保留项的有序对。

### 2518

推论　[`noLastThin`](../../PhilosophyLean/FregeRussellBooks.lean#L8237)

自然数的非空子类中若每项都有更大的一项仍在类里，则原次序限制在此类上，与自然数通常次序相似。

~~~text
∀(D : ℕ → Prop) . (∃(x : ℕ) . D(x)) ⟶ (∀(x : ℕ) . D(x) ⟶ (∃(y : ℕ) . D(y) ∧ x < y)) ⟶ Nonempty(Correlator(usual, onClass(usual, D)))
~~~

**范围**　保留先后，再取紧邻。子类可以含很长的空档。

### 2519

推论　[`neighboursAmongEvens`](../../PhilosophyLean/FregeRussellBooks.lean#L8253)

保留偶数以后，每个偶数的原后继都已删去。在留下的项中，2j 紧接 2i 恰好当 j＝i＋1。

~~~text
∀(i,j : ℕ) . 2 · i + 1 ≠ 2 · j ∧ ((2 · i < 2 · j ∧ ¬(∃(k : ℕ) . 2 · i < 2 · k ∧ 2 · k < 2 · j)) ↔ j = i + 1)
~~~

**范围**　第 84 页说隔一项抽掉一项所得仍是进列。先把原有的先后限于偶数，再用中间没有别的偶数来判定紧邻。

## 把正比分批列出

[第八章第 84 页，分子分母和的排法](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=96>)

> put first the one with the smaller numerator

分子分母之和相同的一批中依分子递增。书中一比三后是三比一，跳过二比二。补证 reducedCode 说明为什么正好可以跳过一切未约尽的写法。

### 2520

辅助引理　[`codeOrder`](../../PhilosophyLean/FregeRussellBooks.lean#L8277)

给自然数对 (m,n) 编码为和的平方再加 m。两码严格先后的充分必要条件是和较小，或和相等而第一数较小。

~~~text
∀(m, n, p, q : ℕ) . pairCode(m, n) < pairCode(p, q) ↔ m + n < p + q ∨ m + n = p + q ∧ m < p
~~~

**范围**　这里连零也准许。码与码之间可以空出一些位置。

### 2521

推论　[`ratioProgression`](../../PhilosophyLean/FregeRussellBooks.lean#L8325)

各正比按其最早一次出现的码排列，与自然数通常次序相似。

~~~text
Nonempty(Correlator(usual, λ(x, y : Point) . rank(x) < rank(y)))
~~~

**范围**　正比是同一值的各种写法所给的同一个对象。这里按报数先后排列，按大小便没有这样的相似性。

**相关校读证明**　[Ratios.alsoPositive](../companion/Ratios.md#s28) · [Ratios.reducedCode](../companion/Ratios.md#s29) · [Ratios.duplicateOne](../companion/Ratios.md#s30)

## 子类与对角构造

[第八章第 84–86 页，参第 85 页脚注和康托尔《德国数学家协会年报》第一卷第 77 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=97>)

> the whole class

将每一项配给它的单元类，先把原类嵌入子类全体。任给一套从原类各项到子类的指派，收集不属于自己所配子类的那些项。这个子类在每处都同所配的子类相差相应的那一项，因此没有任何一项配给它。

### 2522

推论　[`powerSetSize`](../../PhilosophyLean/FregeRussellBooks.lean#L8341)

任一域上的所有谓词同域上的全体二值函数可以一一配尽。

~~~text
∀(A : 𝒰[u]) . Same(A → Prop, A → 𝔹)
~~~

**范围**　经典解释用真取一、假取零。补证 flipClass 从二值表读回谓词。任意谓词都先有统一的二值判定，另需说明。

**相关校读证明**　[Selections.uniformData](../companion/Selections.md#s6) · [Selections.truthRelation](../companion/Selections.md#s7)

### 2523

推论　[`diagonal`](../../PhilosophyLean/FregeRussellBooks.lean#L909)

无论怎样逐项指定一个子类，都不能命中全部子类。

~~~text
∀(A : 𝒰[u]) (f : A → A → Prop) . ¬(∀(P : A → Prop) . ∃(x : A) . f(x) = P)
~~~

**范围**　连起初指定是否一一都无关。把可能命中的下标代回自身，得到一个命题与其否定等价。此证明未用选择。

**相关校读证明**　[Selections.flipDiagonal](../companion/Selections.md#s4) · [Selections.flipClass](../companion/Selections.md#s5)

### 2524

推论　[`strictlyGreater`](../../PhilosophyLean/FregeRussellBooks.lean#L8360)

把每项送到只收它的子类是单射，全域与子类域却没有双射。

~~~text
∀(A : 𝒰[u]) . Inj(λ(x, y : A) . y = x) ∧ ¬Same(A, A → Prop)
~~~

**范围**　把大小比较的两部分放在一起。论域不必无穷，此处也没有把任意两个基数宣布为可比。

### 2525

例证　[`missingEmpty`](../../PhilosophyLean/FregeRussellBooks.lean#L8366)

当每项都配给自己的单元类，按对角条件造出的遗漏类就是空类。

~~~text
∀(A : 𝒰[u]) . (λ(x : A) . ¬(λ(y : A) . y = x)(x)) = (λ(x : A) . ⊥)
~~~

**范围**　遗漏的是一个子类。这一子类本身可以没有成员，甚至起初的域也可为空。

## 两比之间的段与区间的嵌套

[第八章第 86–87 页，连读第七章和第十章](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=98>)

> the number of terms in a series

从所有子类转到连续序列有多少项，原文先报出结果。这里用逐次缩小的区间把一个自然数子类的每一位选择写进一个段，反向用一列正比检查各项是否在段中。

### 2526

辅助引理　[`differentCuts`](../../PhilosophyLean/FregeRussellBooks.lean#L8444)

在稠密的严格全序里选定一对有先后的端点，从自然数子类写成下段的配法是单射。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . ∀(d : Prf(Dense(R))) . Serial(R) ⟶ (∀(I : Interval(R)) . Inj(coded(d, I)))
~~~

**范围**　每次从已读的各位恢复所在区间，再从段读出下一位。没有断言每个段都恰是这种写法。

### 2527

推论　[`continuum`](../../PhilosophyLean/FregeRussellBooks.lean#L8478)

给定正比中的一个区间，全部自然数子类与正比上全部开下段能一一配尽。

~~~text
∀(J : Interval(lt)) . Same(ℕ → Prop, Cut(lt))
~~~

**范围**　区间给构造立足处。此处全部下段包含空段、全段，另有一个只看严格内段的版本。

### 2528

推论　[`strictInterval`](../../PhilosophyLean/FregeRussellBooks.lean#L8483)

若正比 x 小于 y，两者所定的段之间的所有严格内段，已能与所有自然数子类配尽。

~~~text
∀(x, y : Point) . lt(x, y) ⟶ Same(ℕ → Prop, {X : Cut(lt) | part(rationalCut(x), X) ∧ part(X, rationalCut(y))})
~~~

**范围**　在两端以内再挑一对内点作编码。此证限于一条数线上这样的区间，未证明任意空间或物理时间连续。

## 整数对的编码与有限次幂

[第八章第 86 页，ℵ₀ 的方幂](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=98>)

> This follows from the case of the ratios

第 86 页从比的可列性谈到 ℵ₀ 的平方。一个比有多种整数对写法。下列证明直接编码有序对，再取正的有限次数作归纳。书中把等式写到所有归纳数，零次幂须单列。

### 2529

推论　[`countPairs`](../../PhilosophyLean/FregeRussellBooks.lean#L8511)

自然数有序对全体与自然数能一一配尽。

~~~text
Same(ℕ × ℕ, ℕ)
~~~

**范围**　包括含零的对，且没有约分。该证明独立于把数对拿来写比的办法。

### 2530

校读　[`positivePower`](../../PhilosophyLean/FregeRussellBooks.lean#L8534)

对每个 n，取 n＋1 个位置，各填一个自然数，填法与自然数等多。

~~~text
∀(n : ℕ) . Same(Fin(n + 1) → ℕ, ℕ)
~~~

**范围**　编码归纳从零个位置起，双射结论从一个位置起。第 86 页写任一归纳数，若含零，幂等式要加限制。

### 2531

校读　[`countableFinitePower`](../../PhilosophyLean/FregeRussellBooks.lean#L8556)

在 n 个位置上填自然数，全部填法能同自然数一一配尽恰好当 n 为正。没有位置时，全部填法同单项类等数。

~~~text
(∀(n : ℕ) . Same(Fin(n) → ℕ,ℕ) ↔ 0 < n) ∧ Same(Fin(0) → ℕ,𝟙)
~~~

**范围**　第 86 页写「任一归纳数」。依第三章，零也属归纳数。零次幂只有空函数，按书中办法作归纳须从一次幂起。

## 无穷类中移去等多项的余项

[第八章第 87 页，减、除和开方](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=99>)

> all give different results

先取去全体，再取去某个尾段，又取去奇数。要倒推原加项，看见被减量与减量的两个基数还不够。下文转到乘法和方幂，再试能否从结果倒推。

### 2532

例证　[`cutOff`](../../PhilosophyLean/FregeRussellBooks.lean#L8573)

任给 n，从 n 起的自然数尾段有 ℵ₀ 项，它的补类恰有 n 项。

~~~text
∀(n : ℕ) . AlephZero(λ(i : ℕ) . n ≤ i) ∧ numberExtension(λ(i : ℕ) . ¬(n ≤ i)) = numeral(ℕ, n)
~~~

**范围**　取 n 等于零就去掉全体。这里说留下哪一批，未定义单值减法。

### 2533

例证　[`removeOdds`](../../PhilosophyLean/FregeRussellBooks.lean#L8594)

存在一个自然数子类，它和补类都可与全体自然数配尽。

~~~text
∃(M : ℕ → Prop) . AlephZero(M) ∧ AlephZero(λ(x : ℕ) . ¬M(x))
~~~

**范围**　取去奇数还能余下可列无穷多。结论中只明写有这样的类。

### 2534

校读　[`timesFinite`](../../PhilosophyLean/FregeRussellBooks.lean#L8529)

自然数和任一有 n＋1 项的标准有限类作直积，仍与自然数等多。

~~~text
∀(n : ℕ) . Same(ℕ × Fin(n + 1), ℕ)
~~~

**范围**　第 87 页的任一有限乘数也须去掉零。给定积与一个因子，另一个因子可以有不同项数。

### 2535

例证　[`multipleRoots`](../../PhilosophyLean/FregeRussellBooks.lean#L8611)

自然数上的二值函数与自然数值函数能一一配尽，二元类却不能同自然数配尽。

~~~text
Same(ℕ → 𝔹, ℕ → ℕ) ∧ ¬Same(𝔹, ℕ)
~~~

**范围**　指数都取 ℵ₀ 时两个不同的底给出同样的幂。没有断言开每一种方都不唯一。

## 非归纳的类与能配尽真部分的类

[第八章第 87–88 页，回到第十二章第 127–130 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=100>)

> whether all infinite classes and cardinals are reflexive

本章称非归纳数为无穷数。第 88 页说，当时还不知道是否有类既非归纳、又不能同自己的真部分一一配尽。到第十二章，罗素明说可用乘法公理作证明。这里把证明中给许多子类同时选定代表的条件列出来。

### 2536

推论　[`reflectInfinite`](../../PhilosophyLean/FregeRussellBooks.lean#L8046)

若一类能同某真部分配尽，其数不属归纳数。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) . Reflects(F) ⟶ ¬InductiveNumber(numberExtension(F))
~~~

**范围**　该方向由数得完的类没有这种真部推出。另证 noFinite 把排中律明确列出，免借一般选择。

**相关校读证明**　[Selections.noRoom](../companion/Selections.md#s14) · [Selections.noFinite](../companion/Selections.md#s15)

### 2537

推论　[`containsAleph`](../../PhilosophyLean/FregeRussellBooks.lean#L8647)

只要全类能与真部分配尽，就存在从自然数到全类成员的单射。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) . Reflects(F) ⟶ (∃(f : ℕ → Subtype(F)) . Inj(f))
~~~

**范围**　从落在外面的一项沿对应走。这里把配对关系转成了函数。以关系保存同一结论的双向版本见 relationTest。

**相关校读证明**　[Selections.shift](../companion/Selections.md#s26) · [Selections.extract](../companion/Selections.md#s35) · [Selections.relationTest](../companion/Selections.md#s36)

### 2538

推论　[`reflectionWithSelections`](../../PhilosophyLean/FregeRussellBooks.lean#L8727)

假如能为同一底域上每个非归纳类指定一个成员，则任一这样的类能同某真部配尽。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) (take : Π(T : Noninductive(A)) . Subtype(val(T))) . ¬InductiveNumber(numberExtension(F)) ⟶ Reflects(F)
~~~

**范围**　依次删点的这个办法把所有非归纳类都交给选取者。第十二章用两次可数选择，见 doubleSelection 及明列逻辑前提的另证 twice。

### 2539

校读　[`classicalReflection`](../../PhilosophyLean/FregeRussellBooks.lean#L8752)

在本项目的经典 Lean 环境中，一类能够与真部配尽，恰好当它的数不是归纳数。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) . Reflects(F) ↔ ¬InductiveNumber(numberExtension(F))
~~~

**范围**　沿用环境中的选择来供给上一行的每次挑取。原文的保留要连同当时所问的证明条件读，单看这个无前提的双向式会误判。

## 移动最前面的若干偶数

[第九章第 89–90 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=101>)

> thin out this series

把二移到末尾，再把二和四依次移到末尾，正整数的总数不变，排在无穷列以后的项却依次增多。下面把移动前 n 个偶数的结果写成一条进列后接一个含 n 项的有限段。

### 2540

例证　[`finiteMove`](../../PhilosophyLean/FregeRussellBooks.lean#L8798)

把下标 1、3、…、2n−1 依次移到末尾，所得排列与一条进列后接 n 项同序。

~~~text
∀(n : ℕ) . Nonempty(Correlator(omegaTail(n), moved(n)))
~~~

**范围**　下标 i 表示书中的正整数 i＋1，移走的正是 2、4、…、2n。n＝0 时原列不动。

**相关校读证明**　[Frege.detachedLabel](../companion/Frege.md#s18)

## 按同序部分比较序型

[第九章第 90 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=102>)

> contains a part having the second number

第 90 页规定，若一个系列能在另一系列中找到与自身同序的部分，而反过来办不到，前者的序型就较小。这里先把同序部分写成保持并反映关系的单射，再核对更换同序代表的结果。

### 2541

概念与条件　[`embedPart`](../../PhilosophyLean/FregeRussellBooks.lean#L8765)

一一地嵌入且保持并反映关系，当且仅当能找出目标域的一个子类，使原关系的全域与限制在该子类上的关系全域同构。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (R : A → A → Prop) (S : B → B → Prop) . Embeds(R, S) ↔ (∃(D : B → Prop) . Nonempty(Correlator(R, onClass(S, D))))
~~~

**范围**　两端的孤立项也须进入对应。子类可为全体，也可隔项取。单向嵌入本身还没有严格大小。

### 2542

推论　[`copyComparison`](../../PhilosophyLean/FregeRussellBooks.lean#L8782)

把比较左边的关系换成一个经指定配对与之相似的关系，不改变严格较小的判断。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : 𝒰[w]) (R : A → A → Prop) (S : B → B → Prop) (T : C → C → Prop) (m : Correlator(R, S)) . Smaller(R, T) ↔ Smaller(S, T)
~~~

**范围**　两个方向的嵌入都要跟配对合成。这里固定了同一个右项。

## 良序嵌入自身时各项的位置

[第九章第 90 页，对读第 93 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=102>)

> not similar to any part of the first

罗素说，在一条进列后添上末项，就不能把整个新系列配到原进列的一部分。下条将证明用于任一良序。若有项被保序映射送到更前面，取最早的一项，它的像还会被送到更前面。

### 2543

推论　[`neverEarlier`](../../PhilosophyLean/FregeRussellBooks.lean#L8883)

在良序上保持严格先后的自映射，不能把任一项送到比它更早的地方。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . WellOrdered(R) ⟶ (∀(f : A → A) . (∀(x, y : A) . R(x, y) ⟶ R(f(x), f(y))) ⟶ (∀(x : A) . ¬R(f(x), x)))
~~~

**范围**　首个被提前的项的像也会被提前。只须单向保持严格先后。对非良序不能照搬第一反例法。

### 2544

推论　[`boundedCopy`](../../PhilosophyLean/FregeRussellBooks.lean#L8888)

若某关系可以嵌入一个良序，且像的每项都严格先于同一项 z，原关系严格较小。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (S : B → B → Prop) . WellOrdered(S) ⟶ (∀(f : A → B) (P : A → A → Prop) . Inj(f) ⟶ (∀(x, y : A) . P(x, y) ↔ S(f(x), f(y))) ⟶ (∀(z : B) . (∀(x : A) . S(f(x), z)) ⟶ Smaller(P, S)))
~~~

**范围**　假设能反向嵌入，合成自映射就会把 z 提前。仅仅漏掉一项不足以代替这个上界。

### 2545

推论　[`tailsStrict`](../../PhilosophyLean/FregeRussellBooks.lean#L8897)

在进列后分别接 n、k 项，若 n 小于 k，前一排法的序型严格较小。

~~~text
∀(n, k : ℕ) . n < k ⟶ Smaller(omegaTail(n), omegaTail(k))
~~~

**范围**　把两条进列对齐，短尾全部放到长尾的前 n 项。长尾尚有第 n＋1 项。

## 在进列首尾各添一项

[第九章第 90 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=102>)

> at the beginning of a progression

若把新项安在首位，每个老项都后退一格，仍是进列。留到所有老项之后，再也没有老项可以接在它后面。原文据此谈关系数加法的次序。

### 2546

例证　[`prependOne`](../../PhilosophyLean/FregeRussellBooks.lean#L8925)

在通常进列前接一项，所得和原列同序。

~~~text
Nonempty(Correlator(join(⊤, single, usual), usual))
~~~

**范围**　标签保留新旧项的区别。新项到零，第 i 个老项到 i＋1。

### 2547

例证　[`appendOne`](../../PhilosophyLean/FregeRussellBooks.lean#L8935)

通常进列严格小于在它末尾再加一项所得的序列。

~~~text
Smaller(usual, join(⊤, usual, single))
~~~

**范围**　这回老项在新列里全有共同的严格上界。该证明还排除了反向嵌入。

### 2548

例证　[`rearranged`](../../PhilosophyLean/FregeRussellBooks.lean#L932)

通常自然数序与把数值 2 挪到末尾所得的序，其关系数不同。

~~~text
relationNumber(usual) ≠ relationNumber(toEnd(2))
~~~

**范围**　此处载集从零起，直接按数值 2 定末项。上一种从一开始的下标约定不适用于本行。由末项能区分两序，单此未证严格大小。

## 所有奇数都放在偶数之前

[第九章第 90–91 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=103>)

> first all the odd numbers and then all the even ones

任取两个数，超过相应有限阶段后，它们的相对次序便和奇数全在前的排法一致。没有一个固定的有限阶段能把所有数对一次办完。这两句话的量词有别。

### 2549

例证　[`allMoves`](../../PhilosophyLean/FregeRussellBooks.lean#L8825)

两条自然数进列首尾相接，与先排包括零在内的偶数、再排奇数、各段内部按原先大小排列的整个自然数域同序。

~~~text
Nonempty(Correlator(twiceOmega, oddBlock))
~~~

**范围**　此处排列的是下标 i。若按原书把 i 读作正整数 i 加一，排在前面的偶下标恰好指正奇数，排在后面的奇下标才指正偶数。

**相关校读证明**　[Frege.afterAny](../companion/Frege.md#s21)

### 2550

推论　[`belowDouble`](../../PhilosophyLean/FregeRussellBooks.lean#L8910)

进列后接任意有限项，序型都严格小于接上一整条进列。

~~~text
∀(n : ℕ) . Smaller(omegaTail(n), twiceOmega)
~~~

**范围**　在第二块中把有限多个位置用了，仍能指出一个严格更晚的位置。不是将 n 换成一个最大自然数。

## 一列对子与前后相接的两列

[第九章第 91 页，对读《数学原理》卷三第 144 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=103>)

> a progression of couples

按罗素的约定，乘积的左因子数块，右因子给出每块内部的序。康托尔 1895 年第 502 页 §8 的写法反过来。比较式中的因子次序因此须回到各自定义。

### 2551

例证　[`couples`](../../PhilosophyLean/FregeRussellBooks.lean#L8983)

把两项为一对的各块依进列顺序接好，仍与通常进列同序。

~~~text
Nonempty(Correlator(lex(usual, finOrder(2)), usual))
~~~

**范围**　第 i 行两格配给 2i 与 2i＋1。下标从零算。

### 2552

推论　[`productOrder`](../../PhilosophyLean/FregeRussellBooks.lean#L9011)

一列对子严格小于一对依次接好的进列。

~~~text
Smaller(lex(usual, finOrder(2)), lex(finOrder(2), usual))
~~~

**范围**　这里先比有序对第一坐标。按《导论》写成 ω·2 小于 2·ω，按康托尔后期写法调换两式的因子。

## 奇数、它们的二倍、再取二倍

[第九章第 91–92 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=103>)

> a progression of progressions

按每个正整数能连续对半分几次来排层，同层再按去掉二因子后的奇数来排。罗素在这里称所得序型为 ω 的平方。

### 2553

例证　[`squareLayers`](../../PhilosophyLean/FregeRussellBooks.lean#L9037)

把 (i,j) 编为 2 的 i 次方乘 2j＋1，所得互异且列尽正整数。先比 i 再比 j 给出良序。

~~~text
Inj(λ(p : ℕ × ℕ) . 2 ^ π₁(p) · (2 · π₂(p) + 1)) ∧ (∀(n : ℕ) . 0 < n ⟶ (∃(p : ℕ × ℕ) . 2 ^ π₁(p) · (2 · π₂(p) + 1) = n)) ∧ WellOrdered(lex(usual, usual))
~~~

**范围**　零没有这样一层。整数标签只用来认出同一项，不能用标签自身的大小来代替层序。

## 逐块接合一列良序

[第九章第 92 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=104>)

> re-arranging the terms of a progression

罗素在第 92 页从重排进列得到的序型谈到 ω₁。这里取一张用自然数编号的表，每行给出自然数域上的一个良序。依次接合各行，再把块号和块内位置编回自然数，所得的良序比表中每一行都长。

### 2554

推论　[`outgrows`](../../PhilosophyLean/FregeRussellBooks.lean#L9067)

给定按自然数列出的任一族自然数域上的良序，总有同域的另一个良序严格大于族中的每一个。

~~~text
∀(U : ℕ → ℕ → ℕ → Prop) . (∀(n : ℕ) . WellOrdered(U(n))) ⟶ (∃(W : ℕ → ℕ → Prop) . WellOrdered(W) ∧ (∀(n : ℕ) . Smaller(U(n), W)))
~~~

**范围**　输入已经给出各个顺序关系本身。如果只给出一列序型，还要说明怎样取得代表。

### 2555

推论　[`unlistable`](../../PhilosophyLean/FregeRussellBooks.lean#L9085)

任给这样一列良序，都能构成一个自然数上的良序，其关系数和每项的关系数不同。

~~~text
∀(U : ℕ → ℕ → ℕ → Prop) . (∀(n : ℕ) . WellOrdered(U(n))) ⟶ (∃(W : ℕ → ℕ → Prop) . WellOrdered(W) ∧ (∀(n : ℕ) . relationNumber(U(n)) ≠ relationNumber(W)))
~~~

**范围**　排除用一列具体良序代表全部排法。这里还没有在 Lean 中定义第一不可数序数、基数或整个阿列夫系列。

## 倒排自然数与负整数

[第九章第 92–93 页，对读第 83、89–90 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=104>)

> negative integers in order of magnitude

把 n 对应到 −(n＋1)，零起自然数倒排，末项便对应 −1。每一项前面都另有一项。反过来从 −1 出发才是进列。

### 2556

反例　[`reverseNotWell`](../../PhilosophyLean/FregeRussellBooks.lean#L9131)

自然数按通常大小的逆序排列，得不到良序。

~~~text
¬WellOrdered(rev(usual))
~~~

**范围**　取整个载集，没有第一项。补证 opposed 表明这两列按第 90 页的比较法不可比。若将第 89 页的最小性限于良序，见 leastOrdinal。若只排除严格更小的无穷序列，见 minimal。

**相关校读证明**　[Exponents.inheritWell](../companion/Exponents.md#s16) · [Exponents.opposed](../companion/Exponents.md#s17) · [Exponents.leastOrdinal](../companion/Exponents.md#s18) · [Exponents.minimal](../companion/Exponents.md#s20)

## 良序中一组选定项以后的第一项

[第九章第 92–93 页，对读康托尔 1897 年 §12](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=105>)

> every sub-class

罗素给出一条条件。任取系列中的一些项，若有项在这些项之后，在它们之后便有第一项。他随后改用每个非空子类都有第一项来说明良序。用前一规定作归纳，到极限位置仍可继续。

### 2557

推论　[`nextOfSelection`](../../PhilosophyLean/FregeRussellBooks.lean#L9100)

良序中，若有项严格后于所选诸项，就有最先的这样一项。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . WellOrdered(R) ⟶ (∀(D : A → Prop) . (∃(x : A) . After(R, D, x)) ⟶ (∃(x : A) . Immediately(R, D, x)))
~~~

**范围**　取严格上界类的首项。选择可以空，此时取的是全体的首项。补证 wellBySelection 在严格全序上给出逆向。

**相关校读证明**　[Exponents.wellBySelection](../companion/Exponents.md#s19) · [Exponents.firstAndNext](../companion/Exponents.md#s21)

### 2558

推论　[`selectionInduction`](../../PhilosophyLean/FregeRussellBooks.lean#L9103)

在良序上，性质若属于首项，且能从任一非空选集的全体成员传到紧接它的项，就属于所有项。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . WellOrdered(R) ⟶ (∀(P : A → Prop) . (∀(x : A) . (∀(y : A) . ¬R(y, x)) ⟶ P(x)) ⟶ (∀(D : A → Prop) . (∃(x : A) . D(x)) ⟶ Included(D, P) ⟶ (∀(x : A) . Immediately(R, D, x) ⟶ P(x))) ⟶ (∀(x : A) . P(x)))
~~~

**范围**　传递只在紧接项存在时要求。首项已分列为条件，因而递推部分排除空选择。

**相关校读证明**　[Exponents.byInduction](../companion/Exponents.md#s22)

### 2559

推论　[`transfiniteInduction`](../../PhilosophyLean/FregeRussellBooks.lean#L941)

在良序上，若每一项都能从它以前各项有某性质推出它也有，便处处有该性质。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . WellOrdered(R) ⟶ (∀(P : A → Prop) . (∀(x : A) . (∀(y : A) . R(y, x) ⟶ P(y)) ⟶ P(x)) ⟶ (∀(x : A) . P(x)))
~~~

**范围**　首项之前没有项，前提自动满足。对有反例的情形取第一反例，所用经典反证见证明。

### 2560

反例　[`successorOnly`](../../PhilosophyLean/FregeRussellBooks.lean#L9114)

在进列后接一个末项，属于原进列这个性质从首项起能逐个紧邻地传下去，末项却没有它。

~~~text
[R : ℕ ⊎ 𝟙 → ℕ ⊎ 𝟙 → Prop ≔ join(⊤, usual, single)] [D : ℕ ⊎ 𝟙 → Prop ≔ λ(x : ℕ ⊎ 𝟙) . ∃(n : ℕ) . x = inl(n)] D(inl(0)) ∧ (∀(x, y : ℕ ⊎ 𝟙) . D(x) ⟶ R(x, y) ⟶ ¬(∃(z : ℕ ⊎ 𝟙) . R(x, z) ∧ R(z, y)) ⟶ D(y)) ∧ ¬D(inr(⋆)) ∧ Immediately(R, D, inr(⋆))
~~~

**范围**　末项正紧跟原进列这个全体。用全组选项的检验恰好能查出失败。

## 去掉有限小数的小数点

[第九章第 93–94 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=105>)

> transfer to the right

只取大于零、小于一且末尾多余的零已删的有限小数。先从 .1 开头，抹点会漏下 10 的倍数。再收 .1 以下的，并把开头的零搬到末尾，.0012 便给 1200。仍按原小数大小排标签。

### 2561

辅助引理　[`decimalBetween`](../../PhilosophyLean/FregeRussellBooks.lean#L9157)

设自然数 a、b、k 满足 a＜b≤10ᵏ。可在 a/10ᵏ 和 b/10ᵏ 之间插入一个以 10ᵏ⁺¹ 为分母的小数，其分子末位非零，且小于该分母。

~~~text
∀(a, b, k : ℕ) . a < b ⟶ b ≤ 10 ^ k ⟶ (∃(m : ℕ) . m mod 10 ≠ 0 ∧ m < 10 ^ (k + 1) ∧ a · 10 ^ (k + 1) < m · 10 ^ k ∧ m · 10 ^ k < b · 10 ^ (k + 1))
~~~

**范围**　允许输入端点为零和一。这步只证能插入。补证 Decimals.both、onNumbers 逐项还原原例中的正整数并传递小数次序。

**相关校读证明**　[Decimals.splitCode](../companion/Decimals.md#s1) · [Decimals.strip](../companion/Decimals.md#s2) · [Decimals.rangeExists](../companion/Decimals.md#s3) · [Decimals.sameRange](../companion/Decimals.md#s4) · [Decimals.equal](../companion/Decimals.md#s5) · [Decimals.assigned](../companion/Decimals.md#s6) · [Decimals.both](../companion/Decimals.md#s7) · [Decimals.restricted](../companion/Decimals.md#s8) · [Decimals.below](../companion/Decimals.md#s9) · [Decimals.writeAt](../companion/Decimals.md#s10) · [Decimals.ordered](../companion/Decimals.md#s11) · [Decimals.endpoint](../companion/Decimals.md#s14) · [Decimals.exampleOrder](../companion/Decimals.md#s15)

### 2562

例证　[`denseCountable`](../../PhilosophyLean/FregeRussellBooks.lean#L9142)

在自然数上有一个稠密的严格全序，它不良序。

~~~text
∃(W : ℕ → ℕ → Prop) . Serial(W) ∧ Dense(W) ∧ ¬WellOrdered(W)
~~~

**范围**　本行取第 94 页的另一个例子，用全部正的有理比作次序。前一个十进小数例子另有独立证明。

**相关校读证明**　[Decimals.between](../companion/Decimals.md#s12) · [Decimals.original](../companion/Decimals.md#s13) · [Decimals.infinitelyBetween](../companion/Decimals.md#s16) · [Decimals.onNumbers](../companion/Decimals.md#s17)

## 基数的和、积与幂

[第九章第 94 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=106>)

> the usual formal laws

加用标明出处的和，乘用有序对，幂用所有函数。谈基数时，各式的两端要能一一配尽。这里不要求配法保住次序。

### 2563

推论　[`cardComm`](../../PhilosophyLean/FregeRussellBooks.lean#L9176)

任意两个域的带标签的和调换加数、直积调换因子，都和各自原式等多。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) . Same(A ⊎ B, B ⊎ A) ∧ Same(A × B, B × A)
~~~

**范围**　交换位置有直接逆配法。对序列的和或积还需另查。

### 2564

推论　[`cardAssocDistrib`](../../PhilosophyLean/FregeRussellBooks.lean#L9231)

带标签的和与直积各自换括号不改项数。把左因子的和逐块展开也不改项数。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : 𝒰[w]) . Same((A ⊎ B) ⊎ C, A ⊎ (B ⊎ C)) ∧ Same((A × B) × C, A × (B × C)) ∧ Same((A ⊎ B) × C, A × C ⊎ B × C)
~~~

**范围**　等多可从保序的具体配法忘去关系得到。此处列出一个方向的分配。

### 2565

推论　[`cardPowers`](../../PhilosophyLean/FregeRussellBooks.lean#L9246)

同底两幂相乘与指数相加等多，同指数两幂相乘与底相乘等多，幂再取幂与指数相乘等多。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : 𝒰[w]) . Same((B → A) × (C → A), B ⊎ C → A) ∧ Same((C → A) × (C → B), C → A × B) ∧ Same(C → B → A, B × C → A)
~~~

**范围**　各句都是函数集的配尽。不能从本条读出下一页的关系幂律。补证 printedFails 用两列二值串检验第三式印本的指标次序。

**相关校读证明**　[Exponents.ordered](../companion/Exponents.md#s1) · [Exponents.outerFirst](../companion/Exponents.md#s2) · [Exponents.powerPower](../companion/Exponents.md#s3) · [Exponents.powerSum](../companion/Exponents.md#s4) · [Exponents.two](../companion/Exponents.md#s5) · [Exponents.areOrders](../companion/Exponents.md#s6) · [Exponents.twoPlaces](../companion/Exponents.md#s7) · [Exponents.onValues](../companion/Exponents.md#s8) · [Exponents.decode](../companion/Exponents.md#s9) · [Exponents.before](../companion/Exponents.md#s10) · [Exponents.manyRows](../companion/Exponents.md#s11) · [Exponents.noEmbedding](../companion/Exponents.md#s12) · [Exponents.unequal](../companion/Exponents.md#s13) · [Exponents.printedFails](../companion/Exponents.md#s14) · [Exponents.notWell](../companion/Exponents.md#s15)

## 若先后也要保留

[第九章第 94–95 页，对读《数学原理》卷二 \*166、\*176](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=107>)

> the order of the factors

积中先比哪个指标，决定哪一面可以分配。和的第一段、第二段若只分别出现在每一个小块内部，全部第一段的项就未必都在全部第二段以前。

### 2566

推论　[`sumAssoc`](../../PhilosophyLean/FregeRussellBooks.lean#L9202)

依次接 R、S、T，换加法括号得到保持并反映关系的一一配对。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : 𝒰[w]) (R : A → A → Prop) (S : B → B → Prop) (T : C → C → Prop) . Nonempty(Correlator(join(⊤, join(⊤, R, S), T), join(⊤, R, join(⊤, S, T))))
~~~

**范围**　每一项仍记得原属哪一块，块间关系照原先次序补全。

### 2567

推论　[`lexAssoc`](../../PhilosophyLean/FregeRussellBooks.lean#L9208)

先比第一坐标、同位再比第二、再比第三的关系积，换乘法括号不改关系型。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : 𝒰[w]) (R : A → A → Prop) (S : B → B → Prop) (T : C → C → Prop) . Nonempty(Correlator(lex(lex(R, S), T), lex(R, lex(S, T))))
~~~

**范围**　坐标的优先次序不变。证明不要求每个因子先是良序。

### 2568

推论　[`sumFirst`](../../PhilosophyLean/FregeRussellBooks.lean#L9223)

第一坐标取两段的和，先作积再按这两段分开，与分别作积再接好同型。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : 𝒰[w]) (R : A → A → Prop) (S : B → B → Prop) (T : C → C → Prop) . Nonempty(Correlator(lex(join(⊤, R, S), T), join(⊤, lex(R, T), lex(S, T))))
~~~

**范围**　每个第一段的块都在第二段的所有块以前。按罗素的次序是 (β＋γ)α 一式。

### 2569

反例　[`sumSecondFails`](../../PhilosophyLean/FregeRussellBooks.lean#L9260)

第一坐标为通常进列，第二坐标取两个单项的和。所得积和把两份分别作积的结果接起来不同序。

~~~text
¬Nonempty(Correlator(lex(usual, join(⊤, single, single)), join(⊤, lex(usual, single), lex(usual, single))))
~~~

**范围**　左边仍是进列，右边是前后两条进列。反驳 α(β＋γ) 的普遍分配，有限例子可以碰巧相同。

## 按次序规定的极限

[第十章第 97 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=109>)

> purely ordinal notion

罗素用最小无穷基数 ℵ₀ 说明极限的次序意义。有限数无论增大多少，同 ℵ₀ 的数量之差始终是无穷的。在基数的大小次序中，紧接在全部有限数之后的就是 ℵ₀。

### 2570

例证　[`finiteToInfinite`](../../PhilosophyLean/FregeRussellBooks.lean#L9288)

在自然数列末尾接上一个新项，原来全体自然数的上极限就是所接的新项。

~~~text
upper(join(⊤, usual, single), λ(x : ℕ ⊎ 𝟙) . ∃(n : ℕ) . x = inl(n), inr(⋆))
~~~

**范围**　只取大小排列所用的序型。没有计算无穷基数同有限数之差。

## 一般关系中的极小项与上极限

[第十章第 98 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=110>)

> those members of the field

先在原类中取出属于关系 P 的域的那些成员。把域中满足以下条件的后项收在一起，即每个取出的成员都同该后项有 P 关系。在这些项中取没有更早一项的极小项。原类没有极大项时，所得各项都叫它的上极限。这里按一般关系给出定义，可以有多个极小项。

### 2571

例证　[`brokenBranches`](../../PhilosophyLean/FregeRussellBooks.lean#L9307)

若自然数间只有零到一、二到三两条箭头，零和二都是空类的上极限。

~~~text
[Q : ℕ → ℕ → Prop ≔ λ(x, y : ℕ) . x = 0 ∧ y = 1 ∨ x = 2 ∧ y = 3] upper(Q, λ(x : ℕ) . ⊥, 0) ∧ upper(Q, λ(x : ℕ) . ⊥, 2)
~~~

**范围**　极小项不必比另一极小项更早。用空类检验没有极大项时怎样取后项。

### 2572

推论　[`minimumUnique`](../../PhilosophyLean/FregeRussellBooks.lean#L9299)

域中任意相异两项至少有一个方向的关系，则同一类的任意两个极小项相同。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) (R : A → A → Prop) . (∀(x, y : A) . inField(R, x) ⟶ inField(R, y) ⟶ x ≠ y ⟶ R(x, y) ∨ R(y, x)) ⟶ (∀(x, y : A) . minimumAt(R, F, x) ⟶ minimumAt(R, F, y) ⟶ x = y)
~~~

**范围**　不要求传递，没断言极小项一定存在。换方向可查极大项。

### 2573

推论　[`sequentLimit`](../../PhilosophyLean/FregeRussellBooks.lean#L9316)

严格全序且各项都在域内时，无极大项而取最小的严格后项，恰好等于在全类之后且任一更早的域内项都早于某个类内项。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) (R : A → A → Prop) . Serial(R) ⟶ (∀(x : A) . inField(R, x)) ⟶ (∀(z : A) . upper(R, F, z) ↔ upperLimit(R, F, z))
~~~

**范围**　把第 98 页相对一般关系的写法接到第 99 页。孤立项已由前提排除。

**相关校读证明**　[Cantor.earlier](../companion/Cantor.md#s39) · [Cantor.later](../companion/Cantor.md#s40) · [Cantor.isolated](../companion/Cantor.md#s41) · [Cantor.branched](../companion/Cantor.md#s42) · [Cantor.fork](../companion/Cantor.md#s43)

## 类所定的前段与第七章的有理段

[第十章第 98 页末至第 99 页首](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=110>)

> segment of

第十章收进所有在类中某项以前的项。第七章定义有理段还要求段中每一项后面都有本段中的另一项。以下检验在什么条件下，按前一种办法所得的段也满足后一条要求。

### 2574

推论　[`recoverSegment`](../../PhilosophyLean/FregeRussellBooks.lean#L9349)

若 F 向下封闭且其中每项都还有较晚的成员，收集它的所有严格前项恰好得到 F。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) (R : A → A → Prop) . Segment(R, F) ⟶ below(R, F) = F
~~~

**范围**　所以七章的每个段都可以由一个类规定，取自己就够了。

### 2575

反例　[`segmentException`](../../PhilosophyLean/FregeRussellBooks.lean#L9359)

在自然数列中，单项类 {1} 的所有严格前项合起来不合第七章的段条件。

~~~text
¬Segment(usual, below(usual, λ(n : ℕ) . n = 1))
~~~

**范围**　只收下零，无法在段内继续一步。第 98 页末那句话若不限关系，就会多说。

### 2576

推论　[`segmentWhenDense`](../../PhilosophyLean/FregeRussellBooks.lean#L9352)

在稠密的严格全序里，任一类的严格前项全体都是第七章意义的段。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . Serial(R) ⟶ Dense(R) ⟶ (∀(F : A → Prop) . Segment(R, below(R, F)))
~~~

**范围**　若 x 早于某成员 y，就在两者之间再取一个前项。稠密性补上了上例缺的那一步。

## 二分之一、四分之三、八分之七所定的前段

[第十章第 99 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=111>)

> all proper fractions

合并二分之一、四分之三、八分之七等各项的前段，与一的前段比较。要证明两者一样，给定任一小于一的正比，都要能在表里找到越过它的项。

### 2577

例证　[`dyadicBoundary`](../../PhilosophyLean/FregeRussellBooks.lean#L9382)

正比列里，形如 1 − 1/2ⁿ⁺¹ 的各项，以一为边界。

~~~text
Boundary(lt, λ(z : Point) . ∃(n : ℕ) . z = nearing(n), unity)
~~~

**范围**　n 从零起。证明用给定真分数的分母挑一个二次幂，使表中那一项超过它。

### 2578

例证　[`dyadicLimit`](../../PhilosophyLean/FregeRussellBooks.lean#L9406)

对同一批正比，一还满足上极限条件。

~~~text
upper(lt, λ(z : Point) . ∃(n : ℕ) . z = nearing(n), unity)
~~~

**范围**　还须查一自己从未列入。若将一写入，前项总和不变，上极限却会转成最大项。

## 边界、最大项与上极限

[第十章第 99 页中](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=111>)

> whose predecessors

若一点的全部前项恰好组成原类所定的前段，这一点就是边界。边界属于原类时称为最大项，不属于原类时称为上极限。罗素把缺少边界的分割称为缺口。

### 2579

推论　[`maximumOrLimit`](../../PhilosophyLean/FregeRussellBooks.lean#L960)

严格全序里，给定 F 的边界，它或在 F 中且其后没有 F 项，或在 F 外、在所有 F 项之后且每个更早的点后面都还有 F 项。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . Serial(R) ⟶ (∀(F : A → Prop) (b : A) . Boundary(R, F, b) ⟶ F(b) ∧ (∀(x : A) . F(x) ⟶ ¬R(b, x)) ∨ ¬F(b) ∧ (∀(x : A) . F(x) ⟶ R(x, b)) ∧ (∀(x : A) . R(x, b) ⟶ (∃(y : A) . F(y) ∧ R(x, y))))
~~~

**范围**　从已有边界往下分两种归属。前提没许诺各类皆有边界。

### 2580

推论　[`upperBoundary`](../../PhilosophyLean/FregeRussellBooks.lean#L9336)

严格全序各项皆入域时，z 是 F 的上极限，当且仅当它是 F 的边界且不属于 F。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) (R : A → A → Prop) . Serial(R) ⟶ (∀(x : A) . inField(R, x)) ⟶ (∀(z : A) . upper(R, F, z) ↔ Boundary(R, F, z) ∧ ¬F(z))
~~~

**范围**　把上极限的两套判准接起来。空类在这里仍允许。

## 序数列的极限点与端点

[第十章第 99 页末至第 100 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=112>)

> no immediate predecessors

罗素把一列所含各子类的上极限收在一起。在按此法相继列出的两行序数里，首项 1 都保留下来。他又说良序没有下极限点，同时提及末项。允许空子类取得上极限时，在反向次序中也要计入它给出的下极限。

### 2581

推论　[`limitPoint`](../../PhilosophyLean/FregeRussellBooks.lean#L9419)

严格全序且各项皆入域，z 是 F 的某子类的上极限，当且仅当对每个早于 z 的 x，在 x 和 z 之间都能找到 F 项。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) (R : A → A → Prop) . Serial(R) ⟶ (∀(x : A) . inField(R, x)) ⟶ (∀(z : A) . derived(R, F, z) ↔ (∀(x : A) . R(x, z) ⟶ (∃(y : A) . F(y) ∧ R(x, y) ∧ R(y, z))))
~~~

**范围**　z 若为首项，右边没有要检查的 x。左边取空子类。

### 2582

推论　[`denseDerived`](../../PhilosophyLean/FregeRussellBooks.lean#L9445)

若 R 是严格全序，且每个对象都属于 R 的关系域，则 R 稠密，当且仅当全域中的每一点都是全域的上极限点。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . Serial(R) ⟶ (∀(x : A) . inField(R, x)) ⟶ (Dense(R) ↔ (∀(x : A) . derived(R, λ(x′ : A) . ⊤, x)))
~~~

**范围**　方向固定为从前面逼近。对每个点各任选一边所得的条件要弱。

### 2583

校读　[`noLowerExceptEnd`](../../PhilosophyLean/FregeRussellBooks.lean#L9435)

各项皆入域的良序里，x 是全域的下极限点，当且仅当 x 后面已经没有项。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . WellOrdered(R) ⟶ (∀(x : A) . inField(R, x)) ⟶ (∀(x : A) . derived(rev(R), λ(x′ : A) . ⊤, x) ↔ (∀(y : A) . ¬R(x, y)))
~~~

**范围**　末项由空类见证。若规定见证非空，就要连上极限点名单里的首项一起删去。参看补证 edges、witness、noLower。

**相关校读证明**　[Cantor.empty](../companion/Cantor.md#s29) · [Cantor.edges](../companion/Cantor.md#s30) · [Cantor.witness](../companion/Cantor.md#s31) · [Cantor.noLower](../companion/Cantor.md#s32)

## 稠密性与每一子类的边界

[第十章第 100–101 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=113>)

> every sub-class of the field

罗素设想两条直线恰在缺口处相交，指出按大小排的正比虽在任意两项间总有别项，仍有这类缺口。他先要求每个子类都有边界，再加上稠密性。在良序的例子中，全域也算一个子类。

### 2584

例证　[`ratioGap`](../../PhilosophyLean/FregeRussellBooks.lean#L9466)

正比之间总有正比，仍有正比子类在这列里没有边界。

~~~text
Dense(lt) ∧ ¬Complete(lt)
~~~

**范围**　以平方小于二的下段检验。结论只涉及这列，几何图景还要给相交的定义。

### 2585

推论　[`wellBoundedClass`](../../PhilosophyLean/FregeRussellBooks.lean#L9475)

良序中，若有一个点使 F 没有比它更晚的成员，则 F 有边界。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) (R : A → A → Prop) . WellOrdered(R) ⟶ (∃(x : A) . ∀(y : A) . F(y) ⟶ ¬R(x, y)) ⟶ (∃(a : A) . Boundary(R, F, a))
~~~

**范围**　在所有这类上界中取最初的一个。上界自己可以在 F 里。

### 2586

反例　[`wellWithoutTop`](../../PhilosophyLean/FregeRussellBooks.lean#L9469)

自然数按通常次序成良序，仍不满足每个子类都有边界。

~~~text
WellOrdered(usual) ∧ ¬Complete(usual)
~~~

**范围**　取自然数全体。罗素这里省去的末项问题，《数学原理》第三卷第 1 页有明说。

**相关校读证明**　[Cantor.endpointTest](../companion/Cantor.md#s27) · [Cantor.top](../companion/Cantor.md#s28)

### 2587

推论　[`completeReverse`](../../PhilosophyLean/FregeRussellBooks.lean#L9489)

严格全序里每一子类都有上边界，则倒转次序后每一子类也有上边界。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . Serial(R) ⟶ Complete(R) ⟶ Complete(rev(R))
~~~

**范围**　这才给出原方向的下边界。倒转的是整列，不能只换一个子类的最大和最小。

## 循环九与相应有限小数相邻的排列

[第十章第 102 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=114>)

> recurring 9

罗素设想把通常表示同一数的两种小数写法各排在一处。循环九的一项可从左逼近，紧随它的有限小数可从右逼近。两项都是极限点，其间却没有第三项。

### 2588

例证　[`splitOneSided`](../../PhilosophyLean/FregeRussellBooks.lean#L9736)

每个正比拆成先后两个副本，所得严格全序并不稠密，每项却都是上极限点或下极限点。

~~~text
Serial(splitOrder) ∧ ¬Dense(splitOrder) ∧ (∀(x : Point × Fin(2)) . derived(splitOrder, λ(x′ : Point × Fin(2)) . ⊤, x) ∨ derived(rev(splitOrder), λ(x′ : Point × Fin(2)) . ⊤, x))
~~~

**范围**　在各处都造一对紧邻项，保留例子所需的次序。没有声称这就是十进表示的全体。

## 闭合性与进列、退列的极限

[第十章第 103 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=115>)

> every progression or regression

在较大的序列内，可以考察所取的部分是否含有它在大列中的全部极限点。对一列本身，罗素用其中每一进列和退列都有极限来规定闭合。康托尔 1895 年第 508–510 页在这里先限于第一阶的上行和下行基本列。

### 2589

推论　[`closedFromComplete`](../../PhilosophyLean/FregeRussellBooks.lean#L9676)

若严格全序中每项都在关系的域内，且每一子类都有边界，那么在这个域中，以自然数为下标的每一严格上升序列都有上极限。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . Serial(R) ⟶ (∀(x : A) . inField(R, x)) ⟶ Complete(R) ⟶ ClosedSide(R)
~~~

**范围**　值域没有最大项，边界不在其中。退列另用逆序。康托尔的逐项条件见补证 agreesWithLimit。

**相关校读证明**　[Cantor.agreesWithLimit](../companion/Cantor.md#s33) · [Cantor.principal](../companion/Cantor.md#s35) · [Cantor.closure](../companion/Cantor.md#s36)

## 可列无穷中介类

[第十章第 103 页末至第 104 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=116>)

> median class

罗素取实数中的有理数为例。任意两个不同的实数之间，都有属于同一可列无穷类的项。这个类称为中介类。用其中各项与某个实数的先后关系，可以在序列中定出这个实数的位置。

### 2590

推论　[`rationalMedian`](../../PhilosophyLean/FregeRussellBooks.lean#L9558)

全体正比下段按真包含排列，任意两个不同段之间都有以某正比为界的下段。

~~~text
Median(before, rationalReals)
~~~

**范围**　先找大段里不在小段的比，还得在大段里再往上走一步，才好把中间的段跟小段分开。

### 2591

推论　[`allCutsCantorian`](../../PhilosophyLean/FregeRussellBooks.lean#L9571)

全体正比下段各子类有边界，并且含一个可列无穷的中介类。

~~~text
Cantorian(before)
~~~

**范围**　包括空段和全段。前条负责插入，正比同它的有理下段逐一对应才给出项数。

**相关校读证明**　[Cantor.asCuts](../companion/Cantor.md#s23) · [Cantor.transfer](../companion/Cantor.md#s24) · [Cantor.ends](../companion/Cantor.md#s26)

### 2592

推论　[`cofinalList`](../../PhilosophyLean/FregeRussellBooks.lean#L9643)

有可列无穷中介类的严格全序里，F 非空且其中每项之后仍有成员，则可取 F 内一条进列，使它跟整个 F 的严格前项全体相同。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) (R : A → A → Prop) . Serial(R) ⟶ CountedMedian(R) ⟶ (∃(x : A) . F(x)) ⟶ (∀(x : A) . F(x) ⟶ (∃(y : A) . F(y) ∧ R(x, y))) ⟶ (∃(f : ℕ → A) . Ascends(R, f) ∧ Included(values(f), F) ∧ below(R, values(f)) = below(R, F))
~~~

**范围**　依次查表中各点，在可能时选到该点以上，还要越过上一次所选。得到逐步赶过 F 的列，不必列尽 F。

### 2593

推论　[`borderFromClosed`](../../PhilosophyLean/FregeRussellBooks.lean#L9684)

在有可列无穷中介类的严格全序中，若每条进列都有上极限，则每个非空子类 F 都有边界。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) (R : A → A → Prop) . Serial(R) ⟶ CountedMedian(R) ⟶ ClosedSide(R) ⟶ (∃(x : A) . F(x)) ⟶ (∃(x : A) . Boundary(R, F, x))
~~~

**范围**　有最大项就用它，否则用前条抽出的进列。空类留到反序另办。

### 2594

推论　[`everyApproach`](../../PhilosophyLean/FregeRussellBooks.lean#L9696)

有可列无穷中介类的严格全序里，凡确有前项的点都能成为一条进列的上极限。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . Serial(R) ⟶ CountedMedian(R) ⟶ (∀(x : A) . (∃(y : A) . R(y, x)) ⟶ SeqLimit(R, x))
~~~

**范围**　对该点的前项全体抽列。首项不能从左这样接近。

## 康托尔连续性的两种表述

[第十章第 104 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=116>)

> all similar

罗素把完美性和可列无穷中介类合起来，又将这两项改述为戴德金连续性和可列无穷中介类。这里先证明改述成立，再以实数段对的字典序说明戴德金连续性本身仍容许可列无穷中介类缺失。符合完整条件的序列相似的证明另见 Continuity。

### 2595

推论　[`cantorTest`](../../PhilosophyLean/FregeRussellBooks.lean#L9708)

在严格全序内，每一子类都有边界且有可列无穷的中介类，当且仅当它完美且有这样的中介类。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . Serial(R) ⟶ (Cantorian(R) ↔ Perfect(R) ∧ CountedMedian(R))
~~~

**范围**　每点可从至少一侧用进列或退列达到，两方向的列又各有极限。空类的上边界由逆序全域的边界给出。相似性另证。

**相关校读证明**　[Cantor.samples](../companion/Cantor.md#s1) · [Cantor.left](../companion/Cantor.md#s2) · [Cantor.right](../companion/Cantor.md#s3) · [Cantor.lastFinite](../companion/Cantor.md#s4) · [Cantor.room](../companion/Cantor.md#s5) · [Cantor.available](../companion/Cantor.md#s6) · [Cantor.samePast](../companion/Cantor.md#s7) · [Cantor.makeGreedy](../companion/Cantor.md#s8) · [Cantor.agrees](../companion/Cantor.md#s9) · [Cantor.slide](../companion/Cantor.md#s10) · [Cantor.separated](../companion/Cantor.md#s11) · [Cantor.getsTurn](../companion/Cantor.md#s12) · [Cantor.covers](../companion/Cantor.md#s13) · [Cantor.permutation](../companion/Cantor.md#s14) · [Cantor.deterministic](../companion/Cantor.md#s15) · [Cantor.reindex](../companion/Cantor.md#s16) · [Cantor.test](../companion/Cantor.md#s17) · [Cantor.compare](../companion/Cantor.md#s18) · [Cantor.extendOne](../companion/Cantor.md#s19) · [Cantor.only](../companion/Cantor.md#s20) · [Cantor.extend](../companion/Cantor.md#s21) · [Cantor.allSimilar](../companion/Cantor.md#s22) · [Cantor.exactly](../companion/Cantor.md#s25) · [Cantor.notLeast](../companion/Cantor.md#s34) · [Cantor.perfectMatch](../companion/Cantor.md#s37) · [Cantor.sectionEleven](../companion/Cantor.md#s38) · [Instants.eliminate](../companion/Instants.md#s1) · [Instants.crossing](../companion/Instants.md#s2) · [Instants.inhabitedClass](../companion/Instants.md#s3) · [Instants.pair](../companion/Instants.md#s4) · [Instants.noSelf](../companion/Instants.md#s5) · [Instants.includeWhen](../companion/Instants.md#s6) · [Instants.connects](../companion/Instants.md#s7) · [Instants.series](../companion/Instants.md#s8) · [Instants.necessary](../companion/Instants.md#s9) · [Instants.itself](../companion/Instants.md#s10) · [Instants.fixed](../companion/Instants.md#s11) · [Instants.first](../companion/Instants.md#s12) · [Instants.oneInitial](../companion/Instants.md#s13) · [Instants.covers](../companion/Instants.md#s14) · [Instants.recovers](../companion/Instants.md#s15) · [Instants.interval](../companion/Instants.md#s16) · [Instants.fills](../companion/Instants.md#s17) · [Instants.earlyInitial](../companion/Instants.md#s18) · [Instants.precursors](../companion/Instants.md#s19) · [Instants.impliesL](../companion/Instants.md#s20) · [Instants.impliesW](../companion/Instants.md#s21) · [Instants.coincidences](../companion/Instants.md#s22) · [Instants.result](../companion/Instants.md#s23) · [Instants.basic](../companion/Instants.md#s24) · [Instants.transversal](../companion/Instants.md#s25) · [Instants.both](../companion/Instants.md#s26) · [Instants.starts](../companion/Instants.md#s27) · [Instants.cycle](../companion/Instants.md#s28) · [Instants.four](../companion/Instants.md#s29) · [Instants.copiesDense](../companion/Instants.md#s30) · [Instants.allThree](../companion/Instants.md#s31) · [Instants.unequal](../companion/Instants.md#s32) · [Instants.notBeginning](../companion/Instants.md#s33) · [Instants.window](../companion/Instants.md#s34) · [Instants.maximal](../companion/Instants.md#s35) · [Instants.five](../companion/Instants.md#s36) · [Instants.specific](../companion/Instants.md#s37) · [Instants.someGroup](../companion/Instants.md#s38) · [Instants.persists](../companion/Instants.md#s39) · [Instants.distinct](../companion/Instants.md#s40) · [Instants.longFacts](../companion/Instants.md#s41) · [Instants.limitFixed](../companion/Instants.md#s42) · [Instants.selfTest](../companion/Instants.md#s43)

### 2596

反例　[`strictContinuity`](../../PhilosophyLean/FregeRussellBooks.lean#L9581)

把全体正比的开下段的有序对按字典序排，得到稠密的严格全序，其中每个子类都有边界，却没有可列无穷的中介类。

~~~text
Serial(lex(before, before)) ∧ Complete(lex(before, before)) ∧ Dense(lex(before, before)) ∧ ¬Cantorian(lex(before, before))
~~~

**范围**　这些下段包含表无理数的段，也包括空段和全段。每一行内部都须有中介项。若能列完中介项，取第一坐标就能列尽全体正比的开下段。

## 连续函数与间断函数的数目

[第十一章第 108 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=120>)

> infinitely more discontinuous functions

罗素列出平方、对数、正弦等函数，又举出取 x 下方相邻整数的阶梯函数。他断言间断函数多得多。这一页未计算两类函数的基数。下面取两个有理下段之间的开区间作输入和值的共同范围，分别计算两类自映射的基数。

### 2597

推论　[`lineComplete`](../../PhilosophyLean/FregeRussellBooks.lean#L11886)

两个指定有理下段之间的开区间中，每一个非空且在区间内有上界的子类，在其中有边界。

~~~text
∀(x, y : Point) . BoundedComplete(prior[x:=x,y:=y])
~~~

**范围**　用的是有界完备性。两端若没有按先后给好，开区间空，命题仍然成立。关系 prior 的隐参数是端点 x 和 y，展示式在需要处用方括号指明。

### 2598

推论　[`sampleDetermines`](../../PhilosophyLean/FregeRussellBooks.lean#L11759)

没有端点的严格全序中，若一张自然数表在每对有先后的项之间都有值，两处处连续的自映射在该表上取值相同就相同。

~~~text
∀(A : 𝒰[u]) (Q : A → A → Prop) . Serial(Q) ⟶ (∀(x : A) . Interior(Q, x)) ⟶ (∀(s : ℕ → A) . Samples(Q, s) ⟶ (∀(g, h : A → A) . Everywhere(Q, g) ⟶ Everywhere(Q, h) ⟶ (∀(n : ℕ) . g(s(n)) = h(s(n))) ⟶ g = h))
~~~

**范围**　任一处分开的两个值可用中间项分辨，再将两端的试验区间同时缩到一个表项处。

### 2599

推论　[`continuousSize`](../../PhilosophyLean/FregeRussellBooks.lean#L11800)

设 Q 是严格全序，每一点都有前项和后项。给定一列样本，任意两个有先后之分的点之间都有样本项。若全域同自然数子集全体等大，则处处连续的自映射全体也同全域等大。

~~~text
∀(A : 𝒰[u]) (Q : A → A → Prop) . Serial(Q) ⟶ (∀(x : A) . Interior(Q, x)) ⟶ (∀(s : ℕ → A) . Samples(Q, s) ⟶ Same(ℕ → Prop, A) ⟶ Same(A, Good(Q)))
~~~

**范围**　用表上所有值给出一个方向的编码，常值函数给另一个方向。没有说任一列取值都能延拓。

### 2600

推论　[`discontinuousCoding`](../../PhilosophyLean/FregeRussellBooks.lean#L11815)

无端点的稠密严格全序中，若全域可单射到 a 以后的部分，全域的各子集就可单射到不处处连续的自映射中。

~~~text
∀(A : 𝒰[u]) (Q : A → A → Prop) (a : A) . Serial(Q) ⟶ (∀(x : A) . Interior(Q, x)) ⟶ Dense(Q) ⟶ (∀(place : A → A) . Inj(place) ⟶ (∀(x : A) . Q(a, place(x))) ⟶ (∃(code : (A → Prop) → Bad(Q)) . Inj(code)))
~~~

**范围**　在 a 左侧给同一值，a 处另取较大的值，往右才记下所选子集。a 处已经确保间断。

### 2601

推论　[`moreDiscontinuous`](../../PhilosophyLean/FregeRussellBooks.lean#L11924)

两端有先后的有理下段之间，处处连续的自映射与开区间等大，其余自映射与区间的幂集等大，两类函数不同大。

~~~text
∀(x, y : Point) . lt(x, y) ⟶ ([Q : Line(x, y) → Line(x, y) → Prop ≔ prior] Same(Line(x, y), Good(Q)) ∧ Same(Line(x, y) → Prop, Bad(Q)) ∧ ¬Same(Good(Q), Bad(Q)))
~~~

**范围**　“不连续”在此取至少一点失去连续。没有把这句读成每一点都失去连续。

## sin(1/x) 在零附近的振荡

[第十一章第 108 页末至第 109 页及第 111 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=121>)

> infinite number of oscillations

罗素让 x 从正侧趋于零，指出在任意小的区间里仍有无穷多次振荡。给零另配一个值也无法消除间断。第 111 页重取此例时明定从下方趋近零，本项采用后一方向。他还列出有限多个间断点、可列无穷多个间断点和处处间断的情形。

### 2602

推论　[`alternatingPeaks`](../../PhilosophyLean/FregeRussellBooks.lean#L11466)

若值列严格全序，a 确有前项，左侧的值夹在 b 与 c 之间，b 早于 c，且一列点最终进入每个左尾段，偶号取 b、奇号取 c，则左侧最终振荡恰为含端点的整段，没有左极限。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (b, c : B) (f : A → B) . Serial(P) ⟶ (∃(y : A) . Q(y, a)) ⟶ P(b, c) ⟶ (∀(x : A) . Q(x, a) ⟶ Weak(P, b, f(x)) ∧ Weak(P, f(x), c)) ⟶ (∀(u : ℕ → A) . (∀(y : A) . Q(y, a) ⟶ (∃(n : ℕ) . ∀(m : ℕ) . n ≤ m ⟶ Tail(Q, a, y, u(m)))) ⟶ (∀(n : ℕ) . f(u(2 · n)) = b ∧ f(u(2 · n + 1)) = c) ⟶ (∀(z : B) . Swing(Q, P, f, a, z) ↔ Weak(P, b, z) ∧ Weak(P, z, c)) ∧ ¬(∃(z : B) . Side(Q, P, f, a, z)))
~~~

**范围**　原定理把交替和趋近列作前提。补证 phases 验正弦例的峰点位置和交替递推，正弦值界和半周期反号须另给。

**相关校读证明**　[Limits.scale](../companion/Limits.md#s19) · [Limits.up](../companion/Limits.md#s20) · [Limits.arrive](../companion/Limits.md#s21) · [Limits.phases](../companion/Limits.md#s22)

### 2603

例证　[`arbitraryBreaks`](../../PhilosophyLean/FregeRussellBooks.lean#L12062)

无端点的严格全序有一张表命中每个开间隔，就能先固定一列互异的点，再对任一选号法造出间断点恰为所选各点的自映射。

~~~text
∀(A : 𝒰[u]) (Q : A → A → Prop) . Serial(Q) ⟶ (∀(x : A) . Interior(Q, x)) ⟶ (∀(s : ℕ → A) . Samples(Q, s) ⟶ (∃(u : ℕ → A) . Inj(u) ∧ (∀(K : ℕ → Prop) . ∃(g : A → A) . ∀(x : A) . ¬ContinuousAt(Q, Q, g, x) ↔ (∃(n : ℕ) . K(n) ∧ x = u(n)))))
~~~

**范围**　这列专门取成局部孤立。量词先给一列，未说任意指定的点列都能照此手续处理。

### 2604

例证　[`nowhereContinuous`](../../PhilosophyLean/FregeRussellBooks.lean#L12141)

以有先后的两个有理下段之间的开区间为域和值域，可造一个处处不连续的函数。

~~~text
∀(x, y : Point) . lt(x, y) ⟶ (∃(g : Line(x, y) → Line(x, y)) . ∀(t : Line(x, y)) . ¬ContinuousAt(prior, prior, g, t))
~~~

**范围**　每一小段都有上表和未上表的点，分配两个不同值。只须一张稠密表及其补集都稠密。

## 先定输出差，再找输入半径

[第十一章第 109–110 页，参狄尼 §30](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=121>)

> the prescribed tiny amount

纸本先写 σ，再 ε，再任取数值上小于 ε 的 δ。要使 f(a＋δ) 与 f(a) 之差的绝对值小于 σ。电子文本在此混了几个字母。德译本第 50 页及 1878 年初版第 37 页可对读。

### 2605

推论　[`prescribedTolerance`](../../PhilosophyLean/FregeRussellBooks.lean#L11230)

若变元和值各自的指定邻域同开区间可相互细化，则开区间连续等价于对每一输出要求 σ，能找到一档输入范围 ε，让其中所有点的值都合乎 σ。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (I : 𝒰[w]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (f : A → B) (J : 𝒰) (N : I → A → A → Prop) (M : J → B → B → Prop) . Basis(Q, N) ⟶ Basis(P, M) ⟶ (ContinuousAt(Q, P, f, a) ↔ (∀(σ : J) . ∃(ε : I) . ∀(t : A) . N(ε, a, t) ⟶ M(σ, f(a), f(t))))
~~~

**范围**　邻域基是前提。给定的那档输入不能随其内待查的点改换。否定取到哪一层见补证 failure 和 oneBad。

**相关校读证明**　[Limits.failure](../companion/Limits.md#s1) · [Limits.wide](../companion/Limits.md#s2) · [Limits.oneBad](../companion/Limits.md#s27)

## 从左趋近时反复达到的阈值

[第十一章第 110–111 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=123>)

> ultimate section

y 任取在 a 前面，每回只看从 y 起、到 a 以前的值。每一回都能找不少于 z 的值，就把 z 收入最终下截段。都能找不多于 z 的值，就收入最终上截段。两次可用不同的点。

### 2606

推论　[`outsideSection`](../../PhilosophyLean/FregeRussellBooks.lean#L11252)

值列严格全序时，z 不在最终下截段中，恰好表示从某个起点到 a 以前，函数值一直严格低于 z。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (z : B) (f : A → B) . Serial(P) ⟶ (¬Ultimate(Q, P, f, a, z) ↔ Finally(Q, a, λ(x : A) . P(f(x), z)))
~~~

**范围**　把每段都能找一个见证的否定变成某段上逐个排除。另一段的结论倒转值序读。

**相关校读证明**　[Limits.common](../companion/Limits.md#s13)

### 2607

推论　[`sectionCovers`](../../PhilosophyLean/FregeRussellBooks.lean#L11267)

变元和值各成严格全序，则每个阈值至少属两个最终截段中的一个。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) . Serial(Q) ⟶ Serial(P) ⟶ (∀(f : A → B) (a : A) (z : B) . Ultimate(Q, P, f, a, z) ∨ Ultimate(Q, rev(P), f, a, z))
~~~

**范围**　若两个都不属，会有一段上所有值同时严格小于它又严格大于它。允许两段共有成员。

### 2608

推论　[`fullSwing`](../../PhilosophyLean/FregeRussellBooks.lean#L11456)

值列严格全序且 a 前有项，若其前的所有值都在 b 和 c 之间，并且每个左尾段内 b 和 c 都出现，最终振荡就是从 b 到 c 的闭段。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (b, c : B) (f : A → B) . Serial(P) ⟶ (∃(y : A) . Q(y, a)) ⟶ (∀(x : A) . Q(x, a) ⟶ Weak(P, b, f(x)) ∧ Weak(P, f(x), c)) ⟶ Returns(Q, f, a, b) ⟶ Returns(Q, f, a, c) ⟶ (∀(z : B) . Swing(Q, P, f, a, z) ↔ Weak(P, b, z) ∧ Weak(P, z, c))
~~~

**范围**　其中每一项只须总能分别从两头夹住。补证 twoOnly 让整个函数只取端点。

**相关校读证明**　[Limits.twoOnly](../companion/Limits.md#s23)

## 最终振荡为空或单一时的左极限

[第十一章第 112 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=124>)

> no terms, or one term, or many terms

罗素说这两种情形都有左极限。对空的情形，他援用两个最终截段的共同边界。以下在给定值域内检验这个边界的存在，并说明函数在一个左尾段上有界这一条件在证明里的作用。

### 2609

推论　[`twoValuesPrevent`](../../PhilosophyLean/FregeRussellBooks.lean#L11338)

值列严格全序时，有左极限就使最终振荡至多有一项。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (b : B) (f : A → B) . Serial(P) ⟶ Side(Q, P, f, a, b) ⟶ AtMostOne(Swing(Q, P, f, a))
~~~

**范围**　至多一项也容许空。证明中的更强结论是，若有成员，它只能等于极限。

### 2610

推论　[`soleValue`](../../PhilosophyLean/FregeRussellBooks.lean#L11341)

若值列严格全序，最终振荡至多一项，且 b 在其中，则 b 就是左极限。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (b : B) (f : A → B) . Serial(P) ⟶ AtMostOne(Swing(Q, P, f, a)) ⟶ Swing(Q, P, f, a, b) ⟶ Side(Q, P, f, a, b)
~~~

**范围**　这里已经有了极限的候选项，不必另求界。

### 2611

例证　[`emptyAtIdentity`](../../PhilosophyLean/FregeRussellBooks.lean#L11488)

在严格全序中，a 有前项且从前面总能再向它插入一项，则恒等映射的左极限是 a，最终振荡却空。

~~~text
∀(A : 𝒰[u]) (Q : A → A → Prop) (a : A) . Serial(Q) ⟶ Approached(Q, a) ⟶ (∃(y : A) . Q(y, a)) ⟶ Side(Q, Q, id, a, a) ∧ (∀(z : A) . ¬Swing(Q, Q, id, a, z))
~~~

**范围**　每个低于 a 的阈值终被越过，没有一项从左达到 a。

### 2612

反例　[`emptyWithoutLimit`](../../PhilosophyLean/FregeRussellBooks.lean#L11510)

给没有末项的严格全序及其中的 b，另添一个末项作趋近处，此前皆取原值，到末项给 b。新列成序并可从下插点，最终振荡空，原值列里也没有左极限。

~~~text
∀(B : 𝒰[v]) (P : B → B → Prop) . Serial(P) ⟶ (∀(z : B) . ∃(t : B) . P(z, t)) ⟶ (∀(b : B) . Serial(beyond(P)) ∧ Approached(beyond(P), inr(⋆)) ∧ (∀(z : B) . ¬Swing(beyond(P), P, climbs(b), inr(⋆), z)) ∧ ¬(∃(z : B) . Side(beyond(P), P, climbs(b), inr(⋆), z)))
~~~

**范围**　任何给定的值终被越过。所取值列没有把无穷远当成一个末项收进来。

### 2613

反例　[`emptyOnLine`](../../PhilosophyLean/FregeRussellBooks.lean#L11999)

对任意两个有先后的有理下段以及它们之间开区间里的任一点，该区间有界完备，并且有一个从此区间到自身的映射，在该点最终振荡集为空，也没有左极限。

~~~text
∀(x, y : Point) . lt(x, y) ⟶ (∀(a : Line(x, y)) . BoundedComplete(prior[x:=x,y:=y]) ∧ (∃(g : Line(x, y) → Line(x, y)) . (∀(z : Line(x, y)) . ¬Swing(prior, prior, g, a, z)) ∧ ¬(∃(z : Line(x, y)) . Side(prior, prior, g, a, z))))
~~~

**范围**　在既有区间的内部趋近，值却逐一越过所有区间内的阈值。去掉另添末点的做法，困难仍在。关系 prior 的隐参数是端点 x 和 y，展示式在需要处用方括号指明。

### 2614

校读　[`swingTest`](../../PhilosophyLean/FregeRussellBooks.lean#L11384)

若两列严格全序，值列无端点且有界完备，有左极限的充要条件是左边某个尾段上值有公共上下界，同时最终振荡至多一项。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (f : A → B) . Serial(Q) ⟶ Serial(P) ⟶ BoundedComplete(P) ⟶ (∀(t : B) . Interior(P, t)) ⟶ ((∃(b : B) . Side(Q, P, f, a, b)) ↔ BoundedHere(Q, P, f, a) ∧ AtMostOne(Swing(Q, P, f, a)))
~~~

**范围**　条件只要求局部有界。若沿第十章要求所有子类都可取界，就另有补证 allClasses。

**相关校读证明**　[Limits.allClasses](../companion/Limits.md#s14) · [Limits.limited](../companion/Limits.md#s15)

## 单侧振荡的界与两个截段的界

[第十一章第 112 页中](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=124>)

> lower and upper boundaries

罗素在振荡含多项的情形，把它的下边界归给最终上截段，把上边界归给最终下截段。从左、从右各得两个界。下面分开列出所用的边界存在条件。

### 2615

推论　[`twoBoundsExist`](../../PhilosophyLean/FregeRussellBooks.lean#L12201)

两列严格全序，值列有界完备，左边某段值有公共上下界，则最终下截段有上边界，最终上截段有下边界。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (f : A → B) . Serial(Q) ⟶ Serial(P) ⟶ BoundedComplete(P) ⟶ BoundedHere(Q, P, f, a) ⟶ (∃(b, c : B) . Boundary(P, Ultimate(Q, P, f, a), b) ∧ Boundary(rev(P), Ultimate(Q, rev(P), f, a), c))
~~~

**范围**　只给两点的存在，没有说这两点相等，也没有说截段在界处取到。

### 2616

推论　[`bothSwingEdges`](../../PhilosophyLean/FregeRussellBooks.lean#L12170)

若值列严格全序，两个截段各已有上述边界，且最终振荡非空，这两个边界也是最终振荡本身的上、下边界。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (b, c : B) (f : A → B) . Serial(P) ⟶ Boundary(P, Ultimate(Q, P, f, a), b) ⟶ Boundary(rev(P), Ultimate(Q, rev(P), f, a), c) ⟶ (∃(t : B) . Swing(Q, P, f, a, t)) ⟶ Boundary(P, Swing(Q, P, f, a), b) ∧ Boundary(rev(P), Swing(Q, P, f, a), c)
~~~

**范围**　从交中先取一点。若交为空，不能用这一步指认边界。

### 2617

推论　[`sameEdges`](../../PhilosophyLean/FregeRussellBooks.lean#L11308)

两列严格全序且值列稠密，b 为左极限当且仅当它同时是这两个界。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (b : B) (f : A → B) . Serial(Q) ⟶ Serial(P) ⟶ Dense(P) ⟶ (Side(Q, P, f, a, b) ↔ TwoEdges(Q, P, f, a, b))
~~~

**范围**　左极限采用终于严格越过下阈、低于上阈的条件。补证 edges 给出了不依赖全列稠密的证明。

**相关校读证明**　[Limits.localEdge](../companion/Limits.md#s9) · [Limits.edges](../companion/Limits.md#s10)

## 同一尾段内的两次取值

[第十一章第 112 页末至第 113 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=125>)

> both lie between

罗素给出从左趋近时的柯西条件。每给一个正的误差限度，都能把左边一段取得足够短，使其中任意两个变元所给的值之差小于这个限度。推广到按先后排的序列时，形式化另列容差须具备的性质。

### 2618

推论　[`pairsNear`](../../PhilosophyLean/FregeRussellBooks.lean#L11405)

变元成严格全序，给定合格的成对容差族，若有指定的左极限，则每一档容差都有一段让任意两次取值符合它。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (I : 𝒰[w]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (b : B) (f : A → B) . Serial(Q) ⟶ (∀(E : I → B → B → Prop) . Tolerances(P, E) ⟶ Side(Q, P, f, a, b) ⟶ Cauchy(Q, E, f, a))
~~~

**范围**　用极限周围一个任两点都合要求的区间，再合并上、下两条输入限制。这一方向没有用完所有的容差前提。

### 2619

推论　[`cauchyTest`](../../PhilosophyLean/FregeRussellBooks.lean#L11430)

两列严格全序且值列有界完备，容差族合格时，能让每档容差在相应左尾段上管住一切值对，恰好等于有左极限。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (I : 𝒰[w]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (f : A → B) . Serial(Q) ⟶ Serial(P) ⟶ BoundedComplete(P) ⟶ (∀(E : I → B → B → Prop) . Tolerances(P, E) ⟶ (Cauchy(Q, E, f, a) ↔ (∃(b : B) . Side(Q, P, f, a, b))))
~~~

**范围**　合格要求每点有任两点都合格的小区间、能隔开有先后的两段、另有一档使每个容差邻域有界。末一条用于控制值不逃逸。

## 两侧极限与一点取值

[第十一章第 113、115 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=125>)

> if it satisfies four conditions

第 113 页把连续性分解为从两侧趋近时对函数值施加的四个条件。第 115 页转到两列的一般情形，用包含函数值的开区间作检验。以下两种间断是用来检验这些条件的构造。

### 2620

例证　[`jumps`](../../PhilosophyLean/FregeRussellBooks.lean#L11554)

两列严格全序，值列稠密，a 是两边可逼近的内点，b 早于内点 c。可使左右极限分别为 b、c 而在 a 间断，也可使两边都趋于 b 而该点取 c 并间断。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (b, c : B) . Serial(Q) ⟶ Serial(P) ⟶ Dense(P) ⟶ Interior(Q, a) ⟶ Approached(Q, a) ⟶ Approached(rev(Q), a) ⟶ P(b, c) ⟶ Interior(P, c) ⟶ (∃(g : A → B) . Side(Q, P, g, a, b) ∧ Side(rev(Q), P, g, a, c) ∧ ¬ContinuousAt(Q, P, g, a)) ∧ (∃(g : A → B) . Both(Q, P, g, a, b) ∧ g(a) = c ∧ ¬ContinuousAt(Q, P, g, a))
~~~

**范围**　本式给出两种间断。若要求修改后在 a 的值为内点，则前一种无法只改这一点恢复连续。后一种在 b 也是内点时可改为 b。所用附证为 repair 和 positionWithLeftLimit。

**相关校读证明**　[Limits.only](../companion/Limits.md#s16) · [Limits.repair](../companion/Limits.md#s17)

## 尾段与从左趋近所取的区间

[第十一章第 113 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=125>)

> ultimately converges into a class

先选一个起点，以后所有值都在所给类中。换作从左面趋近 a，就只看起点到 a 以前。对函数值上、下各给一个要求，再将输入方向倒转，就有四项条件。

### 2621

例证　[`globalVersusLocal`](../../PhilosophyLean/FregeRussellBooks.lean#L11660)

在严格全序上，任给 a，恒等映射总能从某个起点起一直落在不早于 a 的类里，却不可能在 a 前的某个左尾段内都如此。

~~~text
∀(A : 𝒰[u]) (Q : A → A → Prop) . Serial(Q) ⟶ (∀(a : A) . EventuallyIn(Q, id, Weak(Q, a)) ∧ ¬Finally(Q, a, λ(t : A) . Weak(Q, a, id(t))))
~~~

**范围**　第一项的证明可直接取 a 作起点。第二项的左尾段要求起点严格早于 a，且包括这个起点。

### 2622

推论　[`intervalFromFour`](../../PhilosophyLean/FregeRussellBooks.lean#L11185)

若输入成严格全序，左右两侧都以函数当点值为极限，则每个包含该值的开区间都能在输入一边找到围住 a 的开区间，使值全落在指定范围。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (f : A → B) . Serial(Q) ⟶ Both(Q, P, f, a, f(a)) ⟶ ContinuousAt(Q, P, f, a)
~~~

**范围**　左边的两个起点可以合并，右边同理。这里的输出只须给出关系。

**相关校读证明**　[Limits.closedInput](../companion/Limits.md#s3)

### 2623

推论　[`fourFromInterval`](../../PhilosophyLean/FregeRussellBooks.lean#L11197)

输入严格全序且从两侧都能向 a 继续插点，函数当点值是内点，则开区间连续推出两侧都趋于该值。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (f : A → B) . Serial(Q) ⟶ Approached(Q, a) ⟶ Approached(rev(Q), a) ⟶ Interior(P, f(a)) ⟶ ContinuousAt(Q, P, f, a) ⟶ Both(Q, P, f, a, f(a))
~~~

**范围**　要把不算端点的区间缩成含起点的尾段。从值的一侧给阈值，还要用另一侧凑成一个围住函数值的区间。

**相关校读证明**　[Limits.four](../companion/Limits.md#s4) · [Limits.choices](../companion/Limits.md#s5)

## 温奇警察在发话时的位置

[第十一章第 114 页，参威尔斯《能行奇迹的人》](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=126>)

> the policeman disappeared

罗素借威尔斯的故事把发话时刻记作 t₀。按罗素在此的改述，此前警察正要接触主人公，罗素用破折号收住对 f(t₀) 的叙述。以下保留时刻 t₀ 的位置，取它与从左趋近的位置相异为前提。

### 2624

推论　[`positionAtTheInstant`](../../PhilosophyLean/FregeRussellBooks.lean#L11598)

时间与位置各成严格全序，时刻 a 从左可逼近，位置 f(a) 是内点。若此前位置趋于 b 而 b 与 f(a) 不同，则运动在 a 不满足开区间连续条件。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (f : A → B) (a : A) (b : B) . Serial(Q) ⟶ Serial(P) ⟶ Approached(Q,a) ⟶ Interior(P,f(a)) ⟶ Side(Q,P,f,a,b) ⟶ b ≠ f(a) ⟶ ¬ContinuousAt(Q,P,f,a)
~~~

**范围**　第 114 页比较警察从左趋近的位置与发话时的位置。这里保留当时的位置，以此前有左极限为前提，无须给出右极限。

**相关校读证明**　[Limits.positionWithLeftLimit](../companion/Limits.md#s18)

## 位置为关系的左项

[第十一章第 114–115 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=126>)

> a one-many relation

以 Q 排时间，以 P 排位置。记 R z t 表示 t 时位置为 z，由 t 至多确定一个 z。罗素说这些定义可以用于比序列更一般的关系。以下把区间的端点条件单独列出。

### 2625

推论　[`graphTest`](../../PhilosophyLean/FregeRussellBooks.lean#L11581)

若关系 R 对每个输入至多一值，且每个输入 t 上确实都有 f(t) 这个值，则图在 a、f(a) 满足逐点有值的开区间条件，当且仅当 f 在 a 连续。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (f : A → B) (R : B → A → Prop) . OneMany(R) ⟶ (∀(x : A) . R(f(x), x)) ⟶ (GraphAt(Q, P, R, a, f(a)) ↔ ContinuousAt(Q, P, f, a))
~~~

**范围**　把图的存在断言换成指定值，两个假设各管一个方向。卷二的关系像与逐点存在另见 partialMap。

**相关校读证明**　[Limits.imageTest](../companion/Limits.md#s24) · [Limits.compareGraphs](../companion/Limits.md#s25) · [Limits.partialMap](../companion/Limits.md#s26)

### 2626

反例　[`literalInterval`](../../PhilosophyLean/FregeRussellBooks.lean#L11626)

在严格全序中，不论 x、y 怎么给，都找不到 z 满足 x P x 和 z P y。

~~~text
∀(B : 𝒰[v]) (P : B → B → Prop) . Serial(P) ⟶ (∀(x, y : B) . ¬(∃(z : B) . P(x, x) ∧ P(z, y)))
~~~

**范围**　第 115 页印本第一段确有 x P x。按此造出的开区间一概空。此处采用 x P z，另可对照后来的校记。

### 2627

推论　[`relatedEndpoints`](../../PhilosophyLean/FregeRussellBooks.lean#L12216)

若两个关系都传递，对图的开区间连续检验中要求两端直接相关，与省去这两项要求等效。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (b : B) . (∀(x, y, z : A) . Q(x, y) ⟶ Q(y, z) ⟶ Q(x, z)) ⟶ (∀(x, y, z : B) . P(x, y) ⟶ P(y, z) ⟶ P(x, z)) ⟶ (∀(R : B → A → Prop) . RelatedAt(Q, P, R, a, b) ↔ GraphAt(Q, P, R, a, b))
~~~

**范围**　区间里已经给出一个内点，传递性补足端点间关系。没有在此假定每个输入都有值。

## 开区间的原像与保序对应

[第十一章第 115 页，关于开区间定义的推演](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=127>)

> any interval

若值的两端点都能找到原像，保序和反映次序足以把输入的区间写出。若只能把一列放进另一列的一部分，要另查中间有没有留下跳跃。

### 2628

推论　[`correlatorContinuous`](../../PhilosophyLean/FregeRussellBooks.lean#L985)

给定两关系间保持且反映关系的双射，它在每一点都满足开区间连续。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (R : A → A → Prop) (S : B → B → Prop) (c : Correlator(R, S)) (x : A) . ContinuousAt(R, S, map(c), x)
~~~

**范围**　两端点取原像，先用反映关系把考察点圈住，再用正向保持来管区间里的项。

### 2629

推论　[`increasingOnto`](../../PhilosophyLean/FregeRussellBooks.lean#L11676)

两边都是严格全序时，一个严格保序且满射的函数处处连续。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (f : A → B) . Serial(Q) ⟶ Serial(P) ⟶ (∀(x, y : A) . Q(x, y) ⟶ P(f(x), f(y))) ⟶ (∀(y : B) . ∃(x : A) . f(x) = y) ⟶ (∀(a : A) . ContinuousAt(Q, P, f, a))
~~~

**范围**　任意不同两项都有次序，故不能送到同一点，反映次序也随之得到。

### 2630

例证　[`unbrokenEmbedding`](../../PhilosophyLean/FregeRussellBooks.lean#L11692)

若每项都有后项，给定一个域中点，把全域放进前后两份副本的第一份，所得嵌入处处连续，但这个嵌入不是满射。

~~~text
∀(A : 𝒰[u]) (Q : A → A → Prop) . (∀(t : A) . ∃(u : A) . Q(t, u)) ⟶ (∀(a : A) . (∀(t : A) . ContinuousAt(Q, join(⊤, Q, Q), inl, t)) ∧ ¬(∀(z : A ⊎ A) . ∃(t : A) . inl(t) = z))
~~~

**范围**　跨过两份取右端点时，可在第一份内另找一项。给定域中点也保证确有漏掉的第二份成员。

### 2631

例证　[`brokenEmbedding`](../../PhilosophyLean/FregeRussellBooks.lean#L11706)

严格全序中若内点 a 可从左不断逼近，则能把这列保序且反映次序地放入两份副本的串接列，却在 a 间断。

~~~text
∀(A : 𝒰[u]) (Q : A → A → Prop) (a : A) . Serial(Q) ⟶ Interior(Q, a) ⟶ Approached(Q, a) ⟶ (∃(g : A → A ⊎ A) . (∀(x, y : A) . Q(x, y) ↔ join(⊤, Q, Q, g(x), g(y))) ∧ ¬ContinuousAt(Q, join(⊤, Q, Q), g, a))
~~~

**范围**　从 a 起才换到后一份，先后还都对，靠近 a 的左侧却接不到它的新位置。

### 2632

反例　[`isolatedArgument`](../../PhilosophyLean/FregeRussellBooks.lean#L11629)

自然数上的恒等映射在一处满足开区间连续，却不满足两边都趋于一的四项条件。

~~~text
ContinuousAt(usual, usual, id, 1) ∧ ¬Both(usual, usual, id, 1, 1)
~~~

**范围**　因为零之后就到一。把零列入左尾段，会使“终于高于零”失败。卷二要求检验含端点的输入区间也值得比较。

**相关校读证明**　[Limits.closedFails](../companion/Limits.md#s6)

## 第 115 页的前缀与第 113 页的尾段

[第十一章第 115 页中](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=127>)

> up to and including

第 115 页写的是取到 y 为止，包括 y。按此读法，对所有早于 a 的 y 求交，连远早于 a 的前缀也参与限制。第 110–111 页的计算和第 113 页的条件取的是从 y 起至 a 以前的尾段。

### 2633

反例　[`prefixConflict`](../../PhilosophyLean/FregeRussellBooks.lean#L11643)

严格全序上若 x 早于 a，且有比 x 更早的项，恒等映射从左趋近 a 的最终下截段含 x，改用截至各 y 的前缀求交便不含 x。

~~~text
∀(A : 𝒰[u]) (Q : A → A → Prop) (a, x : A) . Serial(Q) ⟶ Q(x, a) ⟶ (∃(t : A) . Q(t, x)) ⟶ Ultimate(Q, Q, id, a, x) ∧ ¬PrefixSection(Q, Q, id, a, x)
~~~

**范围**　在较早的那一点截止就见差别。当前读法依据第 113 页半开尾段及《数学原理》卷二第 699 页。

### 2634

推论　[`openTail`](../../PhilosophyLean/FregeRussellBooks.lean#L11174)

在严格全序中若从左总能继续向 a 插点，要求某一左尾段上 H 处处成立，可以让起点包括在内，也可以让它不包括在内。

~~~text
∀(A : 𝒰[u]) (Q : A → A → Prop) (a : A) . Serial(Q) ⟶ Approached(Q, a) ⟶ (∀(H : A → Prop) . Finally(Q, a, H) ↔ (∃(y : A) . Q(y, a) ∧ (∀(x : A) . Interval(Q, y, a, x) ⟶ H(x))))
~~~

**范围**　存在量词容许另换起点。纸本同页写的是 R 的逆域、Q 的场与 Q 排序，电子转写中两处混淆可据此解决。

## 函数值 b 与给定的下方阈值

[第十一章第 115 页末至第 116 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=128>)

> successors of

b 在这里是当点的函数值。纸本先给一个比 b 早的项，随后却说最终进到 b 的后项类。换回第 113 页那句，后项是对刚给的较早项说的。

### 2635

反例　[`literalSuccessors`](../../PhilosophyLean/FregeRussellBooks.lean#L11665)

值列严格全序，输入有内点 a，且 b 有前项。恒取 b 的函数在 a 开区间连续，却不能满足对每个早于 b 的 z 都终于严格高于 b。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (b, c : B) . Serial(P) ⟶ Interior(Q, a) ⟶ P(c, b) ⟶ ContinuousAt(Q, P, λ(x : A) . b, a) ∧ ¬(∀(z : B) . P(z, b) ⟶ Finally(Q, a, λ(x : A) . P(b, b)))
~~~

**范围**　若要求高于刚给的 z，常值函数就满足。这一处若照印本把阈值写成 b，会排掉最简单的例子。

### 2636

推论　[`fourEdges`](../../PhilosophyLean/FregeRussellBooks.lean#L11317)

输入和值各成严格全序，值列稠密，a 两边都能继续插点，且 f(a) 是内点。开区间连续等价于两方向各一对最终截段的边界都等于 f(a)。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (f : A → B) . Serial(Q) ⟶ Serial(P) ⟶ Dense(P) ⟶ Approached(Q, a) ⟶ Approached(rev(Q), a) ⟶ Interior(P, f(a)) ⟶ (ContinuousAt(Q, P, f, a) ↔ TwoEdges(Q, P, f, a, f(a)) ∧ TwoEdges(rev(Q), P, f, a, f(a)))
~~~

**范围**　一共四个界，另外还要和该点值相等。补证 openFour 去掉了值列全局稠密的要求。

**相关校读证明**　[Limits.tighten](../companion/Limits.md#s7) · [Limits.looseOnly](../companion/Limits.md#s8) · [Limits.fourAt](../companion/Limits.md#s11) · [Limits.openFour](../companion/Limits.md#s12)

## 一英寸的反复平分

[第十一章第 116 页末](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=128>)

> after n bisections

罗素把一英寸平分 n 次，余下的长度是 1/2ⁿ 英寸。每一次有限步平分所得仍是有限的正长度。给定任一正比，取足够多的有限步就能使余长小于它。

### 2637

推论　[`finiteHalves`](../../PhilosophyLean/FregeRussellBooks.lean#L11732)

初长一，逐次对半严格减小。给定任一正比总能减到比它小，没有可作全列下界的正比。

~~~text
halfAt(0) = unity ∧ (∀(n : ℕ) . lt(halfAt(n + 1), halfAt(n))) ∧ (∀(r : Point) . ∃(n : ℕ) . lt(halfAt(n), r)) ∧ ¬(∃(r : Point) . ∀(n : ℕ) . Weak(lt, r, halfAt(n)))
~~~

**范围**　每一步的值仍在正比域内。结论限于这个域和有限步的构造，不涉及别的数系能否引进无穷小。

## 同一类的两份与加法

[第十二章第 117–118 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=129>)

> whose second term is the null-class

把一项孤立出来作单元类，同空类配对。单元类摆在左边算第一份，摆在右边算第二份。印本第 118 页说到推广时写的是 μ 为 α 的数。电子转写把 μ 写成了 α。

### 2638

推论　[`orderedClassPairs`](../../PhilosophyLean/FregeRussellBooks.lean#L12586)

将 A 的两份不交和映到有序类对中，各项的像互异。所得恰是一个位置为单元类、另一个位置为空类的全部有序对。

~~~text
∀(A : 𝒰[u]) . Inj(copy[A:=A]) ∧ (∀(p : (A → Prop) × (A → Prop)) . (∃(s : A ⊎ A) . copy(s) = p) ↔ (∃(a : A) . p = ⟨λ(x : A) . x = a, λ(x : A) . ⊥⟩ ∨ p = ⟨λ(x : A) . ⊥, λ(x : A) . x = a⟩))
~~~

**范围**　单元类在左或在右标明它所属的加项。单元类的唯一成员确定 A 中的原项。第 118 页接着数三个对象两两组成的九对，已转入乘法。

## 互斥选区的代表名单

[第十二章第 119–120 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=131>)

> no plural voting

各区的选民彼此没有重叠，每区选出一名本区的代表。由议会的全体成员便能认出各区的选举结果。罗素用可能组成的议会数目规定各区人数的乘积。这里须推广到选区本身有无穷多个的情形。

### 2639

推论　[`parliament`](../../PhilosophyLean/FregeRussellBooks.lean#L12622)

若各区互斥，D 只含本国选民且每区恰占一人，等价于存在唯一一个逐区选代表的关系，其代表全体恰为 D。

~~~text
∀(A : 𝒰[u]) (I : 𝒰[w]) (F : I → A → Prop) . Apart(F) ⟶ (∀(D : A → Prop) . Seats(F, D) ↔ (∃(R : A → I → Prop) . Represents(F, R) ∧ (∀(a : A) . D(a) ↔ (∃(i : I) . R(a, i))) ∧ (∀(S : A → I → Prop) . Represents(F, S) ⟶ (∀(a : A) . D(a) ↔ (∃(i : I) . S(a, i))) ⟶ S = R)))
~~~

**范围**　给定合格的名单，代表与各选区的对应才由此确定。这里没有假定已经有一份这样的名单。

**相关校读证明**　[Zermelo.removeOutsiders](../companion/Zermelo.md#s17)

## 选择关系与它的左域

[第十二章第 120 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=132>)

> more selectors than selections

选区可以重叠时，罗素先规定关系 a R i，表示 a 代表第 i 区。代表全体就是关系的左域。两种不同的选择关系可能给出同一份名单，所以定义乘积时罗素数的是关系。以下用从区号到代表的函数写这种关系。

### 2640

例证　[`sameSelection`](../../PhilosophyLean/FregeRussellBooks.lean#L1024)

存在两个不同的选区和两种选择函数，它们给出的代表名单相同。

~~~text
∃(F : 𝔹 → ℕ → Prop) (s, t : 𝔹 → ℕ) . F(true) ≠ F(false) ∧ Selector(F, s) ∧ Selector(F, t) ∧ s ≠ t ∧ (∀(b : ℕ) . (∃(i : 𝔹) . s(i) = b) ↔ (∃(i : 𝔹) . t(i) = b))
~~~

**范围**　证明取两个三人区，都有 0 和 1，另有 2 和 3 各在一区。把 0 和 1 所代表的区互换，就得到两种选法。数字和具体选区是为检验罗素第 120 页的说法所取。

**相关校读证明**　[Zermelo.twoDistricts](../companion/Zermelo.md#s24) · [Zermelo.circuit](../companion/Zermelo.md#s25)

## 以同一底域构造幂的各因子

[第十二章第 121 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=133>)

> their second term

固定第二坐标 y，把底域的每个成员和 y 配成有序对，得到一个因子。各因子都能沿用同一个第一坐标。罗素用这个构造定义幂，避免先假定对任意一族等大的非空类都能同时取到代表。

### 2641

推论　[`markIndex`](../../PhilosophyLean/FregeRussellBooks.lean#L12659)

每个成员都附上所在列的指标，各列便互斥。原族的选择函数与附标后的选择函数能一一配尽。

~~~text
∀(A : 𝒰[u]) (I : 𝒰[w]) (F : I → A → Prop) . Apart(tagged(F)) ∧ Same(Subtype(Selector(F)), Subtype(Selector(tagged(F))))
~~~

**范围**　可用于任意族。去标是读第一坐标，第二坐标原已由所在列决定。互斥不表示各个空列作为类都能区分。

**相关校读证明**　[Zermelo.disjointize](../companion/Zermelo.md#s18)

### 2642

推论　[`powerWithoutChoice`](../../PhilosophyLean/FregeRussellBooks.lean#L12670)

复制同一底域得到的各带标列能同时选出一项，当且仅当一旦有指标就有底域成员。

~~~text
∀(I : 𝒰[w]) (A : 𝒰[u]) . ProductNonzero(tagged(λ(x : I) (x′ : A) . ⊤)) ↔ (∀(a : I) . Nonempty(A))
~~~

**范围**　空指标有空选择。只要指标非空，底域取到一项就可以全列共用。附证把原证分类所需的排中律另列。

**相关校读证明**　[Zermelo.power](../companion/Zermelo.md#s12) · [Zermelo.emptyCopies](../companion/Zermelo.md#s13)

## 零因子与选择关系的存在

[第十二章第 122 页，参第 130 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=134>)

> one of its factors is zero

一个因子为空，便无从给每个因子取值。反过来，对非空因子的有限族，罗素说可以证明其积不为零。把这个断言推广到任意多个非空因子，就是乘法公理。

### 2643

推论　[`finiteFactors`](../../PhilosophyLean/FregeRussellBooks.lean#L12682)

指标是从零起的 n 个位置时，给任何非空成员类的族，都能同时选取。

~~~text
∀(n : ℕ) (A : 𝒰[u]) . Multiplicative(Fin(n), A)
~~~

**范围**　n 可为零。归纳步只再取一次，不限各个成员类的大小。

### 2655

推论　[`zeroProduct`](../../PhilosophyLean/FregeRussellBooks.lean#L998)

固定指标域和成员域。乘法公理等价于对每个这样的族，没有选择函数恰好当某处一个可选项也没有。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) . Multiplicative(A, B) ↔ (∀(F : A → B → Prop) . ¬ProductNonzero(F) ↔ (∃(i : A) . ∀(b : B) . ¬F(i, b)))
~~~

**范围**　归谬的地方用经典逻辑。另有 chooseSelectors 直接调用 Lean 的选择公理。附证 empty 只把排中律写在等价式之外。

**相关校读证明**　[Zermelo.empty](../companion/Zermelo.md#s26)

## 非空子类的代表与良序

[第十二章第 122–124 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=135>)

> the same representative

罗素陈述策梅洛的形式，给一个类的每个非空子类取定代表。不同子类可以有同一代表。依次取走余部的代表，取完一条进列后再对余部照办。罗素说这只是证明的提示。策梅洛的论证见 1904 年第 514–516 页。

### 2644

推论　[`allSubsets`](../../PhilosophyLean/FregeRussellBooks.lean#L12699)

固定 A，存在一个在每个非空子类中取值的函数，等价于同一类型层中任一指标域上的非空子类族都有选择函数。

~~~text
∀(A : 𝒰[u]) . (∃(pick : Live(A) → A) . ∀(D : Live(A)) . val(D, pick(D))) ↔ (∀(I : 𝒰[u]) . Multiplicative(I, A))
~~~

**范围**　从函数到关系可以取图。从表示唯一的存在句抽取返回数据的函数则另有手续。附证以关系直接处理良序和可比。

**相关校读证明**　[Zermelo.everyFamily](../companion/Zermelo.md#s1) · [Zermelo.ofPick](../companion/Zermelo.md#s2) · [Zermelo.compareChains](../companion/Zermelo.md#s3) · [Zermelo.agrees](../companion/Zermelo.md#s4) · [Zermelo.exhausts](../companion/Zermelo.md#s5) · [Zermelo.wellOrder](../companion/Zermelo.md#s6) · [Zermelo.determined](../companion/Zermelo.md#s7) · [Zermelo.fromOrder](../companion/Zermelo.md#s8) · [Zermelo.zermelo](../companion/Zermelo.md#s9) · [Zermelo.three](../companion/Zermelo.md#s10) · [Zermelo.sameOrder](../companion/Zermelo.md#s11) · [Zermelo.exclusiveForm](../companion/Zermelo.md#s19) · [Zermelo.subrelation](../companion/Zermelo.md#s20) · [Zermelo.allOrders](../companion/Zermelo.md#s21) · [Hartogs.self](../companion/Hartogs.md#s1) · [Hartogs.rev](../companion/Hartogs.md#s2) · [Hartogs.join](../companion/Hartogs.md#s3) · [Hartogs.close](../companion/Hartogs.md#s4) · [Hartogs.prior](../companion/Hartogs.md#s5) · [Hartogs.noDrop](../companion/Hartogs.md#s6) · [Hartogs.single](../companion/Hartogs.md#s7) · [Hartogs.refl](../companion/Hartogs.md#s8) · [Hartogs.sym](../companion/Hartogs.md#s9) · [Hartogs.comp](../companion/Hartogs.md#s10) · [Hartogs.noCut](../companion/Hartogs.md#s11) · [Hartogs.gap](../companion/Hartogs.md#s12) · [Hartogs.compareOrders](../companion/Hartogs.md#s13) · [Hartogs.present](../companion/Hartogs.md#s14) · [Hartogs.same](../companion/Hartogs.md#s15) · [Hartogs.segments](../companion/Hartogs.md#s16) · [Hartogs.never](../companion/Hartogs.md#s17) · [Hartogs.thru](../companion/Hartogs.md#s18) · [Hartogs.serial](../companion/Hartogs.md#s19) · [Hartogs.unique](../companion/Hartogs.md#s20) · [Hartogs.ordered](../companion/Hartogs.md#s21) · [Hartogs.position](../companion/Hartogs.md#s22) · [Hartogs.realizes](../companion/Hartogs.md#s23) · [Hartogs.comparable](../companion/Hartogs.md#s24) · [Hartogs.sent](../companion/Hartogs.md#s25) · [Hartogs.hartogs](../companion/Hartogs.md#s26) · [Hartogs.back](../companion/Hartogs.md#s27) · [Hartogs.justOne](../companion/Hartogs.md#s28) · [Hartogs.equivalence](../companion/Hartogs.md#s29) · [Hartogs.previous](../companion/Hartogs.md#s30) · [Hartogs.bernstein](../companion/Hartogs.md#s31) · [Hartogs.bothWays](../companion/Hartogs.md#s32) · [Hartogs.unequal](../companion/Hartogs.md#s33)

## 对应各类的双射与总和的双射

[第十二章第 124–125 页，参校订本补行](<https://courses.umass.edu/klement/imp/imp.html#missingline>)

> similarly for every other pair

两族的成员类已一一配对，每对之间可以有多种双射。按罗素的办法，须在每对之间选定一种，合起来才得到两总和间的双射。这里的短引据凯文·克莱门特校订本。校记说明 1920 年本第 124 页在这里漏印手稿中的一行，使两句连成一句。

### 2645

推论　[`assemble`](../../PhilosophyLean/FregeRussellBooks.lean#L12709)

两列类已按 i 排齐。若给出一族函数且每行都是单射又满射，则左右两个带行号的总和可以一一配尽。

~~~text
∀(I : 𝒰[w]) (D : I → 𝒰[u]) (E : I → 𝒰[v]) (f : Π(i : I) . D(i) → E(i)) . (∀(i : I) . Inj(f(i))) ⟶ (∀(i : I) . Onto(f(i))) ⟶ Same(Σ(D), Σ(E))
~~~

**范围**　只证明合成。逐行各有一种配法比给好全族弱。附证另核从候选双射中选取的步骤，并在各侧分别互斥时去掉行号。

**相关校读证明**　[Zermelo.choosePairs](../companion/Zermelo.md#s14) · [Zermelo.together](../companion/Zermelo.md#s15) · [Zermelo.finiteSum](../companion/Zermelo.md#s16) · [Zermelo.glue](../companion/Zermelo.md#s22) · [Zermelo.logicalSum](../companion/Zermelo.md#s23)

## 靴子、袜子的编号和选择

[第十二章第 126–127 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=138>)

> centres of mass

罗素给每双靴子定下先左后右的次序。袜子缺少这种标记，逐只排列就要另给一个办法，在每双中选定先列的那只。他还设想在空间里取定一点，使每双袜子两只的质心与该点距离不同，便可都取较近的那只。

### 2646

推论　[`sockNumbers`](../../PhilosophyLean/FregeRussellBooks.lean#L12727)

已按自然数编号，每双各有恰好两只。能从每双挑出一只，恰好当把袜子连同双号一起数可与自然数配尽。

~~~text
∀(A : 𝒰[u]) (F : ℕ → A → Prop) . (∀(i : ℕ) . Two(F(i))) ⟶ (ProductNonzero(F) ↔ Same(Σ(λ(i : ℕ) . Subtype(F(i))), ℕ))
~~~

**范围**　正向给选中的那只排在前，反向取编号小的一只。主证把唯一见证取成函数用到经典选择。关系版本处理各双互斥的情形。

**相关校读证明**　[Selections.allCodes](../companion/Selections.md#s37) · [Selections.uniqueCode](../companion/Selections.md#s38) · [Selections.onePlace](../companion/Selections.md#s39) · [Selections.occupied](../companion/Selections.md#s40) · [Selections.countSocks](../companion/Selections.md#s41) · [Selections.selectSocks](../companion/Selections.md#s42) · [Selections.socks](../companion/Selections.md#s43)

## 非归纳类中各个有限大小的子类

[第十二章第 127 页末至第 128 页中](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=139>)

> any inductive number

从非归纳类出发，给定一个归纳数，就得到一个非空的族，由恰有这么多项的全部子类组成。按项数排列这些族已经得到一条进列。要在原类的成员中取得进列，罗素接着作了两次选择。

### 2650

推论　[`arbitrarySize`](../../PhilosophyLean/FregeRussellBooks.lean#L12819)

给定自然数 n，非归纳类 T 里面有一个子类属于第 n 个数束，计数从零开始。

~~~text
∀(A : 𝒰[u]) (n : ℕ) (T : Noninductive(A)) . ∃(D : A → Prop) . numeral(A, n, D) ∧ Included(D, val(T))
~~~

**范围**　对每一个给定的 n 分别取得所需的子类。归纳步先删去一项，再把它放回。

**相关校读证明**　[Selections.peel](../companion/Selections.md#s8) · [Selections.extendPair](../companion/Selections.md#s9) · [Selections.carry](../companion/Selections.md#s10) · [Selections.compareSize](../companion/Selections.md#s11) · [Selections.numbered](../companion/Selections.md#s12) · [Selections.finitePart](../companion/Selections.md#s16) · [Selections.bounded](../companion/Selections.md#s31) · [Selections.sizeUnique](../companion/Selections.md#s32) · [Selections.higher](../companion/Selections.md#s33)

## 前几批成员总数的上界

[第十二章第 128 页末至第 129 页初](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=140>)

> at the very most

依次选出一项子类、两项子类、三项子类等。第三批可能只含前两批见过的成员。前 n 批总共至多有 1＋2＋…＋n 个不同成员。再到批的大小超过这个上界时，必有成员在前 n 批之后首次出现。

### 2647

推论　[`triangularCheck`](../../PhilosophyLean/FregeRussellBooks.lean#L12802)

前 n 个正整数的和的两倍恰为 n(n＋1)。

~~~text
∀(n : ℕ) . 2 · total(n) = n · (n + 1)
~~~

**范围**　第 128 页印本已有乘积。电子转写在 n 和括号之间多了除号。这里验等式，另证它给出上界。

### 2651

辅助引理　[`unionBound`](../../PhilosophyLean/FregeRussellBooks.lean#L12840)

D 的每个有限子类都至多 b 项，E 有 n 项，则并的每个有限子类都至多 b＋n 项。

~~~text
∀(A : 𝒰[u]) (D, E : A → Prop) (b, n : ℕ) . AtMost(D, b) ⟶ numeral(A, n, E) ⟶ AtMost(λ(x : A) . D(x) ∨ E(x), b + n)
~~~

**范围**　按 E 的大小归纳。包括 D、E 有交的情形，不能把上界读成恰有这么多。

**相关校读证明**　[Selections.erase](../companion/Selections.md#s13) · [Selections.unionCap](../companion/Selections.md#s17)

### 2652

推论　[`firstBound`](../../PhilosophyLean/FregeRussellBooks.lean#L12863)

若从第 0 位起第 i 位的类有 i＋1 项，则前 n 位的并的任何有限子类，项数至多是前 n 个正整数的和。

~~~text
∀(A : 𝒰[u]) (D : ℕ → A → Prop) . (∀(i : ℕ) . numeral(A, i + 1, D(i))) ⟶ (∀(n : ℕ) . AtMost(seenBefore(D, n), total(n)))
~~~

**范围**　总和算了重复的出现，界只需管有限子类。

**相关校读证明**　[Selections.budget](../companion/Selections.md#s18)

### 2653

推论　[`newBy`](../../PhilosophyLean/FregeRussellBooks.lean#L12884)

若从下标 0 起第 i 批恰有 i＋1 个成员，对每个 n，从下标 n 到总和 1＋…＋n 之间，含两头，至少有一批带来一个在此前各批里从未出现过的成员。

~~~text
∀(A : 𝒰[u]) (D : ℕ → A → Prop) . (∀(i : ℕ) . numeral(A, i + 1, D(i))) ⟶ (∀(n : ℕ) . ∃(i : ℕ) . n ≤ i ∧ i ≤ total(n) ∧ (∃(a : A) . Fresh(D, i, a)))
~~~

**范围**　原书从 1 起。换回该计数法，最晚是总和再加一那一批。没有保证某一指定的批必带来新项。

**相关校读证明**　[Selections.earliest](../companion/Selections.md#s19) · [Selections.byThen](../companion/Selections.md#s20)

## 新成员的选取

[第十二章第 129–130 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=141>)

> mutually exclusive classes

先略去没有添新成员的批次，留下的原批次叫 β。再从每个 β 剔除旧项，得到 γ。印本取代表处的 y 依上下文与校订本读作 γ。两次选择的指标都只需可列。

### 2648

推论　[`freshDisjoint`](../../PhilosophyLean/FregeRussellBooks.lean#L12783)

任给一列类，按第一次出现的位次归入各批新成员，同一成员只会归入一批。

~~~text
∀(A : 𝒰[u]) (D : ℕ → A → Prop) . Apart(Fresh(D))
~~~

**范围**　只查互斥。尚未要求每批都有新成员，也没有把空批次删除。

### 2649

推论　[`secondSelection`](../../PhilosophyLean/FregeRussellBooks.lean#L12788)

若在成员域上有可列选择，所有批次都包含在 P 中，另有一列不重复的原位次且每处都有新成员，便能把 P 配给自身的真部分。

~~~text
∀(A : 𝒰[u]) (P : A → Prop) . Multiplicative(ℕ, A) ⟶ (∀(D : ℕ → A → Prop) . (∀(i : ℕ) (x : A) . D(i, x) ⟶ P(x)) ⟶ (∀(k : ℕ → ℕ) . Inj(k) ⟶ (∀(n : ℕ) . ∃(x : A) . Fresh(D, k(n), x)) ⟶ Reflects(P)))
~~~

**范围**　位次只需不重复，未要求它递增或把非空批次列全。选出的各项互异，向后移一位便漏掉列首。

### 2654

推论　[`doubleSelection`](../../PhilosophyLean/FregeRussellBooks.lean#L12898)

若在子类域与成员域上分别可以作可列选择，则每一个非归纳类都可以同自己的某个真部配尽。

~~~text
∀(A : 𝒰[u]) . Multiplicative(ℕ, A → Prop) ⟶ Multiplicative(ℕ, A) ⟶ (∀(T : Noninductive(A)) . Reflects(val(T)))
~~~

**范围**　第一回定各批子类，第二回从非空新批中选项。主证给留下的位次编号时还调用内置选择。附证 twice 另证同一结论，显式列出排中律。

**相关校读证明**　[Selections.stageExists](../companion/Selections.md#s21) · [Selections.qualifies](../companion/Selections.md#s22) · [Selections.oneIndex](../companion/Selections.md#s23) · [Selections.stageLT](../companion/Selections.md#s24) · [Selections.everyIndex](../companion/Selections.md#s25) · [Selections.blocks](../companion/Selections.md#s27) · [Selections.newGroups](../companion/Selections.md#s28) · [Selections.points](../companion/Selections.md#s29) · [Selections.twice](../companion/Selections.md#s30) · [Selections.middle](../companion/Selections.md#s34)

## 代表的归属与选取的值域

[第十二章第 120 页起，补验第 126–129 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=132>)

> the domain of a selector

第 120 页先按各类分别取代表，再收集全体代表。下面核对互斥情形中的归属、带标记的选取，以及每双有两只和逐批有新成员这两个例子中的推论。

### 2668

推论　[`recover`](../../PhilosophyLean/FregeRussellBooks.lean#L12312)

若各类互斥，两个选择函数值域相同，就逐项相同。

~~~text
∀(I, A : 𝒰) (F : I → A → Prop) . (∀(i, j : I) (x : A) . F(i, x) ⟶ F(j, x) ⟶ i = j) ⟶ (∀(f, g : I → A) . Selector(F, f) ⟶ Selector(F, g) ⟶ (∀(x : A) . (∃(i : I) . f(i) = x) ↔ (∃(i : I) . g(i) = x)) ⟶ f = g)
~~~

**范围**　取第一函数给 i 的值，第二函数也在某处给出此值。互斥性使那处只能是 i。

### 2669

推论　[`tagged`](../../PhilosophyLean/FregeRussellBooks.lean#L12321)

某族有选择函数，恰好当把每个候选项配上本位指标得到的新族有选择函数。

~~~text
∀(I, A : 𝒰) (F : I → A → Prop) . ProductNonzero(F) ↔ ProductNonzero(λ(i : I) (z : A × I) . F(i, π₁(z)) ∧ π₂(z) = i)
~~~

**范围**　分别给值附标和取第一坐标。这里只比较有无，markIndex 还配尽所有选法。

### 2670

例证　[`sock_symmetry`](../../PhilosophyLean/FregeRussellBooks.lean#L12328)

把每双袜子的两只记作两个布尔值。给定任意选法，只在固定的一双交换两只，所得函数就不同。

~~~text
∀(I : 𝒰) (inst : DecidableEq(I)) (i : I) (choice : I → 𝔹) . (λ(j : I) . if j = i then notᵦ(choice(j)) else choice(j)) ≠ choice
~~~

**范围**　假定能判别双号是否相同。结论是不存在对这一交换不变的选法。模型已有标签，常值函数就能供选择。

### 2671

辅助引理　[`budget_exact`](../../PhilosophyLean/FregeRussellBooks.lean#L12339)

从一到 n 的累加数加倍为 n(n＋1)。

~~~text
∀(n : ℕ) . 2 · budget(n) = n · (n + 1)
~~~

**范围**　用另一项递归定义重算第 128 页总数。对具体各批的约束仍见 firstBound。

### 2672

推论　[`newRepresentatives`](../../PhilosophyLean/FregeRussellBooks.lean#L12349)

若可对 A 的子类作可列选择，则给定一列两两互斥的非空子类 G，存在单射 f，对每个 n 都有 f(n) 属于 G(n)。

~~~text
∀(A : 𝒰) (G : ℕ → A → Prop) . Multiplicative(ℕ,A) ⟶ (∀(n : ℕ) . ∃(x : A) . G(n,x)) ⟶ (∀(i,j : ℕ) (x : A) . G(i,x) ⟶ G(j,x) ⟶ i = j) ⟶ (∃(f : ℕ → A) . (∀(n : ℕ) . G(n,f(n))) ∧ (∀(i,j : ℕ) . f(i) = f(j) ⟶ i = j))
~~~

**范围**　这里从剔除旧项后的各批新成员中分别选取。各批非空且两两互斥是前提。证明保留代表与原批次的对应。

## 一百在两条进列中的位置

[第一章第 7 页，例一、例二](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=19>)

> from 100 onward

第一种解释把一百用作零，此后逐次加一。九十九在所取的数域之外，因而一百虽是通常的九十九的后继，仍满足第四条原始命题。第二种解释保留通常的零，只取偶数为数，后继一律加二。罗素说，此时一代表二，二代表四。这里选一百，按两个解释各算一次后继。

### 2688

例证　[`numbersFromOneHundred`](../../PhilosophyLean/FregeRussellBooks.lean#L583)

从一百起逐一加的进列不含九十九，首项一百在该列中没有前项。从零起逐次加二的进列也含一百。一百在前一列的后继是一百零一，在后一列是一百零二。

~~~text
Arithmetic.first(shiftedSeries) = 100 ∧ ¬Arithmetic.numbers(shiftedSeries,99) ∧ Arithmetic.numbers(shiftedSeries,100) ∧ (∀(x : ℕ) . Arithmetic.numbers(shiftedSeries,x) ⟶ Arithmetic.succ(shiftedSeries,x) ≠ 100) ∧ Arithmetic.first(evenSeries) = 0 ∧ Arithmetic.numbers(evenSeries,100) ∧ Arithmetic.succ(shiftedSeries,100) = 101 ∧ Arithmetic.succ(evenSeries,100) = 102
~~~

**范围**　第一列把一百用作零。第二列从零走五十步到达一百。比较两列的后继时，一百在两种解释中都是数。

## 乘法公理在证明中的使用

[第十二章第 122 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=134>)

> there must be selectors from them

第 122 页把每一族非空因子都有选择关系单列为乘法公理。下面标出在 Lean 中直接调用选择公理的步骤。

### 2704

辅助引理　[`chooseSelectors`](../../PhilosophyLean/FregeRussellBooks.lean#L1019)

对任意指标域和取值域，若每个指标下都有取值，存在同时逐处选中一项的函数。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) . Multiplicative(A, B)
~~~

**范围**　证明直接调用 Classical.choose 及其规格定理。这里记录了选择公理在证明中的使用，所取的逻辑背景已允许作选择。

## 无穷公理与归纳基数的实例

[第十三章第 131 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=143>)

> at least one class of individuals

罗素把无穷公理表述为每个归纳基数 n 都有至少一个包含 n 个个体的类。按类的外延解释数时，这要求每个归纳数束都有成员。补证 world、practical、cancel 分别考察个体总数、数与自身后继有别、后继可以消去的条件。

### 2705

推论　[`inductiveRigid`](../../PhilosophyLean/FregeRussellBooks.lean#L1055)

给定归纳数束。一个类在其中，则与此类等数的类也在其中。束中两类若前者包含在后者里，后者也包含在前者里。

~~~text
∀(A : 𝒰[u]) (n : Bundle(A)) . InductiveNumber(n) ⟶ Rigid(n)
~~~

**范围**　这是两个条件句。束里若一个类也没有，两句仍成立。不能从刚性本身取出一类。

### 2706

推论　[`numeralInductive`](../../PhilosophyLean/FregeRussellBooks.lean#L1080)

在任意个体域上，从零束照给定自然数步数反复取后继，所得是归纳数。

~~~text
∀(A : 𝒰[u]) (n : ℕ) . InductiveNumber(numeral(A, n))
~~~

**范围**　外部步数没有先充作域中个体。反方向见附证 steps。第 131 页说每个数都有许多类，实现了零的类仍只有空类，见 many。

**相关校读证明**　[Selections.steps](../companion/Selections.md#s47) · [Selections.allSizes](../companion/Selections.md#s48) · [Selections.world](../companion/Selections.md#s49) · [Selections.practical](../companion/Selections.md#s50) · [Selections.omissions](../companion/Selections.md#s53) · [Selections.many](../companion/Selections.md#s54) · [Selections.depthTest](../companion/Selections.md#s75) · [Selections.surplus](../companion/Selections.md#s76) · [Selections.truthAlone](../companion/Selections.md#s77) · [Selections.noCollapse](../companion/Selections.md#s78)

## 九个个体与第一个空类族

[第十三章第 132–133 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=144>)

> exactly nine individuals

第 132 页先说明，若有一类恰有 n 个成员，就能证明 n 与 n＋1 有别。设个体总数为九，零至九都各有实例。十是空的类族，再取后继仍是空的类族。于是九与十有相同的后继。

### 2707

推论　[`initialFinite`](../../PhilosophyLean/FregeRussellBooks.lean#L1085)

域有 k 项，n 不超过 k。第 n 束恰收与前 n 项所成的类等数的一切类。

~~~text
∀(k, n : ℕ) . n ≤ k ⟶ numeral(Fin(k), n) = numberExtension(λ(i : Fin(k)) . val(i) < n)
~~~

**范围**　编号只用来给出一个代表。重新编号不改变等数条件。

**相关校读证明**　[Selections.rangeSize](../companion/Selections.md#s61) · [Selections.listing](../companion/Selections.md#s82)

### 2708

推论　[`exhausted`](../../PhilosophyLean/FregeRussellBooks.lean#L1107)

恰好 k 项的个体域上，第 k＋1 束是空束。

~~~text
∀(k : ℕ) . numeral(Fin(k), k + 1) = (λ(x : Fin(k) → Prop) . ⊥)
~~~

**范围**　没有大小为 k＋1 的类。零束有成员，那个成员才是没有个体的空类。

**相关校读证明**　[Selections.lost](../companion/Selections.md#s71) · [Selections.smaller](../companion/Selections.md#s72)

### 2656

反例　[`failureAtCapacity`](../../PhilosophyLean/FregeRussellBooks.lean#L1123)

个体域恰有 k 项时，第 k 束和第 k＋1 束有别，二者的后继却相同。

~~~text
∀(k : ℕ) . numeral(Fin(k), k) ≠ numeral(Fin(k), k + 1) ∧ increment(numeral(Fin(k), k)) = increment(numeral(Fin(k), k + 1))
~~~

**范围**　第一个空束跟最后一个有代表的束有相同后继。相等的是候选数的外延，并未推得自然数 k＋1 与 k＋2 相等。

**相关校读证明**　[Selections.distinct](../companion/Selections.md#s51) · [Selections.cancel](../companion/Selections.md#s52) · [Selections.prefixTest](../companion/Selections.md#s73) · [Selections.properImage](../companion/Selections.md#s79) · [Selections.fixedYetMissing](../companion/Selections.md#s80) · [Selections.exchanged](../companion/Selections.md#s81)

### 2657

例证　[`nineIndividuals`](../../PhilosophyLean/FregeRussellBooks.lean#L1138)

以九个个体来计，九和十有别，九的后继跟十的后继相同。

~~~text
numeral(Fin(9), 9) ≠ numeral(Fin(9), 10) ∧ increment(numeral(Fin(9), 9)) = increment(numeral(Fin(9), 10))
~~~

**范围**　另数从零到十的束本身，仍有十一项。再列十一才会重复。附证 eleven 对读第 138 页。

**相关校读证明**　[Selections.digits](../companion/Selections.md#s66) · [Selections.byTenThousands](../companion/Selections.md#s69) · [Selections.paper](../companion/Selections.md#s70) · [Selections.eleven](../companion/Selections.md#s74)

## 从个体到个体的类

[第十三章第 133–134 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=145>)

> greater than the number of individuals

九个个体给出 512 个类。数这些类时第一个没有实例的数移到了 513。补证 capacityExact 逐层构造一一对应，exactLimit 将所算的界落实到类上。

### 2886

辅助引理　[`large_enough`](../../PhilosophyLean/FregeRussellBooks.lean#L12362)

每个自然数 n，都严格小于 2 的 n 次幂。

~~~text
∀(n : ℕ) . n < 2 ^ n
~~~

**范围**　指数为零时也成立。计算说明一层比一层多，没有给出一个能满足一切有限要求的层次。

**相关校读证明**　[Selections.back](../companion/Selections.md#s55) · [Selections.forth](../companion/Selections.md#s56) · [Selections.double](../companion/Selections.md#s57) · [Selections.finitePower](../companion/Selections.md#s58) · [Selections.tall](../companion/Selections.md#s63)

## 类型限制与自属矛盾

[第十三章第 136–137 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=148>)

> not members of themselves

罗素回顾把所有层次的项收在同一个类中所引起的矛盾。他考察所有不属于自身的类组成的类，随后在第 137 页说明，按类型限制，同层的类相互作成员的字串没有意义。下面只证明无约束的概括原则导致矛盾。

### 2658

推论　[`noUniversalMembership`](../../PhilosophyLean/FregeRussellBooks.lean#L1143)

任给域及其上的二项关系，不可能对每个一元条件都在域内找到一项，使指向此项的恰是满足该条件的对象。

~~~text
∀(A : 𝒰[u]) (member : A → A → Prop) . ¬(∀(P : A → Prop) . ∃(y : A) . ∀(x : A) . member(x, y) ↔ P(x))
~~~

**范围**　对角线论证排除一整套概括原则。要把不合类型的字串排除在有意义的句子之外，另需交代符号怎样使用。

## 以不相容为原始真值函数

[第十四章第 147–148 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=160>)

> either incompatibility or joint falsehood

罗素在第 148 页说明可以取不相容或同假作唯一原始真值函数，随后选用不相容。舍费尔 1913 年第 487 页正文先取同假，第 488 页脚注说明对偶的用法。尼科德 1917 年第 32 页选用不相容。以下记 p∣q 为 p、q 不能同真，Np 为 p∣p。

### 2659

概念与条件　[`incompatibilityBasis`](../../PhilosophyLean/FregeRussellBooks.lean#L1154) · [C30](../../READINGS.md#c30)

Np 等价于非 p。Np∣Nq 等价于 p 或 q。p∣Nq 等价于若 p 则 q。N(p∣q) 等价于 p 且 q。

~~~text
∀(p, q : Prop) . (incompatible(p, p) ↔ ¬p) ∧ (incompatible(incompatible(p, p), incompatible(q, q)) ↔ p ∨ q) ∧ (incompatible(p, incompatible(q, q)) ↔ p ⟶ q) ∧ (incompatible(incompatible(p, q), incompatible(p, q)) ↔ p ∧ q)
~~~

**范围**　在经典逻辑中按真假分情形检验四条等价。这里 N(p∣q) 展开为 (p∣q)∣(p∣q)。

**相关校读证明**　[Nicod.against](../companion/Nicod.md#s27) · [Nicod.definingBar](../companion/Nicod.md#s28) · [Nicod.opposite](../companion/Nicod.md#s29) · [Nicod.definingC](../companion/Nicod.md#s30)

## 蕴涵的真值条件与推断中的新知

[第十四章第 147、149、153 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=161>)

> the actual passage

罗素把「p 蕴涵 q」解释为「非 p 或 q」。要由此和 p 得到关于 q 的新知，须能在还不知道析取的哪一项成立时，已经知道这个析取成立。他还把实际从断定 p 到断定 q 的过程称为心理过程。

### 2709

推论　[`detachment`](../../PhilosophyLean/FregeRussellBooks.lean#L1163)

给定 p，再给非 p 或 q，就能断定 q。

~~~text
∀(p, q : Prop) . p ⟶ implies(p, q) ⟶ q
~~~

**范围**　p 排除析取的第一项。这条规则只给出结论的可推性，关于新知的条件见第 153 页。

**相关校读证明**　[Implication.exchange](../companion/Implication.md#s1) · [Implication.easy](../companion/Implication.md#s2) · [Implication.allCases](../companion/Implication.md#s3) · [Implication.unknownSide](../companion/Implication.md#s4) · [Implication.oneCase](../companion/Implication.md#s5) · [Implication.extremes](../companion/Implication.md#s6) · [Implication.denial](../companion/Implication.md#s7)

### 2710

推论　[`liftImplication`](../../PhilosophyLean/FregeRussellBooks.lean#L1167)

若 p 蕴涵 q，任给 r，r 或 p 蕴涵 r 或 q。

~~~text
∀(p, q, r : Prop) . implies(p, q) ⟶ implies(r ∨ p, r ∨ q)
~~~

**范围**　由已给的蕴涵得到又一条，两个析取都把 r 放在左边。第五条把这个依赖写进式内。

### 2660

推论　[`implicationChain`](../../PhilosophyLean/FregeRussellBooks.lean#L1173) · [C34](../../READINGS.md#c34)

给定 p 蕴涵 q，又给定 q 蕴涵 r，得到 p 蕴涵 r。

~~~text
∀(p, q, r : Prop) . implies(p, q) ⟶ implies(q, r) ⟶ implies(p, r)
~~~

**范围**　在第二个蕴涵的两边同添「非 p」，把所得公式与第一个前提一起用于分离。下组另证第 150 页指定嵌套次序的完整公式。

**相关校读证明**　[Nicod.compose](../companion/Nicod.md#s18)

## 演绎原则在同一次推断中的两种用法

[第十四章第 149–151 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=162>)

> a double use

记 p₁、p₂、p₃ 为 p 蕴涵 q、q 蕴涵 r、p 蕴涵 r。由第五条代入得到的 A 是一个前提。由第四条代入得到的 B 说明 A 蕴涵目标。罗素以这次推断说明演绎原则的两种用法。

### 2673

概念与条件　[`fourth`](../../PhilosophyLean/FregeRussellBooks.lean#L12378) · [C31](../../READINGS.md#c31)

p 或（q 或 r）蕴涵 q 或（p 或 r）。

~~~text
∀(p, q, r : Prop) . implies(p ∨ q ∨ r, q ∨ p ∨ r)
~~~

**范围**　前两项互换，最后一项不动。用两个否定式占据交换的两处，就能调换嵌套蕴涵的前两件。

**相关校读证明**　[Nicod.association](../companion/Nicod.md#s20) · [Nicod.fourth](../companion/Nicod.md#s23) · [Nicod.outline](../companion/Nicod.md#s25) · [Implication.s9](../companion/Implication.md#s8) · [Implication.s8Test](../companion/Implication.md#s9) · [Implication.twoCases](../companion/Implication.md#s10) · [Implication.joint](../companion/Implication.md#s11) · [Implication.calendar](../companion/Implication.md#s12)

### 2674

概念与条件　[`fifth`](../../PhilosophyLean/FregeRussellBooks.lean#L12384) · [C32](../../READINGS.md#c32)

若 q 蕴涵 r，则（p 或 q）蕴涵（p 或 r）。

~~~text
∀(p, q, r : Prop) . implies(implies(q, r), implies(p ∨ q, p ∨ r))
~~~

**范围**　在这个位置代入非 p 得到 A，即 p₂ 蕴涵（p₁ 蕴涵 p₃）。

**相关校读证明**　[Nicod.fifth](../companion/Nicod.md#s24)

### 2675

推论　[`ordered_chain`](../../PhilosophyLean/FregeRussellBooks.lean#L12389) · [C33](../../READINGS.md#c33)

若 p 蕴涵 q，则「q 蕴涵 r」蕴涵「p 蕴涵 r」。

~~~text
∀(p, q, r : Prop) . implies(implies(p, q), implies(implies(q, r), implies(p, r)))
~~~

**范围**　第四条的实例 B 以前一步 A 为前件，以所求式为后件。把 A、B 交给分离规则，所得嵌套次序与书中相同。

**相关校读证明**　[Nicod.chain](../companion/Nicod.md#s17)

## 尼科德的形式原则与推断规则

[第十四章第 151–152 页，对照尼科德第 35–40 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=164>)

> the whole theory of deduction

以 P 记 p∣(q∣r)，π 记 t∣(t∣t)，Q 记 (s∣q)∣N(p∣s)。依罗素第 152 页的解释加括号，形式原则写成 P∣(π∣Q)。尼科德另列成式与推断规则。补证 Nicod 以式子本身为对象，由代入例和规则 II 逐步恢复前面五条。

### 2676

校读　[`nicod`](../../PhilosophyLean/FregeRussellBooks.lean#L12395)

以 ∣ 表示与非。记 P＝p∣(q∣r)，π＝t∣(t∣t)，Q＝(s∣q)∣((p∣s)∣(p∣s))。任给五个变项 p、q、r、s、t 各赋一个真值，P∣(π∣Q) 总取真。

~~~text
∀(p, q, r, s, t : 𝔹) . bar(bar(p, bar(q, r)), bar(bar(t, bar(t, t)), bar(bar(s, q), bar(bar(p, s), bar(p, s))))) = true
~~~

**范围**　共 32 种。这个结论单独不说明还能推出哪些式子。附证 explicitIff 核代入条件，outline 检查第 36 页提纲与第 39 页证明的末字。

**相关校读证明**　[Nicod.substitute](../companion/Nicod.md#s1) · [Nicod.twist](../companion/Nicod.md#s4) · [Nicod.movePi](../companion/Nicod.md#s5) · [Nicod.swing](../companion/Nicod.md#s6) · [Nicod.identity](../companion/Nicod.md#s7) · [Nicod.perm](../companion/Nicod.md#s8) · [Nicod.contraction](../companion/Nicod.md#s10) · [Nicod.add](../companion/Nicod.md#s11) · [Nicod.negative](../companion/Nicod.md#s12) · [Nicod.last](../companion/Nicod.md#s13) · [Nicod.twisted](../companion/Nicod.md#s14) · [Nicod.straight](../companion/Nicod.md#s15) · [Nicod.syll](../companion/Nicod.md#s16) · [Nicod.lemmaL](../companion/Nicod.md#s19) · [Nicod.second](../companion/Nicod.md#s21) · [Nicod.third](../companion/Nicod.md#s22) · [Nicod.definingI](../companion/Nicod.md#s26) · [Nicod.justOne](../companion/Nicod.md#s31) · [Nicod.explicitIff](../companion/Nicod.md#s32) · [Nicod.separates](../companion/Nicod.md#s33)

### 2677

推论　[`nicod_step`](../../PhilosophyLean/FregeRussellBooks.lean#L12400)

若 p∣(r∣q) 真且 p 真，则 q 真。

~~~text
∀(p, q, r : 𝔹) . bar(p, bar(r, q)) = true ⟶ p = true ⟶ q = true
~~~

**范围**　第 152 页这条规则把 q 放在最后，和同页 P 中 q 的位置有别。此处以真值检验保真性。补证 Ded.rule 把这一步写成可用的推断。

**相关校读证明**　[Nicod.sound](../companion/Nicod.md#s2) · [Nicod.mp](../companion/Nicod.md#s3) · [Nicod.turn](../companion/Nicod.md#s9)

## 「总是真的」与「有时是真的」

[第十五章第 155–161 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=172>)

> there is a subordinate function

罗素用无穷公理说明两个变项的范围。先就 α 说「α 是有 n 个个体的类」有时为真。再就 n 说「若 n 是归纳数，上述断言便成立」总是真的。随后他写出这两种断言相互用否定表述的方式，并说明类型对否定的定义有什么影响。

### 2711

概念与条件　[`universalDual`](../../PhilosophyLean/FregeRussellBooks.lean#L1180)

每个合适的取值都使 P 成立，当且仅当找不到一个取值使 P 不成立。

~~~text
∀(A : 𝒰[u]) (P : A → Prop) . (∀(x : A) . P(x)) ↔ ¬(∃(x : A) . ¬P(x))
~~~

**范围**　从没有反例回到全称用了经典归谬。附证 sometimes 核另一对否定，hasBall、mixed 再查第 165 页的用语。

**相关校读证明**　[Functions.sometimes](../companion/Functions.md#s1) · [Functions.hasBall](../companion/Functions.md#s6) · [Functions.overlap](../companion/Functions.md#s7) · [Functions.mixed](../companion/Functions.md#s8) · [Functions.shrink](../companion/Functions.md#s9)

## 两个命题函数共用的变元

[第十五章第 161–163 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=174>)

> for the same argument

罗素从「苏格拉底若是人便会死」说起。把两处名字换成同一变项，再断定这个条件式总是真的，就得到「所有人都会死」。说有些 S 是 P，也须有同一个取值同时满足这两个条件。

### 2678

反例　[`common_argument`](../../PhilosophyLean/FregeRussellBooks.lean#L12405)

两个谓词可以各有满足者，却没有一项同时满足二者。

~~~text
∃(F, G : 𝔹 → Prop) . (∃(x : 𝔹) . F(x)) ∧ (∃(x : 𝔹) . G(x)) ∧ ¬(∃(x : 𝔹) . F(x) ∧ G(x))
~~~

**范围**　把各自的存在量词合成一个，所说的事就变强了。书中某些 S 是 P 要求后者。

### 2715

推论　[`formalChain`](../../PhilosophyLean/FregeRussellBooks.lean#L1266)

若所有 F 是 G，所有 G 是 H，便有所有 F 是 H。

~~~text
∀(A : 𝒰[u]) (F, G, H : A → Prop) . AllAre(F, G) ⟶ AllAre(G, H) ⟶ AllAre(F, H)
~~~

**范围**　任取一项，在同一项上串起两个实质蕴涵。这一步允许 F 没有实例。这里的形式蕴涵指全称化了的条件式。

## Darapti 中项的实例

[第十五章第 164 页，参《分析前篇》I.6，28a17–26](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=176>)

> which fails if there is no

罗素指出，按本章对全称句的解释，中项没有实例时，由两个全称肯定前提推出特称肯定结论的 Darapti 推理会失效。亚里士多德在 28a19–22 将一个全称肯定转成特称肯定，又在 28a23–26 取出 Ν 这一项。两步都用到中项下的实例。

### 2712

推论　[`darapti`](../../PhilosophyLean/FregeRussellBooks.lean#L1186)

若所有 M 是 F，所有 M 也是 G，并能取到一个 M，就有一项既 F 又 G。

~~~text
∀(A : 𝒰[u]) (M, F, G : A → Prop) . AllAre(M, F) ⟶ AllAre(M, G) ⟶ (∃(x : A) . M(x)) ⟶ SomeAre(F, G)
~~~

**范围**　让同一个见证先后进两条全称句。亚里士多德分章 ARI-019 还原经换位的证明。

**相关校读证明**　[Functions.none](../companion/Functions.md#s2) · [Functions.someNot](../companion/Functions.md#s3)

### 2661

反例　[`emptyMiddle`](../../PhilosophyLean/FregeRussellBooks.lean#L1191)

在两元素域上可取三个谓词 M、F、G，使「凡 M 都是 F」与「凡 M 都是 G」同真，却没有一项兼为 F 和 G。

~~~text
∃(M, F, G : 𝔹 → Prop) . AllAre(M, F) ∧ AllAre(M, G) ∧ ¬SomeAre(F, G)
~~~

**范围**　在两点域上取空 M，F 和 G 各占一点。单是 M 空还不能推出结论为假。见附证 accident 及亚里士多德篇 exposition。

**相关校读证明**　[Functions.conversion](../companion/Functions.md#s4) · [Functions.accident](../companion/Functions.md#s5)

## 「我遇见了一个人」中的不定描述

[第十六章第 167–171 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=180>)

> has never heard of Jones

罗素举琼斯为例。听者从未听过琼斯，也能理解「我遇见了一个人」。罗素接着指出，这句话即便是假话也有意义。「我遇见了一只独角兽」进一步说明可以给出整个句子的成真条件，即使没有对象满足描述。

### 2679

反例　[`encounter`](../../PhilosophyLean/FregeRussellBooks.lean#L12409)

琼斯是人，我遇到了某个人，我却没遇到琼斯。这三件事可以同时成立。

~~~text
∃(human, met : 𝔹 → Prop) (jones : 𝔹) . human(jones) ∧ (∃(x : 𝔹) . human(x) ∧ met(x)) ∧ ¬met(jones)
~~~

**范围**　以两人为域，在其中取一位为琼斯，另一位为实际遇见的人。这里检验「我遇到了某个人」不能单独推出「我遇到了琼斯」。

## 《威弗利》的作者与三项条件

[第十六章第 176–178 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=189>)

> but no two of them

罗素把「《威弗利》的作者是苏格兰人」分析为三句。至少有一个人写过这部作品，至多有一人写过，凡写过的人都是苏格兰人。他又将前两句合写为存在一个 c，对每个 x，x 写过这部作品恰好当 x 就是 c。再把 c 是苏格兰人也放进这个存在量词的范围。

### 2686

概念与条件　[`threeClausesIffDescription`](../../PhilosophyLean/FregeRussell.lean#L116)

至少有一个 F、至多有一个 F、凡 F 都是 G，三者合取等价于有个 c 是 G 且对每一 x，x 是 F 恰好当 x 就是 c。

~~~text
∀(α : 𝒰[u]) (F, G : α → Prop) . threeClauses(F, G) ↔ descriptionHolds(F, G)
~~~

**范围**　三者各自不可少的例子另见 RevisitLanguage.eachClauseMatters。证明从未以一个「唯一作者」常项开头。

**相关校读证明**　[Functions.father](../companion/Functions.md#s11) · [Functions.graph](../companion/Functions.md#s12)

### 2662

辅助引理　[`descriptionByNumber`](../../PhilosophyLean/FregeRussellBooks.lean#L1196)

给定任意 a。那个 F 是 G，恰当 F 的数等于只含 a 的类的数，且凡 F 皆 G。

~~~text
∀(A : 𝒰[u]) (F, G : A → Prop) (a : A) . descriptionHolds(F, G) ↔ numberExtension(F) = numberExtension(λ(x : A) . x = a) ∧ AllAre(F, G)
~~~

**范围**　a 只供造出一个单元类，不必满足 F。这里借用了已经定义好的数，不能倒过来用这个改写消去定义一时的循环。

### 2680

概念与条件　[`self_description`](../../PhilosophyLean/FregeRussellBooks.lean#L12414)

断言「那个 F 同自身相同」成立当且仅当恰有一个 F。

~~~text
∀(A : 𝒰) (F : A → Prop) . descriptionHolds(F, λ(x : A) . x = x) ↔ (∃(a : A) . ∀(x : A) . F(x) ↔ x = a)
~~~

**范围**　对已给对象，同一律成立。把描述放在主词位置，整句话还包含存在与唯一条件。补证 asName 列出对所有谓词都可按名字使用该描述的条件。

**相关校读证明**　[Functions.asName](../companion/Functions.md#s10)

## 侦探小说中关于作案者的命题

[第十六章第 178 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=190>)

> In a detective story

罗素写道，侦探小说里关于作案者的命题逐渐积累，人们希望由它们最终证明是 A 作了案。下面把尚未排除的案情列开，在每种案情中分别解释描述。案情的范围和枚举方式是这项形式化所加的。

### 2681

例证　[`clues`](../../PhilosophyLean/FregeRussellBooks.lean#L12418)

两种案情中各有唯一作案者且他满足 P，却没有一个人两种案情都作案。

~~~text
∃(who : 𝔹 → 𝔹 → Prop) (P : 𝔹 → Prop) . (∀(w : 𝔹) . descriptionHolds(who(w), P)) ∧ ¬(∃(c : 𝔹) . ∀(w : 𝔹) . who(w, c))
~~~

**范围**　这里 P 对谁都真。附证 twoClues 用两条各能排除一人的线索，仍留两名候选。哪种场合需要用名字认出人，还有另外的认识论条件。

**相关校读证明**　[Functions.twoClues](../companion/Functions.md#s15)

## 否定的范围与描述的主要出现、次要出现

[第十六章第 176、179–180 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=191>)

> primary

罗素用「当今法国国王不秃」说明两种读法。将描述代入「x 不秃」形成整句，描述就在整句中主要出现。先代入「x 秃」，再否定所得整句，描述便次要出现。第 180 页又将分析用于「y 的父亲富有」。

### 2687

推论　[`emptyDescription`](../../PhilosophyLean/FregeRussell.lean#L132)

没有一个 F 时，不管怎样选 G，「那个 F 是 G」都假。

~~~text
∀(α : 𝒰[u]) (F : α → Prop) . (∀(x : α) . ¬F(x)) ⟶ (∀(G : α → Prop) . ¬descriptionHolds(F, G))
~~~

**范围**　这只说描述有主要出现的式子。含描述但在整句中又加上其他运算时不可照搬。

### 2663

推论　[`kingScope`](../../PhilosophyLean/FregeRussellBooks.lean#L1209)

无人满足国王条件，便既不能断定「那个国王秃」，也不能断定「那个国王不秃」。两句的整句否定都真。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) . (∀(x : A) . ¬F(x)) ⟶ (∀(bald : A → Prop) . ¬descriptionHolds(F, bald) ∧ ¬descriptionHolds(F, λ(x : A) . ¬bald(x)))
~~~

**范围**　以没有满足者为前提。附证 tooMany 另查多人满足，原题没有直接覆盖那一情形。

**相关校读证明**　[Functions.tooMany](../companion/Functions.md#s13)

### 2713

推论　[`scopeAtUnique`](../../PhilosophyLean/FregeRussellBooks.lean#L1214)

若恰有一个 F，则否定「那个 F 是 P」等价于断定「那个 F 是非 P」。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) . (∃(a : A) . ∀(x : A) . F(x) ↔ x = a) ⟶ (∀(P : A → Prop) . ¬descriptionHolds(F, P) ↔ descriptionHolds(F, λ(x : A) . ¬P(x)))
~~~

**范围**　两边用到同一对象。固定 P 的逆向条件见 scopeIff，对全部 P 一起要求等价的条件见 RevisitLanguage.scopeForEveryPredicate。

**相关校读证明**　[Functions.scopeIff](../companion/Functions.md#s14)

## 「我相信人人会死」中表达式的替换

[第十七章第 184–188 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=198>)

> the Phoenix is an immortal rational animal

罗素假定人和有理性的动物外延相同。若误信凤凰是有理性而长生不死的动物，就可能相信所有人都会死，仍不相信所有有理性的动物都会死。罗素随后把「存在一个与原函数形式等值、满足给定条件的函数」用来构造只依赖外延的条件。

### 2664

推论　[`classInvariant`](../../PhilosophyLean/FregeRussellBooks.lean#L1230)

P、Q 对每个 x 同真同假，则「能在给定层次找到满足 K 的 P 的代表」与「能找到满足 K 的 Q 的代表」等价。

~~~text
∀(A : 𝒰[u]) (D : 𝒰[w]) (sat : D → A → Prop) (K : D → Prop) (P, Q : A → Prop) . (∀(x : A) . P(x) ↔ Q(x)) ⟶ (ClassPred(sat, K, P) ↔ ClassPred(sat, K, Q))
~~~

**范围**　找到一次的代表可以原样再用。两边都找不到也可等价。没有要求 K 本身只看外延。

### 2682

推论　[`least`](../../PhilosophyLean/FregeRussellBooks.lean#L12429)

令 K′(d) 表示存在一个与 d 同外延、又满足 K 的表达式。K′ 对同外延替换稳定，保留 K 的全部实例，且包含在每一个保留 K 的稳定条件中。

~~~text
∀(A, D : 𝒰) (sat : D → A → Prop) (K : D → Prop) . Stable(sat, close(sat, K)) ∧ (∀(d : D) . K(d) ⟶ close(sat, K, d)) ∧ (∀(H : D → Prop) . Stable(sat, H) ⟶ (∀(d : D) . K(d) ⟶ H(d)) ⟶ (∀(d : D) . close(sat, K, d) ⟶ H(d)))
~~~

**范围**　原表达式与所求代表都在同一给定范围内，故可用自己作代表。最小性是项目加证的性质。

### 2683

例证　[`phoenix`](../../PhilosophyLean/FregeRussellBooks.lean#L12437)

两个表达式外延相同，信念条件可对第二个不成立，扩展后的条件却对它成立。

~~~text
∃(sat : 𝔹 → 𝟙 → Prop) (belief : 𝔹 → Prop) . (∀(x : 𝟙) . sat(true, x) ↔ sat(false, x)) ∧ ¬belief(false) ∧ close(sat, belief, false)
~~~

**范围**　模型里两式都适用于仅有的一人。信念只认一个编码。凤凰属于书中那人的想象，无须在个体域中添一只凤凰。

## 可化归公理所规定的共同层次

[第十七章第 185、190–193 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=203>)

> There is a type

罗素要求存在一个固定的类型 τ，使每个关于给定对象的函数都与该类型的某个函数形式等值。这样，凡在这个类型中处处成立的外延条件便可推广到任一这样的函数。以下预先给定候选表达式 D 和满足关系 sat，再让 P 遍取个体的性质。

### 2714

概念与条件　[`reductionCriterion`](../../PhilosophyLean/FregeRussellBooks.lean#L1238)

每个 P 都有 D 中的代表，等价于对每一 P 都能找到一个同外延、又满足恒真条件的代表。

~~~text
∀(A : 𝒰[u]) (D : 𝒰[w]) (sat : D → A → Prop) . Reducible(sat) ↔ (∀(P : A → Prop) . ClassPred(sat, λ(x : D) . ⊤, P))
~~~

**范围**　恒真把检验的其余内容清空。第 185 页的归纳只是一种用处。附证 restore、barriers、subsetTest 另查那一用处实际需要多少。

**相关校读证明**　[Functions.fewer](../companion/Functions.md#s16) · [Functions.restore](../companion/Functions.md#s17) · [Functions.localTest](../companion/Functions.md#s18) · [Functions.barriers](../companion/Functions.md#s19) · [Functions.printedThree](../companion/Functions.md#s46) · [Functions.conditionThree](../companion/Functions.md#s47) · [Functions.growsAvailable](../companion/Functions.md#s48) · [Functions.printedFour](../companion/Functions.md#s49) · [Functions.cutGrows](../companion/Functions.md#s50) · [Functions.subsetTest](../companion/Functions.md#s51) · [Functions.fullTest](../companion/Functions.md#s52) · [Functions.represented](../companion/Functions.md#s53) · [Functions.lookHere](../companion/Functions.md#s54) · [Functions.visibleAvailable](../companion/Functions.md#s55) · [Functions.logic](../companion/Functions.md#s56) · [Functions.afterAdd](../companion/Functions.md#s57) · [Functions.visibleCut](../companion/Functions.md#s58) · [Functions.passAll](../companion/Functions.md#s59) · [Functions.firstFails](../companion/Functions.md#s60) · [Functions.exactRange](../companion/Functions.md#s61) · [Functions.relay](../companion/Functions.md#s62) · [Functions.combined](../companion/Functions.md#s63)

### 2665

推论　[`numberAsClass`](../../PhilosophyLean/FregeRussellBooks.lean#L1250)

若可化归，能找到 G 的代表与 F 配尽，当且仅当 G 和 F 的数外延相同。

~~~text
∀(A : 𝒰[u]) (D : 𝒰[w]) (sat : D → A → Prop) . Reducible(sat) ⟶ (∀(F, G : A → Prop) . ClassPred(sat, λ(d : D) . Equinumerous(sat(d), F), G) ↔ numberExtension(G) = numberExtension(F))
~~~

**范围**　正向已有代表，反向才须为 G 取代表。Construction.lean 另证固定 G 后要保全它同所有 F 的比较，能表示 G 也必要。

## 谓词性函数对个体的区分

[第十七章第 192–193 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=204>)

> spatio-temporal differentiation

罗素所说的谓词性函数包括同给定对象的关系，范围比他在这里狭义使用的谓词广。他援引个别事物在时空关系上的差异，说明可化归公理在现实世界中看来有经验根据。第 193 页又指出，把这条公理列入逻辑体系仍有困难，因为逻辑要求在一切可能世界中成立。

### 2684

反例　[`separates_but_not_reducible`](../../PhilosophyLean/FregeRussellBooks.lean#L12443)

存在一族谓词能区分任意两个不同的对象，却不能代表所有性质。

~~~text
∃(sat : 𝔹 → 𝔹 → Prop) . (∀(a, b : 𝔹) . (∀(d : 𝔹) . sat(d, a) ↔ sat(d, b)) ⟶ a = b) ∧ ¬Reducible(sat)
~~~

**范围**　两对象各配一个单元类，漏了空类。补证 extra、enough 再加入空类、全类、每一单元类和有限次真值运算，考察归纳。

**相关校读证明**　[Functions.successive](../companion/Functions.md#s20) · [Functions.singleton](../companion/Functions.md#s21) · [Functions.separated](../companion/Functions.md#s22) · [Functions.constant](../companion/Functions.md#s23) · [Functions.boolean](../companion/Functions.md#s24) · [Functions.onlyFirst](../companion/Functions.md#s25) · [Functions.noFirst](../companion/Functions.md#s26) · [Functions.missingFirst](../companion/Functions.md#s27) · [Functions.bothTracks](../companion/Functions.md#s28) · [Functions.extra](../companion/Functions.md#s29) · [Functions.preimage](../companion/Functions.md#s30) · [Functions.alternate](../companion/Functions.md#s31) · [Functions.skipPair](../companion/Functions.md#s32) · [Functions.enough](../companion/Functions.md#s33)

## 以逻辑词项表述的无穷公理

[第十八章第 201–203 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=214>)

> the axiom of infinity

罗素先把无穷公理列作可以用逻辑词项表述的命题，再说个体数目要靠经验观察来确定。以下回到第十三章的后继消去律，分别在自然数域和九个个体的域中计算。

### 2666

例证　[`differentWorlds`](../../PhilosophyLean/FregeRussellBooks.lean#L1275)

用自然数作个体，归纳数的后继可消去。取九个体，同样的消去律失败。

~~~text
CancelLaw(ℕ) ∧ ¬CancelLaw(Fin(9))
~~~

**范围**　只比较给定基数构造的两种解释。在第二个域，九和十的数外延有别，二者后继重合。模型自己已借用自然数。

## 个体域为空时的全称断言

[第十八章第 203–204 页，1920 年本第 203 页脚注，电子本注 43](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=215>)

> a defect in logical purity

罗素在第 203 页脚注中说，《数学原理》的原始命题容许推出至少有一个个体，他现在把这一点看作逻辑纯粹性上的缺憾。他在第 204 页设想没有世界时一般命题都真。以下区分遍取个体的量词与遍取一元谓词的量词。

### 2667

推论　[`emptyWorld`](../../PhilosophyLean/FregeRussellBooks.lean#L1269)

若个体域为空，无论 F、G 如何规定，「凡 F 皆 G」成立，且没有 F。

~~~text
∀(F, G : ∅ → Prop) . AllAre(F, G) ∧ ¬(∃(x : ∅) . F(x))
~~~

**范围**　附证 needsOne 定出从任意全称到存在的条件。y 是附证 needsOne 的输入。

**相关校读证明**　[Functions.parameter](../companion/Functions.md#s34) · [Functions.through](../companion/Functions.md#s35) · [Functions.needsOne](../companion/Functions.md#s36) · [Functions.incompatibleUniversals](../companion/Functions.md#s37) · [Functions.notOwnComplement](../companion/Functions.md#s38) · [Functions.distinctTop](../companion/Functions.md#s39) · [Functions.emptyIff](../companion/Functions.md#s40) · [Functions.universalHasMember](../companion/Functions.md#s41) · [Functions.noArgument](../companion/Functions.md#s42) · [Functions.oneObject](../companion/Functions.md#s43) · [Functions.manyObjects](../companion/Functions.md#s44)

### 2685

例证　[`higher_order`](../../PhilosophyLean/FregeRussellBooks.lean#L12452)

没有个体，仍有处处为真的一元谓词。而且「每一谓词都有实例」为假。

~~~text
¬(∃(x : ∅) . ⊤) ∧ (∃(f : ∅ → Prop) . ∀(x : ∅) . f(x)) ∧ ¬(∀(f : ∅ → Prop) . ∃(x : ∅) . f(x))
~~~

**范围**　首个量词的类型变了。附证 onePredicate 也给出这时谓词外延恰有一个，不能把所有全称式一概判真。

**相关校读证明**　[Functions.onePredicate](../companion/Functions.md#s45)

## 从五条原始命题到逐项编号

[第一章第 5–8 页，第八章第 82–83 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=20>)

> every progression verifies Peano

罗素先证明，由零接连取后继，所得数逐一有别，再用第五条说明这样得到的是所有数。下列推演用 Lean 中已有的自然数给各项编号，验证取数和查位号互为逆运算。

### 2698

辅助引理　[`termNumber`](../../PhilosophyLean/FregeRussellBooks.lean#L859)

从首项走 n 步所得的那一项属于 H 的数类。

~~~text
∀(A : 𝒰[u]) (H : Arithmetic(A)) (n : ℕ) . numbers(H, term(H, n))
~~~

**范围**　对外部 n 归纳，只调用首项入类及后继封闭。

### 2699

推论　[`termInj`](../../PhilosophyLean/FregeRussellBooks.lean#L864)

从首项走 i 步和 j 步若到达同一项，i 和 j 相同。

~~~text
∀(A : 𝒰[u]) (H : Arithmetic(A)) (i, j : ℕ) . term(H, i) = term(H, j) ⟶ i = j
~~~

**范围**　有一边先退到首项就不能再往前退。消去后继只对已经确认属于数类的项使用。

### 2700

推论　[`termOnto`](../../PhilosophyLean/FregeRussellBooks.lean#L876)

H 的数类里每一项都能从首项经某个自然数次后继得到。

~~~text
∀(A : 𝒰[u]) (H : Arithmetic(A)) (x : A) . numbers(H, x) ⟶ (∃(i : ℕ) . term(H, i) = x)
~~~

**范围**　在 H 内取「能这样得到」作归纳性质。没有给数类以外的对象编号。

### 2716

辅助引理　[`atPlace`](../../PhilosophyLean/FregeRussellBooks.lean#L1802)

取数 x 的位置，再取这一位置上的数，得到 x。

~~~text
∀(A : 𝒰[u]) (H : Arithmetic(A)) (x : Subtype(numbers(H))) . map(standard(H), place(H, x)) = x
~~~

**范围**　由满射的存在见证选取位号，非计算性。

### 2717

辅助引理　[`placeAt`](../../PhilosophyLean/FregeRussellBooks.lean#L1805)

先取第 i 个数，再查位置，得到 i。

~~~text
∀(A : 𝒰[u]) (H : Arithmetic(A)) (i : ℕ) . place(H, map(standard(H), i)) = i
~~~

**范围**　正是先前的无重复保证这次选定的位号无歧义。

### 2718

推论　[`placeAdvance`](../../PhilosophyLean/FregeRussellBooks.lean#L1813)

一个数的后继的位置等于它原来的位置加一。

~~~text
∀(A : 𝒰[u]) (H : Arithmetic(A)) (x : Subtype(numbers(H))) . place(H, advance(H, x)) = place(H, x) + 1
~~~

**范围**　把直接相继关系搬回位号，尚未定义一般的加法。

### 2719

辅助引理　[`placeOrigin`](../../PhilosophyLean/FregeRussellBooks.lean#L1817)

首项在第零位。

~~~text
∀(A : 𝒰[u]) (H : Arithmetic(A)) . place(H, origin(H)) = 0
~~~

**范围**　编码起点定为零。即使首项所用的对象是 100，位置仍为零。

### 2725

推论　[`placeSeparation`](../../PhilosophyLean/FregeRussellBooks.lean#L2536)

数项不同，位号不同。

~~~text
∀(A : 𝒰[u]) (H : Arithmetic(A)) (x, y : Subtype(numbers(H))) . x ≠ y ⟶ place(H, x) ≠ place(H, y)
~~~

**范围**　若位号相同，从位号取出的数也只能有一个。前提是两项已在数类里。

## 递归确定的运算

[第一章第 5–8 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=18>)

> Similarly we can define

第 6 页的加法先给出右项为零时的值，再给出右项前进一步时怎样求新值。按右项作归纳，能证明同起值、同递推的两个运算处处相等。

### 2720

推论　[`operationUnique`](../../PhilosophyLean/FregeRussellBooks.lean#L1842)

两个二元运算在每一左项配首项时取值相同，且右项前进一步都由同一办法从左项与上次结果取值，则两运算相等。

~~~text
∀(A : 𝒰[u]) (H : Arithmetic(A)) (f, g, step : Subtype(numbers(H)) → Subtype(numbers(H)) → Subtype(numbers(H))) . (∀(m : Subtype(numbers(H))) . f(m, origin(H)) = g(m, origin(H))) ⟶ (∀(m, n : Subtype(numbers(H))) . f(m, advance(H, n)) = step(m, f(m, n))) ⟶ (∀(m, n : Subtype(numbers(H))) . g(m, advance(H, n)) = step(m, g(m, n))) ⟶ f = g
~~~

**范围**　先取右项在 H 内的位号，再对这个自然数归纳。证明唯一性，存在另由搬移加、乘得到。

### 2721

辅助引理　[`lookupAt`](../../PhilosophyLean/FregeRussellBooks.lean#L1874)

给定从自然数到 A 的无重复列，第 n 项反查位号得 n。

~~~text
∀(A : 𝒰[u]) (x : ℕ → A) . (∀(i, j : ℕ) . x(i) = x(j) ⟶ i = j) ⟶ (∀(n : ℕ) . lookup(x, x(n)) = n)
~~~

**范围**　这里先交来一列，再用查表定义 H，方向与 atPlace 不同。列外也返回零的约定只为把函数写全。

## 给定类也属于它自己的数

[第二章第 18–19 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=31>)

> A number is anything which is the number of some class

每一类与自己相似，一个数至少把原来的类收进来。G 属于 F 的数也就足以推出 G 和 F 的数相同。用这项规定看空类，和它相似的类只有它自己。

### 2689

概念与条件　[`classTest`](../../PhilosophyLean/FregeRussellBooks.lean#L598)

G 属于 F 的数，当且仅当 G 的数与 F 的数是同一外延。

~~~text
∀(A : 𝒰[u]) (F, G : A → Prop) . numberExtension(F, G) ↔ numberExtension(G) = numberExtension(F)
~~~

**范围**　数相等落在类的类这一级。没有据此说 G 和 F 有完全一样的成员。

### 2722

推论　[`emptyBundleFails`](../../PhilosophyLean/FregeRussellBooks.lean#L1995)

一个类也不收的空族不可能是任一类的数。

~~~text
∀(D : 𝒰[u]) . ¬IsNumber(λ(x : D → Prop) . ⊥)
~~~

**范围**　零反而收下空类。即便无个体，空类仍满足与自身配尽。

### 2690

概念与条件　[`zeroClass`](../../PhilosophyLean/FregeRussellBooks.lean#L625)

零收下 G，恰好当每一项都不在 G 中。

~~~text
∀(A : 𝒰[u]) (G : A → Prop) . nilNumber(A, G) ↔ (∀(a : A) . ¬G(a))
~~~

**范围**　这里 G 是零的成员，不能把成员关系读成 G 与数零相等。

## 一次计数用过的数码

[第二章第 15–17 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=29>)

> just n numbers from 1 up to n

数十件东西时，所用的数码从一到十，不包括零。下条按位置给出本次用到的标签，由每一步多一个未用过的标签，证明这段标签组成的类有 n 项。

### 2724

推论　[`initialLabels`](../../PhilosophyLean/FregeRussellBooks.lean#L2092)

用互不重复的标签表示一至 n，所用标签组成的类的数等于从零取 n 次后继所得的数。

~~~text
∀(A : 𝒰[u]) (n : ℕ) (tag : Fin(n) → A) . (∀(i,j : Fin(n)) . tag(i) = tag(j) ⟶ i = j) ⟶ numberExtension(usedLabels(tag)) = numeral(A,n)
~~~

**范围**　第 i 个位置标记数 i＋1。只给这 n 个位置配标签。n 为零时没有位置，标签类为空。

## 按删去一项的条件规定后继

[第三章第 22–24 页，第十三章第 132 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=35>)

> any term not belonging to the class

从一类中拿走一个成员，剩下的类属于原数。这条说法说明什么样的类属于后继。要是连一个这样的类也拿不到，仍可把这个条件写出来。

### 2691

推论　[`incrementNeverZero`](../../PhilosophyLean/FregeRussellBooks.lean#L628)

任一类族 n 的后继不同于零。

~~~text
∀(A : 𝒰[u]) (n : Bundle(A)) . increment(n) ≠ nilNumber(A)
~~~

**范围**　空类属于零，却没有成员可取出。n 本身不必已经是获得实例的数。

### 2692

推论　[`incrementTest`](../../PhilosophyLean/FregeRussellBooks.lean#L635)

G 属于 F 的数的后继，等价于用取走一点的关系说 G 的数紧随 F 的数。

~~~text
∀(A : 𝒰[u]) (F, G : A → Prop) . increment(numberExtension(F), G) ↔ Next(extensionCounting(A), numberExtension(F), numberExtension(G))
~~~

**范围**　这里两端各有一个类作代表。从关系回到 G 须把某个等数代表的那一点搬回来。

### 2695

推论　[`inductiveStep`](../../PhilosophyLean/FregeRussellBooks.lean#L696)

n 在从零起的后裔里，n 的后继也在。

~~~text
∀(A : 𝒰[u]) (n : Bundle(A)) . InductiveNumber(n) ⟶ InductiveNumber(increment(n))
~~~

**范围**　把每一个检验 n 的遗传性质再传一步。此处不要求后继有实例。

## 固定类型内后继的消去

[第八章第 77–79 页，参第三章末和第十三章](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=90>)

> have the same successor

在一个固定类型内，先取得一列彼此不同的对象。加进首项，还剩下整条尾列可用。这给找到下一个成员提供了一种办法。

### 2693

推论　[`representFinite`](../../PhilosophyLean/FregeRussellBooks.lean#L673)

若同一域内有无穷互异列，任一归纳数都可由一个类表示，且该类以外仍有无穷互异列。

~~~text
∀(A : 𝒰[u]) . Supply(λ(x : A) . ⊥) ⟶ (∀(n : Bundle(A)) . InductiveNumber(n) ⟶ (∃(F : A → Prop) . numberExtension(F) = n ∧ Supply(F)))
~~~

**范围**　每走一步都保留备用列。书中对每个 n 有一类恰有 n 项的说法，未直接交来一条共同的列。

### 2694

推论　[`incrementCancel`](../../PhilosophyLean/FregeRussellBooks.lean#L684)

若对象域里有一列按自然数编号、各项互异的对象，则任意两个归纳数，只要后继相同就相等。

~~~text
∀(A : 𝒰[u]) . Supply(λ(x : A) . ⊥) ⟶ (∀(n, m : Bundle(A)) . InductiveNumber(n) ⟶ InductiveNumber(m) ⟶ increment(n) = increment(m) ⟶ n = m)
~~~

**范围**　先让后继有实例，再从同一后继删点。九个体的例子可查这个条件省掉以后的情形。

## 沿着关系走与倒过来走

[第三章第 25–26 页，第四章第 35–36 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=37>)

> provided x is a term

祖先关系从关于全部遗传性质的说法得到。要排除一对，只需找一条性质。还可把这办法用于箭头反过来的关系。

### 2723

推论　[`separatedBranches`](../../PhilosophyLean/FregeRussellBooks.lean#L2052)

若在左边这件事会沿 R 保持，x 在左而 y 不在，x 就不能作 y 的 R 祖先。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (left : A → Prop) . Hereditary(R, left) ⟶ (∀(x, y : A) . left(x) ⟶ ¬left(y) ⟶ ¬ancestorOf(R, x, y))
~~~

**范围**　给出一个分离条件即可。没有用 x、y 在纸面的位置规定 R。

### 2729

推论　[`backwards`](../../PhilosophyLean/FregeRussellBooks.lean#L3383)

若从 x 沿 R 至少走一步能到 y，从 y 沿逆关系至少走一步就能到 x。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x, y : A) . Follows(R, x, y) ⟶ Follows(rev(R), y, x)
~~~

**范围**　这里 Follows 取正步。若有回路，正步仍可回到原点。

## 以介于关系给直线定向

[第四章第 31–34、39–40 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=44>)

> called connected

成序关系的反向不能同时成立。第 39 页另从介于关系出发，选定两点的左右位置，分成五个区域，再按各区的规定比较线上各点。

### 2696

推论　[`asymmetric`](../../PhilosophyLean/FregeRussellBooks.lean#L728)

在一个严格全序里，x 在 y 前则 y 不在 x 前。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . Serial(R) ⟶ (∀(x, y : A) . R(x, y) ⟶ ¬R(y, x))
~~~

**范围**　用传递性和任何一项不在自身之前。相异者可比在这一步未用。

### 2726

推论　[`localIrrefl`](../../PhilosophyLean/FregeRussellBooks.lean#L2780)

介于关系满足选出的六条，若 x 在第 i 区，则区内比较不会把 x 放到 x 自己前面。

~~~text
∀(A : 𝒰[u]) (B : A → A → A → Prop) (a, b, x : A) . SixLaws(B) ⟶ (∀(i : ℕ) . Zone(B, a, b, x, i) ⟶ ¬localLeft(B, a, b, i, x, x))
~~~

**范围**　两锚点所在的单点区内根本不发生这种比较。这里只说一个区。

### 2727

概念与条件　[`forwardAnchors`](../../PhilosophyLean/FregeRussellBooks.lean#L2832)

分区时指定的第一点按此定义在第二点左边。

~~~text
∀(A : 𝒰[u]) (B : A → A → A → Prop) (a, b : A) . leftOf(B, a, b, anchorA(B, a, b), anchorB(B, a, b))
~~~

**范围**　只凭区号就有这个结果。若所取两点重合，此条也照样成立，会妨碍反自反性。构造全序处另给两点相异。

### 2728

例证　[`sparseSix`](../../PhilosophyLean/FregeRussellBooks.lean#L2918)

只给西、甲、乙及甲、乙、东两组三点的介于事实及其端点反转，就能满足去掉第五条所留的六条。

~~~text
SixLaws(Sparse)
~~~

**范围**　逐种核对已列的事实。外端之间的介于事实没有自动添上，能否复原第五条另查。

## 一排数和配给它的那一排

[第五章第 49–51 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=61>)

> the first ten integers

先写十项，再把关系延至无穷行列。平方数同原列重叠多少和平方映射是否配尽原列，是两件各得检验的事。

### 2730

辅助引理　[`squareRises`](../../PhilosophyLean/FregeRussellBooks.lean#L3633)

自然数 m 小于 n，则 m 的平方小于 n 的平方。

~~~text
∀(m, n : ℕ) . m < n ⟶ m · m < n · n
~~~

**范围**　允许 m 为零。正性用在较大的 n 上。

### 2731

推论　[`skip`](../../PhilosophyLean/FregeRussellBooks.lean#L3642)

若 f 在自然数上严格递增，把从 k 起的尾列仍送进这段且漏掉其中一项，逐行就给出尾列与其真部分的一一配对。

~~~text
∀(k : ℕ) (f : ℕ → ℕ) . (∀(x, z : ℕ) . x < z ⟶ f(x) < f(z)) ⟶ (∀(x : ℕ) . k ≤ x ⟶ k ≤ f(x)) ⟶ (∃(y : ℕ) . k ≤ y ∧ (∀(x : ℕ) . k ≤ x ⟶ f(x) ≠ y)) ⟶ properRow(k, f)
~~~

**范围**　一一性来自严格递增，遗漏是另给的见证。步长没有指定。

### 2732

推论　[`revPerm`](../../PhilosophyLean/FregeRussellBooks.lean#L3697)

若 R 在 D 上为置换，把关系反过来仍是 D 上的置换。

~~~text
∀(A : 𝒰[u]) (D : A → Prop) (R : A → A → Prop) . PermOn(D, R) ⟶ PermOn(D, rev(R))
~~~

**范围**　交换关系的域与逆域，两者原已是 D。没有把 D 外对象也列进去。

### 2733

辅助引理　[`composeOne`](../../PhilosophyLean/FregeRussellBooks.lean#L3701)

先沿 R 再沿 S。若二者都是每个右项至多配一个左项，复合也如此。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : 𝒰[w]) (R : A → B → Prop) (S : B → C → Prop) . OneMany(R) ⟶ OneMany(S) ⟶ OneMany(product(R, S))
~~~

**范围**　先锁定中间项，再锁定左项。无须每一右项都有所配。

## 下段的比较和界点的唯一性

[第七章第 72–73 页，参第十章第 98–99 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=85>)

> their logical sum

第七章把有理比的严格前项合成段，用包含关系比较各段。第十章再从任意一类成员的前项组成的段出发。若这个段恰好由某一项的所有前项组成，便以该项为界点。

### 2697

推论　[`compareSegments`](../../PhilosophyLean/FregeRussellBooks.lean#L820)

严格全序里的任意两个向下闭、没有最大项的段必有一个包含在另一个中。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . Serial(R) ⟶ (∀(F, G : A → Prop) . Segment(R, F) ⟶ Segment(R, G) ⟶ Included(F, G) ∨ Included(G, F))
~~~

**范围**　只须向下闭和相异可比，再对有无差项分情形。可容许两段相同。

### 2702

推论　[`boundaryUnique`](../../PhilosophyLean/FregeRussellBooks.lean#L952)

在严格全序中，若 a、b 同为 F 的界点，则 a＝b。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (F : A → Prop) (a, b : A) . Serial(R) ⟶ Boundary(R, F, a) ⟶ Boundary(R, F, b) ⟶ a = b
~~~

**范围**　这里每个前项各可找自己的 F 成员。结论只给唯一性。

## 把某个自然数移到最后

[第九章第 89–90 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=101>)

> thin out this series

保留同一批项，换个先后，须先查新关系还能成序。原书以二为例。

### 2701

推论　[`movedOrder`](../../PhilosophyLean/FregeRussellBooks.lean#L920)

自然数从零起，任选 k 移到末尾，别的项按原大小排，所得仍是严格全序。

~~~text
∀(k : ℕ) . Serial(toEnd(k))
~~~

**范围**　不证明同原序相似。原序无末项，据此另得不同的关系数。

## 套用两次邻域条件

[第十一章第 114–116 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=127>)

> any interval

要在输出的一段里管住复合函数的值，可以先在中间一列取段，再回到第一列取段。

### 2703

推论　[`continuousComposite`](../../PhilosophyLean/FregeRussellBooks.lean#L977)

若 f 在 x 连续，g 在 f(x) 连续，先 f 后 g 的复合就在 x 连续。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (D : 𝒰[w]) (R : A → A → Prop) (S : B → B → Prop) (T : D → D → Prop) (f : A → B) (g : B → D) (x : A) . ContinuousAt(R, S, f, x) ⟶ ContinuousAt(S, T, g, f(x)) ⟶ ContinuousAt(R, T, λ(y : A) . g(f(y)), x)
~~~

**范围**　只取两侧开区间的版本。没有这样的输出区间时条件可空真。没有推到端点用的另一种定义。

## 置换的域与乘积的逆

[第五章第 47–48、50–51 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=63>)

> the combination of two permutations

置换须一一配对，又要两端恰好是同一批对象。从 x 先经 R 到 y，再经 S 到 z，反向由 z 先经 S 的逆回到 y，再经 R 的逆回到 x。

### 2734

推论　[`compositeDomain`](../../PhilosophyLean/FregeRussellBooks.lean#L3707)

若 R 和 S 都在 D 上给置换，其积的左域恰为 D。

~~~text
∀(A : 𝒰[u]) (D : A → Prop) (R, S : A → A → Prop) . PermOn(D, R) ⟶ PermOn(D, S) ⟶ dom(product(R, S)) = D
~~~

**范围**　每个中间项到达的是 D，恰能接上第二次。右域从反向再证。

### 2735

推论　[`revProduct`](../../PhilosophyLean/FregeRussellBooks.lean#L3720)

先沿 R 再沿 S 所得关系的逆，等于先走 S 的逆再走 R 的逆。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : 𝒰[w]) (R : A → B → Prop) (S : B → C → Prop) . rev(product(R, S)) = product(rev(S), rev(R))
~~~

**范围**　这是任意关系的外延等号，见证两边的是同一个中间项。

### 2736

例证　[`sixPerm`](../../PhilosophyLean/FregeRussellBooks.lean#L3783)

三字母六种列法中，每种都使位置到字母的一一配对成为全体上的置换。

~~~text
∀(p : Letter × (Letter × Letter)) . p ∈ six ⟶ PermOn(λ(x : Letter) . ⊤, λ(i, x : Letter) . atPosition(p, i) = x)
~~~

**范围**　位置也用三个字母编码。没有在这一条单独证明列举无漏。

## 一对多关系沿对应的传递

[第六章第 53–55 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=66>)

> if one is serial

第 55 页说明，与所取的具体项无关而只涉及关系形式的判断可以传译。用第五章的一对多关系来验算，给定右项至多只有一个左项的条件，经过相似对应仍然成立。

### 2737

推论　[`oneManyImage`](../../PhilosophyLean/FregeRussellBooks.lean#L4785)

若 P 到 Q 有全域同构，且 P 的每个右项至多配一个左项，则 Q 也如此。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (P : A → A → Prop) (Q : B → B → Prop) (m : Correlator(P, Q)) . OneMany(P) ⟶ OneMany(Q)
~~~

**范围**　用满射把右项和两个候选左项送回去，由反映关系才能应用 P 的条件。

## 从各有 n＋1 项的系列取出首项

[第六章第 55–57 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=68>)

> fifteen terms

在两个等长的有限系列中各取出首项，配好剩余项以后再把两首项配在一起。余项只剩一点时，严格次序里已经没有关系对。这里仍把留下来的项记在指定类中。

### 2738

辅助引理　[`dropSerial`](../../PhilosophyLean/FregeRussellBooks.lean#L4895)

若 P 在 F 上成严格全序，删去 a 后限制在余类仍成严格全序。

~~~text
∀(A : 𝒰[u]) (P : A → A → Prop) (F : A → Prop) . Serial(onClass(P, F)) ⟶ (∀(a : A) . Serial(onClass(P, without(F, a))))
~~~

**范围**　a 不在 F 里也可以照做。余类为空也合乎这三个序条件。

### 2739

推论　[`firstExists`](../../PhilosophyLean/FregeRussellBooks.lean#L4902)

有 n 加一项的 F 若成严格全序，就有其中一项先于其余各项。

~~~text
∀(A : 𝒰[u]) (P : A → A → Prop) (F : A → Prop) (n : ℕ) . numeral(A, n + 1, F) ⟶ Serial(onClass(P, F)) ⟶ (∃(a : A) . LeastIn(P, F, a))
~~~

**范围**　用数外延知道这个类的大小。存在一步实际用到非空和有限。

### 2740

推论　[`deleteAny`](../../PhilosophyLean/FregeRussellBooks.lean#L4925)

F 属于 n 加一这个数的外延，删去它的任一成员，余类都属于 n。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) (n : ℕ) . numeral(A, n + 1, F) ⟶ (∀(a : A) . F(a) ⟶ numeral(A, n, without(F, a)))
~~~

**范围**　不只适用于见证后继关系的那一点。能删任意点才好按先后指定删谁。

### 2741

辅助引理　[`firstHasNoEarlier`](../../PhilosophyLean/FregeRussellBooks.lean#L4931)

a 是 F 中最先的一项，若 F 上成严格全序，则余类中没有一项在 a 之前。

~~~text
∀(A : 𝒰[u]) (P : A → A → Prop) (F : A → Prop) . Serial(onClass(P, F)) ⟶ (∀(a, x : A) . LeastIn(P, F, a) ⟶ without(F, a, x) ⟶ ¬P(x, a))
~~~

**范围**　最先的定义给出 a 到其余各项的关系，另用不对称性排除倒向。

### 2742

推论　[`addFirst`](../../PhilosophyLean/FregeRussellBooks.lean#L4935)

两边成严格全序，去掉各自首项后恰有覆盖两余类的双向保序配对，便有覆盖原两类的双向保序配对。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (P : A → A → Prop) (Q : B → B → Prop) (S : A → B → Prop) (F : A → Prop) (G : B → Prop) (a : A) (b : B) . Serial(onClass(P, F)) ⟶ Serial(onClass(Q, G)) ⟶ LeastIn(P, F, a) ⟶ LeastIn(Q, G, b) ⟶ Matches(without(F, a), without(G, b), S) ⟶ Aligned(P, Q, S) ⟶ (∃(T : A → B → Prop) . Matches(F, G, T) ∧ Aligned(P, Q, T))
~~~

**范围**　证明把两首项配上。结论要求有一套配法，未在结论中指定它延长旧配法，更没有要求唯一。

## 把有限一段安在无穷列后面

[第六章第 56–57 页，第九章第 90 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=68>)

> fifteen terms

十五项的例子要用有限。作为检验，按 n，n 加一，…… 排下去，再接上倒序的 n 减一到零。取 n 为零，后面那段空缺。

### 2743

例证　[`tailSerial`](../../PhilosophyLean/FregeRussellBooks.lean#L5016)

每个 n 的这种排法都成严格全序，每个自然数都参与关系。

~~~text
∀(n : ℕ) . Serial(tailOrder(n)) ∧ (∀(x : ℕ) . inField(tailOrder(n), x))
~~~

**范围**　同一批对象全数保留，不能用漏掉几项来解释次序的差别。

### 2744

推论　[`tailBound`](../../PhilosophyLean/FregeRussellBooks.lean#L5033)

尾段长 n 的排法同长 k 的排法若有保序双射，便有 k 不超过 n。

~~~text
∀(n, k : ℕ) (m : Correlator(tailOrder(n), tailOrder(k))) . k ≤ n
~~~

**范围**　由末项逐一往回认原像。只写出一个方向，反过来应用就得到相等。

## 随对应移送指定方向的两点

[第六章第 58–59 页及第 58 页脚注，回读第四章第 39 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=71>)

> a correlator of

a、b 先后定好，直线各点按它们同 a、b 的关系落进五个区域。在另一边也得用所对应的那两个点，按同一次序来定方向。

### 2745

推论　[`zoneImage`](../../PhilosophyLean/FregeRussellBooks.lean#L5165)

保持和反映介于的点双射使 x 在 a、b 所定的第 i 区，恰当它的像在两像所定的第 i 区。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (U : A → A → A → Prop) (V : B → B → B → Prop) (f : BetweenMap(U, V)) (a, b, x : A) (i : ℕ) . Zone(U, a, b, x, i) ↔ Zone(V, point(f, a), point(f, b), point(f, x), i)
~~~

**范围**　兼管取两锚点本身的情形。保持点的相异靠单射。

### 2746

推论　[`localImage`](../../PhilosophyLean/FregeRussellBooks.lean#L5188)

该双射下，固定区号的内部左于条件前后等价。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (U : A → A → A → Prop) (V : B → B → B → Prop) (f : BetweenMap(U, V)) (a, b, x, y : A) (i : ℕ) . localLeft(U, a, b, i, x, y) ↔ localLeft(V, point(f, a), point(f, b), i, point(f, x), point(f, y))
~~~

**范围**　说的是用给定编号构造的比较条件。两项是否真在这个区仍由各自的分区条件来查。

## 图二中的五点和有序对

[第六章第 60–61 页，图二](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=72>)

> connecting them by arrows

五个点原有七个有序对，添入 ae 后，出现过的第一项和第二项分别都没有变。把字母略去，一句不提点名的判断仍能指出变化。

### 2747

例证　[`sameEnds`](../../PhilosophyLean/FregeRussellBooks.lean#L5237)

七箭图和八箭图正域相等，逆域也相等，每一点都在各自的关系域中。

~~~text
dom(seven) = dom(eight) ∧ dom(rev(seven)) = dom(rev(eight)) ∧ (∀(x : Fin(5)) . inField(seven, x)) ∧ (∀(x : Fin(5)) . inField(eight, x))
~~~

**范围**　两张图里点相同，未要求每一点都既作出发点又作到达点。

### 2748

例证　[`sourceInTheTwoMaps`](../../PhilosophyLean/FregeRussellBooks.lean#L5345)

「有一点指向每个异点」可以写成只用同一、箭头、否定、合取和全称量词的句子。图二添上 ae，原来的点和边都保留下来，这句话由假变真。

~~~text
(∀(A : 𝒰[u]) (P : A → A → Prop) (e : ℕ → A) . readAs(P,e,universalSource) ↔ (∃(x : A) . ∀(y : A) . x ≠ y ⟶ P(x,y))) ∧ (∀(e : ℕ → Fin(5)) . Matches(inField(seven),inField(eight),Eq) ∧ Preserves(seven,eight,Eq) ∧ ¬readAs(seven,e,universalSource) ∧ readAs(eight,e,universalSource))
~~~

**范围**　第 61 页由罗素提出添 ae。这里用无专名的句子认出添边的结果，先按任意关系和赋值核明句义，再用两图检验。

## 正一步与逆关系

[第七章第 63–64 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=76>)

> the relation of n + 1 to n

第 64 页把正一写成 n＋1 对 n 的关系。调换关系的两端，便是负一。原数 n 可以是无穷基数，相继的两端也可能相同。

### 2749

推论　[`signReversal`](../../PhilosophyLean/FregeRussellBooks.lean#L5929)

负 m 步的关系两向都至多一值，反过来恰得正 m 步。

~~~text
∀(A : 𝒰[u]) (m : ℕ) . Pairing(backward[A:=A](m)) ∧ rev(backward[A:=A](m)) = forward(m)
~~~

**范围**　有数可走的条件没有消失。任意给一数都能往回退 m 步，并不在结论内。

## 分母为一的比和比的两个端点

[第七章第 64–65 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=76>)

> between two inductive numbers

先依照 xn 等于 ym 的条件读比。把 0 写入其中一处，还须在另一处看乘法能否消去。

### 2750

概念与条件　[`denominatorOne`](../../PhilosophyLean/FregeRussellBooks.lean#L5967)

x 与 y 成 m 比一，当且仅当 x 是 m 乘 y。

~~~text
∀(m, x, y : ℕ) . ratio(m, 1, x, y) ↔ x = m · y
~~~

**范围**　m、x、y 都可为零。这里只把关系应用展开。

### 2751

推论　[`extremeRatios`](../../PhilosophyLean/FregeRussellBooks.lean#L5979)

m、n 都正时，零比 n 恰只要求左项为零，m 比零恰只要求右项为零。

~~~text
∀(m, n : ℕ) . 0 < m ⟶ 0 < n ⟶ ratio(0, n) = (λ(x, x′ : ℕ) . x = 0) ∧ ratio(m, 0) = (λ(x, y : ℕ) . y = 0)
~~~

**范围**　没有合并两处零。m、n 的正性各管一个消去。

## 用不同的整数对写同一个比

[第七章第 65–66 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=77>)

> less than p/q

以 (a,b) 写一个比，只要两数不都为零就叫有效。令 (a,b)、(c,d)、(e,f) 依次称甲、乙、丙。相邻的交叉积是 ad 和 cb、cf 和 ed。比较首尾则用 af 和 eb。

### 2752

辅助引理　[`crossTrans`](../../PhilosophyLean/FregeRussellBooks.lean#L6027)

若乙有效，甲乙的交叉积相等，乙丙的交叉积也相等，便有 af 等于 eb。

~~~text
∀(a, b, c, d, e, f : ℕ) . Valid(c, d) ⟶ a · d = c · b ⟶ c · f = e · d ⟶ a · f = e · b
~~~

**范围**　可消 c 或消 d，不必同时为正。双零不能这样居中转接。

### 2753

辅助引理　[`positiveFactors`](../../PhilosophyLean/FregeRussellBooks.lean#L6058)

两个自然数之积若严格小于另两个的积，后一积的两个因子各自都正。

~~~text
∀(a, b, c, d : ℕ) . a · b < c · d ⟶ 0 < c ∧ 0 < d
~~~

**范围**　只从严格不等得到。左边乘积可以为零。

### 2754

辅助引理　[`chainCross`](../../PhilosophyLean/FregeRussellBooks.lean#L6061)

若 ad 小于 cb，且 cf 小于 ed，则 af 小于 eb。

~~~text
∀(a, b, c, d, e, f : ℕ) . a · d < c · b ⟶ c · f < e · d ⟶ a · f < e · b
~~~

**范围**　前一条件推出 c 正，后一条件推出 d 正，因此中项所需的正性不必另给。

### 2755

推论　[`replaceRight`](../../PhilosophyLean/FregeRussellBooks.lean#L6070)

若 ad 小于 cb，cf 等于 ed，且丙有效，则 af 小于 eb。

~~~text
∀(a, b, c, d, e, f : ℕ) . a · d < c · b ⟶ c · f = e · d ⟶ Valid(e, f) ⟶ a · f < e · b
~~~

**范围**　替入右侧时，等式本身不能排除换入一个双零。

### 2756

推论　[`replaceLeft`](../../PhilosophyLean/FregeRussellBooks.lean#L6086)

若 ad 等于 cb，甲有效，且 cf 小于 ed，则 af 小于 eb。

~~~text
∀(a, b, c, d, e, f : ℕ) . a · d = c · b ⟶ Valid(a, b) ⟶ c · f < e · d ⟶ a · f < e · b
~~~

**范围**　改换左侧所需的有效性落在甲。与上一条合用便可两端一起改写。

### 2757

概念与条件　[`representatives`](../../PhilosophyLean/FregeRussellBooks.lean#L6100)

每一比对象都能写成某一有效整数对表示的关系。

~~~text
∀(x : RatioObject) . ∃(m, n : ℕ) (v : Valid(m, n)) . x = fraction(m, n, v)
~~~

**范围**　这是对象定义携带的存在条件。并未由此取到唯一一对整数。

### 2758

推论　[`sameObject`](../../PhilosophyLean/FregeRussellBooks.lean#L6105)

两有效写法给出同一比对象，恰当 ad 等于 cb。

~~~text
∀(a, b, c, d : ℕ) . ∀(v : Prf(Valid(a, b))) (w : Prf(Valid(c, d))) . fraction(a, b, v) = fraction(c, d, w) ↔ a · d = c · b
~~~

**范围**　按关系的外延认同对象。写法中的数可以不同，证明有效的凭据不参加比较。

### 2759

推论　[`compareFractions`](../../PhilosophyLean/FregeRussellBooks.lean#L6122)

在两有效写法下，两比对象的先后恰可由 ad 小于 cb 判定。

~~~text
∀(a, b, c, d : ℕ) . ∀(v : Prf(Valid(a, b))) (w : Prf(Valid(c, d))) . precedes(fraction(a, b, v), fraction(c, d, w)) ↔ a · d < c · b
~~~

**范围**　对象比较原来只要在两关系中各找一对项作严格比较。把见证换成指定写法需两次替换。

## 中间的比和两端

[第七章第 65–66 页及第 66 页脚注](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=78>)

> no two terms are consecutive

在两比之间添一个比，分子取两个分子的和，分母也取和。只保留分子分母都正的比时，还能在给定一项的两旁各找一项。

### 2760

辅助引理　[`mediant`](../../PhilosophyLean/FregeRussellBooks.lean#L6158)

若 ad 小于 cb，则 a 乘 (b+d) 小于 (a+c) 乘 b，且 (a+c) 乘 d 小于 c 乘 (b+d)。

~~~text
∀(a, b, c, d : ℕ) . a · d < c · b ⟶ a · (b + d) < (a + c) · b ∧ (a + c) · d < c · (b + d)
~~~

**范围**　分子分母分别相加。一般所得不与两比的算术平均相等。

### 2761

推论　[`noEndpoints`](../../PhilosophyLean/FregeRussellBooks.lean#L6172)

a、b 都正时，a 比二倍 b 在 a 比 b 前，二倍 a 比 b 在它后。

~~~text
∀(a, b : ℕ) . ∀(pa : Prf(0 < a)) (pb : Prf(0 < b)) . precedes(fraction(a, 2 · b, Or.inl(pa)), fraction(a, b, Or.inl(pa))) ∧ precedes(fraction(a, b, Or.inl(pa)), fraction(2 · a, b, Or.inr(pb)))
~~~

**范围**　限正有限比。没有据此取消前面连零比和无穷比都在内时的端点。

## 平方的偶性

[第七章第 67 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=79>)

> in its lowest terms

若两个平方正好相差一倍，先只看大平方的偶性。把一边减半后，另一边也得再过同一道检查。

### 2762

辅助引理　[`evenSquare`](../../PhilosophyLean/FregeRussellBooks.lean#L6206)

若 a 平方等于二倍某自然数 b，便有 p 使 a 等于二倍 p。

~~~text
∀(a, b : ℕ) . a · a = 2 · b ⟶ (∃(p : ℕ) . a = 2 · p)
~~~

**范围**　b 未必要是一个平方。零也能写成二倍。

### 2763

推论　[`halfStep`](../../PhilosophyLean/FregeRussellBooks.lean#L6216)

若 a² 等于 2b²，便有 p 使 a 等于 2p 且 b² 等于 2p²。

~~~text
∀(a, b : ℕ) . a · a = 2 · (b · b) ⟶ (∃(p : ℕ) . a = 2 · p ∧ b · b = 2 · (p · p))
~~~

**范围**　这里只减了第一边，等式中换过两数的地位。再做一次才两边都减半。

## 向平方为二的缺口逼近

[第七章第 67–68 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=80>)

> after a certain one

记 T 把 (m,n) 换成 (m+2n,m+n)，做两次所得为 (t,s)。取正分母时 m² 与 2n² 的差只给出平方误差的分子。要检查按预先指定的精度靠近，还要看新分母。此算法是项目为原段给的一个实现。

### 2764

辅助引理　[`flipError`](../../PhilosophyLean/FregeRussellBooks.lean#L6236)

新分子平方加旧分子平方，等于二倍的新旧分母平方之和。

~~~text
∀(m, n : ℕ) . (m + 2 · n) · (m + 2 · n) + m · m = 2 · ((m + n) · (m + n)) + 2 · (n · n)
~~~

**范围**　也就是旧误差分子变号。以两个和来表达，避免自然数的减法截断。

### 2765

辅助引理　[`improve`](../../PhilosophyLean/FregeRussellBooks.lean#L6241)

走两次，t² 加 2n² 等于 2s² 加 m²。ms 小于 tn 恰当 m² 小于 2n²，tn 小于 ms 恰当 2n² 小于 m²。

~~~text
∀(m, n : ℕ) . [t : ℕ ≔ (m + 2 · n) + 2 · (m + n)] [s : ℕ ≔ (m + 2 · n) + (m + n)] t · t + 2 · (n · n) = 2 · (s · s) + m · m ∧ (m · s < t · n ↔ m · m < 2 · (n · n)) ∧ (t · n < m · s ↔ 2 · (n · n) < m · m)
~~~

**范围**　三个整数式对零也成立。用作两个比的大小判据时另须查写法有效。

### 2795

推论　[`unitError`](../../PhilosophyLean/FregeRussellBooks.lean#L6727)

从 (1,1) 开始，每次走两步，第 i 项的 m² 加一等于 2n²，且分母 n 大于 i。

~~~text
∀(i : ℕ) . [p : Pos ≔ approximant(i)] m(p) · m(p) + 1 = 2 · (n(p) · n(p)) ∧ i < n(p)
~~~

**范围**　第零项就是起点。取齐分母才读得出平方之差为一除以分母平方。

## 只收两项都正的写法

[第七章第 65–66 页，参第 74 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=78>)

> no two terms are consecutive

比的关系可以有端点。下面为谈平方和段运算，只收能写成一对正整数的比。写法 (m,n) 记作 p，所给出的关系才是一个点。

### 2766

概念与条件　[`writePoint`](../../PhilosophyLean/FregeRussellBooks.lean#L6268)

每一点都有一种两项为正的写法。

~~~text
∀(x : Point) . ∃(p : Pos) . x = atRatio(p)
~~~

**范围**　由取点范围保证，未规定最小分母。

### 2767

推论　[`pointEq`](../../PhilosophyLean/FregeRussellBooks.lean#L6272)

两种正写法给同一点，恰当交叉积相等。

~~~text
∀(p, q : Pos) . atRatio(p) = atRatio(q) ↔ m(p) · n(q) = m(q) · n(p)
~~~

**范围**　原来的整数对仍可以不同。

### 2768

推论　[`pointLt`](../../PhilosophyLean/FregeRussellBooks.lean#L6276)

第一点早于第二点，恰当第一分子乘第二分母小于第二分子乘第一分母。

~~~text
∀(p, q : Pos) . lt(atRatio(p), atRatio(q)) ↔ m(p) · n(q) < m(q) · n(p)
~~~

**范围**　换用另一正写法不改变次序。

### 2769

推论　[`pointSerial`](../../PhilosophyLean/FregeRussellBooks.lean#L6279)

所有这些点按上述关系成严格全序。

~~~text
Serial(lt)
~~~

**范围**　限到子类不会使相异者失去可比性。

### 2770

推论　[`pointDense`](../../PhilosophyLean/FregeRussellBooks.lean#L6283)

两个点有严格先后，总有另一点在二者之间。

~~~text
∀(x, y : Point) . lt(x, y) ⟶ (∃(z : Point) . lt(x, z) ∧ lt(z, y))
~~~

**范围**　取分子之和与分母之和，再查两者都正。未引入新的无理点。

### 2771

推论　[`pointOpen`](../../PhilosophyLean/FregeRussellBooks.lean#L6290)

每一点都有较早的点，也有较晚的点。

~~~text
∀(x : Point) . (∃(y : Point) . lt(y, x)) ∧ (∃(y : Point) . lt(x, y))
~~~

**范围**　各取一半与二倍的比，不要求存在紧邻项。

## 由平方小于二确定的正有理下段

[第七章第 67–69 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=80>)

> their squares less than 2

初定义只说能找到一种写法，分子平方小于两倍分母平方。若要按这个条件把诸比真正分成两段，得先看换写法是否把一个比送到另一边。

### 2772

辅助引理　[`squareDown`](../../PhilosophyLean/FregeRussellBooks.lean#L6296)

若 b 为正、ad 不大于 cb 且 c² 小于 2d²，则 a² 小于 2b²。

~~~text
∀(a, b, c, d : ℕ) . 0 < b ⟶ a · d ≤ c · b ⟶ c · c < 2 · (d · d) ⟶ a · a < 2 · (b · b)
~~~

**范围**　对自然数把交叉积平方后再消去公因子。右侧严格不等式已排除 d 为零。

### 2773

推论　[`lowerTest`](../../PhilosophyLean/FregeRussellBooks.lean#L6308)

给定正写法，所得点属下侧恰当它自己的分子平方小于两倍分母平方。

~~~text
∀(p : Pos) . lower(atRatio(p)) ↔ m(p) · m(p) < 2 · (n(p) · n(p))
~~~

**范围**　起初用某一种写法作的定义，此处才保证用任一种也行。

### 2774

推论　[`upperTest`](../../PhilosophyLean/FregeRussellBooks.lean#L6311)

不在下侧恰当两倍分母平方严格小于分子平方。

~~~text
∀(p : Pos) . ¬lower(atRatio(p)) ↔ 2 · (n(p) · n(p)) < m(p) · m(p)
~~~

**范围**　从不小于改成大于，须用无正分母恰好取等的证明。

### 2775

推论　[`closerBelow`](../../PhilosophyLean/FregeRussellBooks.lean#L6321)

对任一下侧正写法，走两次 T，所得点仍在下侧且严格变大。

~~~text
∀(p : Pos) . lower(atRatio(p)) ⟶ lower(atRatio(closer(p))) ∧ lt(atRatio(p), atRatio(closer(p)))
~~~

**范围**　据此可以排除下侧有最大项。逼近指定误差要另看分母。

### 2776

推论　[`closerAbove`](../../PhilosophyLean/FregeRussellBooks.lean#L6330)

对任一上侧正写法，走两次 T，所得点仍在上侧且严格变小。

~~~text
∀(p : Pos) . ¬lower(atRatio(p)) ⟶ ¬lower(atRatio(closer(p))) ∧ lt(atRatio(closer(p)), atRatio(p))
~~~

**范围**　从任意上项出发，这比只给出一条递减列更有用。

### 2797

推论　[`squareTest`](../../PhilosophyLean/FregeRussellBooks.lean#L6841)

一点乘自身小于二，恰当该点属于下侧。

~~~text
∀(p : Pos) . lt(atRatio(times(p, p)), atRatio(twoPos)) ↔ lower(atRatio(p))
~~~

**范围**　把整数平方的判据接到已经定义的比乘法上。

### 2798

推论　[`squareCofinal`](../../PhilosophyLean/FregeRussellBooks.lean#L6846)

对每个小于二的正比 z，能找到一个下侧的正比 p，使 z＜p²＜2。

~~~text
∀(z : Pos) . lt(atRatio(z), atRatio(twoPos)) ⟶ (∃(p : Pos) . lower(atRatio(p)) ∧ lt(atRatio(z), atRatio(times(p, p))))
~~~

**范围**　所找到的平方本身仍小于二。把 z 放在它下方，为下段乘法覆盖每一点作准备。

## 四种切法的上下界点

[第七章第 69–71 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=82>)

> the first term after all of them

允许把顺序倒过来，所以取下极限时仍能使用取上极限的手续。四种切法要查的是两边各有无端项。

### 2777

辅助引理　[`afterReversal`](../../PhilosophyLean/FregeRussellBooks.lean#L6380)

严格全序的逆关系仍是严格全序。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . Serial(R) ⟶ Serial(rev(R))
~~~

**范围**　只保留严格成序，未说良序也能如此倒转。

### 2778

推论　[`segmentBorder`](../../PhilosophyLean/FregeRussellBooks.lean#L6383)

设 F 向下封闭，每个 F 项之后都还有 F 项。z 是 F 的界点，当且仅当 z 的前项恰好是全体 F 项。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (F : A → Prop) . Segment(R, F) ⟶ (∀(z : A) . Boundary(R, F, z) ↔ (∀(x : A) . R(x, z) ↔ F(x)))
~~~

**范围**　按定义，界点的前项先同「处在某一 F 项以前」相比，两个段条件才让后者等于 F。

### 2779

推论　[`gapCriterion`](../../PhilosophyLean/FregeRussellBooks.lean#L6388)

若在严格全序中 F 是这样的下段，且 F 外每项在外面仍有更早一项，就没有 F 的界点。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (F : A → Prop) . Serial(R) ⟶ Segment(R, F) ⟶ (∀(x : A) . ¬F(x) ⟶ (∃(y : A) . ¬F(y) ∧ R(y, x))) ⟶ ¬(∃(z : A) . Boundary(R, F, z))
~~~

**范围**　若有，界点自己在 F 外，却成了外面最先的项。这里没有否认普通的上界存在。

### 2780

推论　[`endpointSplit`](../../PhilosophyLean/FregeRussellBooks.lean#L6416)

在每一项都在场的稠密严格全序，z 是不晚于 z 的那些项的最后一项，又是所有比 z 晚的项的下极限。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . Serial(R) ⟶ (∀(x, y : A) . R(x, y) ⟶ (∃(z : A) . R(x, z) ∧ R(z, y))) ⟶ (∀(x : A) . inField(R, x)) ⟶ (∀(z : A) . lastOf(R, λ(x : A) . ¬R(z, x), z) ∧ upperLimit(rev(R), λ(x : A) . R(z, x), z))
~~~

**范围**　极限依第 70 页三项判准。若 z 已是末项，后者取空类，仍可能满足。参看第十章两端的讨论。

## 让有理比本身给出一个实数

[第七章第 71–73 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=84>)

> lower section has no maximum

把正比 x 的所有严格前项收成下段，作为与 x 对应的有理实数。直接在段之间论包含，可以补进原先不给任何一点充当边界的段。

### 2781

推论　[`partSerial`](../../PhilosophyLean/FregeRussellBooks.lean#L6446)

在严格全序的开下段之间，用真包含比较得到严格全序。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . Serial(R) ⟶ Serial(part[R:=R])
~~~

**范围**　把相互包含转成谓词相等，继而得到段相等。未要求各段有界点。part 取给定关系 R 为隐参数。

### 2782

推论　[`properFractions`](../../PhilosophyLean/FregeRussellBooks.lean#L6504)

按一所得的下段，恰收分子小于分母的正比。

~~~text
∀(p : Pos) . val(rationalCut(unity), atRatio(p)) ↔ m(p) < n(p)
~~~

**范围**　等于一的所有写法全都排除在外。

### 2783

推论　[`rootUnion`](../../PhilosophyLean/FregeRussellBooks.lean#L6512)

让每一个平方小于二的正比给出一个有理下段，把这些段取并，恰得平方小于二这整个段。

~~~text
cutUnion(rationalBelow) = rootCut
~~~

**范围**　要收回每个原项，须能再找到一个较大的下侧点。只凭向下闭只够证明另一方向。

## 先在正整数对上算

[第七章第 66、73–74 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=85>)

> in all possible ways

分母相乘、分子作交叉乘积之和给和的写法。分子分母分别相乘给积的写法。留意哪一次等号落在整数对上，哪一次只说表示同一个比。

### 2784

辅助引理　[`posExt`](../../PhilosophyLean/FregeRussellBooks.lean#L6550)

正整数对的分子相同、分母相同，便是同一正整数对。

~~~text
∀(p, q : Pos) . m(p) = m(q) ⟶ n(p) = n(q) ⟶ p = q
~~~

**范围**　正性证明无须另作比较。交叉积相同还不够得到这种相等。

### 2785

辅助引理　[`plusComm`](../../PhilosophyLean/FregeRussellBooks.lean#L6557)

上述加法交换两个输入，所得分子、分母仍分别相同。

~~~text
∀(p, q : Pos) . plus(p, q) = plus(q, p)
~~~

**范围**　没有化简分式。这里得到写法本身的等号。

### 2786

辅助引理　[`timesComm`](../../PhilosophyLean/FregeRussellBooks.lean#L6560)

相乘时交换输入也得到同一整数对。

~~~text
∀(p, q : Pos) . times(p, q) = times(q, p)
~~~

**范围**　各坐标只用自然数乘法交换。

### 2787

推论　[`addComparison`](../../PhilosophyLean/FregeRussellBooks.lean#L6563)

给两正比各加同一正比，所得有严格先后当且仅当原来按同方向有严格先后。

~~~text
∀(p, q, r : Pos) . lt(atRatio(plus(p, r)), atRatio(plus(q, r))) ↔ lt(atRatio(p), atRatio(q))
~~~

**范围**　在正写法上比较交叉积，结果按比的关系来判。

### 2788

推论　[`productComparison`](../../PhilosophyLean/FregeRussellBooks.lean#L6573)

两正比同乘一个正比，所得有严格先后当且仅当原来有相应先后。

~~~text
∀(p, q, r : Pos) . lt(atRatio(times(p, r)), atRatio(times(q, r))) ↔ lt(atRatio(p), atRatio(q))
~~~

**范围**　正性用于反向消去。乘零不能留住这项结论。

### 2789

推论　[`independent`](../../PhilosophyLean/FregeRussellBooks.lean#L6587)

若写法上的运算交换，且固定右项后保持并反映严格次序，换掉任一或两个输入的等值写法都不改变所得比。

~~~text
∀(op : Pos → Pos → Pos) . Compatible(op) ⟶ (∀(p, q, t, u : Pos) . atRatio(p) = atRatio(q) ⟶ atRatio(t) = atRatio(u) ⟶ atRatio(op(p, t)) = atRatio(op(q, u)))
~~~

**范围**　运算结果的整数对可以变。先把严格可比用于一处，交换后再做另一处。

## 段的加乘与向下封闭性

[第七章第 73–74 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=85>)

> in all possible ways

要证明从两段各取一点收集所得已经向下封闭，给定某一结果 z 下面的一点，得把这较小的点也拆成用段中项运算的结果。

### 2790

辅助引理　[`cancelOver`](../../PhilosophyLean/FregeRussellBooks.lean#L6644)

正比 x 除以 y 再乘 y，所得与 x 是同一点。

~~~text
∀(x, y : Pos) . atRatio(times(over(x, y), y)) = atRatio(x)
~~~

**范围**　比较的是比，未把约分写进整数对运算。

### 2791

辅助引理　[`distribute`](../../PhilosophyLean/FregeRussellBooks.lean#L6649)

正比 kx 与 ky 的和及 k 乘 x 与 y 的和给同一点。

~~~text
∀(k, x, y : Pos) . atRatio(plus(times(k, x), times(k, y))) = atRatio(times(k, plus(x, y)))
~~~

**范围**　对通分引入的不同分母用交叉相乘核对。

### 2792

推论　[`scaleLess`](../../PhilosophyLean/FregeRussellBooks.lean#L6655)

正比 x 小于 y 时，令任一正比乘上 x 除以 y，结果严格变小。

~~~text
∀(x, y : Pos) . lt(atRatio(x), atRatio(y)) ⟶ (∀(p : Pos) . lt(atRatio(times(over(x, y), p)), atRatio(p)))
~~~

**范围**　用来缩小两个加数，并将其和缩到指定的值。

### 2793

推论　[`splitsProduct`](../../PhilosophyLean/FregeRussellBooks.lean#L6675)

若正比 z 小于 pq，便能写成一积，第一因子严格小于 p，第二因子小于 q 或仍取 q。

~~~text
Splits(times)
~~~

**范围**　证明保留 q，另一因子改取 z 除以 q。不会遇到除以零。

### 2794

推论　[`valuesClosed`](../../PhilosophyLean/FregeRussellBooks.lean#L6684)

运算满足上述交换和比较条件，又能把较小结果拆成第一项较小、第二项不增的结果，则在任意两个开下段间收集所有运算结果仍得开下段。

~~~text
∀(op : Pos → Pos → Pos) . Compatible(op) ⟶ Splits(op) ⟶ (∀(X, Y : Cut(lt)) . Segment(lt, values(op, X, Y)))
~~~

**范围**　拆分给向下闭。要找更大结果，只须在第一段内向上走一步。空段也满足这种段条件。

## 两个纯虚数的乘积

[第七章第 74–76 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=87>)

> an ordered couple of real numbers

把两个因子的实部都取为零，按第 75 页有序对的乘法，虚部交叉相乘的两项都为零，乘积只剩实部。

### 2796

推论　[`imaginaryProduct`](../../PhilosophyLean/FregeRussellBooks.lean#L6798)

在所列标量规则下，(0,y) 乘 (0,t) 所得为 (0 减 yt,0)。

~~~text
∀(A : 𝒰[u]) (D : ScalarRules(A)) (y, t : A) . pairProduct(D, imagCopy(D, y), imagCopy(D, t)) = realCopy(D, sub(D, zero(D), mul(D, y, t)))
~~~

**范围**　只须左零乘和两个零相加的规则。把 0 减 yt 写成负数还要按所取标量来解释。

## 在不同类型的域间作对应

[第八章第 78–80 页，回读第二章](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=91>)

> one extra term

数的外延相等只在固定类型内表示。若两个类分属不同类型，先用一个函数表示两者的一一对应。再限制在同一类型内，就能把这一条件换成数的外延相等。

### 2799

推论　[`reverse`](../../PhilosophyLean/FregeRussellBooks.lean#L7953)

A 与 B 能用双射配尽，便有从 B 到 A 的双射。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) . Same(A, B) ⟶ Same(B, A)
~~~

**范围**　从每个目标项的唯一原像取值，代码用经典选取。用逆关系表达时不必先抽出函数。

### 2800

推论　[`compose`](../../PhilosophyLean/FregeRussellBooks.lean#L7960)

A 与 B、B 与 C 分别有双射，A 与 C 就有双射。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : 𝒰[w]) . Same(A, B) ⟶ Same(B, C) ⟶ Same(A, C)
~~~

**范围**　中间用同一整个 B。给定末项可逆找两次以证配尽。

### 2801

推论　[`sameNumber`](../../PhilosophyLean/FregeRussellBooks.lean#L7969)

F、G 同在 A 中，它们的成员类型之间有双射，恰当它们的数外延相等。

~~~text
∀(A : 𝒰[u]) (F, G : A → Prop) . Same(Subtype(F), Subtype(G)) ↔ numberExtension(F) = numberExtension(G)
~~~

**范围**　把函数变成关系取其图。反向要为每个成员取得配对中唯一的另一项。

### 2802

推论　[`wholeSequence`](../../PhilosophyLean/FregeRussellBooks.lean#L8051)

满足五项条件的系统里，全体数能与自己的真部配尽，全体数的数不是归纳数。

~~~text
∀(A : 𝒰[u]) (H : Arithmetic(A)) . Reflects(numbers(H)) ∧ ¬InductiveNumber(numberExtension(numbers(H)))
~~~

**范围**　用后继把它们配给除首项以外的数。这次作为个体被数的是一整列的各项。

### 2803

推论　[`countedPart`](../../PhilosophyLean/FregeRussellBooks.lean#L8098)

任何单射都给出原域与全部实际像点之间的一一配对。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (f : A → B) . Inj(f) ⟶ Same(A, {y : B | ∃(x : A) . f(x) = y})
~~~

**范围**　像不一定是真部分。将自然数配给偶数，还须指出没配到的数。

## 从紧邻关系恢复进列

[第八章第 82–83 页及第 82 页脚注](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=94>)

> the domain is identical with the posterity

正域恰好是首项的后裔，首项是唯一不在逆域中的正域成员。由此推出每个出现在右端的项仍有后继。反过来，由五条原始命题给出的算术系统也生成这样的关系。

### 2804

推论　[`fieldOfProgress`](../../PhilosophyLean/FregeRussellBooks.lean#L8122)

在一条进列里，正域与逆域的并恰是正域。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (a : A) . Progress(R, a) ⟶ inField(R) = dom(R)
~~~

**范围**　右侧出现的项还可再走，故没有只在右侧出现的项。首项仍只在左边。

### 2805

辅助引理　[`stepSpec`](../../PhilosophyLean/FregeRussellBooks.lean#L8131)

若 x 在 R 的正域里，x 确同所取的下一项有 R 关系。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) (x : A) . dom(R, x) ⟶ R(x, takeStep(R, x))
~~~

**范围**　任意关系只取一项，调用经典选择。域外默认返回自身，并不能保证有自环。

### 2806

推论　[`progressionOf`](../../PhilosophyLean/FregeRussellBooks.lean#L8165)

从五项条件的数系统取「x 是数且 y 是 x 后继」为关系，以原首项起就得到进列。

~~~text
∀(A : 𝒰[u]) (H : Arithmetic(A)) . Progress(generatedBy(H), first(H))
~~~

**范围**　单向唯一来自后继是函数，另一向来自消去性。用归纳保证没有额外分支。

## 抽掉一些数再读位号

[第八章第 84 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=96>)

> if it has no last term

将自然数的一部按原大小保留，首项和紧邻都在留下的数中重新取得。下面转用这种次序来排正比。

### 2807

推论　[`thinOrder`](../../PhilosophyLean/FregeRussellBooks.lean#L8218)

若给任何 k 都有不小于 k 的保留项，原有自然数顺序同保留项的限制序同序。

~~~text
∀(D : ℕ → Prop) . Unbounded(D) ⟶ Nonempty(Correlator(usual, onClass(usual, D)))
~~~

**范围**　条件也排除了空类。不是说原先的每一对紧邻都留下来。

## 分子分母之和相同时

[第八章第 84 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=96>)

> put first the one with the smaller numerator

先按和，再按分子。项目用 (m+n)² 加 m 给写法 (m,n) 编码。多种写法若给出同一个比，只留下头一次。

### 2808

辅助引理　[`earlierSum`](../../PhilosophyLean/FregeRussellBooks.lean#L8271)

第一个数对的和严格小于第二个的和，前一个的码必小。

~~~text
∀(m, n, p, q : ℕ) . m + n < p + q ⟶ pairCode(m, n) < pairCode(p, q)
~~~

**范围**　码的间隙留得够宽。此处允许数对含零。

### 2809

辅助引理　[`pairCodeInj`](../../PhilosophyLean/FregeRussellBooks.lean#L8286)

码相同便有两个坐标分别相同。

~~~text
∀(m, n, p, q : ℕ) . pairCode(m, n) = pairCode(p, q) ⟶ m = p ∧ n = q
~~~

**范围**　这是写法的单射。写法不同却给相同的比，仍有可能。

### 2810

推论　[`firstOccurrence`](../../PhilosophyLean/FregeRussellBooks.lean#L8293)

每个正比都有一份写法的码不大于它的任何写法的码。

~~~text
∀(x : Point) . ∃(k : ℕ) . occurs(x, k) ∧ (∀(l : ℕ) . occurs(x, l) ⟶ k ≤ l)
~~~

**范围**　先拿到一份正写法，再对可取的自然数码求最小。

### 2811

推论　[`rankInj`](../../PhilosophyLean/FregeRussellBooks.lean#L8300)

两个正比最早出现的码相同，就必是同一点。

~~~text
Inj(rank)
~~~

**范围**　用码相等恢复分子与分母。此处按等值认比。

### 2812

推论　[`ranksUnbounded`](../../PhilosophyLean/FregeRussellBooks.lean#L8311)

对任一 k 都有一个正比，其最早出现的码不小于 k。

~~~text
Unbounded(λ(k : ℕ) . ∃(x : Point) . rank(x) = k)
~~~

**范围**　取 k 加一比一。即使另写一遍，分子也不会比 k 加一小。

### 2813

推论　[`ratiosCounted`](../../PhilosophyLean/FregeRussellBooks.lean#L8334)

自然数与正的有限比有双射。

~~~text
Same(ℕ, Point)
~~~

**范围**　按每个正比首次出现的编码排列。这里只比较基数，没有要求编号递增时比值也递增。

## 在嵌套区间里写入一个自然数子类

[第八章第 86 页，连读第七章第 72 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=98>)

> the number of terms in a series

以下补出连续序列项数的一向比较。起于固定开区间，逐次选内点。P(n) 为假就留左段，若真就在右段再选一个内点，只留更右的部分。比某一步的左端更早的各点合成所记下的类。

### 2814

辅助引理　[`splitInside`](../../PhilosophyLean/FregeRussellBooks.lean#L8378)

设 R 稠密，区间 I 的两端为 a、b。选出的分点 c 满足 R(a,c) 和 R(c,b)。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . ∀(d : Prf(Dense(R))) . ∀(I : Interval(R)) . R(π₁(val(I)), pivot(d, I)) ∧ R(pivot(d, I), π₂(val(I)))
~~~

**范围**　这里用稠密性给出的存在见证作选择。要由这两项关系推出 c 有别于两端，还可要求 R 反自反。

### 2815

推论　[`outside`](../../PhilosophyLean/FregeRussellBooks.lean#L8395)

在稠密严格全序中，从同一初始区间依同一自然数子集逐步缩小区间。若 n≤k，则晚于第 k 步左端的项都晚于第 n 步左端，早于第 k 步右端的项都早于第 n 步右端。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . ∀(d : Prf(Dense(R))) . Serial(R) ⟶ (∀(I : Interval(R)) (P : ℕ → Prop) (n, k : ℕ) . n ≤ k ⟶ (∀(x : A) . R(π₁(val(box(d, I, P, k))), x) ⟶ R(π₁(val(box(d, I, P, n))), x)) ∧ (∀(x : A) . R(x, π₂(val(box(d, I, P, k)))) ⟶ R(x, π₂(val(box(d, I, P, n))))))
~~~

**范围**　条件分两半各自传回，未说两个端点都必须移动。

### 2816

推论　[`roof`](../../PhilosophyLean/FregeRussellBooks.lean#L8416)

在稠密严格全序中，从同一初始区间依同一自然数子集逐步缩小区间。任取步数 n 和 k，第 n 步的左端都严格早于第 k 步的右端。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . ∀(d : Prf(Dense(R))) . Serial(R) ⟶ (∀(I : Interval(R)) (P : ℕ → Prop) (n, k : ℕ) . R(π₁(val(box(d, I, P, n))), π₂(val(box(d, I, P, k)))))
~~~

**范围**　哪一步编号较大都成立。不能从此就断定有一项在所有开区间内。

### 2817

推论　[`readBit`](../../PhilosophyLean/FregeRussellBooks.lean#L8421)

在稠密严格全序中，任取起始区间和自然数子集 P，按 P 逐步缩小区间，第 n 步所选第一个内点被记入下段，恰好当 n 属于 P。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . ∀(d : Prf(Dense(R))) . Serial(R) ⟶ (∀(I : Interval(R)) (P : ℕ → Prop) (n : ℕ) . coded(d, I, P, pivot(d, box(d, I, P, n))) ↔ P(n))
~~~

**范围**　若真，下一左端严格晚于它。只把它自己作左端并不足以让它进入段。

### 2818

推论　[`codeSegment`](../../PhilosophyLean/FregeRussellBooks.lean#L8436)

在稠密严格全序上，任取起始区间和自然数子集，按逐步缩小区间的办法编码所得的类向下闭，且每个成员之后都有同类成员。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . ∀(d : Prf(Dense(R))) . Serial(R) ⟶ (∀(I : Interval(R)) (P : ℕ → Prop) . Segment(R, coded(d, I, P)))
~~~

**范围**　传递性保证向下闭，稠密性保证可再挤入一点。

### 2819

推论　[`codedBetween`](../../PhilosophyLean/FregeRussellBooks.lean#L8459)

在稠密严格全序中，给定起始区间和自然数子集，按逐步缩小区间的办法编码所得的段包含初始左端的全部严格前项，又包含在初始右端的全部严格前项中。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . ∀(d : Prf(Dense(R))) . Serial(R) ⟶ (∀(I : Interval(R)) (P : ℕ → Prop) . Included(λ(x : A) . R(x, π₁(val(I))), coded(d, I, P)) ∧ Included(coded(d, I, P), λ(x : A) . R(x, π₂(val(I)))))
~~~

**范围**　这两个都是一般包含。要求严格夹在两个段之间时还要另选内部起点。

## 用正比的编号记录段

[第八章第 85–86 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=98>)

> the number of terms in a series

正比可以逐项列出。把属于给定段的那些比的号码收在一起，便能凭这组自然数重认这个段。合用康托尔的对角证明，得到正比同段全体不能一一配尽。末条另核第 86 页与有限项作基数加法的式子。

### 2820

推论　[`cutsIntoBits`](../../PhilosophyLean/FregeRussellBooks.lean#L8466)

从正比上全部开下段到自然数子类有单射。

~~~text
∃(f : Cut(lt) → ℕ → Prop) . Inj(f)
~~~

**范围**　给正比编号，取相应下段中各项的号码组成自然数子类。不是每个自然数子类都按此法得到。

### 2821

推论　[`differentCardinals`](../../PhilosophyLean/FregeRussellBooks.lean#L8504)

正比同它们的全体开下段之间没有双射。

~~~text
¬Same(Point, Cut(lt))
~~~

**范围**　把正比换成自然数，再把这些段换成自然数的子类，就会同对角结论抵触。

### 2822

推论　[`plusFinite`](../../PhilosophyLean/FregeRussellBooks.lean#L8516)

自然数和另外 n 个带标记的点合起来，仍能与自然数配尽。

~~~text
∀(n : ℕ) . Same(ℕ ⊎ Fin(n), ℕ)
~~~

**范围**　把 n 个新点排在前头，旧号一律加 n。此处只比较基数。

## 真部分所遗漏的起点

[第八章第 88 页，第十二章第 127 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=100>)

> whether all infinite classes and cardinals are reflexive

若已给原类与一个真部分的配对，遗漏的一项可以作首项。反向若已取得一列，又可以把这一列以外各项留在原地。

### 2823

推论　[`orbit`](../../PhilosophyLean/FregeRussellBooks.lean#L8634)

若自映射不合并异项且漏掉 z，从 z 起反复应用此映射，得到的列从不重复。

~~~text
∀(A : 𝒰[u]) (f : A → A) . Inj(f) ⟶ (∀(z : A) . (∀(x : A) . f(x) ≠ z) ⟶ Inj(walk(z, f)))
~~~

**范围**　一次重现就可逐步倒消，最后会使 z 成为像。

### 2824

推论　[`shiftRange`](../../PhilosophyLean/FregeRussellBooks.lean#L8660)

若有从自然数到 F 成员的单射，F 可与自身某一真部配尽。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) (x : ℕ → Subtype(F)) . Inj(x) ⟶ Reflects(F)
~~~

**范围**　只要求在 F 中找到一列，不要求 F 可列。反方向的存在命题另由 containsAleph 给出。

### 2825

推论　[`nonemptyOther`](../../PhilosophyLean/FregeRussellBooks.lean#L8700)

数不属归纳数的每一类至少有一项。

~~~text
∀(A : 𝒰[u]) (T : Noninductive(A)) . ∃(a : A) . val(T, a)
~~~

**范围**　空类的数已有零作证。逐个存在还未交来选项函数。

## 换一套名字比较大小

[第九章第 90 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=102>)

> contains a part having the second number

用能否配进对方的一部分来比较次序。这里说配进，要求单射且保持也反映关系。

### 2826

辅助引理　[`composeEmb`](../../PhilosophyLean/FregeRussellBooks.lean#L8775)

R 能嵌入 S，S 能嵌入 T，则 R 能嵌入 T。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (C : 𝒰[w]) (R : A → A → Prop) (S : B → B → Prop) (T : C → C → Prop) . Embeds(R, S) ⟶ Embeds(S, T) ⟶ Embeds(R, T)
~~~

**范围**　中间用同一个 S。没有从两边能相互嵌入推出相似。

### 2827

辅助引理　[`correlates`](../../PhilosophyLean/FregeRussellBooks.lean#L8780)

已有全域同构便有嵌入。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (R : A → A → Prop) (S : B → B → Prop) (m : Correlator(R, S)) . Embeds(R, S)
~~~

**范围**　配入整个目标也算配进一部分，比较严格大小要另排除反向。

## 逐次移动偶数时两项间的相对位置

[第九章第 89–91 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=103>)

> first all the odd numbers

用编号 x 表示原数 x 加一，先把前 n 个偶数移到末尾，后来再说把全部偶数放在奇数之后。比一比每个固定的两项在中途和最终的相对位置。

### 2828

推论　[`stabilizes`](../../PhilosophyLean/FregeRussellBooks.lean#L8838)

若下标 x、y 都小于 2n，第 n 次移排中它们的次序已与先排偶下标、后排奇下标、各组内从小到大的次序一致。

~~~text
∀(x, y, n : ℕ) . x < 2 · n ⟶ y < 2 · n ⟶ (moved(n, x, y) ↔ oddBlock(x, y))
~~~

**范围**　下标 x 表示书中的 x＋1，故原数先奇后偶。每一对都有这样的阶段，所需的 n 随所取下标而变。

**相关校读证明**　[Frege.agreementAfter](../companion/Frege.md#s19) · [Frege.noFinalStage](../companion/Frege.md#s20)

## 非空子类的首项与最早的反例

[第九章第 92–93 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=105>)

> every sub-class

按良序取出一个最早的反例，或在一批块中取出有项的第一块。都得先有非空的见证。

### 2829

推论　[`natWell`](../../PhilosophyLean/FregeRussellBooks.lean#L8843)

通常大小给自然数一个良序。

~~~text
WellOrdered(usual)
~~~

**范围**　用最小见证证明，首项取零。

### 2830

推论　[`finWell`](../../PhilosophyLean/FregeRussellBooks.lean#L8849)

前 n 个位号照自然数大小也良序。

~~~text
∀(n : ℕ) . WellOrdered(finOrder(n))
~~~

**范围**　允许 n 为零，这时没有非空子类要求给出首项。

### 2831

推论　[`sumWell`](../../PhilosophyLean/FregeRussellBooks.lean#L8861)

把一个良序接到另一个良序后，保留块内顺序，所得仍是良序。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (R : A → A → Prop) (S : B → B → Prop) . WellOrdered(R) ⟶ WellOrdered(S) ⟶ WellOrdered(join(⊤, R, S))
~~~

**范围**　子类若碰到第一块便在第一块取最早项，否则在第二块取。两块使用不同标签。

### 2837

推论　[`transferWell`](../../PhilosophyLean/FregeRussellBooks.lean#L9054)

若 R 到 S 有全域同构且 R 是良序，S 也是良序。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (R : A → A → Prop) (S : B → B → Prop) (m : Correlator(R, S)) . WellOrdered(R) ⟶ WellOrdered(S)
~~~

**范围**　拉回任意非空子类求首项。满射使拉回的类不空。

### 2838

推论　[`noDenseWell`](../../PhilosophyLean/FregeRussellBooks.lean#L9136)

良序中只要能举出一对严格有先后的项，就不稠密。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . WellOrdered(R) ⟶ (∀(x, y : A) . R(x, y) ⟶ ¬Dense(R))
~~~

**范围**　先项以后的类非空，取其第一项。零项或单项时稠密可空真。

## 每块又是一列

[第九章第 91–92 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=103>)

> a progression of progressions

块编号按第一种先后来排。同块才按块内先后排，甚至可让不同块的内部排法各自不同。

### 2832

推论　[`layersSerial`](../../PhilosophyLean/FregeRussellBooks.lean#L8949)

块间和每一块内都成严格全序，逐块排下去所得也成严格全序。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (R : A → A → Prop) . Serial(R) ⟶ (∀(U : A → B → B → Prop) . (∀(i : A) . Serial(U(i))) ⟶ Serial(layers(R, U)))
~~~

**范围**　下标和每块载集是给定的两个类型。不同块可用不同关系。

### 2833

推论　[`layersWell`](../../PhilosophyLean/FregeRussellBooks.lean#L8970)

块间与每块内均良序，逐块排下去便良序。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (R : A → A → Prop) . WellOrdered(R) ⟶ (∀(U : A → B → B → Prop) . (∀(i : A) . WellOrdered(U(i))) ⟶ WellOrdered(layers(R, U)))
~~~

**范围**　先在有选中项的块中取第一块，再在其中取第一选中项。

### 2834

推论　[`twoBlocks`](../../PhilosophyLean/FregeRussellBooks.lean#L8994)

两条进列前后相接，同先比二元块号、再比较自然数位号的顺序相似。

~~~text
Nonempty(Correlator(twiceOmega, lex(finOrder(2), usual)))
~~~

**范围**　第一个坐标只有零、一。若调换优先次序会变成一列对子。

### 2835

辅助引理　[`oddFactor`](../../PhilosophyLean/FregeRussellBooks.lean#L9020)

任一正整数可写成二的 i 次方乘第 j 个正奇数 2j 加一。

~~~text
∀(n : ℕ) . 0 < n ⟶ (∃(i, j : ℕ) . n = 2 ^ i · (2 · j + 1))
~~~

**范围**　i、j 从零起。反复除以二直到余奇数。零排除在外。

### 2836

辅助引理　[`differentLayers`](../../PhilosophyLean/FregeRussellBooks.lean#L9028)

若 i 小于 j，第 i 层任一标号与第 j 层任一标号都不同。

~~~text
∀(i, j, x, y : ℕ) . i < j ⟶ 2 ^ i · (2 · x + 1) ≠ 2 ^ j · (2 · y + 1)
~~~

**范围**　消去共同的二次幂以后，一边奇一边偶。同层另按奇数标号区别。

## 只论基数时所需的配对

[第九章第 94–95 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=106>)

> the usual formal laws

比较各种运算结果时，有时可以写下来回两张表，有时已有连先后都尊重的对应。只要项数时，两种办法各够用。

### 2839

辅助引理　[`inversePair`](../../PhilosophyLean/FregeRussellBooks.lean#L9168)

给定从 A 到 B、从 B 到 A 的两个函数，先后合成各为恒等，便有双射。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (f : A → B) (g : B → A) . (∀(x : A) . g(f(x)) = x) ⟶ (∀(y : B) . f(g(y)) = y) ⟶ Same(A, B)
~~~

**范围**　这次已给的两个配法互逆。仅有两个单射时不能径把其中一个当作另一个的逆。

### 2840

辅助引理　[`forgetOrder`](../../PhilosophyLean/FregeRussellBooks.lean#L9229)

有全域同构的两种关系，其底域可用双射配尽。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (R : A → A → Prop) (S : B → B → Prop) (c : Correlator(R, S)) . Same(A, B)
~~~

**范围**　扔掉保序条件，只取映射、单射和满射。

## 不用稠密而补齐段条件

[第十章第 98–99 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=110>)

> segment of

每一被选项都还能在这些项中向后走，那么所有在某一被选项之前的项组成的类既含原类，又没有末项。

### 2841

推论　[`withoutMaximum`](../../PhilosophyLean/FregeRussellBooks.lean#L9365)

每项皆在场的严格全序中，若 F 没有最大项，则 F 包含在它规定的段里，该段向下闭且没有最大项。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) (R : A → A → Prop) . Serial(R) ⟶ (∀(x : A) . inField(R, x)) ⟶ ¬(∃(x : A) . lastOf(R, F, x)) ⟶ Included(F, below(R, F)) ∧ Segment(R, below(R, F))
~~~

**范围**　这是另一种避免自然数单项类反例的前提。无需全域稠密。

## 越过给定真分数的指标

[第十章第 99 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=111>)

> all proper fractions

对 1 减二的幂的倒数所给的序列，可以直接用某个写法中的分母决定看表中哪一处。

### 2842

辅助引理　[`powersGrow`](../../PhilosophyLean/FregeRussellBooks.lean#L9377)

每一自然数 k 都严格小于二的 k 次方。

~~~text
∀(k : ℕ) . k < 2 ^ k
~~~

**范围**　用作越过分母的粗估计。不是说表中所取的那一项最早越过给定的比。

## 字典序中各行的边界与中介项

[第十章第 101–104 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=116>)

> median class

形式化用字典序检验第十章的条件。先证明整个序列的边界存在性和稠密性，再用每行内部对中介项的要求限制中介类的大小。

### 2843

推论　[`lexComplete`](../../PhilosophyLean/FregeRussellBooks.lean#L9510)

第一坐标严格全序，两个坐标各能为每一子类给出边界，那么先看第一坐标再看第二的积也能。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (R : A → A → Prop) (S : B → B → Prop) . Serial(R) ⟶ Complete(R) ⟶ Complete(S) ⟶ Complete(lex(R, S))
~~~

**范围**　先取投影的界，再在这个界所指的一块内取界。该块中选中的类可以空，故这里须能给空类取界。

### 2844

推论　[`lexDense`](../../PhilosophyLean/FregeRussellBooks.lean#L9535)

两坐标的关系各都稠密，先比较第一坐标、相同时比较第二的关系也稠密。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (R : A → A → Prop) (S : B → B → Prop) . Dense(R) ⟶ Dense(S) ⟶ Dense(lex(R, S))
~~~

**范围**　在决出先后的那个坐标再插入一点即可，本条甚至不要求成序。

### 2845

推论　[`medianDense`](../../PhilosophyLean/FregeRussellBooks.lean#L9544)

若有一个类能在每对有先后的项中间提供一点，便稠密。

~~~text
∀(A : 𝒰[u]) (F : A → Prop) (R : A → A → Prop) . Median(R, F) ⟶ Dense(R)
~~~

**范围**　省去所插入者必须属于指定类的要求。该类未必可列。

### 2846

概念与条件　[`countableDense`](../../PhilosophyLean/FregeRussellBooks.lean#L9549)

任一子类有边界且有可列无穷中介类的关系，必对任一子类有边界且稠密。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . Cantorian(R) ⟶ Complete(R) ∧ Dense(R)
~~~

**范围**　前一条件直接保留。严格连续的字典序反例针对逆向。

## 以全部有理下段为域

[第十章第 104 页，第七章第 72–73 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=116>)

> all similar

第七章的下段构造在这里用来检验第十章的边界与中介类条件。以下明确列出把空段和全段计入后得到的性质。

### 2847

推论　[`realSerial`](../../PhilosophyLean/FregeRussellBooks.lean#L9555)

正比开下段的全体按真包含成严格全序。

~~~text
Serial(before)
~~~

**范围**　这是 partSerial 的一个应用。这里空段和全段仍在。

### 2848

推论　[`realComplete`](../../PhilosophyLean/FregeRussellBooks.lean#L9556)

这些下段所成的每一个子类都在此列中有一个界点。

~~~text
Complete(before)
~~~

**范围**　取并集得到所需的界点。空类和全域也在量化范围内，这里保留了空段和全段。

### 2849

推论　[`medianReverse`](../../PhilosophyLean/FregeRussellBooks.lean#L9618)

若有可列无穷中介类，倒排关系仍有这样的类。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . CountedMedian(R) ⟶ CountedMedian(rev(R))
~~~

**范围**　成员完全不变，两个端项对换。

### 2850

推论　[`fullMedian`](../../PhilosophyLean/FregeRussellBooks.lean#L9625)

严格全序里若有可列无穷的中介类，每一项都在关系场里。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . Serial(R) ⟶ CountedMedian(R) ⟶ (∀(x : A) . inField(R, x))
~~~

**范围**　给任一项，由所列头两个不同的中介项可找出与它不同的一项。用到的是至少两项与可比性。

### 2851

辅助引理　[`ascendsAll`](../../PhilosophyLean/FregeRussellBooks.lean#L9633)

严格全序中一列若每一项都早于紧接的一项，较小位号处就早于任意较大位号处。

~~~text
∀(A : 𝒰[u]) (R : A → A → Prop) . Serial(R) ⟶ (∀(f : ℕ → A) . Ascends(R, f) ⟶ (∀(i, j : ℕ) . i < j ⟶ R(f(i), f(j))))
~~~

**范围**　按后一个位号归纳。没有把带有间隔的各项说成在全序中紧邻。

## 从 y 起算的左尾段

[第十一章第 110–113 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=125>)

> from y (included) to x (excluded)

在 a 之前取一个起点 y。y ≤ x \< a 包括 y 自己。若存在这样的 y，使指定条件从 y 起到 a 以前处处成立，以下简写为「终于成立」。

### 2852

辅助引理　[`weakOr`](../../PhilosophyLean/FregeRussellBooks.lean#L11143)

严格全序中，x 不晚于 y 或 y 严格早于 x。

~~~text
∀(A : 𝒰[u]) (Q : A → A → Prop) . Serial(Q) ⟶ (∀(x, y : A) . Weak(Q, x, y) ∨ Q(y, x))
~~~

**范围**　第一种包含等号。按是否相同先分情形。

### 2853

辅助引理　[`weakNot`](../../PhilosophyLean/FregeRussellBooks.lean#L11148)

严格全序中，x 不晚于 y 排除 y 严格早于 x。

~~~text
∀(A : 𝒰[u]) (Q : A → A → Prop) (y, x : A) . Serial(Q) ⟶ Weak(Q, x, y) ⟶ ¬Q(y, x)
~~~

**范围**　相等的一支用反自反性。

### 2854

辅助引理　[`beforeWeak`](../../PhilosophyLean/FregeRussellBooks.lean#L11153)

严格全序中 t 早于 x、x 不晚于 y，则 t 早于 y。

~~~text
∀(A : 𝒰[u]) (Q : A → A → Prop) (y, x : A) . Serial(Q) ⟶ (∀(t : A) . Q(t, x) ⟶ Weak(Q, x, y) ⟶ Q(t, y))
~~~

**范围**　后一次比较可以是相等。

### 2855

辅助引理　[`weakBefore`](../../PhilosophyLean/FregeRussellBooks.lean#L11158)

严格全序中 t 不晚于 x、x 早于 y，则 t 早于 y。

~~~text
∀(A : 𝒰[u]) (Q : A → A → Prop) (y, x : A) . Serial(Q) ⟶ (∀(t : A) . Weak(Q, t, x) ⟶ Q(x, y) ⟶ Q(t, y))
~~~

**范围**　这次是前一个比较容许相等。

### 2856

概念与条件　[`tailStart`](../../PhilosophyLean/FregeRussellBooks.lean#L11163)

只要 y 早于 a，它就在从它自身起到 a 以前的尾段里。

~~~text
∀(A : 𝒰[u]) (Q : A → A → Prop) (a, y : A) . Q(y, a) ⟶ Tail(Q, a, y, y)
~~~

**范围**　因而给了起点就不能拿空尾段作见证。无需全序。

### 2857

推论　[`combine`](../../PhilosophyLean/FregeRussellBooks.lean#L11165)

变元成严格全序，H 终于成立，K 也终于成立，便有一个起点使此后到 a 以前二者一直都真。

~~~text
∀(A : 𝒰[u]) (Q : A → A → Prop) (a : A) . Serial(Q) ⟶ (∀(H, K : A → Prop) . Finally(Q, a, H) ⟶ Finally(Q, a, K) ⟶ Finally(Q, a, λ(x : A) . H(x) ∧ K(x)))
~~~

**范围**　取较晚的起点。如果两条件的起点相同就原样用它。未把合并扩到无穷多个条件。

## 从两侧逼近函数值

[第十一章第 113–115 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=127>)

> any interval

函数值两侧任给一界，就可以对输入的左尾段和右尾段分别提要求。合起来有四条。把它们与用两个开区间说的连续相互换写。

### 2858

推论　[`intervalTest`](../../PhilosophyLean/FregeRussellBooks.lean#L11220)

设变元成严格全序，在 a 两侧凡有项就能再向 a 插一项，且值域中有项在 f(a) 之前，也有项在它之后。按开区间定义，f 在 a 连续，当且仅当 f(a) 同时满足左右极限条件。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (f : A → B) . Serial(Q) ⟶ Approached(Q, a) ⟶ Approached(rev(Q), a) ⟶ Interior(P, f(a)) ⟶ (ContinuousAt(Q, P, f, a) ↔ Both(Q, P, f, a, f(a)))
~~~

**范围**　这里未要求 f(a) 有紧邻项。逼近条件本身不保证 a 是内点，条件缺一侧时还须逐式读。

## 极限和最终截段的位置

[第十一章第 110–112 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=123>)

> ultimate section

从 y 起到 a 以前能找到一个函数值至少为 z，而且任给这样的 y 都能找到，就把 z 放进最终下截段。反转值序得到最终上截段。把左极限说成终于严格越过每个较低的阈值，同时终于严格低于每个较高的阈值。

### 2859

推论　[`sectionDown`](../../PhilosophyLean/FregeRussellBooks.lean#L11277)

值列严格全序。若 b 在最终下截段内，凡比它早的 z 都在。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (b, z : B) (f : A → B) . Serial(P) ⟶ Ultimate(Q, P, f, a, b) ⟶ P(z, b) ⟶ Ultimate(Q, P, f, a, z)
~~~

**范围**　每一段找到的原见证仍够用。这只能保证向下闭，并没有排除最后一项。

### 2860

推论　[`sideBoundary`](../../PhilosophyLean/FregeRussellBooks.lean#L11283)

两列严格全序且值列稠密，有左极限 b 就有 b 为最终下截段的界点。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (b : B) (f : A → B) . Serial(Q) ⟶ Serial(P) ⟶ Dense(P) ⟶ Side(Q, P, f, a, b) ⟶ Boundary(P, Ultimate(Q, P, f, a), b)
~~~

**范围**　在任一更早值与 b 中间取一点。附证 localEdge 改用局部的论证，省去稠密前提。

### 2861

辅助引理　[`reverseDense`](../../PhilosophyLean/FregeRussellBooks.lean#L11296)

任一稠密关系反过来仍稠密。

~~~text
∀(B : 𝒰[v]) (P : B → B → Prop) . Dense(P) ⟶ Dense(rev(P))
~~~

**范围**　沿用原来的中间项，只换两端的次序。

### 2862

推论　[`beyondBoundary`](../../PhilosophyLean/FregeRussellBooks.lean#L11301)

若值域有严格全序，b 是 f 在 a 处最终下截段的界点，且 b 严格早于 c，那么存在早于 a 的 y，使从 y 起（含 y）到 a 之前的整个尾段上，函数值都严格早于 c。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (b, c : B) (f : A → B) . Serial(P) ⟶ Boundary(P, Ultimate(Q, P, f, a), b) ⟶ P(b, c) ⟶ Finally(Q, a, λ(x : A) . P(f(x), c))
~~~

**范围**　先排除 c 在下截段中，再将否定改写成尾段断言。

### 2863

推论　[`sideUnique`](../../PhilosophyLean/FregeRussellBooks.lean#L11313)

变元和值都严格全序且值列稠密，同一趋近方向的两个极限必相等。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (b, c : B) (f : A → B) . Serial(Q) ⟶ Serial(P) ⟶ Dense(P) ⟶ Side(Q, P, f, a, b) ⟶ Side(Q, P, f, a, c) ⟶ b = c
~~~

**范围**　用同一下截段的界点唯一性。补证 only 也给不要求稠密的办法。

## 最终截段的交与最终振荡

[第十一章第 112–113 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=124>)

> no terms, or one term, or many terms

两个最终截段的交叫最终振荡。一个点在里面，只要求每段都能分别找到不小于它和不大于它的值。两次找到的不必在同一处。

### 2864

推论　[`swingAtLimit`](../../PhilosophyLean/FregeRussellBooks.lean#L11331)

值列严格全序且 b 已是左极限，若 z 在最终振荡中就有 z 等于 b。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (b, z : B) (f : A → B) . Serial(P) ⟶ Side(Q, P, f, a, b) ⟶ Swing(Q, P, f, a, z) ⟶ z = b
~~~

**范围**　这里只断定最终振荡包含在单元类 {b} 中。函数从下方严格趋近 b 时，振荡也可能为空。

### 2865

推论　[`sideFromEdge`](../../PhilosophyLean/FregeRussellBooks.lean#L11353)

值列严格全序，最终振荡至多一项。若 b 是最终下截段的界点，它就是左极限。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (b : B) (f : A → B) . Serial(P) ⟶ AtMostOne(Swing(Q, P, f, a)) ⟶ Boundary(P, Ultimate(Q, P, f, a), b) ⟶ Side(Q, P, f, a, b)
~~~

**范围**　已有界点，故不必由完备性求存在。那至多一项也没有被用作存在见证。

### 2866

推论　[`edgeExists`](../../PhilosophyLean/FregeRussellBooks.lean#L11363)

两列严格全序，值列中每一非空有上界的类有界点，且函数在某一左尾段被上下夹住，则最终下截段有界点。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (f : A → B) . Serial(Q) ⟶ Serial(P) ⟶ BoundedComplete(P) ⟶ BoundedHere(Q, P, f, a) ⟶ (∃(b : B) . Boundary(P, Ultimate(Q, P, f, a), b))
~~~

**范围**　下界使截段非空，上界使截段有界。仅凭这些没有得出极限。

### 2867

推论　[`boundedSide`](../../PhilosophyLean/FregeRussellBooks.lean#L11378)

若变元按严格全序排列，f 在 a 处有左极限 b，陪域内在 b 两侧各有一点，就有一个左尾段，其上全部函数值都落在一对共同界内。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (b : B) (f : A → B) . Serial(Q) ⟶ Interior(P, b) ⟶ Side(Q, P, f, a, b) ⟶ BoundedHere(Q, P, f, a)
~~~

**范围**　合并两侧的起点，不要求较远处也有界。

### 2884

推论　[`edgeOfSwing`](../../PhilosophyLean/FregeRussellBooks.lean#L12158)

值列严格全序。若 b 是最终下截段的界点，最终振荡又非空，b 就是振荡的上边界。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (b : B) (f : A → B) . Serial(P) ⟶ Boundary(P, Ultimate(Q, P, f, a), b) ⟶ (∃(t : B) . Swing(Q, P, f, a, t)) ⟶ Boundary(P, Swing(Q, P, f, a), b)
~~~

**范围**　在交中取一点，用两个截段各往一侧封闭来保住全部严格前项。不能把非空删去。

### 2885

推论　[`reverseComplete`](../../PhilosophyLean/FregeRussellBooks.lean#L12180)

严格全序中非空有上界的类皆有界点，则倒排后也如此。

~~~text
∀(B : 𝒰[v]) (P : B → B → Prop) . Serial(P) ⟶ BoundedComplete(P) ⟶ BoundedComplete(rev(P))
~~~

**范围**　在原先次序里相当于对非空有下界的类给下边界。未要求无界类也有界点。

## 同一尾段中任意两次取值的容差条件

[第十一章第 112–113 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=125>)

> both lie between

以下约定一族容差关系。给定一种容差，每一点附近有一段，其中任意两项都符合这项容差。已隔开的值可由某种容差排除。还要求对某种容差，同一固定值容许的各项有界。

### 2868

推论　[`pairBound`](../../PhilosophyLean/FregeRussellBooks.lean#L11412)

若每档容差在每点周围都有任两值相合的小区间，任给严格分开的两端总有一档能排除分居两端以外（含端点）的值对，且有一档在每点的相合值都有界，又若对每一档都存在一个趋近 a 的左尾段，其内任两函数值都相合，则有一个左尾段，其上函数值有共同上下界。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (I : 𝒰[w]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (f : A → B) (E : I → B → B → Prop) . Tolerances(P, E) ⟶ Cauchy(Q, E, f, a) ⟶ BoundedHere(Q, P, f, a)
~~~

**范围**　用有界的那一档，将起点的函数值作为固定一端。无需变元成全序。

### 2869

推论　[`narrowSwing`](../../PhilosophyLean/FregeRussellBooks.lean#L11419)

若值域按严格全序排列，容差族满足每档在每点附近有小区间、可分开不同两点所隔的两侧且有一档的邻域逐点有界，并且对每档都能在 a 前找到界点，使此后趋近 a 的尾段上任两函数值落在该档容差内，则最终振荡类至多有一项。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (I : 𝒰[w]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (f : A → B) . Serial(P) ⟶ (∀(E : I → B → B → Prop) . Tolerances(P, E) ⟶ Cauchy(Q, E, f, a) ⟶ AtMostOne(Swing(Q, P, f, a)))
~~~

**范围**　若有两个不同的阈值，用能隔开它们两侧的那档容差，尾段里总找得到不合要求的一对。

## 可以反复取到上端的情形

[第十一章第 111–112 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=124>)

> lower and upper boundaries

若函数在各尾段都能取到同一个最大值，最终下截段可以连最后一项也收进去。只取一个常值可以进一步检查上下两段。

### 2870

推论　[`extremumSection`](../../PhilosophyLean/FregeRussellBooks.lean#L11444)

值列严格全序，a 前有项，前面所有值不超过 b 且任一左尾段都再取到 b，则 z 在最终下截段中恰当 z 不超过 b。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (b, z : B) (f : A → B) . Serial(P) ⟶ (∃(y : A) . Q(y, a)) ⟶ (∀(x : A) . Q(x, a) ⟶ Weak(P, f(x), b)) ⟶ Returns(Q, f, a, b) ⟶ (Ultimate(Q, P, f, a, z) ↔ Weak(P, z, b))
~~~

**范围**　要证段外的 z 真被排除，至少得能指定一个起点。这一步用到 a 前有项。

### 2871

推论　[`fixedValue`](../../PhilosophyLean/FregeRussellBooks.lean#L11533)

只要 a 前有项，恒取 b 的函数从左趋向 b。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) . (∃(y : A) . Q(y, a)) ⟶ (∀(b : B) . Side(Q, P, λ(x : A) . b, a, b))
~~~

**范围**　给出一个起点便能处理每条阈值要求。没有在这里证明唯一。

### 2872

推论　[`constantSwing`](../../PhilosophyLean/FregeRussellBooks.lean#L11537)

若值列严格全序且 a 前有项，常值 b 的最终振荡只收 b，也确实收 b。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) . Serial(P) ⟶ (∃(y : A) . Q(y, a)) ⟶ (∀(b, z : B) . Swing(Q, P, λ(x : A) . b, a, z) ↔ z = b)
~~~

**范围**　两侧的弱比较都要成立。

### 2873

推论　[`sameOnSide`](../../PhilosophyLean/FregeRussellBooks.lean#L11544)

f 和 g 在每个早于 a 的输入处取值相同，f 有指定左极限，g 也有同一左极限。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (b : B) (f, g : A → B) . (∀(x : A) . Q(x, a) ⟶ f(x) = g(x)) ⟶ Side(Q, P, f, a, b) ⟶ Side(Q, P, g, a, b)
~~~

**范围**　若 Q(a,a) 不成立，前提未要求 f(a) 与 g(a) 相等。若成立，逐点相等已经包括 a。

## 连续函数在可列稠密表上的取值

[第十一章第 108–109 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=120>)

> infinitely more discontinuous functions

在实数大小的域上，一列数值仍可以用这个域里的一个对象编码。配合稠密表决定连续函数，再数有间断的函数，就能检查两者相差多少。

### 2874

推论　[`packSequence`](../../PhilosophyLean/FregeRussellBooks.lean#L11783)

若 A 和所有自然数子类一样多，便能将每一条 A 值序列编码成一个 A，异列异码。

~~~text
∀(A : 𝒰[u]) . Same(ℕ → Prop, A) ⟶ (∃(pack : (ℕ → A) → A) . Inj(pack))
~~~

**范围**　把两重自然数下标合成一重。只要求单射。

### 2875

推论　[`discontinuousSize`](../../PhilosophyLean/FregeRussellBooks.lean#L11851)

无端点稠密严格全序 A 与全体自然数子类等多，且能把 A 单射到某点以后的部分，则有间断的自映射同 A 的一切子类等多。

~~~text
∀(A : 𝒰[u]) (Q : A → A → Prop) (a : A) . Serial(Q) ⟶ (∀(x : A) . Interior(Q, x)) ⟶ Dense(Q) ⟶ Same(ℕ → Prop, A) ⟶ (∀(place : A → A) . Inj(place) ⟶ (∀(x : A) . Q(a, place(x))) ⟶ Same(A → Prop, Bad(Q)))
~~~

**范围**　这里是至少有一处间断。下界来自给各子类编码，上界来自函数图。条件还明给了存放编码的位置。

## 开区间中的表

[第十一章第 108 页，回读第十章第 104 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=120>)

> infinitely more discontinuous functions

取两个有理下段之间的全部开下段作论域。考察有间断的函数多少以及可不可以处处间断时，每个小区间里有哪些表中项和哪些表外项各有用处。

### 2876

辅助引理　[`lineSerial`](../../PhilosophyLean/FregeRussellBooks.lean#L11875)

用真包含把这两个段之间的段排成严格全序。

~~~text
∀(x, y : Point) . Serial(prior[x:=x,y:=y])
~~~

**范围**　空区间也满足序条件。关系 prior 的隐参数是端点 x 和 y，展示式在需要处用方括号指明。

### 2877

推论　[`lineOpen`](../../PhilosophyLean/FregeRussellBooks.lean#L11879)

其中任一点的两侧都有同一区间里的点。

~~~text
∀(x, y : Point) (t : Line(x, y)) . Interior(prior, t)
~~~

**范围**　先有一点可取才有此论断。两端本身不收。

### 2878

推论　[`lineSamples`](../../PhilosophyLean/FregeRussellBooks.lean#L11907)

若两有理下段所由定出的比有严格先后，存在一张自然数表，能在其间任两个有严格先后的段中间给出表中一项。

~~~text
∀(x, y : Point) . lt(x, y) ⟶ (∃(s : ℕ → Line(x, y)) . Samples(prior, s))
~~~

**范围**　表的取值限在开区间，容许重复。没有把所有的段都列出。

### 2883

推论　[`outsideList`](../../PhilosophyLean/FregeRussellBooks.lean#L12119)

无论怎样在这个域中给一张自然数表，给其中任意 l、r，只要 l 早于 r，都可在两者之间找到一个不在表中的点。

~~~text
∀(x, y : Point) (s : ℕ → Line(x, y)) (l, r : Line(x, y)) . prior(l, r) ⟶ (∃(z : Line(x, y)) . Interval(prior, l, r, z) ∧ ¬(∃(n : ℕ) . s(n) = z))
~~~

**范围**　只要求该局部的两端已经给出。就算表里的项处处稠密也仍有遗漏。

## 依次超过每个给定阈值的函数

[第十一章第 112 页，参第 108–109 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=124>)

> no terms, or one term, or many terms

在最终振荡为空的情形，形式化构造了一个没有左极限的自映射。先在一张表中取有限多个已出现的项，找出一个比它们都靠后的项。随着所取项数增加，就能使函数值最终超过每个给定阈值。

### 2879

推论　[`aboveFinite`](../../PhilosophyLean/FregeRussellBooks.lean#L11950)

严格全序中 D 非空且每一 D 项后还有 D 项。给任意表和 n，就有一 D 项晚于零到 n 号中全部入 D 的项。

~~~text
∀(A : 𝒰[u]) (Q : A → A → Prop) . Serial(Q) ⟶ (∀(s : ℕ → A) (D : A → Prop) . (∃(x : A) . D(x)) ⟶ (∀(x : A) . D(x) ⟶ (∃(y : A) . D(y) ∧ Q(x, y))) ⟶ (∀(n : ℕ) . ∃(y : A) . D(y) ∧ (∀(k : ℕ) . k ≤ n ⟶ D(s(k)) ⟶ Q(s(k), y))))
~~~

**范围**　没入 D 的表项不必超过。每次只对有限开头作要求。

### 2880

推论　[`escapeInside`](../../PhilosophyLean/FregeRussellBooks.lean#L11976)

在无端点的严格全序中，给出一张以自然数编号、在任意两有序点之间都有表项的表。对任意 a 都能作自映射 g，使得每给一个阈值 z，都有 y 在 a 之前，凡从 y 起到 a 之前的点 x 都有 g(x) 严格超过 z。

~~~text
∀(A : 𝒰[u]) (Q : A → A → Prop) . Serial(Q) ⟶ (∀(x : A) . Interior(Q, x)) ⟶ (∀(s : ℕ → A) . Samples(Q, s) ⟶ (∀(a : A) . ∃(g : A → A) . ∀(z : A) . Finally(Q, a, λ(t : A) . Q(z, g(t)))))
~~~

**范围**　此构造检验从最终振荡为空推到存在极限时的有界条件。起点随阈值而定。若同一个起点适用于所有阈值，把起点的函数值选作阈值就会得到矛盾。

### 2882

推论　[`increasingList`](../../PhilosophyLean/FregeRussellBooks.lean#L12046)

无端点的严格全序中，给出一张以自然数编号、在任意两有序点之间都有表项的表，就能找到一列逐步严格上升的点，且给定任意一点都有列中项在它后面。

~~~text
∀(A : 𝒰[u]) (Q : A → A → Prop) . Serial(Q) ⟶ (∀(x : A) . Interior(Q, x)) ⟶ (∀(s : ℕ → A) . Samples(Q, s) ⟶ (∃(u : ℕ → A) . Ascends(Q, u) ∧ (∀(x : A) . ∃(n : ℕ) . Q(x, u(n)))))
~~~

**范围**　一列向上越出所有阈值不表示它把所有点列完。

## 把间断点落实到一个类上

[第十一章第 108–109 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=121>)

> infinite number of oscillations

给一个输入类 D，里外各取一个不同值。函数连续便能用隔开两值的小区间检查 D 的成员资格是否在附近不变。

### 2881

推论　[`indicatorTest`](../../PhilosophyLean/FregeRussellBooks.lean#L12017)

值列无端点且严格全序，b 早于 c。在 D 取 b、外面取 c 的函数在 a 连续，恰当有含 a 的开区间使每一 x 入 D 等价于 a 入 D。

~~~text
∀(A : 𝒰[u]) (B : 𝒰[v]) (Q : A → A → Prop) (P : B → B → Prop) (a : A) (b, c : B) . Serial(P) ⟶ (∀(b′ : B) . Interior(P, b′)) ⟶ P(b, c) ⟶ (∀(D : A → Prop) . ContinuousAt(Q, P, indicator(D, b, c), a) ↔ (∃(l, r : A) . Interval(Q, l, r, a) ∧ (∀(x : A) . Interval(Q, l, r, x) ⟶ (D(x) ↔ D(a)))))
~~~

**范围**　点 a 也要在开区间内。这里对输入关系本身尚未给全序条件。
