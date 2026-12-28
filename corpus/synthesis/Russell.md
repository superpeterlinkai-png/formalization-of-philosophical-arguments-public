# 罗素　《数学哲学导论》从算术的原始项到类的逻辑

<!-- generated -->
[作品论证总目](README.md)　·　[作者与著作](../systems/Russell.md)　·　[完整证明](Russell.lean)
<!-- /generated -->

[第一章第 5–8 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=17>) 把算术追到皮亚诺的零、数、后继和五条原始命题。在从一百起的整数中，若以一百解释零，通常的后继运算照用，一百也满足无前项的规定。罗素还要说明这些名称用于普通计数时所取的意义。他在第二、三章依次构造数、归纳数、零和后继。到第十三章才充分显出，要用这一套解释把五条原始命题都证回来，个体域能提供多少项也有关系。

这里把这个来回写成一个条件相当的证明。先固定一类个体 A。F、G 是 A 中的类，n 是以这样的类为成员的类族，n(F) 读作 F 属于 n。I(n) 只表示 n 落在由零和后继规定的归纳范围内。把属于这一范围与确有个体类供 n 计数分开写，才能跟到罗素第 132 页的计算。最后一章回到逻辑命题的特性，这项计算也就有了它在全书中的位置。

<!-- generated -->
<details>
<summary>展开全篇推导图</summary>

```mermaid
flowchart TD
  s0["同一个数收进彼此相似的类"]
  s1["从添项转到删项判准"]
  s2["在归纳范围内，一个成员就能确定整个类族"]
  s3["有实例的归纳数与自己的后继不同"]
  s4["无穷公理保证可以从后继回到原数"]
  s5["可消去性也能逐步保证实例存在"]
  s6["把五条原始命题一起证回"]
  s7["把类族的成员句译成命题函数的句子"]
  s8["个体类的存在要求随翻译保留"]
  s9["逻辑词汇写出的断言仍会随个体域改变"]
  s0 --> s1
  s0 --> s2
  s1 --> s2
  s2 --> s4
  s3 --> s5
  s4 --> s6
  s5 --> s6
  s6 --> s8
  s7 --> s8
  s4 --> s9
  s5 --> s9
  s6 --> s9
```

箭头从前一步的结论指向使用它的证明。图中只画本篇内的直接引用。

</details>
<!-- /generated -->

## 相似关系与计数的意义

### 同一个数收进彼此相似的类
<!-- step:bySimilarity -->

[第二章第 15–19 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=27>) 称两个类相似，意指能把两边的项配成一一对应。把与 F 相似的所有类收成的类记为 #F。配对可以反向，可以合成，任何类也都与自身相似。所以一旦 G 落在 #F 里，收尽与 G 相似的类，所得仍是原来那个数。反过来，由两数相同，把 G 落在 #G 里的事实移到 #F 即可。

`#F(G) ≔ G ≈ F，故 #F(G) ↔ #G = #F`

<!-- generated -->
用于 [从添项转到删项判准](#从添项转到删项判准)、[在归纳范围内，一个成员就能确定整个类族](#在归纳范围内一个成员就能确定整个类族)　·　[Lean](Russell.lean#L17)
<!-- /generated -->

### 从添项转到删项判准
<!-- step:byRemoving -->

[第三章第 23 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=35>) 说，取 F 外的一项添进去，新类的数便是 #F 的后继。按[第十三章第 132 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=144>) 更明确的写法，S(n) 收进恰能删去一项、使余类属于 n 的类。若 n = #F，S(n) 收进 G 就表示能由一个数为 #G 的类删项得 n。反向若见证这件事的是另一个类 H，将待删项沿 H 与 G 的配对移到 G 中，两边删后仍然相似。

`#F = n → (S(n)(G) ↔ ∃H a (H(a) ∧ #(H∖{a}) = n ∧ #H = #G))`

<!-- generated -->
取用 [同一个数收进彼此相似的类](#同一个数收进彼此相似的类)　·　用于 [在归纳范围内，一个成员就能确定整个类族](#在归纳范围内一个成员就能确定整个类族)　·　[Lean](Russell.lean#L21)
<!-- /generated -->

### 在归纳范围内，一个成员就能确定整个类族
<!-- step:memberDeterminesNumber -->

[第三章第 20–23 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=32>) 用所有含零且对后继封闭的类来说明「如此等等」。I(n) 即每个这样的类都含 n。作为起点的 0 是只收空类的类。它的成员自然以它为数。假定 k 已有「每个成员都以它为数」的性质，从属于 S(k) 的 G 删一项就取得以 k 为数的类。由上一步，S(k) 的其他成员也都能删项得 k。把删去的点配回去，各原类相似。反向把配对移到任何与 G 相似的类即可。于是 S(k) 正是 #G。这一步只在确实给出 G 时认定它的数。

`I(n) ≔ ∀P ((P(0) ∧ ∀k (P(k) → P(S(k)))) → P(n))，I(n) → ∀G (n(G) → #G = n)`

<!-- generated -->
取用 [同一个数收进彼此相似的类](#同一个数收进彼此相似的类)、[从添项转到删项判准](#从添项转到删项判准)　·　用于 [无穷公理保证可以从后继回到原数](#无穷公理保证可以从后继回到原数)　·　[Lean](Russell.lean#L30)
<!-- /generated -->

## 第三条原始命题所用的存在条件

### 有实例的归纳数与自己的后继不同
<!-- step:cannotBeItsSuccessor -->

[第十三章第 132 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=144>) 将断言限定于确有成员的情形。设 n(F) 而 n = S(n)，就能从 F 中删去一项，留下仍属于 n 的类。但归纳类族有一项性质，两个成员若一个包含另一个，就不能是真包含。从零的唯一成员空类起，两个后继成员若相含，就可从它们共同有的项中删去同一项，运用前一步的性质再把它添回。这里调用库中这项归纳证明。它排除了 F 删除一项后仍属于 n。

`I(n) ∧ (∃F n(F)) → n ≠ S(n)`

<!-- generated -->
用于 [可消去性也能逐步保证实例存在](#可消去性也能逐步保证实例存在)　·　[Lean](Russell.lean#L47)
<!-- /generated -->

### 无穷公理保证可以从后继回到原数
<!-- step:cancellation -->

[第十三章第 131 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=143>) 的无穷公理在固定类型里写作 Ω(A)，即每个归纳基数都有一个恰含那么多个体的类。若 S(n) = S(m)，对这个共同后继用一次 Ω(A)，得到 G。删去某一项后余类属于 n，删去另一项后余类属于 m。从同一个 G 各删一项，两余类可以互配，故数相同。每个余类的数正是收进它的原类族，得 n = m。记这个可消去性为 C(A)。

`Ω(A) ≔ ∀n (I(n) → ∃F n(F))，C(A) ≔ ∀n m (I(n) ∧ I(m) ∧ S(n) = S(m) → n = m)，Ω(A) → C(A)`

<!-- generated -->
取用 [在归纳范围内，一个成员就能确定整个类族](#在归纳范围内一个成员就能确定整个类族)　·　用于 [把五条原始命题一起证回](#把五条原始命题一起证回)、[逻辑词汇写出的断言仍会随个体域改变](#逻辑词汇写出的断言仍会随个体域改变)　·　[Lean](Russell.lean#L56)
<!-- /generated -->

### 可消去性也能逐步保证实例存在
<!-- step:existenceNeeded -->

[第 132 页的九个体情形](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=144>) 中，十和十一都收不到成员，九和十便有同一个后继。把原例背后的理由写成归纳。零收进空类。若 k 已有成员，而 S(k) 没有成员，S(S(k)) 当然也没有成员。由两个空类族相等及 C(A)，可推出 k = S(k)，这同 k 有成员时刚证明的结论抵触。故存在成员的性质传到后继。这个逆向的普遍证明是这里对原例的展开。

`C(A) → Ω(A)`

<!-- generated -->
取用 [有实例的归纳数与自己的后继不同](#有实例的归纳数与自己的后继不同)　·　用于 [把五条原始命题一起证回](#把五条原始命题一起证回)、[逻辑词汇写出的断言仍会随个体域改变](#逻辑词汇写出的断言仍会随个体域改变)　·　[Lean](Russell.lean#L66)
<!-- /generated -->

### 把五条原始命题一起证回
<!-- step:arithmeticExactly -->

[第三章第 23–24 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=35>) 回到第一章的五条规定。I 含零、对后继封闭，归纳法由其定义给出。任一 S(n) 都不收空类，零却收它，故零不是后继。余下的第三条正是 C(A)。以 Π(A) 表示固定用 I、0、S 解释数、零和后继时五条同时成立，合并刚才所得的两个方向，便得到这组定义在 A 上的适用条件。

`Π(A) ↔ Ω(A)`

<!-- generated -->
取用 [无穷公理保证可以从后继回到原数](#无穷公理保证可以从后继回到原数)、[可消去性也能逐步保证实例存在](#可消去性也能逐步保证实例存在)　·　用于 [个体类的存在要求随翻译保留](#个体类的存在要求随翻译保留)、[逻辑词汇写出的断言仍会随个体域改变](#逻辑词汇写出的断言仍会随个体域改变)　·　[Lean](Russell.lean#L81)
<!-- /generated -->

## 类名的消去与数学中的存在断言

### 把类族的成员句译成命题函数的句子
<!-- step:atPredicateLevel -->

[第十七章第 187–191 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=199>) 把关于类的话写成关于某个同外延函数的话。令 D 为选定类型的命题函数所成的域，sat(d,x) 表示 x 满足函数 d，⟦d⟧ = {x ∈ A ∣ sat(d,x)} 是它规定的类。可化约性在这里给出条件 R，即每个 G 都有同外延的 d。这里 n 可以是任一类族。若 d 所规定的类属于 n，而它与 G 逐点同外延，把这个类换成 G，成员句仍然成立。反向已有 n(G)，要找到规定 G 的 d 才用到 R。这里处理一层成员关系，归纳定义对类族性质的量化仍保留在 Lean 中。

`R → ((∃d∈D ((∀x (x ∈ ⟦d⟧ ↔ G(x))) ∧ n(⟦d⟧))) ↔ n(G))`

<!-- generated -->
用于 [个体类的存在要求随翻译保留](#个体类的存在要求随翻译保留)　·　[Lean](Russell.lean#L102)
<!-- /generated -->

### 个体类的存在要求随翻译保留
<!-- step:arithmeticInFunctions -->

[第十七章第 191–193 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=203>) 讨论选择函数层级所用的公理。现在把 n 限定为归纳数，把上一步用于 Ω(A) 内的存在句，逐一把 G 换成选定类型里的函数。反向已有一个这样的函数，便已有它所规定的类。于是这组算术原理需要的存在条件，在改用命题函数后仍可明白写出。

`R → (Π(A) ↔ ∀n (I(n) → ∃d∈D n(⟦d⟧)))`

<!-- generated -->
取用 [把五条原始命题一起证回](#把五条原始命题一起证回)、[把类族的成员句译成命题函数的句子](#把类族的成员句译成命题函数的句子)　·　[Lean](Russell.lean#L116)
<!-- /generated -->

### 逻辑词汇写出的断言仍会随个体域改变
<!-- step:variationOfDomain -->

[末章第 202–203 页](<https://archive.org/download/introductiontoma00russuoft/introductiontoma00russuoft.pdf#page=214>) 正以无穷公理说明，仅凭所用词项属于逻辑，还不能把一个命题断作逻辑真理。取 Lean 自然数作一个已有无限多个体的解释域，已有证明给出 C(A)，由此得到 Ω(A) 并合成五条。换回罗素的九个体域，可消去性失败。这两次检验都用最初那套计数定义。前一次借现成自然数给出一个解释，五条所需的存在条件已在这个解释中得到满足。

`Π(ℕ) ∧ ¬Π(Fin 9)`

<!-- generated -->
取用 [无穷公理保证可以从后继回到原数](#无穷公理保证可以从后继回到原数)、[可消去性也能逐步保证实例存在](#可消去性也能逐步保证实例存在)、[把五条原始命题一起证回](#把五条原始命题一起证回)　·　[Lean](Russell.lean#L128)
<!-- /generated -->
