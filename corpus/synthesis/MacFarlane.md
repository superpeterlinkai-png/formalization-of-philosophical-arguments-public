# 麦克法兰　《评估敏感性》中的真、断言和撤回

<!-- generated -->
[作品论证总目](README.md)　·　[作者与著作](../systems/MacFarlane.md)　·　[完整证明](MacFarlane.lean)
<!-- /generated -->

麦克法兰在[表 5.1、5.2 及第 12 注](<https://www.johnmacfarlane.net/reltruth.pdf#page=120>)把“甘草糖好吃”放在三个可能的语境中。甘草糖的风味始终不变，同一个人在前两个时刻喜欢这种风味，到了第三个时刻不再喜欢。用当时的口味评当时的话，表中两种分析都依次给出真、真、假。到了第三个时刻，回头评第一个时刻说的那句话，取说话时口味的分析给出真，取评估时口味的分析给出假。

全书在这里把语义学同断言的规范联系起来。先保留所说的内容和原来的使用，再考察什么随评估而变。记 P(u,a) 为原来在 u 所说的内容从 a 评为真。说话当下的自评是 P(u,u)。后面各章分别给口味、知识、未来和可能性指定相应的求值条件。

<!-- generated -->
<details>
<summary>展开全篇推导图</summary>

```mermaid
flowchart TD
  s0["相容的求值情形"]
  s1["从真值改变反推评估参数的作用"]
  s2["两次评估证成同一使用的评估敏感性"]
  s3["重评一项仍然有效的断言"]
  s4["断言时两种口味解释的重合"]
  s5["从第三个语境回评第一个语境中的话"]
  s6["从评估差异到撤回"]
  s7["同一评估处的准确性"]
  s8["须排除的相关可能性"]
  s9["撤回知识归属时保留下来的事实"]
  s10["未来尚未定时的两条历史"]
  s11["新消息排除曾经开放的可能性"]
  s12["从新的消息回评先前的“也许”"]
  s0 --> s1
  s2 --> s3
  s4 --> s5
  s3 --> s6
  s5 --> s6
  s5 --> s7
  s3 --> s9
  s8 --> s9
  s3 --> s12
  s11 --> s12
```

箭头从前一步的结论指向使用它的证明。图中只画本篇内的直接引用。

</details>
<!-- /generated -->

## 哪些条件决定一次使用的真值

### 相容的求值情形
<!-- step:circumstance -->

[第四章第 90 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=104>) 将一对语境同一组相容的求值情形 R(u,a) 联系起来。对固定的命题 φ，这里取在全部相容情形中成立的条件作真值条件。若两组情形相同，在一组上逐个成立就能移到另一组上，逆向也一样。

`P(u,a) ≔ ∀w∈R(u,a) φ(w)　　R(u,a)＝R(u,u) ⊢ P(u,u) ↔ P(u,a)`

<!-- generated -->
用于 [从真值改变反推评估参数的作用](#从真值改变反推评估参数的作用)　·　[Lean](MacFarlane.lean#L9)
<!-- /generated -->

### 从真值改变反推评估参数的作用
<!-- step:changedRange -->

[第 90–92 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=106>) 中，一些求值条件仍由使用处决定。现在设原断言当时自评为真，后来评为不真，记为 Δ(P,u,a)。若相容情形完全相同，上一段会把原先的真值保持下来。这就指明了语义解释须作出变动的地方。

`Δ(P,u,a) ≔ P(u,u) ∧ ¬P(u,a)　　Δ(P,u,a) ⊢ R(u,a) ≠ R(u,u)`

<!-- generated -->
取用 [相容的求值情形](#相容的求值情形)　·　[Lean](MacFarlane.lean#L13)
<!-- /generated -->

### 两次评估证成同一使用的评估敏感性
<!-- step:sensitivity -->

[第三章第 64 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=78>) 把外延对评估语境特征的依赖称作评估敏感性。这里将使用固定，以真值作为所考察的外延。若各次评估同使用当下的自评都一致，便称外延固定。凡有上述改变，取 u 和 a 作两次评估便有一个见证。这个推论只用真值的变化，后面可将它应用在不同内容上。

`Δ(P,u,a) ⊢ (∃v b c (P(v,b) ∧ ¬P(v,c))) ∧ ¬固定外延(P)`

<!-- generated -->
用于 [重评一项仍然有效的断言](#重评一项仍然有效的断言)　·　[Lean](MacFarlane.lean#L17)
<!-- /generated -->


## 反身真规则与撤回规则

### 重评一项仍然有效的断言
<!-- step:standingAssertion -->

[第五章 §5.4](<https://www.johnmacfarlane.net/reltruth.pdf#page=122>) 另引撤回规则。反身真规则给出作断言的必要条件。即使 P(u,u) 成立，发言者到了 a，若先前的断言尚未撤回且 P(u,a) 不成立，便应撤回它。记 RR 为这条规则的触发条件。涉及规范的方向取自原书，证明核对的是触发条件。

`Δ(P,u,a) ∧ 尚未撤回 ⊢ P(u,u) ∧ 评估敏感(P) ∧ RR(P,u,a)`

<!-- generated -->
取用 [两次评估证成同一使用的评估敏感性](#两次评估证成同一使用的评估敏感性)　·　用于 [从评估差异到撤回](#从评估差异到撤回)、[撤回知识归属时保留下来的事实](#撤回知识归属时保留下来的事实)、[从新的消息回评先前的“也许”](#从新的消息回评先前的也许)　·　[Lean](MacFarlane.lean#L20)
<!-- /generated -->

### 断言时两种口味解释的重合
<!-- step:atUse -->

[表 5.1、5.2](<https://www.johnmacfarlane.net/reltruth.pdf#page=120>) 保持风味不变。记 L(c) 为在 c 喜欢这种风味，U(u,a) 取 L(u)，A(u,a) 取 L(a)。二者在对角线上给出同一真值。照第一章的组合性要求，证明把这个等值延伸到其余原子解释固定、只含否定和合取的片段。

`∀c ∀q∈片段 (⟦q⟧ᵁ(c,c) ↔ ⟦q⟧ᴬ(c,c))`

<!-- generated -->
用于 [从第三个语境回评第一个语境中的话](#从第三个语境回评第一个语境中的话)　·　[Lean](MacFarlane.lean#L24)
<!-- /generated -->

### 从第三个语境回评第一个语境中的话
<!-- step:tasteChange -->

[第 106–107 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=121>) 的第一处和第三处分别记作 u 和 a。现在从对角线上的一致出发，保持原使用 u。A 在 a 改用新的口味，U 仍取原来的口味。两列真值的区别因此有了具体位置。

`L(u) ∧ ¬L(a) ⊢ Δ(A,u,a) ∧ ¬Δ(U,u,a)`

<!-- generated -->
取用 [断言时两种口味解释的重合](#断言时两种口味解释的重合)　·　用于 [从评估差异到撤回](#从评估差异到撤回)、[同一评估处的准确性](#同一评估处的准确性)　·　[Lean](MacFarlane.lean#L28)
<!-- /generated -->

### 从评估差异到撤回
<!-- step:earlierVerdict -->

[第 108–109 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=123>) 把语义计算带回原来那次发言。若它仍然有效，A 满足上一节列出的撤回条件。对 U 而言，原来的喜欢仍使 U(u,a) 成立，因而同一条规则在这里不触发。

`L(u) ∧ ¬L(a) ∧ 尚未撤回 ⊢ RR(A,u,a) ∧ ¬RR(U,u,a)`

<!-- generated -->
取用 [重评一项仍然有效的断言](#重评一项仍然有效的断言)、[从第三个语境回评第一个语境中的话](#从第三个语境回评第一个语境中的话)　·　[Lean](MacFarlane.lean#L33)
<!-- /generated -->

### 同一评估处的准确性
<!-- step:perspectives -->

[第六章第 126、129–133 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=140>) 换成 Yum 和 Yuk 的分歧。各自按自己的口味判断，一方肯定、一方否定，可以各自准确。把两项判断放到同一评估处，它们便不能同时准确。麦克法兰在第 126 页还讨论了准确性相互排斥的含义，这个计算只取得共同评估处的不相容。

`L(u) ∧ ¬L(a) ⊢ A(u,u) ∧ ¬A(a,a) ∧ ¬∃c (A(u,c) ∧ ¬A(a,c))`

<!-- generated -->
取用 [从第三个语境回评第一个语境中的话](#从第三个语境回评第一个语境中的话)　·　[Lean](MacFarlane.lean#L39)
<!-- /generated -->


## 知识归属、未来与认识可能性

### 须排除的相关可能性
<!-- step:knowledgeChange -->

[第八章 §§8.3–8.5](<https://www.johnmacfarlane.net/reltruth.pdf#page=202>) 以相关可能性的范围作为一个参数。固定现实点 w、信念、排除能力和未嵌套的内容 φ。原知识归属 K 成立，给出 φ 在 w 为真。若新范围中有一个使 φ 为假而主体不能排除的 v，原归属就不能继续成立。

`K(u,u) ∧ ∃v (相关(a,v) ∧ ¬φ(v) ∧ ¬已排除(v)) ⊢ φ(w) ∧ Δ(K,u,a)`

<!-- generated -->
用于 [撤回知识归属时保留下来的事实](#撤回知识归属时保留下来的事实)　·　[Lean](MacFarlane.lean#L49)
<!-- /generated -->

### 撤回知识归属时保留下来的事实
<!-- step:withdrawAttribution -->

[§8.4.1 第 191 页](<https://www.johnmacfarlane.net/reltruth.pdf#page=205>) 的相关范围改变与[撤回规则](<https://www.johnmacfarlane.net/reltruth.pdf#page=122>) 合用，得到应撤回的是“知道 φ”这一断言。原来由知识的事实性得到的 φ(w) 仍在。

`K(u,u) ∧ 存在未排除的相关反例(a) ∧ 尚未撤回 ⊢ φ(w) ∧ RR(K,u,a)`

<!-- generated -->
取用 [重评一项仍然有效的断言](#重评一项仍然有效的断言)、[须排除的相关可能性](#须排除的相关可能性)　·　[Lean](MacFarlane.lean#L56)
<!-- /generated -->

### 未来尚未定时的两条历史
<!-- step:histories -->

[第九章 §9.8.1](<https://www.johnmacfarlane.net/reltruth.pdf#page=240>) 考察从较晚时刻评估原先对未来的预言。B 为原来的历史集，H 为后来严格缩小的非空历史集。若 H 中都发生 φ，而 B 中还有一条不发生 φ 的历史，后来重评时 φ 已定，先前的两种结果却都曾开放。这条推理保留原来的未定情形。

`∅ ≠ H ⊊ B ∧ ∀h∈H φ(h) ∧ ∃h∈B ¬φ(h) ⊢ 后评确定φ ∧ ¬原已确定φ ∧ ¬原已确定非φ`

<!-- generated -->
[Lean](MacFarlane.lean#L63)
<!-- /generated -->

### 新消息排除曾经开放的可能性
<!-- step:informationalLoss -->

[第十章 §§10.4.3、10.5.2](<https://www.johnmacfarlane.net/reltruth.pdf#page=272>) 中钥匙位置的可能性取决于消息还容许哪些情形。固定所谈时刻和有关钥匙位置的命题 φ。取评估处的信息集作为可能性量词的范围。若先有一种符合消息的 φ 情形，再用非 φ 限制信息集，所有这样的见证都会被排除。

`◇ᵢφ ≔ ∃w∈I φ(w)　　◇ᵤφ ∧ Iₐ＝Iᵤ∩⟦¬φ⟧ ⊢ Δ(◇φ,u,a)`

<!-- generated -->
用于 [从新的消息回评先前的“也许”](#从新的消息回评先前的也许)　·　[Lean](MacFarlane.lean#L72)
<!-- /generated -->

### 从新的消息回评先前的“也许”
<!-- step:withdrawMight -->

[第 264 页及第 17 注](<https://www.johnmacfarlane.net/reltruth.pdf#page=278>) 说明，可能性量词所用的信息集既可以从使用语境取得，也可以从评估语境取得。上一步在 a 处改用 Iₐ，采用的是后一个规定，由此才有[第五章撤回规则](<https://www.johnmacfarlane.net/reltruth.pdf#page=122>)所需的真值改变。所谈的钥匙和时间一直固定。若发言者尚保留原断言，就可以在新的消息条件下对同一次“也许”应用撤回规则。

`◇ᵤφ ∧ Iₐ＝Iᵤ∩⟦¬φ⟧ ∧ 尚未撤回 ⊢ RR(◇φ,u,a)`

<!-- generated -->
取用 [重评一项仍然有效的断言](#重评一项仍然有效的断言)、[新消息排除曾经开放的可能性](#新消息排除曾经开放的可能性)　·　[Lean](MacFarlane.lean#L80)
<!-- /generated -->
