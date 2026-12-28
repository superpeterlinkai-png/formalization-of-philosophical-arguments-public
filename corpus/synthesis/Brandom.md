# 布兰顿　《使之明晰》从提出理由到归属知识

<!-- generated -->
[作品论证总目](README.md)　·　[作者与著作](../systems/Brandom.md)　·　[完整证明](Brandom.lean)
<!-- /generated -->

[说匹兹堡在费城以西](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=218>)，也就承担了费城在匹兹堡以东这项承诺，即便从未说出后一句。听者还可以拿前一句作自己的理由。布兰顿在[第三章第 168–170 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=192>)由此说明断言何以有可以传递的内容。断言者承担的推论后果，听者凭转述能够取得的资格，以及记分者自己愿意承担的承诺，会在第四章的知识归属中合到一起。

下文固定记分者 A。Cₐ(b,p) 表示 A 把 p 的承诺记在 b 名下，Eₐ(b,p) 表示 A 还承认 b 有此资格。A 自己认可 p 另记作 Ownₐ(p)。这样的下标使同一项主张通过了哪些人、换了哪些理由都可以写出来。

<!-- generated -->
<details>
<summary>展开全篇推导图</summary>

```mermaid
flowchart TD
  s0["说出口的承诺和随之承担的后果"]
  s1["推论后果与证言根据的冲突"]
  s2["没有受到有效质疑的起点"]
  s3["把辩护交还给发言者"]
  s4["用一项主张为另一项作保"]
  s5["用听来的话支持另一个判断"]
  s6["从有限的理由记录得到资格归属"]
  s7["听者自己取得的资格"]
  s8["把已获辩护的承诺当作知识"]
  s9["同一发言在不同记分者那里的地位"]
  s10["从物报告中由谁承担替代"]
  s0 --> s1
  s2 --> s5
  s3 --> s5
  s4 --> s5
  s5 --> s7
  s6 --> s7
  s7 --> s8
  s8 --> s9
```

箭头从前一步的结论指向使用它的证明。图中只画本篇内的直接引用。

</details>
<!-- /generated -->

## 断言的后果也会影响听者能援用的根据

### 说出口的承诺和随之承担的后果
<!-- step:undertaking -->

[第 194 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=218>) 区分明确承认的承诺和随其承担的承诺。记分者 A 将断言的内容记在说话者的承诺中，承认能保持承诺的推论也把这项承诺带到结论上。以下用 Σ 记这两条记分规则，用 ⇒ᶜ 标出这种推论。

`Σ，断言(b,p) ∧ (p ⇒ᶜ q) ⊢ Cₐ(b,p) ∧ Cₐ(b,q) ∧ ∀v (q ⇒ᶜ v → Cₐ(b,v))`

<!-- generated -->
用于 [推论后果与证言根据的冲突](#推论后果与证言根据的冲突)　·　[Lean](Brandom.lean#L28)
<!-- /generated -->

### 推论后果与证言根据的冲突
<!-- step:barred -->

[第 192 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=216>) 让 C 把对 p 的辩护转给 B。B 可能须凭 q 才有资格主张 p。此时即使 C 的承诺同 p 本身不冲突，还得检查它们同 q 的关系。把上一步用于听者 c 说的 u，若所得后果 v 同 q 冲突，c 就不能循这条来路从 b 承接 p。这里把布兰顿的条件同第 194 页的后果承诺合用。

`Σ，断言(c,u) ∧ (u ⇒ᶜ v) ∧ b的根据(p,q) ∧ v与q不相容 ⊢ ¬可承接ₐ(c,b,p)`

<!-- generated -->
取用 [说出口的承诺和随之承担的后果](#说出口的承诺和随之承担的后果)　·　[Lean](Brandom.lean#L37)
<!-- /generated -->


## 资格从哪里取得

### 没有受到有效质疑的起点
<!-- step:defaultTitle -->

[第 176–178 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=200>) 所说的默认资格使给出理由的实践可以进行。这里从 A 在这场交往中原已认可的起点出发。以下用 G(b,p,n,m) 表示一项有限的辩护记录，其中 n 记录援用证言的次数，m 记录凭推论取得辩护的次数。计数是这次重构的记法。

`默认(b,p) ∧ ¬有效质疑(b,p) ⊢ G(b,p,0,0)`

<!-- generated -->
用于 [用听来的话支持另一个判断](#用听来的话支持另一个判断)　·　[Lean](Brandom.lean#L46)
<!-- /generated -->

### 把辩护交还给发言者
<!-- step:inheritance -->

[第 174–176 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=198>) 说听者可以把进一步答辩的责任转给原来的发言者。沿这条路往回查，问的是同一项 p。正向传递时，须有听者实际援用对方、原发言人有资格、听者的承诺同内容及其所需根据均无冲突。上节说明了其中一个条件怎样失效。

`G(b,p,n,m) ∧ 可承接ₐ(c,b,p) ⊢ G(c,p,n＋1,m)`

<!-- generated -->
用于 [用听来的话支持另一个判断](#用听来的话支持另一个判断)　·　[Lean](Brandom.lean#L50)
<!-- /generated -->

### 用一项主张为另一项作保
<!-- step:justification -->

[第 169 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=193>) 以干燥而制作良好的火柴为例。通常这支持一划便着的判断，但温度等情况会使推论失效。这里在当前条件许可这种资格传递时，保留同一发言者，换掉所辩护的内容。

`G(c,p,n,m) ∧ 当前容许以p支持q(c) ⊢ G(c,q,n,m＋1)`

<!-- generated -->
用于 [用听来的话支持另一个判断](#用听来的话支持另一个判断)　·　[Lean](Brandom.lean#L55)
<!-- /generated -->

### 用听来的话支持另一个判断
<!-- step:testimonialReason -->

[第 176 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=200>) 的两种做法可以接续。b 关于 p 的资格可由默认取得，c 承接的是 p，随后 c 自己据 p 为 q 作保。这个复合步骤保留了 b 和 c 的不同责任。下文把它所需的四个条件合记为 Δ。

`默认(b,p) ∧ ¬有效质疑(b,p) ∧ 可承接ₐ(c,b,p) ∧ 当前容许以p支持q(c) ⊢ G(c,q,1,1)`

<!-- generated -->
取用 [没有受到有效质疑的起点](#没有受到有效质疑的起点)、[把辩护交还给发言者](#把辩护交还给发言者)、[用一项主张为另一项作保](#用一项主张为另一项作保)　·　用于 [听者自己取得的资格](#听者自己取得的资格)　·　[Lean](Brandom.lean#L59)
<!-- /generated -->

### 从有限的理由记录得到资格归属
<!-- step:justified -->

[第 186 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=210>) 以记分说明言语行为的实际意义。这里明确采用三条记分规定，承认未受有效质疑的默认起点，承认经检查的援用，承认在当前条件下有效的推论。以 Γ 合记这三条规定。对记录的形成作归纳，每一步所得的资格恰可供下一步使用。

`Γ ⊢ ∀b p n m (G(b,p,n,m) → Eₐ(b,p))`

<!-- generated -->
用于 [听者自己取得的资格](#听者自己取得的资格)　·　[Lean](Brandom.lean#L71)
<!-- /generated -->

### 听者自己取得的资格
<!-- step:entitledToConclusion -->

把一般结果应用在刚才的复合记录上。[第 192 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=216>) 对听者的限制一直留在“可承接”里。得到 q 的资格归在 c 名下，原发言者 b 提供的是 p。

`Γ ∧ Δ ⟹ Γ ∧ G(c,q,1,1) ⟹ Eₐ(c,q)`

<!-- generated -->
取用 [用听来的话支持另一个判断](#用听来的话支持另一个判断)、[从有限的理由记录得到资格归属](#从有限的理由记录得到资格归属)　·　用于 [把已获辩护的承诺当作知识](#把已获辩护的承诺当作知识)　·　[Lean](Brandom.lean#L79)
<!-- /generated -->


## 知识归属中记分者本人的承诺

### 把已获辩护的承诺当作知识
<!-- step:knowledge -->

[第四章第 202–204 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=226>) 对“认为某人知道”的说明还用到了归属者自己认为真这一态度。现在 A 已按前面的过程承认 c 有资格主张 q。另给 A 已把 q 的承诺记给 c，在这些条件下，A 是否把 c 当作知道 q 的人，就取决于 A 是否自己也承认 q。

`Γ ∧ Δ ∧ Cₐ(c,q) ⊢ (归知ₐ(c,q) ↔ Ownₐ(q))`

<!-- generated -->
取用 [听者自己取得的资格](#听者自己取得的资格)　·　用于 [同一发言在不同记分者那里的地位](#同一发言在不同记分者那里的地位)　·　[Lean](Brandom.lean#L85)
<!-- /generated -->

### 同一发言在不同记分者那里的地位
<!-- step:perspective -->

[第 204 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=228>) 使归属者本人进入知识归属的说明。保留前面 A 的全部推导。再给另一位记分者 D 对 c 的承诺和资格持同样看法。各自展开“归知”，双方在知识归属上一致恰好要求他们在是否认可 q 上一致。

`Γ ∧ Δ ∧ Cₐ(c,q) ∧ Cᴅ(c,q) ∧ Eᴅ(c,q) ⊢ (归知ₐ(c,q) ↔ 归知ᴅ(c,q)) ↔ (Ownₐ(q) ↔ Ownᴅ(q))`

<!-- generated -->
取用 [把已获辩护的承诺当作知识](#把已获辩护的承诺当作知识)　·　[Lean](Brandom.lean#L93)
<!-- /generated -->

### 从物报告中由谁承担替代
<!-- step:attribution -->

[第八章第 505–507 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20Two.pdf#page=241>) 中，辩护律师相信刚作证的人是可信的证人，作报告的检察官自己把那人认作病态说谎者。前面在知识归属里出现的归属者与被归属者的区别，在此用到名称替代上。这里另给报告人承担的同一性和归给律师的替代许可。若所有可据以报告的说法都缺少律师一方的许可，就只能按报告人自己的许可作这次替代。

`说法(x) ∧ 本人许可(x,y) ∧ ∀t (说法(t) → ¬归给律师的许可(t,y)) ⊢ 可依本人许可报告(y) ∧ ¬可依律师许可报告(y)`

<!-- generated -->
[Lean](Brandom.lean#L105)
<!-- /generated -->
