# 维特根斯坦　图的配属、真值表、运算与规则的使用

<!-- generated -->
[作品论证总目](README.md)　·　[作者与著作](../systems/Wittgenstein.md)　·　[完整证明](Wittgenstein.lean)
<!-- /generated -->

《逻辑哲学论》[2.1–2.225](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=99>) 给图像以两种彼此相承的规定。图的要素被安排成某种关系并且配属于物，凭这种安排可以看出它所呈现的情形。要判定图的真假，还要看情形实际上是否如此。到 4.431，这一层区分已经能由一张表读出。标出哪些行与命题相合，就给出了它的真值条件。判定实际的真值还得知道哪一行符合事实。

以下沿用 3.1432 的二元记号 aRb。只取一种已定的关系形式，按位置给名字配属对象，考察由这些基本句做成的有限真值函数。在这个解释里，对象对的取值范围给出了容许的结合。这个范围不涉及书中对简单对象的论证。第 5 节关于推论的说法在这里能接上图与实在的比较。无论实情如何，只要它同前提相合就已同结论相合，这一步可由记号自身显示。

《逻辑哲学论》6.3751 说，同一时刻视野中同一点有两种颜色是矛盾。1929 年《论逻辑形式的几点意见》重写了这个例子的真值表，修正了自己对原子命题的判断。《哲学研究》§46 则明指旧著中的「对象」。接下来的彩色方格游戏写出了名字与要素如何逐项配属，也写了学习、使用和查表的过程。三处各有自己的论证，后两处须重新说明表里的一项代表什么。《哲学研究》还把列在表里的规则放回教和学的过程。接着以续写数列为线索，沿《逻辑哲学论》的运算记法，算到《哲学研究》§185 的学生和教师开始写出不同数目的那一步。练习中可以指出需要纠正的一步。到了 §258 日记里的「记得对」，这项条件又被提起。日记前后关于疼痛的段落，从孩子学会表达，写到别人知道他痛，安慰他，以及他能指出痛在何处。维特根斯坦还把一次词义说明、痛者和听者的一来一答、叶面可使人疼痛的斑点放回各自的使用场合。

<!-- generated -->
<details>
<summary>展开全篇推导图</summary>

```mermaid
flowchart TD
  s0["配属决定要对照的事态"]
  s1["同一幅图可与实情相合，也可不合"]
  s2["同一事态在表中只能取一个值"]
  s3["两个不同事态的成立与不成立可以独立变动"]
  s4["复合句仍由同一行确定"]
  s5["用共同否定写出整张表"]
  s6["前提的真值根据包含在结论的真值根据中"]
  s7["一个基本命题推不出另一个基本命题"]
  s8["几个前提共同的真值根据"]
  s9["合取中已肯定的分句"]
  s10["互相推出的两句留下相同的真值可能性"]
  s11["用共同否定重写后，原句与所得式互推"]
  s12["从一切命题都能推出重言式"]
  s13["结论排除的情形已为前提所排除"]
  s14["重言式显示这种包含"]
  s15["析取和否定的结合显示所余的一项"]
  s16["一句有真有假的话须能分开两种可能情形"]
  s17["事实的变化与更高者的表达"]
  s18["两个独立基本句的逻辑积可以为真"]
  s19["同一位置和时刻的两个颜色陈述"]
  s20["同假的一行仍在表内"]
  s21["给逻辑积另填一个假值仍会多出一行"]
  s22["字母重复出现的位置"]
  s23["只描述一格时的 R"]
  s24["按既定配属检查黑格上的 R"]
  s25["一张表的两个查找方向"]
  s26["逐格从颜色查到整列记号"]
  s27["按同一张表从记号再得方格图"]
  s28["纠正黑格上的字母"]
  s29["把运算的结果再当作出发项"]
  s30["以两次为一组的替换"]
  s31["把命令「+2」用于基本数列"]
  s32["练习所及的每一项"]
  s33["一千后面写下的三项"]
  s34["已有记录所能确定的范围"]
  s35["从示范到学生自己续写"]
  s36["纠正落在从哪一项到哪一项"]
  s37["共同的做法与接连更换的解释"]
  s38["孩子学会的一种新的疼痛表现"]
  s39["给牙痛取名所需的位置"]
  s40["别人知道我痛与别人拿不准"]
  s41["在同一处痛和是同一个痛"]
  s42["日记里重写 E"]
  s43["复查记忆所用的表"]
  s44["把记录与方格图逐格核对"]
  s45["以为懂了而仍能指明错误"]
  s46["借 E 报告血压上升"]
  s47["甲虫的盒子"]
  s48["将甲虫一节的约去用回压力计"]
  s49["活人和玩偶"]
  s50["我在手上感到痛"]
  s51["疼痛表现和有痛无痛"]
  s52["词义说明以后的使用"]
  s53["觉得懂了与用错的场合"]
  s54["说已经懂得这个词以后"]
  s55["去掉疼痛表现以后所需的同一判准"]
  s56["不凭判准重认时仍使用同一个说法"]
  s57["以自然声音和手势代替一来一答"]
  s58["只凭私下演示所缺的辨认"]
  s59["叶面引起疼痛的斑点"]
  s60["把一种感觉错当另一种"]
  s61["给疼痛命名时已经准备好的东西"]
  s62["叶上红斑的形状"]
  s63["感受过疼痛这一条件"]
  s64["只看棋局的末着"]
  s65["公式所生的差数"]
  s66["从第五项算到第十项"]
  s67["「现在我会接下去了」"]
  s68["续写到这一项的成绩"]
  s69["到一千为止的成功和下一次落笔"]
  s70["从以往灼伤说到这一次"]
  s71["理由在这里到头"]
  s72["量度时两量同等于第三量"]
  s73["旁观者怎样叙述这次量度"]
  s74["打算说的整句和说出的语序"]
  s75["打算用这种句式和会说德语"]
  s76["想说话时已经学会的事"]
  s77["向自己说话的用法"]
  s0 --> s1
  s0 --> s2
  s0 --> s3
  s2 --> s3
  s4 --> s5
  s0 --> s6
  s2 --> s6
  s4 --> s6
  s3 --> s7
  s6 --> s7
  s6 --> s8
  s8 --> s9
  s6 --> s10
  s2 --> s11
  s4 --> s11
  s5 --> s11
  s10 --> s11
  s0 --> s12
  s2 --> s12
  s4 --> s12
  s6 --> s12
  s6 --> s13
  s13 --> s14
  s14 --> s15
  s0 --> s16
  s2 --> s16
  s4 --> s16
  s16 --> s17
  s2 --> s18
  s3 --> s18
  s4 --> s18
  s19 --> s20
  s0 --> s21
  s2 --> s21
  s4 --> s21
  s18 --> s21
  s19 --> s21
  s25 --> s26
  s25 --> s27
  s26 --> s27
  s24 --> s28
  s26 --> s28
  s29 --> s30
  s30 --> s31
  s31 --> s32
  s31 --> s33
  s32 --> s33
  s32 --> s34
  s33 --> s34
  s31 --> s35
  s32 --> s36
  s33 --> s36
  s35 --> s36
  s32 --> s37
  s33 --> s37
  s26 --> s44
  s42 --> s44
  s43 --> s44
  s42 --> s45
  s42 --> s46
  s46 --> s48
  s47 --> s48
  s41 --> s50
  s45 --> s51
  s45 --> s53
  s52 --> s53
  s40 --> s54
  s38 --> s56
  s38 --> s57
  s45 --> s60
  s55 --> s60
  s39 --> s61
  s58 --> s61
  s26 --> s62
  s59 --> s62
  s42 --> s63
  s58 --> s64
  s31 --> s65
  s65 --> s66
  s45 --> s67
  s31 --> s68
  s35 --> s68
  s33 --> s69
  s36 --> s69
  s68 --> s69
  s45 --> s73
  s72 --> s73
  s58 --> s75
  s45 --> s76
  s75 --> s77
```

箭头从前一步的结论指向使用它的证明。图中只画本篇内的直接引用。

</details>
<!-- /generated -->

## 从名字的位置到可以比较的情形

### 配属决定要对照的事态
<!-- step:elementary -->

[2.1514](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=99>) 说描画关系由图的要素同物的配属构成。[3.1432](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=103>) 把「a」与「b」处在特定关系里这件事放到句首。令 s 是这样安放的两个名字，π(s) 是按原来位置换入所指得到的对象对，w 记录每个对象对是否如此结合。Π 把记号式投到对象一侧。一个基本句的值由 w 在这个位置上的值给出。把所有这样读出的值排成一行，记作 v_w。

`π(a,b) = (名(a),名(b))，⟦Π(s)⟧w = v_w(s) = w(π(s))`

<!-- generated -->
用于 [同一幅图可与实情相合，也可不合](#同一幅图可与实情相合也可不合)、[同一事态在表中只能取一个值](#同一事态在表中只能取一个值)、[两个不同事态的成立与不成立可以独立变动](#两个不同事态的成立与不成立可以独立变动)、[前提的真值根据包含在结论的真值根据中](#前提的真值根据包含在结论的真值根据中)、[从一切命题都能推出重言式](#从一切命题都能推出重言式)、[一句有真有假的话须能分开两种可能情形](#一句有真有假的话须能分开两种可能情形)、[给逻辑积另填一个假值仍会多出一行](#给逻辑积另填一个假值仍会多出一行)　·　[Lean](Wittgenstein.lean#L17)
<!-- /generated -->

### 同一幅图可与实情相合，也可不合
<!-- step:comparison -->

[2.21–2.223](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=100>) 说图靠描画形式呈现其意义。保持刚才那对名字的位置和所指，允许各对象对的事态成立或不成立。在这个模型中，图所呈现的情形不随实情的改变而换成另一情形。由前一步可给同一基本句一个真例和一个假例。

`(∃w ⟦Π(s)⟧w = 真) ∧ (∃u ⟦Π(s)⟧u = 假)`

<!-- generated -->
取用 [配属决定要对照的事态](#配属决定要对照的事态)　·　[Lean](Wittgenstein.lean#L20)
<!-- /generated -->

### 同一事态在表中只能取一个值
<!-- step:realizable -->

[4.26–4.28](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=121>) 从给全基本命题的真值转入列举各种组合。这里允许不同的记号写出同一项。按所取的配属，两种写法在同一行必须同值。这个条件 C(v) 也够用。对每个对象对，若有一个配到它的记号在该行取真，就令相应事态成立，其余取假。C(v) 保证没有标假的位置被这样改成真。因此独立组合的单位须按配属后的事态来取。

`C(v) ≔ ∀s t (π(s) = π(t) → v(s) = v(t))，(∃w ∀s ⟦Π(s)⟧w = v(s)) ↔ C(v)`

<!-- generated -->
取用 [配属决定要对照的事态](#配属决定要对照的事态)　·　用于 [两个不同事态的成立与不成立可以独立变动](#两个不同事态的成立与不成立可以独立变动)、[前提的真值根据包含在结论的真值根据中](#前提的真值根据包含在结论的真值根据中)、[用共同否定重写后，原句与所得式互推](#用共同否定重写后原句与所得式互推)、[从一切命题都能推出重言式](#从一切命题都能推出重言式)、[一句有真有假的话须能分开两种可能情形](#一句有真有假的话须能分开两种可能情形)、[两个独立基本句的逻辑积可以为真](#两个独立基本句的逻辑积可以为真)、[给逻辑积另填一个假值仍会多出一行](#给逻辑积另填一个假值仍会多出一行)　·　[Lean](Wittgenstein.lean#L28)
<!-- /generated -->

### 两个不同事态的成立与不成立可以独立变动
<!-- step:independentValues -->

[2.061–2.062](<https://books.wittgensteinproject.org/pdf/german/Logisch-philosophische%20Abhandlung.pdf#page=15>)说各事态相互独立。[4.27–4.28](<https://books.wittgensteinproject.org/pdf/german/Logisch-philosophische%20Abhandlung.pdf#page=51>)把事态成立与不成立的组合配给基本句的真值可能性。在上述模型里，只要 π(s) 和 π(t) 确为不同对象对，便能任取两个值 a、b，令前一对取 a，其他对象对都取 b。由 w 得到的行必合乎 C。取两值都真还给出了 [4.211](<https://books.wittgensteinproject.org/pdf/german/Logisch-philosophische%20Abhandlung.pdf#page=49>) 所说的基本句之间没有矛盾。这里已把 w 的范围取作全部这种赋值，独立性由此进入模型。

`π(s) ≠ π(t) ⊢ ∀a b∈{真,假} ∃v [C(v) ∧ v(s) = a ∧ v(t) = b]`

<!-- generated -->
取用 [配属决定要对照的事态](#配属决定要对照的事态)、[同一事态在表中只能取一个值](#同一事态在表中只能取一个值)　·　用于 [一个基本命题推不出另一个基本命题](#一个基本命题推不出另一个基本命题)、[两个独立基本句的逻辑积可以为真](#两个独立基本句的逻辑积可以为真)　·　[Lean](Wittgenstein.lean#L47)
<!-- /generated -->

## 真值条件与运算

### 复合句仍由同一行确定
<!-- step:truthFunction -->

[4.431](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=123>) 说命题表达自己的真值条件。[5.3](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=133>) 进一步说明在真值运算的结果上再作运算，所得仍是原来那些基本命题的真值函数。按式子的构造，基本句已经有了 v_w 中的值。再作否定、析取或共同否定，只需把各分句的值交给相应的运算。在整句中逐处投射后求值，便同在表的这一行求值相同。

`∀p w (⟦Π(p)⟧w = ⟦p⟧v_w)`

<!-- generated -->
用于 [用共同否定写出整张表](#用共同否定写出整张表)、[前提的真值根据包含在结论的真值根据中](#前提的真值根据包含在结论的真值根据中)、[用共同否定重写后，原句与所得式互推](#用共同否定重写后原句与所得式互推)、[从一切命题都能推出重言式](#从一切命题都能推出重言式)、[一句有真有假的话须能分开两种可能情形](#一句有真有假的话须能分开两种可能情形)、[两个独立基本句的逻辑积可以为真](#两个独立基本句的逻辑积可以为真)、[给逻辑积另填一个假值仍会多出一行](#给逻辑积另填一个假值仍会多出一行)　·　[Lean](Wittgenstein.lean#L54)
<!-- /generated -->

### 用共同否定写出整张表
<!-- step:commonDenial -->

[5.5–5.51](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=138>) 由共同否定 N 接连产生真值函数。这里用两个位置，p∣q 表示两者都假。给一张非空有限表的全部输入位置和任意一列输出 f，依次分开每项取真和取假的行，逐层以条件合起来。否定 p 可用 p∣p，析取可用 (p∣q)∣(p∣q)，于是整列都能用 N 写出。刚才的投射定理使这套构造对每一实际可取的行都成立。5.501 还谈到用函数规定一批值，这里的有限列举没有涵盖无限的情形。

`输入位置有限、非空且可辨同一 → ∀f ∃t∈N式 ∀w (⟦Π(t)⟧w = f(v_w))`

<!-- generated -->
取用 [复合句仍由同一行确定](#复合句仍由同一行确定)　·　用于 [用共同否定重写后，原句与所得式互推](#用共同否定重写后原句与所得式互推)　·　[Lean](Wittgenstein.lean#L60)
<!-- /generated -->

## 记号所显示的推论关系

### 前提的真值根据包含在结论的真值根据中
<!-- step:includedGrounds -->

[5.11–5.121](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=127>) 将推论系于使各句为真的可能情形。以下用 p 作前提，q 作结论，用 Gᵥ(p) 简记 ⟦p⟧v = 真。真值根据的包含方向依 [1922 年版 5.12](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=128>)。先把合乎配属的每一行实现为实情，再用真值函数等式把推论逐行读回。反过来，任何实情给出的行都合乎配属，查完这些行就够了。

`Π(p) ⊨ Π(q) ↔ ∀v (C(v) → (⟦p⟧v = 真 → ⟦q⟧v = 真))`

<!-- generated -->
取用 [配属决定要对照的事态](#配属决定要对照的事态)、[同一事态在表中只能取一个值](#同一事态在表中只能取一个值)、[复合句仍由同一行确定](#复合句仍由同一行确定)　·　用于 [一个基本命题推不出另一个基本命题](#一个基本命题推不出另一个基本命题)、[几个前提共同的真值根据](#几个前提共同的真值根据)、[互相推出的两句留下相同的真值可能性](#互相推出的两句留下相同的真值可能性)、[从一切命题都能推出重言式](#从一切命题都能推出重言式)、[结论排除的情形已为前提所排除](#结论排除的情形已为前提所排除)　·　[Lean](Wittgenstein.lean#L66)
<!-- /generated -->

### 一个基本命题推不出另一个基本命题
<!-- step:atomicConsequence -->

[5.134–5.135](<https://books.wittgensteinproject.org/pdf/german/Logisch-philosophische%20Abhandlung.pdf#page=64>)把结论分别落在基本命题和事态上。若两个位置所配的事态不同，上文已经给出一行，使 s 真而 t 假。按真值根据的包含判准，推论便不成立。反向是本模型对重复记号的处理。若两处写的是同一事态，C 已要求两处同值。因而式中的相等只及配属结果。

`Π(s) ⊨ Π(t) ↔ π(s) = π(t)　（s、t 为基本句）`

<!-- generated -->
取用 [两个不同事态的成立与不成立可以独立变动](#两个不同事态的成立与不成立可以独立变动)、[前提的真值根据包含在结论的真值根据中](#前提的真值根据包含在结论的真值根据中)　·　[Lean](Wittgenstein.lean#L83)
<!-- /generated -->

### 几个前提共同的真值根据
<!-- step:combinedPremises -->

在 [5.11](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=127>)，维特根斯坦已让前提取复数。将 p、q 合写成 p ∧ q。满足它的行恰是 p 与 q 共同取真的行，所以考察结论 z 时，只须在这些行上查看 z。

`Π(p ∧ q) ⊨ Π(z) ↔ ∀v [(C(v) ∧ Gᵥ(p) ∧ Gᵥ(q)) → Gᵥ(z)]`

<!-- generated -->
取用 [前提的真值根据包含在结论的真值根据中](#前提的真值根据包含在结论的真值根据中)　·　用于 [合取中已肯定的分句](#合取中已肯定的分句)　·　[Lean](Wittgenstein.lean#L95)
<!-- /generated -->

### 合取中已肯定的分句
<!-- step:conjunctAlreadyAffirms -->

[5.1241](<https://books.wittgensteinproject.org/pdf/german/Logisch-philosophische%20Abhandlung.pdf#page=63>)说 p·q 既肯定 p，也肯定 q。让上式中的 z 先取 p，再取 q。使合取为真的每一行都使所取分句为真。把第二个位置换成 ¬q，仍保留对 p 的肯定。

`(Π(p ∧ q) ⊨ Π(p)) ∧ (Π(p ∧ q) ⊨ Π(q))`

<!-- generated -->
取用 [几个前提共同的真值根据](#几个前提共同的真值根据)　·　[Lean](Wittgenstein.lean#L102)
<!-- /generated -->

### 互相推出的两句留下相同的真值可能性
<!-- step:sameColumn -->

[5.14–5.141](<https://books.wittgensteinproject.org/pdf/german/Logisch-philosophische%20Abhandlung.pdf#page=65>)谈到两句互相推出时称它们为同一命题。把包含判准向两个方向各用一次，便得到同样的真值根据。这里用合乎配属的每行都同值来表出这层同一，书写出来的记号仍可有别。

`[(Π(p) ⊨ Π(q)) ∧ (Π(q) ⊨ Π(p))] ↔ ∀v [C(v) → (Gᵥ(p) ↔ Gᵥ(q))]`

<!-- generated -->
取用 [前提的真值根据包含在结论的真值根据中](#前提的真值根据包含在结论的真值根据中)　·　用于 [用共同否定重写后，原句与所得式互推](#用共同否定重写后原句与所得式互推)　·　[Lean](Wittgenstein.lean#L108)
<!-- /generated -->

### 用共同否定重写后，原句与所得式互推
<!-- step:denialEquivalent -->

[5.41](<https://books.wittgensteinproject.org/pdf/german/Logisch-philosophische%20Abhandlung.pdf#page=71>)说同一个真值函数可以由不同方式的真值运算得到。现在把上文的 N 构造用于 p 的输出列。所得 t 在每一个 w 上都给出 p 的值。再由可实现性把这个结果送回每一行，便能使用刚才的双向判准。这样，第 5.5 节写出的共同否定式与原句之间的推论关系也已经确定。

`输入位置有限、非空且可辨同一 ⊢ ∀p ∃t∈N式 [(Π(p) ⊨ Π(t)) ∧ (Π(t) ⊨ Π(p))]`

<!-- generated -->
取用 [同一事态在表中只能取一个值](#同一事态在表中只能取一个值)、[复合句仍由同一行确定](#复合句仍由同一行确定)、[用共同否定写出整张表](#用共同否定写出整张表)、[互相推出的两句留下相同的真值可能性](#互相推出的两句留下相同的真值可能性)　·　[Lean](Wittgenstein.lean#L116)
<!-- /generated -->

### 从一切命题都能推出重言式
<!-- step:followsFromAll -->

[5.142](<https://books.wittgensteinproject.org/pdf/german/Logisch-philosophische%20Abhandlung.pdf#page=65>)说重言式从一切命题推出。它的真值根据已经包含每一行。反向也可由包含关系说明。若任意前提都能推出 q，就取 q ∨ ¬q 作前提。每一行都使这个前提为真，所以也都使 q 为真。这一步为后面用重言式显示推论准备了全称的判准。

`⊨ Π(q) ↔ ∀p (Π(p) ⊨ Π(q))`

<!-- generated -->
取用 [配属决定要对照的事态](#配属决定要对照的事态)、[同一事态在表中只能取一个值](#同一事态在表中只能取一个值)、[复合句仍由同一行确定](#复合句仍由同一行确定)、[前提的真值根据包含在结论的真值根据中](#前提的真值根据包含在结论的真值根据中)　·　[Lean](Wittgenstein.lean#L129)
<!-- /generated -->

### 结论排除的情形已为前提所排除
<!-- step:excludedRows -->

[5.122](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=128>) 说由另一句推出的句子，其意义含在前提的意义中。联系 [4.463](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=125>) 所说命题给实在留下的余地，把意义在这里对可能情形所加的限制用被排除的行表示。由前式取逆否，限制的包含方向便与真值根据的包含方向相反。

`Π(p) ⊨ Π(q) ↔ ∀v (C(v) → (⟦q⟧v = 假 → ⟦p⟧v = 假))`

<!-- generated -->
取用 [前提的真值根据包含在结论的真值根据中](#前提的真值根据包含在结论的真值根据中)　·　用于 [重言式显示这种包含](#重言式显示这种包含)　·　[Lean](Wittgenstein.lean#L141)
<!-- /generated -->

### 重言式显示这种包含
<!-- step:showsByTautology -->

[6.12–6.1221](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=150>) 将两句接成一个无条件为真的句子，借此看出各部分的逻辑性质。¬p ∨ q 仅在 p 真而 q 假时失败。若 q 所排除的行无一例外都已被 p 排除，这个组合就不会失败。由此可以直接检验一个推论，无须新报告世界中发生的一件事。

`⊨ Π(¬p ∨ q) ↔ ∀v (C(v) → (⟦q⟧v = 假 → ⟦p⟧v = 假))`

<!-- generated -->
取用 [结论排除的情形已为前提所排除](#结论排除的情形已为前提所排除)　·　用于 [析取和否定的结合显示所余的一项](#析取和否定的结合显示所余的一项)　·　[Lean](Wittgenstein.lean#L148)
<!-- /generated -->

### 析取和否定的结合显示所余的一项
<!-- step:inferenceInTheSign -->

[5.1311](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=128>) 把两个前提 p ∨ q、¬p 改用共同否定写出。第二句要求 p 假，第一句里的两个 p∣q 于是都取 ¬q 的值，外面再否定便只余 q。把这两个前提合成一句，按 6.1221 另写一个重言式，同一关系便在整张表上显示出来。

`⊨ Π(¬((p ∨ q) ∧ ¬p) ∨ q)`

<!-- generated -->
取用 [重言式显示这种包含](#重言式显示这种包含)　·　[Lean](Wittgenstein.lean#L154)
<!-- /generated -->

## 陈述事实的范围

### 一句有真有假的话须能分开两种可能情形
<!-- step:drawADistinction -->

[4.46–4.462](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=124>) 所说的重言式容许所有情形，矛盾式一个也不容许。回到图的相合与不合，把可真可假记为 B。由配属与真值函数两项结果，一个复合句若要像前面的基本句那样可以比较出真和假，恰须在可实现的行中各有一种取值。

`B(Π(p)) ↔ ∃v u (C(v) ∧ C(u) ∧ ⟦p⟧v = 真 ∧ ⟦p⟧u = 假)`

<!-- generated -->
取用 [配属决定要对照的事态](#配属决定要对照的事态)、[同一事态在表中只能取一个值](#同一事态在表中只能取一个值)、[复合句仍由同一行确定](#复合句仍由同一行确定)　·　用于 [事实的变化与更高者的表达](#事实的变化与更高者的表达)　·　[Lean](Wittgenstein.lean#L161)
<!-- /generated -->

### 事实的变化与更高者的表达
<!-- step:invariantCondition -->

[6.41–6.42](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=161>) 说世界中所发生的一切都是偶然的，命题不能表达更高的东西。[6.432](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=162>) 说世界怎样与更高者全不相干。这里把「全不相干」试写成条件 H 在一切可实现的行上都不变。如果有可真可假的命题表达 H，就可以取出两行，令 H 在其一成立而在另一不成立，违反不变性。这项条件推演只阐明以事实的真假差别来表达所受的限制。H 是用来检验表达可能性的记号，书中没有给伦理价值列真值表。

`(∀v u (C(v) ∧ C(u) → (H(v) ↔ H(u)))) → ¬∃p (B(Π(p)) ∧ ∀v (C(v) → (⟦p⟧v = 真 ↔ H(v))))`

<!-- generated -->
取用 [一句有真有假的话须能分开两种可能情形](#一句有真有假的话须能分开两种可能情形)　·　[Lean](Wittgenstein.lean#L180)
<!-- /generated -->

[6.54](<https://www.gutenberg.org/files/5740/5740-pdf.pdf#page=164>) 又把读者带回书中的这些话本身。借它们获得澄清之后，理解他的人最终认出它们是「unsinnig」。4.4611 则明说逻辑上的两个极端仍属记号系统。前面得到的重言式能在表中逐行写出，不能据此把书末所说的阐明也编成表中的又一列。


## 颜色的排斥与真值表中删去的一行

### 两个独立基本句的逻辑积可以为真
<!-- step:productCanHold -->

[《逻辑哲学论》6.3751 及其括注](<https://books.wittgensteinproject.org/pdf/german/Logisch-philosophische%20Abhandlung.pdf#page=115>)把两句基本命题的逻辑积与同一点同时有两种颜色的陈述并列。在前文的模型里，取两个不同事态，使二者都成立，便得到逻辑积的一个真值根据。因此，按书中的独立性规定，不能直接拿两个独立的基本句来表示这对互斥的颜色陈述。

`π(s) ≠ π(t) ⊢ ∃w G_w(Π(s ∧ t))`

<!-- generated -->
取用 [同一事态在表中只能取一个值](#同一事态在表中只能取一个值)、[两个不同事态的成立与不成立可以独立变动](#两个不同事态的成立与不成立可以独立变动)、[复合句仍由同一行确定](#复合句仍由同一行确定)　·　用于 [给逻辑积另填一个假值仍会多出一行](#给逻辑积另填一个假值仍会多出一行)　·　[Lean](Wittgenstein.lean#L187)
<!-- /generated -->

### 同一位置和时刻的两个颜色陈述
<!-- step:possiblePairs -->

[《论逻辑形式的几点意见》第 168–170 页](<https://www.wittgensteinproject.org/w/index.php/Some_Remarks_on_Logical_Form>)明说不可再分析的程度陈述能够相互排斥，修正了原子命题不能相互排斥的旧见。文章暂且撇开颜色陈述的进一步分析，固定视野位置 P、时刻 T，把 R P T 和 B P T 排成两列。用 c 记录这两列能区分的三类情形，L(R) = (真,假)，L(B) = (假,真)，L(其他) = (假,假)。逐个展开就得到原表所容许的行。

`∃c [L(c) = (a,b)] ↔ ¬(a = 真 ∧ b = 真)`

<!-- generated -->
用于 [同假的一行仍在表内](#同假的一行仍在表内)、[给逻辑积另填一个假值仍会多出一行](#给逻辑积另填一个假值仍会多出一行)　·　[Lean](Wittgenstein.lean#L206)
<!-- /generated -->

### 同假的一行仍在表内
<!-- step:bothAbsent -->

[《论逻辑形式的几点意见》第 170 页](<https://www.wittgensteinproject.org/w/index.php/Some_Remarks_on_Logical_Form>)保留了两个陈述都假的一行。说某处不是 R，还容许它既不是 R 也不是 B。另一方面，两者同真这一行已整个删去。这里的排斥限制了输入的组合。

`(∃c L(c) = (假,假)) ∧ ¬∃c L(c) = (真,真)`

<!-- generated -->
取用 [同一位置和时刻的两个颜色陈述](#同一位置和时刻的两个颜色陈述)　·　[Lean](Wittgenstein.lean#L218)
<!-- /generated -->

### 给逻辑积另填一个假值仍会多出一行
<!-- step:independentRowsTooMany -->

[《论逻辑形式的几点意见》第 170–171 页](<https://www.wittgensteinproject.org/w/index.php/Some_Remarks_on_Logical_Form>)特意写出首行为「真、真、假」的表，指出它多给出了一种可能性。回到前面的独立赋值模型，逻辑积的真例已给出两个同真的输入。无论在第三列填什么，这对输入都找不到相应的 c。这个推导比较两种表的输入范围。作者在篇末还把完整句法规则的确定留给进一步的分析。

`π(s) ≠ π(t) ⊢ ¬∀v [C(v) → ∃c L(c) = (v(s),v(t))]`

<!-- generated -->
取用 [配属决定要对照的事态](#配属决定要对照的事态)、[同一事态在表中只能取一个值](#同一事态在表中只能取一个值)、[复合句仍由同一行确定](#复合句仍由同一行确定)、[两个独立基本句的逻辑积可以为真](#两个独立基本句的逻辑积可以为真)、[同一位置和时刻的两个颜色陈述](#同一位置和时刻的两个颜色陈述)　·　[Lean](Wittgenstein.lean#L223)
<!-- /generated -->

## 《哲学研究》中的彩色方格、名称与描述

[《哲学研究》§46–48](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=42>)把《泰阿泰德》所说的原初要素联系到早期的「对象」，又为那段说明安排了一个适用的语言游戏。现在取编号位置 i，字母列 t，方格颜色图 g。按 §48 排列，表 λ 把 R、G、W、S 依次配给红、绿、白、黑，写 M(t,g) 表示每个位置 i 都有 λ(t(i)) = g(i)。这一记法只检验指定游戏中描述与图的符合。

### 字母重复出现的位置
<!-- step:repeatedSign -->

[《哲学研究》§48](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=45>)按从左到右、从上到下的顺序列出 RRSGGGRWW。第 1、2、7 格都由 R 描述。三个位置可以填同一种颜色。作者说到数四个还是九个时，特意提到字母的种类和逐个出现的字母。下式按原图从一数起，Lean 的索引从零开始。

`M(RRSGGGRWW,g) ⊢ g(1) = 红 ∧ g(2) = 红 ∧ g(7) = 红 ∧ 1 ≠ 2`

<!-- generated -->
[Lean](Wittgenstein.lean#L256)
<!-- /generated -->

### 只描述一格时的 R
<!-- step:oneSquare -->

[《哲学研究》§49](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=47>)先取由一格组成的边界情形。在 A 向 B 描述方格的场合，单说 R 已给出了这一格的完整描述。记忆词义或指示教学时，说 R 可以是在命名，为描述作准备。式中 M 只用于已经在作描述的场合。

`M([R],[x]) ↔ x = 红`

<!-- generated -->
[Lean](Wittgenstein.lean#L260)
<!-- /generated -->

### 按既定配属检查黑格上的 R
<!-- step:errorAtSquare -->

[《哲学研究》§51](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=49>)提到看见黑格却误说 R。按 §48 给定的配属，若整列符合图形，在那一格就会有红等于黑。这个检验以配属已定为限。§51 还要考察在实践中凭什么把这次用法认作出错。

`t(i) = R ∧ g(i) = 黑 ⊢ ¬M(t,g)`

<!-- generated -->
用于 [纠正黑格上的字母](#纠正黑格上的字母)　·　[Lean](Wittgenstein.lean#L264)
<!-- /generated -->

### 一张表的两个查找方向
<!-- step:readWrite -->

[《哲学研究》§53](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=50>)列举表在教学、裁定争执和实际描述中的用法。最后一种用法允许描述者从颜色查到记号，听者再从记号查到颜色。以 ρ 表示从颜色查记号，按 §48 的四个对应逐项核对。

`∀c s [λ(ρ(c)) = c ∧ ρ(λ(s)) = s]`

<!-- generated -->
用于 [逐格从颜色查到整列记号](#逐格从颜色查到整列记号)、[按同一张表从记号再得方格图](#按同一张表从记号再得方格图)　·　[Lean](Wittgenstein.lean#L271)
<!-- /generated -->

### 逐格从颜色查到整列记号
<!-- step:tableInUse -->

[《哲学研究》§53](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=50>)写描述者随身带表，逐一查找图中的要素。任给符合图形的描述，每个字母经表读回颜色再反查就得到原字母。反过来，依图逐格查出的记号再译回，恰好逐格相符。

`M(t,g) ↔ t = (i ↦ ρ(g(i)))`

<!-- generated -->
取用 [一张表的两个查找方向](#一张表的两个查找方向)　·　用于 [按同一张表从记号再得方格图](#按同一张表从记号再得方格图)、[纠正黑格上的字母](#纠正黑格上的字母)、[把记录与方格图逐格核对](#把记录与方格图逐格核对)、[叶上红斑的形状](#叶上红斑的形状)　·　[Lean](Wittgenstein.lean#L275)
<!-- /generated -->

### 按同一张表从记号再得方格图
<!-- step:reconstruct -->

[《哲学研究》§53](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=50>)也写到接受描述的人把词译成彩色方格的形象。若两张图按同一张表与位置次序写成同一列，逐格查回便有同一种颜色。这里所得的唯一性依靠这项具体操作。§48 所说在别的场合把一个方格分为两个长方形，已经换了描述所用的要素。

`M(t,g) ∧ M(t,h) ⊢ g = h`

<!-- generated -->
取用 [一张表的两个查找方向](#一张表的两个查找方向)、[逐格从颜色查到整列记号](#逐格从颜色查到整列记号)　·　[Lean](Wittgenstein.lean#L286)
<!-- /generated -->

### 纠正黑格上的字母
<!-- step:correctedSquare -->

[§§53–54](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=51>)说，表可以用来教人，也可以在游戏中实际查阅。有时规则连写也没有写下来，旁观者却能从参与者纠正口误的举动中认出一次差错。回到 §51 的黑格，取用表裁定的做法。若旧列 t 在第 i 格写了 R，按表改好的整列 u 在这里一定写 S。任取另一列 v，只要同图逐格相符，也只能与 u 相同。式中这一结果用到描述者与核对者共同遵守的查表次序。

`t(i) = R ∧ g(i) = 黑 ⊢ ¬M(t,g) ∧ ∃u (M(u,g) ∧ u(i) = S ∧ ∀v (M(v,g) → v = u))`

<!-- generated -->
取用 [按既定配属检查黑格上的 R](#按既定配属检查黑格上的-r)、[逐格从颜色查到整列记号](#逐格从颜色查到整列记号)　·　[Lean](Wittgenstein.lean#L294)
<!-- /generated -->

## 同一运算的反复应用与数列的续写

### 把运算的结果再当作出发项
<!-- step:repetition -->

[《逻辑哲学论》6.02–6.021](<https://books.wittgensteinproject.org/pdf/german/Logisch-philosophische%20Abhandlung.pdf#page=96>)紧接一般命题形式来写数。沿用一个运算 Ω，x 记作 Ω⁰x，对 Ωⁿx 再作一次 Ω，记作 Ωⁿ⁺¹x。数在这里占着运算指数的位置。把后一段的应用次数 m 逐次展开，就能把前后两段写成一段。Lean 用自然数给写出的次数编号，只重建这些记号的运算法则。

`Ωᵐ(Ωⁿx) = Ωⁿ⁺ᵐx`

<!-- generated -->
用于 [以两次为一组的替换](#以两次为一组的替换)　·　[Lean](Wittgenstein.lean#L305)
<!-- /generated -->

### 以两次为一组的替换
<!-- step:groupsOfTwo -->

[6.24–6.241](<https://books.wittgensteinproject.org/pdf/german/Logisch-philosophische%20Abhandlung.pdf#page=109>)用替换来证 2 × 2 = 4。先把两次 Ω 合作一个运算，再把这一个运算作两次，展开便得到接连四次 Ω。依同一替换法，每添一组，先前的指数加二。这就给出下文写出每隔一个数取一项的记号。

`∀n (Ω²)ⁿx = Ω^(2n)x，故 (Ω²)²x = Ω⁴x`

<!-- generated -->
取用 [把运算的结果再当作出发项](#把运算的结果再当作出发项)　·　用于 [把命令「+2」用于基本数列](#把命令2用于基本数列)　·　[Lean](Wittgenstein.lean#L311)
<!-- /generated -->

### 把命令「+2」用于基本数列
<!-- step:ordinarySeries -->

[《哲学研究》§185](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=128>)回到 §143 学生练习写数的情境。学生已经掌握基本数列，教师教他按「+ n」写下 0、n、2n、3n 等。以取后继作 Ω，接连取两次就是教师在这里要求的「+2」。把前节的替换式用于这项操作，从 0 起作 k 组便得到 2k。这一步是两书合读时所作的计算。

`S(x) = x + 1，(S²)ᵏ0 = 2k`

<!-- generated -->
取用 [以两次为一组的替换](#以两次为一组的替换)　·　用于 [练习所及的每一项](#练习所及的每一项)、[一千后面写下的三项](#一千后面写下的三项)、[从示范到学生自己续写](#从示范到学生自己续写)、[公式所生的差数](#公式所生的差数)、[续写到这一项的成绩](#续写到这一项的成绩)　·　[Lean](Wittgenstein.lean#L320)
<!-- /generated -->

### 练习所及的每一项
<!-- step:practiceRange -->

[§185](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=128>)将练习和抽查限在一千以内。维特根斯坦随后给了一种描述学生做法的说法，加到一千每次加二，接着到两千每次加四，再到三千每次加六，依此类推。以 U 记录这个说法。第 k 次写到 2k 时，只要 k 小于 500，下一次就仍加二。因此在练习所及的范围内，即便逐项检查，两个写法也完全重合。

`U(x) ≔ x + 2(⌊x/1000⌋ + 1)，∀k ≤ 500 (Uᵏ0 = (S²)ᵏ0)`

<!-- generated -->
取用 [把命令「+2」用于基本数列](#把命令2用于基本数列)　·　用于 [一千后面写下的三项](#一千后面写下的三项)、[已有记录所能确定的范围](#已有记录所能确定的范围)、[纠正落在从哪一项到哪一项](#纠正落在从哪一项到哪一项)、[共同的做法与接连更换的解释](#共同的做法与接连更换的解释)　·　[Lean](Wittgenstein.lean#L330)
<!-- /generated -->

### 一千后面写下的三项
<!-- step:continuation -->

[§§185–187](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=128>)写到学生接着写 1004、1008、1012，教师要他在 1000 后面写 1002。由上一步把两个计算都接到 1000，下一项的分歧便能直接算出。学生认为自己照原样继续，教师把他写的当作须纠正的用法。U 记录书中描述这段反应的方式，没有给学生另安一个默想的公式。

`(S²)^501 0 = 1002 ∧ U^501 0 = 1004 ∧ U^502 0 = 1008 ∧ U^503 0 = 1012`

<!-- generated -->
取用 [把命令「+2」用于基本数列](#把命令2用于基本数列)、[练习所及的每一项](#练习所及的每一项)　·　用于 [已有记录所能确定的范围](#已有记录所能确定的范围)、[纠正落在从哪一项到哪一项](#纠正落在从哪一项到哪一项)、[共同的做法与接连更换的解释](#共同的做法与接连更换的解释)、[到一千为止的成功和下一次落笔](#到一千为止的成功和下一次落笔)　·　[Lean](Wittgenstein.lean#L341)
<!-- /generated -->

### 已有记录所能确定的范围
<!-- step:recordLimit -->

[§§201–202](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=138>)说，理解规则见于一次次应用中我们称为遵守和违反规则的做法。§53 逐格查回一张图时，两人用的是同一张表。§185 学生说的「同样继续」，不能只靠复述一千以内的记录来判定。精确到这份记录，可以由前两步证出，仅有记录一致不足以推出下一项相同。

`¬∀f g ((∀k ≤ 500 (fᵏ0 = gᵏ0)) → f^501 0 = g^501 0)`

<!-- generated -->
取用 [练习所及的每一项](#练习所及的每一项)、[一千后面写下的三项](#一千后面写下的三项)　·　[Lean](Wittgenstein.lean#L350)
<!-- /generated -->

## 教习、纠正与遵守规则

### 从示范到学生自己续写
<!-- step:guidedSteps -->

[§§143–145](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=100>)从摹写 0 到 9 说起。教师把相同数位对齐、加重音、画线，学生以后怎样做还要看他的反应。[§208](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=141>)又说到示范、模仿、赞许、制止。用这几节回读 §185，把学生实际写出的数记作 a(k)。若从零起的这一段里，逐步用的是教师所示范的加二，每添一步，学生写的下一项就与两次后继的结果相合。于是整段都能逐项查回。这里 n 记已经检查的步数。§145 特意说，没有一个长度可以划作掌握了这个系统的界线。

`a(0) = 0 ∧ ∀k < n (a(k+1) = S²(a(k))) ⊢ ∀k ≤ n (a(k) = 2k)`

<!-- generated -->
取用 [把命令「+2」用于基本数列](#把命令2用于基本数列)　·　用于 [纠正落在从哪一项到哪一项](#纠正落在从哪一项到哪一项)、[续写到这一项的成绩](#续写到这一项的成绩)　·　[Lean](Wittgenstein.lean#L358)
<!-- /generated -->

### 纠正落在从哪一项到哪一项
<!-- step:placeOfCorrection -->

[§185](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=128>)的教师让学生回看开头。先前的每一步确实都加了二。由练习范围内的符合，取出第 500 项，再照教师的示范推进一次，就得到 1002。学生这时写下的却是 1004。这样即可标明这一次要他改在哪里。原文写到旧的解说和示例在这里也帮不上忙，学生仍认为自己照原样继续。

`a(k) ≔ Uᵏ0，(∀k < 500 (a(k+1) = S²(a(k)))) ∧ S²(a(500)) = 1002 ∧ a(501) ≠ S²(a(500))`

<!-- generated -->
取用 [练习所及的每一项](#练习所及的每一项)、[一千后面写下的三项](#一千后面写下的三项)、[从示范到学生自己续写](#从示范到学生自己续写)　·　用于 [到一千为止的成功和下一次落笔](#到一千为止的成功和下一次落笔)　·　[Lean](Wittgenstein.lean#L369)
<!-- /generated -->

### 共同的做法与接连更换的解释
<!-- step:interpretations -->

[§§199–202](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=138>)说规则的把握显在每次应用中的遵守与违反。这里用刚才的记录检查 §201 所说「使之相合」的一种做法。令 L(y) 表示有一种写法能保存全部旧记录又续写 y。照教师的写法能得 L(1002)，换用 U 也能得 L(1004)。单凭 L 来处理这次纠正，教师所要改去的也会被保留下来。§201 的悖论说到任一做法都可被解释成相合或相冲突，计算只取 §185 里这两个数值。[§206](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=140>)和[§§240–242](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=150>)把理解命令所凭的共同活动方式，连到人们在定义与判断上的一致。教师和学生原来已经一道做过许多次练习，后来「同样继续」这句话又须在他们实际写出的数和纠正的举动中看。

`L(y) ≔ ∃f ((∀k ≤ 500 (fᵏ0 = (S²)ᵏ0)) ∧ f^501 0 = y)，L(1002) ∧ L(1004) ∧ 1002 ≠ 1004`

<!-- generated -->
取用 [练习所及的每一项](#练习所及的每一项)、[一千后面写下的三项](#一千后面写下的三项)　·　[Lean](Wittgenstein.lean#L385)
<!-- /generated -->

## 感觉词、日记与核对的做法

[§§243–244](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=151>)允许旁听者逐渐译懂伴随行动的独白。接着所说的私人语言有更强的规定，别的人根本不能懂那些只指说话者自己能知道的感觉的词。维特根斯坦先写孩子受伤后哭叫，大人教给他感叹词，后来又教他句子。这样的言语可以接替哭叫，成为新的疼痛表现。[§§256–257](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=156>)从这里转到撇开一切自然表现之后单给感觉命名的做法。通常能给疼痛取名，已有「疼痛」的语法给这个名称留出位置。

### 孩子学会的一种新的疼痛表现
<!-- step:cryAndWords -->

[§244](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=151>)在这里明说这是一种可能的学法。记孩子新学的言语为 w。N 记言语和自然表现相联，E 记在疼痛时作一种表现，D 记描述哭叫。成人教的感叹词和句子在此接替哭叫，这一用法仍然是疼痛的表现。把[§256](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=156>)的说法用于这里，旁人也可能学懂这种用法 U。按 §243 对「私人」的限定，若它是私人的，旁人就根本不能懂。式中 U 保留这种可能性。

`N(w)，E(w)，¬D(w)，N(w) → U(w)，私人(w) → ¬U(w) ⊢ E(w) ∧ ¬D(w) ∧ U(w) ∧ ¬私人(w)`

<!-- generated -->
用于 [不凭判准重认时仍使用同一个说法](#不凭判准重认时仍使用同一个说法)、[以自然声音和手势代替一来一答](#以自然声音和手势代替一来一答)　·　[Lean](Wittgenstein.lean#L392)
<!-- /generated -->

### 给牙痛取名所需的位置
<!-- step:preparedUse -->

[§257](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=156>)暂且设想连呻吟、皱眉这些表现也没有，一个极聪明的孩子却自己发明了名称。这里孩子用这名称无法让人明白。作者随后说，谈到一个词已经是疼痛的名称，语言中就得有相应的准备，疼痛一词的语法标出了它能放进去的位置。令 F 记发明名称，U₁ 记能用它让人明白，M 记「已给疼痛命名」在此有意义，G 记语法已准备出位置。下式把 §257 许下的发明和谈得上命名所需的条件分别保留。

`F(w)，¬U₁(w)，∀x [M(x) → G(x)] ⊢ ¬∀x [F(x) → U₁(x)] ∧ (M(w) → G(w))`

<!-- generated -->
用于 [给疼痛命名时已经准备好的东西](#给疼痛命名时已经准备好的东西)　·　[Lean](Wittgenstein.lean#L398)
<!-- /generated -->

### 别人知道我痛与别人拿不准
<!-- step:othersCanKnow -->

[§246](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=152>)说，按「知道」平常的用法，别人很常知道我痛。取这些场合中的一次，s 是痛者，a 是知道他痛的人，K(a,s) 记此项知道。下式只排除凡知道 s 痛的只能是 s。另以 D(a,s) 记在这里谈 a 拿不准 s 是否痛有意义。别人有这样的怀疑说得通，套到自己正感到的痛上则没有这样的用法。「拿不准」有意义并未说 a 这一次的确拿不准。

`a≠s，K(a,s)，D(a,s)，¬D(s,s) ⊢ ¬∀b [K(b,s) → b=s] ∧ ∃b [D(b,s) ∧ ¬D(s,s)]`

<!-- generated -->
用于 [说已经懂得这个词以后](#说已经懂得这个词以后)　·　[Lean](Wittgenstein.lean#L403)
<!-- /generated -->

### 在同一处痛和是同一个痛
<!-- step:placeShared -->

[§253](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=154>)举连体双胞胎的情形，允许两人在同一处痛，连部位都可以是同一个。取这一可能情形，x、y 是两人，l 是痛处。只凭 l 便不能唯一指定是谁痛。作者又说，着重说「这个」给不出同一判准。下式只核对位置在例中能决定的范围，两人的痛在某种说法下算不算相同，仍留给所用的判准。

`x≠y，A(x,l)，A(y,l) ⊢ ¬∃f ∀p q [A(p,q) → f(q)=p]`

<!-- generated -->
用于 [我在手上感到痛](#我在手上感到痛)　·　[Lean](Wittgenstein.lean#L408)
<!-- /generated -->

### 日记里重写 E
<!-- step:diaryCheck -->

[§258](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=157>)在写 E 时集中注意于感觉，以便日后正确地记得它们的联系。后来记得对，还须能说清这里怎样算对。令 S(t) 表示这一次在日历上写 E 显得对，C(t) 表示这一次写得对。若凡显得对的便都算对，就没有一次能在显得对的同时被算作写错。倒过来，只要有一次这样的纠正，便已经打破了这一规定。§202 说到以为自己在遵守规则，§185 的学生便有这种反应。下式把这种纠正所占的位置标出来。§258 结尾的判断是，沿用日记里的办法，连这里所谓「对」也无从谈起。

`(∀t (S(t) → C(t))) ↔ ¬∃t (S(t) ∧ ¬C(t))`

<!-- generated -->
用于 [把记录与方格图逐格核对](#把记录与方格图逐格核对)、[以为懂了而仍能指明错误](#以为懂了而仍能指明错误)、[借 E 报告血压上升](#借-e-报告血压上升)、[感受过疼痛这一条件](#感受过疼痛这一条件)　·　[Lean](Wittgenstein.lean#L414)
<!-- /generated -->

### 复查记忆所用的表
<!-- step:copiesOfTable -->

[§265](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=159>)让人回想列车时刻表的页影以核对所记得的发车时间。页影还须能够核对。拿同一份晨报的若干副本来验证报道，就会一再得到同一个说法。可用 §53 的表写清这种重复所能做到的事。以 m 记所抄的那份表，u 记待核对的译法。只要至少有一份副本且每份都照录 m，那么逐一比对所有副本与只查 m 一次所能查出的差错恰好相同。若拿 m 自身作为待核对的一项，连一处差错也查不出。至于另外给定的表怎样纠正一次读错，黑格上的 R 已经算过。这里仅取副本一例，并未把一切回忆都看作同一记录的副本。

`J 非空，∀j i (mⱼ(i) = m(i)) ⊢ ((∃j i (mⱼ(i) ≠ u(i))) ↔ ∃i (m(i) ≠ u(i))) ∧ ¬∃j i (mⱼ(i) ≠ m(i))`

<!-- generated -->
用于 [把记录与方格图逐格核对](#把记录与方格图逐格核对)　·　[Lean](Wittgenstein.lean#L421)
<!-- /generated -->

### 把记录与方格图逐格核对
<!-- step:checkAgainstChart -->

把[§265 的副本](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=159>)用回[§§51–53 的方格描述](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=50>)。现在照录的是写好的字母列 t。哪一格都能从副本中查到原样的字母。再拿图 g 按表逐格查，若 t 与由图查出的整列不同，必有一格，所有副本都写得一样，读回的颜色却和图上不同。黑格误写 R 正有这个位置。沿用[§258](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=157>)一节列出可纠正之处的办法。左式在副本都相合的地方查字母读回的颜色，右式则从图中查得每一格应写的字母，逐一同副本比对。由表的两个查找方向与前一步关于副本的推论，查出至少一处差错的条件相同。日记中的 E 并没有给出这样的图和表。

`J 非空，∀j i (tⱼ(i)=t(i)) ⊢ (∃i ((∀j tⱼ(i)=t(i)) ∧ λ(t(i)) ≠ g(i))) ↔ ∃j i (tⱼ(i) ≠ ρ(g(i)))`

<!-- generated -->
取用 [逐格从颜色查到整列记号](#逐格从颜色查到整列记号)、[日记里重写 E](#日记里重写-e)、[复查记忆所用的表](#复查记忆所用的表)　·　[Lean](Wittgenstein.lean#L433)
<!-- /generated -->

### 以为懂了而仍能指明错误
<!-- step:apparentUnderstanding -->

[§269](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=161>)列举行为中的判准。其中有一种场合，使用者觉得懂了，给这个词配上了一个意思，却用错了。若能指出这样的 t，便可以把[§258](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=157>)日记一段的形式用回来。S 指觉得懂了，C 指按所说的判准正确理解。这里的错误一经指出，凡觉得懂就算懂的说法便不能维持。

`∃t (S(t) ∧ ¬C(t)) ⊢ ¬∀t (S(t) → C(t))`

<!-- generated -->
取用 [日记里重写 E](#日记里重写-e)　·　用于 [疼痛表现和有痛无痛](#疼痛表现和有痛无痛)、[觉得懂了与用错的场合](#觉得懂了与用错的场合)、[把一种感觉错当另一种](#把一种感觉错当另一种)、[「现在我会接下去了」](#现在我会接下去了)、[旁观者怎样叙述这次量度](#旁观者怎样叙述这次量度)、[想说话时已经学会的事](#想说话时已经学会的事)　·　[Lean](Wittgenstein.lean#L452)
<!-- /generated -->

### 借 E 报告血压上升
<!-- step:pressureUse -->

[§270](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=161>)给这个记号安排了用途。凡有那种感觉，压力计就指示血压上升。以后凭这种感觉，便能不看仪器就报告血压正在上升。以 E(t) 记在 t 时凭这种感觉写下 E，以 B(t) 记压力计在同一时刻指示血压上升。沿用前面核对日记的办法，若有一次写下 E 而当时血压并未上升，就能指出哪次报告有误。按书中所说，每次都相符。现在把这些场合按所谓认对了感觉或认错了感觉作任意划分 J。即便把它们全归到认错的一类，仍找不到一次有误的报告。维特根斯坦由此说明，在这种用法中，假定的辨认错误对报告血压毫无影响。

`∀t (E(t) → B(t)) ⊢ ∀J (¬∃t (E(t) ∧ J(t) ∧ ¬B(t))) ∧ (¬∃t (E(t) ∧ ¬J(t) ∧ ¬B(t)))`

<!-- generated -->
取用 [日记里重写 E](#日记里重写-e)　·　用于 [将甲虫一节的约去用回压力计](#将甲虫一节的约去用回压力计)　·　[Lean](Wittgenstein.lean#L456)
<!-- /generated -->

### 甲虫的盒子
<!-- step:boxCancellation -->

[§293](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=170>)让每人只有自己的盒子可看。里面的东西可以各不相同，可以变，甚至可以空着。维特根斯坦说，若「甲虫」一词还有用法，盒中物便能从游戏里约去。以下把「约去」的意思写清。固定活动 m，用 b 列出各盒内容并容许空盒，P(m,b) 记所考察的一项用法条件。若换哪一列都不改变这项条件，就可把各盒都留空所得的条件写作 Q(m)。反过来，写成这样的 Q 便与盒中物的更换无关。这一等价式解释原文从任意变换到省去对象这一步。允许这些变换是 §293 所描述的游戏的特点。

`(∀m b c (P(m,b) ↔ P(m,c))) ↔ ∃Q ∀m b (P(m,b) ↔ Q(m))`

<!-- generated -->
用于 [将甲虫一节的约去用回压力计](#将甲虫一节的约去用回压力计)　·　[Lean](Wittgenstein.lean#L467)
<!-- /generated -->

### 将甲虫一节的约去用回压力计
<!-- step:unchangedReport -->

[§270](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=161>)把辨认一再出错的设想比作一枚没有接上机器的旋钮。[§293](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=169>)把更换盒中物、甚至盒子空着的情况都算进去。沿用上一步的写法，考察压力计例子中是否有一次 E 报错。让每种安排 b 都给出一种对辨认是否正确的划分 Jᵦ。即使不断改变这个划分，落入 Jᵦ 一侧而报告出错的场合仍然不存在。这里用 §270 的相合条件说明这个结果，再用 §293 的等价式把安排 b 从这个判断中约去，所约去的范围限于此项判断。

`P(t,b) ≔ E(t) ∧ Jᵦ(t) ∧ ¬B(t)，∀t [E(t) → B(t)] ⊢ ∃Q [(∀t b (P(t,b) ↔ Q(t))) ∧ ¬∃t Q(t)]`

<!-- generated -->
取用 [借 E 报告血压上升](#借-e-报告血压上升)、[甲虫的盒子](#甲虫的盒子)　·　[Lean](Wittgenstein.lean#L474)
<!-- /generated -->

## 谁痛和痛在何处

### 活人和玩偶
<!-- step:ordinarySubject -->

[§§281–282](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=164>)先限定通常能说有感觉的对象是活人或行为与之相似者，随即说和玩偶游戏时也会说玩偶痛，把后面这种用法称作次生的。以 O 记在通常用法中能这样说，L 记活人或与其行为相似者，S 记游戏中的用法。在玩偶作为无生命的物件而不具 L 的场合，两种用法的范围已有区别。式子谈的是话用在什么对象上。

`∀x (O(x) → L(x))，S(d)，¬L(d) ⊢ S(d) ∧ ¬O(d) ∧ ¬∀x (S(x) → O(x))`

<!-- generated -->
[Lean](Wittgenstein.lean#L483)
<!-- /generated -->

### 我在手上感到痛
<!-- step:expressingPerson -->

[§286](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=167>)写到手痛时，安慰是给受苦者的，人们看着他的眼睛。[§302](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=172>)再分开从手到臂的部位变化与从自己的痛想到别人的痛。以 (s,l) 记人和部位。改变第二项，仍由 s 感到痛。若要说到另一人 a 所感到的痛，就算想到的是 a 身上同一处，也得改变第一项。这个结论在 §253 所举二人痛处重合的情形下仍然成立。

`x≠y，A(x,l)，A(y,l) ⊢ (¬∃f ∀p q [A(p,q) → f(q)=p]) ∧ ∀k ((x,k)≠(y,l))`

<!-- generated -->
取用 [在同一处痛和是同一个痛](#在同一处痛和是同一个痛)　·　[Lean](Wittgenstein.lean#L488)
<!-- /generated -->

### 疼痛表现和有痛无痛
<!-- step:feigning -->

[§250](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=153>)说也许能教狗在某种场合像痛时那样叫而其实不痛，但是真正装痛还缺适当的情境。[§304](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=173>)明说，有痛的疼痛表现与无痛的疼痛表现区别很大。只在 §250 所设可能情形中，记狗所学的叫为表现 E，痛为 P，适当情境为 S，装痛为 H。它给出了一个带表现而无痛的位置，由此还不能判为装痛。盒中物可从前面特定的用法约去，疼痛表现本身仍留下 §304 所说的分别。

`E(t)，¬P(t)，¬S(t)，H(t) → S(t) ⊢ ¬∀u [E(u) → P(u)] ∧ ¬H(t)`

<!-- generated -->
取用 [以为懂了而仍能指明错误](#以为懂了而仍能指明错误)　·　[Lean](Wittgenstein.lean#L493)
<!-- /generated -->

## 说痛、应答和指给人看

### 词义说明以后的使用
<!-- step:understandingInUse -->

[§288](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=167>)从身体僵成石头、疼痛仍在继续的设想，转到日常听见「我不知道我现在这是不是疼痛」的情形。我们会想到说话者还不懂德语里这个词。维特根斯坦举了用手势和用针刺的解释方法。听者可能懂对了，懂错了，或根本没懂。他怎么懂的，往后在使用中会显出来。

[§288 续段](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=168>)的三种情形以 u、v 为下标，M 记对词义说明的领会，G 记足以看出他怎样领会的用法表现。在表现已经能看出领会结果的范围，G 的同一保证 M 同一。取领会相异的两种情形，便知这些表现也须有别。这里没有规定看哪一个动作即可判断。

`M∈{懂对，懂错，未懂}，∀i j (G(i)=G(j) → M(i)=M(j))，M(u)≠M(v) ⊢ G(u)≠G(v)`

<!-- generated -->
用于 [觉得懂了与用错的场合](#觉得懂了与用错的场合)　·　[Lean](Wittgenstein.lean#L502)
<!-- /generated -->

### 觉得懂了与用错的场合
<!-- step:mistakenUse -->

[§269](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=161>)列过觉得懂而用错的情形。把上式用于这个词已有这种用法证据的场合。以 u 记这个场合，v 取懂对的一种可能，S 记自以为懂。于是 u 既给出了推翻「凡自以为懂就算懂」所需的实例，又可借助使用上的区别指明领会不同的地方。

`沿上述 G 与 M 的关系，S(u)，M(u)=懂错，M(v)=懂对 ⊢ G(u)≠G(v) ∧ ¬∀i [S(i) → M(i)=懂对]`

<!-- generated -->
取用 [以为懂了而仍能指明错误](#以为懂了而仍能指明错误)、[词义说明以后的使用](#词义说明以后的使用)　·　[Lean](Wittgenstein.lean#L506)
<!-- /generated -->

### 说已经懂得这个词以后
<!-- step:questionOfUse -->

[§288](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=168>)接着让说话者特意说自己知道「痛」是什么意思，拿不准的是现在这个感觉算不算痛。听者此刻只好摇头，对这种反应无从接续。前面[§246](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=152>)已经说过，在平常用法里，旁人对我是否痛可以有疑，这里的说法却难以安放。

沿用前文的 D、K。以 U 记自己现在是否痛的疑语在这一游戏中有用处。若有这样的用处，便可以说这项怀疑有意义。式中保留另一人处的可能，也只在这里的游戏中排除 U。

`a≠s，K(a,s)，D(a,s)，¬D(s,s)，U → D(s,s) ⊢ (∃b D(b,s)) ∧ ¬U`

<!-- generated -->
取用 [别人知道我痛与别人拿不准](#别人知道我痛与别人拿不准)　·　[Lean](Wittgenstein.lean#L514)
<!-- /generated -->

### 去掉疼痛表现以后所需的同一判准
<!-- step:identityAfterRemoval -->

[§288 末段](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=168>)又指出，倘若在思想中把感觉的表现和人的举止一并去掉，就需要为所说的感觉另找同一性的判准，那时也就有了弄错的可能。记这种撤去平常游戏的设想为 A，需要判准为 C，可能出错为 M。这是维特根斯坦对自己所受诱惑的说明。将第一句和末句连起来，并没有给前一段的谈话添加一个判断步骤。

`A → C，A ∧ C → M ⊢ A → C ∧ M`

<!-- generated -->
用于 [把一种感觉错当另一种](#把一种感觉错当另一种)　·　[Lean](Wittgenstein.lean#L521)
<!-- /generated -->

### 不凭判准重认时仍使用同一个说法
<!-- step:expressionBegins -->

[§289](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=168>)说不经辩明地使用一个词不等于用得不当。[§290](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=169>)随即说，我并不凭判准来辨认我的感觉，我使用同一个表达，语言游戏从这里开始。沿[§244](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=151>)已经写出的学法，在接替叫喊的说法 w 上取 §290 这次使用。记用同一表达为 S，凭判准辨认为 I，语言游戏从这里开始为 B。这次使用能表达疼痛，旁人也可理解它。以此为例足以看出，表达痛的每次使用都先经凭判准的辨认这一要求在此行不通。

`依前文替代叫喊的用法，S(w)，¬I(w)，S(w) → B(w) ⊢ B(w) ∧ E(w) ∧ 可理解(w) ∧ ¬∀v [E(v) → I(v)]`

<!-- generated -->
取用 [孩子学会的一种新的疼痛表现](#孩子学会的一种新的疼痛表现)　·　[Lean](Wittgenstein.lean#L526)
<!-- /generated -->

### 以自然声音和手势代替一来一答
<!-- step:answerInGestures -->

[§310](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=175>)写一人说自己痛，听者可能相信、不信、起疑。他取「不会那么厉害吧」作回答，让我们把两句话都换成自然的声音和手势。在这段替换中，痛者的发声和听者的回应各有自己的位置。本文把发声或说话在这次交谈中所起的作用记为 f，把听者的反应记为 g。仅就能按维特根斯坦所说替换两句话的情形写式。w、r 为两句话，n、m 为相应的声音和手势。

先依 §244 认出 w 在这里接替的表现，再分别作 §310 所说的两处替换。凡只取决于这一表现和回应的判断，都可以在换过以后保留。要由答话推知听者还相信在表现后面有什么，已经超出这里所记录的两项。

`依 §244，f(w)=f(n)，g(r)=g(m) ⊢ E(w) ∧ ∀J [J(f(w),g(r)) ↔ J(f(n),g(m))]`

<!-- generated -->
取用 [孩子学会的一种新的疼痛表现](#孩子学会的一种新的疼痛表现)　·　[Lean](Wittgenstein.lean#L536)
<!-- /generated -->

### 只凭私下演示所缺的辨认
<!-- step:privateShowing -->

[§311](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=175>)把指给人看断牙，和想在私下向自己演示疼痛，放在一处考察。后一种演示连实际引出疼痛都用不着。想象时略微皱脸就够了。维特根斯坦问的是，在演示以前怎样知道要向自己演示什么。他说这种私下演示是一种幻觉。下式按本篇对这一问法的理解，写出其中涉及的次序。在这里以 C 记能够照着意图做这种演示，K 记事先知道所要演示的是什么。若把 K 的首次取得归给这个演示本身，就得在尚无 K 时已经能够 C。

`C → K ⊢ ¬(¬K ∧ C)`

<!-- generated -->
用于 [给疼痛命名时已经准备好的东西](#给疼痛命名时已经准备好的东西)、[只看棋局的末着](#只看棋局的末着)、[打算用这种句式和会说德语](#打算用这种句式和会说德语)　·　[Lean](Wittgenstein.lean#L545)
<!-- /generated -->

### 叶面引起疼痛的斑点
<!-- step:patches -->

[§312](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=176>)先用看见牙齿时的视觉感觉同痛觉相较，随后让周遭石头、植物的表面有些地方一碰就使皮肤痛。叶上的疼痛斑也可像红斑一样指出。维特根斯坦还设想，察看这些斑的形状对判断事物的重要性质有用。

把叶面各处在这种接触中引起疼痛的范围记为 P。现限于能按 P 指出斑点的场合，故指出的范围 M 与 P 逐处相符。形状 F 取决于这个范围，I 表示由形状进行的一项推断。对同一叶面，按接触所得或按所指范围去作这项推断，结果相同。具体推断哪项性质，原文没有指定。[§313](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=176>)就从这里接回日常所谓指给人看。

`∀x [M(x) ↔ P(x)] ⊢ F(M)=F(P) ∧ [I(F(M)) ↔ I(F(P))]`

<!-- generated -->
用于 [叶上红斑的形状](#叶上红斑的形状)　·　[Lean](Wittgenstein.lean#L548)
<!-- /generated -->

## 当下的感觉与指示

### 把一种感觉错当另一种
<!-- step:errorInTheSupposition -->

[§288 末段](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=168>)的「可能弄错」可以写得更确切些。t 只遍及撤去日常表现之后所设想的辨认情形。A 是这种撤去，C 记需要同一性判准。若把感觉认作某物 T(t)，却认错了 ¬R(t)，这就是所说的可能之一。仍用[§258](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=157>)查「看起来对就算对」的式子来检查这项辨认。此处代入的是设想中可能的误认，故结论也只在这个范围内。维特根斯坦在[§290](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=169>)接着写自己使用同一种表达时语言游戏才开始。

`A → C，A ∧ C → ∃t [T(t) ∧ ¬R(t)] ⊢ A → C ∧ ¬∀t [T(t) → R(t)]`

<!-- generated -->
取用 [以为懂了而仍能指明错误](#以为懂了而仍能指明错误)、[去掉疼痛表现以后所需的同一判准](#去掉疼痛表现以后所需的同一判准)　·　[Lean](Wittgenstein.lean#L555)
<!-- /generated -->

### 给疼痛命名时已经准备好的东西
<!-- step:showingAndNaming -->

[§257](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=156>)说到孩子发明名字，所准备的 G 是「痛」的语法，它指明新词所占的位置。[§258](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=157>)随即让写日记者集中注意，仿佛在内心指出感觉。依[§311](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=175>)前文对这种演示的读法，照意图演示 C 还要求事先知道演示什么 K。就把这样的演示用来命名 M 的打算合读这三节，分别写清两处所需的准备。下式的两个否定各自限于原来的活动。

`依命名段 F(w)，¬U₁(w)，∀x [M(x) → G(x)]，C → K ⊢ (M(w) ∧ C → G(w) ∧ K) ∧ ¬(¬G(w) ∧ M(w)) ∧ ¬(¬K ∧ C)`

<!-- generated -->
取用 [给牙痛取名所需的位置](#给牙痛取名所需的位置)、[只凭私下演示所缺的辨认](#只凭私下演示所缺的辨认)　·　[Lean](Wittgenstein.lean#L563)
<!-- /generated -->

### 叶上红斑的形状
<!-- step:redPatch -->

[§312](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=176>)取现实中叶面的红斑来说明设想中的疼痛斑。对红斑一端，可以把[§53](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=50>)的查表法用到这里。以下是合读时所作的记录。限于所见各处的色彩可用前表记下，t 是符合叶面颜色 g 的记录。用表反查，写 R 处恰是红处。再用前面斑形一段对任意标记范围所作的推导，得按 R 圈出的形状与按红色圈出的形状一致。F 取范围的形状，I 表示一项仅依该形状作的判断。

`M(t,g) ⊢ F({i ∣ t(i)=R})=F({i ∣ g(i)=红}) ∧ [I(F({i ∣ t(i)=R})) ↔ I(F({i ∣ g(i)=红}))]`

<!-- generated -->
取用 [逐格从颜色查到整列记号](#逐格从颜色查到整列记号)、[叶面引起疼痛的斑点](#叶面引起疼痛的斑点)　·　[Lean](Wittgenstein.lean#L571)
<!-- /generated -->

### 感受过疼痛这一条件
<!-- step:conditionOnImagining -->

[§314](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=176>)把盯着眼下的头痛以求澄清感觉的哲学问题称作根本的误解。[§315](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=176>)先问从未感到疼痛的人能否懂「痛」这个词，接着引出一句关于想象的话。就这句被引来审查的话，I(p) 记能想象疼痛，E(p) 记曾感到过疼痛。把曾有之感列为想象的必要条件，等于排除能想象而从未感到的人。原文问这句话如何判定真伪。下式仅沿用日记段落从全称式转到排除反例的证明，I 仍指想象。

`[∀p (I(p) → E(p))] ↔ ¬∃p [I(p) ∧ ¬E(p)]`

<!-- generated -->
取用 [日记里重写 E](#日记里重写-e)　·　[Lean](Wittgenstein.lean#L581)
<!-- /generated -->

## 思想的表述与数列的续写

### 只看棋局的末着
<!-- step:lastMove -->

[§316](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=177>)重述观察自己的思想活动以求「思」的意义的做法，随即说这个概念的用法和这种做法所假定的不符。他举出不懂象棋而细看最后一步以求懂得「将死」的意思。依[§31](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=32>)所举已会下棋、只待指出王的形状的例子，K 指已有的棋艺，允许从观看中学会。§31 说只有位置已经准备好了，指出王才教得会人使用它。用 R 记单凭所指的那一步辨明「将死」的用法。这里把 §31 的「位置已经准备好」用于 §316 的棋喻，取作 R → K，再代入「不懂棋」。演示一节的证明只在排除缺少准备这一处复用。

`R → K，¬K ⊢ ¬R`

<!-- generated -->
取用 [只凭私下演示所缺的辨认](#只凭私下演示所缺的辨认)　·　[Lean](Wittgenstein.lean#L585)
<!-- /generated -->

### 公式所生的差数
<!-- step:nextDifference -->

[§317–319](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=177>)从叫声和句子说到平常思考着说话、思想一闪而过以及寥寥几笔的记录。[§320](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=178>)以代数式和从它展开的数列说明闪现的思想同说出的思想可以有的关系。[§151](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=104>)已有同一个数列的两种继续办法。A 写到 19 时，B 可以试用公式 aₖ=k²+k−1。B 也可以从 1、5、11、19、29 求出差数 4、6、8、10。

以下用 n 从 0 起数位置，A(n)=aₙ₊₁。用前文每回进二的运算 T，T 的 n+2 次迭代从零起给出 2(n+2)。展开公式，恰得这个差数。此处的迭代沿用[《逻辑哲学论》6.241](<https://books.wittgensteinproject.org/pdf/german/Logisch-philosophische%20Abhandlung.pdf#page=109>)的运算写法。

`A(n)=(n+1)(n+2)−1，T(x)=x+2 ⊢ ∀n [A(n+1)=A(n)+Tⁿ⁺²(0)]`

<!-- generated -->
取用 [把命令「+2」用于基本数列](#把命令2用于基本数列)　·　用于 [从第五项算到第十项](#从第五项算到第十项)　·　[Lean](Wittgenstein.lean#L591)
<!-- /generated -->

### 从第五项算到第十项
<!-- step:throughTen -->

取[§151](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=104>)所列四项差数。为同写出的公式逐项对读，这里让差数每次再加二，由 1 起逐项累加。初项与公式相符，每一回所加又恰是公式所给的差，故从两种写法可得到相同的各项。第五项 29 是原文用来印证猜想的数。[§320](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=178>)另举从一到十给自变元取值的计算。这里用刚才的式子做这次计算，第十项为 109。这两个数列写法的全程相合用到了所取的差数继续法。

`D(0)=1，D(n+1)=D(n)+Tⁿ⁺²(0) ⊢ (∀n D(n)=A(n)) ∧ D(4)=29 ∧ D(9)=109`

<!-- generated -->
取用 [公式所生的差数](#公式所生的差数)　·　[Lean](Wittgenstein.lean#L603)
<!-- /generated -->

### 「现在我会接下去了」
<!-- step:seemingToGoOn -->

[§321–322](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=178>)区分了问「突然懂得」的意思、寻找懂得的迹象、描述心理上的伴随现象，又追到比较这些经历时所据的同一性判准。[§323](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=179>)写「现在我会接下去了」可以是感叹，也设想一再觉得豁然开朗却从来不能用行动印证。令 S 记这种自觉，J 记实际做出来。按这个设想，取出一次 S 即得前面检验表面领会时所用的例证。这里只用反复发生所含的至少一次。原文另有遭遇意外干扰的情形，所说的意外还须能独立指明。

`∃i S(i)，∀i [S(i) → ¬J(i)] ⊢ ¬∀i [S(i) → J(i)]`

<!-- generated -->
取用 [以为懂了而仍能指明错误](#以为懂了而仍能指明错误)　·　[Lean](Wittgenstein.lean#L613)
<!-- /generated -->

## 续写的成功、确信与所举的理由

### 续写到这一项的成绩
<!-- step:successfulRun -->

[§324](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=179>)紧接着上节反复出现的感叹，谈能往下写的确信以及实际的成功。把[§185](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=128>)的加二练习拿来具体标出所说的成功。若从零写起，到第 n 步每次都按教师的加二继续，先前逐项求值的证明给出这一次实际写到的数，也给出它和教师从零迭代所得数的相等。这里从零开始计步。

`a₀=0，∀k<n aₖ₊₁=T(aₖ) ⊢ aₙ=2n ∧ aₙ=Tⁿ(0)`

<!-- generated -->
取用 [把命令「+2」用于基本数列](#把命令2用于基本数列)、[从示范到学生自己续写](#从示范到学生自己续写)　·　用于 [到一千为止的成功和下一次落笔](#到一千为止的成功和下一次落笔)　·　[Lean](Wittgenstein.lean#L620)
<!-- /generated -->

### 到一千为止的成功和下一次落笔
<!-- step:extentOfSuccess -->

用[§185](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=128>)中学生的记录 U 代入。取先前找出的纠正位置，就可以把上段的计算逐次做到五百步。学生下一次已写下 1004。由此标出的界限关乎这个练习的成绩。[§324](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=179>)同时说到这种确信也用不着我们给出理由，不能把这次计算当成学生在说自己会做以前实际进行的推理。

`⊢ (∀k≤500 Uᵏ(0)=2k) ∧ U⁵⁰¹(0)≠2·501`

<!-- generated -->
取用 [一千后面写下的三项](#一千后面写下的三项)、[纠正落在从哪一项到哪一项](#纠正落在从哪一项到哪一项)、[续写到这一项的成绩](#续写到这一项的成绩)　·　[Lean](Wittgenstein.lean#L626)
<!-- /generated -->

### 从以往灼伤说到这一次
<!-- step:flameInference -->

[§325](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=180>)把「根据归纳」放到火焰的例子里。若把这话读成正在作一项推论，原文说出的两项是以往每次都被烧伤 P 和这次也将如此 B。把其中的「所以」保留作所试读法的推移 P→B，便有下式。以往经验是不是确信的原因，维特根斯坦接着要看研究这种现象所用的假说和自然律系统。这个读法没有给 P→B 另作证明。

`P，P → B ⊢ B ∧ ¬(P ∧ ¬B)`

<!-- generated -->
[Lean](Wittgenstein.lean#L636)
<!-- /generated -->

### 理由在这里到头
<!-- step:endOfReasons -->

[§326](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=180>)写期待与意外，末句说理由之链有个尽头。以 R(x,y) 表在这次说明中还给 y 举出理由 x，取末项为 aₙ。若沿这条说明连末项也一概要求再给一项，把 n 代入便同末项相抵。n 只记这一条链停在何处。

`¬∃x R(x,aₙ) ⊢ ¬∀k≤n R(aₖ₊₁,aₖ)`

<!-- generated -->
[Lean](Wittgenstein.lean#L640)
<!-- /generated -->

## 量度中的思考和话语的次序

### 量度时两量同等于第三量
<!-- step:sizes -->

[§§327–328](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=180>)写到一段思考中实际插入的一次量度。到[§330](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=181>)，旁观者会把量度者的动作读作不出声地想到了一个判断。先照原文把这判断本身写出来。以 a、b、c 记量值，从第二个等式反向取代 c 即可。

`a=c，b=c ⊢ a=b`

<!-- generated -->
用于 [旁观者怎样叙述这次量度](#旁观者怎样叙述这次量度)　·　[Lean](Wittgenstein.lean#L646)
<!-- /generated -->

### 旁观者怎样叙述这次量度
<!-- step:thoughtInMeasuring -->

[§330 同段](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=181>)也举检查笔尖、皱眉、做个听其自然的手势继续写字的例子。就量度这一例，R(j) 记旁观者会说第 j 次动作表达了上项思考，S(j) 记动作中说出了这句话。在原文设想的无言场合 o，把上项判断的内容和旁观者归给量度者的思考分开。这里沿用前文取反例的推法。

`a=c，b=c，R(o)，¬S(o) ⊢ a=b ∧ ¬∀j [R(j) → S(j)]`

<!-- generated -->
取用 [以为懂了而仍能指明错误](#以为懂了而仍能指明错误)、[量度时两量同等于第三量](#量度时两量同等于第三量)　·　[Lean](Wittgenstein.lean#L649)
<!-- /generated -->

### 打算说的整句和说出的语序
<!-- step:wordOrder -->

[§§332–335](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=181>)把伴随说话的过程和实际找词时出现的情形分别写出。写信时可以先想到英语，再找德语，也可以先作手势，再找相应的话。[§§336–337](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=183>)谈德语、拉丁语的语序。就整句已经在心里而通常也如此排列的场合，B、S 分记心中和说出时各位置上的词。若依次是同一些词，两列相等，没有一处还须调换词才能对上。维特根斯坦在此特意说「一般说来」。

`∀i<n B(i)=S(i) ⊢ B=S ∧ ¬∃i<n B(i)≠S(i)`

<!-- generated -->
[Lean](Wittgenstein.lean#L656)
<!-- /generated -->

### 打算用这种句式和会说德语
<!-- step:planningAPhrase -->

[§337](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=184>)说意向嵌在情境、习惯和制度中。没有下棋的技术便不能打算下一盘棋。就先已打算好德语句式的情形，P 表这一打算，A 表会说德语。把这句话写成条件式后，可以用前文检查演示所需准备的同一推法。这里所需的准备是说德语的能力。

`∀x [P(x) → A(x)] ⊢ ∀x [¬A(x) → ¬P(x)]`

<!-- generated -->
取用 [只凭私下演示所缺的辨认](#只凭私下演示所缺的辨认)　·　用于 [向自己说话的用法](#向自己说话的用法)　·　[Lean](Wittgenstein.lean#L661)
<!-- /generated -->

### 想说话时已经学会的事
<!-- step:willingToSay -->

[§338](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=184>)继续说，想说点什么的人必须学会说话。想要说时并不必已经在说，原文还写到想跳舞。令 W、C、S 分别记想说、已经会说、此刻正说，取想说而未开口的情形 x。此例既可取出 C，也能用来检查把 W 直接换成 S 所得的全称式。

`∀y [W(y) → C(y)]，W(x)，¬S(x) ⊢ C(x) ∧ ¬∀y [W(y) → S(y)]`

<!-- generated -->
取用 [以为懂了而仍能指明错误](#以为懂了而仍能指明错误)　·　[Lean](Wittgenstein.lean#L666)
<!-- /generated -->

### 向自己说话的用法
<!-- step:silentSpeech -->

[§§339–341](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=184>)从为「想」寻求一种说法，回到看这个词如何使用。[§342](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=185>)记詹姆斯引巴拉德早年无言思考的回忆。维特根斯坦明说不知能从这回忆推出哪些往事。接着在[§344](<https://books.wittgensteinproject.org/pdf/german/Philosophische%20Untersuchungen.pdf#page=186>)，他写向自己说话 I 的判准，既看对方的讲述，也看其他行为，且只就通常意义下会说话 C 的人这样说。用上文检查必要条件的推法，在包含尚不会说话者 x 的范围中，可以指出从有些人到所有人的推广会在哪个位置失效。式子没有给巴拉德早年的想法作判定。

`∀y [I(y) → C(y)]，¬C(x) ⊢ ¬I(x) ∧ ¬∀y I(y)`

<!-- generated -->
取用 [打算用这种句式和会说德语](#打算用这种句式和会说德语)　·　[Lean](Wittgenstein.lean#L671)
<!-- /generated -->
