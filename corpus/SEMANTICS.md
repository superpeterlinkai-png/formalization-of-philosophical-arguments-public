# 回译与语义核对 · Checking the reconstructions

[56 条逐项对读](READINGS.md) · [康德的 21 项命题与 23 条论证](../studies/kant/correspondence/Index.md) · [原始评阅记录](data/back_translation_review.json) · [Lean 范围检验](TranslationTests.lean)

## 怎样读一条记录

先读原文和上下文，指出作者正在处理的困难，以及发言者、例子或反驳在段落中的作用。再把重构的符号式逐句译回自然语言。逐项问清谁受哪个条件限制，哪些对象必须是同一个，某事只是可能、应当发生，还是已经发生。最后打开 Lean 声明，区分前提、结论和证明中临时选择的例子。

**康德，A115–117 及 A117 注**　分散的经验意识怎样关联于一个意识？[C01](READINGS.md#c01) 已假定一个主体统摄所有经验意识。首稿把另一条归属规则也只说成对这个主体成立。公式却对任意主体要求这条规则。只对选定的主体要求它，仍能推出同一结论。设一个意识归于两名主体，其中只有一名能把相关表象算作自己的，便可分开这两种前提。[前两项证明](TranslationTests.lean#L16) 给出推导和反例。[第三项](TranslationTests.lean#L38) 另检验结论中换置量词会丢掉什么。原段关于综合的论证仍在这个模型的前提之外。

**黑格尔，GW 11，44–45**　[有与无](READINGS.md#c24) 各已过渡到对方，这一说法为何还涉及消逝？原证明给两处名称都配了空内容。把证明中选的例子写进命题，就会误以为公式要求内容为空。[另一个见证](TranslationTests.lean#L49) 给两处同一个非空内容。即使只许连接内容相同的位置，两个方向的过渡仍可同时具备，也可同时缺少。单从内容相同还读不出原文所说的运动。

## 中文回译的首次盲测

两个隔离的同模型 AI 会话各自收到乱序的 56 对符号式和中文回译，可以查阅定义。评阅者看不到原段解读、改动表或对方评语。32 条两边均见原样文本，另 24 条各有一边看到故意改动的回译，两边各分到 12 条。每次可选一致、有差异或存疑。公开记录保存了当时的文字、置换、顺序、判断和理由。

| Measure before revision | Count | Rate |
| --- | ---: | ---: |
| Unaltered presentations rated equivalent | 87/88 | 98.9% |
| Cases with all available unaltered ratings equivalent | 55/56 | 98.2% |
| Deliberate edits identified | 24/24 | 100.0% |
| Identical ratings on shared unaltered pairs | 32/32 | 100.0% |

Uncertain ratings 0. Revised after review C01.

按案例计，55 条在得到的原样评阅中均判为一致。另 1 条是 C01。修订保留在原始记录的 revision 字段里，未重算成绩。C01 的另一份试题还故意交换了结论中两个量词的次序，评阅者也识别了这个改动。用表中的 88 次呈现作分母，会让重复评阅的 32 条获得双倍权重。

这项小样本检验只比较回译和符号式。两次会话可能共有盲点，故意改动的题也不能代表自然产生的全部误读。原典理解尚无独立人类盲评的一致率。全库的 4,391 条基础声明中，[核读索引](REVIEW.md) 记录 129 条已有直接说明，余下 4,262 条的文本联系仍待单列。这里的百分比不适用于这些条目，也不适用于康德专题或其他章节。

## Reproducing the checks

Run `make check` at the repository root with Lean 4.8.0. The [review script](tools/semantic_review.py) recounts the fixed judgments and checks the current wording against the logged revisions. It never assigns semantic scores to new prose. To reconstruct a presentation, follow the reviewer's order in the JSON file. Use the baseline text and apply the specified replacement only for the named group.

The [notation reader](tools/logic_check.py) translates the 4,391 base formulas with the [31 editorial corrections](../catalog/annotations.json). For each translated proposition Lean checks the original theorem as a proof of that type. The inventory supplies namespace information. The archived signature is checked separately. Eight well-typed alterations test sensitivity to changed conditions, direction and scope. Type agreement cannot tell whether a premise captures an author's argument.

The [Kant reader](../studies/kant/correspondence/check_formulas.py) decodes the symbolic column of the 21 targets. Nineteen comparisons use definitional equality. Q14 and Q16 require both implications because the printed antecedent joins conditions which Lean takes as successive arguments. The [proof routes](../studies/kant/correspondence/Index.md) show where the premises enter. Q07 has two routes. The Third Analogy has a separate entry outside the 21.

## Seven author chapters

[The chapter concordances](../catalog/INDEX.md) pair 346 propositions with their textual locations, readings, English back-translations, scope notes and Lean proofs. The [chapter check](chapters/check.py) elaborates each formula and checks the 350 named proofs, including four related results. These entries were reviewed separately. They contributed no trials to the table above.

[Descartes, Principles I §§45–46](../catalog/texts/Descartes.md#dsc-022) distinguishes the clarity of pain from the judgment mixed with it. [Marx on compensation](../catalog/texts/Marx.md#mrx-025) holds the mass constant when the number of workers falls from 100 to 50 and surplus labour rises from three hours to six. [Leibniz on marks](../catalog/texts/Leibniz.md#lbn-018) allows the distinguishing mark to depend on the rival in each comparison.
