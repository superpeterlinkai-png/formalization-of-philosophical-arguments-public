# 从原文重读命题与证明

[黑格尔篇](systems/Hegel.md) · [《精神现象学》第四章](https://www.hegel-system.de/de/werke/03/03-01.htm#absatz-173) · [维勒曼篇](systems/Velleman.md) · [2015 年增订第二版](https://doi.org/10.11647/OBP.0086) · [版本记录](data/revisions.jsonl) · [判读方法](SEMANTICS.md)

## 黑格尔《精神现象学》第四章

第 175 段用满足离不开所取消的对象，说明欲望和对象都会再生。第 190 段说明主人的享用经过服役者的加工。第 191 段把主人和服役者的行动逐项写明，两条附证据此重写。第 194 段说，意识为自己的整个存在而恐惧。动摇的是它里面原来固定的一切，第 196 段由此区分一般的赋形和局部的技能。第 197 段的「对我们」限定了形式和自为存在的同一在何处得以把握。下表沿用通行段号和 GW 第九卷的页码。

## 维勒曼《道德相对主义的基础》

维勒曼在第 1 页问，多种道德能否各在当地有效。第 2–3 页说明，风习可以有共同的道德题材，人们却未必能对一项具体选择形成意见。第 74 页暂许读者已经理解当地各种做法。批评若诉诸当事人当时能采取的其他做法，便在当地生活的脉络中展开。第 76 页承认实践上的分歧，接着辨认许可判断中「对我们」的所指。

旧版把实践分歧定义成对两项行动的相反排序，另用调换标签的算例评判作者。这给原书增加了条件。本次重写相关命题，另按第 49、69、73、77–80 页重读举止的解读、行动的发明、指路与搭建住处。本书两条附证改写了论题。下表所列页码按原书，PDF 序号加 13。

## 对照表

旧题本与判词原样保留。下列新式都须按新的前提和结论单独阅读，旧式上的一致判断不能移用。附证的原位置用于追溯版本。

| 位置 | 原书 | 现行命题和回译 | Lean |
| --- | --- | --- | --- |
| 0810 | 《精神现象学》IV, ¶¶174–175, GW 9, 107–108 | [欲望在满足中对对象的依赖](notes/entries/04-PhG.md#0810) | [`desire_depends_on_its_object`](PhilosophyLean/HegelSpiritRight.lean#L3931) |
| 0811 | 《精神现象学》IV, ¶175, GW 9, 107–108 | [对象和欲望的再生产](notes/entries/04-PhG.md#0811) | [`independent_object_regenerates`](PhilosophyLean/HegelSpiritRight.lean#L3937) |
| 0817 | 《精神现象学》IV A, ¶190, GW 9, 112–113 | [主人通过服役者同物发生关系](notes/entries/04-PhG.md#0817) | [`mediated_enjoyment`](PhilosophyLean/HegelSpiritRight.lean#L4031) |
| 0818 | 《精神现象学》IV A, ¶192, GW 9, 114 | [主人获得确证的来源](notes/entries/04-PhG.md#0818) | [`dependent_confirmation`](PhilosophyLean/HegelSpiritRight.lean#L4041) |
| 0820 | 《精神现象学》IV A, ¶196, GW 9, 115–116 | [反思中的恐惧、服役和赋形](notes/entries/04-PhG.md#0820) | [`fear_service_formation_are_jointly_required`](PhilosophyLean/HegelSpiritRight.lean#L4061) |
| 0824 | 《精神现象学》IV A, ¶¶195–196, GW 9, 114–116 | [在物的形式中认出自己的活动](notes/entries/04-PhG.md#0824) | [`labour_preserves_form`](PhilosophyLean/HegelSpiritRight.lean#L281) |
| 0825 | 《精神现象学》IV A, ¶196, GW 9, 116 | [技能的作用范围](notes/entries/04-PhG.md#0825) | [`skill_over_some_is_not_universal`](PhilosophyLean/HegelSpiritRight.lean#L5190) |
| 0826 | 《精神现象学》IV A, ¶¶194, 196, GW 9, 114–116 | [意识中尚未动摇的规定](notes/entries/04-PhG.md#0826) | [`partial_fear`](PhilosophyLean/HegelSpiritRight.lean#L5199) |
| 0827 | 《精神现象学》IV B, ¶197, GW 9, 116–117 | [形式和自为存在对我们显为同一](notes/entries/04-PhG.md#0827) | [`form_for_us`](PhilosophyLean/HegelSpiritRight.lean#L5210) |
| 0829 | 《精神现象学》IV B, ¶199, GW 9, 117–118 | [思维中的自由与依附处境](notes/entries/04-PhG.md#0829) | [`stoic_freedom`](PhilosophyLean/HegelSpiritRight.lean#L289) |
| 0931 | 《精神现象学》IV A, ¶196, GW 9, 115 | [缺少服役的约束](notes/entries/04-PhG.md#0931) | [`fear_alone_is_formal`](PhilosophyLean/HegelSpiritRight.lean#L4069) |
| 0932 | 《精神现象学》IV A, ¶196, GW 9, 115 | [缺少赋形时的恐惧](notes/entries/04-PhG.md#0932) | [`fear_without_formation`](PhilosophyLean/HegelSpiritRight.lean#L4073) |
| 3952 | 《道德相对主义的基础》I, p. 2 | [从未想到的做法与形成意见的条件](notes/entries/14-Velleman.md#3952) | [`unimagined_option`](PhilosophyLean/RelativityBooks.lean#L27) |
| 3953 | 《道德相对主义的基础》I, pp. 2–3 | [同一题材下能否对具体事项形成意见](notes/entries/14-Velleman.md#3953) | [`shared_theme_without_clash`](PhilosophyLean/RelativityBooks.lean#L878) |
| 3982 | 《道德相对主义的基础》III, pp. 49–50 | [预想解释者读法的条件](notes/entries/14-Velleman.md#3982) | [`anticipated_uptake`](PhilosophyLean/RelativityBooks.lean#L1829) |
| 3986 | 《道德相对主义的基础》III, p. 49 | [有意让他人看不出自己的意图](notes/entries/14-Velleman.md#3986) | [`deliberate_opacity`](PhilosophyLean/RelativityBooks.lean#L5187) |
| 3994 | 《道德相对主义的基础》IV, pp. 68–69 | [目光的方向与被注意的先后](notes/entries/14-Velleman.md#3994) | [`gaze_needs_context`](PhilosophyLean/RelativityBooks.lean#L1999) |
| 3996 | 《道德相对主义的基础》IV, pp. 68–69 | [表现的辨识条件](notes/entries/14-Velleman.md#3996) | [`ambiguous_signal`](PhilosophyLean/RelativityBooks.lean#L133) |
| 4016 | 《道德相对主义的基础》IV, p. 73 and n. 42 | [一项做法尚不可选时的行动描述](notes/entries/14-Velleman.md#4016) | [`missing_alternative`](PhilosophyLean/RelativityBooks.lean#L145) |
| 4017 | 《道德相对主义的基础》IV, p. 73 and n. 42 | [发明怎样改变可用的行动描述](notes/entries/14-Velleman.md#4017) | [`invention_changes_frame`](PhilosophyLean/RelativityBooks.lean#L152) |
| 4018 | 《道德相对主义的基础》IV, p. 74 | [理解当地实践与提出异议](notes/entries/14-Velleman.md#4018) | [`understanding_and_local_dispute`](PhilosophyLean/RelativityBooks.lean#L2246) |
| 4020 | 《道德相对主义的基础》V, pp. 76, 79 | [许可判断中的社群所指](notes/entries/14-Velleman.md#4020) | [`indexed_contents`](PhilosophyLean/RelativityBooks.lean#L3374) |
| 正文附证 | 《精神现象学》IV A, ¶¶182–183, 191 | [承认中尚缺的两项行动](systems/VARIANTS.md#v6) | [`missingActs`](systems/Transitions.lean#L99) |
| 正文附证 | 《精神现象学》IV A, ¶¶182–183, 191 | [各自对自己和对方的行动](systems/VARIANTS.md#v7) | [`requiredActs`](systems/Transitions.lean#L106) |
| 正文附证 | 《道德相对主义的基础》V, pp. 77–78 | [指明人和时刻的事实如何用于自己](systems/VARIANTS.md#v24) | [`fromNamedFact`](systems/Practice.lean#L101) |
| 正文附证 | 《道德相对主义的基础》V, pp. 79–80 | [把群体身份写进行动描述的后果](systems/VARIANTS.md#v25) | [`conditionalShelter`](systems/Practice.lean#L114) |
