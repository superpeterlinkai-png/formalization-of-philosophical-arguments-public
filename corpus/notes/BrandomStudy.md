# 布兰顿　知觉的来历、承诺的撤回和序列中的推论

## 当时没有注意到的事

布兰顿在[〈莱布尼茨与知觉的程度〉原刊第 468–470 页](<https://sites.pitt.edu/~rbrandom/Texts/Stirrings%20of%20Analytic%20Pragmatism%2021-11-18%20a.pdf#page=100>)给先后两次知觉安排了两项关系。后者由前者产生，前者能表出的内容在后者那里仍能表出。把前一项记为 G，后一项记为 C(x) ⊆ C(y)。包含允许相等。

[developmentLaw](checks/BrandomStudy.lean#L10) 说明，给定 G，无论怎样配给表达范围，这两项关系合起来都能传递，当且仅当 G 能传递。沿一个方向，分别把产生和包含接两步。反向取一项所有知觉都能表出的内容，让每项知觉只表出这一项，包含就处处满足，只剩下来历需要检查。[carried](../systems/arguments/Brandom.lean#L779) 把传递性用在前后两次产生上。甲产生乙、乙产生丙以后，丙要承接甲，余下的条件是丙的表达范围包含甲的。乙自己在中间可以漏去一项。布兰顿在[第 469 页](<https://sites.pitt.edu/~rbrandom/Texts/Stirrings%20of%20Analytic%20Pragmatism%2021-11-18%20a.pdf#page=101>)明确把产生读成可传递的关系。

[lateNotice](checks/BrandomStudy.lean#L22) 用自然数给各代知觉编号，约定后代都由先辈产生。第零代能表出两项，往后 n + 1 代只表出其中一项，第 n + 2 代又能表出两项。中间没有一代足以使我们觉察起初那项知觉，末一代却能。这个证明没有要求中间各代依次发展前一代的知觉。该页另提到一切知觉终将得到发展。[noReturn](checks/BrandomStudy.lean#L34) 让每一代只表出专属于本代的那一项，产生仍可传递。可见「终将」还需要关于知觉内容怎样演进的根据。

## 撤回一项承诺后可以保留的前提

[《使之明晰》第三章第 189–194 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/MIE%20Part%20One.pdf#page=213>)容许承诺连带别的承诺，也容许几条前提合用。以下只看一项结论 p。X 限于说话人原先所承认的各项，S 把足以使他承担 p 的一套套前提列全。这些前提之间的推论联系固定不变，保留某一套时多留其他项也无妨。这里专查会带来承诺的推论，丢掉一个可供辩护的理由本身未必能撤去承诺。

[allSupports](checks/BrandomStudy.lean#L51) 把不再承担 p 的条件化为逐套查缺。每一套前提都要有一项不在保留清单中。若说话人也曾直接承认 p，就要把单项的 {p} 也列入 S。

把能在某一次成功撤回中保留的条目全收到一张表里。[greatestCriterion](checks/BrandomStudy.lean#L70) 给出这一张表也能成功的充要条件。每套前提都须含有一项，单留它就会使 p 回来。这样的条目必须撤去，余下的可以全留。反向看，若有一套里的每项单留都行，把凡能留的全留下，就会留下这一整套。证明使用经典逻辑，不要求清单有限。

[cityTest](checks/BrandomStudy.lean#L96) 把原文的费城、匹兹堡两城例扩至三城。设 p 为费城在匹兹堡以东。直接承认 p，或换个方向说匹兹堡在费城以西，都足以使说话人承担 p。另外两句分别说费城在哈里斯堡以东、哈里斯堡在匹兹堡以东。两段合用也会给出 p，故要删去前两条，再至少删一段。[noGreatest](checks/BrandomStudy.lean#L117) 分别保留一段，得到两份无法合并的清单。模型没有要求放弃其中哪段，更没有要求断言 p 的否定。

## 空结论与不融贯

[《在说与做之间》第五讲附录一第 141–142 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/Between%20Saying%20and%20Doing%20Towards%20an%20Analytic%20Pragmatism%20by%20Robert%20B.%20Brandom.pdf#page=168>)把空交集读作幂集。因此 A 推出空结论，意思是任取 Z，Z ∪ A 都不融贯。取 Z 为空，得到 A 本身不融贯。第 142 页括号中还给出逆向。[emptyRightLaw](checks/BrandomStudy.lean#L128) 证明，若这项等价对任意 A 成立，任一不融贯集 A 的超集 B 也必不融贯。令 Z 为 B 即可。普遍持续性又足以证明上述逆向。

[finiteWitnessAlone](checks/BrandomStudy.lean#L147) 在自然数上只把有界且含零的集判为不融贯。有限集之间满足持续性，每个不融贯集也有有限见证。单元素集 {0} 不融贯，但同全体自然数合并就有了无界的集合，因而它推不出空结论。[witnessExtension](../systems/arguments/Brandom.lean#L408) 反过来，只要含有一个有限的不融贯子集，就判全组不融贯。依有限持续性，这样延伸保留了所有有限集上的原判，又使不融贯对任意扩充都保持下去。

## 赫洛比尔对前提和结论的删除规则

[赫洛比尔执笔的合著书第五章第 244 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%205.pdf#page=35>)用序列写出两种删除。以下把这两条推论推广到给定赋值下的任意一项，考察删除它的条件。给一次赋值，L 表示前提须达到的标准，R 表示结论须达到的标准。前提全达到 L 时，至少有一项结论达到 R，才算通过。[deletion](checks/BrandomStudy.lean#L164) 证明，可以从所有已通过的序列的右侧删去指定的一项，当且仅当它没有达到 R。总可以从左侧删去指定的一项，当且仅当它达到 L。必要性只须让其余两边都空着。

按严格至宽容后承取 L 为高值，R 为非低值。令 A 为中值，则 A ∧ ¬A 与 A ∨ ¬A 都为中值。从空前提列到唯一结论 A ∧ ¬A 能通过，删去结论便失败。只以前提 A ∨ ¬A 对空结论也能通过，因为前提不高，删去它便失败。这里检验的是一份赋值上的删除条件。[noncontradiction](../systems/arguments/Brandom.lean#L610) 在同一个中值例中，既检验从结论列中删去矛盾式，也检验从前提列中删去排中式。至于公式 ¬(A ∧ ¬A) 本身，按 LP 的判准在三种赋值上都取指定值。

赫洛比尔接着将两条删除规则分别同切联系起来。按[第 239 页](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%205.pdf#page=30>)的说明，在一条候选推论的前提位置加 A 能通过，改在它的结论位置加 A 也能通过，就要原推论自己也能通过。两次用的是同一个背景。[第 278 页注 16](<https://sites.pitt.edu/~rbrandom/Courses/2024%20Philosophy%20of%20Language/Texts/RLLR%20Chapter%205.pdf#page=69>)讨论角色间的关系时，还用到允许两步各有前后背景的切。[sameBackground](checks/BrandomStudy.lean#L237) 证明，限在这里的赋值检验，两种切有相同的适用条件。[cutCriterion](checks/BrandomStudy.lean#L194) 把它写作 R(A) → L(A)。如果 A 能充当合格结论，却不能充当合格前提，取空背景，刚才两步各自通过，切掉 A 便失败。

[cutAndDeletion](checks/BrandomStudy.lean#L218) 只取两条关于取值的约定。右侧的 A ∧ ¬A 合格，恰在 A 右侧合格而左侧不合格。左侧的 A ∨ ¬A 合格，恰在 A 左侧合格或右侧不合格。把它们分别代回两条删除条件，就都得到 R(A) → L(A)。强克莱尼表配严格至宽容后承时，两条约定都成立，唯一可以使切失败的正是中值。第 244 页解释排中式的行文中有一处印作合取，此处依上下两道公式及所列序列读作析取。书中从角色运算和包含规则推导它们的联系。这个证明只用上述赋值条件，不能由它把两种切在一般推论空间内等同起来。
